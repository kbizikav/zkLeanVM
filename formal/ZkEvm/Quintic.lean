module

public import ZkEvm.Parts
public import ZkStatement.Verifier.Tables

@[expose] public section

/-! Karatsuba products in the extension-operation table. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The high coefficient is already available to both three-coefficient products. -/
def lowFour (a b c d e f : EF) : List EF :=
  [a*d, a*e + b*d, a*f + b*e + c*d, b*f + c*e]

def karaCoeffs (a b : List EF) : List EF :=
  let x := fun i => a.getD i 0
  let y := fun i => b.getD i 0
  let lo := lowFour (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  let z := lowFour (x 0 + x 3) (x 1 + x 4) (x 2) (y 0 + y 3) (y 1 + y 4) (y 2)
  let p := x 2 * y 2
  let t := x 3 * y 3
  let u := x 4 * y 4
  let v := (x 3 + x 4) * (y 3 + y 4) - t - u
  [lo.getD 0 0, lo.getD 1 0, lo.getD 2 0, lo.getD 3 0 + (z.getD 0 0 - lo.getD 0 0 - t),
    p + (z.getD 1 0 - lo.getD 1 0 - v), z.getD 2 0 - lo.getD 2 0 - u,
    z.getD 3 0 - lo.getD 3 0 + t, v, u]

/-- One step of the reduction modulo `X^5 + X^2 - 1`: the coefficient `k` is put on the
coefficients `k - 5` and `k - 3`. -/
def redStep (pr : List EF) (k : ℕ) : List EF :=
  (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).set (k - 3)
    ((pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).getD (k - 3) 0 - pr.getD k 0)

theorem length_redStep (pr : List EF) (k : ℕ) : (redStep pr k).length = pr.length := by
  rw [redStep, List.length_set, List.length_set]

/-- Steps of the reduction keep the length. -/
theorem length_foldl_redStep (l : List ℕ) : ∀ pr : List EF,
    (l.foldl redStep pr).length = pr.length := by
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih => exact fun pr => (ih _).trans (length_redStep pr k)

/-- Reducing the nine Karatsuba coefficients modulo X^5 + X^2 - 1. -/
theorem quintic_eq (as bs : List EF) :
    ([8, 7, 6, 5].foldl redStep (karaCoeffs as bs)).take 5 = quinticMul as bs := by
  simp only [quinticMul, karaCoeffs, lowFour, List.foldl_cons, List.foldl_nil, redStep,
    List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceSub, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- A block of `n` elements, as the contracts hold a fixed-size array. -/
def Blk (m : Machine) (p : Word) (n : ℕ) (f : ℕ → EF) : Prop :=
  ∀ k, k < n → m.load (p + BitVec.ofNat 256 k <<< 5) = packed (f k)

theorem blk_toNat {p : Word} {k : ℕ} (h : p.toNat + 32 * k < 2 ^ 64) :
    (p + BitVec.ofNat 256 k <<< 5).toNat = p.toNat + 32 * k := by
  have e : (BitVec.ofNat 256 k <<< 5).toNat = 32 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, e]
  omega

/-- A store of an element of a block. -/
theorem Blk.set {m : Machine} {p : Word} {n : ℕ} {pr : List EF} (hn : pr.length = n)
    (h : Blk m p n fun k => pr.getD k 0) {k : ℕ} (hk : k < n) (hfit : p.toNat + 32 * n < 2 ^ 64)
    (v : EF) :
    Blk (m.store (p + BitVec.ofNat 256 k <<< 5) (packed v)) p n fun j => (pr.set k v).getD j 0 := by
  intro j hj
  have tk := blk_toNat (p := p) (k := k) (by omega)
  have tj := blk_toNat (p := p) (k := j) (by omega)
  by_cases e : j = k
  · subst e
    show _ = packed ((pr.set j v).getD j 0)
    rw [Machine.load_store, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    rfl
  · show _ = packed ((pr.set k v).getD j 0)
    rw [Machine.load_store_ne _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (fun e' => e e'.symm), ← List.getD_eq_getElem?_getD]
    exact h j hj

/-- A block read in a memory that kept its bytes. -/
theorem Blk.kept {m m' : Machine} {p : Word} {n : ℕ} {f : ℕ → EF} (h : Blk m p n f)
    (hfit : p.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ i, p.toNat ≤ i → i < p.toNat + 32 * n → m'.byte i = m.byte i) : Blk m' p n f := by
  intro k hkn
  have tk := blk_toNat (p := p) (k := k) (by omega)
  rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
  exact h k hkn

set_option maxHeartbeats 1800000 in
theorem fun_karatsuba3_spec (henv : env.self.funs = funs) {q : Word}
    {a b c d e f : EF} {Q : List Word → Machine → Prop}
    (h : Q [] ((((m.store q (packed (a*d))).store (q + 32#256) (packed (a*e + b*d))).store
      (q + 64#256) (packed (a*f + b*e + c*d))).store (q + 96#256) (packed (b*f + c*e)))) :
    SCall R env fun_karatsuba3
      [q, packed a, packed b, packed c, packed d, packed e, packed f, packed (c*f)] m Q := by
  refine SCall.intro ?_
  simp only [fun_karatsuba3, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  repeat
    first
    | refine usr_addLanes_c_spec ?_
    | refine usr_subLanes_d_spec ?_
    | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
  yul_vars
  subst_vars
  simp only [mulW_packed, subW_packed, addW_packed]
  rw [show (a + b) * (d + e) - a*d - b*e = a*e + b*d by ring,
    show (a + c) * (d + f) - a*d - c*f + b*e = a*f + b*e + c*d by ring,
    show (b + c) * (e + f) - b*e - c*f = b*f + c*e by ring]
  exact h

/-- The loop reads the upper coefficient before either write. -/
theorem Blk.reduce {p : Word} {pr : List EF} (hn : pr.length = 9)
    (a : Blk m p 9 fun j => pr.getD j 0) (hp : p.toNat + 288 < 2 ^ 64)
    (i : ℕ) (hi : i ≤ 4) :
    Blk (reduceQuintic m p i) p 9
        (fun j => (((List.range i).map (8 - ·)).foldl redStep pr).getD j 0) ∧
      ∀ k, k < p.toNat ∨ p.toNat + 288 ≤ k → (reduceQuintic m p i).byte k = m.byte k := by
  induction i with
  | zero => exact ⟨a, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨b, kept⟩ := ih (by omega)
    let xs := ((List.range i).map (8 - ·)).foldl redStep pr
    have hxs : xs.length = 9 := (length_foldl_redStep _ _).trans hn
    change Blk _ p 9 (fun j => xs.getD j 0) at b
    have hr : 8 - i < 9 := by omega
    have hl : 3 - i < 9 := by omega
    have hh : 5 - i < 9 := by omega
    rw [reduceQuintic, b _ hr, b _ hl, addW_packed]
    have c := Blk.set hxs b hl hp (xs.getD (3 - i) 0 + xs.getD (8 - i) 0)
    rw [c _ hh, subW_packed]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton,
        List.foldl_cons, List.foldl_nil]
      simp only [redStep, show 8 - i - 5 = 3 - i by omega,
        show 8 - i - 3 = 5 - i by omega]
      exact Blk.set (by rw [List.length_set]; exact hxs) c hh hp _
    · have := blk_toNat (p := p) (k := 3 - i) (by omega)
      have := blk_toNat (p := p) (k := 5 - i) (by omega)
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact kept k hk

theorem reduced_product {p : Word} {as bs : List EF}
    (a : Blk m p 9 fun j => (karaCoeffs as bs).getD j 0)
    (hp : p.toNat + 288 < 2 ^ 64) :
    Blk (reduceQuintic m p 4) p 5 (fun j => (quinticMul as bs).getD j 0) ∧
      ∀ k, k < p.toNat ∨ p.toNat + 288 ≤ k → (reduceQuintic m p 4).byte k = m.byte k := by
  obtain ⟨b, kept⟩ := Blk.reduce (by rfl) a hp 4 (by decide)
  refine ⟨fun j hj => ?_, kept⟩
  rw [b j (by omega), ← quintic_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  rfl

end ZkEvm

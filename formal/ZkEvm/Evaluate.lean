module

public import ZkEvm.Abi

@[expose] public section

/-!
# The constraints contract: `evaluate`

The contract's code, once it has chosen `evaluate` by the call's first four bytes (`consBody`).

This file has its start (`cons_pre`): the call's arguments decoded into the memory, and the
variables that `evaluate` keeps in the memory set. What the memory then holds is `ConsStart`:
the layout (`ConsLay`), the claims (`ConsCl`), the challenges (`ConsCh`) and the point, each as
words of the calldata (`cdw`, `cdArr`) at places found from the calldata's own offsets. The
predicates carry where each piece lies (`Within`), so that they hold on across later writes
that keep those bytes (`ConsLay.same`, `ConsCl.same`).

The loop over the five sections and the return are not here yet.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `evaluate`, after the contract's choice of it by the call's first four bytes. -/
def consBody : List Stmt := yesAt (yesAt Constraints.main 1) 0

/-- A place of the arguments' memory: from 768, where `evaluate`'s memory starts, up to `S`. -/
def Within (p : Word) (n S : ℕ) : Prop := 768 ≤ p.toNat ∧ p.toNat + n ≤ S

/-- The slot holds the place of `n` words of the calldata from `src`. -/
def Fixed (env : Env) (m : Machine) (S : ℕ) (slot : Word) (n src : ℕ) : Prop :=
  Within (m.load slot) (32 * n) S ∧
    ∀ j, j < n → m.load (m.load slot + BitVec.ofNat 256 (32 * j)) = cdw env (src + 32 * j)

/-- The slot holds the place of the calldata's array at `src`. -/
def Dyn (env : Env) (m : Machine) (S : ℕ) (slot : Word) (src : ℕ) : Prop :=
  Within (m.load slot) (32 + 32 * (cdArr env src).length) S ∧ Arr m (m.load slot) (cdArr env src)

theorem Within.mono {p : Word} {n S S' : ℕ} (h : Within p n S) (hS : S ≤ S') : Within p n S' :=
  ⟨h.1, h.2.trans hS⟩

theorem Fixed.kept {m' : Machine} {S S' : ℕ} {slot : Word} {n src : ℕ}
    (h : Fixed env m S slot n src) (hs : m'.load slot = m.load slot) (hS : S ≤ S') (h64 : S < 2 ^ 64)
    (hk : ∀ b, (m.load slot).toNat ≤ b → b < (m.load slot).toNat + 32 * n → m'.byte b = m.byte b) :
    Fixed env m' S' slot n src := by
  rw [Fixed, hs]
  refine ⟨h.1.mono hS, fun j hj => ?_⟩
  have hw := h.1
  have tj : (m.load slot + BitVec.ofNat 256 (32 * j)).toNat = (m.load slot).toNat + 32 * j :=
    toNat_addLit (by have := hw.2; omega)
  rw [load_kept fun b b1 b2 => hk b (by omega) (by omega)]
  exact h.2 j hj

theorem Dyn.kept {m' : Machine} {S S' : ℕ} {slot : Word} {src : ℕ}
    (h : Dyn env m S slot src) (hs : m'.load slot = m.load slot) (hS : S ≤ S')
    (hk : ∀ b, (m.load slot).toNat ≤ b →
      b < (m.load slot).toNat + 32 + 32 * (cdArr env src).length → m'.byte b = m.byte b) :
    Dyn env m' S' slot src := by
  rw [Dyn, hs]
  exact ⟨h.1.mono hS, h.2.same hk⟩

/-- Words in a row, across a change of the memory that keeps their bytes. -/
theorem words_kept {m m' : Machine} {p : Word} {n : ℕ} {f : ℕ → Word}
    (h : ∀ j, j < n → m.load (p + BitVec.ofNat 256 (32 * j)) = f j) (hp : p.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ i, p.toNat ≤ i → i < p.toNat + 32 * n → m'.byte i = m.byte i) :
    ∀ j, j < n → m'.load (p + BitVec.ofNat 256 (32 * j)) = f j := fun j hj => by
  have tj : (p + BitVec.ofNat 256 (32 * j)).toNat = p.toNat + 32 * j := toNat_addLit (by omega)
  rw [load_kept fun b b1 b2 => hk b (by omega) (by omega)]
  exact h j hj

theorem addLit_succ (a : Word) (k : ℕ) :
    a + BitVec.ofNat 256 (32 * k) + 32#256 = a + BitVec.ofNat 256 (32 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]

/-- The free pointer as a word. -/
theorem load64_eq {m : Machine} {n : ℕ} (h : free m = n) (hn : n < 2 ^ 256) :
    m.load 64#256 = BitVec.ofNat 256 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h)

/-- The layout in the memory: its struct at the slot 256, with the places of its four arrays and
its four numbers. -/
def ConsLay (env : Env) (m : Machine) (S : ℕ) : Prop :=
  Within (m.load 256#256) 256 S ∧
  Fixed env m S (m.load 256#256) 5 4 ∧ Fixed env m S (m.load 256#256 + 32#256) 5 164 ∧
  Fixed env m S (m.load 256#256 + 64#256) 5 324 ∧ Fixed env m S (m.load 256#256 + 96#256) 3 484 ∧
  m.load (m.load 256#256 + 128#256) = cdw env 580 ∧ m.load (m.load 256#256 + 160#256) = cdw env 612 ∧
  m.load (m.load 256#256 + 192#256) = cdw env 644 ∧ m.load (m.load 256#256 + 224#256) = cdw env 676

/-- The layout across a change of the memory that keeps the arguments' bytes. -/
theorem ConsLay.same {m' : Machine} {S S' : ℕ} (h : ConsLay env m S) (hS : S ≤ S')
    (h64 : S < 2 ^ 64) (hl : m'.load 256#256 = m.load 256#256)
    (hk : ∀ b, 768 ≤ b → b < S → m'.byte b = m.byte b) : ConsLay env m' S' := by
  obtain ⟨w, f0, f1, f2, f3, e4, e5, e6, e7⟩ := h
  have w1 := w.1
  have w2 := w.2
  have ld : ∀ c : ℕ, c + 32 ≤ 256 →
      m'.load (m.load 256#256 + BitVec.ofNat 256 c) = m.load (m.load 256#256 + BitVec.ofNat 256 c) :=
    fun c hc => by
      have tc : (m.load 256#256 + BitVec.ofNat 256 c).toNat = (m.load 256#256).toNat + c :=
        toNat_addLit (by omega)
      exact load_kept fun b b1 b2 => hk b (by omega) (by omega)
  have ld0 : m'.load (m.load 256#256) = m.load (m.load 256#256) :=
    load_kept fun b b1 b2 => hk b (by omega) (by omega)
  rw [ConsLay, hl]
  refine ⟨w.mono hS, f0.kept ld0 hS h64 fun b b1 b2 => hk b ?_ ?_,
    f1.kept (ld 32 (by omega)) hS h64 fun b b1 b2 => hk b ?_ ?_,
    f2.kept (ld 64 (by omega)) hS h64 fun b b1 b2 => hk b ?_ ?_,
    f3.kept (ld 96 (by omega)) hS h64 fun b b1 b2 => hk b ?_ ?_,
    (ld 128 (by omega)).trans e4, (ld 160 (by omega)).trans e5, (ld 192 (by omega)).trans e6,
    (ld 224 (by omega)).trans e7⟩
  · have := f0.1.1; omega
  · have := f0.1.2; omega
  · have := f1.1.1; omega
  · have := f1.1.2; omega
  · have := f2.1.1; omega
  · have := f2.1.2; omega
  · have := f3.1.1; omega
  · have := f3.1.2; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The start of `evaluate`: the sizes checked, and the layout read into the memory. -/
theorem cons_pre_lay (henv : env.self.funs = funs)
    (hf : m.load 64#256 = 768#256) {K : Flow → List Word → Machine → Prop}
    (h : ∀ (m' : Machine) (x0 x3 x5 x8 x9 x10 x11 x12 x13 x14 x15 : Word),
      (cdw env 708).toNat ≤ 18446744073709551615 → (cdw env 740).toNat ≤ 18446744073709551615 →
      (cdw env 772).toNat ≤ 18446744073709551615 →
      (cdw env (4 + (cdw env 772).toNat)).toNat ≤ 18446744073709551615 →
      ConsLay env m' 1600 → m'.load 64#256 = 1600#256 →
      K .next [x0, 0#256, cdw env 708, x3, cdw env 740, x5, cdw env 772,
        cdw env (4 + (cdw env 772).toNat), x8, x9, x10, x11, x12, x13, x14, x15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m') :
    SExecs R env (consBody.take 52) (List.replicate 493 0) m K := by
  simp only [consBody, yesAt, Constraints.main, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.take_succ_cons, List.take_zero, List.reduceReplicate]
  have n64 : (64#256 : Word).toNat = 64 := rfl
  have n256 : (256#256 : Word).toNat = 256 := rfl
  have n768 : (768#256 : Word).toNat = 768 := rfl
  have e0 : (m.store 256#256 0#256).load 64#256 = 768#256 := by
    rw [Machine.load_store_ne _ _ (by omega), hf]
  have e1 : ((m.store 256#256 0#256).store 256#256 768#256).load 256#256 = 768#256 :=
    Machine.load_store _ _ _
  yul_run using henv
  yul_vars
  rename_i _ v0 _ v1b v2 h2 v3 v4 h4 v5 v6 h6 v7 v1 h1 _ _ _ _ v8 h8 _ _ v9 h9 _ _ _ _ b2 _ _ b4 _ _ b6 _ h7 b7 _ _
  rw [e0, e1, show (768#256 : Word) + 256#256 = 1024#256 from by decide] at h8
  subst h1 h8 h9
  rw [e0]
  clear e0 e1
  have c2 : v2 = cdw env 708 := h2
  have c4 : v4 = cdw env 740 := h4
  have c6 : v6 = cdw env 772 := h6
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at b2 b4 b6 b7
  have t6 : (4#256 + v6).toNat = 4 + v6.toNat := by
    rw [BitVec.toNat_add, show (4#256 : Word).toNat = 4 from rfl]
    omega
  rw [t6] at h7
  have c7 : v7 = cdw env (4 + v6.toNat) := h7
  clear h2 h4 h6 h7
  have f0 : (((m.store 256#256 0#256).store 256#256 768#256).store 64#256 1024#256).load 64#256 =
      1024#256 := Machine.load_store _ _ _
  have l0 : (((m.store 256#256 0#256).store 256#256 768#256).store 64#256 1024#256).load 256#256 =
      768#256 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  generalize ((m.store 256#256 0#256).store 256#256 768#256).store 64#256 1024#256 = m0 at *
  have n1024 : (1024#256 : Word).toNat = 1024 := rfl
  have fr0 : free m0 = 1024 := (congrArg BitVec.toNat f0).trans n1024
  refine abi_decode_available_length_array_uint256_spec henv (by omega)
    (by rw [show (4#256 : Word).toNat = 4 from rfl]; omega) ?_
  intro m1 _ a1 fr1 _ k1
  rw [f0] at a1 ⊢
  rw [show (4#256 : Word).toNat = 4 from rfl] at a1
  rw [one_one]
  intro w9 hw9
  subst hw9
  have l1 : m1.load 256#256 = 768#256 := (load_kept fun b b1 b2 => k1 b (by omega) (by omega)).trans l0
  yul_run using henv
  yul_vars
  rename_i _ _ w10 h10 _
  subst h10
  rw [l1]
  have n1184 : (1184#256 : Word).toNat = 1184 := rfl
  have n1344 : (1344#256 : Word).toNat = 1344 := rfl
  have n1504 : (1504#256 : Word).toNat = 1504 := rfl
  have n1600 : (1600#256 : Word).toNat = 1600 := rfl
  have n800 : (800#256 : Word).toNat = 800 := rfl
  have n832 : (832#256 : Word).toNat = 832 := rfl
  have n864 : (864#256 : Word).toNat = 864 := rfl
  have fr : m1.load 64#256 = 1184#256 := load64_eq (by omega) (by omega)
  have l := l1
  clear l1
  clear k1 fr1 fr0 f0 l0
  have l : (m1.store 768#256 1024#256).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
  have a1 := words_kept (m' := (m1.store 768#256 1024#256)) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have fr : (m1.store 768#256 1024#256).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
  have s1 : (m1.store 768#256 1024#256).load 768#256 = 1024#256 := Machine.load_store _ _ _
  generalize m1.store 768#256 1024#256 = m1s at *
  have frn : free m1s = 1184 := (congrArg BitVec.toNat fr).trans n1184
  refine abi_decode_available_length_array_uint256_spec henv (by omega)
    (by rw [show (164#256 : Word).toNat = 164 from rfl]; omega) ?_
  intro m2 _ a2 fr2 _ k2
  rw [fr] at a2 ⊢
  rw [show (164#256 : Word).toNat = 164 from rfl] at a2
  rw [one_one]
  intro w10 hw10
  subst hw10
  have l := (load_kept (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)).trans l
  have a1 := words_kept (m' := m2) a1 (by omega) fun i i1 i2 => k2 i (by omega) (by omega)
  have s1 := (load_kept (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)).trans s1
  have fr2' : m2.load 64#256 = 1344#256 := load64_eq (by omega) (by omega)
  clear k2 fr2 frn fr
  have fr := fr2'
  clear fr2'
  yul_run using henv
  yul_vars
  rename_i _ _ w11 h11 _
  subst h11
  rw [l, show (768#256 : Word) + 32#256 = 800#256 from by decide]
  have l : (m2.store 800#256 1184#256).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
  have a1 := words_kept (m' := (m2.store 800#256 1184#256)) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s1 : (m2.store 800#256 1184#256).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
  have a2 := words_kept (m' := (m2.store 800#256 1184#256)) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have fr : (m2.store 800#256 1184#256).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
  have s2 : (m2.store 800#256 1184#256).load 800#256 = 1184#256 := Machine.load_store _ _ _
  generalize m2.store 800#256 1184#256 = m2s at *
  have frn : free m2s = 1344 := (congrArg BitVec.toNat fr).trans n1344
  refine abi_decode_available_length_array_uint256_spec henv (by omega)
    (by rw [show (324#256 : Word).toNat = 324 from rfl]; omega) ?_
  intro m3 _ a3 fr3 _ k3
  rw [fr] at a3 ⊢
  rw [show (324#256 : Word).toNat = 324 from rfl] at a3
  rw [one_one]
  intro w11 hw11
  subst hw11
  have l := (load_kept (m' := m3) fun b b1 b2 => k3 b (by omega) (by omega)).trans l
  have a1 := words_kept (m' := m3) a1 (by omega) fun i i1 i2 => k3 i (by omega) (by omega)
  have s1 := (load_kept (m' := m3) fun b b1 b2 => k3 b (by omega) (by omega)).trans s1
  have a2 := words_kept (m' := m3) a2 (by omega) fun i i1 i2 => k3 i (by omega) (by omega)
  have s2 := (load_kept (m' := m3) fun b b1 b2 => k3 b (by omega) (by omega)).trans s2
  have fr3' : m3.load 64#256 = 1504#256 := load64_eq (by omega) (by omega)
  clear k3 fr3 frn fr
  have fr := fr3'
  clear fr3'
  yul_run using henv
  yul_vars
  rename_i w13 h13
  subst h13
  rw [l, show (768#256 : Word) + 64#256 = 832#256 from by decide]
  have l : (m3.store 832#256 1344#256).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
  have a1 := words_kept (m' := (m3.store 832#256 1344#256)) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s1 : (m3.store 832#256 1344#256).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
  have a2 := words_kept (m' := (m3.store 832#256 1344#256)) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s2 : (m3.store 832#256 1344#256).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
  have a3 := words_kept (m' := (m3.store 832#256 1344#256)) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have fr : (m3.store 832#256 1344#256).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
  have s3 : (m3.store 832#256 1344#256).load 832#256 = 1344#256 := Machine.load_store _ _ _
  generalize m3.store 832#256 1344#256 = m3s at *
  refine allocate_memory_spec fun _ _ => ?_
  rw [show ((3#256 : Word) <<< 5 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = 96#256 from by decide, fr,
    show (1504#256 : Word) + 96#256 = 1600#256 from by decide]
  rw [one_one]
  intro w12 hw12
  subst hw12
  have l : (m3s.store 64#256 1600#256).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
  have a1 := words_kept (m' := (m3s.store 64#256 1600#256)) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s1 : (m3s.store 64#256 1600#256).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
  have a2 := words_kept (m' := (m3s.store 64#256 1600#256)) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s2 : (m3s.store 64#256 1600#256).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
  have a3 := words_kept (m' := (m3s.store 64#256 1600#256)) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
  have s3 : (m3s.store 64#256 1600#256).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
  have fr : (m3s.store 64#256 1600#256).load 64#256 = 1600#256 := Machine.load_store _ _ _
  generalize m3s.store 64#256 1600#256 = m3a at *
  yul_run using henv
  yul_vars
  rename_i w14 _ w15 h15 h14
  subst h15 h14
  have n484 : (484#256 : Word).toNat = 484 := rfl
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ (k : ℕ),
    l' = [v0, 0#256, v2, v3, v4, v5, v6, v7, 1024#256, 1024#256, 1184#256, 1344#256, 1504#256,
      (3#256 : Word) <<< 5, 1504#256 + BitVec.ofNat 256 (32 * k), 484#256 + BitVec.ofNat 256 (32 * k), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    k ≤ 3 ∧ (∀ b, ¬(1504 ≤ b ∧ b < 1600) → m'.byte b = m3a.byte b) ∧
    ∀ j, j < k → m'.load (1504#256 + BitVec.ofNat 256 (32 * j)) = cdw env (484 + 32 * j)) ?_ ?_
  · refine ⟨0, ?_, by omega, fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
    rw [show BitVec.ofNat 256 (32 * 0) = 0#256 from rfl, BitVec.add_zero, BitVec.add_zero]
  rintro l' m4 ⟨k, rfl, hk, hfr, hel⟩
  have ts : (484#256 + BitVec.ofNat 256 (32 * k)).toNat = 484 + 32 * k := toNat_addLit (by omega)
  have td : (1504#256 + BitVec.ofNat 256 (32 * k)).toNat = 1504 + 32 * k :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hex _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts,
      show (580#256 : Word).toNat = 580 from rfl] at hex
    have hk3 : k = 3 := by omega
    subst hk3
    have l := (load_kept (m' := m4) fun b b1 b2 => hfr b (by omega)).trans l
    have a1 := words_kept (m' := m4) a1 (by omega) fun i i1 i2 => hfr i (by omega)
    have s1 := (load_kept (m' := m4) fun b b1 b2 => hfr b (by omega)).trans s1
    have a2 := words_kept (m' := m4) a2 (by omega) fun i i1 i2 => hfr i (by omega)
    have s2 := (load_kept (m' := m4) fun b b1 b2 => hfr b (by omega)).trans s2
    have a3 := words_kept (m' := m4) a3 (by omega) fun i i1 i2 => hfr i (by omega)
    have s3 := (load_kept (m' := m4) fun b b1 b2 => hfr b (by omega)).trans s3
    have fr := (load_kept (m' := m4) fun b b1 b2 => hfr b (by omega)).trans fr
    rw [show wordOfBytes (readBytes env.calldata (580#256 : Word).toNat 32) = cdw env 580 from rfl,
      show wordOfBytes (readBytes env.calldata (612#256 : Word).toNat 32) = cdw env 612 from rfl,
      show wordOfBytes (readBytes env.calldata (644#256 : Word).toNat 32) = cdw env 644 from rfl,
      show wordOfBytes (readBytes env.calldata (676#256 : Word).toNat 32) = cdw env 676 from rfl]
    rw [l, show (768#256 : Word) + 96#256 = 864#256 from by decide]
    have l : (m4.store 864#256 1504#256).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
    have a1 := words_kept (m' := (m4.store 864#256 1504#256)) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s1 : (m4.store 864#256 1504#256).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
    have a2 := words_kept (m' := (m4.store 864#256 1504#256)) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s2 : (m4.store 864#256 1504#256).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
    have a3 := words_kept (m' := (m4.store 864#256 1504#256)) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s3 : (m4.store 864#256 1504#256).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
    have hel := words_kept (m' := (m4.store 864#256 1504#256)) hel (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have fr : (m4.store 864#256 1504#256).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
    have t96 : (m4.store 864#256 1504#256).load 864#256 = 1504#256 := Machine.load_store _ _ _
    generalize m4.store 864#256 1504#256 = m5 at *
    have n896 : (896#256 : Word).toNat = 896 := rfl
    rw [l, show (768#256 : Word) + 128#256 = 896#256 from by decide]
    have l : (m5.store 896#256 (cdw env 580)).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
    have a1 := words_kept (m' := (m5.store 896#256 (cdw env 580))) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s1 : (m5.store 896#256 (cdw env 580)).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
    have a2 := words_kept (m' := (m5.store 896#256 (cdw env 580))) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s2 : (m5.store 896#256 (cdw env 580)).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
    have a3 := words_kept (m' := (m5.store 896#256 (cdw env 580))) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s3 : (m5.store 896#256 (cdw env 580)).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
    have hel := words_kept (m' := (m5.store 896#256 (cdw env 580))) hel (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have t96 : (m5.store 896#256 (cdw env 580)).load 864#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t96
    have fr : (m5.store 896#256 (cdw env 580)).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
    have t128 : (m5.store 896#256 (cdw env 580)).load 896#256 = (cdw env 580) := Machine.load_store _ _ _
    generalize m5.store 896#256 (cdw env 580) = m6 at *
    have n928 : (928#256 : Word).toNat = 928 := rfl
    rw [l, show (768#256 : Word) + 160#256 = 928#256 from by decide]
    have l : (m6.store 928#256 (cdw env 612)).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
    have a1 := words_kept (m' := (m6.store 928#256 (cdw env 612))) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s1 : (m6.store 928#256 (cdw env 612)).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
    have a2 := words_kept (m' := (m6.store 928#256 (cdw env 612))) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s2 : (m6.store 928#256 (cdw env 612)).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
    have a3 := words_kept (m' := (m6.store 928#256 (cdw env 612))) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s3 : (m6.store 928#256 (cdw env 612)).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
    have hel := words_kept (m' := (m6.store 928#256 (cdw env 612))) hel (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have t96 : (m6.store 928#256 (cdw env 612)).load 864#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t96
    have t128 : (m6.store 928#256 (cdw env 612)).load 896#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t128
    have fr : (m6.store 928#256 (cdw env 612)).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
    have t160 : (m6.store 928#256 (cdw env 612)).load 928#256 = (cdw env 612) := Machine.load_store _ _ _
    generalize m6.store 928#256 (cdw env 612) = m7 at *
    have n960 : (960#256 : Word).toNat = 960 := rfl
    rw [l, show (768#256 : Word) + 192#256 = 960#256 from by decide]
    have l : (m7.store 960#256 (cdw env 644)).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
    have a1 := words_kept (m' := (m7.store 960#256 (cdw env 644))) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s1 : (m7.store 960#256 (cdw env 644)).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
    have a2 := words_kept (m' := (m7.store 960#256 (cdw env 644))) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s2 : (m7.store 960#256 (cdw env 644)).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
    have a3 := words_kept (m' := (m7.store 960#256 (cdw env 644))) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s3 : (m7.store 960#256 (cdw env 644)).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
    have hel := words_kept (m' := (m7.store 960#256 (cdw env 644))) hel (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have t96 : (m7.store 960#256 (cdw env 644)).load 864#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t96
    have t128 : (m7.store 960#256 (cdw env 644)).load 896#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t128
    have t160 : (m7.store 960#256 (cdw env 644)).load 928#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t160
    have fr : (m7.store 960#256 (cdw env 644)).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
    have t192 : (m7.store 960#256 (cdw env 644)).load 960#256 = (cdw env 644) := Machine.load_store _ _ _
    generalize m7.store 960#256 (cdw env 644) = m8 at *
    have n992 : (992#256 : Word).toNat = 992 := rfl
    rw [l, show (768#256 : Word) + 224#256 = 992#256 from by decide]
    have l : (m8.store 992#256 (cdw env 676)).load 256#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans l
    have a1 := words_kept (m' := (m8.store 992#256 (cdw env 676))) a1 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s1 : (m8.store 992#256 (cdw env 676)).load 768#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s1
    have a2 := words_kept (m' := (m8.store 992#256 (cdw env 676))) a2 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s2 : (m8.store 992#256 (cdw env 676)).load 800#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s2
    have a3 := words_kept (m' := (m8.store 992#256 (cdw env 676))) a3 (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have s3 : (m8.store 992#256 (cdw env 676)).load 832#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans s3
    have hel := words_kept (m' := (m8.store 992#256 (cdw env 676))) hel (by omega) fun i i1 i2 => Machine.byte_store_ne _ _ (by omega)
    have t96 : (m8.store 992#256 (cdw env 676)).load 864#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t96
    have t128 : (m8.store 992#256 (cdw env 676)).load 896#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t128
    have t160 : (m8.store 992#256 (cdw env 676)).load 928#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t160
    have t192 : (m8.store 992#256 (cdw env 676)).load 960#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans t192
    have fr : (m8.store 992#256 (cdw env 676)).load 64#256 = _ := (Machine.load_store_ne _ _ (by omega)).trans fr
    have t224 : (m8.store 992#256 (cdw env 676)).load 992#256 = (cdw env 676) := Machine.load_store _ _ _
    generalize m8.store 992#256 (cdw env 676) = m9 at *
    subst c2 c4 c6
    subst c7
    refine h m9 _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_not_lt b2) (Nat.le_of_not_lt b4)
      (Nat.le_of_not_lt b6) (Nat.le_of_not_lt b7) ?_ fr
    rw [ConsLay, l, show (768#256 : Word) + 32#256 = 800#256 from by decide,
      show (768#256 : Word) + 64#256 = 832#256 from by decide,
      show (768#256 : Word) + 96#256 = 864#256 from by decide,
      show (768#256 : Word) + 128#256 = 896#256 from by decide,
      show (768#256 : Word) + 160#256 = 928#256 from by decide,
      show (768#256 : Word) + 192#256 = 960#256 from by decide,
      show (768#256 : Word) + 224#256 = 992#256 from by decide]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, t128, t160, t192, t224⟩
    · rw [Fixed, s1]
      exact ⟨⟨by omega, by omega⟩, a1⟩
    · rw [Fixed, s2]
      exact ⟨⟨by omega, by omega⟩, a2⟩
    · rw [Fixed, s3]
      exact ⟨⟨by omega, by omega⟩, a3⟩
    · rw [Fixed, t96]
      exact ⟨⟨by omega, by omega⟩, hel⟩
  rename_i w14 w15 hlt _ h14 h15
  subst h14 h15
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts,
    show (580#256 : Word).toNat = 580 from rfl] at hlt
  refine fun _ => ⟨k + 1, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [addLit_succ, addLit_succ]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (1504#256 + BitVec.ofNat 256 (32 * j)).toNat = 1504 + 32 * j :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

/-- Where the claims are in the calldata; where the places of their values are, and of their
points. -/
def consCl (env : Env) : ℕ := 4 + (cdw env 708).toNat
def consVals (env : Env) : ℕ := consCl env + (cdw env (consCl env)).toNat
def consPts (env : Env) : ℕ := consCl env + (cdw env (consCl env + 32)).toNat

/-- The claims in the memory: their struct at the slot 608, with the places of the five arrays
of values and of the five points. -/
def ConsCl (env : Env) (m : Machine) (S : ℕ) : Prop :=
  Within (m.load 608#256) 64 S ∧
  Within (m.load (m.load 608#256)) 160 S ∧ Within (m.load (m.load 608#256 + 32#256)) 160 S ∧
  (∀ j, j < 5 → Dyn env m S (m.load (m.load 608#256) + BitVec.ofNat 256 (32 * j))
    (consVals env + (cdw env (consVals env + 32 * j)).toNat)) ∧
  ∀ j, j < 5 → Dyn env m S (m.load (m.load 608#256 + 32#256) + BitVec.ofNat 256 (32 * j))
    (consPts env + (cdw env (consPts env + 32 * j)).toNat)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The claims read into the memory. -/
theorem cons_pre_cl (henv : env.self.funs = funs)
    {x0 x3 x5 x8 x9 x10 x11 x12 x13 x14 x15 : Word} {K : Flow → List Word → Machine → Prop}
    (b2 : (cdw env 708).toNat ≤ 18446744073709551615) (hL : ConsLay env m 1600)
    (hf : m.load 64#256 = 1600#256)
    (h : ∀ (m' : Machine) (y3 y16 y17 y18 : Word),
      ConsLay env m' (free m') → ConsCl env m' (free m') → 1824 ≤ free m' → free m' < 2 ^ 64 →
      K .next [x0, 0#256, cdw env 708, y3, cdw env 740, x5, cdw env 772,
        cdw env (4 + (cdw env 772).toNat), x8, x9, x10, x11, x12, x13, x14, x15, y16, y17, y18,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m') :
    SExecs R env ((consBody.drop 52).take 9) [x0, 0#256, cdw env 708, x3, cdw env 740, x5,
      cdw env 772, cdw env (4 + (cdw env 772).toNat), x8, x9, x10, x11, x12, x13, x14, x15,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m K := by
  simp only [consBody, yesAt, Constraints.main, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have n64 : (64#256 : Word).toNat = 64 := rfl
  have n608 : (608#256 : Word).toNat = 608 := rfl
  have n1600 : (1600#256 : Word).toNat = 1600 := rfl
  have n1664 : (1664#256 : Word).toNat = 1664 := rfl
  have fr0 : free m = 1600 := (congrArg BitVec.toNat hf).trans n1600
  yul_run using henv
  yul_vars
  refine allocate_memory_53352_spec fun _ _ => ?_
  rw [hf, show (1600#256 : Word) + 64#256 = 1664#256 from by decide]
  yul_run using henv
  yul_vars
  rename_i y3 h3 _ _ _ w16 h16 b16
  subst h3
  have n256 : (256#256 : Word).toNat = 256 := rfl
  have t4 : (4#256 + cdw env 708).toNat = consCl env := by
    rw [BitVec.toNat_add, show (4#256 : Word).toNat = 4 from rfl, consCl]
    omega
  rw [t4] at h16
  have c16 : w16 = cdw env (consCl env) := h16
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at b16
  have hv : consVals env = 4 + (cdw env 708).toNat + w16.toNat := by
    rw [consVals, ← c16, consCl]
  have to1 : (cdw env 708 + w16 + 4#256).toNat = consVals env := by
    rw [show (cdw env 708 + w16 + 4#256).toNat = (cdw env 708 + w16).toNat + 4 from
      toNat_addLit (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, hv]
    omega
  have fa : ((m.store 64#256 1664#256).store 608#256 1600#256).load 64#256 = 1664#256 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have la : ((m.store 64#256 1664#256).store 608#256 1600#256).load 608#256 = 1600#256 :=
    Machine.load_store _ _ _
  have La : ConsLay env ((m.store 64#256 1664#256).store 608#256 1600#256) 1600 :=
    hL.same (le_refl _) (by omega)
      (by rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)])
      fun b b1 b2 => by
        rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  clear hL hf fr0
  generalize (m.store 64#256 1664#256).store 608#256 1600#256 = ma at *
  have fra : free ma = 1664 := (congrArg BitVec.toNat fa).trans n1664
  refine abi_decode_array_array_uint256_dyn_spec henv (by omega) (by rw [to1, hv]; omega) ?_
  intro m1 ps1 hp1 e1 fl1 fu1 k1
  rw [fa, to1] at e1
  rw [fa, one_one]
  have l1 : m1.load 608#256 = 1600#256 :=
    (load_kept fun b b1 b2 => k1 b (by omega) (by omega)).trans la
  yul_run using henv
  yul_vars
  rename_i _ _ w17 h17 b17
  rw [l1]
  have t36 : (cdw env 708 + 36#256).toNat = consCl env + 32 := by
    rw [toNat_addLit (by omega), consCl]
    omega
  rw [t36] at h17
  have c17 : w17 = cdw env (consCl env + 32) := h17
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at b17
  have hp : consPts env = 4 + (cdw env 708).toNat + w17.toNat := by
    rw [consPts, ← c17, consCl]
  have to2 : (cdw env 708 + w17 + 4#256).toNat = consPts env := by
    rw [show (cdw env 708 + w17 + 4#256).toNat = (cdw env 708 + w17).toNat + 4 from
      toNat_addLit (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, hp]
    omega
  have n1632 : (1632#256 : Word).toNat = 1632 := rfl
  have f1s : free (m1.store 1600#256 1664#256) = free m1 :=
    congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))
  have l1s : (m1.store 1600#256 1664#256).load 608#256 = 1600#256 :=
    (Machine.load_store_ne _ _ (by omega)).trans l1
  have c0 : (m1.store 1600#256 1664#256).load 1600#256 = 1664#256 := Machine.load_store _ _ _
  have L1s : ConsLay env (m1.store 1600#256 1664#256) 1600 :=
    La.same (le_refl _) (by omega)
      (by rw [Machine.load_store_ne _ _ (by omega),
        load_kept fun b b1 b2 => k1 b (by omega) (by omega)])
      fun b b1 b2 => by
        rw [Machine.byte_store_ne _ _ (by omega)]
        exact k1 b (by omega) (by omega)
  have vals : ∀ j, j < 5 → Dyn env (m1.store 1600#256 1664#256) (free m1)
      (1664#256 + BitVec.ofNat 256 (32 * j))
      (consVals env + (cdw env (consVals env + 32 * j)).toNat) ∧
      1824 ≤ ((m1.store 1600#256 1664#256).load (1664#256 + BitVec.ofNat 256 (32 * j))).toNat :=
    fun j hj => by
      obtain ⟨g1, g2, g3, g4⟩ := e1 j hj
      have tj : (1664#256 + BitVec.ofNat 256 (32 * j)).toNat = 1664 + 32 * j :=
        toNat_addLit (by omega)
      rw [Dyn, Machine.load_store_ne _ _ (by omega), g1]
      exact ⟨⟨⟨by omega, by omega⟩,
        g2.same fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)⟩, by omega⟩
  clear La la fa e1 k1 l1
  generalize hm1s : m1.store 1600#256 1664#256 = m1s at *
  refine abi_decode_array_array_uint256_dyn_spec henv (by omega) (by rw [to2, hp]; omega) ?_
  intro m2 ps2 hp2 e2 fl2 fu2 k2
  rw [to2] at e2
  rw [one_one]
  intro w18 hw18
  subst hw18
  have l2 : m2.load 608#256 = 1600#256 :=
    (load_kept fun b b1 b2 => k2 b (by omega) (by omega)).trans l1s
  yul_run using henv
  yul_vars
  rw [l2, show (1600#256 : Word) + 32#256 = 1632#256 from by decide]
  have fm1s : (m1s.load 64#256).toNat = free m1 := f1s
  have ff : free (m2.store 1632#256 (m1s.load 64#256)) = free m2 :=
    congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))
  have q608 : (m2.store 1632#256 (m1s.load 64#256)).load 608#256 = 1600#256 :=
    (Machine.load_store_ne _ _ (by omega)).trans l2
  have q1600 : (m2.store 1632#256 (m1s.load 64#256)).load 1600#256 = 1664#256 :=
    (Machine.load_store_ne _ _ (by omega)).trans
      ((load_kept fun b b1 b2 => k2 b (by omega) (by omega)).trans c0)
  have q1632 : (m2.store 1632#256 (m1s.load 64#256)).load 1632#256 = m1s.load 64#256 :=
    Machine.load_store _ _ _
  refine h _ _ _ _ _ ?_ ?_ (by rw [ff]; omega) (by rw [ff]; exact fu2)
  · rw [ff]
    refine L1s.same (by omega) (by omega) ?_ fun b b1 b2 => ?_
    · rw [Machine.load_store_ne _ _ (by omega),
        load_kept fun b b1 b2 => k2 b (by omega) (by omega)]
    · rw [Machine.byte_store_ne _ _ (by omega)]
      exact k2 b (by omega) (by omega)
  · rw [ff, ConsCl, q608, q1600, show (1600#256 : Word) + 32#256 = 1632#256 from by decide, q1632]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun j hj => ?_,
      fun j hj => ?_⟩
    · obtain ⟨d1, d2⟩ := vals j hj
      have tj : (1664#256 + BitVec.ofNat 256 (32 * j)).toNat = 1664 + 32 * j :=
        toNat_addLit (by omega)
      have dw := d1.1.2
      refine d1.kept ?_ (by omega) fun b b1 b2 => ?_
      · rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun b b1 b2 => k2 b (by omega) (by omega)]
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact k2 b (by omega) (by omega)
    · obtain ⟨g1, g2, g3, g4⟩ := e2 j hj
      have tj : (m1s.load 64#256 + BitVec.ofNat 256 (32 * j)).toNat =
          (m1s.load 64#256).toNat + 32 * j := toNat_addLit (by omega)
      rw [Dyn, Machine.load_store_ne _ _ (by omega), g1]
      exact ⟨⟨by omega, by omega⟩, g2.same fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)⟩

/-- The claims across a change of the memory that keeps the arguments' bytes. -/
theorem ConsCl.same {m' : Machine} {S S' : ℕ} (h : ConsCl env m S) (hS : S ≤ S')
    (h64 : S < 2 ^ 64) (hl : m'.load 608#256 = m.load 608#256)
    (hk : ∀ b, 768 ≤ b → b < S → m'.byte b = m.byte b) : ConsCl env m' S' := by
  obtain ⟨w, w1, w2, v, p⟩ := h
  have wa := w.1
  have wb := w.2
  have w1a := w1.1
  have w1b := w1.2
  have w2a := w2.1
  have w2b := w2.2
  have e0 : m'.load (m.load 608#256) = m.load (m.load 608#256) :=
    load_kept fun b b1 b2 => hk b (by omega) (by omega)
  have t32 : (m.load 608#256 + 32#256).toNat = (m.load 608#256).toNat + 32 :=
    toNat_addLit (by omega)
  have e1 : m'.load (m.load 608#256 + 32#256) = m.load (m.load 608#256 + 32#256) :=
    load_kept fun b b1 b2 => hk b (by omega) (by omega)
  rw [ConsCl, hl, e0, e1]
  refine ⟨w.mono hS, w1.mono hS, w2.mono hS, fun j hj => ?_, fun j hj => ?_⟩
  · have d := v j hj
    have da := d.1.1
    have db := d.1.2
    have tj : (m.load (m.load 608#256) + BitVec.ofNat 256 (32 * j)).toNat =
        (m.load (m.load 608#256)).toNat + 32 * j := toNat_addLit (by omega)
    exact d.kept (load_kept fun b b1 b2 => hk b (by omega) (by omega)) hS
      fun b b1 b2 => hk b (by omega) (by omega)
  · have d := p j hj
    have da := d.1.1
    have db := d.1.2
    have tj : (m.load (m.load 608#256 + 32#256) + BitVec.ofNat 256 (32 * j)).toNat =
        (m.load (m.load 608#256 + 32#256)).toNat + 32 * j := toNat_addLit (by omega)
    exact d.kept (load_kept fun b b1 b2 => hk b (by omega) (by omega)) hS
      fun b b1 b2 => hk b (by omega) (by omega)

/-- Where the challenges are in the calldata. -/
def consCh (env : Env) : ℕ := 4 + (cdw env 740).toNat

/-- The challenges in the memory: their struct at the slot 384. -/
def ConsCh (env : Env) (m : Machine) (S : ℕ) : Prop :=
  Within (m.load 384#256) 160 S ∧ m.load (m.load 384#256) = cdw env (consCh env) ∧
  Dyn env m S (m.load 384#256 + 32#256) (consCh env + (cdw env (consCh env + 32)).toNat) ∧
  Dyn env m S (m.load 384#256 + 64#256) (consCh env + (cdw env (consCh env + 64)).toNat) ∧
  m.load (m.load 384#256 + 96#256) = cdw env (consCh env + 96) ∧
  m.load (m.load 384#256 + 128#256) = cdw env (consCh env + 128)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The challenges and the point read into the memory, and the variables `evaluate` keeps in
the memory set. -/
theorem cons_pre_ch (henv : env.self.funs = funs)
    {x0 x3 x5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Word}
    {K : Flow → List Word → Machine → Prop}
    (b4 : (cdw env 740).toNat ≤ 18446744073709551615)
    (b6 : (cdw env 772).toNat ≤ 18446744073709551615)
    (hL : ConsLay env m (free m)) (hC : ConsCl env m (free m)) (hfl : 1824 ≤ free m)
    (hfu : free m < 2 ^ 64)
    (h : ∀ (m' : Machine) (y5 y19 y20 y21 y22 y23 : Word),
      ConsLay env m' (free m') → ConsCl env m' (free m') → ConsCh env m' (free m') →
      Dyn env m' (free m') 640#256 (4 + (cdw env 772).toNat) → free m' < 2 ^ 64 →
      m'.load 224#256 = m'.load 64#256 → m'.load 416#256 = 0#256 → m'.load 288#256 = packed 1 →
      m'.load 512#256 = packed 1 → m'.load 672#256 = 0#256 → m'.load 448#256 = 0#256 →
      K .next [x0, 0#256, cdw env 708, x3, cdw env 740, y5, cdw env 772,
        cdw env (4 + (cdw env 772).toNat), x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        y19, y20, y21, y22, y23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m') :
    SExecs R env ((consBody.drop 61).take 27) [x0, 0#256, cdw env 708, x3, cdw env 740, x5,
      cdw env 772, cdw env (4 + (cdw env 772).toNat), x8, x9, x10, x11, x12, x13, x14, x15,
      x16, x17, x18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m K := by
  simp only [consBody, yesAt, Constraints.main, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have n64 : (64#256 : Word).toNat = 64 := rfl
  have n384 : (384#256 : Word).toNat = 384 := rfl
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hS0 : free m < 2 ^ 64 := hfu
  have n256 : (256#256 : Word).toNat = 256 := rfl
  have n608 : (608#256 : Word).toNat = 608 := rfl
  have tF : ∀ c : ℕ, c ≤ 160 → (m.load 64#256 + BitVec.ofNat 256 c).toNat = free m + c :=
    fun c hc => toNat_addLit (by omega)
  have tF32 := tF 32 (by omega)
  have tF64 := tF 64 (by omega)
  have tF96 := tF 96 (by omega)
  have tF128 := tF 128 (by omega)
  have tF160 := tF 160 (by omega)
  have tc : ∀ c : ℕ, c ≤ 200 → (cdw env 740 + BitVec.ofNat 256 c).toNat = (cdw env 740).toNat + c :=
    fun c hc => toNat_addLit (by omega)
  have t4 : (4#256 + cdw env 740).toNat = consCh env := by
    rw [BitVec.toNat_add, show (4#256 : Word).toNat = 4 from rfl, consCh]
    omega
  have e0 : (m.store 384#256 0#256).load 64#256 = m.load 64#256 :=
    Machine.load_store_ne _ _ (by omega)
  have e1 : ((m.store 384#256 0#256).store 384#256 (m.load 64#256)).load 384#256 = m.load 64#256 :=
    Machine.load_store _ _ _
  yul_run using henv
  yul_vars
  rename_i y5 h5 _ _ _ _ w19 h19 _ _ _ w20 _ _ h20 b20
  rw [e0, e1] at h19
  subst h5 h19
  rw [e0, show (((m.store 384#256 0#256).store 384#256 (m.load 64#256)).store 64#256
    (m.load 64#256 + 160#256)).load 384#256 = m.load 64#256 from by
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store], t4]
  rw [show wordOfBytes (readBytes env.calldata (consCh env) 32) = cdw env (consCh env) from rfl]
  rw [tc 36 (by omega)] at h20
  have c20 : w20 = cdw env (consCh env + 32) := by
    rw [h20, consCh, show 4 + (cdw env 740).toNat + 32 = (cdw env 740).toNat + 36 by omega]
    rfl
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at b20
  have to1 : (cdw env 740 + w20 + 4#256).toNat = consCh env + w20.toNat := by
    rw [show (cdw env 740 + w20 + 4#256).toNat = (cdw env 740 + w20).toNat + 4 from
      toNat_addLit (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, consCh]
    omega
  clear e0 e1 h20
  have L := hL
  have C := hC
  clear hL hC
  have L := L.same (m' := (m.store 384#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m.store 384#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  generalize m.store 384#256 0#256 = ma0 at *
  have L := L.same (m' := (ma0.store 384#256 (m.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (ma0.store 384#256 (m.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 : (ma0.store 384#256 (m.load 64#256)).load 384#256 = (m.load 64#256) := Machine.load_store _ _ _
  generalize ma0.store 384#256 (m.load 64#256) = ma1 at *
  have L := L.same (m' := (ma1.store 64#256 (m.load 64#256 + 160#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (ma1.store 64#256 (m.load 64#256 + 160#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne ma1 (p := 64#256) (m.load 64#256 + 160#256) (by omega)).trans q384
  have fr : (ma1.store 64#256 (m.load 64#256 + 160#256)).load 64#256 = (m.load 64#256 + 160#256) := Machine.load_store _ _ _
  generalize ma1.store 64#256 (m.load 64#256 + 160#256) = ma2 at *
  have L := L.same (m' := (ma2.store (m.load 64#256) (cdw env (consCh env)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (ma2.store (m.load 64#256) (cdw env (consCh env)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne ma2 (p := (m.load 64#256)) (cdw env (consCh env)) (by omega)).trans q384
  have fr := (Machine.load_store_ne ma2 (p := (m.load 64#256)) (cdw env (consCh env)) (by omega)).trans fr
  have g0 : (ma2.store (m.load 64#256) (cdw env (consCh env))).load (m.load 64#256) = (cdw env (consCh env)) := Machine.load_store _ _ _
  generalize ma2.store (m.load 64#256) (cdw env (consCh env)) = ma at *
  have fra : free ma = free m + 160 := (congrArg BitVec.toNat fr).trans tF160
  refine abi_decode_array_uint256_dyn_b_spec henv (by omega) (by rw [to1, consCh]; omega) ?_
  intro m1 _ A1 fr1 fu1 k1
  rw [to1, c20] at A1 fr1
  rw [fr, one_one]
  intro w21 hw21
  subst hw21
  have L := L.same (m' := m1) (le_refl _) hS0 (load_kept fun b b1 b2 => k1 b (by omega) (by omega))
    fun b b1 b2 => k1 b (by omega) (by omega)
  have C := C.same (m' := m1) (le_refl _) hS0 (load_kept fun b b1 b2 => k1 b (by omega) (by omega))
    fun b b1 b2 => k1 b (by omega) (by omega)
  have q384 := (load_kept (m' := m1) fun b b1 b2 => k1 b (by omega) (by omega)).trans q384
  have g0 := (load_kept (m' := m1) fun b b1 b2 => k1 b (by omega) (by omega)).trans g0
  yul_run using henv
  yul_vars
  rename_i _ _ w22 h22 b22
  rw [q384]
  rw [tc 68 (by omega)] at h22
  have c22 : w22 = cdw env (consCh env + 64) := by
    rw [h22, consCh, show 4 + (cdw env 740).toNat + 64 = (cdw env 740).toNat + 68 by omega]
    rfl
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at b22
  have to2 : (cdw env 740 + w22 + 4#256).toNat = consCh env + w22.toNat := by
    rw [show (cdw env 740 + w22 + 4#256).toNat = (cdw env 740 + w22).toNat + 4 from
      toNat_addLit (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, consCh]
    omega
  clear h22
  rw [fr] at A1
  have len1 := cdArr_length env (consCh env + (cdw env (consCh env + 32)).toNat)
  have fr1' : free m1 = free m + 192 +
      32 * (cdw env (consCh env + (cdw env (consCh env + 32)).toNat)).toNat := by omega
  clear fr1 fra fr k1
  have fr1s : free (m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256)) = free m1 :=
    congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))
  have L := L.same (m' := (m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne m1 (p := (m.load 64#256 + 32#256)) (m.load 64#256 + 160#256) (by omega)).trans q384
  have g0 := (Machine.load_store_ne m1 (p := (m.load 64#256 + 32#256)) (m.load 64#256 + 160#256) (by omega)).trans g0
  have A1 := A1.same (m' := (m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 : (m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256)).load (m.load 64#256 + 32#256) = (m.load 64#256 + 160#256) := Machine.load_store _ _ _
  generalize m1.store (m.load 64#256 + 32#256) (m.load 64#256 + 160#256) = m1s at *
  have hP2 : (m1s.load 64#256).toNat = free m1 := fr1s
  refine abi_decode_array_uint256_dyn_b_spec henv (by omega) (by rw [to2, consCh]; omega) ?_
  intro m2 _ A2 fr2 fu2 k2
  rw [to2, c22] at A2 fr2
  rw [one_one]
  intro w23 hw23
  subst hw23
  have L := L.same (m' := m2) (le_refl _) hS0 (load_kept fun b b1 b2 => k2 b (by omega) (by omega))
    fun b b1 b2 => k2 b (by omega) (by omega)
  have C := C.same (m' := m2) (le_refl _) hS0 (load_kept fun b b1 b2 => k2 b (by omega) (by omega))
    fun b b1 b2 => k2 b (by omega) (by omega)
  have q384 := (load_kept (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)).trans q384
  have g0 := (load_kept (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)).trans g0
  have A1 := A1.same (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)
  have q1 := (load_kept (m' := m2) fun b b1 b2 => k2 b (by omega) (by omega)).trans q1
  have len2 := cdArr_length env (consCh env + (cdw env (consCh env + 64)).toNat)
  yul_run using henv
  yul_vars
  rw [q384, tc 100 (by omega), tc 132 (by omega),
    show wordOfBytes (readBytes env.calldata ((cdw env 740).toNat + 100) 32) =
      cdw env (consCh env + 96) from by
        rw [consCh, show 4 + (cdw env 740).toNat + 96 = (cdw env 740).toNat + 100 by omega]
        rfl,
    show wordOfBytes (readBytes env.calldata ((cdw env 740).toNat + 132) 32) =
      cdw env (consCh env + 128) from by
        rw [consCh, show 4 + (cdw env 740).toNat + 128 = (cdw env 740).toNat + 132 by omega]
        rfl]
  have frn : free m2 = free m1 + 32 +
      32 * (cdw env (consCh env + (cdw env (consCh env + 64)).toNat)).toNat := by omega
  clear fr2 k2 fr1s
  have L := L.same (m' := (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne m2 (p := (m.load 64#256 + 64#256)) (m1s.load 64#256) (by omega)).trans q384
  have g0 := (Machine.load_store_ne m2 (p := (m.load 64#256 + 64#256)) (m1s.load 64#256) (by omega)).trans g0
  have A1 := A1.same (m' := (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne m2 (p := (m.load 64#256 + 64#256)) (m1s.load 64#256) (by omega)).trans q1
  have A2 := A2.same (m' := (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have frn : free (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256)) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn
  have q2 : (m2.store (m.load 64#256 + 64#256) (m1s.load 64#256)).load (m.load 64#256 + 64#256) = (m1s.load 64#256) := Machine.load_store _ _ _
  generalize m2.store (m.load 64#256 + 64#256) (m1s.load 64#256) = m2s at *
  rw [q384]
  have L := L.same (m' := (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne m2s (p := (m.load 64#256 + 96#256)) (cdw env (consCh env + 96)) (by omega)).trans q384
  have g0 := (Machine.load_store_ne m2s (p := (m.load 64#256 + 96#256)) (cdw env (consCh env + 96)) (by omega)).trans g0
  have A1 := A1.same (m' := (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96)))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne m2s (p := (m.load 64#256 + 96#256)) (cdw env (consCh env + 96)) (by omega)).trans q1
  have A2 := A2.same (m' := (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96)))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne m2s (p := (m.load 64#256 + 96#256)) (cdw env (consCh env + 96)) (by omega)).trans q2
  have frn : free (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96))) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn
  have q96 : (m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96))).load (m.load 64#256 + 96#256) = (cdw env (consCh env + 96)) := Machine.load_store _ _ _
  generalize m2s.store (m.load 64#256 + 96#256) (cdw env (consCh env + 96)) = m3 at *
  rw [q384]
  have L := L.same (m' := (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128)))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne m3 (p := (m.load 64#256 + 128#256)) (cdw env (consCh env + 128)) (by omega)).trans q384
  have g0 := (Machine.load_store_ne m3 (p := (m.load 64#256 + 128#256)) (cdw env (consCh env + 128)) (by omega)).trans g0
  have A1 := A1.same (m' := (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128)))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne m3 (p := (m.load 64#256 + 128#256)) (cdw env (consCh env + 128)) (by omega)).trans q1
  have A2 := A2.same (m' := (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128)))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne m3 (p := (m.load 64#256 + 128#256)) (cdw env (consCh env + 128)) (by omega)).trans q2
  have q96 := (Machine.load_store_ne m3 (p := (m.load 64#256 + 128#256)) (cdw env (consCh env + 128)) (by omega)).trans q96
  have frn : free (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128))) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn
  have q128 : (m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128))).load (m.load 64#256 + 128#256) = (cdw env (consCh env + 128)) := Machine.load_store _ _ _
  generalize m3.store (m.load 64#256 + 128#256) (cdw env (consCh env + 128)) = m4 at *
  have t36 : (cdw env 772 + 36#256).toNat = 4 + (cdw env 772).toNat + 32 := by
    rw [toNat_addLit (by omega)]
    omega
  refine abi_decode_available_length_array_uint256_dyn_b_spec henv (by omega) (by omega) ?_
  intro m5 _ A3 fr3 fu3 k3
  rw [t36] at A3
  have A3 : Arr m5 (m4.load 64#256) (cdArr env (4 + (cdw env 772).toNat)) := A3
  have len3 := cdArr_length env (4 + (cdw env 772).toNat)
  have hP3 : (m4.load 64#256).toNat = free m4 := rfl
  rw [one_one]
  have L := L.same (m' := m5) (le_refl _) hS0 (load_kept fun b b1 b2 => k3 b (by omega) (by omega))
    fun b b1 b2 => k3 b (by omega) (by omega)
  have C := C.same (m' := m5) (le_refl _) hS0 (load_kept fun b b1 b2 => k3 b (by omega) (by omega))
    fun b b1 b2 => k3 b (by omega) (by omega)
  have q384 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans q384
  have g0 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans g0
  have A1 := A1.same (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)
  have q1 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans q1
  have A2 := A2.same (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)
  have q2 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans q2
  have q96 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans q96
  have q128 := (load_kept (m' := m5) fun b b1 b2 => k3 b (by omega) (by omega)).trans q128
  yul_run using henv
  have frn5 : free m5 = free m4 + 32 + 32 * (cdw env (4 + (cdw env 772).toNat)).toNat := fr3
  have n640 : (640#256 : Word).toNat = 640 := rfl
  have n416 : (416#256 : Word).toNat = 416 := rfl
  have n224 : (224#256 : Word).toNat = 224 := rfl
  have n288 : (288#256 : Word).toNat = 288 := rfl
  have n512 : (512#256 : Word).toNat = 512 := rfl
  have n672 : (672#256 : Word).toNat = 672 := rfl
  have n448 : (448#256 : Word).toNat = 448 := rfl
  have L := L.same (m' := (m5.store 640#256 (m4.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (m5.store 640#256 (m4.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans q384
  have g0 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans g0
  have A1 := A1.same (m' := (m5.store 640#256 (m4.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans q1
  have A2 := A2.same (m' := (m5.store 640#256 (m4.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans q2
  have q96 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans q96
  have q128 := (Machine.load_store_ne m5 (p := 640#256) (m4.load 64#256) (by omega)).trans q128
  have A3 := A3.same (m' := (m5.store 640#256 (m4.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have frn5 : free (m5.store 640#256 (m4.load 64#256)) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q640 : (m5.store 640#256 (m4.load 64#256)).load 640#256 = (m4.load 64#256) := Machine.load_store _ _ _
  generalize m5.store 640#256 (m4.load 64#256) = n1 at *
  have L := L.same (m' := (n1.store 416#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n1.store 416#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n1.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n1.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n1.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n1 (p := 416#256) 0#256 (by omega)).trans q640
  have frn5 : free (n1.store 416#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  generalize n1.store 416#256 0#256 = n2 at *
  have L := L.same (m' := (n2.store 416#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n2.store 416#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n2.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n2.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n2.store 416#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n2 (p := 416#256) 0#256 (by omega)).trans q640
  have frn5 : free (n2.store 416#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q416 : (n2.store 416#256 0#256).load 416#256 = 0#256 := Machine.load_store _ _ _
  generalize n2.store 416#256 0#256 = n3 at *
  have f64 : n3.load 64#256 = n3.load 64#256 := rfl
  have L := L.same (m' := (n3.store 224#256 (n3.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n3.store 224#256 (n3.load 64#256))) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q384
  have g0 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans g0
  have A1 := A1.same (m' := (n3.store 224#256 (n3.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q1
  have A2 := A2.same (m' := (n3.store 224#256 (n3.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q2
  have q96 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q96
  have q128 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q128
  have A3 := A3.same (m' := (n3.store 224#256 (n3.load 64#256))) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q640
  have q416 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans q416
  have f64 := (Machine.load_store_ne n3 (p := 224#256) (n3.load 64#256) (by omega)).trans f64
  have frn5 : free (n3.store 224#256 (n3.load 64#256)) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q224 : (n3.store 224#256 (n3.load 64#256)).load 224#256 = (n3.load 64#256) := Machine.load_store _ _ _
  generalize n3.store 224#256 (n3.load 64#256) = n4 at *
  have L := L.same (m' := (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n4 (p := 288#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q224
  have frn5 : free (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q288 : (n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256).load 288#256 = 26959946667150639794667015087019630673637144422540572481103610249216#256 := Machine.load_store _ _ _
  generalize n4.store 288#256 26959946667150639794667015087019630673637144422540572481103610249216#256 = n5 at *
  rw [q288]
  have L := L.same (m' := (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q224
  have q288 := (Machine.load_store_ne n5 (p := 512#256) 26959946667150639794667015087019630673637144422540572481103610249216#256 (by omega)).trans q288
  have frn5 : free (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q512 : (n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256).load 512#256 = 26959946667150639794667015087019630673637144422540572481103610249216#256 := Machine.load_store _ _ _
  generalize n5.store 512#256 26959946667150639794667015087019630673637144422540572481103610249216#256 = n6 at *
  have L := L.same (m' := (n6.store 672#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n6.store 672#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n6.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n6.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n6.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q224
  have q288 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q288
  have q512 := (Machine.load_store_ne n6 (p := 672#256) 0#256 (by omega)).trans q512
  have frn5 : free (n6.store 672#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  generalize n6.store 672#256 0#256 = n7 at *
  have L := L.same (m' := (n7.store 672#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n7.store 672#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n7.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n7.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n7.store 672#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q224
  have q288 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q288
  have q512 := (Machine.load_store_ne n7 (p := 672#256) 0#256 (by omega)).trans q512
  have frn5 : free (n7.store 672#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q672 : (n7.store 672#256 0#256).load 672#256 = 0#256 := Machine.load_store _ _ _
  generalize n7.store 672#256 0#256 = n8 at *
  have L := L.same (m' := (n8.store 448#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n8.store 448#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n8.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n8.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n8.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q224
  have q288 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q288
  have q512 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q512
  have q672 := (Machine.load_store_ne n8 (p := 448#256) 0#256 (by omega)).trans q672
  have frn5 : free (n8.store 448#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  generalize n8.store 448#256 0#256 = n9 at *
  have L := L.same (m' := (n9.store 448#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have C := C.same (m' := (n9.store 448#256 0#256)) (le_refl _) hS0 (Machine.load_store_ne _ _ (by omega))
    fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q384 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q384
  have g0 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans g0
  have A1 := A1.same (m' := (n9.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q1 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q1
  have A2 := A2.same (m' := (n9.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q2 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q2
  have q96 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q96
  have q128 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q128
  have A3 := A3.same (m' := (n9.store 448#256 0#256)) fun b b1 b2 => Machine.byte_store_ne _ _ (by omega)
  have q640 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q640
  have q416 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q416
  have f64 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans f64
  have q224 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q224
  have q288 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q288
  have q512 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q512
  have q672 := (Machine.load_store_ne n9 (p := 448#256) 0#256 (by omega)).trans q672
  have frn5 : free (n9.store 448#256 0#256) = _ := (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans frn5
  have q448 : (n9.store 448#256 0#256).load 448#256 = 0#256 := Machine.load_store _ _ _
  generalize n9.store 448#256 0#256 = nF at *
  clear * - h L C q384 g0 A1 q1 A2 q2 q96 q128 A3 q640 q416 f64 q224 q288 q512 q672 frn5 q448 hS0 hfl fr1' frn hP2 hP3 fu3 fr3 len1 len2 len3 tF160 tF32 tF64 hfm
  refine h nF _ _ _ _ _ _ (L.same (by omega) hS0 rfl fun _ _ _ => rfl)
    (C.same (by omega) hS0 rfl fun _ _ _ => rfl) ?_ ?_ (by omega) (q224.trans f64.symm) q416
    (q288.trans packed_one.symm) (q512.trans packed_one.symm) q672 q448
  · rw [ConsCh, q384]
    refine ⟨⟨by omega, by omega⟩, g0, ?_, ?_, q96, q128⟩
    · rw [Dyn, q1]
      exact ⟨⟨by omega, by omega⟩, A1⟩
    · rw [Dyn, q2]
      exact ⟨⟨by omega, by omega⟩, A2⟩
  · rw [Dyn, q640]
    exact ⟨⟨by omega, by omega⟩, A3⟩

/-- The arguments of `evaluate` in the memory, and the variables it keeps there at their first
values: the sum and the count of padded coordinates at zero, the power of `α` and the padding
at one, the turn at zero, and the memory to give back at the free pointer. -/
structure ConsStart (env : Env) (m : Machine) : Prop where
  lay : ConsLay env m (free m)
  cl : ConsCl env m (free m)
  ch : ConsCh env m (free m)
  pt : Dyn env m (free m) 640#256 (4 + (cdw env 772).toNat)
  free : free m < 2 ^ 64
  scratch : m.load 224#256 = m.load 64#256
  total : m.load 416#256 = 0#256
  alpha : m.load 288#256 = packed 1
  padding : m.load 512#256 = packed 1
  padded : m.load 672#256 = 0#256
  turn : m.load 448#256 = 0#256

set_option maxRecDepth 8000 in
/-- `evaluate` up to its loop over the sections: the arguments read. -/
theorem cons_pre (henv : env.self.funs = funs) (hf : m.load 64#256 = 768#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (m' : Machine) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 : Word), ConsStart env m' →
      K .next [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m') :
    SExecs R env (consBody.take 88) (List.replicate 493 0) m K := by
  refine SExecs.split 52 ?_
  rw [List.take_take, show min 52 88 = 52 from rfl]
  refine cons_pre_lay henv hf ?_
  intro m1 x0 x3 x5 x8 x9 x10 x11 x12 x13 x14 x15 b2 b4 b6 _ hL f1
  rw [andThen_next]
  refine SExecs.split 9 ?_
  rw [List.drop_take, List.take_take, show min 9 (88 - 52) = 9 from rfl]
  refine cons_pre_cl henv b2 hL f1 ?_
  intro m2 y3 y16 y17 y18 hL2 hC2 fl2 fu2
  rw [andThen_next, show List.drop 9 (List.take (88 - 52) (List.drop 52 consBody)) =
    (consBody.drop 61).take 27 from by rw [List.drop_take, List.drop_drop]]
  refine cons_pre_ch henv b4 b6 hL2 hC2 fl2 fu2 ?_
  intro m3 y5 y19 y20 y21 y22 y23 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  exact h m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩

end ZkEvm

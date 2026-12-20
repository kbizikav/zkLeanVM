module

public import LeanVM.Terminal.Rom
public import LeanVM.Terminal.Prog

@[expose] public section

/-!
# Bytes, limbs and digests

What the Fiat-Shamir argument needs of the terminal transcript's encodings:

* field elements as bytes are read back (`flatMap_leBytes_inj`, `flatMap_beBytes_inj`): a string
  hashed holds one list of elements;
* a digest's eight limbs hold its first 30 bytes (`encode240_inj`), and the bytes a node hashes
  for a child hold the child's limbs (`decode240_inj`);
* 32 uniform bytes are a uniform digest (`ex_uniformBytes`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-! ## Bytes as a number -/

theorem natOfBE_foldl : ∀ (bs : List UInt8) (a : ℕ),
    bs.foldl (fun acc b => 256 * acc + b.toNat) a = a * 256 ^ bs.length + natOfBE bs
  | [], a => by simp [natOfBE]
  | b :: bs, a => by
    show bs.foldl _ (256 * a + b.toNat)
      = a * 256 ^ (bs.length + 1) + bs.foldl _ (256 * 0 + b.toNat)
    rw [natOfBE_foldl bs, natOfBE_foldl bs]
    ring

theorem natOfBE_cons (b : UInt8) (bs : List UInt8) :
    natOfBE (b :: bs) = b.toNat * 256 ^ bs.length + natOfBE bs := by
  show bs.foldl _ (256 * 0 + b.toNat) = _
  rw [natOfBE_foldl]
  ring

theorem natOfBE_lt : ∀ bs : List UInt8, natOfBE bs < 256 ^ bs.length
  | [] => by simp [natOfBE]
  | b :: bs => by
    have h1 := natOfBE_lt bs
    have h2 : b.toNat < 256 := b.toNat_lt
    rw [natOfBE_cons, List.length_cons, pow_succ]
    nlinarith

theorem natOfBE_inj : ∀ {a b : List UInt8}, a.length = b.length → natOfBE a = natOfBE b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: as, y :: bs, h, e => by
    have hl : as.length = bs.length := by simpa using h
    have hpos : 0 < 256 ^ bs.length := by positivity
    rw [natOfBE_cons, natOfBE_cons, hl] at e
    have ha := natOfBE_lt as
    rw [hl] at ha
    have hb := natOfBE_lt bs
    have e1 : natOfBE as = natOfBE bs := by
      have := congrArg (· % 256 ^ bs.length) e
      simpa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        using this
    have e2 : x.toNat = y.toNat := by
      rw [e1] at e
      exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel e)
    rw [UInt8.toNat_inj.mp e2, natOfBE_inj hl e1]

theorem length_beOfNat (len n : ℕ) : (beOfNat len n).length = len := by simp [beOfNat]

theorem beOfNat_succ (len n : ℕ) :
    beOfNat (len + 1) n = UInt8.ofNat (n / 256 ^ len % 256) :: beOfNat len n := by
  rw [beOfNat, List.range_succ_eq_map, List.map_cons, List.map_map, beOfNat]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun k _ => ?_)
  show UInt8.ofNat (n / 256 ^ (len + 1 - 1 - (k + 1)) % 256) = _
  rw [show len + 1 - 1 - (k + 1) = len - 1 - k by omega]

theorem natOfBE_beOfNat : ∀ len n : ℕ, natOfBE (beOfNat len n) = n % 256 ^ len
  | 0, n => by simp [beOfNat, natOfBE, Nat.mod_one]
  | len + 1, n => by
    rw [beOfNat_succ, natOfBE_cons, length_beOfNat, natOfBE_beOfNat len n, Nat.mod_pow_succ]
    simp [Nat.mul_comm, Nat.add_comm]

theorem beOfNat_inj {len n n' : ℕ} (hn : n < 256 ^ len) (hn' : n' < 256 ^ len)
    (h : beOfNat len n = beOfNat len n') : n = n' := by
  have := congrArg natOfBE h
  rwa [natOfBE_beOfNat, natOfBE_beOfNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this

/-! ## Limbs -/

/-- Four limbs of 30 bits of a number, the most significant first. -/
def limbs4 (packed : ℕ) : List F :=
  (List.range 4).map fun limb => natToF (packed / 2 ^ (30 * (3 - limb)) % 2 ^ 30)

theorem encode240_eq (d : List UInt8) :
    encode240 d = limbs4 (natOfBE (d.take 15)) ++ limbs4 (natOfBE ((d.drop 15).take 15)) := by
  simp [encode240, limbs4, List.range_succ]

theorem P_eq : P = 2130706433 := rfl

theorem natToF_inj_lt {a b : ℕ} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) (h : natToF a = natToF b) :
    a = b := by
  have hP : 2 ^ 30 < P := by rw [P_eq]; norm_num
  have := congrArg Fin.val h
  simp only [natToF] at this
  rwa [Nat.mod_eq_of_lt (lt_trans ha hP), Nat.mod_eq_of_lt (lt_trans hb hP)] at this

theorem limbs4_inj {p q : ℕ} (hp : p < 2 ^ 120) (hq : q < 2 ^ 120) (h : limbs4 p = limbs4 q) :
    p = q := by
  simp only [limbs4, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have m : ∀ n : ℕ, n % 2 ^ 30 < 2 ^ 30 := fun n => Nat.mod_lt _ (by norm_num)
  have h0 := natToF_inj_lt (m _) (m _) h0
  have h1 := natToF_inj_lt (m _) (m _) h1
  have h2 := natToF_inj_lt (m _) (m _) h2
  have h3 := natToF_inj_lt (m _) (m _) h3
  norm_num at h0 h1 h2 h3 hp hq
  omega

/-- **A digest's limbs hold its first 30 bytes.** -/
theorem encode240_inj {d d' : List UInt8} (h : d.length = 32) (h' : d'.length = 32)
    (e : encode240 d = encode240 d') : d.take 30 = d'.take 30 := by
  rw [encode240_eq, encode240_eq] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [limbs4])
  have l1 : (d.take 15).length = 15 := by simp [h]
  have l1' : (d'.take 15).length = 15 := by simp [h']
  have l2 : ((d.drop 15).take 15).length = 15 := by simp [h]
  have l2' : ((d'.drop 15).take 15).length = 15 := by simp [h']
  have b1 := natOfBE_lt (d.take 15)
  have b1' := natOfBE_lt (d'.take 15)
  have b2 := natOfBE_lt ((d.drop 15).take 15)
  have b2' := natOfBE_lt ((d'.drop 15).take 15)
  rw [l1] at b1
  rw [l1'] at b1'
  rw [l2] at b2
  rw [l2'] at b2'
  have t1 := natOfBE_inj (l1.trans l1'.symm) (limbs4_inj (by norm_num at b1 ⊢; exact b1)
    (by norm_num at b1' ⊢; exact b1') e1)
  have t2 := natOfBE_inj (l2.trans l2'.symm) (limbs4_inj (by norm_num at b2 ⊢; exact b2)
    (by norm_num at b2' ⊢; exact b2') e2)
  rw [show 30 = 15 + 15 from rfl, List.take_add, List.take_add, t1, t2]

theorem exists_eight {l : List F} (h : l.length = 8) :
    ∃ a b c d e f g i, l = [a, b, c, d, e, f, g, i] :=
  match l, h with
  | [a, b, c, d, e, f, g, i], _ => ⟨a, b, c, d, e, f, g, i, rfl⟩

/-- The number four limbs hold. -/
def pack4 (l : List F) : ℕ := l.foldl (fun acc x => 2 ^ 30 * acc + x.val) 0

theorem decode240_eq {l : List UInt8} {limbs : List F} (h : decode240 limbs = some l) :
    limbs.length = 8 ∧ (∀ x ∈ limbs, x.val < 2 ^ 30) ∧
      l = beOfNat 15 (pack4 (limbs.take 4)) ++ beOfNat 15 (pack4 ((limbs.drop 4).take 4))
        ++ [0, 0] := by
  unfold decode240 at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    refine ⟨hc.1, fun x hx => by simpa using hc.2 x hx, ?_⟩
    rw [← Option.some.inj h]
    simp [pack4, List.range_succ]
  · exact absurd h (by simp)

/-- **The bytes a node hashes for a child hold the child's limbs.** -/
theorem decode240_inj {a b : List F} {l : List UInt8} (ha : decode240 a = some l)
    (hb : decode240 b = some l) : a = b := by
  obtain ⟨la, va, ea⟩ := decode240_eq ha
  obtain ⟨lb, vb, eb⟩ := decode240_eq hb
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := exists_eight la
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := exists_eight lb
  have e := ea.symm.trans eb
  have e' := List.append_cancel_right e
  obtain ⟨e1, e2⟩ := List.append_inj e' (by rw [length_beOfNat, length_beOfNat])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at va vb
  simp only [pack4, List.take, List.drop, List.foldl_cons, List.foldl_nil] at e1 e2
  have h1 := beOfNat_inj (by norm_num; omega) (by norm_num; omega) e1
  have h2 := beOfNat_inj (by norm_num; omega) (by norm_num; omega) e2
  have : a0.val = b0.val ∧ a1.val = b1.val ∧ a2.val = b2.val ∧ a3.val = b3.val
      ∧ a4.val = b4.val ∧ a5.val = b5.val ∧ a6.val = b6.val ∧ a7.val = b7.val := by
    norm_num at h1 h2 va vb
    omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := this
  rw [Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext h4, Fin.ext h5, Fin.ext h6,
    Fin.ext h7]

/-- A digest's limbs are limbs a node can hash. -/
theorem decode240_encode240_isSome (d : List UInt8) : (decode240 (encode240 d)).isSome := by
  have hlen : (encode240 d).length = 8 := by simp [encode240_eq, limbs4]
  have hall : ∀ x ∈ encode240 d, x.val < 2 ^ 30 := by
    intro x hx
    rw [encode240_eq, List.mem_append] at hx
    have hP := P_eq
    rcases hx with hx | hx <;>
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      show _ % 2 ^ 30 % P < 2 ^ 30
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))
  unfold decode240
  rw [ite_eq_left (by
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨hlen, fun x hx => by simpa using hall x hx⟩)]
  rfl

/-! ## Field elements as bytes -/

theorem leBytes_inj {x y : F} (h : leBytes x = leBytes y) : x = y := by
  simp only [leBytes, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have t0 := congrArg UInt8.toNat h0
  have t1 := congrArg UInt8.toNat h1
  have t2 := congrArg UInt8.toNat h2
  have t3 := congrArg UInt8.toNat h3
  simp only [UInt8.toNat_ofNat'] at t0 t1 t2 t3
  have hx := x.isLt
  have hy := y.isLt
  have := P_eq
  apply Fin.ext
  norm_num at t0 t1 t2 t3
  omega

theorem length_leBytes (x : F) : (leBytes x).length = 4 := by simp [leBytes]

theorem flatMap_leBytes_inj : ∀ {a b : List F}, a.flatMap leBytes = b.flatMap leBytes → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by
    have := congrArg List.length h
    simp [length_leBytes] at this
    exact absurd this (by omega)
  | x :: a, [], h => by
    have := congrArg List.length h
    simp [length_leBytes] at this
  | x :: a, y :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_leBytes, length_leBytes])
    rw [leBytes_inj h1, flatMap_leBytes_inj h2]

theorem beBytes_inj {x y : F} (h : beBytes x = beBytes y) : x = y :=
  leBytes_inj (List.reverse_injective h)

theorem flatMap_beBytes_inj : ∀ {a b : List F}, a.flatMap beBytes = b.flatMap beBytes → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by
    have := congrArg List.length h
    simp [beBytes, length_leBytes] at this
    exact absurd this (by omega)
  | x :: a, [], h => by
    have := congrArg List.length h
    simp [beBytes, length_leBytes] at this
  | x :: a, y :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [beBytes, length_leBytes])
    rw [beBytes_inj h1, flatMap_beBytes_inj h2]

/-! ## A uniform digest -/

/-- **`n` uniform bytes**: the mean over them is the mean over the functions to bytes' values. -/
theorem ex_uniformBytes : ∀ (n : ℕ) (f : List UInt8 → ℚ), Ex (uniformBytes n) f
    = (∑ D : Fin n → Fin 256, f (List.ofFn fun i => UInt8.ofNat (D i).val)) / (256 : ℚ) ^ n
  | 0, f => by
    show Ex (pure []) f = _
    rw [ex_pure']
    simp
  | n + 1, f => by
    show Ex (coin 255 >>= fun b => uniformBytes n >>= fun bs => pure (UInt8.ofNat b.val :: bs)) f
      = _
    rw [ex_bind, ex_coin]
    simp only [ex_bind, ex_pure', ex_uniformBytes n]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 256).sum_comp, Fintype.sum_prod_type]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun D _ => ?_
      rw [List.ofFn_succ]
      rfl
    · rw [pow_succ, mul_inv]
      norm_num

/-- The mean over a digest. -/
theorem ex_digest (f : List UInt8 → ℚ) :
    Ex (uniformBytes 32) f = (∑ D : Digest, f D.bytes) / (256 : ℚ) ^ 32 :=
  ex_uniformBytes 32 f

end LeanVM.Terminal

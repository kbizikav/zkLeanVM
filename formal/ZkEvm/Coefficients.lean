module

public import ZkEvm.Fractions

@[expose] public section

/-! The five base-field words of a validated extension element. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- An element of a list with a part replaced. -/
theorem getD_splice (ws l : List Word) {p : ℕ} (hp : p + l.length ≤ ws.length) (j : ℕ) :
    (ws.take p ++ l ++ ws.drop (p + l.length)).getD j 0 =
      if p ≤ j ∧ j < p + l.length then l.getD (j - p) 0 else ws.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : j < p
  · rw [ite_eq_right (by omega), List.append_assoc,
      List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt h1]
  · by_cases h2 : j < p + l.length
    · rw [ite_eq_left ⟨by omega, h2⟩,
        List.getElem?_append_left (by rw [List.length_append, List.length_take]; omega),
        List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left (by omega)]
    · rw [ite_eq_right (by omega),
        List.getElem?_append_right (by rw [List.length_append, List.length_take]; omega),
        List.getElem?_drop, List.length_append, List.length_take, Nat.min_eq_left (by omega)]
      congr 2
      omega

/-- Five words stored in a row are five elements of the array. -/
theorem Arr.store5 {p pos : Word} {ws : List Word} (hA : Arr m p ws) (v0 v1 v2 v3 v4 : Word)
    (hp : pos.toNat + 5 ≤ ws.length) :
    Arr (((((m.store (p + pos <<< 5 + 32#256) v0).store (p + pos <<< 5 + 64#256) v1).store
        (p + pos <<< 5 + 96#256) v2).store (p + pos <<< 5 + 128#256) v3).store
        (p + pos <<< 5 + 160#256) v4) p
      (ws.take pos.toNat ++ [v0, v1, v2, v3, v4] ++ ws.drop (pos.toNat + 5)) ∧
    ∀ i, ¬(p.toNat + 32 + 32 * pos.toNat ≤ i ∧ i < p.toNat + 32 + 32 * (pos.toNat + 5)) →
      (((((m.store (p + pos <<< 5 + 32#256) v0).store (p + pos <<< 5 + 64#256) v1).store
        (p + pos <<< 5 + 96#256) v2).store (p + pos <<< 5 + 128#256) v3).store
        (p + pos <<< 5 + 160#256) v4).byte i = m.byte i := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  have ta : (p + pos <<< 5).toNat = p.toNat + 32 * pos.toNat := by
    rw [BitVec.toNat_add, shl5_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have t0 := toNat_addLit (a := p + pos <<< 5) (k := 32) (by omega)
  have t1 := toNat_addLit (a := p + pos <<< 5) (k := 64) (by omega)
  have t2 := toNat_addLit (a := p + pos <<< 5) (k := 96) (by omega)
  have t3 := toNat_addLit (a := p + pos <<< 5) (k := 128) (by omega)
  have t4 := toNat_addLit (a := p + pos <<< 5) (k := 160) (by omega)
  generalize p + pos <<< 5 = a at *
  have hl : (ws.take pos.toNat ++ [v0, v1, v2, v3, v4] ++ ws.drop (pos.toNat + 5)).length =
      ws.length := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil]
    omega
  refine ⟨⟨?_, by rw [hl]; exact hfit, fun j hj => ?_⟩, fun i hi => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), hl]
    exact hlen
  · rw [hl] at hj
    have tj := elem_toNat (p := p) (j := j) (by omega)
    refine Eq.trans ?_ (getD_splice ws [v0, v1, v2, v3, v4] hp j).symm
    show _ = if pos.toNat ≤ j ∧ j < pos.toNat + 5 then _ else _
    by_cases hin : pos.toNat ≤ j ∧ j < pos.toNat + 5
    · rw [ite_eq_left hin]
      rcases (by omega : j = pos.toNat ∨ j = pos.toNat + 1 ∨ j = pos.toNat + 2 ∨
        j = pos.toNat + 3 ∨ j = pos.toNat + 4) with e | e | e | e | e
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 32#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t0]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 0 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 64#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t1]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 1 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 96#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t2]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 2 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 128#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t3]; omega),
          Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 3 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 160#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t4]; omega),
          Machine.load_store, show j - pos.toNat = 4 from by omega]
        rfl
    · rw [ite_eq_right hin, Machine.load_store_ne _ _ (by omega),
        Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hel j hj
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

def coeffWords (e : EF) : List Word := e.toList.map fun x => BitVec.ofNat 256 x.val

/-- Five words an element. -/
theorem length_flatMap_coeffWords (l : List EF) : (l.flatMap coeffWords).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    show 5 + _ = _
    omega

/-- The lanes of an element's word are its coefficients. -/
theorem lanes_packed (e : EF) :
    packed e >>> 224 = BitVec.ofNat 256 e.c0.val ∧
    packed e >>> 192 &&& 4294967295#256 = BitVec.ofNat 256 e.c1.val ∧
    packed e >>> 160 &&& 4294967295#256 = BitVec.ofNat 256 e.c2.val ∧
    packed e >>> 128 &&& 4294967295#256 = BitVec.ofNat 256 e.c3.val ∧
    packed e >>> 96 &&& 4294967295#256 = BitVec.ofNat 256 e.c4.val := by
  have b0 := lt31 e.c0
  have b1 := lt31 e.c1
  have b2 := lt31 e.c2
  have b3 := lt31 e.c3
  have b4 := lt31 e.c4
  obtain ⟨l0, l1, l2, l3, l4⟩ := lanes_read (x := packed e) (a0 := e.c0.val) (a1 := e.c1.val)
    (a2 := e.c2.val) (a3 := e.c3.val) (a4 := e.c4.val) (packed_toNat e) (by omega) (by omega)
    (by omega) (by omega)
  exact ⟨BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l0),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l1),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l2),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l3),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l4)⟩

end ZkEvm

module

public import ZkEvm.Fractions

@[expose] public section

/-! Simultaneous numerator and denominator writes in both fractions loops. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def fractionWords (f : ℕ → EF) (n i : ℕ) : List Word :=
  (List.range n).map fun j => if j < i then packed (f j) else 0

theorem fractionWords_zero (f : ℕ → EF) (n : ℕ) :
    fractionWords f n 0 = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [fractionWords]
  intro i hi hi'
  simp [fractionWords]

theorem fractionWords_length (f : ℕ → EF) (n i : ℕ) : (fractionWords f n i).length = n := by
  simp [fractionWords]

theorem fractionWords_set (f : ℕ → EF) (i : ℕ) {n : ℕ} :
    (fractionWords f n i).set i (packed (f i)) = fractionWords f n (i + 1) := by
  apply List.ext_getElem
  · simp only [List.length_set, fractionWords_length]
  intro j hj hj'
  rw [List.getElem_set]
  by_cases e : i = j
  · subst j
    simp [fractionWords]
  · simp [fractionWords, e, show j ≤ i ↔ j < i by omega]

theorem fractionWords_done (f : ℕ → EF) (n : ℕ) :
    fractionWords f n n = ((List.range n).map f).map packed := by
  rw [fractionWords, List.map_map]
  exact List.map_congr_left fun j hj => ite_eq_left (List.mem_range.mp hj)

/-- Both arrays have the same written prefix length. Every pointer used for
the inputs is below the numerator, so that extending the prefix preserves it. -/
structure FractionRows (initial m : Machine) (nums dens : Word) (n i : ℕ) (f g : ℕ → EF) : Prop where
  num : Arr m nums (fractionWords f n i)
  den : Arr m dens (fractionWords g n i)
  before : nums.toNat + 32 + 32 * n ≤ dens.toNat
  kept : ∀ b, b < nums.toNat → m.byte b = initial.byte b

variable {initial : Machine} {nums dens : Word} {n i : ℕ} {f g : ℕ → EF}

theorem FractionRows.write (rows : FractionRows initial m nums dens n i f g) (hi : i < n)
    {x y : Word} (hx : x = packed (f i)) (hy : y = packed (g i)) :
    FractionRows initial
      ((m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) x).store
        (dens + BitVec.ofNat 256 i <<< 5 + 32#256) y)
      nums dens n (i + 1) f g := by
  subst x y
  obtain ⟨ns, ds, hd, kept⟩ := rows
  have db := ds.2.1
  rw [fractionWords_length] at db
  have an := elem_toNat (p := nums) (j := i) (by omega)
  have ad := elem_toNat (p := dens) (j := i) (by omega)
  have put := ns.set (j := i) (by rw [fractionWords_length]; exact hi) (packed (f i))
  rw [fractionWords_set f i] at put
  refine ⟨put.same ?_, ?_, hd, ?_⟩
  · intro b lo high
    rw [fractionWords_length] at high
    exact Machine.byte_store_ne _ _ (Or.inl (by omega))
  · rw [← fractionWords_set g i]
    refine Arr.set (ds.same ?_) (by rw [fractionWords_length]; exact hi) _
    intro b lo _
    exact Machine.byte_store_ne _ _ (Or.inr (by omega))
  · intro b hb
    rw [Machine.byte_store_ne _ _ (Or.inl (by omega)),
      Machine.byte_store_ne _ _ (Or.inl (by omega)), kept _ hb]

theorem FractionRows.array (rows : FractionRows initial m nums dens n i f g)
    {p : Word} {xs : List EF} (a : Arr initial p (xs.map packed))
    (hb : p.toNat + 32 + 32 * xs.length ≤ nums.toNat) : Arr m p (xs.map packed) :=
  a.same fun j _ hi => rows.kept j (by rw [List.length_map] at hi; omega)

theorem FractionRows.gamma (rows : FractionRows initial m nums dens n i f g)
    (hi : i < n) {x c : Word} (hc : c.toNat + 32 ≤ nums.toNat) :
    (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) x).load c = initial.load c := by
  have db := rows.den.2.1
  have := rows.before
  rw [fractionWords_length] at db
  have := elem_toNat (p := nums) (j := i) (by omega)
  rw [Machine.load_store_ne _ _ (Or.inl (by omega))]
  exact load_kept fun j _ h => rows.kept j (by omega)

end ZkEvm

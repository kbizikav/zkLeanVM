module

public import CompPoly.Univariate.NTT.Interpolation
public import ZkLeanVM.Extract.Decoder
public import ZkLeanVM.Extract.Masked

@[expose] public section

/-!
# Exact codewords by inverse NTT

Interpolate every column on the verifier's domain. If all degrees pass, any
sufficiently close table must consist of precisely these polynomials. A word
outside this case goes through the complete list decoder.
-/

namespace ZkLeanVM.Extract.Transform

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Whir ZkLeanVM.Vm
open CompPoly CompPoly.CPolynomial.NTT Polynomial Decoder
set_option maxHeartbeats 600000

def domain (h : ℕ) (small : h ≤ 24) : Domain K where
  logN := h
  omega := toK (twoAdicGenerator h)
  primitive := by
    have order : orderOf (toK (twoAdicGenerator h)) = 2 ^ h := orderOf_twoAdicGenerator small
    rw [← order]
    exact IsPrimitiveRoot.orderOf _

def column (h : ℕ) (small : h ≤ 24) (u : Masked.ColumnTable) (c : ℕ) : Candidate :=
  interpolate (domain h small) (Vector.ofFn fun i => project ((u i.val).getD c 0))

theorem value {h : ℕ} (small : h ≤ 24) (u : Masked.ColumnTable) (c : ℕ) (j : Fin (2^h)) :
    (column h small u c).toPoly.eval (base h j.val) = project ((u j.val).getD c 0) := by
  have node : (domain h small).node j = base h j.val := by
    change (twoAdicGenerator h) ^ j.val = (twoAdicGenerator h).pow j.val
    exact (F_pow_eq _ _).symm
  rw [← node, ← CPolynomial.eval_toPoly, column]
  exact (eval_interpolate_node (domain h small)
    (Vector.ofFn fun i => project ((u i.val).getD c 0)) j).trans (Vector.get_ofFn _ j)

variable {h k m s a : ℕ} {u : Masked.ColumnTable} {cols : List EF[X]}

private theorem unique (small : h ≤ 24) (threshold : k ≤ a) (pos : 0 < k)
    (close : CClose (2^h) k (2^s) (domPt h) a u cols)
    (c : ℕ) (hc : c < cols.length)
    (short : (column h small u c).val.size ≤ k) :
    (column h small u c).toPoly = part ((List.range k).map cols[c].coeff) := by
  have deg := close.2.1 _ (List.getElem_mem hc)
  have len : ((List.range k).map cols[c].coeff).length = k := by simp
  have all : ofCoeffs ((List.range k).map cols[c].coeff) = cols[c] :=
    of_coeffs (by have := natDegree_le_of_degree_lt_nat deg; omega)
  have hd : (column h small u c).toPoly.degree < k := by
    rw [← CPolynomial.degree_toPoly]
    exact CPolynomial.mem_degreeLT.mp (CPolynomial.mem_degreeLT_iff_size_le.mpr short)
  by_contra diff
  have less := card_eval_eq_le (xs := base h)
    (fun i hi j hj eq => congrArg Fin.val (base_inj small (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) eq))
    hd (part_degree len.le) diff (CAgrF (2^h) (domPt h) u cols) (by
      intro j good
      rw [value, part_eval, all, mem_CAgrF.mp good]
      simp only [colLeaf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc,
        Option.map_some, Option.getD_some]
      rfl)
  rw [card_CAgrF] at less
  have := close.2.2
  omega

def messageColumn (k m : ℕ) (q : Candidate) : List EF :=
  evalsOf m ((coefficients k q).take (2 ^ m))

def tryTable (h k m s : ℕ) (u : Masked.ColumnTable) : Option (List EF) :=
  if small : h ≤ 24 then
    let qs := (List.range (2 ^ s)).map (column h small u)
    if qs.all (fun q => decide (q.val.size ≤ k)) then some (qs.flatMap (messageColumn k m))
    else none
  else none

theorem tryTable_eq {tab : List EF} (threshold : k ≤ a) (size : 2 ^ m ≤ k)
    (field : 2 ^ m ≤ Fintype.card EF) (coeff : ∀ p ∈ cols, ∀ i, IsBase (p.coeff i))
    (close : CClose (2^h) k (2^s) (domPt h) a u cols)
    (ok : tryTable h k m s u = some tab) : tab = colTable m cols := by
  unfold tryTable at ok
  split at ok
  case isFalse => contradiction
  next small =>
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    next short =>
      cases ok
      rw [colTable, List.flatMap_def, List.flatMap_def]
      apply congrArg List.flatten
      apply List.ext_getElem
      · simp [close.1]
      intro c _ hc
      rw [List.length_map] at hc
      have bound : c < 2 ^ s := by rwa [← close.1]
      have le := of_decide_eq_true (List.all_eq_true.mp short _
        (List.mem_map_of_mem (f := column h small u) (List.mem_range.mpr bound)))
      have pos := lt_of_lt_of_le (Nat.two_pow_pos _) size
      have eq := unique small threshold pos close c hc le
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map,
        messageColumn, coefficients_eq (coeff _ (List.getElem_mem hc)) eq]
      have deg := natDegree_le_of_degree_lt_nat (close.2.1 _ (List.getElem_mem hc))
      exact ((unInv_ofCoeffs field ((List.range k).map cols[c].coeff)
        (by simpa using size)).symm.trans (congrArg (unInv m) (of_coeffs (by omega))))

end ZkLeanVM.Extract.Transform

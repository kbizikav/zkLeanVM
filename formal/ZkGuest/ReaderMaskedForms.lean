module

public import ZkGuest.ReaderMaskedPads
public import ZkLeanVM.Local

@[expose] public section

/-! A guest pair stores the constant and the negated linear contribution at the supplied pad weights. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (atPad)

def Form (weights : ℕ → EF) (form : Affine) (c w : EF) : Prop :=
  form.constant = c ∧ padEval weights form = c - w

variable {m : Memory} {p a : F} {d n first : ℕ} {claim : Affine} {c w : EF}

theorem Form.const (weights : ℕ → EF) (c : EF) : Form weights (.const c) c 0 :=
  ⟨rfl, by rw [padEval_const, sub_zero]⟩

theorem Form.pair {weights : ℕ → EF} {f g : Affine} {u v : EF}
    (x : Form weights f c w) (y : Form weights g u v) (r s : EF) :
    Form weights (Affine.combine [(r, f), (s, g)]) (r * c + s * u) (r * w + s * v) := by
  constructor
  · simp only [Affine.combine, List.foldl_cons, List.foldl_nil, Affine.const, x.1, y.1, zero_add]
  · rw [padEval_combine]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x.2, y.2]
    ring

def sumRelation (first n d : ℕ) (claim : Affine) (eps v : EF) :=
  Affine.combine [(eps, claim), (1, maskSum first n d), (0 - v, .const 1)]

theorem half_cube (n : ℕ) : EF.ofBase (natToF (2 ^ n)) = (2 : EF) ^ n := by
  rw [natToF_eq, ← ofBaseHom_apply]
  rw [Nat.cast_pow, map_pow]
  exact congrArg (fun u : EF => u ^ n) ofBase_two

theorem sum_relation (positive : 0 < n) (h : Form (pad m a) claim c w)
    (eps value : EF) :
    Form (pad m a) (sumRelation first n d claim eps value) (eps * c - value)
      (eps * w - 2 ^ (n - 1) * cubeTotal m (atPad a first) d n) := by
  constructor
  · simp only [sumRelation, Affine.combine, List.foldl_cons, List.foldl_nil, Affine.const,
      maskSum, h.1]
    ring
  · rw [sumRelation, padEval_combine]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.2,
      padEval_const, cube_sum _ _ _ positive]
    ring

theorem last_form (d n first : ℕ) (eps value : EF) :
    Form (pad m a) (unmask first d eps (efs m p n).reverse value)
      (eps.inv * value) (eps.inv * atTotal m (atPad a first) p d n) := by
  refine ⟨rfl, ?_⟩
  rw [padEval_unmask, point_sum, EF_inv_eq, mul_sub]

def checkedLedger (l : Ledger) (allocated : ℕ) (relation : Affine) : Ledger :=
  ⟨l.next + allocated, l.relations ++ [relation]⟩

theorem sum_run (d n : ℕ) (claim : Affine) (l : Ledger) :
    (zkSumcheck (m := Id) Poseidon.permute n d claim).run l =
      (sentSum n d >>= fun x => pure ((x.2.2.1, unmask l.next d x.1 x.2.2.1 x.2.2.2),
        checkedLedger l (n * (d + 1)) (sumRelation l.next n d claim x.1 x.2.1))) := by
  simp only [zkSumcheck, alloc, assertZero, modify, StateT.run_bind, StateT.run_modifyGet,
    StateT.run_monadLift, StateT.run_pure, bind_assoc, pure_bind]
  rfl

def Stored (m : Memory) (a c w : F) (f : Affine) : Prop :=
  Form (pad m a) f (ef m c) (ef m w)

theorem local_pair {N : ℕ} {f g : Affine} (r s : EF) (x : Local N f) (y : Local N g) :
    Local N (Affine.combine [(r, f), (s, g)]) := by
  apply local_combine
  simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    using And.intro x y

theorem local_sum {N : ℕ} (eps v : EF) (small : Local N claim)
    (le : first + n * (d + 1) ≤ N) : Local N (sumRelation first n d claim eps v) := by
  apply local_combine
  simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    using And.intro small (And.intro (local_maskSum first n d le) (local_const N 1))

theorem sumcheck {fp : F} {l : Ledger}
    (data : SumData m fp d n) (pos : 0 < n)
    (input : Stored m a (cell m (fp + 4)) (cell m (fp + 5)) claim)
    (half : cell m (fp + 6) = natToF (2 ^ (n - 1)))
    (entry : cell m (fp + 7) = atPad a l.next) (small : Local l.next claim) :
    ∃ rel last, Local (l.next + n * (d + 1)) rel ∧ Local (l.next + n * (d + 1)) last ∧
      Stored m a (cell m (fp + 9)) (cell m (fp + 10)) rel ∧
      Stored m a (cell m (fp + 12)) (cell m (fp + 13)) last ∧
      Span m (cell m (fp + 2)) (cell m (fp + 11)) false false (sumCells d n)
        ((zkSumcheck Poseidon.permute n d claim).run l)
        (((efs m (cell m (fp + 8)) n).reverse, last), checkedLedger l (n * (d + 1)) rel) := by
  obtain ⟨eps, v, y, span, cr, wr, cl, wl⟩ := data
  refine ⟨sumRelation l.next n d claim eps v,
    unmask l.next d eps (efs m (cell m (fp + 8)) n).reverse y, ?_, ?_, ?_, ?_, ?_⟩
  · exact local_sum eps v (small.mono (Nat.le_add_right _ _)) le_rfl
  · exact local_unmask _ _ _ _ _ (by simp [efs])
  · rw [Stored, cr, wr, half, half_cube, entry]
    exact sum_relation pos input eps v
  · rw [Stored, cl, wl, entry]
    exact last_form _ _ _ _ _
  · rw [sum_run]
    exact span.bind (k := 0) (Span.result _)

end ZkGuest.Reader.Masked

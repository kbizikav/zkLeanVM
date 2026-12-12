module

public import ZkGuest.Dot

@[expose] public section

/-!
# The final polynomial

`univariate_eval_on_base` and `eval_multilinear_coeffs_rev` (utils.py): the final polynomial's
value at a query's point and at the sumchecks' challenges, each a dot product of its
coefficients with a row the function lays (`tools/gen_guest.py`, `final`).
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

/-- **The powers of a base element**, `n` of them from `pw` on: each the one before times
`alpha`. -/
def BasePowers (m : Memory) (alpha pw : F) (n : ℕ) : Prop :=
  cell m pw = 1
    ∧ ∀ j, j + 1 < n → cell m (pw + natToF (j + 1)) = cell m (pw + natToF j) * alpha

/-- **What `univariate_eval_on_base` leaves**: at `res`, the dot product of the `2 ^ n`
coefficients at `coeffs` and the powers of `alpha`. -/
def UniEval (m : Memory) (n : ℕ) (coeffs alpha res : F) : Prop :=
  ∃ pw, BasePowers m alpha pw (2 ^ n) ∧ ef m res = dotSum m true pw coeffs (2 ^ n)

/-- **The monomials of a point**, bit-reversed, from `basis` on: one, and with each coordinate
of the point, those so far times it. -/
def Monomials (m : Memory) (point basis : F) (n : ℕ) : Prop :=
  ef m basis = 1
    ∧ ∀ k < n, ∀ j < 2 ^ k, ef m (basis + natToF (5 * (j + 2 ^ k)))
      = ef m (basis + natToF (5 * j)) * ef m (point + natToF (5 * k))

/-- **What `eval_multilinear_coeffs_rev` leaves**: at `res`, the dot product of the `2 ^ n`
coefficients at `coeffs` and the monomials of the point at `point`. -/
def CoeffEval (m : Memory) (n : ℕ) (coeffs point res : F) : Prop :=
  ∃ basis, Monomials m point basis n ∧ ef m res = dotSum m false coeffs basis (2 ^ n)

end ZkGuest

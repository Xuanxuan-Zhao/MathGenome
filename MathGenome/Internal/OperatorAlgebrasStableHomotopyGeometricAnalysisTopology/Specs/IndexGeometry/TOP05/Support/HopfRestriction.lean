import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace IndexGeometry.TOP05.HopfRestrictionSpec

variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- A finite homogeneous basis including the unit. The two tables are the
coefficients of the product and coproduct respectively. -/
structure Tables (p : ℕ) (I : Type) where
  deg : I → ℕ
  e : I
  m : I → I → I → ZMod p
  d : I → I → I → ZMod p

/-- Connected graded cocommutative Hopf algebra in coordinates. The counit
is projection onto e. Connectedness makes the antipode automatic. -/
structure Hopf (A : Tables p I) : Prop where
  connected : ∀ i, A.deg i = 0 ↔ i = A.e
  left : ∀ i k, A.m A.e i k = if i = k then 1 else 0
  right : ∀ i k, A.m i A.e k = if i = k then 1 else 0
  mul_deg : ∀ i j k, A.m i j k ≠ 0 → A.deg i + A.deg j = A.deg k
  assoc : ∀ i j k l, ∑ a, A.m i j a * A.m a k l = ∑ a, A.m j k a * A.m i a l
  counit : ∀ i k, A.d i A.e k = if i = k then 1 else 0
  cop_deg : ∀ i j k, A.d i j k ≠ 0 → A.deg j + A.deg k = A.deg i
  symm : ∀ i j k, A.d i j k = (-1)^(A.deg j * A.deg k) * A.d i k j
  coassoc : ∀ i j k l, ∑ a, A.d i a l * A.d a j k = ∑ a, A.d i j a * A.d a k l
  compat : ∀ i j k l, ∑ a, A.m i j a * A.d a k l =
    ∑ a, ∑ b, ∑ c, ∑ f, A.d i a b * A.d j c f * (-1)^(A.deg b * A.deg c) *
      A.m a c k * A.m b f l

/-- Choose the basis to include the given exterior primitive. -/
def Exterior (A : Tables p I) (q : I) : Prop :=
  Odd (A.deg q) ∧ (∀ i, A.m q q i = 0) ∧
    ∀ i j, i ≠ A.e → j ≠ A.e → A.d q i j = 0

/-- Dual normalized bar differential, starting with positive sign.
The recursive term holds the first input fixed. -/
def differential (A : Tables p I) (x : List I → ZMod p) : List I → ZMod p
  | [] => 0
  | [_] => 0
  | i :: j :: w => (∑ k, A.m i j k * x (k :: w)) -
      differential A (fun l => x (i :: l)) (j :: w)

/-- A normalized bar cocycle in bidegree (s, s |q|). On E(q) all
normalized differentials vanish and the s-fold cup power of the dual
generator has value one on the sole basis word. -/
def Lift (A : Tables p I) (q : I) (s : ℕ) : Prop :=
  ∃ x : List I → ZMod p,
    (∀ w, x w ≠ 0 → w.length = s ∧ (w.map A.deg).sum = s * A.deg q ∧ A.e ∉ w) ∧
    (∀ w, A.e ∉ w → differential A x w = 0) ∧
    x (List.replicate s q) = 1

/-- Applies in particular to every finite Steenrod sub-Hopf algebra
containing Q_n (degree 2 p^n - 1). -/
def restriction : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ q, Exterior A q →
      ∃ r : ℕ, ∀ t ≥ r, Lift A q (p^t)

end IndexGeometry.TOP05.HopfRestrictionSpec

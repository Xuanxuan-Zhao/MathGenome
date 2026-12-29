import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseGeometry
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open scoped ContDiff
open Module
namespace JointExpansions.AN19

/-- Work in an arbitrary open coordinate patch U of the relation C.
Y and X are its two cotangent projections, with the input covector
already negated as in twistedRelation. Isotropy uses ωY − ωX.
The matching manifold is exhibited as the open part of the linear
diagonal parametrized by D with inverse fst. Its projection in
object diagonal coordinates is X. The final range equality identifies
the tangent of this parametrization with the linearized matching. -/
def Expected.bolkerGeometry : Prop :=
  ∀ {l n : ℕ} {U : Set (E (l+n))}
    {Y : E (l+n) → E l × (E l →L[ℝ] ℝ)}
    {X : E (l+n) → E n × (E n →L[ℝ] ℝ)},
    IsOpen U → ContDiffOn ℝ ∞ Y U → ContDiffOn ℝ ∞ X U →
    Set.InjOn Y U →
    (∀ c ∈ U, Function.Injective (fderiv ℝ Y c)) →
    (∀ c ∈ U, ∀ v w,
      let A := fderiv ℝ Y c
      let B := fderiv ℝ X c
      (A v).2 (A w).1 - (A w).2 (A v).1 =
        (B v).2 (B w).1 - (B w).2 (B v).1) →
    let D := fun c : E (l+n) => (c,c)
    let M := {p : E (l+n) × E (l+n) | p.1 ∈ U ∧ p.2 ∈ U ∧ Y p.1 = Y p.2}
    M = D '' U ∧
    ContDiff ℝ ∞ D ∧
    ContDiff ℝ ∞ (Prod.fst : E (l+n) × E (l+n) → E (l+n)) ∧
    (fun p => (X p.1, X p.2)) '' M = (fun x => (x,x)) '' (X '' U) ∧
    (∀ c ∈ U,
      let A := fderiv ℝ Y c
      let B := fderiv ℝ X c
      Function.Surjective B ∧ n ≤ l ∧
      finrank ℝ (LinearMap.ker B.toLinearMap) = l - n ∧
      Set.range (fderiv ℝ D c) =
        {p : E (l+n) × E (l+n) | A p.1 = A p.2})

end JointExpansions.AN19

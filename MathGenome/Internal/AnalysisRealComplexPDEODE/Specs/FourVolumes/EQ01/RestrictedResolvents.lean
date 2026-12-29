import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpaceComparison
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace FourVolumes.EQ01.RestrictedResolvents
open Forms.Spec Triple.Spec OperatorForm.Spec ExpandedFA.Semigroups
open SpaceComparison.Expected Filter Topology
universe u v w

variable {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

abbrev pivot (i : HilbertTriple 𝕜 V H) (K : Submodule 𝕜 V) :=
  (K.map i.val.toLinearMap).topologicalClosure

def Spec.result : Prop :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (α : ℝ),
    0 < α → (∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v)) →
    ∀ (K : ℕ → Submodule 𝕜 V) (hc : ∀ n, IsClosed (K n : Set V)),
    Monotone K → Dense (⋃ n, (K n : Set V)) →
    letI : ∀ n, CompleteSpace (K n) := fun n => (hc n).completeSpace_coe
    let Y := fun n => pivot i (K n)
    let P := fun n => (Y n).orthogonalProjectionOnto
    ComparisonMapsValue P (fun n => (Y n).subtypeL) ∧
    ∃ (T : C0Semigroup 𝕜 H) (e : ∀ n, HilbertTriple 𝕜 (K n) (Y n))
      (b : ∀ n, Form 𝕜 (K n) (K n)) (U : ∀ n, C0Semigroup 𝕜 (Y n)),
      Evolution.Expected.GeneratorValue T = -(part i a) ∧
      (∀ t, ‖T.operators t‖ ≤ 1) ∧
      (∀ n v, ((e n).val v : H) = i.val v) ∧
      (∀ n v w, b n v w = a v w) ∧
      (∀ n, Evolution.Expected.GeneratorValue (U n) = -(part (e n) (b n))) ∧
      (∀ n t, ‖(U n).operators t‖ ≤ 1) ∧
      ∀ r : ℝ, 0 < r →
        (∀ x : H, ∃ v, i.val v = RValue T r x ∧ shiftedForm i a r v = j i x) ∧
        (∀ n (x : Y n), ∃ v, (e n).val v = RValue (U n) r x ∧
          shiftedForm (e n) (b n) r v = j (e n) x) ∧
        StrongResolventComparisonValue T U P r

end FourVolumes.EQ01.RestrictedResolvents

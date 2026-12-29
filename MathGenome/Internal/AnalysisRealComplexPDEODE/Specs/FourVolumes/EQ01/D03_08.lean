import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.RestrictedResolvents

namespace FourVolumes.EQ01.D03_08
open Forms.Spec Triple.Spec OperatorForm.Spec ExpandedFA.Semigroups
open RestrictedResolvents Filter
open scoped NNReal
universe u v w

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
    ∃ (T : C0Semigroup 𝕜 H) (e : ∀ n, HilbertTriple 𝕜 (K n) (Y n))
      (b : ∀ n, Form 𝕜 (K n) (K n)) (U : ∀ n, C0Semigroup 𝕜 (Y n)),
      Evolution.Expected.GeneratorValue T = -(part i a) ∧
      (∀ t, ‖T.operators t‖ ≤ 1) ∧
      (∀ n v, ((e n).val v : H) = i.val v) ∧
      (∀ n v w, b n v w = a v w) ∧
      (∀ n, Evolution.Expected.GeneratorValue (U n) = -(part (e n) (b n))) ∧
      (∀ n t, ‖(U n).operators t‖ ≤ 1) ∧
      ∀ (S : C0Semigroup 𝕜 H) (W : ∀ n, C0Semigroup 𝕜 (Y n)),
        Evolution.Expected.GeneratorValue S = -(part i a) →
        (∀ n, Evolution.Expected.GeneratorValue (W n) = -(part (e n) (b n))) →
        ∀ (x : H) (d : ℝ≥0),
          TendstoUniformlyOn (fun n t => (Y n).subtypeL ((W n).operators t (P n x)))
            (fun t => S.operators t x) atTop (Set.Icc 0 d)

end FourVolumes.EQ01.D03_08

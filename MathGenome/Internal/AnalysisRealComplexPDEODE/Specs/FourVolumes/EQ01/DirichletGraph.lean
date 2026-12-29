import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ZeroExtendedDirichlet
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpectralHeat
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open ExpandedFA ExpandedFA.Unbounded ExpandedFA.Semigroups P102.U4
open scoped NNReal Classical
namespace FourVolumes.EQ01.DirichletGraph.Spec
open Spatial.Spec Triple.Spec Forms.Spec OperatorForm.Spec PositiveOperators.Expected

abbrev Energy (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := H 𝕜 (⊤ : Domain n) 1
abbrev Pivot (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Lp 𝕜 (⊤ : Domain n) 2

def construction : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    let U := P201.hUnderlying (𝕜 := 𝕜) (⊤ : Domain n) 1
    ∃ (V : ClosedSubmodule 𝕜 (Energy 𝕜 n)) (K : ClosedSubmodule 𝕜 (Pivot 𝕜 n))
      (i : HilbertTriple 𝕜 V K) (a : Form 𝕜 V V),
      (V : Set (Energy 𝕜 n)) = closure {v | ∃ φ : Test 𝕜 Ω,
        U v = lpZeroExtension Ω 2 (testToDomainLp Ω 2 φ)} ∧
      (K : Set (Pivot 𝕜 n)) = Set.range (lpZeroExtensionLI (𝕜 := 𝕜) Ω 2) ∧
      (K : Set (Pivot 𝕜 n)) = closure (U '' (V : Set (Energy 𝕜 n))) ∧
      (∀ v, (i.val v : Pivot 𝕜 n) = U v) ∧
      (∀ v w, a v w = ∑ α ∈ Finset.univ.erase (zeroSobolevIndex n 1),
        inner 𝕜 (w.val.val α) (v.val.val α)) ∧
      let A := part i a
      NonnegativeSelfAdjointValue A ∧
      Function.Surjective (fun x : A.domain => (x : K) + A x) ∧
      (∃ T : C0Semigroup 𝕜 K, Evolution.Expected.GeneratorValue T = -A) ∧
      ∀ f : Pivot 𝕜 n, let g := U.adjoint f
        (∀ v, inner 𝕜 v g = inner 𝕜 (U v) f) ∧
        projectedResolventValue K A ⟨1, one_pos⟩ f = U (V.toSubmodule.starProjection g)

def realIdentification : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (A : Operator ℝ X X), NonnegativeSelfAdjointValue A →
    ∃ C : RealNonnegativeSpectralCalculus.Calculus (H := X),
      C.integral RealNonnegativeSpectralCalculus.coordinate = A ∧
      SpectralHeat.Expected.Conclusion A C.bounded

open MeasurableSpectralCalculus in
def complexIdentification : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (A : Operator ℂ X X), NonnegativeSelfAdjointValue A →
    ∃ (E : SpectralMeasure.ProjectionValuedMeasure ℝ≥0 X) (C : BoundedRealization E),
      measurableIntegral C (fun s => ((s : ℝ) : ℂ)) = A ∧
      SpectralHeat.Expected.Conclusion A (fun f => C.integral (fun s => (f s : ℂ)))

end FourVolumes.EQ01.DirichletGraph.Spec

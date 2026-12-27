import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ManifoldTests
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Matrix
namespace JointAnalysis.AN11.FrameChangeSpec
open ManifoldTestsSpec
universe u
variable {A : Atlas} {R : Type} [Fintype R] [DecidableEq R]

def change (A : Atlas) (i j : A.I) := (A.chart i).symm.trans (A.chart j)

def overlap (A : Atlas) (i j : A.I) : Opens A.X :=
  ⟨(change A i j).source, (change A i j).open_source⟩

abbrev Local {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Opens X) (R : Type) [Fintype R] := 𝓓(U, R → ℂ)

def Pulls (B : Transitions A R) (i j : A.I)
    (ψ : Local (overlap A j i) R) (φ : Local (overlap A i j) R) : Prop :=
  ∀ x ∈ overlap A i j, φ x =
    (dualDensity B j i ((A.chart i).symm x)).mulVec (ψ (change A i j x))

def Extends (B : Transitions A R) (i : A.I) (U : Opens A.X)
    (L : Local U R →L[ℂ] tests (dualDensity B)) : Prop :=
  ∀ ψ p, (p ∈ (A.chart i).source → (L ψ).val i p = ψ (A.chart i p)) ∧
    (p ∉ (A.chart i).source → ∀ j, (L ψ).val j p = 0)

def Cocycle : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → IsBundle (dualDensity B)

def CoordinateChange : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ i j, ∃ L : Local (overlap A j i) R ≃L[ℂ] Local (overlap A i j) R,
      (∀ ψ, Pulls B i j ψ (L ψ)) ∧ (∀ φ, Pulls B j i φ (L.symm φ))

def AtlasIndependence : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ (K : Compacts A.M) (S : Set A.I),
    (∀ p ∈ K, ∃ i ∈ S, p ∈ (A.chart i).source) →
    stepTopology B K = ⨅ i : S, ⨅ L, ⨅ h, ⨅ n,
      TopologicalSpace.induced (jet B K i.val L h n) inferInstance

def Extension : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ (i : A.I) (U : Opens A.X), (U : Set A.X) ⊆ (A.chart i).target →
    ∃ L, Extends B i U L

def Representation : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (T : Distribution B E) (i : A.I) (U : Opens A.X)
    (L : Local U R →L[ℂ] tests (dualDensity B)), Extends B i U L →
    ∃ D : R → (𝓓(U, ℂ) →L[ℂ] E), ∀ (ψ : Local U R),
      T (L ψ) = ∑ r, D r (TestFunction.postcompCLM (ContinuousLinearMap.proj (R := ℂ) r) ψ)

def Duality : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : Distribution B E) (i j : A.I) L N,
    Extends B i (overlap A i j) L → Extends B j (overlap A j i) N →
    ∀ ψ φ, Pulls B i j ψ φ → T (N ψ) = T (L φ)

def Regular : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (B : Transitions A R),
    IsBundle B → ∀ [MeasurableSpace A.X] [BorelSpace A.X] (μ : Measure A.X)
    [Measure.IsAddHaarMeasure μ] (i j : A.I) (v w : A.X → R → ℂ),
    (∀ x ∈ overlap A i j, w (change A i j x) =
      (B i j ((A.chart i).symm x)).mulVec (v x)) →
    ∀ ψ φ, Pulls B i j ψ φ →
      (∫ y, ψ y ⬝ᵥ w y ∂μ) = ∫ x, φ x ⬝ᵥ v x ∂μ

def RegularAction : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (U : Opens X) (v : X → ℂ), LocallyIntegrableOn v U μ →
    ∃ T : 𝓓(U, ℂ) →L[ℂ] ℂ, ∀ ψ, T ψ = ∫ x, ψ x * v x ∂μ

end JointAnalysis.AN11.FrameChangeSpec

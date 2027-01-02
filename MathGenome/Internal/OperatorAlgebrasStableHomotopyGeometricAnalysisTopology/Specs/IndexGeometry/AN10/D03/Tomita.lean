import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalStateModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Polar

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
universe u

open C05.Spec
open scoped ComplexOrder

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H))

def modularGroup (σ : ℝ → M ≃⋆ₐ[ℂ] M) : Prop :=
  (∀ x, σ 0 x = x) ∧ (∀ t s x, σ (t+s) x = σ t (σ s x)) ∧
  ∀ x : M, ∀ v : H, Continuous (fun t => (σ t x).val v) ∧
    Continuous (fun t => star (σ t x).val v)

def implementsModular (Ω : H) (σ : ℝ → M ≃⋆ₐ[ℂ] M) : Prop :=
    ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E) (J : H ≃ₗᵢ⋆[ℂ] H),
      let D := measurableIntegral C Complex.ofReal
      E (Set.Iic 0) = 0 ∧ Delta H M Ω = (D.graph : Set (H × H)) ∧
      SymmetricSpec.selfAdjoint D ∧ (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) ∧
      Function.Injective D ∧ IsPolar H M Ω J (power C (1/2)).graph ∧
      J Ω = Ω ∧ (Ω,Ω) ∈ Delta H M Ω ∧
      (∀ x y, (x,y) ∈ Delta H M Ω ↔ (J y,J x) ∈ Delta H M Ω) ∧
      (∀ x y, (x,y) ∈ Sadj H M Ω ↔ (J x,y) ∈ (power C (1/2)).graph) ∧
      (∀ x y, (x,y) ∈ Sadj H M Ω ↔ (x,J y) ∈ (power C (-(1/2))).graph) ∧
      (∀ t : ℝ, ∀ x y, (x,y) ∈ (power C (Complex.I*t)).graph ↔
        (J x,J y) ∈ (power C (Complex.I*t)).graph) ∧
      (∀ b : Operator H, b ∈ Set.centralizer (M : Set (Operator H)) ↔
        ∃ x : M, ∀ v, b v = J (x.val (J v))) ∧
      (∀ (t : ℝ) (x : M), (σ t x).val =
        C.integral (symbol (Complex.I*t)) * x.val * C.integral (symbol (Complex.I*(-t))))

def tomita : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∃ σ, modularGroup H M σ ∧ implementsModular H M Ω σ

def tomitaState : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ a : M, 0 ≤ φ (star a * a)) → ‖φ‖ = 1 →
    isNormalFunctional H M φ.toLinearMap →
    (∀ a : M, φ (star a * a) = 0 → a = 0) →
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (N : StarSubalgebra ℂ (Operator K)) (Ω : K)
      (e : M ≃⋆ₐ[ℂ] N),
      Setting K N Ω ∧ (∀ a, φ a = phi K N Ω (e a)) ∧
      isNormal H K M N e.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      isNormal K H N M e.symm.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      ∃ σ τ, modularGroup H M σ ∧ modularGroup K N τ ∧ implementsModular K N Ω τ ∧
        ∀ t x, e (σ t x) = τ t (e x)

end IndexGeometry.AN10.D03.Spec

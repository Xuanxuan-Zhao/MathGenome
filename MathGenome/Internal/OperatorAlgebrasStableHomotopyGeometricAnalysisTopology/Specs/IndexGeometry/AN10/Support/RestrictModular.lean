import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Kms

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec C05.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
universe u

def restrictionData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)) (Ω : H)
    (σ : ℝ → M ≃⋆ₐ[ℂ] M) (J : H ≃ₗᵢ⋆[ℂ] H) (R : Set (H × H))
    (U : ℝ → Operator H) : Prop :=
  IsPolar H M Ω J R ∧
  (∀ b : Operator H, b ∈ Set.centralizer (M : Set (Operator H)) ↔
    ∃ x : M, ∀ v, b v = J (x.val (J v))) ∧
  ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E),
    E (Set.Iic 0) = 0 ∧ Delta H M Ω = (measurableIntegral C Complex.ofReal).graph ∧
    R = (power C (1/2)).graph ∧ ∀ t : ℝ,
    U t = C.integral (symbol (Complex.I*t)) ∧ ∀ x : M, U t (x.val Ω) = (σ t x).val Ω

def restrictModular : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ σ, modularGroup H M σ → implementsModular H M Ω σ →
    ∀ (N : StarSubalgebra ℂ (Operator H)), isVonNeumann H N → ∀ h : N ≤ M,
    ∀ hi : (∀ t (x : N), (σ t ⟨x.val,h x.property⟩).val ∈ N),
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K)
      (A : StarSubalgebra ℂ (Operator K)) (ω : K) (e : N ≃⋆ₐ[ℂ] A)
      (τ : ℝ → A ≃⋆ₐ[ℂ] A) (J : H ≃ₗᵢ⋆[ℂ] H) (j : K ≃ₗᵢ⋆[ℂ] K)
      (R : Set (H × H)) (r : Set (K × K)) (U : ℝ → Operator H) (V : ℝ → Operator K),
      (K : Set H) = closure (Set.range fun x : N => x.val Ω) ∧ (ω : H) = Ω ∧
      Setting K A ω ∧ (∀ x v, ((e x).val v : H) = x.val (v : H)) ∧
      isNormal H K N A e.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      isNormal K H A N e.symm.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      modularGroup K A τ ∧ implementsModular K A ω τ ∧
      (∀ t x, τ t (e x) = e ⟨_, hi t x⟩) ∧
      restrictionData H M Ω σ J R U ∧ restrictionData K A ω τ j r V ∧
      (∀ t (x : K), (V t x : H) = U t x) ∧
      (∀ x : K, (j x : H) = J x) ∧ (∀ x, K.starProjection (J x) = J (K.starProjection x)) ∧
      (∀ x y : K, (x,y) ∈ r ↔ ((x : H),(y : H)) ∈ R) ∧
      (∀ x y : K, (x,y) ∈ Delta K A ω ↔ ((x : H),(y : H)) ∈ Delta H M Ω) ∧
      ∀ x y : H, (x,y) ∈ Delta H M Ω → (K.starProjection x,K.starProjection y) ∈ Delta H M Ω

end IndexGeometry.AN10.D03.Spec

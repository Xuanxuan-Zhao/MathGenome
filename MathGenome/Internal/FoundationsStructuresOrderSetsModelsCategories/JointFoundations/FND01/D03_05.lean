import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D03_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TransportPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ClosureAutomorphism

namespace JointFoundations.FND01

theorem extendClosureEquiv {F F' : Type*} [Field F] [Field F'] (σ : F ≃+* F')
    (K K' : Type*) [Field K] [Field K'] [Algebra F K] [Algebra F' K']
    [IsAlgClosure F K] [IsAlgClosure F' K'] :
    ∃ e : K ≃+* K', ∀ a : F, e (algebraMap F K a) = algebraMap F' K' (σ a) :=
  ⟨IsAlgClosure.equivOfEquiv K K' σ, IsAlgClosure.equivOfEquiv_algebraMap K K' σ⟩

theorem transportAlgebraicElements {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a)) (x : E) :
    (IsAlgebraic F x ↔ IsAlgebraic F' (h x)) ∧
    (IsAlgebraic F x → minpoly F' (h x) = (minpoly F x).map σ.toRingHom) :=
  ⟨(isAlgebraic_transport_iff σ h compat x).symm, minpoly_transport σ h compat x⟩

theorem closureExtensionNonunique :
    ∃ e₁ e₂ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ,
      e₁ ≠ e₂ ∧
      (∀ q : ℚ, e₁ (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q) ∧
      (∀ q : ℚ, e₂ (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q) := by
  obtain ⟨a, σ, _, hne, ha, _⟩ := closureAutomorphism
  refine ⟨σ.toRingEquiv, RingEquiv.refl _, ?_, σ.commutes, fun _ => rfl⟩
  intro he
  exact hne (ha.symm.trans (DFunLike.congr_fun he a))

end JointFoundations.FND01

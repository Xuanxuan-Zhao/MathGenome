import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Homomorphisms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Quotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Calculus

namespace IndexGeometry.AN10.C02.Homomorphisms
open IndexGeometry.AN10.Star.Spec (inclusion)
open ExpandedFA.CStar.AutomaticHomomorphismControl
open scoped CStarAlgebra
universe u v

theorem quotientAndControl : Spec.QuotientAndControl.{u,v} :=
  ⟨IndexGeometry.AN10.Quotient.properties, contractive, injective_isometry, closed_range⟩

private theorem normal_image {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) {a : A} (ha : IsStarNormal a) :
    IsStarNormal (φ a) := by
  constructor
  rw [← map_star]
  exact ha.star_comm_self.map φ

theorem unitalNaturality : Spec.UnitalNaturality.{u,v} := by
  intro A B _ _ φ a ha
  have h : spectrum ℂ (φ a) ⊆ spectrum ℂ a := AlgHom.spectrum_apply_subset φ a
  refine ⟨normal_image φ.toNonUnitalStarAlgHom ha, h, ?_⟩
  intro Φ Ψ hΦ hΨ hid hres f
  let i : C(spectrum ℂ (φ a), spectrum ℂ a) := ⟨Set.inclusion h, continuous_inclusion h⟩
  have heq : φ.comp Φ = Ψ.comp (ContinuousMap.compStarAlgHom' ℂ ℂ i) := by
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (spectrum ℂ a)
    · have hc : Continuous φ := by fun_prop
      exact hc.comp hΦ
    · exact hΨ.comp i.continuous_precomp
    · rw [StarAlgHom.comp_apply, hid]
      exact hres.symm
  exact DFunLike.congr_fun heq f

private theorem transport {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) (b : B) (ha : IsStarNormal a) (he : φ a = b) :
    ∃ h : spectrum ℂ b ⊆ spectrum ℂ a,
    ∀ (Φ : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A)
      (Ψ : C(spectrum ℂ b, ℂ) →⋆ₐ[ℂ] B),
      Continuous Φ → Continuous Ψ →
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) = a →
      Ψ ((ContinuousMap.id ℂ).restrict (spectrum ℂ b)) = b →
      ∀ f, φ (Φ f) = Ψ (f.comp ⟨Set.inclusion h, continuous_inclusion h⟩) := by
  subst b
  exact (unitalNaturality A B φ a ha).2

theorem augmentedNaturality : Spec.AugmentedNaturality.{u,v} := by
  intro A B _ _ φ a ha
  have hn : IsStarNormal (inclusion A a) := Unitization.isStarNormal_inr.mpr ha
  have he : Unitization.starMap φ (inclusion A a) = inclusion B (φ a) :=
    Unitization.starMap_inr φ a
  obtain ⟨h, H⟩ := transport (Unitization.starMap φ) (inclusion A a) _ hn he
  refine ⟨normal_image φ ha, h, Unitization.zero_mem_spectrum_inr ℂ ℂ a, ?_⟩
  intro Φ Ψ hΦ hΨ hid hres f hf
  obtain ⟨_, hker, _⟩ := Calculus.normalCalculus.2.2 A a ha Φ hΦ hid
  obtain ⟨b, hb⟩ := (hker f).mpr hf
  refine ⟨b, hb, ?_⟩
  exact (Unitization.starMap_inr φ b).symm.trans
    ((congrArg (Unitization.starMap φ) hb).trans (H Φ Ψ hΦ hΨ hid hres f))

end IndexGeometry.AN10.C02.Homomorphisms

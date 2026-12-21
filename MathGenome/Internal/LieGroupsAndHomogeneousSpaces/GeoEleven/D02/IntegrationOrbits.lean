import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegrationOrbits
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedQuotients

open scoped ContDiff Manifold

namespace GeoEleven.IntegrationOrbits

open Specs.GeoEleven.IntegrationOrbits
open Specs.GeoEleven.MarkedIntegration (LieGroupMarkingValue)
open Specs.GeoEleven.MarkedQuotients (IsMarkedQuotientValue)
open Specs.GeoEleven.LieGroups (SmoothGroupIsoValue groupHomDifferentialValue)
open GeoElevenSpecs.D02 (BasedCover)

universe e l a b c

private def asDiffeomorph {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group L] [TopologicalSpace L] [ChartedSpace E L]
    (f : SmoothGroupIsoValue (E := E) (F := E) L L) :
    L ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ L where
  toEquiv := f.val.toEquiv
  contMDiff_toFun := f.property.1
  contMDiff_invFun := f.property.2

section

variable {E : Type e} {L : Type l} {A : Type a}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
  [SimplyConnectedSpace L]
  [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]

omit [SimplyConnectedSpace L] in
private theorem integratedAction (m : LieGroupMarkingValue E L A)
    (lift : (A ≃ₗ⁅ℝ⁆ A) → SmoothGroupIsoValue (E := E) (F := E) L L)
    (hlift : ∀ a, LiftsAutomorphism m a (lift a))
    (hunique : ∀ a f, LiftsAutomorphism m a f → f = lift a) :
    IsIntegratedAction m lift := by
  have hid : (lift (LieEquiv.refl (R := ℝ) (L₁ := A))).val = MulEquiv.refl L := by
    let f : SmoothGroupIsoValue (E := E) (F := E) L L :=
      ⟨MulEquiv.refl L, contMDiff_id, contMDiff_id⟩
    have hf : LiftsAutomorphism m (LieEquiv.refl (R := ℝ) (L₁ := A)) f := by
      intro v
      change m (groupHomDifferentialValue (MonoidHom.id L) v) = m v
      rw [groupHomDifferential_id (E := E) (G := L)]
      rfl
    exact (congrArg Subtype.val (hunique _ f hf)).symm
  have hcomp (a b : A ≃ₗ⁅ℝ⁆ A) :
      (lift (a.trans b)).val = (lift a).val.trans (lift b).val := by
    let f : SmoothGroupIsoValue (E := E) (F := E) L L :=
      ⟨(lift a).val.trans (lift b).val,
        (lift b).property.1.comp (lift a).property.1,
        (lift a).property.2.comp (lift b).property.2⟩
    have hf : LiftsAutomorphism m (a.trans b) f := by
      intro v
      change m (groupHomDifferentialValue
        ((lift b).val.toMonoidHom.comp (lift a).val.toMonoidHom) v) = b (a (m v))
      rw [groupHomDifferential_comp _ _ (lift a).property.1 (lift b).property.1]
      change m (groupHomDifferentialValue (lift b).val.toMonoidHom
        (groupHomDifferentialValue (lift a).val.toMonoidHom v)) = _
      rw [hlift b _, hlift a v]
    exact (congrArg Subtype.val (hunique _ f hf)).symm
  refine ⟨hlift, hunique, hid, hcomp, ?_, ?_, ?_⟩
  · intro a Γ hc hd
    refine ⟨(Subgroup.map_mono hc).trans
      (Subgroup.map_center_le_center (lift a).val.surjective), ?_⟩
    exact hd.image (asDiffeomorph (lift a)).toHomeomorph.isInducing
  · intro Γ
    rw [hid]
    exact Γ.map_id
  · intro a b Γ
    rw [hcomp, Subgroup.map_map]
    rfl

private theorem quotientOrbitCriterion (m : LieGroupMarkingValue E L A)
    (lift : (A ≃ₗ⁅ℝ⁆ A) → SmoothGroupIsoValue (E := E) (F := E) L L)
    (hlift : ∀ a, LiftsAutomorphism m a (lift a)) :
    QuotientOrbitCriterion.{e, l, a, b, c} m lift := by
  intro Γ Δ _ _ B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mΓ mΔ hΓ hΔ
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := L ⧸ Γ)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := L ⧸ Γ)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := C) (G := L ⧸ Δ)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := C) (G := L ⧸ Δ)
  let q := QuotientGroup.mk' Γ
  let p := QuotientGroup.mk' Δ
  constructor
  · rintro ⟨e⟩
    let D := lieEquivDifferential e.val e.property.1 e.property.2
    let a := (mΓ.symm.trans D).trans mΔ
    let u := (lift a).val
    have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ q := hΓ.1.contMDiff
    have hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, C) ∞ p := hΔ.1.contMDiff
    have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u := (lift a).property.1
    have he : e.val.toMonoidHom.comp q = p.comp u.toMonoidHom := by
      refine hom_eq_of_differential_eq (e.val.toMonoidHom.comp q) (p.comp u.toMonoidHom)
        (e.property.1.comp hq) (hp.comp hu) ?_
      change groupHomDifferentialValue (e.val.toMonoidHom.comp q) =
        groupHomDifferentialValue (p.comp u.toMonoidHom)
      rw [groupHomDifferential_comp q e.val.toMonoidHom hq e.property.1,
        groupHomDifferential_comp u.toMonoidHom p hu hp]
      apply ContinuousLinearMap.ext
      intro v
      apply mΔ.injective
      change mΔ (D (groupHomDifferentialValue q v)) =
        mΔ (groupHomDifferentialValue p (groupHomDifferentialValue u.toMonoidHom v))
      rw [hΔ.2.2, hlift a v, ← hΓ.2.2]
      change mΔ (D (groupHomDifferentialValue q v)) =
        mΔ (D (mΓ.symm (mΓ (groupHomDifferentialValue q v))))
      rw [LieEquiv.symm_apply_apply]
    have hker : Γ = Δ.comap u.toMonoidHom := by
      have h := congrArg MonoidHom.ker he
      rw [MonoidHom.ker_comp_of_injective q e.val.toMonoidHom e.val.injective,
        ← MonoidHom.comap_ker] at h
      simpa only [q, p, QuotientGroup.ker_mk'] using h
    refine ⟨a, ?_⟩
    change Γ.map u.toMonoidHom = Δ
    rw [hker, Subgroup.map_comap_eq_self_of_surjective u.surjective]
  · rintro ⟨a, ha⟩
    let u := (lift a).val
    let φ := asDiffeomorph (lift a)
    let r := p.comp u.toMonoidHom
    have hrCover : BasedCover r (1 : L) (1 : L ⧸ Δ) :=
      ⟨hΔ.2.1.1.comp_homeomorph φ.toHomeomorph, hΔ.2.1.2.1.comp u.surjective, r.map_one⟩
    have hrLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, C) ∞ r := by
      intro x
      exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, C)) (P := L ⧸ Δ)
        (φ.isLocalDiffeomorph x) (hΔ.1 (u x))
    have hker : q.ker = r.ker := by
      change q.ker = (p.comp u.toMonoidHom).ker
      rw [← MonoidHom.comap_ker, show q.ker = Γ from QuotientGroup.ker_mk' Γ,
        show p.ker = Δ from QuotientGroup.ker_mk' Δ, ← ha]
      exact (Subgroup.comap_map_eq_self_of_injective u.injective Γ).symm
    obtain ⟨e, _⟩ := MarkedQuotients.smoothGroupIso_of_cover_kernel_eq q r
      hΓ.2.1 hrCover hΓ.1 hrLocal hker
    exact ⟨e⟩

end

theorem exists_integratedAction_quotientOrbit :
    exists_integratedAction_quotientOrbitType.{e, l, a, b, c} := by
  classical
  intro E L A _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
  have h (a : A ≃ₗ⁅ℝ⁆ A) := MarkedUniqueness.existsUnique_liftMarkingEquiv m m a
  let lift := fun a => Classical.choose (h a)
  have hlift (a : A ≃ₗ⁅ℝ⁆ A) : LiftsAutomorphism m a (lift a) :=
    (Classical.choose_spec (h a)).1
  exact ⟨lift, integratedAction m lift hlift (fun a => (Classical.choose_spec (h a)).2),
    quotientOrbitCriterion m lift hlift⟩

end GeoEleven.IntegrationOrbits

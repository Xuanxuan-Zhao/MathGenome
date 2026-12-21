import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactQuotient

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactTorusQuotient
open scoped ContDiff Manifold
open Specs.GeoEleven.VectorGroup (basisNormValue basisNormedSpaceValue)
open GeoEleven.D02.IntegralRootDatum (Realification rootKernel toReal)

namespace GeoEleven.D02.DatumCompactQuotient

universe u

/-- If the image of the first factor of a product group lies in the image of a
compact space, the quotient is covered by that space times the compact second
factor. -/
private theorem compactSpace_of_product_cover
    {Z K G Q : Type*} [Group Z] [Group K] [Group G]
    [TopologicalSpace Z] [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace Q]
    [ContinuousMul G] [CompactSpace K] [CompactSpace Q]
    (p : Z × K →* G) (hp : Continuous p) (hp_surj : Function.Surjective p)
    (t : Q → G) (ht : Continuous t) (hfirst : ∀ z : Z, ∃ x, t x = p (z, 1)) :
    CompactSpace G := by
  let cover : Q × K → G := fun x => t x.1 * p (1, x.2)
  have hcover : Continuous cover :=
    (ht.comp continuous_fst).mul (hp.comp (continuous_const.prodMk continuous_snd))
  refine Function.Surjective.compactSpace hcover ?_
  intro g
  obtain ⟨⟨z, k⟩, rfl⟩ := hp_surj g
  obtain ⟨x, hx⟩ := hfirst z
  refine ⟨(x, k), ?_⟩
  change t x * p (1, k) = p (z, k)
  rw [hx, ← map_mul]
  simp

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Compactness of the central quotient using its compact torus and compact
semisimple factor. -/
theorem realization_conditional
    (realize : Specs.GeoEleven.D02.CompactTorusQuotient.realizationType.{u}) :
    Specs.GeoEleven.D02.DatumCompactQuotient.realizationType.{u} := by
  intro Λ _ _ D
  obtain ⟨E, K, nE, nsE, fdE, gK, topK, t2K, scK, connK, simpK, cK, mK, lK,
    compactK, hrad, data⟩ := realize D
  refine ⟨E, K, nE, nsE, fdE, gK, topK, t2K, scK, connK, simpK, cK, mK, lK,
    compactK, hrad, ?_⟩
  obtain ⟨T, A, j, hmax, hdir, hexp, hper, hroots, torus⟩ := data
  refine ⟨T, A, j, hmax, hdir, hexp, hper, hroots, ?_⟩
  obtain ⟨cT, mT, lT, hembT, eT, heT, htop, kernel⟩ := torus
  refine ⟨cT, mT, lT, hembT, eT, heT, htop, ?_⟩
  obtain ⟨f, hf, hfs, hfl, hc, hpre, hΓTc, hΓTd, hΓc, hΓd, quotient⟩ := kernel
  refine ⟨f, hf, hfs, hfl, hc, hpre, hΓTc, hΓTd, hΓc, hΓd, ?_⟩
  obtain ⟨t2G, scG, connG, t2Q, scQ, connQ, compactQ, smooth⟩ := quotient
  refine ⟨t2G, scG, connG, ?_, t2Q, scQ, connQ, compactQ, smooth⟩
  obtain ⟨B, C, cG, cQ, mG, lG, mQ, lQ, hcover, hp, hq, t, ht, hemb, _⟩ := smooth
  letI := nE
  letI := nsE
  letI := gK
  letI := topK
  letI := compactK
  letI := compactQ
  letI := D.finite
  letI := basisNormValue (Realification Λ)
  letI := basisNormedSpaceValue (Realification Λ)
  let Z := Multiplicative (rootKernel D.roots)
  let lattice : Subgroup (Multiplicative (Realification Λ)) :=
    toReal.range.toAddSubgroup.toSubgroup
  let ι : Z × T →* Z × K := (MonoidHom.id _).prodMap T.subtype
  let Γ := (lattice.map f).map ι
  letI := Γ.normal_of_le_center hc
  letI := cG
  letI := lG
  letI := continuousMul_of_contMDiffMul (G := (Z × K) ⧸ Γ) 𝓘(ℝ, B) ∞
  refine compactSpace_of_product_cover (QuotientGroup.mk' Γ) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective Γ) t hemb.1.1.continuous ?_
  intro z
  obtain ⟨v, hv⟩ := hfs (z, 1)
  refine ⟨QuotientGroup.mk' lattice v, ?_⟩
  rw [ht, hv]
  rfl

end GeoEleven.D02.DatumCompactQuotient

universe v8_closure_5c0e45e7d301f417_u0
theorem _root_.«GeoEleven».«D02».«DatumCompactQuotient».«realization» : _root_.«Specs».«GeoEleven».«D02».«DatumCompactQuotient».«realizationType».{v8_closure_5c0e45e7d301f417_u0} :=
  @_root_.«GeoEleven».«D02».«DatumCompactQuotient».«realization_conditional».{v8_closure_5c0e45e7d301f417_u0} (@_root_.«GeoEleven».«D02».«CompactTorusQuotient».«realization».{v8_closure_5c0e45e7d301f417_u0})

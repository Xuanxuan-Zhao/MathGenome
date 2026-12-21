import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedQuotients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedUniqueness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDescent

open scoped ContDiff Manifold

namespace GeoEleven.MarkedQuotients

open Specs.GeoEleven.MarkedQuotients
open Specs.GeoEleven.MarkedIntegration (LieGroupMarkingValue MarkedGroupIsoValue)
open Specs.GeoEleven.LieGroups (SmoothGroupIsoValue groupHomDifferentialValue)
open GeoElevenSpecs.D02 (BasedCover)

/-- Two smooth covering homomorphisms with the same kernel induce an isomorphism
of their targets compatible with the projections. -/
theorem smoothGroupIso_of_cover_kernel_eq
    {E L B Q F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ChartedSpace B Q] [LieGroup 𝓘(ℝ, B) ∞ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    (q : L →* Q) (p : L →* G)
    (hq : BasedCover q (1 : L) (1 : Q)) (hp : BasedCover p (1 : L) (1 : G))
    (hqLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ q)
    (hpLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (hker : q.ker = p.ker) :
    ∃ e : SmoothGroupIsoValue (E := B) (F := F) Q G, e.val.toMonoidHom.comp q = p := by
  obtain ⟨f, ⟨hf, hfq⟩, _⟩ :=
    (D02.coverDescent q p hq hqLocal hpLocal.contMDiff).mp hker.le
  obtain ⟨g, ⟨hg, hgp⟩, _⟩ :=
    (D02.coverDescent p q hp hpLocal hqLocal.contMDiff).mp hker.ge
  have hfq_apply (x : L) : f (q x) = p x := DFunLike.congr_fun hfq x
  have hgp_apply (x : L) : g (p x) = q x := DFunLike.congr_fun hgp x
  let e : Q ≃* G :=
    { toFun := f
      invFun := g
      left_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hq.2.1 y
        rw [hfq_apply, hgp_apply]
      right_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hp.2.1 y
        rw [hgp_apply, hfq_apply]
      map_mul' := f.map_mul }
  exact ⟨⟨e, hf, hg⟩, hfq⟩

private theorem markedIso_of_cover_kernel_eq
    {E L B Q F G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ChartedSpace B Q] [LieGroup 𝓘(ℝ, B) ∞ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mQ : LieGroupMarkingValue B Q A) (mG : LieGroupMarkingValue F G A)
    (q : L →* Q) (p : L →* G)
    (hq : BasedCover q (1 : L) (1 : Q)) (hp : BasedCover p (1 : L) (1 : G))
    (hqLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ q)
    (hpLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (hker : q.ker = p.ker)
    (hmark : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) L,
      mQ (groupHomDifferentialValue q v) = mG (groupHomDifferentialValue p v)) :
    Nonempty (MarkedGroupIsoValue mQ mG) := by
  obtain ⟨e, he⟩ := smoothGroupIso_of_cover_kernel_eq q p hq hp hqLocal hpLocal hker
  obtain ⟨D, hD, hd⟩ := D02.coverDescentDifferential q p hq hqLocal hpLocal.contMDiff
  have heD := hd e.val.toMonoidHom e.property.1 he
  refine ⟨⟨e, fun v => ?_⟩⟩
  change mG (groupHomDifferentialValue e.val.toMonoidHom v) = mQ v
  rw [heD]
  change mG (groupHomDifferentialValue p (D.symm v)) = mQ v
  have hqD : groupHomDifferentialValue q (D.symm v) = v := by
    rw [← hD]
    exact D.apply_symm_apply v
  rw [← hmark, hqD]

theorem exists_markedQuotient : exists_markedQuotientType := by
  intro E L A _ _ _ _ _ _ _ _ _ _ _ _ _ _ mL Γ hc hd
  let := Γ.normal_of_le_center hc
  obtain ⟨_, hT, hSecond, B, charts, hM, hLie, hq, hCover, hSurj, hLocal, D, hD⟩ :=
    D02.discreteCentralQuotient (E := E) Γ hc hd
  let := charts
  let := hLie
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := L)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := L)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := L ⧸ Γ)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := L ⧸ Γ)
  refine ⟨hT, hSecond, hSurj.connectedSpace hq.continuous, B, charts, hM, hLie,
    D.symm.trans mL, hLocal, ⟨hCover, hSurj, map_one _⟩, ?_⟩
  intro v
  change mL (D.symm (groupHomDifferentialValue (QuotientGroup.mk' Γ) v)) = mL v
  rw [← hD v, D.symm_apply_apply]

theorem exists_iso_markedQuotient : exists_iso_markedQuotientType := by
  intro E L A _ _ _ _ _ _ _ _ _ _ _ _ _ _ mL
    F G _ _ _ _ _ _ _ _ _ _ _ mG
  obtain ⟨U, topology, π, e, hUniversal⟩ :=
    D02.exists_basedUniversalCover F G inferInstance (1 : G)
  let := topology
  let := hUniversal.2
  obtain ⟨hT, hSecond, group, charts, _, hM, hLie, f, hf, hLocal, _, hCenter, D, hD⟩ :=
    D02.exists_universalCoverLieGroup (E := F) π e hUniversal
  let := hT
  let := hSecond
  let := group
  let := charts
  let := hM
  let := hLie
  let mU : LieGroupMarkingValue F U A := D.trans mG
  obtain ⟨u, hu, _⟩ := MarkedUniqueness.existsUnique_liftMarkingEquiv mL mU
    (LieEquiv.refl (R := ℝ) (L₁ := A))
  let p : L →* G := f.comp u.val.toMonoidHom
  let coverIso : L ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ U :=
    { toEquiv := u.val.toEquiv
      contMDiff_toFun := u.property.1
      contMDiff_invFun := u.property.2 }
  have hfCover : BasedCover f (1 : U) (1 : G) := by
    refine ⟨?_, ?_, map_one _⟩
    · rw [hf]
      exact hUniversal.1.1
    · rw [hf]
      exact hUniversal.1.2.1
  have hpCover : BasedCover p (1 : L) (1 : G) :=
    ⟨hfCover.1.comp_homeomorph coverIso.toHomeomorph,
      hfCover.2.1.comp u.val.surjective, p.map_one⟩
  have hfLocal : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f := by
    rw [hf]
    exact hLocal
  have hpLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p := by
    intro x
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, F)) (P := G)
      (coverIso.isLocalDiffeomorph x) (hfLocal (u.val x))
  have hc : p.ker ≤ Subgroup.center L := by
    intro x hx
    have hx' : u.val x ∈ f.ker := hx
    have hc' := Subgroup.mem_center_iff.mp (hCenter hx')
    rw [Subgroup.mem_center_iff]
    intro y
    apply u.val.injective
    simpa only [map_mul] using hc' (u.val y)
  have hdisc : IsDiscrete (p.ker : Set L) :=
    isDiscrete_iff_discreteTopology.mpr (hpCover.1 1).discreteTopology_fiber
  have hpMark (v : GroupLieAlgebra 𝓘(ℝ, E) L) :
      mG (groupHomDifferentialValue p v) = mL v := by
    change mG (groupHomDifferentialValue (f.comp u.val.toMonoidHom) v) = _
    rw [groupHomDifferential_comp u.val.toMonoidHom f u.property.1 hfLocal.contMDiff]
    change mG (groupHomDifferentialValue f (groupHomDifferentialValue u.val.toMonoidHom v)) = _
    rw [← hD]
    exact hu v
  let := p.ker.normal_of_le_center hc
  obtain ⟨hQT, hQSecond, hQConnected, B, qcharts, qM, qLie, mQ, hmQ⟩ :=
    exists_markedQuotient mL p.ker hc hdisc
  let := hQT
  let := hQSecond
  let := qcharts
  let := qM
  let := qLie
  refine ⟨p.ker, hc, hdisc, hQT, hQSecond, hQConnected, B, qcharts, qM, qLie, mQ, hmQ, ?_⟩
  exact markedIso_of_cover_kernel_eq mQ mG (QuotientGroup.mk' p.ker) p
    hmQ.2.1 hpCover hmQ.1 hpLocal (QuotientGroup.ker_mk' _) fun v =>
      (hmQ.2.2 v).trans (hpMark v).symm

theorem markedQuotient_iso_iff : markedQuotient_iso_iffType := by
  intro E L A _ _ _ _ _ _ _ _ _ _ _ _ _ _ mL Γ Δ _ _ B C
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mΓ mΔ hΓ hΔ
  let q := QuotientGroup.mk' Γ
  let p := QuotientGroup.mk' Δ
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := C) (G := L ⧸ Δ)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := C) (G := L ⧸ Δ)
  constructor
  · rintro ⟨e⟩
    have he : (e.val.val.toMonoidHom).comp q = p := by
      apply hom_eq_of_differential_eq _ _
        (e.val.property.1.comp hΓ.1.contMDiff) hΔ.1.contMDiff
      change groupHomDifferentialValue (e.val.val.toMonoidHom.comp q) = groupHomDifferentialValue p
      rw [groupHomDifferential_comp q e.val.val.toMonoidHom hΓ.1.contMDiff e.val.property.1]
      apply ContinuousLinearMap.ext
      intro v
      apply mΔ.injective
      change mΔ (groupHomDifferentialValue e.val.val.toMonoidHom (groupHomDifferentialValue q v)) =
        mΔ (groupHomDifferentialValue p v)
      exact (e.property _).trans ((hΓ.2.2 v).trans (hΔ.2.2 v).symm)
    have hk := congrArg MonoidHom.ker he
    rw [MonoidHom.ker_comp_of_injective q e.val.val.toMonoidHom e.val.val.injective] at hk
    simpa only [q, p, QuotientGroup.ker_mk'] using hk
  · intro h
    exact markedIso_of_cover_kernel_eq mΓ mΔ q p hΓ.2.1 hΔ.2.1 hΓ.1 hΔ.1
      (by simpa only [q, p, QuotientGroup.ker_mk']) fun v =>
        (hΓ.2.2 v).trans (hΔ.2.2 v).symm

end GeoEleven.MarkedQuotients

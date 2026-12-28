import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal

namespace JointTopology.Bundles.API
universe u

abbrev RightAction : Expected.RightActionType := @Specs.Geo0702.Core.Principal.RightAction
abbrev PrincipalChart : Expected.PrincipalChartType := @Specs.Geo0702.Core.Principal.PrincipalChart
abbrev PrincipalBundle : Expected.PrincipalBundleType := @Specs.Geo0702.Core.Principal.PrincipalBundle
abbrev PrincipalSection : Expected.PrincipalSectionType := @Specs.Geo0702.Core.Principal.PrincipalSection
abbrev PrincipalIso : Expected.PrincipalIsoType := @Specs.Geo0702.Core.Principal.PrincipalIso
abbrev ContinuousRepresentation : Expected.ContinuousRepresentationType := @Specs.Geo0702.Core.Principal.ContinuousRepresentation
abbrev LocalChart : Expected.LocalChartType := @JointTopology.Bundles.LocalChart
abbrev LocalBundle : Expected.LocalBundleType := @JointTopology.Bundles.LocalBundle
abbrev OrdinaryBundle : Expected.OrdinaryBundleType := @JointTopology.Bundles.OrdinaryBundle
abbrev BundleMap : Expected.BundleMapType := @JointTopology.Bundles.BundleMap
abbrev BundleIso : Expected.BundleIsoType := @JointTopology.Bundles.BundleIso
abbrev BundleSection : Expected.BundleSectionType := @JointTopology.Bundles.BundleSection
abbrev PrincipalMap : Expected.PrincipalMapType := @JointTopology.Bundles.PrincipalMap
abbrev PrincipalCover : Expected.PrincipalCoverType := @JointTopology.Bundles.PrincipalCover
abbrev PrincipalObject : Expected.PrincipalObjectType := @JointTopology.Bundles.PrincipalObject
abbrev BundleObject : Expected.BundleObjectType := @JointTopology.Bundles.BundleObject
abbrev PrincipalClasses : Expected.PrincipalClassesType := @JointTopology.Bundles.PrincipalClasses
abbrev BundleClasses : Expected.BundleClassesType := @JointTopology.Bundles.BundleClasses

theorem uniqueAction : Expected.uniqueActionType.{u} := by
  intro G X E _ _ _ _ B p q hpq
  obtain ⟨c, _, hp⟩ := B.covers (B.proj p)
  have hq : B.proj q ∈ c.baseSet := hpq ▸ hp
  let a : B.proj ⁻¹' c.baseSet := ⟨p, hp⟩
  let b : B.proj ⁻¹' c.baseSet := ⟨q, hq⟩
  have coord (g : G) : B.action.act p g = q ↔
      (c.trivialization a).2 * g = (c.trivialization b).2 := by
    have hg : B.proj (B.action.act a.val g) ∈ c.baseSet := by
      rw [B.proj_act]
      exact hp
    let d : B.proj ⁻¹' c.baseSet := ⟨B.action.act a.val g, hg⟩
    rw [← c.equivariant a g hg]
    constructor
    · intro h
      have hd : d = b := Subtype.ext h
      exact congrArg (fun z => (c.trivialization z).2) hd
    · intro h
      have hd : d = b := by
        apply c.trivialization.injective
        refine Prod.ext (Subtype.ext ?_) h
        rw [c.over_base, c.over_base]
        exact (B.proj_act p g).trans hpq
      exact congrArg Subtype.val hd
  refine ⟨(c.trivialization a).2⁻¹ * (c.trivialization b).2,
    (coord _).mpr (mul_inv_cancel_left _ _), ?_⟩
  intro g h
  exact (eq_inv_mul_iff_mul_eq).mpr ((coord g).mp h)

end JointTopology.Bundles.API

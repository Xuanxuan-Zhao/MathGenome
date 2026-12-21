import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.PrincipalShear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections

open Set Function MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.PrincipalCriterion
open Specs.GeoEleven.PrincipalShear (BaseCoordinates PairModel)

/-- Use the inverse shear on the pair formed by the section and the original point. -/
theorem principalBundleChartOfSection : principalBundleChartOfSectionType := by
  classical
  unfold principalBundleChartOfSectionType
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    π hπ hsur hact hover S c hc hslice e he U s hs
  let : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
  have : IsManifold 𝓘(ℝ, EP × EP) ∞ (P × P) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod P P
  let V : Opens P := ⟨π ⁻¹' (U : Set B), U.isOpen.preimage hπ.continuous⟩
  let base : V → U := fun p => ⟨π p.val, p.property⟩
  let pair : V → S := fun p => ⟨(s (base p), p.val), hs.2 (base p)⟩
  have hbase : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB) ∞ base :=
    (ContMDiff.subtypeVal_comp_iff U base).mp (hπ.comp contMDiff_subtype_val)
  have hpair : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, PairModel EP EB) ∞ pair := by
    intro p
    apply embeddedSliceFactor (B := BaseCoordinates EB) hslice pair p
    rw [modelWithCornersSelf_prod]
    exact ((hs.1.comp hbase).prodMk contMDiff_subtype_val).contMDiffAt
  let toChart : P → B × H := fun p =>
    (π p, if hp : π p ∈ U then (e.symm (pair ⟨p, hp⟩)).2 else 1)
  let sectionExtension : B → P := fun b =>
    if hb : b ∈ U then s ⟨b, hb⟩ else surjInv hsur b
  let fromChart : B × H → P := fun z => op z.2 • sectionExtension z.1
  let T : Set (B × H) := (U : Set B) ×ˢ univ
  have toChart_on (p : V) : toChart p.val = (π p.val, (e.symm (pair p)).2) := by
    simp [toChart, show π p.val ∈ U from p.property]
  have fromChart_on (b : U) (h : H) : fromChart (b.val, h) = op h • s b := by
    simp [fromChart, sectionExtension, b.property]
  have toChart_mem (p : V) : toChart p.val ∈ T := ⟨p.property, mem_univ _⟩
  have fromChart_base (z : B × H) (hz : z ∈ T) : π (fromChart z) = z.1 := by
    have hb : z.1 ∈ U := hz.1
    calc
      π (fromChart z) = π (op z.2 • s ⟨z.1, hb⟩) :=
        congrArg π (fromChart_on ⟨z.1, hb⟩ z.2)
      _ = z.1 := (hover _ _).trans (hs.2 ⟨z.1, hb⟩)
  have fromChart_mem (z : B × H) (hz : z ∈ T) : fromChart z ∈ V := by
    change π (fromChart z) ∈ U
    rw [fromChart_base z hz]
    exact hz.1
  have left_inv (p : P) (hp : p ∈ V) : fromChart (toChart p) = p := by
    let x : V := ⟨p, hp⟩
    rw [toChart_on x, fromChart_on (base x)]
    have he_inv := he (e.symm (pair x))
    rw [e.apply_symm_apply] at he_inv
    have hfst : s (base x) = (e.symm (pair x)).1 := congrArg Prod.fst he_inv
    rw [hfst]
    exact (congrArg Prod.snd he_inv).symm
  have right_inv (z : B × H) (hz : z ∈ T) : toChart (fromChart z) = z := by
    let b : U := ⟨z.1, hz.1⟩
    let p : V := ⟨fromChart z, fromChart_mem z hz⟩
    have hp : p.val = op z.2 • s b := fromChart_on b z.2
    have hb : base p = b := Subtype.ext (fromChart_base z hz)
    have hpair_eq : e (s b, z.2) = pair p := by
      apply Subtype.ext
      change (e (s b, z.2)).val = (s (base p), p.val)
      rw [he, hb, hp]
    rw [toChart_on p, ← hpair_eq, e.symm_apply_apply]
    exact Prod.ext (fromChart_base z hz) rfl
  let : ChartedSpace (EB × EH) (B × H) := prodChartedSpace EB B EH H
  have hto : ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞ toChart V := by
    have hrestrict : ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞
        (fun p : V => toChart p.val) := by
      simp_rw [toChart_on]
      exact (hπ.comp contMDiff_subtype_val).prodMk (e.symm.contMDiff.comp hpair).snd
    intro p hp
    exact ((contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : V))).mp
      (hrestrict ⟨p, hp⟩)).contMDiffWithinAt
  have hsection : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞ sectionExtension U := by
    have hrestrict : (fun b : U => sectionExtension b.val) = s := by
      funext b
      simp [sectionExtension, b.property]
    intro b hb
    have h : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞
        (fun b : U => sectionExtension b.val) := hrestrict.symm ▸ hs.1
    exact ((contMDiffAt_subtype_iff (x := (⟨b, hb⟩ : U))).mp
      (h ⟨b, hb⟩)).contMDiffWithinAt
  have hfrom : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) 𝓘(ℝ, EP) ∞ fromChart T := by
    exact hact.comp_contMDiffOn
      ((hsection.comp contMDiffOn_fst mapsTo_fst_prod).prodMk contMDiffOn_snd)
  let chart : OpenPartialHomeomorph P (B × H) :=
    { toPartialEquiv :=
        { toFun := toChart
          invFun := fromChart
          source := V
          target := T
          map_source' := fun {_} hp => toChart_mem ⟨_, hp⟩
          map_target' := fun {z} hz => fromChart_mem z hz
          left_inv' := fun {p} => left_inv p
          right_inv' := fun {z} => right_inv z }
      continuousOn_toFun := hto.continuousOn
      continuousOn_invFun := hfrom.continuousOn
      open_source := V.isOpen
      open_target := U.isOpen.prod isOpen_univ }
  refine ⟨{ baseSet := U
            chart := chart
            source_eq := rfl
            target_eq := rfl
            over_base := fun _ _ => rfl
            smooth_toFun := hto
            smooth_invFun := hfrom
            equivariant := ?_ }, rfl, fromChart_on, fun p hp => toChart_on ⟨p, hp⟩⟩
  intro p hp h
  change toChart (op h • p) = ((toChart p).1, (toChart p).2 * h)
  let z := toChart p
  have hz : z ∈ T := toChart_mem ⟨p, hp⟩
  have hh : fromChart (z.1, z.2 * h) = op h • p := by
    let b : U := ⟨z.1, hz.1⟩
    calc
      fromChart (z.1, z.2 * h) = op (z.2 * h) • s b := fromChart_on b _
      _ = op h • fromChart z := by
        rw [show fromChart z = op z.2 • s b from fromChart_on b z.2, op_smul_op_smul]
      _ = op h • p := congrArg (op h • ·) (left_inv p hp)
  rw [← hh]
  exact right_inv _ ⟨hz.1, mem_univ _⟩

/-- The local product and shear formulations of principality are equivalent. -/
theorem principalBundle_iff_shear : principalBundle_iff_shearType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    π hact hover
  constructor
  · intro h
    obtain ⟨c, hslice, hm, _, e, he, _⟩ := principalBundleShear π h
    exact ⟨(principalBundleSubmersion π h).1, (principalBundleSubmersion π h).2,
      c, hslice, hm, e, he⟩
  · rintro ⟨hsur, hsub, c, hslice, hm, e, he⟩
    let S : Set (P × P) := {z | π z.1 = π z.2}
    let : ChartedSpace (PairModel EP EB) S := c
    have : IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S := hm
    refine ⟨hsub.1, hsur, hact, hover, ?_⟩
    intro b
    obtain ⟨p, rfl⟩ := hsur b
    obtain ⟨W, s, hW, hp, hs, _, hsec⟩ := submersionLocalSection hsub p
    let U : Opens B := ⟨W, hW⟩
    have hsmooth : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞ (fun b : U => s b.val) := by
      intro b
      exact (contMDiffAt_subtype_iff (x := b)).mpr
        ((hs b.val b.property).contMDiffAt (hW.mem_nhds b.property))
    obtain ⟨d, hd, _⟩ := principalBundleChartOfSection π hsub.1 hsur hact hover hslice e he U
      (fun b : U => s b.val) ⟨hsmooth, fun b => hsec b.val b.property⟩
    exact ⟨d, hd.symm ▸ hp⟩

/-- Apply the smooth torsor-fiber theorem to the bundle recovered from the shear. -/
theorem principalBundleFiberOfShear : principalBundleFiberOfShearType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    π hsur hsub hact hover hshear
  have hπ := (principalBundle_iff_shear π hact hover).2 ⟨hsur, hsub, hshear⟩
  exact ⟨hπ, principalBundleFiber π hπ⟩

end GeoEleven

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Embedding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.CompatibleExhaustion
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter
open scoped Topology

namespace YeChenII
namespace Uniform

open DiskSpec (S unitDisk)
open PathSpaceSpec EmbeddingSpec LoopSeparationSpec CoverdefsSpec
open D12Complex (sphereCoordinate HolomorphicGermAt)
open P202Specs.Topology P202.Topology.SubgroupCoverConstruction

open private coordinate_open coordinate_inverse_continuous coordinate_continuousAt from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private mem_chart_target from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace

private def transported {U : Set S} {u : U} {Ω : Set ℂ}
    (h : Surface u ≃ₜ Ω) (z : ℂ) : S := by
  classical
  exact if hz : z ∈ Ω then (projection (h.symm ⟨z, hz⟩)).val else u.val

private theorem transported_apply {U : Set S} {u : U} {Ω : Set ℂ}
    (h : Surface u ≃ₜ Ω) (z : Ω) :
    transported h z.val = (projection (h.symm z)).val := by
  simp [transported, z.property]

private theorem sheet_transport {U : Set S} {u y : U} {Ω : Set ℂ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (h : Surface u ≃ₜ Ω)
    (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y) (hy : y ∈ D.carrier)
    (e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius)
    (he : EndpointChart D (sheet a D.carrier) e)
    (f g : ℂ → ℂ) (hf : Represents e (fun x => (h x).val) f)
    (hfhol : DiskSpec.HolomorphicOn (Metric.ball D.center D.radius) f)
    (hg : DifferentiableOn ℂ g (f '' Metric.ball D.center D.radius))
    (hgf : LeftInvOn g f (Metric.ball D.center D.radius))
    {t : ℂ} (ht : t ∈ Ω) (hts : h.symm ⟨t, ht⟩ ∈ sheet a D.carrier) :
    D12Complex.PlaneSphereHolomorphicAt (transported h) t ∧
    ∃ (W : Set ℂ) (Z : Set S) (k : S → ℂ),
      IsOpen W ∧ IsOpen Z ∧ t ∈ W ∧ transported h t ∈ Z ∧ W ⊆ Ω ∧ Z ⊆ U ∧
      MapsTo (transported h) W Z ∧ MapsTo k Z W ∧
      LeftInvOn k (transported h) W ∧ RightInvOn k (transported h) Z ∧
      DiskSpec.SpherePlaneHolomorphicOn Z k := by
  let B := Metric.ball D.center D.radius
  let C := sphereCoordinate D.coord
  let Z := U ∩ (C.source ∩ C ⁻¹' B)
  let W := Subtype.val '' (h.symm ⁻¹' sheet a D.carrier)
  let k : S → ℂ := f ∘ C
  have hW : IsOpen W :=
    hΩ.isOpenMap_subtype_val _ ((YeChenII.PathSpace.sheet_chart hU D a hy).1.preimage
      h.symm.continuous)
  have hC : ContinuousOn C C.source :=
    fun p hp => (coordinate_continuousAt D.coord p hp).continuousWithinAt
  have hZ : IsOpen Z :=
    hU.inter (hC.isOpen_inter_preimage (coordinate_open D.coord) Metric.isOpen_ball)
  have hWt : t ∈ W := ⟨⟨t, ht⟩, hts, rfl⟩
  have hWΩ : W ⊆ Ω := by rintro _ ⟨v, _, rfl⟩; exact v.property
  have hWcoord (v : Ω) (hv : h.symm v ∈ sheet a D.carrier) :
      let z := e ⟨h.symm v, hv⟩
      z.val = C (transported h v.val) ∧ f z.val = v.val := by
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [transported_apply]
      exact he _
    · rw [hf, e.symm_apply_apply]
      exact congrArg Subtype.val (h.apply_symm_apply v)
  have hmap : MapsTo (transported h) W Z := by
    rintro _ ⟨v, hv, rfl⟩
    have hs := sheet_endpoint_mem (⊥ : Subgroup (Pi1 U u)) a hv
    rw [transported_apply]
    exact ⟨(projection (h.symm v)).property, hs⟩
  have hleft : LeftInvOn k (transported h) W := by
    rintro _ ⟨v, hv, rfl⟩
    exact (congrArg f (hWcoord v hv).1).symm.trans (hWcoord v hv).2
  have hinv (p : S) (hp : p ∈ Z) :
      k p ∈ W ∧ transported h (k p) = p := by
    let z : B := ⟨C p, hp.2.2⟩
    let x := e.symm z
    have hval : k p = (h x.val).val := hf z
    have hmem : h x.val ∈ h.symm ⁻¹' sheet a D.carrier := by
      change h.symm (h x.val) ∈ sheet a D.carrier
      rw [h.symm_apply_apply]
      exact x.property
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact ⟨h x.val, hmem, rfl⟩
    · rw [hval, transported_apply, h.symm_apply_apply]
      have hs := sheet_endpoint_mem (⊥ : Subgroup (Pi1 U u)) a x.property
      apply C.injOn hs.1 hp.2.1
      exact (he x).symm.trans (congrArg Subtype.val (e.apply_symm_apply z))
  have hGerm {F : ℂ → ℂ} {V : Set ℂ} {v : ℂ} (hV : IsOpen V)
      (hv : v ∈ V) (hF : DifferentiableOn ℂ F V) : HolomorphicGermAt F v :=
    ⟨V, hv, ⟨hV, fun w hw => (hF w hw).differentiableAt (hV.mem_nhds hw)⟩⟩
  refine ⟨?_, ⟨W, Z, k, hW, hZ, hWt, hmap hWt, hWΩ, inter_subset_left,
    hmap, fun p hp => (hinv p hp).1, hleft, fun p hp => (hinv p hp).2, ?_⟩⟩
  · have hgerm : HolomorphicGermAt g t := by
      apply hGerm (hW) hWt (hg.mono ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, (e ⟨h.symm v, hv⟩).property, (hWcoord v hv).2⟩
    refine ⟨?_, D.coord, (hmap hWt).2.1, hgerm.congr ?_⟩
    · -- The transported projection agrees with the inverse chart applied to g.
      have hc : Continuous C.symm := coordinate_inverse_continuous D.coord
      apply (hc.continuousAt.comp hgerm.differentiableAt.continuousAt).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds hWt] with v hv
      have hgv : g v = C (transported h v) := by
        exact (congrArg g (hleft hv)).symm.trans (hgf (hmap hv).2.2)
      exact ((congrArg C.symm hgv).trans (C.left_inv (hmap hv).2.1)).symm
    · filter_upwards [hW.mem_nhds hWt] with v hv
      exact (congrArg g (hleft hv)).symm.trans (hgf (hmap hv).2.2)
  · change D12Complex.SphereHolomorphicOn Z (D12Complex.sphereFinite ∘ k)
    refine ⟨hZ, fun p hp => ⟨?_, D.coord, .finite, hp.2.1, OnePoint.coe_ne_infty _, ?_⟩⟩
    · exact D12Complex.continuous_sphereFinite.continuousAt.comp
        ((hfhol.2 _ hp.2.2).continuousAt.comp (coordinate_continuousAt D.coord p hp.2.1))
    · refine (show HolomorphicGermAt f (C p) from ⟨B, hp.2.2, hfhol⟩).congr ?_
      apply Eventually.of_forall
      intro z
      have hz : z ∈ C.target := mem_chart_target D.coord z
      change f z = f (C (C.symm z))
      rw [C.right_inv hz]

private theorem biholomorphic_cover {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair A B f g) :
    LiftSpec.HolomorphicCover (E := .plane) (B := .plane) A B f := by
  obtain ⟨hf, hg, hmf, hmg, hl, hr⟩ := h
  have hfc : ContinuousOn f A := fun x hx => (hf.2 x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g B := fun x hx => (hg.2 x hx).continuousAt.continuousWithinAt
  let e : A ≃ₜ B :=
    { toFun := fun x => ⟨f x, hmf x.property⟩
      invFun := fun y => ⟨g y, hmg y.property⟩
      left_inv := fun x => Subtype.ext (hl x.property)
      right_inv := fun y => Subtype.ext (hr y.property)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hfc).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hgc).subtype_mk _ }
  have he : IsCoveringMap (e : A → B) := by
    intro y
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PUnit.{1})
    refine ⟨inferInstance, univ, mem_univ _, isOpen_univ,
      isOpen_univ.preimage e.continuous, ?_, ?_⟩
    · exact (Homeomorph.Set.univ A).trans
        (e.trans ((Homeomorph.Set.univ B).symm.trans (Homeomorph.prodPUnit _).symm))
    · intro x
      rfl
  exact ⟨hf, hg.1, ⟨hmf, e.surjective, he⟩, fun x hx =>
    ⟨A, B, g, hf.1, hg.1, hx, hmf hx, subset_rfl, subset_rfl, hmf, hmg, hl, hr, hg⟩⟩

open private exists_other_mem_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Embedding

private theorem cover_domain {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (u : U) :
    ∃ p : ℂ → S, CoverdefsSpec.IsPlaneSphereHolomorphicCover unitDisk U p ∧ p 0 = u.val := by
  obtain ⟨T⟩ := YeChenII.tower hU hC hO u
  obtain ⟨_, _, _, _, _, _, Ω, h, _, _, _, _, _, _, hΩ, hsc, h0, _, hcharts⟩ :=
    YeChenII.embedding hU hC hO u T
  let q := transported h
  have hcharts' (t : ℂ) (ht : t ∈ Ω) :
      D12Complex.PlaneSphereHolomorphicAt q t ∧
      ∃ (W : Set ℂ) (Z : Set S) (k : S → ℂ),
        IsOpen W ∧ IsOpen Z ∧ t ∈ W ∧ q t ∈ Z ∧ W ⊆ Ω ∧ Z ⊆ U ∧
        MapsTo q W Z ∧ MapsTo k Z W ∧ LeftInvOn k q W ∧ RightInvOn k q Z ∧
        DiskSpec.SpherePlaneHolomorphicOn Z k := by
    obtain ⟨c, hc⟩ := Embedding.Chart.exists_mem (u := u) hU (h.symm ⟨t, ht⟩)
    obtain ⟨_, f, g, _, hf, hfh, hgh, hgf, _⟩ :=
      hcharts c.disk c.path c.mem_disk c.coord c.endpoint
    exact sheet_transport hU hΩ.2.1 h c.disk c.path c.mem_disk c.coord c.endpoint
      f g hf hfh.1 hgh hgf ht hc
  have hO' : ∃ a b c : S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have hp := (YeChenII.PathSpace.surface hU hC hO' u).1
  have hm : MapsTo q Ω U := by
    intro z hz
    change transported h ((⟨z, hz⟩ : Ω).val) ∈ U
    rw [transported_apply]
    exact (projection (h.symm ⟨z, hz⟩)).property
  have hcov : LiftSpec.HolomorphicCover (E := .plane) (B := .sphere) Ω U q := by
    refine ⟨⟨hΩ.2.1, fun t ht => (hcharts' t ht).1⟩, hU, ⟨hm, ?_, ?_⟩,
      fun t ht => (hcharts' t ht).2⟩
    · have he : (fun z : Ω => (⟨q z, hm z.property⟩ : U)) = projection ∘ h.symm :=
        funext fun z => Subtype.ext (transported_apply h z)
      rw [he]
      exact hp.1.comp h.symm.surjective
    · have he : (fun z : Ω => (⟨q z, hm z.property⟩ : U)) = projection ∘ h.symm :=
        funext fun z => Subtype.ext (transported_apply h z)
      rw [he]
      exact hp.2.comp_homeomorph h.symm
  have hzero : (0 : ℂ) ∈ Ω := h0 ▸ (h (basepoint u)).property
  have hq0 : q 0 = u.val := by
    have he : (⟨0, hzero⟩ : Ω) = h (basepoint u) := Subtype.ext h0.symm
    change transported h ((⟨0, hzero⟩ : Ω).val) = _
    rw [transported_apply, he, h.symm_apply_apply]
    rfl
  have hproper : Ω ≠ univ := by
    intro hall
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    have ho (v : S) (hv : v ∉ U) (z : ℂ) : q z ≠ v :=
      fun he => hv (he ▸ hm (hall.symm ▸ mem_univ z))
    have hh : DiskSpec.PlaneSphereHolomorphicOn univ q := hall ▸ hcov.1
    obtain ⟨v, hv⟩ := D12Complex.MeromorphicLittlePicard.sphere_little_picard
      q a b c hh hab hac hbc (ho a ha) (ho b hb) (ho c hc)
    obtain ⟨W, _, k, hW, _, h0W, _, _, _, _, _, hl, _, _⟩ := (hcharts' 0 hzero).2
    obtain ⟨w, hw, hne⟩ := exists_other_mem_open hW h0W
    apply hne
    calc
      w = k (q w) := (hl hw).symm
      _ = k (q 0) := congrArg k ((hv w).trans (hv 0).symm)
      _ = 0 := hl h0W
  obtain ⟨F, G, hFG, _, hG0, _, _⟩ :=
    YeChenII.normalized_riemann_pair Ω hΩ hsc hproper 0 hzero
  have hG := biholomorphic_cover
    (show D12Complex.BiholomorphicPair unitDisk Ω G F from
      ⟨hFG.2.1, hFG.1, hFG.2.2.2.1, hFG.2.2.1, hFG.2.2.2.2.2, hFG.2.2.2.2.1⟩)
  exact ⟨q ∘ G, Lift.holomorphic_cover_comp hG hcov, (congrArg q hG0).trans hq0⟩

end Uniform

theorem exists_pointed_disk_cover : UniformSpec.exists_pointed_disk_cover_type := by
  intro U hU hC hO x hx
  obtain ⟨p, hp, h0⟩ := Uniform.cover_domain hU hC hO ⟨x, hx⟩
  exact ⟨p, hx, (hC.2.connectedComponentIn hx).symm ▸ hp, h0⟩

theorem isHyperbolic_of_omitsThree : UniformSpec.isHyperbolic_of_omitsThree_type := by
  intro U hU hO
  let : LocallyConnectedSpace DiskSpec.S := D12Complex.Ch15.sphere_locallyConnected
  refine ⟨hU, fun x hx => ?_⟩
  let V := connectedComponentIn U x
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hVO : LoopSeparationSpec.OmitsThree V := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    exact ⟨a, fun h => ha (connectedComponentIn_subset U x h),
      b, fun h => hb (connectedComponentIn_subset U x h),
      c, fun h => hc (connectedComponentIn_subset U x h), hab, hac, hbc⟩
  obtain ⟨p, hp, h0⟩ := Uniform.cover_domain (U := V) hU.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) hVO ⟨x, hxV⟩
  exact ⟨p, hx, hp, h0⟩

end YeChenII

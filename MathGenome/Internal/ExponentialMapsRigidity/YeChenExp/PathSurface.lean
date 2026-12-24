import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PathSurface
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PolygonLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubgroupCoverConstruction

noncomputable section

namespace YeChenExp.PathSurface

open Set Function Filter Topology TopologicalSpace
open P202Specs.Topology P202.Topology P202.Topology.SubgroupCoverConstruction
open Specs.YeChenExp.PathSurface
open Specs.YeChenExp.Base (Sphere)
open Specs.YeChenExp.Geometry (sphereCharts)
open scoped unitInterval

abbrev Surface : Surface_type := @Specs.YeChenExp.PathSurface.Surface
abbrev projection : projection_type := @Specs.YeChenExp.PathSurface.projection
abbrev basepoint : basepoint_type := @Specs.YeChenExp.PathSurface.basepoint
abbrev classOf : classOf_type := @Specs.YeChenExp.PathSurface.classOf
abbrev sheet : sheet_type := @Specs.YeChenExp.PathSurface.sheet
abbrev CoordinateDisk : CoordinateDisk_type := Specs.YeChenExp.PathSurface.CoordinateDisk
abbrev CoordinateDisk.carrier {U : Set Sphere} (D : CoordinateDisk U) :=
  Specs.YeChenExp.PathSurface.CoordinateDisk.carrier D
abbrev EndpointChart : EndpointChart_type := @Specs.YeChenExp.PathSurface.EndpointChart
abbrev sheetsOver : sheetsOver_type := @Specs.YeChenExp.PathSurface.sheetsOver
abbrev charts : charts_type := @Specs.YeChenExp.PathSurface.charts

theorem projection_class : projection_class_type := fun _ => rfl

theorem projection_basepoint : projection_basepoint_type := fun _ => rfl

private theorem trivial_subgroup {B : Type*} [TopologicalSpace B] {b y : B}
    (a c : Path.Homotopic.Quotient b y) :
    SubgroupCover.mkClass (⊥ : Subgroup (Pi1 B b)) a =
      SubgroupCover.mkClass ⊥ c ↔ a = c := by
  rw [mkClass_eq_iff, Subgroup.mem_bot]
  change ofClass (a.trans c.symm) = ofClass (.refl b) ↔ a = c
  have hinj : Injective (ofClass (x := b)) := fun _ _ h => by
    simpa only [pathClass_ofClass] using congrArg pathClass h
  constructor
  · intro h
    have he := congrArg (fun k => k.trans c) (hinj h)
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using he
  · rintro rfl
    rw [Path.Homotopic.Quotient.trans_symm]

theorem quotient_eq : Specs.YeChenExp.PathSurface.quotient_eq_type := by
  intro U u y a b
  exact (trivial_subgroup (.mk a) (.mk b)).trans Path.Homotopic.Quotient.eq


private theorem disk_open {U : Set Sphere} (D : CoordinateDisk U) :
    IsOpen D.carrier := by
  obtain ⟨hs, _, hc, _⟩ := Cover.sphere_atlas.2.1 D.coord D.mem_atlas
  exact (hc.isOpen_inter_preimage hs Metric.isOpen_ball).preimage continuous_subtype_val

private theorem ball_in_target {U : Set Sphere} (D : CoordinateDisk U) :
    Metric.ball D.center D.radius ⊆ D.coord.target :=
  Metric.ball_subset_closedBall.trans D.closed_in_target

private def diskHomeomorph {U : Set Sphere} (D : CoordinateDisk U) :
    D.carrier ≃ₜ Metric.ball D.center D.radius where
  toFun x := ⟨D.coord x.val.val, x.property.2⟩
  invFun z := ⟨⟨D.coord.symm z.val,
      D.closed_inside (Metric.ball_subset_closedBall z.property)⟩,
    D.coord.map_target (ball_in_target D z.property),
    by
      change D.coord (D.coord.symm z.val) ∈ _
      rw [D.coord.right_inv (ball_in_target D z.property)]
      exact z.property⟩
  left_inv x := Subtype.ext (Subtype.ext (D.coord.left_inv x.property.1))
  right_inv z := Subtype.ext (D.coord.right_inv (ball_in_target D z.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Cover.sphere_atlas.2.1 D.coord D.mem_atlas).2.2.1.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property.1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (Cover.sphere_atlas.2.1 D.coord D.mem_atlas).2.2.2.comp_continuous
      continuous_subtype_val (fun z => ball_in_target D z.property)

private theorem disk_coverNeighborhood {U : Set Sphere} (D : CoordinateDisk U) :
    CoverNeighborhood D.carrier := by
  let : ContractibleSpace (Metric.ball D.center D.radius) :=
    (convex_ball _ _).contractibleSpace ⟨D.center, Metric.mem_ball_self D.radius_pos⟩
  have hs : IsSimplyConnected D.carrier :=
    (diskHomeomorph D).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨hp, hloop⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hs
  refine ⟨disk_open D, hp, fun x _ a ha => ?_⟩
  obtain ⟨F, _⟩ := hloop x a ha
  apply pathClass_injective
  rw [pathClass_loopClass, pathClass_one]
  exact Quotient.sound ⟨F⟩


private theorem disk_small {U : Set Sphere} (hU : IsOpen U)
    {V : Set U} (hV : IsOpen V) {y : U} (hy : y ∈ V) :
    ∃ D : CoordinateDisk U, y ∈ D.carrier ∧ D.carrier ⊆ V := by
  obtain ⟨c, hc, hyc⟩ := Cover.sphere_atlas.1 y.val
  obtain ⟨_, ht, _, hsymm⟩ := Cover.sphere_atlas.2.1 c hc
  let W : Set Sphere := Subtype.val '' V
  have hW : IsOpen W := hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hO := hsymm.isOpen_inter_preimage ht hW
  have hyO : c y.val ∈ c.target ∩ c.symm ⁻¹' W := by
    refine ⟨c.map_source hyc, ?_⟩
    rw [mem_preimage, c.left_inv hyc]
    exact ⟨y, hy, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO _ hyO
  have hh : Metric.closedBall (c y.val) (r / 2) ⊆ c.target ∩ c.symm ⁻¹' W :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨⟨c, hc, c y.val, r / 2, half_pos hr, hh.trans inter_subset_left, ?_⟩,
    ⟨hyc, Metric.mem_ball_self (half_pos hr)⟩, ?_⟩
  · intro z hz
    obtain ⟨v, _, hv⟩ := (hh hz).2
    rw [← hv]
    exact v.property
  · intro v hv
    have hv' : v.val ∈ W := by
      have hm := (hh (Metric.ball_subset_closedBall hv.2)).2
      rwa [mem_preimage, c.left_inv hv.1] at hm
    obtain ⟨v', hv', he⟩ := hv'
    exact (Subtype.ext he : v' = v) ▸ hv'

private theorem all_disks_basis {U : Set Sphere} (hU : IsOpen U) :
    IsTopologicalBasis (range (CoordinateDisk.carrier (U := U))) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨D, rfl⟩
    exact disk_open D
  · intro y V hy hV
    obtain ⟨D, hyD, hDV⟩ := disk_small hU hV hy
    exact ⟨D.carrier, mem_range_self D, hyD, hDV⟩

theorem disk_basis : Specs.YeChenExp.PathSurface.disk_basis_type := by
  intro U hU
  obtain ⟨e, _⟩ := D12Complex.Chordal.stereographic_homeomorph
  let : SecondCountableTopology Sphere := e.isEmbedding.secondCountableTopology
  exact (all_disks_basis hU).exists_countable

private theorem semilocal {U : Set Sphere} (hU : IsOpen U) :
    SemilocallySimplyConnected U := by
  intro y
  obtain ⟨D, hy, _⟩ := disk_small hU isOpen_univ (mem_univ y)
  have h := disk_coverNeighborhood D
  exact ⟨D.carrier, h.1, hy, h.2.2 y hy⟩

private theorem locally_path_connected {U : Set Sphere} (hU : IsOpen U) :
    LocallyPathConnectedSpace U := by
  apply LocallyPathConnectedSpace.of_bases (ι := CoordinateDisk U)
    (p := fun y D => y ∈ D.carrier) (s := fun _ D => D.carrier)
  · intro y
    refine ⟨fun W => ⟨?_, ?_⟩⟩
    · intro hW
      obtain ⟨V, hVW, hV, hy⟩ := mem_nhds_iff.mp hW
      obtain ⟨D, hyD, hDV⟩ := disk_small hU hV hy
      exact ⟨D, hyD, hDV.trans hVW⟩
    · rintro ⟨D, hyD, hDW⟩
      exact mem_of_superset ((disk_open D).mem_nhds hyD) hDW
  · intro y D _
    exact (disk_coverNeighborhood D).2.1

theorem sheet_chart : Specs.YeChenExp.PathSurface.sheet_chart_type := by
  intro U hU u y D a hy
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  have hD := disk_coverNeighborhood D
  obtain ⟨h, hp⟩ := sheetHomeomorph U (semilocal hU) u y ⊥ a D.carrier hD hy
  refine ⟨sheet_isOpen ⊥ a hD hy, ⟨h.trans (diskHomeomorph D), ?_⟩⟩
  intro x
  change D.coord (h x).val.val = _
  exact congrArg (fun y : U => D.coord y.val) (hp x)

private theorem chart_over_sheet {U : Set Sphere} (hU : IsOpen U) {u y : U}
    (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y) (hy : y ∈ D.carrier) :
    ∃ c ∈ charts u, c.source = sheet a D.carrier := by
  obtain ⟨_, e, he⟩ := sheet_chart hU D a hy
  let f : Surface u → ℂ := D.coord ∘ Subtype.val ∘ projection
  have hf : BijOn f (sheet a D.carrier) (Metric.ball D.center D.radius) := by
    refine ⟨fun x hx => ?_, fun x hx x' hx' h => ?_, fun z hz => ?_⟩
    · have h := (e ⟨x, hx⟩).property
      rwa [he] at h
    · have h' : e ⟨x, hx⟩ = e ⟨x', hx'⟩ :=
        Subtype.ext ((he ⟨x, hx⟩).trans (h.trans (he ⟨x', hx'⟩).symm))
      exact congrArg Subtype.val (e.injective h')
    · let w := e.symm ⟨z, hz⟩
      exact ⟨w.val, w.property, (he w).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩))⟩
  let : Nonempty (Surface u) := ⟨basepoint u⟩
  let c := hf.toPartialEquiv f (sheet a D.carrier) (Metric.ball D.center D.radius)
  exact ⟨c, ⟨D, y, a, hy, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

private theorem chart_continuity {U : Set Sphere} (hU : IsOpen U) {u : U}
    {c : PartialEquiv (Surface u) ℂ} (hc : c ∈ charts u) :
    IsOpen c.source ∧ IsOpen c.target ∧ ContinuousOn c c.source ∧
      ContinuousOn c.symm c.target := by
  obtain ⟨D, y, a, hy, hs, ht, hf⟩ := hc
  obtain ⟨ho, e, he⟩ := sheet_chart hU D a hy
  refine ⟨hs.symm ▸ ho, ht.symm ▸ Metric.isOpen_ball, ?_, ?_⟩
  · rw [hs, continuousOn_iff_continuous_domRestrict]
    apply (continuous_subtype_val.comp e.continuous).congr
    intro x
    exact (he x).trans (hf (hs.symm ▸ x.property)).symm
  · rw [ht, continuousOn_iff_continuous_domRestrict]
    apply (continuous_subtype_val.comp e.symm.continuous).congr
    intro z
    let x := e.symm z
    have hx : x.val ∈ c.source := hs.symm ▸ x.property
    have hcx : c x.val = z.val :=
      (hf hx).trans ((he x).symm.trans (congrArg Subtype.val (e.apply_symm_apply z)))
    change x.val = c.symm z.val
    rw [← hcx, c.left_inv hx]

private theorem chart_endpoint {U : Set Sphere} {u y : U}
    {c : PartialEquiv (Surface u) ℂ} {D : CoordinateDisk U}
    {a : Path.Homotopic.Quotient u y} (hs : c.source = sheet a D.carrier)
    {x : Surface u} (hx : x ∈ c.source) :
    projection x ∈ D.carrier :=
  sheet_endpoint_mem ⊥ a (show x ∈ sheet a D.carrier from hs ▸ hx)

private theorem chart_at {U : Set Sphere} (hU : IsOpen U) {u : U} (x : Surface u) :
    ∃ c ∈ charts u, x ∈ c.source := by
  obtain ⟨D, hx, _⟩ := disk_small hU isOpen_univ (mem_univ (projection x))
  obtain ⟨p, hp⟩ := representatives U u ⊥ x
  obtain ⟨c, hc, hs⟩ := chart_over_sheet hU D (.mk p) hx
  refine ⟨c, hc, ?_⟩
  rw [hs]
  exact Eq.mp (congrArg (fun q => q ∈ sheet (.mk p) D.carrier) hp)
    (center_mem_sheet ⊥ (.mk p) hx)

private theorem chart_inverse_endpoint {U : Set Sphere} {u y : U}
    {c : PartialEquiv (Surface u) ℂ} {D : CoordinateDisk U}
    {a : Path.Homotopic.Quotient u y} (hs : c.source = sheet a D.carrier)
    (hf : EqOn c (D.coord ∘ Subtype.val ∘ projection) c.source)
    {v : ℂ} (hv : v ∈ c.target) :
    (projection (c.symm v)).val = D.coord.symm v := by
  have hsrc := c.map_target hv
  have hh := hf hsrc
  rw [c.right_inv hv] at hh
  exact (D.coord.left_inv (chart_endpoint hs hsrc).1).symm.trans
    (congrArg D.coord.symm hh.symm)

private theorem holomorphicOn_of_identity {V : Set ℂ} (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : EqOn f id V) : D12Complex.HolomorphicOn V f :=
  ⟨hV, fun _ hz => differentiableAt_id.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hz, hf⟩)⟩

theorem holomorphic_projection : holomorphic_projection_type := by
  intro U hU hC u
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  have hcover := covering U (semilocal hU) u ⊥
  have htop := covering_to_library hcover
  let p : Surface u → Sphere := Subtype.val ∘ projection
  have hp : MapsTo p univ U := fun x _ => (projection x).property
  refine ⟨hU, ⟨isOpen_univ, (continuous_subtype_val.comp htop.continuous).continuousOn, ?_⟩,
    ⟨hp, hcover.1.comp (Homeomorph.Set.univ (Surface u)).surjective,
      htop.comp_homeomorph (Homeomorph.Set.univ (Surface u))⟩, ?_⟩
  · intro x _
    obtain ⟨c, hc, hx⟩ := chart_at hU x
    have hmem := hc
    obtain ⟨D, y, a, hy, hs, ht, hf⟩ := hmem
    have hxD := chart_endpoint hs hx
    have hcoord (z) (hz : z ∈ c.target) : D.coord (p (c.symm z)) = z :=
      (hf (c.map_target hz)).symm.trans (c.right_inv hz)
    refine ⟨c, hc, D.coord, D.mem_atlas, hx, hxD.1, c.target, c.map_source hx,
      fun z hz => ⟨mem_univ _, c.map_target hz⟩, Subset.rfl,
      fun z hz => (chart_endpoint hs (c.map_target hz)).1, ?_⟩
    exact holomorphicOn_of_identity (chart_continuity hU hc).2.1 hcoord
  · intro x _
    obtain ⟨c, hc, hx⟩ := chart_at hU x
    have hmem := hc
    obtain ⟨D, y, a, hy, hs, ht, hf⟩ := hmem
    let Z : Set Sphere := D.coord.source ∩ D.coord ⁻¹' c.target
    let g : Sphere → Surface u := c.symm ∘ D.coord
    have hZ : IsOpen Z := (Cover.sphere_atlas.2.1 D.coord D.mem_atlas).2.2.1.isOpen_inter_preimage
      (Cover.sphere_atlas.2.1 D.coord D.mem_atlas).1 (chart_continuity hU hc).2.1
    have hg : MapsTo g Z c.source := fun z hz => c.map_target hz.2
    have hpg : RightInvOn g p Z := by
      intro z hz
      change p (c.symm (D.coord z)) = z
      exact (chart_inverse_endpoint hs hf hz.2).trans (D.coord.left_inv hz.1)
    have hpZ : MapsTo p c.source Z := by
      intro v hv
      refine ⟨(chart_endpoint hs hv).1, ?_⟩
      change D.coord (p v) ∈ c.target
      exact (show c v = D.coord (p v) from hf hv) ▸ c.map_source hv
    have hleft : LeftInvOn g p c.source := by
      intro v hv
      change c.symm (D.coord (p v)) = v
      rw [← (show c v = D.coord (p v) from hf hv), c.left_inv hv]
    refine ⟨c.source, Z, g, hx, (chart_continuity hU hc).1, subset_univ _,
      fun z hz => (hpg hz) ▸ hp (mem_univ (g z)), hpZ, hg, hleft, hpg, ?_⟩
    refine ⟨hZ, (chart_continuity hU hc).2.2.2.comp
      ((Cover.sphere_atlas.2.1 D.coord D.mem_atlas).2.2.1.mono inter_subset_left)
      inter_subset_right, ?_⟩
    intro z hz
    have htarget : c.target ⊆ D.coord.target := fun v hv => ball_in_target D (ht ▸ hv)
    have hmaps : MapsTo D.coord.symm c.target (Z ∩ D.coord.source) := by
      intro v hv
      have hsrc := D.coord.map_target (htarget hv)
      refine ⟨⟨hsrc, ?_⟩, hsrc⟩
      change D.coord (D.coord.symm v) ∈ c.target
      rwa [D.coord.right_inv (htarget hv)]
    refine ⟨D.coord, D.mem_atlas, c, hc, hz.1, hg hz, c.target, hz.2, hmaps, htarget,
      fun v hv => hg (hmaps hv).1, ?_⟩
    apply holomorphicOn_of_identity (chart_continuity hU hc).2.1
    intro v hv
    change c (c.symm (D.coord (D.coord.symm v))) = v
    rw [D.coord.right_inv (htarget hv), c.right_inv hv]

theorem surface_atlas : surface_atlas_type := by
  intro U hU u
  refine ⟨chart_at hU, fun c hc => chart_continuity hU hc, ?_⟩
  intro c hc d hd z hz
  have hopen := (chart_continuity hU hc).2.2.2.isOpen_inter_preimage
    (chart_continuity hU hc).2.1 (chart_continuity hU hd).1
  obtain ⟨D, y, a, _, hs, ht, hf⟩ := hc
  obtain ⟨E, w, b, _, ks, _, kf⟩ := hd
  have hcoord {v : ℂ} (hv : v ∈ c.target) := chart_inverse_endpoint hs hf hv
  have hzD : z ∈ D.coord.target := ball_in_target D (ht ▸ hz.1)
  have hzE : D.coord.symm z ∈ E.coord.source := by
    rw [← hcoord hz.1]
    exact (chart_endpoint ks hz.2).1
  apply (Cover.sphere_atlas.2.2 D.coord D.mem_atlas E.coord E.mem_atlas z
    ⟨hzD, hzE⟩).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hz] with v hv
  change d (c.symm v) = E.coord (D.coord.symm v)
  exact (kf hv.2).trans (congrArg E.coord (hcoord hv.1))

theorem disk_sheets : Specs.YeChenExp.PathSurface.disk_sheets_type := by
  intro U hU u D
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  exact evenlyCovered ⊥ (semilocal hU) (disk_coverNeighborhood D)

private theorem fiber_countable {U : Set Sphere} (u y : U)
    (hc : Countable (Path.Homotopic.Quotient u u)) (p : Path u y) :
    Countable (Specs.YeChenExp.PathSurface.projection (u := u) ⁻¹' {y} : Set (Surface u)) := by
  let a := Path.Homotopic.Quotient.mk p
  let f : Path.Homotopic.Quotient u u →
      (Specs.YeChenExp.PathSurface.projection (u := u) ⁻¹' {y} : Set (Surface u)) :=
    fun b => ⟨SubgroupCover.mkClass ⊥ (b.trans a), rfl⟩
  apply Function.Surjective.countable (f := f)
  intro q
  obtain ⟨v, hv⟩ := SubgroupCoverConstruction.representatives U u ⊥ q.val
  have hy : q.val.1 = y := q.property
  let v' : Path u y := v.cast rfl hy.symm
  have hv' : SubgroupCover.mk ⊥ v' = q.val := by
    exact (mk_eq_of_pointwise ⊥ v' v (fun _ => rfl)).trans hv
  let b := Path.Homotopic.Quotient.mk v'
  refine ⟨b.trans a.symm, Subtype.ext ?_⟩
  change SubgroupCover.mkClass ⊥ ((b.trans a.symm).trans a) = q.val
  rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private theorem surface_hausdorff {U : Set Sphere} (hU : IsOpen U) (u : U)
    (hp : Continuous (Specs.YeChenExp.PathSurface.projection (u := u))) : T2Space (Surface u) := by
  constructor
  intro x y hxy
  by_cases he : x.1 = y.1
  · obtain ⟨D, hxD, _⟩ := disk_small hU isOpen_univ (mem_univ x.1)
    have hyD : y.1 ∈ D.carrier := he ▸ hxD
    obtain ⟨p, hp⟩ := representatives U u ⊥ x
    obtain ⟨q, hq⟩ := representatives U u ⊥ y
    let a := Path.Homotopic.Quotient.mk p
    let b := Path.Homotopic.Quotient.mk q
    have hD := disk_coverNeighborhood D
    have hx : x ∈ SubgroupCover.sheet ⊥ a D.carrier :=
      Eq.mp (congrArg (fun w => w ∈ SubgroupCover.sheet ⊥ a D.carrier) hp)
        (center_mem_sheet ⊥ a hxD)
    have hy : y ∈ SubgroupCover.sheet ⊥ b D.carrier :=
      Eq.mp (congrArg (fun w => w ∈ SubgroupCover.sheet ⊥ b D.carrier) hq)
        (center_mem_sheet ⊥ b hyD)
    refine ⟨_, _, sheet_isOpen ⊥ a hD hxD, sheet_isOpen ⊥ b hD hyD, hx, hy, ?_⟩
    rcases sheets_disjoint_or_eq ⊥ a b D.carrier with hd | h
    · exact hd
    · exact (hxy ((sheet_bijOn ⊥ a hD hxD).injOn hx (h ▸ hy) he)).elim
  · obtain ⟨V, W, hV, hW, hxV, hyW, hd⟩ := t2_separation he
    exact ⟨_, _, hV.preimage hp, hW.preimage hp, hxV, hyW, hd.preimage _⟩

/-- Each sheet over a disk is determined by its point over a fixed center. -/
private theorem countable_sheetsOver {U : Set Sphere} (u : U) {V : Set U}
    (hV : CoverNeighborhood V)
    (hf : ∀ y : U, Countable (Specs.YeChenExp.PathSurface.projection (u := u) ⁻¹' {y} : Set (Surface u))) :
    (sheetsOver u V).Countable := by
  obtain ⟨y, hy⟩ := hV.2.1.nonempty
  let F := (Specs.YeChenExp.PathSurface.projection (u := u) ⁻¹' {y} : Set (Surface u))
  let : Countable F := hf y
  have rep (x : F) : ∃ p : Path u y, SubgroupCover.mk ⊥ p = x.val := by
    obtain ⟨p, hp⟩ := representatives U u ⊥ x.val
    let p' := p.cast rfl (show y = x.val.1 from x.property.symm)
    exact ⟨p', (mk_eq_of_pointwise ⊥ p' p (fun _ => rfl)).trans hp⟩
  choose p hp using rep
  apply (countable_range (fun x : F => Specs.YeChenExp.PathSurface.sheet (.mk (p x)) V)).mono
  rintro W ⟨z, a, hz, rfl⟩
  obtain ⟨x, hx, hxy⟩ := (sheet_bijOn ⊥ a hV hz).surjOn hy
  let q : F := ⟨x, hxy⟩
  refine ⟨q, sheet_recenter ⊥ a (.mk (p q)) ?_⟩
  change SubgroupCover.mk ⊥ (p q) ∈ SubgroupCover.sheet ⊥ a V
  rw [hp q]
  exact hx

private theorem restricted_sheet_basis {U : Set Sphere} (hU : IsOpen U) (u : U)
    {B : Set (Set U)} (hB : IsTopologicalBasis B)
    (hDisk : B ⊆ range (CoordinateDisk.carrier (U := U))) :
    IsTopologicalBasis (⋃ V ∈ B, sheetsOver u V) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  have hCover (V : Set U) (hV : V ∈ B) : CoverNeighborhood V := by
    obtain ⟨D, rfl⟩ := hDisk hV
    exact disk_coverNeighborhood D
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro W hW
    simp only [mem_iUnion] at hW
    obtain ⟨V, hV, y, a, hy, rfl⟩ := hW
    exact sheet_isOpen ⊥ a (hCover V hV) hy
  · intro x W hx hW
    have hAll := sheetBasis U (semilocal hU) u ⊥
    obtain ⟨Z, ⟨y, a, V, hV, hy, rfl⟩, hxZ, hZW⟩ := hAll.isOpen_iff.mp hW x hx
    have hxV := sheet_endpoint_mem ⊥ a hxZ
    obtain ⟨T, hT, hxT, hTV⟩ := hB.isOpen_iff.mp hV.1 x.1 hxV
    obtain ⟨p, hp⟩ := representatives U u ⊥ x
    let b := Path.Homotopic.Quotient.mk p
    have hrec : SubgroupCover.sheet ⊥ b V = SubgroupCover.sheet ⊥ a V :=
      sheet_recenter ⊥ a b (Eq.mpr
        (congrArg (fun w => w ∈ SubgroupCover.sheet ⊥ a V) hp) hxZ)
    refine ⟨Specs.YeChenExp.PathSurface.sheet b T, ?_, ?_, ?_⟩
    · exact mem_iUnion₂.mpr ⟨T, hT, x.1, b, hxT, rfl⟩
    · exact Eq.mp (congrArg (fun w => w ∈ SubgroupCover.sheet ⊥ b T) hp)
        (center_mem_sheet ⊥ b hxT)
    · exact (sheet_mono ⊥ b hTV).trans (hrec.symm ▸ hZW)

theorem surface : Specs.YeChenExp.PathSurface.surface_type := by
  intro U hU hC hO u
  obtain ⟨a, _, _, ha, _, _, _, _, _⟩ := hO
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsemi := semilocal hU
  have hp := covering U hsemi u ⊥
  have htop := covering_to_library hp
  have hsc := simplyConnected U hsemi u
  have hLoops := YeChenExp.countableBasedLoops U hU hC.2 a ha u
  have hFib y := fiber_countable u y hLoops (PathConnectedSpace.somePath u y)
  refine ⟨hp.1, htop, surface_hausdorff hU u htop.continuous, ?_, hsc, hFib, ?_⟩
  · let : SimplyConnectedSpace (Surface u) := hsc
    infer_instance
  · obtain ⟨B, hDisk, hcB, hB⟩ := disk_basis hU
    let A := ⋃ V ∈ B, sheetsOver u V
    refine ⟨B, A, hDisk, hcB, hB, rfl, ?_, restricted_sheet_basis hU u hB hDisk⟩
    · apply hcB.biUnion
      intro V hVB
      obtain ⟨D, rfl⟩ := hDisk hVB
      exact countable_sheetsOver u (disk_coverNeighborhood D) hFib

end YeChenExp.PathSurface

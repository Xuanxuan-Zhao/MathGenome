import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.PathSpace
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubgroupCoverConstruction
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.TriplesCrossRatio
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII.PathSpace

open Set Function Filter Topology TopologicalSpace D12Complex
open P202Specs.Topology P202.Topology P202.Topology.SubgroupCoverConstruction
open PathSpaceSpec (CoordinateDisk EndpointChart)
open scoped unitInterval

open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

abbrev Surface : PathSpaceSpec.Surface_type := PathSpaceSpec.Surface
def projection : PathSpaceSpec.projection_type := @PathSpaceSpec.projection
def basepoint : PathSpaceSpec.basepoint_type := @PathSpaceSpec.basepoint
def classOf : PathSpaceSpec.classOf_type := @PathSpaceSpec.classOf
def sheet : PathSpaceSpec.sheet_type := @PathSpaceSpec.sheet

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

theorem quotient_eq : PathSpaceSpec.quotient_eq_type := by
  intro U u y a b
  exact (trivial_subgroup (.mk a) (.mk b)).trans Path.Homotopic.Quotient.eq

private abbrev sphereChart (c : SphereCoordinate) :=
  homeChart (M := GermSpec.Model.sphere) c

private theorem disk_open {U : Set DiskSpec.S} (D : CoordinateDisk U) :
    IsOpen D.carrier := by
  let f := sphereChart D.coord
  have hf := homeChart_equiv (M := .sphere) D.coord
  change f.toPartialEquiv = sphereCoordinate D.coord at hf
  have hopen := (f.isOpen_inter_preimage
    (Metric.isOpen_ball (x := D.center) (ε := D.radius))).preimage
      (continuous_subtype_val (p := (· ∈ U)))
  change IsOpen (Subtype.val ⁻¹' (f.toPartialEquiv.source ∩
    f.toPartialEquiv ⁻¹' Metric.ball D.center D.radius)) at hopen
  rw [hf] at hopen
  exact hopen

private theorem mem_chart_target (c : SphereCoordinate) (z : ℂ) :
    z ∈ (sphereCoordinate c).target := by cases c <;> trivial

private def diskHomeomorph {U : Set DiskSpec.S} (D : CoordinateDisk U) :
    D.carrier ≃ₜ Metric.ball D.center D.radius where
  toFun x := ⟨sphereCoordinate D.coord x.val.val, x.property.2⟩
  invFun z := ⟨⟨(sphereCoordinate D.coord).symm z.val,
      D.closed_inside (Metric.ball_subset_closedBall z.property)⟩,
    (sphereCoordinate D.coord).map_target (mem_chart_target D.coord z.val),
    by
      change sphereCoordinate D.coord ((sphereCoordinate D.coord).symm z.val) ∈ _
      rw [(sphereCoordinate D.coord).right_inv (mem_chart_target D.coord z.val)]
      exact z.property⟩
  left_inv x := Subtype.ext (Subtype.ext ((sphereCoordinate D.coord).left_inv x.property.1))
  right_inv z := Subtype.ext ((sphereCoordinate D.coord).right_inv (mem_chart_target D.coord z.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : ContinuousOn (sphereCoordinate D.coord) (sphereCoordinate D.coord).source := by
      cases D.coord
      · exact continuousOn_finiteCoordinate
      · exact continuousOn_infinityCoordinate
    exact h.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun x => x.property.1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (sphereCoordinate D.coord).symm := by
      cases D.coord
      · exact continuous_sphereFinite
      · exact continuous_infinityParametrization
    exact h.comp continuous_subtype_val

private theorem disk_coverNeighborhood {U : Set DiskSpec.S} (D : CoordinateDisk U) :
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

private theorem disk_small {U : Set DiskSpec.S} (hU : IsOpen U)
    {V : Set U} (hV : IsOpen V) {y : U} (hy : y ∈ V) :
    ∃ D : CoordinateDisk U, y ∈ D.carrier ∧ D.carrier ⊆ V := by
  let c := GermSpec.chosenChart .sphere y.val
  let f := sphereChart c
  have hc' : y.val ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere y.val
  have hf : f.toPartialEquiv = sphereCoordinate c := homeChart_equiv c
  have hc : y.val ∈ f.source := by rwa [hf]
  let W : Set DiskSpec.S := Subtype.val '' V
  have hW : IsOpen W := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  have hfW : IsOpen (f.target ∩ f.symm ⁻¹' W) := f.isOpen_inter_preimage_symm hW
  have hfy : f y.val ∈ f.target ∩ f.symm ⁻¹' W :=
    ⟨f.map_source hc, by
      change f.symm (f y.val) ∈ W
      rw [f.left_inv hc]
      exact ⟨y, hy, rfl⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hfW _ hfy
  have hhalf : Metric.closedBall (f y.val) (r / 2) ⊆ f.target ∩ f.symm ⁻¹' W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hf_apply (v : DiskSpec.S) : f v = sphereCoordinate c v :=
    congrArg (fun e : PartialEquiv DiskSpec.S ℂ => e v) hf
  refine ⟨⟨c, f y.val, r / 2, by positivity, fun z hz => ?_⟩, ⟨hc', ?_⟩, ?_⟩
  · obtain ⟨v, _, hv⟩ := (hhalf hz).2
    change v.val = f.toPartialEquiv.symm z at hv
    rw [hf] at hv
    rw [← hv]
    exact v.property
  · change sphereCoordinate c y.val ∈ Metric.ball (f y.val) (r / 2)
    rw [← hf_apply]
    exact Metric.mem_ball_self (by positivity)
  · intro v hv
    have hvb : f v.val ∈ Metric.ball (f y.val) (r / 2) := (hf_apply v.val).symm ▸ hv.2
    have hvs : v.val ∈ f.source := by
      rw [hf]
      exact hv.1
    have hh := (hhalf (Metric.ball_subset_closedBall hvb)).2
    change f.symm (f v.val) ∈ W at hh
    rw [f.left_inv hvs] at hh
    obtain ⟨v', hv', he⟩ := hh
    exact (Subtype.ext he : v' = v) ▸ hv'

private theorem all_disks_basis {U : Set DiskSpec.S} (hU : IsOpen U) :
    IsTopologicalBasis (range (CoordinateDisk.carrier (U := U))) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨D, rfl⟩
    exact disk_open D
  · intro y V hy hV
    obtain ⟨D, hyD, hDV⟩ := disk_small hU hV hy
    exact ⟨D.carrier, mem_range_self D, hyD, hDV⟩

theorem disk_basis : PathSpaceSpec.disk_basis_type := by
  intro U hU
  obtain ⟨e, _⟩ := Chordal.stereographic_homeomorph
  let : SecondCountableTopology DiskSpec.S := e.isEmbedding.secondCountableTopology
  exact (all_disks_basis hU).exists_countable

private theorem semilocal {U : Set DiskSpec.S} (hU : IsOpen U) :
    SemilocallySimplyConnected U := by
  intro y
  obtain ⟨D, hy, _⟩ := disk_small hU isOpen_univ (mem_univ y)
  have h := disk_coverNeighborhood D
  exact ⟨D.carrier, h.1, hy, h.2.2 y hy⟩

private theorem locally_path_connected {U : Set DiskSpec.S} (hU : IsOpen U) :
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

theorem sheet_chart : PathSpaceSpec.sheet_chart_type := by
  intro U hU u y D a hy
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  have hD := disk_coverNeighborhood D
  obtain ⟨h, hp⟩ := sheetHomeomorph U (semilocal hU) u y ⊥ a D.carrier hD hy
  refine ⟨sheet_isOpen ⊥ a hD hy, ⟨h.trans (diskHomeomorph D), ?_⟩⟩
  intro x
  change sphereCoordinate D.coord (h x).val.val = _
  exact congrArg (fun y : U => sphereCoordinate D.coord y.val) (hp x)

theorem sheet_transition : PathSpaceSpec.sheet_transition_type := by
  intro U u D E W e he x hxD hxE
  let F := fun z : ℂ => sphereCoordinate E.coord ((sphereCoordinate D.coord).symm z)
  refine ⟨F, ?_, ?_⟩
  · rw [he x]
    exact sphereCoordinate_transition D.coord E.coord _ hxD hxE
  · intro z hz
    have h := he (e.symm z)
    rw [e.apply_symm_apply] at h
    dsimp [F]
    rw [h, (sphereCoordinate D.coord).left_inv hz]

theorem disk_sheets : PathSpaceSpec.disk_sheets_type := by
  intro U hU u D
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  exact evenlyCovered ⊥ (semilocal hU) (disk_coverNeighborhood D)

/-- Moving one omitted point to infinity identifies the base with an open plane domain. -/
private theorem plane_domain {U : Set DiskSpec.S} (hU : IsOpen U) (hC : IsConnected U)
    {a b c : DiskSpec.S} (hc : c ∉ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ V : Set ℂ, DiskSpec.IsDomain V ∧ Nonempty (V ≃ₜ U) := by
  let M := Mobius.normalizedCoefficients a b c
  have hM := Mobius.normalizedCoefficients_regular a b c hab hac hbc
  let e : DiskSpec.S ≃ₜ DiskSpec.S :=
    { toFun := Mobius.mobiusMap M
      invFun := Mobius.mobiusMap (Mobius.inverseCoefficients M)
      left_inv := (Mobius.mobiusMap_inverse M hM).1
      right_inv := (Mobius.mobiusMap_inverse M hM).2
      continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
        (Mobius.mobiusMap_holomorphic M hM).2 x trivial |>.1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
        (Mobius.mobiusMap_holomorphic _ (Mobius.regular_inverseCoefficients M hM)).2 x trivial |>.1 }
  have hec : e c = D12Complex.sphereInfty :=
    (Mobius.crossRatio_normalizes a b c hab hac hbc).2.2
  let f : ℂ → DiskSpec.S := e.symm ∘ D12Complex.sphereFinite
  have hf : IsOpenEmbedding f := e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hr : U ⊆ range f := by
    intro x hx
    have hfin : e x ≠ D12Complex.sphereInfty :=
      fun he => hc (e.injective (hec.trans he.symm) ▸ hx)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
    exact ⟨z, (congrArg e.symm hz).trans (e.symm_apply_apply x)⟩
  let H := hf.isEmbedding.homeomorphOfSubsetRange hr
  have hV : IsConnected (f ⁻¹' U) := by
    have : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
    have : ConnectedSpace (f ⁻¹' U) := H.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  exact ⟨f ⁻¹' U, ⟨hV.1, hU.preimage hf.continuous, hV.2⟩, ⟨H⟩⟩

private theorem countable_loop_classes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (h : Countable (Path.Homotopic.Quotient (e x) (e x))) :
    Countable (Path.Homotopic.Quotient x x) := by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  let L := fun p : Path.Homotopic.Quotient x x => p.map f
  have hx : x = g (f x) := (e.symm_apply_apply x).symm
  let R := fun q : Path.Homotopic.Quotient (e x) (e x) => (q.map g).cast hx hx
  have hRL : LeftInverse R L := by
    intro p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change Path.Homotopic.Quotient.mk (((p.map f.continuous).map g.continuous).cast hx hx) = _
      congr 1
      ext t
      exact e.symm_apply_apply (p t)
  exact hRL.injective.countable

private theorem fiber_countable {U : Set DiskSpec.S} (u y : U)
    (hc : Countable (Path.Homotopic.Quotient u u)) (p : Path u y) :
    Countable (PathSpaceSpec.projection (u := u) ⁻¹' {y} : Set (Surface u)) := by
  let a := Path.Homotopic.Quotient.mk p
  let f : Path.Homotopic.Quotient u u →
      (PathSpaceSpec.projection (u := u) ⁻¹' {y} : Set (Surface u)) :=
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

private theorem surface_hausdorff {U : Set DiskSpec.S} (hU : IsOpen U) (u : U)
    (hp : Continuous (PathSpaceSpec.projection (u := u))) : T2Space (Surface u) := by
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

private def sheetsOver {U : Set DiskSpec.S} (u : U) (V : Set U) : Set (Set (Surface u)) :=
  {W | ∃ (y : U) (a : Path.Homotopic.Quotient u y), y ∈ V ∧ W = PathSpaceSpec.sheet a V}

/-- Each sheet over a disk is determined by its point over a fixed center. -/
private theorem countable_sheetsOver {U : Set DiskSpec.S} (u : U) {V : Set U}
    (hV : CoverNeighborhood V)
    (hf : ∀ y : U, Countable (PathSpaceSpec.projection (u := u) ⁻¹' {y} : Set (Surface u))) :
    (sheetsOver u V).Countable := by
  obtain ⟨y, hy⟩ := hV.2.1.nonempty
  let F := (PathSpaceSpec.projection (u := u) ⁻¹' {y} : Set (Surface u))
  let : Countable F := hf y
  have rep (x : F) : ∃ p : Path u y, SubgroupCover.mk ⊥ p = x.val := by
    obtain ⟨p, hp⟩ := representatives U u ⊥ x.val
    let p' := p.cast rfl (show y = x.val.1 from x.property.symm)
    exact ⟨p', (mk_eq_of_pointwise ⊥ p' p (fun _ => rfl)).trans hp⟩
  choose p hp using rep
  apply (countable_range (fun x : F => PathSpaceSpec.sheet (.mk (p x)) V)).mono
  rintro W ⟨z, a, hz, rfl⟩
  obtain ⟨x, hx, hxy⟩ := (sheet_bijOn ⊥ a hV hz).surjOn hy
  let q : F := ⟨x, hxy⟩
  refine ⟨q, sheet_recenter ⊥ a (.mk (p q)) ?_⟩
  change SubgroupCover.mk ⊥ (p q) ∈ SubgroupCover.sheet ⊥ a V
  rw [hp q]
  exact hx

private theorem restricted_sheet_basis {U : Set DiskSpec.S} (hU : IsOpen U) (u : U)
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
    refine ⟨PathSpaceSpec.sheet b T, ?_, ?_, ?_⟩
    · exact mem_iUnion₂.mpr ⟨T, hT, x.1, b, hxT, rfl⟩
    · exact Eq.mp (congrArg (fun w => w ∈ SubgroupCover.sheet ⊥ b T) hp)
        (center_mem_sheet ⊥ b hxT)
    · exact (sheet_mono ⊥ b hTV).trans (hrec.symm ▸ hZW)

theorem surface : PathSpaceSpec.surface_type := by
  intro U hU hC hO u
  obtain ⟨a, b, c, _, _, hc, hab, hac, hbc⟩ := hO
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsemi := semilocal hU
  have hp := covering U hsemi u ⊥
  have htop := covering_to_library hp
  have hsc := simplyConnected U hsemi u
  obtain ⟨V, hV, ⟨e⟩⟩ := plane_domain hU hC hc hab hac hbc
  have hLoops := countable_loop_classes e.symm u (YeChenII.countableBasedLoops V hV (e.symm u))
  have hFib y := fiber_countable u y hLoops (PathConnectedSpace.somePath u y)
  refine ⟨⟨hp.1, htop⟩, surface_hausdorff hU u htop.continuous, ?_, hsc, hFib, ?_⟩
  · let : SimplyConnectedSpace (Surface u) := hsc
    infer_instance
  · obtain ⟨B, hDisk, hcB, hB⟩ := disk_basis hU
    let A := ⋃ V ∈ B, sheetsOver u V
    refine ⟨B, A, hDisk, hcB, hB, ?_, ?_, restricted_sheet_basis hU u hB hDisk⟩
    · ext W
      simp only [A, mem_iUnion, mem_ofPred_eq, sheetsOver]
      constructor
      · rintro ⟨V, hV, y, a, hy, hW⟩
        exact ⟨V, y, a, hV, hy, hW⟩
      · rintro ⟨V, y, a, hV, hy, hW⟩
        exact ⟨V, hV, y, a, hy, hW⟩
    · apply hcB.biUnion
      intro V hVB
      obtain ⟨D, rfl⟩ := hDisk hVB
      exact countable_sheetsOver u (disk_coverNeighborhood D) hFib

end YeChenII.PathSpace

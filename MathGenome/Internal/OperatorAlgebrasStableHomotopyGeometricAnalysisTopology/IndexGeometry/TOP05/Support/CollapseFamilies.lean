import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Tube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseNormalModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseFamilies
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import Mathlib.Topology.LocalAtTarget
noncomputable section
open Set Topology
open scoped unitInterval QuotientGroup
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapClassData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential P202.MetricData
namespace IndexGeometry.TOP05.Families
set_option backward.isDefEq.respectTransparency false
open FamiliesSpec
set_option maxHeartbeats 1000000

theorem frames : FamiliesSpec.frames := by
  intro L B _ _ P k φ h b hb
  exact hb.comp h.isOpenEmbedding
/-- The chart constraint can include a single bound on any Euclidean
coordinate of the ambient space, uniformly over all parameters. -/
theorem boundedChart {L B V : Type} [TopologicalSpace L] [CompactSpace L]
    [TopologicalSpace B] [NormedAddCommGroup V] (i : I × L → B) (hi : Continuous i)
    (U : Set B) (hU : IsOpen U) (hs : range i ⊆ U) (f : B → V) (hf : Continuous f) :
    ∃ R : ℝ, ∃ W : Set B, IsOpen W ∧ range i ⊆ W ∧ W ⊆ U ∧ ∀ y ∈ W, ‖f y‖ < R := by
  obtain ⟨r,hr⟩ := (isCompact_range (hf.comp hi)).isBounded.exists_norm_le
  refine ⟨r+1,U ∩ {y | ‖f y‖ < r+1},hU.inter (isOpen_lt hf.norm continuous_const),
    ?_,inter_subset_left,fun _ h => h.2⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨hs (mem_range_self z),(hr _ (mem_range_self z)).trans_lt (lt_add_one r)⟩

/-- Transfer the actual normal track to the plane model before applying
a family of frames. -/
theorem framedModel {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    {k : ℕ} {E : L → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)] (M : NormalModel k E)
    (φ : I → ∀ x, Euclidean k ≃ₗ[ℝ] M.plane.Fiber x)
    (hφ : IsHomeomorph (fun z : I × (L × Euclidean k) =>
      (z.1,M.plane.point z.2.1 (φ z.1 z.2.1 z.2.2))))
    (b : I × Bundle.TotalSpace (Euclidean k) E → B)
    (hb : IsOpenEmbedding (fun z => (z.1,b z))) :
    IsOpenEmbedding (fun z : I × (L × Euclidean k) =>
      (z.1,b (z.1,M.total.symm (M.plane.point z.2.1 (φ z.1 z.2.1 z.2.2))))) :=
  frames M.plane φ hφ (fun y => b (y.1,M.total.symm y.2))
    (hb.comp (IsOpenEmbedding.id.prodMap M.total.symm.isOpenEmbedding))


private theorem ambient {m : ℕ} {B : Type} [TopologicalSpace B] [T2Space B]
    {T : SmoothManifold m .euclidean B} {Φ : I × B → B}
    (h : JointTopology.IsAmbientIsotopy T Φ) {K : Set B} (hk : IsCompact K)
    (hs : ∀ t y, y ∉ K → Φ (t,y) = y) :
    IsOpenEmbedding (fun z : I × B => (z.1,Φ z)) := by
  let F := fun z : I × B => (z.1,Φ z)
  have cf : Continuous F := continuous_fst.prodMk h.1.1
  have bij (t : I) : Function.Bijective (fun y => Φ (t,y)) := by
    obtain ⟨g,_,l,r⟩ := (h.2.1 t).2
    exact ⟨l.injective,r.surjective⟩
  suffices IsHomeomorph F from this.isOpenEmbedding
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨cf,?_,?_,?_⟩
  · intro s cs
    have eq : F '' s = F '' ((univ ×ˢ K) ∩ s) ∪ (s ∩ {z | F z = z}) := by
      ext z
      constructor
      · rintro ⟨⟨t,x⟩,hx,rfl⟩
        by_cases hmem : x ∈ K
        · exact Or.inl ⟨_,⟨⟨trivial,hmem⟩,hx⟩,rfl⟩
        have fix : F (t,x) = (t,x) := Prod.ext rfl (hs t x hmem)
        rw [fix]
        exact Or.inr ⟨hx,fix⟩
      · rintro (⟨x,hx,rfl⟩|⟨hx,he⟩)
        · exact ⟨x,hx.2,rfl⟩
        · exact ⟨z,hx,he⟩
    rw [eq]
    exact ((((isCompact_univ.prod hk).inter_right cs).image cf).isClosed).union
      (cs.inter (isClosed_eq cf continuous_id))
  · rintro ⟨s,x⟩ ⟨t,y⟩ e
    have : s = t := congrArg Prod.fst e
    subst t
    exact Prod.ext rfl ((bij s).1 (congrArg Prod.snd e))
  · rintro ⟨t,y⟩
    obtain ⟨x,hx⟩ := (bij t).2 y
    exact ⟨(t,x),Prod.ext rfl hx⟩

private theorem move {V W W' E F : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup F] [Module ℝ F] (J : V →ₗ[ℝ] W) (A : W ≃ₗ[ℝ] W')
    (u : E → W) (g : E → F) (h : Identifies J u g) :
    Identifies (A.toLinearMap.comp J) (fun v => A (u v)) g := by
  obtain ⟨q,hq⟩ := h
  let e := Submodule.Quotient.equiv J.range (A.toLinearMap.comp J).range A
    (LinearMap.range_comp _ _).symm
  refine ⟨e.symm.trans q,fun v => ?_⟩
  change g v = q (e.symm (e (J.range.mkQ (u v))))
  rw [e.symm_apply_apply,hq]

open SmoothManifolds.BundleData
open JointTopology.STubeShrink
theorem continuous_ray {n r : ℕ} {L : Type} [TopologicalSpace L]
    {S : SmoothManifold n .euclidean L} {ι : Type} {E : L → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) :
    Continuous (fun z : Bundle.TotalSpace (Euclidean r) E × I =>
      (⟨z.1.proj,z.2.val • z.1.snd⟩ : Bundle.TotalSpace (Euclidean r) E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := B.covers x.1.proj
  let e := B.trivialization i
  have he : x.1 ∈ e.source := e.mem_source.mpr (by rw [B.trivialization_baseSet]; exact hi)
  let u := fun z : Bundle.TotalSpace (Euclidean r) E × I =>
    (z.1.proj,z.2.val,(e z.1).2)
  have c : ContinuousAt u x := ((projCont B).comp continuous_fst).continuousAt.prodMk
    ((continuous_subtype_val.comp continuous_snd).continuousAt.prodMk
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds he)).comp continuousAt_fst).snd)
  apply ((B.smul_smooth i (u x) hi).1.comp c).congr_of_eventuallyEq
  filter_upwards [((projCont B).comp continuous_fst).continuousAt
    (x := x) |>.preimage_mem_nhds ((baseOpen B i).mem_nhds hi)] with z hz
  exact congrArg (fun v => (⟨z.1.proj,z.2.val • v⟩ : Bundle.TotalSpace (Euclidean r) E))
    ((B.fiberCoordinates i z.1.proj hz).symm_apply_apply z.1.snd).symm


private lemma point_inj {B : Type} [TopologicalSpace B] (P : PlaneBundle ℝ B)
    (x : B) : Function.Injective (P.point x) := by
  intro v w h
  have eq := (Topology.IsEmbedding.sigmaMk («σ» := fun i => (P.part i).Total)
    (i := P.rank x)).injective h
  exact Bundle.TotalSpace.mk_injective (F := (P.part (P.rank x)).F)
    (E := (P.part (P.rank x)).E) (⟨x,rfl⟩ : Level P.rank (P.rank x)) eq

set_option maxHeartbeats 2400000 in
theorem isotopy : FamiliesSpec.isotopy := by
  intro n m L B _ _ _ S T i hi U hU sub
  let := T.topologicalManifold.hausdorff
  obtain ⟨Φ,hΦ,along,K,hK,hKU,supp⟩ :=
    JointTopology.Differential.isotopyExtension S T i
      ⟨inferInstance,SmoothManifolds.intrinsicBoundary_euclidean S⟩
      (SmoothManifolds.intrinsicBoundary_euclidean T) hi U hU sub
  have op := ambient hΦ hK supp
  let j := fun x => i (0,x)
  have cj : Continuous j := hi.1.1.comp (continuous_const.prodMk continuous_id)
  constructor
  · intro hmn
    obtain ⟨ho,e,he,_⟩ := GEO12.Support.Tube.openImage S T j (hi.2 0) hmn
    have oj : IsOpenEmbedding j := by
      rw [show j = Subtype.val ∘ e from funext fun x => (he x).symm]
      exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    refine ⟨cj,hi.1.1,?_,sub,⟨fun p => i (p.2 * p.1.1,p.1.2),
      hi.1.1.comp ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)⟩,?_,?_⟩
    · convert op.comp (IsOpenEmbedding.id.prodMap oj) using 1
      exact funext fun z => Prod.ext rfl (along z.1 z.2).symm
    · intro y
      change i ((0 : I) * y.1,y.2) = _
      rw [zero_mul]
    · intro y
      change i ((1 : I) * y.1,y.2) = _
      rw [one_mul]
  intro hnm
  obtain ⟨h⟩ := P202.Geometry.SmoothMetrics.exists_metric T
  obtain ⟨g,D,hs,hd,tubes⟩ := GEO12.Support.Tube.exponentialTube S T j h (hi.2 0) hnm
  refine ⟨Φ,h,g,D,hΦ,along,hs,hd,?_⟩
  let := (normalBundle D).topology
  obtain ⟨M,model⟩ := NormalModel.exponential D
  have hsub : range j ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact sub ⟨(0,x),rfl⟩
  obtain ⟨r,hr,hp,hc,W,hA,hW,e,_,_,hw,he,_⟩ :=
    GEO12.Support.Tube.diskRestriction (tubes U hU hsub)
  obtain ⟨c,hc,hcr⟩ := hc inferInstance
  let A := {z : NormalVector D | Real.sqrt (squaredLength D z) < r z.proj}
  have eq (z : NormalVector D) : D.geometry.normalMetric.form z.proj z.snd z.snd =
      squaredLength D z := D.geometry.normalForm _ _ _
  have radial := GEO12.Support.Tube.rescale D.geometry.normalMetric r hr hp
  obtain ⟨_,d₀,_,_,ed₀⟩ := radial
  have hset : {z : NormalVector D | Real.sqrt (D.geometry.normalMetric.form z.proj z.snd z.snd) < r z.proj} = A := by
    ext z; exact Iff.of_eq (congrArg (fun t => Real.sqrt t < r z.proj) (eq z))
  let d := d₀.trans (Homeomorph.setCongr hset)
  have ed (z : NormalVector D) : (d z).val = ⟨z.proj,(r z.proj / Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩ := by
    rw [← eq]; exact ed₀ z
  let b : C(NormalVector D,B) :=
    ⟨fun z => (e (d z)).val,continuous_subtype_val.comp (e.continuous.comp d.continuous)⟩
  have eb : IsOpenEmbedding b :=
    hW.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp d.isOpenEmbedding)
  have be (z : NormalVector D) : b z = normalExp D ⟨z.proj,(r z.proj /
      Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩ :=
    (he (d z)).trans (congrArg (normalExp D) (ed z))
  have bz (x : L) : b (zeroNormal D x) = j x := by
    rw [be]
    simp only [zeroNormal,smul_zero]
    exact (hd x).2.choose
  let F := fun p : I × NormalVector D => Φ (p.1,b p.2)
  have cf : Continuous F := hΦ.1.1.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))
  have center (t : I) (x : L) : F (t,zeroNormal D x) = i (t,x) := by
    change Φ (t,b (zeroNormal D x)) = _
    rw [bz]
    exact along t x
  refine ⟨M,r,c,F,⟨hc,hcr⟩,hr,?_,center,?_,?_⟩
  · refine ⟨cj.comp (projCont (normalBundle D).bundle),cf,
      op.comp (IsOpenEmbedding.id.prodMap eb),?_,?_⟩
    · rintro _ ⟨⟨t,z⟩,rfl⟩
      by_contra bad
      have fixed := supp t (F (t,z)) (fun hz => bad (hKU hz))
      have eq : F (t,z) = b z :=
        congrArg Prod.snd (@op.injective (t,F (t,z)) (t,b z) (show (t,Φ (t,F (t,z))) = (t,Φ (t,b z)) from
          Prod.ext rfl fixed))
      exact bad (eq.symm ▸ (show b z ∈ U from hw (e (d z)).property))
    · let H : C((I × NormalVector D) × I,B) :=
        ⟨fun p => F (p.2 * p.1.1,⟨p.1.2.proj,p.2.val • p.1.2.snd⟩),
          cf.comp ((continuous_snd.mul continuous_fst.fst).prodMk
            ((continuous_ray (normalBundle D).bundle).comp
              (continuous_fst.snd.prodMk continuous_snd)))⟩
      refine ⟨H,?_,?_⟩
      · intro y
        change F ((0 : I) * y.1,⟨y.2.proj,(0:ℝ) • y.2.snd⟩) = _
        rw [zero_mul,zero_smul]
        exact center 0 _
      · intro y
        change F ((1 : I) * y.1,⟨y.2.proj,(1:ℝ) • y.2.snd⟩) = _
        rw [one_mul,one_smul]
  · intro t z
    exact congrArg (fun y => Φ (t,y)) (be z)
  intro t x
  obtain ⟨sm,l,sl,li,ri⟩ := hΦ.2.1 t
  let Ψ : Diffeomorph T.smoothStructure.val T.smoothStructure.val :=
    ⟨⟨fun y => Φ (t,y),l,li,ri⟩,sm,sl⟩
  obtain ⟨A',ha⟩ := SmoothManifolds.differential_diffeomorph T T Ψ (j x)
  refine ⟨A',ha,?_⟩
  dsimp only
  refine ⟨SmoothManifolds.differential_comp S T T j (fun y => Φ (t,y))
    D.immersion.smooth sm x _ _ (D.immersion.isDifferential x) ha,?_⟩
  apply @move (TangentSpace S x) (TangentSpace T (j x)) (TangentSpace T (Φ (t,j x)))
    (Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion D.geometry.ambientMetric x)
    (M.plane.Fiber x) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (D.immersion.differential x) A' (fun v => v.val) (M.fiber x)
  obtain ⟨q,hq⟩ := model x
  refine ⟨q,fun v => point_inj M.plane x ?_⟩
  exact (M.formula x v).symm.trans (hq v)

private theorem restrictTube {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace V] (D : Set X) (K : Set Y) (b : X × V → Y)
    (hb : IsOpenEmbedding b) (he : ∀ z, b z ∈ K ↔ z.1 ∈ D) :
    ∃ e : D × V → K, IsOpenEmbedding e ∧ ∀ z, (e z).val = b (z.1.val,z.2) := by
  let j : D × V ≃ₜ (b ⁻¹' K) :=
    { toFun := fun z => ⟨(z.1.val,z.2),(he _).mpr z.1.property⟩
      invFun := fun z => (⟨z.val.1,(he _).mp z.property⟩,z.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
        continuous_subtype_val.snd }
  exact ⟨_,(hb.restrictPreimage K).comp j.isOpenEmbedding,fun _ => rfl⟩

private theorem induced {V W F E R : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup R] [Module ℝ R] (J : V →ₗ[ℝ] W) (φ : E ≃ₗ[ℝ] R)
    (q : (W ⧸ J.range) ≃ₗ[ℝ] R) (u : W → R) (π : F → R)
    (sq : ∀ w, q (J.range.mkQ w) = u w) (vertical : E → F → Prop)
    (hv : ∀ v, ∃ w, vertical v w ∧ π w = φ v) :
    EndFrame J (fun w => φ.symm (u w)) vertical (fun x w => u x = π w) := by
  refine ⟨φ.trans q.symm,fun x => congrArg φ.symm (sq x), fun v => ?_⟩
  obtain ⟨w,hw,eq⟩ := hv v
  refine ⟨w,hw,fun x => ?_⟩
  change J.range.mkQ x = q.symm (φ v) ↔ _
  change _ ↔ u x = π w
  rw [← q.injective.eq_iff,q.apply_symm_apply,sq,eq]

open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations
open Specs.Geo06.NeatNormalBundle

theorem boundary : FamiliesSpec.boundary := by
  intro n m a b Y _ s _ S T C B h hi hc N BS BT
  let := normalTopology N
  let := T.topologicalManifold.hausdorff
  have closed : IsLocallyClosed s :=
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed.isLocallyClosed
  obtain ⟨⟨NB,comp⟩,_⟩ := Geo06.NeatNormalBundle.neat_normal S T BS BT h closed
    ((Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned S T Subtype.val).mpr hi) N
    (GEO12.Support.Tube.Collar.transverse C B N h hc BT)
  refine ⟨NB,comp,?_⟩
  intro φ τ c d op he
  obtain ⟨e,oe,ee⟩ := restrictTube (intrinsicBoundary S) (intrinsicBoundary T)
    _ op (fun z => (he z).trans (by rw [← h]; rfl))
  refine ⟨e,oe,ee,?_,?_⟩
  · intro p
    apply Subtype.ext
    rw [ee]
    simp only [Function.comp_apply,d,smul_zero,map_zero]
    exact τ.tube.zero_eq p.val
  intro p
  let := NB.ambientRealization.space.topology
  let := NB.pullback.space.topology
  let := NB.quotient.topology
  obtain ⟨R,iso,sq⟩ := comp
  let := R.space.topology
  exact @induced (TangentSpace BS.manifold p)
    (TangentSpace BT.manifold (boundaryInclusion h p)) (TangentSpace T p.val.val)
    (Euclidean (m-n)) (NormalFiber N p.val)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (NB.differential p) (φ p.val) (iso.equiv p)
    (fun u => normalProjection N p.val (ambientBoundaryDifferential BT h p u))
    (normalProjection N p.val) (sq p) (fun v w => τ.tube.IsVerticalImage p.val (φ p.val v) w)
    (fun v => τ.normalized p.val (φ p.val v))

end IndexGeometry.TOP05.Families

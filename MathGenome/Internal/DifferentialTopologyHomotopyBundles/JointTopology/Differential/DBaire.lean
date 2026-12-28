import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBaire
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMapComplete
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.WeakWhitney
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

namespace JointTopology.DBaire
open SmoothManifolds Set Filter Topology MapContracts TopologicalSpace
noncomputable section
variable {m n k : ℕ} {a b l : ModelKind} {M N P : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {S : Manifold m a M} {T : Manifold n b N} {R : Manifold k l P}
  {c : ModelChart m a M} {d : ModelChart n b N}

theorem fixedJet (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (f : SmoothMaps S T) {x : M} (hx : x ∈ c.source) (hy : f.val x ∈ d.source) (j : ℕ) :
    ContinuousAt (fun y => chartDerivative c d f.val y j) x := by
  obtain ⟨U,ho,hxU,A,hA,he⟩ := (f.property x).2 c hc d hd hx hy
  have h : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have hj : (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  apply (((ho.contDiffOn_iff.mp hA hxU).continuousAt_iteratedFDeriv hj).comp
    (f := fun y => (c y).val) h).congr
  filter_upwards [c.open_source.eventually_mem hx,
    (f.property x).1.eventually (d.open_source.eventually_mem hy),
    h.eventually (ho.eventually_mem hxU), he.eventuallyEq_nhds] with y h1 h2 h3 h4
  exact ((DMapTopology.chartDerivative_eq S T f c d y hc hd h1 h2).2 A
    ⟨U,ho,h3,hA,h4⟩ j).symm

local instance mapTop : TopologicalSpace (SmoothMaps S T) := smoothTopology S T

theorem control (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (f : SmoothMaps S T) {x : M} (hx : x ∈ c.source) (hy : f.val x ∈ d.source)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : SmoothMaps S T × M in 𝓝 (f,x), z.1.val z.2 ∈ d.source ∧
      ‖chartDerivative c d z.1.val z.2 j - chartDerivative c d f.val z.2 j‖ < ε := by
  have : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  have hf : Continuous f.val := continuous_iff_continuousAt.mpr fun y => (f.property y).1
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset
    (c.open_source.inter (d.open_source.preimage hf)) (show x ∈ _ from ⟨hx,hy⟩)
  have ho : IsOpen (chartBall S T c d K f j ε) := by
    apply isOpen_generateFrom_of_mem
    exact ⟨c,hc,d,hd,K,hK,fun _ h => (hsub h).1,f,fun _ h => (hsub h).2,j,le_top,ε,hε,rfl⟩
  have hm : f ∈ chartBall S T c d K f j ε :=
    ⟨fun _ h => (hsub h).2,fun _ _ _ _ => by simpa using hε⟩
  filter_upwards [continuous_fst.continuousAt.eventually (ho.eventually_mem hm),
    continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hxK : ∀ᶠ y in 𝓝 x, y ∈ K)]
    with z hz h
  exact ⟨hz.1 h,hz.2 _ h j le_rfl⟩

theorem jointJet (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (f : SmoothMaps S T) {x : M} (hx : x ∈ c.source) (hy : f.val x ∈ d.source) (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M => chartDerivative c d z.1.val z.2 j) (f,x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (fixedJet hc hd f hx hy j).tendsto.comp
    (continuous_snd.continuousAt (x := (f,x))).tendsto
  filter_upwards [control hc hd f hx hy j (half_pos hε),
    Metric.tendsto_nhds.mp h _ (half_pos hε)] with z hz h'
  exact lt_of_le_of_lt (dist_triangle _ (chartDerivative c d f.val z.2 j) _)
    (add_halves ε ▸ show _ < ε / 2 + ε / 2 from add_lt_add
      (by rw [dist_eq_norm]; exact hz.2) h')

theorem evaluation (S : Manifold m a M) (T : Manifold n b N) :
    Continuous (fun z : SmoothMaps S T × M => z.1.val z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (f.val x)
  have h0 (g : SmoothMaps S T) (y : M) (h : y ∈ c.source) (h' : g.val y ∈ d.source) :
      chartDerivative c d g.val y 0 =
        (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).symm (d (g.val y)).val := by
    obtain ⟨U,ho,hu,A,ha,he⟩ := (g.property y).2 c hc d hd h h'
    rw [(DMapTopology.chartDerivative_eq S T g c d y hc hd h h').2 A ⟨U,ho,hu,ha,he⟩ 0,
      iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact congrArg _ he.self_of_nhds
  have hm := control hc hd f hx hy 0 zero_lt_one
  have hval : ContinuousAt (fun z : SmoothMaps S T × M => d (z.1.val z.2)) (f,x) := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ((continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).continuous.continuousAt.comp
      (jointJet hc hd f hx hy 0)).congr
    filter_upwards [hm, continuous_snd.continuousAt.eventually (c.open_source.eventually_mem hx)]
      with z hz h
    simp only [Function.comp_apply,h0 z.1 z.2 h hz.1,LinearIsometryEquiv.apply_symm_apply]
  apply ((d.symm.continuousAt (d.map_source hy)).comp (f := fun z : SmoothMaps S T × M => d (z.1.val z.2)) hval).congr
  filter_upwards [hm] with z hz
  exact d.left_inv hz.1

variable {e : ModelChart k l P}

theorem composeJet (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (he : e ∈ R.smoothStructure.val) (f : SmoothMaps S T) (g : SmoothMaps S R)
    {x : M} (hx : x ∈ c.source) (hy : f.val x ∈ d.source) (hz : g.val x ∈ e.source)
    {U : Set (Euclidean n)} (ho : IsOpen U) (hu : (d (f.val x)).val ∈ U)
    {B : Euclidean n → Euclidean k} (hb : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (h : (fun y => B (d (f.val y)).val) =ᶠ[𝓝 x] (fun y => (e (g.val y)).val))
    (j : ℕ) :
    chartDerivative c e g.val x j = (ftaylorSeries ℝ B (d (f.val x)).val).taylorComp
      (fun i => chartDerivative c d f.val x i) j := by
  obtain ⟨V,hv,hxv,A,ha,hA⟩ := (f.property x).2 c hc d hd hx hy
  have h0 : A (c x).val = (d (f.val x)).val := hA.self_of_nhds
  have hu' : A (c x).val ∈ U := h0.symm ▸ hu
  have ext : ChartExtension c e g.val x (B ∘ A) := by
    refine ⟨_,ha.continuousOn.isOpen_inter_preimage hv ho,⟨hxv,hu'⟩,hb.comp_inter ha,?_⟩
    filter_upwards [hA,h] with y h1 h2
    exact (congrArg B h1).trans h2
  have eq : (fun i => chartDerivative c d f.val x i) = ftaylorSeries ℝ A (c x).val :=
    funext ((DMapTopology.chartDerivative_eq S T f c d x hc hd hx hy).2 A ⟨V,hv,hxv,ha,hA⟩)
  have hj : (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  rw [(DMapTopology.chartDerivative_eq S R g c e x hc he hx hz).2 _ ext j, eq,
    iteratedFDeriv_comp (ho.contDiffOn_iff.mp hb hu') (hv.contDiffOn_iff.mp ha hxv) hj,h0]

variable {X : Type*} [TopologicalSpace X]

def values (F : X → SmoothMaps S T) (z : X × M) := (F z.1).val z.2

theorem continuousValues {F : X → SmoothMaps S T} (hF : Continuous F) :
    Continuous (values F) :=
  (evaluation S T).comp ((hF.comp continuous_fst).prodMk continuous_snd)

theorem transferJet {F : X → SmoothMaps S T} {G : X → SmoothMaps S R}
    (hF : Continuous F) (hG : Continuous (values G))
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (he : e ∈ R.smoothStructure.val) (z : X × M)
    (hx : z.2 ∈ c.source) (hy : values F z ∈ d.source) (hz : values G z ∈ e.source)
    (h : MapData.LocalCoordinateExtension ⊤ (fun w => (d (values F w)).val)
      (fun w => (e (values G w)).val) z) (j : ℕ) :
    ContinuousAt (fun w : X × M => chartDerivative c e (G w.1).val w.2 j) z := by
  obtain ⟨U,ho,hu,B,hb,hB⟩ := h
  have hV := continuousValues hF
  have hp : ContinuousAt (fun w => (d (values F w)).val) z :=
    continuous_subtype_val.continuousAt.comp ((d.continuousAt hy).comp (f := values F) hV.continuousAt)
  have hq (i : ℕ) : ContinuousAt (fun w => ftaylorSeries ℝ B (d (values F w)).val i) z := by
    have hi : (i : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
    exact ((ho.contDiffOn_iff.mp hb hu).continuousAt_iteratedFDeriv hi).comp
      (f := fun w => (d (values F w)).val) hp
  have hr (i : ℕ) : ContinuousAt (fun w : X × M => chartDerivative c d (F w.1).val w.2 i) z :=
    (jointJet hc hd (F z.1) hx hy i).comp (f := fun w : X × M => (F w.1,w.2))
      (((hF.comp continuous_fst).prodMk continuous_snd).continuousAt)
  apply (DMapComplete.taylorContinuous (fun w => ftaylorSeries ℝ B (d (values F w)).val)
    (fun w i => chartDerivative c d (F w.1).val w.2 i) hq hr j).congr
  filter_upwards [continuous_snd.continuousAt.eventually (c.open_source.eventually_mem hx),
    hV.continuousAt.eventually (d.open_source.eventually_mem hy),
    hG.continuousAt.eventually (e.open_source.eventually_mem hz),
    hp.eventually (ho.eventually_mem hu),hB.eventuallyEq_nhds] with w h1 h2 h3 h4 h5
  have hw : ContinuousAt (fun y : M => (w.1,y)) w.2 :=
    continuousAt_const.prodMk continuousAt_id
  exact (composeJet hc hd he (F w.1) (G w.1) h1 h2 h3 ho h4 hb
    (h5.comp_tendsto hw.tendsto) j).symm

/-- Local smooth recovery of output coordinates suffices for continuity
in the smooth topology, by compactness of each source test piece. -/
theorem transfer {F : X → SmoothMaps S T} {G : X → SmoothMaps S R}
    (hF : Continuous F) (hG : Continuous (values G))
    (h : ∀ z : X × M, ∀ e ∈ R.smoothStructure.val, values G z ∈ e.source →
      ∃ d ∈ T.smoothStructure.val, values F z ∈ d.source ∧
        MapData.LocalCoordinateExtension ⊤ (fun w => (d (values F w)).val)
          (fun w => (e (values G w)).val) z) : Continuous G := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨c,hc,e,he,K,hK,hsub,f,hf,r,_,ε,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change G t ∈ chartBall S R c e K f r ε at ht
  let W : Set (X × M) := {z | values G z ∈ e.source ∧
    ∀ j ≤ r, ‖chartDerivative c e (G z.1).val z.2 j - chartDerivative c e f.val z.2 j‖ < ε}
  have hw : {t} ×ˢ K ⊆ interior W := by
    rintro ⟨s,x⟩ ⟨(rfl : s = t),hx⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.Eventually.and
    · exact hG.continuousAt.eventually (e.open_source.eventually_mem (ht.1 hx))
    · obtain ⟨d,hd,hy,hh⟩ := h (s,x) e he (ht.1 hx)
      apply (eventually_all_finite (finite_Iic r)).mpr
      intro j hj
      have h1 := transferJet hF hG hc hd he (s,x) (hsub hx) hy (ht.1 hx) hh j
      have h2 := (fixedJet hc he f (hsub hx) (hf hx) j).comp
        (f := @Prod.snd X M) (x := (s,x)) continuous_snd.continuousAt
      exact (h1.sub h2).norm.eventually_lt continuousAt_const (ht.2 x hx j hj)
  obtain ⟨u,v,ou,_,tu,kv,H⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hw
  apply mem_of_superset (ou.mem_nhds (tu (mem_singleton t)))
  intro s hs
  have hW (x : M) (hx : x ∈ K) : (s,x) ∈ W := interior_subset (H ⟨hs,kv hx⟩)
  exact ⟨fun x hx => (hW x hx).1,fun x hx => (hW x hx).2⟩

variable {i : N → P}

def post (S : Manifold m a M) (hi : IsSmooth T R i) (f : SmoothMaps S T) :
    SmoothMaps S R :=
  ⟨i ∘ f.val, manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1 _ _ f.property hi⟩

theorem postContinuous (S : Manifold m a M) (hi : IsSmooth T R i) :
    Continuous (post S hi) := by
  have hi' : Continuous i := continuous_iff_continuousAt.mpr fun y => (hi y).1
  apply transfer (F := @id (SmoothMaps S T)) (G := post S hi) continuous_id (hi'.comp (evaluation S T))
  intro z e he hz
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (z.1.val z.2)
  exact ⟨d,hd,hy,LocalCoordinateExtension.precomp ((hi _).2 d hd e he hy hz)
    (evaluation S T).continuousAt rfl⟩

theorem inducing (hi : IsSmoothEmbedding T R i) : IsInducing i := by
  obtain ⟨h,hh⟩ := hi.2.2.2
  rw [show i = Subtype.val ∘ h from (funext hh).symm]
  exact IsInducing.subtypeVal.comp h.isInducing

theorem recover (hi : IsSmoothEmbedding T R i) (F : X → SmoothMaps S T)
    (hf : Continuous (post S hi.1 ∘ F)) : Continuous F := by
  have hv : Continuous (values F) :=
    (inducing hi).continuous_iff.mpr (continuousValues hf)
  apply transfer hf hv
  intro z d hd hy
  obtain ⟨e,he,hz⟩ := R.smoothStructure.property.1.1 (i (values F z))
  exact ⟨e,he,hz,LocalCoordinateExtension.precomp
    (SubmanifoldRestrictions.immersion_coordinate_recovery T R i hi.1 hi.2.2.1
      (values F z) d e hd he hy hz) hv.continuousAt rfl⟩

theorem postEmbedding (S : Manifold m a M) (hi : IsSmoothEmbedding T R i) :
    IsEmbedding (post S hi.1) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (postContinuous S hi.1)) ?_⟩,?_⟩
  · apply continuous_id_iff_le.mp
    exact @recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SmoothMaps S T)
      (induced (post S hi.1) inferInstance) i hi id continuous_induced_dom
  · intro f g h
    exact Subtype.ext (funext fun x => hi.2.1 (congrArg (fun q : SmoothMaps S R => q.val x) h))

theorem postRange (S : Manifold m a M) (hi : IsSmoothEmbedding T R i) :
    range (post S hi.1) = {g | ∀ x, g.val x ∈ range i} := by
  ext g
  constructor
  · rintro ⟨f,rfl⟩ x
    exact ⟨f.val x,rfl⟩
  · intro hg
    change ∀ x, ∃ y, i y = g.val x at hg
    choose f hf using hg
    have eq : i ∘ f = g.val := funext hf
    have hc : Continuous f := (inducing hi).continuous_iff.mpr
      (eq.symm ▸ (show Continuous g.val from continuous_iff_continuousAt.mpr fun x => (g.property x).1))
    have hs := SubmanifoldRestrictions.lift_through_immersion S R T i f hi.1 hi.2.2.1 hc
      (show IsSmooth S R (i ∘ f) by rw [eq]; exact g.property)
    exact ⟨⟨f,hs⟩,Subtype.ext eq⟩

theorem evalAt (S : Manifold m a M) (T : Manifold n b N) (x : M) :
    Continuous (fun f : SmoothMaps S T => f.val x) :=
  (evaluation S T).comp (continuous_id.prodMk continuous_const)

theorem closedRealization : closedRealizationType := by
  intro m a M _ n b N _ S T _ _
  obtain ⟨i,him,hinj,hp,hh⟩ := ProperWhitney.exists_proper_embedding T
  let R := RegularLevels.standardEuclideanManifold (2*n+1)
  have hR := RegularLevels.standardEuclideanManifold_standard (2*n+1)
  have hs := WeakWhitney.toSmoothImmersion T R i hR him
  have hi : IsSmoothEmbedding T R i := ⟨hs.1,hinj,hs.2,hh⟩
  have hcl := WeakWhitney.closedRange T R i hi hp
  have hr := postRange S hi
  refine ⟨R,RegularLevels.singleChartManifold_chart_mem
    (RegularLevels.standardEuclideanChart _) rfl,i,hi,hp,hcl,
    post S hi.1,fun _ => rfl,⟨postEmbedding S hi,?_⟩,hr⟩
  rw [hr,ofPred_forall]
  exact isClosed_iInter fun x => hcl.preimage (evalAt S R x)

theorem tests (X : Type*) [TopologicalSpace X] [IsCompletelyMetrizableSpace X] :
    countableTests X := fun _ ho hd => dense_iInter_of_isOpen_nat ho hd

theorem completeTests : completeTestsType := by
  intro m a M _ n b N _ S T hb ht
  obtain ⟨R,hR,_,_,_,_,F,_,hF,_⟩ := closedRealization S T hb ht
  have : IsCompletelyMetrizableSpace (SmoothMaps S R) :=
    DMapComplete.euclideanComplete S hb _ R hR
  have : IsCompletelyMetrizableSpace (SmoothMaps S T) := hF.IsCompletelyMetrizableSpace
  exact ⟨this,tests _⟩

theorem closedTests [IsCompletelyMetrizableSpace X] {A : Set X} (h : IsClosed A) :
    IsClosed A ∧ IsCompletelyMetrizableSpace A ∧ countableTests A := by
  have := h.isCompletelyMetrizableSpace
  exact ⟨h,this,tests _⟩

theorem fixedTests : fixedTestsType := by
  intro m a M _ n b N _ S T hb ht C h
  have : IsCompletelyMetrizableSpace (SmoothMaps S T) := (completeTests S T hb ht).1
  have : T2Space N := T.topologicalManifold.hausdorff
  apply closedTests
  change IsClosed {f : SmoothMaps S T | ∀ x ∈ C, f.val x = h x}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (evalAt S T x) continuous_const

theorem bandTests : bandTestsType := by
  intro m a M _ S T hb ht u
  have : IsCompletelyMetrizableSpace (SmoothMaps S T) := (completeTests S T hb ht).1
  apply closedTests
  rw [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_le ((evalAt S T x).sub continuous_const).abs continuous_const

end
end JointTopology.DBaire

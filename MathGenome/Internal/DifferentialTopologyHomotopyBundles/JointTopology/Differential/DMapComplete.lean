import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Mathlib.Topology.Metrizable.ContinuousMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapComplete
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMapTopology
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace JointTopology.DMapComplete
open Filter Topology Set SmoothManifolds.ModelData
noncomputable section

section Limits
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {l : Filter ι} [l.NeBot] {s : Set E}

/-- Closedness of the smooth jet equations on any open coordinate piece. -/
theorem smooth_limit (hs : IsOpen s) (f : ι → E → F) (g : E → F)
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) s)
    (hg : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hc : ∀ j, UniformCauchySeqOn (fun i => iteratedFDeriv ℝ j (f i)) l s) :
    ContDiffOn ℝ (⊤ : ℕ∞) g s ∧
    ∀ j, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (f i)) (iteratedFDeriv ℝ j g) l s := by
  let D (j : ℕ) (x : E) := l.limUnder (fun i => iteratedFDeriv ℝ j (f i) x)
  have hD (j : ℕ) : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (f i)) (D j) l s := by
    refine (hc j).tendstoUniformlyOn_of_tendsto fun x hx => tendsto_nhds_limUnder ?_
    exact cauchy_iff_exists_le_nhds.mp ((hc j).cauchy_map hx)
  have step (j : ℕ) (x : E) (hx : x ∈ s) :
      HasFDerivAt (D j)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F (D (j+1) x)) x := by
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F
    refine hasFDerivAt_of_tendstoUniformlyOn hs
      (e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hD (j+1)))
      (f := fun i => iteratedFDeriv ℝ j (f i)) ?_ (fun y hy => (hD j).tendsto_at hy) hx
    intro i y hy
    have h := ((contDiffOn_iff_continuousOn_differentiableOn
      (hs.uniqueDiffOn)).mp (hf i)).2 j (ENat.natCast_lt_top j)
    have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ j (f i)) s :=
      h.congr (fun _ hz => (iteratedFDerivWithin_of_isOpen j hs hz).symm)
    simpa only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, e,
      LinearIsometryEquiv.apply_symm_apply] using
      ((hd y hy).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  have eqD (j : ℕ) : EqOn (iteratedFDeriv ℝ j g) (D j) s := by
    induction j with
    | zero =>
      intro x hx
      apply tendsto_nhds_unique _ ((hD 0).tendsto_at hx)
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp
        (hg x hx)
    | succ j ih =>
      intro x hx
      have hd := (step j x hx).congr_of_eventuallyEq
        (show iteratedFDeriv ℝ j g =ᶠ[𝓝 x] D j from eventually_of_mem (hs.mem_nhds hx) fun _ hy => ih hy)
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
  have diff (j : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j g s) s := by
    have hd : DifferentiableOn ℝ (D j) s :=
      fun x hx => (step j x hx).differentiableAt.differentiableWithinAt
    exact hd.congr fun _ hx => (iteratedFDerivWithin_of_isOpen j hs hx).trans (eqD j hx)
  exact ⟨(contDiffOn_iff_continuousOn_differentiableOn (hs.uniqueDiffOn)).mpr
    ⟨fun j _ => (diff j).continuousOn, fun j _ => diff j⟩,
    fun j => (hD j).congr_right (eqD j).symm⟩

end Limits

open TopologicalSpace
section Coordinates
variable {m n : ℕ} {I M : Type*}
  (U : I → Set (Euclidean m)) (ho : ∀ i, IsOpen (U i))
  (p : I → Euclidean m → M) (P : (M → Euclidean n) → Prop)
  (hP : ∀ f, P f ↔ ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ p i) (U i))

/-- The coordinates of a smooth map in the countable product. -/
def recordJets (ho : ∀ i, IsOpen (U i))
    (hP : ∀ f, P f ↔ ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ p i) (U i))
    (f : Subtype P) (i : I) (j : ℕ) :
    C(↥(U i), Euclidean m [×j]→L[ℝ] Euclidean n) := by
  refine ⟨fun x => iteratedFDeriv ℝ j (f.val ∘ p i) x.val, continuousOn_iff_continuous_domRestrict.mp ?_⟩
  have h := (contDiffOn_iff_continuousOn_differentiableOn
    (ho i).uniqueDiffOn).mp ((hP _).mp f.property i)
  exact (h.1 j le_top).congr fun _ hx => (iteratedFDerivWithin_of_isOpen j (ho i) hx).symm

theorem complete_of_coordinates [Countable I] [TopologicalSpace (Subtype P)]
    (cover : ∀ x, ∃ i, ∃ y ∈ U i, p i y = x)
    (ind : IsInducing (recordJets U p P ho hP)) :
    IsCompletelyMetrizableSpace (Subtype P) := by
  let R := recordJets U p P ho hP
  have inj : Function.Injective R := by
    intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨i,y,hy,rfl⟩ := cover x
    have e := congrArg (fun t => (t i 0 : C(↥(U i), Euclidean m [×0]→L[ℝ] Euclidean n))
      ⟨y,hy⟩) h
    change iteratedFDeriv ℝ 0 (f.val ∘ p i) y = iteratedFDeriv ℝ 0 (g.val ∘ p i) y at e
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at e
    exact (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).symm.injective e
  have : ∀ i, LocallyCompactSpace ↥(U i) := fun i => (ho i).locallyCompactSpace
  have aux (i : I) (j : ℕ) : IsCompletelyMetrizableSpace C(↥(U i), Euclidean m [×j]→L[ℝ] Euclidean n) := by
    have : SigmaCompactSpace ↥(U i) := inferInstance
    exact IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := C(↥(U i), Euclidean m [×j]→L[ℝ] Euclidean n))
  suffices h : IsClosed (range R) from
    (show IsClosedEmbedding R from ⟨⟨ind, inj⟩, h⟩).IsCompletelyMetrizableSpace
  rw [isClosed_iff_frequently]
  intro A hA
  let l := comap R (𝓝 A)
  have : l.NeBot := comap_neBot_iff_frequently.mpr hA
  have ht : Tendsto R l (𝓝 A) := tendsto_comap
  have hev (i : I) (j : ℕ) (x : Euclidean m) (hx : x ∈ U i) :
      Tendsto (fun f : Subtype P => iteratedFDeriv ℝ j (f.val ∘ p i) x)
        l (𝓝 (A i j ⟨x,hx⟩)) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j)
      {⟨x,hx⟩} isCompact_singleton).tendsto_at (mem_singleton _)
  let g (x : M) := l.limUnder (fun f : Subtype P => f.val x)
  have hg (x : M) : Tendsto (fun f : Subtype P => f.val x) l (𝓝 (g x)) := by
    obtain ⟨i,y,hy,rfl⟩ := cover x
    apply tendsto_nhds_limUnder
    let e := continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)
    refine ⟨e (A i 0 ⟨y,hy⟩), ?_⟩
    simpa only [Function.comp_def, iteratedFDeriv_zero_eq_comp, e,
      LinearIsometryEquiv.apply_symm_apply] using
      (e.continuous.tendsto _).comp (hev i 0 y hy)
  have localLimit (i : I) (x : Euclidean m) (hx : x ∈ U i) :
      ContDiffAt ℝ (⊤ : ℕ∞) (g ∘ p i) x ∧
      ∀ j, iteratedFDeriv ℝ j (g ∘ p i) x = A i j ⟨x,hx⟩ := by
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((ho i).mem_nhds hx)
    have hb := (Metric.ball_subset_closedBall.trans hsub)
    have hc (j : ℕ) : UniformCauchySeqOn
        (fun f : Subtype P => iteratedFDeriv ℝ j (f.val ∘ p i)) l (Metric.ball x r) := by
      let K : Set ↥(U i) := Subtype.val ⁻¹' Metric.closedBall x r
      have hk : IsCompact K := by
        rw [IsInducing.subtypeVal.isCompact_iff, show Subtype.val '' K = Metric.closedBall x r by
          exact image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hsub)]
        exact isCompact_closedBall _ _
      have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j) K hk).uniformCauchySeqOn
      intro u hu
      filter_upwards [h u hu] with z hz
      exact fun y hy => hz ⟨y,hb hy⟩ (Metric.ball_subset_closedBall hy)
    have H := smooth_limit Metric.isOpen_ball (fun f : Subtype P => f.val ∘ p i)
      (g ∘ p i) (fun f => ((hP _).mp f.property i).mono hb) (fun y _ => hg (p i y)) hc
    exact ⟨Metric.isOpen_ball.contDiffOn_iff.mp H.1 (Metric.mem_ball_self hr),
      fun j => tendsto_nhds_unique ((H.2 j).tendsto_at (Metric.mem_ball_self hr)) (hev i j x hx)⟩
  have hpg : P g := (hP _).mpr fun i =>
    (ho i).contDiffOn_iff.mpr fun x hx => (localLimit i x hx).1
  refine ⟨⟨g,hpg⟩, ?_⟩
  funext i j
  exact ContinuousMap.ext fun x => (localLimit i x.val x.property).2 j


end Coordinates
variable {m n : ℕ} {I M : Type*}
open SmoothManifolds.BoundaryInverseData
variable {a : SmoothManifolds.ModelKind} [TopologicalSpace M]

def param (c : ModelChart m a M) : Euclidean m → M :=
  Function.extend Subtype.val c.symm (fun _ => c.symm ⟨0, by
    cases a with
    | euclidean => trivial
    | halfSpace => cases m <;> simp [modelSet, halfSpaceSet]⟩)

theorem param_val (c : ModelChart m a M) (y : ModelSpace m a) :
    param c y.val = c.symm y :=
  Subtype.val_injective.extend_apply _ _ y

def domain (c : ModelChart m a M) := interior (Subtype.val '' c.target)

variable {S : Manifold m a M} {T : Manifold n .euclidean (Euclidean n)}
theorem mem_domain (hb : IsBoundaryless S) (c : ModelChart m a M)
    (hc : c ∈ S.smoothStructure.val) {x : M} (hx : x ∈ c.source) :
    (c x).val ∈ domain c := by
  have hi : (c x).val ∈ interior (modelSet m a) := by
    by_contra hn
    have hm : x ∈ boundary S :=
      ⟨c,hc,hx,(SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn⟩
    rw [hb] at hm
    exact hm
  apply mem_interior_iff_mem_nhds.mpr
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi), ← map_nhds_subtype_val]
  exact image_mem_map (c.open_target.mem_nhds (c.map_source hx))

theorem param_eq (c : ModelChart m a M) {x : M} (hx : x ∈ c.source) :
    param c (c x).val = x := (param_val _ _).trans (c.left_inv hx)

theorem smooth_iff_coordinates (hb : IsBoundaryless S)
    (ht : euclideanChart n ∈ T.smoothStructure.val)
    (c : I → ModelChart m a M) (hc : ∀ i, c i ∈ S.smoothStructure.val)
    (cov : ∀ x, ∃ i, x ∈ (c i).source) (f : M → Euclidean n) :
    IsSmooth S T f ↔ ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ param (c i)) (domain (c i)) := by
  constructor
  · intro hf i
    apply isOpen_interior.contDiffOn_iff.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := interior_subset hy
    let e := c i
    have hx := e.map_target hz
    obtain ⟨V,hV,hv,G,hG,he⟩ := (hf _).2 e (hc i) _ ht hx (mem_univ _)
    change (e (e.symm z)).val ∈ V at hv
    rw [e.right_inv hz] at hv
    apply (hV.contDiffOn_iff.mp hG hv).congr_of_eventuallyEq
    have hcont : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) := (e.symm.continuousAt hz).tendsto
    have hev : ∀ᶠ w in 𝓝 z, (f ∘ param e) w.val = G w.val := by
      filter_upwards [hcont.eventually he, e.open_target.mem_nhds hz] with w hw hwt
      rw [Function.comp_apply, param_val]
      change G (e (e.symm w)).val = f (e.symm w) at hw
      rw [e.right_inv hwt] at hw
      exact hw.symm
    have hi : z.val ∈ interior (modelSet m a) :=
      interior_mono (show Subtype.val '' e.target ⊆ modelSet m a from
        by rintro _ ⟨w,_,rfl⟩; exact w.property) hy
    rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi), ← map_nhds_subtype_val]
    exact hev
  · intro hf x
    obtain ⟨i,hx⟩ := cov x
    let e := c i
    have hu := mem_domain hb e (hc i) hx
    have he : (fun y => (f ∘ param e) (e y).val) =ᶠ[𝓝 x] f := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact congrArg f (param_eq e hy)
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 f x).mpr
    refine ⟨?_, e,hc i,_,ht,hx,mem_univ _,domain e,isOpen_interior,hu,
      f ∘ param e,hf i,he⟩
    have h1 := ((hf i).continuousOn.continuousAt (isOpen_interior.mem_nhds hu))
    have h2 : ContinuousAt (fun y => (e y).val) x :=
      continuous_subtype_val.continuousAt.comp (f := ⇑e) (e.continuousAt hx)
    exact (h1.comp (f := fun y => (e y).val) h2).congr he

theorem taylorContinuous {X : Type*} [TopologicalSpace X] {x : X}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : X → FormalMultilinearSeries ℝ F G) (p : X → FormalMultilinearSeries ℝ E F)
    (hq : ∀ j, ContinuousAt (fun z => q z j) x)
    (hp : ∀ j, ContinuousAt (fun z => p z j) x) (j : ℕ) :
    ContinuousAt (fun z => (q z).taylorComp (p z) j) x := by
  unfold FormalMultilinearSeries.taylorComp
  rw [ContinuousAt]
  apply tendsto_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change ContinuousAt ((fun r => B r.1 r.2) ∘
    (fun z => (q z c.length, fun i => p z (c.partSize i)))) x
  exact B.continuous_uncurry_of_multilinear.continuousAt.comp
    ((hq _).prodMk (continuousAt_pi.mpr fun _ => hp _))

theorem param_cont (c : ModelChart m a M) {z : Euclidean m} (hz : z ∈ domain c) :
    ContinuousAt (param c) z := by
  obtain ⟨w,hw,rfl⟩ := interior_subset hz
  have hi : w.val ∈ interior (modelSet m a) :=
    interior_mono (show Subtype.val '' c.target ⊆ modelSet m a from
      by rintro _ ⟨v,_,rfl⟩; exact v.property) hz
  rw [ContinuousAt, ← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi),
    ← map_nhds_subtype_val, tendsto_map'_iff, param_val]
  simpa only [Function.comp_def, param_val] using (c.symm.continuousAt hw).tendsto

theorem coord_jet (hb : IsBoundaryless S) (ht : euclideanChart n ∈ T.smoothStructure.val)
    (f : SmoothMaps S T) {c : ModelChart m a M} (hc : c ∈ S.smoothStructure.val)
    {x : M} (hx : x ∈ c.source) (j : ℕ) :
    chartDerivative c (euclideanChart n) f.val x j =
      iteratedFDeriv ℝ j (f.val ∘ param c) (c x).val := by
  have hd := (smooth_iff_coordinates hb ht
    (fun i : ↥S.smoothStructure.val => i.val) (fun i => i.property)
    (fun y => by obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 y; exact ⟨⟨d,hd⟩,hy⟩)
    f.val).mp f.property ⟨c,hc⟩
  apply (DMapTopology.chartDerivative_eq S T f c _ x hc ht hx (mem_univ _)).2 _ _ j
  refine ⟨domain c,isOpen_interior,mem_domain hb c hc hx,hd,?_⟩
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact congrArg f.val (param_eq c hy)


section Cover
variable (hb : IsBoundaryless S) (ht : euclideanChart n ∈ T.smoothStructure.val)
    (c : I → ModelChart m a M) (hc : ∀ i, c i ∈ S.smoothStructure.val)
    (cov : ∀ x, ∃ i, x ∈ (c i).source)

abbrev jets (f : SmoothMaps S T) := recordJets (fun i => domain (c i)) (fun i => param (c i)) (IsSmooth S T)
    (fun _ => isOpen_interior) (smooth_iff_coordinates hb ht c hc cov) f

theorem jets_cont :
    @Continuous (SmoothMaps S T) _ (smoothTopology S T) _ (jets hb ht c hc cov) := by
  let : TopologicalSpace (SmoothMaps S T) := smoothTopology S T
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro f
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let e := c i
  let q : ↥(domain e) → M := fun z => param e z.val
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun z =>
    (param_cont e z.property).comp (f := Subtype.val) continuous_subtype_val.continuousAt
  have hsrc (z : ↥(domain e)) : q z ∈ e.source ∧ (e (q z)).val = z.val := by
    obtain ⟨w,hw,hwz⟩ := interior_subset z.property
    simp only [q, ← hwz, param_val, e.right_inv hw, e.map_target hw, true_and]
  have ho : IsOpen (chartBall S T e (euclideanChart n) (q '' K) f j ε) := by
    apply isOpen_generateFrom_of_mem
    exact ⟨e,hc i,_,ht,_,hK.image hq,by rintro _ ⟨z,_,rfl⟩; exact (hsrc z).1,
      f,fun _ _ => mem_univ _,j,le_top,ε,hε,rfl⟩
  have hmem : f ∈ chartBall S T e (euclideanChart n) (q '' K) f j ε :=
    ⟨fun _ _ => mem_univ _,fun _ _ _ _ => by simpa using hε⟩
  filter_upwards [ho.mem_nhds hmem] with g hg
  intro z hz
  have h := hg.2 (q z) ⟨z,hz,rfl⟩ j le_rfl
  rw [coord_jet hb ht _ (hc i) (hsrc z).1, coord_jet hb ht _ (hc i) (hsrc z).1,
      (hsrc z).2] at h
  rw [dist_comm, dist_eq_norm]
  exact h

variable [TopologicalSpace (SmoothMaps S T)] (hJ : Continuous (jets hb ht c hc cov))
include hJ

theorem selected_cont (i : I) (f : SmoothMaps S T) (x : M) (hx : x ∈ (c i).source)
    (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M =>
      iteratedFDeriv ℝ j (z.1.val ∘ param (c i)) ((c i) z.2).val) (f,x) := by
  classical
  let e := c i
  have hu := mem_domain hb e (hc i) hx
  have : LocallyCompactSpace ↥(domain e) := isOpen_interior.locallyCompactSpace
  let y (z : SmoothMaps S T × M) := (e z.2).val
  let w (z : SmoothMaps S T × M) : ↥(domain e) :=
    if h : y z ∈ domain e then ⟨y z,h⟩ else ⟨(e x).val,hu⟩
  have hy : ContinuousAt y (f,x) := continuous_subtype_val.continuousAt.comp
    (f := fun z : SmoothMaps S T × M => e z.2) ((e.continuousAt hx).comp (f := Prod.snd) continuous_snd.continuousAt)
  have he : ∀ᶠ z in 𝓝 (f,x), (w z).val = y z := by
    filter_upwards [hy.eventually (isOpen_interior.eventually_mem hu)] with z hz
    change y z ∈ domain e at hz
    simp only [w, dite_eq_left hz]
  have hw : ContinuousAt w (f,x) := tendsto_subtype_rng.mpr (show ContinuousAt (fun z => (w z).val) (f,x) from hy.congr (he.mono fun _ h => h.symm))
  have hj := (continuous_pi_iff.mp (continuous_pi_iff.mp hJ i) j).comp
    (continuous_fst : Continuous (@Prod.fst (SmoothMaps S T) M))
  apply (hj.continuousAt.eval hw).congr
  filter_upwards [he] with z hz
  exact congrArg (iteratedFDeriv ℝ j (z.1.val ∘ param e)) hz

theorem value_cont (f : SmoothMaps S T) (x : M) :
    ContinuousAt (fun z : SmoothMaps S T × M => z.1.val z.2) (f,x) := by
  obtain ⟨i,hx⟩ := cov x
  let L := continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)
  apply (L.continuous.continuousAt.comp (selected_cont hb ht c hc cov hJ i f x hx 0)).congr
  filter_upwards [continuous_snd.continuousAt.eventually ((c i).open_source.eventually_mem hx)]
    with z hz
  simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp, L,
    LinearIsometryEquiv.apply_symm_apply, param_eq (c i) hz]


omit hJ [TopologicalSpace (SmoothMaps S T)] in
include hb ht hc cov in
theorem chart_formula {e : ModelChart m a M} {d : ModelChart n .euclidean (Euclidean n)}
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (i : I) (g : SmoothMaps S T) (y : M)
    (hy : y ∈ e.source) (hyi : y ∈ (c i).source) (hgy : g.val y ∈ d.source)
    {U : Set (Euclidean m)} {V : Set (Euclidean n)}
    (hu : IsOpen U) (hU : (e y).val ∈ U) (hv : IsOpen V) (hV : g.val y ∈ V)
    {A : Euclidean m → Euclidean m} {B : Euclidean n → Euclidean n}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hb' : ContDiffOn ℝ (⊤ : ℕ∞) B V)
    (hA : (fun t => A (e t).val) =ᶠ[𝓝 y] (fun t => (c i t).val))
    (hB : B =ᶠ[𝓝 (g.val y)] (fun t => (d t).val))
    (j : ℕ) :
    chartDerivative e d g.val y j =
      (ftaylorSeries ℝ B (g.val y)).taylorComp
        ((ftaylorSeries ℝ (g.val ∘ param (c i)) (c i y).val).taylorComp
          (ftaylorSeries ℝ A (e y).val)) j := by
  let F := g.val ∘ param (c i)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (domain (c i)) :=
    (smooth_iff_coordinates hb ht c hc cov _).mp g.property i
  have h1 : A (e y).val = (c i y).val := hA.self_of_nhds
  have h2 : (F ∘ A) (e y).val = g.val y := by
    simp only [F, Function.comp_apply, h1, param_eq _ hyi]
  have hFA := hF.comp_inter ha
  have ho := ha.continuousOn.isOpen_inter_preimage hu
    (show IsOpen (domain (c i)) from isOpen_interior)
  have hm : (e y).val ∈ U ∩ A ⁻¹' domain (c i) :=
    ⟨hU,show A (e y).val ∈ _ from h1.symm ▸ mem_domain hb _ (hc i) hyi⟩
  have ext : ChartExtension e d g.val y (B ∘ (F ∘ A)) := by
    refine ⟨_,hFA.continuousOn.isOpen_inter_preimage ho hv,
      ⟨hm,show (F ∘ A) (e y).val ∈ V from h2.symm ▸ hV⟩,hb'.comp_inter hFA,?_⟩
    filter_upwards [hA, (c i).open_source.mem_nhds hyi, (g.property y).1.eventually hB]
      with t ht1 ht2 ht3
    simp only [F, Function.comp_apply, ht1, param_eq _ ht2, ht3]
  have hj (k : ℕ) : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have houter := hv.contDiffOn_iff.mp hb' hV
  rw [← h2] at houter
  rw [(DMapTopology.chartDerivative_eq S T g e d y he hd hy hgy).2 _ ext j,
    iteratedFDeriv_comp houter (ho.contDiffOn_iff.mp hFA hm) (hj j), h2]
  have hinner : ContDiffAt ℝ (⊤ : ℕ∞) F (A (e y).val) :=
    isOpen_interior.contDiffOn_iff.mp hF hm.2
  have hseries : ftaylorSeries ℝ (F ∘ A) (e y).val =
      (ftaylorSeries ℝ F (c i y).val).taylorComp (ftaylorSeries ℝ A (e y).val) := by
    funext k
    exact (iteratedFDeriv_comp hinner (hu.contDiffOn_iff.mp ha hU) (hj k)).trans
      (by rw [h1])
  rw [hseries]

theorem arbitrary_cont {e : ModelChart m a M} {d : ModelChart n .euclidean (Euclidean n)}
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (f : SmoothMaps S T) (x : M) (hx : x ∈ e.source) (hfx : f.val x ∈ d.source) (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M => chartDerivative e d z.1.val z.2 j) (f,x) := by
  obtain ⟨i,hi⟩ := cov x
  obtain ⟨U,hu,hU,A,ha,hA⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he _ (hc i)) hx hi
  obtain ⟨V,hv,hV,B,hb',hB⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (T.smoothStructure.property.1.2 _ ht d hd) (mem_univ (f.val x)) hfx
  change (e x).val ∈ U at hU
  change f.val x ∈ V at hV
  change (fun t => A (e t).val) =ᶠ[𝓝 x] (fun t => (c i t).val) at hA
  change B =ᶠ[𝓝 (f.val x)] (fun t => (d t).val) at hB
  have hec : ContinuousAt (fun z : SmoothMaps S T × M => (e z.2).val) (f,x) :=
    continuous_subtype_val.continuousAt.comp (f := fun z : SmoothMaps S T × M => e z.2)
      ((e.continuousAt hx).comp (f := Prod.snd) continuous_snd.continuousAt)
  have hval := value_cont hb ht c hc cov hJ f x
  have hj (k : ℕ) : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have hAc (k : ℕ) : ContinuousAt
      (fun z : SmoothMaps S T × M => ftaylorSeries ℝ A (e z.2).val k) (f,x) :=
    ((hu.contDiffOn_iff.mp ha hU).continuousAt_iteratedFDeriv (hj k)).comp (f := fun z : SmoothMaps S T × M => (e z.2).val) hec
  have hBc (k : ℕ) : ContinuousAt
      (fun z : SmoothMaps S T × M => ftaylorSeries ℝ B (z.1.val z.2) k) (f,x) :=
    ((hv.contDiffOn_iff.mp hb' hV).continuousAt_iteratedFDeriv (hj k)).comp (f := fun z : SmoothMaps S T × M => z.1.val z.2) hval
  have hinner := taylorContinuous
    (fun z : SmoothMaps S T × M => ftaylorSeries ℝ (z.1.val ∘ param (c i)) (c i z.2).val)
    (fun z => ftaylorSeries ℝ A (e z.2).val) (selected_cont hb ht c hc cov hJ i f x hi) hAc
  apply (taylorContinuous (fun z : SmoothMaps S T × M => ftaylorSeries ℝ B (z.1.val z.2))
    _ hBc hinner j).congr
  have hs : ContinuousAt (@Prod.snd (SmoothMaps S T) M) (f,x) := continuous_snd.continuousAt
  filter_upwards [hs.eventually (e.open_source.eventually_mem hx),
    hs.eventually ((c i).open_source.eventually_mem hi), hval.eventually (d.open_source.eventually_mem hfx),
    hec.eventually (hu.eventually_mem hU), hval.eventually (hv.eventually_mem hV),
    hs.eventually hA.eventuallyEq_nhds, hval.eventually hB.eventuallyEq_nhds]
    with z hz hzi hgz hzu hzv hza hzb
  exact (chart_formula hb ht c hc cov he hd i z.1 z.2 hz hzi hgz hu hzu hv hzv ha hb' hza hzb j).symm


theorem topology_le : ‹TopologicalSpace (SmoothMaps S T)› ≤ smoothTopology S T := by
  apply continuous_id_iff_le.mp
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨e,he,d,hd,K,hK,hKe,f,hf,r,_,ε,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change g ∈ chartBall S T e d K f r ε at hg
  let W : Set (SmoothMaps S T × M) := {z | z.1.val z.2 ∈ d.source ∧
    ∀ j ≤ r, ‖chartDerivative e d z.1.val z.2 j - chartDerivative e d f.val z.2 j‖ < ε}
  have hw : {g} ×ˢ K ⊆ interior W := by
    rintro ⟨g',x⟩ ⟨(rfl : g' = g),hx⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.Eventually.and
    · exact (value_cont hb ht c hc cov hJ _ x).eventually
        (d.open_source.eventually_mem (hg.1 hx))
    · apply (eventually_all_finite (finite_Iic r)).mpr
      intro j hj
      have h1 := arbitrary_cont hb ht c hc cov hJ he hd _ x (hKe hx) (hg.1 hx) j
      have h2 := arbitrary_cont hb ht c hc cov hJ he hd f x (hKe hx) (hf hx) j
      have h3 := h2.comp (f := fun z : SmoothMaps S T × M => (f,z.2))
        (x := (g',x)) (continuousAt_const.prodMk continuous_snd.continuousAt)
      exact (h1.sub h3).norm.eventually_lt continuousAt_const (hg.2 x hx j hj)
  obtain ⟨u,v,ou,_,gu,kv,h⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hw
  apply mem_of_superset (ou.mem_nhds (gu (mem_singleton g)))
  intro g' hg'
  have hh (x : M) (hx : x ∈ K) : (g',x) ∈ W := interior_subset (h ⟨hg',kv hx⟩)
  exact ⟨fun x hx => (hh x hx).1,fun x hx => (hh x hx).2⟩
end Cover

/-- Record all orders on a countable subatlas. Compact convergence in each
factor gives a completely metrizable product, and the smooth jet equations
and agreement of the underlying values cut out a closed subspace. -/
theorem euclideanComplete : MapContracts.euclideanCompleteType := by
  intro m a M inst S hb n T ht
  have : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let s (i : ↥S.smoothStructure.val) := i.val.source
  obtain ⟨L,hL,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable s (fun i => i.val.open_source)
  let c (i : ↥L) := i.val.val
  have hc (i : ↥L) : c i ∈ S.smoothStructure.val := i.val.property
  have cov (x : M) : ∃ i, x ∈ (c i).source := by
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
    have hm : x ∈ ⋃ i, s i := mem_iUnion.mpr ⟨⟨e,he⟩,hx⟩
    rw [← hcover] at hm
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hm
    exact ⟨⟨i,hi⟩,hxi⟩
  have : Countable ↥L := hL.to_subtype
  have htop : smoothTopology S T = induced (jets hb ht c hc cov) inferInstance := by
    apply le_antisymm (continuous_iff_le_induced.mp (jets_cont hb ht c hc cov))
    let t : TopologicalSpace (SmoothMaps S T) := induced (jets hb ht c hc cov) inferInstance
    exact topology_le hb ht c hc cov continuous_induced_dom
  let t : TopologicalSpace (Subtype (IsSmooth S T)) := smoothTopology S T
  refine @complete_of_coordinates m n ↥L M (fun i => domain (c i))
    (fun _ => isOpen_interior) (fun i => param (c i)) (IsSmooth S T)
    (smooth_iff_coordinates hb ht c hc cov) inferInstance t ?_ ⟨htop⟩
  intro x
  obtain ⟨i,hx⟩ := cov x
  exact ⟨i,(c i x).val,mem_domain hb _ (hc i) hx,param_eq _ hx⟩

end
end JointTopology.DMapComplete

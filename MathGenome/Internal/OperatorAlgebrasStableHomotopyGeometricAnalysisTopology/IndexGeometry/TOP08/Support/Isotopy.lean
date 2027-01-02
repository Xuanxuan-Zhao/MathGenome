import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Isotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Isotopy
open JointTopology SmoothManifolds TangentBundleData EvolutionData Set Filter Topology
open JointTopology.Differential

open private localRetraction trackRank timeDerivative from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTrackCharts
open private Field coord coordCont graphPoint Regular Matches Good CanExtend localWeight regularChart matchChart patchExtends from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_10
open private changeFamily changeEmbedding flowPath from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
open private Reg Rep realize from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow

variable {m n : ℕ} {a b : ModelKind} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N} {H : unitInterval × M → N}

set_option maxHeartbeats 1200000

/-- The ambient inverse of the space-time immersion is only used on the
track. In particular it need not take nearby points into the half-space. -/
private theorem localVelocity (h : IsEmbeddingIsotopy S T H)
    (emb : IsEmbedding (graphPoint H)) (K : FiberCoordinates T) (z : unitInterval × M) :
    ∃ A ∈ 𝓝 (graphPoint H z), CanExtend K H univ A := by
  classical
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (H z)
  obtain ⟨U,ou,uz,B,hb,eq⟩ := h.1.2 z c hc d hd hx hy
  let i := fun w : unitInterval × M => (w.1.val,(c w.2).val)
  let j := fun p : ℝ × Euclidean m => (p.1,B p)
  have sb : ∀ᶠ p in 𝓝 (i z), ContDiffAt ℝ (⊤ : ℕ∞) B p :=
    (ou.eventually_mem uz).mono fun _ hp => hb.contDiffAt (ou.mem_nhds hp)
  have sj : ∀ᶠ p in 𝓝 (i z), ContDiffAt ℝ (⊤ : ℕ∞) j p :=
    sb.mono fun _ hp => contDiffAt_fst.prodMk hp
  obtain ⟨r,ri,sr⟩ := localRetraction sj (trackRank S T H h z c hc d hd hx hy B
    (sb.self_of_nhds.differentiableAt (by simp)) eq)
  let v := fun p => fderiv ℝ B (r p) (1,0)
  have sv : ∀ᶠ p in 𝓝 (coord d (graphPoint H z)), ContDiffAt ℝ (⊤ : ℕ∞) v p := by
    rw [← show j (i z) = coord d (graphPoint H z) from Prod.ext rfl eq.eq_of_nhds]
    have tr := sr.self_of_nhds.continuousAt.tendsto
    rw [ri.self_of_nhds] at tr
    filter_upwards [sr,tr.eventually sb] with p hp hbp
    have df : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ B) (r p) := hbp.fderiv_right (by simp)
    exact (df.comp p hp).clm_apply contDiffAt_const
  let Y : Field T := fun p => if hp : p.2 ∈ d.source then
    (K.equiv d hd p.2 hp).symm (v (coord d p)) else 0
  have yval (p : ℝ × N) (hp : p.2 ∈ d.source) :
      Y p = (K.equiv d hd p.2 hp).symm (v (coord d p)) := dite_eq_left hp
  have reg : ∀ᶠ p in 𝓝 (graphPoint H z), Regular K Y p := by
    filter_upwards [(d.open_source.preimage continuous_snd).eventually_mem
      (show graphPoint H z ∈ Prod.snd ⁻¹' d.source from hy),
      (coordCont d (p := graphPoint H z) hy).eventually (eventually_eventually_nhds.mpr sv)]
      with p hp hv
    exact regularChart K Y p d hd hp v hv yval
  have ci : ContinuousAt i z := (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
    (continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp continuous_snd.continuousAt))
  have agree : ∀ᶠ w in 𝓝 z, Matches K H Y w := by
    filter_upwards [eq.eventuallyEq_nhds,ci.eventually sb,ci.eventually ri,
      h.1.1.continuousAt.eventually (d.open_source.eventually_mem hy)] with w ew bw rw' dw
    apply matchChart K H h.1.1 Y w d hd dw
    rw [yval (graphPoint H w) dw, LinearEquiv.apply_symm_apply]
    unfold v
    rw [← show j (i w) = coord d (graphPoint H w) from Prod.ext rfl ew.eq_of_nhds,rw']
    apply timeDerivative B (fun t => (d (H (t,w.2))).val) w.1 (c w.2).val
      (bw.differentiableAt (by simp))
    exact ew.comp_tendsto ((continuous_id.prodMk continuous_const :
      Continuous (fun t : unitInterval => (t,w.2))).tendsto w.1)
  rw [emb.isInducing.nhds_eq_comap] at agree
  obtain ⟨A,ha,sub⟩ := agree
  obtain ⟨f,hf,cf,sf,one⟩ := localWeight T _ (inter_mem ha reg)
  exact ⟨_,one,patchExtends K H univ Y f hf cf (fun _ _ => mem_univ _)
    (fun _ hp => (sf hp).2) (fun _ hp => sub (sf hp).1)⟩

private theorem velocity [CompactSpace M] (h : IsEmbeddingIsotopy S T H)
    (K : FiberCoordinates T) : ∃ X, Good K univ X ∧ ∀ z, Matches K H X z := by
  let := T.topologicalManifold.hausdorff
  have ct : Continuous (graphPoint H) :=
    (continuous_subtype_val.comp continuous_fst).prodMk h.1.1
  have emb : IsEmbedding (graphPoint H) := by
    apply IsClosedEmbedding.isEmbedding
    apply ct.isClosedEmbedding
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    obtain rfl : t = s := Subtype.ext (congrArg Prod.fst e)
    exact Prod.ext rfl ((h.2 t).2.1 (congrArg Prod.snd e))
  have cover : CanExtend K H univ (range (graphPoint H)) := by
    apply (isCompact_range ct).induction_on (p := CanExtend K H univ)
    · exact fun X hx => ⟨X,hx,fun _ hz => hz.resolve_right (notMem_empty _)⟩
    · intro A B sub e X hx
      obtain ⟨Y,hy,ey⟩ := e X hx
      exact ⟨Y,hy,fun z hz => ey z (hz.imp_right (@sub _))⟩
    · intro A B l r X hx
      obtain ⟨Y,hy,ey⟩ := l X hx
      obtain ⟨Z,hz,ez⟩ := r Y hy
      exact ⟨Z,hz,fun z e => ez z ((or_assoc.mpr e).imp_left (ey z))⟩
    · rintro _ ⟨w,rfl⟩
      obtain ⟨A,hA,hv⟩ := localVelocity h emb K w
      exact ⟨A,nhdsWithin_le_nhds hA,hv⟩
  have zero : Good K univ (fun _ => 0) := by
    refine ⟨?_,by simp,by simp⟩
    intro p d hd hp
    exact ⟨fun _ => 0,Eventually.of_forall fun _ => contDiffAt_const,
      Eventually.of_forall fun _ _ => map_zero _⟩
  obtain ⟨Y,hy,ey⟩ := cover _ zero
  exact ⟨Y,hy,fun z => ey z (.inr (mem_range_self z))⟩

private theorem field [CompactSpace M] {E : Manifold n .euclidean N}
    (h : IsEmbeddingIsotopy S E H) (B : TangentBundleStructure E) :
    ∃ (Y : SmoothTimeDependentField B (univ : Set (ℝ × N))) (K : Set N), IsCompact K ∧
      (∀ t : ℝ, ∀ y ∉ K, ∃ h : (t,y) ∈ (univ : Set (ℝ × N)), Y.val ⟨(t,y),h⟩ = 0) ∧
      ∀ x, TimeFlow.Solves Y (Icc 0 1) (fun t => H (projIcc 0 1 zero_le_one t,x)) := by
  obtain ⟨X,⟨reg,cp,_⟩,matchX⟩ := velocity h B.fiberCoordinates
  have regular : Reg B X := by
    intro p d hd hp
    obtain ⟨f,hf,eq⟩ := reg p d hd hp
    obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hf
    refine ⟨V,op,mem,f,?_,eq.mono fun _ e he => (e he).symm⟩
    exact fun y hy => (show ContDiffAt ℝ (⊤ : ℕ∞) f y from sub hy).contDiffWithinAt
  obtain ⟨Y,eq⟩ := realize regular
  refine ⟨Y,_,cp.image continuous_snd,?_,?_⟩
  · intro t y out
    refine ⟨mem_univ _,?_⟩
    rw [eq]
    by_contra ne
    exact out ⟨(t,y),subset_closure ne,rfl⟩
  · intro x
    refine ⟨(h.1.1.comp (continuous_projIcc.prodMk continuous_const)).continuousOn,?_⟩
    intro t ht
    refine ⟨mem_univ _,?_⟩
    intro d hd
    rw [eq]
    let g := fun u : ℝ => H (projIcc 0 1 zero_le_one u,x)
    change ∀ hy : g t ∈ d.source, HasDerivWithinAt (fun u => (d (g u)).val)
      (B.fiberCoordinates.equiv d hd (g t) hy (X (t,g t))) (Icc 0 1) t
    rw [show g t = H (⟨t,ht⟩,x) by simp [g,projIcc_of_mem zero_le_one ht]]
    exact matchX (⟨t,ht⟩,x) d hd

/-- Both directions of transport are smooth in the time parameter. -/
private theorem transport [CompactSpace M] (h : IsEmbeddingIsotopy S T H)
    (bd : IsBoundaryless T) :
    ∃ (P Q : unitInterval × N → N) (K : Set N), IsCompact K ∧
      IsSmoothPathFamily T T P ∧ IsSmoothPathFamily T T Q ∧
      (∀ t y, Q (t,P (t,y)) = y) ∧ (∀ t y, P (t,Q (t,y)) = y) ∧
      (∀ y, P (0,y) = y) ∧ (∀ t x, P (t,H (0,x)) = H (t,x)) ∧
      ∀ t y, y ∉ K → P (t,y) = y := by
  obtain ⟨E,toE,fromE⟩ := exists_boundaryless_euclidean_smoothManifold T bd
  have he : IsEmbeddingIsotopy S E H :=
    ⟨changeFamily (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1) toE h.1,
      fun t => changeEmbedding toE fromE (h.2 t)⟩
  obtain ⟨B⟩ := TangentBundle.exists_bundle E
  obtain ⟨Y,K,cp,van,sol⟩ := field he B
  obtain ⟨F,mx,_,_,sm,restart,_⟩ := Evolution.evolution_exists E B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) Y
  let z := fun (s : unitInterval) (y : N) =>
    (⟨(s.val,y),mem_univ _⟩ : (univ : Set (ℝ × N)))
  let move := fun (s t : unitInterval) y => F.curve (z s y) t.val
  have full (s t : unitInterval) (y : N) : t.val ∈ (F.interval (z s y)).carrier :=
    (TimeFlow.support isOpen_univ Y F mx (z s y) _ ordConnected_Icc s.property).2
      isCompact_Icc K cp (subset_univ _) (fun r _ => van r) t.property
  have smooth (s t : unitInterval) (y : N) : EvolutionSmoothAt E F (t.val,s.val,y) :=
    sm _ ⟨mem_univ _,full s t y⟩
  have back (s t : unitInterval) (y : N) : move t s (move s t y) = y := by
    obtain ⟨_,_,_,r⟩ := restart (z s y) t.val (full s t y)
    exact (r s.val (mx (z s y)).1).trans (mx (z s y)).2.1
  refine ⟨fun p => move 0 p.1 p.2,fun p => move p.1 0 p.2,K,cp,?_,?_,
    back 0,fun t => back t 0,fun y => (mx (z 0 y)).2.1,?_,?_⟩
  · apply changeFamily toE fromE
    simpa [evolution,z,move] using
      flowPath E F (fun _ => 0) id contDiff_const contDiff_id (smooth 0)
  · apply changeFamily toE fromE
    simpa [evolution,z,move] using
      flowPath E F id (fun _ => 0) contDiff_id contDiff_const (fun t => smooth t 0)
  · intro t x
    have atTime (s : unitInterval) : H (projIcc 0 1 zero_le_one s.val,x) = H (s,x) := by
      rw [projIcc_of_mem zero_le_one s.property]
    exact ((TimeFlow.restriction isOpen_univ Y F mx (z 0 (H (0,x))) _
      ordConnected_Icc (0 : unitInterval).property _ (sol x) (atTime 0)).2 t.property).trans (atTime t)
  · intro t y hy
    exact ((TimeFlow.support isOpen_univ Y F mx (z 0 y) _ ordConnected_Icc
      (0 : unitInterval).property).1 (fun r _ => van r y hy)).2 t.val t.property

variable {W : Set N} {R : Manifold n b W}

private def Restricted (T : Manifold n b N) (R : Manifold n b W) (op : IsOpen W) :=
  ∀ d ∈ T.smoothStructure.val, ∀ y : W,
    d.subtypeRestr (s := ⟨W,op⟩) ⟨y⟩ ∈ R.smoothStructure.val

private theorem restrictFamily {op : IsOpen W} (res : Restricted T R op)
    {G : unitInterval × M → W} (h : IsSmoothPathFamily S T (fun p => (G p).val)) :
    IsSmoothPathFamily S R G := by
  have cg : Continuous G := IsInducing.subtypeVal.continuous_iff.mpr h.1
  refine ⟨cg,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨e,he,ey⟩ := T.smoothStructure.property.1.1 (G z).val
  obtain ⟨U,ou,uz,B,sb,eb⟩ := h.2 z c hc e he hx ey
  let f := e.subtypeRestr (s := ⟨W,op⟩) ⟨G z⟩
  have fy : G z ∈ f.source := by simpa [f] using ey
  obtain ⟨V,ov,vz,A,sa,ea⟩ :=
    (manifoldContDiff_id (⊤ : ℕ∞) _ R.smoothStructure.property.1 (G z)).2
      f (res e he (G z)) d hd fy hy
  refine ⟨U ∩ B ⁻¹' V,sb.continuousOn.isOpen_inter_preimage ou ov,⟨uz,?_⟩,
    A ∘ B,sa.comp (sb.mono inter_subset_left) (fun _ hp => hp.2),?_⟩
  · apply mem_preimage.mpr
    rw [eb.eq_of_nhds]
    exact vz
  · filter_upwards [eb,ea.comp_tendsto (cg.tendsto z)] with p hp ep
    exact (congrArg A hp).trans ep

private theorem restrictEmb [CompactSpace M] (inc : IsSmooth R T Subtype.val)
    {g : M → W} (sm : IsSmooth S R g) (cg : Continuous g)
    (h : IsSmoothEmbedding S T (fun x => (g x).val)) : IsSmoothEmbedding S R g := by
  let := R.topologicalManifold.hausdorff
  have inj : Function.Injective g := fun _ _ eq => h.2.1 (congrArg Subtype.val eq)
  refine ⟨sm,inj,?_,(cg.isClosedEmbedding inj).isEmbedding.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨h₁,F,G,L,hl,hi⟩ := h.2.2.1 x
  obtain ⟨P⟩ := (DCoordinates.differential R T Subtype.val inc (g x)).1
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  let := P.group
  let := P.module
  obtain ⟨A,ha,_⟩ := (DCoordinates.differential S R g sm x).2 F P
  obtain ⟨B,hb,_⟩ := (DCoordinates.differential R T Subtype.val inc (g x)).2 P G
  have eq := ((DCoordinates.differential S T _ h.1 x).2 F G).unique
    ⟨h₁,hl⟩ ((DCoordinates.chain S R T g Subtype.val sm inc).2 x F P G A B ha hb)
  refine ⟨ha.1,F,P,A,ha.2,fun _ _ e => hi ?_⟩
  rw [eq]
  exact congrArg B e

open Classical in
private def fill (P : unitInterval × W → W) (p : unitInterval × N) : N :=
  if h : p.2 ∈ W then (P (p.1,⟨p.2,h⟩)).val else p.2

omit [TopologicalSpace N] in
private theorem fill_in (P : unitInterval × W → W) (t : unitInterval) (x : W) :
    fill P (t,x.val) = (P (t,x)).val := by simp [fill,x.property]

omit [TopologicalSpace N] in
private theorem fill_out (P : unitInterval × W → W) (t : unitInterval) (x : N) (h : x ∉ W) :
    fill P (t,x) = x := by simp [fill,h]

omit [TopologicalSpace N] in
private theorem fill_inv (P Q : unitInterval × W → W) (h : ∀ t y, Q (t,P (t,y)) = y)
    (t : unitInterval) (x : N) : fill Q (t,fill P (t,x)) = x := by
  by_cases hx : x ∈ W
  · change fill Q (t,fill P (t,(⟨x,hx⟩ : W).val)) = x
    rw [fill_in,fill_in,h]
  · rw [fill_out P t x hx,fill_out Q t x hx]

private theorem fill_smooth {op : IsOpen W} (res : Restricted T R op)
    {P : unitInterval × W → W} (sm : IsSmoothPathFamily R R P)
    {K : Set W} (cp : IsCompact K) (fixed : ∀ t y, y ∉ K → P (t,y) = y) :
    IsSmoothPathFamily T T (fill P) := by
  let := T.topologicalManifold.hausdorff
  let j : unitInterval × W → unitInterval × N := Prod.map id Subtype.val
  have oj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap op.isOpenEmbedding_subtypeVal
  have near (z : unitInterval × N) (hz : z.2 ∉ W) : fill P =ᶠ[𝓝 z] Prod.snd := by
    have out : z.2 ∉ Subtype.val '' K := fun ⟨y,_,e⟩ => hz (e ▸ y.property)
    filter_upwards [continuous_snd.continuousAt.eventually
      ((cp.image continuous_subtype_val).isClosed.isOpen_compl.eventually_mem out)] with p hp
    by_cases hy : p.2 ∈ W
    · let y : W := ⟨p.2,hy⟩
      have ny : y ∉ K := fun h => hp ⟨y,h,rfl⟩
      exact (fill_in P p.1 y).trans (congrArg Subtype.val (fixed p.1 y ny))
    · exact fill_out P p.1 p.2 hy
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 ∈ W
    · let w : unitInterval × W := (z.1,⟨z.2,hz⟩)
      have eq : fill P ∘ j = Subtype.val ∘ P := funext fun p => fill_in P p.1 p.2
      apply (oj.continuousAt_iff (x := w) (g := fill P)).mp
      rw [eq]
      exact (continuous_subtype_val.comp sm.1).continuousAt
    · exact continuous_snd.continuousAt.congr (near z hz).symm
  · intro z c hc d hd hx hy
    by_cases hz : z.2 ∈ W
    · let w : unitInterval × W := (z.1,⟨z.2,hz⟩)
      have eq : fill P z = (P w).val := fill_in P w.1 w.2
      rw [eq] at hy
      obtain ⟨U,ou,uw,F,sf,ef⟩ := sm.2 w _ (res c hc w.2) _ (res d hd (P w))
        (by simpa [w] using hx) (by simpa using hy)
      refine ⟨U,ou,uw,F,sf,?_⟩
      rw [← show j w = z from rfl,← oj.map_nhds_eq]
      apply eventually_map.mpr
      filter_upwards [ef] with p hp
      change F (p.1.val,(c p.2.val).val) = (d (fill P (p.1,p.2.val))).val
      rw [fill_in]
      exact hp
    · have eq := near z hz
      rw [eq.eq_of_nhds] at hy
      obtain ⟨U,ou,uz,F,sf,ef⟩ :=
        (manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1 z.2).2 c hc d hd hx hy
      refine ⟨Prod.snd ⁻¹' U,ou.preimage continuous_snd,uz,F ∘ Prod.snd,
        sf.comp contDiffOn_snd (fun _ h => h),?_⟩
      filter_upwards [eq,ef.comp_tendsto (continuous_snd.tendsto z)] with p hp ep
      exact ep.trans (congrArg (fun y => (d y).val) hp.symm)

theorem extension : Specs.IndexGeometry.TOP08.Isotopy.extension := by
  intro m n a b M N _ _ S T H compact h W op inside interior
  obtain ⟨R,_,atlas,inc⟩ := exists_openSubset_smoothManifold T W op
  have res : Restricted T R op := by
    intro d hd y
    rw [atlas]
    exact subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1 W op)
      ⟨⟨y⟩,d,hd,rfl⟩
  have bd : IsBoundaryless R := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨d,hd,dy⟩ := T.smoothStructure.property.1.1 y.val
    apply interior y.property
    apply (intrinsicBoundary_iff_chart T d hd y.val dy).mpr
    exact (intrinsicBoundary_iff_chart R _ (res d hd y) y (by simpa using dy)).mp hy
  let G : unitInterval × M → W := fun z => ⟨H z,inside (mem_range_self z)⟩
  have sg : IsSmoothPathFamily S R G := restrictFamily res h.1
  have iso : IsEmbeddingIsotopy S R G :=
    ⟨sg,fun t => restrictEmb inc ((DCoordinates.time.2 S R G sg).1 t)
      (sg.1.comp (continuous_const.prodMk continuous_id)) (h.2 t)⟩
  obtain ⟨P,Q,K,cp,sp,sq,l,r,zero,tr,fix⟩ := transport iso bd
  have fp := fill_smooth res sp cp fix
  have fq := fill_smooth res sq cp (fun t y hy => by
    have e := l t y
    rw [fix t y hy] at e
    exact e)
  have left := fill_inv P Q l
  have right := fill_inv Q P r
  refine ⟨fill P,fill Q,⟨fp,fun t => ⟨(DCoordinates.time.2 T T _ fp).1 t,
    fun y => fill Q (t,y),(DCoordinates.time.2 T T _ fq).1 t,left t,right t⟩,?_⟩,
    fq,fun t => ⟨left t,right t⟩,?_,_,cp.image continuous_subtype_val,?_,?_⟩
  · intro y
    by_cases hy : y ∈ W
    · exact (fill_in P 0 ⟨y,hy⟩).trans (congrArg Subtype.val (zero _))
    · exact fill_out P 0 y hy
  · intro t x
    exact (fill_in P t (G (0,x))).trans (congrArg Subtype.val (tr t x))
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro t y out
    by_cases hy : y ∈ W
    · let w : W := ⟨y,hy⟩
      exact (fill_in P t w).trans (congrArg Subtype.val
        (fix t w (fun hw => out ⟨w,hw,rfl⟩)))
    · exact fill_out P t y hy

end IndexGeometry.TOP08.Isotopy

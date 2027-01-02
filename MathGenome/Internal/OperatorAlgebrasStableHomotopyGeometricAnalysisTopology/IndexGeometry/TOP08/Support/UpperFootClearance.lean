import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.UpperFootClearance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixPairedTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.UpperFootClearance
open JointTopology HandleData SurgeryData LayerData Set Topology Filter SmoothManifolds
open JointTopology.ReorderData.Lower PairedLowerLinks PairedLowerSpec
open scoped Topology ContDiff NNReal
open private JointTopology.MovePoints.perturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
open private JointTopology.ReorderData.Lower.PanelTrace.germs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace
open PanelTrace

variable {d k q n : ℕ} {L M N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y M}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

private theorem centered (hd : 5 ≤ d) (x : L.X) :
    ∃ c : V d → L.X, openProduct (ambient id) (charts L.smooth) c ∧ c 0 = x := by
  let Z := Models.space L.toBody (by omega)
  let p : Z := x
  let e := Charts.coord p
  let a : V d ≃L[ℝ] ModelData.Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,ModelData.Euclidean])
  have nh : e.target ∈ 𝓝 (e p) := mem_interior_iff_mem_nhds.mp
    (Z.model.isInteriorPoint_iff.mp (Foot.interiorPoint (Models.closed L (by omega)) p))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (a.continuousAt.preimage_mem_nhds
    (show e.target ∈ 𝓝 (a (a.symm (e p))) by rw [a.apply_symm_apply]; exact nh))
  refine ⟨_, Charts.ballChart p a (a.symm (e p)) r hr sub (ContinuousLinearEquiv.refl ℝ (V d)),?_⟩
  simp only [Function.comp_apply,map_zero,OpenPartialHomeomorph.univBall_apply_zero]
  change e.symm (a (a.symm (e p))) = p
  rw [a.apply_symm_apply]
  exact e.left_inv (mem_extChartAt_source _)

private theorem localShift (d : ℕ) :
    ∀ᶠ y in 𝓝 (0 : V d), ∃ e : (ℝ × V d) ≃ₜ (ℝ × V d),
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e (1,0) = (1,y) ∧
      (∀ p, (e p).1 = p.1) ∧ (∀ x, e (0,x) = (0,x)) ∧
      ∃ K, IsCompact K ∧ ∀ p ∉ K, e p = p := by
  have nh : {p : ℝ × V d | p.1 ≠ 0} ∈ 𝓝 ((1:ℝ),(0 : V d)) :=
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds one_ne_zero
  obtain ⟨b,hs,hk,hb,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) nh
  obtain ⟨C,hC⟩ := hb.lipschitzWith_of_hasCompactSupport hk (by simp)
  have ht : Continuous (fun y : V d => C * ‖((0:ℝ),y)‖₊) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show C * ‖((0:ℝ),(0 : V d))‖₊ < 1 by simp))] with y hy
  let v := ((0:ℝ),y)
  have hl : LipschitzWith (C * ‖v‖₊) (fun z => b z • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul,
      coe_nnnorm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC.dist_le_mul p q) (norm_nonneg _)
  obtain ⟨e,he,hi,ev⟩ := JointTopology.MovePoints.perturb (hb.smul contDiff_const) hl hy
  refine ⟨e,he,hi,by simp [ev,hx,Prod.mk_add_mk],fun p => by simp [ev],?_,_,hk,?_⟩
  · intro x
    have hz : ((0:ℝ),x) ∉ tsupport b := fun h => hs h rfl
    simp [ev,image_eq_zero_of_notMem_tsupport hz]
  · intro p hp
    simp [ev,image_eq_zero_of_notMem_tsupport hp]

private theorem timedMap {g : ℝ × V d → ℝ × V d} (hg : ContDiff ℝ ∞ g)
    {m} {s : Set (ModelData.Euclidean m)} {f : s → ℝ × V d} {x : s}
    (h : timed (ambient id) s f x) : timed (ambient id) s (g ∘ f) x := by
  obtain ⟨⟨U,ou,hu,a,ha,ea⟩,⟨B,ob,hb,b,hb',eb⟩⟩ := h
  let l := fun z => (a z,b z)
  have hl : ContDiffOn ℝ ∞ (g ∘ l) (U ∩ B) :=
    hg.comp_contDiffOn ((ha.mono inter_subset_left).prodMk (hb'.mono inter_subset_right))
  have el : (fun y : s => l y.val) =ᶠ[𝓝 x] f := by
    filter_upwards [ea,eb] with y h1 h2
    exact Prod.ext h1 h2
  exact ⟨⟨_,ou.inter ob,⟨hu,hb⟩,_,hl.fst,el.fun_comp (Prod.fst ∘ g)⟩,
    ⟨_,ou.inter ob,⟨hu,hb⟩,_,hl.snd,el.fun_comp (Prod.snd ∘ g)⟩⟩

private theorem nearby (hd : 5 ≤ d) (x : L.X) :
    ∀ᶠ y in 𝓝 x, ∃ φ : LevelPath L, φ.act 1 x = y := by
  obtain ⟨c,hc,rfl⟩ := centered (L := L) hd x
  rw [← hc.1.map_nhds_eq]
  apply Filter.eventually_map.mpr
  filter_upwards [localShift d] with y hy
  obtain ⟨e,he,hi,ey,time,start,K,cp,fix⟩ := hy
  let j := Prod.map (id : ℝ → ℝ) c
  have hj : openProduct (timed (ambient id)) (timed (charts L.smooth)) j := by
    refine ⟨IsOpenEmbedding.id.prodMap hc.1,?_⟩
    intro p n s f z _
    exact and_congr_right' (hc.2 _ n s (Prod.snd ∘ f) z rfl)
  have pr : openProduct (timed (ambient id)) (timed (ambient id)) e := by
    refine ⟨e.isOpenEmbedding,?_⟩
    intro p n s f z _
    refine ⟨timedMap he,fun h => ?_⟩
    have r := timedMap hi h
    rwa [show ⇑e.symm ∘ ⇑e ∘ f = f from funext fun t => e.symm_apply_apply _] at r
  let := L.smooth.topologicalManifold.hausdorff
  obtain ⟨w,hw,onJ,off⟩ := extendMotion (JointTopology.ReorderData.Lower.PanelTrace.germs L) hj e pr cp fix
  have init : (fun z => (w (0,z)).2) = id := by
    funext z
    by_cases hz : (0,z) ∈ range j
    · obtain ⟨⟨t,u⟩,h⟩ := hz
      change (t,c u) = (0,z) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact congrArg Prod.snd ((onJ (0,u)).trans (congrArg j (start u)))
    · exact congrArg Prod.snd (off _ hz)
  refine ⟨⟨fun t z => (w (t,z)).2,init,w,?_,hw⟩,congrArg Prod.snd ((onJ (1,0)).trans (congrArg j ey))⟩
  intro p
  refine Prod.ext ?_ rfl
  by_cases hp : p ∈ range j
  · obtain ⟨u,rfl⟩ := hp
    exact (congrArg Prod.fst (onJ u)).trans (time u)
  · rw [off _ hp]

private def inverse (φ : LevelPath L) : LevelPath L where
  act t x := (φ.track.symm (t,x)).2
  zero := by
    funext x
    have h : φ.track (0,x) = (0,x) := by rw [φ.eval,φ.zero]; rfl
    exact congrArg Prod.snd (show φ.track.symm (0,x) = (0,x) from φ.track.symm_apply_eq.mpr h.symm)
  track := φ.track.symm
  eval p := by
    have h := φ.track.apply_symm_apply p
    rw [φ.eval] at h
    have ht := congrArg Prod.fst h
    exact Prod.ext ht rfl
  product := by
    refine ⟨φ.track.symm.isOpenEmbedding,?_⟩
    intro p n s f z _
    have h := φ.product.2 _ n s (φ.track.symm ∘ f) z rfl
    rw [show ⇑φ.track ∘ ⇑φ.track.symm ∘ f = f from funext fun t => φ.track.apply_symm_apply _] at h
    exact h.symm

private theorem undo (φ : LevelPath L) (t : ℝ) (x : L.X) :
    (inverse φ).act t (φ.act t x) = x := by
  change (φ.track.symm (t,φ.act t x)).2 = x
  rw [← show φ.track (t,x) = (t,φ.act t x) from φ.eval _,φ.track.symm_apply_apply]

private theorem redo (φ : LevelPath L) (t : ℝ) (x : L.X) :
    φ.act t ((inverse φ).act t x) = x := by
  have h : φ.track ((inverse φ).track (t,x)) = (t,x) := φ.track.apply_symm_apply _
  rw [(inverse φ).eval,φ.eval] at h
  exact congrArg Prod.snd h

open private JointTopology.ReorderData.Lower.PanelTrace.combine from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace

private theorem orbit (hd : 5 ≤ d) (x : L.X) :
    IsClopen {y | ∃ φ : LevelPath L, φ.act 1 x = y} := by
  constructor
  swap
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨φ,rfl⟩
    filter_upwards [nearby (L := L) hd (φ.act 1 x)] with z hz
    obtain ⟨ψ,hψ⟩ := hz
    exact ⟨JointTopology.ReorderData.Lower.PanelTrace.combine φ ψ,hψ⟩
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [nearby (L := L) hd y] with z hz
    obtain ⟨ψ,hψ⟩ := hz
    rintro ⟨φ,hφ⟩
    exact hy ⟨JointTopology.ReorderData.Lower.PanelTrace.combine φ (inverse ψ),
      show (inverse ψ).act 1 (φ.act 1 x) = y by rw [hφ,← hψ,undo]⟩
private theorem beyond {a : Framing L k q} (R : Replacement a M)
    (z : Rim k q) {U : Set L.X} (o : IsOpen U) (hz : a.a (rim z) ∈ U) :
    ∃ x ∈ U, x ∉ range a.a := by
  let b : SurgeryData.complement a := ⟨a.a (rim z),by
    rintro ⟨p,hp,he⟩
    rw [a.emb.injective he] at hp
    exact (ne_of_lt hp) z.2.property⟩
  obtain ⟨V,ov,hv⟩ := R.kept.isInducing.isOpen_iff.mp
    (o.preimage (continuous_subtype_val (p := fun x => x ∈ SurgeryData.complement a)))
  let I := Ioo (-R.width) R.width
  let t : I := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have h : R.seam (z,t) ∈ V := by
    rw [R.center _ rfl,← (R.meet b (rim z.swap)).mpr ⟨z,rfl,rfl⟩]
    change b ∈ R.keep ⁻¹' V
    rw [hv]
    exact hz
  have op : IsOpen ((fun u : I => R.seam (z,u)) ⁻¹' V) :=
    ov.preimage (R.product.1.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp op t h
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min hε R.pos)
  let u : I := ⟨s,(neg_lt_zero.mpr R.pos).trans hs,(lt_min_iff.mp lt).2⟩
  have mem : R.seam (z,u) ∈ V := sub (show u ∈ Metric.ball t ε by
    change dist s (0 : ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    exact (lt_min_iff.mp lt).1)
  obtain ⟨x,hx⟩ := (R.sides (z,u)).1.mpr hs.le
  refine ⟨x.val,?_,(offFoot R x).mp ?_⟩
  · change x ∈ Subtype.val ⁻¹' U
    rw [← hv]
    exact show R.keep x ∈ V from hx.symm ▸ mem
  · rw [hx]
    exact fun e => hs.not_ge ((R.sides _).2.mp e)

def exterior (ms : List (Mark L Y k q)) : Set L.X :=
  {x | ∀ m ∈ ms, x ∉ range m.1.a}

theorem openExterior (ms : List (Mark L Y k q)) : IsOpen (exterior ms) := by
  have eq : exterior ms = ⋂ m : {m // m ∈ ms}, (range m.val.1.a)ᶜ := by
    ext x
    exact ⟨fun h => mem_iInter.mpr fun m => h _ m.property,
      fun h m hm => mem_iInter.mp h ⟨m,hm⟩⟩
  rw [eq]
  let _ : Finite {m // m ∈ ms} := ms.finite_toSet
  exact isOpen_iInter_of_finite fun m => (closedFoot _).isOpen_compl

private theorem escape (batch : Batch F k q G f ms) (hq : 0 < q)
    {U : Set L.X} (cl : IsClopen U) (ne : U.Nonempty) :
    (U ∩ exterior ms).Nonempty := by
  induction batch with
  | start => exact ⟨ne.choose,ne.choose_spec,by simp [exterior]⟩
  | @add X N H g ls prev Y M G a b step tr apart loc ih =>
    obtain ⟨x,hx,hls⟩ := ih
    have go : ∃ y ∈ U ∩ exterior ls, y ∉ range a.a := by
      by_cases h : x ∈ range a.a
      · obtain ⟨p,rfl⟩ := h
        let w : HandleData.Sphere q := ⟨EuclideanSpace.single ⟨0,hq⟩ 1,by simp⟩
        let z : Rim k q := (p.1,w)
        have : PreconnectedSpace (Disk q) := by
          apply isPreconnected_iff_preconnectedSpace.mp
          change IsPreconnected {y : V q | ‖y‖ ≤ 1}
          simpa only [Metric.closedBall,dist_zero_right] using
            (convex_closedBall (0 : V q) 1).isPreconnected
        have ct : Continuous (fun v : Disk q => a.a (p.1,v)) :=
          a.emb.continuous.comp (continuous_const.prodMk continuous_id)
        have all := (cl.preimage ct).eq_univ ⟨p.2,hx⟩
        obtain ⟨_,_,T,_⟩ := JointTopology.Surgery.trace a
        refine beyond T.step.endMap z (cl.isOpen.inter (openExterior ls)) ⟨?_,?_⟩
        · exact (Set.eq_univ_iff_forall.mp all) (rim z).2
        · exact fun m hm => Set.disjoint_left.mp (apart m hm) (mem_range_self _)
      · exact ⟨x,⟨hx,hls⟩,h⟩
    obtain ⟨y,⟨hy,ho⟩,miss⟩ := go
    refine ⟨y,hy,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact miss
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact ho v hv

private theorem actCont (φ : LevelPath L) :
    Continuous (fun p : ℝ × L.X => φ.act p.1 p.2) := by
  have e : (fun p : ℝ × L.X => φ.act p.1 p.2) = Prod.snd ∘ φ.track := by
    funext p
    rw [Function.comp_apply,φ.eval]
  rw [e]
  exact φ.track.continuous.snd

private theorem actProduct (φ : LevelPath L) :
    openProduct (charts L.smooth) (charts L.smooth) (φ.act 1) := by
  let e : L.X ≃ₜ L.X := {
    toFun := φ.act 1
    invFun := (inverse φ).act 1
    left_inv := undo φ 1
    right_inv := redo φ 1
    continuous_toFun := (actCont φ).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (actCont (inverse φ)).comp (continuous_const.prodMk continuous_id) }
  refine ⟨e.isOpenEmbedding,?_⟩
  intro p n s f x _
  let g := fun y : s => ((1:ℝ),f y)
  have h := φ.product.2 _ n s g x rfl
  rw [show ⇑φ.track ∘ g = (fun y => ((1:ℝ),φ.act 1 (f y))) from funext fun y => φ.eval _] at h
  have one : ambient (id : ℝ → ℝ) s (fun _ => 1) x :=
    ⟨univ,isOpen_univ,trivial,fun _ => 1,contDiffOn_const,EventuallyEq.rfl⟩
  exact ⟨fun hf => (h.mp ⟨one,hf⟩).2,fun hf => (h.mpr ⟨one,hf⟩).2⟩

private def shift (φ : LevelPath L) (a : Framing L k q) : Framing L k q where
  dim := a.dim
  a := (inverse φ).act 1 ∘ a.a
  emb := (actProduct (inverse φ)).1.isEmbedding.comp a.emb
  smooth z n s f x hx := (a.smooth z n s f x hx).trans
    ((actProduct (inverse φ)).2 _ n s (a.a ∘ f) x rfl)

private def move (φ : LevelPath L) (m : Mark L Y k q) : Mark L Y k q :=
  (shift φ m.1,m.2)

private theorem rebase (φ : LevelPath L) (u : W.X ≃ₜ W.X)
    (hu : IsDiffeomorphism W.smooth W.smooth u)
    (face : ∀ x, u (F.map x) = F.map (φ.act 1 x))
    (b : Batch F k q G f ms) :
    Nonempty (Batch F k q G (f ∘ u) (ms.map (move φ))) := by
  induction b with
  | @start Y M G f hf hr =>
    refine ⟨.start G _ (composeDiffeo (W := W) (Y := W) (Z := Y) hu hf) ?_⟩
    rw [hr]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(inverse φ).act 1 x,by simp only [Function.comp_apply,face,redo]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨φ.act 1 x,by simp only [Function.comp_apply,face]⟩
  | @add X N H g ls prev Y M G a b step tr apart loc ih =>
    obtain ⟨p⟩ := ih
    have eq : H.map ∘ b.a = (g ∘ u) ∘ F.map ∘ (shift φ a).a := by
      rw [tr]
      funext x
      simp only [shift,Function.comp_apply,face,redo]
    have sep : ∀ m ∈ ls.map (move φ), Disjoint (range (shift φ a).a) (range m.1.a) := by
      intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      exact Set.disjoint_left.mp (apart v hv) (mem_range_self x)
        ⟨y,(actProduct (inverse φ)).1.injective hy⟩
    have lo : ∀ m ∈ ls.map (move φ), Disjoint (range (step.glue.old ∘ m.2)) step.glue.rounding.zone := by
      intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact loc v hv
    simpa only [List.map_cons,List.map_map,move,Function.comp_def] using
      (Nonempty.intro (Batch.add p (shift φ a) b step eq sep lo))

private theorem moveInj (φ : LevelPath L) : Function.Injective (move (Y := Y) (k := k) (q := q) φ) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have eq : a.a = a'.a := by
    funext z
    exact (actProduct (inverse φ)).1.injective
      (congrArg (fun m : Mark L Y k q => m.1.a z) h)
  have hb := congrArg Prod.snd h
  refine Prod.ext ?_ hb
  cases a
  cases a'
  congr

private theorem extend (C : Cobordism N L) (φ : LevelPath L) :
    ∃ u : C.W.X ≃ₜ C.W.X, IsDiffeomorphism C.W.smooth C.W.smooth u ∧
      (∀ x, u (C.outgoing.map x) = C.outgoing.map (φ.act 1 x)) ∧
      ∀ x, u (C.incoming.map x) = C.incoming.map x := by
  obtain ⟨u,hu,face,away⟩ := extendLevelPath C.outgoing φ
  refine ⟨u,⟨DGlue.smoothOfMatches u.continuous hu.2,u.symm,
    DGlue.smoothOfMatches u.symm.continuous ?_,u.symm_apply_apply,u.apply_symm_apply⟩,face,?_⟩
  · intro y n s f z _
    have h := hu.2 _ n s (u.symm ∘ f) z rfl
    rw [show ⇑u ∘ ⇑u.symm ∘ f = f from funext fun t => u.apply_symm_apply _] at h
    exact h.symm
  · intro x
    apply away _ (C.incoming.incl x).property
    rintro ⟨y,hy⟩
    exact Set.disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext hy⟩

open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence

/-- Move a point out of the closed feet and carry all attaching data back by
the inverse motion. The collar extension changes only the source parametrization. -/
theorem clear : clearType := by
  intro d hd L N C T n k O op ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,⟨φ,rfl⟩,miss⟩ := escape T.upper.handles (by omega)
    (orbit (L := T.middle) hd x) ⟨x,(nearby (L := T.middle) hd x).self_of_nhds⟩
  let U := O ∩ φ.act 1 ⁻¹' exterior T.upper.marks
  refine ⟨U,op.inter ((openExterior _).preimage (actProduct φ).1.continuous),
    ⟨x,hx,miss⟩,inter_subset_left,?_⟩
  obtain ⟨u,hu,face,fix⟩ := extend T.intermediate φ
  obtain ⟨b⟩ := rebase φ u hu face T.upper.handles
  let H : HandleLayer T.intermediate.outgoing C.outgoing 3 (d-2) :=
    ⟨T.upper.dim,T.upper.cut,T.upper.outgoing,T.upper.beforeStrip ∘ u,
      T.upper.marks.map (move φ),b,T.upper.afterStrip,T.upper.extension⟩
  refine ⟨H,?_,?_,?_⟩
  · funext z
    change T.upper.old (u (T.intermediate.incoming.map z)) = _
    rw [fix]
    exact congrFun T.upperBase z
  · intro m hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ h
    exact h.2 v hv ⟨z,(redo φ 1 (v.1.a z)).symm⟩
  have eq : blocks H = (blocks T.upper).map (move φ) := by
    simp only [blocks,H,List.map_map]
    rfl
  let push : {m // m ∈ blocks T.upper} → {m // m ∈ blocks H} :=
    fun m => ⟨move φ m.val,eq.symm ▸ List.mem_map.mpr ⟨m.val,m.property,rfl⟩⟩
  have bij : Function.Bijective push := by
    constructor
    · exact fun _ _ h => Subtype.ext (moveInj φ (congrArg Subtype.val h))
    · intro m
      obtain ⟨v,hv,e⟩ := List.mem_map.mp (eq ▸ m.property : m.val ∈ (blocks T.upper).map (move φ))
      exact ⟨⟨v,hv⟩,Subtype.ext e⟩
  refine ⟨k.trans (Equiv.ofBijective push bij),?_⟩
  intro j
  let a := (k j).val.1
  let core : Surface 2 → T.middle.X :=
    fun z => a.a (LowerFramedMeridians.asSurface.symm z,⟨0,by simp⟩)
  have ct : Continuous core := a.emb.continuous.comp
    (LowerFramedMeridians.asSurface.symm.continuous.prodMk continuous_const)
  refine ⟨⟨fun p => (inverse φ).act p.2.val (core p.1),
    (actCont (inverse φ)).comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (ct.comp continuous_fst))⟩,?_,fun _ => rfl⟩
  intro z
  exact congrFun (inverse φ).zero (core z)

end IndexGeometry.TOP08.UpperFootClearance

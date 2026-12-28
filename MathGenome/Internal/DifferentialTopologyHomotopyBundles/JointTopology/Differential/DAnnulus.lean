import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusSwap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusSphere
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Annulus
open Cap HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u

theorem distinct : distinctType.{u} := by
  intro D C P Q h s
  exact ⟨h,s⟩

/-- Last exit before first arrival. Both endpoints are on the frontier
of the union, so a transversality hypothesis there suffices. -/
theorem cut {X : Type u} [TopologicalSpace X] {L R : Set X}
    (l : IsClosed L) (r : IsClosed R) (sep : Disjoint L R)
    (g : ℝ → X) (cg : Continuous g) (start : g 0 ∈ L) (finish : g 1 ∈ R) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ g a ∈ L ∧ g b ∈ R ∧
      (∀ t ∈ Ioo a b, g t ∉ L ∪ R) ∧ g a ∈ frontier (L ∪ R) ∧ g b ∈ frontier (L ∪ R) := by
  obtain ⟨b,⟨hb,br⟩,first⟩ :=
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right (r.preimage cg)).exists_isLeast
      ⟨1,⟨zero_le_one,le_rfl⟩,finish⟩
  obtain ⟨a,⟨ha,al⟩,last⟩ :=
    ((isCompact_Icc (a := (0:ℝ)) (b := b)).inter_right (l.preimage cg)).exists_isGreatest
      ⟨0,⟨le_rfl,hb.1⟩,start⟩
  have ab := ha.2.lt_of_ne (fun e => Set.disjoint_left.mp sep al (e.symm ▸ br))
  have out : Ioo a b ⊆ g ⁻¹' (L ∪ R)ᶜ := by
    rintro t ⟨at',tb⟩ (tl|tr)
    · exact at'.not_ge (last ⟨⟨ha.1.trans at'.le,tb.le⟩,tl⟩)
    · exact tb.not_ge (first ⟨⟨ha.1.trans at'.le,tb.le.trans hb.2⟩,tr⟩)
  have edge : Icc a b ⊆ g ⁻¹' closure (L ∪ R)ᶜ := by
    rw [← closure_Ioo ab.ne]
    exact closure_minimal (out.trans (preimage_mono subset_closure)) (isClosed_closure.preimage cg)
  rw [frontier_eq_closure_inter_closure]
  exact ⟨a,b,ha.1,ab,hb.2,al,br,fun _ ht => out ht,
    ⟨subset_closure (.inl al),edge ⟨le_rfl,ab.le⟩⟩,
    ⟨subset_closure (.inr br),edge ⟨ab.le,le_rfl⟩⟩⟩

/-- Restrict an extended transverse segment to the portion between the two caps.
The clopen set selects the first disk in the incoming disjoint union. -/
theorem bridgeOfSegment {C : Input.{u} 1} (P : Joined C) (B : Set P.space.Y)
    (U : Set C.N.X) (cu : IsClopen U)
    (g : ℝ → P.space.Y) (cg : Continuous g) (inj : InjOn g (Icc 0 1))
    (start : g 0 ∈ P.space.j '' U) (finish : g 1 ∈ P.space.j '' Uᶜ)
    (sm : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ B ∧ matchesAt (ambient id) (charts P.smooth) g t)
    (tr : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ frontier (range P.space.j) →
      ∃ z : ℝ → Strip C, (z t).2.val = 0 ∧
        g =ᶠ[𝓝 t] P.space.seam ∘ z ∧ deriv (fun s => (z s).2.val) t ≠ 0) :
    Bridge P B := by
  let := C.cn
  let := P.space.hausdorff
  have sep : Disjoint (P.space.j '' U) (P.space.j '' Uᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy (P.space.right.injective e ▸ hx)
  obtain ⟨a,b,ha,ab,hb,⟨x,hx,ex⟩,⟨y,hy,ey⟩,off,fa,fb⟩ :=
    cut (cu.isClosed.isCompact.image P.space.right.continuous).isClosed
      (cu.compl.isClosed.isCompact.image P.space.right.continuous).isClosed sep g cg start finish
  rw [← image_union,union_compl_self,image_univ] at off fa fb
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  refine ⟨g,a,b,ab,?_,fun t ht => sm t (sub ht),off,
    ⟨x,y,ex.symm,ey.symm,fun h => hy (cu.connectedComponent_subset hx h)⟩,?_⟩
  · have hi : Function.Injective (fun t : Icc a b => g t.val) :=
      fun s t e => Subtype.ext (inj (sub s.property) (sub t.property) e)
    exact ((cg.comp continuous_subtype_val).isClosedEmbedding hi).isEmbedding
  · rintro t (rfl|ht)
    · exact tr _ (sub ⟨le_rfl,ab.le⟩) fa
    · rw [mem_singleton_iff] at ht
      subst t
      exact tr _ (sub ⟨ab.le,le_rfl⟩) fb


/-- All possible cut points lie at collar time zero. -/
theorem frontier_seam {C : Input.{u} 1} (P : Joined C) {p : P.space.Y}
    (hp : p ∈ frontier (range P.space.j)) :
    ∃ z : Strip C, (z.2.val : ℝ) = 0 ∧ P.space.seam z = p := by
  let := C.cn
  let := C.cm
  let := P.space.hausdorff
  have cl := (isCompact_range P.space.left.continuous).isClosed
  have cr := (isCompact_range P.space.right.continuous).isClosed
  obtain ⟨y,ey⟩ := (show p ∈ range P.space.j by
    rw [← cr.closure_eq]
    exact hp.1)
  have sub : (range P.space.i)ᶜ ⊆ range P.space.j := by
    intro w hw
    obtain ⟨x|x,rfl⟩ := P.space.quotient.surjective w
    · exact False.elim (hw ⟨x,rfl⟩)
    · exact ⟨x,rfl⟩
  obtain ⟨x,ex⟩ := (show p ∈ range P.space.i by
    by_contra h
    exact hp.2 (interior_maximal sub cl.isOpen_compl h))
  obtain ⟨a,ax,_⟩ := (P.space.meet x y).mp (ex.trans ey.symm)
  let z : Strip C := (a,⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩)
  refine ⟨z,rfl,?_⟩
  rw [P.space.minus z (show (0:ℝ) ≤ 0 from le_rfl)]
  simpa [z,C.L.base,ax] using ex

/-- Select the two disk centers and a clopen separation before gluing. -/
theorem capPoints {C : Input.{u} 1} (P : Joined C) (hc : Disks C.N 2) :
    ∃ (U : Set C.N.X) (x y : C.N.X), IsClopen U ∧ x ∈ U ∧ y ∉ U ∧
      P.space.j x ≠ P.space.j y ∧ x ∉ boundary C.N.smooth ∧ y ∉ boundary C.N.smooth := by
  obtain ⟨d,_,bd⟩ := hc
  let o : Disk 2 := ⟨0,by simp⟩
  let U := (Prod.fst ∘ d.symm) ⁻¹' ({0} : Set (Fin 2))
  have hx : d (0,o) ∈ U := by simp [U]
  have hy : d (1,o) ∉ U := by simp [U]
  refine ⟨U,d (0,o),d (1,o),(isClopen_discrete _).preimage
    (continuous_fst.comp d.symm.continuous),hx,hy,fun h => hy (P.space.right.injective h ▸ hx),?_,?_⟩
  · simp [bd,o]
  · simp [bd,o]

open private removePoint from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints

/-- Move the second center into an arbitrary coordinate neighborhood of
the first, fixing the first, even when there are unrelated components. -/
theorem moveNearIn {X : Type u} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) (hb : IsBoundaryless S)
    (x y : X) (ne : x ≠ y) (V : Set X) (ho : IsOpen V) (cv : IsPreconnected V) (hp : x ∈ V) (same : y ∈ V)
    (W : Set X) (hw : W ∈ 𝓝 x) :
    ∃ f, IsDiffeomorphism S S f ∧ f x = x ∧ f y ∈ W ∧ f y ≠ x ∧ EqOn f id Vᶜ := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨E,_,_⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 x
  obtain ⟨z,⟨⟨hz,hzv⟩,_⟩,diff,_⟩ := MovePoints.offPlane E c hc
    ((interior W ∩ V) ∩ c.source) ((isOpen_interior.inter ho).inter c.open_source)
    inter_subset_right x ⟨⟨mem_interior_iff_mem_nhds.mpr hw,hp⟩,hx⟩ 0 ((c x).val 0)
  have zx : z ≠ x := fun h => diff (by rw [h])
  have pc := removePoint E (by decide) ho cv x
  obtain ⟨f,hf,fy,K,_,sub,fix⟩ := MovePoints.localMotion S hb (V \ {x})
    (ho.sdiff isClosed_singleton) pc y ⟨same,ne.symm⟩ z ⟨hzv,zx⟩
  exact ⟨f,hf,fix x (fun h => (sub h).2 rfl),fy.symm ▸ interior_subset hz,fy.symm ▸ zx,
    fun z hz => fix z (fun h => hz (sub h).1)⟩

/-- Move the second center into an arbitrary coordinate neighborhood of
the first, fixing the first, even when there are unrelated components. -/
theorem moveNear {X : Type u} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) (hb : IsBoundaryless S)
    (x y : X) (ne : x ≠ y) (same : y ∈ connectedComponent x)
    (W : Set X) (hw : W ∈ 𝓝 x) :
    ∃ f, IsDiffeomorphism S S f ∧ f x = x ∧ f y ∈ W ∧ f y ≠ x := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  obtain ⟨f,hf,fx,fy,n,_⟩ := moveNearIn S hb x y ne _ isOpen_connectedComponent
    isPreconnected_connectedComponent mem_connectedComponent same W hw
  exact ⟨f,hf,fx,fy,n⟩

private abbrev PlaneCoord := ModelData.Euclidean 2
private def whole (v : PlaneCoord) : ModelData.ModelSpace 2 .euclidean := ⟨v,trivial⟩

open DGlue in
private theorem chartSegment {X : Type u} [TopologicalSpace X]
    (S : Manifold 2 .euclidean X) (x : X) (O : Set X) (oh : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ≠ x →
      ∃ g : ℝ → X, Continuous g ∧ g 0 = x ∧ g 1 = y ∧ InjOn g (Icc 0 1) ∧ (∀ t, g t ∈ O) ∧
        ∀ t ∈ Icc (0:ℝ) 1, matchesAt (ambient id) (charts S) g t := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  have cw : Continuous whole := continuous_id.subtype_mk _
  let a := (c x).val
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (show whole ⁻¹' (c.target ∩ c.symm ⁻¹' O) ∈ 𝓝 a from
      cw.continuousAt.preimage_mem_nhds (inter_mem (c.open_target.mem_nhds (c.map_source hx))
        ((c.symm.continuousAt (c.map_source hx)).preimage_mem_nhds (by rwa [c.left_inv hx]))))
  have ca : ContinuousAt (fun z => (c z).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  refine ⟨_,inter_mem (c.open_source.mem_nhds hx)
    (ca.preimage_mem_nhds (Metric.ball_mem_nhds a (half_pos hr))),?_⟩
  rintro y ⟨hy,close⟩ ne
  let v := (c y).val - a
  have small : ‖v‖ < r/2 := by
    change dist (c y).val a < r/2 at close
    rwa [dist_eq_norm] at close
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ne (c.injOn hy hx (Subtype.ext (sub_eq_zero.mp (funext h : v = 0))))
  let k := fun t : ℝ => max (-1) (min t 2)
  let L := fun t : ℝ => a + t • v
  have dL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ck : Continuous k := by unfold k; fun_prop
  have both (t) : whole (L (k t)) ∈ c.target ∩ c.symm ⁻¹' O := by
    apply sub
    rw [Metric.mem_ball,dist_eq_norm,show L (k t) - a = k t • v from add_sub_cancel_left _ _,
      norm_smul]
    have b : ‖k t‖ ≤ 2 := by
      rw [Real.norm_eq_abs,abs_le]
      unfold k
      exact ⟨le_trans (by norm_num : (-2:ℝ) ≤ -1) (le_max_left _ _),
        max_le (by norm_num) (min_le_right _ _)⟩
    nlinarith [norm_nonneg v]
  have target (t) := (both t).1
  let g := c.symm ∘ whole ∘ L ∘ k
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (c.symm.continuousAt (target t)).comp (f := whole ∘ L ∘ k) (cw.comp (dL.continuous.comp ck)).continuousAt
  have eg (t) : (c (g t)).val = L (k t) := congrArg Subtype.val (c.right_inv (target t))
  let R := fun w : PlaneCoord => (w i - a i) / v i
  have dR : ContDiff ℝ ∞ R := ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).sub contDiff_const).div_const _
  have inv (t) : R (L t) = t := by simp [R,L,mul_div_cancel_right₀ _ hi]
  have kv (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) : k t = t :=
    (congrArg (max (-1)) (min_eq_left ht.2.le)).trans (max_eq_right ht.1.le)
  have inside : Icc (0:ℝ) 1 ⊆ Ioo (-1:ℝ) 2 :=
    fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩
  refine ⟨g,cg,?_,?_,?_,fun t => (both t).2,?_⟩
  · change c.symm (whole (L (k 0))) = x
    rw [kv 0 (by constructor <;> norm_num),show L 0 = a by simp [L]]
    exact c.left_inv hx
  · change c.symm (whole (L (k 1))) = y
    rw [kv 1 (by constructor <;> norm_num),show L 1 = (c y).val by simp [L,v]]
    exact c.left_inv hy
  · intro s hs t ht eq
    have e := congrArg (fun z => R (c z).val) eq
    rwa [eg,eg,inv,inv,kv s (inside hs),kv t (inside ht)] at e
  · rintro t ht d s f z rfl
    rw [testChart S hc s _ z (c.map_target (target (f z)))]
    constructor
    · rintro ⟨V,o,m,F,D,E⟩
      have cf : ContinuousAt f z :=
        ((D.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr E
      refine ⟨cg.continuousAt.comp cf,V,o,m,L ∘ F,dL.comp_contDiffOn D,?_⟩
      filter_upwards [E,cf.eventually (isOpen_Ioo.eventually_mem (inside ht))] with w ew hw
      exact (congrArg L ew).trans (by change L (f w) = (c (g (f w))).val; rw [eg,kv _ hw])
    · rintro ⟨cgf,V,o,m,F,D,E⟩
      refine ⟨V,o,m,R ∘ F,dR.comp_contDiffOn D,?_⟩
      have ckf : ContinuousAt (k ∘ f) z := by
        have T := dR.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
          ((c.continuousAt (c.map_target (target (f z)))).comp (f := g ∘ f) cgf))
        simpa only [Function.comp_def,eg,inv] using T
      have inn : k (f z) ∈ Ioo (-1:ℝ) 2 := by rw [kv _ (inside ht)]; exact inside ht
      filter_upwards [E,ckf.eventually (isOpen_Ioo.eventually_mem inn)] with w ew hw
      have eq : k (f w) = f w := by
        change k (f w) ∈ Ioo (-1:ℝ) 2 at hw
        simp only [k,mem_Ioo] at hw
        unfold k
        grind
      change F w.val = (c (g (f w))).val at ew
      change R (F w.val) = f w
      rw [ew,eg,inv,eq]

/-- The starting embedded segment in the original surface, before perturbation. -/
theorem segmentIn {X : Type u} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) (hb : IsBoundaryless S)
    (x y : X) (ne : x ≠ y) (O : Set X) (o : IsOpen O) (pc : IsPreconnected O) (hx : x ∈ O) (hy : y ∈ O) :
    ∃ g : ℝ → X, Continuous g ∧ g 0 = x ∧ g 1 = y ∧ InjOn g (Icc 0 1) ∧ (∀ t, g t ∈ O) ∧
      ∀ t ∈ Icc (0:ℝ) 1, matchesAt (ambient id) (charts S) g t := by
  obtain ⟨E,se,es⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨W,hw,near⟩ := chartSegment E x O (o.mem_nhds hx)
  obtain ⟨f,⟨sf,h,sh,l,r⟩,fx,fy,n,fix⟩ := moveNearIn S hb x y ne O o pc hx hy W hw
  obtain ⟨g,cg,gx,gy,inj,inside,sm⟩ := near (f y) fy n
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun z => (sh z).1
  refine ⟨h ∘ g,ch.comp cg,?_,?_,fun _ ha _ hb e => inj ha hb (r.injective e),?_,?_⟩
  · rw [Function.comp_apply,gx,← fx,l x,fx]
  · rw [Function.comp_apply,gy,l y]
  · intro t
    by_contra hbad
    have a : f (h (g t)) = h (g t) := fix hbad
    rw [r (g t)] at a
    exact hbad (show h (g t) ∈ O from a ▸ inside t)
  · intro t ht d s p z eq
    exact (sm t ht d s p z eq).trans
      ((DGlue.diffeoPlots (show IsDiffeomorphism E S id from
        ⟨es,id,se,fun _ => rfl,fun _ => rfl⟩) (g ∘ p) z).trans
        (DGlue.diffeoPlots (show IsDiffeomorphism S S h from ⟨sh,f,sf,r,l⟩) (g ∘ p) z))

/-- The starting embedded segment in the original surface, before perturbation. -/
theorem segment {X : Type u} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) (hb : IsBoundaryless S)
    (x y : X) (ne : x ≠ y) (same : y ∈ connectedComponent x) :
    ∃ g : ℝ → X, Continuous g ∧ g 0 = x ∧ g 1 = y ∧ InjOn g (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, matchesAt (ambient id) (charts S) g t := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  obtain ⟨g,cg,a,b,i,_,m⟩ := segmentIn S hb x y ne _ isOpen_connectedComponent
    isPreconnected_connectedComponent mem_connectedComponent same
  exact ⟨g,cg,a,b,i,m⟩

/-- A smooth initial segment for the same-component case. The fixed
endpoints avoid the entire seam, even for a disconnected ambient surface. -/
theorem initialSegment {C D : Input.{u} 1} (P : Joined C) (Q : Joined D)
    (h : AnnulusReplacement D C P Q)
    (same : ∀ x y, P.space.j y ∈ connectedComponent (P.space.j x)) :
    ∃ (U : Set C.N.X) (g : ℝ → P.space.Y), IsClopen U ∧
      Continuous g ∧ InjOn g (Icc 0 1) ∧
      g 0 ∈ P.space.j '' U ∧ g 1 ∈ P.space.j '' Uᶜ ∧
      g 0 ∉ range P.space.i ∧ g 1 ∉ range P.space.i ∧
      ∀ t ∈ Icc (0:ℝ) 1, matchesAt (ambient id) (charts P.smooth) g t := by
  obtain ⟨U,x,y,cu,hx,hy,ne,ix,iy⟩ := capPoints P h.2.1
  obtain ⟨g,cg,gx,gy,inj,sm⟩ := segment P.smooth P.closed.2 _ _ ne (same x y)
  have off (z) (hz : z ∉ boundary C.N.smooth) : P.space.j z ∉ range P.space.i := by
    rintro ⟨w,e⟩
    obtain ⟨a,_,az⟩ := (P.space.meet w z).mp e
    exact hz (h.1.2 ▸ (show z ∈ range C.G.map from ⟨C.h a,az⟩))
  exact ⟨U,g,cu,cg,inj,⟨x,hx,gx.symm⟩,⟨y,hy,gy.symm⟩,
    gx.symm ▸ off x ix,gy.symm ▸ off y iy,sm⟩

open Cap.Polar

/-- Choose the sign of a smooth circle return map by its derivative at zero.
After removing that sign, it has a degree-one increasing lift. -/
theorem signedReturn (e : U ≃ U) (he : Regular e) (hi : Regular e.symm) :
    ∃ (twist : Bool) (h : ℝ → ℝ), Lift h ∧
      ∀ x, e (point x) = point (if twist then -h x else h x) := by
  obtain ⟨g,sm,nz,eq⟩ := liftRegular e he hi
  have cont := sm.continuous_deriv (by simp)
  rcases lt_or_gt_of_ne (nz 0) with h0|h0
  · have neg (t : ℝ) : deriv g t < 0 := by
      by_contra! bad
      obtain ⟨z,hz⟩ := intermediate_value_univ 0 t cont
        (show (0:ℝ) ∈ Icc (deriv g 0) (deriv g t) from ⟨h0.le,bad⟩)
      exact nz z hz
    let d := e.trans (Equiv.inv U)
    have rev (x : ℝ) : point (-g x) = d (point x) := by
      change _root_.Circle.exp (-g x) = (e (point x))⁻¹
      rw [_root_.Circle.exp_neg,← eq]
    obtain ⟨h,H,E⟩ := positiveLift d (fun t => -g t) sm.neg
      (fun t => by rw [deriv.fun_neg]; exact neg_pos.mpr (neg t)) rev
    refine ⟨true,h,H,fun x => ?_⟩
    change e (point x) = _root_.Circle.exp (-h x)
    rw [_root_.Circle.exp_neg]
    change e (point x) = (point (h x))⁻¹
    rw [E]
    exact (inv_inv _).symm
  · have pos (t : ℝ) : 0 < deriv g t := by
      by_contra! bad
      obtain ⟨z,hz⟩ := intermediate_value_univ t 0 cont
        (show (0:ℝ) ∈ Icc (deriv g t) (deriv g 0) from ⟨bad,h0.le⟩)
      exact nz z hz
    obtain ⟨h,H,E⟩ := positiveLift e g sm pos eq
    exact ⟨false,h,H,fun x => (E x).symm⟩

/-- Smooth change of angular coordinates on a cylinder, with a smooth inverse.
For the identification (x,1) ~ (e x,0), the two constant collar formulas
transform the seam to identity or reflection, including all normal jets. -/
theorem straighten (e : U ≃ U) (he : Regular e) (hi : Regular e.symm) :
    ∃ (twist : Bool) (δ : ℝ) (A B : ℝ → ℝ → ℝ), 0 < δ ∧
      ContDiff ℝ ∞ (Function.uncurry A) ∧ ContDiff ℝ ∞ (Function.uncurry B) ∧
      (∀ t, Lift (A t)) ∧ (∀ t x, B t (x + period) = B t x + period) ∧
      (∀ t x, B t (A t x) = x) ∧ (∀ t x, A t (B t x) = x) ∧
      (∀ t ≤ δ, ∀ x, A t x = x) ∧
      ∀ t ≥ 1 - δ, A t = A 1 ∧
        ∀ x, e (point x) = point (if twist then -A t x else A t x) := by
  obtain ⟨tw,h,H,E⟩ := signedReturn e he hi
  obtain ⟨χ,δ,hδ,small,_,_,one,zero,sm,slices⟩ := collar h H (1/2) (by norm_num)
  let A := fun t => blend h (χ (1-t))
  have pos (t) : Lift (A t) := (slices (1-t)).1
  let F := fun t => Equiv.ofBijective (A t) (bijective (pos t))
  let B := fun t x => (F t).symm x
  have left (t x) : B t (A t x) = x := (F t).symm_apply_apply x
  have right (t x) : A t (B t x) = x := (F t).apply_symm_apply x
  have smooth : ContDiff ℝ ∞ (Function.uncurry A) :=
    sm.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have top (t : ℝ) (ht : 1 - δ ≤ t) : A t = h := by
    funext x
    simp [A,one (1-t) (by linarith),blend]
  refine ⟨tw,δ,A,B,hδ,smooth,inverseSmooth smooth pos left right,pos,?_,left,right,?_,?_⟩
  · intro t x
    apply (bijective (pos t)).1
    rw [right,(pos t).2.2,right]
  · intro t ht x
    simp [A,zero (1-t) (by linarith),blend]
  · intro t ht
    rw [top t ht,top 1 (by linarith)]
    exact ⟨rfl,E⟩


open MeasureTheory in
private theorem regularLevel (f : ℝ → ℝ) {W : Set ℝ} (hw : W ∈ 𝓝 (0:ℝ)) :
    ∃ r ∈ W, ∀ t, DifferentiableAt ℝ f t → f t = r → deriv f t ≠ 0 := by
  let s := {t | HasDerivAt f 0 t}
  have null : volume (f '' s) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro x hx
      have h : HasDerivAt f 0 x := hx
      simpa using h.hasFDerivAt.hasFDerivWithinAt (s := s)
    · intro x _
      change LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
      simp
  by_contra! h
  have sub : W ⊆ f '' s := by
    intro y hy
    obtain ⟨x,dx,e,d⟩ := h y hy
    exact ⟨x,(show HasDerivAt f 0 x from d ▸ dx.hasDerivAt),e⟩
  exact (volume.measure_pos_of_mem_nhds hw).not_ge ((measure_mono sub).trans_eq null)

variable {C : Input.{u} 1}

private abbrev Times (C : Input.{u} 1) := Ioo (-C.L.width) C.R.width

private theorem avoid (P : Joined C) {B : Set P.space.Y} (o : IsOpen B)
    (hx : ∀ z : Strip C, z.2.val = 0 → P.space.seam z ∈ B) :
    ∃ W ∈ 𝓝 (0:ℝ), ∀ z : Strip C, P.space.seam z ∉ B → z.2.val ∉ W := by
  let := P.space.hausdorff
  let := C.A.closed.1
  let Z := Prod.snd '' (P.space.seam ⁻¹' Bᶜ)
  have cl : IsClosed Z := isClosedMap_snd_of_compactSpace _
    (o.isClosed_compl.preimage P.space.patch.continuous)
  have h : (⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩ : Times C) ∉ Z := by
    rintro ⟨z,hz,ez⟩
    have eq : z.2.val = 0 := congrArg Subtype.val ez
    exact hz (hx z eq)
  refine ⟨_,(isOpen_Ioo.isOpenMap_subtype_val _ cl.isOpen_compl).mem_nhds
    ⟨_,h,rfl⟩,?_⟩
  rintro z hz ⟨t,ht,et⟩
  exact ht ⟨z,hz,Subtype.ext et.symm⟩

private theorem timeSmooth (P : Joined C) {g : ℝ → P.space.Y}
    {z : ℝ → Strip C} {t : ℝ}
    (sm : matchesAt (ambient id) (charts P.smooth) g t)
    (eq : g =ᶠ[𝓝 t] P.space.seam ∘ z) :
    DifferentiableAt ℝ (fun r => (z r).2.val) t := by
  let V := (univ : Set (ModelData.Euclidean 1))
  let p : V → ℝ := fun w => w.val 0
  let b : ℝ → V := fun r => ⟨fun _ => r,trivial⟩
  have cp : Continuous p := (continuous_apply _).comp continuous_subtype_val
  have cb : Continuous b := by unfold b; fun_prop
  have hp : ambient id V p (b t) :=
    ⟨univ,isOpen_univ,trivial,fun w => w 0,(contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,
      EventuallyEq.rfl⟩
  have h := (sm 1 V p (b t) rfl).mp hp
  have e : g ∘ p =ᶠ[𝓝 (b t)] P.space.seam ∘ z ∘ p :=
    eq.comp_tendsto (show Tendsto p (𝓝 (b t)) (𝓝 t) from cp.continuousAt)
  have h' : charts P.smooth V (P.space.seam ∘ z ∘ p) (b t) := by
    refine ⟨h.1.congr e,?_⟩
    intro c hc a
    obtain ⟨U,o,m,F,d,k⟩ := h.2 c hc (e.eq_of_nhds.symm ▸ a)
    exact ⟨U,o,m,F,d,k.trans (e.fun_comp _)⟩
  obtain ⟨U,o,m,F,d,k⟩ := ((P.seam.2 _ 1 V (z ∘ p) (b t) rfl).mpr h').2
  have db : ContDiff ℝ ∞ (fun r => (b r).val) := contDiff_pi.mpr fun _ => contDiff_id
  exact (((d.contDiffAt (o.mem_nhds m)).comp t db.contDiffAt).differentiableAt
    (by simp)).congr_of_eventuallyEq (k.symm.comp_tendsto cb.continuousAt)

private theorem sliceMap {K : Set ℝ} (sub : K ⊆ Times C)
    {h : ℝ ≃ₜ ℝ} (fix : ∀ t ∉ K, h t = t) :
    MapsTo h (Times C) (Times C) := by
  intro t ht
  by_contra bad
  exact bad ((h.injective (fix (h t) (fun k => bad (sub k)))).symm ▸ ht)

private def shiftTime (h : ℝ ≃ₜ ℝ) (ht : MapsTo h (Times C) (Times C))
    (z : Strip C) : Strip C :=
  (z.1,⟨h z.2.val,ht z.2.property⟩)

private theorem changeTime [Nonempty (Strip C)] (P : Joined C) (h : ℝ ≃ₜ ℝ)
    (ht : MapsTo h (Times C) (Times C))
    (sm : ContDiff ℝ ∞ h) {K : Set ℝ} (ck : IsCompact K) (sub : K ⊆ Times C)
    (fix : ∀ t ∉ K, h t = t) :
    ∃ F : P.space.Y → P.space.Y, Continuous F ∧
      (∀ z, F (P.space.seam z) = P.space.seam (shiftTime h ht z)) ∧
      (∀ x ∉ range P.space.seam, F x = x) ∧
      (∀ (d : ℕ) (s : Set (ModelData.Euclidean d)) (f : s → P.space.Y) (x : s),
        charts P.smooth s f x → charts P.smooth s (F ∘ f) x) := by
  classical
  let := P.space.hausdorff
  let := C.A.closed.1
  let b := (P.space.patch.toOpenPartialHomeomorph P.space.seam).symm
  let T := shiftTime h ht
  let F := fun y => if y ∈ range P.space.seam then P.space.seam (T (b y)) else y
  have onS (z) : F (P.space.seam z) = P.space.seam (T z) := by
    simp only [F,ite_eq_left (mem_range_self z)]
    rw [show b (P.space.seam z) = z from P.space.patch.toOpenPartialHomeomorph_left_inv _]
  have offS (x) (hx : x ∉ range P.space.seam) : F x = x := ite_eq_right hx
  have near (x) (hx : x ∉ range P.space.seam) : F =ᶠ[𝓝 x] id := by
    have c : IsCompact (Subtype.val ⁻¹' K : Set (Times C)) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact ck
      · rwa [Subtype.range_val]
    have closed := ((isCompact_univ.prod c).image P.space.patch.continuous).isClosed
    filter_upwards [closed.isOpen_compl.eventually_mem
      (show x ∉ P.space.seam '' (univ ×ˢ (Subtype.val ⁻¹' K : Set (Times C))) from
        fun ⟨z,_,e⟩ => hx ⟨z,e⟩)] with y hy
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨z,rfl⟩ := m
      have nz : z.2.val ∉ K := fun hz => hy ⟨z,⟨trivial,hz⟩,rfl⟩
      exact (onS z).trans (congrArg P.space.seam (Prod.ext rfl (Subtype.ext (fix _ nz))))
    exact offS y m
  have eq : F ∘ P.space.seam = P.space.seam ∘ T := funext onS
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,onS,offS,?_⟩
  · intro y
    by_cases m : y ∈ range P.space.seam
    · have cb : ContinuousAt b y := b.continuousAt (by simpa [b] using m)
      have ct : Continuous T := continuous_fst.prodMk
        ((h.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
      have a : (P.space.seam ∘ T) ∘ b =ᶠ[𝓝 y] F := by
        rw [← eq]
        filter_upwards [P.space.patch.isOpen_range.eventually_mem m] with w hw
        exact congrArg F (P.space.patch.toOpenPartialHomeomorph_right_inv _ hw)
      exact ((P.space.patch.continuous.comp ct).continuousAt.comp cb).congr a
    exact continuousAt_id.congr (near y m).symm
  · intro d s f x hf
    by_cases m : f x ∈ range P.space.seam
    · have e : P.space.seam ∘ b ∘ f =ᶠ[𝓝 x] f := by
        filter_upwards [hf.1.eventually (P.space.patch.isOpen_range.eventually_mem m)] with w hw
        exact P.space.patch.toOpenPartialHomeomorph_right_inv _ hw
      have l := (P.seam.2 _ d s (b ∘ f) x rfl).mpr
        ((DGlue.chartsCongr P.smooth e).mpr hf)
      have a := e.fun_comp F
      rw [← Function.comp_assoc,eq] at a
      apply (DGlue.chartsCongr P.smooth a).mp
      apply (P.seam.2 _ d s (T ∘ b ∘ f) x rfl).mp
      refine ⟨l.1,?_⟩
      obtain ⟨V,o,v,G,dg,eg⟩ := l.2
      exact ⟨V,o,v,h ∘ G,sm.comp_contDiffOn dg,eg.fun_comp h⟩
    exact (DGlue.chartsCongr P.smooth ((near _ m).comp_tendsto hf.1)).mpr hf

private theorem fixedOutside (P : Joined C) {B : Set P.space.Y} {K : Set ℝ}
    (away : ∀ z : Strip C, P.space.seam z ∉ B → z.2.val ∉ K)
    {h : ℝ ≃ₜ ℝ} {ht : MapsTo h (Times C) (Times C)}
    (fix : ∀ t ∉ K, h t = t)
    {F : P.space.Y → P.space.Y}
    (onS : ∀ z, F (P.space.seam z) = P.space.seam (shiftTime h ht z))
    (offS : ∀ x ∉ range P.space.seam, F x = x) :
    ∀ x ∉ B, F x = x := by
  intro x hx
  by_cases m : x ∈ range P.space.seam
  · obtain ⟨z,rfl⟩ := m
    exact (onS z).trans (congrArg P.space.seam (Prod.ext rfl
      (Subtype.ext (fix _ (away z hx)))))
  exact offS x m

open private small from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints

/-- Perturb an embedded segment by a diffeomorphism in a prescribed
neighborhood of the seam. The support avoids neighborhoods of both ends.
A regular collar level is moved to zero by the inverse time change. -/
theorem transverseBridge (P : Joined C)
    (U : Set C.N.X) (cu : IsClopen U) (g : ℝ → P.space.Y)
    (cg : Continuous g) (inj : InjOn g (Icc 0 1))
    (start : g 0 ∈ P.space.j '' U) (finish : g 1 ∈ P.space.j '' Uᶜ)
    (lo : g 0 ∉ range P.space.i) (hi : g 1 ∉ range P.space.i)
    (sm : ∀ t ∈ Icc (0:ℝ) 1, matchesAt (ambient id) (charts P.smooth) g t)
    (B : Set P.space.Y) (o : IsOpen B) (caps : range P.space.j ⊆ B)
    (path : MapsTo g (Icc 0 1) B) : Bridge P B := by
  classical
  let := P.space.hausdorff
  by_cases ns : Nonempty (Strip C)
  swap
  · apply bridgeOfSegment P B U cu g cg inj start finish (fun t ht => ⟨path ht,sm t ht⟩)
    intro t _ h
    obtain ⟨z,_⟩ := frontier_seam P h
    exact (ns ⟨z⟩).elim
  let V := B \ {g 0,g 1}
  have ov : IsOpen V := o.sdiff (Set.Finite.isClosed (by simp))
  have sv (z : Strip C) (e : z.2.val = 0) : P.space.seam z ∈ V := by
    have mem : P.space.seam z ∈ range P.space.i := ⟨_,(P.space.minus z e.le).symm⟩
    refine ⟨caps ⟨_,(P.space.plus z e.ge).symm⟩,?_⟩
    rintro (h|h)
    · exact lo (h ▸ mem)
    rw [mem_singleton_iff] at h
    exact hi (h ▸ mem)
  obtain ⟨W,w,away⟩ := avoid P ov sv
  have nh : Times C ∩ W ∈ 𝓝 (0:ℝ) :=
    inter_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr C.L.pos,C.R.pos⟩) w
  let z := (P.space.patch.toOpenPartialHomeomorph P.space.seam).symm ∘ g
  let f := fun t => (z t).2.val
  obtain ⟨r,⟨h,dh,di,hr,K,ck,sub,fix⟩,reg⟩ := regularLevel f (small nh)
  have fi (t) (ht : t ∉ K) : h.symm t = t := h.symm_apply_eq.mpr (fix t ht).symm
  have sk : K ⊆ Times C := sub.trans inter_subset_left
  have ak (a : Strip C) (ha : P.space.seam a ∉ V) : a.2.val ∉ K :=
    fun m => away a ha (sub m).2
  have ht := sliceMap sk fix
  have it := sliceMap sk fi
  obtain ⟨F,cf,fs,fo,fp⟩ := changeTime P h.symm it di ck sk fi
  obtain ⟨G,_,gs,go,gp⟩ := changeTime P h ht dh ck sk fix
  have left : Function.LeftInverse G F := by
    intro y
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨a,rfl⟩ := m
      rw [fs,gs]
      exact congrArg P.space.seam (Prod.ext rfl (Subtype.ext (h.apply_symm_apply _)))
    rw [fo y m,go y m]
  have ff := fixedOutside P ak fi fs fo
  have gf := fixedOutside P ak fix gs go
  apply bridgeOfSegment P B U cu (F ∘ g) (cf.comp cg)
    (fun _ ha _ hb e => inj ha hb (left.injective e))
  · rw [Function.comp_apply,ff _ (fun m => m.2 (by simp))]
    exact start
  · rw [Function.comp_apply,ff _ (fun m => m.2 (by simp))]
    exact finish
  · intro t m
    constructor
    · by_contra bad
      have a := gf (F (g t)) (fun v => bad v.1)
      rw [left (g t)] at a
      exact bad (show F (g t) ∈ B from a ▸ path m)
    intro d s p x ex
    refine (sm t m d s p x ex).trans ⟨fp d s (g ∘ p) x,fun v => ?_⟩
    have q := gp d s ((F ∘ g) ∘ p) x v
    rwa [show G ∘ (F ∘ g) ∘ p = g ∘ p from funext fun y => left _] at q
  · intro t m bd
    obtain ⟨a,zero,e⟩ := frontier_seam P bd
    have x : g t = P.space.seam (shiftTime h ht a) := by
      rw [← gs, e,Function.comp_apply,left (g t)]
    have ev : g =ᶠ[𝓝 t] P.space.seam ∘ z := by
      filter_upwards [cg.continuousAt.eventually
        (P.space.patch.isOpen_range.eventually_mem (show g t ∈ range P.space.seam from ⟨_,x.symm⟩))]
        with _ hy
      exact (P.space.patch.toOpenPartialHomeomorph_right_inv _ hy).symm
    have eq : z t = shiftTime h ht a :=
      P.space.patch.injective (ev.eq_of_nhds.symm.trans x)
    have fr : f t = r := by simp [f,eq,shiftTime,zero,hr]
    have df : DifferentiableAt ℝ f t := timeSmooth P (sm t m) ev
    refine ⟨shiftTime h.symm it ∘ z,?_,?_,?_⟩
    · change h.symm (f t) = 0
      rw [fr,← hr,h.symm_apply_apply]
    · exact (ev.fun_comp F).trans (Eventually.of_forall fun y => fs (z y))
    · have dif := di.differentiable (by simp) (f t)
      have d := (dh.differentiable (by simp) (h.symm (f t))).hasDerivAt.comp (f t) dif.hasDerivAt
      rw [show h ∘ h.symm = id from funext h.apply_symm_apply] at d
      have nz : deriv h.symm (f t) ≠ 0 := by
        intro b
        have a' := d.unique (hasDerivAt_id _)
        rw [b,mul_zero] at a'
        exact zero_ne_one a'
      change deriv (h.symm ∘ f) t ≠ 0
      rw [deriv_comp t dif df]
      exact mul_ne_zero nz (reg t df fr)

/-- A bridge exists in the common component. -/
theorem bridge {D : Input.{u} 1} (P : Joined C) (Q : Joined D)
    (h : AnnulusReplacement D C P Q)
    (same : ∀ x y, P.space.j y ∈ connectedComponent (P.space.j x)) :
    Bridge P univ := by
  obtain ⟨U,g,cu,cg,inj,a,b,l,r,sm⟩ := initialSegment P Q h same
  exact transverseBridge P U cu g cg inj a b l r sm _ isOpen_univ (subset_univ _) (fun _ _ => trivial)

section MappingTorus
variable {X : Type u} [TopologicalSpace X] {k : ModelKind}
    {S : Manifold 2 k X}

def ParamAt (S : Manifold 2 k X) (p : ℝ × ℝ → X) (z : ℝ × ℝ) : Prop :=
  ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z ∈ W ∧
    openProduct (ambient Subtype.val) (charts S) (fun w : W => p w.val)

private theorem pullParam {p q : ℝ × ℝ → X} (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (dh : ContDiff ℝ ∞ H) (di : ContDiff ℝ ∞ H.symm) {z : ℝ × ℝ}
    (hq : ParamAt S q (H z)) (eq : p =ᶠ[𝓝 z] q ∘ H) : ParamAt S p z := by
  obtain ⟨V,o,hz,h⟩ := hq
  obtain ⟨W,sub,op,m⟩ := mem_nhds_iff.mp
    (inter_mem (H.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds hz)) eq)
  let j : W → V := fun w => ⟨H w.val,(sub w.property).1⟩
  have e : (fun w : W => p w.val) = (fun v : V => q v.val) ∘ j :=
    funext fun w => (sub w.property).2
  refine ⟨W,op,m,?_⟩
  rw [e]
  refine ⟨h.1.comp (o.isOpenEmbedding_subtypeVal.of_comp j
    (H.isOpenEmbedding.comp op.isOpenEmbedding_subtypeVal)),?_⟩
  intro w d s f x _
  refine Iff.trans ?_ (h.2 _ d s (j ∘ f) x rfl)
  constructor
  · rintro ⟨A,a,b,F,D,E⟩
    exact ⟨A,a,b,H ∘ F,dh.comp_contDiffOn D,E.fun_comp H⟩
  · rintro ⟨A,a,b,F,D,E⟩
    refine ⟨A,a,b,H.symm ∘ F,di.comp_contDiffOn D,?_⟩
    filter_upwards [E] with y hy
    exact H.symm_apply_eq.mpr hy

def flipAngle (tw : Bool) (n : ℤ) (x : ℝ) : ℝ :=
  if tw = true ∧ Odd n then -x else x

private theorem twice (tw : Bool) (n : ℤ) (x : ℝ) :
    flipAngle tw n (flipAngle tw n x) = x := by
  unfold flipAngle
  split <;> simp

private theorem flipAdd (tw : Bool) (m n : ℤ) (x : ℝ) :
    flipAngle tw (m+n) x = flipAngle tw m (flipAngle tw n x) := by
  unfold flipAngle
  cases tw <;> simp [Int.odd_iff]
  split_ifs <;> first | omega | simp

private theorem flipCongr (tw : Bool) (n : ℤ) {x y : ℝ}
    (e : point x = point y) : point (flipAngle tw n x) = point (flipAngle tw n y) := by
  unfold flipAngle
  split
  · simp only [point,_root_.Circle.exp_neg,e]
  exact e

private def deck (tw : Bool) (n : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (flipAngle tw n x.1,x.2 - n)
  invFun x := (flipAngle tw n x.1,x.2 + n)
  left_inv x := Prod.ext (twice tw n _) (sub_add_cancel _ _)
  right_inv x := Prod.ext (twice tw n _) (add_sub_cancel_right _ _)
  continuous_toFun := by unfold flipAngle; split <;> fun_prop
  continuous_invFun := by unfold flipAngle; split <;> fun_prop

private theorem deckSmooth (tw : Bool) (n : ℤ) :
    ContDiff ℝ ∞ (deck tw n) ∧ ContDiff ℝ ∞ (deck tw n).symm := by
  change ContDiff ℝ ∞ (fun x : ℝ × ℝ => (flipAngle tw n x.1,x.2 - n)) ∧
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => (flipAngle tw n x.1,x.2 + n))
  unfold flipAngle
  split <;> constructor <;> fun_prop

private def reduce (tw : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  (flipAngle tw ⌊x.2⌋ x.1, Int.fract x.2)

omit [TopologicalSpace X] in
private theorem localReduce (tw : Bool) (q : ℝ × ℝ → X)
    (seam : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, q (flipAngle tw 1 x,t+1) = q (x,t))
    (z : ℝ × ℝ) :
    q ∘ reduce tw =ᶠ[𝓝 z] q ∘ deck tw ⌊z.2⌋ := by
  let n := ⌊z.2⌋
  let t := fun w : ℝ × ℝ => w.2 - n
  have ct : Continuous t := continuous_snd.sub continuous_const
  have low : 0 ≤ t z := Int.fract_nonneg _
  have high : t z < 1 := Int.fract_lt_one _
  have aux : ∀ᶠ w in 𝓝 z, t w < 0 → ∀ x, q (flipAngle tw 1 x,t w+1) = q (x,t w) := by
    rcases low.eq_or_lt with e|a
    · have td : Tendsto t (𝓝 z) (𝓝 0) := e.symm ▸ ct.continuousAt
      exact (td.eventually seam).mono fun _ h _ => h
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds a)] with w hw neg
    exact (hw.not_gt neg).elim
  filter_upwards [aux,ct.continuousAt.eventually (gt_mem_nhds high),
    ct.continuousAt.eventually (lt_mem_nhds (show -1 < t z from by linarith))] with w a h l
  change q (flipAngle tw ⌊w.2⌋ w.1,w.2 - (⌊w.2⌋ : ℝ)) = q (flipAngle tw n w.1,t w)
  by_cases b : t w < 0
  · have fl : ⌊w.2⌋ = n + (-1) := by
      rw [Int.floor_eq_iff]; push_cast; unfold t at *; constructor <;> linarith
    have eq : w.2 - ((n + (-1) : ℤ) : ℝ) = t w + 1 := by unfold t; push_cast; ring
    rw [fl,eq,add_comm n (-1),flipAdd]
    have one : flipAngle tw (-1) = flipAngle tw 1 := by
      funext x; norm_num [flipAngle,Int.odd_iff]
    rw [one]
    exact a b _
  have fl : ⌊w.2⌋ = n := by rw [Int.floor_eq_iff]; unfold t at *; constructor <;> linarith
  rw [fl]

/-- Extend a fundamental strip across all integer heights. At integral heights
the negative side uses the reflected seam relation. -/
theorem standardOfStrip (tw : Bool) (q : ℝ × ℝ → X)
    (sur : ∀ y, ∃ x : ℝ × ℝ, x.2 ∈ Ico (0:ℝ) 1 ∧ q x = y)
    (param : ∀ x : ℝ × ℝ, x.2 ∈ Ico (0:ℝ) 1 → ParamAt S q x)
    (fib : ∀ x y : ℝ × ℝ, x.2 ∈ Ico (0:ℝ) 1 → y.2 ∈ Ico (0:ℝ) 1 →
      (q x = q y ↔ x.2 = y.2 ∧ point x.1 = point y.1))
    (seam : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, q (flipAngle tw 1 x,t+1) = q (x,t)) :
    Standard S tw := by
  have ok (t : ℝ) : Int.fract t ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine ⟨q ∘ reduce tw,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx,rfl⟩ := sur y
    exact ⟨x,congrArg q (show reduce tw x = x from Prod.ext
      (by simp [reduce,Int.floor_eq_zero_iff.mpr hx,flipAngle]) (Int.fract_eq_self.mpr hx))⟩
  · intro z
    obtain ⟨d,i⟩ := deckSmooth tw ⌊z.2⌋
    exact pullParam _ d i (param _ (ok z.2)) (localReduce tw q seam z)
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,fib _ _ (ok x.2) (ok y.2)]
    change Int.fract x.2 = Int.fract y.2 ∧
      point (flipAngle tw ⌊x.2⌋ x.1) = point (flipAngle tw ⌊y.2⌋ y.1) ↔ _
    constructor
    · rintro ⟨e,a⟩
      let n := ⌊y.2⌋ - ⌊x.2⌋
      have b := flipCongr tw ⌊y.2⌋ a.symm
      rw [twice,show ⌊y.2⌋ = n + ⌊x.2⌋ from (sub_add_cancel _ _).symm,flipAdd,twice] at b
      obtain ⟨m,hm⟩ := _root_.Circle.exp_eq_exp.mp b
      refine ⟨m,n,?_,hm⟩
      unfold Int.fract at e
      unfold n
      push_cast
      linarith
    · rintro ⟨m,n,e,a⟩
      rw [e,Int.fract_add_intCast,Int.floor_add_intCast,flipAdd]
      exact ⟨rfl,(by
        have h := flipCongr tw n (_root_.Circle.exp_eq_exp.mpr
          (show ∃ m : ℤ, y.1 = flipAngle tw n x.1 + m * period from ⟨m,a⟩))
        rw [twice] at h
        exact flipCongr tw _ h.symm)⟩

private theorem angleCongr {f : ℝ → ℝ} (p : ∀ x, f (x+period) = f x + period)
    {x y : ℝ} (h : point x = point y) : point (f x) = point (f y) := by
  have per : Function.Periodic (fun t => f t - t) period := by
    intro t
    dsimp
    rw [p]
    ring
  obtain ⟨m,hm⟩ := _root_.Circle.exp_eq_exp.mp h
  have e : f (y + m • period) - (y + m • period) = f y - y := per.zsmul m y
  rw [zsmul_eq_mul,← hm] at e
  apply _root_.Circle.exp_eq_exp.mpr
  exact ⟨m,by linarith⟩

/-- A parametrized cylinder whose top is identified to its bottom by a
smooth circle diffeomorphism, with the same relation on a collar, gives a
standard torus or Klein bottle. No orientability assumption is required. -/
theorem standardOfReturn (q : U → ℝ → X) (e : U ≃ U)
    (he : Regular e) (hi : Regular e.symm)
    (sur : ∀ y, ∃ a t, t ∈ Ico (0:ℝ) 1 ∧ q a t = y)
    (param : ∀ x : ℝ × ℝ, x.2 ∈ Ico (0:ℝ) 1 →
      ParamAt S (fun z => q (point z.1) z.2) x)
    (fib : ∀ a b t s, t ∈ Ico (0:ℝ) 1 → s ∈ Ico (0:ℝ) 1 →
      (q a t = q b s ↔ t = s ∧ a = b))
    (seam : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, q a (t+1) = q (e a) t) :
    ∃ twist, Standard S twist := by
  obtain ⟨tw,δ,A,B,pos,da,db,L,p,left,right,bot,top⟩ := straighten e he hi
  have ca : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (A z.2 z.1,z.2)) :=
    (da.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  have cb : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (B z.2 z.1,z.2)) :=
    (db.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun z => (B z.2 z.1,z.2)
    invFun := fun z => (A z.2 z.1,z.2)
    left_inv := fun z => Prod.ext (right _ _) rfl
    right_inv := fun z => Prod.ext (left _ _) rfl
    continuous_toFun := cb.continuous
    continuous_invFun := ca.continuous }
  let Q := fun z : ℝ × ℝ => q (point (B z.2 z.1)) z.2
  refine ⟨tw,standardOfStrip tw Q ?_ ?_ ?_ ?_⟩
  · intro y
    obtain ⟨a,t,m,hy⟩ := sur y
    obtain ⟨x,hx⟩ := _root_.Circle.exp_surjective a
    refine ⟨(A t x,t),m,?_⟩
    change q (point (B t (A t x))) t = y
    rw [left,show point x = a from hx,hy]
  · intro z m
    exact pullParam H cb ca (param (H z) m) EventuallyEq.rfl
  · rintro ⟨x,t⟩ ⟨y,s⟩ ht hs
    change q (point (B t x)) t = q (point (B s y)) s ↔ t = s ∧ point x = point y
    rw [fib _ _ _ _ ht hs]
    constructor
    · rintro ⟨rfl,h⟩
      have k := angleCongr (L t).2.2 h
      rw [right,right] at k
      exact ⟨rfl,k⟩
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,angleCongr (p t) h⟩
  · filter_upwards [seam,lt_mem_nhds (neg_lt_zero.mpr pos),gt_mem_nhds pos] with t glue lo hi
    intro x
    have b : B t x = x := (bot t hi.le _).symm.trans (right t x)
    have a := (top (t+1) (by linarith)).2 (B (t+1) (flipAngle tw 1 x))
    rw [right] at a
    change q (point (B (t+1) (flipAngle tw 1 x))) (t+1) = q (point (B t x)) t
    rw [glue,a,b]
    cases tw <;> norm_num [flipAngle,Int.odd_iff]

end MappingTorus

/-- If the disks are enclosed in a connected open set, the entire
transverse arc may be taken in that same set. -/
theorem bridgeIn {D : Input.{u} 1} (P : Joined C) (Q : Joined D)
    (h : AnnulusReplacement D C P Q) {B : Set P.space.Y} (o : IsOpen B)
    (pc : IsPreconnected B) (caps : range P.space.j ⊆ B) : Bridge P B := by
  obtain ⟨U,x,y,cu,hx,hy,ne,ix,iy⟩ := capPoints P h.2.1
  obtain ⟨g,cg,gx,gy,inj,inside,sm⟩ := segmentIn P.smooth P.closed.2 _ _ ne B o pc
    (caps ⟨x,rfl⟩) (caps ⟨y,rfl⟩)
  have off (z) (hz : z ∉ boundary C.N.smooth) : P.space.j z ∉ range P.space.i := by
    rintro ⟨w,e⟩
    obtain ⟨a,_,az⟩ := (P.space.meet w z).mp e
    exact hz (h.1.2 ▸ (show z ∈ range C.G.map from ⟨C.h a,az⟩))
  exact transverseBridge P U cu g cg inj ⟨x,hx,gx.symm⟩ ⟨y,hy,gy.symm⟩
    (gx.symm ▸ off x ix) (gy.symm ▸ off y iy) sm B o caps (fun t _ => inside t)

/-- The open unit disk maps to a connected dense subset of the interior
of a transported single cap, even when the complement is disconnected. -/
theorem capInterior {E : Input.{u} 1} (A : Joined E) (P : Joined C)
    (disk : Disks E.N 1) {e : A.space.Y → P.space.Y} (de : IsDiffeomorphism A.smooth P.smooth e) :
    IsPreconnected (interior (range (e ∘ A.space.j))) := by
  let := P.space.hausdorff
  let := E.cm
  obtain ⟨d,_,bd⟩ := disk
  obtain ⟨f,g,_,l,r⟩ := de
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun x => (f x).1
  have cl := (isCompact_range (ce.comp A.space.left.continuous)).isClosed
  have cover : (range (e ∘ A.space.i))ᶜ ⊆ range (e ∘ A.space.j) := by
    intro y hy
    obtain ⟨x,rfl⟩ := r.surjective y
    obtain ⟨a|a,rfl⟩ := A.space.quotient.surjective x
    · exact False.elim (hy ⟨a,rfl⟩)
    exact ⟨a,rfl⟩
  let F := fun p : Disk 2 => e (A.space.j (d (0,p)))
  have cf : Continuous F := ce.comp (A.space.right.continuous.comp
    (d.continuous.comp (continuous_const.prodMk continuous_id)))
  let U := {p : Disk 2 | ‖p.val‖ < 1}
  have eq : Subtype.val '' U = Metric.ball (0 : V 2) 1 := by
    ext v
    rw [Metric.mem_ball,dist_zero_right]
    exact ⟨by rintro ⟨p,h,rfl⟩; exact h,fun h => ⟨⟨v,h.le⟩,h,rfl⟩⟩
  have pc : IsPreconnected U := by
    have ind : IsInducing (Subtype.val : Disk 2 → V 2) := IsEmbedding.subtypeVal.isInducing
    rw [← ind.isPreconnected_image,eq]
    exact (convex_ball (0 : V 2) 1).isPreconnected
  apply (pc.image _ cf.continuousOn).subset_closure
  · rintro _ ⟨p,hp,rfl⟩
    apply interior_maximal cover cl.isOpen_compl
    rintro ⟨w,ew⟩
    obtain ⟨a,_,ae⟩ := (A.space.meet w (d (0,p))).mp (l.injective ew)
    have b : d (0,p) ∈ boundary E.N.smooth := ae ▸ (E.G.incl (E.h a)).property
    exact (show ‖p.val‖ < 1 from hp).ne ((bd _ _).mp b)
  · intro y hy
    obtain ⟨x,rfl⟩ := interior_subset hy
    obtain ⟨⟨i,p⟩,rfl⟩ := d.surjective x
    rw [Subsingleton.elim i 0]
    refine image_closure_subset_closure_image cf ⟨p,?_,rfl⟩
    rw [closure_subtype,eq,closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right]
    exact p.property

/-- Assemble the connected-sum certificate from the three glued
surfaces. The arc follows from containment of the original disks. -/
theorem sumOfGluings {D E H J : Input.{u} 1} (P : Joined C) (Q : Joined D)
    (h : AnnulusReplacement D C P Q) (A : Joined E) (T : Joined H) (R : Joined J)
    (fe : Full E) (de : Disks E.N 1) (fh : Full H) (dh : Disks H.N 1)
    (fj : Full J) (jm : J.M = E.M) (jn : J.N = H.M)
    {twist : Bool} (std : Standard T.smooth twist)
    {f : R.space.Y → Q.space.Y} (df : IsDiffeomorphism R.smooth Q.smooth f)
    {e : A.space.Y → P.space.Y} (di : IsDiffeomorphism A.smooth P.smooth e)
    (caps : range P.space.j ⊆ interior (range (e ∘ A.space.j))) :
    SumModel P Q twist :=
  ⟨E,H,J,A,T,R,fe,de,fh,dh,fj,jm,jn,std,⟨f,df⟩,e,di,caps,
    bridgeIn P Q h isOpen_interior (capInterior A P de di) caps⟩

/-- Positive collar times are in the cap interior, and negative times
miss the closed caps. -/
private theorem seamSides (P : Joined C) (z : Strip C) :
    (P.space.seam z ∈ range P.space.j → 0 ≤ z.2.val) ∧
    (0 < z.2.val → P.space.seam z ∉ range P.space.i) := by
  constructor
  · rintro ⟨y,e⟩
    by_contra! neg
    obtain ⟨a,ax,_⟩ := (P.space.meet _ y).mp ((P.space.minus z neg.le).symm.trans e.symm)
    have b := (C.L.inward _).mp (ax ▸ (show C.F.map a ∈ boundary C.M.smooth from
      (C.F.incl a).property))
    exact (neg_pos.mpr neg).ne' b
  · rintro pos ⟨x,e⟩
    obtain ⟨a,_,ay⟩ := (P.space.meet x _).mp (e.trans (P.space.plus z pos.le))
    have b := (C.R.inward _).mp (ay ▸ (show C.G.map (C.h a) ∈ boundary C.N.smooth from
      (C.G.incl _).property))
    exact pos.ne' b

private theorem betweenSides (P : Joined C) {y : P.space.Y}
    (l : y ∈ range P.space.i) (r : y ∈ range P.space.j) :
    y ∈ range P.space.seam := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨w,e⟩ := r
  obtain ⟨a,ax,_⟩ := (P.space.meet x w).mp e.symm
  let z : Strip C := (a,⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩)
  refine ⟨z,?_⟩
  rw [P.space.minus z (show (0:ℝ) ≤ 0 from le_rfl)]
  simp [z,C.L.base,ax]

/-- Push the closed caps a positive distance into themselves. This works
for an arbitrary chosen gluing collar, without radial compatibility. -/
theorem pushCaps (P : Joined C) :
    ∃ F, IsDiffeomorphism P.smooth P.smooth F ∧
      MapsTo F (range P.space.j) (range P.space.i)ᶜ := by
  by_cases n : Nonempty (Strip C)
  swap
  · have sm := DGlue.smoothOfMatches (S := P.smooth) (T := P.smooth) continuous_id
      (fun _ _ _ _ _ _ => Iff.rfl)
    refine ⟨id,⟨sm,id,sm,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro y hy l
    obtain ⟨z,_⟩ := betweenSides P l hy
    exact n ⟨z⟩
  have nh : Times C ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr C.L.pos,C.R.pos⟩
  obtain ⟨r,hr,h,dh,di,eq,K,ck,sub,fix⟩ :=
    Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
      (mem_nhdsWithin_of_mem_nhds (small nh)))
  have pos : 0 < h 0 := eq.symm ▸ (show 0 < r from hr)
  have fi (t) (ht : t ∉ K) : h.symm t = t := h.symm_apply_eq.mpr (fix t ht).symm
  have ht := sliceMap sub fix
  have it := sliceMap sub fi
  obtain ⟨F,cf,fs,fo,fp⟩ := changeTime P h ht dh ck sub fix
  obtain ⟨G,cg,gs,go,gp⟩ := changeTime P h.symm it di ck sub fi
  have left : Function.LeftInverse G F := by
    intro y
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨a,rfl⟩ := m
      rw [fs,gs]
      exact congrArg P.space.seam (Prod.ext rfl (Subtype.ext (h.symm_apply_apply _)))
    rw [fo y m,go y m]
  have right : Function.LeftInverse F G := by
    intro y
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨a,rfl⟩ := m
      rw [gs,fs]
      exact congrArg P.space.seam (Prod.ext rfl (Subtype.ext (h.apply_symm_apply _)))
    rw [go y m,fo y m]
  refine ⟨F,⟨DGlue.smoothOfMatches cf ?_,G,DGlue.smoothOfMatches cg ?_,left,right⟩,?_⟩
  · intro _ d s p x _
    refine ⟨fp d s p x,fun a => ?_⟩
    simpa only [Function.comp_def,left _] using gp d s (F ∘ p) x a
  · intro _ d s p x _
    refine ⟨gp d s p x,fun a => ?_⟩
    simpa only [Function.comp_def,right _] using fp d s (G ∘ p) x a
  · intro y hy
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨z,rfl⟩ := m
      rw [fs]
      apply (seamSides P _).2
      change 0 < h z.2.val
      have nn := (seamSides P z).1 hy
      by_contra! bad
      have hh : h 0 < C.R.width := (ht ⟨neg_lt_zero.mpr C.L.pos,C.R.pos⟩).2
      have top := fix C.R.width (fun k => (sub k).2.false)
      obtain ⟨t,mt,et⟩ := intermediate_value_Icc z.2.property.2.le h.continuous.continuousOn
        (show h 0 ∈ Icc (h z.2.val) (h C.R.width) from
          ⟨bad.trans pos.le,top.symm ▸ hh.le⟩)
      have zero : z.2.val = 0 := le_antisymm (mt.1.trans (h.injective et).le) nn
      rw [zero] at bad
      exact pos.not_ge bad
    · rw [fo y m]
      exact fun l => m (betweenSides P l hy)

section Radial

private def RadiusMotion (x y : ℝ) : Prop :=
  ∃ h : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧ h x = y ∧
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0:ℝ) 1 ∧ ∀ t ∉ K, h t = t

private theorem radiusMotion {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    RadiusMotion x y := by
  apply isPreconnected_Ioo.induction₂ RadiusMotion _ _ _ hx hy
  · intro p hp
    exact (small (isOpen_Ioo.mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  · rintro p q r _ _ _ ⟨h,a,b,c,K,k,s,f⟩ ⟨g,d,e,i,L,l,t,j⟩
    refine ⟨h.trans g,d.comp a,b.comp e,(congrArg g c).trans i,_,k.union l,
      union_subset s t,fun u hu => ?_⟩
    exact (congrArg g (f u (fun m => hu (.inl m)))).trans (j u (fun m => hu (.inr m)))
  · rintro p q _ _ ⟨h,a,b,c,K,k,s,f⟩
    exact ⟨h.symm,b,a,h.symm_apply_eq.mpr c.symm,K,k,s,
      fun u hu => h.symm_apply_eq.mpr (f u hu).symm⟩

private def radial (h : ℝ ≃ₜ ℝ) (v : V 2) := (h ‖v‖ / ‖v‖) • v

private theorem radial_fix {h : ℝ ≃ₜ ℝ} {v : V 2} (hv : h ‖v‖ = ‖v‖) :
    radial h v = v := by
  by_cases zero : v = 0
  · simp [zero,radial]
  rw [radial,hv,div_self (norm_ne_zero_iff.mpr zero),one_smul]

private theorem radial_smooth {h : ℝ ≃ₜ ℝ} (dh : ContDiff ℝ ∞ h)
    (fix : h =ᶠ[𝓝 0] id) : ContDiff ℝ ∞ (radial h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases zero : v = 0
  · subst v
    apply contDiffAt_id.congr_of_eventuallyEq
    have tn : Tendsto (fun x : V 2 => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : V 2))).tendsto
    exact (tn.eventually fix).mono fun _ h => radial_fix h
  have dn : ContDiffAt ℝ ∞ (fun x : V 2 => ‖x‖) v := contDiffAt_id.norm ℝ zero
  exact ((dh.contDiffAt.comp v dn).div dn (norm_ne_zero_iff.mpr zero)).smul contDiffAt_id

private theorem radial_norm (h : ℝ ≃ₜ ℝ) (m : StrictMono h) (a : h 0 = 0) (v : V 2) :
    ‖radial h v‖ = h ‖v‖ := by
  by_cases zero : v = 0
  · simp [zero,radial,a]
  have pos : 0 ≤ h ‖v‖ := a ▸ m.monotone (norm_nonneg v)
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg pos (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr zero)]

private theorem radial_inverse (h : ℝ ≃ₜ ℝ) (m : StrictMono h) (a : h 0 = 0) (v : V 2) :
    radial h.symm (radial h v) = v := by
  by_cases zero : v = 0
  · simp [zero,radial]
  have pos : 0 < h ‖v‖ := a ▸ m (norm_pos_iff.mpr zero)
  have b := norm_ne_zero_iff.mpr zero
  rw [radial,radial_norm h m a,h.symm_apply_apply,radial,smul_smul,
    div_mul_div_cancel₀ pos.ne',div_self b,one_smul]

variable {N : Body.{u} 2}

private def radialSheets (M : Family N 2) (h : ℝ ≃ₜ ℝ) (m : StrictMono h)
    (a : h 0 = 0) (b : h 1 = 1) (x : N.X) : N.X :=
  let p := M.d.symm x
  M.d (p.1,⟨radial h p.2.val,by rw [radial_norm h m a]; exact (m.monotone p.2.property).trans_eq b⟩)

private theorem radialSheets_symm (M : Family N 2) (h : ℝ ≃ₜ ℝ) (m : StrictMono h)
    (a : h 0 = 0) (b : h 1 = 1) (i : StrictMono h.symm) (c : h.symm 0 = 0) (d : h.symm 1 = 1) :
    Function.LeftInverse (radialSheets M h.symm i c d) (radialSheets M h m a b) := by
  intro x
  simp only [radialSheets,Homeomorph.symm_apply_apply]
  rw [← M.d.apply_symm_apply x] -- transport back to the disk
  simp only [Homeomorph.symm_apply_apply]
  exact congrArg M.d (Prod.ext rfl (Subtype.ext (radial_inverse h m a _)))

private theorem radialSheets_plots (M : Family N 2) (h : ℝ ≃ₜ ℝ) (m : StrictMono h)
    (a : h 0 = 0) (b : h 1 = 1) (dh : ContDiff ℝ ∞ h) (fix : h =ᶠ[𝓝 0] id) :
    OnSheets M (radialSheets M h m a b) := by
  intro j
  refine ⟨j,radial h,radial_smooth dh fix,fun z => ⟨⟨radial h z.val,?_⟩,rfl,?_⟩⟩
  · rw [radial_norm h m a]
    exact (m.monotone z.property).trans_eq b
  · simp [radialSheets]

private def radius (M : Family N 2) (x : N.X) := ‖(M.d.symm x).2.val‖

private theorem radiusContinuous (M : Family N 2) : Continuous (radius M) :=
  (continuous_subtype_val.comp M.d.symm.continuous.snd).norm

private theorem radius_bd (M : Family N 2) (x : N.X) :
    x ∈ boundary N.smooth ↔ radius M x = 1 := by
  obtain ⟨⟨i,p⟩,rfl⟩ := M.d.surjective x
  simp only [radius,Homeomorph.symm_apply_apply,M.bd]

private theorem radialDiffeo (M : Family N 2) {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ (f : N.X → N.X) (K : Set ℝ), IsDiffeomorphism N.smooth N.smooth f ∧
      IsCompact K ∧ K ⊆ Ioo (0:ℝ) 1 ∧ (∀ z, radius M z ∉ K → f z = z) ∧
      ∀ z, radius M z ≤ x → radius M (f z) ≤ y := by
  obtain ⟨h,dh,di,e,K,k,s,f⟩ := radiusMotion hx hy
  have nz : (0:ℝ) ∉ K := fun p => (s p).1.false
  have a := f 0 nz
  have b := f 1 (fun p => (s p).2.false)
  have c := h.symm_apply_eq.mpr a.symm
  have d := h.symm_apply_eq.mpr b.symm
  have m : StrictMono h := (h.continuous.strictMono_of_inj h.injective).resolve_right
    (fun neg => by have := neg zero_lt_one; rw [a,b] at this; linarith)
  have i : StrictMono h.symm := by
    intro x y l
    apply m.lt_iff_lt.mp
    simpa using l
  have fix : h =ᶠ[𝓝 0] id := (k.isClosed.isOpen_compl.eventually_mem nz).mono f
  have rev : h.symm =ᶠ[𝓝 0] id := fix.mono fun _ he => h.symm_apply_eq.mpr he.symm
  let F := radialSheets M h m a b
  let G := radialSheets M h.symm i c d
  have L := radialSheets_symm M h m a b i c d
  have R : Function.LeftInverse F G := radialSheets_symm M h.symm i c d m a b
  have pf := radialSheets_plots M h m a b dh fix
  have pg := radialSheets_plots M h.symm i c d di rev
  refine ⟨F,K,⟨sheetSmooth pf pg L,G,sheetSmooth pg pf R,L,R⟩,k,s,?_,?_⟩
  · intro z hz
    refine Eq.trans ?_ (M.d.apply_symm_apply z)
    exact congrArg M.d (Prod.ext rfl (Subtype.ext (radial_fix (f _ hz))))
  · intro z hz
    simp only [F,radialSheets,radius,Homeomorph.symm_apply_apply,radial_norm h m a]
    exact (m.monotone hz).trans_eq e


private theorem compressInside (P : Joined C) (M : Family C.N 2)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ F, IsDiffeomorphism P.smooth P.smooth F ∧
      ∀ z, radius M z ≤ x → ∃ w, F (P.space.j z) = P.space.j w ∧ radius M w ≤ y := by
  obtain ⟨f,K,d,k,s,fix,small⟩ := radialDiffeo M hx hy
  let := C.B.closed.1
  let t₀ : Ico (0:ℝ) C.R.width := ⟨0,le_rfl,C.R.pos⟩
  let B := (radius M ∘ C.R.j) ⁻¹' K
  have cl : IsClosed (Prod.snd '' B) := isClosedMap_snd_of_compactSpace _
    (k.isClosed.preimage ((radiusContinuous M).comp C.R.product.1.continuous))
  have nz : t₀ ∉ Prod.snd '' B := by
    rintro ⟨⟨z,t⟩,mem,et⟩
    change t = t₀ at et
    subst t
    change radius M (C.R.j (z,t₀)) ∈ K at mem
    have a := (radius_bd M _).mp ((C.R.inward (z,t₀)).mpr rfl)
    exact (s mem).2.ne a
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds nz)
  have coll (a : C.A.X) (t : Ico (0:ℝ) C.R.width) (lt : t.val < δ) :
      f (C.R.j (C.h a,t)) = C.R.j (C.h a,t) := by
    apply fix
    have ball : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show t₀.val = 0 from rfl,sub_zero,
        abs_of_nonneg t.property.1]
      exact lt
    exact fun l => sub ball ⟨(C.h a,t),l,rfl⟩
  obtain ⟨F,dF,_,right⟩ := compareJoined (D := C) (h := C.h) (dh := C.diffeo) P P f d δ pos coll
  exact ⟨F,dF,fun z hz => ⟨f z,right z,small z hz⟩⟩

private theorem composeSelf {X : Type u} [TopologicalSpace X] {k : ModelKind}
    {S : Manifold 2 k X} {f g : X → X} (df : IsDiffeomorphism S S f)
    (dg : IsDiffeomorphism S S g) : IsDiffeomorphism S S (g ∘ f) := by
  obtain ⟨a,i,b,l,r⟩ := df
  obtain ⟨c,j,d,m,n⟩ := dg
  have comp := manifoldContDiff_comp (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.val
    S.smoothStructure.val S.smoothStructure.property.1.1
  exact ⟨comp f g a c,i ∘ j,comp j i d b,m.comp l,fun x => by
    simp only [Function.comp_apply,r (j x),n x]⟩

def center (M : Family N 2) (i : Fin 2) := M.d (i,⟨0,by simp⟩)

/-- Compress the full pair of disks into any open neighborhood of their
centers. The first motion pushes the rims past the seam. Only then is
the radial diffeomorphism, fixed near the rim, applied. -/
theorem compressCaps (P : Joined C) (full : Full C) (M : Family C.N 2)
    (W : Set P.space.Y) (o : IsOpen W) (c : ∀ i, P.space.j (center M i) ∈ W) :
    ∃ F, IsDiffeomorphism P.smooth P.smooth F ∧ MapsTo F (range P.space.j) W := by
  let := P.space.hausdorff
  let := C.cn
  obtain ⟨G,dG,away⟩ := pushCaps P
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun x => (dG.1 x).1
  let K := P.space.j ⁻¹' range (G ∘ P.space.j)
  have ck : IsCompact K :=
    ((isCompact_range (cg.comp P.space.right.continuous)).isClosed.preimage
      P.space.right.continuous).isCompact
  have lift (z : C.N.X) : ∃ w ∈ K, G (P.space.j z) = P.space.j w := by
    have e := away (mem_range_self (f := P.space.j) z)
    obtain ⟨w|w,eq⟩ := P.space.quotient.surjective (G (P.space.j z))
    · exact (e ⟨w,eq⟩).elim
    exact ⟨w,⟨z,eq.symm⟩,eq.symm⟩
  obtain ⟨p,hp,_⟩ := lift (center M 0)
  obtain ⟨z,⟨w,ew⟩,maxi⟩ := ck.exists_isMaxOn ⟨p,hp⟩ (radiusContinuous M).continuousOn
  have nz : z ∉ boundary C.N.smooth := by
    rw [← full.2]
    rintro ⟨a,ea⟩
    obtain ⟨_,i,_,_,ri⟩ := C.diffeo
    have im := (P.space.meet (C.F.map (i a)) z).mpr
      ⟨i a,rfl,by rw [ri a,ea]⟩
    exact away (mem_range_self (f := P.space.j) w) ⟨_,im.trans ew.symm⟩
  have lt : radius M z < 1 := (M.d.symm z).2.property.lt_of_ne (mt (radius_bd M z).mpr nz)
  obtain ⟨x,lx,hx⟩ := exists_between lt
  have xp : 0 < x := lt_of_le_of_lt (norm_nonneg _) lx
  let zero : Disk 2 := ⟨0,by simp⟩
  have n (i : Fin 2) : (fun p : Disk 2 => P.space.j (M.d (i,p))) ⁻¹' W ∈ 𝓝 zero :=
    (P.space.right.continuous.comp (M.d.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousAt.preimage_mem_nhds
        (o.mem_nhds (c i))
  obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr n)
  obtain ⟨y,yp,ys⟩ := exists_between (lt_min d zero_lt_one)
  obtain ⟨F,dF,small⟩ := compressInside P M ⟨xp,hx⟩ ⟨yp,(lt_min_iff.mp ys).2⟩
  refine ⟨F ∘ G,composeSelf dG dF,?_⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb,eb⟩ := lift a
  obtain ⟨q,eq,hq⟩ := small b ((maxi hb).trans lx.le)
  rw [Function.comp_apply,eb,eq]
  obtain ⟨⟨i,p⟩,rfl⟩ := M.d.surjective q
  have ball : p ∈ Metric.ball zero δ := by
    rw [Metric.mem_ball,Subtype.dist_eq,show zero.val = 0 from rfl,dist_zero_right]
    simpa [radius] using hq.trans_lt (lt_min_iff.mp ys).1
  exact mem_iInter.mp (sub ball) i
end Radial

section Enclosure

variable {X : Type u} [TopologicalSpace X] {k : ModelKind}
    {S : Manifold 2 k X}

private theorem roundPlots (E : Manifold 2 .euclidean X) (se : IsSmooth S E id)
    (es : IsSmooth E S id) (c : ModelData.ModelChart 2 .euclidean X)
    (hc : c ∈ E.smoothStructure.val) (e : ModelData.Euclidean 2 ≃L[ℝ] V 2)
    (W : Set (V 2)) (p : W → X) (op : IsOpenEmbedding p)
    (mem : ∀ w, p w ∈ c.source) (coor : ∀ w, e (c (p w)).val = w.val) :
    ∀ w, matchesAt (ambient Subtype.val) (charts S) p w := by
  intro _ n s f z _
  have src (y : s) : p (f y) ∈ c.source := mem _
  have eq (y : s) : (c (p (f y))).val = e.symm (f y).val :=
    (e.symm_apply_apply _).symm.trans (congrArg e.symm (coor (f y)))
  have de : IsDiffeomorphism E S id := ⟨es,id,se,fun _ => rfl,fun _ => rfl⟩
  refine Iff.trans ?_ (DGlue.diffeoPlots de (p ∘ f) z)
  refine Iff.trans ?_ (DGlue.testChart E hc s (p ∘ f) z (src z)).symm
  constructor
  · rintro ⟨U,o,v,F,D,A⟩
    have cf : ContinuousAt f z := IsInducing.subtypeVal.continuousAt_iff.mpr
      (((D.contDiffAt (o.mem_nhds v)).continuousAt.comp continuousAt_subtype_val).congr A)
    refine ⟨op.continuous.continuousAt.comp cf,U,o,v,e.symm ∘ F,
      e.symm.contDiff.comp_contDiffOn D,?_⟩
    exact (A.fun_comp e.symm).trans (Eventually.of_forall fun y => (eq y).symm)
  · rintro ⟨_,U,o,v,F,D,A⟩
    refine ⟨U,o,v,e ∘ F,e.contDiff.comp_contDiffOn D,?_⟩
    exact (A.fun_comp e).trans (Eventually.of_forall fun y => coor (f y))

private theorem patchBall {Y : Type} [MetricSpace Y]
    (d : OpenPartialHomeomorph X Y) (x : X) (m : x ∈ d.source) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (d x) r ⊆ d.target ∧
      x ∈ (fun z : d.target => d.symm z.val) '' (Subtype.val ⁻¹' Metric.ball (d x) r) := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (d.open_target.mem_nhds (d.map_source m))
  exact ⟨r,pos,sub,⟨d x,d.map_source m⟩,Metric.mem_ball_self pos,d.left_inv m⟩

private theorem chartBall (S : Manifold 2 k X) (x : X)
    (d : OpenPartialHomeomorph X (V 2)) (m : x ∈ d.source)
    (pl : ∀ w, matchesAt (ambient Subtype.val) (charts S) (fun w : d.target => d.symm w.val) w) :
    ∃ (W : Set (V 2)) (p : W → X) (a : V 2) (r : ℝ), IsOpen W ∧ 0 < r ∧
      Metric.closedBall a r ⊆ W ∧ openProduct (ambient Subtype.val) (charts S) p ∧
      x ∈ p '' (Subtype.val ⁻¹' Metric.ball a r) := by
  obtain ⟨r,pos,sub,hx⟩ := patchBall d x m
  exact ⟨d.target,fun z => d.symm z.val,d x,r,d.open_target,pos,sub,
    ⟨d.symm.isOpenEmbedding_restrict,pl⟩,hx⟩

set_option maxHeartbeats 300000 in
private theorem roundChart (e : ModelData.Euclidean 2 ≃L[ℝ] V 2) (S : Manifold 2 k X) (hb : IsBoundaryless S) (x : X) :
    ∃ (W : Set (V 2)) (p : W → X) (a : V 2) (r : ℝ), IsOpen W ∧ 0 < r ∧
      Metric.closedBall a r ⊆ W ∧ openProduct (ambient Subtype.val) (charts S) p ∧
      x ∈ p '' (Subtype.val ⁻¹' Metric.ball a r) := by
  obtain ⟨E,se,es⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 x
  let d := (MovePoints.chartE c).trans e.toHomeomorph.toOpenPartialHomeomorph
  refine chartBall S x d ⟨⟨hx,trivial⟩,trivial⟩ ?_
  exact roundPlots E se es c hc e d.target _ d.symm.isOpenEmbedding_restrict
    (fun w => (d.map_target w.property).1.1) (fun w => d.right_inv w.property)

private theorem pullChart {W : Set (V 2)} {p : W → X}
    (op : openProduct (ambient Subtype.val) (charts S) p) {F : X → X}
    (df : IsDiffeomorphism S S F) :
    ∃ q : W → X, openProduct (ambient Subtype.val) (charts S) q ∧
      ∀ U : Set W, q '' U = F ⁻¹' (p '' U) := by
  obtain ⟨sf,G,sg,l,r⟩ := df
  let H : X ≃ₜ X := ⟨⟨F,G,l,r⟩,continuous_iff_continuousAt.mpr fun y => (sf y).1,
    continuous_iff_continuousAt.mpr fun y => (sg y).1⟩
  refine ⟨G ∘ p,⟨H.symm.isOpenEmbedding.comp op.1,?_⟩,?_⟩
  · intro z d s f x e
    exact (op.2 z d s f x e).trans (DGlue.diffeoPlots
      (show IsDiffeomorphism S S G from ⟨sg,F,sf,r,l⟩) (p ∘ f) x)
  · intro U
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,(r _).symm⟩
    · rintro ⟨w,hw,e⟩
      exact ⟨w,hw,(congrArg G e).trans (l _)⟩

variable {D : Input.{u} 1}

/-- A round disk in a smooth chart containing both original closed caps
and a transverse joining arc in its interior. The chart extends past the
outer rim. This avoids choosing corners for a regular neighborhood. -/
theorem enclose (P : Joined C) (Q : Joined D) (h : AnnulusReplacement D C P Q)
    (same : ∀ x y, P.space.j y ∈ connectedComponent (P.space.j x)) :
    ∃ (W : Set (V 2)) (p : W → P.space.Y) (a : V 2) (r : ℝ), IsOpen W ∧ 0 < r ∧
      Metric.closedBall a r ⊆ W ∧ openProduct (ambient Subtype.val) (charts P.smooth) p ∧
      let B := p '' (Subtype.val ⁻¹' Metric.ball a r)
      range P.space.j ⊆ B ∧ Bridge P B := by
  obtain ⟨d,plots,bd⟩ := h.2.1
  let M : Family C.N 2 := ⟨d,plots,bd⟩
  let x := P.space.j (center M 0)
  let y := P.space.j (center M 1)
  have ne : x ≠ y := by
    intro e
    have bad : (0:Fin 2) = 1 := congrArg Prod.fst (d.injective (P.space.right.injective e))
    exact zero_ne_one bad
  obtain ⟨W,p,a,r,ow,pos,sub,op,hx⟩ := roundChart (EuclideanSpace.equiv (Fin 2) ℝ).symm P.smooth P.closed.2 x
  let U : Set W := Subtype.val ⁻¹' Metric.ball a r
  have ou : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have pc : IsPreconnected U := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,image_preimage_eq_of_subset]
    · exact (convex_ball a r).isPreconnected
    · rw [Subtype.range_val]
      exact Metric.ball_subset_closedBall.trans sub
  have ob := op.1.isOpenMap U ou
  obtain ⟨f,df,fx,fy,_⟩ := moveNear P.smooth P.closed.2 x y ne (same _ _) _ (ob.mem_nhds hx)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => (df.1 z).1
  have cent (i) : P.space.j (center M i) ∈ f ⁻¹' (p '' U) := by
    fin_cases i
    · change f x ∈ p '' U
      rw [fx]
      exact hx
    · exact fy
  obtain ⟨G,dG,inside⟩ := compressCaps P h.1 M _ (ob.preimage cf) cent
  obtain ⟨q,oq,eq⟩ := pullChart op (composeSelf dG df)
  have caps : range P.space.j ⊆ q '' U := by
    rw [eq]
    exact fun _ hz => inside hz
  exact ⟨W,q,a,r,ow,pos,sub,oq,caps,bridgeIn P Q h (oq.1.isOpenMap U ou)
    (pc.image q oq.1.continuous.continuousOn) caps⟩

end Enclosure

/-- For caps on one component, the replacement is the connected sum
with a torus or a Klein bottle, according to the circle return map. -/
theorem same : sameType.{u} := by
  intro D C P Q h together
  obtain ⟨W,p,a,r,ow,hr,sub,op,caps,_⟩ := enclose P Q h together
  obtain ⟨E,H,J,A,T,R,e,f,fe,de,fh,dh,fj,jm,jn,df,di,inside,
    K,L,S,U,V,Z,rep,fs,dm,dn,⟨g,dg⟩,k,dk⟩ :=
    AnnulusSwap.recut D C P Q h W p a r ow hr sub op caps
  obtain ⟨q,b,reg,inv,sur,param,fib,seam⟩ :=
    AnnulusSphere.replacementPresentation K L S U V Z rep fs dm dn g dg T.smooth k dk
  obtain ⟨twist,std⟩ := standardOfReturn (S := T.smooth) q b reg inv sur param fib seam
  exact ⟨twist,sumOfGluings P Q h A T R fe de fh dh fj jm jn std df di inside⟩

end JointTopology.Annulus

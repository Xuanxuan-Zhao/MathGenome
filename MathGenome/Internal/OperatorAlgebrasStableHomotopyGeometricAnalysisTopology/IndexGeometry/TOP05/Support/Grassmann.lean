import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Grassmann
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWGlue

noncomputable section
open JointTopology JointTopology.Bundles JointTopology.Bundles.Grass
open Frames P202.Cellular P202Specs.Topology Set Topology
namespace IndexGeometry.TOP05.Grassmann
open GrassSpec
universe u
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fixed : GrassSpec.fixed :=
  ⟨Models.models, Schubert.start, compactPlanes, compactOriented⟩

lemma factorStage {A : ℕ → Type} [∀ n, TopologicalSpace (A n)] {B : Type}
    [TopologicalSpace B] (j : ∀ n, A n → B) (e : ∀ n, IsEmbedding (j n))
    (h : ∀ S : Set B, IsCompact S → ∃ n, S ⊆ range (j n)) : Factors.{u} A j := by
  intro Y _ _ f
  obtain ⟨n,hn⟩ := h _ (isCompact_range f.continuous)
  choose g hg using fun y => hn (mem_range_self y)
  have cg : Continuous g := (e n).continuous_iff.mpr (f.continuous.congr fun y => (hg y).symm)
  exact ⟨n,⟨g,cg⟩,hg⟩

theorem reduction : GrassSpec.reduction.{u} := by
  constructor
  · intro L _ r
    obtain ⟨M,_⟩ := Schubert.ordinary L
    exact factorStage _ (fun n => ((M r).stages n).choose_spec.2.2.1) (fun _ => compactPlanes)
  intro r
  cases r with
  | succ r =>
    exact factorStage _ (fun n => ((Schubert.oriented _ (Nat.succ_pos r)).2.2 n).2)
      (fun _ => compactOriented)
  | zero =>
    intro Y _ _ f
    let a : Stiefel ℝ 0 ↑(0 : ℕ) := Schubert.standardFrame ℝ le_rfl
    refine ⟨0,ContinuousMap.const Y (orientedSpan a),fun y => ?_⟩
    obtain ⟨b,hb⟩ := Quotient.exists_rep (f y)
    rw [← hb]
    have he : extend le_top a = b := by
      obtain ⟨l,hl,hp⟩ := b
      apply (Stiefel.mk.injEq ..).mpr
      apply LinearMap.ext
      intro v
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    exact congrArg orientedSpan he

open Models

lemma zeroFrameUnique {s : WithTop ℕ} {K : Type} [RCLike K] {r : ℕ} (hr : r = 0)
    (a b : Stiefel K r s) : a = b := by
  subst r
  cases a
  cases b
  apply (Stiefel.mk.injEq ..).mpr
  apply LinearMap.ext
  intro v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

theorem realization : GrassSpec.realization.{u} := by
  intro Y _ _ _
  constructor
  · intro L _ W m
    by_cases hr : 1 ≤ W.rank
    · exact compact.1 L W hr m
    obtain ⟨N,hN,⟨J⟩⟩ := inclusion_exists m
    refine ⟨N,hN,realize (fullAtlas W m) (fun _ _ h => h) J (standard L _ N) ?_⟩
    exact fun _ _ _ _ _ => congrArg _ (zeroFrameUnique (by omega) _ _)
  intro W m A h
  by_cases hr : 1 ≤ W.rank
  · exact compact.2 W hr m A h
  obtain ⟨N,hN,⟨J⟩⟩ := inclusion_exists m
  have ho : ∀ x a, A x a → ortho W m x a := by
    intro x a ha
    obtain ⟨U,_,hx,b,hb,l,_⟩ := h.1 x
    obtain ⟨g,rfl⟩ := (h.2 x _ (hb ⟨x,hx⟩) a).mp ha
    exact fun v w => (l ⟨x,hx⟩ _ _).trans (g.val.property v w)
  refine ⟨N,hN,realize h.1 ho J (oriented _ N) ?_⟩
  exact fun _ _ _ _ _ => congrArg _ (zeroFrameUnique (by omega) _ _)

lemma boolCW : Nonempty (CWStructure Bool) := by
  let B := Plane ℝ 0 ⊤
  let : Unique B := ((Schubert.start ℝ).1 ⊤).some
  obtain ⟨M,_⟩ := Schubert.ordinary ℝ
  let : CWStructure B := (M 0).cw
  let p : Bool → B := fun _ => default
  let s (b : Bool) : CoveringSheet p univ := {
    chart := {
      toFun := p
      invFun := fun _ => b
      source := {b}
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => rfl
      left_inv' := fun _ h => Eq.symm h
      right_inv' := fun _ _ => Subsingleton.elim _ _
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := continuous_const.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }
    projection := rfl
    target_eq := rfl }
  have hp : Covering p := by
    refine ⟨fun y => ⟨true,Subsingleton.elim _ _⟩,fun y =>
      ⟨univ,trivial,isOpen_univ,range s,?_,?_⟩⟩
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
      exact disjoint_singleton.mpr (fun e => h (congrArg s e))
    · ext b
      exact iff_of_true (mem_iUnion₂.mpr ⟨s b,mem_range_self _,rfl⟩) trivial
  obtain ⟨c,_⟩ := (Homotopy.HCellCover.liftedStructure p hp).2
  exact ⟨c⟩

open Charts Schubert in
theorem zeroLine : GrassSpec.zeroLine := by
  let a := standardFrame ℝ (s := ↑(1 : ℕ)) (r := 1) le_rfl
  let g (b : Bool) := reflectLast (r := 1) le_rfl (!b)
  let f (b : Bool) := orientedSpan (Grass.right a (g b))
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨c,rfl⟩ := oriented_surjective w
    let := ((start ℝ).2 1).some
    obtain ⟨u,rfl⟩ := same_span a c (Subsingleton.elim _ _)
    refine ⟨!(sheet (D u)),same_orientation a _ _ ?_⟩
    simp [g,D_reflect,sign_D]
  have hi : Function.Injective f := by
    intro b c h
    let idx : Index 1 := ⟨Fin.valEmbedding,Iff.rfl⟩
    have t := congrArg (signed idx) h
    change (block idx (Grass.right a (g b))).det = (block idx (Grass.right a (g c))).det at t
    rw [block_right,block_right,Matrix.det_mul,Matrix.det_mul] at t
    have e : (block idx a).det = 1 := by
      rw [Matrix.det_fin_one]
      change a.eval (Pi.single 0 1) 0 = 1
      simp [a,standardFrame]
    change (block idx a).det * D (g b) = (block idx a).det * D (g c) at t
    rw [e] at t
    cases b <;> cases c <;> first | rfl | norm_num [g,D_reflect,signB] at t
  let := (orientedT2 1 le_rfl).1 1
  let j := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := j) continuous_of_discreteTopology,
    fun b => ⟨Grass.right a (g b),rfl,?_⟩⟩
  intro v
  change a.eval ((g b).val v) 0 = _
  change diagSign (r := 1) le_rfl (!b) 0 * v 0 = _
  have l : last (r := 1) le_rfl = 0 := rfl
  cases b <;> simp [diagSign,l,signB]

theorem signedZero : GrassSpec.signedZero.{u} := by
  refine ⟨boolCW,?_⟩
  intro Y _ W hr o
  have mem (x : Y) : x ∈ (PlaneBundle.chart W x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  let f (x : Y) := o.sign x ⟨x,mem x⟩
  have eq (a : Y) (x : (PlaneBundle.chart W a).baseSet) : f x.val = o.sign a x := by
    apply (o.compatible x.val a x.val (mem _) x.property).mpr
    rw [LinearMap.det_eq_one_of_finrank_eq_zero hr]
    exact one_pos
  refine ⟨⟨f,continuous_iff_continuousAt.mpr fun a => ?_⟩,eq⟩
  have c : ContinuousOn f (PlaneBundle.chart W a).baseSet :=
    continuousOn_iff_continuous_domRestrict.mpr ((o.sign a).continuous.congr fun x => (eq a x).symm)
  exact c.continuousAt ((PlaneBundle.chart W a).open_baseSet.mem_nhds (mem a))

open Homotopy SubgroupCover

lemma simpleOfCells {Y : Type} [TopologicalSpace Y] [CWStructure Y]
    (v : Cell Y 0) (unique : ∀ c : Cell Y 0, c = v) (empty : Cell Y 1 → False) :
    SimplyConnectedSpace Y := by
  let z : OpenDisk 0 := ⟨0,by simp⟩
  let p := interiorMap Y 0 v z
  have h := HSphereConn.connectedOfSkeleton p (m := 2) (by decide) (by
    intro n hn
    ext y
    simp only [skeleton,mem_iUnion,openCell,mem_range,mem_singleton_iff]
    constructor
    · rintro ⟨m,hm,c,w,rfl⟩
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl|rfl
      · rw [unique c, Subsingleton.elim w z]
      · exact (empty c).elim
    · rintro rfl
      exact ⟨0,by omega,v,z,rfl⟩)
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨h.2.1 (by decide),fun y g => ?_⟩
  have := h.2.2 0 (by decide) y
  have eq : loopClass g = loopClass (Path.refl y) :=
    (higherPiOneEquiv y).symm.injective (Subsingleton.elim _ _)
  exact Path.Homotopic.Quotient.eq.mp (congrArg pathClass eq)

open Schubert
lemma complexCells {r : ℕ} (M : Model ℂ r) :
    letI := M.cw
    ∃ v : Cell (Plane ℂ r ⊤) 0,
      (∀ c : Cell (Plane ℂ r ⊤) 0, c = v) ∧
      (∀ N, r ≤ N → bounded (M.label ⟨0,v⟩) N) ∧
      (Cell (Plane ℂ r ⊤) 1 → False) := by
  let := M.cw
  let a : Charts.Index r := ⟨Fin.valEmbedding, Iff.rfl⟩
  obtain ⟨⟨n,v⟩,hv⟩ := M.label.surjective a
  have hn := M.dimension n v
  rw [hv] at hn
  have ha (j : Fin r) : a j = j.val := rfl
  simp [dim,ha] at hn
  subst n
  refine ⟨v,?_,?_,?_⟩
  · intro c
    suffices h : M.label ⟨0,c⟩ = a from eq_of_heq (Sigma.mk.inj
      (M.label.injective (h.trans hv.symm))).2
    by_contra h
    have lt : dim ℂ a < dim ℂ (M.label ⟨0,c⟩) := by
      apply dim_drop (fun i => pivot_lower _ i)
      by_contra! he
      apply h
      ext j
      exact le_antisymm (he j) (pivot_lower _ j)
    rw [M.dimension] at lt
    omega
  · rw [hv]
    exact fun _ h j => lt_of_lt_of_le j.isLt h
  · intro c
    have hc := M.dimension 1 c
    rw [dim,Complex.finrank_real_complex] at hc
    omega

lemma complexFinite (r N : ℕ) (hr : r ≤ N) : SimplyConnectedSpace (Plane ℂ r ↑N) := by
  obtain ⟨M,_⟩ := ordinary ℂ
  let := (M r).cw
  obtain ⟨v,hv,hb,he⟩ := complexCells (M r)
  obtain ⟨A,_,hA,_,cw,e,_⟩ := (M r).stages N
  let := cw
  refine simpleOfCells ((e 0).symm ⟨v,(hA 0 v).mpr (hb N hr)⟩) ?_ (fun c => he (e 1 c).val)
  intro c
  apply (e 0).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (hv _)

lemma complexInfinite (r : ℕ) : SimplyConnectedSpace (Plane ℂ r ⊤) := by
  obtain ⟨M,_⟩ := ordinary ℂ
  let := (M r).cw
  obtain ⟨v,hv,_,he⟩ := complexCells (M r)
  exact simpleOfCells v hv he

open scoped unitInterval
lemma simpleUnion {A : ℕ → Type} [∀ n, TopologicalSpace (A n)]
    (U : Union A) (h : Factors.{u} _ U.inc) (s : ∀ n, SimplyConnectedSpace (A n)) :
    SimplyConnectedSpace U.space := by
  have liftRange {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y,U.space)) :
      ∃ n, ∀ y, f y ∈ range (U.inc n) := by
    obtain ⟨n,g,hg⟩ := h (ULift.{u} Y) (f.comp ⟨Homeomorph.ulift,Homeomorph.ulift.continuous⟩)
    exact ⟨n,fun y => ⟨g ⟨y⟩,hg ⟨y⟩⟩⟩
  have hs (n) : IsSimplyConnected (range (U.inc n)) :=
    (U.emb n).toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨?_,?_⟩
  · refine (pathConnectedSpace_iff _).mpr ⟨(hs 0).nonempty.to_type,?_⟩
    intro x y
    obtain ⟨n,hn⟩ := liftRange (⟨fun b : Bool => if b then x else y,
      continuous_of_discreteTopology⟩ : C(Bool,U.space))
    exact ((hs n).isPathConnected.joinedIn x (hn true) y (hn false)).joined
  · intro x p
    obtain ⟨n,hn⟩ := liftRange (⟨p,p.continuous⟩ : C(I,U.space))
    obtain ⟨H,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp (hs n)).2 x p hn
    exact ⟨H⟩

theorem connected : GrassSpec.connected.{u} :=
  ⟨complexFinite,complexInfinite,fun U h => simpleUnion U h.2.2 complexInfinite⟩

section Images
variable {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X]
  {W : JointTopology.VBundle K X} {N : ℕ} (i : Injection W N)

lemma pairContinuous {Z : Type*} [TopologicalSpace Z] {v w : Z → Std K N}
    (hv : Continuous v) (hw : Continuous w) : Continuous fun z => pairing (v z) (w z) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hv).star.mul
    ((continuous_apply j).comp hw)

def inducedMetric : W.Metric where
  inner x v w := pairing (i.i x v) (i.i x w)
  symm x v w := by
    unfold pairing
    rw [star_sum]
    simp only [star_mul,star_star]
  add x u v w := by simp [pairing,mul_add,Finset.sum_add_distrib]
  smul x v c w := by
    simp only [map_smul, pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  pos x v hv := FrameEquivalence.Construction.pairingPos _
    ((map_ne_zero_iff _ (i.inj x)).mpr hv)
  continuous := by
    have h := (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous
    exact pairContinuous (i.cont.comp h.fst) (i.cont.comp h.snd)

/-- In an orthonormal frame the coordinates are pairings with the image columns. This recovers continuity in the bundle from the base and ambient coordinates. -/
lemma reflects {Z : Type u} [TopologicalSpace Z] (t : Z → W.Total)
    (hx : Continuous fun z => (t z).1) (hi : Continuous fun z => i.i (t z).1 (t z).2) :
    Continuous t := by
  apply local_cont
  intro z
  let e := trivializationAt W.F W.E (t z).1
  obtain ⟨b,ho,hb⟩ := gs_chart W e (inducedMetric i)
  let U := {y : Z | (t y).1 ∈ e.baseSet}
  let x (y : U) : e.baseSet := ⟨(t y.val).1,y.property⟩
  have cx : Continuous x := (hx.comp continuous_subtype_val).subtype_mk _
  let v (y : U) := (b (x y)).symm (t y.val).2
  have cv : Continuous v := by
    apply continuous_pi
    intro j
    let a : Std K W.rank := Pi.single j 1
    have c : Continuous (fun y : e.baseSet => (⟨y.val,b y a⟩ : W.Total)) := by
      have h := from_std W e continuous_subtype_val (fun y : e.baseSet => y.property)
        (gl_eval hb (continuous_const (y := a)))
      simpa only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using h
    apply (pairContinuous (i.cont.comp (c.comp cx)) (hi.comp continuous_subtype_val)).congr
    intro y
    have h := ho (x y) a (v y)
    rw [show b (x y) (v y) = (t y.val).2 from LinearEquiv.apply_symm_apply _ _] at h
    refine h.trans ?_
    simp [pairing,a,Pi.single_apply]
  refine ⟨U,e.open_baseSet.preimage hx,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have h := from_std W e (continuous_subtype_val.comp cx) (fun y => (x y).property)
    (gl_eval (hb.comp cx) cv)
  apply h.congr
  intro y
  simp only [Function.comp_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,v]
  rw [LinearEquiv.apply_symm_apply]

lemma graphEmbedding {T : Type} [TopologicalSpace T] (F : W.Total → T)
    (cF : Continuous F) (vec : T → ℕ → K) (cv : Continuous vec)
    (val : ∀ z, vec (F z) = zeroPad (i.i z.1 z.2)) :
    IsEmbedding (fun z : W.Total => (z.1,F z)) := by
  let g (z : W.Total) := (z.1,F z)
  have inj : Function.Injective g := by
    rintro ⟨x,v⟩ ⟨y,w⟩ e
    obtain ⟨rfl,he⟩ := Prod.mk.inj e
    have h := congrArg vec he
    rw [val,val] at h
    have eq : v = w := i.inj x (funext fun j => by simpa using congrFun h j.val)
    rw [eq]
  let d := Equiv.ofInjective g inj
  have c : Continuous d.symm := by
    have h (z : range g) : g (d.symm z) = z.val := congrArg Subtype.val (d.apply_symm_apply z)
    apply reflects i
    · exact continuous_subtype_val.fst.congr fun z => congrArg Prod.fst (h z).symm
    apply continuous_pi
    intro j
    apply ((continuous_apply j.val).comp (cv.comp continuous_subtype_val.snd)).congr
    intro z
    change vec z.val.2 j.val = _
    rw [← h z]
    change vec (F _) _ = _
    rw [val,zeroPad_fin]
  let e : W.Total ≃ₜ range g := { d with
    continuous_toFun := ((FiberBundle.continuous_proj W.F W.E).prodMk cF).subtype_mk _
    continuous_invFun := c }
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

def pushFrame {x : X} (a : Models.Basis W x) (h : ortho W (inducedMetric i) x a) :
    Stiefel K W.rank ↑N where
  eval := zeroPad.comp ((i.i x).comp a.toLinearMap)
  inj := by
    intro u v huv
    apply a.injective
    apply i.inj
    funext j
    change zeroPad (i.i x (a u)) = zeroPad (i.i x (a v)) at huv
    simpa using congrFun huv j.val
  orth := by
    refine ⟨N,le_rfl,fun v j hj => ?_,fun v w => ?_⟩
    · simp [zeroPad,not_lt.mpr hj]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,zeroPad_fin]
    exact h v w

lemma pushContinuous {U : Set X} (a : ∀ y : U, Models.Basis W y.val)
    (h : ∀ y, ortho W (inducedMetric i) y.val (a y))
    (c : ∀ v, Continuous fun y => (⟨y.val,a y v⟩ : W.Total)) :
    Continuous fun y => pushFrame i (a y) (h y) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_pi
  intro l
  by_cases hl : l < N
  · exact (continuous_apply (⟨l,hl⟩ : Fin N)).comp (i.cont.comp (c (Pi.single j 1))) |>.congr
      (fun y => by simp [columns,pushFrame,zeroPad,hl])
  · simp [columns,pushFrame,zeroPad,hl,continuous_const]

lemma classify {A : ∀ x, Models.Basis W x → Prop}
    (atlas : Atlas W (inducedMetric i) A)
    (orth : ∀ x a, A x a → ortho W (inducedMetric i) x a)
    {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    (D : Evaluation K W.rank N B T)
    (agree : ∀ x a b (h : A x a) (k : A x b),
      D.q (pushFrame i a (orth x a h)) = D.q (pushFrame i b (orth x b k))) :
    ∃ (f : C(X,B)) (F : W.Total → T),
      IsEmbedding (fun z : W.Total => (z.1,F z)) ∧
      range (fun z : W.Total => (z.1,F z)) = {p : X × T | D.base p.2 = f p.1} ∧
      (∀ x v, D.vec (F ⟨x,v⟩) = zeroPad (i.i x v)) ∧
      ∀ x, ∃ (a : Models.Basis W x) (h : A x a), D.q (pushFrame i a (orth x a h)) = f x := by
  have avail (x : X) : ∃ a, A x a := by
    obtain ⟨U,_,hx,b,h,_⟩ := atlas x
    exact ⟨_,h ⟨x,hx⟩⟩
  choose a ha using avail
  let s x := pushFrame i (a x) (orth x _ (ha x))
  let f := D.q ∘ s
  let F (p : W.Total) := D.ev (s p.1,(a p.1).symm p.2)
  have val (p : W.Total) : D.vec (F p) = zeroPad (i.i p.1 p.2) := by
    unfold F
    rw [D.value]
    exact congrArg (fun v => zeroPad (i.i p.1 v)) ((a p.1).apply_symm_apply _)
  have cf : Continuous f := by
    apply local_cont
    intro x
    obtain ⟨U,o,hx,b,h,l,c,_⟩ := atlas x
    exact ⟨U,o,hx,(D.cq.comp (pushContinuous i b l c)).congr fun y =>
      agree _ _ _ (h y) (ha _)⟩
  have cF : Continuous F := by
    apply local_cont
    intro z
    obtain ⟨U,o,hz,b,h,l,c,d⟩ := atlas z.1
    have cp : Continuous W.proj := FiberBundle.continuous_proj W.F W.E
    let y (p : W.proj ⁻¹' U) : U := ⟨p.val.1,p.property⟩
    have cy : Continuous y := (cp.comp continuous_subtype_val).subtype_mk _
    refine ⟨_,o.preimage cp,hz,(D.ce.comp
      (((pushContinuous i b l c).comp cy).prodMk d)).congr ?_⟩
    intro p
    change D.ev (pushFrame i (b (y p)) (l _),(b (y p)).symm p.val.2) = F p.val
    apply D.ext
    · exact (D.proj _ _).trans ((agree _ _ _ (h (y p)) (ha _)).trans (D.proj _ _).symm)
    rw [D.value,val]
    exact congrArg (fun v => zeroPad (i.i p.val.1 v)) ((b (y p)).apply_symm_apply _)
  refine ⟨⟨f,cf⟩,F,graphEmbedding i F cF _ D.cv val,?_,fun x v => val ⟨x,v⟩,
    fun x => ⟨a x,ha x,rfl⟩⟩
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact D.proj _ _
  · intro h
    obtain ⟨v,hv⟩ := D.onto (s p.1) p.2 h
    refine ⟨⟨p.1,a p.1 v⟩,Prod.ext rfl (D.ext _ _ ((D.proj _ _).trans (Eq.symm h)) ?_)⟩
    rw [val]
    exact hv

lemma classifyOrdinary : ∃ f, Image i f := by
  obtain ⟨f,F,e,h,v,_⟩ := classify i (fullAtlas W (inducedMetric i))
    (fun _ _ h => h) (standard K _ N) (by
      intro x a b ha hb
      change spanMap _ = spanMap _
      unfold spanMap
      simp only [pushFrame,LinearMap.range_comp,LinearEquiv.range,
        Submodule.map_top])
  exact ⟨f,F,e,h,v⟩
end Images

section Oriented
open Transport Charts PlaneBundle
variable {X : Type u} [TopologicalSpace X] {W : JointTopology.VBundle ℝ X}
  (o : FrameOrientation W)

def asFrame {x : X} (a : Models.Basis W x) := W.standard.toLinearEquiv.trans a

lemma detChange {x : X} (a : Models.Basis W x) (g : isometryGroup ℝ W.rank)
    (e : W.E x ≃ₗ[ℝ] W.F) :
    LinearMap.det ((asFrame (g.val.trans a)).trans e).toLinearMap =
    LinearMap.det ((asFrame a).trans e).toLinearMap * Charts.D g := by
  let L := W.standard.toLinearEquiv
  have eq : ((asFrame (g.val.trans a)).trans e).toLinearMap =
      ((asFrame a).trans e).toLinearMap.comp (L.symm.conj g.val.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change e (a (g.val (L v))) = e (a (L (L.symm (g.val (L v)))))
    rw [LinearEquiv.apply_symm_apply]
  rw [eq,LinearMap.det_comp,Charts.D,matrixOf,LinearMap.det_toMatrix']
  exact congrArg (fun d => LinearMap.det ((asFrame a).trans e).toLinearMap * d) (LinearMap.det_conj g.val.toLinearMap L.symm)

lemma adjustAt (hr : 0 < W.rank) (x : X) (a : Models.Basis W x) :
    ∃ g : isometryGroup ℝ W.rank, Positive o x (asFrame (g.val.trans a)) := by
  let e := (VectorBundle.continuousLinearEquivAt ℝ W.F W.E x).toLinearEquiv
  let d := LinearMap.det ((asFrame a).trans e).toLinearMap
  have hd : d ≠ 0 := det_nonzero _
  let b := o.sign x ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  by_cases h : b = true ↔ 0 < d
  · exact ⟨1,h⟩
  refine ⟨reflectLast hr true,?_⟩
  unfold Positive
  rw [detChange,D_reflect]
  change b = true ↔ 0 < d * (-1)
  rw [mul_neg_one,neg_pos]
  rcases lt_or_gt_of_ne hd with h'|h' <;> simp_all [not_lt.mpr h'.le]

lemma posOpen {U : Set X} (b : ∀ y : U, Models.Basis W y.val)
    (c : ∀ v, Continuous fun y => (⟨y.val,b y v⟩ : W.Total)) :
    IsOpen {y : U | Positive o y.val (asFrame (b y))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let a := y.val
  let V : Set U := Subtype.val ⁻¹' (chart W a).baseSet
  have vo := (chart W a).open_baseSet.preimage (continuous_subtype_val (p := U))
  have vy : y ∈ V := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let m := fun z : V => inChart a z.val.val z.property (asFrame (b z.val))
  let f : V → W.F →L[ℝ] W.F := fun z => (m z).toLinearMap.toContinuousLinearMap
  have cf : Continuous f := by
    apply continuous_clm_apply.mpr
    intro v
    exact ((chart W a).continuousOn.comp_continuous
      ((c (W.standard v)).comp continuous_subtype_val)
      (fun z : V => (chart W a).mem_source.mpr z.property)).snd
  let d := fun z : V => LinearMap.det (m z).toLinearMap
  have cd : Continuous d := ContinuousLinearMap.continuous_det.comp cf
  let s := fun z : V => o.sign a ⟨z.val.val,z.property⟩
  have cs : Continuous s := (o.sign a).continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let R := {z : V | s z = true ↔ 0 < d z}
  have ro : IsOpen R := by
    have eq : R = (s ⁻¹' {true} ∩ {z | 0 < d z}) ∪ (s ⁻¹' {false} ∩ {z | d z < 0}) := by
      ext z
      have h : d z ≠ 0 := det_nonzero _
      simp only [R,mem_ofPred_eq,mem_union,mem_inter_iff,mem_preimage,mem_singleton_iff]
      rcases lt_or_gt_of_ne h with h'|h' <;> cases s z <;> simp [h',not_lt.mpr h'.le]
    rw [eq]
    exact (((isOpen_discrete _).preimage cs).inter (isOpen_lt continuous_const cd)).union
      (((isOpen_discrete _).preimage cs).inter (isOpen_lt cd continuous_const))
  refine Filter.mem_of_superset ((vo.isOpenMap_subtype_val R ro).mem_nhds
    (show y ∈ Subtype.val '' R from ⟨⟨y,vy⟩,(positive_chart o a y.val vy _).mp hy,rfl⟩)) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact (positive_chart o a _ z.property _).mpr hz

def selected (m : W.Metric) (x : X) (a : Models.Basis W x) :=
  ortho W m x a ∧ Positive o x (asFrame a)

lemma selectedAtlas (hr : 0 < W.rank) (m : W.Metric) : Atlas W m (selected o m) := by
  intro x
  obtain ⟨U,hu,hx,b,_,ho,hc,hd⟩ := fullAtlas W m x
  obtain ⟨g,hg⟩ := adjustAt o hr x (b ⟨x,hx⟩)
  let a := fun y : U => g.val.trans (b y)
  have ca (v) : Continuous fun y => (⟨y.val,a y v⟩ : W.Total) := hc (g.val v)
  let S := {y : U | Positive o y.val (asFrame (a y))}
  let V := Subtype.val '' S
  have vo : IsOpen V := hu.isOpenMap_subtype_val _ (posOpen o a ca)
  have vu : V ⊆ U := image_subset_iff.mpr (fun y _ => y.property)
  let j (z : V) : U := ⟨z.val,vu z.property⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have orth (z : V) : ortho W m z.val (a (j z)) :=
    fun v w => (ho (j z) _ _).trans (g.property v w)
  refine ⟨V,vo,⟨⟨x,hx⟩,hg,rfl⟩,fun z => a (j z),fun z => ⟨orth z,?_⟩,
    orth,fun v => (ca v).comp cj,?_⟩
  · obtain ⟨y,h,e⟩ := z.property
    have eq : j z = y := Subtype.ext e.symm
    change Positive o (j z).val (asFrame (a (j z)))
    rw [eq]
    exact h
  · let k (p : {p : W.Total // p.1 ∈ V}) : {p : W.Total // p.1 ∈ U} :=
      ⟨p.val,vu p.property⟩
    have ck : Continuous k := continuous_subtype_val.subtype_mk _
    exact g.val.symm.toContinuousLinearEquiv.continuous.comp (hd.comp ck)

lemma selectedAgree (m : W.Metric) (x : X) (a b : Models.Basis W x)
    (ha : selected o m x a) (hb : selected o m x b) :
    ∃ g : rotationGroup W.rank, g.val.val.trans a = b := by
  let g : isometryGroup ℝ W.rank := ⟨b.trans a.symm,by
    intro v w
    rw [← ha.1]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hb.1 v w⟩
  have he : g.val.trans a = b := by ext v; exact a.apply_symm_apply _
  refine ⟨⟨g,(rotation_iff _).mpr ?_⟩,he⟩
  change Charts.D g = 1
  rcases sq_eq_one_iff.mp (D_sq g) with h|h
  · exact h
  have h1 := ha.2
  have h2 := hb.2
  rw [← he] at h2
  unfold Positive at h1 h2
  rw [detChange,h,mul_neg_one,neg_pos] at h2
  have hn := det_nonzero ((asFrame a).trans
    (VectorBundle.continuousLinearEquivAt ℝ W.F W.E x).toLinearEquiv)
  have eq := h1.symm.trans h2
  exact False.elim (by rcases lt_or_gt_of_ne hn with l|l
                       · exact (not_lt.mpr l.le) (eq.mpr l)
                       · exact (not_lt.mpr l.le) (eq.mp l))

lemma classifyOriented (hr : 0 < W.rank) {N : ℕ} (i : Injection W N) :
    ∃ f, OImage i o f := by
  obtain ⟨f,F,e,h,v,p⟩ := classify i (selectedAtlas o hr (inducedMetric i))
    (fun _ _ h => h.1) (Models.oriented _ N) (by
      intro x a b ha hb
      obtain ⟨g,rfl⟩ := selectedAgree o _ _ _ _ ha hb
      exact Quotient.sound (s := rotationRel W.rank ↑N) ⟨g,rfl⟩)
  refine ⟨f,F,e,h,v,fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := p x
  exact ⟨asFrame a,pushFrame i a ha.1,ha.2,he,fun _ => rfl⟩
end Oriented

theorem images : GrassSpec.images.{u} := by
  intro Y _ N
  exact ⟨fun _ _ _ i => classifyOrdinary i, fun _ hr o i => classifyOriented o hr i⟩

section Rotation
open PlaneBundle Transport
variable {X : Type u} [TopologicalSpace X] {K : Type} [RCLike K]
  {W : JointTopology.VBundle K X} {N : ℕ}

def cylinderBundle (W : JointTopology.VBundle K X) :=
  W.pullback (⟨Prod.snd,continuous_snd⟩ : C(I × X,X))

def cylOrientation {V : JointTopology.VBundle ℝ X} (o : FrameOrientation V) :
    FrameOrientation (cylinderBundle V) where
  sign a := ⟨fun x => o.sign a.2 ⟨x.val.2,x.property⟩,
    (o.sign a.2).continuous.comp (continuous_subtype_val.snd.subtype_mk _)⟩
  compatible a b x ha hb := by
    have h := o.compatible a.2 b.2 x.2 ha hb
    have e : (chart (cylinderBundle V) a).coordChangeL ℝ (chart (cylinderBundle V) b) x =
        (chart V a.2).coordChangeL ℝ (chart V b.2) x.2 := by
      ext v
      exact (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) _ _ ⟨ha,hb⟩ v).trans
        (Bundle.Trivialization.coordChangeL_apply (R := ℝ) (chart V a.2) (chart V b.2) (b := x.2) ⟨ha,hb⟩ v).symm
    rw [e]
    exact h


def blocks : (Std K N × Std K N) →ₗ[K] Std K (N+N) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    funext j
    cases j using Fin.addCases <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Fin.append_left,Fin.append_right]
  map_smul' c p := by
    funext j
    cases j using Fin.addCases <;> simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Fin.append_left,Fin.append_right,RingHom.id_apply]

lemma padLeft (v : Std K N) : zeroPad (blocks (v,0)) = zeroPad v := by
  funext j
  by_cases h : j < N+N
  · let k : Fin (N+N) := ⟨j,h⟩
    have eq (l : Fin (N+N)) : blocks (v,0) l = zeroPad v l.val := by
      cases l using Fin.addCases with
      | left a => simp [blocks,zeroPad,a.isLt]
      | right a => change Fin.append v (0 : Std K N) (Fin.natAdd N a) = _; rw [Fin.append_right]; simp [zeroPad]
    exact (zeroPad_fin _ k).trans (eq k)
  · simp [zeroPad,h,show ¬j < N by omega]

/-- Polynomial two-block comparison. The second block stays injective on the open interval and vanishes at both ends. -/
lemma rotate (i j : Injection W N) :
    ∃ H : Injection (cylinderBundle W) (N+N),
      (∀ x v, zeroPad (H.i (0,x) v) = zeroPad (i.i x v)) ∧
      (∀ x v, zeroPad (H.i (1,x) v) = zeroPad (j.i x v)) := by
  let a (s : I) : K := (↑s.val : K)
  let H (p : I × X) := blocks.comp
    (((1 - a p.1) • i.i p.2 + a p.1 • j.i p.2).prod
    ((a p.1 * (1 - a p.1)) • j.i p.2))
  have hi (p) : Function.Injective (H p) := by
    intro v w h
    have e := (Fin.appendEquiv N N (α := K)).injective
      (a₁ := (((1 - a p.1) • i.i p.2 + a p.1 • j.i p.2) v,
               ((a p.1 * (1 - a p.1)) • j.i p.2) v))
      (a₂ := (((1 - a p.1) • i.i p.2 + a p.1 • j.i p.2) w,
               ((a p.1 * (1 - a p.1)) • j.i p.2) w)) h
    obtain ⟨l,r⟩ := Prod.mk.inj e
    by_cases hz : a p.1 = 0
    · apply i.inj; simpa [hz] using l
    by_cases ho : 1 - a p.1 = 0
    · apply j.inj; simpa [sub_eq_zero.mp ho |>.symm] using l
    exact j.inj p.2 (smul_right_injective _ (mul_ne_zero hz ho) r)
  refine ⟨⟨H,hi,?_⟩,?_,?_⟩
  · let f := (⟨Prod.snd,continuous_snd⟩ : C(I × X,X))
    have c := Operations.lift_cont W f
    have ct : Continuous (fun p : (cylinderBundle W).Total => a p.1.1) :=
      RCLike.continuous_ofReal.comp
        (continuous_subtype_val.comp (Operations.base_cont W f).fst)
    have ci := i.cont.comp c
    have cj := j.cont.comp c
    exact (blocks (K := K) (N := N)).continuous_of_finiteDimensional.comp
      ((((continuous_const.sub ct).smul ci).add (ct.smul cj)).prodMk
        ((ct.mul (continuous_const.sub ct)).smul cj))
  · intro x v
    change zeroPad (H (0,x) v) = _
    simpa [H,a] using padLeft (i.i x v)
  · intro x v
    change zeroPad (H (1,x) v) = _
    simpa [H,a] using padLeft (j.i x v)

lemma imageRange (i : Injection W N) {f} (h : Image i f) (x : X) :
    (f x).space = LinearMap.range (zeroPad.comp (i.i x)) := by
  obtain ⟨F,_,e,v⟩ := h
  ext z
  constructor
  · intro hz
    let w : Tautological K W.rank ↑N := ⟨f x,z,hz⟩
    have hw : (x,w) ∈ range (fun p : W.Total => (p.1,F p)) := e.symm ▸ (by exact rfl)
    obtain ⟨⟨y,u⟩,h⟩ := hw
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact ⟨u,(v y u).symm.trans (congrArg (fun t => t.vector.val) he)⟩
  · rintro ⟨u,rfl⟩
    have hp := mem_range_self (f := fun p : W.Total => (p.1,F p)) (⟨x,u⟩ : W.Total)
    rw [e] at hp
    change (F ⟨x,u⟩).base = f x at hp
    rw [← hp]
    exact (show (F ⟨x,u⟩).vector.val = zeroPad (i.i x u) from v x u) ▸
      (F ⟨x,u⟩).vector.property

lemma atTime {Y : Type} [TopologicalSpace Y] (p : C(I × X,Y))
    (f g : X → Y) (a : ∀ x, p (0,x) = f x) (b : ∀ x, p (1,x) = g x) :
    ∃ F G : C(X,Y), (∀ x, F x = f x) ∧ (∀ x, G x = g x) ∧ F.Homotopic G :=
  ⟨⟨fun x => p (0,x),p.continuous.comp (continuous_const.prodMk continuous_id)⟩,
   ⟨fun x => p (1,x),p.continuous.comp (continuous_const.prodMk continuous_id)⟩,
   a,b,⟨⟨p,fun _ => rfl,fun _ => rfl⟩⟩⟩

lemma ordinaryEnd (i : Injection W N) {f} (h : Image i f)
    (H : Injection (cylinderBundle W) (N+N)) {p} (hp : Image H p)
    (s : I) (hs : ∀ x v, zeroPad (H.i (s,x) v) = zeroPad (i.i x v)) (x : X) :
    p (s,x) = extendPlane (by simp) (f x) := by
  have e : (p (s,x)).space = (f x).space := by
    rw [imageRange H hp,imageRange i h]
    exact congrArg LinearMap.range (LinearMap.ext (hs x))
  cases h1 : p (s,x)
  rw [h1] at e
  exact (Plane.mk.injEq ..).mpr e


variable {V : JointTopology.VBundle ℝ X} (o : FrameOrientation V)

lemma selectedRep (i : Injection V N) (x : X) (w : Oriented V.rank ↑N)
    (a : V.F ≃ₗ[ℝ] V.E x) (b : Stiefel ℝ V.rank ↑N)
    (ha : Positive o x a) (hb : orientedSpan b = w)
    (he : ∀ v, b.eval (V.standard v) = zeroPad (i.i x (a v))) :
    ∃ (d : Models.Basis V x) (h : selected o (inducedMetric i) x d),
      orientedSpan (pushFrame i d h.1) = w := by
  let d := V.standard.symm.toLinearEquiv.trans a
  have ev (v) : b.eval v = zeroPad (i.i x (d v)) := by
    simpa [d] using he (V.standard.symm v)
  have eq (v) : clip N (b.eval v) = Charts.eu (i.i x (d v)) := by
    rw [ev]
    apply congrArg Charts.eu
    exact funext fun j => zeroPad_fin _ j
  have h : selected o (inducedMetric i) x d := by
    constructor
    · intro v w
      have e := finite_inner b v w
      rw [eq,eq,Charts.eu_pair] at e
      exact e
    · have t : asFrame d = a := by ext v; simp [asFrame,d]
      rw [t]
      exact ha
  refine ⟨d,h,?_⟩
  have t : b = pushFrame i d h.1 := by
    cases b
    exact (Stiefel.mk.injEq ..).mpr (LinearMap.ext ev)
  exact (congrArg orientedSpan t.symm).trans hb

lemma orientedEnd (i : Injection V N) {f} (h : OImage i o f)
    (H : Injection (cylinderBundle V) (N+N)) {p} (hp : OImage H (cylOrientation o) p)
    (s : I) (hs : ∀ x v, zeroPad (H.i (s,x) v) = zeroPad (i.i x v)) (x : X) :
    p (s,x) = extendOriented (by simp) (f x) := by
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨_,_,_,_,hp⟩ := hp
  obtain ⟨a,b,ha,hb,he⟩ := h x
  obtain ⟨d,c,hd,hc,hv⟩ := hp (s,x)
  obtain ⟨u,hu,eu⟩ := selectedRep (cylOrientation o) H (s,x) _ d c hd hc hv
  obtain ⟨v,hv,ev⟩ := selectedRep (cylOrientation o) H (s,x)
    (extendOriented (by simp) (f x)) a (extend (by simp) b) ha
    (congrArg (extendOriented (by simp)) hb) (fun w => (he w).trans (hs x _).symm)
  obtain ⟨g,rfl⟩ := selectedAgree _ _ _ _ _ hu hv
  exact eu.symm.trans ((Quotient.sound (s := rotationRel V.rank ↑(N+N)) ⟨g,rfl⟩).trans ev)

theorem independence : GrassSpec.independence.{u} := by
  intro Y _ n
  constructor
  · intro L _ E i j f g hf hg
    obtain ⟨H,h0,h1⟩ := rotate i j
    obtain ⟨p,hp⟩ := classifyOrdinary H
    exact atTime p _ _ (ordinaryEnd i hf H hp 0 h0) (ordinaryEnd j hg H hp 1 h1)
  intro E o i j f g hf hg
  by_cases hr : 0 < E.rank
  · obtain ⟨H,h0,h1⟩ := rotate i j
    obtain ⟨p,hp⟩ := classifyOriented (cylOrientation o) hr H
    exact atTime p _ _ (orientedEnd o i hf H hp 0 h0) (orientedEnd o j hg H hp 1 h1)
  let a : Stiefel ℝ E.rank ↑(n+n) := standardFrame ℝ (by simp [show E.rank = 0 by omega])
  have e (w : Oriented E.rank ↑n) : orientedSpan a = extendOriented (by simp) w := by
    obtain ⟨b,rfl⟩ := Charts.oriented_surjective w
    exact congrArg orientedSpan (zeroFrameUnique (by omega) a (extend _ b))
  exact atTime (ContinuousMap.const _ (orientedSpan a)) _ _ (fun x => e (f x)) (fun x => e (g x))
end Rotation
namespace Unitary
open Charts Stages P202.Topology Homotopy C1_8.Spec C1_4.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
abbrev U (n : ℕ) := ↥(isometryGroup ℂ n)
abbrev Full (n : ℕ) := Stages.V ℂ n n
def std (n : ℕ) : Stiefel ℂ n ↑n := Schubert.standardFrame ℂ le_rfl

def orbit (g : U n) : Stiefel ℂ n ↑n := Grass.right (std n) g

lemma entry (g : U n) (i j : Fin n) : columns (orbit g) j i.val = matrixOf g i j := by
  change (if h : i.val < n then g.val (Pi.single j 1) ⟨_,h⟩ else 0) = _
  rw [dite_eq_left i.isLt]
  rfl

lemma orbitHomeo (n : ℕ) :
    ∃ e : U n ≃ₜ Full n, ∀ g j i, (e g).val j i = matrixOf g i j := by
  have co : Continuous (orbit (n := n)) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    by_cases h : k < n
    · exact ((continuous_apply j).comp ((continuous_apply (⟨k,h⟩ : Fin n)).comp
        matrix_embedding.continuous)).congr fun g => (entry g ⟨k,h⟩ j).symm
    · simp [orbit,columns,Grass.right,std,Schubert.standardFrame,h,continuous_const]
  have emb : IsEmbedding (orbit (n := n)) := by
    let f (a : Stiefel ℂ n ↑n) := Matrix.of fun i j : Fin n => columns a j i.val
    have cf : Continuous f := continuous_matrix fun i j =>
      (continuous_apply i.val).comp ((continuous_apply j).comp (show Continuous (columns : Stiefel ℂ n ↑n → _) from continuous_induced_dom))
    refine IsEmbedding.of_comp co cf ?_
    rw [show f ∘ orbit = matrixOf (K := ℂ) (r := n) from
      funext fun g => Matrix.ext fun i j => entry g i j]
    exact matrix_embedding
  have sur : Function.Surjective (orbit (n := n)) := by
    intro a
    let := ((Schubert.start ℂ).2 n).some
    exact same_span (std n) a (Subsingleton.elim _ _)
  obtain ⟨e,h⟩ := prove_comparison ℂ n n
  let d := emb.toHomeomorphOfSurjective sur
  exact ⟨d.trans e,fun g j i => (h _ j i).trans (entry g i j)⟩

lemma unitsCont {Y : Type} [TopologicalSpace Y] {f : Y → ℂˣ}
    (h : Continuous fun y => (f y : ℂ)) : Continuous f := by
  refine Units.continuous_iff.mpr ⟨h,?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ fun y => (f y).ne_zero

def detMap (n : ℕ) : PointedMap (U n) ℂˣ 1 1 where
  map := ⟨fun g => LinearEquiv.det g.val,unitsCont (by
    simp_rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix']
    exact matrix_embedding.continuous.matrix_det)⟩
  point := map_one (LinearEquiv.det (R := ℂ) (M := Std ℂ n))

def phase (z : ℂˣ) := (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
lemma phaseNorm (z : ℂˣ) : ‖phase z‖ = 1 := by
  simp [phase]
lemma phaseCont : Continuous phase := Units.continuous_val.div₀
  (Complex.continuous_ofReal.comp Units.continuous_val.norm) (fun z => by simp)
def coeff (n : ℕ) (z : ℂˣ) (j : Fin (n+1)) := if j = Fin.last n then phase z else 1

def diag (n : ℕ) (z : ℂˣ) : U (n+1) := by
  let d := coeff n z
  have hd (j) : star (d j) * d j = 1 := by
    simp only [d,coeff]
    split
    · rw [Complex.star_def,Complex.conj_mul',phaseNorm]; simp
    · simp
  let f : Std ℂ (n+1) →ₗ[ℂ] Std ℂ (n+1) :=
    { toFun := fun v j => d j * v j
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  have h (v w) : pairing (f v) (f w) = pairing v w := by
    apply Finset.sum_congr rfl
    intro j _
    change star (d j * v j) * (d j * w j) = _
    rw [star_mul,mul_comm (star (v j)),mul_mul_mul_comm,hd,one_mul]
  have inj : Function.Injective f := by
    intro v w he
    funext j
    exact mul_left_cancel₀ (show d j ≠ 0 from fun e => by
      have t := hd j; simp [e] at t) (congrFun he j)
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.surjective_of_injective inj⟩,h⟩

lemma matDiag (z : ℂˣ) : matrixOf (diag n z) = Matrix.diagonal (coeff n z) := by
  ext j k
  change coeff n z j * (Pi.single k (1 : ℂ) : Std ℂ (n+1)) j = _
  simp [Pi.single_apply,Matrix.diagonal_apply]

lemma diagCont (n : ℕ) : Continuous (diag n) := by
  apply matrix_embedding.continuous_iff.mpr
  simp only [Function.comp_def,matDiag]
  apply continuous_matrix
  intro i j
  simp only [Matrix.diagonal_apply,coeff]
  split_ifs <;> first | exact phaseCont | exact continuous_const

lemma matUnit : matrixOf (1 : U n) = 1 := by
  ext i j
  change (Pi.single j (1 : ℂ) : Std ℂ n) i = _
  simp [Pi.single_apply,Matrix.one_apply]

def sectionMap (n : ℕ) : PointedMap ℂˣ (U (n+1)) 1 1 :=
  ⟨⟨diag n,diagCont _⟩,by
    apply matrix_embedding.injective
    change matrixOf (diag n 1) = _
    rw [matDiag,matUnit]
    ext i j
    simp [Matrix.diagonal_apply,coeff,phase,Matrix.one_apply]⟩

lemma detVal (g : U n) : ((detMap n).map g : ℂ) = (matrixOf g).det := by
  change (LinearEquiv.det g.val : ℂ) = _
  rw [LinearEquiv.coe_det,matrixOf,LinearMap.det_toMatrix']

lemma detDiag (z : ℂˣ) : ((detMap (n+1)).map (diag n z) : ℂ) = phase z := by
  rw [detVal,matDiag,Matrix.det_diagonal,Fin.prod_univ_castSucc]
  simp [coeff,Fin.castSucc_ne_last]

lemma recovers (g : U (n+1))
    (h : ∀ (j : Fin n) i, matrixOf g i j.castSucc = (1 : Matrix _ _ ℂ) i j.castSucc) :
    diag n ((detMap _).map g) = g := by
  let m := matrixOf g
  let z := m (Fin.last n) (Fin.last n)
  let d := fun j : Fin (n+1) => if j = Fin.last n then z else 1
  have he : matrixOf g = Matrix.diagonal d := by
    ext i j
    cases j using Fin.lastCases with
    | cast j =>
      rw [h,Matrix.one_apply,Matrix.diagonal_apply]
      split
      · subst i; simp [d,Fin.castSucc_ne_last]
      · rfl
    | last =>
      cases i using Fin.lastCases with
      | last => simp [d,z,m]
      | cast i =>
        have e : g.val (Pi.single i.castSucc 1) = Pi.single i.castSucc 1 := by
          ext k
          exact (h i k).trans (by simp [Matrix.one_apply,Pi.single_apply])
        have t := g.property (Pi.single i.castSucc 1) (Pi.single (Fin.last n) 1)
        rw [e,pairing_single,pairing_single] at t
        exact t.trans (by simp [Fin.castSucc_ne_last])
  have hz : ((detMap _).map g : ℂ) = z := by
    rw [detVal,he,Matrix.det_diagonal,Fin.prod_univ_castSucc]
    simp [d,Fin.castSucc_ne_last]
  have hu : ‖((detMap _).map g : ℂ)‖ = 1 := by
    rw [detVal]
    nlinarith [unit_det g,norm_nonneg (matrixOf g).det]
  apply matrix_embedding.injective
  rw [matDiag,he]
  simp [coeff,phase,hz,d,show ‖z‖ = 1 by rw [← hz];exact hu]

open scoped unitInterval
def radial (n : ℕ) : ((detMap (n+1)).comp (sectionMap n)).BasedHomotopy (PointedMap.id 1) := by
  let r := fun p : I × ℂˣ => (1-p.1.val) * ‖(p.2 : ℂ)‖ + p.1.val
  have hr (p) : 0 < r p := by
    have h := norm_pos_iff.mpr p.2.ne_zero
    have hl := p.1.property.1
    have hu := p.1.property.2
    unfold r
    rcases hl.eq_or_lt with e|e
    · simp [← e]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h.le) e
  have hn (p) : (r p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr p).ne'
  refine {
    toFun := fun p => Units.mk0 ((p.2 : ℂ) / (r p : ℂ)) (div_ne_zero p.2.ne_zero (hn p))
    continuous_toFun := unitsCont ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · exact (Units.continuous_val.comp continuous_snd).div₀
      (Complex.continuous_ofReal.comp (show Continuous r by unfold r; fun_prop)) hn
  · intro z
    apply Units.ext
    change (z : ℂ) / (r (0,z) : ℂ) = ((detMap _).map (diag n z) : ℂ)
    rw [detDiag]
    simp [r,phase]
  · intro z
    apply Units.ext
    change (z : ℂ) / (r (1,z) : ℂ) = (z : ℂ)
    simp [r]
  · rintro t z (hz : z = 1)
    subst z
    apply Units.ext
    change (↑(1 : ℂˣ) : ℂ) / (r (t,1) : ℂ) = ((detMap _).map (diag n 1) : ℂ)
    rw [detDiag]
    simp [r,phase]

/-- The full-frame fibration has simply connected base. Its last-column circle therefore surjects on the fundamental group, and the determinant recovers that circle. -/
lemma leftInverse (n : ℕ) :
    Function.LeftInverse (higherInduced 0 (sectionMap n)) (higherInduced 0 (detMap (n+1))) := by
  obtain ⟨e,he⟩ := orbitHomeo (n+1)
  let x := e 1
  let p := Stages.drop (K := ℂ) (N := n+1) (j := n)
  let f : PointedMap (U (n+1)) (Full (n+1)) 1 x := ⟨⟨e,e.continuous⟩,rfl⟩
  let b : PointedMap (Full (n+1)) (U (n+1)) x 1 :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply _⟩
  have inv : Function.LeftInverse (higherInduced 0 b) (higherInduced 0 f) := by
    intro z
    obtain ⟨a,rfl⟩ := cubeClass_surjective z
    change cubeClass (cubeMap b (cubeMap f a)) = cubeClass a
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun t => e.symm_apply_apply _))
  obtain ⟨_,_,_,_,_,_,_,ex,_⟩ := C1_8.sequence p
    (Stages.serre (Stages.prove_complexStages (n+1) n le_rfl).1) x
  have hc := Stages.conn ℂ (n+1) n (by omega)
  rw [Complex.finrank_real_complex] at hc
  have hpi := hc.2.2 0 (by omega) (p x)
  intro z
  obtain ⟨w,hw⟩ := (ex 0 (higherInduced 0 f z)).mpr (hpi.elim _ _)
  have ez := (congrArg (higherInduced 0 b) hw).trans (inv z)
  rw [← ez]
  obtain ⟨a,rfl⟩ := cubeClass_surjective w
  let y := cubeMap b (cubeMap (incl (pt p x)) a)
  change cubeClass (cubeMap (sectionMap n) (cubeMap (detMap _) y)) = cubeClass y
  apply congrArg cubeClass
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  apply recovers
  intro j i
  rw [← he,← matUnit,← he]
  change (e (e.symm (a t).val)).val j.castSucc i = x.val j.castSucc i
  rw [e.apply_symm_apply]
  exact congrArg (fun v : Stages.V ℂ (n+1) n => v.val j i) (a t).property

theorem detBij (n : ℕ) : Function.Bijective (higherInduced 0 (detMap (n+1))) := by
  refine ⟨(leftInverse n).injective,fun z => ⟨higherInduced 0 (sectionMap n) z,?_⟩⟩
  have e := higherBasedHomotopy 0 ℂˣ ℂˣ 1 1 _ _ ⟨radial n⟩
  rw [higherInduced_comp,higherInduced_id] at e
  exact DFunLike.congr_fun e z
end Unitary

theorem determinant : GrassSpec.determinant := by
  rintro (_|n) hn
  · omega
  exact ⟨Unitary.detMap _,fun _ => rfl,Unitary.detBij n⟩

end IndexGeometry.TOP05.Grassmann

namespace IndexGeometry.TOP05.Grassmann.Tower
open Charts Schubert P202.Topology HCWGlueSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
universe u
variable {A : ℕ → Type} [∀ n, TopologicalSpace (A n)] (i : ∀ n, C(A n,A (n+1)))

def along {n m : ℕ} (h : n ≤ m) (x : A n) : A m :=
  Nat.leRec (motive := fun m _ => A m) x (fun {k} _ => i k) h

lemma along_comp {n m k} (a : n ≤ m) (b : m ≤ k) (x : A n) :
    along i (a.trans b) x = along i b (along i a x) :=
  Nat.leRec_trans (motive := fun m _ => A m) x (fun {k} _ => i k) a b

def same : Setoid (Σ n, A n) where
  r x y := ∃ (m : ℕ) (a : x.1 ≤ m) (b : y.1 ≤ m), along i a x.2 = along i b y.2
  iseqv := by
    constructor
    · exact fun x => ⟨x.1,le_rfl,le_rfl,rfl⟩
    · rintro x y ⟨m,a,b,h⟩
      exact ⟨m,b,a,h.symm⟩
    rintro x y z ⟨m,a,b,h⟩ ⟨k,c,d,t⟩
    have l := le_max_left m k
    have r := le_max_right m k
    refine ⟨max m k,a.trans l,d.trans r,?_⟩
    rw [along_comp i a l,along_comp i d r,h,← t,← along_comp,← along_comp]

abbrev Limit := Quotient (same i)
def send (n) (x : A n) : Limit i := Quotient.mk _ ⟨n,x⟩
instance limitTop : TopologicalSpace (Limit i) :=
  ⨆ n, TopologicalSpace.coinduced (send i n) inferInstance

open GrassSpec
/-- Form the sequential quotient with the final topology. Finite cell support bounds the stage of every compact image. -/
theorem build [∀ n, CWStructure (A n)] (h : ∀ n, SubcomplexMap (i n)) :
    ∃ U : GrassSpec.Union A, U.step = (fun n => ⇑(i n)) ∧ Factors.{u} A U.inc ∧
      letI := U.cw
      ∀ r n (c : Cell (A r) n), ∃ d : Cell U.space n,
        U.inc r '' openCell _ n c = openCell _ n d := by
  have inj (n) : Function.Injective (send i n) := by
    intro x y eq
    obtain ⟨m,a,_,hm⟩ := Quotient.exact eq
    change n ≤ m at a
    change along i a x = along i a y at hm
    induction m, a using Nat.le_induction with
    | base => simpa [along] using hm
    | succ m a ih =>
      unfold along at hm
      rw [Nat.leRec_succ _ _ a,Nat.leRec_succ _ _ a] at hm
      exact ih a ((h m).1.injective hm)
  let f (n) : C(A n,Limit i) := ⟨send i n, continuous_iSup_rng (i := n) continuous_coinduced_rng⟩
  have comm (n) : (f (n+1)).comp (i n) = f n := by
    ext x
    apply Quotient.sound
    refine ⟨n+1,le_rfl,Nat.le_succ n,?_⟩
    change along i le_rfl (i n x) = along i (Nat.le_succ n) x
    simp [along]
  have cover (y : Limit i) : ∃ n, y ∈ range (f n) := by
    obtain ⟨⟨n,x⟩,rfl⟩ := Quotient.exists_rep y
    exact ⟨n,x,rfl⟩
  have finalT (B : Set (Limit i)) : IsClosed B ↔ ∀ n, IsClosed (f n ⁻¹' B) :=
    isClosed_iSup_iff.trans (forall_congr' fun n => isClosed_coinduced)
  obtain ⟨cw,sub,rep⟩ := HCWGlue.unionCW A i h (Limit i) f inj comm cover finalT
  let U : GrassSpec.Union A := {
    space := Limit i
    cw := cw
    inc := fun n => f n
    emb := fun n => (sub n).1.isEmbedding
    cover := cover
    finalTopology := finalT
    cells := fun n => ⟨(sub n).2.choose,(sub n).2.choose_spec.1⟩
    step := fun n => i n
    compat := fun n x => DFunLike.congr_fun (comm n) x }
  refine ⟨U,rfl,?_,?_⟩
  · have mono : Monotone (fun n => range (f n)) := by
      apply monotone_nat_of_le_succ
      rintro n _ ⟨x,rfl⟩
      exact ⟨i n x,DFunLike.congr_fun (comm n) x⟩
    have bd (p : Σ m, Cell (Limit i) m) : ∃ n, openCell _ p.1 p.2 ⊆ range (f n) := by
      obtain ⟨n,d,e⟩ := rep p.1 p.2
      refine ⟨n,?_⟩
      unfold openCell interiorMap
      rw [e]
      rintro _ ⟨z,rfl⟩
      exact ⟨_,rfl⟩
    choose stage bound using bd
    intro Y _ _ g
    obtain ⟨S,hs,hg⟩ := compactImageFiniteSupport (show C(Y,Limit i) from g)
    obtain ⟨N,hN⟩ := (hs.image stage).exists_le
    have hg' (y) : g y ∈ range (f N) := by
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp (hg (mem_range_self y))
      exact mono (hN _ ⟨⟨n,c.val⟩,c.property,rfl⟩) (bound ⟨n,c.val⟩ hc)
    choose l hl using hg'
    exact ⟨N,⟨l,(sub N).1.isEmbedding.continuous_iff.mpr (g.continuous.congr fun y =>
      (hl y).symm)⟩,hl⟩
  · intro r n c
    obtain ⟨_,_,e,he⟩ := (sub r).2
    refine ⟨(e n c).val,?_⟩
    change f r '' openCell _ n c = openCell (Limit i) n (e n c).val
    unfold openCell interiorMap
    rw [he,← range_comp]
    rfl

variable {K : Type} [RCLike K] {r N : ℕ}
def tail : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun z n := z (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shiftFrame {s t : WithTop ℕ} (h : ∀ n : ℕ, ↑n ≤ s → ↑(n+1) ≤ t)
    (a : Stiefel K r s) : Stiefel K (r+1) t where
  eval := {
    toFun := fun v j => Nat.casesOn j (v 0) (a.eval (Fin.tail v))
    map_add' := by intro v w; funext j; cases j <;> simp [show ∀ v w : Std K (r+1),
        Fin.tail (v+w) = Fin.tail v + Fin.tail w from fun _ _ => rfl]
    map_smul' := by intro c v; funext j; cases j <;> simp [show ∀ c : K, ∀ v : Std K (r+1),
        Fin.tail (c • v) = c • Fin.tail v from fun _ _ => rfl] }
  inj := by
    intro v w e
    have q := a.inj (show a.eval (Fin.tail v) = a.eval (Fin.tail w) from
      funext fun n => congrFun e (n+1))
    funext j
    cases j using Fin.cases with
    | zero => exact congrFun e 0
    | succ j => exact congrFun q j
  orth := by
    obtain ⟨n,l,z,p⟩ := a.orth
    refine ⟨n+1,h _ l,?_,?_⟩
    · rintro x (_|j) hj
      · omega
      exact z _ j (by omega)
    intro x y
    unfold pairing
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n := r)]
    exact congrArg (star (x 0) * y 0 + ·) (p (Fin.tail x) (Fin.tail y))

abbrev upFrame := shiftFrame (K := K) (r := r) (s := ⊤) (t := ⊤) (fun _ _ => le_top)
lemma upCont : Continuous (upFrame (K := K) (r := r)) := by
  rw [continuous_iff_coinduced_le,unionFrames,coinduced_iSup]
  apply iSup_le
  intro N
  rw [coinduced_compose,← continuous_iff_coinduced_le]
  let j := shiftFrame (K := K) (r := r) (s := ↑N) (t := ↑(N+1))
    (fun n h => WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp h)))
  have cj : Continuous j := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro k
    apply continuous_pi
    rintro (_|l)
    · exact continuous_const
    have c : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
    change Continuous (fun a : Stiefel K r ↑N => a.eval (Fin.tail (Pi.single k 1 : Std K (r+1))) l)
    simp_rw [row_eval]
    exact continuous_finsetSum _ fun b _ =>
      ((continuous_apply l).comp ((continuous_apply b).comp c)).mul continuous_const
  exact (show Continuous (extend (𝕜 := K) (r := r+1) (s := ↑(N+1)) le_top) from
    continuous_iSup_rng (i := N+1) continuous_coinduced_rng).comp cj

lemma spaceUp (a : Stiefel K r ⊤) :
    (spanMap (upFrame a)).space = (spanMap a).space.comap tail := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨Fin.tail v,rfl⟩
  rintro ⟨v,h⟩
  refine ⟨Fin.cons (z 0) v,?_⟩
  funext j
  cases j with
  | zero => change (Fin.cons (z 0) v : Std K (r+1)) 0 = z 0; simp
  | succ j =>
    change a.eval (Fin.tail (Fin.cons (z 0) v : Std K (r+1))) j = _
    rw [Fin.tail_cons]
    exact congrFun h j

def up (w : Plane K r ⊤) : Plane K (r+1) ⊤ where
  space := w.space.comap tail
  represented := by
    obtain ⟨a,ha⟩ := w.represented
    exact ⟨upFrame a,(spaceUp a).trans (congrArg (fun S => Submodule.comap tail S) ha)⟩

lemma up_span (a : Stiefel K r ⊤) : up (spanMap a) = spanMap (upFrame a) :=
  (Plane.mk.injEq ..).mpr (spaceUp a).symm

lemma up_cont : Continuous (up (K := K) (r := r)) := by
  have q : IsQuotientMap (spanMap (𝕜 := K) (r := r) (s := ⊤)) := by
    refine ⟨⟨?_⟩,span_surjective⟩
    simp only [unionPlanes,unionFrames,finitePlanes,coinduced_iSup,
      coinduced_compose]
    rfl
  exact q.continuous_iff.mpr (((Charts.quotient K _ (Nat.succ_pos r)).2.continuous.comp
    upCont).congr fun a => (up_span a).symm)

def cons (x : K) (v : ℕ → K) (j : ℕ) : K := Nat.casesOn j x v

lemma up_inj : Function.Injective (up (K := K) (r := r)) := by
  rintro ⟨S,hS⟩ ⟨T,hT⟩ h
  apply (Plane.mk.injEq ..).mpr
  ext v
  exact SetLike.ext_iff.mp (congrArg Plane.space h) (cons 0 v)

lemma up_bounded (w : Plane K r ⊤) (n : ℕ) :
    (up w).space ≤ flag K (n+1) ↔ w.space ≤ flag K n := by
  constructor
  · intro h v hv j hj
    exact h (show cons 0 v ∈ (up w).space from hv) (j+1) (by omega)
  · intro h v hv
    rintro (_|j) hj
    · omega
    exact h (show tail v ∈ w.space from hv) j (by omega)

lemma up_closed : IsClosedEmbedding (up (K := K) (r := r)) := by
  let := union_t2 K (r+1)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap up_cont up_inj
  intro S h
  apply isClosed_iSup_iff.mpr
  intro N
  apply isClosed_coinduced.mpr
  let j := extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top
  let k := extendPlane (𝕜 := K) (r := r+1) (s := ↑N) le_top
  have e : k ⁻¹' (up '' S) = k ⁻¹' (up '' (j '' (j ⁻¹' S))) := by
    ext y
    constructor
    · rintro ⟨w,hw,ew⟩
      have h1 : w.space ≤ flag K N := (up_bounded w N).mp (by
        rw [ew]; exact ((stage_iff (k y) N).mp ⟨y,rfl⟩).trans (flag_mono K (by omega)))
      obtain ⟨v,rfl⟩ := (stage_iff w N).mpr h1
      exact ⟨_,⟨v,hw,rfl⟩,ew⟩
    · exact preimage_mono (image_mono (image_preimage_subset _ _)) (a := y)
  let := compact_planes K r N
  rw [e]
  exact ((((h.preimage (embedding_plane K r N).continuous).isCompact.image
    (embedding_plane K r N).continuous).image up_cont).isClosed).preimage
      (embedding_plane K (r+1) N).continuous

def split (S : Submodule K (ℕ → K)) : S.comap tail ≃ₗ[K] K × S where
  toFun v := (v.val 0,⟨tail v.val,v.property⟩)
  invFun p := ⟨cons p.1 p.2.val,p.2.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext j; cases j <;> rfl
  right_inv _ := rfl

lemma flagSplit (n : ℕ) : flag K (n+1) = (flag K n).comap tail := by
  ext v
  constructor
  · exact fun h j hj => h (j+1) (by omega)
  · intro h
    rintro (_|j) hj
    · omega
    exact (show tail v ∈ flag K n from h) j (by omega)

lemma rankSplit (S : Submodule K (ℕ → K)) [Module.Finite K S] :
    Module.finrank K (S.comap tail) = 1 + Module.finrank K S := by
  rw [(split S).finrank_eq,Module.finrank_prod,Module.finrank_self]

def jump (a : Index r) : Index (r+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun j : Fin r => a j + 1) : Fin (r+1) → ℕ) (by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp_all [a.strictMono.lt_iff_lt])

@[simp] lemma jump_zero (a : Index r) : jump a 0 = 0 := by simp [jump]
@[simp] lemma jump_succ (a : Index r) (j : Fin r) : jump a j.succ = a j + 1 := by simp [jump]
@[simp] lemma jump_dim (K : Type) [RCLike K] (a : Index r) : dim K (jump a) = dim K a := by
  simp [dim,Fin.sum_univ_succ]

lemma jump_pivots {w : Plane K r ⊤} {a : Index r} (h : pivots a w) : pivots (jump a) (up w) := by
  rintro (_|n)
  · simpa [flagRank] using rank_zero (up w)
  let := plane_finite w
  let := flag_finite K n
  have : Module.Finite K ↥(w.space ⊓ flag K n) := Module.Finite.of_injective
    (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  change Module.finrank K ↥(w.space.comap tail ⊓ flag K (n+1)) = _
  rw [flagSplit,← Submodule.comap_inf,rankSplit,h]
  simp only [Finset.card_filter,Fin.sum_univ_succ,jump_zero,jump_succ,Nat.zero_lt_succ,
    ite_true,Nat.add_lt_add_iff_right]

lemma jump_inj : Function.Injective (jump (r := r)) := by
  intro a b h
  ext j
  simpa using DFunLike.congr_fun h j.succ

lemma unjump {v : Plane K (r+1) ⊤} {a : Index r} (h : pivots (jump a) v) :
    ∃ w : Plane K r ⊤, pivots a w ∧ up w = v := by
  have le : flag K 1 ≤ v.space := by
    let := flag_finite K 1
    apply inf_eq_right.mp
    apply Submodule.eq_of_le_of_finrank_eq inf_le_right
    rw [h,← full_space (standardFrame K (r := 1) (s := ↑(1 : ℕ)) le_rfl),
      LinearMap.finrank_range_of_inj (Stiefel.inj _),Module.finrank_pi,Fintype.card_fin]
    rw [Finset.card_filter, Fin.sum_univ_succ]; simp
  let S := v.space.map tail
  have e : S.comap tail = v.space := by
    refine le_antisymm ?_ (fun z hz => ⟨z,hz,rfl⟩)
    rintro z ⟨x,hx,hxz⟩
    have ht : z - x ∈ flag K 1 := by
      rintro (_|j) hj
      · omega
      exact sub_eq_zero.mpr (congrFun hxz j).symm
    simpa using v.space.add_mem (le ht) hx
  let := plane_finite v
  have hr := rankSplit S
  rw [e,plane_rank] at hr
  obtain ⟨N,b⟩ := some_bound (jump a)
  have hs : S ≤ flag K N := by
    rintro _ ⟨z,hz,rfl⟩ j hj
    exact ((bounded_iff h N).mp b hz) (j+1) (by omega)
  obtain ⟨c,hc⟩ := represent hs (r := r) (by omega)
  let w : Plane K r ⊤ := ⟨S, extend le_top c,hc⟩
  have ew : up w = v := by cases v; exact (Plane.mk.injEq ..).mpr e
  obtain ⟨b,hb,_⟩ := unique_pivots w
  have eq : b = a := jump_inj ((unique_pivots v).unique (ew ▸ jump_pivots hb) h)
  exact ⟨w,eq ▸ hb,ew⟩


def line (K : Type) [RCLike K] (r : ℕ) : C(Plane K r ⊤,Plane K (r+1) ⊤) := ⟨up,up_cont⟩

def Good (D : Disks K r) (a : Index (r+1)) (n : ℕ)
    (f : C(Disk n,Plane K (r+1) ⊤)) : Prop :=
  Function.Injective (f ∘ interiorInclusion _) ∧
  range (f ∘ interiorInclusion _) = {w | pivots a w} ∧
  (∀ z b, pivots b (f (boundaryInclusion _ z)) → dim K b < n) ∧
  (∀ N, bounded a N → ∀ z, (f z).space ≤ flag K N) ∧
  ∀ b (h : dim K b = n), jump b = a → f = (line K r).comp (D.disk n ⟨b,h⟩)

/-- Reuse the previous characteristic disk whenever the first pivot is zero. On the remaining cells use the Schubert attachment theorem. -/
lemma extendDisk (D : Disks K r) (a : Index (r+1)) :
    ∃ f, Good D a (dim K a) f := by
  by_cases h : ∃ b, jump b = a
  · obtain ⟨b,rfl⟩ := h
    rw [jump_dim]
    refine ⟨(line K r).comp (D.map b),up_inj.comp (D.inj b),?_,?_,?_,?_⟩
    · change range (up ∘ (D.map b ∘ interiorInclusion _)) = _
      rw [Set.range_comp,D.interior]
      ext v
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact jump_pivots hw
      exact unjump
    · intro z c hc
      obtain ⟨d,hd,_⟩ := unique_pivots (D.map b (boundaryInclusion _ z))
      have eq := (unique_pivots _).unique hc (jump_pivots hd)
      rw [eq,jump_dim]
      exact D.boundary b z d hd
    · rintro (_|N) l z
      · exact (Nat.not_lt_zero _ (l 0)).elim
      apply (up_bounded _ N).mpr
      exact D.support b N (fun j => by simpa using l j.succ) z
    · intro c h e
      obtain rfl := jump_inj e
      rfl
  · obtain ⟨E,_⟩ := D.step (recovers K r) (fun a => (attachment_exists D a).some)
    exact ⟨E.map a,E.inj a,E.interior a,E.boundary a,E.support a,
      fun b _ e => (h ⟨b,e⟩).elim⟩

lemma next (D : Disks K r) :
    ∃ E : Disks K (r+1), letI := D.model.cw
                         letI := E.model.cw
                         SubcomplexMap (line K r) := by
  choose f hf using extendDisk D
  let E : Disks K (r+1) := {
    map := f
    inj := fun a => (hf a).1
    interior := fun a => (hf a).2.1
    boundary := fun a => (hf a).2.2.1
    support := fun a => (hf a).2.2.2.1 }
  let := D.model.cw
  let := E.model.cw
  have ex (n : ℕ) (c : Cell (Plane K r ⊤) n) :
      ∃ d : Cell (Plane K (r+1) ⊤) n,
        characteristic _ n d = (line K r).comp (characteristic _ n c) := by
    let b := D.model.label ⟨n,c⟩
    obtain ⟨⟨m,d⟩,hd⟩ := E.model.label.surjective (jump b)
    have hm := E.model.dimension m d
    rw [hd,jump_dim,show dim K b = n from D.model.dimension n c] at hm
    subst m
    refine ⟨d,?_⟩
    rw [E.characteristic_model,D.characteristic_model]
    suffices eq : ∀ (a : Index (r+1)) (ha : dim K a = n), jump b = a →
        E.disk n ⟨a,ha⟩ = (line K r).comp (D.disk n ⟨b,D.model.dimension n c⟩) from
      eq _ _ hd.symm
    intro a ha e
    have all (m : ℕ) (t : dim K a = m) : Good D a m (E.disk m ⟨a,t⟩) := by
      subst m
      exact hf a
    exact (all n ha).2.2.2.2 b _ e
  choose j hj using ex
  exact ⟨E,HCWGlue.subcomplexMap_of_charts _ up_closed j hj⟩

def disks (K : Type) [RCLike K] : ∀ r, Disks K r
  | 0 => Disks.base K
  | r+1 => (next (disks K r)).choose

def models (K : Type) [RCLike K] (r : ℕ) := (disks K r).model

lemma coherent (K : Type) [RCLike K] (r : ℕ) :
    letI := (models K r).cw
    letI := (models K (r+1)).cw
    SubcomplexMap (line K r) := by
  unfold models
  rw [disks]
  exact (next (disks K r)).choose_spec

lemma tower (K : Type) [RCLike K] : ∃ U, ordinaryTower.{u} K U := by
  let : ∀ n, CWStructure (Plane K n ⊤) := fun n => (models K n).cw
  obtain ⟨U,step,fac,cell⟩ := build.{u} (A := fun n => Plane K n ⊤) (line K) (coherent K)
  refine ⟨U,?_,⟨models K,cell⟩,fac⟩
  rw [step]
  exact fun _ _ _ => Iff.rfl


lemma rightSpan {a b : Stiefel ℝ r ⊤} {g : isometryGroup ℝ r}
    (e : Grass.right a g = b) : spanMap a = spanMap b := by
  rw [← e]
  exact (span_right a g).symm

lemma detLift {a b : Stiefel ℝ r ⊤} {g : isometryGroup ℝ r} {k : isometryGroup ℝ (r+1)}
    (e : Grass.right a g = b) (t : Grass.right (upFrame a) k = upFrame b) :
    D k = D g := by
  have ev (v) : (upFrame a).eval (k.val v) = (upFrame b).eval v :=
    congrArg (fun c => c.eval v) t
  have hd (v) : k.val v 0 = v 0 := congrFun (ev v) 0
  have tl (v) : Fin.tail (k.val v) = g.val (Fin.tail v) := by
    apply a.inj
    change a.eval _ = (Grass.right a g).eval _
    rw [e]
    exact funext fun j => congrFun (ev v) (j+1)
  have row (j) : matrixOf k 0 j = if j = 0 then 1 else 0 :=
    (hd (Pi.single j 1)).trans (by simp [Pi.single_apply,eq_comm])
  have mat : (matrixOf k).submatrix Fin.succ Fin.succ = matrixOf g := by
    ext i j
    have he : Fin.tail (Pi.single j.succ 1 : Std ℝ (r+1)) = Pi.single j 1 := by
      ext l
      simp [Fin.tail,Pi.single_apply]
    exact (congrFun (tl (Pi.single j.succ 1)) i).trans
      (congrArg (fun v => g.val v i) he)
  unfold D
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · simp [row,Fin.succAbove_zero,mat]
  · intro j _ hj
    simp [row,hj]
  · simp

lemma liftRel (a b : Stiefel ℝ r ⊤) :
    (rotationRel (r+1) ⊤).r (upFrame a) (upFrame b) ↔ (rotationRel r ⊤).r a b := by
  constructor
  · rintro ⟨k,t⟩
    obtain ⟨g,e⟩ := same_span a b (up_inj (by rw [up_span,up_span]; exact rightSpan t))
    exact ⟨⟨g,(rotation_iff g).mpr ((detLift e t).symm.trans ((rotation_iff _).mp k.property))⟩,e⟩
  · rintro ⟨g,e⟩
    obtain ⟨k,t⟩ := same_span (upFrame a) (upFrame b) (by
      rw [← up_span,← up_span,rightSpan e])
    exact ⟨⟨k,(rotation_iff k).mpr ((detLift e t).trans ((rotation_iff _).mp g.property))⟩,t⟩

def upO (r : ℕ) : Oriented r ⊤ → Oriented (r+1) ⊤ :=
  Quotient.map upFrame (fun a b => (liftRel a b).mpr)

lemma upO_inj : Function.Injective (upO r) := by
  intro a b
  obtain ⟨u,rfl⟩ := oriented_surjective a
  obtain ⟨v,rfl⟩ := oriented_surjective b
  exact fun h => Quotient.sound ((liftRel u v).mp (Quotient.exact h))

def oline (n : ℕ) : C(Oriented (n+1) ⊤, Oriented (n+2) ⊤) :=
  ⟨upO _, (orientedQuotient _ (Nat.succ_pos n)).2.continuous_iff.mpr
    ((orientedQuotient _ (Nat.succ_pos (n+1))).2.continuous.comp upCont)⟩

lemma forget_line (x : Oriented (r+1) ⊤) :
    forget (oline r x) = line ℝ (r+1) (forget x) := by
  obtain ⟨a,rfl⟩ := oriented_surjective x
  exact (up_span a).symm

/-- A continuous injection taking each parametrized cell to a whole parametrized cell is closed. On a target disk only finitely many cell closures need to be tested. -/
lemma byCells {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hi : Function.Injective f)
    (h : ∀ n (c : Cell X n), ∃ d : Cell Y n, characteristic Y n d =
      f.comp (characteristic X n c)) : SubcomplexMap f := by
  classical
  choose j hj using h
  have openEq (m) (c : Cell X m) : openCell Y m (j m c) = f '' openCell X m c := by
    unfold openCell interiorMap
    rw [hj, ← range_comp]
    rfl
  apply HCWGlue.subcomplexMap_of_charts f _ j hj
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous hi
  intro S hs
  let := CWStructure.hausdorff (X := Y)
  apply (CWStructure.weak_topology _).mpr
  intro n c
  obtain ⟨B,hB⟩ := CWStructure.closure_finite n c
  let part (p : Σ k, Cell Y k) := f '' S ∩ closedCell Y p.1 p.2
  let R := {p : Σ k, Cell Y k | ∃ a : Cell X p.1, j p.1 a = p.2}
  have closed (p : Σ k, Cell Y k) (hp : p ∈ R) : IsClosed (part p) := by
    obtain ⟨a,ha⟩ := hp
    have eq : part p = f '' (S ∩ closedCell X p.1 a) := by
      unfold part closedCell
      rw [← ha,hj,Set.image_inter hi,← range_comp]
      rfl
    rw [eq]
    let := CWStructure.hausdorff (X := X)
    exact (((isCompact_range (characteristic X p.1 a).continuous).inter_left hs).image
      f.continuous).isClosed
  have eq : characteristic Y n c ⁻¹' (f '' S) =
      characteristic Y n c ⁻¹' (⋃ p ∈ (↑B ∩ R : Set _), part p) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,ex⟩ := hz
      have hw : x ∈ ⋃ m, ⋃ d, openCell X m d := by rw [CWStructure.cover]; trivial
      obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp hw
      have hy : characteristic Y n c z ∈ openCell Y m (j m d) :=
        (openEq m d).symm ▸ (show characteristic Y n c z ∈ f '' openCell X m d from ⟨x,hd,ex⟩)
      obtain ⟨p,hp,ht⟩ := mem_iUnion₂.mp (hB ⟨z,rfl⟩)
      have he : p = ⟨m,j m d⟩ :=
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ht hy
      subst p
      obtain ⟨v,hv⟩ := hy
      exact mem_iUnion₂.mpr ⟨⟨m,j m d⟩,⟨hp,d,rfl⟩,⟨x,hx,ex⟩,interiorInclusion _ v,hv⟩
    · intro hz
      obtain ⟨p,_,h⟩ := mem_iUnion₂.mp hz
      exact h.1
  rw [eq]
  exact ((B.finite_toSet.inter_of_left R).isClosed_biUnion
    fun p hp => closed p hp.2).preimage (characteristic Y n c).continuous

open Homotopy.HCellCover
abbrev O (n : ℕ) := Oriented (n+1) ⊤
theorem lifts (n : ℕ) :
    letI := (models ℝ (n+1)).cw
    Schubert.lifted (forget (r := n+1) (s := ⊤)) :=
  letI := (models ℝ (n+1)).cw
  (liftedStructure (forget (r := n+1) (s := ⊤)) (doubleCover
    (minors ℝ _ (Nat.succ_pos n)).2 (rotations _ (Nat.succ_pos n)).2)).2

@[instance_reducible] def ocw (n : ℕ) : CWStructure (O n) := (lifts n).choose

/-- Lifting the compatible ordinary disks to the orientation covers gives compatible oriented disks. -/
lemma ocoherent (n : ℕ) :
    letI := ocw n
    letI := ocw (n+1)
    SubcomplexMap (oline n) := by
  let := (models ℝ (n+1)).cw
  let := (models ℝ (n+2)).cw
  let := ocw n
  let := ocw (n+1)
  obtain ⟨_,_,j,hj⟩ := (coherent ℝ (n+1)).2
  obtain ⟨e,he,_⟩ := (lifts n).choose_spec
  obtain ⟨d,hd,_⟩ := (lifts (n+1)).choose_spec
  apply byCells (oline n) upO_inj
  intro m c
  obtain ⟨a,rfl⟩ := (e m).surjective c
  obtain ⟨b,hb⟩ := a.property
  let t : Homotopy.HCellCover.Spec.Lifts (forget (r := n+2) (s := ⊤)) m :=
    ⟨(oline n).comp a.val,(j m b).val,fun z => by
      rw [hj,ContinuousMap.comp_apply,forget_line,hb]; rfl⟩
  exact ⟨d m t,(hd m t).trans (congrArg (oline n).comp (he m a).symm)⟩

end IndexGeometry.TOP05.Grassmann.Tower

namespace IndexGeometry.TOP05.Grassmann
open Tower
universe u
theorem stable : GrassSpec.stable.{u} := by
  refine ⟨tower,?_⟩
  let : ∀ n, CWStructure (O n) := ocw
  obtain ⟨U,step,fac,_⟩ := build.{u} (A := O) oline ocoherent
  refine ⟨U,fac,?_⟩
  intro r a
  rw [step]
  exact ⟨upFrame a,rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩

end IndexGeometry.TOP05.Grassmann

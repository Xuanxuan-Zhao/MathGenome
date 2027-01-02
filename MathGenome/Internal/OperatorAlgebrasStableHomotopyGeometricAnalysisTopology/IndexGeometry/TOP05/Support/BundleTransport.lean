import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace IndexGeometry.TOP05.Transport
open JointTopology JointTopology.Bundles JointTopology.Grid PlaneBundle unitInterval Bundle Set
universe u v
variable {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {Z : Type v} [TopologicalSpace Z]

lemma point_vector (V : PlaneBundle K X) (p : V.Total) :
    V.point (V.proj p) (V.vector p) = p := by
  obtain ⟨n,⟨⟨x,h⟩,v⟩⟩ := p
  subst n
  rfl

lemma proj_cont (V : PlaneBundle K X) : Continuous V.proj := by
  apply continuous_sigma_iff.mpr
  intro n
  exact continuous_subtype_val.comp (FiberBundle.continuous_proj (V.part n).F (V.part n).E)

lemma level_point (V : PlaneBundle K X) (n : ℕ) (x : Level V.rank n) (v : V.Fiber x.val) :
    V.point x.val v = ⟨n,⟨x,atLevel V n x v⟩⟩ := by
  obtain ⟨x,h⟩ := x
  subst n
  rfl

lemma level_cont (V : PlaneBundle K X) (n : ℕ) (x : Z → Level V.rank n)
    (v : ∀ z, V.Fiber (x z).val) :
    Continuous (fun z => V.point (x z).val (v z)) ↔
    Continuous (fun z => (⟨x z,atLevel V n (x z) (v z)⟩ : (V.part n).Total)) := by
  simp_rw [level_point V n]
  exact (Topology.IsEmbedding.sigmaMk («σ» := fun i => (V.part i).Total)
    (i := n)).isInducing.continuous_iff.symm

lemma local_rank (r : C(Z,ℕ)) {A : Type*} [TopologicalSpace A] (f : Z → A)
    (h : ∀ n, Continuous (fun z : Level r n => f z.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have ho : IsOpen {y | r y = r z} := (isOpen_discrete ({r z} : Set ℕ)).preimage r.continuous
  exact (continuousOn_iff_continuous_domRestrict.mpr (h (r z))).continuousAt
    (ho.mem_nhds (show r z = r z from rfl))

lemma pull_cont (V : PlaneBundle K X) (f : C(Y,X)) (x : Z → Y) (hx : Continuous x)
    (v : ∀ z, V.Fiber (f (x z))) :
    Continuous (fun z => (V.pullback f).point (x z) (v z)) ↔
    Continuous (fun z => V.point (f (x z)) (v z)) := by
  let r := V.rank.comp (f.comp ⟨x,hx⟩)
  have aux (n : ℕ) :
      Continuous (fun z : Level r n => (V.pullback f).point (x z.val) (v z.val)) ↔
      Continuous (fun z : Level r n => V.point (f (x z.val)) (v z.val)) := by
    let a : Level r n → Level (V.pullback f).rank n := fun z => ⟨x z.val,z.property⟩
    let g : Level (V.pullback f).rank n → Level V.rank n := fun y => ⟨f y.val,y.property⟩
    refine (level_cont (V.pullback f) n a (fun z => v z.val)).trans (Iff.trans ?_
      (level_cont V n (g ∘ a) (fun z => v z.val)).symm)
    have eq (y : Level (V.pullback f).rank n) (w : V.Fiber (f y.val)) :
        atLevel (V.pullback f) n y w = atLevel V n (g y) w := by
      obtain ⟨y,h⟩ := y
      subst n
      rfl
    simp_rw [Function.comp_apply, ← eq]
    constructor
    · exact fun h => (Pullback.continuous_lift (V.part n).F (V.part n).E g).comp h
    · intro h
      apply (inducing_pullbackTotalSpaceEmbedding (V.part n).F (V.part n).E g).continuous_iff.mpr
      exact ((hx.comp continuous_subtype_val).subtype_mk (fun z : Level r n => z.property) :
        Continuous a).prodMk h
  constructor
  · exact fun h => local_rank r _ fun n => (aux n).mp (h.comp continuous_subtype_val)
  · exact fun h => local_rank r _ fun n => (aux n).mpr (h.comp continuous_subtype_val)


variable (V : PlaneBundle K (X × I))

def changeTime {n : ℕ} (y : Level V.rank n) (t : I) : Level V.rank n :=
  ⟨(y.val.1,t), (show V.rank (y.val.1,t) = V.rank (y.val.1,y.val.2) from
    PreconnectedSpace.constant inferInstance
      (V.rank.continuous.comp (continuous_const.prodMk continuous_id))).trans y.property⟩

def sweep (n : ℕ) : C(Level V.rank n × I,Level V.rank n) :=
  ⟨fun p => changeTime V p.1 p.2,
    (((continuous_subtype_val.comp continuous_fst).fst).prodMk continuous_snd).subtype_mk _⟩

abbrev Moves (n : ℕ) := Grid.Transport (sweep V n) (D := (V.part n).E)
  (fun b v => (⟨b,v⟩ : (V.part n).Total)) (linOp (V.part n))

lemma moves [T2Space X] [CompactSpace X] (n : ℕ) : Nonempty (Moves V n) := by
  have : CompactSpace (Level V.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq V.rank.continuous continuous_const).isCompact
  let D := V.part n
  let c := trivializationAt D.F D.E
  have num : NumerableBy (fun U => ∃ e : Trivialization D.F D.proj,
      e.IsLinear K ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Subset.rfl⟩⟩
  exact ((Covering.vector.{u,0} D num).1.1 (sweep V n)).1

variable (T : ∀ n, Moves V n)

def step (n : ℕ) (y : Level V.rank n) (s t : I) :
    V.Fiber (y.val.1,s) ≃ₗ[K] V.Fiber (y.val.1,t) :=
  let l : (V.part n).E (changeTime V y s) ≃ₗ[K] (V.part n).E (changeTime V y t) :=
    { toEquiv := ((T n).move y s t).toEquiv
      map_add' := fun v w => (T n).respects y s t none v w
      map_smul' := fun r v => (T n).respects y s t (some ⟨r⟩) v v }
  ((atLevel V n (changeTime V y s)).trans l).trans (atLevel V n (changeTime V y t)).symm

def travel (x : X) (s t : I) : V.Fiber (x,s) ≃ₗ[K] V.Fiber (x,t) := step V T _ (vertical V x 0) s t

lemma travel_eq (n : ℕ) (x : X) (h : V.rank (x,0) = n) (s t : I) :
    travel V T x s t = step V T n ⟨(x,0),h⟩ s t := by
  subst n
  rfl

lemma travel_same (x : X) (s : I) (v : V.Fiber (x,s)) :
    travel V T x s s v = v := by
  let y := vertical V x 0
  let e := atLevel V _ (changeTime V y s)
  change e.symm ((T _).move y s s (e v)) = v
  exact (congrArg e.symm ((T _).same y s (e v))).trans (e.symm_apply_apply v)

lemma travel_symm (x : X) (s t : I) (v : V.Fiber (x,t)) :
    (travel V T x s t).symm v = travel V T x t s v := by
  let y := vertical V x 0
  let e := atLevel V _ (changeTime V y s)
  let f := atLevel V _ (changeTime V y t)
  change e.symm (((T _).move y s t).symm (f v)) = e.symm ((T _).move y t s (f v))
  rw [(T _).reverse]

lemma travel_cont {A : Type u} [TopologicalSpace A] (x : A → X) (s t : A → I)
    (v : ∀ z, V.Fiber (x z,s z)) (hx : Continuous x) (hs : Continuous s) (ht : Continuous t)
    (hv : Continuous (fun z => V.point (x z,s z) (v z))) :
    Continuous (fun z => V.point (x z,t z) (travel V T (x z) (s z) (t z) (v z))) := by
  let r := V.rank.comp ((start X).comp ⟨x,hx⟩)
  apply local_rank r
  intro n
  let a : Level r n → Level V.rank n := fun z => ⟨(x z.val,0),z.property⟩
  have ca : Continuous a := ((hx.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
  let b := fun (u : A → I) (z : Level r n) => changeTime V (a z) (u z.val)
  have hc := (level_cont V n (b s) (fun z => v z.val)).mp (hv.comp continuous_subtype_val)
  apply (level_cont V n (b t) (fun z => travel V T (x z.val) (s z.val) (t z.val) (v z.val))).mpr
  have hj := (T n).joint a (s ∘ Subtype.val) (t ∘ Subtype.val)
    (fun z => atLevel V n (b s z) (v z.val)) ca (hs.comp continuous_subtype_val)
      (ht.comp continuous_subtype_val) hc
  apply hj.congr
  intro z
  rw [travel_eq V T n (x z.val) z.property]
  let w := (T n).move (a z) (s z.val) (t z.val) (atLevel V n (b s z) (v z.val))
  exact congrArg (fun d => (⟨b t z,d⟩ : (V.part n).Total))
    ((atLevel V n (b t z)).apply_symm_apply w).symm

lemma hom_cont {A B : PlaneBundle K X} (a : A.Hom B) (x : Z → X) (v : ∀ z, A.Fiber (x z))
    (h : Continuous (fun z => A.point (x z) (v z))) :
    Continuous (fun z => B.point (x z) (a.linear (x z) (v z))) :=
  a.continuous.comp h

lemma taut (A : PlaneBundle K X) :
    Continuous (fun p : A.Total => A.point (A.proj p) (A.vector p)) := by
  simp_rw [point_vector]
  exact continuous_id

theorem cylinder : cylinderType.{u} := by
  intro K _ X _ _ _ E V a
  let T := fun n => Classical.choice (moves V n)
  let f : C(X × I,X) := ContinuousMap.fst
  let D := E.pullback f
  let e : ∀ y : X × I, D.Fiber y ≃ₗ[K] V.Fiber y :=
    fun y => (fiberIso a y.1).trans (travel V T y.1 0 y.2)
  have cf : Continuous (fun p : D.Total => V.point (D.proj p) (e (D.proj p) (D.vector p))) := by
    let x := f ∘ D.proj
    have cx := f.continuous.comp (proj_cont D)
    have h := (pull_cont E f D.proj (proj_cont D) D.vector).mp (taut D)
    have k := hom_cont a.hom x D.vector h
    exact travel_cont V T x (fun _ => 0) (Prod.snd ∘ D.proj) (fun p =>
      a.hom.linear (x p) (D.vector p)) cx continuous_const (proj_cont D).snd
      ((pull_cont V (start X) x cx _).mp k)
  have ci : Continuous (fun p : V.Total => D.point (V.proj p) ((e (V.proj p)).symm (V.vector p))) := by
    let x := f ∘ V.proj
    have cx := f.continuous.comp (proj_cont V)
    let w := fun p => (travel V T (x p) 0 (V.proj p).2).symm (V.vector p)
    have hw : Continuous (fun p => V.point (x p,0) (w p)) := by
      apply (travel_cont V T x (Prod.snd ∘ V.proj) (fun _ => 0) V.vector cx (proj_cont V).snd
        continuous_const (taut V)).congr
      intro p
      exact congrArg (V.point (x p,0)) (travel_symm V T (x p) 0 _ (V.vector p)).symm
    exact (pull_cont E f V.proj (proj_cont V) _).mpr
      (hom_cont a.inv x w ((pull_cont V (start X) x cx w).mpr hw))
  refine ⟨⟨⟨fun y => (e y).toLinearMap,cf⟩,⟨fun y => (e y).symm.toLinearMap,ci⟩,
    fun y => (e y).symm_apply_apply,fun y => (e y).apply_symm_apply⟩,?_⟩
  exact fun x v => travel_same V T x 0 (a.hom.linear x v)

open Real in
theorem comparison : comparisonType.{u} := by
  intro K _ X _ E N j k cj ck ij ik
  let a := fun s : I => (max (cos (π * s.val)) 0 : ℝ)
  let b := fun s : I => (max (-cos (π * s.val)) 0 : ℝ)
  let c := fun s : I => sin (π * s.val)
  let H := fun (s : I) (x : X) =>
    ((↑(a s) : K) • j x + (↑(b s) : K) • k x).prod ((↑(c s) : K) • k x)
  have h0 (x v) : H 0 x v = (j x v,0) := by simp [H,a,b,c]
  have h1 (x v) : H 1 x v = (k x v,0) := by simp [H,a,b,c]
  refine ⟨H,?_,?_,h0,h1,⟨⟨1/2,by constructor <;> norm_num⟩,?_⟩⟩
  · have ca : Continuous a := by unfold a; fun_prop
    have cb : Continuous b := by unfold b; fun_prop
    have cc : Continuous c := by unfold c; fun_prop
    exact (((RCLike.continuous_ofReal.comp (ca.comp continuous_fst)).smul
      (cj.comp continuous_snd)).add
      ((RCLike.continuous_ofReal.comp (cb.comp continuous_fst)).smul
      (ck.comp continuous_snd))).prodMk
      ((RCLike.continuous_ofReal.comp (cc.comp continuous_fst)).smul (ck.comp continuous_snd))
  · intro s x v w h
    rcases eq_or_ne s 0 with rfl|hs
    · rw [h0,h0] at h
      exact ij x (congrArg Prod.fst h)
    rcases eq_or_ne s 1 with rfl|ht
    · rw [h1,h1] at h
      exact ik x (congrArg Prod.fst h)
    have hp : 0 < s.val := lt_of_le_of_ne s.property.1 (fun e => hs (Subtype.ext e.symm))
    have hq : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e => ht (Subtype.ext e))
    have hn : (↑(c s) : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr
      (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp) (by nlinarith [pi_pos])).ne'
    exact ik x (smul_right_injective _ hn (congrArg Prod.snd h))
  · intro x v
    simp [H,a,b,c,← div_eq_mul_inv]

lemma det_nonzero {F : Type} [AddCommGroup F] [Module ℝ F] (e : F ≃ₗ[ℝ] F) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det]
  exact (LinearEquiv.det e).ne_zero

lemma signs (a b : Bool) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : a = b ↔ 0 < r) :
    (a = true ↔ 0 < s) ↔ (b = true ↔ 0 < r * s) := by
  rw [mul_pos_iff]
  rcases lt_or_gt_of_ne hr with hr'|hr' <;>
    rcases lt_or_gt_of_ne hs with hs'|hs' <;>
    cases a <;> cases b <;> simp_all [not_lt.mpr hr'.le,not_lt.mpr hs'.le]

variable {D : VBundle ℝ X}

def inChart (a x : X) (h : x ∈ (chart D a).baseSet) (e : D.F ≃ₗ[ℝ] D.E x) :=
  e.trans ((chart D a).continuousLinearEquivAt ℝ x h).toLinearEquiv

lemma positive_chart (o : FrameOrientation D) (a x : X) (h : x ∈ (chart D a).baseSet)
    (e : D.F ≃ₗ[ℝ] D.E x) :
    Positive o x e ↔ (o.sign a ⟨x,h⟩ = true ↔ 0 < LinearMap.det (inChart a x h e).toLinearMap) := by
  let hx : x ∈ (chart D x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let g := ((chart D x).coordChangeL ℝ (chart D a) x).toLinearEquiv
  have eq : (inChart a x h e).toLinearMap =
      g.toLinearMap.comp (inChart x x hx e).toLinearMap := by
    dsimp only [g]
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx,h⟩]
    ext v
    let u := (chart D x).continuousLinearEquivAt ℝ x hx
    let w := (chart D a).continuousLinearEquivAt ℝ x h
    exact congrArg w (u.symm_apply_apply (e v)).symm
  rw [eq,LinearMap.det_comp]
  exact signs _ _ _ _ (det_nonzero g) (det_nonzero (inChart x x hx e))
    (o.compatible x a x hx h)

open Filter Topology

lemma frame_constant (o : FrameOrientation D) (x : I → X) (cx : Continuous x)
    (e : ∀ t, D.F ≃ₗ[ℝ] D.E (x t))
    (ce : ∀ v, Continuous (fun t => (⟨x t,e t v⟩ : D.Total))) (t : I) :
    Positive o (x t) (e t) ↔ Positive o (x 0) (e 0) := by
  classical
  let p := fun s => Positive o (x s) (e s)
  suffices hc : Continuous (fun s => decide (p s)) by
    have h := PreconnectedSpace.constant inferInstance hc (x := t) (y := 0)
    change p t ↔ p 0
    exact decide_eq_true_iff.symm.trans ((congrArg (· = true) h).to_iff.trans decide_eq_true_iff)
  apply continuous_iff_continuousAt.mpr
  intro s
  let a := x s
  let U := x ⁻¹' (chart D a).baseSet
  have hu : IsOpen U := (chart D a).open_baseSet.preimage cx
  have hs : s ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ (hu.mem_nhds hs)
  rw [continuousOn_iff_continuous_domRestrict]
  let m := fun z : U => inChart a (x z.val) z.property (e z.val)
  let f : U → D.F →L[ℝ] D.F := fun z => (m z).toLinearMap.toContinuousLinearMap
  have cf : Continuous f := by
    apply continuous_clm_apply.mpr
    intro v
    exact ((chart D a).continuousOn.comp_continuous ((ce v).comp continuous_subtype_val)
      (fun z : U => (chart D a).mem_source.mpr z.property)).snd
  let d := fun z : U => LinearMap.det (m z).toLinearMap
  have cd : Continuous d := ContinuousLinearMap.continuous_det.comp cf
  let b := fun z : U => o.sign a ⟨x z.val,z.property⟩
  have cb : Continuous b :=
    (o.sign a).continuous.comp ((cx.comp continuous_subtype_val).subtype_mk _)
  apply continuous_iff_continuousAt.mpr
  intro z
  have he : ∀ᶠ w in 𝓝 z, b w = b z := cb.continuousAt.eventually
    ((isOpen_discrete {b z}).mem_nhds (Set.mem_singleton _))
  have hd : ∀ᶠ w in 𝓝 z, 0 < d w ↔ 0 < d z := by
    rcases lt_or_gt_of_ne (det_nonzero (m z)) with h|h
    · filter_upwards [cd.continuousAt.eventually (gt_mem_nhds (show d z < 0 from h))] with w hw
      exact iff_of_false (not_lt.mpr hw.le) (not_lt.mpr h.le)
    · filter_upwards [cd.continuousAt.eventually (lt_mem_nhds (show 0 < d z from h))] with w hw
      exact iff_of_true hw h
  apply (continuousAt_const (y := decide (p z.val))).congr_of_eventuallyEq
  filter_upwards [he,hd] with w hw hdw
  have eq : p w.val ↔ p z.val := by
    rw [show p w.val ↔ _ from positive_chart o a _ w.property (e w.val),
        show p z.val ↔ _ from positive_chart o a _ z.property (e z.val)]
    change (b w = true ↔ 0 < d w) ↔ (b z = true ↔ 0 < d z)
    rw [hw,hdw]
  change decide (p w.val) = decide (p z.val)
  simp only [eq]

theorem oriented : orientedType.{u} := by
  intro X _ _ _ E V a o
  obtain ⟨b,hb⟩ := cylinder E V a
  refine ⟨b,hb,?_⟩
  intro x e t
  apply frame_constant (o _) (vertical V x) ((continuous_const.prodMk continuous_id).subtype_mk _)
  intro v
  apply (level_cont V _ (vertical V x) (fun s => b.hom.linear (x,s) (e v))).mp
  have c : Continuous (fun s : I => (x,s)) := continuous_const.prodMk continuous_id
  exact hom_cont b.hom (fun s => (x,s)) (fun _ => e v)
    ((pull_cont E ContinuousMap.fst (fun s => (x,s)) c (fun _ => e v)).mpr (continuous_const (y := E.point x (e v))))

end IndexGeometry.TOP05.Transport

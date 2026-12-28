import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelSphereEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb EulerCell BOrientationSpec
open Topology Set Module
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [-instance] AddCommGroup.toIntModule
variable {N j n i : ℕ} {X : Type} [TopologicalSpace X]

/-- The cell indices retain the given characteristic map without reparametrizing it. -/
inductive SphereCell (n : ℕ) : ℕ → Type
  | vertex : SphereCell n 0
  | face : SphereCell n (n+2)

@[instance_reducible] private def cells (p : X) (χ : C(Disk (n+2),X)) : CellStructure X where
  Cell := SphereCell n
  characteristic
    | _, .vertex => .const _ p
    | _, .face => χ

private theorem presented [T2Space X] (p : X) (χ : C(Disk (n+2),X))
    (hq : IsQuotientMap χ) (hr : ∀ y, χ y = p ↔ y ∈ HMarkedDisk.Spec.rim (n+1))
    (hs : ∀ y z, χ y = χ z → y = z ∨ χ y = p) :
    ∃ _cw : CWStructure X, skeletonLT X (n+2) = {p} ∧
      ∃ c : Cell X (n+2), characteristic X _ c = χ := by
  classical
  let := cells p χ
  let v : Cell X 0 := SphereCell.vertex (n := n)
  let t : Cell X (n+2) := SphereCell.face (n := n)
  have hv : p ∈ openCell X 0 v := ⟨⟨0, Metric.mem_ball_self one_pos⟩,rfl⟩
  have ne (z : OpenDisk (n+2)) : χ (interiorInclusion _ z) ≠ p := by
    intro h
    have hz := (hr _).mp h
    change z.val ∈ P202.Cellular.Sphere (n+2) at hz
    exact (Metric.mem_ball.mp z.property).ne (Metric.mem_sphere.mp hz)
  have sk : skeletonLT X (n+2) = {p} := by
    apply Set.Subset.antisymm
    · intro x hx
      simp only [skeletonLT,mem_iUnion] at hx
      obtain ⟨m,hm,c,z,rfl⟩ := hx
      change SphereCell n m at c
      cases c with
      | vertex => rfl
      | face => omega
    · exact singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by omega,
        mem_iUnion.mpr ⟨v,hv⟩⟩⟩)
  have cover (x : X) : x ∈ openCell X 0 v ∨ x ∈ openCell X (n+2) t := by
    obtain ⟨z,rfl⟩ := hq.surjective x
    rcases (Metric.mem_closedBall.mp z.property).lt_or_eq with h|h
    · exact Or.inr ⟨⟨z.val,Metric.mem_ball.mpr h⟩,rfl⟩
    · have hh : z.val ∈ P202.Cellular.Sphere (n+2) := Metric.mem_sphere.mpr h
      rw [(hr z).mpr hh]
      exact Or.inl hv
  refine ⟨P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,sk,t,rfl⟩
  · intro m c
    change SphereCell n m at c
    cases c with
    | vertex => exact .of_subsingleton _
    | face =>
      have op : IsOpenMap (χ ∘ interiorInclusion (n+2)) := by
        intro U hu
        rw [← hq.isOpen_preimage]
        have e : χ ⁻¹' ((χ ∘ interiorInclusion (n+2)) '' U) = interiorInclusion (n+2) '' U := by
          ext y
          constructor
          · rintro ⟨z,hz,h⟩
            exact ⟨z,hz,(hs _ _ h).resolve_right (ne z)⟩
          · rintro ⟨z,hz,rfl⟩
            exact ⟨z,hz,rfl⟩
        rw [e]
        exact Metric.isOpen_ball.isOpenMap_inclusion Metric.ball_subset_closedBall U hu
      have hc : Continuous (χ ∘ interiorInclusion (n+2)) := χ.continuous.comp (continuous_subtype_val.subtype_mk _)
      exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hc
        (fun z w h => Subtype.ext (congrArg (fun q : Disk (n+2) => q.val) ((hs _ _ h).resolve_right (ne z)))) op).isEmbedding
  · rintro ⟨a,c⟩ _ ⟨b,d⟩ _ h
    change SphereCell n a at c
    change SphereCell n b at d
    cases c <;> cases d
    · exact (h rfl).elim
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_,rfl⟩ ⟨z,hz⟩
      exact ne z hz
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_,rfl⟩ ⟨z,hz⟩
      exact ne _ hz.symm
    · exact (h rfl).elim
  · apply eq_univ_of_forall
    intro x
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨v,h⟩⟩
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨t,h⟩⟩
  · intro m c
    change SphereCell n m at c
    cases c with
    | vertex =>
      intro z _
      have h := Metric.mem_sphere.mp z.property
      rw [Subsingleton.elim z.val 0,dist_self] at h
      exact (zero_ne_one h).elim
    | face =>
      intro z _
      rw [sk]
      exact (hr _).mpr z.property
  · intro m c
    refine ⟨{⟨0,v⟩,⟨_,t⟩},?_⟩
    intro x _
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨⟨0,v⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
    · exact mem_iUnion.mpr ⟨⟨_,t⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
  · exact fun A => ⟨fun h _ c => h.preimage (characteristic X _ c).continuous,
      fun h => hq.isClosed_preimage.mp (h _ t)⟩

/-- On U x, A embeds the model onto the moving complement and B recovers
its coordinates. Extending B to all ambient vectors simplifies transition maps. -/
private structure Atlas (f : C(X,V ℝ N j)) (i : ℕ) where
  U : X → Set X
  op : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x
  A : X → X → DiskSpec.E i →ₗ[ℝ] Ambient ℝ N
  B : X → X → Ambient ℝ N →ₗ[ℝ] DiskSpec.E i
  ca : ∀ x y, y ∈ U x → ContinuousAt (fun z => (A x z).toContinuousLinearMap) y
  cb : ∀ x y, y ∈ U x → ContinuousAt (fun z => (B x z).toContinuousLinearMap) y
  ba : ∀ x y, y ∈ U x → ∀ v, B x y (A x y v) = v
  range : ∀ x y, y ∈ U x → ∀ w, w ∈ LinearMap.range (A x y) ↔
    ∀ l, inner ℝ ((f y).val l) w = 0

namespace Atlas
variable {f : C(X,V ℝ N j)} (a : Atlas f i)

private lemma ab (x y : X) (h : y ∈ a.U x) (w : Ambient ℝ N)
    (hw : ∀ l, inner ℝ ((f y).val l) w = 0) : a.A x y (a.B x y w) = w := by
  obtain ⟨v,rfl⟩ := (a.range x y h w).mpr hw
  rw [a.ba x y h]

/-- A change of coordinates first includes into the ambient space and then
reads the vector in the second chart. -/
private def core : VectorBundleCore ℝ X (DiskSpec.E i) X where
  baseSet := a.U
  isOpen_baseSet := a.op
  indexAt := id
  mem_baseSet_at := a.mem
  coordChange x z y := ((a.B z y).comp (a.A x y)).toContinuousLinearMap
  coordChange_self x y h := a.ba x y h
  continuousOn_coordChange x z := by
    intro y h
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_clm_apply.mpr
    intro v
    exact (a.cb z y h.2).clm_apply ((a.ca x y h.1).clm_apply continuousAt_const)
  coordChange_comp x z t y h v := congrArg (a.B t y)
    (a.ab z y h.1.2 _ ((a.range x y h.1.1 _).mp ⟨v,rfl⟩))

private def bundle : VBundle ℝ X where
  F := DiskSpec.E i
  E := a.core.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (DiskSpec.E i))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ (DiskSpec.E i))

private def incl (y : X) : a.bundle.E y →ₗ[ℝ] Ambient ℝ N := a.A y y

private lemma cont : Continuous (fun z : a.bundle.Total => a.incl z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := p.1
  let e := a.core.localTriv x
  have hp : p ∈ e.source := a.mem x
  have hc := e.continuousAt hp
  have hb : ContinuousAt (fun z : a.bundle.Total => z.1) p := hc.fst
  have h := ((a.ca x x (a.mem x)).comp hb).clm_apply hc.snd
  refine h.congr ?_
  filter_upwards [hb.eventually ((a.op x).mem_nhds (a.mem x))] with z hz
  exact a.ab x z.1 hz _ ((a.range z.1 z.1 (a.mem _) _).mp ⟨z.2,rfl⟩)

private lemma back {Y : Type} [TopologicalSpace Y] (b : Y → X) (hb : Continuous b)
    (w : Y → Ambient ℝ N) (hw : Continuous w)
    (hm : ∀ y l, inner ℝ ((f (b y)).val l) (w y) = 0) :
    Continuous (fun y => (⟨b y,a.B (b y) (b y) (w y)⟩ : a.bundle.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let x := b y
  let e := a.core.localTriv x
  have h := hb.continuousAt.prodMk_nhds
    (((a.cb x x (a.mem x)).comp (hb.continuousAt (x := y))).clm_apply hw.continuousAt)
  have he := e.toOpenPartialHomeomorph.continuousAt_symm
    (show (b y,a.B x (b y) (w y)) ∈ e.target from ⟨a.mem x,mem_univ _⟩)
  refine (he.comp (f := fun z => (b z,a.B x (b z) (w z))) h).congr ?_
  filter_upwards [(hb.continuousAt (x := y)).eventually ((a.op x).mem_nhds (a.mem x))] with z hz
  exact congrArg (Bundle.TotalSpace.mk' a.bundle.F (b z) (E := a.bundle.E))
    (congrArg (a.B (b z) (b z)) (a.ab x (b z) hz _ (hm z)))

private def expand {f : C(X,V ℝ N j)} (x : X) (v : Fin j → ℝ) := ∑ l, v l • (f x).val l

private def read {f : C(X,V ℝ N j)} (x : X) (w : Ambient ℝ N) (l : Fin j) := inner ℝ ((f x).val l) w

private lemma residual (x : X) (w : Ambient ℝ N) (l : Fin j) :
    inner ℝ ((f x).val l) (w - expand (f := f) x (read (f := f) x w)) = 0 := by
  rw [inner_sub_right,expand,(f x).property.inner_right_fintype]
  exact sub_self _

/-- Add the ordered frame expansion. The inverse reads the frame coefficients
and subtracts that component before taking complement coordinates. -/
private def split (x : X) : (a.bundle.E x × (Fin j → ℝ)) ≃ₗ[ℝ] Ambient ℝ N where
  toFun z := a.incl x z.1 + expand (f := f) x z.2
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,expand,Pi.add_apply,
      add_smul,Finset.sum_add_distrib]; abel
  map_smul' r v := by simp [expand,Finset.smul_sum,smul_add,mul_smul]
  invFun w := (a.B x x (w - expand (f := f) x (read (f := f) x w)),read (f := f) x w)
  left_inv := by
    rintro ⟨u,v⟩
    have e : read (f := f) x (a.incl x u + expand (f := f) x v) = v := by
      funext l
      have hu := (a.range x x (a.mem x) (a.incl x u)).mp ⟨u,rfl⟩ l
      rw [read,inner_add_right,hu,zero_add,expand,(f x).property.inner_right_fintype]
    dsimp only
    rw [e,add_sub_cancel_right]
    exact Prod.ext (a.ba x x (a.mem x) u) rfl
  right_inv w := by
    dsimp only
    exact (congrArg (· + expand (f := f) x (read (f := f) x w))
      (a.ab x x (a.mem x) _ (residual x w))).trans (sub_add_cancel _ _)

private lemma cexpand {Y : Type} [TopologicalSpace Y] {b : Y → X} (hb : Continuous b)
    {v : Y → Fin j → ℝ} (hv : Continuous v) :
    Continuous (fun y => expand (f := f) (b y) (v y)) := by
  apply continuous_finsetSum
  intro l _
  exact ((continuous_apply l).comp hv).smul ((continuous_apply l).comp
    (continuous_subtype_val.comp (f.continuous.comp hb)))

private def stable : (a.bundle.sum (VBundle.trivial ℝ X j)).Iso (VBundle.trivial ℝ X N) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let T := Bundle.Trivial.homeomorphProd X (Fin N → ℝ)
  let J := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
  let D := FiberBundle.Prod.isInducing_diag a.bundle.F a.bundle.E
    (Fin j → ℝ) (Bundle.Trivial X (Fin j → ℝ))
  refine ⟨fun x => (a.split x).trans e,?_,?_⟩
  · have h := J.continuous.comp D.continuous.snd
    exact T.symm.continuous.comp (h.fst.prodMk (e.toContinuousLinearEquiv.continuous.comp
      ((a.cont.comp D.continuous.fst).add (cexpand (f := f) h.fst h.snd))))
  · let b := fun z : (VBundle.trivial ℝ X N).Total => z.1
    let w := fun z : (VBundle.trivial ℝ X N).Total => e.symm z.2
    have hb : Continuous b := T.continuous.fst
    have hw : Continuous w := e.symm.toContinuousLinearEquiv.continuous.comp T.continuous.snd
    have hr : Continuous (fun z => read (f := f) (b z) (w z)) :=
      continuous_pi fun l => ((continuous_apply l).comp
        (continuous_subtype_val.comp (f.continuous.comp hb))).inner hw
    exact D.continuous_iff.mpr ((a.back b hb _ (hw.sub (cexpand (f := f) hb hr))
      (fun z => residual _ _)).prodMk (J.symm.continuous.comp (hb.prodMk hr)))

end Atlas

private lemma fixed (x : V ℝ N j) (hi : N = j + i) :
    ∃ A : DiskSpec.E i →ₗ[ℝ] Ambient ℝ N, Spans x A := by
  let W := (Submodule.span ℝ (Set.range x.val))ᗮ
  have hr := (Submodule.span ℝ (Set.range x.val)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card x.property.linearIndependent,Fintype.card_fin,finrank_euclideanSpace_fin] at hr
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (DiskSpec.E i) W (by
    rw [finrank_euclideanSpace_fin]; unfold W; omega)
  refine ⟨W.subtype.comp e.toLinearMap,Subtype.val_injective.comp e.injective,?_⟩
  intro w
  constructor
  · rintro ⟨v,rfl⟩ l
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self l))
      (e v).property
  · intro h
    have hw : w ∈ W := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨l,rfl⟩ := hu; exact h l
      | zero => simp
      | add u v _ _ hu hv => simp [inner_add_left,hu,hv]
      | smul r u _ hu => simp [inner_smul_left,hu]
    exact ⟨e.symm ⟨w,hw⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- Surjectivity and preservation of inner products imply linearity. -/
private def rotate {f : C(X,V ℝ N j)} {x y : X} {u v : X → Ambient ℝ N → Ambient ℝ N}
    (h : Good f x u v y) : Ambient ℝ N ≃ₗ[ℝ] Ambient ℝ N where
  toFun := u y
  invFun := v y
  left_inv := h.gf
  right_inv := h.fg
  map_add' a b := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨z,rfl⟩ := h.fg.surjective w
    rw [inner_add_right,h.iso,h.iso,h.iso,inner_add_right]
  map_smul' r a := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨z,rfl⟩ := h.fg.surjective w
    change inner ℝ _ _ = inner ℝ _ (r • u y a)
    rw [inner_smul_right,h.iso,h.iso,inner_smul_right]

private lemma atlas (f : C(X,V ℝ N j)) (hi : N = j + i) : Nonempty (Atlas f i) := by
  classical
  choose L hl using fun x => fixed (f x) hi
  choose R hr using fun x => (L x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hl x).1)
  choose u v _ good using fun x => transport f f.continuous x
  choose U sub op mem using fun x => mem_nhds_iff.mp (good x)
  let T (x y : X) : Ambient ℝ N ≃ₗ[ℝ] Ambient ℝ N :=
    if h : y ∈ U x then rotate (f := f) (sub x h) else .refl ℝ _
  have he (x y) (h : y ∈ U x) : T x y = rotate (f := f) (sub x h) := dite_eq_left h
  refine ⟨⟨U,op,mem,fun x y => (T x y).toLinearMap.comp (L x),
    fun x y => (R x).comp (T x y).symm.toLinearMap,?_,?_,?_,?_⟩⟩
  · intro x y hy
    apply continuousAt_clm_apply.mpr
    intro w
    have c : ContinuousAt (fun z => u x z (L x w)) y :=
      (sub x hy).cf.eval continuousAt_id continuousAt_const rfl
    refine c.congr ?_
    filter_upwards [(op x).mem_nhds hy] with z hz
    rw [he x z hz]
    rfl
  · intro x y hy
    apply continuousAt_clm_apply.mpr
    intro w
    have c : ContinuousAt (fun z => v x z w) y :=
      (sub x hy).cg.eval continuousAt_id continuousAt_const rfl
    refine ((R x).toContinuousLinearMap.continuous.continuousAt.comp c).congr ?_
    filter_upwards [(op x).mem_nhds hy] with z hz
    rw [he x z hz]
    rfl
  · intro x y hy w
    change R x ((T x y).symm (T x y (L x w))) = w
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (hr x) w
  · intro x y hy w
    obtain ⟨z,rfl⟩ := (T x y).surjective w
    have eq : T x y z ∈ LinearMap.range ((T x y).toLinearMap.comp (L x)) ↔
        z ∈ LinearMap.range (L x) :=
      ⟨fun ⟨r,h⟩ => ⟨r,(T x y).injective h⟩,fun ⟨r,h⟩ => ⟨r,congrArg (T x y) h⟩⟩
    rw [eq,(hl x).2,he x y hy]
    apply forall_congr'
    intro l
    have h := (sub x hy).iso ((f x).val l) z
    rw [(sub x hy).col,inner_neg_left] at h
    rw [← h,neg_eq_zero]
    rfl

private def inducedMetric (E : VBundle ℝ X) (a : ∀ x, E.E x →ₗ[ℝ] Ambient ℝ N)
    (ha : Continuous (fun z : E.Total => a z.1 z.2)) (inj : ∀ x, Function.Injective (a x)) :
    E.Metric where
  inner x v w := inner ℝ (a x v) (a x w)
  symm x v w := by simp [real_inner_comm (a x v) (a x w)]
  add x v w u := by rw [map_add,inner_add_right]
  smul x v r w := by rw [map_smul,inner_smul_right]
  pos x v h := by
    have hn : a x v ≠ 0 := fun he => h (inj x (he.trans (map_zero _).symm))
    simpa using (real_inner_self_pos.mpr hn)
  continuous := by
    have d := (FiberBundle.Prod.isInducing_diag E.F E.E E.F E.E).continuous
    exact (ha.comp d.fst).inner (ha.comp d.snd)

private theorem compute [CWStructure X] (p : X) (x : V ℝ N (j+1))
    (f : PointedMap _ _ p (drop x)) (χ : C(Disk i,X)) (hi : 2 ≤ i)
    (sk : skeletonLT X i = {p}) (cell : ∃ c : Cell X i, characteristic X i c = χ)
    (E : VBundle ℝ X) (r : i = E.rank) (a : ∀ y, E.E y →ₗ[ℝ] Ambient ℝ N)
    (ha : Continuous (fun z : E.Total => a z.1 z.2))
    (span : ∀ y, Function.Injective (a y) ∧ ∀ w, w ∈ LinearMap.range (a y) ↔
      ∀ l, inner ℝ ((f.map y).val l) w = 0)
    (st : Nonempty ((E.sum (VBundle.trivial ℝ X j)).Iso (VBundle.trivial ℝ X N))) :
    ∃ (A : Family i N) (b : C(S i,S i)) (d : ℤ),
      DiskFrame f.map χ A ∧ Obstruction x A b ∧ Degree b d ∧ EulerValue f.map p χ A d := by
  subst i
  obtain ⟨c,rfl⟩ := cell
  let g := inducedMetric E a ha (fun y => (span y).1)
  have eq (z : skeletonLT X E.rank) : z.val = p := by
    exact (Set.ext_iff.mp sk z.val).mp z.property
  have : Subsingleton (↥(skeletonLT X E.rank)) :=
    ⟨fun z w => Subtype.ext ((eq z).trans (eq w).symm)⟩
  have mem (z : skeletonLT X E.rank) : last x ∈ LinearMap.range (a z.val) := by
    rw [(span z.val).2,eq z,f.point]
    exact (last_mem x).2
  choose v hv using mem
  have unit : UnitOn E g v := by
    refine ⟨continuous_of_discreteTopology,fun z => ?_⟩
    change inner ℝ (a _ (v z)) (a _ (v z)) = 1
    rw [hv,real_inner_self_eq_norm_sq,(last_mem x).1,one_pow]
  -- Use one orientation system to choose coordinates for the whole argument.
  obtain ⟨O⟩ := (EulerOb.skeleton E hi).2.1
  obtain ⟨_,_,_,H⟩ := EulerOb.primary E hi O
  obtain ⟨s,_,_,hs,_,_,_,_,cells'⟩ := H g v unit
  obtain ⟨⟨e⟩,he⟩ := cells' c
  obtain ⟨u,d,hu,hd,_,_⟩ := he e
  let A : Family E.rank N := fun y => (a _).comp (e.frame y).toLinearEquiv.toLinearMap
  have frame : DiskFrame f.map (chi E c) A := by
    refine ⟨ha.comp e.forward,fun y => ⟨(span _).1.comp (e.frame y).injective,fun w => ?_⟩⟩
    rw [← (span _).2]
    exact ⟨fun ⟨b,h⟩ => ⟨e.frame y b,h⟩,fun ⟨b,h⟩ =>
      ⟨(e.frame y).symm b,(congrArg (a _) ((e.frame y).apply_symm_apply b)).trans h⟩⟩
  refine ⟨A,boundary u,d,frame,?_,hd,?_⟩
  · intro z
    let t := boundaryInclusion E.rank z
    let w := v (attachingMap _ c z)
    have hx : a _ w = last x := hv (attachingMap _ c z)
    have hn : (e.frame t).symm w ≠ 0 := by
      intro h
      have hw := (e.frame t).symm.injective (h.trans (map_zero _).symm)
      have h0 : last x = 0 := hx.symm.trans ((congrArg (a _) hw).trans (map_zero _))
      have := (last_mem x).1
      simp [h0] at this
    have hz : u.map t = (e.frame t).symm w := (hu t).trans
      (congrArg (e.frame t).symm (hs.2 (attachingMap _ c z)))
    have val : (boundary u z).val = ‖(e.frame t).symm w‖⁻¹ • (e.frame t).symm w :=
      congrArg (fun q : DiskSpec.E E.rank => ‖q‖⁻¹ • q) hz
    rw [val]
    refine ⟨‖(e.frame t).symm w‖,norm_pos_iff.mpr hn,?_⟩
    change ‖(e.frame t).symm w‖ • a _ (e.frame t
      (‖(e.frame t).symm w‖⁻¹ • (e.frame t).symm w)) = last x
    rw [map_smul,map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn),
      ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  · refine ⟨inferInstance,E,rfl,a,sk,ha,span,st,c,e,rfl,fun _ _ => rfl,⟨O⟩,?_⟩
    intro O'
    obtain ⟨k,hk,ht,H'⟩ := EulerOb.primary E hi O'
    obtain ⟨s',b,l,hs',hb,hl,_,_,cells''⟩ := H' g v unit
    obtain ⟨u',d',hu',hd',_,reads⟩ := (cells'' c).2 e
    -- Both extensions equal the given section at every point of the rim.
    have same : boundary u' = boundary u := by
      ext1 z
      apply Subtype.ext
      let t := boundaryInclusion E.rank z
      have eqs := (hs'.2 (attachingMap _ c z)).trans (hs.2 (attachingMap _ c z)).symm
      exact congrArg (fun q : DiskSpec.E E.rank => ‖q‖⁻¹ • q)
        ((hu' t).trans ((congrArg (e.frame t).symm eqs).trans (hu t).symm))
    rw [same] at hd'
    have dd := Degree.unique (by omega : 0 < E.rank) hd' hd
    subst d'
    exact ⟨k,b,l,hk,ht,⟨by omega,hb⟩,hl,reads⟩

theorem sphereComputationTheorem : sphereEulerType := by
  intro N j n hN x p f χ hq hr hs
  obtain ⟨cw,sk,cell⟩ := presented p χ hq hr hs
  obtain ⟨a⟩ := atlas f.map hN
  exact compute p x f χ (by omega) sk cell a.bundle
    (show finrank ℝ (DiskSpec.E (n+2)) = n+2 from finrank_euclideanSpace_fin).symm a.incl a.cont
    (fun y => ⟨Function.LeftInverse.injective (g := a.B y y) (a.ba y y (a.mem y)),
      a.range y y (a.mem y)⟩) ⟨a.stable⟩

end JointTopology.Bundles.Stages.Connecting

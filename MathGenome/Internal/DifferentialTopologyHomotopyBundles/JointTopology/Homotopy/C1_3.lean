import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_2
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.CubeCollar
namespace JointTopology.Homotopy.C1_3
open HRel.Spec C1_2.Spec Spec

open private paste continuous_paste paste_boundary paste_zero expand remainingTime
  remainingTime_zero remainingTime_one remainingTime_zero_right remainingTime_one_right
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Set X} {x y z : A}

abbrev Box (n : ℕ) := UnitCube n × I
def half (p : Box n) : UnitCube (n+1) :=
  snoc (p.1, ⟨p.2 / (2:ℝ), by
    constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

def tent (t : I) : I := Set.projIcc 0 1 zero_le_one (min (2*t : ℝ) (2-2*t))
def foldBox (p : UnitCube (n+1)) : Box n :=
  (fun i => p i.castSucc, tent (p (Fin.last n)))

lemma chalf : Continuous (@half n) := by
  apply C1_2.snocContinuous.comp
  fun_prop

lemma cfold : Continuous (@foldBox n) := by
  have ht : Continuous tent := continuous_projIcc.comp (by fun_prop)
  exact (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (ht.comp (continuous_apply _))

lemma unhalf (p : Box n) : foldBox (half p) = p := by
  simp only [foldBox,half,snoc,Fin.snoc_castSucc,Fin.snoc_last,tent]
  rw [min_eq_left (by linarith [p.2.property.2]), mul_div_cancel₀, Set.projIcc_of_mem _ p.2.property]
  all_goals norm_num

lemma halfJ (p : Box n) (hp : p ∈ J n) : half p ∈ CubeBoundary (n+1) := by
  apply C1_2.snocBoundary
  left
  rcases hp with h|h
  · exact Or.inl h
  · right
    exact Subtype.ext (by simp [h])

lemma foldJ (p : UnitCube (n+1)) (hp : p ∈ CubeBoundary (n+1)) : foldBox p ∈ J n := by
  obtain ⟨i,hi⟩ := hp
  cases i using Fin.lastCases with
  | cast j => exact Or.inl ⟨j,hi⟩
  | last =>
    right
    change tent _ = 0
    rcases hi with h|h <;> rw [h] <;> norm_num [tent]

lemma foldTop (s : I) (p : Box n) (hp : p ∈ T n) :
    foldBox (expand s (half p)) ∈ T n := by
  change p.2 = 1 at hp
  change tent _ = 1
  simp only [expand,half,snoc,Fin.snoc_last,hp,show ((1:I):ℝ) = 1 from rfl]
  have e : (1/2 - (s : ℝ)/4)/(1-s/2) = 1/2 := by
    apply (div_eq_iff (by linarith [s.property.2])).mpr
    ring
  rw [e]
  norm_num [tent, Set.projIcc]

def collar (c : I → I) (f : I × Box n → X) (g : I × I → A) (p : I × Box n) :=
  paste c (fun q => f (q.1, foldBox q.2)) (fun q => (g q).val) (p.1, half p.2)

lemma collarData (c : I → I) (f : I × Box n → X) (g : I × I → A)
    (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t p, p ∈ J n → f (t,p) = (g (t,0)).val)
    (k : ∀ t p, p ∈ T n → f (t,p) ∈ A) :
    Continuous (collar c f g) ∧
    (∀ t p, p ∈ J n → collar c f g (t,p) = (g (t,c t)).val) ∧
    ∀ t p, p ∈ T n → collar c f g (t,p) ∈ A := by
  have hl := fun t p hp => h t (foldBox p) (foldJ p hp)
  refine ⟨(continuous_paste c _ _ hc
    (hf.comp (continuous_fst.prodMk (cfold.comp continuous_snd))) hg.subtype_val hl).comp
      (continuous_fst.prodMk (chalf.comp continuous_snd)), ?_, ?_⟩
  · exact fun t p hp => paste_boundary c _ _ hl t _ (halfJ p hp)
  · intro t p hp
    unfold collar paste
    split
    · exact k _ _ (foldTop _ p hp)
    · exact (g _).property

def push (d : Path x y) (a : relativeCube n A x) : relativeCube n A y := by
  obtain ⟨hc,hj,ht⟩ := collarData id (fun p => a.val p.2) (fun p => d p.2)
    continuous_id (a.val.continuous.comp continuous_snd) (d.continuous.comp continuous_snd)
    (fun _ p hp => (a.property.1 p hp).trans (congrArg Subtype.val d.source.symm))
    (fun _ _ hp => a.property.2 hp)
  exact ⟨⟨_,hc.comp (continuous_const (y := (1:I)) |>.prodMk continuous_id)⟩,
    fun p hp => (hj 1 p hp).trans (congrArg Subtype.val d.target), fun _ hp => ht 1 _ hp⟩

def move (d : Path x y) (a : relativeCube n A x) : Moving d a (push d a) where
  toFun := collar id (fun p => a.val p.2) (fun p => d p.2)
  continuous_toFun := (collarData id _ _ continuous_id
    (a.val.continuous.comp continuous_snd) (d.continuous.comp continuous_snd)
    (fun _ p hp => (a.property.1 p hp).trans (congrArg Subtype.val d.source.symm))
    (fun _ _ hp => a.property.2 hp)).1
  map_zero_left p := by
    unfold collar
    rw [paste_zero _ _ _ 0 rfl, unhalf]
  map_one_left _ := rfl
  trace t := by
    have h := (collarData id _ _ continuous_id
      (a.val.continuous.comp continuous_snd) (d.continuous.comp continuous_snd)
      (fun _ p hp => (a.property.1 p hp).trans (congrArg Subtype.val d.source.symm))
      (fun _ _ hp => a.property.2 hp)).2
    exact ⟨h.1 t,fun _ hp => h.2 t _ hp⟩

lemma comparePush {w : A} {a : relativeCube n A x} {b : relativeCube n A w}
    {d : Path x y} {e : Path w y} (H : a.val.Homotopy b.val)
    (g : I × I → A) (hg : Continuous g)
    (h0 : ∀ r, g (0,r) = d r) (h1 : ∀ r, g (1,r) = e r)
    (hy : ∀ t, g (t,1) = y)
    (h : ∀ t, admissible n A (g (t,0)) (H.curry t)) :
    cls (push d a) = cls (push e b) := by
  obtain ⟨hc,hj,ht⟩ := collarData (fun _ => 1) H g continuous_const H.continuous hg
    (fun t => (h t).1) (fun t _ hp => (h t).2 hp)
  apply Quotient.sound
  refine ⟨{
    toFun := collar (fun _ => 1) H g
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := ?_
    prop' := fun t => ⟨fun p hp => (hj t p hp).trans (congrArg Subtype.val (hy t)),
      fun _ hp => ht t _ hp⟩ }⟩
  · intro p
    change collar _ _ _ (0,p) = collar id (fun q => a.val q.2) (fun q => d q.2) (1,p)
    unfold collar paste
    simp only [id_eq,H.apply_zero,h0]
  · intro p
    change collar _ _ _ (1,p) = collar id (fun q => b.val q.2) (fun q => e q.2) (1,p)
    unfold collar paste
    simp only [id_eq,H.apply_one,h1]

def send (d : Path x y) : relativePi n A x → relativePi n A y :=
  Quotient.lift (fun a => cls (push d a)) (by
    rintro a b ⟨H⟩
    exact comparePush H.toHomotopy (fun p => d p.2) (d.continuous.comp continuous_snd)
      (fun _ => rfl) (fun _ => rfl) (fun _ => d.target)
      (fun t => by rw [d.source]; exact H.prop t))

lemma moved {d : Path x y} {a : relativeCube n A x} {b : relativeCube n A y}
    (H : Moving d a b) : send d (cls a) = cls b := by
  have eq : cls b = cls (push (Path.refl y) b) :=
    Quotient.sound (show ContinuousMap.HomotopicWith _ _ _ from
      ⟨⟨(move (Path.refl y) b).toHomotopy,(move (Path.refl y) b).trace⟩⟩)
  refine Eq.trans ?_ eq.symm
  exact comparePush (d := d) (a := a) H.toHomotopy (fun p => d (remainingTime p.1 p.2))
    (d.continuous.comp (by unfold remainingTime; fun_prop))
    (fun r => by rw [remainingTime_zero]) (fun r => by rw [remainingTime_one]; exact d.target)
    (fun t => by rw [remainingTime_one_right]; exact d.target)
    (fun t => by rw [remainingTime_zero_right]; exact H.trace t)

lemma back (d : Path x y) (a : relativePi n A x) : send d.symm (send d a) = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    exact moved (a := push d a) (b := a) (d := d.symm)
      ⟨(move d a).toHomotopy.symm,fun t => (move d a).trace (unitInterval.symm t)⟩

def changePoint (d : Path x y) : relativePi n A x ≃ relativePi n A y where
  toFun := send d
  invFun := send d.symm
  left_inv := back d
  right_inv a := by simpa only [Path.symm_symm] using back d.symm a

theorem existence : Spec.existence.{u} := by
  constructor
  · intro X _ x y d n
    obtain ⟨E,hE⟩ := higherBasepointTransport n X x y d
    exact ⟨⟨E,fun a b H => hE a b ⟨H⟩,fun F hF =>
      higherBasepointTransportUnique n X x y d F E (fun a b H => hF a b H.some) hE⟩,
      movingCubeLift n X x y d⟩
  intro X _ A x y d n
  refine ⟨⟨changePoint d,fun _ _ H => moved H,?_⟩,fun a => ⟨_,⟨move d a⟩⟩⟩
  intro F hF
  apply Equiv.ext
  intro a
  exact Quotient.inductionOn a fun b => hF b _ (move d b)

lemma relTrans {d : Path x y} {e : Path y z} {a : relativeCube n A x}
    {b : relativeCube n A y} {c : relativeCube n A z}
    (H : Moving d a b) (K : Moving e b c) : Nonempty (Moving (d.trans e) a c) := by
  refine ⟨⟨H.toHomotopy.trans K.toHomotopy,fun t => ⟨?_,?_⟩⟩⟩
  · intro p hp
    change (H.toHomotopy.trans K.toHomotopy) (t,p) = ((d.trans e) t).val
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    dsimp only
    split_ifs
    · exact (H.trace _).1 p hp
    · exact (K.trace _).1 p hp
  · intro p hp
    change (H.toHomotopy.trans K.toHomotopy) (t,p) ∈ A
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (H.trace _).2 hp
    · exact (K.trace _).2 hp

lemma absPath {x y : X} {d e : Path x y} (h : d.Homotopy e) (a : CubeMap (n+1) x) :
    cubeClass (cube d a) = cubeClass (cube e a) := by
  apply (higherClassEquality _ _ _ _ _).mpr
  have seam : ∀ t z, z ∈ CubeBoundary (n+1) → a.val z = h (t,0) :=
    fun t z hz => (a.property z hz).trans (h.source t).symm
  refine ⟨{
    toFun := paste (fun _ => 1) (fun p => a.val p.2) h
    continuous_toFun := continuous_paste _ _ _ continuous_const
      (a.val.continuous.comp continuous_snd) h.continuous seam
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    change (if _ then _ else h (0,_)) = (if _ then _ else _)
    dsimp only [id_eq]
    rw [h.apply_zero]
    rfl
  · intro z
    change (if _ then _ else h (1,_)) = (if _ then _ else _)
    dsimp only [id_eq]
    rw [h.apply_one]
    rfl
  · intro t z hz
    exact (paste_boundary (fun _ => 1) (fun p => a.val p.2) h seam t z hz).trans
      ((h.target t).trans ((cube d a).property z hz).symm)

theorem action : Spec.action.{u} := by
  intro X _ n
  constructor
  · intro x y z d e E F hE hF
    refine ⟨?_,?_,?_⟩
    · intro a b H
      exact (higherClassEquality _ _ _ _ _).mpr
        ⟨⟨H.toHomotopy,fun t p hp => (H.boundary t p hp).trans (a.property p hp).symm⟩⟩
    · intro a b H
      let K := lift d a
      let L := lift e (cube d a)
      have M : MovingCubeHomotopy (d.trans e) a (cube e (cube d a)) := by
        refine ⟨K.toHomotopy.trans L.toHomotopy,?_⟩
        intro t p hp
        rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
        dsimp only
        split_ifs
        · exact K.boundary _ p hp
        · exact L.boundary _ p hp
      change F (E _) = _
      rw [hE _ _ K,hF _ _ L]
      exact (class_eq_of_moving M).symm.trans (class_eq_of_moving H)
    · rintro d' ⟨h⟩ a b H
      exact (hE a _ (lift d a)).trans ((absPath h a).trans (class_eq_of_moving H))
  intro A x y z d e E F hE hF
  refine ⟨?_,?_,?_⟩
  · intro a b H
    exact Quotient.sound (show ContinuousMap.HomotopicWith _ _ _ from ⟨⟨H.toHomotopy,H.trace⟩⟩)
  · intro a b H
    change F (E _) = _
    rw [hE _ _ (move d a),hF _ _ (move e (push d a))]
    exact (moved (relTrans (move d a) (move e (push d a))).some).symm.trans (moved H)
  · rintro d' ⟨h⟩ a b H
    rw [hE _ _ (move d a)]
    refine Eq.trans ?_ (moved H)
    exact comparePush (b := a) (e := d') (ContinuousMap.Homotopy.refl a.val)
      h h.continuous h.apply_zero h.apply_one h.target
      (fun t => by rw [h.source]; exact a.property)

theorem naturality : Spec.naturality.{u,v} := by
  intro X Y _ _ k n
  constructor
  · intro x y d E F hE hF a
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    let H := lift d a
    rw [hE _ _ H]
    symm
    apply hF (cubeMap ⟨k,rfl⟩ a) (cubeMap ⟨k,rfl⟩ (cube d a))
    exact ⟨(ContinuousMap.Homotopy.refl k).comp H.toHomotopy,
      fun t p hp => congrArg k (H.boundary t p hp)⟩
  intro A B h x y d r E F hE hF a
  induction a using Quotient.inductionOn with
  | _ a =>
    let H := move d a
    change induced _ _ _ _ (E (cls a)) = _
    rw [hE _ _ H]
    symm
    apply hF (C1_2.post (y := r x) k h rfl a) (C1_2.post (y := r y) k h rfl (push d a))
    exact ⟨(ContinuousMap.Homotopy.refl k).comp H.toHomotopy,
      fun t => admissible_comp k h (y := r (d t)) rfl (H.trace t)⟩

def movingTop {d : Path x y} {a : relativeCube n A x} {b : relativeCube n A y}
    (H : Moving d a b) : MovingCubeHomotopy d (topFace a) (topFace b) where
  toFun p := ⟨H.toHomotopy (p.1,p.2,1), (H.trace p.1).2 (show (p.2,1) ∈ T n from rfl)⟩
  continuous_toFun := (H.toHomotopy.continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).subtype_mk _
  map_zero_left _ := Subtype.ext (H.toHomotopy.apply_zero _)
  map_one_left _ := Subtype.ext (H.toHomotopy.apply_one _)
  boundary t p hp := Subtype.ext ((H.trace t).1 (p,1) (Or.inl hp))

def join (i : Fin n) (a b : relativeCube n A x) : relativeCube n A x :=
  C1_2.uncurry (GenLoop.transAt i (C1_2.curry a) (C1_2.curry b))

lemma joined (i : Fin n) (a b : relativeCube n A x) : product i a b (join i a b) := by
  intro p t
  change (HCG.forgetK ((if _ then _ else _) : P A x)).val t = _
  split_ifs <;> rfl

def joinMoving (i : Fin n) {d : Path x y} {a b : relativeCube n A x}
    {a' b' : relativeCube n A y} (H : Moving d a a') (K : Moving d b b') :
    Moving d (join i a b) (join i a' b') where
  toFun p := if (p.2.1 i : ℝ) ≤ 1/2 then
    H.toHomotopy (p.1, Function.update p.2.1 i (Set.projIcc 0 1 zero_le_one (2*p.2.1 i)),p.2.2)
    else K.toHomotopy (p.1, Function.update p.2.1 i (Set.projIcc 0 1 zero_le_one (2*p.2.1 i-1)),p.2.2)
  continuous_toFun := by
    apply continuous_if_le (by fun_prop) continuous_const
    · exact (H.toHomotopy.continuous.comp (continuous_fst.prodMk
        ((continuous_snd.fst.update i (continuous_projIcc.comp (by fun_prop))).prodMk
          continuous_snd.snd))).continuousOn
    · exact (K.toHomotopy.continuous.comp (continuous_fst.prodMk
        ((continuous_snd.fst.update i (continuous_projIcc.comp (by fun_prop))).prodMk
          continuous_snd.snd))).continuousOn
    · intro p hp
      change (p.2.1 i : ℝ) = 1/2 at hp
      refine ((H.trace p.1).1 (_,p.2.2) (Or.inl ⟨i,Or.inr ?_⟩)).trans
        ((K.trace p.1).1 (_,p.2.2) (Or.inl ⟨i,Or.inl ?_⟩)).symm
      · norm_num [Function.update_self,hp]
      · norm_num [Function.update_self,hp]
  map_zero_left p := by
    rw [joined i a b p.1 p.2]
    split_ifs
    · exact H.toHomotopy.apply_zero _
    · exact K.toHomotopy.apply_zero _
  map_one_left p := by
    rw [joined i a' b' p.1 p.2]
    split_ifs
    · exact H.toHomotopy.apply_one _
    · exact K.toHomotopy.apply_one _
  trace t := by
    let c : relativeCube n A (d t) := ⟨_,H.trace t⟩
    let f : relativeCube n A (d t) := ⟨_,K.trace t⟩
    refine (show ∀ g : C(Box n,X), (∀ p, g p = (join i c f).val p) →
      admissible n A (d t) g from fun g hg => by
        rw [ContinuousMap.ext hg]
        exact (join i c f).property) _ ?_
    exact fun p => (joined i c f p.1 p.2).symm

theorem compatibility : Spec.compatibility.{u} := by
  intro X _ A x y d
  refine ⟨?_,?_,?_⟩
  · intro n E hE
    let a : relativeCube n A x :=
      ⟨ContinuousMap.const _ x.val, fun _ _ => rfl, fun _ _ => x.property⟩
    let b : relativeCube n A y :=
      ⟨ContinuousMap.const _ y.val, fun _ _ => rfl, fun _ _ => y.property⟩
    apply hE a b
    exact {
      toFun := fun p => (d p.1).val
      continuous_toFun := (d.continuous.comp continuous_fst).subtype_val
      map_zero_left := fun _ => congrArg Subtype.val d.source
      map_one_left := fun _ => congrArg Subtype.val d.target
      trace := fun t => ⟨fun _ _ => rfl,fun _ _ => (d t).property⟩ }
  · intro E hE a
    induction a using Quotient.inductionOn with
    | _ a =>
      change endpoint (E (cls a)) = _
      rw [hE _ _ (move d a)]
      symm
      exact ZerothHomotopy.sound ((movingTop (move d a)).toHomotopy.evalAt 0)
  intro n E hE
  constructor
  · intro F hF a
    induction a using Quotient.inductionOn with
    | _ a =>
      change boundary n (E (cls a)) = _
      rw [hE _ _ (move d a)]
      exact (hF _ _ (movingTop (move d a))).symm
  intro G D hg hd a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change E (cls a * cls b) = E (cls a) * E (cls b)
      rw [← C1_2.mulOfProduct hg (joined 0 a b),hE _ _ (move d a),hE _ _ (move d b),
        hE _ _ (joinMoving 0 (move d a) (move d b))]
      exact C1_2.mulOfProduct hd (joined 0 _ _)

end JointTopology.Homotopy.C1_3

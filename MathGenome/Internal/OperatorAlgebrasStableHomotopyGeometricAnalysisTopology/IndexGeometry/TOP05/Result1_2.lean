import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_10
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Cofiber
open CofiberSpec Spaces
variable {A X B Y : BasedSpace.{u}}
set_option maxHeartbeats 800000

lemma coneInd (f : BasedMap A X) {P : mappingCone f → Prop}
    (l : ∀ x, P (coneInclusion f x)) (r : ∀ t a, P (coneCylinder f (t,a))) (z) : P z := by
  induction z using Quot.ind with
  | _ w => rcases w with x|⟨t,a⟩
           · exact l x
           · exact r t a

lemma susInd (X : BasedSpace.{u}) {P : suspension X → Prop}
    (h : ∀ t x, P (suspMk X t x)) (z) : P z := by
  induction z using Quot.ind with
  | _ w => exact h w.1 w.2

def glue (f : BasedMap A X) (b : BasedMap X Y) (v : C(I × A,Y))
    (h₀ : ∀ a, v (0,a) = b (f a)) (h₁ : ∀ a, v (1,a) = Y.point)
    (hp : ∀ t, v (t,A.point) = Y.point) : BasedMap (mappingCone f) Y := by
  let w : C(X ⊕ (I × A),Y) :=
    ⟨Sum.elim b.hom v,continuous_sumElim.mpr ⟨b.hom.continuous,v.continuous⟩⟩
  have hw : ∀ x y, coneRel f x y → w x = w y := by
    intro x y e
    cases e with
    | bottom a => exact h₀ a
    | top a => exact (h₁ a).trans b.point_eq.symm
    | base t => exact (hp t).trans b.point_eq.symm
  exact ⟨⟨Quot.lift w hw,continuous_quot_lift _ w.continuous⟩,b.point_eq⟩

def family (f : BasedMap A X) (b : C(I × X,Y)) (v : C(I × I × A,Y))
    (h₀ : ∀ s a, v (s,0,a) = b (s,f a)) (h₁ : ∀ s a, v (s,1,a) = b (s,X.point))
    (hp : ∀ s t, v (s,t,A.point) = b (s,X.point)) : C(I × mappingCone f,Y) := by
  let c : C(I × (X ⊕ (I × A)), Y) :=
    ⟨fun p => p.2.elim (fun x => b (p.1,x)) (fun q => v (p.1,q)),
      ((continuous_sumElim.2 ⟨b.continuous,v.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x | x⟩ <;> rfl)⟩
  exact liftInterval c (by
    intro s _ _ e
    cases e with
    | bottom a => exact h₀ s a
    | top a => exact h₁ s a
    | base t => exact hp s t)

def boundary (f : BasedMap A X) : BasedMap (mappingCone f) (suspension A) :=
  glue f (.const _ _) ⟨_,continuous_suspMk A⟩ (fun _ => suspMk_eq_point (.inl rfl))
    (fun _ => suspMk_eq_point (.inr (.inl rfl))) (fun _ => suspMk_eq_point (.inr (.inr rfl)))

lemma rel {a b : BasedMap X Y} (H : C(I × X,Y))
    (h₀ : ∀ x, H (0,x) = a x) (h₁ : ∀ x, H (1,x) = b x)
    (hp : ∀ s, H (s,X.point) = Y.point) : cls a = cls b := by
  apply Quotient.sound
  refine ⟨{ toContinuousMap := H, map_zero_left := h₀, map_one_left := h₁, prop' := ?_ }⟩
  rintro s _ (rfl : _ = X.point)
  exact (hp s).trans a.point_eq.symm

lemma hom {a b : BasedMap X Y} (h : cls a = cls b) :
    a.hom.HomotopicRel b.hom {X.point} := Quotient.exact h

lemma exactOf (f : BasedMap A X) (g : BasedMap X B)
    (zero : ∀ (Y : BasedSpace.{u}) (c : BasedMap B Y),
      cls ((c.comp g).comp f) = cls (.const _ _))
    (lift : ∀ (Y : BasedSpace.{u}) (b : BasedMap X Y),
      (b.comp f).hom.HomotopicRel (ContinuousMap.const _ Y.point) {A.point} →
      ∃ c : BasedMap B Y, cls (c.comp g) = cls b) : Exact f g := by
  intro Y
  refine ⟨rfl,rfl,fun b => ⟨?_,?_⟩⟩
  · induction b using Quotient.inductionOn with
    | _ b =>
      intro h
      obtain ⟨c,hc⟩ := lift Y b (Quotient.exact h)
      exact ⟨cls c,hc⟩
  · rintro ⟨c,rfl⟩
    induction c using Quotient.inductionOn with
    | _ c => exact zero Y c

lemma first (f : BasedMap A X) : Exact f (coneInclusion f) := by
  apply exactOf
  · intro Y c
    apply rel (c.hom.comp (coneCylinder f))
    · intro a
      rw [ContinuousMap.comp_apply,coneCylinder_zero]; rfl
    · intro a
      rw [ContinuousMap.comp_apply,coneCylinder_one]; exact c.point_eq
    · intro t
      rw [ContinuousMap.comp_apply,coneCylinder_point]; exact c.point_eq
  · rintro Y b ⟨H⟩
    exact ⟨glue f b H.toHomotopy.toContinuousMap (fun a => H.apply_zero a)
      (fun a => H.apply_one a) (fun t => (H.eq_fst t (Set.mem_singleton _)).trans
        ((congrArg b f.point_eq).trans b.point_eq)),rfl⟩

lemma susZero (X : BasedSpace.{u}) (x : X) : suspMk X 0 x = (suspension X).point :=
  suspMk_eq_point (.inl rfl)
lemma susOne (X : BasedSpace.{u}) (x : X) : suspMk X 1 x = (suspension X).point :=
  suspMk_eq_point (.inr (.inl rfl))
lemma susPt (X : BasedSpace.{u}) (t : I) : suspMk X t X.point = (suspension X).point :=
  suspMk_eq_point (.inr (.inr rfl))

theorem commute : CofiberSpec.commute.{u} := by
  intro A X f
  let g := suspMap f
  let l : C(I × X,mappingCone g) := (coneInclusion g).hom.comp ⟨_,continuous_suspMk X⟩
  let v : C(I × I × A,mappingCone g) :=
    ⟨fun p => coneCylinder g (p.2.1,suspMk A p.1 p.2.2),
      (coneCylinder g).continuous.comp (continuous_snd.fst.prodMk
        ((continuous_suspMk A).comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  have lp (t : I) : l (t,X.point) = (mappingCone g).point :=
    (congrArg (coneInclusion g) (susPt X t)).trans (coneInclusion g).point_eq
  let w := family f l v (fun t a => coneCylinder_zero g (suspMk A t a))
    (fun t a => (coneCylinder_one g _).trans (lp t).symm)
    (fun t s => by
      change coneCylinder g (s,suspMk A t A.point) = _
      rw [susPt,coneCylinder_point,lp])
  let F := suspDesc (X := mappingCone f) (Y := mappingCone g) w (by
    rintro ⟨t,z⟩ h
    change t = 0 ∨ t = 1 ∨ z = (mappingCone f).point at h
    rcases or_assoc.mpr h with ht|rfl
    · clear h; revert z
      apply coneInd
      · intro x
        exact (congrArg (coneInclusion g) (suspMk_eq_point (ht.imp_right Or.inl))).trans
          (coneInclusion g).point_eq
      · intro s a
        change coneCylinder g (s,suspMk A t a) = _
        rw [suspMk_eq_point (ht.imp_right Or.inl),coneCylinder_point]
    · exact lp t)
  let d : C(I × I × A,suspension (mappingCone f)) :=
    ⟨fun p => suspMk _ p.2.1 (coneCylinder f (p.1,p.2.2)),
      (continuous_suspMk _).comp (continuous_snd.fst.prodMk
        ((coneCylinder f).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  have hd (s t : I) (a : A) (h : t = 0 ∨ t = 1 ∨ a = A.point) :
      d (s,t,a) = (suspension (mappingCone f)).point := by
    change suspMk _ t (coneCylinder f (s,a)) = _
    rcases or_assoc.mpr h with h|rfl
    · exact suspMk_eq_point (h.imp_right Or.inl)
    rw [coneCylinder_point,susPt]
  let D : C(I × suspension A,suspension (mappingCone f)) :=
    liftInterval d (fun s a b h => (hd s _ _ h.1).trans (hd s _ _ h.2).symm)
  let R := glue g (suspMap (coneInclusion f)) D (by
    apply susInd
    intro t a
    exact congrArg (suspMk _ t) (coneCylinder_zero f a)) (by
    apply susInd
    intro t a
    exact (congrArg (suspMk _ t) (coneCylinder_one f a)).trans (susPt _ t))
    (fun s => hd s 0 _ (.inl rfl))
  refine ⟨⟨⟨F,R,?_,?_⟩,F.hom.continuous,R.hom.continuous⟩,F.point_eq,
    fun _ _ => rfl,fun _ _ _ => rfl⟩
  · apply susInd
    intro t
    exact coneInd f (fun _ => rfl) (fun _ _ => rfl)
  · exact coneInd g (susInd X (fun _ _ => rfl)) (fun _ => susInd A (fun _ _ => rfl))

theorem inclusion : CofiberSpec.inclusion.{u} := by
  intro X C D
  let := C.val
  let A := based ↥D.val.carrier ⟨X.point,D.property⟩
  let i : BasedMap A X := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  let Q := based (Quot (collapseRel (· ∈ D.val.carrier))) (Quot.mk _ X.point)
  let p : BasedMap X Q := ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩
  let j := coneInclusion i
  let q := glue i p (ContinuousMap.const _ Q.point)
    (fun a => Quot.sound (show collapseRel (· ∈ D.val.carrier) X.point a.val from
      ⟨D.property,a.property⟩)) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨g,H,he⟩ := P202.Topology.cwHomotopyExtension X (mappingCone i) D.val j.hom
    (ContinuousMap.const _ (mappingCone i).point)
    { toContinuousMap := coneCylinder i
      map_zero_left := coneCylinder_zero i
      map_one_left := coneCylinder_one i }
  have e (s : I) (a : A) : H (s,i a) = coneCylinder i (s,a) := he s a
  have ep (s : I) : H (s,X.point) = (mappingCone i).point :=
    (e s A.point).trans (coneCylinder_point i s)
  have endA (a : A) : g (i a) = (mappingCone i).point :=
    (H.apply_one _).symm.trans ((e 1 a).trans (coneCylinder_one i a))
  let r : BasedMap Q (mappingCone i) :=
    ⟨⟨Quot.lift g (fun x y h => (endA ⟨x,h.1⟩).trans (endA ⟨y,h.2⟩).symm),
      continuous_quot_lift _ g.continuous⟩,endA A.point⟩
  refine ⟨q,r,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · let v : C(I × I × A,mappingCone i) :=
      ⟨fun z => coneCylinder i (max z.1 z.2.1,z.2.2),
        (coneCylinder i).continuous.comp ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
    let L := family i H.toContinuousMap v (fun s a => by
      change coneCylinder i (max s 0,a) = H (s,i a)
      rw [max_eq_left (show 0 ≤ s from s.property.1),e]) (fun s a => by
      change coneCylinder i (max s 1,a) = H (s,X.point)
      rw [max_eq_right (show s ≤ 1 from s.property.2),coneCylinder_one,ep])
      (fun s t => (coneCylinder_point i _).trans (ep s).symm)
    apply ContinuousMap.HomotopicRel.symm
    apply hom (a := .id _) (b := r.comp q)
    apply rel L _ _ ep
    · refine coneInd i (fun x => H.apply_zero x) ?_
      intro t a
      change coneCylinder i (max 0 t,a) = coneCylinder i (t,a)
      rw [max_eq_right (show 0 ≤ t from t.property.1)]
    · refine coneInd i (fun x => H.apply_one x) ?_
      intro t a
      change coneCylinder i (max 1 t,a) = r Q.point
      rw [max_eq_left (show t ≤ 1 from t.property.2),coneCylinder_one,r.point_eq]
  · let L : C(I × Q,Q) := liftInterval (q.hom.comp H.toContinuousMap) (by
      intro s x y h
      change q (H (s,i ⟨x,h.1⟩)) = q (H (s,i ⟨y,h.2⟩))
      exact (congrArg q (e s ⟨x,h.1⟩)).trans (congrArg q (e s ⟨y,h.2⟩)).symm)
    apply ContinuousMap.HomotopicRel.symm
    apply hom (a := .id _) (b := q.comp r)
    apply rel L
    · intro z
      induction z using Quot.ind with
      | _ x => exact congrArg q (H.apply_zero x)
    · intro z
      induction z using Quot.ind with
      | _ x => exact congrArg q (H.apply_one x)
    · exact fun s => (congrArg q (ep s)).trans q.point_eq

def susFamily (F : C(I × I × X,Y))
    (h₀ : ∀ s x, F (s,0,x) = Y.point) (h₁ : ∀ s x, F (s,1,x) = Y.point)
    (hp : ∀ s t, F (s,t,X.point) = Y.point) : C(I × suspension X,Y) := by
  have h (s : I) (p : I × X) (e : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
      F (s,p) = Y.point := by
    rcases p with ⟨t,x⟩
    change t = 0 ∨ t = 1 ∨ x = X.point at e
    rcases e with rfl|rfl|rfl
    · exact h₀ _ _
    · exact h₁ _ _
    · exact hp _ _
  exact liftInterval F (fun s a b e => (h s a e.1).trans (h s b e.2).symm)

abbrev loops (Y : BasedSpace.{u}) := based (Path Y.point Y.point) (Path.refl Y.point)

def adj (b : BasedMap (suspension X) Y) : BasedMap X (loops Y) := by
  let p (x : X) : Path Y.point Y.point :=
    { toFun := fun t => b (suspMk X t x)
      continuous_toFun := b.hom.continuous.comp ((continuous_suspMk X).comp
        (continuous_id.prodMk continuous_const))
      source' := (congrArg b (susZero X x)).trans b.point_eq
      target' := (congrArg b (susOne X x)).trans b.point_eq }
  exact ⟨⟨p,Path.continuous_uncurry_iff.mp (b.hom.continuous.comp
    ((continuous_suspMk X).comp continuous_swap))⟩,
    Path.ext (funext fun t => (congrArg b (susPt X t)).trans b.point_eq)⟩

def unadj (b : BasedMap X (loops Y)) : BasedMap (suspension X) Y := by
  let v : C(X,Path Y.point Y.point) := b.hom
  refine suspDesc ⟨fun p => v p.2 p.1,(v.continuous.comp continuous_snd).eval continuous_fst⟩ ?_
  rintro ⟨t,x⟩ h
  change t = 0 ∨ t = 1 ∨ x = X.point at h
  change v x t = _
  rcases h with rfl|rfl|rfl
  · exact Path.source _
  · exact Path.target _
  · exact congrArg (fun l : Path Y.point Y.point => l t) b.point_eq

lemma adjEq (a b : BasedMap (suspension X) Y) :
    cls a = cls b ↔ cls (adj a) = cls (adj b) := by
  constructor
  · intro e
    obtain ⟨H⟩ := hom e
    have fix (s : I) : H (s,(suspension X).point) = Y.point :=
      (H.eq_fst s (Set.mem_singleton _)).trans a.point_eq
    let F (p : I × X) : Path Y.point Y.point :=
      { toFun := fun t => H (p.1,suspMk X t p.2)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk
          ((continuous_suspMk X).comp (continuous_id.prodMk continuous_const)))
        source' := by rw [susZero]; exact fix _
        target' := by rw [susOne]; exact fix _ }
    refine rel ⟨F,Path.continuous_uncurry_iff.mp (H.continuous.comp
      (continuous_fst.fst.prodMk ((continuous_suspMk X).comp
        (continuous_snd.prodMk continuous_fst.snd))))⟩
      (fun x => Path.ext (funext fun t => H.apply_zero (suspMk X t x)))
      (fun x => Path.ext (funext fun t => H.apply_one (suspMk X t x))) ?_
    intro s
    exact Path.ext (funext fun t => (congrArg (fun z => H (s,z)) (susPt X t)).trans (fix s))
  · intro e
    obtain ⟨H⟩ := hom e
    let v : C(I × X,Path Y.point Y.point) := H.toHomotopy.toContinuousMap
    let w : C(I × I × X,Y) := ⟨fun p => v (p.1,p.2.2) p.2.1,
      (v.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).eval continuous_snd.fst⟩
    have hp (s t : I) : w (s,t,X.point) = Y.point :=
      congrArg (fun p : Path Y.point Y.point => p t)
        ((H.eq_fst s (Set.mem_singleton _)).trans (adj a).point_eq)
    exact rel (susFamily (X := X) (Y := Y) w (fun _ _ => Path.source _)
      (fun _ _ => Path.target _) hp)
      (susInd X fun t x => congrArg (fun p : Path Y.point Y.point => p t) (H.apply_zero x))
      (susInd X fun t x => congrArg (fun p : Path Y.point Y.point => p t) (H.apply_one x))
      (fun s => hp s 0)

lemma suspendExact {f : BasedMap A X} {g : BasedMap X B} (h : Exact f g) :
    Exact (suspMap f) (suspMap g) := by
  apply exactOf
  · intro Y c
    apply (adjEq _ _).mpr
    exact ((h (loops Y)).2.2 (cls ((adj c).comp g))).mpr ⟨cls (adj c),rfl⟩
  · intro Y b hb
    have e := (adjEq (b.comp (suspMap f)) (.const _ _)).mp (Quotient.sound hb)
    obtain ⟨z,hz⟩ := ((h (loops Y)).2.2 (cls (adj b))).mp e
    induction z using Quotient.inductionOn with
    | _ c => exact ⟨unadj c,(adjEq _ _).mpr hz⟩

lemma stages {f : BasedMap A X} {g : BasedMap X B} (h : Exact f g) (n : ℕ) :
    Stages f g n := by
  induction n generalizing A X B with
  | zero => exact h
  | succ n ih => exact ih (suspendExact h)


private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one
private lemma clipVal (s : I) : clip s = s := Set.projIcc_val _ s
private lemma clipZero : clip 0 = 0 := clipVal 0

lemma second (f : BasedMap A X) : Exact (coneInclusion f) (boundary f) := by
  apply exactOf
  · intro Y c
    exact congrArg cls (BasedMap.ext fun _ => c.point_eq)
  rintro Y b ⟨H⟩
  have fix (s : I) : H (s,X.point) = Y.point :=
    (H.eq_fst s (Set.mem_singleton _)).trans b.point_eq
  let v (s t : I) (a : A) :=
    if 2 * (t : ℝ) ≤ s then H (clip (s - 2 * (t : ℝ)), f a)
    else b (coneCylinder f (min t (clip (2 * (t : ℝ) - s)),a))
  have vc : Continuous (fun p : I × I × A => v p.1 p.2.1 p.2.2) := by
    unfold v
    apply Continuous.if_le
    · exact H.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        (f.hom.continuous.comp continuous_snd.snd))
    · exact b.hom.continuous.comp ((coneCylinder f).continuous.comp
        ((continuous_snd.fst.min (continuous_projIcc.comp (by fun_prop))).prodMk continuous_snd.snd))
    · fun_prop
    · fun_prop
    · rintro ⟨s,t,a⟩ h
      change 2 * (t : ℝ) = s at h
      dsimp only
      rw [h,sub_self,clipZero,min_eq_right (show 0 ≤ t from t.property.1),coneCylinder_zero]
      exact H.apply_zero _
  have bot (s : I) (a : A) : v s 0 a = H (s,f a) := by
    simp [v,show (0 : ℝ) ≤ s from s.property.1]
  have top (s : I) (a : A) : v s 1 a = Y.point := by
    have h : 1 ≤ 2 * ((1 : I) : ℝ) - s := by simp; linarith [s.property.2]
    unfold v
    rw [ite_eq_right (by linarith),show clip (2 * ((1 : I) : ℝ) - s) = 1 from
      Set.projIcc_of_right_le _ h,min_self,coneCylinder_one,b.point_eq]
  have pt (s t : I) : v s t A.point = Y.point := by
    unfold v
    split
    · rw [f.point_eq,fix]
    · rw [coneCylinder_point,b.point_eq]
  let L := family f (Y := Y) H.toHomotopy.toContinuousMap ⟨_,vc⟩ bot
    (fun s a => (top s a).trans (fix s).symm) (fun s t => (pt s t).trans (fix s).symm)
  let c := suspDesc (X := A) (Y := Y)
    ⟨fun p => v 1 p.1 p.2,vc.comp (continuous_const.prodMk continuous_id)⟩ (by
      rintro ⟨t,a⟩ h
      change t = 0 ∨ t = 1 ∨ a = A.point at h
      change v 1 t a = _
      rcases h with rfl|rfl|rfl
      · rw [bot]; exact H.apply_one _
      · exact top _ _
      · exact pt _ _)
  refine ⟨c,Eq.symm (rel L (coneInd f (fun x => H.apply_zero x) ?_)
    (coneInd f (fun x => (H.apply_one x).trans c.point_eq.symm) (fun _ _ => rfl)) fix)⟩
  intro t a
  change v 0 t a = b (coneCylinder f (t,a))
  unfold v
  split
  · next h =>
      have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; change 2 * (t : ℝ) ≤ 0 at h; linarith [t.property.1])
      subst t
      simp only [show ((0 : I) : ℝ) = 0 from rfl,mul_zero,sub_zero,clipZero,coneCylinder_zero]
      exact H.apply_zero _
  · have ht : t ≤ clip (2 * (t : ℝ) - ((0 : I) : ℝ)) := by
      have h : (t : ℝ) ≤ 2 * (t : ℝ) - ((0 : I) : ℝ) := by simp; linarith [t.property.1]
      exact (clipVal t).symm.le.trans (Set.monotone_projIcc zero_le_one h)
    rw [min_eq_left ht]

lemma third (f : BasedMap A X) : Exact (boundary f) (suspMap f) := by
  apply exactOf
  · intro Y c
    let b : C(I × X,Y) := c.hom.comp ⟨_,continuous_suspMk X⟩
    have bp (s : I) : b (s,X.point) = Y.point :=
      (congrArg c (susPt X s)).trans c.point_eq
    let v : C(I × I × A,Y) :=
      ⟨fun p => b (max p.1 p.2.1,f p.2.2), b.continuous.comp
        ((continuous_fst.max continuous_snd.fst).prodMk (f.hom.continuous.comp continuous_snd.snd))⟩
    have one (x : X) : b (1,x) = Y.point := (congrArg c (susOne X x)).trans c.point_eq
    let L := family f (Y := Y) b v (fun s a => by
      change b (max s 0,f a) = _
      rw [max_eq_left (show 0 ≤ s from s.property.1)]) (fun s a => by
      change b (max s 1,f a) = _
      rw [max_eq_right (show s ≤ 1 from s.property.2),one,bp]) (fun s t => by
      change b (max s t,f A.point) = _
      rw [f.point_eq,bp,bp])
    refine rel L (coneInd f (fun x => ?_) (fun t a => ?_))
      (coneInd f one (fun t a => ?_)) bp
    · exact ((congrArg c (susZero X x)).trans c.point_eq).trans (c.comp (suspMap f)).point_eq.symm
    · change b (max 0 t,f a) = b (t,f a)
      rw [max_eq_right (show 0 ≤ t from t.property.1)]
    · change b (max 1 t,f a) = Y.point
      rw [max_eq_left (show t ≤ 1 from t.property.2),one]
  rintro Y b ⟨H⟩
  let j := coneInclusion f
  have fix (s : I) : H (s,j X.point) = Y.point :=
    (H.eq_fst s (Set.mem_singleton _)).trans (b.comp (boundary f)).point_eq
  let c := suspDesc (X := X) (Y := Y)
    ⟨fun p => H (p.1,j p.2),H.continuous.comp
      (continuous_fst.prodMk (j.hom.continuous.comp continuous_snd))⟩ (by
    rintro ⟨s,x⟩ h
    change s = 0 ∨ s = 1 ∨ x = X.point at h
    change H (s,j x) = _
    rcases h with rfl|rfl|rfl
    · exact (H.apply_zero _).trans b.point_eq
    · exact H.apply_one _
    · exact fix _)
  let k (s t : I) := min (clip (2 * (s : ℝ))) t
  have k0 (t : I) : k 0 t = 0 := by
    unfold k
    rw [show ((0 : I) : ℝ) = 0 from rfl,mul_zero,clipZero,min_eq_left (show 0 ≤ t from t.property.1)]
  have k1 (t : I) : k 1 t = t := by
    unfold k
    rw [show clip (2 * ((1 : I) : ℝ)) = 1 from Set.projIcc_of_right_le _ (by norm_num),
      min_eq_right (show t ≤ 1 from t.property.2)]
  have kt (s : I) : k s 0 = 0 := min_eq_right (clip _).property.1
  have edge (s : I) (h : 1 ≤ 2 * (s : ℝ)) : k s 1 = 1 := by
    unfold k
    rw [show clip (2 * (s : ℝ)) = 1 from Set.projIcc_of_right_le _ h,min_self]
  let v : C(I × I × A,Y) :=
    ⟨fun p => H (k p.1 p.2.1,coneCylinder f (k (σ p.1) p.2.1,p.2.2)),
      H.continuous.comp (((continuous_projIcc.comp (by fun_prop)).min continuous_snd.fst).prodMk
        ((coneCylinder f).continuous.comp (((continuous_projIcc.comp (by fun_prop)).min
          continuous_snd.fst).prodMk continuous_snd.snd)))⟩
  have vp (s t : I) : v (s,t,A.point) = Y.point := by
    change H (_,coneCylinder f (_,A.point)) = _
    rw [coneCylinder_point]
    exact fix _
  let L := susFamily (X := A) (Y := Y) v (fun s a => by
    change H (k s 0,coneCylinder f (k (σ s) 0,a)) = _
    rw [kt,kt,coneCylinder_zero]
    exact (H.apply_zero _).trans b.point_eq) (fun s a => by
    change H (k s 1,coneCylinder f (k (σ s) 1,a)) = _
    by_cases h : 1 ≤ 2 * (s : ℝ)
    · rw [edge s h]; exact H.apply_one _
    · rw [edge (σ s) (by rw [unitInterval.coe_symm_eq]; linarith),coneCylinder_one]
      exact fix _) vp
  refine ⟨c,Eq.symm (rel L (susInd A fun t a => ?_) (susInd A fun t a => ?_) (fun s => vp s 0))⟩
  · change H (k 0 t,coneCylinder f (k (σ 0) t,a)) = _
    rw [k0,unitInterval.symm_zero,k1]
    exact H.apply_zero _
  · change H (k 1 t,coneCylinder f (k (σ 1) t,a)) = _
    rw [k1,unitInterval.symm_one,k0,coneCylinder_zero]
    rfl

def reflect (X : BasedSpace.{u}) : BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun p => suspMk X (σ p.1) p.2,
    (continuous_suspMk X).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩ (by
    rintro ⟨t,x⟩ h
    change t = 0 ∨ t = 1 ∨ x = X.point at h
    change suspMk X (σ t) x = _
    rcases h with rfl|rfl|rfl
    · rw [unitInterval.symm_zero,susOne]
    · rw [unitInterval.symm_one,susZero]
    · exact susPt _ _)

lemma rev (b : BasedMap (suspension X) Y) :
    (b.comp (reflect X)).comp (reflect X) = b := by
  apply BasedMap.ext
  apply susInd
  intro t x
  change b (suspMk X (σ (σ t)) x) = _
  rw [unitInterval.symm_symm]

theorem sequence : CofiberSpec.sequence.{u} := by
  intro A X f
  let m := (reflect X).comp (suspMap f)
  have pm : Exact (boundary f) m := by
    intro Y
    refine ⟨rfl,rfl,fun b => ?_⟩
    rw [((third f Y).2.2 b)]
    constructor
    · rintro ⟨c,rfl⟩
      induction c using Quotient.inductionOn with
      | _ c =>
        refine ⟨cls (c.comp (reflect X)),?_⟩
        exact congrArg (fun w => pull (suspMap f) Y (cls w)) (rev c)
    · rintro ⟨c,rfl⟩
      exact ⟨pull (reflect X) Y c,by induction c using Quotient.inductionOn; rfl⟩
  have mj : Exact m (suspMap (coneInclusion f)) := by
    intro Y
    refine ⟨rfl,rfl,fun b => ?_⟩
    rw [← ((suspendExact (first f) Y).2.2 b)]
    induction b using Quotient.inductionOn with
    | _ b =>
      rw [show m = (suspMap f).comp (reflect A) from BasedMap.ext (susInd A (fun _ _ => rfl))]
      change cls ((b.comp (suspMap f)).comp (reflect A)) = cls (.const _ _) ↔
        cls (b.comp (suspMap f)) = cls (.const _ _)
      constructor
      · intro e
        rw [← rev (b.comp (suspMap f))]
        exact congrArg (pull (reflect A) Y) e
      · exact fun e => congrArg (pull (reflect A) Y) e
  exact ⟨boundary f,m,⟨fun _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun n =>
    ⟨stages (first f) n,stages (second f) n,stages (third f) n,stages pm n,stages mj n⟩⟩

open JointTopology.Homotopy
open HCG.Spec

private def convertMap (b : BasedMap (suspension X) Y) :
    basedMap (Puppe.S X.point) Y.point :=
  Puppe.unadj ⟨(adj b).hom,(adj b).point_eq⟩

private def recover [CompactlyGeneratedSpace X]
    (b : basedMap (Puppe.S X.point) Y.point) : BasedMap (suspension X) Y :=
  unadj ⟨(Puppe.adj b).val,(Puppe.adj b).property⟩

private lemma converted [CompactlyGeneratedSpace X] (a b : BasedMap (suspension X) Y) :
    cls a = cls b ↔ Puppe.cls (convertMap a) = Puppe.cls (convertMap b) := by
  rw [adjEq]
  constructor
  · exact fun h => Quotient.sound ((Puppe.adjRel _ _).mpr (hom h))
  · exact fun h => Quotient.sound ((Puppe.adjRel _ _).mp (Quotient.exact h))

private lemma recover_eq [CompactlyGeneratedSpace X]
    (b : basedMap (Puppe.S X.point) Y.point) :
    convertMap (recover (X := X) (Y := Y) b) = b :=
  Subtype.ext (ContinuousMap.ext (Puppe.spInd fun _ _ => rfl))

private def iso (X Y : BasedSpace.{u}) [CompactlyGeneratedSpace X] :
    Classes (suspension X) Y ≃ basedClasses (Puppe.S X.point) Y.point := by
  let F : Classes (suspension X) Y → basedClasses (Puppe.S X.point) Y.point :=
    Quotient.lift (fun b => Puppe.cls (convertMap b))
      (fun a b h => (converted a b).mp (Quotient.sound h))
  apply Equiv.ofBijective F
  constructor
  · intro a b
    exact Quotient.inductionOn₂ a b (fun c d => (converted c d).mpr)
  · intro b
    induction b using Quotient.inductionOn with
    | _ b => exact ⟨cls (recover (X := X) (Y := Y) b),
        congrArg Puppe.cls (recover_eq (X := X) (Y := Y) b)⟩

lemma pinchExists (X Y : BasedSpace.{u}) (hx : IsCGWH X) : ∃ G, Pinch X Y G := by
  let : CompactlyGeneratedSpace X := hx.1
  let e := iso X Y
  let := Puppe.suspensionGroup X.point Y.point
  let := e.group
  obtain ⟨h₀,h,_⟩ := Puppe.operations X.point Y.point
  refine ⟨e.group,?_,?_⟩
  · apply e.injective
    change e (cls (.const _ _)) = e (e.symm 1)
    rw [Equiv.apply_symm_apply]
    apply Eq.trans _ h₀
    change Puppe.cls (convertMap (.const (suspension X) Y)) = _
    exact congrArg Puppe.cls (Subtype.ext (ContinuousMap.ext (Puppe.spInd fun _ _ => rfl)))
  intro a b
  obtain ⟨c,hc,hp⟩ := h (convertMap a) (convertMap b)
  refine ⟨recover (X := X) (Y := Y) c,?_,hp⟩
  apply e.injective
  change Puppe.cls (convertMap _) = e (e.symm (e (cls a) * e (cls b)))
  rw [recover_eq,Equiv.apply_symm_apply]
  exact hc

theorem groups : CofiberSpec.groups.{u} := by
  refine ⟨pinchExists,?_⟩
  intro A X f Y G H hG hH
  let := G
  let := H
  refine ⟨⟨⟨pull (suspMap f) Y,?_⟩,?_⟩,rfl⟩
  · rw [← hH.1,← hG.1]; rfl
  intro a b
  refine Quotient.inductionOn₂ a b (fun c d => ?_)
  obtain ⟨z,hz,pz⟩ := hH.2 c d
  obtain ⟨w,hw,pw⟩ := hG.2 (c.comp (suspMap f)) (d.comp (suspMap f))
  change pull (suspMap f) Y (cls c * cls d) =
    cls (c.comp (suspMap f)) * cls (d.comp (suspMap f))
  rw [← hz,← hw]
  apply congrArg cls
  apply BasedMap.ext
  apply susInd
  intro t x
  by_cases h : 2 * (t : ℝ) ≤ 1
  · let r : I := ⟨2 * t,by constructor <;> linarith [t.property.1]⟩
    exact ((pz (f x) t).1 r rfl).trans ((pw x t).1 r rfl).symm
  · let r : I := ⟨2 * t - 1,by constructor <;> linarith [t.property.2]⟩
    exact ((pz (f x) t).2 r rfl).trans ((pw x t).2 r rfl).symm

open private mappingCone_isCG weakHausdorff_quotient compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

namespace Kernel

abbrev Raw (A X : BasedSpace.{u}) := X ⊕ (I × A)
def height : C(Raw A X,I) :=
  ⟨Sum.elim (fun _ => 0) Prod.fst,continuous_sumElim.mpr ⟨continuous_const,continuous_fst⟩⟩
def coord : C(Raw A X,A) :=
  ⟨Sum.elim (fun _ => A.point) Prod.snd,continuous_sumElim.mpr ⟨continuous_const,continuous_snd⟩⟩
def label (f : BasedMap A X) : C(Raw A X,X) :=
  ⟨Sum.elim id (fun p => f p.2),continuous_sumElim.mpr
    ⟨continuous_id,f.hom.continuous.comp continuous_snd⟩⟩

variable (f : BasedMap A X)
def low (z : Raw A X) := height z = 0 ∨ coord z = A.point
def tip (z : Raw A X) := height z = 1 ∨ low z ∧ label f z = X.point
def norm (z : Raw A X) : Raw A X := by
  classical
  exact if low z then .inl (label f z) else if height z = 1 then .inl X.point else z

lemma normLow {z : Raw A X} (h : low z) : norm f z = .inl (label f z) := by
  simp [norm,h]
lemma normHigh {z : Raw A X} (h : height z = 1) : norm f z = .inl X.point := by
  rcases z with x|⟨t,a⟩
  · exact absurd (show (0 : I) = 1 from h) zero_ne_one
  change t = 1 at h
  subst t
  by_cases e : a = A.point
  · subst a
    rw [normLow f (.inr rfl)]
    exact congrArg Sum.inl f.point_eq
  · simp [norm,low,height,coord,e]

lemma normQuot (z : Raw A X) : Quot.mk (coneRel f) (norm f z) = Quot.mk _ z := by
  rcases z with x|⟨t,a⟩
  · rw [normLow f (.inl rfl)]; rfl
  by_cases h : low (X := X) (A := A) (.inr (t,a))
  · rw [normLow f h]
    change t = 0 ∨ a = A.point at h
    rcases h with rfl|rfl
    · exact (Quot.sound (.bottom a)).symm
    · change coneInclusion f (f A.point) = coneCylinder f (t,A.point)
      rw [f.point_eq,coneCylinder_point]; rfl
  by_cases e : t = 1
  · subst t
    rw [normHigh f rfl]
    exact (Quot.sound (.top a)).symm
  · have he : height (A := A) (X := X) (.inr (t,a)) ≠ 1 := e
    simp only [norm,ite_eq_right h,ite_eq_right he]

lemma same {z w : Raw A X} (e : Quot.mk (coneRel f) z = Quot.mk _ w) :
    norm f z = norm f w := by
  let N : Quot (coneRel f) → Raw A X := Quot.lift (norm f) (by
    intro p q h
    cases h with
    | bottom a => rw [normLow f (.inl rfl),normLow f (.inl rfl)]; rfl
    | top a => rw [normHigh f rfl,normLow f (.inl rfl)]; rfl
    | base t =>
      rw [normLow f (.inr rfl),normLow f (.inl rfl)]
      exact congrArg Sum.inl f.point_eq)
  exact congrArg N e

lemma normTip {z : Raw A X} (h : tip f z) : norm f z = .inl X.point := by
  rcases h with h|⟨h,e⟩
  · exact normHigh f h
  · rw [normLow f h,e]

lemma kernel (z w : Raw A X) : Quot.mk (coneRel f) z = Quot.mk _ w ↔
    (height z = height w ∧ coord z = coord w ∧ label f z = label f w) ∨
    (low z ∧ low w ∧ label f z = label f w) ∨ (tip f z ∧ tip f w) := by
  have raw (x : Raw A X) (h : ¬ low x) : x = .inr (height x,coord x) := by
    cases x with
    | inl _ => exact False.elim (h (.inl rfl))
    | inr p => rfl
  constructor
  · intro e
    have he := same f e
    unfold norm at he
    split at he
    · rename_i hz
      split at he
      · exact .inr (.inl ⟨hz,by assumption,Sum.inl.inj he⟩)
      · rename_i hw
        split at he
        · exact .inr (.inr ⟨.inr ⟨hz,Sum.inl.inj he⟩,.inl (by assumption)⟩)
        · rw [raw w hw] at he; contradiction
    · rename_i hz
      by_cases ht : height z = 1
      · rw [ite_eq_left ht] at he
        split at he
        · exact .inr (.inr ⟨.inl ht,.inr ⟨by assumption,(Sum.inl.inj he).symm⟩⟩)
        · rename_i hw
          split at he
          · exact .inr (.inr ⟨.inl ht,.inl (by assumption)⟩)
          · rw [raw w hw] at he; contradiction
      · rw [ite_eq_right ht] at he
        split at he
        · rw [raw z hz] at he; contradiction
        · split at he
          · rw [raw z hz] at he; contradiction
          · subst w; exact .inl ⟨rfl,rfl,rfl⟩
  · intro h
    rw [← normQuot f z,← normQuot f w]
    apply congrArg
    rcases h with ⟨ht,ha,hx⟩|⟨hz,hw,hx⟩|⟨hz,hw⟩
    · have hl : low z ↔ low w := by unfold low; rw [ht,ha]
      by_cases hz : low z
      · rw [normLow f hz,normLow f (hl.mp hz),hx]
      have hw := mt hl.mpr hz
      have e : z = w := (raw z hz).trans ((by rw [ht,ha] :
        (Sum.inr (height z,coord z) : Raw A X) = .inr (height w,coord w)).trans (raw w hw).symm)
      rw [e]
    · rw [normLow f hz,normLow f hw,hx]
    · rw [normTip f hz,normTip f hw]

end Kernel

theorem convenient : CofiberSpec.convenient.{u} := by
  intro A X f ha hx
  let := ha.1
  let := hx.1
  let : UCompactlyGeneratedSpace.{u} (I × A) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{u} (Kernel.Raw A X) := inferInstance
  refine ⟨mappingCone_isCG f ha.1 hx.1,
    weakHausdorff_quotient (q := Quot.mk (coneRel f)) isQuotientMap_quot_mk ?_⟩
  intro K a b
  have low (c : C(K,Kernel.Raw A X)) : IsClosed {p | Kernel.low (c p)} :=
    (isClosed_eq (Kernel.height.continuous.comp c.continuous) continuous_const).union
      (ha.2 K (Kernel.coord.comp c) (ContinuousMap.const K A.point))
  have tip (c : C(K,Kernel.Raw A X)) : IsClosed {p | Kernel.tip f (c p)} :=
    (isClosed_eq (Kernel.height.continuous.comp c.continuous) continuous_const).union
      ((low c).inter (hx.2 K ((Kernel.label f).comp c) (ContinuousMap.const K X.point)))
  have l := hx.2 K ((Kernel.label f).comp a) ((Kernel.label f).comp b)
  have t := isClosed_eq (Kernel.height.continuous.comp a.continuous)
    (Kernel.height.continuous.comp b.continuous)
  have d := ha.2 K (Kernel.coord.comp a) (Kernel.coord.comp b)
  convert (t.inter (d.inter l)).union (((low a).inter ((low b).inter l)).union
    ((tip a).inter (tip b))) using 1
  ext p
  exact Kernel.kernel f (a p) (b p)

end IndexGeometry.TOP05.Cofiber

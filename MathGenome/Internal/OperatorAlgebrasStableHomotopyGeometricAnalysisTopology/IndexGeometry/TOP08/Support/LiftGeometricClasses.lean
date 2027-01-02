import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftSphereModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftTowerShift
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftGeometricClasses

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

lemma sample_iff [X.Finite] {y : X ⟶ Stage U n} (a : Pair U y)
    (l : Lift (D.f n) (y ≫ D.f n)) :
    Sample D a l ↔ Records l (a.reduction (D.H n)) := by
  rw [records_iff]
  constructor
  · rintro ⟨P,⟨u,c,hc⟩,e,he,h⟩
    change u = a.source at e
    subst u
    have eq : c = (a.reduction (D.H n)).comparison := eq_of_heq he
    subst c
    exact h
  · exact fun h => ⟨classifiedPullback (U := U) (D.H n) a.source a.left a.src,
      a.reduction (D.H n),rfl,HEq.rfl,h⟩

lemma sampled [X.Finite] (ht : TransitionData t E π) {y : X ⟶ Stage U n}
    (a : Pair U y) : ∃ l, Sample D a l := by
  obtain ⟨l,h⟩ := represented (ht.1 n) (a.reduction (D.H n))
  exact ⟨l,(sample_iff D a l).2 h⟩

lemma sample_vector {y : X ⟶ Stage U n} {a : Pair U y}
    {l : Lift (D.f n) (y ≫ D.f n)} (h : Sample D a l) : l.vector = a.source := by
  obtain ⟨_,_,e,_,d⟩ := h
  exact d.choose.trans e

lemma classification_of_correspondence (hc : ComparisonTheorem) : Classification := by
  intro E π t U k hu ht hk X _ m v
  obtain ⟨⟨D⟩,hD⟩ := Shift.classification hu ht hk
  obtain ⟨e,point,h⟩ := hc hu ht hk D v
  obtain ⟨f,hf⟩ := hD D v
  refine ⟨e.trans f,?_,?_⟩
  · intro q hq
    rw [Equiv.trans_apply,point q hq]
    exact (hf m le_rfl).1
  rintro ⟨n,g,a⟩ c eq
  obtain ⟨_,ha⟩ := h n g
  obtain ⟨l,hl⟩ := (ha a).1
  rw [Equiv.trans_apply,((ha a).2.1 l hl).2] at eq
  have hv := ((hf n g).2 l).2.2.2 c eq
  rw [sample_vector D hl] at hv
  exact hv

end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Shift
open Ordered Stable
open private forward backward post flipMove hasStep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftTowerShift
set_option backward.isDefEq.respectTransparency false
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Data π k) (v : X ⟶ (vectorStages U).obj m)

abbrev Level (h : m ≤ n) := LClasses (D.f n) (refAt (U := U) v h ≫ D.f n)

lemma successor (h : m ≤ n) :
    ∃ F : Level D v h → Level D v (Nat.le.step h),
      ∀ a : AtStage D v h, (∃ b, Step D v h a b) ∧
      ∀ b, Step D v h a b → F (Quot.mk _ a) = Quot.mk _ b := by
  obtain ⟨A,hA⟩ := forward D v h
  obtain ⟨B,hB⟩ := backward D v h
  refine ⟨B ∘ A,fun a => ⟨hasStep D v h a,fun b hb => ?_⟩⟩
  obtain ⟨c,hc⟩ := (hA a).1
  rw [Function.comp_apply,(hA a).2 c hc]
  exact (hB c).2 b ⟨post (t n) a,flipMove (i := 0) (k := 1) hc,hb⟩
end IndexGeometry.TOP08.Difference.Shift
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

abbrev Fixed (h : m ≤ n) := Quot (Concordance (U := U) (y := later U v h))

def includeFixed (h : m ≤ n) : Fixed (U := U) v h → Classes U v :=
  Quot.lift (fun a => Quot.mk _ ⟨n,h,a⟩)
    (fun a b e => Quot.sound (.inl ⟨n,h,a,b,rfl,rfl,e⟩))

def includeShift (h : m ≤ n) (q : Shift.Level D v h) : Shift.Classes D v :=
  Quot.mk _ ⟨n,h,q⟩

abbrev StageEquiv := ∀ (n : ℕ) (h : m ≤ n), Fixed (U := U) v h ≃ Shift.Level D v h

theorem descend (g : StageEquiv D v)
    (F : ∀ (n : ℕ) (h : m ≤ n), Shift.Level D v h → Shift.Level D v (Nat.le.step h))
    (hf : ∀ n (h : m ≤ n) (l : Shift.AtStage D v h), (∃ r, Shift.Step D v h l r) ∧
      ∀ r, Shift.Step D v h l r → F n h (Quot.mk _ l) = Quot.mk _ r)
    (existsNext : ∀ n (h : m ≤ n) (a : Pair U (later U v h)),
      ∃ b : Pair U (later U v (Nat.le.step h)),
        Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩)
    (comm : ∀ n (h : m ≤ n) (a : Pair U (later U v h))
      (b : Pair U (later U v (Nat.le.step h))),
      Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩ →
      F n h (g n h (Quot.mk _ a)) = g _ (Nat.le.step h) (Quot.mk _ b)) :
    ∃ e : Classes U v ≃ Shift.Classes D v, ∀ a : Rep U v,
      e (Quot.mk _ a) = includeShift D v a.le (g _ a.le (Quot.mk _ a.data)) := by
  have next (n : ℕ) (h : m ≤ n) (x : Shift.Level D v h) :
      includeShift D v h x = includeShift D v (Nat.le.step h) (F n h x) := by
    induction x using Quot.inductionOn with
    | h l =>
      obtain ⟨r,hr⟩ := (hf n h l).1
      rw [(hf n h l).2 r hr]
      exact Quot.sound (Shift.Rel.step h l r hr)
  let f : Rep U v → Shift.Classes D v := fun a =>
    includeShift D v a.le (g _ a.le (Quot.mk _ a.data))
  have ff : ∀ a b, Step a b → f a = f b := by
    rintro a b (⟨n,h,p,q,rfl,rfl,e⟩|e)
    · exact congrArg (fun x => includeShift D v h (g n h x)) (Quot.sound e)
    · obtain ⟨n,h,a⟩ := a
      obtain ⟨l,k,b⟩ := b
      have el : l = n+1 := e.1
      subst l
      exact (next n h _).trans (congrArg (includeShift D v k) (comm n h a b e))
  let u : Shift.Node D v → Classes U v := fun x =>
    includeFixed (U := U) v x.hm ((g _ x.hm).symm x.val)
  have back (n : ℕ) (h : m ≤ n) (x : Shift.Level D v h) :
      u ⟨n,h,x⟩ = u ⟨n+1,Nat.le.step h,F n h x⟩ := by
    obtain ⟨q,rfl⟩ := (g n h).surjective x
    induction q using Quot.inductionOn with
    | h a =>
      obtain ⟨b,hb⟩ := existsNext n h a
      rw [comm n h a b hb]
      simp only [u,Equiv.symm_apply_apply]
      exact Quot.sound (show Step _ _ from Or.inr hb)
  have uu : ∀ a b, Shift.Rel D v a b → u a = u b := by
    rintro _ _ @⟨n,h,l,r,e⟩
    rw [← (hf n h l).2 r e]
    exact back n h _
  refine ⟨⟨Quot.lift f ff,Quot.lift u uu,?_,?_⟩,fun _ => rfl⟩
  · intro x
    induction x using Quot.inductionOn with
    | h a =>
      change includeFixed (U := U) v a.le ((g _ a.le).symm (g _ a.le (Quot.mk _ a.data))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  · intro x
    induction x using Quot.inductionOn with
    | h a =>
      obtain ⟨n,h,x⟩ := a
      obtain ⟨q,rfl⟩ := (g n h).surjective x
      induction q using Quot.inductionOn with
      | h a =>
        change Quot.lift f ff (includeFixed (U := U) v h ((g n h).symm (g n h (Quot.mk _ a)))) = _
        rw [Equiv.symm_apply_apply]
        rfl

end IndexGeometry.TOP08.Difference.Geometry
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

def FixedComparison : Prop :=
  ∃ g : StageEquiv D v, ∀ n (h : m ≤ n) (a : Pair U (later U v h))
    (l : Shift.AtStage D v h), Sample D a l → g n h (Quot.mk _ a) = Quot.mk _ l

def JoinExists : Prop :=
  ∀ n (h : m ≤ n) (a : Pair U (later U v h)),
    ∃ b : Pair U (later U v (Nat.le.step h)),
      Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩

def JoinCompatibility : Prop :=
  ∀ n (h : m ≤ n) (a : Pair U (later U v h))
    (b : Pair U (later U v (Nat.le.step h))),
    Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩ →
    ∀ l r s, Sample D a l → Shift.Step D v h l r → Sample D b s →
      (Quot.mk Connects r : LClasses _ _) = Quot.mk _ s

def PointSample : Prop :=
  ∀ q : Classes U v, IsIdentity q →
    ∃ a : Pair U (later U v (le_refl m)), q = Quot.mk _ ⟨m,le_rfl,a⟩ ∧
      Sample D a (identityLift (D.f m) (later U v (le_refl m)))

theorem assemble [X.Finite] (ht : TransitionData t E π)
    (fixed : FixedComparison D v) (join : JoinExists (U := U) v)
    (matchJoin : JoinCompatibility D v) (point : PointSample D v) :
    Correspondence D v := by
  obtain ⟨g,hg⟩ := fixed
  choose F hf using fun n (h : m ≤ n) => Shift.successor D v h
  have comm (n : ℕ) (h : m ≤ n) (a : Pair U (later U v h))
      (b : Pair U (later U v (Nat.le.step h)))
      (e : Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩) :
      F n h (g n h (Quot.mk _ a)) = g _ (Nat.le.step h) (Quot.mk _ b) := by
    obtain ⟨l,hl⟩ := sampled D ht a
    obtain ⟨s,hs⟩ := sampled D ht b
    obtain ⟨r,hr⟩ := (hf n h l).1
    rw [hg _ _ a l hl,hg _ _ b s hs,(hf n h l).2 r hr]
    exact matchJoin n h a b e l r s hl hr hs
  obtain ⟨e,he⟩ := descend D v g F hf join comm
  have rule (n : ℕ) (h : m ≤ n) (a : Pair U (later U v h))
      (l : Shift.AtStage D v h) (hl : Sample D a l) :
      e (Quot.mk _ ⟨n,h,a⟩) = Shift.mk D v h l := by
    rw [he]
    exact congrArg (includeShift D v h) (hg n h a l hl)
  refine ⟨e,?_,fun n h => ⟨g n h,fun a => ⟨sampled D ht a,
    fun l hl => ⟨hg n h a l hl,rule n h a l hl⟩,join n h a,matchJoin n h a⟩⟩⟩
  intro q hq
  obtain ⟨a,rfl,ha⟩ := point q hq
  exact rule _ _ a _ ha
end IndexGeometry.TOP08.Difference.Geometry
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
open FamilyExtension.Diagram

def diagonal (y : X ⟶ Stage U n) {N : ℕ} (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) y x) : Pair U y :=
  ⟨y,N,N,w,w,hw,hw,Join.Radial.id _,Join.Radial.id _,Join.Radial.idInverse _⟩

lemma sample_diagonal [X.Finite] (y : X ⟶ Stage U n) {N : ℕ} (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) y x) :
    Sample D (diagonal (U := U) y w hw) (identityLift (D.f n) y) := by
  rw [sample_iff,records_iff]
  let P := modelAt (U := U) (D.H n) y w hw
  have he : (diagonal (U := U) y w hw |>.reduction (D.H n)).comparison =
      pullback.snd (y ≫ D.f n) (π n) := by
    change P.cart.isoPullback.inv ≫ realizeMap (w := w) (v := w) (.id _) ≫ P.into = _
    rw [realize_id]
    change P.cart.isoPullback.inv ≫ 𝟙 _ ≫ P.into = _
    rw [Category.id_comp]
    exact P.cart.isoPullback_inv_snd
  refine ⟨rfl,pullback.snd _ _,⟨?_,?_⟩,?_⟩
  · have h := identity_good (π n) (fst X Δ[1] ≫ y ≫ D.f n)
    unfold FamilyExtension.Diagram.Good FamilyExtension.Diagram.identity at h
    rw [ofHom_hom] at h
    exact h
  · exact pullback.lift_snd _ _ _
  · rw [he]
    exact pullback.lift_snd _ _ _

lemma pointSample [X.Finite] : PointSample D v := by
  rintro _ ⟨N,w,hw,rfl⟩
  have e : later U v (le_refl m) = v := by
    unfold later
    rw [show homOfLE (le_refl m) = 𝟙 m from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id,Category.comp_id]
  have hw' : ∀ x, (w x).space = spaceAt (U := U) (later U v (le_refl m)) x := e.symm ▸ hw
  refine ⟨_,?_,sample_diagonal D _ w hw'⟩
  apply Quot.sound
  left
  exact ⟨m,le_rfl,_,_,rfl,rfl,Or.inl ⟨e.symm,fun _ _ _ => rfl⟩⟩
end IndexGeometry.TOP08.Difference.Geometry
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
set_option synthInstance.maxHeartbeats 150000

lemma sameReduction [X.Finite] {y : X ⟶ Stage U n} {a b : Pair U y} (e : Same a b) :
    a.reduction (D.H n) = b.reduction (D.H n) := by
  obtain ⟨s,N,M,w,z,hw,hz,f,hf⟩ := a
  obtain ⟨s',N',M',w',z',hw',hz',f',hf'⟩ := b
  obtain ⟨es,he⟩ := e
  change s = s' at es
  subst s'
  let P := modelAt (U := U) (D.H n) s w hw
  let Q := modelAt (U := U) (D.H n) y z hz
  let P' := modelAt (U := U) (D.H n) s w' hw'
  let Q' := modelAt (U := U) (D.H n) y z' hz'
  have left : ∀ x, (w' x).space = (w x).space := fun x => (hw' x).trans (hw x).symm
  have right : ∀ x, (z x).space = (z' x).space := fun x => (hz x).trans (hz' x).symm
  have h := encode_change P P' Q Q' (padding left) (padding right) f
    (padding_into _ _ hw' hw left) (padding_into _ _ hz hz' right)
  have eq : ((padding right).comp (f.comp (padding left))).onUnit = f'.onUnit := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    obtain ⟨⟨x,u⟩,hu,_⟩ := p
    have hmem : pad N' u ∈ spaceAt (U := U) s x := by rw [← hw']; exact hu
    have hh := he x (pad N' u) hmem
    change pad M (f.act x (clip N (pad N' u))) = pad M' (f'.act x (clip N' (pad N' u))) at hh
    rw [clip_pad] at hh
    exact (congrArg (clip M') hh).trans (clip_pad _)
  have eq' : realizeMap ((padding right).comp (f.comp (padding left))) = realizeMap f' := by
    unfold realizeMap Sampling.sampleMap
    simp only [eq]
  rw [show realizeMap (w := P'.field) (v := Q'.field) ((padding right).comp (f.comp (padding left))) =
    realizeMap f' from eq'] at h
  unfold Pair.reduction Model.reduction
  congr 1
  exact h.symm
end IndexGeometry.TOP08.Difference.Geometry
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

/-- At fixed rank, descent and reflection can both be checked on single cylinders.
The reverse check permits a change of each endpoint by a fixed-vector homotopy. -/
def PrismChecks [X.Finite] (y : X ⟶ Stage U n) : Prop :=
  (∀ a b : Pair U y, Concordance a b →
    Quot.mk Concordant (a.reduction (D.H n)) = Quot.mk _ (b.reduction (D.H n))) ∧
  ∃ R : Pair U y → Reduction (π n) (D.f n) (y ≫ D.f n) → Prop,
    (∀ a, R a (a.reduction (D.H n))) ∧
    (∀ d, ∃ a, R a d) ∧
    ∀ a b d e, R a d → R b e → Concordant d e →
      Quot.mk Concordance a = Quot.mk _ b

lemma fixedOfPrisms [X.Finite] (ht : TransitionData t E π)
    (checks : ∀ n (h : m ≤ n), PrismChecks D (later U v h)) :
    FixedComparison D v := by
  have build (n : ℕ) (h : m ≤ n) :
      ∃ g : Fixed (U := U) v h ≃ Shift.Level D v h, ∀ a l,
        Sample D a l → g (Quot.mk _ a) = Quot.mk _ l := by
    obtain ⟨f,R,hr,full,reflects⟩ := checks n h
    choose p hp using full
    obtain ⟨e,he⟩ := Comparison.classes (ht.1 n) (D.f n) (later U v h ≫ D.f n)
    let enc : Fixed (U := U) v h → _ :=
      Quot.lift (fun a => Quot.mk Concordant (a.reduction (D.H n))) f
    have inj : Function.Injective enc := by
      let dec := Quot.lift (fun d => Quot.mk Concordance (p d))
        (fun a b hab => reflects _ _ _ _ (hp a) (hp b) hab)
      apply Function.LeftInverse.injective (g := dec)
      intro q
      induction q using Quot.inductionOn with
      | h a =>
        let d := a.reduction (D.H n)
        obtain ⟨l,hl⟩ := represented (ht.1 n) d
        exact reflects _ _ d d (hp d) (hr a) (uniqueDiagram (ht.1 n) hl hl)
    have surj : Function.Surjective enc := by
      intro q
      obtain ⟨z,rfl⟩ := e.surjective q
      induction z using Quot.inductionOn with
      | h l =>
        obtain ⟨a,r,_,hr,eq⟩ := stageNormalForm (U := U) (D.H n) (ht.1 n) (y := later U v h) l
        exact ⟨Quot.mk _ a,by rw [eq,he r _ hr]⟩
    refine ⟨(Equiv.ofBijective enc ⟨inj,surj⟩).trans e.symm,fun a l ha => ?_⟩
    exact e.symm_apply_eq.mpr (he l _ ((sample_iff D a l).mp ha)).symm
  choose g hg using build
  exact ⟨g,hg⟩
end IndexGeometry.TOP08.Difference.Geometry
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

variable [X.Finite] {y : X ⟶ Stage U n}

def Approximates (a : Pair U y) (d : Reduction (π n) (D.f n) (y ≫ D.f n)) : Prop :=
  ∃ (e : Comp (π n) (a.source ≫ D.f n)) (he : IsComparison e (y ≫ D.f n)),
    d = ⟨a.source,e,he⟩ ∧
    OverHomotopy (pullback.fst (a.source ≫ D.f n) (π n) ≫ y ≫ D.f n) (π n)
      e (a.reduction (D.H n)).comparison

lemma approximation (d : Reduction (π n) (D.f n) (y ≫ D.f n)) :
    ∃ a, Approximates D a d := by
  obtain ⟨s,c,hc⟩ := d
  obtain ⟨N,hN⟩ := finiteSupport (U := U) s
  obtain ⟨M,hM⟩ := finiteSupport (U := U) y
  obtain ⟨w,hw⟩ := hN N le_rfl
  obtain ⟨z,hz⟩ := hM M le_rfl
  let P := modelAt (U := U) (D.H n) s w hw
  let Q := modelAt (U := U) (D.H n) y z hz
  obtain ⟨g,hg,eq⟩ := Comparison.decode P.cart Q.cart hc
  subst c
  obtain ⟨a,b,h,H⟩ := liftEquivalence g hg
  exact ⟨⟨s,N,M,w,z,hw,hz,a,b,h⟩,_,hc,rfl,encode_homotopy P.cart Q.cart H⟩

lemma approximation_self (a : Pair U y) : Approximates D a (a.reduction (D.H n)) := by
  let d := a.reduction (D.H n)
  refine ⟨d.comparison,d.good,rfl,fst _ _ ≫ d.comparison,by simp [d],by simp [d],?_⟩
  rw [Category.assoc,d.good.choose]
  rfl
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison JointTopology.Bundles
open JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {X Y : Base} {n N M : ℕ} {U : RealTower}
  {w : C(↥|X|,Pl (n+3) N)} {z : C(↥|Y|,Pl (n+3) M)}
  (i : X ⟶ Y) (e : ∀ x, (w x).space = (z (SSet.toTop.map i x)).space)

include e in
lemma reclip (x : |X|) (u : Euc ℝ N) (h : u ∈ normalField w x) :
    pad M (clip M (pad N u)) = pad N u :=
  pad_clip (finite_supported (z (SSet.toTop.map i x)) (by rw [← e]; exact h))

include e in
lemma reclip_unit (p : SphereTotal w) :
    (SSet.toTop.map i p.val.1,clip M (pad N p.val.2)) ∈ Join.unit (normalField z) := by
  have h := reclip i e _ _ p.property.1
  constructor
  · change pad M (clip M (pad N p.val.2)) ∈ (z (SSet.toTop.map i p.val.1)).space
    rw [h,← e]
    exact p.property.1
  · change ‖clip M (pad N p.val.2)‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← pad_square,h,pad_square,p.property.2]

def overUnit : SphereTotal w ⟶ SphereTotal z := by
  let g : ↥(SphereTotal w) → ↥|Y| × Euc ℝ M :=
    fun p => (SSet.toTop.map i p.val.1,clip M (pad N p.val.2))
  have hg : Continuous g :=
    ((SSet.toTop.map i).hom.continuous.comp continuous_subtype_val.fst).prodMk
      (((clip (K := ℝ) M).comp (pad N)).continuous_of_finiteDimensional.comp
        continuous_subtype_val.snd)
  exact TopCat.ofHom ⟨_,hg.subtype_mk (reclip_unit i e)⟩

def overSing (i : X ⟶ Y) (e : ∀ x, (w x).space = (z (SSet.toTop.map i x)).space) : singularTotal w ⟶ singularTotal z :=
  pullback.lift (singularProj w ≫ i)
    (SphereSpec.ev (Whitney.projection w) ≫ TopCat.toSSet.map (overUnit i e)) (by
      have h : overUnit i e ≫ Whitney.projection z = Whitney.projection w ≫ SSet.toTop.map i := rfl
      have hi : i ≫ sSetTopAdj.unit.app Y = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map i) := sSetTopAdj.unit.naturality i
      rw [Category.assoc,hi,← Category.assoc,pullback.condition,Category.assoc,
        ← TopCat.toSSet.map_comp,Category.assoc,← TopCat.toSSet.map_comp,h])

lemma overInto (s : X ⟶ Stage U n) (t : Y ⟶ Stage U n) (h : i ≫ t = s)
    (hw : ∀ x, (w x).space = spaceAt (U := U) s x)
    (hz : ∀ x, (z x).space = spaceAt (U := U) t x) :
    overSing i e ≫ SphereSpec.ev (Whitney.projection z) ≫ TopCat.toSSet.map
      (sphereMap (Suspension.adj (X := PlaneSpace n) t) z hz) =
    SphereSpec.ev (Whitney.projection w) ≫ TopCat.toSSet.map
      (sphereMap (Suspension.adj (X := PlaneSpace n) s) w hw) := by
  have ht : SSet.toTop.map i ≫ Suspension.adj (X := PlaneSpace n) t =
      Suspension.adj (X := PlaneSpace n) s := by
    subst s
    exact (sSetTopAdj.homEquiv_naturality_left_symm _ _).symm
  rw [overSing,pullback.lift_snd_assoc,Category.assoc,← TopCat.toSSet.map_comp]
  congr 2
  apply ConcreteCategory.hom_ext
  intro p
  exact ULift.ext (Subtype.ext (Prod.ext
    (congrArg (fun f : |X| ⟶ PlaneSpace n => (f p.val.1).down) ht)
    (reclip i e _ _ p.property.1)))

lemma overBase : overSing i e ≫ singularProj z = singularProj w ≫ i :=
  pullback.lift_fst _ _ _

lemma overEval : overSing i e ≫ SphereSpec.ev (Whitney.projection z) =
    SphereSpec.ev (Whitney.projection w) ≫ TopCat.toSSet.map (overUnit i e) :=
  pullback.lift_snd _ _ _

lemma overRealize {L R : ℕ} {w' : C(↥|X|,Pl (n+3) L)} {z' : C(↥|Y|,Pl (n+3) R)}
    (d : ∀ x, (w' x).space = (z' (SSet.toTop.map i x)).space)
    (a : FamilyMap w w') (b : FamilyMap z z')
    (h : ∀ x u, u ∈ normalField w x →
      pad R (b.act (SSet.toTop.map i x) (clip M (pad N u))) = pad L (a.act x u)) :
    overSing i e ≫ realizeMap b = realizeMap a ≫ overSing i d := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ singularProj z' = (_ ≫ _) ≫ singularProj z'
    rw [Category.assoc,realize_base,overBase,Category.assoc,overBase,
      ← Category.assoc,realize_base]
  · change (_ ≫ _) ≫ SphereSpec.ev (Whitney.projection z') =
      (_ ≫ _) ≫ SphereSpec.ev (Whitney.projection z')
    unfold realizeMap
    rw [Category.assoc,Sampling.sample_ev,← Category.assoc,overEval,
      Category.assoc,Category.assoc (Sampling.sampleMap _ _),overEval,
      ← Category.assoc (Sampling.sampleMap _ _),Sampling.sample_ev,Category.assoc,
      ← TopCat.toSSet.map_comp,← TopCat.toSSet.map_comp]
    apply congrArg (fun k => SphereSpec.ev (Whitney.projection w) ≫ TopCat.toSSet.map k)
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (clip_pad _).symm.trans (congrArg (clip R) (h _ _ p.property.1))

lemma encode_over {A B C G E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
    {u : X ⟶ Ordered.BG r} {v : Y ⟶ Ordered.BG r}
    {p : A ⟶ X} {q : B ⟶ Y} {j : A ⟶ E} {k : B ⟶ E}
    (P : IsPullback p j u π) (Q : IsPullback q k v π)
    (a : A ⟶ C) (b : B ⟶ G) (c : C ⟶ E) (g : G ⟶ E)
    (l : A ⟶ B) (s : C ⟶ G) (hi : i ≫ v = u)
    (hp : l ≫ q = p ≫ i) (hj : l ≫ k = j) (hg : s ≫ g = c)
    (ha : l ≫ b = a ≫ s) :
    incl π i hi ≫ encode Q g b = encode P c a := by
  have h : incl π i hi ≫ Q.isoPullback.inv = P.isoPullback.inv ≫ l := by
    apply Q.hom_ext
    · rw [Category.assoc,Q.isoPullback_inv_fst,Category.assoc,hp,
        ← Category.assoc,P.isoPullback_inv_fst,incl,pullback.lift_fst]
    · rw [Category.assoc,Q.isoPullback_inv_snd,Category.assoc,hj,
        P.isoPullback_inv_snd,incl,pullback.lift_snd]
  rw [encode,encode,← Category.assoc,h,Category.assoc,← Category.assoc l,ha,
    Category.assoc,hg]

lemma space_over {s : X ⟶ Stage U n} {t : Y ⟶ Stage U n} (h : i ≫ t = s)
    (hw : ∀ x, (w x).space = spaceAt (U := U) s x)
    (hz : ∀ x, (z x).space = spaceAt (U := U) t x) :
    ∀ x, (w x).space = (z (SSet.toTop.map i x)).space := by
  subst s
  intro x
  rw [hw,hz]
  unfold spaceAt
  rw [show Suspension.adj (X := PlaneSpace n) (i ≫ t) =
    SSet.toTop.map i ≫ Suspension.adj (X := PlaneSpace n) t from
      sSetTopAdj.homEquiv_naturality_left_symm _ _]
  rfl

variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {k : vectorStages U ⟶ compactStages t} (D : Shift.Data π k)
  [X.Finite] [Y.Finite]

lemma reduction_over {y : X ⟶ Stage U n} {v : Y ⟶ Stage U n}
    (a : Pair U y) (b : Pair U v)
    (hv : i ≫ v = y) (hs : i ≫ b.source = a.source)
    (he : ∀ x u, u ∈ spaceAt (U := U) a.source x →
      b.act (SSet.toTop.map i x) u = a.act x u) :
    incl (π n) i (a := a.source ≫ D.f n) (b := b.source ≫ D.f n)
      (by rw [← Category.assoc,hs]) ≫ (b.reduction (D.H n)).comparison =
        (a.reduction (D.H n)).comparison := by
  let l := space_over (U := U) i hs a.src b.src
  let r := space_over (U := U) i hv a.dst b.dst
  refine encode_over i (classifiedPullback (U := U) (D.H n) _ _ a.src)
    (classifiedPullback (U := U) (D.H n) _ _ b.src)
    (realizeMap a.map) (realizeMap b.map) _ _ (overSing i l) (overSing i r)
    _ (overBase i l) ?_ ?_ (overRealize i l r a.map b.map ?_)
  · rw [← Category.assoc,overInto i l _ _ hs a.src b.src]
  · dsimp only [modelAt]
    rw [← Category.assoc,overInto i r _ _ hv a.dst b.dst]
  · intro x u hu
    have hm : pad a.N u ∈ spaceAt (U := U) a.source x := by rw [← a.src]; exact hu
    have h := he x _ hm
    unfold Pair.act at h
    rw [clip_pad] at h
    exact h

lemma prism_forward {y : X ⟶ Stage U n} (a b : Pair U y) (h : Concordance a b) :
    Quot.mk Concordant (a.reduction (D.H n)) = Quot.mk _ (b.reduction (D.H n)) := by
  rcases h with h | ⟨c,ha,hb⟩
  · rw [sameReduction D h]
  apply Quot.sound
  apply (concordant_iff _ _).mpr
  let d := c.reduction (D.H n)
  have good : IsComparison d.comparison (fst X Δ[1] ≫ y ≫ D.f n) := by
    rw [← Category.assoc]
    exact d.good
  exact ⟨⟨d.vector,d.comparison,good⟩,ha.1,hb.1,
    reduction_over ι₀ D a c (by simp) ha.1 ha.2,
    reduction_over ι₁ D b c (by simp) hb.1 hb.2⟩
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Join.Radial
open scoped unitInterval
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}

def reindex (f : C(A,B)) (a : Radial S T) : Radial (S ∘ f) (T ∘ f) where
  act x := a.act (f x)
  mem x := a.mem (f x)
  length x := a.length (f x)
  scale x := a.scale (f x)
  cont := a.cont.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ h => h)

lemma Deforms.reindex (f : C(A,B)) {a b : Radial S T} (h : Deforms a b) :
    Deforms (a.reindex f) (b.reindex f) := by
  obtain ⟨H,p,q⟩ := h
  let g : C(I × A,I × B) := ⟨fun x => (x.1,f x.2),continuous_fst.prodMk
    (f.continuous.comp continuous_snd)⟩
  exact ⟨H.reindex g,fun x => p (f x),fun x => q (f x)⟩

lemma Inverse.reindex (f : C(A,B)) {a : Radial S T} {b : Radial T S} (h : Inverse a b) :
    Inverse (a.reindex f) (b.reindex f) :=
  ⟨h.1.reindex f,h.2.reindex f⟩
end IndexGeometry.TOP08.Difference.Join.Radial

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison JointTopology.Bundles
open JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {X Y : Base} {n : ℕ} {U : RealTower}

def pullPair (i : X ⟶ Y) {y : X ⟶ Stage U n} {v : Y ⟶ Stage U n}
    (hv : i ≫ v = y) (b : Pair U v) : Pair U y := by
  let f := (SSet.toTop.map i).hom
  have base (t : Y ⟶ Stage U n) (x : |X|) :
      spaceAt (U := U) (i ≫ t) x = spaceAt (U := U) t (f x) := by
    unfold spaceAt
    rw [show Suspension.adj (X := PlaneSpace n) (i ≫ t) =
        SSet.toTop.map i ≫ Suspension.adj (X := PlaneSpace n) t from
          sSetTopAdj.homEquiv_naturality_left_symm _ _]
    rfl
  exact ⟨i ≫ b.source,b.N,b.M,b.left.comp f,b.right.comp f,
    fun x => (b.src _).trans (base _ x).symm,
    fun x => (b.dst _).trans ((base v x).symm.trans
      (congrArg (fun t => spaceAt (U := U) t x) hv)),
    b.map.reindex f,b.equiv.choose.reindex f,b.equiv.choose_spec.reindex f⟩

lemma pullBoundary {y : X ⟶ Stage U n} (c : Pair U (fst X Δ[1] ≫ y))
    (i : X ⟶ X ⊗ Δ[1]) (h : i ≫ fst X Δ[1] ≫ y = y) :
    Boundary c i (pullPair (U := U) i h c) :=
  ⟨rfl,fun _ _ _ => rfl⟩
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison FamilyExtension
open private preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {X Y : Base} {n : ℕ} {U : RealTower}
  {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {k : vectorStages U ⟶ compactStages t} (D : Shift.Data π k)
  [X.Finite] [Y.Finite]

lemma approximation_face (i : X ⟶ Y) {y : X ⟶ Stage U n} {v : Y ⟶ Stage U n}
    (hv : i ≫ v = y) (a : Pair U v)
    {c : Reduction (π n) (D.f n) (v ≫ D.f n)}
    {d : Reduction (π n) (D.f n) (y ≫ D.f n)}
    (ha : Approximates D a c) (hs : i ≫ c.vector = d.vector)
    (hc : incl (π n) i (a := d.vector ≫ D.f n) (b := c.vector ≫ D.f n)
      (by rw [← Category.assoc,hs]) ≫ c.comparison = d.comparison) :
    Approximates D (pullPair (U := U) i hv a) d := by
  obtain ⟨g,hg,rfl,H⟩ := ha
  obtain ⟨s,u,hu⟩ := d
  change i ≫ a.source = s at hs
  subst s
  have h := preOver H (incl (π n) i (a := (i ≫ a.source) ≫ D.f n)
    (b := a.source ≫ D.f n) (Category.assoc _ _ _).symm)
  change incl (π n) i (a := (i ≫ a.source) ≫ D.f n)
    (b := a.source ≫ D.f n) (Category.assoc _ _ _).symm ≫ g = u at hc
  have hr := reduction_over i D (pullPair (U := U) i hv a) a hv rfl (fun _ _ _ => rfl)
  rw [hc,hr,incl,pullback.lift_fst_assoc,Category.assoc (pullback.fst _ _),← Category.assoc i v,hv] at h
  exact ⟨u,hu,rfl,h⟩

lemma prism_checks {y : X ⟶ Stage U n}
    (unique : ∀ (a b : Pair U y) d, Approximates D a d → Approximates D b d →
      Quot.mk Concordance a = Quot.mk _ b) :
    PrismChecks D y := by
  refine ⟨prism_forward D,Approximates D,approximation_self D,approximation D,?_⟩
  intro a b d e ha hb h
  obtain ⟨c,p,q,r,s⟩ := (concordant_iff d e).mp h
  have good : IsComparison c.comparison ((fst X Δ[1] ≫ y) ≫ D.f n) := by
    rw [Category.assoc]
    exact c.good
  let c' : Reduction (π n) (D.f n) ((fst X Δ[1] ≫ y) ≫ D.f n) :=
    ⟨c.vector,c.comparison,good⟩
  obtain ⟨z,hz⟩ := approximation D (y := fst X Δ[1] ≫ y) c'
  have l := approximation_face D ι₀ (y := y) (by simp) z (d := d) hz p r
  have u := approximation_face D ι₁ (y := y) (by simp) z (d := e) hz q s
  refine (unique _ _ d ha l).trans (Eq.trans (Quot.sound ?_) (unique _ _ e u hb))
  exact Or.inr ⟨z,pullBoundary z ι₀ (by simp),pullBoundary z ι₁ (by simp)⟩
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison FamilyExtension JointTopology.Bundles
open JointTopology.Bundles.Grass Charts Schubert
open scoped unitInterval SSet.modelCategoryQuillen
open private reverseOver transOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {X : Base} {n N M : ℕ} {U : RealTower}
  {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {k : vectorStages U ⟶ compactStages t} (D : Shift.Data π k)
  [X.Finite] {w : C(↥|X|,Pl (n+3) N)} {z : C(↥|X|,Pl (n+3) M)}

lemma transfer_inverse {a b : FamilyMap w z} {c : FamilyMap z w}
    (h : a.Inverse c) (d : a.Deforms b) : b.Inverse c := by
  have hp := SphereComparison.horns X _ _ (spherical w).1
  have hq := SphereComparison.horns X _ _ (spherical z).1
  have l := (realize_deforms _ _).mpr d
  have r := (realize_deforms c c).mpr ⟨c.fixed,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨(realize_inverse b c).mp
      (Sampling.transferComposite hp l r ((realize_inverse a c).mpr h.1)),
    (realize_inverse c b).mp
      (Sampling.transferComposite hq r l ((realize_inverse c a).mpr h.2))⟩

open Specs.JointFoundations.FND08 (prismMap)
open JointFoundations.FND08 (prism_end₀ prism_end₁)

def timeAt (X : Base) : C(↥|X ⊗ Δ[1]|,I) :=
  ⟨fun x => (prismMap X x).2.down,continuous_uliftDown.comp (prismMap X).hom.continuous.snd⟩

lemma radial_cylinder {y s : X ⟶ Stage U n}
    (hw : ∀ x, (w x).space = spaceAt (U := U) s x)
    (hz : ∀ x, (z x).space = spaceAt (U := U) y x)
    {a b : FamilyMap w z} {c : FamilyMap z w} (h : b.Inverse c)
    (d : a.Deforms b) :
    ∃ p : Pair U (fst X Δ[1] ≫ y), p.source = fst X Δ[1] ≫ s ∧
      ∀ x u, u ∈ normalField w x →
        p.act (SSet.toTop.map ι₀ x) (pad N u) = pad M (a.act x u) ∧
        p.act (SSet.toTop.map ι₁ x) (pad N u) = pad M (b.act x u) := by
  obtain ⟨H,l,r⟩ := d
  let f := (SSet.toTop.map (fst X Δ[1])).hom
  let g : C(↥|X ⊗ Δ[1]|,I × ↥|X|) :=
    ⟨fun x => (timeAt X x,f x),(timeAt X).continuous.prodMk f.continuous⟩
  let F : FamilyMap (w.comp f) (z.comp f) := H.reindex g
  let j : C(I × ↥|X ⊗ Δ[1]|, I × ↥|X|) :=
    ⟨fun p => (unitInterval.symm (p.1 * unitInterval.symm (timeAt X p.2)), f p.2),
      (unitInterval.continuous_symm.comp (continuous_fst.mul
        (unitInterval.continuous_symm.comp ((timeAt X).continuous.comp continuous_snd)))).prodMk
        (f.continuous.comp continuous_snd)⟩
  have d : (b.reindex f).Deforms F := by
    refine ⟨H.reindex j,?_,?_⟩
    · intro x u hu
      change H.act (unitInterval.symm (0 * unitInterval.symm (timeAt X x)),f x) u = _
      rw [zero_mul,unitInterval.symm_zero]
      exact r _ _ hu
    · intro x u _
      change H.act (unitInterval.symm (1 * unitInterval.symm (timeAt X x)),f x) u = _
      rw [one_mul,unitInterval.symm_symm]
      rfl
  let q := pullPair (U := U) (fst X Δ[1]) (y := fst X Δ[1] ≫ y) (v := y) rfl
    ⟨s,N,M,w,z,hw,hz,b,c,h⟩
  have hi := transfer_inverse (w := w.comp f) (z := z.comp f) (h.reindex f) d
  refine ⟨⟨_,N,M,w.comp f,z.comp f,q.src,q.dst,F,c.reindex f,hi⟩,rfl,?_⟩
  intro x u hu
  have e₀ : g (SSet.toTop.map ι₀ x) = (0,x) :=
    congrArg (fun p : ↥(|X| ⊗ TopCat.I) => (p.2.down,p.1))
      (ConcreteCategory.congr_hom (prism_end₀ X) x)
  have e₁ : g (SSet.toTop.map ι₁ x) = (1,x) :=
    congrArg (fun p : ↥(|X| ⊗ TopCat.I) => (p.2.down,p.1))
      (ConcreteCategory.congr_hom (prism_end₁ X) x)
  change pad M (H.act (g (SSet.toTop.map ι₀ x)) (clip N (pad N u))) = _ ∧
    pad M (H.act (g (SSet.toTop.map ι₁ x)) (clip N (pad N u))) = _
  rw [clip_pad,e₀,e₁,l x u hu,r x u hu]
  exact ⟨rfl,rfl⟩

lemma fixed_reflect {y s : X ⟶ Stage U n} {N' M' : ℕ}
    {w' : C(↥|X|,Pl (n+3) N')} {z' : C(↥|X|,Pl (n+3) M')}
    (hw : ∀ x, (w x).space = spaceAt (U := U) s x)
    (hz : ∀ x, (z x).space = spaceAt (U := U) y x)
    (hw' : ∀ x, (w' x).space = spaceAt (U := U) s x)
    (hz' : ∀ x, (z' x).space = spaceAt (U := U) y x)
    (a : FamilyMap w z) (b : FamilyMap w' z')
    (ha : ∃ c, a.Inverse c) (hb : ∃ c, b.Inverse c)
    (h : OverHomotopy (pullback.fst (s ≫ D.f n) (π n) ≫ y ≫ D.f n) (π n)
      ((Pair.mk (U := U) (y := y) s N M w z hw hz a ha).reduction (D.H n)).comparison
      ((Pair.mk (U := U) (y := y) s N' M' w' z' hw' hz' b hb).reduction (D.H n)).comparison) :
    Quot.mk Concordance (Pair.mk (U := U) (y := y) s N M w z hw hz a ha) =
      Quot.mk _ ⟨s,N',M',w',z',hw',hz',b,hb⟩ := by
  let P := modelAt (U := U) (D.H n) s w hw
  let Q := modelAt (U := U) (D.H n) y z hz
  let P' := modelAt (U := U) (D.H n) s w' hw'
  let Q' := modelAt (U := U) (D.H n) y z' hz'
  have left : ∀ x, (w' x).space = (w x).space := fun x => (hw' x).trans (hw x).symm
  have right : ∀ x, (z x).space = (z' x).space := fun x => (hz x).trans (hz' x).symm
  have d := (reflect_change P P' Q Q' (padding left) (padding right) a b
    (padding_into _ _ hw' hw left) (padding_into _ _ hz hz' right)).mp h
  obtain ⟨p,hs,he⟩ := radial_cylinder (U := U) hw' hz' hb.choose_spec d
  have aux (x : |X|) (v : Whitney.Seq) (hv : v ∈ spaceAt (U := U) s x) :
      pad N' (clip N' v) = v ∧ clip N' v ∈ normalField w' x := by
    have e := pad_clip (finite_supported (w' x) (by rw [hw']; exact hv : v ∈ (w' x).space))
    refine ⟨e,?_⟩
    change pad N' (clip N' v) ∈ (w' x).space
    rw [e,hw']
    exact hv
  apply Quot.sound
  refine Or.inr ⟨p,⟨by rw [hs]; simp,?_⟩,⟨by rw [hs]; simp,?_⟩⟩
  · intro x v hv
    obtain ⟨e,hv'⟩ := aux x v hv
    have eq := (he x _ hv').1
    change p.act _ (pad N' (clip N' v)) =
      pad M' (clip M' (pad M (a.act x (clip N (pad N' (clip N' v)))))) at eq
    rw [repad right x _ (a.mem x (clip N (pad N' (clip N' v))) ((padding left).mem x _ hv')),e] at eq
    exact eq
  · intro x v hv
    obtain ⟨e,hv'⟩ := aux x v hv
    have eq := (he x _ hv').2
    rw [e] at eq
    exact eq

lemma unique_approximation (ht : TransitionData t E π) {y : X ⟶ Stage U n}
    (a b : Pair U y) (d : Reduction (π n) (D.f n) (y ≫ D.f n))
    (ha : Approximates D a d) (hb : Approximates D b d) :
    Quot.mk Concordance a = Quot.mk _ b := by
  obtain ⟨s,N,M,w,z,hw,hz,f,hf⟩ := a
  obtain ⟨s',N',M',w',z',hw',hz',g,hg⟩ := b
  obtain ⟨c,hc,rfl,H⟩ := ha
  obtain ⟨u,hu,e,K⟩ := hb
  cases e
  exact fixed_reflect D hw hz hw' hz' f g hf hg
    (transOver (ht.1 n).1 (reverseOver (ht.1 n).1 H) K)

theorem fixed_comparison (ht : TransitionData t E π) {m : ℕ} (v : X ⟶ Stage U m) :
    FixedComparison D v :=
  fixedOfPrisms D v ht fun _ _ => prism_checks D (unique_approximation D ht)
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison JointTopology.Bundles
open JointTopology.Bundles.Grass Charts Schubert
open Join WithLp Support.UnitSphereGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {X : Base} {n N M : ℕ} {U : RealTower}
  {w : C(↥|X|,Pl (n+3) N)} {z : C(↥|X|,Pl (n+1+3) M)}

structure Line (w : C(↥|X|,Pl (n+3) N)) (z : C(↥|X|,Pl (n+1+3) M)) : Prop where
  mem : ∀ x v, v ∈ (z x).space ↔ tail v ∈ (w x).space
  norm : ∀ x v, v ∈ (z x).space →
    UnitSphere.square v = v 0 ^ 2 + UnitSphere.square (tail v)

lemma next_line (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (y : X ⟶ Stage U n) (hw : ∀ x, (w x).space = spaceAt (U := U) y x)
    (hz : ∀ x, (z x).space = spaceAt (U := U) (y ≫ nextMap (vectorStages U) n) x) :
    Line w z := by
  have mem (x : |X|) (v : Whitney.Seq) : v ∈ (z x).space ↔ tail v ∈ (w x).space := by
    rw [hz,hw]
    unfold spaceAt nextMap vectorStages
    rw [CategoryTheory.Functor.ofSequence_map_homOfLE_succ,Suspension.post]
    exact hu.1 _ _ _
  refine ⟨mem,fun x v hv => ?_⟩
  have h := (mem x v).mp hv
  rw [hw] at h
  exact Support.UnitSphereGeometry.split
    (z := Suspension.adj (X := PlaneSpace n) y x) h

def tailLinear (N M : ℕ) : Euc ℝ M →ₗ[ℝ] Euc ℝ N where
  toFun u := clip N (tail (pad M u))
  map_add' u v := by
    rw [map_add,show tail (pad M u + pad M v) = tail (pad M u) + tail (pad M v) from rfl,map_add]
  map_smul' c v := by
    rw [map_smul,show tail (c • pad M v) = c • tail (pad M v) from rfl,map_smul]; rfl

def headLinear (M : ℕ) : Euc ℝ M →ₗ[ℝ] ℝ where
  toFun u := pad M u 0
  map_add' u v := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

def mergeLinear (N M : ℕ) : SumSpace ℝ (Euc ℝ N) →ₗ[ℝ] Euc ℝ M where
  toFun p := clip M (Support.UnitSphereGeometry.join p.fst (pad N p.snd))
  map_add' p q := by
    rw [← map_add]
    apply congrArg (clip M)
    funext i
    rw [add_snd,map_add]
    cases i <;> rfl
  map_smul' c p := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (clip M)
    funext i
    rw [smul_snd,map_smul]
    cases i <;> rfl

variable (L : Line w z)
include L in
lemma tail_pad (x : |X|) (u : Euc ℝ M) (h : u ∈ normalField z x) :
    pad N (tailLinear N M u) = tail (pad M u) :=
  pad_clip (finite_supported (w x) ((L.mem x _).mp h))

include L in
lemma merge_pad (x : |X|) (u : SumSpace ℝ (Euc ℝ N))
    (h : u ∈ sum (full _ ℝ) (normalField w) x) :
    pad M (mergeLinear N M u) = Support.UnitSphereGeometry.join u.fst (pad N u.snd) :=
  pad_clip (finite_supported (z x) ((L.mem x _).mpr h.2))

def separate (L : Line w z) : Radial (normalField z) (sum (full _ ℝ) (normalField w)) where
  act _ u := toLp 2 (headLinear M u,tailLinear N M u)
  mem x u h := by
    refine ⟨by trivial,?_⟩
    change pad N (tailLinear N M u) ∈ (w x).space
    rw [tail_pad L x u h]
    exact (L.mem x _).mp h
  length x u h := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2,
      toLp_fst,toLp_snd,Real.norm_eq_abs,sq_abs,← pad_square,tail_pad L x u h,
      ← pad_square,L.norm x _ h]
    rfl
  scale _ u _ c _ := by rw [map_smul,map_smul]; rfl
  cont := by
    exact ((prod_continuous_toLp 2 _ _).comp
      (((headLinear M).continuous_of_finiteDimensional.comp continuous_snd).prodMk
        ((tailLinear N M).continuous_of_finiteDimensional.comp continuous_snd))).continuousOn

def separation (L : Line w z) : LinearIdentification (separate L) where
  linear _ u v c := by simp only [separate,map_add,map_smul]; rfl
  back _ := mergeLinear N M
  continuous := (mergeLinear N M).continuous_of_finiteDimensional.comp continuous_snd
  into x u h := by
    change pad M (mergeLinear N M u) ∈ (z x).space
    rw [merge_pad L x u h]
    exact (L.mem x _).mpr h.2
  left x u h := by
    have e := merge_pad L x _ ((separate L).mem x u h)
    change pad M _ = Support.UnitSphereGeometry.join (pad M u 0) (pad N (tailLinear N M u)) at e
    rw [tail_pad L x u h] at e
    have he : Support.UnitSphereGeometry.join (pad M u 0) (tail (pad M u)) = pad M u := by
      funext i
      cases i <;> rfl
    rw [he] at e
    exact (clip_pad _).symm.trans ((congrArg (clip M) e).trans (clip_pad _))
  right x u h := by
    change toLp 2 (pad M (mergeLinear N M u) 0,
      clip N (tail (pad M (mergeLinear N M u)))) = u
    rw [merge_pad L x u h]
    change toLp 2 (u.fst,clip N (pad N u.snd)) = u
    rw [clip_pad]
    rfl

lemma before_sep {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {T : ↥|X| → Submodule ℝ A}
    {g : Radial (sum (full _ ℝ) (normalField w)) T}
    {b : Radial T (sum (full _ ℝ) (normalField w))}
    (L : Line w z) (h : g.Inverse b) :
    (g.comp (separate L)).Inverse ((separation L).inverse.comp b) := by
  obtain ⟨⟨P,h₀,h₁⟩,⟨Q,k₀,k₁⟩⟩ := h
  let e := separation L
  refine ⟨⟨e.inverse.fixed.comp (P.comp (separate L).fixed),?_,?_⟩,⟨Q,?_,k₁⟩⟩
  · intro x u hu
    exact congrArg (e.back x) (h₀ x _ ((separate L).mem _ _ hu))
  · intro x u hu
    exact (congrArg (e.back x) (h₁ x _ ((separate L).mem _ _ hu))).trans (e.left x u hu)
  · intro x u hu
    change Q.act (0,x) u = g.act x ((separate L).act x (e.back x (b.act x u)))
    rw [e.right _ _ (b.mem x u hu)]
    exact k₀ x u hu

variable {N' M' : ℕ} {w' : C(↥|X|,Pl (n+3) N')} {z' : C(↥|X|,Pl (n+1+3) M')}
def lineMap (L : Line w z) (R : Line w' z') (a : FamilyMap w w') : FamilyMap z z' :=
  (separation R).inverse.comp (((Radial.id (full _ ℝ)).join a).comp (separate L))

lemma lineInverse (L : Line w z) (R : Line w' z') {a : FamilyMap w w'} {b : FamilyMap w' w}
    (h : a.Inverse b) : (lineMap L R a).Inverse (lineMap R L b) := by
  have k := before_sep L ((Radial.idInverse (full _ ℝ)).join h)
  have t := before_sep R (g := (separation L).inverse.comp ((Radial.id (full _ ℝ)).join b))
    (b := ((Radial.id (full _ ℝ)).join a).comp (separate L)) ⟨k.2,k.1⟩
  exact ⟨t.2,t.1⟩

theorem join_exists [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    {m : ℕ} (v : X ⟶ Stage U m) : JoinExists (U := U) v := by
  intro n h a
  let s := a.source ≫ nextMap (vectorStages U) n
  let y := later U v (Nat.le.step h)
  obtain ⟨M,hM⟩ := finiteSupport (U := U) s
  obtain ⟨M',hM'⟩ := finiteSupport (U := U) y
  obtain ⟨z,hz⟩ := hM M le_rfl
  obtain ⟨z',hz'⟩ := hM' M' le_rfl
  have hy : y = later U v h ≫ nextMap (vectorStages U) n := by
    unfold y later nextMap
    rw [Category.assoc,← CategoryTheory.Functor.map_comp]
    apply congrArg (fun i : m ⟶ n+1 => v ≫ (vectorStages U).map i)
    exact Subsingleton.elim _ _
  have L := next_line hu _ a.src hz
  have R := next_line hu _ a.dst (z := z') (by rw [← hy]; exact hz')
  let b : Pair U y := ⟨s,M,M',z,z',hz,hz',lineMap L R a.map,lineMap R L a.equiv.choose,
    lineInverse L R a.equiv.choose_spec⟩
  refine ⟨b,rfl,HEq.rfl,?_⟩
  intro x u hu'
  have mem : u ∈ (z x).space := by rw [hz]; exact hu'
  have e := pad_clip (finite_supported (z x) mem)
  have hc : clip M u ∈ normalField z x := by
    change pad M (clip M u) ∈ (z x).space
    rw [e]
    exact mem
  have eq := merge_pad R x _ (((Radial.id (full _ ℝ)).join a.map).mem x _
    ((separate L).mem x _ hc))
  change pad M' ((lineMap L R a.map).act x (clip M u)) =
    Support.UnitSphereGeometry.join (pad M (clip M u) 0)
      (pad a.M (a.map.act x (clip a.N (tail (pad M (clip M u))))) ) at eq
  rw [e] at eq
  exact ⟨congrFun eq 0,fun j => congrFun eq (j+1)⟩
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison JointTopology.Bundles
open JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {X : Base} {n m : ℕ} {U : RealTower} {v : X ⟶ Stage U m} {h : m ≤ n}
  {a : Pair U (later U v h)} {b : Pair U (later U v (Nat.le.step h))}

lemma act_scale {y : X ⟶ Stage U n} (p : Pair U y) (x : |X|) (u : Whitney.Seq)
    (hu : u ∈ spaceAt (U := U) p.source x) (c : ℝ) (hc : 0 ≤ c) :
    p.act x (c • u) = c • p.act x u := by
  have hm : clip p.N u ∈ normalField p.left x := by
    change pad p.N (clip p.N u) ∈ (p.left x).space
    rw [pad_clip (finite_supported (p.left x) (by rw [p.src]; exact hu)),p.src]
    exact hu
  unfold Pair.act
  rw [map_smul,p.map.scale _ _ hm c hc,map_smul]

lemma suspension_band
    (hs : Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩)
    (x : |X|) (u z : Whitney.Seq) (hu : u ∈ spaceAt (U := U) a.source x)
    (hz : z ∈ spaceAt (U := U) b.source x) (t : unitInterval)
    (h₀ : z 0 = 2 * (t : ℝ) - 1)
    (ht : ∀ i, z (i+1) = Real.sqrt (1 - (2 * (t : ℝ) - 1)^2) * u i) :
    b.act x z 0 = 2 * (t : ℝ) - 1 ∧
    ∀ i, b.act x z (i+1) = Real.sqrt (1 - (2 * (t : ℝ) - 1)^2) * a.act x u i := by
  obtain ⟨e,f⟩ := hs.2.2 x z hz
  have k : (fun j => z (j+1)) = Real.sqrt (1 - (2 * (t : ℝ) - 1)^2) • u := funext ht
  refine ⟨e.trans h₀,fun i => (f i).trans ?_⟩
  exact congrFun ((congrArg (a.act x) k).trans
    (act_scale a x u hu _ (Real.sqrt_nonneg _))) i

lemma suspension_pole
    (hs : Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩)
    (x : |X|) (z : Whitney.Seq) (hz : z ∈ spaceAt (U := U) b.source x)
    (ht : ∀ i, z (i+1) = 0) : b.act x z = z := by
  have e : a.act x 0 = 0 := by
    simpa using act_scale a x 0 (Submodule.zero_mem _) 0 le_rfl
  obtain ⟨l,r⟩ := hs.2.2 x z hz
  funext i
  cases i with
  | zero => exact l
  | succ j =>
    exact (r j).trans ((congrFun ((congrArg (a.act x)
      (show (fun k => z (k+1)) = 0 from funext ht)).trans e) j).trans (ht j).symm)
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension HomotopicalAlgebra SSet.modelCategoryQuillen
open private ends endpoint both prismLift ends_ext preOver transOver reverseOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B C D E F : Base}

lemma cancel_anodyne {i : A ⟶ B} (hi : anodyneExtensions i) {q : F ⟶ D} (hq : Fibration q)
    {s t : B ⟶ F} {u : B ⟶ D} (hs : s ≫ q = u) (ht : t ≫ q = u)
    (h : OverHomotopy (i ≫ u) q (i ≫ s) (i ≫ t)) : OverHomotopy u q s t := by
  obtain ⟨H,h₀,h₁,hw⟩ := h
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) i ends
  have hl := anodyneExtensions_pushoutObjObjι' P hi q
    ((HomotopicalAlgebra.fibration_iff q).mp hq)
  obtain ⟨K,l,_,w⟩ := prismLift P hl (both s t) H (fst _ _ ≫ u)
    (by apply ends_ext; exact h₀.symm; exact h₁.symm)
    (by apply ends_ext; exact hs; exact ht)
    (by rw [hw,whiskerRight_fst_assoc])
  exact ⟨K,congrArg (endpoint 0 ≫ ·) l,congrArg (endpoint 1 ≫ ·) l,w⟩

lemma cancel_double {p : E ⟶ B} {r : C ⟶ B} {q : F ⟶ D}
    (hp : Fibration p) (hr : Fibration r) (hq : Fibration q)
    {a : Cylinder.Double p ⟶ C} (ha : Realized (Cylinder.projection p) r a)
    {s t : C ⟶ F} {u : B ⟶ D} (hs : s ≫ q = r ≫ u) (ht : t ≫ q = r ≫ u)
    (h : OverHomotopy (Cylinder.projection p ≫ u) q (a ≫ s) (a ≫ t)) :
    OverHomotopy (r ≫ u) q s t := by
  obtain ⟨Z,z,j,hz,hj,H⟩ := Cylinder.fibrantCylinder p hp
  obtain ⟨d,e,jd,dr,ez,_,ed⟩ := Cylinder.compareAnodyne H ha hj hz hr
  have k : OverHomotopy (z ≫ u) q (d ≫ s) (d ≫ t) := by
    apply cancel_anodyne hj hq (by rw [Category.assoc,hs,← Category.assoc,dr])
      (by rw [Category.assoc,ht,← Category.assoc,dr])
    rw [← Category.assoc,H.choose,← Category.assoc,jd,← Category.assoc,jd]
    exact h
  have v := preOver k e
  rw [← Category.assoc,ez,← Category.assoc e d,← Category.assoc e d] at v
  have side {f : C ⟶ F} (hf : f ≫ q = r ≫ u) :
      OverHomotopy (r ≫ u) q ((e ≫ d) ≫ f) f := by
    obtain ⟨W,l,m,o⟩ := ed
    exact ⟨W ≫ f,by rw [← Category.assoc,l],by rw [← Category.assoc,m,Category.id_comp],
      by rw [Category.assoc,hf,← Category.assoc,o,Category.assoc]⟩
  exact transOver hq (reverseOver hq (side hs)) (transOver hq v (side ht))
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension HomotopicalAlgebra SSet.modelCategoryQuillen
open private bottomCylinder topCylinder preOver transOver reverseOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B C E : Base} {q : E ⟶ B}

/-- Transport a section along a specified path of base maps, allowing homotopy
in the fixed fibres at either end. -/
def Travels (q : E ⟶ B) (P : A ⊗ Δ[1] ⟶ B) (s t : A ⟶ E) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ E, H ≫ q = P ∧
    OverHomotopy (ι₀ ≫ P) q s (ι₀ ≫ H) ∧ OverHomotopy (ι₁ ≫ P) q (ι₁ ≫ H) t

lemma still {s : A ⟶ E} {u : A ⟶ B} (h : s ≫ q = u) :
    OverHomotopy u q s s := ⟨fst _ _ ≫ s,by simp,by simp,by rw [Category.assoc,h]⟩

lemma lift_start (hq : Fibration q) {s : A ⟶ E} {P : A ⊗ Δ[1] ⟶ B} (h : s ≫ q = ι₀ ≫ P) :
    ∃ H : A ⊗ Δ[1] ⟶ E, ι₀ ≫ H = s ∧ H ≫ q = P := by
  have sq : CommSq s ι₀ q P := ⟨h⟩
  have := bottomCylinder A q ((HomotopicalAlgebra.fibration_iff q).mp hq)
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

lemma travel_ends (hq : Fibration q) {s t : A ⟶ E} {P : A ⊗ Δ[1] ⟶ B}
    (h : Travels q P s t) {K : A ⊗ Δ[1] ⟶ E} (hk : K ≫ q = P) :
    OverHomotopy (ι₀ ≫ P) q s (ι₀ ≫ K) ↔ OverHomotopy (ι₁ ≫ P) q t (ι₁ ≫ K) := by
  obtain ⟨H,w,l,r⟩ := h
  constructor
  · intro u
    have e := cancel_anodyne (bottomCylinder A) hq w hk (transOver hq (reverseOver hq l) u)
    exact transOver hq (reverseOver hq r) (preOver e ι₁)
  · intro u
    have e := cancel_anodyne (topCylinder A) hq w hk (transOver hq r u)
    exact transOver hq l (preOver e ι₀)

lemma travel_box (hq : Fibration q) {p r u v : A ⊗ Δ[1] ⟶ B}
    (box : Shift.Box p r u v) {a b c d : A ⟶ E} (ha : a ≫ q = ι₀ ≫ p)
    (hu : Travels q u a c) (hv : Travels q v b d) (hr : Travels q r c d) :
    Travels q p a b := by
  obtain ⟨S,l,k,e,f⟩ := box
  obtain ⟨H,h₀,w⟩ := lift_start hq ha
  obtain ⟨K,m,o⟩ := lift_start hq (w.trans l.symm)
  have left : ((ι₀ : A ⟶ _) ▷ Δ[1] ≫ K) ≫ q = u := by rw [Category.assoc,o,e]
  have right : ((ι₁ : A ⟶ _) ▷ Δ[1] ≫ K) ≫ q = v := by rw [Category.assoc,o,f]
  have top : (ι₁ ≫ K) ≫ q = r := by rw [Category.assoc,o,k]
  have L := (travel_ends hq hu left).mp (by
    rw [ι₀_comp_assoc,m,h₀,← e,ι₀_comp_assoc,l]
    exact still ha)
  rw [ι₁_comp_assoc,← e,ι₁_comp_assoc,k] at L
  have T := (travel_ends hq hr top).mp L
  have R := (travel_ends hq hv right).mpr (by
    rw [ι₁_comp_assoc,← f,ι₁_comp_assoc,k]
    exact T)
  rw [ι₀_comp_assoc,m,← f,ι₀_comp_assoc,l] at R
  exact ⟨H,w,by rw [h₀]; exact still ha,reverseOver hq R⟩


variable {r : Rank} {π : E ⟶ Ordered.BG r} {f g : B ⟶ Ordered.BG r}
  {P : Track f g} {t : Comp π P.map}

lemma transport_test (hπ : Fibration π) (ht : Transport P t)
    (a : A ⟶ pullback f π) (b : A ⟶ E) :
    Travels π ((a ≫ pullback.fst f π) ▷ Δ[1] ≫ P.map) (a ≫ pullback.snd f π) b ↔
      OverHomotopy ((a ≫ pullback.fst f π) ≫ g) π (a ≫ bottom P t) b := by
  let u := a ≫ pullback.fst f π
  have hs : (a ≫ pullback.snd f π) ≫ π = ι₀ ≫ u ▷ Δ[1] ≫ P.map := by
    rw [ι₀_comp_assoc,P.start,Category.assoc,← pullback.condition]
    exact (Category.assoc _ _ _).symm
  obtain ⟨K,l,w⟩ := lift_start hπ hs
  let j := pullback.lift (u ▷ Δ[1]) K w.symm
  let d := pullback.lift u (ι₁ ≫ K) (f := g) (g := π) (by rw [Category.assoc ι₁ K,w,ι₁_comp_assoc,P.finish])
  have e : ι₀ ≫ j = a ≫ incl π ι₀ P.start := by
    apply pullback.hom_ext
    · unfold j incl
      rw [Category.assoc,pullback.lift_fst,ι₀_comp,Category.assoc a (pullback.lift _ _ _),pullback.lift_fst,← Category.assoc]
    · unfold j incl
      rw [Category.assoc,pullback.lift_snd,l,Category.assoc,pullback.lift_snd]
  have k : ι₁ ≫ j = d ≫ incl π ι₁ P.finish := by
    apply pullback.hom_ext
    · unfold j d incl
      rw [Category.assoc,pullback.lift_fst,ι₁_comp,Category.assoc (pullback.lift _ _ _) (pullback.lift _ _ _),pullback.lift_fst,pullback.lift_fst_assoc]
    · unfold j d incl
      rw [Category.assoc,pullback.lift_snd,Category.assoc,pullback.lift_snd,pullback.lift_snd]
  have H : OverHomotopy (u ≫ g) π (a ≫ bottom P t) (ι₁ ≫ K) := by
    refine ⟨j ≫ t,?_,?_,?_⟩
    · rw [← Category.assoc,e,Category.assoc]; rfl
    · rw [← Category.assoc,k,Category.assoc,ht.2]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc,ht.1.choose,← Category.assoc,show j ≫ _ = _ from pullback.lift_fst _ _ _,
        whiskerRight_fst_assoc]
  have o : ι₁ ≫ u ▷ Δ[1] ≫ P.map = u ≫ g := by rw [ι₁_comp_assoc,P.finish]
  have T : OverHomotopy (ι₀ ≫ u ▷ Δ[1] ≫ P.map) π (a ≫ pullback.snd f π) (ι₀ ≫ K) :=
    by rw [l]; exact still hs
  constructor
  · intro h
    have R := (travel_ends hπ h w).mp T
    rw [o] at R
    exact transOver hπ H (reverseOver hπ R)
  · intro h
    refine ⟨K,w,T,?_⟩
    rw [o]
    exact transOver hπ (reverseOver hπ H) h
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension HomotopicalAlgebra SSet.modelCategoryQuillen
open Stable.Cylinder
open private preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B C D E F G : Base} {p : A ⟶ B} {q : C ⟶ D}
  {s t : A ⟶ C} {u v : B ⟶ D}

lemma param_double {P : B ⊗ Δ[1] ⟶ D} {H : A ⊗ Δ[1] ⟶ C}
    (w : H ≫ q = p ▷ Δ[1] ≫ P)
    (hs : p ≫ u = s ≫ q) (ht : p ≫ v = t ≫ q)
    (a : ι₀ ≫ P = u) (b : ι₁ ≫ P = v) (c : ι₀ ≫ H = s) (d : ι₁ ≫ H = t) :
    ∃ K : Double p ⊗ Δ[1] ⟶ Double q, K ≫ Cylinder.projection q = Cylinder.projection p ▷ Δ[1] ≫ P ∧
      ι₀ ≫ K = mapOver hs ∧ ι₁ ≫ K = mapOver ht := by
  obtain ⟨K,⟨l,m,r,e⟩,_⟩ := parameterAction _ _ _ _ _ p q P H w
  have f₀ : ι₀ ≫ withInterval H = (ι₀ ≫ H) ▷ Δ[1] := rfl
  have f₁ : ι₁ ≫ withInterval H = (ι₁ ≫ H) ▷ Δ[1] := rfl
  refine ⟨K,e,Cylinder.hom_ext ?_ ?_ ?_,Cylinder.hom_ext ?_ ?_ ?_⟩
  · rw [← ι₀_comp_assoc,l,← Category.assoc,a,south_map]
  · rw [← ι₀_comp_assoc,m,← Category.assoc,f₀,c,belt_map]
  · rw [← ι₀_comp_assoc,r,← Category.assoc,a,north_map]
  · rw [← ι₁_comp_assoc,l,← Category.assoc,b,south_map]
  · rw [← ι₁_comp_assoc,m,← Category.assoc,f₁,d,belt_map]
  · rw [← ι₁_comp_assoc,r,← Category.assoc,b,north_map]

lemma hom_double (hs : p ≫ u = s ≫ q) (ht : p ≫ u = t ≫ q)
    (h : OverHomotopy (p ≫ u) q s t) :
    OverHomotopy (Cylinder.projection p ≫ u) (Cylinder.projection q) (mapOver hs) (mapOver ht) := by
  obtain ⟨H,l,r,w⟩ := h
  obtain ⟨K,e,k,j⟩ := param_double (P := fst _ _ ≫ u)
    (by rw [w,whiskerRight_fst_assoc]) hs ht (by simp) (by simp) l r
  rw [whiskerRight_fst_assoc] at e
  exact ⟨K,k,j,e⟩

lemma travel_double {P : B ⊗ Δ[1] ⟶ D} (hs : p ≫ u = s ≫ q) (ht : p ≫ v = t ≫ q)
    (a : ι₀ ≫ P = u) (b : ι₁ ≫ P = v) (h : Travels q (p ▷ Δ[1] ≫ P) s t) :
    Travels (Cylinder.projection q) (Cylinder.projection p ▷ Δ[1] ≫ P) (mapOver hs) (mapOver ht) := by
  obtain ⟨H,w,l,r⟩ := h
  have e : p ≫ u = (ι₀ ≫ H) ≫ q := by rw [Category.assoc,w,ι₀_comp_assoc,a]
  have f : p ≫ v = (ι₁ ≫ H) ≫ q := by rw [Category.assoc,w,ι₁_comp_assoc,b]
  obtain ⟨K,k,m,n⟩ := param_double w e f a b rfl rfl
  rw [ι₀_comp_assoc,a] at l
  rw [ι₁_comp_assoc,b] at r
  refine ⟨K,k,?_,?_⟩
  · rw [m,ι₀_comp_assoc,a]; exact hom_double hs e l
  · rw [n,ι₁_comp_assoc,b]; exact hom_double f ht r

lemma travel_post {P : A ⊗ Δ[1] ⟶ D} (h : Travels q P s t)
    {π : F ⟶ G} {f : C ⟶ F} {g : D ⟶ G} (e : f ≫ π = q ≫ g) :
    Travels π (P ≫ g) (s ≫ f) (t ≫ f) := by
  have post {x y : A ⟶ C} {z : A ⟶ D} (k : OverHomotopy z q x y) :
      OverHomotopy (z ≫ g) π (x ≫ f) (y ≫ f) := by
    obtain ⟨H,l,r,w⟩ := k
    exact ⟨H ≫ f,by rw [← Category.assoc,l],by rw [← Category.assoc,r],
      by rw [Category.assoc,e,← Category.assoc,w,Category.assoc]⟩
  obtain ⟨H,w,l,r⟩ := h
  refine ⟨H ≫ f,by rw [Category.assoc,e,← Category.assoc,w],?_,?_⟩
  · rw [← Category.assoc,← Category.assoc ι₀ H]; exact post l
  · rw [← Category.assoc,← Category.assoc ι₁ H]; exact post r

lemma travel_pre {P : A ⊗ Δ[1] ⟶ D} (h : Travels q P s t) (i : E ⟶ A) :
    Travels q (i ▷ Δ[1] ≫ P) (i ≫ s) (i ≫ t) := by
  obtain ⟨H,w,l,r⟩ := h
  exact ⟨i ▷ Δ[1] ≫ H,by rw [Category.assoc,w],
    by rw [ι₀_comp_assoc,ι₀_comp_assoc]; exact preOver l i,
    by rw [ι₁_comp_assoc,ι₁_comp_assoc]; exact preOver r i⟩


lemma compose_double {j : C ⟶ E} {k : D ⟶ F} {r : E ⟶ F}
    (hs : p ≫ u = s ≫ q) (hj : q ≫ k = j ≫ r)
    (w : p ≫ u ≫ k = (s ≫ j) ≫ r) :
    mapOver hs ≫ mapOver hj = mapOver w := by
  apply Cylinder.hom_ext
  · rw [← Category.assoc,south_map,Category.assoc,south_map,south_map,Category.assoc]
  · rw [← Category.assoc,belt_map,Category.assoc,belt_map,belt_map,comp_whiskerRight_assoc]
  · rw [north_map_assoc,north_map,north_map,Category.assoc]

variable {r : Rank} {π : E ⟶ Ordered.BG r} {f g : B ⟶ Ordered.BG r} {P : Track f g}

lemma from_matched (hπ : Fibration π)
    {a : Double p ⟶ pullback f π} {b : Double p ⟶ pullback g π}
    (ha : a ≫ pullback.fst f π = Cylinder.projection p)
    (h : Matched π p a b P) :
    Travels π (Cylinder.projection p ▷ Δ[1] ≫ P.map)
      (a ≫ pullback.snd f π) (b ≫ pullback.snd g π) := by
  obtain ⟨t,ht,q⟩ := h
  have k := transport_test hπ ht a (b ≫ pullback.snd g π)
  rw [ha] at k
  exact k.mpr q
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison HomotopicalAlgebra SSet.modelCategoryQuillen
open private preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {A B V E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
  {J : V ⟶ Ordered.BG r} {z : B ⟶ Ordered.BG r}

lemma records_travel (hπ : Universal π) {l : Lift J z} {d : Reduction π J z}
    (h : Records l d) (a : A ⟶ pullback (d.vector ≫ J) π) :
    Travels π ((a ≫ pullback.fst _ _) ▷ Δ[1] ≫ l.path)
      (a ≫ pullback.snd _ _) (a ≫ d.comparison) := by
  obtain ⟨v,c,hc⟩ := d
  obtain ⟨e,t,ht,k⟩ := (records_iff _ _).mp h
  change l.vector = v at e
  subst v
  apply (transport_test hπ.1 ht a _).mpr
  have he : bottom (track l) t = c := k
  rw [he]
  apply still
  rw [Category.assoc,hc.choose,← Category.assoc]

lemma travel_class (hπ : Universal π) {l m : Lift J z} {d : Reduction π J z}
    (hm : Records m d) (e : l.vector = d.vector)
    {p : A ⟶ B} (hp : Fibration p)
    {a : Cylinder.Double p ⟶ pullback (d.vector ≫ J) π}
    (ha : Realized (Cylinder.projection p) (pullback.fst _ _) a)
    (h : Travels π (Cylinder.projection p ▷ Δ[1] ≫ l.path)
      (a ≫ pullback.snd _ _) (a ≫ d.comparison)) :
    Quot.mk Connects l = Quot.mk _ m := by
  obtain ⟨v,c,hc⟩ := d
  change l.vector = v at e
  subst v
  obtain ⟨t,ht⟩ := (transports _ _ _ hπ _ _ _ (track l)).1
  have hgood := (transports _ _ _ hπ _ _ _ (track l)).2.1 t ht
  have hl : Records l (π := π) ⟨l.vector,bottom (track l) t,hgood⟩ :=
    (records_iff _ _).mpr ⟨rfl,t,ht,rfl⟩
  have w : a ≫ pullback.fst (l.vector ≫ J) π = Cylinder.projection p := ha.choose
  have T := transport_test hπ.1 ht a (a ≫ c)
  rw [w] at T
  apply compatibleInv hπ hl hm
  exact fixedConcordance hgood hc (cancel_double hp
    (Cylinder.fibPull (IsPullback.of_hasPullback _ _) hπ.1) hπ.1 ha
    hgood.choose hc.choose (T.mp h))
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison Whitney Stable.Suspension Stable.Cylinder
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {X Y : Base} {U : RealTower} {n N : ℕ} {y : X ⟶ Stage U n}

abbrev SingSphere (n : ℕ) := TopCat.toSSet.obj (UnitSphere.Total n)

def intoSphere (s : X ⟶ Stage U n) (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) s x) : singularTotal w ⟶ SingSphere n :=
  SphereSpec.ev (Whitney.projection w) ≫ TopCat.toSSet.map
    (sphereMap (adj (X := PlaneSpace n) s) w hw)

def Pair.origin (a : Pair U y) := intoSphere (U := U) a.source a.left a.src
def Pair.imageMap (a : Pair U y) := realizeMap a.map ≫ intoSphere (U := U) y a.right a.dst

lemma Pair.origin_cart (a : Pair U y) :
    IsPullback (singularProj a.left) a.origin a.source (UnitSphere.sing n) :=
  singularPullback (U := U) _ _ a.src

lemma Pair.image_over (a : Pair U y) :
    singularProj a.left ≫ y = a.imageMap ≫ UnitSphere.sing n := by
  change _ = (realizeMap a.map ≫ _) ≫ _
  unfold intoSphere
  rw [Category.assoc,← (singularPullback (U := U) _ _ a.dst).w,← Category.assoc,realize_base]

def coords (f : Y ⟶ SingSphere n) (x : |Y|) := (adj (X := UnitSphere.Total n) f x).down.val.2

lemma coords_ext {f g : Y ⟶ SingSphere n} (h : f ≫ UnitSphere.sing n = g ≫ UnitSphere.sing n)
    (e : ∀ x, coords f x = coords g x) : f = g := by
  have k := congrArg (adj (X := PlaneSpace n)) h
  unfold UnitSphere.sing at k
  rw [post,post] at k
  apply adj_inj (X := UnitSphere.Total n)
  apply ConcreteCategory.hom_ext
  intro x
  exact ULift.ext (Subtype.ext (Prod.ext (congrArg ULift.down
    (ConcreteCategory.congr_hom k x)) (e x)))

lemma coords_pre (f : Y ⟶ SingSphere n) {Z : Base} (i : Z ⟶ Y) (x : |Z|) :
    coords (i ≫ f) x = coords f (SSet.toTop.map i x) := by
  unfold coords
  rw [pre]
  rfl

lemma Pair.coords_action (a : Pair U y) (x : |singularTotal a.left|) :
    let z := SSet.toTop.map (singularProj a.left) x
    coords a.origin x ∈ spaceAt (U := U) a.source z ∧
      coords a.imageMap x = a.act z (coords a.origin x) := by
  let w := a.left
  let p := Whitney.projection w
  let V := adj (X := SphereTotal w) (SphereSpec.ev p)
  have h : V ≫ p = SSet.toTop.map (singularProj w) := by
    have e : SphereSpec.ev p ≫ TopCat.toSSet.map p =
        singularProj w ≫ sSetTopAdj.unit.app X := pullback.condition.symm
    rw [show V ≫ p = _ from (post (SphereSpec.ev p) p).symm,e,pre]
    have t : adj (X := |X|) (sSetTopAdj.unit.app X) = 𝟙 _ := by
      have a := (sSetTopAdj.homEquiv X (SSet.toTop.obj X)).symm_apply_apply (𝟙 _)
      erw [Adjunction.homEquiv_unit,TopCat.toSSet.map_id,Category.comp_id] at a
      exact a
    erw [t,Category.comp_id]
  have e : (V x).val.1 = SSet.toTop.map (singularProj a.left) x :=
    ConcreteCategory.congr_hom h x
  have l : coords a.origin x = pad a.N (V x).val.2 := by
    unfold coords origin intoSphere
    rw [post]
    rfl
  have r : coords a.imageMap x = pad a.M (a.map.act (V x).val.1 (V x).val.2) := by
    unfold coords imageMap intoSphere realizeMap
    rw [← Category.assoc,Sampling.sample_ev,Category.assoc,← TopCat.toSSet.map_comp,post]
    rfl
  dsimp only
  rw [l,r,← e]
  constructor
  · rw [← a.src]; exact (V x).property.1
  · unfold Pair.act
    rw [clip_pad]

open Support.UnitSphereGeometry (tail)
open Specs.JointFoundations.FND08 (prismMap)

lemma coords_band {p : Y ⟶ X} {s : X ⟶ Stage U n} {f : Y ⟶ SingSphere n}
    (w : p ≫ s = f ≫ UnitSphere.sing n)
    {d : Double (UnitSphere.sing n) ⟶ SingSphere (n+1)}
    (S : Ordinary (UnitSphere.proj n) (UnitSphere.proj (n+1)) (addLine U n))
    (ev : ∀ x, adj (X := UnitSphere.Total (n+1)) (belt _ ≫ d) x =
      S.band (sSetTopAdj.counit.app (UnitSphere.Total n)
        (prismMap (SingSphere n) x).1,(prismMap (SingSphere n) x).2.down))
    (x : |Y ⊗ Δ[1]|) :
    coords (belt p ≫ mapOver w ≫ d) x =
      (S.band (adj (X := UnitSphere.Total n) f (prismMap Y x).1,(prismMap Y x).2.down)).down.val.2 := by
  rw [← Category.assoc,belt_map,Category.assoc]
  unfold coords
  rw [pre,TopCat.comp_app,ev]
  have e := ConcreteCategory.congr_hom (JointFoundations.FND08.prismHomeomorphism.2 f) x
  unfold adj
  rw [Adjunction.homEquiv_counit]
  exact congrArg (fun z : (↥|SingSphere n| × ULift.{1} unitInterval) =>
      (S.band (sSetTopAdj.counit.app (UnitSphere.Total n) z.1,z.2.down)).down.val.2) e
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison Whitney Stable.Suspension Stable.Cylinder
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
open Specs.JointFoundations.FND08 (prismMap)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
variable {X Y : Base} {U : RealTower} {n m : ℕ} {v : X ⟶ Stage U m} {h : m ≤ n}
  {a : Pair U (later U v h)} {b : Pair U (later U v (Nat.le.step h))}

lemma act_on {y : X ⟶ Stage U n} (a : Pair U y)
    (k : Y ⟶ singularTotal a.left) (x : |Y|) :
    let z := SSet.toTop.map (k ≫ singularProj a.left) x
    coords (k ≫ a.origin) x ∈ spaceAt (U := U) a.source z ∧
      coords (k ≫ a.imageMap) x = a.act z (coords (k ≫ a.origin) x) := by
  dsimp only
  rw [coords_pre,coords_pre,SSet.toTop.map_comp,TopCat.comp_app]
  exact a.coords_action _

lemma evaluates_square
    (hs : Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩)
    {d : Double (UnitSphere.sing n) ⟶ SingSphere (n+1)}
    (hd : UnitSphere.Evaluates U n d)
    (k : Double (singularProj a.left) ⟶ singularTotal b.left)
    (hk : k ≫ singularProj b.left = Cylinder.projection (singularProj a.left))
    (src : k ≫ b.origin = mapOver a.origin_cart.w ≫ d)
    (dst : (k ≫ b.imageMap) ≫ UnitSphere.sing (n+1) =
      (mapOver a.image_over ≫ d) ≫ UnitSphere.sing (n+1)) :
    k ≫ b.imageMap = mapOver a.image_over ≫ d := by
  obtain ⟨S,poles,band,lo,hi,ev⟩ := hd
  let p := singularProj a.left
  have part {Z : Base} (j : Z ⟶ Double p)
      (e : ∀ x, coords (j ≫ k ≫ b.imageMap) x = coords (j ≫ mapOver a.image_over ≫ d) x) :
      j ≫ k ≫ b.imageMap = j ≫ mapOver a.image_over ≫ d := by
    apply coords_ext _ e
    rw [Category.assoc,dst]; simp only [Category.assoc]
  have act {Z : Base} (j : Z ⟶ Double p) (x : |Z|) :
      let y := SSet.toTop.map (j ≫ Cylinder.projection p) x
      coords (j ≫ mapOver a.origin_cart.w ≫ d) x ∈ spaceAt (U := U) b.source y ∧
      coords (j ≫ k ≫ b.imageMap) x =
        b.act y (coords (j ≫ mapOver a.origin_cart.w ≫ d) x) := by
    have w := act_on b (j ≫ k) x
    simp only [Category.assoc,hk,src] at w
    exact w
  apply Cylinder.hom_ext
  · apply part
    intro x
    obtain ⟨m,e⟩ := act (south p) x
    rw [south_proj] at m e
    rw [e]
    rw [← Category.assoc,south_map,Category.assoc,lo] at m
    rw [← Category.assoc,south_map,Category.assoc,lo,← Category.assoc,south_map,Category.assoc,lo]
    unfold coords at m ⊢
    rw [pre,evalMap] at m
    rw [pre,evalMap,pre,evalMap]
    have l := poles (sSetTopAdj.counit.app (PlaneSpace n) (SSet.toTop.map a.source x))
    have r := poles (sSetTopAdj.counit.app (PlaneSpace n) (SSet.toTop.map (later U v h) x))
    refine (suspension_pole hs _ _ m (fun i => (l.2.2 i).1)).trans ?_
    funext i
    cases i with
    | zero => exact l.1.trans r.1.symm
    | succ i => exact (l.2.2 i).1.trans (r.2.2 i).1.symm
  · apply part
    intro x
    obtain ⟨m,e⟩ := act (belt p) x
    rw [belt_proj,coords_band a.origin_cart.w S ev] at m
    rw [e,belt_proj,coords_band a.origin_cart.w S ev,coords_band a.image_over S ev]
    rw [SSet.toTop.map_comp,TopCat.comp_app] at m ⊢
    let y := (prismMap (singularTotal a.left) x).1
    let t := (prismMap (singularTotal a.left) x).2.down
    obtain ⟨hu,he⟩ := a.coords_action y
    have L := band (adj (X := UnitSphere.Total n) a.origin y) t
    have R := band (adj (X := UnitSphere.Total n) a.imageMap y) t
    obtain ⟨l,r⟩ := suspension_band hs _ _ _ hu m t L.1 L.2
    funext i
    cases i with
    | zero => exact l.trans R.1.symm
    | succ i => exact (r i).trans ((congrArg (fun z : Whitney.Seq =>
        Real.sqrt (1 - (2 * (t : ℝ) - 1)^2) * z i) he.symm).trans (R.2 i).symm)
  · apply part
    intro x
    obtain ⟨m,e⟩ := act (north p) x
    rw [north_proj] at m e
    rw [e]
    rw [← Category.assoc,north_map,Category.assoc,hi] at m
    rw [← Category.assoc,north_map,Category.assoc,hi,← Category.assoc,north_map,Category.assoc,hi]
    unfold coords at m ⊢
    rw [pre,evalMap] at m
    rw [pre,evalMap,pre,evalMap]
    have l := poles (sSetTopAdj.counit.app (PlaneSpace n) (SSet.toTop.map a.source x))
    have r := poles (sSetTopAdj.counit.app (PlaneSpace n) (SSet.toTop.map (later U v h) x))
    refine (suspension_pole hs _ _ m (fun i => (l.2.2 i).2)).trans ?_
    funext i
    cases i with
    | zero => exact l.2.1.trans r.2.1.symm
    | succ i => exact (l.2.2 i).2.trans (r.2.2 i).2.symm
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison Whitney Stable.Cylinder
open HomotopicalAlgebra SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {A B C D E F G : Base}

lemma evaluated_pullback {p : A ⟶ B} {q : C ⟶ D} {u : B ⟶ D} {s : A ⟶ C}
    {v : D ⟶ F} {r : E ⟶ F} {w : B ⟶ F} {l : G ⟶ B} {j : G ⟶ E}
    (P : IsPullback p s u q) (Q : IsPullback l j w r) (hw : w = u ≫ v)
    {a : Double q ⟶ pullback v r} (ha : Realized (Cylinder.projection q) (pullback.fst v r) a) :
    ∃ k : Double p ⟶ G, Realized (Cylinder.projection p) l k ∧
      k ≫ j = mapOver P.w ≫ a ≫ pullback.snd v r := by
  subst w
  let m := pullback.lift (l ≫ u) j (f := v) (g := r) (by rw [Category.assoc,Q.w])
  have M : IsPullback l m u (pullback.fst v r) := by
    apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback v r)
    rw [pullback.lift_snd]
    exact Q
  have e : Cylinder.projection p ≫ u = (mapOver P.w ≫ a) ≫ pullback.fst v r := by
    rw [Category.assoc,ha.choose,mapOver_proj P.w]
  let k := M.lift _ _ e
  refine ⟨k,realizedPullback (baseChange P) M ha (M.lift_fst _ _ _) (M.lift_snd _ _ _),?_⟩
  have eq : k ≫ m = mapOver P.w ≫ a := M.lift_snd _ _ _
  have em : m ≫ pullback.snd v r = j := pullback.lift_snd _ _ _
  rw [← em,← Category.assoc,eq,Category.assoc]

lemma realized_iso {p : A ⟶ B} {q : C ⟶ B} {r : D ⟶ B} {k : A ⟶ C}
    (hk : Realized p q k) (e : C ≅ D) (he : e.hom ≫ r = q) :
    Realized p r (k ≫ e.hom) := by
  have H : IsPullback r e.inv (𝟙 B) q :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,← he,e.inv_hom_id_assoc]⟩
  have I : IsPullback p (𝟙 A) (𝟙 B) p := IsPullback.of_id_snd
  exact realizedPullback I H hk (by rw [Category.assoc,he,hk.choose])
    (by rw [Category.assoc,e.hom_inv_id,Category.comp_id,Category.id_comp])
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison Whitney Stable.Cylinder
open HomotopicalAlgebra SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
variable {X A : Base} {U : RealTower} {n m : ℕ} {v : X ⟶ Stage U m} {h : m ≤ n}
  {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {k : vectorStages U ⟶ compactStages t} (D : Shift.Data π k)

lemma double_naturality {p : A ⟶ X} {u : X ⟶ Stage U n} {f : A ⟶ SingSphere n}
    (w : p ≫ u = f ≫ UnitSphere.sing n) :
    p ≫ u ≫ D.f n = (f ≫ D.i n) ≫ π n := by
  rw [Category.assoc,← (D.H n).w,← Category.assoc,w,Category.assoc]

lemma square_travel (ht : TransitionData t E π)
    {p : A ⟶ X} {u : X ⟶ Stage U n} {f : A ⟶ SingSphere n}
    (w : p ≫ u = f ≫ UnitSphere.sing n)
    (a : Double (UnitSphere.sing n) ⟶
      pullback (nextMap (vectorStages U) n) (UnitSphere.sing (n+1)))
    (b : Double (π n) ⟶ pullback (t n) (π (n+1)))
    (c : Double (UnitSphere.sing n) ⟶ pullback (D.f n ≫ t n) (π (n+1)))
    (ha : a ≫ pullback.fst _ _ = Cylinder.projection _)
    (hc : c ≫ incl (π (n+1)) (D.f n) rfl = mapOver (D.H n).w ≫ b)
    (H : Matched (π (n+1)) (UnitSphere.sing n)
      (a ≫ ((IsPullback.of_hasPullback (nextMap (vectorStages U) n) (UnitSphere.sing (n+1))).paste_vert
        (D.H (n+1))).isoPullback.hom) c (D.P n)) :
    Travels (π (n+1)) (Cylinder.projection p ▷ Δ[1] ≫ u ▷ Δ[1] ≫ (D.P n).map)
      (mapOver w ≫ a ≫ pullback.snd _ _ ≫ D.i (n+1))
      (mapOver (double_naturality D w) ≫ b ≫ pullback.snd _ _) := by
  have F := from_matched (ht.1 (n+1)).1 (by
    rw [Category.assoc,IsPullback.isoPullback_hom_fst,ha]) H
  have eq : c ≫ pullback.snd _ _ = mapOver (D.H n).w ≫ b ≫ pullback.snd _ _ := by
    rw [← Category.assoc,← hc,Category.assoc,incl,pullback.lift_snd]
  rw [Category.assoc,IsPullback.isoPullback_hom_snd,eq] at F
  have G := travel_pre F (mapOver w)
  rw [← comp_whiskerRight_assoc,← mapOver_proj w,comp_whiskerRight_assoc,
    ← Category.assoc (mapOver w) (mapOver (D.H n).w),
    compose_double w (D.H n).w (double_naturality D w)] at G
  exact G

lemma pull_box {p q u v : X ⊗ Δ[1] ⟶ sphereStage n} (H : Shift.Box p q u v) (i : A ⟶ X) :
    Shift.Box (i ▷ Δ[1] ≫ p) (i ▷ Δ[1] ≫ q) (i ▷ Δ[1] ≫ u) (i ▷ Δ[1] ≫ v) := by
  obtain ⟨S,l,r,e,f⟩ := H
  refine ⟨(i ▷ Δ[1]) ▷ Δ[1] ≫ S,by rw [ι₀_comp_assoc,l],by rw [ι₁_comp_assoc,r],?_,?_⟩
  · rw [← comp_whiskerRight_assoc,ι₀_comp,comp_whiskerRight_assoc,e]
  · rw [← comp_whiskerRight_assoc,ι₁_comp,comp_whiskerRight_assoc,f]

lemma sample_travel [X.Finite] (ht : TransitionData t E π) {y : X ⟶ Stage U n}
    {a : Pair U y} {l : Lift (D.f n) (y ≫ D.f n)} (h : Sample D a l) :
    Travels (π n) (singularProj a.left ▷ Δ[1] ≫ l.path)
      (a.origin ≫ D.i n) (a.imageMap ≫ D.i n) := by
  let P := modelAt (U := U) (D.H n) a.source a.left a.src
  let Q := modelAt (U := U) (D.H n) y a.right a.dst
  have H := records_travel (ht.1 n) ((sample_iff D a l).mp h) P.cart.isoPullback.hom
  change Travels (π n) ((P.cart.isoPullback.hom ≫ pullback.fst _ _) ▷ Δ[1] ≫ l.path)
    (P.cart.isoPullback.hom ≫ pullback.snd _ _)
    (P.cart.isoPullback.hom ≫ P.cart.isoPullback.inv ≫ realizeMap a.map ≫ Q.into) at H
  rw [P.cart.isoPullback_hom_fst,P.cart.isoPullback_hom_snd,Iso.hom_inv_id_assoc] at H
  unfold Pair.imageMap
  rw [Category.assoc]
  exact H

lemma tested_sample [X.Finite] (ht : TransitionData t E π) {y : X ⟶ Stage U n}
    {a : Pair U y} {l r : Lift (D.f n) (y ≫ D.f n)} (h : Sample D a l)
    (e : r.vector = a.source)
    {p : A ⟶ X} (hp : Fibration p) {j : Double p ⟶ singularTotal a.left}
    (hj : Realized (Cylinder.projection p) (singularProj a.left) j)
    (H : Travels (π n) (Cylinder.projection p ▷ Δ[1] ≫ r.path)
      (j ≫ a.origin ≫ D.i n) (j ≫ a.imageMap ≫ D.i n)) :
    Quot.mk Connects r = Quot.mk _ l := by
  let P := modelAt (U := U) (D.H n) a.source a.left a.src
  let Q := modelAt (U := U) (D.H n) y a.right a.dst
  have R := realized_iso hj P.cart.isoPullback P.cart.isoPullback_hom_fst
  apply travel_class (ht.1 n) ((sample_iff D a l).mp h) e hp R
  change Travels (π n) _ ((j ≫ P.cart.isoPullback.hom) ≫ pullback.snd _ _)
    ((j ≫ P.cart.isoPullback.hom) ≫ P.cart.isoPullback.inv ≫ realizeMap a.map ≫ Q.into)
  rw [Category.assoc,P.cart.isoPullback_hom_snd,Category.assoc,Iso.hom_inv_id_assoc]
  unfold Pair.imageMap at H
  rw [Category.assoc (realizeMap a.map)] at H
  exact H

lemma eval_over {p : A ⟶ X} {u : X ⟶ Stage U n} {f : A ⟶ SingSphere n}
    (w : p ≫ u = f ≫ UnitSphere.sing n)
    {a : Double (UnitSphere.sing n) ⟶
      pullback (nextMap (vectorStages U) n) (UnitSphere.sing (n+1))}
    (ha : a ≫ pullback.fst _ _ = Cylinder.projection _) :
    (mapOver w ≫ a ≫ pullback.snd _ _) ≫ UnitSphere.sing (n+1) =
      Cylinder.projection p ≫ u ≫ nextMap (vectorStages U) n := by
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc a,ha,
    ← Category.assoc,← mapOver_proj w,Category.assoc]
end IndexGeometry.TOP08.Difference.Geometry

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension FamilyExtension Comparison Whitney Stable.Cylinder
open HomotopicalAlgebra SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 160000
variable {X : Base} {U : RealTower} {m : ℕ}
  {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {k : vectorStages U ⟶ compactStages t} (D : Shift.Data π k)

theorem join_compatibility [X.Finite] (ht : TransitionData t E π)
    (v : X ⟶ Stage U m) : JoinCompatibility D v := by
  intro n h a b hs l r s hl hr hb
  have e : b.source = a.source ≫ nextMap (vectorStages U) n := eq_of_heq hs.2.1
  have hy : later U v (Nat.le.step h) = later U v h ≫ nextMap (vectorStages U) n := by
    unfold later nextMap
    rw [Category.assoc,← CategoryTheory.Functor.map_comp]
    apply congrArg (fun i : m ⟶ n+1 => v ≫ (vectorStages U).map i)
    exact Subsingleton.elim _ _
  obtain ⟨d,g,c,hd,ev,hg,_,hc,H⟩ := D.square n
  obtain ⟨j,hj,src⟩ := evaluated_pullback a.origin_cart b.origin_cart e hd
  have dst := evaluates_square hs ev j hj.choose src (by
    exact (show (j ≫ b.imageMap) ≫ UnitSphere.sing _ = Cylinder.projection (singularProj a.left) ≫ later U v h ≫ nextMap (vectorStages U) n by
      rw [Category.assoc,← b.image_over,← Category.assoc,hj.choose,hy]).trans (eval_over a.image_over hd.choose).symm)
  have el := sample_vector D hl
  have er : r.vector = b.source := hr.1.trans (by rw [el,e])
  have hp := SphereComparison.horns X _ _ (spherical a.left).1
  apply tested_sample D ht hb er hp hj
  have L := square_travel D ht a.origin_cart.w d g c hd.choose hc H
  have R := square_travel D ht a.image_over d g c hd.choose hc H
  have old := travel_double (double_naturality D a.origin_cart.w)
    (double_naturality D a.image_over) (P := l.path)
    (l.start.trans (by rw [el])) l.finish (sample_travel D ht hl)
  have G := travel_post old (g := t n) (f := g ≫ pullback.snd _ _) (π := π (n+1))
    (by rw [Category.assoc,← pullback.condition,← Category.assoc,hg.choose])
  rw [Category.assoc] at G
  have B := pull_box hr.2 (Cylinder.projection (singularProj a.left))
  rw [el] at B
  have start : (j ≫ b.origin ≫ D.i (n+1)) ≫ π (n+1) =
      ι₀ ≫ Cylinder.projection (singularProj a.left) ▷ Δ[1] ≫ r.path := by
    rw [ι₀_comp_assoc,r.start,er,Category.assoc,Category.assoc,← (D.H (n+1)).w,
      ← Category.assoc b.origin,← b.origin_cart.w,Category.assoc (singularProj b.left),← Category.assoc j,hj.choose]
  refine travel_box (ht.1 (n+1)).1 B start ?_ ?_ G
  · rw [← Category.assoc j b.origin,src]
    simpa only [Category.assoc] using L
  · rw [← Category.assoc j b.imageMap,dst]
    simp only [Category.assoc]
    exact R

theorem correspondence : ComparisonTheorem := by
  intro E π t U k hu ht _ D X _ m v
  exact assemble D v ht (fixed_comparison D ht v) (join_exists hu v)
    (join_compatibility D ht v) (pointSample D v)

theorem classification : Classification :=
  classification_of_correspondence correspondence

end IndexGeometry.TOP08.Difference.Geometry

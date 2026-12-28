import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MANameViews
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Generics
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02.MANameViews
open Core Core.Names Core.Forcing Core.Atomic Core.ForcingSyntax
open Mixing TruthProof AtomicProof NameProof
open private Context Context.self Context.sym Context.compose Context.transport
  Context.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private hitM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open TwoStep
open private Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {P R : A} {G : Set A}
local notation "NM" => isName E P
local notation "EQ" => test E C.equal P R
local notation "IN" => test E C.member P R

private theorem atoms (d : Data E C P R) (g : genericOver E P R G) :
    ∃ (Y : Type w) (J : Y → Y → Prop) (v : A → Y),
      (∀ y, ∃ x, NM x ∧ v x = y) ∧
      (∀ x y, NM x → NM y → (v x = v y ↔ ∃ p ∈ G, EQ x y p)) ∧
      (∀ x y, NM x → NM y → (J (v x) (v y) ↔ ∃ p ∈ G, IN x y p)) := by
  classical
  have c : Context E C P R :=
    Data.ctx d
  have part := g.1.1
  have dir := g.1.2.2.2
  let e := fun x y => ∃ p ∈ G, EQ x y p
  let m := fun x y => ∃ p ∈ G, IN x y p
  have symm {x y} : e x y → e y x := by
    rintro ⟨p,hp,f⟩
    exact ⟨p,hp,d.symEq (part p hp) f⟩
  have trans {x y z} : e x y → e y z → e x z := by
    rintro ⟨p,hp,f⟩ ⟨q,hq,k⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r,hr,Context.compose c y x z r (part r hr)
      ((d.V.2.2 x y).2.1 p r (part p hp) (part r hr) rp f)
      ((d.V.2.2 y z).2.1 q r (part q hq) (part r hr) rq k)⟩
  have move {x y a b} : e x a → e y b → m x y → m a b := by
    rintro ⟨p,hp,f⟩ ⟨q,hq,k⟩ ⟨s,hs,l⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    obtain ⟨t,ht,tr,ts⟩ := dir r hr s hs
    have h := part t ht
    exact ⟨t,ht,Context.transport c h
      ((d.V.2.2 x a).2.1 p t (part p hp) h (d.tr h (part r hr) (part p hp) tr rp) f)
      ((d.V.2.2 y b).2.1 q t (part q hq) h (d.tr h (part r hr) (part q hq) tr rq) k)
      (d.down (part s hs) h ts l)⟩
  let N := {x // NM x}
  let S : Setoid N := {
    r := fun x y => e x.val y.val
    iseqv := ⟨fun x => by
      obtain ⟨p,hp⟩ := g.1.2.1
      exact ⟨p,hp,d.selfEq (part p hp) _⟩,
      fun {_ _} h => symm h, fun {_ _ _} h k => trans h k⟩ }
  obtain ⟨a,ha⟩ := (emptySetSemantics E).mp (d.H _ ((memZF _).mpr (.inr (.inl rfl))))
  let zero : N := ⟨a,(unfoldName d.H P a).mpr fun i hi => (ha i hi).elim⟩
  let v : A → Quotient S := fun x => Quotient.mk S (if h : NM x then ⟨x,h⟩ else zero)
  have val (x) (hx : NM x) : v x = Quotient.mk S ⟨x,hx⟩ := by simp [v,hx]
  let J : Quotient S → Quotient S → Prop :=
    Quotient.lift₂ (fun x y : N => m x.val y.val)
      (fun _ _ _ _ h k => propext ⟨move h k,move (symm h) (symm k)⟩)
  refine ⟨_,J,v,?_,?_,?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | _ x => exact ⟨x.val,x.property,val _ x.property⟩
  · intro x y hx hy
    rw [val x hx,val y hy]
    exact Quotient.eq
  · intro x y hx hy
    rw [val x hx,val y hy]
    rfl

private theorem viewOfGeneric (d : Data E C P R) (g : genericOver E P R G) :
    ∃ (Y : Type w) (J : Y → Y → Prop) (v : A → Y), Core.MANameViews.View E C P R G J v := by
  obtain ⟨Y,J,v,onto,eq,mem⟩ := atoms d g
  refine ⟨Y,J,v,g,onto,?_,?_⟩
  · intro x nx y
    obtain ⟨u,nu,rfl⟩ := onto y
    have c : Context E C P R :=
      Data.ctx d
    have step := hitM (C := C) ⟨d.V.1,conditionSet d.H _ P R,conditionSet d.H _ P R⟩
      d.ord.2.2 g u x (fun _ _ h => (Context.childName c nx h).2)
    refine (mem u x nu nx).trans (step.trans ?_)
    constructor
    · rintro ⟨z,p,h,hp,k⟩
      exact ⟨p,hp,z,h,((eq u z nu (Context.childName c nx h).1).mpr k).symm⟩
    rintro ⟨p,hp,z,h,k⟩
    exact ⟨z,p,h,hp,(eq u z nu (Context.childName c nx h).1).mp k.symm⟩
  intro α n a b na nb t
  have part := g.1.1
  have dir := g.1.2.2.2
  have names {k} {b : Fin k → A} (h : ∀ i, NM (b i)) :
      ∀ i, NM (Sum.elim a b i) := by
    rintro (i|i)
    · exact na i
    · exact h i
  have comp {k} (b : Fin k → A) :
      Sum.elim (v ∘ a) (v ∘ b) = v ∘ Sum.elim a b := by
    funext i
    cases i <;> rfl
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j =>
    rw [ForcingSyntax.truth,comp]
    exact eq _ _ (names nb i) (names nb j)
  | member i j =>
    rw [ForcingSyntax.truth,comp]
    exact mem _ _ (names nb i) (names nb j)
  | neg t ih =>
    refine (not_congr (ih b nb)).trans ?_
    constructor
    · intro h
      let D : ClassCode A := ⟨0,⊤,Fin.elim0⟩
      have full : Core.classSet E D = Set.univ := by
        let _ := interpret E
        ext x
        simp [Core.classSet,D,Core.satisfies]
      have dec := (forcingSets E d.H P R C D a t b).2.1
      rw [full] at dec
      obtain ⟨p,hp,k⟩ := FormulaTruth.meet d.ord g dec
      exact ⟨p,hp,k.resolve_left fun f => h ⟨p,hp,f⟩⟩
    rintro ⟨p,hp,k⟩ ⟨q,hq,f⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact k r (part r hr) rp ((d.goodF a t b).1 q r (part q hq) (part r hr) rq f)
  | conj t u it iu =>
    refine (and_congr (it b nb) (iu b nb)).trans ?_
    constructor
    · rintro ⟨⟨p,hp,f⟩,q,hq,k⟩
      obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
      exact ⟨r,hr,(d.goodF a t b).1 p r (part p hp) (part r hr) rp f,
        (d.goodF a u b).1 q r (part q hq) (part r hr) rq k⟩
    rintro ⟨p,hp,f⟩
    exact ⟨⟨p,hp,f.1⟩,p,hp,f.2⟩
  | @ex n t ih =>
    have step (x : A) (nx : NM x) :
        ForcingSyntax.truth J (v ∘ a) t (Fin.snoc (v ∘ b) (v x)) ↔
          ∃ p ∈ G, forces E C P R Set.univ a t (Fin.snoc b x) p := by
      have e : (Fin.snoc (α := fun _ => Y) (v ∘ b) (v x)) =
          v ∘ (Fin.snoc (α := fun _ => A) b x) := by
        funext i
        cases i using Fin.lastCases <;> simp
      rw [e]
      apply ih
      intro i
      cases i using Fin.lastCases with
      | last => simpa using nx
      | cast i => simpa using nb i
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,nx,rfl⟩ := onto y
      obtain ⟨p,hp,k⟩ := (step x nx).mp h
      refine ⟨p,hp,?_⟩
      intro q hq qp
      exact ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,
        (d.goodF a t (Fin.snoc b x)).1 p q (part p hp) hq qp k⟩
    rintro ⟨p,hp,h⟩
    obtain ⟨x,nx,k⟩ := (Mixing.ground E d.H d.ac C P R d.ord d.V).2.1 a b t p (part p hp) h
    exact ⟨v x,(step x nx).mpr ⟨p,hp,k⟩⟩

theorem through : Specs.JointFoundations.FND02.MANameViews.through_type.{w} := by
  intro A _ _ E H ac C P R p ord _ valid a ha
  let family := (fun D => {x | E x D}) '' {D | dense E P R D}
  have count : family.Countable := (Set.to_countable _).image _
  obtain ⟨G,sub,ag,up,dir,hits⟩ := Forcing.countableDenseFilter {x | E x P} (stronger E R)
    ord.2.2.1 (fun x hx y hy z hz => ord.2.2.2 x y z hx hy hz) family count (by
      rintro _ ⟨D,hD,rfl⟩
      exact ⟨fun {x} hx => hD.1 x hx,hD.2⟩) a ha
  have g : genericOver E P R G :=
    ⟨⟨fun _ h => sub h,⟨a,ag⟩,up,dir⟩,fun D h => hits _ ⟨D,h,rfl⟩⟩
  obtain ⟨Y,J,v,view⟩ := viewOfGeneric (C := C) ⟨H,ac,ord,valid⟩ g
  exact ⟨G,Y,J,v,ag,view⟩

end JointFoundations.FND02.MANameViews

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureGCHAbove
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CollapseMeasure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LevelSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureCondensation
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Constructible Core.Canonical Core.Condensation Codes Codes.Grid
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private Constructible.nextEx Constructible.nextOrd Constructible.edgesEx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private imageFixed allFixed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CollapseMeasure

namespace Above
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {k U l s o i p θ : M} {D : Machine E o} {P : Programs} {q c : Form (Fin 3)}

private theorem adjoin (H : modelsZF E) (hs : isSuccessorCardinal E l s)
    (lim : OrdinalRec.limitAt E s) (hp : injectsInto E p l) (x : M) :
    ∃ t, injectsInto E t l ∧ setIncl E p t ∧ E x t := by
  by_cases hx : E x p
  · exact ⟨p,hp,fun _ => id,hx⟩
  obtain ⟨u,hu⟩ := two H x x
  obtain ⟨v,hv⟩ := two H p u
  obtain ⟨t,ht⟩ := unionSet H v
  have mem (a) : E a t ↔ E a p ∨ a = x := by
    rw [ht]
    constructor
    · rintro ⟨b,hb,h⟩
      rcases (hv b).mp hb with rfl|rfl
      · exact .inl h
      · exact .inr (((hu a).mp h).elim id id)
    · rintro (h|rfl)
      · exact ⟨p,(hv p).mpr (.inl rfl),h⟩
      · exact ⟨u,(hv u).mpr (.inr rfl),(hu _).mpr (.inl rfl)⟩
  obtain ⟨y,ys,ly⟩ := higher hs.2.1.1 lim hs.2.2.1
  refine ⟨t,injectionTrans H ?_ (((successorBounds E H l s hs).2.2 y).mp ys).2,
    fun a h => (mem a).mpr (.inl h),(mem x).mpr (.inr rfl)⟩
  obtain ⟨f,hf,rg,inj⟩ := hp
  let R := fun a b => graphValue E f a b ∨ (a = x ∧ b = l)
  let r : Form (Option (Option (Fin 3))) :=
    Core.eval (some (some 0)) (some none) none ⊔
    (Core.eq (some none) (some (some 1)) ⊓ Core.eq none (some (some 2)))
  have spec (a b) : instanceRel E r ![f,x,l] a b ↔ R a b :=
    (sat_or ..).trans (or_congr (sat_eval ..) ((sat_inf ..).trans (and_congr (sat_eq ..) (sat_eq ..))))
  refine (buildInjection H t y R r ![f,x,l] spec ?_ ?_ ?_).1
  · intro a ha
    rcases (mem a).mp ha with h|rfl
    · have ne : a ≠ x := fun e => hx (e ▸ h)
      simpa [R,ne] using hf.1.2 a h
    · have n (b) : ¬ graphValue E f a b := fun z => hx ((hf.1.1 a).mpr ⟨b,z⟩)
      simp [R,n]
  · rintro a b _ (h|⟨_,rfl⟩)
    · exact (ordMember hs.2.1.1 ys).1 l ly b (rg a b h)
    · exact ly
  · rintro a b z _ _ (h|⟨rfl,rfl⟩) (g|⟨e,d⟩)
    · exact inj a b z h g
    · exact (noSelf H l (d ▸ rg a z h)).elim
    · exact (noSelf H _ (rg b _ g)).elim
    · exact e.symm

private theorem sequences (C : Context D P) (L : HierarchyLaws E P false true U)
    (W : Laws E P true U q c) (ht : isOrdSet E θ) :
    ∃ F G, Sequences E P q U θ F G := by
  obtain ⟨d,hd⟩ := Constructible.nextEx C.H θ
  have od := Constructible.nextOrd C.H ht hd
  let a : Option (Option (Fin 1)) := some (some 0)
  let r := levelForm P true a (some none) none
  let t := atForm true q a (some none) none
  have fr (j m) : instanceRel E r ![U] j m ↔ level E P false true U j m :=
    levelFormSpec C true (fun z : Option (Option (Fin 1)) => z.elim m (fun i => i.elim j ![U])) a (some none) none
  have ft (j m) : instanceRel E t ![U] j m ↔ At E true U q j m :=
    Canonical.atSpec true q (fun z : Option (Option (Fin 1)) => z.elim m (fun i => i.elim j ![U])) a (some none) none
  obtain ⟨F,⟨gf,hf⟩,_⟩ := exactGraph E C.H r ![U] d (by
    intro j hj
    simp only [fr]
    exact L.1 j (ordMember od hj))
  obtain ⟨G,⟨gg,hg⟩,_⟩ := exactGraph E C.H t ![U] d (by
    intro j hj
    simp only [ft]
    exact W.1 j (ordMember od hj))
  refine ⟨F,G,d,hd,gf,gg,fun j hj => ?_⟩
  simp only [hf,hg,hj,true_and,fr,ft,iff_self,implies_true,and_self]

private theorem segment (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isOrdSet E k) (p : M) :
    ∃ Θ A, E k Θ ∧ satisfies E (regularCardinal ()) (fun _ => Θ) ∧
      (∃ R V, hierarchy E R V ∧ V Θ A) ∧ setIncl E p A := by
  obtain ⟨r,v,h⟩ := cumulativeHierarchy.{w}
  have J := h E H Fin.elim0
  obtain ⟨i,B,vi,pB⟩ := J.2.2.2.2 p
  have oi := J.2.1 i B vi
  obtain ⟨z,oz,iz,kz⟩ : ∃ z, isOrdSet E z ∧ setIncl E i z ∧ setIncl E k z := by
    rcases (ordinalComparison E H i k oi hk).1 with e|e|e
    · exact ⟨k,hk,hk.1 i e,fun _ => id⟩
    · subst i
      exact ⟨k,hk,fun _ => id,fun _ => id⟩
    · exact ⟨i,oi,fun _ => id,oi.1 k e⟩
  obtain ⟨Θ,zT,it,inf,cf⟩ := regularAbove E H ac z oz
  have lt (a) (oa : isOrdSet E a) (az : setIncl E a z) : E a Θ := by
    rcases (ordinalComparison E H a z oa oz).2.2.2.1.mp az with e|rfl
    · exact it.1.1 z zT a e
    · exact zT
  obtain ⟨A,va,_⟩ := J.2.2.1 Θ it.1
  refine ⟨Θ,A,lt k hk kz,?_,⟨_,_,J,va⟩,fun a ha =>
    (J.2.2.2.1 i B vi).2.2.2.2.1 Θ A va (lt i oi iz) a
      ((J.2.2.2.1 i B vi).1 p pB a ha)⟩
  exact (cofinalRealize E (fun _ => Θ) () ()).2.2.mpr
    ⟨(sizeRealize E (fun _ => Θ) () ()).2.2.2.mpr ⟨it,inf⟩,cf⟩

private theorem descend (C : Context D P) (ac : satisfies E choiceAx default)
    (cond : Assertion E P q) (n : normalMeasure E k U)
    (hk : isOrdSet E k) (il : isInitial E l) (ol : setIncl E o l) (kl : setIncl E k l)
    (ot : isOrdSet E θ) (lim : OrdinalRec.limitAt E θ)
    {F G : M} (seq : Sequences E P q U θ F G)
    (small : injectsInto E p l) (kp : E k p) (up : E U p) (tp : E θ p)
    (fp : E F p) (gp : E G p) (lp : setIncl E l p) :
    ∃ Y B f, setIncl E p Y ∧ injectsInto E Y l ∧ sameSize E Y B ∧
      Core.transSet E B ∧ graphOn E f Y ∧ isRange E f B ∧
      Core.Collapse.equation E (fun x => E x Y) E (graphValue E f) ∧
      Result E P q U θ Y f := by
  obtain ⟨Θ,A,kt,reg,seg,pa⟩ := segment C.H ac hk p
  obtain ⟨a,ha,_⟩ := Constructible.edgesEx C.H A
  have enc : Encode E A E a := by
    intro w
    rw [ha]
    exact exists_congr fun _ => and_congr_right' (exists_congr fun _ =>
      and_congr_right' and_comm)
  have ok : StructureOK E false A a A :=
    ⟨fun h => h k (pa k kp),enc.onSet,fun _ _ => id⟩
  obtain ⟨Y,py,yl,e,sub,tu,_⟩ :=
    skolemHull E C.H ac o C.ho D P C.Lw C.R A a ok l il ol p pa small
  have ea (x y) (hx : E x A) (hy : E y A) := enc.eval C.H hx hy
  have ey (x y) (hx : E x Y) (hy : E y Y) :=
    ((sub.2.2.2 x hx).2 y hy).trans (ea x y (sub.2.2.1 x hx) (sub.2.2.1 y hy))
  have el := (elementaryTruth E C.H o C.ho D P C.Lw C.R false Y e Y A a A).mpr ⟨sub,tu⟩
  obtain ⟨B,f,iso,eqn,res⟩ := cond k U θ Θ A Y e a F G n ot lim kt reg seg seq
    (py k kp) (py U up) (py θ tp) (py F fp) (py G gp) ey ea el
    (.inl fun x hx => py x (lp x (kl x hx)))
  obtain ⟨tr,dom,_,ran,inj,_⟩ := iso.2
  refine ⟨Y,B,f,py,yl,⟨f,iso.1,ran,inj⟩,tr,iso.1,ran,?_,res⟩
  intro x b fx z
  rw [eqn x b fx z]
  exact exists_congr fun t => and_congr_right fun h =>
    and_congr_left' (ey t x h (dom x b fx))

private theorem capture (C : Context D P) (ac : satisfies E choiceAx default)
    (cond : Assertion E P q) (W : Laws E P true U q c)
    (L : HierarchyLaws E P false true U) (n : normalMeasure E k U)
    (all : ∀ x, ∃ i m, level E P false true U i m ∧ E x m)
    (hs : isSuccessorCardinal E l s) (ol : setIncl E o l) (kl : setIncl E k l)
    (x : M) (xl : setIncl E x l) :
    ∃ j b, E j s ∧ level E P false true U j b ∧ E x b := by
  have H := C.H
  have hk := ((sizeRealize E (fun _ => k) () ()).2.2.1.mp n.1.1).1
  obtain ⟨i,m,hi,xm⟩ := all x
  obtain ⟨θ,it,ot,⟨w',hw,wt⟩,_⟩ := regularAbove E H ac i (L.2.1 i m hi).1
  have lim := infiniteInitialLimit E H θ w' ot hw wt
  obtain ⟨a,ha,_⟩ := L.1 θ ot.1
  have xa := ((L.2.1 θ a ha).2.2.2.1 i m it hi).1 x xm
  obtain ⟨r,hr,_⟩ := W.1 θ ot.1
  obtain ⟨F,G,seq⟩ := sequences C L W ot.1
  have sl := infiniteInitialLimit E H s o hs.2.1 C.ho
    (successorRegularity E H ac l s o hs C.ho ol).1
  have add := fun {p} => @adjoin M _ E l s p H hs sl
  obtain ⟨p₁,b₁,d₁,h₁⟩ := add (show injectsInto E l l from inclusionInjection H fun _ => id) l
  obtain ⟨p₂,b₂,d₂,h₂⟩ := add b₁ x
  obtain ⟨p₃,b₃,d₃,h₃⟩ := add b₂ k
  obtain ⟨p₄,b₄,d₄,h₄⟩ := add b₃ U
  obtain ⟨p₅,b₅,d₅,h₅⟩ := add b₄ θ
  obtain ⟨p₆,b₆,d₆,h₆⟩ := add b₅ F
  obtain ⟨p,b,d,h⟩ := add b₆ G
  have lp : setIncl E l p := fun t ht => d t (d₆ t (d₅ t (d₄ t (d₃ t (d₂ t (d₁ t ht))))))
  have tp := d θ (d₆ θ h₅)
  obtain ⟨Y,B,f,py,yl,sz,tr,gf,ran,eqn,res⟩ :=
    descend C ac cond n hk hs.1 ol kl ot.1 lim seq b
      (d k (d₆ k (d₅ k (d₄ k h₃)))) (d U (d₆ U (d₅ U h₄))) tp (d F h₆) h lp
  have xy := py x (d x (d₆ x (d₅ x (d₄ x (d₃ x h₂)))))
  have ly : setIncl E l Y := fun t ht => py t (lp t ht)
  have fx := imageFixed H eqn gf xy fun t ht =>
    ⟨ly t (xl t ht),allFixed H hs.1.1 gf eqn ly t (xl t ht)⟩
  obtain ⟨j,z,u,fj,fz,_,lev,_⟩ := res θ (py θ tp) (.inr rfl) a r ha hr
  have jb : E j B := (ran j).mpr ⟨θ,fj⟩
  have jl := injectionTrans H (inclusionInjection H (tr j jb))
    (injectionTrans H (sizeInjections H sz).2 yl)
  exact ⟨j,z,((successorBounds E H l s hs).2.2 j).mpr ⟨(L.2.1 j z lev).1,jl⟩,
    lev,(eqn a z fz x).mpr ⟨x,xy,xa,fx⟩⟩

private theorem count (C : Context D P) (ac : satisfies E choiceAx default)
    (L : HierarchyLaws E P false true U)
    (hs : isSuccessorCardinal E l s) (ol : setIncl E o l)
    (early : ∀ x, setIncl E x l → ∃ j b, E j s ∧ level E P false true U j b ∧ E x b)
    (hp : ∀ x, E x p ↔ setIncl E x l) : sameSize E p s := by
  have H := C.H
  obtain ⟨m,hm,_,size⟩ := levelSizes E H ac o C.ho D P C.Lw C.R true U s hs.2.1.1
  have pm : setIncl E p m := by
    intro x hx
    obtain ⟨j,b,js,lev,xb⟩ := early x ((hp x).mp hx)
    exact ((L.2.1 s m hm).2.2.2.1 j b js lev).1 x xb
  have os := (successorRegularity E H ac l s o hs C.ho ol).1
  refine cantorBernstein E H p s
    (injectionTrans H (inclusionInjection H pm) (sizeInjections H (size os)).1) ?_
  obtain ⟨t,⟨ct,it⟩,_⟩ := cardinalExists E H ac p
  have nt : ¬ injectsInto E t l := fun h => (cantorPower E H l p hp).2.1
    (injectionTrans H (sizeInjections H ct.2.1).1 h)
  have st := (successorBounds E H l s hs).2.1 t it.1 nt
  exact injectionTrans H (inclusionInjection H
    ((ordinalComparison E H s t hs.2.1.1 it.1).2.2.2.1.mpr st)) (sizeInjections H ct.2.1).2

end Above

theorem measureGCHAbove_conditional
    (premise : Specs.JointFoundations.FND02.measureCondensation_type.{w}) :
    Specs.JointFoundations.FND02.measureGCHAbove_type.{w} := by
  obtain ⟨P,q,c,h⟩ := premise
  refine ⟨P,?_⟩
  intro M _ E H
  obtain ⟨machine,W,cond⟩ := h E H
  refine ⟨machine,?_⟩
  intro ac k U n all o l s ho hs ol kl
  obtain ⟨D,laws,rep,_⟩ := machine o ho
  have C : Context D P := ⟨H,ho,laws,rep⟩
  have L := (constructibleHierarchy E H o ho D P laws rep U).2.2.2.2
  have early := Above.capture C ac (cond ac) (W U) L n all hs ol kl
  exact ⟨early,fun _ hp => Above.count C ac L hs ol early hp⟩

end JointFoundations.FND02

universe v8_closure_d11e93b85c202261_u0
theorem _root_.«JointFoundations».«FND02».«measureGCHAbove» : _root_.«Specs».«JointFoundations».«FND02».«measureGCHAbove_type».{v8_closure_d11e93b85c202261_u0} :=
  @_root_.«JointFoundations».«FND02».«measureGCHAbove_conditional».{v8_closure_d11e93b85c202261_u0} (@_root_.«JointFoundations».«FND02».«measureCondensation».{v8_closure_d11e93b85c202261_u0})

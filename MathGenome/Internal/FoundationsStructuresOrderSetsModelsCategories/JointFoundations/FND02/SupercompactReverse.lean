import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SupercompactReverse
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Seed
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Supercompact
variable {V : Type w} [Nonempty V] {E : V → V → Prop} {M : Set V} {j : V → M}
  {κ lam P : V}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s4" x:max => some (some (some (some x)))


private theorem realCard {α : Type} (a b : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (Core.cardinalOf a b) s ↔
      isCardOf E (s a) (s b) :=
  (sizeRealize E s a b).2.1

theorem space (H : modelsZF E) (κ lam : V) :
    ∃ P, Core.smallSubsetSpace E κ lam P := by
  obtain ⟨p,hp⟩ := power H lam
  have spec (x : V) : Core.satisfies E
      (Core.bex (s1 (0 : Fin 1)) (Core.cardinalOf v1 v0))
      (fun i => i.elim x (fun _ => κ)) ↔ Core.sizeBelow E x κ := by
    simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,
      realCard,Option.elim,Core.sizeBelow,Core.measureCardinality]
    rfl
  obtain ⟨P,hP⟩ := cut H p _ _ _ spec
  exact ⟨P,fun x => (hP x).trans (and_congr_left' (hp x))⟩

private def rangeLaw (R : V → V → Prop) (k l p : V) : Prop :=
  ∀ d, R d k → ∀ f, Core.graphOn R f d →
    (∀ x y, Core.graphValue R f x y → R y l) →
    (∀ x y t, Core.graphValue R f x t → Core.graphValue R f y t → x = y) →
    ∃ z, R z p ∧ isRange R f z

private theorem ranges (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ko : isOrdSet E κ) (sp : Core.smallSubsetSpace E κ lam P) :
    rangeLaw E κ lam P := by
  intro d hd f g into inj
  obtain ⟨z,r,_⟩ := existsRange E H f
  obtain ⟨μ,⟨c,_⟩,_⟩ := cardinalExists E H ac z
  have e : sameSize E d μ := sizeTrans H ⟨f,g,r,inj⟩ c.2.1
  have hm : E μ κ := by
    rcases (ordinalComparison E H μ d c.1 (ordMember ko hd)).1 with h|h|h
    · exact ko.1 d hd μ h
    · exact h.symm ▸ hd
    · obtain ⟨i,k⟩ := sizeInjections H e
      exact (c.2.2 d h (sizeTrans H c.2.1 (cantorBernstein E H μ d k i))).elim
  refine ⟨z,(sp z).mpr ⟨?_,μ,hm,?_⟩,r⟩
  · intro y hy
    obtain ⟨x,h⟩ := (r y).mp hy
    exact into x y h
  · exact (sizeRealize E (fun b : Bool => if b then μ else z) false true).2.1.mpr c

private theorem transfer (h : Core.classEmbedding E M j) (law : rangeLaw E κ lam P) :
    rangeLaw (fun a b : M => E a.val b.val) (j κ) (j lam) (j P) := by
  let _ : Nonempty M := Nonempty.map j inferInstance
  let into : Form (Option (Option (Fin 3))) :=
    Core.univ (Core.univ ((Core.eval v2 v1 v0).imp (Core.mem v0 (s4 1))))
  let inj : Form (Option (Option (Fin 3))) :=
    Core.univ (Core.univ (Core.univ ((Core.eval (s3 v0) v2 v0).imp
      ((Core.eval (s3 v0) v1 v0).imp (Core.eq v2 v1)))))
  let ran : Form (Option (Option (Fin 3))) :=
    Core.bex (s2 2) (Core.univ ((Core.mem v0 v1).iff
      (Core.exist (Core.eval (s3 v0) v0 v1))))
  have t := h.2.2 (Core.ball (0 : Fin 3) (Core.univ
    ((Core.functionGraph v0 v1).imp (into.imp (inj.imp ran))))) ![κ,lam,P]
  unfold into inj ran at t
  simp only [Core.satisfies, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff,
    memReal, eqReal, realEval, realGraph, Option.elim, Function.comp_apply] at t
  exact t.mp law

section Absolute
variable (tr : Core.transitiveTarget E M)
include tr
omit [Nonempty V] in
private theorem twoAbs (a b c : M) :
    twoSet (fun a b : M => E a.val b.val) a b c ↔ twoSet E a.val b.val c.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,tr ht c.property⟩).mp ht).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h a).mpr (.inl rfl)
      · exact (h b).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

omit [Nonempty V] in
private theorem pairAbs (x y p : M) :
    kuratowski (fun a b : M => E a.val b.val) x y p ↔ kuratowski E x.val y.val p.val := by
  constructor
  · rintro ⟨s,hs,t,ht,hp⟩
    exact ⟨_,(twoAbs tr _ _ _).mp hs,_,(twoAbs tr _ _ _).mp ht,(twoAbs tr _ _ _).mp hp⟩
  · rintro ⟨s,hs,t,ht,hp⟩
    let S : M := ⟨s,tr ((hp s).mpr (.inl rfl)) p.property⟩
    let T : M := ⟨t,tr ((hp t).mpr (.inr rfl)) p.property⟩
    exact ⟨S,(twoAbs tr _ _ _).mpr hs,T,(twoAbs tr _ _ _).mpr ht,(twoAbs tr _ _ _).mpr hp⟩

omit [Nonempty V] in
private theorem evalAbs (f x y : M) :
    Core.graphValue (fun a b : M => E a.val b.val) f x y ↔ Core.graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨p,hp,q⟩
    exact ⟨_,hp,(pairAbs tr _ _ _).mp q⟩
  · rintro ⟨p,hp,q⟩
    exact ⟨⟨p,tr hp f.property⟩,hp,(pairAbs tr _ _ _).mpr q⟩

omit [Nonempty V] in
private theorem graphDown (f d : M) (g : Core.graphOn E f.val d.val)
    (ev : ∀ x, E x d.val → Core.graphValue E f.val x (j x).val) :
    Core.graphOn (fun a b : M => E a.val b.val) f d := by
  have val (x : M) (hx : E x.val d.val) :=
    (evalAbs tr f x (j x.val)).mpr (ev x.val hx)
  refine ⟨⟨fun x => ⟨fun hx => ⟨_,val x hx⟩,?_⟩,?_⟩,?_⟩
  · rintro ⟨y,hy⟩
    exact (g.1.1 _).mpr ⟨_,(evalAbs tr _ _ _).mp hy⟩
  · intro x hx
    refine ⟨_,val x hx,fun y hy => Subtype.ext ?_⟩
    exact (g.1.2 _ hx).unique ((evalAbs tr _ _ _).mp hy) (ev _ hx)
  · intro p hp
    obtain ⟨x,hx,y,q⟩ := g.2 p.val hp
    have e := (g.1.2 x hx).unique (show Core.graphValue E f.val x y from ⟨_,hp,q⟩) (ev _ hx)
    exact ⟨⟨x,tr hx d.property⟩,hx,j x,(pairAbs tr _ _ _).mpr (e ▸ q)⟩
end Absolute

theorem imageSeed (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (h : Core.classEmbedding E M j) (k : Core.criticalPoint E M j κ)
    (lt : E lam (j κ).val)
    (cl : ∀ f, Core.graphOn E f lam →
      (∀ x y, E x lam → Core.graphValue E f x y → y ∈ M) → f ∈ M)
    (sp : Core.smallSubsetSpace E κ lam P) :
    ∃ z, z ∈ M ∧ (∀ y, E y z ↔ ∃ x, E x lam ∧ (j x).val = y) ∧ E z (j P).val := by
  obtain ⟨f,hf,ev⟩ := h.2.1 lam
  simp only [Core.satisfies,realGraph,realEval] at hf ev
  have g : Core.graphOn E f lam := hf
  have e (x) (hx : E x lam) : Core.graphValue E f x (j x).val := ev x hx
  have fm := cl f g (fun x y hx hy => (g.1.2 x hx).unique (e x hx) hy ▸ (j x).property)
  let F : M := ⟨f,fm⟩
  let D : M := ⟨lam,h.1 lt (j κ).property⟩
  let R := fun a b : M => E a.val b.val
  have gd := graphDown h.1 F D (j := j) g e
  have value (x y : M) (v : Core.graphValue R F x y) :
      E x.val lam ∧ j x.val = y := by
    have a := (evalAbs h.1 _ _ _).mp v
    have hx := (g.1.1 x.val).mpr ⟨_,a⟩
    exact ⟨hx,Subtype.ext ((g.1.2 _ hx).unique (e _ hx) a)⟩
  have ko := (ordinalRealize E (fun _ => κ) ()).2.1.mp k.1
  have law := transfer h (ranges H ac ko sp)
  have into (x y : M) (v : Core.graphValue R F x y) : R y (j lam) := by
    obtain ⟨hx,rfl⟩ := value x y v
    exact (classMap_mem (h.2.2 _) _ _).mp hx
  have inj (x y t : M) (a : Core.graphValue R F x t) (b : Core.graphValue R F y t) : x = y :=
    Subtype.ext (classMap_injective (h.2.2 _) ((value _ _ a).2.trans (value _ _ b).2.symm))
  obtain ⟨z,hz,r⟩ := law D lt F gd into inj
  refine ⟨z.val,z.property,fun y => ⟨?_,?_⟩,hz⟩
  · intro hy
    obtain ⟨x,hx⟩ := (r ⟨y,h.1 hy z.property⟩).mp hy
    exact ⟨x.val,(value _ _ hx).1,congrArg Subtype.val (value _ _ hx).2⟩
  · rintro ⟨x,hx,rfl⟩
    exact (r (j x)).mpr ⟨⟨x,h.1 hx D.property⟩,(evalAbs h.1 _ _ _).mpr (e _ hx)⟩

theorem cone (H : modelsZF E) (h : Core.classEmbedding E M j)
    {z U : V} (hz : E z (j P).val)
    (u : ∀ A, E A U ↔ Core.boolSubset E A P ∧ E z (j A).val)
    (a : V) (ha : E (j a).val z) :
    ∃ B, E B U ∧ ∀ s, E s B ↔ E s P ∧ E a s := by
  obtain ⟨B,hB⟩ := cut H P (fun s => E a s) (k := 1)
    (Core.mem (s1 0) v0) (fun _ => a) (fun _ => Iff.rfl)
  let Z : M := ⟨z,h.1 hz (j P).property⟩
  have t := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 3))).iff
    (Core.mem v0 (s1 1) ⊓ Core.mem (s1 2) v0))) ![B,P,a]
  simp only [Core.satisfies, univClause, Formula.realize_inf, Formula.realize_iff,
    memReal, Option.elim, Function.comp_apply] at t
  exact ⟨B,(u B).mpr ⟨fun s hs => ((hB s).mp hs).1,(t.mp hB Z).mpr ⟨hz,ha⟩⟩,hB⟩

end Supercompact

theorem supercompactReverse : Specs.JointFoundations.FND02.supercompactReverse_type.{w} := by
  intro V _ E M j κ lam H ac h k lt cl
  obtain ⟨P,sp⟩ := Supercompact.space H κ lam
  obtain ⟨z,zm,im,hz⟩ := Supercompact.imageSeed H ac h k lt cl sp
  obtain ⟨U,u,ul,co⟩ := seedUltrafilter E M j κ H h k P z hz
  refine ⟨P,z,U,sp,zm,im,hz,u,⟨sp,ul,?_⟩,⟨sp,ul,Seed.normal H h hz ?_ u⟩,co⟩
  · intro a ha
    exact Supercompact.cone H h hz u a ((im _).mpr ⟨a,ha,rfl⟩)
  · intro y hy
    obtain ⟨a,_,e⟩ := (im y).mp hy
    exact ⟨a,e⟩

end JointFoundations.FND02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Seed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {V : Type w} [Nonempty V] {E : V → V → Prop} {M : Set V} {j : V → M}
  {κ I z U : V}

namespace Seed
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))

local macro "decodeSeed" : tactic => `(tactic|
  simp only [Core.satisfies, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    memReal, eqReal, realEval, realGraph, Option.elim, Function.comp_apply] at *)

private theorem make (H : modelsZF E) (h : Core.classEmbedding E M j) (I z : V) :
    ∃ U, ∀ A, E A U ↔ Core.boolSubset E A I ∧ E z (j A).val := by
  obtain ⟨P,hP⟩ := power H I
  obtain ⟨g,hg,ev⟩ := h.2.1 P
  have G : Core.graphOn E g P := by
    simp only [Core.satisfies,realGraph] at hg
    exact hg
  have spec (x : V) : Core.satisfies E
      (Core.exist (Core.eval (s2 (0 : Fin 2)) v1 v0 ⊓ Core.mem (s2 1) v0))
      (fun i => i.elim x ![g,z]) ↔ ∃ y, Core.graphValue E g x y ∧ E z y := by
    decodeSeed
    rfl
  obtain ⟨u,hu⟩ := cut H P _ _ _ spec
  refine ⟨u,fun a => (hu a).trans ?_⟩
  rw [← show E a P ↔ Core.boolSubset E a I from hP a]
  apply and_congr_right
  intro ha
  have e := ev a ha
  simp only [Core.satisfies,realEval] at e
  have e' : Core.graphValue E g a (j a).val := e
  exact ⟨fun ⟨_,hy,hz⟩ => (G.1.2 a ha).unique hy e' ▸ hz,fun hz => ⟨_,e',hz⟩⟩

private theorem subsetImage (h : Core.classEmbedding E M j) (a b : V)
    (ab : Core.boolSubset E a b) (x : M) (hx : E x.val (j a).val) : E x.val (j b).val := by
  have t := h.2.2 (Core.ball (0 : Fin 2) (Core.mem v0 (s1 1))) ![a,b]
  decodeSeed
  exact t.mp ab x hx

private theorem ultra (H : modelsZF E) (h : Core.classEmbedding E M j)
    (hz : E z (j I).val) (u : ∀ a, E a U ↔ Core.boolSubset E a I ∧ E z (j a).val) :
    Core.powerUltrafilter E I U := by
  let Z : M := ⟨z,h.1 hz (j I).property⟩
  refine ⟨⟨⟨fun a ha => ((u a).mp ha).1,(u I).mpr ⟨fun _ => id,hz⟩,
    fun a b ha hb ab => (u b).mpr ⟨hb,subsetImage h a b ab Z ((u a).mp ha).2⟩,?_⟩,?_⟩,?_⟩
  · intro a b ha hb
    obtain ⟨c,hc⟩ := cut H a (fun x => E x b) (k := 1)
      (Core.mem none (some 0)) (fun _ => b) (fun _ => Iff.rfl)
    have t := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 3))).iff
      (Core.mem v0 (s1 1) ⊓ Core.mem v0 (s1 2)))) ![c,a,b]
    decodeSeed
    refine ⟨c,(u c).mpr ⟨fun x hx => ((u a).mp ha).1 x ((hc x).mp hx).1,
      (t.mp hc Z).mpr ⟨((u a).mp ha).2,((u b).mp hb).2⟩⟩,hc⟩
  · intro a ha
    have t := h.2.2 (Core.exist (Core.mem v0 (s1 (0 : Fin 1)))) (fun _ => a)
    decodeSeed
    exact t.mpr ⟨Z,((u a).mp ha).2⟩
  · intro F hf sub
    apply extSet H
    intro a
    refine ⟨fun ha => (u a).mpr ⟨hf.1.1 a ha,?_⟩,sub a⟩
    by_contra hna
    obtain ⟨b,hb⟩ := cut H I (fun x => ¬ E x a) (k := 1)
      (Core.mem none (some 0)).not (fun _ => a) (by intro; decodeSeed)
    have t := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 3))).iff
      (Core.mem v0 (s1 1) ⊓ (Core.mem v0 (s1 2)).not))) ![b,I,a]
    decodeSeed
    have bu := (u b).mpr ⟨fun x hx => ((hb x).mp hx).1,(t.mp hb Z).mpr ⟨hz,hna⟩⟩
    obtain ⟨c,hc,eqc⟩ := hf.1.2.2.2 a b ha (sub b bu)
    obtain ⟨x,hx⟩ := hf.2 c hc
    exact ((hb x).mp ((eqc x).mp hx).2).2 ((eqc x).mp hx).1


theorem movedUp (H : modelsZF E) (h : Core.classEmbedding E M j)
    (k : Core.criticalPoint E M j κ) : E κ (j κ).val := by
  let : Nonempty M := Nonempty.map j inferInstance
  let R := fun a b : M => E a.val b.val
  have ko := (ordinalRealize E (fun _ => κ) ()).2.1.mp k.1
  have b := (ordinalBoundedTest E H (fun _ => κ) ()).mp k.1
  have bm := (h.2.2 (boundedOrdinal (0 : Fin 1)) (fun _ => κ)).mp
    ((ordinalRealize E (fun _ => κ) (0 : Fin 1)).2.2.mpr
      ((ordinalRealize E (fun _ => κ) ()).2.2.mp b))
  have t := (ordinalRealize R (fun _ => j κ) (0 : Fin 1)).2.2.mp bm
  have liftT (a : M) (ht : transSet R a) : transSet E a.val := by
    intro x hx y hy
    have xm := h.1 hx a.property
    exact ht ⟨x,xm⟩ hx ⟨y,h.1 hy xm⟩ hy
  have jo := ordOfTransitiveMembers H (liftT (j κ) t.1)
    (fun x hx => liftT ⟨x,h.1 hx (j κ).property⟩ (t.2 _ hx))
  apply (ordinalComparison E H _ _ ko jo).2.2.2.2.mpr
  refine ⟨?_,Ne.symm k.2.1⟩
  intro x hx
  simpa only [k.2.2 x hx] using (classMap_mem (h.2.2 _) x κ).mp hx

private theorem mapEval (h : Core.classEmbedding E M j) (f a i : V)
    (ha : Core.graphValue E f a i) :
    Core.graphValue (fun x y : M => E x.val y.val) (j f) (j a) (j i) := by
  let _ : Nonempty M := Nonempty.map j inferInstance
  have e := h.2.2 (Core.eval (0 : Fin 3) 1 2) ![f,a,i]
  decodeSeed
  exact e.mp ha

private theorem indexImage (h : Core.classEmbedding E M j) (A μ f : V)
    (d : ∀ a, E a A → ∃ i, E i μ ∧ ∀ b, Core.graphValue E f b i → b = a)
    (x : M) (hx : E x.val (j A).val) :
    ∃ i : M, E i.val (j μ).val ∧ ∀ b : M,
      Core.graphValue (fun x y : M => E x.val y.val) (j f) b i → b = x := by
  let _ : Nonempty M := Nonempty.map j inferInstance
  have t := h.2.2 (Core.ball (0 : Fin 3) (Core.bex (s1 1)
    (Core.univ ((Core.eval (s3 2) v0 v1).imp (Core.eq v0 v2))))) ![A,μ,f]
  decodeSeed
  exact t.mp d x hx


/-- A bijection to a fixed small ordinal leaves no extra members in the image. -/
theorem smallImage (h : Core.classEmbedding E M j) (k : Core.criticalPoint E M j κ)
    {A : V} (small : Core.sizeBelow E A κ) (x : M) (hx : E x.val (j A).val) :
    ∃ a, E a A ∧ j a = x := by
  obtain ⟨μ,hm,card⟩ := small
  have c : isCardOf E A μ :=
    (sizeRealize E (fun b : Bool => if b then μ else A) false true).2.1.mp card
  obtain ⟨f,g,r,inj⟩ := c.2.1
  have d : ∀ a, E a A → ∃ i, E i μ ∧ ∀ b, Core.graphValue E f b i → b = a := by
    intro a ha
    obtain ⟨i,hi⟩ := (g.1.1 a).mp ha
    exact ⟨i,(r i).mpr ⟨a,hi⟩,fun b hb => inj b a i hb hi⟩
  obtain ⟨i,hi,uniq⟩ := indexImage h A μ f d x hx
  rw [k.2.2 μ hm] at hi
  have ik := ((ordinalRealize E (fun _ => κ) ()).2.1.mp k.1).1 μ hm i.val hi
  have fix : j i.val = i := Subtype.ext (k.2.2 _ ik)
  obtain ⟨a,ha⟩ := (r i.val).mp hi
  refine ⟨a,(g.1.1 a).mpr ⟨_,ha⟩,uniq (j a) ?_⟩
  exact fix ▸ mapEval h f a i.val ha

private theorem complete (H : modelsZF E) (h : Core.classEmbedding E M j)
    (k : Core.criticalPoint E M j κ) (hz : E z (j I).val)
    (u : ∀ a, E a U ↔ Core.boolSubset E a I ∧ E z (j a).val) :
    Core.kappaComplete E κ I U := by
  intro A sub small
  let Z : M := ⟨z,h.1 hz (j I).property⟩
  obtain ⟨B,hB⟩ := cut H I (fun x => ∀ a, E a A → E x a) (k := 1)
    (Core.ball (s1 0) (Core.mem v1 v0)) (fun _ => A) (by intro; decodeSeed)
  have t := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 3))).iff
    (Core.mem v0 (s1 1) ⊓ Core.ball (s1 2) (Core.mem v1 v0)))) ![B,I,A]
  decodeSeed
  refine ⟨B,(u B).mpr ⟨fun x hx => ((hB x).mp hx).1,(t.mp hB Z).mpr ⟨hz,?_⟩⟩,hB⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := smallImage h k small x hx
  exact ((u a).mp (sub a ha)).2


/-- Regression already excludes the empty set from the domain. -/
theorem normal (H : modelsZF E) (h : Core.classEmbedding E M j)
    (hz : E z (j I).val) (covered : ∀ y, E y z → ∃ c, (j c).val = y)
    (u : ∀ a, E a U ↔ Core.boolSubset E a I ∧ E z (j a).val) :
    Core.normalOnPositiveSets E U := by
  intro S hs f g reg
  let _ : Nonempty M := Nonempty.map j inferInstance
  let Z : M := ⟨z,h.1 hz (j I).property⟩
  obtain ⟨sub,pos⟩ := (u S).mp hs
  have d : ∀ x, E x S → ∃ y, E y x ∧ Core.graphValue E f x y := by
    intro x hx
    obtain ⟨y,hy⟩ := (g.1.1 x).mp hx
    exact ⟨y,reg x y hx hy,hy⟩
  have t := h.2.2 (Core.ball (0 : Fin 2) (Core.bex v0
    (Core.eval (s2 1) v1 v0))) ![S,f]
  decodeSeed
  obtain ⟨y,hy,ev⟩ := t.mp d Z pos
  obtain ⟨c,hc⟩ := covered y.val hy
  have eqy : j c = y := Subtype.ext hc
  obtain ⟨B,hB⟩ := cut H S (fun x => Core.graphValue E f x c) (k := 2)
    (Core.eval (s1 0) v0 (s1 1)) ![f,c] (by intro; decodeSeed; rfl)
  have q := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 4))).iff
    (Core.mem v0 (s1 1) ⊓ Core.eval (s1 2) v0 (s1 3)))) ![B,S,f,c]
  decodeSeed
  refine ⟨c,B,(u B).mpr ⟨fun x hx => sub x ((hB x).mp hx).1,
    (q.mp hB Z).mpr ⟨pos,?_⟩⟩,hB⟩
  subst y
  exact ev

private theorem omitSingleton (h : Core.classEmbedding E M j) (k : Core.criticalPoint E M j κ)
    (hz : E κ (j κ).val) (u : ∀ a, E a U ↔ Core.boolSubset E a κ ∧ E κ (j a).val)
    (x : V) (hx : E x κ) (a : V) (ha : ∀ y, E y a ↔ y = x) : ¬ E a U := by
  intro au
  let K : M := ⟨κ,h.1 hz (j κ).property⟩
  have t := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 2))).iff
    (Core.eq v0 (s1 1)))) ![a,x]
  decodeSeed
  have e : K = j x := (t.mp ha K).mp ((u a).mp au).2
  have ex : κ = x := (congrArg Subtype.val e).trans (k.2.2 x hx)
  exact k.2.1 (ex.symm ▸ k.2.2 x hx)

end Seed

theorem seedUltrafilter : Specs.JointFoundations.FND02.seedUltrafilter_type.{w} := by
  intro V _ E M j κ H h k I z hz
  obtain ⟨U,u⟩ := Seed.make H h I z
  exact ⟨U,u,Seed.ultra H h hz u,Seed.complete H h k hz u⟩

theorem criticalSeed : Specs.JointFoundations.FND02.criticalSeed_type.{w} := by
  intro V _ E M j κ H h k
  have hz := Seed.movedUp H h k
  obtain ⟨U,u,ul,co⟩ := seedUltrafilter E M j κ H h k κ κ hz
  have m : Core.measureOn E κ U := ⟨⟨ul,Seed.omitSingleton h k hz u⟩,co⟩
  have n := Seed.normal H h hz (fun y hy => ⟨y,k.2.2 y hy⟩) u
  exact ⟨hz,U,u,m,n,fun hi => ⟨hi,m,n⟩⟩

end JointFoundations.FND02

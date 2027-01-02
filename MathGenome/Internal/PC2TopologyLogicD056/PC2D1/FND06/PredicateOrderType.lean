import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PredicateOrderType
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.CountableLevels
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible

open private LevelCount.upperBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LevelSizes
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem stageBounds : Expected.stageBounds.{u} := by
  intro M _ E o r D P C ac _
  have ho := (firstUncountables E C.H ac o C.ho).1
  have small : SmallStages E P o r := by
    intro i m hm hi
    exact LevelCount.upperBound C ac ho (fun _ => id)
      (((hierarchyLaws C false true r).2.1 i m hm).1) hi hm
  refine ⟨small, ?_⟩
  intro co i m hm hi
  obtain ⟨f,hf,into,inj⟩ := small i m hm hi
  have tot (x : {x // E x m}) := (hf.1.2 x.val x.property).exists
  let g : {x // E x m} → {x // E x o} := fun x =>
    ⟨(tot x).choose, into _ _ (tot x).choose_spec⟩
  apply Function.Injective.countable (f := g)
  intro x y e
  have h : (tot x).choose = (tot y).choose := congrArg Subtype.val e
  exact Subtype.ext (inj _ _ _ (tot x).choose_spec (h.symm ▸ (tot y).choose_spec))

variable {M : Type u} [Nonempty M] {E : M → M → Prop}

/-- Restrict the inverse of the coded isomorphism to an ordinal segment. -/
private theorem inverseSegment {a t f k m : M} {R : M → M → Prop}
    (H : modelsZF E)
    (I : Collapse.iso E (fun x => E x a) R (fun z => E z t) (graphValue E f))
    (sub : setIncl E k t)
    (bound : ∀ z x, E z k → graphValue E f x z → E x m) :
    injectsInto E k m := by
  obtain ⟨_,dom,fn,ran,inj,_⟩ := I
  let p : Form (Option (Option (Fin 1))) :=
    Core.eval (some (some 0)) none (some none)
  let v : Fin 1 → M := fun _ => f
  have spec (z x) : instanceRel E p v z x ↔ graphValue E f x z :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) =>
      i.elim x (fun j => j.elim z v)) (some (some 0)) none (some none)).2.1
  refine (buildInjection H k m (fun z x => graphValue E f x z) p v spec ?_ bound ?_).1
  · intro z hz
    obtain ⟨x,hx⟩ := (ran z).mp (sub z hz)
    exact ⟨x,hx,fun y hy => inj y x z hy hx⟩
  · intro z w x _ _ hz hw
    exact (fn x (dom x z hz)).unique hz hw

theorem realOrder : Expected.realOrder.{u} := by
  intro M _ E o r D P C ac _ q c W B S
  have H := C.H
  have L := hierarchyLaws C false true r
  obtain ⟨_,k,_,hk,_⟩ := firstUncountables E H ac o C.ho
  have K := successorBounds E H o k hk
  obtain ⟨a,ha⟩ := power H o
  -- A single graph compares all reals at level k.
  have ok := hk.2.1.1
  obtain ⟨m,hm,_⟩ := L.1 k ok
  obtain ⟨w,hw,_⟩ := W.1 k ok
  have inc : setIncl E a m := by
    intro x hx
    obtain ⟨i,n,oi,_,ii,hn,xn⟩ := S x ((ha x).mp hx)
    have ik := (K.2.2 i).mpr ⟨oi,ii⟩
    exact ((L.2.1 k m hm).2.2.2.1 i n ik hn).1 x xn
  have well := ((W.2.1 k w hw).2 m hm).2.1
  obtain ⟨t,f,ot,⟨gf,I⟩,_⟩ := ordinalOrderType E H a w
    (fun b hb => well.1 b (fun x hx => inc x (hb x hx)))
    (fun x hx => well.2.1 x (inc x hx))
    (fun x hx y hy => well.2.2.1 x (inc x hx) y (inc y hy))
    (fun x hx y hy z hz => well.2.2.2 x (inc x hx) y (inc y hy) z (inc z hz))
  have cmp := W.2.2.2.1 k m w hm hw
  obtain ⟨tr,dom,fn,ran,inj,ord⟩ := I
  have J : Collapse.iso E (fun x => E x a) (At E true r c)
      (fun z => E z t) (graphValue E f) :=
    ⟨tr,dom,fn,ran,inj,fun x y u v xu yv =>
      (cmp y (inc y (dom y v yv)) x).trans (ord x y u v xu yv)⟩
  have large : ¬ injectsInto E t o := by
    intro small
    have at' : injectsInto E a t :=
      ⟨f,gf,fun x z h => (ran z).mpr ⟨x,h⟩,inj⟩
    exact (cantorPower E H o a ha).2.1 (injectionTrans H at' small)
  rcases K.2.1 t ot large with kt | eq
  · -- Every predecessor of the real indexed by k lies in its countable level.
    obtain ⟨y,fy⟩ := (ran k).mp kt
    obtain ⟨i,n,oi,_,ii,hn,yn⟩ := S y ((ha y).mp (dom y k fy))
    obtain ⟨s,hs,_⟩ := W.1 i oi
    have kn : injectsInto E k n := by
      apply inverseSegment H J (tr k kt)
      intro z x zk fx
      have xy := (J.2.2.2.2.2 x y z k fx fy).mpr zk
      have edge := (W.2.2.2.1 i n s hn hs y yn x).mp xy
      exact (On.ends H ((W.2.1 i s hs).2 n hn).1 edge).1
    exact False.elim (K.1 (injectionTrans H kn (B.1 i n hn ii)))
  · exact ⟨a,t,f,ha,eq ▸ hk,gf,J⟩

end PC2D1.FND06.CountableLevels

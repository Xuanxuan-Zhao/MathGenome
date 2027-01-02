import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundSandwich
import Batteries.Tactic.OpenPrivate

/-!
# Borel codes in transitive ZFC grounds

This implements the Borel conventions of FND06-D01-06 using the common-tree
argument of FND06-D01-13. All witnesses, finite levels and recursions live
in the model under consideration. The ambient model can have new points.

* `Checks` eliminates histories from the recursive evaluation. `RealCode`
  records the relevant entries in a subset of the model's omega.
* `binaryTrace` and `fullRectangle` recover finite matching witnesses in the
  ground. `CoverBits` gives the tests on tables of bits and finite matrices.
* `Category` evaluates each node modulo a coded meager exception.
* `Search` reflects simultaneous evaluations and open tests on new points.
* `Coin` proves the positive compact obstruction and applies the open and
  closed approximation argument of FND06-C03-04 to the internal truth sets.
-/

universe u
namespace PC2D1.FND06.GroundCodes
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion FirstOrder.Language
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type u} {E : M → M → Prop} {S : Set M}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
private def param (i : Fin 6) : Option (Option (Option (Fin 6))) :=
  some (some (some i))

private def stepFormula : Rule 6 :=
  let p := param
  let q := fun i => some (p i)
  let r := fun i => some (q i)
  let hit := Core.exist (Core.eval v2 v0 (q 0)) ⊔
    Core.exist (Core.mem v0 (q 0) ⊓ Core.eval (q 1) v3 v0 ⊓
      Core.exist (Core.mem v0 (r 0) ⊓ Core.eval (r 2) v4 v0 ⊓ Core.eval (r 3) v1 v0))
  let yes := hit.iff (Core.mem v2 (p 4)).not
  (yes ⊓ Core.eq v0 (p 0)) ⊔ (yes.not ⊓ Core.eq v0 (p 5))

private def env (o : M) (c : Code M) (x : M) : Fin 6 → M :=
  ![o,c.indices,c.digits,x,c.neg,c.root]

section
variable [Nonempty M]
private theorem stepReal (o : M) (c : Code M) (x i g y : M) :
    ruleValue E stepFormula (env o c x) i g y ↔ Step E o c x i g y := by
  let _ := Core.interpret E
  simp only [ruleValue, Core.satisfies, stepFormula, param, existClause,
    Formula.realize_iff, Formula.realize_not, Formula.realize_inf, Formula.realize_sup,
    realEval, memReal, eqReal, Option.elim, Step, Hit, and_assoc]
  rfl

theorem recursion : Expected.recursion.{u} := by
  intro N _ F H o _ c hc x
  have Z : modelsZF F := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have total : totalRule F stepFormula (env o c x) c.nodes c.edges := by
    intro i _ b _ g _
    simp only [stepReal, Step]
    by_cases t : Hit F o c x i g ↔ ¬ F i c.neg
    · simp [t]
    · simp [t]
  have eq (f : N) : Assignment F o c x f ↔
      solution F stepFormula (env o c x) c.nodes c.edges c.nodes f := by
    simp only [Assignment, solution, stepReal]
    exact ⟨fun h => ⟨⟨fun _ e => e,fun _ _ _ e _ => e⟩,h⟩,And.right⟩
  simp only [eq]
  exact (closureAndSetRecursion F Z).2 stepFormula (env o c x) _ _ hc.2.2 total
end

private theorem hitIff (d : Down E S) (o : S) (c : Code S) (x i g : S) :
    Hit (sub E S) o c x i g ↔ Hit E o.val (liftCode c) x.val i.val g.val := by
  apply or_congr
  · constructor
    · rintro ⟨j,h⟩
      exact ⟨_,(valueIff d g j o).mp h⟩
    · rintro ⟨j,h⟩
      exact ⟨⟨j,(valueMem d (f := g) h).1⟩,(valueIff d g _ o).mpr h⟩
  · constructor
    · rintro ⟨j,hj,r,k,hk,s,t⟩
      exact ⟨j.val,hj,(valueIff d _ _ _).mp r,k.val,hk,
        (valueIff d _ _ _).mp s,(valueIff d _ _ _).mp t⟩
    · rintro ⟨j,hj,r,k,hk,s,t⟩
      let a : S := ⟨j,d _ _ hj o.property⟩
      let b : S := ⟨k,d _ _ hk o.property⟩
      exact ⟨a,hj,(valueIff d c.indices i a).mpr r,b,hk,
        (valueIff d c.digits i b).mpr s,(valueIff d x a b).mpr t⟩

private theorem restrictionUp (d : Down E S) {f b g : S}
    (h : isRestriction (sub E S) f b g) : isRestriction E f.val b.val g.val := by
  intro z
  constructor
  · intro hz
    obtain ⟨hf,i,hi,y,k⟩ := (h ⟨z,d _ _ hz g.property⟩).mp hz
    exact ⟨hf,i.val,hi,y.val,pairUp d k⟩
  · rintro ⟨hf,i,hi,y,k⟩
    have hz := d _ _ hf f.property
    exact (h ⟨z,hz⟩).mpr ⟨hf,⟨i,d _ _ hi b.property⟩,hi,
      ⟨y,(components d hz k).2⟩,pairDown d k⟩

theorem assignmentUp (d : Down E S) {o x f : S} {c : Code S}
    (h : Assignment (sub E S) o c x f) :
    Assignment E o.val (liftCode c) x.val f.val := by
  refine ⟨(graphIff d f c.nodes).mp h.1,?_⟩
  intro i hi
  let a : S := ⟨i,d _ _ hi c.nodes.property⟩
  obtain ⟨b,hb,g,hg,y,v,t⟩ := h.2 a hi
  refine ⟨b.val,?_,g.val,restrictionUp d hg,y.val,(valueIff d f a y).mp v,?_⟩
  · intro j
    constructor
    · intro hj
      let z : S := ⟨j,d _ _ hj b.property⟩
      have w := (hb z).mp hj
      exact ⟨w.1,(valueIff d c.edges z a).mp w.2⟩
    · rintro ⟨hj,r⟩
      let z : S := ⟨j,d _ _ hj c.nodes.property⟩
      exact (hb z).mpr ⟨hj,(valueIff d c.edges z a).mpr r⟩
  · unfold Step at t ⊢
    rw [hitIff d o c x a g] at t
    rcases t with ⟨w,e⟩ | ⟨w,e⟩
    · exact .inl ⟨w,congrArg Subtype.val e⟩
    · exact .inr ⟨w,congrArg Subtype.val e⟩

theorem interpretation : Expected.interpretation.{u} := by
  intro N _ F H S hS o ho c
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have d : Down F S := hS.2.1
  have Z : modelsZF F := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have W : modelsZF (sub F S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  have common := omegaUp Z d ho (fun n hn => ((omegaOrder _ W o ho).2 n hn).2.2.1)
  have valid : Valid (sub F S) o c ↔ Valid F o.val (liftCode c) :=
    and_congr Iff.rfl (and_congr (inclIff d c.nodes o)
      (AbsoluteTree.absolute F H S hS c.nodes c.edges).1)
  refine ⟨valid,?_⟩
  intro hc x
  constructor
  · rintro ⟨f,hf,r⟩
    exact ⟨f.val,assignmentUp d hf,(valueIff d f c.root o).mp r⟩
  · rintro ⟨f,hf,r⟩
    obtain ⟨g,hg,_⟩ := recursion _ I o ho c hc x
    have e : g.val = f :=
      (recursion F H _ common _ (valid.mp hc) x.val).unique (assignmentUp d hg) hf
    exact ⟨g,hg,(valueIff d g c.root o).mpr (e.symm ▸ r)⟩

theorem includedDown [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a : S}
    (ho : leastInductive (sub E S) o) {c b : Code S}
    (hc : Valid (sub E S) o c) (hb : Valid (sub E S) o b)
    (h : Included E o.val a.val (liftCode c) (liftCode b)) :
    Included (sub E S) o a c b := by
  intro x hx hcx
  apply ((interpretation E H S hS o ho b).2 hb x).mpr
  exact h x.val ((finiteIff hS.2.1 a o x).mp hx)
    (((interpretation E H S hS o ho c).2 hc x).mp hcx)

theorem wordIff (d : Down E S) (o a s : S) :
    Word (sub E S) o a s ↔ Word E o.val a.val s.val := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k.val,hk,(finiteIff d a k s).mp h⟩
  · rintro ⟨k,hk,h⟩
    let j : S := ⟨k,d _ _ hk o.property⟩
    exact ⟨j,hk,(finiteIff d a j s).mpr h⟩

theorem tableIff (d : Down E S) (o a U : S) :
    OpenTable (sub E S) o a U ↔ OpenTable E o.val a.val U.val := by
  constructor
  · intro h s hs
    let t : S := ⟨s,d _ _ hs U.property⟩
    exact (wordIff d o a t).mp (h t hs)
  · intro h s hs
    exact (wordIff d o a s).mpr (h s.val hs)

theorem insideIff (d : Down E S) (U x : S) :
    Inside (sub E S) U x ↔ Inside E U.val x.val := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s.val,hs,(inclIff d s x).mp h⟩
  · rintro ⟨s,hs,h⟩
    let t : S := ⟨s,d _ _ hs U.property⟩
    exact ⟨t,hs,(inclIff d t x).mpr h⟩

theorem coveredIff (d : Down E S) (o : S) (I : Ideal) (f x : S) :
    Covered (sub E S) o I f x ↔ Covered E o.val I f.val x.val := by
  cases I
  · constructor
    · intro h n hn U v
      let i : S := ⟨n,d _ _ hn o.property⟩
      let V : S := ⟨U,(valueMem d (f := f) v).2⟩
      exact (insideIff d V x).mp (h i hn V ((valueIff d f i V).mpr v))
    · intro h n hn U v
      exact (insideIff d U x).mpr (h n.val hn U.val ((valueIff d f n U).mp v))
  · constructor
    · rintro ⟨n,hn,U,v,h⟩
      exact ⟨n.val,hn,U.val,(valueIff d f n U).mp v,mt (insideIff d U x).mpr h⟩
    · rintro ⟨n,hn,U,v,h⟩
      let i : S := ⟨n,d _ _ hn o.property⟩
      let V : S := ⟨U,(valueMem d (f := f) v).2⟩
      exact ⟨i,hn,V,(valueIff d f i V).mpr v,mt (insideIff d V x).mp h⟩

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem wordMem [Nonempty M] (H : modelsZF E) (d : Down E S)
    [Nonempty S] (W : modelsZF (sub E S)) {o a : S} (ho : leastInductive (sub E S) o)
    {s : M} (h : Word E o.val a.val s) : s ∈ S := by
  obtain ⟨k,hk,t⟩ := h
  obtain ⟨u,⟨hu,p⟩,stock⟩ := basicsSpec.mp (basicsZF W)
  have eq : u = o := extSet W fun i => ⟨hu.2 o ho.1 i,ho.2 u hu.1 i⟩
  subst u
  exact allTuples H d (W _ (by simp [Core.ZF])) (omegaUp H d ho p) (stock a) k hk s t

theorem denseIff [Nonempty M] (H : modelsZF E) (d : Down E S)
    [Nonempty S] (W : modelsZF (sub E S)) {o : S} (ho : leastInductive (sub E S) o)
    (a U : S) : DenseTable (sub E S) o a U ↔ DenseTable E o.val a.val U.val := by
  constructor
  · intro h s hs
    let z : S := ⟨s,wordMem H d W ho (a := a) hs⟩
    obtain ⟨t,ht,r,i⟩ := h z ((wordIff d o a z).mpr hs)
    exact ⟨t.val,(wordIff d o a t).mp ht,(inclIff d z t).mp r,(insideIff d U t).mp i⟩
  · intro h s hs
    obtain ⟨t,ht,r,i⟩ := h s.val ((wordIff d o a s).mp hs)
    let z : S := ⟨t,wordMem H d W ho (a := a) ht⟩
    exact ⟨z,(wordIff d o a z).mpr ht,(inclIff d s z).mpr r,(insideIff d U z).mpr i⟩

/-- A predicate describes precisely the image of the inner collection. -/
def Transfers (P : S → Prop) (Q : M → Prop) : Prop :=
  (∀ x, P x → Q x.val) ∧ ∀ y, Q y → ∃ x : S, P x ∧ x.val = y

theorem fitsUp (d : Down E S) {P Q : S → Prop} {P' Q' : M → Prop}
    (p : Transfers P P') (q : Transfers Q Q') (h : Fits (sub E S) P Q) :
    Fits E P' Q' := by
  obtain ⟨f,t,r⟩ := h
  refine ⟨f.val,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := p.2 x hx
    obtain ⟨b,hb,v⟩ := t a ha
    exact ⟨b.val,q.1 b hb,(valueIff d f a b).mp v⟩
  · intro x z y hx hz v w
    obtain ⟨a,ha,rfl⟩ := p.2 x hx
    obtain ⟨b,hb,rfl⟩ := p.2 z hz
    let k : S := ⟨y,(valueMem d (f := f) v).2⟩
    exact congrArg Subtype.val (r a b k ha hb ((valueIff d f a k).mpr v)
      ((valueIff d f b k).mpr w))

section
variable [Nonempty M] [Nonempty S] (H : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {o : S} (ho : leastInductive (sub E S) o)
include H d W ho

theorem levelTransfer (a k : S) (hk : sub E S k o) :
    Transfers (finiteSeq (sub E S) a k) (finiteSeq E a.val k.val) := by
  refine ⟨fun x => (finiteIff d a k x).mp,?_⟩
  intro y hy
  let z : S := ⟨y,wordMem H d W ho (a := a) ⟨k.val,hk,hy⟩⟩
  exact ⟨z,(finiteIff d a k z).mpr hy,rfl⟩

theorem copiesTransfer (a n : S) (hn : sub E S n o)
    {P : S → Prop} {Q : M → Prop} (h : Transfers P Q) :
    Transfers (Copies (sub E S) a n P) (Copies E a.val n.val Q) := by
  constructor
  · rintro p ⟨s,hs,t,ht,b⟩
    exact ⟨s.val,(finiteIff d a n s).mp hs,t.val,h.1 t ht,pairUp d b⟩
  · rintro y ⟨s,hs,t,ht,b⟩
    obtain ⟨i,hi,rfl⟩ := (levelTransfer H d W ho a n hn).2 s hs
    obtain ⟨j,hj,rfl⟩ := h.2 t ht
    obtain ⟨p,hp,_⟩ := pairExists _ W i j
    exact ⟨p,⟨i,hi,j,hj,hp⟩,(pairEquality E H _ _ _ _ _ _ (pairUp d hp) b).mpr ⟨rfl,rfl⟩⟩

theorem massUp (a U n : S) (hn : sub E S n o)
    (h : MassBound (sub E S) o a U n) : MassBound E o.val a.val U.val n.val := by
  intro k hk
  let i : S := ⟨k,d _ _ hk o.property⟩
  have l := levelTransfer H d W ho a i hk
  apply fitsUp d _ l (h i hk)
  apply copiesTransfer H d W ho a n hn
  refine ⟨fun x hx => ⟨l.1 x hx.1,(insideIff d U x).mp hx.2⟩,?_⟩
  rintro y ⟨hy,t⟩
  obtain ⟨x,hx,rfl⟩ := l.2 y hy
  exact ⟨x,⟨hx,(insideIff d U x).mpr t⟩,rfl⟩

theorem thickUp (a U : S) (h : Thick (sub E S) o a U) :
    Thick E o.val a.val U.val := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n.val,hn,?_⟩
  intro k hk
  let i : S := ⟨k,d _ _ hk o.property⟩
  have l := levelTransfer H d W ho a i hk
  apply fitsUp d l _ (h i hk)
  apply copiesTransfer H d W ho a n hn
  refine ⟨fun x hx => ⟨l.1 x hx.1,mt (insideIff d U x).mpr hx.2⟩,?_⟩
  rintro y ⟨hy,t⟩
  obtain ⟨x,hx,rfl⟩ := l.2 y hy
  exact ⟨x,⟨hx,mt (insideIff d U x).mp t⟩,rfl⟩

theorem coverUp (a : S) (I : Ideal) (f : S) (h : Cover (sub E S) o a I f) :
    Cover E o.val a.val I f.val := by
  refine ⟨(graphIff d f o).mp h.1,?_⟩
  intro n hn U v
  let i : S := ⟨n,d _ _ hn o.property⟩
  let V : S := ⟨U,(valueMem d (f := f) v).2⟩
  obtain ⟨t,b⟩ := h.2 i hn V ((valueIff d f i V).mpr v)
  refine ⟨(tableIff d o a V).mp t,?_⟩
  cases I
  · exact massUp H d W ho a V i hn b
  · exact (denseIff H d W ho a V).mp b

theorem categoryCoverIff (a f : S) :
    Cover (sub E S) o a .meager f ↔ Cover E o.val a.val .meager f.val := by
  refine ⟨coverUp H d W ho a _ f,fun h => ⟨(graphIff d f o).mpr h.1,?_⟩⟩
  intro n hn U v
  obtain ⟨t,b⟩ := h.2 n.val hn U.val ((valueIff d f n U).mp v)
  exact ⟨(tableIff d o a U).mpr t,(denseIff H d W ho a U).mpr b⟩
end

open private cut restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- No history sets are needed for the local checks. -/
def Trigger (F : M → M → Prop) (o : M) (c : Code M) (x f i : M) : Prop :=
  (∃ j, F j c.nodes ∧ graphValue F c.edges j i ∧ graphValue F f j o) ∨
  ∃ j, F j o ∧ graphValue F c.indices i j ∧
    ∃ k, F k o ∧ graphValue F c.digits i k ∧ graphValue F x j k

def Checks (F : M → M → Prop) (o : M) (c : Code M) (x f : M) : Prop :=
  graphOn F f c.nodes ∧ ∀ i, F i c.nodes →
    let yes := Trigger F o c x f i ↔ ¬ F i c.neg
    (yes ∧ graphValue F f i o) ∨ (¬ yes ∧ graphValue F f i c.root)

section
variable [Nonempty M] (H : modelsZF E)
include H

private theorem hitLocal {o x i f b g : M} {c : Code M} (hf : graphOn E f c.nodes)
    (hb : predecessors E c.nodes c.edges i b) (hg : isRestriction E f b g) :
    Hit E o c x i g ↔ Trigger E o c x f i := by
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨j,v⟩
    have rg := restrOn H hf (fun j hj => ((hb j).mp hj).1) hg
    have t := (hb j).mp ((rg.1.1 j).mpr ⟨o,v⟩)
    exact ⟨j,t.1,t.2,valSub (fun z hz => ((hg z).mp hz).1) v⟩
  · rintro ⟨j,hj,r,z,hz,p⟩
    exact ⟨j,z,(hg z).mpr ⟨hz,j,(hb j).mpr ⟨hj,r⟩,o,p⟩,p⟩

theorem checksIff (o : M) (c : Code M) (x f : M) :
    Assignment E o c x f ↔ Checks E o c x f := by
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨hf,?_⟩
    intro i hi
    obtain ⟨b,hb,g,hg,y,v,t⟩ := h i hi
    unfold Step at t
    rw [hitLocal H hf hb hg] at t
    rcases t with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · exact .inl ⟨w,v⟩
    · exact .inr ⟨w,v⟩
  · rintro ⟨hf,h⟩
    refine ⟨hf,?_⟩
    intro i hi
    obtain ⟨b,hb⟩ := cut H c.nodes (fun j => graphValue E c.edges j i) (k := 2)
      (Core.eval (some 0) none (some 1)) ![c.edges,i] (by
        intro j
        let _ := Core.interpret E
        simp only [Core.satisfies, realEval]
        exact Iff.rfl)
    obtain ⟨g,hg,_⟩ := existsRestriction E H f b
    refine ⟨b,hb,g,hg,?_⟩
    simp only [Step, hitLocal H hf (c := c) (i := i) hb hg]
    rcases h i hi with ⟨w,v⟩ | ⟨w,v⟩
    · exact ⟨o,v,.inl ⟨w,rfl⟩⟩
    · exact ⟨c.root,v,.inr ⟨w,rfl⟩⟩
end

theorem failureIff [Nonempty M] (H : SetTheory.models E Core.ZFC)
    {o : M} (ho : leastInductive E o) (a : M) (c b : Code M) (hb : Valid E o b) :
    ¬ Included E o a c b ↔
      ∃ x f g, finiteSeq E a o x ∧ Checks E o c x f ∧ graphValue E f c.root o ∧
        Checks E o b x g ∧ graphValue E g b.root b.root := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have ne : b.root ≠ o := by
    have m := hb.2.1 b.root hb.1
    intro e
    exact ((omegaOrder E Z o ho).2 b.root m).2.1 (e.symm ▸ m)
  constructor
  · intro h
    unfold Included at h
    push Not at h
    obtain ⟨x,hx,⟨f,hf,r⟩,bad⟩ := h
    obtain ⟨g,hg,_⟩ := recursion _ H o ho b hb x
    have t := (checksIff Z o b x g).mp hg
    refine ⟨x,f,g,hx,(checksIff Z o c x f).mp hf,r,t,?_⟩
    rcases t.2 b.root hb.1 with ⟨_,v⟩ | ⟨_,v⟩
    · exact (bad ⟨g,hg,v⟩).elim
    · exact v
  · rintro ⟨x,f,g,hx,hf,r,hg,s⟩ inc
    obtain ⟨k,hk,v⟩ := inc x hx ⟨f,(checksIff Z o c x f).mpr hf,r⟩
    have e := (recursion _ H o ho b hb x).unique hk ((checksIff Z o b x g).mpr hg)
    subst k
    exact ne ((hg.1.1.2 b.root hb.1).unique s v)

open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private appendReal subReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
open private pullAppend flipRelation from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
open GroundOpenLimit (commonBound levelPigeon)
open GroundDyadic (insideF massForm massReal)

/-- All ambient subsets of the given ground set have ground traces. -/
def FullTrace (F : M → M → Prop) (B : S) : Prop :=
  ∀ R : M, ∃ r : S, ∀ y : S, sub F S y B → (sub F S y r ↔ F y.val R)

private def TraceAt (F : M → M → Prop) (a B T n : M) : Prop :=
  ∀ R, ∃ r, F r T ∧ ∀ x, finiteSeq F a n x → ∀ y, F y B →
    (graphValue F r x y ↔ graphValue F R x y)

local notation "s2" x:max => some (some (x))
local notation "s3" x:max => some (some (some (x)))
local notation "s4" x:max => some (some (some (some (x))))
local notation "s5" x:max => some (some (some (some (some (x)))))
local notation "v5" => some (some (some (some (some none))))

private def traceFormula : Form (Option (Fin 3)) :=
  Core.univ (Core.exist (Core.mem v0 (s3 2) ⊓
    Core.univ ((seqForm (s4 0) v3 v0).imp
      (Core.univ ((Core.mem v0 (s5 1)).imp
        ((Core.eval v2 v1 v0).iff (Core.eval v3 v1 v0)))))))

section
variable [Nonempty M]

private theorem traceReal (a B T n : M) :
    Core.satisfies E traceFormula (fun i => i.elim n ![a,B,T]) ↔ TraceAt E a B T n := by
  simp only [traceFormula,sat_all,sat_ex,sat_inf,memClause,sat_imp,seqSpec,
    sat_iff,sat_eval,Option.elim,TraceAt]
  rfl

private def Combine (F : M → M → Prop) (a i b c r t x y : M) : Prop :=
  ∃ w, finiteSeq F a i w ∧
    ((appended F w i b x ∧ graphValue F r w y) ∨ (appended F w i c x ∧ graphValue F t w y))

private theorem combineRelation (H : modelsZF E) (A B a i b c r t : M) :
    ∃ f, (∀ z, E z f → ∃ x, E x A ∧ ∃ y, E y B ∧ kuratowski E x y z) ∧
      ∀ x y, graphValue E f x y ↔ E x A ∧ E y B ∧ Combine E a i b c r t x y := by
  let p : BinaryForm (Fin 6) :=
    Core.exist (seqForm (s3 0) (s3 1) v0 ⊓
      ((appendForm v0 (s3 1) (s3 2) v2 ⊓ Core.eval (s3 4) v0 v1) ⊔
       (appendForm v0 (s3 1) (s3 3) v2 ⊓ Core.eval (s3 5) v0 v1)))
  apply relationOf H A B _ p ![a,i,b,c,r,t]
  intro x y
  simp only [instanceRel,p,sat_ex,sat_inf,seqSpec,sat_or,appendReal,sat_eval,Option.elim,Combine]
  rfl
end

section
variable [Nonempty M] [Nonempty S] (H : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {o : S} (ho : leastInductive (sub E S) o)

private def Reservoir (F : M → M → Prop) (o a B T : M) : Prop :=
  ∀ f, (∀ z, F z f → ∃ x, Word F o a x ∧ ∃ y, F y B ∧ kuratowski F x y z) → F f T

omit [Nonempty M] in
include W ho in
private theorem reservoirExists (a B : S) : ∃ T, Reservoir (sub E S) o a B T := by
  obtain ⟨A,hA,_⟩ := (finiteSequences _ W o ho a).1
  obtain ⟨P,hP,_⟩ := existsProduct _ W A B
  obtain ⟨T,hT⟩ := power W P
  refine ⟨T,fun f hf => (hT f).mpr ?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,h⟩ := hf z hz
  exact (hP z).mpr ⟨x,(hA x).mpr hx,y,hy,h⟩

include H d W ho

private theorem traceIntro {a B T n : S} (ht : Reservoir (sub E S) o a B T)
    (hn : sub E S n o) (R : M) (r : S)
    (hr : ∀ z, sub E S z r → ∃ x, finiteSeq (sub E S) a n x ∧
      ∃ y, sub E S y B ∧ kuratowski (sub E S) x y z)
    (e : ∀ x, finiteSeq (sub E S) a n x → ∀ y, sub E S y B →
      (graphValue (sub E S) r x y ↔ graphValue E R x.val y.val)) :
    ∃ t, E t T.val ∧ ∀ x, finiteSeq E a.val n.val x → ∀ y, E y B.val →
      (graphValue E t x y ↔ graphValue E R x y) := by
  refine ⟨r.val,ht r ?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,v⟩ := hr z hz
    exact ⟨x,⟨n,hn,hx⟩,v⟩
  · intro x hx y hy
    obtain ⟨w,hw,rfl⟩ := (levelTransfer H d W ho a n hn).2 x hx
    let b : S := ⟨y,d _ _ hy B.property⟩
    exact (valueIff d r w b).symm.trans (e w hw b hy)

private theorem outerOmega : leastInductive E o.val :=
  omegaUp H d ho (fun n hn => ((omegaOrder _ W o ho).2 n hn).2.2.1)

private theorem traceZero {a B T : S} (ht : Reservoir (sub E S) o a B T)
    (full : FullTrace E B) (z : M) (hz : voidSet E z) :
    TraceAt E a.val B.val T.val z := by
  intro R
  have hz' := closeZero H (outerOmega H d W ho).1 hz
  let n : S := ⟨z,d _ _ hz' o.property⟩
  obtain ⟨D,hD⟩ := cut H B.val (fun y => graphValue E R z y)
    (k := 2) (Core.eval (some 0) (some 1) none) ![R,z] (by
      intro y
      exact (graphFormulas E (fun i : Option (Fin 2) => i.elim y ![R,z])
        (some 0) (some 1) none).2.1)
  obtain ⟨b,hb⟩ := full D
  obtain ⟨A,hA,_⟩ := ((finiteSequences _ W o ho a).2 n hz').1
  obtain ⟨f,hf,v⟩ := relationOf W A B (fun _ y => sub E S y b) (k := 1)
    (Core.mem v0 (s2 0)) ![b] (by
      intro x y
      simp only [instanceRel,memClause,Option.elim]
      rfl)
  apply traceIntro H d W ho ht (n := n) hz' R f
  · simp only [← hA]
    exact hf
  · intro x hx y hy
    have t := (finiteIff d a n x).mp hx
    have eq : x.val = z := extSet H fun w => iff_of_false (fun hw => by
      obtain ⟨i,hi,_⟩ := t.1.2 w hw
      exact hz i hi) (hz w)
    rw [v, and_iff_right ((hA x).mpr hx), and_iff_right hy, hb y hy, hD, eq]
    exact and_iff_right hy

private theorem traceSlice {a B T i : S} (hi : sub E S i o)
    (ih : TraceAt E a.val B.val T.val i.val) (R : M) (b : S) :
    ∃ r : S, ∀ x, finiteSeq (sub E S) a i x → ∀ y, sub E S y B →
      ∀ z, appended (sub E S) x i b z →
      (graphValue (sub E S) r x y ↔ graphValue E R z.val y.val) := by
  obtain ⟨P,hP⟩ := pullAppend H (a := a.val) (i := i.val) (outerOmega H d W ho) hi B.val R b.val
  obtain ⟨t,ht,h⟩ := ih P
  let r : S := ⟨t,d _ _ ht T.property⟩
  refine ⟨r,?_⟩
  intro x hx y hy z hz
  have hx' := (finiteIff d a i x).mp hx
  have v := appendUp H d (W _ (by simp [Core.ZF])) hz
  refine (valueIff d r x y).trans ((h _ hx' _ hy).trans ((hP _ hx' _ hy).trans ?_))
  constructor
  · rintro ⟨w,hw,g⟩
    have eq : w = z.val := extSet H fun u => (hw u).trans (v u).symm
    exact eq ▸ g
  · exact fun g => ⟨_,v,g⟩

private theorem traceNext {a B T : S} (ht : Reservoir (sub E S) o a B T)
    (ha : Two (sub E S) a) (i j : M) (hi : E i o.val) (hj : nextSet E i j)
    (ih : TraceAt E a.val B.val T.val i) : TraceAt E a.val B.val T.val j := by
  intro R
  let n : S := ⟨i,d _ _ hi o.property⟩
  have hj' := closeNext H (outerOmega H d W ho).1 hi hj
  let m : S := ⟨j,d _ _ hj' o.property⟩
  have nm : nextSet (sub E S) n m :=
    fun t => (hj t.val).trans (or_congr Iff.rfl (show t.val = n.val ↔ t = n from Subtype.val_inj))
  obtain ⟨b,hb,c,hc,h⟩ := ha
  obtain ⟨r,hr⟩ := traceSlice H d W ho (i := n) (a := a) (B := B) (T := T) hi ih R b
  obtain ⟨t,ht'⟩ := traceSlice H d W ho (i := n) (a := a) (B := B) (T := T) hi ih R c
  obtain ⟨A,hA,_⟩ := ((finiteSequences _ W o ho a).2 m hj').1
  obtain ⟨f,hf,v⟩ := combineRelation W A B a n b c r t
  apply traceIntro H d W ho ht (n := m) hj' R f
  · simp only [← hA]
    exact hf
  · intro x hx y hy
    rw [v, and_iff_right ((hA x).mpr hx), and_iff_right hy]
    constructor
    · rintro ⟨w,hw,⟨u,e⟩ | ⟨u,e⟩⟩
      · exact (hr w hw y hy x u).mp e
      · exact (ht' w hw y hy x u).mp e
    · intro g
      obtain ⟨w,l,hw,hl,u⟩ := splitLast W ho (i := n) hi nm hx
      refine ⟨w,hw,?_⟩
      rcases (h l).mp hl with l'|rfl
      · rcases (hc l).mp l' with l''|rfl
        · exact (hb l l'').elim
        · exact .inl ⟨u,(hr w hw y hy x u).mpr g⟩
      · exact .inr ⟨u,(ht' w hw y hy x u).mpr g⟩

/-- Slice a relation at the last bit. The induction is performed in the
larger model with the ground power set of all word/parameter pairs as
a single parameter, even if the class S itself is not definable. -/
theorem binaryTrace {a B n : S} (ha : Two (sub E S) a)
    (full : FullTrace E B) (hn : sub E S n o) (R : M) :
    ∃ r : S, ∀ x, finiteSeq (sub E S) a n x → ∀ y, sub E S y B →
      (graphValue (sub E S) r x y ↔ graphValue E R x.val y.val) := by
  obtain ⟨T,ht⟩ := reservoirExists W ho a B
  have all := indBy H (outerOmega H d W ho) (TraceAt E a.val B.val T.val)
    traceFormula ![a.val,B.val,T.val] (traceReal a.val B.val T.val)
    (traceZero H d W ho ht full) (traceNext H d W ho ht ha)
  obtain ⟨t,ht',h⟩ := all n.val hn R
  let r : S := ⟨t,d _ _ ht' T.property⟩
  exact ⟨r,fun x hx y hy => (valueIff d r x y).trans (h _ ((finiteIff d a n x).mp hx) _ hy)⟩
end

section
variable [Nonempty M] [Nonempty S] (H : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {o : S} (ho : leastInductive (sub E S) o)
include H d W ho

theorem fullLevel {a n A : S} (ha : Two (sub E S) a)
    (hn : sub E S n o) (hA : ∀ x, sub E S x A ↔ finiteSeq (sub E S) a n x) :
    FullTrace E A := by
  intro R
  obtain ⟨z,hz,b,hb,_⟩ := id ha
  have full : FullTrace E b := by
    intro F
    by_cases h : E z.val F
    · refine ⟨b,fun y hy => iff_of_true hy ?_⟩
      rcases (hb y).mp hy with e|rfl
      · exact (hz y e).elim
      · exact h
    · refine ⟨z,fun y hy => iff_of_false (hz y) ?_⟩
      rcases (hb y).mp hy with e|rfl
      · exact (hz y e).elim
      · exact h
  obtain ⟨P,_,hP⟩ := relationOf H A.val b.val (fun x _ => E x R)
    (k := 1) (Core.mem v1 (s2 0)) ![R] (by
      intro x y
      simp only [instanceRel,memClause,Option.elim]
      rfl)
  obtain ⟨p,hp⟩ := binaryTrace H d W ho ha full hn P
  obtain ⟨r,hr⟩ := cut W A (fun x => graphValue (sub E S) p x z)
    (k := 2) (Core.eval (some 0) none (some 1)) ![p,z] (by
      intro x
      simp only [sat_eval,Option.elim]
      rfl)
  have e := (hb z).mpr (.inr rfl)
  refine ⟨r,fun x hx => ?_⟩
  rw [hr,and_iff_right hx,hp x ((hA x).mp hx) z e,hP]
  exact (and_iff_right hx).trans (and_iff_right e)

theorem fullLevelProduct {a n A B P : S} (ha : Two (sub E S) a)
    (hn : sub E S n o) (hA : ∀ x, sub E S x A ↔ finiteSeq (sub E S) a n x)
    (hB : FullTrace E B) (hP : isProduct (sub E S) A B P) : FullTrace E P := by
  intro R
  obtain ⟨r,hr⟩ := binaryTrace H d W ho ha hB hn R
  refine ⟨r,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,p⟩ := (hP z).mp hz
  have w := hr x ((hA x).mp hx) y hy
  constructor
  · intro e
    obtain ⟨v,hv,t⟩ := w.mp ⟨z,e,p⟩
    rwa [(pairExists E H _ _).unique (pairUp d p) t]
  · intro e
    obtain ⟨v,hv,t⟩ := w.mpr ⟨_,e,pairUp d p⟩
    rwa [(pairExists _ W _ _).unique p t]

theorem fullRectangle {a n k A B P : S} (ha : Two (sub E S) a)
    (hn : sub E S n o) (hk : sub E S k o)
    (hA : ∀ x, sub E S x A ↔ finiteSeq (sub E S) a n x)
    (hB : ∀ x, sub E S x B ↔ finiteSeq (sub E S) a k x)
    (hP : isProduct (sub E S) A B P) : FullTrace E P :=
  fullLevelProduct H d W ho ha hn hA (fullLevel H d W ho ha hk hB) hP
end

private theorem restrictRelation [Nonempty M] (H : modelsZF E) (A B f : M) :
    ∃ r, ∀ x y, graphValue E r x y ↔ E x A ∧ E y B ∧ graphValue E f x y := by
  obtain ⟨r,_,h⟩ := relationOf H A B (graphValue E f) (k := 1)
    (Core.eval (s2 0) v1 v0) ![f] (by
      intro x y
      simp only [instanceRel,sat_eval,Option.elim]
      rfl)
  exact ⟨r,h⟩

private theorem fitsDown {P Q : S → Prop} {P' Q' : M → Prop}
    (p : ∀ x, P x → P' x.val) (q : Transfers Q Q')
    (lift : ∀ f : M, ∃ r : S, (∀ x y, P x → Q y → graphValue E f x.val y.val →
      graphValue (sub E S) r x y) ∧
      ∀ x y, graphValue (sub E S) r x y → graphValue E f x.val y.val)
    (h : Fits E P' Q') : Fits (sub E S) P Q := by
  obtain ⟨f,t,u⟩ := h
  obtain ⟨r,i,j⟩ := lift f
  refine ⟨r,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,v⟩ := t x.val (p x hx)
    obtain ⟨z,hz,rfl⟩ := q.2 y hy
    exact ⟨z,hz,i x z hx hz v⟩
  · intro x z y hx hz v w
    exact Subtype.ext (u _ _ _ (p x hx) (p z hz) (j _ _ v) (j _ _ w))

section
variable [Nonempty M] [Nonempty S] (H : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {o : S} (ho : leastInductive (sub E S) o)
include H d W ho

private theorem copyBound {a n k : S} (ha : Two (sub E S) a)
    (hn : sub E S n o) (hk : sub E S k o) :
    ∃ A B : S, (∀ x, sub E S x A ↔ finiteSeq (sub E S) a k x) ∧ FullTrace E B ∧
      ∀ s t z, finiteSeq (sub E S) a n s → finiteSeq (sub E S) a k t →
        kuratowski (sub E S) s t z → sub E S z B := by
  obtain ⟨A,hA,_⟩ := ((finiteSequences _ W o ho a).2 k hk).1
  obtain ⟨C,hC,_⟩ := ((finiteSequences _ W o ho a).2 n hn).1
  obtain ⟨B,hB,_⟩ := existsProduct _ W C A
  exact ⟨A,B,hA,fullRectangle H d W ho ha hn hk hC hA hB,
    fun s t z hs ht p => (hB z).mpr ⟨s,(hC s).mpr hs,t,(hA t).mpr ht,p⟩⟩

theorem massDown {a n : S} (ha : Two (sub E S) a) (hn : sub E S n o)
    (U : S) (h : MassBound E o.val a.val U.val n.val) :
    MassBound (sub E S) o a U n := by
  intro k hk
  obtain ⟨A,B,hA,hB,bound⟩ := copyBound H d W ho ha hn hk
  refine fitsDown ?_ (levelTransfer H d W ho a k hk) ?_ (h k.val hk)
  · rintro x ⟨s,hs,t,⟨ht,u⟩,p⟩
    exact ⟨s.val,(finiteIff d a n s).mp hs,t.val,
      ⟨(finiteIff d a k t).mp ht,(insideIff d U t).mp u⟩,pairUp d p⟩
  · intro f
    obtain ⟨g,hg⟩ := flipRelation H A.val B.val f
    obtain ⟨r,hr⟩ := binaryTrace H d W ho ha hB hk g
    obtain ⟨t,ht⟩ := flipRelation W B A r
    refine ⟨t,?_,?_⟩
    · rintro x y ⟨s,hs,z,⟨hz,_⟩,p⟩ hy v
      have hx := bound s z x hs hz p
      have m := (hA y).mpr hy
      exact (ht x y).mpr ⟨hx,m,(hr y hy x hx).mpr ((hg _ _).mpr ⟨m,hx,v⟩)⟩
    · intro x y v
      obtain ⟨hx,hy,w⟩ := (ht x y).mp v
      exact ((hg _ _).mp ((hr y ((hA y).mp hy) x hx).mp w)).2.2

theorem thickDown {a : S} (ha : Two (sub E S) a)
    (U : S) (h : Thick E o.val a.val U.val) : Thick (sub E S) o a U := by
  obtain ⟨i,hi,h⟩ := h
  let n : S := ⟨i,d _ _ hi o.property⟩
  refine ⟨n,hi,?_⟩
  intro k hk
  obtain ⟨A,B,hA,hB,bound⟩ := copyBound H d W ho ha (n := n) hi hk
  have l := levelTransfer H d W ho a k hk
  refine fitsDown l.1 (copiesTransfer H d W ho a n hi ?_) ?_ (h k.val hk)
  · refine ⟨fun x hx => ⟨l.1 x hx.1,mt (insideIff d U x).mpr hx.2⟩,?_⟩
    rintro y ⟨hy,v⟩
    obtain ⟨x,hx,rfl⟩ := l.2 y hy
    exact ⟨x,⟨hx,mt (insideIff d U x).mp v⟩,rfl⟩
  · intro f
    obtain ⟨r,hr⟩ := binaryTrace H d W ho ha hB hk f
    obtain ⟨t,ht⟩ := restrictRelation W A B r
    refine ⟨t,?_,?_⟩
    · rintro x y hx ⟨s,hs,z,⟨hz,_⟩,p⟩ v
      have hy := bound s z y hs hz p
      exact (ht x y).mpr ⟨(hA x).mpr hx,hy,(hr x hx y hy).mpr v⟩
    · intro x y v
      obtain ⟨hx,hy,w⟩ := (ht x y).mp v
      exact (hr x ((hA x).mp hx) y hy).mp w

theorem coverIff {a : S} (ha : Two (sub E S) a) (I : Ideal) (f : S) :
    Cover (sub E S) o a I f ↔ Cover E o.val a.val I f.val := by
  refine ⟨coverUp H d W ho a I f,fun h => ⟨(graphIff d f o).mpr h.1,?_⟩⟩
  intro n hn U v
  obtain ⟨t,b⟩ := h.2 n.val hn U.val ((valueIff d f n U).mp v)
  refine ⟨(tableIff d o a U).mpr t,?_⟩
  cases I
  · exact massDown H d W ho ha hn U b
  · exact (denseIff H d W ho a U).mpr b

end

/-- A negative test at each position, followed by a NOR gate at the root.
The empty word has just the root. -/
structure CylinderData (F : M → M → Prop) (n s : M) (c : Code M) : Prop where
  nodes : nextSet F n c.nodes
  root : c.root = n
  neg : c.neg = c.nodes
  edges : ∀ i j, graphValue F c.edges i j ↔ F i n ∧ j = n
  indices : ∀ i j, graphValue F c.indices i j ↔ F i n ∧ i = j
  digits : c.digits = s

theorem cylinderExists [Nonempty M] (H : modelsZF E) {o n : M}
    (ho : leastInductive E o) (hn : E n o) (s : M) :
    ∃ c, CylinderData E n s c := by
  obtain ⟨m,_,hm⟩ := ho.1.2 n hn
  obtain ⟨e,_,he⟩ := relationOf H n m (fun _ j => j = n)
    (k := 1) (Core.eq v0 (s2 0)) ![n] (by
      intro x y
      simp only [instanceRel,sat_eq,Option.elim]
      rfl)
  obtain ⟨r,_,hr⟩ := relationOf H n n (fun i j => i = j)
    (k := 0) (Core.eq v1 v0) Fin.elim0 (by
      intro x y
      simp only [instanceRel,sat_eq,Option.elim])
  refine ⟨⟨m,e,n,m,r,s⟩,hm,rfl,rfl,?_,?_,rfl⟩
  · intro i j
    exact (he i j).trans (and_congr_right fun _ =>
      ⟨And.right,fun h => ⟨(hm j).mpr (.inr h),h⟩⟩)
  · intro i j
    exact (hr i j).trans (and_congr_right fun hi =>
      ⟨And.right,fun h => ⟨h ▸ hi,h⟩⟩)

theorem CylinderData.up (d : Down E S) {n s : S} {c : Code S}
    (h : CylinderData (sub E S) n s c) :
    CylinderData E n.val s.val (liftCode c) := by
  refine ⟨nextUp d h.nodes,congrArg Subtype.val h.root,congrArg Subtype.val h.neg,
    ?_,?_,congrArg Subtype.val h.digits⟩
  · intro i j
    constructor
    · intro v
      obtain ⟨a,b⟩ := valueMem d (f := c.edges) v
      obtain ⟨u,e⟩ := (h.edges ⟨i,a⟩ ⟨j,b⟩).mp ((valueIff d _ _ _).mpr v)
      exact ⟨u,congrArg Subtype.val e⟩
    · rintro ⟨hi,rfl⟩
      let t : S := ⟨i,d _ _ hi n.property⟩
      exact (valueIff d c.edges t n).mp ((h.edges t n).mpr ⟨hi,rfl⟩)
  · intro i j
    constructor
    · intro v
      obtain ⟨a,b⟩ := valueMem d (f := c.indices) v
      obtain ⟨u,e⟩ := (h.indices ⟨i,a⟩ ⟨j,b⟩).mp ((valueIff d _ _ _).mpr v)
      exact ⟨u,congrArg Subtype.val e⟩
    · rintro ⟨hi,rfl⟩
      let t : S := ⟨i,d _ _ hi n.property⟩
      exact (valueIff d c.indices t t).mp ((h.indices t t).mpr ⟨hi,rfl⟩)

section
variable [Nonempty M] (H : modelsZF E) {o n s x f : M} {c : Code M}
    (ho : leastInductive E o) (hn : E n o) (h : CylinderData E n s c)
include H ho hn h

theorem CylinderData.valid : Valid E o c := by
  have lt := (omegaOrder E H o ho).1 n hn
  have ne := ((omegaOrder E H o ho).2 n hn).2.1
  refine ⟨(h.nodes _).mpr (.inr h.root),?_,?_⟩
  · intro i hi
    rcases (h.nodes i).mp hi with e|rfl
    · exact lt i e
    · exact hn
  · intro b _ hb
    obtain ⟨i,hi⟩ := hb
    by_cases e : ∃ j, E j b ∧ E j n
    · obtain ⟨j,hj,m⟩ := e
      refine ⟨j,hj,fun y _ v => ?_⟩
      exact ne (((h.edges y j).mp v).2 ▸ m)
    · exact ⟨i,hi,fun y hy v => e ⟨y,hy,((h.edges y i).mp v).1⟩⟩

private theorem norCheck (t : Checks E o c x f) {i : M} (hi : E i c.nodes) :
    graphValue E f i o ↔ ¬ Trigger E o c x f i := by
  have a : E i c.neg := h.neg.symm ▸ hi
  have b : c.root ≠ o := by
    rw [h.root]
    intro e
    exact ((omegaOrder E H o ho).2 n hn).2.1 (e.symm ▸ hn)
  rcases t.2 i hi with ⟨k,v⟩ | ⟨k,v⟩
  · exact iff_of_true v (fun z => (k.mp z) a)
  · exact iff_of_false (fun w => b ((t.1.1.2 i hi).unique v w))
      (fun z => k (iff_of_false z (not_not.mpr a)))

private theorem cylinderRoot (t : Checks E o c x f) :
    graphValue E f c.root o ↔ ∀ i, E i n → ¬ graphValue E f i o := by
  have ne := ((omegaOrder E H o ho).2 n hn).2.1
  rw [h.root, norCheck H ho hn h t ((h.nodes n).mpr (.inr rfl))]
  constructor
  · intro r i hi v
    exact r (.inl ⟨i,(h.nodes i).mpr (.inl hi),(h.edges i n).mpr ⟨hi,rfl⟩,v⟩)
  · rintro r (⟨i,_,e,v⟩ | ⟨j,_,e,_⟩)
    · exact r i ((h.edges i n).mp e).1 v
    · exact ne ((h.indices n j).mp e).1

private theorem cylinderLeaf (t : Checks E o c x f) {i : M} (hi : E i n) :
    ¬ graphValue E f i o ↔ ∃ k, E k o ∧ graphValue E s i k ∧ graphValue E x i k := by
  rw [norCheck H ho hn h t ((h.nodes i).mpr (.inl hi)),not_not]
  constructor
  · rintro (⟨j,_,e,_⟩ | ⟨j,_,e,r⟩)
    · have ne := ((omegaOrder E H o ho).2 n hn).2.1
      exact (ne (((h.edges j i).mp e).2 ▸ hi)).elim
    · obtain ⟨_,rfl⟩ := (h.indices i j).mp e
      rwa [h.digits] at r
  · intro r
    rw [← h.digits] at r
    exact .inr ⟨i,(omegaOrder E H o ho).1 n hn i hi,(h.indices i i).mpr ⟨hi,rfl⟩,r⟩
end

theorem cylinderHolds [Nonempty M] (H : SetTheory.models E Core.ZFC)
    {o a n s : M} {c : Code M} (ho : leastInductive E o) (ha : incl E a o)
    (hn : E n o) (hs : finiteSeq E a n s) (h : CylinderData E n s c) (x : M) :
    Holds E o c x ↔ incl E s x := by
  have Z : modelsZF E := fun σ p => H σ (Set.mem_insert_of_mem _ p)
  constructor
  · rintro ⟨f,hf,r⟩
    have t := (checksIff Z o c x f).mp hf
    have leaves := (cylinderRoot Z ho hn h t).mp r
    intro z hz
    obtain ⟨i,hi,y,p⟩ := hs.1.2 z hz
    obtain ⟨k,_,v,w⟩ := (cylinderLeaf Z ho hn h t hi).mp (leaves i hi)
    have eq := (hs.1.1.2 i hi).unique ⟨z,hz,p⟩ v
    subst k
    obtain ⟨q,hq,u⟩ := w
    rwa [(pairExists E Z i y).unique p u]
  · intro inc
    obtain ⟨f,hf,_⟩ := recursion E H o ho c (CylinderData.valid Z ho hn h) x
    have t := (checksIff Z o c x f).mp hf
    refine ⟨f,hf,(cylinderRoot Z ho hn h t).mpr ?_⟩
    intro i hi
    obtain ⟨y,v⟩ := (hs.1.1.1 i).mp hi
    exact (cylinderLeaf Z ho hn h t hi).mpr ⟨y,ha y (hs.2 i y v),v,valSub inc v⟩

theorem cylinders : Expected.cylinders.{u} := by
  intro N _ F H S hS o a s ho ha hs
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have d : Down F S := hS.2.1
  have Z : modelsZF F := fun σ p => H σ (Set.mem_insert_of_mem _ p)
  have W : modelsZF (sub F S) := fun σ p => I σ (Set.mem_insert_of_mem _ p)
  obtain ⟨n,hn,v⟩ := hs
  obtain ⟨c,h⟩ := cylinderExists W ho hn s
  exact ⟨c,CylinderData.valid W ho hn h,fun x _ => cylinderHolds I ho ha hn v h x,
    fun x _ => cylinderHolds H (outerOmega Z d W ho) ((inclIff d a o).mp ha) hn
      ((finiteIff d a n s).mp v) (CylinderData.up d h) x⟩

namespace RealCode
open JointFoundations.FND02.Codes.Grid

variable [Nonempty M] {o : M} {B : Base E o}

/-- Six columns, for the nodes, root, complement bits, edges and the two
coordinate tables. The unary columns ignore the last coordinate. -/
def Entry (F : M → M → Prop) (c : Code M) (tags : ℕ → M) (t i j : M) : Prop :=
  (t = tags 0 ∧ F i c.nodes) ∨ (t = tags 1 ∧ i = c.root) ∨
  (t = tags 2 ∧ F i c.neg) ∨ (t = tags 3 ∧ graphValue F c.edges i j) ∨
  (t = tags 4 ∧ graphValue F c.indices i j) ∨ (t = tags 5 ∧ graphValue F c.digits i j)

def Encodes (U : Enumeration B) (c : Code M) (r : M) : Prop :=
  incl E r o ∧ ∀ t i j : Num E o, E (U.back t (U.back i j)).val r ↔
    Entry E c (fun n => (B.num n).val) t.val i.val j.val

private def tableFormula : Form (Option (Fin 13)) :=
  Core.exist (Core.exist (coords (s3 0) v2 v1 v0 ⊓
    Core.exist (Core.exist (coords (s5 0) v2 v1 v0 ⊓
    ((Core.eq v3 (s5 1) ⊓ Core.mem v1 (s5 7)) ⊔
    ((Core.eq v3 (s5 2) ⊓ Core.eq v1 (s5 8)) ⊔
    ((Core.eq v3 (s5 3) ⊓ Core.mem v1 (s5 9)) ⊔
    ((Core.eq v3 (s5 4) ⊓ Core.eval (s5 10) v1 v0) ⊔
    ((Core.eq v3 (s5 5) ⊓ Core.eval (s5 11) v1 v0) ⊔
     (Core.eq v3 (s5 6) ⊓ Core.eval (s5 12) v1 v0))))))))))

private theorem atPair (U : Enumeration B) (i j : Num E o) (x y : M) :
    Coords E U.f (U.back i j).val x y ↔ x = i.val ∧ y = j.val := by
  have h := U.val (U.back i j)
  rw [U.at_back] at h
  constructor
  · rintro ⟨z,hz,p⟩
    exact (pairEquality E B.Z _ _ _ _ _ _ p (B.kp_spec i j)).mp
      ((U.hist.1.1.2 _ (U.back i j).property).unique hz h)
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,h,B.kp_spec _ _⟩

theorem encode (U : Enumeration B) (c : Code M) : ∃ r, Encodes U c r := by
  let tag := fun n => (B.num n).val
  let v : Fin 13 → M := ![U.f,tag 0,tag 1,tag 2,tag 3,tag 4,tag 5,
    c.nodes,c.root,c.neg,c.edges,c.indices,c.digits]
  obtain ⟨r,hr⟩ := cut B.Z o (fun x => ∃ t k, Coords E U.f x t k ∧
    ∃ i j, Coords E U.f k i j ∧ Entry E c tag t i j) tableFormula v (by
      intro x
      simp only [tableFormula,sat_ex,sat_inf,coords_spec,sat_or,sat_eq,memClause,
        sat_eval,Option.elim,Coords,Entry]
      rfl)
  refine ⟨r,fun x hx => ((hr x).mp hx).1,?_⟩
  intro t i j
  rw [hr,and_iff_right (U.back _ _).property]
  constructor
  · rintro ⟨a,b,h,x,y,k,p⟩
    obtain ⟨rfl,rfl⟩ := (atPair U t (U.back i j) a b).mp h
    obtain ⟨rfl,rfl⟩ := (atPair U i j x y).mp k
    exact p
  · intro p
    exact ⟨_,_,(atPair U t (U.back i j) _ _).mpr ⟨rfl,rfl⟩,
      _,_,(atPair U i j _ _).mpr ⟨rfl,rfl⟩,p⟩

variable [Nonempty S] {w : S} {C : Base (sub E S) w}

def numUp (i : Num (sub E S) w) : Num E w.val := ⟨i.val.val,i.property⟩

theorem backUp (d : Down E S) (U : Enumeration C)
    {D : Base E w.val} (V : Enumeration D) (i j : Num (sub E S) w) :
    numUp (U.back i j) = V.back (numUp i) (numUp j) := by
  have e := transferPair d D C.ho (gridZF C.Z) i.val j.val i.val (U.back i j).val .pair (.inl rfl)
  apply Subtype.ext
  exact (V.forms (numUp i) (numUp j) (numUp i) (U.back i j).val.val).1.mp
    (e.mp ((U.forms i j i (U.back i j).val).1.mpr rfl))

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem tagUp (d : Down E S) (A : Base (sub E S) w) (D : Base E w.val) (n : ℕ) :
    (A.num n).val.val = (D.num n).val := by
  induction n with
  | zero => exact extSet D.Z fun x => iff_of_false (voidUp d A.hz x) (D.hz x)
  | succ n ih =>
    have p := nextUp d (A.hs (A.num n))
    rw [ih] at p
    exact nextEq D.Z p (D.hs (D.num n))

theorem encodeUp (d : Down E S) {U : Enumeration C}
    {D : Base E w.val} (V : Enumeration D) {c : Code S} {r : S}
    (h : Encodes U c r) : Encodes V (liftCode c) r.val := by
  refine ⟨(inclIff d r w).mp h.1,?_⟩
  have all (x : Num E w.val) : ∃ i : Num (sub E S) w, x = numUp i :=
    ⟨⟨⟨x.val,d _ _ x.property w.property⟩,x.property⟩,rfl⟩
  intro t i j
  obtain ⟨t,rfl⟩ := all t
  obtain ⟨i,rfl⟩ := all i
  obtain ⟨j,rfl⟩ := all j
  rw [← backUp d U V i j,← backUp d U V t (U.back i j)]
  refine (h.2 t i j).trans ?_
  simp only [Entry,← tagUp d C D,numUp,liftCode,Subtype.val_inj,← valueIff d]

/-- The recorded bit tables determine the code up to unused entries. -/
structure Agree (F : M → M → Prop) (o : M) (c b : Code M) : Prop where
  nodes : c.nodes = b.nodes
  root : c.root = b.root
  neg : ∀ i, F i o → (F i c.neg ↔ F i b.neg)
  edges : ∀ i j, F i o → F j o → (graphValue F c.edges i j ↔ graphValue F b.edges i j)
  indices : ∀ i j, F i o → F j o → (graphValue F c.indices i j ↔ graphValue F b.indices i j)
  digits : ∀ i j, F i o → F j o → (graphValue F c.digits i j ↔ graphValue F b.digits i j)

theorem agree {U : Enumeration B} {c b : Code M} {r : M}
    (hc : Valid E o c) (hb : Valid E o b) (h : Encodes U c r) (k : Encodes U b r) :
    Agree E o c b := by
  have read (p : ℕ) (i j : Num E o) := (h.2 (B.num p) i j).symm.trans (k.2 (B.num p) i j)
  have inj : Function.Injective (fun n => (B.num n).val) :=
    fun _ _ eq => B.num_inj (Subtype.ext eq)
  have tag (m n : ℕ) : (B.num m).val = (B.num n).val ↔ m = n := inj.eq_iff
  constructor
  · apply extSet B.Z
    intro x
    by_cases e : E x o
    · simpa [Entry,tag] using read 0 ⟨x,e⟩ B.z
    · exact iff_of_false (mt (hc.2.1 x) e) (mt (hb.2.1 x) e)
  · simpa [Entry,tag] using read 1 ⟨c.root,hc.2.1 _ hc.1⟩ B.z
  · intro i hi
    simpa [Entry,tag] using read 2 ⟨i,hi⟩ B.z
  · intro i j hi hj
    simpa [Entry,tag] using read 3 ⟨i,hi⟩ ⟨j,hj⟩
  · intro i j hi hj
    simpa [Entry,tag] using read 4 ⟨i,hi⟩ ⟨j,hj⟩
  · intro i j hi hj
    simpa [Entry,tag] using read 5 ⟨i,hi⟩ ⟨j,hj⟩

omit [Nonempty M] in
theorem Agree.checks {c b : Code M} (a : Agree E o c b) (hc : Valid E o c) (x f : M) :
    Checks E o c x f ↔ Checks E o b x f := by
  have tr (i : M) (hi : E i c.nodes) : Trigger E o c x f i ↔ Trigger E o b x f i := by
    have m := hc.2.1 i hi
    unfold Trigger
    rw [← a.nodes]
    refine or_congr (exists_congr fun j => and_congr_right fun hj =>
      and_congr (a.edges j i (hc.2.1 _ hj) m) Iff.rfl) ?_
    exact exists_congr fun j => and_congr_right fun hj =>
      and_congr (a.indices i j m hj) (exists_congr fun l => and_congr_right fun hl =>
        and_congr (a.digits i l m hl) Iff.rfl)
  unfold Checks
  rw [← a.nodes,← a.root]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun hi => ?_)
  dsimp only
  rw [tr i hi,a.neg i (hc.2.1 i hi)]

theorem sameInterpretation {U : Enumeration B} {c b : Code M} {r : M}
    (hc : Valid E o c) (hb : Valid E o b) (h : Encodes U c r) (k : Encodes U b r) (x : M) :
    Holds E o c x ↔ Holds E o b x := by
  have a := agree hc hb h k
  apply exists_congr
  intro f
  rw [checksIff B.Z,checksIff B.Z,a.checks hc x f,a.root]

end RealCode

namespace Category
open private dcReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def Meets (F : M → M → Prop) (f i x : M) :=
  ∀ U, graphValue F f i U → Inside F U x

def Both (F : M → M → Prop) (f g i x : M) :=
  Meets F f i x ∧ Meets F g i x

def Advance (F : M → M → Prop) (o a f g x y : M) :=
  incl F x y ∧ ∃ k, F k o ∧ finiteSeq F a k x ∧
    (∃ b, graphValue F y k b) ∧ ∀ i, F i k ∨ i = k → Both F f g i y

variable {α : Type}

private def meetForm (f i x : α) : Form α :=
  Core.univ ((Core.eval (some f) (some i) v0).imp
    (Core.bex v0 (Core.subset v0 (s2 x))))

private def bothForm (f g i x : α) : Form α :=
  meetForm f i x ⊓ meetForm g i x

section
variable [Nonempty M]

private theorem bothReal (v : α → M) (f g i x : α) :
    Core.satisfies E (bothForm f g i x) v ↔ Both E (v f) (v g) (v i) (v x) := by
  simp only [bothForm,meetForm,sat_inf,sat_all,sat_imp,sat_eval,sat_bex,
    subReal,Option.elim,Both,Meets,Inside]

private theorem advanceGraph (H : modelsZF E) (o a f g A : M) :
    ∃ R, (∀ z, E z R → ∃ x, E x A ∧ ∃ y, E y A ∧ kuratowski E x y z) ∧
      ∀ x y, graphValue E R x y ↔ E x A ∧ E y A ∧ Advance E o a f g x y := by
  let p : BinaryForm (Fin 4) := Core.subset v1 v0 ⊓
    Core.bex (s2 0) (seqForm (s3 1) v0 v2 ⊓
      (Core.exist (Core.eval v2 v1 v0) ⊓
        Core.univ ((Core.mem v0 v1 ⊔ Core.eq v0 v1).imp (bothForm (s4 2) (s4 3) v0 v2))))
  apply relationOf H A A _ p ![o,a,f,g]
  intro x y
  simp only [instanceRel,p,sat_inf,subReal,sat_bex,seqSpec,sat_ex,sat_eval,
    sat_all,sat_or,sat_eq,memClause,sat_imp,bothReal,Option.elim,Advance]
  rfl
end

theorem insideMono {U x y : M} (h : Inside E U x) (e : incl E x y) : Inside E U y := by
  obtain ⟨s,hs,p⟩ := h
  exact ⟨s,hs,fun z hz => e z (p z hz)⟩

theorem bothMono {f g i x y : M} (h : Both E f g i x) (e : incl E x y) :
    Both E f g i y :=
  ⟨fun U v => insideMono (h.1 U v) e,fun U v => insideMono (h.2 U v) e⟩

variable {o a f g : M}

theorem meetOne (hf : Cover E o a .meager f) {i : M} (hi : E i o)
    {x : M} (hx : Word E o a x) :
    ∃ y, Word E o a y ∧ incl E x y ∧ Meets E f i y := by
  obtain ⟨U,v,w⟩ := hf.1.1.2 i hi
  obtain ⟨y,hy,e,t⟩ := (hf.2 i hi U v).2 x hx
  exact ⟨y,hy,e,fun V r => (w V r).symm ▸ t⟩

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

private theorem meetFinite (hf : Cover E o a .meager f) (hg : Cover E o a .meager g)
    {x : M} (hx : Word E o a x) :
    ∀ n, E n o → ∃ y, Word E o a y ∧ incl E x y ∧ ∀ i, E i n → Both E f g i y := by
  obtain ⟨A,hA,_⟩ := (finiteSequences E H o ho a).1
  let p : Form (Option (Fin 4)) := Core.bex (some 0) (Core.subset (s2 1) v0 ⊓
    Core.ball v1 (bothForm (s3 2) (s3 3) v0 v1))
  refine indBy H ho (fun n => ∃ y, Word E o a y ∧ incl E x y ∧ ∀ i, E i n → Both E f g i y) p ![A,x,f,g] ?_ ?_ ?_
  · intro n
    simp only [p,sat_bex,sat_inf,subReal,Core.ball,sat_all,sat_imp,memClause,bothReal,Option.elim]
    change (∃ y, E y A ∧ incl E x y ∧ ∀ i, E i n → Both E f g i y) ↔ _
    simp only [hA,Word]
  · intro z hz
    exact ⟨x,hx,fun _ h => h,fun i hi => (hz i hi).elim⟩
  · rintro i j hi s ⟨y,hy,e,t⟩
    obtain ⟨u,hu,r,v⟩ := meetOne hf hi hy
    obtain ⟨w,hw,l,m⟩ := meetOne hg hi hu
    refine ⟨w,hw,fun z hz => l z (r z (e z hz)),?_⟩
    intro k hk
    rcases (s k).mp hk with b|rfl
    · exact bothMono (t k b) (fun z hz => l z (r z hz))
    · exact ⟨fun U h => insideMono (v U h) l,m⟩

private theorem advanceExists (ha : ∃ b, E b a) (hf : Cover E o a .meager f)
    (hg : Cover E o a .meager g) {x : M} (hx : Word E o a x) :
    ∃ y, Word E o a y ∧ Advance E o a f g x y := by
  obtain ⟨k,hk,w⟩ := hx
  obtain ⟨b,hb⟩ := ha
  obtain ⟨m,hm,s⟩ := ho.1.2 k hk
  obtain ⟨u,⟨r,v⟩,_⟩ := ((finiteSequences E H o ho a).2 k hk).2 x w |>.2.2 b hb m s
  obtain ⟨y,hy,l,t⟩ := meetFinite H ho hf hg (x := u) ⟨m,hm,v⟩ m hm
  obtain ⟨p,hp,_⟩ := pairExists E H k b
  exact ⟨y,hy,fun z hz => l z ((r z).mpr (.inl hz)),k,hk,w,
    ⟨b,p,l p ((r p).mpr (.inr hp)),hp⟩,fun i hi => t i ((s i).mpr hi)⟩
end

def Chain (F : M → M → Prop) (o a f g p : M) : Prop :=
  graphOn F p o ∧ ∀ n, F n o → ∃ m, F m o ∧ nextSet F n m ∧
    ∃ x, Word F o a x ∧ ∃ y, Word F o a y ∧ graphValue F p n x ∧
      graphValue F p m y ∧ Advance F o a f g x y

theorem chainExists [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : ∃ b, E b a) (hf : Cover E o a .meager f)
    (hg : Cover E o a .meager g) {s : M} (hs : Word E o a s) :
    ∃ p, Chain E o a f g p ∧ ∃ z, graphValue E p z s := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨A,hA,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨R,hR,r⟩ := advanceGraph Z o a f g A
  have serial (x) (hx : E x A) : ∃ y, E y A ∧ graphValue E R x y := by
    obtain ⟨y,hy,e⟩ := advanceExists Z ho ha hf hg ((hA x).mp hx)
    exact ⟨y,(hA y).mpr hy,(r x y).mpr ⟨hx,(hA y).mpr hy,e⟩⟩
  have dc := acImpliesDC E Z (H _ (Set.mem_insert _ _))
  obtain ⟨p,hp,⟨z,_,_,v⟩,step⟩ := dcReal.mp dc o ho A R
    ⟨⟨s,(hA s).mpr hs⟩,hR,serial⟩ s ((hA s).mpr hs)
  refine ⟨p,⟨hp,?_⟩,z,v⟩
  intro n hn
  obtain ⟨m,hm,t,x,hx,y,hy,k,l,w⟩ := step n hn
  exact ⟨m,hm,t,x,(hA x).mp hx,y,(hA y).mp hy,k,l,((r x y).mp w).2.2⟩

def Reached (F : M → M → Prop) (p n x : M) : Prop :=
  (∀ i, F i n → ∃ b, graphValue F x i b) ∧
    ∀ i, F i n → ∀ y, graphValue F p i y → incl F y x

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
    {p : M} (h : Chain E o a f g p)
include H ho

private theorem progressStep {n x y : M} (hn : E n o) (r : Reached E p n x)
    (e : Advance E o a f g x y) :
    (∃ b, graphValue E y n b) ∧ Both E f g n y := by
  obtain ⟨l,k,hk,w,v,t⟩ := e
  rcases ((omegaOrder E H o ho).2 k hk).2.2.2.1 n hn with u|rfl|u
  · obtain ⟨b,hb⟩ := (w.1.1.1 n).mp u
    exact ⟨⟨b,valSub l hb⟩,t n (.inl u)⟩
  · exact ⟨v,t n (.inr rfl)⟩
  · exact (((omegaOrder E H o ho).2 k hk).2.1 ((w.1.1.1 k).mpr (r.1 k u))).elim

include h
theorem reached : ∀ n, E n o → ∀ x, graphValue E p n x → Reached E p n x := by
  let q : Form (Option (Fin 1)) :=
    Core.univ ((Core.eval (s2 0) v1 v0).imp
      (Core.ball v1 (Core.exist (Core.eval v2 v1 v0)) ⊓
       Core.ball v1 (Core.univ ((Core.eval (s4 0) v1 v0).imp (Core.subset v0 v2)))))
  refine indBy H ho (fun n => ∀ x, graphValue E p n x → Reached E p n x) q ![p] ?_ ?_ ?_
  · intro n
    simp only [q,sat_all,sat_imp,sat_eval,sat_inf,Core.ball,memClause,sat_ex,subReal,Option.elim,Reached]
    rfl
  · intro z hz x _
    exact ⟨fun i hi => (hz i hi).elim,fun i hi => (hz i hi).elim⟩
  · intro n m hn t ih y v
    obtain ⟨k,hk,u,x,_,w,_,r,j,e⟩ := h.2 n hn
    have eq := nextEq H u t
    subst k
    have yw := (h.1.1.2 m hk).unique v j
    subst w
    have a' := ih x r
    constructor
    · intro i hi
      rcases (t i).mp hi with l|rfl
      · obtain ⟨b,hb⟩ := a'.1 i l
        exact ⟨b,valSub e.1 hb⟩
      · exact (progressStep H ho hn a' e).1
    · intro i hi b hb
      rcases (t i).mp hi with l|rfl
      · exact fun z hz => e.1 z (a'.2 i l b hb z hz)
      · exact ((h.1.1.2 i hn).unique hb r).symm ▸ e.1

theorem chainRange :
    ∃ A, (∀ x, E x A ↔ ∃ n, graphValue E p n x) ∧
      (∀ x, E x A → Word E o a x) ∧
      (∀ x, E x A → ∀ y, E y A → incl E x y ∨ incl E y x) ∧
      ∀ n, E n o → ∃ y, E y A ∧ (∃ b, graphValue E y n b) ∧ Both E f g n y := by
  obtain ⟨A,hA,_⟩ := existsRange E H p
  refine ⟨A,hA,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,v⟩ := (hA x).mp hx
    have hn := (h.1.1.1 n).mpr ⟨x,v⟩
    obtain ⟨_,_,_,y,hy,_,_,w,_⟩ := h.2 n hn
    rwa [(h.1.1.2 n hn).unique v w]
  · intro x hx y hy
    obtain ⟨n,v⟩ := (hA x).mp hx
    obtain ⟨m,w⟩ := (hA y).mp hy
    have hn := (h.1.1.1 n).mpr ⟨x,v⟩
    have hm := (h.1.1.1 m).mpr ⟨y,w⟩
    rcases ((omegaOrder E H o ho).2 m hm).2.2.2.1 n hn with l|rfl|l
    · exact .inl ((reached H ho h m hm y w).2 n l x v)
    · rw [(h.1.1.2 n hn).unique v w]
      exact .inl (fun _ hz => hz)
    · exact .inr ((reached H ho h n hn x v).2 m l y w)
  · intro n hn
    obtain ⟨m,_,_,x,_,y,_,v,w,e⟩ := h.2 n hn
    exact ⟨y,(hA y).mpr ⟨m,w⟩,progressStep H ho hn (reached H ho h n hn x v) e⟩
end

theorem wordUnion [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
    {A : M} (words : ∀ x, E x A → Word E o a x)
    (linear : ∀ x, E x A → ∀ y, E y A → incl E x y ∨ incl E y x)
    (total : ∀ i, E i o → ∃ x, E x A ∧ ∃ b, graphValue E x i b) :
    ∃ x, finiteSeq E a o x ∧ ∀ y, E y A → incl E y x := by
  obtain ⟨x,hx⟩ := unionSet H A
  have subw (y) (hy : E y A) : incl E y x := fun z hz => (hx z).mpr ⟨y,hy,hz⟩
  have down (i b) (v : graphValue E x i b) :
      ∃ y, E y A ∧ graphValue E y i b := by
    obtain ⟨z,hz,p⟩ := v
    obtain ⟨y,hy,h⟩ := (hx z).mp hz
    exact ⟨y,hy,z,h,p⟩
  have one (y) (hy : E y A) (i b c) (v : graphValue E y i b) (w : graphValue E y i c) :
      b = c := by
    obtain ⟨_,_,u⟩ := words y hy
    exact (u.1.1.2 i ((u.1.1.1 i).mpr ⟨_,v⟩)).unique v w
  have all (i) (hi : E i o) : ∃! b, graphValue E x i b := by
    obtain ⟨y,hy,b,v⟩ := total i hi
    refine ⟨b,valSub (subw y hy) v,?_⟩
    intro c w
    obtain ⟨z,hz,t⟩ := down i c w
    rcases linear y hy z hz with e|e
    · exact one z hz i c b t (valSub e v)
    · exact one y hy i c b (valSub e t) v
  refine ⟨x,⟨⟨⟨fun i => ⟨fun hi => (all i hi).exists,?_⟩,all⟩,?_⟩,?_⟩,subw⟩
  · rintro ⟨b,v⟩
    obtain ⟨y,hy,w⟩ := down i b v
    obtain ⟨n,hn,t⟩ := words y hy
    exact (omegaOrder E H o ho).1 n hn i ((t.1.1.1 i).mpr ⟨b,w⟩)
  · intro z hz
    obtain ⟨y,hy,t⟩ := (hx z).mp hz
    obtain ⟨n,hn,w⟩ := words y hy
    obtain ⟨i,hi,r⟩ := w.1.2 z t
    exact ⟨i,(omegaOrder E H o ho).1 n hn i hi,r⟩
  · intro i b v
    obtain ⟨y,hy,w⟩ := down i b v
    obtain ⟨_,_,t⟩ := words y hy
    exact t.2 i b w

/-- Baire intersection inside the model, with two dense-open sequences. -/
theorem avoidBoth [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : ∃ b, E b a) (hf : Cover E o a .meager f)
    (hg : Cover E o a .meager g) {s : M} (hs : Word E o a s) :
    ∃ x, finiteSeq E a o x ∧ incl E s x ∧
      ¬ Covered E o .meager f x ∧ ¬ Covered E o .meager g x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨p,hp,z,v⟩ := chainExists H ho ha hf hg hs
  obtain ⟨A,hA,w,l,t⟩ := chainRange Z ho hp
  obtain ⟨x,hx,e⟩ := wordUnion Z ho w l (by
    intro i hi
    obtain ⟨y,hy,b,_⟩ := t i hi
    exact ⟨y,hy,b⟩)
  have h (i) (hi : E i o) : Both E f g i x := by
    obtain ⟨y,hy,_,b⟩ := t i hi
    exact bothMono b (e y hy)
  refine ⟨x,hx,e s ((hA s).mpr ⟨z,v⟩),?_,?_⟩
  · rintro ⟨i,hi,U,u,r⟩
    exact r ((h i hi).1 U u)
  · rintro ⟨i,hi,U,u,r⟩
    exact r ((h i hi).2 U u)

theorem positiveNotSmall [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (c : Code M) :
    Positive E o a .meager c → ¬ Small E o a .meager c := by
  rintro ⟨s,hs,f,hf,t⟩ ⟨g,hg,u⟩
  obtain ⟨_,_,b,_,hb⟩ := ha
  obtain ⟨x,hx,e,p,q⟩ := avoidBoth H ho ⟨b,(hb b).mpr (.inr rfl)⟩ hf hg hs
  exact q (u x hx (t x hx e p))

/- Evaluate the circuit on open tables. Before applying the sign, the
node denotes the union of its children and the coordinate tests. A
negative node uses all cylinders disjoint from that open union. -/
def Raw (F : M → M → Prop) (o : M) (c : Code M) (f i s : M) : Prop :=
  (∃ j, F j c.nodes ∧ graphValue F c.edges j i ∧ ∃ U, graphValue F f j U ∧ F s U) ∨
  ∃ j, F j o ∧ graphValue F c.indices i j ∧
    ∃ k, F k o ∧ graphValue F c.digits i k ∧ graphValue F s j k

def Miss (F : M → M → Prop) (o A : M) (c : Code M) (f i s : M) : Prop :=
  ¬ ∃ t, F t A ∧ Raw F o c f i t ∧ (incl F t s ∨ incl F s t)

def Output (F : M → M → Prop) (o A : M) (c : Code M) (f i s : M) : Prop :=
  (¬ F i c.neg ∧ Raw F o c f i s) ∨ (F i c.neg ∧ Miss F o A c f i s)

def Decision (F : M → M → Prop) (o A : M) (c : Code M) (f i s : M) : Prop :=
  (∃ t, F t A ∧ Raw F o c f i t ∧ incl F t s) ∨ Miss F o A c f i s

def OpenEval (F : M → M → Prop) (o A : M) (c : Code M) (f : M) : Prop :=
  graphOn F f c.nodes ∧ ∀ i, F i c.nodes → ∀ U, graphValue F f i U →
    ∀ s, F s U ↔ F s A ∧ Output F o A c f i s

private def rawForm (o N R I D f i s : α) : Form α :=
  Core.bex N (Core.eval (some R) v0 (some i) ⊓
    Core.exist (Core.eval (s2 f) v1 v0 ⊓ Core.mem (s2 s) v0)) ⊔
  Core.bex o (Core.eval (some I) (some i) v0 ⊓
    Core.bex (some o) (Core.eval (s2 D) (s2 i) v0 ⊓ Core.eval (s2 s) v1 v0))

private def missForm (o N R I D A f i s : α) : Form α :=
  (Core.bex A (rawForm (some o) (some N) (some R) (some I) (some D) (some f) (some i) v0 ⊓
    (Core.subset v0 (some s) ⊔ Core.subset (some s) v0))).not

private def outputForm (o N R I D A L f i s : α) : Form α :=
  ((Core.mem i L).not ⊓ rawForm o N R I D f i s) ⊔
    (Core.mem i L ⊓ missForm o N R I D A f i s)

private def decisionForm (o N R I D A f i s : α) : Form α :=
  Core.bex A (rawForm (some o) (some N) (some R) (some I) (some D) (some f) (some i) v0 ⊓
    Core.subset v0 (some s)) ⊔ missForm o N R I D A f i s

open private exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

private def openRule : Rule 7 :=
  Core.exactSet (Core.mem v0 (s4 5) ⊓
    outputForm (s4 0) (s4 1) (s4 2) (s4 3) (s4 4) (s4 5) (s4 6) v2 v3 v0) v0

private def params (o A : M) (c : Code M) : Fin 7 → M :=
  ![o,c.nodes,c.edges,c.indices,c.digits,A,c.neg]

section
variable [Nonempty M]

private theorem ruleReal (o A : M) (c : Code M) (i g U : M) :
    ruleValue E openRule (params o A c) i g U ↔
      ∀ s, E s U ↔ E s A ∧ Output E o A c g i s := by
  simp only [ruleValue,openRule,exactSpec,sat_inf,memClause,outputForm,sat_or,sat_not,
    rawForm,sat_bex,sat_eval,sat_ex,missForm,subReal,Option.elim,Output,Raw,Miss]
  rfl

private theorem openTotal (H : modelsZF E) (o A : M) (c : Code M) :
    totalRule E openRule (params o A c) c.nodes c.edges := by
  intro i _ b _ g _
  let p : Form (Option (Fin 9)) :=
    outputForm (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6)
      (some 7) (some 8) v0
  obtain ⟨U,hU⟩ := cut H A (Output E o A c g i) p
    ![o,c.nodes,c.edges,c.indices,c.digits,A,c.neg,g,i] (by
      intro s
      simp only [p,outputForm,sat_inf,memClause,sat_or,sat_not,
        rawForm,sat_bex,sat_eval,sat_ex,missForm,subReal,Option.elim,Output,Raw,Miss]
      rfl)
  simp only [ruleReal]
  exact ⟨U,hU,fun V hV => extSet H fun s => (hV s).trans (hU s).symm⟩

theorem openEvalExists (H : modelsZF E) (o A : M) {c : Code M} (hc : Valid E o c) :
    ∃ f, OpenEval E o A c f := by
  obtain ⟨f,sol,_⟩ := (closureAndSetRecursion E H).2 openRule (params o A c)
    _ _ hc.2.2 (openTotal H o A c)
  refine ⟨f,sol.2.1,?_⟩
  intro i hi U v
  obtain ⟨b,hb,g,hg,y,w,p⟩ := sol.2.2 i hi
  have eq := (sol.2.1.1.2 i hi).unique w v
  subst y
  have raw (s) : Raw E o c g i s ↔ Raw E o c f i s := by
    refine or_congr (exists_congr fun j => and_congr_right fun hj =>
      and_congr_right fun e => exists_congr fun t => and_congr ?_ Iff.rfl) Iff.rfl
    constructor
    · exact valSub (fun z hz => ((hg z).mp hz).1)
    · rintro ⟨z,hz,k⟩
      exact ⟨z,(hg z).mpr ⟨hz,j,(hb j).mpr ⟨hj,e⟩,t,k⟩,k⟩
  have r := (ruleReal o A c i g U).mp p
  simpa only [Output,Miss,raw] using r

private theorem decisionGraph (H : modelsZF E) (o A : M) (c : Code M) (f : M) :
    ∃ g, graphOn E g o ∧ ∀ i U, graphValue E g i U →
      ∀ s, E s U ↔ E s A ∧ Decision E o A c f i s := by
  let p : BinaryForm (Fin 7) :=
    Core.exactSet (Core.mem v0 (s3 5) ⊓
      decisionForm (s3 0) (s3 1) (s3 2) (s3 3) (s3 4) (s3 5) (s3 6) v2 v0) v0
  let v : Fin 7 → M := ![o,c.nodes,c.edges,c.indices,c.digits,A,f]
  have real (i U) : instanceRel E p v i U ↔
      ∀ s, E s U ↔ E s A ∧ Decision E o A c f i s := by
    simp only [instanceRel,p,exactSpec,sat_inf,memClause,decisionForm,sat_or,sat_not,
      rawForm,sat_bex,sat_eval,sat_ex,missForm,subReal,Option.elim,Decision,Raw,Miss]
    rfl
  suffices total : ∀ i, E i o → ∃! U, instanceRel E p v i U by
    obtain ⟨g,⟨hg,t⟩,_⟩ := exactGraph E H p v o total
    exact ⟨g,hg,fun i U h => (real i U).mp ((t i U).mp h).2⟩
  intro i _
  let q : Form (Option (Fin 8)) :=
    decisionForm (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) v0
  obtain ⟨U,hU⟩ := cut H A (Decision E o A c f i) q
    ![o,c.nodes,c.edges,c.indices,c.digits,A,f,i] (by
      intro s
      simp only [q,decisionForm,sat_inf,memClause,sat_or,sat_not,
        rawForm,sat_bex,sat_eval,sat_ex,missForm,subReal,Option.elim,Decision,Raw,Miss]
      rfl)
  simp only [real]
  exact ⟨U,hU,fun V hV => extSet H fun s => (hV s).trans (hU s).symm⟩
end

def Reads (F : M → M → Prop) (f i x : M) := ∃ U, graphValue F f i U ∧ Inside F U x

def RawAt (F : M → M → Prop) (o A : M) (c : Code M) (f i x : M) :=
  ∃ s, F s A ∧ Raw F o c f i s ∧ incl F s x

variable {A i x : M} {c : Code M}

theorem denseDecisions (hA : ∀ t, E t A ↔ Word E o a t)
    {U : M} (hU : ∀ s, E s U ↔ E s A ∧ Decision E o A c f i s) :
    OpenTable E o a U ∧ DenseTable E o a U := by
  refine ⟨fun s hs => (hA s).mp ((hU s).mp hs).1,?_⟩
  intro s hs
  have r := (hA s).mpr hs
  by_cases h : Miss E o A c f i s
  · exact ⟨s,hs,fun _ e => e,s,(hU s).mpr ⟨r,.inr h⟩,fun _ e => e⟩
  unfold Miss at h
  obtain ⟨t,ht,v,w⟩ := not_not.mp h
  rcases w with l|l
  · exact ⟨s,hs,fun _ e => e,s,(hU s).mpr ⟨r,.inl ⟨t,ht,v,l⟩⟩,fun _ e => e⟩
  · exact ⟨t,(hA t).mp ht,l,t,(hU t).mpr ⟨ht,.inl ⟨t,ht,v,fun _ e => e⟩⟩,fun _ e => e⟩

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

private theorem comparablePrefixes {s t : M} (hs : Word E o a s) (ht : Word E o a t)
    (hx : finiteSeq E a o x) (p : incl E s x) (q : incl E t x) : incl E s t ∨ incl E t s := by
  have aux {u v m n : M} (hu : finiteSeq E a m u) (hv : finiteSeq E a n v)
      (e : incl E u x) (l : incl E v x) (r : incl E m n) : incl E u v := by
    intro z hz
    obtain ⟨j,hj,b,k⟩ := hu.1.2 z hz
    obtain ⟨b',w⟩ := (hv.1.1.1 j).mp (r j hj)
    have h := valSub e (show graphValue E u j b from ⟨z,hz,k⟩)
    have eq := (hx.1.1.2 j ((hx.1.1.1 j).mpr ⟨_,h⟩)).unique h (valSub l w)
    subst b'
    obtain ⟨z',hz',p'⟩ := w
    rwa [(pairExists E H _ _).unique k p']
  obtain ⟨m,hm,u⟩ := hs
  obtain ⟨n,hn,v⟩ := ht
  have ord := (omegaOrder E H o ho).2
  rcases (ord n hn).2.2.2.1 m hm with l|rfl|l
  · exact .inl (aux u v p q ((ord n hn).1 m l))
  · exact .inl (aux u v p q (fun _ h => h))
  · exact .inr (aux v u q p ((ord m hm).1 n l))

private theorem readIff (hA : ∀ t, E t A ↔ Word E o a t) (ev : OpenEval E o A c f)
    (hi : E i c.nodes) (hx : finiteSeq E a o x)
    (dec : ∃ s, E s A ∧ Decision E o A c f i s ∧ incl E s x) :
    Reads E f i x ↔ (RawAt E o A c f i x ↔ ¬ E i c.neg) := by
  have miss {s} (hs : E s A) (m : Miss E o A c f i s) (e : incl E s x) :
      ¬ RawAt E o A c f i x := by
    rintro ⟨t,ht,v,l⟩
    exact m ⟨t,ht,v,comparablePrefixes H ho ((hA t).mp ht) ((hA s).mp hs) hx l e⟩
  constructor
  · rintro ⟨U,u,s,hs,l⟩
    obtain ⟨v,⟨n,w⟩ | ⟨n,w⟩⟩ := (ev.2 i hi U u s).mp hs
    · exact iff_of_true ⟨s,v,w,l⟩ n
    · exact iff_of_false (miss v w l) (not_not.mpr n)
  · intro r
    obtain ⟨U,u⟩ := (ev.1.1.1 i).mp hi
    refine ⟨U,u,?_⟩
    obtain ⟨s,hs,⟨t,ht,v,e⟩ | m,l⟩ := dec
    · have k : incl E t x := fun z hz => l z (e z hz)
      exact ⟨t,(ev.2 i hi U u t).mpr ⟨ht,.inl ⟨r.mp ⟨t,ht,v,k⟩,v⟩⟩,k⟩
    · have n := not_not.mp (mt r.mpr (miss hs m l))
      exact ⟨s,(ev.2 i hi U u s).mpr ⟨hs,.inr ⟨n,m⟩⟩,l⟩

private theorem digitPrefix (hx : finiteSeq E a o x) {j k : M}
    (hj : E j o) (v : graphValue E x j k) :
    ∃ s, Word E o a s ∧ incl E s x ∧ graphValue E s j k := by
  obtain ⟨m,hm,n⟩ := ho.1.2 j hj
  obtain ⟨s,r,_⟩ := existsRestriction E H x m
  have l : incl E s x := fun z hz => ((r z).mp hz).1
  obtain ⟨z,hz,p⟩ := v
  exact ⟨s,⟨m,hm,restrOn H hx.1 ((omegaOrder E H o ho).1 m hm) r,
    fun i y t => hx.2 i y (valSub l t)⟩,l,z,
    (r z).mpr ⟨hz,j,(n j).mpr (.inr rfl),k,p⟩,p⟩

private theorem rawIff (hA : ∀ t, E t A ↔ Word E o a t) (ev : OpenEval E o A c f)
    (hx : finiteSeq E a o x) {b : M}
    (prev : ∀ j, E j c.nodes → graphValue E c.edges j i →
      (Reads E f j x ↔ graphValue E b j o)) :
    RawAt E o A c f i x ↔ Trigger E o c x b i := by
  constructor
  · rintro ⟨s,_,⟨j,hj,e,U,u,v⟩ | ⟨j,hj,e,k,hk,t,v⟩,l⟩
    · exact .inl ⟨j,hj,e,(prev j hj e).mp ⟨U,u,s,v,l⟩⟩
    · exact .inr ⟨j,hj,e,k,hk,t,valSub l v⟩
  · rintro (⟨j,hj,e,w⟩ | ⟨j,hj,e,k,hk,t,v⟩)
    · obtain ⟨U,u,s,hs,l⟩ := (prev j hj e).mpr w
      exact ⟨s,((ev.2 j hj U u s).mp hs).1,.inl ⟨j,hj,e,U,u,hs⟩,l⟩
    · obtain ⟨s,hs,l,r⟩ := digitPrefix H ho hx hj v
      exact ⟨s,(hA s).mpr hs,.inr ⟨j,hj,e,k,hk,t,r⟩,l⟩

end

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

private theorem readCorrect (hc : Valid E o c) (hA : ∀ t, E t A ↔ Word E o a t)
    (ev : OpenEval E o A c f) (hx : finiteSeq E a o x) {b : M} (t : Checks E o c x b)
    (dec : ∀ i, E i o → ∃ s, E s A ∧ Decision E o A c f i s ∧ incl E s x) :
    ∀ i, E i c.nodes → (Reads E f i x ↔ graphValue E b i o) := by
  let p : Form (Option (Fin 4)) :=
    ((Core.exist (Core.eval (s2 0) v1 v0 ⊓
      Core.bex v0 (Core.subset v0 (s3 1)))).iff (Core.eval (some 2) v0 (some 3))).not
  obtain ⟨D,hD⟩ := cut H c.nodes (fun i => ¬ (Reads E f i x ↔ graphValue E b i o))
    p ![f,x,b,o] (by
      intro i
      simp only [p,sat_not,sat_iff,sat_ex,sat_inf,sat_eval,sat_bex,subReal,Option.elim,Reads,Inside]
      rfl)
  intro i hi
  by_contra fail
  obtain ⟨j,hj,minimal⟩ := hc.2.2 D (fun k hk => ((hD k).mp hk).1)
    ⟨i,(hD i).mpr ⟨hi,fail⟩⟩
  obtain ⟨m,bad⟩ := (hD j).mp hj
  have prev (k) (hk : E k c.nodes) (e : graphValue E c.edges k j) :
      Reads E f k x ↔ graphValue E b k o := by
    by_contra h
    exact minimal k ((hD k).mpr ⟨hk,h⟩) e
  apply bad
  rw [readIff H ho hA ev m hx (dec j (hc.2.1 j m)), rawIff H ho hA ev hx prev]
  rcases t.2 j m with ⟨k,v⟩ | ⟨k,v⟩
  · exact iff_of_true k v
  · refine iff_of_false k fun w => ?_
    have e := (t.1.1.2 j m).unique v w
    have l := hc.2.1 c.root hc.1
    exact ((omegaOrder E H o ho).2 c.root l).2.1 (e.symm ▸ l)
end

theorem approximationAt [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (a : M) (hc : Valid E o c)
    (hA : ∀ t, E t A ↔ Word E o a t) (ev : OpenEval E o A c f)
    {U : M} (u : graphValue E f c.root U) :
    OpenTable E o a U ∧ ∃ g, Cover E o a .meager g ∧
      ∀ x, finiteSeq E a o x → ¬ Covered E o .meager g x →
        (Holds E o c x ↔ Inside E U x) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨g,hg,d⟩ := decisionGraph Z o A c f
  have table : OpenTable E o a U :=
    fun s hs => (hA s).mp ((ev.2 _ hc.1 U u s).mp hs).1
  refine ⟨table,g,⟨hg,fun i _ V v => denseDecisions hA (d i V v)⟩,?_⟩
  intro x hx avoid
  have dec (i) (hi : E i o) : ∃ s, E s A ∧ Decision E o A c f i s ∧ incl E s x := by
    obtain ⟨V,v⟩ := (hg.1.1 i).mp hi
    have l : Inside E V x := by
      by_contra h
      exact avoid ⟨i,hi,V,v,h⟩
    obtain ⟨s,hs,e⟩ := l
    exact ⟨s,((d i V v s).mp hs).1,((d i V v s).mp hs).2,e⟩
  have read (b) (h : Assignment E o c x b) : Reads E f c.root x ↔ graphValue E b c.root o :=
    readCorrect Z ho hc hA ev hx ((checksIff Z o c x b).mp h) dec _ hc.1
  constructor
  · rintro ⟨b,h,v⟩
    obtain ⟨V,w,p⟩ := (read b h).mpr v
    rwa [(ev.1.1.2 c.root hc.1).unique u w]
  · intro p
    obtain ⟨b,h,_⟩ := recursion E H o ho c hc x
    exact ⟨b,h,(read b h).mp ⟨U,u,p⟩⟩

/-- The model constructs a single sequence of dense open sets, one for
each row. Away from their exceptional set the circuit agrees with an open
table. All recursion, separation and replacement use internal formulas. -/
theorem openApproximation [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (a : M) (hc : Valid E o c) :
    ∃ U, OpenTable E o a U ∧ ∃ g, Cover E o a .meager g ∧
      ∀ x, finiteSeq E a o x → ¬ Covered E o .meager g x →
        (Holds E o c x ↔ Inside E U x) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨A,hA,_⟩ := (finiteSequences E Z o ho a).1
  change ∀ s, E s A ↔ Word E o a s at hA
  obtain ⟨f,ev⟩ := openEvalExists Z o A hc
  obtain ⟨U,u⟩ := (ev.1.1.1 _).mp hc.1
  exact ⟨U,approximationAt H ho a hc hA ev u⟩

theorem regularity [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hc : Valid E o c) :
    ¬ Small E o a .meager c ↔ Positive E o a .meager c := by
  refine ⟨?_,positiveNotSmall H ho ha c⟩
  intro notSmall
  obtain ⟨U,t,g,hg,e⟩ := openApproximation H ho a hc
  have ne : ∃ s, E s U := by
    by_contra empty
    apply notSmall
    refine ⟨g,hg,?_⟩
    intro x hx v
    by_contra avoid
    obtain ⟨s,hs,_⟩ := (e x hx avoid).mp v
    exact empty ⟨s,hs⟩
  obtain ⟨s,hs⟩ := ne
  exact ⟨s,t s hs,g,hg,fun x hx l r => (e x hx r).mpr ⟨s,hs,l⟩⟩

theorem smallIffEmpty [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hc : Valid E o c)
    (hA : ∀ t, E t A ↔ Word E o a t) (ev : OpenEval E o A c f)
    {U : M} (u : graphValue E f c.root U) :
    Small E o a .meager c ↔ voidSet E U := by
  obtain ⟨t,g,hg,e⟩ := approximationAt H ho a hc hA ev u
  constructor
  · intro h s hs
    exact positiveNotSmall H ho ha c
      ⟨s,t s hs,g,hg,fun x hx l r => (e x hx r).mpr ⟨s,hs,l⟩⟩ h
  · intro empty
    refine ⟨g,hg,?_⟩
    intro x hx w
    by_contra r
    obtain ⟨s,hs,_⟩ := (e x hx r).mp w
    exact empty s hs

private theorem rawAbsolute (d : Down E S) (w : S) (b : Code S) (r j s : S) :
    Raw (sub E S) w b r j s ↔ Raw E w.val (liftCode b) r.val j.val s.val := by
  apply or_congr
  · constructor
    · rintro ⟨i,hi,v,U,u,t⟩
      exact ⟨i.val,hi,(valueIff d b.edges i j).mp v,U.val,(valueIff d r i U).mp u,t⟩
    · rintro ⟨i,hi,v,U,u,t⟩
      let l : S := ⟨i,d _ _ hi b.nodes.property⟩
      let V : S := ⟨U,(valueMem d (f := r) u).2⟩
      exact ⟨l,hi,(valueIff d b.edges l j).mpr v,V,(valueIff d r l V).mpr u,t⟩
  · constructor
    · rintro ⟨i,hi,v,k,hk,u,t⟩
      exact ⟨i.val,hi,(valueIff d b.indices j i).mp v,k.val,hk,
        (valueIff d b.digits j k).mp u,(valueIff d s i k).mp t⟩
    · rintro ⟨i,hi,v,k,hk,u,t⟩
      let l : S := ⟨i,d _ _ hi w.property⟩
      let m : S := ⟨k,d _ _ hk w.property⟩
      exact ⟨l,hi,(valueIff d b.indices j l).mpr v,m,hk,
        (valueIff d b.digits j m).mpr u,(valueIff d s l m).mpr t⟩

private theorem outputAbsolute (d : Down E S) (w D : S) (b : Code S) (r j s : S) :
    Output (sub E S) w D b r j s ↔ Output E w.val D.val (liftCode b) r.val j.val s.val := by
  refine or_congr (and_congr Iff.rfl (rawAbsolute d w b r j s)) (and_congr Iff.rfl ?_)
  unfold Miss
  apply not_congr
  constructor
  · rintro ⟨t,ht,v,l⟩
    exact ⟨t.val,ht,(rawAbsolute d w b r j t).mp v,
      l.imp (inclIff d t s).mp (inclIff d s t).mp⟩
  · rintro ⟨t,ht,v,l⟩
    let u : S := ⟨t,d _ _ ht D.property⟩
    exact ⟨u,ht,(rawAbsolute d w b r j u).mpr v,
      l.imp (inclIff d u s).mpr (inclIff d s u).mpr⟩

theorem openEvalUp (d : Down E S) {w D r : S} {b : Code S}
    (ev : OpenEval (sub E S) w D b r) :
    OpenEval E w.val D.val (liftCode b) r.val := by
  refine ⟨(graphIff d r b.nodes).mp ev.1,?_⟩
  intro i hi U u s
  let j : S := ⟨i,d _ _ hi b.nodes.property⟩
  let V : S := ⟨U,(valueMem d (f := r) u).2⟩
  have e := ev.2 j hi V ((valueIff d r j V).mpr u)
  constructor
  · intro hs
    let t : S := ⟨s,d _ _ hs V.property⟩
    obtain ⟨l,k⟩ := (e t).mp hs
    exact ⟨l,(outputAbsolute d w D b r j t).mp k⟩
  · rintro ⟨hs,k⟩
    let t : S := ⟨s,d _ _ hs D.property⟩
    exact (e t).mpr ⟨hs,(outputAbsolute d w D b r j t).mpr k⟩

theorem smallAbsolute [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {w a : S}
    (ho : leastInductive (sub E S) w) (ha : Two (sub E S) a)
    {b : Code S} (hc : Valid (sub E S) w b) :
    Small (sub E S) w a .meager b ↔ Small E w.val a.val .meager (liftCode b) := by
  let _ : Nonempty S := ⟨w⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ p => H σ (Set.mem_insert_of_mem _ p)
  have W : modelsZF (sub E S) := fun σ p => I σ (Set.mem_insert_of_mem _ p)
  obtain ⟨D,hD,_⟩ := (finiteSequences _ W w ho a).1
  change ∀ s, sub E S s D ↔ Word (sub E S) w a s at hD
  have hD' (s) : E s D.val ↔ Word E w.val a.val s := by
    constructor
    · intro hs
      let t : S := ⟨s,d _ _ hs D.property⟩
      exact (wordIff d w a t).mp ((hD t).mp hs)
    · intro hs
      let t : S := ⟨s,wordMem Z d W ho (a := a) hs⟩
      exact (hD t).mpr ((wordIff d w a t).mpr hs)
  obtain ⟨r,ev⟩ := openEvalExists W w D hc
  obtain ⟨U,u⟩ := (ev.1.1.1 _).mp hc.1
  have ha' : Two E a.val := by
    obtain ⟨z,hz,l,p,q⟩ := ha
    exact ⟨z.val,voidUp d hz,l.val,nextUp d p,nextUp d q⟩
  have hc' := (interpretation E H S hS w ho b).1.mp hc
  rw [smallIffEmpty I ho ha hc hD ev u,
    smallIffEmpty H (outerOmega Z d W ho) ha' hc' hD' (openEvalUp d ev)
      ((valueIff d r b.root U).mp u)]
  exact ⟨voidUp d,fun h t => h t.val⟩

end Category

namespace Search
open Category
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {o a x y n m i k A R D : M}

def Tail (F : M → M → Prop) (o a x k y : M) :=
  Word F o a y ∧ incl F y x ∧ ∃ b, graphValue F y k b

def Eventually (F : M → M → Prop) (o a x : M) (P : M → Prop) :=
  ∃ k, F k o ∧ ∀ y, Tail F o a x k y → P y

def Often (F : M → M → Prop) (o a x : M) (P : M → Prop) :=
  ∀ k, F k o → ∃ y, Tail F o a x k y ∧ P y

def StepTest (F : M → M → Prop) (o a D x y : M) :=
  incl F x y ∧ ∃ n, F n o ∧ finiteSeq F a n x ∧
    (∃ b, graphValue F y n b) ∧ ∀ i, F i n → graphValue F D i y

def Tree (F : M → M → Prop) (o a D A R : M) :=
  (∀ x, F x A ↔ Word F o a x) ∧ ∀ y x, graphValue F R y x ↔
    F y A ∧ F x A ∧ StepTest F o a D x y

theorem treeExists [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
    (a D : M) : ∃ A R, Tree E o a D A R := by
  obtain ⟨A,hA,_⟩ := (finiteSequences E H o ho a).1
  let p : BinaryForm (Fin 3) := Core.subset v0 v1 ⊓
    Core.bex (s2 0) (seqForm (s3 1) v0 v1 ⊓
      (Core.exist (Core.eval v3 v1 v0) ⊓
        Core.ball v0 (Core.eval (s4 2) v0 v3)))
  obtain ⟨R,_,hR⟩ := relationOf H A A (fun y x => StepTest E o a D x y) p ![o,a,D] (by
    intro y x
    simp only [instanceRel,p,sat_inf,subReal,sat_bex,seqSpec,sat_ex,sat_eval,
      Core.ball,sat_all,sat_imp,memClause,Option.elim,StepTest]
    rfl)
  exact ⟨A,R,hA,hR⟩

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem tailDown (h : Tail E o a x k y) (e : E i k ∨ i = k) : Tail E o a x i y := by
  obtain ⟨⟨n,hn,v⟩,l,t⟩ := h
  have r := (v.1.1.1 k).mpr t
  refine ⟨⟨n,hn,v⟩,l,(v.1.1.1 i).mp ?_⟩
  rcases e with u|rfl
  · exact ((omegaOrder E H o ho).2 n hn).1 k r i u
  · exact r

theorem evAnd {P Q : M → Prop} (p : Eventually E o a x P) (q : Eventually E o a x Q) :
    Eventually E o a x (fun y => P y ∧ Q y) := by
  obtain ⟨n,hn,v⟩ := p
  obtain ⟨m,hm,w⟩ := q
  obtain ⟨k,hk,e,t⟩ := commonBound H ho hn hm
  exact ⟨k,hk,fun y h => ⟨v y (tailDown H ho h e),w y (tailDown H ho h t)⟩⟩

theorem tailExists (hx : finiteSeq E a o x) (hk : E k o) :
    ∃ y, Tail E o a x k y := by
  obtain ⟨b,v⟩ := (hx.1.1.1 k).mp hk
  obtain ⟨s,hs,l,t⟩ := digitPrefix H ho hx hk v
  exact ⟨s,hs,l,b,t⟩

theorem prefixInside (hx : finiteSeq E a o x) (h : Tail E o a x k y)
    {s : M} (hs : finiteSeq E a k s) (l : incl E s x) : incl E s y := by
  rcases comparablePrefixes H ho (s := s) (t := y)
    ⟨k,(hx.1.1.1 k).mpr (by obtain ⟨b,v⟩ := h.2.2; exact ⟨b,valSub h.2.1 v⟩),hs⟩ h.1 hx l h.2.1 with e|e
  · exact e
  obtain ⟨b,v⟩ := h.2.2
  have u := (hs.1.1.1 k).mpr ⟨b,valSub e v⟩
  exact (((omegaOrder E H o ho).2 k ((hx.1.1.1 k).mpr ⟨b,valSub h.2.1 v⟩)).2.1 u).elim

private theorem boundRows (P : ∀ i, E i o → Eventually E o a x (graphValue E D i)) :
    ∀ n, E n o → Eventually E o a x (fun y => ∀ i, E i n → graphValue E D i y) := by
  obtain ⟨B,hB,_⟩ := (finiteSequences E H o ho a).1
  let p : Form (Option (Fin 4)) := Core.bex (some 0) (Core.ball (s2 1)
    ((Core.subset v0 (s3 2) ⊓ Core.exist (Core.eval v1 v2 v0)).imp
      (Core.ball v2 (Core.eval (s4 3) v0 v1))))
  refine indBy H ho (fun n => Eventually E o a x (fun y => ∀ i, E i n → graphValue E D i y))
    p ![o,B,x,D] ?_ ?_ ?_
  · intro n
    simp only [p,sat_bex,Core.ball,sat_all,sat_imp,sat_inf,subReal,sat_ex,sat_eval,
      memClause,Option.elim,Eventually,Tail]
    change (∃ k, E k o ∧ ∀ y, E y B → (incl E y x ∧ ∃ b, graphValue E y k b) →
      ∀ i, E i n → graphValue E D i y) ↔ _
    simp only [hB,Word,and_imp]
  · intro z hz
    obtain ⟨k,hk,_⟩ := ho.1.1
    exact ⟨k,hk,fun _ _ i hi => (hz i hi).elim⟩
  · intro i j hi s ih
    obtain ⟨k,hk,t⟩ := evAnd H ho ih (P i hi)
    refine ⟨k,hk,fun y v l hl => ?_⟩
    rcases (s l).mp hl with h|rfl
    · exact (t y v).1 l h
    · exact (t y v).2

theorem notMinimal (tree : Tree E o a D A R) (hx : finiteSeq E a o x)
    (P : ∀ i, E i o → Eventually E o a x (graphValue E D i)) :
    ¬ minimalProperty E A R := by
  intro wf
  obtain ⟨B,hB⟩ := cut H A (fun y => incl E y x) (k := 1) (Core.subset v0 (some 0)) ![x]
    (fun y => subReal (fun i : Option (Fin 1) => i.elim y ![x]) v0 (some 0))
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨s,hs,l,_⟩ := tailExists H ho hx hz
  obtain ⟨u,hu,m⟩ := wf B (fun y h => ((hB y).mp h).1)
    ⟨s,(hB s).mpr ⟨(tree.1 s).mpr hs,l⟩⟩
  obtain ⟨t,e⟩ := (hB u).mp hu
  obtain ⟨n,hn,v⟩ := (tree.1 u).mp t
  obtain ⟨k,hk,q⟩ := boundRows H ho P n hn
  obtain ⟨j,hj,r,w⟩ := commonBound H ho hn hk
  obtain ⟨y,hy⟩ := tailExists H ho hx hj
  have b := (tree.1 y).mpr hy.1
  have d := tailDown H ho hy r
  exact m y ((hB y).mpr ⟨b,hy.2.1⟩) ((tree.2 y u).mpr
    ⟨b,t,prefixInside H ho hx d v e,n,hn,v,d.2.2,q y (tailDown H ho hy w)⟩)
end

theorem pathLimit [Nonempty M] (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (tree : Tree E o a D A R) (bad : ¬ minimalProperty E A R) :
    ∃ x, finiteSeq E a o x ∧ ∀ i, E i o → Often E o a x (graphValue E D i) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨p,u,hu,hp,t⟩ := not_not.mp (mt (AbsoluteTree.criterion E H A R).mpr bad)
  have eq : u = o := extSet Z fun i => ⟨hu.2 o ho.1 i,ho.2 u hu.1 i⟩
  subst u
  obtain ⟨z,_,hz⟩ := ho.1.1
  have chain : Chain E o a z z p := by
    refine ⟨hp,?_⟩
    intro i hi
    obtain ⟨j,hj,s,x,hx,y,hy,v,w,r⟩ := t i hi
    obtain ⟨l,n,hn,e,k,_⟩ := ((tree.2 y x).mp r).2.2
    have trivial (i) : Meets E z i y := fun _ ⟨q,hq,_⟩ => (hz q hq).elim
    exact ⟨j,hj,s,x,(tree.1 x).mp hx,y,(tree.1 y).mp hy,v,w,l,n,hn,e,k,
      fun i _ => ⟨trivial i,trivial i⟩⟩
  obtain ⟨B,hB,w,l,c⟩ := chainRange Z ho chain
  obtain ⟨x,hx,e⟩ := wordUnion Z ho w l (by
    intro i hi
    obtain ⟨y,hy,k,_⟩ := c i hi
    exact ⟨y,hy,k⟩)
  refine ⟨x,hx,?_⟩
  intro i hi k hk
  obtain ⟨m,hm,h,r⟩ := commonBound Z ho hi hk
  obtain ⟨y,hy,v,_⟩ := c m hm
  have d : Tail E o a x m y := ⟨w y hy,e y hy,v⟩
  obtain ⟨j,g⟩ := (hB y).mp hy
  have hj := (hp.1.1 j).mpr ⟨y,g⟩
  obtain ⟨_,_,_,b,_,u,_,q,s,f⟩ := t j hj
  have eq := (hp.1.2 j hj).unique q g
  subst b
  obtain ⟨a',n,_,hn,_,test⟩ := ((tree.2 u y).mp f).2.2
  have uB := (hB u).mpr ⟨_,s⟩
  obtain ⟨b,vb⟩ := (tailDown Z ho d r).2.2
  exact ⟨u,⟨w u uB,e u uB,b,valSub a' vb⟩,test i ((hn.1.1.1 i).mpr (tailDown Z ho d h).2.2)⟩

private theorem stepIff (d : Down E S) (o a D x y : S) :
    StepTest (sub E S) o a D x y ↔ StepTest E o.val a.val D.val x.val y.val := by
  refine and_congr (inclIff d x y) ?_
  constructor
  · rintro ⟨n,hn,h,b,t⟩
    obtain ⟨z,v⟩ := b
    refine ⟨n.val,hn,(finiteIff d a n x).mp h,⟨z.val,(valueIff d y n z).mp v⟩,?_⟩
    intro i hi
    let j : S := ⟨i,d _ _ hi n.property⟩
    exact (valueIff d D j y).mp (t j hi)
  · rintro ⟨n,hn,h,⟨z,v⟩,t⟩
    let m : S := ⟨n,d _ _ hn o.property⟩
    let u : S := ⟨z,(valueMem d (f := y) v).2⟩
    exact ⟨m,hn,(finiteIff d a m x).mpr h,⟨u,(valueIff d y m u).mpr v⟩,
      fun i hi => (valueIff d D i y).mpr (t i.val hi)⟩

theorem treeUp [Nonempty M] [Nonempty S] (Z : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {o a D A R : S} (ho : leastInductive (sub E S) o)
    (tree : Tree (sub E S) o a D A R) : Tree E o.val a.val D.val A.val R.val := by
  constructor
  · intro x
    constructor
    · intro h
      let t : S := ⟨x,d _ _ h A.property⟩
      exact (wordIff d o a t).mp ((tree.1 t).mp h)
    · intro h
      let t : S := ⟨x,wordMem Z d W ho (a := a) h⟩
      exact (tree.1 t).mpr ((wordIff d o a t).mpr h)
  · intro y x
    constructor
    · intro h
      obtain ⟨hy,hx⟩ := valueMem d (f := R) h
      let b : S := ⟨x,hx⟩
      let c : S := ⟨y,hy⟩
      obtain ⟨r,s,t⟩ := (tree.2 c b).mp ((valueIff d R c b).mpr h)
      exact ⟨r,s,(stepIff d o a D b c).mp t⟩
    · rintro ⟨hy,hx,t⟩
      let b : S := ⟨x,d _ _ hx A.property⟩
      let c : S := ⟨y,d _ _ hy A.property⟩
      exact (valueIff d R c b).mp ((tree.2 c b).mpr ⟨hy,hx,(stepIff d o a D b c).mpr t⟩)

theorem reflectTests [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a D : S} (ho : leastInductive (sub E S) o)
    (hx : finiteSeq E a.val o.val x)
    (P : ∀ i, E i o.val → Eventually E o.val a.val x (graphValue E D.val i)) :
    ∃ y, finiteSeq (sub E S) a o y ∧ ∀ i, sub E S i o →
      Often (sub E S) o a y (graphValue (sub E S) D i) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have W : modelsZF (sub E S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  obtain ⟨A,R,t⟩ := treeExists W ho a D
  exact pathLimit I ho t (mt (AbsoluteTree.absolute E H S hS A R).1.mp
    (notMinimal Z (outerOmega Z d W ho) (treeUp Z d W ho t) hx P))

def Triple (F : M → M → Prop) (i j k p : M) :=
  ∃ q, kuratowski F j k q ∧ kuratowski F i q p

def Alphabet (F : M → M → Prop) (a b L : M) :=
  ∀ p, F p L ↔ ∃ i, F i a ∧ ∃ j, F j b ∧ ∃ k, F k b ∧ Triple F i j k p

def Pack (F : M → M → Prop) (n w x f g : M) :=
  ∀ i, F i n → ∃ p, graphValue F w i p ∧ ∃ j, graphValue F x i j ∧
    ∃ k, graphValue F f i k ∧ ∃ l, graphValue F g i l ∧ Triple F j k l p

def Bundle (F : M → M → Prop) (a b L n w x f g : M) :=
  finiteSeq F L n w ∧ finiteSeq F a n x ∧ finiteSeq F b n f ∧ finiteSeq F b n g ∧
    Pack F n w x f g

section
variable [Nonempty M] (H : modelsZF E)
include H

theorem tripleUnique {i j k p u v w : M} (h : Triple E i j k p) (e : Triple E u v w p) :
    i = u ∧ j = v ∧ k = w := by
  obtain ⟨q,t,r⟩ := h
  obtain ⟨s,l,m⟩ := e
  obtain ⟨a,b⟩ := (pairEquality E H _ _ _ _ _ _ r m).mp rfl
  exact ⟨a,(pairEquality E H _ _ _ _ _ _ t l).mp b⟩

theorem tripleExists (i j k : M) : ∃! p, Triple E i j k p := by
  obtain ⟨q,t,_⟩ := pairExists E H j k
  obtain ⟨p,r,_⟩ := pairExists E H i q
  refine ⟨p,⟨q,t,r⟩,?_⟩
  rintro u ⟨s,l,m⟩
  have e := (pairExists E H _ _).unique l t
  subst s
  exact (pairExists E H _ _).unique m r

theorem alphabetExists (a b : M) : ∃ L, Alphabet E a b L := by
  obtain ⟨B,hB,_⟩ := existsProduct E H b b
  obtain ⟨L,hL,_⟩ := existsProduct E H a B
  refine ⟨L,?_⟩
  intro p
  rw [hL]
  constructor
  · rintro ⟨i,hi,q,hq,t⟩
    obtain ⟨j,hj,k,hk,u⟩ := (hB q).mp hq
    exact ⟨i,hi,j,hj,k,hk,q,u,t⟩
  · rintro ⟨i,hi,j,hj,k,hk,q,u,t⟩
    exact ⟨i,hi,q,(hB q).mpr ⟨j,hj,k,hk,u⟩,t⟩
end

variable {b L w f g : M} {α : Type}

private def tripleF (i j k p : α) : Form α :=
  Core.exist (Core.pair (some j) (some k) v0 ⊓ Core.pair (some i) v0 (some p))

private def packF (n w x f g : α) : Form α :=
  Core.ball n (Core.exist (Core.eval (s2 w) v1 v0 ⊓
    Core.exist (Core.eval (s3 x) v2 v0 ⊓
      Core.exist (Core.eval (s4 f) v3 v0 ⊓
        Core.exist (Core.eval (s5 g) v4 v0 ⊓ tripleF v2 v1 v0 v3)))))

section
variable [Nonempty M]

private theorem tripleReal (v : α → M) (i j k p : α) :
    Core.satisfies E (tripleF i j k p) v ↔ Triple E (v i) (v j) (v k) (v p) := by
  simp only [tripleF,sat_ex,sat_inf,sat_pair,Option.elim,Triple]

private theorem packReal (v : α → M) (n w x f g : α) :
    Core.satisfies E (packF n w x f g) v ↔ Pack E (v n) (v w) (v x) (v f) (v g) := by
  simp only [packF,Core.ball,sat_all,sat_imp,memClause,sat_ex,sat_inf,sat_eval,
    tripleReal,Option.elim,Pack]

variable (H : modelsZF E)
include H

theorem packExists (hL : Alphabet E a b L) (hx : finiteSeq E a n x)
    (hf : finiteSeq E b n f) (hg : finiteSeq E b n g) :
    ∃ w, Bundle E a b L n w x f g := by
  let P := fun i p => ∃ j, graphValue E x i j ∧ ∃ k, graphValue E f i k ∧
    ∃ l, graphValue E g i l ∧ Triple E j k l p
  let q : BinaryForm (Fin 3) :=
    Core.exist (Core.eval (s3 0) v2 v0 ⊓ Core.exist (Core.eval (s4 1) v3 v0 ⊓
      Core.exist (Core.eval (s5 2) v4 v0 ⊓ tripleF v2 v1 v0 v3)))
  have real (i p) : instanceRel E q ![x,f,g] i p ↔ P i p := by
    simp only [instanceRel,q,sat_ex,sat_inf,sat_eval,tripleReal,Option.elim,P]
    rfl
  have tot (i) (hi : E i n) : ∃! p, instanceRel E q ![x,f,g] i p := by
    obtain ⟨j,hj,u⟩ := hx.1.1.2 i hi
    obtain ⟨k,hk,v⟩ := hf.1.1.2 i hi
    obtain ⟨l,hl,t⟩ := hg.1.1.2 i hi
    obtain ⟨p,hp,r⟩ := tripleExists H j k l
    simp only [real]
    refine ⟨p,⟨j,hj,k,hk,l,hl,hp⟩,?_⟩
    rintro z ⟨j',e,k',d,l',m,p'⟩
    rw [u _ e,v _ d,t _ m] at p'
    exact r z p'
  obtain ⟨w,⟨hw,v⟩,_⟩ := exactGraph E H q ![x,f,g] n tot
  simp only [real] at v
  refine ⟨w,⟨hw,?_⟩,hx,hf,hg,?_⟩
  · intro i p hp
    obtain ⟨_,j,hj,k,hk,l,hl,u⟩ := (v i p).mp hp
    exact (hL p).mpr ⟨j,hx.2 _ _ hj,k,hf.2 _ _ hk,l,hg.2 _ _ hl,u⟩
  · intro i hi
    obtain ⟨p,hp⟩ := (hw.1.1 i).mp hi
    exact ⟨p,hp,((v i p).mp hp).2⟩

private def Column (F : M → M → Prop) (w : M) (d : Fin 3) (i y : M) :=
  ∃ p, graphValue F w i p ∧ ∃ j k l, Triple F j k l p ∧ y = ![j,k,l] d

private theorem columnExists (hw : finiteSeq E L n w) (hL : Alphabet E a b L) (d : Fin 3) :
    ∃ r, graphOn E r n ∧ ∀ i y, graphValue E r i y ↔ E i n ∧ Column E w d i y := by
  let q : BinaryForm (Fin 1) := Core.exist (Core.eval (s3 0) v2 v0 ⊓
    Core.exist (Core.exist (Core.exist (tripleF v2 v1 v0 v3 ⊓ Core.eq v4 (![v2,v1,v0] d)))))
  have real (i y) : instanceRel E q ![w] i y ↔ Column E w d i y := by
    fin_cases d <;> simp only [instanceRel,q,sat_ex,sat_inf,sat_eval,sat_eq,tripleReal,Option.elim,Column]
      <;> rfl
  have tot (i) (hi : E i n) : ∃! y, instanceRel E q ![w] i y := by
    obtain ⟨p,hp,u⟩ := hw.1.1.2 i hi
    obtain ⟨j,_,k,_,l,_,v⟩ := (hL p).mp (hw.2 i p hp)
    simp only [real]
    refine ⟨![j,k,l] d,⟨p,hp,j,k,l,v,rfl⟩,?_⟩
    rintro y ⟨r,e,j',k',l',t,rfl⟩
    rw [u r e] at t
    obtain ⟨rfl,rfl,rfl⟩ := tripleUnique H t v
    rfl
  obtain ⟨r,h,_⟩ := exactGraph E H q ![w] n tot
  exact ⟨r,h.1,fun i y => (h.2 i y).trans (and_congr Iff.rfl (real i y))⟩

theorem unpack (hL : Alphabet E a b L) (hw : finiteSeq E L n w) :
    ∃ x f g, Bundle E a b L n w x f g := by
  obtain ⟨x,hx,v⟩ := columnExists H hw hL 0
  obtain ⟨f,hf,u⟩ := columnExists H hw hL 1
  obtain ⟨g,hg,r⟩ := columnExists H hw hL 2
  have all (i) (hi : E i n) : ∃ p, graphValue E w i p ∧ ∃ j, graphValue E x i j ∧
      E j a ∧ ∃ k, graphValue E f i k ∧ E k b ∧
        ∃ l, graphValue E g i l ∧ E l b ∧ Triple E j k l p := by
    obtain ⟨p,hp⟩ := (hw.1.1.1 i).mp hi
    obtain ⟨j,hj,k,hk,l,hl,t⟩ := (hL p).mp (hw.2 i p hp)
    exact ⟨p,hp,j,(v i j).mpr ⟨hi,p,hp,j,k,l,t,rfl⟩,hj,
      k,(u i k).mpr ⟨hi,p,hp,j,k,l,t,rfl⟩,hk,l,(r i l).mpr ⟨hi,p,hp,j,k,l,t,rfl⟩,hl,t⟩
  refine ⟨x,f,g,hw,⟨hx,?_⟩,⟨hf,?_⟩,⟨hg,?_⟩,?_⟩
  · intro i y e
    have hi := ((v i y).mp e).1
    obtain ⟨_,_,j,hj,t,_⟩ := all i hi
    rwa [(hx.1.2 i hi).unique e hj]
  · intro i y e
    have hi := ((u i y).mp e).1
    obtain ⟨_,_,_,_,_,k,hk,t,_⟩ := all i hi
    rwa [(hf.1.2 i hi).unique e hk]
  · intro i y e
    have hi := ((r i y).mp e).1
    obtain ⟨_,_,_,_,_,_,_,_,l,hl,t,_⟩ := all i hi
    rwa [(hg.1.2 i hi).unique e hl]
  · intro i hi
    obtain ⟨p,hp,j,hj,_,k,hk,_,l,hl,_,t⟩ := all i hi
    exact ⟨p,hp,j,hj,k,hk,l,hl,t⟩
end

section
variable [Nonempty M] (H : modelsZF E)
include H

private theorem graphIncl {x y : M} (hx : graphOn E x n) (_hy : graphOn E y m)
    (h : ∀ i, E i n → ∃ v, graphValue E x i v ∧ graphValue E y i v) :
    incl E x y := by
  intro z hz
  obtain ⟨i,hi,u,t⟩ := hx.2 z hz
  obtain ⟨v,r,q⟩ := h i hi
  have eq := (hx.1.2 i hi).unique ⟨z,hz,t⟩ r
  subst u
  obtain ⟨z',hz',t'⟩ := q
  rwa [(pairExists E H _ _).unique t t']

theorem bundleIncl {v y r t : M} (p : Bundle E a b L n w x f g)
    (q : Bundle E a b L m v y r t) (l : incl E w v) :
    incl E x y ∧ incl E f r ∧ incl E g t := by
  have both (i) (hi : E i n) :
      (∃ z, graphValue E x i z ∧ graphValue E y i z) ∧
      (∃ z, graphValue E f i z ∧ graphValue E r i z) ∧
      (∃ z, graphValue E g i z ∧ graphValue E t i z) := by
    obtain ⟨u,vu,j,hj,k,hk,s,hs,d⟩ := p.2.2.2.2 i hi
    have hm := (q.1.1.1.1 i).mpr ⟨_,valSub l vu⟩
    obtain ⟨u',vu',j',hj',k',hk',s',hs',d'⟩ := q.2.2.2.2 i hm
    rw [(q.1.1.1.2 i hm).unique vu' (valSub l vu)] at d'
    obtain ⟨rfl,rfl,rfl⟩ := tripleUnique H d d'
    exact ⟨⟨_,hj,hj'⟩,⟨_,hk,hk'⟩,⟨_,hs,hs'⟩⟩
  exact ⟨graphIncl H p.2.1.1 q.2.1.1 (fun i h => (both i h).1),
    graphIncl H p.2.2.1.1 q.2.2.1.1 (fun i h => (both i h).2.1),
    graphIncl H p.2.2.2.1.1 q.2.2.2.1.1 (fun i h => (both i h).2.2)⟩
end

theorem tripleUp (d : Down E S) {i j k p : S} (h : Triple (sub E S) i j k p) :
    Triple E i.val j.val k.val p.val := by
  obtain ⟨q,r,t⟩ := h
  exact ⟨q.val,pairUp d r,pairUp d t⟩

theorem alphabetUp [Nonempty M] [Nonempty S] (Z : modelsZF E) (d : Down E S)
    (W : modelsZF (sub E S)) {a b L : S} (h : Alphabet (sub E S) a b L) :
    Alphabet E a.val b.val L.val := by
  intro p
  constructor
  · intro hp
    obtain ⟨i,hi,j,hj,k,hk,t⟩ := (h ⟨p,d _ _ hp L.property⟩).mp hp
    exact ⟨i.val,hi,j.val,hj,k.val,hk,tripleUp d t⟩
  · rintro ⟨i,hi,j,hj,k,hk,t⟩
    let u : S := ⟨i,d _ _ hi a.property⟩
    let v : S := ⟨j,d _ _ hj b.property⟩
    let w : S := ⟨k,d _ _ hk b.property⟩
    obtain ⟨q,r,_⟩ := tripleExists W u v w
    rw [(tripleExists Z i j k).unique t (tripleUp d r)]
    exact (h q).mpr ⟨u,hi,v,hj,w,hk,r⟩

theorem bundleUp (d : Down E S) {a b L n w x f g : S}
    (h : Bundle (sub E S) a b L n w x f g) :
    Bundle E a.val b.val L.val n.val w.val x.val f.val g.val := by
  obtain ⟨hw,hx,hf,hg,p⟩ := h
  refine ⟨(finiteIff d _ _ _).mp hw,(finiteIff d _ _ _).mp hx,
    (finiteIff d _ _ _).mp hf,(finiteIff d _ _ _).mp hg,?_⟩
  intro i hi
  let l : S := ⟨i,d _ _ hi n.property⟩
  obtain ⟨t,u,j,r,k,s,m,v,q⟩ := p l hi
  exact ⟨t.val,(valueIff d w l t).mp u,j.val,(valueIff d x l j).mp r,
    k.val,(valueIff d f l k).mp s,m.val,(valueIff d g l m).mp v,tripleUp d q⟩

def Row (F : M → M → Prop) (o : M) (c : Code M) (tag i x f : M) :=
  (i = c.root → graphValue F f i tag) ∧
  (F i c.nodes →
    let yes := Trigger F o c x f i ↔ ¬ F i c.neg
    (yes ∧ graphValue F f i o) ∨ (¬ yes ∧ graphValue F f i c.root))

structure Query (M : Type u) where
  first : Code M
  second : Code M
  left : M
  right : M
  avoid : M
  meet : M

def liftQ {S : Set M} (q : Query S) : Query M :=
  ⟨liftCode q.first,liftCode q.second,q.left.val,q.right.val,q.avoid.val,q.meet.val⟩

def Test (F : M → M → Prop) (o : M) (q : Query M) (i x f g : M) :=
  Row F o q.first q.left i x f ∧ Row F o q.second q.right i x g ∧
    ¬ Inside F q.avoid x ∧ Meets F q.meet i x

def Probe (F : M → M → Prop) (o a b L : M) (q : Query M) (i w : M) :=
  ∃ n, F n o ∧ ∃ x f g, Bundle F a b L n w x f g ∧ Test F o q i x f g

theorem triggerIff (d : Down E S) (o : S) (c : Code S) (x f i : S) :
    Trigger (sub E S) o c x f i ↔ Trigger E o.val (liftCode c) x.val f.val i.val := by
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨j,hj,e,v⟩
      exact ⟨j.val,hj,(valueIff d c.edges j i).mp e,(valueIff d f j o).mp v⟩
    · rintro ⟨j,hj,e,v⟩
      let k : S := ⟨j,d _ _ hj c.nodes.property⟩
      exact ⟨k,hj,(valueIff d c.edges k i).mpr e,(valueIff d f k o).mpr v⟩
  · constructor
    · rintro ⟨j,hj,e,k,hk,u,v⟩
      exact ⟨j.val,hj,(valueIff d c.indices i j).mp e,k.val,hk,
        (valueIff d c.digits i k).mp u,(valueIff d x j k).mp v⟩
    · rintro ⟨j,hj,e,k,hk,u,v⟩
      let r : S := ⟨j,d _ _ hj o.property⟩
      let s : S := ⟨k,d _ _ hk o.property⟩
      exact ⟨r,hj,(valueIff d c.indices i r).mpr e,s,hk,
        (valueIff d c.digits i s).mpr u,(valueIff d x r s).mpr v⟩

theorem rowIff (d : Down E S) (o : S) (c : Code S) (t i x f : S) :
    Row (sub E S) o c t i x f ↔ Row E o.val (liftCode c) t.val i.val x.val f.val := by
  simp only [Row,triggerIff d,← valueIff d,liftCode,Subtype.val_inj]

theorem testDown (d : Down E S) {o i x f g : S} {q : Query S}
    (h : Test E o.val (liftQ q) i.val x.val f.val g.val) :
    Test (sub E S) o q i x f g :=
  ⟨(rowIff d _ _ _ _ _ _).mpr h.1,(rowIff d _ _ _ _ _ _).mpr h.2.1,
    mt (insideIff d q.avoid x).mp h.2.2.1,fun U v => (insideIff d U x).mpr
      (h.2.2.2 U.val ((valueIff d q.meet i U).mp v))⟩

private def rowF (o N R r C I D tag i x f : α) : Form α :=
  let hit := Core.bex N (Core.eval (some R) v0 (some i) ⊓ Core.eval (some f) v0 (some o)) ⊔
    Core.bex o (Core.eval (some I) (some i) v0 ⊓
      Core.bex (some o) (Core.eval (s2 D) (s2 i) v0 ⊓ Core.eval (s2 x) v1 v0))
  let yes := hit.iff (Core.mem i C).not
  ((Core.eq i r).imp (Core.eval f i tag)) ⊓
    (Core.mem i N).imp ((yes ⊓ Core.eval f i o) ⊔ (yes.not ⊓ Core.eval f i r))

private def bundleF (a b L n w x f g : α) :=
  seqForm L n w ⊓ (seqForm a n x ⊓ (seqForm b n f ⊓ (seqForm b n g ⊓ packF n w x f g)))

private def probeF : BinaryForm (Fin 20) :=
  let p := fun i : Fin 20 => some (s5 i)
  Core.bex (s2 0) (Core.exist (Core.exist (Core.exist
    (bundleF (p 1) (p 2) (p 3) v3 v4 v2 v1 v0 ⊓
      (rowF (p 0) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 16) v5 v2 v1 ⊓
      (rowF (p 0) (p 10) (p 11) (p 12) (p 13) (p 14) (p 15) (p 17) v5 v2 v0 ⊓
      ((Core.bex (p 18) (Core.subset v0 v3)).not ⊓ meetForm (p 19) v5 v2)))))))

private def queryParams (o a b L : M) (q : Query M) : Fin 20 → M :=
  ![o,a,b,L,q.first.nodes,q.first.edges,q.first.root,q.first.neg,q.first.indices,q.first.digits,
    q.second.nodes,q.second.edges,q.second.root,q.second.neg,q.second.indices,q.second.digits,
    q.left,q.right,q.avoid,q.meet]

section
variable [Nonempty M]
private theorem rowReal (v : α → M) (o N R r C I D t i x f : α) :
    Core.satisfies E (rowF o N R r C I D t i x f) v ↔
      Row E (v o) ⟨v N,v R,v r,v C,v I,v D⟩ (v t) (v i) (v x) (v f) := by
  simp only [rowF,sat_inf,sat_imp,sat_eq,sat_eval,sat_or,sat_iff,sat_not,sat_bex,memClause,
    Option.elim,Row,Trigger]

private theorem bundleReal (v : α → M) (a b L n w x f g : α) :
    Core.satisfies E (bundleF a b L n w x f g) v ↔
      Bundle E (v a) (v b) (v L) (v n) (v w) (v x) (v f) (v g) := by
  simp only [bundleF,sat_inf,seqSpec,packReal,Bundle]

set_option maxHeartbeats 800000 in
private theorem probeReal (o a b L : M) (q : Query M) (i w : M) :
    instanceRel E probeF (queryParams o a b L q) i w ↔ Probe E o a b L q i w := by
  simp only [instanceRel,probeF,sat_bex,sat_ex,sat_inf,bundleReal,rowReal,sat_not,subReal,
    meetForm,sat_all,sat_imp,sat_eval,Option.elim,Probe,Test,Inside,Meets]
  rfl

theorem probeGraph (H : modelsZF E) (ho : leastInductive E o) (a b L : M) (q : Query M) :
    ∃ D, ∀ i, E i o → ∀ w, Word E o L w →
      (graphValue E D i w ↔ Probe E o a b L q i w) := by
  obtain ⟨A,hA,_⟩ := (finiteSequences E H o ho L).1
  obtain ⟨D,_,t⟩ := relationOf H o A _ probeF (queryParams o a b L q) (probeReal o a b L q)
  exact ⟨D,fun i hi w hw => (t i w).trans ((and_iff_right hi).trans
    (and_iff_right ((hA w).mpr hw)))⟩
end

/-- A statement is settled once a sufficiently long prefix has been read. -/
def Settled (F : M → M → Prop) (o : M) (P : M → Prop) :=
  ∃ k, F k o ∧ ∀ n, F n o → F k n → P n

def Part (F : M → M → Prop) (a n x y : M) :=
  finiteSeq F a n y ∧ incl F y x

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

private theorem settleAnd {P Q : M → Prop} (h : Settled E o P) (t : Settled E o Q) :
    Settled E o (fun n => P n ∧ Q n) := by
  obtain ⟨i,hi,p⟩ := h
  obtain ⟨j,hj,q⟩ := t
  obtain ⟨k,hk,e,r⟩ := commonBound H ho hi hj
  refine ⟨k,hk,?_⟩
  intro n hn l
  have sub := ((omegaOrder E H o ho).2 n hn).1 k l
  exact ⟨p n hn (e.elim (sub i) (fun eq => eq.symm ▸ l)),
    q n hn (r.elim (sub j) (fun eq => eq.symm ▸ l))⟩

omit H ho [Nonempty M] in
private theorem partVal {x' t : M} (hx : finiteSeq E a o x)
    (p : Part E a n x x') (hi : E i n) :
    graphValue E x' i t ↔ graphValue E x i t := by
  refine ⟨valSub p.2,?_⟩
  intro v
  obtain ⟨s,w⟩ := (p.1.1.1.1 i).mp hi
  have e := (hx.1.1.2 i ((hx.1.1.1 i).mpr ⟨_,v⟩)).unique v (valSub p.2 w)
  rwa [e]

private theorem settleInside (hx : finiteSeq E a o x) {U : M} (hU : OpenTable E o a U) :
    Settled E o (fun n => ∀ y, Part E a n x y → (Inside E U y ↔ Inside E U x)) := by
  by_cases h : Inside E U x
  · obtain ⟨s,e,l⟩ := h
    obtain ⟨k,hk,r⟩ := hU s e
    refine ⟨k,hk,?_⟩
    intro n hn u y p
    have t : Tail E o a x k y := ⟨⟨n,hn,p.1⟩,p.2,(p.1.1.1.1 k).mp u⟩
    exact iff_of_true ⟨s,e,prefixInside H ho hx t r l⟩ ⟨s,e,l⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,hz,fun _ _ _ _ p => iff_of_false (fun t => h (insideMono t p.2)) h⟩
end

def Tables (F : M → M → Prop) (o a : M) (q : Query M) :=
  OpenTable F o a q.avoid ∧ ∀ i, F i o → ∀ U, graphValue F q.meet i U →
    OpenTable F o a U ∧ ∀ V, graphValue F q.meet i V → V = U

theorem tablesUp (d : Down E S) {o a : S} {q : Query S}
    (t : Tables (sub E S) o a q) : Tables E o.val a.val (liftQ q) := by
  refine ⟨(tableIff d o a _).mp t.1,?_⟩
  intro i hi U v
  let j : S := ⟨i,d _ _ hi o.property⟩
  let u : S := ⟨U,(valueMem d (f := q.meet) v).2⟩
  obtain ⟨r,p⟩ := t.2 j hi u ((valueIff d q.meet j u).mpr v)
  refine ⟨(tableIff d _ _ _).mp r,?_⟩
  intro V w
  let l : S := ⟨V,(valueMem d (f := q.meet) w).2⟩
  exact congrArg Subtype.val (p l ((valueIff d q.meet j l).mpr w))

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

omit H [Nonempty M] in
private theorem settleTrigger (hx : finiteSeq E a o x) (hf : finiteSeq E b o f)
    (c : Code M) (i : M) :
    Settled E o (fun n => ∀ y r, Part E a n x y → Part E b n f r →
      (Trigger E o c y r i ↔ Trigger E o c x f i)) := by
  have mono {y r} (p : incl E y x) (q : incl E r f) :
      Trigger E o c y r i → Trigger E o c x f i := by
    rintro (⟨j,h,e,v⟩|⟨j,h,e,k,u,t,v⟩)
    · exact .inl ⟨j,h,e,valSub q v⟩
    · exact .inr ⟨j,h,e,k,u,t,valSub p v⟩
  by_cases t : Trigger E o c x f i
  · have z := t
    rcases t with ⟨j,h,e,v⟩|⟨j,h,e,k,u,l,v⟩
    · exact ⟨j,(hf.1.1.1 j).mpr ⟨o,v⟩,fun _ _ hj _ _ _ q =>
        iff_of_true (.inl ⟨j,h,e,(partVal hf q hj).mpr v⟩) z⟩
    · exact ⟨j,h,fun _ _ hj _ _ p _ =>
        iff_of_true (.inr ⟨j,h,e,k,u,l,(partVal hx p hj).mpr v⟩) z⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,hz,fun _ _ _ _ _ p q => iff_of_false (mt (mono p.2 q.2) t) t⟩

private theorem settleRow (hx : finiteSeq E a o x) (hf : finiteSeq E b o f)
    (c : Code M) (tag : M) (hi : E i o) :
    Settled E o (fun n => ∀ y r, Part E a n x y → Part E b n f r →
      (Row E o c tag i y r ↔ Row E o c tag i x f)) := by
  have h : Settled E o (fun n => E i n) := ⟨i,hi,fun _ _ l => l⟩
  obtain ⟨m,hm,k⟩ := settleAnd H ho h (settleTrigger ho hx hf c i)
  refine ⟨m,hm,?_⟩
  intro n hn l y r p q
  obtain ⟨e,w⟩ := k n hn l
  simp only [Row,w y r p q,partVal hf q e]

private theorem settleMeet (hx : finiteSeq E a o x) {q : Query M} (t : Tables E o a q)
    (hi : E i o) : Settled E o (fun n => ∀ y, Part E a n x y →
      (Meets E q.meet i y ↔ Meets E q.meet i x)) := by
  by_cases h : ∃ U, graphValue E q.meet i U
  · obtain ⟨U,v⟩ := h
    obtain ⟨u,p⟩ := t.2 i hi U v
    obtain ⟨k,hk,r⟩ := settleInside H ho hx u
    refine ⟨k,hk,?_⟩
    intro n hn l y s
    exact ⟨fun h V w => insideMono (h V w) s.2,fun h V w =>
      (p V w).symm ▸ (r n hn l y s).mpr (h U v)⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,hz,fun _ _ _ _ _ => iff_of_true (fun U v => (h ⟨U,v⟩).elim)
      (fun U v => (h ⟨U,v⟩).elim)⟩

theorem settleTest {q : Query M} (t : Tables E o a q) (p : Bundle E a b L o w x f g)
    (hi : E i o) : Settled E o (fun n => ∀ v y r s, Bundle E a b L n v y r s →
      incl E v w → (Test E o q i y r s ↔ Test E o q i x f g)) := by
  have hx := p.2.1
  obtain ⟨k,hk,u⟩ := settleAnd H ho
    (settleRow H ho hx p.2.2.1 q.first q.left hi)
    (settleAnd H ho (settleRow H ho hx p.2.2.2.1 q.second q.right hi)
      (settleAnd H ho (settleInside H ho hx t.1) (settleMeet H ho hx t hi)))
  refine ⟨k,hk,?_⟩
  intro n hn l v y r s h e
  obtain ⟨a',b',c'⟩ := bundleIncl H h p e
  have m : Part E a n x y := ⟨h.2.1,a'⟩
  obtain ⟨j,d,z,k'⟩ := u n hn l
  exact and_congr (j y r m ⟨h.2.2.1,b'⟩) (and_congr (d y s m ⟨h.2.2.2.1,c'⟩)
    (and_congr (not_congr (z y m)) (k' y m)))

theorem fromOften {q : Query M} (t : Tables E o a q) (hL : Alphabet E a b L)
    (hw : finiteSeq E L o w)
    (r : ∀ i, E i o → Often E o L w (Probe E o a b L q i)) :
    ∃ x f g, Bundle E a b L o w x f g ∧ ∀ i, E i o → Test E o q i x f g := by
  obtain ⟨x,f,g,h⟩ := unpack H hL hw
  refine ⟨x,f,g,h,?_⟩
  intro i hi
  obtain ⟨k,hk,l⟩ := settleTest H ho t h hi
  obtain ⟨v,⟨_,e,z⟩,n,hn,y,u,s,p,j⟩ := r i hi k hk
  exact (l n hn ((p.1.1.1.1 k).mpr z) v y u s p e).mp j
end

theorem reflectQuery [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a b L : S} {q : Query S}
    (ho : leastInductive (sub E S) o) (t : Tables (sub E S) o a q)
    (hL : Alphabet (sub E S) a b L) (p : Bundle E a.val b.val L.val o.val w x f g)
    (pass : ∀ i, E i o.val → Test E o.val (liftQ q) i x f g) :
    ∃ w x f g : S, Bundle (sub E S) a b L o w x f g ∧ ∀ i, sub E S i o → Test (sub E S) o q i x f g := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have W : modelsZF (sub E S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD⟩ := probeGraph W ho a b L q
  have ev (i) (hi : E i o.val) : Eventually E o.val L.val w (graphValue E D.val i) := by
    let j : S := ⟨i,d _ _ hi o.property⟩
    obtain ⟨k,hk,l⟩ := settleTest Z (outerOmega Z d W ho) (tablesUp d t) p hi
    refine ⟨k,hk,?_⟩
    rintro v ⟨hv,e,z⟩
    let u : S := ⟨v,wordMem Z d W ho (a := L) hv⟩
    have hu := (wordIff d o L u).mpr hv
    apply (valueIff d D j u).mp
    apply (hD j hi u hu).mpr
    obtain ⟨n,hn,s⟩ := hu
    obtain ⟨y,r,b',h⟩ := unpack W hL s
    have h' := bundleUp d h
    exact ⟨n,hn,y,r,b',h,testDown d ((l n.val hn ((h'.1.1.1.1 k).mpr z)
      v y.val r.val b'.val h' e).mpr (pass i hi))⟩
  obtain ⟨w',hw,r⟩ := reflectTests H hS ho p.1 ev
  refine ⟨w',fromOften W ho t hL hw ?_⟩
  intro i hi k hk
  obtain ⟨y,hy,h⟩ := r i hi k hk
  exact ⟨y,hy,(hD i hi y hy.1).mp h⟩

def Verdict (F : M → M → Prop) (o : M) (c : Code M) (tag x : M) :=
  ∃ f, Checks F o c x f ∧ graphValue F f c.root tag

def Witness (F : M → M → Prop) (o a : M) (q : Query M) :=
  ∃ x, finiteSeq F a o x ∧ Verdict F o q.first q.left x ∧ Verdict F o q.second q.right x ∧
    ¬ Inside F q.avoid x ∧ ∀ i, F i o → Meets F q.meet i x

private theorem rowCongr {c : Code M} (x tag i : M)
    (v : ∀ j, E j c.nodes → ∀ t, graphValue E f j t ↔ graphValue E g j t)
    (hc : E c.root c.nodes) : Row E o c tag i x f ↔ Row E o c tag i x g := by
  have e : Trigger E o c x f i ↔ Trigger E o c x g i :=
    or_congr (exists_congr fun j => and_congr_right fun hj =>
      and_congr Iff.rfl (v j hj o)) Iff.rfl
  unfold Row
  apply and_congr
  · apply forall_congr'
    intro h
    subst i
    exact v _ hc _
  · apply forall_congr'
    intro hi
    simp only [e,v i hi]

section
variable [Nonempty M] (H : modelsZF E)
include H

theorem pad {c : Code M} {tag : M} (hc : Valid E o c)
    (hb : E o b ∧ E c.root b) (h : Verdict E o c tag x) :
    ∃ g, finiteSeq E b o g ∧ ∀ i, E i o → Row E o c tag i x g := by
  obtain ⟨f,hf,r⟩ := h
  let p : BinaryForm (Fin 3) :=
    (Core.mem v1 (s2 0) ⊓ Core.eval (s2 1) v1 v0) ⊔
    ((Core.mem v1 (s2 0)).not ⊓ Core.eq v0 (s2 2))
  let a := ![c.nodes,f,o]
  have real (i y) : instanceRel E p a i y ↔
      (E i c.nodes ∧ graphValue E f i y) ∨ (¬ E i c.nodes ∧ y = o) := by
    simp only [instanceRel,p,sat_or,sat_inf,memClause,sat_eval,sat_not,sat_eq,Option.elim]
    rfl
  have total (i) (_ : E i o) : ∃! y, instanceRel E p a i y := by
    by_cases e : E i c.nodes
    · simpa only [real,e,true_and,not_true,false_and,or_false] using hf.1.1.2 i e
    · simp [real,e]
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph E H p a o total
  simp only [real] at v
  have eq (j) (hj : E j c.nodes) (t) : graphValue E f j t ↔ graphValue E g j t := by
    rw [v,and_iff_right (hc.2.1 j hj)]
    simp [hj]
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro i y w
    rcases ((v i y).mp w).2 with ⟨hi,t⟩|⟨_,rfl⟩
    · rcases hf.2 i hi with ⟨_,u⟩|⟨_,u⟩
      · rw [(hf.1.1.2 i hi).unique t u]
        exact hb.1
      · rw [(hf.1.1.2 i hi).unique t u]
        exact hb.2
    · exact hb.1
  · intro i _
    exact (rowCongr x tag i eq hc.1).mp ⟨fun e => e.symm ▸ r,hf.2 i⟩

theorem unpad {c : Code M} {tag : M} (hc : Valid E o c)
    (hf : finiteSeq E b o f) (h : ∀ i, E i o → Row E o c tag i x f) :
    Verdict E o c tag x := by
  obtain ⟨r,t,_⟩ := existsRestriction E H f c.nodes
  have eq (j) (hj : E j c.nodes) (u) : graphValue E f j u ↔ graphValue E r j u := by
    refine ⟨?_,valSub (fun z hz => ((t z).mp hz).1)⟩
    rintro ⟨z,hz,p⟩
    exact ⟨z,(t z).mpr ⟨hz,j,hj,u,p⟩,p⟩
  have e (i) (hi : E i c.nodes) := (rowCongr x tag i eq hc.1).mp (h i (hc.2.1 i hi))
  exact ⟨r,⟨restrOn H hf.1 hc.2.1 t,fun i hi => (e i hi).2 hi⟩,(e _ hc.1).1 rfl⟩
end

theorem witnessDown [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a : S} {q : Query S}
    (ho : leastInductive (sub E S) o) (t : Tables (sub E S) o a q)
    (hc : Valid (sub E S) o q.first) (he : Valid (sub E S) o q.second)
    (h : Witness E o.val a.val (liftQ q)) : Witness (sub E S) o a q := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  obtain ⟨b,hb⟩ := power W o
  have tags (c : Code S) (v : Valid (sub E S) o c) :
      E o.val b.val ∧ E (liftCode c).root b.val :=
    ⟨(hb o).mpr (fun _ e => e),(hb c.root).mpr ((omegaOrder _ W o ho).1 _ (v.2.1 _ v.1))⟩
  obtain ⟨L,hL⟩ := alphabetExists W a b
  obtain ⟨x,hx,v,u,l,m⟩ := h
  obtain ⟨f,hf,r⟩ := pad Z ((interpretation E H S hS o ho q.first).1.mp hc)
    (tags _ hc) v
  obtain ⟨g,hg,s⟩ := pad Z ((interpretation E H S hS o ho q.second).1.mp he)
    (tags _ he) u
  obtain ⟨w,p⟩ := packExists Z (alphabetUp Z d W hL) hx hf hg
  obtain ⟨_,y,f',g',b',k⟩ := reflectQuery H hS ho t hL p (fun i hi => ⟨r i hi,s i hi,l,m i hi⟩)
  obtain ⟨z,hz,_⟩ := ho.1.1
  exact ⟨y,b'.2.1,unpad W hc b'.2.2.1 (fun i hi => (k i hi).1),
    unpad W he b'.2.2.2.1 (fun i hi => (k i hi).2.1),(k z hz).2.2.1,
    fun i hi => (k i hi).2.2.2⟩

theorem holdsIff [Nonempty M] (H : modelsZF E) (o : M) (c : Code M) (x : M) :
    Holds E o c x ↔ Verdict E o c o x :=
  exists_congr fun f => and_congr (checksIff H o c x f) Iff.rfl

theorem falseIff [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) {c : Code M} (hc : Valid E o c) (x : M) :
    ¬ Holds E o c x ↔ Verdict E o c c.root x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := recursion E H o ho c hc x
    have v := (checksIff Z o c x f).mp hf
    rcases v.2 _ hc.1 with ⟨_,r⟩|⟨_,r⟩
    · exact (h ⟨f,hf,r⟩).elim
    · exact ⟨f,v,r⟩
  · rintro ⟨f,hf,r⟩ ⟨g,hg,s⟩
    have e := (recursion E H o ho c hc x).unique ((checksIff Z o c x f).mpr hf) hg
    subst g
    have eo := (hf.1.1.2 _ hc.1).unique r s
    have l := hc.2.1 _ hc.1
    exact ((omegaOrder E Z o ho).2 _ l).2.1 (eo.symm ▸ l)

theorem noMeet {z : M} (hz : voidSet E z) (i x : M) : Meets E z i x :=
  fun _ ⟨p,hp,_⟩ => (hz p hp).elim

theorem noInside {z : M} (hz : voidSet E z) (x : M) : ¬ Inside E z x :=
  fun ⟨s,hs,_⟩ => hz s hs

theorem emptyTable {z : M} (hz : voidSet E z) : OpenTable E o a z :=
  fun s hs => (hz s hs).elim

end Search
open Search

theorem inclusion : Expected.inclusion.{u} := by
  intro N _ F H S hS o a ho _ c b hc hb
  refine ⟨?_,includedDown H hS ho hc hb⟩
  intro inc x hx v
  by_contra w
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have Z : modelsZF F := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub F S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  obtain ⟨z,_,hz⟩ := ho.1.1
  let q : Query S := ⟨c,b,o,b.root,z,z⟩
  have t : Tables (sub F S) o a q :=
    ⟨emptyTable hz,fun _ _ _ ⟨p,hp,_⟩ => (hz p hp).elim⟩
  have e := voidUp hS.2.1 hz
  have m := outerOmega Z hS.2.1 W ho
  obtain ⟨y,hy,u,l,_⟩ := witnessDown H hS ho t hc hb
    ⟨x,hx,(holdsIff Z _ _ _).mp v,
      (falseIff H m ((interpretation F H S hS o ho b).1.mp hb) x).mp w,
      noInside e x,fun i _ => noMeet e i x⟩
  exact (falseIff I ho hb y).mpr l (inc y hy ((holdsIff W _ _ _).mpr u))

section
open Category
variable [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a : S}
    (ho : leastInductive (sub E S) o) {c : Code S} (hc : Valid (sub E S) o c)
include H hS ho hc

theorem coverContainment {f : S} {J : Ideal} (hf : Cover (sub E S) o a J f) :
    (∀ x, finiteSeq (sub E S) a o x → Holds (sub E S) o c x → Covered (sub E S) o J f x) ↔
    (∀ x, finiteSeq E a.val o.val x → Holds E o.val (liftCode c) x → Covered E o.val J f.val x) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  constructor
  · intro inc x hx v
    have p := (holdsIff Z _ _ _).mp v
    obtain ⟨z,_,hz⟩ := ho.1.1
    have e := voidUp d hz
    cases J
    · intro n hn U u
      by_contra bad
      let i : S := ⟨n,d _ _ hn o.property⟩
      let V : S := ⟨U,(valueMem d (f := f) u).2⟩
      have k := (valueIff d f i V).mpr u
      let q : Query S := ⟨c,c,o,o,V,z⟩
      have t : Tables (sub E S) o a q :=
        ⟨(hf.2 i hn V k).1,fun _ _ _ ⟨s,hs,_⟩ => (hz s hs).elim⟩
      obtain ⟨y,hy,w,_,m,_⟩ := witnessDown H hS ho t hc hc
        ⟨x,hx,p,p,bad,fun j _ => noMeet e j x⟩
      exact m (inc y hy ((holdsIff W _ _ _).mpr w) i hn V k)
    · by_contra bad
      let q : Query S := ⟨c,c,o,o,z,f⟩
      have t : Tables (sub E S) o a q :=
        ⟨emptyTable hz,fun i hi U u => ⟨(hf.2 i hi U u).1,
          fun _ v => (hf.1.1.2 i hi).unique v u⟩⟩
      have meet (i) (hi : E i o.val) : Meets E f.val i x := by
        intro U u
        by_contra r
        exact bad ⟨i,hi,U,u,r⟩
      obtain ⟨y,hy,w,_,_,m⟩ := witnessDown H hS ho t hc hc
        ⟨x,hx,p,p,noInside e x,meet⟩
      obtain ⟨i,hi,U,u,r⟩ := inc y hy ((holdsIff W _ _ _).mpr w)
      exact r (m i hi U u)
  · intro inc x hx v
    exact (coveredIff d o J f x).mpr
      (inc x.val ((finiteIff d a o x).mp hx) (((interpretation E H S hS o ho c).2 hc x).mp v))

theorem smallUp {J : Ideal} (h : Small (sub E S) o a J c) :
    Small E o.val a.val J (liftCode c) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  obtain ⟨f,hf,k⟩ := h
  exact ⟨f.val,coverUp Z hS.2.1 W ho a J f hf,(coverContainment H hS ho hc hf).mp k⟩

theorem closedContainment {U : S} (t : OpenTable (sub E S) o a U) :
    (∀ x, finiteSeq (sub E S) a o x → ¬ Inside (sub E S) U x → Holds (sub E S) o c x) ↔
    (∀ x, finiteSeq E a.val o.val x → ¬ Inside E U.val x → Holds E o.val (liftCode c) x) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  constructor
  · intro inc x hx u
    by_contra v
    obtain ⟨z,_,hz⟩ := ho.1.1
    let q : Query S := ⟨c,c,c.root,c.root,U,z⟩
    have tab : Tables (sub E S) o a q :=
      ⟨t,fun _ _ _ ⟨s,hs,_⟩ => (hz s hs).elim⟩
    have p := (falseIff H (outerOmega Z d W ho) ((interpretation E H S hS o ho c).1.mp hc) x).mp v
    obtain ⟨y,hy,w,_,m,_⟩ := witnessDown H hS ho tab hc hc
      ⟨x,hx,p,p,u,fun j _ => noMeet (voidUp d hz) j x⟩
    exact (falseIff I ho hc y).mpr w (inc y hy m)
  · intro inc x hx u
    exact ((interpretation E H S hS o ho c).2 hc x).mpr
      (inc x.val ((finiteIff d a o x).mp hx) (mt (insideIff d U x).mpr u))

theorem compactWitnessUp (h : Positive (sub E S) o a .null c) :
    Positive E o.val a.val .null (liftCode c) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  obtain ⟨U,t,p,e⟩ := h
  exact ⟨U.val,(tableIff hS.2.1 o a U).mp t,thickUp Z hS.2.1 W ho a U p,
    (closedContainment H hS ho hc t).mp e⟩

end

theorem idealsOfRegularity (reg : Expected.regularity.{u}) : Expected.ideals.{u} := by
  intro N _ F H S hS o a ho ha c hc J
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have d : Down F S := hS.2.1
  have Z : modelsZF F := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub F S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  refine ⟨?_,coverIff Z d W ho ha J,fun _ hf => coverContainment H hS ho hc hf⟩
  cases J
  · refine ⟨smallUp H hS ho hc,?_⟩
    intro h
    by_contra bad
    have p := (reg _ I o a ho ha c hc .null).mp bad
    have ha' : Two F a.val := by
      obtain ⟨z,hz,l,r,t⟩ := ha
      exact ⟨z.val,voidUp d hz,l.val,nextUp d r,nextUp d t⟩
    exact (reg F H _ _ (outerOmega Z d W ho) ha' _ ((interpretation F H S hS o ho c).1.mp hc)
      .null).mpr (compactWitnessUp H hS ho hc p) h
  · exact Category.smallAbsolute H hS ho ha hc

namespace Coin
open Category
variable {o a B U V : M}

def Live (F : M → M → Prop) (o B s : M) :=
  ∀ i, F i o → ∃ y, F y B ∧ incl F s y ∧ ∃ b, graphValue F y i b

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

private theorem liveStep (ha : Two E a) (hB : ∀ y, E y B → Word E o a y)
    {s n : M} (hn : E n o) (hs : finiteSeq E a n s) (l : Live E o B s) :
    ∃ t, Word E o a t ∧ Live E o B t ∧ incl E s t ∧ ∃ b, graphValue E t n b := by
  obtain ⟨z,hz,u,v,w⟩ := ha
  have za := (w z).mpr (.inl ((v z).mpr (.inr rfl)))
  have ua := (w u).mpr (.inr rfl)
  obtain ⟨m,hm,t⟩ := ho.1.2 n hn
  have append := ((finiteSequences E H o ho a).2 n hn).2 s hs |>.2.2
  obtain ⟨p,⟨r,hp⟩,_⟩ := append z za m t
  obtain ⟨q,⟨e,hq⟩,_⟩ := append u ua m t
  have choice : Live E o B p ∨ Live E o B q := by
    by_contra bad
    obtain ⟨np,nq⟩ := not_or.mp bad
    unfold Live at np nq
    push Not at np nq
    obtain ⟨i,hi,bi⟩ := np
    obtain ⟨j,hj,bj⟩ := nq
    obtain ⟨k,hk,ik,jk⟩ := commonBound H ho hi hj
    obtain ⟨m',hm',km,nm⟩ := commonBound H ho hk hn
    obtain ⟨y,hy,sy,h⟩ := l m' hm'
    have h' : Tail E o a y m' y := ⟨hB y hy,fun _ h => h,h⟩
    have kt := tailDown H ho h' km
    obtain ⟨b,val⟩ := (tailDown H ho h' nm).2.2
    obtain ⟨_,_,g⟩ := hB y hy
    have byBit {d t : M} (p : appended E s n d t) (v : graphValue E y n d) :
        incl E t y := by
      intro x hx
      rcases (p x).mp hx with h|h
      · exact sy x h
      obtain ⟨x',hx',h'⟩ := v
      rwa [(pairExists E H n d).unique h h']
    rcases (w b).mp (g.2 n b val) with bu|be
    · rcases (v b).mp bu with bz|be
      · exact hz b bz
      · subst b
        obtain ⟨a',h'⟩ := (tailDown H ho kt ik).2.2
        exact bi y hy (byBit r val) a' h'
    · subst b
      obtain ⟨a',h'⟩ := (tailDown H ho kt jk).2.2
      exact bj y hy (byBit e val) a' h'
  rcases choice with h|h
  · exact ⟨p,⟨m,hm,hp⟩,h,fun x hx => (r x).mpr (.inl hx),
      (hp.1.1.1 n).mp ((t n).mpr (.inr rfl))⟩
  · exact ⟨q,⟨m,hm,hq⟩,h,fun x hx => (e x).mpr (.inl hx),
      (hq.1.1.1 n).mp ((t n).mpr (.inr rfl))⟩

private theorem binaryInfinite (ha : Two E a) (hB : ∀ y, E y B → Word E o a y)
    (unbounded : ∀ k, E k o → ∃ y, E y B ∧ ∃ b, graphValue E y k b)
    {D A R : M} (tree : Tree E o a D A R)
    (good : ∀ i, E i o → ∀ s, Word E o a s → Live E o B s → graphValue E D i s) :
    ¬ minimalProperty E A R := by
  let p : Form (Option (Fin 2)) := Core.ball (some 0)
    (Core.bex (s2 1) (Core.subset v2 v0 ⊓ Core.exist (Core.eval v1 v2 v0)))
  obtain ⟨C,hC⟩ := cut H A (Live E o B) p ![o,B] (by
    intro s
    simp only [p,Core.ball,sat_all,sat_imp,memClause,sat_bex,sat_inf,subReal,
      sat_ex,sat_eval,Option.elim,Live]
    rfl)
  obtain ⟨z,hz,t⟩ := ho.1.1
  have empty : Word E o a z := by
    refine ⟨z,hz,⟨⟨fun i => iff_of_false (t i) ?_,fun i hi => (t i hi).elim⟩,
      fun i hi => (t i hi).elim⟩,?_⟩
    · rintro ⟨_,j,hj,_⟩
      exact t j hj
    · rintro i y ⟨j,hj,_⟩
      exact (t j hj).elim
  have live : Live E o B z := by
    intro k hk
    obtain ⟨y,hy,r⟩ := unbounded k hk
    exact ⟨y,hy,fun i hi => (t i hi).elim,r⟩
  intro wf
  obtain ⟨s,hs,m⟩ := wf C (fun i hi => ((hC i).mp hi).1)
    ⟨z,(hC z).mpr ⟨(tree.1 z).mpr empty,live⟩⟩
  obtain ⟨u,v⟩ := (hC s).mp hs
  obtain ⟨n,hn,b⟩ := (tree.1 s).mp u
  obtain ⟨y,hy,l,e,k⟩ := liveStep H ho ha hB hn b v
  have r := (tree.1 y).mpr hy
  exact m y ((hC y).mpr ⟨r,l⟩) ((tree.2 y s).mpr
    ⟨r,u,e,n,hn,b,k,fun i hi => good i ((omegaOrder E H o ho).1 n hn i hi) y hy l⟩)
end

/-- A two-table open cover of Cantor space already covers at one finite
level, with all levels and words taken inside the model. -/
theorem levelCover [Nonempty M] (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (ha : Two E a) (hu : OpenTable E o a U) (hv : OpenTable E o a V)
    (cover : ∀ x, finiteSeq E a o x → Inside E U x ∨ Inside E V x) :
    ∃ k, E k o ∧ ∀ y, finiteSeq E a k y → Inside E U y ∨ Inside E V y := by
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  obtain ⟨A,hA,_⟩ := (finiteSequences E Z o ho a).1
  change ∀ x, E x A ↔ Word E o a x at hA
  let P := fun y => ¬ (Inside E U y ∨ Inside E V y)
  obtain ⟨B,hB⟩ := cut Z A P (k := 2) (insideF (some 0) v0 ⊔ insideF (some 1) v0).not
    ![U,V] (by
      intro x
      simp only [insideF,sat_not,sat_or,sat_bex,subReal,Option.elim,Inside,P]
      rfl)
  obtain ⟨D,_,hD⟩ := relationOf Z o B (fun i _ => i = i) (k := 0) (Core.eq v1 v1)
    Fin.elim0 (by intro i y; simp only [instanceRel,sat_eq,Option.elim])
  obtain ⟨T,R,tree⟩ := treeExists Z ho a D
  by_contra bad
  push Not at bad
  have unbounded (k) (hk : E k o) : ∃ y, E y B ∧ ∃ b, graphValue E y k b := by
    obtain ⟨m,hm,r⟩ := ho.1.2 k hk
    obtain ⟨y,hy,t,s⟩ := bad m hm
    exact ⟨y,(hB y).mpr ⟨(hA y).mpr ⟨m,hm,hy⟩,not_or.mpr ⟨t,s⟩⟩,
      (hy.1.1.1 k).mp ((r k).mpr (.inr rfl))⟩
  have good (i) (hi : E i o) (s) (hs : Word E o a s) (l : Live E o B s) :
      graphValue E D i s := by
    obtain ⟨y,hy,e,_⟩ := l i hi
    refine (hD i s).mpr ⟨hi,(hB s).mpr ⟨(hA s).mpr hs,?_⟩,rfl⟩
    exact fun h => ((hB y).mp hy).2 (h.imp (fun t => insideMono t e) (fun t => insideMono t e))
  obtain ⟨x,hx,h⟩ := pathLimit H ho tree (binaryInfinite Z ho ha
    (fun y hy => (hA y).mp ((hB y).mp hy).1) unbounded tree good)
  obtain ⟨z,hz,_⟩ := ho.1.1
  have hits {W : M} (t : OpenTable E o a W) (l : Inside E W x) :
      ∃ y, E y B ∧ Inside E W y := by
    obtain ⟨s,hs,e⟩ := l
    obtain ⟨k,hk,v⟩ := t s hs
    obtain ⟨y,hy,r⟩ := h z hz k hk
    exact ⟨y,((hD z y).mp r).2.1,s,hs,prefixInside Z ho hx hy v e⟩
  rcases cover x hx with r|r
  · obtain ⟨y,hy,e⟩ := hits hu r
    exact ((hB y).mp hy).2 (.inl e)
  · obtain ⟨y,hy,e⟩ := hits hv r
    exact ((hB y).mp hy).2 (.inr e)
end Coin

namespace Coin
open private restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {o a n m k X R : M}

/-- Insert a last bit between the two finite matchings. -/
def Link (F : M → M → Prop) (a n m k U V f g z x y : M) :=
  ∃ s, finiteSeq F a n s ∧ ∃ t, finiteSeq F a k t ∧ ¬ Inside F U t ∧ Inside F V t ∧
    (∃ p, kuratowski F s t p ∧ graphValue F f x p) ∧
    ∃ r, finiteSeq F a m r ∧ appended F s n z r ∧
      ∃ q, kuratowski F r t q ∧ graphValue F g q y

private def sourceF {α : Type} (s t f x : α) :=
  Core.exist (Core.pair (some s) (some t) v0 ⊓ Core.eval (some f) (some x) v0)

private def targetF {α : Type} (a n m s t z g y : α) :=
  Core.exist (seqForm (some a) (some m) v0 ⊓
    (appendForm (some s) (some n) (some z) v0 ⊓
      Core.exist (Core.pair v1 (s2 t) v0 ⊓ Core.eval (s2 g) v0 (s2 y))))

private def linkF : BinaryForm (Fin 9) :=
  Core.exist (seqForm (s3 0) (s3 1) v0 ⊓ Core.exist
    (seqForm (s4 0) (s4 3) v0 ⊓ ((insideF (s4 4) v0).not ⊓
      (insideF (s4 5) v0 ⊓ (sourceF v1 v0 (s4 6) v3 ⊓
        targetF (s4 0) (s4 1) (s4 2) v1 v0 (s4 8) (s4 7) v2)))))

section
variable [Nonempty M] (H : modelsZF E)
include H

private theorem linkGraph (X a n m k U V f g z : M) :
    ∃ R, (∀ u, E u R → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y u) ∧
      ∀ x y, graphValue E R x y ↔ E x X ∧ E y X ∧ Link E a n m k U V f g z x y := by
  apply relationOf H X X _ linkF ![a,n,m,k,U,V,f,g,z]
  intro x y
  simp only [instanceRel,linkF,sourceF,targetF,insideF,sat_ex,sat_inf,sat_not,sat_bex,
    subReal,seqSpec,appendReal,sat_pair,sat_eval,Option.elim,Link,Inside]
  rfl

variable {U V f g : M}
private theorem linkTotal (ho : leastInductive E o) (hn : E n o) (nm : nextSet E n m)
    (lift : ∀ x, finiteSeq E a k x → ∃ p,
      Copies E a n (fun t => finiteSeq E a k t ∧ ¬ Inside E U t) p ∧ graphValue E f x p)
    (lower : ∀ q, Copies E a m (fun t => finiteSeq E a k t ∧ Inside E V t) q →
      ∃ y, finiteSeq E a k y ∧ graphValue E g q y)
    (cover : ∀ t, finiteSeq E a k t → Inside E U t ∨ Inside E V t)
    {z x : M} (hz : E z a) (hx : finiteSeq E a k x) :
    ∃ y, finiteSeq E a k y ∧ Link E a n m k U V f g z x y := by
  obtain ⟨p,⟨s,hs,t,⟨ht,miss⟩,e⟩,v⟩ := lift x hx
  have hit := (cover t ht).resolve_left miss
  obtain ⟨r,⟨w,hr⟩,_⟩ := ((finiteSequences E H o ho a).2 n hn).2 s hs |>.2.2 z hz m nm
  obtain ⟨q,hq,_⟩ := pairExists E H r t
  obtain ⟨y,hy,u⟩ := lower q ⟨r,hr,t,⟨ht,hit⟩,hq⟩
  exact ⟨y,hy,s,hs,t,ht,miss,hit,⟨p,e,v⟩,r,hr,w,q,hq,u⟩

private theorem linkUnique (nm : nextSet E n m)
    (up : ∀ x y p, finiteSeq E a k x → finiteSeq E a k y →
      graphValue E f x p → graphValue E f y p → x = y)
    (down : ∀ p q y, Copies E a m (fun t => finiteSeq E a k t ∧ Inside E V t) p →
      Copies E a m (fun t => finiteSeq E a k t ∧ Inside E V t) q →
      graphValue E g p y → graphValue E g q y → p = q)
    {x y z z' u : M} (hx : finiteSeq E a k x) (hy : finiteSeq E a k y)
    (h : Link E a n m k U V f g z x u) (l : Link E a n m k U V f g z' y u) :
    x = y ∧ z = z' := by
  obtain ⟨s,hs,t,ht,_,v,⟨p,hp,e⟩,r,hr,w,q,hq,b⟩ := h
  obtain ⟨s',hs',t',ht',_,v',⟨p',hp',e'⟩,r',hr',w',q',hq',b'⟩ := l
  have hqeq := down q q' u ⟨r,hr,t,⟨ht,v⟩,hq⟩ ⟨r',hr',t',⟨ht',v'⟩,hq'⟩ b b'
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hq hq').mp hqeq
  have eq := (existsRestriction E H r n).unique
    (restrOfSub H hr.1 hs.1 (fun i hi => (w i).mpr (.inl hi)))
    (restrOfSub H hr.1 hs'.1 (fun i hi => (w' i).mpr (.inl hi)))
  subst s'
  rw [(pairExists E H _ _).unique hp' hp] at e'
  obtain ⟨i,hi,_⟩ := pairExists E H n z
  obtain ⟨j,hj,_⟩ := pairExists E H n z'
  exact ⟨up x y p hx hy e e',(hr.1.1.2 n ((nm n).mpr (.inr rfl))).unique
    ⟨i,(w i).mpr (.inr hi),hi⟩ ⟨j,(w' j).mpr (.inr hj),hj⟩⟩
end
end Coin

namespace Coin
variable {o a k U V : M}
theorem constantWord [Nonempty M] (H : modelsZF E) {b : M} (hb : E b a) (k : M) :
    ∃ x, finiteSeq E a k x := by
  let p : BinaryForm (Fin 1) := Core.eq v0 (s2 0)
  have e (i y) : instanceRel E p ![b] i y ↔ y = b := by
    simp only [instanceRel,p,sat_eq,Option.elim]
    rfl
  obtain ⟨x,⟨hx,r⟩,_⟩ := exactGraph E H p ![b] k (by
    intro i _
    simp [e])
  refine ⟨x,hx,?_⟩
  intro i y t
  rw [(e i y).mp ((r i y).mp t).2]
  exact hb

/-- If two open tables cover, the second has mass greater than 2^(-n-1)
whenever the complement of the first has mass at least 2^(-n). -/
theorem obstruct [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hu : OpenTable E o a U)
    (hv : OpenTable E o a V) {n m : M} (hn : E n o) (nm : nextSet E n m)
    (large : ∀ k, E k o → Fits E (finiteSeq E a k)
      (Copies E a n (fun t => finiteSeq E a k t ∧ ¬ Inside E U t)))
    (small : MassBound E o a V m) :
    ¬ ∀ x, finiteSeq E a o x → Inside E U x ∨ Inside E V x := by
  intro cover
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨k,hk,c⟩ := levelCover H ho ha hu hv cover
  obtain ⟨f,tf,uf⟩ := large k hk
  obtain ⟨g,tg,ug⟩ := small k hk
  obtain ⟨X,hX,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨z,hz,b,hb,l⟩ := id ha
  have zb := (hb z).mpr (.inr rfl)
  have za := (l z).mpr (.inl zb)
  have ba := (l b).mpr (.inr rfl)
  obtain ⟨R,rel,r⟩ := linkGraph Z X a n m k U V f g z
  have serial (x) (hx : E x X) : ∃ y, E y X ∧ graphValue E R x y := by
    obtain ⟨y,hy,t⟩ := linkTotal Z ho hn nm tf tg c za ((hX x).mp hx)
    exact ⟨y,(hX y).mpr hy,(r x y).mpr ⟨hx,(hX y).mpr hy,t⟩⟩
  have one (x y t) (h : graphValue E R x t) (e : graphValue E R y t) : x = y := by
    obtain ⟨hx,_,p⟩ := (r x t).mp h
    obtain ⟨hy,_,q⟩ := (r y t).mp e
    exact (linkUnique Z nm uf ug ((hX x).mp hx) ((hX y).mp hy) p q).1
  obtain ⟨x,hx⟩ := constantWord Z za k
  obtain ⟨u,hu,v⟩ := linkTotal Z ho hn nm tf tg c ba hx
  obtain ⟨y,e⟩ := levelPigeon H ho ha hk hX rel serial one u ((hX u).mpr hu)
  obtain ⟨hy,_,q⟩ := (r y u).mp e
  have eq := (linkUnique Z nm uf ug ((hX y).mp hy) hx q v).2
  exact hz z (eq.symm ▸ zb)

theorem positiveNotSmall [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (c : Code M) :
    Positive E o a .null c → ¬ Small E o a .null c := by
  rintro ⟨U,hu,⟨n,hn,large⟩,p⟩ ⟨f,hf,t⟩
  obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
  obtain ⟨V,v⟩ := (hf.1.1.1 m).mp hm
  obtain ⟨hv,small⟩ := hf.2 m hm V v
  apply obstruct H ho ha hu hv hn nm large small
  intro x hx
  exact or_iff_not_imp_left.mpr fun l => t x hx (p x hx l) m hm V v

end Coin

namespace Coin
open private exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {α : Type} {o a : M} {c : Code M}

section
variable [Nonempty M]

private theorem graphReal (v : α → M) (f a : α) :
    Core.satisfies E (Core.functionGraph f a) v ↔ graphOn E (v f) (v a) :=
  (graphFormulas E v f a a).2.2.1
end

def GoodOuter (F : M → M → Prop) (o a : M) (c : Code M) (n U : M) :=
  MassBound F o a U n ∧ ∀ x, finiteSeq F a o x → Holds F o c x → Inside F U x

/-- Use a variable for each of omega, alphabet, nodes, edges, root,
negative nodes, index and digit tables, precision and open table. -/
private def outerF (o a N R r C I D n U : α) :=
  massForm o a U n ⊓ Core.univ ((seqForm (some a) (some o) v0).imp
    ((Core.exist (Core.functionGraph v0 (s2 N) ⊓
      Core.ball (s2 N) (rowF (s3 o) (s3 N) (s3 R) (s3 r) (s3 C) (s3 I) (s3 D)
        (s3 o) v0 v2 v1))).imp (insideF (some U) v0)))

private def outerParams (o a : M) (c : Code M) (P : M) : Fin 9 → M :=
  ![o,a,c.nodes,c.edges,c.root,c.neg,c.indices,c.digits,P]

section
variable [Nonempty M] (Z : modelsZF E) (hc : Valid E o c)
include Z hc
private theorem rowsHolds (x : M) :
    (∃ f, graphOn E f c.nodes ∧ ∀ i, E i c.nodes → Row E o c o i x f) ↔ Holds E o c x := by
  rw [holdsIff Z]
  constructor
  · rintro ⟨f,hf,p⟩
    exact ⟨f,⟨hf,fun i hi => (p i hi).2 hi⟩,(p _ hc.1).1 rfl⟩
  · rintro ⟨f,hf,r⟩
    exact ⟨f,hf.1,fun i _ => ⟨fun e => e.symm ▸ r,hf.2 i⟩⟩

private theorem outerReal (v : α → M) (w b N R r C I D n U : α)
    (hw : v w = o) (h : (⟨v N,v R,v r,v C,v I,v D⟩ : Code M) = c) :
    Core.satisfies E (outerF w b N R r C I D n U) v ↔ GoodOuter E o (v b) c (v n) (v U) := by
  simp only [outerF,sat_inf,massReal,sat_all,sat_imp,seqSpec,sat_ex,graphReal,Core.ball,
    memClause,rowReal,insideF,sat_bex,subReal,Option.elim,hw,h,GoodOuter,Inside]
  have hn : v N = c.nodes := congrArg Code.nodes h
  simp only [hn,rowsHolds Z hc]

private theorem outerFamily (a P : M) :
    ∃ A, graphOn E A o ∧ ∀ i U, graphValue E A i U →
      ∀ V, E V U ↔ E V P ∧ GoodOuter E o a c i V := by
  let p : BinaryForm (Fin 9) :=
    Core.exactSet (Core.mem v0 (s3 8) ⊓
      outerF (s3 0) (s3 1) (s3 2) (s3 3) (s3 4) (s3 5) (s3 6) (s3 7) v2 v0) v0
  let r := outerParams o a c P
  have real (i U) : instanceRel E p r i U ↔ ∀ V, E V U ↔ E V P ∧ GoodOuter E o a c i V := by
    unfold instanceRel p
    rw [exactSpec]
    apply forall_congr'
    intro V
    apply iff_congr Iff.rfl
    simp only [sat_inf,memClause]
    exact and_congr Iff.rfl (outerReal Z hc
      (fun t : Option (Option (Option (Fin 9))) => t.elim V (fun j => j.elim U (fun l => l.elim i r)))
      (s3 0) (s3 1) (s3 2) (s3 3) (s3 4) (s3 5) (s3 6) (s3 7) v2 v0 rfl rfl)
  have tot (i) (_ : E i o) : ∃! U, instanceRel E p r i U := by
    let q : Form (Option (Fin 9)) :=
      outerF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7)
        (some 8) v0
    obtain ⟨U,hU⟩ := cut Z P (GoodOuter E o a c i) q (outerParams o a c i) (by
      intro x
      exact outerReal Z hc (fun t : Option (Fin 9) => t.elim x (outerParams o a c i))
        (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7)
        (some 8) v0 rfl rfl)
    exact ⟨U,(real i U).mpr hU,fun V hV =>
      extSet Z fun x => ((real i V).mp hV x).trans (hU x).symm⟩
  obtain ⟨A,⟨hA,t⟩,_⟩ := exactGraph E Z p r o tot
  exact ⟨A,hA,fun i U h => (real i U).mp ((t i U).mp h).2⟩
end

theorem smallIffOuter [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (a : M) (hc : Valid E o c) :
    Small E o a .null c ↔ ∀ n, E n o → ∃ U, OpenTable E o a U ∧ GoodOuter E o a c n U := by
  constructor
  · rintro ⟨f,hf,t⟩ n hn
    obtain ⟨U,v⟩ := (hf.1.1.1 n).mp hn
    exact ⟨U,(hf.2 n hn U v).1,(hf.2 n hn U v).2,fun x hx e => t x hx e n hn U v⟩
  · intro h
    have Z : modelsZF E := fun σ p => H σ (Set.mem_insert_of_mem _ p)
    obtain ⟨W,hW,_⟩ := (finiteSequences E Z o ho a).1
    obtain ⟨P,hP⟩ := power Z W
    have eq (U) : E U P ↔ OpenTable E o a U :=
      (hP U).trans (forall_congr' fun x => imp_congr_right fun _ => hW x)
    obtain ⟨A,hA,fam⟩ := outerFamily Z hc a P
    obtain ⟨f,hf,sel⟩ := (choiceSemantics E).mp (H _ (Set.mem_insert _ _)) o A ⟨hA,by
      intro i hi U v
      obtain ⟨V,hv,r⟩ := h i hi
      exact ⟨V,(fam i U v V).mpr ⟨(eq V).mpr hv,r⟩⟩⟩
    have good (i) (hi : E i o) (V) (v : graphValue E f i V) :
        OpenTable E o a V ∧ GoodOuter E o a c i V := by
      obtain ⟨U,u⟩ := (hA.1.1 i).mp hi
      obtain ⟨T,e,t⟩ := sel i hi U u
      rw [(hf.1.2 i hi).unique v t]
      exact (and_congr (eq T) Iff.rfl).mp ((fam i U u T).mp e)
    exact ⟨f,⟨hf,fun i hi U u => ⟨(good i hi U u).1,(good i hi U u).2.1⟩⟩,
      fun x hx v i hi U u => (good i hi U u).2.2 x hx v⟩
end Coin

namespace Coin
open GroundSandwich (Regular regularForm regularReal unionRegular complRegular openRegular)
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {α : Type} {o a i j X Y B F : M} {c : Code M}

/-- The set of points represented by a node is defined using the same assignments as
the root. The extra tag in the formula leaves the root value unrestricted. -/
def TrueAt (E : M → M → Prop) (o : M) (c : Code M) (i x : M) : Prop :=
  ∃ f, Assignment E o c x f ∧ graphValue E f i o

private def trueF (o N R r C I D i x : α) : Form α :=
  Core.exist (Core.functionGraph v0 (some N) ⊓
    (Core.eval v0 (some i) (some o) ⊓ Core.ball (some N) (Core.exist
      (rowF (s3 o) (s3 N) (s3 R) (s3 r) (s3 C) (s3 I) (s3 D) v0 v1 (s3 x) v2))))

section
variable [Nonempty M] (Z : modelsZF E)
include Z

private theorem trueReal (v : α → M) (o N R r C I D i x : α) :
    Core.satisfies E (trueF o N R r C I D i x) v ↔
    TrueAt E (v o) ⟨v N,v R,v r,v C,v I,v D⟩ (v i) (v x) := by
  simp only [trueF,sat_ex,sat_inf,graphReal,sat_eval,Core.ball,sat_all,sat_imp,
    memClause,rowReal,Option.elim,TrueAt,checksIff Z]
  apply exists_congr
  intro f
  constructor
  · rintro ⟨hf,w,p⟩
    refine ⟨⟨hf,?_⟩,w⟩
    intro j hj
    obtain ⟨t,ht⟩ := p j hj
    exact ht.2 hj
  · rintro ⟨⟨hf,p⟩,w⟩
    refine ⟨hf,w,?_⟩
    intro j hj
    obtain ⟨t,ht⟩ := (hf.1.1 j).mp hj
    exact ⟨t,fun _ => ht,p j⟩

private theorem pointSpace (o a : M) : ∃ B, ∀ x, E x B ↔ finiteSeq E a o x := by
  obtain ⟨B,hB,_⟩ := existsMaps E Z o a
  exact ⟨B,fun x => (hB x).trans (seqIff Z a o x).symm⟩

/-- Collect the truth sets by Replacement, so the set of nodes failing
regularity can later be formed by a single instance of Separation. -/
private theorem truthSets (o B : M) (c : Code M) :
    ∃ F, graphOn E F c.nodes ∧ ∀ i X, graphValue E F i X →
      ∀ x, E x X ↔ E x B ∧ TrueAt E o c i x := by
  let p : BinaryForm (Fin 8) :=
    Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (s3 7) ⊓
      trueF (s3 0) (s3 1) (s3 2) (s3 3) (s3 4) (s3 5) (s3 6) v2 v0))
  let r : Fin 8 → M := ![o,c.nodes,c.edges,c.root,c.neg,c.indices,c.digits,B]
  obtain ⟨F,hF,t⟩ := graphOf Z c.nodes
    (fun i X => ∀ x, E x X ↔ E x B ∧ TrueAt E o c i x) p r (by
      intro i X
      simp only [instanceRel,p,sat_all,sat_iff,memClause,sat_inf,trueReal Z,Option.elim]
      rfl) (by
      intro i _
      let q : Form (Option (Fin 8)) :=
        trueF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) v0
      obtain ⟨X,hX⟩ := cut Z B (TrueAt E o c i) q
        ![o,c.nodes,c.edges,c.root,c.neg,c.indices,c.digits,i] (by
          intro x
          simp only [q,trueReal Z,Option.elim]
          rfl)
      exact ⟨X,hX,fun Y hY => extSet Z fun x => (hY x).trans (hX x).symm⟩)
  exact ⟨F,hF,fun i X h => ((t i X).mp h).2⟩

end

private def Digit (E : M → M → Prop) (o : M) (c : Code M) (i x : M) :=
  ∃ j, E j o ∧ graphValue E c.indices i j ∧
    ∃ k, E k o ∧ graphValue E c.digits i k ∧ graphValue E x j k

private theorem digitCut [Nonempty M] (Z : modelsZF E) (o : M) (c : Code M) (i A : M) :
    ∃ D, ∀ x, E x D ↔ E x A ∧ Digit E o c i x := by
  let p : Form (Option (Fin 4)) :=
    Core.bex (some 0) (Core.eval (s2 1) (s2 3) v0 ⊓
      Core.bex (s2 0) (Core.eval (s3 2) (s3 3) v0 ⊓ Core.eval v2 v1 v0))
  apply cut Z A _ p ![o,c.indices,c.digits,i]
  intro x
  simp only [p,sat_bex,sat_inf,sat_eval,Option.elim,Digit]
  rfl

private theorem digitRegular [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (c : Code M) (i : M) :
    ∃ D, Regular E o a D ∧ ∀ x, finiteSeq E a o x → (E x D ↔ Digit E o c i x) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨A,hA,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨B,hB⟩ := pointSpace Z o a
  obtain ⟨U,hU⟩ := digitCut Z o c i A
  obtain ⟨D,hD⟩ := digitCut Z o c i B
  have t (x) (hx : finiteSeq E a o x) : E x D ↔ Digit E o c i x :=
    (hD x).trans (and_iff_right ((hB x).mpr hx))
  refine ⟨D,openRegular H ho ha (U := U)
    (fun s hs => (hA s).mp ((hU s).mp hs).1) ?_,t⟩
  intro x hx
  rw [t x hx]
  constructor
  · rintro ⟨j,hj,e,k,hk,b,v⟩
    obtain ⟨s,hs,l,r⟩ := Category.digitPrefix Z ho hx hj v
    exact ⟨s,(hU s).mpr ⟨(hA s).mpr hs,j,hj,e,k,hk,b,r⟩,l⟩
  · rintro ⟨s,hs,l⟩
    obtain ⟨_,j,hj,e,k,hk,b,v⟩ := (hU s).mp hs
    exact ⟨j,hj,e,k,hk,b,valSub l v⟩

/-- Index the child sets by their original node numbers. At every other
index use the set of points passing one of the node's digit tests. -/
private def Term (E : M → M → Prop) (c : Code M) (i F D j Y : M) :=
  let child := E j c.nodes ∧ graphValue E c.edges j i
  (child ∧ graphValue E F j Y) ∨ (¬ child ∧ Y = D)

private theorem terms [Nonempty M] (Z : modelsZF E) (hF : graphOn E F c.nodes) (o i D : M) :
    ∃ g, graphOn E g o ∧ ∀ j Y, graphValue E g j Y → Term E c i F D j Y := by
  let p : BinaryForm (Fin 5) :=
    let child := Core.mem v1 (s2 0) ⊓ Core.eval (s2 1) v1 (s2 2)
    (child ⊓ Core.eval (s2 3) v1 v0) ⊔ (child.not ⊓ Core.eq v0 (s2 4))
  obtain ⟨g,hg,t⟩ := graphOf Z o (Term E c i F D) p ![c.nodes,c.edges,i,F,D] (by
    intro j Y
    simp only [p,instanceRel,sat_or,sat_inf,sat_eval,memClause,sat_not,sat_eq,Option.elim,Term]
    rfl) (by
    intro j _
    by_cases h : E j c.nodes ∧ graphValue E c.edges j i
    · simpa only [Term,h,true_and,not_true,false_and,or_false] using hF.1.2 j h.1
    · exact ⟨D,.inr ⟨h,rfl⟩,fun Y hY => (hY.resolve_left (fun k => h k.1)).2⟩)
  exact ⟨g,hg,fun j Y h => ((t j Y).mp h).2⟩

private def Denotes (E : M → M → Prop) (o a : M) (c : Code M) (F : M) :=
  ∀ j Y, graphValue E F j Y → ∀ x, finiteSeq E a o x → (E x Y ↔ TrueAt E o c j x)

private def UnionAt (E : M → M → Prop) (o g x : M) :=
  ∃ j, E j o ∧ ∃ Y, graphValue E g j Y ∧ E x Y

/-- The node itself is not one of its children, so the digit term
occurs at least once, also when the set of children is empty. -/
private theorem nodeValue [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (hc : Valid E o c) (valF : Denotes E o a c F)
    (hi : E i c.nodes) (ne : ¬ graphValue E c.edges i i)
    (v : graphValue E F i X) {D g : M}
    (valD : ∀ x, finiteSeq E a o x → (E x D ↔ Digit E o c i x))
    (hg : graphOn E g o) (tg : ∀ j Y, graphValue E g j Y → Term E c i F D j Y)
    (x : M) (hx : finiteSeq E a o x) :
    E x X ↔ (UnionAt E o g x ↔ ¬ E i c.neg) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨f,hf,uniq⟩ := recursion E H o ho c hc x
  have corr (j Y) (u : graphValue E F j Y) : E x Y ↔ graphValue E f j o := by
    rw [valF j Y u x hx]
    exact ⟨fun ⟨b,hb,w⟩ => (uniq b hb) ▸ w,fun t => ⟨f,hf,t⟩⟩
  have hit : Trigger E o c x f i ↔ UnionAt E o g x := by
    constructor
    · rintro (⟨j,hj,e,w⟩ | d)
      · have hj' := hc.2.1 j hj
        obtain ⟨Y,u⟩ := (hg.1.1 j).mp hj'
        have t := (tg j Y u).resolve_right (fun h => h.1 ⟨hj,e⟩)
        exact ⟨j,hj',Y,u,(corr j Y t.2).mpr w⟩
      · have hi' := hc.2.1 i hi
        obtain ⟨Y,u⟩ := (hg.1.1 i).mp hi'
        have t := (tg i Y u).resolve_left (fun h => ne h.1.2)
        exact ⟨i,hi',Y,u,t.2.symm ▸ (valD x hx).mpr d⟩
    · rintro ⟨j,_,Y,u,y⟩
      rcases tg j Y u with ⟨⟨hj,e⟩,w⟩ | ⟨_,rfl⟩
      · exact .inl ⟨j,hj,e,(corr j Y w).mp y⟩
      · exact .inr ((valD x hx).mp y)
  rw [corr i X v,← hit]
  have rule := ((checksIff Z o c x f).mp hf).2 i hi
  rcases rule with ⟨t,w⟩ | ⟨t,w⟩
  · exact iff_of_true w t
  · refine iff_of_false (fun u => ?_) t
    have e := (hf.1.1.2 i hi).unique w u
    have r := hc.2.1 c.root hc.1
    exact ((omegaOrder E Z o ho).2 c.root r).2.1 (e.symm ▸ r)

private theorem nodeRegular [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hc : Valid E o c)
    (hF : graphOn E F c.nodes) (valF : Denotes E o a c F)
    (hi : E i c.nodes) (ne : ¬ graphValue E c.edges i i)
    (v : graphValue E F i X)
    (prev : ∀ j, E j c.nodes → graphValue E c.edges j i →
      ∀ Y, graphValue E F j Y → Regular E o a Y) :
    Regular E o a X := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,rd,valD⟩ := digitRegular H ho ha c i
  obtain ⟨g,hg,tg⟩ := terms Z hF o i D
  have reg (j) (_ : E j o) (Y) (u : graphValue E g j Y) : Regular E o a Y := by
    rcases tg j Y u with ⟨⟨hj,e⟩,w⟩ | ⟨_,rfl⟩
    · exact prev j hj e Y w
    · exact rd
  have eq := nodeValue H ho hc valF hi ne v valD hg tg
  by_cases neg : E i c.neg
  · obtain ⟨P,hP⟩ := pointSpace Z o a
    obtain ⟨A,hA⟩ := cut Z P (fun x => ¬ E x X) (k := 1)
      (Core.mem v0 (some 0)).not ![X] (by
        intro x
        simp only [sat_not,memClause,Option.elim]
        rfl)
    have comp (x) (hx : finiteSeq E a o x) : E x A ↔ ¬ E x X :=
      (hA x).trans (and_iff_right ((hP x).mpr hx))
    have r : Regular E o a A := by
      refine unionRegular H ho ha hg reg ?_
      intro x hx
      rw [comp x hx,eq x hx]
      simp only [neg,not_true,iff_false,not_not,UnionAt]
    exact complRegular H ho ha r fun x hx => by rw [comp x hx,not_not]
  · refine unionRegular H ho ha hg reg ?_
    intro x hx
    rw [eq x hx,iff_true_intro neg,iff_true]
    exact Iff.rfl

/-- Regularity at every node follows by the model's own minimality test.
This uses a first-order predicate for the failure of the approximation property. -/
theorem regularSets [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hc : Valid E o c) :
    ∀ i, E i c.nodes → ∃ X, Regular E o a X ∧
      ∀ x, finiteSeq E a o x → (E x X ↔ TrueAt E o c i x) := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨P,hP⟩ := pointSpace Z o a
  obtain ⟨F,hF,f⟩ := truthSets Z o P c
  have valF : Denotes E o a c F := fun j Y u x hx =>
    (f j Y u x).trans (and_iff_right ((hP x).mpr hx))
  let bad := fun i => ∃ X, graphValue E F i X ∧ ¬ Regular E o a X
  let p : Form (Option (Fin 3)) :=
    Core.exist (Core.eval (s2 0) v1 v0 ⊓ (regularForm (s2 1) (s2 2) v0).not)
  obtain ⟨B,hB⟩ := cut Z c.nodes bad p ![F,o,a] (by
    intro i
    simp only [p,sat_ex,sat_inf,sat_eval,sat_not,regularReal,Option.elim,bad]
    rfl)
  intro i hi
  obtain ⟨X,v⟩ := (hF.1.1 i).mp hi
  refine ⟨X,?_,valF i X v⟩
  by_contra fail
  obtain ⟨j,hj,minimal⟩ := hc.2.2 B (fun k hk => ((hB k).mp hk).1)
    ⟨i,(hB i).mpr ⟨hi,X,v,fail⟩⟩
  obtain ⟨m,Y,u,no⟩ := (hB j).mp hj
  apply no
  refine nodeRegular H ho ha hc hF valF m (minimal j hj) u ?_
  intro k hk e W w
  by_contra h
  exact minimal k ((hB k).mpr ⟨hk,W,w,h⟩) e

/-- At precision n+1, the inner closed approximation is either thick or
it too has a cheap open cover. In the latter case cover the set by the
union of that cover and the open error set. -/
theorem compactOfNotSmall [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hc : Valid E o c) :
    ¬ Small E o a .null c → Positive E o a .null c := by
  intro notSmall
  obtain ⟨X,r,eq⟩ := regularSets H ho ha hc c.root hc.1
  change ∀ x, finiteSeq E a o x → (E x X ↔ Holds E o c x) at eq
  by_contra none
  apply notSmall
  apply (smallIffOuter H ho a hc).mpr
  intro n hn
  obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
  obtain ⟨U,_,V,G,hV,hG,b,gap⟩ := r m hm
  have thin : ¬ Thick E o a V := by
    intro t
    apply none
    refine ⟨V,hV,t,?_⟩
    intro x hx miss
    exact (eq x hx).mp (not_not.mp (mt (gap x hx).2.1 miss))
  obtain ⟨W,hW,d,w⟩ := GroundDyadic.thinCover H ho hV thin hm
  obtain ⟨T,hT,l,cov⟩ := GroundDyadic.unionBound H ho ha hn nm hW hG d b
  refine ⟨T,hT,l,?_⟩
  intro x hx h
  apply cov x hx
  by_cases v : Inside E V x
  · exact .inr ((gap x hx).2.2 ((gap x hx).1 ((eq x hx).mpr h)) v)
  · exact .inl (w x hx v)

end Coin

/-- Each of the two ideals is characterized by the failure of its
respective positive witness, in any model of the ZFC sentences. -/
theorem regularity : Expected.regularity.{u} := by
  intro N _ F H o a ho ha c hc I
  cases I with
  | null => exact ⟨Coin.compactOfNotSmall H ho ha hc,Coin.positiveNotSmall H ho ha c⟩
  | meager => exact Category.regularity H ho ha hc

theorem ideals : Expected.ideals.{u} := idealsOfRegularity regularity

/-! Elementary cover tests on bits indexed by a natural number and a finite word.
No quantification over sequences of opens or over points is needed to test a code.
The auxiliary matrix at (n,k) ranges over subsets of the finite rectangle
(2^n × 2^k) × 2^k, also for a model with nonstandard natural numbers. -/
namespace CoverBits
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
variable {o a n k f R : M}

def Reads (E : M → M → Prop) (o a R n x : M) : Prop :=
  ∃ s, Word E o a s ∧ graphValue E R n s ∧ incl E s x

def Tables (E : M → M → Prop) (o a R f : M) : Prop :=
  graphOn E f o ∧ ∀ n, E n o → ∀ U, graphValue E f n U →
    ∀ s, E s U ↔ Word E o a s ∧ graphValue E R n s

def Matrix (E : M → M → Prop) (a n k : M) :=
  { r : M // ∀ z, E z r → ∃ p, Copies E a n (finiteSeq E a k) p ∧
    ∃ y, finiteSeq E a k y ∧ kuratowski E p y z }

def LevelTest (E : M → M → Prop) (a n k : M) (hit : M → Prop) : Prop :=
  let P := Copies E a n (fun t => finiteSeq E a k t ∧ hit t)
  ∃ r : Matrix E a n k,
    (∀ x, P x → ∃ y, finiteSeq E a k y ∧ graphValue E r.val x y) ∧
      ∀ x z y, P x → P z → finiteSeq E a k y →
        graphValue E r.val x y → graphValue E r.val z y → x = z

def Test (E : M → M → Prop) (o a : M) (I : Ideal) (R : M) : Prop :=
  ∀ n, E n o → match I with
  | .null => ∀ k, E k o → LevelTest E a n k (Reads E o a R n)
  | .meager => ∀ s, Word E o a s → ∃ t, Word E o a t ∧ incl E s t ∧ Reads E o a R n t

def Contains (E : M → M → Prop) (o a : M) (I : Ideal) (R x : M) : Prop :=
  match I with
  | .null => ∀ n, E n o → Reads E o a R n x
  | .meager => ∃ n, E n o ∧ ¬ Reads E o a R n x

section
variable [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
include Z ho

/-- Restrict a matching to a finite matrix, keeping all witnesses on the tested level. -/
theorem levelTestIff (hn : E n o) (hk : E k o) (hit : M → Prop) :
    LevelTest E a n k hit ↔
    Fits E (Copies E a n (fun t => finiteSeq E a k t ∧ hit t)) (finiteSeq E a k) := by
  obtain ⟨A,hA,_⟩ := ((finiteSequences E Z o ho a).2 n hn).1
  obtain ⟨B,hB,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨P,hP,_⟩ := existsProduct E Z A B
  have cp (x) : E x P ↔ Copies E a n (finiteSeq E a k) x := by
    rw [hP x]
    simp only [hA,hB,Copies]
  have bound (x) (h : Copies E a n (fun t => finiteSeq E a k t ∧ hit t) x) : E x P := by
    obtain ⟨s,hs,t,⟨ht,_⟩,v⟩ := h
    exact (cp x).mpr ⟨s,hs,t,ht,v⟩
  constructor
  · rintro ⟨r,total,one⟩
    refine ⟨r.val,total,?_⟩
    intro x z y hx hz u v
    obtain ⟨b,hb,q⟩ := u
    obtain ⟨w,_,t,ht,p⟩ := r.property b hb
    have eq := ((pairEquality E Z x y w t b b q p).mp rfl).2
    exact one x z y hx hz (eq.symm ▸ ht) ⟨b,hb,q⟩ v
  · rintro ⟨g,total,one⟩
    obtain ⟨r,rel,e⟩ := relationOf Z P B (graphValue E g) (k := 1)
      (Core.eval (s2 0) v1 v0) ![g] (by
        intro x y
        simp only [instanceRel,sat_eval,Option.elim]
        rfl)
    have mat : ∀ z, E z r → ∃ p, Copies E a n (finiteSeq E a k) p ∧
        ∃ y, finiteSeq E a k y ∧ kuratowski E p y z := by
      simp only [← cp,← hB]
      exact rel
    refine ⟨⟨r,mat⟩,?_,fun x z y hx hz _ u v =>
      one x z y hx hz ((e x y).mp u).2.2 ((e z y).mp v).2.2⟩
    intro x hx
    obtain ⟨y,hy,v⟩ := total x hx
    exact ⟨y,hy,(e x y).mpr ⟨bound x hx,(hB y).mpr hy,v⟩⟩

theorem encode (hf : graphOn E f o)
    (tab : ∀ n, E n o → ∀ U, graphValue E f n U → OpenTable E o a U) :
    ∃ R, Tables E o a R f := by
  obtain ⟨W,hW,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨R,_,e⟩ := relationOf Z o W (fun n s => ∃ U, graphValue E f n U ∧ E s U)
    (k := 1) (Core.exist (Core.eval (s3 0) v2 v0 ⊓ Core.mem v1 v0)) ![f] (by
      intro n s
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,memClause,Option.elim]
      rfl)
  refine ⟨R,hf,?_⟩
  intro n hn U u s
  constructor
  · intro hs
    have w := tab n hn U u s hs
    exact ⟨w,(e n s).mpr ⟨hn,(hW s).mpr w,U,u,hs⟩⟩
  · rintro ⟨_,v⟩
    obtain ⟨_,_,V,b,t⟩ := (e n s).mp v
    exact (hf.1.2 n hn).unique b u ▸ t

theorem decode (a R : M) : ∃ f, Tables E o a R f := by
  obtain ⟨W,hW,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨f,hf,e⟩ := graphOf Z o (fun n U => ∀ s, E s U ↔ E s W ∧ graphValue E R n s)
    (k := 2) (Core.univ ((Core.mem v0 v1).iff
      (Core.mem v0 (s3 0) ⊓ Core.eval (s3 1) v2 v0))) ![W,R] (by
      intro n U
      simp only [instanceRel,sat_all,sat_iff,sat_inf,memClause,sat_eval,Option.elim]
      rfl) (by
      intro n _
      obtain ⟨U,hU⟩ := cut Z W (graphValue E R n) (k := 2)
        (Core.eval (some 0) (some 1) v0) ![R,n] (by
          intro s
          simp only [sat_eval,Option.elim]
          rfl)
      exact ⟨U,hU,fun V hV => extSet Z fun s => (hV s).trans (hU s).symm⟩)
  exact ⟨f,hf,fun n _ U u s => (((e n U).mp u).2 s).trans (and_congr (hW s) Iff.rfl)⟩
end

theorem Tables.openTable (t : Tables E o a R f) (hn : E n o)
    {U : M} (v : graphValue E f n U) : OpenTable E o a U :=
  fun s hs => ((t.2 n hn U v s).mp hs).1

theorem Tables.reads (t : Tables E o a R f) (hn : E n o)
    {U : M} (v : graphValue E f n U) : Reads E o a R n = Inside E U := by
  funext x
  apply propext
  simp only [Reads,Inside,t.2 n hn U v,and_assoc]

theorem Tables.testIff [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    (t : Tables E o a R f) (I : Ideal) : Test E o a I R ↔ Cover E o a I f := by
  constructor
  · intro h
    refine ⟨t.1,fun n hn U u => ⟨t.openTable hn u,?_⟩⟩
    have p := h n hn
    cases I with
    | null =>
      change ∀ k, E k o → LevelTest E a n k (Reads E o a R n) at p
      rw [t.reads hn u] at p
      exact fun k hk => (levelTestIff Z ho hn hk _).mp (p k hk)
    | meager =>
      change ∀ s, Word E o a s → ∃ w, Word E o a w ∧ incl E s w ∧ Reads E o a R n w at p
      rw [t.reads hn u] at p
      exact p
  · intro h n hn
    obtain ⟨U,v⟩ := (t.1.1.1 n).mp hn
    have p := (h.2 n hn U v).2
    cases I with
    | null =>
      change ∀ k, E k o → LevelTest E a n k (Reads E o a R n)
      rw [t.reads hn v]
      exact fun k hk => (levelTestIff Z ho hn hk _).mpr (p k hk)
    | meager =>
      change ∀ s, Word E o a s → ∃ w, Word E o a w ∧ incl E s w ∧ Reads E o a R n w
      rw [t.reads hn v]
      exact p

theorem Tables.containsIff (t : Tables E o a R f) (I : Ideal) (x : M) :
    Contains E o a I R x ↔ Covered E o I f x := by
  cases I with
  | null =>
    constructor
    · intro h n hn U v
      rw [← t.reads hn v]
      exact h n hn
    · intro h n hn
      obtain ⟨U,v⟩ := (t.1.1.1 n).mp hn
      rw [t.reads hn v]
      exact h n hn U v
  | meager =>
    constructor
    · rintro ⟨n,hn,miss⟩
      obtain ⟨U,v⟩ := (t.1.1.1 n).mp hn
      rw [t.reads hn v] at miss
      exact ⟨n,hn,U,v,miss⟩
    · rintro ⟨n,hn,U,v,miss⟩
      refine ⟨n,hn,?_⟩
      rw [t.reads hn v]
      exact miss

/-- The arithmetic tests concern the cover and membership in it. Containment
of a Borel interpretation in the cover is a separate requirement. -/
theorem smallIff [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    (a : M) (I : Ideal) (c : Code M) :
    Small E o a I c ↔ ∃ R, Test E o a I R ∧
      ∀ x, finiteSeq E a o x → Holds E o c x → Contains E o a I R x := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨R,t⟩ := encode Z ho hf.1 (fun n hn U u => (hf.2 n hn U u).1)
    exact ⟨R,(t.testIff Z ho I).mpr hf,fun x hx e => (t.containsIff I x).mpr (h x hx e)⟩
  · rintro ⟨R,test,h⟩
    obtain ⟨f,t⟩ := decode Z ho a R
    exact ⟨f,(t.testIff Z ho I).mp test,fun x hx e => (t.containsIff I x).mp (h x hx e)⟩

section
variable [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a f R : S}
    (ho : leastInductive (sub E S) o)
include H hS ho

theorem tablesUp (t : Tables (sub E S) o a R f) : Tables E o.val a.val R.val f.val := by
  let _ : Nonempty S := ⟨o⟩
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => hS.2.2 σ (Set.mem_insert_of_mem _ r)
  refine ⟨(graphIff d f o).mp t.1,?_⟩
  intro n hn U v s
  let i : S := ⟨n,d _ _ hn o.property⟩
  let V : S := ⟨U,(valueMem d (f := f) v).2⟩
  have eq := t.2 i hn V ((valueIff d f i V).mpr v)
  constructor
  · intro u
    let w : S := ⟨s,d _ _ u V.property⟩
    obtain ⟨hw,e⟩ := (eq w).mp u
    exact ⟨(wordIff d o a w).mp hw,(valueIff d R i w).mp e⟩
  · rintro ⟨hw,e⟩
    let w : S := ⟨s,wordMem Z d W ho (a := a) hw⟩
    exact (eq w).mpr ⟨(wordIff d o a w).mpr hw,(valueIff d R i w).mpr e⟩

theorem testAbsolute (ha : Two (sub E S) a) (I : Ideal) (R : S) :
    Test (sub E S) o a I R ↔ Test E o.val a.val I R.val := by
  let _ : Nonempty S := ⟨o⟩
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => hS.2.2 σ (Set.mem_insert_of_mem _ r)
  obtain ⟨f,t⟩ := decode W ho a R
  rw [t.testIff W ho,(tablesUp H hS ho t).testIff Z (outerOmega Z hS.2.1 W ho)]
  exact coverIff Z hS.2.1 W ho ha I f
end
end CoverBits

/-- The specified cylinder and meager exception work for all new points
of the outer model as well. A failure gives a simultaneous witness to
cylinder membership, false Borel evaluation and all dense tests. -/
theorem localContainment [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (hS : SetTheory.transitiveModel E S Core.ZFC) {o a s f : S}
    (ho : leastInductive (sub E S) o) (ha : Two (sub E S) a)
    {c : Code S} (hc : Valid (sub E S) o c)
    (hs : Word (sub E S) o a s) (hf : Cover (sub E S) o a .meager f) :
    (∀ x, finiteSeq (sub E S) a o x → incl (sub E S) s x →
      ¬ Covered (sub E S) o .meager f x → Holds (sub E S) o c x) ↔
    (∀ x, finiteSeq E a.val o.val x → incl E s.val x →
      ¬ Covered E o.val .meager f.val x → Holds E o.val (liftCode c) x) := by
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub E S) Core.ZFC := hS.2.2
  have d : Down E S := hS.2.1
  have Z : modelsZF E := fun σ r => H σ (Set.mem_insert_of_mem _ r)
  have W : modelsZF (sub E S) := fun σ r => I σ (Set.mem_insert_of_mem _ r)
  constructor
  · intro inc x hx l miss
    by_contra bad
    obtain ⟨z,hz,b,zb,ba⟩ := ha
    have ao : incl (sub E S) a o :=
      (omegaOrder _ W o ho).1 a (closeNext W ho.1 (closeNext W ho.1 (closeZero W ho.1 hz) zb) ba)
    obtain ⟨p,hp,old,new⟩ := cylinders E H S hS o a s ho ao hs
    let q : Query S := ⟨p,c,o,c.root,z,f⟩
    have t : Tables (sub E S) o a q :=
      ⟨emptyTable hz,fun i hi U u => ⟨(hf.2 i hi U u).1,
        fun _ v => (hf.1.1.2 i hi).unique v u⟩⟩
    have meet (i) (hi : E i o.val) : Category.Meets E f.val i x := by
      intro U u
      by_contra r
      exact miss ⟨i,hi,U,u,r⟩
    obtain ⟨y,hy,h,w,_,m⟩ := witnessDown H hS ho t hp hc
      ⟨x,hx,(holdsIff Z _ _ _).mp ((new x hx).mpr l),
        (falseIff H (outerOmega Z d W ho) ((interpretation E H S hS o ho c).1.mp hc) x).mp bad,
        noInside (voidUp d hz) x,meet⟩
    apply (falseIff I ho hc y).mpr w
    apply inc y hy ((old y hy).mp ((holdsIff W _ _ _).mpr h))
    rintro ⟨i,hi,U,v,r⟩
    exact r (m i hi U v)
  · intro inc x hx l miss
    exact ((interpretation E H S hS o ho c).2 hc x).mpr
      (inc x.val ((finiteIff d a o x).mp hx) ((inclIff d s x).mp l)
        (mt (coveredIff d o .meager f x).mpr miss))

end PC2D1.FND06.GroundCodes

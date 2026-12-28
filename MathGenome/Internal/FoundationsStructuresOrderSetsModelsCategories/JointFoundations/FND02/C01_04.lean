import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Recursion Core.ClassRec Core.Collapse
open private extSet graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k : ℕ}
  {D : Dom k} {R q : Rel k} {v : Fin k → M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

private def imageRule (k : ℕ) : Rule k :=
  exactSet (rangeEntry v2 v0) v0

private theorem imageSpec (v : Fin k → M) (x g y : M) :
    ruleValue E (imageRule k) v x g y ↔ isRange E g y := by
  let _ := interpret E
  simp only [ruleValue, Core.satisfies, imageRule, exactSet, rangeEntry, univClause,
    Formula.realize_iff, memReal, existClause, realEval, Option.elim, isRange]

private def atPair {α : Type} (q : Rel k) (u : Fin k → α) (x y : α) : Form α :=
  Formula.relabel (fun i => i.elim y (fun j => j.elim x u)) q

private theorem pairSpec {α : Type} (q : Rel k) (u : Fin k → α) (x y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (atPair q u x y) s ↔
      instanceRel E q (s ∘ u) (s x) (s y) := by
  let _ := interpret E
  unfold atPair instanceRel Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_ | _ | j) <;> rfl

private def rangeCode (q : Rel k) : Dom k :=
  exist (atPair q (fun i => some (some i)) v0 v1)

private theorem rangeSpec (q : Rel k) (v : Fin k → M) (z : M) :
    point E (rangeCode q) v z ↔ ∃ x, instanceRel E q v x z := by
  let _ := interpret E
  simp only [point, Core.satisfies, rangeCode, existClause, pairSpec, Option.elim, Function.comp_def]

-- The second point need not lie in the cone used for Separation.
private def collision (q : Rel k) : Dom k :=
  let u := fun i : Fin k => some (some (some i))
  exist (exist ((Core.eq v2 v1).not ⊓ (atPair q u v2 v0 ⊓ atPair q u v1 v0)))

private theorem collisionSpec (q : Rel k) (v : Fin k → M) (x : M) :
    point E (collision q) v x ↔ ∃ y z, x ≠ y ∧ instanceRel E q v x z ∧ instanceRel E q v y z := by
  let _ := interpret E
  simp only [point, Core.satisfies, collision, existClause, Formula.realize_inf,
    Formula.realize_not, eqReal, pairSpec, Option.elim, Function.comp_def, ne_eq]

private theorem imageEquation {F : M → M → Prop} (h : solves E D R v (imageRule k) F) :
    equation E (point E D v) (instanceRel E R v) F := by
  intro x z hz b
  obtain ⟨uniq,c,hc,g,hg,ag,y,hy,r⟩ := h.2 x (h.1 x z hz)
  rw [uniq.unique hz hy, (imageSpec v x g y |>.mp r) b]
  constructor
  · rintro ⟨t,ht⟩
    have e := (hg.1.1 t).mpr ⟨b,ht⟩
    exact ⟨t,((hc t).mp e).1,((hc t).mp e).2,(ag t e b).mp ht⟩
  · rintro ⟨t,ht,rt,ft⟩
    exact ⟨t,(ag t ((hc t).mpr ⟨ht,rt⟩) b).mpr ft⟩

private theorem collapseInjective (H : modelsZF E) (sl : setLikeRel E D R v)
    (wf : wellFoundedSets E D R v) (ex : extensional (point E D v) (instanceRel E R v))
    (h : solves E D R v (imageRule k) (instanceRel E q v)) :
    ∀ x y z, instanceRel E q v x z → instanceRel E q v y z → x = y := by
  intro a b c ha hb
  by_contra ne
  obtain ⟨o,ho,_⟩ := (omegaExists E H).exists
  obtain ⟨_,d,_,hd,ad,_⟩ := predecessorLayers E H D R v sl o ho a (h.1 a c ha)
  obtain ⟨s,hs,_⟩ := exactSubset E H (collision q) v d
  have bad (x : M) : E x s ↔ E x d ∧
      ∃ y z, x ≠ y ∧ instanceRel E q v x z ∧ instanceRel E q v y z :=
    (hs x).trans (and_congr_right' (collisionSpec q v x))
  obtain ⟨x,hx,minimal⟩ := wf s (fun t ht => hd.1 t ((bad t).mp ht).1)
    ⟨a,(bad a).mpr ⟨ad,b,c,ne,ha,hb⟩⟩
  obtain ⟨xd,y,z,n,fx,fy⟩ := (bad x).mp hx
  have agree (u t w : M) (e : edge E D R v u x)
      (fu : instanceRel E q v u w) (ft : instanceRel E q v t w) : u = t := by
    by_contra contra
    exact minimal u ((bad u).mpr ⟨hd.2 x xd u e,t,w,contra,fu,ft⟩) e
  apply n
  apply ex x (h.1 x z fx) y (h.1 y z fy)
  intro t ht
  obtain ⟨w,ft,_⟩ := (h.2 t ht).1
  have eqn := (imageEquation h x z fx w).symm.trans (imageEquation h y z fy w)
  constructor
  · intro r
    obtain ⟨u,_,ru,fu⟩ := eqn.mp ⟨t,ht,r,ft⟩
    rwa [agree t u w ⟨ht,r⟩ ft fu]
  · intro r
    obtain ⟨u,hu,ru,fu⟩ := eqn.mpr ⟨t,ht,r,ft⟩
    rwa [← agree u t w ⟨hu,ru⟩ fu ft]

private theorem isoSolves (H : modelsZF E) (sl : setLikeRel E D R v)
    {l} {s : Rel l} {u : Fin l → M} {C : M → Prop}
    (i : iso E (point E D v) (instanceRel E R v) C (instanceRel E s u)) :
    solves E D R v (imageRule k) (instanceRel E s u) := by
  obtain ⟨tr,dom,tot,ran,_,rel⟩ := i
  refine ⟨dom,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := sl x hx
  obtain ⟨g,⟨hg,val⟩,_⟩ := exactGraph E H s u b (fun t ht => tot t ((hb t).mp ht).1)
  obtain ⟨z,hz,_⟩ := tot x hx
  refine ⟨tot x hx,b,hb,g,hg,fun t ht w => (val t w).trans
    ⟨And.right,fun h => ⟨ht,h⟩⟩,z,hz,(imageSpec v x g z).mpr ?_⟩
  intro w
  constructor
  · intro hw
    obtain ⟨t,ft⟩ := (ran w).mp (tr z ((ran z).mpr ⟨x,hz⟩) w hw)
    exact ⟨t,(val t w).mpr ⟨(hb t).mpr ⟨dom t w ft,(rel t x w z ft hz).mpr hw⟩,ft⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨tb,ft⟩ := (val t w).mp ht
    exact (rel t x w z ft hz).mp ((hb t).mp tb).2

theorem classMostowski : Specs.JointFoundations.FND02.classMostowski_type.{w} := by
  intro k D R
  obtain ⟨q,hq⟩ := classRecursion.{w} D R (imageRule k)
  refine ⟨rangeCode q,q,?_⟩
  intro M _ E H v sl wf ex
  have total : classTotal E D R v (imageRule k) := by
    intro x _ b _ g _
    obtain ⟨y,hy,un⟩ := existsRange E H g
    exact ⟨y,(imageSpec v x g y).mpr hy,fun z hz => un z ((imageSpec v x g z).mp hz)⟩
  obtain ⟨h,_,_,unique⟩ := hq E H v sl wf total
  have inj := collapseInjective H sl wf ex h
  have eqn := imageEquation h
  refine ⟨⟨?_,h.1,fun x hx => (h.2 x hx).1,rangeSpec q v,inj,?_⟩,eqn,?_⟩
  · intro z hz b hb
    obtain ⟨x,fx⟩ := (rangeSpec q v z).mp hz
    obtain ⟨t,_,_,ft⟩ := (eqn x z fx b).mp hb
    exact (rangeSpec q v b).mpr ⟨t,ft⟩
  · intro x y a b fx fy
    rw [eqn y b fy a]
    refine ⟨fun r => ⟨x,h.1 x a fx,r,fx⟩,?_⟩
    rintro ⟨t,_,r,ft⟩
    rwa [inj x t a fx ft]
  · intro l s u C i
    have ag := unique s u (isoSolves H sl i)
    exact ⟨fun z => (i.2.2.2.1 z).trans ((exists_congr fun x => ag x z).trans
      (rangeSpec q v z).symm),ag⟩

private def setDomain : Dom 2 := mem v0 (some 0)
private def setRelation : Rel 2 := Core.eval (some (some 1)) v1 v0
private def params (A r : M) : Fin 2 → M := fun i => if i = 0 then A else r

private theorem relationSpec (E : M → M → Prop) (A r : M) :
    instanceRel E setRelation (params A r) = graphValue E r := by
  funext x y
  apply propext
  exact realEval (E := E) (some (some 1)) v1 v0
    (fun i => i.elim y (fun j => j.elim x (params A r)))

theorem mostowski : Specs.JointFoundations.FND02.mostowski_type.{w} := by
  intro M _ E H A r wf ex
  have dom : point E setDomain (params A r) = fun x => E x A := rfl
  have sl : setLikeRel E setDomain setRelation (params A r) := by
    intro x _
    unfold predSet edge
    rw [dom,relationSpec]
    refine cut H A (fun t => graphValue E r t x)
      (Core.eval (some 0) v0 (some 1)) (params r x) ?_
    intro t
    exact realEval (E := E) (some 0) v0 (some 1) (fun i => i.elim t (params r x))
  have well : wellFoundedSets E setDomain setRelation (params A r) := by
    intro a sub ne
    obtain ⟨x,hx,minimal⟩ := wf a sub ne
    refine ⟨x,hx,?_⟩
    unfold edge
    rw [relationSpec]
    exact fun y hy e => minimal y hy e.2
  obtain ⟨B,q,h⟩ := classMostowski.{w} setDomain setRelation
  have result := h E H (params A r) sl well
  rw [dom,relationSpec] at result
  obtain ⟨i,eqn,unique⟩ := result ex
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E H q (params A r) A i.2.2.1
  have graph : graphValue E f = instanceRel E q (params A r) := by
    funext x z
    exact propext ((val x z).trans ⟨And.right,fun h => ⟨i.2.1 x z h,h⟩⟩)
  obtain ⟨b,hb,_⟩ := existsRange E H f
  have ran : (fun z => E z b) = point E B (params A r) := by
    funext z
    apply propext
    rw [hb z,graph,i.2.2.2.1 z]
  refine ⟨b,f,⟨hf,?_⟩,?_,?_⟩
  · rw [graph,ran]
    exact i
  · rw [graph]
    exact eqn
  · intro c g ig
    have j := unique setRelation (params A g) (fun z => E z c)
    rw [relationSpec] at j
    obtain ⟨same,ag⟩ := j ig.2
    constructor
    · apply extSet H
      intro z
      exact (same z).trans (iff_of_eq (congrFun ran.symm z))
    · apply graphExt H ig.1 hf
      rw [graph]
      exact ag

end JointFoundations.FND02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Recursion Core.ClassRec Core.OrdinalRec
open private samePred representOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private ruleF ruleReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

theorem transfiniteInduction : Specs.JointFoundations.FND02.transfiniteInduction_type.{w} := by
  intro M _ E H c step x hx
  let _ := Core.interpret E
  obtain ⟨b,hb,_⟩ := exactSubset E H c.predicate.not c.params x
  have bad (t : M) : E t b ↔ E t x ∧ t ∉ classSet E c := by
    rw [hb]
    exact and_congr_right' Formula.realize_not
  apply step x hx
  intro t ht
  by_contra h
  obtain ⟨u,hu,minimal⟩ := hx.2.1 b (fun i hi => ((bad i).mp hi).1)
    ⟨t,(bad t).mpr ⟨ht,h⟩⟩
  obtain ⟨ux,nu⟩ := (bad u).mp hu
  apply nu (step u (ordMember hx ux) ?_)
  intro i hi
  by_contra nh
  exact minimal i ((bad i).mpr ⟨hx.1 u ux i hi,nh⟩) hi

theorem ordinalSegmentSup : Specs.JointFoundations.FND02.ordinalSegmentSup_type.{w} := by
  intro M _ E H k q v a _ ht ho
  obtain ⟨b,hb,_⟩ := exactImage E H q v a ht
  have ords (y : M) (hy : E y b) : isOrdSet E y := by
    obtain ⟨x,hx,h⟩ := (hb y).mp hy
    exact ho x hx y h
  obtain ⟨_,u,_,hu,upper,least,_⟩ := ordinalFamily E H b ords
  refine ⟨u,hu,fun x hx y h => upper y ((hb y).mpr ⟨x,hx,h⟩),?_⟩
  intro d hd h
  apply least d hd
  intro y hy
  obtain ⟨x,hx,w⟩ := (hb y).mp hy
  exact h x hx y w

namespace OrdinalSpecialization
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k : ℕ}
  {v : Fin k → M} {p : Rule k} {x a f b : M}

private def D : Dom k := Core.ordinal none
private def R : Rel k := Core.mem (some none) none

private theorem dom : point E D v x ↔ isOrdSet E x :=
  (ordinalRealize E (fun i : Option (Fin k) => i.elim x v) none).2.1

private theorem pred (hx : isOrdSet E x) : predSet E D R v x x :=
  fun _ => ⟨fun h => ⟨dom.mpr (ordMember hx h),h⟩,fun h => h.2⟩

private theorem predEq (H : modelsZF E) (hx : isOrdSet E x)
    (hb : predSet E D R v x b) : b = x :=
  extSet H fun t => (hb t).trans (pred (v := v) hx t).symm

private theorem down (ha : isOrdSet E a) : downward E D R v a :=
  ⟨fun _ h => dom.mpr (ordMember ha h),fun x hx t h => ha.1 x hx t h.2⟩

private theorem classIff (H : modelsZF E) (F : M → M → Prop) :
    solves E D R v p F ↔ onOrd E p v F := by
  constructor
  · intro h
    refine ⟨fun x y he => dom.mp (h.1 x y he),?_⟩
    intro x hx
    obtain ⟨uniq,b,hb,rest⟩ := h.2 x (dom.mpr hx)
    obtain rfl := predEq H hx hb
    exact ⟨uniq,rest⟩
  · intro h
    refine ⟨fun x y he => dom.mpr (h.1 x y he),?_⟩
    intro x hx
    obtain ⟨uniq,rest⟩ := h.2 x (dom.mp hx)
    exact ⟨uniq,x,pred (dom.mp hx),rest⟩

private theorem setIff (H : modelsZF E) (ha : isOrdSet E a) :
    localSolution E D R v p a f ↔ onSegment E p v a f := by
  constructor
  · rintro ⟨hd,r,hr,_,hf,step⟩
    refine ⟨hf,?_⟩
    intro x hx
    obtain ⟨b,hb,h⟩ := step x hx
    have e := predEq H (ordMember ha hx) ((samePred hd hr hx).mp hb)
    rwa [e] at h
  · rintro ⟨hf,step⟩
    obtain ⟨r,hr⟩ := representOn H D R v a
    refine ⟨down ha,r,hr,⟨fun _ => id,fun _ _ _ h _ => h⟩,hf,?_⟩
    intro x hx
    exact ⟨x,(samePred (down ha) hr hx).mpr (pred (ordMember ha hx)),step x hx⟩

end OrdinalSpecialization
open OrdinalSpecialization

theorem transfiniteRecursion : Specs.JointFoundations.FND02.transfiniteRecursion_type.{w} := by
  intro k p
  obtain ⟨q,hq⟩ := classRecursion.{w} D R p
  refine ⟨q,?_⟩
  intro M _ E H v ht
  have sl : setLikeRel E D R v := fun x hx => ⟨x,pred (dom.mp hx)⟩
  have wf : wellFoundedSets E D R v := by
    intro a ha ne
    have wo := ordinalsWellOrdered H (a := a) (fun t h => dom.mp (ha t h))
    obtain ⟨x,hx,m⟩ := wo.1 a (fun _ => id) ne
    exact ⟨x,hx,fun t h e => m t h e.2⟩
  have ct : classTotal E D R v p := by
    intro x hx b hb
    rw [predEq H (dom.mp hx) hb]
    exact ht x (dom.mp hx)
  obtain ⟨sol,ex,agree,uniq⟩ := hq E H v sl wf ct
  refine ⟨(classIff H _).mp sol,?_,?_,fun r u h => uniq r u ((classIff H _).mpr h)⟩
  · intro a ha
    obtain ⟨f,hf,un⟩ := ex a (down ha)
    exact ⟨f,(setIff H ha).mp hf,fun g hg => un g ((setIff H ha).mpr hg)⟩
  · intro a ha f hf x y
    have ag := agree a f ((setIff H ha).mpr hf) x
    exact ⟨fun h =>
      let hx := (hf.1.1.1 x).mpr ⟨y,h⟩
      ⟨hx,(ag hx y).mp h⟩,fun h => (ag h.1 y).mpr h.2⟩

namespace OrdinalSpecialization
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
variable {k : ℕ} {M : Type w} [Nonempty M] {E : M → M → Prop}

private def caseCode (s l : Rule k) : Rule (k+1) :=
  let param := fun i : Fin k => some (some (some i.succ))
  ((Core.empty v2).imp (Core.eq v0 (some (some (some 0))))) ⊓
  univ ((Core.successor v0 v3).imp (univ ((Core.eval v3 v1 v0).imp
    (ruleF s (fun i => some (some (param i))) v1 v0 v2)))) ⊓
  (((Core.empty v2).not ⊓ (exist (Core.successor v0 v3)).not).imp
    (ruleF l param v2 v1 v0))

private theorem caseReal (s l : Rule k) (v : Fin k → M) (a x g y : M) :
    ruleValue E (caseCode s l) (Fin.cons a v) x g y ↔ byCasesRule E v s l a x g y := by
  let _ := Core.interpret E
  unfold ruleValue
  simp only [caseCode, Core.satisfies, Core.empty, Core.successor, univClause, existClause,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_iff, Formula.realize_imp,
    Formula.realize_not, realEval, ruleReal, memReal, eqReal, Option.elim,
    Function.comp_def, Fin.cons_zero, Fin.cons_succ, byCasesRule, limitAt, voidSet, nextSet,
    and_assoc]

omit [Nonempty M] in
private theorem nextMem {x t : M} (h : nextSet E t x) : E t x :=
  (h t).mpr (.inr rfl)

private theorem caseTotal (H : modelsZF E) (s l : Rule k) (v : Fin k → M) (a : M)
    (hs : ∀ t, isOrdSet E t → ∀ z, ∃! y, ruleValue E s v t z y)
    (hl : ∀ x, isOrdSet E x → limitAt E x → ∀ g, graphOn E g x → ∃! y, ruleValue E l v x g y)
    (x : M) (hx : isOrdSet E x) (g : M) (hg : graphOn E g x) :
    ∃! y, byCasesRule E v s l a x g y := by
  by_cases h0 : voidSet E x
  · exact ⟨a,⟨fun _ => rfl,fun t ht => (h0 t (nextMem ht)).elim,
      fun h => (h.1 h0).elim⟩,fun _ h => h.1 h0⟩
  by_cases succ : ∃ t, nextSet E t x
  · obtain ⟨t,ht⟩ := succ
    obtain ⟨z,hz,uz⟩ := hg.1.2 t (nextMem ht)
    obtain ⟨y,hy,uy⟩ := hs t (ordMember hx (nextMem ht)) z
    refine ⟨y,⟨fun h => (h0 h).elim,?_,fun h => (h.2 ⟨t,ht⟩).elim⟩,
      fun _ h => uy _ (h.2.1 t ht z hz)⟩
    intro u hu w hw
    have e : u = t := by
      rcases (ht u).mp (nextMem hu) with h | h
      · rcases (hu t).mp (nextMem ht) with h' | h'
        · exact (noSelf H u ((ordMember hx (nextMem hu)).1 t h' u h)).elim
        · exact h'.symm
      · exact h
    subst u
    rw [uz w hw]
    exact hy
  · have lim : limitAt E x := ⟨h0,succ⟩
    obtain ⟨y,hy,uy⟩ := hl x hx lim g hg
    exact ⟨y,⟨fun h => (h0 h).elim,fun t ht => (succ ⟨t,ht⟩).elim,fun _ => hy⟩,
      fun _ h => uy _ (h.2.2 lim)⟩

end OrdinalSpecialization

theorem ordinalCaseRule : Specs.JointFoundations.FND02.ordinalCaseRule_type.{w} := by
  intro k s l
  refine ⟨caseCode s l,?_⟩
  intro M _ E H v a
  refine ⟨caseReal s l v a,?_⟩
  intro hs hl x hx g hg
  obtain ⟨y,hy,uy⟩ := caseTotal H s l v a hs hl x hx g hg
  exact ⟨y,(caseReal s l v a x g y).mpr hy,
    fun z hz => uy z ((caseReal s l v a x g z).mp hz)⟩

end JointFoundations.FND02

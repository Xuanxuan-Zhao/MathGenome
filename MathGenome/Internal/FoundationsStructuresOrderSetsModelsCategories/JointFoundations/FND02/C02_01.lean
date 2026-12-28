import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04

universe w
namespace JointFoundations.FND02
open Core Core.Collapse

theorem ordinalFacts : Specs.JointFoundations.FND02.ordinalFacts_type.{w} :=
  ⟨ordinalRealize, ordinalSegments, ordinalComparison, ordinalFamily⟩

theorem ordinalOrderType : Specs.JointFoundations.FND02.ordinalOrderType_type.{w} := by
  intro M _ E H A r wf irr total tr
  have ext : extensional (fun x => E x A) (graphValue E r) := by
    intro x hx y hy same
    rcases total x hx y hy with e | lt | gt
    · exact e
    · exact (irr x hx ((same x hx).mpr lt)).elim
    · exact (irr y hy ((same y hy).mp gt)).elim
  obtain ⟨B,f,i,_,uniq⟩ := mostowski E H A r wf ext
  refine ⟨B,f,?_,i,fun C g _ => uniq C g⟩
  obtain ⟨gr,transB,dom,funct,ran,_,rel⟩ := i
  refine ⟨transB,?_,?_,?_,?_⟩
  · intro b _ ne
    obtain ⟨x,hx,m⟩ := (foundationSemantics E).mp
      (H _ ((memZF _).mpr (by simp))) b ne
    exact ⟨x,hx,fun y hy hyx => m y hyx hy⟩
  · intro a ha h
    obtain ⟨x,hx⟩ := (ran a).mp ha
    exact irr x (dom x a hx) ((rel x x a a hx hx).mpr h)
  · intro a ha b hb
    obtain ⟨x,hx⟩ := (ran a).mp ha
    obtain ⟨y,hy⟩ := (ran b).mp hb
    rcases total x (dom x a hx) y (dom y b hy) with e | lt | gt
    · subst y
      exact .inl ((funct x (dom x a hx)).unique hx hy)
    · exact .inr (.inl ((rel x y a b hx hy).mp lt))
    · exact .inr (.inr ((rel y x b a hy hx).mp gt))
  · intro a ha b hb c hc h
    obtain ⟨x,hx⟩ := (ran a).mp ha
    obtain ⟨y,hy⟩ := (ran b).mp hb
    obtain ⟨z,hz⟩ := (ran c).mp hc
    exact (rel x z a c hx hz).mp (tr x (dom x a hx) y (dom y b hy) z (dom z c hz)
      ((rel x y a b hx hy).mpr h.1) ((rel y z b c hy hz).mpr h.2))

theorem noOrdinalSegmentIso : Specs.JointFoundations.FND02.noOrdinalSegmentIso_type.{w} := by
  intro M _ E H A I f ha seg h
  obtain ⟨_,_,dom,fn,ran,inj,rel⟩ := h
  have hi := (ordinalSegments E H A I ha).1.mpr seg
  let p : Form (Option (Fin 1)) := Core.eval (some 0) none none
  obtain ⟨d,hd,_⟩ := exactSubset E H p.not (fun _ => f) A
  have moved (x : M) : E x d ↔ E x A ∧ ¬ graphValue E f x x := by
    let s : Option (Fin 1) → M := fun i => i.elim x (fun _ => f)
    have neg := (graphLogic E s id p p p none (Core.mem none none)
      (Core.mem none none)).2.1
    exact (hd x).trans (and_congr_right fun _ =>
      neg.trans (not_congr (graphFormulas E s (some 0) none none).2.1))
  have ne : ∃ x, E x d := by
    refine ⟨I,(moved I).mpr ⟨hi,fun fixed => ?_⟩⟩
    exact ha.2.2.1 I hi ((ran I).mpr ⟨I,fixed⟩)
  obtain ⟨x,hx,m⟩ := ha.2.1 d (fun t ht => ((moved t).mp ht).1) ne
  obtain ⟨xa,bad⟩ := (moved x).mp hx
  have fixed (t : M) (lt : E t x) : graphValue E f t t := by
    by_contra hn
    exact m t ((moved t).mpr ⟨ha.1 x xa t lt,hn⟩) lt
  obtain ⟨y,fy,_⟩ := fn x xa
  have yi := (ran y).mpr ⟨x,fy⟩
  rcases ha.2.2.2.1 x xa y (seg.1 y yi) with e | lt | gt
  · exact bad (e ▸ fy)
  · obtain ⟨z,fz⟩ := (ran x).mp (seg.2.2 y yi x xa lt)
    have zx := (rel z x x y fz fy).mpr lt
    have eq := (fn z (dom z x fz)).unique fz (fixed z zx)
    exact ha.2.2.1 x xa (eq.symm ▸ zx)
  · have eq := inj x y y fy (fixed y gt)
    exact ha.2.2.1 x xa (eq.symm ▸ gt)

end JointFoundations.FND02

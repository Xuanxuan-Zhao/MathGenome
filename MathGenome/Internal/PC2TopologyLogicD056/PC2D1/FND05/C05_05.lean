import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HierarchyEvaluator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_04

namespace PC2D1.FND05.C05_05
open Lightface JumpHierarchy Oracle SequenceTrees C05_01 HierarchyEvaluator
open FND04.PairData FND04.Pair

abbrev Impl.HYP := C05_05.HYP

/-- Pull an integer predicate back along the first digit of a real. -/
private theorem firstDigit (z : Base) (A : Set ℕ)
    (h : Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ A)) :
    Delta11 (m := 0) (r := 1) z (fun _ x => x 0 0 ∈ A) := by
  let u : Numbers 0 → Reals 1 → Numbers 1 := fun _ x _ => x 0 0
  let v : Numbers 0 → Reals 1 → Reals 0 := fun _ _ => Fin.elim0
  have hm : RecursiveMap z u v := by
    constructor
    · obtain ⟨e, he⟩ := ((parts z 0 1 0).atIndex (C.const _ 0)).program
      refine ⟨e, fun a x => ?_⟩
      simpa [num, u, List.ofFn_succ, tupleT, ctx] using he (a,x)
    · obtain ⟨e, he⟩ := (C.const (ctx z 0 1).more 0).program
      refine ⟨e, fun a x i => ?_⟩
      simpa [real, interleave, Env.more, ctx] using he ((a,x),i)
  have p := preimage z u v (n := 1) (t := 0) hm (fun a _ => a 0 ∈ A)
  exact ⟨p.1 h.1, p.2 h.2⟩

theorem integerSets : Expected.integerSets := by
  intro z A
  constructor
  · intro h
    obtain ⟨C, hc⟩ := (C05_04.suslinKleene z {x | x 0 ∈ A}).mpr (firstDigit z A h)
    have hw := (KBOrder.detection C.val.tree).mpr C.property.2.1
    obtain ⟨H, hh, _⟩ := JumpHierarchy.unique z _ hw
    refine ⟨_, hw, KBOrder.recursiveKB C.property.2.2.1, H, hh, ?_⟩
    obtain ⟨_, _, eval⟩ := evaluation z C
    have red := (eval H hh).2
    rw [hc] at red
    exact red
  · rintro ⟨c, hw, hr, H, hh, ha⟩
    exact JumpHierarchy.delta z c hw hr H hh A ha

private theorem graph_eq (x : Baire) : graph x = OracleBlocks.graph x := by
  ext q
  change (∃ i, q = pairT i (x i)) ↔ x (fstT q) = sndT q
  constructor
  · rintro ⟨i,rfl⟩
    simp
  · intro h
    exact ⟨fstT q, by rw [h, (reconstruction q).1]⟩

theorem conversions : Expected.conversions := by
  obtain ⟨_, ⟨d, hd⟩, _, ⟨f, hf, h⟩⟩ := OracleBlocks.sequences
  obtain ⟨sub, hs, he⟩ := OracleBlocks.substitution
  refine ⟨f, fun e => sub e d, hf, hs.comp .id (.const d), ?_⟩
  intro e X x
  rw [graph_eq]
  refine ⟨h e X x, fun hx i => ?_⟩
  rw [he e d X _ hx]
  exact hd x i

theorem reals : Expected.reals := by
  intro z x
  change Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ graph x) ↔ _
  rw [integerSets z (graph x)]
  obtain ⟨f, g, _, _, h⟩ := conversions
  constructor
  · rintro ⟨c, hw, hr, H, hh, e, he⟩
    exact ⟨c, hw, hr, H, hh, g e, (h e _ x).2 he⟩
  · rintro ⟨c, hw, hr, H, hh, e, he⟩
    exact ⟨c, hw, hr, H, hh, f e, (h e _ x).1 he⟩

end PC2D1.FND05.C05_05

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBReductions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBCompiler
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBIteration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBParameters

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 PairData Pair
noncomputable section

-- Reassociate the two saved indices before entering the simulator.
theorem codeSubstitution : Spec.substitution := by
  obtain ⟨sim, hs, he⟩ := simulateProgram
  have hp := pairT_pr.comp (fstT_pr.comp fstT_pr)
    (pairT_pr.comp (sndT_pr.comp fstT_pr) sndT_pr)
  obtain ⟨k, hk, h⟩ := blockParameters _ ((Generated.pr _ hp).bind hs).block
  refine ⟨fun d e => k (pairT d e), hk.comp₂ pairT_pr, ?_⟩
  intro d e X Y hd
  funext x
  rw [h, Part.bind_some]
  simp only [Machine.left, Machine.right]
  exact he X d Y hd e x

private def matchBit (z v : ℕ) : ℕ := if v = sndT z then 1 else 0

private theorem matchPR : Primrec₂ matchBit :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (sndT_pr.comp Primrec.fst))
    (.const 1) (.const 0)

private theorem matchGraph (a : ℕ → ℕ) (z : ℕ) :
    matchBit z (a (fstT z)) = characteristic (graph a) z := by
  by_cases h : a (fstT z) = sndT z <;>
    simp [matchBit, characteristic, bit, graph, h]

-- Search stops on zero, so complement the membership answer.
private theorem readGraph : ∃ e, ∀ a, computes e (graph a) a := by
  have hp : Primrec (fun v : ℕ => if v = 1 then 0 else 1 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1)
  obtain ⟨e, he⟩ := (generatedSearch _ (Generated.ask.bind (.pr _ hp))).uniform
  refine ⟨e, ?_⟩
  intro a i
  rw [he]
  apply Nat.mem_rfind.mpr
  constructor
  · simp [characteristic, bit, graph]
  · intro m hm
    simp [characteristic, bit, graph, Nat.ne_of_gt hm]

-- On input (d,z), keep z while running d on the first coordinate of z.
private theorem decideGraph : ∃ transform : ℕ → ℕ, Primrec transform ∧
    ∀ d X a, computes d X a → computes (transform d) X (characteristic (graph a)) := by
  have read := (Generated.pr _ (pairT_pr.comp fstT_pr
    (fstT_pr.comp sndT_pr))).bind generatedInterpreter
  have combined := ((Generated.pr _ sndT_pr).pair read).bind
    (.pr _ (matchPR.comp fstT_pr sndT_pr))
  obtain ⟨k, hk, he⟩ := blockParameters _ combined.block
  refine ⟨k, hk, ?_⟩
  intro d X a hd z
  rw [he]
  simp only [Part.bind_some, Machine.left, Machine.right, Part.eq_some_iff.mpr (hd (fstT z)),
    Part.map_some, matchGraph]
  exact Part.mem_some _

theorem graphConversions : Spec.sequences := by
  refine ⟨?_, readGraph, ⟨matchBit, matchPR, matchGraph⟩, decideGraph⟩
  intro a i j
  simp [graph]

end
end PC2D1.FND05.OracleBlocks

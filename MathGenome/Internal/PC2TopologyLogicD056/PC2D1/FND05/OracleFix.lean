import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleFix
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND05.OracleFix
open Oracle OracleBlocks FND04 PairData Pair

theorem fixedPoint : Expected.fixedPoint := by
  obtain ⟨s, hs, _, specialize⟩ := OraclePrograms.specialization
  -- On (z, ((e,a), x)), build the interpreter input for e. The index
  -- inserted between a and x is obtained by specializing z twice.
  have ea := fstT_pr.comp sndT_pr
  have self := hs.comp (hs.comp fstT_pr fstT_pr) ea
  have pack := pairT_pr.comp (fstT_pr.comp ea)
    (pairT_pr.comp (sndT_pr.comp ea) (pairT_pr.comp self (sndT_pr.comp sndT_pr)))
  obtain ⟨t, ht⟩ := ((Generated.pr _ pack).bind generatedInterpreter).uniform
  -- Supplying t as z makes the inserted index the code now running.
  have hp : Primrec₂ (fun e a => s (s t t) (pairT e a)) :=
    hs.comp (Primrec.const (s t t)) (pairT_pr.comp Primrec.fst Primrec.snd)
  refine ⟨_, hp, hp.to_comp, ?_⟩
  intro e a X x
  rw [specialize, specialize, ht]
  simp only [Part.bind_some, Machine.left, Machine.right]

theorem graphReader : Expected.graphReader := by
  obtain ⟨membership, ⟨r, read⟩, _⟩ := OracleBlocks.sequences
  exact ⟨membership, r, fun f i => Part.eq_some_iff.mpr (read f i)⟩

end PC2D1.FND05.OracleFix

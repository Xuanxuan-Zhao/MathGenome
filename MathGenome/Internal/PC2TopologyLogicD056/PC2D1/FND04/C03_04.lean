import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Arithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BoundedTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase

namespace PC2D1.FND04.C03_04
open Arithmetic HilbertSyntax SyntaxCodes

theorem diagonal : Expected.diagonal := Diagonal.fixedPoint

theorem undefinable : Expected.undefinable := by
  let _ := standard
  intro v B hb ρ h
  have hn : ∀ i ∈ B.neg.fv, i = v := by
    simpa [Formula.fv, Formula.toFOL, FOL.Formula.neg, FOL.Formula.fv] using hb
  obtain ⟨L, hL⟩ := Diagonal.fixedPoint [] v B.neg hn
  have hQ : Hilbert.Models (Q []) ℕ :=
    fun s hs => PABase.standardPA s (Or.inl hs)
  let C := B.neg.inst v (numeral (form L.val))
  have he : PABase.sat ρ L.val ↔ PABase.sat ρ C := by
    have pair := (PABase.conjn ρ (L.val.imp C) (C.imp L.val)).mp
      (Hilbert.sound hL ℕ hQ ρ)
    exact ⟨pair.1, pair.2⟩
  unfold C at he
  rw [PABase.instn, numeral_realize, PABase.negn] at he
  exact iff_not_self ((h L).trans he)

theorem bounded : Expected.bounded := BoundedTruth.truth

end PC2D1.FND04.C03_04

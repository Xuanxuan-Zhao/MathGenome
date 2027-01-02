import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ColumnJump
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_04
import Mathlib.Data.Finset.Lattice.Fold

namespace PC2D1.FND05.D01_08
open Oracle OracleBlocks ColumnLimit FND04.PairData FND04.Pair
noncomputable section

private def approxColumn (A : Set ℕ) (x y : ℕ) : ℕ :=
  1 - characteristic A (Nat.pair x y)

private theorem columnProgram (A : Set ℕ) :
    ∃ d, C03_04.computesTwo d A (approxColumn A) := by
  have pack := Primrec₂.natPair.comp fstT_pr sndT_pr
  obtain ⟨d, hd⟩ := (((Generated.pr _ pack).bind .ask).bind
    (.pr _ (Primrec.nat_sub.comp (.const 1) Primrec.id))).uniform
  refine ⟨d, fun x y => ?_⟩
  rw [hd]
  simp [approxColumn, Machine.left, Machine.right]

theorem sacksJumpInversion : Expected.sacksJumpInversion := by
  intro J hJ hK
  obtain ⟨R, S, A, _, _, cm, _, bound, pres, ce, upd, active, _, fin, tail⟩ :=
    construction J hJ
  have cof (x) (hx : x ∉ J) (y) (hy : high (actual A) x ≤ y) :
      Nat.pair x y ∈ A := (tail x hx y hy).1
  obtain ⟨_, _, _, _, upper⟩ :=
    ColumnJump.upper J A S (least R) hK cm bound pres upd active cof
  refine ⟨A, ce, upper, (C03_04.limitLemma.1 A (characteristic J)).mpr
    ⟨approxColumn A, columnProgram A, ?_⟩⟩
  intro x
  by_cases hx : x ∈ J
  · let t := (fin x hx).toFinset
    refine ⟨t.sup id + 1, fun y hy => ?_⟩
    have hn : Nat.pair x y ∉ A := by
      intro hm
      have mem : y ∈ t := (fin x hx).mem_toFinset.mpr hm
      exact Nat.not_lt_of_ge (Finset.le_sup (f := id) mem) hy
    simp [approxColumn, characteristic, bit, hx, hn]
  · refine ⟨high (actual A) x, fun y hy => ?_⟩
    simp [approxColumn, characteristic, bit, hx, cof x hx y hy]

end
end PC2D1.FND05.D01_08

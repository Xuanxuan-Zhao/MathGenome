import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_02

namespace PC2D1.FND05.C01_03
open Register BoundedRun FND04.PairData
noncomputable section

def tau (e x : ℕ) : Part ℕ :=
  Nat.rfind fun s => Part.some (decide (1 - H e x s = 0))

def exampleProgram : Program := [.dec 0 1 0, .halt]

namespace Spec
def bounded : Prop :=
  BoundedRun.Spec.schemes ∧ BoundedRun.Spec.correct ∧ BoundedRun.Spec.stable

def least : Prop := ∀ e x s, s ∈ tau e x ↔
  haltsAt (decodeProgram e) (initial x) s ∧
  ∀ i < s, ¬ haltsAt (decodeProgram e) (initial x) i

def normal : Prop := ∀ e x, phi e x = Part.map (V e x) (tau e x)

def divergence : Prop := ∀ e x, (∀ s, H e x s = 0) ↔
  tau e x = Part.none ∧ phi e x = Part.none

def universalIndex : Prop := ∃ u, ∀ e x, phi u (pairT e x) = phi e x

def exampleRuns : Prop := ∀ tag,
  let e := encodeProgram exampleProgram tag
  (∀ s, run (decodeProgram e) (initial 0) s = initial 0) ∧
  run (decodeProgram e) (initial 1) 1 = start 1 0 ∧
  phi e 0 = Part.none ∧ tau e 1 = Part.some 2 ∧ phi e 1 = Part.some 0 ∧
  ∀ s, 2 ≤ s → V e 0 s = 0 ∧ V e 1 s = 0 ∧ H e 0 s = 0 ∧ H e 1 s = 1
end Spec
end
end PC2D1.FND05.C01_03

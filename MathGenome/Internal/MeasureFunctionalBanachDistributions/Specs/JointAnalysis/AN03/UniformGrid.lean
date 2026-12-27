import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_04

open Filter MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Grid
noncomputable section
variable {U : Ultrafilter ℕ}

def InfiniteSize (N : StarNat U) : Prop := ∀ k : ℕ, standard U k < N

def H (N : StarNat U) : InternalSet U ℕ :=
  Germ.map (fun n => (↑(Finset.Icc 1 n) : Set ℕ)) N

def toReal (n : StarNat U) : StarReal U := Germ.map (fun k : ℕ => (k : ℝ)) n

def weight (N : StarNat U) : InternalFun U ℕ ℝ :=
  Germ.map (fun n : ℕ => fun _ : ℕ => 1 / (n : ℝ)) N

def T (N : StarNat U) (j : realize (H N)) : ℝ :=
  st (toReal j.val / toReal N)

namespace Expected
def HType := ∀ {U : Ultrafilter ℕ}, StarNat U → InternalSet U ℕ
def HValue : HType := @H
def weightType := ∀ {U : Ultrafilter ℕ}, StarNat U → InternalFun U ℕ ℝ
def weightValue : weightType := @weight
def TType := ∀ {U : Ultrafilter ℕ} (N : StarNat U), realize (H N) → ℝ
def TValue : TType := @T

def gridData : Prop := ∀ {U : Ultrafilter ℕ} (N : StarNat U), InfiniteSize N →
  realize (H N) = Set.Icc 1 N ∧ Hyperfinite (H N) ∧
  (∀ j ∈ realize (H N), evalFun (weight N) j = 1 / toReal N ∧
    0 ≤ evalFun (weight N) j) ∧ hfSum (H N) (weight N) = 1 ∧
  IsStandardPart (1 / toReal N) 0 ∧
  ∀ j : realize (H N), IsFiniteReal (toReal j.val / toReal N) ∧ T N j ∈ Set.Icc 0 1

def probability : Prop := ∀ {U : Ultrafilter ℕ} (N : StarNat U), IsFree U → InfiniteSize N →
  ∃ M : InternalMass U (H N), M.family = subFamily (H N) ∧
    (∀ A, evalFun M.map A = hfSum A (weight N)) ∧
    ∃ ν : @Measure (realize (H N)) (generateFrom M.algebra),
      (∀ A ∈ M.algebra, ν A = M.cost A) ∧ ν.completion Set.univ = 1
end Expected
end
end JointAnalysis.Loeb.Grid

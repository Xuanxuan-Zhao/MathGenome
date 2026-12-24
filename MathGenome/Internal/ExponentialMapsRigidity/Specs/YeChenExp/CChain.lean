import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLoss
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green

noncomputable section

open Set Function D12Complex
open scoped BigOperators

namespace Specs.YeChenExp.CChain

open Base (unitDisk)
open Geometry (IsRiemannComponent IsHyperbolicComponent conformalRadius)
open CLossDef (hyperbolicDeriv powerModel exponentialModel rightHalfPlane finiteLoss infiniteLoss)
open Green (planeGreen)

/-- The width measured in the terminal coordinate of a backward orbit segment. -/
def iterateWidth (F : ℂ → ℂ) (U : ℕ → Set ℂ) (x : ℕ → ℂ) (i : ℕ) : ℝ :=
  conformalRadius (U i) (x i) * ‖deriv (F^[i]) (x i)‖

def iterateWidth_log_ratio_type : Prop :=
  ∀ (k : ℕ) (F : ℂ → ℂ) (U : ℕ → Set ℂ) (x : ℕ → ℂ),
    (∀ i ≤ k, IsRiemannComponent (U i) (x i)) →
    (∀ i < k, HolomorphicOn (U (i + 1)) F ∧ MapsTo F (U (i + 1)) (U i) ∧
      F (x (i + 1)) = x i ∧ deriv F (x (i + 1)) ≠ 0) →
    Real.log (iterateWidth F U x 0 / iterateWidth F U x k) =
      ∑ i ∈ Finset.range k, -Real.log (hyperbolicDeriv (U (i + 1)) (U i) F (x (i + 1)))

inductive StepModel
  | power (degree : ℕ)
  | exponential
  | biholomorphic

/-- Model loss at a target height. Biholomorphic steps contribute zero. -/
def stepLoss : StepModel → ℝ → ℝ
  | .power m => finiteLoss m
  | .exponential => infiniteLoss
  | .biholomorphic => fun _ => 0

/-- A model square on the relevant components. The height uses the pole in
the actual target domain that corresponds to zero in the full model disk. -/
def ModelCoordinates (U V S : Set ℂ) (F p : ℂ → ℂ) (z : ℂ) (u : ℝ) : Prop :=
  ∃ a ai b bi : ℂ → ℂ,
    BiholomorphicPair (connectedComponentIn U z) S a ai ∧
    BiholomorphicPair (connectedComponentIn V (F z)) unitDisk b bi ∧
    EqOn (b ∘ F) (p ∘ a) (connectedComponentIn U z) ∧
    b (F z) ≠ 0 ∧ u = planeGreen V (bi 0) (F z)

/-- The last argument is the target Green height, or zero for an onto
biholomorphic step. -/
def IsModelStep (U V : Set ℂ) (F : ℂ → ℂ) (z : ℂ) : StepModel → ℝ → Prop
  | .power m, u => 2 ≤ m ∧ ModelCoordinates U V unitDisk F (powerModel m) z u
  | .exponential, u => ModelCoordinates U V rightHalfPlane F exponentialModel z u
  | .biholomorphic, u =>
      IsBiholomorphism (connectedComponentIn U z) (connectedComponentIn V (F z)) F ∧ u = 0

/-- The first n maps, applied in order starting with F 0. -/
def chainComposition (F : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => F n ∘ chainComposition F n

def modelChain_loss_type : Prop :=
  ∀ M : ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) (U : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ) (z : ℂ)
        (model : ℕ → StepModel) (height : ℕ → ℝ),
      let mark := fun j => chainComposition F j z
      (∀ j ≤ n, mark j ∈ U j ∧ IsHyperbolicComponent (U j) (mark j)) →
      (∀ j < n,
        HolomorphicOn (connectedComponentIn (U j) (mark j)) (F j) ∧
        MapsTo (F j) (connectedComponentIn (U j) (mark j))
          (connectedComponentIn (U (j + 1)) (mark (j + 1))) ∧
        IsModelStep (U j) (U (j + 1)) (F j) (mark j) (model j) (height j) ∧
        (model j ≠ .biholomorphic → 0 < height j ∧ height j ≤ M)) →
      let loss := -Real.log (hyperbolicDeriv (U 0) (U n) (chainComposition F n) z)
      let energy := ∑ j ∈ Finset.range n, height j ^ 2
      loss = (∑ j ∈ Finset.range n, stepLoss (model j) (height j)) ∧
        c * energy ≤ loss ∧ loss ≤ C * energy

end Specs.YeChenExp.CChain

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.HyperfiniteData
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology
namespace JointAnalysis.Loeb
universe u
noncomputable section
variable {U : Ultrafilter ℕ} {X : Type u}

def weightedAbs (w F : InternalFun U X ℝ) : InternalFun U X ℝ :=
  Germ.map₂ (fun a f x => a x * |f x|) w F

def absMass (H : InternalSet U X) (w F : InternalFun U X ℝ) : StarReal U :=
  hfSum H (weightedAbs w F)

def tailSet (H : InternalSet U X) (F : InternalFun U X ℝ) (m : ℕ) : InternalSet U X :=
  Germ.map₂ (fun A f => {x | x ∈ A ∧ (m : ℝ) < |f x|}) H F

def tailMass (H : InternalSet U X) (w F : InternalFun U X ℝ) (m : ℕ) : StarReal U :=
  hfSum (tailSet H F m) (weightedAbs w F)

/-- For hyperfinite H and nonnegative weights of finite total mass.
Index n starts at zero, so the thresholds run through 1, 2, ... -/
def SIntegrable (H : InternalSet U X) (w F : InternalFun U X ℝ) : Prop :=
  IsFiniteReal (absMass H w F) ∧
    Tendsto (fun n : ℕ => st (tailMass H w F (n + 1))) atTop (𝓝 0)

namespace WeightedExpected

def absMassType := ∀ {V : Ultrafilter ℕ} {Y : Type u},
  InternalSet V Y → InternalFun V Y ℝ → InternalFun V Y ℝ → StarReal V
def absMassValue : absMassType.{u} := @absMass

def tailMassType := ∀ {V : Ultrafilter ℕ} {Y : Type u},
  InternalSet V Y → InternalFun V Y ℝ → InternalFun V Y ℝ → ℕ → StarReal V
def tailMassValue : tailMassType.{u} := @tailMass

def SIntegrableType := ∀ {V : Ultrafilter ℕ} {Y : Type u},
  InternalSet V Y → InternalFun V Y ℝ → InternalFun V Y ℝ → Prop
def SIntegrableValue : SIntegrableType.{u} := @SIntegrable

def massExists : Prop := ∀ {V : Ultrafilter ℕ} {Y : Type u} [Nonempty Y]
    (H : InternalSet V Y) (w : InternalFun V Y ℝ),
  Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) → IsFiniteReal (hfSum H w) →
  ∃ M : InternalMass V H, M.family = subFamily H ∧
    ∀ A : InternalSet V Y, evalFun M.map A = hfSum A w

def tailFinite : Prop := ∀ {V : Ultrafilter ℕ} {Y : Type u} [Nonempty Y]
    (H : InternalSet V Y) (w F : InternalFun V Y ℝ),
  Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) → IsFiniteReal (absMass H w F) →
  ∀ m : ℕ, IsFiniteReal (tailMass H w F m)

end WeightedExpected
end
end JointAnalysis.Loeb

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Transfer
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Saturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace JointAnalysis.Loeb
universe u v

/-- Extend the ordinary finite-set summation function in both arguments. -/
def hyperSum {U : Ultrafilter ℕ} {X : Type u} {R : Type v} [AddCommMonoid R]
    (s : Star U (Finset X)) (f : InternalFun U X R) : Star U R :=
  evalFun (evalFun (standard U (fun (t : Finset X) (g : X → R) => t.sum g)) s) f

namespace Expected

def transferSaturation : Prop :=
  Transfer.Expected.los.{u} ∧ Transfer.Expected.guarded.{u} ∧
  Transfer.Expected.sumTransfer.{u} ∧ countableSaturation.{u}

def envRepresentatives : Prop :=
  ∀ (U : Ultrafilter ℕ) {Γ : Transfer.Context.{u}} (a : Transfer.StarEnv U Γ),
    ∃ e : ℕ → Transfer.Env Γ, Transfer.liftEnv U e = a

def hyperSumMk : Prop :=
  ∀ (U : Ultrafilter ℕ) {X : Type u} {R : Type v} [AddCommMonoid R]
    (s : ℕ → Finset X) (f : ℕ → X → R),
    hyperSum (starMk U s) (starMk U f) = starMk U (fun i => (s i).sum (f i))

/-- An internal partition may have hyperfinitely many indices. -/
def hyperSumPartition : Prop :=
  ∀ (U : Ultrafilter ℕ) {X : Type u} {J : Type v} [DecidableEq X]
    (s : ℕ → Finset X) (t : ℕ → Finset J) (A : ℕ → J → Finset X) (f : ℕ → X → ℝ),
    Large U (fun i => Set.PairwiseDisjoint (↑(t i)) (A i) ∧ (t i).biUnion (A i) = s i) →
    hyperSum (starMk U s) (starMk U f) =
      hyperSum (starMk U t) (starMk U (fun i j => (A i j).sum (f i)))

def hyperSumLinear : Prop :=
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X)
    (f g : ℕ → X → ℝ) (a : ℕ → ℝ),
    hyperSum (starMk U s) (starMk U (fun i x => f i x + g i x)) =
      hyperSum (starMk U s) (starMk U f) + hyperSum (starMk U s) (starMk U g) ∧
    hyperSum (starMk U s) (starMk U (fun i x => a i * f i x)) =
      starMk U a * hyperSum (starMk U s) (starMk U f)

def hyperSumMono : Prop :=
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f g : ℕ → X → ℝ),
    Large U (fun i => ∀ x ∈ s i, f i x ≤ g i x) →
    hyperSum (starMk U s) (starMk U f) ≤ hyperSum (starMk U s) (starMk U g)

def hyperSumBound : Prop :=
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f g : ℕ → X → ℝ),
    Large U (fun i => ∀ x ∈ s i, |f i x| ≤ g i x) →
    evalFun (standard U (fun r : ℝ => |r|)) (hyperSum (starMk U s) (starMk U f)) ≤
      hyperSum (starMk U s) (starMk U g)

end Expected
end JointAnalysis.Loeb

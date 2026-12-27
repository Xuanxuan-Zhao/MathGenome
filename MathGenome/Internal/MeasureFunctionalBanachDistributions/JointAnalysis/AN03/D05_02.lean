import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Transfer
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Saturation

open Filter
namespace JointAnalysis.Loeb
universe u v

theorem transferSaturation :
  Transfer.Expected.los.{u} ∧ Transfer.Expected.guarded.{u} ∧
  Transfer.Expected.sumTransfer.{u} ∧ Expected.countableSaturation.{u} := by
  exact ⟨Transfer.los, Transfer.guarded, Transfer.sumTransfer, countableSaturation⟩

theorem envRepresentatives :
  ∀ (U : Ultrafilter ℕ) {Γ : Transfer.Context.{u}} (a : Transfer.StarEnv U Γ),
    ∃ e : ℕ → Transfer.Env Γ, Transfer.liftEnv U e = a := by
  intro U Γ a
  choose r hr using fun (X : Type u) (x : Γ X) => representative U X (a X x)
  exact ⟨fun i X x => r X x i, funext fun X => funext fun x => hr X x⟩

theorem hyperSumMk :
  ∀ (U : Ultrafilter ℕ) {X : Type u} {R : Type v} [AddCommMonoid R]
    (s : ℕ → Finset X) (f : ℕ → X → R),
    hyperSum (starMk U s) (starMk U f) = starMk U (fun i => (s i).sum (f i)) := by
  intros
  rfl

theorem hyperSumPartition :
  ∀ (U : Ultrafilter ℕ) {X : Type u} {J : Type v} [DecidableEq X]
    (s : ℕ → Finset X) (t : ℕ → Finset J) (A : ℕ → J → Finset X) (f : ℕ → X → ℝ),
    Large U (fun i => Set.PairwiseDisjoint (↑(t i)) (A i) ∧ (t i).biUnion (A i) = s i) →
    hyperSum (starMk U s) (starMk U f) =
      hyperSum (starMk U t) (starMk U (fun i j => (A i j).sum (f i))) := by
  intro U X J _ s t A f h
  rw [hyperSumMk, hyperSumMk, mkEq]
  change ∀ᶠ i in (U : Filter ℕ), _ at h
  exact h.mono fun i hi => by
    rw [← hi.2]
    exact Finset.sum_biUnion hi.1

theorem hyperSumLinear :
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X)
    (f g : ℕ → X → ℝ) (a : ℕ → ℝ),
    hyperSum (starMk U s) (starMk U (fun i x => f i x + g i x)) =
      hyperSum (starMk U s) (starMk U f) + hyperSum (starMk U s) (starMk U g) ∧
    hyperSum (starMk U s) (starMk U (fun i x => a i * f i x)) =
      starMk U a * hyperSum (starMk U s) (starMk U f) := by
  intro U X s f g a
  constructor
  · rw [hyperSumMk, hyperSumMk, hyperSumMk]
    exact congrArg (starMk U) (funext fun i => Finset.sum_add_distrib (s := s i) (f := f i) (g := g i))
  · rw [hyperSumMk, hyperSumMk]
    exact congrArg (starMk U) (funext fun i => (Finset.mul_sum (s i) (f i) (a i)).symm)

theorem hyperSumMono :
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f g : ℕ → X → ℝ),
    Large U (fun i => ∀ x ∈ s i, f i x ≤ g i x) →
    hyperSum (starMk U s) (starMk U f) ≤ hyperSum (starMk U s) (starMk U g) := by
  intro U X s f g h
  change ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ s i, f i x ≤ g i x at h
  change ∀ᶠ i in (U : Filter ℕ), (s i).sum (f i) ≤ (s i).sum (g i)
  exact h.mono fun _ hi => Finset.sum_le_sum hi

theorem hyperSumBound :
  ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f g : ℕ → X → ℝ),
    Large U (fun i => ∀ x ∈ s i, |f i x| ≤ g i x) →
    evalFun (standard U (fun r : ℝ => |r|)) (hyperSum (starMk U s) (starMk U f)) ≤
      hyperSum (starMk U s) (starMk U g) := by
  intro U X s f g h
  change ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ s i, |f i x| ≤ g i x at h
  change ∀ᶠ i in (U : Filter ℕ), |(s i).sum (f i)| ≤ (s i).sum (g i)
  exact h.mono fun i hi => (Finset.abs_sum_le_sum_abs (f i) (s i)).trans (Finset.sum_le_sum hi)

end JointAnalysis.Loeb

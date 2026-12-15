import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
The paper's positive index (i) is represented by (n : ℕ) with (i = n+1).
The underlying change of index is the bijection given by `Nat.succPNat`.
-/

open Filter Set
open scoped Topology BigOperators

namespace Geo05

/-- Freeness on the natural-number index set. -/
def FreeUltrafilter (ω : Ultrafilter ℕ) : Prop :=
  ω.toFilter ≤ Filter.cofinite

/-- Uniform two-sided boundedness of a real sequence. -/
def BoundedRealSequence (u : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ n, |u n| ≤ B

/-- The ultrafilter limit of a real sequence. Its convergence for bounded sequences
is specified below. -/
noncomputable def realUltraLimit (ω : Ultrafilter ℕ) (u : ℕ → ℝ) : ℝ :=
  Filter.limUnder ω.toFilter u

namespace UltraFilterSpecs

def FreeUltrafilterType : Type := Ultrafilter ℕ → Prop

def freeUltrafilterValue : FreeUltrafilterType :=
  fun ω => ω.toFilter ≤ Filter.cofinite

def BoundedRealSequenceType : Type := (ℕ → ℝ) → Prop

def boundedRealSequenceValue : BoundedRealSequenceType :=
  fun u => ∃ B : ℝ, ∀ n, |u n| ≤ B

def RealUltraLimitType : Type := Ultrafilter ℕ → (ℕ → ℝ) → ℝ

noncomputable def realUltraLimitValue : RealUltraLimitType :=
  fun ω u => Filter.limUnder ω.toFilter u

def freeUltrafilterIffNoFiniteMem : Prop :=
  ∀ ω : Ultrafilter ℕ, FreeUltrafilter ω ↔
    ∀ s : Set ℕ, s.Finite → s ∉ ω

def existsFreeUltrafilter : Prop :=
  ∃ ω : Ultrafilter ℕ, FreeUltrafilter ω

def existsUniqueUltraLimitOfIsCompact : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [T2Space X]
    (ω : Ultrafilter ℕ) (u : ℕ → X) {K : Set X},
    IsCompact K → (∀ᶠ n in ω.toFilter, u n ∈ K) →
      ∃! x, x ∈ K ∧ Tendsto u ω.toFilter (𝓝 x)

def existsUniqueUltraLimitOfBounded : Prop :=
  ∀ {X : Type*} [MetricSpace X] [ProperSpace X]
    (ω : Ultrafilter ℕ) (u : ℕ → X) (o : X) (R : ℝ),
    (∀ n, dist (u n) o ≤ R) →
      ∃! x, x ∈ Metric.closedBall o R ∧ Tendsto u ω.toFilter (𝓝 x)

def tendstoRealUltraLimit : Prop :=
  ∀ (ω : Ultrafilter ℕ) {u : ℕ → ℝ}, BoundedRealSequence u →
    Tendsto u ω.toFilter (𝓝 (realUltraLimit ω u))

def realUltraLimitEqOfTendsto : Prop :=
  ∀ (ω : Ultrafilter ℕ) {u : ℕ → ℝ} {a : ℝ},
    Tendsto u ω.toFilter (𝓝 a) → realUltraLimit ω u = a

def realUltraLimitLe : Prop :=
  ∀ (ω : Ultrafilter ℕ) {u v : ℕ → ℝ},
    BoundedRealSequence u → BoundedRealSequence v →
    (∀ᶠ n in ω.toFilter, u n ≤ v n) →
      realUltraLimit ω u ≤ realUltraLimit ω v

def realUltraLimitEqOfTendstoAtTop : Prop :=
  ∀ {ω : Ultrafilter ℕ}, FreeUltrafilter ω → ∀ {u : ℕ → ℝ} {a : ℝ},
    Tendsto u atTop (𝓝 a) → realUltraLimit ω u = a

/-- Product-topology convergence also gives the required finite-tuple result. -/
def tendstoContinuousAtRealUltraLimits : Prop :=
  ∀ {ι Y : Type*} [TopologicalSpace Y] (ω : Ultrafilter ℕ)
    (u : ι → ℕ → ℝ) (g : (ι → ℝ) → Y),
    (∀ j, BoundedRealSequence (u j)) →
    ContinuousAt g (fun j => realUltraLimit ω (u j)) →
      Tendsto (fun n => g (fun j => u j n)) ω.toFilter
        (𝓝 (g (fun j => realUltraLimit ω (u j))))

def realUltraLimitContinuousAt : Prop :=
  ∀ {ι : Type*} (ω : Ultrafilter ℕ) (u : ι → ℕ → ℝ) (g : (ι → ℝ) → ℝ),
    (∀ j, BoundedRealSequence (u j)) →
    ContinuousAt g (fun j => realUltraLimit ω (u j)) →
      realUltraLimit ω (fun n => g (fun j => u j n)) =
        g (fun j => realUltraLimit ω (u j))

def realUltraLimitSum : Prop :=
  ∀ {ι : Type*} (ω : Ultrafilter ℕ) (s : Finset ι) (u : ι → ℕ → ℝ),
    (∀ j ∈ s, BoundedRealSequence (u j)) →
      realUltraLimit ω (fun n => ∑ j ∈ s, u j n) = ∑ j ∈ s, realUltraLimit ω (u j)

def realUltraLimitMax : Prop :=
  ∀ (ω : Ultrafilter ℕ) {u v : ℕ → ℝ},
    BoundedRealSequence u → BoundedRealSequence v →
      realUltraLimit ω (fun n => max (u n) (v n)) =
        max (realUltraLimit ω u) (realUltraLimit ω v)

/-- Mathlib's square root is continuous on all of ℝ, including the nonnegative data
used in the paper. -/
def realUltraLimitSqrt : Prop :=
  ∀ (ω : Ultrafilter ℕ) {u : ℕ → ℝ}, BoundedRealSequence u →
    realUltraLimit ω (fun n => Real.sqrt (u n)) = Real.sqrt (realUltraLimit ω u)

end UltraFilterSpecs
end Geo05

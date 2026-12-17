import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeBases
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Module
open scoped Asymptotics Topology BigOperators

namespace ComplexShiftLimits.ScaleBasisSpec

open LatticeSpec
noncomputable section

abbrev Frequency {s : ℕ} (L : Submodule ℤ (ExponentVector s)) := ℕ → L →ₗ[ℤ] ℝ

abbrev normalize {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℝ) (τ : Frequency L) (j : ℕ) (v : L) (n : ℕ) : ℝ :=
  τ n v / N n ^ j

abbrev BoundedAt {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℝ) (τ : Frequency L) (j : ℕ) (v : L) : Prop :=
  (fun n => τ n v) =O[atTop] (fun n => N n ^ j)

abbrev VanishingAt {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℝ) (τ : Frequency L) (j : ℕ) (v : L) : Prop :=
  (fun n => τ n v) =o[atTop] (fun n => N n ^ j)

/-- One subsequence for all lattice vectors and orders through the height bound. -/
def extractFrequencyLimitsStatement : Prop :=
  ∀ {s D : ℕ} {L : Submodule ℤ (ExponentVector s)} (N : ℕ → ℝ) (τ : Frequency L),
    ∃ (σ : ℕ → ℕ) (limit : L → ℕ → EReal), StrictMono σ ∧
      ∀ v j, j ≤ D →
        Tendsto (fun n => (normalize (N ∘ σ) (τ ∘ σ) j v n : EReal))
          atTop (𝓝 (limit v j))

/-- The filtration is taken inside the original lattice, even if it is
unsaturated in the ambient integer module. -/
def frequencyFiltrationStatement : Prop :=
  ∀ {s D : ℕ} {L : Submodule ℤ (ExponentVector s)} (N : ℕ → ℝ) (τ : Frequency L),
    Tendsto N atTop atTop → (∀ v, BoundedAt N τ D v) →
    ∃ B C : ℕ → Submodule ℤ (ExponentVector s),
      (∀ j, IsPureIn (B j) L ∧ IsPureIn (C j) L) ∧
      (∀ j (v : L), (v.val ∈ B j ↔ BoundedAt N τ j v) ∧
        (v.val ∈ C j ↔ VanishingAt N τ j v)) ∧
      (∀ j, C j ≤ B j ∧ B j ≤ C (j + 1)) ∧ B D = L

abbrev basisPrefix {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (r : ℕ) (h : r ≤ m) : Submodule ℤ (ExponentVector s) :=
  Submodule.span ℤ (Set.range fun i : Fin r => (b (Fin.castLE h i)).val)

/-- The common-degree independence excludes zero leading coefficients.
Degree zero records the bounded entries and their actual limiting frequencies. -/
structure IsAdaptedFrequencyBasis {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℝ) (τ : Frequency L) (D : ℕ) (b : Basis (Fin m) ℤ L)
    (d : Fin m → ℕ) (β : Fin m → ℝ) : Prop where
  boundedPrefix : ∀ j ≤ D, ∃ (r : ℕ) (h : r ≤ m), ∀ v : L,
    v.val ∈ basisPrefix b r h ↔ BoundedAt N τ j v
  vanishingPrefix : ∀ j, 0 < j → j ≤ D →
    ∃ (r : ℕ) (h : r ≤ m), ∀ v : L,
      v.val ∈ basisPrefix b r h ↔ VanishingAt N τ j v
  degree_le : ∀ i, d i ≤ D
  leastDegree : ∀ i j, j ≤ D → (BoundedAt N τ j (b i) ↔ d i ≤ j)
  limit : ∀ i, Tendsto (normalize N τ (d i) (b i)) atTop (𝓝 (β i))
  movingDiverges : ∀ i, 0 < d i →
    Tendsto (fun n => |τ n (b i)| / N n ^ (d i - 1)) atTop atTop
  independent : ∀ j, 0 < j → LinearIndependent ℚ
    (fun i : {i : Fin m // d i = j ∧ β i ≠ 0} => β i.val)
  separates : ∀ a < D, ∀ l : Fin m → ℤ,
    (∀ i, d i ≤ a → l i = 0) → (∃ i, l i ≠ 0) →
    Tendsto (fun n => |∑ i, (l i : ℝ) * τ n (b i)| / N n ^ a) atTop atTop

/-- The adapted basis and all separation estimates hold on the same subsequence. -/
def separateFrequencyScalesStatement : Prop :=
  ∀ {s D : ℕ} {L : Submodule ℤ (ExponentVector s)} (N : ℕ → ℝ) (τ : Frequency L),
    Tendsto N atTop atTop → (∀ v, BoundedAt N τ D v) →
    ∃ (σ : ℕ → ℕ) (limit : L → ℕ → EReal) (m : ℕ) (b : Basis (Fin m) ℤ L)
      (d : Fin m → ℕ) (β : Fin m → ℝ),
      StrictMono σ ∧
      (∀ v j, j ≤ D → Tendsto
        (fun n => (normalize (N ∘ σ) (τ ∘ σ) j v n : EReal)) atTop (𝓝 (limit v j))) ∧
      IsAdaptedFrequencyBasis (N ∘ σ) (τ ∘ σ) D b d β

end

end ComplexShiftLimits.ScaleBasisSpec

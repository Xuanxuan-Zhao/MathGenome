import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.Ultra

open Specs.YeChenExp.Limits

def freeUltrafilter_nonempty_type : Prop :=
  Nonempty FreeUltrafilter

def ultralimit_existsUnique_type : Prop :=
  ∀ {ι X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (U : Ultrafilter ι) (f : ι → X), ∃! x, Tendsto f U.toFilter (𝓝 x)

def eventually_le_total_type : Prop :=
  ∀ {ι X : Type*} [LinearOrder X] (U : Ultrafilter ι) (a b : ι → X),
    (∀ᶠ n in U.toFilter, a n ≤ b n) ∨ ∀ᶠ n in U.toFilter, b n ≤ a n

/-- Marks only need to lie in their moving sets eventually. -/
def eventually_forall_iff_sequence_type : Prop :=
  ∀ {ι X : Type*} (U : Ultrafilter ι) (S : ι → Set X) (P : ι → X → Prop),
    (∀ᶠ n in U.toFilter, ∀ x ∈ S n, P n x) ↔
      ∀ x : ι → X, (∀ᶠ n in U.toFilter, x n ∈ S n) → ∀ᶠ n in U.toFilter, P n (x n)

/-- The first `j` conditions are indexed by `1, …, j`. -/
noncomputable def diagonalIndex (A : ℕ → Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => ∀ k, 0 < k → k ≤ j → n ∈ A k) n

abbrev diagonalIndex_type := (ℕ → Set ℕ) → ℕ → ℕ

def diagonalIndex_greatest_type : Prop :=
  ∀ (A : ℕ → Set ℕ) (n : ℕ),
    IsGreatest {j | j ≤ n ∧ ∀ k, 0 < k → k ≤ j → n ∈ A k} (diagonalIndex A n)

def tendsto_diagonalIndex_type : Prop :=
  ∀ (U : FreeUltrafilter) (A : ℕ → Set ℕ),
    (∀ k, 0 < k → A k ∈ freeFilter U) → Tendsto (diagonalIndex A) (freeFilter U) atTop

def subsequence_mem_eventually_type : Prop :=
  ∀ (U : FreeUltrafilter) (A : ℕ → Set ℕ), (∀ k, 0 < k → A k ∈ freeFilter U) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, 0 < k → ∀ᶠ m in atTop, s m ∈ A k

def diagonal_product_rows_type : Prop :=
  ∀ (V U : FreeUltrafilter) (A : ℕ → Set (ℕ × ℕ)) (h₀ : ℕ),
    Antitone A →
    (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    ∃ h : ℕ → ℕ, h 0 = h₀ ∧
      (∀ k, 0 < k → k ≤ h k ∧ {n | (h k, n) ∈ A k} ∈ freeFilter U) ∧
      (let B : ℕ → Set ℕ := fun k => {n | (h k, n) ∈ A k}
       let r : ℕ → ℕ := fun n => h (diagonalIndex B n)
       Tendsto r (freeFilter U) atTop ∧
         ∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k)

/-- A compact exhaustion is used through its cofinality among compact test sets. -/
def diagonal_compact_convergence_type : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (V U : FreeUltrafilter) (O : ℕ × ℕ → Set X) (D : Set X)
    (F : ℕ × ℕ → X → Y) (f : X → Y) (K : ℕ → Set X)
    (A : ℕ → Set (ℕ × ℕ)),
    (∀ k, IsCompact (K k) ∧ K k ⊆ D) → Monotone K →
    (∀ L : Set X, IsCompact L → L ⊆ D → ∃ k, L ⊆ K k) →
    Antitone A → (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    CompactConvergesOn (jointFilter (freeFilter V) (freeFilter U)) O D F f →
    ∃ r : ℕ → ℕ, Tendsto r (freeFilter U) atTop ∧
      (∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k) ∧
      CompactConvergesOn (freeFilter U) (fun n => O (r n, n)) D (fun n => F (r n, n)) f

/-- The compact diagonal also preserves eventual holomorphy on the moving domains. -/
def diagonal_holomorphic_convergence_type : Prop :=
  ∀ (V U : FreeUltrafilter) (O : ℕ × ℕ → Set ℂ) (D : Set ℂ)
    (F : ℕ × ℕ → ℂ → ℂ) (f : ℂ → ℂ) (A : ℕ → Set (ℕ × ℕ)),
    Antitone A → (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    HolomorphicConvergesOn (jointFilter (freeFilter V) (freeFilter U)) O D F f →
    ∃ r : ℕ → ℕ, Tendsto r (freeFilter U) atTop ∧
      (∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k) ∧
      HolomorphicConvergesOn (freeFilter U) (fun n => O (r n, n)) D (fun n => F (r n, n)) f

/-- Testing all moving marks also detects failure of a uniform comparison constant. -/
def uniform_bound_iff_sequence_type : Prop :=
  ∀ {X : Type*} (U : FreeUltrafilter) (S : ℕ → Set X) (a b : ℕ → X → ℝ)
    (_hb : ∀ᶠ n in freeFilter U, ∀ x ∈ S n, 0 ≤ b n x),
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, ∀ x ∈ S n, a n x ≤ C * b n x) ↔
      ∀ x : ℕ → X, (∀ᶠ n in freeFilter U, x n ∈ S n) →
        EventuallyBoundedBy (freeFilter U) (fun n => a n (x n)) (fun n => b n (x n))

def tendsto_joint_of_iterated_type : Prop :=
  ∀ {H N X : Type*} [TopologicalSpace X] (V : Filter H) (U : Filter N)
    (f : H × N → X) (g : H → X) (x : X),
    (∀ᶠ h in V, Tendsto (fun n => f (h, n)) U (𝓝 (g h))) →
    Tendsto g V (𝓝 x) → Tendsto f (jointFilter V U) (𝓝 x)

/-- The chosen radius is a single positive real throughout the inner eventual assertion. -/
def exists_row_with_radius_type : Prop :=
  ∀ {I : Type*} (V U : FreeUltrafilter) (m : ℕ) (s : Finset I)
    (A : I → Set (ℕ × ℕ)) (P : ℕ → ℕ → ℝ → Prop),
    (∀ i ∈ s, A i ∈ jointFilter (freeFilter V) (freeFilter U)) →
    (∀ᶠ h in freeFilter V, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in freeFilter U, P h n r) →
    ∃ h ≥ m, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in freeFilter U, P h n r ∧ ∀ i ∈ s, (h, n) ∈ A i

end Specs.YeChenExp.Ultra

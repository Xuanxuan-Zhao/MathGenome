import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Compactness.SigmaCompact

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace YeChenII.LimitsSpec

open LimitSpec

def FreeUltrafilterExists : Prop := Nonempty FreeUltrafilter

def EventuallyJoint : Prop :=
  ∀ {ι κ : Type*} (outer : Filter ι) (inner : Filter κ) (P : ι × κ → Prop),
    (∀ᶠ p in jointFilter outer inner, P p) ↔
      ∀ᶠ i in outer, ∀ᶠ j in inner, P (i, j)

def InnerTendstoJoint : Prop :=
  ∀ {ι κ Y : Type*} [TopologicalSpace Y] (outer : Filter ι) (inner : Filter κ)
    (f : ι → κ → Y) (y : Y),
    InnerTendsto outer inner f y →
      Tendsto (fun p : ι × κ => f p.1 p.2) (jointFilter outer inner) (𝓝 y)

def IteratedTendstoJoint : Prop :=
  ∀ {ι κ Y : Type*} [TopologicalSpace Y] (outer : Filter ι) (inner : Filter κ)
    (f : ι → κ → Y) (y : Y),
    IteratedTendsto outer inner f y →
      Tendsto (fun p : ι × κ => f p.1 p.2) (jointFilter outer inner) (𝓝 y)

def CompactUltralimit : Prop :=
  ∀ {ι Y : Type*} [TopologicalSpace Y] (u : Ultrafilter ι) (K : Set Y) (f : ι → Y),
    IsCompact K → (∀ᶠ i in u.toFilter, f i ∈ K) →
      ∃ y ∈ K, Tendsto f u.toFilter (𝓝 y)

def CompactJointUltralimit : Prop :=
  ∀ {ι κ Y : Type*} [TopologicalSpace Y] (u : Ultrafilter ι) (v : Ultrafilter κ)
    (K : Set Y) (f : ι → κ → Y),
    IsCompact K → (∀ᶠ p in jointFilter u.toFilter v.toFilter, f p.1 p.2 ∈ K) →
      ∃ y ∈ K, Tendsto (fun p : ι × κ => f p.1 p.2)
        (jointFilter u.toFilter v.toFilter) (𝓝 y)

def CompactSubsequence : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (K : Set Y) (f : ℕ → Y),
    IsCompact K → (∃ᶠ n in ordinaryFilter, f n ∈ K) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ k, f (σ k) ∈ K) ∧ Tendsto (f ∘ σ) ordinaryFilter (𝓝 y)

def ContinuousOperation : Prop :=
  ∀ {ι X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (l : Filter ι) (f : ι → X) (g : ι → Y) (x : X) (y : Y) (op : X × Y → Z),
    Tendsto f l (𝓝 x) → Tendsto g l (𝓝 y) → ContinuousAt op (x, y) →
      Tendsto (fun i => op (f i, g i)) l (𝓝 (op (x, y)))

def FiniteLabelSelection : Prop :=
  ∀ {ι A : Type*} [Finite A] (u : Ultrafilter ι) (P : ι → A → Prop),
    (∀ᶠ i in u.toFilter, ∃ a, P i a) → ∃ a, ∀ᶠ i in u.toFilter, P i a

/-- Choice sets may vary with the index. Finiteness is unnecessary for this test. -/
def UniformOfSelections : Prop :=
  ∀ {ι A : Type*} (l : Filter ι) (choices : ι → Set A) (P : ι → A → Prop),
    (∀ i, (choices i).Nonempty) →
      ((∀ᶠ i in l, ∀ a ∈ choices i, P i a) ↔
        ∀ a : ι → A, (∀ i, a i ∈ choices i) → ∀ᶠ i in l, P i (a i))

/-- Ordinary eventual assertions can be tested on sequences approaching the
ordinary filter, followed by a free ultrafilter on the sequence indices. -/
def EventuallyOfUltrafilterTests : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated] (u : FreeUltrafilter) (P : ι → Prop),
    (∀ᶠ i in l, P i) ↔
      ∀ s : ℕ → ι, Tendsto s ordinaryFilter l → ∀ᶠ n in freeFilter u, P (s n)

def IncreasingTestDepth : Prop :=
  ∀ (u : FreeUltrafilter) (P : ℕ → ℕ → Prop),
    (∀ j, ∀ᶠ n in freeFilter u, P j n) →
      ∃ d : ℕ → ℕ, Tendsto d (freeFilter u) atTop ∧
        (∀ n, d n ≤ n) ∧ ∀ n j, j < d n → P j n

def SubsequenceTests : Prop :=
  ∀ (u : FreeUltrafilter) (P : ℕ → ℕ → Prop),
    (∀ j, ∀ᶠ n in freeFilter u, P j n) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k j, j ≤ k → P j (σ k)

/-- With zero-based indexing, the first k + 1 tests pass to precision
1 / (k + 1) at the k-th selected index. -/
def SubsequenceErrors : Prop :=
  ∀ (u : FreeUltrafilter) (error : ℕ → ℕ → ℝ),
    (∀ j ε, 0 < ε → ∀ᶠ n in freeFilter u, error j n < ε) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ k j, j ≤ k → error j (σ k) < 1 / ((k : ℝ) + 1)

def CofinalCompactExhaustion : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X), IsOpen U →
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ j, IsCompact (K j) ∧ K j ⊆ U) ∧
        ∀ C : Set X, IsCompact C → C ⊆ U → ∃ j, C ⊆ K j

def SubsequenceLocallyUniformlyOn : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (u : FreeUltrafilter) (distance : Y → Y → ℝ) (domains : ℕ → Set X)
    (f : ℕ → X → Y) (U : Set X) (g : X → Y),
    IsOpen U → TendstoLocallyUniformlyOn (freeFilter u) distance domains f U g →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformlyOn ordinaryFilter distance (domains ∘ σ) (f ∘ σ) U g

/-- Strong local L¹ tested by the integral of the nonnegative norm of the
difference. The measure can be plane area on a disk or on a punctured disk. -/
def SubsequenceLocalL1 : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [NormedAddCommGroup E]
    (u : FreeUltrafilter) (μ : Measure X) (U : Set X) (f : ℕ → X → E) (g : X → E),
    IsOpen U →
    (∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in freeFilter u, (∫⁻ x in K, ‖f n x - g x‖ₑ ∂μ) < ENNReal.ofReal ε) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ k in ordinaryFilter, (∫⁻ x in K, ‖f (σ k) x - g x‖ₑ ∂μ) < ENNReal.ofReal ε

end YeChenII.LimitsSpec

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius
import Mathlib.MeasureTheory.Measure.Hausdorff

open Set
open scoped MeasureTheory

namespace YeChenII.RepellerCodesSpec

open DiskSpec
open RatdefsSpec (Rat ratIterate)
open D12Complex.Mobius (IsMobiusTransformation)

/-- The composition indexed by a word, with the first letter applied last. -/
def wordMap (g : Fin 2 → ℂ → ℂ) : (n : ℕ) → (Fin n → Fin 2) → ℂ → ℂ
  | 0, _ => id
  | n + 1, w => g (w 0) ∘ wordMap g n (Fin.tail w)

/-- The intersection of the unions of the closed cylinders at each depth. -/
def codedSet (g : Fin 2 → ℂ → ℂ) (D : Set ℂ) : Set ℂ :=
  ⋂ n : ℕ, ⋃ w : Fin n → Fin 2, wordMap g n w '' D

/-- One-dimensional Hausdorff nullity in the manuscript's spherical metric. -/
def SphericalLengthZero (K : Set S) : Prop :=
  ∃ m : MetricSpace S,
    ∃ ht : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S),
    (∀ x y, @dist S m.toDist x y = sphericalDist x y) ∧
    @MeasureTheory.Measure.hausdorffMeasure S
      m.toEMetricSpace
      (inferInstance : MeasurableSpace S)
      (by
        change @BorelSpace S m.toUniformSpace.toTopologicalSpace _
        rw [ht]
        infer_instance) 1 K = 0

/-- The compact coded repeller for two disjoint contracting inverse branches.
The disk and derivative bounds are in the same Möbius coordinate. -/
def repellerCodes_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {N : ℕ}, 0 < N →
    ∀ (P : S → S), IsMobiusTransformation P →
    ∀ (a : ℂ) (R R' : ℝ), 0 < R → R < R' →
    ∀ (g : Fin 2 → ℂ → ℂ),
      (∀ i, UnivalentOn (disk a R') (g i)) →
      (∀ i, MapsTo (g i) (Metric.closedBall a R) (disk a R)) →
      Disjoint (g 0 '' Metric.closedBall a R) (g 1 '' Metric.closedBall a R) →
      (∀ i, ∀ z ∈ Metric.closedBall a R, ‖deriv (g i) z‖ < 1 / 4) →
      (∀ i, ∀ z ∈ disk a R', ratIterate f N (P (sphereFinite (g i z))) =
        P (sphereFinite z)) →
      let D := Metric.closedBall a R
      let K := (P ∘ sphereFinite) '' codedSet g D
      K.Nonempty ∧ IsCompact K ∧
        K ⊆ (P ∘ sphereFinite) '' (g 0 '' D ∪ g 1 '' D) ∧
        ratIterate f N '' K = K ∧ SphericalLengthZero K ∧
        K ⊆ DynSpec.juliaSet f ∧ CoverdefsSpec.IsUniformlyPerfect {K}

end YeChenII.RepellerCodesSpec

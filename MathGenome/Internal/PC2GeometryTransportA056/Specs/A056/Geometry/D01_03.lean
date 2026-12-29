import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.Geometry.D01_03Spec

def minkowskiUniqueness : Prop :=
  ∀ {m : ℕ}, 1 ≤ m →
    ∀ K L : ConvexBody (E (m+1)), (interior (K : Set (E (m+1)))).Nonempty →
      (interior (L : Set (E (m+1)))).Nonempty →
      (mixedAreaMeasure (fun _ : Fin m => K) = mixedAreaMeasure (fun _ : Fin m => L) ↔
        ∃ b : E (m+1), (L : Set (E (m+1))) = (fun x => x + b) '' (K : Set (E (m+1))))

def minkowskiCharacterization : Prop :=
  ∀ {m : ℕ}, 1 ≤ m →
    ∀ (μ : Measure (Metric.sphere (0 : E (m+1)) 1)) [IsFiniteMeasure μ], μ ≠ 0 →
    let realizes := fun K : ConvexBody (E (m+1)) =>
      (interior (K : Set (E (m+1)))).Nonempty ∧
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : E (m+1)) 1)) = μ
    (∃ K, realizes K ∧ ∀ L, realizes L →
      ∃ b : E (m+1), (L : Set (E (m+1))) = (fun x => x + b) '' (K : Set (E (m+1)))) ↔
    (∫ u, u.val ∂μ) = 0 ∧ ∀ e : E (m+1), ‖e‖ = 1 → 0 < μ {u | ⟪e, u.val⟫ ≠ 0}

end A056.Geometry.D01_03Spec

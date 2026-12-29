import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimalLink

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace A056
open SmoothLink

/-- The geometric data and stability inequality hold for the same orientation
and tangent planes. Smooth tests are represented by local ambient extensions. -/
def coneSecondVariationSpec : Prop :=
  ∀ {m : ℕ} {s : Set (E (m+1))}
    {C : Varifold (univ : Set (E (m+1))) m},
    2 ≤ m → m ≤ 6 → GloballyMinimizesPerimeter s → C.IsUnitBoundary s →
    C.val ≠ 0 → C.IsCone →
    (∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) →
    let M := Subtype.val '' C.M
    let S := M ∩ Metric.sphere 0 1
    ∃ (T P : E (m+1) → Submodule ℝ (E (m+1))) (ν : E (m+1) → E (m+1)),
      S.Nonempty ∧ IsCompact S ∧ IsLink S T ∧
      regularCone S = M \ {0} ∧ IsRegularCone S P ∧
      LinkNormal S T ν ∧ UnitNormal (regularCone S) P ν ∧
      (∃ n, IsOutwardPolar s C.weight n ∧ ∀ y ∈ regularCone S,
        y ∈ reducedBoundary C.weight n ∧ ν y = reducedNormal C.weight n y) ∧
      coneArea S = Measure.map (fun z : ℝ × E (m+1) => z.1 • z.2)
        (((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun r => ENNReal.ofReal (r ^ (m-1)))).prod (linkArea S)) ∧
      (∀ x ∈ S,
        (∑ i, secondForm S T ν x (fun _ => frame T x i)) = 0 ∧
        ∀ r : ℝ, 0 < r →
          ν (r • x) = ν x ∧
          (∀ v, v ∈ P (r • x) ↔ ∃ (a : ℝ) (w : E (m+1)), w ∈ T x ∧ v = a • x + r • w) ∧
          (∀ (a b : ℝ) (v w : E (m+1)), v ∈ T x → w ∈ T x →
            coneMetric P (r • x) (a • x + r • v) (b • x + r • w) =
              a*b + r^2 * SmoothLink.metric T x v w) ∧
          coneShape S P ν (r • x) x = 0 ∧
          (∀ v ∈ T x, coneShape S P ν (r • x) v = r⁻¹ • shape S T ν x v) ∧
          (∑ i, ⟪coneShape S P ν (r • x) (frame P (r • x) i), frame P (r • x) i⟫_ℝ) = 0) ∧
      ∀ F : E (m+1) → ℝ,
        (∃ K : Set (E (m+1)), IsCompact K ∧ 0 ∉ K ∧
          ∀ x ∈ regularCone S, x ∉ K → F x = 0) →
        (∀ x ∈ regularCone S, ∃ (f : E (m+1) → ℝ) (O : Set (E (m+1))),
          O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧
          ∀ᶠ y in 𝓝 x, y ∈ regularCone S → f y = F y) →
        0 ≤ coneIntegral S (fun y =>
          ‖gradient (regularCone S) P F y‖ ^ 2 -
          (∑ i, ‖coneShape S P ν y (frame P y i)‖ ^ 2) * F y ^ 2)

end A056

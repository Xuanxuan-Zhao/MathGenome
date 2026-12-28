import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SheetCount

open D04 MeasureTheory
open scoped ENNReal
namespace Specs.FourVolumeAnalysis.AN02

def borel_sheets : Prop :=
  ∀ {n : ℕ} {V : Set (E n)} {U S : ℕ → Set (E n)} {φ : ℕ → E n → E n},
    IsOpen V → (∀ j, IsOpen (U j)) → (∀ j, Set.MapsTo (φ j) (U j) V) →
    (∀ j, Set.InjOn (φ j) (U j)) → (∀ j, ContDiffOn ℝ 1 (φ j) (U j)) →
    (∀ j, ∀ x ∈ U j, (fderiv ℝ (φ j) x).det ≠ 0) →
    (∀ j, S j ⊆ U j) → (∀ j, MeasurableSet (S j)) →
    let N := fun y => ∑' j, (φ j '' S j).indicator (fun _ => (1 : ℝ≥0∞)) y
    (∀ j, MeasurableSet (φ j '' S j)) ∧ Measurable N ∧
    (∀ h : E n → ℝ≥0∞, Measurable (fun y : V => h y) →
      (∑' j, ∫⁻ x in S j, h (φ j x) * ENNReal.ofReal (absJacobianValue (φ j) x)) =
        ∫⁻ y in V, h y * N y) ∧
    (Pairwise (fun i j => Disjoint (S i) (S j)) →
      ∀ f : E n → E n, (∀ j, Set.EqOn (φ j) f (S j)) → ∀ y,
      let P := {x // x ∈ (⋃ j, S j) ∧ f x = y}
      (∃ e : P ≃ {j // y ∈ φ j '' S j}, ∀ x, x.val ∈ S (e x).val) ∧
      N y = (ENat.card P : ℝ≥0∞)) ∧
    (∀ h : E n → ℝ, Measurable (fun y : V => h y) →
      (∫⁻ y in V, ENNReal.ofReal |h y| * N y) < ∞ →
      let F := fun j x => h (φ j x) * absJacobianValue (φ j) x
      let G := fun y => h y * (N y).toReal
      volume {y ∈ V | N y = ∞ ∧ h y ≠ 0} = 0 ∧
      (∀ y, N y = ∞ → G y = 0) ∧
      (∀ j, IntegrableOn (F j) (S j)) ∧ IntegrableOn G V ∧
      Summable (fun j => ∫ x in S j, |F j x|) ∧
      Summable (fun j => |∫ x in S j, F j x|) ∧
      (∑' j, ∫ x in S j, F j x) = ∫ y in V, G y)

end Specs.FourVolumeAnalysis.AN02

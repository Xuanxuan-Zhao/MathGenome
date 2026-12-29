import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridExpectations
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MeanFlatExtension
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT_PROPERTIES

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace A056.Flat.RandomGrid
open GridSweep
attribute [local instance] group uniform topology compatible

section
variable [Fact IntegerFlatMetric.Spec.laws] {N : ℕ} {m k : ℤ}

def Extension (δ : ℝ) (L C : ℝ≥0∞)
    (R : E N → PolyhedralChain N m →+ PolyhedralChain N k)
    (F : Chain N m → E N → Chain N k) : Prop :=
  let μ := gridLaw N δ
  (∀ A, @Measurable _ _ _ (borel (Chain N k)) (F A)) ∧
  (∀ T, F (embed T) =ᵐ[μ] fun v => embed (R v T)) ∧
  (∀ A B, ∀ᵐ v ∂μ, F (A+B) v = F A v + F B v) ∧
  (∀ A B, (∫⁻ v, edist (F A v) (F B v) ∂μ) ≤ L * edist A B) ∧
  (∀ A, (∫⁻ v, mass (F A v) ∂μ) ≤ C * mass A) ∧
  (∀ A (T : ℕ → PolyhedralChain N m), Tendsto (fun i => embed (T i)) atTop (𝓝 A) →
    (∑' i, edist (embed (T i)) (embed (T (i+1)))) < ∞ →
      ∀ᵐ v ∂μ, Tendsto (fun i => embed (R v (T i))) atTop (𝓝 (F A v))) ∧
  ∀ K, IsChainBox K → ∀ J, IsChainBox J → nearby (2*N*δ) K ⊆ J →
    ∀ A ∈ inSet K m, ∀ᵐ v ∂μ, F A v ∈ inSet J k

abbrev Family (N : ℕ) (d : ℤ → ℤ) := ∀ m : ℤ, Chain N m → E N → Chain N (d m)

variable [Fact PolyhedralOperations.Spec.boundary]

def Identity (F : Family N (fun m => m)) (H : Family N (· + 1)) (A : Chain N m) (v : E N) : Prop :=
  F m A v - A =
    (add_sub_cancel_right m 1 ▸ boundary (H m A v) : Chain N m) +
    (sub_add_cancel m 1 ▸ H (m-1) (boundary A) v : Chain N m)
end

def Spec.extension : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
  ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η →
  ∃ (P : E N → Pushes N) (S : E N → Fin N → Step N)
    (F : Family N (fun m => m)) (H : Family N (· + 1)),
    (∀ v ∈ gridShifts N δ, IsSweep δ η v (P v) (S v)) ∧
    (∀ v ∈ gridShifts N δ, ∃ L G, ExtendsPush (gridCompression δ η v) L (P v N) G) ∧
    ∀ m : ℤ, SeparableSpace (Chain N m) ∧
      Extension δ c c (fun v => P v N m) (F m) ∧
      Extension δ (c * (1 + ENNReal.ofReal δ)) (c * ENNReal.ofReal δ)
        (fun v => total (P v) (S v) m) (H m) ∧
      ∀ A : Chain N m,
        (∀ᵐ v ∂gridLaw N δ, ∀ L G, ExtendsPush (gridCompression δ η v) L (P v N) G →
          F m A v = G m A) ∧
        (∀ᵐ v ∂gridLaw N δ, Identity F H A v) ∧
        (∫⁻ v, norm (F m A v - A) ∂gridLaw N δ) ≤ c * ENNReal.ofReal δ * normalMass A

end A056.Flat.RandomGrid

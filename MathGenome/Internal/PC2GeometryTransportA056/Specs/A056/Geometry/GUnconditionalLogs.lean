import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVolumeInterior

noncomputable section
open MeasureTheory Set
namespace A056.Geometry.LogBody
variable {n : ℕ}

def flipSigns (s : Fin n → Bool) (x : E n) : E n :=
  WithLp.toLp 2 (fun i => if s i then -x i else x i)

def Unconditional (K : Set (E n)) : Prop :=
  ∀ s : Fin n → Bool, ∀ x ∈ K, flipSigns s x ∈ K

def coordExp (x : E n) : E n := WithLp.toLp 2 (fun i => Real.exp (x i))

def density (K : Set (E n)) : E n → ℝ :=
  (coordExp ⁻¹' interior K).indicator (fun x => Real.exp (∑ i, x i))

def Regular (f : E n → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧
  IsOpen {x | 0 < f x} ∧ {x | 0 < f x}.Nonempty ∧
  ContinuousOn f {x | 0 < f x} ∧
  (∀ x y : E n, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a • x + b • y)) ∧
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x, f x ≤ A * Real.exp (-c * ‖x‖)

def unconditionalLogsSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ K : Set (E n), IsCompact K → Convex ℝ K →
  (interior K).Nonempty →
  (∀ i : Fin n, ∀ x ∈ K, flipSigns (fun j => decide (j = i)) x ∈ K) →
  let P := diamondPolar K
  let B := (unitBody (E n) : Set (E n))
  0 ∈ interior K ∧ Unconditional K ∧ 0 ∈ interior P ∧ Unconditional P ∧
  Regular (density K) ∧ Regular (density P) ∧ Regular (density B) ∧
  (∀ x y : E n, density K x ^ (1/2 : ℝ) * density P y ^ (1/2 : ℝ) ≤
    density B ((1/2 : ℝ) • x + (1/2 : ℝ) • y)) ∧
  (∫ x, density K x) = (volume K).toReal / 2^n ∧
  (∫ x, density P x) = (volume P).toReal / 2^n ∧
  (∫ x, density B x) = (κ n).toReal / 2^n
end A056.Geometry.LogBody

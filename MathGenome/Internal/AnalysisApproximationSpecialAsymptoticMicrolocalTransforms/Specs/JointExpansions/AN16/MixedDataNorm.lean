import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.UniformData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric
open scoped ContDiff
namespace JointExpansions.AN16

/-- A finite smooth partition of unity subordinate to stereographic charts.
Each chart omits its pole, so the topological support stays inside the chart. -/
structure AngularPartition (n : ℕ) (ι : Type) [Fintype ι] where
  pole : ι → Direction n
  weight : ι → Direction n → ℝ
  nonneg : ∀ i w, 0 ≤ weight i w
  total : ∀ w, ∑ i, weight i w = 1
  smooth : ∀ i c, ContDiff ℝ ∞ (weight i ∘ angularParam c)
  avoids : ∀ i, pole i ∉ tsupport (weight i)

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- Coordinate zero is the offset. The remaining coordinates form an
orthonormal basis in the Euclidean model of the angular chart. -/
def chartAxis (c : Direction n) :
    Fin (Module.finrank ℝ (perp c) + 1) → perp c × ℝ :=
  Fin.cases (0, 1) fun j => (stdOrthonormalBasis ℝ (perp c) j, 0)

def Expected.chartAxisType := {n : ℕ} → (c : Direction n) →
    Fin (Module.finrank ℝ (perp c) + 1) → perp c × ℝ

/-- Differentiate the localized data in chart coordinates, then evaluate
back on the sphere. The localized function vanishes near the missing pole. -/
def localizedPartial (P : AngularPartition n ι) (g : Direction n → ℝ → ℂ)
    (i : ι) {k : ℕ} (a : Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1))
    (z : Direction n × ℝ) : ℂ :=
  let c := P.pole i
  let f := hyperplaneChart (fun w p => (P.weight i w : ℂ) * g w p) c
  if z.1 = c then 0 else
    iteratedFDeriv ℝ k f (stereographic (norm_eq_of_mem_sphere c) z.1, z.2)
      (chartAxis c ∘ a)

def Expected.localizedPartialType :=
  {n : ℕ} → {ι : Type} → [Fintype ι] → (P : AngularPartition n ι) →
  (Direction n → ℝ → ℂ) → (i : ι) → {k : ℕ} →
  (Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1)) → Direction n × ℝ → ℂ

/-- Integer Sobolev norm for smooth compact hyperplane data. As for R,
the formula is total. Nondecreasing lists enumerate multiindices once,
including the unique empty list at order zero. -/
def mixedDataNorm (P : AngularPartition n ι) (M : ℕ) (g : Direction n → ℝ → ℂ) : ℝ := by
  classical
  exact Real.sqrt (∑ i : ι, ∑ k ∈ Finset.range (M + 1),
    ∑ a : Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1) with Monotone a,
      ∫ z, ‖localizedPartial P g i a z‖ ^ 2 ∂(surfaceMeasure n).prod offsetVolume)

def Expected.mixedDataNormType :=
  {n : ℕ} → {ι : Type} → [Fintype ι] → AngularPartition n ι → ℕ →
    (Direction n → ℝ → ℂ) → ℝ

end JointExpansions.AN16

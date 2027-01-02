import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeCompact

noncomputable section
set_option synthInstance.maxSize 4096
open scoped Matrix Matrix.Norms.Elementwise ContDiff ENNReal
open Set MeasureTheory
namespace IndexGeometry.GEO12
open Gauge BoundaryHodge
variable {r : ℕ} {T : Type} [TopologicalSpace T] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GaugeCompact
def coeff (A : X → One r) (i : D) (x : X) := A x (vec i)
def pd (i : D) (f : X → E) (y : X) := fderiv ℝ f y (vec i)
def weight (m : Metrics T) (t : T) (i k : D) (y : X) := m.density t y * m.inv t y i k
def gaugeError (m : Metrics T) (t : T) (A : X → One r) (i k l : D) (y : X) :=
  pd l (weight m t i k) y • pd i (coeff A k) y +
  pd i (weight m t i k) y • pd l (coeff A k) y +
  pd l (pd i (weight m t i k)) y • coeff A k y
def bracketDerivative (A : X → One r) (i k l : D) (y : X) :=
  (coeff A k y * pd i (coeff A l) y + pd i (coeff A k) y * coeff A l y) -
  (coeff A l y * pd i (coeff A k) y + pd i (coeff A l) y * coeff A k y)
def fluxWeight (m : Metrics T) (t : T) (i j k l : D) (y : X) :=
  weight m t i k y * m.inv t y j l
def fluxError (m : Metrics T) (t : T) (A : X → One r) (i j k l : D) (y : X) :=
  fluxWeight m t i j k l y • bracketDerivative A i k l y +
    pd i (fluxWeight m t i j k l) y • field A y k l
def principal (m : Metrics T) (t : T) (A : X → One r) (l : D) (y : X) :=
  ∑ i, ∑ k, weight m t i k y • pd i (pd k (coeff A l)) y
def ymError (m : Metrics T) (t : T) (A : X → One r) (j : D) (y : X) :=
  (∑ i, ∑ k, ∑ l, fluxError m t A i j k l y) +
    ∑ i, (coeff A i y * flux m t A i j y - flux m t A i j y * coeff A i y)
def forcing (m : Metrics T) (t : T) (A : X → One r) (l : D) (y : X) :=
  -(∑ j, (m.inv t y)⁻¹ l j • ymError m t A j y) -
    ∑ i, ∑ k, gaugeError m t A i k l y
end GaugeCompact

open GaugeCompact
namespace GaugeInteriorFirst
def FirstControl (A : ℕ → X → One r) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ ball → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n x, x ∈ K → ‖A n x‖ ≤ C ∧ ‖fderiv ℝ (A n) x‖ ≤ C ∧
      ∀ y ∈ K, ‖fderiv ℝ (A n) x - fderiv ℝ (A n) y‖ ≤ C * dist x y ^ (1/6 : ℝ)

def EntryBound (f : ℕ → X → Mat r) : Prop :=
  letI : Fact (1 ≤ (12/5 : ℝ≥0∞)) := ⟨(ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  ∀ i j, ∃ B : ℝ, ∀ n, ∃ u : Lp ℂ (12/5) μ,
    (u : X → ℂ) =ᵐ[μ] (fun x => f n x i j) ∧ ‖u‖ ≤ B
end GaugeInteriorFirst
end IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12.GaugeInteriorFirst
open _root_.IndexGeometry.GEO12.BoundaryHodge _root_.IndexGeometry.GEO12.GaugeCompact
open _root_.IndexGeometry.GEO12.GaugeInteriorFirst

def control : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (t : ℕ → T) (A : ℕ → X → One r),
    (∀ n, ContDiffOn ℝ ∞ (A n) ball) →
    (∀ n l x, x ∈ (ball : Set X) → principal m (t n) (A n) l x = forcing m (t n) (A n) l x) →
    (∀ l, EntryBound (fun n => coeff (A n) l)) →
    (∀ l, EntryBound (fun n => forcing m (t n) (A n) l)) → FirstControl A
end Specs.IndexGeometry.GEO12.GaugeInteriorFirst

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_LP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.WeightPortmanteau
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Varifold.DensityLimitSpec

/-- A bound on an interior ball. None denotes the essential supremum case. -/
def bound {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (x : E N) (R : ℝ)
    (q : Option ℝ) (A : ℝ) : Prop :=
  V.admissibleRadius x R ∧
  ∃ (lam : LocalVectorMeasure U (E N)) (H : U → E N),
    V.HasNegativeFirstVariation lam ∧ CurvatureSpec.localRepresentation V x R lam H ∧
    let μ := V.weight.restrict {z : U | ‖z.val - x‖ < R}
    match q with
    | none => AEStronglyMeasurable H μ ∧ ∀ᵐ z ∂μ, ‖H z‖ ≤ A
    | some p => (m : ℝ) < p ∧ MemLp H (ENNReal.ofReal p) μ ∧
        (eLpNorm H (ENNReal.ofReal p) μ).toReal ≤ A

def varying : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (W : ℕ → Set (E N))
    (v : ∀ i, Varifold (W i) m) (V : Varifold U m),
    (∀ K : Set (E N), IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i) →
    VaguelyConverges atTop (fun i => ((v i).val.map
      (Prod.map Subtype.val id)).comap (Prod.map Subtype.val id)) V.val →
    ∀ (x : E N) (y : ℕ → E N), Tendsto y atTop (𝓝 x) →
    ∀ R q A, bound V x R q A → (∀ᶠ i in atTop, bound (v i) x R q A) →
    limsup (fun i => (v i).theta (y i)) atTop ≤ V.theta x

def single : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (x : E N),
    ∀ R q A, bound V x R q A → UpperSemicontinuousAt V.theta x

end A056.Varifold.DensityLimitSpec

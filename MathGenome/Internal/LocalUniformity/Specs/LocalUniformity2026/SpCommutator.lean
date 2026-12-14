import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpInterpolate

open Filter

namespace LocalUniformity.SpCommutatorSpec

open SpInvariantSpec SpInterpolateSpec

universe w u v

noncomputable section

variable {ι : Type w} {R : RootData.{w,u,v} ι}

/-- The discrepancy between the reference flow and the current record's
lattice constant, in the order used for the commutator estimate. -/
def discrepancy (A : DescentData R) (U : ι → ℝ) (i : ι)
    (e₀ e : ↥(A.retained i)) : (R.group i).G :=
  (R.group i).exp (sigma A U i e • W A U i e₀) * (A.latticeConstant i e)⁻¹

def commutatorBoundsStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (D : ℕ) (U : ι → ℝ), IsDescentState l R A → IsSelected l A D U →
    ∃ b : ℕ, ∀ᶠ i in l, ∀ e₀ e : ↥(A.retained i),
      let g := discrepancy A U i e₀ e
      ‖ChartSpec.logCoords (R.basis i).basis g‖ +
        ‖(R.basis i).basis.equivFun ⁅W A U i e₀, (R.group i).log g⁆‖ ≤
        Real.log (R.scale i) ^ b

end

end LocalUniformity.SpCommutatorSpec

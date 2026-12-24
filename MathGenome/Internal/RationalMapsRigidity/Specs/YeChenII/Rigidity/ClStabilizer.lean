import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTranslation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattice

open Set Filter
open scoped Topology

namespace YeChenII.ClStabilizerSpec

open ClCurveSpec ClTranslationSpec ClFlatSpec

/-- The properties of the translation action used to uniformize the curve. -/
def IsTranslationAction {s : Roots} (F : ℂ → Curve s → Curve s) : Prop :=
  (∀ x, F 0 x = x) ∧
  (∀ a b x, F (a + b) x = F a (F b x)) ∧
  JointlyHolomorphic univ F ∧
  (∀ x y, ∃ a, F a x = y) ∧
  OrbitPullback F

/-- Flat uniformization via the orbit of the chosen origin. Holomorphy of the
forward map is tested after plane projection. Holomorphy of the inverse is
tested by local analytic lifts to the plane in the original curve charts. -/
structure Uniformization {s : Roots} (F : ℂ → Curve s → Curve s) (o : Curve s) where
  periods : FullLattice
  mem_periods : ∀ a : ℂ, a ∈ periods.carrier ↔ F a o = o
  orbit_fibers : ∀ a b : ℂ, F a o = F b o ↔ a - b ∈ periods.carrier
  equiv : FlatTorus periods ≃ₜ Curve s
  equiv_projection : ∀ a, equiv (flatProjection periods a) = F a o
  forward_analytic : ∀ (d : Chart s) (a : ℂ),
    equiv (flatProjection periods a) ∈ d.chart.source →
    AnalyticAt ℂ (fun b => d.chart (equiv (flatProjection periods b))) a
  inverse_analytic : ∀ (d : Chart s) (u : ℂ), u ∈ d.chart.target →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g u ∧
      (flatProjection periods ∘ g) =ᶠ[𝓝 u] (equiv.symm ∘ d.chart.symm)
  basis : Module.Basis (Fin 2) ℝ ℂ
  span_basis : Submodule.span ℤ (range basis) = periods.carrier

def uniformize_type : Prop :=
  ∀ (s : Roots) (F : ℂ → Curve s → Curve s), IsTranslationAction F →
    ∀ o : Curve s, Nonempty (Uniformization F o)

def exists_uniformization_type : Prop :=
  ∀ s : Roots, ∃ (F : ℂ → Curve s → Curve s) (o : Curve s),
    projection s o ∈ ClCoverSpec.branchValues s ∧
    IsTranslationAction F ∧ Nonempty (Uniformization F o)

end YeChenII.ClStabilizerSpec

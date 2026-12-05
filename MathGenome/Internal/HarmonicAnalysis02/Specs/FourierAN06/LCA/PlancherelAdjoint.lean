import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelSurjective
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! The inverse integral on compactly supported continuous data and its
isometry formula along the canonical bidual evaluation. -/

open MeasureTheory
open scoped CompactlySupported

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

local instance {G : Type u} [Monoid G] [TopologicalSpace G] :
    BorelSpace (PontryaginDual G) := ⟨rfl⟩

abbrev InverseFourierIntegralType :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G],
    Measure (PontryaginDual G) → (PontryaginDual G → ℂ) → G → ℂ

noncomputable def inverseFourierIntegralValue : InverseFourierIntegralType.{u} :=
  fun m a x => ∫ χ, a χ * characterEvalValue x χ ∂m

/-- The inverse integral is a continuous representative of the adjoint of the
agreeing Plancherel unitary, on every compactly supported continuous input. -/
def plancherelAdjointProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)) (hm : isCompatibleDualHaarValue μ m)
    (T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 m), agreesWithFourierIntegral μ m T.toLinearIsometry →
    ∀ a : C_c(PontryaginDual G, ℂ),
      letI : m.IsHaarMeasure := hm.1
      let ha : MemLp (a : PontryaginDual G → ℂ) 2 m :=
        a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport
      let check := inverseFourierIntegralValue m a
      Continuous check ∧ MemLp check 2 μ ∧
        check =ᵐ[μ] ((T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 m).adjoint (ha.toLp a) : G → ℂ)

/-- The double-dual transform restricts along evaluation to the inverse
integral at the inverse group element. The pushforward of Haar along
evaluation therefore yields the same L² norm as that of the original input. -/
def fourierBidualNormProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∀ a : C_c(PontryaginDual G, ℂ),
      let F := fourierIntegralValue m a
      (∀ x : G, F (bidualEvalValue x) = inverseFourierIntegralValue m a x⁻¹) ∧
        MemLp F 2 (Measure.map (bidualEvalValue (G := G)) μ) ∧
        eLpNorm F 2 (Measure.map (bidualEvalValue (G := G)) μ) = eLpNorm a 2 m

end Specs.FourierAN06.LCA

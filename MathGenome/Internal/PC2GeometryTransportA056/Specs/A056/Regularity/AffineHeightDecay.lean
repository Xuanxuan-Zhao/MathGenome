import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphResidual
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_HARMONIC_APPROX

noncomputable section
open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold.AffineHeightDecaySpec

def affineHeightDecay : Prop :=
  ∀ {N m : ℕ} (hm : 0 < m) (l : ℝ), 0 < l → l < 1 →
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ β τ : ℝ, 0 < β → β < (1/128)/8 → 0 < τ →
    ∃ e : ℝ, 0 < e ∧ ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F e →
      V.curvatureBound F ≤ V.tilt P 0 1 → 0 < V.tilt P 0 1 →
      let d := (V.tilt P 0 1).toReal
      ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith (Real.toNNReal l) f ∧ (∀ z, ‖f z‖ ≤ β) ∧
        V.goodTiltSet P t ⊆ (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128) ∧
        H m ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) +
          H m (((fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128)) \
            V.goodTiltSet P t) ≤ ENNReal.ofReal C * (V.tilt P 0 1 + V.curvatureBound F) ∧
        ∀ (I : E m ≃ₗᵢ[ℝ] planeSubspace P) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)),
          let D : Disk m := ⟨hm, 0, (1/128)/4, by norm_num⟩
          ∃ u : E m → E (N-m), D.IsHarmonic u ∧
            MemLp u 2 D.measure ∧ MemLp (Disk.jacobian u) 2 D.measure ∧
            (∫ x, ‖Disk.jacobian u x‖ ^ 2 ∂D.measure) ≤ C * d ∧
            (∫ x, ‖J (f (I x)) - u x‖ ^ 2 ∂D.measure) ≤ τ * d ∧
            let q : E N := (J.symm (u 0)).val
            ‖q‖ ≤ C * (β + Real.sqrt (τ*d)) ∧
            ‖Disk.jacobian u 0‖ ≤ C * Real.sqrt d ∧
            ∃ P' : G N m, (planeSubspace P' : Set (E N)) =
              Set.range (fun y : E m => (I y).val + (J.symm (fderiv ℝ u 0 y)).val) ∧
              ∀ η : ℝ, 0 < η → η < D.radius / 32 → ‖q‖ ≤ η →
                (∫ x in ball q (4*η), ‖perpProj P' (x-q)‖ ^ 2 ∂V.ambientWeight) ≤
                  C * d * (τ + η^(m+4) + β^2 + τ*d + η^2*d)

end A056.Varifold.AffineHeightDecaySpec

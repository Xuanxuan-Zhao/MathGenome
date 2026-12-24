import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Tower
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Set Filter Function
open D12Complex.Mobius (Coefficients Regular mobiusMap)

namespace YeChenII.EmbeddingSpec

open DiskSpec LoopSeparationSpec PathSpaceSpec TowerSpec

/-- A plane-valued coordinate representative of a map on an endpoint sheet. -/
def Represents {U : Set S} {u : U} {W : Set (Surface u)} {a : ℂ} {r : ℝ}
    (e : W ≃ₜ Metric.ball a r) (h : Surface u → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ z : Metric.ball a r, F z.val = h (e.symm z).val

/-- The normalized endpoint maps for a given tower converge along one subsequence
to a conformal embedding of its path surface into the plane. -/
def embedding_type : Prop :=
  ∀ {U : Set S}, IsOpen U → IsConnected U → OmitsThree U →
    ∀ (u : U) (T : PointedTower u),
    ∃ (D₀ : CoordinateDisk U) (W₀ : Set (Surface u))
      (e₀ : W₀ ≃ₜ Metric.ball D₀.center D₀.radius) (x₀ : W₀)
      (H : ℕ → Surface u → ℂ) (s : ℕ → ℕ) (Ω : Set ℂ)
      (h : Surface u ≃ₜ Ω),
      (∃ a : Path.Homotopic.Quotient u u, u ∈ D₀.carrier ∧ W₀ = sheet a D₀.carrier) ∧
      EndpointChart D₀ W₀ e₀ ∧ x₀.val = basepoint u ∧
      (∀ n, ∃ (p : S) (M : Coefficients) (A B : ℂ),
        p ∉ T.domain n ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧ A ≠ 0 ∧
        ∀ x, sphereFinite ((H n x - B) / A) = mobiusMap M (T.endpoint n x).val) ∧
      (∀ n, H n (basepoint u) = 0 ∧ ∃ F : ℂ → ℂ, Represents e₀ (H n) F ∧
        deriv F (e₀ x₀).val = 1) ∧
      StrictMono s ∧ DiskSpec.IsDomain Ω ∧ IsSimplyConnected Ω ∧
      (h (basepoint u)).val = 0 ∧
      (∃ F : ℂ → ℂ, Represents e₀ (fun x => (h x).val) F ∧
        deriv F (e₀ x₀).val = 1) ∧
      ∀ {y : U} (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y), y ∈ D.carrier →
        ∀ (e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius),
          EndpointChart D (sheet a D.carrier) e →
          ∃ (F : ℕ → ℂ → ℂ) (f g : ℂ → ℂ),
            (∀ n, Represents e (H n) (F n) ∧
              DiskSpec.UnivalentOn (Metric.ball D.center D.radius) (F n)) ∧
            Represents e (fun x => (h x).val) f ∧
            DiskSpec.UnivalentOn (Metric.ball D.center D.radius) f ∧
            DifferentiableOn ℂ g (f '' Metric.ball D.center D.radius) ∧
            LeftInvOn g f (Metric.ball D.center D.radius) ∧
            TendstoLocallyUniformlyOn (F ∘ s) f atTop (Metric.ball D.center D.radius)

end YeChenII.EmbeddingSpec

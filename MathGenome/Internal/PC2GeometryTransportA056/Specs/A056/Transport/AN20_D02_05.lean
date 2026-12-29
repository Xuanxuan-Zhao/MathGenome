import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInteractionCorrection
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy

open MeasureTheory
namespace A056.OT.Spec

def potentialKConvex : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (V : E d → ℝ) (K : ℝ), Continuous V →
    (∃ C : ℝ, ∀ x, |V x| ≤ C * (1 + ‖x‖ ^ 2)) →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsWpGeodesicFrom μ ν γ →
    KConvexAlong K (fun ρ => potentialIntegral V ρ.law) μ ν γ

def barycenterGeodesic : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsWpGeodesicFrom μ ν γ → ∀ t : unitInterval,
    barycenter (γ t).law = (1 - (t : ℝ)) • barycenter μ.law + (t : ℝ) • barycenter ν.law

def interactionGeodesic : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (W : E d → ℝ) (L : ℝ), Continuous W → (∀ x, W (-x) = W x) →
    (∃ C : ℝ, ∀ x, |W x| ≤ C * (1 + ‖x‖ ^ 2)) →
    ConvexOn ℝ Set.univ (fun x => W x - L / 2 * ‖x‖ ^ 2) →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsWpGeodesicFrom μ ν γ → ∀ t : unitInterval,
    interaction W (γ t).law ≤
      (1 - (t : ℝ)) * interaction W μ.law + (t : ℝ) * interaction W ν.law -
      L / 2 * (t : ℝ) * (1 - (t : ℝ)) *
        (Wp μ ν ^ 2 - ‖barycenter ν.law - barycenter μ.law‖ ^ 2)

def interactionConvex : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (W : E d → ℝ), Continuous W → (∀ x, W (-x) = W x) →
    (∃ C : ℝ, ∀ x, |W x| ≤ C * (1 + ‖x‖ ^ 2)) →
    ConvexOn ℝ Set.univ W →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsWpGeodesicFrom μ ν γ →
    KConvexAlong 0 (fun ρ => ↑(interaction W ρ.law)) μ ν γ

def interactionFixedBarycenter : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (W : E d → ℝ) (L : ℝ), Continuous W → (∀ x, W (-x) = W x) →
    (∃ C : ℝ, ∀ x, |W x| ≤ C * (1 + ‖x‖ ^ 2)) →
    ConvexOn ℝ Set.univ (fun x => W x - L / 2 * ‖x‖ ^ 2) →
    0 < L →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsWpGeodesicFrom μ ν γ → barycenter ν.law = barycenter μ.law →
    (∀ t, barycenter (γ t).law = barycenter μ.law) ∧
    KConvexAlong L (fun ρ => ↑(interaction W ρ.law)) μ ν γ

end A056.OT.Spec

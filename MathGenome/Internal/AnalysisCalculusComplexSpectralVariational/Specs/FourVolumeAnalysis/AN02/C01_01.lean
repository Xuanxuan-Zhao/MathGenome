import MathGenome.Internal.MultivariableAnalysis.D04.C02.DerivativeInterfaces

open Filter Set Topology

namespace Specs.FourVolumeAnalysis.AN02

def unitBallSupType := ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F], (E →L[ℝ] F) → ℝ

noncomputable def unitBallSupValue : unitBallSupType :=
  fun {E F} _ _ _ _ A => sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ ‖A v‖ = r}

def opNorm_eq_unitBall_sup : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F),
    ‖A‖ = sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ ‖A v‖ = r}

def norm_apply_le : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (v : E), ‖A v‖ ≤ ‖A‖ * ‖v‖

def norm_comp_le : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] G) (A : E →L[ℝ] F), ‖B.comp A‖ ≤ ‖B‖ * ‖A‖

def remainder_eq : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (A : E →L[ℝ] F) (x h : E),
    D04.remainder f A x h = f (x + h) - f x - A h

def remainder_limitWithin_iff : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E) (_hx : x ∈ S),
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖)
      (𝓝[{h | x + h ∈ S} \ {0}] 0) (𝓝 0) ↔ HasFDerivWithinAt f A S x

def remainder_limit_iff : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E)
    (_hU : IsOpen U) (_hx : x ∈ U),
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) ↔
      HasFDerivAt f A x

def fderiv_of_remainder_limit : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E)
    (_hU : IsOpen U) (_hx : x ∈ U),
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) →
      fderiv ℝ f x = A

def hasDirectionalDerivative_iff : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x v : E) (d : F),
    D04.HasDirectionalDerivative f x v d ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 d)

end Specs.FourVolumeAnalysis.AN02

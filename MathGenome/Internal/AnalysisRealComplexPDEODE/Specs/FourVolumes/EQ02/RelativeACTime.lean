import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_05

open Set MeasureTheory Metric
open scoped Topology
namespace FourVolumes.EQ02.RelativeACTime.Spec
universe u

def envelope : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T W : Set ℝ} {B : Set E} {f : ℝ → E → E} {m : ℝ → ℝ},
    MeasurableSet T →
    (∀ x ∈ B, @TimeAEMeasurable E (borel E) (T ∩ W) (fun t => f t x)) →
    (∀ᵐ t ∂volume.restrict (T ∩ W), ContinuousOn (f t) B) →
    IntegrableOn m (T ∩ W) → (∀ᵐ t ∂volume.restrict (T ∩ W), 0 ≤ m t) →
    (∀ x ∈ B, ∀ᵐ t ∂volume.restrict (T ∩ W), ‖f t x‖ ≤ m t) →
    CaratheodoryOn W B (T.indicator f) ∧ IntegrableOn (T.indicator m) W ∧
    (∀ᵐ t ∂volume.restrict W, 0 ≤ T.indicator m t) ∧
    AEForAllStates W B (fun t x => ‖T.indicator f t x‖ ≤ T.indicator m t)

def rate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T W : Set ℝ} {B : Set E} {f : ℝ → E → E} {l : ℝ → ℝ},
    MeasurableSet T → (∀ᵐ t ∂volume.restrict (T ∩ W), ContinuousOn (f t) B) →
    IntegrableOn l (T ∩ W) → (∀ᵐ t ∂volume.restrict (T ∩ W), 0 ≤ l t) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ᵐ t ∂volume.restrict (T ∩ W), ‖f t x - f t y‖ ≤ l t * ‖x-y‖) →
    IntegrableOn (T.indicator l) W ∧ (∀ᵐ t ∂volume.restrict W, 0 ≤ T.indicator l t) ∧
    AEForAllStates W (B ×ˢ B) (fun t p =>
      ‖T.indicator f t p.1 - T.indicator f t p.2‖ ≤ T.indicator l t * ‖p.1-p.2‖)

/-- R selects the additional rate hypothesis. -/
def cylinder : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E} (R : Prop),
    RelativeCaratheodory T U f → (R → RelativeCaratheodoryLipschitz T U f) →
    (s,ξ) ∈ U → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      let W := Icc (s-a) (s+a)
      let J := T ∩ W
      let B := closedBall ξ b
      let V := Ioo (s-a) (s+a) ×ˢ ball ξ b
      IsClosed J ∧ SolutionInterval J ∧ J ∈ 𝓝[T] s ∧ J ×ˢ B ⊆ U ∧
      CaratheodoryOn J B f ∧ CaratheodoryOn W B (T.indicator f) ∧
      LocalCaratheodory V (T.indicator f) ∧
      (R → IntegrableStateLipschitzOn J B f ∧ IntegrableStateLipschitzOn W B (T.indicator f) ∧
        LocalCaratheodoryLipschitz V (T.indicator f))

def restrictSolution : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T K : Set ℝ} {U V : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E} {x : ℝ → E},
    SolutionInterval T → s ∈ T → K ∈ 𝓝 s → (T ×ˢ univ) ∩ V ⊆ U →
    ACIVP V (T.indicator f) K x s ξ →
    T ∩ K ∈ 𝓝[T] s ∧ ACIVP U f (T ∩ K) x s ξ ∧ IntegralIVP U f (T ∩ K) x s ξ

def existence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E},
    RelativeCaratheodory T U f → (s,ξ) ∈ U →
    ∃ K ∈ 𝓝[T] s, K ⊆ T ∧ ∃ x : ℝ → E, ACIVP U f K x s ξ ∧ IntegralIVP U f K x s ξ

def extendSolution : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T K : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E} {x : ℝ → E}
    {W : Set ℝ} {B : Set E},
    (IsLeast T s ∨ IsGreatest T s) → W ∈ 𝓝 s → K ⊆ T → GraphIn (W ×ˢ B) K x →
    ACIVP U f K x s ξ →
    ∃ H : Set ℝ, H ∩ T = {s} ∧ K ∪ H ∈ 𝓝 s ∧
      ∃ z : ℝ → E, EqOn z x K ∧ EqOn z (fun _ => ξ) H ∧
        ACIVP (W ×ˢ B) (T.indicator f) (K ∪ H) z s ξ ∧
        PrimitiveOn (K ∪ H) z (fun t => T.indicator f t (z t))

def uniqueness : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    RelativeCaratheodoryLipschitz T U f → ACSolution U f I x → ACSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

def residual : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I J : Set ℝ} {B : Set E} {f : ℝ → E → E}
    {s t : ℝ} {x y : ℝ → E} {l : ℝ → ℝ},
    CaratheodoryOn J B f → IntegrableOn l J → (∀ᵐ z ∂volume.restrict J, 0 ≤ l z) →
    (∀ a ∈ B, ∀ b ∈ B, ∀ᵐ z ∂volume.restrict J, ‖f z a - f z b‖ ≤ l z * ‖a-b‖) →
    ACSolution U f I x → uIcc s t ⊆ I → uIcc s t ⊆ J →
    MapsTo x (uIcc s t) B → MapsTo y (uIcc s t) B →
    AbsolutelyContinuousOnInterval y s t → D02_05.Spec.residualBound x y f l s t

end FourVolumes.EQ02.RelativeACTime.Spec

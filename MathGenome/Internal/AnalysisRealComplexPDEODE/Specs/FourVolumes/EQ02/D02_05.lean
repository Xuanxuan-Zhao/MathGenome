import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_02

open Set MeasureTheory
namespace FourVolumes.EQ02.D02_05.Spec
universe u

/-- The outer and inner integrations both use positive time measure. -/
def estimate {E : Type u} [NormedAddCommGroup E] (x y : ℝ → E)
    (l c : ℝ → ℝ) (s t : ℝ) : Prop :=
  ‖x t - y t‖ ≤ ‖x s - y s‖ * Real.exp (∫ z in uIcc s t, l z) +
    ∫ r in uIcc s t, Real.exp (∫ z in uIcc r t, l z) * c r

def paired : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s t : ℝ} {x y v w : ℝ → E} {l c : ℝ → ℝ},
    PrimitiveOn (uIcc s t) x v → PrimitiveOn (uIcc s t) y w →
    IntegrableOn l (uIcc s t) → (∀ᵐ z ∂volume.restrict (uIcc s t), 0 ≤ l z) →
    IntegrableOn c (uIcc s t) →
    (∀ᵐ z ∂volume.restrict (uIcc s t), ‖v z - w z‖ ≤ l z * ‖x z - y z‖ + c z) →
    estimate x y l c s t

def residualBound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : ℝ → E) (f : ℝ → E → E) (l : ℝ → ℝ) (s t : ℝ) : Prop :=
  IntegrableOn (fun z => deriv y z - f z (y z)) (uIcc s t) ∧
    estimate x y l (fun z => ‖deriv y z - f z (y z)‖) s t

def pairedResidual : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {s t : ℝ} {x y : ℝ → E} {l : ℝ → ℝ},
    LocalCaratheodory U f → GraphIn U (uIcc s t) y →
    AbsolutelyContinuousOnInterval x s t → AbsolutelyContinuousOnInterval y s t →
    (∀ᵐ z ∂volume.restrict (uIcc s t), HasDerivAt x (f z (x z)) z) →
    IntegrableOn l (uIcc s t) → (∀ᵐ z ∂volume.restrict (uIcc s t), 0 ≤ l z) →
    (∀ᵐ z ∂volume.restrict (uIcc s t), ‖f z (x z) - f z (y z)‖ ≤ l z * ‖x z - y z‖) →
    residualBound x y f l s t

def cylinder : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E} {s t : ℝ} {x y : ℝ → E} {l : ℝ → ℝ},
    CaratheodoryOn J B f → IntegrableOn l J → (∀ᵐ z ∂volume.restrict J, 0 ≤ l z) →
    AEForAllStates J (B ×ˢ B) (fun z p => ‖f z p.1 - f z p.2‖ ≤ l z * ‖p.1 - p.2‖) →
    uIcc s t ⊆ J → MapsTo x (uIcc s t) B → MapsTo y (uIcc s t) B →
    AbsolutelyContinuousOnInterval x s t → AbsolutelyContinuousOnInterval y s t →
    (∀ᵐ z ∂volume.restrict (uIcc s t), HasDerivAt x (f z (x z)) z) →
    residualBound x y f l s t

def uniqueness : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    LocalCaratheodoryLipschitz U f → ACSolution U f I x → ACSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

def contraction : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b s ρ : ℝ} {ξ : E} {f : ℝ → E → E} {m l : ℝ → ℝ},
    a < b → s ∈ Icc a b →
    CaratheodoryOn (Icc a b) (Metric.closedBall ξ ρ) f →
    IntegrableOn m (Icc a b) → (∀ᵐ z ∂volume.restrict (Icc a b), 0 ≤ m z) →
    AEForAllStates (Icc a b) (Metric.closedBall ξ ρ) (fun z p => ‖f z p‖ ≤ m z) →
    IntegrableOn l (Icc a b) → (∀ᵐ z ∂volume.restrict (Icc a b), 0 ≤ l z) →
    AEForAllStates (Icc a b) (Metric.closedBall ξ ρ ×ˢ Metric.closedBall ξ ρ)
      (fun z p => ‖f z p.1 - f z p.2‖ ≤ l z * ‖p.1 - p.2‖) →
    (∫ z in Icc a b, m z) < ρ → (∫ z in Icc a b, l z) < 1 →
    let J := Icc a b
    let B := Metric.closedBall ξ ρ
    let P := fun (x : ℝ → E) t => ξ + ∫ z in s..t, f z (x z)
    let S := fun x => ContinuousOn x J ∧ MapsTo x J B ∧ x s = ξ
    (∀ x, S x → S (P x)) ∧
    (∀ x y, S x → S y → ∀ D : ℝ, (∀ z ∈ J, ‖x z - y z‖ ≤ D) →
      ∀ z ∈ J, ‖P x z - P y z‖ ≤ (∫ r in J, l r) * D) ∧
    ∃ x, ACIVP (J ×ˢ B) f J x s ξ ∧ EqOn x (P x) J

end FourVolumes.EQ02.D02_05.Spec

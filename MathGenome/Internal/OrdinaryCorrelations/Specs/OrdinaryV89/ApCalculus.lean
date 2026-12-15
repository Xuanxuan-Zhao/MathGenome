import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Set MeasureTheory
open scoped Interval

namespace Specs.OrdinaryV89.ApCalculus

def compactBoxType : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    IsCompact {x : Fin d → ℝ | ∀ i, x i ∈ Icc (a i) (b i)}

def continuousIntervalType : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) →
    Bornology.IsBounded (f '' Icc a b) ∧ UniformContinuousOn f (Icc a b) ∧
      ∃ p ∈ Icc a b, ∃ q ∈ Icc a b,
        ∀ x ∈ Icc a b, f p ≤ f x ∧ f x ≤ f q

def rolleType : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a < b → ContinuousOn f (Icc a b) →
    DifferentiableOn ℝ f (Ioo a b) → f a = f b →
    ∃ c ∈ Ioo a b, IsExtrOn f (Icc a b) c ∧ HasDerivAt f 0 c

def meanValueType : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a < b → ContinuousOn f (Icc a b) →
    DifferentiableOn ℝ f (Ioo a b) →
    ∃ c ∈ Ioo a b, HasDerivAt f ((f b - f a) / (b - a)) c

def fundamentalTheoremType : Prop :=
  ∀ (a b : ℝ) (F f : ℝ → ℝ), a ≤ b →
    ContinuousOn F (Icc a b) → ContinuousOn f (Icc a b) →
    (∀ x ∈ Ioo a b, HasDerivAt F (f x) x) →
    F b - F a = ∫ x in a..b, f x

def chainRuleType : Prop :=
  ∀ {𝕜 E F G : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → F} {g : F → G} {x : E} {A : E →L[𝕜] F} {B : F →L[𝕜] G},
    HasFDerivAt f A x → HasFDerivAt g B (f x) → HasFDerivAt (g ∘ f) (B.comp A) x

/-- The product rule for any continuous bilinear product, including scalar and
coordinatewise multiplication. -/
def productRuleType : Prop :=
  ∀ {𝕜 E F G H : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (B : F →L[𝕜] G →L[𝕜] H)
    {f : E → F} {g : E → G} {x : E} {A : E →L[𝕜] F} {C : E →L[𝕜] G},
    HasFDerivAt f A x → HasFDerivAt g C x →
    HasFDerivAt (fun y => B (f y) (g y)) ((B (f x)).comp C + (B.flip (g x)).comp A) x

def scalarProductRuleType : Prop :=
  ∀ (f g : ℝ → ℝ) (x df dg : ℝ),
    HasDerivAt f df x → HasDerivAt g dg x →
    HasDerivAt (fun t => f t * g t) (df * g x + f x * dg) x

def integrationByPartsType : Prop :=
  ∀ (a b : ℝ) (u v u' v' : ℝ → ℝ),
    (∀ x ∈ uIcc a b, HasDerivWithinAt u (u' x) (uIcc a b) x) →
    (∀ x ∈ uIcc a b, HasDerivWithinAt v (v' x) (uIcc a b) x) →
    ContinuousOn u' (uIcc a b) → ContinuousOn v' (uIcc a b) →
    (∫ x in a..b, u x * v' x) =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x

/-- Both orders of mixed differentiation along coordinate directions are
represented by line derivatives. The theorem holds for arbitrary directions. -/
def mixedPartialsType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f fu fv fuv fvu : E → ℝ) (u v : E),
    IsOpen U →
    (∀ x ∈ U, HasLineDerivAt ℝ f (fu x) x u) →
    (∀ x ∈ U, HasLineDerivAt ℝ f (fv x) x v) →
    (∀ x ∈ U, HasLineDerivAt ℝ fu (fuv x) x v) →
    (∀ x ∈ U, HasLineDerivAt ℝ fv (fvu x) x u) →
    ContinuousOn fuv U → ContinuousOn fvu U →
    ∀ x ∈ U, fuv x = fvu x

def coordinateMixedPartialsType : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℝ)) (f fi fj fij fji : (Fin d → ℝ) → ℝ) (i j : Fin d),
    IsOpen U →
    (∀ x ∈ U, HasDerivAt (fun t => f (Function.update x i t)) (fi x) (x i)) →
    (∀ x ∈ U, HasDerivAt (fun t => f (Function.update x j t)) (fj x) (x j)) →
    (∀ x ∈ U, HasDerivAt (fun t => fi (Function.update x j t)) (fij x) (x j)) →
    (∀ x ∈ U, HasDerivAt (fun t => fj (Function.update x i t)) (fji x) (x i)) →
    ContinuousOn fij U → ContinuousOn fji U →
    ∀ x ∈ U, fij x = fji x

/-- The integral by cell lengths of a step function on a finite interval
partition, whose first and last endpoints are `p 0` and `p n`. -/
def stepSum (n : ℕ) (p c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (p (i + 1) - p i) * c i

def cellExtrema (f : ℝ → ℝ) (n : ℕ) (p l u : ℕ → ℝ) : Prop :=
  ∀ i < n, IsLeast (f '' Icc (p i) (p (i + 1))) (l i) ∧
    IsGreatest (f '' Icc (p i) (p (i + 1))) (u i)

def stepIntegralType : Prop :=
  ∀ (n : ℕ) (p c : ℕ → ℝ), Monotone p →
    (∫ x : ℝ, ∑ i ∈ Finset.range n, (Ioc (p i) (p (i + 1))).indicator
      (fun _ => c i) x) = stepSum n p c

def darbouxBoundsType : Prop :=
  ∀ (f : ℝ → ℝ) (n : ℕ) (p l u : ℕ → ℝ),
    Monotone p → ContinuousOn f (Icc (p 0) (p n)) →
    cellExtrema f n p l u →
    stepSum n p l ≤ (∫ x in p 0..p n, f x) ∧
    (∫ x in p 0..p n, f x) ≤ stepSum n p u

/-- Together with the bounds for every partition, arbitrarily small gaps
identify both Darboux integrals with the Lebesgue interval integral. -/
def darbouxApproximationType : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) →
    ∀ ε > 0, ∃ (n : ℕ) (p l u : ℕ → ℝ),
      Monotone p ∧ p 0 = a ∧ p n = b ∧
      cellExtrema f n p l u ∧ stepSum n p u - stepSum n p l < ε

def darbouxAgreementType : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) →
    let sums (upper : Bool) := {s : ℝ | ∃ (n : ℕ) (p l u : ℕ → ℝ),
      Monotone p ∧ p 0 = a ∧ p n = b ∧ cellExtrema f n p l u ∧
        s = stepSum n p (if upper then u else l)}
    IsLUB (sums false) (∫ x in a..b, f x) ∧ IsGLB (sums true) (∫ x in a..b, f x)

end Specs.OrdinaryV89.ApCalculus

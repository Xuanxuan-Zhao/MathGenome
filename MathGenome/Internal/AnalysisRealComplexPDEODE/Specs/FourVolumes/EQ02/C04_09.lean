import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.JetReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PolynomialForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open D13Unified Polynomial
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_09
variable {K : Type} [RCLike K] {n : ℕ}

/-- Order n+1, including order one when n = 0. -/
def Sol (I : TimeInterval) (q : ℝ → Fin (n+1) → K) (g y : ℝ → K) : Prop :=
  Jet.Higher Set.univ (fun t z => g t - q t ⬝ᵥ z) I.carrier y

def A (q : ℝ → Fin (n+1) → K) (t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i j => if i = Fin.last n then -q t j else if j.val = i.val + 1 then 1 else 0

def impulse (I : TimeInterval) (q : ℝ → Fin (n+1) → K) (r : ℝ) (y : ℝ → K) :=
  Sol I q 0 y ∧ Jet.jet n I.carrier y r = Pi.single (Fin.last n) 1

def normalizeSpec : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} (I : TimeInterval) (a g : ℝ → K)
    (q : ℝ → Fin (n+1) → K), I.carrier.Nontrivial →
    ContinuousOn a I.carrier → (∀ t ∈ I.carrier, a t ≠ 0) →
    ContinuousOn q I.carrier → ContinuousOn g I.carrier →
    let p := fun t j => q t j / a t
    ContinuousOn p I.carrier ∧ ContinuousOn (g / a) I.carrier ∧
    ∀ y, Sol I p (g / a) y ↔
      (∀ k ≤ n, DifferentiableOn ℝ (Jet.D I.carrier y k) I.carrier) ∧
      ∀ t ∈ I.carrier, a t * Jet.D I.carrier y (n+1) t +
        q t ⬝ᵥ Jet.jet n I.carrier y t = g t

def systemSpec : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} (I : TimeInterval) (q : ℝ → Fin (n+1) → K)
    (g : ℝ → K), I.carrier.Nontrivial → ContinuousOn q I.carrier → ContinuousOn g I.carrier →
    let b := fun t => Pi.single (Fin.last n) (g t)
    LinearSystemData I (A q) b ∧
    (∀ y, Sol I q g y ↔ LinearSolution I (A q) b (Jet.jet n I.carrier y)) ∧
    ∀ Y, LinearSolution I (A q) b Y → Sol I q g (Jet.first Y) ∧
      Set.EqOn (Jet.jet n I.carrier (Jet.first Y)) Y I.carrier

def kernelSpec : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} (I : TimeInterval) (q : ℝ → Fin (n+1) → K)
    (g : ℝ → K), I.carrier.Nontrivial → ContinuousOn q I.carrier → ContinuousOn g I.carrier →
    (∀ r ∈ I.carrier, impulse I q r (fun t => evolution I (A q) t r 0 (Fin.last n)) ∧
      ∀ y, impulse I q r y → ∀ t ∈ I.carrier, y t = evolution I (A q) t r 0 (Fin.last n)) ∧
    ∀ s ∈ I.carrier, ∀ φ : ℝ → ℝ → K, (∀ r ∈ I.carrier, impulse I q r (φ r)) →
      let y := fun t => ∫ r in s..t, φ r t * g r
      Sol I q g y ∧ Jet.jet n I.carrier y s = 0 ∧
      ∀ x, Sol I q g x → Jet.jet n I.carrier x s = 0 → Set.EqOn x y I.carrier

def wronskianSpec : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} (I : TimeInterval) (q : ℝ → Fin (n+1) → K),
    I.carrier.Nontrivial → ContinuousOn q I.carrier →
    ∀ y : Fin (n+1) → ℝ → K, (∀ j, Sol I q 0 (y j)) →
    let W := fun t => (Matrix.of fun i j => Jet.jet n I.carrier (y j) t i).det
    ∀ t ∈ I.carrier, HasDerivWithinAt W (-q t (Fin.last n) * W t) I.carrier t

def oscillatorSpec : Prop :=
  ∀ (I : TimeInterval), I.carrier.Nontrivial → ∀ r ∈ I.carrier,
    (∀ w : ℝ, impulse I (fun _ => ![w^2,0]) r
      (fun t => if w = 0 then t-r else Real.sin (w*(t-r))/w)) ∧
    (∀ w : ℂ, impulse I (fun _ => ![w^2,0]) r
      (fun t => if w = 0 then ↑(t-r) else Complex.sin (w*↑(t-r))/w))

def L (q : Fin (n+1) → ℂ) : ℂ[X] :=
  X^(n+1) + ∑ i, C (q i) * X^i.val

open Resonance

def basisSpec : Prop :=
  ∀ {n : ℕ} (I : TimeInterval) (q : Fin (n+1) → ℂ), I.carrier.Nontrivial →
    Fintype.card (Index (L q)) = n+1 ∧
    ∃ B : Module.Basis (Index (L q)) ℂ (homogeneousSpace I (A (fun _ => q))),
      ∀ i : Index (L q),
      let y := mode i.1.val (X ^ i.2.val)
      Sol I (fun _ => q) 0 y ∧ ∀ t : I.carrier, (B i).val t = Jet.jet n I.carrier y t

def particularSpec : Prop :=
  ∀ {n : ℕ} (I : TimeInterval) (q : Fin (n+1) → ℂ), I.carrier.Nontrivial →
    ∀ (z : ℂ) (P : ℂ[X]), ∃ Q : ℂ[X], Q.degree ≤ P.degree ∧
      Sol I (fun _ => q) (mode z P)
        (fun t => Complex.exp (z*t) * (t : ℂ)^(L q).rootMultiplicity z * Q.eval (t : ℂ))

def LReal (q : Fin (n+1) → ℝ) : ℝ[X] :=
  X^(n+1) + ∑ i, C (q i) * X^i.val

def particularRealSpec : Prop :=
  ∀ {n : ℕ} (I : TimeInterval) (q : Fin (n+1) → ℝ), I.carrier.Nontrivial →
    ∀ (z : ℝ) (P : ℝ[X]), ∃ Q : ℝ[X], Q.degree ≤ P.degree ∧
      Sol I (fun _ => q) (fun t => Real.exp (z*t) * P.eval t)
        (fun t => Real.exp (z*t) * t^(LReal q).rootMultiplicity z * Q.eval t)
end FourVolumes.EQ02.C04_09

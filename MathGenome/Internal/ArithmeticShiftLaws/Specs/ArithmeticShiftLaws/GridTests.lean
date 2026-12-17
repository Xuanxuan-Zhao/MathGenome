import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory

namespace ArithmeticShiftLaws.GridTestsSpec

open CoreSpec

noncomputable section
open scoped Classical

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

def squaredLength {d : ℕ} (x : Point d) : ℝ := ∑ i, (x i)^2

def turns {d : ℕ} (period : ℝ) (x : Point d) : Torus d :=
  fun i => (x i / period : ℝ)

def shift {J : ℕ} (s : Fin J) : ℝ := (s.val : ℝ) / J

def wall {J : ℕ} (θ : ℝ) (s : Fin J) (y : ℝ) : Prop :=
  ∃ k : ℤ, |y - shift s - k| < θ

def strip {d J : ℕ} (θ h : ℝ) (s : Fin d → Fin J) (x : Point d) : Prop :=
  ∃ i, wall θ (s i) (x i / h)

def cellIndex (K : ℕ) (j : ℤ) : Fin (2 * K + 1) :=
  ⟨((j + K) % (2 * (K : ℤ) + 1)).toNat, by
    have hp : (0 : ℤ) < 2 * (K : ℤ) + 1 := by positivity
    have h₁ := Int.emod_nonneg (j + K) hp.ne'
    have h₂ := Int.emod_lt_of_pos (j + K) hp
    omega⟩

def cell {d J : ℕ} (K : ℕ) (h : ℝ) (s : Fin d → Fin J) (x : Point d) :
    Fin d → Fin (2 * K + 1) :=
  fun i => cellIndex K ⌊x i / h - shift (s i)⌋

def representative {d J K : ℕ} (h : ℝ) (s : Fin d → Fin J)
    (a : Fin d → Fin (2 * K + 1)) : Point d :=
  fun i => h * ((a i : ℝ) - K + shift (s i) + 1 / 2)

def WallFraction : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (θ : ℝ), 0 ≤ θ → ∀ y : ℝ,
    ((Finset.univ.filter (fun s : Fin J => wall θ s y)).card : ℝ) / J ≤ 2 * θ + 2 / J

def StripFraction : Prop :=
  ∀ (d J : ℕ), 0 < J → ∀ (θ h : ℝ), 0 ≤ θ → ∀ x : Point d,
    ((Finset.univ.filter (fun s : Fin d → Fin J => strip θ h s x)).card : ℝ) /
      (J : ℝ)^d ≤ 2 * d * θ + 2 * d / J

def MomentBox : Prop :=
  ∀ (d : ℕ) (M ε : ℝ), 0 ≤ M → 0 < ε →
    ∃ R : ℝ, 0 < R ∧
      ∀ (N : ℕ) (hN : 0 < N) (W : ℕ → Point d),
        prefixAverage N (fun n => squaredLength (W n)) ≤ M →
        (uniformPrefix N hN : Measure ℕ) {n | ∃ i, R < |W n i|} < ENNReal.ofReal ε

def PeriodicGrid : Prop :=
  ∀ (d J : ℕ), 0 < J → ∀ (R κ θ : ℝ), 0 < R → 0 < κ → 0 < θ → θ < 1/2 →
  ∃ (K : ℕ) (h : ℝ), 0 < h ∧ (d : ℝ) * h^2 < κ^2 ∧ R + 2*h ≤ K*h ∧
    (∀ (s : Fin d → Fin J) (x : Point d), (∀ i, |x i| ≤ R) →
      squaredLength (x - representative h s (cell K h s x)) < κ^2) ∧
    ∃ w : (Fin d → Fin J) → (Fin d → Fin (2*K+1)) → C(Torus d, ℝ),
      (∀ s a z, 0 ≤ w s a z) ∧
      (∀ s z, ∑ a, w s a z = 1) ∧
      (∀ s a x, ¬strip θ h s x →
        w s a (turns ((2*(K : ℝ)+1)*h) x) = if cell K h s x = a then 1 else 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ (B : ℕ)
        (freq : (Fin d → Fin J) → (Fin d → Fin (2*K+1)) → Fin B → Fin d → ℤ)
        (coeff : (Fin d → Fin J) → (Fin d → Fin (2*K+1)) → Fin B → ℂ),
        (∀ s a j i, (freq s a j i).natAbs ≤ B) ∧ (∀ s a j, ‖coeff s a j‖ ≤ B) ∧
        ∀ s a z, ‖(w s a z : ℂ) -
          ∑ j, coeff s a j * UnitAddTorus.mFourier (freq s a j) z‖ < δ)

/-- The additive frequency, in radians, corresponding to an integer grid frequency. -/
def frequency {d : ℕ} (P : ℝ) (k : Fin d → ℤ) (i : Fin d) : ℝ :=
  2 * Real.pi / P * k i

def pairing {d : ℕ} (v x : Point d) : ℝ := ∑ i, v i * x i

def CharacterFormula : Prop :=
  ∀ (d : ℕ) (P : ℝ) (k : Fin d → ℤ) (b : Point d) (A : ℕ → Point d),
    IsAdditive A →
    ∃ v : Phase, IsMultiplicative v ∧
      (∀ n, v n = Circle.exp (pairing (frequency P k) (A n))) ∧
      ∀ n, UnitAddTorus.mFourier k (turns P (b + A n)) =
        (Circle.exp (pairing (frequency P k) b) : ℂ) * (v n : ℂ)

def PhaseSums : Prop :=
  ∀ (d k : ℕ) (P : ℝ) (w : C(Torus d, ℝ)) (δ : ℝ) (a : Fin k → Fin d → ℤ)
    (c : Fin k → ℂ),
    (∀ z, ‖(w z : ℂ) - ∑ j, c j * UnitAddTorus.mFourier (a j) z‖ < δ) →
    ∀ (b : Point d) (A : ℕ → Point d), IsAdditive A →
      ∃ (q : Fin k → ℂ) (v : Fin k → Phase),
        (∀ j, ‖q j‖ = ‖c j‖ ∧ IsMultiplicative (v j) ∧
          ∀ n, v j n = Circle.exp (pairing (frequency P (a j)) (A n))) ∧
        ∀ n, ‖(w (turns P (b + A n)) : ℂ) - ∑ j, q j * (v j n : ℂ)‖ < δ

def normalizedPoint {d : ℕ} (N : ℕ) (Q : Finset ℕ) (c : Point d)
    (e : Fin d → ℕ → ℝ) (n : ℕ) : Point d :=
  fun i => c i * Real.log ((n : ℝ) / N) +
    ∑ p ∈ Q, e i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))

def RestrictedCharacters : Prop :=
  ∀ (d : ℕ) (P : ℝ) (k : Fin d → ℤ),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 0 < N → ∀ (Q : Finset ℕ), IsPrimeSet Q →
      ∀ (c : Point d) (e : Fin d → ℕ → ℝ),
        (∀ i, |c i| ≤ 1) → (∀ i, ∑ p ∈ Q, (e i p)^2 / (p : ℝ) ≤ 1) →
        ∃ (η : Circle) (t : ℝ) (f : ℕ → ℝ),
          |t| + ∑ p ∈ Q, (f p)^2 / (p : ℝ) ≤ B ∧
          (∀ p, p ∉ Q → f p = 0) ∧
          ∀ n : ℕ, 0 < n →
            UnitAddTorus.mFourier k (turns P (normalizedPoint N Q c e n)) =
              (η : ℂ) * (Circle.exp
                (t * Real.log n + ∑ p ∈ Q, f p * (primeExponent p n : ℝ)) : ℂ)

/-- The bound on valuation coefficients gives the squared prime-distance bound
for the unital phase after removing the constant character factor. -/
def ValuationPhase : Prop :=
  ∀ (Q : Finset ℕ) (t : ℝ) (f : ℕ → ℝ),
    ∃ v : Phase, IsCompletelyMultiplicative v ∧
      (∀ n, v n = Circle.exp
        (t * Real.log n + ∑ p ∈ Q, f p * (primeExponent p n : ℝ))) ∧
      ∀ T : Finset ℕ, IsPrimeSet T →
        (∑ p ∈ T, ‖(v p : ℂ) - (Circle.exp (t * Real.log p) : ℂ)‖^2 / (p : ℝ)) ≤
          ∑ p ∈ Q, (f p)^2 / (p : ℝ)

end

end ArithmeticShiftLaws.GridTestsSpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineSplit
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SingularProduct
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentreRotation

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.AffineLocalSpec

open ShiftSpec ResidueSpec AffineDataSpec AffineFactorsSpec

noncomputable section

abbrev LargePrime (Y : ℕ) := {p : Nat.Primes // Y < p.val}

/-- The inverse of the deterministic rotation contributed by one prime. -/
def inversePrimeCentre (w : Phase) (p : Nat.Primes) : ℂ :=
  Circle.exp (-principalAngle w p * valuationMean p)

/-- The deterministic rotation from primes strictly above the small-prime cutoff. -/
def largePrimeCentre (w : Phase) (Y N : ℕ) : Circle :=
  Circle.exp (∑ p ∈ (primesThrough N).filter (fun p => Y < p.val),
    principalAngle w p * valuationMean p)

def centredPrimeMean (h : Positive → ℂ) (w : Phase) (p : Nat.Primes) : ℂ :=
  inversePrimeCentre w p * affinePrimeMean h p

def centredLargePrimeMean (h : Positive → ℂ) (w : Phase) (Y : ℕ) : ℂ :=
  ∏' p : LargePrime Y, centredPrimeMean h w p.val

def jointCentredPrimeMean {k : ℕ} (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (p : Nat.Primes) : ℂ :=
  (∏ j, inversePrimeCentre (w j) p) * (1 + ∑ j, (affinePrimeMean (h j) p - 1))

def primeMeanLimitStatement : Prop :=
  ∀ (H : ℕ → Positive → ℂ) (h : Positive → ℂ),
    (∀ i n, ‖H i n‖ ≤ 1) → (∀ n, Tendsto (fun i => H i n) atTop (𝓝 (h n))) →
    ∀ p : Nat.Primes, Tendsto (fun i => affinePrimeMean (H i) p) atTop (𝓝 (affinePrimeMean h p))

def singularProductLimitStatement : Prop :=
  ∀ {k : ℕ} (H : ℕ → Fin k → Positive → ℂ) (h : Fin k → Positive → ℂ),
    (∀ i j, H i j 1 = 1) → (∀ i j n, ‖H i j n‖ ≤ 1) →
    (∀ j n, Tendsto (fun i => H i j n) atTop (𝓝 (h j n))) →
    ∀ Y : ℕ, 3 ≤ Y →
    Tendsto (fun i => affineSingularProduct (H i) Y) atTop (𝓝 (affineSingularProduct h Y))

def centredPrimeProductsStatement : Prop :=
  ∀ {k : ℕ} (h u : Fin k → Positive → ℂ) (w : Fin k → Phase),
    (∀ j, h j 1 = 1) → (∀ j n, ‖h j n‖ ≤ 1) →
    (∀ j, u j 1 = 1) → (∀ j n, ‖u j n‖ ≤ 1) →
    (∀ j n, h j n = (w j n.val : ℂ) * u j n) →
    (∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ)) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    (∀ j, AdmissiblePhase (w j)) →
    (∀ j, Summable (fun p : Nat.Primes => ‖centredPrimeMean (h j) (w j) p - 1‖)) ∧
    ∀ Y : ℕ, 3 ≤ Y →
      (∀ j, Multipliable (fun p : LargePrime Y => centredPrimeMean (h j) (w j) p.val)) ∧
      HasProd (fun p : LargePrime Y => jointCentredPrimeMean h w p.val)
        (affineSingularProduct h Y * ∏ j, centredLargePrimeMean (h j) (w j) Y)

/-- The periodic weight and character contributions together with the retained
small-prime powers. The small-prime centres have already cancelled. -/
def smallFactor {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ)
    (Y : ℕ) (z : ProfiniteInt) : ℂ :=
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  ψ ((residue q₀.val z).val : ℤ) *
    ∏ j, (localCharacter (χ j) (profiniteAffineArgument forms j z) : ℂ) *
      profiniteSmallPrimePart Y (h j) (profiniteAffineArgument forms j z)

def largeFactorThrough {k : ℕ} (forms : AffineForms k) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (Y B : ℕ) (z : ProfiniteInt) : ℂ :=
  ∏ p ∈ (primesThrough B).filter (fun p => Y < p.val),
    ∏ j, inversePrimeCentre (w j) p *
      h j (affinePrimePower p (valuation p (profiniteAffineArgument forms j z)))

def smallPrimeLimitStatement : Prop :=
  ∀ {k : ℕ} {q₀ : Positive} (forms : AffineForms k) (row : ℕ → AffineRow k q₀)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (t : ℕ → Fin k → ℝ)
    (h : Fin k → Positive → ℂ) (Y : ℕ),
    (∀ r : ZMod q₀.val, Tendsto (fun i => (row i).weight (r.val : ℤ)) atTop (𝓝 (ψ r.val))) →
    (∀ j n, Tendsto (fun i => affineUntwisted (row i) χ (t i) j n) atTop (𝓝 (h j n))) →
    Tendsto (fun i => affineSmallPrimeMean forms (row i) χ (t i) Y) atTop
      (𝓝 (∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z ∂residueHaar))

/-- The averaged arithmetic observation uses the centre at the original cutoff,
even if an individual affine argument exceeds that cutoff. -/
def centredArithmeticFactor {k : ℕ} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (Y N n : ℕ) : ℂ :=
  if hp : ∀ j, 0 < affineArgument forms j (n : ℤ) then
    ψ (n : ℤ) * ∏ j,
      let m : Positive := ⟨(affineArgument forms j (n : ℤ)).toNat,
        Int.pos_iff_toNat_pos.mp (hp j)⟩
      (characterStar (χ j) m.val : ℂ) * h j m / (largePrimeCentre (w j) Y N : ℂ)
  else 0

def conditioningOnMultiplesStatement : Prop :=
  ∀ (D : Positive),
    Measure.map (fun z : ProfiniteInt => (D.val : ProfiniteInt) * z) residueHaar =
      (D.val : ℝ≥0∞) • residueHaar.restrict {z | residue D.val z = 0}

/-- A single finite residue test approximates both the Haar limit and the empirical
factor. Under sampling on the multiples of D the empirical variable here is
n = m/D, so the residues used in these tests are the residues after division. -/
def affineLocalApproximationStatement : Prop :=
  ∀ {k K Y : ℕ} {q₀ : Positive} {C : ℝ} (forms : AffineForms k),
    AffineCutoffAdmissible forms q₀ K C Y →
    ∀ (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h u : Fin k → Positive → ℂ)
      (w : Fin k → Phase),
    Function.Periodic ψ (q₀.val : ℤ) → (∀ n, ‖ψ n‖ ≤ 1) →
    (∀ j, (χ j).level.val ≤ Y) →
    (∀ j, IsMultiplicative (h j)) → (∀ j, h j 1 = 1) → (∀ j n, ‖h j n‖ ≤ 1) →
    (∀ j, IsMultiplicative (u j)) → (∀ j, u j 1 = 1) → (∀ j n, ‖u j n‖ ≤ 1) →
    (∀ j n, h j n = (w j n.val : ℂ) * u j n) →
    (∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ)) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    (∀ j, AdmissiblePhase (w j)) →
    ∃ F : ProfiniteInt → ℂ, Measurable F ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      Tendsto (fun B : ℕ => ∫ z,
        ‖smallFactor (q₀ := q₀) forms ψ χ h Y z * largeFactorThrough forms h w Y B z - F z‖
        ∂residueHaar) atTop (𝓝 0) ∧
      (∫ z, F z ∂residueHaar) =
        (∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z ∂residueHaar) *
          (affineSingularProduct h Y * ∏ j, centredLargePrimeMean (h j) (w j) Y) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (q : Positive) (G : ZMod q.val → ℂ),
        (∀ r, ‖G r‖ ≤ 1) ∧
        (∫ z, ‖F z - G (residue q.val z)‖ ∂residueHaar) < ε ∧
        ∀ᶠ N : ℕ in atTop,
          (∑ n ∈ Finset.Icc 1 N,
            ‖centredArithmeticFactor forms ψ χ h w Y N n - G (n : ZMod q.val)‖) /
              (N : ℝ) < ε

def sumOnMultiplesStatement : Prop :=
  ∀ {E : Type} [AddCommMonoid E] (D : Positive) (N : ℕ) (f : ℕ → E),
    (∑ m ∈ (Finset.Icc 1 (D.val * N)).filter (fun m => D.val ∣ m), f (m / D.val)) =
      ∑ n ∈ Finset.Icc 1 N, f n

def largePrimeCentreUniformStatement : Prop :=
  ∀ (w : Phase), AdmissiblePhase w → ∀ (Y : ℕ) (A : ℝ), 1 < A →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M : ℝ) ≤ A * (N : ℝ) →
        dist (largePrimeCentre w Y M / largePrimeCentre w Y N) 1 < ε

abbrev largePrimeCentreType := type_of% @largePrimeCentre
abbrev centredLargePrimeMeanType := type_of% @centredLargePrimeMean

end
end ComplexShiftLimits.AffineLocalSpec

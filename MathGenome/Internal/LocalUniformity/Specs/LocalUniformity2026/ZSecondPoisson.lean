import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoisson

namespace LocalUniformity.Eisenstein.SecondPoissonSpec

open CoeffSpec FixedSpec RowsSpec FirstPoissonSpec
open scoped BigOperators ContDiff

noncomputable section
open Classical

abbrev q (n : NonzeroIdeal) : ℝ := idealNorm n
abbrev qElement (x : Integer) : ℝ := PairSpec.integralNorm x

/-- The common factor in the second pairing is (g=es). The variable (s)
keeps track of the quotient (g/e) without an ideal division operation. -/
structure RowData where
  C : NonzeroIdeal
  t : NonzeroIdeal
  d : NonzeroIdeal
  e : NonzeroIdeal
  s : NonzeroIdeal
  w : NonzeroIdeal
  h : Integer

def RowData.common (a : RowData) : Ideal Integer := a.e.val * a.s.val

def RowData.exclusion (a : RowData) : Ideal Integer := a.t.val * a.s.val

def RowData.twist (a : RowData) : Ideal Integer := a.C.val * a.e.val * a.w.val

def RowData.frequency (a : RowData) : Integer :=
  normalizedGenerator a.d * normalizedGenerator a.e * a.h

/-- Algebraic conditions before the Fourier support restriction. -/
def RowData.admissible (a : RowData) (S : Set (Ideal Integer))
    (v L : ℝ) : Prop :=
  (a.C, a.t) ∈ outerPairs S v L ∧ a.C.val ≤ a.d.val ∧
  GoodSquarefree S a.e ∧ GoodSquarefree S a.s ∧ GoodSquarefree S a.w ∧
  Coprime a.e a.s ∧ a.common ⊔ (a.C.val * a.t.val) = ⊤ ∧
  a.w.val ⊔ (a.common * a.C.val * a.t.val) = ⊤ ∧ a.h ≠ 0

/-- The normalized test after putting the square-root conductor in the tests. -/
def normalizedTest (U : ℝ → ℂ) (z : ℝ) : ℂ :=
  ((Real.sqrt z)⁻¹ : ℝ) * U z

def kernel (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L : ℝ)
    (r : NonzeroIdeal) (k : Integer) (z₁ z₂ : ℝ) : ℂ :=
  normalizedTest U z₁ * star (normalizedTest U z₂) *
    RadialSpec.profile (fourier f)
      (cI * totalScale * F * qElement k * q r ^ 2 / (H * L * z₁ * z₂))

def multiplier {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (r f' : NonzeroIdeal) (k : Integer) (n : NonzeroIdeal) : ℂ :=
  if Coprime n r then
    aValue n * fixedValue ξ n * sexticSymbol n (k * normalizedGenerator f' ^ 4)
  else 0

/-- Diagonal contribution from the zero Fourier frequency. -/
def diagonal (S : Set (Ideal Integer)) (f : SchwartzMap ℂ ℂ)
    (U : ℝ → ℂ) (v cI totalScale H L F : ℝ) : ℝ :=
  ∑ᶠ Ct : outerPairs S v L, ∑ᶠ d : inclusionDivisors Ct.val.1,
    let C := Ct.val.1
    let t := Ct.val.2
    let ℓ := columnScale L C t
    poissonFactor H L F C d.val * dualScale cI totalScale H L F C d.val *
      (RadialSpec.profile (fourier f) 0).re *
      (∑ᶠ x : columnIndices S (2 * v * ℓ) (fun n => Coprime n C ∧ Coprime n t),
        ‖U (q x.val / ℓ)‖ ^ 2 *
          (∑ᶠ e : inclusionDivisors x.val, (idealMobius e.val : ℝ) / q e.val))

def diagonalBoundStatement : Prop :=
  ∀ (I : CompactRatios) (S : Set (Ideal Integer)) (f : SchwartzMap ℂ ℂ)
    (cI C₀ : ℝ), 1 ≤ cI → 1 ≤ C₀ →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F totalScale : ℝ), 2 ≤ D → 1 ≤ H → 1 ≤ L → 1 ≤ F →
        H ≤ totalScale → L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (U : ℝ → ℂ) (B : ℝ), 0 ≤ B → (∀ z, ‖U z‖ ≤ B) →
        |diagonal S f U I.upper cI totalScale H L F| ≤ K * D ^ ε * totalScale * B ^ 2

/-- The scales and support of each nonzero term after the new row substitution. -/
def reindexStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (a : RowData) (g r f' n₁ n₂ : NonzeroIdeal)
    (v H L F totalScale cI : ℝ),
    (∀ P ∈ S, P.IsPrime) → a.admissible S v L → g.val = a.common → r.val = a.exclusion → f'.val = a.twist →
    0 < H → 0 < L → 0 < F → 0 < totalScale → 0 < cI →
    let ℓ := columnScale L a.C a.t
    let Y := dualScale cI totalScale H L F a.C a.d
    let z₁ := q n₁ * q r * q f' / L
    let z₂ := q n₂ * q r * q f' / L
    GoodSquarefree S r ∧ GoodSquarefree S f' ∧ Coprime r f' ∧
    ℓ / (q g * q a.w) = L / (q r * q f') ∧
    poissonFactor H L F a.C a.d * (Y * q g / (q a.e * ℓ)) =
      cI * totalScale * q r / L ^ 2 ∧
    Y * qElement a.h * q g ^ 2 / (q a.e * ℓ ^ 2 * z₁ * z₂) =
      cI * totalScale * F * qElement a.frequency * q r ^ 2 / (H * L * z₁ * z₂) ∧
    (∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ), BandlimitedMajorant Φ f CΦ →
      4 * CΦ * v ^ 2 ≤ cI → z₁ ≤ 2 * v → z₂ ≤ 2 * v →
      RadialSpec.profile (fourier f)
        (cI * totalScale * F * qElement a.frequency * q r ^ 2 / (H * L * z₁ * z₂)) ≠ 0 →
      q r * q f' ≤ 2 * v * L ∧
      0 < qElement a.frequency ∧ qElement a.frequency ≤ H * L / (totalScale * F * q r ^ 2))

def fiber (S : Set (Ideal Integer)) (v L : ℝ) (r f' : NonzeroIdeal)
    (k : Integer) : Set RowData :=
  {a | a.admissible S v L ∧ r.val = a.exclusion ∧ f'.val = a.twist ∧ k = a.frequency}

def fiberBoundStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (v L : ℝ) (r f' : NonzeroIdeal) (k : Integer),
    (fiber S v L r f' k).Finite ∧
    Nat.card (fiber S v L r f' k) ≤ idealDivisorCount r * (idealDivisorCount f') ^ 3

/-- Local identity at (b=wn) after the finite phase is expanded into characters.
The condition on (n) includes all the exclusions prior to combining the
sextic twists into the single argument (k'(f')^4). -/
def multiplierStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (ξ : Character M hm) (a : RowData) (g r f' b n : NonzeroIdeal) (v L : ℝ),
    a.admissible S v L → g.val = a.common → r.val = a.exclusion → f'.val = a.twist →
    b.val = a.w.val * n.val → GoodSquarefree S n →
    let oldFactor := fun j : NonzeroIdeal =>
      aValue j * fixedValue ξ j * sexticSymbol j (normalizedGenerator a.C) ^ 4 *
        sexticSymbol j (normalizedGenerator a.d) *
        residueSymbolPower 6 j (-1) (normalizedGenerator a.e) * sexticSymbol j a.h
    ‖oldFactor a.w‖ ≤ 1 ∧
    (if n.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤ then oldFactor b else 0) =
      oldFactor a.w * multiplier ξ r f' a.frequency n

/-- A row index collects the output ideals and a preimage under the
second Poisson reindexing, with the support cutoffs in the output variables. -/
def transformedRows (S : Set (Ideal Integer)) (v H L F totalScale : ℝ) :=
  {a : RowData × NonzeroIdeal × NonzeroIdeal |
    a.1 ∈ fiber S v L a.2.1 a.2.2 a.1.frequency ∧
    q a.2.1 * q a.2.2 ≤ 2 * v * L ∧
    qElement a.1.frequency ∈ Set.Ioc 0 (H * L / (totalScale * F * q a.2.1 ^ 2))}

def decompositionStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ),
    BandlimitedMajorant Φ f CΦ → max 1 (4 * CΦ * I.upper ^ 2) ≤ cI →
    ∀ (H L F totalScale : ℝ), 1 ≤ H → 1 ≤ L → 1 ≤ F →
      H ≤ totalScale → L * F ≤ totalScale →
    ∀ (ξ₁ : Character M hm),
    ∃ weight : transformedRows S I.upper H L F totalScale → Character M hm → ℂ,
      (∀ a ξ, ‖weight a ξ‖ ≤ 1) ∧
      ∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U →
        Function.support U ⊆ Set.Icc (I.lower / 2) (2 * I.upper) →
      quadraticFormValue S ξ₁ Φ U I.upper cI totalScale H L F =
        diagonal S f U I.upper cI totalScale H L F +
        (∑ᶠ a : transformedRows S I.upper H L F totalScale, ∑ᶠ ξ : Character M hm,
          let r := a.val.2.1
          let f' := a.val.2.2
          let k := a.val.1.frequency
          let X₀ := L / (q r * q f')
          let cols := columnIndices S (2 * I.upper * X₀) (fun _ => True)
          ((cI * totalScale * q r / L ^ 2 : ℝ) : ℂ) * weight a ξ *
            ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
              multiplier ξ r f' k n₁.val * star (multiplier ξ r f' k n₂.val) *
              kernel f U cI totalScale F H L r k (q n₁.val / X₀) (q n₂.val / X₀)).re

end
end LocalUniformity.Eisenstein.SecondPoissonSpec

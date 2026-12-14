import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoisson
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.SecondPoissonExpandSpec

open CoeffSpec FixedSpec FirstPoissonSpec RowsSpec SecondPoissonSpec
open scoped BigOperators

noncomputable section

open private omega_im from MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions

private theorem embedding_inj : Function.Injective embedding := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : (z.re : ℂ) + (z.im : ℂ) * omega = 0 := by
    simpa [embedding, QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul] using hz
  have hi := congrArg Complex.im hz'
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at hi
  have hω : omega.im ≠ 0 := by rw [omega_im]; positivity
  have hzi : z.im = 0 := by
    exact_mod_cast (mul_eq_zero.mp hi).resolve_right hω
  have hzr : z.re = 0 := by simpa [hzi] using hz'
  exact QuadraticAlgebra.ext hzr hzi

/-- Product of two nonzero ideals. -/
abbrev idealProduct (a b : NonzeroIdeal) : NonzeroIdeal :=
  ⟨a.val * b.val, by
    let _ : IsDomain Integer := Function.Injective.isDomain embedding embedding_inj
    exact fun h => (Ideal.mul_eq_bot.mp h).elim a.property b.property⟩

abbrev CommonColumns (S : Set (Ideal Integer)) (Q : NonzeroIdeal) (X : ℝ) :=
  columnIndices S X (fun x => Coprime x Q)

abbrev RemainderColumns (S : Set (Ideal Integer)) (Q g : NonzeroIdeal) (X : ℝ) :=
  CommonColumns S (idealProduct g Q) (X / q g)

abbrev LocalFrequency (K : ℝ) :=
  {h : {h : Integer // h ≠ 0} // qElement h.val ≤ K}

def extractedFactor {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (a : RowData) (b : NonzeroIdeal) : ℂ :=
  aValue b * fixedValue ξ b * sexticSymbol b (normalizedGenerator a.C) ^ 4 *
    sexticSymbol b (normalizedGenerator a.d) *
    residueSymbolPower 6 b (-1) (normalizedGenerator a.e) * sexticSymbol b a.h

def columnRow (C t d e : NonzeroIdeal) (h : Integer) : RowData :=
  ⟨C, t, d, e, ⟨⊤, top_ne_bot⟩, ⟨⊤, top_ne_bot⟩, h⟩

def columnTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (cξ : Character M hm → ℂ) (ξ : Character M hm) (a : RowData)
    (g b c : NonzeroIdeal) (A ℓ Y : ℝ) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) : ℂ :=
  ((A * (Y / (q a.e * Real.sqrt (q b * q c))) : ℝ) : ℂ) *
    (U (q (idealProduct g b) / ℓ) * star (U (q (idealProduct g c) / ℓ))) *
    RadialSpec.profile (fourier f) (Y * qElement a.h / (q b * q c * q a.e)) *
    (cξ ξ * (idealMobius a.e : ℂ)) *
    (extractedFactor ξ a b * star (extractedFactor ξ a c))

/-- Exact nonzero-frequency sum after the common-divisor Möbius inclusion. -/
def expandedSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (cξ : Character M hm → ℂ) (f : SchwartzMap ℂ ℂ)
    (U : ℝ → ℂ) (CΦ v cI totalScale H L F : ℝ) : ℂ :=
  ∑ᶠ Ct : outerPairs S v L, ∑ᶠ d : inclusionDivisors Ct.val.1,
    let C := Ct.val.1
    let t := Ct.val.2
    let ℓ := columnScale L C t
    let A := poissonFactor H L F C d.val
    let Y := dualScale cI totalScale H L F C d.val
    let X := 2 * v * ℓ
    let Q := idealProduct C t
    let K := max (CΦ * X ^ 3 / Y) (H * L / (totalScale * F))
    ∑ᶠ g : CommonColumns S Q X,
      ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : LocalFrequency K, ∑ᶠ ξ : Character M hm,
        ∑ᶠ w : RemainderColumns S Q g.val X,
          ∑ᶠ n₁ : RemainderColumns S (idealProduct g.val Q) w.val (X / q g.val),
          ∑ᶠ n₂ : RemainderColumns S (idealProduct g.val Q) w.val (X / q g.val),
            (idealMobius w.val : ℂ) *
              columnTerm cξ ξ (columnRow C t d.val e.val h.val.val) g.val
                (idealProduct w.val n₁.val) (idealProduct w.val n₂.val) A ℓ Y f U

/-- The phase coefficients are bounded independently of the column test. -/
def expansionStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ),
    BandlimitedMajorant Φ f CΦ → max 1 (4 * CΦ * I.upper ^ 2) ≤ cI →
    ∀ (H L F totalScale : ℝ), 1 ≤ H → 1 ≤ L → 1 ≤ F →
      H ≤ totalScale → L * F ≤ totalScale →
    ∀ (ξ₁ : Character M hm),
    ∃ cξ : Character M hm → ℂ, (∀ ξ, ‖cξ ξ‖ ≤ 1) ∧
      ∀ (U : ℝ → ℂ),
        quadraticFormValue S ξ₁ Φ U I.upper cI totalScale H L F =
          diagonal S f U I.upper cI totalScale H L F +
            (expandedSum S cξ f U CΦ I.upper cI totalScale H L F).re

def CommonColumnsType :=
  Set (Ideal Integer) → NonzeroIdeal → ℝ → Set NonzeroIdeal

def RemainderColumnsType :=
  Set (Ideal Integer) → NonzeroIdeal → NonzeroIdeal → ℝ → Set NonzeroIdeal

def LocalFrequencyType :=
  ℝ → Type

def extractedFactorType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3}, Character M hm → RowData → NonzeroIdeal → ℂ

def columnRowType :=
  NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → Integer → RowData

def columnTermType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3}, (Character M hm → ℂ) → Character M hm → RowData → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℝ → ℝ → ℝ → SchwartzMap ℂ ℂ → (ℝ → ℂ) → ℂ

def expandedSumType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3}, Set (Ideal Integer) → (Character M hm → ℂ) → SchwartzMap ℂ ℂ → (ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

end
end LocalUniformity.Eisenstein.SecondPoissonExpandSpec

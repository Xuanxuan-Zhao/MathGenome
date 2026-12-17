import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFormula
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSingle
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineFormulaSpec AffineIndependenceSpec AffineSplitSpec
open AffineLocalSpec (largePrimeCentre centredLargePrimeMean)
open FourierTestsSpec (UnitDisc)
open ShiftLimits.ProcessSpec (iid)

open private untwisted_one untwisted_mul untwisted_norm from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction
open private circle_mul_star_self from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSplit
open private tendsto_zero_mul_of_bound norm_affineIntegral_le from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineProduct

noncomputable section

local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k × Background k) := Prod.borelSpace

/-- Close one-variable estimates can be multiplied after removing the unit
phases. This works even when some of the limiting means vanish. -/
private theorem product_mean_error {k : ℕ} (M : ℕ → Fin k → ℂ)
    (c : ℕ → Fin k → Circle) (b : Fin k → ℂ)
    (h : ∀ j, Tendsto (fun i => M i j - (c i j : ℂ) * b j) atTop (𝓝 0)) :
    Tendsto (fun i => (∏ j, (c i j : ℂ) * b j) - ∏ j, M i j) atTop (𝓝 0) := by
  have hc (i : ℕ) (j : Fin k) : (c i j : ℂ) * star (c i j : ℂ) = 1 :=
    circle_mul_star_self (c i j)
  have hnormalized (j : Fin k) :
      Tendsto (fun i => M i j * star (c i j : ℂ)) atTop (𝓝 (b j)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine (tendsto_zero_mul_of_bound (h j) (B := 1) (g := fun i => star (c i j : ℂ))
      (fun i => by simp)).congr fun i => ?_
    rw [sub_mul, mul_right_comm (c i j : ℂ), hc, one_mul]
  have hp := tendsto_finsetProd Finset.univ (fun j _ => hnormalized j)
  have hd : Tendsto (fun i => (∏ j, b j) - ∏ j, M i j * star (c i j : ℂ))
      atTop (𝓝 0) := by
    simpa only [sub_self] using hp.const_sub (∏ j, b j)
  refine (tendsto_zero_mul_of_bound hd (B := 1) (g := fun i => ∏ j, (c i j : ℂ))
    (fun i => by simp [norm_prod])).congr fun i => ?_
  rw [sub_mul, mul_comm (∏ j, b j), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_assoc, mul_comm (star (c i j : ℂ)), hc, mul_one]

/-- The coefficient multiplying the one-variable means. -/
private def formulaCoefficient {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (N : Positive) (row : AffineRow k q₀) (χ : Fin k → ModelCharacter)
    (t : Fin k → ℝ) (K Y : ℕ) : ℂ :=
  (∏ j, (twist (t j) ((forms.slope j).val * N.val) : ℂ)) *
    AffineFactorsSpec.affineOscillatoryIntegral forms N K t *
    affineSmallPrimeMean forms row χ t Y *
    affineSingularProduct (affineUntwisted row χ t) Y

private theorem formulaCoefficient_bound {k : ℕ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q₀ : Positive} (forms : AffineForms k)
      (N : Positive) (row : AffineRow k q₀) (χ : Fin k → ModelCharacter)
      (t : Fin k → ℝ) (K Y : ℕ), 3 ≤ Y →
      ‖formulaCoefficient forms N row χ t K Y‖ ≤ B := by
  obtain ⟨B, hB, hsingular⟩ := SingularProduct.affineSingularProductEstimate k
  refine ⟨B, hB, ?_⟩
  intro q₀ forms N row χ t K Y hY
  have hsmall := (SingularProduct.affineSmallPrimeFactors forms row χ t Y).2.2.2
  have hsing := (hsingular (affineUntwisted row χ t) (untwisted_one row χ t)
    (fun j n => (untwisted_norm row χ t j n).trans_le (row.bounded j n)) Y hY).2.1
  unfold formulaCoefficient
  simp only [norm_mul, norm_prod, Circle.norm_coe, Finset.prod_const_one, one_mul]
  calc
    _ ≤ ‖affineSingularProduct (affineUntwisted row χ t) Y‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by
        calc
          _ ≤ ‖AffineFactorsSpec.affineOscillatoryIntegral forms N K t‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hsmall
          _ ≤ 1 := norm_affineIntegral_le forms N K t)
    _ ≤ B := hsing

set_option maxHeartbeats 800000 in
private theorem affineFormula_subsequence {k K Y : ℕ} {q₀ : Positive} {C : ℝ}
    (forms : AffineForms k) (hY : AffineCutoffAdmissible forms q₀ K C Y)
    (N₀ : ℕ → Positive) (row₀ : ℕ → AffineRow k q₀)
    (χ₀ : ℕ → Fin k → ModelCharacter) (t₀ : ℕ → Fin k → ℝ)
    (hN₀ : Tendsto (fun i => (N₀ i).val) atTop atTop)
    (hmodels₀ : ∀ i, AffineModelsAdmissible (row₀ i) (N₀ i) K C (χ₀ i) (t₀ i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun i =>
      affineCorrelation forms (row₀ (σ i)) (N₀ (σ i)) -
        formulaCoefficient forms (N₀ (σ i)) (row₀ (σ i)) (χ₀ (σ i)) (t₀ (σ i)) K Y *
          ∏ j, affineLargePrimeMean
            (affineUntwisted (row₀ (σ i)) (χ₀ (σ i)) (t₀ (σ i)) j) (N₀ (σ i)) Y)
      atTop (𝓝 0) := by
  classical
  obtain ⟨φ, χ, ψ, h, u, w, hφ, hχ, hψper, hψ, hweight, hdata⟩ :=
    affineExtract N₀ row₀ K C χ₀ t₀ hN₀ hmodels₀
  simp only [forall_and] at hdata
  rcases hdata with ⟨hlim, hhm, hh₁, hh, _, hsum, hdir, hw, hum, hu₁, hu, hueq, hur, hrad⟩
  let N i := N₀ (φ i)
  let row i := row₀ (φ i)
  let t i := t₀ (φ i)
  let H i := affineUntwisted (row i) χ (t i)
  have hN : Tendsto (fun i => (N i).val) atTop atTop := hN₀.comp hφ.tendsto_atTop
  have hmodels i : AffineModelsAdmissible (row i) (N i) K C χ (t i) := by
    simpa only [hχ] using hmodels₀ (φ i)
  have hH j n : Tendsto (fun i => H i j n) atTop (𝓝 (h j n)) := by
    simpa only [hχ] using hlim j n
  have hH₁ i j : H i j 1 = 1 := untwisted_one (row i) χ (t i) j
  have hHb i j n : ‖H i j n‖ ≤ 1 :=
    (untwisted_norm (row i) χ (t i) j n).trans_le ((row i).bounded j n)
  have hd i j : residualPrimeDistance (N i).val (H i j) ≤ C :=
    (residualPrimeDistance_untwisted (row i) χ (t i) j (N i).val).trans_le ((hmodels i j).2.1)
  have hsplit j n : h j n = (w j n.val : ℂ) * u j n := by
    rw [hueq, ← mul_assoc, mul_comm (w j n.val : ℂ) (h j n), mul_assoc,
      circle_mul_star_self, mul_one]
  have hur' j p : u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ) := by
    conv_lhs => rw [hur j p]
    conv_rhs => rw [hur j p, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨_, r, _, hrm, _, hr, _, hrfixed, hrdist, hprefix, haffine⟩ :=
    affineSplit N H h u w C hN (fun i => untwisted_mul (row i) χ (t i))
      hH₁ hHb hd hH hdir hum hu₁ hu hueq hur hsum hrad
  let D : Positive := ∏ j, forms.slope j
  have hD (j : Fin k) : (forms.slope j).val ∣ D.val := by
    apply PNat.dvd_iff.mp
    exact Finset.dvd_prod_of_mem forms.slope (Finset.mem_univ j)
  obtain ⟨τ, ν, ρ, _, hτ, hweak, hρ, _⟩ :=
    affineFullLimit forms D hD N r t hr hN hrm hrfixed (hrdist D)
      ⟨C, K, fun i j => (hmodels i j).2.2⟩
  let N' := N ∘ τ
  let row' := row ∘ τ
  let t' := t ∘ τ
  let r' := r ∘ τ
  let H' := H ∘ τ
  have hN' : Tendsto (fun i => (N' i).val) atTop atTop := hN.comp hτ.tendsto_atTop
  have hprod := affineProduct forms D hD hY N' row' χ t' ψ h u w r'
    (fun i => hr (τ i)) ν ρ hN' (fun i => hmodels (τ i)) hψper hψ
    (hweight.comp hτ.tendsto_atTop) (fun j n => (hH j n).comp hτ.tendsto_atTop)
    hhm hh₁ hh hum hu₁ hu hsplit hur' hrad hw (fun i => hrm (τ i))
    (fun j => hτ.tendsto_atTop.eventually (hrfixed j (slopeQuotient forms D hD j))) hweak hρ
    (fun j => (haffine forms 0 j).comp hτ.tendsto_atTop)
  have hsingle := affineSingle D N' Y H' r' t' h u w (fun i => hr (τ i)) ν ρ hN' hY.2.1
    hhm hh₁ hh hum hu₁ hu hsplit hur' hrad hw
    (fun j => by simpa only [one_mul, Function.comp_def, N', H', r'] using
      (hprefix 1 Y j).comp hτ.tendsto_atTop) hweak hρ
  let M i j := affineLargePrimeMean (H' i j) (N' i) Y
  let c i j := largePrimeCentre (w j) Y (N' i).val
  let b j := siteMeans ν j * centredLargePrimeMean (h j) (w j) Y
  have hM := product_mean_error M c b (fun j => by
    simpa only [M, c, b, mul_assoc] using hsingle j)
  let A i := formulaCoefficient forms (N' i) (row' i) χ (t' i) K Y
  obtain ⟨B, _, hB⟩ := formulaCoefficient_bound (k := k)
  have hreplace := tendsto_zero_mul_of_bound hM (g := A) (fun i =>
    hB forms (N' i) (row' i) χ (t' i) K Y hY.2.1)
  have hprod' : Tendsto (fun i => affineCorrelation forms (row' i) (N' i) -
      A i * ∏ j, (c i j : ℂ) * b j) atTop (𝓝 0) := by
    simpa only [A, formulaCoefficient, c, b, mul_assoc] using hprod
  refine ⟨φ ∘ τ, hφ.comp hτ, ?_⟩
  refine (by simpa only [add_zero] using hprod'.add hreplace :
    Tendsto (fun i => (affineCorrelation forms (row' i) (N' i) -
        A i * ∏ j, (c i j : ℂ) * b j) +
      ((∏ j, (c i j : ℂ) * b j) - ∏ j, M i j) * A i) atTop (𝓝 0)).congr fun i => ?_
  simp only [Function.comp_apply, hχ]
  change (_ - A i * _) + (_ - ∏ j, M i j) * A i =
    affineCorrelation forms (row' i) (N' i) - A i * ∏ j, M i j
  ring

theorem affineFormula : affineFormulaStatement := by
  classical
  intro k K Y q₀ C forms hY ε hε
  by_contra! hbad
  choose N hN row χ t hmodel herr using hbad
  have hN' : Tendsto (fun i => (N i).val) atTop atTop := tendsto_atTop_mono hN tendsto_id
  obtain ⟨σ, _, hσ⟩ := affineFormula_subsequence forms hY N row χ t hN' hmodel
  obtain ⟨i, hi⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hσ).eventually_lt_const hε).exists
  exact (not_lt_of_ge (herr (σ i))) hi

end
end ComplexShiftLimits

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

namespace JointGeometry.Amplifier

open Specs.JointGeometry.Amplifier
open MvPolynomial (X)

private theorem totalDegree_wordMonomial {σ : Type*} (w : Word σ) :
    (Word.monomial w).totalDegree = Word.length w :=
  MvPolynomial.totalDegree_monomial w (one_ne_zero : (1 : ℚ) ≠ 0)

private theorem totalDegree_variable_sub {σ : Type*} {s f : σ}
    (hne : letter s ≠ letter f) :
    ((X s : MvPolynomial σ ℚ) - X f).totalDegree = 1 := by
  classical
  apply le_antisymm
  · simpa only [MvPolynomial.totalDegree_X, max_self] using
      MvPolynomial.totalDegree_sub (X s : MvPolynomial σ ℚ) (X f)
  · have hs : letter s ∈ ((X s : MvPolynomial σ ℚ) - X f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub]
      change (MvPolynomial.monomial (letter s) (1 : ℚ)).coeff (letter s) -
        (MvPolynomial.monomial (letter f) (1 : ℚ)).coeff (letter s) ≠ 0
      simp [hne.symm]
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hs

/-- GEO02-D03-06. The final-level path peak forces a lower bound on
the maximum degree of the multipliers in every input-generator representation. -/
theorem finalIdealDegreeLowerBound : FinalIdealDegreeLowerBound := by
  intro r
  obtain ⟨hcard, _, hsides, hne, hjoined, hpeak⟩ := finalAmplifier r
  dsimp only at hcard hsides hne hjoined hpeak ⊢
  let S := letter (finalS (r + 1))
  let F := letter (finalF (r + 1))
  refine ⟨hcard, (Word.binomial_mem_ruleIdeal_iff_joined (finalRules r) S F).mpr hjoined,
    totalDegree_variable_sub hne, ?_, ?_⟩
  · intro p hp
    obtain ⟨hl, hr⟩ := hsides p hp
    change (Word.monomial p.1 - Word.monomial p.2).totalDegree ≤ 5
    calc
      _ ≤ max (Word.monomial p.1).totalDegree (Word.monomial p.2).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
      _ ≤ 5 := by
        simpa only [totalDegree_wordMonomial] using max_le hl hr
  · intro h hrep
    let D := Finset.univ.sup (fun j => (h j).totalDegree)
    have hdeg (j : Fin (finalRules r).length) : (h j).totalDegree ≤ D :=
      Finset.le_sup (f := fun j => (h j).totalDegree) (Finset.mem_univ j)
    obtain ⟨vertices, hpath, hlength⟩ :=
      Word.bounded_path_of_representation (finalRules r) S F D 5 h hsides hdeg hrep hne
    obtain ⟨w, hw, hlarge⟩ := hpeak vertices hpath
    have hbound : Specs.JointGeometry.Amplifier.exponent r + 2 ≤ D + 5 :=
      hlarge.trans (hlength w hw)
    have hindex : (Fintype.card (FinalAlphabet (r + 1)) - 12) / 10 = r := by
      rw [hcard]
      omega
    change 2 ^ (2 ^ ((Fintype.card (FinalAlphabet (r + 1)) - 12) / 10) : ℕ) - 3 ≤ D
    rw [hindex]
    change Specs.JointGeometry.Amplifier.exponent r - 3 ≤ D
    omega

end JointGeometry.Amplifier

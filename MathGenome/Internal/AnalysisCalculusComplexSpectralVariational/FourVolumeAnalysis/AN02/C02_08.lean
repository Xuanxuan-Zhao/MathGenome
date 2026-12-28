import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_02
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN02

theorem scalar_lagrange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (U : Set E) (f : E → ℝ) (x h : E)
    (hU : IsOpen U) (hf : ContDiffOn ℝ (↑(k+1 : ℕ)) f U)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) (_hh : h ≠ 0) :
    ∃ c ∈ Ioo (0 : ℝ) 1, f (x+h) - taylorPolynomial k f x h =
      differentialDiagonal (higherDifferential (k+1) f (x + c • h)) h /
        ((k+1).factorial : ℝ) := by
  let g := fun t : ℝ => f (x + t • h)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (↑(k+1 : ℕ)) g t :=
    (hf.contDiffAt (hU.mem_nhds (hs t ht))).comp t
      (show ContDiffAt ℝ (↑(k+1 : ℕ)) (fun s : ℝ => x + s • h) t by fun_prop)
  have hg' : ContDiffOn ℝ (k + 1) g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, ← Nat.cast_succ]
    exact fun t ht => (hg t ht).contDiffWithinAt
  obtain ⟨c, hc, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := k) zero_ne_one hg'
  rw [uIoo_of_lt zero_lt_one] at hc
  have hp : taylorWithinEval g k (uIcc 0 1) 0 1 = taylorPolynomial k f x h := by
    rw [taylor_within_apply, taylorPolynomial, uIcc_of_le zero_le_one]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := (Finset.mem_range.mp hj).le
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hd : ContDiffAt ℝ j g 0 := (hg 0 hz).of_le (by exact_mod_cast hj')
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hd hz]
    simp only [g, affineLine_iteratedDeriv _ U f hU hf x h 0 j hj' (hs 0 hz),
      zero_smul, add_zero, sub_zero, one_pow, mul_one]
  rw [hp, show g 1 = f (x+h) by simp [g], sub_zero, one_pow, mul_one] at he
  refine ⟨c, hc, he.trans ?_⟩
  rw [show iteratedDeriv (k+1) g c = _ from
    affineLine_iteratedDeriv _ U f hU hf x h c (k+1) le_rfl (hs c (Ioo_subset_Icc_self hc))]

theorem vector_lagrange_failure :
    let g := fun t : ℝ => (t^2, t^3)
    ContDiff ℝ 1 g ∧ g 1 - g 0 = (1, 1) ∧
      ¬ ∃ c ∈ Ioo (0 : ℝ) 1, g 1 - taylorPolynomial 0 g 0 1 =
        differentialDiagonal (higherDifferential 1 g c) 1 := by
  intro g
  have hi : g 1 - g 0 = (1, 1) := by ext <;> norm_num [g]
  refine ⟨by unfold g; fun_prop, hi, ?_⟩
  rintro ⟨c, _, he⟩
  have hd : HasDerivAt g (2*c, 3*c^2) c := by
    simpa [g] using ((hasDerivAt_id' c).pow 2).prodMk ((hasDerivAt_id' c).pow 3)
  have he' : differentialDiagonal (higherDifferential 1 g c) 1 = deriv g c :=
    iteratedFDeriv_one_apply (𝕜 := ℝ) (f := g) (x := c) (fun _ => 1)
  rw [show taylorPolynomial 0 g 0 1 = g 0 from D04.taylorPolynomial_zero g 0 1, hi, he', hd.deriv] at he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have hc : c = 1/2 := by linarith
  norm_num [hc] at h₂

end FourVolumeAnalysis.AN02

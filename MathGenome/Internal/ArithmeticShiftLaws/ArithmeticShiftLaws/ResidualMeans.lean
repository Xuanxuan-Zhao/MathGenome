import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidualMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterData
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws

noncomputable section

open ShiftLimits.FiniteFourierSpec (moment)
open EulerMeans (euler_mean exists_window truncatedMean)
open private sum_moebius_convolution from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterMeans

abbrev signedPhaseProduct := @ResidualMeansSpec.signedPhaseProduct
abbrev residualRows := @ResidualMeansSpec.residualRows

theorem signedPhaseProduct_eval : ResidualMeansSpec.signedPhaseProduct_evalStatement := by
  intro m g u n
  change (↑(((∏ i, g i ^ u i : CompletePhase) : ℕ → Circle) n) : ℂ) =
    ∏ i, (↑(g i n) : ℂ) ^ u i
  simp only [SubmonoidClass.coe_finsetProd, Subgroup.coe_zpow, Finset.prod_apply]
  calc
    _ = ∏ i : Fin m, ((g i n ^ u i : Circle) : ℂ) :=
      map_prod Circle.coeHom (fun i : Fin m => g i n ^ u i) Finset.univ
    _ = _ := by simp only [Circle.coe_zpow]

theorem eulerProduct_eq_primeValues : ResidualMeansSpec.eulerProduct_eq_primeValuesStatement := by
  intro N v s
  unfold EulerMeansSpec.eulerProduct
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hpow (k : ℕ) : v (p ^ k) = v p ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ p, v.map_mul (pow_pos hp'.pos k) hp'.pos, ih, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (v (p ^ k) : ℂ) * _ = _
  rw [hpow, Circle.coe_pow]

private theorem signedPrefix_eq_divisorMean {m : ℕ} (g : Fin m → CompletePhase)
    (N : ℕ) (u : Fin m → ℤ) :
    prefixAverage N (fun n => (signedPhaseProduct g u n : ℂ)) =
      CharacterMeansSpec.divisorMean (fun i n => g i n) u N := by
  have heval (n : ℕ) := signedPhaseProduct_eval g u n
  simp only [CoreSpec.prefixAverage, heval, CharacterMeansSpec.divisorMean]
  rw [sum_moebius_convolution]

private theorem signedPhaseProduct_single {m : ℕ} (g : Fin m → CompletePhase) (i : Fin m) :
    signedPhaseProduct g (Pi.single i 1) = g i := by
  unfold signedPhaseProduct ResidualMeansSpec.signedPhaseProduct
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem exists_commonResidualExtraction :
    ResidualMeansSpec.exists_commonResidualExtractionStatement := by
  intro I m N f a d hN _
  let g := residualRows f a d
  let C (j : ℕ) : Fin m → Circle := fun i => characterCentreRotation (d i).limitPhase (N j)
  let L (j : ℕ) := CharacterMeansSpec.oneSiteLaw (fun i n => g j i n) (N j) (N j).property
  obtain ⟨⟨c, ν⟩, σ, hσ, hlimit⟩ := CompactSpace.tendsto_subseq (fun j => (C j, L j))
  have hν : ShiftLimits.ProcessSpec.WeakConverges atTop (L ∘ σ) ν :=
    (continuous_snd.tendsto (c, ν)).comp hlimit
  have hcut : IsCutoffSequence (fun j => (N (σ j) : ℕ)) :=
    ⟨fun j => (N (σ j)).property, hN.comp hσ.tendsto_atTop⟩
  have hm := (CharacterMeans.weakConverges_iff_divisorMeans
    (fun j i n => g (σ j) i n) (fun j => (N (σ j) : ℕ)) hcut ν).mp hν
  refine ⟨σ, c, ν, hσ, fun i => tendsto_pi_nhds.mp ((continuous_fst.tendsto (c, ν)).comp hlimit) i, hν, ?_, hm⟩
  intro i
  have hi := hm (Pi.single i 1)
  simp_rw [← signedPrefix_eq_divisorMean, signedPhaseProduct_single] at hi
  simpa only [CharacterDataSpec.HasResidualMeanLimit, CharacterDataSpec.residualMean,
    g, ResidualMeansSpec.residualRows, CharacterDataSpec.residualPhase,
    CharacterDataSpec.comparisonQuotient, CharacterDataSpec.comparisonPhase,
    Function.comp_apply] using hi

theorem residualEulerAccuracy : ResidualMeansSpec.residualEulerAccuracyStatement := by
  intro m N g hN ν hν ε hε
  obtain ⟨A, hA, hEuler⟩ := euler_mean
  let δ := min (1 / 8 : ℝ) (ε / (4 * (A + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ' : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hs : A * δ ≤ ε / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (A + 1))).mp
      (min_le_right (1 / 8 : ℝ) (ε / (4 * (A + 1))))
    nlinarith
  obtain ⟨w, hw⟩ := exists_window δ hδ hδ'
  obtain ⟨B, _, hB⟩ := hEuler w
  have hcast : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.2
  have hlog : Tendsto (fun j => Real.log (2 * (N j : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hcast.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have herr : Tendsto (fun j => A * (N j : ℝ)⁻¹ + B / Real.log (2 * (N j : ℝ)))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp hcast).const_mul A).add
        ((tendsto_inv_atTop_zero.comp hlog).const_mul B)
  have hsmall := herr.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  refine ⟨δ, w, hδ, hδ', hw, fun u => ?_⟩
  let v (j : ℕ) := signedPhaseProduct (g j) u
  have hv (j : ℕ) : IsMultiplicative (fun n => v j n) :=
    ⟨(v j).one_apply, fun _ _ ha hb _ => (v j).map_mul ha hb⟩
  have hm := (CharacterMeans.weakConverges_iff_divisorMeans
    (fun j i n => g j i n) N hN ν).mp hν u
  simp_rw [← signedPrefix_eq_divisorMean] at hm
  have hclose := (Metric.tendsto_nhds.mp hm) (ε / 2) (by positivity)
  filter_upwards [hsmall, hclose] with j hj hj'
  change ‖truncatedMean (N j) (fun n => v j n) w - moment ν u‖ < ε
  rw [dist_eq_norm] at hj'
  have hbound := hB δ hδ hδ' hw (N j) (fun n => v j n) (hN.1 j) (hv j)
  calc
    _ ≤ ‖truncatedMean (N j) (fun n => v j n) w -
          prefixAverage (N j) (fun n => (v j n : ℂ))‖ +
        ‖prefixAverage (N j) (fun n => (v j n : ℂ)) - moment ν u‖ :=
      by
        simpa only [dist_eq_norm] using
          dist_triangle (truncatedMean (N j) (fun n => v j n) w)
            (prefixAverage (N j) (fun n => (v j n : ℂ))) (moment ν u)
    _ < ε := by
      rw [norm_sub_rev (truncatedMean _ _ _)]
      rw [mul_add] at hbound
      linarith

end

end ArithmeticShiftLaws

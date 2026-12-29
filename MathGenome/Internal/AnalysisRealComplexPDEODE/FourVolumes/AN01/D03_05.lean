import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.GeometricSquare
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbsoluteSums

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

private noncomputable def oddTerms (n : ℕ) : ℝ := (-1 : ℝ)^n * (2 * (n : ℝ) + 1)

private theorem oddTerms_abel : RealAbelHasSum oddTerms 0 := by
  refine ⟨fun r => (1 - r) / (1 + r)^2, ?_, ?_⟩
  · intro r hr hr'
    have h : |-r| < 1 := by rwa [abs_neg, abs_of_pos hr]
    obtain ⟨s, a⟩ := realGeometricSquare (-r) h
    obtain ⟨t, b⟩ := realGeometricSeries (-r) h
    have hs := (realSeriesHasSum_iff_hasSum_of_absolute _ _ a).mp s
    have ht := (realSeriesHasSum_iff_hasSum_of_absolute _ _ b).mp t
    apply real_series_hasSum_of_hasSum
    convert (hs.mul_left 2).sub ht using 1
    · funext n
      simp only [oddTerms, neg_eq_neg_one_mul r, mul_pow]
      ring
    · rw [sub_neg_eq_add]
      field_simp
      ring
  · have h : ContinuousAt (fun r : ℝ => (1 - r) / (1 + r)^2) 1 := by
      fun_prop (disch := norm_num)
    simpa using h.continuousWithinAt (s := Set.Iio 1) |>.tendsto

private theorem oddTerms_partial (n : ℕ) :
    realPartialSum oddTerms n = (-1 : ℝ)^n * (n + 1) := by
  rw [realPartialSum_eq]
  induction n with
  | zero => simp [oddTerms]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [oddTerms, Nat.cast_succ, pow_succ]
    ring

private theorem paired (m : ℕ) :
    ∑ k ∈ Finset.range (2*m+1), realPartialSum oddTerms k = (m : ℝ) + 1 := by
  induction m with
  | zero => simp [oddTerms_partial]
  | succ m ih =>
    rw [show 2*m.succ+1 = 2*m+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, oddTerms_partial, oddTerms_partial]
    simp only [pow_succ, pow_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    norm_num
    ring

private theorem evenTop : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
  tendsto_atTop_mono (fun m => by change m ≤ 2*m; omega) tendsto_id

private theorem oddTop : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_succ (2*m)) evenTop

private theorem evenLimit :
    Tendsto (fun m => realSeriesCesaroMean oddTerms (2*m)) atTop (𝓝 (1/2)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp evenTop
  have g := (tendsto_const_nhds (x := (1 : ℝ))).add h
  have g' := g.div_const 2
  rw [add_zero] at g'
  refine g'.congr' ?_
  filter_upwards with m
  simp only [Function.comp_apply, realSeriesCesaroMean_eq, paired]
  push_cast
  field_simp
  ring

private theorem oddLimit :
    Tendsto (fun m => realSeriesCesaroMean oddTerms (2*m+1)) atTop (𝓝 (-1/2)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards with m
  rw [realSeriesCesaroMean_eq, Finset.sum_range_succ, paired, oddTerms_partial,
    pow_succ, pow_mul]
  norm_num
  field_simp
  ring

theorem realAbelWithoutCesaro :
    let a := fun n : ℕ => (-1 : ℝ)^n * (2 * (n : ℝ) + 1)
    RealAbelHasSum a 0 ∧
    Tendsto (fun m => realSeriesCesaroMean a (2*m)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m => realSeriesCesaroMean a (2*m+1)) atTop (𝓝 (-1/2)) ∧
    ¬ RealSeriesCesaroConverges a := by
  refine ⟨oddTerms_abel, evenLimit, oddLimit, ?_⟩
  rintro ⟨S, h⟩
  have t := (realSeriesCesaroHasSum_iff oddTerms S).mp h
  have e := tendsto_nhds_unique evenLimit (t.comp evenTop)
  have o := tendsto_nhds_unique oddLimit (t.comp oddTop)
  have eq := e.trans o.symm
  norm_num at eq

theorem complexAbelWithoutCesaro :
    let a := fun n : ℕ => (-1 : ℂ)^n * (2 * (n : ℂ) + 1)
    ComplexAbelHasSum a 0 ∧
    Tendsto (fun m => complexSeriesCesaroMean a (2*m)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m => complexSeriesCesaroMean a (2*m+1)) atTop (𝓝 (-1/2)) ∧
    ¬ ComplexSeriesCesaroConverges a := by
  intro a
  have castMean (m : ℕ) :
      (realSeriesCesaroMean oddTerms m : ℂ) = complexSeriesCesaroMean a m := by
    simp [realSeriesCesaroMean_eq, complexSeriesCesaroMean_eq, realPartialSum_eq,
      complexPartialSum_eq, oddTerms, a]
  have he : Tendsto (fun m => complexSeriesCesaroMean a (2*m)) atTop (𝓝 (1/2)) := by
    simpa [castMean] using evenLimit.ofReal
  have ho : Tendsto (fun m => complexSeriesCesaroMean a (2*m+1)) atTop (𝓝 (-1/2)) := by
    simpa [castMean] using oddLimit.ofReal
  refine ⟨?_, he, ho, ?_⟩
  · obtain ⟨A, ha, hlim⟩ := oddTerms_abel
    refine ⟨fun r => (A r : ℂ), ?_, by simpa using hlim.ofReal⟩
    intro r hr hr'
    rw [complexSeriesHasSum_iff]
    have h := (realSeriesHasSum_iff _ _).mp (ha r hr hr')
    refine h.ofReal.congr' ?_
    filter_upwards with m
    simp [realPartialSum_eq, complexPartialSum_eq, oddTerms, a]
  · rintro ⟨S, h⟩
    have t := (complexSeriesCesaroHasSum_iff a S).mp h
    have eq := (tendsto_nhds_unique he (t.comp evenTop)).trans
      (tendsto_nhds_unique ho (t.comp oddTop)).symm
    norm_num at eq

end FourVolumes.AN01

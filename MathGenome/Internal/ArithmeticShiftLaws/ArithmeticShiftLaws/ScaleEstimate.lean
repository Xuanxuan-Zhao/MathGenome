import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleEstimate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EulerMeans
import Mathlib.LinearAlgebra.Pi

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalTests
namespace ArithmeticShiftLaws.ScaleEstimate

open CoreSpec ScaleDataSpec EulerMeansSpec ScaleEstimateSpec Filter
open scoped Topology

noncomputable section

private def clipTest : C(OnePoint ℂ, ℂ) where
  toFun z := z.elim 1 (fun x : ℂ => (scaleClip ‖x‖ : ℂ))
  continuous_toFun := by
    rw [OnePoint.continuous_iff]
    constructor
    · apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_coclosedCompact_of_isClosed
        Metric.isClosed_closedBall] with x hx
      have h : 1 ≤ ‖x‖ := le_of_lt (by
        simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hx)
      simp [scaleClip, min_eq_left h]
    · change Continuous (fun x : ℂ => ((min 1 ‖x‖ : ℝ) : ℂ))
      fun_prop

private theorem clipTest_coe (x : ℂ) : clipTest (x : OnePoint ℂ) = (scaleClip ‖x‖ : ℂ) := rfl

private theorem uniformEulerError {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, ∃ w : ℝ → ℝ, ∃ N₀ : ℕ,
      0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧ 0 < N₀ ∧
        ∀ N ≥ N₀, ∀ v : Phase, IsMultiplicative v →
          ‖CoreSpec.prefixAverage N (fun n => (v n : ℂ)) - truncatedMean N v w‖ ≤ η := by
  obtain ⟨a, ha, hEuler⟩ := EulerMeans.euler_mean
  let δ := min (1 / 8 : ℝ) (η / (2 * (a + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ' : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have haδ : a * δ < η := by
    have h₁ := mul_le_mul_of_nonneg_left
      (min_le_right (1 / 8 : ℝ) (η / (2 * (a + 1)))) ha
    have h₂ : a * (η / (2 * (a + 1))) < η := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    exact h₁.trans_lt h₂
  obtain ⟨w, hw⟩ := EulerMeans.exists_window δ hδ hδ'
  obtain ⟨b, _, hb⟩ := hEuler w
  have hNat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hNat.const_mul_atTop (by norm_num))
  have hlim : Tendsto (fun N : ℕ => a * (δ + (N : ℝ)⁻¹) +
      b / Real.log (2 * (N : ℝ))) atTop (𝓝 (a * δ)) := by
    simpa using ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hNat)).const_mul a).add
      (tendsto_const_nhds.div_atTop (a := b) hLog)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds haδ))
  refine ⟨δ, w, max N₁ 1, hδ, hδ', hw, by positivity, ?_⟩
  intro N hN v hv
  have hpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hN)
  exact (hb δ hδ hδ' hw N v hpos hv).trans
    (le_of_lt (hN₁ N ((le_max_left N₁ 1).trans hN)))

private theorem componentApproximation.{u}
    (hUniform : LocalTestsSpec.uniformLocalTestsStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} [FiniteDimensional ℂ W] {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (j : Fin m)
    (D : LocalFactorDecomposition W) (l : Fin D.count) (he : e j = D.idempotent l)
    (G : ℕ → W) (hG : IsMultiplicative G) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ (L : A →ₗ[ℂ] ℂ) (i : Fin B.count),
      ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
        (∀ t, ‖c t‖ ≤ (M : ℝ)) ∧ (∀ t, IsMultiplicative (v t)) ∧
          CoreSpec.prefixAverage N (fun n => ‖(scaleClip ‖scaleComponent B e G L i j n‖ : ℂ) -
            ∑ t, c t * (v t n : ℂ)‖) < ε := by
  let F := (D.factor l).Carrier
  let π := D.project l
  let ι : F →ₗ[ℂ] W :=
    D.equiv.symm.toLinearMap.comp (LinearMap.single ℂ (fun j => (D.factor j).Carrier) l)
  have hι (x : W) : ι (π x) = D.idempotent l * x := D.include_project l x
  have : FiniteDimensional ℂ F := FiniteDimensional.of_surjective π.toLinearMap (by
    intro y
    refine ⟨ι y, ?_⟩
    change D.equiv (D.equiv.symm (Pi.single l y)) l = y
    rw [D.equiv.apply_symm_apply, Pi.single_eq_same])
  have hproj : IsMultiplicative (π ∘ G) :=
    ⟨by simp [hG.1], fun p q hp hq hpq => by
      simp [hG.2 p q hp hq hpq]⟩
  have hnil : (RingHom.ker (D.factor l).scalar.toRingHom) ^ D.exponent = ⊥ := by
    rw [← (D.factor l).ideal_eq_ker]
    exact D.ideal_pow_eq_bot l
  obtain ⟨M, N₀, hN₀, happ⟩ :=
    hUniform (D.factor l).scalar D.exponent D.exponent_pos hnil (π ∘ G) hproj clipTest ε hε
  refine ⟨M, N₀, hN₀, fun N hN L i => ?_⟩
  let L₀ := L.comp ((LinearMap.mulLeft ℂ (V (B.label i))).comp (W.val.toLinearMap.comp ι))
  have hcomponent (n : ℕ) : L₀ ((π ∘ G) n) = scaleComponent B e G L i j n := by
    change L (V (B.label i) * ((ι (π (G n)) : W) : A)) = _
    rw [hι]
    simp [scaleComponent, he, mul_assoc]
  obtain ⟨c, v, hc, hv, h⟩ := happ N hN L₀
  refine ⟨c, v, hc, hv, ?_⟩
  simpa only [hcomponent, clipTest_coe] using h

private theorem weightedEulerError {M N : ℕ} {w : ℝ → ℝ} {η : ℝ}
    (c : Fin M → ℂ) (v : Fin M → Phase) (hc : ∀ t, ‖c t‖ ≤ (M : ℝ))
    (hv : ∀ t, ‖CoreSpec.prefixAverage N (fun n => (v t n : ℂ)) - truncatedMean N (v t) w‖ ≤ η) :
    ‖(∑ t, c t * truncatedMean N (v t) w) -
        ∑ t, c t * CoreSpec.prefixAverage N (fun n => (v t n : ℂ))‖ ≤ (M : ℝ) ^ 2 * η := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : Fin M, (M : ℝ) * η := Finset.sum_le_sum fun t _ => by
      rw [norm_mul, norm_sub_rev]
      exact mul_le_mul (hc t) (hv t) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

private theorem phaseAverageError {M N : ℕ} (g : ℕ → ℝ)
    (c : Fin M → ℂ) (v : Fin M → Phase) :
    ‖(∑ t, c t * CoreSpec.prefixAverage N (fun n => (v t n : ℂ))) - ((CoreSpec.prefixAverage N g : ℝ) : ℂ)‖ ≤
      CoreSpec.prefixAverage N (fun n => ‖(g n : ℂ) - ∑ t, c t * (v t n : ℂ)‖) := by
  unfold CoreSpec.prefixAverage
  rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← sub_div, norm_div, Complex.norm_natCast]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans_eq (by simp_rw [norm_sub_rev]))
    (Nat.cast_nonneg _)

private theorem supremumError {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f g : ι → ℝ} {ε : ℝ} (h : ∀ i ∈ S, |f i - g i| ≤ ε) :
    |S.sup' hS f - S.sup' hS g| ≤ ε := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨Finset.sup'_le _ _ fun i hi =>
    (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i hi)).1).trans
      (add_le_add_right (Finset.le_sup' g hi) _),
    Finset.sup'_le _ _ fun i hi =>
    (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i hi)).2).trans
      (add_le_add_right (Finset.le_sup' f hi) _)⟩

/-- The label-based estimate using the uniform approximation theorem as a premise. -/
theorem scaleEstimate_conditional.{u} (hUniform : LocalTestsSpec.uniformLocalTestsStatement.{u}) :
    scaleEstimateStatement.{u} := by
  classical
  intro A _ _ V Q W _ m B e he labels k _
  let G : ℕ → W := PrimePartsSpec.primePowerProduct ∅ labels
  have hG : IsMultiplicative G := (primePowerProduct_spec ∅ labels).1
  let ε : ℝ := ((2 : ℝ) ^ k)⁻¹ / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  choose D l hidempotent using he
  have hlocal (j : Fin m) := componentApproximation hUniform B e j (D j) (l j)
    (hidempotent j) G hG hε
  choose M N₁ hN₁ happrox using hlocal
  let C : ℕ := Finset.univ.sup M
  have hC (j : Fin m) : M j ≤ C := Finset.le_sup (f := M) (Finset.mem_univ j)
  let η := ε / ((C : ℝ) ^ 2 + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, w, N₂, hδ, hδ', hw, hN₂, hEuler⟩ := uniformEulerError hη
  let N₀ := max N₂ (Finset.univ.sup N₁)
  refine ⟨M, δ, w, N₀, hδ, hδ', hw, hN₂.trans_le (le_max_left ..), ?_⟩
  intro N hN L
  have hN₂' : N₂ ≤ N := (le_max_left .. : N₂ ≤ N₀).trans hN
  have hap (i : Fin B.count) (j : Fin m) :=
    happrox j N ((Finset.le_sup (f := N₁) (Finset.mem_univ j)).trans
      ((le_max_right .. : Finset.univ.sup N₁ ≤ N₀).trans hN)) L i
  choose c v hc hv hphase using hap
  refine ⟨c, v, hc, hv, ?_⟩
  intro G' hG' hlabels
  have hG_eq (n : ℕ) (hn : 0 < n) : G' n = G n :=
    primePowerProduct_unique ∅ labels G' hG'.1
      (fun p q hp hq _ _ hpq => hG'.2 p q hp hq hpq)
      (fun p a hp _ ha => hlabels p a hp ha) n hn (by simp [CoreSpec.Avoids])
  unfold eulerScale clippedScale
  apply supremumError
  intro ij _
  rcases ij with _ | ⟨i, j⟩
  · simpa using (show 0 ≤ ((2 : ℝ) ^ k)⁻¹ / 4 by positivity)
  change |(∑ t, c i j t * truncatedMean N (v i j t) w).re - scaleMean B e G' N L i j| ≤ _
  have hm : scaleMean B e G' N L i j = scaleMean B e G N L i j := by
    unfold scaleMean CoreSpec.prefixAverage
    congr 1
    exact Finset.sum_congr rfl (fun n hn => by
      simp only [scaleComponent, hG_eq n ((Finset.mem_Icc.mp hn).1)])
  rw [hm]
  let a := ∑ t, c i j t * truncatedMean N (v i j t) w
  let b := ∑ t, c i j t * CoreSpec.prefixAverage N (fun n => (v i j t n : ℂ))
  let x := scaleMean B e G N L i j
  change |a.re - x| ≤ _
  have h₁ : ‖a - b‖ ≤ ε := by
    refine (weightedEulerError (c i j) (v i j) (hc i j)
      (fun t => hEuler N hN₂' (v i j t) (hv i j t))).trans ?_
    have hpow : (M j : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC j) _
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h₂ : ‖b - (x : ℂ)‖ ≤ ε :=
    (phaseAverageError (fun n => scaleClip ‖scaleComponent B e G L i j n‖)
      (c i j) (v i j)).trans (hphase i j).le
  calc
    |a.re - x| ≤ ‖a - (x : ℂ)‖ := by simpa using Complex.abs_re_le_norm (a - (x : ℂ))
    _ ≤ ‖a - b‖ + ‖b - (x : ℂ)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - (x : ℂ))
    _ ≤ ε + ε := add_le_add h₁ h₂
    _ = _ := by dsimp [ε]; ring

end

end ArithmeticShiftLaws.ScaleEstimate

universe v8_closure_54ba6c7c7603bac6_u0
theorem _root_.«ArithmeticShiftLaws».«ScaleEstimate».«scaleEstimate» : _root_.«ArithmeticShiftLaws».«ScaleEstimateSpec».«scaleEstimateStatement».{v8_closure_54ba6c7c7603bac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«ScaleEstimate».«scaleEstimate_conditional».{v8_closure_54ba6c7c7603bac6_u0} (@_root_.«ArithmeticShiftLaws».«LocalTests».«uniformLocalTests».{v8_closure_54ba6c7c7603bac6_u0})

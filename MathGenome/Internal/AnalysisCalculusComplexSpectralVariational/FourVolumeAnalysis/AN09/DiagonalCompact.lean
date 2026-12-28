import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01

noncomputable section
namespace FourVolumeAnalysis.AN09
open Filter ExpandedFA.CompactSpectral.SingularApproximation
local notation "H" => lp (fun _ : ℕ => ℂ) 2

private lemma scaledBound (x y : H) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i, ‖y i‖ ≤ C * ‖x i‖) : ‖y‖ ≤ C * ‖x‖ := by
  have e : ‖(C : ℂ) • x‖ = C * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  rw [← e]
  apply lp.norm_mono (by norm_num)
  intro i
  simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hc] using h i

theorem diagonal_exists : Specs.diagonal_exists := by
  rintro a ⟨C, h⟩
  have hc := (norm_nonneg _).trans (h 0)
  have bound (x : H) (i : ℕ) : ‖a i * x i‖ ≤ C * ‖x i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨fun i => a i * x i, by
        apply (lp.memℓp ((C : ℂ) • x)).mono'
        intro i
        simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc] using bound x i⟩
      map_add' := by
        intro x y
        exact lp.ext (funext fun i => mul_add (a i) (x i) (y i))
      map_smul' := by
        intro c x
        exact lp.ext (funext fun i => mul_left_comm (a i) c (x i)) }
  exact ⟨L.mkContinuous C (fun x => scaledBound x (L x) C hc (bound x)), fun _ _ => rfl⟩

private def extendFin (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] H where
  toFun u := ⟨fun i => if h : i < n then u ⟨i,h⟩ else 0, by
    apply Memℓp.of_exponent_ge (q := 0) _ (by simp)
    apply memℓp_zero
    apply (Set.finite_Iio n).subset
    intro i hi
    by_contra hn
    exact hi (dite_eq_right hn)⟩
  map_add' u v := by
    apply lp.ext
    funext i
    simp only [lp.coeFn_add, Pi.add_apply]
    split <;> simp
  map_smul' c u := by
    apply lp.ext
    funext i
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
    split <;> simp

private lemma extendFin_apply (n : ℕ) (u : Fin n → ℂ) (i : ℕ) :
    extendFin n u i = if h : i < n then u ⟨i,h⟩ else 0 := rfl

private def restrictFin (n : ℕ) : H →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i => lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (i : ℕ))

private def cut (D : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (extendFin n).toContinuousLinearMap.comp ((restrictFin n).comp D)

private lemma cut_apply (D : H →L[ℂ] H) (n : ℕ) (x : H) (i : ℕ) :
    cut D n x i = if i < n then D x i else 0 := by
  change extendFin n (restrictFin n (D x)) i = _
  rw [extendFin_apply]
  split <;> rfl

private lemma cut_rank (D : H →L[ℂ] H) (n : ℕ) :
    (cut D n).toLinearMap.rank < ((n+1 : ℕ) : Cardinal) := by
  refine (LinearMap.rank_comp_le_left ((restrictFin n).comp D).toLinearMap
    (extendFin n)).trans_lt ((LinearMap.rank_le_domain _).trans_lt ?_)
  rw [rank_fin_fun]
  exact_mod_cast Nat.lt_succ_self n

private lemma cut_error (a : ℕ → ℂ) (D : H →L[ℂ] H)
    (hd : ∀ x i, D x i = a i * x i) (n : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (ht : ∀ i ≥ n, ‖a i‖ ≤ C) : ‖D - cut D n‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply scaledBound x _ C hc
  intro i
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, cut_apply]
  split
  · rw [sub_self, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  · rename_i hi
    rw [sub_zero, hd, norm_mul]
    exact mul_le_mul_of_nonneg_right (ht i (le_of_not_gt hi)) (norm_nonneg _)

theorem diagonal_compact : Specs.diagonal_compact := by
  intro a D hd ha
  have ht : Tendsto (cut D) atTop (nhds D) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ha (ε/2) (half_pos he))
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply cut_error a D hd n _ (half_pos he).le
    intro i hi
    simpa using (hN i (hn.trans hi)).le
  apply isCompactOperator_of_tendsto ht
  exact Eventually.of_forall fun n =>
    (isCompactOperator_of_locallyCompactSpace_rng (extendFin n).toContinuousLinearMap).comp_clm
      ((restrictFin n).comp D)

-- A rank ≤ n test misses some nonzero combination of the first n+1 coordinate vectors.
private lemma missedVector (n : ℕ) (F : H →L[ℂ] H)
    (hr : F.toLinearMap.rank < ((n+1 : ℕ) : Cardinal)) :
    ∃ x : H, x ≠ 0 ∧ F x = 0 ∧ ∀ i > n, x i = 0 := by
  let L := F.toLinearMap.rangeRestrict.comp (extendFin (n+1))
  have hn : ¬ Function.Injective L := by
    intro hin
    have h := LinearMap.rank_le_of_injective L hin
    rw [rank_fin_fun] at h
    exact hr.not_ge h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨u, hu, hne⟩ := hn
  refine ⟨extendFin (n+1) u, ?_, congrArg Subtype.val hu, ?_⟩
  · intro he
    apply hne
    funext i
    have hi := congrArg (fun x : H => x i.val) he
    simpa [extendFin_apply, i.isLt] using hi
  · intro i hi
    rw [extendFin_apply, dite_eq_right (Nat.not_lt.mpr hi)]

theorem diagonal_singularSeq : Specs.diagonal_singularSeq := by
  intro a D hd hp hm ht
  have hc := diagonal_compact (fun i => (a i : ℂ)) D hd
    (by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ht)
  funext n
  rw [singularSeq_best D hc n]
  apply le_antisymm
  · apply (approximationNumber_le_error ℂ H H D (cut D n) _ (cut_rank D n)).trans
    apply cut_error (fun i => (a i : ℂ)) D hd n _ (hp n)
    intro i hi
    rw [Complex.norm_real, Real.norm_of_nonneg (hp i)]
    exact hm hi
  · apply le_approximationNumber ℂ H H D (n+1) (Nat.succ_pos n)
    intro F hr
    obtain ⟨x, hx, hf, hs⟩ := missedVector n F hr
    have hlow : a n * ‖x‖ ≤ ‖D x‖ := by
      have e : ‖(a n : ℂ) • x‖ = a n * ‖x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp n)]
      rw [← e]
      apply lp.norm_mono (by norm_num)
      intro i
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, hd, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp n),
        Real.norm_of_nonneg (hp i)]
      rcases le_or_gt i n with hi|hi
      · exact mul_le_mul_of_nonneg_right (hm hi) (norm_nonneg _)
      · simp [hs i hi]
    have hu := (D - F).le_opNorm x
    rw [sub_apply, hf, sub_zero] at hu
    exact le_of_mul_le_mul_right (hlow.trans hu) (norm_pos_iff.mpr hx)

end FourVolumeAnalysis.AN09

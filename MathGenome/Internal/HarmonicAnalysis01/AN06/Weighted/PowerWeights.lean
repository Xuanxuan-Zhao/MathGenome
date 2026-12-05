import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace AN06.Weighted

open AN06.Geometry

private abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The Euclidean power weight, with a specified value at the origin. -/
noncomputable def powerWeight (b atOrigin : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = 0 then atOrigin else ‖x‖ ^ b

private theorem integrableOn_ball_norm_rpow_iff (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (b : ℝ) :
    IntegrableOn (fun x : Point d => ‖x‖ ^ b) (ball 0 r) ↔ -(d : ℝ) < b := by
  have : Nontrivial (Point d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
  rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => t ^ b)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  have he : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hfun : EqOn (fun t : ℝ => t ^ (d - 1 : ℕ) * t ^ b)
      (fun t : ℝ => t ^ ((d : ℝ) - 1 + b)) (Ioo 0 r) := by
    intro t ht
    dsimp
    rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, he]
  rw [integrableOn_congr_fun hfun measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

private theorem locallyIntegrable_norm_rpow_iff (hd : 0 < d) (b : ℝ) :
    LocallyIntegrable (fun x : Point d => ‖x‖ ^ b) volume ↔ -(d : ℝ) < b := by
  constructor
  · intro h
    apply (integrableOn_ball_norm_rpow_iff hd zero_lt_one b).mp
    exact (h.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · intro hb
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_lt
    exact ((integrableOn_ball_norm_rpow_iff hd hR b).mpr hb).mono_set
      (fun x hx => mem_ball_zero_iff.mpr (hKR x hx))

private theorem ae_ne_origin (hd : 0 < d) : ∀ᵐ x : Point d ∂volume, x ≠ 0 := by
  have : Nontrivial (Point d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
  exact Measure.ae_ne volume 0

private theorem powerWeight_ae_eq (hd : 0 < d) (b atOrigin : ℝ) :
    (powerWeight (d := d) b atOrigin) =ᵐ[volume] (fun x => ‖x‖ ^ b) :=
  (ae_ne_origin hd).mono fun _ hx => ite_eq_right hx

private theorem dualWeight_powerWeight_ae_eq (hd : 0 < d) (p b atOrigin : ℝ) :
    dualWeight p (powerWeight (d := d) b atOrigin) =ᵐ[volume]
      (fun x => ‖x‖ ^ (-(b / (p - 1)))) := by
  refine (powerWeight_ae_eq hd b atOrigin).mono fun x hx => ?_
  change (powerWeight b atOrigin x) ^ (-(1 / (p - 1))) = _
  rw [hx, ← Real.rpow_mul (norm_nonneg x)]
  congr 1
  ring

private theorem weightAverage_congr_ae {w v : Point d → ℝ} (h : w =ᵐ[volume] v)
    (Q : Cube d) : weightAverage w Q = weightAverage v Q := by
  unfold weightAverage
  rw [lintegral_congr_ae ((ae_restrict_of_ae h).mono fun x hx => congrArg ENNReal.ofReal hx)]

private theorem norm_sub_center_le (Q : Cube d) {x : Point d} (hx : x ∈ cubeSet Q) :
    ‖x - Q.1‖ ≤ Real.sqrt d * (Q.2 : ℝ) := by
  have hℓ : 0 < (Q.2 : ℝ) := Q.2.property
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    (∑ i, ‖(x - Q.1) i‖ ^ 2) ≤ ∑ _ : Fin d, (Q.2 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2 := hx i
      have : ‖(x - Q.1) i‖ ≤ (Q.2 : ℝ) := by
        change |x i - Q.1 i| ≤ (Q.2 : ℝ)
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) hℓ.le).mpr this
    _ = _ := by simp [nsmul_eq_mul]

private theorem weightAverage_le_const {w : Point d → ℝ} (Q : Cube d) (C : ℝ)
    (h : ∀ x ∈ cubeSet Q, w x ≤ C) : weightAverage w Q ≤ ENNReal.ofReal C := by
  have hv₀ : volume (cubeSet Q) ≠ 0 := by
    rw [volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'
  have hv₁ : volume (cubeSet Q) ≠ ⊤ := (isCompact_cubeSet Q).measure_lt_top.ne
  rw [weightAverage, ENNReal.div_le_iff_le_mul (Or.inl hv₀) (Or.inl hv₁)]
  calc
    (∫⁻ x in cubeSet Q, ENNReal.ofReal (w x)) ≤ ∫⁻ _ in cubeSet Q, ENNReal.ofReal C :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_cubeSet Q)).mono
        fun x hx => ENNReal.ofReal_le_ofReal (h x hx))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

private theorem weightAverage_norm_rpow_le_far (hd : 0 < d) (Q : Cube d) (b : ℝ)
    (hfar : 2 * (Real.sqrt d * (Q.2 : ℝ)) ≤ ‖Q.1‖) :
    weightAverage (fun x => ‖x‖ ^ b) Q ≤ ENNReal.ofReal ((2 : ℝ) ^ |b| * ‖Q.1‖ ^ b) := by
  have hℓ : 0 < (Q.2 : ℝ) := Q.2.property
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : 0 < ‖Q.1‖ := lt_of_lt_of_le (by positivity) hfar
  apply weightAverage_le_const
  intro x hx
  have hdist := norm_sub_center_le Q hx
  have hlo : ‖Q.1‖ / 2 ≤ ‖x‖ := by
    linarith [norm_sub_norm_le Q.1 x, norm_sub_rev Q.1 x]
  have hhi : ‖x‖ ≤ 2 * ‖Q.1‖ := by
    linarith [norm_sub_norm_le x Q.1]
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb, ← Real.mul_rpow (by norm_num) hr.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hhi hb
  · have heq : (‖Q.1‖ / 2) ^ b = (2 : ℝ) ^ |b| * ‖Q.1‖ ^ b := by
      rw [abs_of_neg (lt_of_not_ge hb), Real.div_rpow hr.le (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm]
    exact (Real.rpow_le_rpow_of_nonpos (half_pos hr) hlo (le_of_not_ge hb)).trans_eq heq

private theorem integral_ball_norm_rpow_scale (r b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ x : Point d in ball 0 (ℓ * r), ‖x‖ ^ b) =
      ℓ ^ d * (ℓ ^ b * ∫ x : Point d in ball 0 r, ‖x‖ ^ b) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Point d))
    (fun x => ‖x‖ ^ b) (ball 0 r) hℓ
  rw [smul_ball hℓ.ne', smul_zero, Real.norm_of_nonneg hℓ.le, finrank_euclideanSpace_fin,
    smul_eq_mul] at h
  simp only [norm_smul, Real.norm_of_nonneg hℓ.le, Real.mul_rpow hℓ.le (norm_nonneg _),
    integral_const_mul] at h
  rw [← div_eq_inv_mul] at h
  rw [mul_comm (ℓ ^ d)]
  exact (div_eq_iff (pow_ne_zero _ hℓ.ne')).mp h.symm

private theorem weightAverage_norm_rpow_le_near (hd : 0 < d) (Q : Cube d) {b : ℝ}
    (hb : -(d : ℝ) < b) (hnear : ‖Q.1‖ < 2 * (Real.sqrt d * (Q.2 : ℝ))) :
    weightAverage (fun x => ‖x‖ ^ b) Q ≤
      ENNReal.ofReal ((∫ x : Point d in ball 0 (3 * Real.sqrt d), ‖x‖ ^ b) * (Q.2 : ℝ) ^ b) := by
  have hℓ : 0 < (Q.2 : ℝ) := Q.2.property
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let r : ℝ := 3 * Real.sqrt d
  have hsub : cubeSet Q ⊆ ball 0 ((Q.2 : ℝ) * r) := by
    intro x hx
    have hdist := norm_sub_center_le Q hx
    apply mem_ball_zero_iff.mpr
    dsimp [r]
    nlinarith [norm_sub_norm_le x Q.1]
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hint := (integrableOn_ball_norm_rpow_iff hd (mul_pos hℓ hr) b).mpr hb
  have hnonneg (x : Point d) : 0 ≤ ‖x‖ ^ b := Real.rpow_nonneg (norm_nonneg _) _
  rw [weightAverage, ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
    (Filter.Eventually.of_forall hnonneg), volume_cubeSet, ← ENNReal.ofReal_pow hℓ.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hℓ d)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hℓ d)]
  calc
    (∫ x in cubeSet Q, ‖x‖ ^ b) ≤ ∫ x : Point d in ball 0 ((Q.2 : ℝ) * r), ‖x‖ ^ b :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hsub)
    _ = _ := by rw [integral_ball_norm_rpow_scale r b hℓ]; dsimp [r]; ring

private theorem weightAverage_product_le {q b A B r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (u v : ℝ≥0∞)
    (hu : u ≤ ENNReal.ofReal (A * r ^ b)) (hv : v ≤ ENNReal.ofReal (B * r ^ (-(b / q)))) :
    u * v ^ q ≤ ENNReal.ofReal (A * B ^ q) := by
  refine (mul_le_mul' hu (ENNReal.rpow_le_rpow hv hq.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow hB (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show -(b / q) * q = -b by field_simp]
  calc
    A * r ^ b * (B ^ q * r ^ (-b)) = (A * B ^ q) * (r ^ b * r ^ (-b)) := by ring
    _ = _ := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]

/-- A Euclidean power weight is in `A_p` exactly when its exponent lies strictly between
`-d` and `d (p - 1)`, for every choice of its value at the origin. -/
theorem isAp_powerWeight_iff (hd : 0 < d) {p : ℝ} (hp : 1 < p) (b atOrigin : ℝ) :
    IsAp p (powerWeight (d := d) b atOrigin) ↔
      -(d : ℝ) < b ∧ b < (d : ℝ) * (p - 1) := by
  have hq : 0 < p - 1 := sub_pos.mpr hp
  have hweight := powerWeight_ae_eq (d := d) hd b atOrigin
  have hdual := dualWeight_powerWeight_ae_eq (d := d) hd p b atOrigin
  have hdual_range : -(d : ℝ) < -(b / (p - 1)) ↔ b < (d : ℝ) * (p - 1) := by
    rw [neg_lt_neg_iff, div_lt_iff₀ hq]
  constructor
  · intro h
    refine ⟨(locallyIntegrable_norm_rpow_iff hd b).mp (h.2.1.2.1.congr hweight), ?_⟩
    have hσ := (h.isWeight_dualWeight hp).2.1.congr hdual
    exact hdual_range.mp ((locallyIntegrable_norm_rpow_iff hd (-(b / (p - 1)))).mp hσ)
  · rintro ⟨hb, hbp⟩
    have hσ := hdual_range.mpr hbp
    refine ⟨hp.le, ⟨hd, ((locallyIntegrable_norm_rpow_iff hd b).mpr hb).congr hweight.symm, ?_⟩, ?_⟩
    · filter_upwards [ae_ne_origin (d := d) hd, hweight] with x hx heq
      rw [heq]
      exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    · let σ := -(b / (p - 1))
      let N (s : ℝ) := ∫ x : Point d in ball 0 (3 * Real.sqrt d), ‖x‖ ^ s
      have hN (s : ℝ) : 0 ≤ N s := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) s
      let Cfar := ENNReal.ofReal ((2 : ℝ) ^ |b| * ((2 : ℝ) ^ |σ|) ^ (p - 1))
      let Cnear := ENNReal.ofReal (N b * N σ ^ (p - 1))
      have hC : apCharacteristic p (powerWeight (d := d) b atOrigin) ≤ max Cfar Cnear := by
        rw [apCharacteristic, ite_eq_right hp.ne', iSup_le_iff]
        intro Q
        rw [weightAverage_congr_ae hweight Q, weightAverage_congr_ae hdual Q]
        have hℓ : 0 < (Q.2 : ℝ) := Q.2.property
        have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
        by_cases hfar : 2 * (Real.sqrt d * (Q.2 : ℝ)) ≤ ‖Q.1‖
        · have hr : 0 < ‖Q.1‖ := lt_of_lt_of_le (by positivity) hfar
          exact (weightAverage_product_le hq hr (by positivity) (by positivity) _ _
            (weightAverage_norm_rpow_le_far hd Q b hfar)
            (weightAverage_norm_rpow_le_far hd Q σ hfar)).trans (le_max_left _ _)
        · exact (weightAverage_product_le hq hℓ (hN b) (hN σ) _ _
            (weightAverage_norm_rpow_le_near hd Q hb (lt_of_not_ge hfar))
            (weightAverage_norm_rpow_le_near hd Q hσ (lt_of_not_ge hfar))).trans (le_max_right _ _)
      exact hC.trans_lt (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end AN06.Weighted

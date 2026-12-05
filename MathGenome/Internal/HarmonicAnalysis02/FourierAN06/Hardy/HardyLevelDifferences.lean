import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.HardyLevelDifferences
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import Batteries.Tactic.OpenPrivate

/-! Nested Whitney moment corrections and normalization of the successive
differences of the good parts in the real Hardy atomic decomposition. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff Topology BigOperators ComplexConjugate

namespace FourierAN06.Hardy.HardyLevelDifferences

open Specs.FourierAN06.Hardy.HardyLevelDifferences
open Specs.FourierAN06.Hardy.RealHardyDefinitions
open HardyLevelDecomposition Whitney
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

variable {d m N : ℕ}

open private tsum_volume_cubes from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition

private theorem threshold_power_sub (p : ℝ) (hp : 0 < p) (k : ℤ) (n : ℕ) :
    (ENNReal.ofReal (height (k - (n : ℤ)))) ^ p =
      (ENNReal.ofReal ((2 : ℝ) ^ (-p))) ^ n * (ENNReal.ofReal (height k)) ^ p := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hinv : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  rw [height, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
    ← inv_pow, ENNReal.ofReal_mul (zpow_nonneg htwo.le _), ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [ENNReal.ofReal_rpow_of_nonneg hinv hp.le, ← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    Real.inv_rpow htwo.le, ← Real.rpow_neg htwo.le, ENNReal.ofReal_pow (by positivity)]
  exact mul_comm ..

private theorem threshold_pointwise (p : ℝ) (hp : 0 < p) (u : ℝ≥0∞) :
    (∑' k : ℤ, if ENNReal.ofReal (height k) < u then (ENNReal.ofReal (height k)) ^ p
      else 0) ≤ (∑' n : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-p))) ^ n) * u ^ p := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let t := s.filter (fun k => ENNReal.ofReal (height k) < u)
  rw [← Finset.sum_filter]
  change (∑ k ∈ t, (ENNReal.ofReal (height k)) ^ p) ≤ _
  by_cases ht : t.Nonempty
  · let k₀ := t.max' ht
    let diff : ℤ → ℕ := fun k => (k₀ - k).toNat
    have hle (k : ℤ) (hk : k ∈ t) : k ≤ k₀ := Finset.le_max' _ _ hk
    have hcast (k : ℤ) (hk : k ∈ t) : ((diff k : ℕ) : ℤ) = k₀ - k :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hle k hk))
    have hdiff : Set.InjOn diff (↑t : Set ℤ) := by
      intro i hi j hj hij
      have he := congrArg (fun n : ℕ => (n : ℤ)) hij
      rw [hcast i hi, hcast j hj] at he
      omega
    have hmax : ENNReal.ofReal (height k₀) < u :=
      (Finset.mem_filter.mp (Finset.max'_mem t ht)).2
    let r := ENNReal.ofReal ((2 : ℝ) ^ (-p))
    calc
      _ ≤ ∑ k ∈ t, r ^ diff k * u ^ p := by
        refine Finset.sum_le_sum fun k hk => ?_
        have he : k₀ - (diff k : ℤ) = k := by rw [hcast k hk]; omega
        rw [← he, threshold_power_sub p hp, sub_eq_add_neg]
        rw [show (k₀ + -(diff k : ℤ)) = k by omega]
        exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hmax.le hp.le) bot_le
      _ = ∑ n ∈ t.image diff, r ^ n * u ^ p := by
        rw [Finset.sum_image hdiff]
      _ ≤ ∑' n : ℕ, r ^ n * u ^ p := ENNReal.sum_le_tsum _
      _ = _ := ENNReal.tsum_mul_right
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
    exact bot_le

theorem dyadic_level_mass_bound : DyadicLevelMassBound := by
  intro p hp
  let r := ENNReal.ofReal ((2 : ℝ) ^ (-p))
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp))
  refine ⟨∑' n : ℕ, r ^ n, ?_, (tsum_geometric_lt_top (r := r)).mpr hr, ?_⟩
  · exact zero_lt_one.trans_le (by simpa only [pow_zero] using (ENNReal.le_tsum (f := fun n : ℕ => r ^ n) 0))
  intro d N f
  let F : ℤ → Euclidean d → ℝ≥0∞ :=
    fun k => (level N f k).indicator (fun _ => (ENNReal.ofReal (height k)) ^ p)
  have hF (k : ℤ) : Measurable (F k) :=
    measurable_const.indicator (level_isOpen N f k).measurableSet
  have hI (k : ℤ) : ∫⁻ x, F k x ∂volume =
      (ENNReal.ofReal (height k)) ^ p * volume (level N f k) :=
    lintegral_indicator_const (level_isOpen N f k).measurableSet _
  simp_rw [← hI]
  rw [← lintegral_tsum (fun k => (hF k).aemeasurable), ← lintegral_const_mul'' _ (by
    exact ((FourierAN06.Hardy.RealHardyDefinitions.grandMaximal_measurable N f).pow_const p).aemeasurable)]
  apply lintegral_mono
  intro x
  have he (k : ℤ) : F k x =
      if ENNReal.ofReal (height k) < grandMaximal N f x then (ENNReal.ofReal (height k)) ^ p
      else 0 := by
    by_cases hx : x ∈ level N f k
    · have hx' : ENNReal.ofReal (height k) < grandMaximal N f x := hx
      simp [F, indicator_of_mem hx, hx']
    · have hx' : ¬ ENNReal.ofReal (height k) < grandMaximal N f x := hx
      simp [F, indicator_of_notMem hx, hx']
  simp_rw [he]
  exact threshold_pointwise p hp (grandMaximal N f x)


open private weight_complex_growth monomial_bound weightConstant weightConstant_pos
  weightDerivative_le_constant weightedMonomial weightedMonomial_apply
  polynomialConstant polynomialConstant_pos abs_weight_le scaledMonomial_conj
  unitMonomial polynomial_unitMonomial gramMap
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition

private theorem cubeSet_eq_closedDilate (Q : DyadicCube d) {L : ℝ} (hL : 0 < L) :
    AN06.Geometry.cubeSet (cubeCenter Q, ⟨L * Q.side, mul_pos hL (side_pos Q)⟩) =
      closedDilate Q L := by
  ext x
  change (∀ i, |x i - Q.center i| ≤ L * Q.side / 2) ↔
    dist (WithLp.ofLp x) Q.center ≤ L * Q.side / 2
  rw [dist_pi_le_iff (div_nonneg (mul_nonneg hL.le (side_pos Q).le) (by norm_num))]
  simp [Real.dist_eq]

private theorem closedDilate_volume (Q : DyadicCube d) {L : ℝ} (hL : 0 < L) :
    volume (closedDilate Q L) = ENNReal.ofReal (L * Q.side) ^ d := by
  rw [← cubeSet_eq_closedDilate Q hL, AN06.Geometry.volume_cubeSet]

private theorem closedDilate_compact (Q : DyadicCube d) {L : ℝ} (hL : 0 < L) :
    IsCompact (closedDilate Q L) := by
  rw [← cubeSet_eq_closedDilate Q hL]
  exact AN06.Geometry.isCompact_cubeSet _

private theorem star_subset_large (Q : DyadicCube d) {C : ℝ} (hC : 0 ≤ C) :
    star Q ⊆ closedDilate Q ((9 / 8) * (1 + 2 * C)) := by
  intro x hx
  change dist (WithLp.ofLp x) Q.center ≤ _ at hx ⊢
  refine hx.trans ?_
  nlinarith [mul_nonneg hC (side_pos Q).le]

private theorem star_subset_large_of_meeting {R Q : DyadicCube d} {C : ℝ}
    (h : (star R ∩ star Q).Nonempty) (hs : R.side ≤ C * Q.side) :
    star R ⊆ closedDilate Q ((9 / 8) * (1 + 2 * C)) := by
  obtain ⟨y, hyR, hyQ⟩ := h
  intro x hx
  change dist (WithLp.ofLp x) R.center ≤ (9 / 8) * R.side / 2 at hx
  change dist (WithLp.ofLp y) R.center ≤ (9 / 8) * R.side / 2 at hyR
  change dist (WithLp.ofLp y) Q.center ≤ (9 / 8) * Q.side / 2 at hyQ
  change dist (WithLp.ofLp x) Q.center ≤ (9 / 8) * (1 + 2 * C) * Q.side / 2
  have hd := dist_triangle (WithLp.ofLp x) R.center Q.center
  have hd' := dist_triangle R.center (WithLp.ofLp y) Q.center
  rw [dist_comm R.center (WithLp.ofLp y)] at hd'
  linarith

section LocalizedPieces

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  (W : LevelGeometry N f c C b A J)

private abbrev CubeAt (k : ℤ) := (W.partition k).cubes

private def cutoff {k : ℤ} (Q : CubeAt W k) (v : Schwartz d) : Schwartz d :=
  SchwartzMap.smulLeftCLM ℂ (fun x => ((W.partition k).weight Q x : ℂ)) v

private theorem cutoff_apply {k : ℤ} (Q : CubeAt W k) (v : Schwartz d) (x : Euclidean d) :
    cutoff W Q v x = ((W.partition k).weight Q x : ℂ) * v x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (weight_complex_growth ((W.estimates k).smooth Q) ((W.estimates k).support Q).1) v x

private theorem cutoff_support {k : ℤ} (Q : CubeAt W k) (v : Schwartz d) :
    tsupport (cutoff W Q v : Euclidean d → ℂ) ⊆ star Q.val := by
  have h : (cutoff W Q v : Euclidean d → ℂ) =
      (fun x => ((W.partition k).weight Q x : ℂ)) * v := funext (cutoff_apply W Q v)
  rw [h]
  exact tsupport_mul_subset_left.trans <|
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) _).trans
      ((W.estimates k).support Q).2

private theorem cutoff_eq_zero_off_star {k : ℤ} (Q : CubeAt W k) {x : Euclidean d}
    (hx : x ∉ star Q.val) : (W.partition k).weight Q x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (((W.estimates k).support Q).2 h))

private theorem bad_cutoff_zero (B : LevelPieces m W) (k : ℤ)
    (R : CubeAt W (k + 1)) (Q : CubeAt W k) (v : Schwartz d)
    (h : ¬ (star R.val ∩ star Q.val).Nonempty) : B.bad (k + 1) R (cutoff W Q v) = 0 := by
  apply B.supported
  intro x hx
  have hxQ : x ∉ Whitney.star Q.val :=
    fun hQ => h ⟨x, ((W.estimates (k + 1)).support R).2 hx, hQ⟩
  rw [cutoff_apply, cutoff_eq_zero_off_star W Q hxQ, Complex.ofReal_zero, zero_mul]
  rfl

private theorem coarse_weight_derivative_on_fine_scale (hA : ∀ n, 0 < A n)
    {k : ℤ} (Q : CubeAt W k) (R : CubeAt W (k + 1))
    (hQR : (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty)
    (j : ℕ) (hj : j ≤ N) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ j (fun x => ((W.partition k).weight Q x : ℂ)) x‖ ≤
      (weightConstant d N A * max 1 C ^ N) * (R.val.side ^ j)⁻¹ := by
  refine (weightDerivative_le_constant (W.estimates k) (fun n => (hA n).le) Q hj x).trans ?_
  have hs := (W.nested k (k + 1) (by omega)).side_le R Q hQR
  have hq : 0 < Q.val.side := side_pos _
  have hr : 0 < R.val.side := side_pos _
  have hs' : R.val.side ≤ max 1 C * Q.val.side :=
    hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hq.le)
  have hpw := pow_le_pow_left₀ hr.le hs' j
  rw [mul_pow] at hpw
  apply (le_mul_inv_iff₀ (pow_pos hr _)).2
  calc
    _ = weightConstant d N A * ((Q.val.side ^ j)⁻¹ * R.val.side ^ j) := by ring
    _ ≤ weightConstant d N A * (max 1 C ^ j) := by
      apply mul_le_mul_of_nonneg_left _ (weightConstant_pos (fun n => (hA n).le)).le
      exact (inv_mul_le_iff₀ (pow_pos hq _)).2 (by simpa [mul_comm] using hpw)
    _ ≤ weightConstant d N A * max 1 C ^ N := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) hj)
        (weightConstant_pos (fun n => (hA n).le)).le

private theorem weightedProjection_bound (hd : 0 < d) (hC : 0 < C) (hb : 0 < b)
    (hA : ∀ n, 0 < A n) (P : ℝ) (hP : 0 < P) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {f : Tempered d} {c : ℝ} {J : ℕ} (W : LevelGeometry N f c C b A J)
        (B : LevelPieces m W),
        (∀ k (Q : CubeAt W k) x, x ∈ star Q.val →
          ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) →
        ∃ correction : ∀ k, CubeAt W k → CubeAt W (k + 1) → Coefficients d m,
          (∀ k (Q : CubeAt W k) (R : CubeAt W (k + 1)),
            ¬ (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty → correction k Q R = 0) ∧
          (∀ k (Q : CubeAt W k) (R : CubeAt W (k + 1)) x, x ∈ Whitney.star R.val →
            ‖polynomial R.val (correction k Q R) x‖ ≤ M * height (k + 1)) ∧
          ∀ k (Q : CubeAt W k) (R : CubeAt W (k + 1)) (α : MultiIndex d m),
            (∫ x, ((W.partition (k + 1)).weight R x : ℂ) *
              polynomial R.val (correction k Q R) x * scaledMonomial R.val α x ∂volume) =
              B.bad (k + 1) R (weightedMonomial R.val α ((W.partition k).weight Q)
                ((W.estimates k).smooth Q) ((W.estimates k).support Q).1) := by
  classical
  obtain ⟨E, hE, hproj⟩ := uniform_gram_inverse d m b hb
  obtain ⟨T, hT, hbad⟩ := bad_piece_action_bound d m N hd hC A
    (fun n => (hA n).le) P hP.le
  obtain ⟨Z, hZ, hmono⟩ := monomial_bound d m N
  let V := weightConstant d N A * max 1 C ^ N
  have hV : 0 < V := mul_pos (weightConstant_pos (fun n => (hA n).le))
    (pow_pos (zero_lt_one.trans_le (le_max_left ..)) _)
  let D := (2 : ℝ) ^ N * V * Z
  have hD : 0 < D := mul_pos (mul_pos (by positivity) hV) hZ
  let M := polynomialConstant d m (9 / 8) * (E * (T * D))
  have hM : 0 < M := mul_pos (polynomialConstant_pos _) (mul_pos hE (mul_pos hT hD))
  refine ⟨M, hM, ?_⟩
  intro f c J W B hPoly
  let u (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1)) (α : MultiIndex d m) :=
    weightedMonomial R.val α ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1
  let rhs (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1)) : Coefficients d m :=
    fun α => ((R.val.side ^ d : ℝ)⁻¹ : ℂ) * B.bad (k + 1) R (u k Q R α)
  have hbound (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1))
      (hQR : (star R.val ∩ star Q.val).Nonempty) :
      ‖rhs k Q R‖ ≤ T * D * height (k + 1) := by
    have hh : 0 ≤ T * D * height (k + 1) := by
      exact mul_nonneg (mul_nonneg hT.le hD.le) (height_pos _).le
    apply (pi_norm_le_iff_of_nonneg hh).2
    intro α
    let F : Euclidean d → ℂ := fun x =>
      ((W.partition k).weight Q x : ℂ) * scaledMonomial R.val α x
    have hFw : ContDiff ℝ ∞ (fun x => ((W.partition k).weight Q x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((W.estimates k).smooth Q)
    have hFm : ContDiff ℝ ∞ (scaledMonomial R.val α) := by
      rw [← show polynomial R.val (unitMonomial α) = scaledMonomial R.val α from
        funext (polynomial_unitMonomial R.val α)]
      exact polynomial_smooth _ _
    have hDeriv (j : ℕ) (hj : j ≤ N) (x : Euclidean d) (hx : x ∈ star R.val) :
        ‖iteratedFDeriv ℝ j F x‖ ≤ D * (R.val.side ^ j)⁻¹ := by
      refine (scaled_product_derivative_bound hFw hFm (side_pos _) hV.le hZ.le x j
        (fun i hi => coarse_weight_derivative_on_fine_scale W hA Q R hQR i (hi.trans hj) x)
        (fun i hi => hmono _ α i (hi.trans hj) x hx)).trans ?_
      have hr : 0 < R.val.side := side_pos _
      dsimp only [D]
      gcongr
      norm_num
    have hEq : EqOn F (u k Q R α) (tsupport ((W.partition (k + 1)).weight R)) :=
      fun x _ => (weightedMonomial_apply R.val α _ _ _ x).symm
    have hAct := hbad W B hPoly (k + 1) R F (u k Q R α) D (hFw.mul hFm)
      hEq hD.le hDeriv
    change ‖((R.val.side ^ d : ℝ)⁻¹ : ℂ) * B.bad (k + 1) R (u k Q R α)‖ ≤ _
    have hR : 0 < R.val.side ^ d := pow_pos (side_pos _) _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    apply (inv_mul_le_iff₀ hR).2
    exact hAct.trans_eq (by ring)
  have hInv (k : ℤ) (R : CubeAt W (k + 1)) :=
    hproj R.val ((W.partition (k + 1)).weight R) ((W.estimates (k + 1)).smooth R).continuous
      ((W.estimates (k + 1)).support R).2 ((W.estimates (k + 1)).nonnegative R)
      ((W.estimates (k + 1)).positive_on_cube R)
  let corr (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1)) : Coefficients d m :=
    if (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty
    then ((hInv k R).1.surjective (rhs k Q R)).choose else 0
  have hcoeff (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1))
      (h : (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty) :
      normalizedGram R.val ((W.partition (k + 1)).weight R) (corr k Q R) = rhs k Q R := by
    simp only [corr, ite_eq_left h]
    exact ((hInv k R).1.surjective (rhs k Q R)).choose_spec
  refine ⟨corr, fun k Q R h => ite_eq_right h, ?_, ?_⟩
  · intro k Q R x hx
    by_cases h : (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty
    · have he := (hInv k R).2 (corr k Q R)
      rw [hcoeff k Q R h] at he
      exact (polynomial_bound R.val _ hx).trans <|
        (mul_le_mul_of_nonneg_left
          (he.trans (mul_le_mul_of_nonneg_left (hbound k Q R h) hE.le))
          (polynomialConstant_pos _).le).trans_eq (by dsimp [M]; ring)
    · simp only [corr, ite_eq_right h]
      have hpos := height_pos (k + 1)
      simpa [polynomial] using (mul_nonneg hM.le hpos.le)
  · intro k Q R α
    by_cases h : (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty
    · have he := congrFun (hcoeff k Q R h) α
      apply mul_left_cancel₀ (a := ((R.val.side ^ d : ℝ)⁻¹ : ℂ))
        (by exact_mod_cast inv_ne_zero (pow_ne_zero _ (side_pos R.val).ne'))
      simpa only [normalizedGram, rhs, u, scaledMonomial_conj] using he
    · have hzero : B.bad (k + 1) R (u k Q R α) = 0 := by
        apply B.supported
        intro x hx
        change u k Q R α x = 0
        have hxQ : x ∉ Whitney.star Q.val :=
          fun hQ => h ⟨x, ((W.estimates (k + 1)).support R).2 hx, hQ⟩
        simp only [u, weightedMonomial_apply, cutoff_eq_zero_off_star W Q hxQ,
          Complex.ofReal_zero, zero_mul]
      change _ = B.bad (k + 1) R (u k Q R α)
      simp [corr, h, polynomial, hzero]

private theorem bad_eq_of_eqOn (B : LevelPieces m W) {k : ℤ} (Q : CubeAt W k)
    (v w : Schwartz d) (he : EqOn v w (tsupport ((W.partition k).weight Q))) :
    B.bad k Q v = B.bad k Q w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply B.supported
  intro x hx
  change v x - w x = 0
  rw [he hx, sub_self]

private def coarseNeighbors (k : ℤ) (R : CubeAt W (k + 1)) : Finset (CubeAt W k) :=
  ((W.nested k (k + 1) (by omega)).overlaps R).1.toFinset

private theorem mem_coarseNeighbors {k : ℤ} {R : CubeAt W (k + 1)} {Q : CubeAt W k} :
    Q ∈ coarseNeighbors W k R ↔ (Whitney.star R.val ∩ Whitney.star Q.val).Nonempty :=
  Set.Finite.mem_toFinset _

private theorem coarseNeighbors_card (k : ℤ) (R : CubeAt W (k + 1)) :
    (coarseNeighbors W k R).card ≤ J := by
  have h := (W.nested k (k + 1) (by omega)).overlaps R
  exact (Set.ncard_eq_toFinset_card _ h.1).symm.le.trans h.2

private theorem sum_coarseWeights (k : ℤ) (R : CubeAt W (k + 1))
    (x : Euclidean d) (hx : x ∈ Whitney.star R.val) :
    ∑ Q ∈ coarseNeighbors W k R, (W.partition k).weight Q x = 1 := by
  have hxf : x ∈ W.region (k + 1) := ((W.estimates (k + 1)).compact_inside R).2 hx
  have hxc : x ∈ W.region k := by
    rw [show (x ∈ W.region k) = (x ∈ level N f k) from congrArg (x ∈ ·) (W.region_eq k)]
    exact level_antitone N f (by omega : k ≤ k + 1) ((W.region_eq (k + 1)) ▸ hxf)
  refine (hasSum_sum_of_ne_finset_zero ?_).unique ((W.estimates k).unity x hxc)
  intro Q hQ
  exact cutoff_eq_zero_off_star W Q (fun hxQ => hQ ((mem_coarseNeighbors W).2 ⟨x, hx, hxQ⟩))

private theorem sum_bad_cutoff (B : LevelPieces m W) (k : ℤ)
    (R : CubeAt W (k + 1)) (v : Schwartz d) :
    HasSum (fun Q : CubeAt W k => B.bad (k + 1) R (cutoff W Q v)) (B.bad (k + 1) R v) := by
  classical
  have hzero (Q : CubeAt W k) (hQ : Q ∉ coarseNeighbors W k R) :
      B.bad (k + 1) R (cutoff W Q v) = 0 :=
    bad_cutoff_zero W B k R Q v (fun h => hQ ((mem_coarseNeighbors W).2 h))
  have hs : HasSum (fun Q : CubeAt W k => B.bad (k + 1) R (cutoff W Q v))
      (∑ Q ∈ coarseNeighbors W k R, B.bad (k + 1) R (cutoff W Q v)) :=
    hasSum_sum_of_ne_finset_zero hzero
  convert hs using 1
  rw [← map_sum]
  apply (bad_eq_of_eqOn W B R _ _ ?_).symm
  intro x hx
  simp only [sum_apply, cutoff_apply, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_coarseWeights W k R x (((W.estimates (k + 1)).support R).2 hx),
    Complex.ofReal_one, one_mul]

private def polynomialLinear (Q : DyadicCube d) : Coefficients d m →ₗ[ℂ] (Euclidean d → ℂ) where
  toFun := polynomial Q
  map_add' a b := by
    ext x
    simp [polynomial, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    ext x
    simp [polynomial, Finset.mul_sum, mul_assoc]

private theorem monomial_eq_scaledPolynomial (Q : DyadicCube d) (α : Fin d → ℕ)
    (hα : (∑ i, α i) ≤ m) :
    ∃ a : Coefficients d m, monomial α = polynomial Q a := by
  classical
  let βIndex (β : ∀ i, Fin (α i + 1)) : MultiIndex d m :=
    ⟨fun i => ⟨β i, Nat.lt_succ_of_le ((Nat.le_of_lt_succ (β i).isLt).trans
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans hα))⟩,
      (Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (β i).isLt).trans hα⟩
  let c (β : ∀ i, Fin (α i + 1)) : ℂ :=
    ∏ i, (Q.side : ℂ) ^ (β i : ℕ) * ((Q.center i : ℝ) : ℂ) ^ (α i - (β i : ℕ)) *
      ((α i).choose (β i : ℕ) : ℂ)
  refine ⟨∑ β, c β • unitMonomial (βIndex β), ?_⟩
  funext x
  change monomial α x = polynomialLinear Q (∑ β, c β • unitMonomial (βIndex β)) x
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hun (β : ∀ i, Fin (α i + 1)) :
      polynomialLinear Q (unitMonomial (βIndex β)) x = scaledMonomial Q (βIndex β) x :=
    polynomial_unitMonomial Q (βIndex β) x
  simp_rw [hun]
  have he (i : Fin d) : (x i : ℂ) =
      (Q.side : ℂ) * ((((x i - Q.center i) * Q.side⁻¹ : ℝ) : ℂ)) + (Q.center i : ℂ) := by
    have hh : x i = Q.side * ((x i - Q.center i) * Q.side⁻¹) + Q.center i := by
      field_simp [(side_pos Q).ne']
      ring
    exact_mod_cast hh
  calc
    _ = ∏ i, ∑ j : Fin (α i + 1),
          ((Q.side : ℂ) * ((((x i - Q.center i) * Q.side⁻¹ : ℝ) : ℂ))) ^ (j : ℕ) *
          (Q.center i : ℂ) ^ (α i - (j : ℕ)) * ((α i).choose (j : ℕ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [he i, add_pow]
      let F (j : ℕ) := ((Q.side : ℂ) * ((((x i - Q.center i) * Q.side⁻¹ : ℝ) : ℂ))) ^ j *
        (Q.center i : ℂ) ^ (α i - j) * ((α i).choose j : ℂ)
      exact (Fin.sum_univ_eq_sum_range (n := α i + 1) F).symm
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro β _
      simp only [c, scaledMonomial, βIndex, ← Finset.prod_mul_distrib, mul_pow]
      exact Finset.prod_congr rfl fun i _ => by ring


open private scaledMonomial_continuous weighted_integrable from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition

private def correctionFunction (k : ℤ) (R : CubeAt W (k + 1))
    (a : Coefficients d m) (x : Euclidean d) : ℂ :=
  ((W.partition (k + 1)).weight R x : ℂ) * polynomial R.val a x

private theorem correction_integrable {k : ℤ} (R : CubeAt W (k + 1))
    (a : Coefficients d m) {v : Euclidean d → ℂ} (hv : Continuous v) :
    Integrable (fun x => v x * correctionFunction W k R a x) volume := by
  simp only [correctionFunction, mul_left_comm (v _)]
  exact weighted_integrable ((W.estimates (k + 1)).smooth R).continuous
    ((W.estimates (k + 1)).support R).1 (hv.mul (polynomial_smooth _ _).continuous)

private theorem correction_eq_zero_off_star {k : ℤ} (R : CubeAt W (k + 1))
    (a : Coefficients d m) {x : Euclidean d} (hx : x ∉ Whitney.star R.val) :
    correctionFunction W k R a x = 0 := by
  simp [correctionFunction, cutoff_eq_zero_off_star W R hx]

private theorem moment_correction {k : ℤ} (Q : CubeAt W k) (R : CubeAt W (k + 1))
    (B : LevelPieces m W) (a : Coefficients d m)
    (hmom : ∀ α : MultiIndex d m,
      (∫ x, correctionFunction W k R a x * scaledMonomial R.val α x ∂volume) =
        B.bad (k + 1) R (weightedMonomial R.val α ((W.partition k).weight Q)
          ((W.estimates k).smooth Q) ((W.estimates k).support Q).1))
    (v : Schwartz d) (q : Coefficients d m)
    (hv : EqOn v (polynomial R.val q) (Whitney.star R.val)) :
    (∫ x, v x * correctionFunction W k R a x ∂volume) =
      B.bad (k + 1) R (cutoff W Q v) := by
  classical
  let S (α : MultiIndex d m) : Schwartz d :=
    weightedMonomial R.val α ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1
  have hq : (∫ x, v x * correctionFunction W k R a x ∂volume) =
      ∫ x, polynomial R.val q x * correctionFunction W k R a x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Whitney.star R.val
    · rw [hv hx]
    · rw [correction_eq_zero_off_star W R a hx, mul_zero, mul_zero]
  have hcut : B.bad (k + 1) R (cutoff W Q v) =
      B.bad (k + 1) R (∑ α, q α • S α) := by
    apply bad_eq_of_eqOn W B
    intro x hx
    simp only [cutoff_apply, hv (((W.estimates (k + 1)).support R).2 hx),
      polynomial, sum_apply, smul_apply, smul_eq_mul, S, weightedMonomial_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (α : MultiIndex d m) : B.bad (k + 1) R (q α • S α) =
      ∫ x, q α * (correctionFunction W k R a x * scaledMonomial R.val α x) ∂volume := by
    rw [map_smul, smul_eq_mul, integral_const_mul]
    exact congrArg (q α * ·) (hmom α).symm
  rw [hq, hcut, map_sum]
  simp_rw [hi]
  have hI (α : MultiIndex d m) : Integrable
      (fun x => q α * (correctionFunction W k R a x * scaledMonomial R.val α x)) volume := by
    simpa only [mul_comm (correctionFunction W k R a _)] using
      (correction_integrable W R a (scaledMonomial_continuous _ α)).const_mul (q α)
  rw [← integral_finsetSum _ (fun α _ => hI α)]
  congr 1
  funext x
  simp only [polynomial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_correction_coefficients (B : LevelPieces m W) {k : ℤ}
    (R : CubeAt W (k + 1)) (a : CubeAt W k → Coefficients d m) (hb : 0 < b)
    (he : ∀ Q (α : MultiIndex d m), (∫ x, correctionFunction W k R (a Q) x * scaledMonomial R.val α x ∂volume) =
        B.bad (k + 1) R (weightedMonomial R.val α ((W.partition k).weight Q)
          ((W.estimates k).smooth Q) ((W.estimates k).support Q).1)) :
    ∑ Q ∈ coarseNeighbors W k R, a Q = 0 := by
  obtain ⟨K, _, hGram⟩ := uniform_gram_inverse d m b hb
  let T := gramMap R.val ((W.estimates (k + 1)).smooth R).continuous
    ((W.estimates (k + 1)).support R).1 m
  have hT : Function.Injective T := (hGram R.val ((W.partition (k + 1)).weight R)
    ((W.estimates (k + 1)).smooth R).continuous ((W.estimates (k + 1)).support R).2
    ((W.estimates (k + 1)).nonnegative R) ((W.estimates (k + 1)).positive_on_cube R)).1.injective
  apply hT
  rw [map_sum, map_zero]
  ext α
  let S (Q : CubeAt W k) : Schwartz d :=
    weightedMonomial R.val α ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1
  have hval (Q : CubeAt W k) : T (a Q) α =
      ((R.val.side ^ d : ℝ)⁻¹ : ℂ) * B.bad (k + 1) R (S Q) := by
    change normalizedGram R.val _ _ α = _
    rw [normalizedGram]
    simp_rw [scaledMonomial_conj]
    rw [← he Q α]
    rfl
  simp only [Finset.sum_apply, hval, ← Finset.mul_sum, ← map_sum, Pi.zero_apply]
  suffices h : B.bad (k + 1) R (∑ Q ∈ coarseNeighbors W k R, S Q) = 0 by
    rw [h, mul_zero]
  apply B.cancellation (k + 1) R (unitMonomial α)
  intro x hx
  simp only [sum_apply, S, weightedMonomial_apply, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_coarseWeights W k R x (((W.estimates (k + 1)).support R).2 hx),
    Complex.ofReal_one, one_mul, polynomial_unitMonomial]

end LocalizedPieces

private theorem ae_norm_bounded (g : BoundedFunction d) :
    ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖g‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), ← Lp.enorm_def] at hx
  exact (enorm_le_iff_norm_le).mp hx

private def boundedRepresentative (g : BoundedFunction d) : Euclidean d → ℂ :=
  let u := (Lp.aestronglyMeasurable g).mk g
  {x | ‖u x‖ ≤ ‖g‖}.indicator u

private theorem boundedRepresentative_measurable (g : BoundedFunction d) :
    Measurable (boundedRepresentative g) := by
  exact ((Lp.aestronglyMeasurable g).measurable_mk).indicator
    (measurableSet_le ((Lp.aestronglyMeasurable g).measurable_mk.norm) measurable_const)

private theorem boundedRepresentative_bound (g : BoundedFunction d) (x : Euclidean d) :
    ‖boundedRepresentative g x‖ ≤ ‖g‖ := by
  let u := (Lp.aestronglyMeasurable g).mk g
  by_cases hx : x ∈ {x | ‖u x‖ ≤ ‖g‖}
  · rw [boundedRepresentative, indicator_of_mem hx]
    exact hx
  · change ‖{x | ‖u x‖ ≤ ‖g‖}.indicator u x‖ ≤ ‖g‖
    rw [indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

private theorem boundedRepresentative_ae_eq (g : BoundedFunction d) :
    boundedRepresentative g =ᵐ[volume] g := by
  filter_upwards [(Lp.aestronglyMeasurable g).ae_eq_mk, ae_norm_bounded g] with x hEq hx
  have hx' : x ∈ {x | ‖(Lp.aestronglyMeasurable g).mk g x‖ ≤ ‖g‖} := by
    change ‖(Lp.aestronglyMeasurable g).mk g x‖ ≤ ‖g‖
    rwa [← hEq]
  rw [boundedRepresentative, indicator_of_mem hx', ← hEq]

private theorem ofBounded_apply (g : BoundedFunction d) (v : Schwartz d) :
    ofBounded g v = ∫ x, v x * boundedRepresentative g x ∂volume := by
  let : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  rw [ofBounded, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [boundedRepresentative_ae_eq g] with x hx
  rw [hx, smul_eq_mul]

private theorem memLp_of_supported_bound {s : Set (Euclidean d)} (hs : MeasurableSet s)
    (hfinite : volume s < ⊤) {u : Euclidean d → ℂ} (hu : Measurable u) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ M)
    (hz : ∀ x ∉ s, u x = 0) (r : ℝ≥0∞) :
    MemLp u r volume ∧ eLpNorm u r volume ≤ ENNReal.ofReal M * (volume s) ^ r⁻¹.toReal := by
  have hdom : ∀ᵐ x ∂volume, ‖u x‖ ≤ ‖s.indicator (fun _ => (M : ℂ)) x‖ := by
    filter_upwards [hb] with x hx
    by_cases hxs : x ∈ s
    · simpa [indicator_of_mem hxs, Complex.norm_real, Real.norm_of_nonneg hM] using hx
    · simp [hz x hxs, indicator_of_notMem hxs]
  refine ⟨(memLp_indicator_const r hs.nullMeasurableSet _ (Or.inr hfinite.ne)).mono hu.aestronglyMeasurable hdom,
    (eLpNorm_mono_ae hu.aestronglyMeasurable hdom).trans ?_⟩
  simpa only [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM, one_div,
    ENNReal.toReal_inv] using eLpNorm_indicator_const_le (μ := volume) (M : ℂ) r hs.nullMeasurableSet

private theorem supported_integral_norm_le {s : Set (Euclidean d)}
    (hf : volume s < ⊤) {u : Euclidean d → ℂ} {M : ℝ}
    (hz : ∀ x ∉ s, u x = 0) (h : ∀ x ∈ s, ‖u x‖ ≤ M) :
    (∫ x, ‖u x‖ ∂volume) ≤ M * (volume s).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
  have hn : 0 ≤ ∫ x in s, ‖u x‖ ∂volume := integral_nonneg fun x => norm_nonneg (u x)
  have hb := norm_setIntegral_le_of_norm_le_const hf
    (f := fun x => ‖u x‖) (fun x hx => by simpa using h x hx)
  simpa only [Real.norm_of_nonneg hn, measureReal_def] using hb

private theorem height_succ (k : ℤ) : height (k + 1) = 2 * height k := by
  simp [height, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

private theorem schwartz_extension_on_compact {s : Set (Euclidean d)} (hs : IsCompact s)
    {v : Euclidean d → ℂ} (hv : ContDiff ℝ ∞ v) :
    ∃ w : Schwartz d, EqOn w v s := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let r := max 1 R
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left ..)
  let bump : ContDiffBump (0 : Euclidean d) := ⟨r, r + 1, hr, lt_add_one r⟩
  have hb : ContDiff ℝ ∞ (fun x => (bump x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hc : HasCompactSupport (fun x => (bump x : ℂ) * v x) :=
    (bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).mul_right
  refine ⟨hc.toSchwartzMap (hb.mul hv), ?_⟩
  intro x hx
  change (bump x : ℂ) * v x = v x
  rw [bump.one_of_mem_closedBall, Complex.ofReal_one, one_mul]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR x hx).trans (le_max_right ..)

section DoubleSums

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  (W : LevelGeometry N f c C b A J) (k : ℤ)

private theorem summable_over_neighbors (F : CubeAt W (k + 1) × CubeAt W k → ℝ)
    (hn : ∀ i, 0 ≤ F i)
    (hz : ∀ R Q, Q ∉ coarseNeighbors W k R → F (R, Q) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ R Q, F (R, Q) ≤ M * R.val.side ^ d) : Summable F := by
  classical
  have hrow (R : CubeAt W (k + 1)) :
      HasSum (fun Q => F (R, Q)) (∑ Q ∈ coarseNeighbors W k R, F (R, Q)) :=
    hasSum_sum_of_ne_finset_zero (hz R)
  refine (summable_prod_of_nonneg hn).2 ⟨fun R => (hrow R).summable, ?_⟩
  refine ((sum_cube_sizes W (k + 1)).summable.mul_left ((J : ℝ) * M)).of_norm_bounded ?_
  intro R
  rw [(hrow R).tsum_eq, Real.norm_of_nonneg (Finset.sum_nonneg fun Q _ => hn (R, Q))]
  calc
    _ ≤ ∑ _Q ∈ coarseNeighbors W k R, M * R.val.side ^ d := Finset.sum_le_sum fun Q _ => hb R Q
    _ = ((coarseNeighbors W k R).card : ℝ) * (M * R.val.side ^ d) := by simp
    _ ≤ (J : ℝ) * M * R.val.side ^ d := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast coarseNeighbors_card W k R)
        (mul_nonneg hM (pow_nonneg (side_pos _).le _))

open private derivativeSeminorm derivativeSeminorm_bound
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition

private theorem summable_bad_cutoffs (hd : 0 < d) (hC : 0 < C) (hA : ∀ j, 0 < A j)
    {P : ℝ} (hP : 0 < P) (B : LevelPieces m W)
    (hPoly : ∀ l (Q : CubeAt W l) x, x ∈ Whitney.star Q.val →
      ‖polynomial Q.val (B.coeff l Q) x‖ ≤ P * height l)
    (v : Schwartz d) :
    Summable (fun i : CubeAt W (k + 1) × CubeAt W k =>
      ‖B.bad (k + 1) i.1 (cutoff W i.2 v)‖) := by
  obtain ⟨T, hT, hbad⟩ := bad_piece_action_bound d m N hd hC A (fun n => (hA n).le) P hP.le
  let L := max 1 (volume (level N f (k + 1))).toReal
  let V := weightConstant d N A * max 1 C ^ N
  let Z := derivativeSeminorm d N v * L ^ N
  let M := (2 : ℝ) ^ N * V * Z
  have hL : 1 ≤ L := le_max_left ..
  have hV : 0 ≤ V := mul_nonneg (weightConstant_pos (fun n => (hA n).le)).le
    (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)
  have hZ : 0 ≤ Z := mul_nonneg (apply_nonneg _ _) (pow_nonneg (zero_le_one.trans hL) _)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) hV) hZ
  refine summable_over_neighbors W k _ (fun _ => norm_nonneg _) ?_
    (M := T * M * height (k + 1)) (mul_nonneg (mul_nonneg hT.le hM) (height_pos _).le) ?_
  · intro R Q hQ
    rw [bad_cutoff_zero W B k R Q v (fun h => hQ ((mem_coarseNeighbors W).2 h)), norm_zero]
  intro R Q
  by_cases hQR : Q ∈ coarseNeighbors W k R
  · have hsize : R.val.side ≤ L := by
      by_cases h : 1 ≤ R.val.side
      · calc
          R.val.side = R.val.side ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ R.val.side ^ d := pow_le_pow_right₀ h (by omega)
          _ ≤ _ := (cube_size_le_level W _ R).trans (le_max_right ..)
      · exact (not_le.mp h).le.trans hL
    have hv (j : ℕ) (hj : j ≤ N) (x : Euclidean d) :
        ‖iteratedFDeriv ℝ j v x‖ ≤ Z * (R.val.side ^ j)⁻¹ := by
      apply (le_mul_inv_iff₀ (pow_pos (side_pos R.val) _)).2
      exact mul_le_mul (derivativeSeminorm_bound v x hj)
        ((pow_le_pow_left₀ (side_pos R.val).le hsize j).trans (pow_le_pow_right₀ hL hj))
        (by positivity [side_pos R.val]) (apply_nonneg _ _)
    have hSmooth : ContDiff ℝ ∞ (fun x => ((W.partition k).weight Q x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((W.estimates k).smooth Q)
    exact hbad W B hPoly (k + 1) R (fun x => ((W.partition k).weight Q x : ℂ) * v x)
      (cutoff W Q v) M (hSmooth.mul (v.smooth ⊤)) (fun x _ => (cutoff_apply W Q v x).symm)
      hM (fun j hj x _ =>
        (scaled_product_derivative_bound hSmooth (v.smooth ⊤) (side_pos _) hV hZ x j
          (fun i hi => coarse_weight_derivative_on_fine_scale W hA Q R
            ((mem_coarseNeighbors W).1 hQR) i (hi.trans hj) x)
          (fun i hi => hv i (hi.trans hj) x)).trans
          (by
            have hr := side_pos R.val
            dsimp only [M]
            gcongr
            norm_num))
  · rw [bad_cutoff_zero W B k R Q v (fun h => hQR ((mem_coarseNeighbors W).2 h)), norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hT.le hM) (height_pos _).le)
      (pow_nonneg (side_pos _).le _)

end DoubleSums


section Assemble

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  (W : LevelGeometry N f c C b A J) (k : ℤ)
  (a : CubeAt W k → CubeAt W (k + 1) → Coefficients d m)

private def correctionSum (Q : CubeAt W k) (x : Euclidean d) : ℂ :=
  ∑' R : CubeAt W (k + 1), correctionFunction W k R (a Q R) x

private theorem correctionSum_finite (Q : CubeAt W k) (x : Euclidean d) :
    ∃ s : Finset (CubeAt W (k + 1)), s.card ≤ J ∧
      (∀ R ∉ s, correctionFunction W k R (a Q R) x = 0) := by
  obtain ⟨hf, hc⟩ := (W.estimates (k + 1)).overlap x
  exact ⟨hf.toFinset, (Set.ncard_eq_toFinset_card _ hf).symm.le.trans hc,
    fun R hR => correction_eq_zero_off_star W R _ (fun hx => hR (hf.mem_toFinset.mpr hx))⟩

private theorem correctionSum_measurable (Q : CubeAt W k) :
    Measurable (correctionSum W k a Q) := by
  have := Set.Countable.to_subtype (W.estimates (k + 1)).countable
  have hcont (R : CubeAt W (k + 1)) : Continuous (correctionFunction W k R (a Q R)) :=
    (Complex.continuous_ofReal.comp ((W.estimates (k + 1)).smooth R).continuous).mul
      (polynomial_smooth _ _).continuous
  apply measurable_of_tendsto_metrizable' (f := fun s : Finset (CubeAt W (k + 1)) =>
    fun x => ∑ R ∈ s, correctionFunction W k R (a Q R) x) atTop
  · exact fun s => (continuous_finsetSum _ fun R _ => hcont R).measurable
  · rw [tendsto_pi_nhds]
    intro x
    obtain ⟨s, _, hs⟩ := correctionSum_finite W k a Q x
    exact (hasSum_sum_of_ne_finset_zero hs : HasSum
      (fun R => correctionFunction W k R (a Q R) x)
      (∑ R ∈ s, correctionFunction W k R (a Q R) x)).summable.hasSum

private theorem correctionFunction_bound {M : ℝ} (hM : 0 ≤ M) (hA : ∀ n, 0 < A n)
    (ha : ∀ Q R x, x ∈ Whitney.star R.val →
      ‖polynomial R.val (a Q R) x‖ ≤ M * height (k + 1))
    (Q : CubeAt W k) (R : CubeAt W (k + 1)) (x : Euclidean d) :
    ‖correctionFunction W k R (a Q R) x‖ ≤ weightConstant d N A * (M * height (k + 1)) := by
  have hp := (weightConstant_pos (fun n => (hA n).le) (d := d) (N := N)).le
  by_cases hx : x ∈ Whitney.star R.val
  · exact (norm_mul _ _).trans_le <| mul_le_mul (abs_weight_le (N := N)
      (W.estimates (k + 1)) (fun n => (hA n).le) R x) (ha Q R x hx) (norm_nonneg _) hp
  · rw [correction_eq_zero_off_star W R _ hx, norm_zero]
    exact mul_nonneg hp (mul_nonneg hM (height_pos _).le)

private theorem correctionSum_bound {M : ℝ} (hM : 0 ≤ M) (hA : ∀ n, 0 < A n)
    (ha : ∀ Q R x, x ∈ Whitney.star R.val →
      ‖polynomial R.val (a Q R) x‖ ≤ M * height (k + 1))
    (Q : CubeAt W k) (x : Euclidean d) :
    ‖correctionSum W k a Q x‖ ≤ (J : ℝ) * (weightConstant d N A * (M * height (k + 1))) := by
  let L := weightConstant d N A * (M * height (k + 1))
  have hL : 0 ≤ L := mul_nonneg (weightConstant_pos (fun n => (hA n).le)).le
    (mul_nonneg hM (height_pos _).le)
  obtain ⟨s, hcard, hs⟩ := correctionSum_finite W k a Q x
  have he : correctionSum W k a Q x = ∑ R ∈ s, correctionFunction W k R (a Q R) x :=
    (hasSum_sum_of_ne_finset_zero (L := .unconditional _) hs).tsum_eq
  rw [he]
  calc
    _ ≤ ∑ R ∈ s, ‖correctionFunction W k R (a Q R) x‖ := norm_sum_le _ _
    _ ≤ ∑ _R ∈ s, L := Finset.sum_le_sum (fun R _ => correctionFunction_bound W k a hM hA ha Q R x)
    _ = (s.card : ℝ) * L := by simp
    _ ≤ (J : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL

private theorem correctionSum_supported
    (hzero : ∀ Q R, Q ∉ coarseNeighbors W k R → a Q R = 0)
    (Q : CubeAt W k) {x : Euclidean d} (hx : x ∉ closedDilate Q.val ((9 / 8) * (1 + 2 * C))) :
    correctionSum W k a Q x = 0 := by
  have he (R : CubeAt W (k + 1)) : correctionFunction W k R (a Q R) x = 0 := by
    by_cases hQ : Q ∈ coarseNeighbors W k R
    · apply correction_eq_zero_off_star
      exact fun hx' => hx (star_subset_large_of_meeting ((mem_coarseNeighbors W).1 hQ)
        ((W.nested k (k + 1) (by omega)).side_le R Q ((mem_coarseNeighbors W).1 hQ)) hx')
    · simp [correctionFunction, hzero Q R hQ, polynomial]
  simp [correctionSum, he]

private theorem correction_integrals_summable {M : ℝ} (hM : 0 ≤ M) (hA : ∀ n, 0 < A n)
    (ha : ∀ Q R x, x ∈ Whitney.star R.val →
      ‖polynomial R.val (a Q R) x‖ ≤ M * height (k + 1))
    (hzero : ∀ Q R, Q ∉ coarseNeighbors W k R → a Q R = 0) (v : Schwartz d) :
    Summable (fun i : CubeAt W (k + 1) × CubeAt W k =>
      ∫ x, ‖v x * correctionFunction W k i.1 (a i.2 i.1) x‖ ∂volume) := by
  let V := SchwartzMap.seminorm ℂ 0 0 v
  let U := V * (weightConstant d N A * (M * height (k + 1)))
  have hU : 0 ≤ U := mul_nonneg (apply_nonneg _ _)
    (mul_nonneg (weightConstant_pos (fun n => (hA n).le)).le (mul_nonneg hM (height_pos _).le))
  let r : ℝ := 9 / 8
  have hr : 0 < r := by norm_num [r]
  refine summable_over_neighbors W k _ (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (M := U * r ^ d) (mul_nonneg hU (pow_nonneg hr.le _)) ?_
  · intro R Q hQ
    simp [correctionFunction, hzero Q R hQ, polynomial]
  intro R Q
  have hc := closedDilate_compact R.val hr
  refine (supported_integral_norm_le (M := U) hc.measure_lt_top
    (fun x hx => by rw [correction_eq_zero_off_star W R _ hx, mul_zero])
    (fun x _ => ?_)).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℂ v x)
      (correctionFunction_bound W k a hM hA ha Q R x) (norm_nonneg _) (apply_nonneg _ _)
  · rw [closedDilate_volume R.val hr, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (mul_nonneg hr.le (side_pos R.val).le), mul_pow]
    dsimp only [U]
    ring

private theorem correctionSum_pairing {v : Schwartz d} (Q : CubeAt W k)
    (hsum : Summable (fun i : CubeAt W (k + 1) × CubeAt W k =>
      ∫ x, ‖v x * correctionFunction W k i.1 (a i.2 i.1) x‖ ∂volume)) :
    HasSum (fun R : CubeAt W (k + 1) => ∫ x, v x * correctionFunction W k R (a Q R) x ∂volume)
      (∫ x, v x * correctionSum W k a Q x ∂volume) := by
  have := Set.Countable.to_subtype (W.estimates (k + 1)).countable
  have hs := hasSum_integral_of_summable_integral_norm
    (fun R => correction_integrable W R (a Q R) v.continuous) (hsum.prod_symm.prod_factor Q)
  convert hs using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [correctionSum, tsum_mul_left]

private theorem sum_of_correction_integrals {v : Schwartz d}
    (hsum : Summable (fun i : CubeAt W (k + 1) × CubeAt W k =>
      ∫ x, ‖v x * correctionFunction W k i.1 (a i.2 i.1) x‖ ∂volume))
    (hzero : ∀ Q R, Q ∉ coarseNeighbors W k R → a Q R = 0)
    (hcancel : ∀ R, ∑ Q ∈ coarseNeighbors W k R, a Q R = 0) :
    HasSum (fun Q : CubeAt W k => ∫ x, v x * correctionSum W k a Q x ∂volume) 0 := by
  classical
  let F (R : CubeAt W (k + 1)) (Q : CubeAt W k) :=
    ∫ x, v x * correctionFunction W k R (a Q R) x ∂volume
  have hF : Summable (Function.uncurry F) :=
    hsum.of_norm_bounded (fun i => norm_integral_le_integral_norm _)
  have hrow (R : CubeAt W (k + 1)) : HasSum (F R) 0 := by
    have h (Q : CubeAt W k) (hQ : Q ∉ coarseNeighbors W k R) : F R Q = 0 := by
      simp [F, correctionFunction, hzero Q R hQ, polynomial]
    have he : ∑ Q ∈ coarseNeighbors W k R, F R Q = 0 := by
      rw [← integral_finsetSum _ (fun Q _ => correction_integrable W R (a Q R) v.continuous)]
      have hsum (x : Euclidean d) :
          (∑ Q ∈ coarseNeighbors W k R, v x * correctionFunction W k R (a Q R) x) = 0 := by
        simp only [correctionFunction, ← mul_assoc, ← Finset.mul_sum]
        change v x * ((W.partition (k + 1)).weight R x : ℂ) *
          (∑ Q ∈ coarseNeighbors W k R, polynomialLinear R.val (a Q R) x) = 0
        rw [← Finset.sum_apply, ← map_sum, hcancel R, map_zero, Pi.zero_apply, mul_zero]
      simp [hsum]
    exact he ▸ hasSum_sum_of_ne_finset_zero h
  have H := hF.prod_symm.hasSum.prod_fiberwise (fun Q => correctionSum_pairing W k a Q hsum)
  have he : (∑' i : CubeAt W k × CubeAt W (k + 1), Function.uncurry F i.swap) = 0 := by
    rw [show (∑' i : CubeAt W k × CubeAt W (k + 1), Function.uncurry F i.swap) = ∑' i, Function.uncurry F i from
      (Equiv.prodComm (CubeAt W k) (CubeAt W (k + 1))).tsum_eq _,
      hF.tsum_prod]
    change (∑' R : CubeAt W (k + 1), ∑' Q : CubeAt W k, F R Q) = 0
    simp_rw [(hrow _).tsum_eq, tsum_zero]
  exact he ▸ H

end Assemble

private theorem mul_schwartz_integrable_of_bounded (v : Schwartz d)
    {g : Euclidean d → ℂ} (hg : Measurable g) {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x => v x * g x) volume :=
  (v.integrable.norm.const_mul M).mono' (v.continuous.measurable.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

section Difference

open private weighted_integrable from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDecomposition

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  (W : LevelGeometry N f c C b A J) (B : LevelPieces m W) (G : GoodParts B)

private def mainPiece (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) : ℂ :=
  ((W.partition k).weight Q x : ℂ) *
    (boundedRepresentative (G.good (k + 1)) x - polynomial Q.val (B.coeff k Q) x)

private theorem mainPiece_measurable (k : ℤ) (Q : CubeAt W k) :
    Measurable (mainPiece W B G k Q) :=
  (Complex.continuous_ofReal.comp ((W.estimates k).smooth Q).continuous).measurable.mul
    ((boundedRepresentative_measurable _).sub (polynomial_smooth _ _).continuous.measurable)

private theorem mainPiece_zero (k : ℤ) (Q : CubeAt W k) {x : Euclidean d}
    (hx : x ∉ Whitney.star Q.val) : mainPiece W B G k Q x = 0 := by
  simp [mainPiece, cutoff_eq_zero_off_star W Q hx]

private theorem mainPiece_bound {K P : ℝ} (hK : 0 < K) (hP : 0 < P) (hA : ∀ n, 0 < A n)
    (hPoly : ∀ k (Q : CubeAt W k) x, x ∈ Whitney.star Q.val →
      ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k)
    (hG : ∀ k, ‖G.good k‖ ≤ K * height k) (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) :
    ‖mainPiece W B G k Q x‖ ≤ weightConstant d N A * (2 * K + P) * height k := by
  have hE := (weightConstant_pos (fun n => (hA n).le) (d := d) (N := N)).le
  by_cases hx : x ∈ Whitney.star Q.val
  · calc
      _ ≤ weightConstant d N A * (K * height (k + 1) + P * height k) := by
        rw [mainPiece, norm_mul]
        exact mul_le_mul (abs_weight_le (N := N) (W.estimates k) (fun n => (hA n).le) Q x)
          ((norm_sub_le _ _).trans (add_le_add
            ((boundedRepresentative_bound _ _).trans (hG (k + 1))) (hPoly k Q x hx)))
          (norm_nonneg _) hE
      _ = _ := by rw [height_succ]; ring
  · rw [mainPiece_zero W B G k Q hx, norm_zero]
    exact mul_nonneg (mul_nonneg hE (by linarith)) (height_pos _).le

private theorem mainPiece_pairing (hA : ∀ n, 0 < A n) (k : ℤ)
    (Q : CubeAt W k) (v : Schwartz d) :
    (∫ x, v x * mainPiece W B G k Q x ∂volume) =
      B.bad k Q v - (f - ofBounded (G.good (k + 1))) (cutoff W Q v) := by
  have hMain : (∫ x, v x * mainPiece W B G k Q x ∂volume) =
      (∫ x, v x * (((W.partition k).weight Q x : ℂ) *
        boundedRepresentative (G.good (k + 1)) x) ∂volume) -
      ∫ x, v x * (((W.partition k).weight Q x : ℂ) * polynomial Q.val (B.coeff k Q) x) ∂volume := by
    have hg : Integrable (fun x => v x * (((W.partition k).weight Q x : ℂ) *
        boundedRepresentative (G.good (k + 1)) x)) volume := by
      apply mul_schwartz_integrable_of_bounded v (M := weightConstant d N A * ‖G.good (k + 1)‖)
      · exact (Complex.continuous_ofReal.comp ((W.estimates k).smooth Q).continuous).measurable.mul
          (boundedRepresentative_measurable _)
      · intro x
        rw [norm_mul]
        exact mul_le_mul (abs_weight_le (N := N) (W.estimates k) (fun n => (hA n).le) Q x)
          (boundedRepresentative_bound _ _) (norm_nonneg _)
          (weightConstant_pos (fun n => (hA n).le)).le
    have hp : Integrable (fun x => v x * (((W.partition k).weight Q x : ℂ) *
        polynomial Q.val (B.coeff k Q) x)) volume := by
      simp only [mul_left_comm (v _)]
      exact weighted_integrable ((W.estimates k).smooth Q).continuous ((W.estimates k).support Q).1
        (v.continuous.mul (polynomial_smooth _ _).continuous)
    rw [← integral_sub hg hp]
    congr 1
    funext x
    simp only [mainPiece]
    ring
  change _ = B.bad k Q v - (f (cutoff W Q v) - ofBounded (G.good (k + 1)) (cutoff W Q v))
  rw [B.bad_eq, ofBounded_apply, hMain]
  change _ = f (cutoff W Q v) - _ - (f (cutoff W Q v) -
    ∫ x, cutoff W Q v x * boundedRepresentative (G.good (k + 1)) x ∂volume)
  have hgood : (∫ x, cutoff W Q v x * boundedRepresentative (G.good (k + 1)) x ∂volume) =
      ∫ x, v x * (((W.partition k).weight Q x : ℂ) *
        boundedRepresentative (G.good (k + 1)) x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    rw [cutoff_apply]
    ring
  rw [hgood]
  ring

private theorem sum_of_bad_cutoffs (k : ℤ) (v : Schwartz d)
    (habs : Summable (fun i : CubeAt W (k + 1) × CubeAt W k =>
      ‖B.bad (k + 1) i.1 (cutoff W i.2 v)‖)) :
    HasSum (fun Q : CubeAt W k => (f - ofBounded (G.good (k + 1))) (cutoff W Q v))
      ((f - ofBounded (G.good (k + 1))) v) := by
  let F (R : CubeAt W (k + 1)) (Q : CubeAt W k) := B.bad (k + 1) R (cutoff W Q v)
  have hF : Summable (Function.uncurry F) := habs.of_norm
  have hcol (Q : CubeAt W k) := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
    (cutoff W Q v)).hasSum (G.decomposition (k + 1))
  have H := hF.prod_symm.hasSum.prod_fiberwise hcol
  have he : (∑' i : CubeAt W k × CubeAt W (k + 1), Function.uncurry F i.swap) = (f - ofBounded (G.good (k + 1))) v := by
    rw [show (∑' i : CubeAt W k × CubeAt W (k + 1), Function.uncurry F i.swap) = ∑' i, Function.uncurry F i from
      (Equiv.prodComm (CubeAt W k) (CubeAt W (k + 1))).tsum_eq _,
      hF.tsum_prod]
    change (∑' R : CubeAt W (k + 1), ∑' Q : CubeAt W k,
      B.bad (k + 1) R (cutoff W Q v)) = _
    simp_rw [(sum_bad_cutoff W B k _ v).tsum_eq]
    exact ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v).hasSum
      (G.decomposition (k + 1))).tsum_eq
  exact he ▸ H

end Difference

theorem exists_level_difference_pieces : LevelDifferencePieces := by
  intro d m N hd C b K P A J hC hb hK hP hA
  obtain ⟨M, hM, hcorrection⟩ := weightedProjection_bound (m := m) (N := N) hd hC hb hA P hP
  let L : ℝ := (9 / 8) * (1 + 2 * C)
  let E := weightConstant d N A
  let D := E * (2 * K + P) + 2 * (J : ℝ) * E * M
  have hL : 0 < L := by dsimp [L]; positivity
  have hE : 0 < E := weightConstant_pos (fun n => (hA n).le)
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (mul_pos hE (by positivity)) (by positivity)
  refine ⟨L, D, hL, hD, ?_⟩
  intro f c W B G hPoly hgood
  obtain ⟨a, ha_zero, ha_bound, ha_mom⟩ := hcorrection W B hPoly
  have hz (k : ℤ) (Q : CubeAt W k) (R : CubeAt W (k + 1))
      (hQ : Q ∉ coarseNeighbors W k R) : a k Q R = 0 :=
    ha_zero k Q R (fun h => hQ ((mem_coarseNeighbors W).2 h))
  let Dfun (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) :=
    mainPiece W B G k Q x + correctionSum W k (a k) Q x
  have hmeas (k : ℤ) (Q : CubeAt W k) : Measurable (Dfun k Q) :=
    (mainPiece_measurable W B G k Q).add (correctionSum_measurable W k (a k) Q)
  have hsupp (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) (hx : x ∉ closedDilate Q.val L) :
      Dfun k Q x = 0 := by
    simp [Dfun, mainPiece_zero W B G k Q (fun hx' => hx (star_subset_large Q.val hC.le hx')),
      correctionSum_supported W k (a k) (hz k) Q hx]
  have hbound (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) : ‖Dfun k Q x‖ ≤ D * height k := by
    refine (norm_add_le _ _).trans ((add_le_add (mainPiece_bound W B G hK hP hA hPoly hgood k Q x)
      (correctionSum_bound W k (a k) hM.le hA (ha_bound k) Q x)).trans_eq ?_)
    rw [height_succ]
    dsimp [D, E]
    ring
  have hpair (k : ℤ) (Q : CubeAt W k) (v : Schwartz d) :
      (∫ x, v x * Dfun k Q x ∂volume) =
        (∫ x, v x * mainPiece W B G k Q x ∂volume) +
          ∫ x, v x * correctionSum W k (a k) Q x ∂volume := by
    simp only [Dfun, mul_add]
    exact integral_add
      (mul_schwartz_integrable_of_bounded v (mainPiece_measurable W B G k Q)
        (mainPiece_bound W B G hK hP hA hPoly hgood k Q))
      (mul_schwartz_integrable_of_bounded v (correctionSum_measurable W k (a k) Q)
        (correctionSum_bound W k (a k) hM.le hA (ha_bound k) Q))
  refine ⟨Dfun, fun k Q => ⟨hmeas k Q, hsupp k Q, Eventually.of_forall (hbound k Q), ?_⟩, ?_⟩
  · intro α hα
    obtain ⟨q, hq⟩ := monomial_eq_scaledPolynomial Q.val α hα
    obtain ⟨v, hv⟩ := schwartz_extension_on_compact (closedDilate_compact Q.val hL)
      (polynomial_smooth Q.val q)
    have hExt : EqOn v (monomial α) (closedDilate Q.val L) := by simpa only [hq] using hv
    have heq : (∫ x, monomial α x * Dfun k Q x ∂volume) =
        ∫ x, v x * Dfun k Q x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ closedDilate Q.val L
      · rw [hExt hx]
      · simp [hsupp k Q x hx]
    rw [heq, hpair, mainPiece_pairing W B G hA]
    have hlow : B.bad k Q v = 0 :=
      B.cancellation k Q q v (hv.mono (((W.estimates k).support Q).2.trans
        (star_subset_large Q.val hC.le)))
    have hsum := correction_integrals_summable W k (a k) hM.le hA (ha_bound k) (hz k) v
    have hs := correctionSum_pairing W k (a k) Q hsum
    have hmatch (R : CubeAt W (k + 1)) :
        (∫ x, v x * correctionFunction W k R (a k Q R) x ∂volume) =
          B.bad (k + 1) R (cutoff W Q v) := by
      by_cases hQ : Q ∈ coarseNeighbors W k R
      · obtain ⟨q', hq'⟩ := monomial_eq_scaledPolynomial R.val α hα
        have hsub := star_subset_large_of_meeting ((mem_coarseNeighbors W).1 hQ)
          ((W.nested k (k + 1) (by omega)).side_le R Q ((mem_coarseNeighbors W).1 hQ))
        exact moment_correction W Q R B (a k Q R) (ha_mom k Q R) v q'
          (by simpa only [hq'] using hExt.mono hsub)
      · rw [bad_cutoff_zero W B k R Q v (fun h => hQ ((mem_coarseNeighbors W).2 h))]
        simp [correctionFunction, hz k Q R hQ, polynomial]
    simp_rw [hmatch] at hs
    have hs' := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
      (cutoff W Q v)).hasSum (G.decomposition (k + 1))
    have he' : (∫ x, v x * correctionSum W k (a k) Q x ∂volume) =
        (f - ofBounded (G.good (k + 1))) (cutoff W Q v) := hs.unique hs'
    rw [hlow, he', zero_sub, neg_add_cancel]
  · intro k v
    have hbSum := sum_of_bad_cutoffs W B G k v
      (summable_bad_cutoffs W k hd hC hA hP B hPoly v)
    have hlow := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v).hasSum (G.decomposition k)
    have hm := hlow.sub hbSum
    have hcSum := sum_of_correction_integrals W k (a k)
      (correction_integrals_summable W k (a k) hM.le hA (ha_bound k) (hz k) v)
      (hz k) (fun R => sum_correction_coefficients W B R (fun Q => a k Q R) hb
        (fun Q => ha_mom k Q R))
    have H := (hm.add hcSum)
    have he : (f - ofBounded (G.good k)) v -
        (f - ofBounded (G.good (k + 1))) v + 0 =
          (ofBounded (G.good (k + 1)) - ofBounded (G.good k)) v := by
      change (f v - ofBounded (G.good k) v) -
        (f v - ofBounded (G.good (k + 1)) v) + 0 = _
      change _ = ofBounded (G.good (k + 1)) v - ofBounded (G.good k) v
      ring
    rw [← he]
    have hterm (Q : CubeAt W k) :
        (∫ x, v x * Dfun k Q x ∂volume) =
          B.bad k Q v - (f - ofBounded (G.good (k + 1))) (cutoff W Q v) +
            ∫ x, v x * correctionSum W k (a k) Q x ∂volume := by
      rw [hpair, mainPiece_pairing W B G hA]
    simp_rw [hterm]
    exact H

private theorem normalize_piece {p : ℝ} {s : Set (Euclidean d)}
    (hs : MeasurableSet s) (hV0 : volume s ≠ 0) (hVtop : volume s ≠ ⊤)
    {u : Euclidean d → ℂ} (hu : Measurable u) (hzero : ∀ x ∉ s, u x = 0)
    {M : ℝ} (hM : 0 < M) (hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ M) :
    let t := M * (volume s).toReal ^ p⁻¹
    let a := fun x => (t : ℂ)⁻¹ * u x
    0 < t ∧ (∀ x ∉ s, a x = 0) ∧
      ∀ r : ℝ≥0∞, MemLp a r volume ∧
        eLpNorm a r volume ≤ (volume s) ^ (r⁻¹.toReal - p⁻¹) := by
  dsimp only
  let V := (volume s).toReal
  let t := M * V ^ p⁻¹
  let a := fun x => (t : ℂ)⁻¹ * u x
  have hV : 0 < V := ENNReal.toReal_pos hV0 hVtop
  have hVp : 0 < V ^ p⁻¹ := Real.rpow_pos_of_pos hV _
  have ht : 0 < t := mul_pos hM hVp
  have haz (x : Euclidean d) (hx : x ∉ s) : a x = 0 := by simp [a, hzero x hx]
  have hab : ∀ᵐ x ∂volume, ‖a x‖ ≤ V ^ (-p⁻¹) := by
    filter_upwards [hb] with x hx
    calc
      _ = t⁻¹ * ‖u x‖ := by
        simp only [a, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
      _ ≤ t⁻¹ * M := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht.le)
      _ = (V ^ p⁻¹)⁻¹ := by
        dsimp only [t]
        field_simp [hM.ne', hVp.ne']
      _ = _ := (Real.rpow_neg hV.le _).symm
  refine ⟨ht, haz, fun r => ?_⟩
  have hap := memLp_of_supported_bound hs hVtop.lt_top (measurable_const.mul hu)
    (Real.rpow_nonneg hV.le _) hab haz r
  refine ⟨hap.1, hap.2.trans_eq ?_⟩
  rw [← ENNReal.ofReal_rpow_of_pos hV, show ENNReal.ofReal V = volume s from
    ENNReal.ofReal_toReal hVtop, ← ENNReal.rpow_add _ _ hV0 hVtop]
  congr 1
  ring

private theorem normalized_pairing {u : Euclidean d → ℂ} {t : ℝ} (ht : 0 < t)
    (v : Schwartz d) :
    (@ite ℂ (u =ᵐ[volume] 0) (Classical.propDecidable _) 0 (t : ℂ)) *
      (∫ x, v x * ((t : ℂ)⁻¹ * u x) ∂volume) =
        ∫ x, v x * u x ∂volume := by
  classical
  by_cases h : u =ᵐ[volume] 0
  · rw [ite_eq_left h, zero_mul]
    symm
    calc
      (∫ x, v x * u x ∂volume) = ∫ _ : Euclidean d, (0 : ℂ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        change u x = 0 at hx
        rw [hx, mul_zero]
      _ = 0 := integral_zero _ _
  · rw [ite_eq_right h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have htn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [mul_left_comm (v x), ← mul_assoc, mul_inv_cancel₀ htn, one_mul]

private theorem coefficient_mass_le {p : ℝ} (hp : 0 < p) {f : Tempered d}
    {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ} (W : LevelGeometry N f c C b A J)
    (coeff : ∀ k, CubeAt W k → ℂ) (M : ℝ≥0∞)
    (hb : ∀ k (Q : CubeAt W k), ‖coeff k Q‖ₑ ≤ M * ENNReal.ofReal (height k) *
      volume (halfOpenCube Q.val) ^ p⁻¹) :
    (∑' k : ℤ, ∑' Q : CubeAt W k, ‖coeff k Q‖ₑ ^ p) ≤
      M ^ p * (∑' k : ℤ, (ENNReal.ofReal (height k)) ^ p * volume (level N f k)) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← W.region_eq, ← tsum_volume_cubes W k, ← mul_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun Q => (ENNReal.rpow_le_rpow (hb k Q) hp.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

theorem exists_level_difference_atoms : LevelDifferenceAtoms := by
  classical
  intro d p N hadm
  obtain ⟨hd, hp, hp1, hN⟩ := hadm
  let m := cancellationOrder d p
  obtain ⟨c, C, b, K, A, J, P, hc, hC, hb, hK, hA, hJ, hP, hlevels⟩ :=
    exists_decomposition d p N ⟨hd, hp, hp1, hN⟩
  obtain ⟨L, M, hL, hM, hdif⟩ :=
    exists_level_difference_pieces d m N hd C b K (P (9 / 8)) A J hC hb hK
      (hP _ (by norm_num)) hA
  obtain ⟨H, hH, hHtop, Hmass⟩ := dyadic_level_mass_bound p hp
  let aM := ENNReal.ofReal M * ((ENNReal.ofReal L) ^ d) ^ p⁻¹
  have hLpos : 0 < ENNReal.ofReal L ^ d := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hL).ne')
  have hLtop : ENNReal.ofReal L ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpp : 0 < p⁻¹ := inv_pos.mpr hp
  have haM : 0 < aM :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hM).ne' (ENNReal.rpow_pos_of_nonneg hLpos hpp.le).ne'
  have haMtop : aM < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_ne_top_of_nonneg hpp.le hLtop).lt_top
  refine ⟨L, aM, H, hL, haM, haMtop, hH, hHtop, ?_⟩
  intro f hf
  obtain ⟨W, B, G, hpoly, hgood, _, _, hbot, htop⟩ := hlevels f hf
  obtain ⟨D, hD, hsum⟩ := hdif W B G (fun k Q x hx => hpoly k Q _ (by norm_num) x hx) hgood
  let I (k : ℤ) (Q : CubeAt W k) : AN06.Geometry.Cube d :=
    (cubeCenter Q.val, ⟨L * Q.val.side, mul_pos hL (side_pos _)⟩)
  have hI (k : ℤ) (Q : CubeAt W k) :
      AN06.Geometry.cubeSet (I k Q) = closedDilate Q.val L :=
    cubeSet_eq_closedDilate Q.val hL
  let V (k : ℤ) (Q : CubeAt W k) := volume (AN06.Geometry.cubeSet (I k Q))
  have hV (k : ℤ) (Q : CubeAt W k) :
      V k Q = ENNReal.ofReal L ^ d * volume (halfOpenCube Q.val) := by
    change volume (AN06.Geometry.cubeSet (I k Q)) = _
    rw [hI,
      closedDilate_volume Q.val hL, (W.estimates k).volume_cube Q, ENNReal.ofReal_mul hL.le,
      mul_pow]
  have hVpos (k : ℤ) (Q : CubeAt W k) : 0 < V k Q := by
    rw [hV, (W.estimates k).volume_cube Q]
    exact ENNReal.mul_pos hLpos.ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (side_pos _)).ne')
  have hVtop (k : ℤ) (Q : CubeAt W k) : V k Q ≠ ⊤ :=
    ((AN06.Geometry.isCompact_cubeSet (I k Q)).measure_lt_top).ne
  let t (k : ℤ) (Q : CubeAt W k) := (M * height k) * (V k Q).toReal ^ p⁻¹
  let coeff (k : ℤ) (Q : CubeAt W k) : ℂ := if D k Q =ᵐ[volume] 0 then 0 else (t k Q : ℂ)
  let a (k : ℤ) (Q : CubeAt W k) (x : Euclidean d) : ℂ := (t k Q : ℂ)⁻¹ * D k Q x
  have hnorm (k : ℤ) (Q : CubeAt W k) :
      0 < t k Q ∧ (∀ x ∉ AN06.Geometry.cubeSet (I k Q), a k Q x = 0) ∧
        ∀ r : ℝ≥0∞, MemLp (a k Q) r volume ∧
          eLpNorm (a k Q) r volume ≤ (V k Q) ^ (r⁻¹.toReal - p⁻¹) :=
    normalize_piece (p := p) (AN06.Geometry.isCompact_cubeSet (I k Q)).measurableSet
      (hVpos k Q).ne' (hVtop k Q) (hD k Q).1
      (fun x hx => (hD k Q).2.1 x (by simpa only [← hI] using hx))
      (mul_pos hM (height_pos k)) (hD k Q).2.2.1
  have haCancel (k : ℤ) (Q : CubeAt W k) : HasVanishingMoments m (a k Q) := by
    intro α hα
    have he (x : Euclidean d) : monomial α x * a k Q x =
        (t k Q : ℂ)⁻¹ * (monomial α x * D k Q x) := by dsimp [a]; ring
    simp_rw [he, integral_const_mul, (hD k Q).2.2.2 α hα, mul_zero]
  have hcoeff (k : ℤ) (Q : CubeAt W k) :
      ‖coeff k Q‖ₑ ≤ aM * ENNReal.ofReal (height k) * volume (halfOpenCube Q.val) ^ p⁻¹ := by
    by_cases he : D k Q =ᵐ[volume] 0
    · simp [coeff, he]
    have ht := (hnorm k Q).1
    have hVreal : 0 < (V k Q).toReal := ENNReal.toReal_pos (hVpos k Q).ne' (hVtop k Q)
    rw [show coeff k Q = (t k Q : ℂ) from ite_eq_right he, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    change ENNReal.ofReal (M * height k * (V k Q).toReal ^ p⁻¹) ≤ _
    rw [ENNReal.ofReal_mul (mul_nonneg hM.le (height_pos _).le),
      ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_rpow_of_pos hVreal, ENNReal.ofReal_toReal (hVtop k Q),
      hV, ENNReal.mul_rpow_of_nonneg _ _ hpp.le]
    unfold aM
    apply le_of_eq
    ac_rfl
  have hmass := coefficient_mass_le hp W coeff aM hcoeff
  refine ⟨c, C, b, A, J, W, B, G, coeff, a, ?_, ?_, hmass, ?_, hbot, htop⟩
  · intro k Q
    have hs : ∀ᵐ x ∂volume, x ∉ AN06.Geometry.cubeSet (I k Q) → a k Q x = 0 :=
      Eventually.of_forall (hnorm k Q).2.1
    exact ⟨I k Q, hI k Q,
      ⟨Or.inr rfl, hs, (hnorm k Q).2.2 ⊤ |>.1, (hnorm k Q).2.2 ⊤ |>.2, haCancel k Q⟩,
      ⟨Or.inl rfl, hs, (hnorm k Q).2.2 2 |>.1, (hnorm k Q).2.2 2 |>.2, haCancel k Q⟩,
      hcoeff k Q⟩
  · intro k v
    have he (Q : CubeAt W k) : coeff k Q * (∫ x, v x * a k Q x ∂volume) =
        ∫ x, v x * D k Q x ∂volume := normalized_pairing (hnorm k Q).1 v
    simp_rw [he]
    exact hsum k v
  · have hpower : hardyENorm p N f ^ p = ∫⁻ x, grandMaximal N f x ^ p ∂volume := by
      rw [hardyENorm, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    rw [hpower, mul_assoc]
    exact hmass.trans (mul_le_mul_of_nonneg_left (Hmass f) bot_le)

end FourierAN06.Hardy.HardyLevelDifferences

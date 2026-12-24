import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSeams
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

open Filter Function Set
open scoped Topology NNReal ContDiff

namespace YeChenExp

open private annulusTime_cast annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem height_balance {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) (j : ℤ) :
    ((p : ℝ) + q) * annulusBaseHeight p q a b j =
      (a - b) * annulusTime p q j + ((q : ℝ) * a + (p : ℝ) * b) * j := by
  let E (j : ℤ) : ℝ :=
    ((p : ℝ) + q) * annulusBaseHeight p q a b j -
      ((a - b) * annulusTime p q j + ((q : ℝ) * a + (p : ℝ) * b) * j)
  have step (j : ℤ) : E (j + 1) = E j := by
    have hB := annulusBaseHeight_succ p q a b j
    have ht : annulusTime p q (j + 1) =
        if annulusTime p q j < q then annulusTime p q j + p else annulusTime p q j - q :=
      annulusTime_succ hp hq j
    by_cases h : annulusTime p q j < q
    · simp only [ite_eq_left h] at ht
      have hℓ : annulusSliceHeight p q a b j = a := ite_eq_left h
      dsimp [E]
      rw [ht, Nat.cast_add, Int.cast_add, Int.cast_one]
      rw [hℓ] at hB
      linear_combination ((p : ℝ) + q) * hB
    · simp only [ite_eq_right h] at ht
      have hℓ : annulusSliceHeight p q a b j = b := ite_eq_right h
      dsimp [E]
      rw [ht, Nat.cast_sub (Nat.le_of_not_gt h), Int.cast_add, Int.cast_one]
      rw [hℓ] at hB
      linear_combination ((p : ℝ) + q) * hB
  have zero : E 0 = 0 := by
    have ht : annulusTime p q 0 = 0 := by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
    simp [E, ht, annulusBaseHeight_zero]
  have all : E j = 0 := by
    induction j using Int.induction_on with
    | zero => exact zero
    | succ n ih => rwa [step]
    | pred n ih => rwa [← step (-(n : ℤ) - 1), sub_add_cancel]
  exact sub_eq_zero.mp all

theorem annulusCollisionHeight : Specs.YeChenExp.CSeams.annulusCollisionHeight_type := by
  intro p q a b hp hq j k m l ht
  let J := j + (m - l)
  let T : ℤ := returnTime p q
  have hpq : 0 < returnTime p q := Nat.add_pos_left hp _
  have hT : 0 < T := by
    change 0 < (returnTime p q : ℤ)
    exact_mod_cast hpq
  have hT' : T = (p : ℤ) + q := by
    simp [T, returnTime, Specs.YeChenExp.CReturnDef.returnTime]
  have hmod (s : ℤ) : s * (p : ℤ) ≡ (annulusTime p q s : ℤ) [ZMOD T] := by
    rw [annulusTime_cast hpq]
    exact (Int.mod_modEq _ _).symm
  have hmul : J * (p : ℤ) ≡ k * (p : ℤ) [ZMOD T] := by
    have hv : T ∣ (annulusTime p q k : ℤ) - (annulusTime p q j : ℤ) - (m - l) * p :=
      ⟨l, by rw [ht, hT']; ring⟩
    have hbase : (annulusTime p q j : ℤ) + (m - l) * p ≡
        (annulusTime p q k : ℤ) [ZMOD T] :=
      Int.modEq_iff_dvd.mpr (by convert hv using 1; ring)
    rw [show J * (p : ℤ) = j * (p : ℤ) + (m - l) * p by dsimp [J]; ring]
    exact ((hmod j).add_right _).trans (hbase.trans (hmod k).symm)
  have hperiod : T / (Int.gcd T (p : ℤ) : ℤ) = (returnSliceCount p q : ℤ) := by
    simp [T, returnSliceCount, Specs.YeChenExp.CReturnDef.returnSliceCount,
      Specs.YeChenExp.CReturnDef.returnGCD, Int.gcd_comm, Int.natCast_ediv]
  have he : annulusTime p q J = annulusTime p q k := by
    have hr : (J * (p : ℤ)) % T = (k * (p : ℤ)) % T := hmul
    apply Int.ofNat_inj.mp
    rw [annulusTime_cast hpq, annulusTime_cast hpq]
    exact hr
  refine ⟨?_, ?_⟩
  · have hd := (Int.ModEq.cancel_right_div_gcd hT hmul).dvd
    rw [hperiod] at hd
    convert hd using 1; dsimp [J]; ring
  · have hJ := height_balance hp hq a b J
    have hj := height_balance hp hq a b j
    rw [he] at hJ
    have ht' : (annulusTime p q k : ℝ) - (annulusTime p q j : ℝ) =
        (m : ℝ) * p + (l : ℝ) * q := by exact_mod_cast ht
    dsimp [J] at hJ ⊢
    push_cast at hJ
    apply mul_left_cancel₀ (show (p : ℝ) + q ≠ 0 by positivity)
    linear_combination hj - hJ - (a - b) * ht'

private theorem sliceHeight_bounds (p q : ℕ) (a b : ℝ) (j : ℤ) :
    min a b ≤ annulusSliceHeight p q a b j ∧ annulusSliceHeight p q a b j ≤ max a b := by
  change min a b ≤ (if annulusTime p q j < q then a else b) ∧
    (if annulusTime p q j < q then a else b) ≤ max a b
  split
  · exact ⟨min_le_left .., le_max_left ..⟩
  · exact ⟨min_le_right .., le_max_right ..⟩

private theorem baseHeight_strictMono {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (annulusBaseHeight p q a b) := by
  apply strictMono_int_of_lt_succ
  intro j
  have h := annulusBaseHeight_succ p q a b j
  have hpos := (lt_min ha hb).trans_le (sliceHeight_bounds p q a b j).1
  linarith

/-- A positive number of intervening steps can only be one if the gap
fits within the first slice up to an error smaller than the minimum height. -/
private theorem positive_collision_step {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {j h : ℤ} (hh : 0 < h)
    (hgap : annulusBaseHeight p q a b (j + h) - annulusBaseHeight p q a b j <
      annulusSliceHeight p q a b j + min a b) : h = 1 := by
  by_contra hn
  have hj : j + 2 ≤ j + h := by omega
  have h₂ := (baseHeight_strictMono (p := p) (q := q) ha hb).monotone hj
  have hs := (sliceHeight_bounds p q a b (j + 1)).1
  have h₀ := annulusBaseHeight_succ p q a b j
  have h₁ := annulusBaseHeight_succ p q a b (j + 1)
  rw [show j + 1 + 1 = j + 2 by ring] at h₁
  linarith

private theorem closeToIdentity_injective {F : ℂ → ℂ} {K : Set ℂ} {e : ℝ}
    (he : e < 1) (hF : ∀ z ∈ K, ∀ w ∈ K, ‖(F z - z) - (F w - w)‖ ≤ e * ‖z - w‖) :
    InjOn F K := by
  intro z hz w hw h
  have hle := hF z hz w hw
  rw [h, show F w - z - (F w - w) = -(z - w) by ring, norm_neg] at hle
  by_contra hne
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_le_of_gt (mul_lt_of_lt_one_left hpos he)) hle

private theorem closeToIdentity_nhds {F : ℂ → ℂ} {K : Set ℂ} {e : ℝ}
    (he : 0 ≤ e) (he' : e < 1)
    (hF : ∀ z ∈ K, ∀ w ∈ K, ‖(F z - z) - (F w - w)‖ ≤ e * ‖z - w‖)
    {z : ℂ} (hK : K ∈ 𝓝 z) : F '' K ∈ 𝓝 (F z) := by
  let E : ℂ → ℂ := fun w => F w - w
  let e' : ℝ≥0 := ⟨e, he⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hK
  have hz : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  refine Metric.mem_nhds_iff.mpr ⟨(1 - e) * r, mul_pos (sub_pos.mpr he') hr, ?_⟩
  intro y hy
  let G : ℂ → ℂ := fun w => y - E w
  have hG : MapsTo G (Metric.closedBall z r) (Metric.closedBall z r) := by
    intro w hw
    have hl := hF w (hball hw) z (hball hz)
    have hy' := Metric.mem_ball.mp hy
    rw [dist_eq_norm_sub] at hy'
    have hw' := Metric.mem_closedBall.mp hw
    rw [dist_eq_norm_sub] at hw'
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    calc
      ‖G w - z‖ = ‖(y - F z) - (E w - E z)‖ := by
        congr 1
        dsimp [G, E]
        ring
      _ ≤ ‖y - F z‖ + ‖E w - E z‖ := norm_sub_le _ _
      _ ≤ (1 - e) * r + e * r :=
        add_le_add hy'.le (hl.trans (mul_le_mul_of_nonneg_left hw' he))
      _ = r := by ring
  have hc : ContractingWith e' (hG.restrict G _ _) := by
    refine ⟨by exact_mod_cast he', LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    change dist (G w₁) (G w₂) ≤ e * dist (w₁ : ℂ) w₂
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    rw [show G w₁ - G w₂ = -(E w₁ - E w₂) by dsimp [G]; ring, norm_neg]
    exact hF _ (hball w₁.2) _ (hball w₂.2)
  obtain ⟨w, hw, hfix, _⟩ := ContractingWith.exists_fixedPoint' (K := e')
    (Metric.isClosed_closedBall.isComplete) hG hc hz (edist_ne_top _ _)
  have hh : G w = w := hfix
  refine ⟨w, hball hw, ?_⟩
  dsimp [G, E] at hh
  linear_combination -hh

open private rectangle_convex rectangle_compact compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

private theorem pastedChart_estimate {L R : ℂ → ℂ} {α γ s h t ε : ℝ}
    (hs : s ≤ h) (ht : h ≤ t)
    (heq : EqOn L R (returnRectangle α γ h h))
    (hL : ∀ z ∈ returnRectangle α γ s h,
      DifferentiableAt ℝ L z ∧ ‖fderiv ℝ L z - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε)
    (hR : ∀ z ∈ returnRectangle α γ h t,
      DifferentiableAt ℝ R z ∧ ‖fderiv ℝ R z - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε) :
    let F := fun z : ℂ => if z.im ≤ h then L z else R z
    ∀ z ∈ returnRectangle α γ s t, ∀ w ∈ returnRectangle α γ s t,
      ‖(F z - z) - (F w - w)‖ ≤ ε * ‖z - w‖ := by
  dsimp only
  let F := fun z : ℂ => if z.im ≤ h then L z else R z
  let E := fun z : ℂ => F z - z
  change ∀ z ∈ returnRectangle α γ s t, ∀ w ∈ returnRectangle α γ s t,
    ‖E z - E w‖ ≤ ε * ‖z - w‖
  have onLeft : EqOn F L (returnRectangle α γ s h) := fun z hz => ite_eq_left hz.2.2
  have onRight : EqOn F R (returnRectangle α γ h t) := by
    intro z hz
    by_cases hz' : z.im ≤ h
    · exact (ite_eq_left hz').trans (heq ⟨hz.1, hz.2.1, hz'⟩)
    · exact ite_eq_right hz'
  have mean {A : ℂ → ℂ} {s' t' : ℝ} (hFA : EqOn F A (returnRectangle α γ s' t'))
      (hA : ∀ z ∈ returnRectangle α γ s' t',
        DifferentiableAt ℝ A z ∧ ‖fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε)
      {z w : ℂ} (hz : z ∈ returnRectangle α γ s' t') (hw : w ∈ returnRectangle α γ s' t') :
      ‖E z - E w‖ ≤ ε * ‖z - w‖ := by
    have hd (v : ℂ) (hv : v ∈ returnRectangle α γ s' t') :
        HasFDerivAt (fun v : ℂ => A v - v)
          (fderiv ℝ A v - ContinuousLinearMap.id ℝ ℂ) v :=
      (hA v hv).1.hasFDerivAt.sub (hasFDerivAt_id v)
    dsimp [E]
    rw [hFA hz, hFA hw]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => (hd v hv).differentiableAt)
      (fun v hv => (hd v hv).fderiv.symm ▸ (hA v hv).2)
      (rectangle_convex ..) hw hz
  have ordered (z w : ℂ) (hz : z ∈ returnRectangle α γ s t)
      (hw : w ∈ returnRectangle α γ s t) (how : z.im ≤ w.im) :
      ‖E z - E w‖ ≤ ε * ‖z - w‖ := by
    by_cases hwl : w.im ≤ h
    · exact mean onLeft hL ⟨hz.1, hz.2.1, how.trans hwl⟩ ⟨hw.1, hw.2.1, hwl⟩
    by_cases hzr : h ≤ z.im
    · exact mean onRight hR ⟨hz.1, hzr, hz.2.2⟩ ⟨hw.1, hzr.trans how, hw.2.2⟩
    let path := AffineMap.lineMap (k := ℝ) z w
    have hc : Continuous (fun u : ℝ => (path u).im) :=
      Complex.continuous_im.comp (by
        simp only [path]
        fun_prop)
    have hbetween : h ∈ Icc (path 0).im (path 1).im :=
      ⟨by simpa [path] using (le_of_not_ge hzr),
        by simpa [path] using (le_of_not_ge hwl)⟩
    obtain ⟨v, hv, hV⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn hbetween
    let c := path v
    have hcR := (rectangle_convex ..).lineMap_mem hz hw hv
    have hci : c.im = h := hV
    have h₁ := mean onLeft hL (z := z) (w := c)
      ⟨hz.1, hz.2.1, le_of_not_ge hzr⟩ ⟨hcR.1, hs.trans_eq hci.symm, hci.le⟩
    have h₂ := mean onRight hR (z := c) (w := w)
      ⟨hcR.1, hci.ge, hci.trans_le ht⟩ ⟨hw.1, le_of_not_ge hwl, hw.2.2⟩
    have hnorm : ‖z - c‖ + ‖c - w‖ = ‖z - w‖ := by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, ← dist_eq_norm_sub]
      rw [show dist z c = ‖v‖ * dist z w from dist_left_lineMap z w v,
        show dist c w = ‖1 - v‖ * dist z w from dist_lineMap_right z w v,
        Real.norm_of_nonneg hv.1, Real.norm_of_nonneg (sub_nonneg.mpr hv.2)]
      ring
    calc
      ‖E z - E w‖ ≤ ‖E z - E c‖ + ‖E c - E w‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ε * ‖z - c‖ + ε * ‖c - w‖ := add_le_add h₁ h₂
      _ = ε * ‖z - w‖ := by rw [← mul_add, hnorm]
  intro z hz w hw
  rcases le_total z.im w.im with h | h
  · exact ordered z w hz hw h
  · simpa only [norm_sub_rev (E w) (E z), norm_sub_rev w z] using ordered w z hw hz h

private theorem realDerivative_translation {C : ℂ → ℂ} {z : ℂ} (hC : DifferentiableAt ℂ C z) :
    DifferentiableAt ℝ C z ∧
      ‖fderiv ℝ C z - ContinuousLinearMap.id ℝ ℂ‖ = ‖deriv C z - 1‖ := by
  have hR := hC.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨hR.differentiableAt, ?_⟩
  rw [hR.fderiv]
  have hEq : ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv C z)).restrictScalars ℝ -
      ContinuousLinearMap.id ℝ ℂ =
      ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv C z - 1)).restrictScalars ℝ := by
    ext w
    simp [mul_sub]
  change ‖((1 : ℂ →L[ℂ] ℂ).smulRight (deriv C z)).restrictScalars ℝ -
    ContinuousLinearMap.id ℝ ℂ‖ = _
  rw [hEq, ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_smulRight_apply]
  simp

private theorem interpolation_fderiv {C : ℂ → ℂ} {h ε : ℝ} {z : ℂ}
    (hh : 0 < h) (hz : z.im ∈ Icc 0 h) (hC : DifferentiableAt ℂ C (z.re : ℂ))
    (hval : ‖C z.re - ((z.re : ℂ) + (h : ℂ) * Complex.I)‖ < ε * h)
    (hder : ‖deriv C (z.re : ℂ) - 1‖ < ε) :
    let A := fun w : ℂ => (w.re : ℂ) + (w.im / h) • (C w.re - (w.re : ℂ))
    DifferentiableAt ℝ A z ∧ ‖fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ‖ < 2 * ε := by
  dsimp only
  let P := Complex.ofRealCLM.comp Complex.reCLM
  let s : ℂ →L[ℝ] ℝ := h⁻¹ • Complex.imCLM
  let D := fun w : ℂ => C (P w) - (P w + (h : ℂ) * Complex.I)
  have hD : HasFDerivAt D
      ((fderiv ℝ C (P z) - ContinuousLinearMap.id ℝ ℂ).comp P) z := by
    have hd := (hC.restrictScalars ℝ).hasFDerivAt.sub
      ((hasFDerivAt_id (𝕜 := ℝ) (P z)).add_const ((h : ℂ) * Complex.I))
    exact hd.comp z P.hasFDerivAt
  have hs (w : ℂ) : s w = w.im / h := by simp [s, div_eq_mul_inv, mul_comm]
  have hA : (fun w : ℂ => (w.re : ℂ) + (w.im / h) • (C w.re - (w.re : ℂ))) =
      fun w : ℂ => w + s w • D w := by
    funext w
    rw [hs]
    change (w.re : ℂ) + (w.im / h) • (C w.re - (w.re : ℂ)) =
      w + (w.im / h) • (C w.re - ((w.re : ℂ) + (h : ℂ) * Complex.I))
    simp only [Complex.real_smul, Complex.ofReal_div]
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    linear_combination (h : ℂ) * Complex.re_add_im w
  rw [hA]
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).add (s.hasFDerivAt.smul hD)
  refine ⟨hd.differentiableAt, ?_⟩
  change ‖fderiv ℝ (id + (s : ℂ → ℝ) • D) z - ContinuousLinearMap.id ℝ ℂ‖ < _
  rw [hd.fderiv, add_sub_cancel_left]
  have hP : ‖P‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans (by
      rw [Complex.ofRealCLM_norm, Complex.reCLM_norm, one_mul])
  have hs' : ‖s‖ = h⁻¹ := by
    rw [show s = h⁻¹ • Complex.imCLM from rfl, norm_smul,
      Complex.imCLM_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hr : ‖s z‖ ≤ 1 := by
    rw [hs, Real.norm_of_nonneg (div_nonneg hz.1 hh.le)]
    exact (div_le_one hh).mpr hz.2
  have hCd := (realDerivative_translation hC).2
  change ‖fderiv ℝ C (P z) - ContinuousLinearMap.id ℝ ℂ‖ = _ at hCd
  have ht₁ :
      ‖s z • ((fderiv ℝ C (P z) - ContinuousLinearMap.id ℝ ℂ).comp P)‖ < ε := by
    rw [norm_smul]
    apply lt_of_le_of_lt ?_ (hCd.symm ▸ hder)
    calc
      _ ≤ ‖(fderiv ℝ C (P z) - ContinuousLinearMap.id ℝ ℂ).comp P‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hr
      _ ≤ _ := (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_of_le_one_right (norm_nonneg _) hP)
  have ht₂ : ‖s.smulRight (D z)‖ < ε := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hs', ← div_eq_inv_mul]
    exact (div_lt_iff₀ hh).mpr hval
  exact (norm_add_le ..).trans_lt (by linarith)

open private sliceInterpolation interpolation_estimate holomorphic_smooth from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

set_option maxHeartbeats 500000 in
private theorem compose_derivative_estimate {A D : ℂ → ℂ} {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hA : DifferentiableAt ℝ A z)
    (hD : DifferentiableAt ℝ D (A z))
    (h₁ : ‖fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ‖ < 2 * d)
    (h₂ : ‖fderiv ℝ D (A z) - ContinuousLinearMap.id ℝ ℂ‖ < d) :
    ‖fderiv ℝ (D ∘ A) z - ContinuousLinearMap.id ℝ ℂ‖ < 5 * d := by
  let J := ContinuousLinearMap.id ℝ ℂ
  let P := fderiv ℝ A z
  let Q := fderiv ℝ D (A z)
  change ‖P - J‖ < 2 * d at h₁
  change ‖Q - J‖ < d at h₂
  have hsplit : Q.comp P - J = (Q - J).comp P + (P - J) := by
    ext w
    simp [J]
  have hnorm : ‖P‖ ≤ 1 + 2 * d := calc
    ‖P‖ = ‖(P - J) + J‖ := by rw [sub_add_cancel]
    _ ≤ ‖P - J‖ + ‖J‖ := norm_add_le (P - J) J
    _ ≤ 1 + 2 * d := by
      have hJ : ‖J‖ = 1 := ContinuousLinearMap.norm_id
      rw [hJ, add_comm 1]
      exact add_le_add_left h₁.le 1
  have hcomp : ‖(Q - J).comp P‖ ≤ d * (1 + 2 * d) :=
    (ContinuousLinearMap.opNorm_comp_le (Q - J) P).trans
      (mul_le_mul h₂.le hnorm (norm_nonneg P) hd.le)
  change ‖fderiv ℝ (D ∘ A) z - J‖ < _
  have hf : fderiv ℝ (D ∘ A) z = Q.comp P := fderiv_comp z hD hA
  rw [hf, hsplit]
  exact (norm_add_le ((Q - J).comp P) (P - J)).trans_lt
    ((add_lt_add_of_le_of_lt hcomp h₁).trans_le (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]))

private def smoothSeamCharts_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ U V : ι → Set ℂ,
      ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        (∀ j : ℤ,
          let h := annulusSliceHeight (p i) (q i) a b j
          let h' := annulusSliceHeight (p i) (q i) a b (j + 1)
          let B := annulusBaseHeight (p i) (q i) a b j
          let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
          let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i) j
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          let leftChart := fun z : ℂ => Z j z.re z.im
          let rightChart := fun z : ℂ => T (Z (j + 1) z.re (z.im - h))
          let F := fun z : ℂ => if z.im ≤ h then leftChart z else rightChart z
          EqOn leftChart rightChart (returnRectangle α γ h h) ∧
          (∀ z ∈ returnRectangle α γ 0 h, DifferentiableAt ℝ leftChart z ∧
            ‖fderiv ℝ leftChart z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
          (∀ z ∈ returnRectangle α γ h (h + h'), DifferentiableAt ℝ rightChart z ∧
            ‖fderiv ℝ rightChart z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
          (∀ z ∈ returnRectangle α γ 0 (h + h'),
            ∀ w ∈ returnRectangle α γ 0 (h + h'),
              ‖(F z - z) - (F w - w)‖ ≤ ε * ‖z - w‖) ∧
          ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
            ∃ N : Set ℂ,
              MapsTo F (returnRectangle α γ 0 (h + h')) N ∧
              Specs.YeChenExp.Base.UnivalentOn N (fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)) ∧
              ∀ z ∈ returnRectangle α γ 0 (h + h'),
                (f^[u]) (Φ z.re (↑(B + z.im))) =
                  (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j (F z))) ∧
        ∀ j : ℤ,
          let h := annulusSliceHeight (p i) (q i) a b j
          let h' := annulusSliceHeight (p i) (q i) a b (j + 1)
          let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
          let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i) j
          (∀ z ∈ returnRectangle α γ 0 h,
            ContDiffAt ℝ ⊤ (fun w : ℂ => Z j w.re w.im) z) ∧
          ∀ z ∈ returnRectangle α γ h (h + h'),
            ContDiffAt ℝ ⊤ (fun w : ℂ => T (Z (j + 1) w.re (w.im - h))) z

set_option maxHeartbeats 1200000 in
private theorem smoothSeamCharts : smoothSeamCharts_type := by
  intro ι l f I chart p q a b α γ hData hInterval
  have hData' := hData
  obtain ⟨hf, _, hIo, _, hIord, ha, hb, hpos, hcharts, hpconv, hqconv, _⟩ := hData'
  let M := max a b
  let m := min a b
  let K := returnRectangle α γ 0 (2 * M)
  have hm : 0 < m := lt_min ha hb
  have hM : 0 < M := ha.trans_le (le_max_left ..)
  have hK : IsCompact K := rectangle_compact ..
  have hKS : K ⊆ returnStrip I := fun _ hz => hInterval.2 hz.1
  obtain ⟨x₀, x₁, y₀, y₁, hRS, hKR⟩ := compact_in_rectangle hIo hIord hK hKS
  let R := returnRectangle x₀ x₁ y₀ y₁
  have hR : IsCompact R := rectangle_compact ..
  obtain ⟨ρ, hρ, hρR⟩ := hK.exists_thickening_subset_open isOpen_interior hKR
  obtain ⟨W, U, V, hW, hRW, _, hbranches, hconv, _⟩ :=
    annulusReturnBranches hData R hR hRS
  refine ⟨U, V, ?_⟩
  intro c hc ε he
  let d := min (min (ρ / 4) (ε / 8)) 1
  have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hdρ : d ≤ ρ / 4 := (min_le_left ..).trans (min_le_left ..)
  have hdε : d ≤ ε / 8 := (min_le_left ..).trans (min_le_right ..)
  have hd₁ : d ≤ 1 := min_le_right ..
  let η := d * min 1 m
  have hη : 0 < η := mul_pos hd (lt_min zero_lt_one hm)
  have hηd : η ≤ d := mul_le_of_le_one_right hd.le (min_le_left ..)
  have hηm : η ≤ d * m := mul_le_mul_of_nonneg_left (min_le_right ..) hd.le
  have hp₀ := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).1 hR hRW).2 η hη
  have hq₀ := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).2 hR hRW).2 η hη
  have hp₁ := Metric.tendstoUniformlyOn_iff.mp ((hconv 1).1 hR hRW).2 d hd
  have hq₁ := Metric.tendstoUniformlyOn_iff.mp ((hconv 1).2 hR hRW).2 d hd
  have huniv := returnIterates_univalent l f I chart p q a b hf hIo hIord hcharts hpconv hqconv
    (c + 1) (by linarith) x₀ x₁ y₀ y₁ hRS
  filter_upwards [hpos, hbranches, hp₀, hq₀, hp₁, hq₁, huniv] with i hi hbch hpa hqa hpd hqd huni
  obtain ⟨N, hRN, hN⟩ := huni
  let E := annulusSliceHeight (p i) (q i) a b
  let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i)
  let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
  let Xi := annulusIterateChart f (chart i) (p i) (q i)
  let B := annulusBaseHeight (p i) (q i) a b
  let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let A := fun j (z : ℂ) => Z j z.re z.im
  have hE (j : ℤ) : m ≤ E j ∧ E j ≤ M := sliceHeight_bounds .. 
  have hEp (j : ℤ) : 0 < E j := hm.trans_le (hE j).1
  have hTHol (j : ℤ) : D12Complex.HolomorphicOn W (T j) := by
    dsimp only [T, annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
    split
    · exact hbch.2.2.2.2.2.2.1
    · exact hbch.2.2.2.2.2.2.2
  have hTv (j : ℤ) (z : ℂ) (hz : z ∈ R) :
      ‖T j z - (z + (E j : ℂ) * Complex.I)‖ < η ∧ ‖deriv (T j) z - 1‖ < d := by
    have der (r : ℝ) : iteratedDeriv 1 (fun z : ℂ => z + (r : ℂ) * Complex.I) z = 1 := by
      rw [iteratedDeriv_one]
      exact ((hasDerivAt_id z).add_const _).deriv
    have h1 := hpa z hz
    have h2 := hqa z hz
    have h3 := hpd z hz
    have h4 := hqd z hz
    simp only [der, iteratedDeriv_one] at h3 h4
    rw [dist_comm, dist_eq_norm_sub] at h1 h2 h3 h4
    dsimp only [T, E, annulusTransition, annulusSliceHeight,
      Specs.YeChenExp.CAnnulusDef.annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split_ifs
    · exact ⟨h1, h3⟩
    · exact ⟨h2, h4⟩
  have hXiT (j : ℤ) (z : ℂ) (hz : z ∈ W) : Xi j (T j z) = Xi (j + 1) z := by
    apply annulusTransition_identity hi.1 hi.2 (hbch.2.2.2.2.1 hz) _ j
    exact image_mono (subset_inter (Subset.rfl) hbch.2.2.1) (hbch.2.2.2.2.2.1 hz)
  have hKmem {x v : ℝ} (hx : x ∈ Icc α γ) (hv : v ∈ Icc 0 (2 * M)) :
      (x : ℂ) + (v : ℂ) * Complex.I ∈ K := by
    change (x + v * Complex.I : ℂ).re ∈ Icc α γ ∧ (x + v * Complex.I : ℂ).im ∈ Icc 0 (2 * M)
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using And.intro hx hv
  have hXR {x : ℝ} (hx : x ∈ Icc α γ) : (x : ℂ) ∈ R :=
    interior_subset (hKR (by simpa using hKmem hx ⟨le_rfl, by linarith⟩))
  have hZR (z w : ℂ) (hw : w ∈ K) (hdist : ‖z - w‖ < ρ) : z ∈ R :=
    interior_subset (hρR (Metric.mem_thickening_iff.mpr ⟨w, hw, by rwa [dist_eq_norm_sub]⟩))
  have hAv (j : ℤ) {x v : ℝ} (hx : x ∈ Icc α γ) (hv : v ∈ Icc 0 (E j)) :
      ‖Z j x v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < d := by
    obtain ⟨hval, hder⟩ := hTv j _ (hXR hx)
    dsimp only [Z]
    rw [sliceInterpolation]
    exact (interpolation_estimate hm (hE j).1 hv ((hTHol j).2 _ (hRW (hXR hx)))
      hval hder hd).1
  have hAd (j : ℤ) {z : ℂ} (hz : z ∈ returnRectangle α γ 0 (E j)) :
      DifferentiableAt ℝ (A j) z ∧ ‖fderiv ℝ (A j) z - ContinuousLinearMap.id ℝ ℂ‖ < 2 * d := by
    obtain ⟨hval, hder⟩ := hTv j _ (hXR hz.1)
    have h₁ := interpolation_fderiv (hEp j) hz.2 ((hTHol j).2 _ (hRW (hXR hz.1)))
      (hval.trans_le (hηm.trans (mul_le_mul_of_nonneg_left (hE j).1 hd.le))) hder
    simpa only [A, Z, sliceInterpolation] using h₁
  have hZA (j : ℤ) {x v : ℝ} (hx : x ∈ Icc α γ) (hv : v ∈ Icc 0 (E j)) :
      Z j x v ∈ R :=
    hZR _ _ (hKmem hx ⟨hv.1, by linarith [hv.2, (hE j).2]⟩)
      ((hAv j hx hv).trans_le (by linarith))
  have hz0 (j : ℤ) (x : ℝ) : Z j x 0 = x := by simp [Z, sliceInterpolation]
  have hzt (j : ℤ) (x : ℝ) : Z j x (E j) = T j x := by
    dsimp only [Z]
    rw [sliceInterpolation]
    change (x : ℂ) + (E j / E j) • (T j x - (x : ℂ)) = _
    rw [div_self (hEp j).ne', one_smul, add_sub_cancel]
  have hcont (j : ℤ) : ContinuousOn
      (fun z : ℝ × ℝ => annulusSliceMap f (chart i) (U i) (V i) (p i) (q i) a b j z.1 z.2)
      (Icc α γ ×ˢ Icc 0 (E j)) := by
    have hZc : ContinuousOn (fun z : ℝ × ℝ => Z j z.1 z.2) (Icc α γ ×ˢ Icc 0 (E j)) := by
      intro z hz
      have h₁ : ContinuousAt (fun w : ℝ × ℝ => (w.1 : ℂ)) z := by fun_prop
      have h₂ : ContinuousAt (fun w : ℝ × ℝ => T j (w.1 : ℂ)) z :=
        ((hTHol j).2 _ (hRW (hXR hz.1))).continuousAt.comp_of_eq h₁ rfl
      simp only [Z, sliceInterpolation]
      exact (h₁.add ((show ContinuousAt (fun w : ℝ × ℝ => w.2 / E j) z from by fun_prop).smul
        (h₂.sub h₁))).continuousWithinAt
    have hXi : ContinuousOn (Xi j) N := by
      have hle : (annulusTime (p i) (q i) j : ℝ) ≤ (c + 1) * returnTime (p i) (q i) := by
        have hh := annulusTime_lt (Nat.add_pos_left hi.1 (q i)) j
        have hn : (annulusTime (p i) (q i) j : ℝ) ≤ returnTime (p i) (q i) := by exact_mod_cast hh.le
        exact hn.trans (by nlinarith [show 0 ≤ (returnTime (p i) (q i) : ℝ) by positivity])
      exact fun z hz => ((hN _ hle).1.2 _ hz).continuousAt.continuousWithinAt
    exact hXi.comp hZc (fun z hz => hRN (hZA j hz.1 hz.2))
  obtain ⟨_, hΦ⟩ := annulusGlue (f := f) (chart := chart i) (U := U i) (V := V i)
    hi.1 hi.2 ha hb hcont (by
      intro j x hx
      change Xi j (Z j x (E j)) = Xi (j + 1) (Z (j + 1) x 0)
      rw [hzt, hz0]
      exact hXiT j _ (hRW (hXR hx)))
  have smoothA (j : ℤ) (z : ℂ) (hx : z.re ∈ Icc α γ) :
      ContDiffAt ℝ ⊤ (A j) z := by
    have h₁ : ContDiffAt ℝ ⊤ (fun w : ℂ => (w.re : ℂ)) z :=
      (Complex.ofRealCLM.comp Complex.reCLM).contDiff.contDiffAt
    have h₂ : ContDiffAt ℝ ⊤ (fun w : ℂ => T j (w.re : ℂ)) z :=
      (holomorphic_smooth (hTHol j) (hRW (hXR hx))).comp z h₁
    simpa only [A, Z, sliceInterpolation, Pi.smul_apply', Complex.imCLM_apply] using
      h₁.add ((Complex.imCLM.contDiff.contDiffAt.div_const (E j)).smul (h₂.sub h₁))
  refine ⟨?_, ?_⟩
  swap
  · intro j
    refine ⟨fun z hz => smoothA j z hz.1, ?_⟩
    intro z hz
    let s := fun w : ℂ => w - (E j : ℂ) * Complex.I
    have hre (w : ℂ) : (s w).re = w.re := by
      simp [s, Complex.sub_re, Complex.mul_re]
    have him (w : ℂ) : (s w).im = w.im - E j := by
      simp [s, Complex.sub_im, Complex.mul_im]
    have hZR' : Z (j + 1) (s z).re (s z).im ∈ R := by
      apply hZA (j + 1)
      · rw [hre]
        exact hz.1
      · rw [him]
        exact ⟨sub_nonneg.mpr hz.2.1, by linarith [hz.2.2]⟩
    have h₁ := (smoothA (j + 1) (s z) (by rw [hre]; exact hz.1)).comp z
      (show ContDiffAt ℝ ⊤ s z by dsimp [s]; fun_prop)
    have h₂ := (holomorphic_smooth (hTHol j) (hRW hZR')).comp z h₁
    have hEq : T j ∘ A (j + 1) ∘ s = fun w : ℂ => T j (Z (j + 1) w.re (w.im - E j)) := by
      funext w
      simp only [A, Function.comp_apply, hre, him]
    exact hEq ▸ h₂
  intro j
  dsimp only
  let h := E j
  let h' := E (j + 1)
  let shift := fun z : ℂ => z - (h : ℂ) * Complex.I
  let G := T j ∘ A (j + 1) ∘ shift
  let F := fun z : ℂ => if z.im ≤ h then A j z else G z
  have hshift (z : ℂ) : (shift z).re = z.re ∧ (shift z).im = z.im - h := by
    simp [shift, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have hG (z : ℂ) : G z = T j (Z (j + 1) z.re (z.im - h)) := by
    simp only [G, A, comp_apply, (hshift z).1, (hshift z).2]
  have hshiftR {z : ℂ} (hz : z ∈ returnRectangle α γ h (h + h')) :
      shift z ∈ returnRectangle α γ 0 h' := by
    refine ⟨?_, ?_⟩
    · rw [show (shift z).re = z.re from (hshift z).1]
      exact hz.1
    · rw [show (shift z).im = z.im - h from (hshift z).2]
      exact ⟨sub_nonneg.mpr hz.2.1, by linarith [hz.2.2]⟩
  have hseam : EqOn (A j) G (returnRectangle α γ h h) := by
    intro z hz
    have hh : z.im = h := le_antisymm hz.2.2 hz.2.1
    change Z j z.re z.im = G z
    rw [hG, hh, sub_self, hz0]
    exact hzt j _
  have hGd (z : ℂ) (hz : z ∈ returnRectangle α γ h (h + h')) :
      DifferentiableAt ℝ G z ∧ ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ ℂ‖ < 5 * d := by
    have hAz := hAd (j + 1) (hshiftR hz)
    have hsD := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const ((h : ℂ) * Complex.I)
    have hAs : HasFDerivAt (A (j + 1) ∘ shift) (fderiv ℝ (A (j + 1)) (shift z)) z := by
      simpa using hAz.1.hasFDerivAt.comp z hsD
    have hZ := hZA (j + 1) (hshiftR hz).1 (hshiftR hz).2
    have hC := realDerivative_translation ((hTHol j).2 _ (hRW hZ))
    refine ⟨hC.1.comp z hAs.differentiableAt, ?_⟩
    apply compose_derivative_estimate hd hd₁ hAs.differentiableAt hC.1
    · exact hAs.fderiv.symm ▸ hAz.2
    · exact hC.2.trans_lt (hTv j _ hZ).2
  have hFn (z : ℂ) (hz : z ∈ returnRectangle α γ 0 (h + h')) : F z ∈ R := by
    by_cases hz' : z.im ≤ h
    · dsimp only [F]
      rw [ite_eq_left hz']
      exact hZA j hz.1 ⟨hz.2.1, hz'⟩
    · have hzR : z ∈ returnRectangle α γ h (h + h') := ⟨hz.1, le_of_not_ge hz', hz.2.2⟩
      have hsh := hshiftR hzR
      have hzK : z ∈ K := ⟨hz.1, hz.2.1, by linarith [hz.2.2, (hE j).2, (hE (j + 1)).2]⟩
      have ha₀ := hAv (j + 1) hsh.1 hsh.2
      have hrepr : ((shift z).re : ℂ) + ((shift z).im : ℂ) * Complex.I = shift z :=
        Complex.re_add_im _
      have ha₁ : ‖A (j + 1) (shift z) - shift z‖ < d := by
        change ‖Z (j + 1) (shift z).re (shift z).im - shift z‖ < d
        rwa [hrepr] at ha₀
      have hp₀ := (hTv j _ (hZA (j + 1) hsh.1 hsh.2)).1
      have hp₁ : ‖F z - z‖ < 2 * d := by
        change ‖(if z.im ≤ h then A j z else G z) - z‖ < _
        rw [ite_eq_right hz']
        calc
          _ ≤ ‖G z - (A (j + 1) (shift z) + (h : ℂ) * Complex.I)‖ +
              ‖A (j + 1) (shift z) - shift z‖ := by
            have ht := norm_sub_le_norm_sub_add_norm_sub (G z)
              (A (j + 1) (shift z) + (h : ℂ) * Complex.I) z
            convert ht using 3; dsimp [shift]; ring
          _ < 2 * d := by
            change ‖T j (A (j + 1) (shift z)) - _‖ + _ < _
            linarith
      exact hZR _ _ hzK (hp₁.trans_le (by linarith))
  have hGe : G = fun z : ℂ => T j (Z (j + 1) z.re (z.im - h)) := funext hG
  suffices hh : EqOn (A j) G (returnRectangle α γ h h) ∧
      (∀ z ∈ returnRectangle α γ 0 h, DifferentiableAt ℝ (A j) z ∧
        ‖fderiv ℝ (A j) z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
      (∀ z ∈ returnRectangle α γ h (h + h'), DifferentiableAt ℝ G z ∧
        ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
      (∀ z ∈ returnRectangle α γ 0 (h + h'), ∀ w ∈ returnRectangle α γ 0 (h + h'),
        ‖(F z - z) - (F w - w)‖ ≤ ε * ‖z - w‖) ∧
      ∀ u : ℕ, (u : ℝ) ≤ c * (returnTime (p i) (q i) : ℝ) →
        ∃ N : Set ℂ, MapsTo F (returnRectangle α γ 0 (h + h')) N ∧
          Specs.YeChenExp.Base.UnivalentOn N (fun z => (f^[u]) (Xi j z)) ∧
          ∀ z ∈ returnRectangle α γ 0 (h + h'),
            (f^[u]) (Φ z.re (↑(B j + z.im))) = (f^[u]) (Xi j (F z)) by
    dsimp only [F] at hh
    rw [hGe] at hh
    exact hh
  refine ⟨hseam, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hAd j hz).1, (hAd j hz).2.trans_le (by linarith)⟩
  · intro z hz
    exact ⟨(hGd z hz).1, (hGd z hz).2.trans_le (by linarith)⟩
  · exact pastedChart_estimate (hEp j).le (le_add_of_nonneg_right (hEp (j + 1)).le)
      hseam
      (fun z hz => ⟨(hAd j hz).1, (hAd j hz).2.le.trans (by linarith)⟩)
      (fun z hz => ⟨(hGd z hz).1, (hGd z hz).2.le.trans (by linarith)⟩)
  · intro u hu
    have htt := annulusTime_lt (Nat.add_pos_left hi.1 (q i)) j
    have htime : ((u + annulusTime (p i) (q i) j : ℕ) : ℝ) ≤
        (c + 1) * (returnTime (p i) (q i) : ℝ) := by
      have hj : (annulusTime (p i) (q i) j : ℝ) ≤ returnTime (p i) (q i) := by exact_mod_cast htt.le
      push_cast
      linarith
    refine ⟨N, fun z hz => hRN (hFn z hz), ?_, ?_⟩
    · simpa only [Xi, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
        Function.iterate_add_apply] using hN _ htime
    · intro z hz
      by_cases hz' : z.im ≤ h
      · change (f^[u]) (Φ z.re (↑(B j + z.im))) = (f^[u]) (Xi j (F z))
        rw [show F z = A j z from ite_eq_left hz']
        exact congrArg (f^[u]) (hΦ j z.re hz.1 z.im ⟨hz.2.1, hz'⟩)
      · have hzR : z ∈ returnRectangle α γ h (h + h') := ⟨hz.1, le_of_not_ge hz', hz.2.2⟩
        have hsh := hshiftR hzR
        have hB : B (j + 1) + (z.im - h) = B j + z.im := by
          have hh := annulusBaseHeight_succ (p i) (q i) a b j
          change B (j + 1) - B j = h at hh
          linarith
        change (f^[u]) (Φ z.re (↑(B j + z.im))) = (f^[u]) (Xi j (F z))
        have hEq := hΦ (j + 1) z.re hz.1 (z.im - h) (by simpa only [(hshift z).2] using hsh.2)
        change Φ z.re (↑(B (j + 1) + (z.im - h))) = Xi (j + 1) (Z (j + 1) z.re (z.im - h)) at hEq
        rw [hB] at hEq
        rw [show F z = G z from ite_eq_right hz', hG, hEq,
          hXiT j _ (hRW (hZA (j + 1) hz.1 (by simpa only [(hshift z).2] using hsh.2)))]

theorem annulusSeamCharts : Specs.YeChenExp.CSeams.annulusSeamCharts_type := by
  intro ι l f I chart p q a b α γ hData hInterval
  obtain ⟨U, V, h⟩ := smoothSeamCharts hData hInterval
  exact ⟨U, V, fun C hC ε hε => (h C hC ε hε).mono fun _ hi => hi.1⟩

open private returnSliceCount_mul annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem height_cells_finite {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < returnHeight p q a b ∧
      ∀ y : AddCircle (returnHeight p q a b), ∃ (j : ℕ) (v : ℝ), j < returnSliceCount p q ∧
        v ∈ Ico 0 (annulusSliceHeight p q a b j) ∧
        (↑(annulusBaseHeight p q a b j + v) : AddCircle (returnHeight p q a b)) = y := by
  let L := returnSliceCount p q
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b
  let E := annulusSliceHeight p q a b
  have hL : 0 < L := by
    have hm := returnSliceCount_mul p q
    change returnGCD p q * L = p + q at hm
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hm
    omega
  have hBL : B L = H := annulusBaseHeight_full hp hq a b
  have hB0 : B 0 = 0 := annulusBaseHeight_zero ..
  have hmono := baseHeight_strictMono (p := p) (q := q) ha hb
  have hH : 0 < H := by
    rw [← hBL, ← hB0]
    exact hmono (by exact_mod_cast hL)
  refine ⟨hH, ?_⟩
  let _ : Fact (0 < H) := ⟨hH⟩
  have hcover (y : ℝ) (hy : 0 ≤ y) (n : ℕ) (hn : y < B n) :
      ∃ j : ℕ, j < n ∧ y ∈ Ico (B j) (B ((j : ℤ) + 1)) := by
    induction n with
    | zero => exact ((show ¬ y < B 0 by simpa [hB0] using hy.not_gt) hn).elim
    | succ n ih =>
      by_cases h : y < B n
      · obtain ⟨j, hj, hJ⟩ := ih h
        exact ⟨j, hj.trans (Nat.lt_succ_self _), hJ⟩
      · exact ⟨n, Nat.lt_succ_self _, le_of_not_gt h, by simpa only [Nat.cast_succ] using hn⟩
  intro y
  let u := AddCircle.equivIco H 0 y
  obtain ⟨j, hjL, hj⟩ := hcover u.val u.property.1 L (by simpa [hBL] using u.property.2)
  have hstep : B (j + 1) - B j = E j := annulusBaseHeight_succ ..
  refine ⟨j, u.val - B j, hjL, ⟨sub_nonneg.mpr hj.1, ?_⟩, ?_⟩
  · linarith [hj.2]
  · rw [add_sub_cancel]
    exact AddCircle.coe_equivIco

private theorem height_cells {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < returnHeight p q a b ∧
      ∀ y : AddCircle (returnHeight p q a b), ∃ (j : ℤ) (v : ℝ),
        v ∈ Ico 0 (annulusSliceHeight p q a b j) ∧
        (↑(annulusBaseHeight p q a b j + v) : AddCircle (returnHeight p q a b)) = y := by
  obtain ⟨h, hc⟩ := height_cells_finite hp hq ha hb
  refine ⟨h, fun y => ?_⟩
  obtain ⟨j, v, _, hj, hv⟩ := hc y
  exact ⟨j, v, hj, hv⟩

private theorem height_period_class {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) {j k : ℤ}
    (h : (returnSliceCount p q : ℤ) ∣ k - j) (v : ℝ) :
    (↑(annulusBaseHeight p q a b k + v) : AddCircle (returnHeight p q a b)) =
      ↑(annulusBaseHeight p q a b j + v) := by
  let H := returnHeight p q a b
  let L : ℤ := returnSliceCount p q
  let B := annulusBaseHeight p q a b
  let C := fun s : ℤ => ((B s + v : ℝ) : AddCircle H)
  have hB := (annulusSlice_periodic hp hq id id univ univ a b).2.2.2.2.2
  have hpC : Periodic C L := by
    intro s
    change (↑(B (s + L) + v) : AddCircle H) = ↑(B s + v)
    have hs : B (s + L) = B s + H := hB s
    rw [hs, add_right_comm, AddCircle.coe_add_period]
  obtain ⟨m, hm⟩ := h
  have hk : k = j + m • L := by
    change k - j = L * m at hm
    change k = j + m * L
    linarith
  change C k = C j
  rw [hk]
  exact (hpC.zsmul m) j

private theorem slice_cover_adjacent {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) {j k m l : ℤ} {v w : ℝ}
    (hv : v ∈ Icc 0 (annulusSliceHeight p q a b j))
    (hw : w ∈ Icc 0 (annulusSliceHeight p q a b k))
    (hT : (annulusTime p q k : ℤ) - annulusTime p q j = m * (p : ℤ) + l * (q : ℤ))
    (hgap : |v - w - ((m : ℝ) * a - (l : ℝ) * b)| < min a b) :
    m - l = 0 ∨ m - l = 1 ∨ m - l = -1 := by
  obtain ⟨_, hH⟩ := annulusCollisionHeight hp hq j k m l hT
  by_cases h : 0 < m - l
  · have hg := (abs_lt.mp hgap).1
    exact Or.inr (Or.inl (positive_collision_step ha hb h (by
      rw [hH] at hg
      linarith [hv.2, hw.1])))
  by_cases h' : m - l = 0
  · exact Or.inl h'
  have hT' : (annulusTime p q j : ℤ) - annulusTime p q k =
      (-m) * (p : ℤ) + (-l) * (q : ℤ) := by linarith
  have hpos : 0 < -m - (-l) := by omega
  obtain ⟨_, hH'⟩ := annulusCollisionHeight (a := a) (b := b) hp hq k j (-m) (-l) hT'
  have hg := (abs_lt.mp hgap).2
  push_cast at hH'
  have hs := positive_collision_step ha hb hpos (by
    linarith [hw.2, hv.1, hH'])
  exact Or.inr (Or.inr (by omega))

private theorem cylinder_injective {p q : ℕ} {a b α γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (P : ℝ → AddCircle (returnHeight p q a b) → ℂ)
    (hpair : ∀ j : ℤ,
      let B := annulusBaseHeight p q a b j
      let E := annulusSliceHeight p q a b
      InjOn (fun z : ℂ => P z.re (↑(B + z.im)))
        (returnRectangle α γ 0 (E j + E (j + 1))))
    (hover : ∀ (j k : ℤ) (x x' v w : ℝ),
      x ∈ Icc α γ → x' ∈ Icc α γ →
      v ∈ Icc 0 (annulusSliceHeight p q a b j) →
      w ∈ Icc 0 (annulusSliceHeight p q a b k) →
      P x (↑(annulusBaseHeight p q a b j + v)) = P x' (↑(annulusBaseHeight p q a b k + w)) →
      ∃ m l : ℤ, (annulusTime p q k : ℤ) - annulusTime p q j = m * (p : ℤ) + l * (q : ℤ) ∧
        |v - w - ((m : ℝ) * a - (l : ℝ) * b)| < min a b) :
    Injective (annulusCylinderMap P α γ) := by
  let B := annulusBaseHeight p q a b
  let E := annulusSliceHeight p q a b
  let H := returnHeight p q a b
  let L : ℤ := returnSliceCount p q
  have hE (j : ℤ) : 0 < E j := (lt_min ha hb).trans_le (sliceHeight_bounds ..).1
  have hperiod := (annulusSlice_periodic hp hq id id univ univ a b).2.1
  have oneWay (j k : ℤ) (x x' v w : ℝ) (hx : x ∈ Icc α γ) (hx' : x' ∈ Icc α γ)
      (hv : v ∈ Icc 0 (E j)) (hw : w ∈ Icc 0 (E k)) (h : (L ∣ k - j) ∨ L ∣ k - (j + 1))
      (heq : P x (↑(B j + v)) = P x' (↑(B k + w))) :
      x = x' ∧ (↑(B j + v) : AddCircle H) = ↑(B k + w) := by
    obtain ⟨s, hs, hd⟩ : ∃ s : ℤ, (s = j ∨ s = j + 1) ∧ L ∣ k - s :=
      h.elim (fun h => ⟨j, Or.inl rfl, h⟩) (fun h => ⟨j + 1, Or.inr rfl, h⟩)
    have hEeq : E k = E s := by
      obtain ⟨n, hn⟩ := hd
      have hk : k = s + n • L := by
        change k - s = L * n at hn
        change k = s + n * L
        linarith
      exact hk.symm ▸ ((show Periodic E L from hperiod).zsmul n) s
    have hcls : (↑(B k + w) : AddCircle H) = ↑(B s + w) := height_period_class hp hq hd w
    let z : ℂ := ⟨x, v⟩
    let z' : ℂ := ⟨x', B s - B j + w⟩
    have hws : w ∈ Icc 0 (E s) := hEeq ▸ hw
    have hz : z ∈ returnRectangle α γ 0 (E j + E (j + 1)) :=
      ⟨hx, hv.1, hv.2.trans (le_add_of_nonneg_right (hE (j + 1)).le)⟩
    have hz' : z' ∈ returnRectangle α γ 0 (E j + E (j + 1)) := by
      refine ⟨hx', ?_⟩
      change B s - B j + w ∈ Icc 0 (E j + E (j + 1))
      rcases hs with hs | hs
      · rw [hs] at hws ⊢
        rw [sub_self, zero_add]
        exact ⟨hws.1, hws.2.trans (le_add_of_nonneg_right (hE (j + 1)).le)⟩
      · rw [hs] at hws ⊢
        have hstep : B (j + 1) - B j = E j := annulusBaseHeight_succ ..
        rw [hstep]
        exact ⟨add_nonneg (hE j).le hws.1, add_le_add_right hws.2 _⟩
    have hsum : B j + z'.im = B s + w := by
      change B j + (B s - B j + w) = B s + w
      ring
    have heq' : P z.re (↑(B j + z.im)) = P z'.re (↑(B j + z'.im)) := by
      rw [hsum]
      exact heq.trans (congrArg (P x') hcls)
    have hzEq := hpair j hz hz' heq'
    have hy := congrArg (fun z : ℂ => (↑(B j + z.im) : AddCircle H)) hzEq
    rw [hsum] at hy
    exact ⟨congrArg Complex.re hzEq, hy.trans hcls.symm⟩
  intro z z' h
  obtain ⟨j, v, hv, hj⟩ := (height_cells hp hq ha hb).2 z.2
  obtain ⟨k, w, hw, hk⟩ := (height_cells hp hq ha hb).2 z'.2
  change P z.1.val z.2 = P z'.1.val z'.2 at h
  rw [← hj, ← hk] at h
  have hv' : v ∈ Icc 0 (E j) := Ico_subset_Icc_self hv
  have hw' : w ∈ Icc 0 (E k) := Ico_subset_Icc_self hw
  obtain ⟨m, l, ht, hgap⟩ := hover j k _ _ v w z.1.prop z'.1.prop hv' hw' h
  have hd := (annulusCollisionHeight (a := a) (b := b) hp hq j k m l ht).1
  have hcases := slice_cover_adjacent hp hq ha hb hv' hw' ht hgap
  have hcoord : z.1.val = z'.1.val ∧ z.2 = z'.2 := by
    rw [← hj, ← hk]
    rcases hcases with hh | hh | hh
    · rw [hh, sub_zero] at hd
      exact oneWay j k _ _ v w z.1.prop z'.1.prop hv' hw' (Or.inl hd) h
    · rw [hh] at hd
      have hd' : L ∣ k - (j + 1) := by convert hd using 1; ring
      exact oneWay j k _ _ v w z.1.prop z'.1.prop hv' hw' (Or.inr hd') h
    · rw [hh] at hd
      have hd' : L ∣ j - (k + 1) := by convert dvd_neg.mpr hd using 1; ring
      obtain ⟨hx, hy⟩ := oneWay k j _ _ w v z'.1.prop z.1.prop hw' hv' (Or.inr hd') h.symm
      exact ⟨hx.symm, hy.symm⟩
  exact Prod.ext (Subtype.ext hcoord.1) hcoord.2


private theorem mkCoord_norm (x v : ℝ) :
    ‖(⟨x, v⟩ : ℂ) - ⟨x, 0⟩‖ = |v| := by
  have h : (⟨x, v⟩ : ℂ) - ⟨x, 0⟩ = (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem collision_vertical_error {z w : ℂ} {v v' d e : ℝ}
    (hz : |z.im - v| < e) (hw : |w.im - v'| < e)
    (h : ‖z - w - (d : ℂ) * Complex.I‖ < e) :
    |v - v' - d| < 3 * e := by
  have hb := (Complex.abs_im_le_norm (z - w - (d : ℂ) * Complex.I)).trans_lt h
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hb
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hw
  obtain ⟨h₅, h₆⟩ := abs_lt.mp hb
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem cylinder_open {p q : ℕ} {a b α γ ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ ε) (he' : ε < 1)
    (P : ℝ → AddCircle (returnHeight p q a b) → ℂ)
    (hpair : ∀ j : ℤ,
      let B := annulusBaseHeight p q a b j
      let E := annulusSliceHeight p q a b
      let K := returnRectangle α γ 0 (E j + E (j + 1))
      ∃ F G : ℂ → ℂ, ∃ N : Set ℂ,
        (∀ z ∈ K, ∀ w ∈ K, ‖(F z - z) - (F w - w)‖ ≤ ε * ‖z - w‖) ∧
        MapsTo F K N ∧ UnivalentOn N G ∧
        ∀ z ∈ K, P z.re (↑(B + z.im)) = G (F z)) :
    IsOpenMap (fun z : Ioo α γ × AddCircle (returnHeight p q a b) => P z.1.val z.2) := by
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b
  let E := annulusSliceHeight p q a b
  have hE (j : ℤ) : 0 < E j := (lt_min ha hb).trans_le (sliceHeight_bounds ..).1
  let P' := fun z : Ioo α γ × AddCircle H => P z.1.val z.2
  change IsOpenMap P'
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  obtain ⟨k, v, hv, hy⟩ := (height_cells hp hq ha hb).2 y
  obtain ⟨j, w, hw₀, hw₁, hy'⟩ : ∃ (j : ℤ) (w : ℝ), 0 < w ∧ w < E j + E (j + 1) ∧
      (↑(B j + w) : AddCircle H) = y := by
    rcases hv.1.lt_or_eq with h | h
    · exact ⟨k, v, h, hv.2.trans_le (le_add_of_nonneg_right (hE (k + 1)).le), hy⟩
    · let j := k - 1
      have hj : j + 1 = k := sub_add_cancel k 1
      have hstep : B j + E j = B k := by
        have h : B (j + 1) - B j = E j := annulusBaseHeight_succ ..
        rw [hj] at h
        linarith
      refine ⟨j, E j, hE j, lt_add_of_pos_right _ (hE _), ?_⟩
      rw [hstep]
      change (↑(B k + v) : AddCircle H) = y at hy
      rwa [h.symm, add_zero] at hy
  obtain ⟨F, G, N, hest, hFN, hG, hP⟩ := hpair j
  let z : ℂ := ⟨x.val, w⟩
  let Ω : Set ℂ := Complex.re ⁻¹' Ioo α γ
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage Complex.continuous_re
  let κ : Ω → Ioo α γ × AddCircle H := fun s => (⟨s.val.re, s.property⟩, (↑(B j + s.val.im) : AddCircle H))
  have hκ : Continuous κ :=
    (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _ |>.prodMk
      ((AddCircle.continuous_mk' H).comp (continuous_const.add
        (Complex.continuous_im.comp continuous_subtype_val)))
  let D : Set ℂ := Complex.im ⁻¹' Ioo 0 (E j + E (j + 1)) ∩
    Subtype.val '' (κ ⁻¹' S)
  have hD : IsOpen D :=
    (isOpen_Ioo.preimage Complex.continuous_im).inter
      (hΩ.isOpenEmbedding_subtypeVal.isOpenMap (κ ⁻¹' S) (hS.preimage hκ))
  have hzD : z ∈ D := by
    refine ⟨⟨hw₀, hw₁⟩, ⟨⟨z, x.property⟩, ?_, rfl⟩⟩
    change (x, (↑(B j + w) : AddCircle H)) ∈ S
    rw [hy']
    exact hxy
  have hDK : D ⊆ returnRectangle α γ 0 (E j + E (j + 1)) := by
    rintro s ⟨hs, s', _, rfl⟩
    exact ⟨Ioo_subset_Icc_self s'.property, Ioo_subset_Icc_self hs⟩
  have hFnhds : F '' D ∈ 𝓝 (F z) :=
    closeToIdentity_nhds he he' (fun s hs t ht => hest s (hDK hs) t (hDK ht))
      (hD.mem_nhds hzD)
  have hm : F z ∈ N := hFN (hDK hzD)
  have han : AnalyticAt ℂ G (F z) :=
    (show DifferentiableOn ℂ G N from fun s hs => (hG.1.2 s hs).differentiableWithinAt)
      |>.analyticOnNhd hG.1.1 (F z) hm
  have hop : 𝓝 (G (F z)) ≤ map G (𝓝 (F z)) := by
    rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
    · have hn := deriv_ne_zero_of_univalent hG hm
      have heq : G =ᶠ[𝓝 (F z)] (fun _ : ℂ => G (F z)) := hconst
      exact (hn (by rw [heq.deriv_eq, deriv_const])).elim
    · exact hopen
  have hxEq : G (F z) = P' (x, y) := by
    rw [← hP z (hDK hzD)]
    change P x.val (↑(B j + w)) = P x.val y
    rw [hy']
  change P' '' S ∈ 𝓝 (P' (x, y))
  rw [← hxEq]
  refine mem_of_superset (hop (mem_map_iff_exists_image.mpr ⟨_, hFnhds, Subset.rfl⟩)) ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨s', hs', hr⟩ := hs.2
  refine ⟨κ s', hs', ?_⟩
  rw [← hP s (hDK hs), ← hr]

private theorem increasing_chart_tangent {d v w : ℂ}
    (hd : d ≠ 0) (hv : 0 < v.im) (hw : 0 < w.im) :
    v * d ≠ 0 ∧ w * d ≠ 0 ∧
      NormedSpace.normalize (v * d) ≠ -NormedSpace.normalize (w * d) := by
  have hv' : v * d ≠ 0 := mul_ne_zero (fun h => by simp [h] at hv) hd
  have hw' : w * d ≠ 0 := mul_ne_zero (fun h => by simp [h] at hw) hd
  refine ⟨hv', hw', ?_⟩
  intro he
  let r := ‖v * d‖⁻¹
  let s := ‖w * d‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv')
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr hw')
  change r • (v * d) = -(s • (w * d)) at he
  simp only [Complex.real_smul, ← mul_assoc, ← neg_mul] at he
  have hi := congrArg Complex.im (mul_right_cancel₀ hd he)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im, Complex.neg_re, zero_mul, neg_zero, add_zero] at hi
  linarith [mul_pos hr hv, mul_pos hs hw]

private theorem upward_derivative {A : ℂ → ℂ} {z : ℂ} {ε H : ℝ}
    (hH : 0 < H) (hε : ε < 1)
    (hA : ‖fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ‖ < ε) :
    0 < ((fderiv ℝ A z) ((H : ℂ) * Complex.I)).im := by
  let v := (H : ℂ) * Complex.I
  let D := fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ
  have hv : v.im = H := by simp [v, Complex.mul_im]
  have hn : ‖v‖ = H := by simp [v, Complex.norm_real, Real.norm_of_nonneg hH.le]
  have hb := (Complex.abs_im_le_norm (D v)).trans (D.le_opNorm v)
  rw [hn] at hb
  have hh : ‖D‖ * H < H := (mul_lt_mul_of_pos_right (hA.trans hε) hH).trans_eq (one_mul _)
  have hsub : (D v).im = (fderiv ℝ A z v).im - v.im := by simp [D, Complex.sub_im]
  rw [hsub, hv] at hb
  linarith [(neg_le_abs _).trans_lt (hb.trans_lt hh)]

private theorem regular_section_at {H x t v h h' ε : ℝ} {Q : ℝ → ℂ}
    {A D G : ℂ → ℂ} {N : Set ℂ}
    (hH : 0 < H) (hε : ε < 1) (hv₀ : 0 < v) (hvh : v ≤ h) (hh' : 0 < h')
    (hG : UnivalentOn N G) (hN : A ⟨x, v⟩ ∈ N)
    (hA : ContDiffAt ℝ ⊤ A ⟨x, v⟩)
    (hAd : ‖fderiv ℝ A ⟨x, v⟩ - ContinuousLinearMap.id ℝ ℂ‖ < ε)
    (hD : v = h → ContDiffAt ℝ ⊤ D ⟨x, v⟩ ∧
      ‖fderiv ℝ D ⟨x, v⟩ - ContinuousLinearMap.id ℝ ℂ‖ < ε ∧ D ⟨x, v⟩ = A ⟨x, v⟩)
    (hQ : ∀ s : ℝ, v + H * (s - t) ∈ Icc 0 (h + h') →
      Q s = G (if v + H * (s - t) ≤ h then A ⟨x, v + H * (s - t)⟩
        else D ⟨x, v + H * (s - t)⟩))
    (hSame : ∀ s : ℝ, v = h → v + H * (s - t) = h →
      A ⟨x, v + H * (s - t)⟩ = D ⟨x, v + H * (s - t)⟩) :
    (v < h → ContDiffAt ℝ ⊤ Q t) ∧
      ∃ (δ : ℝ) (l r : ℝ → ℂ), 0 < δ ∧
        ContDiffOn ℝ ∞ l (Ioo (t - δ) (t + δ)) ∧
        ContDiffOn ℝ ∞ r (Ioo (t - δ) (t + δ)) ∧
        EqOn l Q (Icc (t - δ) t) ∧ EqOn r Q (Icc t (t + δ)) ∧
        deriv l t ≠ 0 ∧ deriv r t ≠ 0 ∧
        NormedSpace.normalize (deriv l t) ≠ -NormedSpace.normalize (deriv r t) := by
  let z : ℂ := ⟨x, v⟩
  let W := fun s : ℝ => v + H * (s - t)
  let line := fun s : ℝ => (⟨x, W s⟩ : ℂ)
  have hl : line t = z := by simp [line, W, z]
  have line' : HasDerivAt line ((H : ℂ) * Complex.I) t := by
    have hs : HasDerivAt W H t := by
      simpa [W] using ((((hasDerivAt_id t).sub_const t).const_mul H).const_add v)
    have h := ((hs.ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
    have heq : (fun s => (x : ℂ) + (W s : ℂ) * Complex.I) = line := by
      funext s
      apply Complex.ext <;> simp [line, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    exact heq ▸ h
  have hline : ContDiffAt ℝ ⊤ line t := by
    have heq : line = fun s => (x : ℂ) + (W s : ℂ) * Complex.I := by
      funext s
      exact (Complex.re_add_im (line s)).symm
    rw [heq]
    have hw : ContDiff ℝ ⊤ W := by dsimp [W]; fun_prop
    exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hw).mul contDiff_const)).contDiffAt
  let R := if v < h then A else D
  have hR : ContDiffAt ℝ ⊤ R z ∧
      ‖fderiv ℝ R z - ContinuousLinearMap.id ℝ ℂ‖ < ε ∧ R z = A z := by
    by_cases h : v < h
    · simpa only [R, ite_eq_left h, and_true] using And.intro hA hAd
    · simpa only [R, ite_eq_right h] using hD (le_antisymm hvh (le_of_not_gt h))
  let L₀ := A ∘ line
  let R₀ := R ∘ line
  let L := G ∘ L₀
  let U := G ∘ R₀
  have htL : L₀ t = A z := congrArg A hl
  have htR : R₀ t = A z := (congrArg R hl).trans hR.2.2
  have hLs : ContDiffAt ℝ ⊤ L₀ t := by
    apply ContDiffAt.comp t ?_ hline
    rw [hl]
    exact hA
  have hRs : ContDiffAt ℝ ⊤ R₀ t := by
    apply ContDiffAt.comp t ?_ hline
    rw [hl]
    exact hR.1
  have hGs := holomorphic_smooth hG.1 hN
  have hLs' : ContDiffAt ℝ ⊤ L t := by
    apply ContDiffAt.comp t ?_ hLs
    rw [htL]
    exact hGs
  have hRs' : ContDiffAt ℝ ⊤ U t := by
    apply ContDiffAt.comp t ?_ hRs
    rw [htR]
    exact hGs
  have dL : 0 < (deriv L₀ t).im := by
    have hd := (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t line' hl.symm
    rw [show deriv L₀ t = _ from hd.deriv]
    exact upward_derivative hH hε hAd
  have dR : 0 < (deriv R₀ t).im := by
    have hd := (hR.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t line' hl.symm
    rw [show deriv R₀ t = _ from hd.deriv]
    exact upward_derivative hH hε hR.2.1
  have hnz := deriv_ne_zero_of_univalent hG hN
  have hu₁ := deriv.scomp_of_eq t (hG.1.2 _ hN) (hLs.differentiableAt (by simp)) htL.symm
  have hu₂ := deriv.scomp_of_eq t (hG.1.2 _ hN) (hRs.differentiableAt (by simp)) htR.symm
  have hreg : deriv L t ≠ 0 ∧ deriv U t ≠ 0 ∧
      NormedSpace.normalize (deriv L t) ≠ -NormedSpace.normalize (deriv U t) := by
    dsimp only [L, U]
    rw [hu₁, hu₂, smul_eq_mul, smul_eq_mul, htL, htR]
    exact increasing_chart_tangent hnz dL dR
  let bound := if v < h then h else h + h'
  have hb : v < bound := by
    by_cases hc : v < h
    · simpa only [bound, ite_eq_left hc] using hc
    · simpa only [bound, ite_eq_right hc] using hvh.trans_lt (lt_add_of_pos_right _ hh')
  have hball : W ⁻¹' Ioo 0 bound ∈ 𝓝 t := by
    apply (show Continuous W by dsimp [W]; fun_prop).continuousAt.preimage_mem_nhds
    exact isOpen_Ioo.mem_nhds (by simpa [W] using And.intro hv₀ hb)
  have heng (s : ℝ) (hs : W s ∈ Ioo 0 bound) :
      (s ≤ t → L s = Q s) ∧ (t ≤ s → U s = Q s) := by
    have hbw : bound ≤ h + h' := by
      dsimp [bound]
      split
      · linarith
      · exact le_rfl
    have hh : W s ∈ Icc 0 (h + h') := ⟨hs.1.le, hs.2.le.trans hbw⟩
    rw [hQ s hh]
    change (s ≤ t → G (A (line s)) = G (if W s ≤ h then A (line s) else D (line s))) ∧
      (t ≤ s → G (R (line s)) = G (if W s ≤ h then A (line s) else D (line s)))
    constructor
    · intro hs'
      have hval : W s ≤ h := by dsimp [W]; nlinarith
      rw [ite_eq_left hval]
    · intro hs'
      by_cases hv : v < h
      · have hval : W s ≤ h := hs.2.le.trans_eq (ite_eq_left hv)
        rw [ite_eq_left hval, show R = A from ite_eq_left hv]
      · have hV := le_antisymm hvh (le_of_not_gt hv)
        have hval : h ≤ W s := by dsimp [W]; nlinarith
        rw [show R = D from ite_eq_right hv]
        rcases hval.lt_or_eq with hlt | heq
        · rw [ite_eq_right (not_le_of_gt hlt)]
        · rw [ite_eq_left heq.ge]
          exact congrArg G (hSame s hV heq.symm).symm
  refine ⟨?_, ?_⟩
  · intro hv
    apply hLs'.congr_of_eventuallyEq
    filter_upwards [hball] with s hs
    have hc : W s < h := hs.2.trans_eq (ite_eq_left hv)
    have hb' : W s ≤ h + h' := hc.le.trans (le_add_of_nonneg_right hh'.le)
    rw [hQ s ⟨hs.1.le, hb'⟩]
    change G (if W s ≤ h then A (line s) else D (line s)) = G (A (line s))
    rw [ite_eq_left hc.le]
  · obtain ⟨S, hS, hLS⟩ := hLs'.contDiffOn (m := ∞) le_top (by simp)
    obtain ⟨S', hS', hRS⟩ := hRs'.contDiffOn (m := ∞) le_top (by simp)
    obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (inter_mem hS hS') hball)
    have hRball : Icc (t - r) (t + r) ⊆ Metric.closedBall t r := by
      intro s hs
      rw [Real.closedBall_eq_Icc]
      exact hs
    refine ⟨r, L, U, hr, hLS.mono (fun s hs => (hrsub (hRball (Ioo_subset_Icc_self hs))).1.1),
      hRS.mono (fun s hs => (hrsub (hRball (Ioo_subset_Icc_self hs))).1.2), ?_, ?_, hreg⟩
    · intro s hs
      exact (heng s (hrsub (hRball ⟨hs.1, hs.2.trans (by linarith)⟩)).2).1 hs.2
    · intro s hs
      exact (heng s (hrsub (hRball ⟨(by linarith [hs.1]), hs.2⟩)).2).2 hs.1

set_option maxHeartbeats 1000000 in
private theorem cylinder_regular {p q : ℕ} {a b α γ ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (he : ε < 1)
    (P : ℝ → AddCircle (returnHeight p q a b) → ℂ)
    (hEmb : Topology.IsEmbedding (annulusCylinderMap P α γ))
    (hpair : ∀ j : ℤ,
      let B := annulusBaseHeight p q a b j
      let E := annulusSliceHeight p q a b
      let K := returnRectangle α γ 0 (E j + E (j + 1))
      ∃ A D G : ℂ → ℂ, ∃ N : Set ℂ,
        let F := fun z : ℂ => if z.im ≤ E j then A z else D z
        EqOn A D (returnRectangle α γ (E j) (E j)) ∧
        (∀ z ∈ returnRectangle α γ 0 (E j), ContDiffAt ℝ ⊤ A z ∧
          ‖fderiv ℝ A z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
        (∀ z ∈ returnRectangle α γ (E j) (E j + E (j + 1)), ContDiffAt ℝ ⊤ D z ∧
          ‖fderiv ℝ D z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
        MapsTo F K N ∧ UnivalentOn N G ∧
        ∀ z ∈ K, P z.re (↑(B + z.im)) = G (F z)) :
    ∀ x ∈ Icc α γ, ∃ c : Specs.YeChenExp.JordanSides.RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) =
        P x (↑(returnHeight p q a b * t)) := by
  classical
  intro x hx
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b
  let E := annulusSliceHeight p q a b
  let L := returnSliceCount p q
  have hE (j : ℤ) : 0 < E j := (lt_min ha hb).trans_le (sliceHeight_bounds ..).1
  obtain ⟨hH, hcells⟩ := height_cells_finite hp hq ha hb
  let C := Specs.YeChenExp.JordanSides.ParameterCircle
  have hH₀ : H ≠ 0 := hH.ne'
  let κ : C ≃ₜ AddCircle H := AddCircle.homeomorphAddCircle (1 : ℝ) H one_ne_zero hH₀
  have hκ (t : ℝ) : κ (t : C) = (↑(H * t) : AddCircle H) := by
    change AddCircle.homeomorphAddCircle (1 : ℝ) H one_ne_zero hH₀ (t : AddCircle (1 : ℝ)) = _
    simp [mul_comm]
  let enc : C → Icc α γ × AddCircle H := fun t => (⟨x, hx⟩, κ t)
  let c : C(C, ℂ) := ⟨fun t => P x (κ t), by
    change Continuous (annulusCylinderMap P α γ ∘ enc)
    exact hEmb.continuous.comp (continuous_const.prodMk κ.continuous)⟩
  have hinj : Injective c := by
    intro s t hst
    have h : enc s = enc t := hEmb.injective hst
    exact κ.injective (congrArg Prod.snd h)
  let Q := Specs.YeChenExp.JordanSides.lift c
  have hQ (t : ℝ) : Q t = P x (↑(H * t)) := congrArg (P x) (hκ t)
  let joins : Finset C := (Finset.range L).image (fun j : ℕ => (↑(B j / H) : C))
  have hjoin (k : ℕ) (hk : k < L) (t : ℝ)
      (ht : (↑(B k) : AddCircle H) = ↑(H * t)) : (t : C) ∈ joins := by
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_range.mpr hk, κ.injective ?_⟩
    rw [hκ, hκ, show H * (B k / H) = B k by field_simp [hH₀]]
    exact ht
  have hAt (j : ℤ) (t v : ℝ) (hv₀ : 0 < v) (hv : v ≤ E j)
      (hy : (↑(B j + v) : AddCircle H) = ↑(H * t)) :
      (v < E j → ContDiffAt ℝ ⊤ Q t) ∧
      ∃ (δ : ℝ) (l r : ℝ → ℂ), 0 < δ ∧
        ContDiffOn ℝ ∞ l (Ioo (t - δ) (t + δ)) ∧
        ContDiffOn ℝ ∞ r (Ioo (t - δ) (t + δ)) ∧
        EqOn l Q (Icc (t - δ) t) ∧ EqOn r Q (Icc t (t + δ)) ∧
        deriv l t ≠ 0 ∧ deriv r t ≠ 0 ∧
        NormedSpace.normalize (deriv l t) ≠ -NormedSpace.normalize (deriv r t) := by
    obtain ⟨A, D, G, N, hj, hA, hD, hFN, hG, hP⟩ := hpair j
    let z : ℂ := ⟨x, v⟩
    have hAz : z ∈ returnRectangle α γ 0 (E j) := ⟨hx, hv₀.le, hv⟩
    have hKz : z ∈ returnRectangle α γ 0 (E j + E (j + 1)) :=
      ⟨hx, hv₀.le, hv.trans (le_add_of_nonneg_right (hE _).le)⟩
    have hzN := hFN hKz
    change (if v ≤ E j then A z else D z) ∈ N at hzN
    rw [ite_eq_left hv] at hzN
    refine regular_section_at hH he hv₀ hv (hE (j + 1)) hG hzN (hA z hAz).1 (hA z hAz).2
      (fun h => ?_) (fun s hs => ?_) (fun s _ hs => hj ⟨hx, hs.ge, hs.le⟩)
    · have hz₁ : z ∈ returnRectangle α γ (E j) (E j + E (j + 1)) :=
        ⟨hx, h.ge, h.trans_le (le_add_of_nonneg_right (hE _).le)⟩
      exact ⟨(hD z hz₁).1, (hD z hz₁).2, (hj ⟨hx, h.ge, h.le⟩).symm⟩
    · let w : ℂ := ⟨x, v + H * (s - t)⟩
      have hw : w ∈ returnRectangle α γ 0 (E j + E (j + 1)) := ⟨hx, hs⟩
      have hpar : (↑(B j + w.im) : AddCircle H) = ↑(H * s) := by
        change (↑(B j + (v + H * (s - t))) : AddCircle H) = _
        rw [← add_assoc, AddCircle.coe_add, hy, ← AddCircle.coe_add,
          show H * t + H * (s - t) = H * s by ring]
      rw [hQ, ← hpar]
      exact hP w hw
  refine ⟨⟨c, hinj, joins, ?_, ?_⟩, hQ⟩
  · intro t ht
    obtain ⟨k, v, hk, hv, hy⟩ := hcells (↑(H * t) : AddCircle H)
    have hv' : 0 < v := by
      by_contra! hv'
      have hv0 : v = 0 := le_antisymm hv' hv.1
      exact ht (hjoin k hk t (by simpa only [hv0, add_zero] using hy))
    exact ((hAt (k : ℤ) t v hv' hv.2.le hy).1 hv.2).of_le le_top
  · intro t
    obtain ⟨k, v, _, hv, hy⟩ := hcells (↑(H * t) : AddCircle H)
    rcases hv.1.lt_or_eq with h | h
    · exact (hAt (k : ℤ) t v h hv.2.le hy).2
    · let j := (k : ℤ) - 1
      have hj : j + 1 = (k : ℤ) := sub_add_cancel _ _
      have hstep : B j + E j = B k := by
        have h : B (j + 1) - B j = E j := annulusBaseHeight_succ ..
        rw [hj] at h
        linarith
      apply (hAt j t (E j) (hE j) le_rfl ?_).2
      rw [hstep]
      simpa only [← h, add_zero] using hy

set_option maxHeartbeats 1200000 in
theorem annulusSeams : Specs.YeChenExp.CSeams.annulusSeams_type := by
  intro ι l f I chart p q a b α γ hData hInterval
  obtain ⟨U, V, hCharts⟩ := smoothSeamCharts hData hInterval
  refine ⟨U, V, ?_⟩
  intro C hC
  obtain ⟨hf, _, hIo, _, hIord, ha, hb, hpos, hcharts, hpc, hqc, hov⟩ := hData
  let m := min a b
  let M := max a b
  let K := returnRectangle α γ 0 M
  have hm : 0 < m := lt_min ha hb
  have hM : 0 < M := ha.trans_le (le_max_left ..)
  have hK : IsCompact K := rectangle_compact ..
  have hKS : K ⊆ returnStrip I := fun _ z => hInterval.2 z.1
  obtain ⟨x₀, x₁, y₀, y₁, hRS, hKR⟩ := compact_in_rectangle hIo hIord hK hKS
  let R := returnRectangle x₀ x₁ y₀ y₁
  obtain ⟨ρ, hρ, hρR⟩ := hK.exists_thickening_subset_open isOpen_interior hKR
  let d := min ρ (m / 4)
  have hd : 0 < d := lt_min hρ (by positivity)
  have hdρ : d ≤ ρ := min_le_left ..
  have hdm : d ≤ m / 4 := min_le_right ..
  let ε := min (1 / 2) (d / (M + 1))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : ε < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hεM : ε * M < d := by
    have hlt : ε * (M + 1) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  obtain ⟨_, hOverlap⟩ := returnOverlap_extended l f I chart p q a b hIo hIord hpos
    hcharts hpc hqc hov (C + 1) (by linarith) (rectangle_compact x₀ x₁ y₀ y₁) hRS
  filter_upwards [hpos, hCharts C hC ε hε, hOverlap d hd] with i hi ⟨hch, hsmooth⟩ hcollision
  let H := returnHeight (p i) (q i) a b
  let E := annulusSliceHeight (p i) (q i) a b
  let B := annulusBaseHeight (p i) (q i) a b
  let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
  let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i)
  let Xi := annulusIterateChart f (chart i) (p i) (q i)
  let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let A := fun j (z : ℂ) => Z j z.re z.im
  let F := fun j (z : ℂ) =>
    if z.im ≤ E j then A j z else T j (Z (j + 1) z.re (z.im - E j))
  have hE (j : ℤ) : 0 < E j := hm.trans_le (sliceHeight_bounds ..).1
  have hbox (j : ℤ) :
      returnRectangle α γ 0 (E j) ⊆ returnRectangle α γ 0 (E j + E (j + 1)) :=
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans (le_add_of_nonneg_right (hE (j + 1)).le)⟩
  have hF (j : ℤ) (z : ℂ) (hz : z ∈ returnRectangle α γ 0 (E j)) :
      F j z = Z j z.re z.im := ite_eq_left hz.2.2
  have hlocal (j : ℤ) (u : ℕ) (hu : (u : ℝ) ≤ C * returnTime (p i) (q i)) :
      ∃ N : Set ℂ, MapsTo (F j) (returnRectangle α γ 0 (E j + E (j + 1))) N ∧
        Specs.YeChenExp.Base.UnivalentOn N (fun z => (f^[u]) (Xi j z)) ∧
        ∀ z ∈ returnRectangle α γ 0 (E j + E (j + 1)),
          (f^[u]) (Φ z.re (↑(B j + z.im))) = (f^[u]) (Xi j (F j z)) :=
    (hch j).2.2.2.2 u hu
  have hzero : (0 : ℝ) ≤ C * returnTime (p i) (q i) := by positivity
  have hφ (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      Φ x (↑(B j + v)) = Xi j (Z j x v) := by
    obtain ⟨_, _, _, hh⟩ := hlocal j 0 (by simpa using hzero)
    have hz : (⟨x, v⟩ : ℂ) ∈ returnRectangle α γ 0 (E j) := ⟨hx, hv⟩
    have heq := hh _ (hbox j hz)
    rw [hF j _ hz] at heq
    simpa only [iterate_zero, id_eq] using heq
  have hcont : Continuous (annulusCylinderMap Φ α γ) := by
    apply (annulusGlue hi.1 hi.2 ha hb ?_ ?_).1
    · intro j
      obtain ⟨N, hN, hXi, _⟩ := hlocal j 0 (by simpa using hzero)
      have hZD : ∀ z ∈ returnRectangle α γ 0 (E j), DifferentiableAt ℝ (A j) z :=
        fun z hz => ((hch j).2.1 z hz).1
      have hZc : ContinuousOn (A j) (returnRectangle α γ 0 (E j)) :=
        fun z hz => (hZD z hz).continuousAt.continuousWithinAt
      let coord := Complex.equivRealProdCLM.symm
      have hc' : ContinuousOn (fun z : ℝ × ℝ => coord z) (Icc α γ ×ˢ Icc 0 (E j)) :=
        coord.continuous.continuousOn
      have hm' : MapsTo coord (Icc α γ ×ˢ Icc 0 (E j)) (returnRectangle α γ 0 (E j)) :=
        fun _ hz => hz
      have hZ : MapsTo (A j) (returnRectangle α γ 0 (E j)) N := by
        intro z hz
        change Z j z.re z.im ∈ N
        rw [← hF j z hz]
        exact hN (hbox j hz)
      have hXi' : ContinuousOn (Xi j) N := by
        intro z hz
        simpa only [iterate_zero, id_eq] using (hXi.1.2 z hz).continuousAt.continuousWithinAt
      exact (hXi'.comp hZc hZ).comp hc' hm'
    · intro j x hx
      change Xi j (Z j x (E j)) = Xi (j + 1) (Z (j + 1) x 0)
      have hstep : B j + E j = B (j + 1) + 0 := by
        have hs : B (j + 1) - B j = E j := annulusBaseHeight_succ ..
        linarith
      rw [← hφ j x hx (E j) ⟨(hE j).le, le_rfl⟩,
        ← hφ (j + 1) x hx 0 ⟨le_rfl, (hE (j + 1)).le⟩, hstep]
  have hZclose (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      ‖Z j x v - (⟨x, v⟩ : ℂ)‖ < d := by
    let z : ℂ := ⟨x, v⟩
    let z₀ : ℂ := ⟨x, 0⟩
    have hz : z ∈ returnRectangle α γ 0 (E j) := ⟨hx, hv⟩
    have hz₀ : z₀ ∈ returnRectangle α γ 0 (E j) := ⟨hx, le_rfl, (hE j).le⟩
    have he : F j z₀ = z₀ := by
      rw [hF j z₀ hz₀]
      change Z j x 0 = z₀
      dsimp [Z]
      rw [sliceInterpolation, zero_div, zero_smul, add_zero]
      exact Complex.ext rfl rfl
    have h := (hch j).2.2.2.1 z (hbox j hz) z₀ (hbox j hz₀)
    change ‖(F j z - z) - (F j z₀ - z₀)‖ ≤ ε * ‖z - z₀‖ at h
    rw [hF j z hz, he, sub_self, sub_zero] at h
    change ‖Z j x v - z‖ ≤ _ at h
    exact (h.trans (by
      rw [mkCoord_norm, abs_of_nonneg hv.1]
      exact mul_le_mul_of_nonneg_left (hv.2.trans (sliceHeight_bounds ..).2) hε.le)).trans_lt hεM
  have hZR (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      Z j x v ∈ R := by
    apply interior_subset (hρR _)
    exact Metric.mem_thickening_iff.mpr ⟨(⟨x,v⟩ : ℂ),
      ⟨hx, hv.1, hv.2.trans (sliceHeight_bounds ..).2⟩,
      by rw [dist_eq_norm_sub]; exact (hZclose j x hx v hv).trans_le hdρ⟩
  intro u hu
  dsimp only
  let P := fun x y => (f^[u]) (Φ x y)
  have hpair (j : ℤ) : InjOn (fun z : ℂ => P z.re (↑(B j + z.im)))
      (returnRectangle α γ 0 (E j + E (j + 1))) := by
    obtain ⟨N, hN, hXi, hh⟩ := hlocal j u hu
    intro z hz w hw he
    change (f^[u]) (Φ z.re (↑(B j + z.im))) = (f^[u]) (Φ w.re (↑(B j + w.im))) at he
    rw [hh z hz, hh w hw] at he
    exact closeToIdentity_injective hε' (hch j).2.2.2.1 hz hw (hXi.2 (hN hz) (hN hw) he)
  have htime (j : ℤ) : ((u + annulusTime (p i) (q i) j : ℕ) : ℝ) ≤
      (C + 1) * (returnTime (p i) (q i) : ℝ) := by
    have h := annulusTime_lt (Nat.add_pos_left hi.1 (q i)) j
    have h' : (annulusTime (p i) (q i) j : ℝ) ≤ returnTime (p i) (q i) := by exact_mod_cast h.le
    push_cast
    linarith
  have hinj := cylinder_injective hi.1 hi.2 ha hb P hpair (by
    intro j k x x' v w hx hx' hv hw he
    change (f^[u]) (Φ x (↑(B j + v))) = (f^[u]) (Φ x' (↑(B k + w))) at he
    rw [hφ j x hx v hv, hφ k x' hx' w hw] at he
    have he' : (f^[u + annulusTime (p i) (q i) j]) (chart i (Z j x v)) =
        (f^[u + annulusTime (p i) (q i) k]) (chart i (Z k x' w)) := by
      simpa only [Xi, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
        Function.iterate_add_apply] using he
    obtain ⟨s, t, _, ht, hnorm⟩ := hcollision _ _ _ _ (htime j) (htime k)
      (hZR j x hx v hv) (hZR k x' hx' w hw) he'
    have hv₀ := (Complex.abs_im_le_norm (Z j x v - (⟨x,v⟩ : ℂ))).trans_lt (hZclose j x hx v hv)
    have hw₀ := (Complex.abs_im_le_norm (Z k x' w - (⟨x',w⟩ : ℂ))).trans_lt (hZclose k x' hx' w hw)
    change |(Z j x v).im - v| < d at hv₀
    change |(Z k x' w).im - w| < d at hw₀
    refine ⟨s, t, ?_, (collision_vertical_error hv₀ hw₀ hnorm).trans_le (by linarith)⟩
    push_cast at ht
    linarith)
  have hH : 0 < H := (height_cells hi.1 hi.2 ha hb).1
  let _ : Fact (0 < H) := ⟨hH⟩
  let _ : CompactSpace (Icc α γ) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hEmb : Topology.IsEmbedding (annulusCylinderMap P α γ) :=
    ((hf.continuous.iterate u).comp hcont).isClosedEmbedding hinj |>.isEmbedding
  refine ⟨hEmb, ?_, ?_⟩
  · apply cylinder_open hi.1 hi.2 ha hb hε.le hε' P
    intro j
    obtain ⟨N, hN, hXi, hh⟩ := hlocal j u hu
    exact ⟨F j, fun z => (f^[u]) (Xi j z), N, (hch j).2.2.2.1, hN, hXi, hh⟩
  · apply cylinder_regular hi.1 hi.2 ha hb hε' P hEmb
    intro j
    obtain ⟨N, hN, hXi, hh⟩ := hlocal j u hu
    exact ⟨A j, (fun z => T j (Z (j + 1) z.re (z.im - E j))), (fun z => (f^[u]) (Xi j z)),
      N, (hch j).1, (fun z hz => ⟨(hsmooth j).1 z hz, ((hch j).2.1 z hz).2⟩),
      (fun z hz => ⟨(hsmooth j).2 z hz, ((hch j).2.2.1 z hz).2⟩), hN, hXi, hh⟩

end YeChenExp

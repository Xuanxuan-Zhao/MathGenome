import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.ClCentralizer
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.HalfplaneAutomorphisms

noncomputable section

namespace YeChenII

open Set Filter D12Complex ClCentralizerSpec
open scoped Topology
open D12Complex.HalfplaneAutomorphisms
  (RealCoefficients realFraction pair_comp pair_symm mapsTo_of_positive
    positive_biholomorphicPair denominator_ne_zero real_scalar_iff)

local notation "H" => upperHalfPlane
local notation "D" => DiskSpec.unitDisk

private theorem fraction_mul (M N : RealCoefficients) (hM : 0 < M.det) (hN : 0 < N.det)
    {z : ℂ} (hz : z ∈ H) :
    realFraction (M * N) z = realFraction M (realFraction N z) := by
  have hn := denominator_ne_zero N hN.ne' z hz
  have hm := denominator_ne_zero M hM.ne' _ (mapsTo_of_positive N hN hz)
  have hp := denominator_ne_zero (M * N) (by rw [Matrix.det_mul]; positivity) z hz
  unfold realFraction at hm ⊢
  rw [div_eq_div_iff hp hm]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [hn]
  ring

private theorem positive_product (M N : RealCoefficients) (hM : 0 < M.det)
    (hN : 0 < N.det) : 0 < (M * N).det := by
  rw [Matrix.det_mul]
  positivity

private def dilationMatrix (a : ℝ) : RealCoefficients := !![a, 0; 0, 1]
private def translationMatrix (b : ℝ) : RealCoefficients := !![1, b; 0, 1]

@[simp] private theorem det_dilationMatrix (a : ℝ) : (dilationMatrix a).det = a := by
  simp [dilationMatrix, Matrix.det_fin_two]

@[simp] private theorem det_translationMatrix (b : ℝ) : (translationMatrix b).det = 1 := by
  simp [translationMatrix, Matrix.det_fin_two]

@[simp] private theorem fraction_dilationMatrix (a : ℝ) (z : ℂ) :
    realFraction (dilationMatrix a) z = (a : ℂ) * z := by
  simp [dilationMatrix, realFraction]

@[simp] private theorem fraction_translationMatrix (b : ℝ) (z : ℂ) :
    realFraction (translationMatrix b) z = z + (b : ℂ) := by
  simp [translationMatrix, realFraction]

private theorem dilation_mapsTo (a : ℝ) (ha : 0 < a) :
    MapsTo (fun z : ℂ => (a : ℂ) * z) H H := by
  intro z hz
  change (a : ℂ) * z ∈ H
  rw [← fraction_dilationMatrix]
  exact mapsTo_of_positive (dilationMatrix a) (by simpa using ha) hz

private theorem translation_mapsTo (b : ℝ) : MapsTo (fun z : ℂ => z + (b : ℂ)) H H := by
  intro z hz
  change z + (b : ℂ) ∈ H
  rw [← fraction_translationMatrix]
  exact mapsTo_of_positive (translationMatrix b) (by simp) hz

/-- An intertwining equation on the open half-plane gives an equality of matrices up to scale. -/
private theorem intertwining_matrices {g : ℂ → ℂ} {M P Q : RealCoefficients}
    (hM : 0 < M.det) (hP : 0 < P.det) (hQ : 0 < Q.det)
    (hg : EqOn g (realFraction M) H)
    (he : EqOn (g ∘ realFraction P) (realFraction Q ∘ g) H) :
    ∃ r : ℝ, r ≠ 0 ∧ M * P = r • (Q * M) := by
  apply (real_scalar_iff (M * P) (Q * M)
    (positive_product M P hM hP).ne' (positive_product Q M hQ hM).ne').mp
  intro z hz
  rw [fraction_mul M P hM hP hz, fraction_mul Q M hQ hM hz,
    ← hg (mapsTo_of_positive P hP hz), ← hg hz]
  exact he hz

private theorem affine_fraction {M : RealCoefficients} (hM : 0 < M.det) (hc : M 1 0 = 0)
    (z : ℂ) :
    0 < M 0 0 / M 1 1 ∧
    realFraction M z = ((M 0 0 / M 1 1 : ℝ) : ℂ) * z + ((M 0 1 / M 1 1 : ℝ) : ℂ) := by
  have h : 0 < M 0 0 * M 1 1 := by simpa [Matrix.det_fin_two, hc] using hM
  have hd : M 1 1 ≠ 0 := by intro he; simp [he] at h
  refine ⟨?_, ?_⟩
  · rcases mul_pos_iff.mp h with hp | hn
    · exact div_pos hp.1 hp.2
    · exact div_pos_of_neg_of_neg hn.1 hn.2
  · simp only [realFraction, hc, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div]
    rw [add_div]
    ring

private theorem affine_slope_pos {M : RealCoefficients} (hM : 0 < M.det) (hc : M 1 0 = 0) :
    0 < M 0 0 / M 1 1 := (affine_fraction hM hc 0).1

private theorem matrix_entries {M N : RealCoefficients} {r : ℝ}
    (he : M = r • N) (i j : Fin 2) : M i j = r * N i j :=
  congrArg (fun P : RealCoefficients => P i j) he

theorem halfPlane_dilation_centralizer : halfPlane_dilation_centralizer_type := by
  intro a ha ha₁ g hg
  constructor
  · intro he
    obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification g).mp hg
    obtain ⟨r, _, hr⟩ := intertwining_matrices (P := dilationMatrix a) (Q := dilationMatrix a)
      hM (by simpa using ha) (by simpa using ha) hEq (by
        simpa only [Function.comp_def, fraction_dilationMatrix] using he)
    have h00 := matrix_entries hr 0 0
    have h01 := matrix_entries hr 0 1
    have h10 := matrix_entries hr 1 0
    have h11 := matrix_entries hr 1 1
    simp [dilationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    -- If the scalar differs from one, the diagonal entries vanish. The two
    -- off-diagonal equations would then force the dilation factor to be one.
    have hr₁ : r = 1 := by
      by_contra hn
      have hA : M 0 0 = 0 := by
        have hh : (M 0 0 * a) * (1-r) = 0 := by linear_combination h00
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (Ne.symm hn)))).resolve_right ha.ne'
      have hD : M 1 1 = 0 := by
        exact (mul_eq_zero.mp (show M 1 1 * (1-r) = 0 by linear_combination h11)).resolve_right
          (sub_ne_zero.mpr (Ne.symm hn))
      have hBC : 0 < -(M 0 1 * M 1 0) := by
        simpa [Matrix.det_fin_two, hA, hD] using hM
      have hb : M 0 1 ≠ 0 := by intro hh; simp [hh] at hBC
      have hc : M 1 0 ≠ 0 := by intro hh; simp [hh] at hBC
      have hra : r = a :=
        (sub_eq_zero.mp ((mul_eq_zero.mp (show M 1 0 * (r-a) = 0 by
          linear_combination -h10)).resolve_left hc))
      have haa : a * a = 1 := by
        subst r
        have hh : M 0 1 * (a*a-1) = 0 := by linear_combination -h01
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb)
      exact ha₁ (by nlinarith)
    subst r
    simp only [one_mul] at h01 h10
    have hb : M 0 1 = 0 := (mul_eq_zero.mp (show M 0 1 * (1-a) = 0 by
      linear_combination h01)).resolve_right (sub_ne_zero.mpr (Ne.symm ha₁))
    have hc : M 1 0 = 0 := (mul_eq_zero.mp (show M 1 0 * (a-1) = 0 by
      linear_combination h10)).resolve_right (sub_ne_zero.mpr ha₁)
    refine ⟨_, affine_slope_pos hM hc, fun z hz => ?_⟩
    rw [hEq hz, (affine_fraction hM hc z).2]
    simp [hb]
  · rintro ⟨s, _, hs⟩ z hz
    change g ((a : ℂ) * z) = (a : ℂ) * g z
    rw [hs (dilation_mapsTo a ha hz), hs hz]
    ring

theorem halfPlane_translation_centralizer : halfPlane_translation_centralizer_type := by
  intro b hb g hg
  constructor
  · intro he
    obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification g).mp hg
    obtain ⟨r, _, hr⟩ := intertwining_matrices (P := translationMatrix b) (Q := translationMatrix b)
      hM (by simp) (by simp) hEq (by
        simpa only [Function.comp_def, fraction_translationMatrix] using he)
    have h00 := matrix_entries hr 0 0
    have h01 := matrix_entries hr 0 1
    have h10 := matrix_entries hr 1 0
    have h11 := matrix_entries hr 1 1
    simp [translationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    have hc : M 1 0 = 0 := by
      by_contra hn
      have : r = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp
        (show M 1 0 * (r-1) = 0 by linear_combination -h10)).resolve_left hn))
      subst r
      simp only [one_mul] at h11
      exact hn ((mul_eq_zero.mp (show M 1 0 * b = 0 by linear_combination h11)).resolve_right hb)
    have hd : M 1 1 ≠ 0 := by
      intro hn
      simp [Matrix.det_fin_two, hc, hn] at hM
    have hr₁ : r = 1 := by
      rw [hc, zero_mul, zero_add] at h11
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show M 1 1 * (r-1) = 0 by linear_combination -h11)).resolve_left hd)
    subst r
    simp only [one_mul] at h01
    have had : M 0 0 = M 1 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (M 0 0 - M 1 1) * b = 0 by
        linear_combination h01)).resolve_right hb)
    refine ⟨M 0 1 / M 1 1, fun z hz => ?_⟩
    rw [hEq hz, (affine_fraction hM hc z).2]
    simp [had, hd]
  · rintro ⟨t, ht⟩ z hz
    change g (z + (b : ℂ)) = g z + (b : ℂ)
    rw [ht (translation_mapsTo b hz), ht hz]
    ring

theorem halfPlane_dilation_translation_distinct : halfPlane_dilation_translation_distinct_type := by
  intro a b ha ha₁ _ g hg he
  obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification g).mp hg
  obtain ⟨r, _, hr⟩ := intertwining_matrices (P := dilationMatrix a) (Q := translationMatrix b)
    hM (by simpa using ha) (by simp) hEq (by
      simpa only [Function.comp_def, fraction_dilationMatrix, fraction_translationMatrix] using he)
  have h00 := matrix_entries hr 0 0
  have h01 := matrix_entries hr 0 1
  have h10 := matrix_entries hr 1 0
  have h11 := matrix_entries hr 1 1
  simp [dilationMatrix, translationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hd : M 1 1 = 0
  · have hBC : 0 < -(M 0 1 * M 1 0) := by
      simpa [Matrix.det_fin_two, hd] using hM
    have hb : M 0 1 ≠ 0 := by intro hn; simp [hn] at hBC
    have hc : M 1 0 ≠ 0 := by intro hn; simp [hn] at hBC
    simp [hd] at h01
    have hr₁ := sub_eq_zero.mp ((mul_eq_zero.mp
      (show M 0 1 * (r-1) = 0 by linear_combination -h01)).resolve_left hb)
    subst r
    simp only [one_mul] at h10
    exact ha₁ (sub_eq_zero.mp ((mul_eq_zero.mp
      (show M 1 0 * (a-1) = 0 by linear_combination h10)).resolve_left hc))
  · have hr₁ := sub_eq_zero.mp ((mul_eq_zero.mp
      (show M 1 1 * (r-1) = 0 by linear_combination -h11)).resolve_left hd)
    subst r
    simp only [one_mul] at h10 h01
    have hc := (mul_eq_zero.mp (show M 1 0 * (a-1) = 0 by
      linear_combination h10)).resolve_right (sub_ne_zero.mpr ha₁)
    have hA : M 0 0 = 0 := by
      simp [hc] at h00
      exact (mul_eq_zero.mp (show M 0 0 * (a-1) = 0 by
        linear_combination h00)).resolve_right (sub_ne_zero.mpr ha₁)
    simp [Matrix.det_fin_two, hc, hA] at hM


private theorem pair_forward {U V : Set ℂ} {C Ci : ℂ → ℂ}
    (h : BiholomorphicPair U V C Ci) : MapsTo C U V := h.2.2.1

private theorem pair_inverse {U V : Set ℂ} {C Ci : ℂ → ℂ}
    (h : BiholomorphicPair U V C Ci) : MapsTo Ci V U := h.2.2.2.1

private theorem pair_left {U V : Set ℂ} {C Ci : ℂ → ℂ}
    (h : BiholomorphicPair U V C Ci) : LeftInvOn Ci C U := h.2.2.2.2.1

private theorem pair_right {U V : Set ℂ} {C Ci : ℂ → ℂ}
    (h : BiholomorphicPair U V C Ci) : RightInvOn Ci C V := h.2.2.2.2.2

private theorem biholo_mapsTo {U V : Set ℂ} {f : ℂ → ℂ}
    (h : IsBiholomorphism U V f) : MapsTo f U V := by
  obtain ⟨_, hp⟩ := h
  exact pair_forward hp

private theorem biholo_conjugate {U V : Set ℂ} {C Ci f : ℂ → ℂ}
    (hC : BiholomorphicPair U V C Ci) (hf : IsBiholomorphism U U f) :
    IsBiholomorphism V V (C ∘ (f ∘ Ci)) := by
  obtain ⟨_, hp⟩ := hf
  exact ⟨_, pair_comp (pair_comp (pair_symm hC) hp) hC⟩

private theorem normalForm_fixedPointFree {U : Set ℂ} {f : ℂ → ℂ}
    (h : FixedPointFreeNormalForm U f) : ¬ ∃ z ∈ U, f z = z := by
  rintro ⟨z, hz, hfix⟩
  obtain ⟨C, Ci, hp, hD | hT⟩ := h
  · obtain ⟨a, _, ha₁, he⟩ := hD
    have hcz : C z ≠ 0 := by
      have hpos : 0 < (C z).im := pair_forward hp hz
      intro hh
      simp [hh] at hpos
    have hez : C (f z) = (a : ℂ) * C z := he hz
    rw [hfix] at hez
    have hz' : ((a : ℂ) - 1) * C z = 0 := by linear_combination -hez
    have hcast := sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hcz)
    exact ha₁ (by exact_mod_cast hcast)
  · obtain ⟨b, hb, he⟩ := hT
    have hez : C (f z) = C z + (b : ℂ) := he hz
    rw [hfix] at hez
    have hcast : (b : ℂ) = 0 := by linear_combination -hez
    exact hb (by exact_mod_cast hcast)

/-- Reverse a normalizing chart specified in the direction from the model domain. -/
private theorem normalForm_of_inverse_chart {f K J : ℂ → ℂ}
    (hK : BiholomorphicPair H H K J)
    (he : (∃ a : ℝ, 0 < a ∧ a ≠ 1 ∧
      EqOn (f ∘ K) (fun z => K ((a : ℂ) * z)) H) ∨
      (∃ b : ℝ, b ≠ 0 ∧ EqOn (f ∘ K) (fun z => K (z + (b : ℂ))) H)) :
    FixedPointFreeNormalForm H f := by
  refine ⟨J, K, pair_symm hK, ?_⟩
  rcases he with ⟨a, ha, ha₁, he⟩ | ⟨b, hb, he⟩
  · refine Or.inl ⟨a, ha, ha₁, fun z hz => ?_⟩
    have hh : f (K (J z)) = K ((a : ℂ) * J z) := he (pair_inverse hK hz)
    rw [pair_right hK hz] at hh
    change J (f z) = (a : ℂ) * J z
    rw [hh, pair_left hK (dilation_mapsTo a ha (pair_inverse hK hz))]
  · refine Or.inr ⟨b, hb, fun z hz => ?_⟩
    have hh : f (K (J z)) = K (J z + (b : ℂ)) := he (pair_inverse hK hz)
    rw [pair_right hK hz] at hh
    change J (f z) = J z + (b : ℂ)
    rw [hh, pair_left hK (translation_mapsTo b (pair_inverse hK hz))]

private theorem affine_normalForm {f : ℂ → ℂ} {M : RealCoefficients}
    (hM : 0 < M.det) (hEq : EqOn f (realFraction M) H) (hc : M 1 0 = 0)
    (hfree : ¬ ∃ z ∈ H, f z = z) : FixedPointFreeNormalForm H f := by
  let a := M 0 0 / M 1 1
  let b := M 0 1 / M 1 1
  have ha : 0 < a := affine_slope_pos hM hc
  have hf (z : ℂ) (hz : z ∈ H) : f z = (a : ℂ) * z + (b : ℂ) :=
    (hEq hz).trans (affine_fraction hM hc z).2
  by_cases ha₁ : a = 1
  · have hI : Complex.I ∈ H := by simp [upperHalfPlane]
    have hb : b ≠ 0 := by
      intro h
      exact hfree ⟨Complex.I, hI, by simp [hf _ hI, ha₁, h]⟩
    have hi : BiholomorphicPair H H id id :=
      ⟨⟨isOpen_lt continuous_const Complex.continuous_im, fun _ _ => differentiableAt_id⟩,
        ⟨isOpen_lt continuous_const Complex.continuous_im, fun _ _ => differentiableAt_id⟩,
        mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨id, id, hi, Or.inr ⟨b, hb, fun z hz => by
      simpa [ha₁] using hf z hz⟩⟩
  · let r := b / (1 - a)
    have hr : a * r + b = r := by
      have hn : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha₁)
      dsimp [r]
      field_simp
      ring
    have hK := positive_biholomorphicPair (translationMatrix r) (by simp)
    apply normalForm_of_inverse_chart hK
    refine Or.inl ⟨a, ha, ha₁, fun z hz => ?_⟩
    change f (realFraction (translationMatrix r) z) =
      realFraction (translationMatrix r) ((a : ℂ) * z)
    rw [fraction_translationMatrix, fraction_translationMatrix, hf _ (translation_mapsTo r hz)]
    have hr' : (a : ℂ) * (r : ℂ) + (b : ℂ) = (r : ℂ) := by exact_mod_cast hr
    linear_combination hr'

private theorem fix_of_quadratic {M : RealCoefficients} (hM : 0 < M.det) {z : ℂ}
    (hz : z ∈ H)
    (he : (M 1 0 : ℂ) * z ^ 2 + ((M 1 1 : ℂ) - M 0 0) * z - M 0 1 = 0) :
    realFraction M z = z := by
  unfold realFraction
  rw [div_eq_iff (denominator_ne_zero M hM.ne' z hz)]
  linear_combination -he

private theorem root_equation {F : Type*} [Field F] [CharZero F] (a b c d s : F)
    (hc : c ≠ 0) (hs : s ^ 2 = (a - d)^2 + 4*b*c) :
    c * ((a - d + s) / (2*c))^2 +
      (d-a)*((a-d+s)/(2*c)) - b = 0 := by
  field_simp
  linear_combination hs

private theorem matrixFraction_normalForm {f : ℂ → ℂ} {M : RealCoefficients}
    (hM : 0 < M.det) (hEq : EqOn f (realFraction M) H)
    (hfree : ¬ ∃ z ∈ H, f z = z) : FixedPointFreeNormalForm H f := by
  by_cases hc : M 1 0 = 0
  · exact affine_normalForm hM hEq hc hfree
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  let Δ := (a - d)^2 + 4*b*c
  change c ≠ 0 at hc
  have hdet : 0 < a*d-b*c := by simpa [Matrix.det_fin_two] using hM
  -- A negative discriminant gives a root of the fixed-point equation in H.
  have hΔ : 0 ≤ Δ := by
    by_contra! hn
    let s := if 0 < c then Real.sqrt (-Δ) else -Real.sqrt (-Δ)
    have hsq : s^2 = -Δ := by
      dsimp [s]
      split <;> simp [Real.sq_sqrt (by linarith : 0 ≤ -Δ)]
    have hs : 0 < s / (2*c) := by
      by_cases hc' : 0 < c
      · exact div_pos (by simpa [s, hc'] using Real.sqrt_pos.2 (neg_pos.mpr hn)) (by positivity)
      · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hc') hc
        exact div_pos_of_neg_of_neg
          (by simpa [s, hc'] using neg_neg_of_pos (Real.sqrt_pos.2 (neg_pos.mpr hn)))
          (by linarith)
    let z : ℂ := ((a : ℂ) - d + (s : ℂ) * Complex.I) / (2*(c : ℂ))
    have hz : z ∈ H := by
      change 0 < z.im
      have ht : (2 : ℂ) * (c : ℂ) = ((2*c : ℝ) : ℂ) := by push_cast; rfl
      rw [show z = ((a : ℂ) - d + (s : ℂ) * Complex.I) / (2*(c : ℂ)) from rfl, ht, Complex.div_ofReal_im]
      simpa [Complex.add_im, Complex.sub_im, Complex.mul_im] using hs
    have hsC : ((s : ℂ) * Complex.I)^2 = ((a : ℂ)-d)^2 + 4*(b : ℂ)*c := by
      rw [mul_pow, Complex.I_sq]
      have hcst : (s : ℂ)^2 = -(((a : ℂ)-d)^2 + 4*(b : ℂ)*c) := by
        exact_mod_cast hsq
      rw [hcst]
      ring
    exact hfree ⟨z, hz, (hEq hz).trans (fix_of_quadratic hM hz
      (root_equation (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) _ (by exact_mod_cast hc) hsC))⟩
  let s := Real.sqrt Δ
  have hs : s^2 = Δ := Real.sq_sqrt hΔ
  let u := (a-d+s)/(2*c)
  let v := (a-d-s)/(2*c)
  have hu : c*u^2 + (d-a)*u-b = 0 := root_equation a b c d s hc hs
  have hv : c*v^2 + (d-a)*v-b = 0 := by
    simpa [v, sub_eq_add_neg] using root_equation a b c d (-s) hc (by simpa using hs)
  have huv : (c*u+d)*(c*v+d) = a*d-b*c := by
    dsimp [u, v]
    field_simp
    linear_combination -hs
  by_cases hz : Δ = 0
  · have hs₀ : s = 0 := by simp [s, hz]
    have hvu : v = u := by simp [u, v, hs₀]
    rw [hvu] at huv
    have hq : c*u+d ≠ 0 := by
      intro h
      rw [h, zero_mul] at huv
      linarith
    have htrace : a - c*u = c*u+d := by
      have hhu : (2*c)*u = a-d := by
        dsimp [u]
        rw [hs₀, add_zero]
        field_simp
      linear_combination -hhu
    -- The double root is the image of infinity under this coordinate.
    let K : RealCoefficients := !![u, -1; 1, 0]
    have hK : 0 < K.det := by simp [K, Matrix.det_fin_two]
    let t := -c/(c*u+d)
    have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hq
    have hmat : M * K = (c*u+d) • (K * translationMatrix t) := by
      have htq : (c*u+d)*t = -c := by
        dsimp [t]
        field_simp
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K, translationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
        | linear_combination -hu
        | linear_combination -htrace - u * htq
        | rfl
        | linear_combination -htq
    apply normalForm_of_inverse_chart (positive_biholomorphicPair K hK)
    apply Or.inr
    refine ⟨t, ht, fun z hz' => ?_⟩
    change f (realFraction K z) = realFraction K (z + (t : ℂ))
    rw [hEq (mapsTo_of_positive K hK hz'), ← fraction_mul M K hM hK hz',
      ← fraction_translationMatrix, ← fraction_mul K (translationMatrix t) hK (by simp) hz']
    exact (real_scalar_iff _ _ (positive_product M K hM hK).ne'
      (positive_product K (translationMatrix t) hK (by simp)).ne').2 ⟨_, hq, hmat⟩ hz'
  · have hs' : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne hΔ (Ne.symm hz))
    let t := u-v
    have ht : t ≠ 0 := by
      intro ht₀
      have he : (2*c)*(u-v) = 2*s := by
        dsimp [u, v]
        field_simp
        ring
      change u-v = 0 at ht₀
      rw [ht₀, mul_zero] at he
      linarith
    have hq : c*v+d ≠ 0 := by
      intro h
      rw [h, mul_zero] at huv
      linarith
    let l := (c*u+d)/(c*v+d)
    have hl : 0 < l := by
      have hp : 0 < (c*u+d)*(c*v+d) := huv ▸ hdet
      exact div_pos_iff.mpr (mul_pos_iff.mp hp)
    have hl₁ : l ≠ 1 := by
      intro he
      have he' : c*u+d = c*v+d := (div_eq_one_iff_eq hq).mp he
      exact ht ((mul_eq_zero.mp (show c*t = 0 by
        dsimp [t]
        linear_combination he')).resolve_left hc)
    -- The columns represent the two distinct fixed points. Multiplying the
    -- second column by u - v gives a positive determinant for either root order.
    let K : RealCoefficients := !![u, v*t; 1, t]
    have hK : 0 < K.det := by
      simp [K, Matrix.det_fin_two]
      have ht' := sq_pos_of_ne_zero ht
      dsimp [t] at ht' ⊢
      linear_combination ht'
    have hmat : M * K = (c*v+d) • (K * dilationMatrix l) := by
      have hlq : (c*v+d)*l = c*u+d := by
        dsimp [l]
        field_simp
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K, dilationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
        | linear_combination -hu - u * hlq
        | linear_combination -t * hv
        | linear_combination -hlq
        | ring
    apply normalForm_of_inverse_chart (positive_biholomorphicPair K hK)
    apply Or.inl
    refine ⟨l, hl, hl₁, fun z hz' => ?_⟩
    change f (realFraction K z) = realFraction K ((l : ℂ) * z)
    rw [hEq (mapsTo_of_positive K hK hz'), ← fraction_mul M K hM hK hz',
      ← fraction_dilationMatrix, ← fraction_mul K (dilationMatrix l) hK (by simpa using hl) hz']
    exact (real_scalar_iff _ _ (positive_product M K hM hK).ne'
      (positive_product K (dilationMatrix l) hK (by simpa using hl)).ne').2 ⟨_, hq, hmat⟩ hz'

theorem halfPlaneAutomorphism_normalForm : halfPlaneAutomorphism_normalForm_type := by
  intro f hf
  refine ⟨fun hfree => ?_, normalForm_fixedPointFree⟩
  obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification f).mp hf
  exact matrixFraction_normalForm hM hEq hfree

private theorem disk_cayley : BiholomorphicPair H D cayley cayleyInverse := by
  have hd : D12Complex.unitDisk = D := by
    ext z
    simp [D12Complex.unitDisk, DiskSpec.unitDisk, DiskSpec.disk]
  have hp : BiholomorphicPair H D12Complex.unitDisk cayley cayleyInverse :=
    D12Complex.ElementaryMaps.cayley_biholomorphicPair
  rwa [hd] at hp

theorem diskAutomorphism_normalForm : diskAutomorphism_normalForm_type := by
  intro f hf
  refine ⟨fun hfree => ?_, normalForm_fixedPointFree⟩
  let F := cayleyInverse ∘ (f ∘ cayley)
  have hF : IsBiholomorphism H H F := biholo_conjugate (pair_symm disk_cayley) hf
  have hFfree : ¬ ∃ z ∈ H, F z = z := by
    rintro ⟨z, hz, hz'⟩
    have hw := pair_forward disk_cayley hz
    have hEq := congrArg cayley hz'
    change cayley (cayleyInverse (f (cayley z))) = cayley z at hEq
    rw [pair_right disk_cayley (biholo_mapsTo hf hw)] at hEq
    exact hfree ⟨_, hw, hEq⟩
  obtain ⟨C, Ci, hp, he⟩ := (halfPlaneAutomorphism_normalForm F hF).mp hFfree
  refine ⟨C ∘ cayleyInverse, cayley ∘ Ci, pair_comp (pair_symm disk_cayley) hp, ?_⟩
  rcases he with ⟨a, ha, ha₁, he⟩ | ⟨b, hb, he⟩
  · refine Or.inl ⟨a, ha, ha₁, fun z hz => ?_⟩
    have hez : C (cayleyInverse (f (cayley (cayleyInverse z)))) =
        (a : ℂ) * C (cayleyInverse z) := he (pair_inverse disk_cayley hz)
    rw [pair_right disk_cayley hz] at hez
    exact hez
  · refine Or.inr ⟨b, hb, fun z hz => ?_⟩
    have hez : C (cayleyInverse (f (cayley (cayleyInverse z)))) =
        C (cayleyInverse z) + (b : ℂ) := he (pair_inverse disk_cayley hz)
    rw [pair_right disk_cayley hz] at hez
    exact hez


private def conjugateMap (C Ci g : ℂ → ℂ) : ℂ → ℂ := C ∘ (g ∘ Ci)

private theorem conjugate_restrict {U V : Set ℂ} {C Ci g : ℂ → ℂ}
    (hC : BiholomorphicPair U V C Ci) {z : ℂ} (hz : z ∈ U) :
    conjugateMap C Ci g (C z) = C (g z) := by
  simp [conjugateMap, pair_left hC hz]

private theorem conjugate_commutes {U V : Set ℂ} {C Ci f g R : ℂ → ℂ}
    (hC : BiholomorphicPair U V C Ci) (hf : MapsTo f U U) (hg : MapsTo g U U)
    (hR : EqOn (C ∘ f) (R ∘ C) U) (he : EqOn (g ∘ f) (f ∘ g) U) :
    EqOn (conjugateMap C Ci g ∘ R) (R ∘ conjugateMap C Ci g) V := by
  intro w hw
  have hz : Ci w ∈ U := pair_inverse hC hw
  have heq : g (f (Ci w)) = f (g (Ci w)) := he hz
  have hw' : R w = C (f (Ci w)) := by
    have hr : C (f (Ci w)) = R (C (Ci w)) := hR hz
    rwa [pair_right hC hw, eq_comm] at hr
  change conjugateMap C Ci g (R w) = R (C (g (Ci w)))
  rw [hw', conjugate_restrict hC (hf hz), heq]
  exact hR (hg hz)

private theorem chart_centralizer_dilation {U : Set ℂ} {C Ci f g : ℂ → ℂ}
    (hC : BiholomorphicPair U H C Ci) (hf : MapsTo f U U)
    (hg : IsBiholomorphism U U g) {a : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1)
    (hR : EqOn (C ∘ f) (fun z => (a : ℂ) * C z) U)
    (he : EqOn (g ∘ f) (f ∘ g) U) :
    ∃ s : ℝ, 0 < s ∧ EqOn (C ∘ g) (fun z => (s : ℂ) * C z) U := by
  have hG : IsBiholomorphism H H (conjugateMap C Ci g) := biholo_conjugate hC hg
  have hcomm := conjugate_commutes hC hf (biholo_mapsTo hg)
    (R := fun z => (a : ℂ) * z) hR he
  obtain ⟨s, hs, hsEq⟩ := (halfPlane_dilation_centralizer a ha ha₁ _ hG).mp hcomm
  refine ⟨s, hs, fun z hz => ?_⟩
  have hh := hsEq (pair_forward hC hz)
  rw [conjugate_restrict hC hz] at hh
  exact hh

private theorem chart_centralizer_translation {U : Set ℂ} {C Ci f g : ℂ → ℂ}
    (hC : BiholomorphicPair U H C Ci) (hf : MapsTo f U U)
    (hg : IsBiholomorphism U U g) {b : ℝ} (hb : b ≠ 0)
    (hR : EqOn (C ∘ f) (fun z => C z + (b : ℂ)) U)
    (he : EqOn (g ∘ f) (f ∘ g) U) :
    ∃ t : ℝ, EqOn (C ∘ g) (fun z => C z + (t : ℂ)) U := by
  have hG : IsBiholomorphism H H (conjugateMap C Ci g) := biholo_conjugate hC hg
  have hcomm := conjugate_commutes hC hf (biholo_mapsTo hg)
    (R := fun z => z + (b : ℂ)) hR he
  obtain ⟨t, ht⟩ := (halfPlane_translation_centralizer b hb _ hG).mp hcomm
  refine ⟨t, fun z hz => ?_⟩
  have hh := ht (pair_forward hC hz)
  rw [conjugate_restrict hC hz] at hh
  exact hh

private theorem centralizing_id_or_fixedPointFree {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : MapsTo f U U) (hg : IsBiholomorphism U U g)
    (hn : FixedPointFreeNormalForm U f)
    (he : EqOn (g ∘ f) (f ∘ g) U) :
    EqOn g id U ∨ ¬ ∃ z ∈ U, g z = z := by
  obtain ⟨C, Ci, hC, ⟨a, ha, ha₁, hD⟩ | ⟨b, hb, hT⟩⟩ := hn
  · obtain ⟨s, hs, hEq⟩ := chart_centralizer_dilation hC hf hg ha ha₁ hD he
    by_cases hs₁ : s = 1
    · refine Or.inl (fun z hz => (pair_left hC).injOn (biholo_mapsTo hg hz) hz ?_)
      simpa [hs₁] using hEq hz
    · exact Or.inr (normalForm_fixedPointFree ⟨C, Ci, hC, Or.inl ⟨s, hs, hs₁, hEq⟩⟩)
  · obtain ⟨t, hEq⟩ := chart_centralizer_translation hC hf hg hb hT he
    by_cases ht : t = 0
    · refine Or.inl (fun z hz => (pair_left hC).injOn (biholo_mapsTo hg hz) hz ?_)
      simpa [ht] using hEq hz
    · exact Or.inr (normalForm_fixedPointFree ⟨C, Ci, hC, Or.inr ⟨t, ht, hEq⟩⟩)

private theorem centralizer_commutative {U : Set ℂ} {f g h : ℂ → ℂ}
    (hf : MapsTo f U U) (hg : IsBiholomorphism U U g) (hh : IsBiholomorphism U U h)
    (hn : FixedPointFreeNormalForm U f)
    (heG : EqOn (g ∘ f) (f ∘ g) U) (heH : EqOn (h ∘ f) (f ∘ h) U) :
    EqOn (g ∘ h) (h ∘ g) U := by
  have hgm := biholo_mapsTo hg
  have hhm := biholo_mapsTo hh
  obtain ⟨C, Ci, hC, ⟨a, ha, ha₁, hD⟩ | ⟨b, hb, hT⟩⟩ := hn
  · obtain ⟨s, -, hs⟩ := chart_centralizer_dilation hC hf hg ha ha₁ hD heG
    obtain ⟨t, -, ht⟩ := chart_centralizer_dilation hC hf hh ha ha₁ hD heH
    intro z hz
    apply (pair_left hC).injOn (hgm (hhm hz)) (hhm (hgm hz))
    rw [show C (g (h z)) = (s : ℂ) * C (h z) from hs (hhm hz),
      show C (h (g z)) = (t : ℂ) * C (g z) from ht (hgm hz),
      show C (h z) = (t : ℂ) * C z from ht hz,
      show C (g z) = (s : ℂ) * C z from hs hz]
    ring
  · obtain ⟨s, hs⟩ := chart_centralizer_translation hC hf hg hb hT heG
    obtain ⟨t, ht⟩ := chart_centralizer_translation hC hf hh hb hT heH
    intro z hz
    apply (pair_left hC).injOn (hgm (hhm hz)) (hhm (hgm hz))
    rw [show C (g (h z)) = C (h z) + (s : ℂ) from hs (hhm hz),
      show C (h (g z)) = C (g z) + (t : ℂ) from ht (hgm hz),
      show C (h z) = C z + (t : ℂ) from ht hz,
      show C (g z) = C z + (s : ℂ) from hs hz]
    ring

theorem diskAutomorphism_common_centralizer : diskAutomorphism_common_centralizer_type := by
  intro f g h hf hg hh hff _ hn hef heg
  have hForm := (diskAutomorphism_normalForm f hf).mp hff
  rcases centralizing_id_or_fixedPointFree (biholo_mapsTo hf) hh hForm hef with hi | hfree
  · exact hi
  · have hFormH := (diskAutomorphism_normalForm h hh).mp hfree
    exact False.elim (hn (centralizer_commutative (biholo_mapsTo hh) hf hg hFormH hef.symm heg.symm))

theorem diskAutomorphism_positive_powers : diskAutomorphism_positive_powers_type := by
  intro f hf hfree z hz n hn hlim
  obtain ⟨C, Ci, hC, hForm⟩ := (diskAutomorphism_normalForm f hf).mp hfree
  have hm := biholo_mapsTo hf
  have hlimC : Tendsto (fun j => C (f^[n j] z)) atTop (𝓝 (C z)) :=
    ((hC.1.2 z hz).continuousAt.tendsto).comp hlim
  rcases hForm with hD | hT
  · obtain ⟨a, ha, ha₁, hEq⟩ := hD
    have hi : 0 < (C z).im := pair_forward hC hz
    have hiter (k : ℕ) : C (f^[k] z) = (a : ℂ)^k * C z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hk : C (f (f^[k] z)) = (a : ℂ) * C (f^[k] z) := hEq (hm.iterate k hz)
        rw [hk, ih, pow_succ]
        ring
    have hlimIm : Tendsto (fun j => a^(n j) * (C z).im) atTop (𝓝 (C z).im) := by
      have ht := (Complex.continuous_im.continuousAt.tendsto (x := C z)).comp hlimC
      change Tendsto (fun j => (C (f^[n j] z)).im) atTop (𝓝 (C z).im) at ht
      simpa only [hiter, ← Complex.ofReal_pow, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero] using ht
    rcases lt_or_gt_of_ne ha₁ with hlt | hgt
    · have hbd (j : ℕ) : a^(n j) * (C z).im ≤ a * (C z).im := by
        apply mul_le_mul_of_nonneg_right _ hi.le
        simpa only [pow_one] using pow_le_pow_of_le_one ha.le hlt.le (hn j)
      exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hlt hi))
        (le_of_tendsto' hlimIm hbd)
    · have hbd (j : ℕ) : a * (C z).im ≤ a^(n j) * (C z).im := by
        apply mul_le_mul_of_nonneg_right _ hi.le
        simpa only [pow_one] using pow_le_pow_right₀ hgt.le (hn j)
      exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hgt hi))
        (ge_of_tendsto' hlimIm hbd)
  · obtain ⟨b, hb, hEq⟩ := hT
    have hiter (k : ℕ) : C (f^[k] z) = C z + (k : ℂ) * (b : ℂ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hk : C (f (f^[k] z)) = C (f^[k] z) + (b : ℂ) := hEq (hm.iterate k hz)
        rw [hk, ih, Nat.cast_succ]
        ring
    have hlimRe : Tendsto (fun j => (C z).re + (n j : ℝ) * b) atTop (𝓝 (C z).re) := by
      have ht := (Complex.continuous_re.continuousAt.tendsto (x := C z)).comp hlimC
      change Tendsto (fun j => (C (f^[n j] z)).re) atTop (𝓝 (C z).re) at ht
      simpa only [hiter, Complex.add_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using ht
    have hlimAbs : Tendsto (fun j => |(n j : ℝ) * b|) atTop (𝓝 0) := by
      simpa only [add_sub_cancel_left, sub_self, abs_zero] using
        (hlimRe.sub_const (C z).re).abs
    have hbd (j : ℕ) : |b| ≤ |(n j : ℝ) * b| := by
      have hj : 1 ≤ (n j : ℝ) := by exact_mod_cast hn j
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n j))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj (abs_nonneg b)
    exact (not_le_of_gt (abs_pos.mpr hb)) (ge_of_tendsto' hlimAbs hbd)

end YeChenII

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_04_Infinity
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.AffineClassification

open AffineClassificationSpec QuadricsSpec InertiaSpec Matrix SignType

variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → ℝ)

private theorem quad_apply (q : AffineQuadric ι) (x : V) :
    quadraticPart q x = x ⬝ᵥ (q.A *ᵥ x) := by
  classical
  exact Matrix.toBilin'_apply' q.A x x

private theorem pair_apply (q : AffineQuadric ι) (x y : V) :
    (quadraticPart q).associated x y = (q.A *ᵥ x) ⬝ᵥ y := by
  classical
  change (q.A.toBilin'.toQuadraticMap).associated x y = _
  rw [QuadraticMap.associated_left_inverse ℝ (Matrix.isSymm_toBilin'_iff_isSymm.mpr q.symmetric).eq,
    Matrix.toBilin'_apply', dotProduct_comm (q.A *ᵥ x)]
  simpa only [q.symmetric.eq] using Matrix.dotProduct_transpose_mulVec q.A x y

private theorem translate (q : AffineQuadric ι) (a x : V) :
    affineEval q (x + a) =
      quadraticPart q x + 2 * ((q.A *ᵥ a + q.b) ⬝ᵥ x) + affineEval q a := by
  have hs : a ⬝ᵥ (q.A *ᵥ x) = (q.A *ᵥ a) ⬝ᵥ x := by
    rw [dotProduct_comm (q.A *ᵥ a)]
    simpa only [q.symmetric.eq] using (Matrix.dotProduct_transpose_mulVec q.A x a).symm
  simp only [affineEval, quad_apply, mulVec_add, dotProduct_add, add_dotProduct, hs]
  rw [dotProduct_comm x (q.A *ᵥ a)]
  ring

/-- Extract the quadratic part by taking the even part and subtracting the value at zero. -/
private theorem quadratic_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (h : ∀ x, affineEval r x = μ * affineEval q (L x + a)) (x : V) :
    quadraticPart r x = μ * quadraticPart q (L x) := by
  have hp := h x
  have hm := h (-x)
  have h0 := h 0
  simp only [map_zero, zero_add] at h0
  have hexpand (y : V) : affineEval r y = quadraticPart r y + 2 * (r.b ⬝ᵥ y) + r.c := by rw [quad_apply]; rfl
  rw [translate] at hp hm
  simp only [hexpand, map_neg, QuadraticMap.map_neg, dotProduct_neg] at hp hm h0
  simp at h0
  linarith

private theorem linear_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (h : ∀ x, affineEval r x = μ * affineEval q (L x + a)) (x : V) :
    r.b ⬝ᵥ x = μ * ((q.A *ᵥ a + q.b) ⬝ᵥ L x) := by
  have hp := h x
  have hm := h (-x)
  have hexpand (y : V) : affineEval r y = quadraticPart r y + 2 * (r.b ⬝ᵥ y) + r.c := by rw [quad_apply]; rfl
  rw [translate] at hp hm
  simp only [hexpand, map_neg, QuadraticMap.map_neg, dotProduct_neg] at hp hm
  linarith

private theorem homogeneous_formula (q : AffineQuadric ι) (t : ℝ) (x : V) :
    homogeneousValue q (t, x) =
      quadraticPart q x + 2 * t * (q.b ⬝ᵥ x) + q.c * t ^ 2 := by
  rw [quad_apply]
  exact QuadricClassification.homogenize_eval q x t

private theorem homogeneous_chart (q : AffineQuadric ι) (x : V) :
    homogeneousValue q (1, x) = affineEval q x := by
  simpa [quad_apply, affineEval] using homogeneous_formula q 1 x

private theorem homogeneous_smul (q : AffineQuadric ι) (t s : ℝ) (x : V) :
    homogeneousValue q (s * t, s • x) = s ^ 2 * homogeneousValue q (t, x) := by
  rw [homogeneous_formula, homogeneous_formula, QuadraticMap.map_smul]
  simp only [dotProduct_smul, smul_eq_mul]
  ring

theorem projective_interpretation : projectiveInterpretation := by
  intro ι _ q r
  constructor
  · rintro ⟨L, a, μ, hμ, h⟩
    let A : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ι → ℝ) a)
    have hA (x : ι → ℝ) : A x = L x + a := by
      change a + L x = L x + a
      exact add_comm _ _
    have hAL (x : ι → ℝ) : A.linear x = L x := by
      simpa [hA] using (A.map_vadd (0 : ι → ℝ) x).symm
    obtain ⟨e, he, hs, _⟩ := Infinity.affine_lift A
    refine ⟨e, μ, hμ, hs, ?_⟩
    rintro ⟨t, x⟩
    rw [he, hAL, hA, map_zero, zero_add]
    by_cases ht : t = 0
    · subst t
      simpa [homogeneous_formula] using quadratic_transport q r L a μ h x
    · let y := t⁻¹ • x
      have hy : t • y = x := by simp [y, smul_smul, ht]
      rw [← hy, map_smul, ← smul_add]
      calc
        homogeneousValue r (t, t • y) = t ^ 2 * affineEval r y := by
          simpa only [mul_one, homogeneous_chart] using homogeneous_smul r 1 t y
        _ = μ * (t ^ 2 * affineEval q (L y + a)) := by rw [h, mul_left_comm (t ^ 2)]
        _ = μ * homogeneousValue q (t, t • (L y + a)) := by
          rw [← homogeneous_chart q, ← homogeneous_smul, mul_one]
  · rintro ⟨e, μ, hμ, hs, h⟩
    obtain ⟨L, a, γ, hγ, he⟩ := (Infinity.stabilizer_block_form e).mp hs
    let M : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := L.trans (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) γ⁻¹ (inv_ne_zero hγ))
    refine ⟨M, γ⁻¹ • a, μ * γ ^ 2, mul_ne_zero hμ (pow_ne_zero _ hγ), ?_⟩
    intro x
    have hx := h (1, x)
    rw [homogeneous_chart, he, mul_one, one_smul] at hx
    have hy : γ • (M x + γ⁻¹ • a) = L x + a := by
      change γ • (γ⁻¹ • L x + γ⁻¹ • a) = _
      rw [smul_add]
      simp [smul_smul, hγ]
    have hg := homogeneous_smul q 1 γ (M x + γ⁻¹ • a)
    rw [mul_one, hy, homogeneous_chart] at hg
    rw [hg] at hx
    simpa only [mul_assoc] using hx


private theorem pair_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (h : ∀ x, affineEval r x = μ * affineEval q (L x + a))
    (x y : V) :
    (r.A *ᵥ x) ⬝ᵥ y = μ * ((q.A *ᵥ L x) ⬝ᵥ L y) := by
  have hQ : quadraticPart r = (μ • quadraticPart q).comp L.toLinearMap :=
    QuadraticMap.ext (quadratic_transport q r L a μ h)
  rw [← pair_apply, hQ, QuadraticMap.associated_comp, map_smul]
  change μ * (quadraticPart q).associated (L x) (L y) = _
  rw [pair_apply]

private theorem kernel_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (hμ : μ ≠ 0)
    (h : ∀ x, affineEval r x = μ * affineEval q (L x + a)) (x : V) :
    r.A *ᵥ x = 0 ↔ q.A *ᵥ L x = 0 := by
  simp only [← dotProduct_eq_zero_iff, pair_transport q r L a μ h, mul_eq_zero,
    hμ, false_or]
  constructor
  · intro h y
    obtain ⟨w, rfl⟩ := L.surjective y
    exact h w
  · exact fun h w => h (L w)

private theorem null_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (hμ : μ ≠ 0)
    (h : ∀ x, affineEval r x = μ * affineEval q (L x + a)) :
    HasNullLinearTerm r ↔ HasNullLinearTerm q := by
  unfold HasNullLinearTerm
  have hz (x : V) (hx : q.A *ᵥ L x = 0) :
      r.b ⬝ᵥ x = μ * (q.b ⬝ᵥ L x) := by
    rw [linear_transport q r L a μ h, add_dotProduct, ← pair_apply q a (L x),
      QuadraticMap.associated_isSymm, pair_apply, hx, zero_dotProduct, zero_add]
  constructor
  · rintro ⟨x, hx, hb⟩
    have hy := (kernel_transport q r L a μ hμ h x).mp hx
    rw [hz x hy, mul_ne_zero_iff] at hb
    exact ⟨L x, hy, hb.2⟩
  · rintro ⟨x, hx, hb⟩
    obtain ⟨y, rfl⟩ := L.surjective x
    exact ⟨y, (kernel_transport q r L a μ hμ h y).mpr hx,
      by rw [hz y hx]; exact mul_ne_zero hμ hb⟩

private theorem critical_transport (q r : AffineQuadric ι) (L : V ≃ₗ[ℝ] V)
    (a : V) (μ : ℝ) (hμ : μ ≠ 0)
    (h : ∀ x, affineEval r x = μ * affineEval q (L x + a)) (x : V) :
    IsCritical r x ↔ IsCritical q (L x + a) := by
  unfold IsCritical
  simp only [← dotProduct_eq_zero_iff]
  have hf (y : V) :
      (r.A *ᵥ x + r.b) ⬝ᵥ y = μ * ((q.A *ᵥ (L x + a) + q.b) ⬝ᵥ L y) := by
    rw [add_dotProduct, pair_transport q r L a μ h, linear_transport q r L a μ h,
      mulVec_add, add_assoc]
    simp only [add_dotProduct, mul_add]
  simp only [hf, mul_eq_zero, hμ, false_or]
  constructor
  · intro h y
    obtain ⟨w, rfl⟩ := L.surjective y
    exact h w
  · exact fun h w => h (L w)

private theorem critical_exists (q : AffineQuadric ι) (hq : ¬ HasNullLinearTerm q) :
    ∃ a, IsCritical q a := by
  classical
  open QuadricFormSpec WithLp in
  obtain ⟨_, _, hn, hd, h, _, hh⟩ := QuadricForm.orthogonal_decomposition q
  let v := ofLp (QuadricFormSpec.kernelComponent q)
  have hv : q.A *ᵥ v = 0 :=
    congrArg WithLp.ofLp (LinearMap.mem_ker.mp hn)
  have hb : q.b ⬝ᵥ v = 0 := by
    by_contra hb
    exact hq ⟨v, hv, hb⟩
  have hr : WithLp.ofLp (QuadricFormSpec.rangeComponent q) = -(q.A *ᵥ WithLp.ofLp h) := by
    have hh' := congrArg WithLp.ofLp hh
    change q.A *ᵥ WithLp.ofLp h = -WithLp.ofLp (QuadricFormSpec.rangeComponent q) at hh'
    rw [hh', neg_neg]
  have hd' : WithLp.ofLp (QuadricFormSpec.rangeComponent q) + v = q.b :=
    congrArg WithLp.ofLp hd
  rw [← hd', hr, add_dotProduct, neg_dotProduct,
    ← pair_apply q (WithLp.ofLp h) v, QuadraticMap.associated_isSymm, pair_apply, hv, zero_dotProduct] at hb
  have hv0 : v = 0 := by
    apply dotProduct_self_eq_zero.mp
    simpa using hb
  refine ⟨WithLp.ofLp h, ?_⟩
  unfold IsCritical
  rw [← hd', hr, hv0, add_zero, add_neg_cancel]

private theorem critical_value_unique (q : AffineQuadric ι) {a x : V}
    (ha : IsCritical q a) (hx : IsCritical q x) :
    affineEval q x = affineEval q a := by
  have hk : q.A *ᵥ (x - a) = 0 := by
    rw [mulVec_sub, eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left ha, sub_self]
  have h := translate q a (x - a)
  change q.A *ᵥ a + q.b = 0 at ha
  rw [sub_add_cancel, ha, zero_dotProduct, quad_apply, hk, dotProduct_zero] at h
  simpa using h

theorem central_normal_form : centralNormalForm := by
  intro ι _ q p m z hI hq
  obtain ⟨a, ha⟩ := critical_exists q hq
  let c := affineEval q a
  let μ : ℝ := if c = 0 then 1 else |c|⁻¹
  have hμ : 0 < μ := by
    by_cases hc : c = 0
    · simp [μ, hc]
    · simp [μ, hc, inv_pos, abs_pos]
  have hsign : μ * c = (sign c : ℝ) := by
    by_cases hc : c = 0
    · simp [hc]
    · have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
      change (if c = 0 then 1 else |c|⁻¹) * c = _
      rw [ite_eq_right hc, inv_mul_eq_div, div_eq_iff habs]
      simp
  obtain ⟨e, he⟩ := (Inertia.normal_form_iff_indices (μ • quadraticPart q) p m z).mpr
    (Inertia.indices_smul_pos (quadraticPart q) hμ hI)
  refine ⟨a, e.symm, μ, ha, fun x hx => critical_value_unique q ha hx, hμ, fun y => ?_⟩
  change q.A *ᵥ a + q.b = 0 at ha
  have hy := he (e.symm y)
  simp only [_root_.smul_apply, smul_eq_mul, e.apply_symm_apply] at hy
  rw [translate, ha, zero_dotProduct]
  change μ * ((quadraticPart q) (e.symm y) + 2 * 0 + c) = signedSquares y + ↑(sign c)
  simp only [mul_zero, add_zero, mul_add, hy, hsign, signedSquares]


open private normal_form_pairing_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_03_Inertia

private theorem null_coordinates (q : AffineQuadric ι) {p m z : ℕ}
    (e : V ≃ₗ[ℝ] Coordinates p m z) (he : IsSignedNormalForm (quadraticPart q) e)
    (x : V) : q.A *ᵥ x = 0 ↔ (e x).1 = 0 ∧ (e x).2.1 = 0 := by
  have hB := (normal_form_pairing_iff _ e).mpr he
  constructor
  · intro h
    have hzero (y : Coordinates p m z) : (quadraticPart q).associated x (e.symm y) = 0 := by
      rw [pair_apply, h, zero_dotProduct]
    constructor
    · ext j
      have hj := hzero (Pi.single j 1, 0, 0)
      rw [hB, e.apply_symm_apply] at hj
      change (e x).1 ⬝ᵥ Pi.single j 1 - (e x).2.1 ⬝ᵥ 0 = 0 at hj
      simpa [dotProduct_comm (e x).1, single_dotProduct] using hj
    · ext j
      have hj := hzero (0, Pi.single j 1, 0)
      rw [hB, e.apply_symm_apply] at hj
      change (e x).1 ⬝ᵥ 0 - (e x).2.1 ⬝ᵥ Pi.single j 1 = 0 at hj
      simpa [dotProduct_comm (e x).2.1, single_dotProduct] using hj
  · rintro ⟨hp, hm⟩
    apply dotProduct_eq_zero _
    intro y
    rw [← pair_apply, hB x y]
    simp [hp, hm]

/-- Replace one coordinate functional by another using a correction along one vector. -/
private theorem normalize_functional {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g : W →ₗ[ℝ] ℝ) (v : W) (hf : f v ≠ 0) (hg : g v = 1) :
    ∃ T : W ≃ₗ[ℝ] W,
      (∀ y, T y = y + ((g y - f y) / f v) • v) ∧ ∀ y, f (T y) = g y := by
  let H : W →ₗ[ℝ] W := LinearMap.id + ((f v)⁻¹ • (g - f)).smulRight v
  let G : W →ₗ[ℝ] W := LinearMap.id + (f - g).smulRight v
  have hH (y : W) : H y = y + ((g y - f y) / f v) • v := by
    simp [H, div_eq_inv_mul]
  have hG (y : W) : G y = y + (f y - g y) • v := rfl
  have hFH (y : W) : f (H y) = g y := by
    rw [hH, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf]
    ring
  have hGG (y : W) : g (G y) = f y := by
    rw [hG, map_add, map_smul, hg, smul_eq_mul]
    ring
  have hl (y : W) : G (H y) = y := by
    rw [hG, hFH, hH, map_add, map_smul, hg, smul_eq_mul, mul_one, add_assoc, ← add_smul]
    simp
  have hr (y : W) : H (G y) = y := by
    rw [hH, hGG, hG, map_add, map_smul, smul_eq_mul,
      show f y - (f y + (f y - g y) * f v) = -((f y - g y) * f v) by ring,
      neg_div, mul_div_cancel_right₀ _ hf, add_assoc, ← add_smul]
    simp
  exact ⟨LinearEquiv.ofLinearMap H G (LinearMap.ext hr) (LinearMap.ext hl), hH, hFH⟩

theorem parabolic_normal_form : parabolicNormalForm := by
  classical
  intro ι _ q p m z hI hq
  obtain ⟨e, he⟩ := (Inertia.normal_form_iff_indices (quadraticPart q) p m z).mpr hI
  obtain ⟨u, hu, hbu⟩ := hq
  let W := Coordinates p m z
  let f : W →ₗ[ℝ] ℝ := 2 • ((dotProductBilin ℝ ℝ q.b).comp e.symm.toLinearMap)
  have hf (y : W) : f y = 2 * (q.b ⬝ᵥ e.symm y) := by
    simp [f, dotProductBilin]
  let v (j : Fin z) : W := (0, 0, Pi.single j 1)
  have hs : ∃ j, f (v j) ≠ 0 := by
    by_contra! hn
    have hparts := (null_coordinates q e he u).mp hu
    let I : (Fin z → ℝ) →ₗ[ℝ] W :=
      (LinearMap.inr ℝ (Fin p → ℝ) _).comp (LinearMap.inr ℝ (Fin m → ℝ) _)
    have heq : (∑ j, (e u).2.2 j • v j) = e u := by
      change (∑ j, (e u).2.2 j • I (Pi.single j 1)) = e u
      simp_rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rw [← map_sum, Finset.univ_sum_single]
      change (0, 0, (e u).2.2) = e u
      exact Prod.ext hparts.1.symm (Prod.ext hparts.2.symm rfl)
    have hzero : f (e u) = 0 := by rw [← heq, map_sum]; simp [hn]
    rw [hf, e.symm_apply_apply] at hzero
    exact (mul_ne_zero (by norm_num) hbu) hzero
  obtain ⟨j, hj⟩ := hs
  let g : W →ₗ[ℝ] ℝ := (LinearMap.proj j).comp
    ((LinearMap.snd ℝ (Fin m → ℝ) (Fin z → ℝ)).comp
      (LinearMap.snd ℝ (Fin p → ℝ) ((Fin m → ℝ) × (Fin z → ℝ))))
  have hg (y : W) : g y = y.2.2 j := rfl
  -- The correction lies in the last block, so it leaves both signed square sums fixed.
  obtain ⟨T, hT, hFT⟩ := normalize_functional f g (v j) hj (by simp [hg, v])
  let a := (-q.c / f (v j)) • e.symm (v j)
  have ha : q.A *ᵥ a = 0 := by
    rw [← Matrix.mulVecLin_apply, map_smul, Matrix.mulVecLin_apply]
    rw [(null_coordinates q e he _).mpr (by simp [v]), smul_zero]
  have hca : affineEval q a = 0 := by
    have ht : f ((-q.c / f (v j)) • v j) = -q.c := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hj]
    rw [hf, map_smul] at ht
    rw [affineEval, ha, dotProduct_zero, zero_add]
    change 2 * (q.b ⬝ᵥ _) = -q.c at ht
    rw [ht, neg_add_cancel]
  have hsq (y : W) : signedSquares (T y) = signedSquares y := by
    have hp : (T y).1 = y.1 := by
      rw [hT]
      change y.1 + _ • (0 : Fin p → ℝ) = _
      rw [smul_zero, add_zero]
    have hm : (T y).2.1 = y.2.1 := by
      rw [hT]
      change y.2.1 + _ • (0 : Fin m → ℝ) = _
      rw [smul_zero, add_zero]
    simp only [signedSquares, hp, hm]
  have hnormal (y : W) :
      affineEval q (e.symm (T y) + a) = signedSquares y + y.2.2 j := by
    rw [translate, ha, zero_add, hca, add_zero, ← hf, hFT, hg]
    rw [show quadraticPart q (e.symm (T y)) = signedSquares (T y) by
          simpa [signedSquares] using he (e.symm (T y)), hsq]
  have hz : 0 < z := Nat.zero_lt_of_lt j.isLt
  let k : Fin z := ⟨0, hz⟩
  let P := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap j k)
  let S : W ≃ₗ[ℝ] W :=
    (LinearEquiv.refl ℝ (Fin p → ℝ)).prodCongr ((LinearEquiv.refl ℝ (Fin m → ℝ)).prodCongr P)
  refine ⟨hz, S.trans (T.trans e.symm), a, fun y => ?_⟩
  simp only [LinearEquiv.trans_apply, hnormal]
  change signedSquares y + y.2.2 (Equiv.swap j k j) = signedSquares y + y.2.2 k
  rw [Equiv.swap_apply_left]

private theorem no_null_of_critical (q : AffineQuadric ι) {a : V}
    (ha : IsCritical q a) : ¬ HasNullLinearTerm q := by
  rintro ⟨v, hv, hb⟩
  apply hb
  change q.A *ᵥ a + q.b = 0 at ha
  rw [eq_neg_of_add_eq_zero_right ha, neg_dotProduct, ← pair_apply,
    QuadraticMap.associated_isSymm, pair_apply, hv, zero_dotProduct, neg_zero]

private theorem equivalent_of_common_form {W : Type*} [AddCommGroup W] [Module ℝ W]
    (q r : AffineQuadric ι) (L M : W ≃ₗ[ℝ] V) (a b : V) (μ ν : ℝ)
    (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (h : ∀ y, μ * affineEval q (L y + a) = ν * affineEval r (M y + b)) :
    ScaledAffineEquivalent q r := by
  let E := M.symm.trans L
  refine ⟨E, a - E b, μ / ν, div_ne_zero hμ hν, ?_⟩
  intro x
  have hE : E x + (a - E b) = L (M.symm (x - b)) + a := by
    change E x + (a - E b) = E (x - b) + a
    rw [map_sub]
    abel
  rw [hE]
  have hx := h (M.symm (x - b))
  rw [M.apply_symm_apply, sub_add_cancel] at hx
  rw [div_mul_eq_mul_div, hx, mul_div_cancel_left₀ _ hν]

private theorem equivalent_same_orientation (q r : AffineQuadric ι) {p m z : ℕ}
    (hq : HasIndices (quadraticPart q) p m z) (hr : HasIndices (quadraticPart r) p m z)
    (h : (HasNullLinearTerm q ∧ HasNullLinearTerm r) ∨
      ∃ s : SignType, CriticalSign q s ∧ CriticalSign r s) :
    ScaledAffineEquivalent q r := by
  rcases h with ⟨hq₀, hr₀⟩ | ⟨s, ⟨aq, haq, hsq⟩, ⟨ar, har, hsr⟩⟩
  · obtain ⟨hz, L, a, hL⟩ := parabolic_normal_form q hq hq₀
    obtain ⟨_, M, b, hM⟩ := parabolic_normal_form r hr hr₀
    refine equivalent_of_common_form q r L M a b 1 1 one_ne_zero one_ne_zero ?_
    intro y
    simp only [one_mul, hL, hM]
  · obtain ⟨a, L, μ, _, ha, hμ, hL⟩ := central_normal_form q hq (no_null_of_critical q haq)
    obtain ⟨b, M, ν, _, hb, hν, hM⟩ := central_normal_form r hr (no_null_of_critical r har)
    refine equivalent_of_common_form q r L M a b μ ν hμ.ne' hν.ne' ?_
    intro y
    rw [hL, hM, ← ha aq haq, ← hb ar har, hsq, hsr]

private def opposite (q : AffineQuadric ι) : AffineQuadric ι :=
  ⟨-q.A, q.symmetric.neg, -q.b, -q.c⟩

private theorem opposite_evaluation (q : AffineQuadric ι) (x : V) :
    affineEval (opposite q) x = -affineEval q x := by
  simp [affineEval, opposite, neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

private theorem opposite_quadratic (q : AffineQuadric ι) :
    quadraticPart (opposite q) = (-1 : ℝ) • quadraticPart q := by
  ext x
  simp [quad_apply, opposite, neg_mulVec, dotProduct_neg, smul_eq_mul]

private theorem opposite_null (q : AffineQuadric ι) :
    HasNullLinearTerm (opposite q) ↔ HasNullLinearTerm q := by
  simp [HasNullLinearTerm, opposite, neg_mulVec, neg_dotProduct]

private theorem opposite_critical (q : AffineQuadric ι) (s : SignType) :
    CriticalSign (opposite q) s ↔ CriticalSign q (-s) := by
  simp only [CriticalSign, IsCritical, opposite_evaluation, Left.sign_neg]
  have h (x : V) : (opposite q).A *ᵥ x + (opposite q).b = 0 ↔ q.A *ᵥ x + q.b = 0 := by
    change (-q.A) *ᵥ x + -q.b = 0 ↔ _
    rw [neg_mulVec, ← neg_add, neg_eq_zero]
  simp only [h, neg_eq_iff_eq_neg]

theorem classification : AffineClassificationSpec.classification := by
  intro ι _ q r p m z p' m' z' hq hr
  constructor
  · rintro ⟨L, a, μ, hμ, h⟩
    have hquad : ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ),
        ∀ x, quadraticPart r x = (μ • quadraticPart q) (L x) :=
      ⟨L, quadratic_transport q r L a μ h⟩
    have hn := null_transport q r L a μ hμ h
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · obtain ⟨hp, hm, hz⟩ := (QuadricClassification.linear_classification
        (quadraticPart r) (μ • quadraticPart q) hr
        (Inertia.indices_smul_neg (quadraticPart q) hneg hq)).mp hquad
      refine ⟨hz.symm, Or.inr ⟨hm.symm, hp.symm, ?_⟩⟩
      by_cases hq₀ : HasNullLinearTerm q
      · exact Or.inl ⟨hq₀, hn.mpr hq₀⟩
      · obtain ⟨x, hx⟩ := critical_exists r (fun h => hq₀ (hn.mp h))
        exact Or.inr ⟨_, ⟨L x + a, (critical_transport q r L a μ hμ h x).mp hx, rfl⟩,
          ⟨x, hx, by rw [h, sign_mul, sign_neg hneg, neg_one_mul]⟩⟩
    · obtain ⟨hp, hm, hz⟩ := (QuadricClassification.linear_classification
        (quadraticPart r) (μ • quadraticPart q) hr
        (Inertia.indices_smul_pos (quadraticPart q) hpos hq)).mp hquad
      refine ⟨hz.symm, Or.inl ⟨hp.symm, hm.symm, ?_⟩⟩
      by_cases hq₀ : HasNullLinearTerm q
      · exact Or.inl ⟨hq₀, hn.mpr hq₀⟩
      · obtain ⟨x, hx⟩ := critical_exists r (fun h => hq₀ (hn.mp h))
        exact Or.inr ⟨_, ⟨L x + a, (critical_transport q r L a μ hμ h x).mp hx, rfl⟩,
          ⟨x, hx, by rw [h, sign_mul, sign_pos hpos, one_mul]⟩⟩
  · rintro ⟨rfl, (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)⟩
    · exact equivalent_same_orientation q r hq hr h
    · have hop : HasIndices (quadraticPart (opposite r)) p m z := by
        rw [opposite_quadratic]
        exact Inertia.indices_smul_neg _ (by norm_num) hr
      have hdata : (HasNullLinearTerm q ∧ HasNullLinearTerm (opposite r)) ∨
          ∃ s : SignType, CriticalSign q s ∧ CriticalSign (opposite r) s := by
        simpa only [opposite_null, opposite_critical] using h
      obtain ⟨L, a, μ, hμ, he⟩ := equivalent_same_orientation q (opposite r) hq hop hdata
      refine ⟨L, a, -μ, neg_ne_zero.mpr hμ, fun x => ?_⟩
      rw [neg_mul, ← he x, opposite_evaluation, neg_neg]

theorem empty_loci_example : emptyLociExample := by
  classical
  let q : AffineQuadric (Fin 2) := ⟨diagonal ![1, 2], isSymm_diagonal _, 0, 1⟩
  let r : AffineQuadric (Fin 2) := ⟨0, isSymm_zero, 0, 1⟩
  have hq (x : Fin 2 → ℝ) : affineEval q x = x 0 ^ 2 + 2 * x 1 ^ 2 + 1 := by
    simp [affineEval, q, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    ring
  have hr (x : Fin 2 → ℝ) : affineEval r x = 1 := by simp [affineEval, r]
  refine ⟨q, r, fun x => ⟨hq x, hr x⟩, fun x => ⟨?_, ?_⟩, ?_, Matrix.rank_zero, ?_⟩
  · rw [hq]
    positivity
  · rw [hr]
    exact one_ne_zero
  · change (diagonal (![1, 2] : Fin 2 → ℝ)).rank = 2
    rw [Matrix.rank_diagonal]
    have hn : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ≠ 0 := by
      rw [Fin.forall_fin_two]
      norm_num
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hn)).trans (Fintype.card_fin 2)
  · rintro ⟨L, a, μ, hμ, h⟩
    obtain ⟨x, hx⟩ := L.surjective (![1, 0] : Fin 2 → ℝ)
    have hQ := quadratic_transport q r L a μ h x
    rw [quad_apply, quad_apply, hx] at hQ
    simp [r, q, mulVec_diagonal, dotProduct, Fin.sum_univ_two] at hQ
    exact hμ hQ.symm

end JointGeometry.AffineClassification

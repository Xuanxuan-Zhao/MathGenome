import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.InfinitesimalBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal

open ExpandedFA.Unbounded Filter Topology
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : Operator ℂ H H) (B : graphL2 A →L[ℂ] H)

omit [CompleteSpace H] in
private theorem normalizedViolation (a t : ℝ)
    (x : A.domain) (hx : a * ‖A x‖ + (t + a) * ‖(x : H)‖ < ‖B (graphPoint A x)‖) :
    ∃ u : A.domain, ‖graphPoint A u‖ ≤ 1 ∧
      a + t * ‖(u : H)‖ < ‖B (graphPoint A u)‖ := by
  have hx0 : x ≠ 0 := by
    intro e
    subst x
    have gz : graphPoint A 0 = 0 := by
      apply Subtype.ext
      change WithLp.toLp 2 ((0 : H), A 0) = _
      rw [A.map_zero]
      rfl
    simp [gz] at hx
  let r := ‖(x : H)‖ + ‖A x‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr
    (fun h => hx0 (Subtype.ext h))) (norm_nonneg _)
  let c : ℂ := ↑r⁻¹
  have hc : ‖c‖ = r⁻¹ := by
    rw [show c = ((r⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
  have hgp : graphPoint A (c • x) = c • graphPoint A x := by
    apply Subtype.ext
    change WithLp.toLp 2 (((c • x : A.domain) : H), A (c • x)) = _
    rw [A.map_smul, Submodule.coe_smul]
    rfl
  refine ⟨c • x, ?_, ?_⟩
  · rw [hgp, norm_smul, hc, inv_mul_le_iff₀ hr, mul_one, graphNormLaw]
    exact Real.sqrt_le_iff.mpr ⟨hr.le, by
      dsimp [r]
      nlinarith [mul_nonneg (norm_nonneg (x : H)) (norm_nonneg (A x))]⟩
  · rw [hgp, map_smul, Submodule.coe_smul, norm_smul, norm_smul, hc,
      mul_left_comm t, lt_inv_mul_iff₀ hr, mul_add, mul_inv_cancel_left₀ hr.ne']
    dsimp [r]
    linarith

theorem infinitesimalBound (hA : SymmetricSpec.selfAdjoint A)
    (B : graphL2 A →L[ℂ] H) (hB : IsCompactOperator B)
    (hs : ∀ x z : A.domain, ⟪(z : H), B (graphPoint A x)⟫_ℂ =
      ⟪B (graphPoint A z), (x : H)⟫_ℂ)
    (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x : A.domain,
      ‖B (graphPoint A x)‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := by
  by_contra! h
  have bad (n : ℕ) : ∃ u : A.domain, ‖graphPoint A u‖ ≤ 1 ∧
      a + (n + 1 : ℝ) * ‖(u : H)‖ < ‖B (graphPoint A u)‖ := by
    obtain ⟨x, hx⟩ := h ((n + 1 : ℝ) + a) (by positivity)
    exact normalizedViolation A B a (n + 1) x hx
  choose u hu hv using bad
  have hu0 : Tendsto (fun n => (u n : H)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => ‖B‖ / (n + 1))
    · intro n
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1), mul_comm]
      have hle := (B.le_opNorm (graphPoint A (u n))).trans
        (mul_le_of_le_one_right (norm_nonneg B) (hu n))
      linarith [hv n]
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨y, _, φ, hφ, hy⟩ := ((compact_iff_unitBall B).mp hB).tendsto_subseq
    (x := fun n => B (graphPoint A (u n))) (fun n => subset_closure
      ⟨graphPoint A (u n), by simpa using hu n, rfl⟩)
  have hay : a ≤ ‖y‖ := by
    apply ge_of_tendsto hy.norm
    apply Eventually.of_forall
    intro n
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity : (0 : ℝ) ≤ φ n + 1)
      (norm_nonneg (u (φ n) : H)))).trans (hv (φ n)).le
  have orth : (A.domain : Set H) ⊆ {z : H | ⟪z, y⟫_ℂ = 0} := by
    intro z hz
    let w : A.domain := ⟨z, hz⟩
    have hlim := (tendsto_const_nhds (x := B (graphPoint A w))).inner
      (𝕜 := ℂ) (hu0.comp hφ.tendsto_atTop)
    have hzlim := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hy
    have he := tendsto_nhds_unique hzlim
      (hlim.congr (fun n => (hs (u (φ n)) w).symm))
    exact he.trans (inner_zero_right _)
  have hy0 : y = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp
    (closure_minimal orth (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) (hA.1 y))
  rw [hy0, norm_zero] at hay
  exact ha.not_ge hay

end FourVolumeAnalysis.AN09

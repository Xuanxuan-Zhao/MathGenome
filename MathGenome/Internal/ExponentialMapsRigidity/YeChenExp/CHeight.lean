import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLossDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Set D12Complex
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.CHeight

private theorem puzzlePiece_riemannComponent {c : ℂ} {Γ : Set ℂ} {n : ℕ}
    {z w : ℂ} (hΓ : PuzzleBoundary c Γ) (hd : PuzzlePieceDefined c Γ n z)
    (hw : w ∈ puzzlePiece c Γ n z) :
    IsRiemannComponent (puzzlePiece c Γ n z) w ∧
      connectedComponentIn (puzzlePiece c Γ n z) w = puzzlePiece c Γ n z := by
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hd
  exact ⟨isRiemannComponent_of_domain hdom.2.1 hsc hproper hw,
    hdom.2.2.connectedComponentIn hw⟩

/-- Apply growth after translating the center and scaling the derivative to one. -/
private theorem green_growth {U : Set ℂ} {p y : ℂ} (hU : IsRiemannComponent U p)
    (hy : y ∈ connectedComponentIn U p) (hne : y ≠ p) :
    let r := Real.exp (-(green U p y).toReal)
    r / (1 + r) ^ 2 ≤ ‖y - p‖ / conformalRadius U p ∧
      ‖y - p‖ / conformalRadius U p ≤ r / (1 - r) ^ 2 := by
  dsimp only
  let ψ := (normalizedRiemannPair U p).1
  let φ := (normalizedRiemannPair U p).2
  obtain ⟨_, hp, hψ, s, hs, hds⟩ := normalized_riemann_pair hU
  change BiholomorphicPair unitDisk (connectedComponentIn U p) ψ φ at hp
  change ψ 0 = p at hψ
  change deriv ψ 0 = (s : ℂ) at hds
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let F : ℂ → ℂ := fun z => (ψ z - p) / (s : ℂ)
  have hF : UnivalentOn unitDisk F := by
    refine ⟨⟨hp.1.1, fun z hz => ((hp.1.2 z hz).sub_const p).div_const _⟩, ?_⟩
    intro z hz w hw he
    change (ψ z - p) / (s : ℂ) = (ψ w - p) / (s : ℂ) at he
    exact hp.2.2.2.2.1.injOn hz hw (sub_left_inj.mp ((div_left_inj' hs').mp he))
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hF0 : F 0 = 0 := by simp [F, hψ]
  have hF' : deriv F 0 = 1 := by
    have hd := (((hp.1.2 0 hzero).hasDerivAt.sub_const p).div_const (s : ℂ)).deriv
    change deriv F 0 = _ at hd
    rw [hd, hds, div_self hs']
  have hradius : conformalRadius U p = s := by
    change ‖deriv ψ 0‖ = s
    rw [hds, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hφne : φ y ≠ 0 := by
    intro h
    exact hne ((hp.2.2.2.2.2 hy).symm.trans ((congrArg ψ h).trans hψ))
  have hlog : (green U p y).toReal = -Real.log ‖φ y‖ :=
    planeGreen_eq_riemann hU hp hψ hy hne
  have hnorm : Real.exp (-(green U p y).toReal) = ‖φ y‖ := by
    rw [hlog, neg_neg, Real.exp_log (norm_pos_iff.mpr hφne)]
  have hg := koebe_growth F hF hF0 hF' (φ y) (hp.2.2.2.1 hy)
  have hFnorm : ‖F (φ y)‖ = ‖y - p‖ / s := by
    simp [F, hp.2.2.2.2.2 hy, Complex.norm_real, abs_of_pos hs]
  rw [hnorm, hradius]
  simpa only [hFnorm] using hg

private theorem exp_growth_factor (u : ℝ) (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 = 1 / (4 * X u) := by
  have hpos := Real.exp_pos (u / 2)
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hsq : Real.exp (-u) = (Real.exp (-(u / 2))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsinh : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hX : 0 < 4 * X u := by
    change 0 < 4 * Real.sinh (u / 2) ^ 2
    positivity
  apply (div_eq_div_iff (pow_ne_zero _ (sub_pos.mpr hlt).ne') hX.ne').mpr
  change Real.exp (-u) * (4 * Real.sinh (u / 2) ^ 2) = _
  rw [Real.sinh_eq, hsq, Real.exp_neg]
  field_simp
  ring

theorem lagHeight_inactive : lagHeight_inactive_type := by
  intro c Γ x q m i hΓ hadm hi hinactive
  let U := lagPiece c Γ x q m i
  let y := lagPoint c x q i
  have h0 : 0 ∉ U := fun h => hinactive ⟨hi, h⟩
  have hym : y ∈ U := mem_connectedComponentIn (hadm i hi)
  obtain ⟨hU, hcomp⟩ := puzzlePiece_riemannComponent hΓ (hadm i hi) hym
  obtain ⟨_, hp, hψ, _⟩ := normalized_riemann_pair hU
  let ψ := (normalizedRiemannPair U y).1
  have hUniv : UnivalentOn unitDisk ψ := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  refine ⟨lagHeight_of_zero_not_mem c Γ x q m i h0, ?_⟩
  change conformalRadius U y ≤ 4 * ‖y‖
  by_contra! h
  have hb : 0 ∈ disk (ψ 0) (1 * ‖deriv ψ 0‖ / 4) := by
    change dist (0 : ℂ) (ψ 0) < _
    rw [show ψ 0 = y from hψ, dist_zero_left, one_mul]
    change ‖y‖ < conformalRadius U y / 4
    linarith
  obtain ⟨w, hw, he⟩ := quarter ψ 0 1 zero_lt_one hUniv hb
  have hmem : ψ w ∈ connectedComponentIn U y := hp.2.2.1 hw
  change connectedComponentIn U y = U at hcomp
  rw [hcomp, he] at hmem
  exact h0 hmem

theorem lagHeight_active_growth : lagHeight_active_growth_type := by
  intro c Γ x q m i hΓ hadm ha hne
  let U := lagPiece c Γ x q m i
  let y := lagPoint c x q i
  let u := (lagHeight c Γ x q m i).toReal
  have hd := hadm i ha.1
  have hym : y ∈ U := mem_connectedComponentIn hd
  obtain ⟨hU₀, hc₀⟩ := puzzlePiece_riemannComponent hΓ hd ha.2
  obtain ⟨hUy, hcy⟩ := puzzlePiece_riemannComponent hΓ hd hym
  have hmy : y ∈ connectedComponentIn U 0 := hc₀ ▸ hym
  have hm₀ : 0 ∈ connectedComponentIn U y := hcy ▸ ha.2
  have he := (puzzleActive_iff ha.1 hd).mp ha
  have hu : 0 < u := planeGreen_pos hU₀ hmy hne
  have hupper := (green_growth hU₀ hmy hne).2
  have hlower := (green_growth hUy hm₀ (Ne.symm hne)).1
  change ‖y - 0‖ / conformalRadius U 0 ≤ Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 at hupper
  change Real.exp (-(green U y 0).toReal) / (1 + Real.exp (-(green U y 0).toReal)) ^ 2 ≤
    ‖0 - y‖ / conformalRadius U y at hlower
  have hsym : green U y 0 = green U 0 y := (planeGreenExtended_symm hU₀ hmy).symm
  change U = centralPiece c Γ (m + i) ∧
    ‖y‖ / centralRadius c Γ (m + i) ≤ 1 / (4 * X u) ∧
    Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 ≤ ‖y‖ / conformalRadius U y
  refine ⟨he, ?_, ?_⟩
  · change ‖y‖ / conformalRadius (centralPiece c Γ (m + i)) 0 ≤ _
    rw [← show U = centralPiece c Γ (m + i) from he, ← exp_growth_factor u hu]
    simpa only [sub_zero] using hupper
  · rw [hsym, zero_sub, norm_neg] at hlower
    exact hlower

theorem lagHeight_le_sqrt : lagHeight_le_sqrt_type := by
  intro c Γ x q m i hΓ hadm hi hne hcentral
  by_cases ha : PuzzleActive c Γ x q m i
  · obtain ⟨_, hg, _⟩ := lagHeight_active_growth hΓ hadm ha hne
    let u := (lagHeight c Γ x q m i).toReal
    let R := centralRadius c Γ (m + i)
    let d := ‖lagPoint c x q i‖
    have hu : 0 ≤ u := ENNReal.toReal_nonneg
    have hd : 0 < d := norm_pos_iff.mpr hne
    have hR : 0 < R := conformalRadius_pos
      (puzzlePiece_riemannComponent hΓ hcentral (mem_connectedComponentIn hcentral)).1
    have hhalf : u / 2 ≤ Real.sinh (u / 2) :=
      Real.self_le_sinh_iff.mpr (by positivity)
    have hsquare : u ^ 2 ≤ 4 * X u := by
      change u ^ 2 ≤ 4 * Real.sinh (u / 2) ^ 2
      nlinarith [mul_self_le_mul_self (show 0 ≤ u / 2 by positivity) hhalf]
    change d / R ≤ 1 / (4 * X u) at hg
    have hX : 0 < 4 * X u :=
      (div_pos_iff_of_pos_left zero_lt_one).mp ((div_pos hd hR).trans_le hg)
    have hg' := (div_le_div_iff₀ hR hX).mp hg
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hd).mpr
    calc
      u ^ 2 * d ≤ (4 * X u) * d := mul_le_mul_of_nonneg_right hsquare hd.le
      _ ≤ R := by simpa [mul_comm d, one_mul] using hg'
  · rw [(lagHeight_inactive hΓ hadm hi ha).1, ENNReal.toReal_zero]
    exact Real.sqrt_nonneg _

theorem lagRadius_le_of_height_le : lagRadius_le_of_height_le_type := by
  intro M hM
  refine ⟨4 * Real.exp M, by positivity, ?_⟩
  intro c Γ x q m i hΓ hadm hi hbound
  change lagHeight c Γ x q m i ≤ ENNReal.ofReal M at hbound
  have hC : 4 ≤ 4 * Real.exp M := by
    linarith [Real.one_le_exp_iff.mpr hM]
  by_cases ha : PuzzleActive c Γ x q m i
  · have hne : lagPoint c x q i ≠ 0 := by
      intro he
      rw [(lagHeight_eq_top_iff c Γ x q m i hadm hi).mpr he] at hbound
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)
    obtain ⟨_, _, hg⟩ := lagHeight_active_growth hΓ hadm ha hne
    let u := (lagHeight c Γ x q m i).toReal
    let ρ := lagRadius c Γ x q m i
    let d := ‖lagPoint c x q i‖
    have hu : 0 ≤ u := ENNReal.toReal_nonneg
    have huM : u ≤ M := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      rwa [ENNReal.toReal_ofReal hM] at hh
    have hρ : 0 < ρ := conformalRadius_pos
      (puzzlePiece_riemannComponent hΓ (hadm i hi)
        (mem_connectedComponentIn (hadm i hi))).1
    have hexp : Real.exp (-M) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huM)
    have hsmall : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have hden : (1 + Real.exp (-u)) ^ 2 ≤ 4 := by
      nlinarith [mul_self_le_mul_self (show 0 ≤ 1 + Real.exp (-u) by positivity)
        (show 1 + Real.exp (-u) ≤ 2 by linarith)]
    change Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 ≤ d / ρ at hg
    have hprod : Real.exp (-M) * ρ ≤ 4 * d := calc
      Real.exp (-M) * ρ ≤ Real.exp (-u) * ρ := mul_le_mul_of_nonneg_right hexp hρ.le
      _ ≤ d * (1 + Real.exp (-u)) ^ 2 := (div_le_div_iff₀ (by positivity) hρ).mp hg
      _ ≤ 4 * d := by
        rw [mul_comm d]
        exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    change ρ ≤ 4 * Real.exp M * d
    rw [Real.exp_neg, ← div_eq_inv_mul] at hprod
    calc
      ρ ≤ 4 * d * Real.exp M := (div_le_iff₀ (Real.exp_pos M)).mp hprod
      _ = 4 * Real.exp M * d := by ring
  · exact (lagHeight_inactive hΓ hadm hi ha).2.trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

end YeChenExp

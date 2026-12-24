import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

open Filter Function Set D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MSmallCharts
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private markedPiece_component markedPiece_eq_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterate_lagPoint iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem centralRiemann {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) (m : ℕ) :
    IsRiemannComponent (centralPiece c Γ m) 0 ∧
      connectedComponentIn (centralPiece c Γ m) 0 = centralPiece c Γ m := by
  have hd : PuzzlePieceDefined c Γ m 0 := havoid m
  obtain ⟨hD, hS, hP⟩ := puzzlePiece_domain hΓ hd
  have h0 : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hd
  exact ⟨isRiemannComponent_of_domain hD.2.1 hS hP h0,
    hS.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0⟩

private theorem centralRadius_antitone {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) : Antitone (centralRadius c Γ) := by
  intro m n hmn
  obtain ⟨hm, hmC⟩ := centralRiemann hΓ havoid m
  obtain ⟨hn, hnC⟩ := centralRiemann hΓ havoid n
  have hsub : centralPiece c Γ n ⊆ centralPiece c Γ m :=
    puzzlePiece_nested hΓ hmn
      ⟨0, mem_connectedComponentIn (havoid n), mem_connectedComponentIn (havoid m)⟩
  have hle := conformalRadius_comp_le (f := id) hn hm
  rw [show id (0 : ℂ) = 0 by rfl, hnC, hmC] at hle
  change conformalRadius (centralPiece c Γ n) 0 ≤ conformalRadius (centralPiece c Γ m) 0
  simpa only [id_eq, deriv_id, norm_one, one_mul] using
    hle ⟨hn.1, fun _ _ => differentiableAt_id⟩ hsub

private theorem terminalPiece_eq {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (hy : lagPoint c x q 0 ∈ centralPiece c Γ m) :
    lagPiece c Γ x q m 0 = centralPiece c Γ m := by
  change connectedComponentIn (puzzleBoundaryAt c Γ m)ᶜ (lagPoint c x q 0) =
    connectedComponentIn (puzzleBoundaryAt c Γ m)ᶜ 0
  exact (connectedComponentIn_eq hy).symm

private theorem terminalHeight_tendsto {c : ℂ} {Γ : Set ℂ} {m : ℕ} {l : Filter ℕ}
    {x : ℕ → ℂ} {q : ℕ → ℕ}
    (hΓ : PuzzleBoundary c Γ) (havoid : CentralOrbitAvoids c Γ)
    (hy : Tendsto (fun n => lagPoint c (x n) (q n) 0) l (𝓝 0))
    (hcentral : ∀ᶠ n in l, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m)
    (hq : ∀ᶠ n in l, 1 ≤ q n) :
    Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal) l atTop := by
  let V := centralPiece c Γ m
  obtain ⟨hV, hVC⟩ := centralRiemann hΓ havoid m
  let φ := (normalizedRiemannPair V 0).1
  let η := (normalizedRiemannPair V 0).2
  have hp := normalized_riemann_pair hV
  change IsNormalizedRiemannPair V 0 φ η at hp
  have h0 : (0 : ℂ) ∈ connectedComponentIn V 0 := by
    rw [hVC]
    exact mem_connectedComponentIn (havoid m)
  have hη0 : η 0 = 0 := by
    simpa only [hp.2.2.1] using hp.2.1.2.2.2.2.1 zero_mem_unitDisk
  have hη : Tendsto (fun n => ‖η (lagPoint c (x n) (q n) 0)‖) l (𝓝 0) := by
    simpa only [Function.comp_def, hη0, norm_zero] using
      (((hp.2.1.2.1.2 0 h0).continuousAt.tendsto).comp hy).norm
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [hcentral, hq, hη.eventually_lt_const (Real.exp_pos (-A))] with n hn hqn hnorm
  have hyne : lagPoint c (x n) (q n) 0 ≠ 0 := by
    apply iterate_exponential_ne_zero hΓ.1 _ (x n)
    omega
  have hm : lagPoint c (x n) (q n) 0 ∈ connectedComponentIn V 0 := hVC.symm ▸ hn
  have hGreen := planeGreen_eq_riemann hV hp.2.1 hp.2.2.1 hm hyne
  have hpos : 0 < ‖η (lagPoint c (x n) (q n) 0)‖ := by
    apply norm_pos_iff.mpr
    intro he
    apply hyne
    simpa only [he, hp.2.2.1] using (hp.2.1.2.2.2.2.2 hm).symm
  change A ≤ (green (lagPiece c Γ (x n) (q n) m 0) 0 (lagPoint c (x n) (q n) 0)).toReal
  rw [terminalPiece_eq hn]
  change A ≤ planeGreen V 0 (lagPoint c (x n) (q n) 0)
  change A ≤ Specs.YeChenExp.Green.planeGreen (centralPiece c Γ m) 0 (lagPoint c (x n) (q n) 0)
  rw [hGreen]
  have hlog := (Real.log_le_iff_le_exp hpos).2 hnorm.le
  linarith

private theorem relativeDerivative_norm {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {χ ψ : ℂ → ℂ} (hΓ : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ x q m)
    (hip : 1 ≤ i) (hiq : i ≤ q) (hχ : IsLagRiemannPair c Γ x q m i χ ψ) :
    lagRadius c Γ x q m i * ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ /
        (2 * ‖lagPoint c x q 0‖) = ‖deriv (relativeLagMap c x q i χ) 0‖ / 2 := by
  let y := lagPoint c x q
  let L := relativeLagMap c x q i χ
  have hL0 : L 0 = 0 := by
    change (f c)^[i - 1] (χ 0) - y 1 = 0
    rw [hχ.2, iterate_lagPoint c x hip hiq, sub_self]
  have hdχ := hχ.1.1.2 0 zero_mem_unitDisk
  have hdL : DifferentiableAt ℂ L 0 :=
    (((f_differentiable c).iterate (i - 1) _).comp 0 hdχ).sub_const _
  have hρ : lagRadius c Γ x q m i = ‖deriv χ 0‖ :=
    conformalRadius_eq_norm_deriv (markedPiece_component hΓ ha hiq)
      ((markedPiece_eq_component hΓ ha hiq).symm ▸ hχ.1) hχ.2
  have heq : (f c)^[i] ∘ χ = fun z => y 0 * Complex.exp (L z) :=
    funext (relativeLagMap_exp hip hiq hχ)
  have hd := congrArg (fun g : ℂ → ℂ => deriv g 0) heq
  change deriv ((f c)^[i] ∘ χ) 0 = deriv (fun z => y 0 * Complex.exp (L z)) 0 at hd
  have hderiv : HasDerivAt (fun z => y 0 * Complex.exp (L z))
      (y 0 * (Complex.exp (L 0) * deriv L 0)) 0 :=
    ((Complex.hasDerivAt_exp (L 0)).comp 0 hdL.hasDerivAt).const_mul (y 0)
  rw [deriv_comp 0 ((f_differentiable c).iterate i _) hdχ, hderiv.deriv,
    hL0, Complex.exp_zero, one_mul, hχ.2] at hd
  have hnorm := congrArg norm hd
  simp only [norm_mul] at hnorm
  have hy : ‖y 0‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact iterate_exponential_ne_zero hΓ.1 (by simp; omega) x
  change lagRadius c Γ x q m i * ‖deriv ((f c)^[i]) (y i)‖ / (2 * ‖y 0‖) = _
  rw [hρ, mul_comm ‖deriv χ 0‖, hnorm]
  field_simp
  rfl

private theorem smallChart_univalent {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ}
    {R S B : ℝ} (hS : S ≤ R) (hhalf : S ≤ 1 / 2) (hBS : B * S ≤ 1)
    (hip : 1 ≤ i) (hiq : i ≤ q) (hχ : IsLagRiemannPair c Γ x q m i χ ψ)
    (hy : lagPoint c x q 0 ≠ 0)
    (hL : UnivalentOn (disk 0 R) (relativeLagMap c x q i χ))
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ),
      ‖deriv (relativeLagMap c x q i χ) z‖ ≤ B) :
    UnivalentOn (disk 0 S) ((f c)^[i] ∘ χ) := by
  let L := relativeLagMap c x q i χ
  have hL0 : L 0 = 0 := by
    change (f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
    rw [hχ.2, iterate_lagPoint c x hip hiq, sub_self]
  have hdiff (z : ℂ) (hz : z ∈ unitDisk) : DifferentiableAt ℂ L z :=
    (((f_differentiable c).iterate (i - 1) _).comp z (hχ.1.1.2 z hz)).sub_const _
  have hsub : disk (0 : ℂ) S ⊆ disk 0 R := Metric.ball_subset_ball hS
  have hnorm (z : ℂ) (hz : z ∈ disk (0 : ℂ) S) : ‖L z‖ ≤ 1 := by
    have hzn : ‖z‖ ≤ S := (mem_ball_zero_iff.mp hz).le
    have hd : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ), DifferentiableAt ℂ L w := by
      intro w hw
      exact hdiff w (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)))
    have h := (convex_closedBall (0 : ℂ) (1 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      hd hB (Metric.mem_closedBall_self (by norm_num))
      (mem_closedBall_zero_iff.mpr (hzn.trans hhalf))
    rw [hL0, sub_zero, sub_zero] at h
    have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self (by norm_num)))
    exact h.trans ((mul_le_mul_of_nonneg_left hzn hBn).trans hBS)
  refine ⟨⟨Metric.isOpen_ball, fun z hz =>
    ((f_differentiable c).iterate i _).comp z (hχ.1.1.2 z
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans_le (hhalf.trans (by norm_num)))))⟩, ?_⟩
  intro z hz w hw he
  change (Specs.YeChenExp.Exp.f c)^[i] (χ z) = (Specs.YeChenExp.Exp.f c)^[i] (χ w) at he
  rw [relativeLagMap_exp hip hiq hχ z, relativeLagMap_exp hip hiq hχ w] at he
  change lagPoint c x q 0 * Complex.exp (L z) = lagPoint c x q 0 * Complex.exp (L w) at he
  have him (v : ℂ) (hv : v ∈ disk (0 : ℂ) S) : -(Real.pi) < (L v).im ∧ (L v).im ≤ Real.pi := by
    have h := (Complex.abs_im_le_norm (L v)).trans (hnorm v hv)
    have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
    exact ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2.trans hπ.le⟩
  exact hL.2 (hsub hz) (hsub hw) (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (him z hz).1 (him z hz).2 (him w hw).1 (him w hw).2 (mul_left_cancel₀ hy he))

theorem small_relative_charts_uniform_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    small_relative_charts_uniform_type := by
  intro c μ Γ m c₁ c₂ Z hreg hΓ hc₁ hc₂
  obtain ⟨δ, C, β, hδ, hC, _, hscales, heligible⟩ := hscale c μ Γ hreg hΓ
  -- This K bounds the terminal-to-interior modulus ratios eventually in each history.
  let K : ℝ := max 1 ((Z + 1) / c₁)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨M, hM, hpositive⟩ := heligible K hK
  let T := Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)
  have hT : T ⊆ unitDisk := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have hT0 : (0 : ℂ) ∈ T := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨R, A, B, hR, _, hB, _, hlocal⟩ :=
    lagMap_local_bounds T (isCompact_closedBall _ _) hT M hM.le
  obtain ⟨d, a', b', hd, _, _, hinverse⟩ := relativeInverseDisks M hM.le
  let S := min R (min (1 / 2) (1 / B))
  have hS : 0 < S := lt_min hR (lt_min (by norm_num) (one_div_pos.mpr hB))
  have hSR : S ≤ R := min_le_left _ _
  have hS₂ : S ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hBS : B * S ≤ 1 := by
    have hh : S ≤ 1 / B := (min_le_right _ _).trans (min_le_right _ _)
    simpa [mul_comm] using (le_div_iff₀ hB).mp hh
  refine ⟨δ / K, 1 / C, M, R, S, d, div_pos hδ (zero_lt_one.trans_le hK),
    one_div_pos.mpr hC, hM, hR, hS, hSR, hd, ?_⟩
  intro U r x q ζ hr hζne hZ hq hζ hmarks hsource
  have hist : RelativeOrbitHistory c μ Γ U r x q ζ :=
    ⟨hreg, hΓ, hr, hζne, hq, hζ, ⟨c₁, hc₁, hmarks⟩, ⟨c₂, hc₂, hsource⟩⟩
  have hevent := eventually_central_admissible c μ Γ U r m x q ζ hist
  let y := fun n => lagPoint c (x n) (q n)
  let u := fun n => lagHeight c Γ (x n) (q n) m
  let W := fun n => relativeWidth c Γ (x n) (q n) m
  change Tendsto (fun n => y n 0 / (r n : ℂ)) (freeFilter U) (𝓝 ζ) at hζ
  have hrC : Tendsto (fun n => (r n : ℂ)) (freeFilter U) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr.2
  have hy : Tendsto (fun n => y n 0) (freeFilter U) (𝓝 0) := by
    have hh := hζ.mul hrC
    rw [mul_zero] at hh
    exact hh.congr (fun n => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne'))
  have havoid := centralOrbitAvoids_of_recurs c Γ hΓ hreg.2
  have hu : Tendsto (fun n => (u n 0).toReal) (freeFilter U) atTop :=
    terminalHeight_tendsto hΓ havoid hy (hevent.mono fun _ hn => hn.1) hq
  have hbound : ∀ᶠ n in freeFilter U, ‖y n 0 / (r n : ℂ)‖ < Z + 1 :=
    hζ.norm.eventually_lt_const (lt_of_le_of_lt hZ (lt_add_one Z))
  have hlarge := (tendsto_atTop.1 hu) 1
  have hsegments : ∀ᶠ n in freeFilter U,
      1 ≤ q n ∧ y n 0 ∈ centralPiece c Γ m ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      1 ≤ (u n 0).toReal ∧
      ∀ i : ℕ, 1 ≤ i → i < q n →
        (δ / K) * (Specs.YeChenExp.Exp.b c i).toReal ≤ ‖y n i‖ ∧
        (1 / C) * centralRadius c Γ (m + i) ≤ (Specs.YeChenExp.Exp.b c i).toReal ∧
        u n i ≤ ENNReal.ofReal M := by
    filter_upwards [hq, hevent, hlarge, hmarks, hbound] with n hqn hn ht hm hb
    refine ⟨hqn, hn.1, hn.2, ht, ?_⟩
    intro i hi hiq
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le] at hb
    have hnorm : ‖y n 0‖ ≤ K * ‖y n i‖ := calc
      ‖y n 0‖ ≤ (Z + 1) * r n := (div_lt_iff₀ (hr.1 n)).mp hb |>.le
      _ ≤ (K * c₁) * r n := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hc₁).mp (le_max_right _ _)) (hr.1 n).le
      _ = K * (c₁ * r n) := mul_assoc _ _ _
      _ ≤ K * ‖y n i‖ := mul_le_mul_of_nonneg_left (hm i hi hiq)
        ((zero_lt_one.trans_le hK).le)
    obtain ⟨hlow, hheight⟩ := hpositive (x n) (q n) m i hn.2 hi hiq.le (Or.inr hiq) hnorm
    have hupper := (hscales i hi).2.2.2.2.2.2.1
    have hs := (centralRadius_antitone hΓ havoid (Nat.le_add_left i m)).trans hupper
    exact ⟨hlow, by rw [one_div_mul_eq_div]; exact (div_le_iff₀ hC).mpr (by simpa [mul_comm] using hs),
      hheight⟩
  refine ⟨hu, ?_⟩
  dsimp only [SmallRelativeChartEstimates]
  constructor
  · filter_upwards [hsegments] with n hn
    obtain ⟨hqn, hcen, hadm, ht, hheights⟩ := hn
    have hpiece := terminalPiece_eq hcen
    have hinterior (i : ℕ) (hi : i ≤ q n) :
        ∀ j ∈ Finset.Ico 1 i, u n j ≤ ENNReal.ofReal M := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact (hheights j hj'.1 (hj'.2.trans_le hi)).2.2
    obtain ⟨h, g, _, _, _, hg⟩ :=
      hinverse hΓ hadm (q n) le_rfl hqn hpiece ht (hinterior (q n) le_rfl)
    have hy0 : y n 0 ≠ 0 :=
      iterate_exponential_ne_zero hΓ.1 (by omega : 0 < q n - 0) (x n)
    refine ⟨hcen, hadm, hheights, ?_⟩
    intro i hi hiq
    refine ⟨⟨g i, (hg i hi hiq).2.1⟩, ?_⟩
    intro χ ψ hχ
    have hL := (hlocal hΓ hadm hiq hχ (hinterior i hiq)).2 hi hpiece ht
    refine ⟨relativeDerivative_norm hΓ hadm hi hiq hχ, (hL 0 hT0).1, ?_⟩
    intro hw
    exact smallChart_univalent hSR hS₂ hBS hi hiq hχ hy0 (hL 0 hT0).1
      (fun z hz => (hL z hz).2.2.1.trans (mul_le_of_le_one_right hB.le hw))
  · intro ε hε
    obtain ⟨E, hE, herr⟩ := relativeLagMap_deriv_error
    have hdecay : Tendsto (fun n => Real.exp (-(u n 0).toReal)) (freeFilter U) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    have he := hdecay.eventually_lt_const (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hE)
    filter_upwards [hsegments, he] with n hn hen i hi hiq χ ψ hχ
    obtain ⟨_, hcen, hadm, ht, _⟩ := hn
    have hh := herr hΓ hadm hi hiq hχ (terminalPiece_eq hcen) ht
    have hcoef : E * Real.exp (-(u n 0).toReal) ≤ 2 * ε := by
      simpa [mul_comm] using ((lt_div_iff₀ hE).mp hen).le
    have hW : 0 ≤ W n i := relativeWidth_nonneg c Γ (x n) (q n) m i
    change |‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 - W n i| ≤ ε * W n i
    rw [show ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 - W n i =
      (‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ - 2 * W n i) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact hh.trans ((mul_le_mul_of_nonneg_right hcoef hW).trans_eq (by ring))

theorem small_relative_charts_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) : small_relative_charts_type := by
  intro c μ Γ U r m x q ζ hist
  obtain ⟨hreg, hΓ, hr, hζne, hq, hζ, ⟨c₁, hc₁, hmarks⟩, ⟨c₂, hc₂, hsource⟩⟩ := hist
  obtain ⟨a, b, M, R, S, d, ha, hb, hM, hR, hS, hSR, hd, hcharts⟩ :=
    small_relative_charts_uniform_conditional hscale c μ Γ m c₁ c₂ ‖ζ‖ hreg hΓ hc₁ hc₂
  obtain ⟨hu, hestimates⟩ := hcharts U r x q ζ hr hζne le_rfl hq hζ hmarks hsource
  exact ⟨hu, a, b, M, R, S, d, ha, hb, hM, hR, hS, hSR, hd, hestimates⟩

theorem small_relative_charts_uniform : small_relative_charts_uniform_type :=
  small_relative_charts_uniform_conditional singular_orbit_scale

theorem small_relative_charts : small_relative_charts_type :=
  small_relative_charts_conditional singular_orbit_scale

end YeChenExp

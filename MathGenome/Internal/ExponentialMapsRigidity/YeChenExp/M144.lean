import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M144
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSourceBound
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Set D12Complex
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base (UnivalentOn disk unitDisk planeArea)
open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CHeightDef Specs.YeChenExp.CWidthDef
open Specs.YeChenExp.CInverse Specs.YeChenExp.CLocalWidth
open Specs.YeChenExp.M144
open private inverse_from_displacement relative_from_logarithmic iterate_mark from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private exists_markedLog from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
open private puzzlePiece_riemannComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
open private select_uniform_sequence from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem bounded_width_on_filter
    (bound : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (l : Filter ℕ) [l.NeBot]
    (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ)
    (x : ℕ → ℂ) (q m : ℕ → ℕ)
    (regime : MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ) (hK : 1 ≤ K)
    (marks : ∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A)
    (unit : ∀ n, ‖μ (x n)‖ = 1) (error : M131.UniformDiskError μ x)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0 ∈ Specs.YeChenExp.CPuzzleDef.centralPiece c Γ (m n))
    (comparison : ∀ n i, 1 ≤ i → i ≤ q n →
      ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0‖ ≤ K * ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) i‖)
    (small : Tendsto (fun n => ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0‖) l (𝓝 0))
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C := by
  by_contra! unbounded
  let r := fun n => ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0‖
  let u := fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal
  let W := fun n => relativeWidth c Γ (x n) (q n) (m n) (q n)
  have pick (k : ℕ) : ∃ n, r n < 1 / ((k : ℝ) + 1) ∧ (k : ℝ) ≤ u n ∧ (k : ℝ) + 1 < W n := by
    have hsmall : ∀ᶠ n in l, r n < 1 / ((k : ℝ) + 1) :=
      small.eventually (gt_mem_nhds (by positivity))
    have hdeep : ∀ᶠ n in l, (k : ℝ) ≤ u n := (tendsto_atTop.1 deep) _
    by_contra! no
    apply unbounded ((k : ℝ) + 1) (by positivity)
    filter_upwards [hsmall, hdeep] with n hr hu
    exact not_lt.mpr (no n hr hu)
  choose a ha using pick
  have small' : Tendsto (r ∘ a) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (ha k).1.le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have deep' : Tendsto (u ∘ a) atTop atTop :=
    tendsto_atTop_mono (fun k => (ha k).2.1) tendsto_natCast_atTop_atTop
  have error' : M131.UniformDiskError μ (x ∘ a) := by
    intro ε hε
    obtain ⟨d, hd, h⟩ := error ε hε
    exact ⟨d, hd, fun k => h (a k)⟩
  obtain ⟨A, hAc, hAz, hAx⟩ := marks
  obtain ⟨C, _, hC⟩ := bound c μ Γ K (x ∘ a) (q ∘ a) (m ∘ a) regime boundary hK
    ⟨A, hAc, hAz, fun n => hAx (a n)⟩ (fun n => unit (a n)) error'
    (fun n => admissible (a n)) (fun n => central (a n))
    (fun n => comparison (a n)) small' deep'
  have big : ∀ᶠ k : ℕ in atTop, C ≤ (k : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) C
  have impossible : ∀ᶠ k in (atTop : Filter ℕ), False := by
    filter_upwards [hC, big] with k hupper hlower
    have hl := (ha k).2.2
    change W (a k) ≤ C at hupper
    linarith
  exact impossible.exists.choose_spec

private theorem source_logarithmic_loss_identity {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} :
    let T := (lagHeight c Γ x q m 0).toReal
    let W := relativeWidth c Γ x q m q
    0 < T → Real.log (T / W) =
      ∑ j ∈ Finset.Ico 1 q, CLossDef.H (lagHeight c Γ x q m j).toReal := by
  intro T W ht
  let b j := CLossDef.B (lagHeight c Γ x q m j).toReal
  let P := ∏ j ∈ Finset.Ico 1 q, b j
  have bp (j : ℕ) : 0 < b j := (B_bounds ENNReal.toReal_nonneg).1
  have hp : 0 < P := Finset.prod_pos fun j _ => bp j
  change Real.log (T / (T * P)) = ∑ j ∈ Finset.Ico 1 q, -Real.log (b j)
  rw [Real.log_div ht.ne' (mul_pos ht hp).ne', Real.log_mul ht.ne' hp.ne', sub_add_cancel_left]
  rw [Real.log_prod (fun j _ => (bp j).ne'), Finset.sum_neg_distrib]

private theorem height_le_logarithmic_loss {t : ℝ} (ht : 0 ≤ t) :
    t ≤ 1 + 2 * (CLossDef.H t + Real.log 8) := by
  have hH : 0 ≤ CLossDef.H t := neg_nonneg.mpr (Real.log_nonpos
    (B_bounds ht).1.le (B_bounds ht).2)
  have log8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  by_cases ht1 : t ≤ 1
  · linarith
  have htpos : 0 < t := by linarith
  have hexp : 2 ≤ Real.exp (t + t) := by
    linarith [Real.add_one_le_exp (t + t)]
  rw [Real.exp_add] at hexp
  have hneg : Real.exp (-t) ≤ Real.exp t / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    simpa only [one_mul, mul_comm] using hexp
  have hs : Real.exp t / 4 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    linarith
  have hlog := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)) hs
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
  have htlog := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div htpos.ne' (by norm_num)] at htlog
  have hlog8 : Real.log 8 = Real.log 4 + Real.log 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  unfold CLossDef.H CLossDef.B
  rw [ite_eq_right htpos.ne', Real.log_div htpos.ne' (Real.sinh_pos_iff.mpr htpos).ne', neg_sub]
  linarith

/-- A positive lower width bound controls each intermediate height
logarithmically in the terminal height. -/
theorem positive_lag_height_le_log_terminal_height {c x : ℂ} {Γ : Set ℂ} {q m j : ℕ} {w : ℝ}
    (hw : 0 < w) (lower : w ≤ relativeWidth c Γ x q m q) (hj : j ∈ Finset.Ico 1 q) :
    (lagHeight c Γ x q m j).toReal ≤
      1 + 2 * (Real.log ((lagHeight c Γ x q m 0).toReal / w) + Real.log 8) := by
  let T := (lagHeight c Γ x q m 0).toReal
  let W := relativeWidth c Γ x q m q
  let u i := (lagHeight c Γ x q m i).toReal
  have hW : 0 < W := hw.trans_le lower
  have hT : 0 < T := by
    apply lt_of_le_of_ne ENNReal.toReal_nonneg
    intro h
    exact hW.ne' (by simp [W, relativeWidth, show (lagHeight c Γ x q m 0).toReal = 0 from h.symm])
  have hsum : CLossDef.H (u j) ≤ ∑ i ∈ Finset.Ico 1 q, CLossDef.H (u i) := by
    apply Finset.single_le_sum _ hj
    intro i _
    exact neg_nonneg.mpr (Real.log_nonpos (B_bounds ENNReal.toReal_nonneg).1.le
      (B_bounds ENNReal.toReal_nonneg).2)
  have hlog : Real.log (T / W) ≤ Real.log (T / w) :=
    Real.log_le_log (div_pos hT hW) (div_le_div_of_nonneg_left hT.le hw lower)
  have htotal := (source_logarithmic_loss_identity hT).symm.trans_le hlog
  linarith [height_le_logarithmic_loss (t := u j) ENNReal.toReal_nonneg]

private theorem logarithmic_loss_le_height {t : ℝ} (ht : 0 ≤ t) : CLossDef.H t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [CLossDef.H, CLossDef.B]
  have hsp : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
  have hexp : 1 - 2 * t ≤ Real.exp (-2 * t) := by linarith [Real.add_one_le_exp (-2 * t)]
  have he : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
    rw [← Real.exp_add, show -2 * t + t = -t by ring]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos t).le
  rw [he] at hmul
  have hs : Real.sinh t ≤ t * Real.exp t := by
    rw [Real.sinh_eq]
    linarith only [hmul, show (1 - 2 * t) * Real.exp t =
      Real.exp t - 2 * (t * Real.exp t) by ring]
  have H_eq : CLossDef.H t = Real.log (Real.sinh t / t) := by
    unfold CLossDef.H CLossDef.B
    rw [ite_eq_right ht'.ne', Real.log_div ht'.ne' hsp.ne', Real.log_div hsp.ne' ht'.ne', neg_sub]
  calc
    CLossDef.H t = Real.log (Real.sinh t / t) := H_eq
    _ ≤ Real.log (Real.exp t) :=
      Real.log_le_log (div_pos hsp ht') ((div_le_iff₀ ht').mpr (by simpa [mul_comm] using hs))
    _ = t := Real.log_exp t

/-- The radius from shrinking at every inverse step is bounded above by
the width divided by the terminal height. -/
theorem height_sum_inverse_radius_le_width_div_terminal_height
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (ht : 0 < (lagHeight c Γ x q m 0).toReal) :
    Real.exp (-∑ i ∈ Finset.Ico 1 q, (lagHeight c Γ x q m i).toReal) ≤
      relativeWidth c Γ x q m q / (lagHeight c Γ x q m 0).toReal := by
  let T := (lagHeight c Γ x q m 0).toReal
  let W := relativeWidth c Γ x q m q
  have hW : 0 < W := mul_pos ht (Finset.prod_pos fun _ _ => (B_bounds ENNReal.toReal_nonneg).1)
  have loss : Real.log (T / W) ≤ ∑ i ∈ Finset.Ico 1 q, (lagHeight c Γ x q m i).toReal :=
    (source_logarithmic_loss_identity ht).trans_le
      (Finset.sum_le_sum fun _ _ => logarithmic_loss_le_height ENNReal.toReal_nonneg)
  apply (Real.exp_le_exp.mpr (neg_le_neg loss)).trans_eq
  rw [Real.exp_neg, Real.exp_log (div_pos ht hW), inv_div]

/-- Bounded source width at diverging terminal height forces the total
logarithmic loss over the positive lags below the source to diverge. -/
theorem source_logarithmic_loss_tendsto_atTop
    {l : Filter ℕ} {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {C : ℝ}
    (hC : 0 < C)
    (deep : Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    (upper : ∀ᶠ n in l, CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C) :
    Tendsto (fun n => ∑ j ∈ Finset.Ico 1 (q n),
      CLossDef.H (CHeightDef.lagHeight c Γ (x n) (q n) (m n) j).toReal) l atTop := by
  let T n := (CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal
  let L n := ∑ j ∈ Finset.Ico 1 (q n), CLossDef.H (CHeightDef.lagHeight c Γ (x n) (q n) (m n) j).toReal
  have diverges : Tendsto (fun n => Real.log (T n / C)) l atTop :=
    Real.tendsto_log_atTop.comp (deep.atTop_div_const hC)
  have compare : ∀ᶠ n in l, Real.log (T n / C) ≤ L n := by
    filter_upwards [(tendsto_atTop.mp deep) (1 : ℝ), upper] with n height hu
    let W := relativeWidth c Γ (x n) (q n) (m n) (q n)
    have ht : 0 < T n := zero_lt_one.trans_le height
    have hp : 0 < W := mul_pos ht (Finset.prod_pos fun _ _ => (B_bounds ENNReal.toReal_nonneg).1)
    calc
      Real.log (T n / C) ≤ Real.log (T n / W) :=
        Real.log_le_log (div_pos ht hC) (div_le_div_of_nonneg_left ht.le hp hu)
      _ = L n := source_logarithmic_loss_identity ht
  exact tendsto_atTop_mono' l compare diverges

private theorem loss_global_quadratic_upper :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 ≤ t → CLossDef.H t ≤ A * t ^ 2 := by
  obtain ⟨_, A, _, hA, quad⟩ := H_quadratic_on 1 zero_le_one
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), fun t ht => ?_⟩
  by_cases small : t ≤ 1
  · have h := (quad t ⟨ht, small⟩).2
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have ht1 : 1 ≤ t := (lt_of_not_ge small).le
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have sinhPos := Real.sinh_pos_iff.mpr ht0
  have sinhLe : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos t, Real.exp_pos (-t)]
  have logLe : Real.log (Real.sinh t / t) ≤ t := by
    calc
      _ ≤ Real.log (Real.exp t) :=
        Real.log_le_log (div_pos sinhPos ht0) ((div_le_self sinhPos.le ht1).trans sinhLe)
      _ = t := Real.log_exp t
  have H_eq : CLossDef.H t = Real.log (Real.sinh t / t) := by
    unfold CLossDef.H CLossDef.B
    rw [ite_eq_right ht0.ne', Real.log_div ht0.ne' sinhPos.ne', Real.log_div sinhPos.ne' ht0.ne', neg_sub]
  calc
    _ = Real.log (Real.sinh t / t) := H_eq
    _ ≤ t := logLe
    _ ≤ t ^ 2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg t) (le_max_left _ _)

/-- At diverging terminal height, bounded source width forces the sum of
squared positive-lag heights to diverge. -/
theorem source_squared_height_sum_tendsto_atTop
    {l : Filter ℕ} {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {C : ℝ}
    (hC : 0 < C)
    (deep : Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    (upper : ∀ᶠ n in l, CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C) :
    Tendsto (fun n => ∑ j ∈ Finset.Ico 1 (q n),
      (CHeightDef.lagHeight c Γ (x n) (q n) (m n) j).toReal ^ 2) l atTop := by
  obtain ⟨A, hA, quad⟩ := loss_global_quadratic_upper
  apply Tendsto.atTop_of_const_mul₀ hA
  apply tendsto_atTop_mono _ (source_logarithmic_loss_tendsto_atTop hC deep upper)
  intro n
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => quad _ ENNReal.toReal_nonneg

private theorem source_chart
    {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m : ℕ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m) :
    let U := Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q
    let p := Geometry.normalizedRiemannPair U x
    IsLagRiemannPair c Γ x q m q p.1 p.2 := by
  dsimp only
  have self : Specs.YeChenExp.CPuzzleDef.lagPoint c x q q = x := by simp [Specs.YeChenExp.CPuzzleDef.lagPoint]
  obtain ⟨domain, simply, proper⟩ := puzzlePiece_domain boundary (admissible q le_rfl)
  change IsDomain (Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q) at domain
  change IsSimplyConnected (Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q) at simply
  change Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q ≠ univ at proper
  have hx' : Specs.YeChenExp.CPuzzleDef.lagPoint c x q q ∈
      Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q :=
    mem_connectedComponentIn (show Specs.YeChenExp.CPuzzleDef.lagPoint c x q q ∈
      (puzzleBoundaryAt c Γ (m + q))ᶜ from admissible q le_rfl)
  have hx : x ∈ Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q :=
    Eq.mp (congrArg (fun z => z ∈ Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m q) self) hx'
  have h := normalized_riemann_pair (isRiemannComponent_of_domain domain.2.1 simply proper hx)
  exact ⟨by simpa only [domain.2.2.connectedComponentIn hx] using h.2.1, h.2.2.1.trans self.symm⟩

private theorem forward_tends_to_zero
    {l : Filter ℕ} {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, Specs.YeChenExp.CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 =
      Specs.YeChenExp.CPuzzleDef.centralPiece c Γ (m n))
    (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    (small : Tendsto (fun n => ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖) l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n => (Exp.f c)^[q n] ∘ χ n)
      (fun _ => (0 : ℂ)) l unitDisk := by
  let F (n : ℕ) := (Exp.f c)^[q n] ∘ χ n
  have zero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have domain : IsDomain unitDisk :=
    ⟨⟨0, zero⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hol (n : ℕ) : HolomorphicOn unitDisk (F n) :=
    ⟨Metric.isOpen_ball, fun z hz => (hasDerivAt_iterate c (q n) (χ n z)).differentiableAt.comp z
      ((pair n).1.1.2 z hz)⟩
  have mark (n : ℕ) : F n 0 = CPuzzleDef.lagPoint c (x n) (q n) 0 := by
    have hχ := (pair n).2
    simp only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] at hχ
    simp [F, CPuzzleDef.lagPoint, hχ]
  have free (n : ℕ) (z : ℂ) : F n z ≠ 0 :=
    iterate_ne_zero boundary.1 (admissible n).1 (χ n z)
  have into (n : ℕ) : MapsTo (F n) unitDisk (CPuzzleDef.centralPiece c Γ 0) := by
    intro z hz
    have hmem : F n z ∈ CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 := by
      have hχ := (pair n).1.2.2.1 hz
      have source : CPuzzleDef.lagPoint c (x n) (q n) (q n) = x n := by simp [CPuzzleDef.lagPoint]
      change χ n z ∈ CPuzzleDef.puzzlePiece c Γ (m n + q n) (CPuzzleDef.lagPoint c (x n) (q n) (q n)) at hχ
      rw [source] at hχ
      have h := (admissible n).2 (q n) le_rfl
      rw [source] at h
      have hm := puzzlePiece_mapsTo h hχ
      change (Exp.f c)^[q n] (χ n z) ∈ CPuzzleDef.puzzlePiece c Γ (m n) ((Exp.f c)^[q n] (x n)) at hm
      simpa only [F, Function.comp_apply, CPuzzleDef.lagPiece, CPuzzleDef.lagPoint,
        Nat.add_zero, Nat.sub_zero] using hm
    rw [central n] at hmem
    exact connectedComponentIn_mono 0
      (compl_subset_compl.mpr (puzzleBoundaryAt_mono boundary (Nat.zero_le (m n)))) hmem
  have defined : CPuzzleDef.PuzzlePieceDefined c Γ 0 0 := by
    simpa [CPuzzleDef.PuzzlePieceDefined, CPuzzleDef.puzzleBoundaryAt] using boundary.2.2.2.2.1
  obtain ⟨a, ha, b, hb, hab⟩ := puzzlePiece_compl_nontrivial boundary defined
  have normal := normal_of_omits_two unitDisk (range F) a b domain hab
    (by rintro _ ⟨n, rfl⟩; exact hol n)
    (by
      rintro _ ⟨n, rfl⟩ z hz
      exact ⟨fun h => ha (h ▸ into n hz), fun h => hb (h ▸ into n hz)⟩)
  change TendstoLocallyUniformlyOn F (fun _ => 0) l unitDisk
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)]
  intro B hBsub hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra! hbad
  have pick (k : ℕ) : ∃ n, ‖F n 0‖ < 1 / ((k : ℝ) + 1) ∧
      ∃ z ∈ B, ε ≤ dist 0 (F n z) := by
    have ht : ∀ᶠ n in l, ‖F n 0‖ < 1 / ((k : ℝ) + 1) := by
      simpa only [mark] using small.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    by_contra! no
    exact hbad (ht.mono fun n hn ⟨z, hz, hdist⟩ => (no n hn z hz).not_ge hdist)
  choose s hs hbad' using pick
  have center : Tendsto (fun k => F (s k) 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hs k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, G, hφ, uniform, finite | infinite⟩ := normal_subsequence unitDisk (range F)
    domain (by rintro _ ⟨n, rfl⟩; exact hol n) normal (F ∘ s)
    (fun k => mem_range_self (s k))
  · obtain ⟨_, holG, conv⟩ := finite
    have atzero : D12Complex.scalarFinitePart G 0 = 0 :=
      tendsto_nhds_unique (conv.tendsto_at zero) (center.comp hφ.tendsto_atTop)
    have Gzero : EqOn (D12Complex.scalarFinitePart G) (fun _ => 0) unitDisk :=
      (D12Complex.Hurwitz.zero_free_or_identically_zero unitDisk _ _ domain
        (fun k => hol (s (φ k))) holG conv
        (fun k z _ => free (s (φ k)) z)).resolve_left (fun h => h 0 zero atzero)
    have u := (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).mp conv B hBsub hB
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp u ε hε).exists
    obtain ⟨z, hz, hzbad⟩ := hbad' (φ k)
    exact (not_lt_of_ge hzbad) (by simpa only [Gzero (hBsub hz), Function.comp_apply] using hk z hz)
  · have hclose := uniform {0} isCompact_singleton (singleton_subset_iff.mpr zero)
      (1 / 2) (by norm_num)
    have hbounded : ∀ᶠ k in atTop, ‖F (s (φ k)) 0‖ < 1 :=
      ((center.comp hφ.tendsto_atTop).norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < (1 : ℝ) by simp))
    obtain ⟨k, hk, hb⟩ := (hclose.and hbounded).exists
    have h := hk 0 (mem_singleton 0)
    rw [infinite zero] at h
    change Chordal.chordal sphereInfty (sphereFinite (F (s (φ k)) 0)) < 1 / 2 at h
    rw [(Chordal.chordal_infty.2 _).2] at h
    change 1 / Real.sqrt (1 + ‖F (s (φ k)) 0‖ ^ 2) < 1 / 2 at h
    have hroot : Real.sqrt (1 + ‖F (s (φ k)) 0‖ ^ 2) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      have hp := pow_le_one₀ (norm_nonneg (F (s (φ k)) 0)) hb.le (n := 2)
      exact ⟨by norm_num, by linarith⟩
    have hpos : 0 < Real.sqrt (1 + ‖F (s (φ k)) 0‖ ^ 2) := by positivity
    exact (not_lt_of_ge (one_div_le_one_div_of_le hpos hroot)) h


private theorem source_chart_data
    {l : Filter ℕ} {c : ℂ} {Γ : Set ℂ} {μ : ℂ → ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ}
    (regime : MRegime.MRegime c μ)
    (marks : ∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A)
    (unit : ∀ n, ‖μ (x n)‖ = 1) (error : M131.UniformDiskError μ x)
    (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    (small : TendstoLocallyUniformlyOn (fun n => (Exp.f c)^[q n] ∘ χ n)
      (fun _ => (0 : ℂ)) l unitDisk) :
    M131.ChartPullbackData l c (fun _ => unitDisk) unitDisk χ (fun _ => 0) 0 q μ := by
  rcases marks with ⟨A, hA, _, hx⟩
  have zero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have mark (n : ℕ) : χ n 0 = x n := by simpa [Specs.YeChenExp.CPuzzleDef.lagPoint] using (pair n).2
  have uni (n : ℕ) : UnivalentOn unitDisk (χ n) := ⟨(pair n).1.1, (pair n).1.2.2.2.2.1.injOn⟩
  obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
  have bounded : ∃ R : ℝ, ∀ᶠ n in l, ‖χ n 0‖ ≤ R :=
    ⟨R, Eventually.of_forall fun n => (mark n).symm ▸ hR (x n) (hx n)⟩
  refine ⟨regime.1.1, ⟨⟨0, zero⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩, zero,
    fun _ _ h => Eventually.of_forall fun _ => h, Eventually.of_forall uni, tendsto_const_nhds,
    Eventually.of_forall fun _ => ?_, bounded, ⟨unitDisk, Metric.isOpen_ball, zero, Or.inl small⟩,
    regime.1.2.2.2.1.1, ?_, ?_⟩
  · rw [regime.1.2.1]
    trivial
  · simpa only [mark] using unit
  · simpa only [mark] using error

private theorem disk_limit_nonvanishing {l : Filter ℕ} [l.NeBot]
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (converges : TendstoLocallyUniformlyOn f g l unitDisk)
    (hol : ∀ n, HolomorphicOn unitDisk (f n))
    (free : ∀ n z, z ∈ unitDisk → f n z ≠ 0)
    (center : g 0 ≠ 0) :
    ∀ z ∈ unitDisk, g z ≠ 0 := by
  intro z hz
  have hz' : ‖z‖ < 1 := by
    change dist z 0 < (1 : ℝ) at hz
    simpa only [dist_zero_right] using hz
  let R := (‖z‖ + 1) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  let B := Metric.ball (0 : ℂ) R
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ unitDisk := Metric.closedBall_subset_ball hR1
  have hB : B ⊆ unitDisk := Metric.ball_subset_closedBall.trans hsub
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (show IsOpen unitDisk from Metric.isOpen_ball)).mp converges _ hsub (isCompact_closedBall _ _)
  obtain ⟨s, _, hs⟩ := select_uniform_sequence hconv
    (Eventually.of_forall (fun _ => True.intro))
  have hG := converges.differentiableOn
    (Eventually.of_forall fun n z hz => ((hol n).2 z hz).differentiableWithinAt)
    (show IsOpen unitDisk from Metric.isOpen_ball)
  have lim : TendstoLocallyUniformlyOn (f ∘ s) g atTop B :=
    (hs.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have domain : IsDomain B :=
    ⟨⟨0, Metric.mem_ball_self hR⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  exact (D12Complex.Hurwitz.zero_free_or_identically_zero B _ _ domain
    (fun n => ⟨Metric.isOpen_ball, fun w hw => (hol (s n)).2 w (hB hw)⟩)
    ⟨Metric.isOpen_ball, fun w hw => (hG w (hB hw)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hB hw))⟩
    lim (fun n w hw => free (s n) w (hB hw))).resolve_right
      (fun h => center (h (Metric.mem_ball_self hR))) z (by
        change dist z 0 < R
        rw [dist_zero_right]
        dsimp [R]
        linarith)

private theorem normalized_lag_forward_deriv_norm
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ}
    (hc : c ≠ 0) (hi : 1 ≤ i) (hiq : i ≤ q)
    (pair : IsLagRiemannPair c Γ x q m i χ ψ) :
    ‖deriv (fun z => (Exp.f c)^[i] (χ z) / (‖lagPoint c x q 0‖ : ℂ)) 0‖ =
      ‖deriv (relativeLagMap c x q i χ) 0‖ := by
  let y₀ := CPuzzleDef.lagPoint c x q 0
  let L := relativeLagMap c x q i χ
  let F z := (Exp.f c)^[i] (χ z) / (‖y₀‖ : ℂ)
  have hy₀ : y₀ ≠ 0 := iterate_ne_zero hc (hi.trans hiq) x
  have Lzero : L 0 = 0 := by
    change (Exp.f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
    have hiter : (Exp.f c)^[i - 1] (lagPoint c x q i) = lagPoint c x q 1 :=
      iterate_mark hi hiq
    rw [pair.2, hiter, sub_self]
  have hL : DifferentiableAt ℂ L 0 :=
    ((hasDerivAt_iterate c (i - 1) (χ 0)).differentiableAt.comp 0
      (pair.1.1.2 0 (Metric.mem_ball_self zero_lt_one))).sub_const _
  have eq : F = fun z => y₀ / (‖y₀‖ : ℂ) * Complex.exp (L z) := by
    funext z
    change (Exp.f c)^[i] (χ z) / _ = _
    rw [relativeLagMap_exp hi hiq pair z]
    change y₀ * Complex.exp (L z) / (‖y₀‖ : ℂ) = _
    ring
  have unit : ‖y₀ / (‖y₀‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hy₀)]
  change ‖deriv F 0‖ = ‖deriv L 0‖
  have hd : HasDerivAt F (y₀ / (‖y₀‖ : ℂ) * (Complex.exp (L 0) * deriv L 0)) 0 := by
    rw [eq]
    exact ((Complex.hasDerivAt_exp _).comp 0 hL.hasDerivAt).const_mul _
  rw [hd.deriv, Lzero, Complex.exp_zero, one_mul, norm_mul, unit, one_mul]

theorem normalized_forward_deriv_ratio_tendsto
    {l : Filter ℕ} [l.NeBot] {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 = CPuzzleDef.centralPiece c Γ (m n))
    (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    : Tendsto (fun n =>
      ‖deriv (fun z => (Exp.f c)^[q n] (χ n z) / (‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ : ℂ)) 0‖ /
        relativeWidth c Γ (x n) (q n) (m n) (q n)) l (𝓝 2) := by
  let y n := CPuzzleDef.lagPoint c (x n) (q n) 0
  let F n z := (Exp.f c)^[q n] (χ n z) / (‖y n‖ : ℂ)
  obtain ⟨C, hC, estimate⟩ := relativeLagMap_deriv_error
  have small : Tendsto (fun n => C * Real.exp (-(lagHeight c Γ (x n) (q n) (m n) 0).toReal))
      l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp deep)).const_mul C
  let W n := relativeWidth c Γ (x n) (q n) (m n) (q n)
  change Tendsto (fun n => ‖deriv (F n) 0‖ / W n) l (𝓝 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [(tendsto_atTop.mp deep) 1] with n hd
  have wp : 0 < W n := by
    change 0 < (lagHeight c Γ (x n) (q n) (m n) 0).toReal *
      ∏ j ∈ Finset.Ico 1 (q n), CLossDef.B (lagHeight c Γ (x n) (q n) (m n) j).toReal
    exact mul_pos (zero_lt_one.trans_le hd) (Finset.prod_pos fun _ _ =>
      (B_bounds ENNReal.toReal_nonneg).1)
  let L := relativeLagMap c (x n) (q n) (q n) (χ n)
  have hderiv : ‖deriv (F n) 0‖ = ‖deriv L 0‖ :=
    normalized_lag_forward_deriv_norm boundary.1 (admissible n).1 le_rfl (pair n)
  rw [hderiv, Real.norm_eq_abs]
  apply abs_le.mpr
  have herr := abs_le.mp (estimate boundary (admissible n).2 (admissible n).1
    le_rfl (pair n) (central n) hd)
  let E := C * Real.exp (-(lagHeight c Γ (x n) (q n) (m n) 0).toReal)
  change -(E * W n) ≤ ‖deriv L 0‖ - 2 * W n ∧ ‖deriv L 0‖ - 2 * W n ≤ E * W n at herr
  change -E ≤ ‖deriv L 0‖ / W n - 2 ∧ ‖deriv L 0‖ / W n - 2 ≤ E
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ wp).mpr
    linarith [herr.1]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ wp).mpr
    linarith [herr.2]

private theorem normalized_forward_deriv_bounds
    {l : Filter ℕ} [l.NeBot] {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 = CPuzzleDef.centralPiece c Γ (m n))
    (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    {w : ℝ} (hw : 0 < w)
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    (lower : ∀ᶠ n in l, w ≤ relativeWidth c Γ (x n) (q n) (m n) (q n))
    : ∀ᶠ n in l,
      let W := relativeWidth c Γ (x n) (q n) (m n) (q n)
      let D := deriv (fun z =>
        (Exp.f c)^[q n] (χ n z) / (‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ : ℂ)) 0
      W ≤ ‖D‖ ∧ ‖D‖ ≤ 3 * W := by
  have ratio := normalized_forward_deriv_ratio_tendsto boundary admissible central pair deep
  have near := (tendsto_order.mp ratio)
  filter_upwards [lower, near.1 1 (by norm_num), near.2 3 (by norm_num)] with n hn hlo hhi
  have wp := hw.trans_le hn
  exact ⟨by simpa only [one_mul] using (le_div_iff₀ wp).mp hlo.le,
    (div_le_iff₀ wp).mp hhi.le⟩

private theorem forward_limit_regular
    {l : Filter ℕ} [l.NeBot] {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 = CPuzzleDef.centralPiece c Γ (m n))
    (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    {w : ℝ} (hw : 0 < w)
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    (lower : ∀ᶠ n in l, w ≤ relativeWidth c Γ (x n) (q n) (m n) (q n))
    (conv : Limits.CompactConvergesOn l (fun _ => unitDisk) unitDisk
      (fun n z => (Exp.f c)^[q n] (χ n z) / (‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ : ℂ)) G) :
    HolomorphicOn unitDisk G ∧ ∀ z ∈ unitDisk, deriv G z ≠ 0 ∧ G z ≠ 0 := by
  let y n := CPuzzleDef.lagPoint c (x n) (q n) 0
  let F n z := (Exp.f c)^[q n] (χ n z) / (‖y n‖ : ℂ)
  have zero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hy (n : ℕ) : y n ≠ 0 := by
    change (Exp.f c)^[q n - 0] (x n) ≠ 0
    rw [Nat.sub_zero]
    exact iterate_ne_zero boundary.1 (admissible n).1 (x n)
  have hyNorm (n : ℕ) : (‖y n‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy n))
  have hF (n : ℕ) : HolomorphicOn unitDisk (F n) :=
    ⟨Metric.isOpen_ball, fun z hz =>
      (((hasDerivAt_iterate c (q n) (χ n z)).differentiableAt.comp z
        ((pair n).1.1.2 z hz)).div_const _)⟩
  have diff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) unitDisk :=
    Eventually.of_forall fun n z hz => ((hF n).2 z hz).differentiableWithinAt
  have hconv : TendstoLocallyUniformlyOn F G l unitDisk :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).2
      fun B hB hBc => (conv hBc hB).2
  have hG := hconv.differentiableOn diff Metric.isOpen_ball
  have norm_center (n : ℕ) : ‖F n 0‖ = 1 := by
    have mark : χ n 0 = x n := by simpa [CPuzzleDef.lagPoint] using (pair n).2
    change ‖(Exp.f c)^[q n] (χ n 0) / (‖y n‖ : ℂ)‖ = 1
    rw [mark, show (Exp.f c)^[q n] (x n) = y n by simp [y, CPuzzleDef.lagPoint],
      norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hy n))]
  have center : ‖G 0‖ = 1 :=
    tendsto_nhds_unique ((hconv.tendsto_at zero).norm) (by simpa only [norm_center] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) l (𝓝 1)))
  have freeF (n : ℕ) (z : ℂ) (_ : z ∈ unitDisk) : F n z ≠ 0 :=
    div_ne_zero (iterate_ne_zero boundary.1 (admissible n).1 (χ n z)) (hyNorm n)
  have freeDeriv (n : ℕ) (z : ℂ) (hz : z ∈ unitDisk) : deriv (F n) z ≠ 0 := by
    have h := ((hasDerivAt_iterate c (q n) (χ n z)).comp z
      ((pair n).1.1.2 z hz).hasDerivAt).div_const (‖y n‖ : ℂ)
    rw [show deriv (F n) z = _ from h.deriv]
    exact div_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ => iterate_ne_zero boundary.1 (Nat.succ_pos j) (χ n z))
      (chart_deriv_ne_zero ⟨(pair n).1.1, (pair n).1.2.2.2.2.1.injOn⟩ hz)) (hyNorm n)
  have big : ∀ᶠ n in l, w ≤ ‖deriv (F n) 0‖ :=
    lower.mp ((normalized_forward_deriv_bounds boundary admissible central pair hw deep lower).mono
      fun _ hb hlow => hlow.trans hb.1)
  have deriv_conv := hconv.deriv diff Metric.isOpen_ball
  have deriv_center : deriv G 0 ≠ 0 := norm_pos_iff.mp
    (hw.trans_le (ge_of_tendsto (deriv_conv.tendsto_at zero).norm big))
  have deriv_hol (n : ℕ) : HolomorphicOn unitDisk (deriv (F n)) := by
    have hd : DifferentiableOn ℂ (F n) unitDisk := fun z hz =>
      ((hF n).2 z hz).differentiableWithinAt
    have analytic := hd.analyticOnNhd (hF n).1
    exact ⟨Metric.isOpen_ball, fun z hz => (analytic z hz).deriv.differentiableAt⟩
  exact ⟨⟨Metric.isOpen_ball, fun z hz => (hG z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)⟩,
    fun z hz => ⟨disk_limit_nonvanishing deriv_conv deriv_hol freeDeriv deriv_center z hz,
      disk_limit_nonvanishing hconv hF freeF (by intro h; simp [h] at center) z hz⟩⟩

private theorem univalent_of_deriv_close {F : ℂ → ℂ} {a : ℂ} {s : ℝ}
    (a_ne : a ≠ 0) (hF : HolomorphicOn (disk 0 s) F)
    (close : ∀ z ∈ disk 0 s, ‖deriv F z - a‖ ≤ ‖a‖ / 2) :
    UnivalentOn (disk 0 s) F := by
  refine ⟨hF, fun z hz v hv he => ?_⟩
  let D u := F u - a * u
  have derivD (u : ℂ) (hu : u ∈ disk 0 s) :
      HasDerivAt D (deriv F u - a) u := by
    change HasDerivAt (F - fun v => a * v) (deriv F u - a) u
    simpa only [id_eq, mul_one] using ((hF.2 u hu).hasDerivAt.sub
      ((hasDerivAt_id u).const_mul a))
  have lipschitz := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := D) (fun u hu => (derivD u hu).differentiableAt)
    (fun u hu => by rw [(derivD u hu).deriv]; exact close u hu) (convex_ball (0 : ℂ) s) hz hv
  have eq : D v - D z = a * (z - v) := by
    dsimp [D]
    rw [he]
    ring
  rw [eq, norm_mul, norm_sub_rev z v] at lipschitz
  have hzero : ‖v - z‖ = 0 := by
    by_contra h
    have hp := mul_pos (norm_pos_iff.mpr a_ne) (norm_pos_iff.mpr (norm_ne_zero_iff.mp h))
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

private theorem univalent_near_center_of_convergence {l : Filter ℕ} [l.NeBot]
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hol : ∀ n, HolomorphicOn unitDisk (F n))
    (conv : TendstoLocallyUniformlyOn F G l unitDisk) (regular : deriv G 0 ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ᶠ n in l,
      UnivalentOn (disk 0 s) (F n) ∧ ‖deriv G 0‖ / 2 ≤ ‖deriv (F n) 0‖ := by
  have diff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) unitDisk :=
    Eventually.of_forall fun n z hz => ((hol n).2 z hz).differentiableWithinAt
  have zero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have analytic := (conv.differentiableOn diff Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  have hcont := (analytic 0 zero).deriv.continuousAt
  have hp : 0 < ‖deriv G 0‖ / 4 := div_pos (norm_pos_iff.mpr regular) (by norm_num)
  obtain ⟨t, ht, around⟩ := Metric.continuousAt_iff.mp hcont _ hp
  let s := min (t / 2) (1 / 2)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hst : s < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hclosed : Metric.closedBall (0 : ℂ) s ⊆ unitDisk :=
    fun z hz => Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hs1)
  have dc := conv.deriv diff Metric.isOpen_ball
  have du := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp dc
    (Metric.closedBall 0 s) hclosed (isCompact_closedBall _ _)
  refine ⟨s, hs, hs1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp du _ hp] with n hn
  have near (z : ℂ) (hz : z ∈ disk 0 s) : ‖deriv (F n) z - deriv G 0‖ ≤ ‖deriv G 0‖ / 2 := by
    have hd := hn z (Metric.ball_subset_closedBall hz)
    have hg := around (show dist z 0 < t from (Metric.mem_ball.mp hz).trans hst)
    change dist (deriv G z) (deriv (F n) z) < _ at hd
    calc
      _ ≤ ‖deriv (F n) z - deriv G z‖ + ‖deriv G z - deriv G 0‖ := by
        simpa only [dist_eq_norm] using dist_triangle (deriv (F n) z) (deriv G z) (deriv G 0)
      _ ≤ _ := by rw [← dist_eq_norm, dist_comm (deriv (F n) z), ← dist_eq_norm]; linarith
  refine ⟨univalent_of_deriv_close regular
    ⟨Metric.isOpen_ball, fun z hz => (hol n).2 z (Metric.ball_subset_ball hs1.le hz)⟩ near, ?_⟩
  have lower := norm_sub_norm_le (deriv G 0) (deriv (F n) 0)
  rw [norm_sub_rev] at lower
  linarith [near 0 (Metric.mem_ball_self hs)]

private theorem relative_inverse_of_univalent_forward
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ : ℂ → ℂ} {s d : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (admissible : PuzzleAdmissible c Γ x q m)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < d)
    (univ : UnivalentOn (disk 0 s)
      (fun z => (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)))
    (size : d ≤ s * ‖deriv (fun z =>
      (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖ / 4) :
    ∃ h, IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) d h := by
  let y := CPuzzleDef.lagPoint c x q 0
  let F z := (Exp.f c)^[q] (χ z) / (‖y‖ : ℂ)
  have yn : y ≠ 0 := iterate_ne_zero boundary.1 hq _
  have ynorm : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr yn)
  let a := (‖y‖ : ℂ) / y
  have an : a ≠ 0 := div_ne_zero ynorm yn
  let L z := a * F z - 1
  have affine (z : ℂ) : L z = (Exp.f c)^[q] (χ z) / y - 1 := by
    dsimp [a, F, L]
    congr 1
    field_simp
  have mark : χ 0 = x := by simpa [CPuzzleDef.lagPoint] using pair.2
  have Lzero : L 0 = 0 := by
    rw [affine, mark]
    change y / y - 1 = 0
    rw [div_self yn, sub_self]
  have identity (z : ℂ) : (Exp.f c)^[q] (χ z) = relativeTerminal y (L z) := by
    change (Exp.f c)^[q] (χ z) = y * (1 + L z)
    rw [affine]
    field_simp
    ring
  have hL : UnivalentOn (disk 0 s) L := by
    refine ⟨⟨Metric.isOpen_ball, fun z hz => ((univ.1.2 z hz).const_mul a).sub_const 1⟩, ?_⟩
    intro z hz v hv eq
    apply univ.2 hz hv
    exact mul_left_cancel₀ an (sub_left_inj.mp eq)
  have derivEq : ‖deriv L 0‖ = ‖deriv F 0‖ := by
    have derivL : HasDerivAt L (a * deriv F 0) 0 :=
      (((univ.1.2 0 (Metric.mem_ball_self hs)).hasDerivAt).const_mul a).sub_const 1
    have na : ‖a‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr yn)]
    rw [derivL.deriv, norm_mul, na, one_mul]
  have hsize : d ≤ s * ‖deriv L 0‖ / 4 := by rwa [derivEq]
  obtain ⟨h, hh, _⟩ := inverse_from_displacement boundary admissible le_rfl pair
    hs (Metric.ball_subset_ball hs1) hd hsize hL Lzero identity
  have self : CPuzzleDef.lagPoint c x q q = x := by simp [CPuzzleDef.lagPoint]
  exact ⟨h, by simpa only [self] using hh⟩

/-- On a subsequence with a regular normalized forward limit, the centered
relative inverses exist on a common disk. Its radius may depend on the limit. -/
theorem relative_inverse_of_forward_convergence
    {l : Filter ℕ} [l.NeBot] {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (pair : ∀ n, CHeightDef.IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    (conv : TendstoLocallyUniformlyOn
      (fun n z => (Exp.f c)^[q n] (χ n z) / (‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ : ℂ))
      G l unitDisk) (regular : deriv G 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in l, ∃ h : ℂ → ℂ,
      IsLagInverse c (CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)) (q n) (x n)
        (relativeTerminal (CPuzzleDef.lagPoint c (x n) (q n) 0)) d h := by
  let y n := CPuzzleDef.lagPoint c (x n) (q n) 0
  let F n z := (Exp.f c)^[q n] (χ n z) / (‖y n‖ : ℂ)
  have hol (n : ℕ) : HolomorphicOn unitDisk (F n) :=
    ⟨Metric.isOpen_ball, fun z hz =>
      (((hasDerivAt_iterate c (q n) (χ n z)).differentiableAt.comp z
        ((pair n).1.1.2 z hz)).div_const _)⟩
  obtain ⟨s, hs, hs1, near⟩ := univalent_near_center_of_convergence hol conv regular
  let d := s * ‖deriv G 0‖ / 8
  have hd : 0 < d := div_pos (mul_pos hs (norm_pos_iff.mpr regular)) (by norm_num)
  refine ⟨d, hd, ?_⟩
  filter_upwards [near] with n hn
  apply relative_inverse_of_univalent_forward boundary (admissible n).1 (admissible n).2
    (pair n) hs hs1.le hd hn.1
  have bound := mul_le_mul_of_nonneg_left hn.2 hs.le
  dsimp [d]
  linarith

private theorem second_deriv_bound_on_half_disk {F : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hol : HolomorphicOn (disk 0 R) F)
    (bound : ∀ z ∈ disk 0 R, ‖F z‖ ≤ M) :
    ∀ t ∈ disk 0 (R / 2), ‖deriv (deriv F) t‖ ≤ 2 * M / (R / 4) ^ 2 := by
  intro t ht
  have hr : 0 < R / 4 := by linarith
  have subdisk : Metric.closedBall t (R / 4) ⊆ disk 0 R := by
    intro z hz
    exact Metric.mem_ball.mpr (by
      linarith [Metric.mem_closedBall.mp hz, Metric.mem_ball.mp ht, dist_triangle z t 0])
  have diff : DiffContOnCl ℂ F (Metric.ball t (R / 4)) := by
    refine ⟨fun z hz => (hol.2 z (subdisk (Metric.ball_subset_closedBall hz))).differentiableWithinAt, ?_⟩
    rw [closure_ball _ hr.ne']
    exact fun z hz => (hol.2 z (subdisk hz)).continuousAt.continuousWithinAt
  have estimate := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr diff
    (fun z hz => bound z (subdisk (Metric.sphere_subset_closedBall hz)))
  simpa [iteratedDeriv_succ', show (2 : ℕ).factorial = 2 by decide] using estimate

/-- A bound on the normalized forward map on any common disk, together
with a lower center derivative bound, gives a quantitative inverse disk. -/
theorem relative_inverse_of_bounded_forward
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ : ℂ → ℂ} {R M w : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (admissible : PuzzleAdmissible c Γ x q m)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 ≤ M) (hw : 0 < w)
    (bound : ∀ z ∈ disk 0 R,
      ‖(Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)‖ ≤ M)
    (lower : w ≤ ‖deriv (fun z =>
      (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖) :
    let C := 2 * M / (R / 4) ^ 2
    let s := min (R / 2) (w / (2 * (C + 1)))
    ∃ h, IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) (s * w / 4) h := by
  let C := 2 * M / (R / 4) ^ 2
  change ∃ h, IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
    (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) (min (R / 2) (w / (2 * (C + 1))) * w / 4) h
  let s := min (R / 2) (w / (2 * (C + 1)))
  let F z := (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : 0 < s := lt_min (by linarith) (by positivity)
  have hsHalf : s ≤ R / 2 := min_le_left _ _
  have hHalf : R / 2 ≤ R := by linarith
  have hol : HolomorphicOn (disk 0 R) F :=
    ⟨Metric.isOpen_ball, fun z hz =>
      (((hasDerivAt_iterate c q (χ z)).differentiableAt.comp z
        (pair.1.1.2 z (Metric.ball_subset_ball hR1 hz))).div_const _)⟩
  have analytic : AnalyticOnNhd ℂ F (disk 0 R) :=
    (show DifferentiableOn ℂ F (disk 0 R) from
      fun z hz => (hol.2 z hz).differentiableWithinAt).analyticOnNhd Metric.isOpen_ball
  have variation (z : ℂ) (hz : z ∈ disk 0 s) :
      ‖deriv F z - deriv F 0‖ ≤ ‖deriv F 0‖ / 2 := by
    have estimate := (convex_ball (0 : ℂ) (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (analytic t (Metric.ball_subset_ball hHalf ht)).deriv.differentiableAt)
      (second_deriv_bound_on_half_disk hR hol bound) (Metric.mem_ball_self (by linarith))
      (Metric.ball_subset_ball hsHalf hz)
    have hzNorm : ‖z‖ ≤ s := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le
    have hsSmall : s ≤ w / (2 * (C + 1)) := min_le_right _ _
    have hsMul := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hsSmall
    rw [sub_zero] at estimate
    have hmul := mul_le_mul_of_nonneg_left hzNorm hC
    nlinarith
  have hF := univalent_of_deriv_close (norm_pos_iff.mp (hw.trans_le lower))
    ⟨Metric.isOpen_ball, fun z hz => hol.2 z (Metric.ball_subset_ball (hsHalf.trans hHalf) hz)⟩
    variation
  exact relative_inverse_of_univalent_forward boundary hq admissible pair hs
    (hsHalf.trans (hHalf.trans hR1)) (by positivity) hF
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lower hs.le) (by norm_num))

/-- A bound on the logarithmic displacement divided by its width yields
a relative inverse disk with radius proportional to the capped width. -/
theorem relative_inverse_of_bounded_logarithmic_displacement
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ : ℂ → ℂ} {R M : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (admissible : PuzzleAdmissible c Γ x q m)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 ≤ M)
    (hW : 0 < relativeWidth c Γ x q m q)
    (bound : ∀ z ∈ disk 0 R, ‖relativeLagMap c x q q χ z‖ ≤ M * relativeWidth c Γ x q m q)
    (lower : relativeWidth c Γ x q m q ≤ ‖deriv (relativeLagMap c x q q χ) 0‖) :
    let C := 2 * M / (R / 4) ^ 2
    let s := min (R / 2) (1 / (2 * (C + 1)))
    let δ := s / 8
    ∃ h, IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0))
      (δ * min 1 (relativeWidth c Γ x q m q)) h := by
  let C := 2 * M / (R / 4) ^ 2
  let s := min (R / 2) (1 / (2 * (C + 1)))
  let δ := s / 8
  let W := relativeWidth c Γ x q m q
  let L := relativeLagMap c x q q χ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsHalf : s ≤ R / 2 := min_le_left _ _
  have hHalf : R / 2 ≤ R := by linarith
  have hd : 0 < δ := by positivity
  have hdHalf : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hol : HolomorphicOn (disk 0 R) L := by
    refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
    exact ((hasDerivAt_iterate c (q - 1) (χ z)).differentiableAt.comp z
      (pair.1.1.2 z (Metric.ball_subset_ball hR1 hz))).sub_const _
  have analytic : AnalyticOnNhd ℂ L (disk 0 R) :=
    (show DifferentiableOn ℂ L (disk 0 R) from
      fun z hz => (hol.2 z hz).differentiableWithinAt).analyticOnNhd Metric.isOpen_ball
  have second (z : ℂ) (hz : z ∈ disk 0 (R / 2)) :
      ‖deriv (deriv L) z‖ ≤ C * W := by
    have hb := second_deriv_bound_on_half_disk hR hol bound z hz
    convert hb using 1
    dsimp [C]
    ring
  have variation (z : ℂ) (hz : z ∈ disk 0 s) :
      ‖deriv L z - deriv L 0‖ ≤ ‖deriv L 0‖ / 2 := by
    have estimate := (convex_ball (0 : ℂ) (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (analytic t (Metric.ball_subset_ball hHalf ht)).deriv.differentiableAt)
      second (Metric.mem_ball_self (by linarith)) (Metric.ball_subset_ball hsHalf hz)
    have hzNorm : ‖z‖ ≤ s := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le
    have hsSmall : s ≤ 1 / (2 * (C + 1)) := min_le_right _ _
    have hsMul := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hsSmall
    have hCs : C * s ≤ 1 / 2 := by nlinarith
    rw [sub_zero] at estimate
    calc
      _ ≤ (C * W) * ‖z‖ := estimate
      _ ≤ (C * W) * s := mul_le_mul_of_nonneg_left hzNorm (mul_nonneg hC hW.le)
      _ = (C * s) * W := by ring
      _ ≤ ‖deriv L 0‖ / 2 := by linarith [mul_le_mul_of_nonneg_right hCs hW.le]
  have uni := univalent_of_deriv_close (norm_pos_iff.mp (hW.trans_le lower))
    ⟨Metric.isOpen_ball, fun z hz => hol.2 z (Metric.ball_subset_ball (hsHalf.trans hHalf) hz)⟩
    variation
  have self : CPuzzleDef.lagPoint c x q q = x := by simp [CPuzzleDef.lagPoint]
  have zero : L 0 = 0 := by
    have mark := pair.2.trans self
    change (Exp.f c)^[q - 1] (χ 0) - (Exp.f c)^[q - 1] x = 0
    rw [mark, sub_self]
  have size : 2 * δ * W ≤ s * ‖deriv L 0‖ / 4 := by
    calc
      _ = s * W / 4 := by dsimp [δ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lower hs.le) (by norm_num)
  obtain ⟨g, hg, _⟩ := inverse_from_displacement boundary admissible le_rfl pair hs
    (Metric.ball_subset_ball (hsHalf.trans (hHalf.trans hR1))) (by positivity) size uni zero
    (relativeLagMap_exp hq le_rfl pair)
  have h := (relative_from_logarithmic hd hdHalf hW hg).1
  exact ⟨_, by simpa only [self] using h⟩

/-- A one-sided bound on the growth of the forward map is enough for an
inverse disk of radius proportional to the capped width. -/
theorem relative_inverse_of_forward_growth_bound
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ : ℂ → ℂ} {R M : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (admissible : PuzzleAdmissible c Γ x q m)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 < M)
    (hW : 0 < relativeWidth c Γ x q m q)
    (growth : ∀ z ∈ disk 0 R,
      ‖(Exp.f c)^[q] (χ z)‖ ≤ ‖CPuzzleDef.lagPoint c x q 0‖ *
        Real.exp (M * relativeWidth c Γ x q m q))
    (lower : relativeWidth c Γ x q m q ≤ ‖deriv (relativeLagMap c x q q χ) 0‖) :
    let C := 4 * M / (R / 8) ^ 2
    let s := min (R / 4) (1 / (2 * (C + 1)))
    let δ := s / 8
    ∃ h, IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0))
      (δ * min 1 (relativeWidth c Γ x q m q)) h := by
  let W := relativeWidth c Γ x q m q
  let L := relativeLagMap c x q q χ
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (iterate_ne_zero boundary.1 hq x)
  have reBound : MapsTo L (disk 0 R) {z | z.re ≤ M * W} := by
    intro z hz
    have hzGrowth := growth z hz
    rw [relativeLagMap_exp hq le_rfl pair z] at hzGrowth
    change ‖y * Complex.exp (L z)‖ ≤ ‖y‖ * Real.exp (M * W) at hzGrowth
    rw [norm_mul, Complex.norm_exp] at hzGrowth
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hy).mp hzGrowth)
  have Lzero : L 0 = 0 := by
    have mark : χ 0 = x := by simpa [CPuzzleDef.lagPoint] using pair.2
    change (Exp.f c)^[q - 1] (χ 0) - (Exp.f c)^[q - 1] x = 0
    rw [mark, sub_self]
  have diff : DifferentiableOn ℂ L (disk 0 R) := by
    intro z hz
    exact (((hasDerivAt_iterate c (q - 1) (χ z)).differentiableAt.comp z
      (pair.1.1.2 z (Metric.ball_subset_ball hR1 hz))).sub_const _).differentiableWithinAt
  have bound (z : ℂ) (hz : z ∈ disk 0 (R / 2)) : ‖L z‖ ≤ (2 * M) * W := by
    have hhalf : R / 2 ≤ R := by linarith
    have hzNorm : ‖z‖ < R / 2 := by simpa only [dist_zero_right] using Metric.mem_ball.mp hz
    have bc := Complex.borelCaratheodory_zero (mul_pos hM hW) diff reBound hR
      (Metric.ball_subset_ball hhalf hz) Lzero
    refine bc.trans ((div_le_iff₀ (by linarith : 0 < R - ‖z‖)).mpr ?_)
    have hnum : ‖z‖ ≤ R - ‖z‖ := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnum (show 0 ≤ 2 * (M * W) by positivity)
  simpa only [← mul_assoc, div_div, show (2 : ℝ) * 2 = 4 by norm_num,
    show (2 : ℝ) * 4 = 8 by norm_num] using
    (relative_inverse_of_bounded_logarithmic_displacement boundary hq admissible pair
      (R := R / 2) (M := 2 * M) (by positivity) (by linarith) (by positivity)
      hW bound lower)

private theorem normalized_inverse_chart
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ h : ℂ → ℂ} {d B : ℝ}
    (boundary : PuzzleBoundary c Γ) (hi : 1 ≤ i) (hiq : i ≤ q)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m i χ ψ)
    (branch : IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m i) i (lagPoint c x q i)
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) d h)
    (hB : 0 < B)
    (upper : ‖deriv (fun z =>
      (Exp.f c)^[i] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖ ≤ B) :
    let J := ψ ∘ h
    let y := CPuzzleDef.lagPoint c x q 0
    J 0 = 0 ∧ HolomorphicOn (disk 0 d) J ∧ MapsTo J (disk 0 d) unitDisk ∧
      disk 0 (d / (4 * B)) ⊆ J '' disk 0 d ∧
      ∀ v ∈ disk 0 d, (Exp.f c)^[i] (χ (J v)) / (‖y‖ : ℂ) =
        (y / (‖y‖ : ℂ)) * (1 + v) := by
  let y := CPuzzleDef.lagPoint c x q 0
  let F z := (Exp.f c)^[i] (χ z) / (‖y‖ : ℂ)
  let J := ψ ∘ h
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 (hi.trans hiq) x
  have hz0 : (0 : ℂ) ∈ disk 0 d := Metric.mem_ball_self branch.1
  have unit0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have mark : χ 0 = lagPoint c x q i := pair.2
  have Jzero : J 0 = 0 := by
    change ψ (h 0) = 0
    rw [branch.2.1, ← mark]
    exact pair.1.2.2.2.2.1 unit0
  have Jhol : UnivalentOn (disk 0 d) J := by
    refine ⟨⟨Metric.isOpen_ball, fun z hz =>
      (pair.1.2.1.2 _ (branch.2.2.2.1 hz)).comp z (branch.2.2.1.1.2 z hz)⟩, ?_⟩
    intro z hz v hv eq
    apply branch.2.2.1.2 hz hv
    have hz' := pair.1.2.2.2.2.2 (branch.2.2.2.1 hz)
    have hv' := pair.1.2.2.2.2.2 (branch.2.2.2.1 hv)
    exact hz'.symm.trans ((congrArg χ eq).trans hv')
  let a := y / (‖y‖ : ℂ)
  have na : ‖a‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hy)]
  have forward (v : ℂ) (hv : v ∈ disk 0 d) : F (J v) = a * (1 + v) := by
    have preimage := pair.1.2.2.2.2.2 (branch.2.2.2.1 hv)
    have eq := branch.2.2.2.2 hv
    change (Exp.f c)^[i] (χ (ψ (h v))) / (‖y‖ : ℂ) = _
    rw [preimage]
    change (Exp.f c)^[i] (h v) = y * (1 + v) at eq
    rw [eq]
    dsimp [a]
    ring
  have diffF : DifferentiableAt ℂ F 0 :=
    (((hasDerivAt_iterate c i (χ 0)).differentiableAt.comp 0 (pair.1.1.2 _ unit0)).div_const _)
  have chain := (Jzero.symm ▸ diffF.hasDerivAt : HasDerivAt F (deriv F 0) (J 0)).comp 0
    (Jhol.1.2 0 hz0).hasDerivAt
  have affine : HasDerivAt (fun v : ℂ => a * (1 + v)) a 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul a
  have eq : F ∘ J =ᶠ[𝓝 0] fun v => a * (1 + v) := by
    have near : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ disk 0 d := Metric.ball_mem_nhds _ branch.1
    exact near.mono forward
  have prod : ‖deriv F 0‖ * ‖deriv J 0‖ = 1 := by
    have derivEq := chain.deriv.symm.trans (affine.congr_of_eventuallyEq eq).deriv
    simpa only [norm_mul, na] using congrArg norm derivEq
  have mag : 1 / B ≤ ‖deriv J 0‖ := by
    apply (div_le_iff₀ hB).mpr
    calc
      1 = ‖deriv F 0‖ * ‖deriv J 0‖ := prod.symm
      _ ≤ B * ‖deriv J 0‖ := mul_le_mul_of_nonneg_right upper (norm_nonneg _)
      _ = _ := mul_comm _ _
  have disks : d / (4 * B) ≤ d * ‖deriv J 0‖ / 4 := by
    calc
      _ = d * (1 / B) / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mag branch.1.le) (by norm_num)
  have image := quarter J 0 d branch.1 Jhol
  rw [Jzero] at image
  exact ⟨Jzero, Jhol.1, fun z hz => pair.1.2.2.2.1 (branch.2.2.2.1 hz),
    fun _ hz => image (Metric.ball_subset_ball disks hz), forward⟩

/-- A centered relative inverse on a disk and an upper bound for the normalized
center derivative give a bound for the normalized forward map near zero. -/
theorem forward_bound_of_relative_inverse
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ h : ℂ → ℂ} {d B : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (branch : IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) d h)
    (hB : 0 < B)
    (upper : ‖deriv (fun z =>
      (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖ ≤ B) :
    ∀ z ∈ disk 0 (d / (4 * B)),
      ‖(Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)‖ ≤ 1 + d := by
  obtain ⟨_, _, _, image, forward⟩ := normalized_inverse_chart boundary hq le_rfl pair
    (by simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using branch) hB upper
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 hq x
  have na : ‖y / (‖y‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hy)]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := image hz
  rw [forward v hv, norm_mul, na, one_mul]
  exact (norm_add_le _ _).trans (by simpa using (Metric.mem_ball.mp hv).le)

/-- A relative inverse gives a displacement bound on a disk in the marked
source chart. The bound is proportional to the inverse radius. -/
theorem logarithmic_displacement_bound_of_relative_inverse
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ h : ℂ → ℂ} {d B : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (branch : IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) d h)
    (hd : d ≤ 1 / 2) (hB : 0 < B)
    (upper : ‖deriv (fun z =>
      (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖ ≤ B) :
    ∀ z ∈ disk 0 (d / (4 * B)), ‖relativeLagMap c x q q χ z‖ ≤ 2 * d := by
  let y := CPuzzleDef.lagPoint c x q 0
  let J := ψ ∘ h
  let L := relativeLagMap c x q q χ
  let P := L ∘ J
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 hq x
  have hyNorm : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  obtain ⟨Jzero, Jhol, Jmap, image, forward⟩ := normalized_inverse_chart boundary hq le_rfl pair
    (by simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using branch) hB upper
  have Pzero : P 0 = 0 := by
    change L (J 0) = 0
    rw [show J 0 = 0 from Jzero]
    have mark : χ 0 = x := by simpa [CPuzzleDef.lagPoint] using pair.2
    change (Exp.f c)^[q - 1] (χ 0) - (Exp.f c)^[q - 1] x = 0
    rw [mark, sub_self]
  have hexp (v : ℂ) (hv : v ∈ disk 0 d) : Complex.exp (P v) = 1 + v := by
    have eq := forward v hv
    rw [relativeLagMap_exp hq le_rfl pair] at eq
    change y * Complex.exp (P v) / (‖y‖ : ℂ) = y / (‖y‖ : ℂ) * (1 + v) at eq
    have hex : y * Complex.exp (P v) = y * (1 + v) := by
      calc
        _ = (y * Complex.exp (P v) / (‖y‖ : ℂ)) * (‖y‖ : ℂ) := by
          rw [div_mul_cancel₀ _ hyNorm]
        _ = _ := by rw [eq]; field_simp
    exact mul_left_cancel₀ hy hex
  have deriv_bound (v : ℂ) (hv : v ∈ disk 0 d) : ‖deriv P v‖ ≤ 2 := by
    have diffL : DifferentiableAt ℂ L (J v) :=
      ((hasDerivAt_iterate c (q - 1) (χ (J v))).differentiableAt.comp _
        (pair.1.1.2 _ (Jmap hv))).sub_const _
    have diffP : DifferentiableAt ℂ P v := diffL.comp _ (Jhol.2 v hv)
    have expP := (Complex.hasDerivAt_exp (P v)).comp v diffP.hasDerivAt
    have linear := (hasDerivAt_id v).const_add (1 : ℂ)
    have eq : Complex.exp ∘ P =ᶠ[𝓝 v] fun z => 1 + z := by
      have near : ∀ᶠ z in 𝓝 v, z ∈ disk 0 d := Metric.isOpen_ball.mem_nhds hv
      exact near.mono hexp
    have prod := expP.deriv.symm.trans (linear.congr_of_eventuallyEq eq).deriv
    have normProd : ‖1 + v‖ * ‖deriv P v‖ = 1 := by
      rw [hexp v hv] at prod
      simpa only [norm_mul, norm_one] using congrArg norm prod
    have hvNorm : ‖v‖ < d := by simpa only [Metric.mem_ball, dist_zero_right] using Metric.mem_ball.mp hv
    have hvLower : 1 / 2 ≤ ‖(1 : ℂ) + v‖ := by
      have triangle := norm_sub_le ((1 : ℂ) + v) v
      rw [add_sub_cancel_right, norm_one] at triangle
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hvLower (norm_nonneg (deriv P v))]
  intro z hz
  obtain ⟨v, hv, hzv⟩ := image hz
  have diffP (t : ℂ) (ht : t ∈ disk 0 d) : DifferentiableAt ℂ P t :=
    (((hasDerivAt_iterate c (q - 1) (χ (J t))).differentiableAt.comp _
      (pair.1.1.2 _ (Jmap ht))).sub_const _).comp _ (Jhol.2 t ht)
  have estimate := (convex_ball (0 : ℂ) d).norm_image_sub_le_of_norm_deriv_le diffP
    deriv_bound (Metric.mem_ball_self branch.1) hv
  change J v = z at hzv
  rw [Pzero, sub_zero, sub_zero] at estimate
  change ‖L (J v)‖ ≤ _ at estimate
  rw [hzv] at estimate
  have hvNorm : ‖v‖ ≤ d := (show ‖v‖ < d by
    simpa only [Metric.mem_ball, dist_zero_right] using Metric.mem_ball.mp hv).le
  exact estimate.trans (mul_le_mul_of_nonneg_left hvNorm (by norm_num))

/-- The capped-width inverse radius yields a uniform bound on the
width-normalized logarithmic displacement when the widths have an upper bound. -/
theorem logarithmic_displacement_bound_of_scaled_inverse
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {χ ψ h : ℂ → ℂ} {δ C : ℝ}
    (boundary : PuzzleBoundary c Γ) (hq : 1 ≤ q)
    (pair : CHeightDef.IsLagRiemannPair c Γ x q m q χ ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hW : 0 < relativeWidth c Γ x q m q) (hC : relativeWidth c Γ x q m q ≤ C)
    (branch : IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) (δ * min 1 (relativeWidth c Γ x q m q)) h)
    (upper : ‖deriv (fun z =>
      (Exp.f c)^[q] (χ z) / (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖ ≤
        3 * relativeWidth c Γ x q m q) :
    ∀ z ∈ disk 0 (δ / (12 * max 1 C)),
      ‖relativeLagMap c x q q χ z‖ ≤ 2 * δ * relativeWidth c Γ x q m q := by
  let W := relativeWidth c Γ x q m q
  have hd : δ * min 1 W ≤ 1 / 2 :=
    (mul_le_of_le_one_right hδ.le (min_le_left _ _)).trans hδ'
  have hmax : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  have hratio : W ≤ max 1 C * min 1 W := by
    rw [mul_min_of_nonneg 1 W hmax.le, mul_one]
    exact le_min (hC.trans (le_max_right _ _)) (le_mul_of_one_le_left hW.le (le_max_left _ _))
  have radius : δ / (12 * max 1 C) ≤ (δ * min 1 W) / (4 * (3 * W)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = 12 * δ * W := by ring
      _ ≤ 12 * δ * (max 1 C * min 1 W) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  intro z hz
  have bound := logarithmic_displacement_bound_of_relative_inverse boundary hq pair branch hd
    (show 0 < 3 * W by positivity) upper z (Metric.ball_subset_ball radius hz)
  calc
    _ ≤ 2 * (δ * min 1 W) := bound
    _ = (2 * δ) * min 1 W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

/-- For histories of bounded and bounded-below width, the existence of a
common inverse disk is equivalent to local boundedness of the normalized
forward maps on some common neighborhood of the center. -/
theorem relative_inverse_iff_forward_bounded
    {l : Filter ℕ} [l.NeBot] {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ} {w C : ℝ}
    (boundary : PuzzleBoundary c Γ)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (central : ∀ n, CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0 = CPuzzleDef.centralPiece c Γ (m n))
    (pair : ∀ n, CHeightDef.IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n))
    (hw : 0 < w) (hC : 0 < C)
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop)
    (lower : ∀ᶠ n in l, w ≤ relativeWidth c Γ (x n) (q n) (m n) (q n))
    (upper : ∀ᶠ n in l, relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C) :
    (∃ d : ℝ, 0 < d ∧ ∀ᶠ n in l, ∃ h : ℂ → ℂ,
      IsLagInverse c (CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)) (q n) (x n)
        (relativeTerminal (CPuzzleDef.lagPoint c (x n) (q n) 0)) d h) ↔
    (∃ R M : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 ≤ M ∧ ∀ᶠ n in l, ∀ z ∈ disk 0 R,
      ‖(Exp.f c)^[q n] (χ n z) / (‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ : ℂ)‖ ≤ M) := by
  have derivativeBounds := normalized_forward_deriv_bounds boundary admissible central pair hw deep lower
  constructor
  · rintro ⟨d, hd, branches⟩
    let R := min 1 (d / (4 * (3 * C)))
    have hR : 0 < R := lt_min zero_lt_one (by positivity)
    refine ⟨R, 1 + d, hR, min_le_left _ _, by positivity, ?_⟩
    filter_upwards [branches, derivativeBounds, upper] with n branch B hW
    obtain ⟨h, hh⟩ := branch
    have forward := forward_bound_of_relative_inverse boundary (admissible n).1
      (pair n) hh (show 0 < 3 * C by positivity) (B.2.trans (by linarith))
    exact fun z hz => forward z (Metric.ball_subset_ball (min_le_right _ _) hz)
  · rintro ⟨R, M, hR, hR1, hM, bounded⟩
    let A := 2 * M / (R / 4) ^ 2
    let s := min (R / 2) (w / (2 * (A + 1)))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    refine ⟨s * w / 4, by positivity, ?_⟩
    filter_upwards [bounded, derivativeBounds, lower] with n hF B hW
    exact relative_inverse_of_bounded_forward boundary (admissible n).1 (admissible n).2
      (pair n) hR hR1 hM hw hF (hW.trans B.1)

private theorem density_complement_estimate {E : Set ℂ} {x : ℂ}
    (hE : NullMeasurableSet E planeArea) (density : DensityOneAt E x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, planeArea.real (disk x t \ E) < η * (Real.pi * t ^ 2) := by
  have h := density.eventually (lt_mem_nhds (show 1 - η < (1 : ℝ) by linarith))
  filter_upwards [h, self_mem_nhdsWithin] with t ht hpos
  change 0 < t at hpos
  have harea : planeArea.real (disk x t) = Real.pi * t ^ 2 := by
    change volume.real (Metric.ball x t) = _
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hpos.le, mul_comm]
    rfl
  have htfin : planeArea (disk x t) ≠ ∞ := measure_ball_lt_top.ne
  have hadd := measureReal_inter_add_sdiff₀ (s := disk x t) hE htfin
  rw [harea, Set.inter_comm] at hadd
  have hden : 0 < Real.pi * t ^ 2 := by positivity
  have hlt := (lt_div_iff₀ hden).mp ht
  nlinarith

private theorem image_disk_meets_density_set
    {l : Filter ℕ} {R : ℝ} {h : ℕ → ℂ → ℂ} {x : ℂ} {E : Set ℂ}
    (hR : 0 < R) (hE : NullMeasurableSet E planeArea) (density : DensityOneAt E x)
    (uni : ∀ᶠ n in l, UnivalentOn (disk 0 R) (h n) ∧ h n 0 = x)
    (small : Tendsto (fun n => ‖deriv (h n) 0‖) l (𝓝 0))
    {v₀ : ℂ} (hv₀ : v₀ ∈ disk 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ v ∈ disk 0 R, h n v ∈ E ∧ dist v v₀ < ε := by
  let s := (‖v₀‖ + R) / 2
  have hnorm : ‖v₀‖ < R := by simpa [Base.disk, Metric.mem_ball, dist_zero_right] using hv₀
  have hs : 0 < s := by dsimp [s]; linarith [norm_nonneg v₀]
  have hsR : s < R := by dsimp [s]; linarith
  let t := min ε (s - ‖v₀‖)
  have ht : 0 < t := lt_min hε (sub_pos.mpr (by dsimp [s]; linarith))
  let B := disk v₀ t
  have hB : B ⊆ Metric.closedBall (0 : ℂ) s := by
    intro z hz
    have htri := dist_triangle z v₀ (0 : ℂ)
    simp only [dist_zero_right] at htri
    have ht' : t ≤ s - ‖v₀‖ := min_le_right _ _
    have hz' : dist z v₀ < t := hz
    change dist z 0 ≤ s
    rw [dist_zero_right]
    linarith
  have hBR : B ⊆ disk 0 R := hB.trans (Metric.closedBall_subset_ball hsR)
  obtain ⟨a, C, ha, hC, distortion⟩ :=
    koebe_twoPoint (s / R) (div_nonneg hs.le hR.le) ((div_lt_one hR).mpr hsR)
  have hball : Metric.closedBall (0 : ℂ) (s / R * R) = Metric.closedBall (0 : ℂ) s := by
    rw [div_mul_cancel₀ _ hR.ne']
  let γ := fun n => ‖deriv (h n) 0‖
  let Z := C * s + 1
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have positive : ∀ᶠ n in l, 0 < γ n := uni.mono fun n hn => by
    have hzero : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
    exact norm_pos_iff.mpr (chart_deriv_ne_zero hn.1 hzero)
  have target_radius : Tendsto (fun n => Z * γ n) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [γ] using small.const_mul Z
    · exact positive.mono fun n hn => mul_pos hZ hn
  have ηpos : 0 < a ^ 2 * t ^ 2 / Z ^ 2 := by positivity
  have negligible := target_radius.eventually (density_complement_estimate hE density ηpos)
  filter_upwards [uni, positive, negligible] with n huni hγ hnegligible
  by_contra! no
  have hdist (z : ℂ) (hz : z ∈ B) :=
    distortion (h n) 0 R hR huni.1 0 (hball ▸ Metric.mem_closedBall_self hs.le) z
      (hball ▸ hB hz)
  have himage : h n '' B ⊆ disk x (Z * γ n) \ E := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, fun hzE => ?_⟩
    swap
    · have hz' : dist z v₀ < t := hz
      exact (no z (hBR hz) hzE).not_gt (hz'.trans_le (min_le_left ε _))
    change dist (h n z) x < Z * γ n
    by_cases hz0 : z = 0
    · simpa [hz0, huni.2] using mul_pos hZ hγ
    have hsec := (hdist z hz).2 (Ne.symm hz0) |>.2
    rw [huni.2, sub_zero, norm_div] at hsec
    have hsz : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hz
    rw [dist_eq_norm]
    have hbound := (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp hsec
    change ‖h n z - x‖ ≤ C * γ n * ‖z‖ at hbound
    have hle := hbound.trans (mul_le_mul_of_nonneg_left hsz (mul_nonneg hC.le hγ.le))
    dsimp [Z]
    nlinarith
  have harea : ENNReal.ofReal ((a * γ n) ^ 2) * planeArea B ≤ planeArea (h n '' B) := by
    have substitution := conformal_change (disk 0 R) B (h n) huni.1.1 hBR
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (huni.1.2.mono hBR) (fun _ => 1)
    simp only [mul_one, setLIntegral_one] at substitution
    rw [substitution, ← setLIntegral_const]
    apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hdist z hz).1.1 2)
  have hfin : planeArea (disk x (Z * γ n) \ E) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have hle := ENNReal.toReal_mono hfin (harea.trans (measure_mono himage))
  have hBarea : planeArea.real B = Real.pi * t ^ 2 := by
    change volume.real (Metric.ball v₀ t) = _
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht.le, mul_comm]
    rfl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real, hBarea] at hle
  have heq : a ^ 2 * t ^ 2 / Z ^ 2 * (Real.pi * (Z * γ n) ^ 2) =
      (a * γ n) ^ 2 * (Real.pi * t ^ 2) := by field_simp
  rw [heq] at hnegligible
  exact hnegligible.not_ge hle

private theorem select_near_image_points
    {l : Filter ℕ} (hfilter : l ≤ atTop) {R : ℝ} {h : ℕ → ℂ → ℂ}
    {E : Set ℂ} {v₀ : ℂ}
    (meet : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, ∃ v ∈ disk 0 R, h n v ∈ E ∧ dist v v₀ < ε) :
    ∃ v : ℕ → ℂ, Tendsto v l (𝓝 v₀) ∧ ∀ᶠ n in l, v n ∈ disk 0 R ∧ h n (v n) ∈ E := by
  let S n := {v | v ∈ disk 0 R ∧ h n v ∈ E}
  have nonempty : ∀ᶠ n in l, (S n).Nonempty := (meet 1 zero_lt_one).mono fun _ ⟨v, h₁, h₂, _⟩ =>
    ⟨v, h₁, h₂⟩
  have near (n : ℕ) (hn : (S n).Nonempty) :
      ∃ v ∈ S n, dist v v₀ < Metric.infDist v₀ (S n) + 1 / ((n : ℝ) + 1) := by
    simpa only [dist_comm v₀] using (Metric.infDist_lt_iff hn).1
      (lt_add_of_pos_right (Metric.infDist v₀ (S n)) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  classical
  let v n := if hn : (S n).Nonempty then (near n hn).choose else v₀
  have close : Tendsto (fun n => Metric.infDist v₀ (S n)) l (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le Metric.infDist_nonneg, ?_⟩
    intro b hb
    filter_upwards [meet b hb] with n hn
    obtain ⟨u, h₁, h₂, h₃⟩ := hn
    exact (Metric.infDist_le_dist_of_mem (show u ∈ S n from ⟨h₁, h₂⟩)).trans_lt
      (by rwa [dist_comm])
  have hrate := close.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hfilter)
  refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · filter_upwards [nonempty, hrate.eventually (gt_mem_nhds (by simpa using hε))] with n hn hεn
    rw [show v n = (near n hn).choose from dite_eq_left hn]
    exact lt_trans (near n hn).choose_spec.2 hεn
  · filter_upwards [nonempty] with n hn
    rw [show v n = (near n hn).choose from dite_eq_left hn]
    exact (near n hn).choose_spec.1

private theorem terminal_piece_eq_central {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m : ℕ}
    (central : Specs.YeChenExp.CPuzzleDef.lagPoint c x q 0 ∈ Specs.YeChenExp.CPuzzleDef.centralPiece c Γ m) :
    Specs.YeChenExp.CPuzzleDef.lagPiece c Γ x q m 0 = Specs.YeChenExp.CPuzzleDef.centralPiece c Γ m := by
  unfold CPuzzleDef.lagPiece CPuzzleDef.centralPiece CPuzzleDef.puzzlePiece at *
  simpa only [Nat.add_zero] using (connectedComponentIn_eq central).symm

/-- A relative terminal disk inside the terminal piece lifts to the marked
source piece if it avoids the singular values of the required iterate. -/
theorem source_inverse_of_terminal_disk_avoidance
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ}
    (hc : c ≠ 0) (hq : 1 ≤ q) (hR : 0 < R)
    (inside : disk (lagPoint c x q 0) (R * ‖lagPoint c x q 0‖) ⊆
      lagPiece c Γ x q m 0)
    (avoids : ∀ j < q, Exp.a c j ∉ disk (lagPoint c x q 0) (R * ‖lagPoint c x q 0‖)) :
    ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0)) R h := by
  let y := CPuzzleDef.lagPoint c x q 0
  let D := disk y (R * ‖y‖)
  have hy : y ≠ 0 := iterate_ne_zero hc hq x
  have hrad : 0 < R * ‖y‖ := mul_pos hR (norm_pos_iff.mpr hy)
  have hyD : y ∈ D := Metric.mem_ball_self hrad
  have hD : IsDomain D :=
    ⟨⟨y, hyD⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  obtain ⟨g, ⟨_, hg0, hgu, hgr⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc hD (ball_simplyConnected y hrad)
      avoids hyD (show (Exp.f c)^[q] x = y by simp [y, CPuzzleDef.lagPoint])
  have gInto : MapsTo g D (lagPiece c Γ x q m q) := by
    have hpre : IsPreconnected (g '' D) :=
      hD.2.2.image _ (fun z hz => (hgu.1.2 z hz).continuousAt.continuousWithinAt)
    have hx : x ∈ g '' D := ⟨y, hyD, hg0⟩
    have hsub : g '' D ⊆ (CPuzzleDef.puzzleBoundaryAt c Γ (m + q))ᶜ := by
      rintro _ ⟨v, hv, rfl⟩
      have hvt := connectedComponentIn_subset _ _ (inside hv)
      have hright : (Exp.f c)^[q] (g v) = v := hgr hv
      change (Exp.f c)^[m + q] (g v) ∉ Γ
      rw [iterate_add_apply, hright]
      simpa [CPuzzleDef.puzzleBoundaryAt] using hvt
    have hcomp := hpre.subset_connectedComponentIn hx hsub
    intro v hv
    simpa only [CPuzzleDef.lagPiece, CPuzzleDef.puzzlePiece, CPuzzleDef.lagPoint,
      Nat.sub_self, iterate_zero, id_eq]
      using hcomp (mem_image_of_mem _ hv)
  let τ := relativeTerminal y
  have hτ : MapsTo τ (disk 0 R) D := by
    intro z hz
    change dist (y * (1 + z)) y < R * ‖y‖
    rw [dist_eq_norm, show y * (1 + z) - y = y * z by ring, norm_mul, mul_comm R]
    exact mul_lt_mul_of_pos_left (by simpa [Base.disk] using hz) (norm_pos_iff.mpr hy)
  refine ⟨g ∘ τ, hR, ?_, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, gInto.comp hτ, ?_⟩
  · simpa [τ, CWidthDef.relativeTerminal] using hg0
  · intro z hz
    exact (hgu.1.2 _ (hτ hz)).comp z
      ((differentiableAt_id.const_add 1).const_mul y)
  · intro z hz w hw he
    exact add_left_cancel (mul_left_cancel₀ hy (hgu.2 (hτ hz) (hτ hw) he))
  · intro z hz
    exact hgr (hτ hz)

/-- At large terminal height, the disk centered at the terminal mark with
radius equal to its modulus still lies in the terminal piece. -/
theorem terminal_disk_subset_of_large_height {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q)
    (central : lagPoint c x q 0 ∈ centralPiece c Γ m)
    (deep : 4 ≤ (lagHeight c Γ x q m 0).toReal) :
    disk (lagPoint c x q 0) ‖lagPoint c x q 0‖ ⊆ lagPiece c Γ x q m 0 := by
  let y := CPuzzleDef.lagPoint c x q 0
  let U := CPuzzleDef.centralPiece c Γ m
  let s := CPuzzleDef.centralRadius c Γ m
  have hc : CPuzzleDef.PuzzlePieceDefined c Γ m 0 := by
    by_contra hn
    have h : (0 : ℂ) ∉ (CPuzzleDef.puzzleBoundaryAt c Γ m)ᶜ := hn
    have : U = ∅ := connectedComponentIn_eq_empty h
    have hy : y ∈ U := central
    simp only [this, mem_empty_iff_false] at hy
  have h0 : (0 : ℂ) ∈ U := mem_connectedComponentIn hc
  have hpiece := terminal_piece_eq_central central
  have active : CPuzzleDef.PuzzleActive c Γ x q m 0 :=
    ⟨Nat.zero_le _, hpiece.symm ▸ h0⟩
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 hq x
  obtain ⟨domain, simply, proper⟩ := puzzlePiece_domain boundary hc
  have comp := isRiemannComponent_of_domain domain.2.1 simply proper h0
  have hs : 0 < s := conformalRadius_pos comp
  have hu := (lagHeight_active_growth boundary admissible active hy).2.1
  let u := (CHeightDef.lagHeight c Γ x q m 0).toReal
  have hdeep : 4 ≤ u := deep
  have he : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hx : 16 ≤ 4 * CLossDef.X u := by
    change 16 ≤ 4 * Real.sinh (u / 2) ^ 2
    have hsinh : 2 ≤ Real.sinh (u / 2) := by linarith
    nlinarith [sq_nonneg (Real.sinh (u / 2) - 2)]
  have hm : ‖y‖ ≤ s / 16 := by
    have hh : ‖y‖ / s ≤ (1 : ℝ) / 16 :=
      hu.trans (one_div_le_one_div_of_le (by norm_num) hx)
    linarith [(div_le_iff₀ hs).mp hh]
  let p := (Geometry.normalizedRiemannPair U 0).1
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair comp
  have hpImg : p '' unitDisk ⊆ U := by
    change (Geometry.normalizedRiemannPair U 0).1 '' unitDisk ⊆ U
    exact hp.2.2.1.image_subset.trans (connectedComponentIn_subset _ _)
  have quarterDisk : disk 0 (s / 4) ⊆ U := by
    have hh := (quarter p 0 1 zero_lt_one ⟨hp.1, hp.2.2.2.2.1.injOn⟩).trans hpImg
    simpa only [show p 0 = 0 from hp0, one_mul, show ‖deriv p 0‖ = s from rfl] using hh
  change disk y ‖y‖ ⊆ CPuzzleDef.lagPiece c Γ x q m 0
  rw [hpiece]
  intro z hz
  apply quarterDisk
  change dist z y < ‖y‖ at hz
  change dist z 0 < s / 4
  have hd : dist z 0 ≤ dist z y + ‖y‖ := by
    simpa only [dist_zero_right] using dist_triangle z y 0
  linarith

private theorem relative_branch_mapsTo_lagPiece
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {g : ℂ → ℂ}
    (hR : 0 < R) (hg : HolomorphicOn (disk 0 R) g)
    (mark : g 0 = lagPoint c x q i)
    (rightInv : EqOn ((Exp.f c)^[i] ∘ g) (relativeTerminal (lagPoint c x q 0)) (disk 0 R))
    (inside : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R)
      (lagPiece c Γ x q m 0)) :
    MapsTo g (disk 0 R) (lagPiece c Γ x q m i) := by
  have hpre : IsPreconnected (g '' disk 0 R) :=
    (convex_ball _ _).isPreconnected.image _ (fun z hz =>
      (hg.2 z hz).continuousAt.continuousWithinAt)
  have hmark : lagPoint c x q i ∈ g '' disk 0 R :=
    ⟨0, Metric.mem_ball_self hR, mark⟩
  have hsub : g '' disk 0 R ⊆ (puzzleBoundaryAt c Γ (m + i))ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    have hterminal := connectedComponentIn_subset _ _ (inside hv)
    change (Exp.f c)^[m + i] (g v) ∉ Γ
    rw [iterate_add_apply, show (Exp.f c)^[i] (g v) = _ from rightInv hv]
    exact hterminal
  exact fun _ hv => hpre.subset_connectedComponentIn hmark hsub (mem_image_of_mem _ hv)

private theorem relative_inverse_one_more_lag
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {g : ℂ → ℂ}
    (hc : c ≠ 0) (hi : i < q)
    (terminal : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R)
      (lagPiece c Γ x q m 0))
    (branch : IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i)
      (relativeTerminal (lagPoint c x q 0)) R g)
    (zeroFree : ∀ z ∈ disk 0 R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m (i + 1)) (i + 1)
      (lagPoint c x q (i + 1)) (relativeTerminal (lagPoint c x q 0)) R h := by
  obtain ⟨hR, mark, univalent, _, rightInv⟩ := branch
  have hz : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have hD : IsDomain (disk (0 : ℂ) R) :=
    ⟨⟨0, hz⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have step : Exp.f c (lagPoint c x q (i + 1)) = g 0 := by
    rw [mark]
    change Exp.f c ((Exp.f c)^[q - (i + 1)] x) = (Exp.f c)^[q - i] x
    rw [show q - i = (q - (i + 1)) + 1 by omega, iterate_succ_apply']
  obtain ⟨h, hol, hmark, heq⟩ :=
    exists_markedLog hc hD (ball_simplyConnected 0 hR) univalent.1 zeroFree hz step
  have hright : EqOn ((Exp.f c)^[i + 1] ∘ h)
      (relativeTerminal (lagPoint c x q 0)) (disk 0 R) := by
    intro v hv
    change (Exp.f c)^[i + 1] (h v) = _
    rw [iterate_succ_apply, show Exp.f c (h v) = g v from heq hv]
    exact rightInv hv
  have hinj : InjOn h (disk 0 R) := by
    intro v hv w hw hvw
    apply univalent.2 hv hw
    rw [← show Exp.f c (h v) = g v from heq hv, ← show Exp.f c (h w) = g w from heq hw, hvw]
  exact ⟨h, hR, hmark, ⟨hol, hinj⟩,
    relative_branch_mapsTo_lagPiece hR hol hmark hright terminal, hright⟩

private theorem relative_terminal_maps_at_large_height
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q) (central : lagPoint c x q 0 ∈ centralPiece c Γ m)
    (deep : 4 ≤ (lagHeight c Γ x q m 0).toReal) (hR₁ : R ≤ 1) :
    MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R) (lagPiece c Γ x q m 0) := by
  apply MapsTo.mono_right _ (terminal_disk_subset_of_large_height boundary admissible hq central deep)
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (iterate_ne_zero boundary.1 hq x)
  intro v hv
  have hv' : ‖v‖ < R := by simpa [Base.disk, dist_zero_right] using hv
  change dist (y * (1 + v)) y < ‖y‖
  rw [dist_eq_norm, show y * (1 + v) - y = y * v by ring, norm_mul]
  exact mul_lt_of_lt_one_right hy (hv'.trans_le hR₁)

private theorem relative_terminal_branch
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ}
    (hc : c ≠ 0) (hq : 1 ≤ q) (hR : 0 < R)
    (maps : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R) (lagPiece c Γ x q m 0)) :
    IsLagInverse c (lagPiece c Γ x q m 0) 0 (lagPoint c x q 0)
      (relativeTerminal (lagPoint c x q 0)) R (relativeTerminal (lagPoint c x q 0)) := by
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : y ≠ 0 := iterate_ne_zero hc hq x
  have hτ₀ : relativeTerminal y 0 = y := by simp [CWidthDef.relativeTerminal]
  refine ⟨hR, hτ₀, ⟨⟨Metric.isOpen_ball, fun v _ => (differentiableAt_id.const_add 1).const_mul y⟩,
    fun v _ w _ he => add_left_cancel (mul_left_cancel₀ hy he)⟩, maps, ?_⟩
  simp only [iterate_zero, id_comp, eqOn_refl]

/-- A positive-lag inverse can be continued one lag further after
shrinking its disk by the exponential of the negative marked height. -/
theorem relative_inverse_continue_at_height
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {g : ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hi : i < q)
    (terminal : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R)
      (lagPiece c Γ x q m 0))
    (branch : IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i)
      (relativeTerminal (lagPoint c x q 0)) R g) :
    ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m (i + 1)) (i + 1)
      (lagPoint c x q (i + 1)) (relativeTerminal (lagPoint c x q 0))
      (R * Real.exp (-(lagHeight c Γ x q m i).toReal)) h := by
  let U := lagPiece c Γ x q m i
  let y := lagPoint c x q i
  let u := (lagHeight c Γ x q m i).toReal
  let S := R * Real.exp (-u)
  have hS : 0 < S := mul_pos branch.1 (Real.exp_pos _)
  have hSR : S ≤ R := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ENNReal.toReal_nonneg : -u ≤ 0)) branch.1.le
  have sub : disk (0 : ℂ) S ⊆ disk 0 R := Metric.ball_subset_ball hSR
  have smaller : IsLagInverse c U i y (relativeTerminal (lagPoint c x q 0)) S g :=
    ⟨hS, branch.2.1, ⟨⟨Metric.isOpen_ball, fun z hz => branch.2.2.1.1.2 z (sub hz)⟩,
      branch.2.2.1.2.mono sub⟩, branch.2.2.2.1.mono_left sub, branch.2.2.2.2.mono sub⟩
  apply relative_inverse_one_more_lag boundary.1 hi (terminal.mono_left sub) smaller
  intro z hz gzero
  have hzR := sub hz
  have h0U : (0 : ℂ) ∈ U := gzero ▸ branch.2.2.2.1 hzR
  have hyU : y ∈ U := mem_connectedComponentIn (admissible i hi.le)
  obtain ⟨inner, eqInner⟩ := puzzlePiece_riemannComponent boundary (admissible i hi.le) hyU
  obtain ⟨pole, eqPole⟩ := puzzlePiece_riemannComponent boundary (admissible i hi.le) h0U
  let ψ := (Geometry.normalizedRiemannPair U y).1
  let φ := (Geometry.normalizedRiemannPair U y).2
  obtain ⟨_, pair, mark, _⟩ := normalized_riemann_pair inner
  change BiholomorphicPair unitDisk (connectedComponentIn U y) ψ φ at pair
  have h0 : (0 : ℂ) ∈ connectedComponentIn U y := eqInner ▸ h0U
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt hi) x
  have hφ0 : φ 0 ≠ 0 := by
    intro he
    exact hy (mark.symm.trans ((congrArg ψ he).symm.trans (pair.2.2.2.2.2 h0)))
  have hym : y ∈ connectedComponentIn U 0 := eqPole ▸ hyU
  have hsym : Geometry.green U y 0 = Geometry.green U 0 y :=
    (planeGreenExtended_symm pole hym).symm
  have hlog := planeGreen_eq_riemann inner pair mark h0 (Ne.symm hy)
  change (Geometry.green U y 0).toReal = -Real.log ‖φ 0‖ at hlog
  have hexp : Real.exp (-u) = ‖φ 0‖ := by
    change Real.exp (-(Geometry.green U 0 y).toReal) = ‖φ 0‖
    rw [← hsym, hlog, neg_neg, Real.exp_log (norm_pos_iff.mpr hφ0)]
  let F := φ ∘ g
  have hF0 : F 0 = 0 := by
    change φ (g 0) = 0
    rw [show g 0 = y from branch.2.1, ← show ψ 0 = y from mark]
    exact pair.2.2.2.2.1 (Metric.mem_ball_self zero_lt_one)
  have diff : DifferentiableOn ℂ F (disk 0 R) := by
    intro v hv
    have hgv : g v ∈ connectedComponentIn U y := eqInner ▸ branch.2.2.2.1 hv
    exact ((pair.2.1.2 (g v) hgv).comp v (branch.2.2.1.1.2 v hv)).differentiableWithinAt
  have maps : MapsTo F (disk 0 R) (Metric.closedBall (F 0) 1) := by
    rw [hF0]
    intro v hv
    have hgv : g v ∈ connectedComponentIn U y := eqInner ▸ branch.2.2.2.1 hv
    exact Metric.ball_subset_closedBall (pair.2.2.2.1 hgv)
  have bound := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff maps hzR
  rw [hF0, dist_zero_right, dist_zero_right, show F z = φ 0 from congrArg φ gzero] at bound
  have hnorm : ‖z‖ < S := by simpa [Base.disk, dist_zero_right] using hz
  have hlt : (1 / R) * ‖z‖ < Real.exp (-u) := by
    rw [one_div, ← div_eq_inv_mul]
    exact (div_lt_iff₀ branch.1).mpr (by simpa [S, mul_comm] using hnorm)
  exact (not_lt_of_ge bound) (hexp ▸ hlt)

/-- A first-lag inverse gives an explicit disk for the full history by
adding the marked positive-lag heights in the exponent. -/
theorem source_inverse_of_first_lag_with_height_sum
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ} {g : ℂ → ℂ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q)
    (terminal : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 R)
      (lagPiece c Γ x q m 0))
    (first : IsLagInverse c (lagPiece c Γ x q m 1) 1 (lagPoint c x q 1)
      (relativeTerminal (lagPoint c x q 0)) R g) :
    ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0))
      (R * Real.exp (-∑ i ∈ Finset.Ico 1 q, (lagHeight c Γ x q m i).toReal)) h := by
  let u : ℕ → ℝ := fun i => (lagHeight c Γ x q m i).toReal
  let r : ℕ → ℝ := fun j => R * Real.exp (-∑ i ∈ Finset.Ico 1 j, u i)
  have bounded (j : ℕ) : r j ≤ R := by
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico 1 j, u i :=
      Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
    simpa [r] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum)) first.1.le
  have all (j : ℕ) (hj : 1 ≤ j) (hjq : j ≤ q) :
      ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m j) j (lagPoint c x q j)
        (relativeTerminal (lagPoint c x q 0)) (r j) h := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · subst j
        exact ⟨g, by simpa [r] using first⟩
      have hj₁ : 1 ≤ j := Nat.pos_of_ne_zero h
      obtain ⟨k, hbranch⟩ := ih hj₁ (Nat.le_of_succ_le hjq)
      have next := relative_inverse_continue_at_height boundary admissible
        (Nat.lt_of_succ_le hjq) (terminal.mono_left (Metric.ball_subset_ball (bounded j))) hbranch
      have hr : r (j + 1) = r j * Real.exp (-u j) := by
        unfold r
        rw [Finset.sum_Ico_succ_top hj₁, neg_add, Real.exp_add, mul_assoc]
      rw [hr]
      exact next
  simpa only [r, u, CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using all q hq le_rfl

/-- A deep terminal mark admits a source inverse on the disk whose
radius is the exponential of the negative sum of the intermediate heights. -/
theorem source_inverse_at_height_sum
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q) (central : lagPoint c x q 0 ∈ centralPiece c Γ m)
    (deep : 4 ≤ (lagHeight c Γ x q m 0).toReal) :
    ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0))
      (Real.exp (-∑ i ∈ Finset.Ico 1 q, (lagHeight c Γ x q m i).toReal)) h := by
  have maps := relative_terminal_maps_at_large_height boundary admissible hq central deep le_rfl
  have base := relative_terminal_branch boundary.1 hq zero_lt_one maps
  have nonzero : ∀ v ∈ disk (0 : ℂ) 1, relativeTerminal (lagPoint c x q 0) v ≠ 0 := by
    intro v hv hz
    have hy : lagPoint c x q 0 ≠ 0 := iterate_ne_zero boundary.1 hq x
    have hz' : lagPoint c x q 0 * (1 + v) = 0 := hz
    have he : v = -1 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hz').resolve_left hy)
    have hnorm : ‖v‖ < 1 := by simpa [Base.disk, dist_zero_right] using hv
    simp [he] at hnorm
  obtain ⟨g, first⟩ := relative_inverse_one_more_lag boundary.1 hq maps base nonzero
  simpa only [one_mul] using
    source_inverse_of_first_lag_with_height_sum boundary admissible hq maps first

/-- At the first lag where the branch fails, the preceding marked branch
attains zero. The obstructing orbit value thus comes from an active piece of
the given history. -/
theorem marked_zero_of_no_source_inverse
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q)
    (central : lagPoint c x q 0 ∈ centralPiece c Γ m)
    (deep : 4 ≤ (lagHeight c Γ x q m 0).toReal)
    (hR : 0 < R) (hR₁ : R ≤ 1)
    (noBranch : ¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0)) R h) :
    ∃ i ∈ Finset.Ico 1 q, PuzzleActive c Γ x q m i ∧
      ∃ (g : ℂ → ℂ) (v : ℂ), v ∈ disk 0 R ∧ g v = 0 ∧
        IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i)
          (relativeTerminal (lagPoint c x q 0)) R g ∧
        Exp.a c i = relativeTerminal (lagPoint c x q 0) v := by
  classical
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : y ≠ 0 := iterate_ne_zero boundary.1 hq x
  let τ := relativeTerminal y
  let P (i : ℕ) := ∃ g : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m i) i
    (lagPoint c x q i) τ R g
  have maps : MapsTo τ (disk 0 R) (lagPiece c Γ x q m 0) :=
    relative_terminal_maps_at_large_height boundary admissible hq central deep hR₁
  have base : P 0 := ⟨τ, relative_terminal_branch boundary.1 hq hR maps⟩
  have fail : ¬ P q := by simpa [P, τ, y, CPuzzleDef.lagPoint] using noBranch
  let k := Nat.find (show ∃ n, ¬ P n from ⟨q, fail⟩)
  have hkq : k ≤ q := Nat.find_min' (show ∃ n, ¬ P n from ⟨q, fail⟩) fail
  have hk : ¬ P k := Nat.find_spec (show ∃ n, ¬ P n from ⟨q, fail⟩)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun he => hk (he.symm ▸ base))
  let i := k - 1
  have hisucc : i + 1 = k := by dsimp [i]; omega
  have hi : i < q := by omega
  have prev : P i := by
    by_contra h
    exact Nat.find_min (show ∃ n, ¬ P n from ⟨q, fail⟩) (show i < k by omega) h
  obtain ⟨g, branch⟩ := prev
  have hits : ∃ v ∈ disk 0 R, g v = 0 := by
    by_contra! noZero
    apply hk
    rw [← hisucc]
    exact relative_inverse_one_more_lag boundary.1 hi maps branch noZero
  obtain ⟨v, hv, hg⟩ := hits
  have ha : Exp.a c i = τ v := by
    have he := branch.2.2.2.2 hv
    change (Exp.f c)^[i] (g v) = τ v at he
    simpa only [hg, Exp.a] using he
  have hip : 1 ≤ i := by
    by_contra! h
    have hzero : i = 0 := by omega
    rw [hzero, Exp.a, iterate_zero, id_eq] at ha
    have hmul : y * (1 + v) = 0 := ha.symm
    have hv' : v = -1 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hy)
    have : ‖v‖ < R := by simpa [Base.disk, dist_zero_right] using hv
    rw [hv', norm_neg, norm_one] at this
    exact (not_lt_of_ge hR₁) this
  exact ⟨i, Finset.mem_Ico.mpr ⟨hip, hi⟩,
    ⟨hi.le, hg ▸ branch.2.2.2.1 hv⟩, g, v, hv, hg, branch, ha⟩

/-- A zero on a marked lower-lag branch prevents the full source inverse
on the same disk, by uniqueness of the lifts with the given marks. -/
theorem no_source_inverse_of_marked_zero
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {g : ℂ → ℂ} {v : ℂ}
    (hc : c ≠ 0) (hi : i < q)
    (branch : IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i)
      (relativeTerminal (lagPoint c x q 0)) R g)
    (hv : v ∈ disk 0 R) (hg : g v = 0) :
    ¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0)) R h := by
  rintro ⟨h, hR, mark, uni, _, rightInv⟩
  let G := (Exp.f c)^[q - i] ∘ h
  have hG : ContinuousOn G (disk 0 R) := by
    apply Continuous.comp_continuousOn _ (fun z hz => (uni.1.2 z hz).continuousAt.continuousWithinAt)
    exact (continuous_const.mul Complex.continuous_exp).iterate _
  have hproj : EqOn ((Exp.f c)^[i] ∘ G) ((Exp.f c)^[i] ∘ g) (disk 0 R) := by
    intro z hz
    change (Exp.f c)^[i] ((Exp.f c)^[q - i] (h z)) = (Exp.f c)^[i] (g z)
    rw [← iterate_add_apply, Nat.add_sub_of_le hi.le]
    exact (rightInv hz).trans (branch.2.2.2.2 hz).symm
  have hmark : G 0 = g 0 := by
    change (Exp.f c)^[q - i] (h 0) = g 0
    rw [mark, branch.2.1]
    rfl
  have he := MarkedLog.iterate_lifts_eqOn hc i (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hR) hG
    (fun z hz => (branch.2.2.1.1.2 z hz).continuousAt.continuousWithinAt) hproj hmark hv
  exact iterate_ne_zero hc (Nat.sub_pos_of_lt hi) (h v) (he.trans hg)

/-- At large terminal height, failure of the inverse on a relative disk
forces that disk to meet the finite singular orbit of the iterate. -/
theorem singular_value_mem_of_no_source_inverse {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {R : ℝ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hq : 1 ≤ q)
    (central : lagPoint c x q 0 ∈ centralPiece c Γ m)
    (deep : 4 ≤ (lagHeight c Γ x q m 0).toReal)
    (hR : 0 < R) (hR' : R ≤ 1)
    (noBranch : ¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0)) R h) :
    ∃ j < q, Exp.a c j ∈ disk (lagPoint c x q 0) (R * ‖lagPoint c x q 0‖) := by
  obtain ⟨i, hi, _, g, v, hv, _, _, ha⟩ :=
    marked_zero_of_no_source_inverse boundary admissible hq central deep hR hR' noBranch
  refine ⟨i, (Finset.mem_Ico.mp hi).2, ?_⟩
  let y := CPuzzleDef.lagPoint c x q 0
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (iterate_ne_zero boundary.1 hq x)
  rw [ha]
  change dist (y * (1 + v)) y < R * ‖y‖
  rw [dist_eq_norm, show y * (1 + v) - y = y * v by ring, norm_mul, mul_comm R]
  exact mul_lt_mul_of_pos_left (by simpa [Base.disk, dist_zero_right] using hv) hy

private theorem project_source_inverse
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {h : ℂ → ℂ}
    (hc : c ≠ 0) (hi : 1 ≤ i) (admissible : PuzzleAdmissible c Γ x q m) (hiq : i ≤ q)
    (branch : IsLagInverse c (lagPiece c Γ x q m q) q x
      (relativeTerminal (lagPoint c x q 0)) R h) :
    IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i)
      (relativeTerminal (lagPoint c x q 0)) R ((Exp.f c)^[q - i] ∘ h) := by
  let G := (Exp.f c)^[q - i] ∘ h
  have hyq : lagPoint c x q q = x := by simp [CPuzzleDef.lagPoint]
  have hasMark : G 0 = lagPoint c x q i := by
    change (Exp.f c)^[q - i] (h 0) = _
    rw [branch.2.1]
    rfl
  have rightInv : EqOn ((Exp.f c)^[i] ∘ G) (relativeTerminal (lagPoint c x q 0)) (disk 0 R) := by
    intro v hv
    change (Exp.f c)^[i] ((Exp.f c)^[q - i] (h v)) = _
    rw [← iterate_add_apply, Nat.add_sub_of_le hiq]
    exact branch.2.2.2.2 hv
  have depth : m + i + (q - i) = m + q := by omega
  have defined : PuzzlePieceDefined c Γ (m + i + (q - i)) x := by
    rw [depth, ← hyq]
    exact admissible q le_rfl
  have maps : MapsTo ((Exp.f c)^[q - i]) (lagPiece c Γ x q m q) (lagPiece c Γ x q m i) := by
    change MapsTo ((Exp.f c)^[q - i])
      (CPuzzleDef.puzzlePiece c Γ (m + q) (lagPoint c x q q))
      (CPuzzleDef.puzzlePiece c Γ (m + i) (lagPoint c x q i))
    rw [hyq]
    have H := puzzlePiece_mapsTo defined
    change MapsTo ((Exp.f c)^[q - i])
      (CPuzzleDef.puzzlePiece c Γ (m + i + (q - i)) x)
      (CPuzzleDef.puzzlePiece c Γ (m + i) (lagPoint c x q i)) at H
    rw [depth] at H
    exact H
  have hy : lagPoint c x q 0 ≠ 0 := iterate_ne_zero hc (hi.trans hiq) x
  refine ⟨branch.1, hasMark, ⟨⟨Metric.isOpen_ball, fun v hv =>
    (hasDerivAt_iterate c (q - i) (h v)).differentiableAt.comp v (branch.2.2.1.1.2 v hv)⟩,
    ?_⟩, maps.comp branch.2.2.2.1, rightInv⟩
  intro v hv w hw heq
  have proj := (rightInv hv).symm.trans ((congrArg ((Exp.f c)^[i]) heq).trans (rightInv hw))
  exact add_left_cancel (mul_left_cancel₀ hy proj)

/-- An inverse on a fixed disk constrains the height at each intermediate
lag in terms of the width immediately following that lag. -/
theorem inverse_radius_mul_height_le_next_width :
    ∃ C : ℝ, 0 < C ∧
      ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {R : ℝ} {h : ℂ → ℂ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
        1 ≤ i → i < q →
        lagPiece c Γ x q m 0 = centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) R h →
        R * (lagHeight c Γ x q m i).toReal ≤ C * relativeWidth c Γ x q m (i + 1) := by
  obtain ⟨A, hA, estimate⟩ := relativeLagMap_deriv_error
  refine ⟨2 * (2 + A), by positivity, ?_⟩
  intro c x Γ q m i R h boundary admissible hi hiq central deep branch
  let y₀ := CPuzzleDef.lagPoint c x q 0
  let y := CPuzzleDef.lagPoint c x q i
  let U := CPuzzleDef.lagPiece c Γ x q m i
  let u := (lagHeight c Γ x q m i).toReal
  let W := relativeWidth c Γ x q m i
  have hW : 0 < W := mul_pos (zero_lt_one.trans_le deep)
    (Finset.prod_pos fun _ _ => (B_bounds ENNReal.toReal_nonneg).1)
  have next : relativeWidth c Γ x q m (i + 1) = W * CLossDef.B u := by
    change (lagHeight c Γ x q m 0).toReal *
      (∏ j ∈ Finset.Ico 1 (i + 1), CLossDef.B (lagHeight c Γ x q m j).toReal) = _
    rw [Finset.prod_Ico_succ_top hi, ← mul_assoc]
    rfl
  by_cases act : PuzzleActive c Γ x q m i
  · have hyU : y ∈ U := mem_connectedComponentIn (admissible i hiq.le)
    obtain ⟨inner, innerEq⟩ := puzzlePiece_riemannComponent boundary (admissible i hiq.le) hyU
    obtain ⟨pole, poleEq⟩ := puzzlePiece_riemannComponent boundary (admissible i hiq.le) act.2
    let χ := (Geometry.normalizedRiemannPair U y).1
    let ψ := (Geometry.normalizedRiemannPair U y).2
    obtain ⟨_, charts, mark, _⟩ := normalized_riemann_pair inner
    have h0 : (0 : ℂ) ∈ connectedComponentIn U y := innerEq ▸ act.2
    have hy : y ≠ 0 := iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt hiq) x
    have hψ : ψ 0 ≠ 0 := by
      intro he
      exact hy (mark.symm.trans ((congrArg χ he).symm.trans (charts.2.2.2.2.2 h0)))
    have hym : y ∈ connectedComponentIn U 0 := poleEq ▸ hyU
    have sym : Geometry.green U y 0 = Geometry.green U 0 y :=
      (planeGreenExtended_symm pole hym).symm
    have hlog := planeGreen_eq_riemann inner charts mark h0 (Ne.symm hy)
    change (Geometry.green U y 0).toReal = -Real.log ‖ψ 0‖ at hlog
    have eHeight : Real.exp (-u) = ‖ψ 0‖ := by
      change Real.exp (-(Geometry.green U 0 y).toReal) = ‖ψ 0‖
      rw [← sym, hlog, neg_neg, Real.exp_log (norm_pos_iff.mpr hψ)]
    have pair : IsLagRiemannPair c Γ x q m i χ ψ := by
      refine ⟨?_, mark⟩
      change BiholomorphicPair unitDisk (connectedComponentIn U y) χ ψ at charts
      have eqU : connectedComponentIn U y = U := innerEq
      rw [eqU] at charts
      exact charts
    let L := relativeLagMap c x q i χ
    let F z := (Exp.f c)^[i] (χ z) / (‖y₀‖ : ℂ)
    have hDF : ‖deriv F 0‖ = ‖deriv L 0‖ :=
      normalized_lag_forward_deriv_norm boundary.1 hi hiq.le pair
    let B := (2 + A) * W
    have hB : 0 < B := mul_pos (by positivity) hW
    have upper : ‖deriv F 0‖ ≤ B := by
      rw [hDF]
      have error := (abs_le.mp (estimate boundary admissible hi hiq.le pair central deep)).2
      have hE : Real.exp (-(lagHeight c Γ x q m 0).toReal) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
      have hAW : A * Real.exp (-(lagHeight c Γ x q m 0).toReal) * W ≤ A * W := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE hA.le) hW.le
      change ‖deriv L 0‖ - 2 * W ≤
        A * Real.exp (-(lagHeight c Γ x q m 0).toReal) * W at error
      calc
        ‖deriv L 0‖ = (‖deriv L 0‖ - 2 * W) + 2 * W := by ring
        _ ≤ (A * Real.exp (-(lagHeight c Γ x q m 0).toReal) * W) + 2 * W :=
          add_le_add_left error _
        _ ≤ A * W + 2 * W := add_le_add_left hAW _
        _ = B := by dsimp [B]; ring
    let g := (Exp.f c)^[q - i] ∘ h
    have projected : IsLagInverse c U i y (relativeTerminal y₀) R g :=
      project_source_inverse boundary.1 hi admissible hiq.le branch
    obtain ⟨_, _, _, image, _⟩ :=
      normalized_inverse_chart boundary hi hiq.le pair projected hB upper
    have absent : ψ 0 ∉ disk 0 (R / (4 * B)) := by
      intro hmem
      obtain ⟨v, hv, he⟩ := image hmem
      have hgv : g v ∈ U := projected.2.2.2.1 hv
      have hzero : g v = 0 := by
        exact (pair.1.2.2.2.2.2 hgv).symm.trans
          ((congrArg χ he).trans (pair.1.2.2.2.2.2 act.2))
      exact iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt hiq) (h v) hzero
    have hdist : R / (4 * B) ≤ Real.exp (-u) := by
      rw [eHeight]
      exact le_of_not_gt (by simpa only [Base.disk, Metric.mem_ball, dist_zero_right] using absent)
    have hR : R ≤ (4 * B) * Real.exp (-u) := by
      simpa [mul_comm] using (div_le_iff₀ (show 0 < 4 * B by positivity)).mp hdist
    have uPos : 0 < u := by
      change 0 < (Geometry.green U 0 y).toReal
      exact planeGreen_pos pole hym hy
    have hsin : Real.sinh u * Real.exp (-u) ≤ 1 / 2 := by
      rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [mul_pos (Real.exp_pos (-u)) (Real.exp_pos (-u))]
    have hLoss : Real.exp (-u) * u ≤ CLossDef.B u / 2 := by
      have sPos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr uPos
      unfold CLossDef.B
      rw [ite_eq_right uPos.ne', div_div]
      apply (le_div_iff₀ (mul_pos sPos two_pos)).mpr
      have hh := mul_le_mul_of_nonneg_right hsin uPos.le
      linarith only [hh, show Real.exp (-u) * u * (Real.sinh u * 2) =
        2 * (Real.sinh u * Real.exp (-u) * u) by ring]
    change R * u ≤ _
    rw [next]
    calc
      R * u ≤ ((4 * B) * Real.exp (-u)) * u := mul_le_mul_of_nonneg_right hR uPos.le
      _ = (4 * B) * (Real.exp (-u) * u) := mul_assoc _ _ _
      _ ≤ (4 * B) * (CLossDef.B u / 2) := mul_le_mul_of_nonneg_left hLoss (by positivity)
      _ = _ := by dsimp [B]; ring
  · change R * (CHeightDef.lagHeight c Γ x q m i).toReal ≤ _
    rw [(lagHeight_inactive boundary admissible hiq.le act).1, ENNReal.toReal_zero, mul_zero, next]
    exact mul_nonneg (by positivity) (mul_nonneg hW.le (B_bounds ENNReal.toReal_nonneg).1.le)

/-- The width, shrinking, and limit conclusions of Proposition 14.4.
The uniform inverse disk is handled separately. -/
theorem width_at_source_limits
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type) :
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
    MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ → 1 ≤ K →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
    ∀ (x : ℕ → ℂ) (q m : ℕ → ℕ),
    (∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A) →
    (∀ n, ‖μ (x n)‖ = 1) → M131.UniformDiskError μ x →
    (∀ n, 1 ≤ q n ∧ Specs.YeChenExp.CPuzzleDef.PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    (∀ n, Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0 ∈ Specs.YeChenExp.CPuzzleDef.centralPiece c Γ (m n)) →
    (∀ n i, 1 ≤ i → i ≤ q n →
      ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0‖ ≤ K * ‖Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) i‖) →
    let y := fun n => Specs.YeChenExp.CPuzzleDef.lagPoint c (x n) (q n) 0
    let r := fun n => ‖y n‖
    let ρ := fun n => Specs.YeChenExp.CHeightDef.lagRadius c Γ (x n) (q n) (m n) (q n)
    let W := fun n => Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n)
    Tendsto r l (𝓝 0) →
    Tendsto (fun n => (Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, W n ≤ C) ∧ Tendsto ρ l (𝓝 0) ∧
    (∀ (χ ψ : ℕ → ℂ → ℂ),
      (∀ n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n)) →
      ∀ (l' : Filter ℕ) [l'.NeBot], l' ≤ l →
      ∀ (Q : ℂ → ℂ) (α β : ℂ),
        CompactConvergesOn l' (fun _ => unitDisk) unitDisk
          (fun n z => (χ n z - x n) / deriv (χ n) 0) Q →
        Tendsto (fun n => starRingEnd ℂ (deriv (χ n) 0) / deriv (χ n) 0) l' (𝓝 α) →
        Tendsto (fun n => μ (x n)) l' (𝓝 β) →
        LocallyL1ConvergesOn l' (fun _ => unitDisk) unitDisk
          (fun n => pullback (χ n) μ) (M131.limitCoefficient Q (β * α))) ∧
    ∀ w : ℝ, 0 < w → (∀ᶠ n in l, w ≤ W n) →
      ∀ (χ ψ : ℕ → ℂ → ℂ),
        (∀ n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n)) →
        ∀ (l' : Filter ℕ) [l'.NeBot], l' ≤ l →
        ∀ G : ℂ → ℂ,
          CompactConvergesOn l' (fun _ => unitDisk) unitDisk
            (fun n z => (Exp.f c)^[q n] (χ n z) / (r n : ℂ)) G →
          D12Complex.HolomorphicOn unitDisk G ∧
            ∀ z ∈ unitDisk, deriv G z ≠ 0 ∧ G z ≠ 0 := by
  intro c μ Γ K regime boundary hK l _ hl x q m marks unit error admiss central comparison
    y r ρ W small deep
  obtain ⟨C, hC, upper⟩ := bounded_width_on_filter width l c μ Γ K x q m regime boundary hK
    marks unit error admiss central comparison small deep
  have hcen (n : ℕ) := terminal_piece_eq_central (central n)
  have data (χ ψ : ℕ → ℂ → ℂ)
      (pair : ∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n)) :
      M131.ChartPullbackData l c (fun _ => unitDisk) unitDisk χ (fun _ => 0) 0 q μ :=
    source_chart_data regime marks unit error pair
      (forward_tends_to_zero boundary admiss hcen pair small)
  let U := fun n => Specs.YeChenExp.CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)
  let p := fun n => Geometry.normalizedRiemannPair (U n) (x n)
  have shrinks : Tendsto ρ l (𝓝 0) := by
    simpa only [ρ, Specs.YeChenExp.CHeightDef.lagRadius, Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero,
      id_eq, Geometry.conformalRadius, M131.chartScale, p, norm_zero] using
      (lebesgue_chart_pullback l c (fun _ => unitDisk) unitDisk (fun n => (p n).1)
      (fun _ => 0) 0 q μ (data _ _ fun n => source_chart boundary (admiss n).2)).1.norm
  refine ⟨⟨C, hC, upper⟩, shrinks, ?_, ?_⟩
  · intro χ ψ pair l' _ hl' Q α β hQ hα hβ
    have mark (n : ℕ) : χ n 0 = x n := by simpa [Specs.YeChenExp.CPuzzleDef.lagPoint] using (pair n).2
    have d := source_chart_data (l := l') regime marks unit error pair
      (forward_tends_to_zero boundary admiss hcen pair (small.mono_left hl'))
    have hnorm : Limits.CompactConvergesOn l' (fun _ => unitDisk) unitDisk
        (M131.normalizedChart χ (fun _ => 0)) Q := by
      change Limits.CompactConvergesOn l' (fun _ => unitDisk) unitDisk
        (fun n z => (χ n z - χ n 0) / deriv (χ n) 0) Q
      simpa only [mark] using hQ
    have phase : Tendsto (M131.chartPhase χ (fun _ => 0) μ) l' (𝓝 (β * α)) := by
      change Tendsto (fun n => μ (χ n 0) * (starRingEnd ℂ (deriv (χ n) 0) / deriv (χ n) 0))
        l' (𝓝 (β * α))
      simpa only [mark] using hβ.mul hα
    exact ((lebesgue_chart_pullback l' c (fun _ => unitDisk) unitDisk χ (fun _ => 0) 0 q μ d).2
      Q (β * α) hnorm phase).2.2.2.2
  · intro w hw hlo χ ψ pair l' _ hl' G conv
    exact forward_limit_regular boundary admiss hcen pair hw (deep.mono_left hl')
      (hlo.filter_mono hl') conv

private theorem relative_inverse_deriv_le {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    {R w : ℝ} {h : ℂ → ℂ}
    (hw : 0 < w)
    (branch : IsLagInverse c (CPuzzleDef.lagPiece c Γ x q m q) q x
      (relativeTerminal (CPuzzleDef.lagPoint c x q 0)) R h)
    (lower : w ≤ ‖deriv (fun z =>
      (Exp.f c)^[q] ((Geometry.normalizedRiemannPair
        (CPuzzleDef.lagPiece c Γ x q m q) x).1 z) /
      (‖CPuzzleDef.lagPoint c x q 0‖ : ℂ)) 0‖)
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m) :
    ‖deriv h 0‖ ≤ CHeightDef.lagRadius c Γ x q m q / w := by
  let y := CPuzzleDef.lagPoint c x q 0
  let χ := (Geometry.normalizedRiemannPair (CPuzzleDef.lagPiece c Γ x q m q) x).1
  let D := deriv ((Exp.f c)^[q]) x
  have pair := source_chart boundary admissible
  have hχ : χ 0 = x := by simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using pair.2
  have diffχ : DifferentiableAt ℂ χ 0 := pair.1.1.2 _ (Metric.mem_ball_self zero_lt_one)
  have hf : HasDerivAt ((Exp.f c)^[q]) D x :=
    (hasDerivAt_iterate c q x).differentiableAt.hasDerivAt
  have hF : HasDerivAt (fun z => (Exp.f c)^[q] (χ z) / (‖y‖ : ℂ))
      (D * deriv χ 0 / (‖y‖ : ℂ)) 0 :=
    ((hχ.symm ▸ hf : HasDerivAt ((Exp.f c)^[q]) D (χ 0)).comp 0
      diffχ.hasDerivAt).div_const (‖y‖ : ℂ)
  change w ≤ ‖deriv (fun z => (Exp.f c)^[q] (χ z) / (‖y‖ : ℂ)) 0‖ at lower
  rw [hF.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at lower
  have hpos : 0 < ‖y‖ := by
    by_contra! hy
    have heq : ‖y‖ = 0 := le_antisymm hy (norm_nonneg _)
    rw [heq, div_zero] at lower
    exact hw.not_ge lower
  have diffh : DifferentiableAt ℂ h 0 := branch.2.2.1.1.2 _ (Metric.mem_ball_self branch.1)
  have hcomp := (branch.2.1.symm ▸ hf : HasDerivAt ((Exp.f c)^[q]) D (h 0)).comp 0
    diffh.hasDerivAt
  have hτ : HasDerivAt (relativeTerminal y) y 0 := by
    change HasDerivAt (fun v : ℂ => y * (1 + v)) y 0
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul y
  have hagree : (Exp.f c)^[q] ∘ h =ᶠ[𝓝 0] relativeTerminal y := by
    have near : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ disk 0 R := Metric.ball_mem_nhds _ branch.1
    exact near.mono fun v hv => branch.2.2.2.2 hv
  have hprod : D * deriv h 0 = y := hcomp.deriv.symm.trans (hτ.congr_of_eventuallyEq hagree).deriv
  have hprodNorm : ‖D‖ * ‖deriv h 0‖ = ‖y‖ := by
    simpa only [norm_mul] using congrArg norm hprod
  have hineq := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp lower) (norm_nonneg (deriv h 0))
  have hh : w * ‖deriv h 0‖ ≤ ‖deriv χ 0‖ := by
    have hcalc : w * ‖deriv h 0‖ * ‖y‖ ≤ ‖deriv χ 0‖ * ‖y‖ := by
      calc
        _ = (w * ‖y‖) * ‖deriv h 0‖ := by ring
        _ ≤ (‖D‖ * ‖deriv χ 0‖) * ‖deriv h 0‖ := hineq
        _ = ‖deriv χ 0‖ * (‖D‖ * ‖deriv h 0‖) := by ring
        _ = _ := by rw [hprodNorm]
    exact le_of_mul_le_mul_right hcalc hpos
  have hr : CHeightDef.lagRadius c Γ x q m q = ‖deriv χ 0‖ := by
    simp only [CHeightDef.lagRadius, CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq,
      Geometry.conformalRadius, χ]
  rw [hr, le_div_iff₀ hw]
  simpa only [mul_comm] using hh

/-- The part of the singular-orbit estimate needed for the inverse disk. -/
private def PositiveLagHeightBound : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → 1 ≤ K →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (x : ℂ) (q m j : ℕ), PuzzleAdmissible c Γ x q m →
        j ∈ Finset.Ico 1 q →
        ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q j‖ →
        lagHeight c Γ x q m j ≤ ENNReal.ofReal M

/-- The remaining inverse existence estimate for sequences. The radius
factor is uniform over histories in the fixed regime. -/
def SequentialSourceInverse (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K δ : ℝ) : Prop :=
  ∀ (x : ℕ → ℂ) (q m : ℕ → ℕ),
    (∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A) →
    (∀ n, ‖μ (x n)‖ = 1) → M131.UniformDiskError μ x →
    (∀ n, 1 ≤ q n ∧ CPuzzleDef.PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    (∀ n, CPuzzleDef.lagPoint c (x n) (q n) 0 ∈ CPuzzleDef.centralPiece c Γ (m n)) →
    (∀ n i, 1 ≤ i → i ≤ q n →
      ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ ≤ K * ‖CPuzzleDef.lagPoint c (x n) (q n) i‖) →
    let y := fun n => CPuzzleDef.lagPoint c (x n) (q n) 0
    let W := fun n => CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n)
    Tendsto (fun n => ‖y n‖) atTop (𝓝 0) →
    Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal) atTop atTop →
    ∀ w > (0 : ℝ), (∀ᶠ n in atTop, w ≤ W n) →
      ∀ᶠ n in atTop, ∃ h : ℂ → ℂ,
        IsLagInverse c (CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)) (q n) (x n)
          (relativeTerminal (y n)) (δ * min 1 w) h

/-- The sequential inverse existence estimate suffices for all filters
in Proposition 14.4. -/
theorem width_at_source_of_sequential_inverse
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (sequential : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
      MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → 1 ≤ K →
      ∃ δ > 0, SequentialSourceInverse c μ Γ K δ) : width_at_source_type := by
  intro c μ Γ K regime boundary hK
  obtain ⟨δ, hδ, inverse⟩ := sequential c μ Γ K regime boundary hK
  refine ⟨δ, hδ, ?_⟩
  intro l _ hl x q m marks unit error admiss central comparison y r U ρ W small deep
  obtain ⟨upper, shrinks, pullback_limit, forward_limit⟩ :=
    width_at_source_limits width c μ Γ K regime boundary hK l hl x q m
      marks unit error admiss central comparison small deep
  refine ⟨upper, shrinks, pullback_limit, ?_⟩
  intro w hw hlo
  refine ⟨forward_limit w hw hlo, ?_⟩
  have hcen (n : ℕ) := terminal_piece_eq_central (central n)
  let R := δ * min 1 w
  have hR : 0 < R := mul_pos hδ (lt_min zero_lt_one hw)
  have inv : ∀ᶠ n in l, ∃ h : ℂ → ℂ,
      IsLagInverse c (U n) (q n) (x n) (relativeTerminal (y n)) R h := by
    by_contra missing
    have bad : ∃ᶠ n in l, ¬ ∃ h : ℂ → ℂ,
        IsLagInverse c (U n) (q n) (x n) (relativeTerminal (y n)) R h :=
      not_eventually.mp missing
    let u n := (CHeightDef.lagHeight c Γ (x n) (q n) (m n) 0).toReal
    have pick (k : ℕ) : ∃ n,
        (¬ ∃ h : ℂ → ℂ, IsLagInverse c (U n) (q n) (x n) (relativeTerminal (y n)) R h) ∧
        r n < 1 / ((k : ℝ) + 1) ∧ (k : ℝ) ≤ u n ∧ w ≤ W n := by
      have tiny : ∀ᶠ n in l, r n < 1 / ((k : ℝ) + 1) :=
        small.eventually (gt_mem_nhds (by positivity))
      exact (bad.and_eventually (tiny.and (((tendsto_atTop.mp deep) (k : ℝ)).and hlo))).exists
    choose a ha using pick
    have small' : Tendsto (r ∘ a) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun k => (ha k).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have deep' : Tendsto (u ∘ a) atTop atTop :=
      tendsto_atTop_mono (fun k => (ha k).2.2.1) tendsto_natCast_atTop_atTop
    have error' : M131.UniformDiskError μ (x ∘ a) := by
      intro ε hε
      obtain ⟨d, hd, h⟩ := error ε hε
      exact ⟨d, hd, fun k => h (a k)⟩
    obtain ⟨A, hAc, hAz, hAx⟩ := marks
    have branches := inverse (x ∘ a) (q ∘ a) (m ∘ a)
      ⟨A, hAc, hAz, fun n => hAx (a n)⟩ (fun n => unit (a n)) error'
      (fun n => admiss (a n)) (fun n => central (a n)) (fun n => comparison (a n))
      small' deep' w hw (Eventually.of_forall fun k => (ha k).2.2.2)
    obtain ⟨k, branch⟩ := branches.exists
    exact (ha k).1 branch
  classical
  let P n h := IsLagInverse c (U n) (q n) (x n) (relativeTerminal (y n)) R h
  let h n := if hn : ∃ h, P n h then hn.choose else fun _ => 0
  have hP : ∀ᶠ n in l, P n (h n) := by
    filter_upwards [inv] with n hn
    rw [show h n = (show ∃ h, P n h from hn).choose from dite_eq_left hn]
    exact hn.choose_spec
  let p n := Geometry.normalizedRiemannPair (U n) (x n)
  have derivativeBounds := normalized_forward_deriv_bounds boundary admiss hcen
    (χ := fun n => (p n).1) (ψ := fun n => (p n).2)
    (fun n => source_chart boundary (admiss n).2) hw deep hlo
  have hlim : Tendsto (fun n => ‖deriv (h n) 0‖) l (𝓝 0) := by
    refine squeeze_zero' (g := fun n => ρ n / w) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hP, hlo, derivativeBounds] with n hn hlow bounds
      exact relative_inverse_deriv_le hw hn (hlow.trans bounds.1) boundary (admiss n).2
    · simpa using shrinks.div_const w
  refine ⟨h, hP, hlim, ?_⟩
  intro x₀ fixed E hE density v₀ hv₀
  have uni : ∀ᶠ n in l, UnivalentOn (disk 0 R) (h n) ∧ h n 0 = x₀ :=
    hP.mono fun n hn => ⟨hn.2.2.1, hn.2.1.trans (fixed n)⟩
  exact select_near_image_points hl fun _ => image_disk_meets_density_set hR hE density uni hlim hv₀

/-- Once the source width bound is supplied, the only additional estimate
in Proposition 14.4 is the uniform sequential inverse existence statement. -/
theorem width_at_source_iff_sequential_inverse
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type) :
    width_at_source_type ↔ ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
      MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → 1 ≤ K →
      ∃ δ > 0, SequentialSourceInverse c μ Γ K δ := by
  refine ⟨?_, width_at_source_of_sequential_inverse width⟩
  intro full c μ Γ K regime boundary hK
  obtain ⟨δ, hδ, result⟩ := full c μ Γ K regime boundary hK
  refine ⟨δ, hδ, ?_⟩
  intro x q m marks unit error admiss central comparison y W small deep w hw lower
  have conclusions := result (atTop : Filter ℕ) le_rfl x q m marks unit error admiss central
    comparison small deep
  obtain ⟨h, branch, _, _⟩ := (conclusions.2.2.2 w hw lower).2
  exact branch.mono fun _ hb => ⟨_, hb⟩

/-- A uniform bound on intermediate heights gives an inverse with radius
proportional to the capped lower width bound. -/
theorem source_inverse_of_bounded_lag_heights (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {w : ℝ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ q →
        lagPoint c x q 0 ∈ centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        (∀ j ∈ Finset.Ico 1 q, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) →
        0 < w → w ≤ relativeWidth c Γ x q m q →
        ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) (δ * min 1 w) h := by
  obtain ⟨d, _, _, hd, _, _, inverse⟩ := relativeInverseDisks M hM
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro c x Γ q m w boundary admissible hq central deep heights hw lower
  obtain ⟨h, _, _, _, _, all⟩ :=
    inverse boundary admissible q le_rfl hq (terminal_piece_eq_central central) deep heights
  obtain ⟨branch, _, _, _, _, _⟩ := all q hq le_rfl
  have hsub : δ * min 1 w ≤
      (if q = 0 then d else d * relativeInverseWidth (relativeWidth c Γ x q m q)) := by
    rw [ite_eq_right (Nat.ne_zero_of_lt hq)]
    exact mul_le_mul (min_le_left d 1) (min_le_min le_rfl lower)
      (le_min zero_le_one hw.le) hd.le
  have ballsub := Metric.ball_subset_ball (x := (0 : ℂ)) hsub
  have hx : CPuzzleDef.lagPoint c x q q = x := by simp [CPuzzleDef.lagPoint]
  exact ⟨h q, mul_pos hδ (lt_min zero_lt_one hw), branch.2.1.trans hx,
    ⟨⟨Metric.isOpen_ball, fun z hz => branch.2.2.1.1.2 z (ballsub hz)⟩,
      branch.2.2.1.2.mono ballsub⟩,
    branch.2.2.2.1.mono_left ballsub, branch.2.2.2.2.mono ballsub⟩

/-- Failure at the radius given by a height threshold forces a positive
lag strictly below the source to exceed that threshold. -/
theorem positive_lag_height_of_no_source_inverse (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {w : ℝ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ q →
        lagPoint c x q 0 ∈ centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        0 < w → w ≤ relativeWidth c Γ x q m q →
        (¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) (δ * min 1 w) h) →
        ∃ j ∈ Finset.Ico 1 q, M < (lagHeight c Γ x q m j).toReal := by
  obtain ⟨δ, hδ, hδ₁, inverse⟩ := source_inverse_of_bounded_lag_heights M hM
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro c x Γ q m w boundary admissible hq central deep hw lower noBranch
  by_contra! heights
  apply noBranch
  apply inverse boundary admissible hq central deep _ hw lower
  intro j hj
  have hjq := (Finset.mem_Ico.mp hj).2
  have finite := (lagHeight_lt_top c Γ x q m j boundary.1 hjq).ne
  exact (ENNReal.toReal_le_toReal finite ENNReal.ofReal_ne_top).mp
    (by simpa only [ENNReal.toReal_ofReal hM] using heights j hj)

/-- At a deep terminal mark, failure at the radius for a prescribed height
threshold forces both an intermediate large height and a nearby positive-time
singular orbit point. -/
theorem source_inverse_obstructions (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {w : ℝ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ q →
        lagPoint c x q 0 ∈ centralPiece c Γ m →
        4 ≤ (lagHeight c Γ x q m 0).toReal →
        0 < w → w ≤ relativeWidth c Γ x q m q →
        let R := δ * min 1 w
        (¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) R h) →
        (∃ j ∈ Finset.Ico 1 q, M < (lagHeight c Γ x q m j).toReal) ∧
        ∃ k ∈ Finset.Ico 1 q, Exp.a c k ∈
          disk (lagPoint c x q 0) (R * ‖lagPoint c x q 0‖) := by
  obtain ⟨δ, hδ, hδ₁, obstruction⟩ := positive_lag_height_of_no_source_inverse M hM
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro c x Γ q m w boundary admissible hq central deep hw lower R noBranch
  refine ⟨obstruction boundary admissible hq central (by linarith) hw lower noBranch, ?_⟩
  have hR : 0 < R := mul_pos hδ (lt_min zero_lt_one hw)
  have hR₁ : R ≤ 1 := by
    calc
      δ * min 1 w ≤ δ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hδ.le
      _ = δ := mul_one δ
      _ ≤ 1 := hδ₁
  obtain ⟨k, hk, mem⟩ :=
    singular_value_mem_of_no_source_inverse boundary admissible hq central deep hR hR₁ noBranch
  have hk₀ : k ≠ 0 := by
    intro hk₀
    subst k
    change dist (0 : ℂ) (lagPoint c x q 0) < R * ‖lagPoint c x q 0‖ at mem
    rw [dist_zero_left] at mem
    exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg _) hR₁)) mem
  exact ⟨k, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk₀, hk⟩, mem⟩

private theorem width_at_source_of_height_bound
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (height_bound : PositiveLagHeightBound) : width_at_source_type := by
  apply width_at_source_of_sequential_inverse width
  intro c μ Γ K regime boundary hK
  obtain ⟨M, hM, heights⟩ := height_bound c μ Γ K regime boundary hK
  obtain ⟨δ, hδ, _, inverse⟩ := source_inverse_of_bounded_lag_heights M hM
  refine ⟨δ, hδ, ?_⟩
  intro x q m _ _ _ admissible central comparison y W _ deep w hw lower
  filter_upwards [(tendsto_atTop.mp deep) (1 : ℝ), lower] with n hd hn
  refine inverse boundary (admissible n).2 (admissible n).1 (central n) hd ?_ hw hn
  intro j hj
  obtain ⟨hj₁, hjq⟩ := Finset.mem_Ico.mp hj
  exact heights (x n) (q n) (m n) j (admissible n).2 hj (comparison n j hj₁ hjq.le)

private theorem piece_radius_le_of_depth_le {c z : ℂ} {Γ : Set ℂ} {i j : ℕ}
    (boundary : PuzzleBoundary c Γ) (hij : i ≤ j)
    (defined : PuzzlePieceDefined c Γ j z) :
    Geometry.conformalRadius (puzzlePiece c Γ j z) z ≤
      Geometry.conformalRadius (puzzlePiece c Γ i z) z := by
  have defined' : PuzzlePieceDefined c Γ i z :=
    fun h => defined (puzzleBoundaryAt_mono boundary hij h)
  have innerMark : z ∈ puzzlePiece c Γ j z := mem_connectedComponentIn defined
  have outerMark : z ∈ puzzlePiece c Γ i z := mem_connectedComponentIn defined'
  have nested : puzzlePiece c Γ j z ⊆ puzzlePiece c Γ i z :=
    connectedComponentIn_mono _ (compl_subset_compl.mpr (puzzleBoundaryAt_mono boundary hij))
  obtain ⟨innerDomain, innerSimply, innerProper⟩ := puzzlePiece_domain boundary defined
  obtain ⟨outerDomain, outerSimply, outerProper⟩ := puzzlePiece_domain boundary defined'
  have inner := isRiemannComponent_of_domain innerDomain.2.1 innerSimply innerProper innerMark
  have outer := isRiemannComponent_of_domain outerDomain.2.1 outerSimply outerProper outerMark
  have innerEq : connectedComponentIn (puzzlePiece c Γ j z) z = puzzlePiece c Γ j z :=
    (connectedComponentIn_subset _ _).antisymm
      (innerDomain.2.2.subset_connectedComponentIn innerMark subset_rfl)
  have outerEq : connectedComponentIn (puzzlePiece c Γ i z) z = puzzlePiece c Γ i z :=
    (connectedComponentIn_subset _ _).antisymm
      (outerDomain.2.2.subset_connectedComponentIn outerMark subset_rfl)
  have comparison := conformalRadius_comp_le (f := id) inner outer
  change HolomorphicOn (connectedComponentIn (puzzlePiece c Γ j z) z) id →
    MapsTo id (connectedComponentIn (puzzlePiece c Γ j z) z)
      (connectedComponentIn (puzzlePiece c Γ i z) z) →
    ‖deriv (id : ℂ → ℂ) z‖ * Geometry.conformalRadius (puzzlePiece c Γ j z) z ≤
      Geometry.conformalRadius (puzzlePiece c Γ i z) z at comparison
  rw [innerEq, outerEq] at comparison
  simpa only [deriv_id, norm_one, one_mul] using
    comparison ⟨innerDomain.2.1, fun _ _ => differentiableAt_id⟩ nested

private theorem central_radius_le_of_depth_le {c : ℂ} {Γ : Set ℂ} {i j : ℕ}
    (boundary : PuzzleBoundary c Γ) (hij : i ≤ j)
    (defined : PuzzlePieceDefined c Γ j 0) :
    centralRadius c Γ j ≤ centralRadius c Γ i :=
  piece_radius_le_of_depth_le boundary hij defined

private theorem normalized_source_forward_deriv_norm
    {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m) :
    let U := CPuzzleDef.lagPiece c Γ x q m q
    let χ := (Geometry.normalizedRiemannPair U x).1
    ‖deriv (fun v => (Exp.f c)^[q] (χ v) / (‖lagPoint c x q 0‖ : ℂ)) 0‖ =
      ‖deriv ((Exp.f c)^[q]) x‖ * lagRadius c Γ x q m q / ‖lagPoint c x q 0‖ := by
  intro U χ
  have pair := source_chart boundary admissible
  have mark : χ 0 = x := by
    simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using pair.2
  have hχ : HasDerivAt χ (deriv χ 0) 0 :=
    (pair.1.1.2 0 (Metric.mem_ball_self zero_lt_one)).hasDerivAt
  let F := (Exp.f c)^[q]
  have hF : HasDerivAt F (deriv F x) x :=
    (hasDerivAt_iterate c q x).differentiableAt.hasDerivAt
  have hcomp := ((mark.symm ▸ hF : HasDerivAt F (deriv F x) (χ 0)).comp 0 hχ).div_const
    (‖lagPoint c x q 0‖ : ℂ)
  have hρ : ‖deriv χ 0‖ = lagRadius c Γ x q m q := by
    change ‖deriv χ 0‖ = Geometry.conformalRadius U (CPuzzleDef.lagPoint c x q q)
    rw [show CPuzzleDef.lagPoint c x q q = x by simp [CPuzzleDef.lagPoint]]
    rfl
  change ‖deriv (fun v => (F ∘ χ) v / (‖lagPoint c x q 0‖ : ℂ)) 0‖ = _
  rw [hcomp.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), hρ]

/-- The inverse estimate at the fixed base depth zero. -/
def SequentialSourceInverseAtZeroDepth (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K δ : ℝ) : Prop :=
  ∀ (x : ℕ → ℂ) (q : ℕ → ℕ),
    (∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A) →
    (∀ n, ‖μ (x n)‖ = 1) → M131.UniformDiskError μ x →
    (∀ n, 1 ≤ q n ∧ CPuzzleDef.PuzzleAdmissible c Γ (x n) (q n) 0) →
    (∀ n, CPuzzleDef.lagPoint c (x n) (q n) 0 ∈ CPuzzleDef.centralPiece c Γ 0) →
    (∀ n i, 1 ≤ i → i ≤ q n →
      ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ ≤ K * ‖CPuzzleDef.lagPoint c (x n) (q n) i‖) →
    Tendsto (fun n => ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖) atTop (𝓝 0) →
    Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q n) 0 0).toReal) atTop atTop →
    ∀ w > (0 : ℝ), (∀ᶠ n in atTop, w ≤ CWidthDef.relativeWidth c Γ (x n) (q n) 0 (q n)) →
      ∀ᶠ n in atTop, ∃ h : ℂ → ℂ,
        IsLagInverse c (CPuzzleDef.lagPiece c Γ (x n) (q n) 0 (q n)) (q n) (x n)
          (relativeTerminal (CPuzzleDef.lagPoint c (x n) (q n) 0)) (δ * min 1 w) h

/-- The fixed-depth estimate implies the varying-depth estimate. Enlarging
the pieces keeps the terminal height large and the source width bounded below. -/
theorem sequential_source_inverse_of_zero_depth
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {K δ : ℝ}
    (boundary : PuzzleBoundary c Γ) (hδ : 0 < δ)
    (inverse : SequentialSourceInverseAtZeroDepth c μ Γ K δ) :
    SequentialSourceInverse c μ Γ K (min 1 δ / 3) := by
  intro x q m marks unit error admissible central comparison y W small deep w hw lower
  have admissible₀ (n : ℕ) : 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) 0 := by
    refine ⟨(admissible n).1, ?_⟩
    intro i hi h
    exact (admissible n).2 i hi (puzzleBoundaryAt_mono boundary (by omega) h)
  have depthNested (n : ℕ) :
      centralPiece c Γ (m n) ⊆ centralPiece c Γ 0 :=
    connectedComponentIn_mono _ (compl_subset_compl.mpr (puzzleBoundaryAt_mono boundary (Nat.zero_le _)))
  have central₀ (n : ℕ) := depthNested n (central n)
  have height (n : ℕ) : (lagHeight c Γ (x n) (q n) (m n) 0).toReal ≤
      (lagHeight c Γ (x n) (q n) 0 0).toReal := by
    have innerMark : (0 : ℂ) ∈ centralPiece c Γ (m n) :=
      mem_connectedComponentIn (fun h => by
        have h' : (0 : ℂ) ∉ (puzzleBoundaryAt c Γ (m n))ᶜ := fun hz => hz h
        have hcon := connectedComponentIn_eq_empty h'
        have hm : y n ∈ connectedComponentIn (puzzleBoundaryAt c Γ (m n))ᶜ 0 := central n
        exact (show y n ∈ (∅ : Set ℂ) from hcon ▸ hm).elim)
    have defInner : PuzzlePieceDefined c Γ (m n) 0 :=
      connectedComponentIn_subset _ _ innerMark
    have defOuter : PuzzlePieceDefined c Γ 0 0 :=
      fun h => defInner (puzzleBoundaryAt_mono boundary (Nat.zero_le _) h)
    obtain ⟨ci, _⟩ := puzzlePiece_riemannComponent boundary defInner innerMark
    obtain ⟨co, _⟩ := puzzlePiece_riemannComponent boundary defOuter (depthNested n innerMark)
    change (Geometry.green (CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) 0) 0 (y n)).toReal ≤
      (Geometry.green (CPuzzleDef.lagPiece c Γ (x n) (q n) 0 0) 0 (y n)).toReal
    rw [terminal_piece_eq_central (central n), terminal_piece_eq_central (central₀ n)]
    exact planeGreen_mono ci co (depthNested n)
  have deep₀ := tendsto_atTop_mono height deep
  let U n := CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)
  let U₀ n := CPuzzleDef.lagPiece c Γ (x n) (q n) 0 (q n)
  let p n := Geometry.normalizedRiemannPair (U n) (x n)
  let p₀ n := Geometry.normalizedRiemannPair (U₀ n) (x n)
  let W₀ n := CWidthDef.relativeWidth c Γ (x n) (q n) 0 (q n)
  let D n := ‖deriv (fun z => (Exp.f c)^[q n] ((p n).1 z) / (‖y n‖ : ℂ)) 0‖
  let D₀ n := ‖deriv (fun z => (Exp.f c)^[q n] ((p₀ n).1 z) / (‖y n‖ : ℂ)) 0‖
  have deriv_mono (n : ℕ) : D n ≤ D₀ n := by
    have defined : PuzzlePieceDefined c Γ (m n + q n) (x n) := by
      simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using
        (admissible n).2 (q n) le_rfl
    have radius := piece_radius_le_of_depth_le boundary (Nat.le_add_left (q n) (m n)) defined
    dsimp only [D, D₀, p, p₀, U, U₀]
    rw [normalized_source_forward_deriv_norm boundary (admissible n).2,
      normalized_source_forward_deriv_norm boundary (admissible₀ n).2]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let z := CPuzzleDef.lagPoint c (x n) (q n) (q n)
    have hz : z = x n := by simp [z, CPuzzleDef.lagPoint]
    change Geometry.conformalRadius (puzzlePiece c Γ (m n + q n) z) z ≤
      Geometry.conformalRadius (puzzlePiece c Γ (0 + q n) z) z
    rw [hz, Nat.zero_add]
    exact radius
  have lowerD : ∀ᶠ n in atTop, W n ≤ D n :=
    (normalized_forward_deriv_bounds boundary admissible
      (fun n => terminal_piece_eq_central (central n)) (χ := fun n => (p n).1) (ψ := fun n => (p n).2)
      (fun n => source_chart boundary (admissible n).2) hw deep lower).mono fun _ h => h.1
  have ratio₀ : Tendsto (fun n => D₀ n / W₀ n) atTop (𝓝 2) :=
    normalized_forward_deriv_ratio_tendsto boundary admissible₀
      (fun n => terminal_piece_eq_central (central₀ n)) (χ := fun n => (p₀ n).1)
      (ψ := fun n => (p₀ n).2) (fun n => source_chart boundary (admissible₀ n).2) deep₀
  have lower₀ : ∀ᶠ n in atTop, w / 3 ≤ W₀ n := by
    filter_upwards [lower, lowerD, (tendsto_order.mp ratio₀).2 3 (by norm_num),
      (tendsto_atTop.mp deep₀) 1] with n hn hl hρ ht
    have hp : 0 < W₀ n :=
      mul_pos (zero_lt_one.trans_le ht) (Finset.prod_pos fun _ _ => (B_bounds ENNReal.toReal_nonneg).1)
    have hu := (div_le_iff₀ hp).mp hρ.le
    linarith only [hn, hl, deriv_mono n, hu]
  have branches := inverse x q marks unit error admissible₀ central₀ comparison small deep₀
    (w / 3) (by positivity) lower₀
  let R := (min 1 δ / 3) * min 1 w
  have hR : 0 < R := mul_pos (div_pos (lt_min zero_lt_one hδ) (by norm_num)) (lt_min zero_lt_one hw)
  have Rle : R ≤ δ * min 1 (w / 3) := by
    calc
      R ≤ δ * (min 1 w / 3) := by
        dsimp [R]
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ δ * min 1 (w / 3) := by
        gcongr
        apply le_min
        · linarith [min_le_left (1 : ℝ) w]
        · gcongr
          exact min_le_right _ _
  have Rone : R ≤ 1 := by
    have hmin : min 1 δ / 3 ≤ 1 := by linarith [min_le_left (1 : ℝ) δ]
    exact (mul_le_of_le_one_right (div_nonneg (lt_min zero_lt_one hδ).le (by norm_num))
      (min_le_left _ _)).trans hmin
  filter_upwards [branches, (tendsto_atTop.mp deep) 4] with n hn hdeep
  obtain ⟨h, hb⟩ := hn
  have sub : disk (0 : ℂ) R ⊆ disk 0 (δ * min 1 (w / 3)) := Metric.ball_subset_ball Rle
  have hol : HolomorphicOn (disk 0 R) h := ⟨Metric.isOpen_ball, fun z hz => hb.2.2.1.1.2 z (sub hz)⟩
  have maps := relative_terminal_maps_at_large_height boundary (admissible n).2 (admissible n).1
    (central n) hdeep Rone
  have hmark : h 0 = lagPoint c (x n) (q n) (q n) := by
    simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using hb.2.1
  exact ⟨h, hR, hb.2.1, ⟨hol, hb.2.2.1.2.mono sub⟩,
    relative_branch_mapsTo_lagPiece hR hol hmark (hb.2.2.2.2.mono sub) maps,
    hb.2.2.2.2.mono sub⟩

/-- It suffices to prove uniform sequential inverse existence at the fixed
base depth zero in order to recover the full proposition. -/
theorem width_at_source_of_zero_depth_inverse
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (base : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
      MRegime.MRegime c μ → PuzzleBoundary c Γ → 1 ≤ K →
      ∃ δ > 0, SequentialSourceInverseAtZeroDepth c μ Γ K δ) :
    width_at_source_type := by
  apply width_at_source_of_sequential_inverse width
  intro c μ Γ K regime boundary hK
  obtain ⟨δ, hδ, inverse⟩ := base c μ Γ K regime boundary hK
  exact ⟨min 1 δ / 3, div_pos (lt_min zero_lt_one hδ) (by norm_num),
    sequential_source_inverse_of_zero_depth boundary hδ inverse⟩

/-- With the width bound available, the fixed zero-depth inverse estimate
and the full proposition are equivalent. -/
theorem width_at_source_iff_zero_depth_inverse
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type) :
    width_at_source_type ↔ ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
      MRegime.MRegime c μ → PuzzleBoundary c Γ → 1 ≤ K →
      ∃ δ > 0, SequentialSourceInverseAtZeroDepth c μ Γ K δ := by
  refine ⟨?_, width_at_source_of_zero_depth_inverse width⟩
  intro full c μ Γ K regime boundary hK
  obtain ⟨δ, hδ, inverse⟩ :=
    (width_at_source_iff_sequential_inverse width).mp full c μ Γ K regime boundary hK
  refine ⟨δ, hδ, ?_⟩
  intro x q
  exact inverse x q (fun _ => 0)

/-- The disk-avoidance estimate at the central conformal radius scale
bounds all the positive heights needed in the source inverse construction. -/
theorem source_height_bound_of_central_radius_avoidance
    {c : ℂ} {Γ : Set ℂ} {A K : ℝ}
    (boundary : PuzzleBoundary c Γ) (hA : 0 ≤ A) (hK : 1 ≤ K)
    (avoids : ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ,
      centralRadius c Γ i ≤ A * max ‖z‖ ‖(Exp.f c)^[i] z‖) :
    ∀ (x : ℂ) (q m i : ℕ), PuzzleAdmissible c Γ x q m →
      i ∈ Finset.Ico 1 q →
      ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖ →
      lagHeight c Γ x q m i ≤ ENNReal.ofReal (Real.sqrt (A * K)) := by
  intro x q m i admissible hi comparison
  have ⟨hi₁, hiq⟩ := Finset.mem_Ico.mp hi
  by_cases active : PuzzleActive c Γ x q m i
  · have defined : PuzzlePieceDefined c Γ (m + i) 0 :=
      connectedComponentIn_subset _ _ active.2
    have nonzero : lagPoint c x q i ≠ 0 :=
      iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt hiq) x
    have hpos := norm_pos_iff.mpr nonzero
    have iter : (Exp.f c)^[i] (lagPoint c x q i) = lagPoint c x q 0 := by
      change (Exp.f c)^[i] ((Exp.f c)^[q - i] x) = (Exp.f c)^[q - 0] x
      rw [← iterate_add_apply, Nat.add_sub_of_le hiq.le, Nat.sub_zero]
    have radius : centralRadius c Γ (m + i) ≤ (A * K) * ‖lagPoint c x q i‖ := by
      calc
        centralRadius c Γ (m + i) ≤ centralRadius c Γ i :=
          central_radius_le_of_depth_le boundary (Nat.le_add_left i m) defined
        _ ≤ A * max ‖lagPoint c x q i‖ ‖(Exp.f c)^[i] (lagPoint c x q i)‖ :=
          avoids i hi₁ _
        _ ≤ A * (K * ‖lagPoint c x q i‖) := by
          rw [iter]
          exact mul_le_mul_of_nonneg_left
            (max_le (le_mul_of_one_le_left hpos.le hK) comparison) hA
        _ = _ := (mul_assoc ..).symm
    have hu := lagHeight_le_sqrt boundary admissible hiq.le nonzero defined
    have hfinite := (lagHeight_lt_top c Γ x q m i boundary.1 hiq).ne
    apply (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact hu.trans (Real.sqrt_le_sqrt ((div_le_iff₀ hpos).mpr radius))
  · change CHeightDef.lagHeight c Γ x q m i ≤ ENNReal.ofReal (Real.sqrt (A * K))
    rw [(lagHeight_inactive boundary admissible hiq.le active).1]
    exact zero_le

/-- Only disk avoidance and the upper central-radius comparison from
Proposition 14.1 are needed in addition to the source-width bound. -/
theorem width_at_source_of_disk_avoidance_and_radius_upper
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (avoids : ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
      ∃ a : ℝ, 0 < a ∧ ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ,
        a * (Exp.b c i).toReal ≤ max ‖z‖ ‖(Exp.f c)^[i] z‖)
    (upper : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      MRegime.MRegime c μ → PuzzleBoundary c Γ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, 1 ≤ i → centralRadius c Γ i ≤ B * (Exp.b c i).toReal) :
    width_at_source_type := by
  apply width_at_source_of_height_bound width
  intro c μ Γ K regime boundary hK
  obtain ⟨a, ha, bound⟩ := avoids c μ regime
  obtain ⟨B, hB, radius⟩ := upper c μ Γ regime boundary
  refine ⟨Real.sqrt ((B / a) * K), Real.sqrt_nonneg _, ?_⟩
  apply source_height_bound_of_central_radius_avoidance boundary (div_nonneg hB ha.le) hK
  intro i hi z
  calc
    centralRadius c Γ i ≤ B * (Exp.b c i).toReal := radius i hi
    _ ≤ B * (max ‖z‖ ‖(Exp.f c)^[i] z‖ / a) :=
      mul_le_mul_of_nonneg_left
        ((le_div_iff₀ ha).mpr (by simpa [mul_comm] using bound i hi z)) hB
    _ = _ := by ring

/-- Proposition 14.4 from the source-width bound and the positive-lag
height estimate of Proposition 14.1. -/
theorem width_at_source_of_singular_orbit_scale
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    (scale : Specs.YeChenExp.M141.singular_orbit_scale_type) : width_at_source_type := by
  apply width_at_source_of_height_bound width
  intro c μ Γ K regime boundary hK
  obtain ⟨_, _, _, _, _, _, _, heights⟩ := scale c μ Γ regime boundary
  obtain ⟨M, hM, heights⟩ := heights K hK
  refine ⟨M, hM.le, fun x q m j admiss hj comparison => ?_⟩
  obtain ⟨hj₁, hjq⟩ := Finset.mem_Ico.mp hj
  exact (heights x q m j admiss hj₁ hjq.le (Or.inr hjq) comparison).2

/-- Proposition 14.4. The source-width bound supplies the upper bound, and
the singular-orbit scale estimate controls the heights at positive lags
needed for the uniform inverse disk. -/
theorem width_at_source : width_at_source_type :=
  width_at_source_of_singular_orbit_scale source_width_bounded singular_orbit_scale

/-- A large intermediate height forces both endpoints of its terminal orbit
segment to be small relative to the central radius at that lag. -/
theorem endpoints_small_of_large_source_height
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {K M : ℝ}
    (boundary : PuzzleBoundary c Γ) (admissible : PuzzleAdmissible c Γ x q m)
    (hi : i < q) (hK : 1 ≤ K) (hM : 0 < M)
    (comparison : ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖)
    (height : M < (lagHeight c Γ x q m i).toReal) :
    max ‖lagPoint c x q i‖ ‖(Exp.f c)^[i] (lagPoint c x q i)‖ <
      (K / M ^ 2) * centralRadius c Γ i := by
  have active : PuzzleActive c Γ x q m i := by
    by_contra no
    change M < (CHeightDef.lagHeight c Γ x q m i).toReal at height
    rw [(lagHeight_inactive boundary admissible hi.le no).1, ENNReal.toReal_zero] at height
    exact (not_lt_of_ge hM.le) height
  have defined : PuzzlePieceDefined c Γ (m + i) 0 :=
    connectedComponentIn_subset _ _ active.2
  have nonzero : lagPoint c x q i ≠ 0 :=
    iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt hi) x
  have hnorm := norm_pos_iff.mpr nonzero
  have hsqrt := height.trans_le (lagHeight_le_sqrt boundary admissible hi.le nonzero defined)
  have hsquare : M ^ 2 < centralRadius c Γ (m + i) / ‖lagPoint c x q i‖ :=
    (Real.lt_sqrt hM.le).mp hsqrt
  have hsmall : ‖lagPoint c x q i‖ < centralRadius c Γ i / M ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hM)).mpr
    rw [mul_comm]
    exact ((lt_div_iff₀ hnorm).mp hsquare).trans_le
      (central_radius_le_of_depth_le boundary (Nat.le_add_left i m) defined)
  have iter : (Exp.f c)^[i] (lagPoint c x q i) = lagPoint c x q 0 := by
    change (Exp.f c)^[i] ((Exp.f c)^[q - i] x) = (Exp.f c)^[q - 0] x
    rw [← iterate_add_apply, Nat.add_sub_of_le hi.le, Nat.sub_zero]
  rw [iter, div_mul_eq_mul_div, mul_div_assoc]
  exact (max_le (le_mul_of_one_le_left hnorm.le hK) comparison).trans_lt
    (mul_lt_mul_of_pos_left hsmall (zero_lt_one.trans_le hK))

/-- Failure of the marked inverse at a given height threshold produces a
positive-lag segment with both endpoints small in its central radius scale. -/
theorem small_endpoints_of_no_source_inverse (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {K w : ℝ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ q → 1 ≤ K →
        lagPoint c x q 0 ∈ centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        (∀ i ∈ Finset.Ico 1 q, ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖) →
        0 < w → w ≤ relativeWidth c Γ x q m q →
        (¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) (δ * min 1 w) h) →
        ∃ i ∈ Finset.Ico 1 q,
          max ‖lagPoint c x q i‖ ‖(Exp.f c)^[i] (lagPoint c x q i)‖ <
            (K / M ^ 2) * centralRadius c Γ i := by
  obtain ⟨δ, hδ, hδ₁, obstruction⟩ := positive_lag_height_of_no_source_inverse M hM.le
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro c x Γ q m K w boundary admissible hq hK central deep comparison hw lower failure
  obtain ⟨i, hi, height⟩ := obstruction boundary admissible hq central deep hw lower failure
  exact ⟨i, hi, endpoints_small_of_large_source_height boundary admissible
    (Finset.mem_Ico.mp hi).2 hK hM (comparison i hi) height⟩

private theorem finite_return_endpoints_bounded_below
    {c : ℂ} (hc : c ≠ 0) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ z : ℂ,
      ε ≤ max ‖z‖ ‖(Exp.f c)^[j] z‖ := by
  induction N with
  | zero =>
    exact ⟨1, zero_lt_one, fun j hj hjN => (by omega : False).elim⟩
  | succ N ih =>
    obtain ⟨ε, hε, previous⟩ := ih
    let F := (Exp.f c)^[N + 1]
    have hF : Continuous F := (continuous_const.mul Complex.continuous_exp).iterate _
    have hpos : 0 < ‖F 0‖ := norm_pos_iff.mpr (iterate_ne_zero hc (Nat.le_add_left 1 N) 0)
    have half : ‖F 0‖ / 2 < ‖F 0‖ := by linarith
    have near : ∀ᶠ z : ℂ in 𝓝 0, ‖F 0‖ / 2 < ‖F z‖ :=
      hF.continuousAt.norm.tendsto.eventually (lt_mem_nhds half)
    obtain ⟨d, hd, within⟩ := Metric.eventually_nhds_iff.mp near
    refine ⟨min ε (min d (‖F 0‖ / 2)), lt_min hε (lt_min hd (by positivity)), ?_⟩
    intro j hj hjN z
    by_cases hj' : j ≤ N
    · exact (min_le_left _ _).trans (previous j hj hj' z)
    · have he : j = N + 1 := by omega
      subst j
      by_cases hz : ‖z‖ < d
      · exact (min_le_right _ _).trans
          ((min_le_right _ _).trans ((within (by simpa only [dist_zero_right] using hz)).le.trans
            (le_max_right _ _)))
      · exact (min_le_right _ _).trans
          ((min_le_left _ _).trans ((le_of_not_gt hz).trans (le_max_left _ _)))

private theorem finite_orbit_on_compact_bounded_below
    {c : ℂ} {A : Set ℂ} (hc : c ≠ 0) (compact : IsCompact A) (avoids : 0 ∉ A)
    (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, j ≤ N → ∀ z ∈ A, ε ≤ ‖(Exp.f c)^[j] z‖ := by
  by_cases hA : A.Nonempty
  · have pointwise (j : ℕ) :
        ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ A, ε ≤ ‖(Exp.f c)^[j] z‖ := by
      have hF : Continuous ((Exp.f c)^[j]) :=
        (continuous_const.mul Complex.continuous_exp).iterate _
      obtain ⟨z, hz, hmin⟩ := compact.exists_isMinOn hA hF.norm.continuousOn
      refine ⟨_, norm_pos_iff.mpr ?_, fun w hw => hmin hw⟩
      cases j with
      | zero =>
        simpa using (show z ≠ 0 from fun he => avoids (he ▸ hz))
      | succ j =>
        exact iterate_ne_zero hc (Nat.le_add_left 1 j) z
    induction N with
    | zero =>
      obtain ⟨ε, hε, bound⟩ := pointwise 0
      exact ⟨ε, hε, fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ bound⟩
    | succ N ih =>
      obtain ⟨ε, hε, previous⟩ := ih
      obtain ⟨d, hd, bound⟩ := pointwise (N + 1)
      refine ⟨min ε d, lt_min hε hd, ?_⟩
      intro j hj z hz
      by_cases hj' : j ≤ N
      · exact (min_le_left _ _).trans (previous j hj' z hz)
      · have he : j = N + 1 := by omega
        subst j
        exact (min_le_right _ _).trans (bound z hz)
  · exact ⟨1, zero_lt_one, fun _ _ z hz => (hA ⟨z, hz⟩).elim⟩

/-- When the sources range over a compact subset off zero, the lags witnessing
failure of the fixed marked inverse can be forced beyond any prescribed
number of steps from both ends of the orbit segment. -/
theorem middle_lag_of_no_source_inverse
    {c : ℂ} {Γ A : Set ℂ} {K : ℝ} (boundary : PuzzleBoundary c Γ)
    (compact : IsCompact A) (avoids : 0 ∉ A) (hK : 1 ≤ K)
    (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {x : ℂ} {q m : ℕ} {w : ℝ},
        x ∈ A → PuzzleAdmissible c Γ x q m → 1 ≤ q →
        lagPoint c x q 0 ∈ centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        (∀ i ∈ Finset.Ico 1 q, ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖) →
        0 < w → w ≤ relativeWidth c Γ x q m q →
        (¬ ∃ h : ℂ → ℂ, IsLagInverse c (lagPiece c Γ x q m q) q x
          (relativeTerminal (lagPoint c x q 0)) (δ * min 1 w) h) →
        ∃ i ∈ Finset.Ico 1 q, N < i ∧ N < q - i ∧
          max ‖lagPoint c x q i‖ ‖(Exp.f c)^[i] (lagPoint c x q i)‖ <
            η * centralRadius c Γ i := by
  obtain ⟨ε₁, hε₁, terminal⟩ := finite_return_endpoints_bounded_below boundary.1 N
  obtain ⟨ε₂, hε₂, source⟩ := finite_orbit_on_compact_bounded_below boundary.1 compact avoids N
  let s := max 1 (centralRadius c Γ 0)
  let t := min η (min ε₁ ε₂ / s)
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have ht : 0 < t := lt_min hη (div_pos (lt_min hε₁ hε₂) hs)
  let M := Real.sqrt (K / t)
  have hKt : 0 < K / t := div_pos (zero_lt_one.trans_le hK) ht
  have hM : 0 < M := Real.sqrt_pos.2 hKt
  have hcoef : K / M ^ 2 = t := by
    rw [show M ^ 2 = K / t from Real.sq_sqrt hKt.le]
    field_simp [ne_of_gt ht, ne_of_gt (zero_lt_one.trans_le hK)]
  obtain ⟨δ, hδ, hδ₁, obstruction⟩ := positive_lag_height_of_no_source_inverse M hM.le
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro x q m w hx admissible hq central deep comparison hw lower failure
  obtain ⟨i, hi, height⟩ := obstruction boundary admissible hq central deep hw lower failure
  have ⟨hi₁, hiq⟩ := Finset.mem_Ico.mp hi
  have ends := endpoints_small_of_large_source_height boundary admissible hiq hK hM
    (comparison i hi) height
  rw [hcoef] at ends
  have active : PuzzleActive c Γ x q m i := by
    by_contra no
    change M < (CHeightDef.lagHeight c Γ x q m i).toReal at height
    rw [(lagHeight_inactive boundary admissible hiq.le no).1, ENNReal.toReal_zero] at height
    exact (not_lt_of_ge hM.le) height
  have deflag : PuzzlePieceDefined c Γ (m + i) 0 :=
    connectedComponentIn_subset _ _ active.2
  have defi : PuzzlePieceDefined c Γ i 0 :=
    fun hc => deflag (puzzleBoundaryAt_mono boundary (Nat.le_add_left i m) hc)
  have radius : centralRadius c Γ i ≤ s :=
    (central_radius_le_of_depth_le boundary (Nat.zero_le i) defi).trans (le_max_right _ _)
  have eps : t * centralRadius c Γ i ≤ min ε₁ ε₂ :=
    calc
      t * centralRadius c Γ i ≤ t * s := mul_le_mul_of_nonneg_left radius ht.le
      _ ≤ min ε₁ ε₂ := (le_div_iff₀ hs).mp (min_le_right _ _)
  have noShort : N < i := by
    by_contra! short
    exact (not_lt_of_ge ((min_le_left _ _).trans
      (terminal i hi₁ short (lagPoint c x q i)))) (ends.trans_le eps)
  have noEarly : N < q - i := by
    by_contra! early
    have b : ε₂ ≤ ‖lagPoint c x q i‖ := source (q - i) early x hx
    exact (not_lt_of_ge ((min_le_right _ _).trans (b.trans (le_max_left _ _)))) (ends.trans_le eps)
  have hpositive : 0 < t * centralRadius c Γ i :=
    ((norm_nonneg _).trans (le_max_left _ _)).trans_lt ends
  have hnonneg : 0 ≤ centralRadius c Γ i :=
    (pos_of_mul_pos_right hpositive ht.le).le
  exact ⟨i, hi, noShort, noEarly, ends.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg)⟩

private theorem truncated_lagPoint {c x : ℂ} {q i j : ℕ} (_hi : i ≤ q)
    (_hj : j ≤ q - i) :
    lagPoint c x (q - i) j = lagPoint c x q (i + j) := by
  change (Exp.f c)^[(q - i) - j] x = (Exp.f c)^[q - (i + j)] x
  rw [Nat.sub_sub]

private theorem truncated_admissible {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} (hi : i ≤ q)
    (admissible : PuzzleAdmissible c Γ x q m) : PuzzleAdmissible c Γ x (q - i) (m + i) := by
  intro j hj
  change PuzzlePieceDefined c Γ (m + i + j) (lagPoint c x (q - i) j)
  rw [truncated_lagPoint hi hj, Nat.add_assoc]
  exact admissible (i + j) (by omega)

private theorem inverse_zero_iterate_deriv_bound {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {c y z : ℂ} {U : Set ℂ} {i : ℕ} {R : ℝ} {g : ℂ → ℂ} {v : ℂ},
        IsLagInverse c U i z (relativeTerminal y) R g → ‖v‖ ≤ θ * R → g v = 0 →
        ‖deriv ((Exp.f c)^[i]) z‖ * ‖z‖ ≤ B * ‖v‖ * ‖y‖ := by
  obtain ⟨_, B, _, hB, growth⟩ := koebe_twoPoint θ hθ₀ hθ₁
  refine ⟨B, hB, ?_⟩
  intro c y z U i R g v branch inside zero
  let D := deriv ((Exp.f c)^[i]) z
  have disp : ‖z‖ ≤ B * ‖deriv g 0‖ * ‖v‖ := by
    by_cases hv : v = 0
    · have hz : z = 0 := branch.2.1.symm.trans (hv ▸ zero)
      simp [hz, hv]
    · have hv' : v ∈ Metric.closedBall (0 : ℂ) (θ * R) := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using inside
      have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (θ * R) :=
        Metric.mem_closedBall_self (mul_nonneg hθ₀ branch.1.le)
      have G := ((growth g 0 R branch.1 branch.2.2.1 0 h0 v hv').2 (Ne.symm hv)).2
      rw [branch.2.1, zero, zero_sub, sub_zero, norm_div, norm_neg] at G
      exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp G
  have comp := ((branch.2.1.symm ▸ (hasDerivAt_iterate c i z).differentiableAt.hasDerivAt :
      HasDerivAt ((Exp.f c)^[i]) D (g 0))).comp 0
    (branch.2.2.1.1.2 0 (Metric.mem_ball_self branch.1)).hasDerivAt
  have hτ : HasDerivAt (relativeTerminal y) y 0 := by
    change HasDerivAt (fun a : ℂ => y * (1 + a)) y 0
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul y
  have eq : (Exp.f c)^[i] ∘ g =ᶠ[𝓝 0] relativeTerminal y :=
    by
      have nb : ∀ᶠ a in 𝓝 (0 : ℂ), a ∈ disk 0 R := Metric.ball_mem_nhds _ branch.1
      exact nb.mono fun _ ha => branch.2.2.2.2 ha
  have prod : ‖D‖ * ‖deriv g 0‖ = ‖y‖ := by
    simpa only [norm_mul] using congrArg norm
      (comp.deriv.symm.trans (hτ.congr_of_eventuallyEq eq).deriv)
  calc
    ‖D‖ * ‖z‖ ≤ ‖D‖ * (B * ‖deriv g 0‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left disp (norm_nonneg _)
    _ = B * ‖v‖ * (‖D‖ * ‖deriv g 0‖) := by ring
    _ = B * ‖v‖ * ‖y‖ := by rw [prod]

/-- At positive source width, an intermediate mark of comparable modulus
cannot reach zero within a fixed fraction of a relative inverse disk at parameters
tending to zero. The width hypothesis is applied to the truncated histories
ending at the intermediate marks. -/
theorem no_interior_zero_at_comparable_lag
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {K L w θ : ℝ}
    (regime : MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hw : 0 < w) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {x v : ℕ → ℂ} {q m i : ℕ → ℕ} {R : ℕ → ℝ} {g : ℕ → ℂ → ℂ}
    (marks : ∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A)
    (unit : ∀ n, ‖μ (x n)‖ = 1) (error : M131.UniformDiskError μ x)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (lags : ∀ n, 1 ≤ i n ∧ i n < q n)
    (central : ∀ n, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ (m n))
    (comparison : ∀ n j, 1 ≤ j → j ≤ q n →
      ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) j‖)
    (comparable : ∀ n, ‖lagPoint c (x n) (q n) (i n)‖ ≤
      L * ‖lagPoint c (x n) (q n) 0‖)
    (small : Tendsto (fun n => ‖lagPoint c (x n) (q n) 0‖) atTop (𝓝 0))
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) atTop atTop)
    (lower : ∀ᶠ n in atTop, w ≤ relativeWidth c Γ (x n) (q n) (m n) (q n))
    (near : Tendsto v atTop (𝓝 0))
    (zeros : ∀ n, IsLagInverse c (lagPiece c Γ (x n) (q n) (m n) (i n)) (i n)
      (lagPoint c (x n) (q n) (i n)) (relativeTerminal (lagPoint c (x n) (q n) 0))
      (R n) (g n) ∧ ‖v n‖ ≤ θ * R n ∧ g n (v n) = 0) : False := by
  let q' n := q n - i n
  let m' : ℕ → ℕ := fun _ => 0
  let y n := CPuzzleDef.lagPoint c (x n) (q n) 0
  let z n := CPuzzleDef.lagPoint c (x n) (q n) (i n)
  have point (n : ℕ) : CPuzzleDef.lagPoint c (x n) (q' n) 0 = z n := by
    simpa only [Nat.add_zero] using
      (truncated_lagPoint (c := c) (x := x n) (lags n).2.le (Nat.zero_le (q' n)))
  have admiss' (n : ℕ) : 1 ≤ q' n ∧ PuzzleAdmissible c Γ (x n) (q' n) (m' n) := by
    refine ⟨Nat.sub_pos_of_lt (lags n).2, ?_⟩
    intro j hj blocked
    exact (truncated_admissible (lags n).2.le (admissible n).2 j hj)
      (puzzleBoundaryAt_mono boundary (by dsimp [m']; omega) blocked)
  have central' (n : ℕ) : CPuzzleDef.lagPoint c (x n) (q' n) 0 ∈ centralPiece c Γ (m' n) := by
    have hv : v n ∈ disk 0 (R n) := by
      change dist (v n) 0 < R n
      rw [dist_zero_right]
      exact (zeros n).2.1.trans_lt (mul_lt_of_lt_one_left (zeros n).1.1 hθ₁)
    have hzero : (0 : ℂ) ∈ CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (i n) :=
      (zeros n).2.2 ▸ (zeros n).1.2.2.2.1 hv
    have hdef := (admissible n).2 (i n) (lags n).2.le
    have eq := (puzzleActive_iff (lags n).2.le hdef).mp ⟨(lags n).2.le, hzero⟩
    have hz : z n ∈ CPuzzleDef.centralPiece c Γ (m n + i n) := by
      rw [← eq]
      exact mem_connectedComponentIn hdef
    rw [point n]
    exact connectedComponentIn_mono _
      (compl_subset_compl.mpr (puzzleBoundaryAt_mono boundary (Nat.zero_le _))) hz
  have comp' (n j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ q' n) :
      ‖CPuzzleDef.lagPoint c (x n) (q' n) 0‖ ≤
        L * K * ‖CPuzzleDef.lagPoint c (x n) (q' n) j‖ := by
    rw [point n, show CPuzzleDef.lagPoint c (x n) (q' n) j =
      CPuzzleDef.lagPoint c (x n) (q n) (i n + j) from truncated_lagPoint (lags n).2.le hj',
      mul_assoc]
    exact (comparable n).trans (mul_le_mul_of_nonneg_left
      (comparison n (i n + j) (by omega) (by dsimp [q'] at hj'; omega))
      (zero_le_one.trans hL))
  have small' : Tendsto (fun n => ‖CPuzzleDef.lagPoint c (x n) (q' n) 0‖) atTop (𝓝 0) := by
    simp_rw [point]
    exact squeeze_zero (fun _ => norm_nonneg _) comparable (by simpa using small.const_mul L)
  have deep' : Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q' n) (m' n) 0).toReal)
      atTop atTop := by
    let V := CPuzzleDef.centralPiece c Γ 0
    have defV : PuzzlePieceDefined c Γ 0 0 := boundary.2.2.2.2.1
    obtain ⟨component, _⟩ :=
      puzzlePiece_riemannComponent boundary defV (mem_connectedComponentIn defV)
    have normSmall : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
      simpa only [point] using small'
    have nonzero (n : ℕ) : z n ≠ 0 :=
      iterate_ne_zero boundary.1 (Nat.sub_pos_of_lt (lags n).2) (x n)
    have hz : Tendsto z atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr normSmall,
        Eventually.of_forall fun n => nonzero n⟩
    have positive : Tendsto (fun n => ‖z n‖) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨normSmall,
        Eventually.of_forall fun n => norm_pos_iff.mpr (nonzero n)⟩
    have reg := (planeGreen_regular_limit component).comp hz
    have log := Real.tendsto_log_nhdsGT_zero.comp positive
    have piece (n : ℕ) : CPuzzleDef.lagPiece c Γ (x n) (q' n) (m' n) 0 = V :=
      terminal_piece_eq_central (central' n)
    apply tendsto_atTop.mpr
    intro H
    have hlog := (tendsto_atBot.mp log) (Real.log (Geometry.conformalRadius V 0) - 1 - H)
    have hreg := reg.eventually (lt_mem_nhds (show
      Real.log (Geometry.conformalRadius V 0) - 1 < Real.log (Geometry.conformalRadius V 0)
      by linarith))
    filter_upwards [hlog, hreg] with n hl hr
    change _ ≤ (Geometry.green _ 0 _).toReal
    rw [piece, point]
    change Real.log ‖z n‖ ≤ _ at hl
    change _ < (Geometry.green V 0 (z n)).toReal + Real.log ‖z n - 0‖ at hr
    rw [sub_zero] at hr
    linarith
  obtain ⟨C, hC, upper⟩ := width c μ Γ (L * K) x q' m' regime boundary
    (one_le_mul_of_one_le_of_one_le hL hK) marks unit error admiss' central' comp' small' deep'
  let p n := Geometry.normalizedRiemannPair (CPuzzleDef.lagPiece c Γ (x n) (q n) (m n) (q n)) (x n)
  let p' n := Geometry.normalizedRiemannPair (CPuzzleDef.lagPiece c Γ (x n) (q' n) (m' n) (q' n)) (x n)
  let D n := ‖deriv (fun a => (Exp.f c)^[q n] ((p n).1 a) / (‖y n‖ : ℂ)) 0‖
  let D' n := ‖deriv (fun a => (Exp.f c)^[q' n] ((p' n).1 a) / (‖z n‖ : ℂ)) 0‖
  have large : ∀ᶠ n in atTop, w ≤ D n :=
    (normalized_forward_deriv_bounds boundary admissible (fun n => terminal_piece_eq_central (central n))
      (χ := fun n => (p n).1) (ψ := fun n => (p n).2)
      (fun n => source_chart boundary (admissible n).2) hw deep lower).mp
      (lower.mono fun n hn h => hn.trans h.1)
  have ratio := normalized_forward_deriv_ratio_tendsto boundary admiss'
    (fun n => terminal_piece_eq_central (central' n)) (χ := fun n => (p' n).1)
    (ψ := fun n => (p' n).2) (fun n => source_chart boundary (admiss' n).2) deep'
  have upperD : ∀ᶠ n in atTop, D' n ≤ 3 * C := by
    filter_upwards [upper, (tendsto_order.mp ratio).2 3 (by norm_num),
      (tendsto_atTop.mp deep') 1] with n hW hratio ht
    have hpos : 0 < CWidthDef.relativeWidth c Γ (x n) (q' n) (m' n) (q' n) :=
      mul_pos (zero_lt_one.trans_le ht) (Finset.prod_pos fun _ _ => (B_bounds ENNReal.toReal_nonneg).1)
    rw [point] at hratio
    exact ((div_le_iff₀ hpos).mp hratio.le).trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  obtain ⟨B, hB, estimate⟩ := inverse_zero_iterate_deriv_bound hθ₀ hθ₁
  have decay : Tendsto (fun n => B * ‖v n‖ * (3 * C)) atTop (𝓝 0) := by
    simpa using (near.norm.const_mul B).mul_const (3 * C)
  have compareD (n : ℕ) : D n ≤ B * ‖v n‖ * D' n := by
    have hpart := estimate (zeros n).1 (zeros n).2.1 (zeros n).2.2
    have hq' : q' n ≤ m n + q n := by dsimp [q']; omega
    have defSource : PuzzlePieceDefined c Γ (m n + q n) (x n) := by
      simpa only [CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using
        (admissible n).2 (q n) le_rfl
    have hr : CHeightDef.lagRadius c Γ (x n) (q n) (m n) (q n) ≤
        CHeightDef.lagRadius c Γ (x n) (q' n) (m' n) (q' n) := by
      simpa only [CHeightDef.lagRadius, CPuzzleDef.lagPiece, CPuzzleDef.lagPoint, Nat.sub_self,
        iterate_zero, id_eq, m', Nat.zero_add] using piece_radius_le_of_depth_le boundary hq' defSource
    have hy : 0 < ‖y n‖ := norm_pos_iff.mpr (iterate_ne_zero boundary.1 (admissible n).1 (x n))
    have hz : 0 < ‖z n‖ := norm_pos_iff.mpr (iterate_ne_zero boundary.1 (admiss' n).1 (x n))
    have chain : ‖deriv ((Exp.f c)^[q n]) (x n)‖ =
        ‖deriv ((Exp.f c)^[i n]) (z n)‖ * ‖deriv ((Exp.f c)^[q' n]) (x n)‖ := by
      have H := ((hasDerivAt_iterate c (i n) (z n)).differentiableAt.hasDerivAt).comp (x n)
        ((hasDerivAt_iterate c (q' n) (x n)).differentiableAt.hasDerivAt)
      change HasDerivAt (((Exp.f c)^[i n]) ∘ ((Exp.f c)^[q' n])) _ _ at H
      rw [← iterate_add, show i n + q' n = q n from Nat.add_sub_of_le (lags n).2.le] at H
      rw [H.deriv, norm_mul]
      rfl
    dsimp only [D, D', p, p']
    rw [show z n = CPuzzleDef.lagPoint c (x n) (q' n) 0 from (point n).symm,
      normalized_source_forward_deriv_norm boundary (admissible n).2,
      normalized_source_forward_deriv_norm boundary (admiss' n).2]
    change _ * CHeightDef.lagRadius c Γ (x n) (q n) (m n) (q n) / ‖y n‖ ≤
      B * ‖v n‖ * (_ * CHeightDef.lagRadius c Γ (x n) (q' n) (m' n) (q' n) / _)
    rw [show lagPoint c (x n) (q' n) 0 = z n from point n, chain]
    have rho : 0 ≤ CHeightDef.lagRadius c Γ (x n) (q n) (m n) (q n) := by
      simp only [CHeightDef.lagRadius, CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq,
        Geometry.conformalRadius]
      exact norm_nonneg _
    have scale : ‖deriv ((Exp.f c)^[i n]) (z n)‖ / ‖y n‖ ≤ B * ‖v n‖ / ‖z n‖ := by
      apply (div_le_div_iff₀ hy hz).mpr
      exact hpart
    let T := ‖deriv ((Exp.f c)^[q' n]) (x n)‖
    let ρ := CHeightDef.lagRadius c Γ (x n) (q n) (m n) (q n)
    let ρ' := CHeightDef.lagRadius c Γ (x n) (q' n) (m' n) (q' n)
    let d := ‖deriv ((Exp.f c)^[i n]) (z n)‖
    change d * T * ρ / ‖y n‖ ≤ B * ‖v n‖ * (T * ρ' / ‖z n‖)
    calc
      _ = (d / ‖y n‖) * (T * ρ) := by ring
      _ ≤ (B * ‖v n‖ / ‖z n‖) * (T * ρ) :=
        mul_le_mul_of_nonneg_right scale (mul_nonneg (norm_nonneg _) rho)
      _ ≤ (B * ‖v n‖ / ‖z n‖) * (T * ρ') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have bad : ∀ᶠ n in (atTop : Filter ℕ), False := by
    filter_upwards [large, upperD, decay.eventually (gt_mem_nhds hw)] with n hn hu hd
    exact (not_lt_of_ge (hn.trans ((compareD n).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))))) hd
  exact bad.exists.choose_spec

private theorem inverse_zero_marks_comparable {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ {c : Exp.Parameter} {y z : ℂ} {U : Set ℂ} {i : ℕ} {R : ℝ}
        {g : ℂ → ℂ} {v : ℂ}, ¬ Exp.Hyperbolic c → 1 ≤ i → y ≠ 0 →
        IsLagInverse c U i z (relativeTerminal y) R g → R ≤ 1 →
        ‖v‖ ≤ θ * R → g v = 0 → ‖z‖ ≤ L * ‖y‖ := by
  obtain ⟨a, B, ha, hB, growth⟩ := koebe_twoPoint θ hθ₀ hθ₁
  have hgap : 0 < 1 - θ := sub_pos.mpr hθ₁
  let L := max 1 (8 * B / (a * (1 - θ)))
  refine ⟨L, le_max_left _ _, ?_⟩
  intro c y z U i R g v noHyper hi hy branch hR inside hit
  by_contra! far
  have hv' : v ∈ Metric.closedBall (0 : ℂ) (θ * R) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using inside
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (θ * R) :=
    Metric.mem_closedBall_self (mul_nonneg hθ₀ branch.1.le)
  have hv : v ≠ 0 := by
    intro e
    have hz : z = 0 := branch.2.1.symm.trans (e ▸ hit)
    rw [hz, norm_zero] at far
    exact (not_lt_of_ge (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _))) far
  have distor := growth g 0 R branch.1 branch.2.2.1 0 h0 v hv'
  have disp := (distor.2 hv.symm).2
  rw [branch.2.1, hit, zero_sub, sub_zero, norm_div, norm_neg] at disp
  have bound : a * ‖z‖ ≤ B * (‖deriv g v‖ * R) := by
    have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left distor.1.1 hB.le) (norm_nonneg v)
    calc
      a * ‖z‖ ≤ a * (B * ‖deriv g 0‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (norm_pos_iff.mpr hv)).mp disp) ha.le
      _ = (B * (a * ‖deriv g 0‖)) * ‖v‖ := by ring
      _ ≤ (B * ‖deriv g v‖) * ‖v‖ := hd
      _ ≤ (B * ‖deriv g v‖) * R := mul_le_mul_of_nonneg_left
        (inside.trans (mul_le_of_le_one_left branch.1.le hθ₁.le)) (by positivity)
      _ = _ := by ring
  have radius : 2 * ‖y‖ < ((1 - θ) * R) * ‖deriv g v‖ / 4 := by
    have hscale : 0 < a * (1 - θ) := mul_pos ha hgap
    have hf := mul_lt_mul_of_pos_left
      ((mul_le_mul_of_nonneg_right (le_max_right 1 (8 * B / (a * (1 - θ))))
        (norm_nonneg y)).trans_lt far) hscale
    have e : (a * (1 - θ)) * (8 * B / (a * (1 - θ)) * ‖y‖) = 8 * B * ‖y‖ := by
      field_simp [ne_of_gt ha, ne_of_gt hgap]
    rw [e] at hf
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply lt_of_mul_lt_mul_left _ hB.le
    calc
      B * (2 * ‖y‖ * 4) = 8 * B * ‖y‖ := by ring
      _ < (a * (1 - θ)) * ‖z‖ := hf
      _ = (1 - θ) * (a * ‖z‖) := by ring
      _ ≤ (1 - θ) * (B * (‖deriv g v‖ * R)) := mul_le_mul_of_nonneg_left bound hgap.le
      _ = _ := by ring
  have contained : disk v ((1 - θ) * R) ⊆ disk 0 R := by
    intro b hb
    change dist b v < (1 - θ) * R at hb
    change dist b 0 < R
    have ht := dist_triangle b v (0 : ℂ)
    rw [dist_zero_right v] at ht
    linarith
  have uni : UnivalentOn (disk v ((1 - θ) * R)) g :=
    ⟨⟨Metric.isOpen_ball, fun _ hb => branch.2.2.1.1.2 _ (contained hb)⟩,
      branch.2.2.1.2.mono contained⟩
  have image := quarter g v ((1 - θ) * R) (mul_pos hgap branch.1) uni
  rw [hit] at image
  have trap : MapsTo ((Exp.f c)^[i]) (Metric.closedBall 0 (2 * ‖y‖)) (Metric.ball 0 (2 * ‖y‖)) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := image (Metric.closedBall_subset_ball radius hb)
    have hd := contained ht
    have he := branch.2.2.2.2 hd
    change (Exp.f c)^[i] (g t) = y * (1 + t) at he
    change dist ((Exp.f c)^[i] (g t)) 0 < 2 * ‖y‖
    rw [he, dist_zero_right, norm_mul]
    have hnorm : ‖t‖ < 1 := (by simpa only [Base.disk, Metric.mem_ball, dist_zero_right] using hd :
      ‖t‖ < R).trans_le hR
    have hlt : ‖(1 : ℂ) + t‖ < 2 := (norm_add_le _ _).trans_lt (by simp only [norm_one]; linarith)
    exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hy)).trans_le (mul_comm _ _).le
  exact (no_trapping_closedBall noHyper hi (by positivity : 0 < 2 * ‖y‖)) trap

/-- A positive lower source width excludes zeros approaching zero in the
interior of partial relative inverse disks of radius at most one, at any fixed
fraction of their radii. -/
theorem no_interior_zero_at_positive_source_width
    (width : Specs.YeChenExp.MSourceBound.source_width_bounded_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {K w θ : ℝ}
    (regime : MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ)
    (hK : 1 ≤ K) (hw : 0 < w) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {x v : ℕ → ℂ} {q m i : ℕ → ℕ} {R : ℕ → ℝ} {g : ℕ → ℂ → ℂ}
    (marks : ∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A)
    (unit : ∀ n, ‖μ (x n)‖ = 1) (error : M131.UniformDiskError μ x)
    (admissible : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (lags : ∀ n, 1 ≤ i n ∧ i n < q n)
    (central : ∀ n, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ (m n))
    (comparison : ∀ n j, 1 ≤ j → j ≤ q n →
      ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) j‖)
    (small : Tendsto (fun n => ‖lagPoint c (x n) (q n) 0‖) atTop (𝓝 0))
    (deep : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) atTop atTop)
    (lower : ∀ᶠ n in atTop, w ≤ relativeWidth c Γ (x n) (q n) (m n) (q n))
    (near : Tendsto v atTop (𝓝 0))
    (radius : ∀ n, R n ≤ 1)
    (zeros : ∀ n, IsLagInverse c (lagPiece c Γ (x n) (q n) (m n) (i n)) (i n)
      (lagPoint c (x n) (q n) (i n)) (relativeTerminal (lagPoint c (x n) (q n) 0))
      (R n) (g n) ∧ ‖v n‖ ≤ θ * R n ∧ g n (v n) = 0) : False := by
  obtain ⟨L, hL, estimate⟩ := inverse_zero_marks_comparable hθ₀ hθ₁
  let c' : Exp.Parameter := ⟨c, boundary.1⟩
  have noHyper : ¬ Exp.Hyperbolic c' := not_hyperbolic_of_all_repelling regime.1.2.2.1
  apply no_interior_zero_at_comparable_lag width regime boundary hK hL hw hθ₀ hθ₁ marks unit error
    admissible lags central comparison _ small deep lower near zeros
  intro n
  exact estimate noHyper (lags n).1 (iterate_ne_zero boundary.1 (admissible n).1 (x n))
    (zeros n).1 (radius n) (zeros n).2.1 (zeros n).2.2

end YeChenExp

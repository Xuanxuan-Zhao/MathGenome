import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallRadius
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MUni
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import Mathlib.Analysis.Convex.Contractible
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open private lagComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem bounded_height_factor (M : ℝ) (hM : 0 < M) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ M → d ≤ B t := by
  let d := min 1 (1 / Real.cosh M)
  have hd : 0 < d := lt_min zero_lt_one (one_div_pos.mpr (Real.cosh_pos M))
  refine ⟨d, hd, min_le_left .., ?_⟩
  intro t ht htm
  by_cases hz : t = 0
  · simp [B, Specs.YeChenExp.CLossDef.B, hz, d]
  have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  have hcosh : Real.sinh t ≤ t * Real.cosh t := by
    obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope Real.sinh hp
      Real.continuous_sinh.continuousOn
      (fun s _ => (Real.hasDerivAt_sinh s).differentiableAt.differentiableWithinAt)
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at he
    rw [← (eq_div_iff hp.ne').mp he, mul_comm]
    apply mul_le_mul_of_nonneg_left _ ht
    exact Real.cosh_le_cosh.mpr (by simpa [abs_of_pos hs.1, abs_of_pos hp] using hs.2.le)
  have hsc : Real.sinh t ≤ t * Real.cosh M :=
    hcosh.trans (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by
      rwa [abs_of_nonneg ht, abs_of_pos hM])) ht)
  have hsin : 0 < Real.sinh t := Real.sinh_pos_iff.mpr hp
  change d ≤ if t = 0 then 1 else t / Real.sinh t
  rw [ite_eq_right hz]
  exact (min_le_right _ _).trans ((div_le_div_iff₀ (Real.cosh_pos M) hsin).2 (by simpa using hsc))

private theorem relative_length_tendsto
    {F : Filter ℕ} {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q : ℕ → ℕ} {m : ℕ}
    {M : ℝ} (hM : 0 < M)
    (hu₀ : Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal) F atTop)
    (hwidth : Tendsto (fun n => relativeWidth c Γ (x n) (q n) m (q n)) F (𝓝 0))
    (hbounded : ∀ᶠ n in F, 1 ≤ q n ∧ ∀ i : ℕ, 1 ≤ i → i < q n →
      lagHeight c Γ (x n) (q n) m i ≤ ENNReal.ofReal M) :
    Tendsto q F atTop := by
  obtain ⟨d, hd, hd₁, hfactor⟩ := bounded_height_factor M hM
  refine tendsto_atTop.2 fun k => ?_
  have hp : 0 < d ^ k := pow_pos hd k
  filter_upwards [hbounded, (tendsto_atTop.1 hu₀) (2 / d ^ k),
    hwidth.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hu hw
  by_contra! hk
  have hprod :
      d ^ k ≤ ∏ j ∈ Finset.Ico 1 (q n), B (lagHeight c Γ (x n) (q n) m j).toReal := by
    calc
      d ^ k ≤ d ^ (Finset.Ico 1 (q n)).card :=
        pow_le_pow_of_le_one hd.le hd₁ (by rw [Nat.card_Ico]; omega)
      _ = ∏ _j ∈ Finset.Ico 1 (q n), d := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hd.le) fun j hj => by
        obtain ⟨hj₁, hjq⟩ := Finset.mem_Ico.mp hj
        exact hfactor _ ENNReal.toReal_nonneg (by
          simpa [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (hn.2 j hj₁ hjq))
  have hu' : 2 ≤ (lagHeight c Γ (x n) (q n) m 0).toReal * d ^ k :=
    (div_le_iff₀ hp).mp hu
  have hge : 2 ≤ relativeWidth c Γ (x n) (q n) m (q n) :=
    hu'.trans (mul_le_mul_of_nonneg_left hprod ENNReal.toReal_nonneg)
  linarith

open private disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private deriv_eq_of_eqOn_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private b_le_orbit_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit

/-- An inverse on the logarithmic disk stays in the marked component if its
projection to the terminal plane stays in the central piece. -/
private theorem logarithmic_disk_le_deriv
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hb : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hi : 1 ≤ i) (hiq : i ≤ q) {A : ℝ} (hA : 0 < A)
    (hproject : ∀ w ∈ disk (lagPoint c x q 1) A,
      f c w ∈ centralPiece c Γ m ∧ ‖f c w‖ < (b c i).toReal)
    {χ ψ : ℂ → ℂ} (hchart : IsLagRiemannPair c Γ x q m i χ ψ) :
    A ≤ ‖deriv (relativeLagMap c x q i χ) 0‖ := by
  let w := lagPoint c x q 1
  let y := lagPoint c x q i
  let D := disk w A
  let V := lagPiece c Γ x q m i
  let P := (f c)^[i - 1]
  have hw : w ∈ D := Metric.mem_ball_self hA
  have hdomain : IsDomain D := ⟨⟨w, hw⟩, Metric.isOpen_ball, (convex_ball w A).isPreconnected⟩
  have : ContractibleSpace D := (convex_ball w A).contractibleSpace ⟨w, hw⟩
  have hmiss : ∀ j < i - 1, a c j ∉ D := by
    intro j hj hz
    have hlow : (b c i).toReal ≤ ‖a c (j + 1)‖ := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (b_le_orbit_norm c (j := j + 1) (n := i) (by omega) (by omega))
    have hstep : f c (a c j) = a c (j + 1) := by
      change f c ((f c)^[j] 0) = (f c)^[j + 1] 0
      rw [iterate_succ_apply']
    exact (not_lt_of_ge hlow) (hstep ▸ (hproject _ hz).2)
  have hmark : P y = w := iterate_lagPoint c x hi hiq
  obtain ⟨g, hg, -⟩ := MarkedLog.exists_markedInverseBranch hb.1 hdomain
    (inferInstance : SimplyConnectedSpace D) hmiss hw hmark
  have hmaps : MapsTo g D V := by
    have hsub : g '' D ⊆ (puzzleBoundaryAt c Γ (m + i))ᶜ := by
      rintro z ⟨v, hv, rfl⟩
      have hv' : f c v ∉ puzzleBoundaryAt c Γ m :=
        connectedComponentIn_subset _ _ (hproject v hv).1
      change (f c)^[m + i] (g v) ∉ Γ
      change (f c)^[m] (f c v) ∉ Γ at hv'
      have hright : (f c)^[i - 1] (g v) = v := hg.2.2.2 hv
      rw [show m + i = (m + 1) + (i - 1) by omega,
        iterate_add_apply, hright, iterate_succ_apply]
      exact hv'
    have hy : y ∈ g '' D := ⟨w, hw, hg.2.1⟩
    have hconn : IsPreconnected (g '' D) :=
      hdomain.2.2.image g (fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt)
    exact fun _ hz => hconn.subset_connectedComponentIn hy hsub (mem_image_of_mem _ hz)
  have hyV : y ∈ V := mem_connectedComponentIn (hadm i hiq)
  obtain ⟨hV, hcompV⟩ := lagComponent hb hadm hiq hyV
  let τ : ℂ → ℂ := fun z => w + (A : ℂ) * z
  have hτ (z : ℂ) : HasDerivAt τ (A : ℂ) z := by
    simpa [τ] using ((hasDerivAt_id z).const_mul (A : ℂ)).const_add w
  have hτ₀ : τ 0 = w := by simp [τ]
  have hτmap : MapsTo τ unitDisk D := by
    intro z hz
    change dist z 0 < 1 at hz
    change dist (τ z) w < A
    rw [dist_zero_right] at hz
    rw [dist_eq_norm, show τ z - w = (A : ℂ) * z by simp [τ], norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    simpa using mul_lt_mul_of_pos_left hz hA
  have hτg : (g ∘ τ) 0 = y := by simpa [hτ₀] using hg.2.1
  have hU : IsRiemannComponent unitDisk 0 := isRiemannComponent_of_domain Metric.isOpen_ball disk_simplyConnected
    (show unitDisk ≠ (univ : Set ℂ) by
      intro he
      have h : (1 : ℂ) ∈ unitDisk := he ▸ (by simp : (1 : ℂ) ∈ (univ : Set ℂ))
      simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] at h)
    zero_mem_unitDisk
  have hcompU := disk_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn
    zero_mem_unitDisk
  have hm : MapsTo (g ∘ τ) unitDisk V := hmaps.comp hτmap
  have hhol : HolomorphicOn unitDisk (g ∘ τ) :=
    ⟨Metric.isOpen_ball, fun z hz => (hg.2.2.1.1.2 _ (hτmap hz)).comp z (hτ z).differentiableAt⟩
  have hgBound := conformalRadius_comp_le (f := g ∘ τ) hU
    (hτg.symm ▸ hV)
    (hcompU.symm ▸ hhol)
    (by rw [hcompU, hτg, hcompV]; exact hm)
  rw [hτg, conformalRadius_unitDisk zero_mem_unitDisk, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_one] at hgBound
  have hgd := hg.2.2.1.1.2 w hw
  have hgτDeriv : deriv (g ∘ τ) 0 = deriv g w * (A : ℂ) := by
    apply HasDerivAt.deriv
    have hgAt : HasDerivAt g (deriv g w) (τ 0) := by
      rw [hτ₀]
      exact hgd.hasDerivAt
    exact hgAt.comp 0 (hτ 0)
  have hPd : Differentiable ℂ P := (f_differentiable c).iterate _
  have hpg : deriv P y * deriv g w = 1 := by
    have hh := deriv_eq_of_eqOn_open Metric.isOpen_ball hw hg.2.2.2
    change deriv (P ∘ g) w = deriv id w at hh
    rwa [deriv_comp w (hPd _) hgd, hg.2.1, deriv_id] at hh
  have hprod : ‖deriv P y‖ * ‖deriv g w‖ = 1 := by
    rw [← norm_mul, hpg, norm_one]
  have hχd := hchart.1.1.2 0 zero_mem_unitDisk
  have hχ₀ : χ 0 = y := hchart.2
  have hRad : conformalRadius V y = ‖deriv χ 0‖ :=
    conformalRadius_eq_norm_deriv hV (hcompV.symm ▸ hchart.1) hχ₀
  have hL : ‖deriv (relativeLagMap c x q i χ) 0‖ = ‖deriv P y‖ * ‖deriv χ 0‖ := by
    change ‖deriv (fun z => (P ∘ χ) z - w) 0‖ = _
    rw [deriv_sub_const, deriv_comp 0 (hPd _) hχd, hχ₀, norm_mul]
  change ‖deriv (g ∘ τ) 0‖ ≤ conformalRadius V y at hgBound
  rw [hgτDeriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, hRad] at hgBound
  rw [hL]
  calc
    A = ‖deriv P y‖ * (‖deriv g w‖ * A) := by rw [← mul_assoc, hprod, one_mul]
    _ ≤ ‖deriv P y‖ * ‖deriv χ 0‖ := mul_le_mul_of_nonneg_left hgBound (norm_nonneg _)

private theorem radius_antitone_for_recurrent_orbit {c : ℂ} {Γ : Set ℂ}
    (hb : PuzzleBoundary c Γ) (hr : Recurs c) :
    Antitone (centralRadius c Γ) := by
  have hd (n : ℕ) : PuzzlePieceDefined c Γ n 0 := recurs_centralOrbitAvoids hb hr n
  have hzero (n : ℕ) : 0 ∈ centralPiece c Γ n := mem_connectedComponentIn (hd n)
  have hR (n : ℕ) : IsRiemannComponent (centralPiece c Γ n) 0 := by
    obtain ⟨ho, hs, hp⟩ := puzzlePiece_domain hb (hd n)
    exact isRiemannComponent_of_domain ho.2.1 hs hp (hzero n)
  intro a b hab
  have hsub : centralPiece c Γ b ⊆ centralPiece c Γ a :=
    puzzlePiece_nested hb hab ⟨0, hzero b, hzero a⟩
  change Specs.YeChenExp.Geometry.conformalRadius (centralPiece c Γ b) 0 ≤
    Specs.YeChenExp.Geometry.conformalRadius (centralPiece c Γ a) 0
  simpa only [id_eq, deriv_id, norm_one, one_mul] using
    (conformalRadius_comp_le (f := id) (hR b) (hR a)
      ⟨(hR b).1.connectedComponentIn, fun _ _ => differentiableAt_id⟩
      (connectedComponentIn_mono 0 hsub))

/-- Prescribed chart constants give length divergence and an explicit upper
radius bound, including at the source lag. -/
private theorem small_width_radius_upper
    {c : ℂ} {Γ : Set ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {m : ℕ} {x : ℕ → ℂ} {q : ℕ → ℕ} {ζ : ℂ}
    {a b₀ M R S d Z : ℝ}
    (hrec : Recurs c) (hb : PuzzleBoundary c Γ) (hr : Scales.IsScale U r)
    (hqpos : ∀ᶠ n in Limits.freeFilter U, 1 ≤ q n)
    (hy₀ : Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ))
      (Limits.freeFilter U) (𝓝 ζ))
    (hZ : ‖ζ‖ ≤ Z) (hb₀ : 0 < b₀) (hM : 0 < M)
    (htall : Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal)
      (Limits.freeFilter U) atTop)
    (hchart : MSmallCharts.SmallRelativeChartEstimates c Γ U m x q a b₀ M R S d)
    (hvanish : Tendsto (fun n => relativeWidth c Γ (x n) (q n) m (q n))
      (Limits.freeFilter U) (𝓝 0)) :
    Tendsto q (Limits.freeFilter U) atTop ∧
    ∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i ≤ q n →
      relativeWidth c Γ (x n) (q n) m i ≤ 1 →
      centralRadius c Γ (m + i) ≤ ((max 0 Z + 1) * Real.exp 5 / b₀) * r n := by
  obtain ⟨hrpos, hrzero⟩ := hr
  obtain ⟨hcharts', herr⟩ := hchart
  have hq : Tendsto q (Limits.freeFilter U) atTop := by
    apply relative_length_tendsto hM htall hvanish
    filter_upwards [hqpos, hcharts'] with n hn hc
    exact ⟨hn, fun i hi hiq => (hc.2.2.1 i hi hiq).2.2⟩
  obtain ⟨k, hk, _, hfactor⟩ := bounded_height_factor M hM
  let A : ℝ := 5
  let K : ℝ := (max 0 Z + 1) * Real.exp A
  let y₀ := fun n => lagPoint c (x n) (q n) 0
  have hgap : ‖ζ‖ < max 0 Z + 1 :=
    (hZ.trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hnorm : ∀ᶠ n in Limits.freeFilter U, ‖y₀ n‖ ≤ (max 0 Z + 1) * r n := by
    filter_upwards [hy₀.norm.eventually (gt_mem_nhds hgap)]
      with n hn
    change ‖y₀ n / (r n : ℂ)‖ < max 0 Z + 1 at hn
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos n)] at hn
    exact ((div_lt_iff₀ (hrpos n)).1 hn).le
  have hdefined : PuzzlePieceDefined c Γ m 0 := recurs_centralOrbitAvoids hb hrec m
  have hopen := (puzzlePiece_domain hb hdefined).1.2.1
  have hmzero : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hdefined
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmzero)
  have hsmall : ∀ᶠ n in Limits.freeFilter U, K * r n < ρ := by
    have ht : Tendsto (fun n => K * r n) (Limits.freeFilter U) (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul hrzero
    exact ht.eventually (gt_mem_nhds (by simpa using hρ))
  have hanti := radius_antitone_for_recurrent_orbit hb hrec
  refine ⟨hq, ?_⟩
  filter_upwards [(tendsto_atTop.1 hq) 2, hcharts', herr 1 zero_lt_one,
    hnorm, hsmall, hvanish.eventually (gt_mem_nhds hk)] with n hqn hcn hen hyn hsn hwn
  have hbsmall (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q n)
      (hWi : relativeWidth c Γ (x n) (q n) m i ≤ 1) : (b c i).toReal ≤ K * r n := by
    by_contra! hbi
    let V := lagPiece c Γ (x n) (q n) m i
    let y := lagPoint c (x n) (q n) i
    have hVmem : y ∈ V := mem_connectedComponentIn (hcn.2.1 i hiq)
    obtain ⟨hV, heqV⟩ := lagComponent hb hcn.2.1 hiq hVmem
    let χ := (normalizedRiemannPair V y).1
    let ψ := (normalizedRiemannPair V y).2
    have hχ : IsLagRiemannPair c Γ (x n) (q n) m i χ ψ := by
      obtain ⟨_, hp, hp₀, _⟩ := normalized_riemann_pair hV
      exact ⟨heqV ▸ hp, hp₀⟩
    have hwidth := hen i hi hiq χ ψ hχ
    have hderiv :
        ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ ≤ 4 := by
      have hh := (abs_le.mp hwidth).2
      change relativeWidth c Γ (x n) (q n) m i ≤ 1 at hWi
      change ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 -
        relativeWidth c Γ (x n) (q n) m i ≤ _ at hh
      rw [one_mul] at hh
      have hhalf := (sub_le_iff_le_add.mp hh).trans (add_le_add hWi hWi)
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hhalf |>.trans (by norm_num)
    have hform (w : ℂ) : f c w =
        y₀ n * Complex.exp (w - lagPoint c (x n) (q n) 1) := by
      have he : f c (lagPoint c (x n) (q n) 1) = y₀ n := by
        change f c ((f c)^[q n - 1] (x n)) = (f c)^[q n - 0] (x n)
        conv_rhs => rw [show q n - 0 = q n - 1 + 1 by omega, iterate_succ_apply']
      rw [← he]
      change c * Complex.exp w =
        (c * Complex.exp (lagPoint c (x n) (q n) 1)) * Complex.exp _
      rw [mul_assoc, ← Complex.exp_add, add_sub_cancel]
    have hproject (w : ℂ) (hw : w ∈ disk (lagPoint c (x n) (q n) 1) A) :
        f c w ∈ centralPiece c Γ m ∧ ‖f c w‖ < (b c i).toReal := by
      have hv : ‖w - lagPoint c (x n) (q n) 1‖ < A := by
        simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
      have hmag : ‖f c w‖ ≤ K * r n := by
        rw [hform, norm_mul, Complex.norm_exp]
        calc
          _ ≤ ((max 0 Z + 1) * r n) * Real.exp A :=
            mul_le_mul hyn (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hv.le))
              (Real.exp_pos _).le (mul_nonneg (by positivity) (hrpos n).le)
          _ = _ := by unfold K; ring
      exact ⟨hball (by simpa [dist_zero_right] using hmag.trans_lt hsn), hmag.trans_lt hbi⟩
    have hA : 0 < A := by norm_num [A]
    have hbound := logarithmic_disk_le_deriv hb hcn.2.1 hi hiq hA hproject hχ
    linarith [show A = 5 from rfl]
  have hradius (i : ℕ) (hi : 1 ≤ i) (hiq : i < q n)
      (hWi : relativeWidth c Γ (x n) (q n) m i ≤ 1) :
      centralRadius c Γ (m + i) ≤ K / b₀ * r n := by
    have H : b₀ * centralRadius c Γ (m + i) ≤ (b c i).toReal :=
      (hcn.2.2.1 i hi hiq).2.1
    calc
      centralRadius c Γ (m + i) ≤ (K * r n) / b₀ :=
        (le_div_iff₀ hb₀).mpr (by rw [mul_comm]; exact H.trans (hbsmall i hi hiq.le hWi))
      _ = K / b₀ * r n := by ring
  intro i hi hiq hWi
  by_cases hlt : i < q n
  · exact hradius i hi hlt hWi
  have he : i = q n := le_antisymm hiq (Nat.le_of_not_gt hlt)
  let j := q n - 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjq : j < q n := by dsimp [j]; omega
  have hfac : k ≤ B (lagHeight c Γ (x n) (q n) m j).toReal := by
    apply hfactor _ ENNReal.toReal_nonneg
    have hheight : lagHeight c Γ (x n) (q n) m j ≤ ENNReal.ofReal M :=
      (hcn.2.2.1 j hj hjq).2.2
    simpa [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hheight
  let W := relativeWidth c Γ (x n) (q n) m
  have hwstep : W (q n) = W j * B (lagHeight c Γ (x n) (q n) m j).toReal := by
    have heq : q n = j + 1 := by dsimp [j]; omega
    conv_lhs => rw [heq]
    change (lagHeight c Γ (x n) (q n) m 0).toReal *
        (∏ l ∈ Finset.Ico 1 (j + 1), B (lagHeight c Γ (x n) (q n) m l).toReal) =
      ((lagHeight c Γ (x n) (q n) m 0).toReal *
        ∏ l ∈ Finset.Ico 1 j, B (lagHeight c Γ (x n) (q n) m l).toReal) *
        B (lagHeight c Γ (x n) (q n) m j).toReal
    rw [Finset.prod_Ico_succ_top hj, mul_assoc]
  have hwj : W j ≤ 1 := by
    by_contra! hlt
    have hle : k ≤ W (q n) := calc
      k ≤ W j * k := by simpa using mul_le_mul_of_nonneg_right hlt.le hk.le
      _ ≤ W (q n) := hwstep ▸ mul_le_mul_of_nonneg_left hfac (zero_le_one.trans hlt.le)
    exact (not_le_of_gt hwn) hle
  exact (hanti (by omega : m + j ≤ m + i)).trans (hradius j hj hjq hwj)

open private next_record return_minimum return_toReal_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MUni

private theorem central_radius_ge_disk {c : ℂ} {Γ : Set ℂ} {p : ℕ} {R : ℝ}
    (hb : PuzzleBoundary c Γ) (hR : 0 < R)
    (hmap : MapsTo ((f c)^[p]) (disk 0 R) Γᶜ) :
    R ≤ centralRadius c Γ p := by
  have hzero : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have hd : PuzzlePieceDefined c Γ p 0 := hmap hzero
  have hsub : disk 0 R ⊆ centralPiece c Γ p :=
    (convex_ball (0 : ℂ) R).isPreconnected.subset_connectedComponentIn hzero hmap
  obtain ⟨ho, hs, hp⟩ := puzzlePiece_domain hb hd
  have hVzero : (0 : ℂ) ∈ centralPiece c Γ p := hsub hzero
  have hbound := (conformalRadius_boundary_bounds ho.2.1 hs hp hVzero).1
  obtain ⟨z, hz, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hVzero hp
  apply le_trans ((Metric.le_infDist ⟨z, hz⟩).2 ?_) hbound
  intro w hw
  have hfront : frontier (centralPiece c Γ p) ⊆ (centralPiece c Γ p)ᶜ := by
    have hopen : IsOpen (centralPiece c Γ p) := ho.2.1
    rw [frontier, hopen.interior_eq]
    exact sdiff_subset_compl _ _
  have hn : w ∉ disk 0 R := fun hw' => hfront hw (hsub hw')
  change ¬ dist w 0 < R at hn
  simpa only [dist_comm] using not_lt.mp hn

private theorem eventually_radius_ge_closest_return {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    (hreg : MRegime.MRegime c μ) (hb : PuzzleBoundary c Γ)
    {C κ : ℝ} (hκ : 0 < κ)
    (hadj : ∀ n : ℕ, 2 ≤ n → (b c (n - 1)).toReal ≤ C * (b c n).toReal)
    (hdisp : ∀ p : ℕ, 1 ≤ p → ∀ j : ℕ, j < p →
      ∀ z ∈ disk 0 (κ * (b c p).toReal), ‖(f c)^[j] z - a c j‖ ≤ Real.log 2) :
    ∀ᶠ N in atTop, κ / max 1 C * (b c N).toReal ≤ centralRadius c Γ N := by
  have hd : PuzzlePieceDefined c Γ 0 0 := recurs_centralOrbitAvoids hb hreg.2 0
  have hVzero : (0 : ℂ) ∈ centralPiece c Γ 0 := mem_connectedComponentIn hd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((puzzlePiece_domain hb hd).1.2.1.mem_nhds hVzero)
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  have hsmall : ∀ᶠ N in atTop, b c N < ENNReal.ofReal (ε / 2) :=
    hreg.2.eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity))
  have hanti := radius_antitone_for_recurrent_orbit hb hreg.2
  filter_upwards [eventually_ge_atTop 1, hsmall] with N hN hNs
  obtain ⟨p, hNp, hp, hratio⟩ := next_record hb.1 hreg.2 hadj hN
  have hp1 : 1 ≤ p := hp.1
  have hap : (b c p).toReal = ‖a c p‖ := by
    obtain ⟨j, hj1, hjp, hj⟩ := return_minimum c hp1
    have he : j = p := by
      by_contra hne
      have hle := b_le_orbit_norm c hj1 (show j ≤ p - 1 by omega)
      have hself := b_le_orbit_norm c hp1 le_rfl
      exact hp.2.not_ge (hle.trans (by rw [← hj]; exact hself))
    subst j
    rw [hj, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hps : ‖a c p‖ < ε / 2 := by
    have h := (b_antitone c hNp).trans_lt hNs
    have ht := ENNReal.toReal_lt_toReal (b_finite c hp1).ne ENNReal.ofReal_ne_top |>.mpr h
    simpa [hap, ENNReal.toReal_ofReal (show 0 ≤ ε / 2 by positivity)] using ht
  have hmap : MapsTo ((f c)^[p]) (disk 0 (κ * (b c p).toReal)) Γᶜ := by
    intro z hz
    have hd := hdisp p hp1 (p - 1) (by omega) z hz
    have hs : (f c)^[p] z =
        a c p * Complex.exp ((f c)^[p - 1] z - a c (p - 1)) := by
      have he : p - 1 + 1 = p := by omega
      have hstep (w : ℂ) : (f c)^[p] w = f c ((f c)^[p - 1] w) := by
        conv_lhs => rw [← he, iterate_succ_apply']
      rw [hstep z, show a c p = (f c)^[p] 0 from rfl, hstep 0]
      change c * Complex.exp _ = (c * Complex.exp ((f c)^[p - 1] 0)) *
        Complex.exp (((f c)^[p - 1] z) - (f c)^[p - 1] 0)
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      abel
    have hnorm : ‖(f c)^[p] z‖ ≤ ‖a c p‖ * 2 := by
      rw [hs, norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hd)
    apply connectedComponentIn_subset _ _ (hball _)
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  calc
    κ / max 1 C * (b c N).toReal = κ * ((b c N).toReal / max 1 C) := by ring
    _ ≤ κ * (b c p).toReal := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hratio)) hκ.le
    _ ≤ centralRadius c Γ p :=
      central_radius_ge_disk hb (mul_pos hκ (return_toReal_pos hb.1 hp1)) hmap
    _ ≤ centralRadius c Γ N := hanti hNp

private theorem closest_return_fixed_offset {c : ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hadj : ∀ n : ℕ, 2 ≤ n → (b c (n - 1)).toReal ≤ C * (b c n).toReal)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (b c N).toReal ≤ C ^ m * (b c (N + m)).toReal := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hadj (N + m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    calc
      (b c N).toReal ≤ C ^ m * (b c (N + m)).toReal := ih
      _ ≤ C ^ m * (C * (b c (N + m + 1)).toReal) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hC _)
      _ = _ := by rw [pow_succ, mul_assoc, Nat.add_assoc]

theorem small_width_radius_uniform : MSmallRadius.small_width_radius_uniform_type := by
  intro c μ Γ m c₁ c₂ Z hreg hb hc₁ hc₂
  obtain ⟨a, b₀, M, R, S, d, _, hb₀, hM, _, _, _, _, hcharts⟩ :=
    small_relative_charts_uniform c μ Γ m c₁ c₂ Z hreg hb hc₁ hc₂
  obtain ⟨C, hC, hadj⟩ := adjacent_return_bound c μ hreg
  obtain ⟨κ, _, hκ, _, hU⟩ := return_univalence c μ hreg
  have hcomp := eventually_radius_ge_closest_return hreg hb hκ hadj
    (fun p hp => (hU p hp).1)
  let k := κ / max 1 C
  have hk : 0 < k := div_pos hκ (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcomp
  refine ⟨k * c₂ / C ^ m, (max 0 Z + 1) * Real.exp 5 / b₀, by positivity, by positivity, ?_⟩
  intro U r x q ζ hr hζne hZ hqpos hy₀ hinter heff hvanish
  obtain ⟨htall, hestimates⟩ := hcharts U r x q ζ hr hζne hZ hqpos hy₀ hinter heff
  obtain ⟨hq, hupper⟩ :=
    small_width_radius_upper hreg.2 hb hr hqpos hy₀ hZ hb₀ hM htall hestimates hvanish
  refine ⟨hq, ?_⟩
  filter_upwards [hqpos, (tendsto_atTop.1 hq) N₀, heff, hupper] with n hqn hNn hbq hu
  intro i hi hiq hWi
  refine ⟨?_, hu i hi hiq hWi⟩
  have hbqr : c₂ * r n ≤ (b c (q n)).toReal := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg hc₂.le (hr.1 n).le)] using
      ENNReal.toReal_mono ((b_finite c hqn).ne) hbq
  have hoff := hbqr.trans (closest_return_fixed_offset hC.le hadj hqn m)
  have hle : c₂ * r n / C ^ m ≤ (b c (m + q n)).toReal :=
    (div_le_iff₀ (pow_pos hC _)).mpr
      (by simpa only [Nat.add_comm, mul_comm] using hoff)
  calc
    k * c₂ / C ^ m * r n = k * (c₂ * r n / C ^ m) := by ring
    _ ≤ k * (b c (m + q n)).toReal := mul_le_mul_of_nonneg_left hle hk.le
    _ ≤ centralRadius c Γ (m + q n) := hN₀ _ (by omega)
    _ ≤ centralRadius c Γ (m + i) :=
      radius_antitone_for_recurrent_orbit hb hreg.2 (Nat.add_le_add_left hiq m)

theorem small_width_radius : MSmallRadius.small_width_radius_type := by
  intro c μ Γ U r m x q ζ hh
  obtain ⟨⟨hreg, hb, hr, hζne, hqpos, hy₀, ⟨c₁, hc₁, hinter⟩, c₂, hc₂, heff⟩,
    hvanish⟩ := hh
  obtain ⟨a, b, ha, hb', h⟩ :=
    small_width_radius_uniform c μ Γ m c₁ c₂ ‖ζ‖ hreg hb hc₁ hc₂
  obtain ⟨hq, hcompare⟩ := h U r x q ζ hr hζne le_rfl hqpos hy₀ hinter heff hvanish
  exact ⟨hq, a, b, ha, hb', hcompare⟩

end YeChenExp

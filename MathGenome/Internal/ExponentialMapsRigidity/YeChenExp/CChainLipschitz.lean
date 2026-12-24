import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainLipschitz
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set Filter D12Complex
open scoped NNReal Topology

namespace YeChenExp

open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem disk_zero : (0 : ℂ) ∈ unitDisk :=
  Metric.mem_ball_self zero_lt_one

private theorem disk_open : IsOpen unitDisk :=
  Metric.isOpen_ball

private theorem mem_disk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 :=
  by simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk, Metric.mem_ball]

private theorem chain_riemann {V : Set ℂ} (h : IsChainDomain V) :
    IsRiemannComponent V 0 :=
  isRiemannComponent_of_domain h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem chain_pair {U : ℝ → Set ℂ} {K : ℝ} (hK : IsChainDomain (U K)) :
    BiholomorphicPair unitDisk (U K) (chainInverseChart U K) (chainChart U K) := by
  have h := (normalized_riemann_pair (chain_riemann hK)).2.1
  rwa [hK.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hK.2.2.2] at h

private theorem chain_inverse_zero {U : ℝ → Set ℂ} {K : ℝ} (hK : IsChainDomain (U K)) :
    chainInverseChart U K 0 = 0 :=
  (normalized_riemann_pair (chain_riemann hK)).2.2.1

private theorem chain_transition_data {U : ℝ → Set ℂ} {K L : ℝ}
    (hK : IsChainDomain (U K)) (hL : IsChainDomain (U L)) (hsub : U L ⊆ U K) :
    HolomorphicOn unitDisk (chainTransition U K L) ∧
      MapsTo (chainTransition U K L) unitDisk unitDisk ∧
      InjOn (chainTransition U K L) unitDisk ∧ chainTransition U K L 0 = 0 := by
  obtain ⟨_, hφ, _, mφ, _, rφ⟩ := chain_pair hK
  obtain ⟨hψ, _, mψ, _, lψ, _⟩ := chain_pair hL
  have m : MapsTo (chainInverseChart U L) unitDisk (U K) := mψ.mono_right hsub
  exact ⟨⟨disk_open, fun z hz => (hφ.2 _ (m hz)).comp z (hψ.2 _ hz)⟩,
    mφ.comp m, (rφ.injOn.comp lψ.injOn m),
    by change chainChart U K (chainInverseChart U L 0) = 0
       rw [chain_inverse_zero hL, chainChart_zero]⟩

private theorem chain_transition_deriv {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K L : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hL : L ∈ Icc 0 (chainEndTime Ω)) :
    deriv (chainTransition U K L) 0 = (↑(Real.exp (-(L - K))) : ℂ) := by
  have h₀ : 0 < chainInitialRadius Ω := conformalRadius_pos (chain_riemann (hΩ.2 0))
  have hd (t : ℝ) (ht : t ∈ Icc 0 (chainEndTime Ω)) :
      deriv (chainInverseChart U t) 0 = (↑(chainInitialRadius Ω * Real.exp (-t)) : ℂ) := by
    obtain ⟨_, _, _, r, hr, hderiv⟩ := normalized_riemann_pair (chain_riemann (hU.2.1 t ht).1)
    change deriv (chainInverseChart U t) 0 = (r : ℂ) at hderiv
    have hrad := (hU.2.1 t ht).2
    change ‖deriv (chainInverseChart U t) 0‖ = _ at hrad
    rw [hderiv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hrad
    rw [hderiv, hrad]
  have pK := chain_pair (hU.2.1 K hK).1
  have pL := chain_pair (hU.2.1 L hL).1
  have hprod := pair_deriv_mul pK disk_zero
  rw [chain_inverse_zero (hU.2.1 K hK).1, hd K hK] at hprod
  have hreal : (↑(chainInitialRadius Ω * Real.exp (-L)) : ℂ) =
      ↑(chainInitialRadius Ω * Real.exp (-K)) * ↑(Real.exp (-(L - K))) := by
    rw [← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hdiff : DifferentiableAt ℂ (chainChart U K) (chainInverseChart U L 0) := by
    rw [chain_inverse_zero (hU.2.1 L hL).1]
    exact pK.2.1.2 0 (hU.2.1 K hK).1.2.2.2
  change deriv (chainChart U K ∘ chainInverseChart U L) 0 = _
  rw [deriv_comp 0 hdiff (pL.1.2 0 disk_zero), chain_inverse_zero (hU.2.1 L hL).1, hd L hL,
    hreal, ← mul_assoc, hprod, one_mul]

private theorem disk_schwarz {f : ℂ → ℂ} (hf : HolomorphicOn unitDisk f)
    (hm : MapsTo f unitDisk unitDisk) (h0 : f 0 = 0) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖f z‖ ≤ ‖z‖ := by
  have hm' : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [h0]
    exact hm.mono_right Metric.ball_subset_closedBall
  simpa [h0] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun w hw => (hf.2 w hw).differentiableWithinAt) hm' hz

private theorem halfPlane_bound {Q : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hQ : HolomorphicOn unitDisk Q) (h0 : Q 0 = (a : ℂ))
    (hr : ∀ z ∈ unitDisk, 0 ≤ (Q z).re) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖Q z‖ ≤ a * (1 + ‖z‖) / (1 - ‖z‖) := by
  let f (w : ℂ) := (Q w - (a : ℂ)) / (Q w + (a : ℂ))
  have hn (w : ℂ) (hw : w ∈ unitDisk) : Q w + (a : ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
    linarith [hr w hw]
  have hnorm (w : ℂ) (hw : w ∈ unitDisk) : ‖Q w - (a : ℂ)‖ ≤ ‖Q w + (a : ℂ)‖ := by
    have he : ‖Q w - (a : ℂ)‖ ^ 2 ≤ ‖Q w + (a : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero]
      nlinarith [mul_nonneg ha.le (hr w hw)]
    nlinarith [norm_nonneg (Q w - (a : ℂ)), norm_nonneg (Q w + (a : ℂ))]
  have hhol : HolomorphicOn unitDisk f :=
    ⟨disk_open, fun w hw => ((hQ.2 w hw).sub_const _).div ((hQ.2 w hw).add_const _) (hn w hw)⟩
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hmap : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    intro w hw
    rw [hf0, Metric.mem_closedBall, dist_zero_right]
    change ‖(Q w - (a : ℂ)) / (Q w + (a : ℂ))‖ ≤ 1
    rw [norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (hn w hw)), one_mul]
    exact hnorm w hw
  have hsch : ‖f z‖ ≤ ‖z‖ := by
    simpa [hf0] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (fun w hw => (hhol.2 w hw).differentiableWithinAt) hmap hz
  change ‖(Q z - (a : ℂ)) / (Q z + (a : ℂ))‖ ≤ ‖z‖ at hsch
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn z hz))] at hsch
  have hplus : ‖Q z + (a : ℂ)‖ ≤ ‖Q z‖ + a := by
    simpa [Real.norm_eq_abs, abs_of_pos ha] using norm_add_le (Q z) (a : ℂ)
  have hminus : ‖Q z‖ ≤ ‖Q z - (a : ℂ)‖ + a := by
    simpa [Real.norm_eq_abs, abs_of_pos ha] using norm_add_le (Q z - (a : ℂ)) (a : ℂ)
  have hl := hsch.trans (mul_le_mul_of_nonneg_left hplus (norm_nonneg z))
  apply (le_div_iff₀ (sub_pos.mpr (mem_disk.mp hz))).mpr
  linarith

theorem chainTransition_log : Specs.YeChenExp.CChainLipschitz.chainTransition_log_type := by
  intro n Ω U hΩ hU K hK L hL hKL
  let f := chainTransition U K L
  obtain ⟨hf, hm, hi, hzero⟩ :=
    chain_transition_data (hU.2.1 K hK).1 (hU.2.1 L hL).1 (hU.1 hK hL hKL)
  have hder := chain_transition_deriv hΩ hU hK hL
  have hs (z : ℂ) : z * dslope f 0 z = f z := by
    simpa using sub_smul_dslope_of_zero hzero z
  rcases hKL.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => 0, ⟨disk_open, fun _ _ => differentiableAt_const _⟩, by simp, ?_⟩
    intro z hz
    have he : dslope f 0 z = 1 := by
      rcases eq_or_ne z 0 with rfl | hne
      · rw [dslope_same]
        simpa [f] using hder
      · obtain ⟨_, _, mp, _, lp, _⟩ := chain_pair (hU.2.1 K hK).1
        have hid : f z = z := lp hz
        apply mul_left_cancel₀ hne
        rw [hs, hid, mul_one]
    change Complex.exp (- (0 : ℂ)) = dslope f 0 z ∧ _ ∧ _
    simp [he]
  · have hd : DifferentiableOn ℂ (dslope f 0) unitDisk :=
      (Complex.differentiableOn_dslope (disk_open.mem_nhds disk_zero)).mpr
        (fun w hw => (hf.2 w hw).differentiableWithinAt)
    have hhol : HolomorphicOn unitDisk (dslope f 0) :=
      ⟨disk_open, fun w hw => (hd w hw).differentiableAt (disk_open.mem_nhds hw)⟩
    have hn (z : ℂ) (hz : z ∈ unitDisk) : dslope f 0 z ≠ 0 := by
      rcases eq_or_ne z 0 with rfl | hne
      · rw [dslope_same, show deriv f 0 = _ from hder]
        exact_mod_cast (Real.exp_pos (-(L - K))).ne'
      · intro he
        have hz0 : f z = f 0 := by rw [← hs z, he, mul_zero, show f 0 = 0 from hzero]
        exact hne (hi hz disk_zero hz0)
    have hdom : IsDomain unitDisk :=
      ⟨⟨0, disk_zero⟩, disk_open, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    let : ContractibleSpace unitDisk :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, disk_zero⟩
    obtain ⟨G, hG, hGexp⟩ := exists_holomorphicLog unitDisk hdom inferInstance _ hhol hn
    let Q (z : ℂ) := (↑(L - K) : ℂ) - (G z - G 0)
    have hQ : HolomorphicOn unitDisk Q :=
      ⟨disk_open, fun z hz => ((hG.2 z hz).sub_const _).const_sub _⟩
    have hQ0 : Q 0 = (↑(L - K) : ℂ) := by simp [Q]
    have hexp (z : ℂ) (hz : z ∈ unitDisk) : Complex.exp (-Q z) = dslope f 0 z := by
      have hG0 := hGexp 0 disk_zero
      rw [dslope_same, show deriv f 0 = _ from hder, Complex.ofReal_exp] at hG0
      rw [show -Q z = (G z - G 0) + (↑(-(L - K)) : ℂ) by dsimp [Q]; push_cast; ring,
        Complex.exp_add, Complex.exp_sub, ← hG0, div_mul_cancel₀ _ (Complex.exp_ne_zero _),
        hGexp z hz]
    have hr (z : ℂ) (hz : z ∈ unitDisk) : 0 ≤ (Q z).re := by
      have hm' : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
        rw [show f 0 = 0 from hzero]
        exact hm.mono_right Metric.ball_subset_closedBall
      have hnorm : ‖dslope f 0 z‖ ≤ 1 := by
        simpa using Complex.norm_dslope_le_div_of_mapsTo_ball
          (fun w hw => (hf.2 w hw).differentiableWithinAt) hm' hz
      rw [← hexp z hz, Complex.norm_exp, Complex.neg_re, ← Real.exp_zero,
        Real.exp_le_exp] at hnorm
      linarith
    exact ⟨Q, hQ, hQ0, fun z hz => ⟨hexp z hz, hr z hz,
      halfPlane_bound (sub_pos.mpr hlt) hQ hQ0 hr hz⟩⟩

private theorem exp_neg_sub_one_bound {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w) - 1‖ ≤ 2 * ‖w‖ := by
  by_cases h : ‖w‖ ≤ 1
  · simpa only [norm_neg] using Complex.norm_exp_sub_one_le (x := -w) (by simpa using h)
  · have hb : ‖Complex.exp (-w)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero, Real.exp_le_exp]
      exact neg_nonpos.mpr hw
    calc
      _ ≤ ‖Complex.exp (-w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖w‖ := by rw [norm_one]; linarith

private theorem compact_disk_radius {S : Set ℂ} (hc : IsCompact S) (hs : S ⊆ unitDisk) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ S ⊆ Metric.closedBall 0 r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, zero_lt_one, empty_subset _⟩
  · obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖z‖, norm_nonneg z, mem_disk.mp (hs hz), fun w hw => by
      simpa [Metric.mem_closedBall] using hmax hw⟩

theorem chainTransition_displacement :
    Specs.YeChenExp.CChainLipschitz.chainTransition_displacement_type := by
  intro n Ω U hΩ hU S hc hs
  obtain ⟨r, hr₀, hr₁, hrS⟩ := compact_disk_radius hc hs
  let A : ℝ := (1 + r) / (1 - r)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨⟨2 * A, by positivity⟩, fun K hK L hL hKL z hz => ?_⟩
  have hzD := hs hz
  have hzR : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hrS hz
  obtain ⟨Q, _, _, hQ⟩ := chainTransition_log hΩ hU K hK L hL hKL
  obtain ⟨he, hre, hn⟩ := hQ z hzD
  have hzero := (chain_transition_data (hU.2.1 K hK).1 (hU.2.1 L hL).1
    (hU.1 hK hL hKL)).2.2.2
  have hq : chainTransition U K L z = z * Complex.exp (-Q z) := by
    rw [he]
    simpa using (sub_smul_dslope_of_zero hzero z).symm
  have hfrac : (1 + ‖z‖) / (1 - ‖z‖) ≤ A :=
    div_le_div₀ (by positivity) (by linarith) (by positivity : 0 < 1 - r) (by linarith)
  have hB : ‖Q z‖ ≤ (L - K) * A := by
    rw [mul_div_assoc] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hKL))
  change ‖chainTransition U K L z - z‖ ≤ (2 * A) * (L - K)
  calc
    ‖chainTransition U K L z - z‖ = ‖z‖ * ‖Complex.exp (-Q z) - 1‖ := by
      rw [hq, ← norm_mul, mul_sub, mul_one]
    _ ≤ ‖Complex.exp (-Q z) - 1‖ := mul_le_of_le_one_left (norm_nonneg _) (mem_disk.mp hzD).le
    _ ≤ 2 * ‖Q z‖ := exp_neg_sub_one_bound hre
    _ ≤ (2 * A) * (L - K) := by linarith [mul_le_mul_of_nonneg_left hB zero_le_two]

private theorem closedDisk_subset_unit {r : ℝ} (hr : r < 1) :
    Metric.closedBall (0 : ℂ) r ⊆ unitDisk := by
  intro z hz
  exact mem_disk.mpr ((show ‖z‖ ≤ r by simpa [Metric.mem_closedBall] using hz).trans_lt hr)

private theorem spatial_lipschitz {f : ℂ → ℂ} {r δ M : ℝ}
    (hδ : 0 < δ) (hR : r + δ < 1) (hM : 0 ≤ M)
    (hf : HolomorphicOn unitDisk f)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) (r + δ), ‖f z‖ ≤ M) :
    LipschitzOnWith ⟨2 * M / δ, by positivity⟩ f (Metric.closedBall (0 : ℂ) r) := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.closedBall 0 (r + δ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hd x (hx : x ∈ Metric.closedBall (0 : ℂ) r) :
      ‖deriv f x‖ ≤ 2 * M / δ := by
    have hs : Metric.ball x δ ⊆ Metric.closedBall 0 (r + δ) := by
      intro y hy
      have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall] using hx
      have hyn : ‖y‖ < ‖x‖ + δ := norm_lt_of_mem_ball hy
      simpa [Metric.mem_closedBall] using (show ‖y‖ ≤ r + δ by linarith)
    have hm : MapsTo f (Metric.ball x δ) (Metric.closedBall (f x) (2 * M)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb y (hs hy), hb x (hsub hx)])
    exact Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun y hy => (hf.2 y (closedDisk_subset_unit hR (hs hy))).differentiableWithinAt) hm hδ
  refine (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x hx => hf.2 x (closedDisk_subset_unit (by linarith) hx)) ?_
  intro x hx
  exact_mod_cast hd x hx

private theorem time_lipschitz_of_ordered {J : ℝ} {f : ℝ → ℂ} {C : ℝ≥0}
    (h : ∀ K ∈ Icc 0 J, ∀ L ∈ Icc 0 J, K ≤ L → ‖f L - f K‖ ≤ (C : ℝ) * (L - K)) :
    LipschitzOnWith C f (Icc 0 J) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro K hK L hL
  rcases le_total K L with hk | hl
  · rw [dist_comm (f K), dist_eq_norm, dist_comm K, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk)]
    exact h K hK L hL hk
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact h L hL K hK hl

theorem chainInitialTransition_lipschitz :
    Specs.YeChenExp.CChainLipschitz.chainInitialTransition_lipschitz_type := by
  intro n Ω U hΩ hU S hc hs
  obtain ⟨r, _, hr₁, hrS⟩ := compact_disk_radius hc hs
  let δ : ℝ := (1 - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hR : r + δ < 1 := by dsimp [δ]; linarith
  obtain ⟨C, hC⟩ := chainTransition_displacement hΩ hU S hc hs
  let D : ℝ≥0 := ⟨2 * (1 : ℝ) / δ, by positivity⟩
  refine ⟨D * C, fun z hz => time_lipschitz_of_ordered ?_⟩
  intro K hK L hL hKL
  have h0 : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hK.1.trans hK.2⟩
  obtain ⟨hH, mH, _, _⟩ := chain_transition_data (hU.2.1 0 h0).1 (hU.2.1 K hK).1
    (hU.1 h0 hK hK.1)
  obtain ⟨hI, mI, _, hI0⟩ := chain_transition_data (hU.2.1 K hK).1 (hU.2.1 L hL).1
    (hU.1 hK hL hKL)
  have hsp : LipschitzOnWith D (chainInitialTransition U K) (Metric.closedBall 0 r) :=
    spatial_lipschitz hδ hR zero_le_one hH
      (fun w hw => (mem_disk.mp (mH (closedDisk_subset_unit hR hw))).le)
  have hIz : chainTransition U K L z ∈ Metric.closedBall (0 : ℂ) r := by
    have hnz : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hrS hz
    simpa [Metric.mem_closedBall] using (disk_schwarz hI mI hI0 (hs hz)).trans hnz
  have hcomp : chainInitialTransition U L z =
      chainInitialTransition U K (chainTransition U K L z) := by
    have hp := chain_pair (hU.2.1 K hK).1
    have hψL := chain_pair (hU.2.1 L hL).1
    have hm : chainInverseChart U L z ∈ U K := hU.1 hK hL hKL (hψL.2.2.1 (hs hz))
    change chainChart U 0 (chainInverseChart U L z) =
      chainChart U 0 (chainInverseChart U K (chainChart U K (chainInverseChart U L z)))
    rw [hp.2.2.2.2.2 hm]
  have hb := hsp.dist_le_mul _ hIz _ (hrS hz)
  rw [dist_eq_norm, dist_eq_norm] at hb
  change ‖chainInitialTransition U L z - chainInitialTransition U K z‖ ≤ (↑(D * C) : ℝ) * _
  rw [hcomp]
  apply hb.trans
  simpa only [NNReal.coe_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (hC K hK L hL hKL z hz) D.coe_nonneg

theorem chainInverseChart_lipschitz :
    Specs.YeChenExp.CChainLipschitz.chainInverseChart_lipschitz_type := by
  intro n Ω U hΩ hU
  change ∀ S : Set ℂ, IsCompact S → S ⊆ unitDisk → _
  intro S hc hs
  by_cases hJ : 0 ≤ chainEndTime Ω
  swap
  · refine ⟨0, fun z hz => LipschitzOnWith.of_dist_le_mul ?_⟩
    intro K hK
    exact (hJ (hK.1.trans hK.2)).elim
  have h0 : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hJ⟩
  obtain ⟨r, _, hr₁, hrS⟩ := compact_disk_radius hc hs
  let δ : ℝ := (1 - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hR : r + δ < 1 := by dsimp [δ]; linarith
  have hψ := (chain_pair (hU.2.1 0 h0).1).1
  have hcont : ContinuousOn (fun x => ‖chainInverseChart U 0 x‖)
      (Metric.closedBall 0 (r + δ)) :=
    (fun x hx => (hψ.2 x (closedDisk_subset_unit hR hx)).continuousAt.continuousWithinAt.norm)
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) (r + δ)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hcont
  let D : ℝ≥0 := ⟨2 * ‖chainInverseChart U 0 w‖ / δ, by positivity⟩
  have hsp : LipschitzOnWith D (chainInverseChart U 0) (Metric.closedBall 0 r) :=
    spatial_lipschitz hδ hR (norm_nonneg _) hψ (fun x hx => hw hx)
  obtain ⟨C, hC⟩ := chainInitialTransition_lipschitz hΩ hU S hc hs
  have hH {K : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) {z : ℂ} (hz : z ∈ S) :
      chainInitialTransition U K z ∈ Metric.closedBall (0 : ℂ) r ∧
        chainInverseChart U K z = chainInverseChart U 0 (chainInitialTransition U K z) := by
    obtain ⟨hh, hm, _, hz0⟩ := chain_transition_data (hU.2.1 0 h0).1 (hU.2.1 K hK).1
      (hU.1 h0 hK hK.1)
    have hnz : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hrS hz
    refine ⟨?_, ?_⟩
    · change chainTransition U 0 K z ∈ Metric.closedBall (0 : ℂ) r
      simpa [Metric.mem_closedBall] using (disk_schwarz hh hm hz0 (hs hz)).trans hnz
    ·
      have hmK : chainInverseChart U K z ∈ U 0 :=
        hU.1 h0 hK hK.1 ((chain_pair (hU.2.1 K hK).1).2.2.1 (hs hz))
      exact ((chain_pair (hU.2.1 0 h0).1).2.2.2.2.2 hmK).symm
  refine ⟨D * C, fun z hz => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro K hK L hL
  obtain ⟨mK, eK⟩ := hH hK hz
  obtain ⟨mL, eL⟩ := hH hL hz
  change dist (chainInverseChart U K z) (chainInverseChart U L z) ≤ (↑(D * C) : ℝ) * _
  rw [eK, eL]
  apply (hsp.dist_le_mul _ mK _ mL).trans
  simpa only [NNReal.coe_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left ((hC z hz).dist_le_mul K hK L hL) D.coe_nonneg

end YeChenExp

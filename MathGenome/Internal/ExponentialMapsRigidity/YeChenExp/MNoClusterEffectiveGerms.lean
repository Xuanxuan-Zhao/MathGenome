import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarAccumulation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDisplace
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.Module.Cardinality

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
noncomputable section

open Filter Set Metric
open scoped Asymptotics ENNReal Topology
open Specs.YeChenExp.MRegime (MRegime)

namespace YeChenExp

open private exists_orbit_tendsto_of_mem_singularSet mem_singularSet_of_orbit_tendsto
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

private theorem orbit_tendsto_of_rescaledIterate_limit_at_zero
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ} {D : Set ℂ} {G : ℂ → ℂ}
    (hconv : Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D
      (rescaledIterate c r i) G) (hzero : (0 : ℂ) ∈ D) :
    Tendsto (rescaledOrbit c r i) (freeFilter U) (𝓝 (G 0)) := by
  have hunif := (hconv.2.2 isCompact_singleton (singleton_subset_iff.mpr hzero)).2
  have hpoint := hunif.tendsto_at (mem_singleton (0 : ℂ))
  simpa only [rescaledIterate_zero] using hpoint

private theorem small_disk_with_sphere_disjoint {S : Set ℂ} {w : ℂ} {ε : ℝ}
    (hS : S.Countable) (hw : w ≠ 0) (hwε : ‖w‖ < ε) :
    ∃ R : ℝ, 0 < R ∧ (0 : ℂ) ∉ closedBall w R ∧
      ball w R ⊆ ball 0 ε ∧ Disjoint (sphere w R) S := by
  let distances := (fun z => dist z w) '' S
  have hdense : Dense distancesᶜ := (hS.image (fun z => dist z w)).dense_compl ℝ
  have hpos : 0 < min ‖w‖ (ε - ‖w‖) :=
    lt_min (norm_pos_iff.mpr hw) (sub_pos.mpr hwε)
  obtain ⟨R, hR, havoid⟩ :=
    hdense.inter_open_nonempty (Ioo 0 (min ‖w‖ (ε - ‖w‖))) isOpen_Ioo
      (nonempty_Ioo.mpr hpos)
  have hRw : R < ‖w‖ := hR.2.trans_le (min_le_left _ _)
  have hRε : R < ε - ‖w‖ := hR.2.trans_le (min_le_right _ _)
  refine ⟨R, hR.1, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · intro h
    exact (not_le_of_gt hRw) (by simpa [dist_eq_norm] using mem_closedBall.mp h)
  · apply ball_subset_ball'
    rw [dist_zero_right]
    linarith
  · intro z hz hzs
    exact havoid ⟨z, hzs, mem_sphere.mp hz⟩

private theorem three_marks_at_small_return {c : ℂ} (hc : c ≠ 0)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (havoid : ∀ N j : ℕ, 1 ≤ j → j ≤ N → ∀ z : ℂ,
      η * (b c N).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖)
    {n : ℕ} (hn : 2 ≤ n)
    (hsmall : ‖a c n‖ < η * (b c (n - 1)).toReal / 4) :
    ∃ s : Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData,
      s.a = ‖a c n‖ ∧ s.b = η * (b c (n - 1)).toReal ∧
      ‖s.z 0‖ = Specs.YeChenExp.MThreeData.d s ∧
      ‖s.z 1‖ = 2 * Specs.YeChenExp.MThreeData.d s ∧
      ‖s.z 2‖ = Specs.YeChenExp.MThreeData.Q s ∧
      ∀ i : Fin 3, s.duration i = n ∧
        (∀ j : ℕ, 1 ≤ j → j < n → s.b ≤ ‖(f c)^[j] (s.z i)‖) ∧
        ‖(f c)^[n] (s.z i)‖ ≤ s.a := by
  let M := (b c (n - 1)).toReal
  let B := η * M
  let A := ‖a c n‖
  let Q := Real.sqrt (A * B)
  let d := Real.sqrt (A * Q)
  have hM : 0 < M := ENNReal.toReal_pos (b_pos hc _).ne' (b_finite c (by omega)).ne
  have hA : 0 < A := norm_pos_iff.mpr (iterate_ne_zero hc (by omega) 0)
  have hB : 0 < B := mul_pos hη hM
  have hBM : B ≤ M := mul_le_of_le_one_left hM.le hη₁
  have hQ : 0 < Q := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos hA hQ)
  have hAB : A < B / 4 := hsmall
  have hAQ : A < Q := (Real.lt_sqrt hA.le).mpr (by nlinarith)
  have hQB : Q < B / 2 := (Real.sqrt_lt' (half_pos hB)).mpr (by nlinarith)
  have hdQ : d < Q := (Real.sqrt_lt' hQ).mpr (by nlinarith)
  have hmin : ENNReal.ofReal M ≤ b c (n - 1) := by
    rw [ENNReal.ofReal_toReal (b_finite c (by omega)).ne]
  have hsucc (z : ℂ) : (f c)^[n] z = f c ((f c)^[n - 1] z) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact Function.iterate_succ_apply' _ _ _
  let x := a c (n - 1)
  have hx : x ∈ returnHalfPlane c M := by
    apply (mem_returnHalfPlane_iff hc hM).mpr
    change ‖f c ((f c)^[n - 1] 0)‖ < M
    rw [← hsucc]
    exact show A < M by linarith
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hc hM (show 1 ≤ n by omega) hmin hx
    (show (f c)^[n - 1] 0 = x by rfl)
  let ray (t : ℝ) := x + (t : ℂ) * Complex.I
  have hre (t : ℝ) : (ray t).re = x.re := by simp [ray, Complex.mul_re]
  have hray (t : ℝ) : ray t ∈ returnHalfPlane c M := by
    change (ray t).re < _
    rwa [hre]
  have hgc : ContinuousOn g (returnHalfPlane c M) :=
    fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt
  have hcRay : Continuous (fun t => ‖g (ray t)‖) :=
    (hgc.comp_continuous (by dsimp [ray]; fun_prop) hray).norm
  have hradius (τ : ℝ) (hτ : 0 < τ) : ∃ t : ℝ, ‖g (ray t)‖ = τ := by
    have hlarge : ∃ t : ℝ, 0 ≤ t ∧ τ < ‖g (ray t)‖ := by
      by_contra! h
      have hf : Continuous (f c) := continuous_const.mul Complex.continuous_exp
      obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : ℂ) τ).image
        (hf.iterate (n - 1))).isBounded.exists_norm_le
      let t := max 0 (L - x.im + 1)
      have hmem : g (ray t) ∈ closedBall 0 τ :=
        mem_closedBall_zero_iff.mpr (h t (le_max_left _ _))
      have hbound := hL (ray t) ⟨g (ray t), hmem, hg.2.2.2 (hray t)⟩
      have him : (ray t).im = x.im + t := by simp [ray, Complex.mul_im]
      have hnorm := (le_abs_self (ray t).im).trans (Complex.abs_im_le_norm (ray t))
      linarith [le_max_right (0 : ℝ) (L - x.im + 1)]
    obtain ⟨t, ht, hlt⟩ := hlarge
    have h0 : g (ray 0) = 0 := by simpa [ray] using hg.2.1
    exact (intermediate_value_Icc ht hcRay.continuousOn
      ⟨by simpa [h0] using hτ.le, hlt.le⟩).imp fun _ h => h.2
  have hmark (τ : ℝ) (hτ : 0 < τ) (hτB : τ < B) :
      ∃ v : ℂ, ‖v‖ = τ ∧
        (∀ j : ℕ, 1 ≤ j → j < n → B ≤ ‖(f c)^[j] v‖) ∧ ‖(f c)^[n] v‖ ≤ A := by
    obtain ⟨t, hv⟩ := hradius τ hτ
    refine ⟨g (ray t), hv, ?_, ?_⟩
    · intro j hj hjn
      have hb := havoid (n - 1) j hj (by omega) (g (ray t))
      exact (le_max_iff.mp hb).resolve_left (not_le_of_gt (hv ▸ hτB))
    · have hnorm (z : ℂ) : ‖f c z‖ = ‖c‖ * Real.exp z.re := by
        rw [f, norm_mul, Complex.norm_exp]
      have hfinal : ‖f c x‖ = A := (congrArg norm (hsucc 0)).symm
      rw [hsucc, show (f c)^[n - 1] (g (ray t)) = ray t from hg.2.2.2 (hray t),
        hnorm, hre, ← hnorm, hfinal]
  obtain ⟨u, hu, hui, huf⟩ := hmark d hd (by linarith)
  obtain ⟨v, hv, hvi, hvf⟩ := hmark (2 * d) (by positivity) (by linarith)
  obtain ⟨w, hw, hwi, hwf⟩ := hmark Q hQ (by linarith)
  refine ⟨⟨A, B, ![u, v, w], fun _ => n⟩, rfl, rfl, hu, hv, hw, ?_⟩
  intro i
  fin_cases i
  · exact ⟨rfl, hui, huf⟩
  · exact ⟨rfl, hvi, hvf⟩
  · exact ⟨rfl, hwi, hwf⟩

/-- Almost-everywhere accumulation at zero supplies the positive-area source
needed for the three-mark obstruction. -/
theorem no_three_marked_orbits_of_accumulation
    (hacc : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type := by
  open MeasureTheory in
  intro c μ hc
  have hinv := hc.1.2.2.2
  have hnothyp := not_hyperbolic_of_all_repelling (c := c) hc.1.2.2.1
  obtain ⟨_, S, hSJ, hS, hSpos, hnorm⟩ := hinv.1
  have hmarks : ∀ᵐ x ∂(Specs.YeChenExp.Base.planeArea.restrict S),
      x ∈ Specs.YeChenExp.Julia.J c ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x) := by
    apply (ae_restrict_iff'₀ hS).mpr
    filter_upwards [hnorm, (hacc c μ hc.1).1] with x hxnorm hxacc hxS
    have hunit : ‖μ x‖ = 1 := by simpa [Set.indicator_of_mem hxS] using hxnorm
    exact ⟨hSJ hxS, hunit, hxacc hunit⟩
  obtain ⟨E, C, ε, hES, hE, hEb, hEpos, hε, hdata, hentry⟩ :=
    exists_first_entry_set c μ S hnothyp hinv hS hSpos hmarks
  have hfirst : Specs.YeChenExp.MThreeLift.FirstEntryBound c E C := by
    refine ⟨ε, hε, fun r hr x hx => ?_⟩
    obtain ⟨n, _, hbefore, hlower, hupper⟩ := hentry r hr.1 hr.2 x hx
    exact ⟨n, hupper, hbefore, hlower⟩
  exact threeMarked_obstruction c μ E C hinv hE.nullMeasurableSet (hES.trans hSJ) hEb hEpos
    (fun x hx => ⟨(hdata x hx).2.2.1, (hdata x hx).2.1⟩)
    ⟨ε, hε, fun x hx => (hdata x hx).2.2.2.2.1⟩ hfirst

private theorem displacement_scales {A M : ℕ → ℝ} (hA : ∀ i, 0 < A i)
    (hM : ∀ i, 0 < M i) (hAM : A =o[atTop] M) :
    ∃ s L : ℕ → ℝ, (∀ i, 0 < s i) ∧ A =o[atTop] s ∧ s =o[atTop] M ∧
      Tendsto L atTop atTop ∧ L =o[atTop] (fun i => Real.log (M i / s i)) := by
  let q (i : ℕ) := Real.sqrt (A i / M i)
  let s (i : ℕ) := M i * q i
  have hq i : 0 < q i := Real.sqrt_pos.mpr (div_pos (hA i) (hM i))
  have hs i : 0 < s i := mul_pos (hM i) (hq i)
  have hq0 : Tendsto q atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hAM.tendsto_div_nhds_zero
  have hsM (i : ℕ) : s i / M i = q i := mul_div_cancel_left₀ _ (hM i).ne'
  have hAs (i : ℕ) : A i / s i = q i := by
    have he : q i ^ 2 = A i / M i := Real.sq_sqrt (div_nonneg (hA i).le (hM i).le)
    have hm := (eq_div_iff (hM i).ne').mp he
    apply (div_eq_iff (hs i).ne').mpr
    dsimp [s]
    linear_combination -hm
  let G (i : ℕ) := Real.log (M i / s i)
  have hG (i : ℕ) : G i = -Real.log (q i) := by
    change Real.log (M i / s i) = _
    rw [show M i / s i = (q i)⁻¹ by dsimp [s]; field_simp [(hM i).ne', (hq i).ne'],
      Real.log_inv]
  have hq0' : Tendsto q atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq0, Eventually.of_forall hq⟩
  have hGt : Tendsto G atTop atTop :=
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hq0')).congr
      (fun i => (hG i).symm)
  let L (i : ℕ) := Real.sqrt (G i)
  have hLt : Tendsto L atTop atTop := Real.tendsto_sqrt_atTop.comp hGt
  refine ⟨s, L, hs, ?_, ?_, hLt, ?_⟩
  · exact Asymptotics.isLittleO_of_tendsto (fun i hi => ((hs i).ne' hi).elim) (hq0.congr fun i => (hAs i).symm)
  · exact Asymptotics.isLittleO_of_tendsto (fun i hi => ((hM i).ne' hi).elim) (hq0.congr fun i => (hsM i).symm)
  · change L =o[atTop] G
    exact Asymptotics.isLittleO_of_tendsto (fun i hi => by simp [L, hi])
      ((tendsto_inv_atTop_zero.comp hLt).congr fun i => (Real.sqrt_div_self (x := G i)).symm)

/-- The displacements at the three geometric radii give disk avoidance
once the three-mark obstruction is available. -/
theorem disk_avoidance_of_no_three_marked_orbits
    (htriple : Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type) :
    Specs.YeChenExp.MAvoid.disk_avoidance_type := by
  classical
  intro c μ hc
  by_contra! hfail
  let κ (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
  have hκ i : 0 < κ i := by dsimp [κ]; positivity
  choose N j hj hjN z hviol using fun i => hfail (κ i) (hκ i)
  let M (i : ℕ) := (b c (N i)).toReal
  let A (i : ℕ) := max ‖z i‖ ‖(f c)^[j i] (z i)‖
  have hM i : 0 < M i := ENNReal.toReal_pos (b_pos hc.1.1 _).ne'
    (b_finite c ((hj i).trans (hjN i))).ne
  have hA i : 0 < A i :=
    (norm_pos_iff.mpr (iterate_ne_zero hc.1.1 (hj i) (z i))).trans_le (le_max_right _ _)
  have hAM : A =o[atTop] M := by
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have ht : Tendsto κ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_lt_const hε] with i hi
    have hv : A i < κ i * M i := hviol i
    simpa only [Real.norm_of_nonneg (hA i).le, Real.norm_of_nonneg (hM i).le] using
      hv.le.trans (mul_le_mul_of_nonneg_right hi.le (hM i).le)
  have hjall : ∀ᶠ i in atTop, 1 ≤ j i ∧ j i ≤ N i :=
    Eventually.of_forall fun i => ⟨hj i, hjN i⟩
  have hM0 : Tendsto M atTop (𝓝 0) := (small_return_limits hc hjall hAM).2.1
  obtain ⟨s, L, hs, hAs, hsM, hL, hLG⟩ := displacement_scales hA hM hAM
  let B (i : ℕ) := s i / 2
  let E (i : ℕ) := max (A i) (s i * Real.exp (-L i))
  let Q (i : ℕ) := Real.sqrt (E i * B i)
  let d (i : ℕ) := Real.sqrt (E i * Q i)
  have hE i : 0 < E i := (hA i).trans_le (le_max_left _ _)
  have hB i : 0 < B i := half_pos (hs i)
  have hQ i : 0 < Q i := Real.sqrt_pos.mpr (mul_pos (hE i) (hB i))
  have hd i : 0 < d i := Real.sqrt_pos.mpr (mul_pos (hE i) (hQ i))
  have hB0 : Tendsto B atTop (𝓝 0) := by
    simpa only [zero_div] using (hsM.trans_tendsto hM0).div_const 2
  have hexp : Tendsto (fun i => Real.exp (-L i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have hEB : Tendsto (fun i => E i / B i) atTop (𝓝 0) := by
    have ht := (hAs.tendsto_div_nhds_zero.max hexp).const_mul 2
    refine (by simpa only [max_self, mul_zero] using ht :
      Tendsto (fun i => 2 * max (A i / s i) (Real.exp (-L i))) atTop (𝓝 0)).congr ?_
    intro i
    dsimp [E, B]
    calc
      2 * max (A i / s i) (Real.exp (-L i)) =
          2 * max (A i / s i) (s i * Real.exp (-L i) / s i) := by
            rw [mul_div_cancel_left₀ _ (hs i).ne']
      _ = _ := by rw [max_div_div_right (hs i).le, div_div_eq_mul_div]; ring
  have hscales : ∀ᶠ i in atTop, ‖z i‖ < d i ∧ d i < Q i ∧ Q i < B i := by
    filter_upwards [hEB.eventually_lt_const zero_lt_one] with i hi
    have hi' : E i < B i := by
      simpa only [one_mul] using (div_lt_iff₀ (hB i)).mp hi
    have hEQ : E i < Q i := (Real.lt_sqrt (hE i).le).mpr (by nlinarith [hE i])
    have hEd : E i < d i := (Real.lt_sqrt (hE i).le).mpr (by nlinarith [hE i])
    refine ⟨(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hEd),
      (Real.sqrt_lt' (hQ i)).mpr (by nlinarith [hQ i]),
      (Real.sqrt_lt' (hB i)).mpr (by nlinarith [hB i])⟩
  have hmove := displace_small_return hc hjall (s := s) (L := L) hAM
    (Eventually.of_forall hs) hAs hsM hL hLG (1 / 8) (by norm_num)
  let P (i : ℕ) (S : Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData) : Prop :=
      S.a = E i ∧ S.b = B i ∧
      (7 / 8) * d i ≤ ‖S.z 0‖ ∧ ‖S.z 0‖ ≤ (9 / 8) * d i ∧
      (7 / 4) * d i ≤ ‖S.z 1‖ ∧ ‖S.z 1‖ ≤ (9 / 4) * d i ∧
      (7 / 8) * Q i ≤ ‖S.z 2‖ ∧ ‖S.z 2‖ ≤ (9 / 8) * Q i ∧
      ∀ l : Fin 3, 2 ≤ S.duration l ∧
        (∀ k : ℕ, 1 ≤ k → k < S.duration l → B i ≤ ‖(f c)^[k] (S.z l)‖) ∧
        ‖(f c)^[S.duration l] (S.z l)‖ ≤ E i
  have hmarks : ∀ᶠ i in atTop, ∃ S, P i S := by
    filter_upwards [hscales, hmove] with i ⟨hi, hdQ, hQB⟩ hmove
    have hmove' (τ : ℝ) (hτ : 0 < τ) (hzτ : ‖z i‖ < τ) (hτs : τ < s i) :
        ∃ v : ℂ, ∃ k : ℕ, (7 / 8) * τ ≤ ‖v‖ ∧ ‖v‖ ≤ (9 / 8) * τ ∧
          2 ≤ k ∧ (∀ l : ℕ, 1 ≤ l → l < k → B i ≤ ‖(f c)^[l] v‖) ∧
          ‖(f c)^[k] v‖ ≤ E i := by
      obtain ⟨v, k, hk, _, hv, hlower, hlast⟩ := hmove _ hzτ hτs
      have ⟨hlo, hhi⟩ := abs_lt.mp hv
      have hlo' : 7 / 8 < ‖v‖ / τ := by linarith
      have hhi' : ‖v‖ / τ < 9 / 8 := by linarith
      exact ⟨v, k, ((lt_div_iff₀ hτ).mp hlo').le, ((div_lt_iff₀ hτ).mp hhi').le, hk,
        fun l hl hlk => (by dsimp [B]; linarith [hs i] : B i ≤ (1 - 1 / 8) * s i).trans
          (hlower l hl hlk), hlast.trans (le_max_right _ _)⟩
    have h2ds : 2 * d i < s i := by dsimp [B] at hQB; linarith
    obtain ⟨u, ku, hul, huu, huk, hub, huf⟩ := hmove' (d i) (hd i) hi (by linarith [hd i])
    obtain ⟨v, kv, hvl, hvu, hvk, hvb, hvf⟩ := hmove' (2 * d i) (mul_pos (by norm_num) (hd i))
      (by linarith [hd i]) h2ds
    obtain ⟨w, kw, hwl, hwu, hwk, hwb, hwf⟩ :=
      hmove' (Q i) (hQ i) (hi.trans hdQ) (by dsimp [B] at hQB; linarith [hs i])
    refine ⟨⟨E i, B i, ![u, v, w], ![ku, kv, kw]⟩, rfl, rfl, hul, huu, ?_, ?_, hwl, hwu, ?_⟩
    · change 7 / 4 * d i ≤ ‖v‖
      linarith
    · change ‖v‖ ≤ 9 / 4 * d i
      linarith
    · intro l
      fin_cases l
      · exact ⟨huk, hub, huf⟩
      · exact ⟨hvk, hvb, hvf⟩
      · exact ⟨hwk, hwb, hwf⟩
  let S i := if hi : ∃ S, P i S then Classical.choose hi else ⟨E i, B i, fun _ => 0, fun _ => 0⟩
  have hdata : ∀ᶠ i in atTop, P i (S i) :=
    hmarks.mono (fun i hi => by simpa only [S, dite_eq_left hi] using Classical.choose_spec hi)
  dsimp only [P] at hdata
  let p : Specs.YeChenExp.Exp.Parameter := ⟨c, hc.1.1⟩
  apply htriple p μ hc
  refine ⟨S, ?_⟩
  have hsa : ∀ᶠ i in atTop, (S i).a = E i := hdata.mono fun _ h => h.1
  have hsb : ∀ᶠ i in atTop, (S i).b = B i := hdata.mono fun _ h => h.2.1
  have hEB' : E =o[atTop] B := Asymptotics.isLittleO_of_tendsto (fun i hi => ((hB i).ne' hi).elim) hEB
  refine ⟨hB0.congr' (hsb.mono fun _ h => h.symm), ?_, hEB'.congr' ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hsa, hsb] with i ha hb
    exact ⟨ha ▸ hE i, hb ▸ hB i⟩
  · exact hsa.mono fun _ h => h.symm
  · exact hsb.mono fun _ h => h.symm
  · refine ⟨⟨2, by norm_num, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
    · filter_upwards [hdata] with i ⟨ha, hb, _, hu, _⟩
      change ‖(S i).z 0‖ ≤ 2 * Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b))
      rw [ha, hb]
      exact hu.trans (by change 9 / 8 * d i ≤ 2 * d i; linarith [hd i])
    · filter_upwards [hdata] with i ⟨ha, hb, hu, _⟩
      change Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b)) ≤ 2 * ‖(S i).z 0‖
      rw [ha, hb]
      change d i ≤ 2 * ‖(S i).z 0‖
      linarith [hd i]
  · refine ⟨⟨3, by norm_num, ?_⟩, ⟨1, by norm_num, ?_⟩⟩
    · filter_upwards [hdata] with i ⟨ha, hb, _, _, _, hv, _⟩
      change ‖(S i).z 1‖ ≤ 3 * Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b))
      rw [ha, hb]
      exact hv.trans (by change 9 / 4 * d i ≤ 3 * d i; linarith [hd i])
    · filter_upwards [hdata] with i ⟨ha, hb, _, _, hv, _⟩
      change Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b)) ≤ 1 * ‖(S i).z 1‖
      rw [ha, hb]
      change d i ≤ 1 * ‖(S i).z 1‖
      linarith [hd i]
  · refine ⟨⟨4, by norm_num, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
    · filter_upwards [hdata] with i ⟨ha, hb, _, hu, _, hv, _⟩
      change ‖(S i).z 0 - (S i).z 1‖ ≤ 4 * Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b))
      rw [ha, hb]
      change ‖(S i).z 0 - (S i).z 1‖ ≤ 4 * d i
      linarith [norm_sub_le ((S i).z 0) ((S i).z 1), hd i]
    · filter_upwards [hdata] with i ⟨ha, hb, _, hu, hv, _⟩
      change Real.sqrt ((S i).a * Real.sqrt ((S i).a * (S i).b)) ≤ 2 * ‖(S i).z 0 - (S i).z 1‖
      rw [ha, hb]
      change d i ≤ 2 * ‖(S i).z 0 - (S i).z 1‖
      linarith [norm_sub_norm_le ((S i).z 1) ((S i).z 0), norm_sub_rev ((S i).z 0) ((S i).z 1), hd i]
  · refine ⟨⟨2, by norm_num, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
    · filter_upwards [hdata] with i ⟨ha, hb, _, _, _, _, _, hw, _⟩
      change ‖(S i).z 2‖ ≤ 2 * Real.sqrt ((S i).a * (S i).b)
      rw [ha, hb]
      exact hw.trans (by change 9 / 8 * Q i ≤ 2 * Q i; linarith [hQ i])
    · filter_upwards [hdata] with i ⟨ha, hb, _, _, _, _, hw, _⟩
      change Real.sqrt ((S i).a * (S i).b) ≤ 2 * ‖(S i).z 2‖
      rw [ha, hb]
      change Q i ≤ 2 * ‖(S i).z 2‖
      linarith [hQ i]
  · filter_upwards [hdata] with i ⟨ha, hb, _, _, _, _, _, _, hL⟩ l
    rw [ha, hb]
    exact hL l

/-- Disk avoidance and the three-mark obstruction bound the drop between
successive closest-return moduli. -/
theorem adjacent_return_bound_of_avoidance
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    (htriple : Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type) :
    Specs.YeChenExp.MAdjacent.adjacent_return_bound_type := by
  classical
  intro c μ hc
  obtain ⟨η₀, hη₀, havoid⟩ := havoid c μ hc
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right _ _
  have havoid' (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) (z : ℂ) :
      η * (b c N).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg).trans (havoid N j hj hjN z)
  have hreal {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
      (b c k).toReal ≤ (b c j).toReal :=
    ENNReal.toReal_mono (b_finite c hj).ne (b_antitone c hjk)
  let K (i : ℕ) := ((i : ℝ) + 5) / η + (b c 1).toReal / (b c (i + 2)).toReal
  have hK (i : ℕ) : 0 < K i := by dsimp [K]; positivity
  by_contra! h
  choose n hn hdrop using fun i => h (K i) (hK i)
  have hnlarge (i : ℕ) : i + 2 < n i := by
    by_contra! hle
    have hb := hreal (j := 1) le_rfl (show 1 ≤ n i - 1 by
      have := hn i
      omega)
    have hb' := hreal (show 1 ≤ n i by have := hn i; omega) hle
    have hpos : 0 < (b c (i + 2)).toReal :=
      ENNReal.toReal_pos (b_pos hc.1.1 _).ne' (b_finite c (by omega)).ne
    have hleK : (b c 1).toReal / (b c (i + 2)).toReal ≤ K i := by
      dsimp [K]
      exact le_add_of_nonneg_left (by positivity)
    have hbound := mul_le_mul hleK hb' ENNReal.toReal_nonneg (hK i).le
    rw [div_mul_cancel₀ _ hpos.ne'] at hbound
    exact not_lt_of_ge (hb.trans (show (b c 1).toReal ≤ _ from hbound)) (hdrop i)
  have hreturn (i : ℕ) : (b c (n i)).toReal = ‖a c (n i)‖ := by
    have hbpos : 0 < (b c (n i)).toReal :=
      ENNReal.toReal_pos (b_pos hc.1.1 _).ne' (b_finite c (by have := hn i; omega)).ne
    have hK₁ : 1 ≤ K i := by
      have hk : 1 ≤ ((i : ℝ) + 5) / η := (le_div_iff₀ hη).mpr (by linarith)
      exact hk.trans (le_add_of_nonneg_right (by positivity))
    have hlt : (b c (n i)).toReal < (b c (n i - 1)).toReal :=
      (le_mul_of_one_le_left hbpos.le hK₁).trans_lt (hdrop i)
    have hlt' : b c (n i) < b c (n i - 1) :=
      (ENNReal.toReal_lt_toReal (b_finite c (by have := hn i; omega)).ne
        (b_finite c (by have := hn i; omega)).ne).mp hlt
    obtain ⟨j, hj, hmin⟩ := (Finset.inf_le_iff (b_finite c (n := n i) (by have := hn i; omega))).mp
      (show b c (n i) ≤ b c (n i) from le_rfl)
    have hjn := (Finset.mem_Icc.mp hj).2
    have heq : j = n i := by
      by_contra hne
      exact (not_le_of_gt hlt') ((Finset.inf_le
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)).trans hmin)
    subst j
    have hr : b c (n i) = ENNReal.ofReal ‖a c (n i)‖ :=
      le_antisymm (Finset.inf_le hj) hmin
    rw [hr, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hratio (i : ℕ) :
      ((i : ℝ) + 5) * ‖a c (n i)‖ < η * (b c (n i - 1)).toReal := by
    have hk : ((i : ℝ) + 5) / η ≤ K i := le_add_of_nonneg_right (by positivity)
    have hdrop' : K i * (b c (n i)).toReal < (b c (n i - 1)).toReal := hdrop i
    have hm := (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg).trans_lt hdrop'
    rw [hreturn i, div_mul_eq_mul_div, div_lt_iff₀ hη] at hm
    simpa only [mul_comm] using hm
  have hsmall (i : ℕ) : ‖a c (n i)‖ < η * (b c (n i - 1)).toReal / 4 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hratio i, Nat.cast_nonneg (α := ℝ) i, norm_nonneg (a c (n i))]
  choose s ha hb hd0 hd1 hQ hs using
    fun i => three_marks_at_small_return hc.1.1 hη hη₁ havoid' (hn i) (hsmall i)
  let p : Specs.YeChenExp.Exp.Parameter := ⟨c, hc.1.1⟩
  apply htriple p μ hc
  refine ⟨s, ?_⟩
  have hN : Tendsto (fun i => n i - 1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    have := hnlarge i
    omega
  have hb0 : Tendsto (fun i => (b c (n i - 1)).toReal) atTop (𝓝 0) := by
    change Tendsto (fun i => (Specs.YeChenExp.Exp.b c (n i - 1)).toReal) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hc.2.comp hN)
  have haPos (i : ℕ) : 0 < (s i).a := by
    rw [ha i]
    exact norm_pos_iff.mpr (iterate_ne_zero hc.1.1 (by have := hn i; omega) 0)
  have hbPos (i : ℕ) : 0 < (s i).b := by
    rw [hb i]
    exact mul_pos hη
      (ENNReal.toReal_pos (b_pos hc.1.1 _).ne' (b_finite c (by have := hn i; omega)).ne)
  have hd i : 0 ≤ Specs.YeChenExp.MThreeData.d (s i) := Real.sqrt_nonneg _
  have hab : (fun i => (s i).a) =o[atTop] fun i => (s i).b := by
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop k] with i hi
    have hεi : (1 / ε) ≤ (i : ℝ) + 5 := by
      linarith [show (k : ℝ) ≤ i by exact_mod_cast hi]
    rw [Real.norm_of_nonneg (haPos i).le, Real.norm_of_nonneg (hbPos i).le, mul_comm ε,
      ← div_le_iff₀ hε]
    have hm := mul_le_mul_of_nonneg_right hεi (haPos i).le
    rw [one_div, ← div_eq_inv_mul] at hm
    exact hm.trans (by simpa only [ha i, hb i] using (hratio i).le)
  refine ⟨?_, Eventually.of_forall fun i => ⟨haPos i, hbPos i⟩, hab, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hb, mul_zero] using hb0.const_mul η
  · exact ⟨⟨1, by norm_num, Eventually.of_forall fun i => by simp only [hd0 i, one_mul, le_rfl]⟩,
      ⟨1, by norm_num, Eventually.of_forall fun i => by simp only [hd0 i, one_mul, le_rfl]⟩⟩
  · exact ⟨⟨2, by norm_num, Eventually.of_forall fun i => (hd1 i).le⟩,
      ⟨1, by norm_num, Eventually.of_forall fun i => by simp only [hd1 i, one_mul]; linarith [hd i]⟩⟩
  · refine ⟨⟨3, by norm_num, Eventually.of_forall fun i => ?_⟩,
      ⟨1, by norm_num, Eventually.of_forall fun i => ?_⟩⟩
    · linarith [norm_sub_le ((s i).z 0) ((s i).z 1), hd0 i, hd1 i]
    · rw [one_mul]
      linarith [norm_sub_norm_le ((s i).z 1) ((s i).z 0),
        norm_sub_rev ((s i).z 0) ((s i).z 1), hd0 i, hd1 i]
  · exact ⟨⟨1, by norm_num, Eventually.of_forall fun i => by simp only [hQ i, one_mul, le_rfl]⟩,
      ⟨1, by norm_num, Eventually.of_forall fun i => by simp only [hQ i, one_mul, le_rfl]⟩⟩
  · exact Eventually.of_forall fun i l => by
      obtain ⟨ht, hm, hf⟩ := hs i l
      rw [ht]
      exact ⟨hn i, hm, hf⟩

/-- An adjacent-return bound gives uniformly comparable first entries, whose
ultralimits yield nonzero singular candidates at arbitrarily small scales. -/
theorem singularCandidateSet_accumulation_of_adjacent
    (hadj : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type) :
    Specs.YeChenExp.MStarAccumulation.singularCandidateSet_accumulation_type := by
  classical
  intro c μ U r hc hr
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨C, hC, hdrop⟩ := hadj c μ hc
  have hfirst : ∀ M : ℝ, 0 < M →
      ∃ (j : ℕ → ℕ) (z : ℂ),
        (∀ᶠ n in freeFilter U, 1 ≤ j n ∧
          (∀ k : ℕ, k < j n → ENNReal.ofReal (M * r n) < b c k) ∧
          C⁻¹ * M * r n ≤ (b c (j n)).toReal ∧
          (b c (j n)).toReal = ‖a c (j n)‖ ∧ ‖a c (j n)‖ ≤ M * r n) ∧
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) ∧
        C⁻¹ * M ≤ ‖z‖ ∧ ‖z‖ ≤ M ∧
        (∀ δ : Specs.YeChenExp.MSingularSet.PositiveRational,
          (δ.1 : ℝ) < C⁻¹ * M → z ∈ cutoffSingularSet c U r δ) := by
    intro M hM
    have hex (n : ℕ) : ∃ k, b c k ≤ ENNReal.ofReal (M * r n) := by
      obtain ⟨k, hk⟩ := (hc.2.eventually_lt_const
        (ENNReal.ofReal_pos.mpr (mul_pos hM (hr.1 n)))).exists
      exact ⟨k, hk.le⟩
    let j n := Nat.find (hex n)
    have hmin n : b c (j n) ≤ ENNReal.ofReal (M * r n) := Nat.find_spec (hex n)
    have hprev n k (hk : k < j n) : ENNReal.ofReal (M * r n) < b c k :=
      lt_of_not_ge (Nat.find_min (hex n) hk)
    have hpos n : 1 ≤ j n := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hj
      simpa [hj, b] using hmin n
    have hrecord n : b c (j n) = ENNReal.ofReal ‖a c (j n)‖ := by
      obtain ⟨k, hk, hkn⟩ := (Finset.inf_le_iff ENNReal.ofReal_lt_top).mp (hmin n)
      have hkj := (Finset.mem_Icc.mp hk).2
      have heq : k = j n := hkj.eq_or_lt.resolve_right fun hlt =>
        (not_le_of_gt (hprev n k hlt))
          ((Finset.inf_le (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_rfl⟩)).trans hkn)
      subst k
      exact le_antisymm (Finset.inf_le hk) (by
        apply Finset.le_inf
        intro l hl
        rcases (Finset.mem_Icc.mp hl).2.eq_or_lt with rfl | hlt
        · rfl
        · exact hkn.trans ((hprev n l hlt).le.trans
            (Finset.inf_le (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, le_rfl⟩))))
    have hu n : ‖a c (j n)‖ ≤ M * r n := by
      have hn := hmin n
      rw [hrecord n] at hn
      exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hM (hr.1 n)).le).mp hn
    have hthreshold : ∀ᶠ n in freeFilter U, ENNReal.ofReal (M * r n) < b c 1 := by
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hr.2 : Tendsto (fun n => M * r n) (freeFilter U) (𝓝 (M * 0)))
      exact (by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ht :
        Tendsto (fun n => ENNReal.ofReal (M * r n)) (freeFilter U) (𝓝 0)).eventually_lt_const
          (b_pos hc.1.1 1)
    have hdata : ∀ᶠ n in freeFilter U, 1 ≤ j n ∧
          (∀ k : ℕ, k < j n → ENNReal.ofReal (M * r n) < b c k) ∧
          C⁻¹ * M * r n ≤ (b c (j n)).toReal ∧
          (b c (j n)).toReal = ‖a c (j n)‖ ∧ ‖a c (j n)‖ ≤ M * r n := by
      filter_upwards [hthreshold] with n hn
      have hj : 2 ≤ j n := by
        have hjpos := hpos n
        have hjne : j n ≠ 1 := fun he => (not_le_of_gt hn) (he ▸ hmin n)
        omega
      have hp : 1 ≤ j n - 1 := by omega
      have hfinite : b c (j n - 1) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (Finset.inf_le (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩))
      have hlow : M * r n ≤ (b c (j n - 1)).toReal := by
        simpa only [ENNReal.toReal_ofReal (mul_pos hM (hr.1 n)).le] using
          ENNReal.toReal_mono hfinite (hprev n _ (by omega)).le
      refine ⟨hpos n, hprev n, ?_, ?_, hu n⟩
      · rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hC, mul_comm _ C]
        exact hlow.trans (hdrop _ hj)
      · rw [hrecord, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hball : ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ closedBall 0 M := by
      apply Eventually.of_forall
      intro n
      rw [mem_closedBall_zero_iff]
      change ‖a c (j n) / (r n : ℂ)‖ ≤ M
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
        div_le_iff₀ (hr.1 n)]
      exact hu n
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds
      (U.1.map (rescaledOrbit c r j)) (le_principal_iff.mpr hball)
    have ht : Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) := ht
    have hlow : C⁻¹ * M ≤ ‖z‖ := by
      refine ge_of_tendsto ht.norm ?_
      filter_upwards [hdata] with n hn
      change C⁻¹ * M ≤ ‖a c (j n) / (r n : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]
      exact hn.2.2.2.1 ▸ hn.2.2.1
    refine ⟨j, z, hdata, ht, hlow, mem_closedBall_zero_iff.mp hz, fun δ hδ => ?_⟩
    have hδpos : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
    apply mem_singularSet_of_orbit_tendsto _ ht
    filter_upwards [hdata] with n hn
    refine ⟨hn.1, (le_cutoffTime_iff c r δ.1 n (j n) hc.2 (hr.1 n) hδpos).mpr ?_⟩
    rw [hrecord n]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hδ.le (hr.1 n).le).trans (hn.2.2.2.1 ▸ hn.2.2.1))
  have hcandidate M (hM : 0 < M) :
      ∃ z ∈ singularCandidateSet c U r, C⁻¹ * M ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
    obtain ⟨_, z, _, _, hzlow, hzhigh, hcut⟩ := hfirst M hM
    obtain ⟨q, hqpos, hqsmall⟩ := exists_rat_btwn (show 0 < C⁻¹ * M by positivity)
    have hq : 0 < q := by exact_mod_cast hqpos
    exact ⟨z, mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨q, hq⟩, hcut ⟨q, hq⟩ hqsmall⟩),
      hzlow, hzhigh⟩
  refine ⟨⟨C⁻¹, inv_pos.mpr hC, hfirst⟩, ?_, ?_⟩
  · intro hbound
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbound
    obtain ⟨z, hz, hzlow, _⟩ := hcandidate (C * (max B 0 + 1)) (by positivity)
    have hcancel : C⁻¹ * (C * (max B 0 + 1)) = max B 0 + 1 := by
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [hcancel] at hzlow
    linarith [hB z hz, le_max_left B (0 : ℝ)]
  · apply accPt_iff_nhds.mpr
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨z, hz, hzlow, hzhigh⟩ := hcandidate (ε / 2) (half_pos hε)
    exact ⟨z, ⟨hball (mem_ball_zero_iff.mpr (hzhigh.trans_lt (half_lt_self hε))), hz⟩,
      norm_pos_iff.mp ((by positivity : 0 < C⁻¹ * (ε / 2)).trans_le hzlow)⟩

open private exists_rescaled_inverse from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152

/-- A marked inverse over a disk about the image of zero gives uniform
univalence and slope bounds for the forward iterate. Disk avoidance bounds
the derivative of its reciprocal, and the quarter theorem and absence of
attracting cycles bound the inverse derivative. -/
private theorem marked_inverse_forward_bounds
    {c : ℂ} {μ : ℂ → ℂ} (hc : MRegime c μ)
    {r : ℕ → ℝ} {j : ℕ → ℕ} {n : ℕ} (hr : 0 < r n) (hj : 0 < j n)
    {x : ℂ} {B d k t : ℝ} (hB : 0 < B) (hd : 0 < d) (hk : 0 < k) (ht : 0 < t)
    (hx : rescaledIterate c r j n 0 = x) (hxB : ‖x‖ ≤ B)
    (hballB : ball x t ⊆ ball (0 : ℂ) (B + 1))
    (havoid : ∀ z ∈ ball (0 : ℂ) d, k ≤ ‖rescaledIterate c r j n z‖)
    {J : ℂ → ℂ} (hJ : UnivalentOn (ball x t) J) (hJx : J x = 0)
    (hinv : RightInvOn J (rescaledIterate c r j n) (ball x t)) :
    let C := (2 * k⁻¹ / d) * B ^ 2
    let ρ := t * (1 + C)⁻¹ / 4
    UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) ∧
      t / (4 * (B + 1)) ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
      ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
  dsimp only
  let F := rescaledIterate c r j n
  let C := (2 * k⁻¹ / d) * B ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hF : Differentiable ℂ F := fun z => (holomorphic_rescaled c r j n).2 z (mem_univ z)
  have hFn (z : ℂ) (hz : z ∈ ball 0 d) : F z ≠ 0 :=
    norm_pos_iff.mp (hk.trans_le (havoid z hz))
  have hF0 := hFn 0 (mem_ball_self hd)
  have hrecip : ‖deriv (fun z => (F z)⁻¹) 0‖ ≤ 2 * k⁻¹ / d := by
    apply Complex.norm_deriv_le_div_of_mapsTo_ball ?_ ?_ hd
    · exact fun z hz => ((hF z).inv (hFn z hz)).differentiableWithinAt
    · intro z hz
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖(F z)⁻¹ - (F 0)⁻¹‖ ≤ ‖(F z)⁻¹‖ + ‖(F 0)⁻¹‖ := norm_sub_le _ _
        _ ≤ 2 * k⁻¹ := by
          rw [norm_inv, norm_inv, two_mul]
          exact add_le_add (inv_anti₀ hk (havoid z hz))
            (inv_anti₀ hk (havoid 0 (mem_ball_self hd)))
  have hxF : F 0 = x := hx
  have hder : ‖deriv F 0‖ ≤ C := by
    change ‖deriv F⁻¹ 0‖ ≤ _ at hrecip
    rw [((hF 0).hasDerivAt.inv hF0).deriv, norm_div, norm_neg, norm_pow] at hrecip
    exact ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr hF0) 2)).mp hrecip).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hxF.symm ▸ hxB) 2)
        (by positivity))
  have hcomp : deriv F 0 * deriv J x = 1 := by
    have he : (F ∘ J) =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (ball_mem_nhds x ht) (fun z hz => hinv hz)
    have h := ((hF (J x)).hasDerivAt.comp x (hJ.1.2 x (mem_ball_self ht)).hasDerivAt)
    have hh := (h.congr_of_eventuallyEq he.symm).deriv
    simpa only [deriv_id, hJx] using hh.symm
  have hprod : ‖deriv F 0‖ * ‖deriv J x‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hcomp
  let s := t * ‖deriv J x‖ / 4
  have hquarter : ball 0 s ⊆ J '' ball x t := by
    have h := quarter J x t ht hJ
    rwa [hJx] at h
  have hs : s ≤ B + 1 := by
    by_contra! hlarge
    apply no_trapping_affine
      (not_hyperbolic_of_all_repelling (c := ⟨c, hc.1.1⟩) hc.1.2.2.1)
      hj (Complex.ofReal_ne_zero.mpr hr.ne') (show 0 < B + 1 by positivity)
      (a := 0) (x := 0)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hquarter (closedBall_subset_ball hlarge hz)
    have hyB := mem_ball_zero_iff.mp (hballB hy)
    have hyF : F z = y := hyz ▸ hinv hy
    have hzF : ‖F z‖ < B + 1 := hyF.symm ▸ hyB
    have hmap : f c = Specs.YeChenExp.Exp.f c := rfl
    simpa only [zero_add, sub_zero, mem_ball_zero_iff, F, rescaledIterate, ← hmap] using hzF
  have hlow : (1 + C)⁻¹ ≤ ‖deriv J x‖ := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + C)).mpr
    nlinarith [norm_nonneg (deriv J x)]
  have hρs : t * (1 + C)⁻¹ / 4 ≤ s := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow ht.le) (by norm_num)
  refine ⟨⟨⟨isOpen_ball, fun z _ => hF z⟩, ?_⟩, ?_, hder⟩
  · intro z hz u hu he
    obtain ⟨y, hy, rfl⟩ := hquarter (ball_subset_ball hρs hz)
    obtain ⟨v, hv, rfl⟩ := hquarter (ball_subset_ball hρs hu)
    rw [hinv hy, hinv hv] at he
    rw [he]
  · apply (div_le_iff₀ (by positivity : 0 < 4 * (B + 1))).mpr
    have ht' : t * ‖deriv J x‖ ≤ 4 * (B + 1) := by dsimp [s] at hs; linarith
    calc
      t = (t * ‖deriv J x‖) * ‖deriv F 0‖ := by rw [mul_assoc, mul_comm ‖deriv J x‖, hprod, mul_one]
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ht' (norm_nonneg (deriv F 0))

/-- A disk with singular-set-free boundary gives an effective first-visit
germ using disk avoidance. The inverse estimates use only the orbit and
repelling periodic points. -/
private theorem first_visit_effective_germ
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} (hc : MRegime c μ)
    (hr : IsScale U r) {δ : ℝ} (hδ : 0 < δ) {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hzero : (0 : ℂ) ∉ closedBall w R)
    (hmeet : (ball w R ∩ cutoffSingularSet c U r δ).Nonempty)
    (hdisj : Disjoint (sphere w R) (cutoffSingularSet c U r δ)) :
    ∃ (j : ℕ → ℕ) (p : ℂ) (ρ : ℝ) (G : ℂ → ℂ),
      j ∈ effectiveTimes c U r ∧ (∀ᶠ n in freeFilter U, 0 < j n) ∧ p ∈ ball w R ∧
      0 < ρ ∧ UnivalentOn (ball 0 ρ) G ∧ G 0 = p ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 ρ)
        (rescaledIterate c r j) G := by
  classical
  let N := cutoffTime c r δ
  obtain ⟨q, hq, hqS⟩ := hmeet
  obtain ⟨i, hi, hti⟩ := exists_orbit_tendsto_of_mem_singularSet
    (show q ∈ singularSet c U r N from hqS)
  let P (n k : ℕ) : Prop :=
    1 ≤ k ∧ k ≤ N n ∧ rescaledOrbit c r (fun _ => k) n ∈ closedBall w R
  let j (n : ℕ) : ℕ := if h : ∃ k, P n k then Nat.find h else 0
  have hex : ∀ᶠ n in freeFilter U, ∃ k, P n k := by
    filter_upwards [hi, hti.eventually (isOpen_ball.mem_nhds hq)] with n hn hm
    exact ⟨i n, hn.1, hn.2, ball_subset_closedBall hm⟩
  have hfirst : ∀ᶠ n in freeFilter U, P n (j n) ∧ ∀ k < j n, ¬ P n k := by
    filter_upwards [hex] with n hn
    simpa only [j, dite_eq_left hn] using
      And.intro (Nat.find_spec hn) (fun k hk => Nat.find_min hn hk)
  have hmarked : ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ closedBall w R :=
    hfirst.mono fun n hn => hn.1.2.2
  obtain ⟨p, hp, htp⟩ := (isCompact_closedBall w R).ultrafilter_le_nhds
    (U.1.map (rescaledOrbit c r j)) (le_principal_iff.mpr hmarked)
  have htp : Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p) := htp
  have hpS : p ∈ cutoffSingularSet c U r δ :=
    mem_singularSet_of_orbit_tendsto (hfirst.mono fun _ hn => ⟨hn.1.1, hn.1.2.1⟩) htp
  have hpR : p ∈ ball w R := by
    refine mem_ball.mpr ((mem_closedBall.mp hp).lt_of_ne ?_)
    intro he
    exact Set.disjoint_left.mp hdisj (mem_sphere.mpr he) hpS
  let t := (R - dist p w) / 2
  have ht : 0 < t := by dsimp [t]; linarith [mem_ball.mp hpR]
  have hevent : ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ ball p t :=
    htp.eventually (ball_mem_nhds _ ht)
  obtain ⟨κ, hκ, hav⟩ := havoid c μ hc
  let k := κ * δ
  have hk : 0 < k := mul_pos hκ hδ
  let B := ‖w‖ + R
  have hB : 0 < B := by dsimp [B]; positivity
  let C := (2 * k⁻¹ / k) * B ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let ρ := t * (1 + C)⁻¹ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let L := t / (4 * (B + 1))
  have hL : 0 < L := by dsimp [L]; positivity
  have hnorm {y : ℂ} (hy : y ∈ closedBall w R) : ‖y‖ ≤ B := by
    rw [mem_closedBall, dist_eq_norm] at hy
    calc
      ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (y - w) w
      _ ≤ B := by dsimp [B]; linarith
  have hF : ∀ᶠ n in freeFilter U,
      UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) ∧
        L ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
        ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
    filter_upwards [hfirst, hevent] with n hn hnear
    let x := rescaledOrbit c r j n
    have hsub : ball x t ⊆ ball w R := by
      apply ball_subset_ball'
      have htri := dist_triangle x p w
      have hxnear := mem_ball.mp hnear
      change dist x p < t at hxnear
      dsimp [t] at hxnear ⊢
      linarith
    have hx : x ∈ ball w R := hsub (mem_ball_self ht)
    have hmark : ∀ m < j n, rescaledOrbit c r (fun _ => m) n ∉ ball w R := by
      intro m hm hv
      by_cases h0 : m = 0
      · subst m
        apply hzero
        apply ball_subset_closedBall
        simpa [rescaledOrbit, a] using hv
      · exact hn.2 m hm ⟨by omega, hm.le.trans hn.1.2.1, ball_subset_closedBall hv⟩
    obtain ⟨J, hJu, hJx, hinv⟩ := exists_rescaled_inverse hc.1.1
      (hr.1 n).ne' hx hmark (rescaledIterate_zero c r j n)
    have hb := (le_cutoffTime_iff c r δ n (j n) hc.2 (hr.1 n) hδ).mp hn.1.2.1
    have hb' : δ * r n ≤ (b c (j n)).toReal := by
      have hfin := b_finite c hn.1.1
      simpa [ENNReal.toReal_ofReal (mul_nonneg hδ.le (hr.1 n).le)] using
        ENNReal.toReal_mono hfin.ne hb
    have hsmall (z : ℂ) (hz : z ∈ ball (0 : ℂ) k) :
        k ≤ ‖rescaledIterate c r j n z‖ := by
      have hmax := (mul_le_mul_of_nonneg_left hb' hκ.le).trans
        (hav (j n) (j n) hn.1.1 le_rfl ((r n : ℂ) * z))
      have hz' : (r n) * ‖z‖ < k * r n := by
        rw [mul_comm k]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (hr.1 n)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, ← mul_assoc] at hmax
      have hle := (le_max_iff.mp hmax).resolve_left (not_le_of_gt hz')
      change k ≤ ‖(f c)^[j n] ((r n : ℂ) * z) / (r n : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]
      exact hle
    exact marked_inverse_forward_bounds hc (hr.1 n) hn.1.1 hB hk hk ht
      (rescaledIterate_zero c r j n) (hnorm (ball_subset_closedBall hx))
      (fun y hy => mem_ball_zero_iff.mpr
        ((hnorm (ball_subset_closedBall (hsub hy))).trans_lt (by linarith)))
      hsmall ⟨⟨isOpen_ball, fun z hz => hJu.1.2 _ (hsub hz)⟩, hJu.2.mono hsub⟩
      hJx (fun z hz => hinv (hsub hz))
  have hDom : D12Complex.IsDomain (ball (0 : ℂ) ρ) :=
    ⟨⟨0, mem_ball_self hρ⟩, isOpen_ball, (convex_ball 0 ρ).isPreconnected⟩
  let A := {z : ℂ | L ≤ ‖z‖ ∧ ‖z‖ ≤ C}
  have hAc : IsCompact A := by
    apply (isCompact_closedBall (0 : ℂ) C).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hA0 : (0 : ℂ) ∉ A := fun h => (not_le_of_gt hL) (by simpa using h.1)
  obtain ⟨G, hGu, hG0, _, hconv⟩ := koebe_marked_ultralimit U (fun _ => ball 0 ρ)
    (ball 0 ρ) (rescaledIterate c r j) (fun _ => 0) 0 (closedBall w R) A hDom
    (mem_ball_self hρ) tendsto_const_nhds (isCompact_closedBall _ _) hAc hA0
    (by
      filter_upwards [hF, hmarked] with n hf hm
      exact ⟨hf.1, (rescaledIterate_zero c r j n).symm ▸ hm, hf.2⟩)
    (fun _ _ hsub => Eventually.of_forall fun _ => hsub)
  have hconv' : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 ρ)
      (rescaledIterate c r j) G :=
    ⟨hconv.1, Eventually.of_forall (holomorphic_rescaled c r j),
      fun _ hK hsub => ⟨Eventually.of_forall fun _ => subset_univ _, (hconv.2.2 hK hsub).2⟩⟩
  have hGp : G 0 = p := by
    let : NeBot (freeFilter U) := U.1.neBot
    exact tendsto_nhds_unique (orbit_tendsto_of_rescaledIterate_limit_at_zero hconv'
      (mem_ball_self hρ)) htp
  exact ⟨j, p, ρ, G, (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc.2 hr).mpr
    ⟨δ, hδ, hfirst.mono fun _ h => h.1.2.1⟩,
    hfirst.mono (fun _ hn => hn.1.1), hpR, hρ, hGu, hGp, hconv'⟩

/-- Under cutoff countability, effective first visits give arbitrarily
small nonzero values of univalent limit germs at zero. -/
theorem exists_small_effective_germ_conditional
    (hcount : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type) :
    Specs.YeChenExp.MNoClusterEffectiveGerms.exists_small_effective_germ_type := by
  have htriple := no_three_marked_orbits_of_accumulation accumulation_at_zero
  have havoid := disk_avoidance_of_no_three_marked_orbits htriple
  have hadj := adjacent_return_bound_of_avoidance havoid htriple
  have hstar := singularCandidateSet_accumulation_of_adjacent hadj
  intro c μ U r hc hr ε hε
  obtain ⟨w, ⟨hwε, hwS⟩, hw0⟩ := accPt_iff_nhds.mp (hstar c μ U r hc hr).2.2
    (ball 0 ε) (ball_mem_nhds _ hε)
  have hwUnion : w ∈ ⋃ δ : Specs.YeChenExp.MSingularSet.PositiveRational,
      cutoffSingularSet c U r (δ.1 : ℝ) :=
    (mem_insert_iff.mp hwS).resolve_left hw0
  obtain ⟨δ, hwδ⟩ := mem_iUnion.mp hwUnion
  have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
  obtain ⟨R, hR, h0R, hsmall, hdisj⟩ :=
    small_disk_with_sphere_disjoint ((hcount c μ U r hc hr).2.1 _ hδ)
      hw0 (mem_ball_zero_iff.mp hwε)
  obtain ⟨j, p, ρ, G, hj, hjpos, hp, hρ, hGu, hGp, hconv⟩ :=
    first_visit_effective_germ havoid hc hr hδ hR h0R ⟨w, mem_ball_self hR, hwδ⟩ hdisj
  have hp0 : p ≠ 0 := fun heq => h0R (heq ▸ ball_subset_closedBall hp)
  refine ⟨j, ρ, G, hj, hjpos, hρ, hGu.2, ?_, ?_, hconv⟩
  · rw [hGp]
    exact norm_pos_iff.mpr hp0
  · rw [hGp]
    exact mem_ball_zero_iff.mp (hsmall hp)

end YeChenExp

theorem _root_.«YeChenExp».«exists_small_effective_germ» : _root_.«Specs».«YeChenExp».«MNoClusterEffectiveGerms».«exists_small_effective_germ_type» :=
  @_root_.«YeChenExp».«exists_small_effective_germ_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)

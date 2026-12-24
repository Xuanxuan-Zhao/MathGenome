import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Dynamics.PeriodicPts.Lemmas
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordCommute
noncomputable section

open Filter Function Metric Set
open scoped Topology BigOperators

namespace YeChenExp

open Specs.YeChenExp
open LRecordCommute LRecordZeros Limits

private theorem smallDisplacement_fixes_finset {A : ℂ → ℂ} {Z : Finset ℂ} {N : ℕ}
    (hcard : Z.card = N) (hn : 0 < N)
    (hmaps : ∀ z ∈ Z, A z ∈ Z)
    (hclose : ∀ x ∈ Z, ∀ y ∈ Z,
      ‖(A y - y) - (A x - x)‖ ≤ (1 / (2 * (N.factorial : ℝ))) * ‖y - x‖) :
    ∀ z ∈ Z, A z = z := by
  classical
  let k := N.factorial
  let ε : ℝ := 1 / (2 * k)
  have hk : 0 < k := Nat.factorial_pos _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : 0 ≤ ε := by positivity
  have hhalf : ε * (k : ℝ) = 1 / 2 := by dsimp [ε]; field_simp
  have hεlt : ε < 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  let B : Z → Z := fun z => ⟨A z, hmaps z z.property⟩
  have hinj : Injective B := by
    intro x y heq
    have hxy : A (x : ℂ) = A (y : ℂ) := congrArg Subtype.val heq
    have H := hclose x x.property y y.property
    have he : A (y : ℂ) - (y : ℂ) - (A (x : ℂ) - (x : ℂ)) = -((y : ℂ) - x) := by
      rw [hxy]; ring
    rw [he, norm_neg] at H
    change ‖(y : ℂ) - x‖ ≤ ε * ‖(y : ℂ) - x‖ at H
    apply Subtype.ext
    by_contra hne
    have hp : 0 < ‖(y : ℂ) - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne h.symm))
    nlinarith
  have hper (z : Z) : B^[k] z = z := by
    have hh := (mem_periodicPts_iff_isPeriodicPt_factorial_card (f := B)).mp
      (hinj.mem_periodicPts z)
    simpa [IsPeriodicPt, IsFixedPt, Fintype.card_coe, hcard, k] using hh
  have hsem : Semiconj (Subtype.val : Z → ℂ) B A := fun _ => rfl
  obtain ⟨x, hx, hmax⟩ := Z.exists_max_image (fun z => ‖A z - z‖)
    (Finset.card_pos.mp (hcard ▸ hn))
  let M := ‖A x - x‖
  have hM : 0 ≤ M := norm_nonneg _
  let p (i : ℕ) := A^[i] x
  have hpZ (i : ℕ) : p i ∈ Z := by
    change A^[i] (↑(⟨x, hx⟩ : Z) : ℂ) ∈ Z
    rw [← hsem.iterate_right i ⟨x, hx⟩]
    exact (B^[i] ⟨x, hx⟩).property
  have hp0 : p 0 = x := rfl
  have hpS (i : ℕ) : p (i + 1) = A (p i) := iterate_succ_apply' _ _ _
  have hpk : p k = x := by
    change A^[k] (↑(⟨x, hx⟩ : Z) : ℂ) = x
    rw [← hsem.iterate_right k ⟨x, hx⟩, hper]
  have hlen (i : ℕ) : ‖p i - x‖ ≤ (i : ℝ) * M := by
    induction i with
    | zero => simp [hp0]
    | succ i ih =>
      calc
        ‖p (i + 1) - x‖ ≤ ‖p (i + 1) - p i‖ + ‖p i - x‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ M + (i : ℝ) * M := add_le_add (by rw [hpS]; exact hmax _ (hpZ i)) ih
        _ = (↑(i + 1) : ℝ) * M := by push_cast; ring
  have herr (i : ℕ) (hi : i ≤ k) :
      ‖(p i - x) - i • (A x - x)‖ ≤ (i : ℝ) * (M / 2) := by
    induction i with
    | zero => simp [hp0]
    | succ i ih =>
      have hb := hclose x hx (p i) (hpZ i)
      change ‖(A (p i) - p i) - (A x - x)‖ ≤ ε * ‖p i - x‖ at hb
      have hbound : ‖(p (i + 1) - p i) - (A x - x)‖ ≤ M / 2 := by
        rw [hpS]
        have hi' : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
        calc
          _ ≤ ε * ‖p i - x‖ := hb
          _ ≤ ε * ((i : ℝ) * M) := mul_le_mul_of_nonneg_left (hlen i) hε
          _ ≤ ε * ((k : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi' hM) hε
          _ = M / 2 := by rw [← mul_assoc, hhalf]; ring
      have he : (p (i + 1) - x) - (i + 1) • (A x - x) =
          ((p (i + 1) - p i) - (A x - x)) + ((p i - x) - i • (A x - x)) := by
        rw [succ_nsmul]; abel
      rw [he]
      exact (norm_add_le _ _).trans (by
        push_cast
        linarith [ih (by omega)])
  have hzero := herr k le_rfl
  rw [hpk, sub_self, zero_sub, norm_neg, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hzero
  change (k : ℝ) * M ≤ (k : ℝ) * (M / 2) at hzero
  have hM0 : M = 0 := by nlinarith
  intro z hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm ((hmax z hz).trans hM0.le) (norm_nonneg _)

private theorem differentiableAt_recordForward (c : ℂ) (r e : ℝ) (a : ℂ) (j : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (recordForward c r e a j) z := by
  have hf : Differentiable ℂ (Exp.f c) := by unfold Exp.f; fun_prop
  unfold recordForward Scales.rescaledIterate
  exact (((hf.iterate j).differentiableAt.comp _ (by fun_prop)).div_const _ |>.sub_const _).div_const _

private theorem deriv_recordForward (c : ℂ) (r e : ℝ) (a : ℂ) (j : ℕ) (z : ℂ)
    (hr : r ≠ 0) (he : e ≠ 0) :
    deriv (recordForward c r e a j) z =
      Exp.multiplier c j ((r : ℂ) * (a + (e : ℂ) * z)) := by
  have hf : Differentiable ℂ (Exp.f c) := by unfold Exp.f; fun_prop
  have hlin : HasDerivAt (fun w : ℂ => (r : ℂ) * (a + (e : ℂ) * w))
      ((r : ℂ) * (e : ℂ)) z := by
    simpa using (((hasDerivAt_id z).const_mul (e : ℂ)).const_add a).const_mul (r : ℂ)
  have H := (((((hf.iterate j).differentiableAt.hasDerivAt.comp z hlin).div_const
    (r : ℂ)).sub_const a).div_const (e : ℂ)).deriv
  unfold recordForward Scales.rescaledIterate Exp.multiplier
  simp only [Function.comp_apply] at H
  rw [H]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
  field_simp

private theorem recordFixed_simple {c : ℂ} {r e : ℝ} {a z : ℂ} {j : ℕ}
    {G : ℂ → ℂ} {R : ℝ} (hr : r ≠ 0) (he : e ≠ 0) (hj : 0 < j)
    (hrep : ∀ (p : ℕ) (z : ℂ), Exp.PeriodicPoint c p z → Exp.Repelling c p z)
    (hz : z ∈ ball 0 R) (hd : DifferentiableAt ℂ G z)
    (hinv : EqOn (recordForward c r e a j ∘ G) id (ball 0 R))
    (hfix : G z = z) : deriv G z ≠ 1 := by
  have hfwd : recordForward c r e a j z = z := by
    simpa only [Function.comp_apply, hfix, id_eq] using hinv hz
  have hperiod : Exp.PeriodicPoint c j ((r : ℂ) * (a + (e : ℂ) * z)) := by
    refine ⟨hj, ?_⟩
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
    unfold recordForward Scales.rescaledIterate at hfwd
    rw [div_eq_iff heC, sub_eq_iff_eq_add, div_eq_iff hrC] at hfwd
    convert hfwd using 1
    ring
  have hder := ((differentiableAt_recordForward c r e a j (G z)).hasDerivAt.comp z
    hd.hasDerivAt).deriv
  have hiden : deriv (recordForward c r e a j ∘ G) z = 1 := by
    have heq : recordForward c r e a j ∘ G =ᶠ[𝓝 z] id :=
      (isOpen_ball.eventually_mem hz).mono (fun w hw => hinv hw)
    rw [heq.deriv_eq, deriv_id']
  intro h
  rw [hder, hfix, h, mul_one, deriv_recordForward c r e a j z hr he] at hiden
  simpa [hiden] using (hrep _ _ hperiod).2


private theorem uniform_norm_sub {F : Filter (ℕ × ℕ)} {G : (ℕ × ℕ) → ℂ → ℂ}
    {g : ℂ → ℂ} {K : Set ℂ} (h : TendstoUniformlyOn G g F K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in F, ∀ z ∈ K, ‖G p z - g z‖ < ε :=
  (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun _ hp z hz => by
    simpa only [dist_comm (g z), dist_eq_norm] using hp z hz

private theorem compact_norm_lower {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hne : ∀ z ∈ K, f z ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, b ≤ ‖f z‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hf.norm
  exact ⟨‖f x‖, norm_pos_iff.mpr (hne x hx), fun z hz => hmin hz⟩

private def cancelledQuotient (f B : ℂ → ℂ) (z : ℂ) : ℂ :=
  if f z = 0 then deriv B z / deriv f z else B z / f z

private theorem differentiableAt_cancelledQuotient {f B : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hB : AnalyticAt ℂ B z)
    (hzero : f z = 0 → B z = 0 ∧ deriv f z ≠ 0) :
    DifferentiableAt ℂ (cancelledQuotient f B) z := by
  by_cases hz : f z = 0
  · obtain ⟨hBz, hfz⟩ := hzero hz
    -- The divided differences are differentiable near the common zero.
    have hlocal : ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
        DifferentiableOn ℂ f W ∧ DifferentiableOn ℂ B W := by
      obtain ⟨W, hW, hzW, hdiff⟩ := _root_.eventually_nhds_iff.mp
        (hf.eventually_analyticAt.and hB.eventually_analyticAt)
      exact ⟨W, hzW, hdiff, fun w hw => (hW w hw).1.differentiableAt.differentiableWithinAt,
        fun w hw => (hW w hw).2.differentiableAt.differentiableWithinAt⟩
    obtain ⟨W, hW, hzW, hfW, hBW⟩ := hlocal
    have hWn := hW.mem_nhds hzW
    have hf' := ((Complex.differentiableOn_dslope hWn).2 hfW).differentiableAt hWn
    have hB' := ((Complex.differentiableOn_dslope hWn).2 hBW).differentiableAt hWn
    have hfn : ∀ᶠ w in 𝓝 z, dslope f z w ≠ 0 :=
      hf'.continuousAt.eventually_ne (by simpa [dslope_same] using hfz)
    refine (hB'.div hf' (by simpa [dslope_same] using hfz)).congr_of_eventuallyEq ?_
    filter_upwards [hfn] with w hw
    by_cases he : w = z
    · subst w
      simp [cancelledQuotient, hz, dslope_same]
    · have hwf : f w ≠ 0 := by
        intro H
        exact hw (by simp [dslope_of_ne f he, slope, hz, H])
      change cancelledQuotient f B w = dslope B z w / dslope f z w
      simp only [cancelledQuotient, ite_eq_right hwf, dslope_of_ne _ he, slope, hz, hBz,
        vsub_eq_sub, sub_zero, smul_eq_mul]
      field_simp [sub_ne_zero.mpr he, hwf]
  · refine (hB.differentiableAt.div hf.differentiableAt hz).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_ne hz] with w hw
    simp [cancelledQuotient, hw]

private theorem recordZeroControl_on_disk {F : Filter (ℕ × ℕ)} [F.NeBot]
    {s R : ℝ} {G A : (ℕ × ℕ) → ℂ → ℂ} {g : ℂ → ℂ}
    (hs : 0 < s) (hsR : s ≤ R)
    (hg : D12Complex.HolomorphicOn (ball 0 R) g) (hg0 : g 0 = 0)
    (hne : ¬ EqOn g id (ball 0 R))
    (hG : CompactConvergesOn F (fun _ => ball 0 R) (ball 0 R) G g)
    (hA : CompactConvergesOn F (fun _ => ball 0 s) (ball 0 s) A id)
    (hAh : ∀ p, Differentiable ℂ (A p))
    (hGh : ∀ᶠ p in F, D12Complex.HolomorphicOn (ball 0 R) (G p))
    (hcomm : ∀ᶠ p in F, EqOn (A p ∘ G p) (G p ∘ A p) (ball 0 s))
    (hsimple : ∀ᶠ p in F, ∀ z ∈ ball 0 R, G p z = z → deriv (G p) z ≠ 1) :
    RecordZeroControl F s G A g := by
  classical
  let f : ℂ → ℂ := fun z => g z - z
  let fG (p : ℕ × ℕ) (z : ℂ) := G p z - z
  let B (p : ℕ × ℕ) (z : ℂ) := A p z - z
  have hR : 0 < R := hs.trans_le hsR
  have h0R : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hfa : AnalyticOnNhd ℂ f (ball 0 R) :=
    (show DifferentiableOn ℂ f (ball 0 R) from fun z hz =>
      ((hg.2 z hz).sub differentiableAt_id).differentiableWithinAt).analyticOnNhd isOpen_ball
  have hnotop : analyticOrderAt f 0 ≠ ⊤ := by
    intro H
    apply hne
    have hEq := hfa.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ))) isPreconnected_ball h0R (analyticOrderAt_eq_top.mp H)
    exact fun z hz => sub_eq_zero.mp (hEq hz)
  have hnz : analyticOrderAt f 0 ≠ 0 :=
    (hfa 0 h0R).analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr hg0)
  let N : ℕ := analyticOrderNatAt f 0
  have hN : 0 < N := by
    by_contra! H
    have he : N = 0 := Nat.eq_zero_of_le_zero H
    exact hnz (by rw [← Nat.cast_analyticOrderNatAt hnotop, show analyticOrderNatAt f 0 = 0 from he]; rfl)
  have hnear : ∀ᶠ z : ℂ in 𝓝[≠] 0, g z ≠ z := by
    rcases (hfa 0 h0R).eventually_eq_or_eventually_ne (analyticAt_const (v := (0 : ℂ))) with H | H
    · exact (hnotop (analyticOrderAt_eq_top.mpr H)).elim
    · exact H.mono fun z hz => sub_ne_zero.mp hz
  obtain ⟨δ, hδ, hisol⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  let t := min δ s / 2
  have ht : 0 < t := half_pos (lt_min hδ hs)
  have htδ : t < δ := (half_lt_self (lt_min hδ hs)).trans_le (min_le_left ..)
  have hts : t < s := (half_lt_self (lt_min hδ hs)).trans_le (min_le_right ..)
  have htR : t < R := hts.trans_le hsR
  have hctR : closedBall (0 : ℂ) t ⊆ ball 0 R := closedBall_subset_ball htR
  have hctS : closedBall (0 : ℂ) t ⊆ ball 0 s := closedBall_subset_ball hts
  have hist (z : ℂ) (hz : z ∈ closedBall 0 t) : g z = z ↔ z = 0 := by
    refine ⟨fun H => ?_, fun H => H.symm ▸ hg0⟩
    by_contra hn
    exact (hisol (closedBall_subset_ball htδ hz) (by simpa using hn)) H
  have hfc : ContinuousOn f (closedBall 0 t) :=
    fun z hz => ((hg.2 z (hctR hz)).sub differentiableAt_id).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hbnd⟩ := compact_norm_lower (isCompact_sphere (0 : ℂ) t)
    (hfc.mono sphere_subset_closedBall) (fun z hz => by
      intro hz0
      have := (hist z (sphere_subset_closedBall hz)).mp (sub_eq_zero.mp hz0)
      subst z
      exact ht.ne' ((dist_self (0 : ℂ)).symm.trans (mem_sphere.mp hz)).symm)
  have hUG := (hG (isCompact_closedBall (0 : ℂ) t) hctR).2
  have hUA := (hA (isCompact_closedBall (0 : ℂ) t) hctS).2
  have hGh' : ∀ᶠ p in F, D12Complex.HolomorphicOn (ball 0 R) (fG p) :=
    hGh.mono fun p hp => ⟨isOpen_ball, fun z hz => (hp.2 z hz).sub differentiableAt_id⟩
  have hdiff : ∀ᶠ p in F, ∀ z ∈ sphere 0 t, ‖fG p z - f z‖ < b / 2 := by
    filter_upwards [uniform_norm_sub hUG (half_pos hb)] with p hp z hz
    simpa [fG, f, sub_sub_sub_cancel_right] using hp z (sphere_subset_closedBall hz)
  have hbound : ∀ᶠ p in F, ∀ z ∈ sphere 0 t, b / 2 ≤ ‖fG p z‖ := by
    filter_upwards [hdiff] with p hp z hz
    have htri : ‖f z‖ ≤ ‖f z - fG p z‖ + ‖fG p z‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (f z) (fG p z) 0
    have htri' : ‖f z‖ ≤ ‖fG p z - f z‖ + ‖fG p z‖ :=
      (norm_sub_rev (fG p z) (f z)).symm ▸ htri
    linarith [hp z hz, hbnd z hz]
  let IsZeros (p : ℕ × ℕ) (Z : Finset ℂ) : Prop :=
    Z.card = N ∧ ∀ z, z ∈ Z ↔ z ∈ ball 0 t ∧ G p z = z
  have hex : ∀ᶠ p in F, ∃ Z, IsZeros p Z := by
    filter_upwards [hdiff, hGh', hGh, hsimple] with p hp hph hpG hps
    have hfh : D12Complex.HolomorphicOn (ball 0 R) f :=
      ⟨isOpen_ball, fun z hz => (hg.2 z hz).sub differentiableAt_id⟩
    obtain ⟨_, S, T, hS, hT, hsum⟩ :=
      D12Complex.Rouche.circle (ball 0 R) 0 t f (fG p) ht hfh hph hctR
        (fun z hz => (hp z hz).trans_le ((half_le_self hb.le).trans (hbnd z hz)))
    have hS' : S = {0} := by
      ext z
      rw [hS, Finset.mem_singleton]
      exact ⟨fun ⟨hz, he⟩ => (hist z (ball_subset_closedBall hz)).mp (sub_eq_zero.mp he),
        fun hz => hz.symm ▸ ⟨mem_ball_self ht, sub_eq_zero.mpr hg0⟩⟩
    have hT' (z : ℂ) : z ∈ T ↔ z ∈ ball 0 t ∧ G p z = z := by
      simp only [hT, fG, sub_eq_zero]
    have horder (z : ℂ) (hz : z ∈ T) : analyticOrderNatAt (fG p) z = 1 := by
      obtain ⟨hz', he⟩ := (hT' z).mp hz
      have hzR := hctR (ball_subset_closedBall hz')
      have hd : AnalyticAt ℂ (fG p) z := (show DifferentiableOn ℂ (fG p) (ball 0 R) from
        fun w hw => (hph.2 w hw).differentiableWithinAt).analyticOnNhd isOpen_ball z hzR
      have hGdiff := hpG.2 z hzR
      have hder : deriv (fG p) z ≠ 0 := by
        rw [show deriv (fG p) z = deriv (G p) z - 1 from
          (hGdiff.hasDerivAt.sub (hasDerivAt_id z)).deriv]
        exact sub_ne_zero.mpr (hps z hzR he)
      have ho := hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (sub_eq_zero.mpr he) hder
      simp [analyticOrderNatAt, ho]
    refine ⟨T, ?_, hT'⟩
    rw [hS', Finset.sum_singleton, Finset.sum_congr rfl horder, Finset.sum_const, smul_eq_mul,
      mul_one] at hsum
    exact hsum.symm
  let Z (p : ℕ × ℕ) : Finset ℂ := if h : ∃ Z, IsZeros p Z then h.choose else ∅
  have hZ : ∀ᶠ p in F, IsZeros p (Z p) :=
    hex.mono fun p hp => by simp only [Z, dite_eq_left hp]; exact hp.choose_spec
  have hshrink (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in F, ∀ z ∈ Z p, ‖z‖ < ε := by
    let K := closedBall (0 : ℂ) t \ ball 0 ε
    have hK : IsCompact K := isCompact_closedBall _ _ |>.diff isOpen_ball
    obtain ⟨b', hb', hbnd'⟩ := compact_norm_lower hK (hfc.mono sdiff_subset)
      (fun z hz he => hz.2 (by
        have hez := (hist z hz.1).mp (sub_eq_zero.mp he)
        subst z
        exact mem_ball_self hε))
    filter_upwards [hZ, uniform_norm_sub hUG hb'] with p hp hpu z hz
    obtain ⟨hzt, hfix⟩ := (hp.2 z).mp hz
    by_contra! hge
    have hzK : z ∈ K := ⟨ball_subset_closedBall hzt, by simpa [mem_ball_zero_iff] using hge⟩
    have H := hpu z hzK.1
    have He : G p z - g z = -f z := by rw [hfix]; simp [f]
    rw [He, norm_neg] at H
    exact (not_lt_of_ge (hbnd' z hzK)) H
  have hAloc : TendstoLocallyUniformlyOn A id F (ball (0 : ℂ) s) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
      (fun K hKs hK => (hA hK hKs).2)
  have hAd := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hAloc.deriv (Eventually.of_forall fun p => (hAh p).differentiableOn) isOpen_ball)
    (closedBall 0 t) hctS (isCompact_closedBall 0 t)
  have hfixes : ∀ᶠ p in F, ∀ z ∈ Z p, A p z = z := by
    let ε : ℝ := 1 / (2 * (N.factorial : ℝ))
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hZ, hcomm, hshrink (t / 2) (half_pos ht),
      uniform_norm_sub hUA (half_pos ht), uniform_norm_sub hAd hε] with p hp hpc hpz hpa hpd
    apply smallDisplacement_fixes_finset hp.1 hN
    · intro z hz
      obtain ⟨hz', hfz⟩ := (hp.2 z).mp hz
      apply (hp.2 (A p z)).mpr
      refine ⟨?_, ?_⟩
      · have Hd := hpa z (ball_subset_closedBall hz')
        have Hz := hpz z hz
        rw [mem_ball_zero_iff]
        simpa only [sub_add_cancel] using
          (norm_add_le (A p z - z) z).trans_lt (by simpa using add_lt_add Hd Hz)
      · simpa only [Function.comp_apply, hfz] using (hpc (hctS (ball_subset_closedBall hz'))).symm
    · intro x hx y hy
      have hxd := ball_subset_closedBall ((hp.2 x).mp hx).1
      have hyd := ball_subset_closedBall ((hp.2 y).mp hy).1
      exact (convex_closedBall (0 : ℂ) t).norm_image_sub_le_of_norm_deriv_le
        (f := B p) (fun w _ => (hAh p w).sub differentiableAt_id)
        (fun w hw => by
          have H := hpd w hw
          rw [show deriv (B p) w = deriv (A p) w - 1 from
            ((hAh p w).hasDerivAt.sub (hasDerivAt_id w)).deriv]
          simpa only [Function.comp_apply, deriv_id'] using H.le) hxd hyd
  let H (p : ℕ × ℕ) := cancelledQuotient (fG p) (B p)
  have hH : ∀ᶠ p in F, (∀ z ∈ Z p, deriv (G p) z ≠ 1 ∧ A p z = z) ∧
      (∀ z ∈ closedBall (0 : ℂ) t, DifferentiableAt ℂ (H p) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) t, H p z * fG p z = B p z) := by
    filter_upwards [hZ, hsimple, hfixes, hbound, hGh, hGh'] with p hp hps hpf hpb hph hph'
    have hroot (z : ℂ) (hz : z ∈ closedBall 0 t) (he : fG p z = 0) : z ∈ Z p := by
      apply (hp.2 z).mpr
      refine ⟨?_, sub_eq_zero.mp he⟩
      rw [mem_ball, ← not_le]
      intro hn
      have hzs : z ∈ sphere (0 : ℂ) t := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) hn)
      have := hpb z hzs
      rw [he, norm_zero] at this
      linarith
    have hvan (z : ℂ) (hz : z ∈ closedBall 0 t) (he : fG p z = 0) : B p z = 0 :=
      sub_eq_zero.mpr (hpf z (hroot z hz he))
    refine ⟨fun z hz => ⟨hps z (hctR (ball_subset_closedBall ((hp.2 z).mp hz).1))
      ((hp.2 z).mp hz).2, hpf z hz⟩, ?_, ?_⟩
    · intro z hz
      apply differentiableAt_cancelledQuotient
        ((show DifferentiableOn ℂ (fG p) (ball 0 R) from
          fun w hw => (hph'.2 w hw).differentiableWithinAt).analyticOnNhd isOpen_ball z (hctR hz))
        ((show Differentiable ℂ (B p) from (hAh p).sub differentiable_id).analyticAt z)
      intro he
      refine ⟨hvan z hz he, ?_⟩
      rw [show deriv (fG p) z = deriv (G p) z - 1 from
        ((hph.2 z (hctR hz)).hasDerivAt.sub (hasDerivAt_id z)).deriv]
      exact sub_ne_zero.mpr (hps z (hctR hz) (sub_eq_zero.mp he))
    · intro z hz
      by_cases he : fG p z = 0
      · simp [he, hvan z hz he]
      · simp [H, cancelledQuotient, he]
  refine ⟨t, N, Z, H, ht, hts, hN, rfl, hist, ?_, hshrink, ?_⟩
  · filter_upwards [hZ, hH] with p hp hh
    exact ⟨hp.1, hp.2, hh.1, ⟨isOpen_ball, fun z hz => hh.2.1 z (ball_subset_closedBall hz)⟩,
      fun z hz => (hh.2.1 z hz).continuousAt.continuousWithinAt, hh.2.2⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hH, hbound, uniform_norm_sub hUA (show 0 < ε / 2 * (b / 2) by positivity)]
      with p hh hb' hpa z hz
    have hboundary : ∀ w ∈ frontier (ball (0 : ℂ) t), ‖H p w‖ ≤ ε / 2 := by
      rw [frontier_ball _ ht.ne']
      intro w hw
      have hwc := sphere_subset_closedBall hw
      have hprod := congrArg norm (hh.2.2 w hwc)
      rw [norm_mul] at hprod
      have hle := hb' w hw
      have Hlt : ‖H p w‖ * ‖fG p w‖ < ε / 2 * (b / 2) := by
        rw [hprod]
        exact hpa w hwc
      nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (H p w))]
    have hcont : DiffContOnCl ℂ (H p) (ball (0 : ℂ) t) :=
      ⟨fun w hw => (hh.2.1 w (ball_subset_closedBall hw)).differentiableWithinAt,
        fun w hw => (hh.2.1 w (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
    have Hz := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcont hboundary
      (by rwa [closure_ball _ ht.ne'])
    simpa only [dist_zero_left] using Hz.trans_lt (half_lt_self hε)


/-- The fixed-point and quotient step, conditional on exact closest-return commutation. -/
theorem closestReturnZeroControl_conditional
    (commutes : closestReturnCommutes_type) : closestReturnZeroControl_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx V l u
  dsimp only
  intro hl hdisp hu
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hgood, hzero, hg, hG, hD, hA, hcomm⟩ :=
    commutes hreg hΓ hr hE hα hν m hx V l u hl hdisp hu
  refine ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hgood, hzero, hg, hG, hD, hA, hcomm, ?_⟩
  intro hne
  have : (freeFilter U).NeBot := U.1.neBot
  have : (freeFilter V).NeBot := V.1.neBot
  have : (jointFilter (freeFilter V) (freeFilter U)).NeBot := by
    refine ⟨fun he => ?_⟩
    have hfalse : ∀ᶠ (_ : ℕ × ℕ) in jointFilter (freeFilter V) (freeFilter U), False := by
      simp [he]
    exact (eventually_curry_iff.mp hfalse).exists.choose_spec.exists.choose_spec
  have hg0 : g 0 = 0 := by
    have hzR : (0 : ℂ) ∈ Base.disk 0 R := mem_ball_self (hs.trans_le hsR)
    exact tendsto_nhds_unique
      (((hG isCompact_singleton (singleton_subset_iff.mpr hzR)).2).tendsto_at (mem_singleton 0))
      hzero
  apply recordZeroControl_on_disk hs hsR hg hg0 hne hG hA
  · intro p z
    apply differentiableAt_recordForward
  · exact hgood.mono fun p hp => hp.2.2.2.1.1
  · exact hcomm.mono fun p hp z hz => (hp.2.1 hz).trans (hp.2.2 hz).symm
  · filter_upwards [hgood] with p hp z hz hzfix
    exact recordFixed_simple (hr.1 p.2).ne' hp.1.ne'
      (Nat.zero_lt_of_lt hp.2.2.1) hreg.1.2.2.1 hz
      (hp.2.2.2.1.1.2 z hz) hp.2.2.2.2.2 hzfix

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnZeroControl» : _root_.«Specs».«YeChenExp».«LRecordZeros».«closestReturnZeroControl_type» :=
  @_root_.«YeChenExp».«closestReturnZeroControl_conditional» (@_root_.«YeChenExp».«closestReturnCommutes»)

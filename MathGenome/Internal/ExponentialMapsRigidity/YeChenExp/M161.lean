import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M161
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MWidthTail
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffBound
noncomputable section

open Filter Function Set Metric
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M161 Specs.YeChenExp.MCutoffBound
open Specs.YeChenExp.CCrossing Specs.YeChenExp.CEnergyDef

private theorem ereal_ultralimit (U : FreeUltrafilter) (g : ℕ → ℝ) :
    ∃ L : EReal, Tendsto (fun n => (g n : EReal)) (freeFilter U) (𝓝 L) :=
  ⟨_, (U.1.map fun n => (g n : EReal)).le_nhds_lim⟩

open private central_riemann_for_energy energy_radius_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergy

/-- Transport the normalized return through the moving relative coordinate. -/
private theorem relative_return
    (l : Filter ℕ) (c : ℂ) (r e : ℕ → ℝ) (y : ℕ → ℕ → ℂ) (D : ℕ → ℕ)
    (hr : ∀ n, 0 < r n) {d : ℝ} (hd : 0 < d)
    (hone : ∀ᶠ n in l, e n = 1)
    {w : ℂ} (hw : w ≠ 0) (hlim : Tendsto (fun n => y n 0 / (r n : ℂ)) l (𝓝 w))
    (hmark' : Tendsto (fun n => relativeTerminalInv (y n 0) (y n (D n))) l (𝓝 0))
    (hforward : TendstoUniformlyOn
      (fun n z => Specs.YeChenExp.CWidthDef.affineForwardIterate c (D n)
        (relativeTerminal (y n 0)) (relativeTerminalInv (y n 0)) ((e n : ℂ) * z) / (e n : ℂ))
      id l (closedBall (0 : ℂ) d)) :
    Tendsto (fun n => y n (D n) / (r n : ℂ)) l (𝓝 w) ∧
    ∃ s : ℝ, 0 < s ∧
      Specs.YeChenExp.Limits.CompactConvergesOn l (fun _ => Set.univ)
        (Specs.YeChenExp.Base.disk w s) (rescaledIterate c r D) id := by
  let p := fun n => y n 0 / (r n : ℂ)
  have hp : Tendsto p l (𝓝 w) := hlim
  have hpn : ∀ᶠ n in l, p n ≠ 0 := hp.eventually (isOpen_ne.mem_nhds hw)
  constructor
  · have h := hp.mul (tendsto_const_nhds (x := (1 : ℂ)).add hmark')
    rw [add_zero, mul_one] at h
    apply h.congr'
    filter_upwards [hpn] with n hn
    have hy : y n 0 ≠ 0 := fun h => hn (by simp [p, h])
    change y n 0 / (r n : ℂ) * (1 + (y n (D n) - y n 0) / y n 0) = _
    have hrn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
    field_simp [hy, hrn]
    ring
  · let σ := min (d * ‖w‖ / 8) (‖w‖ / 4)
    have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hσ : 0 < σ := lt_min (by positivity) (by positivity)
    refine ⟨σ, hσ, fun K _ hK => ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩⟩
    apply TendstoUniformlyOn.mono _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hb := Metric.tendstoUniformlyOn_iff.mp hforward (ε / (2 * ‖w‖)) (by positivity)
    filter_upwards [hone, hpn, Metric.tendsto_nhds.mp hp σ hσ, hb] with n he1 hpn' hpclose hb'
    intro z hz
    have hrn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
    have hyn : y n 0 ≠ 0 := fun hz => hpn' (by simp [p, hz])
    have hσ₁ : σ ≤ d * ‖w‖ / 8 := min_le_left _ _
    have hσ₂ : σ ≤ ‖w‖ / 4 := min_le_right _ _
    have hpupper : ‖p n‖ ≤ 2 * ‖w‖ := by
      rw [dist_eq_norm] at hpclose
      have h := norm_add_le (p n - w) w
      rw [sub_add_cancel] at h
      linarith
    have hplower : ‖w‖ / 2 ≤ ‖p n‖ := by
      rw [dist_comm, dist_eq_norm] at hpclose
      have h := norm_add_le (w - p n) (p n)
      rw [sub_add_cancel] at h
      linarith
    let z' := (z - p n) / p n
    have hz' : z' ∈ closedBall (0 : ℂ) d := by
      have h := dist_triangle z w (p n)
      have hz₀ : dist z w < σ := hz
      rw [dist_comm w (p n)] at h
      have hdist : ‖z - p n‖ < 2 * σ := by rw [← dist_eq_norm]; linarith
      rw [mem_closedBall_zero_iff, show ‖z'‖ = ‖z - p n‖ / ‖p n‖ by exact norm_div ..]
      apply (div_le_iff₀ (norm_pos_iff.mpr hpn')).mpr
      linarith [mul_le_mul_of_nonneg_left hplower hd.le]
    have harg : relativeTerminal (y n 0) z' = (r n : ℂ) * z := by
      change y n 0 * (1 + z') = _
      dsimp [z', p]
      field_simp [hyn, hrn]
      ring
    have hdist := hb' z' hz'
    simp only [he1, Complex.ofReal_one, one_mul, div_one] at hdist
    change dist z' (relativeTerminalInv (y n 0) ((f c)^[D n]
      (relativeTerminal (y n 0) z'))) < ε / (2 * ‖w‖) at hdist
    rw [harg] at hdist
    change dist z' ((((f c)^[D n] ((r n : ℂ) * z)) - y n 0) / y n 0) <
      ε / (2 * ‖w‖) at hdist
    rw [dist_comm, dist_eq_norm] at hdist
    change dist z (rescaledIterate c r D n z) < ε
    rw [dist_comm, dist_eq_norm]
    have heq : rescaledIterate c r D n z - z = p n *
        ((((f c)^[D n] ((r n : ℂ) * z) - y n 0) / y n 0) - z') := by
      dsimp [z', p, rescaledIterate]
      field_simp
      ring
    rw [heq, norm_mul]
    calc
      _ ≤ (2 * ‖w‖) * ‖(((f c)^[D n] ((r n : ℂ) * z) - y n 0) / y n 0) - z'‖ :=
        mul_le_mul_of_nonneg_right hpupper (norm_nonneg _)
      _ < ε := (lt_div_iff₀' (by positivity)).mp hdist

/-- Lemma 16.1 conditional on the fixed and slowly varying cutoff estimates. -/
theorem width_drop_return_conditional (bound : cutoff_bound_type) (slow : slow_cutoff_type) :
    width_drop_return_type := by
  intro c μ Γ U r e x q m relative hreg hΓ hr l y u W hadm M κ C hM hκ hC hdata
    hterminal hbig hlower hdrop
  let : NeBot l := U.1.neBot
  have he : ∀ᶠ n in l, 0 < e n := hdata.mono fun _ hn => hn.2.2.1
  have hactive : ∀ᶠ n in l, relative = true →
      0 ∈ lagPiece c Γ (x n) (q n) (m n) 0 ∧ y n 0 ≠ 0 := by
    cases relative
    · exact Eventually.of_forall fun _ h => Bool.noConfusion h
    · have ht := (tendsto_atTop.1 hterminal) 1
      filter_upwards [hadm, ht] with n hn htn _
      refine ⟨?_, ?_⟩
      · by_contra h
        have hz := lagHeight_of_zero_not_mem c Γ (x n) (q n) (m n) 0 h
        change 1 ≤ (lagHeight c Γ (x n) (q n) (m n) 0).toReal at htn
        rw [hz, ENNReal.toReal_zero] at htn
        norm_num at htn
      · change (f c)^[q n - 0] (x n) ≠ 0
        rw [Nat.sub_zero]
        exact iterate_ne_zero hΓ.1 hn.1 (x n)
  have hwidth : ∀ᶠ n in l,
      (∀ j, 1 ≤ j → j ≤ q n → 0 < W n j) ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ q n → W n j ≤ W n i) := by
    filter_upwards [hadm, hactive] with n hn hact
    have hs := width_steps relative c Γ (x n) (q n) (m n) hΓ hn.2 hact
    cases relative
    · exact ⟨fun j _ hj => hs.1 j (Nat.zero_le j) hj,
        fun i j _ hij hj => hs.2.1 i j (Nat.zero_le i) hij hj⟩
    · exact ⟨hs.1, hs.2.1⟩
  let v (i : ℕ → ℕ) (n : ℕ) := W n (i n) / e n
  obtain ⟨L, hL⟩ := ereal_ultralimit U (v q)
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hbig
  have hL₀ : (0 : EReal) ≤ L := ge_of_tendsto hL (by
    filter_upwards [hwidth, he, hadm] with n hw hen hn
    exact_mod_cast (div_pos (hw.1 _ hn.1 le_rfl) hen).le)
  have hLK : L ≤ (K : EReal) := le_of_tendsto hL (by
    filter_upwards [hK, he, hwidth, hadm] with n hkn hen hw hn
    have hp := hw.1 _ hn.1 le_rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hen] at hkn
    exact_mod_cast (div_le_iff₀ hen).2 hkn)
  have hfin : (L.toReal : EReal) = L :=
    EReal.coe_toReal (hLK.trans_lt (EReal.coe_lt_top K)).ne
      ((EReal.bot_lt_coe 0).trans_le hL₀).ne'
  have hreal : Tendsto (v q) l (𝓝 L.toReal) := by
    apply EReal.tendsto_coe.mp
    rwa [hfin]
  obtain ⟨A₀, C₀, _, _, hbound⟩ := bound c μ Γ hreg hΓ
  obtain ⟨A, C', hA, _, hslow⟩ := slow c μ Γ hreg hΓ
  let N (δ : ℝ) (n : ℕ) := cutoffTime c r δ n
  have hN₁ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, 1 ≤ N δ n :=
    (hbound U r hr δ hδ).mono fun _ hn => hn.1
  have hNiff (δ : ℝ) (hδ : 0 < δ) (n i : ℕ) :
      i ≤ N δ n ↔ ENNReal.ofReal (δ * r n) ≤ b c i :=
    le_cutoffTime_iff c r δ n i hreg.2 (hr.1 n) hδ
  have hNeff (δ : ℝ) (hδ : 0 < δ) : N δ ∈ effectiveTimes c U r :=
    ⟨δ, hδ, Eventually.of_forall fun n => (hNiff δ hδ n _).mp le_rfl⟩
  obtain ⟨γ, hγ, hγlower⟩ := hlower
  -- In both cases the fixed cutoffs eventually bracket one common band.
  have bracket : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ L < (c₁ : EReal) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, N δ n < q n ∧ c₂ < v (N δ) n := by
    by_cases hz : L = 0
    · refine ⟨γ / 3, 2 * γ / 3, by linarith, by linarith, ?_, ?_⟩
      · rw [hz]
        exact_mod_cast (show 0 < γ / 3 by linarith)
      intro δ hδ
      have hNq : ∀ᶠ n in l, N δ n < q n := by
        change ∀ᶠ n in U.1, N δ n < q n
        by_contra hnot
        have hn := Ultrafilter.eventually_not.mpr hnot
        have hqeff : q ∈ effectiveTimes c U r :=
          ⟨δ, hδ, hn.mono fun n hn' => (hNiff δ hδ n _).mp (le_of_not_gt hn')⟩
        obtain ⟨Lq, hγq, hq⟩ := hγlower q hqeff (hadm.mono fun _ hn' => ⟨hn'.1, le_rfl⟩)
        have hEq := tendsto_nhds_unique hq hL
        rw [hEq, hz] at hγq
        exact hγ.not_ge (by exact_mod_cast hγq)
      obtain ⟨LN, hLNγ, hLN⟩ := hγlower (N δ) (hNeff δ hδ) (by
        filter_upwards [hN₁ δ hδ, hNq] with n hn hlt
        exact ⟨hn, hlt.le⟩)
      have hlt : ((2 * γ / 3 : ℝ) : EReal) < LN := (show
        ((2 * γ / 3 : ℝ) : EReal) < (γ : EReal) by exact_mod_cast (show 2 * γ / 3 < γ by linarith)).trans_le hLNγ
      filter_upwards [hNq, hLN.eventually_const_lt hlt] with n hn hw
      exact ⟨hn, EReal.coe_lt_coe_iff.mp hw⟩
    · have hstab : ¬ WidthTailStable U c Γ relative x q m r := by
        refine hdrop.resolve_left fun hc => hz ?_
        exact tendsto_nhds_unique hL (by simpa using EReal.tendsto_coe.mpr hc)
      change ¬ ∀ t : ℕ → ℕ, (∀ᶠ n in l, 1 ≤ t n ∧ t n ≤ q n) →
        Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) l (𝓝 0) →
        Tendsto (fun n => W n (q n) / W n (t n)) l (𝓝 1) at hstab
      push Not at hstab
      obtain ⟨t, ht, hbt, hratio⟩ := hstab
      obtain ⟨Lt, hLt⟩ := ereal_ultralimit U (v t)
      have hLtL : L ≤ Lt := le_of_tendsto_of_tendsto hL hLt (by
        filter_upwards [ht, he, hwidth] with n htn hen hw
        exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
          (hw.2 _ _ htn.1 htn.2 le_rfl) hen.le))
      have hstrict : L < Lt := by
        refine lt_of_le_of_ne hLtL fun heq => hratio ?_
        have htt : Tendsto (v t) l (𝓝 L.toReal) := by
          apply EReal.tendsto_coe.mp
          rwa [hfin, heq]
        have hrealNe : L.toReal ≠ 0 := fun h => hz (by simpa [h] using hfin.symm)
        have hdiv := hreal.div htt hrealNe
        rw [div_self hrealNe] at hdiv
        apply hdiv.congr'
        filter_upwards [he] with n hen
        dsimp [v]
        exact div_div_div_cancel_right₀ hen.ne' _ _
      obtain ⟨c₂, hc₂, hc₂t⟩ := EReal.exists_between_coe_real hstrict
      obtain ⟨c₁, hc₁, hc₁₂⟩ := EReal.exists_between_coe_real hc₂
      refine ⟨c₁, c₂, EReal.coe_lt_coe_iff.mp (hL₀.trans_lt hc₁),
        EReal.coe_lt_coe_iff.mp hc₁₂, hc₁, ?_⟩
      intro δ hδ
      have hbsmall := hbt.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)
      filter_upwards [hbsmall, hN₁ δ hδ, ht, he, hwidth, hLt.eventually_const_lt hc₂t]
        with n hb hn htn hen hw hwt
      have hNt : N δ n < t n := by
        apply lt_of_not_ge
        intro hh
        have hb' := (hNiff δ hδ n _).mp hh
        have hdivide := ENNReal.div_le_div_right hb' (ENNReal.ofReal (r n))
        have hrn : r n ≠ 0 := (hr.1 n).ne'
        rw [← ENNReal.ofReal_div_of_pos (hr.1 n), mul_div_cancel_right₀ _ hrn] at hdivide
        exact (not_lt_of_ge hdivide) hb
      exact ⟨hNt.trans_le htn.2, (EReal.coe_lt_coe_iff.mp hwt).trans_le
        (div_le_div_of_nonneg_right (hw.2 _ _ hn hNt.le htn.2) hen.le)⟩
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hLc₁, hbracket⟩ := bracket
  -- Let the cutoff shrink while retaining the bracket and the radius estimate.
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k) : 0 < δ k := by dsimp [δ]; positivity
  obtain ⟨k, _, hcut, hsmall⟩ := hslow U r hr δ hδ tendsto_one_div_add_atTop_nhds_zero_nat
    (fun k _ n => N (δ k) n < q n ∧ c₂ < v (N (δ k)) n)
    (fun k _ _ => hbracket (δ k) (hδ k))
  let t := fun n => N (δ (k n)) n
  have ht : ∀ᶠ n in l, 1 ≤ t n ∧ t n < q n ∧ c₂ < v t n ∧
      centralRadius c Γ (m n + t n) ≤ A * (b c (t n)).toReal :=
    hcut.mono fun n hn => ⟨hn.1, (hn.2.2.2 0 (Nat.zero_le _)).1,
      (hn.2.2.2 0 (Nat.zero_le _)).2, hn.2.1 (m n)⟩
  have hcentr (n i : ℕ) : PuzzlePieceDefined c Γ (m n + i) 0 :=
    recurs_centralOrbitAvoids hΓ hreg.2 (m n + i)
  let rStar := fun n => κ * r n
  have hrStar (n : ℕ) : 0 < rStar n := mul_pos hκ (hr.1 n)
  have hRadiusUpper (n i : ℕ) (hi : t n ≤ i)
      (hb : centralRadius c Γ (m n + t n) ≤ A * (b c (t n)).toReal) :
      0 ≤ centralRadius c Γ (m n + i) / rStar n ∧
      centralRadius c Γ (m n + i) / rStar n ≤ (A / κ) * ((b c (t n)).toReal / r n) := by
    have hp := conformalRadius_pos (central_riemann_for_energy hΓ (hcentr n i))
    have hmono := energy_radius_antitone hΓ (Nat.add_le_add_left hi (m n)) (hcentr n i)
    refine ⟨div_nonneg hp.le (hrStar n).le, ?_⟩
    calc
      _ ≤ (A * (b c (t n)).toReal) / rStar n :=
        div_le_div_of_nonneg_right (hmono.trans hb) (hrStar n).le
      _ = _ := by dsimp [rStar]; ring
  have hboundzero : Tendsto (fun n => (A / κ) * ((b c (t n)).toReal / r n)) l (𝓝 0) := by
    change Tendsto (fun n => (b c (t n)).toReal / r n) l (𝓝 0) at hsmall
    have hm := (tendsto_const_nhds (x := A / κ)).mul hsmall
    rwa [mul_zero] at hm
  -- The crossing supplies a whole interval with energy bounded below.
  let s : CrossingFamily := ⟨relative, fun _ => c, fun _ => Γ, x, q, m⟩
  have hfirst : ∀ i : ℕ, 1 ≤ i → s.first ≤ i := by
    cases relative <;> simp [s, CrossingFamily.first]
  have hWs (n i : ℕ) : s.width n i = W n i := by cases relative <;> rfl
  have hcross := width_crossing_of_small_radii l s t q e rStar c₁ c₂ hc₁ hc₁₂ (by
    filter_upwards [hadm, hactive, ht, hdata, hL.eventually_lt_const hLc₁] with n ha hac hn hd hq
    refine ⟨⟨hΓ, ha.2, hac⟩, ⟨hd.2.2.1, hfirst _ hn.1, hn.2.1, le_rfl, ?_, ?_⟩,
      hrStar n, ?_⟩
    · rw [hWs]
      exact (lt_div_iff₀ hd.2.2.1).mp hn.2.2.1
    · rw [hWs]
      exact (div_lt_iff₀ hd.2.2.1).mp (EReal.coe_lt_coe_iff.mp hq)
    · intro i hi
      obtain ⟨hti, hiq⟩ := Finset.mem_Ico.mp hi
      exact ⟨hcentr n i, hd.2.1 i (Finset.mem_Ico.mpr ⟨hn.1.trans hti, hiq⟩)⟩) (by
    intro ε hε
    filter_upwards [ht, hboundzero.eventually_le_const hε] with n hn hb i hi
    exact (hRadiusUpper n i (Finset.mem_Ico.mp hi).1 hn.2.2.2).2.trans hb)
  obtain ⟨_, a, j, haj, _, _, hE⟩ := hcross
  let c₃ := 3 * Real.log (c₂ / c₁)
  have hc₃ : 0 < c₃ := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hc₁).2 hc₁₂))
  have hEnergy : ∀ᶠ n in l, c₃ ≤ intervalEnergy c Γ (x n) (q n) (m n) (a n) (j n) := by
    exact hE.eventually_const_le (show c₃ < 6 * Real.log (c₂ / c₁) by dsimp [c₃] at hc₃ ⊢; linarith)
  have haRadius : Tendsto (fun n => centralRadius c Γ (m n + a n) / rStar n) l (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hboundzero
    · filter_upwards [ht, haj] with n hn ha
      exact (hRadiusUpper n (a n) ha.1.le hn.2.2.2).1
    · filter_upwards [ht, haj] with n hn ha
      exact (hRadiusUpper n (a n) ha.1.le hn.2.2.2).2
  obtain ⟨d, hd, hshift⟩ := shortShift relative M c₁ c₂ c₃ C hM hc₁ (hc₁.trans hc₁₂) hc₃ hC
  obtain ⟨h, I, D, hD, _, hback, hforward⟩ :=
    hshift l U.2 c Γ x q m a j e rStar (by
      filter_upwards [hadm, ht, haj, hdata, hEnergy] with n hn htn ha hh hEn
      have ha₁ := htn.1.trans ha.1.le
      refine ⟨⟨hΓ, hn.2, ha₁, ha.2.1, ha.2.2.1.le, hrStar n, ?_⟩,
        hcentr n _, hh.1, hh.2.2.1, hh.2.2.2, ?_, hEn⟩
      · intro i hi
        have hib := Finset.mem_Icc.mp hi
        exact hh.2.1 i (Finset.mem_Ico.mpr ⟨ha₁.trans hib.1, hib.2.trans_lt ha.2.2.1⟩)
      · intro i hi
        have hwi := (ha.2.2.2 i).mpr hi
        rw [hWs] at hwi
        cases relative <;> exact hwi.2.2) hterminal haRadius
  have hlag : ∀ᶠ n in l, 1 ≤ D n ∧ D n < q n ∧ D n ≤ j n ∧ c₁ ≤ v D n := by
    filter_upwards [hD, haj, hwidth, he] with n hn ha hw hen
    obtain ⟨_, _, _, _, hpair, _, _, hDp, _⟩ := hn
    have hj := Finset.mem_Icc.mp hpair
    have hDj : D n ≤ j n := by omega
    have hband := ((ha.2.2.2 _).mpr hpair).2.2.1
    rw [hWs] at hband
    exact ⟨hDp, hDj.trans_lt ha.2.2.1, hDj, (le_div_iff₀ hen).2
      (hband.trans (hw.2 _ _ hDp (by omega) (hj.2.trans ha.2.2.1.le)))⟩
  obtain ⟨LD, hLD⟩ := ereal_ultralimit U (v D)
  have hLD₁ : (c₁ : EReal) ≤ LD := ge_of_tendsto hLD (hlag.mono fun _ hn =>
    EReal.coe_le_coe_iff.mpr hn.2.2.2)
  let τinv := fun n => if relative then relativeTerminalInv (y n 0) else additiveTerminalInv (y n 0)
  have hmark : Tendsto (fun n => τinv n (y n (D n)) / (e n : ℂ)) l (𝓝 0) := by
    have hb := hback.tendsto_at (mem_closedBall_self hd.le)
    apply hb.congr'
    filter_upwards [hD, hlag] with n hn hl
    have heq := (hn.2.1 (D n) hl.2.2.1).2.1
    simp only [mul_zero, Specs.YeChenExp.CWidthDef.affineInverseBranch, comp_apply, heq]
    rfl
  refine ⟨D, ⟨⟨C, hC, hdata.mono fun _ hn => hn.2.2⟩,
    hlag.mono (fun _ hn => ⟨hn.1, hn.2.1⟩), ⟨L, LD, hLc₁.trans_le hLD₁, hL, hLD⟩,
    ?_, ?_⟩, ?_⟩
  · apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [he, Metric.tendsto_nhds.mp hmark ε hε] with n hen hn
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hen] at hn
    change ‖τinv n (y n (D n))‖ ≤ ε * ‖e n‖
    rw [Real.norm_eq_abs, abs_of_pos hen]
    exact ((div_lt_iff₀ hen).mp hn).le
  · refine ⟨d, hd, fun K hK hsub => ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩⟩
    exact hforward.mono (hsub.trans ball_subset_closedBall)
  · intro hrel hone w hw hlim
    subst relative
    have hmark' : Tendsto (fun n => relativeTerminalInv (y n 0) (y n (D n))) l (𝓝 0) := by
      apply hmark.congr'
      filter_upwards [hone] with n hn
      simp [τinv, hn]
    exact relative_return l c r e y D hr.1 hd hone hw hlim hmark' hforward

end YeChenExp

theorem _root_.«YeChenExp».«width_drop_return» : _root_.«Specs».«YeChenExp».«M161».«width_drop_return_type» :=
  @_root_.«YeChenExp».«width_drop_return_conditional» (@_root_.«YeChenExp».«cutoff_bound») (@_root_.«YeChenExp».«slow_cutoff»)

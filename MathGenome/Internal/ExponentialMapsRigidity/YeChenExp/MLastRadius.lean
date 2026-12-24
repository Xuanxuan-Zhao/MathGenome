import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLastRadius
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Mathlib.Order.Interval.Finset.SuccPred

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Set Function Filter Metric
open scoped ENNReal Topology

namespace YeChenExp

private theorem first_small_return {c : ℂ} (hrec : Recurs c) {s : ℝ} (hs : 0 < s)
    (hs₁ : s < (b c 1).toReal) :
    ∃ n : ℕ, 2 ≤ n ∧ b c n ≤ ENNReal.ofReal s ∧
      (∀ j < n, ENNReal.ofReal s < b c j) ∧ b c n = ENNReal.ofReal ‖a c n‖ := by
  have hex : ∃ n, b c n ≤ ENNReal.ofReal s :=
    ((hrec.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hs))).mono
      (fun _ hn => (mem_Iio.mp hn).le)).exists
  let n := Nat.find hex
  have hn : b c n ≤ ENNReal.ofReal s := Nat.find_spec hex
  have hbefore (j : ℕ) (hj : j < n) : ENNReal.ofReal s < b c j :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have hb₁ := b_finite c (n := 1) Nat.one_pos
    have hlt : ENNReal.ofReal s < b c 1 := by
      rw [← ENNReal.ofReal_toReal hb₁.ne] at ⊢
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs₁
    exact (not_le_of_gt hlt) ((b_antitone c (show n ≤ 1 by omega)).trans hn)
  refine ⟨n, hn₂, hn, hbefore, ?_⟩
  have he : b c n = min (ENNReal.ofReal ‖a c n‖) (b c (n - 1)) := by
    have hi : insert n (Finset.Icc 1 (n - 1)) = Finset.Icc 1 n := by
      have h := Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n - 1)
      have hn' : Order.succ (n - 1) = n := by change n - 1 + 1 = n; omega
      rw [hn'] at h
      exact h (by omega)
    simp only [b]
    rw [← hi, Finset.inf_insert]
  rw [he] at hn ⊢
  rcases min_le_iff.mp hn with ha | hprev
  · exact min_eq_left (ha.trans (hbefore _ (by omega)).le)
  · exact False.elim ((not_le_of_gt (hbefore _ (by omega))) hprev)

private theorem norm_D_succ (c : ℂ) (k : ℕ) :
    ‖D c (k + 1)‖ = ‖a c (k + 1)‖ * ‖D c k‖ := by
  have h := (hasDerivAt_f c ((f c)^[k] 0)).comp (0 : ℂ)
    ((hasDerivAt_iterate c k 0).differentiableAt.hasDerivAt)
  change HasDerivAt (f c ∘ (f c)^[k]) (f c ((f c)^[k] 0) * D c k) 0 at h
  rw [← iterate_succ'] at h
  change ‖deriv ((f c)^[k + 1]) 0‖ = ‖(f c)^[k + 1] 0‖ * ‖D c k‖
  rw [h.deriv, norm_mul, iterate_succ_apply']

private theorem quarter_le_inverseRadius (c : ℂ) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (huni : UnivalentOn (disk 0 R) ((f c)^[k])) :
    ENNReal.ofReal (R * ‖D c k‖ / 4) ≤ Specs.YeChenExp.MInverseRadius.inverseRadius c k 0 := by
  let F := (f c)^[k]
  let U := disk 0 R
  let t := R * ‖D c k‖ / 4
  by_cases ht : 0 < t
  · have hsub : disk (F 0) t ⊆ F '' U := quarter F 0 R hR huni
    obtain ⟨g, hg, _⟩ :=
      D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse U F
        ⟨⟨0, mem_ball_self hR⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩ huni.1 huni.2
    have hmarked : Specs.YeChenExp.MInverseRadius.IsMarkedInverseBranch c k 0 t g :=
      ⟨⟨⟨isOpen_ball, fun w hw => hg.2.1.2 w (hsub hw)⟩,
        hg.2.2.2.2.2.injOn.mono hsub⟩,
        fun w hw => hg.2.2.2.2.2 (hsub hw), hg.2.2.2.2.1 (mem_ball_self hR)⟩
    exact le_sSup ⟨t, ⟨ht, g, hmarked⟩, rfl⟩
  · change ENNReal.ofReal t ≤ _
    rw [ENNReal.ofReal_of_nonpos (le_of_not_gt ht)]
    exact bot_le

open Specs.YeChenExp.MInverseRadius (IsMarkedInverseBranch inverseRadius)

private theorem radius_le_central_of_marked_inverse {c : ℂ} {Γ : Set ℂ}
    (hΓ : PuzzleBoundary c Γ) (hrec : Recurs c) {k : ℕ} {ρ t : ℝ}
    (hρ : disk 0 ρ ⊆ Γᶜ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (ha : ‖a c (k + 1)‖ * Real.exp 1 < ρ)
    {g : ℂ → ℂ} (hg : IsMarkedInverseBranch c k 0 t g) :
    t ≤ centralRadius c Γ (k + 1) * ‖D c k‖ := by
  let F := (f c)^[k]
  let y := F 0
  let A : ℂ → ℂ := fun z => y + (t : ℂ) * z
  let G := g ∘ A
  let U := disk (0 : ℂ) 1
  let V := centralPiece c Γ (k + 1)
  have hU₀ : (0 : ℂ) ∈ U := mem_ball_self zero_lt_one
  have hA : MapsTo A U (disk y t) := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    change dist (y + (t : ℂ) * z) y < t
    rw [dist_comm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_lt_of_lt_one_right ht hz'
  have hA₀ : A 0 = y := by simp [A]
  have hG₀ : G 0 = 0 := by
    change g (A 0) = 0
    rw [hA₀]
    exact hg.2.2
  have hAd (z : ℂ) : HasDerivAt A (t : ℂ) z := by
    simpa [A] using ((hasDerivAt_id z).const_mul (t : ℂ)).const_add y
  have hGd (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ G z :=
    (hg.1.1.2 _ (hA hz)).comp z (hAd z).differentiableAt
  -- The last exponential sends the inverse image into the disk disjoint from Γ.
  have hGpre : MapsTo G U (puzzleBoundaryAt c Γ (k + 1))ᶜ := by
    intro z hz
    have hright : F (G z) = A z := hg.2.1 (hA hz)
    have hf : (f c)^[k + 1] (G z) = a c (k + 1) * Complex.exp (A z - y) := by
      rw [iterate_succ_apply', show (f c)^[k] (G z) = A z from hright, a,
        iterate_succ_apply']
      change f c (A z) = f c y * Complex.exp (A z - y)
      rw [f, f, mul_assoc, ← Complex.exp_add, add_sub_cancel]
    have hzdist : ‖A z - y‖ < t := by simpa [Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_eq_norm] using hA hz
    change (f c)^[k + 1] (G z) ∈ Γᶜ
    apply hρ
    rw [show disk (0 : ℂ) ρ = ball 0 ρ from rfl, mem_ball_zero_iff, hf, norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (hzdist.le.trans ht₁))) (norm_nonneg _)).trans_lt ha
  have hUconn : IsPreconnected U := (convex_ball 0 1).isPreconnected
  -- The connected inverse image is marked by zero, so it lies in the central piece.
  have hGimg : IsPreconnected (G '' U) :=
    hUconn.image G (fun z hz => (hGd z hz).continuousAt.continuousWithinAt)
  have hGV : MapsTo G U V := by
    intro z hz
    exact hGimg.subset_connectedComponentIn ⟨0, hU₀, hG₀⟩
      hGpre.image_subset ⟨z, hz, rfl⟩
  have hVdef : PuzzlePieceDefined c Γ (k + 1) 0 :=
    recurs_centralOrbitAvoids hΓ hrec (k + 1)
  have hV₀ : (0 : ℂ) ∈ V := mem_connectedComponentIn hVdef
  obtain ⟨hVdom, hVsimply, hVproper⟩ := puzzlePiece_domain hΓ hVdef
  have hRV : Specs.YeChenExp.Geometry.IsRiemannComponent V (G 0) := by
    rw [hG₀]
    exact isRiemannComponent_of_domain hVdom.2.1 hVsimply hVproper hV₀
  have hRU : Specs.YeChenExp.Geometry.IsRiemannComponent U 0 := by
    refine isRiemannComponent_of_domain isOpen_ball ?_ ?_ hU₀
    · let : ContractibleSpace (↥U) := Metric.contractibleSpace_ball zero_lt_one
      exact inferInstanceAs (SimplyConnectedSpace (↥U))
    · intro h
      have hm : (1 : ℂ) ∈ U := h ▸ mem_univ _
      have := mem_ball_zero_iff.mp (show (1 : ℂ) ∈ ball 0 1 from hm)
      simp at this
  have hUc : connectedComponentIn U 0 = U := hUconn.connectedComponentIn hU₀
  have hVc : connectedComponentIn V (G 0) = V :=
    hVdom.2.2.connectedComponentIn (hG₀.symm ▸ hV₀)
  have hGhol : D12Complex.HolomorphicOn (connectedComponentIn U 0) G := by
    rw [hUc]
    exact ⟨isOpen_ball, hGd⟩
  have hSchwarz := conformalRadius_comp_le hRU hRV hGhol
    (by rw [hUc, hVc]; exact hGV)
  have hGbound : ‖deriv G 0‖ ≤ centralRadius c Γ (k + 1) := by
    change ‖deriv G 0‖ * Specs.YeChenExp.Geometry.conformalRadius unitDisk 0 ≤ _ at hSchwarz
    rw [hG₀, conformalRadius_unitDisk hU₀, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_one] at hSchwarz
    exact hSchwarz
  have heq : F ∘ G =ᶠ[𝓝 0] A :=
    (show EqOn (F ∘ G) A U from fun z hz => hg.2.1 (hA hz)).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hU₀)
  have hFd : HasDerivAt F (D c k) (G 0) := by
    rw [hG₀]
    exact (hasDerivAt_iterate c k 0).differentiableAt.hasDerivAt
  have hd := ((hFd.comp 0 (hGd 0 hU₀).hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  rw [(hAd 0).deriv] at hd
  have ht_eq : t = ‖D c k‖ * ‖deriv G 0‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      using congrArg (fun z : ℂ => ‖z‖) hd
  rw [ht_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right hGbound (norm_nonneg _)

private theorem capped_inverseRadius_le {c : ℂ} {Γ : Set ℂ}
    (hΓ : PuzzleBoundary c Γ) (hrec : Recurs c) {k : ℕ} {ρ : ℝ}
    (hρ : disk 0 ρ ⊆ Γᶜ) (ha : ‖a c (k + 1)‖ * Real.exp 1 < ρ) :
    min (inverseRadius c k 0) 1 ≤
      ENNReal.ofReal (centralRadius c Γ (k + 1) * ‖D c k‖) := by
  by_contra! h
  obtain ⟨_, ⟨u, ⟨hu, g, hg⟩, rfl⟩, hlu⟩ :=
    lt_sSup_iff.mp (h.trans_le (min_le_left _ _))
  let t := min u 1
  have ht : 0 < t := lt_min hu zero_lt_one
  have ht_le : t ≤ u := min_le_left _ _
  have ht₁ : t ≤ 1 := min_le_right _ _
  have hsub : disk ((f c)^[k] 0) t ⊆ disk ((f c)^[k] 0) u := ball_subset_ball ht_le
  have hg' : IsMarkedInverseBranch c k 0 t g :=
    ⟨⟨⟨isOpen_ball, fun z hz => hg.1.1.2 z (hsub hz)⟩, hg.1.2.mono hsub⟩,
      fun z hz => hg.2.1 (hsub hz), hg.2.2⟩
  have hb := ENNReal.ofReal_le_ofReal (radius_le_central_of_marked_inverse
    hΓ hrec hρ ht ht₁ ha hg')
  apply not_lt_of_ge hb
  by_cases hu₁ : u ≤ 1
  · simpa only [t, min_eq_left hu₁] using hlu
  · simpa only [t, min_eq_right (le_of_not_ge hu₁), ENNReal.ofReal_one] using
      h.trans_le (min_le_right (inverseRadius c k 0) 1)

private theorem prefix_univalent_of_radius {c : ℂ} {m n : ℕ} (hmn : m ≤ n)
    {R : ℝ} (hR : ENNReal.ofReal R < Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[n])) :
    UnivalentOn (disk 0 R) ((f c)^[m]) := by
  obtain ⟨_, ⟨u, hu, rfl, huni⟩, hlt⟩ := lt_sSup_iff.mp hR
  have hsub : disk (0 : ℂ) R ⊆ disk 0 u :=
    ball_subset_ball ((ENNReal.ofReal_lt_ofReal_iff hu).mp hlt).le
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c m z).differentiableAt⟩, ?_⟩
  intro z hz w hw heq
  apply huni.2 (hsub hz) (hsub hw)
  rw [← Nat.sub_add_cancel hmn, iterate_add_apply, iterate_add_apply, heq]

theorem last_inverse_radius_bounds_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    Specs.YeChenExp.MLastRadius.last_inverse_radius_bounds_type := by
  intro c μ Γ hreg hΓ
  obtain ⟨d, B, β, hd, hB, _, hscales, _⟩ := hscale c μ Γ hreg hΓ
  have hc : c ≠ 0 := hΓ.1
  have hrec : Recurs c := hreg.2
  obtain ⟨ρ, hρ, hρΓ⟩ := Metric.isOpen_iff.mp hΓ.2.2.1.isOpen_compl 0 hΓ.2.2.2.2.1
  have he : 0 < 2 * Real.exp 1 := by positivity
  let ε := min (b c 1).toReal (ρ / (2 * Real.exp 1))
  let L := min (1 / B) (d / 16)
  have hε : 0 < ε :=
    lt_min (ENNReal.toReal_pos (b_positive hc 1).ne' (b_finite c Nat.one_pos).ne)
      (div_pos hρ he)
  have hL : 0 < L := lt_min (div_pos one_pos hB) (by positivity)
  refine ⟨ε, L, 2 * B, hε, hL, by positivity, ?_⟩
  intro s hs hsε
  obtain ⟨p₀, hp₀, hret, hbefore, hrecord⟩ :=
    first_small_return hrec hs (hsε.trans_le (min_le_left _ _))
  let r := (b c p₀).toReal
  have hr : 0 < r :=
    ENNReal.toReal_pos (b_positive hc p₀).ne' (b_finite c (by omega : 0 < p₀)).ne
  have hrs : r ≤ s := (ENNReal.toReal_le_toReal (b_finite c (by omega : 0 < p₀)).ne
    ENNReal.ofReal_ne_top).mpr hret |>.trans_eq (ENNReal.toReal_ofReal hs.le)
  have hsr : s ≤ B * r := by
    have hprev := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (b_finite c (by omega : 0 < p₀ - 1)).ne).mpr (hbefore (p₀ - 1) (by omega))
    rw [ENNReal.toReal_ofReal hs.le] at hprev
    -- Doubling at the preceding time bounds the drop at the first return.
    obtain ⟨_, _, _, _, _, _, _, _, hdoubling, _⟩ := hscales (p₀ - 1) (by omega)
    have hdouble : (b c (2 * (p₀ - 1))).toReal ≤ r :=
      ENNReal.toReal_mono (b_finite c (by omega : 0 < p₀)).ne
        (b_antitone c (show p₀ ≤ 2 * (p₀ - 1) by omega))
    exact hprev.le.trans (hdoubling.trans (mul_le_mul_of_nonneg_left hdouble hB.le))
  have hLs : L * s ≤ r := by
    calc
      L * s ≤ (1 / B) * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
      _ = s / B := by ring
      _ ≤ r := (div_le_iff₀ hB).mpr (by simpa only [mul_comm r B] using hsr)
  refine ⟨p₀, by omega, hbefore, ?_⟩
  change r = ‖a c p₀‖ ∧ L * s ≤ r ∧ r ≤ s ∧ _
  refine ⟨?_, hLs, hrs, ?_⟩
  · change (b c p₀).toReal = ‖a c p₀‖
    rw [hrecord, ENNReal.toReal_ofReal (norm_nonneg _)]
  intro p hp hpp hsmall
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let v := (b c (k + 1)).toReal
  change ‖a c (k + 1)‖ ≤ 2 * r at hsmall
  have hrv : r ≤ v := ENNReal.toReal_mono (b_finite c (by omega : 0 < k + 1)).ne
    (b_antitone c hpp)
  have hva : v ≤ ‖a c (k + 1)‖ := by
    have hb : b c (k + 1) ≤ ENNReal.ofReal ‖a c (k + 1)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hD := norm_D_succ c k
  have hscalep := hscales (k + 1) hp
  have hDv : v * ‖D c k‖ ≤ B := hscalep.2.2.2.2.1 k (by omega)
  have hDp : ‖D c (k + 1)‖ ≤ 2 * B := by
    rw [hD]
    calc
      _ ≤ (2 * v) * ‖D c k‖ :=
        mul_le_mul_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hrv (by norm_num))) (norm_nonneg _)
      _ = 2 * (v * ‖D c k‖) := by ring
      _ ≤ 2 * B := by linarith
  have hrad : ENNReal.ofReal (d * r) ≤
      Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[p₀]) :=
    (hscales p₀ (by omega)).2.2.1
  have hdisk : 0 < d * r / 2 := by positivity
  have huni := prefix_univalent_of_radius (by omega : k ≤ p₀)
    (((ENNReal.ofReal_lt_ofReal_iff (mul_pos hd hr)).mpr (by linarith [mul_pos hd hr])).trans_le hrad :
      ENNReal.ofReal (d * r / 2) <
        Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[p₀]))
  have hlower : ENNReal.ofReal (L * ‖D c (k + 1)‖) ≤ inverseRadius c k 0 := by
    apply le_trans (ENNReal.ofReal_le_ofReal _) (quarter_le_inverseRadius c k hdisk huni)
    rw [hD]
    calc
      L * (‖a c (k + 1)‖ * ‖D c k‖) ≤ (d / 16) * ((2 * r) * ‖D c k‖) :=
        mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (d * r / 2) * ‖D c k‖ / 4 := by ring
  have haρ : ‖a c (k + 1)‖ * Real.exp 1 < ρ := by
    have hsρ := (lt_div_iff₀ he).mp (hsε.trans_le (min_le_right _ _))
    calc
      _ ≤ (2 * s) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hrs (by norm_num))) (Real.exp_pos _).le
      _ = s * (2 * Real.exp 1) := by ring
      _ < ρ := hsρ
  have hupper := capped_inverseRadius_le hΓ hrec hρΓ haρ
  have hRv : centralRadius c Γ (k + 1) ≤ B * v := hscalep.2.2.2.2.2.2.1
  refine ⟨hrv, hva, hDp, ?_⟩
  change ENNReal.ofReal (L * ‖D c (k + 1)‖) ≤ inverseRadius c k 0 ∧
    min (inverseRadius c k 0) 1 ≤ ENNReal.ofReal (2 * B * ‖D c (k + 1)‖)
  refine ⟨hlower, hupper.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [hD]
  calc
    _ ≤ (B * ‖a c (k + 1)‖) * ‖D c k‖ :=
      mul_le_mul_of_nonneg_right (hRv.trans (mul_le_mul_of_nonneg_left hva hB.le))
        (norm_nonneg _)
    _ ≤ (2 * B) * (‖a c (k + 1)‖ * ‖D c k‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YeChenExp

theorem _root_.«YeChenExp».«last_inverse_radius_bounds» : _root_.«Specs».«YeChenExp».«MLastRadius».«last_inverse_radius_bounds_type» :=
  @_root_.«YeChenExp».«last_inverse_radius_bounds_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)

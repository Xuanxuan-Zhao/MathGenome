import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftProximity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFiber
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThirds
noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.MShiftProximity
open private lagPiece_mapsTo_iterate f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterate_lagPoint iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private lagPoint_step from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private piece_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private green_change from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFiber
open private return_comparison from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift

section Segment

variable {c x : ℂ} {Γ : Set ℂ} {q m T : ℕ}
local notation "P" => lagPiece c Γ x q m
local notation "y" => lagPoint c x q
local notation "A" => PuzzleActive c Γ x q m
local notation "u" => (fun j => ENNReal.toReal (lagHeight c Γ x q m j))
local notation "g" => fun j => green (P j) (y j) (y (j + T))

private theorem projected_shift_mark (hadm : PuzzleAdmissible c Γ x q m)
    {s : ℕ} (hsq : s ≤ q) (hTs : T ≤ s) (hsub : P s ⊆ P (s - T))
    {j : ℕ} (hj : j ≤ s - T) : y (j + T) ∈ P j := by
  have hm := lagPiece_mapsTo_iterate hadm hj (show s - T ≤ q by omega)
  have he := iterate_lagPoint c x (q := q) (j := s) (i := j + T)
    (by omega) hsq
  rw [show s - (j + T) = s - T - j by omega] at he
  rw [← he]
  exact hm (hsub (mem_connectedComponentIn (hadm s hsq)))

private theorem lag_step_geometry (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ x q m) {j : ℕ} (hj : j < q) :
    ((0 ∉ P j) → ∃ inv, BiholomorphicPair (P (j + 1)) (P j) (f c) inv) ∧
    ((0 ∈ P j) → PlaneHolomorphicCover (P (j + 1)) (P j \ {0}) (f c)) := by
  have h := puzzlePiece_step (n := m + j) (z := y (j + 1)) hΓ
    (by simpa only [Nat.add_assoc] using hadm (j + 1) (by omega))
  dsimp only at h
  have he : Specs.YeChenExp.Exp.f c (y (j + 1)) = y j := lagPoint_step c x hj
  rw [Nat.add_assoc, he] at h
  exact ⟨h.1, fun h0 => (h.2 h0).2.2⟩

private theorem shifted_green_mono (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ x q m) {j : ℕ} (hj : j + T < q)
    (hmem : y (j + T + 1) ∈ P (j + 1)) :
    g (j + 1) ≤ g j := by
  have hdom₀ := puzzlePiece_domain hΓ (hadm j (by omega))
  have hdom₁ := puzzlePiece_domain hΓ (hadm (j + 1) (by omega))
  have hym : y (j + 1) ∈ P (j + 1) := mem_connectedComponentIn (hadm _ (by omega))
  have hS := lag_step_geometry hΓ hadm (show j < q by omega)
  have heq₀ := lagPoint_step c x (show j < q by omega)
  have heq₁ := lagPoint_step c x hj
  change Specs.YeChenExp.Green.planeGreenExtended (P (j + 1)) (y (j + 1))
    (y (j + 1 + T)) ≤ Specs.YeChenExp.Green.planeGreenExtended (P j) (y j) (y (j + T))
  rw [show j + 1 + T = j + T + 1 by omega]
  by_cases h0 : 0 ∈ P j
  · rw [← heq₀, ← heq₁]
    have he := green_fiber_sum hdom₀.1.2.1 hdom₀.2.1 hdom₀.2.2 h0
      hdom₁.1.2.1 hdom₁.2.1 hdom₁.2.2 (hS.2 h0) hym hmem
    exact (ENNReal.le_tsum (⟨y (j + T + 1), hmem, rfl⟩ : {z : ℂ //
      z ∈ P (j + 1) ∧ f c z = f c (y (j + T + 1))})).trans_eq he.symm
  · obtain ⟨inv, hpair⟩ := hS.1 h0
    rw [← heq₀, ← heq₁, green_change hpair hdom₁.2.1 hdom₁.2.2 hdom₀.2.1 hdom₀.2.2 hym hmem]

private theorem shifted_green_min_height (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ x q m) {j : ℕ} (hj : j + T < q)
    (hmem : y (j + T + 1) ∈ P (j + 1))
    (hactive : A j) (hshift : A (j + T)) (hsub : P (j + T) ⊆ P j)
    {M k : ℝ} (hu : u j ≤ M) (hk : 0 < k)
    (hfiber : ∀ {U V : Set ℂ} {F : ℂ → ℂ},
      IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      IsOpen V → IsSimplyConnected V → V ≠ univ →
      PlaneHolomorphicCover V (U \ {0}) F →
      ∀ {z v : ℂ}, z ∈ V → v ∈ V →
        planeGreen U 0 (F z) ≤ M →
        green V z v + ENNReal.ofReal (k * planeGreen U 0 (F z) *
          min (planeGreen U 0 (F v)) 1) ≤ green U (F z) (F v)) :
    g (j + 1) + ENNReal.ofReal (k * u j * min (u (j + T)) 1) ≤ g j := by
  have hjq : j < q := by omega
  have hdom₀ := puzzlePiece_domain hΓ (hadm j hjq.le)
  have hdom₁ := puzzlePiece_domain hΓ (hadm (j + 1) (by omega))
  have hyn : y (j + 1) ∈ P (j + 1) := mem_connectedComponentIn (hadm _ (by omega))
  have hS := lag_step_geometry hΓ hadm hjq
  have hold := lagPoint_step c x hjq
  have hnew := lagPoint_step c x hj
  have hm := hfiber hdom₀.1.2.1 hdom₀.2.1 hdom₀.2.2 hactive.2
    hdom₁.1.2.1 hdom₁.2.1 hdom₁.2.2 (hS.2 hactive.2) hyn hmem
  rw [hold, hnew] at hm
  have hmon : u (j + T) ≤ planeGreen (P j) 0 (y (j + T)) :=
    planeGreen_mono
      (piece_riemann hΓ (hadm _ hj.le) hshift.2)
      (piece_riemann hΓ (hadm _ hjq.le) hactive.2) hsub
  change green (P (j + 1)) (y (j + 1)) (y (j + 1 + T)) + _ ≤ _
  rw [show j + 1 + T = j + T + 1 by omega]
  refine le_trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _) (hm hu)
  exact mul_le_mul_of_nonneg_left (min_le_min hmon le_rfl)
    (mul_nonneg hk.le ENNReal.toReal_nonneg)

private theorem shifted_height_comparison (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ x q m) {j : ℕ} (hj : j + T < q)
    (hT : 0 < T) (hactive : A j) (hshift : A (j + T))
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (hu : u (j + T) ≤ M)
    (hreturn : ε / 2 ≤ planeGreen (P j) 0 (a c T)) :
    let d := 1 - Real.exp (-(ε / 2))
    u (j + T) ≤ max (4 / d ^ 2) (M / (d / 2)) * u j := by
  let d := 1 - Real.exp (-(ε / 2))
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdom₀ := puzzlePiece_domain hΓ (hadm j (by omega))
  have hdom₁ := puzzlePiece_domain hΓ (hadm (j + T) hj.le)
  have hyn : y (j + T) ∈ P (j + T) := mem_connectedComponentIn (hadm _ hj.le)
  have hmaps := lagPiece_mapsTo_iterate hadm (show j ≤ j + T by omega) hj.le
  have hy := iterate_lagPoint c x (q := q) (j := j + T) (i := j) (by omega) hj.le
  rw [show j + T - j = T by omega] at hmaps hy
  have hne : y j ≠ 0 := iterate_exponential_ne_zero hΓ.1 (by omega) x
  have ha : (f c)^[T] (0 : ℂ) ≠ 0 := iterate_exponential_ne_zero hΓ.1 hT 0
  change u (j + T) ≤ max (4 / d ^ 2) (M / (d / 2)) * u j
  by_cases hsmall : u j ≤ d / 2
  · obtain ⟨_, h₁, h₂⟩ := return_comparison hdom₀.1.2.1 hdom₀.2.1 hdom₀.2.2 hactive.2
      hdom₁.1.2.1 hdom₁.2.1 hdom₁.2.2 hshift.2
      ⟨hdom₁.1.2.1, fun z _ => ((f_differentiable c).iterate T) z⟩
      hmaps hyn hy hne ha hε hreturn hsmall
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg))
  · have hp : 0 < d / 2 := by positivity
    have hbound : M ≤ (M / (d / 2)) * u j := by
      calc
        M = (M / (d / 2)) * (d / 2) := (div_mul_cancel₀ _ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (by positivity)
    exact hu.trans (hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))

end Segment

private theorem last_active_of_energy {u : ℕ → ℝ} {active : ℕ → Prop}
    {lo hi b : ℕ} (hhib : hi ≤ b)
    (hzero : ∀ s ∈ Finset.Icc lo hi, ¬ active s → u s = 0)
    (henergy : 0 < ∑ s ∈ Finset.Icc lo hi, u s ^ 2) :
    ∃ s, lo ≤ s ∧ s ≤ b ∧ active s ∧ ∀ t, s < t → t ≤ b → ¬ active t := by
  classical
  let S := (Finset.Icc lo b).filter active
  have hS : S.Nonempty := by
    by_contra h
    have hz : ∑ s ∈ Finset.Icc lo hi, u s ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [hzero s hs (fun ha => h ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans hhib⟩,
          ha⟩⟩), zero_pow (by decide)]
    exact henergy.ne' hz
  have hs := Finset.mem_filter.mp (Finset.max'_mem S hS)
  obtain ⟨hlo, hb⟩ := Finset.mem_Icc.mp hs.1
  refine ⟨S.max' hS, hlo, hb, hs.2, ?_⟩
  intro t hst htb ht
  exact (not_le_of_gt hst) (Finset.le_max' S t
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.trans hst.le, htb⟩, ht⟩))

private theorem energy_le_before_last {u : ℕ → ℝ} {lo hi s : ℕ} (hlo : lo ≤ s)
    (hzero : ∀ i ∈ Finset.Icc lo hi, s < i → u i = 0) :
    (∑ i ∈ Finset.Icc lo hi, u i ^ 2) ≤
      (∑ i ∈ Finset.Ico lo s, u i ^ 2) + u s ^ 2 := by
  calc
    _ = ∑ i ∈ Finset.Icc lo hi ∩ Finset.Icc lo s, u i ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro i hi hnot
      have hsi : s < i := by
        by_contra! h
        exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, h⟩⟩)
      simp [hzero i hi hsi]
    _ ≤ ∑ i ∈ Finset.Icc lo s, u i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by
        intro i _ _
        positivity)
    _ = _ := by
      have he : Finset.Icc lo s = Finset.Ico lo (s + 1) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
      rw [he, Finset.sum_Ico_succ_top hlo]

/-- Sum the additive loss directly, including when a Green value is infinite. -/
private theorem accumulate_shift_loss {g : ℕ → ℝ≥0∞} {v : ℕ → ℝ} {lo s : ℕ}
    (hlo : lo ≤ s) (hnonneg : ∀ i, 0 ≤ v i)
    (hstep : ∀ i, lo ≤ i → i < s → g (i + 1) + ENNReal.ofReal (v i) ≤ g i) :
    ENNReal.ofReal (∑ i ∈ Finset.Ico lo s, v i) ≤ g lo := by
  have aux : ∀ t, lo ≤ t → t ≤ s →
      g t + ENNReal.ofReal (∑ i ∈ Finset.Ico lo t, v i) ≤ g lo := by
    intro t
    induction t with
    | zero =>
      intro ht _
      obtain rfl : lo = 0 := by omega
      simp
    | succ t ih =>
      intro ht hts
      by_cases hlt : lo ≤ t
      · have hs := hstep t hlt (by omega)
        rw [Finset.sum_Ico_succ_top hlt, ENNReal.ofReal_add
          (Finset.sum_nonneg fun i _ => hnonneg i) (hnonneg t),
          add_comm (ENNReal.ofReal (∑ i ∈ Finset.Ico lo t, v i)), ← add_assoc]
        exact (add_le_add_left hs _).trans (ih hlt (by omega))
      · have : lo = t + 1 := by omega
        simp [this]
  exact le_trans le_add_self (aux s hlo le_rfl)

theorem vanishing_width_shift_proximity_conditional
    (thirds : Specs.YeChenExp.MThirds.vanishing_width_thirds_type) :
    vanishing_width_shift_proximity_type := by
  classical
  intro c μ Γ U r m x q ζ history
  obtain ⟨ε, w, C, hε, hw, hC, a₀, b, T, l, h, hselect⟩ :=
    thirds c μ Γ U r m x q ζ history
  have hselection : ThirdsSelection c Γ U m x q ε w C a₀ b T l h := hselect
  have ⟨hdata, _, _, htail⟩ := hselection
  have hadm := eventually_central_admissible c μ Γ U r m x q ζ history.1
  have hΓ : PuzzleBoundary c Γ := history.1.2.1
  have hcentral : ∀ i, PuzzlePieceDefined c Γ i 0 :=
    centralOrbitAvoids_of_recurs c Γ hΓ history.1.1.2
  let M : ℝ := max 1 (Real.sqrt C)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨k, hk, hfiber, _⟩ := green_fiber_lower M
  let d := 1 - Real.exp (-(ε / 2))
  let K := max (4 / d ^ 2) (M / (d / 2))
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < 4 / d ^ 2) (le_max_left _ _)
  let κ := k / (K * M)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let A := fun n => PuzzleActive c Γ (x n) (q n) m
  let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
  let P := fun n => lagPiece c Γ (x n) (q n) m
  let y := fun n => lagPoint c (x n) (q n)
  let g := fun n j => green (P n j) (y n j) (y n (j + T n))
  have hzero (n i : ℕ) (hi : i ≤ q n) (hna : ¬ A n i) : u n i = 0 := by
    have hn : 0 ∉ P n i := fun hm => hna ⟨hi, hm⟩
    exact by simp [u, lagHeight_of_zero_not_mem c Γ (x n) (q n) m i hn]
  have hex : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, ∃ s,
      h n + 1 + T n ≤ s ∧ s ≤ b n ∧ A n s ∧
        ∀ t, s < t → t ≤ b n → ¬ A n t := by
    filter_upwards [hdata, (tendsto_atTop.mp htail) 1] with n hn he
    exact last_active_of_energy (u := u n) (active := A n) (hi := b n - T n)
      (Nat.sub_le ..) (fun s hs hna => hzero n s (by
        have hs' := (Finset.mem_Icc.mp hs).2
        have hbq := hn.2.2.2.2.1
        omega) hna) (lt_of_lt_of_le zero_lt_one he)
  let sLast (n : ℕ) : ℕ := if ex : ∃ s, h n + 1 + T n ≤ s ∧ s ≤ b n ∧ A n s ∧
      ∀ t, s < t → t ≤ b n → ¬ A n t then Classical.choose ex else 0
  have hlast : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      h n + 1 + T n ≤ sLast n ∧ sLast n ≤ b n ∧ A n (sLast n) ∧
      ∀ t, sLast n < t → t ≤ b n → ¬ A n t := by
    filter_upwards [hex] with n hn
    simpa only [sLast, dite_eq_left hn] using Classical.choose_spec hn
  refine ⟨ε, w, C, κ, hε, hw, hC, hκ, a₀, b, T, l, h, sLast, hselection, ?_⟩
  change (∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, _) ∧ _
  have hgeometry : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      a₀ n + T n ≤ sLast n ∧ sLast n ≤ b n ∧ h n + T n < sLast n ∧ A n (sLast n) ∧
      (∀ s, sLast n < s → s ≤ b n → ¬ A n s) ∧
      (∀ j ≤ sLast n - T n, y n (j + T n) ∈ P n j) ∧
      (∀ j < sLast n - T n, g n (j + 1) ≤ g n j) ∧
      (∀ j, a₀ n ≤ j → j < sLast n - T n → A n (j + T n) →
        g n (j + 1) + ENNReal.ofReal (κ * u n (j + T n) ^ 2) ≤ g n j) ∧
      u n (sLast n) ^ 2 ≤ C := by
    filter_upwards [hdata, hadm, hlast] with n hn ha hs
    obtain ⟨ha₀, hal, hlh, hhb, hbq, hT, _, _, _, _, _, hret, hblock, hshift⟩ := hn
    obtain ⟨hslo, hsb, hsA, hsmax⟩ := hs
    have hasa : a₀ n + T n ≤ sLast n := by omega
    have hsq : sLast n ≤ q n := by omega
    have hmarks : ∀ j ≤ sLast n - T n, y n (j + T n) ∈ P n j :=
      fun j hj => projected_shift_mark ha.2 hsq (by omega) (hshift _ hasa hsb hsA).2 hj
    -- The short-block bound also applies to each singleton.
    have hsquare (i : ℕ) (hai : a₀ n ≤ i) (hib : i ≤ b n) : u n i ^ 2 ≤ C := by
      change (Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) m i).toReal ^ 2 ≤ C
      simpa [Specs.YeChenExp.CEnergyDef.intervalEnergy] using
        hblock i i hai le_rfl hib (by omega)
    have hheight (i : ℕ) (hai : a₀ n ≤ i) (hib : i ≤ b n) : u n i ≤ M := by
      have hm := hsquare i hai hib
      have hroot := Real.sq_sqrt hC.le
      exact (show u n i ≤ Real.sqrt C by
        nlinarith [show 0 ≤ u n i from ENNReal.toReal_nonneg, Real.sqrt_nonneg C]).trans
          (le_max_right _ _)
    refine ⟨hasa, hsb, by omega, hsA, hsmax, hmarks, ?_, ?_, hsquare _ (by omega) hsb⟩
    · intro j hj
      have hm := hmarks (j + 1) (by omega)
      rw [show j + 1 + T n = j + T n + 1 by omega] at hm
      exact shifted_green_mono hΓ ha.2 (show j + T n < q n by omega) hm
    · intro j haj hj hsA'
      have hjq : j + T n < q n := by omega
      have hm := hmarks (j + 1) (by omega)
      rw [show j + 1 + T n = j + T n + 1 by omega] at hm
      obtain ⟨hAj, hsub⟩ := hshift (j + T n) (by omega) (by omega) hsA'
      rw [Nat.add_sub_cancel] at hAj hsub
      have hret' : ε / 2 ≤ planeGreen (P n j) 0 (a c (T n)) := by
        have hsub' : centralPiece c Γ (m + b n) ⊆ P n j :=
          puzzlePiece_nested hΓ (by omega)
            ⟨0, mem_connectedComponentIn (hcentral _), hAj.2⟩
        exact hret.trans (planeGreen_mono
          (piece_riemann hΓ (hcentral _) (mem_connectedComponentIn (hcentral _)))
          (piece_riemann hΓ (ha.2 j (by omega)) hAj.2) hsub')
      have hc := shifted_height_comparison hΓ ha.2 hjq (by omega) hAj hsA' hε
        (lt_of_lt_of_le zero_lt_one hM) (hheight _ (by omega) (by omega)) hret'
      change u n (j + T n) ≤ K * u n j at hc
      have hmin : u n (j + T n) / M ≤ min (u n (j + T n)) 1 := by
        apply le_min
        · exact div_le_self ENNReal.toReal_nonneg hM
        · exact (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr (by
            simpa using hheight (j + T n) (by omega) (by omega))
      have hprod := mul_le_mul hc hmin (by positivity) (by positivity)
      have hcoeff : κ * u n (j + T n) ^ 2 ≤ k * u n j * min (u n (j + T n)) 1 := by
        rw [show κ * u n (j + T n) ^ 2 = k * u n (j + T n) ^ 2 / (K * M) by
          dsimp [κ]; ring]
        apply (div_le_iff₀ (by positivity : 0 < K * M)).mpr
        have hp := mul_le_mul_of_nonneg_right hprod (show 0 ≤ k * M by positivity)
        have heq : u n (j + T n) / M * M = u n (j + T n) :=
          div_mul_cancel₀ _ (zero_lt_one.trans_le hM).ne'
        calc
          k * u n (j + T n) ^ 2 =
              (u n (j + T n) * (u n (j + T n) / M)) * (k * M) := by
                rw [show (u n (j + T n) * (u n (j + T n) / M)) * (k * M) =
                    k * u n (j + T n) * (u n (j + T n) / M * M) by ring, heq]
                ring
          _ ≤ _ := hp.trans_eq (by ring)
      exact (add_le_add_right (ENNReal.ofReal_le_ofReal hcoeff) _).trans
        (shifted_green_min_height hΓ ha.2 hjq hm hAj hsA' hsub (hheight _ haj (by omega)) hk hfiber)
  refine ⟨hgeometry.mono (fun n hn => ?_), ?_⟩
  · exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1⟩
  intro L
  filter_upwards [hgeometry, hdata, (tendsto_atTop.mp htail) (C + L / κ)] with n hg hn hlarge
  obtain ⟨has, hsb, hhs, _, hmax, _, hmono, hloss, hsC⟩ := hg
  have hbq := hn.2.2.2.2.1
  have hah : a₀ n ≤ h n := hn.2.1.le.trans hn.2.2.1
  have henergy := energy_le_before_last (u := u n) (lo := h n + T n)
    (hi := b n - T n) (s := sLast n) (by omega)
    (fun i hi hsi => hzero n i (by have := (Finset.mem_Icc.mp hi).2; omega)
      (hmax i hsi (by have := (Finset.mem_Icc.mp hi).2; omega)))
  have hlarge' : C + L / κ ≤ ∑ i ∈ Finset.Icc (h n + 1 + T n) (b n - T n), u n i ^ 2 := hlarge
  have hsum_le : (∑ i ∈ Finset.Icc (h n + 1 + T n) (b n - T n), u n i ^ 2) ≤
      ∑ i ∈ Finset.Icc (h n + T n) (b n - T n), u n i ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · intro i _ _
      positivity
  have htrail : L ≤ κ * ∑ i ∈ Finset.Ico (h n + T n) (sLast n), u n i ^ 2 := by
    rw [mul_comm κ]
    apply (div_le_iff₀ hκ).mp
    linarith [hlarge'.trans (hsum_le.trans henergy)]
  have hacc := accumulate_shift_loss (g := fun i => g n (i - T n))
    (v := fun i => κ * u n i ^ 2) (lo := h n + T n) (s := sLast n) (by omega)
    (fun i => by positivity) (by
      intro i hi his
      have hj : i - T n + T n = i := by omega
      rw [show i + 1 - T n = i - T n + 1 by omega]
      by_cases hA : A n i
      · simpa only [hj] using hloss (i - T n) (by omega) (by omega) (hj.symm ▸ hA)
      · simpa [hzero n i (by omega) hA] using hmono (i - T n) (by omega))
  rw [← Finset.mul_sum, Nat.add_sub_cancel] at hacc
  intro j _ hjh
  have hmon : ∀ t, j ≤ t → t ≤ sLast n - T n → g n t ≤ g n j := by
    intro t hjt
    induction t, hjt using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ t _ ih => intro ht; exact (hmono t (by omega)).trans (ih (by omega))
  exact (ENNReal.ofReal_le_ofReal htrail).trans (hacc.trans (hmon (h n) hjh (by omega)))

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_shift_proximity» : _root_.«Specs».«YeChenExp».«MShiftProximity».«vanishing_width_shift_proximity_type» :=
  @_root_.«YeChenExp».«vanishing_width_shift_proximity_conditional» (@_root_.«YeChenExp».«vanishing_width_thirds»)

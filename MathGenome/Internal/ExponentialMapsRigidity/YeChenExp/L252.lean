import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L252
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetingDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Thickening

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetingDerivative
noncomputable section

open Filter Set Function
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp.L252
open Specs.YeChenExp.LCompetingDerivative
open Specs.YeChenExp.LRecordChart (recordChart recordChartInv recordChartIterate)
open Specs.YeChenExp.LCompetition
open Specs.YeChenExp.LMovingDisks
open Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CReturnDef

/-- Extend the two-point disk estimate along the fixed stretch interval. -/
private theorem intervalDistortion {R : Set ℂ} {N : ℝ}
    (hR : IsOpen R) (hIR : (fun v : ℝ => (v : ℂ)) '' Icc 1 N ⊆ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℂ → ℂ, Specs.YeChenExp.Base.UnivalentOn R B →
      ∀ v ∈ Icc (1 : ℝ) N, ∀ t ∈ Icc (1 : ℝ) N,
        ‖B (t : ℂ) - B (v : ℂ)‖ ≤ C * ‖deriv B (v : ℂ)‖ := by
  obtain ⟨d, hd, hthick⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open
    hR hIR
  obtain ⟨_, C, _, hC, hkoebe⟩ := koebe_twoPoint (1/2) (by norm_num) (by norm_num)
  let L := max 1 (C * (1 + d))
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((N - 1)/(d / 2)) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨L ^ (2 ^ n : ℕ), one_le_pow₀ hL, ?_⟩
  intro B hB
  have hlocal (v : ℝ) (hv : v ∈ Icc 1 N) (t : ℝ) (hvt : |t-v| ≤ d/2) :
      ‖deriv B (t : ℂ)‖ + ‖B (t : ℂ) - B (v : ℂ)‖ ≤ L * ‖deriv B (v : ℂ)‖ := by
    have hsubset : Metric.ball (v : ℂ) d ⊆ R :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_cthickening (mem_image_of_mem _ hv) _)).trans hthick
    have hunit : Specs.YeChenExp.Base.UnivalentOn (Specs.YeChenExp.Base.disk (v : ℂ) d) B :=
      ⟨⟨Metric.isOpen_ball, fun z hz => hB.1.2 z (hsubset hz)⟩, hB.2.mono hsubset⟩
    have ht : (t : ℂ) ∈ Metric.closedBall (v : ℂ) ((1/2) * d) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, one_div, div_eq_inv_mul] using hvt
    have hv' : (v : ℂ) ∈ Metric.closedBall (v : ℂ) ((1/2) * d) := by
      apply Metric.mem_closedBall_self
      positivity
    obtain ⟨hderiv, hquot⟩ := hkoebe B (v : ℂ) d hd hunit (v : ℂ) hv' (t : ℂ) ht
    have hdiff : ‖B (t : ℂ) - B (v : ℂ)‖ ≤ C * ‖deriv B (v : ℂ)‖ * d := by
      by_cases he : (v : ℂ) = (t : ℂ)
      · rw [he, sub_self, norm_zero]
        positivity
      · have hnorm : ‖(t : ℂ) - (v : ℂ)‖ ≤ d := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith
        have hpos : 0 < ‖(t : ℂ) - (v : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
        have hh := (hquot he).2
        rw [norm_div, div_le_iff₀ hpos] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    calc
      _ ≤ C * ‖deriv B (v : ℂ)‖ + C * ‖deriv B (v : ℂ)‖ * d := add_le_add hderiv.2 hdiff
      _ = (C * (1 + d)) * ‖deriv B (v : ℂ)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  -- Each bisection multiplies the two distortion constants.
  have hind (k : ℕ) (v t : ℝ) (hv : v ∈ Icc 1 N) (ht : t ∈ Icc 1 N)
      (hvt : |t-v| ≤ (2 : ℝ)^k * (d/2)) :
      ‖deriv B (t : ℂ)‖ + ‖B (t : ℂ) - B (v : ℂ)‖ ≤
        L ^ (2 ^ k : ℕ) * ‖deriv B (v : ℂ)‖ := by
    induction k generalizing v t with
    | zero => simpa using hlocal v hv t (by simpa using hvt)
    | succ k ih =>
      let z := (v+t)/2
      have hz : z ∈ Icc 1 N := ⟨by dsimp [z]; linarith [hv.1, ht.1], by dsimp [z]; linarith [hv.2, ht.2]⟩
      have hzv : |z-v| ≤ (2 : ℝ)^k * (d/2) := by
        have he : z-v = (t-v)/2 := by dsimp [z]; ring
        rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
        rw [pow_succ] at hvt
        linarith
      have htz : |t-z| ≤ (2 : ℝ)^k * (d/2) := by
        have he : t-z = z-v := by dsimp [z]; ring
        rwa [he]
      let P := L ^ (2 ^ k : ℕ)
      have hP : 1 ≤ P := one_le_pow₀ hL
      have htr := norm_sub_le_norm_sub_add_norm_sub (B (t : ℂ)) (B (z : ℂ)) (B (v : ℂ))
      have h₁ := ih v z hv hz hzv
      have h₂ := ih z t hz ht htz
      have h₃ : ‖B (z : ℂ) - B (v : ℂ)‖ ≤ P * ‖B (z : ℂ) - B (v : ℂ)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hP
      have h₄ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hP)
      rw [pow_succ (2 : ℕ), pow_mul]
      change _ ≤ P ^ 2 * _
      rw [pow_two]
      rw [mul_add, ← mul_assoc] at h₄
      linarith
  intro v hv t ht
  have hvt : |t-v| ≤ N-1 := abs_le.mpr ⟨by linarith [hv.2, ht.1], by linarith [hv.1, ht.2]⟩
  have hh := hind n v t hv ht (hvt.trans ((div_lt_iff₀ (half_pos hd)).mp hn).le)
  linarith [norm_nonneg (deriv B (t : ℂ))]

/-- A path that starts in an open chart cannot leave the image of the test ball
if its projection avoids the projected sphere. -/
private theorem path_stays_in_chart {A : ℝ → ℂ} {Ξ P : ℂ → ℂ} {N v : ℝ} {Z : ℂ}
    {D : ℝ} (hA : ContinuousOn A (Icc 1 N)) (hΞ : Continuous Ξ) (ho : IsOpenMap Ξ)
    (hv : v ∈ Icc 1 N) (hZ : Z ∈ Metric.ball 0 D) (hstart : A v = Ξ Z)
    (havoid : ∀ t ∈ Icc (1 : ℝ) N, ∀ z ∈ Metric.closedBall (0 : ℂ) D,
      P (A t) = P (Ξ z) → z ∈ Metric.ball 0 D) :
    A '' Icc 1 N ⊆ Ξ '' Metric.ball 0 D := by
  apply (isPreconnected_Icc.image _ hA).subset_of_closure_inter_subset (ho _ Metric.isOpen_ball)
  · exact ⟨A v, mem_image_of_mem _ hv, ⟨Z, hZ, hstart.symm⟩⟩
  · rintro y ⟨hy, t, ht, rfl⟩
    have hclosed : IsClosed (Ξ '' Metric.closedBall 0 D) :=
      ((isCompact_closedBall (0 : ℂ) D).image hΞ).isClosed
    have hsub : closure (Ξ '' Metric.ball 0 D) ⊆ Ξ '' Metric.closedBall 0 D :=
      hclosed.closure_subset_iff.mpr (image_mono Metric.ball_subset_closedBall)
    obtain ⟨z, hz, he⟩ := hsub hy
    exact ⟨z, havoid t ht z hz (congrArg P he.symm), he⟩

private theorem chart_image_outside {Γ : Set ℂ} {Ξ : ℂ → ℂ} {D : ℝ}
    (hΞ : Continuous Ξ)
    (havoid : Ξ '' Metric.ball (0 : ℂ) D ⊆ Γᶜ)
    {z₀ z₁ : ℂ} (h₀ : z₀ ∈ Ξ '' Metric.ball (0 : ℂ) D)
    (h₁ : z₁ ∈ Ξ '' Metric.ball (0 : ℂ) D)
    (hout : z₀ ∉ {z ∈ Γᶜ | Bornology.IsBounded (connectedComponentIn Γᶜ z)}) :
    z₁ ∉ {z ∈ Γᶜ | Bornology.IsBounded (connectedComponentIn Γᶜ z)} := by
  intro h
  have hs := ((convex_ball (0 : ℂ) D).isPreconnected.image _ hΞ.continuousOn)
  have hc := connectedComponentIn_eq (hs.subset_connectedComponentIn h₀ havoid h₁)
  exact hout ⟨havoid h₀, hc ▸ h.2⟩


open private recordIterate_change_direction from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L242
open private direction_eq accuracy_tendsto from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingCharts
open private height_cells from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

/-- On a fixed chart ball the full return can decrease the norm by at most two. -/
private theorem competition_return_bound
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (hA : Tendsto A (freeFilter V) atTop) (D : ℝ) :
    ∀ᶠ j in jointFilter (freeFilter V) (freeFilter U), ∀ u : Fin (F j.1).M,
      ∀ Z : ℂ, ‖Z‖ ≤ D →
        ‖recordChartIterate c (r j.2) ((F j.1).s u) ((F j.1).w u)
            ((F j.1).w u / (α : ℂ)) ((F j.1).T u j.2) Z‖ ≥ ‖Z‖ - 2 := by
  have hrow : ∀ᶠ j in jointFilter (freeFilter V) (freeFilter U),
      ∀ u : Fin (F j.1).M, ∀ Z : ℂ, ‖Z‖ ≤ (A j.1 : ℝ) →
        ‖recordChartIterate c (r j.2) ((F j.1).s u) ((F j.1).w u) ((F j.1).ξ u)
            ((F j.1).T u j.2) Z - (Z - Complex.I * (((F j.1).β u : ℝ) : ℂ))‖ ≤
          1 / (A j.1 : ℝ) := by
    apply eventually_curry_iff.mpr
    exact Eventually.of_forall fun h => eventually_all.mpr fun u =>
      (((F h).row u).2.2.2.2.2.2.2.2.2.2).mono fun n hn Z hz =>
        (hn.2.2.2.2.2.2.2 Z hz).2.1
  filter_upwards [hrow, (accuracy_tendsto (U := U) hA).eventually_ge_atTop D] with j hj hjD u Z hZ
  let e := Specs.YeChenExp.LMovingCharts.competitionOrientation (F j.1) u
  have he : e = (1 : ℂ) ∨ e = (-1 : ℂ) := by
    unfold e Specs.YeChenExp.LMovingCharts.competitionOrientation
    split <;> simp
  have ha : (1 : ℝ) ≤ (A j.1 : ℝ) := by exact_mod_cast ((F j.1).row u).1
  have hβ := ((F j.1).row u).2.2.2.2.2.2.2.1
  have hβnorm : ‖Complex.I * (((F j.1).β u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ.1]
    exact hβ.2
  have he' : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (ε : ℂ) = e := by
    rcases he with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  obtain ⟨ε, hε, hεe⟩ := he'
  have henorm : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hdir : (F j.1).ξ u = (ε : ℂ) * ((F j.1).w u / (α : ℂ)) := by
    rw [hεe]
    exact direction_eq (F j.1) u
  have hZZ : ‖(ε : ℂ) * Z‖ ≤ (A j.1 : ℝ) := by
    rw [norm_mul, henorm, one_mul]
    exact hZ.trans hjD
  have hh := hj u ((ε : ℂ) * Z) hZZ
  rw [recordIterate_change_direction hε hdir, norm_mul, henorm, one_mul]
  have htemp := norm_sub_le_norm_sub_add_norm_sub ((ε : ℂ) * Z)
    ((ε : ℂ) * Z - Complex.I * (((F j.1).β u : ℝ) : ℂ)) (0 : ℂ)
  have htrans := norm_sub_le_norm_sub_add_norm_sub
    ((ε : ℂ) * Z - Complex.I * (((F j.1).β u : ℝ) : ℂ))
    (recordChartIterate c (r j.2) ((F j.1).s u) ((F j.1).w u) ((F j.1).ξ u)
      ((F j.1).T u j.2) ((ε : ℂ) * Z)) (0 : ℂ)
  simp only [sub_zero, sub_sub_cancel] at htemp
  rw [norm_mul, henorm, one_mul] at htemp
  simp only [sub_zero] at htrans
  rw [norm_sub_rev] at hh
  linarith [div_le_one (show 0 < (A j.1 : ℝ) by linarith) |>.2 ha]

private theorem exponential_iterate_open {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    IsOpenMap ((Specs.YeChenExp.Exp.f c)^[n]) := by
  have h : IsOpenMap (Specs.YeChenExp.Exp.f c) :=
    (Homeomorph.mulLeft₀ c hc).isOpenMap.comp Complex.isOpenMap_exp
  induction n with
  | zero => exact (Homeomorph.refl ℂ).isOpenMap
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp h

private theorem affine_chart_open {r s : ℝ} {w ξ : ℂ} (hr : r ≠ 0)
    (hs : s ≠ 0) (hξ : ξ ≠ 0) : IsOpenMap (recordChart r s w ξ) :=
  (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)).isOpenMap.comp
    ((Homeomorph.addLeft w).isOpenMap.comp
      (Homeomorph.mulLeft₀ ((s : ℂ) * ξ)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) hξ)).isOpenMap)

private theorem norm_radial {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : ‖w‖ = α) :
    ‖w / (α : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, hw, div_self hα.ne']


/-- A section beyond the chart ball cannot intersect any of its slice images. -/
private theorem section_separation
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ)
    (hA : Tendsto A (freeFilter V) atTop) (hc : c ≠ 0)
    (hrep : ∀ n z, Specs.YeChenExp.Exp.PeriodicPoint c n z → Specs.YeChenExp.Exp.Repelling c n z)
    {D : ℝ} (hD : 5 ≤ D) :
    let X := D+2
    let f := Specs.YeChenExp.Exp.f c
    let p := fun j i => (competitionReturns (F j.1) i j.2).1
    let q := fun j i => (competitionReturns (F j.1) i j.2).2
    let a := fun j i => (competitionLengths (F j.1) i).1
    let b := fun j i => (competitionLengths (F j.1) i).2
    let chart := fun j i => competitionChart (F j.1) i j.2
    let Φ := fun j i => competitionAnnulus (F j.1) i j.2 (W j i)
    (∀ᶠ j in jointFilter (freeFilter V) (freeFilter U), ∀ i,
      ∀ t : ℤ, ∀ y ∈ Icc 0 (annulusSliceHeight (p j i) (q j i) (a j i) (b j i) t),
        let Z := annulusSliceCoordinate f (chart j i) univ (W j i) (p j i) (q j i)
          (a j i) (b j i) t X y
        ‖Z - ((X : ℂ) + (y : ℂ) * Complex.I)‖ < 1 / 2 ∧
          Φ j i X (↑(annulusBaseHeight (p j i) (q j i) (a j i) (b j i) t + y)) =
            annulusIterateChart f (chart j i) (p j i) (q j i) t Z) →
    ∀ᶠ j in jointFilter (freeFilter V) (freeFilter U), ∀ i, ∀ t : ℤ,
      annulusIterateChart f (chart j i) (p j i) (q j i) t '' Metric.ball 0 D ⊆
        (annulusCrossSection (Φ j i) X)ᶜ := by
  intro X f p q a b chart Φ hcoordinates
  apply (competition_eventually_forall V F _).2
  intro i
  obtain ⟨_, _, a₀, b₀, _, _, hreturn, _, _⟩ := competitionOrientedReturns V F i hA hc hrep
  obtain ⟨_, _, _, _, _, _, _, htimes, _, _, _, hoverlap⟩ := hreturn
  obtain ⟨_, hsep⟩ := hoverlap (isCompact_closedBall (0 : ℂ) (X+3))
    (subset_univ _ : Metric.closedBall (0 : ℂ) (X+3) ⊆ returnStrip univ)
  filter_upwards [htimes, hsep (1/2) (by norm_num), hcoordinates] with j hpq hsepj hcoords t z hz
  rcases hz with ⟨Z, hZ, rfl⟩
  intro hz
  obtain ⟨v, hv⟩ := hz
  have hβ := ((F j.1).row (i j)).2.2.2.2.2.2.2.1
  have hab : 0 < a j (i j) ∧ a j (i j) ≤ 2 ∧ 0 < b j (i j) ∧ b j (i j) ≤ 2 := by
    let lengths : ℝ × ℝ :=
      if (F j.1).ξ (i j) = (F j.1).w (i j) / (α : ℂ)
      then (1, 1 + (F j.1).β (i j)) else (1 + (F j.1).β (i j), 1)
    change 0 < lengths.1 ∧ lengths.1 ≤ 2 ∧ 0 < lengths.2 ∧ lengths.2 ≤ 2
    dsimp only [lengths]
    split <;> dsimp <;>
      exact ⟨by linarith [hβ.1], by linarith [hβ.2], by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨_, hslices⟩ := height_cells hpq.1 hpq.2 hab.1 hab.2.2.1
  obtain ⟨s, y, hy, hv'⟩ := hslices v
  let Y := annulusSliceCoordinate f (chart j (i j)) univ (W j (i j))
    (p j (i j)) (q j (i j)) (a j (i j)) (b j (i j)) s X y
  obtain ⟨herr, hval⟩ := hcoords (i j) s y ⟨hy.1, hy.2.le⟩
  have hy2 : y ≤ 2 := hy.2.le.trans (by
    change (if annulusTime (p j (i j)) (q j (i j)) s < q j (i j)
      then a j (i j) else b j (i j)) ≤ 2
    split
    · exact hab.2.1
    · exact hab.2.2.2)
  have hY : Y ∈ Metric.closedBall (0 : ℂ) (X+3) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hh := norm_sub_le_norm_sub_add_norm_sub Y ((X : ℂ) + (y : ℂ) * Complex.I) 0
    simp only [sub_zero] at hh
    have hbnd := norm_add_le (X : ℂ) ((y : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy.1,
      abs_of_nonneg (show 0 ≤ X by dsimp [X]; linarith)] at hbnd
    linarith
  have hZ' : Z ∈ Metric.closedBall (0 : ℂ) (X+3) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖Z‖ < D := by simpa using hZ
    dsimp [X]
    linarith
  have heq : annulusIterateChart f (chart j (i j)) (p j (i j)) (q j (i j)) t Z =
      annulusIterateChart f (chart j (i j)) (p j (i j)) (q j (i j)) s Y :=
    hv.symm.trans ((congrArg (Φ j (i j) X) hv').symm.trans hval)
  have htime : 0 < returnTime (p j (i j)) (q j (i j)) := Nat.add_pos_left hpq.1 _
  obtain ⟨m, k, _, _, he⟩ := hsepj _ _ Z Y
    (annulusTime_lt htime t) (annulusTime_lt htime s) hZ' hY heq
  have hYre := (Complex.abs_re_le_norm _).trans_lt herr
  have hZYre := (Complex.abs_re_le_norm _).trans_lt he
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hYre hZYre
  have hZre := Complex.re_le_norm Z
  have hzD : ‖Z‖ < D := by simpa using hZ
  dsimp [X] at hYre
  linarith [(abs_lt.mp hYre).1, (abs_lt.mp hZYre).1]


theorem competitionCrossingDepth_conditional (crossing : competitionCrossingDerivative_type) :
    competitionCrossingDepth_type := by
  intro c Γ E μ U r α ν A b₀ V hreg hΓ hr hsource hentry hdist hA F δ W N R J
    hN hR hdom hIR g f S Φ D label T p q a b chart hgeom hcoordinate hdepth hJ
  obtain ⟨C, hC, hdistort⟩ := intervalDistortion hR.1 hIR
  obtain ⟨K, hK, hcross⟩ :=
    crossing V hreg hΓ hr hsource hentry hdist hA F δ W N R J hN hR hdom hIR
      ((hgeom (-3) 3 le_rfl le_rfl).mono fun j hj i => (hj i).1)
      (fun ε hε => (hcoordinate (-3) 3 le_rfl le_rfl ε hε).mono fun j hj i t y hy =>
        by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
          (hj i t (-1) (by norm_num) y hy).1) hJ
  let Bnd := 9 + C*K
  let X := Bnd + 2
  have hCK : 0 ≤ C*K := mul_nonneg (zero_le_one.trans hC) hK
  have hBnd : 5 ≤ Bnd := by dsimp [Bnd]; linarith
  have hX : 3 ≤ X := by dsimp [X]; linarith
  have hcoordX := (hcoordinate (-3) X le_rfl hX (1/2) (by norm_num)).mono fun j hj u t y hy =>
    hj u t X ⟨by linarith, le_rfl⟩ y hy
  have hsep := section_separation V F W hA hreg.1.1 hreg.1.2.2.1 hBnd hcoordX
  refine ⟨X + 2, by linarith, ?_⟩
  filter_upwards [hcross 1 zero_lt_one, hgeom (-3) X le_rfl hX,
    hdepth X (by linarith) 1 zero_lt_one, hsep,
    competition_return_bound V F hA Bnd, hJ] with j hjcross hjgeom hjdepth hjsep hjreturn hjJ
  intro x hx i hi l u htime hxout hxin
  obtain ⟨v, t, Z, hv, hZ, _, hboundary, hstart, hslice, _, _, hB, _, hBval, hBderiv⟩ :=
    hjcross x hx i hi l u htime hxout hxin
  let k := annulusTime (p j u) (q j u) t
  let m := l + T j u - k
  let d := T j u - k
  let w := (F j.1).w u
  let s := (F j.1).s u
  let ξ := w / (α : ℂ)
  let B := fun z => (f^[m]) (J j x z) / (r j.2 : ℂ)
  let G := fun z : ℝ => (f^[l]) (J j x (z : ℂ))
  let Ξ := annulusIterateChart f (chart j u) (p j u) (q j u) t
  let P := f^[d]
  have hrj : r j.2 ≠ 0 := (hr.1 j.2).ne'
  have hs : 0 < s := ((F j.1).row u).2.2.2.2.2.1
  have hξ : ‖ξ‖ = 1 :=
    norm_radial ((F j.1).row u).2.2.2.1 ((F j.1).row u).2.2.2.2.1
  have hf : Continuous f := continuous_const.mul Complex.continuous_exp
  have hcontChart : Continuous (chart j u) := by
    change Continuous (fun z : ℂ => (r j.2 : ℂ) * (w + (s : ℂ) * ξ * z))
    fun_prop
  have hcontΞ : Continuous Ξ := (hf.iterate k).comp hcontChart
  have hopenΞ : IsOpenMap Ξ := (exponential_iterate_open hreg.1.1 k).comp
    (affine_chart_open hrj hs.ne' (norm_pos_iff.mp (by rw [hξ]; exact zero_lt_one)))
  have hcontG : ContinuousOn G (Icc 1 N) := by
    apply (hf.iterate l).comp_continuousOn
    have hJcont : ContinuousOn (J j x) R :=
      fun z hz => ((hjJ x hx i hi).2.1.1.2 z hz).continuousAt.continuousWithinAt
    exact hJcont.comp Complex.continuous_ofReal.continuousOn (mapsTo_iff_image_subset.mpr hIR)
  have hG (t₀ : ℝ) : P (G t₀) / (r j.2 : ℂ) = B (t₀ : ℂ) := by
    have he : d + l = m := by
      have hle : k < T j u := hslice
      dsimp only [d, m]
      omega
    change (f^[d]) ((f^[l]) _) / _ = (f^[m]) _ / _
    rw [← Function.iterate_add_apply, he]
  have hΞ (z : ℂ) : recordChartIterate c (r j.2) s w ξ (T j u) z =
      (P (Ξ z) / (r j.2 : ℂ) - w) / ((s : ℂ) * ξ) := by
    have he : d + k = T j u := Nat.sub_add_cancel hslice.le
    change _ = ((f^[d]) ((f^[k]) (chart j u z)) / _ - _) / _
    rw [← Function.iterate_add_apply, he]
    rfl
  -- Compare the projection of the path to the full return on the chart sphere.
  have hpath : G '' Icc 1 N ⊆ Ξ '' Metric.ball 0 Bnd := by
    apply path_stays_in_chart (P := P) hcontG hcontΞ hopenΞ hv
      (by rw [Metric.mem_ball, dist_zero_right]; linarith) hstart
    intro v' hv' z hz heq
    have hnorm := hjreturn u z (by simpa using hz)
    have hdiff : ‖B (v' : ℂ) - w‖ ≤ (6 + C*K) * s := by
      have h₁ := hdistort B hB v hv v' hv'
      have h₂ := mul_le_mul_of_nonneg_left hBderiv (zero_le_one.trans hC)
      calc
        _ ≤ ‖B (v' : ℂ) - B (v : ℂ)‖ + ‖B (v : ℂ) - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * (K * s) + 6 * s := add_le_add (h₁.trans h₂) hBval
        _ = _ := by ring
    rw [hΞ, ← heq, hG, norm_div, norm_mul, hξ, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] at hnorm
    have hmax : ‖B (v' : ℂ) - w‖ / s ≤ 6 + C*K := (div_le_iff₀ hs).mpr hdiff
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [Bnd]
    linarith
  have hstartOut : G v ∉ annulusInnerDisk (Φ j u) X := by
    have hnest := (hjgeom u).2.2 (-1) ⟨by norm_num, by linarith⟩ X
      ⟨by linarith, le_rfl⟩ (by linarith)
    intro hg
    exact (hnest (subset_closure hg)).1 hboundary
  have hendOut : G N ∉ annulusInnerDisk (Φ j u) X :=
    chart_image_outside hcontΞ (hjsep u t) (hpath (mem_image_of_mem _ hv))
      (hpath (mem_image_of_mem _ ⟨hN.le, le_rfl⟩)) hstartOut
  have hbound := (hjdepth u).2.2 (G N) ⟨hxin, hendOut⟩
  change competitionDepth (F j.1) u j.2 (W j u) (G N) ≤ ENNReal.ofReal (X + 2)
  have he : 1 * (X - (-1)) + 1 = X + 2 := by ring
  rw [he] at hbound
  exact hbound

end YeChenExp

theorem _root_.«YeChenExp».«competitionCrossingDepth» : _root_.«Specs».«YeChenExp».«L252».«competitionCrossingDepth_type» :=
  @_root_.«YeChenExp».«competitionCrossingDepth_conditional» (@_root_.«YeChenExp».«competitionCrossingDerivative»)

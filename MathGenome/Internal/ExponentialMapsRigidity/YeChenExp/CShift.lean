import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRepeat
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CActive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergy
noncomputable section

open Filter Function Set Metric
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CShift Specs.YeChenExp.CEnergy
open Specs.YeChenExp.CInverse Specs.YeChenExp.CEnergyDef

open private mem_activeIntervalLags from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount

private theorem shiftMultiplicity (energy : energy_type)
    (l : Filter ℕ) (c : ℂ) (Γ : Set ℂ) (x : ℕ → ℂ) (q m a b : ℕ → ℕ)
    (rStar : ℕ → ℝ) (c₃ : ℝ) (hc₃ : 0 < c₃)
    (hinterval : ∀ᶠ n in l, EnergyInterval c Γ (x n) (q n) (m n) (a n) (b n) (rStar n) ∧
      PuzzlePieceDefined c Γ (m n + a n) 0 ∧
      c₃ ≤ intervalEnergy c Γ (x n) (q n) (m n) (a n) (b n))
    (hr : Tendsto (fun n => centralRadius c Γ (m n + a n) / rStar n) l (𝓝 0)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      shortIntervalMultiplicity η 0 (activeIntervalLags c Γ (x n) (q n) (m n) (a n) (b n))
        (lagPoint c (x n) (q n)) (lagRadius c Γ (x n) (q n) (m n))) l atTop := by
  let E := fun n => intervalEnergy c Γ (x n) (q n) (m n) (a n) (b n)
  let s := fun n => centralRadius c Γ (m n + a n) / rStar n
  have hpos : ∀ᶠ n in l, c₃ ≤ E n := hinterval.mono fun _ hn => hn.2.2
  apply shortIntervalMultiplicity_tendsto_of_energy l (fun _ => 0) _ _ _ E
    (hpos.mono fun _ hn => hc₃.le.trans hn) ⟨c₃, hc₃, hpos⟩
  intro η hη N
  let K : ℝ := max 1 (N : ℝ)
  obtain ⟨ε, C, C', hε, hC, hC', henergy⟩ := energy c Γ η K hη (le_max_left _ _)
  let T := {n | shortIntervalMultiplicity η 0
      (activeIntervalLags c Γ (x n) (q n) (m n) (a n) (b n))
        (lagPoint c (x n) (q n)) (lagRadius c Γ (x n) (q n) (m n)) ≤ N}
  change Tendsto E (l ⊓ 𝓟 T) (𝓝 0)
  have hbound : ∀ᶠ n in l ⊓ 𝓟 T, E n ≤ C * s n ^ (1 / 400 : ℝ) := by
    rw [eventually_inf_principal]
    filter_upwards [hinterval, hr.eventually (gt_mem_nhds hε)] with n hn hs hT
    have hM : (shortIntervalMultiplicity η 0
        (activeIntervalLags c Γ (x n) (q n) (m n) (a n) (b n))
          (lagPoint c (x n) (q n)) (lagRadius c Γ (x n) (q n) (m n)) : ℝ) ≤ K :=
      (Nat.cast_le.mpr hT).trans (le_max_right _ _)
    have hm := (shortIntervalMultiplicityBound_iff hn.1.2.2.1
      (zero_le_one.trans (le_max_left 1 (N : ℝ)))).mpr hM
    exact (henergy (x n) (q n) (m n) (a n) (b n) (rStar n) hn.1 hn.2.1 hm hs.le).1
  have hpow := (Real.continuousAt_rpow_const 0 (1 / 400 : ℝ) (Or.inr (by norm_num))).tendsto
  have hlim : Tendsto (fun n => C * s n ^ (1 / 400 : ℝ)) (l ⊓ 𝓟 T) (𝓝 0) := by
    simpa only [s, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 400 : ℝ) ≠ 0), mul_zero] using
      tendsto_const_nhds.mul (hpow.comp (hr.mono_left inf_le_left))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((hpos.filter_mono inf_le_left).mono fun _ hn => hc₃.le.trans hn) hbound

private def shiftChart (relative : Bool) (y : ℂ) (hy : relative = true → y ≠ 0) :
    ℂ ≃ᵃ[ℂ] ℂ := by
  cases relative with
  | false => exact AffineEquiv.constVAdd ℂ ℂ y
  | true =>
    let A : ℂ →ᵃ[ℂ] ℂ :=
      { toFun := relativeTerminal y
        linear := LinearMap.lsmul ℂ ℂ y
        map_vadd' := by
          intro p v
          change y * (1 + (v + p)) = y * v + y * (1 + p)
          ring }
    obtain ⟨hl, hr⟩ := relativeTerminal_inverse y (hy rfl)
    exact AffineEquiv.ofBijective (show Bijective A from ⟨hl.injective, hr.surjective⟩)

private theorem shiftChart_apply (relative : Bool) (y : ℂ) (hy : relative = true → y ≠ 0) :
    (shiftChart relative y hy : ℂ → ℂ) =
      if relative then relativeTerminal y else additiveTerminal y := by
  cases relative <;> rfl

private theorem shiftChart_symm (relative : Bool) (y : ℂ) (hy : relative = true → y ≠ 0) :
    ((shiftChart relative y hy).symm : ℂ → ℂ) =
      if relative then relativeTerminalInv y else additiveTerminalInv y := by
  funext z
  have h := congrFun (shiftChart_apply relative y hy) ((shiftChart relative y hy).symm z)
  rw [AffineEquiv.apply_symm_apply] at h
  cases relative
  · exact ((additiveTerminal_inverse y).1 _).symm.trans (congrArg (additiveTerminalInv y) h.symm)
  · exact ((relativeTerminal_inverse y (hy rfl)).1 _).symm.trans
      (congrArg (relativeTerminalInv y) h.symm)

private theorem restrictLagInverse {c : ℂ} {U : Set ℂ} {j : ℕ} {y : ℂ}
    {τ h : ℂ → ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (H : IsLagInverse c U j y τ r h) : IsLagInverse c U j y τ s h := by
  have hsub : disk 0 s ⊆ disk 0 r := ball_subset_ball hsr
  exact ⟨hs, H.2.1, ⟨⟨isOpen_ball, fun z hz => H.2.2.1.1.2 z (hsub hz)⟩,
    H.2.2.1.2.mono hsub⟩, H.2.2.2.1.mono_left hsub, H.2.2.2.2.mono hsub⟩

private theorem lagZeroInverse {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {r : ℝ}
    {τ : ℂ ≃ᵃ[ℂ] ℂ} {h : ℂ → ℂ} (hq : 1 ≤ q)
    (hadm : PuzzleAdmissible c Γ x q m) (hτ : τ 0 = lagPoint c x q 0)
    (H : IsLagInverse c (lagPiece c Γ x q m 1) 1 (lagPoint c x q 1) τ r h) :
    IsLagInverse c (lagPiece c Γ x q m 0) 0 (lagPoint c x q 0) τ r τ := by
  have hd : Differentiable ℂ τ :=
    (AffineEquiv.toContinuousAffineEquiv τ).toContinuousAffineMap.differentiable
  refine ⟨H.1, hτ, ⟨⟨isOpen_ball, fun z _ => hd z⟩, τ.injective.injOn⟩, ?_, ?_⟩
  · intro z hz
    have he : f c (h z) = τ z := by
      have H' := H.2.2.2.2 hz
      simpa only [comp_apply, iterate_one, f, Specs.YeChenExp.Exp.f] using H'
    rw [← he]
    have hm := puzzlePiece_mapsTo (n := m) (k := 1) (hadm 1 hq) (H.2.2.2.1 hz)
    have hmark : f c (lagPoint c x q 1) = lagPoint c x q 0 := by
      change f c ((f c)^[q - 1] x) = (f c)^[q - 0] x
      rw [← iterate_succ_apply' (f := f c) (q - 1) x,
        show (q - 1).succ = q - 0 by omega]
    change f c (h z) ∈ puzzlePiece c Γ m (lagPoint c x q 0)
    simpa only [iterate_one, hmark] using hm
  · intro z _
    rfl

private theorem inverseHistory {c x : ℂ} {Γ : Set ℂ} {q m b : ℕ} {r : ℝ}
    {τ : ℂ ≃ᵃ[ℂ] ℂ} {radii : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
    (hc : c ≠ 0) (hr : 0 < r)
    (H : ∀ j ≤ b, IsLagInverse c (lagPiece c Γ x q m j) j (lagPoint c x q j) τ r (h j))
    (hcoh : LagInverseCoherent c b τ radii h)
    (hradii : ∀ j ≤ b, 1 ≤ j → r ≤ radii j) :
    IsAffineInverseHistory (f c) τ r b h := by
  refine ⟨fun z => (hasDerivAt_f c z).differentiableAt, ?_, hr, ⟨fun j hj => (H j hj).2.2.1, ?_⟩,
    fun z _ => congrFun hcoh.1 z⟩
  · by_contra! Hconst
    have he : f c = fun _ => f c 0 := funext fun z => Hconst z 0
    have hz := (hasDerivAt_f c 0).deriv
    rw [he, deriv_const] at hz
    exact f_ne_zero hc 0 hz.symm
  · intro j hj k hk z hz
    by_cases hk₀ : k = 0
    · subst k
      rw [Nat.sub_zero, hcoh.1]
      exact (H j hj).2.2.2.2 hz
    · have h₁ : 1 ≤ k := by omega
      exact hcoh.2 j hj k hk h₁
        ⟨ball_subset_ball (hradii j hj (h₁.trans hk)) hz,
          ball_subset_ball (hradii k (hk.trans hj) h₁) hz⟩

private theorem shiftHistories (relative : Bool) (M c₁ c₂ C₀ : ℝ)
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₀ : 0 < C₀) :
    ∃ κ A B : ℝ, 0 < κ ∧ 0 < A ∧ 0 < B ∧
      ∀ (c x : ℂ) (Γ : Set ℂ) (q m a b : ℕ) (e : ℝ),
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      1 ≤ a → a ≤ b → b ≤ q →
      (∀ j ∈ Finset.Ico 1 q, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) →
      0 < e → e ≤ C₀ →
      (if relative then 1 ≤ (lagHeight c Γ x q m 0).toReal
        else lagHeight c Γ x q m 0 ≤ ENNReal.ofReal M) →
      let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
      let y := lagPoint c x q
      let τ := if relative then relativeTerminal (y 0) else additiveTerminal (y 0)
      let τinv := if relative then relativeTerminalInv (y 0) else additiveTerminalInv (y 0)
      (∀ i ∈ Finset.Icc a b, c₁ * e ≤ W i ∧ W i ≤ c₂ * e) →
      ∃ (chart : ℂ ≃ᵃ[ℂ] ℂ) (h : ℕ → ℂ → ℂ),
        (chart : ℂ → ℂ) = τ ∧ (chart.symm : ℂ → ℂ) = τinv ∧
        h 0 = τ ∧ IsAffineInverseHistory (f c) chart (κ * e) b h ∧
        (∀ j ≤ b, IsLagInverse c (lagPiece c Γ x q m j) j (y j) τ (κ * e) (h j)) ∧
        ∀ j ∈ Finset.Icc a b,
          A * lagRadius c Γ x q m j ≤ (κ * e) * ‖deriv (h j) 0‖ ∧
          (κ * e) * ‖deriv (h j) 0‖ ≤ B * lagRadius c Γ x q m j := by
  let cap := min c₁ (1 / C₀)
  have hcap : 0 < cap := lt_min hc₁ (one_div_pos.mpr hC₀)
  have hcap₁ : cap ≤ c₁ := min_le_left _ _
  have hcap₀ : cap ≤ 1 / C₀ := min_le_right _ _
  obtain ⟨δa, αa, βa, hδa, hαa, hβa, hadd⟩ := additiveInverseDisks M hM
  obtain ⟨δr, αr, βr, hδr, hαr, hβr, hrel⟩ := relativeInverseDisks M hM
  let δ := if relative then δr else δa
  let α := if relative then αr else αa
  let β := if relative then βr else βa
  have hδ : 0 < δ := by cases relative <;> assumption
  have hα : 0 < α := by cases relative <;> assumption
  have hβ : 0 < β := by cases relative <;> assumption
  let κ := δ * cap
  have hκ : 0 < κ := mul_pos hδ hcap
  refine ⟨κ, κ * α / c₂, κ * β / c₁, hκ, div_pos (mul_pos hκ hα) hc₂,
    div_pos (mul_pos hκ hβ) hc₁, ?_⟩
  intro c x Γ q m a b e hΓ hadm ha hab hb hheight he he₀ hterminal W y τ τinv hW
  have hr : 0 < κ * e := mul_pos hκ he
  have hb₁ : 1 ≤ b := ha.trans hab
  have hqb : 0 < q := by omega
  have hy₀ : y 0 ≠ 0 := by
    change (f c)^[q - 0] x ≠ 0
    rw [Nat.sub_zero]
    exact iterate_ne_zero hΓ.1 hqb x
  let chart := shiftChart relative (y 0) (fun _ => hy₀)
  have hchart : (chart : ℂ → ℂ) = τ := shiftChart_apply relative _ _
  have hchartInv : (chart.symm : ℂ → ℂ) = τinv := shiftChart_symm relative _ _
  have hz : chart 0 = y 0 := by
    rw [show chart 0 = τ 0 from congrFun hchart 0]
    cases relative <;> simp [τ, Specs.YeChenExp.CWidthDef.relativeTerminal,
      Specs.YeChenExp.CWidthDef.additiveTerminal]
  have hheight' : ∀ j ∈ Finset.Ico 1 b, lagHeight c Γ x q m j ≤ ENNReal.ofReal M := by
    intro j hj
    obtain ⟨h₁, hjb⟩ := Finset.mem_Ico.mp hj
    exact hheight j (Finset.mem_Ico.mpr ⟨h₁, hjb.trans_le hb⟩)
  have hcapE : cap * e ≤ 1 :=
    calc
      cap * e ≤ (1 / C₀) * e := mul_le_mul_of_nonneg_right hcap₀ he.le
      _ ≤ (1 / C₀) * C₀ := mul_le_mul_of_nonneg_left he₀ (one_div_pos.mpr hC₀).le
      _ = 1 := one_div_mul_cancel hC₀.ne'
  have hwlast := (hW b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).1
  have core (radii : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
      (hcoh : LagInverseCoherent c b τ radii h)
      (hrad : ∀ j ≤ b, 1 ≤ j → κ * e ≤ radii j)
      (hbranch : ∀ j ≤ b, 1 ≤ j →
        IsLagInverse c (lagPiece c Γ x q m j) j (y j) τ (radii j) (h j) ∧
        α * (lagRadius c Γ x q m j / W j) ≤ ‖deriv (h j) 0‖ ∧
        ‖deriv (h j) 0‖ ≤ β * (lagRadius c Γ x q m j / W j)) :
      ∃ (chart : ℂ ≃ᵃ[ℂ] ℂ) (h : ℕ → ℂ → ℂ),
        (chart : ℂ → ℂ) = τ ∧ (chart.symm : ℂ → ℂ) = τinv ∧
        h 0 = τ ∧ IsAffineInverseHistory (f c) chart (κ * e) b h ∧
        (∀ j ≤ b, IsLagInverse c (lagPiece c Γ x q m j) j (y j) τ (κ * e) (h j)) ∧
        ∀ j ∈ Finset.Icc a b,
          (κ * α / c₂) * lagRadius c Γ x q m j ≤ (κ * e) * ‖deriv (h j) 0‖ ∧
          (κ * e) * ‖deriv (h j) 0‖ ≤ (κ * β / c₁) * lagRadius c Γ x q m j := by
    have hbpos j (hj : j ≤ b) (hj' : 1 ≤ j) :=
      restrictLagInverse hr (hrad j hj hj') (hbranch j hj hj').1
    have hbAll : ∀ j ≤ b, IsLagInverse c (lagPiece c Γ x q m j) j (y j)
        (chart : ℂ → ℂ) (κ * e) (h j) := by
      intro j hj
      by_cases hjz : j = 0
      · subst j
        rw [hcoh.1, ← hchart]
        exact lagZeroInverse (hb₁.trans hb) hadm hz (hchart ▸ hbpos 1 hb₁ le_rfl)
      · rw [hchart]
        exact hbpos j hj (by omega)
    refine ⟨chart, h, hchart, hchartInv, hcoh.1,
      inverseHistory hΓ.1 hr hbAll (hchart ▸ hcoh) hrad, ?_, ?_⟩
    · simpa only [hchart] using hbAll
    · intro j hj
      obtain ⟨haj, hjb⟩ := Finset.mem_Icc.mp hj
      have hρ := (lagRadius_pos hΓ hadm (hjb.trans hb)).le
      obtain ⟨hwlo, hwhi⟩ := hW j hj
      have hwpos := (mul_pos hc₁ he).trans_le hwlo
      obtain ⟨_, hlow, hhigh⟩ := hbranch j hjb (ha.trans haj)
      have hlo' : lagRadius c Γ x q m j / (c₂ * e) ≤ lagRadius c Γ x q m j / W j :=
        div_le_div_of_nonneg_left hρ hwpos hwhi
      have hhi' : lagRadius c Γ x q m j / W j ≤ lagRadius c Γ x q m j / (c₁ * e) :=
        div_le_div_of_nonneg_left hρ (mul_pos hc₁ he) hwlo
      constructor
      · calc
          _ = (κ * e) * (α * (lagRadius c Γ x q m j / (c₂ * e))) := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hlo' hα.le).trans hlow) hr.le
      · calc
          _ ≤ (κ * e) * (β * (lagRadius c Γ x q m j / (c₁ * e))) :=
            mul_le_mul_of_nonneg_left (hhigh.trans (mul_le_mul_of_nonneg_left hhi' hβ.le)) hr.le
          _ = _ := by field_simp
  cases relative with
  | false =>
    obtain ⟨h, hcoh, _, hh⟩ := hadd hΓ hadm b hb hterminal hheight'
    have hmono := (width_steps false c Γ x q m hΓ hadm (by simp)).2.1
    apply core (fun j => δ * W j) h hcoh
    · intro j hj _
      rw [show κ * e = δ * (cap * e) by simp [κ, mul_assoc]]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hcap₁ he.le).trans
          (hwlast.trans (hmono j b (Nat.zero_le j) hj hb))) hδ.le
    · exact fun j hj _ => hh j hj
  | true =>
    have hactive : 0 ∈ lagPiece c Γ x q m 0 := by
      by_contra h
      have hz := lagHeight_of_zero_not_mem c Γ x q m 0 h
      change 1 ≤ (lagHeight c Γ x q m 0).toReal at hterminal
      rw [hz, ENNReal.toReal_zero] at hterminal
      norm_num at hterminal
    have heq := (puzzleActive_iff (Nat.zero_le q) (hadm 0 (Nat.zero_le q))).mp
      ⟨Nat.zero_le q, hactive⟩
    obtain ⟨h, g, hcoh, _, _, hh⟩ := hrel hΓ hadm b hb hb₁ heq hterminal hheight'
    have hmono := (width_steps true c Γ x q m hΓ hadm (fun _ => ⟨hactive, hy₀⟩)).2.1
    apply core (fun j => if j = 0 then δ else δ * relativeInverseWidth (W j)) h hcoh
    · intro j hj hj₁
      rw [ite_eq_right (by omega), show κ * e = δ * (cap * e) by simp [κ, mul_assoc]]
      exact mul_le_mul_of_nonneg_left (le_min hcapE
        ((mul_le_mul_of_nonneg_right hcap₁ he.le).trans (hwlast.trans (hmono j b hj₁ hj hb)))) hδ.le
    · intro j hj hj₁
      obtain ⟨hhj, _, hlo, hhi, _⟩ := hh j hj₁ hj
      exact ⟨hhj, hlo, hhi⟩

private theorem rescaleUniformlyOn {l : Filter ℕ} {κ R : ℝ} {e : ℕ → ℝ}
    {F : ℕ → ℂ → ℂ} (hκ : 0 < κ)
    (he : ∀ᶠ n in l, 0 < e n)
    (h : TendstoUniformlyOn (fun n z => F n (((κ * e n : ℝ) : ℂ) * z) /
      ((κ * e n : ℝ) : ℂ)) id l (closedBall (0 : ℂ) R)) :
    TendstoUniformlyOn (fun n z => F n ((e n : ℂ) * z) / (e n : ℂ))
      id l (closedBall (0 : ℂ) (κ * R)) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [he, h (ε / κ) (div_pos hε hκ)] with n hen hn
  intro z hz
  let w := z / (κ : ℂ)
  have hw : w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
    exact (div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using mem_closedBall_zero_iff.mp hz)
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have he' : (e n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hen.ne'
  have heq : ((κ * e n : ℝ) : ℂ) * w = (e n : ℂ) * z := by
    push_cast
    dsimp [w]
    field_simp
  have hdiff : F n ((e n : ℂ) * z) / (e n : ℂ) - z =
      (κ : ℂ) * (F n ((e n : ℂ) * z) / ((κ * e n : ℝ) : ℂ) - w) := by
    push_cast
    dsimp [w]
    field_simp
  have hd := hn w hw
  rw [heq] at hd
  change dist z (F n ((e n : ℂ) * z) / (e n : ℂ)) < ε
  rw [dist_comm, dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  rw [dist_comm, dist_eq_norm] at hd
  exact (lt_div_iff₀ hκ).mp hd |>.trans_eq' (mul_comm _ _)

private theorem mapsTo_of_rescaledUniformlyOn {l : Filter ℕ} {e : ℕ → ℝ}
    {F : ℕ → ℂ → ℂ} {d : ℝ} (hd : 0 < d) (he : ∀ᶠ n in l, 0 < e n)
    (h : TendstoUniformlyOn (fun n z => F n ((e n : ℂ) * z) / (e n : ℂ))
      id l (closedBall (0 : ℂ) d)) :
    ∀ᶠ n in l, MapsTo (F n) (disk 0 (d * e n)) (disk 0 ((2 * d) * e n)) := by
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp h d hd] with n hen hn
  intro v hv
  let z := v / (e n : ℂ)
  have he' : (e n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hen.ne'
  have hv' : ‖v‖ < d * e n := mem_ball_zero_iff.mp hv
  have hz : ‖z‖ < d := by
    dsimp [z]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hen]
    exact (div_lt_iff₀ hen).mpr hv'
  have herr := hn z (mem_closedBall_zero_iff.mpr hz.le)
  have hinput : (e n : ℂ) * z = v := by simp [z, mul_div_cancel₀ _ he']
  change dist z (F n ((e n : ℂ) * z) / (e n : ℂ)) < d at herr
  rw [hinput, dist_comm, dist_eq_norm] at herr
  have hout : ‖F n v / (e n : ℂ)‖ < 2 * d := by
    calc
      _ = ‖(F n v / (e n : ℂ) - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖F n v / (e n : ℂ) - z‖ + ‖z‖ := norm_add_le _ _
      _ < 2 * d := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hen] at hout
  exact mem_ball_zero_iff.mpr ((div_lt_iff₀ hen).mp hout)

private theorem shiftPeriod {c x : ℂ} {Γ : Set ℂ} {q m I D : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hI : 0 < I) (hD : 0 < D) (hi : PuzzleActive c Γ x q m I)
    (hj : PuzzleActive c Γ x q m (I + D)) :
    leastPeriod c Γ (m + I + D) ≤ D := by
  have hp := PuzzleActive.centralPrefix hΓ hadm hj
  have hper := (activeLag_predecessor hΓ hadm hj hD (by omega)).2.2.mp
    (by simpa only [Nat.add_sub_cancel] using hi)
  apply (leastPeriod_spec c Γ (m + I + D) (by omega)
    (fun k hk => hp k (by omega))).2.2
  exact ⟨hD, by omega, by rwa [show m + I + D - D = m + (I + D - D) by omega]⟩

theorem shortShift_conditional (energy : energy_type) : shortShift_type := by
  intro relative M c₁ c₂ c₃ C₀ hM hc₁ hc₂ hc₃ hC₀
  obtain ⟨κ, A, B, hκ, hA, hB, histories⟩ := shiftHistories relative M c₁ c₂ C₀ hM hc₁ hc₂ hC₀
  let d := κ * (1 / 8 : ℝ)
  have hd : 0 < d := mul_pos hκ (by norm_num)
  refine ⟨d, hd, ?_⟩
  intro l hl c Γ x q m a b e rStar y u W τ τinv hdata hterminal hrad
  let S := fun n => activeIntervalLags c Γ (x n) (q n) (m n) (a n) (b n)
  let ρ := fun n => lagRadius c Γ (x n) (q n) (m n)
  let r := fun n => κ * e n
  have he : ∀ᶠ n in l, 0 < e n := hdata.mono fun _ hn => hn.2.2.2.1
  have ht : ∀ᶠ n in l, if relative then 1 ≤ (u n 0).toReal
      else u n 0 ≤ ENNReal.ofReal M := by
    cases relative
    · exact hterminal
    · exact (tendsto_atTop.1 hterminal) 1
  let P := fun n (chart : ℂ ≃ᵃ[ℂ] ℂ) (h : ℕ → ℂ → ℂ) =>
    (chart : ℂ → ℂ) = τ n ∧ (chart.symm : ℂ → ℂ) = τinv n ∧
    h 0 = τ n ∧ IsAffineInverseHistory (f c) chart (r n) (b n) h ∧
    (∀ j ≤ b n, IsLagInverse c (lagPiece c Γ (x n) (q n) (m n) j) j (y n j) (τ n) (r n) (h j)) ∧
    ∀ j ∈ Finset.Icc (a n) (b n),
      A * ρ n j ≤ r n * ‖deriv (h j) 0‖ ∧ r n * ‖deriv (h j) 0‖ ≤ B * ρ n j
  have hP : ∀ᶠ n in l, ∃ p : (ℂ ≃ᵃ[ℂ] ℂ) × (ℕ → ℂ → ℂ), P n p.1 p.2 := by
    filter_upwards [hdata, ht] with n hn htn
    rcases hn with ⟨hi, hdef, hh, hep, he₀, hw, hE⟩
    obtain ⟨chart, h, hp⟩ := histories c (x n) Γ (q n) (m n) (a n) (b n) (e n)
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hh hep he₀ htn hw
    exact ⟨(chart, h), hp⟩
  classical
  let p := fun n => if h : ∃ p : (ℂ ≃ᵃ[ℂ] ℂ) × (ℕ → ℂ → ℂ), P n p.1 p.2
    then Classical.choose h else (AffineEquiv.refl ℂ ℂ, fun _ => id)
  let chart := fun n => (p n).1
  let h := fun n => (p n).2
  have hp : ∀ᶠ n in l, P n (chart n) (h n) := hP.mono fun n hn => by
    simpa only [chart, h, p, dite_eq_left hn] using Classical.choose_spec hn
  have hS : ∀ᶠ n in l, ∀ j ∈ S n, 0 < j ∧ j ≤ b n ∧ 0 < ρ n j := by
    filter_upwards [hdata] with n hn j hj
    have hj' := mem_activeIntervalLags.mp hj
    exact ⟨hn.1.2.2.1.trans hj'.1.1, hj'.1.2,
      lagRadius_pos hn.1.1 hn.1.2.1 (hj'.1.2.trans hn.1.2.2.2.2.1)⟩
  have hmult := shiftMultiplicity energy l c Γ x q m a b rStar c₃ hc₃
    (hdata.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.2.2.2.2⟩) hrad
  have hmarks : ∀ᶠ n in l, ∀ j ∈ S n, historyMark (h n) j = y n j := by
    filter_upwards [hp] with n hn j hj
    exact (hn.2.2.2.2.1 j (mem_activeIntervalLags.mp hj).1.2).2.1
  have hmult' : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => shortIntervalMultiplicity η 0 (S n) (historyMark (h n)) (ρ n)) l atTop := by
    intro η hη
    apply (hmult η hη).congr'
    filter_upwards [hmarks] with n hn
    unfold shortIntervalMultiplicity Specs.YeChenExp.CHistoryDef.shortIntervalMultiplicity
    congr 1
    ext N
    have hcluster (s : ℝ) (z : ℂ) (v : ℝ) :
        shortIntervalCluster η 0 (S n) (y n) (ρ n) s z v =
          shortIntervalCluster η 0 (S n) (historyMark (h n)) (ρ n) s z v := by
      classical
      unfold shortIntervalCluster Specs.YeChenExp.CHistoryDef.shortIntervalCluster
      exact Finset.filter_congr fun j hj => by rw [hn j hj]
    change (∃ (u : ℝ) (z : ℂ) (s : ℝ), 1 ≤ u ∧ 0 < s ∧
      (shortIntervalCluster η 0 (S n) (y n) (ρ n) u z s).card = N) ↔
      (∃ (u : ℝ) (z : ℂ) (s : ℝ), 1 ≤ u ∧ 0 < s ∧
        (shortIntervalCluster η 0 (S n) (historyMark (h n)) (ρ n) u z s).card = N)
    simp only [hcluster]
  obtain ⟨I, D, hID, hshort, hback, hexact, hforward⟩ :=
    repeatedHistoryBranch l hl (f c) chart r (fun _ => 0) b h S ρ
      (hp.mono fun _ hn => hn.2.2.2.1) hS
      ⟨A, B, hA, hB, hp.mono fun _ hn j hj =>
        hn.2.2.2.2.2 j (Finset.mem_Icc.mpr (mem_activeIntervalLags.mp hj).1)⟩ hmult'
  have hsmall : d ≤ κ * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (by norm_num) hκ.le
  have hscale n (hen : 0 < e n) : d * e n ≤ r n / 2 := by
    calc
      _ ≤ (κ * (1 / 2 : ℝ)) * e n := mul_le_mul_of_nonneg_right hsmall hen.le
      _ = _ := by dsimp [r]; ring
  have hback' : TendstoUniformlyOn
      (fun n z => Specs.YeChenExp.CWidthDef.affineInverseBranch (τinv n) (h n (D n))
        ((e n : ℂ) * z) / (e n : ℂ)) id l (closedBall (0 : ℂ) d) := by
    have H := rescaleUniformlyOn hκ he (F := fun n => normalizedBranch (chart n) (h n) (D n))
      (R := 1 / 2) hback
    apply (H.mono (closedBall_subset_closedBall hsmall)).congr
    filter_upwards [hp] with n hn z _
    simp only [normalizedBranch, Specs.YeChenExp.CHistoryDef.normalizedBranch,
      Specs.YeChenExp.CWidthDef.affineInverseBranch, hn.2.1]
  have hmaps := mapsTo_of_rescaledUniformlyOn hd he hback'
  refine ⟨h, I, D, ?_, by simpa using hshort, hback', ?_⟩
  · filter_upwards [hdata, hp, hID, hexact, hmaps] with n hn hnP hpair hEq hmap
    obtain ⟨hI, hJ, hD⟩ := hpair
    obtain ⟨hIab, hI0⟩ := mem_activeIntervalLags.mp hI
    obtain ⟨hJab, hJ0⟩ := mem_activeIntervalLags.mp hJ
    have hIact : PuzzleActive c Γ (x n) (q n) (m n) (I n) :=
      ⟨hIab.2.trans hn.1.2.2.2.2.1, hI0⟩
    have hJact : PuzzleActive c Γ (x n) (q n) (m n) (I n + D n) :=
      ⟨hJab.2.trans hn.1.2.2.2.2.1, hJ0⟩
    have hIpos := hn.1.2.2.1.trans hIab.1
    have hen := hn.2.2.2.1
    have hradius : (2 * d) * e n ≤ r n := by
      dsimp [d, r]
      nlinarith [mul_pos hκ hen]
    have hsub : disk 0 ((2 * d) * e n) ⊆ disk 0 (r n) := ball_subset_ball hradius
    refine ⟨hnP.2.2.1, ?_, ?_, Finset.mem_Icc.mpr hIab, Finset.mem_Icc.mpr hJab,
      hIact, hJact, hD, shiftPeriod hn.1.1 hn.1.2.1 hIpos hD hIact hJact, hmap, ?_⟩
    · intro j hj
      exact restrictLagInverse (mul_pos (by positivity) hen) hradius (hnP.2.2.2.2.1 j hj)
    · intro j hj k hk
      exact (hnP.2.2.2.1.2.2.2.1.2 j hj k hk).mono hsub
    · intro k hk v hv
      simpa only [Specs.YeChenExp.CHistoryDef.normalizedBranch, Specs.YeChenExp.CWidthDef.affineInverseBranch, hnP.2.1]
        using hEq k hk v (ball_subset_ball (hscale n hen) hv)
  · have H := rescaleUniformlyOn hκ he
      (F := fun n z => (chart n).symm ((f c)^[D n] (chart n z))) (R := 1 / 8) hforward
    apply H.congr
    filter_upwards [hp] with n hn z _
    simp only [Specs.YeChenExp.CWidthDef.affineForwardIterate, comp_apply, hn.1, hn.2.1]
    rfl

end YeChenExp

theorem _root_.«YeChenExp».«shortShift» : _root_.«Specs».«YeChenExp».«CShift».«shortShift_type» :=
  @_root_.«YeChenExp».«shortShift_conditional» (@_root_.«YeChenExp».«energy»)

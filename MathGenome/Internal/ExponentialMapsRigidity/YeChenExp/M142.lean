import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M142
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVisitCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MUni
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordNormal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointInjective
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDisplace
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FiniteArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNonradial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Harmonic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.SchottkyPropagation

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVisitCompare
open Function Set Metric Filter MeasureTheory
open scoped ENNReal Asymptotics Topology

namespace YeChenExp

open private markedInverse_hasDerivAt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfLift
open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem record_derivative_norm {c : ℂ} {p : ℕ} (hp : 1 ≤ p) :
    ‖D c p‖ = ‖a c p‖ * ‖D c (p - 1)‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp only [Nat.succ_sub_one]
  have h := (hasDerivAt_f c (a c n)).comp 0 (hasDerivAt_iterate c n 0)
  change HasDerivAt ((f c) ∘ (f c)^[n]) (f c (a c n) * _) 0 at h
  rw [← iterate_succ'] at h
  have ha : a c (n + 1) = f c (a c n) := iterate_succ_apply' _ _ _
  rw [show D c (n + 1) = _ from h.deriv, ha, norm_mul]
  rw [show D c n = _ from (hasDerivAt_iterate c n 0).deriv]

private theorem large_derivative_return {c : ℂ} {p : ℕ} {κ r ε M α β : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r) (hκ : 0 < κ) (hε : 0 < ε) (hM : 0 < M)
    (hα : 0 < α) (hβ : 0 < β)
    (ha : ‖a c p‖ = r) (hεp : ε ≤ ‖D c p‖) (hpM : ‖D c p‖ ≤ M)
    (hu : UnivalentOn (disk 0 (κ * r)) ((f c)^[p]))
    (hKoebe : ∀ (F : ℂ → ℂ) (R : ℝ), 0 < R → UnivalentOn (disk 0 R) F →
      ∀ z ∈ closedBall (0 : ℂ) (R / 2),
        α * ‖deriv F 0‖ ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ β * ‖deriv F 0‖) :
    ∃ ξ : ℂ, ‖ξ‖ ≤ (κ / 2) * r ∧
      ‖(f c)^[p] ξ‖ / r = Real.exp (-(κ * ε / 16)) ∧
      (β * M)⁻¹ * r ≤ ‖deriv ((f c)^[p - 1]) ξ‖⁻¹ ∧
      ‖deriv ((f c)^[p - 1]) ξ‖⁻¹ ≤ (α * ε)⁻¹ * r := by
  let F := (f c)^[p - 1]
  let R := κ * r
  have hR : 0 < R := mul_pos hκ hr
  have hF : UnivalentOn (disk 0 R) F := by
    refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c (p - 1) z).differentiableAt⟩, ?_⟩
    have heq : (f c)^[p] = f c ∘ F := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, iterate_succ']
    intro x hx y hy hxy
    exact hu.2 hx hy (by rw [heq]; exact congrArg (f c) hxy)
  have hnorm : ‖D c p‖ = r * ‖deriv F 0‖ := by
    rw [record_derivative_norm hp, ha]
    rfl
  -- The image of the half-radius disk contains a fixed inward shift of the mark.
  let t := κ * ε / 16
  have ht : 0 < t := by dsimp [t]; positivity
  have htR : t < (R / 2) * ‖deriv F 0‖ / 4 := by
    calc
      t < κ * ε / 8 := by dsimp [t]; nlinarith [mul_pos hκ hε]
      _ ≤ (R / 2) * ‖deriv F 0‖ / 4 := by
        dsimp [R]
        rw [show κ * r / 2 * ‖deriv F 0‖ / 4 = κ * (r * ‖deriv F 0‖) / 8 by ring,
          ← hnorm]
        gcongr
  let ζ := F 0 - (t : ℂ)
  have hζ : ζ ∈ disk (F 0) ((R / 2) * ‖deriv F 0‖ / 4) := by
    change dist ζ (F 0) < _
    simpa [ζ, dist_eq_norm, abs_of_pos ht] using htR
  have hFsmall : UnivalentOn (disk 0 (R / 2)) F := by
    have hsub : disk 0 (R / 2) ⊆ disk 0 R := ball_subset_ball (by linarith)
    exact ⟨⟨isOpen_ball, fun z hz => hF.1.2 z (hsub hz)⟩, hF.2.mono hsub⟩
  obtain ⟨ξ, hξ, hFξ⟩ := quarter F 0 (R / 2) (by positivity) hFsmall hζ
  have hξnorm : ‖ξ‖ < R / 2 := mem_ball_zero_iff.mp hξ
  have ⟨hlo, hhi⟩ := hKoebe F R hR hF ξ (ball_subset_closedBall hξ)
  have hret : (f c)^[p] ξ = a c p * Complex.exp (-(t : ℂ)) := by
    calc
      (f c)^[p] ξ = f c (F ξ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, iterate_succ_apply']
      _ = a c p * Complex.exp (-(t : ℂ)) := by
        have haF : f c (F 0) = a c p := by
          conv_rhs => rw [a, ← Nat.sub_add_cancel hp, iterate_succ_apply']
        rw [hFξ, ← haF]
        change c * Complex.exp (F 0 - (t : ℂ)) = _
        rw [sub_eq_add_neg, Complex.exp_add, ← mul_assoc]
        rfl
  have hξbound : ‖ξ‖ ≤ (κ / 2) * r := by
    calc
      ‖ξ‖ ≤ R / 2 := hξnorm.le
      _ = (κ / 2) * r := by dsimp [R]; ring
  refine ⟨ξ, hξbound, ?_, ?_, ?_⟩
  · rw [hret, norm_mul, ha, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      mul_div_cancel_left₀ _ hr.ne']
  · change (β * M)⁻¹ * r ≤ ‖deriv F ξ‖⁻¹
    have hprod : r * ‖deriv F ξ‖ ≤ β * M := by
      calc
        r * ‖deriv F ξ‖ ≤ r * (β * ‖deriv F 0‖) := by gcongr
        _ = β * ‖D c p‖ := by rw [hnorm]; ring
        _ ≤ β * M := by gcongr
    have hpos : 0 < ‖deriv F ξ‖ := by
      have : 0 < ‖deriv F 0‖ := by nlinarith [hε.trans_le hεp]
      exact (mul_pos hα this).trans_le hlo
    rw [← div_eq_inv_mul, ← one_div]
    exact (div_le_div_iff₀ (mul_pos hβ hM) hpos).mpr (by simpa using hprod)
  · change ‖deriv F ξ‖⁻¹ ≤ (α * ε)⁻¹ * r
    have hprod : α * ε ≤ r * ‖deriv F ξ‖ := by
      calc
        α * ε ≤ α * ‖D c p‖ := by gcongr
        _ = r * (α * ‖deriv F 0‖) := by rw [hnorm]; ring
        _ ≤ r * ‖deriv F ξ‖ := by gcongr
    have hpos : 0 < ‖deriv F ξ‖ := by
      have : 0 < ‖deriv F 0‖ := by nlinarith [hε.trans_le hεp]
      exact (mul_pos hα this).trans_le hlo
    rw [← div_eq_inv_mul, ← one_div]
    exact (div_le_div_iff₀ hpos (mul_pos hα hε)).mpr (by simpa using hprod)

private theorem record_derivative_le_of_univalent {c : ℂ} {p : ℕ} {κ r : ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hκ : 0 < κ) (hr : 0 < r) (ha : ‖a c p‖ = r)
    (hu : UnivalentOn (disk 0 (κ * r)) ((f c)^[p])) :
    ‖D c p‖ ≤ 4 / κ := by
  have hquarter : (κ * r) * ‖D c p‖ / 4 ≤ r := by
    by_contra! h
    have hz : (0 : ℂ) ∈ disk (((f c)^[p]) 0)
        ((κ * r) * ‖deriv ((f c)^[p]) 0‖ / 4) := by
      change dist (0 : ℂ) (a c p) < (κ * r) * ‖D c p‖ / 4
      simpa [dist_zero_left, ha] using h
    obtain ⟨z, _, hz'⟩ := quarter ((f c)^[p]) 0 (κ * r) (mul_pos hκ hr) hu hz
    exact iterate_ne_zero hc (by omega : 0 < p) z hz'
  have hprod : κ * ‖D c p‖ ≤ 4 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (κ * ‖D c p‖) * r = ((κ * r) * ‖D c p‖ / 4) * 4 := by ring
      _ ≤ 4 * r := by linarith
  exact (le_div_iff₀ hκ).mpr (by simpa [mul_comm] using hprod)

private theorem record_univalent_of_inverseRadius {c : ℂ} {p : ℕ} {r η : ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hη : 0 < η)
    (ha : ‖a c p‖ = r) (htle : η * ‖D c p‖ ≤ 1)
    (hδ : ENNReal.ofReal (η * ‖D c p‖) ≤
      Specs.YeChenExp.MInverseRadius.inverseRadius c (p - 1) 0) :
    UnivalentOn (disk 0 ((η / 8) * r)) ((f c)^[p]) := by
  let F := (f c)^[p - 1]
  let y := F 0
  let t := η * ‖D c p‖ / 2
  have hD : 0 < ‖D c p‖ := norm_pos_iff.mpr ((iterate_conformal hc p).2 0 (mem_univ _))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have htδ : ENNReal.ofReal t <
      Specs.YeChenExp.MInverseRadius.inverseRadius c (p - 1) 0 :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hη hD)).mpr (by
      dsimp [t]
      linarith [mul_pos hη hD])).trans_le hδ
  rw [Specs.YeChenExp.MInverseRadius.inverseRadius, lt_sSup_iff] at htδ
  obtain ⟨_, ⟨R, ⟨hR, g, hg⟩, rfl⟩, htR⟩ := htδ
  have hsub : disk y t ⊆ disk y R :=
    ball_subset_ball ((ENNReal.ofReal_lt_ofReal_iff hR).mp htR).le
  have hgu : UnivalentOn (disk y t) g :=
    ⟨⟨isOpen_ball, fun z hz => hg.1.1.2 z (hsub hz)⟩, hg.1.2.mono hsub⟩
  have hgy : g y = 0 := hg.2.2
  have hinv : RightInvOn g F (disk y t) := fun z hz => hg.2.1 (hsub hz)
  have hdy : deriv F 0 * deriv g y = 1 := by
    have hy : disk y t ∈ nhds y := isOpen_ball.mem_nhds (mem_ball_self ht)
    have heq : (F ∘ g) =ᶠ[nhds y] id :=
      Filter.mem_of_superset hy fun z hz => hinv hz
    have hF : HasDerivAt F (deriv F (g y)) (g y) :=
      (hasDerivAt_iterate c (p - 1) (g y)).differentiableAt.hasDerivAt
    have hcomp := hF.comp y (hgu.1.2 y (mem_ball_self ht)).hasDerivAt
    simpa only [hcomp.deriv, hgy, deriv_id] using heq.deriv_eq
  have hdg : ‖deriv F 0‖ * ‖deriv g y‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hdy
  have hnorm : ‖D c p‖ = r * ‖deriv F 0‖ := by
    rw [record_derivative_norm hp, ha]
    rfl
  have hrad : t * ‖deriv g y‖ / 4 = (η / 8) * r := by
    dsimp only [t]
    rw [hnorm]
    calc
      η * (r * ‖deriv F 0‖) / 2 * ‖deriv g y‖ / 4 =
          (η / 8) * r * (‖deriv F 0‖ * ‖deriv g y‖) := by ring
      _ = _ := by rw [hdg, mul_one]
  have himage : disk 0 ((η / 8) * r) ⊆ g '' disk y t := by
    simpa only [hgy, hrad] using quarter g y t ht hgu
  have hiter : (f c)^[p] = f c ∘ F := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, iterate_succ']
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c p z).differentiableAt⟩, ?_⟩
  intro z hz w hw heq
  obtain ⟨u, hu, rfl⟩ := himage hz
  obtain ⟨v, hv, rfl⟩ := himage hw
  rw [hiter, comp_apply, comp_apply, hinv hu, hinv hv] at heq
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hu' : |(u - y).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt
      ((by simpa only [dist_eq_norm] using (show dist u y < t from hu) :
        ‖u - y‖ < t).trans_le (ht₁.trans hpi.le))
  have hv' : |(v - y).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt
      ((by simpa only [dist_eq_norm] using (show dist v y < t from hv) :
        ‖v - y‖ < t).trans_le (ht₁.trans hpi.le))
  have hexp : Complex.exp (u - y) = Complex.exp (v - y) := by
    change c * Complex.exp u = c * Complex.exp v at heq
    rw [Complex.exp_sub, Complex.exp_sub, mul_left_cancel₀ hc heq]
  have huv := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (abs_lt.mp hu').1 (abs_lt.mp hu').2.le (abs_lt.mp hv').1 (abs_lt.mp hv').2.le hexp
  exact congrArg g (sub_left_injective huv)

/-- Separation of the penultimate orbit point from the earlier singular
orbit gives a disk of univalence at the marked source. -/
theorem record_univalent_of_orbit_separation {c : ℂ} {p : ℕ} {r η : ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hη : 0 < η) (ha : ‖a c p‖ = r)
    (hle : η * ‖D c p‖ ≤ 1)
    (hsep : ∀ j < p - 1, η * ‖D c p‖ ≤ dist (a c j) (a c (p - 1))) :
    UnivalentOn (disk 0 ((η / 8) * r)) ((f c)^[p]) := by
  let R := η * ‖D c p‖
  let y := a c (p - 1)
  have hR : 0 < R := mul_pos hη (norm_pos_iff.mpr
    ((iterate_conformal hc p).2 0 (mem_univ _)))
  have hy : y ∈ disk y R := mem_ball_self hR
  have hconv : Convex ℝ (disk y R) := convex_ball _ _
  let : ContractibleSpace (disk y R) := hconv.contractibleSpace ⟨y, hy⟩
  have havoid (j : ℕ) (hj : j < p - 1) : a c j ∉ disk y R :=
    not_lt_of_ge (hsep j hj)
  obtain ⟨g, hg, _, _⟩ := MarkedLog.exists_markedInverseBranch hc
    ⟨⟨y, hy⟩, isOpen_ball, hconv.isPreconnected⟩ inferInstance havoid hy
    (rfl : (f c)^[p - 1] 0 = y)
  apply record_univalent_of_inverseRadius hc hp hη ha hle
  refine le_sSup ⟨R, ⟨hR, g, hg.2.2.1, ?_, hg.2.1⟩, rfl⟩
  intro z hz
  exact hg.2.2.2 hz

/-- Visit comparison handles the small derivatives. Uniform univalence is needed
only at small records whose derivative is bounded away from zero. -/
private theorem return_with_halfPlaneLift_of_large_record_univalence
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (record_univalence : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ κ : ℝ, 0 < s₁ ∧ 0 < κ ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal = ‖a c p‖ → 0 < (b c p).toReal → (b c p).toReal < s₁ →
          ε ≤ ‖D c p‖ → UnivalentOn (disk 0 (κ * (b c p).toReal)) ((f c)^[p])) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  intro c μ Γ hreg hΓ
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨s₀, ε, L, C, hs₀, hε, hL, hC, hcompare⟩ := compare c μ Γ hreg hΓ
  obtain ⟨s₁, κ, hs₁, hκ, huni⟩ := record_univalence c μ Γ hreg hΓ ε hε
  let M := 4 / κ
  have hM : 0 < M := div_pos (by norm_num) hκ
  obtain ⟨α, β, hα, hβ, hbounds⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  have hdist (F : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hF : UnivalentOn (disk 0 R) F)
      (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 2)) :
      α * ‖deriv F 0‖ ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ β * ‖deriv F 0‖ := by
    have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2 * R) :=
      mem_closedBall_self (by positivity)
    exact (hbounds F 0 R hR hF 0 hzero z (by simpa [div_eq_mul_inv, mul_comm] using hz)).1
  let q := Real.exp (-(κ * ε / 16))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  -- Both cases use the same compact set of marks for the logarithmic lift.
  let lo : ℝ := min (1 / 2) q
  let hi : ℝ := max (1 / 2) q
  have hlo : 0 < lo := lt_min (by norm_num) hq
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  have hhi : hi < 1 := max_lt (by norm_num) hq'
  obtain ⟨K, hK, hKsub, hlift⟩ := exists_normalizedHalfPlaneLift hlo hlohi hhi
  let l := min L (min κ (min ε (β * M)⁻¹))
  let U := max C (max 1 (max M (max (κ / 2) ((α * ε)⁻¹))))
  have hl : 0 < l := by dsimp [l]; positivity
  have hlL : l ≤ L := min_le_left _ _
  have hlκ : l ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hlε : l ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlinv : l ≤ (β * M)⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCU : C ≤ U := le_max_left _ _
  have h1U : 1 ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hMU : M ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hκU : κ / 2 ≤ U :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hinvU : (α * ε)⁻¹ ≤ U :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  refine ⟨min s₀ s₁, l, U, lt_min hs₀ hs₁, hl, zero_lt_one.trans_le h1U, K, hK, hKsub, ?_⟩
  intro s hs hss
  obtain ⟨p₀, hp₀, hfirst, hrecord, hrs, hrs', hsmall⟩ := hcompare s hs (hss.trans_le (min_le_left _ _))
  let r := (b c p₀).toReal
  change r = ‖a c p₀‖ at hrecord
  have hr : 0 < r := (mul_pos hL hs).trans_le hrs
  have hstrict : Specs.YeChenExp.MRegime.StrictRecord c p₀ := by
    refine ⟨hp₀, ?_⟩
    have hre : ENNReal.ofReal r ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hrs'
    change ENNReal.ofReal ‖a c p₀‖ < b c (p₀ - 1)
    rw [← hrecord]
    exact hre.trans_lt (hfirst _ (by omega))
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ p₀ ∧
      r ≤ (b c d).toReal ∧ (b c d).toReal ≤ ‖a c d‖ ∧ ‖a c d‖ ≤ U * r ∧
      l ≤ ‖D c d‖ ∧ ‖D c d‖ ≤ U ∧ UnivalentOn (disk 0 (l * r)) ((f c)^[d]) ∧
      ∃ ξ : ℂ, ‖ξ‖ ≤ U * r ∧ ‖(f c)^[d] ξ‖ / r ∈ Icc lo hi ∧
        l * r ≤ ‖deriv ((f c)^[d - 1]) ξ‖⁻¹ ∧ ‖deriv ((f c)^[d - 1]) ξ‖⁻¹ ≤ U * r := by
    by_cases hp : ‖D c p₀‖ < ε
    · -- The earlier visit comes with a mark at half the return modulus.
      obtain ⟨p, d, hd, hdp, hpp₀, δ, _, _, _, _, _, g₀, g, _, _, _, _, _, _, _,
        hrb, hba, _, _, _, _, _, _, ha, hdlo, hdhi, hdu, z, _, _, _, _,
        hξ, hratio, hξlo, hξhi⟩ := hsmall hp
      have hab' : ‖a c d‖ ≤ U * r :=
        ha.trans (mul_le_mul_of_nonneg_right hCU hr.le)
      have hsub : disk 0 (l * r) ⊆ disk 0 (L * r) :=
        ball_subset_ball (mul_le_mul_of_nonneg_right hlL hr.le)
      refine ⟨d, hd, hdp.le.trans hpp₀, hrb, hba, hab', hlL.trans hdlo, hdhi.trans hCU,
        ⟨⟨isOpen_ball, fun w hw => hdu.1.2 w (hsub hw)⟩, hdu.2.mono hsub⟩,
        g₀ z, hξ.trans (mul_le_mul_of_nonneg_right hCU hr.le), ?_,
        (mul_le_mul_of_nonneg_right hlL hr.le).trans hξlo,
        hξhi.trans (mul_le_mul_of_nonneg_right hCU hr.le)⟩
      change ‖(f c)^[d] (g₀ z)‖ = r / 2 at hratio
      rw [hratio, div_div_cancel_left' hr.ne', ← one_div]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have hlarge : ε ≤ ‖D c p₀‖ := le_of_not_gt hp
      have hu := huni p₀ hstrict hrecord hr
        (hrs'.trans_lt (hss.trans_le (min_le_right _ _))) hlarge
      have hD : ‖D c p₀‖ ≤ M :=
        record_derivative_le_of_univalent hc hp₀ hκ hr hrecord.symm hu
      obtain ⟨ξ, hξ, hratio, hξlo, hξhi⟩ :=
        large_derivative_return hp₀ hr hκ hε hM hα hβ hrecord.symm hlarge hD hu hdist
      have hsub : disk 0 (l * r) ⊆ disk 0 (κ * r) :=
        ball_subset_ball (mul_le_mul_of_nonneg_right hlκ hr.le)
      refine ⟨p₀, hp₀, le_rfl, le_rfl, hrecord.le, ?_, hlε.trans hlarge, hD.trans hMU,
        ⟨⟨isOpen_ball, fun w hw => hu.1.2 w (hsub hw)⟩, hu.2.mono hsub⟩,
        ξ, hξ.trans (mul_le_mul_of_nonneg_right hκU hr.le), ?_,
        (mul_le_mul_of_nonneg_right hlinv hr.le).trans hξlo,
        hξhi.trans (mul_le_mul_of_nonneg_right hinvU hr.le)⟩
      · rw [← hrecord]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1U hr.le
      · rw [hratio]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨d, hd, hdp, hrb, hba, hab, hdlo, hdhi, hdu, ξ, hξ, hratio, hξlo, hξhi⟩ := hex
  have hb : ENNReal.ofReal r ≤ b c d := by
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal (b c d).toReal := ENNReal.ofReal_le_ofReal hrb
      _ = b c d := ENNReal.ofReal_toReal (b_finite c (by omega : 0 < d)).ne
  obtain ⟨Ψ, w, _, hΨ, hnonzero, heq, hw, _, _, _, _, hnorm, hderivlo, hderivhi⟩ :=
    hlift hc hr hd hb hl hξ hratio hξlo hξhi
  refine ⟨p₀, d, hstrict, hd, hdp, ?_⟩
  dsimp only
  rw [← show r = ‖Specs.YeChenExp.Exp.a c p₀‖ from hrecord]
  exact ⟨(mul_le_mul_of_nonneg_right hlL hs.le).trans hrs,
    hrs'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1U hs.le),
    hrb, hba, hab, hdlo, hdhi, hdu, Ψ, w, hΨ, hnonzero, heq, hw, hnorm,
    hderivlo, hderivhi⟩

/-- Uniform univalence at strict records and the visit comparison yield Proposition 14.2. -/
theorem return_with_halfPlaneLift_of_record_univalence
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (record_univalence : ∀ (c : ℂ) (μ : ℂ → ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
        UnivalentOn (disk 0 (κ * (b c p).toReal)) ((f c)^[p])) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg _ ε _
  obtain ⟨κ, hκ, huni⟩ := record_univalence c μ hreg
  exact ⟨1, κ, zero_lt_one, hκ, fun p hp _ _ _ _ => huni p hp⟩

/-- The uniform disk estimate from Proposition 14.1 supplies the
large-derivative case of Proposition 14.2. -/
theorem return_with_halfPlaneLift_of_return_univalence
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (univalence : Specs.YeChenExp.MUni.return_univalence_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_record_univalence compare
  intro c μ hreg
  obtain ⟨κ, _, hκ, _, huni⟩ := univalence c μ hreg
  exact ⟨κ, hκ, fun p hp => (huni p hp.1).2.1⟩

/-- Proposition 14.2 conditional on the comparison at obstructed visits. -/
theorem return_with_halfPlaneLift_conditional
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type :=
  return_with_halfPlaneLift_of_return_univalence compare return_univalence

/-- If a zero-free iterate is uniformly large on the circle of radius
(2A), a small value at one point of radius (A) bounds its modulus on
the closed disk of radius (A). -/
private theorem normalized_bound_of_omission {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (G : ℂ → ℂ) (β : ℂ),
      1 ≤ ‖β‖ → ‖β‖ ≤ M → G 0 = 1 →
      D12Complex.HolomorphicOn (ball 0 1) G →
      (∀ z ∈ ball 0 1, G z ≠ 0 ∧ G z ≠ β) →
      ∀ z ∈ ball (0 : ℂ) η, ‖G z - 1‖ < ε := by
  let U := ball (0 : ℂ) 1
  have hzero : (0 : ℂ) ∈ U := mem_ball_self zero_lt_one
  obtain ⟨R, hR, hsub, C, hC, hbound⟩ :=
    D12Complex.SchottkyPropagation.local_bound U 0
      ⟨⟨0, hzero⟩, isOpen_ball, (convex_ball 0 1).isPreconnected⟩ hzero 0 hzero
  let η := min 1 (min R (ε * R / (2 * C * M)))
  refine ⟨η, by dsimp [η]; positivity, min_le_left _ _, ?_⟩
  intro G β hβ hβM hGzero hG hGomit z hz
  have hβpos : 0 < ‖β‖ := zero_lt_one.trans_le hβ
  let F := fun z => G z / β
  have hF : D12Complex.HolomorphicOn U F :=
    ⟨hG.1, fun z hz => (hG.2 z hz).div_const _⟩
  have hFzero : ‖F 0‖ ≤ 1 := by
    change ‖G 0 / β‖ ≤ 1
    rw [hGzero, norm_div, norm_one, div_le_one hβpos]
    exact hβ
  have hb := hbound F hF
    (fun z hz => div_ne_zero (hGomit z hz).1 (norm_pos_iff.mp hβpos))
    (fun z hz h => (hGomit z hz).2 ((div_eq_iff (norm_pos_iff.mp hβpos)).mp h |>.trans (one_mul _)))
    hFzero
  have hmap : MapsTo F (ball 0 R) (closedBall (F 0) (2 * C)) := by
    intro w hw
    change dist (F w) (F 0) ≤ 2 * C
    rw [dist_eq_norm]
    have hwC := hb w (ball_subset_closedBall hw)
    have h0C := hb 0 (mem_closedBall_self hR.le)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff : DifferentiableOn ℂ F (ball 0 R) :=
    fun w hw => (hF.2 w (hsub (ball_subset_closedBall hw))).differentiableWithinAt
  have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball
    ((min_le_right _ _).trans (min_le_left _ _)) hz
  have hzη := mem_ball_zero_iff.mp hz
  have hzsmall : ‖z‖ < ε * R / (2 * C * M) :=
    hzη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap hzR
  simp only [dist_eq_norm, sub_zero, F, ← sub_div, norm_div, hGzero] at hdist
  calc
    ‖G z - 1‖ ≤ (2 * C / R * ‖z‖) * ‖β‖ := (div_le_iff₀ hβpos).mp hdist
    _ ≤ (2 * C / R * ‖z‖) * M := by gcongr
    _ < (2 * C / R * (ε * R / (2 * C * M))) * M := by gcongr
    _ = ε := by field_simp

private theorem norm_deriv_le_on_half_disk {F : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (hB : ∀ w ∈ ball 0 R, ‖F w‖ ≤ B) {z : ℂ} (hz : z ∈ ball 0 (R / 2)) :
    ‖deriv F z‖ ≤ 4 * B / R := by
  have hsub : ball z (R / 2) ⊆ ball 0 R := by
    intro w hw
    have hdist := dist_triangle w z 0
    have hw' : dist w z < R / 2 := hw
    have hz' : dist z 0 < R / 2 := hz
    change dist w 0 < R
    exact hdist.trans_lt (by linarith)
  have hmaps : MapsTo F (ball z (R / 2)) (closedBall (F z) (2 * B)) := by
    intro w hw
    change dist (F w) (F z) ≤ 2 * B
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB w (hsub hw), hB z (hsub (mem_ball_self (by positivity)))])
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hF.mono hsub) hmaps (by positivity)
  exact h.trans_eq (by ring)

/-- A disk bound and a nonzero central derivative give a uniform univalence
disk, by applying the Schwarz derivative estimate twice. -/
private theorem univalent_on_smaller_disk_of_bound {R B ε : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F (ball 0 R) → (∀ z ∈ ball 0 R, ‖F z‖ ≤ B) →
      ε ≤ ‖deriv F 0‖ → UnivalentOn (disk 0 η) F := by
  let K := 32 * B / R ^ 2
  let η := min (R / 4) (ε / (2 * K))
  have hK : 0 < K := by dsimp [K]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, fun F hF hFb hF' => ?_⟩
  have hhalf : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hquarter : ball (0 : ℂ) (R / 4) ⊆ ball 0 (R / 2) := ball_subset_ball (by linarith)
  have hsub : ball (0 : ℂ) η ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hderiv := (hF.deriv isOpen_ball).mono hhalf
  have hderiv2 (z : ℂ) (hz : z ∈ ball 0 (R / 4)) : ‖deriv (deriv F) z‖ ≤ K := by
    have hz' : z ∈ ball (0 : ℂ) (R / 2 / 2) := by
      rw [show R / 2 / 2 = R / 4 by ring]
      exact hz
    have h := norm_deriv_le_on_half_disk (F := deriv F) (R := R / 2) (B := 4 * B / R)
      (by positivity) hderiv (fun w hw => norm_deriv_le_on_half_disk hR hF hFb hw) hz'
    exact h.trans_eq (by dsimp [K]; ring)
  have hderivClose (z : ℂ) (hz : z ∈ ball 0 η) : ‖deriv F z - deriv F 0‖ ≤ ε / 2 := by
    have h := (convex_ball (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hderiv w (hquarter hw)).differentiableAt
        (isOpen_ball.mem_nhds (hquarter hw)))
      hderiv2 (mem_ball_self (by positivity)) (hsub hz)
    rw [sub_zero] at h
    calc
      ‖deriv F z - deriv F 0‖ ≤ K * ‖z‖ := h
      _ ≤ K * (ε / (2 * K)) := by
        gcongr
        exact (mem_ball_zero_iff.mp hz).le.trans (min_le_right _ _)
      _ = ε / 2 := by field_simp
  have hdiff (z : ℂ) (hz : z ∈ ball 0 η) : DifferentiableAt ℂ F z :=
    (hF z (hhalf (hquarter (hsub hz)))).differentiableAt
      (isOpen_ball.mem_nhds (hhalf (hquarter (hsub hz))))
  refine ⟨⟨isOpen_ball, hdiff⟩, ?_⟩
  intro x hx y hy hxy
  let H := fun w : ℂ => F w - deriv F 0 * w
  have hH (w : ℂ) (hw : w ∈ ball 0 η) : HasDerivAt H (deriv F w - deriv F 0) w := by
    simpa only [H, Pi.sub_def, id_eq, mul_one] using (hdiff w hw).hasDerivAt.sub
      ((hasDerivAt_id w).const_mul (deriv F 0))
  have h := (convex_ball (0 : ℂ) η).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hH w hw).differentiableAt)
    (fun w hw => by rw [(hH w hw).deriv]; exact hderivClose w hw) hx hy
  have heq : H y - H x = -(deriv F 0 * (y - x)) := by dsimp [H]; rw [hxy]; ring
  rw [heq, norm_neg, norm_mul] at h
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hle := (mul_le_mul_iff_left₀ hpos).mp h
  linarith

/-- It suffices for the normalized record iterate to omit one bounded
nonzero value on a disk at the record scale in the large-derivative case. -/
theorem return_with_halfPlaneLift_of_record_omission
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (omission : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ κ M : ℝ, 0 < s₁ ∧ 0 < κ ∧ 0 < M ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal = ‖a c p‖ → (b c p).toReal < s₁ → ε ≤ ‖D c p‖ →
          ∃ β : ℂ, 1 ≤ ‖β‖ ∧ ‖β‖ ≤ M ∧
            ∀ z ∈ disk 0 (κ * (b c p).toReal), (f c)^[p] z ≠ β * a c p) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, κ, M, hs₁, hκ, hM, homit⟩ := omission c μ Γ hreg hΓ ε hε
  obtain ⟨R, hR, hR₁, hbound⟩ := normalized_bound_of_omission hM (ε := 1) zero_lt_one
  obtain ⟨η, hη, huni⟩ := univalent_on_smaller_disk_of_bound hR
    (show (0 : ℝ) < 2 by norm_num) (mul_pos hκ hε)
  refine ⟨s₁, η * κ, hs₁, mul_pos hη hκ, ?_⟩
  intro p hp hrecord hr hrs hD
  let r := (b c p).toReal
  let t := κ * r
  have ht : 0 < t := mul_pos hκ hr
  have hb : (↑t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ha : a c p ≠ 0 := iterate_ne_zero hreg.1.1 hp.1 0
  let G := fun z : ℂ => (f c)^[p] ((t : ℂ) * z) / a c p
  have hG (z : ℂ) : HasDerivAt G (deriv ((f c)^[p]) ((t : ℂ) * z) * t / a c p) z :=
    (((hasDerivAt_iterate c p ((t : ℂ) * z)).differentiableAt.hasDerivAt).comp z
      (by simpa using (hasDerivAt_id z).const_mul (t : ℂ))).div_const _
  have hG0 : G 0 = 1 := by simpa only [G, mul_zero, a] using div_self ha
  obtain ⟨β, hβ, hβM, hβomit⟩ := homit p hp hrecord hrs hD
  have hGomit (z : ℂ) (hz : z ∈ ball 0 1) : G z ≠ 0 ∧ G z ≠ β := by
    refine ⟨div_ne_zero (iterate_ne_zero hreg.1.1 hp.1 _) ha, ?_⟩
    apply mt ((div_eq_iff ha).mp)
    apply hβomit
    change (t : ℂ) * z ∈ ball 0 t
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) ht
  have hDbound : κ * ε ≤ ‖deriv G 0‖ := by
    rw [(hG 0).deriv, mul_zero, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    change κ * ε ≤ ‖D c p‖ * t / ‖a c p‖
    rw [← hrecord, show t = κ * r from rfl]
    change κ * ε ≤ ‖D c p‖ * (κ * r) / r
    rw [← mul_assoc, mul_div_cancel_right₀ _ hr.ne']
    simpa only [mul_comm κ] using mul_le_mul_of_nonneg_left hD hκ.le
  have hGuni := huni G (fun z _ => (hG z).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have hclose := hbound G β hβ hβM hG0
        ⟨isOpen_ball, fun w _ => (hG w).differentiableAt⟩ hGomit z hz
      have h := norm_le_insert' (G z) (1 : ℂ)
      rw [norm_one] at h
      linarith) hDbound
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c p z).differentiableAt⟩, ?_⟩
  intro x hx y hy hxy
  have hmem (z : ℂ) (hz : z ∈ disk 0 (η * κ * r)) : z / (t : ℂ) ∈ disk 0 η := by
    change z / (t : ℂ) ∈ ball 0 η
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      div_lt_iff₀ ht]
    simpa only [t, mul_assoc] using (mem_ball_zero_iff.mp hz)
  have heq (z : ℂ) : G (z / (t : ℂ)) = (f c)^[p] z / a c p := by
    dsimp only [G]
    rw [mul_div_cancel₀ _ hb]
  apply (div_left_inj' hb).mp
  exact hGuni.2 (hmem x hx) (hmem y hy) (by rw [heq, heq, hxy])

/-- Disk avoidance only at the record time suffices in the large-derivative
case. The reciprocal of the normalized record iterate is then bounded. -/
theorem return_with_halfPlaneLift_of_record_avoidance
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (avoidance : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ δ : ℝ, 0 < s₁ ∧ 0 < δ ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal = ‖a c p‖ → (b c p).toReal < s₁ → ε ≤ ‖D c p‖ →
          ∀ z : ℂ, δ * (b c p).toReal ≤ max ‖z‖ ‖(f c)^[p] z‖) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_record_omission compare
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, δ, hs₁, hδ, hav⟩ := avoidance c μ Γ hreg hΓ ε hε
  let ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ zero_lt_one
  let m := 2 / ρ
  have hm : 0 < m := div_pos (by norm_num) hρ
  obtain ⟨η, hη, _, hclose⟩ := normalized_bound_of_omission hm
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨s₁, η * ρ, 1, hs₁, mul_pos hη hρ, zero_lt_one, ?_⟩
  intro p hp hrecord hrs hD
  let r := (b c p).toReal
  let t := ρ * r
  have ha : a c p ≠ 0 := iterate_ne_zero hreg.1.1 hp.1 0
  have hr : 0 < r := by
    change 0 < (b c p).toReal
    rw [hrecord]
    exact norm_pos_iff.mpr ha
  have ht : 0 < t := mul_pos hρ hr
  have htC : (↑t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let β : ℂ := (m : ℂ)
  have hβ : ‖β‖ = m := by simp only [β, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hβ₁ : 1 ≤ ‖β‖ := by
    rw [hβ, show m = 2 / ρ from rfl, le_div_iff₀ hρ, one_mul]
    exact (min_le_right δ 1).trans (by norm_num)
  let I := fun z : ℂ => a c p / (f c)^[p] ((t : ℂ) * z)
  have hI : D12Complex.HolomorphicOn (ball 0 1) I :=
    ⟨isOpen_ball, fun z _ => (differentiableAt_const (c := a c p)).div
      ((hasDerivAt_iterate c p ((t : ℂ) * z)).differentiableAt.comp z
        (differentiableAt_id.const_mul _)) (iterate_ne_zero hreg.1.1 hp.1 _)⟩
  have hI0 : I 0 = 1 := by simpa only [I, mul_zero, a] using div_self ha
  have hIo (z : ℂ) (hz : z ∈ ball 0 1) : I z ≠ 0 ∧ I z ≠ β := by
    refine ⟨div_ne_zero ha (iterate_ne_zero hreg.1.1 hp.1 _), ?_⟩
    have hz' : ‖(t : ℂ) * z‖ < t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) ht
    have h : t ≤ ‖(f c)^[p] ((t : ℂ) * z)‖ := by
      apply (le_max_iff.mp ((mul_le_mul_of_nonneg_right (min_le_left δ 1) hr.le).trans
        (hav p hp hrecord hrs hD ((t : ℂ) * z)))).resolve_left
      exact not_le_of_gt hz'
    have hb : ‖I z‖ ≤ 1 / ρ := by
      rw [show ‖I z‖ = ‖a c p‖ / ‖(f c)^[p] ((t : ℂ) * z)‖ from norm_div _ _, ← hrecord]
      exact (div_le_div_iff₀ (ht.trans_le h) hρ).mpr (by simpa [t, mul_comm] using h)
    intro he
    rw [he, hβ] at hb
    have hlt : (1 : ℝ) / ρ < m :=
      (div_lt_div_iff_of_pos_right hρ).mpr (by norm_num)
    exact hlt.not_ge hb
  refine ⟨-1, by simp, by simp, ?_⟩
  intro z hz heq
  let w := z / (t : ℂ)
  have hw : w ∈ ball 0 η := by
    rw [mem_ball_zero_iff, show ‖w‖ = ‖z‖ / t by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht], div_lt_iff₀ ht]
    have hz' : z ∈ ball 0 (η * ρ * r) := hz
    simpa only [t, mul_assoc] using mem_ball_zero_iff.mp hz'
  have hIw : I w = -1 := by
    dsimp only [I, w]
    rw [mul_div_cancel₀ _ htC, heq, neg_mul, one_mul, div_neg, div_self ha]
  have h := hclose I β hβ₁ hβ.le hI0 hI hIo w hw
  rw [hIw, show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_two] at h
  norm_num at h

/-- A disk free of fixed points of the return iterate gives an avoidance
bound on a smaller disk. The square of the auxiliary holomorphic function
is the quotient of the source point by its image. -/
private theorem avoidance_of_no_periodic_point {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℂ) (p : ℕ), c ≠ 0 → 1 ≤ p →
      (∀ z ∈ disk 0 (κ ^ 2 * ‖a c p‖), (f c)^[p] z ≠ z) →
      ∀ z : ℂ, δ * ‖a c p‖ ≤ max ‖z‖ ‖(f c)^[p] z‖ := by
  obtain ⟨R, hR, hR₁, hbound⟩ := normalized_bound_of_omission
    (M := 2) (ε := 1) (by norm_num) (by norm_num)
  refine ⟨κ ^ 2 * R ^ 2 / 4, by positivity, ?_⟩
  intro c p hc hp hfree z
  let A := a c p
  let t : ℂ := (κ : ℂ) ^ 2 * A
  let F := (f c)^[p - 1]
  have hA : A ≠ 0 := iterate_ne_zero hc hp 0
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hκ.ne')) hA
  have htnorm : ‖t‖ = κ ^ 2 * ‖A‖ := by
    rw [show t = (κ : ℂ) ^ 2 * A from rfl, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hκ]
  have htnormpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hstep (w : ℂ) : (f c)^[p] w = A * Complex.exp (F w - F 0) := by
    have hiter : (f c)^[p] = f c ∘ F := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, iterate_succ']
    change (f c)^[p] w = (f c)^[p] 0 * Complex.exp (F w - F 0)
    rw [hiter, comp_apply, comp_apply, f, Complex.exp_sub]
    field_simp
    rfl
  let J := fun w : ℂ => (κ : ℂ) * w * Complex.exp (-(F (t * w ^ 2) - F 0) / 2)
  have hJ (w : ℂ) : DifferentiableAt ℂ J w := by
    have hF : Differentiable ℂ F := fun x => (hasDerivAt_iterate c (p - 1) x).differentiableAt
    dsimp only [J]
    fun_prop
  have hJ0 : J 0 = 0 := by simp [J]
  have hJ_sq (w : ℂ) : J w ^ 2 * (f c)^[p] (t * w ^ 2) = t * w ^ 2 := by
    rw [hstep]
    dsimp only [J]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (-(F (t * w ^ 2) - F 0) / 2) =
      -(F (t * w ^ 2) - F 0) by ring]
    -- The exponentials cancel by addition.
    rw [show ((κ : ℂ) ^ 2 * w ^ 2 *
          Complex.exp (-(F (t * w ^ 2) - F 0))) *
        (A * Complex.exp (F (t * w ^ 2) - F 0)) =
        (t * w ^ 2) *
          (Complex.exp (-(F (t * w ^ 2) - F 0)) *
            Complex.exp (F (t * w ^ 2) - F 0)) by dsimp [t]; ring,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  let G := fun w : ℂ => 1 + J w
  have hGomit (w : ℂ) (hw : w ∈ ball 0 1) : G w ≠ 0 ∧ G w ≠ 2 := by
    have hz : t * w ^ 2 ∈ disk 0 (κ ^ 2 * ‖A‖) := by
      change t * w ^ 2 ∈ ball (0 : ℂ) (κ ^ 2 * ‖A‖)
      rw [mem_ball_zero_iff, norm_mul, norm_pow, ← htnorm]
      exact mul_lt_of_lt_one_right htnormpos (by
        nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w])
    have hsq : J w ^ 2 ≠ 1 := by
      intro heq
      exact hfree _ hz (by simpa only [heq, one_mul] using hJ_sq w)
    constructor <;> intro heq <;> apply hsq <;> change 1 + J w = _ at heq
    · have hneg : J w = -1 := by linear_combination heq
      rw [hneg]
      norm_num
    · have hone : J w = 1 := by linear_combination heq
      rw [hone]
      norm_num
  have hJbound (w : ℂ) (hw : w ∈ ball 0 R) : ‖J w‖ < 1 := by
    have hw' := hbound G 2 (by norm_num [Complex.norm_two]) (by simp) (by simp [G, hJ0])
      ⟨isOpen_ball, fun w _ => (hJ w).const_add _⟩ hGomit w hw
    simpa [G] using hw'
  by_cases hz : κ ^ 2 * R ^ 2 / 4 * ‖A‖ ≤ ‖z‖
  · exact hz.trans (le_max_left _ _)
  · have hzr : ‖z‖ < ‖t‖ * (R / 2) ^ 2 := by
      apply (lt_of_not_ge hz).trans_le
      rw [htnorm]
      exact le_of_eq (by ring)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z / t) (show 0 < (2 : ℕ) by decide)
    have htw : t * w ^ 2 = z := by rw [hw, mul_div_cancel₀ _ ht]
    by_cases hw0 : w = 0
    · have hz0 : z = 0 := by simpa [hw0] using htw.symm
      refine le_trans ?_ (le_max_right _ _)
      rw [hz0]
      change κ ^ 2 * R ^ 2 / 4 * ‖A‖ ≤ ‖A‖
      have hδ : κ ^ 2 * R ^ 2 / 4 ≤ 1 := by
        have hk2 : κ ^ 2 ≤ 1 := by nlinarith
        have hR2 : R ^ 2 ≤ 1 := by nlinarith
        have hle := mul_le_mul hk2 hR2 (sq_nonneg R) zero_le_one
        linarith
      simpa using mul_le_mul_of_nonneg_right hδ (norm_nonneg A)
    have hwmem : w ∈ ball (0 : ℂ) R := by
      have hpow : ‖w‖ ^ 2 < (R / 2) ^ 2 := by
        apply (lt_of_mul_lt_mul_left _ htnormpos.le)
        rw [← norm_pow, ← norm_mul, htw]
        exact hzr
      exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg w])
    have hmaps : MapsTo J (ball 0 R) (closedBall (J 0) 1) := by
      intro v hv
      simpa [mem_closedBall, dist_eq_norm, hJ0] using (hJbound v hv).le
    have hJw := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (fun v _ => (hJ v).differentiableWithinAt) hmaps hwmem
    simp only [dist_eq_norm, hJ0, sub_zero] at hJw
    have hsq := congrArg norm (hJ_sq w)
    rw [htw, norm_mul, norm_pow] at hsq
    have hznorm : ‖z‖ = ‖t‖ * ‖w‖ ^ 2 := by rw [← htw, norm_mul, norm_pow]
    have hprod : ‖t‖ * ‖w‖ ^ 2 ≤
        (1 / R * ‖w‖) ^ 2 * ‖(f c)^[p] z‖ := by
      rw [← hznorm, ← hsq]
      gcongr
    have hpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) _
    have hprod' : ‖t‖ ≤ (1 / R) ^ 2 * ‖(f c)^[p] z‖ := by
      apply le_of_mul_le_mul_right _ hpos
      convert hprod using 1
      ring
    have hfinal : ‖t‖ * R ^ 2 ≤ ‖(f c)^[p] z‖ := by
      have hh := mul_le_mul_of_nonneg_right hprod' (sq_nonneg R)
      convert hh using 1
      field_simp
    apply le_trans _ (hfinal.trans (le_max_right _ _))
    rw [htnorm]
    nlinarith [mul_nonneg (sq_nonneg κ) (mul_nonneg (sq_nonneg R) (norm_nonneg A))]

/-- It suffices to exclude periodic points of the record iterate on a
uniform disk at each sufficiently small large-derivative record. -/
theorem return_with_halfPlaneLift_of_periodic_point_separation
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (separation : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ ρ : ℝ, 0 < s₁ ∧ 0 < ρ ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal = ‖a c p‖ → (b c p).toReal < s₁ → ε ≤ ‖D c p‖ →
          ∀ z ∈ disk 0 (ρ * (b c p).toReal), (f c)^[p] z ≠ z) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_record_avoidance compare
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, ρ, hs₁, hρ, hsep⟩ := separation c μ Γ hreg hΓ ε hε
  let κ := min 1 ρ
  have hκ : 0 < κ := lt_min one_pos hρ
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ₂ : κ ^ 2 ≤ ρ := calc
    κ ^ 2 ≤ κ := by nlinarith
    _ ≤ ρ := min_le_right _ _
  obtain ⟨δ, hδ, hb⟩ := avoidance_of_no_periodic_point hκ hκ₁
  refine ⟨s₁, δ, hs₁, hδ, fun p hp hrecord hrs hD z => ?_⟩
  rw [hrecord]
  apply hb c p hreg.1.1 hp.1 _ z
  intro w hw
  apply hsep p hp hrecord hrs hD w
  rw [hrecord]
  exact ball_subset_ball (mul_le_mul_of_nonneg_right hκ₂ (norm_nonneg _)) hw

/-- Failure gives periodic points much closer to zero than the singular
record modulus, at records with derivative bounded below. -/
theorem close_periodic_points_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ ρ : ℝ, 0 < s₁ → 0 < ρ →
        ∃ (p : ℕ) (z : ℂ), Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ (b c p).toReal < s₁ ∧ ε ≤ ‖D c p‖ ∧
          z ∈ disk 0 (ρ * (b c p).toReal) ∧ (f c)^[p] z = z := by
  by_contra! h
  apply hfail (return_with_halfPlaneLift_of_periodic_point_separation compare ?_)
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, ρ, hs₁, hρ, hsep⟩ := h c μ Γ hreg hΓ ε hε
  exact ⟨s₁, ρ, hs₁, hρ, fun p hp hr hrs hD z => hsep p z hp hr hrs hD⟩

/-- A periodic point well inside the closest singular return disk has
a large multiplier, by applying Koebe quarter to its half-plane inverse. -/
theorem periodic_multiplier_ge_log_return_ratio {c z : ℂ} {p : ℕ} {r : ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hr : 0 < r) (hb : ENNReal.ofReal r ≤ b c p)
    (hz : ‖z‖ < r) (hper : (f c)^[p] z = z) :
    Real.log (r / ‖z‖) ≤ 4 * ‖deriv ((f c)^[p]) z‖ := by
  let F := (f c)^[p - 1]
  let y := F z
  have hiter : (f c)^[p] = f c ∘ F := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, iterate_succ']
  have hyz : f c y = z := by simpa only [hiter, comp_apply] using hper
  have hy : y ∈ returnHalfPlane c r := by
    apply (mem_returnHalfPlane_iff hc hr).mpr
    change ‖f c y‖ < r
    rwa [hyz]
  obtain ⟨g, ⟨_, hgmark, hgu, hright⟩, homit, _⟩ :=
    exists_halfPlaneInverse hc hr hp (hb.trans (b_antitone c (Nat.sub_le p 1))) hy rfl
  let R := Real.log (r / ‖c‖) - y.re
  have hR : 0 < R := sub_pos.mpr hy
  have hsub : disk y R ⊆ returnHalfPlane c r := by
    intro w hw
    have hw' : ‖w - y‖ < R := by simpa only [dist_eq_norm] using (show dist w y < R from hw)
    have hle := Complex.re_le_norm (w - y)
    change w.re < Real.log (r / ‖c‖)
    rw [Complex.sub_re] at hle
    dsimp [R] at hw'
    linarith
  have hgU : UnivalentOn (disk y R) g :=
    ⟨⟨isOpen_ball, fun w hw => hgu.1.2 w (hsub hw)⟩, hgu.2.mono hsub⟩
  have hquarter : R * ‖deriv g y‖ / 4 ≤ ‖z‖ := by
    by_contra! h
    have hzero : (0 : ℂ) ∈ disk (g y) (R * ‖deriv g y‖ / 4) := by
      change dist 0 (g y) < _
      simpa only [hgmark, dist_zero_left] using h
    obtain ⟨w, hw, hgw⟩ := quarter g y R hR hgU hzero
    exact homit hb w (hsub hw) hgw
  have hgderiv : deriv g y = (deriv F z)⁻¹ := by
    rw [← hgmark]
    exact (markedInverse_hasDerivAt hgu.1.1 hy (hgu.1.2 y hy)
      (hasDerivAt_iterate c (p - 1) (g y)).differentiableAt hright).deriv
  have hD : ‖deriv ((f c)^[p]) z‖ = ‖z‖ * ‖deriv F z‖ := by
    have hd := (hasDerivAt_f c y).comp z (hasDerivAt_iterate c (p - 1) z)
    rw [hiter, hd.deriv, hyz, norm_mul]
    rw [(hasDerivAt_iterate c (p - 1) z).deriv]
  have hDpos : 0 < ‖deriv F z‖ :=
    norm_pos_iff.mpr ((iterate_conformal hc (p - 1)).2 z (mem_univ _))
  have hlog : R = Real.log (r / ‖z‖) := by
    have hzNorm : ‖z‖ = ‖c‖ * Real.exp y.re := by
      rw [← hyz]
      change ‖c * Complex.exp y‖ = _
      rw [norm_mul, Complex.norm_exp]
    rw [hzNorm, Real.log_div hr.ne' (mul_ne_zero (norm_ne_zero_iff.mpr hc) (Real.exp_pos _).ne'),
      Real.log_mul (norm_ne_zero_iff.mpr hc) (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [R]
    rw [Real.log_div hr.ne' (norm_ne_zero_iff.mpr hc)]
    ring
  rw [← hlog, hD]
  rw [hgderiv, norm_inv, ← div_eq_mul_inv] at hquarter
  have h := (div_le_iff₀ (mul_pos hDpos (show (0 : ℝ) < 4 by norm_num))).mp
    (show R / (‖deriv F z‖ * 4) ≤ ‖z‖ by simpa only [div_div] using hquarter)
  linarith

/-- The close periodic points forced by failure can be chosen with
arbitrarily large multipliers. -/
theorem large_periodic_multipliers_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ ρ M : ℝ, 0 < s₁ → 0 < ρ → 0 < M →
        ∃ (p : ℕ) (z : ℂ), Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ (b c p).toReal < s₁ ∧ ε ≤ ‖D c p‖ ∧
          z ∈ disk 0 (ρ * (b c p).toReal) ∧ (f c)^[p] z = z ∧
          M < ‖deriv ((f c)^[p]) z‖ := by
  obtain ⟨c, μ, Γ, hreg, hΓ, ε, hε, hclose⟩ :=
    close_periodic_points_of_no_return_with_halfPlaneLift compare hfail
  refine ⟨c, μ, Γ, hreg, hΓ, ε, hε, fun s₁ ρ M hs₁ hρ hM => ?_⟩
  let σ := min ρ (Real.exp (-(4 * M)))
  have hσ : 0 < σ := lt_min hρ (Real.exp_pos _)
  obtain ⟨p, z, hp, hrecord, hrs, hD, hz, hper⟩ := hclose s₁ σ hs₁ hσ
  let r := (b c p).toReal
  have hr : 0 < r := by
    rw [show r = ‖a c p‖ from hrecord]
    exact norm_pos_iff.mpr (iterate_ne_zero hreg.1.1 hp.1 0)
  have hb : ENNReal.ofReal r ≤ b c p := (ENNReal.ofReal_toReal (b_finite c hp.1).ne).le
  have hz' : ‖z‖ < Real.exp (-(4 * M)) * r :=
    (mem_ball_zero_iff.mp hz).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have hzr : ‖z‖ < r := by
    refine hz'.trans ?_
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (show -(4 * M) < 0 by linarith)) hr
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (hper ▸ iterate_ne_zero hreg.1.1 hp.1 z)
  have hexp : Real.exp (4 * M) < r / ‖z‖ := by
    apply (lt_div_iff₀ hzpos).mpr
    rw [Real.exp_neg] at hz'
    exact (lt_inv_mul_iff₀ (Real.exp_pos _)).mp hz'
  have hlog : 4 * M < Real.log (r / ‖z‖) :=
    (Real.lt_log_iff_exp_lt (div_pos hr hzpos)).mpr hexp
  refine ⟨p, z, hp, hrecord, hrs, hD, ?_, hper, ?_⟩
  · exact ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le) hz
  · linarith [periodic_multiplier_ge_log_return_ratio hreg.1.1 hp.1 hr hb hzr hper]

/-- Failure forces arbitrarily close endpoints at the strict record time,
with a fixed positive lower bound on the record derivative. -/
theorem close_record_endpoints_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ δ : ℝ, 0 < s₁ → 0 < δ →
        ∃ (p : ℕ) (z : ℂ), Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ (b c p).toReal < s₁ ∧ ε ≤ ‖D c p‖ ∧
          max ‖z‖ ‖(f c)^[p] z‖ < δ * (b c p).toReal := by
  by_contra! h
  apply hfail (return_with_halfPlaneLift_of_record_avoidance compare ?_)
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, δ, hs₁, hδ, hb⟩ := h c μ Γ hreg hΓ ε hε
  exact ⟨s₁, δ, hs₁, hδ, fun p hp hrecord hrs hD z => hb p z hp hrecord hrs hD⟩

/-- Failure of the controlled-return conclusion forces normalized
large-derivative record iterates to cover prescribed bounded annuli on
arbitrarily small disks at the record scale. -/
theorem record_annulus_covered_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ κ M : ℝ, 0 < s₁ → 0 < κ → 0 < M →
        ∃ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ (b c p).toReal < s₁ ∧ ε ≤ ‖D c p‖ ∧
          ∀ β : ℂ, 1 ≤ ‖β‖ → ‖β‖ ≤ M →
            ∃ z ∈ disk 0 (κ * (b c p).toReal), (f c)^[p] z = β * a c p := by
  by_contra! h
  apply hfail (return_with_halfPlaneLift_of_record_omission compare ?_)
  intro c μ Γ hreg hΓ ε hε
  exact h c μ Γ hreg hΓ ε hε

private theorem bound_inner_disk_of_avoidance {c : ℂ} {n : ℕ} {A m : ℝ} {x : ℂ}
    (hc : c ≠ 0) (hn : 0 < n) (hA : 0 < A) (hm : 0 < m) (hx : ‖x‖ = A)
    (hboundary : ∀ z ∈ sphere (0 : ℂ) (2 * A), m ≤ ‖(f c)^[n] z‖) :
    ∀ z ∈ closedBall (0 : ℂ) A,
      ‖(f c)^[n] z‖ ≤ m * Real.exp (9 * Real.log (‖(f c)^[n] x‖ / m)) := by
  let F := fun z : ℂ => (f c)^[n] z / (m : ℂ)
  let H := fun z => Real.log ‖F z‖
  have hF (z : ℂ) : F z ≠ 0 :=
    div_ne_zero (iterate_ne_zero hc hn z) (Complex.ofReal_ne_zero.mpr hm.ne')
  have hnorm (z : ℂ) : ‖F z‖ = ‖(f c)^[n] z‖ / m := by
    simp only [F, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hdiff (z : ℂ) : DifferentiableAt ℂ F z :=
    (hasDerivAt_iterate c n z).differentiableAt.div_const _
  let U := ball (0 : ℂ) (2 * A)
  have hH : D12Complex.HarmonicOn U H := by
    have hs : U ∩ {z | F z ≠ 0} = U :=
      inter_eq_left.mpr fun z _ => hF z
    have hh := log_norm_harmonic U F ⟨isOpen_ball, fun z _ => hdiff z⟩
    rw [hs] at hh
    exact hh
  have hcont : Continuous H :=
    continuous_iff_continuousAt.mpr fun z =>
      ((hdiff z).continuousAt.norm.log (norm_ne_zero_iff.mpr (hF z)))
  have hnonneg : ∀ w ∈ U, 0 ≤ H w := by
    apply harmonic_boundary_minimum U H 0 isBounded_ball hH
    intro ξ hξ ε hε
    have hb : 0 ≤ H ξ := by
      apply Real.log_nonneg
      rw [hnorm, le_div_iff₀ hm, one_mul]
      exact hboundary ξ (frontier_ball_subset_sphere hξ)
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := ξ)) ε hε
    refine ⟨δ, hδ, fun z _ hz => ?_⟩
    have hv := hnear hz
    rw [Real.dist_eq] at hv
    linarith [(abs_lt.mp hv).1]
  have hbound (z : ℂ) (hz : ‖z‖ ≤ A) :
      (1 / 3) * H 0 ≤ H z ∧ H z ≤ 3 * H 0 := by
    have hzU : z ∈ U := mem_ball_zero_iff.mpr (hz.trans_lt (by linarith))
    obtain ⟨hl, hu⟩ := harnack_disk H 0 (2 * A) (by positivity) hH hnonneg z hzU
    rw [sub_zero] at hl hu
    have h0 := hnonneg 0 (mem_ball_self (by positivity))
    have hlc : (1 / 3 : ℝ) ≤ (2 * A - ‖z‖) / (2 * A + ‖z‖) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have huc : (2 * A + ‖z‖) / (2 * A - ‖z‖) ≤ 3 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
    exact ⟨(mul_le_mul_of_nonneg_right hlc h0).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right huc h0)⟩
  intro z hz
  have hlog : H z ≤ 9 * H x := by
    linarith [(hbound z (mem_closedBall_zero_iff.mp hz)).2, (hbound x hx.le).1]
  have he := Real.exp_le_exp.mpr hlog
  change Real.exp (Real.log ‖F z‖) ≤ Real.exp (9 * Real.log ‖F x‖) at he
  rw [Real.exp_log (norm_pos_iff.mpr (hF z)), hnorm z, hnorm x] at he
  exact (div_le_iff₀ hm).mp he |>.trans_eq (mul_comm _ _)

private theorem univalent_iterate_of_normalized_bound {c : ℂ} {p : ℕ} {R : ℝ}
    (hc : c ≠ 0) (hR : 0 < R)
    (hclose : ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ z ∈ disk 0 R,
      ‖(f c)^[j] z / a c j - 1‖ < 1 / 2) :
    UnivalentOn (disk 0 R) ((f c)^[p]) := by
  let U := disk (0 : ℂ) R
  have hzero : (0 : ℂ) ∈ U := mem_ball_self hR
  have hcont (j : ℕ) : Continuous ((f c)^[j]) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_iterate c j z).continuousAt
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c p z).differentiableAt⟩, ?_⟩
  have hinj (j : ℕ) (hj : j ≤ p) : InjOn ((f c)^[j]) U := by
    induction j with
    | zero => exact injOn_id U
    | succ j ih =>
      let G := fun z : ℂ => (f c)^[j + 1] z / a c (j + 1)
      let A := fun z : ℂ => (f c)^[j] z - a c j
      let B := fun z : ℂ => Complex.log (G z)
      have haj : a c (j + 1) ≠ 0 := iterate_ne_zero hc j.succ_pos 0
      have hG : Continuous G := (hcont (j + 1)).div_const _
      have hslit (z : ℂ) (hz : z ∈ U) : G z ∈ Complex.slitPlane := by
        have h := hclose (j + 1) (by omega) hj z hz
        change ‖G z - 1‖ < 1 / 2 at h
        have hre := (Complex.abs_re_le_norm (G z - 1)).trans_lt h
        rw [Complex.sub_re, Complex.one_re] at hre
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hre).1]))
      have hA (z : ℂ) : Complex.exp (A z) = G z := by
        have hstep (w : ℂ) : (f c)^[j + 1] w = f c ((f c)^[j] w) :=
          iterate_succ_apply' _ _ _
        have ha : a c (j + 1) = f c (a c j) := hstep 0
        dsimp only [A, G]
        rw [hstep, ha, Complex.exp_sub]
        change _ = (c * Complex.exp _) / (c * Complex.exp _)
        field_simp [hc, Complex.exp_ne_zero]
      have hmark : A 0 = B 0 := by
        change a c j - a c j = Complex.log (a c (j + 1) / a c (j + 1))
        rw [sub_self, div_self haj, Complex.log_one]
      have hAB : EqOn A B U := MarkedLog.iterate_lifts_eqOn (c := 1) one_ne_zero 1
        (convex_ball 0 R).isPreconnected hzero
        ((hcont j).sub continuous_const).continuousOn (hG.continuousOn.clog hslit)
        (fun z hz => by
          change (1 : ℂ) * Complex.exp (A z) = 1 * Complex.exp (B z)
          rw [hA z, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]) hmark
      intro z hz w hw heq
      apply ih (Nat.le_of_succ_le hj) hz hw
      have hB : B z = B w := by dsimp only [B, G]; rw [heq]
      exact sub_left_injective ((hAB hz).trans (hB.trans (hAB hw).symm))
  exact hinj p le_rfl

/-- Uniform closeness of the normalized iterates at strict records is enough
for the large-derivative case. The logarithms with the mark at zero agree
throughout the source disk. -/
theorem return_with_halfPlaneLift_of_record_normal
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (normal : Specs.YeChenExp.MRecordNormal.record_normal_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_record_univalence compare
  intro c μ hreg
  obtain ⟨δ, η, hδ, _, hη, _, hclose⟩ := normal c μ hreg
  have hc : c ≠ 0 := hreg.1.1
  refine ⟨δ * η, mul_pos hδ hη, ?_⟩
  intro p hp
  let r := (b c p).toReal
  have hr : 0 < r := ENNReal.toReal_pos (b_positive hc p).ne' (b_finite c hp.1).ne
  have hscale : 0 < δ * r := mul_pos hδ hr
  have hR : 0 < δ * η * r := mul_pos (mul_pos hδ hη) hr
  apply univalent_iterate_of_normalized_bound hc hR
  intro j hj hjp w hw
  let z := w / (↑(δ * r) : ℂ)
  have hs : (↑(δ * r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
  have hz : z ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, show ‖z‖ = ‖w‖ / (δ * r) by
      rw [show z = w / (↑(δ * r) : ℂ) from rfl, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hscale], div_lt_iff₀ hscale]
    have hn := mem_ball_zero_iff.mp hw
    convert hn using 1
    ring
  have hz' : (↑(δ * r) : ℂ) * z = w := by dsimp only [z]; field_simp
  have h := hclose p hp j hj hjp z hz
  change ‖(f c)^[j] ((↑(δ * r) : ℂ) * z) / a c j - 1‖ < 1 / 2 at h
  simpa only [hz'] using h

/-- It suffices to test disk avoidance at large-derivative records and at
visits whose orbit moduli are within a fixed factor of the record modulus.
The constants for avoidance may depend on that factor. -/
theorem return_with_halfPlaneLift_of_nearby_visit_avoidance
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (avoidance : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 1 ≤ A → ∃ s₁ δ : ℝ, 0 < s₁ ∧ 0 < δ ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal = ‖a c p‖ → (b c p).toReal < s₁ → ε ≤ ‖D c p‖ →
          ∀ j : ℕ, 1 ≤ j → j ≤ p → ‖a c j‖ ≤ A * (b c p).toReal → ∀ z : ℂ,
            δ * (b c p).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ ε hε
  have hc := hreg.1.1
  let param : Parameter := ⟨c, hc⟩
  have hntrap : ¬ Hyperbolic param := not_hyperbolic_of_all_repelling hreg.1.2.2.1
  obtain ⟨s₁, δ₀, hs₁, hδ₀, havoid⟩ := avoidance c μ Γ hreg hΓ ε hε 1 le_rfl
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let B := max 1 (δ * Real.exp (9 * Real.log (1 / δ)))
  have h₁B : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le h₁B
  obtain ⟨s₂, δ₁, hs₂, hδ₁', hnear⟩ := avoidance c μ Γ hreg hΓ ε hε B h₁B
  let τ := min δ δ₁
  have hτ : 0 < τ := lt_min hδ hδ₁'
  have hτδ : τ ≤ δ := min_le_left _ _
  let M := max 2 (2 * B / τ)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨η, hη, _, hunif⟩ := normalized_bound_of_omission (M := M) (ε := 1 / 4)
    hM (by norm_num)
  refine ⟨min s₁ s₂, τ * η, lt_min hs₁ hs₂, mul_pos hτ hη, ?_⟩
  intro p hp hrecord hr hrs hD
  let r := (b c p).toReal
  have hscale : 0 < τ * r := mul_pos hτ hr
  have hR : 0 < τ * η * r := by positivity
  have hscaleC : (↑(τ * r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
  have hscale_le : τ * r ≤ δ * r := mul_le_mul_of_nonneg_right hτδ hr.le
  have hpmin (w : ℂ) (hw : ‖w‖ < δ * r) :
      δ * r ≤ ‖(f c)^[p] w‖ := by
    have h := (mul_le_mul_of_nonneg_right (min_le_left δ₀ (1 / 2)) hr.le).trans
      (havoid p hp hrecord (hrs.trans_le (min_le_left _ _)) hD p hp.1 le_rfl
        (by simpa only [one_mul] using hrecord.ge) w)
    exact (le_max_iff.mp h).resolve_left (not_le_of_gt hw)
  have hmin (j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) (hjr : ‖a c j‖ ≤ B * r)
      (w : ℂ) (hw : ‖w‖ < τ * r) : τ * r ≤ ‖(f c)^[j] w‖ := by
    have h := (mul_le_mul_of_nonneg_right (min_le_right δ δ₁) hr.le).trans
      (hnear p hp hrecord (hrs.trans_le (min_le_right _ _)) hD j hj hjp hjr w)
    exact (le_max_iff.mp h).resolve_left (not_le_of_gt hw)
  apply univalent_iterate_of_normalized_bound hc hR
  intro j hj hjp w hw
  let A := ‖a c j‖
  have hA : 0 < A := norm_pos_iff.mpr (iterate_ne_zero hc hj 0)
  let φ := fun z : ℂ => (↑(τ * r) : ℂ) * z
  have hφ (z : ℂ) (hz : z ∈ ball 0 1) : ‖φ z‖ < τ * r := by
    rw [show ‖φ z‖ = ‖(↑(τ * r) : ℂ)‖ * ‖z‖ from norm_mul _ _,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hscale
  let G := fun z => (f c)^[j] (φ z) / a c j
  have hGdiff (z : ℂ) : DifferentiableAt ℂ G z :=
    ((hasDerivAt_iterate c j (φ z)).differentiableAt.comp z
      (differentiableAt_id.const_mul _)).div_const _
  have hG : D12Complex.HolomorphicOn (ball 0 1) G :=
    ⟨isOpen_ball, fun z _ => hGdiff z⟩
  have hG0 : G 0 = 1 := by
    rw [show G 0 = a c j / a c j by simp only [G, φ, mul_zero, a]]
    exact div_self (iterate_ne_zero hc hj 0)
  have hGnz (z : ℂ) : G z ≠ 0 :=
    div_ne_zero (iterate_ne_zero hc hj _) (iterate_ne_zero hc hj _)
  let z := w / (↑(τ * r) : ℂ)
  have hz : z ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, show ‖z‖ = ‖w‖ / (τ * r) by
      rw [show z = w / (↑(τ * r) : ℂ) from rfl, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hscale], div_lt_iff₀ hscale]
    have hw' := mem_ball_zero_iff.mp hw
    convert hw' using 1
    ring
  have hφz : φ z = w := by dsimp only [φ, z]; field_simp
  suffices ‖G z - 1‖ < 1 / 2 by simpa only [G, hφz] using this
  by_cases hsmall : A ≤ B * r
  · let β : ℂ := ↑(2 * B / τ)
    let I := fun v : ℂ => (G v)⁻¹
    have hβ : ‖β‖ = 2 * B / τ := by
      dsimp only [β]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hβ₁ : 1 ≤ ‖β‖ := by
      rw [hβ, le_div_iff₀ hτ, one_mul]
      linarith [hτδ, hδ₁, h₁B]
    have hIo (v : ℂ) (hv : v ∈ ball 0 1) : I v ≠ 0 ∧ I v ≠ β := by
      refine ⟨inv_ne_zero (hGnz v), ?_⟩
      have hvmin := hmin j hj hjp hsmall (φ v) (hφ v hv)
      have hpos : 0 < ‖(f c)^[j] (φ v)‖ := hscale.trans_le hvmin
      have hnorm : ‖I v‖ ≤ B / τ := by
        change ‖((f c)^[j] (φ v) / a c j)⁻¹‖ ≤ B / τ
        rw [inv_div, norm_div]
        apply (div_le_div_iff₀ hpos hτ).mpr
        calc
          A * τ ≤ (B * r) * τ := mul_le_mul_of_nonneg_right hsmall hτ.le
          _ = B * (τ * r) := by ring
          _ ≤ B * ‖(f c)^[j] (φ v)‖ := mul_le_mul_of_nonneg_left hvmin hB.le
      intro heq
      rw [heq, hβ] at hnorm
      have hpos' : 0 < B / τ := by positivity
      linarith [show 2 * B / τ = 2 * (B / τ) by ring]
    have hI : D12Complex.HolomorphicOn (ball 0 1) I :=
      ⟨isOpen_ball, fun v _ => (hGdiff v).inv (hGnz v)⟩
    have hI0 : I 0 = 1 := by simp only [I, hG0, inv_one]
    have hi := hunif I β hβ₁ (hβ ▸ le_max_right _ _) hI0 hI hIo z hz
    have hiN : 3 / 4 < ‖I z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (I z)
      rw [norm_one, norm_sub_rev] at h
      linarith
    have heq : G z - 1 = -(I z - 1) / I z := by
      dsimp only [I]
      field_simp [hGnz z]
      ring
    rw [heq, norm_div, norm_neg, div_lt_iff₀ (by positivity)]
    linarith
  · have hlarge : B * r < A := lt_of_not_ge hsmall
    have hjlt : j < p := by
      by_contra! heq
      have hj' : j = p := le_antisymm hjp heq
      subst j
      have ha : A = r := hrecord.symm
      have hb : r ≤ B * r := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁B hr.le
      exact (not_lt_of_ge (ha.le.trans hb)) hlarge
    have hmissing : ∃ b : ℂ, ‖b‖ = 2 ∧ ∀ v ∈ ball 0 1, G v ≠ b := by
      by_contra! h
      have hboundary (y : ℂ) (hy : y ∈ sphere (0 : ℂ) (2 * A)) :
          δ * r ≤ ‖(f c)^[p - j] y‖ := by
        let b := y / a c j
        have hbn : ‖b‖ = 2 := by
          rw [mem_sphere_zero_iff_norm] at hy
          rw [show ‖b‖ = ‖y‖ / A by simp only [b, norm_div, A], hy]
          field_simp
        obtain ⟨v, hv, heq⟩ := h b hbn
        have hyv : (f c)^[j] (φ v) = y := by
          exact (div_left_inj' (iterate_ne_zero hc hj 0)).mp heq
        rw [← hyv, ← iterate_add_apply, Nat.sub_add_cancel hjp]
        exact hpmin (φ v) ((hφ v hv).trans_le hscale_le)
      have hFaj : (f c)^[p - j] (a c j) = a c p := by
        simp only [a, ← iterate_add_apply, Nat.sub_add_cancel hjp]
      have hbnd := bound_inner_disk_of_avoidance hc (Nat.sub_pos_of_lt hjlt) hA (mul_pos hδ hr) rfl
        hboundary
      have hvalue : ‖(f c)^[p - j] (a c j)‖ / (δ * r) = 1 / δ := by
        rw [hFaj, ← hrecord]
        change r / (δ * r) = 1 / δ
        field_simp [show r ≠ 0 from hr.ne']
      rw [hvalue] at hbnd
      apply no_trapping_closedBall hntrap (Nat.sub_pos_of_lt hjlt) hA
      intro y hy
      apply mem_ball_zero_iff.mpr
      exact (hbnd y hy).trans_lt (calc
        (δ * r) * Real.exp (9 * Real.log (1 / δ)) =
            (δ * Real.exp (9 * Real.log (1 / δ))) * r := by ring
        _ ≤ B * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
        _ < A := hlarge)
    obtain ⟨b, hb, hbo⟩ := hmissing
    have h := hunif G b (by rw [hb]; norm_num) (hb ▸ le_max_left _ _) hG0 hG
      (fun v hv => ⟨hGnz v, hbo v hv⟩) z hz
    exact h.trans (by norm_num)

/-- Disk avoidance provides the estimates at the comparable visits. -/
theorem return_with_halfPlaneLift_of_disk_avoidance
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (avoidance : Specs.YeChenExp.MAvoid.disk_avoidance_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_nearby_visit_avoidance compare
  intro c μ _ hreg _ _ _ _ _
  obtain ⟨δ, hδ, hbound⟩ := avoidance c μ hreg
  exact ⟨1, δ, zero_lt_one, hδ, fun p _ _ _ _ j hj hjp _ z => hbound p j hj hjp z⟩

/-- An injective holomorphic map omitting zero on a disk stays uniformly
away from zero relative to its central value on the concentric half disk. -/
private theorem modulus_lower_on_half_disk :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : ℂ → ℂ) (R : ℝ), 0 < R →
      UnivalentOn (disk 0 R) F → (∀ z ∈ disk 0 R, F z ≠ 0) →
      ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖F 0‖ ≤ B * ‖F z‖ := by
  obtain ⟨_, C, _, hC, hdist⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  intro F R hR hF hzero z hz
  let G := fun w => (F w)⁻¹
  have hz' : z ∈ disk 0 R := (closedBall_subset_ball (by linarith)) hz
  have hG : UnivalentOn (disk 0 R) G :=
    ⟨⟨isOpen_ball, fun w hw => (hF.1.2 w hw).inv (hzero w hw)⟩,
      fun x hx y hy hxy => hF.2 hx hy (inv_injective hxy)⟩
  have hq : R * ‖deriv G 0‖ / 4 ≤ ‖G 0‖ := by
    by_contra! hh
    have hm : (0 : ℂ) ∈ disk (G 0) (R * ‖deriv G 0‖ / 4) := by
      change dist (0 : ℂ) (G 0) < _
      simpa only [dist_zero_left] using hh
    obtain ⟨w, hw, heq⟩ := quarter G 0 R hR hG hm
    exact (inv_ne_zero (hzero w hw)) heq
  have hDiff : ‖G z - G 0‖ ≤ C * ‖deriv G 0‖ * ‖z‖ := by
    by_cases he : z = 0
    · simp [he]
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2 * R) := mem_closedBall_self (by positivity)
    have hzh : z ∈ closedBall (0 : ℂ) (1 / 2 * R) := by
      rw [show 1 / 2 * R = R / 2 by ring]
      exact hz
    have hh := ((hdist G 0 R hR hG 0 h0 z hzh).2 (Ne.symm he)).2
    rw [sub_zero, norm_div] at hh
    exact (div_le_iff₀ (norm_pos_iff.mpr he)).mp hh
  have hznorm : ‖z‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hz
  have hbound : ‖G z‖ ≤ (1 + 2 * C) * ‖G 0‖ := calc
    ‖G z‖ ≤ ‖G z - G 0‖ + ‖G 0‖ := by
      simpa only [add_comm] using norm_le_insert' (G z) (G 0)
    _ ≤ C * ‖deriv G 0‖ * ‖z‖ + ‖G 0‖ := add_le_add hDiff le_rfl
    _ ≤ C * ‖deriv G 0‖ * (R / 2) + ‖G 0‖ := by gcongr
    _ = (2 * C) * (R * ‖deriv G 0‖ / 4) + ‖G 0‖ := by ring
    _ ≤ (2 * C) * ‖G 0‖ + ‖G 0‖ := by gcongr
    _ = (1 + 2 * C) * ‖G 0‖ := by ring
  have hF0 : 0 < ‖F 0‖ := norm_pos_iff.mpr (hzero 0 (mem_ball_self hR))
  have hFz : 0 < ‖F z‖ := norm_pos_iff.mpr (hzero _ hz')
  change ‖(F z)⁻¹‖ ≤ (1 + 2 * C) * ‖(F 0)⁻¹‖ at hbound
  rw [norm_inv, norm_inv, ← one_div ‖F z‖, ← one_div ‖F 0‖, mul_one_div] at hbound
  simpa only [one_mul] using (div_le_div_iff₀ hFz hF0).mp hbound

private theorem b_toReal_le_orbit_norm {c : ℂ} {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    (b c N).toReal ≤ ‖a c j‖ := by
  have hb : b c N ≤ ENNReal.ofReal ‖a c j‖ := Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, hjN⟩)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.toReal_le_toReal (b_finite c (hj.trans hjN)).ne ENNReal.ofReal_ne_top).mpr hb

/-- A controlled return at a smaller scale gives a uniform disk of univalence
at every earlier time. -/
theorem uniform_univalence_of_return_with_halfPlaneLift
    (returns : Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N →
        UnivalentOn (disk 0 (κ * (b c N).toReal)) ((f c)^[N]) := by
  intro c μ hreg
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨_, _, _, _, _, _, _, _, hΓ, _, _⟩ := two_bands hc (∅ : Set ℂ) isCompact_empty
  obtain ⟨s₀, L, C, hs₀, hL, hC, K, _, _, hreturn⟩ := returns c μ _ hreg hΓ
  let T := ‖a c 1‖
  have hT : 0 < T := norm_pos_iff.mpr (iterate_ne_zero hc Nat.one_pos 0)
  let α := min (s₀ / (2 * T)) (2 * (C * C))⁻¹
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨L * (L * α), by positivity, ?_⟩
  intro N hN
  let t := (b c N).toReal
  have ht : 0 < t := ENNReal.toReal_pos (b_positive hc N).ne' (b_finite c hN).ne
  have htT : t ≤ T := b_toReal_le_orbit_norm Nat.one_pos hN
  let s := α * t
  have hs : 0 < s := mul_pos hα ht
  have hs₀' : s < s₀ := calc
    s ≤ (s₀ / (2 * T)) * T := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le |>.trans
      (mul_le_mul_of_nonneg_left htT (by positivity))
    _ = s₀ / 2 := by field_simp
    _ < s₀ := by linarith
  obtain ⟨p, d, _, hd, _, hlow, hhigh, _, _, had, _, _, hu, _⟩ := hreturn s hs hs₀'
  let r := ‖a c p‖
  have hdN : N < d := by
    by_contra! hle
    have hsmall : ‖a c d‖ ≤ t / 2 := calc
      ‖a c d‖ ≤ C * r := had
      _ ≤ C * (C * s) := mul_le_mul_of_nonneg_left hhigh hC.le
      _ = C * C * α * t := by dsimp [s]; ring
      _ ≤ C * C * (2 * (C * C))⁻¹ * t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
          ht.le
      _ = t / 2 := by field_simp
    have htad : t ≤ ‖a c d‖ := b_toReal_le_orbit_norm hd hle
    linarith
  have hsub : disk (0 : ℂ) ((L * (L * α)) * t) ⊆ disk 0 (L * r) := by
    apply ball_subset_ball
    calc
      L * (L * α) * t = L * (L * s) := by dsimp [s]; ring
      _ ≤ L * r := mul_le_mul_of_nonneg_left hlow hL.le
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c N z).differentiableAt⟩, ?_⟩
  intro x hx y hy hxy
  apply hu.2 (hsub hx) (hsub hy)
  change (f c)^[d] x = (f c)^[d] y
  rw [← Nat.sub_add_cancel hdN.le, iterate_add_apply, iterate_add_apply, hxy]

/-- With visit comparison available, the uniform lower disk bound alone is
equivalent to the controlled return conclusion. -/
theorem return_with_halfPlaneLift_iff_uniform_univalence
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type ↔
      ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
        ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N →
          UnivalentOn (disk 0 (κ * (b c N).toReal)) ((f c)^[N]) := by
  refine ⟨uniform_univalence_of_return_with_halfPlaneLift, ?_⟩
  intro h
  exact return_with_halfPlaneLift_of_record_univalence compare
    (fun c μ hreg => by
      obtain ⟨κ, hκ, huniv⟩ := h c μ hreg
      exact ⟨κ, hκ, fun p hp => huniv p hp.1⟩)

/-- Controlled returns imply the disk avoidance estimate of Proposition 14.1. -/
theorem disk_avoidance_of_return_with_halfPlaneLift
    (returns : Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    Specs.YeChenExp.MAvoid.disk_avoidance_type := by
  intro c μ hreg
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨κ, hκ, huni⟩ := uniform_univalence_of_return_with_halfPlaneLift returns c μ hreg
  obtain ⟨B, hB, hlower⟩ := modulus_lower_on_half_disk
  let δ := min (κ / 2) B⁻¹
  refine ⟨δ, lt_min (by positivity) (by positivity), ?_⟩
  intro N j hj hjN z
  let t := (b c N).toReal
  have hN : 0 < N := hj.trans hjN
  have ht : 0 < t := ENNReal.toReal_pos (b_positive hc N).ne' (b_finite c hN).ne
  by_cases hz : δ * t ≤ ‖z‖
  · exact hz.trans (le_max_left _ _)
  refine (le_max_iff).mpr (Or.inr ?_)
  let R := κ * t
  have hR : 0 < R := mul_pos hκ ht
  have hz' : z ∈ closedBall (0 : ℂ) (R / 2) := by
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖z‖ ≤ δ * t := (lt_of_not_ge hz).le
      _ ≤ (κ / 2) * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
      _ = R / 2 := by dsimp [R]; ring
  have hF : UnivalentOn (disk 0 R) ((f c)^[j]) := by
    refine ⟨⟨isOpen_ball, fun w _ => (hasDerivAt_iterate c j w).differentiableAt⟩, ?_⟩
    intro x hx y hy hxy
    apply (huni N hN).2 hx hy
    rw [← Nat.sub_add_cancel hjN, iterate_add_apply, iterate_add_apply, hxy]
  have hval : t ≤ B * ‖(f c)^[j] z‖ :=
    (b_toReal_le_orbit_norm hj hjN).trans (hlower _ _ hR hF (fun w _ => iterate_ne_zero hc hj w) z hz')
  have hdiv : t / B ≤ ‖(f c)^[j] z‖ :=
    (div_le_iff₀ hB).mpr (by simpa only [mul_comm B] using hval)
  calc
    δ * t ≤ B⁻¹ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le
    _ = t / B := (div_eq_inv_mul _ _).symm
    _ ≤ ‖(f c)^[j] z‖ := hdiv

/-- With visit comparison available, the controlled return theorem and
the disk avoidance estimate are equivalent. -/
theorem return_with_halfPlaneLift_iff_disk_avoidance
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type ↔
      Specs.YeChenExp.MAvoid.disk_avoidance_type :=
  ⟨disk_avoidance_of_return_with_halfPlaneLift, return_with_halfPlaneLift_of_disk_avoidance compare⟩

/-- Failure of the controlled-return conclusion would give orbit segments
with both ends arbitrarily close to zero relative to the record scale. -/
theorem close_orbit_segments_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ ∧
      ∀ δ : ℝ, 0 < δ → ∃ (N j : ℕ) (z : ℂ), 1 ≤ j ∧ j ≤ N ∧
        max ‖z‖ ‖(f c)^[j] z‖ < δ * (b c N).toReal := by
  by_contra! h
  apply hfail (return_with_halfPlaneLift_of_disk_avoidance compare ?_)
  intro c μ hreg
  obtain ⟨δ, hδ, hb⟩ := h c μ hreg
  exact ⟨δ, hδ, fun N j hj hjN z => hb N j z hj hjN⟩

/-- Failure of the controlled-return estimate forces close endpoints at
visits whose singular orbit moduli stay comparable to the record moduli. -/
theorem close_nearby_visits_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
        ∀ s₁ δ : ℝ, 0 < s₁ → 0 < δ →
          ∃ (p j : ℕ) (z : ℂ), Specs.YeChenExp.MRegime.StrictRecord c p ∧
            (b c p).toReal = ‖a c p‖ ∧ (b c p).toReal < s₁ ∧ ε ≤ ‖D c p‖ ∧
            1 ≤ j ∧ j ≤ p ∧ ‖a c j‖ ≤ A * (b c p).toReal ∧
            max ‖z‖ ‖(f c)^[j] z‖ < δ * (b c p).toReal := by
  by_contra! h
  apply hfail (return_with_halfPlaneLift_of_nearby_visit_avoidance compare ?_)
  intro c μ Γ hreg hΓ ε hε A hA
  obtain ⟨s₁, δ, hs₁, hδ, hb⟩ := h c μ Γ hreg hΓ ε A hε hA
  refine ⟨s₁, δ, hs₁, hδ, fun p hp hrecord hrs hD j hj hjp haj z => ?_⟩
  exact hb p j z hp hrecord hrs hD hj hjp haj

private theorem littleO_of_nonneg_bound {A B t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hb : ∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ A i ≤ t i * B i) :
    A =o[atTop] B := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with i hi
  obtain ⟨hAi, hBi, hbound⟩ := hb i
  simpa only [Real.norm_eq_abs, abs_of_nonneg hAi, abs_of_nonneg hBi] using
    hbound.trans (mul_le_mul_of_nonneg_right hi.le hBi)

private theorem asymp_of_two_sided_bounds {A B : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, B i / 2 ≤ A i ∧ A i ≤ 4 * B i) :
    Specs.YeChenExp.Limits.Asymp atTop A B := by
  refine ⟨⟨4, by norm_num, hb.mono fun _ hi => hi.2⟩, ⟨2, by norm_num, ?_⟩⟩
  exact hb.mono fun _ hi => by linarith [hi.1]

private theorem marked_orbits_of_close_segments {c : ℂ} {μ : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ (N j : ℕ) (z : ℂ), 1 ≤ j ∧ j ≤ N ∧
      max ‖z‖ ‖(f c)^[j] z‖ < δ * (b c N).toReal) :
    ∃ orbit : ℕ → Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData,
      Specs.YeChenExp.MThreeData.Admissible (⟨c, hreg.1.1⟩ : Parameter) atTop orbit := by
  let L (i : ℕ) : ℝ := i + 1
  have hLpos (i : ℕ) : 0 < L i := by dsimp [L]; positivity
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hLsq : Tendsto (fun i => L i ^ 2) atTop atTop := by
    simpa only [pow_two] using hL.atTop_mul_atTop₀ hL
  have hExp : Tendsto (fun i => Real.exp (-(L i ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLsq)
  have hExpL : Tendsto (fun i => Real.exp (-L i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  choose N j z hj hjN hclose' using
    fun i : ℕ => hclose (Real.exp (-(L i ^ 2) - L i)) (Real.exp_pos _)
  let M (i : ℕ) := (b c (N i)).toReal
  let A (i : ℕ) := max ‖z i‖ ‖(f c)^[j i] (z i)‖
  let s (i : ℕ) := M i * Real.exp (-(L i ^ 2))
  let a' (i : ℕ) := s i * Real.exp (-L i)
  let b' (i : ℕ) := s i / 2
  have hMpos (i : ℕ) : 0 < M i :=
    ENNReal.toReal_pos (b_positive hreg.1.1 _).ne' (b_finite c (by have := hj i; have := hjN i; omega)).ne
  have hA (i : ℕ) : 0 ≤ A i := (norm_nonneg _).trans (le_max_left _ _)
  have hs (i : ℕ) : 0 < s i := mul_pos (hMpos i) (Real.exp_pos _)
  have ha' (i : ℕ) : 0 < a' i := mul_pos (hs i) (Real.exp_pos _)
  have hb' (i : ℕ) : 0 < b' i := half_pos (hs i)
  have hAa' (i : ℕ) : A i < a' i := by
    calc
      A i < Real.exp (-(L i ^ 2) - L i) * M i := hclose' i
      _ = a' i := by rw [sub_eq_add_neg, Real.exp_add]; dsimp only [a', s]; ring
  have hAs : A =o[atTop] s := littleO_of_nonneg_bound hExpL fun i =>
    ⟨hA i, (hs i).le, (hAa' i).le.trans_eq (mul_comm _ _)⟩
  have hsM : s =o[atTop] M := littleO_of_nonneg_bound hExp fun i =>
    ⟨(hs i).le, (hMpos i).le, (mul_comm _ _).le⟩
  have hAM := hAs.trans hsM
  have hlog (i : ℕ) : Real.log (M i / s i) = L i ^ 2 := by
    have heq : M i / s i = Real.exp (L i ^ 2) := by
      dsimp only [s]
      rw [div_mul_eq_div_div, div_self (hMpos i).ne', Real.exp_neg, div_inv_eq_mul, one_mul]
    rw [heq, Real.log_exp]
  have hLlog : L =o[atTop] (fun i => Real.log (M i / s i)) := by
    refine littleO_of_nonneg_bound (tendsto_inv_atTop_zero.comp hL) fun i => ?_
    change 0 ≤ L i ∧ 0 ≤ Real.log (M i / s i) ∧
      L i ≤ (L i)⁻¹ * Real.log (M i / s i)
    rw [hlog]
    refine ⟨(hLpos i).le, sq_nonneg _, le_of_eq ?_⟩
    field_simp [(hLpos i).ne']
  have hj' : ∀ᶠ i in atTop, 1 ≤ j i ∧ j i ≤ N i :=
    Eventually.of_forall fun i => ⟨hj i, hjN i⟩
  obtain ⟨_, hM0, _⟩ := small_return_limits hreg hj' hAM
  have hM0' : Tendsto M atTop (𝓝 0) := hM0
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s, mul_zero] using hM0'.mul hExp
  have hb0 : Tendsto b' atTop (𝓝 0) := by
    simpa only [b', zero_div] using hs0.div_const 2
  have ha'b' : a' =o[atTop] b' := by
    apply littleO_of_nonneg_bound (show Tendsto (fun i => 2 * Real.exp (-L i)) atTop (𝓝 0) by
      simpa only [mul_zero] using hExpL.const_mul 2)
    intro i
    refine ⟨(ha' i).le, (hb' i).le, le_of_eq ?_⟩
    dsimp only [a', b']
    ring
  let Q (i : ℕ) := Real.sqrt (a' i * b' i)
  let d (i : ℕ) := Real.sqrt (a' i * Q i)
  let τ (i : ℕ) (k : Fin 3) : ℝ := ![d i, 2 * d i, Q i] k
  have hτ : ∀ᶠ i in atTop, ∀ k, ‖z i‖ < τ i k ∧ τ i k < s i := by
    filter_upwards [ha'b'.def (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi
    rw [Real.norm_eq_abs, abs_of_pos (ha' i), Real.norm_eq_abs, abs_of_pos (hb' i)] at hi
    have hab : a' i < b' i := by linarith [hb' i]
    have hgeom {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
        x < Real.sqrt (x * y) ∧ Real.sqrt (x * y) < y := by
      constructor
      · apply (Real.lt_sqrt hx.le).mpr
        rw [sq]
        exact mul_lt_mul_of_pos_left hxy hx
      · apply (Real.sqrt_lt (mul_nonneg hx.le (hx.trans hxy).le) (hx.trans hxy).le).mpr
        rw [sq]
        exact mul_lt_mul_of_pos_right hxy (hx.trans hxy)
    have hQ := hgeom (ha' i) hab
    have hd := hgeom (ha' i) hQ.1
    have hz : ‖z i‖ < a' i := (le_max_left _ _).trans_lt (hAa' i)
    have h2d : 2 * d i < s i := by dsimp [b', Q, d] at hQ hd; dsimp [d, Q]; linarith
    have hQlt : Q i < s i := by dsimp [b', Q] at hQ; dsimp [Q]; linarith [hs i]
    have hdpos : 0 < d i := (ha' i).trans hd.1
    intro k
    fin_cases k
    · exact ⟨hz.trans hd.1, (show d i ≤ 2 * d i by linarith).trans_lt h2d⟩
    · exact ⟨(hz.trans hd.1).trans_le (by linarith : d i ≤ 2 * d i), h2d⟩
    · exact ⟨hz.trans hQ.1, hQlt⟩
  have hdisp := displace_small_return hreg hj' hAM (Eventually.of_forall hs)
    hAs hsM hL hLlog (1 / 8 : ℝ) (by norm_num)
  let marks (i : ℕ) (v : Fin 3 → ℂ) (k : Fin 3 → ℕ) : Prop :=
    ∀ q : Fin 3, 2 ≤ k q ∧ (7 / 8) * τ i q ≤ ‖v q‖ ∧ ‖v q‖ ≤ (9 / 8) * τ i q ∧
      (∀ l : ℕ, 1 ≤ l → l < k q → b' i ≤ ‖(f c)^[l] (v q)‖) ∧
      ‖(f c)^[k q] (v q)‖ ≤ a' i
  have hmarks : ∀ᶠ i in atTop, ∃ v k, marks i v k := by
    filter_upwards [hdisp, hτ] with i hi hτi
    have hmark (q : Fin 3) := hi (τ i q) (hτi q).1 (hτi q).2
    choose v k hk _ hnorm hprior hfinal using hmark
    refine ⟨v, k, fun q => ⟨hk q, ?_, ?_, ?_, hfinal q⟩⟩
    · have ht : 0 < τ i q := (norm_nonneg _).trans_lt (hτi q).1
      have h := (abs_lt.mp (hnorm q)).1
      apply ((le_div_iff₀ ht).mp _)
      linarith
    · have ht : 0 < τ i q := (norm_nonneg _).trans_lt (hτi q).1
      apply (div_le_iff₀ ht).mp
      linarith [(abs_lt.mp (hnorm q)).2]
    · intro l hl hlk
      exact (show b' i ≤ (1 - 1 / 8) * s i by dsimp [b']; linarith [hs i]).trans
        (hprior q l hl hlk)
  classical
  let v (i : ℕ) : Fin 3 → ℂ := if h : ∃ v k, marks i v k then h.choose else 0
  let k (i : ℕ) : Fin 3 → ℕ := if h : ∃ v k, marks i v k then h.choose_spec.choose else 0
  have hvk : ∀ᶠ i in atTop, ∀ q : Fin 3, 2 ≤ k i q ∧
      (7 / 8) * τ i q ≤ ‖v i q‖ ∧ ‖v i q‖ ≤ (9 / 8) * τ i q ∧
      (∀ l : ℕ, 1 ≤ l → l < k i q → b' i ≤ ‖(f c)^[l] (v i q)‖) ∧
      ‖(f c)^[k i q] (v i q)‖ ≤ a' i :=
    hmarks.mono fun i hi => by simpa only [v, k, dite_eq_left hi] using hi.choose_spec.choose_spec
  let orbit (i : ℕ) : Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData :=
    ⟨a' i, b' i, v i, k i⟩
  refine ⟨orbit, hb0, Eventually.of_forall (fun i => ⟨ha' i, hb' i⟩), ha'b',
    ?_, ?_, ?_, ?_, ?_⟩
  · apply asymp_of_two_sided_bounds
    filter_upwards [hvk] with i hi
    change d i / 2 ≤ ‖v i 0‖ ∧ ‖v i 0‖ ≤ 4 * d i
    have hl : (7 / 8) * d i ≤ ‖v i 0‖ := (hi 0).2.1
    have hu : ‖v i 0‖ ≤ (9 / 8) * d i := (hi 0).2.2.1
    exact ⟨by linarith [show 0 ≤ d i from Real.sqrt_nonneg _],
      by linarith [show 0 ≤ d i from Real.sqrt_nonneg _]⟩
  · apply asymp_of_two_sided_bounds
    filter_upwards [hvk] with i hi
    change d i / 2 ≤ ‖v i 1‖ ∧ ‖v i 1‖ ≤ 4 * d i
    have hl : (7 / 8) * (2 * d i) ≤ ‖v i 1‖ := (hi 1).2.1
    have hu : ‖v i 1‖ ≤ (9 / 8) * (2 * d i) := (hi 1).2.2.1
    exact ⟨by linarith [show 0 ≤ d i from Real.sqrt_nonneg _],
      by linarith [show 0 ≤ d i from Real.sqrt_nonneg _]⟩
  · apply asymp_of_two_sided_bounds
    filter_upwards [hvk] with i hi
    change d i / 2 ≤ ‖v i 0 - v i 1‖ ∧ ‖v i 0 - v i 1‖ ≤ 4 * d i
    have hu₀ : ‖v i 0‖ ≤ (9 / 8) * d i := (hi 0).2.2.1
    have hl₁ : (7 / 8) * (2 * d i) ≤ ‖v i 1‖ := (hi 1).2.1
    have hu₁ : ‖v i 1‖ ≤ (9 / 8) * (2 * d i) := (hi 1).2.2.1
    -- Use the upper bound on the first mark and the lower bound on the second.
    -- For the upper bound on separation the two norm bounds sum to 27d/8.
    have hlo := norm_sub_norm_le (v i 1) (v i 0)
    rw [norm_sub_rev] at hlo
    have hhi := norm_sub_le (v i 0) (v i 1)
    exact ⟨by linarith [show 0 ≤ d i from Real.sqrt_nonneg _], by linarith [show 0 ≤ d i from Real.sqrt_nonneg _]⟩
  · apply asymp_of_two_sided_bounds
    filter_upwards [hvk] with i hi
    change Q i / 2 ≤ ‖v i 2‖ ∧ ‖v i 2‖ ≤ 4 * Q i
    have hl : (7 / 8) * Q i ≤ ‖v i 2‖ := (hi 2).2.1
    have hu : ‖v i 2‖ ≤ (9 / 8) * Q i := (hi 2).2.2.1
    exact ⟨by linarith [show 0 ≤ Q i from Real.sqrt_nonneg _],
      by linarith [show 0 ≤ Q i from Real.sqrt_nonneg _]⟩
  · exact hvk.mono fun i hi q => ⟨(hi q).1, (hi q).2.2.2⟩

private theorem measurableSet_accumulating_at_zero (c : ℂ) :
    MeasurableSet {x : ℂ | MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)} := by
  have hset :
      {x : ℂ | MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)} =
        ⋂ k : ℕ, ⋂ N : ℕ, ⋃ n : {n : ℕ // N ≤ n},
          ((f c)^[n.val]) ⁻¹' ball (0 : ℂ) (1 / ((k : ℝ) + 1)) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.exists, mem_preimage]
    rw [(Metric.nhds_basis_ball_inv_nat_succ (x := (0 : ℂ))).mapClusterPt_iff_frequently]
    simp only [true_implies, frequently_atTop, exists_prop]
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun n =>
      isOpen_ball.measurableSet.preimage
        (continuous_iff_continuousAt.mpr fun z =>
          (hasDerivAt_iterate c n.val z).differentiableAt.continuousAt).measurable

private theorem nullMeasurableSet_unit_and_accumulating {c : ℂ} {μ : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) :
    NullMeasurableSet {x : ℂ | ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)}
      Specs.YeChenExp.Base.planeArea := by
  have hmeas : AEMeasurable (fun x => ‖μ x‖) Specs.YeChenExp.Base.planeArea :=
    continuous_norm.measurable.comp_aemeasurable hreg.1.2.2.2.1.1
  exact (hmeas.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))).inter
    (measurableSet_accumulating_at_zero c).nullMeasurableSet

/-- A positive-area set of unit-field orbits accumulating at zero rules
out arbitrarily close orbit segments at this parameter. -/
private theorem no_close_segments_of_positive_area_accumulation {c : ℂ} {μ : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hpos : 0 < Specs.YeChenExp.Base.planeArea {x : ℂ | ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)})
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ (N j : ℕ) (z : ℂ), 1 ≤ j ∧ j ≤ N ∧
      max ‖z‖ ‖(f c)^[j] z‖ < δ * (b c N).toReal) : False := by
  let param : Parameter := ⟨c, hreg.1.1⟩
  let S := {x : ℂ | ‖μ x‖ = 1 ∧
    MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)}
  have hS : NullMeasurableSet S Specs.YeChenExp.Base.planeArea :=
    nullMeasurableSet_unit_and_accumulating hreg
  have hmarks : ∀ᵐ x ∂(Specs.YeChenExp.Base.planeArea.restrict S),
      x ∈ Specs.YeChenExp.Julia.J c ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x) := by
    filter_upwards [ae_restrict_mem₀ hS] with x hx
    exact ⟨hreg.1.2.1.symm ▸ mem_univ x, hx⟩
  have hfield := hreg.1.2.2.2
  obtain ⟨E, C, ε, _, hE, hbounded, harea, hε, hpoints, hfirst⟩ :=
    exists_first_entry_set param μ S (not_hyperbolic_of_all_repelling hreg.1.2.2.1)
      hfield hS hpos hmarks
  apply threeMarked_obstruction param μ E C hfield hE.nullMeasurableSet
    (fun x hx => (hpoints x hx).1) hbounded harea
    (fun x hx => ⟨(hpoints x hx).2.2.1, (hpoints x hx).2.1⟩)
    ⟨ε, hε, fun x hx => (hpoints x hx).2.2.2.2.1⟩
  · refine ⟨ε, hε, fun r hr x hx => ?_⟩
    obtain ⟨n, _, hprior, hlow, hhigh⟩ := hfirst r hr.1 hr.2 x hx
    exact ⟨n, hhigh, hprior, hlow⟩
  · exact marked_orbits_of_close_segments hreg hclose

/-- If the return conclusion fails, some regime
has a null set of unit-field points accumulating at zero. -/
theorem null_accumulation_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ ∧
      Specs.YeChenExp.Base.planeArea {x : ℂ | ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)} = 0 := by
  obtain ⟨c, μ, hreg, hclose⟩ :=
    close_orbit_segments_of_no_return_with_halfPlaneLift compare hfail
  refine ⟨c, μ, hreg, nonpos_iff_eq_zero.mp (le_of_not_gt fun hpos => ?_)⟩
  exact no_close_segments_of_positive_area_accumulation hreg hpos hclose

/-- Positive area of the accumulating unit-field set in each regime
suffices for the controlled return and its half-plane lift. -/
theorem return_with_halfPlaneLift_of_positive_area_accumulation
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (positive_area : ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
      0 < Specs.YeChenExp.Base.planeArea {x : ℂ | ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)}) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  by_contra hfail
  obtain ⟨c, μ, hreg, hnull⟩ := null_accumulation_of_no_return_with_halfPlaneLift compare hfail
  exact (positive_area c μ hreg).ne' hnull

/-- A disk missing the singular orbit carries the marked inverse of any
iterate at its center. -/
private theorem marked_inverse_on_disk_off_singular_orbit
    {c x : ℂ} {n : ℕ} {r : ℝ} (hc : c ≠ 0) (hr : 0 < r)
    (havoid : ∀ j < n, a c j ∉ ball ((f c)^[n] x) r) :
    ∃ g, Specs.YeChenExp.MInverseRadius.IsMarkedInverseBranch c n x r g := by
  let y := (f c)^[n] x
  let U := ball y r
  have hyU : y ∈ U := mem_ball_self hr
  let : ContractibleSpace U := Metric.contractibleSpace_ball hr
  obtain ⟨g, ⟨_, hmark, hgu, hright⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc
      ⟨⟨y, hyU⟩, isOpen_ball, (convex_ball y r).isPreconnected⟩ inferInstance havoid hyU rfl
  exact ⟨g, hgu, fun v hv => hright hv, hmark⟩

/-- Moving endpoints near a point off the closed singular orbit admit
marked inverse disks of a common radius. -/
private theorem inverse_disks_near_point_off_singular_orbit
    {c w : ℂ} (hc : c ≠ 0) (hw : w ∉ closure (range (a c))) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (x : ℂ), (f c)^[n] x ∈ ball w r →
      ∃ g, Specs.YeChenExp.MInverseRadius.IsMarkedInverseBranch c n x r g := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, fun n x hy => ?_⟩
  apply marked_inverse_on_disk_off_singular_orbit hc hr
  intro j _ hj
  apply hsub _ (subset_closure (mem_range_self j))
  have hd := dist_triangle (a c j) ((f c)^[n] x) w
  have h₁ : dist (a c j) ((f c)^[n] x) < r := hj
  have h₂ : dist ((f c)^[n] x) w < r := hy
  change dist (a c j) w < R
  dsimp [r] at h₁ h₂
  linarith

/-- A finite limit point off the closed singular orbit gives a fixed-size
marked inverse disk at arbitrarily late times. -/
private theorem bounded_inverse_disks_of_cluster_off_singular_orbit
    {c x w : ℂ} (hc : c ≠ 0) (hw : w ∉ closure (range (a c)))
    (hcluster : MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x)) :
    Specs.YeChenExp.MNonradial.HasBoundedInverseDisks c x := by
  obtain ⟨r, hr, hbranches⟩ := inverse_disks_near_point_off_singular_orbit hc hw
  have hfreq := frequently_atTop.mp (hcluster.frequently (Metric.ball_mem_nhds w hr))
  refine ⟨‖w‖ + r, r, hr, fun N => ?_⟩
  obtain ⟨n, hn, hy⟩ := hfreq N
  refine ⟨n, hn, ?_, hbranches n x hy⟩
  have hy' : dist ((f c)^[n] x) w < r := hy
  calc
    ‖(f c)^[n] x‖ = dist ((f c)^[n] x) 0 := (dist_zero_right _).symm
    _ ≤ dist ((f c)^[n] x) w + dist w 0 := dist_triangle _ _ _
    _ ≤ ‖w‖ + r := by rw [dist_zero_right]; linarith

/-- The finite accumulation set of a nonescaping, nonradial Julia orbit
is a nonempty closed forward-invariant subset of the closed singular orbit. -/
private theorem finite_limit_set_of_nonradial_orbit
    {c x : ℂ} (hc : c ≠ 0) (hx : x ∈ Specs.YeChenExp.Julia.J c)
    (hnonescape : ¬ Tendsto (fun n : ℕ => ‖(f c)^[n] x‖) atTop atTop)
    (hnonradial : ¬ Specs.YeChenExp.MNonradial.IsRadial c x) :
    ∃ S : Set ℂ, S.Nonempty ∧ IsClosed S ∧ MapsTo (f c) S S ∧
      S ⊆ closure (range (a c)) ∧
      S = {w : ℂ | MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x)} := by
  let u := fun n : ℕ => (f c)^[n] x
  let S := {w : ℂ | MapClusterPt w atTop u}
  have hfreq : ∃ R : ℝ, ∃ᶠ n in atTop, u n ∈ closedBall (0 : ℂ) R := by
    contrapose! hnonescape
    apply Filter.tendsto_atTop.mpr
    intro R
    have h := hnonescape R
    filter_upwards [h] with n hn
    exact le_of_lt (lt_of_not_ge (fun hn' => hn (by simpa [u, mem_closedBall, dist_zero_right] using hn')))
  obtain ⟨R, hR⟩ := hfreq
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) R).exists_mapClusterPt_of_frequently hR
  refine ⟨S, ⟨w, hw⟩, isClosed_setOfPred_clusterPt, ?_, ?_, rfl⟩
  · intro v hv
    have hcomp : MapClusterPt (f c v) atTop (f c ∘ u) :=
      (show MapClusterPt v atTop u from hv).continuousAt_comp (hasDerivAt_f c v).continuousAt
    have heq : f c ∘ u = u ∘ (fun n => n + 1) := by
      funext n
      exact (iterate_succ_apply' (f c) n x).symm
    rw [heq] at hcomp
    exact hcomp.of_comp (tendsto_add_atTop_nat 1)
  · intro v hv
    by_contra h
    exact hnonradial ((radial_iff_bounded_inverse_disks c x hx).mpr
      (bounded_inverse_disks_of_cluster_off_singular_orbit hc h hv))

/-- For a nonzero start whose orbit does not accumulate at zero,
the lower bound on the tail extends to the whole orbit. -/
private theorem orbit_separated_of_not_accumulating {c x : ℂ}
    (hc : c ≠ 0) (hx : x ≠ 0)
    (h : ¬ MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖(f c)^[n] x‖ := by
  rw [(Metric.nhds_basis_ball_inv_nat_succ (x := (0 : ℂ))).mapClusterPt_iff_frequently] at h
  simp only [true_implies, not_forall, not_frequently] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk
  have hpos (n : ℕ) : 0 < ‖(f c)^[n] x‖ := by
    cases n with
    | zero => simpa using norm_pos_iff.mpr hx
    | succ n => exact norm_pos_iff.mpr (iterate_ne_zero hc (Nat.succ_pos n) x)
  have htail : ∀ n ≥ N, 1 / ((k : ℝ) + 1) ≤ ‖(f c)^[n] x‖ := by
    intro n hn
    exact le_of_not_gt (fun hn' => hN n hn (mem_ball_zero_iff.mpr hn'))
  have hwhole (m : ℕ) : ∀ r : ℝ, 0 < r →
      (∀ n ≥ m, r ≤ ‖(f c)^[n] x‖) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖(f c)^[n] x‖ := by
    induction m with
    | zero => exact fun r hr hb => ⟨r, hr, fun n => hb n n.zero_le⟩
    | succ m ih =>
      intro r hr hb
      apply ih (min r ‖(f c)^[m] x‖) (lt_min hr (hpos m))
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb n hn)
  exact hwhole N _ (by positivity) htail

/-- When accumulation has zero field area, a common positive lower bound
holds along the entire orbit for a positive-area set of unit-field points. -/
private theorem separated_field_orbits_of_null_accumulation
    {c : ℂ} {μ : ℂ → ℂ} (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hnull : Specs.YeChenExp.Base.planeArea {x : ℂ | ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)} = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ E : Set ℂ, NullMeasurableSet E Specs.YeChenExp.Base.planeArea ∧
      0 < Specs.YeChenExp.Base.planeArea E ∧
      (∀ x ∈ E, ‖μ x‖ = 1 ∧ ∀ n : ℕ, δ ≤ ‖(f c)^[n] x‖) ∧
      (∀ᵐ x ∂Specs.YeChenExp.Base.planeArea.restrict E,
        ¬ Tendsto (fun n : ℕ => ‖(f c)^[n] x‖) atTop atTop ∧
        ¬ Specs.YeChenExp.MNonradial.IsRadial c x ∧
        ¬ (∃ m p : ℕ, Specs.YeChenExp.Exp.PeriodicPoint c p ((f c)^[m] x))) := by
  obtain ⟨hμmeas, S, _, _, hS, hnorm⟩ := hreg.1.2.2.2.1
  have hgood := ae_field_nonradial c hreg.1.1 μ hreg.1.2.2.2
  have hav : ∀ᵐ x ∂Specs.YeChenExp.Base.planeArea, ¬ (‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)) := by
    apply ae_iff.mpr
    simpa only [not_not] using hnull
  let E (k : ℕ) := {x : ℂ | ‖μ x‖ = 1 ∧
    ∀ n : ℕ, 1 / ((k : ℝ) + 1) ≤ ‖(f c)^[n] x‖}
  have hSsub : S ≤ᵐ[Specs.YeChenExp.Base.planeArea] ⋃ k, E k := by
    filter_upwards [hnorm, hgood, hav] with x hn hg ha hx
    have hunit : ‖μ x‖ = 1 := by simpa [hx] using hn
    obtain ⟨δ, hδ, hsep⟩ :=
      orbit_separated_of_not_accumulating hreg.1.1 (hg hunit).2.1 (fun h => ha ⟨hunit, h⟩)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨k, hunit, fun n => hk.le.trans (hsep n)⟩
  have hEpos : ∃ k, 0 < Specs.YeChenExp.Base.planeArea (E k) := by
    by_contra! h
    have hzero := measure_iUnion_null (fun k => nonpos_iff_eq_zero.mp (h k))
    exact (hS.trans_le (measure_mono_ae hSsub)).ne' hzero
  obtain ⟨k, hk⟩ := hEpos
  have hEm : NullMeasurableSet (E k) Specs.YeChenExp.Base.planeArea := by
    have hunit := (continuous_norm.measurable.comp_aemeasurable hμmeas).nullMeasurableSet_preimage
      (measurableSet_singleton (1 : ℝ))
    have hlevels : MeasurableSet {x : ℂ | ∀ n : ℕ,
        1 / ((k : ℝ) + 1) ≤ ‖(f c)^[n] x‖} := by
      rw [show {x : ℂ | ∀ n : ℕ, 1 / ((k : ℝ) + 1) ≤ ‖(f c)^[n] x‖} =
        ⋂ n : ℕ, {x : ℂ | 1 / ((k : ℝ) + 1) ≤ ‖(f c)^[n] x‖} by ext; simp]
      apply MeasurableSet.iInter
      intro n
      have hn : Continuous ((f c)^[n]) :=
        continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_iterate c n x).differentiableAt.continuousAt
      exact (isClosed_le continuous_const hn.norm).measurableSet
    exact hunit.inter hlevels.nullMeasurableSet
  refine ⟨1 / ((k : ℝ) + 1), by positivity, E k, hEm, hk, fun _ hx => hx, ?_⟩
  filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem₀ hEm] with x hg hx
  exact ⟨(hg hx.1).2.2.1, (hg hx.1).2.2.2.1, (hg hx.1).2.2.2.2.1⟩

/-- Failure of the return estimate produces the positive-area separated
field set used to start the endpoint argument for accumulation at zero. -/
theorem separated_field_orbits_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ E : Set ℂ, NullMeasurableSet E Specs.YeChenExp.Base.planeArea ∧
        0 < Specs.YeChenExp.Base.planeArea E ∧
        (∀ x ∈ E, ‖μ x‖ = 1 ∧ ∀ n : ℕ, δ ≤ ‖(f c)^[n] x‖) ∧
        (∀ᵐ x ∂Specs.YeChenExp.Base.planeArea.restrict E,
          ¬ Tendsto (fun n : ℕ => ‖(f c)^[n] x‖) atTop atTop ∧
          ¬ Specs.YeChenExp.MNonradial.IsRadial c x ∧
          ¬ (∃ m p : ℕ, Specs.YeChenExp.Exp.PeriodicPoint c p ((f c)^[m] x))) := by
  obtain ⟨c, μ, hreg, hnull⟩ := null_accumulation_of_no_return_with_halfPlaneLift compare hfail
  exact ⟨c, μ, hreg, separated_field_orbits_of_null_accumulation hreg hnull⟩

/-- The endpoint set of (7.4) is closed. The approximating segments
can be chosen from different histories at each accuracy. -/
theorem endpointLimitSet_isClosed (c : ℂ) (δ : ℝ) :
    IsClosed (Specs.YeChenExp.MEndpoint.endpointLimitSet c δ) := by
  classical
  let L := Specs.YeChenExp.MEndpoint.endpointLimitSet c δ
  let A (z : ℂ) (n : ℕ) :=
    (Finset.Iic n).inf' Finset.nonempty_Iic (fun j => ‖(f c)^[j] z‖)
  let r := Specs.YeChenExp.MInverseRadius.truncatedInverseRadius c
  apply closure_subset_iff_isClosed.mp
  intro w hw
  let e := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (k : ℕ) : ∃ z : ℂ, ∃ n : ℕ, k ≤ n ∧ δ - e k ≤ A z n ∧
      r n z ≤ ENNReal.ofReal (e k) ∧ dist ((f c)^[n] z) w ≤ e k := by
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hw (e k / 2) (by positivity)
    obtain ⟨z, n, hn, hlow, hr, hlim⟩ := hv
    have hAbot : IsBoundedUnder (· ≥ ·) atTop (fun j => A (z j) (n j)) :=
      isBoundedUnder_of_eventually_ge (a := 0)
        (Eventually.of_forall fun j => Finset.le_inf' _ _ (fun l _ => norm_nonneg _))
    have hA : ∀ᶠ j in atTop, δ - e k < A (z j) (n j) :=
      eventually_lt_of_lt_liminf ((sub_lt_self δ (he k)).trans_le hlow) hAbot
    have hrad : ∀ᶠ j in atTop, r (n j) (z j) < ENNReal.ofReal (e k) :=
      hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (he k)))
    have hnear : ∀ᶠ j in atTop, dist ((f c)^[n j] (z j)) v < e k / 2 :=
      hlim.eventually (ball_mem_nhds v (by positivity))
    have hgood : ∀ᶠ j in atTop, k ≤ n j ∧ δ - e k < A (z j) (n j) ∧
        r (n j) (z j) < ENNReal.ofReal (e k) ∧ dist ((f c)^[n j] (z j)) v < e k / 2 := by
      filter_upwards [(Filter.tendsto_atTop.mp hn) k, hA, hrad, hnear] with j jn ja jr jd
      exact ⟨jn, ja, jr, jd⟩
    obtain ⟨j, hjn, hjA, hjr, hjd⟩ := hgood.exists
    refine ⟨z j, n j, hjn, hjA.le, hjr.le, ?_⟩
    have ht := dist_triangle ((f c)^[n j] (z j)) v w
    rw [dist_comm w v] at hdist
    linarith
  choose z n hn hA hr hdist using happ
  have hnlim : Tendsto n atTop atTop := Filter.tendsto_atTop.mpr fun N =>
    (eventually_ge_atTop N).mono fun j hj => hj.trans (hn j)
  have hrlim : Tendsto (fun k => r (n k) (z k)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal helim)
      (fun _ => bot_le) hr
  have hwlim : Tendsto (fun k => (f c)^[n k] (z k)) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (helim.eventually (gt_mem_nhds hε)).mono fun k hk => (hdist k).trans_lt hk
  have hupper : IsCoboundedUnder (· ≥ ·) atTop (fun k => A (z k) (n k)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hwlim)
    apply isCoboundedUnder_ge_of_le atTop
    intro k
    exact (Finset.inf'_le _ (Finset.mem_Iic.mpr le_rfl)).trans (hM _ (mem_range_self k))
  have hlower : IsBoundedUnder (· ≥ ·) atTop (fun k => A (z k) (n k)) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun k => Finset.le_inf' _ _ (fun j _ => norm_nonneg _))
  refine ⟨z, n, hnlim, (le_liminf_iff hupper hlower).mpr ?_, hrlim, hwlim⟩
  intro b hb
  exact (helim.eventually (gt_mem_nhds (sub_pos.mpr hb))).mono fun k hk =>
    (lt_sub_comm.mp hk).trans_le (hA k)

/-- Endpoint limits of collapsing marked inverse disks belong to the
closed singular orbit, even when the initial points of the segments vary. -/
theorem endpointLimitSet_subset_closed_singular_orbit {c : ℂ} (hc : c ≠ 0) (δ : ℝ) :
    Specs.YeChenExp.MEndpoint.endpointLimitSet c δ ⊆ closure (range (a c)) := by
  intro w hw
  by_contra hsing
  obtain ⟨r, hr, hbranch⟩ := inverse_disks_near_point_off_singular_orbit hc hsing
  obtain ⟨z, n, _, _, hcollapse, hlim⟩ := hw
  have hpos : 0 < min 1 (ENNReal.ofReal r) :=
    lt_min zero_lt_one (ENNReal.ofReal_pos.mpr hr)
  obtain ⟨j, hj, hj'⟩ := ((hlim.eventually (ball_mem_nhds w hr)).and
    (hcollapse.eventually (gt_mem_nhds hpos))).exists
  obtain ⟨g, hg⟩ := hbranch (n j) (z j) hj
  have hrad : ENNReal.ofReal r ≤ Specs.YeChenExp.MInverseRadius.inverseRadius c (n j) (z j) :=
    le_sSup ⟨r, ⟨hr, g, hg⟩, rfl⟩
  exact (not_lt_of_ge (min_le_min le_rfl hrad)) hj'

/-- The endpoint retains the lower modulus bound in the segment minimum. -/
theorem endpointLimitSet_norm_ge {c w : ℂ} {δ : ℝ}
    (hw : w ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet c δ) : δ ≤ ‖w‖ := by
  obtain ⟨z, n, _, hmin, _, hlim⟩ := hw
  let A := fun k => (Finset.Iic (n k)).inf' Finset.nonempty_Iic
    (fun j => ‖(f c)^[j] (z k)‖)
  by_contra! hlt
  let e := (δ + ‖w‖) / 2
  have hele : e < δ := by dsimp [e]; linarith
  have hwe : ‖w‖ < e := by dsimp [e]; linarith
  have hA : IsBoundedUnder (· ≥ ·) atTop A :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun k => Finset.le_inf' _ _ (fun j _ => norm_nonneg _))
  obtain ⟨k, hk, hk'⟩ := ((eventually_lt_of_lt_liminf (hele.trans_le hmin) hA).and
    (hlim.norm.eventually (gt_mem_nhds hwe))).exists
  have hkA : A k ≤ ‖(f c)^[n k] (z k)‖ :=
    Finset.inf'_le _ (Finset.mem_Iic.mpr le_rfl)
  exact (not_lt_of_ge hkA) (hk'.trans hk)

/-- A bounded singular orbit suffices for compactness of all endpoint limit sets. -/
theorem endpointLimitSet_compact_of_bounded_singular_orbit
    {c : ℂ} (hc : c ≠ 0) (hbounded : Bornology.IsBounded (range (a c))) (δ : ℝ) :
    IsCompact (Specs.YeChenExp.MEndpoint.endpointLimitSet c δ) :=
  isCompact_iff_isClosed_bounded.mpr
    ⟨endpointLimitSet_isClosed c δ,
      hbounded.closure.subset (endpointLimitSet_subset_closed_singular_orbit hc δ)⟩

/-- Injectivity of the exponential on a compact set extends to a bounded
open neighborhood of that set. -/
private theorem exponential_injective_neighborhood_of_compact {c : ℂ} (hc : c ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hKinj : InjOn (f c) K) :
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ K ⊆ U ∧ InjOn (f c) U := by
  have hcont : Continuous (f c) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_f c x).continuousAt
  let P : Set (ℂ × ℂ) :=
    {p | f c p.1 ≠ f c p.2} ∪ {p | dist p.1 p.2 < 1}
  have hP : IsOpen P :=
    (isOpen_ne_fun (hcont.comp continuous_fst) (hcont.comp continuous_snd)).union
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
  have hKP : K ×ˢ K ⊆ P := by
    intro p hp
    by_cases heq : f c p.1 = f c p.2
    · right
      change dist p.1 p.2 < 1
      rw [hKinj hp.1 hp.2 heq, dist_self]
      exact zero_lt_one
    · exact Or.inl heq
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma hK hK hP hKP
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hK.isBounded
  refine ⟨(U ∩ V) ∩ ball 0 R, (hU.inter hV).inter isOpen_ball,
    (isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) R)).subset inter_subset_right,
    fun x hx => ⟨⟨hKU hx, hKV hx⟩, hR hx⟩, ?_⟩
  intro x hx y hy hxy
  have hd : dist x y < 1 :=
    (hUV (show (x, y) ∈ U ×ˢ V from ⟨hx.1.1, hy.1.2⟩)).resolve_left (fun h => h hxy)
  change c * Complex.exp x = c * Complex.exp y at hxy
  have heq : Complex.exp (x - y) = Complex.exp 0 := by
    rw [Complex.exp_sub, mul_left_cancel₀ hc hxy, div_self (Complex.exp_ne_zero _),
      Complex.exp_zero]
  have him : |(x - y).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (by
      rw [← dist_eq_norm]
      exact hd.trans (by linarith [Real.pi_gt_three]))
  have hzero : x - y = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (abs_lt.mp him).1 (abs_lt.mp him).2.le
    (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos.le) heq
  exact sub_eq_zero.mp hzero

/-- Every finite limit point of a separated nonradial orbit is an endpoint
limit, using segments with the same initial point. -/
private theorem cluster_mem_endpointLimitSet {c x w : ℂ} {δ : ℝ}
    (hx : x ∈ Specs.YeChenExp.Julia.J c) (hnon : ¬ Specs.YeChenExp.MNonradial.IsRadial c x)
    (hsep : ∀ n : ℕ, δ ≤ ‖(f c)^[n] x‖)
    (hw : MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x)) :
    w ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet c δ := by
  obtain ⟨n, hn, hlim⟩ := hw.tendsto_subseq
  have hnTop := hn.tendsto_atTop
  have hbounded : Bornology.IsBounded (range fun j => (f c)^[n j] x) :=
    isBounded_range_of_tendsto _ hlim
  have hcollapse := (nonradial_inverse_radius_tendsto_zero c x hx hnon n hnTop hbounded).2
  let m := fun k => (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f c)^[j] x‖)
  have hm (k : ℕ) : δ ≤ m k := Finset.le_inf' _ _ (fun j _ => hsep j)
  have hmUpper (k : ℕ) : m k ≤ ‖x‖ := by
    simpa only [m, iterate_zero_apply] using (Finset.inf'_le (s := Finset.Iic (n k)) (fun j => ‖(f c)^[j] x‖)
      (Finset.mem_Iic.mpr (Nat.zero_le (n k))))
  have hmin : δ ≤ liminf m atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hmUpper) (Eventually.of_forall hm)
  exact ⟨fun _ => x, n, hnTop, hmin, hcollapse, hlim⟩

/-- For an orbit with a finite limit point, boundedness of its finite
limit set forces boundedness of the orbit. Use a compact set of first
exit points from a disk containing all the finite limit points. -/
private theorem eventually_in_ball_of_bounded_endpoint_limits
    {c x : ℂ} {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hsub : ∀ w, MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x) → w ∈ S)
    (hpoint : ∃ w, MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x)) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (f c)^[n] x ∈ ball (0 : ℂ) R := by
  classical
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hS
  refine ⟨R, ?_⟩
  let u := fun n : ℕ => (f c)^[n] x
  let B := ball (0 : ℂ) R
  change ∀ᶠ n in atTop, u n ∈ B
  by_contra h
  have hout : ∃ᶠ n in atTop, u n ∉ B := not_eventually.mp h
  obtain ⟨w, hw⟩ := hpoint
  have hin : ∃ᶠ n in atTop, u n ∈ B := hw.frequently
    (isOpen_ball.mem_nhds (hR (hsub w hw)))
  let K := f c '' closedBall (0 : ℂ) R \ B
  have hK : IsCompact K := ((isCompact_closedBall _ _).image (by
    exact continuous_iff_continuousAt.mpr fun y => (hasDerivAt_f c y).continuousAt)).diff isOpen_ball
  have hfreq : ∃ᶠ n in atTop, u n ∈ K := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨m, hm, hmB⟩ := frequently_atTop.mp hin N
    have hex : ∃ k, m ≤ k ∧ u k ∉ B := frequently_atTop.mp hout m
    let k := Nat.find hex
    have hk : m ≤ k ∧ u k ∉ B := Nat.find_spec hex
    have hmk : m < k := lt_of_le_of_ne hk.1 (fun he => hk.2 (he ▸ hmB))
    have hprev : u (k - 1) ∈ B := by
      by_contra hbad
      exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, hbad⟩
    refine ⟨k, hm.trans hk.1, ⟨?_, hk.2⟩⟩
    refine ⟨u (k - 1), ball_subset_closedBall hprev, ?_⟩
    change (f c) ((f c)^[k - 1] x) = (f c)^[k] x
    rw [← iterate_succ_apply' (f c) (k - 1) x, show (k - 1).succ = k by omega]
  obtain ⟨v, hvK, hv⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  exact hvK.2 (hR (hsub v hv))

/-- If all finite cluster points of an eventually bounded orbit lie in an
open set, the orbit eventually stays there. -/
private theorem eventually_in_open_of_endpoint_limits {c x : ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hsub : ∀ w, MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x) → w ∈ O)
    {R : ℝ} (hR : ∀ᶠ n in atTop, (f c)^[n] x ∈ ball (0 : ℂ) R) :
    ∀ᶠ n in atTop, (f c)^[n] x ∈ O := by
  by_contra h
  have hfreq := (not_eventually.mp h).and_eventually hR
  have hcompact := (isCompact_closedBall (0 : ℂ) R).diff hO
  obtain ⟨w, hw, hwlim⟩ := hcompact.exists_mapClusterPt_of_frequently
    (hfreq.mono fun _ ⟨ho, hr⟩ => ⟨ball_subset_closedBall hr, ho⟩)
  exact hw.2 (hsub w hwlim)

/-- Boundedness and injectivity on the endpoint limit set suffice to
transfer positive field area to it under failure of the return estimate. -/
theorem endpointLimitSet_positive_field_area_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (bounded : ∀ (c : ℂ) (t : ℝ), c ≠ 0 → Specs.YeChenExp.Julia.J c = univ →
      (∀ p w, Specs.YeChenExp.Exp.PeriodicPoint c p w → Specs.YeChenExp.Exp.Repelling c p w) →
      0 < t → t < 1 / 4 → Bornology.IsBounded (Specs.YeChenExp.MEndpoint.endpointLimitSet c t))
    (injective : Specs.YeChenExp.MEndpointInjective.endpointLimitSet_injOn_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧
        0 < Specs.YeChenExp.Base.planeArea
          (Specs.YeChenExp.MEndpoint.endpointLimitSet c t ∩ {x : ℂ | ‖μ x‖ = 1}) := by
  obtain ⟨c, μ, hreg, δ, hδ, E, hEm, hEpos, hE, _⟩ :=
    separated_field_orbits_of_no_return_with_halfPlaneLift compare hfail
  let t := min δ (1 / 8)
  have ht : 0 < t := lt_min hδ (by norm_num)
  have ht' : t < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have htδ : t ≤ δ := min_le_left _ _
  let L := Specs.YeChenExp.MEndpoint.endpointLimitSet c t
  have hc := hreg.1.1
  have hJ := hreg.1.2.1
  have hrep := hreg.1.2.2.1
  have hL : IsCompact L := isCompact_iff_isClosed_bounded.mpr
    ⟨endpointLimitSet_isClosed c t, bounded c t hc hJ hrep ht ht'⟩
  obtain ⟨O, hOo, _, hLO, hOinj⟩ :=
    exponential_injective_neighborhood_of_compact hc hL (injective c t hc hJ hrep ht ht')
  let W := O ∩ {x : ℂ | t ≤ ‖x‖}
  let Y := ⋂ n : ℕ, ((f c)^[n]) ⁻¹' W
  let T := Y ∩ {x : ℂ | ‖μ x‖ = 1}
  have hYm : MeasurableSet Y := by
    apply MeasurableSet.iInter
    intro n
    have hWm : MeasurableSet W :=
      hOo.measurableSet.inter (isClosed_le continuous_const continuous_norm).measurableSet
    exact hWm.preimage (continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_iterate c n z).differentiableAt.continuousAt).measurable
  have hYW : Y ⊆ W := fun x hx => by simpa using (mem_iInter.mp hx 0)
  have hYmap : MapsTo (f c) Y Y := by
    intro x hx
    apply mem_iInter.mpr
    intro n
    change (f c)^[n] (f c x) ∈ W
    rw [← iterate_succ_apply (f c) n x]
    exact mem_iInter.mp hx (n + 1)
  have hYinj : InjOn (f c) Y := hOinj.mono (hYW.trans inter_subset_left)
  have hnon := ae_field_nonradial c hc μ hreg.1.2.2.2
  have hconformal (n : ℕ) := iterate_conformal hc n
  have hnonconst (n : ℕ) := component_nonconstant (hconformal n).1.1 (hconformal n).2
  have hnorm : ∀ᵐ x ∂Specs.YeChenExp.Base.planeArea,
      ∀ n : ℕ, ‖μ ((f c)^[n] x)‖ = ‖μ x‖ := by
    apply ae_all_iff.mpr
    intro n
    have hi := invariant_pullback_iterate univ (f c) μ (hconformal 1).1
      (hnonconst 1) (mapsTo_univ _ _)
      (by
        rw [Measure.restrict_univ]
        exact hreg.1.2.2.2.2) n
    rw [Measure.restrict_univ] at hi
    filter_upwards [hi] with x hx
    exact (norm_pullback _ _ _ ((hconformal n).2 _ (mem_univ _))).symm.trans (congrArg norm hx)
  have hEsub : E ≤ᵐ[Specs.YeChenExp.Base.planeArea] ⋃ n : ℕ, ((f c)^[n]) ⁻¹' T := by
    filter_upwards [hnon, hnorm] with x hx hnormx hxE
    have hunit := (hE x hxE).1
    obtain ⟨hxJ, _, hesc, hrad, _⟩ := hx hunit
    have hsep n := htδ.trans ((hE x hxE).2 n)
    have hclusters : ∀ w, MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x) → w ∈ L :=
      fun _ hw => cluster_mem_endpointLimitSet hxJ hrad hsep hw
    obtain ⟨S, hS, _, _, _, heq⟩ := finite_limit_set_of_nonradial_orbit hc hxJ hesc hrad
    have hpoint : ∃ w, MapClusterPt w atTop (fun n : ℕ => (f c)^[n] x) := by
      rw [heq] at hS
      exact hS
    obtain ⟨R, hb⟩ :=
      eventually_in_ball_of_bounded_endpoint_limits hL.isBounded hclusters hpoint
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (eventually_in_open_of_endpoint_limits hOo (fun w hw => hLO (hclusters w hw)) hb)
    refine mem_iUnion.mpr ⟨N, ?_⟩
    refine ⟨mem_iInter.mpr fun n => ?_, (hnormx N).trans hunit⟩
    change (f c)^[n] ((f c)^[N] x) ∈ W
    rw [← iterate_add_apply]
    exact ⟨hN _ (by omega), hsep _⟩
  have hTpos : 0 < Specs.YeChenExp.Base.planeArea T := by
    by_contra! h
    have hzero := nonpos_iff_eq_zero.mp h
    have hnull : Specs.YeChenExp.Base.planeArea (⋃ n : ℕ, ((f c)^[n]) ⁻¹' T) = 0 := by
      apply measure_iUnion_null
      intro n
      simpa only [univ_inter] using preimage_null univ ((f c)^[n])
        (hconformal n).1 (hnonconst n) T hzero
    exact (hEpos.trans_le (measure_mono_ae hEsub)).ne' hnull
  have hrec := ae_forward_recurrent hc hJ Y hYm hYmap hYinj
  have hwithin : ∀ᵐ x ∂Specs.YeChenExp.Base.planeArea.restrict Y,
      x ∈ Y → x ∈ T → x ∈ L ∩ {x : ℂ | ‖μ x‖ = 1} := by
    filter_upwards [hrec, ae_restrict_of_ae hnon] with x hret hnonx hxY hxT
    have hunit : ‖μ x‖ = 1 := hxT.2
    obtain ⟨hxJ, _, _, hrad, _⟩ := hnonx hunit
    have hxCluster : MapClusterPt x atTop (fun n : ℕ => (f c)^[n] x) := by
      apply mapClusterPt_iff_frequently.mpr
      intro V hV
      exact frequently_atTop.mpr fun n =>
        let ⟨j, hj, hjV⟩ := hret V hV n
        ⟨j, hj.le, hjV⟩
    exact ⟨cluster_mem_endpointLimitSet hxJ hrad
      (fun n => ((mem_iInter.mp hxY n : (f c)^[n] x ∈ W)).2) hxCluster, hunit⟩
  have hsub : T ≤ᵐ[Specs.YeChenExp.Base.planeArea] L ∩ {x : ℂ | ‖μ x‖ = 1} := by
    filter_upwards [(ae_restrict_iff' hYm).mp hwithin] with x hx hxT
    exact hx hxT.1 hxT.1 hxT
  exact ⟨c, μ, hreg, t, ht, ht', hTpos.trans_le (measure_mono_ae hsub)⟩

/-- The return estimate follows if every nonempty closed forward-invariant
subset of the closed singular orbit contains zero. -/
theorem return_with_halfPlaneLift_of_postsingular_minimality
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (postsingular : ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
      ∀ S : Set ℂ, S.Nonempty → IsClosed S → MapsTo (f c) S S →
        S ⊆ closure (range (a c)) → (0 : ℂ) ∈ S) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_positive_area_accumulation compare
  intro c μ hreg
  obtain ⟨_, E, _, _, hEpos, hEnorm⟩ := hreg.1.2.2.2.1
  have hsub : E ≤ᵐ[Specs.YeChenExp.Base.planeArea] {x : ℂ | ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)} := by
    filter_upwards [hEnorm, ae_field_nonradial c hreg.1.1 μ hreg.1.2.2.2] with x hnorm hnon hx
    have hunit : ‖μ x‖ = 1 := by simpa [hx] using hnorm
    obtain ⟨hxJ, _, hescape, hradial, _⟩ := hnon hunit
    obtain ⟨S, hS, hclosed, hmap, hsubset, heq⟩ :=
      finite_limit_set_of_nonradial_orbit hreg.1.1 hxJ hescape hradial
    have hzero := postsingular c μ hreg S hS hclosed hmap hsubset
    rw [heq] at hzero
    exact ⟨hunit, hzero⟩
  exact hEpos.trans_le (measure_mono_ae hsub)

/-- Failure forces a nonempty closed forward-invariant subset of the
closed singular orbit which omits zero. -/
theorem postsingular_subset_omitting_zero_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ ∧
      ∃ S : Set ℂ, S.Nonempty ∧ IsClosed S ∧ MapsTo (f c) S S ∧
        S ⊆ closure (range (a c)) ∧ (0 : ℂ) ∉ S := by
  by_contra! h
  exact hfail (return_with_halfPlaneLift_of_postsingular_minimality compare h)

/-- The almost-everywhere accumulation clause gives positive area on the
support of the field and excludes failure of the return estimate. -/
theorem return_with_halfPlaneLift_of_accumulation
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (accumulation : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_positive_area_accumulation compare
  intro c μ hreg
  obtain ⟨_, S, _, _, hSpos, hSnorm⟩ := hreg.1.2.2.2.1
  let T := {x : ℂ | ‖μ x‖ = 1 ∧
    MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (f c)^[n] x)}
  have hsub : S ≤ᵐ[Specs.YeChenExp.Base.planeArea] T := by
    filter_upwards [hSnorm, (accumulation c μ hreg.1).1] with x hnorm hacc hx
    have hunit : ‖μ x‖ = 1 := by simpa [hx] using hnorm
    exact ⟨hunit, hacc hunit⟩
  exact hSpos.trans_le (measure_mono_ae hsub)

/-- The last inverse disk estimate also supplies the univalence needed to
treat the record itself by Koebe distortion. -/
theorem return_with_halfPlaneLift_of_last_inverse_radius
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (lastRadius : Specs.YeChenExp.MLastRadius.last_inverse_radius_bounds_type) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ ε _
  obtain ⟨s₁, L, C, hs₁, hL, hC, hradius⟩ := lastRadius c μ Γ hreg hΓ
  let η := min L C⁻¹
  have hη : 0 < η := lt_min hL (inv_pos.mpr hC)
  refine ⟨s₁, η / 8, hs₁, by positivity, ?_⟩
  intro p hp hrecord hr hrs _
  let r := (b c p).toReal
  obtain ⟨q, hq, hfirst, hqrecord, _, hqr, hbounds⟩ := hradius r hr hrs
  have hpr : ENNReal.ofReal r = b c p := ENNReal.ofReal_toReal (b_finite c hp.1).ne
  have hqp : q = p := by
    apply le_antisymm
    · by_contra! hpq
      exact (hfirst p hpq).ne hpr
    · by_contra! hqp
      have hprior : b c (p - 1) ≤ b c q := b_antitone c (by omega)
      have hqr' : b c q ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_toReal (b_finite c hq).ne]
        exact ENNReal.ofReal_le_ofReal hqr
      have hstrict : ENNReal.ofReal ‖a c p‖ < b c (p - 1) := hp.2
      rw [← hrecord] at hstrict
      exact (not_lt_of_ge (hprior.trans hqr')) hstrict
  subst q
  have ha : ‖a c p‖ ≤ 2 * (b c p).toReal := by rw [← hrecord]; linarith
  obtain ⟨_, _, hD, hδ, _⟩ := hbounds p hp.1 le_rfl ha
  apply record_univalent_of_inverseRadius hreg.1.1 hp.1 hη hrecord.symm
  · calc
      η * ‖D c p‖ ≤ C⁻¹ * ‖D c p‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hC.le)
      _ = 1 := inv_mul_cancel₀ hC.ne'
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))).trans hδ

/-- If the return conclusion fails, small records with derivative bounded away
from zero have arbitrarily small univalence disks relative to their moduli. -/
theorem bad_record_disks_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ κ : ℝ, 0 < s₁ → 0 < κ →
        ∃ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ 0 < (b c p).toReal ∧ (b c p).toReal < s₁ ∧
          ε ≤ ‖D c p‖ ∧ ¬ UnivalentOn (disk 0 (κ * (b c p).toReal)) ((f c)^[p]) := by
  by_contra! h
  exact hfail (return_with_halfPlaneLift_of_large_record_univalence compare h)

/-- Failure of Proposition 14.2 forces intervals of scales with arbitrarily
large endpoint ratios on which the first record has derivative bounded below.
A return supplied at a smaller comparable scale would give a univalence disk
for the earlier bad record, since its iterate factors through that record. -/
theorem large_record_derivatives_on_scale_intervals_of_no_return
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε θ : ℝ, 0 < ε ∧ 0 < θ ∧ θ ≤ 1 ∧
        ∀ s₁ M : ℝ, 0 < s₁ → 0 < M →
          ∃ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p ∧
            let r := (b c p).toReal
            0 < r ∧ r < s₁ ∧
            ∀ s : ℝ, r / M ≤ s → s ≤ θ * r →
              ∃ q : ℕ, 1 ≤ q ∧ (∀ n < q, ENNReal.ofReal s < b c n) ∧
                (b c q).toReal ≤ s ∧ ε ≤ ‖D c q‖ := by
  obtain ⟨c, μ, Γ, hreg, hΓ, _, _, hbad⟩ :=
    bad_record_disks_of_no_return_with_halfPlaneLift compare hfail
  obtain ⟨s₀, ε, L, C, hs₀, hε, hL, hC, hcompare⟩ := compare c μ Γ hreg hΓ
  let θ := (1 + C)⁻¹
  have hθ : 0 < θ := inv_pos.mpr (by linarith)
  have hθ₁ : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hCθ : C * θ < 1 := by
    rw [show C * θ = C / (1 + C) from (div_eq_mul_inv _ _).symm]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨c, μ, Γ, hreg, hΓ, ε, θ, hε, hθ, hθ₁, ?_⟩
  intro s₁ M hs₁ hM
  let κ := L * L / M
  have hκ : 0 < κ := div_pos (mul_pos hL hL) hM
  obtain ⟨p, hp, _, hr, hrs, _, hbadp⟩ := hbad (min s₁ s₀) κ (lt_min hs₁ hs₀) hκ
  let r := (b c p).toReal
  refine ⟨p, hp, hr, hrs.trans_le (min_le_left _ _), ?_⟩
  intro s hslow hshigh
  have hs : 0 < s := (div_pos hr hM).trans_le hslow
  have hs₀' : s < s₀ := calc
    s ≤ θ * r := hshigh
    _ ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₁ hr.le
    _ < s₀ := hrs.trans_le (min_le_right _ _)
  obtain ⟨q, hq, hfirst, _, hqlo, hqhi, hsmall⟩ := hcompare s hs hs₀'
  let ρ := (b c q).toReal
  refine ⟨q, hq, hfirst, hqhi, le_of_not_gt ?_⟩
  intro hD
  obtain ⟨j, d, hd, _, _, δ, _, _, _, _, _, _, g, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, ha, _, _, hu, _⟩ := hsmall hD
  have had : ‖a c d‖ < r := calc
    ‖a c d‖ ≤ C * ρ := ha
    _ ≤ C * (θ * r) := mul_le_mul_of_nonneg_left (hqhi.trans hshigh) hC.le
    _ = (C * θ) * r := (mul_assoc _ _ _).symm
    _ < r := by simpa only [one_mul] using mul_lt_mul_of_pos_right hCθ hr
  have hpd : p ≤ d := by
    by_contra! hdp
    have hb : b c p ≤ ENNReal.ofReal ‖a c d‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hd, hdp.le⟩)
    exact (not_lt_of_ge ((ENNReal.toReal_le_toReal (b_finite c hp.1).ne
      ENNReal.ofReal_ne_top).mpr hb)) (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using had)
  have hsub : disk (0 : ℂ) (κ * r) ⊆ disk 0 (L * ρ) := by
    apply ball_subset_ball
    calc
      κ * r = L * (L * (r / M)) := by dsimp [κ]; ring
      _ ≤ L * (L * s) := by gcongr
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left hqlo hL.le
  apply hbadp
  refine ⟨⟨isOpen_ball, fun w _ => (hasDerivAt_iterate c p w).differentiableAt⟩, ?_⟩
  intro x hx y hy hxy
  apply hu.2 (hsub hx) (hsub hy)
  change (f c)^[d] x = (f c)^[d] y
  rw [← Nat.sub_add_cancel hpd, iterate_add_apply, iterate_add_apply, hxy]

/-- A sum of derivative norms along the initial orbit controls the size of a
disk on which all the corresponding iterates stay close to their marks. -/
private theorem univalent_iterate_of_derivative_sum {c : ℂ} {p : ℕ} {R : ℝ}
    (hc : c ≠ 0) (hR : 0 < R)
    (hSum : R * (∑ j ∈ Finset.range p, ‖D c j‖) ≤ 1 / 16) :
    UnivalentOn (disk 0 R) ((f c)^[p]) := by
  have hexp (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  apply univalent_iterate_of_normalized_bound hc hR
  intro j hj hjp z hz
  let u (i : ℕ) := (f c)^[i] z - a c i
  have hstep (i : ℕ) : u (i + 1) = a c (i + 1) * (Complex.exp (u i) - 1) := by
    have hiter (w : ℂ) : (f c)^[i + 1] w = f c ((f c)^[i] w) :=
      iterate_succ_apply' _ _ _
    have ha : a c (i + 1) = f c (a c i) := hiter 0
    dsimp only [u]
    rw [hiter, ha]
    change c * Complex.exp ((f c)^[i] z) - c * Complex.exp (a c i) =
      c * Complex.exp (a c i) * (Complex.exp ((f c)^[i] z - a c i) - 1)
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  have hdist (n : ℕ) :
      ‖u n‖ ≤ ‖z‖ * ‖D c n‖ * Real.exp (∑ i ∈ Finset.range n, ‖u i‖) := by
    induction n with
    | zero => simp [u, a, D]
    | succ n ih =>
      rw [hstep n, norm_mul, record_derivative_norm (Nat.succ_pos n),
        Nat.succ_sub_one, Finset.sum_range_succ, Real.exp_add]
      calc
        ‖a c (n + 1)‖ * ‖Complex.exp (u n) - 1‖ ≤
            ‖a c (n + 1)‖ * (‖u n‖ * Real.exp ‖u n‖) :=
          mul_le_mul_of_nonneg_left (hexp _) (norm_nonneg _)
        _ ≤ ‖a c (n + 1)‖ *
            ((‖z‖ * ‖D c n‖ * Real.exp (∑ i ∈ Finset.range n, ‖u i‖)) *
              Real.exp ‖u n‖) := by gcongr
        _ = _ := by ring
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
  have hpartial (n : ℕ) (hn : n ≤ p) :
      R * (∑ i ∈ Finset.range n, ‖D c i‖) ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left ?_ hR.le).trans hSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun i _ _ => norm_nonneg _
  have hsmall (n : ℕ) (hn : n ≤ p) : ‖u n‖ ≤ 2 * R * ‖D c n‖ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have huSum : (∑ i ∈ Finset.range n, ‖u i‖) ≤ 1 / 8 := by
        calc
          (∑ i ∈ Finset.range n, ‖u i‖) ≤ ∑ i ∈ Finset.range n, 2 * R * ‖D c i‖ :=
            Finset.sum_le_sum fun i hi =>
              ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hn)
          _ = 2 * (R * (∑ i ∈ Finset.range n, ‖D c i‖)) := by rw [← Finset.mul_sum]; ring
          _ ≤ 1 / 8 := by linarith [hpartial n hn]
      have hExp : Real.exp (∑ i ∈ Finset.range n, ‖u i‖) ≤ 2 :=
        (Real.exp_le_exp.mpr huSum).trans
          ((Real.exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1 : ℝ) / 8)
            (by norm_num)).trans (by norm_num))
      calc
        ‖u n‖ ≤ ‖z‖ * ‖D c n‖ * Real.exp (∑ i ∈ Finset.range n, ‖u i‖) := hdist n
        _ ≤ R * ‖D c n‖ * 2 := by gcongr
        _ = 2 * R * ‖D c n‖ := by ring
  have hprev : ‖u (j - 1)‖ ≤ 1 / 8 := by
    have hterm : ‖D c (j - 1)‖ ≤ ∑ i ∈ Finset.range p, ‖D c i‖ :=
      Finset.single_le_sum (f := fun i => ‖D c i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    calc
      ‖u (j - 1)‖ ≤ 2 * R * ‖D c (j - 1)‖ := hsmall _ (by omega)
      _ ≤ 2 * R * (∑ i ∈ Finset.range p, ‖D c i‖) := by gcongr
      _ ≤ 1 / 8 := by linarith
  have ha : a c j ≠ 0 := iterate_ne_zero hc hj 0
  have hquot : (f c)^[j] z / a c j - 1 = Complex.exp (u (j - 1)) - 1 := by
    have h := hstep (j - 1)
    rw [Nat.sub_add_cancel hj] at h
    change (f c)^[j] z - a c j = _ at h
    calc
      (f c)^[j] z / a c j - 1 = ((f c)^[j] z - a c j) / a c j := by
        rw [sub_div, div_self ha]
      _ = Complex.exp (u (j - 1)) - 1 := (div_eq_iff ha).mpr (h.trans (mul_comm _ _))
  rw [hquot]
  exact (Complex.norm_exp_sub_one_le (hprev.trans (by norm_num))).trans_lt (by linarith)

/-- A uniform bound on the normalized derivative sums at large-derivative
records is sufficient to obtain the controlled returns. -/
theorem return_with_halfPlaneLift_of_bounded_derivative_sums
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (bound : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ B : ℝ, 0 < s₁ ∧ 0 < B ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal < s₁ → ε ≤ ‖D c p‖ →
          (b c p).toReal * (∑ j ∈ Finset.range p, ‖D c j‖) ≤ B) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, B, hs₁, hB, hbound⟩ := bound c μ Γ hreg hΓ ε hε
  let κ := (16 * B)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by positivity)
  refine ⟨s₁, κ, hs₁, hκ, fun p hp _ hr hrs hD => ?_⟩
  apply univalent_iterate_of_derivative_sum hreg.1.1 (mul_pos hκ hr)
  calc
    κ * (b c p).toReal * (∑ j ∈ Finset.range p, ‖D c j‖) =
        κ * ((b c p).toReal * (∑ j ∈ Finset.range p, ‖D c j‖)) := mul_assoc _ _ _
    _ ≤ κ * B := mul_le_mul_of_nonneg_left (hbound p hp hrs hD) hκ.le
    _ = 1 / 16 := by dsimp [κ]; field_simp

private theorem next_orbit_dist_le {c : ℂ} {m n : ℕ}
    (h : dist (a c m) (a c n) ≤ 1) :
    dist (a c (m + 1)) (a c (n + 1)) ≤
      2 * dist (a c m) (a c n) * ‖a c (n + 1)‖ := by
  let w := a c m - a c n
  have hw : ‖w‖ ≤ 1 := by simpa only [w, dist_eq_norm] using h
  have hexp : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := calc
    ‖Complex.exp w - 1‖ = ‖(Complex.exp w - 1 - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖w‖ ^ 2 + ‖w‖ := add_le_add_left (Complex.norm_exp_sub_one_sub_id_le hw) _
    _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
  have hfactor : a c (m + 1) - a c (n + 1) =
      (Complex.exp w - 1) * a c (n + 1) := by
    have hstep (j : ℕ) : a c (j + 1) = f c (a c j) := iterate_succ_apply' (f c) j 0
    have hshift : a c m = w + a c n := by rw [show w = a c m - a c n from rfl, sub_add_cancel]
    rw [hstep m, hstep n]
    change c * Complex.exp (a c m) - c * Complex.exp (a c n) =
      (Complex.exp w - 1) * (c * Complex.exp (a c n))
    conv_lhs => rw [hshift, Complex.exp_add]
    ring
  simpa only [dist_eq_norm, hfactor, norm_mul] using
    mul_le_mul_of_nonneg_right hexp (norm_nonneg (a c (n + 1)))

/-- A multiplicative gap from the preceding record and an upper derivative
bound give a disk of univalence at the current record scale. -/
theorem record_univalent_of_modulus_gap {c : ℂ} {p : ℕ} {r γ M : ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hr : 0 < r) (hγ : 0 < γ) (hM : 0 < M)
    (ha : ‖a c p‖ = r) (hD : ‖D c p‖ ≤ M)
    (hgap : (1 + γ) * r ≤ (b c (p - 1)).toReal) :
    UnivalentOn (disk 0 ((min 1 (γ / 2) / M / 8) * r)) ((f c)^[p]) := by
  let η := min 1 (γ / 2) / M
  have hη : 0 < η := div_pos (lt_min zero_lt_one (by positivity)) hM
  have hηD : η * ‖D c p‖ ≤ min 1 (γ / 2) := calc
    η * ‖D c p‖ ≤ η * M := mul_le_mul_of_nonneg_left hD hη.le
    _ = min 1 (γ / 2) := div_mul_cancel₀ _ hM.ne'
  apply record_univalent_of_orbit_separation hc hp hη ha
    (hηD.trans (min_le_left _ _))
  intro j hj
  by_contra! hdist
  have hjp : j + 1 ≤ p - 1 := by omega
  have hb : (b c (p - 1)).toReal ≤ ‖a c (j + 1)‖ := by
    have hb' : b c (p - 1) ≤ ENNReal.ofReal ‖a c (j + 1)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hjp⟩)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      (ENNReal.toReal_le_toReal (b_finite c (by omega : 0 < p - 1)).ne ENNReal.ofReal_ne_top).mpr hb'
  have hnext := next_orbit_dist_le (hdist.le.trans (hηD.trans (min_le_left _ _)))
  rw [Nat.sub_add_cancel hp, ha] at hnext
  have hu : dist (a c (j + 1)) (a c p) < γ * r := by
    calc
      dist (a c (j + 1)) (a c p) ≤ 2 * dist (a c j) (a c (p - 1)) * r := hnext
      _ < 2 * (γ / 2) * r := by
        gcongr
        exact hdist.trans_le (hηD.trans (min_le_right _ _))
      _ = γ * r := by ring
  have hl := norm_sub_norm_le (a c (j + 1)) (a c p)
  rw [← dist_eq_norm, ha] at hl
  linarith [hgap.trans hb]

/-- A bounded-derivative record with a definite drop in modulus supplies
univalence for every earlier iterate. Such records suffice if their scales
have bounded multiplicative gaps. -/
theorem return_with_halfPlaneLift_of_separated_record_scales
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (records : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∃ s₁ L γ M : ℝ, 0 < s₁ ∧ 0 < L ∧ 0 < γ ∧ 0 < M ∧
        ∀ s : ℝ, 0 < s → s < s₁ →
          ∃ q : ℕ, Specs.YeChenExp.MRegime.StrictRecord c q ∧
            (b c q).toReal = ‖a c q‖ ∧ L * s ≤ ‖a c q‖ ∧ ‖a c q‖ ≤ s ∧
            (1 + γ) * ‖a c q‖ ≤ (b c (q - 1)).toReal ∧ ‖D c q‖ ≤ M) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ _ _
  obtain ⟨s₁, L, γ, M, hs₁, hL, hγ, hM, hrecord⟩ := records c μ Γ hreg hΓ
  let κ := (min 1 (γ / 2) / M / 8) * L / 2
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  refine ⟨s₁, κ, hs₁, hκ, ?_⟩
  intro p hp _ hr hrs _
  let r := (b c p).toReal
  have hrs' : r / 2 < s₁ := by linarith
  obtain ⟨q, hq, hqr, hlow, hhigh, hgap, hD⟩ := hrecord (r / 2) (by positivity) hrs'
  have hqpos : 0 < ‖a c q‖ := (mul_pos hL (half_pos hr)).trans_le hlow
  have hpq : p ≤ q := by
    by_contra! hqp
    have hb := (ENNReal.toReal_le_toReal (b_finite c hp.1).ne (b_finite c hq.1).ne).mpr
      (b_antitone c hqp.le)
    rw [hqr] at hb
    have hle : r ≤ ‖a c q‖ := hb
    linarith
  have huni := record_univalent_of_modulus_gap hreg.1.1 hq.1 hqpos hγ hM rfl hD hgap
  have hsub : disk (0 : ℂ) (κ * r) ⊆ disk 0 ((min 1 (γ / 2) / M / 8) * ‖a c q‖) := by
    apply ball_subset_ball
    calc
      κ * r = (min 1 (γ / 2) / M / 8) * (L * (r / 2)) := by dsimp [κ]; ring
      _ ≤ _ := by gcongr
  refine ⟨⟨isOpen_ball, fun w _ => (hasDerivAt_iterate c p w).differentiableAt⟩, ?_⟩
  intro x hx y hy hxy
  apply huni.2 (hsub hx) (hsub hy)
  rw [← Nat.sub_add_cancel hpq, iterate_add_apply, iterate_add_apply, hxy]

/-- Failure of the return conclusion forces strict records at which either the
derivative is large or an earlier singular image is close to the last mark. -/
theorem close_visits_or_large_derivatives_of_no_return_with_halfPlaneLift
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hfail : ¬ Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    ∃ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ ∧ Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s₁ η : ℝ, 0 < s₁ → 0 < η →
        ∃ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p ∧
          (b c p).toReal = ‖a c p‖ ∧ 0 < (b c p).toReal ∧ (b c p).toReal < s₁ ∧
          ε ≤ ‖D c p‖ ∧ (1 < η * ‖D c p‖ ∨
            ∃ j < p - 1, dist (a c j) (a c (p - 1)) < η * ‖D c p‖ ∧
              dist (a c (j + 1)) (a c p) < 2 * (η * ‖D c p‖) * (b c p).toReal) := by
  obtain ⟨c, μ, Γ, hreg, hΓ, ε, hε, hbad⟩ :=
    bad_record_disks_of_no_return_with_halfPlaneLift compare hfail
  refine ⟨c, μ, Γ, hreg, hΓ, ε, hε, ?_⟩
  intro s₁ η hs₁ hη
  obtain ⟨p, hp, ha, hr, hrs, hD, hfail⟩ := hbad s₁ (η / 8) hs₁ (by positivity)
  refine ⟨p, hp, ha, hr, hrs, hD, ?_⟩
  by_cases hle : η * ‖D c p‖ ≤ 1
  · right
    have hnear : ∃ j < p - 1, dist (a c j) (a c (p - 1)) < η * ‖D c p‖ := by
      by_contra! h
      exact hfail (record_univalent_of_orbit_separation hreg.1.1 hp.1 hη ha.symm hle h)
    obtain ⟨j, hj, hjdist⟩ := hnear
    have hnext := next_orbit_dist_le (hjdist.le.trans hle)
    rw [Nat.sub_add_cancel hp.1, ← ha] at hnext
    exact ⟨j, hj, hjdist, hnext.trans_lt
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hjdist (by norm_num)) hr)⟩
  · exact Or.inl (lt_of_not_ge hle)

/-- If the record derivatives tend to zero, visit comparison yields the
controlled return at every sufficiently small scale. -/
theorem return_with_halfPlaneLift_of_small_derivatives
    (compare : Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type)
    (hsmall : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      Specs.YeChenExp.MRegime.MRegime c μ → Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ →
      ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, 0 < s₁ ∧
        ∀ p : ℕ, Specs.YeChenExp.MRegime.StrictRecord c p →
          (b c p).toReal < s₁ → ‖D c p‖ < ε) :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type := by
  apply return_with_halfPlaneLift_of_large_record_univalence compare
  intro c μ Γ hreg hΓ ε hε
  obtain ⟨s₁, hs₁, hbound⟩ := hsmall c μ Γ hreg hΓ ε hε
  exact ⟨s₁, 1, hs₁, zero_lt_one, fun p hp _ _ hrs hpε =>
    ((hbound p hp hrs).not_ge hpε).elim⟩

end YeChenExp

theorem _root_.«YeChenExp».«return_with_halfPlaneLift» : _root_.«Specs».«YeChenExp».«M142».«return_with_halfPlaneLift_type» :=
  @_root_.«YeChenExp».«return_with_halfPlaneLift_conditional» (@_root_.«YeChenExp».«compare_obstructed_visits»)

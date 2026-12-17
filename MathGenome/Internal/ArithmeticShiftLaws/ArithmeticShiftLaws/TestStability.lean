import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TestStability
import Mathlib.Topology.ContinuousMap.CompactlySupported

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PolyStability
open scoped InnerProductSpace

namespace ArithmeticShiftLaws.TestStability

open CoreSpec PrimePartsSpec BalancedColour.Specs BinExperimentSpec MaxDetScaleSpec
  NormalizeDataSpec WideAnnulusSpec PolyStabilitySpec TestStabilitySpec

private theorem norm_exp_mul (s : ℝ) (z : ℂ) :
    ‖(Real.exp s : ℂ) * z‖ = Real.exp s * ‖z‖ := by
  simp

private theorem relative_norm_bounds {x w : ℂ} (h : ‖w - x‖ ≤ ‖x‖ / 2) :
    ‖x‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖x‖ := by
  have hx := norm_add_le w (x - w)
  have hw := norm_add_le x (w - x)
  rw [show w + (x - w) = x by abel, norm_sub_rev x w] at hx
  rw [show x + (w - x) = w by abel] at hw
  constructor
  · linarith
  · linarith [norm_nonneg x]

private theorem test_modulus (φ : ℂ → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ R : ℝ), 0 < δ ∧ 0 < R ∧
      (∀ x z : ℂ, ‖z - x‖ < δ → ‖φ z - φ x‖ ≤ ε) ∧
      (∀ x : ℂ, R < ‖x‖ → φ x = 0) := by
  have hu := hφ.uniformContinuous_of_tendsto_cocompact hc.is_zero_at_infty
  obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨R, hR, hsupport⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨δ, R, hδ, hR, ?_, ?_⟩
  · intro x z hxz
    simpa only [dist_eq_norm] using
      (huδ (by simpa only [dist_eq_norm] using hxz : dist z x < δ)).le
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hm => hx.not_ge (hsupport x hm))

private theorem bounded_slope {φ : ℂ → ℂ} {ε δ R θ s : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (hθ : θ ≤ 1 / 2) (hδθ : 24 * R * θ ≤ δ)
    (hclose : ∀ x z : ℂ, ‖z - x‖ < δ → ‖φ z - φ x‖ ≤ ε)
    (hzero : ∀ x : ℂ, R < ‖x‖ → φ x = 0)
    {x w : ℂ} (hw : ‖w - x‖ ≤ θ * ‖x‖) (hs : |Real.exp s - 1| < θ) :
    ‖φ ((Real.exp s : ℂ) * w) - φ x‖ ≤ ε := by
  let z := (Real.exp s : ℂ) * w
  change ‖φ z - φ x‖ ≤ ε
  have he := abs_lt.mp (hs.trans_le hθ)
  have he₁ : 1 / 2 ≤ Real.exp s := by linarith [he.1]
  have he₂ : Real.exp s ≤ 2 := by linarith [he.2]
  have hhalf : ‖w - x‖ ≤ ‖x‖ / 2 := by
    calc
      ‖w - x‖ ≤ θ * ‖x‖ := hw
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg x)
      _ = ‖x‖ / 2 := by ring
  have hbound : ‖x‖ / 4 ≤ ‖z‖ := by
    rw [norm_exp_mul]
    nlinarith [mul_le_mul he₁ (relative_norm_bounds hhalf).1 (by positivity)
      (Real.exp_pos s).le]
  by_cases hlarge : R < ‖x‖ ∧ R < ‖z‖
  · simp [hzero x hlarge.1, hzero z hlarge.2, hε.le]
  have hx : ‖x‖ ≤ 4 * R := by
    push Not at hlarge
    by_cases hx : R < ‖x‖
    · linarith [hlarge hx]
    · linarith [le_of_not_gt hx]
  have hdist : ‖z - x‖ ≤ 3 * θ * ‖x‖ := by
    calc
      ‖z - x‖ =
          ‖(Real.exp s : ℂ) * (w - x) + ((Real.exp s : ℂ) - 1) * x‖ := by
        congr 1
        dsimp [z]
        ring
      _ ≤ ‖(Real.exp s : ℂ) * (w - x)‖ + ‖((Real.exp s : ℂ) - 1) * x‖ :=
        norm_add_le _ _
      _ = Real.exp s * ‖w - x‖ + |Real.exp s - 1| * ‖x‖ := by
        rw [norm_exp_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (θ * ‖x‖) + θ * ‖x‖ := by
        exact add_le_add (mul_le_mul he₂ hw (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))
      _ = 3 * θ * ‖x‖ := by ring
  have hθpos : 0 < θ := (abs_nonneg _).trans_lt hs
  apply hclose
  calc
    ‖z - x‖ ≤ 3 * θ * ‖x‖ := hdist
    _ ≤ 3 * θ * (4 * R) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ < δ := by nlinarith [mul_pos hR hθpos]

private theorem large_slope {φ : ℂ → ℂ} {ε δ R a s : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hR : 0 < R) (ha : 0 ≤ a)
    (hsmall : 4 / δ < Real.exp a) (hbig : 2 * R < Real.exp a)
    (hclose : ∀ x z : ℂ, ‖z - x‖ < δ → ‖φ z - φ x‖ ≤ ε)
    (hzero : ∀ x : ℂ, R < ‖x‖ → φ x = 0)
    {x w : ℂ} (hw : ‖w - x‖ ≤ ‖x‖ / 2) (hs : |s| ≤ a)
    (hout : ¬ (Real.exp (-(2 * a)) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (2 * a))) :
    ‖φ ((Real.exp s : ℂ) * w) - φ x‖ ≤ ε := by
  let z := (Real.exp s : ℂ) * w
  change ‖φ z - φ x‖ ≤ ε
  obtain ⟨hwl, hwu⟩ := relative_norm_bounds hw
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  by_cases hlo : ‖x‖ < Real.exp (-(2 * a))
  · have hex : 2 * Real.exp (-a) < δ / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hh := (div_lt_iff₀ hδ).mp hsmall
      nlinarith only [hh]
    have hx : ‖x‖ < δ / 2 := by
      calc
        ‖x‖ < Real.exp (-(2 * a)) := hlo
        _ ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 * Real.exp (-a) := by linarith [Real.exp_pos (-a)]
        _ < δ / 2 := hex
    have hz : ‖z‖ < δ / 2 := by
      calc
        ‖z‖ = Real.exp s * ‖w‖ := norm_exp_mul _ _
        _ ≤ Real.exp a * (2 * Real.exp (-(2 * a))) :=
          mul_le_mul (Real.exp_le_exp.mpr hsu) (hwu.trans (by linarith))
            (norm_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-a) := by
          rw [← mul_left_comm, ← Real.exp_add, show a + -(2 * a) = -a by ring]
        _ < δ / 2 := hex
    apply hclose
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · have hhi : Real.exp (2 * a) < ‖x‖ := by
      by_contra! h
      exact hout ⟨le_of_not_gt hlo, h⟩
    have hx : R < ‖x‖ := by
      calc
        R ≤ 2 * R := by linarith
        _ < Real.exp a := hbig
        _ ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith)
        _ < ‖x‖ := hhi
    have hz : R < ‖z‖ := by
      calc
        R < Real.exp a / 2 := by linarith
        _ = Real.exp (-a) * (Real.exp (2 * a) / 2) := by
          rw [← mul_div_assoc, ← Real.exp_add, show -a + 2 * a = a by ring]
        _ ≤ Real.exp s * ‖w‖ :=
          mul_le_mul (Real.exp_le_exp.mpr hsl) (by linarith)
            (by positivity) (Real.exp_pos _).le
        _ = ‖z‖ := (norm_exp_mul _ _).symm
    simp [hzero x hx, hzero z hz, hε.le]

/-- A common radius works in the bounded-slope range and outside the growing annulus
in the large-slope range. The two complex numbers have the original exponential factor
in common, and the real number (s) accounts for its change. -/
private theorem uniform_test_control (φ : ℂ → ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {ε ρ γ Cgrow : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hCg : 0 < Cgrow) :
    ∃ C κ : ℝ, Cgrow ≤ C ∧ 0 < κ ∧ κ ≤ ρ / 2 ∧
      ∀ (L s : ℝ) (x w : ℂ), 0 ≤ L → |s| ≤ L * κ →
        ‖w - x‖ ≤ (κ / ρ) * ‖x‖ →
        (C < L → ¬ (Real.exp (-γ * L) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (γ * L))) →
        ‖φ ((Real.exp s : ℂ) * w) - φ x‖ ≤ ε := by
  obtain ⟨δ, R, hδ, hR, hclose, hzero⟩ := test_modulus φ hφ hc hε
  let C := max Cgrow (2 * max (4 / δ) (2 * R) / γ)
  have hCC : Cgrow ≤ C := le_max_left _ _
  have hC : 0 < C := hCg.trans_le hCC
  let θ := min (1 / 2) (δ / (24 * R))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθδ : 24 * R * θ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 24 * R)).mp (min_le_right _ _)
  obtain ⟨τ, hτ, hτs⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt θ hθ
  let κ := min (ρ * θ) (min (γ / 2) (τ / (2 * C)))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkθ : κ / ρ ≤ θ := by
    exact (div_le_iff₀ hρ).mpr ((min_le_left _ _).trans_eq (mul_comm _ _))
  refine ⟨C, κ, hCC, hκ, ?_, ?_⟩
  · calc
      κ ≤ (1 / 2) * ρ := (div_le_iff₀ hρ).mp (hkθ.trans hθhalf)
      _ = ρ / 2 := by ring
  intro L s x w hL hs hw hann
  have hwθ := hw.trans (mul_le_mul_of_nonneg_right hkθ (norm_nonneg x))
  by_cases hlarge : C < L
  · let a := γ * L / 2
    have ha : 0 ≤ a := by positivity
    have ha' : max (4 / δ) (2 * R) < a := by
      have ht : 2 * max (4 / δ) (2 * R) / γ < L := (le_max_right _ _).trans_lt hlarge
      have hmul := (div_lt_iff₀ hγ).mp ht
      dsimp [a]
      linarith
    have hexp : max (4 / δ) (2 * R) < Real.exp a :=
      ha'.trans_le (by linarith [Real.add_one_le_exp a])
    have hsa : |s| ≤ a := by
      calc
        |s| ≤ L * κ := hs
        _ ≤ L * (γ / 2) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hL
        _ = a := by dsimp [a]; ring
    have heq : 2 * a = γ * L := by dsimp [a]; ring
    apply large_slope hε hδ hR ha ((le_max_left _ _).trans_lt hexp)
      ((le_max_right _ _).trans_lt hexp) hclose hzero
      (hwθ.trans (calc
        θ * ‖x‖ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hθhalf (norm_nonneg x)
        _ = ‖x‖ / 2 := by ring)) hsa
    simpa only [heq, neg_mul] using hann hlarge
  · have ht : C * (τ / (2 * C)) = τ / 2 := by field_simp
    have hsτ : |s| < τ := by
      calc
        |s| ≤ L * κ := hs
        _ ≤ C * (τ / (2 * C)) :=
          mul_le_mul (le_of_not_gt hlarge) ((min_le_right _ _).trans (min_le_right _ _))
            hκ.le hC.le
        _ = τ / 2 := ht
        _ < τ := by linarith
    have hsexp : |Real.exp s - 1| < θ := by
      simpa only [Real.dist_eq, Real.exp_zero] using
        hτs (show dist s 0 < τ by simpa [Real.dist_eq] using hsτ)
    exact bounded_slope hε hR hθhalf hθδ hclose hzero hwθ hsexp

private theorem card_after_exclusions (N : ℕ) (ε : ℝ) (b₁ b₂ b₃ : Finset ℕ)
    (h₁ : (b₁.card : ℝ) ≤ ε * N) (h₂ : (b₂.card : ℝ) ≤ ε * N)
    (h₃ : (b₃.card : ℝ) ≤ ε * N) :
    (1 - 3 * ε) * (N : ℝ) ≤ (((Finset.Icc 1 N) \ (b₁ ∪ b₂ ∪ b₃)).card : ℝ) := by
  have htotal : ((Finset.Icc 1 N).card : ℝ) ≤
      ((((Finset.Icc 1 N) \ (b₁ ∪ b₂ ∪ b₃)).card : ℝ) + ((b₁ ∪ b₂ ∪ b₃).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := Finset.Icc 1 N)
      (t := b₁ ∪ b₂ ∪ b₃)
  have hu₁ : ((b₁ ∪ b₂).card : ℝ) ≤ (b₁.card : ℝ) + b₂.card := by
    exact_mod_cast Finset.card_union_le b₁ b₂
  have hu₂ : ((b₁ ∪ b₂ ∪ b₃).card : ℝ) ≤ ((b₁ ∪ b₂).card : ℝ) + b₃.card := by
    exact_mod_cast Finset.card_union_le (b₁ ∪ b₂) b₃
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at htotal
  linarith

/-- Apply the relative polynomial bound and the growing-annulus bound to one common
normalization. The conclusion uses the original values on the surviving prefix. -/
theorem testStability_conditional (polyStability : polyStabilityStatement) :
    testStabilityStatement := by
  classical
  intro m D ε hε hεsmall φ hφ hc
  obtain ⟨y, α, β, ηmin, M, V, ρ, N₀, window, Cfixed, Cgrow, hα, hαβ, hβ, hηmin,
    hM, hV, hρ, hN₀, hwindow, _, hCg, hrows⟩ := polyStability m D ε hε hεsmall
  let γ := ηmin / 4
  have hγ : 0 < γ := by positivity
  obtain ⟨C, κ, hCC, hκ, hκρ, hcontrol⟩ := uniform_test_control φ hφ hc hε hρ hγ hCg
  refine ⟨y, α, β, ηmin, M, V, ρ, κ, N₀, window, hα, hαβ, hβ, hηmin, hM, hV,
    hρ, hκ, hκρ, hN₀, hwindow, ?_⟩
  intro N hN A hA
  obtain ⟨hadd, _, hchanged, data, J, hJ, hrange, hinverse, hdim, hsplit, htest⟩ :=
    hrows N hN A hA
  refine ⟨hadd, hchanged, data, J, hJ, hrange, hinverse, hdim, hsplit, ?_⟩
  intro t p hp
  obtain ⟨direction, q, hdirection, hqdegree, hqeval, hbaseline, bad, _, hbad,
    hrelative, hannuli⟩ := htest t p hp
  refine ⟨direction, q, hdirection, hqdegree, hqeval, ?_⟩
  let r := primePart data.exceptions
  let Y := fun n => matrixMul data.B
    (primeContribution (primePool N α data.exceptions) data.coordinates.labels n)
  let interval := Finset.Icc 1 N
  let changed := interval.filter (fun n => replaceLargePowers y A n ≠ A n)
  let x := fun n => expPolyValue direction (q (r n)) (Y n)
  let inAnnulus := fun n => Real.exp (-γ * ‖direction‖) ≤ ‖x n‖ ∧
    ‖x n‖ ≤ Real.exp (γ * ‖direction‖)
  let annulus := if C < ‖direction‖ then interval.filter inAnnulus else ∅
  have hNpos : 0 < N := by omega
  have hdim_zero (hd : data.d = 0) (u : Row data.d) : u = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    have hi := i.isLt
    omega
  have hannCard : (annulus.card : ℝ) ≤ ε * N := by
    by_cases hlarge : C < ‖direction‖
    · have hd : 0 < data.d := by
        by_contra! h
        have hz := hdim_zero (by omega) direction
        have hC : 0 < C := hCg.trans_le hCC
        simp [hz] at hlarge
        linarith
      have hann := (hannuli hd).2 (hCC.trans_lt hlarge) γ hγ (le_refl _)
      have hprop : (annulus.card : ℝ) / N =
          proportion N r Y q direction (Real.exp (-γ * ‖direction‖))
            (Real.exp (γ * ‖direction‖)) := by
        simp only [annulus, ite_eq_left hlarge, inAnnulus, x, expPolyValue, norm_exp_mul,
          proportion, interval]
      rw [← hprop] at hann
      exact ((div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mp hann).le
    · have hnonneg : 0 ≤ ε * (N : ℝ) := by positivity
      simpa [annulus, hlarge] using hnonneg
  let good := interval \ (changed ∪ bad ∪ annulus)
  refine ⟨good, Finset.sdiff_subset, card_after_exclusions N ε changed bad annulus
    hchanged hbad.le hannCard, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnPrefix, hnExcluded⟩ := Finset.mem_sdiff.mp hn
    have hunchanged : replaceLargePowers y A n = A n := by
      by_contra h
      exact hnExcluded (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hnPrefix, h⟩)))
    have hxOrig : x n = expPolyValue t p (A n) := by
      rw [← hunchanged]
      exact (hbaseline n hnPrefix).symm
    refine ⟨hunchanged, hxOrig, ?_⟩
    intro u hu
    have hnBad : n ∈ interval \ bad :=
      Finset.mem_sdiff.mpr ⟨hnPrefix, fun h => hnExcluded
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
    let s := ⟪direction, u⟫_ℝ
    let w := (Real.exp ⟪direction, Y n⟫_ℝ : ℂ) * evaluate (q (r n)) (Y n + u)
    have hs : |s| ≤ ‖direction‖ * κ :=
      (abs_real_inner_le_norm direction u).trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    have hw : ‖w - x n‖ ≤ (κ / ρ) * ‖x n‖ := by
      have hrel := hrelative n hnBad u (hu.trans (by linarith))
      dsimp only [w, x, expPolyValue]
      rw [← mul_sub, norm_exp_mul, norm_exp_mul]
      calc
        _ ≤ Real.exp ⟪direction, Y n⟫_ℝ * ((‖u‖ / ρ) * ‖evaluate (q (r n)) (Y n)‖) :=
          mul_le_mul_of_nonneg_left hrel (Real.exp_pos _).le
        _ ≤ Real.exp ⟪direction, Y n⟫_ℝ * ((κ / ρ) * ‖evaluate (q (r n)) (Y n)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu hρ.le) (norm_nonneg _))
            (Real.exp_pos _).le
        _ = _ := by ring
    have hout (hlarge : C < ‖direction‖) : ¬ inAnnulus n := by
      intro h
      exact hnExcluded (Finset.mem_union_right _
        (by simpa only [annulus, ite_eq_left hlarge] using Finset.mem_filter.mpr ⟨hnPrefix, h⟩))
    have hshift : expPolyValue direction (q (r n)) (Y n + u) =
        (Real.exp s : ℂ) * w := by
      simp only [expPolyValue, inner_add_right, Real.exp_add, Complex.ofReal_mul, w, s]
      ring
    rw [hshift, ← hxOrig]
    exact hcontrol ‖direction‖ s (x n) w (norm_nonneg _) hs hw hout
  · intro n u h
    rcases h with hq | hd
    · simp [hq, expPolyValue, evaluate]
    · rw [hdim_zero hd u, add_zero]

end ArithmeticShiftLaws.TestStability

theorem _root_.«ArithmeticShiftLaws».«TestStability».«testStability» : _root_.«ArithmeticShiftLaws».«TestStabilitySpec».«testStabilityStatement» :=
  @_root_.«ArithmeticShiftLaws».«TestStability».«testStability_conditional» (@_root_.«ArithmeticShiftLaws».«PolyStability».«polyStability»)

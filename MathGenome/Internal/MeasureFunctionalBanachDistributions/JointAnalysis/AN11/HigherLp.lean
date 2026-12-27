import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherLp
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SobolevFirstWhole
import MathGenome.Internal.FourierSobolev.P102.Sobolev.GagliardoNirenberg

noncomputable section
open P102.U4 MeasureTheory TopologicalSpace Filter
open scoped NNReal ENNReal
namespace JointAnalysis.AN11.Higher
open P102.Sobolev.GagliardoNirenberg

variable {d k : ℕ} {𝕜 : Type} [RCLike 𝕜]
local notation "W" => P102.U4.Sobolev
local notation "U" => (⊤ : Opens (Space d))

private lemma lower {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] : 1 ≤ (p : ℝ) := by
  exact_mod_cast (show 1 ≤ p from by exact_mod_cast (Fact.out : 1 ≤ (p : ℝ≥0∞)))

/-- A single gain of at most one in d/p. -/
lemma first (𝕜 : Type) [RCLike 𝕜] (hd : 2 ≤ d) (p q : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hpq : p ≤ q) (hg : (d : ℝ) / p - d / q ≤ 1) :
    ∃ C : ℝ≥0, ∀ u : W 𝕜 U 1 p,
      MemLp (sobolevUnderlying u) q volume ∧
      eLpNorm (sobolevUnderlying u) q volume ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖u‖ := by
  have hp := zero_lt_one.trans_le (lower (p := p))
  have hq := zero_lt_one.trans_le (lower (p := q))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : (p : ℝ≥0∞) ≤ q := by exact_mod_cast hpq
  let a := (d : ℝ) / p - d / q
  have ha : 0 ≤ a := sub_nonneg.mpr (div_le_div_of_nonneg_left hd'.le hp
    (by exact_mod_cast hpq))
  have hr : AllowedRange d p p q := by
    rcases lt_trichotomy p (d : ℝ≥0) with h|h|h
    · refine Or.inl ⟨by exact_mod_cast h, Or.inl ⟨he, ?_⟩⟩
      simp only [sobolevExponent, ENNReal.toNNReal_coe, ENNReal.coe_le_coe,
        P102.Sobolev.criticalExponent]
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub h.le, NNReal.coe_natCast]
      apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast h : (p : ℝ) < d))).mpr
      field_simp at hg
      linarith
    · exact Or.inr (Or.inl ⟨by exact_mod_cast h, hd, he, ENNReal.coe_ne_top⟩)
    · exact Or.inr (Or.inr ⟨Or.inl (by exact_mod_cast h), ENNReal.coe_ne_top, he⟩)
  have hs : Scaling d p p q a := by
    simp only [Scaling, ENNReal.coe_toReal, a]
    field_simp
    ring
  obtain ⟨C,hC⟩ := whole 𝕜 d (by omega) p p q Fact.out Fact.out a ha hg hr hs
  refine ⟨C * (d : ℝ≥0) ^ a, fun u => ?_⟩
  have hu : MemLp (sobolevUnderlying u) p volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (sobolevUnderlying u)
  obtain ⟨hm,hb⟩ := hC u hu
  have hn : eLpNorm (sobolevUnderlying u) p volume ≤ ENNReal.ofReal ‖u‖ := by
    have hh : ‖sobolevUnderlying u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val _
    simpa only [ofReal_norm, Lp.enorm_def, Opens.coe_top, Measure.restrict_univ] using
      (show ENNReal.ofReal ‖sobolevUnderlying u‖ ≤ ENNReal.ofReal ‖u‖ from
        ENNReal.ofReal_le_ofReal hh)
  have ha' : 0 ≤ 1 - a := sub_nonneg.mpr hg
  refine ⟨hm, hb.trans ?_⟩
  calc
    _ ≤ (C : ℝ≥0∞) * ((d : ℝ≥0∞) * ENNReal.ofReal ‖u‖) ^ a *
        ENNReal.ofReal ‖u‖ ^ (1-a) :=
      mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow (gradient_le_graphNorm u) ha) _)
        (ENNReal.rpow_le_rpow hn ha')
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.coe_mul,
        ENNReal.coe_rpow_of_nonneg _ ha, ENNReal.coe_natCast, ← mul_assoc,
        mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ ha ha', add_sub_cancel,
        ENNReal.rpow_one]

private def liftIndex (α : SobolevIndex d k) : SobolevIndex d (k+1) :=
  ⟨α.val, α.property.trans (Nat.le_succ _)⟩

lemma derivativeFirst {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W 𝕜 U (k+1) p)
    (α : SobolevIndex d k) :
    ∃ v : W 𝕜 U 1 p, sobolevUnderlying v = sobolevDerivative u (liftIndex α) ∧
      ‖v‖ ≤ Fintype.card (SobolevIndex d 1) * ‖u‖ := by
  let j : SobolevIndex d 1 → SobolevIndex d (k+1) := fun β =>
    ⟨β.val + α.val, by
      rw [Multiset.card_add, add_comm]
      exact Nat.add_le_add α.property β.property⟩
  have hj : j (zeroSobolevIndex d 1) = liftIndex α := by
    apply Subtype.ext
    exact zero_add _
  let t : SobolevTuple 𝕜 U 1 p := WithLp.toLp 1 fun β => sobolevDerivative u (j β)
  have ht : t ∈ sobolevSubmodule 𝕜 U 1 p := by
    apply (mem_sobolevSubmodule_iff U 1 p t).mpr
    intro β
    apply (distributionPartial_eq_regularLp_iff U p β.val _ _).mp
    change distributionPartial _ (regularDistribution U
      (sobolevDerivative u (j (zeroSobolevIndex d 1)))) =
        regularDistribution U (sobolevDerivative u (j β))
    rw [hj, ← P102.U4.sobolev_derivative_distribution U (k+1) p u (liftIndex α),
      ← derivative_add]
    exact P102.U4.sobolev_derivative_distribution U (k+1) p u (j β)
  refine ⟨⟨t,ht⟩, congrArg (sobolevDerivative u) hj, ?_⟩
  rw [P102.U4.sobolev_norm]
  calc
    _ ≤ ∑ _β : SobolevIndex d 1, ‖u‖ :=
      Finset.sum_le_sum fun β _ => PiLp.norm_apply_le u.val (j β)
    _ = _ := by simp

def Bound (𝕜 : Type) [RCLike 𝕜] (d m k : ℕ) (p q : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W 𝕜 (⊤ : Opens (Space d)) m p,
    ∃ v : W 𝕜 (⊤ : Opens (Space d)) k q,
      (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] sobolevUnderlying u ∧
      ‖v‖ ≤ C * ‖u‖

lemma step (𝕜 : Type) [RCLike 𝕜] (hd : 2 ≤ d) (k : ℕ) (p q : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hpq : p ≤ q) (hg : (d : ℝ) / p - d / q ≤ 1) :
    Bound 𝕜 d (k+1) k p q := by
  obtain ⟨C,hC⟩ := first 𝕜 hd p q hpq hg
  let B : ℝ := C * (Fintype.card (SobolevIndex d 1) : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Fintype.card (SobolevIndex d k) * B, by positivity, fun u => ?_⟩
  let f := fun α : SobolevIndex d k => sobolevDerivative u (liftIndex α)
  let μ := volume.restrict (U : Set (Space d))
  have H (α : SobolevIndex d k) :
      MemLp (f α) q μ ∧ (eLpNorm (f α) q μ).toReal ≤ B * ‖u‖ := by
    obtain ⟨v,hv,hb⟩ := derivativeFirst u α
    obtain ⟨hm,hn⟩ := hC v
    simp only [μ, Opens.coe_top, Measure.restrict_univ, f, ← hv]
    refine ⟨hm, ?_⟩
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) hn
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    unfold B
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hb C.property)
  let t : SobolevTuple 𝕜 U k q := WithLp.toLp 1 fun α => (H α).1.toLp (f α)
  have he (α) : t α =ᵐ[μ] f α := (H α).1.coeFn_toLp
  have ht : t ∈ sobolevSubmodule 𝕜 U k q := by
    apply (mem_sobolevSubmodule_iff U k q t).mpr
    intro α φ
    have hu := (mem_sobolevSubmodule_iff U (k+1) p u.val).mp u.property (liftIndex α) φ
    simp only [lpTestPairing_eq_integral] at hu ⊢
    calc
      _ = ∫ x in U, f α x * φ x := integral_congr_ae ((he α).mul EventuallyEq.rfl)
      _ = _ := hu
      _ = _ := congrArg (fun z => (-1 : 𝕜) ^ α.val.card * z)
        (integral_congr_ae ((he (zeroSobolevIndex d k)).mul EventuallyEq.rfl)).symm
  refine ⟨⟨t,ht⟩, ?_, ?_⟩
  · have h := he (zeroSobolevIndex d k)
    simp only [μ, Opens.coe_top, Measure.restrict_univ] at h
    exact h
  rw [P102.U4.sobolev_norm]
  calc
    _ ≤ ∑ _α : SobolevIndex d k, B * ‖u‖ := by
      apply Finset.sum_le_sum
      intro α _
      change ‖(H α).1.toLp (f α)‖ ≤ _
      rw [Lp.norm_toLp]
      exact (H α).2
    _ = _ := by simp [mul_assoc]

/-- Split a total gain into a first step and at most n remaining units. -/
private lemma splitGain (hd : 2 ≤ d) (n : ℕ) (p q : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hpq : p ≤ q) (hg : (d : ℝ) / p - d / q ≤ (n : ℝ) + 1) :
    ∃ r : ℝ≥0, p ≤ r ∧ r ≤ q ∧ (d : ℝ) / p - d / r ≤ 1 ∧
      (d : ℝ) / r - d / q ≤ n := by
  by_cases h : (d : ℝ) / p - d / q ≤ 1
  · exact ⟨q,hpq,le_rfl,h,by simp⟩
  have hp := zero_lt_one.trans_le (lower (p := p))
  have hq := zero_lt_one.trans_le (lower (p := q))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let t := (d : ℝ) / p - 1
  have ht : (d : ℝ) / q < t := by unfold t; linarith
  have ht0 : 0 < t := (div_pos hd' hq).trans ht
  let r : ℝ≥0 := ⟨d / t, (div_pos hd' ht0).le⟩
  have hr : (d : ℝ) / r = t := by
    change (d : ℝ) / (d / t) = t
    field_simp
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    change (p : ℝ) ≤ d / t
    rw [le_div_iff₀ ht0, mul_comm]
    exact (le_div_iff₀ hp).mp (sub_le_self _ zero_le_one)
  · apply NNReal.coe_le_coe.mp
    change (d : ℝ) / t ≤ q
    rw [div_le_iff₀ ht0, mul_comm]
    exact (div_le_iff₀ hq).mp ht.le
  · rw [hr]
    unfold t
    linarith
  · rw [hr]
    unfold t
    linarith

lemma iterate (𝕜 : Type) [RCLike 𝕜] (hd : 2 ≤ d) (k n : ℕ) (p q : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hpq : p ≤ q) (hg : (d : ℝ) / p - d / q ≤ n) :
    Bound 𝕜 d (k+n) k p q := by
  induction n generalizing p with
  | zero =>
    have he : p = q := by
      apply hpq.eq_or_lt.resolve_right
      intro h
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hh := div_lt_div_of_pos_left hd' (zero_lt_one.trans_le (lower (p := p)))
        (by exact_mod_cast h : (p : ℝ) < q)
      simp only [Nat.cast_zero] at hg
      linarith
    subst q
    exact ⟨1,zero_le_one,fun u => ⟨u,EventuallyEq.rfl,by simp⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hg
    obtain ⟨r,hpr,hrq,h₁,h₂⟩ := splitGain hd n p q hpq hg
    let : Fact (1 ≤ (r : ℝ≥0∞)) :=
      ⟨(Fact.out : 1 ≤ (p : ℝ≥0∞)).trans (by exact_mod_cast hpr)⟩
    obtain ⟨A,hA,ha⟩ := step 𝕜 hd (k+n) p r hpr h₁
    obtain ⟨B,hB,hb⟩ := ih r hrq h₂
    refine ⟨B*A,mul_nonneg hB hA, fun u => ?_⟩
    obtain ⟨v,hv,hv'⟩ := ha u
    obtain ⟨w,hw,hw'⟩ := hb v
    refine ⟨w,hw.trans hv,hw'.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' hB

end JointAnalysis.AN11.Higher

namespace JointAnalysis.AN11

theorem higherLp : Expected.HigherLp := by
  intro 𝕜 _ d m k hkm p q _ _ hpq h
  have hp := Higher.lower (p := p)
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le (Higher.lower (p := q))
  have hn : (1 : ℝ) ≤ ((m-k : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m-k by omega)
  have hnp := mul_le_mul_of_nonneg_right hn hp0.le
  have hd : 2 ≤ d := by
    have hd' : (1 : ℝ) < d := by
      rcases h with h|h
      · linarith [h.1]
      · have hh : (1 : ℝ) < p := by exact_mod_cast h.2
        linarith [h.1]
    have : 1 < d := by exact_mod_cast hd'
    omega
  have hg : (d : ℝ) / p - d / q ≤ ((m-k : ℕ) : ℝ) := by
    rcases h with ⟨hl,hq⟩|⟨he,_⟩
    · have hh := (le_div_iff₀ (sub_pos.mpr hl)).mp hq
      field_simp
      linarith
    · have hh : (d : ℝ) / p = ((m-k : ℕ) : ℝ) := (div_eq_iff hp0.ne').mpr he.symm
      rw [hh]
      exact sub_le_self _ (by positivity)
  have H := Higher.iterate 𝕜 hd k (m-k) p q hpq hg
  rw [Nat.add_sub_of_le hkm.le] at H
  exact H

end JointAnalysis.AN11

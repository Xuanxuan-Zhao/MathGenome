import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMoments
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Interval

namespace YeChenExp

open Specs.YeChenExp.CMoments
open private chain_pair chain_riemann mem_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private circle_sub_ne_zero integrate_negative_derivative from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation

local instance : CompactSpace T :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

private theorem window_integrable {μ : Measure (ℝ × T)} [IsFiniteMeasure μ]
    {a b : ℝ} {f : ℝ × T → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ (univ : Set T))) :
    let F := (Prod.fst ⁻¹' Ico a b).indicator f
    Measurable F ∧ Integrable F μ := by
  let s : Set (ℝ × T) := Prod.fst ⁻¹' Ico a b
  have hs : MeasurableSet s := measurableSet_Ico.preimage measurable_fst
  have hsub : s ⊆ Icc a b ×ˢ (univ : Set T) := fun q hq => ⟨Ico_subset_Icc_self hq, trivial⟩
  have hm : Measurable (s.indicator f) := by
    apply measurable_of_restrict_of_restrict_compl hs
    · have he : s.domRestrict (s.indicator f) = s.domRestrict f := by
        funext q
        exact indicator_of_mem q.property _
      rw [he]
      exact (continuousOn_iff_continuous_domRestrict.mp (hf.mono hsub)).measurable
    · have h : sᶜ.domRestrict (s.indicator f) = fun _ => 0 := by
        ext q
        exact indicator_of_notMem q.property _
      rw [h]
      exact measurable_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  refine ⟨hm, Integrable.of_bound hm.aestronglyMeasurable (max C 0) (ae_of_all _ fun q => ?_)⟩
  by_cases hq : q ∈ s
  · rw [indicator_of_mem hq]
    exact (hC q (hsub hq)).trans (le_max_left _ _)
  · rw [indicator_of_notMem hq, norm_zero]
    exact le_max_right _ _

private theorem integrate_window {a b J : ℝ} {ν : ChainDrivingKernel}
    [IsMarkovKernel ν] {f : ℝ × T → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ J)
    (hf : Integrable ((Prod.fst ⁻¹' Ico a b).indicator f) (chainDrivingMeasure J ν)) :
    (∫ q, (Prod.fst ⁻¹' Ico a b).indicator f q ∂chainDrivingMeasure J ν) =
      ∫ t in a..b, ∫ ξ, f (t, ξ) ∂ν t := by
  let : IsFiniteMeasure (Specs.YeChenExp.CChainDef.chainTimeMeasure J) :=
    ⟨by simp [Specs.YeChenExp.CChainDef.chainTimeMeasure, Real.volume_Icc]⟩
  rw [chainDrivingMeasure, Specs.YeChenExp.CChainDef.chainDrivingMeasure,
    Measure.integral_compProd hf]
  have h (t : ℝ) :
      (∫ ξ, (Prod.fst ⁻¹' Ico a b).indicator f (t, ξ) ∂ν t) =
        (Ico a b).indicator (fun t => ∫ ξ, f (t, ξ) ∂ν t) t := by
    by_cases ht : t ∈ Ico a b <;> simp [Set.indicator, ht]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ico]
  change (∫ t in Ico a b, _ ∂volume.restrict (Icc 0 J)) = _
  have hs : Ico a b ⊆ Icc 0 J := fun _ ht => ⟨ha.trans ht.1, ht.2.le.trans hb⟩
  rw [Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hs,
    intervalIntegral.integral_of_le hab, restrict_Ico_eq_restrict_Ioc]

set_option maxHeartbeats 1000000 in
private theorem window_moments {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} {ν : ChainDrivingKernel} {a b : ℝ} {z : ℂ}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    (hν : HasChainVariation U (chainEndTime Ω) ν)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ chainEndTime Ω)
    (hz : z ∈ U b) (hz0 : z ≠ 0) :
    let J := chainEndTime Ω
    let ω := chainDrivingMeasure J ν
    let g := fun t => (green (U t) 0 z).toReal
    let P := fun t (ξ : T) => momentPoisson U t z ξ
    let F := (Prod.fst ⁻¹' Ico a b).indicator (fun q => g q.1 * P q.1 q.2)
    Measurable F ∧ (∀ q, 0 ≤ F q) ∧ Integrable F ω ∧
      Integrable (fun q => F q ^ 2) ω ∧
      2 * (∫ q, F q ∂ω) = g a ^ 2 - g b ^ 2 ∧
      (∫ q, F q ^ 2 ∂ω) ≤
        g a ^ 2 * (Real.log (conformalRadius (U a) z) - Real.log (conformalRadius (U b) z)) := by
  classical
  dsimp only
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let J := chainEndTime Ω
  let ω := chainDrivingMeasure J ν
  let g (t : ℝ) := (green (U t) 0 z).toReal
  let P (t : ℝ) (ξ : T) := momentPoisson U t z ξ
  let s : Set (ℝ × T) := Prod.fst ⁻¹' Ico a b
  let f (q : ℝ × T) := g q.1 * P q.1 q.2
  let F := s.indicator f
  change Measurable F ∧ (∀ q, 0 ≤ F q) ∧ Integrable F ω ∧
    Integrable (fun q => F q ^ 2) ω ∧
    2 * (∫ q, F q ∂ω) = g a ^ 2 - g b ^ 2 ∧ _
  let : IsMarkovKernel ν := hν.1
  let : IsFiniteMeasure (chainTimeMeasure J) :=
    ⟨by simp [chainTimeMeasure, Specs.YeChenExp.CChainDef.chainTimeMeasure, Real.volume_Icc]⟩
  let : IsFiniteMeasure ω := inferInstanceAs (IsFiniteMeasure ((chainTimeMeasure J).compProd ν))
  have ht (t) (ht : t ∈ Icc a b) : t ∈ Icc 0 J := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hbt : b ∈ Icc 0 J := ⟨ha.trans hab.le, hb⟩
  have hdom t (ht' : t ∈ Icc a b) := (hU.2.1 t (ht t ht')).1
  have hzmem t (ht' : t ∈ Icc a b) : z ∈ U t := hU.1 (ht t ht') hbt ht'.2 hz
  have hzero := (hU.2.1 b hbt).1.2.2.2
  obtain ⟨Cg, hg⟩ := (hν.2.2.1 a b ha hab hb 0 hzero).2 z hz hz0.symm
  obtain ⟨Cr, hr⟩ := (hν.2.2.1 a b ha hab hb z hz).1
  obtain ⟨Cz, hc⟩ := chainMarkedChart_lipschitz hΩ hU ha hab hb {z}
    isCompact_singleton (singleton_subset_iff.mpr hz)
  have hchartP := (hc z (mem_singleton z)).1.continuousOn
  have hdisk t (ht' : t ∈ Icc a b) :=
    (chain_pair (hdom t ht')).2.2.2.1 (hzmem t ht')
  have hP : ContinuousOn (fun q : ℝ × T => P q.1 q.2) (Icc a b ×ˢ univ) := by
    have hc' := hchartP.comp continuous_fst.continuousOn
      (fun q (hq : q ∈ Icc a b ×ˢ (univ : Set T)) => hq.1)
    have hξ : Continuous (fun q : ℝ × T => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (continuousOn_const.sub (hc'.norm.pow 2)).div
      ((hξ.continuousOn.sub hc').norm.pow 2)
      (fun q hq => pow_ne_zero _ (norm_ne_zero_iff.mpr (circle_sub_ne_zero q.2 (hdisk q.1 hq.1))))
  have hf : ContinuousOn f (Icc a b ×ˢ univ) :=
    (hg.continuousOn.comp continuous_fst.continuousOn (fun _ hq => hq.1)).mul hP
  have hFs (q) : F q ^ 2 = s.indicator (fun q => f q ^ 2) q := by
    by_cases hq : q ∈ s <;> simp [F, Set.indicator, hq]
  obtain ⟨hFm, hFi⟩ := window_integrable (μ := ω) hf
  have hFsi : Integrable (fun q => F q ^ 2) ω := by
    simp_rw [hFs]
    exact (window_integrable (μ := ω) (hf.pow 2)).2
  have hPpos (t) (ht' : t ∈ Icc a b) (ξ : T) : 0 ≤ P t ξ :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_disk.mp (hdisk t ht')).le))
      (sq_nonneg _)
  have hgpos t : 0 ≤ g t := ENNReal.toReal_nonneg
  refine ⟨hFm, fun q => ?_, hFi, hFsi, ?_, ?_⟩
  · by_cases hq : q ∈ s
    · rw [show F q = f q from indicator_of_mem hq _]
      exact mul_nonneg (hgpos _) (hPpos _ (Ico_subset_Icc_self hq) _)
    · rw [show F q = 0 from indicator_of_notMem hq _]
  · let r (t : ℝ) := ∫ ξ, P t ξ ∂ν t
    have hDeriv : ∀ᵐ t ∂chainTimeMeasure J, t ∈ Ioo a b → HasDerivAt g (-r t) t := by
      filter_upwards [hν.2.2.2] with t ht' hti
      have h := (ht' a b ha hab hb hti 0 hzero).2 z hz hz0.symm
      have hP0 (ξ : T) : chainPoissonKernel 0 ξ.val = 1 := chainPoissonKernel_zero ξ
      change HasDerivAt (fun t => (green (U t) 0 z).toReal)
        (-(∫ ξ : T, chainPoissonKernel (chainChart U t 0) ξ.val *
          chainPoissonKernel (chainChart U t z) ξ.val ∂ν t)) t at h
      rw [chainChart_zero] at h
      simp only [hP0, one_mul] at h
      simpa only [g, r, P, momentPoisson, Specs.YeChenExp.CMomentDef.momentPoisson,
        chainPoissonKernel, chainChart] using h
    have hac : AbsolutelyContinuousOnInterval (fun t => g t ^ 2) a b := by
      have hg'' : LipschitzOnWith Cg g (uIcc a b) := by rwa [uIcc_of_le hab.le]
      have hg' := hg''.absolutelyContinuousOnInterval
      change AbsolutelyContinuousOnInterval (g ^ 2) a b
      rw [pow_two]
      exact hg'.mul hg'
    have hae : (fun t => -deriv (fun u => g u ^ 2) t) =ᵐ[volume.restrict (Ioo a b)]
        (fun t => 2 * (g t * r t)) := by
      have hsub : Ioo a b ⊆ Icc 0 J := fun t h => ht t (Ioo_subset_Icc_self h)
      have hd' := hDeriv.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      filter_upwards [hd', ae_restrict_mem measurableSet_Ioo] with t hder hti
      change -deriv (g ^ 2) t = _
      rw [((hder hti).pow 2).deriv]
      ring
    have hae' : (fun t => -deriv (fun u => g u ^ 2) t) =ᵐ[volume.restrict (Ι a b)]
        (fun t => 2 * (g t * r t)) := by
      rwa [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    rw [show F = s.indicator f from rfl, integrate_window ha hab.le hb hFi]
    simp only [f, integral_const_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_congr_ae_restrict hae',
      intervalIntegral.integral_neg, hac.integral_deriv_eq_sub, neg_sub]
  · let d (t : ℝ) := ∫ ξ, (P t ξ) ^ 2 ∂ν t
    have hd : ∀ᵐ t ∂chainTimeMeasure J, t ∈ Ioo a b →
        HasDerivAt (fun t => Real.log (conformalRadius (U t) z)) (-d t) t :=
      hν.2.2.2.mono fun t ht' hti => (ht' a b ha hab hb hti z hz).1
    obtain ⟨hdi, hde⟩ := integrate_negative_derivative ha hab hb hr hd
    have hgle (t) (ht' : t ∈ Icc a b) : g t ≤ g a := by
      have hsub := hU.1 (ht a ⟨le_rfl, hab.le⟩) (ht t ht') ht'.1
      exact planeGreen_mono (chain_riemann (hdom t ht'))
        (chain_riemann (hdom a ⟨le_rfl, hab.le⟩)) hsub
    have hpows : (fun q => F q ^ 2) = s.indicator (fun q => f q ^ 2) := funext hFs
    have hFi' := hpows ▸ hFsi
    change (∫ q, F q ^ 2 ∂ω) ≤ _
    rw [hpows]
    rw [integrate_window ha hab.le hb hFi', hde, ← intervalIntegral.integral_const_mul]
    simp only [f, mul_pow, integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      (hdi.continuousOn_mul (uIcc_of_le hab.le ▸ hg.continuousOn.pow 2))
      (hdi.const_mul _) ?_
    intro t ht'
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
    exact pow_le_pow_left₀ (hgpos _) (hgle t ht') 2

open Specs.YeChenExp.CEnergyDef (EnergyInterval)
open private mem_puzzlePiece from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private radius_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainClosure

private theorem central_moment_chain {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (hE : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hcentral : PuzzlePieceDefined c Γ (s.m + s.hi) 0) :
    IsFiniteDomainChain (momentChain c Γ s) := by
  have hΓ := hE.1
  have hlo := hE.2.2.2.1
  have hdef (i : Fin (s.hi - s.lo + 1)) :
      PuzzlePieceDefined c Γ (s.m + (s.lo + i.val)) 0 := by
    have hi := i.isLt
    exact fun h => hcentral (puzzleBoundaryAt_mono hΓ (by omega) h)
  have hzero (i : Fin (s.hi - s.lo + 1)) : 0 ∈ momentChain c Γ s i :=
    mem_puzzlePiece (hdef i)
  refine ⟨?_, fun i => ?_⟩
  · intro i j hij
    change i.val ≤ j.val at hij
    exact puzzlePiece_nested hΓ (by omega) ⟨0, hzero j, hzero i⟩
  · obtain ⟨hd, hs, hp⟩ := puzzlePiece_domain hΓ (hdef i)
    exact ⟨hd.2.1, hs, hp, hzero i⟩

private theorem chainTime_mono {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) : Monotone (chainTime Ω) := by
  intro i j hij
  have hpos k : 0 < conformalRadius (Ω k) 0 := conformalRadius_pos (chain_riemann (hΩ.2 k))
  have hr := radius_le (hΩ.2 j) (hΩ.2 i) (hΩ.1 hij)
  apply Real.log_le_log (div_pos (hpos 0) (hpos i))
  exact div_le_div_of_nonneg_left (hpos 0).le (hpos j) hr

private theorem chainTime_nonneg {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) (i : Fin (n + 1)) : 0 ≤ chainTime Ω i := by
  have h := chainTime_mono hΩ (Fin.zero_le i)
  have hzero : chainTime Ω 0 = 0 := by
    change Real.log (conformalRadius (Ω 0) 0 / conformalRadius (Ω 0) 0) = 0
    rw [Real.log_div_self]
  rwa [hzero] at h

private theorem comparison_window {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel} {i : ℕ}
    (hE : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hΩ : IsFiniteDomainChain (momentChain c Γ s))
    (hg : IsShiftProgression c Γ s g) (hi : i + shiftBlock g ≤ g.N)
    (hU : IsChainInterpolation (momentChain c Γ s) U)
    (hν : HasChainVariation U (chainEndTime (momentChain c Γ s)) ν) :
    let ω := chainDrivingMeasure (chainEndTime (momentChain c Γ s)) ν
    let A := fun q : ℝ × T => momentTerm c Γ s g U i q.1 q.2
    let v := (shiftGreenAtZero c Γ s g i (shiftBlock g)).toReal
    let β := shiftHeight c Γ s g (i + shiftBlock g)
    let Λ := shiftLogRadiusRatio c Γ s g i (shiftBlock g)
    (Measurable A ∧ (∀ q, 0 ≤ A q) ∧ Integrable A ω ∧ Integrable (fun q => A q ^ 2) ω) ∧
      2 * (∫ q, A q ∂ω) = v ^ 2 - β ^ 2 ∧
      (∫ q, A q ^ 2 ∂ω) ≤ v ^ 2 * Λ := by
  let k := i + shiftBlock g
  have hik : i ≤ k := Nat.le_add_right ..
  have hiN := hik.trans hi
  obtain ⟨hl, hhi, hr, hdist⟩ := hE.2.2.2
  have hlag j (hj : j ≤ g.N) : s.lo ≤ shiftLag g j ∧ shiftLag g j ≤ s.hi := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hg.2.2.2.2.2.1 j hj).1
    change s.lo + 2 * g.T ≤ shiftLag g j at h₁
    exact ⟨by omega, h₂⟩
  let r (j : ℕ) (hj : j ≤ g.N) : Fin (s.hi - s.lo + 1) :=
    ⟨shiftLag g j - s.lo, by have := hlag j hj; omega⟩
  have htime j hj : momentTime c Γ s g j = chainTime (momentChain c Γ s) (r j hj) := by
    have h₁ : s.lo + (shiftLag g j - s.lo) = shiftLag g j :=
      Nat.add_sub_of_le (hlag j hj).1
    have h₂ : centralPiece c Γ (s.m + shiftLag g j) = shiftPiece c Γ s g j :=
      (connectedComponentIn_eq (hg.2.2.2.2.2.1 j hj).2.2).symm
    change Real.log (centralRadius c Γ (s.m + s.lo) / conformalRadius (shiftPiece c Γ s g j) 0) =
      Real.log (centralRadius c Γ (s.m + s.lo) /
        conformalRadius (centralPiece c Γ (s.m + (s.lo + (shiftLag g j - s.lo)))) 0)
    rw [h₁, h₂]
  let a := momentTime c Γ s g i
  let b := momentTime c Γ s g k
  let z := shiftPoint c s g i
  have ha : 0 ≤ a := by
    change 0 ≤ momentTime c Γ s g i
    rw [htime i hiN]
    exact chainTime_nonneg hΩ _
  have hab : a ≤ b := by
    change momentTime c Γ s g i ≤ momentTime c Γ s g k
    rw [htime i hiN, htime k hi]
    apply chainTime_mono hΩ
    change shiftLag g i - s.lo ≤ shiftLag g k - s.lo
    exact Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hik) _) _
  have hb : b ≤ chainEndTime (momentChain c Γ s) := by
    change momentTime c Γ s g k ≤ _
    rw [htime k hi]
    exact chainTime_mono hΩ (Fin.le_last _)
  have hUa : U a = shiftPiece c Γ s g i := momentTime_realizes_piece c Γ s g U hg hU i hiN
  have hUb : U b = shiftPiece c Γ s g k := momentTime_realizes_piece c Γ s g U hg hU k hi
  have hzk : PuzzlePieceDefined c Γ (s.m + shiftLag g k) z :=
    hE.2.1 _ ((hlag k hi).2.trans hhi)
  have hz : z ∈ U b := hUb.symm ▸ mem_puzzlePiece hzk
  have hz0 : z ≠ 0 := by
    have hdist' := hdist _ (Finset.mem_Icc.mpr (hlag k hi))
    change s.rStar ≤ ‖z‖ at hdist'
    intro h
    rw [h, norm_zero] at hdist'
    exact (not_le_of_gt hr) hdist'
  obtain ⟨hm, hpos, hint, hsq, hfirst, hdiag⟩ := window_moments hΩ hU hν ha hab hb hz hz0
  have hra : 0 < conformalRadius (U a) z := by
    have h := (hU.2.1 a ⟨ha, hab.trans hb⟩).1
    have hza := hU.1 ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab hz
    exact conformalRadius_pos (isRiemannComponent_of_domain h.1 h.2.1 h.2.2.1 hza)
  have hrb : 0 < conformalRadius (U b) z := by
    have h := (hU.2.1 b ⟨ha.trans hab, hb⟩).1
    exact conformalRadius_pos (isRiemannComponent_of_domain h.1 h.2.1 h.2.2.1 hz)
  have hΛ : Real.log (conformalRadius (U a) z) - Real.log (conformalRadius (U b) z) =
      shiftLogRadiusRatio c Γ s g i (shiftBlock g) := by
    change _ = -Real.log (conformalRadius (shiftPiece c Γ s g k) z /
      conformalRadius (shiftPiece c Γ s g i) z)
    rw [← hUa, ← hUb, Real.log_div hrb.ne' hra.ne', neg_sub]
  dsimp only at hfirst hdiag
  rw [hΛ, hUa] at hdiag
  rw [hUa, hUb] at hfirst
  -- The integrands use the endpoint times, so rewrite only their endpoint values.
  have hd' : (∫ q, ((Prod.fst ⁻¹' Ico a b).indicator
      (fun q => (green (U q.1) 0 z).toReal * momentPoisson U q.1 z q.2) q) ^ 2
      ∂chainDrivingMeasure (chainEndTime (momentChain c Γ s)) ν) ≤
      (shiftGreenAtZero c Γ s g i (shiftBlock g)).toReal ^ 2 *
        shiftLogRadiusRatio c Γ s g i (shiftBlock g) := by
    exact hdiag
  have hA : (fun q : ℝ × T => momentTerm c Γ s g U i q.1 q.2) =
      (Prod.fst ⁻¹' Ico a b).indicator
        (fun q => (green (U q.1) 0 z).toReal * momentPoisson U q.1 z q.2) := by
    funext q
    change (if q.1 ∈ Ico a b then _ else 0) = _
    by_cases hq : q.1 ∈ Ico a b
    · rw [ite_eq_left hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ico a b from hq)]
      rfl
    · rw [ite_eq_right hq, indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Ico a b from hq)]
  have hAq (q : ℝ × T) := congrFun hA q
  dsimp only
  simp only [hAq]
  exact ⟨⟨hm, hpos, hint, hsq⟩, hfirst, hd'⟩

private theorem middle_indices {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    {i : ℕ} (hi : i ∈ shiftMiddle c Γ s g) :
    shiftMiddleFirst c Γ s g ≤ i ∧ i ≤ shiftMiddleLast c Γ s g := by
  have h : (shiftMiddle c Γ s g).Nonempty := ⟨i, hi⟩
  exact ⟨by
    rw [shiftMiddleFirst, Specs.YeChenExp.CShiftData.shiftMiddleFirst, dite_eq_left h]
    exact Finset.min'_le _ _ hi, by
    rw [shiftMiddleLast, Specs.YeChenExp.CShiftData.shiftMiddleLast, dite_eq_left h]
    exact Finset.le_max' _ _ hi⟩

private theorem middle_energy_le {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    (hg : IsShiftProgression c Γ s g) :
    (∑ i ∈ shiftMiddle c Γ s g, shiftHeight c Γ s g i ^ 2) ≤ shiftEnergy c Γ s := by
  let I := shiftMiddle c Γ s g
  let f (t : ℕ) := (Specs.YeChenExp.CHeightDef.lagHeight c Γ s.x s.q s.m t).toReal ^ 2
  have hinj : Function.Injective (shiftLag g) := by
    intro i j he
    change g.t₀ + i * g.d = g.t₀ + j * g.d at he
    exact Nat.eq_of_mul_eq_mul_right hg.2.2.1 (Nat.add_left_cancel he)
  change (∑ i ∈ I, f (shiftLag g i)) ≤ ∑ t ∈ Finset.Icc s.lo s.hi, f t
  rw [← Finset.sum_image (show Set.InjOn (shiftLag g) ↑I from hinj.injOn)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  have hiN : i ≤ g.N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (hg.2.2.2.2.2.1 i hiN).1
  change s.lo + 2 * g.T ≤ shiftLag g i at hl
  exact Finset.mem_Icc.mpr ⟨by omega, hh⟩

private theorem log_ratio_bound {a θ C₀ e : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hC₀ : Real.exp 1 ≤ C₀) (he : a * θ ≤ e) :
    -Real.log e ≤ (1 + |Real.log a|) * Real.log (C₀ / θ) := by
  have hC : 0 < C₀ := (Real.exp_pos _).trans_le hC₀
  have hC' : 1 ≤ Real.log C₀ := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hC₀
  have hθlog : Real.log θ ≤ 0 := by
    simpa only [Real.log_one] using Real.log_le_log hθ hθ₁
  have he' := Real.log_le_log (mul_pos ha hθ) he
  rw [Real.log_mul ha.ne' hθ.ne'] at he'
  rw [Real.log_div hC.ne' hθ.ne']
  have hprod : |Real.log a| ≤ |Real.log a| * (Real.log C₀ - Real.log θ) := by
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  linarith [neg_abs_le (Real.log a)]

set_option maxHeartbeats 1000000 in
/-- First and diagonal moments with constants uniform over the comparison family. -/
theorem comparison_moments_family : comparison_moments_family_type := by
  intro ε κ D hε hκ hD
  obtain ⟨j₀, hj₀, hbounds⟩ := one_shift_family ε κ D hε hκ hD
  refine ⟨j₀, hj₀, ?_⟩
  intro E₀ hE₀
  obtain ⟨a, C, ha, hC, hone⟩ := hbounds E₀ hE₀
  let B := 1 + |Real.log a|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B * C ^ 2 * E₀, by positivity, ?_⟩
  intro l p cs Γs S hcomp hp hj
  filter_upwards [hone l p cs Γs S hcomp hp hj] with n hn
  dsimp only at hn ⊢
  intro g χ hret hg hcov hχ hI hlast hblock hprefix U ν hU hν
  let c := cs n
  let Γ := Γs n
  let s := S n
  let E := shiftEnergy c Γ s
  let θ := shiftTheta p c Γ s
  let L := shiftLog p c Γ s
  let b := shiftBlock g
  let I := shiftMiddle c Γ s g
  let β := shiftHeight c Γ s g
  let v (i) := (shiftGreenAtZero c Γ s g i b).toReal
  let Λ (i) := shiftLogRadiusRatio c Γ s g i b
  let ω := chainDrivingMeasure (chainEndTime (momentChain c Γ s)) ν
  let A (i) (q : ℝ × T) := momentTerm c Γ s g U i q.1 q.2
  let F (q : ℝ × T) := momentSum c Γ s g U q.1 q.2
  obtain ⟨he, hcentral, _, _, hE, hEle, _⟩ := hcomp.2.2.2.2.2.2.1 n
  have hΩ := central_moment_chain he hcentral
  have hθ : 0 < θ := div_pos hE (by linarith)
  have hθ₁ : θ ≤ 1 := (div_le_one (by linarith [hE₀] : 0 < p.E₀)).mpr hEle
  obtain ⟨_, hv, hr⟩ := hn g χ hret hg hcov hχ hI hlast hblock hprefix
  change shiftMiddleLast c Γ s g + 2 * b ≤ g.N at hlast
  have hmid (i) (hi : i ∈ I) := middle_indices hi
  have hlow (i) (hi : i ∈ I) : shiftMiddleFirst c Γ s g - b ≤ i :=
    (Nat.sub_le _ _).trans (hmid i hi).1
  have hupp (i) (hi : i ∈ I) : i ≤ shiftMiddleLast c Γ s g + b :=
    (hmid i hi).2.trans (Nat.le_add_right _ _)
  have hw (i) (hi : i ∈ I) := comparison_window he hΩ hg
    (show i + b ≤ g.N from by have := (hmid i hi).2; omega) hU hν
  have hF : F = fun q => ∑ i ∈ I, A i q := rfl
  have hV (i) (hi : i ∈ I) : v i ≤ C * β i / θ :=
    (hv i (hupp i hi)).2.2.2.2.2.2.1
  have hΛ (i) (hi : i ∈ I) : Λ i ≤ B * L := by
    have hR := hr i (hlow i hi) (hupp i hi)
    exact log_ratio_bound ha hθ hθ₁ hcomp.2.2.2.2.1 hR.2.2
  change (∀ i ∈ I, _) ∧ Measurable F ∧ Integrable F ω ∧
    2 * (∫ q, F q ∂ω) = (∑ i ∈ I, (v i ^ 2 - β (i + b) ^ 2)) ∧
    (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) ≤ (∑ i ∈ I, v i ^ 2 * Λ i) ∧
    (∑ i ∈ I, v i ^ 2 * Λ i) ≤ B * C ^ 2 * E₀ * θ⁻¹ * L
  refine ⟨fun i hi => (hw i hi).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact Finset.measurable_sum _ fun i hi => (hw i hi).1.1
  · rw [hF]
    exact integrable_finsetSum _ fun i hi => (hw i hi).1.2.2.1
  · rw [hF, integral_finsetSum _ (fun i hi => (hw i hi).1.2.2.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (hw i hi).2.1
  · exact Finset.sum_le_sum fun i hi => (hw i hi).2.2
  · have hL : 0 ≤ L := by
      have hc := (Real.one_le_exp_iff.mpr (show (0 : ℝ) ≤ 1 by norm_num)).trans hcomp.2.2.2.2.1
      exact Real.log_nonneg ((one_le_div hθ).mpr (hθ₁.trans hc))
    calc
      (∑ i ∈ I, v i ^ 2 * Λ i) ≤ ∑ i ∈ I, ((C / θ) ^ 2 * β i ^ 2) * (B * L) := by
        apply Finset.sum_le_sum
        intro i hi
        have hs := pow_le_pow_left₀ (show 0 ≤ v i from ENNReal.toReal_nonneg) (hV i hi) 2
        have hs' : v i ^ 2 ≤ (C / θ) ^ 2 * β i ^ 2 := by
          convert hs using 1
          ring
        exact (mul_le_mul_of_nonneg_left (hΛ i hi) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hs' (mul_nonneg hB.le hL))
      _ = (C / θ) ^ 2 * (∑ i ∈ I, β i ^ 2) * (B * L) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
      _ ≤ (C / θ) ^ 2 * E * (B * L) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (middle_energy_le hg) (sq_nonneg _)) (mul_nonneg hB.le hL)
      _ = B * C ^ 2 * E₀ * θ⁻¹ * L := by
        have hEeq : E = θ * E₀ := by
          dsimp only [θ, shiftTheta, Specs.YeChenExp.CShiftData.shiftTheta]
          rw [hp, div_mul_cancel₀ _ (by linarith : E₀ ≠ 0)]
        rw [hEeq]
        field_simp [hθ.ne']

theorem comparison_moments : comparison_moments_type := by
  intro ε κ D E₀ hε hκ hD hE₀
  obtain ⟨j₀, hj₀, hbounds⟩ := comparison_moments_family ε κ D hε hκ hD
  obtain ⟨C, hC, hfamily⟩ := hbounds E₀ hE₀
  refine ⟨j₀, C, hj₀, hC, ?_⟩
  intro l p c Γ S hcomp hp hj
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hp hj

end YeChenExp

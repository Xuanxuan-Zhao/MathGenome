import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M122
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSeparatedAffine
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSeparatedAffine
open Filter Function Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MCompactSetup Specs.YeChenExp.Limits
local notation "expMap" => Specs.YeChenExp.Exp.f

namespace M122

open MAffineTimes (affine_add affine_neg affine_translation)
open private holomorphicConverges normalized_limit_unique from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private theorem forward_backward (d : CompactData c μ) {z : ℂ} (hz : z ∈ d.K)
    (j : ℕ) : ((expMap c)^[j]) ((d.g^[j]) z) = z := by
  have hg : MapsTo d.g d.K d.K := fun w hw =>
    MCompactSetup.CompactData.inverse_image_K d ▸ mem_image_of_mem d.g hw
  have hcancel (w : ℂ) (hw : w ∈ d.K) : expMap c (d.g w) = w :=
    d.inversePair.2.2.2.2.2 (MCompactSetup.CompactData.subset_stepDomain d hw).2
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply', hcancel _ ((hg.iterate j) hz), ih]

private theorem displacement_pos (d : CompactData c μ) {j : ℕ} (hj : 0 < j) :
    0 < ‖(d.g^[j]) d.x - d.x‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hfix := forward_backward d d.x_mem_K j
  rw [sub_eq_zero.mp he] at hfix
  exact d.no_periodic j d.x d.x_mem_K ⟨hj, hfix⟩

private theorem time_tendsto_atTop
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ)
    (hn : ∀ᶠ k in freeFilter ultra, 0 < n k)
    (hb : EventuallyBoundedBy (freeFilter ultra) (fun k => ‖(d.g^[n k]) d.x - d.x‖)
      (scale s)) :
    Tendsto n (freeFilter ultra) atTop := by
  rcases hb with ⟨C, _, hbound⟩
  have hscale : Tendsto (fun k => C * scale s k) (freeFilter ultra) (𝓝 0) := by
    simpa only [scale, mul_zero] using tendsto_const_nhds.mul s.tendsto_norm
  apply tendsto_atTop.mpr
  intro N
  have hne (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ∀ᶠ k in freeFilter ultra, n k ≠ j := by
    have hlt := hscale.eventually_lt_const (displacement_pos d (Finset.mem_Icc.mp hj).1)
    filter_upwards [hlt, hbound] with k hk hbk hkj
    rw [hkj] at hbk
    exact (not_lt_of_ge hbk) hk
  have hall := (Finset.eventually_all (I := Finset.Icc 1 N)).mpr hne
  filter_upwards [hn, hall] with k hk hkn
  by_contra! h
  exact hkn (n k) (Finset.mem_Icc.mpr ⟨hk, h.le⟩) rfl

private theorem backward_differentiable (d : CompactData c μ) (j : ℕ) :
    DifferentiableAt ℂ (d.g^[j]) d.x := by
  have hg : MapsTo d.g d.K d.K := fun w hw =>
    MCompactSetup.CompactData.inverse_image_K d ▸ mem_image_of_mem d.g hw
  induction j with
  | zero => exact differentiableAt_id
  | succ j ih =>
    rw [iterate_succ']
    have hm := MCompactSetup.CompactData.subset_stepDomain d ((hg.iterate j) d.x_mem_K)
    exact (d.inversePair.2.1.2 _ hm.2).comp d.x ih

private theorem normalized_deriv_zero
    (d : CompactData c μ) (s : Rescaling ultra) (k j : ℕ) :
    deriv (normalizedReturn d s k (j : ℤ)) 0 = deriv (d.g^[j]) d.x := by
  have hτ : HasDerivAt (tau d.x s k) (s.eta k) (0 : ℂ) := by
    change HasDerivAt (fun z : ℂ => d.x + s.eta k * z) (s.eta k) 0
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (0 : ℂ)).const_mul (s.eta k)).const_add d.x
  have hτ0 : tau d.x s k 0 = d.x := by simp [tau]
  have hg : HasDerivAt (d.g^[j]) (deriv (d.g^[j]) d.x) (tau d.x s k 0) := by
    rw [hτ0]
    exact (backward_differentiable d j).hasDerivAt
  have h := hg.comp (0 : ℂ) hτ
  -- The output scale cancels the derivative of the input affine chart.
  have h' := (h.sub_const d.x).div_const (s.eta k)
  have he : normalizedReturn d s k (j : ℤ) =
      fun z => ((d.g^[j]) (tau d.x s k z) - d.x) / s.eta k := by
    funext z
    simp [normalizedReturn, phi, signedIterate, tauInv]
  rw [he]
  simpa only [comp_apply, mul_div_cancel_right₀ _ (s.eta_ne_zero k)] using h'.deriv

private theorem slope_tendsto
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ) {a b : ℂ}
    (h : HasAffineLimit d s (fun k => (n k : ℤ)) a b) :
    Tendsto (fun k => deriv (d.g^[n k]) d.x) (freeFilter ultra) (𝓝 a) := by
  have hc := iteratedDeriv_compactConvergesOn (freeFilter ultra)
    (fun k => orbitDomain d s k (n k : ℤ)) univ
    (fun k => normalizedReturn d s k (n k : ℤ)) (fun z => a * z + b)
    (holomorphicConverges h.2.2) 1 isCompact_singleton (subset_univ ({0} : Set ℂ))
  simpa only [iteratedDeriv_one, normalized_deriv_zero, show
    deriv (fun z : ℂ => a * z + b) 0 = a by simp] using
    hc.2.tendsto_at (mem_singleton (0 : ℂ))

private theorem normalized_zero
    (d : CompactData c μ) (s : Rescaling ultra) (k : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    normalizedReturn d s k j 0 = ((d.g^[j.toNat]) d.x - d.x) / s.eta k := by
  simp [normalizedReturn, phi, signedIterate, hj, tau, tauInv]

private theorem offset_tendsto
    (d : CompactData c μ) (s : Rescaling ultra) {j : ℕ → ℤ} {a b : ℂ}
    (h : HasAffineLimit d s j a b) :
    Tendsto (fun k => normalizedReturn d s k (j k) 0) (freeFilter ultra) (𝓝 b) := by
  simpa only [mul_zero, zero_add] using
    (h.2.2 isCompact_singleton (subset_univ ({0} : Set ℂ))).2.tendsto_at
      (mem_singleton (0 : ℂ))

private theorem exists_minimal_return (d : CompactData c μ) {N : ℕ} (hN : 1 < N) :
    ∃ p : ℕ, 1 ≤ p ∧ p < N ∧ ∀ j : ℕ, 1 ≤ j → j < N →
      ‖(d.g^[p]) d.x - d.x‖ ≤ ‖(d.g^[j]) d.x - d.x‖ := by
  let S := Finset.Ico 1 N
  have hs : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun j => ‖(d.g^[j]) d.x - d.x‖) hs
  exact ⟨p, (Finset.mem_Ico.mp hp).1, (Finset.mem_Ico.mp hp).2,
    fun j hj hjN => hmin j (Finset.mem_Ico.mpr ⟨hj, hjN⟩)⟩

private theorem exclude_reflection
    (separated : Specs.YeChenExp.MSeparatedAffine.separatedAffine_type)
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ)
    (hn : ∀ᶠ k in freeFilter ultra, 0 < n k)
    (hb : EventuallyBoundedBy (freeFilter ultra) (fun k => ‖(d.g^[n k]) d.x - d.x‖)
      (scale s))
    (hs : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale s k ≤ ‖(d.g^[j]) d.x - d.x‖)
    {b : ℂ} (hreflect : HasAffineLimit d s (fun k => (n k : ℤ)) (-1) b) : False := by
  classical
  have : (freeFilter ultra).NeBot := ultra.1.neBot
  have hnTop := time_tendsto_atTop d s n hn hb
  -- Take the smallest positive displacement strictly before the return.
  let p (k : ℕ) : ℕ :=
    if h : 1 < n k then (exists_minimal_return d h).choose else 1
  have hp (k : ℕ) : 1 ≤ p k := by
    by_cases h : 1 < n k
    · simp only [p, dite_eq_left h]
      exact (exists_minimal_return d h).choose_spec.1
    · simp [p, h]
  have hmin : ∀ᶠ k in freeFilter ultra, p k < n k ∧
      ∀ j : ℕ, 1 ≤ j → j < n k →
        ‖(d.g^[p k]) d.x - d.x‖ ≤ ‖(d.g^[j]) d.x - d.x‖ := by
    filter_upwards [tendsto_atTop.mp hnTop 2] with k hk
    have h : 1 < n k := hk
    simp only [p, dite_eq_left h]
    exact (exists_minimal_return d h).choose_spec.2
  let η (k : ℕ) := (d.g^[p k]) d.x - d.x
  have hη : ∀ k, η k ≠ 0 := fun k => norm_pos_iff.mp (displacement_pos d (hp k))
  have hη₀ : Tendsto (fun k => ‖η k‖) (freeFilter ultra) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j, hj, hnear⟩ := d.backward_recurrent ε hε 1
    filter_upwards [hmin, tendsto_atTop.mp hnTop (j + 1)] with k hmk hnk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hdist : ‖(d.g^[j]) d.x - d.x‖ < ε := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hnear
    exact (hmk.2 j hj (by omega)).trans_lt hdist
  -- Both times are separated on this scale. The shorter return has offset one.
  let t : Rescaling ultra := ⟨η, hη, hη₀⟩
  have htn : EventuallyBoundedBy (freeFilter ultra)
      (fun k => ‖(d.g^[n k]) d.x - d.x‖) (scale t) := by
    rcases hb with ⟨C, hC, hbound⟩
    rcases hs with ⟨c₁, hc₁, hsep⟩
    refine ⟨C / c₁, div_pos hC hc₁, ?_⟩
    filter_upwards [hbound, hsep, hmin] with k hbk hsk hmk
    calc
      ‖(d.g^[n k]) d.x - d.x‖ ≤ C * scale s k := hbk
      _ = (C / c₁) * (c₁ * scale s k) := by field_simp
      _ ≤ (C / c₁) * scale t k :=
        mul_le_mul_of_nonneg_left (hsk (p k) (hp k) hmk.1) (div_nonneg hC.le hc₁.le)
  have hsn : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale t k ≤ ‖(d.g^[j]) d.x - d.x‖ := by
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hmin] with k hk j hj hjn
    rw [one_mul]
    exact hk.2 j hj hjn
  obtain ⟨A, B, _, hN⟩ := separated d t n hn htn hsn
  -- The normalized derivative at zero is independent of the scale factor.
  have hA : A = -1 := tendsto_nhds_unique (slope_tendsto d t n hN)
    (slope_tendsto d s n hreflect)
  subst A
  have htp : EventuallyBoundedBy (freeFilter ultra)
      (fun k => ‖(d.g^[p k]) d.x - d.x‖) (scale t) :=
    ⟨1, zero_lt_one, Eventually.of_forall fun k => by
      rw [one_mul]; rfl⟩
  have hsp : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < p k → c₁ * scale t k ≤ ‖(d.g^[j]) d.x - d.x‖ := by
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hmin] with k hk j hj hjp
    rw [one_mul]
    exact hk.2 j hj (hjp.trans hk.1)
  obtain ⟨a, b', ha, hP⟩ := separated d t p (Eventually.of_forall hp) htp hsp
  have hb' : b' = 1 := by
    have he : (fun k => normalizedReturn d t k (p k : ℤ) 0) = fun _ => 1 := by
      funext k
      rw [normalized_zero d t k (by positivity), Int.toNat_natCast]
      exact div_self (hη k)
    exact tendsto_nhds_unique (offset_tendsto d t hP) (he.symm ▸ tendsto_const_nhds)
  subst b'
  rcases ha with rfl | rfl
  · have h := affine_translation d t (fun k => (p k : ℤ)) 1 hP one_ne_zero
      (fun k => (n k : ℤ)) (-1) B hN
    norm_num at h
  · -- Two commuting reflections have the same offset. Their difference time
    -- has zero offset, contradicting the minimum used to choose the scale.
    have hNP := affine_add d t _ _ _ _ _ _ hN hP
    have hPN := affine_add d t _ _ _ _ _ _ hP hN
    have hPN' := MCompactSetup.HasAffineLimit.congr_time hPN
      (Eventually.of_forall fun k => add_comm (p k : ℤ) (n k : ℤ))
    have hB := congrFun (normalized_limit_unique hNP.2.2 hPN'.2.2) (0 : ℂ)
    simp only [mul_zero, zero_add, neg_mul, one_mul] at hB
    have hB' : B = 1 := by linear_combination - hB / 2
    subst B
    have hneg := affine_neg d t _ _ _ hP
    have hdiff := affine_add d t _ _ _ _ _ _ hN hneg
    have hzero : Tendsto (fun k => normalizedReturn d t k ((n k : ℤ) + -(p k : ℤ)) 0)
        (freeFilter ultra) (𝓝 0) := by
      apply offset_tendsto d t
      simpa using hdiff
    have hnorm : Tendsto (fun k => ‖normalizedReturn d t k ((n k : ℤ) + -(p k : ℤ)) 0‖)
        (freeFilter ultra) (𝓝 0) := by simpa only [norm_zero] using hzero.norm
    have hsmall := hnorm.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
    have hbad : ∀ᶠ k in freeFilter ultra, False := by
      filter_upwards [hmin, hsmall] with k hk hsk
      have hdiffpos : 1 ≤ n k - p k := by omega
      have hlt : n k - p k < n k := by have := hp k; omega
      have he : (n k : ℤ) + -(p k : ℤ) = ((n k - p k : ℕ) : ℤ) := by omega
      rw [he, normalized_zero d t k (by positivity), Int.toNat_natCast, norm_div] at hsk
      have hlt' := (div_lt_iff₀ (norm_pos_iff.mpr (t.eta_ne_zero k))).mp hsk
      exact (not_lt_of_ge (hk.2 _ hdiffpos hlt)) (by simpa only [one_mul] using hlt')
    exact hbad.exists.elim fun _ hf => hf

end M122

/-- Conditional derivation of Lemma 12.2 from the separated affine limit theorem. -/
theorem separatedTranslation_conditional
    (separated : Specs.YeChenExp.MSeparatedAffine.separatedAffine_type) :
    Specs.YeChenExp.M122.separatedTranslation_type := by
  intro c μ ultra d s n hn hb hs
  obtain ⟨a, b, ha, h⟩ := separated d s n hn hb hs
  rcases ha with rfl | rfl
  · exact ⟨b, h⟩
  · exact (M122.exclude_reflection separated d s n hn hb hs h).elim

end YeChenExp

theorem _root_.«YeChenExp».«separatedTranslation» : _root_.«Specs».«YeChenExp».«M122».«separatedTranslation_type» :=
  @_root_.«YeChenExp».«separatedTranslation_conditional» (@_root_.«YeChenExp».«separatedAffine»)

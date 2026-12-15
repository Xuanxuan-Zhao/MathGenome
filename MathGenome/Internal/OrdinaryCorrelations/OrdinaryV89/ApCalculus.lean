import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set MeasureTheory
open scoped Interval

namespace OrdinaryV89.ApCalculus

open Specs.OrdinaryV89.ApCalculus

theorem compactBox : compactBoxType := by
  intro d a b
  exact isCompact_pi_infinite (fun _ => isCompact_Icc)

theorem continuousInterval : continuousIntervalType := by
  intro a b f hab hf
  have hne := nonempty_Icc.mpr hab
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  exact ⟨(isCompact_Icc.image_of_continuousOn hf).isBounded,
    isCompact_Icc.uniformContinuousOn_of_continuous hf,
    p, hp, q, hq, fun _ hx => ⟨hmin hx, hmax hx⟩⟩

theorem rolle : rolleType := by
  intro a b f hab hf hd he
  obtain ⟨c, hc, hExtr⟩ := exists_Ioo_extr_on_Icc hab hf he
  have hD := (hd c hc).differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hzero := (hExtr.isLocalExtr (Icc_mem_nhds hc.1 hc.2)).deriv_eq_zero
  exact ⟨c, hc, hExtr, hzero ▸ hD.hasDerivAt⟩

theorem meanValue : meanValueType := by
  intro a b f hab hf hd
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hab hf hd
  exact ⟨c, hc, he ▸ ((hd c hc).differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt⟩

theorem fundamentalTheorem : fundamentalTheoremType := by
  intro a b F f hab hF hf hd
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd
    (hf.intervalIntegrable_of_Icc hab)).symm

theorem chainRule : chainRuleType := by
  intro 𝕜 E F G _ _ _ _ _ _ _ f g x A B hf hg
  exact hg.comp x hf

theorem productRule : productRuleType := by
  intro 𝕜 E F G H _ _ _ _ _ _ _ _ _ B f g x A C hf hg
  exact B.hasFDerivAt_of_bilinear hf hg

theorem scalarProductRule : scalarProductRuleType := by
  intro f g x df dg hf hg
  exact hf.mul hg

theorem integrationByParts : integrationByPartsType := by
  intro a b u v u' v' hu hv hu' hv'
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu hv hu'.intervalIntegrable hv'.intervalIntegrable

private theorem lineParameterDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z v : E} {t d : ℝ} (hd : HasLineDerivAt ℝ f d (z + t • v) v) :
    HasDerivAt (fun s : ℝ => f (z + s • v)) d t := by
  change HasDerivAt (fun s : ℝ => f ((z + t • v) + s • v)) d 0 at hd
  have hsub : HasDerivAt (fun s : ℝ => f ((z + t • v) + s • v)) d (t - t) := by
    simpa only [sub_self] using hd
  convert hsub.comp_sub_const t t using 1
  ext s
  rw [add_assoc, ← add_smul, add_sub_cancel]

private theorem rectangleDifference {F G H : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r, HasDerivAt (fun t => F t b) (G a b) a)
    (hG : ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r, HasDerivAt (G a) (H a b) b) :
    ∃ a ∈ Icc 0 r, ∃ b ∈ Icc 0 r,
      F r r - F 0 r - (F r 0 - F 0 0) = r * r * H a b := by
  have hD (a : ℝ) (ha : a ∈ Icc 0 r) :
      HasDerivAt (fun t => F t r - F t 0) (G a r - G a 0) a :=
    (hF a ha r (right_mem_Icc.mpr hr.le)).sub (hF a ha 0 (left_mem_Icc.mpr hr.le))
  obtain ⟨a, ha, h₁⟩ := exists_hasDerivAt_eq_slope
    (fun t => F t r - F t 0) (fun t => G t r - G t 0) hr
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have ha' := Ioo_subset_Icc_self ha
  obtain ⟨b, hb, h₂⟩ := exists_hasDerivAt_eq_slope (G a) (H a) hr
    (fun t ht => (hG a ha' t ht).continuousAt.continuousWithinAt)
    (fun t ht => hG a ha' t (Ioo_subset_Icc_self ht))
  simp only [sub_zero] at h₁ h₂
  have h₁' := (eq_div_iff hr.ne').mp h₁
  have h₂' := (eq_div_iff hr.ne').mp h₂
  refine ⟨a, ha', b, Ioo_subset_Icc_self hb, ?_⟩
  calc
    _ = (G a r - G a 0) * r := by linarith [h₁']
    _ = _ := by rw [← h₂']; ring

theorem mixedPartials : mixedPartialsType := by
  intro E _ _ U f fu fv fuv fvu u v hU hfU hfV hUV hVU hcUV hcVU x hx
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  let P (w : ℝ × ℝ) := x + w.1 • u + w.2 • v
  have hP : Continuous P :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hP0 : P (0, 0) = x := by simp [P]
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := Metric.continuousWithinAt_iff.mp (hcUV x hx) (ε / 2)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := Metric.continuousWithinAt_iff.mp (hcVU x hx) (ε / 2)
    (half_pos hε)
  have hopen : IsOpen (P ⁻¹' (U ∩ Metric.ball x (min δ₁ δ₂))) :=
    (hU.inter Metric.isOpen_ball).preimage hP
  have hmem : (0, 0) ∈ P ⁻¹' (U ∩ Metric.ball x (min δ₁ δ₂)) := by
    simp [hP0, hx, hδ₁, hδ₂]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0) hmem
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsquare (a b : ℝ) (ha : a ∈ Icc 0 r) (hb : b ∈ Icc 0 r) :
      P (a, b) ∈ U ∩ Metric.ball x (min δ₁ δ₂) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_of_nonneg ha.1, abs_of_nonneg hb.1, max_lt_iff]
    exact ⟨ha.2.trans_lt (half_lt_self hρ), hb.2.trans_lt (half_lt_self hρ)⟩
  have hswap (a b : ℝ) : P (a, b) = x + b • v + a • u := by
    simp only [P, add_right_comm x]
  obtain ⟨a, ha, b, hb, h₁⟩ :=
    rectangleDifference (F := fun a b => f (P (a, b))) (G := fun a b => fu (P (a, b)))
      (H := fun a b => fuv (P (a, b))) hr
      (fun a ha b hb => by
        simp only [hswap]
        exact lineParameterDeriv (hswap a b ▸ hfU _ (hsquare a b ha hb).1))
      (fun a ha b hb => lineParameterDeriv (hUV _ (hsquare a b ha hb).1))
  obtain ⟨c, hc, d, hd, h₂⟩ :=
    rectangleDifference (F := fun b a => f (P (a, b))) (G := fun b a => fv (P (a, b)))
      (H := fun b a => fvu (P (a, b))) hr
      (fun b hb a ha => lineParameterDeriv (hfV _ (hsquare a b ha hb).1))
      (fun b hb a ha => by
        simp only [hswap]
        exact lineParameterDeriv (hswap a b ▸ hVU _ (hsquare a b ha hb).1))
  have heq : fuv (P (a, b)) = fvu (P (d, c)) := by
    apply mul_left_cancel₀ (mul_ne_zero hr.ne' hr.ne')
    linarith [h₁, h₂]
  have h₃ := hnear₁ (hsquare a b ha hb).1
    ((hsquare a b ha hb).2.trans_le (min_le_left δ₁ δ₂))
  have h₄ := hnear₂ (hsquare d c hd hc).1
    ((hsquare d c hd hc).2.trans_le (min_le_right δ₁ δ₂))
  rw [heq, dist_comm] at h₃
  exact (dist_triangle (fuv x) (fvu (P (d, c))) (fvu x)).trans
    (by linarith)

private theorem coordinateLineDeriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i : Fin d}
    {x : Fin d → ℝ} {c : ℝ}
    (hf : HasDerivAt (fun t => f (Function.update x i t)) c (x i)) :
    HasLineDerivAt ℝ f c x (Pi.single i 1) := by
  have ht : HasDerivAt (fun t : ℝ => f (Function.update x i t)) c (0 + x i) := by
    simpa only [zero_add] using hf
  change HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1)) c 0
  convert ht.comp_add_const 0 (x i) using 1
  ext t
  congr 1
  ext k
  by_cases hk : k = i
  · subst k
    simp [add_comm]
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

theorem coordinateMixedPartials : coordinateMixedPartialsType := by
  intro d U f fi fj fij fji i j hU hi hj hij hji hcij hcji
  exact mixedPartials U f fi fj fij fji (Pi.single i 1) (Pi.single j 1) hU
    (fun x hx => coordinateLineDeriv (hi x hx)) (fun x hx => coordinateLineDeriv (hj x hx))
    (fun x hx => coordinateLineDeriv (hij x hx)) (fun x hx => coordinateLineDeriv (hji x hx))
    hcij hcji

theorem stepIntegral : stepIntegralType := by
  intro n p c hp
  unfold stepSum
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (hp (Nat.le_succ i)), smul_eq_mul]
  · intro i _
    exact (integrableOn_const (measure_Ioc_lt_top (μ := volume).ne)).integrable_indicator measurableSet_Ioc

theorem darbouxBounds : darbouxBoundsType := by
  intro f n p l u hp hf he
  have hcell (i : ℕ) (hi : i < n) :
      Icc (p i) (p (i + 1)) ⊆ Icc (p 0) (p n) :=
    Icc_subset_Icc (hp (Nat.zero_le i)) (hp (Nat.succ_le_of_lt hi))
  have hfi (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i + 1)) :=
    (hf.mono (hcell i hi)).intervalIntegrable_of_Icc (hp (Nat.le_succ i))
  rw [← intervalIntegral.sum_integral_adjacent_intervals hfi]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on (hp (Nat.le_succ i)) intervalIntegrable_const
      (hfi i (Finset.mem_range.mp hi))
      (fun x hx => (he i (Finset.mem_range.mp hi)).1.2 (mem_image_of_mem f hx))
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on (hp (Nat.le_succ i))
      (hfi i (Finset.mem_range.mp hi)) intervalIntegrable_const
      (fun x hx => (he i (Finset.mem_range.mp hi)).2.2 (mem_image_of_mem f hx))

theorem darbouxApproximation : darbouxApproximationType := by
  classical
  intro a b f hab hf ε hε
  let η := ε / (b - a + 1)
  have hlength : 0 ≤ b - a := sub_nonneg.mpr hab
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : 0 < (n : ℝ) := (div_nonneg hlength hδ.le).trans_lt hn
  let w := (b - a) / (n : ℝ)
  have hw0 : 0 ≤ w := div_nonneg hlength hn0.le
  have hwδ : w < δ := by
    apply (div_lt_iff₀ hn0).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hn
  let p (i : ℕ) := a + (i : ℝ) * w
  have hp : Monotone p := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hw0) a
  have hp0 : p 0 = a := by simp [p]
  have hpn : p n = b := by
    dsimp [p, w]
    rw [mul_div_cancel₀ _ hn0.ne']
    ring
  have hcell (i : ℕ) (hi : i < n) : Icc (p i) (p (i + 1)) ⊆ Icc a b := by
    rw [← hp0, ← hpn]
    exact Icc_subset_Icc (hp (Nat.zero_le i)) (hp (Nat.succ_le_of_lt hi))
  have hExt (i : ℕ) :
      ∃ x ∈ Icc (p i) (p (i + 1)), ∃ y ∈ Icc (p i) (p (i + 1)),
        i < n → IsMinOn f (Icc (p i) (p (i + 1))) x ∧
          IsMaxOn f (Icc (p i) (p (i + 1))) y := by
    by_cases hi : i < n
    · obtain ⟨_, _, x, hx, y, hy, hxy⟩ :=
        continuousInterval (p i) (p (i + 1)) f (hp (Nat.le_succ i)) (hf.mono (hcell i hi))
      exact ⟨x, hx, y, hy, fun _ => ⟨fun _ hz => (hxy _ hz).1, fun _ hz => (hxy _ hz).2⟩⟩
    · have hx := left_mem_Icc.mpr (hp (Nat.le_succ i))
      exact ⟨p i, hx, p i, hx, fun h => (hi h).elim⟩
  choose x hx y hy hxy using hExt
  let l i := f (x i)
  let u i := f (y i)
  refine ⟨n, p, l, u, hp, hp0, hpn, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨mem_image_of_mem f (hx i), ?_⟩, ⟨mem_image_of_mem f (hy i), ?_⟩⟩
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact (hxy i hi).1 ht
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact (hxy i hi).2 ht
  · have hosc (i : ℕ) (hi : i < n) : u i - l i ≤ η := by
      have hwidth : p (i + 1) - p i = w := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        ring
      have hd : dist (y i) (x i) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hx' := hx i
        have hy' := hy i
        exact ⟨by linarith [hx'.1, hx'.2, hy'.1, hy'.2], by linarith [hx'.1, hx'.2, hy'.1, hy'.2]⟩
      have h := hclose _ (hcell i hi (hy i)) _ (hcell i hi (hx i)) hd
      exact ((abs_lt.mp (by simpa only [Real.dist_eq] using h)).2).le
    calc
      stepSum n p u - stepSum n p l
          = ∑ i ∈ Finset.range n, (p (i + 1) - p i) * (u i - l i) := by
            simp only [stepSum, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ Finset.range n, (p (i + 1) - p i) * η :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hosc i (Finset.mem_range.mp hi))
            (sub_nonneg.mpr (hp (Nat.le_succ i)))
      _ = (b - a) * η := by rw [← Finset.sum_mul, Finset.sum_range_sub, hp0, hpn]
      _ < ε := by
        have hηeq : η * (b - a + 1) = ε := (div_mul_cancel₀ _ (by linarith))
        nlinarith

theorem darbouxAgreement : darbouxAgreementType := by
  intro a b f hab hf
  dsimp only
  have hbounds (n : ℕ) (p l u : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = a)
      (hb : p n = b) (he : cellExtrema f n p l u) :
      stepSum n p l ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ stepSum n p u := by
    have hc : ContinuousOn f (Icc (p 0) (p n)) := by rwa [ha, hb]
    simpa only [ha, hb] using darbouxBounds f n p l u hp hc he
  constructor
  · refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨n, p, l, u, hp, ha, hb, he, rfl⟩ := hz
      exact (hbounds n p l u hp ha hb he).1
    · intro z hz
      by_contra! h
      obtain ⟨n, p, l, u, hp, ha, hb, he, hgap⟩ :=
        darbouxApproximation a b f hab hf ((∫ x in a..b, f x) - z) (sub_pos.mpr h)
      have hlo : stepSum n p l ≤ z := hz ⟨n, p, l, u, hp, ha, hb, he, rfl⟩
      linarith [(hbounds n p l u hp ha hb he).2]
  · refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨n, p, l, u, hp, ha, hb, he, rfl⟩ := hz
      exact (hbounds n p l u hp ha hb he).2
    · intro z hz
      by_contra! h
      obtain ⟨n, p, l, u, hp, ha, hb, he, hgap⟩ :=
        darbouxApproximation a b f hab hf (z - ∫ x in a..b, f x) (sub_pos.mpr h)
      have hhi : z ≤ stepSum n p u := hz ⟨n, p, l, u, hp, ha, hb, he, rfl⟩
      linarith [(hbounds n p l u hp ha hb he).1]

end OrdinaryV89.ApCalculus

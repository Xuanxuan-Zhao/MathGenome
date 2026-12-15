import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMarkChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.CodingMarkChange

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
open CodingVersionsSpec CodingMarkChangeSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

theorem goodPoints : GoodPoints := by
  intro Ω _ P O H
  filter_upwards [CodingVersions.riskComparisons O H] with y hy
  exact ⟨(hy 0).1, (hy 0).2.1, fun _ _ hab => ((hy 0).2.2.1 _ _ hab).1⟩

private def affine (a b : ℤ → ℝ) (x : ℝ) (i : ℤ) : ℝ := a i + b i * x

open scoped Classical in
open private score_nonneg from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions in
private theorem updateScore (H : ℕ) (C₀ : ℝ) (p : pool H C₀)
    (w : Marks H C₀) (y : Ω) :
    let a := positionScore P H C₀ (Function.update w p 0) y
    let b := fun i : ℤ => if ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
      then (1 : ℝ) else 0
    (∀ x i, positionScore P H C₀ (Function.update w p x) y i = affine a b x i) ∧
    (∀ i, b i = 0 ∨ b i = 1) ∧
    ((∀ q ≠ p, 0 ≤ w q) → ∀ i, 0 ≤ a i) := by
  classical
  dsimp only
  refine ⟨?_, fun i => by split <;> simp, ?_⟩
  · intro x i
    unfold affine positionScore score
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    have he : (∑ q ∈ Finset.univ.erase p,
        ((if ProfiniteInt.Divides q.val.val (P.z y + (i : ProfiniteInt))
          then Function.update w p x q else 0) +
          ((valuationNat q.val (P.z y + (i : ProfiniteInt)) - 1 : ℕ) : ℝ))) =
        ∑ q ∈ Finset.univ.erase p,
          ((if ProfiniteInt.Divides q.val.val (P.z y + (i : ProfiniteInt))
          then Function.update w p 0 q else 0) +
          ((valuationNat q.val (P.z y + (i : ProfiniteInt)) - 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [he]
    simp only [Function.update_self]
    split <;> simp_all
  · intro hw i
    apply score_nonneg
    intro q
    by_cases h : q = p
    · subst q
      simp
    · simpa [Function.update_of_ne h] using hw q h

private def profile (W : Finset ℤ) (R : Finset ℤ → ℝ) (f : ℝ → ℤ → ℝ)
    (x s : ℝ) : ℝ := R (W.filter fun i => s ≤ f x i)

private theorem profile_mono (W : Finset ℤ) {R : Finset ℤ → ℝ} (hR : Antitone R)
    (f : ℝ → ℤ → ℝ) (x : ℝ) : Monotone (profile W R f x) :=
  fun _ _ h => hR (Finset.monotone_filter_right W fun _ _ hi => h.trans hi)

/-- A horizontal shift of the threshold by the mark increment bounds the change in area. -/
private theorem integral_profile_lipschitz (W : Finset ℤ) {R : Finset ℤ → ℝ}
    (hR : Antitone R) (hb : ∀ A, R A ∈ Set.Icc (0 : ℝ) 1) (a b : ℤ → ℝ)
    (hslope : ∀ i, b i = 0 ∨ b i = 1) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzWith 1 (fun x => ∫ s in (0 : ℝ)..T, profile W R (affine a b) x s) := by
  let g := profile W R (affine a b)
  have hg (x : ℝ) : Monotone (g x) := profile_mono W hR _ x
  have hb' (x s : ℝ) : g x s ∈ Set.Icc (0 : ℝ) 1 := hb _
  have horder (x y : ℝ) (hxy : x ≤ y) :
      0 ≤ (∫ s in (0 : ℝ)..T, g x s) - (∫ s in (0 : ℝ)..T, g y s) ∧
      (∫ s in (0 : ℝ)..T, g x s) - (∫ s in (0 : ℝ)..T, g y s) ≤ y - x := by
    let d := y - x
    have hd : 0 ≤ d := sub_nonneg.mpr hxy
    have hs (i : ℤ) : affine a b x i ≤ affine a b y i ∧
        affine a b y i ≤ affine a b x i + d := by
      rcases hslope i with hi | hi <;> simpa [affine, hi, d] using hxy
    have hl (s : ℝ) : g y s ≤ g x s :=
      hR (Finset.monotone_filter_right W fun i _ hi => hi.trans (hs i).1)
    have hu (s : ℝ) : g x (s - d) ≤ g y s :=
      hR (Finset.monotone_filter_right W fun i _ hi => by linarith [(hs i).2])
    have hle := intervalIntegral.integral_mono_on (μ := volume) hT (hg y).intervalIntegrable
      (hg x).intervalIntegrable (fun s _ => hl s)
    have hshift := intervalIntegral.integral_mono_on (μ := volume) hT
      ((hg x).comp (show Monotone (fun s : ℝ => s - d) from
        fun _ _ h => sub_le_sub_right h d)).intervalIntegrable
      (hg y).intervalIntegrable (fun s _ => hu s)
    change (∫ s in (0 : ℝ)..T, g x (s - d)) ≤ _ at hshift
    rw [intervalIntegral.integral_comp_sub_right, zero_sub] at hshift
    have hleft := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg x).intervalIntegrable (a := -d) (b := 0))
      ((hg x).intervalIntegrable (a := 0) (b := T))
    have hright := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg x).intervalIntegrable (a := -d) (b := T - d))
      ((hg x).intervalIntegrable (a := T - d) (b := T))
    have hn := intervalIntegral.integral_nonneg (μ := volume) (by linarith : -d ≤ 0)
      (fun s _ => (hb' x s).1)
    have hlast := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : T - d ≤ T) (hg x).intervalIntegrable
      (intervalIntegrable_const (c := (1 : ℝ))) (fun s _ => (hb' x s).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hlast
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |(∫ s in (0 : ℝ)..T, g x s) - (∫ s in (0 : ℝ)..T, g y s)| ≤
    (1 : ℝ) * |x - y|
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (horder x y h).1, abs_of_nonpos (sub_nonpos.mpr h), one_mul]
    linarith [(horder x y h).2]
  · rw [abs_sub_comm, abs_of_nonneg (horder y x h).1,
      abs_of_nonneg (sub_nonneg.mpr h), one_mul]
    exact (horder y x h).2

private theorem area_lipschitz (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (p : pool H C₀) (y : Ω) (hy : GoodPoint O H y) (ξ t : ℝ) (w : Marks H C₀) :
    LipschitzWith 1 (fun x : ℝ => integratedRisk O H C₀ (Function.update w p x) y ξ t) := by
  classical
  obtain ⟨he, hb, _⟩ := updateScore (P := P) H C₀ p w y
  simp only [integratedRisk, risk, revealedIndices, he]
  exact integral_profile_lipschitz _ hy.2.2 hy.1 _ _ hb (le_max_right _ _)

theorem continuousMarkChange : ContinuousMarkChange := by
  intro Ω _ P O H C₀ p y hy ξ t w
  exact (area_lipschitz O H C₀ p y hy ξ t w).continuous

open scoped Classical in
private def drop (W : Finset ℤ) (R : Finset ℤ → ℝ) (f : ℤ → ℝ) (s : ℝ) : ℝ :=
  R (W.filter (fun i => s < f i)) - R (W.filter (fun i => s ≤ f i))

private theorem drop_nonneg (W : Finset ℤ) {R : Finset ℤ → ℝ} (hR : Antitone R)
    (f : ℤ → ℝ) (s : ℝ) : 0 ≤ drop W R f s :=
  sub_nonneg.mpr (hR (Finset.monotone_filter_right W fun _ _ h => h.le))

open private sum_level_drops sum_below_drops from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem drop_sums (W : Finset ℤ) (R : Finset ℤ → ℝ) (f : ℤ → ℝ) :
    (∑ s ∈ W.image f, drop W R f s) = R ∅ - R W ∧
    ∀ t : ℝ, (∑ s ∈ (W.image f).filter (· < t), drop W R f s) =
      R (W.filter (fun i => t ≤ f i)) - R W := by
  classical
  let F := fun S : Finset ℝ => R (W.filter (fun i => f i ∈ S))
  have hfilter (q : ℝ → Prop) [DecidablePred q] :
      (W.filter fun i => f i ∈ (W.image f).filter q) = W.filter (fun i => q (f i)) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem _ h.1, h.2⟩⟩
  have hcover : W.filter (fun i => f i ∈ W.image f) = W := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ h⟩⟩
  constructor
  · simpa only [F, hfilter, hcover, Finset.notMem_empty, Finset.filter_false, drop]
      using sum_level_drops (W.image f) F
  · intro t
    simpa only [F, hfilter, hcover, drop] using sum_below_drops (W.image f) F t

open private integral_step from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions in
private theorem area_formula (W : Finset ℤ) {R : Finset ℤ → ℝ} (hR : Antitone R)
    (hW : R W = 0) (f : ℤ → ℝ) (hf : ∀ i ∈ W, 0 ≤ f i) (t : ℝ) :
    (∫ s in (0 : ℝ)..max t 0, R (W.filter (fun i => s ≤ f i))) =
      ∑ s ∈ W.image f, drop W R f s * max (t - s) 0 := by
  classical
  have he (s : ℝ) :
      R (W.filter (fun i => s ≤ f i)) =
        ∑ r ∈ W.image f, if r < s then drop W R f r else 0 := by
    rw [← Finset.sum_filter, (drop_sums W R f).2, hW, sub_zero]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [integral_step _ _ _ (hf i hi) (le_max_right _ _)]
    congr 1
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_right (by linarith [hf i hi] : 0 - f i ≤ 0),
        max_eq_right (by linarith [hf i hi] : t - f i ≤ 0)]
    · rw [max_eq_left ht]
  · intro s hs
    apply Monotone.intervalIntegrable
    intro a b hab
    have hd := drop_nonneg W hR f s
    by_cases ha : s < a
    · simp [ha, ha.trans_le hab]
    · by_cases hb : s < b <;> simp [ha, hb, hd]

open scoped Classical in
/-- The least index in each tied group is the representative used in the charge. -/
private def leaders (W : Finset ℤ) (f : ℤ → ℝ) : Finset ℤ :=
  W.filter fun i => ∀ j ∈ W, f j = f i → i ≤ j

private theorem sum_levels_eq_sum_leaders (W : Finset ℤ) (f : ℤ → ℝ) (g : ℝ → ℝ) :
    (∑ s ∈ W.image f, g s) = ∑ i ∈ leaders W f, g (f i) := by
  classical
  symm
  apply Finset.sum_nbij f
  · exact fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
  · intro i hi j hj he
    exact le_antisymm ((Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).1 he.symm)
      ((Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).1 he)
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    let S := W.filter (fun j => f j = f i)
    have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hm := Finset.mem_filter.mp (S.min'_mem hn)
    refine ⟨S.min' hn, Finset.mem_filter.mpr ⟨hm.1, ?_⟩, hm.2⟩
    intro j hj he
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, he.trans hm.2⟩)
  · simp

open scoped Classical in
private theorem cost_as_sum (O : Observable P) (H : ℕ) (C₀ : ℝ) (p : pool H C₀)
    (w : Marks H C₀) (y : Ω) (ξ : ℝ) :
    let W := window P H y ξ
    let f := positionScore P H C₀ w y
    let R := fun A => finiteRisk O H 0 A y
    markCost O H C₀ w p y ξ = ∑ i ∈ leaders W f,
      if 0 < w p ∧ ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
        then drop W R f (f i) else 0 := by
  classical
  dsimp only
  unfold markCost
  rw [Finset.sum_filter]
  change (∑ s ∈ (window P H y ξ).image (positionScore P H C₀ w y), _) = _
  rw [sum_levels_eq_sum_leaders]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_filter.mp hi
  have hin : i ∈ scoreGroup P H C₀ w y ξ (positionScore P H C₀ w y i) :=
    Finset.mem_filter.mpr ⟨hi'.1, rfl⟩
  have hn : (scoreGroup P H C₀ w y ξ (positionScore P H C₀ w y i)).Nonempty := ⟨i, hin⟩
  have hm : (scoreGroup P H C₀ w y ξ (positionScore P H C₀ w y i)).min' hn = i := by
    apply le_antisymm (Finset.min'_le _ _ hin)
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hn)
    exact hi'.2 _ hmin.1 hmin.2
  simp [groupPrimes, hn, hm, riskDrop, drop, revealedIndices]

private theorem affine_continuous (a b : ℤ → ℝ) (i : ℤ) :
    Continuous (fun x => affine a b x i) :=
  continuous_const.add (continuous_const.mul continuous_id)

private theorem affine_order_eventually (W : Finset ℤ) (a b : ℤ → ℝ) (x : ℝ)
    (hx : ∀ i ∈ W, ∀ j ∈ W, affine a b x i = affine a b x j → b i = b j) :
    ∀ᶠ v in 𝓝 x, ∀ i ∈ W, ∀ j ∈ W,
      (affine a b v i < affine a b v j ↔ affine a b x i < affine a b x j) := by
  simp only [eventually_all_finset]
  intro i hi j hj
  rcases lt_trichotomy (affine a b x i) (affine a b x j) with h | h | h
  · filter_upwards [(affine_continuous a b i).continuousAt.eventually_lt
      (affine_continuous a b j).continuousAt h] with v hv using iff_of_true hv h
  · have hb := hx i hi j hj h
    have ha : a i = a j := by dsimp [affine] at h; rw [hb] at h; linarith
    exact Eventually.of_forall (fun v => by simp [affine, ha, hb])
  · filter_upwards [(affine_continuous a b j).continuousAt.eventually_lt
      (affine_continuous a b i).continuousAt h] with v hv using iff_of_false hv.not_gt h.not_gt

private theorem cutoff_derivative (a b x t : ℝ) (h : b = 0 ∨ a + b * x ≠ t) :
    HasDerivAt (fun v => max (t - (a + b * v)) 0)
      (if a + b * x < t then -b else 0) x := by
  rcases h with rfl | h
  · simpa using (hasDerivAt_const x (max (t - a) 0))
  have hc : Continuous (fun v : ℝ => a + b * v) :=
    continuous_const.add (continuous_const.mul continuous_id)
  by_cases hlt : a + b * x < t
  · simp only [ite_eq_left hlt]
    have hd : HasDerivAt (fun v => t - (a + b * v)) (-b) x := by
      simpa using (hasDerivAt_const x t).fun_sub ((hasDerivAt_const x a).fun_add
        ((hasDerivAt_id x).const_mul b))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with v hv
    exact max_eq_left (sub_nonneg.mpr hv.le)
  · have hgt : t < a + b * x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
    simp only [ite_eq_right hlt]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hgt] with v hv
    exact max_eq_right (sub_nonpos.mpr hv.le)

/-- Where strict score comparisons persist, the drops are constant locally. -/
private theorem area_derivative (W : Finset ℤ) {R : Finset ℤ → ℝ} (hR : Antitone R)
    (hW : R W = 0) (a b : ℤ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {x t : ℝ} (hx : 0 < x)
    (htie : ∀ i ∈ W, ∀ j ∈ W, affine a b x i = affine a b x j → b i = b j)
    (hcut : ∀ i ∈ W, b i = 0 ∨ affine a b x i ≠ t) :
    let f := affine a b
    HasDerivAt (fun v => ∫ s in (0 : ℝ)..max t 0, profile W R f v s)
      (∑ i ∈ leaders W (f x), drop W R (f x) (f x i) *
        (if f x i < t then -b i else 0)) x := by
  classical
  dsimp only
  let f := affine a b
  let g := fun i v => drop W R (f x) (f x i) * max (t - f v i) 0
  have hd (i : ℤ) (hi : i ∈ leaders W (f x)) :
      HasDerivAt (g i) (drop W R (f x) (f x i) * (if f x i < t then -b i else 0)) x :=
    (cutoff_derivative (a i) (b i) x t (hcut i (Finset.mem_filter.mp hi).1)).const_mul _
  apply (HasDerivAt.fun_sum hd).congr_of_eventuallyEq
  filter_upwards [affine_order_eventually W a b x htie,
    Ioi_mem_nhds hx] with v ho hv
  have hV (i : ℤ) : 0 ≤ f v i := add_nonneg (ha i) (mul_nonneg (hb i) hv.le)
  have hle (i j : ℤ) (hi : i ∈ W) (hj : j ∈ W) : f v i ≤ f v j ↔ f x i ≤ f x j := by
    simpa only [not_lt] using not_congr (ho j hj i hi)
  have heq (i j : ℤ) (hi : i ∈ W) (hj : j ∈ W) : f v i = f v j ↔ f x i = f x j := by
    simp only [le_antisymm_iff, hle i j hi hj, hle j i hj hi]
  have hleaders : leaders W (f v) = leaders W (f x) := by
    ext i
    simp only [leaders, Finset.mem_filter]
    exact and_congr_right fun hi => by
      constructor <;> intro h j hj hjEq
      · exact h j hj ((heq j i hj hi).mpr hjEq)
      · exact h j hj ((heq j i hj hi).mp hjEq)
  have hdr (i : ℤ) (hi : i ∈ W) : drop W R (f v) (f v i) = drop W R (f x) (f x i) := by
    have h₁ : W.filter (fun j => f v i < f v j) = W.filter (fun j => f x i < f x j) := by
      ext j
      simp only [Finset.mem_filter]
      exact and_congr_right (ho i hi j)
    have h₂ : W.filter (fun j => f v i ≤ f v j) = W.filter (fun j => f x i ≤ f x j) := by
      ext j
      simp only [Finset.mem_filter]
      exact and_congr_right (hle i j hi)
    simp only [drop, h₁, h₂]
  change (∫ s in (0 : ℝ)..max t 0, R (W.filter (fun i => s ≤ f v i))) = _
  rw [area_formula W hR hW (f v) (fun i _ => hV i), sum_levels_eq_sum_leaders, hleaders]
  exact Finset.sum_congr rfl fun i hi => by rw [hdr i (Finset.mem_filter.mp hi).1]

private theorem no_crossings_ae (a b : ℤ → ℝ) (t : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (∀ i j, affine a b x i = affine a b x j → b i = b j) ∧
      (∀ i, b i = 0 ∨ affine a b x i ≠ t) := by
  apply (ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))).and
       (ae_all_iff.mpr (fun i => ?_))
  · by_cases hij : b i = b j
    · exact ae_of_all _ (fun _ _ => hij)
    · filter_upwards [volume.ae_ne ((a j - a i) / (b i - b j))] with x hx he
      exact False.elim (hx ((eq_div_iff (sub_ne_zero.mpr hij)).mpr (by
        dsimp [affine] at he
        linarith only [he, mul_sub x (b i) (b j), mul_comm x (b i), mul_comm x (b j)])))
  · by_cases hi : b i = 0
    · exact ae_of_all _ (fun _ => Or.inl hi)
    · filter_upwards [volume.ae_ne ((t - a i) / b i)] with x hx
      refine Or.inr fun he => hx ((eq_div_iff hi).mpr ?_)
      dsimp [affine] at he
      linarith [mul_comm x (b i)]

private theorem measurable_fixed_filter {X : Type*} [MeasurableSpace X] (W : Finset ℤ)
    (q : ℤ → X → Prop) [∀ i, DecidablePred (q i)]
    (hq : ∀ i ∈ W, MeasurableSet {x | q i x}) :
    Measurable (fun x => W.filter (fun i => q i x)) := by
  rw [measurable_finset_iff]
  intro i
  by_cases hi : i ∈ W
  · simpa [Finset.mem_filter, hi] using hq i hi
  · simp [Finset.mem_filter, hi]

private theorem measurable_fixed_score (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (y : Ω) (i : ℤ) : Measurable (fun w => positionScore P H C₀ w y i) := by
  classical
  unfold positionScore score
  apply Finset.measurable_sum
  intro q _
  by_cases h : ProfiniteInt.Divides q.val.val (P.z y + (i : ProfiniteInt))
  · simpa only [ite_eq_left h] using (measurable_pi_apply q).fun_add measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

open private measurable_from_finset from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem measurable_fixed_area (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (y : Ω) (ξ t : ℝ) : Measurable (fun w => integratedRisk O H C₀ w y ξ t) := by
  classical
  have hm (i : ℤ) : Measurable (fun x : Marks H C₀ × ℝ =>
      positionScore P H C₀ x.1 y i) := (measurable_fixed_score P H C₀ y i).comp measurable_fst
  have hA : Measurable (fun x : Marks H C₀ × ℝ => revealedIndices P H C₀ x.1 y ξ x.2) :=
    measurable_fixed_filter _ _ (fun i _ => measurableSet_le measurable_snd (hm i))
  have h := measurable_from_finset _ hA (fun A (_ : Marks H C₀ × ℝ) => finiteRisk O H 0 A y)
    (fun _ => measurable_const)
  simp only [integratedRisk, intervalIntegral.integral_of_le (le_max_right t 0), risk]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_fixed_cost (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (p : pool H C₀) (y : Ω) (ξ : ℝ) : Measurable (fun w => markCost O H C₀ w p y ξ) := by
  classical
  let W := window P H y ξ
  let f := fun w i => positionScore P H C₀ w y i
  let R := fun A => finiteRisk O H 0 A y
  let Q := fun (w : Marks H C₀) (i : ℤ) => 0 < w p ∧ ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
  have hm (i : ℤ) : Measurable (fun w => f w i) := measurable_fixed_score P H C₀ y i
  have hl : Measurable (fun w => leaders W (f w)) := by
    apply measurable_fixed_filter
    intro i hi
    simp only [Set.ofPred_forall]
    apply W.measurableSet_biInter
    intro j hj
    by_cases hij : i ≤ j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (hm j) (hm i)).compl
  have hd (i : ℤ) : Measurable (fun w => drop W R (f w) (f w i)) := by
    apply Measurable.sub
    · exact measurable_from_finset _
        (measurable_fixed_filter W _ (fun j _ => measurableSet_lt (hm i) (hm j)))
        (fun A (_ : Marks H C₀) => R A) (fun _ => measurable_const)
    · exact measurable_from_finset _
        (measurable_fixed_filter W _ (fun j _ => measurableSet_le (hm i) (hm j)))
        (fun A (_ : Marks H C₀) => R A) (fun _ => measurable_const)
  have hq (i : ℤ) : MeasurableSet {w | Q w i} := by
    by_cases hi : ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
    · simpa [Q, hi] using measurableSet_lt (f := fun _ : Marks H C₀ => (0 : ℝ))
        measurable_const (measurable_pi_apply p)
    · simp [Q, hi]
  simp_rw [cost_as_sum]
  exact measurable_from_finset _ hl _ (fun A =>
    Finset.measurable_sum A fun i _ => (hd i).ite (hq i) measurable_const)

private theorem area_bounds (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (y : Ω) (hy : GoodPoint O H y) (ξ t : ℝ) (w : Marks H C₀) :
    integratedRisk O H C₀ w y ξ t ∈ Set.Icc 0 (max t 0) := by
  have hm : Monotone (risk O H C₀ w y ξ) := by
    intro s r hs
    exact hy.2.2 (Finset.monotone_filter_right _ fun _ _ h => hs.trans h)
  refine ⟨intervalIntegral.integral_nonneg (le_max_right _ _) (fun _ _ => (hy.1 _).1), ?_⟩
  have hb := intervalIntegral.integral_mono_on (μ := volume) (le_max_right t 0)
    hm.intervalIntegrable (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => (hy.1 _).2)
  simpa [integratedRisk] using hb

private theorem cost_bounds (O : Observable P) (H : ℕ) (C₀ : ℝ) (p : pool H C₀)
    (y : Ω) (hy : GoodPoint O H y) (ξ : ℝ) (w : Marks H C₀) :
    markCost O H C₀ w p y ξ ∈ Set.Icc 0 1 := by
  classical
  unfold markCost
  have hn (s : ℝ) : 0 ≤ riskDrop O H C₀ w 0 y ξ s :=
    drop_nonneg _ hy.2.2 _ _
  refine ⟨Finset.sum_nonneg (fun s _ => hn s), ?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun s _ _ => hn s)).trans ?_
  change (∑ s ∈ (window P H y ξ).image (positionScore P H C₀ w y),
    drop _ (fun A => finiteRisk O H 0 A y) _ s) ≤ 1
  rw [(drop_sums _ _ _).1]
  linarith [(hy.1 ∅).2, (hy.1 (window P H y ξ)).1]

private theorem cost_update_zero (O : Observable P) (H : ℕ) (C₀ : ℝ) (p : pool H C₀)
    (y : Ω) (ξ : ℝ) (w : Marks H C₀) :
    markCost O H C₀ (Function.update w p 0) p y ξ = 0 := by
  classical
  simp [cost_as_sum]

open private score_mono_marks from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions in
private theorem area_update_antitone (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (p : pool H C₀) (y : Ω) (hy : GoodPoint O H y) (ξ t : ℝ) (w : Marks H C₀) :
    Antitone (fun x => integratedRisk O H C₀ (Function.update w p x) y ξ t) := by
  classical
  intro x x' hxx
  have hw : Function.update w p x ≤ Function.update w p x' := by
    intro q
    by_cases h : q = p <;> simp [Function.update, h, hxx]
  have hi (v : Marks H C₀) : Monotone (risk O H C₀ v y ξ) :=
    profile_mono _ hy.2.2 (fun (_ : ℝ) => positionScore P H C₀ v y) 0
  apply intervalIntegral.integral_mono_on (le_max_right _ _)
    (hi _).intervalIntegrable (hi _).intervalIntegrable
  intro s _
  exact hy.2.2 (Finset.monotone_filter_right _ fun i _ hs =>
    hs.trans (score_mono_marks P H C₀ y i hw))

private theorem endpoint_charge (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (p : pool H C₀) (y : Ω) (hy : GoodPoint O H y) (ξ t : ℝ) (w : Marks H C₀)
    (hw : ∀ q ≠ p, 0 ≤ w q) (hH : 0 < H) (hu : 0 < P.u y) (hξ : ξ ∈ Set.Ico 0 1) :
    let h := fun x => integratedRisk O H C₀ (Function.update w p x) y ξ t
    let D := fun x => markCost O H C₀ (Function.update w p x) p y ξ
    h 0 - h 1 ≤ ∫ x, D x ∂uniformUnit := by
  classical
  dsimp only
  let h := fun x => integratedRisk O H C₀ (Function.update w p x) y ξ t
  let D := fun x => markCost O H C₀ (Function.update w p x) p y ξ
  let W := window P H y ξ
  let R := fun A => finiteRisk O H 0 A y
  let a := positionScore P H C₀ (Function.update w p 0) y
  let b := fun i : ℤ => if ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
    then (1 : ℝ) else 0
  obtain ⟨he, hb, ha⟩ := updateScore (P := P) H C₀ p w y
  have hW : R W = 0 := hy.2.1 _ (CodingRisk.zero_mem_window P H y ξ hH hu hξ)
  have ha' : ∀ i, 0 ≤ a i := ha hw
  have hb' : ∀ i, 0 ≤ b i := fun i => by
    rcases hb i with hi | hi <;> simp [b, hi]
  have hLip : LipschitzWith 1 h := area_lipschitz O H C₀ p y hy ξ t w
  have hAC : AbsolutelyContinuousOnInterval h 0 1 :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hcomp : ∀ᵐ x ∂uniformUnit, -deriv h x ≤ D x := by
    have hn := ae_restrict_of_ae (s := Set.Ioo (0 : ℝ) 1) (no_crossings_ae a b t)
    filter_upwards [hn, ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))]
      with x hx hxmem
    have hxpos : 0 < x := hxmem.1
    let f := affine a b x
    have hd := area_derivative W hy.2.2 hW a b ha' hb' hxpos
      (fun i _ j _ => hx.1 i j) (fun i _ => hx.2 i)
    have hdf : HasDerivAt h
        (∑ i ∈ leaders W f, drop W R f (f i) * (if f i < t then -b i else 0)) x := by
      simpa only [h, integratedRisk, risk, revealedIndices, he, profile, W, R, f] using hd
    rw [hdf.deriv]
    dsimp only [D]
    rw [cost_as_sum]
    have hf : positionScore P H C₀ (Function.update w p x) y = f := funext (he x)
    simp only [Function.update_self, hxpos, true_and, hf, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 ≤ drop W R f (f i) := drop_nonneg W hy.2.2 f (f i)
    change -(drop W R f (f i) * (if f i < t then -b i else 0)) ≤
      (if ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt)) then drop W R f (f i) else 0)
    by_cases hdiv : ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
    · by_cases hlt : f i < t <;> simp [b, hdiv, hlt, hi]
    · simp [b, hdiv]
  have hmu : Measurable (fun x : ℝ => Function.update w p x) := by
    refine measurable_pi_iff.mpr fun q => ?_
    by_cases h : q = p
    · subst q
      simp only [Function.update_self]
      exact measurable_id
    · simp [Function.update_of_ne h]
  let : IsFiniteMeasure uniformUnit := by unfold uniformUnit; infer_instance
  have hD : Integrable D uniformUnit :=
    (integrable_const (1 : ℝ)).mono
      ((measurable_fixed_cost O H C₀ p y ξ).comp hmu).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (cost_bounds O H C₀ p y hy ξ _).1, norm_one]
        exact (cost_bounds O H C₀ p y hy ξ _).2)
  have hderiv : Integrable (fun x => -deriv h x) uniformUnit := by
    have hi := hAC.intervalIntegrable_deriv.neg
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
    exact hi
  have hm := integral_mono_ae hderiv hD hcomp
  change (∫ x in Set.Ioo (0 : ℝ) 1, -deriv h x) ≤ _ at hm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_neg, hAC.integral_deriv_eq_sub] at hm
  change h 0 - h 1 ≤ ∫ x, D x ∂uniformUnit
  linarith

private instance unitProbability : IsProbabilityMeasure uniformUnit where
  measure_univ := by simp [uniformUnit, Real.volume_Ioo]

private instance upperProbability : IsProbabilityMeasure upperMarkLaw where
  measure_univ := by
    rw [upperMarkLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    change 2 * ENNReal.ofReal (1 - 1 / 2) = 1
    have he : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [he, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private theorem singleMark_support (H : ℕ) (D₀ : ℝ) :
    ∀ᵐ x ∂singleMarkLaw H D₀, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [singleMarkLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · simp [ae_dirac_eq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with x hx
    exact Set.Ioo_subset_Icc_self hx

private theorem split_mark_integral (H : ℕ) (D₀ : ℝ) (f : ℝ → ℝ)
    (hfu : Integrable f uniformUnit) (hθ : markProbability H D₀ ∈ Set.Icc 0 1) :
    (∫ x, f x ∂singleMarkLaw H D₀) =
      (1 - markProbability H D₀) * f 0 + markProbability H D₀ * ∫ x, f x ∂uniformUnit := by
  unfold singleMarkLaw
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac]
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2), ENNReal.toReal_ofReal hθ.1]
    rfl
  · exact (integrable_dirac (by finiteness)).smul_measure (by simp)
  · exact hfu.smul_measure (by simp)

/-- The upper-half law dominates the mixture. Its mean change is bounded by the endpoint fall. -/
private theorem twoMark_integrals (H : ℕ) (D₀ : ℝ) {h D : ℝ → ℝ}
    (hh : Antitone h) (hD : Integrable D uniformUnit) (hD0 : D 0 = 0)
    (hθ : markProbability H D₀ ∈ Set.Ioc 0 1) (hcharge : h 0 - h 1 ≤ ∫ x, D x ∂uniformUnit) :
    0 ≤ (∫ x, h x ∂singleMarkLaw H D₀) - (∫ x, h x ∂upperMarkLaw) ∧
    (∫ x, h x ∂singleMarkLaw H D₀) - (∫ x, h x ∂upperMarkLaw) ≤
      (markProbability H D₀)⁻¹ * ∫ x, D x ∂singleMarkLaw H D₀ := by
  have hu : Integrable h uniformUnit :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      hh.intervalIntegrable
  have hv : Integrable h upperMarkLaw := by
    unfold upperMarkLaw
    apply Integrable.smul_measure _ (by simp)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
      hh.intervalIntegrable
  let := CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  have ho : Integrable h (singleMarkLaw H D₀) := by
    unfold singleMarkLaw
    exact ((integrable_dirac (by finiteness)).smul_measure (by simp)).add_measure
      (hu.smul_measure (by simp))
  have hold : (∫ x, h x ∂uniformUnit) ≤ ∫ x, h x ∂singleMarkLaw H D₀ := by
    rw [split_mark_integral H D₀ h hu ⟨hθ.1.le, hθ.2⟩]
    have hzero : (∫ x, h x ∂uniformUnit) ≤ h 0 := by
      simpa using (integral_mono_ae hu (integrable_const (h 0)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with x hx
        exact hh hx.1.le))
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hzero)]
  have htilt : (∫ x, h x ∂upperMarkLaw) ≤ ∫ x, h x ∂uniformUnit := by
    have he : (∫ x, h x ∂upperMarkLaw) = ∫ x in (0 : ℝ)..1, h ((1 / 2) * x + 1 / 2) := by
      rw [intervalIntegral.integral_comp_mul_add _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
        intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) * 0 + 1 / 2 ≤
          (1 / 2) * 1 + 1 / 2)]
      unfold upperMarkLaw
      rw [integral_smul_measure, integral_Icc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      norm_num
    rw [he]
    change _ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, h x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      ((hh.comp_monotone (show Monotone (fun x : ℝ => 1 / 2 * x + 1 / 2) from
        fun _ _ hxy => by linarith)).intervalIntegrable) hh.intervalIntegrable
    exact fun x hx => hh (by linarith [hx.2])
  have hmax : (∫ x, h x ∂singleMarkLaw H D₀) ≤ h 0 := by
    simpa using integral_mono_ae ho (integrable_const (h 0))
      ((singleMark_support H D₀).mono fun x hx => hh hx.1)
  have hmin : h 1 ≤ ∫ x, h x ∂upperMarkLaw := by
    simpa using integral_mono_ae (integrable_const (h 1)) hv (by
      unfold upperMarkLaw
      apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))] with x hx
      exact hh hx.2)
  constructor
  · exact sub_nonneg.mpr (htilt.trans hold)
  · rw [split_mark_integral H D₀ D hD ⟨hθ.1.le, hθ.2⟩, hD0, mul_zero, zero_add,
      ← mul_assoc, inv_mul_cancel₀ hθ.1.ne', one_mul]
    linarith

private abbrev otherMarks {ι : Type*} (p : ι) := {q : ι // q ≠ p} → ℝ

open scoped Classical in
private def extendMarks {ι : Type*} (p : ι) (v : otherMarks p) : ι → ℝ :=
  fun q => if h : q = p then 0 else v ⟨q, h⟩

private theorem integral_split_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (ν : ι → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    {f : (ι → ℝ) → ℝ} (hf : Integrable f (Measure.pi ν)) :
    (∫ w, f w ∂Measure.pi ν) =
      ∫ v, (∫ x, f (Function.update (extendMarks p v) p x) ∂ν p)
        ∂Measure.pi (fun q : {q // q ≠ p} => ν q) := by
  let : Unique {q : ι // q = p} :=
    ⟨⟨⟨p, rfl⟩⟩, fun q => Subtype.ext q.property⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = p)
  let e₁ := MeasurableEquiv.piUnique (fun _ : {q : ι // q = p} => ℝ)
  let e₂ := e₁.prodCongr (MeasurableEquiv.refl (otherMarks p))
  let E := e.trans e₂
  let ρ := Measure.pi (fun q : {q // q ≠ p} => ν q)
  have h₁ := measurePreserving_piEquivPiSubtypeProd ν (· = p)
  have h₂ := (measurePreserving_piUnique (fun q : {q : ι // q = p} => ν q)).prod
    (MeasurePreserving.id ρ)
  have hF : Fintype.subtypeEq p = Subtype.fintype (fun q => q = p) := Subsingleton.elim _ _
  rw [hF] at h₂
  have hE : MeasurePreserving E (Measure.pi ν) ((ν p).prod ρ) := h₂.comp h₁
  have hreplace (z : ℝ × otherMarks p) :
      E.symm z = Function.update (extendMarks p z.2) p z.1 := by
    ext q
    change (if h : q = p then (e₁.symm z.1) ⟨q, h⟩ else z.2 ⟨q, h⟩) = _
    by_cases h : q = p
    · subst q
      simp [e₁, MeasurableEquiv.piUnique, Equiv.piUnique]
    · simp [h, Function.update_of_ne, extendMarks]
  rw [← hE.symm.integral_comp' f]
  have hi : Integrable (fun z => f (E.symm z)) ((ν p).prod ρ) :=
    hE.symm.integrable_comp_of_integrable hf
  rw [integral_prod_symm _ hi]
  simp only [hreplace]
  congr 2

private theorem integrable_of_interval_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) {c : ℝ}
    (h : ∀ x, f x ∈ Set.Icc 0 c) : Integrable f μ := by
  apply (integrable_const |c|).mono hm.aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_of_nonneg (h x).1, Real.norm_eq_abs, abs_abs]
    exact (h x).2.trans (le_abs_self c))

theorem markChange : MarkChange := by
  classical
  intro Ω _ P O H C₀ D₀ p y hy ξ t hH hu hξ hθ
  dsimp only
  let h := fun w => integratedRisk O H C₀ w y ξ t
  let D := fun w => markCost O H C₀ w p y ξ
  let θ := markProbability H D₀
  let ν := fun _ : pool H C₀ => singleMarkLaw H D₀
  let ν' := fun q : pool H C₀ => if q = p then upperMarkLaw else singleMarkLaw H D₀
  let ρ := Measure.pi (fun q : {q : pool H C₀ // q ≠ p} => singleMarkLaw H D₀)
  let : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  let : ∀ q, IsProbabilityMeasure (ν' q) := fun q => by
    by_cases hq : q = p
    · simpa [ν', hq] using upperProbability
    · simpa [ν', hq] using CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  have mh : Measurable h := measurable_fixed_area O H C₀ y ξ t
  have mD : Measurable D := measurable_fixed_cost O H C₀ p y ξ
  have ih : Integrable h (Measure.pi ν) :=
    integrable_of_interval_bounds mh (area_bounds O H C₀ y hy ξ t)
  have ih' : Integrable h (Measure.pi ν') :=
    integrable_of_interval_bounds mh (area_bounds O H C₀ y hy ξ t)
  have iD : Integrable D (Measure.pi ν) :=
    integrable_of_interval_bounds mD (cost_bounds O H C₀ p y hy ξ)
  refine ⟨ih, ih', iD, ?_⟩
  let A := fun (v : otherMarks p) (x : ℝ) => Function.update (extendMarks p v) p x
  let L := fun v => ∫ x, h (A v x) ∂singleMarkLaw H D₀
  let U := fun v => ∫ x, h (A v x) ∂upperMarkLaw
  let K := fun v => ∫ x, D (A v x) ∂singleMarkLaw H D₀
  have hν' : (fun q : {q : pool H C₀ // q ≠ p} => ν' q) =
      fun _ => singleMarkLaw H D₀ := by
    funext q
    simp [ν', q.property]
  have hsplit := integral_split_coordinate p ν ih
  have hsplit' := integral_split_coordinate p ν' ih'
  rw [hν'] at hsplit'
  simp only [ν', ite_eq_left rfl] at hsplit'
  have hsplitD := integral_split_coordinate p ν iD
  change 0 ≤ (∫ w, h w ∂Measure.pi ν) - (∫ w, h w ∂Measure.pi ν') ∧
    (∫ w, h w ∂Measure.pi ν) - (∫ w, h w ∂Measure.pi ν') ≤
      θ⁻¹ * ∫ w, D w ∂Measure.pi ν
  rw [hsplit, hsplit', hsplitD]
  change 0 ≤ (∫ v, L v ∂ρ) - (∫ v, U v ∂ρ) ∧
    (∫ v, L v ∂ρ) - (∫ v, U v ∂ρ) ≤ θ⁻¹ * ∫ v, K v ∂ρ
  have mA : Measurable (fun z : otherMarks p × ℝ => A z.1 z.2) := by
    refine measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q = p
    · subst q
      simpa only [A, Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : otherMarks p × ℝ → ℝ))
    · simp only [A, Function.update_of_ne hq, extendMarks, dite_eq_right hq]
      exact (measurable_pi_apply (⟨q, hq⟩ : {q : pool H C₀ // q ≠ p})).comp measurable_fst
  have iL : Integrable L ρ :=
    (integrable_of_interval_bounds (mh.comp mA)
      (μ := ρ.prod (singleMarkLaw H D₀)) (fun z => area_bounds O H C₀ y hy ξ t (A z.1 z.2))).integral_prod_left
  have iU : Integrable U ρ :=
    (integrable_of_interval_bounds (mh.comp mA)
      (μ := ρ.prod upperMarkLaw) (fun z => area_bounds O H C₀ y hy ξ t (A z.1 z.2))).integral_prod_left
  have iK : Integrable K ρ :=
    (integrable_of_interval_bounds (mD.comp mA)
      (μ := ρ.prod (singleMarkLaw H D₀)) (fun z => cost_bounds O H C₀ p y hy ξ (A z.1 z.2))).integral_prod_left
  have hv : ∀ᵐ v ∂ρ, ∀ q : {q : pool H C₀ // q ≠ p}, 0 ≤ v q := by
    apply ae_all_iff.mpr
    intro q
    have hpv := measurePreserving_eval (fun _ : {q : pool H C₀ // q ≠ p} =>
      singleMarkLaw H D₀) q
    have hh := (singleMark_support H D₀).mono fun x hx => hx.1
    exact hpv.quasiMeasurePreserving.ae hh
  have hcomp : ∀ᵐ v ∂ρ, 0 ≤ L v - U v ∧ L v - U v ≤ θ⁻¹ * K v := by
    filter_upwards [hv] with v hvv
    have hneg (q : pool H C₀) (hq : q ≠ p) : 0 ≤ extendMarks p v q := by
      simpa [extendMarks, hq] using hvv ⟨q, hq⟩
    have hmono : Antitone (fun x => h (A v x)) :=
      area_update_antitone O H C₀ p y hy ξ t (extendMarks p v)
    have mDv : Measurable (fun x : ℝ => D (A v x)) :=
      mD.comp (mA.comp (measurable_const.prodMk measurable_id))
    have iDv : Integrable (fun x => D (A v x)) uniformUnit :=
      integrable_of_interval_bounds mDv (fun x => cost_bounds O H C₀ p y hy ξ (A v x))
    exact twoMark_integrals H D₀ hmono iDv
      (cost_update_zero O H C₀ p y ξ (extendMarks p v)) hθ
      (endpoint_charge O H C₀ p y hy ξ t (extendMarks p v) hneg hH hu hξ)
  rw [← integral_sub iL iU, ← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (hcomp.mono fun v hv => hv.1),
    integral_mono_ae (iL.sub iU) (iK.const_mul _) (hcomp.mono fun v hv => hv.2)⟩

end
end OrdinaryV89.CodingMarkChange

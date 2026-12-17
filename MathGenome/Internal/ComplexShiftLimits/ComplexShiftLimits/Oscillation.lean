import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Oscillation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Algebra.BigOperators.Field

namespace ComplexShiftLimits

open Set Filter OscillationSpec
open scoped Topology

/-- The integer progression indices of a bounded real interval form a finite set. -/
theorem finiteProgressionIndices {q : ℕ} {r : ℤ} (hq : 0 < q)
    {J : Set ℝ} {l u : ℝ} (hJ : J ⊆ Icc l u) :
    Set.Finite ((fun n : ℤ => progression q r n) ⁻¹' J) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine (Set.finite_Icc (a := ⌈(l - r) / (q : ℝ)⌉) (b := ⌊(u - r) / (q : ℝ)⌋)).subset ?_
  intro n hn
  have hm := hJ hn
  change l ≤ progression q r n ∧ progression q r n ≤ u at hm
  simp only [progression] at hm
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hq').mpr (by linarith only [hm.1])),
    Int.le_floor.mpr ((le_div_iff₀ hq').mpr (by linarith only [hm.2]))⟩

/-- A sum over all progression indices in a subinterval is admissible. -/
theorem admissibleProgressionIndices {q : ℕ} {r : ℤ} {I J : Set ℝ}
    (hJ : Set.OrdConnected J) (hJI : J ⊆ I)
    (hfin : Set.Finite ((fun n : ℤ => progression q r n) ⁻¹' J)) :
    Admissible q r I hfin.toFinset := by
  refine ⟨?_, fun n hn => hJI (hfin.mem_toFinset.mp hn)⟩
  rw [Set.Finite.coe_toFinset]
  apply hJ.preimage_mono
  intro a b hab
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (by positivity)) _

private theorem progressionDerivatives {q : ℕ} {r : ℤ} (hq : 0 < (q : ℝ))
    {J : Set ℝ} {D : ℕ → ℝ → ℝ} {k : ℕ}
    (hd : DerivativeSpec.HasPhaseDerivatives D J k) :
    DerivativeSpec.HasPhaseDerivatives
      (fun j x => (q : ℝ)^j * D j (progression q r x)) (progression q r ⁻¹' J) k := by
  have hop : IsOpenMap (progression q r) :=
    (Homeomorph.addRight (r : ℝ)).isOpenMap.comp (Homeomorph.mulLeft₀ _ hq.ne').isOpenMap
  have hp (x : ℝ) : HasDerivAt (progression q r) q x := by
    convert (((hasDerivAt_id x).const_mul (q : ℝ)).add_const (r : ℝ)) using 1
    · rfl
    · simp
  refine ⟨?_, fun j hj x hx => ?_⟩
  · simpa [Function.comp_def] using hd.1.comp (fun x _ => (hp x).continuousAt.continuousWithinAt)
      (fun _ hx => hx : MapsTo (progression q r) (progression q r ⁻¹' J) J)
  · have hh := ((hd.2 j hj _ (hop.interior_preimage_subset_preimage_interior hx)).comp x
        (hp x)).const_mul ((q : ℝ)^j)
    change HasDerivAt (fun y => (q : ℝ)^j * (D j ∘ progression q r) y) ((q : ℝ)^(j+1) * D (j+1) (progression q r x)) x
    rw [pow_succ]
    simpa only [mul_assoc, mul_comm (q : ℝ) (D (j + 1) (progression q r x))] using hh

private theorem progressionBounds {q : ℕ} {r : ℤ} (hq : 0 < (q : ℝ))
    {D : ℕ → ℝ → ℝ} {J : Set ℝ} {N T c C : ℝ} {j : ℕ}
    (h : DerivativeBounds D J N T c C j) :
    DerivativeBounds (fun j x => (q : ℝ)^j * D j (progression q r x))
      (progression q r ⁻¹' J) N T ((q : ℝ)^j * c) ((q : ℝ)^j * C) j := by
  have hop : IsOpenMap (progression q r) :=
    (Homeomorph.addRight (r : ℝ)).isOpenMap.comp (Homeomorph.mulLeft₀ _ hq.ne').isOpenMap
  have hp : Monotone (progression q r) := fun _ _ hxy =>
    add_le_add_left (mul_le_mul_of_nonneg_left hxy hq.le) _
  have ha : 0 ≤ (q : ℝ)^j := by positivity
  have hm := hop.interior_preimage_subset_preimage_interior (s := J)
  refine ⟨h.1.elim (fun h' => Or.inl fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (h' (hm hx) (hm hy) (hp hxy)) ha)
    (fun h' => Or.inr fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (h' (hm hx) (hm hy) (hp hxy)) ha), ?_⟩
  intro x hx
  rw [abs_mul, abs_of_nonneg ha, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (h.2 _ (hm hx)).1 ha,
    mul_le_mul_of_nonneg_left (h.2 _ (hm hx)).2 ha⟩

private theorem firstDerivativeSign {F G : ℝ → ℝ} {I : Set ℝ}
    (hI : Set.OrdConnected I) {l : ℝ} (hl : 0 < l)
    (hd : ∀ x ∈ interior I, HasDerivAt F (G x) x)
    (hb : ∀ x ∈ interior I, l ≤ |G x|) :
    (∀ x ∈ interior I, 0 ≤ G x) ∨ (∀ x ∈ interior I, G x ≤ 0) := by
  have h := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
    (convex_iff_ordConnected.mpr hI).interior (fun x hx => (hd x hx).hasDerivWithinAt)
    (m := 0) (fun x hx hzero => by simpa [hzero, not_le.mpr hl] using hb x hx)
  exact h.elim (fun h' => Or.inr fun x hx => (h' x hx).le)
    (fun h' => Or.inl fun x hx => (h' x hx).le)

private theorem highFrequencyRange {N T L B P : ℝ} {k : ℕ}
    (hN : 0 < N) (hT : Real.sqrt N < T) (hL : 0 < L)
    (hpoly : T ≤ B * N ^ P)
    (hlo : L⁻¹ ≤ N ^ (3 / 8 : ℝ)) (hhi : L * B ≤ N ^ ((k : ℝ) - P - 1 / 8)) :
    N ^ (-(k : ℝ) + 1 / 8) ≤ L * (T / N ^ k) ∧
      L * (T / N ^ k) ≤ N ^ (-(1 / 8 : ℝ)) := by
  have he₁ : N ^ (-(k : ℝ) + 1 / 8) * N ^ k = N ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    congr 1
    ring
  have he₂ : N ^ (-(1 / 8 : ℝ)) * N ^ k = N ^ ((k : ℝ) - 1 / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    congr 1
    ring
  have hpow : 0 < N ^ k := pow_pos hN _
  rw [← mul_div_assoc, le_div_iff₀ hpow, div_le_iff₀ hpow, he₁, he₂]
  constructor
  · have hl' : 1 ≤ L * N ^ (3 / 8 : ℝ) := by
      simpa [hL.ne'] using mul_le_mul_of_nonneg_left hlo hL.le
    calc
      _ ≤ (L * N ^ (3 / 8 : ℝ)) * N ^ (1 / 8 : ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) hl'
      _ = L * Real.sqrt N := by
        rw [mul_assoc, ← Real.rpow_add hN, Real.sqrt_eq_rpow]
        norm_num
      _ ≤ L * T := by gcongr
  · calc
      L * T ≤ L * (B * N ^ P) := by gcongr
      _ ≤ N ^ ((k : ℝ) - P - 1 / 8) * N ^ P := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hN.le _)
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring

/-- Uniform cancellation on subintervals of a fixed integer progression. -/
theorem progressionCancellation : OscillationSpec.cancellation := by
  intro q r ε B P c C k N T D J hq hε hB hc hcC hk hkP hN hT hdata
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let L := (q : ℝ)^k * c
  have hL : 0 < L := by dsimp [L]; positivity
  have hCc : 1 ≤ C / c := (le_div_iff₀ hc).2 (by simpa using hcC)
  obtain ⟨δ, K, hδ, hK, hbound⟩ :=
    monotoneDerivativeCancellation k (C / c) (1 / 8) hk hCc (by norm_num) (by norm_num)
  intro η hη
  have hsqrt : Tendsto (fun i => Real.sqrt (N i)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN
  have hlo := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hN).eventually_ge_atTop L⁻¹
  have hhi := ((tendsto_rpow_atTop (by linarith : 0 < (k : ℝ) - P - 1 / 8)).comp hN).eventually_ge_atTop (L * B)
  have hsmall := hT.eventually_ge_atTop (max 1 (10 / ((q : ℝ) * c * η)))
  have hlarge : ∀ᶠ i in atTop, K * N i ^ (-δ) < η := by
    have hlim := tendsto_const_nhds (x := K) |>.mul ((tendsto_rpow_neg_atTop hδ).comp hN)
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hη)
  filter_upwards [hdata, hN.eventually_ge_atTop 1,
    hsqrt.eventually_ge_atTop ((q : ℝ) * C), hlo, hhi, hsmall, hlarge]
    with i hi hn hsqrt' hlo' hhi' ht hlarge' s hs
  obtain ⟨hpoly, hJ, hsub, hd, h1, hk'⟩ := hi
  let I := progression q r ⁻¹' J i
  let E : ℕ → ℝ → ℝ := fun j x => (q : ℝ)^j * D i j (progression q r x)
  have hed : DerivativeSpec.HasPhaseDerivatives E I k := progressionDerivatives hq' hd
  have hI : Set.OrdConnected I := hJ.preimage_mono (fun x y hxy =>
    add_le_add_left (mul_le_mul_of_nonneg_left hxy hq'.le) _)
  have hn' : 0 < N i := by linarith
  have ht' : 1 ≤ T i := (le_max_left _ _).trans ht
  have htp : 0 < T i := by linarith
  have hlen : ∀ x ∈ I, ∀ y ∈ I, y - x ≤ N i := by
    intro x hxI y hyI
    have hx := (hsub hxI).1
    have hy := (hsub hyI).2
    unfold progression at hx hy
    have hε' := mul_nonneg hε.le hn'.le
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ y - x by linarith)
    nlinarith
  have hmem : ∀ n ∈ s, (n : ℝ) ∈ I := hs.2
  have he0 : E 0 = fun x => D i 0 (progression q r x) := by ext; simp [E]
  have hnorm : normalizedSum q r (N i) (D i 0) s =
      ‖∑ n ∈ s, Complex.exp ((E 0 (n : ℝ) : ℂ) * Complex.I)‖ / N i := by
    rw [he0]
    rfl
  rw [hnorm]
  by_cases hTs : T i ≤ Real.sqrt (N i)
  · have hb : DerivativeBounds E I (N i) (T i) ((q : ℝ) * c) ((q : ℝ) * C) 1 := by
      simpa only [pow_one] using progressionBounds (r := r) hq' h1
    have hpos : 0 < (q : ℝ) * c := mul_pos hq' hc
    have hh (x) (hx : x ∈ interior I) : HasDerivAt (E 0) (E 1 x) x :=
      hed.2 0 (by omega) x hx
    have hsign := firstDerivativeSign hI (l := (q : ℝ) * c * (T i / N i))
      (by positivity) hh (fun x hx => by simpa only [pow_one] using (hb.2 x hx).1)
    have hphase : DerivativeOneSpec.MonotonePhase (E 0) (E 1) I
        ((q : ℝ) * c * (T i / N i)) ((q : ℝ) * C * (T i / N i)) :=
      ⟨hI, hed.1, hh, hb.1, hsign, fun x hx => by simpa only [pow_one] using hb.2 x hx⟩
    refine (firstDerivativeScaledSumBound _ _ _ _ _ _ _ hn' ht' hTs hpos
      (mul_le_mul_of_nonneg_left hcC hq'.le) hsqrt' hphase s hs.1 hmem).trans_lt ?_
    have htemp := (div_le_iff₀ (mul_pos hpos hη)).mp ((le_max_right _ _).trans ht)
    apply (div_lt_iff₀ (mul_pos hpos htp)).2
    linarith only [show T i * ((q : ℝ) * c * η) = η * ((q : ℝ) * c * T i) by ring, htemp]
  · obtain ⟨hlamlo, hlamhi⟩ := highFrequencyRange hn' (lt_of_not_ge hTs) hL hpoly hlo' hhi'
    have hbk := progressionBounds (r := r) hq' hk'
    have heq : (C / c) * (L * (T i / N i ^ k)) =
        (q : ℝ)^k * C * (T i / N i ^ k) := by dsimp [L]; field_simp
    have hb := hbound (N i) (L * (T i / N i ^ k)) I E hn' hlamlo hlamhi hI hlen hed
      hbk.1 (fun x hx => by rw [heq]; exact hbk.2 x hx) s hs.1 hmem
    refine (div_le_div_of_nonneg_right hb hn'.le).trans_lt ?_
    have he : K * N i ^ (1 - δ) / N i = K * N i ^ (-δ) := by
      rw [Real.rpow_sub hn', Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hn'.le]
      field_simp
    rwa [he]

private noncomputable def taylorCoefficient (m : ℕ → ℤ) (a : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a - 1) * (m a : ℝ) / a

/-- Coefficients of the derivative of order j+1 of the unscaled phase. -/
private noncomputable def derivativeCoefficient (m : ℕ → ℤ) : ℕ → ℕ → ℝ
  | 0, a => if a = 0 then (m 0 : ℝ) else -(a : ℝ) * taylorCoefficient m a
  | j + 1, a => -((a : ℝ) + j + 1) * derivativeCoefficient m j a

private noncomputable def taylorDerivatives (d : ℕ) (m : ℕ → ℤ) (t : ℝ) :
    ℕ → ℝ → ℝ
  | 0, x => taylorPhase d m t x
  | j + 1, x => t * ∑ a ∈ Finset.range d, derivativeCoefficient m j a / x^(a+j+1)

private theorem hasDerivAt_inversePower (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (u^n)⁻¹) (-(n : ℝ) / x^(n+1)) x := by
  have h := hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)
  have he : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa only [he, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, div_eq_mul_inv] using h

private theorem hasDerivAt_taylorDerivatives {d : ℕ} (hd : 0 < d)
    (m : ℕ → ℤ) (t : ℝ) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (taylorDerivatives d m t j) (taylorDerivatives d m t (j+1) x) x := by
  cases j with
  | zero =>
    have hsum := HasDerivAt.fun_sum (u := (Finset.range d).erase 0)
      (fun a _ => (hasDerivAt_inversePower a hx).const_mul (taylorCoefficient m a))
    have h := (((Real.hasDerivAt_log hx).const_mul (m 0 : ℝ)).add hsum).const_mul t
    refine (h.congr_of_eventuallyEq (Eventually.of_forall ?_)).congr_deriv ?_
    · intro y
      simp only [taylorDerivatives, taylorPhase, taylorCoefficient, div_eq_mul_inv, mul_inv_rev]
      congr 2
      apply Finset.sum_congr rfl
      intro a ha
      ring
    · simp only [taylorDerivatives, add_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hd)]
      simp only [derivativeCoefficient, zero_add, pow_one]
      congr 2
      apply Finset.sum_congr rfl
      intro a ha
      rw [ite_eq_right (Finset.mem_erase.mp ha).1]
      ring
  | succ j =>
    have h := (HasDerivAt.fun_sum (u := Finset.range d) (fun a _ =>
      (hasDerivAt_inversePower (a+j+1) hx).const_mul (derivativeCoefficient m j a))).const_mul t
    simp only [div_eq_mul_inv] at h
    refine h.congr_deriv ?_
    simp only [taylorDerivatives, derivativeCoefficient]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring

private theorem derivativeCoefficient_ne_zero {m : ℕ → ℤ} {a : ℕ}
    (ha : m a ≠ 0) (j : ℕ) : derivativeCoefficient m j a ≠ 0 := by
  induction j with
  | zero =>
    by_cases h : a = 0
    · subst a
      simpa [derivativeCoefficient] using ha
    · simp [derivativeCoefficient, h, taylorCoefficient, ha]
  | succ j ih =>
    rw [derivativeCoefficient]
    exact mul_ne_zero (neg_ne_zero.mpr (show (a : ℝ) + j + 1 ≠ 0 by positivity)) ih

private theorem derivativeCoefficient_eq_zero {m : ℕ → ℤ} {a : ℕ}
    (ha : m a = 0) (j : ℕ) : derivativeCoefficient m j a = 0 := by
  induction j with
  | zero =>
    by_cases h : a = 0
    · subst a
      simp [derivativeCoefficient, ha]
    · simp [derivativeCoefficient, h, taylorCoefficient, ha]
  | succ j ih => simp [derivativeCoefficient, ih]

private theorem leadingDerivativeFactor {d a₀ : ℕ} {m : ℕ → ℤ}
    (hm : ∀ a < a₀, m a = 0) (j : ℕ) (x : ℝ) :
    (∑ a ∈ Finset.range d, derivativeCoefficient m j a / x^(a+j+1)) =
      (∑ a ∈ (Finset.range d).filter (a₀ ≤ ·),
        derivativeCoefficient m j a * (x⁻¹)^(a-a₀)) / x^(a₀+j+1) := by
  rw [Finset.sum_div]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range d) (p := (a₀ ≤ ·))]
  have hz : (∑ a ∈ (Finset.range d).filter (fun a => ¬ a₀ ≤ a),
        derivativeCoefficient m j a / x^(a+j+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [derivativeCoefficient_eq_zero (hm a (lt_of_not_ge (Finset.mem_filter.mp ha).2)), zero_div]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a+j+1 = (a-a₀) + (a₀+j+1) := by
    have := (Finset.mem_filter.mp ha).2
    omega
  rw [he, pow_add, inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem leadingDerivativeBounds {d a₀ : ℕ} {m : ℕ → ℤ}
    (ha : a₀ < d) (hm : m a₀ ≠ 0) (hzero : ∀ a < a₀, m a = 0) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (t : ℕ → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in atTop,
      ∀ x ∈ Icc (ε * N i) (N i),
        c * ((|t i| / N i^a₀) / N i^(j+1)) ≤ |taylorDerivatives d m (t i) (j+1) x| ∧
        |taylorDerivatives d m (t i) (j+1) x| ≤ C * ((|t i| / N i^a₀) / N i^(j+1)) := by
  let p : ℝ → ℝ := fun u => ∑ a ∈ (Finset.range d).filter (a₀ ≤ ·),
    derivativeCoefficient m j a * u^(a-a₀)
  let b := |derivativeCoefficient m j a₀|
  have hb : 0 < b := abs_pos.mpr (derivativeCoefficient_ne_zero hm j)
  have pzero : p 0 = derivativeCoefficient m j a₀ := by
    dsimp [p]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a ha' hne
      have hlt : a₀ < a := lt_of_le_of_ne (Finset.mem_filter.mp ha').2 (Ne.symm hne)
      rw [zero_pow (by omega : a-a₀ ≠ 0), mul_zero]
    · simp [ha]
  have hcont : Continuous (fun u => |p u|) := by dsimp [p]; fun_prop
  have hlim : Tendsto (fun x : ℝ => |p x⁻¹|) atTop (𝓝 b) := by
    have hh := (hcont.continuousAt (x := 0)).tendsto.comp tendsto_inv_atTop_zero
    simpa only [pzero, b, Function.comp_def] using hh
  have hclose : ∀ᶠ x : ℝ in atTop, |p x⁻¹| ∈ Ioo (b / 2) (2 * b) :=
    hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hclose
  let e := a₀+j+1
  refine ⟨b/2, 2*b / ε^e, by positivity, by positivity, ?_⟩
  filter_upwards [hN.eventually_ge_atTop 1, hN.eventually_ge_atTop (R / ε)]
    with i hNi hRi x hx
  have hNpos : 0 < N i := by linarith
  have hxpos : 0 < x := (mul_pos hε hNpos).trans_le hx.1
  have hp := hR x (((div_le_iff₀ hε).mp hRi).trans (by simpa [mul_comm] using hx.1))
  have hp₁ : b / 2 ≤ |p x⁻¹| := hp.1.le
  have hp₂ : |p x⁻¹| ≤ 2 * b := hp.2.le
  have hx₁ : x^e ≤ N i^e := pow_le_pow_left₀ hxpos.le hx.2 _
  have hx₂ : ε^e * N i^e ≤ x^e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hε.le hNpos.le) hx.1 _
  have htN : |t i| / N i^a₀ / N i^(j+1) = |t i| / N i^e := by
    rw [div_div, ← pow_add]
    rfl
  rw [htN, taylorDerivatives, leadingDerivativeFactor hzero, abs_mul, abs_div,
    abs_of_pos (pow_pos hxpos _)]
  change (b / 2) * (|t i| / N i^e) ≤ |t i| * (|p x⁻¹| / x^e) ∧
    |t i| * (|p x⁻¹| / x^e) ≤ (2*b / ε^e) * (|t i| / N i^e)
  constructor
  · calc
      _ = |t i| * ((b / 2) / N i^e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) hp₁ (pow_pos hxpos _) hx₁) (abs_nonneg _)
  · calc
      _ ≤ |t i| * ((2*b) / (ε^e * N i^e)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) hp₂ (by positivity) hx₂) (abs_nonneg _)
      _ = _ := by rw [← div_div]; ring

private theorem taylorDerivativeBounds {d a₀ : ℕ} {m : ℕ → ℤ}
    (ha : a₀ < d) (hm : m a₀ ≠ 0) (hzero : ∀ a < a₀, m a = 0) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (t : ℕ → ℝ)
    (hT : Tendsto (fun i => |t i| / N i^a₀) atTop atTop) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in atTop,
      DerivativeBounds (taylorDerivatives d m (t i)) (Icc (ε * N i) (N i))
        (N i) (|t i| / N i^a₀) c C (j+1) := by
  obtain ⟨c, C, hc, hC, hcur⟩ := leadingDerivativeBounds ha hm hzero j hε hN t
  obtain ⟨c', C', hc', _, hnext⟩ := leadingDerivativeBounds ha hm hzero (j+1) hε hN t
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hcur, hnext, hN.eventually_ge_atTop 1, hT.eventually_ge_atTop 1]
    with i hcur hnext hNi hTi
  let J := Icc (ε * N i) (N i)
  let D := taylorDerivatives d m (t i)
  have hNpos : 0 < N i := by linarith
  have hTpos : 0 < |t i| / N i ^ a₀ := by linarith
  have hd (x : ℝ) (hx : x ∈ interior J) : HasDerivAt (D (j+1)) (D (j+1+1) x) x :=
    hasDerivAt_taylorDerivatives (by omega) m (t i) (j+1)
      ((mul_pos hε hNpos).trans_le (interior_subset hx).1).ne'
  have hsign := firstDerivativeSign (I := J) ordConnected_Icc
    (l := c' * ((|t i| / N i^a₀) / N i^(j+1+1))) (by positivity) hd
      (fun x hx => (hnext x (interior_subset hx)).1)
  refine ⟨?_, fun x hx => hcur x (interior_subset hx)⟩
  have hcv : Convex ℝ (interior J) := (convex_Icc _ _).interior
  have hcont : ContinuousOn (D (j+1)) (interior J) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (D (j+1)) (interior (interior J)) :=
    fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  rcases hsign with h | h
  · exact Or.inl (monotoneOn_of_deriv_nonneg hcv hcont hdiff (fun x hx => by
      rw [(hd x (interior_subset hx)).deriv]
      exact h x (interior_subset hx)))
  · exact Or.inr (antitoneOn_of_deriv_nonpos hcv hcont hdiff (fun x hx => by
      rw [(hd x (interior_subset hx)).deriv]
      exact h x (interior_subset hx)))

/-- Cancellation of each nontrivial integer Fourier test of the lower Taylor coefficients. -/
theorem taylorTestCancellation : OscillationSpec.taylorCancellation := by
  intro q r ε B P d a₀ m N t hq hε hB ha hm hzero hN ht hT
  obtain ⟨l, hl⟩ := exists_nat_gt (P + 2)
  let k := l+1
  have hk : P + 2 < (k : ℝ) := by dsimp [k]; push_cast; linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := taylorDerivativeBounds ha hm hzero 0 hε hN t hT
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := taylorDerivativeBounds ha hm hzero l hε hN t hT
  let c := min c₁ (min c₂ 1)
  let C := max C₁ (max C₂ 1)
  let D := fun i => taylorDerivatives d m (t i)
  let J := fun i => Icc (ε * N i) (N i)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ zero_lt_one)
  have hcC : c ≤ C :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  apply progressionCancellation q r ε B P c C k N (fun i => |t i| / N i^a₀) D J
    hq hε hB hc hcC (by dsimp [k]; omega) hk hN hT
  filter_upwards [ht, hb₁, hb₂, hN.eventually_ge_atTop 1] with i hti hb1 hb2 hNi
  have hNpos : 0 < N i := by linarith
  have hpoly : |t i| / N i^a₀ ≤ B * N i^P :=
    (div_le_self (abs_nonneg _) (one_le_pow₀ hNi)).trans hti
  have hpos (x : ℝ) (hx : x ∈ J i) : x ≠ 0 :=
    ((mul_pos hε hNpos).trans_le hx.1).ne'
  refine ⟨hpoly, ordConnected_Icc, Subset.rfl, ⟨?_, ?_⟩,
    ⟨hb1.1, ?_⟩, ⟨hb2.1, ?_⟩⟩
  · intro x hx
    exact (hasDerivAt_taylorDerivatives (by omega) m (t i) 0 (hpos x hx)).continuousAt.continuousWithinAt
  · intro j _ x hx
    exact hasDerivAt_taylorDerivatives (by omega) m (t i) j (hpos x (interior_subset hx))
  all_goals
    intro x hx
    have hnn (n : ℕ) : 0 ≤ (|t i| / N i^a₀) / N i^n := by positivity
    first
    | exact ⟨(mul_le_mul_of_nonneg_right (min_le_left c₁ _) (hnn 1)).trans (hb1.2 x hx).1,
        (hb1.2 x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ _) (hnn 1))⟩
    | exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right c₁ _).trans (min_le_left c₂ _))
          (hnn k)).trans (hb2.2 x hx).1,
        (hb2.2 x hx).2.trans (mul_le_mul_of_nonneg_right
          ((le_max_left C₂ _).trans (le_max_right C₁ _)) (hnn k))⟩

end ComplexShiftLimits

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Derivative
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DerivativeOne
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Differencing
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace ComplexShiftLimits

open Set Finset
open scoped BigOperators
open DerivativeSpec

private noncomputable def oscillation (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem norm_oscillation (x : ℝ) : ‖oscillation x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem oscillation_sub (x y : ℝ) :
    oscillation x * star (oscillation y) = oscillation (x - y) := by
  change Complex.exp ((x : ℂ) * Complex.I) *
    (starRingEnd ℂ) (Complex.exp ((y : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem shiftedPhase {k : ℕ} {D : ℕ → ℝ → ℝ} {l u h lam C : ℝ}
    (hh : 0 < h) (hd : HasPhaseDerivatives D (Set.Icc l u) (k + 1))
    (hm : MonotoneOn (D (k + 1)) (Set.Ioo l u) ∨ AntitoneOn (D (k + 1)) (Set.Ioo l u))
    (hb : ∀ x ∈ Set.Ioo l u, lam ≤ |D (k + 1) x| ∧ |D (k + 1) x| ≤ C * lam) :
    let E := fun j x => D j (x + h) - D j x
    HasPhaseDerivatives E (Set.Icc l (u - h)) k ∧
      (MonotoneOn (E k) (Set.Ioo l (u - h)) ∨ AntitoneOn (E k) (Set.Ioo l (u - h))) ∧
      (∀ x ∈ Set.Ioo l (u - h), h * lam ≤ |E k x| ∧ |E k x| ≤ C * (h * lam)) := by
  let E := fun j x => D j (x + h) - D j x
  change HasPhaseDerivatives E _ k ∧ _ ∧ _
  have hleft : MapsTo (fun x : ℝ => x) (Set.Icc l (u - h)) (Set.Icc l u) :=
    fun x ⟨hx, hy⟩ => ⟨hx, by linarith⟩
  have hright : MapsTo (fun x : ℝ => x + h) (Set.Icc l (u - h)) (Set.Icc l u) :=
    fun x ⟨hx, hy⟩ => ⟨by linarith, by linarith⟩
  have hseg (x : ℝ) (hx : x ∈ Set.Ioo l (u - h)) :
      Set.Icc x (x + h) ⊆ Set.Ioo l u := by
    intro y hy
    exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt (by linarith [hx.2])⟩
  have hd' (j : ℕ) (hj : j < k + 1) (x : ℝ) (hx : x ∈ Set.Ioo l u) :
      HasDerivAt (D j) (D (j + 1) x) x :=
    hd.2 j hj x (by simpa using hx)
  have he (j : ℕ) (hj : j < k + 1) (x : ℝ) (hx : x ∈ Set.Ioo l (u - h)) :
      HasDerivAt (E j) (E (j + 1) x) x := by
    have hx₁ := hseg x hx (show x ∈ Set.Icc x (x + h) from ⟨le_rfl, by linarith⟩)
    have hx₂ := hseg x hx (show x + h ∈ Set.Icc x (x + h) from ⟨by linarith, le_rfl⟩)
    exact ((hd' j hj (x + h) hx₂).comp_add_const x h).sub (hd' j hj x hx₁)
  refine ⟨⟨(hd.1.comp ((continuous_id.add continuous_const).continuousOn) hright).sub
    (hd.1.mono hleft), ?_⟩, ?_, ?_⟩
  · intro j hj x hx
    exact he j (by omega) x (by simpa using hx)
  · have hcont : ContinuousOn (E k) (Set.Ioo l (u - h)) :=
      fun x hx => (he k (by omega) x hx).continuousAt.continuousWithinAt
    have he' (x : ℝ) (hx : x ∈ interior (Set.Ioo l (u - h))) :
        HasDerivWithinAt (E k) (E (k + 1) x) (interior (Set.Ioo l (u - h))) x :=
      (he k (by omega) x (interior_subset hx)).hasDerivWithinAt
    have hmem (x : ℝ) (hx : x ∈ interior (Set.Ioo l (u - h))) :
        x ∈ Set.Ioo l u ∧ x + h ∈ Set.Ioo l u := by
      have hs := hseg x (interior_subset hx)
      exact ⟨hs ⟨le_rfl, by linarith⟩, hs ⟨by linarith, le_rfl⟩⟩
    rcases hm with hm | hm
    · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _) hcont he'
        fun x hx => sub_nonneg.mpr (hm (hmem x hx).1 (hmem x hx).2 (by linarith)))
    · exact Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _) hcont he'
        fun x hx => sub_nonpos.mpr (hm (hmem x hx).1 (hmem x hx).2 (by linarith)))
  · intro x hx
    have hs := hseg x hx
    have hdk (y : ℝ) (hy : y ∈ Set.Icc x (x + h)) :
        HasDerivAt (D k) (D (k + 1) y) y := hd' k (by omega) y (hs hy)
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (D k) (D (k + 1))
      (show x < x + h by linarith)
      (fun y hy => (hdk y hy).continuousAt.continuousWithinAt)
      (fun y hy => hdk y (Ioo_subset_Icc_self hy))
    have hvalue : E k x = h * D (k + 1) t := by
      change D k (x + h) - D k x = _
      rw [add_sub_cancel_left] at heq
      exact (eq_div_iff hh.ne').mp heq |>.symm.trans (mul_comm _ _)
    change h * lam ≤ |E k x| ∧ |E k x| ≤ C * (h * lam)
    rw [hvalue, abs_mul, abs_of_pos hh, mul_left_comm C]
    exact ⟨mul_le_mul_of_nonneg_left (hb t (hs (Ioo_subset_Icc_self ht))).1 hh.le,
      mul_le_mul_of_nonneg_left (hb t (hs (Ioo_subset_Icc_self ht))).2 hh.le⟩

private noncomputable def phaseSum (l u : ℝ) (F : ℝ → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, oscillation (F (n : ℝ))

private theorem card_integer_interval {l u M : ℝ} (hM : 0 ≤ M) (hlen : u - l ≤ M) :
    ((Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋).card : ℝ) ≤ M + 1 := by
  by_cases h : (⌈l⌉ : ℤ) ≤ ⌊u⌋
  · have hc := Int.card_Icc_of_le (⌈l⌉ : ℤ) ⌊u⌋ (by omega)
    have hr := congrArg (fun n : ℤ => (n : ℝ)) hc
    push_cast at hr
    linarith [Int.le_ceil l, Int.floor_le u]
  · have he : Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋ = ∅ := Finset.Icc_eq_empty (by omega)
    simp [he]
    linarith

private theorem norm_phaseSum_le {l u M : ℝ} {F : ℝ → ℝ} (hM : 1 ≤ M)
    (hlen : u - l ≤ M) : ‖phaseSum l u F‖ ≤ 2 * M := by
  unfold phaseSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, ‖oscillation (F (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ 2 * M := by
      simp only [norm_oscillation, sum_const, nsmul_eq_mul, mul_one]
      linarith [card_integer_interval (zero_le_one.trans hM) hlen]

private noncomputable def supportedPhase (l u : ℝ) (F : ℝ → ℝ) (n : ℤ) : ℂ :=
  if (n : ℝ) ∈ Set.Icc l u then oscillation (F n) else 0

private theorem correlation_eq {l u : ℝ} {F : ℝ → ℝ} {h : ℤ} (hh : 0 ≤ h) :
    (∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋,
      supportedPhase l u F (n + h) * star (supportedPhase l u F n)) =
      phaseSum l (u - h) (fun x => F (x + h) - F x) := by
  have hr : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hm (n : ℤ) (v : ℝ) :
      n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊v⌋ ↔ (n : ℝ) ∈ Set.Icc l v := by
    simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor, Set.mem_Icc]
  have hsub : Finset.Icc (⌈l⌉ : ℤ) ⌊u - (h : ℝ)⌋ ⊆ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋ := by
    intro n hn
    have hn' := (hm n _).mp hn
    exact (hm n _).mpr ⟨hn'.1, by linarith [hn'.2]⟩
  symm
  unfold phaseSum
  calc
    _ = ∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u - (h : ℝ)⌋,
        supportedPhase l u F (n + h) * star (supportedPhase l u F n) := by
      apply sum_congr rfl
      intro n hn
      have han := (hm n _).mp (hsub hn)
      have hbn : ((n + h : ℤ) : ℝ) ∈ Set.Icc l u := by
        have hn' := (hm n _).mp hn
        push_cast
        exact ⟨by linarith [hn'.1], by linarith [hn'.2]⟩
      rw [supportedPhase, supportedPhase, ite_eq_left hbn, ite_eq_left han]
      simp only [Int.cast_add, oscillation_sub]
    _ = _ := by
      apply sum_subset hsub
      intro n hn hnot
      have hz : ((n + h : ℤ) : ℝ) ∉ Set.Icc l u := by
        intro hx
        apply hnot
        exact (hm n _).mpr ⟨((hm n _).mp hn).1, by
          have hu := hx.2
          push_cast at hu
          linarith⟩
      rw [supportedPhase, ite_eq_right hz, zero_mul]

/-- Choose shifts of size at most `min M (1 / lam) / M^(a/4)`. Once
`M^(a/4) ≥ 2`, the shifts below `H / M^(a/4)` are the only ones for
which the lower derivative bound may fail. -/
private theorem chooseShiftLength {k : ℕ} {M a lam : ℝ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (ha : 0 < a) (ha' : a < 1 / 4)
    (hlo : M ^ (-((k + 1 : ℕ) : ℝ) + a) ≤ lam) (hhi : lam ≤ M ^ (-a))
    (hP : 2 ≤ M ^ (a / 4)) :
    ∃ H : ℕ, 0 < H ∧ (H : ℝ) ≤ M ∧ M ^ (a / 4) ≤ (H : ℝ) ∧
      ∀ h : ℝ, (H : ℝ) / M ^ (a / 4) ≤ h → h ≤ H →
        M ^ (-(k : ℝ) + a / 4) ≤ h * lam ∧ h * lam ≤ M ^ (-(a / 4)) := by
  have hMpos : 0 < M := by linarith
  have hlam : 0 < lam := (Real.rpow_pos_of_pos hMpos _).trans_le hlo
  let P := M ^ (a / 4)
  let B := min M lam⁻¹
  have hp : 0 < P := by linarith
  have hpow (v : ℝ) : M ^ (v * (a / 4)) = P ^ v := by
    rw [mul_comm, Real.rpow_mul hMpos.le]
  have hP4 : M ^ a = P ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← hpow]
    congr 1
    ring
  have hB : P ^ (4 : ℕ) ≤ B := by
    rw [← hP4]
    apply le_min
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM (show a ≤ 1 by linarith)
    · rw [Real.rpow_neg hMpos.le] at hhi
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (Real.rpow_pos_of_pos hMpos _)) hlam).2 hhi
  have hBlam : P ^ (4 : ℕ) * M ^ (-(k : ℝ)) ≤ B * lam := by
    rw [← hP4, ← Real.rpow_add hMpos, show B = min M lam⁻¹ from rfl,
      min_mul_of_nonneg _ _ hlam.le, inv_mul_cancel₀ hlam.ne']
    apply le_min
    · calc
        _ = M * M ^ (-((k + 1 : ℕ) : ℝ) + a) := by
          rw [mul_comm M, ← Real.rpow_add_one hMpos.ne']
          push_cast
          congr 1
          ring
        _ ≤ M * lam := mul_le_mul_of_nonneg_left hlo hMpos.le
    · simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hM (show a + -(k : ℝ) ≤ 0 by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith)
  have hbdiv : P ^ (3 : ℕ) ≤ B / P := by
    apply (le_div_iff₀ hp).2
    simpa only [← pow_succ] using hB
  let H := ⌊B / P⌋₊
  have hPcube : 2 * P ≤ P ^ (3 : ℕ) := by
    have hp2 : 0 ≤ P - 2 := by linarith
    nlinarith [mul_nonneg hp2 hp.le, mul_nonneg (show 0 ≤ P * P - 2 by nlinarith) hp.le]
  have hdiv : 2 * P ≤ B / P := hPcube.trans hbdiv
  have hfloor : B / P < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbhalf : B / P / 2 ≤ (H : ℝ) := by linarith
  have hPH : P ≤ (H : ℝ) := by linarith
  have hHupper : (H : ℝ) ≤ B / P := Nat.floor_le (by linarith)
  have hBpos : 0 ≤ B := le_trans (by positivity : 0 ≤ P ^ (4 : ℕ)) hB
  have hPB : B / P ≤ B := (div_le_iff₀ hp).2 (by nlinarith)
  refine ⟨H, by exact_mod_cast (show (0 : ℝ) < H from hp.trans_le hPH),
    hHupper.trans (hPB.trans (min_le_left _ _)), hPH, ?_⟩
  intro h hsmall hlarge
  have hcoef : B / P / 2 / P ≤ h := (div_le_div_of_nonneg_right hbhalf hp.le).trans hsmall
  constructor
  · calc
      _ = P * M ^ (-(k : ℝ)) := by
        rw [add_comm, Real.rpow_add hMpos]
      _ ≤ (P ^ (4 : ℕ) * M ^ (-(k : ℝ))) / P / 2 / P := by
        have hpos : 0 ≤ M ^ (-(k : ℝ)) := Real.rpow_nonneg hMpos.le _
        apply (le_div_iff₀ hp).2
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        apply (le_div_iff₀ hp).2
        have hPP : 2 * P ^ (3 : ℕ) ≤ P ^ (4 : ℕ) := by
          rw [show P ^ (4 : ℕ) = P * P ^ (3 : ℕ) by ring]
          exact
            mul_le_mul_of_nonneg_right (show 2 ≤ P from hP) (show 0 ≤ P ^ (3 : ℕ) by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hPP hpos]
      _ ≤ (B * lam) / P / 2 / P := by gcongr
      _ = (B / P / 2 / P) * lam := by ring
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hcoef hlam.le
  · calc
      h * lam ≤ (B / P) * lam :=
        mul_le_mul_of_nonneg_right (hlarge.trans hHupper) hlam.le
      _ = B * lam / P := by ring
      _ ≤ 1 / P := by
        gcongr
        simpa only [inv_mul_cancel₀ hlam.ne'] using
          mul_le_mul_of_nonneg_right (min_le_right M lam⁻¹) hlam.le
      _ = _ := by rw [Real.rpow_neg hMpos.le, one_div]

private theorem sum_shift_bounds {H : ℕ} {P L U : ℝ} (hH : 0 < H) (hP : 0 < P)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (f : ℤ → ℝ)
    (hbad : ∀ h ∈ Finset.Ioo (0 : ℤ) (H : ℤ), (h : ℝ) < (H : ℝ) / P → f h ≤ L)
    (hgood : ∀ h ∈ Finset.Ioo (0 : ℤ) (H : ℤ), (H : ℝ) / P ≤ (h : ℝ) → f h ≤ U) :
    (∑ h ∈ Finset.Ioo (0 : ℤ) (H : ℤ), f h) ≤ (H : ℝ) / P * L + (H : ℝ) * U := by
  classical
  let S := Finset.Ioo (0 : ℤ) (H : ℤ)
  let bad := fun h : ℤ => (h : ℝ) < (H : ℝ) / P
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have hHr : (0 : ℝ) ≤ H := by positivity
  have hcard₁ : ((S.filter bad).card : ℝ) ≤ (H : ℝ) / P := by
    let b : ℤ := ⌊(H : ℝ) / P⌋
    have hb : 0 ≤ b := Int.floor_nonneg.mpr (div_nonneg hHr hP.le)
    have hs : S.filter bad ⊆ Finset.Ioc 0 b := by
      intro h hh
      obtain ⟨hh₁, hh₂⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hh₁).1, Int.le_floor.mpr hh₂.le⟩
    have hc := Int.card_Ioc_of_le 0 b hb
    have hc' := congrArg (fun n : ℤ => (n : ℝ)) hc
    push_cast at hc'
    calc
      _ ≤ ((Finset.Ioc 0 b).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
      _ ≤ _ := by simpa only [sub_zero, hc'] using Int.floor_le ((H : ℝ) / P)
  have hcard₂ : ((S.filter (fun h => ¬bad h)).card : ℝ) ≤ H := by
    have hcard := Int.card_Ioo_of_lt 0 (H : ℤ) hH'
    have hs : (S.filter (fun h => ¬bad h)).card ≤ S.card := Finset.card_filter_le _ _
    have hScard : (S.card : ℤ) = (H : ℤ) - 1 := by simpa [S] using hcard
    exact_mod_cast (show ((S.filter (fun h => ¬bad h)).card : ℤ) ≤ (H : ℤ) by omega)
  change S.sum f ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S bad]
  apply add_le_add
  · have he := Finset.sum_le_card_nsmul (S.filter bad) f L
      (fun h hh => hbad h (Finset.mem_filter.mp hh).1 (Finset.mem_filter.mp hh).2)
    rw [nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right hcard₁ hL)
  · have he := Finset.sum_le_card_nsmul (S.filter (fun h => ¬bad h)) f U
      (fun h hh => hgood h (Finset.mem_filter.mp hh).1 (le_of_not_gt (Finset.mem_filter.mp hh).2))
    rw [nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right hcard₂ hU)

private def IntervalBound (k : ℕ) (C a δ K : ℝ) : Prop :=
  ∀ (M lam l u : ℝ) (D : ℕ → ℝ → ℝ), 1 ≤ M →
    M ^ (-(k : ℝ) + a) ≤ lam → lam ≤ M ^ (-a) → u - l ≤ M →
    HasPhaseDerivatives D (Set.Icc l u) k →
    (MonotoneOn (D k) (Set.Ioo l u) ∨ AntitoneOn (D k) (Set.Ioo l u)) →
    (∀ x ∈ Set.Ioo l u, lam ≤ |D k x| ∧ |D k x| ≤ C * lam) →
    ‖phaseSum l u (D 0)‖ / M ≤ K * M ^ (-δ)

private theorem first_interval_bound {C a : ℝ} (hC : 1 ≤ C) :
    IntervalBound 1 C a a (9 + 2 * C) := by
  intro M lam l u D hM hlo hhi hlen hd hm hb
  have hMpos : 0 < M := by linarith
  have hlam : 0 < lam := (Real.rpow_pos_of_pos hMpos _).trans_le hlo
  have hCpos : 0 < C := by linarith
  have hpow : M ^ (-a) * M = (M ^ (-(1 : ℝ) + a))⁻¹ := by
    rw [← Real.rpow_add_one hMpos.ne', ← Real.rpow_neg hMpos.le]
    congr 1
    ring
  by_cases hsmall : C * lam ≤ 1
  · have hd0 (x : ℝ) (hx : x ∈ interior (Set.Icc l u)) :
        HasDerivAt (D 0) (D 1 x) x := hd.2 0 (by decide) x hx
    have hsign := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
      ((convex_Icc l u).interior) (fun x hx => (hd0 x hx).hasDerivWithinAt)
      (m := 0) (fun x hx => by
        have habs := (hb x (by simpa using hx)).1
        intro he
        rw [he, abs_zero] at habs
        exact hlam.not_ge habs)
    have hphase : DerivativeOneSpec.MonotonePhase (D 0) (D 1) (Set.Icc l u) lam (C * lam) :=
      ⟨ordConnected_Icc, hd.1, hd0, by simpa using hm,
        hsign.elim (fun hh => Or.inr fun x hx => (hh x hx).le)
          (fun hh => Or.inl fun x hx => (hh x hx).le),
        by simpa using hb⟩
    have hs := firstDerivativeSumBound _ _ _ _ _ hlam hsmall hphase
      (Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋) (by rw [Finset.coe_Icc]; exact ordConnected_Icc)
      (fun n hn => by simpa only [Finset.mem_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor] using hn)
    change ‖phaseSum l u (D 0)‖ ≤ _ at hs
    have hlam1 : lam ≤ 1 := by nlinarith
    rw [max_eq_right ((le_div_iff₀ hlam).2 (by linarith))] at hs
    have hr : lam⁻¹ ≤ M ^ (-a) * M := by
      rw [hpow]
      exact (inv_le_inv₀ hlam (Real.rpow_pos_of_pos hMpos _)).2 (by simpa using hlo)
    apply (div_le_iff₀ hMpos).2
    calc
      _ ≤ 9 * lam⁻¹ := hs.trans_eq (div_eq_mul_inv _ _)
      _ ≤ 9 * (M ^ (-a) * M) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hCpos.le (Real.rpow_nonneg hMpos.le (-a))]
  · have hlarge : 1 ≤ C * M ^ (-a) :=
      (le_of_not_ge hsmall).trans (mul_le_mul_of_nonneg_left hhi hCpos.le)
    have htriv := (div_le_iff₀ hMpos).2 (norm_phaseSum_le (F := D 0) hM hlen)
    exact htriv.trans (by nlinarith [Real.rpow_nonneg hMpos.le (-a)])

private theorem next_interval_bound {k : ℕ} {C a δ K : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha' : a < 1 / 4)
    (hδ : 0 < δ) (hK : 0 < K) (ih : IntervalBound k C (a / 4) δ K) :
    IntervalBound (k + 1) C a (min (a / 4) δ / 2) (6 * (3 + K)) := by
  intro M lam l u D hM hlo hhi hlen hd hm hb
  let t := min (a / 4) δ
  let P := M ^ (a / 4)
  let K' := 6 * (3 + K)
  let X := ‖phaseSum l u (D 0)‖ / M
  change X ≤ K' * M ^ (-(t / 2))
  have ht : 0 < t := lt_min (by linarith) hδ
  have hMpos : 0 < M := by linarith
  have hPpos : 0 < P := Real.rpow_pos_of_pos hMpos _
  have hdec : 1 / P ≤ M ^ (-t) := by
    rw [one_div, ← Real.rpow_neg hMpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg (min_le_left _ _))
  have hdec' : M ^ (-δ) ≤ M ^ (-t) :=
    Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg (min_le_right _ _))
  by_cases hP : 2 ≤ P
  · obtain ⟨H, hH, hHM, hPH, hgood⟩ := chooseShiftLength hk hM ha ha' hlo hhi hP
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
    let R := fun h : ℤ => ‖phaseSum l (u - (h : ℝ)) (fun x => D 0 (x + h) - D 0 x)‖
    let S := Finset.Ioo (0 : ℤ) (H : ℤ)
    have htotal : (∑ h ∈ S, R h) ≤ (H : ℝ) / P * (2 * M) +
        (H : ℝ) * (K * M ^ (-δ) * M) := by
      apply sum_shift_bounds hH hPpos (by positivity) (by positivity)
      · intro h hh _
        have hpos : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Ioo.mp hh).1
        exact norm_phaseSum_le hM (by linarith)
      · intro h hh hbig
        have hpos : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Ioo.mp hh).1
        have hle : (h : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Ioo.mp hh).2.le
        obtain ⟨hlo', hhi'⟩ := hgood h hbig hle
        obtain ⟨hd', hm', hb'⟩ := shiftedPhase hpos hd hm hb
        exact (div_le_iff₀ hMpos).mp
          (ih M (h * lam) l (u - h) (fun j x => D j (x + h) - D j x)
            hM hlo' hhi' (by linarith) hd' hm' hb')
    have hnorm : X ^ 2 ≤ 6 * (1 / (H : ℝ) + (∑ h ∈ S, R h) / ((H : ℝ) * M)) := by
      let z := supportedPhase l u (D 0)
      have hz (n : ℤ) : ‖z n‖ ≤ 1 := by
        dsimp [z, supportedPhase]
        split <;> simp [norm_oscillation]
      have hs (n : ℤ) (hn : ¬ (l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u)) : z n = 0 :=
        ite_eq_right hn
      have he := differencing l u M H z hlen hH hHM hz hs
      change ‖∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, z n‖ ^ 2 / M ^ 2 ≤
        6 * (1 / (H : ℝ) +
          (∑ h ∈ S, ‖∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, z (n + h) * star (z n)‖) /
            ((H : ℝ) * M)) at he
      have hsum : (∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, z n) = phaseSum l u (D 0) := by
        apply sum_congr rfl
        intro n hn
        have hmem : (n : ℝ) ∈ Set.Icc l u := by
          simpa only [Finset.mem_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor] using hn
        exact ite_eq_left hmem
      have hR : (∑ h ∈ S, ‖∑ n ∈ Finset.Icc (⌈l⌉ : ℤ) ⌊u⌋, z (n + h) * star (z n)‖) =
          ∑ h ∈ S, R h := by
        apply sum_congr rfl
        intro h hh
        exact congrArg norm (correlation_eq (Finset.mem_Ioo.mp hh).1.le)
      rw [hsum, hR, ← div_pow] at he
      exact he
    have hHinv : 1 / (H : ℝ) ≤ 1 / P :=
      div_le_div_of_nonneg_left zero_le_one hPpos hPH
    have hsq : X ^ 2 ≤ K' * M ^ (-t) := calc
      _ ≤ _ := hnorm
      _ ≤ 6 * (1 / P + ((H : ℝ) / P * (2 * M) +
          (H : ℝ) * (K * M ^ (-δ) * M)) / ((H : ℝ) * M)) := by
        gcongr
      _ = 6 * (3 * (1 / P) + K * M ^ (-δ)) := by field_simp; ring
      _ ≤ K' * M ^ (-t) := by
        dsimp only [K']
        nlinarith [mul_le_mul_of_nonneg_left hdec' hK.le]
    have hK' : 1 ≤ K' := by dsimp [K']; linarith
    have hpower : (M ^ (-(t / 2))) ^ 2 = M ^ (-t) := by
      rw [pow_two, ← Real.rpow_add hMpos]
      congr 1
      ring
    apply le_of_sq_le_sq
    · rw [mul_pow, hpower]
      exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hMpos.le _))
    · positivity
  · have htriv : X ≤ 2 := (div_le_iff₀ hMpos).2 (norm_phaseSum_le hM hlen)
    have hP' : 1 / P ≤ M ^ (-(t / 2)) :=
      hdec.trans (Real.rpow_le_rpow_of_exponent_le hM (by linarith))
    have htwo : 2 ≤ 4 * (1 / P) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hPpos]
      linarith
    calc
      X ≤ 2 := htriv
      _ ≤ 4 * (1 / P) := htwo
      _ ≤ K' * M ^ (-(t / 2)) := by
        exact mul_le_mul (by dsimp [K']; linarith) hP' (by positivity) (by dsimp [K']; positivity)

private theorem interval_bounds (k : ℕ) (hk : 1 ≤ k) (C a : ℝ)
    (hC : 1 ≤ C) (ha : 0 < a) (ha' : a < 1 / 4) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ IntervalBound k C a δ K := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      exact ⟨a, 9 + 2 * C, ha, by positivity, first_interval_bound hC⟩
    · have hk' : 1 ≤ k := by omega
      obtain ⟨δ, K, hδ, hK, hb⟩ := ih hk' (a / 4) (by linarith) (by linarith)
      exact ⟨min (a / 4) δ / 2, 6 * (3 + K), div_pos (lt_min (by linarith) hδ) (by norm_num),
        by positivity, next_interval_bound hk' ha ha' hδ hK hb⟩

/-- A monotone derivative in the indicated range gives a power saving uniformly
over the integer points of every subinterval. -/
theorem monotoneDerivativeCancellation : DerivativeSpec.cancellation := by
  intro k C a hk hC ha ha'
  obtain ⟨δ, K, hδ, hK, bound⟩ := interval_bounds k hk C a hC ha ha'
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro M lam I D hM hlo hhi hI hlen hd hm hb s hs hmem
  have hM1 : 1 ≤ M := by
    by_contra! h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hcmp := (Real.rpow_le_rpow_left_iff_of_base_lt_one hM h).mp (hlo.trans hhi)
    linarith
  by_cases he : s.Nonempty
  · let l := s.min' he
    let u := s.max' he
    have hl := hmem l (Finset.min'_mem _ _)
    have hu := hmem u (Finset.max'_mem _ _)
    have hsub : Set.Icc (l : ℝ) (u : ℝ) ⊆ I := hI.out hl hu
    have hint : Set.Ioo (l : ℝ) (u : ℝ) ⊆ interior I := by
      rw [← interior_Icc]
      exact interior_mono hsub
    have hId : HasPhaseDerivatives D (Set.Icc (l : ℝ) (u : ℝ)) k :=
      ⟨hd.1.mono hsub, fun j hj x hx => hd.2 j hj x (interior_mono hsub hx)⟩
    have hs' : s = Finset.Icc l u := by
      ext n
      rw [Finset.mem_Icc]
      exact ⟨fun hn => ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩,
        fun hn => hs.out (Finset.min'_mem _ _) (Finset.max'_mem _ _) hn⟩
    have hr := (div_le_iff₀ hM).mp
      (bound M lam l u D hM1 hlo hhi (hlen _ hl _ hu) hId
        (hm.elim (fun h => Or.inl (h.mono hint)) (fun h => Or.inr (h.mono hint)))
        (fun x hx => hb x (hint hx)))
    have hc : K * M ^ (-δ) * M = K * M ^ (1 - δ) := by
      rw [mul_assoc, ← Real.rpow_add_one hM.ne']
      congr 2
      ring
    rw [hs', ← hc]
    simpa only [phaseSum, oscillation, Int.ceil_intCast, Int.floor_intCast] using hr
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty, norm_zero]
    positivity

/-- The uniform cancellation estimate phrased directly for real subintervals. -/
theorem monotoneDerivativeCancellationOn (k : ℕ) (C a : ℝ)
    (hk : 1 ≤ k) (hC : 1 ≤ C) (ha : 0 < a) (ha' : a < 1 / 4) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (M lam : ℝ) (I : Set ℝ) (D : ℕ → ℝ → ℝ), 0 < M →
        M ^ (-(k : ℝ) + a) ≤ lam → lam ≤ M ^ (-a) →
        Set.OrdConnected I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
        HasPhaseDerivatives D I k →
        (MonotoneOn (D k) (interior I) ∨ AntitoneOn (D k) (interior I)) →
        (∀ x ∈ interior I, lam ≤ |D k x| ∧ |D k x| ≤ C * lam) →
        ∀ J : Set ℝ, Set.OrdConnected J → J ⊆ I →
          ∀ hfin : Set.Finite ((fun n : ℤ => (n : ℝ)) ⁻¹' J),
            ‖∑ n ∈ hfin.toFinset, Complex.exp ((D 0 (n : ℝ) : ℂ) * Complex.I)‖ ≤
              K * M ^ (1 - δ) := by
  obtain ⟨δ, K, hδ, hK, bound⟩ := monotoneDerivativeCancellation k C a hk hC ha ha'
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro M lam I D hM hlo hhi hI hlen hd hm hb J hJ hJI hfin
  apply bound M lam I D hM hlo hhi hI hlen hd hm hb hfin.toFinset
  · rw [Set.Finite.coe_toFinset]
    exact hJ.preimage_mono (fun _ _ h => by exact_mod_cast h)
  · intro n hn
    exact hJI (by simpa using hn)

end ComplexShiftLimits

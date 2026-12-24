import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LHeights
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepthDef

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

private theorem sliceHeight_pos {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : ℤ) : 0 < annulusSliceHeight p q a b j := by
  unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
  split <;> assumption

theorem annulusSliceMap_rescale : Specs.YeChenExp.LHeights.annulusSliceMap_rescale_type := by
  intro f chart U V p q a b a' b' ha hb ha' hb' j x t
  simp only [Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
    Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate,
    mul_div_cancel_right₀ _ (sliceHeight_pos ha hb j).ne',
    mul_div_cancel_right₀ _ (sliceHeight_pos ha' hb' j).ne']

private theorem returnGCD_pos_of_pos {p q : ℕ} (hp : 0 < p) : 0 < returnGCD p q :=
  Nat.gcd_pos_of_pos_left _ hp

private theorem returnHeight_pos_of_pos {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < returnHeight p q a b := by
  change 0 < ((q : ℝ) * a + (p : ℝ) * b) / (returnGCD p q : ℝ)
  exact div_pos (add_pos (mul_pos (Nat.cast_pos.mpr hq) ha) (mul_pos (Nat.cast_pos.mpr hp) hb))
    (Nat.cast_pos.mpr (returnGCD_pos_of_pos hp))

private theorem annulusTime_cast {p q : ℕ} (hT : 0 < returnTime p q) (j : ℤ) :
    (annulusTime p q j : ℤ) = j * (p : ℤ) % (returnTime p q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hT.ne'))

private theorem annulusTime_succ_cast {p q : ℕ} (hT : 0 < returnTime p q) (j : ℤ) :
    (annulusTime p q (j + 1) : ℤ) =
      if annulusTime p q j < q then (annulusTime p q j : ℤ) + p
      else (annulusTime p q j : ℤ) - q := by
  have hBounds : (annulusTime p q j : ℤ) < (returnTime p q : ℤ) := by
    rw [annulusTime_cast hT]
    exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hT)
  have hStep : (annulusTime p q (j + 1) : ℤ) =
      ((annulusTime p q j : ℤ) + p) % (returnTime p q : ℤ) := by
    rw [annulusTime_cast hT (j + 1), annulusTime_cast hT j, Int.emod_add_emod, add_mul, one_mul]
  rw [hStep]
  change (annulusTime p q j : ℤ) < ((p + q : ℕ) : ℤ) at hBounds
  change _ % ((p + q : ℕ) : ℤ) = _
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have hRewrite : (annulusTime p q j : ℤ) + p =
        ((annulusTime p q j : ℤ) - q) + ((p + q : ℕ) : ℤ) := by omega
    rw [hRewrite, Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem annulusTime_period {p q : ℕ} (hT : 0 < returnTime p q) :
    annulusTime p q (returnSliceCount p q : ℤ) = 0 := by
  have hProd : returnSliceCount p q * p =
      returnTime p q * (p / returnGCD p q) := by
    have hp := Nat.div_mul_cancel (Nat.gcd_dvd_left p (returnTime p q))
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_right p (returnTime p q))
    change p / returnGCD p q * returnGCD p q = p at hp
    change returnSliceCount p q * returnGCD p q = returnTime p q at h
    calc
      _ = returnSliceCount p q * (p / returnGCD p q * returnGCD p q) := by rw [hp]
      _ = (returnSliceCount p q * returnGCD p q) * (p / returnGCD p q) := by ac_rfl
      _ = _ := by rw [h]
  have hProdInt := congrArg (fun n : ℕ => (n : ℤ)) hProd
  push_cast at hProdInt
  have hZero : (annulusTime p q (returnSliceCount p q : ℤ) : ℤ) = 0 := by
    rw [annulusTime_cast hT, hProdInt, Int.mul_emod_right]
  exact_mod_cast hZero

/-- The slice increments telescope to the prescribed circumference. -/
private theorem annulusBaseHeight_period {p q : ℕ} (hp : 0 < p) (a b : ℝ) :
    annulusBaseHeight p q a b (returnSliceCount p q : ℤ) = returnHeight p q a b := by
  have hT : 0 < returnTime p q := by change 0 < p + q; omega
  have hMass (j : ℕ) :
      (returnTime p q : ℝ) * annulusBaseHeight p q a b j =
        (j : ℝ) * ((q : ℝ) * a + (p : ℝ) * b) +
          (annulusTime p q j : ℝ) * (a - b) := by
    induction j with
    | zero =>
      simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
    | succ j ih =>
      have hB := sub_eq_iff_eq_add.mp (annulusBaseHeight_succ p q a b (j : ℤ))
      rw [Nat.cast_succ, Nat.cast_succ, hB, mul_add, ih]
      have hTime := annulusTime_succ_cast hT (j : ℤ)
      unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
      change ((p + q : ℕ) : ℝ) * _ + _ = _
      push_cast
      by_cases h : annulusTime p q (j : ℤ) < q
      · rw [ite_eq_left h] at hTime ⊢
        have hReal := congrArg (fun x : ℤ => (x : ℝ)) hTime
        push_cast at hReal
        rw [hReal]
        ring
      · rw [ite_eq_right h] at hTime ⊢
        have hReal := congrArg (fun x : ℤ => (x : ℝ)) hTime
        push_cast at hReal
        rw [hReal]
        ring
  have h := hMass (returnSliceCount p q)
  rw [annulusTime_period hT, Nat.cast_zero, zero_mul, add_zero] at h
  have hg : 0 < (returnGCD p q : ℝ) := Nat.cast_pos.mpr (returnGCD_pos_of_pos hp)
  have hPeriod : (returnSliceCount p q : ℝ) * (returnGCD p q : ℝ) =
      (returnTime p q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p (returnTime p q))
  change _ = ((q : ℝ) * a + (p : ℝ) * b) / (returnGCD p q : ℝ)
  apply (eq_div_iff hg.ne').2
  have hL : 0 < (returnSliceCount p q : ℝ) := by
    have hQuot := (div_eq_iff hg.ne').2 hPeriod.symm
    rw [← hQuot]
    exact div_pos (Nat.cast_pos.mpr hT) hg
  rw [← hPeriod, mul_assoc] at h
  simpa only [mul_comm (returnGCD p q : ℝ)] using mul_left_cancel₀ hL.ne' h

private theorem crossSection_eq_sliceRange {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) :
    annulusCrossSection (annulusPhi f chart U V p q a b) x =
      {z | ∃ j : ℕ, j < returnSliceCount p q ∧ ∃ t ∈ Ico (0 : ℝ) 1,
        annulusSliceMap f chart U V p q a b j x (t * annulusSliceHeight p q a b j) = z} := by
  let H := returnHeight p q a b
  have hH : 0 < H := returnHeight_pos_of_pos hp hq ha hb
  let : Fact (0 < H) := ⟨hH⟩
  let B := fun j : ℕ => annulusBaseHeight p q a b j
  have hB0 : B 0 = 0 := annulusBaseHeight_zero p q a b
  have hBL : B (returnSliceCount p q) = H := annulusBaseHeight_period hp a b
  have hInc (j : ℕ) : B (j + 1) - B j = annulusSliceHeight p q a b j := by
    simpa only [B, Nat.cast_succ] using annulusBaseHeight_succ p q a b (j : ℤ)
  have hMono : Monotone B := (strictMono_nat_of_lt_succ fun j =>
    sub_pos.mp ((hInc j).symm ▸ sliceHeight_pos ha hb (j : ℤ))).monotone
  have hPart (k : ℕ) {y : ℝ} (hy : y ∈ Ico (B 0) (B k)) :
      ∃ j : ℕ, j < k ∧ y ∈ Ico (B j) (B (j + 1)) := by
    induction k with
    | zero => exact False.elim ((not_lt_of_ge hy.1) hy.2)
    | succ k ih =>
      by_cases h : y < B k
      · obtain ⟨j, hj, hs⟩ := ih ⟨hy.1, h⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_gt h, hy.2⟩
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    let y := (AddCircle.equivIco H 0 s).1
    have hy : y ∈ Ico 0 H := by
      simpa only [zero_add] using (AddCircle.equivIco H 0 s).2
    have hs : (y : AddCircle H) = s := by
      change (AddCircle.equivIco H 0).symm (AddCircle.equivIco H 0 s) = s
      exact Equiv.symm_apply_apply _ _
    obtain ⟨j, hj, hSlice⟩ := hPart (returnSliceCount p q) (by rwa [hB0, hBL])
    let ell := annulusSliceHeight p q a b j
    have he : 0 < ell := sliceHeight_pos ha hb _
    let t := (y - B j) / ell
    have ht : t ∈ Ico (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hSlice.1) he.le, (div_lt_iff₀ he).2 ?_⟩
      rw [one_mul, ← (show B (j + 1) - B j = ell from hInc j)]
      exact sub_lt_sub_right hSlice.2 _
    refine ⟨j, hj, t, ht, ?_⟩
    rw [← hs, annulusPhi_on_slice ha hb hH hj hy (by simpa only [B, Nat.cast_succ] using hSlice)]
    rw [div_mul_cancel₀ _ he.ne']
  · rintro ⟨j, hj, t, ht, rfl⟩
    let ell := annulusSliceHeight p q a b j
    have he : 0 < ell := sliceHeight_pos ha hb _
    let y := B j + t * ell
    have hSlice : y ∈ Ico (B j) (B (j + 1)) := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg ht.1 he.le), ?_⟩
      have hlt := mul_lt_mul_of_pos_right ht.2 he
      rw [one_mul] at hlt
      change B j + t * ell < B (j + 1)
      linarith [show B (j + 1) - B j = ell from hInc j]
    have hy : y ∈ Ico 0 H := by
      refine ⟨?_, ?_⟩
      · rw [← hB0]
        exact (hMono (Nat.zero_le j)).trans hSlice.1
      · rw [← hBL]
        exact hSlice.2.trans_le (hMono (Nat.succ_le_of_lt hj))
    refine ⟨(y : AddCircle H), ?_⟩
    rw [annulusPhi_on_slice ha hb hH hj hy (by simpa only [B, Nat.cast_succ] using hSlice)]
    have hv : y - B j = t * ell := by dsimp [y]; ring
    rw [show annulusBaseHeight p q a b (j : ℤ) = B j from rfl, hv]

theorem annulusCrossSection_rescale :
    Specs.YeChenExp.LHeights.annulusCrossSection_rescale_type := by
  intro f chart U V p q a b a' b' hp hq ha hb ha' hb' x
  dsimp only
  have h := annulusSliceMap_rescale (f := f) (chart := chart) (U := U) (V := V)
    (p := p) (q := q) ha hb ha' hb'
  have hCross : annulusCrossSection (annulusPhi f chart U V p q a' b') x =
      annulusCrossSection (annulusPhi f chart U V p q a b) x := by
    rw [crossSection_eq_sliceRange hp hq ha' hb', crossSection_eq_sliceRange hp hq ha hb]
    simp only [h]
  exact ⟨hCross, by
    unfold Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
    dsimp only [annulusCrossSection, annulusPhi] at hCross
    rw [hCross]⟩

theorem returnHeight_relative_error : Specs.YeChenExp.LHeights.returnHeight_relative_error_type := by
  intro p q a b a' b' hp hq ha hb
  let A := (q : ℝ) * a
  let B := (p : ℝ) * b
  let e := a' / a - 1
  let f := b' / b - 1
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hq) ha
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hp) hb
  have hS : 0 < A + B := add_pos hA hB
  have hg : 0 < (returnGCD p q : ℝ) := Nat.cast_pos.mpr (returnGCD_pos_of_pos hp)
  have hRatio : returnHeight p q a' b' / returnHeight p q a b - 1 =
      (A * e + B * f) / (A + B) := by
    change (((q : ℝ) * a' + (p : ℝ) * b') / (returnGCD p q : ℝ)) /
      ((A + B) / (returnGCD p q : ℝ)) - 1 = _
    rw [div_div_div_cancel_right₀ hg.ne']
    apply (eq_div_iff hS.ne').2
    dsimp [A, B, e, f]
    field_simp
    ring
  rw [hRatio, abs_div, abs_of_pos hS]
  apply (div_le_iff₀ hS).2
  calc
    |A * e + B * f| ≤ |A * e| + |B * f| := abs_add_le _ _
    _ = A * |e| + B * |f| := by
      rw [abs_mul A e, abs_mul B f, abs_of_pos hA, abs_of_pos hB]
    _ ≤ A * max |e| |f| + B * max |e| |f| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hA.le)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hB.le)
    _ = max |e| |f| * (A + B) := by ring

theorem returnHeight_ratio_tendsto :
    Specs.YeChenExp.LHeights.returnHeight_ratio_tendsto_type := by
  intro ι l p q a' b' a b hpq ha hb hA hB
  have hA' : Tendsto (fun i => a' i / a) l (𝓝 1) := by
    simpa only [div_self ha.ne'] using hA.div_const a
  have hB' : Tendsto (fun i => b' i / b) l (𝓝 1) := by
    simpa only [div_self hb.ne'] using hB.div_const b
  rw [Metric.tendsto_nhds] at hA' hB' ⊢
  intro ε hε
  filter_upwards [hpq, hA' ε hε, hB' ε hε] with i hi hAi hBi
  rw [Real.dist_eq] at hAi hBi ⊢
  exact (returnHeight_relative_error hi.1 hi.2 ha hb).trans_lt (max_lt hAi hBi)

theorem depth_rescale : Specs.YeChenExp.LHeights.depth_rescale_type := by
  classical
  intro D φ H H' hH hH' z
  have hr : 0 < H' / H := div_pos hH' hH
  unfold Specs.YeChenExp.CDepthDef.depth
  by_cases hz : z ∈ D
  · simp only [hz, ite_true]
    by_cases hc : φ z = 0
    · simp only [hc, ite_true, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
    · simp only [hc, ite_false, ← ENNReal.ofReal_mul hr.le]
      congr 1
      field_simp [hH.ne', Real.pi_ne_zero]
  · simp only [hz, ite_false, mul_zero]

private theorem depth_bounded_of_eventually_le_double {ι : Type*} {l : Filter ι}
    {d d' : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, d' i ≤ 2 * d i)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in l, d i ≤ C) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in l, d' i ≤ C := by
  obtain ⟨C, hC, h⟩ := hb
  refine ⟨2 * C, ENNReal.mul_lt_top (by norm_num) hC, ?_⟩
  filter_upwards [hle, h] with i hi hCi
  exact hi.trans (mul_le_mul_right hCi 2)

private theorem depth_tendsto_top_of_eventually_le_double {ι : Type*} {l : Filter ι}
    {d d' : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, d' i ≤ 2 * d i)
    (hd : Tendsto d' l (𝓝 ∞)) : Tendsto d l (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat] at hd ⊢
  intro n
  filter_upwards [hle, hd (2 * n)] with i hi h
  by_contra! hn
  have h' := hi.trans (mul_le_mul_right hn 2)
  exact (not_lt_of_ge h') (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h)

theorem depth_rescale_asymptotics :
    Specs.YeChenExp.LHeights.depth_rescale_asymptotics_type := by
  intro ι l D φ H H' z hPos hRatio
  dsimp only
  have hClose := Metric.tendsto_nhds.mp hRatio (1 / 2) (by norm_num)
  have hBounds : ∀ᶠ i in l,
      depth (D i) (φ i) (H' i) (z i) ≤ 2 * depth (D i) (φ i) (H i) (z i) ∧
      depth (D i) (φ i) (H i) (z i) ≤ 2 * depth (D i) (φ i) (H' i) (z i) := by
    filter_upwards [hPos, hClose] with i hi hc
    rw [Real.dist_eq, abs_lt] at hc
    have hUpper : H' i / H i ≤ 2 := by linarith [hc.2]
    have hLower : (1 : ℝ) / 2 < H' i / H i := by linarith [hc.1]
    have hInv : H i / H' i ≤ 2 := by
      apply (div_le_iff₀ hi.2).2
      have h := (lt_div_iff₀ hi.1).1 hLower
      linarith
    simp only [depth]
    constructor
    · rw [depth_rescale hi.1 hi.2]
      exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hUpper) _
    · rw [depth_rescale hi.2 hi.1]
      exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hInv) _
  have hForward := hBounds.mono fun _ h => h.1
  have hBackward := hBounds.mono fun _ h => h.2
  exact ⟨⟨depth_bounded_of_eventually_le_double hBackward,
           depth_bounded_of_eventually_le_double hForward⟩,
         ⟨depth_tendsto_top_of_eventually_le_double hForward,
           depth_tendsto_top_of_eventually_le_double hBackward⟩⟩

end YeChenExp

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open MeasureTheory Function Filter
open scoped BigOperators ComplexInnerProductSpace

namespace ComplexShiftLimits.CharacterOrbits
open CharacterOrbitsSpec ResidueFourierSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem nextProduct (n : ℕ) (a : Fin n → ℤ) (A : Fin (n + 1) → Circle) :
    (∏ j : Fin n, A j.succ ^ a j) =
      A (Fin.last n) ^ (if h : 0 < n then a ⟨n - 1, by omega⟩ else 0) *
        ∏ j : Fin n, A j.castSucc ^
          (if h : 0 < j.val then a ⟨j.val - 1, by omega⟩ else 0 : ℤ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [Fin.val_succ, Nat.succ_pos', dite_true, Nat.add_sub_cancel,
      Fin.val_zero, lt_irrefl, dite_false, zpow_zero, one_mul]
    rw [mul_comm]
    congr 1

theorem shiftFormula : shiftFormulaStatement := by
  intro d m k T x
  constructor
  · intro i
    rw [show ShiftSpec.shift (TopCoordinatesSpec.binomialPhase (coefficients T x.2 i)) = _
      from ComplexShiftLimits.binomialPhaseShift (k i) (coefficients T x.2 i)]
    congr 1
    funext j
    by_cases h : j.val < k i
    · simp only [coefficients, h, dite_true, backgroundShift]
      congr 1
    · simp [coefficients, h]
  · intro v
    unfold modeFunction multiplier advanceMode advance backgroundShift
    rw [v.1.val.map_add_eq_mul, Fintype.prod_sigma, Fintype.prod_sigma]
    simp only [mul_zpow, zpow_add]
    simp_rw [Finset.prod_mul_distrib]
    have h (i : Fin m) :
        (∏ j : Fin (k i), coefficients T x.2 i j.succ ^ v.2 ⟨i, j⟩) =
          T i ^ penultimateExponent v.2 i *
          ∏ j : Fin (k i), x.2 ⟨i,j⟩ ^
            (if hj : 0 < j.val then v.2 ⟨i, ⟨j.val - 1, by omega⟩⟩ else 0 : ℤ) := by
      simpa only [coefficients, Fin.val_last, lt_irrefl, dite_false, Fin.val_castSucc,
        Fin.is_lt, dite_true, penultimateExponent] using
        nextProduct (k i) (fun j => v.2 ⟨i,j⟩) (coefficients T x.2 i)
    simp_rw [h, Finset.prod_mul_distrib]
    ac_rfl

private def recoverExponent (a : Fin n → ℤ) : ℕ → ℤ
  | 0 => if h : 0 < n then a ⟨0,h⟩ else 0
  | j + 1 => (if h : j + 1 < n then a ⟨j+1,h⟩ else 0) - recoverExponent a j

private theorem advance_surjective (k : Fin m → ℕ) :
    Surjective (advance (k := k)) := by
  intro a
  refine ⟨fun j => recoverExponent (fun b : Fin (k j.1) => a ⟨j.1,b⟩) j.2.val, ?_⟩
  funext ⟨i, j, hj⟩
  cases j with
  | zero => simp [advance, recoverExponent, hj]
  | succ j => simp [advance, recoverExponent, hj]

private theorem advance_injective (k : Fin m → ℕ) :
    Injective (advance (k := k)) := by
  intro a b hab
  funext ⟨i, j, hj⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h := congrFun hab ⟨i, ⟨j,hj⟩⟩
    change a ⟨i, ⟨j,hj⟩⟩ + (if hp : 0 < j then a ⟨i, ⟨j-1,by omega⟩⟩ else 0) =
      b ⟨i, ⟨j,hj⟩⟩ + (if hp : 0 < j then b ⟨i, ⟨j-1,by omega⟩⟩ else 0) at h
    split at h
    · rename_i hp
      rw [ih (j-1) (by omega) (by omega)] at h
      exact add_right_cancel h
    · exact add_right_cancel h

private theorem fixed_iff {k : Fin m → ℕ} (a : Exponent k) :
    Penultimate a ↔ advance a = a := by
  constructor
  · intro hp
    funext ⟨i, j, hj⟩
    unfold advance
    by_cases hpos : 0 < j
    · rw [dite_eq_left hpos, hp ⟨i, ⟨j-1, by omega⟩⟩
        (by change j - 1 + 1 < k i; omega), add_zero]
    · rw [dite_eq_right hpos, add_zero]
  · intro ha ⟨i, j, hj⟩ hj'
    change j+1 < k i at hj'
    have h := congrFun ha ⟨i, ⟨j+1,hj'⟩⟩
    simpa [advance] using h

private theorem below_orbit_injective {k : Fin m → ℕ} {a : Exponent k}
    (ha : ¬ Penultimate a) : Injective (fun n : ℕ => advance^[n] a) := by
  classical
  unfold Penultimate at ha
  push Not at ha
  obtain ⟨⟨i,j⟩, hj, hne⟩ := ha
  let P (r : ℕ) := ∃ h : r + 1 < k i, a ⟨i, ⟨r, by omega⟩⟩ ≠ 0
  have hex : ∃ r, P r := ⟨j.val, hj, hne⟩
  let r := Nat.find hex
  obtain ⟨hr, hne'⟩ : P r := Nat.find_spec hex
  have hz (l : ℕ) (hl : l < r) : a ⟨i, ⟨l, by omega⟩⟩ = 0 := by
    by_contra hn
    exact (Nat.find_min hex hl) ⟨by omega, hn⟩
  have hstable (n : ℕ) :
      (∀ l (hl : l < r), (advance^[n] a) ⟨i, ⟨l, by omega⟩⟩ = 0) ∧
      (advance^[n] a) ⟨i, ⟨r, by omega⟩⟩ = a ⟨i, ⟨r, by omega⟩⟩ := by
    induction n with
    | zero => exact ⟨hz, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro l hl
        change (advance^[n] a) ⟨i, ⟨l, by omega⟩⟩ +
          (if h : 0 < l then (advance^[n] a) ⟨i, ⟨l-1, by omega⟩⟩ else 0) = 0
        split
        · rw [ih.1 l hl, ih.1 (l-1) (by omega), add_zero]
        · rw [ih.1 l hl, add_zero]
      · change (advance^[n] a) ⟨i, ⟨r, by omega⟩⟩ +
          (if h : 0 < r then (advance^[n] a) ⟨i, ⟨r-1, by omega⟩⟩ else 0) = _
        split
        · rw [ih.2, ih.1 (r-1) (by omega), add_zero]
        · rw [ih.2, add_zero]
  have hlinear (n : ℕ) : (advance^[n] a) ⟨i, ⟨r+1,hr⟩⟩ =
      a ⟨i, ⟨r+1,hr⟩⟩ + (n : ℤ) * a ⟨i, ⟨r, by omega⟩⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (advance^[n] a) ⟨i, ⟨r+1,hr⟩⟩ + (advance^[n] a) ⟨i, ⟨r,by omega⟩⟩ = _
      rw [ih, (hstable n).2]
      push_cast
      ring
  intro n n' heq
  have he := congrFun heq ⟨i, ⟨r+1,hr⟩⟩
  change (advance^[n] a) _ = (advance^[n'] a) _ at he
  rw [hlinear, hlinear] at he
  exact_mod_cast mul_right_cancel₀ hne' (add_left_cancel he)

theorem exponentOrbits : exponentOrbitsStatement := by
  intro m k
  exact ⟨⟨advance_injective k, advance_surjective k⟩,
    fun a => ⟨fixed_iff a, below_orbit_injective⟩⟩

/-- The shift permutes the Fourier modes, including for negative translation times. -/
def modePermutation (d : Depth) (k : Fin m → ℕ) : Equiv.Perm (Mode d k) :=
  (Equiv.refl _).prodCongr (Equiv.ofBijective advance (exponentOrbits m k).1)

theorem integerOrbitInjective {d : Depth} {k : Fin m → ℕ} {v : Mode d k}
    (hv : ¬ Penultimate v.2) : Injective (fun n : ℤ => (modePermutation d k ^ n) v) := by
  let e := modePermutation d k
  have hnat (n : ℕ) : ((e ^ n) v).2 = (advance^[n]) v.2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, iterate_succ_apply']
      change advance ((e ^ n) v).2 = _
      rw [ih]
  have hnonperiodic (n : ℤ) (hn : 0 ≤ n) (hp : (e ^ n) v = v) : n = 0 := by
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast] at hp
    have he := congrArg Prod.snd hp
    rw [hnat] at he
    have : l = 0 := below_orbit_injective hv (show advance^[l] v.2 = advance^[0] v.2 from he)
    simp [this]
  have hordered (n l : ℤ) (h : n ≤ l) (he : (e ^ n) v = (e ^ l) v) : n = l := by
    have hp : (e ^ (l - n)) v = v := by
      rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, ← he,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    have := hnonperiodic (l - n) (by omega) hp
    omega
  intro n l he
  exact (le_total n l).elim (fun h => hordered n l h he) (fun h => (hordered l n h he.symm).symm)

/-- On a fixed mode only the last lower coefficient of each positive-degree entry appears. -/
theorem penultimateModeFunction {d : Depth} {k : Fin m → ℕ} (v : Mode d k)
    (hv : Penultimate v.2) (x : Background d k) :
    modeFunction v x = v.1.val x.1 *
      ∏ i, if h : 0 < k i then x.2 ⟨i, ⟨k i - 1, by omega⟩⟩ ^ penultimateExponent v.2 i
        else 1 := by
  classical
  rw [modeFunction, Fintype.prod_sigma]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : 0 < k i
  · rw [dite_eq_left hi, penultimateExponent, dite_eq_left hi,
      Finset.prod_eq_single ⟨k i - 1, by omega⟩]
    · intro j _ hj
      have hj' : j.val ≠ k i - 1 := fun he => hj (Fin.ext he)
      have hz : v.2 ⟨i,j⟩ = 0 := hv ⟨i,j⟩ (by change j.val + 1 < k i; have := j.isLt; omega)
      rw [hz, zpow_zero]
    · simp
  · rw [dite_eq_right hi]
    apply Finset.prod_eq_one
    intro j _
    exact (hi (Nat.zero_lt_of_lt j.isLt)).elim


private theorem penultimate_injective {k : Fin m → ℕ} {a b : Exponent k}
    (ha : Penultimate a) (hb : Penultimate b)
    (h : penultimateExponent a = penultimateExponent b) : a = b := by
  funext ⟨i,j,hj⟩
  by_cases hj' : j + 1 < k i
  · rw [ha _ hj', hb _ hj']
  · have hi : 0 < k i := by omega
    have he : k i - 1 = j := by omega
    simpa [penultimateExponent, hi, he] using congrFun h i

theorem independentTops_of_zero_degrees {k : Fin m → ℕ} (T : Fin m → Circle)
    (hk : ∀ i, k i = 0) : IndependentTops k T := by
  intro b hb hn
  exact (hn (funext fun i => hb i (hk i))).elim

theorem independentTops_single (k : ℕ) (T : Circle) (hT : ¬ IsOfFinOrder T) :
    IndependentTops (fun _ : Fin 1 => k) (fun _ => T) := by
  intro b _ hb n hn hpow
  have hb0 : b 0 ≠ 0 := by
    intro hz
    apply hb
    funext j
    rw [Subsingleton.elim j 0]
    exact hz
  apply hT
  refine isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨b 0 * (n : ℤ), mul_ne_zero hb0 (Int.natCast_ne_zero_iff_pos.mpr hn), ?_⟩
  rw [zpow_mul, zpow_natCast]
  simpa only [Fin.prod_univ_one] using hpow


theorem distinctMultipliers : distinctMultipliersStatement := by
  intro d m k T hT v w h
  change multiplier T v.val = multiplier T w.val at h
  obtain ⟨r, hr, hv⟩ := ResidueFourier.characterOrder d v.val.1
  obtain ⟨s, hs, hw⟩ := ResidueFourier.characterOrder d w.val.1
  have hpow := congrArg (fun c : Circle => c ^ (r*s)) h
  simp only [multiplier, mul_pow, pow_mul _ r s, hv, one_mul] at hpow
  have hew : (w.val.1.val (allOnes d) ^ r) ^ s = 1 := by
    rw [← pow_mul, mul_comm r s, pow_mul, hw, one_pow]
  have ht : (∏ i, T i ^ penultimateExponent v.val.2 i) ^ (r*s) =
      (∏ i, T i ^ penultimateExponent w.val.2 i) ^ (r*s) := by
    rw [hew, one_mul] at hpow
    simpa only [pow_mul] using hpow
  have hpen : penultimateExponent v.val.2 = penultimateExponent w.val.2 := by
    by_contra hneq
    have hnon : penultimateExponent v.val.2 - penultimateExponent w.val.2 ≠ 0 :=
      sub_ne_zero.mpr hneq
    refine hT _ (fun i hi => by simp [penultimateExponent, hi]) hnon _ (Nat.mul_pos hr hs) ?_
    simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      mul_pow, inv_pow, ht, mul_inv_cancel]
  have hex := penultimate_injective v.property w.property hpen
  have hch : v.val.1 = w.val.1 := by
    apply (ResidueFourier.multiplier d).2.2
    unfold multiplier at h
    rw [hex] at h
    exact mul_right_cancel h
  exact Subtype.ext (Prod.ext hch hex)

local instance : circleMeasure.IsHaarMeasure :=
  by change (Measure.haarMeasure _).IsHaarMeasure; infer_instance

local instance : IsProbabilityMeasure circleMeasure :=
  ShiftLimits.ProcessSpec.circleHaar.property

local instance (d : Depth) (k : Fin m → ℕ) : IsProbabilityMeasure (backgroundMeasure d k) :=
  inferInstanceAs (IsProbabilityMeasure ((haar d).prod (Measure.pi fun _ : LowerIndex k => circleMeasure)))

private def lowerShift {k : Fin m → ℕ} (T : Fin m → Circle) (A : Lower k) : Lower k :=
  fun j => A j * coefficients T A j.1 j.2.succ

private theorem continuous_coefficients {k : Fin m → ℕ} (i : Fin m) (j : Fin (k i + 1)) :
    Continuous (fun x : (Fin m → Circle) × Lower k => coefficients x.1 x.2 i j) := by
  unfold coefficients
  split
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_fst

private theorem continuous_lowerShift {k : Fin m → ℕ} :
    Continuous (fun x : (Fin m → Circle) × Lower k => lowerShift x.1 x.2) :=
  continuous_pi fun j =>
    ((continuous_apply j).comp continuous_snd).mul (continuous_coefficients j.1 j.2.succ)

private def recoverLower {k : Fin m → ℕ} (T : Fin m → Circle) (A : Lower k)
    (i : Fin m) : ℕ → Circle
  | 0 => T i
  | r + 1 =>
    if h : r < k i then A ⟨i, ⟨k i - 1 - r, by omega⟩⟩ / recoverLower T A i r else 1

private def lowerInverse {k : Fin m → ℕ} (T : Fin m → Circle) (A : Lower k) : Lower k :=
  fun j => recoverLower T A j.1 (k j.1 - j.2.val)

private theorem recoverLower_eq {k : Fin m → ℕ} (T : Fin m → Circle) (A : Lower k)
    (i : Fin m) (j : Fin (k i)) :
    lowerInverse T A ⟨i,j⟩ =
      A ⟨i,j⟩ / coefficients T (lowerInverse T A) i j.succ := by
  have hj := j.isLt
  have he : k i - j.val = (k i - (j.val + 1)) + 1 := by omega
  have hlt : k i - (j.val + 1) < k i := by omega
  have hj' : k i - 1 - (k i - (j.val + 1)) = j.val := by omega
  simp only [lowerInverse, he, recoverLower, hlt, dite_true, hj', coefficients, Fin.val_succ]
  by_cases hk : j.val + 1 < k i
  · simp [hk]
  · have hz : k i - (j.val + 1) = 0 := by omega
    simp [hk, hz, recoverLower]

private theorem lowerShift_rightInverse {k : Fin m → ℕ} (T : Fin m → Circle) :
    RightInverse (lowerInverse (k := k) T) (lowerShift T) := by
  intro A
  funext ⟨i,j⟩
  change lowerInverse T A ⟨i,j⟩ * coefficients T (lowerInverse T A) i j.succ = _
  rw [recoverLower_eq, div_mul_cancel]

private theorem lowerShift_injective {k : Fin m → ℕ} (T : Fin m → Circle) :
    Injective (lowerShift (k := k) T) := by
  intro A B hab
  funext ⟨i,j⟩
  suffices h : ∀ n (l : Fin (k i)), k i - l.val = n → A ⟨i,l⟩ = B ⟨i,l⟩ by
    exact h _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl
    have hl' := l.isLt
    have h := congrFun hab ⟨i,l⟩
    change A ⟨i,l⟩ * coefficients T A i l.succ =
      B ⟨i,l⟩ * coefficients T B i l.succ at h
    suffices he : coefficients T A i l.succ = coefficients T B i l.succ by
      rw [he] at h
      exact mul_right_cancel h
    by_cases hnext : l.val + 1 < k i
    · simpa only [coefficients, Fin.val_succ, hnext, dite_true] using
        ih (k i - (l.val + 1)) (by omega) ⟨l.val+1,hnext⟩ rfl
    · simp [coefficients, hnext]

private theorem continuous_lowerInverse {k : Fin m → ℕ} (T : Fin m → Circle) :
    Continuous (lowerInverse (k := k) T) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  change Continuous fun A => recoverLower T A i (k i - j.val)
  generalize k i - j.val = n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    unfold recoverLower
    split
    · exact (continuous_apply _).mul ih.inv
    · exact continuous_const

private theorem lowerMeasurePreserving {k : Fin m → ℕ} (T : Fin m → Circle) :
    MeasurePreserving (lowerShift (k := k) T)
      (Measure.pi fun _ : LowerIndex k => circleMeasure)
      (Measure.pi fun _ : LowerIndex k => circleMeasure) := by
  let μ := Measure.pi fun _ : LowerIndex k => circleMeasure
  let f : Lower k →* Lower k :=
    { toFun := lowerShift 1
      map_one' := by ext j; simp [lowerShift, coefficients]
      map_mul' := by
        intro A B
        funext j
        simp only [lowerShift, coefficients, Pi.mul_apply]
        split
        · simp [mul_comm, mul_left_comm, mul_assoc]
        · simp }
  have hf : Continuous f :=
    continuous_lowerShift.comp (continuous_const.prodMk continuous_id)
  have hs : Surjective f := (lowerShift_rightInverse (k := k) 1).surjective
  have : (μ.map f).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure μ f hf hs
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hmp : MeasurePreserving f μ μ :=
    ⟨hf.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have hfac : lowerShift (k := k) T = fun A => f A * lowerShift T 1 := by
    funext A j
    simp only [f, lowerShift, Pi.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, coefficients]
    split <;> simp
  rw [hfac]
  exact (measurePreserving_mul_right μ (lowerShift T 1)).comp hmp

theorem stationary : stationaryStatement := by
  intro d m k T
  have hrot : MeasurePreserving (fun z : Residues d => z + allOnes d) (haar d) (haar d) :=
    measurePreserving_add_right (haar d) (allOnes d)
  refine ⟨hrot.prod (lowerMeasurePreserving (k := k) T), ?_⟩
  let e : Lower k ≃ᵐ Lower k :=
    { toFun := lowerShift T
      invFun := lowerInverse T
      left_inv := fun A => lowerShift_injective T (lowerShift_rightInverse T (lowerShift T A))
      right_inv := lowerShift_rightInverse T
      measurable_toFun := (lowerMeasurePreserving T).measurable
      measurable_invFun := (continuous_lowerInverse T).measurable }
  exact ⟨(MeasurableEquiv.addRight (allOnes d)).prodCongr e, rfl⟩

private def trivialMode (d : Depth) (k : Fin m → ℕ) : Mode d k :=
  (⟨1, continuous_const⟩, 0)

private theorem mode_one {d : Depth} {k : Fin m → ℕ} (x : Background d k) :
    modeFunction (trivialMode d k) x = 1 := by
  simp [modeFunction, trivialMode]

private theorem continuous_mode {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    Continuous (modeFunction v) :=
  (v.1.property.comp continuous_fst).mul
    (continuous_finsetProd _ fun j _ => ((continuous_apply j).comp continuous_snd).zpow _)

private def modeTest {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    C(Background d k, ℂ) :=
  ⟨fun x => (modeFunction v x : ℂ), continuous_subtype_val.comp (continuous_mode v)⟩

private def modeVector {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    Lp ℂ 2 (backgroundMeasure d k) :=
  ContinuousMap.toLp 2 _ ℂ (modeTest v)

private theorem modeVector_ae {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    (modeVector v : Background d k → ℂ) =ᵐ[backgroundMeasure d k] modeTest v :=
  ContinuousMap.coeFn_toLp _ _

private theorem circleMoment (a : ℤ) :
    (∫ z, ((z ^ a : Circle) : ℂ) ∂circleMeasure) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [ite_eq_right ha]
    let c := Circle.exp (Real.pi / (a : ℝ))
    have hcast : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hc : c ^ a ≠ 1 := by
      dsimp [c]
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hcast]
      exact Circle.exp_pi_ne_one
    have hc' : ((c ^ a : Circle) : ℂ) ≠ 1 := by
      exact fun h => hc (Circle.coe_eq_one.mp h)
    have h := integral_mul_left_eq_self (μ := circleMeasure)
      (fun z : Circle => ((z ^ a : Circle) : ℂ)) c
    simp only [mul_zpow, Circle.coe_mul, integral_const_mul] at h
    have hzero : (((c ^ a : Circle) : ℂ) - 1) *
        (∫ z, ((z ^ a : Circle) : ℂ) ∂circleMeasure) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc')

private theorem star_circle (z : Circle) : star (z : ℂ) = (z⁻¹ : Circle) :=
  (Circle.coe_inv_eq_conj z).symm

private theorem torusInner {k : Fin m → ℕ} (a b : Exponent k) :
    (∫ A, star ((↑(∏ j : LowerIndex k, A j ^ a j : Circle)) : ℂ) *
      ((↑(∏ j : LowerIndex k, A j ^ b j : Circle)) : ℂ)
      ∂(Measure.pi fun _ : LowerIndex k => circleMeasure)) = if a = b then 1 else 0 := by
  classical
  have hp (A : Lower k) :
      star ((↑(∏ j : LowerIndex k, A j ^ a j : Circle)) : ℂ) *
        ((↑(∏ j : LowerIndex k, A j ^ b j : Circle)) : ℂ) =
        ∏ j : LowerIndex k, ((↑(A j ^ (b j - a j) : Circle)) : ℂ) := by
    rw [star_circle, ← Circle.coe_mul]
    have hm := map_prod Circle.coeHom (fun j : LowerIndex k => A j ^ (b j - a j)) Finset.univ
    simp only [Circle.coeHom_apply] at hm
    rw [← hm]
    apply congrArg (fun z : Circle => (z : ℂ))
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [zpow_sub, mul_comm]
  calc
    _ = ∫ A : Lower k, ∏ j : LowerIndex k, ((↑(A j ^ (b j - a j) : Circle)) : ℂ)
          ∂(Measure.pi fun _ : LowerIndex k => circleMeasure) :=
      integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = _ := ?_
  rw [integral_fintype_prod_eq_prod (E := fun _ : LowerIndex k => Circle)
    (fun j z => ((↑(z ^ (b j - a j) : Circle)) : ℂ)) (μ := fun _ => circleMeasure)]
  simp_rw [circleMoment]
  by_cases hab : a = b
  · simp [hab]
  · obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
      by_contra! hh
      exact hab (funext hh).symm
    rw [ite_eq_right hab]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (sub_ne_zero.mpr hj))

private theorem residueInner (d : Depth) (a b : Character d) :
    (∫ z, star (a.val z : ℂ) * (b.val z : ℂ) ∂haar d) = if a = b then 1 else 0 := by
  classical
  obtain ⟨_, B, hB, _⟩ := ResidueFourier.fourierBasis d
  rw [← (orthonormal_iff_ite.mp B.orthonormal a b), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hB a, hB b] with z ha hb
  simp [ha, hb, RCLike.inner_apply, mul_comm]

private theorem orthonormal_modes (d : Depth) (k : Fin m → ℕ) :
    Orthonormal ℂ (modeVector (d := d) (k := k)) := by
  classical
  rw [orthonormal_iff_ite]
  intro v w
  rcases v with ⟨a,b⟩
  rcases w with ⟨a',b'⟩
  rw [L2.inner_def]
  calc
    _ = ∫ x, (star (a.val x.1 : ℂ) * (a'.val x.1 : ℂ)) *
        (star ((↑(∏ j : LowerIndex k, x.2 j ^ b j : Circle)) : ℂ) *
          ((↑(∏ j : LowerIndex k, x.2 j ^ b' j : Circle)) : ℂ)) ∂backgroundMeasure d k := by
        apply integral_congr_ae
        filter_upwards [modeVector_ae (d := d) (k := k) (a,b), modeVector_ae (d := d)
          (k := k) (a',b')] with x h1 h2
        simp only [h1, h2, modeTest, modeFunction, ContinuousMap.coe_mk, RCLike.inner_apply,
          Circle.coe_mul]
        change _ * star (_ * _) = _
        rw [star_mul]
        ac_rfl
    _ = _ := by
      rw [backgroundMeasure,
        integral_prod_mul (fun z : Residues d => star (a.val z : ℂ) * (a'.val z : ℂ))
          (fun A : Lower k => star ((↑(∏ j : LowerIndex k, A j ^ b j : Circle)) : ℂ) *
            ((↑(∏ j : LowerIndex k, A j ^ b' j : Circle)) : ℂ)),
        residueInner, torusInner]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

private def modeMul {d : Depth} {k : Fin m → ℕ} (v w : Mode d k) : Mode d k :=
  (⟨v.1.val * w.1.val, v.1.property.mul w.1.property⟩, v.2 + w.2)

private def modeInv {d : Depth} {k : Fin m → ℕ} (v : Mode d k) : Mode d k :=
  (⟨v.1.val⁻¹, by
    change Continuous (fun x : Residues d => v.1.val (-x))
    exact v.1.property.comp continuous_neg⟩, -v.2)

private theorem modeTest_mul {d : Depth} {k : Fin m → ℕ} (v w : Mode d k) :
    modeTest v * modeTest w = modeTest (modeMul v w) := by
  ext x
  simp only [modeTest, modeFunction, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    modeMul, AddChar.mul_apply, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Circle.coe_mul]
  ac_rfl

private theorem modeTest_star {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    star (modeTest v) = modeTest (modeInv v) := by
  ext x
  change star ((modeFunction v x : Circle) : ℂ) = (modeFunction (modeInv v) x : ℂ)
  rw [star_circle]
  apply congrArg (fun z : Circle => (z : ℂ))
  simp only [modeInv, modeFunction, Pi.neg_apply, AddChar.inv_apply', zpow_neg,
    Finset.prod_inv_distrib, mul_inv_rev]
  exact mul_comm _ _

private abbrev ModeSpan (d : Depth) (k : Fin m → ℕ) :=
  Submodule.span ℂ (Set.range (modeTest (d := d) (k := k)))

private def modeAlgebra (d : Depth) (k : Fin m → ℕ) : StarSubalgebra ℂ C(Background d k, ℂ) where
  carrier := ModeSpan d k
  zero_mem' := (ModeSpan d k).zero_mem
  add_mem' := (ModeSpan d k).add_mem
  one_mem' := by
    have h : modeTest (trivialMode d k) = 1 := by ext x; simp [modeTest, mode_one]
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  algebraMap_mem' c := by
    have h : modeTest (trivialMode d k) = 1 := by ext x; simp [modeTest, mode_one]
    rw [Algebra.algebraMap_eq_smul_one, ← h]
    exact (ModeSpan d k).smul_mem c (Submodule.subset_span (Set.mem_range_self _))
  mul_mem' := by
    intro p q hp hq
    have h := Submodule.mul_mem_mul hp hq
    change _ ∈ ModeSpan d k * ModeSpan d k at h
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨v,rfl⟩, _, ⟨w,rfl⟩, rfl⟩
    change modeTest v * modeTest w ∈ ModeSpan d k
    rw [modeTest_mul]
    exact Submodule.subset_span (Set.mem_range_self _)
  star_mem' := by
    intro p hp
    change star p ∈ ModeSpan d k
    change p ∈ ModeSpan d k at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨v,rfl⟩ := hp
        rw [modeTest_star]
        exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simp
    | add p q _ _ hp hq => simpa only [star_add] using (ModeSpan d k).add_mem hp hq
    | smul c p _ hp => simpa only [star_smul] using (ModeSpan d k).smul_mem (star c) hp

private theorem modeAlgebra_separates (d : Depth) (k : Fin m → ℕ) :
    (modeAlgebra d k).SeparatesPoints := by
  classical
  intro x y hxy
  by_cases h : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun h' => hxy (Prod.ext h h')
    obtain ⟨j,hj⟩ : ∃ j, x.2 j ≠ y.2 j := by
      by_contra! hc
      exact hn (funext hc)
    let v : Mode d k := (⟨1, continuous_const⟩, Pi.single j 1)
    refine ⟨modeTest v, ⟨_, Submodule.subset_span (Set.mem_range_self v), rfl⟩, ?_⟩
    have he (z : Background d k) : modeTest v z = (z.2 j : ℂ) := by
      change (modeFunction v z : ℂ) = _
      simp only [v, modeFunction, AddChar.one_apply, one_mul]
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    exact fun heq => hj (Circle.coe_injective ((he x).symm.trans (heq.trans (he y))))
  · have hn : ∃ q : Modulus d, finiteResidue q x.1 ≠ finiteResidue q y.1 := by
      by_contra! hc
      exact h (Subtype.ext (funext hc))
    obtain ⟨q,hq⟩ := hn
    let ψ : AddChar (ZMod q.val) Circle := ZMod.toCircle
    have hψ : Injective ψ := ZMod.injective_toCircle
    let χ : Character d := ⟨ψ.compAddMonoidHom (finiteResidue q),
      (continuous_of_discreteTopology (f := ψ)).comp ((continuous_apply q).comp continuous_subtype_val)⟩
    let v : Mode d k := (χ, 0)
    refine ⟨modeTest v, ⟨_, Submodule.subset_span (Set.mem_range_self v), rfl⟩, ?_⟩
    intro hc
    have he (z : Background d k) : modeTest v z = (ψ (finiteResidue q z.1) : ℂ) := by
      change (modeFunction v z : ℂ) = _
      simp [modeFunction, v, χ]
    exact hq (hψ (Circle.coe_injective ((he x).symm.trans (hc.trans (he y)))))

theorem basis : basisStatement := by
  intro d m k
  have hd : Dense (ModeSpan d k : Set C(Background d k, ℂ)) := by
    intro f
    change f ∈ (modeAlgebra d k).topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
        (modeAlgebra_separates d k)]
    trivial
  let L : C(Background d k, ℂ) →L[ℂ] Lp ℂ 2 (backgroundMeasure d k) :=
    ContinuousMap.toLp 2 (backgroundMeasure d k) ℂ
  have : Countable (Modulus d) := inferInstanceAs (Countable {q : ℕ // _})
  have : TopologicalSpace.PseudoMetrizableSpace (∀ q : Modulus d, ZMod q.val) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (Residues d) :=
    TopologicalSpace.PseudoMetrizableSpace.subtype
      ((residueSystem d).range : Set (∀ q : Modulus d, ZMod q.val))
  have hL : DenseRange L := ContinuousMap.toLp_denseRange ℂ _ ℂ (by simp)
  have hspan : Dense (Submodule.span ℂ (Set.range (modeVector (d := d) (k := k))) : Set (Lp ℂ 2 (backgroundMeasure d k))) := by
    refine hL.dense_of_mapsTo L.continuous hd ?_
    intro f hf
    have hh := Submodule.mem_map_of_mem (f := L.toLinearMap) hf
    rw [Submodule.map_span] at hh
    exact Submodule.span_mono (by rintro _ ⟨_,⟨v,rfl⟩,rfl⟩; exact ⟨v,rfl⟩) hh
  let b := HilbertBasis.mk (orthonormal_modes d k) (by
    intro x _
    exact hspan x)
  refine ⟨b, fun v => ?_⟩
  have hb : ⇑b = modeVector := HilbertBasis.coe_mk _ _
  change ((⇑b) v : Background d k → ℂ) =ᵐ[_] _
  rw [hb]
  exact modeVector_ae v

private theorem advanceMode_fixed {d : Depth} {k : Fin m → ℕ} (v : Mode d k)
    (hv : Penultimate v.2) : advanceMode v = v :=
  Prod.ext rfl ((fixed_iff _).mp hv)

private theorem advanceMode_iterate {d : Depth} {k : Fin m → ℕ} (v : Mode d k) (n : ℕ) :
    (advanceMode^[n]) v = (v.1, advance^[n] v.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, advanceMode]

private theorem advanceMode_orbit_injective {d : Depth} {k : Fin m → ℕ} {v : Mode d k}
    (hv : ¬ Penultimate v.2) : Injective (fun n : ℕ => advanceMode^[n] v) := by
  intro n n' h
  change advanceMode^[n] v = advanceMode^[n'] v at h
  rw [advanceMode_iterate, advanceMode_iterate] at h
  exact below_orbit_injective hv (congrArg Prod.snd h)

private theorem shift_basis {d : Depth} {k : Fin m → ℕ} (T : Fin m → Circle)
    (h : MeasurePreserving (backgroundShift (d := d) (k := k) T)
      (backgroundMeasure d k) (backgroundMeasure d k))
    (b : HilbertBasis (Mode d k) ℂ (Lp ℂ 2 (backgroundMeasure d k)))
    (hb : ∀ v, (b v : Background d k → ℂ) =ᵐ[backgroundMeasure d k]
      fun x => (modeFunction v x : ℂ)) (v : Mode d k) :
    Lp.compMeasurePreservingₗᵢ ℂ _ h (b v) =
      (multiplier T v : ℂ) • b (advanceMode v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (b v) h,
    h.quasiMeasurePreserving.ae (hb v),
    Lp.coeFn_smul (multiplier T v : ℂ) (b (advanceMode v)), hb (advanceMode v)]
    with x h1 h2 h3 h4
  change ((Lp.compMeasurePreserving _ h (b v) : Lp ℂ 2 _) : Background d k → ℂ) x = _
  rw [h1, Function.comp_apply, h2, h3]
  change (modeFunction v (backgroundShift T x) : ℂ) = (multiplier T v : ℂ) * b (advanceMode v) x
  rw [h4, (shiftFormula d m k T x).2 v, Circle.coe_mul]

theorem fixedOrbits : fixedOrbitsStatement := by
  classical
  intro d m k T
  obtain ⟨b,hb⟩ := basis d m k
  let h := (stationary d m k T).1
  let U := Lp.compMeasurePreservingₗᵢ ℂ _ h (E := ℂ) (p := 2)
  have hU := shift_basis T h b hb
  refine ⟨h,b,hb, fun v => ⟨hU v, fun hv => ?_⟩⟩
  have hphase (n : ℕ) :
      ∃ c : Circle, U^[n] (b v) = (c : ℂ) • b (advanceMode^[n] v) := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c * multiplier T (advanceMode^[n] v), ?_⟩
      rw [iterate_succ_apply', hc, map_smul, hU, smul_smul, iterate_succ_apply', Circle.coe_mul]
  rw [orthonormal_iff_ite]
  intro n l
  change ⟪U^[n] (b v), U^[l] (b v)⟫ = _
  split
  · subst l
    rw [inner_self_eq_norm_sq_to_K]
    have hn : ‖U^[n] (b v)‖ = 1 := by
      obtain ⟨c,hc⟩ := hphase n
      rw [hc, norm_smul, Circle.norm_coe, one_mul, b.orthonormal.1]
    simp [hn]
  · rename_i hn
    obtain ⟨c,hc⟩ := hphase n
    obtain ⟨c',hc'⟩ := hphase l
    rw [hc, hc', inner_smul_left, inner_smul_right,
      b.orthonormal.inner_eq_zero (fun h => hn (advanceMode_orbit_injective hv h))]
    simp

private theorem eigen_coefficients {d : Depth} {k : Fin m → ℕ} (T : Fin m → Circle)
    (h : MeasurePreserving (backgroundShift (d := d) (k := k) T)
      (backgroundMeasure d k) (backgroundMeasure d k))
    (b : HilbertBasis (Mode d k) ℂ (Lp ℂ 2 (backgroundMeasure d k)))
    (hb : ∀ v, (b v : Background d k → ℂ) =ᵐ[backgroundMeasure d k]
      fun x => (modeFunction v x : ℂ))
    (f : Lp ℂ 2 (backgroundMeasure d k)) (lam : Circle)
    (hf : Lp.compMeasurePreservingₗᵢ ℂ _ h f = (lam : ℂ) • f)
    (v : Mode d k) (hv : ⟪b v, f⟫ ≠ 0) :
    Penultimate v.2 ∧ multiplier T v = lam := by
  let U := Lp.compMeasurePreservingₗᵢ ℂ _ h (E := ℂ) (p := 2)
  let c : Mode d k → ℂ := fun w => ⟪b w, f⟫
  have hcoef (w : Mode d k) : c w =
      star (multiplier T w : ℂ) * ((lam : ℂ) * c (advanceMode w)) := by
    have h' := U.inner_map_map (b w) f
    rw [shift_basis T h b hb w, hf, inner_smul_left, inner_smul_right] at h'
    exact h'.symm
  have habs (w : Mode d k) : ‖c w‖ = ‖c (advanceMode w)‖ := by
    conv_lhs => rw [hcoef]
    rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
  have hp : Penultimate v.2 := by
    by_contra hn
    have ho := b.orthonormal.comp _ (advanceMode_orbit_injective hn)
    have hs := ho.inner_products_summable (x := f)
    have hn' (n : ℕ) : ‖c (advanceMode^[n] v)‖ = ‖c v‖ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ← habs, ih]
    have hs' : Summable (fun _ : ℕ => ‖c v‖ ^ 2) := by
      convert hs using 1
      funext n
      rw [← hn' n]
      rfl
    have hcpos : 0 < ‖c v‖ := norm_pos_iff.mpr hv
    have : Finite ℕ := Finite.of_summable_const (by positivity) hs'
    exact not_finite ℕ
  refine ⟨hp, ?_⟩
  have he := hcoef v
  rw [advanceMode_fixed v hp, star_circle, ← mul_assoc] at he
  have hinv : ((multiplier T v)⁻¹ * lam : Circle) = 1 := by
    apply Circle.coe_eq_one.mp
    rw [Circle.coe_mul]
    exact mul_right_cancel₀ hv (he.symm.trans (one_mul _).symm)
  exact inv_mul_eq_one.mp hinv

theorem eigenfunctions : eigenfunctionsStatement := by
  classical
  intro d m k T hT f lam hf
  obtain ⟨b,hb⟩ := basis d m k
  let h := (stationary d m k T).1
  let U := Lp.compMeasurePreservingₗᵢ ℂ _ h (E := ℂ) (p := 2)
  have heq {g : Lp ℂ 2 (backgroundMeasure d k)} :
      U g = (lam : ℂ) • g ↔
      (fun x => g (backgroundShift T x)) =ᵐ[backgroundMeasure d k]
        fun x => (lam : ℂ) * g x := by
    have h1 := Lp.coeFn_compMeasurePreserving g h
    have h2 := Lp.coeFn_smul (lam : ℂ) g
    constructor
    · intro he
      exact h1.symm.trans ((congrArg (fun p : Lp ℂ 2 (backgroundMeasure d k) =>
        (p : Background d k → ℂ)) he).eventuallyEq.trans h2)
    · intro he
      exact Lp.ext (h1.trans (he.trans h2.symm))
  rw [← heq]
  constructor
  · intro hfU
    have hex : ∃ v : Mode d k, ⟪b v, f⟫ ≠ 0 := by
      by_contra! hn
      have hz := b.hasSum_repr f
      simp_rw [b.repr_apply_apply, hn, zero_smul] at hz
      exact hf (hasSum_zero.unique hz).symm
    obtain ⟨v,hv⟩ := hex
    obtain ⟨hp,hm⟩ := eigen_coefficients T h b hb f lam hfU v hv
    have hzero (w : Mode d k) (hw : w ≠ v) : ⟪b w,f⟫ = 0 := by
      by_contra hn
      obtain ⟨hp',hm'⟩ := eigen_coefficients T h b hb f lam hfU w hn
      exact hw (congrArg Subtype.val (distinctMultipliers d m k T hT
        (a₁ := ⟨w,hp'⟩) (a₂ := ⟨v,hp⟩) (hm'.trans hm.symm)))
    have hsum := b.hasSum_repr f
    simp_rw [b.repr_apply_apply] at hsum
    have he : f = ⟪b v,f⟫ • b v := by
      calc
        f = ∑' i, ⟪b i,f⟫ • b i := hsum.tsum_eq.symm
        _ = _ := tsum_eq_single v fun w hw => by rw [hzero w hw, zero_smul]
    refine ⟨v,hp,hm,⟪b v,f⟫,hv,?_⟩
    have hrep : ((⟪b v,f⟫ • b v : Lp ℂ 2 (backgroundMeasure d k)) : Background d k → ℂ)
        =ᵐ[backgroundMeasure d k] fun x => ⟪b v,f⟫ * (modeFunction v x : ℂ) :=
      (Lp.coeFn_smul ⟪b v,f⟫ (b v)).trans
      ((hb v).mono fun x hx => by simp only [Pi.smul_apply, smul_eq_mul, hx])
    exact ((congrArg (fun g : Lp ℂ 2 (backgroundMeasure d k) =>
      (g : Background d k → ℂ)) he).eventuallyEq).trans hrep
  · rintro ⟨v,hp,hm,c,_,hc⟩
    have he : f = c • b v := by
      apply Lp.ext
      filter_upwards [hc, hb v, Lp.coeFn_smul c (b v)] with x h1 h2 h3
      simp [h1,h2,h3]
    rw [he, map_smul, shift_basis T h b hb v, advanceMode_fixed v hp, hm,
      smul_comm c (lam : ℂ)]

theorem ergodic : ergodicStatement := by
  classical
  intro d m k T hT
  let μ := backgroundMeasure d k
  let S := backgroundShift (d := d) (k := k) T
  apply Ergodic.of_preimage_eq (stationary d m k T).1
  intro s hs hS
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) 1
  have hf := indicatorConstLp_coeFn (p := 2) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1 : ℂ))
  have he : ∃ c : ℂ, (f : Background d k → ℂ) =ᵐ[μ] fun _ => c := by
    by_cases h0 : f = 0
    · exact ⟨0, h0 ▸ Lp.coeFn_zero ℂ 2 μ⟩
    · have hinv : (fun x => f (S x)) =ᵐ[μ] fun x => ((1 : Circle) : ℂ) * f x := by
        filter_upwards [hf, (stationary d m k T).1.quasiMeasurePreserving.ae hf] with x hx hx'
        rw [hx', hx, Circle.coe_one, one_mul]
        have hm : S x ∈ s ↔ x ∈ s := Set.ext_iff.mp hS x
        simp only [Set.indicator_apply]
        rw [hm]
      obtain ⟨v,hv,hm,c,_,hc⟩ := (eigenfunctions d m k T hT f 1 h0).mp hinv
      have ht : Penultimate (trivialMode d k).2 := fun _ _ => rfl
      have hmt : multiplier T (trivialMode d k) = 1 := by
        simp [multiplier, trivialMode, penultimateExponent]
      have he := distinctMultipliers d m k T hT (a₁ := ⟨v,hv⟩)
        (a₂ := ⟨trivialMode d k,ht⟩) (hm.trans hmt.symm)
      have hv' : v = trivialMode d k := congrArg Subtype.val he
      refine ⟨c, ?_⟩
      simpa [hv', mode_one] using hc
  obtain ⟨c,hc⟩ := he
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hc0 : c = 0
  · right
    filter_upwards [hf,hc] with x h1 h2
    intro hx
    rw [h1, Set.indicator_of_mem hx, hc0] at h2
    exact one_ne_zero h2
  · left
    filter_upwards [hf,hc] with x h1 h2
    by_contra hx
    rw [h1, Set.indicator_of_notMem hx] at h2
    exact hc0 h2.symm

section ProductExpansion

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {ν : Measure α} {μ : Measure β} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
private theorem memLp_circleMul {h : α → Circle} (hh : Measurable h)
    (g : Lp ℂ 2 ν) : MemLp (fun x => (h x : ℂ) * g x) 2 ν :=
  (Lp.memLp g).congr_norm
    ((continuous_subtype_val.measurable.comp hh).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun x => by simp)

private def circleMul (h : α → Circle) (hh : Measurable h) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun g := (memLp_circleMul hh g).toLp _
  map_add' g g' := by
    apply Lp.ext
    filter_upwards [(memLp_circleMul hh (g+g')).coeFn_toLp,
      (memLp_circleMul hh g).coeFn_toLp, (memLp_circleMul hh g').coeFn_toLp,
      Lp.coeFn_add g g',
      Lp.coeFn_add ((memLp_circleMul hh g).toLp _) ((memLp_circleMul hh g').toLp _)]
      with x h1 h2 h3 h4 h5
    simp only [h1, h5, Pi.add_apply] at *
    rw [h2, h3, h4, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_circleMul hh (c • g)).coeFn_toLp, (memLp_circleMul hh g).coeFn_toLp,
      Lp.coeFn_smul c g, Lp.coeFn_smul c ((memLp_circleMul hh g).toLp _)]
      with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h3, h4]
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring
  norm_map' g := by
    simp only [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable ((memLp_circleMul hh g).toLp _)) (Lp.aestronglyMeasurable g)
    filter_upwards [(memLp_circleMul hh g).coeFn_toLp] with x hx
    simp [hx]

omit [IsProbabilityMeasure ν] in
private theorem circleMul_ae {h : α → Circle} (hh : Measurable h)
    (g : Lp ℂ 2 ν) : (circleMul h hh g : α → ℂ) =ᵐ[ν] fun x => (h x : ℂ) * g x :=
  (memLp_circleMul hh g).coeFn_toLp

omit [IsProbabilityMeasure ν] in
private theorem circleMul_surjective {h : α → Circle} (hh : Measurable h) :
    Surjective (circleMul (ν := ν) h hh) := by
  intro g
  let f := circleMul (ν := ν) (fun x => (h x)⁻¹) hh.inv g
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [circleMul_ae hh f, circleMul_ae hh.inv g] with x hx hfx
  change f x = (((h x)⁻¹ : Circle) : ℂ) * g x at hfx
  calc
    _ = (h x : ℂ) * f x := hx
    _ = g x := by rw [hfx, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]


private def productMode (ψ : β → Circle) (hψ : Measurable ψ) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) :=
  (circleMul (ψ ∘ Prod.snd) (hψ.comp measurable_snd)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst measurePreserving_fst)

omit [IsProbabilityMeasure ν] in
private theorem productMode_ae {ψ : β → Circle} (hψ : Measurable ψ) (g : Lp ℂ 2 ν) :
    (productMode (μ := μ) ψ hψ g : α × β → ℂ) =ᵐ[ν.prod μ] fun z => g z.1 * (ψ z.2 : ℂ) := by
  filter_upwards [circleMul_ae (hψ.comp measurable_snd)
    (Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (μ := ν) (ν := μ)) g),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_fst (μ := ν) (ν := μ))]
    with z hz hfst
  calc
    _ = (ψ z.2 : ℂ) * Lp.compMeasurePreserving Prod.fst
          (measurePreserving_fst (μ := ν) (ν := μ)) g z := hz
    _ = _ := by rw [hfst]; exact mul_comm _ _

private theorem lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    (g : Lp ℂ 2 ρ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ρ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner g g)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g x)).symm

omit [IsProbabilityMeasure ν] in
private theorem section_memLp (f : Lp ℂ 2 (ν.prod μ)) :
    ∀ᵐ a ∂ν, MemLp (fun b => f (a,b)) 2 μ := by
  have hi' : Integrable (fun z => ‖f z‖ ^ (2 : ℕ)) (ν.prod μ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  filter_upwards [((integrable_prod_iff hi'.aestronglyMeasurable).mp hi').1,
    (Lp.aestronglyMeasurable f).prodMk_left] with a ha hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr ha

private def sectionCoefficient (ψ : β → Circle) (f : Lp ℂ 2 (ν.prod μ)) (a : α) : ℂ :=
  ∫ b, star (ψ b : ℂ) * f (a,b) ∂μ

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
private theorem sectionCoefficient_eq_inner {ψ : β → Circle} {u : Lp ℂ 2 μ}
    (hu : (u : β → ℂ) =ᵐ[μ] fun b => (ψ b : ℂ))
    (f : Lp ℂ 2 (ν.prod μ)) (a : α) (ha : MemLp (fun b => f (a,b)) 2 μ) :
    sectionCoefficient ψ f a = ⟪u, ha.toLp _⟫ := by
  rw [sectionCoefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, ha.coeFn_toLp] with x h1 h2
  simp [RCLike.inner_apply, h1, h2, mul_comm]

omit [IsProbabilityMeasure ν] in
private theorem sectionCoefficient_memLp {ψ : β → Circle} (hψ : Measurable ψ)
    {u : Lp ℂ 2 μ} (hu : (u : β → ℂ) =ᵐ[μ] fun b => (ψ b : ℂ))
    (f : Lp ℂ 2 (ν.prod μ)) : MemLp (sectionCoefficient ψ f) 2 ν := by
  have hm : AEStronglyMeasurable (sectionCoefficient ψ f) ν := by
    apply AEStronglyMeasurable.integral_prod_right'
      (f := fun z : α × β => star (ψ z.2 : ℂ) * f z)
    exact (((continuous_subtype_val.measurable.comp hψ).comp measurable_snd).aestronglyMeasurable.star).mul
      (Lp.aestronglyMeasurable f)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hh : Integrable (fun z : α × β => ‖f z‖ ^ 2) (ν.prod μ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine hh.integral_prod_left.mono (hm.norm.pow 2) ?_
  filter_upwards [section_memLp f] with a ha
  let e := ha.toLp (fun b => f (a,b))
  have hnorm : ‖e‖ ^ 2 = ∫ b, ‖f (a,b)‖ ^ 2 ∂μ := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (ha.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  rw [sectionCoefficient_eq_inner hu f a ha, ← hnorm, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hu' : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, lp_norm_sq_eq_integral]
    calc
      _ = ∫ _ : β, (1 : ℝ) ∂μ := integral_congr_ae (hu.mono fun x hx => by simp [hx])
      _ = _ := by simp
  have hi := norm_inner_le_norm (𝕜 := ℂ) u e
  rw [hu', one_mul] at hi
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

private theorem inner_productMode {ψ : β → Circle} (hψ : Measurable ψ)
    (g : Lp ℂ 2 ν) (f : Lp ℂ 2 (ν.prod μ)) :
    ⟪productMode ψ hψ g, f⟫ = ∫ a, star (g a) * sectionCoefficient ψ f a ∂ν := by
  have hJ := productMode_ae (μ := μ) hψ g
  have hi : Integrable (fun z : α × β => star (g z.1 * (ψ z.2 : ℂ)) * f z) (ν.prod μ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (productMode ψ hψ g) f).congr ?_
    filter_upwards [hJ] with z hz
    simp [RCLike.inner_apply, hz, mul_comm]
  rw [L2.inner_def]
  calc
    _ = ∫ z : α × β, star (g z.1 * (ψ z.2 : ℂ)) * f z ∂ν.prod μ := by
      apply integral_congr_ae
      filter_upwards [hJ] with z hz
      simp [RCLike.inner_apply, hz, mul_comm]
    _ = _ := by
      rw [integral_prod _ hi]
      congr 1
      funext a
      conv_rhs => rw [sectionCoefficient, ← integral_const_mul]
      congr 1
      funext b
      rw [star_mul]
      ac_rfl

private theorem productMode_orthogonal {ψ : ι → β → Circle} (hψ : ∀ i, Measurable (ψ i))
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (hb : ∀ i, (b i : β → ℂ) =ᵐ[μ] fun x => (ψ i x : ℂ)) :
    OrthogonalFamily ℂ (fun _ : ι => Lp ℂ 2 ν)
      (fun i => productMode (μ := μ) (ψ i) (hψ i)) := by
  intro i j hij g g'
  rw [inner_productMode]
  have hz : ⟪b i,b j⟫ = 0 := b.orthonormal.inner_eq_zero hij
  have hJ := Measure.ae_ae_of_ae_prod (productMode_ae (μ := μ) (hψ j) g')
  have he : sectionCoefficient (ψ i) (productMode (μ := μ) (ψ j) (hψ j) g') =ᵐ[ν] 0 := by
    filter_upwards [hJ] with a ha
    calc
      _ = ∫ x, g' a * (star (ψ i x : ℂ) * (ψ j x : ℂ)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ha] with x hx
        rw [hx]
        ac_rfl
      _ = 0 := by
        rw [integral_const_mul]
        have he' : (∫ x, star (ψ i x : ℂ) * (ψ j x : ℂ) ∂μ) =
            ∫ x, ⟪b i x,b j x⟫ ∂μ := by
          apply integral_congr_ae
          filter_upwards [hb i, hb j] with x h1 h2
          simp [RCLike.inner_apply, h1, h2, mul_comm]
        rw [he', ← L2.inner_def, hz, mul_zero]
  calc
    _ = ∫ _ : α, (0 : ℂ) ∂ν := integral_congr_ae (he.mono fun a ha => by simp [ha])
    _ = _ := integral_zero _ _

private theorem productExpansion [Countable ι] {ψ : ι → β → Circle}
    (hψ : ∀ i, Measurable (ψ i)) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (hb : ∀ i, (b i : β → ℂ) =ᵐ[μ] fun x => (ψ i x : ℂ))
    (f : Lp ℂ 2 (ν.prod μ)) :
    ∃ c : ι → Lp ℂ 2 ν,
      (∀ i, (c i : α → ℂ) =ᵐ[ν] sectionCoefficient (ψ i) f) ∧
      HasSum (fun i => productMode (μ := μ) (ψ i) (hψ i) (c i)) f ∧
      (∑' i, ‖c i‖ ^ 2) = ‖f‖ ^ 2 := by
  classical
  let J := fun i => productMode (ν := ν) (μ := μ) (ψ i) (hψ i)
  let W := ⨆ i, LinearMap.range (J i).toLinearMap
  let C (F : Lp ℂ 2 (ν.prod μ)) (i : ι) : Lp ℂ 2 ν :=
    (sectionCoefficient_memLp (hψ i) (hb i) F).toLp _
  have hC F i : (C F i : α → ℂ) =ᵐ[ν] sectionCoefficient (ψ i) F :=
    (sectionCoefficient_memLp (hψ i) (hb i) F).coeFn_toLp
  have hJC (F : Lp ℂ 2 (ν.prod μ)) (i : ι) (g : Lp ℂ 2 ν) :
      ⟪J i g,F⟫ = ⟪g,C F i⟫ := by
    rw [inner_productMode, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hC F i] with a ha
    simp [RCLike.inner_apply, ha, mul_comm]
  have hW : Wᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro F hF
    have h0 (i : ι) : C F i = 0 := by
      have hmem : J i (C F i) ∈ W :=
        (le_iSup (fun j => LinearMap.range (J j).toLinearMap) i) ⟨C F i,rfl⟩
      have he := W.inner_right_of_mem_orthogonal hmem hF
      rw [hJC] at he
      exact inner_self_eq_zero.mp he
    have hz : ∀ᵐ a ∂ν, ∀ i, sectionCoefficient (ψ i) F a = 0 := by
      apply ae_all_iff.mpr
      intro i
      have he := hC F i
      rw [h0] at he
      exact he.symm.trans (Lp.coeFn_zero ℂ 2 ν)
    have hf0 : ∀ᵐ a ∂ν, ∀ᵐ x ∂μ, F (a,x) = 0 := by
      filter_upwards [section_memLp F, hz] with a ha hza
      have he (i : ι) : ⟪b i,ha.toLp (fun x => F (a,x))⟫ = 0 :=
        (sectionCoefficient_eq_inner (hb i) F a ha).symm.trans (hza i)
      have hsum := b.hasSum_repr (ha.toLp (fun x => F (a,x)))
      simp_rw [b.repr_apply_apply, he, zero_smul] at hsum
      have hzero : ha.toLp (fun x => F (a,x)) = 0 := hsum.unique hasSum_zero
      have hcoe := ha.coeFn_toLp
      rw [hzero] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero ℂ 2 μ)
    have hmeas := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.measurable
    let F' := (Lp.aestronglyMeasurable F).mk F
    have hFF' : (F : α × β → ℂ) =ᵐ[ν.prod μ] F' := (Lp.aestronglyMeasurable F).ae_eq_mk
    have hF' : ∀ᵐ a ∂ν, ∀ᵐ x ∂μ, F' (a,x) = 0 := by
      filter_upwards [hf0, Measure.ae_ae_of_ae_prod hFF'] with a h1 h2
      filter_upwards [h1,h2] with x hx hxe using hxe.symm.trans hx
    have hprod : ∀ᵐ z ∂ν.prod μ, F' z = 0 :=
      (Measure.ae_prod_iff_ae_ae (hmeas (measurableSet_singleton 0))).mpr hF'
    change F ∈ (⊥ : Submodule ℂ (Lp ℂ 2 (ν.prod μ)))
    rw [Submodule.mem_bot]
    exact Lp.ext ((hFF'.trans hprod).trans (Lp.coeFn_zero ℂ 2 _).symm)
  have hsum : IsHilbertSum ℂ (fun _ : ι => Lp ℂ 2 ν) J :=
    IsHilbertSum.mk (productMode_orthogonal hψ b hb) (by
      change ⊤ ≤ W.topologicalClosure
      rw [← W.orthogonal_orthogonal_eq_closure, hW, Submodule.bot_orthogonal_eq_top])
  let E := hsum.linearIsometryEquiv
  have hEc (i : ι) : E f i = C f i := by
    apply ext_inner_left ℂ
    intro g
    rw [← hJC]
    have he : E.symm (lp.single 2 i g) = J i g :=
      hsum.linearIsometryEquiv_symm_apply_single g
    rw [← he, ← E.inner_map_map, E.apply_symm_apply, lp.inner_single_left]
  refine ⟨E f, fun i => hEc i ▸ hC f i, ?_, ?_⟩
  · simpa only [E, LinearIsometryEquiv.symm_apply_apply] using
      hsum.hasSum_linearIsometryEquiv_symm (E f)
  · have hh := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ENNReal).toReal) (E f)
    simpa [E.norm_map] using hh.symm

end ProductExpansion

private theorem measurable_randomShift {d : Depth} {k : Fin m → ℕ} :
    Measurable (randomShift (d := d) (k := k)) := by
  refine measurable_fst.prodMk ?_
  apply Measurable.prodMk
  · exact (measurable_fst.comp measurable_snd).add_const _
  · exact continuous_lowerShift.measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private theorem continuous_multiplier {d : Depth} {k : Fin m → ℕ} (v : Mode d k) :
    Continuous (fun T => multiplier T v) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)

/-- Multiplication by the fibrewise eigenvalue or orbit weight is unitary. -/
def multiplierIsometry {d : Depth} {k : Fin m → ℕ} (ν : Measure (Top (m := m)))
    [IsProbabilityMeasure ν] (v : Mode d k) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  LinearIsometryEquiv.ofSurjective (circleMul (multiplier · v) (continuous_multiplier v).measurable)
    (circleMul_surjective (continuous_multiplier v).measurable)

theorem multiplierIsometry_ae {d : Depth} {k : Fin m → ℕ} {ν : Measure (Top (m := m))}
    [IsProbabilityMeasure ν] (v : Mode d k) (g : Lp ℂ 2 ν) :
    (multiplierIsometry ν v g : Top (m := m) → ℂ) =ᵐ[ν]
      fun T => (multiplier T v : ℂ) * g T :=
  circleMul_ae (continuous_multiplier v).measurable g


theorem randomOrbits : randomOrbitsStatement := by
  classical
  intro d m k ν hν
  have h : MeasurePreserving (randomShift (d := d) (k := k))
      (randomMeasure d k ν) (randomMeasure d k ν) :=
    (MeasurePreserving.id ν).skew_product measurable_randomShift.snd
      (Filter.Eventually.of_forall fun T => (stationary d m k T).1.map_eq)
  let Ψ := fun v : Mode d k => modeFunction v
  have hΨ (v : Mode d k) : Measurable (Ψ v) := (continuous_mode v).measurable
  let J := fun v => productMode (ν := ν) (μ := backgroundMeasure d k) (Ψ v) (hΨ v)
  obtain ⟨b,hb⟩ := basis d m k
  have : Countable (Character d) := (ResidueFourier.fourierBasis d).1
  refine ⟨h, J, fun v g => productMode_ae (hΨ v) g, productMode_orthogonal hΨ b hb, ?_, ?_⟩
  · intro f
    exact productExpansion hΨ b hb f
  · intro v g
    let g' := multiplierIsometry ν v g
    have hg' := multiplierIsometry_ae v g
    refine ⟨g', hg', ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (J v g) h,
      h.quasiMeasurePreserving.ae (productMode_ae (μ := backgroundMeasure d k) (hΨ v) g),
      productMode_ae (μ := backgroundMeasure d k) (hΨ (advanceMode v)) g',
      (measurePreserving_fst (μ := ν) (ν := backgroundMeasure d k)).quasiMeasurePreserving.ae hg']
      with z hz h1 h2 h3
    calc
      _ = J v g (randomShift z) := hz
      _ = g z.1 * (modeFunction v (backgroundShift z.1 z.2) : ℂ) := h1
      _ = g' z.1 * (modeFunction (advanceMode v) z.2 : ℂ) := by
        change g' z.1 = _ at h3
        rw [h3, (shiftFormula d m k z.1 z.2).2 v, Circle.coe_mul]
        ac_rfl
      _ = _ := h2.symm

end
end ComplexShiftLimits.CharacterOrbits

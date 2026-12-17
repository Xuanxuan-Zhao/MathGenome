import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GoodLocalAgreement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalPieces
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveProgressions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PeriodicDifference
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
open OrdinaryV89 (PrimeIntegers)

namespace ComplexShiftLimits.GoodLocalAgreement

open GoodLocalAgreementSpec ResidueSpec LocalPairsSpec LocalPiecesSpec
open RadialSpec LiveModulusSpec LiveProgressionsSpec TopCoordinatesSpec
open LocalUniformity.Compatible (haar)
open LocalUniformity.Compatible.Results (residue_zero_iff residueCompatible residue_continuous cylinderMass)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open private circleUnitValue from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs
open private fill_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalPieces
open private local_residue live_run_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveProgressions

noncomputable section

private abbrev red (p : Nat.Primes) (e : ℕ) :=
  LocalUniformity.Compatible.residue p.val e

private theorem valuation_unit (p : Nat.Primes) (u : (PrimeIntegers p)ˣ) :
    (u : PrimeIntegers p).valuation = 0 := by
  have h := (PadicInt.norm_le_pow_iff_le_valuation (u : PrimeIntegers p) u.ne_zero 1)
  rw [PadicInt.norm_units] at h
  norm_num at h
  exact Nat.eq_zero_of_not_pos (fun hn => (not_le_of_gt (inv_lt_one_of_one_lt₀
    (by exact_mod_cast p.property.one_lt : 1 < (p.val : ℝ)))) (h.mpr hn))

private theorem piece_on_shell (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (p : Nat.Primes) (n : ℕ) (u : (PrimeIntegers p)ˣ) :
    localPhasePiece χ w p ((p.val : PrimeIntegers p) ^ n * u) =
      localPhaseMultiplier χ w p ^ n * localUnitCharacter χ p u := by
  let x : PrimeIntegers p := (p.val : PrimeIntegers p) ^ n * u
  have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)) u.ne_zero
  have hv : x.valuation = n := by
    simp [x, PadicInt.valuation_p_pow_mul _ _ u.ne_zero, valuation_unit p u]
  have hu : PadicInt.unitCoeff hx = u := by
    apply Units.ext
    have he := PadicInt.unitCoeff_spec hx
    rw [hv] at he
    exact mul_right_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr p.property.ne_zero))
      (he.symm.trans (mul_comm _ _))
  change localPhasePiece χ w p x = _
  simp [LocalPairsSpec.localPhasePiece, hx, hv, hu]

private theorem reduce_sub (p : Nat.Primes) (e : ℕ) {x y : PrimeIntegers p}
    (h : red p e x = red p e y) :
    ∃ t : PrimeIntegers p, x - y = (p.val : PrimeIntegers p) ^ e * t := by
  apply Ideal.mem_span_singleton.mp
  apply (residue_zero_iff p.val e (x - y)).mp
  change red p e (x - y) = 0
  rw [map_sub, h, sub_self]

private theorem reduce_eq_of_le (p : Nat.Primes) {m n : ℕ} (hmn : m ≤ n)
    {x y : PrimeIntegers p} (h : red p n x = red p n y) :
    red p m x = red p m y := by
  simpa only [red, ZMod.castHom_apply, residueCompatible p.val m n hmn] using congrArg
    (ZMod.castHom (pow_dvd_pow p.val hmn) (ZMod (p.val ^ m))) h

private theorem red_prime_multiple (p : Nat.Primes) (m : ℕ) (t : PrimeIntegers p) :
    red p m ((p.val : PrimeIntegers p) ^ m * t) = 0 := by
  apply (residue_zero_iff p.val m _).mpr
  exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩

private theorem piece_congr (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (p : Nat.Primes) {y z : PrimeIntegers p} (hy : y ≠ 0)
    (h : red p (y.valuation + max 1 ((χ.level : ℕ).factorization p.val)) z =
      red p (y.valuation + max 1 ((χ.level : ℕ).factorization p.val)) y) :
    localPhasePiece χ w p z = localPhasePiece χ w p y := by
  let m := max 1 ((χ.level : ℕ).factorization p.val)
  let u := PadicInt.unitCoeff hy
  let b : PrimeIntegers p := (p.val : PrimeIntegers p)
  obtain ⟨t, ht⟩ := reduce_sub p _ h
  let d := b ^ m * t
  have hd : ‖d‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd d).mpr
    exact dvd_mul_of_dvd_left (dvd_pow_self b (by dsimp [m]; positivity)) _
  have hu : ‖(u : PrimeIntegers p) + d‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (by simpa using hd.ne'), PadicInt.norm_units,
      max_eq_left hd.le]
  let v := (PadicInt.isUnit_iff.mpr hu).unit
  have hv : (v : PrimeIntegers p) = (u : PrimeIntegers p) + d :=
    (PadicInt.isUnit_iff.mpr hu).unit_spec
  have hy' : y = b ^ y.valuation * (u : PrimeIntegers p) := by
    simpa only [mul_comm] using PadicInt.unitCoeff_spec hy
  have hz' : z = b ^ y.valuation * (v : PrimeIntegers p) := by
    have hh : z - y = b ^ y.valuation * d := by
      simpa only [b, m, d, pow_add, mul_assoc] using ht
    rw [← sub_add_cancel z y, hh, hv, mul_add, ← hy']
    ac_rfl
  have hunit : localUnitCharacter χ p v = localUnitCharacter χ p u := by
    change (LocalPairsSpec.localUnitCharacter χ p) v = (LocalPairsSpec.localUnitCharacter χ p) u
    unfold LocalPairsSpec.localUnitCharacter
    split
    · rename_i hp
      change circleUnitValue (conductorPrimeCharacter χ ⟨p.val, hp⟩) (Units.map _ v) =
        circleUnitValue (conductorPrimeCharacter χ ⟨p.val, hp⟩) (Units.map _ u)
      congr 1
      apply Units.ext
      change red p ((χ.level : ℕ).factorization p.val) (v : PrimeIntegers p) =
        red p ((χ.level : ℕ).factorization p.val) (u : PrimeIntegers p)
      apply reduce_eq_of_le p (le_max_right 1 _)
      rw [hv, map_add, red_prime_multiple p m t, add_zero]
    · rfl
  conv_lhs => rw [hz', piece_on_shell]
  conv_rhs => rw [hy', piece_on_shell]
  rw [hunit]

private theorem measurable_piece (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (p : Nat.Primes) : Measurable (localPhasePiece χ w p) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro y hy
  have hy' : y ≠ 0 := hy
  let e := y.valuation + max 1 ((χ.level : ℕ).factorization p.val)
  have hm : ∀ᶠ z in 𝓝 y, red p e z = red p e y :=
    (residue_continuous p.val e).continuousAt.preimage_mem_nhds
      (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const (y := localPhasePiece χ w p y)).congr
    (hm.mono fun _ hz => (piece_congr χ w p hy' hz).symm)

private theorem positive_fiber (p : Nat.Primes) (e : ℕ) (r : ZMod (p.val ^ e)) :
    0 < haar p.val {y | red p e y = r} := by
  change 0 < haar p.val ((red p e) ⁻¹' {r})
  rw [cylinderMass p.val]
  exact ENNReal.inv_pos.mpr (by simp)

private theorem quotient_on_fiber (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (p : Nat.Primes) (a : PrimeIntegers p) (e : ℕ) (g : ZMod (p.val ^ e) → Circle)
    (h : (fun y => localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a))
        =ᵐ[haar p.val] fun y => g (red p e y)) :
    ∀ y : PrimeIntegers p, y ≠ 0 → y + a ≠ 0 →
      localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a) = g (red p e y) := by
  intro y hy hya
  let e₁ := y.valuation + max 1 ((χ₁.level : ℕ).factorization p.val)
  let e₂ := (y + a).valuation + max 1 ((χ₂.level : ℕ).factorization p.val)
  let n := max e (max e₁ e₂)
  obtain ⟨z, hz, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (positive_fiber p n (red p n y)).ne' (ae_restrict_of_ae h)
  have hz' : red p n z = red p n y := hz
  have h₁ := reduce_eq_of_le p ((le_max_left e₁ e₂).trans (le_max_right e _)) hz'
  have h₂ := reduce_eq_of_le p ((le_max_right e₁ e₂).trans (le_max_right e _)) hz'
  have h₂' : red p e₂ (z + a) = red p e₂ (y + a) := by simp only [map_add, h₂]
  simpa only [piece_congr χ₁ w₁ p hy h₁, piece_congr χ₂ w₂ p hya h₂',
    reduce_eq_of_le p (le_max_left e (max e₁ e₂)) hz'] using he

private theorem shell_reduces_zero (p : Nat.Primes) {m n : ℕ} (hmn : m ≤ n)
    (u : (PrimeIntegers p)ˣ) :
    red p m ((p.val : PrimeIntegers p) ^ n * u) = 0 := by
  have hz : red p n ((p.val : PrimeIntegers p) ^ n * (u : PrimeIntegers p)) =
      red p n 0 := (red_prime_multiple p n u).trans ((red p n).map_zero.symm)
  exact (reduce_eq_of_le p hmn hz).trans ((red p m).map_zero)

private theorem nonzero_residue_at_succ (p : Nat.Primes) {a : PrimeIntegers p} (ha : a ≠ 0) :
    red p (a.valuation + 1) a ≠ 0 := by
  intro h
  have hm := (residue_zero_iff p.val _ a).mp h
  have := (PadicInt.mem_span_pow_iff_le_valuation a ha _).mp hm
  omega

private theorem trivial_of_shell_constant (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (p : Nat.Primes) (n : ℕ) (c : Circle)
    (h : ∀ m ≥ n, ∀ u : (PrimeIntegers p)ˣ,
      localPhaseMultiplier χ w p ^ m * localUnitCharacter χ p u = c) :
    localPhasePair χ w p = (1, 1) := by
  have hn := h n le_rfl 1
  simp only [map_one, mul_one] at hn
  have hs := h (n + 1) (Nat.le_succ _) 1
  simp only [map_one, mul_one, pow_succ] at hs
  rw [← hn] at hs
  refine Prod.ext (MonoidHom.ext fun u => ?_) (mul_left_cancel (hs.trans (mul_one _).symm))
  exact mul_left_cancel ((h n le_rfl u).trans (hn.symm.trans (mul_one _).symm))

private theorem first_trivial_of_shifted_quotient
    (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (p : Nat.Primes) (a : PrimeIntegers p) (ha : a ≠ 0)
    (e : ℕ) (g : ZMod (p.val ^ e) → Circle)
    (h : ∀ y : PrimeIntegers p, y ≠ 0 → y + a ≠ 0 →
      localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a) = g (red p e y)) :
    localPhasePair χ₁ w₁ p = (1, 1) := by
  let d := a.valuation + max 1 ((χ₂.level : ℕ).factorization p.val)
  refine trivial_of_shell_constant χ₁ w₁ p (max e d)
    (g 0 * localPhasePiece χ₂ w₂ p a) ?_
  intro n hn u
  let y : PrimeIntegers p := (p.val : PrimeIntegers p) ^ n * u
  have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)) u.ne_zero
  have hd : red p d (y + a) = red p d a := by
    rw [map_add, shell_reduces_zero p ((le_max_right e d).trans hn), zero_add]
  have hya : y + a ≠ 0 := by
    intro heq
    have hzero := reduce_eq_of_le p (Nat.add_le_add_left (le_max_left 1 _) a.valuation) hd
    rw [heq, map_zero] at hzero
    exact nonzero_residue_at_succ p ha hzero.symm
  have he := h y hy hya
  rw [piece_congr χ₂ w₂ p ha hd,
    show red p e y = 0 from shell_reduces_zero p ((le_max_left e d).trans hn) u] at he
  simpa only [y, piece_on_shell] using (div_eq_iff_eq_mul).mp he

theorem identifyLocalPairs : identifyLocalPairsStatement := by
  intro χ₁ χ₂ w₁ w₂ p a e g h
  have hh := quotient_on_fiber χ₁ χ₂ w₁ w₂ p a e g h
  by_cases ha : a = 0
  · subst a
    have hs (n : ℕ) (hn : e ≤ n) (u : (PrimeIntegers p)ˣ) :
        (localPhaseMultiplier χ₁ w₁ p ^ n * localUnitCharacter χ₁ p u) /
        (localPhaseMultiplier χ₂ w₂ p ^ n * localUnitCharacter χ₂ p u) = g 0 := by
      let y : PrimeIntegers p := (p.val : PrimeIntegers p) ^ n * u
      have hy : y ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)) u.ne_zero
      simpa only [add_zero, y, piece_on_shell, shell_reduces_zero p hn u]
        using hh y hy (by simpa only [add_zero] using hy)
    have h₁ := hs e le_rfl 1
    have h₂ := hs (e + 1) (Nat.le_succ e) 1
    simp only [map_one, mul_one, ← div_pow] at h₁ h₂
    rw [pow_succ, ← h₁] at h₂
    refine ⟨Prod.ext (MonoidHom.ext fun u => ?_) (div_eq_one.mp ?_), by simp⟩
    · have hu := hs e le_rfl u
      rw [mul_div_mul_comm, ← div_pow, h₁] at hu
      exact div_eq_one.mp (mul_left_cancel (hu.trans (mul_one _).symm))
    · exact mul_left_cancel (h₂.trans (mul_one _).symm)
  · have h₁ := first_trivial_of_shifted_quotient χ₁ χ₂ w₁ w₂ p a ha e g hh
    let g' : ZMod (p.val ^ e) → Circle := fun r => (g (r - red p e a))⁻¹
    have h₂ := first_trivial_of_shifted_quotient χ₂ χ₁ w₂ w₁ p (-a)
      (neg_ne_zero.mpr ha) e g' (fun y hy hya => by
        have he := hh (y + -a) hya (by simpa using hy)
        rw [neg_add_cancel_right] at he
        simpa only [g', map_add, map_neg, sub_eq_add_neg, inv_div] using congrArg Inv.inv he)
    exact ⟨h₁.trans h₂.symm, fun _ => ⟨h₁, h₂⟩⟩

private theorem split_prime (p : Nat.Primes) :
    MeasurePreserving (fun z : ProfiniteInt => (outside {p} z, z p)) residueHaar
      ((residueHaar.map (outside {p})).prod (haar p.val)) := by
  let s : Set Nat.Primes := {q | q ∉ ({p} : Finset Nat.Primes)}
  let t : Set Nat.Primes := {p}
  have hd : Disjoint s t := Set.disjoint_left.mpr (by
    intro q hq hqt
    have : q = p := hqt
    subst q
    exact hq (Finset.mem_singleton_self p))
  have hi : iIndepFun (fun q (z : ProfiniteInt) => z q) residueHaar :=
    iIndepFun_infinitePi (X := fun _ u => u) (fun _ => measurable_id)
  have he : IndepFun (outside {p}) (fun z : ProfiniteInt => z p) residueHaar :=
    (hi.indepFun_set s t hd (fun q => measurable_pi_apply q)).comp measurable_id
      (measurable_pi_apply (⟨p, Set.mem_singleton p⟩ : t))
  have ho : Measurable (outside {p}) :=
    measurable_pi_iff.mpr fun q => measurable_pi_apply q.val
  have hp : Measurable (fun z : ProfiniteInt => z p) := measurable_pi_apply p
  refine ⟨ho.prodMk hp, ?_⟩
  rw [he.map_prod_eq_prod_map_map ho.aemeasurable hp.aemeasurable]
  rw [show residueHaar.map (fun z : ProfiniteInt => z p) = haar p.val from
    Measure.infinitePi_map_eval _ p]

private abbrev δ := TopCoordinatesSpec.phaseDifference 1

private theorem diff_iter_div (n : ℕ) (F G : ℤ → Circle) :
    δ^[n] (fun j => F j / G j) = fun j => δ^[n] F j / δ^[n] G j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext j
    simp only [δ, TopCoordinatesSpec.phaseDifference]
    exact div_div_div_comm _ _ _ _

private theorem diff_iter_mul (n : ℕ) (F G : ℤ → Circle) :
    δ^[n] (fun j => F j * G j) = fun j => δ^[n] F j * δ^[n] G j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext j
    simp only [δ, TopCoordinatesSpec.phaseDifference]
    exact mul_div_mul_comm _ _ _ _

private theorem diff_iter_eq (n : ℕ) (F G : ℤ → Circle) (t : ℤ)
    (h : ∀ j : ℕ, j ≤ n → F (t + j) = G (t + j)) :
    δ^[n] F t = δ^[n] G t := by
  induction n generalizing t with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', δ, TopCoordinatesSpec.phaseDifference]
    congr 1
    · apply ih
      intro j hj
      simpa only [Int.natCast_succ, add_assoc, add_comm (1 : ℤ)] using
        h (j + 1) (Nat.succ_le_succ hj)
    · exact ih _ (fun j hj => h j (hj.trans (Nat.le_succ n)))

private theorem measurable_diff_iter {X : Type*} [MeasurableSpace X]
    (n : ℕ) (F : X → ℤ → Circle) (hF : ∀ j, Measurable (fun x => F x j)) (j : ℤ) :
    Measurable (fun x => δ^[n] (F x) j) := by
  induction n generalizing j with
  | zero => exact hF j
  | succ n ih =>
    rw [show (fun x => δ^[n + 1] (F x) j) =
        (fun x => δ^[n] (F x) (j + 1)) / (fun x => δ^[n] (F x) j) from by
      ext x
      rw [Function.iterate_succ_apply']
      rfl]
    exact (ih (j + 1)).div (ih j)

private theorem diff_along (p : Nat.Primes) (L n : ℕ) (H : PrimeIntegers p → Circle)
    (y : PrimeIntegers p) (j : ℤ) :
    δ^[n] (fun j : ℤ => H (y + (j * (L : ℤ) : ℤ))) j =
      (PeriodicDifferenceSpec.difference p L)^[n] H (y + (j * (L : ℤ) : ℤ)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', δ, TopCoordinatesSpec.phaseDifference,
      PeriodicDifferenceSpec.difference, ih]
    rw [add_mul, one_mul, Int.cast_add, Int.cast_natCast, add_assoc]

private theorem live_run_fill (B : Set Nat.Primes) (p : Nat.Primes) (hp : p ∉ B)
    (L : ℕ+) (n : ℕ) (z : ProfiniteInt) :
    fill {p} (outside {p} z) ∈ LiveProgressionsSpec.liveRun B L n ↔
      z ∈ LiveProgressionsSpec.liveRun B L n := by
  have h (j : ℤ) (q : B) :
      residue q.val.val (translate j (fill {p} (outside {p} z))) =
        residue q.val.val (translate j z) := by
    have hqp : q.val ≠ p := fun he => hp (he ▸ q.property)
    rw [local_residue, local_residue]
    change ((red q.val 1 (fill {p} (outside {p} z) q.val + (j : PrimeIntegers q.val))).val :
      ZMod q.val.val) = _
    simp [fill, outside, hqp, ResidueSpec.translate, ResidueSpec.diagonal, red]
  simp only [LiveProgressionsSpec.liveRun, RadialSpec.radialLiveSet, mem_ofPred_eq]
  exact forall_congr' fun i => forall_congr' fun q => by simp only [h]

private theorem positive_live_run (B : Set Nat.Primes) (k : ℕ) (q : ℕ+)
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    0 < residueHaar (LiveProgressionsSpec.liveRun B (liveModulus B k q) (k + 2)) := by
  have h := ComplexShiftLimits.liveProgressionConditionalPos B k q hB 0 1
    (show IsUnit (1 : ZMod (liveModulus B k q : ℕ)) from isUnit_one)
  have hpos := (ENNReal.div_pos_iff.mp h).1
  apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono _)
  intro z hz
  simpa [ResidueSpec.translate, ResidueSpec.diagonal] using hz.2

private theorem progression_ratio (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (k : ℕ) (L : ℕ+) (z₁ z₂ : ProfiniteInt) (P₁ P₂ : ShiftSpec.Path Circle)
    (hP₁ : IsPhasePolynomial k P₁) (hP₂ : IsPhasePolynomial k P₂)
    (h : ∀ j : Fin (k + 2),
      localFactorPath χ₁ w₁ z₁ ((j.val : ℤ) * (L.val : ℤ)) *
        P₁ ((j.val : ℤ) * (L.val : ℤ)) =
      localFactorPath χ₂ w₂ z₂ ((j.val : ℤ) * (L.val : ℤ)) *
        P₂ ((j.val : ℤ) * (L.val : ℤ))) :
    δ^[k + 1] (fun j : ℤ => localFactorPath χ₁ w₁ z₁ (j * (L.val : ℤ)) /
      localFactorPath χ₂ w₂ z₂ (j * (L.val : ℤ))) 0 = 1 := by
  let F : ℤ → Circle := fun j => P₂ (j * (L.val : ℤ))
  let G : ℤ → Circle := fun j => P₁ (j * (L.val : ℤ))
  have hF : IsPhasePolynomial k F := by
    simpa only [F, zero_add] using (phasePolynomialProgression k P₂ 0 L.val hP₂).1
  have hG : IsPhasePolynomial k G := by
    simpa only [G, zero_add] using (phasePolynomialProgression k P₁ 0 L.val hP₁).1
  change δ^[k + 1] F = 1 at hF
  change δ^[k + 1] G = 1 at hG
  rw [diff_iter_eq (k + 1) _ (fun j => F j / G j) 0, diff_iter_div, hF, hG]
  · simp
  · intro j hj
    have he := h ⟨j, by omega⟩
    simp only [zero_add, F, G]
    exact div_eq_div_iff_mul_eq_mul.mpr (he.trans (mul_comm _ _))

private theorem conditional_progression_ratio
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (k : ℕ) (L : ℕ+) (P₁ P₂ : Ω → ShiftSpec.Path Circle)
    (hT : MeasurePreserving T μ μ) (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (h₁ : ∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x))
    (h₂ : ∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x))
    (hP : ∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ IsPhasePolynomial k (P₂ x))
    (hs : ∀ᵐ x ∂μ, ∀ h : ℤ, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ₁ w₁ (Z₁ x) h * P₁ x h =
        localFactorPath χ₂ w₂ (Z₂ x) h * P₂ x h) :
    ∀ᵐ a ∂μ.map (fun x => Z₂ x - Z₁ x), ∀ᵐ z ∂residueHaar,
      z ∈ LiveProgressionsSpec.liveRun B L (k + 2) →
      δ^[k + 1] (fun j : ℤ => localFactorPath χ₁ w₁ z (j * (L.val : ℤ)) /
        localFactorPath χ₂ w₂ (a + z) (j * (L.val : ℤ))) 0 = 1 := by
  let a := fun x => Z₂ x - Z₁ x
  have ha : AEMeasurable a μ := hZ₂.sub hZ₁
  have hh := HaarDisplacement.conditionalHaar μ T Z₁ a hT hZ₁ ha h₁
    (HaarDisplacement.displacementInvariant μ T Z₁ Z₂ h₁ h₂)
  unfold Disintegrates at hh
  let A := LiveProgressionsSpec.liveRun B L (k + 2)
  let F (v : ProfiniteInt × ProfiniteInt) (j : ℤ) :=
    localFactorPath χ₁ w₁ v.2 (j * (L.val : ℤ)) /
      localFactorPath χ₂ w₂ (v.1 + v.2) (j * (L.val : ℤ))
  have hF (j : ℤ) : Measurable (fun v => F v j) := by
    apply Measurable.div
    · exact (measurable_pi_apply _).comp ((measurableLocalFactorPath χ₁ w₁).comp measurable_snd)
    · exact (measurable_pi_apply _).comp
        ((measurableLocalFactorPath χ₂ w₂).comp (measurable_fst.add measurable_snd))
  let good (v : ProfiniteInt × ProfiniteInt) := v.2 ∈ A → δ^[k + 1] (F v) 0 = 1
  have hg : MeasurableSet {v | good v} := by
    have he : {v | good v} =
        (Prod.snd ⁻¹' A)ᶜ ∪ {v | δ^[k + 1] (F v) 0 = 1} :=
      Set.ext fun _ => imp_iff_not_or
    rw [he]
    exact ((live_run_measurable B L _).preimage measurable_snd).compl.union
      (measurableSet_eq_fun (measurable_diff_iter _ F hF 0) measurable_const)
  have hj : ∀ᵐ v ∂((μ.map a) ⊗ₘ Kernel.const ProfiniteInt residueHaar), good v := by
    rw [hh]
    apply (ae_map_iff (ha.prodMk hZ₁) hg).mpr
    filter_upwards [hP, hs] with x hxP hxS hxA
    simpa only [F, a, sub_add_cancel] using
      progression_ratio χ₁ χ₂ w₁ w₂ k L (Z₁ x) (Z₂ x) (P₁ x) (P₂ x) hxP.1 hxP.2
        (fun j => hxS _ (hxA j))
  simpa only [Kernel.const_apply] using Measure.ae_ae_of_ae_compProd hj

private theorem constant_local_difference
    (B : Set Nat.Primes) (p : Nat.Primes) (hp : p ∉ B) (k : ℕ) (L : ℕ+)
    (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase) (a : ProfiniteInt)
    (hw₁ : AdmissiblePhase w₁) (hw₂ : AdmissiblePhase w₂)
    (hpos : 0 < residueHaar (LiveProgressionsSpec.liveRun B L (k + 2)))
    (h : ∀ᵐ z ∂residueHaar, z ∈ LiveProgressionsSpec.liveRun B L (k + 2) →
      δ^[k + 1] (fun j : ℤ => localFactorPath χ₁ w₁ z (j * (L.val : ℤ)) /
        localFactorPath χ₂ w₂ (a + z) (j * (L.val : ℤ))) 0 = 1) :
    ∃ c : Circle, (PeriodicDifferenceSpec.difference p L.val)^[k + 1]
      (fun y => localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a p))
        =ᵐ[haar p.val] fun _ => c := by
  obtain ⟨c₁, hc₁, h₁⟩ := ComplexShiftLimits.localPiece χ₁ w₁ hw₁ p
  obtain ⟨c₂, hc₂, h₂⟩ := ComplexShiftLimits.localPiece χ₂ w₂ hw₂ p
  let mp := split_prime p
  let ν := residueHaar.map (outside {p})
  let H (y : PrimeIntegers p) := localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a p)
  let F (y : PrimeIntegers p) (j : ℤ) := H (y + (j * (L.val : ℤ) : ℤ))
  let G (o : Outside {p}) (j : ℤ) :=
    c₁ (outside {p} (translate (j * (L.val : ℤ)) (fill {p} o))) /
      c₂ (outside {p} (translate (j * (L.val : ℤ)) (a + fill {p} o)))
  let A := LiveProgressionsSpec.liveRun B L (k + 2)
  have hF (j : ℤ) : Measurable (fun y => F y j) :=
    ((measurable_piece χ₁ w₁ p).comp (measurable_id.add measurable_const)).div
      ((measurable_piece χ₂ w₂ p).comp ((measurable_id.add measurable_const).add measurable_const))
  have ho : Measurable (outside {p}) :=
    measurable_pi_iff.mpr fun q => measurable_pi_apply q.val
  have ht (j : ℤ) : Measurable (translate j) := measurable_id.add measurable_const
  have hG (j : ℤ) : Measurable (fun o => G o j) :=
    (hc₁.comp (ho.comp ((ht _).comp (fill_measurable _)))).div
      (hc₂.comp (ho.comp ((ht _).comp (measurable_const.add (fill_measurable _)))))
  let good (v : Outside {p} × PrimeIntegers p) :=
    fill {p} v.1 ∈ A → δ^[k + 1] (F v.2) 0 * δ^[k + 1] (G v.1) 0 = 1
  have hg : MeasurableSet {v | good v} := by
    have hm : Measurable (fun v : Outside {p} × PrimeIntegers p =>
        δ^[k + 1] (F v.2) 0 * δ^[k + 1] (G v.1) 0) :=
      ((measurable_diff_iter (k + 1) F hF 0).comp measurable_snd).mul
        ((measurable_diff_iter (k + 1) G hG 0).comp measurable_fst)
    have he : {v | good v} =
        ((fill {p} ∘ Prod.fst) ⁻¹' A)ᶜ ∪
          {v | δ^[k + 1] (F v.2) 0 * δ^[k + 1] (G v.1) 0 = 1} :=
      Set.ext fun _ => imp_iff_not_or
    rw [he]
    exact ((live_run_measurable B L _).preimage
      ((fill_measurable _).comp measurable_fst)).compl.union
      (measurableSet_eq_fun hm measurable_const)
  have hh₂ := (ResidueHaar.translationInvariant a).quasiMeasurePreserving.ae h₂
  have hh : ∀ᵐ v ∂ν.prod (haar p.val), good v := by
    rw [← mp.map_eq]
    apply (ae_map_iff mp.measurable.aemeasurable hg).mpr
    filter_upwards [h, h₁, hh₂] with z hz hz₁ hz₂ hlive
    have hl := (live_run_fill B p hp L (k + 2) z).mp hlive
    have hfill (b : ProfiniteInt) (j : ℤ) :
        outside {p} (translate j (b + fill {p} (outside {p} z))) =
          outside {p} (translate j (b + z)) := by
      funext q
      have hq := q.property
      simp [outside, fill, ResidueSpec.translate, ResidueSpec.diagonal, hq]
    have he (j : ℤ) : localFactorPath χ₁ w₁ z (j * (L.val : ℤ)) /
        localFactorPath χ₂ w₂ (a + z) (j * (L.val : ℤ)) =
          F (z p) j * G (outside {p} z) j := by
      change ResidueSpec.localFactorPath χ₁ w₁ z _ / ResidueSpec.localFactorPath χ₂ w₂ (a + z) _ = _
      rw [hz₁, hz₂]
      have h0 := hfill 0 (j * (L.val : ℤ))
      rw [zero_add, zero_add] at h0
      simp only [F, G, H, h0, hfill, ← mul_div_mul_comm]
      change _ * _ / (_ * _) = _ * _ / (_ * _)
      simp only [ResidueSpec.translate, ResidueSpec.diagonal, Pi.add_apply, Pi.intCast_apply]
      rw [add_comm (a p) (z p), add_right_comm (z p) (a p)]
    have hr := hz hl
    rw [funext he, diff_iter_mul] at hr
    exact hr
  have hh' := Measure.ae_ae_of_ae_prod hh
  let S : Set (Outside {p}) := {o | fill {p} o ∈ A}
  have hS : ν S ≠ 0 := by
    have hSm : MeasurableSet S := (live_run_measurable B L _).preimage (fill_measurable _)
    rw [Measure.map_apply ho hSm]
    have he : outside {p} ⁻¹' S = A := Set.ext fun z => live_run_fill B p hp L (k + 2) z
    rwa [he, ← pos_iff_ne_zero]
  obtain ⟨o, hoS, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS (ae_restrict_of_ae hh')
  refine ⟨(δ^[k + 1] (G o) 0)⁻¹, ?_⟩
  filter_upwards [hgood] with y hy
  have he := hy hoS
  have hF0 := diff_along p L.val (k + 1) H y 0
  simp only [zero_mul, Int.cast_zero, add_zero] at hF0
  change δ^[k + 1] (F y) 0 = _ at hF0
  exact hF0 ▸ eq_inv_of_mul_eq_one_left he

theorem goodLocalAgreement : goodLocalAgreementStatement := by
  intro Ω _ μ _ T Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k P₁ P₂ hT hZ₁ hZ₂ h₁ h₂ hB hw₁ hw₂ hP _ hs
  dsimp only
  let q : ℕ+ := ⟨Nat.lcm χ₁.level.val χ₂.level.val,
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero χ₁.level.ne_zero χ₂.level.ne_zero)⟩
  let L := liveModulus B k q
  let a := fun x => Z₂ x - Z₁ x
  have ha : AEMeasurable a μ := hZ₂.sub hZ₁
  have hsec := conditional_progression_ratio μ T Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k L P₁ P₂
    hT hZ₁ hZ₂ h₁ h₂ hP hs
  have hpos := positive_live_run B k q hB
  filter_upwards [ae_of_ae_map ha hsec] with x hx p hp
  have hdiff := constant_local_difference B p hp k L χ₁ χ₂ w₁ w₂ (a x) hw₁ hw₂ hpos hx
  refine ⟨hdiff, ?_⟩
  have hcop : ¬ p.val ∣ L.val := by
    intro hd
    exact hp ((ComplexShiftLimits.memLiveModulusPrimes B k q p).mp
      ((ComplexShiftLimits.primeDvdLiveModulus B k q p).mp hd)).1
  have hm : Measurable (fun y : PrimeIntegers p =>
      localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a x p)) :=
    (measurable_piece χ₁ w₁ p).div
      ((measurable_piece χ₂ w₂ p).comp (measurable_id.add measurable_const))
  obtain ⟨e, g, hg⟩ := PeriodicDifference.finitePeriod p L.val k hcop _ hm.aemeasurable hdiff
  exact identifyLocalPairs χ₁ χ₂ w₁ w₂ p (a x p) e g hg

end
end ComplexShiftLimits.GoodLocalAgreement

import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalPA
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ACharacterLaws
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitCharacters
import Mathlib.Topology.TietzeExtension
import Batteries.Tactic.OpenPrivate

open Filter Set
open ArithmeticShiftLaws.ResidueSpecs (profiniteIntValue residueValue)
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

open private pa_const pa_continuous_of_separatesPoints meanError pa_of_eventual phaseSum
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

private theorem complete_multiplicative (v : CompletePhase) :
    IsMultiplicative (fun n => v n) :=
  ⟨v.one_apply, fun _ _ hm hn _ => v.map_mul hm hn⟩

private theorem pa_phase {N : ℕ → ℕ} (v : Phase) (hv : IsMultiplicative v) :
    IsPhaseApproximable N (fun _ n => (v n : ℂ)) := by
  refine ⟨⟨1, fun _ _ _ => (Circle.norm_coe _).le⟩, fun ε hε => ?_⟩
  refine ⟨1, fun _ _ => 1, fun _ _ => v, by simp, fun _ _ => hv, ?_⟩
  simpa [prefixAverage, CoreSpec.prefixAverage] using hε

private theorem pa_congr_positive {N : ℕ → ℕ} {S T : ℕ → ℕ → ℂ}
    (h : ∀ j n, 0 < n → S j n = T j n) (hT : IsPhaseApproximable N T) :
    IsPhaseApproximable N S := by
  obtain ⟨⟨B, hB⟩, hT⟩ := hT
  refine ⟨⟨B, fun j n hn => (h j n hn).symm ▸ hB j n hn⟩, fun ε hε => ?_⟩
  obtain ⟨M, c, v, hc, hv, herr⟩ := hT ε hε
  refine ⟨M, c, v, hc, hv, ?_⟩
  convert herr using 2
  funext j
  unfold CoreSpec.prefixAverage
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp only [h j n (Finset.mem_Icc.mp hn).1]

private theorem pa_finset_sum {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℂ)
    (hf : ∀ i ∈ s, IsPhaseApproximable N (f i)) :
    IsPhaseApproximable N (fun j n => ∑ i ∈ s, f i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pa_const N 0)
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using phaseApproximable_add N hN _ _
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem pa_finset_prod {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℂ)
    (hf : ∀ i ∈ s, IsPhaseApproximable N (f i)) :
    IsPhaseApproximable N (fun j n => ∏ i ∈ s, f i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pa_const N 1)
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using phaseApproximable_mul N hN _ _
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For coprime arguments at most one of the two arguments contains a given prime.
The sign of a prime-power divisibility test is therefore a multiplicative phase. -/
private theorem pa_prime_power_dvd {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsPhaseApproximable N (fun _ n => if p ^ k ∣ n then (1 : ℂ) else 0) := by
  classical
  cases k with
  | zero => simpa using (pa_const N 1)
  | succ k =>
    let v : Phase := fun n => if p ^ (k + 1) ∣ n then -1 else 1
    have hv : IsMultiplicative v := by
      refine ⟨?_, fun m n hm hn hmn => ?_⟩
      · have hk := hp.pow_dvd_iff_le_factorization (k := k + 1) (n := 1) one_ne_zero
        simp [v, hk]
      have hz : p ∣ m → ¬ p ∣ n := fun hpm hpn =>
        hp.ne_one (Nat.dvd_one.mp (hmn ▸ Nat.dvd_gcd hpm hpn))
      have hmul := hp.pow_dvd_iff_le_factorization (k := k + 1) (mul_ne_zero hm.ne' hn.ne')
      rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply] at hmul
      by_cases hpm : p ∣ m
      · have hpn := Nat.factorization_eq_zero_of_not_dvd (hz hpm)
        rw [hpn, add_zero, ← hp.pow_dvd_iff_le_factorization hm.ne'] at hmul
        have hnp : ¬ p ^ (k + 1) ∣ n := by
          rw [hp.pow_dvd_iff_le_factorization hn.ne']
          simp [hpn]
        simp [v, hmul, hnp]
      · have hzm := Nat.factorization_eq_zero_of_not_dvd hpm
        rw [hzm, zero_add, ← hp.pow_dvd_iff_le_factorization hn.ne'] at hmul
        have hmp : ¬ p ^ (k + 1) ∣ m := by
          rw [hp.pow_dvd_iff_le_factorization hm.ne']
          simp [hzm]
        simp [v, hmul, hmp]
    apply pa_congr_positive (T := fun _ n => (1 / 2 : ℂ) + (-1 / 2 : ℂ) * (v n : ℂ))
    · intro j n hn
      by_cases h : p ^ (k + 1) ∣ n <;> simp [v, h, ← Nat.succ_eq_add_one] <;> ring
    · exact phaseApproximable_add N hN _ _ (pa_const N _) <|
        phaseApproximable_smul N hN _ _ (pa_phase v hv)

private theorem pa_dvd {N : ℕ → ℕ} (hN : IsCutoffSequence N) {d : ℕ} (hd : d ≠ 0) :
    IsPhaseApproximable N (fun _ n => if d ∣ n then (1 : ℂ) else 0) := by
  classical
  let f : ℕ → ℕ → ℕ → ℂ := fun p _ n => if p ^ d.factorization p ∣ n then 1 else 0
  apply pa_congr_positive (T := fun j n => ∏ p ∈ d.primeFactors, f p j n)
  · intro j n hn
    have hiff : d ∣ n ↔ ∀ p ∈ d.primeFactors, p ^ d.factorization p ∣ n := by
      rw [← Nat.factorization_le_iff_dvd hd hn.ne']
      constructor
      · intro h p hp
        exact (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.ne' |>.2 (h p)
      · intro h p
        by_cases hp : p ∈ d.primeFactors
        · exact (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.ne' |>.1 (h p hp)
        · have hzero := Finsupp.notMem_support_iff.mp
            (show p ∉ d.factorization.support by simpa only [Nat.support_factorization] using hp)
          simp [hzero]
    by_cases h : ∀ p ∈ d.primeFactors, p ^ d.factorization p ∣ n
    · rw [ite_eq_left (hiff.mpr h)]
      exact (Finset.prod_eq_one fun p hp => ite_eq_left (h p hp)).symm
    · rw [ite_eq_right (hiff.not.mpr h)]
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact (Finset.prod_eq_zero hp (ite_eq_right hpn)).symm
  · exact pa_finset_prod hN _ f fun p hp => pa_prime_power_dvd hN (Nat.prime_of_mem_primeFactors hp) _

private theorem pa_reduced_unit {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    {d Q : ℕ} (hd : 0 < d) (hQ : Q ≠ 0) :
    IsPhaseApproximable N (fun _ n => if d ∣ n ∧ (n / d).Coprime Q then (1 : ℂ) else 0) := by
  classical
  let f : ℕ → ℕ → ℕ → ℂ := fun p _ n => if d * p ∣ n then 0 else 1
  have hprod : IsPhaseApproximable N (fun j n => ∏ p ∈ Q.primeFactors, f p j n) := by
    apply pa_finset_prod hN
    intro p hp
    apply pa_congr_positive (T := fun _ n => 1 + (-1 : ℂ) * (if d * p ∣ n then 1 else 0))
    · intro j n hn
      by_cases h : d * p ∣ n <;> simp [f, h]
    · exact phaseApproximable_add N hN _ _ (pa_const N 1) <|
        phaseApproximable_smul N hN _ _ (pa_dvd hN (mul_ne_zero hd.ne'
          (Nat.prime_of_mem_primeFactors hp).ne_zero))
  refine pa_congr_positive (T := fun j n =>
    (if d ∣ n then (1 : ℂ) else 0) * ∏ p ∈ Q.primeFactors, f p j n) ?_ <|
    phaseApproximable_mul N hN _ _ (pa_dvd hN hd.ne') hprod
  intro j n hn
  by_cases hdn : d ∣ n
  · simp only [hdn, true_and, ite_true, one_mul]
    have hiff : (n / d).Coprime Q ↔ ∀ p ∈ Q.primeFactors, ¬ d * p ∣ n := by
      rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
      push Not
      constructor
      · rintro ⟨p, hp, hpn, hpQ⟩
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQ⟩,
          (Nat.mul_div_cancel' hdn) ▸ Nat.mul_dvd_mul_left d hpn⟩
      · rintro ⟨p, hp, hpn⟩
        rw [← Nat.mul_div_cancel' hdn, Nat.mul_dvd_mul_iff_left hd] at hpn
        exact ⟨p, Nat.prime_of_mem_primeFactors hp, hpn, Nat.dvd_of_mem_primeFactors hp⟩
    by_cases h : ∀ p ∈ Q.primeFactors, ¬ d * p ∣ n
    · rw [ite_eq_left (hiff.mpr h)]
      exact (Finset.prod_eq_one fun p hp => ite_eq_right (h p hp)).symm
    · rw [ite_eq_right (hiff.not.mpr h)]
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact (Finset.prod_eq_zero (f := fun p => f p j n) hp (ite_eq_left hpn)).symm
  · simp [hdn]

/-- A residue class with representative a is a unit class after dividing by gcd(a,q).
The unit expansion on that smaller modulus gives an exact finite expression. -/
private theorem pa_residue_indicator {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    (q : ℕ) [NeZero q] (a : ZMod q) :
    IsPhaseApproximable N (fun _ n => if (n : ZMod q) = a then (1 : ℂ) else 0) := by
  classical
  let d := a.val.gcd q
  let Q := q / d
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hda : d ∣ a.val := Nat.gcd_dvd_left _ _
  have hmulQ : d * Q = q := Nat.mul_div_cancel' hdq
  have hQ : Q ≠ 0 := fun h => (NeZero.ne q) (by simpa [h] using hmulQ.symm)
  let : NeZero Q := ⟨hQ⟩
  have hb : IsUnit ((a.val / d : ℕ) : ZMod Q) := ZMod.isUnit_iff_coprime _ _ |>.2
    (Nat.gcd_div_gcd_div_gcd_of_pos_right hq)
  let coeff : DirichletCharacter ℂ Q → ℂ := fun χ =>
    (Q.totient : ℂ)⁻¹ * star (χ ((a.val / d : ℕ) : ZMod Q)) * (characterStar χ d : ℂ)⁻¹
  let mask : ℕ → ℂ := fun n => if d ∣ n ∧ (n / d).Coprime Q then 1 else 0
  have hsum : IsPhaseApproximable N
      (fun _ n => ∑ χ : DirichletCharacter ℂ Q, coeff χ * (characterStar χ n : ℂ)) :=
    pa_finset_sum hN _ _ fun χ _ => phaseApproximable_smul N hN _ _ <|
      pa_phase (fun n => characterStar χ n) (complete_multiplicative (characterStar χ))
  refine pa_congr_positive (T := fun _ n =>
    mask n * ∑ χ : DirichletCharacter ℂ Q, coeff χ * (characterStar χ n : ℂ)) ?_ <|
    phaseApproximable_mul N hN _ _ (pa_reduced_unit hN hd hQ) hsum
  intro j n hn
  have hcast : (a.val : ZMod q) = a := ZMod.natCast_zmod_val a
  have hd_of_eq (h : (n : ZMod q) = a) : d ∣ n := by
    have hc := ((ZMod.natCast_eq_natCast_iff n a.val q).1 (h.trans hcast.symm)).of_dvd hdq
    exact Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr hda))
  by_cases hdn : d ∣ n
  · have hn' : 0 < n / d := by
      apply Nat.pos_of_ne_zero
      intro he
      have := Nat.mul_div_cancel' hdn
      exact hn.ne' (by simpa [he] using this.symm)
    have heq : (n : ZMod q) = a ↔ ((n / d : ℕ) : ZMod Q) = ((a.val / d : ℕ) : ZMod Q) := by
      have hleft : (n : ZMod q) = a ↔ n ≡ a.val [MOD q] :=
        by simpa only [hcast] using ZMod.natCast_eq_natCast_iff n a.val q
      rw [hleft, ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.mul_div_cancel' hdn, Nat.mul_div_cancel' hda, hmulQ] using
        (Nat.ModEq.mul_left_cancel_iff' (a := n / d) (b := a.val / d) (m := Q) hd.ne')
    by_cases hcop : (n / d).Coprime Q
    · have heq' : (n : ZMod q) = a ↔ ((n / d : ℕ) : ZMod Q) = (hb.unit : ZMod Q) :=
        heq.trans (by rw [hb.unit_spec])
      have hi : (if (n : ZMod q) = a then (1 : ℂ) else 0) =
          (if ((n / d : ℕ) : ZMod Q) = (hb.unit : ZMod Q) then 1 else 0) := by
        simp only [heq']
      rw [hi, UnitCharacters.residue_indicator, hb.unit_spec,
        show mask n = 1 from ite_eq_left ⟨hdn, hcop⟩, one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      have hphase := congrArg (fun z : Circle => (z : ℂ)) ((characterStar χ).map_mul hd hn')
      rw [Nat.mul_div_cancel' hdn, Circle.coe_mul, characterStar_apply_coprime χ _ hn' hcop] at hphase
      have hnz := Circle.coe_ne_zero (characterStar χ d)
      dsimp [coeff]
      rw [hphase]
      field_simp
    · have hne : (n : ZMod q) ≠ a := fun h => by
        have hu : IsUnit (((n / d : ℕ) : ZMod Q)) := (heq.mp h).symm ▸ hb
        exact hcop ((ZMod.isUnit_iff_coprime _ _).mp hu)
      simp [mask, hcop, hne]
  · have hne : (n : ZMod q) ≠ a := fun h => hdn (hd_of_eq h)
    simp [mask, hdn, hne]

private def clippedPosition (m n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨min 1 ((n : ℝ) / (m : ℝ)),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩

private theorem circle_extension {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ g : C(UnitAddCircle, ℂ), (∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x : ℝ, x ∈ Icc δ 1 →
        g ((Real.log x / (1 - Real.log δ) : ℝ) : UnitAddCircle) = (x : ℂ) := by
  let L := 1 - Real.log δ
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ₁
  have hL : 0 < L := by dsimp [L]; linarith
  let e : Icc δ 1 → UnitAddCircle := fun x => (Real.log (x : ℝ) / L : ℝ)
  have hpos (x : Icc δ 1) : 0 < (x : ℝ) := hδ.trans_le x.property.1
  have he : Continuous e := (AddCircle.continuous_mk' 1).comp <|
    (continuous_subtype_val.log fun x => (hpos x).ne').div_const L
  have hmem (x : Icc δ 1) : Real.log (x : ℝ) / L ∈ Ioc (-1 : ℝ) (-1 + 1) := by
    refine ⟨(lt_div_iff₀ hL).2 ?_, ?_⟩
    · have := Real.log_le_log hδ x.property.1
      dsimp [L]
      linarith
    · rw [neg_add_cancel]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hpos x).le x.property.2) hL.le
  have heinj : Function.Injective e := by
    intro x y h
    have hz := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hmem x) (hmem y)).mp h
    apply Subtype.ext
    exact (Real.log_injOn_pos (hpos x) (hpos y)) ((div_left_inj' hL.ne').mp hz)
  obtain ⟨G, hG⟩ := (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc δ 1, ℝ)).exists_extension'
    (he.isClosedEmbedding heinj)
  let g : C(UnitAddCircle, ℂ) :=
    ⟨fun x => (max 0 (min 1 (G x)) : ℝ),
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min G.continuous))⟩
  refine ⟨g, fun x => ?_, fun x hx => ?_⟩
  · change ‖((max 0 (min 1 (G x)) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · have hxG : G (e ⟨x, hx⟩) = x := congrFun hG ⟨x, hx⟩
    change ((max 0 (min 1 (G (e ⟨x, hx⟩))) : ℝ) : ℂ) = _
    rw [hxG, min_eq_right hx.2, max_eq_right (hδ.le.trans hx.1)]

private theorem fourier_log_ratio (a : ℤ) (L : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    fourier a ((Real.log ((n : ℝ) / (m : ℝ)) / L : ℝ) : UnitAddCircle) =
      Complex.exp (-Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ) *
        (Real.log (m : ℝ) : ℂ)) * (twist (2 * Real.pi * (a : ℝ) / L) n : ℂ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [fourier_coe_apply, twist_apply _ _ hn, ← Complex.exp_add, Real.log_div hn' hm']
  push_cast
  congr 1
  ring

private theorem prefix_small {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, if (n : ℝ) < δ * m then (2 : ℝ) else 0) ≤
      2 * δ * m := by
  classical
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 m).filter (fun n : ℕ => (n : ℝ) < δ * m) ⊆
      Finset.Icc 1 ⌊δ * m⌋₊ := by
    intro n hn
    obtain ⟨hn, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, Nat.le_floor hlt.le⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (δ * m) * 2 := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hcard).trans (Nat.floor_le (mul_nonneg hδ (Nat.cast_nonneg _)))) (by norm_num)
    _ = _ := by ring

private theorem pa_position {N : ℕ → ℕ} (hN : IsCutoffSequence N) :
    IsPhaseApproximable N (fun j n => ((clippedPosition (N j) n : ℝ) : ℂ)) := by
  refine pa_of_eventual N _ ⟨1, fun j n _ => ?_⟩ (fun ε hε => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (clippedPosition (N j) n).property.1]
    exact (clippedPosition (N j) n).property.2
  let δ := min (1 / 2 : ℝ) (ε / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  obtain ⟨g, hg, hmatch⟩ := circle_extension hδ hδ₁
  obtain ⟨hconv, hpoly⟩ := Fourier.fejerCircleApproximation g
  obtain ⟨M, hM⟩ := (Metric.tendstoUniformly_iff.mp hconv (ε / 2) (by positivity)).exists
  obtain ⟨k, a, c, hc⟩ := hpoly M
  let L := 1 - Real.log δ
  let freq : Fin k → ℝ := fun i => 2 * Real.pi * (a i : ℝ) / L
  let b : ℕ → Fin k → ℂ := fun j i => c i *
    Complex.exp (-Complex.I * (freq i : ℂ) * (Real.log (N j : ℝ) : ℂ))
  let v : ℕ → Fin k → Phase := fun _ i n => twist (freq i) n
  refine ⟨Fin k, inferInstance, b, v, ∑ i, ‖c i‖, ?_, ?_, Eventually.of_forall fun j => ?_⟩
  · intro j i
    have he : ‖Complex.exp (-Complex.I * (freq i : ℂ) *
        (Real.log (N j : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
        neg_zero, Real.exp_zero]
    rw [show b j i = _ from rfl, norm_mul, he, mul_one]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ i)
  · intro j i
    exact complete_multiplicative (twist (freq i))
  have hNj : 0 < (N j : ℝ) := by exact_mod_cast hN.1 j
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 (N j)) :
      ‖((clippedPosition (N j) n : ℝ) : ℂ) - phaseSum b v j n‖ ≤
        ε / 2 + if (n : ℝ) < δ * N j then 2 else 0 := by
    let x : ℝ := (n : ℝ) / (N j : ℝ)
    let y : UnitAddCircle := (Real.log x / L : ℝ)
    have hy : phaseSum b v j n = ∑ i, c i * fourier (a i) y := by
      unfold phaseSum
      apply Finset.sum_congr rfl
      intro i _
      rw [fourier_log_ratio (a i) L (hN.1 j) (Finset.mem_Icc.mp hn).1]
      exact mul_assoc _ _ _
    have happrox : ‖g y - phaseSum b v j n‖ ≤ ε / 2 := by
      rw [hy, ← hc]
      exact (by simpa [dist_eq_norm, norm_sub_rev] using (hM y).le)
    have hclip : ((clippedPosition (N j) n : ℝ) : ℂ) = (x : ℂ) := by
      change ((min 1 x : ℝ) : ℂ) = _
      rw [min_eq_right ((div_le_one hNj).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2))]
    by_cases hnδ : (n : ℝ) < δ * N j
    · rw [ite_eq_left hnδ]
      have hxnorm : ‖((clippedPosition (N j) n : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (clippedPosition (N j) n).property.1]
        exact (clippedPosition (N j) n).property.2
      have htri := norm_sub_le ((clippedPosition (N j) n : ℝ) : ℂ) (g y)
      have hsplit := norm_add_le (((clippedPosition (N j) n : ℝ) : ℂ) - g y)
        (g y - phaseSum b v j n)
      rw [sub_add_sub_cancel] at hsplit
      linarith [hg y]
    · rw [ite_eq_right hnδ, add_zero, hclip]
      have hx : x ∈ Icc δ 1 := ⟨(le_div_iff₀ hNj).mpr (le_of_not_gt hnδ),
        (div_le_one hNj).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)⟩
      rw [← hmatch x hx]
      exact happrox
  simp only [meanError, prefixAverage, CoreSpec.prefixAverage]
  apply (div_le_iff₀ hNj).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (N j), (ε / 2 + if (n : ℝ) < δ * N j then 2 else 0) :=
      Finset.sum_le_sum hpoint
    _ ≤ ε * (N j : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hsmall := prefix_small hδ.le (N j)
      nlinarith [mul_nonneg (sub_nonneg.mpr hδε) hNj.le]

private abbrev LocalInput := profiniteIntValue × Icc (0 : ℝ) 1

private def positionTest : C(LocalInput, ℂ) :=
  ⟨fun x => ((x.2 : ℝ) : ℂ), Complex.continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_snd)⟩

private def residueTest (q : ℕ) [NeZero q] (a : ZMod q) : C(LocalInput, ℂ) :=
  ⟨fun x => if residueValue q x.1 = a then 1 else 0,
    (continuous_of_discreteTopology (f := fun b : ZMod q => if b = a then (1 : ℂ) else 0)).comp
      ((OrdinaryV89.ProfiniteInt.continuous_residue q).comp continuous_fst)⟩

theorem residuePositionPhaseApproximation :
    LocalPASpec.residuePositionPhaseApproximationStatement := by
  classical
  intro N hN f
  let Y : ℕ → ℕ → LocalInput := fun j n => ((n : profiniteIntValue), clippedPosition (N j) n)
  change IsPhaseApproximable N (fun j n => f (Y j n))
  let G : Set C(LocalInput, ℂ) :=
    {g | g = positionTest ∨ ∃ (q : ℕ) (hq : NeZero q) (a : ZMod q), g = @residueTest q hq a}
  apply pa_continuous_of_separatesPoints N hN Y G _ _ f
  · rintro g (rfl | ⟨q, hq, a, rfl⟩)
    · exact pa_position hN
    · simpa only [Y, residueTest, ContinuousMap.coe_mk, map_natCast] using
        pa_residue_indicator hN q a
  · intro x y hxy
    by_cases hpos : x.2 = y.2
    · have hres : x.1 ≠ y.1 := fun h => hxy (Prod.ext h hpos)
      suffices hex : ∃ (q : ℕ) (hq : NeZero q), @residueValue q hq x.1 ≠ @residueValue q hq y.1 by
        obtain ⟨q, hq, hqxy⟩ := hex
        refine ⟨residueTest q (residueValue q x.1), Or.inr ⟨q, hq, residueValue q x.1, rfl⟩, ?_⟩
        simp [residueTest, Ne.symm hqxy]
      by_contra! h
      exact hres (OrdinaryV89.ProfiniteInt.ext_of_residue fun q hq => h q hq)
    · refine ⟨positionTest, Or.inl rfl, ?_⟩
      exact fun e => hpos (Subtype.ext (Complex.ofReal_injective e))

end

end ArithmeticShiftLaws

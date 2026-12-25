import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SquareFreeLoop
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_01

namespace JointGeometry.GEO02.SquareFree

open Polynomial Specs.GEO02.Arithmetic Specs.GEO02.UnitDivision Specs.GEO02.Xgcd
open Specs.GEO02.SquareFree
open scoped BigOperators

universe u

abbrev decompose := @Specs.GEO02.SquareFree.decompose

open private powerCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_01
open private mul_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private add_spec nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private monic_gcd from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SquareFreeLoop
open private denote_cons denote_nil singleton_spec equal_one_iff initial_multiplicity
  monic_eq_one_of_multiplicity from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SquareFreeLoop
open private one_valid one_denote from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd

variable {K : Type u} [Field K] {F : EffectiveField K} {o : StorageOrder 1}

local notation "P" => denote (F := F)
local notation "V" => Valid (F := F) o
local notation "E" => F.toEffectiveRing
local notation "val" => F.toScalarCoding.value

theorem enumerationExists : Specs.GEO02.SquareFree.enumerationExists.{u} := by
  classical
  intro K _ _ F
  let := Fintype.ofFinite K
  choose encode hencode using F.toScalarCoding.covers
  refine ⟨⟨(Finset.univ.toList : List K).map encode, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, hencode a⟩
  · intro a
    exact ⟨encode a, List.mem_map.mpr ⟨a, by simp, rfl⟩, hencode a⟩

private theorem powerCode_value (a : Code F) (n : ℕ) :
    val (powerCode F a n).val = val a.val ^ n := by
  induction n with
  | zero => simp [powerCode, ScalarCoding.value, F.one_correct]
  | succ n ih => rw [powerCode, mul_value, ih, pow_succ]

variable [Finite K] {p : ℕ} [CharP K p]

private theorem inverse_value (s : ScalarEnumeration F.toScalarCoding) (a : Code F) :
    val (inverseFrobenius F s p a).val ^ p = val a.val := by
  let : ExpChar K p := ExpChar.prime (CharP.char_is_prime K p)
  let test := fun b : Code F =>
    (F.equal.run ((powerCode F b p).val, a.val)
      ⟨(powerCode F b p).property, a.property⟩).val
  let candidates := s.codes.attach.map fun c => (⟨c.val, s.valid c.val c.property⟩ : Code F)
  change val ((candidates.find? test).getD (zeroCode F)).val ^ p = val a.val
  have htest (b : Code F) : test b = true ↔ val b.val ^ p = val a.val := by
    rw [← powerCode_value b p]
    exact (F.equal.run _ _).property
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective (frobenius K p).injective (val a.val)
  change x ^ p = val a.val at hx
  obtain ⟨c, hc, he⟩ := s.covers x
  let b : Code F := ⟨c, s.valid c hc⟩
  have hb : b ∈ candidates := List.mem_map.mpr ⟨⟨c, hc⟩, by simp, rfl⟩
  have ht : test b = true := (htest b).2 (by simpa [b, ScalarCoding.value, he] using hx)
  cases h : candidates.find? test with
  | none => exact ((List.find?_eq_none.mp h) b hb ht).elim
  | some y => exact (htest y).1 (List.find?_some h)

private theorem root_entries_spec (s : ScalarEnumeration F.toScalarCoding) (f : Entries E) :
    V (rootEntries F o s p f) ∧
    ∀ n, (P (rootEntries F o s p f) ^ p).coeff n =
      if p ∣ n then (P f).coeff n else 0 := by
  let : ExpChar (Polynomial K) p := ExpChar.prime (CharP.char_is_prime K p)
  have hp := (CharP.char_is_prime K p).pos
  induction f with
  | nil =>
    rw [rootEntries]
    refine ⟨nil_spec.1, fun n => ?_⟩
    simp [denote_nil, zero_pow hp.ne']
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rw [rootEntries, denote_cons]
    by_cases h : p ∣ a 0
    · rw [ite_eq_left h]
      obtain ⟨hv, he⟩ := singleton_spec (o := o) (fun _ => a 0 / p)
        (inverseFrobenius F s p b)
      obtain ⟨hv', he'⟩ := add_spec hv ih.1
      change P _ = P _ + P _ at he'
      refine ⟨hv', fun n => ?_⟩
      rw [he', he, add_pow_expChar, monomial_pow, inverse_value, Nat.div_mul_cancel h,
        coeff_add, ih.2, coeff_add]
      by_cases hn : p ∣ n
      · simp [hn]
      · have hne : a 0 ≠ n := fun eq => hn (eq ▸ h)
        simp [hn, coeff_monomial, hne]
    · rw [ite_eq_right h]
      refine ⟨ih.1, fun n => ?_⟩
      rw [ih.2]
      by_cases hn : p ∣ n
      · have hne : a 0 ≠ n := fun eq => h (eq.symm ▸ hn)
        simp [hn, coeff_add, coeff_monomial, hne]
      · simp [hn]

private theorem root_power (s : ScalarEnumeration F.toScalarCoding) (f : Entries E)
    (h : derivative (P f) = 0) : (P (rootEntries F o s p f)) ^ p = P f := by
  ext n
  rw [(root_entries_spec (o := o) s f).2]
  by_cases hn : p ∣ n
  · simp [hn]
  · rw [ite_eq_right hn]
    cases n with
    | zero => exact (hn (dvd_zero p)).elim
    | succ n =>
      have he := congrArg (fun g : Polynomial K => g.coeff n) h
      simp only [coeff_derivative, coeff_zero] at he
      exact ((mul_eq_zero.mp he).resolve_right (fun he' =>
        hn ((CharP.cast_eq_zero_iff K p (n + 1)).mp (by simpa only [Nat.cast_add, Nat.cast_one] using he')))).symm

omit [Finite K] in
private theorem monic_eq_of_multiplicity {a b : Polynomial K} (ha : a.Monic) (hb : b.Monic)
    (h : ∀ q : Polynomial K, Irreducible q → multiplicity q a = multiplicity q b) :
    a = b := by
  apply eq_of_monic_of_associated ha hb
  exact (UniqueFactorizationMonoid.associated_iff_multiplicity_eq ha.ne_zero hb.ne_zero).2
    (fun q hq => h q hq.irreducible)

set_option maxHeartbeats 800000 in
private theorem derivative_zero_of_multiplicity (c : Entries E) (hv : V c) (hc : (P c).Monic)
    (hm : ∀ q : Polynomial K, Irreducible q → p ∣ multiplicity q (P c)) :
    derivative (P c) = 0 := by
  let : PerfectField K := PerfectField.ofFinite
  obtain ⟨hdv, hde⟩ := SquareFreeLoop.derivativeExact F o c hv
  obtain ⟨_, _, _, _, _, hg, _, _, _⟩ := Xgcd.xgcdExact F o c _ hv hdv
  let d := P (xgcd F o c (SquareFreeLoop.derivativeEntries F o c)).gcd
  change IsMonicGcd (P c) (P (SquareFreeLoop.derivativeEntries F o c)) d at hg
  rw [hde] at hg
  have he : d = P c := by
    apply monic_eq_of_multiplicity (monic_gcd hc hg) hc
    intro q hq
    rw [initial_multiplicity hc hq hg, ringChar.eq K p, ite_eq_left (hm q hq)]
  have hdvd := hg.2.2.2.1
  rw [he] at hdvd
  exact dvd_derivative_iff.mp hdvd

private theorem recover_root (s : ScalarEnumeration F.toScalarCoding) (c : Entries E)
    (hv : V c) (hc : (P c).Monic)
    (hm : ∀ q : Polynomial K, Irreducible q → p ∣ multiplicity q (P c)) :
    let t := rootEntries F o s p c
    V t ∧ (P t).Monic ∧ P t ^ p = P c := by
  let t := rootEntries F o s p c
  have hp := root_power (o := o) s c (derivative_zero_of_multiplicity c hv hc hm)
  refine ⟨(root_entries_spec s c).1, ?_, hp⟩
  let : ExpChar K p := ExpChar.prime (CharP.char_is_prime K p)
  apply (frobenius K p).injective
  change (P t).leadingCoeff ^ p = (1 : K) ^ p
  rw [← leadingCoeff_pow, hp, hc.leadingCoeff, one_pow]

private structure Correct (f : Polynomial K) (r : Factors F) : Prop where
  valid : ∀ j, V (r.factor j)
  monic : ∀ j, (P (r.factor j)).Monic
  tailOne : ∀ j, r.bound ≤ j → P (r.factor j) = 1
  counts : ∀ (q : Polynomial K), Irreducible q → ∀ j,
    multiplicity q (P (r.factor j)) = if multiplicity q f = j + 1 then 1 else 0

omit [Finite K] in
private theorem unit_correct {f : Polynomial K} (h : f = 1) :
    Correct (o := o) f (unitFactors F) := by
  subst f
  refine ⟨fun _ => one_valid, fun _ => ?_, fun _ _ => one_denote, fun q hq j => ?_⟩
  · change (P (oneEntries F)).Monic
    rw [one_denote]
    exact monic_one
  · change multiplicity q (P (oneEntries F)) = _
    simp [one_denote]

omit [Finite K] [CharP K p] in
private theorem residual_data {f : Polynomial K} (hf : f.Monic) {c : Polynomial K}
    (hc : c.Monic) (hm : ∀ q : Polynomial K, Irreducible q →
      multiplicity q c = if p ∣ multiplicity q f then multiplicity q f else 0) :
    c ∣ f ∧ ∀ q : Polynomial K, Irreducible q → p ∣ multiplicity q c := by
  refine ⟨(UniqueFactorizationMonoid.dvd_iff_multiplicity_le hc.ne_zero hf.ne_zero).2 ?_,
    fun q hq => ?_⟩
  · intro q hq
    rw [hm q hq.irreducible]
    split <;> simp
  · rw [hm q hq]
    split
    · assumption
    · exact dvd_zero p

omit [Finite K] [CharP K p] in
private theorem combine_correct {f t : Polynomial K} {zs : List (Entries E)} {r : Factors F}
    (hp : 0 < p)
    (hz : ∀ z ∈ zs, V z ∧ (P z).Monic)
    (hzcount : ∀ q : Polynomial K, Irreducible q → ∀ j,
      multiplicity q (P (zs[j]?.getD (oneEntries F))) =
        if multiplicity q f = j + 1 ∧ ¬ p ∣ multiplicity q f then 1 else 0)
    (hr : Correct (o := o) t r)
    (hm : ∀ q : Polynomial K, Irreducible q →
      p * multiplicity q t = if p ∣ multiplicity q f then multiplicity q f else 0) :
    Correct (o := o) f (combine F p zs r) := by
  have hstage (j : ℕ) :
      V (zs[j]?.getD (oneEntries F)) ∧ (P (zs[j]?.getD (oneEntries F))).Monic := by
    cases h : zs[j]? with
    | none => exact ⟨one_valid, by simpa only [Option.getD_none, one_denote] using (monic_one (R := K))⟩
    | some z => exact hz z (List.mem_of_getElem? h)
  have htail (j : ℕ) (hj : (combine F p zs r).bound ≤ j) :
      P ((combine F p zs r).factor j) = 1 := by
    change max zs.length (p * r.bound) ≤ j at hj
    change P (if p ∣ j + 1 then r.factor ((j + 1) / p - 1)
      else zs[j]?.getD (oneEntries F)) = 1
    split
    · apply hr.tailOne
      have hb : p * r.bound ≤ j := (le_max_right _ _).trans hj
      have he : p * ((j + 1) / p) = j + 1 := Nat.mul_div_cancel' ‹p ∣ j + 1›
      have hlt : r.bound < (j + 1) / p := Nat.lt_of_mul_lt_mul_left
        (show p * r.bound < p * ((j + 1) / p) by omega)
      omega
    · rw [List.getElem?_eq_none ((le_max_left _ _).trans hj)]
      exact one_denote
  refine ⟨fun j => ?_, fun j => ?_, htail, fun q hq j => ?_⟩
  · by_cases h : p ∣ j + 1
    · simpa [combine, h] using hr.valid ((j + 1) / p - 1)
    · simpa [combine, h] using (hstage j).1
  · by_cases h : p ∣ j + 1
    · simpa [combine, h] using hr.monic ((j + 1) / p - 1)
    · simpa [combine, h] using (hstage j).2
  · by_cases h : p ∣ j + 1
    · simp only [combine, h, ite_true, hr.counts q hq]
      have hidx : 0 < (j + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) h) hp
      rw [Nat.sub_add_cancel hidx]
      have he : p * ((j + 1) / p) = j + 1 := Nat.mul_div_cancel' h
      have hv : multiplicity q t = (j + 1) / p ↔ multiplicity q f = j + 1 := by
        constructor
        · intro ht
          have hm' := hm q hq
          rw [ht, he] at hm'
          split at hm'
          · exact hm'.symm
          · omega
        · intro hf
          apply Nat.mul_left_cancel hp
          rw [he, hm q hq, hf, ite_eq_left h]
      simp only [hv]
    · simp only [combine, h, ite_false, hzcount q hq]
      by_cases hf : multiplicity q f = j + 1 <;> simp [hf, h]

set_option maxHeartbeats 950000 in
private theorem fuel_correct (s : ScalarEnumeration F.toScalarCoding) (fuel : ℕ)
    (f : Entries E) (hf : V f) (hm : (P f).Monic) (hb : (P f).natDegree < fuel) :
    Correct (o := o) (P f) (decomposeFuel F o s p fuel f) := by
  induction fuel generalizing f with
  | zero => omega
  | succ fuel ih =>
    let r := SquareFreeLoop.decompose F o f
    obtain ⟨_, _, hcv, hcm, hz, hmult, _, _⟩ :=
      SquareFreeLoop.decomposeExact F o f (Or.inl inferInstance) hf hm
    have hchar := ringChar.eq K p
    have hc (q : Polynomial K) (hq : Irreducible q) :
        multiplicity q (P r.residual) =
          if p ∣ multiplicity q (P f) then multiplicity q (P f) else 0 := by
      simpa only [hchar] using (hmult q hq).1
    have hzcount (q : Polynomial K) (hq : Irreducible q) (j : ℕ) :
        multiplicity q (P (r.factors[j]?.getD (oneEntries F))) =
          if multiplicity q (P f) = j + 1 ∧ ¬ p ∣ multiplicity q (P f) then 1 else 0 := by
      simpa only [hchar] using (hmult q hq).2 j
    have hp := CharP.char_is_prime K p
    rw [decomposeFuel]
    change Correct (o := o) (P f) (combine F p r.factors
      (if equalEntries E r.residual (oneEntries F) then unitFactors F
        else decomposeFuel F o s p fuel (rootEntries F o s p r.residual)))
    split
    · rename_i he
      have hc1 := (equal_one_iff hcv).mp he
      apply combine_correct hp.pos hz hzcount (unit_correct (f := 1) rfl)
      intro q hq
      rw [← hc q hq, hc1, multiplicity_one_right, mul_zero]
    · rename_i he
      have hc1 : P r.residual ≠ 1 := fun h => he ((equal_one_iff hcv).mpr h)
      obtain ⟨hdiv, hdvd⟩ := residual_data hm hcm hc
      let t := rootEntries F o s p r.residual
      obtain ⟨htv, htm, hpow⟩ := recover_root s r.residual hcv hcm hdvd
      change P t ^ p = P r.residual at hpow
      have hle := natDegree_le_of_dvd hdiv hm.ne_zero
      rw [← hpow, natDegree_pow] at hle
      have ht0 : P t ≠ 1 := fun h => hc1 (by rw [← hpow, h, one_pow])
      have htpos := Nat.pos_of_ne_zero (fun hh => ht0 (htm.natDegree_eq_zero.mp hh))
      have hlt : (P t).natDegree < (P f).natDegree := by
        calc
          (P t).natDegree = 1 * (P t).natDegree := (one_mul _).symm
          _ < p * (P t).natDegree := Nat.mul_lt_mul_of_pos_right hp.one_lt htpos
          _ ≤ (P f).natDegree := hle
      apply combine_correct hp.pos hz hzcount (ih t htv htm (by omega))
      intro q hq
      rw [← hc q hq, ← hpow]
      exact ((FiniteMultiplicity.of_not_isUnit hq.not_isUnit htm.ne_zero).multiplicity_pow
        (k := p) hq.prime).symm

omit [Finite K] in
private theorem factors_squarefree {f : Polynomial K} {r : Factors F}
    (h : Correct (o := o) f r) (j : ℕ) : Squarefree (P (r.factor j)) := by
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (h.monic j).ne_zero).2
  intro q hq hd
  have hqf := FiniteMultiplicity.of_not_isUnit hq.not_isUnit (h.monic j).ne_zero
  have hle := hqf.le_multiplicity_of_pow_dvd (k := 2) (by simpa only [pow_two] using hd)
  rw [h.counts q hq] at hle
  split at hle <;> omega

omit [Finite K] in
private theorem factors_coprime {f : Polynomial K} {r : Factors F}
    (h : Correct (o := o) f r) {i j : ℕ} (hne : i ≠ j) :
    IsCoprime (P (r.factor i)) (P (r.factor j)) := by
  apply isRelPrime_iff_isCoprime.mp
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (h.monic i).ne_zero).2
  intro q hi hj hq
  have hm (k : ℕ) (hd : q ∣ P (r.factor k)) : multiplicity q f = k + 1 := by
    have hpos := (dvd_iff_multiplicity_pos
      (FiniteMultiplicity.of_prime_left hq (h.monic k).ne_zero)).mpr hd
    rw [h.counts q hq.irreducible] at hpos
    split at hpos
    · assumption
    · omega
  exact hne (Nat.add_right_cancel ((hm i hi).symm.trans (hm j hj)))

omit [Finite K] in
private theorem product_multiplicity {g : ℕ → Polynomial K} (hg : ∀ j, (g j).Monic)
    {q : Polynomial K} (hq : Prime q) (s : Finset ℕ) :
    multiplicity q (∏ j ∈ s, g j ^ (j + 1)) =
      ∑ j ∈ s, (j + 1) * multiplicity q (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hp := monic_prod_of_monic t (fun k => g k ^ (k + 1)) (fun k _ => (hg k).pow _)
    rw [multiplicity_mul hq (FiniteMultiplicity.of_prime_left hq
      (mul_ne_zero ((hg j).pow _).ne_zero hp.ne_zero)), ih,
      (FiniteMultiplicity.of_prime_left hq (hg j).ne_zero).multiplicity_pow hq]

omit [Finite K] in
private theorem reconstruct {f : Polynomial K} {r : Factors F} (hf : f.Monic)
    (h : Correct (o := o) f r) :
    f = ∏ j ∈ Finset.range r.bound, P (r.factor j) ^ (j + 1) := by
  apply monic_eq_of_multiplicity hf
    (monic_prod_of_monic _ _ (fun j _ => (h.monic j).pow _))
  intro q hq
  rw [product_multiplicity h.monic hq.prime]
  simp only [h.counts q hq]
  let m := multiplicity q f
  change m = ∑ j ∈ Finset.range r.bound, (j + 1) * (if m = j + 1 then 1 else 0)
  by_cases hm : m = 0
  · simp [hm]
  · have hidx : m - 1 + 1 = m := by omega
    have hmem : m - 1 ∈ Finset.range r.bound := by
      rw [Finset.mem_range]
      by_contra hn
      have hc := h.counts q hq (m - 1)
      change multiplicity q (P (r.factor (m - 1))) =
        (if m = m - 1 + 1 then 1 else 0) at hc
      simp [h.tailOne _ (Nat.le_of_not_gt hn), hidx] at hc
    symm
    calc
      _ = (m - 1 + 1) * (if m = m - 1 + 1 then 1 else 0) := by
        apply Finset.sum_eq_single (m - 1)
        · intro j _ hj
          have he : m ≠ j + 1 := by omega
          simp [he]
        · exact fun hnot => (hnot hmem).elim
      _ = m := by simp [hidx]

theorem decomposeExact : Specs.GEO02.SquareFree.decomposeExact.{u} := by
  intro K _ _ F o s p _ f hf hm
  have hb : (denote (F := F) f).natDegree < natDegree (storage f) + 1 := by
    rw [(Arithmetic.univariateDegreeExact F.toEffectiveRing o (storage f) hf).1]
    exact Nat.lt_succ_self _
  have h : Correct (o := o) (denote (F := F) f) (Specs.GEO02.SquareFree.decompose F o s p f) :=
    fuel_correct s _ f hf hm hb
  exact ⟨fun j => ⟨h.valid j, h.monic j, factors_squarefree h j⟩,
    fun _ _ => factors_coprime h, h.tailOne, reconstruct hm h⟩

end JointGeometry.GEO02.SquareFree

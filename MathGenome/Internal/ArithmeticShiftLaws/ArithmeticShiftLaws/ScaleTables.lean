import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTables
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
open ArithmeticShiftLaws.ResidueSpecs ArithmeticShiftLaws.ResidueQuotientSpec

namespace ArithmeticShiftLaws.ScaleTables

open CoreSpec RetainedModuleSpec ScaleTablesSpec
open private primeSquareWeight_summable weight_tail_vanishes prime_pow_measure_le
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalLabels
open private valuation_stable
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

noncomputable section
open scoped Classical

abbrev residueRemoved := @ScaleTablesSpec.residueRemoved
abbrev residuePrimePart := ScaleTablesSpec.residuePrimePart
abbrev scaleRatio := @ScaleTablesSpec.scaleRatio
abbrev tailWeight := @ScaleTablesSpec.tailWeight

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

private theorem residueNatDvd (d : ℕ) [NeZero d] (n : ℕ) :
    dividesValue d (n : profiniteIntValue) ↔ d ∣ n := by
  change residueValue d (n : profiniteIntValue) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem leValuationDivides {p : Nat.Primes} {k : ℕ} {z : profiniteIntValue}
    (hk : k ≤ valuationValue p z) : dividesValue (p.val ^ k) z := by
  apply (leExtendedValuationIffDivides p z k).mp
  by_cases hz : z p = 0
  · rw [(valuationsAtZero p z hz).1]
    exact le_top
  · rw [extendedValuationOfNonzero p z hz]
    exact_mod_cast hk

private theorem haarDivides (d : ℕ) [NeZero d] :
    haarValue {z | dividesValue d z} = (d : ℝ≥0∞)⁻¹ := by
  simpa [dividesValue] using ResidueQuotient.affineClassMass d 0

private theorem tailBoundOf {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → profiniteIntValue)
    (hμ : ∀ (p : Nat.Primes) (k : ℕ),
      μ {n | dividesValue (p.val ^ k) (f n)} ≤ ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹))
    (hG : IsMultiplicative G) (y : ℕ) :
    μ (f ⁻¹' tailEvent D G y) ≤ tailWeight D G y := by
  let E (j : Retained D G) (p : ℕ) : Set S :=
    if h : y < p ∧ p.Prime ∧ D.character j.val (G p) = 0 then
      {n | @dividesValue p ⟨h.2.1.ne_zero⟩ (f n)} else ∅
  let F (p : ℕ) : Set S :=
    if h : y < p ∧ p.Prime then
      {n | @dividesValue (p ^ 2) ⟨pow_ne_zero _ h.2.ne_zero⟩ (f n)} else ∅
  have hsplit := RetainedModule.split W D G hG
  have hsub : f ⁻¹' tailEvent D G y ⊆ (⋃ j, ⋃ p, E j p) ∪ ⋃ p, F p := by
    rintro n ⟨p, hy, hp⟩
    let k := valuationValue p (f n)
    have hk : 0 < k := by
      by_contra! h
      have hk0 : valuationValue p (f n) = 0 := Nat.eq_zero_of_le_zero h
      exact hp (by simp [removedFactor, hk0, hsplit.2.1.1])
    by_cases h : k = 1
    · left
      have hex : ∃ j : Retained D G, removedFactor D G (f n) p j ≠ 1 := by
        by_contra! h
        exact hp (funext h)
      obtain ⟨j, hj⟩ := hex
      have hz : D.character j.val (G p.val) = 0 := by
        by_contra hz
        apply hj
        change R D G (p.val ^ k) j = 1
        rw [h]
        have hl := (primePowerProduct_spec ∅ (LocalLabelsSpec.removedLabel
          (D.factor j.val).scalar (D.project j.val ∘ G))).2 p.val 1 p.property
          (by simp) (by decide : 0 < (1 : ℕ))
        have hv : LocalLabelsSpec.removedLabel (D.factor j.val).scalar
            (D.project j.val ∘ G) p.val 1 = 1 := by
          have hne : (D.factor j.val).scalar (D.project j.val (G p.val)) ≠ 0 := hz
          simp [LocalLabelsSpec.removedLabel, hne]
        exact hl.trans hv
      have hd : dividesValue p.val (f n) := by
        simpa only [pow_one] using leValuationDivides (p := p) (k := 1) (by omega)
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨p.val, by
        simpa [E, hy, p.property, hz] using hd⟩⟩
    · right
      exact mem_iUnion.mpr ⟨p.val, by
        simpa [F, hy, p.property] using leValuationDivides (p := p) (k := 2) (by omega)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro j _
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hy : y < p
    · by_cases hp : p.Prime ∧ D.character j.val (G p) = 0
      · simpa [E, hy, hp.1, hp.2, LocalLabelsSpec.zeroPrimeWeight] using hμ ⟨p, hp.1⟩ 1
      · simp [E, hy, hp, LocalLabelsSpec.zeroPrimeWeight]
    · simp [E, hy]
  · refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hy : y < p
    · by_cases hp : p.Prime
      · simpa [F, hy, hp, LocalLabelsSpec.primeSquareWeight] using hμ ⟨p, hp⟩ 2
      · simp [F, hy, hp, LocalLabelsSpec.primeSquareWeight]
    · simp [F, hy]

private theorem haarPowBound (p : Nat.Primes) (k : ℕ) :
    haarValue {z | dividesValue (p.val ^ k) z} =
      ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [haarDivides, ENNReal.ofReal_inv_of_pos (pow_pos hp _), ENNReal.ofReal_pow hp.le,
    ENNReal.ofReal_natCast, Nat.cast_pow]

private theorem prefixPowBound (N : ℕ) (hN : 0 < N) (p : Nat.Primes) (k : ℕ) :
    (uniformPrefix N hN : Measure ℕ) {n | dividesValue (p.val ^ k) (n : profiniteIntValue)} ≤
      ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹) := by
  simpa only [residueNatDvd] using prime_pow_measure_le N hN p.val k p.property

theorem tailBound : tailBoundStatement := by
  intro A _ _ W D G hG y
  refine ⟨tailBoundOf D G haarValue id (fun p k => (haarPowBound p k).le) hG y, ?_⟩
  intro N hN
  exact tailBoundOf D G (uniformPrefix N hN : Measure ℕ) (fun n : ℕ => (n : profiniteIntValue)) (prefixPowBound N hN) hG y

private theorem tailWeightTendsto : Tendsto (tailWeight D G) atTop (𝓝 0) := by
  change Tendsto (ScaleTablesSpec.tailWeight D G) atTop (𝓝 0)
  unfold ScaleTablesSpec.tailWeight
  simpa using (tendsto_finsetSum Finset.univ (fun (j : Retained D G) _ =>
    weight_tail_vanishes j.property)).add (weight_tail_vanishes primeSquareWeight_summable)

private def primesThrough (y : ℕ) : Finset Nat.Primes :=
  ((Finset.range (y + 1)).filter Nat.Prime).subtype Nat.Prime

private theorem mem_primesThrough (p : Nat.Primes) (y : ℕ) :
    p ∈ primesThrough y ↔ p.val ≤ y := by
  have he : (⟨p.val, p.property⟩ : Subtype Nat.Prime) ∈
      ((Finset.range (y + 1)).filter Nat.Prime).subtype Nat.Prime ↔ p.val ≤ y := by
    rw [Finset.mem_subtype]
    simp [p.property]
  exact he

private theorem removedSupport (z : profiniteIntValue) {y : ℕ}
    (hz : z ∉ tailEvent D G y) : Function.mulSupport (removedFactor D G z) ⊆ primesThrough y := by
  intro p hp
  exact (mem_primesThrough p y).mpr (le_of_not_gt fun hy => hz ⟨p, hy, hp⟩)

theorem finiteSupport : finiteSupportStatement := by
  intro A _ _ W D G hG
  apply ae_iff.mpr
  have hzero : haarValue {z | ¬ (Function.mulSupport (removedFactor D G z)).Finite} ≤ 0 := by
    apply ge_of_tendsto (tailWeightTendsto D G)
    exact Eventually.of_forall fun y => (measure_mono (fun z hz => by
      by_contra h
      exact hz ((primesThrough y).finite_toSet.subset (removedSupport D G z h)))).trans
        (tailBound D G hG y).1
  exact le_antisymm hzero bot_le

private theorem multiplicativeProd {M : Type*} [CommMonoid M] (f : ℕ → M)
    (hf : IsMultiplicative f) {n : ℕ} (hn : 0 < n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  simpa [PrimePartsSpec.primePowerProduct, CoreSpec.primeExponent] using
    primePowerProduct_unique ∅ (fun p k => f (p ^ k)) f hf.1
      (fun m n hm hn _ _ hc => hf.2 m n hm hn hc) (fun _ _ _ _ _ => rfl)
      n hn (by simp [CoreSpec.Avoids])

theorem removedNat : removedNatStatement := by
  intro A _ _ W D G hG n hn
  have hr := (RetainedModule.split W D G hG).2.1
  let P : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime
  have hs : Function.mulSupport (removedFactor D G (n : profiniteIntValue)) ⊆ (P : Set Nat.Primes) := by
    intro p hp
    change (p : Subtype Nat.Prime) ∈ n.primeFactors.subtype Nat.Prime
    apply Finset.mem_subtype.mpr
    by_contra h
    have hz : n.factorization p.val = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ h)
    apply hp
    simp [removedFactor, ComplexShiftLimits.ResidueSampling.valuationNatCast p n, hz, hr.1]
  unfold ScaleTablesSpec.residueRemoved
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, multiplicativeProd _ hr hn]
  calc
    (∏ p ∈ P, removedFactor D G (n : profiniteIntValue) p) =
        ∏ p ∈ P, R D G (p.val ^ n.factorization p.val) := by
      apply Finset.prod_congr rfl
      intro p _
      have he := ComplexShiftLimits.ResidueSampling.valuationNatCast p n
      exact congrArg (fun k => R D G (p.val ^ k)) he
    _ = _ := Finset.prod_subtype_of_mem (s := n.primeFactors) (p := Nat.Prime)
      (fun p : ℕ => R D G (p ^ n.factorization p)) fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem primePartNat : primePartNatStatement := by
  intro Q n
  change (∏ p ∈ Q, p.val ^ valuationValue p (n : profiniteIntValue)) =
    ∏ p ∈ Q.image (fun p : Nat.Primes => p.val), p ^ n.factorization p
  rw [Finset.prod_image (s := Q) (g := fun p : Nat.Primes => p.val)
    (fun a _ b _ hab => Subtype.ext hab)]
  exact Finset.prod_congr rfl fun p _ =>
    congrArg (p.val ^ ·) (ComplexShiftLimits.ResidueSampling.valuationNatCast p n)

private theorem unitValue_coe (a : B D G) (ha : IsUnit a) :
    ((unitValue D G a : (B D G)ˣ) : B D G) = a := by
  simp [unitValue, ha]

private theorem unitValue_multiplicative (hG : IsMultiplicative G) :
    IsMultiplicative (fun n => unitValue D G (H D G n)) := by
  have hs := RetainedModule.split W D G hG
  refine ⟨?_, ?_⟩
  · apply Units.ext
    rw [unitValue_coe D G _ (hs.2.2.1 1), hs.1.1]
    rfl
  · intro a b ha hb hab
    apply Units.ext
    simp only [Units.val_mul, unitValue_coe D G _ (hs.2.2.1 _)]
    exact hs.1.2 a b ha hb hab

private theorem factorizationRescaleOff {c d n p : ℕ} (hc : c ≠ 0) (hn : n ≠ 0)
    (hd : d ∣ n) (hp : p ∉ (c * d).primeFactors) :
    (c * (n / d)).factorization p = n.factorization p := by
  have hdn : d ≠ 0 := fun h => hn (Nat.zero_dvd.mp (h ▸ hd))
  have hq : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    (Nat.pos_of_ne_zero hdn))
  have hz : (c * d).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
  simp only [Nat.factorization_mul hc hdn, Finsupp.add_apply] at hz
  simp only [Nat.factorization_mul hc hq, Nat.factorization_div hd, Finsupp.add_apply,
    Finsupp.tsub_apply]
  omega

theorem ratioNat : ratioNatStatement := by
  intro A _ _ W D G hG c d n hd hc hn h
  dsimp only
  let m := c * (n / d)
  have hm : 0 < m := Nat.mul_pos hc
    (Nat.div_pos (Nat.le_of_dvd hn h) (Nat.pos_of_ne_zero (NeZero.ne d)))
  let K := (c * d).primeFactors
  let S := K ∪ m.primeFactors ∪ n.primeFactors
  let U := fun n => unitValue D G (H D G n)
  have prodU (a : ℕ) (ha : 0 < a) (haS : a.primeFactors ⊆ S) :
      U a = ∏ p ∈ S, U (p ^ a.factorization p) := by
    rw [multiplicativeProd U (unitValue_multiplicative D G hG) ha]
    refine prod_subset haS fun p _ hp => ?_
    have hz : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
    rw [hz, pow_zero]
    exact (unitValue_multiplicative D G hG).1
  change scaleRatio D G c d _ = U m / U n
  rw [prodU m hm (subset_union_right.trans subset_union_left),
    prodU n hn subset_union_right, ← Finset.prod_div_distrib]
  have hres := ResidueQuotient.rescaleNat c d n h
  change (∏ p ∈ K.attach, U (p.val ^ valuationValue
      ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      (rescale c d ⟨(n : profiniteIntValue), (residueNatDvd d n).mpr h⟩)) /
    U (p.val ^ valuationValue ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      (n : profiniteIntValue))) = _
  rw [hres]
  calc
    _ = ∏ p ∈ K.attach, U (p.val ^ m.factorization p.val) / U (p.val ^ n.factorization p.val) := by
      apply Finset.prod_congr rfl
      intro p _
      let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      change U (p.val ^ valuationValue q (m : profiniteIntValue)) /
        U (p.val ^ valuationValue q (n : profiniteIntValue)) = _
      have hm' : valuationValue q (m : profiniteIntValue) = m.factorization p.val :=
        ComplexShiftLimits.ResidueSampling.valuationNatCast q m
      have hn' : valuationValue q (n : profiniteIntValue) = n.factorization p.val :=
        ComplexShiftLimits.ResidueSampling.valuationNatCast q n
      rw [hm', hn']
    _ = ∏ p ∈ K, U (p ^ m.factorization p) / U (p ^ n.factorization p) := Finset.prod_attach K (fun p : ℕ => U (p ^ m.factorization p) / U (p ^ n.factorization p))
    _ = _ := ?_
  refine prod_subset (subset_union_left.trans subset_union_left) fun p _ hp => ?_
  simp [m, factorizationRescaleOff hc.ne' hn.ne' h hp]

private theorem prefixMeasure (N : ℕ) (hN : 0 < N) (E : Set ℕ) :
    (uniformPrefix N hN : Measure ℕ) E =
      (((Finset.Icc 1 N).filter (· ∈ E)).card : ℝ≥0∞) / N := by
  let s := Finset.Icc 1 N
  let t := s.filter (· ∈ E)
  change ProbabilityTheory.uniformOn (Set.Icc 1 N) E = (t.card : ℝ≥0∞) / N
  have hst : Set.Icc 1 N ∩ E = (t : Set ℕ) := by ext n; simp [t, s]
  rw [← ProbabilityTheory.uniformOn_inter_self (Set.finite_Icc _ _), hst,
    ← Finset.coe_Icc, ProbabilityTheory.uniformOn_apply_finset]
  have hsub : s ∩ t = t := Finset.inter_eq_right.mpr (filter_subset _ _)
  change ((s ∩ t).card : ℝ≥0∞) / (s.card : ℝ≥0∞) = _
  simp [hsub, s, Nat.card_Icc]

private theorem prefixInjection {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (E F : Set ℕ) (f : ℕ → ℕ)
    (hmap : MapsTo f (Set.Icc 1 N ∩ E) (Set.Icc 1 (L * N) ∩ F))
    (hinj : InjOn f (Set.Icc 1 N ∩ E)) :
    (uniformPrefix N hN : Measure ℕ) E ≤
      (L : ℝ≥0∞) * (uniformPrefix (L * N) (Nat.mul_pos hL hN) : Measure ℕ) F := by
  have hcard := Finset.card_le_card_of_injOn
    (s := (Finset.Icc 1 N).filter (· ∈ E)) (t := (Finset.Icc 1 (L * N)).filter (· ∈ F)) f
    (fun x hx => by simpa using hmap (show x ∈ Set.Icc 1 N ∩ E by simpa using hx))
    (fun x hx y hy => hinj (by simpa using hx) (by simpa using hy))
  rw [prefixMeasure, prefixMeasure]
  let a := ((Finset.Icc 1 N).filter (· ∈ E)).card
  let b := ((Finset.Icc 1 (L * N)).filter (· ∈ F)).card
  change (a : ℝ≥0∞) / N ≤ L * ((b : ℝ≥0∞) / (L * N : ℕ))
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL.ne'
  have hLtop : (L : ℝ≥0∞) ≠ ∞ := by simp
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hL0) (Or.inl hLtop),
    show (L : ℝ≥0∞) * ((b : ℝ≥0∞) * ((L : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹)) =
      (b : ℝ≥0∞) * ((L : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹) * (N : ℝ≥0∞)⁻¹ by ac_rfl,
    ENNReal.mul_inv_cancel hL0 hLtop, mul_one]
  exact mul_le_mul_left (by exact_mod_cast hcard) _

private theorem shiftMap {N n : ℕ} (hn : n ∈ Set.Icc 1 N) {h : ℤ}
    (hh : 0 < (n : ℤ) + h) :
    ((n : ℤ) + h).toNat ∈ Set.Icc 1 ((h.natAbs + 1) * N) := by
  have hn1 : 1 ≤ n := hn.1
  have hnN : n ≤ N := hn.2
  have habs : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
  refine ⟨by omega, ?_⟩
  rw [Nat.add_mul, one_mul]
  have hle : h.natAbs ≤ h.natAbs * N := by
    simpa using Nat.mul_le_mul_left h.natAbs (show 1 ≤ N by omega)
  omega

private theorem shiftInj (h : ℤ) :
    InjOn (fun n : ℕ => ((n : ℤ) + h).toNat) {n | 0 < (n : ℤ) + h} := by
  intro a ha b hb he
  change 0 < (a : ℤ) + h at ha
  change 0 < (b : ℤ) + h at hb
  change ((a : ℤ) + h).toNat = ((b : ℤ) + h).toNat at he
  omega

private theorem discardedBound {S : Type*} [CommRing S] (f : ℕ → S) (c d : ℕ+) (h : ℤ)
    (N : ℕ) (hN : 0 < N) :
    let L := c.val * (h.natAbs + 1)
    (uniformPrefix N hN : Measure ℕ) (discardedException f c.val d.val h) ≤
      (L : ℝ≥0∞) * (uniformPrefix (L * N) (by positivity) : Measure ℕ) {m | f m ≠ 0} := by
  dsimp only
  let g := fun n : ℕ => c.val * (((n : ℤ) + h).toNat / d.val)
  apply prefixInjection hN (by positivity) _ _ g
  · rintro n ⟨hn, hh, hd, hf⟩
    have hs := shiftMap hn hh
    have hpos := Nat.div_pos (Nat.le_of_dvd (show 0 < ((n : ℤ) + h).toNat by omega) hd) d.pos
    refine ⟨⟨Nat.mul_pos c.pos hpos, ?_⟩, hf⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans hs.2)
  · rintro a ⟨_, ha, hda, _⟩ b ⟨_, hb, hdb, _⟩ he
    apply shiftInj h ha hb
    change c.val * _ = c.val * _ at he
    have hq := Nat.eq_of_mul_eq_mul_left c.pos he
    simpa only [Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] using
      congrArg (· * d.val) hq

theorem discardedVanishes : discardedVanishesStatement := by
  intro A _ _ W D G hG j hj N hN c d C h
  let f := D.project j ∘ G
  have hf : IsMultiplicative f :=
    ⟨by simp [f, hG.1], fun a b ha hb hab => by simp [f, hG.2 a b ha hb hab]⟩
  let L := c.val * (h.natAbs + 1)
  have hL : 0 < L := by positivity
  let M := fun i => L * (C.val * N i)
  have hM : IsCutoffSequence M :=
    ⟨fun i => Nat.mul_pos hL (Nat.mul_pos C.pos (hN.1 i)),
     tendsto_atTop_mono (fun i => by
       dsimp [M]
       exact (Nat.le_mul_of_pos_left _ C.pos).trans (Nat.le_mul_of_pos_left _ hL)) hN.2⟩
  have hv := LocalLabels.vanishes (D.factor j).scalar D.exponent D.exponent_pos
    ((D.factor j).ideal_eq_ker ▸ D.ideal_pow_eq_bot j) f hf hj M hM
  have ht : Tendsto (fun i => (uniformPrefix (M i) (hM.1 i) : Measure ℕ) {m | f m ≠ 0})
      atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hv :
      Tendsto (fun i => 1 - (uniformPrefix (M i) (hM.1 i) : Measure ℕ).real {m | f m = 0})
        atTop (𝓝 (1 - 1)))
    simp only [sub_self, ENNReal.ofReal_zero] at ht
    refine ht.congr fun i => ?_
    rw [← probReal_compl_eq_one_sub (MeasurableSet.of_discrete : MeasurableSet {m | f m = 0}),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hlim := ENNReal.Tendsto.const_mul ht (a := (L : ℝ≥0∞)) (by simp)
  simp only [mul_zero] at hlim
  exact tendsto_const_nhds.squeeze hlim (fun _ => bot_le)
    (fun i => discardedBound f c d h (C.val * N i) (Nat.mul_pos C.pos (hN.1 i)))

open private natCast_apply_ne_zero from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient

private theorem rescaleValuationOff {c d : ℕ} [NeZero c] [NeZero d]
    (z : Divisible d) (p : Nat.Primes) (hp : p.val ∉ (c * d).primeFactors) :
    valuationValue p (rescale c d z) = valuationValue p z.val := by
  by_cases hz : z.val p = 0
  · have hmul := congrArg (fun x : profiniteIntValue => x p) (ResidueQuotient.divideMul d z)
    change (d : profiniteIntValue) p * divide d z p = z.val p at hmul
    have hq := (mul_eq_zero.mp (hmul.trans hz)).resolve_left (natCast_apply_ne_zero d p)
    have hr : rescale c d z p = 0 := by
      change (c : profiniteIntValue) p * divide d z p = 0
      rw [hq, mul_zero]
    exact ((valuationsAtZero p _ hr).2).trans ((valuationsAtZero p _ hz).2).symm
  · have he := ResidueQuotient.rescaleValuation c d z p hz
    have hf : (c * d).factorization p.val = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
    rw [Nat.factorization_mul (NeZero.ne c) (NeZero.ne d), Finsupp.add_apply] at hf
    omega

private def highValuations (P : Finset Nat.Primes) (k : ℕ) : Set profiniteIntValue :=
  ⋃ p : P, {z | dividesValue (p.val.val ^ k) z}

private theorem measurableTailEvent (y : ℕ) : MeasurableSet (tailEvent D G y) := by
  have he : tailEvent D G y = ⋃ p : Nat.Primes,
      (valuationValue p) ⁻¹' {k : ℕ | y < p.val ∧ R D G (p.val ^ k) ≠ 1} := by
    ext z
    simp [tailEvent, removedFactor]
  rw [he]
  exact MeasurableSet.iUnion fun p =>
    ComplexShiftLimits.measurableValuation p MeasurableSet.of_discrete

private theorem measurableHighValuations (P : Finset Nat.Primes) (k : ℕ) :
    MeasurableSet (highValuations P k) := by
  apply MeasurableSet.iUnion
  intro p
  exact (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber (p.val.val ^ k) 0).1.measurableSet

private def highWeight (P : Finset Nat.Primes) (k : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ P, ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹)

private theorem highBound {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → profiniteIntValue) (P : Finset Nat.Primes) (k : ℕ)
    (hμ : ∀ p : Nat.Primes, μ {n | dividesValue (p.val ^ k) (f n)} ≤
      ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹)) :
    μ (f ⁻¹' highValuations P k) ≤ highWeight P k := by
  rw [highValuations, preimage_iUnion]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype, highWeight]
  calc
    _ ≤ ∑ p : P, ENNReal.ofReal (((p.val.val : ℝ) ^ k)⁻¹) :=
      Finset.sum_le_sum fun p _ => hμ p.val
    _ = _ := Finset.sum_attach P (fun p : Nat.Primes => ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹))

private theorem highWeightTendsto (P : Finset Nat.Primes) :
    Tendsto (highWeight P) atTop (𝓝 0) := by
  unfold highWeight
  have h (p : Nat.Primes) :
      Tendsto (fun k : ℕ => ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹)) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (le_trans zero_le_one hp.le)) (inv_lt_one_of_one_lt₀ hp)
    simpa only [ENNReal.ofReal_zero, inv_pow] using ENNReal.tendsto_ofReal hv
  simpa using tendsto_finsetSum P (fun p _ => h p)

private theorem translateNat (h : ℤ) {n : ℕ} (hn : 0 < (n : ℤ) + h) :
    translateValue h (n : profiniteIntValue) = (((n : ℤ) + h).toNat : profiniteIntValue) := by
  unfold translateValue diagonalValue
  rw [← Int.cast_natCast, ← Int.cast_add, ← Int.cast_natCast ((n : ℤ) + h).toNat,
    Int.toNat_of_nonneg hn.le]

private theorem shiftBadBound (h : ℤ) (bad : Set profiniteIntValue) (N : ℕ) (hN : 0 < N) :
    let L := h.natAbs + 1
    (uniformPrefix N hN : Measure ℕ)
      {n | 0 < (n : ℤ) + h ∧ translateValue h (n : profiniteIntValue) ∈ bad} ≤
    (L : ℝ≥0∞) * (uniformPrefix (L * N) (by positivity) : Measure ℕ)
      ((fun n : ℕ => (n : profiniteIntValue)) ⁻¹' bad) := by
  dsimp only
  apply prefixInjection hN (Nat.succ_pos _) _ _ (fun n : ℕ => ((n : ℤ) + h).toNat)
  · rintro n ⟨hn, hh, hb⟩
    exact ⟨shiftMap hn hh, by rwa [translateNat h hh] at hb⟩
  · rintro a ⟨_, ha, _⟩ b ⟨_, hb, _⟩
    exact shiftInj h ha hb

private theorem rescaleRemovedProduct (c d : ℕ) [NeZero c] [NeZero d]
    (z : Divisible d) (y : ℕ) (hy : c * d ≤ y) (hz : z.val ∉ tailEvent D G y) :
    residueRemoved D G (rescale c d z) =
      ∏ p ∈ primesThrough y, removedFactor D G (rescale c d z) p := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  apply (mem_primesThrough p y).mpr
  by_contra! hall
  have hcd : p.val ∉ (c * d).primeFactors :=
    fun hmem => (not_le_of_gt hall) ((Nat.le_of_mem_primeFactors hmem).trans hy)
  apply hz
  refine ⟨p, hall, ?_⟩
  have hv := rescaleValuationOff z p hcd
  change R D G (p.val ^ valuationValue p z.val) ≠ 1
  exact (congrArg (fun k => R D G (p.val ^ k)) hv ▸ hp)

private theorem sameTableValues (c d : ℕ) [NeZero c] [NeZero d]
    (Q : Finset Nat.Primes) (y k m : ℕ) [NeZero m]
    (hy : c * d ≤ y) (hQ : Q ⊆ primesThrough y)
    (hm : ∀ p ∈ primesThrough y, p.val ^ k ∣ m)
    (a b : Divisible d)
    (ha : a.val ∉ tailEvent D G y ∪ highValuations (primesThrough y) k)
    (hb : b.val ∉ tailEvent D G y ∪ highValuations (primesThrough y) k)
    (he : residueValue m a.val = residueValue m b.val) :
    (scaleRatio D G c d a, residuePrimePart Q (rescale c d a), residueRemoved D G (rescale c d a)) =
      (scaleRatio D G c d b, residuePrimePart Q (rescale c d b), residueRemoved D G (rescale c d b)) := by
  have hv (p : Nat.Primes) (hp : p ∈ primesThrough y) :
      valuationValue p a.val = valuationValue p b.val ∧
        valuationValue p (rescale c d a) = valuationValue p (rescale c d b) := by
    have hnot (z : Divisible d)
        (hz : z.val ∉ tailEvent D G y ∪ highValuations (primesThrough y) k) :
        ¬ (k : WithTop ℤ) ≤ extendedValuationValue p z.val := by
      intro h
      exact hz (Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩,
        (leExtendedValuationIffDivides p z.val k).mp h⟩))
    have hne (z : Divisible d)
        (hz : z.val ∉ tailEvent D G y ∪ highValuations (primesThrough y) k) :
        z.val p ≠ 0 := by
      intro h
      apply hnot z hz
      change (k : WithTop ℤ) ≤ extendedValuation p z.val
      rw [(valuationsAtZero p z.val h).1]
      exact le_top
    have hres : residueValue (p.val ^ k) b.val = residueValue (p.val ^ k) a.val := by
      rw [← residueCompatible _ _ (hm p hp) b.val, ← residueCompatible _ _ (hm p hp) a.val, he]
    have hval : valuationValue p a.val = valuationValue p b.val :=
      (valuation_stable (hnot a ha) hres).symm
    have hsa := ResidueQuotient.rescaleValuation c d a p (hne a ha)
    have hsb := ResidueQuotient.rescaleValuation c d b p (hne b hb)
    exact ⟨hval, by omega⟩
  have hratio : scaleRatio D G c d a = scaleRatio D G c d b := by
    unfold scaleRatio ScaleTablesSpec.scaleRatio
    apply Finset.prod_congr rfl
    intro p _
    let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
    have hq := hv q ((mem_primesThrough q y).mpr ((Nat.le_of_mem_primeFactors p.property).trans hy))
    change unitValue D G (H D G (q.val ^ valuationValue q (rescale c d a))) /
        unitValue D G (H D G (q.val ^ valuationValue q a.val)) = _
    rw [hq.1, hq.2]
  have hpart : residuePrimePart Q (rescale c d a) = residuePrimePart Q (rescale c d b) := by
    change (∏ p ∈ Q, p.val ^ valuationValue p (rescale c d a)) =
      ∏ p ∈ Q, p.val ^ valuationValue p (rescale c d b)
    exact Finset.prod_congr rfl fun p hp => congrArg (p.val ^ ·) (hv p (hQ hp)).2
  have hremoved : residueRemoved D G (rescale c d a) = residueRemoved D G (rescale c d b) := by
    rw [rescaleRemovedProduct D G c d a y hy (fun h => ha (Or.inl h)),
      rescaleRemovedProduct D G c d b y hy (fun h => hb (Or.inl h))]
    exact Finset.prod_congr rfl fun p hp => congrArg (fun k => R D G (p.val ^ k)) (hv p hp).2
  rw [hratio, hpart, hremoved]

theorem finiteTables : finiteTablesStatement := by
  intro A _ _ W D G hG c d hc hd Q h ε hε
  let L := h.natAbs + 1
  have hL : (L : ℝ≥0∞) ≠ ∞ := by simp
  have hL' : (1 : ℝ≥0∞) ≤ L := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le h.natAbs)
  have hy0 := ENNReal.Tendsto.const_mul (tailWeightTendsto D G) (a := (L : ℝ≥0∞))
    (Or.inr hL)
  simp only [mul_zero] at hy0
  obtain ⟨y, hyε⟩ := eventually_atTop.mp (hy0.eventually_lt_const hε)
  let y' := max y (max (c * d) (Q.sup fun p => p.val))
  have hycd : c * d ≤ y' := le_max_of_le_right (le_max_left _ _)
  have hQ : Q ⊆ primesThrough y' := by
    intro p hp
    exact (mem_primesThrough p y').mpr (le_max_of_le_right (le_max_of_le_right
      (Finset.le_sup (f := fun p : Nat.Primes => p.val) hp)))
  let P := primesThrough y'
  have hk0 := (tendsto_const_nhds (x := tailWeight D G y')).add (highWeightTendsto P)
  simp only [add_zero] at hk0
  have hk1 := ENNReal.Tendsto.const_mul hk0 (a := (L : ℝ≥0∞)) (Or.inr hL)
  obtain ⟨k, hk⟩ := (hk1.eventually_lt_const (hyε y' (le_max_left _ _))).exists
  let m := d * ∏ p ∈ P, p.val ^ k
  have hm : NeZero m := ⟨mul_ne_zero (NeZero.ne d)
    (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.property.ne_zero)⟩
  let := hm
  let bad := tailEvent D G y' ∪ highValuations P k
  let v (z : Divisible d) :=
    (scaleRatio D G c d z, residuePrimePart Q (rescale c d z), residueRemoved D G (rescale c d z))
  let table (r : ZMod m) :=
    if hr : ∃ z : Divisible d, z.val ∉ bad ∧ residueValue m z.val = r then v hr.choose else (1, 1, 1)
  have hbad : tableException D G c d Q m table ⊆ bad := by
    rintro z ⟨hz, hne⟩
    by_contra hzbad
    let a : Divisible d := ⟨z, hz⟩
    have he : ∃ b : Divisible d, b.val ∉ bad ∧ residueValue m b.val = residueValue m z :=
      ⟨a, hzbad, rfl⟩
    apply hne
    change table (residueValue m z) = v a
    rw [show table (residueValue m z) = v he.choose from dite_eq_left he]
    exact sameTableValues D G c d Q y' k m hycd hQ
      (fun p hp => (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val ^ k) hp).trans
        (dvd_mul_left _ _)) he.choose a he.choose_spec.1 hzbad he.choose_spec.2
  refine ⟨m, hm, table, bad, dvd_mul_right _ _,
    (measurableTailEvent D G y').union (measurableHighValuations P k), hbad, ?_, ?_⟩
  · have hbound := (measure_union_le (μ := haarValue) (tailEvent D G y') (highValuations P k)).trans
      (add_le_add (tailBound D G hG y').1
        (highBound haarValue id P k fun p => (haarPowBound p k).le))
    apply lt_of_le_of_lt hbound
    exact lt_of_le_of_lt (by simpa only [one_mul] using
      (mul_le_mul_left hL' (tailWeight D G y' + highWeight P k))) hk
  · intro N hN
    refine (shiftBadBound h _ N hN).trans_lt ?_
    have hbound (K : ℕ) (hK : 0 < K) :
        (uniformPrefix K hK : Measure ℕ) ((fun n : ℕ => (n : profiniteIntValue)) ⁻¹' bad) ≤
          tailWeight D G y' + highWeight P k := by
      rw [show bad = tailEvent D G y' ∪ highValuations P k from rfl, Set.preimage_union]
      exact (measure_union_le _ _).trans (add_le_add ((tailBound D G hG y').2 K hK)
        (highBound (uniformPrefix K hK : Measure ℕ) _ P k fun p => prefixPowBound K hK p k))
    exact lt_of_le_of_lt (mul_le_mul_right (hbound (L * N) (by positivity)) _) hk

end
end ArithmeticShiftLaws.ScaleTables

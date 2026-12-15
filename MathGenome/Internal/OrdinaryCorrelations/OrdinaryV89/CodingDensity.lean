import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace OrdinaryV89.CodingDensity

open CodingDrawsSpec CodingDensitySpec CodingWeightSpec

noncomputable section

abbrev productLaw : productLawType := CodingDensitySpec.productLaw
abbrev poolDivisors : poolDivisorsType := CodingDensitySpec.poolDivisors
abbrev cutoffFun : cutoffFunType := CodingDensitySpec.cutoffFun

open private logHeight_atTop logLogHeight_atTop walkLength_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private stepLaw_ae_mem_pool auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

private theorem prime_fiber_measurable (p : Nat.Primes) :
    MeasurableSet {z : ProfiniteInt | ProfiniteInt.Divides p.val z} :=
  (ProfiniteInt.isClopen_residue_fiber p.val 0).1.measurableSet

private theorem prime_dvd_iff_valuation (p : Nat.Primes) (z : ProfiniteInt) :
    ProfiniteInt.Divides p.val z ↔ (1 : WithTop ℤ) ≤ valuation p z := by
  have h := OrdinaryV89.ApPadic.valuationResidue p.val (z p) 1
  have hr := ProfiniteInt.residue_at_prime_power p 1 z
  have transport (q : ℕ) [NeZero q] (hq : q = p.val) :
      ProfiniteInt.Divides p.val z ↔ ProfiniteInt.Divides q z := by
    subst q
    rfl
  refine (transport (p.val ^ 1) (pow_one _)).trans ?_
  exact (iff_of_eq (congrArg (· = 0) hr)).trans h.symm

private theorem measurable_cutoff (H : ℕ) (C : ℝ) : Measurable (cutoffFun H C) := by
  classical
  let f (p : Nat.Primes) (z : ProfiniteInt) : ℕ :=
    if ProfiniteInt.Divides p.val z then 1 else 0
  have hf : ∀ p, Measurable (f p) := fun p =>
    Measurable.ite (prime_fiber_measurable p) measurable_const measurable_const
  have hcount : (fun z => (poolDivisors H C z).card) = fun z => ∑ p ∈ pool H C, f p z := by
    funext z
    simp [poolDivisors, CodingDensitySpec.poolDivisors, f]
  have hmeas : Measurable (fun z => (poolDivisors H C z).card) := by
    rw [hcount]
    exact Finset.measurable_sum _ fun p _ => hf p
  exact (measurable_of_countable (fun n : ℕ => if n ≤ walkLength H C then (1 : ℝ) else 0)).comp hmeas

theorem cutoff : cutoffStatement := by
  classical
  intro H C
  refine ⟨⟨cutoffFun H C, measurable_cutoff H C, fun z => ?_, fun z t ht => ?_⟩, rfl⟩
  · unfold cutoffFun CodingDensitySpec.cutoffFun
    split <;> simp
  · have he : poolDivisors H C z = poolDivisors H C t := by
      ext p
      simp only [poolDivisors, CodingDensitySpec.poolDivisors, Finset.mem_filter]
      exact and_congr_right fun hp => by
        rw [prime_dvd_iff_valuation, prime_dvd_iff_valuation, ht p (Finset.mem_union_left _ hp)]
    change (if (poolDivisors H C z).card ≤ walkLength H C then (1 : ℝ) else 0) =
      if (poolDivisors H C t).card ≤ walkLength H C then 1 else 0
    rw [he]

private def poolProducts (S : Finset Nat.Primes) (j : ℕ) : Finset ℕ :=
  Finset.univ.image fun f : Fin j → S => multiplier (fun i => (f i).val)

private theorem mem_poolProducts {S : Finset Nat.Primes} {j b : ℕ} :
    b ∈ poolProducts S j ↔ ∃ f : Fin j → S, multiplier (fun i => (f i).val) = b := by
  simp [poolProducts]

private theorem multiplier_pos {j : ℕ} (f : Fin j → Nat.Primes) : 0 < multiplier f :=
  Finset.prod_pos fun i _ => (f i).property.pos

private theorem poolProduct_pos {S : Finset Nat.Primes} {j b : ℕ}
    (hb : b ∈ poolProducts S j) : 0 < b := by
  obtain ⟨f, rfl⟩ := mem_poolProducts.mp hb
  exact multiplier_pos _

private theorem prime_dvd_multiplier {j : ℕ} (f : Fin j → Nat.Primes) (p : Nat.Primes) :
    p.val ∣ multiplier f ↔ ∃ i, p = f i := by
  rw [multiplier, p.property.prime.dvd_finsetProd_iff]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun i => (Nat.prime_dvd_prime_iff_eq p.property (f i).property).trans
    Subtype.ext_iff.symm

private theorem poolProduct_prime {S : Finset Nat.Primes} {j b : ℕ}
    (hb : b ∈ poolProducts S j) {p : Nat.Primes} (hp : p.val ∣ b) : p ∈ S := by
  obtain ⟨f, rfl⟩ := mem_poolProducts.mp hb
  obtain ⟨i, rfl⟩ := (prime_dvd_multiplier _ p).mp hp
  exact (f i).property

private theorem auxiliary_prime {H d : ℕ} (hd : d ∈ auxiliaryFactors H)
    {p : Nat.Primes} (hp : p.val ∣ d) : p ∈ auxiliaryPrimes H := by
  have h := (OrdinaryV89.CodingDraws.memAuxiliaryFactors H d).mp hd
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp
    (h.2.2 (Nat.mem_primeFactors.mpr ⟨p.property, hp, (auxiliaryFactor_pos hd).ne'⟩))
  exact (Subtype.ext he : q = p) ▸ hq

private theorem pool_aux_coprime {H : ℕ} {C : ℝ} {j b d : ℕ}
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hb : b ∈ poolProducts (pool H C) j) (hd : d ∈ auxiliaryFactors H) :
    b.Coprime d := by
  by_contra h
  obtain ⟨p, hp, hb', hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact Finset.disjoint_left.mp hdis
    (poolProduct_prime hb (p := ⟨p, hp⟩) hb') (auxiliary_prime hd hd')

private theorem components_unique {H : ℕ} {C : ℝ} {j b d b' d' : ℕ}
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hb : b ∈ poolProducts (pool H C) j) (hd : d ∈ auxiliaryFactors H)
    (hb' : b' ∈ poolProducts (pool H C) j) (hd' : d' ∈ auxiliaryFactors H)
    (he : b * d = b' * d') : b = b' ∧ d = d' := by
  have h₁ : b ∣ b' :=
    (pool_aux_coprime hdis hb hd').dvd_of_dvd_mul_right (he ▸ dvd_mul_right b d)
  have h₂ : b' ∣ b :=
    (pool_aux_coprime hdis hb' hd).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right b' d')
  have hbb := Nat.dvd_antisymm h₁ h₂
  subst b'
  exact ⟨rfl, mul_left_cancel₀ (poolProduct_pos hb).ne' he⟩

private theorem measure_on_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} {F : Finset α}
    (hF : ∀ᵐ x ∂μ, x ∈ F) (s : Set α) :
    (by classical exact μ s = ∑ x ∈ F.filter (· ∈ s), μ {x}) := by
  classical
  rw [MeasureTheory.sum_measure_singleton]
  have he : ((F.filter (· ∈ s) : Finset α) : Set α) = s ∩ (F : Set α) := by
    ext x
    simp [and_comm]
  rw [he, measure_inter_conull (ae_iff.mp hF)]

private theorem steps_ae_mem_pool {H : ℕ} {C : ℝ} {j : ℕ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty) :
    ∀ᵐ f ∂stepsLaw H C j, ∀ i, f i ∈ pool H C := by
  let : IsProbabilityMeasure (stepLaw H C) := OrdinaryV89.CodingDraws.stepLawProbability H C hb hp
  apply ae_all_iff.mpr
  intro i
  have h := measurePreserving_eval (fun _ : Fin j => stepLaw H C) i
  apply (ae_map_iff h.measurable.aemeasurable (pool H C).measurableSet).mp
  change ∀ᵐ y ∂Measure.map (Function.eval i) (Measure.pi fun _ : Fin j => stepLaw H C), _
  rw [h.map_eq]
  exact stepLaw_ae_mem_pool H C

private theorem multiplier_ae_mem_products {H : ℕ} {C : ℝ} {j : ℕ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty) :
    ∀ᵐ b ∂multiplierLaw H C j, b ∈ poolProducts (pool H C) j := by
  have hm : Measurable (multiplier (j := j)) := measurable_of_countable _
  change ∀ᵐ b ∂Measure.map multiplier (stepsLaw H C j), b ∈ poolProducts (pool H C) j
  apply (ae_map_iff hm.aemeasurable (poolProducts (pool H C) j).measurableSet).mpr
  filter_upwards [steps_ae_mem_pool (j := j) hb hp] with f hf
  exact mem_poolProducts.mpr ⟨fun i => ⟨f i, hf i⟩, rfl⟩

private theorem auxiliary_ae_mem_factors (H : ℕ) :
    ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
  classical
  rw [ae_iff, auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.smul_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro d hd
  simp [hd]

private def pairChoices (H : ℕ) (C : ℝ) : Finset (ℕ × ℕ) :=
  (poolProducts (pool H C) (walkLength H C)) ×ˢ auxiliaryFactors H

private theorem pair_ae_mem_choices {H : ℕ} {C : ℝ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hd : (auxiliaryFactors H).Nonempty) :
    ∀ᵐ x ∂(multiplierLaw H C (walkLength H C)).prod (auxiliaryLaw H), x ∈ pairChoices H C := by
  let : IsProbabilityMeasure (auxiliaryLaw H) :=
    OrdinaryV89.CodingDraws.auxiliaryLawProbability H hd
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (pairChoices H C).measurableSet).mpr
  filter_upwards [multiplier_ae_mem_products (j := walkLength H C) hb hp] with b hb
  filter_upwards [auxiliary_ae_mem_factors H] with d hd
  exact Finset.mem_product.mpr ⟨hb, hd⟩

private theorem product_atom {H : ℕ} {C : ℝ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hd : (auxiliaryFactors H).Nonempty)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) (a : ℕ) :
    productLaw H C {a} = 0 ∨
      ∃ b ∈ poolProducts (pool H C) (walkLength H C), ∃ d ∈ auxiliaryFactors H,
        b * d = a ∧ productLaw H C {a} =
          multiplierLaw H C (walkLength H C) {b} * auxiliaryLaw H {d} := by
  classical
  let F := (pairChoices H C).filter fun x => x.1 * x.2 = a
  have hf : Measurable (fun x : ℕ × ℕ => x.1 * x.2) := measurable_of_countable _
  have he : productLaw H C {a} =
      ∑ x ∈ F, ((multiplierLaw H C (walkLength H C)).prod (auxiliaryLaw H)) {x} := by
    unfold productLaw CodingDensitySpec.productLaw
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    simpa [F] using measure_on_finset (pair_ae_mem_choices hb hp hd)
      ((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {a})
  by_cases hF : F.Nonempty
  · obtain ⟨⟨b,d⟩, hx⟩ := hF
    have hx' : (b,d) ∈ pairChoices H C ∧ b * d = a := Finset.mem_filter.mp hx
    have hbd := Finset.mem_product.mp hx'.1
    have hs : F = {(b,d)} := by
      ext ⟨b',d'⟩
      constructor
      · intro hy
        have hy' : (b',d') ∈ pairChoices H C ∧ b' * d' = a := Finset.mem_filter.mp hy
        have hbd' := Finset.mem_product.mp hy'.1
        have ⟨he₁,he₂⟩ := components_unique hdis hbd'.1 hbd'.2 hbd.1 hbd.2
          (hy'.2.trans hx'.2.symm)
        exact Finset.mem_singleton.mpr (Prod.ext he₁ he₂)
      · intro h
        rw [Finset.mem_singleton.mp h]
        exact hx
    right
    refine ⟨b, hbd.1, d, hbd.2, hx'.2, ?_⟩
    let : IsProbabilityMeasure (auxiliaryLaw H) :=
      OrdinaryV89.CodingDraws.auxiliaryLawProbability H hd
    rw [he, hs, Finset.sum_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod]
  · left
    rw [he, Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]


private theorem support_factorization {H : ℕ} {C : ℝ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hd : (auxiliaryFactors H).Nonempty)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    {cell : Set ℝ} {π : DivisorLaw} (hπ : IsConditional H C cell π) {a : ℕ+}
    (ha : a ∈ π.mass.support) :
    ∃ b ∈ poolProducts (pool H C) (walkLength H C), ∃ d ∈ auxiliaryFactors H,
      b * d = (a : ℕ) := by
  have hn := Finsupp.mem_support_iff.mp ha
  rcases product_atom hb hp hd hdis a with h | ⟨b, hb', d, hd', he, _⟩
  · have hz : productLaw H C ({(a : ℕ)} ∩ logEvent cell) = 0 :=
      measure_mono_null inter_subset_left h
    exact (hn (by rw [hπ a, hz, ENNReal.toReal_zero, zero_div])).elim
  · exact ⟨b, hb', d, hd', he⟩

theorem conditionalLaw : conditionalLawStatement := by
  classical
  intro C D hD hCD
  filter_upwards [OrdinaryV89.CodingBins.validDraws C D hD hCD,
    OrdinaryV89.CodingBins.separatedPrimes C D hD hCD ∅,
    logHeight_atTop.eventually_gt_atTop 1] with H hvalid hsep hL
  intro cell hcell
  obtain ⟨hb, hp, hd, _, hm, haux, _⟩ := hvalid
  let := hm (walkLength H C)
  let : IsProbabilityMeasure (auxiliaryLaw H) := haux
  have hmeas : Measurable (fun x : ℕ × ℕ => x.1 * x.2) := measurable_of_countable _
  let : IsProbabilityMeasure (productLaw H C) :=
    ⟨by unfold productLaw CodingDensitySpec.productLaw; rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let μ := (productLaw H C).restrict (logEvent cell)
  let q := (productLaw H C (logEvent cell)).toReal
  have hq : 0 < q := lt_of_lt_of_le (by positivity : 0 < (logHeight H)⁻¹ ^ 2) hcell
  let f (a : ℕ+) := (μ {((a : ℕ))}).toReal / q
  let coeNat : ℕ+ ↪ ℕ := ⟨fun a => a.val, Subtype.val_injective⟩
  let F := (pairChoices H C).image fun x => x.1 * x.2
  have hnonzero {n : ℕ} (hn : μ {n} ≠ 0) : n ∈ F := by
    rcases product_atom hb hp hd hsep.1 n with h | ⟨b, hb', d, hd', he, _⟩
    · exfalso
      apply hn
      change (productLaw H C).restrict _ _ = 0
      rw [Measure.restrict_apply (measurableSet_singleton n)]
      exact measure_mono_null inter_subset_left h
    · exact Finset.mem_image.mpr ⟨(b,d), Finset.mem_product.mpr ⟨hb',hd'⟩, he⟩
  have hfin : (Function.support f).Finite := by
    apply (F.finite_toSet.preimage coeNat.injective.injOn).subset
    intro a ha
    apply hnonzero
    intro h
    change μ {(a : ℕ)} = 0 at h
    exact ha (by simp [f, h])
  let m : ℕ+ →₀ ℝ := Finsupp.ofSupportFinite f hfin
  have hmapply (a : ℕ+) : m a = f a := rfl
  have hμ : μ ((m.support.map coeNat : Finset ℕ) : Set ℕ)ᶜ = 0 := by
    rw [measure_null_iff_singleton (Set.to_countable _)]
    intro n hn
    by_contra h
    obtain ⟨⟨b,d⟩, hbd, rfl⟩ := Finset.mem_image.mp (hnonzero h)
    have hp' := Finset.mem_product.mp hbd
    have hp0 : 0 < b * d := Nat.mul_pos (poolProduct_pos hp'.1) (auxiliaryFactor_pos hp'.2)
    let a : ℕ+ := ⟨b*d, hp0⟩
    have hfa : f a ≠ 0 := div_ne_zero (ENNReal.toReal_ne_zero.mpr
      ⟨h, measure_ne_top _ _⟩) hq.ne'
    apply hn
    exact Finset.mem_map.mpr ⟨a, Finsupp.mem_support_iff.mpr hfa, rfl⟩
  have ht : ∑ a ∈ m.support, m a = 1 := by
    simp only [hmapply, f, ← Finset.sum_div]
    have hs := measure_on_finset (μ := μ) (ae_iff.mpr hμ) Set.univ
    simp only [Set.mem_univ, Finset.filter_true] at hs
    have hr := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_map] at hr
    change (μ univ).toReal = ∑ a ∈ m.support, (μ {(a : ℕ)}).toReal at hr
    rw [← hr, Measure.restrict_apply_univ, div_self hq.ne']
  let π : DivisorLaw := ⟨m, fun a => div_nonneg ENNReal.toReal_nonneg hq.le, ht⟩
  have hc : IsConditional H C cell π := by
    intro a
    change (μ {(a : ℕ)}).toReal / q = _
    rw [Measure.restrict_apply (measurableSet_singleton _)]
  refine ⟨π, hc, ?_⟩
  intro a ha p hdvd
  obtain ⟨b, hb', d, hd', he⟩ := support_factorization hb hp hd hsep.1 hc ha
  rw [← he, p.property.dvd_mul] at hdvd
  exact hdvd.elim (fun h => Finset.mem_union_left _ (poolProduct_prime hb' h))
    (fun h => Finset.mem_union_right _ (auxiliary_prime hd' h))


private theorem bin_unique {i j : ℕ} {p : Nat.Primes}
    (hi : p ∈ binPrimes i) (hj : p ∈ binPrimes j) : i = j := by
  have hi' := (OrdinaryV89.CodingDraws.memBinPrimes i p).mp hi
  have hj' := (OrdinaryV89.CodingDraws.memBinPrimes j p).mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (not_lt_of_ge (hi'.2.trans (Nat.pow_le_pow_right (by decide) h)) hj'.1).elim
  · exact h
  · exact (not_lt_of_ge (hj'.2.trans (Nat.pow_le_pow_right (by decide) h)) hi'.1).elim

private theorem step_atom_bound {H : ℕ} {C K : ℝ}
    (hdraw : ∀ i ∈ bins H C, ∀ p ∈ binPrimes i,
      (p.val : ℝ) / ((binCount H C : ℝ) * (binSize i : ℝ)) ≤ K)
    (p : (pool H C)) :
    (p.val.val : ℝ) * (stepLaw H C {p.val}).toReal ≤ K := by
  classical
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp p.property
  unfold stepLaw
  rw [Measure.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by
    rw [Measure.smul_apply, primeLawInBin,
      Measure.uniformOfFinset_apply_singleton_of_notMem (fun h => hji (bin_unique h hp)), smul_zero])]
  rw [Measure.smul_apply, primeLawInBin, Measure.uniformOfFinset_apply_singleton_of_mem hp]
  simpa [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_inv, binSize, mul_comm] using
    hdraw i hi p.val hp

private theorem tuple_fiber_card (S : Finset Nat.Primes) (j b : ℕ) :
    (Finset.univ.filter fun f : Fin j → S => multiplier (fun i => (f i).val) = b).card ≤
      j.factorial := by
  classical
  let F := Finset.univ.filter fun f : Fin j → S => multiplier (fun i => (f i).val) = b
  by_cases h : F.Nonempty
  · obtain ⟨f₀, hf₀⟩ := h
    let L := b.primeFactorsList
    let asList (f : Fin j → S) := List.ofFn fun i => (f i).val.val
    have hp (f : Fin j → S) (hf : f ∈ F) : List.Perm (asList f) L := by
      apply Nat.primeFactorsList_unique
      · simpa only [asList, List.prod_ofFn, multiplier] using (Finset.mem_filter.mp hf).2
      · simp only [asList, List.mem_ofFn]
        rintro p ⟨i, rfl⟩
        exact (f i).val.property
    have hlen : L.length = j := (hp f₀ hf₀).length_eq.symm.trans (List.length_ofFn)
    calc
      F.card ≤ L.permutations.toFinset.card :=
        Finset.card_le_card_of_injOn asList
          (fun f hf => List.mem_toFinset.mpr (List.mem_permutations.mpr (hp f hf)))
          (fun f _ g _ he => funext fun i =>
            Subtype.ext (Subtype.ext (congrFun (List.ofFn_injective he) i)))
      _ ≤ L.permutations.length := List.toFinset_card_le _
      _ = j.factorial := by rw [List.length_permutations, hlen]
  · change F.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

private theorem multiplier_atom_bound {H : ℕ} {C K : ℝ} (hK : 0 < K)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hdraw : ∀ i ∈ bins H C, ∀ p ∈ binPrimes i,
      (p.val : ℝ) / ((binCount H C : ℝ) * (binSize i : ℝ)) ≤ K) (j b : ℕ) :
    (b : ℝ) * (multiplierLaw H C j {b}).toReal ≤ (j.factorial : ℝ) * K ^ j := by
  classical
  let S := pool H C
  let F := Finset.univ.filter fun f : Fin j → S => multiplier (fun i => (f i).val) = b
  let e : (Fin j → S) ↪ (Fin j → Nat.Primes) :=
    ⟨fun f i => (f i).val, fun f g h => funext fun i => Subtype.ext (congrFun h i)⟩
  let T := Finset.univ.map e
  have he : ∀ᵐ f ∂stepsLaw H C j, f ∈ T := by
    filter_upwards [steps_ae_mem_pool (j := j) hb hp] with f hf
    exact Finset.mem_map.mpr ⟨fun i => ⟨f i, hf i⟩, Finset.mem_univ _, rfl⟩
  have ht : T.filter (fun f => f ∈ multiplier ⁻¹' {b}) = F.map e := by
    ext f
    simp only [T, F, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨g,rfl⟩, hg⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨g,rfl⟩, hg⟩
  let : IsProbabilityMeasure (stepLaw H C) := OrdinaryV89.CodingDraws.stepLawProbability H C hb hp
  let : IsProbabilityMeasure (stepsLaw H C j) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin j => stepLaw H C))
  have hm : Measurable (multiplier (j := j)) := measurable_of_countable _
  unfold multiplierLaw
  rw [Measure.map_apply hm (measurableSet_singleton _), measure_on_finset he, ht,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_map, Finset.mul_sum]
  calc
    ∑ f ∈ F, (b : ℝ) * (stepsLaw H C j {e f}).toReal ≤ ∑ _ ∈ F, K ^ j := by
      apply Finset.sum_le_sum
      intro f hf
      have hbf : multiplier (fun i => (f i).val) = b := (Finset.mem_filter.mp hf).2
      change (b : ℝ) * (Measure.pi (fun _ : Fin j => stepLaw H C) {e f}).toReal ≤ _
      rw [Measure.pi_singleton, ENNReal.toReal_prod, ← hbf]
      simp only [multiplier, Nat.cast_prod, ← Finset.prod_mul_distrib]
      calc
        _ ≤ ∏ _ : Fin j, K := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
          (fun i _ => step_atom_bound hdraw (f i))
        _ = K ^ j := by simp
    _ = (F.card : ℝ) * K ^ j := by simp
    _ ≤ (j.factorial : ℝ) * K ^ j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast tuple_fiber_card S j b) (by positivity)

private theorem auxiliary_card_bound {H : ℕ}
    (hsize : ∀ d ∈ auxiliaryFactors H, Real.log (d : ℝ) ≤ logHeight H ^ (7 / 12 : ℝ)) :
    ((auxiliaryFactors H).card : ℝ) ≤ Real.exp (logHeight H ^ (7 / 12 : ℝ)) := by
  let x := Real.exp (logHeight H ^ (7 / 12 : ℝ))
  have hs : auxiliaryFactors H ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro d hd
    have hdp := auxiliaryFactor_pos hd
    have he : (d : ℝ) ≤ x := by
      rw [← Real.exp_log (by exact_mod_cast hdp : (0 : ℝ) < d)]
      exact Real.exp_le_exp.mpr (hsize d hd)
    exact Finset.mem_Icc.mpr ⟨hdp, Nat.le_floor he⟩
  have h := Finset.card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (by exact_mod_cast h : ((auxiliaryFactors H).card : ℝ) ≤ ⌊x⌋₊).trans
    (Nat.floor_le (Real.exp_nonneg _))

private theorem auxiliary_atom_bound {H : ℕ}
    (hsize : ∀ d ∈ auxiliaryFactors H, Real.log (d : ℝ) ≤ logHeight H ^ (7 / 12 : ℝ))
    (d : ℕ) :
    (d : ℝ) * (auxiliaryLaw H {d}).toReal ≤ Real.exp (logHeight H ^ (7 / 12 : ℝ)) := by
  classical
  rw [OrdinaryV89.CodingDraws.auxiliaryLawSingleton]
  by_cases hm : d ∈ auxiliaryFactors H
  · rw [ite_eq_left hm, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast auxiliaryFactor_pos hm
    rw [mul_left_comm, mul_inv_cancel₀ hdpos.ne', mul_one]
    have hsum : (auxiliaryNormalizer H).toReal =
        ∑ n ∈ auxiliaryFactors H, (n : ℝ)⁻¹ := by
      rw [auxiliaryNormalizer, ENNReal.toReal_sum]
      · simp [ENNReal.toReal_inv]
      · intro n hn
        exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (auxiliaryFactor_pos hn).ne')
    rw [hsum]
    have hle : (d : ℝ)⁻¹ ≤ ∑ n ∈ auxiliaryFactors H, (n : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ => by positivity) hm
    calc
      _ ≤ (d : ℝ) := inv_le_comm₀ (lt_of_lt_of_le (by positivity) hle) hdpos |>.mpr hle
      _ ≤ _ := by
        rw [← Real.exp_log hdpos]
        exact Real.exp_le_exp.mpr (hsize d hm)
  · rw [ite_eq_right hm, ENNReal.toReal_zero, mul_zero]
    positivity

theorem rawMass : rawMassStatement := by
  obtain ⟨K,hK,hdraw⟩ := OrdinaryV89.CodingBins.primeDrawBound
  refine ⟨K,hK,?_⟩
  intro C D hD hCD
  filter_upwards [hdraw C D hD hCD, OrdinaryV89.CodingBins.validDraws C D hD hCD,
    OrdinaryV89.CodingBins.multiplierSizes C D hD hCD] with H hdraw hv hs
  exact ⟨multiplier_atom_bound hK hv.1 hv.2.1 hdraw _, auxiliary_atom_bound hs.1⟩


private theorem small_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, logLogHeight H ≤ δ * logHeight H := by
  filter_upwards [logHeight_atTop.eventually (Real.isLittleO_log_id_atTop.bound hδ),
    logHeight_atTop.eventually_gt_atTop 1] with H h hL
  simpa [Real.norm_eq_abs, abs_of_pos (Real.log_pos hL), abs_of_pos (lt_trans zero_lt_one hL),
    logLogHeight] using h

private theorem small_aux {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, logHeight H ^ (7 / 12 : ℝ) ≤ δ * logHeight H := by
  filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 5/12 by norm_num)).comp
      logHeight_atTop).eventually_ge_atTop δ⁻¹, logHeight_atTop.eventually_gt_atTop 1]
    with H h hL
  have hL0 : 0 < logHeight H := lt_trans zero_lt_one hL
  have hg : 1 ≤ δ * logHeight H ^ (5 / 12 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  calc
    _ = logHeight H ^ (7 / 12 : ℝ) * 1 := by rw [mul_one]
    _ ≤ logHeight H ^ (7 / 12 : ℝ) * (δ * logHeight H ^ (5 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hL0, show (7/12 : ℝ) + 5/12 = 1 by norm_num,
      Real.rpow_one]

private theorem walk_lower {C : ℝ} (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop,
      (1 / (200000 * C) : ℝ) * logHeight H ≤ (walkLength H C : ℝ) * logLogHeight H := by
  have hc : 0 < 1 / (800000 * C) := by positivity
  filter_upwards [small_log hc, logHeight_atTop.eventually_gt_atTop 1] with H hsmall hL
  let ℓ := logLogHeight H
  let x := (1 / 100000 : ℝ) * logHeight H / (4 * C * ℓ)
  have hℓ : 0 < ℓ := Real.log_pos hL
  have hx : 0 < 4 * C * ℓ := by positivity
  have hf := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one x)
  have he : (walkLength H C : ℝ) = 4 * (⌊x⌋₊ : ℝ) := by
    simp [walkLength, x, ℓ]
  have hc' : (1 / (800000 * C) : ℝ) * C = 1 / 800000 := by field_simp
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hC.le
  change ℓ * C ≤ _ at hsmall'
  rw [mul_right_comm, hc'] at hsmall'
  rw [he]
  have hc'' : (1 / (200000 * C) : ℝ) * C = 1 / 200000 := by field_simp
  apply le_of_mul_le_mul_right (a := C) _ hC
  · calc
      ((1 / (200000 * C) : ℝ) * logHeight H) * C =
          (1 / 200000 : ℝ) * logHeight H := by rw [mul_right_comm, hc'']
      _ ≤ (4 * (⌊x⌋₊ : ℝ) * ℓ) * C := by nlinarith

private theorem walk_tendsto {C : ℝ} (hC : 0 < C) :
    Tendsto (fun H : ℕ => (walkLength H C : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  let γ : ℝ := 1 / (200000 * C)
  have hγ : 0 < γ := by positivity
  filter_upwards [walk_lower hC, small_log (show 0 < γ / (|A| + 1) by positivity),
    logHeight_atTop.eventually_gt_atTop 1] with H hl hu hL
  have hell : 0 < logLogHeight H := Real.log_pos hL
  have hab : 0 < |A| + 1 := by positivity
  have hu' : logLogHeight H * (|A| + 1) ≤ γ * logHeight H := by
    simpa [mul_comm (logLogHeight H), mul_right_comm γ] using
      (le_div_iff₀ hab).mp (by
        simpa only [div_mul_eq_mul_div] using hu : logLogHeight H ≤ (γ * logHeight H) / (|A| + 1))
  exact (le_abs_self A).trans (le_trans (by linarith)
    (le_trans (by linarith : |A| ≤ |A| + 1) (le_of_mul_le_mul_right (by simpa only [mul_comm (|A| + 1)] using hu'.trans hl) hell)))

private theorem density_growth {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      logHeight H ^ 2 * Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
        ((walkLength H C).factorial : ℝ) * K ^ walkLength H C ≤
      Real.exp ((1 + ε) * (walkLength H C : ℝ) * logLogHeight H) := by
  let γ : ℝ := 1 / (200000 * C)
  have hγ : 0 < γ := by positivity
  filter_upwards [walk_lower hC, small_aux (show 0 < ε * γ / 4 by positivity),
    (walk_tendsto hC).eventually_ge_atTop (max 1 (8 / ε)),
    logLogHeight_atTop.eventually_ge_atTop (max (1 / C) (4 * Real.log K / ε)),
    logHeight_atTop.eventually_gt_atTop 1] with H hlo ha hm hℓ hL
  let L := logHeight H
  let ℓ := logLogHeight H
  let m := walkLength H C
  have hℓ0 : 0 < ℓ := Real.log_pos hL
  have hm1 : 1 ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hcℓ : 1 ≤ C * ℓ := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hℓ) hC.le
    rwa [mul_one_div_cancel hC.ne'] at this
  have hmL : (m : ℝ) ≤ L := by
    have h := walkLength_bound hL hC
    exact (le_mul_of_one_le_right hm0.le hcℓ).trans (h.trans (by linarith))
  have h₁ : 2 * ℓ ≤ ε / 4 * ((m : ℝ) * ℓ) := by
    have hb := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hm : 8 / ε ≤ (m : ℝ))
    calc
      2 * ℓ ≤ (ε / 4 * (m : ℝ)) * ℓ :=
        mul_le_mul_of_nonneg_right (show 2 ≤ ε / 4 * (m : ℝ) by change _ at hb; nlinarith) hℓ0.le
      _ = _ := by ring
  have h₂ : L ^ (7 / 12 : ℝ) ≤ ε / 4 * ((m : ℝ) * ℓ) :=
    ha.trans (by
      rw [mul_div_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo (by positivity))
  have h₃ : (m : ℝ) * Real.log K ≤ ε / 4 * ((m : ℝ) * ℓ) := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hℓ : 4 * Real.log K / ε ≤ ℓ)
    calc
      _ ≤ (m : ℝ) * (ε / 4 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
      _ = _ := by ring
  have hf : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast m.factorial_le_pow
  change L ^ 2 * Real.exp (L ^ (7 / 12 : ℝ)) * (m.factorial : ℝ) * K ^ m ≤ _
  calc
    _ ≤ L ^ 2 * Real.exp (L ^ (7 / 12 : ℝ)) * (m : ℝ) ^ m * K ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
    _ ≤ L ^ 2 * Real.exp (L ^ (7 / 12 : ℝ)) * L ^ m * K ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hm0.le hmL _) (by positivity)) (by positivity)
    _ = Real.exp (2 * ℓ + L ^ (7 / 12 : ℝ) + (m : ℝ) * ℓ + (m : ℝ) * Real.log K) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        show 2 * ℓ = ℓ + ℓ by ring, Real.exp_add, pow_two]
      simp [ℓ, logLogHeight, L, Real.exp_log (lt_trans zero_lt_one hL), Real.exp_log hK]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε.le (mul_nonneg hm0.le hℓ0.le)])

theorem density : densityStatement := by
  obtain ⟨K,hK,hraw⟩ := rawMass
  refine ⟨K,hK,?_⟩
  intro C D hD hCD ε hε
  filter_upwards [hraw C D hD hCD, density_growth (by linarith : 0 < C) hK hε,
    OrdinaryV89.CodingBins.validDraws C D hD hCD,
    OrdinaryV89.CodingBins.separatedPrimes C D hD hCD ∅,
    logHeight_atTop.eventually_gt_atTop 1] with H hraw hg hv hs hL
  intro cell hc π hπ a
  refine ⟨?_,hg⟩
  have hq : 0 < (productLaw H C (logEvent cell)).toReal :=
    lt_of_lt_of_le (by positivity : 0 < (logHeight H)⁻¹ ^ 2) hc
  have h_inv : ((productLaw H C (logEvent cell)).toReal)⁻¹ ≤ logHeight H ^ 2 := by
    apply (inv_le_comm₀ hq (by positivity)).mpr
    simpa [inv_pow, substantial] using hc
  have hraw' : ((a : ℕ) : ℝ) * (productLaw H C {(a : ℕ)}).toReal ≤
      Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
        ((walkLength H C).factorial : ℝ) * K ^ walkLength H C := by
    rcases product_atom hv.1 hv.2.1 hv.2.2.1 hs.1 a with h | ⟨b, hb, d, hd, he, hp⟩
    · rw [h, ENNReal.toReal_zero, mul_zero]
      positivity
    · rw [hp, ENNReal.toReal_mul, ← he, Nat.cast_mul]
      calc
        _ = ((d : ℝ) * (auxiliaryLaw H {d}).toReal) *
            ((b : ℝ) * (multiplierLaw H C (walkLength H C) {b}).toReal) := by ring
        _ ≤ Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
            (((walkLength H C).factorial : ℝ) * K ^ walkLength H C) :=
          mul_le_mul (hraw.2 d) (hraw.1 b) (by positivity) (by positivity)
        _ = _ := by ring
  have hmono : (productLaw H C ({(a : ℕ)} ∩ logEvent cell)).toReal ≤
      (productLaw H C {(a : ℕ)}).toReal := by
    let : IsProbabilityMeasure (multiplierLaw H C (walkLength H C)) :=
      hv.2.2.2.2.1 _
    let : IsProbabilityMeasure (auxiliaryLaw H) := hv.2.2.2.2.2.1
    have hm : Measurable (fun x : ℕ × ℕ => x.1 * x.2) := measurable_of_countable _
    let : IsProbabilityMeasure (productLaw H C) :=
      ⟨by unfold productLaw CodingDensitySpec.productLaw; rw [Measure.map_apply hm MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
  rw [hπ a, div_eq_mul_inv, ← mul_assoc]
  calc
    _ ≤ (Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
          ((walkLength H C).factorial : ℝ) * K ^ walkLength H C) * logHeight H ^ 2 :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans hraw') h_inv
        (by positivity) (by positivity)
    _ = _ := by ring


private theorem poolProducts_card {S : Finset Nat.Primes} {j : ℕ} (hS : S.card ≤ 2 * j) :
    (poolProducts S j).card ≤ 2 ^ (3 * j) := by
  classical
  let M := Finset.univ.image fun s : Sym S j =>
    ((s : Multiset S).map fun p => p.val.val).prod
  have h : poolProducts S j ⊆ M := by
    intro b hb
    obtain ⟨f, rfl⟩ := mem_poolProducts.mp hb
    let s : Sym S j := ⟨(List.ofFn f : Multiset S), by simp⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, by
      simp [s, Sym.toMultiset, List.map_ofFn, List.prod_ofFn, multiplier]⟩
  calc
    _ ≤ M.card := Finset.card_le_card h
    _ ≤ Fintype.card (Sym S j) := by simpa [M] using (Finset.card_image_le (s := Finset.univ)
      (f := fun s : Sym S j => ((s : Multiset S).map fun p => p.val.val).prod))
    _ = (S.card + j - 1).choose j := by rw [Sym.card_sym_eq_choose, Fintype.card_coe]
    _ ≤ (3 * j).choose j := Nat.choose_mono j (by omega)
    _ ≤ _ := Nat.choose_le_two_pow _ _

private theorem prime_divides_mul (p : Nat.Primes) (a : ℕ) (x : ProfiniteInt) :
    ProfiniteInt.Divides p.val ((a : ProfiniteInt) * x) ↔
      p.val ∣ a ∨ ProfiniteInt.Divides p.val x := by
  change ProfiniteInt.residue p.val ((a : ProfiniteInt) * x) = 0 ↔ _
  rw [map_mul, map_natCast, mul_eq_zero, ZMod.natCast_eq_zero_iff]
  rfl

private theorem poolDivisors_split {H : ℕ} {C : ℝ} {a : ℕ+} {z : ProfiniteInt}
    (ha : ProfiniteInt.Divides (q := (a : ℕ)) z)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (f : Fin (walkLength H C) → (pool H C)) {d : ℕ} (hd : d ∈ auxiliaryFactors H)
    (he : multiplier (fun i => (f i).val) * d = (a : ℕ)) :
    poolDivisors H C z =
      Finset.univ.image (fun i => (f i).val) ∪ poolDivisors H C (quotient a z) := by
  classical
  ext p
  simp only [poolDivisors, CodingDensitySpec.poolDivisors, Finset.mem_filter,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have hprime : ProfiniteInt.Divides p.val z ↔
      p.val ∣ (a : ℕ) ∨ ProfiniteInt.Divides p.val (quotient a z) :=
    (iff_of_eq (congrArg (ProfiniteInt.Divides p.val) (CodingWeight.mul_quotient a z ha).symm)).trans
      (prime_divides_mul p a (quotient a z))
  rw [hprime, ← he, p.property.dvd_mul, prime_dvd_multiplier]
  constructor
  · rintro ⟨hp, (⟨i,hi⟩ | hdvd) | hz⟩
    · exact Or.inl ⟨i, hi.symm⟩
    · exact (Finset.disjoint_left.mp hdis hp (auxiliary_prime hd hdvd)).elim
    · exact Or.inr ⟨hp,hz⟩
  · rintro (⟨i,rfl⟩ | ⟨hp,hz⟩)
    · exact ⟨(f i).property, Or.inl (Or.inl ⟨i,rfl⟩)⟩
    · exact ⟨hp, Or.inr hz⟩

theorem summandCount : summandCountStatement := by
  classical
  intro C D hD hCD
  filter_upwards [OrdinaryV89.CodingBins.validDraws C D hD hCD,
    OrdinaryV89.CodingBins.separatedPrimes C D hD hCD ∅,
    OrdinaryV89.CodingBins.multiplierSizes C D hD hCD] with H hv hs hsize
  intro cell π hπ z
  let F := π.mass.support.filter fun (a : ℕ+) =>
    ProfiniteInt.Divides (q := (a : ℕ)) z ∧ cutoffFun H C (quotient a z) = 1
  let P := poolDivisors H C z
  let m := walkLength H C
  change (F.card : ℝ) ≤ 2 ^ (3 * m) * _
  have hf (a : ℕ+) (ha : a ∈ F) :
      ∃ (f : Fin m → (pool H C)), ∃ d ∈ auxiliaryFactors H,
        multiplier (fun i => (f i).val) * d = (a : ℕ) ∧
        P = Finset.univ.image (fun i => (f i).val) ∪ poolDivisors H C (quotient a z) := by
    obtain ⟨hsupp, hdiv, hw⟩ := Finset.mem_filter.mp ha
    obtain ⟨b,hb,d,hd,he⟩ := support_factorization hv.1 hv.2.1 hv.2.2.1 hs.1 hπ hsupp
    obtain ⟨f,rfl⟩ := mem_poolProducts.mp hb
    exact ⟨f,d,hd,he,poolDivisors_split hdiv hs.1 f hd he⟩
  by_cases hF : F.Nonempty
  · obtain ⟨a,ha⟩ := hF
    obtain ⟨f,d,hd,he,hP⟩ := hf a ha
    have hw := (Finset.mem_filter.mp ha).2.2
    have hcut : (poolDivisors H C (quotient a z)).card ≤ m := by
      change (if _ ≤ m then (1 : ℝ) else 0) = 1 at hw
      split at hw
      · assumption
      · exact (zero_ne_one hw).elim
    have hPcard : P.card ≤ 2 * m := by
      rw [hP]
      have h := Finset.card_union_le (Finset.univ.image fun i => (f i).val)
        (poolDivisors H C (quotient a z))
      have hi : (Finset.univ.image fun i => (f i).val).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      omega
    let G := ((poolProducts P m) ×ˢ auxiliaryFactors H).image fun x => x.1 * x.2
    have hmap : Set.MapsTo (fun a : ℕ+ => (a : ℕ)) F G := by
      intro a ha
      obtain ⟨f,d,hd,he,hP⟩ := hf a ha
      let g (i : Fin m) : P := ⟨(f i).val, by
        rw [hP]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
      exact Finset.mem_image.mpr ⟨(multiplier (fun i => (g i).val),d),
        Finset.mem_product.mpr ⟨mem_poolProducts.mpr ⟨g,rfl⟩,hd⟩, he⟩
    have hc : F.card ≤ (2 ^ (3 * m)) * (auxiliaryFactors H).card := calc
      _ ≤ G.card := Finset.card_le_card_of_injOn _ hmap Subtype.val_injective.injOn
      _ ≤ ((poolProducts P m) ×ˢ auxiliaryFactors H).card := Finset.card_image_le
      _ ≤ _ := by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ (poolProducts_card hPcard)
    exact (by exact_mod_cast hc : (F.card : ℝ) ≤ 2 ^ (3 * m) * (auxiliaryFactors H).card).trans
      (mul_le_mul_of_nonneg_left (auxiliary_card_bound hsize.1) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp
    positivity

private theorem prime_indicator_integral (p : Nat.Primes) :
    (by classical exact (∫ z : ProfiniteInt, (if ProfiniteInt.Divides p.val z then 1 else 0 : ℝ)
      ∂ProfiniteInt.haar) = (p.val : ℝ)⁻¹) := by
  classical
  let E : Set ProfiniteInt := {z | ProfiniteInt.Divides p.val z}
  have heq : (fun z => if ProfiniteInt.Divides p.val z then (1 : ℝ) else 0) =
      E.indicator (fun _ => 1) := by
    funext z
    simp [E, Set.indicator]
  rw [heq, integral_indicator_const _ (prime_fiber_measurable p)]
  have h : ProfiniteInt.haar E = (p.val : ℝ≥0∞)⁻¹ := ProfiniteInt.haar_residue_mass p.val 0
  change (ProfiniteInt.haar E).toReal • (1 : ℝ) = _
  rw [h, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mul_one]

private theorem cutoff_integral_bounds (H : ℕ) (C : ℝ) :
    1 - CodingBinsSpec.reciprocalMass (pool H C) / ((walkLength H C : ℝ) + 1) ≤
      (∫ z, cutoffFun H C z ∂ProfiniteInt.haar) ∧
    (∫ z, cutoffFun H C z ∂ProfiniteInt.haar) ≤ 1 := by
  classical
  let : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  let I (p : Nat.Primes) (z : ProfiniteInt) : ℝ :=
    if ProfiniteInt.Divides p.val z then 1 else 0
  let n (z : ProfiniteInt) : ℝ := ∑ p ∈ pool H C, I p z
  have hin (p : Nat.Primes) : Integrable (I p) ProfiniteInt.haar := by
    convert (integrable_const (μ := ProfiniteInt.haar) (1 : ℝ)).indicator
        (prime_fiber_measurable p) using 1
    funext z
    simp [I, Set.indicator]
  have hn : Integrable n ProfiniteInt.haar := integrable_finsetSum _ (fun p _ => hin p)
  have hnval : ∫ z, n z ∂ProfiniteInt.haar = CodingBinsSpec.reciprocalMass (pool H C) := by
    rw [show n = fun z => ∑ p ∈ pool H C, I p z from rfl, integral_finsetSum _ (fun p _ => hin p)]
    exact Finset.sum_congr rfl (fun p _ => prime_indicator_integral p)
  have hcard (z : ProfiniteInt) : n z = ((poolDivisors H C z).card : ℝ) := by
    simp [n, I, poolDivisors, CodingDensitySpec.poolDivisors]
  have Hup (z : ProfiniteInt) : cutoffFun H C z ≤ 1 := by
    unfold cutoffFun CodingDensitySpec.cutoffFun
    split <;> norm_num
  have hw : Integrable (cutoffFun H C) ProfiniteInt.haar := by
    apply (integrable_const (μ := ProfiniteInt.haar) (1 : ℝ)).mono'
      (measurable_cutoff H C).aestronglyMeasurable
    filter_upwards with z
    unfold cutoffFun CodingDensitySpec.cutoffFun
    split <;> norm_num
  refine ⟨?_, ?_⟩
  · have hi := integral_mono ((integrable_const (1 : ℝ)).sub
        (hn.div_const ((walkLength H C : ℝ) + 1))) hw (fun z => ?_)
    swap
    · change 1 - n z / ((walkLength H C : ℝ) + 1) ≤ cutoffFun H C z
      rw [hcard]
      unfold cutoffFun CodingDensitySpec.cutoffFun
      have hd : 0 < (walkLength H C : ℝ) + 1 := by positivity
      split
      · have := div_nonneg (Nat.cast_nonneg ((poolDivisors H C z).card)) hd.le
        linarith
      · rename_i h
        change ¬(poolDivisors H C z).card ≤ walkLength H C at h
        have h' : walkLength H C + 1 ≤ (poolDivisors H C z).card := Nat.lt_of_not_ge h
        have hg : 1 ≤ ((poolDivisors H C z).card : ℝ) / ((walkLength H C : ℝ) + 1) :=
          (le_div_iff₀ hd).mpr (by exact_mod_cast (by simpa using h' : _))
        linarith
    simpa [integral_sub (integrable_const (1 : ℝ)) (hn.div_const _),
      integral_div, hnval] using hi
  · simpa using integral_mono hw (integrable_const (1 : ℝ)) Hup

theorem cutoffLimit : cutoffLimitStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have hm := tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ 1 (walk_tendsto hC)))
  have hl := (OrdinaryV89.CodingBins.poolMassLimit C D hD hCD).mul hm
  have hlo : Tendsto (fun H : ℕ => 1 -
      CodingBinsSpec.reciprocalMass (pool H C) / ((walkLength H C : ℝ) + 1)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun H => (cutoff_integral_bounds H C).1) (fun H => (cutoff_integral_bounds H C).2)


theorem weightBound : weightBoundStatement := by
  classical
  intro C D hD hCD
  have hC : 0 < C := by linarith
  let γ : ℝ := 1 / (200000 * C)
  have hγ : 0 < γ := by positivity
  obtain ⟨K,hK,hden⟩ := density
  filter_upwards [hden C D hD hCD (1/4) (by norm_num), summandCount C D hD hCD,
    walk_lower hC, small_aux (show 0 < γ / 4 by positivity),
    logLogHeight_atTop.eventually_ge_atTop (12 * Real.log 2)]
    with H hden hcount hwalk haux hℓ
  intro cell hc π hπ w hw z
  let F := π.mass.support.filter fun (a : ℕ+) =>
    ProfiniteInt.Divides (q := (a : ℕ)) z ∧ cutoffFun H C (quotient a z) = 1
  let m := walkLength H C
  let ℓ := logLogHeight H
  have hcut (t : ProfiniteInt) : cutoffFun H C t = 1 ∨ cutoffFun H C t = 0 := by
    unfold cutoffFun CodingDensitySpec.cutoffFun
    split <;> simp
  have he : weight π w z = ∑ a ∈ F, ((a : ℕ) : ℝ) * π.mass a := by
    rw [CodingWeightSpec.weight, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rw [hw]
    by_cases ha : ProfiniteInt.Divides (q := (a : ℕ)) z
    · rcases hcut (quotient a z) with h | h <;> simp [ha, h]
    · simp [ha]
  rw [he]
  refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (Nat.cast_nonneg _) (π.nonneg a)), ?_⟩
  have hc' : (F.card : ℝ) ≤ (2 : ℝ) ^ (3*m) * Real.exp (logHeight H ^ (7 / 12 : ℝ)) :=
    hcount cell π hπ z
  have hA : logHeight H ^ (7 / 12 : ℝ) ≤ (m : ℝ) * ℓ / 4 := by
    calc
      _ ≤ γ / 4 * logHeight H := haux
      _ = γ * logHeight H / 4 := by ring
      _ ≤ _ := by exact div_le_div_of_nonneg_right hwalk (by norm_num)
  have hB : ((3*m : ℕ) : ℝ) * Real.log 2 ≤ (m : ℝ) * ℓ / 4 := by
    push_cast
    have h := mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg m)
    change (m : ℝ) * (12 * Real.log 2) ≤ _ at h
    nlinarith
  calc
    _ ≤ ∑ _ ∈ F, Real.exp ((1 + 1/4) * (m : ℝ) * ℓ) := by
      apply Finset.sum_le_sum
      intro a _
      exact (hden cell hc π hπ a).1.trans (hden cell hc π hπ a).2
    _ = (F.card : ℝ) * Real.exp ((1 + 1/4) * (m : ℝ) * ℓ) := by simp
    _ ≤ ((2 : ℝ) ^ (3*m) * Real.exp (logHeight H ^ (7 / 12 : ℝ))) *
        Real.exp ((1 + 1/4) * (m : ℝ) * ℓ) :=
      mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg _)
    _ = Real.exp (((3*m : ℕ) : ℝ) * Real.log 2 + logHeight H ^ (7 / 12 : ℝ) +
        (1 + 1/4) * (m : ℝ) * ℓ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hnon : 0 ≤ (m : ℝ) * ℓ := by
        exact mul_nonneg (Nat.cast_nonneg _) ((mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans hℓ)
      nlinarith)

theorem weightedBound : weightedBoundStatement := by
  intro C D hD hCD
  have hC : 1 < C := by linarith
  filter_upwards [weightBound C D hD hCD, logHeight_atTop.eventually_gt_atTop 1]
    with H hweight hL
  intro cell hc π hπ w hw M₀ N hM₀ hlog hN ρ hρ
  dsimp only
  let L := logHeight H
  let X := (walkLength H C : ℝ) * logLogHeight H
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hL).le
  have hX' : X ≤ L / 100000 := by
    have h := walkLength_bound hL (by linarith : 0 < C)
    change _ ≤ (1 / 100000 : ℝ) * L at h
    have hh := le_mul_of_one_le_right hX hC.le
    have he : X * C = (walkLength H C : ℝ) * (C * logLogHeight H) := by
      dsimp [X]
      ring
    rw [he] at hh
    linarith
  have hexp : Real.exp (2 * X) = Real.exp (2 * (walkLength H C : ℝ) * logLogHeight H) := by
    congr 1
    dsimp [X]
    ring
  rw [← hexp]
  have hMpos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀
  have hHpos : 0 < H := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [he, logHeight, CodingDraws.logHeight] at hL
    linarith
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast hHpos.trans_le hN
  refine ⟨one_le_mul_of_one_le_of_one_le hM₀ (Real.one_le_exp (by linarith)), ?_, ?_⟩
  · rw [← Real.exp_log hMpos, ← Real.exp_add, Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    have hLN : L ≤ Real.log N := by
      exact Real.log_le_log (by exact_mod_cast hHpos) (by exact_mod_cast hN)
    change Real.log M₀ ≤ L / 16 at hlog
    linarith
  · intro z
    obtain ⟨hlo,hhi⟩ := hweight cell hc π hπ w hw z
    rw [← hexp] at hhi
    exact ⟨mul_nonneg (hρ z).1 hlo, mul_le_mul (hρ z).2 hhi hlo hMpos.le⟩


/-- The pointwise estimate applies to the diagonal choice of heights and seed bounds. -/
theorem weightedBound_along {ι : Type*} {l : Filter ι}
    {C D : ℝ} (hD : 1 < D) (hCD : D + 20 < C)
    {H : ι → ℕ} {M₀ : ι → ℝ} (hH : Tendsto H l atTop)
    (hM₀ : Tendsto (fun i => Real.log (M₀ i) / logHeight (H i)) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ cell : Set ℝ, substantial (H i) C cell →
      ∀ π : DivisorLaw, IsConditional (H i) C cell π →
      ∀ w : Cutoff (pool (H i) C ∪ auxiliaryPrimes (H i)),
        w.toFun = cutoffFun (H i) C →
      ∀ N : ℕ, 1 ≤ M₀ i → H i ≤ N →
      ∀ ρ : ProfiniteInt → ℝ, (∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀ i) →
      let M := M₀ i * Real.exp (2 * (walkLength (H i) C : ℝ) * logLogHeight (H i))
      1 ≤ M ∧ M ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
        ∀ z, 0 ≤ ρ z * weight π w z ∧ ρ z * weight π w z ≤ M := by
  filter_upwards [hH.eventually (weightedBound C D hD hCD),
    hM₀.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16)),
    (logHeight_atTop.comp hH).eventually_gt_atTop 0] with i hbound hm hL
  intro cell hc π hπ w hw N hM hN ρ hρ
  change 0 < logHeight (H i) at hL
  have hlog : Real.log (M₀ i) ≤ logHeight (H i) / 16 := by
    have h := ((div_lt_iff₀ hL).mp hm).le
    linarith
  exact hbound cell hc π hπ w hw (M₀ i) N hM hlog hN ρ hρ

end

end OrdinaryV89.CodingDensity

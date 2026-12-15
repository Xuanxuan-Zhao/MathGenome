import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilySampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OrdinaryV89.CodingFamilySampling

open CodingFamilySamplingSpec CodingModelSpec CodingCodeSpec CodingObservableSpec
open CodingTableSpec CodingTestsSpec CodingRowsSpec CodingInvariantSpec
open CodingSampleSpec (Eligible hits hitLaw WeightHypotheses)
open CodingCoupling.Specs (valuationLaw isHit)
open LocalUniformity.Compatible (valuation)

open private measurable_valuation localPrimeWeight primeTerm primeTerm_eq
  measurable_blockWeight blockWeight_eq from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

noncomputable section

universe u v

private theorem mem_level_family {κ : ℝ} {N B : ℕ} {a : Table κ N}
    {j : Fin (height κ)} {q : Nat.Primes} (hq : q ∈ D a j) :
    ∃ f : CodingFamiliesSpec.Family κ, q ∈ CodingFamiliesSpec.primes B a f := by
  by_cases hj : j.val = 0
  · exact ⟨.inl j, by simpa [CodingFamiliesSpec.primes, D, hj] using hq⟩
  · exact ⟨.inr (.inl ⟨j, hj⟩), hq⟩

theorem coprime_conditional : coprimeStatement.{u} := by
  intro κ B hB E hE Ω mΩ P length O data hdata
  have hlarge := hdata.2.2.1.1.eventually
    (CodingFamilies.separation κ hdata.1 hdata.2.1 B hB)
  have hsmall := hdata.2.2.1.2.1 (max 1 (E.sup id))
  filter_upwards [hlarge, hsmall] with j hj hsmall a s hs q hq
  have hsep (f : CodingFamiliesSpec.Family κ) (r : Nat.Primes)
      (hr : r ∈ CodingFamiliesSpec.primes B a f) : q.val.Coprime r.val := by
    have hq' := (data j).primes_le q hq
    have hr' := (hj a).2 f r hr
    have hlt : q.val < r.val := by
      exact (hq'.trans ((by omega : (length j).val ≤ 2 * (length j).val).trans
        (Nat.le_pow (by decide : 0 < 3)))).trans_lt hr'
    exact (Nat.coprime_primes q.property r.property).mpr (ne_of_lt hlt)
  rcases hs with ⟨l, x, hx⟩ | ⟨t, d, hd, r, hr, hx⟩
  · rw [hx, levelStep]
    obtain ⟨f, hf⟩ := mem_level_family (B := B) x.1.property
    exact (hsep f _ hf).mul_right
      (Nat.coprime_fintype_prod_right_iff.mpr fun i => hsep (.inl i.val) _ (x.2 i).property)
  · rw [hx]
    refine Nat.Coprime.mul_right ?_ (hsep (.inr (.inr t)) r hr)
    apply q.property.coprime_iff_not_dvd.mpr
    have hd' : 0 < d := by
      cases t
      · have : d = 1 := Finset.mem_singleton.mp hd
        omega
      · exact hE.2 d hd
      · have : d = 1 := Finset.mem_singleton.mp hd
        omega
    have hdle : d ≤ max 1 (E.sup id) := by
      cases t
      · rw [Finset.mem_singleton.mp hd]
        exact le_max_left _ _
      · exact (Finset.le_sup (f := id) hd).trans (le_max_right _ _)
      · rw [Finset.mem_singleton.mp hd]
        exact le_max_left _ _
    exact fun h => (not_lt_of_ge ((Nat.le_of_dvd hd' h).trans hdle)) (hsmall q hq)

theorem rateTendsToZero_conditional : rateStatement := by
  intro κ hκ
  have hp : 0 < κ / 2 - gamma κ := by unfold gamma; linarith
  have ht := (isLittleO_log_rpow_rpow_atTop 5 hp).tendsto_div_nhds_zero
  apply (ht.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp [rate, Function.comp_def]
  rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), neg_sub, Real.rpow_ofNat]


private noncomputable def haarHits (F : Finset Nat.Primes) (z : ProfiniteInt) :
    F → Bool := fun q => isHit (valuation q.val.val (z q.val))

private theorem haarHits_measurable (F : Finset Nat.Primes) : Measurable (haarHits F) :=
  measurable_pi_iff.mpr fun q =>
    (measurable_of_countable isHit).comp
      ((measurable_valuation q.val).comp (measurable_pi_apply q.val))

private theorem haarHits_map (F : Finset Nat.Primes) :
    ProfiniteInt.haar.map (haarHits F) = hitLaw F := by
  let μ (q : Nat.Primes) := @LocalUniformity.Compatible.haar q.val ⟨q.property⟩
  let (q : Nat.Primes) : IsProbabilityMeasure (μ q) := ApPadic.haarProbability q.val
  let R (z : ProfiniteInt) (q : F) := z q.val
  let H (x : (q : F) → PrimeIntegers q.val) (q : F) :=
    isHit (valuation q.val.val (x q))
  have hR : Measurable R := measurable_pi_iff.mpr fun q => measurable_pi_apply q.val
  have hh (q : F) : Measurable (fun x : PrimeIntegers q.val => isHit (valuation q.val.val x)) :=
    (measurable_of_countable isHit).comp (measurable_valuation q.val)
  have hH : Measurable H := measurable_pi_iff.mpr fun q => (hh q).comp (measurable_pi_apply q)
  change (Measure.infinitePi μ).map (H ∘ R) = _
  rw [← Measure.map_map hH hR, Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective,
    Measure.infinitePi_eq_pi]
  rw [show H = fun x q => isHit (valuation q.val.val (x q)) from rfl,
    Measure.pi_map_pi (fun q => (hh q).aemeasurable)]
  unfold hitLaw valuationLaw
  congr 1
  funext q
  exact (Measure.map_map (measurable_of_countable isHit) (measurable_valuation q.val)).symm

private theorem haarHits_divides (F : Finset Nat.Primes) (z : ProfiniteInt) (q : F) :
    haarHits F z q = true ↔ ProfiniteInt.Divides q.val.val z := by
  classical
  let : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
  have hh : haarHits F z q = true ↔
      LocalUniformity.Compatible.residue q.val.val 1 (z q.val) = 0 := by
    simpa [haarHits, isHit] using ApPadic.valuationResidue q.val.val (z q.val) 1
  rw [hh]
  have h := primeTerm_eq q.val z
  unfold primeTerm localPrimeWeight at h
  have hq : (q.val.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.val.property.ne_zero
  by_cases hres : LocalUniformity.Compatible.residue q.val.val 1 (z q.val) = 0 <;>
    by_cases hd : ProfiniteInt.Divides q.val.val z <;> simp_all

private def hitWeight {F G : Finset Nat.Primes} (h : G ⊆ F) (b : F → Bool) : ℝ :=
  (1 / (G.card : ℝ)) * ∑ q ∈ G.attach, if b ⟨q.val, h q.property⟩ then (q.val.val : ℝ) else 0

private theorem hitWeight_nonneg {F G : Finset Nat.Primes} (h : G ⊆ F) (b : F → Bool) :
    0 ≤ hitWeight h b := by
  unfold hitWeight
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun q _ => by split <;> positivity)

private theorem hitWeight_haar {F G : Finset Nat.Primes} (h : G ⊆ F) (hG : G.Nonempty)
    (z : ProfiniteInt) : hitWeight h (haarHits F z) = primeWeight ℝ G hG z := by
  classical
  unfold hitWeight primeWeight
  congr 1
  rw [← Finset.sum_attach G]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hd : ProfiniteInt.Divides q.val.val z
  · simp [hd, (haarHits_divides F z ⟨q.val, h q.property⟩).mpr hd]
  · have hh := mt (haarHits_divides F z ⟨q.val, h q.property⟩).mp hd
    simp [hd, hh]

private theorem integral_hitLaw {F : Finset Nat.Primes} (f : (F → Bool) → ℝ) :
    (∫ b, f b ∂hitLaw F) = ∫ z, f (haarHits F z) ∂ProfiniteInt.haar := by
  rw [← haarHits_map]
  exact integral_map (haarHits_measurable F).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

private theorem primeWeight_measurable {F : Finset Nat.Primes} (hF : F.Nonempty) :
    Measurable (primeWeight ℝ F hF) := by
  simpa only [Function.comp_def, blockWeight_eq _ hF] using
    (measurable_blockWeight F).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

private theorem primeWeight_product_integral {F G : Finset Nat.Primes}
    (hF : F.Nonempty) (hG : G.Nonempty) (hd : Disjoint F G) (k : ℕ) :
    (∫ z, (primeWeight ℝ F hF z * primeWeight ℝ G hG z)^k ∂ProfiniteInt.haar) =
      (∫ z, primeWeight ℝ F hF z ^ k ∂ProfiniteInt.haar) *
        (∫ z, primeWeight ℝ G hG z ^ k ∂ProfiniteInt.haar) := by
  let S (b : Bool) := if b then G else F
  have hS (b : Bool) : (S b).Nonempty := by cases b <;> assumption
  have hs : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S, hd.symm]
  have hi := (CodingRowLaws.primeWeightsIndependent S hS hs).indepFun
    (i := false) (j := true) Bool.false_ne_true
  have hi' : IndepFun (primeWeight ℝ F hF) (primeWeight ℝ G hG) ProfiniteInt.haar := hi
  have hm : Measurable (fun x : ℝ => x ^ k) := measurable_id.pow_const k
  have he := (hi'.comp hm hm).integral_fun_mul_eq_mul_integral
    (((primeWeight_measurable hF).pow_const k).aestronglyMeasurable)
    (((primeWeight_measurable hG).pow_const k).aestronglyMeasurable)
  simpa only [Function.comp_apply, mul_pow] using he

private theorem secondMoment_le {F : Finset Nat.Primes} (hF : F.Nonempty) {b : ℝ}
    (h : ∀ q ∈ F, (q.val : ℝ) / F.card ≤ b - 1) :
    (∫ z, primeWeight ℝ F hF z ^ 2 ∂ProfiniteInt.haar) ≤ b := by
  apply (CodingRowLaws.primeWeightSecondMoment F hF).trans
  obtain ⟨q, hq, he⟩ := F.exists_mem_eq_sup hF (fun p : Nat.Primes => p.val)
  rw [he]
  have := h q hq
  linarith


private theorem family_weight_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+)
    {κ : ℝ} {B : ℕ} {a : Table κ N.val} (f : CodingFamiliesSpec.Family κ)
    (g : Option (CodingFamiliesSpec.Family κ)) (hfg : g ≠ some f)
    (hn : ∀ j, (CodingFamiliesSpec.primes B a j).Nonempty)
    (hd : ∀ j k, j ≠ k →
      Disjoint (CodingFamiliesSpec.primes B a j) (CodingFamiliesSpec.primes B a k))
    {b : ℝ} (hb : 1 ≤ b)
    (hm : ∀ j q, q ∈ CodingFamiliesSpec.primes B a j →
      (q.val : ℝ) / (CodingFamiliesSpec.primes B a j).card ≤ b - 1) :
    ∃ w : (supports B a f g → Bool) → ℝ,
      WeightHypotheses D p s (supports B a f g) (b^2) (fun _ _ => w) ∧
      ∀ z, w (haarHits (supports B a f g) z) = samplingWeight B a f g z := by
  let F := CodingFamiliesSpec.primes B a f
  have hf : F ⊆ supports B a f g := Finset.subset_union_left
  cases g with
  | none =>
    refine ⟨hitWeight hf, ⟨fun _ _ => measurable_const, Eventually.of_forall fun _ _ =>
      ⟨hitWeight_nonneg hf, ?_, ?_⟩⟩, ?_⟩
    · rw [integral_hitLaw]
      simp_rw [hitWeight_haar hf (hn f)]
      exact CodingRowLaws.primeWeightMean F (hn f)
    · rw [integral_hitLaw]
      simp_rw [hitWeight_haar hf (hn f)]
      exact (secondMoment_le (hn f) (hm f)).trans (by nlinarith)
    · intro z
      rw [hitWeight_haar hf (hn f)]
      simp [samplingWeight, familyWeight, hn f, F]
  | some g =>
    let G := CodingFamiliesSpec.primes B a g
    have hg : G ⊆ supports B a f (some g) := Finset.subset_union_right
    have hd' : Disjoint F G := hd f g (by simpa [ne_comm] using hfg)
    refine ⟨fun h => hitWeight hf h * hitWeight hg h,
      ⟨fun _ _ => measurable_const, Eventually.of_forall fun _ _ =>
      ⟨fun h => mul_nonneg (hitWeight_nonneg hf h) (hitWeight_nonneg hg h), ?_, ?_⟩⟩, ?_⟩
    · rw [integral_hitLaw]
      simp_rw [hitWeight_haar hf (hn f), hitWeight_haar hg (hn g)]
      have he := primeWeight_product_integral (hn f) (hn g) hd' 1
      simp only [pow_one] at he
      rw [he, CodingRowLaws.primeWeightMean F (hn f),
        CodingRowLaws.primeWeightMean G (hn g), mul_one]
    · rw [integral_hitLaw]
      simp_rw [hitWeight_haar hf (hn f), hitWeight_haar hg (hn g)]
      rw [primeWeight_product_integral (hn f) (hn g) hd' 2, pow_two b]
      exact mul_le_mul (secondMoment_le (hn f) (hm f)) (secondMoment_le (hn g) (hm g))
        (integral_nonneg fun _ => sq_nonneg _) (by linarith)
    · intro z
      simp [hitWeight_haar hf (hn f), hitWeight_haar hg (hn g),
        samplingWeight, familyWeight, hn f, hn g, F, G]

private theorem hits_eq_haarHits {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixModel Ω) (s : ℕ+) {N : ℕ+} (i : Fin N.val)
    (F : Finset Nat.Primes) (x : Ω) :
    hits P s F i x = haarHits F (P.z x + (CodingSampleSpec.offset P s i x : ProfiniteInt)) := by
  classical
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [hits, decide_eq_true_eq, haarHits_divides]

private theorem eventual_log_one : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

private theorem sampling_bound {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (D : Block P N) {κ c A : ℝ} (hκ : 0 < κ) (hc : 1 ≤ c)
    (hA : 0 < A) (hL : 1 ≤ Real.log N.val) (hD : entropySaving D κ) :
    32 * c * Real.sqrt (D.M * (1 + A * (Real.log N.val ^ 5 *
        (N.val : ℝ) ^ gamma κ))^2 * (2 * c * messageEntropy D + 1) / N.val) ≤
      (32 * c * ((1 + A) * Real.sqrt (2 * c))) * rate κ N.val := by
  let x := Real.log N.val ^ 5 * (N.val : ℝ)^gamma κ
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.property
  have hN₁ : (1 : ℝ) ≤ N.val := by exact_mod_cast N.property
  have hg : 0 ≤ gamma κ := by unfold gamma; linarith
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hL) (Real.one_le_rpow hN₁ hg)
  have hM : 0 ≤ D.M := zero_le_one.trans D.M_ge_one
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hK : 0 ≤ messageEntropy D := ENNReal.toReal_nonneg
  have hfirst : 2 * c * messageEntropy D + 1 ≤ 2 * c * (1 + messageEntropy D) := by
    linarith
  have hsave : D.M * (1 + messageEntropy D) / N.val ≤ (N.val : ℝ)^(-κ) := hD
  have hinside : D.M * (1 + A * x)^2 * (2 * c * messageEntropy D + 1) / N.val ≤
      (((1 + A) * x)^2) * (2 * c * (N.val : ℝ)^(-κ)) := calc
    _ ≤ D.M * (1 + A * x)^2 * (2 * c * (1 + messageEntropy D)) / N.val := by
      gcongr
    _ = (1 + A * x)^2 * (2 * c * (D.M * (1 + messageEntropy D) / N.val)) := by ring
    _ ≤ (((1 + A) * x)^2) * (2 * c * (N.val : ℝ)^(-κ)) := by
      gcongr
      linarith
  change 32 * c * Real.sqrt (_ * (1 + A * x)^2 * _ / _) ≤ _
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (by positivity)).trans
  apply le_of_eq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * c)]
  have hpow : Real.sqrt ((N.val : ℝ)^(-κ)) = (N.val : ℝ)^(-(κ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    congr 1
    ring
  unfold rate x
  rw [hpow, Real.rpow_sub hN, Real.rpow_neg hN.le, div_eq_mul_inv]
  ring


private theorem eventual_parameters (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (B : ℕ) (hB : validBase B) (E : Finset ℕ) (hE : validDilates E) :
    ∃ (c : ℕ) (A : ℝ), 0 < c ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log n ∧ ∀ a : Table κ n,
        (∀ f, (CodingFamiliesSpec.primes B a f).Nonempty) ∧
        (∀ f g, f ≠ g → Disjoint (CodingFamiliesSpec.primes B a f)
          (CodingFamiliesSpec.primes B a g)) ∧
        (∀ f q, q ∈ CodingFamiliesSpec.primes B a f → (2 * n)^3 < q.val) ∧
        (∀ f q, q ∈ CodingFamiliesSpec.primes B a f →
          (q.val : ℝ) / (CodingFamiliesSpec.primes B a f).card ≤
            A * (Real.log n ^ 5 * (n : ℝ)^gamma κ)) ∧
        (∀ s, RowStep a B E s → scale a ≤ s.val ∧ s.val ≤ c * scale a) := by
  obtain ⟨c, hc, hs⟩ := CodingFamilies.steps κ hκ hκ₁ B hB E hE
  obtain ⟨A, hA, hm⟩ := CodingFamilies.familyCoefficients κ hκ hκ₁ B hB
  refine ⟨c, A, hc, hA, ?_⟩
  filter_upwards [eventual_log_one, hs, hm, CodingFamilies.nonempty κ hκ hκ₁ B hB,
    CodingFamilies.separation κ hκ hκ₁ B hB] with n hL hs hm hn hd
  refine ⟨hL, fun a => ?_⟩
  refine ⟨hn.2 a, (hd a).1, (hd a).2, fun f q hq => ?_, ?_⟩
  · rw [← mul_assoc]
    exact hm a f q hq
  · rintro s (⟨j, x, hx⟩ | ⟨t, d, hde, q, hq, hx⟩)
    · simpa only [hx] using (hs a).1 j x
    · simpa only [hx] using (hs a).2 t d hde q hq

private theorem supports_large {κ : ℝ} {n B : ℕ} {a : Table κ n}
    (f : CodingFamiliesSpec.Family κ) (g : Option (CodingFamiliesSpec.Family κ))
    (hl : ∀ f q, q ∈ CodingFamiliesSpec.primes B a f → (2 * n)^3 < q.val)
    (q : Nat.Primes) (hq : q ∈ supports B a f g) : (2 * n)^3 < q.val := by
  rcases Finset.mem_union.mp hq with h | h
  · exact hl f q h
  · cases g with
    | none => exact (Finset.notMem_empty q h).elim
    | some g => exact hl g q h

theorem sampling_conditional (sample : CodingSampleSpec.samplingStatement.{u,v}) :
    CodingFamilySamplingSpec.samplingStatement.{u,v} := by
  intro κ hκ hκ₁ B hB E hE
  obtain ⟨c, A, hc, hA, hp⟩ := eventual_parameters κ hκ hκ₁ B hB E hE
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨c, 32 * c * ((1 + A) * Real.sqrt (2 * c)), hc', by positivity, ?_⟩
  intro Ω mΩ P length O data hdata
  have hpar := hdata.2.2.1.1.eventually hp
  have hcop := coprime_conditional κ B hB E hE O data hdata
  filter_upwards [hpar, hcop] with j hj hcop
  intro a s hs f g hfg hstep X mX ν hν y hy k msg hmsg word hw hw₂ hent
  obtain ⟨hL, hj⟩ := hj
  obtain ⟨hn, hd, hl, hm, hrow⟩ := hj a
  obtain ⟨hs₁, hs₂⟩ := hrow s hs
  have hs₂' : (s.val : ℝ) ≤ c * (rowScale a).val := by exact_mod_cast hs₂
  have he : Eligible (length j) s (supports B a f g) :=
    fun q hq => ⟨supports_large f g hl q hq, hstep q hq⟩
  have havoid (q : Nat.Primes) (hq : q ∈ (data j).primes) : ¬q.val ∣ s.val :=
    q.property.coprime_iff_not_dvd.mp (hcop a s hs q hq)
  let b := 1 + A * (Real.log (length j).val ^ 5 * ((length j).val : ℝ)^gamma κ)
  have hb : 1 ≤ b := le_add_of_nonneg_right
    (mul_nonneg hA.le (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Real.rpow_nonneg (by positivity) _)))
  obtain ⟨w, hwgt, heq⟩ := family_weight_hypotheses (data j) (rowScale a) s f g hfg hn hd hb
    (fun f q hq => by simpa only [b, add_sub_cancel_left] using hm f q hq)
  have hsamp := sample (data j) (rowScale a) s c (supports B a f g)
    he hs₁ hs₂' havoid ν y hy (b^2) (fun _ _ => w) hwgt msg hmsg word hw hw₂
    (2 * c * messageEntropy (data j)) hent
  simp_rw [hits_eq_haarHits, heq] at hsamp
  exact hsamp.trans (sampling_bound (data j) hκ hc' hA hL (hdata.2.2.2.1 j))

theorem pairedSampling_conditional (sample : CodingSampleSpec.pairStatement.{u,v}) :
    CodingFamilySamplingSpec.pairStatement.{u,v} := by
  intro κ hκ hκ₁ B hB E hE
  obtain ⟨c, A, hc, hA, hp⟩ := eventual_parameters κ hκ hκ₁ B hB E hE
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨32 * c * ((1 + A) * Real.sqrt (2 * c)), by positivity, ?_⟩
  intro Ω mΩ P length O data hdata
  have hpar := hdata.2.2.1.1.eventually hp
  have hcop := coprime_conditional κ B hB E hE O data hdata
  filter_upwards [hpar, hcop] with j hj hcop
  intro a s hs f g hfg hstep X mX ν hν y₁ y₂ hy₁ hy₂ hshare
  obtain ⟨hL, hj⟩ := hj
  obtain ⟨hn, hd, hl, hm, hrow⟩ := hj a
  obtain ⟨hs₁, hs₂⟩ := hrow s hs
  have hs₂' : (s.val : ℝ) ≤ c * (rowScale a).val := by exact_mod_cast hs₂
  have he : Eligible (length j) s (supports B a f g) :=
    fun q hq => ⟨supports_large f g hl q hq, hstep q hq⟩
  have havoid (q : Nat.Primes) (hq : q ∈ (data j).primes) : ¬q.val ∣ s.val :=
    q.property.coprime_iff_not_dvd.mp (hcop a s hs q hq)
  let b := 1 + A * (Real.log (length j).val ^ 5 * ((length j).val : ℝ)^gamma κ)
  have hb : 1 ≤ b := le_add_of_nonneg_right
    (mul_nonneg hA.le (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Real.rpow_nonneg (by positivity) _)))
  obtain ⟨w, hwgt, heq⟩ := family_weight_hypotheses (data j) (rowScale a) s f g hfg hn hd hb
    (fun f q hq => by simpa only [b, add_sub_cancel_left] using hm f q hq)
  have hsamp := sample (data j) O (rowScale a) s c (supports B a f g)
    he hs₁ hs₂' havoid ν y₁ y₂ hy₁ hy₂ hshare (b^2) (fun _ _ => w) hwgt
  simp_rw [hits_eq_haarHits, heq] at hsamp
  refine le_trans ?_ (sampling_bound (data j) hκ hc' hA hL (hdata.2.2.2.1 j))
  convert hsamp using 2
  funext x
  unfold deviation
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold decodedDifference
  split
  · rfl
  · simp only [mul_zero]

end
end OrdinaryV89.CodingFamilySampling

universe v8_closure_3c3bdd63f0a1263e_u0 v8_closure_3c3bdd63f0a1263e_u1
theorem _root_.«OrdinaryV89».«CodingFamilySampling».«coprime» : _root_.«OrdinaryV89».«CodingFamilySamplingSpec».«coprimeStatement».{v8_closure_3c3bdd63f0a1263e_u0} :=
  @_root_.«OrdinaryV89».«CodingFamilySampling».«coprime_conditional».{v8_closure_3c3bdd63f0a1263e_u0}
theorem _root_.«OrdinaryV89».«CodingFamilySampling».«pairedSampling» : _root_.«OrdinaryV89».«CodingFamilySamplingSpec».«pairStatement».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1} :=
  @_root_.«OrdinaryV89».«CodingFamilySampling».«pairedSampling_conditional».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1} (@_root_.«OrdinaryV89».«CodingSample».«pairedSampling».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1})
theorem _root_.«OrdinaryV89».«CodingFamilySampling».«rateTendsToZero» : _root_.«OrdinaryV89».«CodingFamilySamplingSpec».«rateStatement» :=
  @_root_.«OrdinaryV89».«CodingFamilySampling».«rateTendsToZero_conditional»
theorem _root_.«OrdinaryV89».«CodingFamilySampling».«sampling» : _root_.«OrdinaryV89».«CodingFamilySamplingSpec».«samplingStatement».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1} :=
  @_root_.«OrdinaryV89».«CodingFamilySampling».«sampling_conditional».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1} (@_root_.«OrdinaryV89».«CodingSample».«sampling».{v8_closure_3c3bdd63f0a1263e_u0, v8_closure_3c3bdd63f0a1263e_u1})

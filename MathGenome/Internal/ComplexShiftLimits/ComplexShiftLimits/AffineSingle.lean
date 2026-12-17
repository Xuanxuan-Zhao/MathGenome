import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineSingle
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineIndependence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineLocal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineSingleSpec AffineIndependenceSpec AffineSplitSpec
open AffineLocalSpec (centredArithmeticFactor smallFactor centredPrimeMean largePrimeCentre
  centredLargePrimeMean LargePrime)
open FourierTestsSpec (UnitDisc)
open ShiftLimits.ProcessSpec (iid shiftedRow)
open private identityForms prefix_sum_eq_range from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineLocal
open private integral_uniformPrefix_complex from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointRows
open private map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private probability_snd_product from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineIndependence
open private residue_prefix_unit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private localCharacter_coe from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

noncomputable section

local instance : CompactSpace (UnitDisc : Type) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace

private abbrev deletePrimes (Y : ℕ) := AffineFactorsSpec.restrictAffinePrimes (fun p => Y < p)

private theorem deletePrimes_eq_factorization (Y : ℕ) (f : Positive → ℂ) (n : Positive) :
    deletePrimes Y f n = n.val.factorization.prod (fun p v =>
      if hp : p.Prime ∧ Y < p then f (affinePrimePower ⟨p, hp.1⟩ v) else 1) := by
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← Finset.prod_attach]
  unfold deletePrimes AffineFactorsSpec.restrictAffinePrimes
  apply Finset.prod_congr rfl
  intro p _
  simp only [Nat.prime_of_mem_primeFactors p.property, true_and]
  split <;> rfl

private theorem deletePrimes_one (Y : ℕ) (f : Positive → ℂ) : deletePrimes Y f 1 = 1 := by
  simp [deletePrimes_eq_factorization]

private theorem deletePrimes_mul (Y : ℕ) (f : Positive → ℂ) :
    IsMultiplicative (deletePrimes Y f) := by
  intro a b hab
  simp only [deletePrimes_eq_factorization, PNat.mul_coe, Nat.factorization_mul_of_coprime hab]
  rw [← Finsupp.prod_add_index_of_disjoint]
  exact hab.disjoint_primeFactors

private theorem deletePrimes_bound (Y : ℕ) (f : Positive → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (n : Positive) : ‖deletePrimes Y f n‖ ≤ 1 := by
  unfold deletePrimes AffineFactorsSpec.restrictAffinePrimes
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro p _
  split_ifs
  · exact hf _
  · simp

private theorem deletePrimes_power (Y : ℕ) (f : Positive → ℂ) (hf : f 1 = 1)
    (p : Nat.Primes) (v : ℕ) :
    deletePrimes Y f (affinePrimePower p v) = if Y < p.val then f (affinePrimePower p v) else 1 := by
  rw [deletePrimes_eq_factorization]
  change (p.val ^ v).factorization.prod _ = _
  rw [p.property.factorization_pow, Finsupp.prod_single_index]
  · by_cases ht : Y < p.val
    · rw [ite_eq_left ht, dite_eq_left ⟨p.property, ht⟩]
      rfl
    · rw [ite_eq_right ht, dite_eq_right (fun hx => ht hx.2)]
  · split_ifs
    · exact hf
    · rfl

private def deletePhase (Y : ℕ) (w : Phase) : Phase :=
  ofPrimeValues (fun p => if Y < p then w p else 1)

private theorem deletePhase_prime (Y : ℕ) (w : Phase) (p : Nat.Primes) :
    deletePhase Y w p.val = if Y < p.val then w p.val else 1 :=
  ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property

private theorem deletePhase_power (Y : ℕ) (w : Phase) (p : Nat.Primes) (v : ℕ) :
    deletePhase Y w (affinePrimePower p v).val =
      if Y < p.val then w (affinePrimePower p v).val else 1 := by
  have hpow (f : Phase) (v : ℕ) : f (p.val ^ v) = f p.val ^ v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ, f.map_mul (pow_pos p.property.pos v) p.property.pos, ih, pow_succ]
  change deletePhase Y w (p.val ^ v) = _
  rw [hpow, deletePhase_prime]
  split_ifs <;> simp [AffineFactorsSpec.affinePrimePower, hpow]

private theorem equal_of_prime_powers (a b : Positive → ℂ)
    (ha : IsMultiplicative a) (hb : IsMultiplicative b)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (he : ∀ p v, a (affinePrimePower p v) = b (affinePrimePower p v)) (n : Positive) :
    a n = b n := by
  rw [← restrictAffinePrimes_zero a ha ha1 n, ← restrictAffinePrimes_zero b hb hb1 n]
  unfold AffineFactorsSpec.restrictAffinePrimes
  apply Finset.prod_congr rfl
  intro p _
  split_ifs
  · exact he ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ _
  · rfl

private theorem deletePrimes_phase_mul (Y : ℕ) (h u : Positive → ℂ) (w : Phase)
    (hh1 : h 1 = 1) (hu1 : u 1 = 1) (he : ∀ n, h n = (w n.val : ℂ) * u n)
    (n : Positive) :
    deletePrimes Y h n = (deletePhase Y w n.val : ℂ) * deletePrimes Y u n := by
  let f (m : Positive) := (deletePhase Y w m.val : ℂ) * deletePrimes Y u m
  have hm : IsMultiplicative f := by
    intro a b hab
    change (deletePhase Y w (a.val * b.val) : ℂ) * deletePrimes Y u (a * b) = f a * f b
    rw [(deletePhase Y w).map_mul a.pos b.pos, Circle.coe_mul, deletePrimes_mul Y u _ _ hab]
    dsimp [f]
    ring
  apply equal_of_prime_powers (deletePrimes Y h) f (deletePrimes_mul Y h) hm
    (deletePrimes_one Y h) (by simp [f, deletePrimes_one]) _ n
  intro p v
  simp only [f, deletePrimes_power Y h hh1, deletePrimes_power Y u hu1, deletePhase_power]
  split_ifs <;> simp [he]

private theorem largePrimeCentre_deleted (Y : ℕ) (w : Phase) (N : ℕ) :
    largePrimeCentre (deletePhase Y w) Y N = largePrimeCentre w Y N := by
  unfold AffineLocalSpec.largePrimeCentre
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp [ResidueSpec.principalAngle, deletePhase_prime, (Finset.mem_filter.mp hp).2]

private theorem centredLargePrimeMean_deleted (Y : ℕ) (h : Positive → ℂ)
    (w : Phase) (hh1 : h 1 = 1) :
    centredLargePrimeMean (deletePrimes Y h) (deletePhase Y w) Y = centredLargePrimeMean h w Y := by
  unfold AffineLocalSpec.centredLargePrimeMean
  apply tprod_congr
  intro p
  have hp := p.property
  simp [centredPrimeMean, AffineLocalSpec.inversePrimeCentre, ResidueSpec.principalAngle,
    deletePhase_prime, AffineFactorsSpec.affinePrimeMean, deletePrimes_power Y h hh1, hp]

private def trivialCharacter : ModelCharacter :=
  ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

private theorem localCharacter_trivial (z : ProfiniteInt) : localCharacter trivialCharacter z = 1 := by
  apply Subtype.ext
  change (ResidueSpec.localCharacter trivialCharacter z : ℂ) = 1
  rw [localCharacter_coe]
  split_ifs
  · have hc (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
      rw [Subsingleton.elim x 1, map_one]
    exact hc _
  · rfl

private theorem characterStar_trivial : characterStar trivialCharacter = 1 :=
  ShiftLimits.Phase.characterStar_of_conductor_one _ trivialCharacter.primitive

/-- Specialize the affine local approximation to the identity form after deleting
the small primes. The small-prime and singular factors are both one. -/
private theorem largePrime_residueApproximation (Y : ℕ) (h u : Positive → ℂ) (w : Phase)
    (hY : 3 ≤ Y) (hh1 : h 1 = 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    (hu1 : u 1 = 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (he : ∀ n, h n = (w n.val : ℂ) * u n)
    (hdir : ∀ p, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ))
    (hrad : Summable (fun p : Nat.Primes => (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ)))
    (hw : AdmissiblePhase w) :
    ∃ F : ProfiniteInt → ℂ, Measurable F ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      (∫ z, F z ∂residueHaar) = centredLargePrimeMean h w Y ∧
      ∀ ε : ℝ, 0 < ε → ∃ (q : Positive) (G : ZMod q.val → ℂ),
        (∀ r, ‖G r‖ ≤ 1) ∧
        (∫ z, ‖F z - G (residue q.val z)‖ ∂residueHaar) < ε ∧
        ∀ᶠ N : ℕ in atTop,
          (∑ n ∈ Finset.range N,
            ‖deletePrimes Y h ⟨n + 1, Nat.succ_pos _⟩ / (largePrimeCentre w Y N : ℂ) -
              G ((n + 1 : ℕ) : ZMod q.val)‖) / (N : ℝ) < ε := by
  let f := deletePrimes Y h
  let g := deletePrimes Y u
  let v := deletePhase Y w
  have hcut : AffineCutoffAdmissible identityForms 1 1 0 Y := by
    refine ⟨le_rfl, hY, by positivity, ?_, ?_, ?_⟩
    · change 1 ≤ Y
      omega
    · intro _
      change 1 < Y
      omega
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
  have hgd (p : Nat.Primes) : g (affinePrimePower p 1) = (‖g (affinePrimePower p 1)‖ : ℂ) := by
    simp only [g, deletePrimes_power Y u hu1]
    split_ifs
    · exact hdir p
    · simp
  have hgs : Summable (fun p : Nat.Primes => (1 - (g (affinePrimePower p 1)).re) / (p.val : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun p => div_nonneg (sub_nonneg.mpr
      ((Complex.re_le_norm _).trans (deletePrimes_bound Y u hu _))) (by positivity)) _ hrad
    intro p
    simp only [deletePrimes_power Y u hu1]
    split_ifs
    · exact le_rfl
    · simpa using div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hu _)))
        (show (0 : ℝ) ≤ p.val by positivity)
  have hv : AdmissiblePhase v := by
    change Summable (fun p : Nat.Primes => (principalAngle v p) ^ 2 / (p.val : ℝ))
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hw
    intro p
    simp only [ResidueSpec.principalAngle, v, deletePhase_prime]
    split_ifs <;> simp [sq_nonneg, div_nonneg]
  obtain ⟨F, hFm, hFb, _, hFi, hFa⟩ :=
    AffineLocal.affineLocalApproximation identityForms hcut (fun _ => 1) (fun _ => trivialCharacter)
      (fun _ => f) (fun _ => g) (fun _ => v) (fun _ => rfl) (by simp)
      (fun _ => by change 1 ≤ Y; omega)
      (fun _ => deletePrimes_mul Y h) (fun _ => deletePrimes_one Y h)
      (fun _ => deletePrimes_bound Y h hh) (fun _ => deletePrimes_mul Y u)
      (fun _ => deletePrimes_one Y u) (fun _ => deletePrimes_bound Y u hu)
      (fun _ => deletePrimes_phase_mul Y h u w hh1 hu1 he)
      (fun _ => hgd) (fun _ => hgs) (fun _ => hv)
  refine ⟨F, hFm, hFb, ?_, ?_⟩
  · have hs (z : ProfiniteInt) : smallFactor (q₀ := 1) identityForms (fun _ => 1)
        (fun _ => trivialCharacter) (fun _ => f) Y z = 1 := by
      simp only [smallFactor, one_mul, Fin.prod_univ_one, localCharacter_trivial,
        Circle.coe_one, AffineFactorsSpec.profiniteSmallPrimePart]
      apply Finset.prod_eq_one
      intro p hp
      have hpY : p.val ≤ Y := by
        have := Finset.mem_subtype.mp hp
        simpa using this
      simp [f, deletePrimes_power Y h hh1, not_lt.mpr hpY]
    have hR : AffineFactorsSpec.affineSingularProduct (fun _ : Fin 1 => f) Y = 1 := by
      unfold AffineFactorsSpec.affineSingularProduct
      trans (∏' _ : LargePrime Y, (1 : ℂ))
      · apply tprod_congr
        intro p
        have hp := p.property
        have hne := (SingularProduct.affinePrimeMeanEstimate f p.val
          (deletePrimes_one Y h) (deletePrimes_bound Y h hh)).2 (by omega : 2 < p.val.val)
        simp [AffineFactorsSpec.affineSingularFactor, hne]
      · exact tprod_one
    rw [hFi]
    simp [hs, hR, f, v, centredLargePrimeMean_deleted Y h w hh1]
  · intro ε hε
    obtain ⟨q, G, hG, hFG, hN⟩ := hFa ε hε
    refine ⟨q, G, hG, hFG, ?_⟩
    filter_upwards [hN] with N hN
    rw [prefix_sum_eq_range] at hN
    convert hN using 2
    apply Finset.sum_congr rfl
    intro n hn
    have harg (j : Fin 1) : AffineDataSpec.affineArgument identityForms j ((n + 1 : ℕ) : ℤ) =
        ((n + 1 : ℕ) : ℤ) := by
      change (1 : ℤ) * _ + 0 = _
      simp
    have hnpos : ∀ j, 0 < AffineDataSpec.affineArgument identityForms j ((n + 1 : ℕ) : ℤ) := by
      intro j
      rw [harg]
      positivity
    unfold centredArithmeticFactor
    rw [dite_eq_left hnpos]
    simp only [one_mul, Fin.prod_univ_one, harg, Int.toNat_natCast, characterStar_trivial,
      ShiftLimits.Phase.one_eval, Circle.coe_one, f, v, largePrimeCentre_deleted]

private theorem prefix_residue_marginal {k : ℕ}
    (D : Positive) (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ₀ : ProbabilityMeasure (Background k))
    (hN : Tendsto (fun i => (N i).val) atTop atTop)
    (hlim : Tendsto (fun i => (uniformPrefix (N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ₀))) :
    Measure.map Prod.fst (ρ₀ : Measure (Background k)) = residueHaar := by
  let read (x : Sample k) := x.2.1
  have hread : Continuous read := continuous_snd.fst
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hread
  let μ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residue_prefix_unit N hN) (continuous_snd : Continuous (Prod.snd : Unit × ProfiniteInt → _))
  simp_rw [map_comp _ (measurable_of_countable _) hread.measurable] at h₁
  simp_rw [map_comp _ (measurable_of_countable _) measurable_snd] at h₂
  have hpair : Measurable (fun z : ProfiniteInt => ((), z)) :=
    measurable_const.prodMk measurable_id
  have hid : (μ.map (fun z => ((), z))).map Prod.snd = μ := by
    rw [map_comp μ hpair measurable_snd]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_id
  change Tendsto (fun i => (uniformPrefix (N i)).map (fun n : ℕ => (n : ProfiniteInt)))
    atTop (𝓝 ((μ.map (fun z => ((), z))).map Prod.snd)) at h₂
  rw [hid] at h₂
  have h := tendsto_nhds_unique h₁ h₂
  change (productLaw (iid ν) ρ₀).map (Prod.fst ∘ Prod.snd) = μ at h
  rw [← map_comp _ measurable_snd measurable_fst, probability_snd_product] at h
  exact (ProbabilityMeasure.toMeasure_map _).symm.trans (congrArg Subtype.val h)

private def prefixAverage (N : Positive) (f : Positive → ℂ) : ℂ :=
  (∑ m ∈ Finset.range N.val, f ⟨m + 1, Nat.succ_pos _⟩) / (N.val : ℂ)

private theorem prefixAverage_dist_le (N : Positive) (f g : Positive → ℂ) :
    dist (prefixAverage N f) (prefixAverage N g) ≤
      (∑ m ∈ Finset.range N.val, ‖f ⟨m + 1, Nat.succ_pos _⟩ -
        g ⟨m + 1, Nat.succ_pos _⟩‖) / (N.val : ℝ) := by
  rw [dist_eq_norm, prefixAverage, prefixAverage, ← sub_div, ← Finset.sum_sub_distrib,
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

/-- The site-zero letter factors from every bounded test of a finite residue. -/
private theorem prefixAverage_residue_test {k : ℕ}
    (D : Positive) (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ₀ : ProbabilityMeasure (Background k))
    (hlim : Tendsto (fun i => (uniformPrefix (N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ₀)))
    (hρ₀ : Measure.map Prod.fst (ρ₀ : Measure (Background k)) = residueHaar)
    (j : Fin k) (q : Positive) (G : ZMod q.val → ℂ) (hG : ∀ a, ‖G a‖ ≤ 1) :
    Tendsto (fun i => prefixAverage (N i) (fun n => G (n.val : ZMod q.val) * r i j n))
      atTop (𝓝 (siteMeans ν j * ∫ z, G (residue q.val z) ∂residueHaar)) := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  let a (x : Path (ResidualAlphabet k)) : ℂ := (x 0 j : ℂ)
  let b (z : ProfiniteInt) := G (residue q.val z)
  have ha : Continuous a :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply 0))
  have hb : Continuous b := continuous_of_discreteTopology.comp
    (OrdinaryV89.ProfiniteInt.continuous_residue q.val)
  let L : BoundedContinuousFunction (Sample k) ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => a x.1 * b x.2.1, (ha.comp continuous_fst).mul (hb.comp continuous_snd.fst)⟩ 2
    (fun x y => by
      have hab (x : Sample k) : ‖a x.1 * b x.2.1‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hG _)).trans
          (mem_closedBall_zero_iff.mp (x.1 0 j).property)
      apply (dist_le_norm_add_norm _ _).trans
      exact (add_le_add (hab x) (hab y)).trans_eq (by norm_num))
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim L
  have hLa :
      (∫ x, L x ∂(productLaw (iid ν) ρ₀ : Measure (Sample k))) =
        siteMeans ν j * ∫ z, b z ∂residueHaar := by
    change (∫ x : Sample k, a x.1 * (b ∘ Prod.fst) x.2
      ∂((iid ν : Measure (Path (ResidualAlphabet k))).prod (ρ₀ : Measure (Background k)))) = _
    rw [integral_prod_mul a (b ∘ Prod.fst)]
    congr 1
    · let read (v : ResidualAlphabet k) : ℂ := (v j : ℂ)
      have hc : Continuous read := continuous_subtype_val.comp (continuous_apply j)
      change (∫ x : Path (ResidualAlphabet k), a x ∂(iid ν : Measure _)) = ∫ v, read v ∂(ν : Measure _)
      let eval (x : Path (ResidualAlphabet k)) := x (0 : ℤ)
      have hm : Measure.map eval (iid ν : Measure _) = (ν : Measure _) :=
        Measure.infinitePi_map_eval _ 0
      have hEval : Measurable eval := measurable_pi_apply 0
      rw [← hm, integral_map hEval.aemeasurable hc.aestronglyMeasurable]
    · rw [← hρ₀, integral_map measurable_fst.aemeasurable hb.aestronglyMeasurable]
      rfl
  rw [hLa] at ht
  apply ht.congr
  intro i
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable L.continuous.aestronglyMeasurable,
    integral_uniformPrefix_complex]
  unfold prefixAverage
  rw [prefix_sum_eq_range]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change a ((fullSample (D * N i) (r i) (hr i) (t i) (n + 1)).1) *
    G (residue q.val ((n + 1 : ℕ) : ProfiniteInt)) = _
  simp [a, fullSample, shiftedRow, residualRow, residualLetter, ShiftSpec.extend, mul_comm]

private theorem norm_siteMeans_le_one {k : ℕ} (ν : ProbabilityMeasure (ResidualAlphabet k))
    (j : Fin k) : ‖siteMeans ν j‖ ≤ 1 := by
  unfold siteMeans
  exact (norm_integral_le_of_norm_le_const (μ := (ν : Measure (ResidualAlphabet k)))
    (ae_of_all _ fun v => mem_closedBall_zero_iff.mp (v j).property)).trans_eq (by simp)

theorem affineSingle : affineSingleStatement := by
  intro k D N Y H r t h u w hr ν ρ hN hY _ hh1 hh _ hu1 hu he hdir hrad hw hsplit hweak hρ j
  obtain ⟨ρ₀, _, hlim⟩ := affineResidualPrefixLimit D N r t hr ν ρ hweak hρ
  have hm := prefix_residue_marginal D N r t hr ν ρ₀ hN hlim
  obtain ⟨F, hFm, hFb, hFi, hFa⟩ := largePrime_residueApproximation Y (h j) (u j) (w j)
    hY (hh1 j) (hh j) (hu1 j) (hu j) (he j) (hdir j) (hrad j) (hw j)
  let c i := (largePrimeCentre (w j) Y (N i).val : ℂ)
  let A i := prefixAverage (N i) (fun n => deletePrimes Y (H i j) n / c i)
  have hA : Tendsto A atTop (𝓝 (siteMeans ν j * centredLargePrimeMean (h j) (w j) Y)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / 4
    have hδ : 0 < δ := by positivity
    obtain ⟨q, G, hG, hFG, hGnat⟩ := hFa δ hδ
    let B i := prefixAverage (N i) (fun n => G (n.val : ZMod q.val) * r i j n)
    let b (z : ProfiniteInt) := G (residue q.val z)
    have hb : Measurable b := (continuous_of_discreteTopology.comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q.val) : Continuous b).measurable
    have htest : Tendsto B atTop (𝓝 (siteMeans ν j * ∫ z, b z ∂residueHaar)) :=
      prefixAverage_residue_test D N r t hr ν ρ₀ hlim hm j q G hG
    have htest' := Metric.tendsto_nhds.mp htest δ hδ
    have hInt (f : ProfiniteInt → ℂ) (hf : Measurable f) (hfb : ∀ z, ‖f z‖ ≤ 1) :
        Integrable f residueHaar :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hfb)
    have hHaar :
        dist (siteMeans ν j * (∫ z, b z ∂residueHaar))
          (siteMeans ν j * centredLargePrimeMean (h j) (w j) Y) < δ := by
      rw [dist_eq_norm, ← mul_sub, norm_mul, ← hFi, ← integral_sub (hInt b hb (fun z => hG _))
        (hInt F hFm hFb)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_siteMeans_le_one ν j)).trans_lt
        ((norm_integral_le_integral_norm _).trans_lt ?_)
      simpa [norm_sub_rev, b] using hFG
    filter_upwards [htest', hN.eventually hGnat, (hsplit j).eventually_lt_const hδ]
      with i hi hGnat hspliti
    let V := prefixAverage (N i) (fun n => deletePrimes Y (h j) n / c i * r i j n)
    have hAV : dist (A i) V < δ := by
      apply (prefixAverage_dist_le _ _ _).trans_lt
      convert hspliti using 1
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      let m : Positive := ⟨n + 1, Nat.succ_pos _⟩
      change ‖deletePrimes Y (H i j) m / c i - deletePrimes Y (h j) m / c i * r i j m‖ =
        splitError Y (H i j) (w j) (u j) (r i j) m
      rw [show deletePrimes Y (h j) m / c i * r i j m =
        (deletePrimes Y (h j) m * r i j m) / c i by ring, ← sub_div, norm_div]
      simp only [c, Circle.norm_coe, div_one, splitError]
      rw [show (fun n => (w j n.val : ℂ) * u j n) = h j from funext (fun n => (he j n).symm)]
    have hVB : dist V (B i) < δ := by
      apply (prefixAverage_dist_le _ _ _).trans_lt
      apply lt_of_le_of_lt _ hGnat
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hr _ _ _)
    have hAB := dist_triangle (A i) V (B i)
    have htot := dist_triangle4 (A i) (B i) (siteMeans ν j * ∫ z, b z ∂residueHaar)
      (siteMeans ν j * centredLargePrimeMean (h j) (w j) Y)
    dsimp [δ] at hi hAV hVB hHaar
    linarith
  have hre (i : ℕ) : AffineFactorsSpec.affineLargePrimeMean (H i j) (N i) Y = c i * A i := by
    have hc : c i ≠ 0 := Circle.coe_ne_zero _
    unfold AffineFactorsSpec.affineLargePrimeMean A prefixAverage
    rw [← Finset.sum_div, ← mul_div_assoc, mul_div_cancel₀ _ hc]
    congr 1
    let f (n : ℕ) := if hn : 0 < n then deletePrimes Y (H i j) ⟨n, hn⟩ else 0
    have hsum := prefix_sum_eq_range f (N i).val
    rw [← Finset.sum_attach] at hsum
    simpa [f, show ∀ n ∈ Finset.Icc 1 (N i).val, 0 < n from
      fun n hn => (Finset.mem_Icc.mp hn).1] using hsum
  have hdiff := hA.sub (tendsto_const_nhds (x := siteMeans ν j * centredLargePrimeMean (h j) (w j) Y))
  rw [sub_self] at hdiff
  rw [tendsto_zero_iff_norm_tendsto_zero] at hdiff ⊢
  apply hdiff.congr
  intro i
  change ‖A i - siteMeans ν j * centredLargePrimeMean (h j) (w j) Y‖ =
    ‖AffineFactorsSpec.affineLargePrimeMean (H i j) (N i) Y -
      c i * siteMeans ν j * centredLargePrimeMean (h j) (w j) Y‖
  rw [hre, mul_assoc, ← mul_sub, norm_mul]
  simp [c]

end
end ComplexShiftLimits

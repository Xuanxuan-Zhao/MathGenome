import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZSieveKernel

open SieveKernelSpec UniqueFactorizationMonoid
open scoped BigOperators ContDiff
noncomputable section
open Classical

set_option linter.style.haveILetI false

open private principal_mul principal_nonzero valuation_eq_count mobius_eq_factors
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem q_pos (I : NonzeroIdeal) : 0 < q I.val := by
  change 0 < (idealNorm I : ℝ)
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem principal_generator (I : NonzeroIdeal) :
    principal (normalizedGenerator I) = I.val :=
  (Eis.normalized_generator_spec I).1.1

private theorem generator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 :=
  (principal_nonzero _).mp (principal_generator I ▸ I.property)

private theorem q_principal (x : Integer) (hx : x ≠ 0) :
    q (principal x) = normSquared (embedding x) :=
  Eis.norm_index x hx

theorem q_mul (I J : NonzeroIdeal) : q (I.val * J.val) = q I.val * q J.val := by
  rw [← principal_generator I, ← principal_generator J, ← principal_mul,
    q_principal _ (generator_ne_zero I), q_principal _ (generator_ne_zero J),
    q_principal _ (mul_ne_zero (generator_ne_zero I) (generator_ne_zero J)), map_mul]
  simp only [normSquared, norm_mul, mul_pow]

private theorem squarefree_part_of_squarefree (I : NonzeroIdeal) (hI : IsSquarefree I) :
    idealSquarefreePart I = I.val := by
  unfold idealSquarefreePart
  simpa only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hI _))] using
    (Eis.prime_ideal_factorization I).2

theorem retainsBand : retainsBandStatement := by
  intro S M N hN hNM m
  have hm : M ≤ q m.val.val := m.property.2.2.1
  have hM : 0 < M := by linarith
  rw [squarefree_part_of_squarefree m.val m.property.2.1]
  apply lt_of_lt_of_le _ hm
  apply (div_lt_iff₀ (by positivity : 0 < 4 * M)).2
  have h := mul_le_mul hNM hNM (by linarith : 0 ≤ N) hM.le
  nlinarith

private theorem smooth_normSquared : ContDiff ℝ ∞ normSquared := by
  rw [show normSquared = (fun z : ℂ => z.re ^ 2 + z.im ^ 2) by
    ext z
    rw [normSquared, Complex.sq_norm, Complex.normSq_apply]
    ring]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private theorem weight_schwartz (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ f : SchwartzMap ℂ ℂ, ∀ z, f z = (W (normSquared z) : ℂ) := by
  let f : ℂ → ℂ := fun z => (W (normSquared z) : ℂ)
  have hs : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (hW.1.comp smooth_normSquared)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.intro (K := Metric.closedBall (0 : ℂ) 2)
      (isCompact_closedBall _ _)
    intro z hz
    apply Complex.ofReal_eq_zero.mpr
    by_contra hw
    have hb := (hW.2.1 hw).2
    have hz' : 2 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    change ‖z‖ ^ 2 ≤ 3 at hb
    nlinarith
  exact ⟨hc.toSchwartzMap (f := f) hs, fun _ => rfl⟩

theorem radial_integrals_agree (W : ℝ → ℝ) (hW : IsWeight W) :
    (∫ t : ℝ in Set.Ioi 0, (W (t ^ 2) : ℂ)) =
      ∫ t : ℝ in Set.Ioi 0, dualWeight W (t ^ 2) := by
  obtain ⟨f, hf⟩ := weight_schwartz W hW
  simpa only [dualWeight, show (⇑f : ℂ → ℂ) = _ from funext hf] using
    (Radial.integral (fun x => (W x : ℂ)) f hf).2.2

private def primes (I : NonzeroIdeal) : Finset (Ideal Integer) :=
  (normalizedFactors I.val).toFinset

private theorem valuation_count (p : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation p I = (normalizedFactors I.val).count p :=
  valuation_eq_count p I

private theorem mem_primes {I : NonzeroIdeal} {p : Ideal Integer} :
    p ∈ primes I ↔ 0 < idealValuation p I := by
  rw [valuation_count, Nat.pos_iff_ne_zero, Multiset.count_ne_zero]
  exact Multiset.mem_toFinset

private theorem prime_mem_primes {I : NonzeroIdeal} {p : Ideal Integer} (hp : p ∈ primes I) :
    Prime p :=
  prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)

private theorem coprime_iff_disjoint_primes (I J : NonzeroIdeal) :
    Coprime I.val J.val ↔ Disjoint (primes I) (primes J) := by
  classical
  rw [Finset.disjoint_left]
  have criterion {p : Ideal Integer} (hp : p.IsPrime) (hp0 : p ≠ ⊥) (A : NonzeroIdeal) :
      p ∈ primes A ↔ A.val ≤ p := by
    rw [mem_primes]
    change 1 ≤ idealValuation p A ↔ _
    rw [Eis.valuation_le_iff p A hp hp0, pow_one]
  constructor
  · intro h p hpI hpJ
    have hp := prime_mem_primes hpI
    have hp' := Ideal.isPrime_of_prime hp
    have hI := (criterion hp' hp.ne_zero I).mp hpI
    have hJ := (criterion hp' hp.ne_zero J).mp hpJ
    exact hp'.ne_top (top_le_iff.mp (h ▸ sup_le hI hJ))
  · intro h
    by_contra hn
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hn
    have hI := le_sup_left.trans hle
    have hp0 : p ≠ ⊥ := fun hzero => I.property (le_bot_iff.mp (hzero ▸ hI))
    exact h ((criterion hp.isPrime hp0 I).mpr hI)
      ((criterion hp.isPrime hp0 J).mpr (le_sup_right.trans hle))

private theorem primes_mul {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val) :
    primes K = primes I ∪ primes J := by
  simp only [primes, hK, normalizedFactors_mul I.property J.property, Multiset.toFinset_add]

private theorem eulerDensity_eq (I : NonzeroIdeal) :
    eulerDensity I = ∏ p ∈ primes I, (1 - (q p)⁻¹) := by
  unfold eulerDensity
  rw [finprod_eq_prod_of_mulSupport_subset (s := primes I)]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [ite_eq_left (mem_primes.mp hp)]
  · intro p hp
    by_contra hn
    exact hp (ite_eq_right (fun h => hn (mem_primes.mpr h)))

private theorem q_top : q (⊤ : Ideal Integer) = 1 := by
  rw [← show principal (1 : Integer) = ⊤ from Ideal.span_singleton_one, q_principal _ one_ne_zero]
  simp [normSquared]

private theorem q_prod (s : Finset (Ideal Integer)) (hn : ∀ p ∈ s, p ≠ ⊥) :
    q (∏ p ∈ s, p) = ∏ p ∈ s, q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, q_top]
  | @insert p s hp ih =>
    have hsn : ∀ a ∈ s, a ≠ (⊥ : Ideal Integer) :=
      fun a ha => hn a (Finset.mem_insert_of_mem ha)
    have hs0 : (∏ a ∈ s, a) ≠ (⊥ : Ideal Integer) := by
      apply Finset.prod_ne_zero_iff.mpr
      exact hsn
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    exact (q_mul ⟨p, hn p (Finset.mem_insert_self _ _)⟩ ⟨_, hs0⟩).trans
      (congrArg (q p * ·) (ih hsn))

private theorem prod_primes_eq (I : NonzeroIdeal) (hI : IsSquarefree I) :
    (∏ p ∈ primes I, p) = I.val := by
  have hn : (normalizedFactors I.val).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    simpa only [← valuation_count] using (show ∀ p, idealValuation p I ≤ 1 from hI)
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  simp only [primes, Multiset.toFinset_val, hn.dedup]
  exact associated_iff_eq.mp (prod_normalizedFactors I.property)

private theorem squarefree_of_le {I J : NonzeroIdeal} (hI : IsSquarefree I) (h : I.val ≤ J.val) :
    IsSquarefree J := by
  intro p
  have hd := (dvd_iff_normalizedFactors_le_normalizedFactors J.property I.property).mp
    (Ideal.dvd_iff_le.mpr h)
  simp only [valuation_count]
  exact (Multiset.count_le_of_le p hd).trans (by simpa only [← valuation_count] using (show ∀ p, idealValuation p I ≤ 1 from hI) p)

private theorem primes_symmDiff_prod (I J : NonzeroIdeal)
    (hI : IsSquarefree I) (hJ : IsSquarefree J) :
    squarefreeProduct I J =
      ∏ p ∈ (primes I \ primes J) ∪ (primes J \ primes I), p := by
  classical
  let s := (primes I \ primes J) ∪ (primes J \ primes I)
  have h (p : Ideal Integer) :
      ((idealValuation p I + idealValuation p J) % 2) =
        if p ∈ s then 1 else 0 := by
    have hpi := mem_primes (p := p) (I := I)
    have hpj := mem_primes (p := p) (I := J)
    have hI' : idealValuation p I = if p ∈ primes I then 1 else 0 := by
      split_ifs with hi
      · exact le_antisymm (hI p) (hpi.mp hi)
      · exact Nat.eq_zero_of_not_pos (hi ∘ hpi.mpr)
    have hJ' : idealValuation p J = if p ∈ primes J then 1 else 0 := by
      split_ifs with hj
      · exact le_antisymm (hJ p) (hpj.mp hj)
      · exact Nat.eq_zero_of_not_pos (hj ∘ hpj.mpr)
    rw [hI', hJ']
    by_cases hi : p ∈ primes I <;> by_cases hj : p ∈ primes J <;> simp [s, hi, hj]
  unfold squarefreeProduct
  simp_rw [h, pow_ite, pow_one, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset (s := s)]
  · exact Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
  · intro p hp
    by_contra hn
    exact hp (ite_eq_right hn)

private theorem ratio_squarefree (I J : NonzeroIdeal) (hI : IsSquarefree I) (hJ : IsSquarefree J) :
    Real.sqrt (q I.val / (q (squarefreeProduct I J) * q J.val)) =
      ∏ p ∈ primes J, if p ∈ primes I then 1 else (q p)⁻¹ := by
  classical
  let s := primes I
  let t := primes J
  let A := ∏ p ∈ s \ t, q p
  let B := ∏ p ∈ t \ s, q p
  let C := ∏ p ∈ s ∩ t, q p
  have hs (p : Ideal Integer) (hp : p ∈ s) := (prime_mem_primes hp).ne_zero
  have ht (p : Ideal Integer) (hp : p ∈ t) := (prime_mem_primes hp).ne_zero
  have hqi : q I.val = A * C := by
    rw [← prod_primes_eq I hI, q_prod _ hs]
    have h := Finset.prod_sdiff (f := q) (Finset.inter_subset_left (s₁ := s) (s₂ := t))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hqj : q J.val = B * C := by
    rw [← prod_primes_eq J hJ, q_prod _ ht]
    have h := Finset.prod_sdiff (f := q) (Finset.inter_subset_left (s₁ := t) (s₂ := s))
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm t s] at h
    exact h.symm
  have hdis : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hqp : q (squarefreeProduct I J) = A * B := by
    rw [primes_symmDiff_prod I J hI hJ, q_prod, Finset.prod_union hdis]
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hs p (Finset.mem_sdiff.mp hp).1
    · exact ht p (Finset.mem_sdiff.mp hp).1
  have hq (p : Ideal Integer) (hp : p ≠ ⊥) : 0 < q p := q_pos ⟨p, hp⟩
  have hA : 0 < A := Finset.prod_pos fun p hp => hq p (hs p (Finset.mem_sdiff.mp hp).1)
  have hB : 0 < B := Finset.prod_pos fun p hp => hq p (ht p (Finset.mem_sdiff.mp hp).1)
  have hC : 0 < C := Finset.prod_pos fun p hp => hq p (hs p (Finset.mem_inter.mp hp).1)
  rw [hqi, hqj, hqp, show A * C / (A * B * (B * C)) = (B⁻¹) ^ 2 by
    field_simp [hA.ne', hB.ne', hC.ne']]
  rw [Real.sqrt_sq (by positivity : 0 ≤ B⁻¹)]
  change B⁻¹ = ∏ p ∈ t, if p ∈ s then 1 else (q p)⁻¹
  rw [show B = ∏ p ∈ t \ s, q p by rfl, ← Finset.prod_inv_distrib]
  simp only [Finset.sdiff_eq_filter, Finset.prod_filter, ite_not]

private theorem sum_over_squarefree_divisors (d : NonzeroIdeal) (hd : IsSquarefree d)
    (F : Finset (Ideal Integer) → ℝ) :
    (∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then F (primes e) else 0) =
      ∑ t ∈ (primes d).powerset, F t := by
  classical
  let s := primes d
  let T := s.powerset
  have sub (t : T) : t.val ⊆ s := Finset.mem_powerset.mp t.property
  have hp (t : T) : ∀ p ∈ t.val.val, Prime p := fun p hm =>
    prime_mem_primes (sub t (Finset.mem_def.mpr hm))
  let f (t : T) : NonzeroIdeal :=
    ⟨t.val.val.prod, t.val.val.prod_ne_zero_of_prime (hp t)⟩
  have hf (t : T) : normalizedFactors (f t).val = t.val.val :=
    normalizedFactors_prod_of_prime (hp t)
  have hprimes (t : T) : primes (f t) = t.val := by simp [primes, hf]
  have hdiv (t : T) : d.val ≤ (f t).val := by
    rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors
      (f t).property d.property, hf]
    exact (Finset.val_le_iff.mpr (sub t)).trans (Multiset.dedup_le _)
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hprimes a, ← hprimes b, h]
  let g (e : NonzeroIdeal) := if d.val ≤ e.val then F (primes e) else 0
  have hsupp : g.support ⊆ (T.attach.image f : Finset NonzeroIdeal) := by
    intro e he
    have hde : d.val ≤ e.val := by
      by_contra hn
      exact he (ite_eq_right hn)
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors e.property d.property).mp
      (Ideal.dvd_iff_le.mpr hde)
    let t : T := ⟨primes e, Finset.mem_powerset.mpr
      (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hle))⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, Subtype.ext ?_⟩
    change (primes e).val.prod = e.val
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using
      prod_primes_eq e (squarefree_of_le hd hde)
  change ∑ᶠ e, g e = _
  rw [finsum_eq_sum_of_support_subset g hsupp, Finset.sum_image (fun a _ b _ h => hinj h)]
  simp only [g, hdiv, ite_true, hprimes, Finset.sum_attach, T, s]

private theorem eulerDensity_mul {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val)
    (hc : Coprime I.val J.val) : eulerDensity K = eulerDensity I * eulerDensity J := by
  simp only [eulerDensity_eq, primes_mul hK,
    Finset.prod_union ((coprime_iff_disjoint_primes I J).mp hc)]

private theorem mobius_real (e : NonzeroIdeal) (he : IsSquarefree e) :
    (idealMobius e : ℝ) = (-1 : ℝ) ^ (primes e).card := by
  have hn : (normalizedFactors e.val).Nodup := Multiset.nodup_iff_count_le_one.mpr
    (fun p => (valuation_count p e).symm ▸ he p)
  have h := mobius_eq_factors e
  change idealMobius e = _ at h
  rw [h, ite_eq_left hn, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  exact (Multiset.toFinset_card_of_nodup hn).symm

theorem mainCoefficient : mainCoefficientStatement := by
  classical
  intro d bc bcd a hd ha hbcd hcop
  let f (p : Ideal Integer) : ℝ := if p ∈ primes a then 1 else (q p)⁻¹
  have hsum : (∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
      (idealMobius e : ℝ) * Real.sqrt (q a.val / (q (squarefreeProduct a e) * q e.val))
      else 0) =
      ∏ p ∈ primes d, (1 - f p) := by
    calc
      _ = ∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
          ∏ p ∈ primes e, -f p else 0 := by
        apply finsum_congr
        intro e
        split_ifs with h
        · have he := squarefree_of_le hd h
          rw [ratio_squarefree a e ha he, mobius_real e he]
          simp only [f, ← Finset.prod_const, ← Finset.prod_mul_distrib, neg_one_mul]
        · rfl
      _ = ∑ t ∈ (primes d).powerset, ∏ p ∈ t, -f p :=
        sum_over_squarefree_divisors d hd (fun t => ∏ p ∈ t, -f p)
      _ = _ := by
        simpa only [sub_eq_add_neg] using
          (Finset.prod_one_add (f := fun p => -f p) (primes d)).symm
  unfold dualCoefficient directCoefficient
  rw [hsum]
  by_cases h : Coprime a.val d.val
  · rw [ite_eq_left h, eulerDensity_mul hbcd hcop]
    congr 1
    rw [eulerDensity_eq]
    apply Finset.prod_congr rfl
    intro p hp
    rw [show f p = (q p)⁻¹ from ite_eq_right (fun hp' =>
      Finset.disjoint_left.mp ((coprime_iff_disjoint_primes a d).mp h) hp' hp)]
  · rw [ite_eq_right h]
    rw [coprime_iff_disjoint_primes, Finset.disjoint_left] at h
    push Not at h
    obtain ⟨p, hpa, hpd⟩ := h
    rw [Finset.prod_eq_zero hpd (show 1 - f p = 0 by simp [f, hpa]), mul_zero]

private theorem valuation_mul {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val)
    (p : Ideal Integer) : idealValuation p K = idealValuation p I + idealValuation p J := by
  simp only [valuation_count, hK, normalizedFactors_mul I.property J.property, Multiset.count_add]

private theorem columnFactors {S : Set (Ideal Integer)} {N : ℝ}
    {n₁ n₂ : SieveNormSpec.Band S N} {d b c bc : NonzeroIdeal}
    (hn : ColumnPair n₁ n₂ d b c) (hbc : bc.val = b.val * c.val) :
    IsSquarefree d ∧ Coprime bc.val d.val := by
  have hd : IsSquarefree d := by
    intro p
    have h := n₁.property.2.1 p
    rw [valuation_mul hn.1 p] at h
    exact (Nat.le_add_right _ _).trans h
  refine ⟨hd, (coprime_iff_disjoint_primes bc d).mpr ?_⟩
  rw [primes_mul hbc, Finset.disjoint_left]
  intro p hp hd'
  have hvd := mem_primes.mp hd'
  rcases Finset.mem_union.mp hp with hb | hc
  · have hvb := mem_primes.mp hb
    have h := n₁.property.2.1 p
    rw [valuation_mul hn.1 p] at h
    omega
  · have hvc := mem_primes.mp hc
    have h := n₂.property.2.1 p
    rw [valuation_mul hn.2.1 p] at h
    omega

theorem mainCancellation : mainCancellationStatement := by
  intro moduli S hS M N hN hNM W hW n₁ n₂ d b c bc bcd a hn hbc hbcd ha hK
  obtain ⟨hd, hcop⟩ := columnFactors hn hbc
  rw [mainCoefficient d bc bcd a hd ha hbcd hcop]
  unfold radialMain
  rw [radial_integrals_agree W hW]

open private mulIdeal quadratic_num_mul coprime_generators from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private ideal_odd lift_odd unit_of_coprime quadratic_sq_on_unit entry_zero_of_common_prime
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm

private theorem ideals_eq_of_valuation {I J : NonzeroIdeal}
    (h : ∀ p, idealValuation p I = idealValuation p J) : I = J := by
  apply Subtype.ext
  rw [← (Eis.prime_ideal_factorization I).2, ← (Eis.prime_ideal_factorization J).2]
  simp only [h]

private theorem valuation_prime_pow {p : Ideal Integer} (hp : Prime p) (k : ℕ)
    (r : Ideal Integer) :
    idealValuation r ⟨p ^ k, pow_ne_zero _ hp.ne_zero⟩ = if p = r then k else 0 := by
  classical
  rw [valuation_count]
  change (normalizedFactors (p ^ k)).count r = _
  rw [normalizedFactors_pow, normalizedFactors_irreducible hp.irreducible, normalize_eq,
    Multiset.nsmul_singleton, Multiset.count_replicate]

private def exponentProduct (s : Finset (Ideal Integer)) (h : ∀ p ∈ s, Prime p)
    (v : Ideal Integer → ℕ) : NonzeroIdeal :=
  ⟨∏ p ∈ s, p ^ v p,
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (h p hp).ne_zero⟩

private theorem valuation_exponentProduct (s : Finset (Ideal Integer))
    (h : ∀ p ∈ s, Prime p) (v : Ideal Integer → ℕ) (r : Ideal Integer) :
    idealValuation r (exponentProduct s h v) = if r ∈ s then v r else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [valuation_count]
    change (normalizedFactors (∏ p ∈ (∅ : Finset (Ideal Integer)), p ^ v p)).count r = _
    have htop : normalizedFactors (⊤ : Ideal Integer) = 0 := by
      rw [← Ideal.one_eq_top, normalizedFactors_one]
    simp [htop]
  | @insert p s hp ih =>
    have hs : ∀ a ∈ s, Prime a := fun a ha => h a (Finset.mem_insert_of_mem ha)
    have hp' := h p (Finset.mem_insert_self _ _)
    have he : (exponentProduct (insert p s) h v).val =
        (⟨p ^ v p, pow_ne_zero _ hp'.ne_zero⟩ : NonzeroIdeal).val *
          (exponentProduct s hs v).val := Finset.prod_insert hp
    rw [valuation_mul he, valuation_prime_pow hp', ih hs]
    by_cases hr : p = r
    · subst r
      simp [hp]
    · simp [hr, Ne.symm hr]

private def splitByExponent (I : NonzeroIdeal) (f : ℕ → ℕ) : NonzeroIdeal :=
  exponentProduct (primes I) (fun _ => prime_mem_primes) (fun p => f (idealValuation p I))

private theorem valuation_splitByExponent (I : NonzeroIdeal) (f : ℕ → ℕ) (hf : f 0 = 0)
    (p : Ideal Integer) : idealValuation p (splitByExponent I f) = f (idealValuation p I) := by
  classical
  unfold splitByExponent
  rw [valuation_exponentProduct]
  by_cases hp : p ∈ primes I
  · simp [hp]
  · rw [ite_eq_right hp, Nat.eq_zero_of_not_pos (hp ∘ mem_primes.mpr), hf]

private theorem squarefree_split_val (I : NonzeroIdeal) :
    (splitByExponent I (· % 2)).val = idealSquarefreePart I := by
  unfold splitByExponent exponentProduct idealSquarefreePart
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  by_contra hn
  have h0 := Nat.eq_zero_of_not_pos (hn ∘ mem_primes.mpr)
  exact hp (by simp [h0])

private abbrev SquarefreeIdeal := {I : NonzeroIdeal // IsSquarefree I}

private def joinSquare (p : SquarefreeIdeal × NonzeroIdeal) : NonzeroIdeal :=
  mulIdeal p.1.val (mulIdeal p.2 p.2)

private theorem valuation_joinSquare (p : SquarefreeIdeal × NonzeroIdeal) (r : Ideal Integer) :
    idealValuation r (joinSquare p) = idealValuation r p.1.val + 2 * idealValuation r p.2 := by
  have h₁ := valuation_mul (I := p.1.val) (J := mulIdeal p.2 p.2)
    (K := joinSquare p) rfl r
  have h₂ := valuation_mul (I := p.2) (J := p.2) (K := mulIdeal p.2 p.2) rfl r
  rw [h₁, h₂, two_mul]

private def squareDecomposition : (SquarefreeIdeal × NonzeroIdeal) ≃ NonzeroIdeal :=
  Equiv.ofBijective joinSquare ⟨by
    intro p p' h
    have hh (r : Ideal Integer) := congrArg (idealValuation r) h
    simp only [valuation_joinSquare] at hh
    have h₁ (r : Ideal Integer) : idealValuation r p.1.val = idealValuation r p'.1.val := by
      have hp : idealValuation r p.1.val ≤ 1 := p.1.property r
      have hp' : idealValuation r p'.1.val ≤ 1 := p'.1.property r
      have := hh r
      omega
    have h₂ (r : Ideal Integer) : idealValuation r p.2 = idealValuation r p'.2 := by
      have := hh r
      rw [h₁ r] at this
      omega
    exact Prod.ext (Subtype.ext (ideals_eq_of_valuation h₁)) (ideals_eq_of_valuation h₂)
  , fun I => by
    let a := splitByExponent I (· % 2)
    let l := splitByExponent I (· / 2)
    have ha : IsSquarefree a := by
      intro r
      rw [valuation_splitByExponent _ _ rfl]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    refine ⟨(⟨a, ha⟩, l), ideals_eq_of_valuation fun r => ?_⟩
    rw [valuation_joinSquare]
    change idealValuation r a + 2 * idealValuation r l = idealValuation r I
    rw [valuation_splitByExponent _ _ rfl, valuation_splitByExponent _ _ rfl]
    exact Nat.mod_add_div _ _⟩

private theorem squarefree_part_joinSquare (p : SquarefreeIdeal × NonzeroIdeal) :
    idealSquarefreePart (joinSquare p) = p.1.val.val := by
  rw [← squarefree_split_val, show splitByExponent (joinSquare p) (· % 2) = p.1.val from ?_]
  apply ideals_eq_of_valuation
  intro r
  rw [valuation_splitByExponent _ _ rfl, valuation_joinSquare]
  have hp : idealValuation r p.1.val ≤ 1 := p.1.property r
  omega

private theorem q_joinSquare (p : SquarefreeIdeal × NonzeroIdeal) :
    q (joinSquare p).val = q p.1.val.val * q p.2.val ^ 2 := by
  have h₁ := q_mul p.1.val (mulIdeal p.2 p.2)
  have h₂ := q_mul p.2 p.2
  change q (joinSquare p).val = q p.1.val.val * q (mulIdeal p.2 p.2).val at h₁
  change q (mulIdeal p.2 p.2).val = q p.2.val * q p.2.val at h₂
  rw [h₁, h₂, pow_two]

private theorem good_mul_left {S : Set (Ideal Integer)} {I J K : NonzeroIdeal}
    (h : K.val = I.val * J.val) (hK : IsGood S K.val) : IsGood S I.val :=
  fun p hp hi => hK p hp ((h ▸ Ideal.mul_le_left).trans hi)

private theorem good_mul_right {S : Set (Ideal Integer)} {I J K : NonzeroIdeal}
    (h : K.val = I.val * J.val) (hK : IsGood S K.val) : IsGood S J.val :=
  fun p hp hj => hK p hp ((h ▸ Ideal.mul_le_right).trans hj)

private theorem pairCharacter_mul {b c : NonzeroIdeal}
    (hb : QuadraticGaussSpec.oddIdeal b) (hc : QuadraticGaussSpec.oddIdeal c)
    (I J : NonzeroIdeal) :
    pairCharacter b c (mulIdeal I J) = pairCharacter b c I * pairCharacter b c J := by
  unfold pairCharacter
  rw [Eis.normalized_generator_mul I J (mulIdeal I J) rfl,
    quadratic_num_mul b hb, quadratic_num_mul c hc, mul_mul_mul_comm]

private theorem pairCharacter_sq {moduli S} (hS : ValidExclusions moduli S)
    {b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val) (l : NonzeroIdeal) :
    pairCharacter b c l ^ 2 =
      if Coprime l.val b.val ∧ Coprime l.val c.val then 1 else 0 := by
  unfold pairCharacter
  by_cases h₁ : Coprime l.val b.val <;> by_cases h₂ : Coprime l.val c.val
  · have h₁' : Coprime b.val l.val := by simpa only [Coprime, sup_comm] using h₁
    have h₂' : Coprime c.val l.val := by simpa only [Coprime, sup_comm] using h₂
    rw [ite_eq_left ⟨h₁, h₂⟩, mul_pow,
      quadratic_sq_on_unit hS hb _ (unit_of_coprime h₁'),
      quadratic_sq_on_unit hS hc _ (unit_of_coprime h₂'), one_mul]
  · have h₂' : ¬ Coprime c.val l.val := by simpa only [Coprime, sup_comm] using h₂
    rw [entry_zero_of_common_prime hS hc h₂']
    simp [h₂]
  all_goals
    have h₁' : ¬ Coprime b.val l.val := by simpa only [Coprime, sup_comm] using h₁
    rw [entry_zero_of_common_prime hS hb h₁']
    simp [h₁]

private theorem coprime_joinSquare (p : SquarefreeIdeal × NonzeroIdeal) (d : NonzeroIdeal) :
    Coprime (joinSquare p).val d.val ↔ Coprime p.1.val.val d.val ∧ Coprime p.2.val d.val := by
  change Coprime (p.1.val.val * (p.2.val * p.2.val)) d.val ↔ _
  simp only [Coprime, ← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_left_iff, and_self]

private theorem removed_finite (W : ℝ → ℝ) (hW : IsWeight W) {M : ℝ} (hM : 0 < M)
    (K : ℝ) (d b c : NonzeroIdeal) :
    (fun m : NonzeroIdeal => if Coprime m.val d.val ∧ q (idealSquarefreePart m) ≤ K then
      (W (q m.val / M) : ℂ) * pairCharacter b c m else 0).HasFiniteSupport := by
  apply (ZCount.ideals_up_to_finite (3 * M)).subset
  intro m hm
  have hw : W (q m.val / M) ≠ 0 := by
    intro hw
    exact hm (by simp [hw])
  exact (div_le_iff₀ hM).mp (hW.2.1 hw).2

theorem removedKernel : removedKernelStatement := by
  classical
  intro moduli S hS M N hN hNM W hW n₁ n₂ d b c hn
  let K := squarefreeCutoff M N
  let F (m : NonzeroIdeal) :=
    if Coprime m.val d.val ∧ q (idealSquarefreePart m) ≤ K then
      (W (q m.val / M) : ℂ) * pairCharacter b c m else 0
  let G (a l : NonzeroIdeal) :=
    if Coprime l.val (b.val * c.val * d.val) then (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0
  have hM : 0 < M := by linarith
  have hb := good_mul_right hn.1 n₁.property.1
  have hc := good_mul_right hn.2.1 n₂.property.1
  have hpoint (p : SquarefreeIdeal × NonzeroIdeal) :
      F (squareDecomposition p) =
        if q p.1.val.val ≤ K ∧ Coprime p.1.val.val d.val then
          pairCharacter b c p.1.val * G p.1.val p.2 else 0 := by
    change F (joinSquare p) = _
    dsimp only [F]
    rw [coprime_joinSquare, squarefree_part_joinSquare, q_joinSquare]
    rw [show pairCharacter b c (joinSquare p) =
      pairCharacter b c p.1.val * pairCharacter b c p.2 ^ 2 by
        simp only [joinSquare, pairCharacter_mul (ideal_odd hS hb) (ideal_odd hS hc), pow_two]]
    rw [pairCharacter_sq hS hb hc]
    simp only [G, Coprime, ← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff] at *
    split_ifs
    all_goals first | (exfalso; tauto) | ring
  change (∑ᶠ m, F m) =
    ∑ᶠ a : NonzeroIdeal, if IsSquarefree a ∧ q a.val ≤ K ∧ Coprime a.val d.val then
      pairCharacter b c a * ∑ᶠ l, G a l else 0
  rw [← finsum_comp_equiv squareDecomposition (f := F),
    finsum_curry _ ((removed_finite W hW hM K d b c).preimage
      squareDecomposition.injective.injOn)]
  change (∑ᶠ a : SquarefreeIdeal, ∑ᶠ l : NonzeroIdeal, F (squareDecomposition (a, l))) = _
  have hpoint' (a : SquarefreeIdeal) (l : NonzeroIdeal) :
      F (squareDecomposition (a, l)) =
        if q a.val.val ≤ K ∧ Coprime a.val.val d.val then
          pairCharacter b c a.val * G a.val l else 0 := hpoint (a, l)
  simp_rw [hpoint']
  have hsub := finsum_subtype_eq_finsum_cond
    (f := fun a : NonzeroIdeal =>
      if q a.val ≤ K ∧ Coprime a.val d.val then pairCharacter b c a * ∑ᶠ l, G a l else 0)
    IsSquarefree
  calc
    _ = ∑ᶠ a : SquarefreeIdeal, if q a.val.val ≤ K ∧ Coprime a.val.val d.val then
          pairCharacter b c a.val * ∑ᶠ l, G a.val l else 0 := by
      apply finsum_congr
      intro a
      split_ifs with ha
      · rw [← mul_finsum]
      · simp
    _ = _ := by
      rw [hsub]
      apply finsum_congr
      intro a
      rw [finsum_eq_dif]
      split_ifs <;> tauto

open private char_ne_two prime_symbol_eq crt_representatives generator_mem norm_factor
  quadratic_den_mul quadraticGauss_mul quadraticGauss_unit idealOfFactors factor_insert
  factor_coprime factor_odd from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private phase_add phase_integral generator_embedding_ne_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private abbrev QuotientRing (I : NonzeroIdeal) := Integer ⧸ I.val
private abbrev mkResidue (I : NonzeroIdeal) := Ideal.Quotient.mk I.val

private def linearGauss (I : NonzeroIdeal) (t : Integer) : ℂ :=
  (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
    ∑ᶠ x : QuotientRing I, quadraticSymbol I (Quotient.out x) *
      residuePhase I (mkResidue I t * x)

attribute [local instance] Ideal.Quotient.field in
private theorem linearGauss_prime (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (ho : QuadraticGaussSpec.oddIdeal P) (t : Integer) :
    linearGauss P t = quadraticSymbol P t * QuadraticGaussSpec.quadraticGauss P := by
  letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
  letI : Finite (QuotientRing P) := Symbols.finite_residue P
  letI : Fintype (QuotientRing P) := Fintype.ofFinite _
  simp only [linearGauss, QuadraticGaussSpec.quadraticGauss, finsum_eq_sum_of_fintype,
    prime_symbol_eq P hP ho, Ideal.Quotient.mk_out]
  rw [mul_left_comm]
  congr 1
  let F := QuotientRing P
  let a : F := mkResidue P t
  let C (x : F) : ℂ := (quadraticChar F x : ℂ)
  let ψ := residuePhase P
  change ∑ x : F, C x * ψ (a * x) = C a * ∑ x : F, C x * ψ x
  by_cases ha : a = 0
  · have hsum : ∑ x : F, C x = 0 := by
      unfold C
      rw [← Int.cast_sum, quadraticChar_sum_zero (char_ne_two hP ho), Int.cast_zero]
    rw [ha]
    simp only [zero_mul, show C 0 = 0 by simp [C], ← Finset.sum_mul, hsum]
  · have hm (x : F) : C (a * x) = C a * C x := by
      unfold C
      rw [map_mul, Int.cast_mul]
    have hCa : C a * C a = 1 := by
      simpa only [C, pow_two, Int.cast_mul, Int.cast_one] using
        congrArg (Int.cast : ℤ → ℂ) (quadraticChar_sq_one ha)
    let e : F ≃ F := Equiv.mulLeft₀ a ha
    calc
      _ = ∑ x : F, C a * (C (e x) * ψ (e x)) := by
        apply Finset.sum_congr rfl
        intro x _
        change C x * ψ (a * x) = C a * (C (a * x) * ψ (a * x))
        rw [hm, ← mul_assoc, ← mul_assoc, hCa, one_mul]
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (C a * ·) (e.sum_comp (fun x => C x * ψ x))

private theorem linearGauss_mul (B C : NonzeroIdeal)
    (hB : QuadraticGaussSpec.oddIdeal B) (hC : QuadraticGaussSpec.oddIdeal C)
    (hc : Coprime B.val C.val) (t : Integer) :
    linearGauss (mulIdeal B C) t =
      (quadraticSymbol B (normalizedGenerator C) * quadraticSymbol C (normalizedGenerator B)) *
        (linearGauss B t * linearGauss C t) := by
  letI : Fintype (QuotientRing B) := @Fintype.ofFinite _ (Symbols.finite_residue B)
  letI : Fintype (QuotientRing C) := @Fintype.ofFinite _ (Symbols.finite_residue C)
  letI : Fintype (QuotientRing (mulIdeal B C)) := @Fintype.ofFinite _ (Symbols.finite_residue _)
  obtain ⟨e, he⟩ := crt_representatives B C hc
  unfold linearGauss
  simp only [finsum_eq_sum_of_fintype]
  rw [norm_factor]
  rw [show ∀ a b c d f : ℂ, f * ((a * b) * (c * d)) = (a * c) * (f * (b * d)) by
    intros; ring]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  let a := Quotient.out x.1
  let b := Quotient.out x.2
  let r := normalizedGenerator C * a + normalizedGenerator B * b
  have hr : mkResidue (mulIdeal B C) r = e x := (he x).symm
  have ha : mkResidue B a = x.1 := Ideal.Quotient.mk_out _
  have hb : mkResidue C b = x.2 := Ideal.Quotient.mk_out _
  have hqb : mkResidue B r = mkResidue B (normalizedGenerator C * a) := by
    simp [r, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem B)]
  have hqc : mkResidue C r = mkResidue C (normalizedGenerator B * b) := by
    simp [r, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem C)]
  have hphase : residuePhase (mulIdeal B C) (mkResidue (mulIdeal B C) t * e x) =
      residuePhase B (mkResidue B t * x.1) * residuePhase C (mkResidue C t * x.2) := by
    rw [← hr, ← ha, ← hb, ← map_mul, ← map_mul, ← map_mul,
      Symbols.residue_phase_mk, Symbols.residue_phase_mk, Symbols.residue_phase_mk, ← phase_add]
    congr 1
    rw [Eis.normalized_generator_mul B C (mulIdeal B C) rfl]
    simp only [r, map_add, map_mul]
    field_simp [generator_embedding_ne_zero B, generator_embedding_ne_zero C]
  rw [show quadraticSymbol (mulIdeal B C) (Quotient.out (e x)) =
    quadraticSymbol (mulIdeal B C) r from Symbols.symbol_mk_eq 2 (mulIdeal B C) 1 _ _
      ((Ideal.Quotient.mk_out _).trans hr.symm)]
  rw [quadratic_den_mul, hphase,
    show quadraticSymbol B r = quadraticSymbol B (normalizedGenerator C * a) from
      Symbols.symbol_mk_eq 2 B 1 _ _ hqb,
    show quadraticSymbol C r = quadraticSymbol C (normalizedGenerator B * b) from
      Symbols.symbol_mk_eq 2 C 1 _ _ hqc,
    quadratic_num_mul B hB, quadratic_num_mul C hC]
  change (quadraticSymbol B (normalizedGenerator C) * quadraticSymbol B a) *
      (quadraticSymbol C (normalizedGenerator B) * quadraticSymbol C b) *
        (residuePhase B (mkResidue B t * x.1) * residuePhase C (mkResidue C t * x.2)) =
    (quadraticSymbol B (normalizedGenerator C) * quadraticSymbol C (normalizedGenerator B)) *
      ((quadraticSymbol B a * residuePhase B (mkResidue B t * x.1)) *
        (quadraticSymbol C b * residuePhase C (mkResidue C t * x.2)))
  ring

private theorem linearGauss_unit (I : NonzeroIdeal) (hI : I.val = ⊤) (t : Integer) :
    linearGauss I t = 1 := by
  haveI : Subsingleton (QuotientRing I) := by
    unfold QuotientRing
    rw [hI]
    infer_instance
  have hzero (x : QuotientRing I) : x = 0 := Subsingleton.elim _ _
  unfold linearGauss
  simp only [hzero ((mkResidue I) t), zero_mul]
  have hq : (idealNorm I : ℝ) = 1 := by
    change q I.val = 1
    rw [hI, q_top]
  rw [hq, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, finsum_eq_single _ 0]
  · rw [show quadraticSymbol I (Quotient.out (0 : QuotientRing I)) = 1 from
      Symbols.symbol_unit_denominator 2 I 1 _ hI]
    have h : residuePhase I 0 = 1 := by
      simpa only [map_zero] using (Symbols.residue_phase_mk I 0).trans
        (by simpa only [map_zero, zero_div] using phase_integral 0)
    rw [h, mul_one]
  · intro i hi
    exact False.elim (hi (hzero _))

private theorem linearGauss_eval (I : NonzeroIdeal) (s : Finset NonzeroIdeal)
    (h : QuadraticGaussSpec.OddPrimeFactors I s) (t : Integer) :
    linearGauss I t = quadraticSymbol I t * QuadraticGaussSpec.quadraticGauss I := by
  have he : I = idealOfFactors s := Subtype.ext h.2
  rw [he]
  have hpr := h.1
  clear h he I
  induction s using Finset.induction_on with
  | empty =>
    have he : (idealOfFactors ∅).val = ⊤ := by simp [idealOfFactors, Ideal.one_eq_top]
    rw [linearGauss_unit _ he, quadraticGauss_unit _ he]
    rw [mul_one]
    exact (Symbols.symbol_unit_denominator 2 (idealOfFactors ∅) 1 t he).symm
  | @insert P s hP ih =>
    have hp := hpr P (Finset.mem_insert_self _ _)
    have hs (Q : NonzeroIdeal) (hq : Q ∈ s) :=
      hpr Q (Finset.mem_insert_of_mem hq)
    let B := idealOfFactors s
    have hb := factor_odd s (fun Q hq => (hs Q hq).2)
    have hc := factor_coprime P s hp.1 hP (fun Q hq => (hs Q hq).1)
    have hind := ih hs
    rw [factor_insert hP, linearGauss_mul P B hp.2 hb hc, linearGauss_prime P hp.1 hp.2,
      hind, quadraticGauss_mul P B hp.2 hb hc, quadratic_den_mul]
    ring

open private sixUnits sixUnits_spec principal_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private sixUnits_inj from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem generator_times_unit (I : NonzeroIdeal) (u : Integerˣ) :
    principal (normalizedGenerator I * u) = I.val := by
  rw [principal_mul, principal_generator, show principal (u : Integer) = ⊤ from
    Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top, mul_one]

private def idealGenerators : (NonzeroIdeal × Fin 6) ≃ {x : Integer // x ≠ 0} := by
  have hu (i : Fin 6) : IsUnit (sixUnits i) := (sixUnits_spec _).2 ⟨i, rfl⟩
  let f (p : NonzeroIdeal × Fin 6) : {x : Integer // x ≠ 0} :=
    ⟨normalizedGenerator p.1 * sixUnits p.2, mul_ne_zero (generator_ne_zero _) (hu _).ne_zero⟩
  have hgen (p : NonzeroIdeal × Fin 6) : principal (f p).val = p.1.val := by
    obtain ⟨u, he⟩ := hu p.2
    change principal (normalizedGenerator p.1 * sixUnits p.2) = _
    rw [← he, generator_times_unit]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p p' h
    have he := congrArg Subtype.val h
    have hI : p.1 = p'.1 := Subtype.ext ((hgen p).symm.trans ((congrArg principal he).trans (hgen p')))
    change normalizedGenerator p.1 * sixUnits p.2 =
      normalizedGenerator p'.1 * sixUnits p'.2 at he
    rw [← hI] at he
    exact Prod.ext hI (sixUnits_inj (mul_left_cancel₀ (generator_ne_zero _) he))
  · intro x
    let I : NonzeroIdeal := ⟨principal x.val, (principal_nonzero _).mpr x.property⟩
    obtain ⟨u, he⟩ := Ideal.span_singleton_eq_span_singleton.mp (principal_generator I)
    obtain ⟨i, hi⟩ := (sixUnits_spec (u : Integer)).1 u.isUnit
    exact ⟨(I, i), Subtype.ext ((congrArg (normalizedGenerator I * ·) hi).trans he)⟩

private theorem idealGenerators_norm (p : NonzeroIdeal × Fin 6) :
    normSquared (embedding (idealGenerators p).val) = q p.1.val := by
  change normSquared (embedding (normalizedGenerator p.1 * sixUnits p.2)) = _
  let u := ((sixUnits_spec (sixUnits p.2)).2 ⟨p.2, rfl⟩).unit
  change normSquared (embedding (normalizedGenerator p.1 * sixUnits p.2)) = _
  have hu : (↑u : Integer) = sixUnits p.2 := IsUnit.unit_spec _
  rw [← hu, ← q_principal _ (mul_ne_zero (generator_ne_zero _) u.isUnit.ne_zero),
    generator_times_unit]

private theorem ideal_sum_transport (F : Integer → ℂ) (G : NonzeroIdeal → ℂ)
    (hs : Summable F) (he : ∀ p, F (idealGenerators p).val = G p.1) :
    Summable G ∧ (∑' x : Integer, F x) = F 0 + (6 : ℂ) * ∑' I, G I := by
  have hsub := hs.comp_injective
    (i := fun x : {x : Integer // x ≠ 0} => x.val) Subtype.val_injective
  have hprod := idealGenerators.summable_iff.mpr hsub
  have hprod' : Summable (fun p : NonzeroIdeal × Fin 6 => G p.1) := by
    convert hprod using 1
    exact funext (fun p => (he p).symm)
  have hI := hprod'.comp_injective (i := fun I => (I, (0 : Fin 6)))
    (fun _ _ h => congrArg Prod.fst h)
  refine ⟨hI, ?_⟩
  rw [hs.tsum_eq_add_tsum_ite 0]
  rw [show (fun x : Integer => if x = 0 then 0 else F x) =
    {x : Integer | x ≠ 0}.indicator F by
      funext x
      by_cases hx : x = 0 <;> simp [hx], ← tsum_subtype]
  change F 0 + (∑' x : {x : Integer // x ≠ 0}, F x.val) = _
  rw [← idealGenerators.tsum_eq (fun x => F x.val)]
  simp_rw [he]
  rw [hprod'.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [tsum_mul_left]
  norm_num

private theorem isSquarefree_mul {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val)
    (hI : IsSquarefree I) (hJ : IsSquarefree J) (hc : Coprime I.val J.val) :
    IsSquarefree K := by
  intro p
  rw [valuation_mul hK]
  have hd := Finset.disjoint_left.mp ((coprime_iff_disjoint_primes I J).mp hc)
  by_cases hp : p ∈ primes I
  · rw [Nat.eq_zero_of_not_pos (fun h => hd hp (mem_primes.mpr h)), add_zero]
    exact hI p
  · rw [Nat.eq_zero_of_not_pos (hp ∘ mem_primes.mpr), zero_add]
    exact hJ p

private theorem gauss_columns {moduli S N} (hS : ValidExclusions moduli S)
    {n₁ n₂ : SieveNormSpec.Band S N} {d b c : NonzeroIdeal}
    (hn : ColumnPair n₁ n₂ d b c) :
    let I := mulIdeal b c
    IsGood S I.val ∧ I.val ≠ ⊤ ∧
      ∃ s : Finset NonzeroIdeal, QuadraticGaussSpec.OddPrimeFactors I s ∧
        QuadraticGaussSpec.quadraticGauss I = 1 := by
  intro I
  have hd := good_mul_left hn.1 n₁.property.1
  have hb := good_mul_right hn.1 n₁.property.1
  have hc := good_mul_right hn.2.1 n₂.property.1
  have hg : IsGood S I.val := by
    intro p hp hle
    exact ((hS.2.2.1 p hp).2.mul_le.mp hle).elim (hb p hp) (hc p hp)
  refine ⟨hg, ?_, ?_⟩
  · intro he
    have hb' : b.val = ⊤ := top_unique (he ▸ Ideal.mul_le_left)
    have hc' : c.val = ⊤ := top_unique (he ▸ Ideal.mul_le_right)
    exact hn.2.2.2.1 (Subtype.ext (hb'.trans hc'.symm))
  have hsb : IsSquarefree b := squarefree_of_le n₁.property.2.1 (hn.1 ▸ Ideal.mul_le_right)
  have hsc : IsSquarefree c := squarefree_of_le n₂.property.2.1 (hn.2.1 ▸ Ideal.mul_le_right)
  have hsI : IsSquarefree I := isSquarefree_mul (I := b) (J := c) (K := I) rfl hsb hsc hn.2.2.1
  have hnI : Squarefree I.val := (squarefree_iff_nodup_normalizedFactors I.property).mpr
    (Multiset.nodup_iff_count_le_one.mpr fun p => (valuation_count p I).symm ▸ hsI p)
  obtain ⟨s, hs⟩ := ZQuadratic.oddPrimeFactors_of_squarefree I (ideal_odd hS hg) hnI
  refine ⟨s, hs, ?_⟩
  have hres := hn.2.2.2.2
  rw [Eis.normalized_generator_mul d b n₁.val hn.1,
    Eis.normalized_generator_mul d c n₂.val hn.2.1, map_mul, map_mul] at hres
  have hod := lift_odd hS hd
  have hu := QuadraticFormula.square_subgroup.1 (normalizedGenerator d) |>.mp hod
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hres
  have hres' := u.isUnit.mul_left_cancel hres
  have hsq :
      QuadraticSpec.residue 4 (normalizedGenerator I) =
        QuadraticSpec.residue 4 (1 * (normalizedGenerator b) ^ 2) := by
    rw [Eis.normalized_generator_mul b c I rfl, map_mul, map_mul, map_one,
      one_mul, map_pow, ← hres', pow_two]
  rw [← ZQuadratic.gauss I s hs,
    QuadraticFormula.invariance.1 _ _ (generator_ne_zero I)
      (mul_ne_zero one_ne_zero (pow_ne_zero _ (generator_ne_zero b))) (lift_odd hS hg)
      ?_ hsq,
    QuadraticFormula.invariance.2 1 (normalizedGenerator b) one_ne_zero
      (by simp [QuadraticSpec.odd]) (lift_odd hS hb)]
  · exact QuadraticFormula.table.1
  · simp only [QuadraticSpec.odd, one_mul, map_pow]
    exact (lift_odd hS hb).pow _

private def cosetEquiv (I : NonzeroIdeal) : (QuotientRing I × Integer) ≃ Integer := by
  let f (p : QuotientRing I × Integer) := Quotient.out p.1 + normalizedGenerator I * p.2
  have hf (p : QuotientRing I × Integer) : mkResidue I (f p) = p.1 := by
    simp [f, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem I)]
  apply Equiv.ofBijective f
  constructor
  · intro p p' hp
    have h₁ := (hf p).symm.trans ((congrArg (mkResidue I) hp).trans (hf p'))
    have h₂ := add_left_cancel (a := Quotient.out p'.1)
      (show Quotient.out p'.1 + normalizedGenerator I * p.2 =
          Quotient.out p'.1 + normalizedGenerator I * p'.2 from by
        simpa only [f, h₁] using hp)
    exact Prod.ext h₁ (mul_left_cancel₀ (generator_ne_zero I) h₂)
  · intro z
    have he : mkResidue I z = mkResidue I (Quotient.out (mkResidue I z)) :=
      (Ideal.Quotient.mk_out _).symm
    have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he
    have hmem : z - Quotient.out (mkResidue I z) ∈ principal (normalizedGenerator I) :=
      (principal_generator I).symm ▸ hm
    obtain ⟨k, hk⟩ := (principal_mem _ _).mp hmem
    refine ⟨(mkResidue I z, k), ?_⟩
    change Quotient.out (mkResidue I z) + normalizedGenerator I * k = z
    rw [← hk]
    ring

private theorem q_generator (I : NonzeroIdeal) :
    q I.val = normSquared (embedding (normalizedGenerator I)) :=
  (congrArg q (principal_generator I)).symm.trans (q_principal _ (generator_ne_zero I))

private theorem class_phase (I : NonzeroIdeal) (x : QuotientRing I) (h : Integer) :
    phase (embedding (Quotient.out x) *
      ((embedding (normalizedGenerator I))⁻¹ * embedding h)) =
    residuePhase I (mkResidue I h * x) := by
  rw [← Ideal.Quotient.mk_out x, ← map_mul, Symbols.residue_phase_mk, map_mul]
  rw [Ideal.Quotient.mk_out, div_eq_mul_inv]
  ring

private theorem scaled_sq_norm (I : NonzeroIdeal) {A : ℝ} (hA : 0 < A) (h : Integer) :
    normSquared ((Real.sqrt A)⁻¹⁻¹ •
      ((embedding (normalizedGenerator I))⁻¹ * embedding h)) =
      A * normSquared (embedding h) / q I.val := by
  rw [inv_inv, q_generator, normSquared, normSquared, normSquared, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_mul, norm_inv,
    mul_pow, mul_pow, Real.sq_sqrt hA.le, inv_pow]
  ring

/-- Poisson summation with a quadratic character, before discarding units
or imposing a further coprimality condition. -/
private theorem lattice_quadratic_poisson (W : ℝ → ℝ) (hW : IsWeight W)
    (I : NonzeroIdeal) (s : Finset NonzeroIdeal) (hs : QuadraticGaussSpec.OddPrimeFactors I s)
    {A : ℝ} (hA : 0 < A) :
    (Summable fun h : Integer => ‖dualWeight W (A * normSquared (embedding h) / q I.val)‖) ∧
    (∑' x : Integer,
      quadraticSymbol I x * (W (normSquared (embedding x) / A) : ℂ)) =
      (A / Real.sqrt (q I.val) : ℝ) •
        (QuadraticGaussSpec.quadraticGauss I *
          ∑' h : Integer, quadraticSymbol I h *
            dualWeight W (A * normSquared (embedding h) / q I.val)) := by
  obtain ⟨f, hf⟩ := weight_schwartz W hW
  have hfeq : (⇑f : ℂ → ℂ) = fun z => (W (normSquared z) : ℂ) := funext hf
  obtain ⟨g, hg, hr, _⟩ := Radial.transform (fun t => (W t : ℂ)) f hf
  let B := embedding (normalizedGenerator I)
  have hphase (x : QuotientRing I) (h : Integer) :
      phase (embedding (Quotient.out x) * (B⁻¹ * embedding h)) =
        residuePhase I (mkResidue I h * x) := class_phase I x h
  let r := (Real.sqrt A)⁻¹
  have hrpos : 0 < r := by positivity
  have qI : normSquared B = q I.val := (q_generator I).symm
  have hr2 : r ^ 2 = A⁻¹ := by
    rw [show r = (Real.sqrt A)⁻¹ by rfl, inv_pow, Real.sq_sqrt hA.le]
  have hquad (z : ℂ) : f (r • z) = (W (normSquared z / A) : ℂ) := by
    rw [hf]
    congr 2
    rw [normSquared, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, mul_pow, hr2, normSquared]
    ring
  have hdual (h : Integer) :
      fourier f (r⁻¹ • (B⁻¹ * embedding h)) =
        dualWeight W (A * normSquared (embedding h) / q I.val) := by
    rw [hr, scaled_sq_norm I hA, dualWeight, hfeq]
  have hnorm := (Poisson.dilatedClass B (generator_embedding_ne_zero I) f 0 r hrpos).2.1
  have hpzero : phase (0 : ℂ) = 1 := by simpa only [map_zero] using phase_integral 0
  simp only [zero_mul, hpzero, mul_one, hdual] at hnorm
  refine ⟨hnorm, ?_⟩
  letI : Finite (QuotientRing I) := Symbols.finite_residue I
  letI : Fintype (QuotientRing I) := Fintype.ofFinite _
  let e := cosetEquiv I
  let S (h : Integer) := dualWeight W (A * normSquared (embedding h) / q I.val)
  let c (x : QuotientRing I) := quadraticSymbol I (Quotient.out x)
  have hS (x : QuotientRing I) :
      Summable (fun h : Integer => c x * (S h * residuePhase I (mkResidue I h * x))) := by
    have := (Poisson.dilatedClass B (generator_embedding_ne_zero I) f
      (embedding (Quotient.out x)) r hrpos).2.1
    simp only [hdual, hphase] at this
    exact this.of_norm.mul_left (c x)
  have hclass (x : QuotientRing I) :
      (∑' n : Integer, f (r • (embedding (Quotient.out x) + B * embedding n))) =
      (A / q I.val : ℝ) • (∑' h : Integer, S h * residuePhase I (mkResidue I h * x)) := by
    have h := (Poisson.dilatedClass B (generator_embedding_ne_zero I) f
      (embedding (Quotient.out x)) r hrpos).2.2
    rw [qI, hr2, show (q I.val * A⁻¹)⁻¹ = A / q I.val by field_simp [(q_pos I).ne', hA.ne']] at h
    simpa only [hdual, hphase] using h
  have hsum : Summable (fun p : QuotientRing I × Integer =>
      c p.1 * f (r • (embedding (Quotient.out p.1) + B * embedding p.2))) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun x => ?_, Summable.of_finite⟩
    simpa only [norm_mul] using ((Poisson.dilatedClass B (generator_embedding_ne_zero I) f
      (embedding (Quotient.out x)) r hrpos).1.mul_left ‖c x‖)
  have hchange (p : QuotientRing I × Integer) :
      quadraticSymbol I (e p) * (W (normSquared (embedding (e p)) / A) : ℂ) =
        c p.1 * f (r • (embedding (Quotient.out p.1) + B * embedding p.2)) := by
    rw [hquad]
    have he : e p = Quotient.out p.1 + normalizedGenerator I * p.2 := rfl
    have hsame : mkResidue I (e p) = mkResidue I (Quotient.out p.1) := by
      rw [he]
      simp [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem I)]
    rw [show quadraticSymbol I (e p) = c p.1 from
      Symbols.symbol_mk_eq 2 I 1 _ _ hsame, he, map_add, map_mul]
  rw [← e.tsum_eq, tsum_congr hchange, hsum.tsum_prod, tsum_fintype]
  simp_rw [tsum_mul_left, hclass, Complex.real_smul]
  simp_rw [mul_left_comm (c _)]
  rw [← Finset.mul_sum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun x _ => hS x)]
  have hfinite (h : Integer) :
      (∑ x : QuotientRing I, c x * (S h * residuePhase I (mkResidue I h * x))) =
        S h * ((Real.sqrt (q I.val) : ℂ) * linearGauss I h) := by
    unfold linearGauss
    simp only [finsum_eq_sum_of_fintype]
    change _ = S h * ((Real.sqrt (q I.val) : ℂ) *
      ((Real.sqrt (q I.val) : ℂ)⁻¹ * _))
    have hn : (Real.sqrt (q I.val) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (q_pos I)).ne'
    rw [← mul_assoc (Real.sqrt (q I.val) : ℂ) _, mul_inv_cancel₀ hn, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [hfinite, linearGauss_eval I s hs, show ∀ h : Integer,
    S h * ((Real.sqrt (q I.val) : ℂ) * (quadraticSymbol I h * QuadraticGaussSpec.quadraticGauss I)) =
      ((Real.sqrt (q I.val) : ℂ) * QuadraticGaussSpec.quadraticGauss I) *
        (quadraticSymbol I h * S h) by intro h; ring]
  rw [tsum_mul_left]
  push_cast
  have hq : q I.val ≠ 0 := (q_pos I).ne'
  have hsq : (Real.sqrt (q I.val)) ^ 2 = q I.val := Real.sq_sqrt (q_pos I).le
  have hq' : (q I.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hs' : (Real.sqrt (q I.val) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (q_pos I)).ne'
  have hsq' := congrArg Complex.ofReal hsq
  push_cast at hsq'
  have hfactor : (A : ℂ) / q I.val * (Real.sqrt (q I.val) : ℂ) =
      (A : ℂ) / (Real.sqrt (q I.val) : ℂ) := by
    field_simp [hq', hs']
    linear_combination (A : ℂ) * hsq'
  rw [tsum_mul_left, tsum_mul_left]
  change (A : ℂ) / q I.val * (((Real.sqrt (q I.val) : ℂ) * _) *
    (∑' h : Integer, quadraticSymbol I h * S h)) =
      (A : ℂ) / (Real.sqrt (q I.val) : ℂ) * (_ * ∑' h : Integer, quadraticSymbol I h * S h)
  rw [← mul_assoc _ (_ * _) _, ← mul_assoc _ (Real.sqrt (q I.val) : ℂ) _, hfactor]
  rw [mul_assoc]


open private quadratic_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private excludes_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private phaseChar conj_phaseChar from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem quadratic_values {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) (x : Integer) :
    quadraticSymbol I x = 0 ∨ quadraticSymbol I x = 1 ∨ quadraticSymbol I x = -1 := by
  by_cases hu : IsUnit (mkResidue I x)
  · exact Or.inr (sq_eq_one_iff.mp (quadratic_sq_on_unit hS hI x hu))
  · exact Or.inl ((Symbols.symbol_nonunit 2 I 1 x (Or.inl rfl) (excludes_two hS hI)).mpr hu)

private theorem quadratic_norm_le_one {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) (x : Integer) : ‖quadraticSymbol I x‖ ≤ 1 := by
  rcases quadratic_values hS hI x with h | h | h <;> simp [h]

private theorem quadratic_at_zero {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) (h : I.val ≠ ⊤) : quadraticSymbol I 0 = 0 := by
  apply (Symbols.symbol_nonunit 2 I 1 _ (Or.inl rfl) (excludes_two hS hI)).mpr
  intro hu
  rw [map_zero] at hu
  have h10 : (1 : QuotientRing I) ≠ 0 := by
    intro h1
    exact h (Ideal.eq_top_of_isUnit_mem I.val ((Ideal.Quotient.eq_zero_iff_mem (I := I.val)).mp
      ((mkResidue I).map_one.trans h1)) isUnit_one)
  haveI : Nontrivial (QuotientRing I) := nontrivial_of_ne 1 0 h10
  exact not_isUnit_zero hu

private theorem quadratic_at_neg_one {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) {s : Finset NonzeroIdeal}
    (hs : QuadraticGaussSpec.OddPrimeFactors I s)
    (hΓ : QuadraticGaussSpec.quadraticGauss I = 1) : quadraticSymbol I (-1) = 1 := by
  have hreal (x : Integer) : star (quadraticSymbol I x) = quadraticSymbol I x := by
    rcases quadratic_values hS hI x with h | h | h <;> simp [h]
  have hneg (x : QuotientRing I) : residuePhase I (-x) = star (residuePhase I x) := by
    have he := conj_phaseChar I x
    rw [AddChar.inv_apply] at he
    exact he.symm
  have hreal' (x : QuotientRing I) :
      star (quadraticSymbol I (Quotient.out x)) = quadraticSymbol I (Quotient.out x) :=
    hreal _
  have hAt : linearGauss I (-1) = star (QuadraticGaussSpec.quadraticGauss I) := by
    letI : Finite (QuotientRing I) := Symbols.finite_residue I
    letI : Fintype (QuotientRing I) := Fintype.ofFinite _
    simp only [linearGauss, QuadraticGaussSpec.quadraticGauss, map_neg, map_one, neg_one_mul,
      hneg, finsum_eq_sum_of_fintype, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      map_sum, map_mul]
    simp only [← Complex.star_def, hreal']
    exact mul_comm _ _
  rw [linearGauss_eval I s hs, hΓ, mul_one, star_one] at hAt
  exact hAt

private theorem quadratic_on_units {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) {s : Finset NonzeroIdeal}
    (hs : QuadraticGaussSpec.OddPrimeFactors I s)
    (hΓ : QuadraticGaussSpec.quadraticGauss I = 1) (u : Integer) (hu : IsUnit u) :
    quadraticSymbol I u = 1 := by
  have hodd := ideal_odd hS hI
  have hmul := quadratic_num_mul I hodd
  have hneg := quadratic_at_neg_one hS hI hs hΓ
  have homega := (ZQuadratic.supplementary I hodd).2.1
  have hsq : quadraticSymbol I (integralOmega ^ 2) = 1 := by
    rw [pow_two, hmul, homega, mul_one]
  have hminus (x : Integer) : quadraticSymbol I (-x) = quadraticSymbol I x := by
    rw [← neg_one_mul x, hmul, hneg, one_mul]
  have hu' := Eis.units_classification u |>.mp hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
  rcases hu' with h | h | h | h | h | h
  · rw [h, quadratic_one I hodd]
  · rw [h, hneg]
  · rw [h, homega]
  · rw [h, hminus, homega]
  · rw [h, hsq]
  · rw [h, hminus, hsq]

private theorem idealGenerators_character {moduli S} (hS : ValidExclusions moduli S)
    {I : NonzeroIdeal} (hI : IsGood S I.val) {s : Finset NonzeroIdeal}
    (hs : QuadraticGaussSpec.OddPrimeFactors I s)
    (hΓ : QuadraticGaussSpec.quadraticGauss I = 1) (p : NonzeroIdeal × Fin 6) :
    quadraticSymbol I (idealGenerators p).val = quadraticSymbol I (normalizedGenerator p.1) := by
  change quadraticSymbol I (normalizedGenerator p.1 * sixUnits p.2) = _
  rw [quadratic_num_mul I (ideal_odd hS hI),
    quadratic_on_units hS hI hs hΓ _ ((sixUnits_spec _).2 ⟨p.2, rfl⟩), mul_one]

private theorem ideal_quadratic_poisson (W : ℝ → ℝ) (hW : IsWeight W)
    {moduli S} (hS : ValidExclusions moduli S) {I : NonzeroIdeal}
    (hI : IsGood S I.val) (hI1 : I.val ≠ ⊤) {s : Finset NonzeroIdeal}
    (hs : QuadraticGaussSpec.OddPrimeFactors I s) (hΓ : QuadraticGaussSpec.quadraticGauss I = 1)
    {A : ℝ} (hA : 0 < A) :
    (Summable fun j : NonzeroIdeal => quadraticSymbol I (normalizedGenerator j) *
      dualWeight W (A * q j.val / q I.val)) ∧
    (∑ᶠ m : NonzeroIdeal, quadraticSymbol I (normalizedGenerator m) * (W (q m.val / A) : ℂ)) =
      (A / Real.sqrt (q I.val) : ℝ) •
        (∑' j : NonzeroIdeal, quadraticSymbol I (normalizedGenerator j) *
          dualWeight W (A * q j.val / q I.val)) := by
  obtain ⟨hdual, he⟩ := lattice_quadratic_poisson W hW I s hs hA
  let U (y : ℝ) := (W (y / A) : ℂ)
  let V (y : ℝ) := dualWeight W (A * y / q I.val)
  let F (U : ℝ → ℂ) (x : Integer) := quadraticSymbol I x * U (normSquared (embedding x))
  let G (U : ℝ → ℂ) (j : NonzeroIdeal) := quadraticSymbol I (normalizedGenerator j) * U (q j.val)
  have hmajor (T : ℝ → ℂ) (H : Summable fun h : Integer => ‖T (normSquared (embedding h))‖) :
      Summable (F T) := by
    apply Summable.of_norm
    refine H.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (quadratic_norm_le_one hS hI x)
  have hU : Summable (F U) := by
    apply hmajor
    obtain ⟨f, hf⟩ := weight_schwartz W hW
    let r := (Real.sqrt A)⁻¹
    have hr : 0 < r := by positivity
    have hp := (Poisson.dilatedClass 1 one_ne_zero f 0 r hr).1
    have hu (x : Integer) : f (r • embedding x) = U (normSquared (embedding x)) := by
      rw [hf]
      unfold U
      congr 2
      rw [normSquared, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, normSquared]
      rw [show r ^ 2 = A⁻¹ by
        rw [show r = (Real.sqrt A)⁻¹ by rfl, inv_pow, Real.sq_sqrt hA.le]]
      ring
    simpa only [one_mul, zero_add, hu] using hp
  have hV : Summable (F V) := hmajor V hdual
  have hgen (T : ℝ → ℂ) (p : NonzeroIdeal × Fin 6) :
      F T (idealGenerators p).val = G T p.1 := by
    dsimp only [F, G]
    rw [idealGenerators_character hS hI hs hΓ, idealGenerators_norm]
  obtain ⟨hGU, hsumU⟩ := ideal_sum_transport (F U) (G U) hU (hgen U)
  obtain ⟨hGV, hsumV⟩ := ideal_sum_transport (F V) (G V) hV (hgen V)
  have hzero (T : ℝ → ℂ) : F T 0 = 0 := by simp only [F, quadratic_at_zero hS hI hI1, zero_mul]
  have hfin : (G U).HasFiniteSupport := by
    apply (ZCount.ideals_up_to_finite (3 * A)).subset
    intro j hj
    have hw : W (q j.val / A) ≠ 0 := fun hz => hj (by simp [G, U, hz])
    exact (div_le_iff₀ hA).mp (hW.2.1 hw).2
  refine ⟨hGV, ?_⟩
  change (∑ᶠ m, G U m) = (A / Real.sqrt (q I.val) : ℝ) • (∑' j, G V j)
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional NonzeroIdeal) hfin]
  change (∑' x : Integer, F U x) =
    (A / Real.sqrt (q I.val) : ℝ) • (QuadraticGaussSpec.quadraticGauss I * ∑' h : Integer, F V h) at he
  rw [hsumU, hsumV, hzero, hzero, zero_add, zero_add, hΓ, one_mul, Complex.real_smul] at he
  simp only [Complex.real_smul]
  apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
  simpa only [mul_left_comm (6 : ℂ)] using he

private theorem one_le_q (I : NonzeroIdeal) : 1 ≤ q I.val := by
  change 1 ≤ (idealNorm I : ℝ)
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem divides_norm_le {I J : NonzeroIdeal} (h : I.val ≤ J.val) : q J.val ≤ q I.val := by
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr h
  have hK0 : K ≠ ⊥ := by
    intro hzero
    apply I.property
    simpa [hzero] using hK
  let K' : NonzeroIdeal := ⟨K, hK0⟩
  rw [hK, q_mul J K']
  exact le_mul_of_one_le_right (q_pos J).le (one_le_q K')

private theorem finite_divisors (I : NonzeroIdeal) :
    {e : NonzeroIdeal | I.val ≤ e.val}.Finite :=
  (ZCount.ideals_up_to_finite (q I.val)).subset (fun _ => divides_norm_le)

private def multiplesEquiv (e : NonzeroIdeal) : NonzeroIdeal ≃ {m : NonzeroIdeal // m.val ≤ e.val} := by
  let f (m : NonzeroIdeal) : {m : NonzeroIdeal // m.val ≤ e.val} :=
    ⟨mulIdeal e m, Ideal.mul_le_left⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h' : e.val * a.val = e.val * b.val :=
      congrArg (fun p : {m : NonzeroIdeal // m.val ≤ e.val} => p.val.val) h
    exact Subtype.ext (mul_left_cancel₀ e.property h')
  · intro m
    obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr m.property
    have ha0 : a ≠ ⊥ := by
      intro h
      exact m.val.property (by simpa [h] using ha)
    exact ⟨⟨a, ha0⟩, Subtype.ext (Subtype.ext ha.symm)⟩

private theorem coprimality_mobius (d m : NonzeroIdeal) :
    (∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val ∧ m.val ≤ e.val then (idealMobius e : ℂ) else 0) =
      if Coprime m.val d.val then 1 else 0 := by
  let I : NonzeroIdeal := ⟨m.val ⊔ d.val, fun h =>
    m.property (le_bot_iff.mp ((le_sup_left : m.val ≤ m.val ⊔ d.val).trans h.le))⟩
  let V (e : NonzeroIdeal) : ℤ := if I.val ≤ e.val then idealMobius e else 0
  have hv : V.HasFiniteSupport := (finite_divisors I).subset (fun e he => by
    by_contra hn
    exact he (ite_eq_right hn))
  have hcast := (Int.castAddHom ℂ).map_finsum hv
  have hcast' : ((∑ᶠ e, V e : ℤ) : ℂ) =
      ∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val ∧ m.val ≤ e.val then (idealMobius e : ℂ) else 0 := by
    change ((∑ᶠ e, V e : ℤ) : ℂ) = _ at hcast
    rw [hcast]
    apply finsum_congr
    intro e
    change ((if m.val ⊔ d.val ≤ e.val then idealMobius e else 0 : ℤ) : ℂ) = _
    rw [sup_le_iff, and_comm (a := m.val ≤ e.val)]
    split_ifs <;> simp
  rw [← hcast']
  have hz := Eis.mobius_divisor_sum I
  change (∑ᶠ e, V e) = _ at hz
  rw [hz]
  unfold Coprime
  change (↑(if m.val ⊔ d.val = ⊤ then (1 : ℤ) else 0) : ℂ) = _
  split_ifs <;> norm_num

private theorem rowKernel_expand (W : ℝ → ℝ) (hW : IsWeight W) {M : ℝ} (hM : 0 < M)
    (d b c : NonzeroIdeal) (hb : QuadraticGaussSpec.oddIdeal b) (hc : QuadraticGaussSpec.oddIdeal c) :
    rowKernel W M d b c = ∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
      (idealMobius e : ℂ) * pairCharacter b c e *
        (∑ᶠ m : NonzeroIdeal, pairCharacter b c m * (W (q m.val / (M / q e.val)) : ℂ))
      else 0 := by
  classical
  let C (m : NonzeroIdeal) := (W (q m.val / M) : ℂ) * pairCharacter b c m
  let P (m e : NonzeroIdeal) :=
    if d.val ≤ e.val ∧ m.val ≤ e.val then (idealMobius e : ℂ) else 0
  have hC : C.HasFiniteSupport := by
    apply (ZCount.ideals_up_to_finite (3 * M)).subset
    intro m hm
    have hw : W (q m.val / M) ≠ 0 := fun hz => hm (by simp [C, hz])
    exact (div_le_iff₀ hM).mp (hW.2.1 hw).2
  let K (p : NonzeroIdeal × NonzeroIdeal) := C p.1 * P p.1 p.2
  have hK : K.HasFiniteSupport := by
    apply (hC.prod (finite_divisors d)).subset
    intro p hp
    refine ⟨fun hz => hp (by simp [K, hz]), ?_⟩
    by_contra hn
    change ¬ d.val ≤ p.2.val at hn
    exact hp (by simp only [K, P, hn, false_and, ite_false, mul_zero])
  have hK' : (fun p : NonzeroIdeal × NonzeroIdeal => K p.swap).HasFiniteSupport :=
    hK.preimage (Equiv.prodComm NonzeroIdeal NonzeroIdeal).injective.injOn
  have he (e : NonzeroIdeal) :
      (∑ᶠ m : NonzeroIdeal, if m.val ≤ e.val then C m else 0) =
      ∑ᶠ m : NonzeroIdeal, C (mulIdeal e m) := by
    have hsub := finsum_subtype_eq_finsum_cond (f := C) (fun m : NonzeroIdeal => m.val ≤ e.val)
    simp_rw [finsum_eq_dif] at hsub
    simp only [dite_eq_ite] at hsub
    rw [← hsub, ← finsum_comp_equiv (multiplesEquiv e)]
    rfl
  unfold rowKernel
  calc
    _ = ∑ᶠ m, ∑ᶠ e, K (m, e) := by
      apply finsum_congr
      intro m
      change _ = ∑ᶠ e, C m * P m e
      rw [← mul_finsum, coprimality_mobius]
      split_ifs <;> simp [C]
    _ = ∑ᶠ e, ∑ᶠ m, K (m, e) := by
      rw [← finsum_curry K hK, ← finsum_comp_equiv (Equiv.prodComm _ _)]
      exact finsum_curry (fun p => K p.swap) hK'
    _ = _ := by
      apply finsum_congr
      intro e
      by_cases hd : d.val ≤ e.val
      · rw [ite_eq_left hd]
        have hprod (m : NonzeroIdeal) : K (m, e) =
            (idealMobius e : ℂ) * (if m.val ≤ e.val then C m else 0) := by
          dsimp only [K, P]
          simp only [hd, true_and]
          split_ifs <;> ring
        simp_rw [hprod]
        rw [← mul_finsum, he, mul_assoc]
        apply congrArg ((idealMobius e : ℂ) * ·)
        rw [mul_finsum]
        apply finsum_congr
        intro m
        have hn : q (mulIdeal e m).val / M = q m.val / (M / q e.val) := by
          have := q_mul e m
          change q (mulIdeal e m).val = _ at this
          rw [this]
          field_simp [(q_pos e).ne', hM.ne']
        dsimp only [C]
        rw [hn, pairCharacter_mul hb hc]
        ring
      · simp only [K, P, hd, false_and, ite_false, mul_zero, finsum_zero]

theorem poissonKernel : poissonKernelStatement := by
  intro moduli S hS M N hM hN W hW n₁ n₂ d b c hn
  obtain ⟨hI, hI1, s, hs, hΓ⟩ := gauss_columns hS hn
  have hb := good_mul_right hn.1 n₁.property.1
  have hc := good_mul_right hn.2.1 n₂.property.1
  have hchar (x : NonzeroIdeal) : quadraticSymbol (mulIdeal b c) (normalizedGenerator x) = pairCharacter b c x :=
    quadratic_den_mul _ _ _
  have hnI : q (mulIdeal b c).val = q b.val * q c.val := q_mul b c
  have hpos (e : NonzeroIdeal) : 0 < M / q e.val := div_pos (by linarith) (q_pos e)
  have harg (e j : NonzeroIdeal) :
      (M / q e.val) * q j.val / q (mulIdeal b c).val = M * q j.val / (q b.val * q c.val * q e.val) := by
    rw [hnI]
    ring
  have H (e : NonzeroIdeal) :=
    ideal_quadratic_poisson W hW hS hI hI1 hs hΓ (hpos e)
  refine ⟨fun e _ => ?_, ?_⟩
  · simpa only [hchar, harg] using (H e).1
  · rw [rowKernel_expand W hW (by linarith) d b c (ideal_odd hS hb) (ideal_odd hS hc)]
    unfold dualKernel
    simp only [Complex.real_smul, mul_finsum]
    apply finsum_congr
    intro e
    split_ifs with he
    · rw [← mul_finsum]
      have h := (H e).2
      simp only [hchar, harg, Complex.real_smul] at h
      rw [hnI] at h
      rw [h]
      push_cast
      ring
    · simp

open private cellBasis lattice_eq_span from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private abbrev LatticeInteger := {x : Integer // x ≠ 0}

private theorem summable_lattice_inverse_pow (n : ℕ) (hn : 2 < n) :
    Summable (fun x : LatticeInteger => (‖embedding x.val‖ ^ n)⁻¹) := by
  let L := Submodule.span ℤ (Set.range cellBasis)
  have hL : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, Complex.finrank_real_complex]
  let f (x : LatticeInteger) : L := ⟨embedding x.val, by
    rw [← SetLike.mem_coe, ← lattice_eq_span]
    exact ⟨x.val, rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (embedding_injective (congrArg Subtype.val h))
  have hs := (ZLattice.summable_norm_pow_inv L n (hL ▸ hn)).comp_injective hf
  have he : (fun x : LatticeInteger => (‖embedding x.val‖ ^ n)⁻¹) =
      (fun z : L => ‖z‖⁻¹ ^ n) ∘ f := by
    funext x
    change (‖embedding x.val‖ ^ n)⁻¹ = ‖embedding x.val‖⁻¹ ^ n
    rw [inv_pow]
  rwa [← he] at hs

private def dilationTerm (a b : ℝ) (g : SchwartzMap ℂ ℂ) (x : LatticeInteger) (u : ℝ) : ℂ :=
  Real.exp (a * u) • g (Real.exp (b * u) • embedding x.val)

private def dilationSum (a b : ℝ) (g : SchwartzMap ℂ ℂ) (u : ℝ) : ℂ :=
  ∑' x : LatticeInteger, dilationTerm a b g x u

private def dilationDiff (a b : ℝ) (g : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  a • g + b • SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.apply ℝ ℂ (E' := ℂ)).flip
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth (SchwartzMap.fderivCLM ℝ ℂ ℂ g)

private theorem dilationDiff_apply (a b : ℝ) (g : SchwartzMap ℂ ℂ) (z : ℂ) :
    dilationDiff a b g z = a • g z + b • (fderiv ℝ g z) z := by
  simp [dilationDiff, SchwartzMap.fderivCLM_apply]

private theorem dilationTerm_deriv (a b : ℝ) (g : SchwartzMap ℂ ℂ) (x : LatticeInteger) (u : ℝ) :
    HasDerivAt (dilationTerm a b g x) (dilationTerm a b (dilationDiff a b g) x u) u := by
  have ha : HasDerivAt (fun v : ℝ => Real.exp (a * v)) (a * Real.exp (a * u)) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul a).exp)
  have hb : HasDerivAt (fun v : ℝ => Real.exp (b * v)) (b * Real.exp (b * u)) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul b).exp)
  have hchain := (g.differentiable (Real.exp (b * u) • embedding x.val)).hasFDerivAt
    |>.comp_hasDerivAt u (hb.smul_const (embedding x.val))
  unfold dilationTerm
  rw [dilationDiff_apply]
  convert ha.smul hchain using 1
  · rfl
  · simp only [Function.comp_apply, mul_smul, map_smul, smul_add,
      smul_comm a (Real.exp (a * u))]
    exact add_comm _ _

private theorem dilationTerm_bound (a b : ℝ) (g : SchwartzMap ℂ ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : LatticeInteger) (u : ℝ),
      ‖dilationTerm a b g x u‖ ≤
        (C * Real.exp ((a - n * b) * u)) * (‖embedding x.val‖ ^ n)⁻¹ := by
  obtain ⟨C, hC, h⟩ := g.decay n 0
  refine ⟨C + 1, by linarith, fun x u => ?_⟩
  have hz : 0 < ‖embedding x.val‖ :=
    norm_pos_iff.mpr (fun hs => x.property (embedding_injective (hs.trans embedding.map_zero.symm)))
  specialize h (Real.exp (b * u) • embedding x.val)
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul] at h
  have hnorm : ‖g (Real.exp (b * u) • embedding x.val)‖ ≤
      (C + 1) / (Real.exp ((n : ℝ) * (b * u)) * ‖embedding x.val‖ ^ n) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h.trans (le_add_of_nonneg_right zero_le_one))
  rw [dilationTerm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, sub_mul, Real.exp_sub, mul_assoc (n : ℝ) b u,
    div_eq_mul_inv, ← Real.exp_neg]
  ring

private theorem dilation_summable (a b : ℝ) (g : SchwartzMap ℂ ℂ) (u : ℝ) :
    Summable fun x : LatticeInteger => ‖dilationTerm a b g x u‖ := by
  obtain ⟨C, _, hC⟩ := dilationTerm_bound a b g 3
  exact ((summable_lattice_inverse_pow 3 (by decide)).mul_left _).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => hC x u)

private theorem dilationSum_deriv (a b : ℝ) (g : SchwartzMap ℂ ℂ) (u : ℝ) :
    HasDerivAt (dilationSum a b g) (dilationSum a b (dilationDiff a b g) u) u := by
  obtain ⟨C, hC, h⟩ := dilationTerm_bound a b (dilationDiff a b g) 3
  let v := a - 3 * b
  let M := C * Real.exp (v * u + |v|)
  have hm (y : ℝ) (hy : y ∈ Set.Ioo (u - 1) (u + 1)) : v * y ≤ v * u + |v| := by
    have h' : |y - u| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb : |v * (y - u)| ≤ |v| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h'
    have := (le_abs_self (v * (y - u))).trans hb
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (u - 1) (u + 1))
    ((summable_lattice_inverse_pow 3 (by decide)).mul_left M)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun x y _ => dilationTerm_deriv a b g x y) ?_ (y₀ := u) ?_
    (dilation_summable a b g u).of_norm ?_
  · intro x y hy
    refine (h x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hm y hy)) hC.le
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private theorem iteratedDeriv_dilationSum (a b : ℝ) (g : SchwartzMap ℂ ℂ) (k : ℕ) :
    iteratedDeriv k (dilationSum a b g) =
      dilationSum a b ((dilationDiff a b)^[k] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext (fun u => (dilationSum_deriv a b _ u).deriv)

private theorem smooth_dilationSum (a b : ℝ) (g : SchwartzMap ℂ ℂ) :
    ContDiff ℝ ∞ (dilationSum a b g) := by
  rw [contDiff_infty]
  intro k
  apply (contDiff_iff_iteratedDeriv).mpr
  constructor
  · intro m _
    rw [iteratedDeriv_dilationSum]
    exact continuous_iff_continuousAt.mpr (fun u => (dilationSum_deriv a b _ u).continuousAt)
  · intro m _
    rw [iteratedDeriv_dilationSum]
    exact fun u => (dilationSum_deriv a b _ u).differentiableAt

private theorem norm_dilationSum_bound (a b : ℝ) (g : SchwartzMap ℂ ℂ) (n : ℕ) (hn : 2 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖dilationSum a b g u‖ ≤ C * Real.exp ((a - n * b) * u) := by
  obtain ⟨C, hC, h⟩ := dilationTerm_bound a b g n
  let H := ∑' x : LatticeInteger, (‖embedding x.val‖ ^ n)⁻¹
  have hH : 0 ≤ H := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * (H + 1), by positivity, fun u => ?_⟩
  unfold dilationSum
  have hs := summable_lattice_inverse_pow n hn
  calc
    _ ≤ ∑' x : LatticeInteger, ‖dilationTerm a b g x u‖ :=
      norm_tsum_le_tsum_norm (dilation_summable a b g u)
    _ ≤ ∑' x : LatticeInteger, C * Real.exp ((a - n * b) * u) * (‖embedding x.val‖ ^ n)⁻¹ :=
      (dilation_summable a b g u).tsum_le_tsum (fun x => h x u) (hs.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      change C * Real.exp ((a - n * b) * u) * H ≤ _
      rw [mul_right_comm]
      gcongr
      linarith


open MeasureTheory Set
open private transformMap transformMap_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial

private theorem square_weight_schwartz (W : ℝ → ℝ) (hW : IsWeight W)
    (U : ℝ → ℂ) (hU : U = (fun x => (W x : ℂ)) ∨ U = dualWeight W) :
    ∃ g : SchwartzMap ℂ ℂ, ∀ z, g z = U (normSquared z ^ 2) := by
  obtain ⟨f, hf⟩ := weight_schwartz W hW
  have hrad : ∃ h : SchwartzMap ℂ ℂ, ∀ z, h z = U (normSquared z) := by
    rcases hU with rfl | rfl
    · exact ⟨f, hf⟩
    · obtain ⟨g, hg, hr, _⟩ := Radial.transform (fun x => (W x : ℂ)) f hf
      refine ⟨g, fun z => ?_⟩
      rw [hg, hr, dualWeight, show (⇑f : ℂ → ℂ) = _ from funext hf]
  obtain ⟨h, hh⟩ := hrad
  have hp : (fun z : ℂ => z ^ 2).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.pow 2
  have hbound : ∃ (k : ℕ) (C : ℝ), ∀ t : ℂ, ‖t‖ ≤ C * (1 + ‖t ^ 2‖) ^ k := by
    refine ⟨1, 1, fun t => ?_⟩
    simp only [pow_one, one_mul, norm_pow]
    nlinarith [sq_nonneg (‖t‖ - 1 / 2)]
  refine ⟨SchwartzMap.compCLM ℝ hp hbound h, fun z => ?_⟩
  rw [SchwartzMap.compCLM_apply, Function.comp_apply, hh, normSquared, normSquared, norm_pow]

private theorem integral_radial_square (U : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (hg : ∀ z, g z = U (normSquared z ^ 2)) :
    fourier g 0 = (6 * idealDensity : ℝ) • (∫ t : ℝ in Set.Ioi 0, U (t ^ 2)) := by
  have hphase : phase (0 : ℂ) = 1 := by simpa only [map_zero] using phase_integral 0
  have hpol :
      (∫ z : ℂ, g z) =
        (∫ p : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((p.1 : ℂ) * U ((p.1 ^ 2) ^ 2)) * (1 : ℂ)) := by
    rw [← Complex.integral_comp_polarCoord_symm]
    change (∫ p : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • g (Complex.polarCoord.symm p)) = _
    congr 1
    funext p
    simp only [hg, normSquared, Complex.norm_polarCoord_symm, sq_abs, Complex.real_smul, mul_one]
  have hsub : (∫ t : ℝ in Set.Ioi 0, U (t ^ 2)) =
      (2 : ℝ) • (∫ r : ℝ in Set.Ioi 0, (r : ℂ) * U ((r ^ 2) ^ 2)) := by
    have himage : (fun r : ℝ => r ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext t
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact pow_pos (show 0 < r from hr) _
      · intro ht
        exact ⟨Real.sqrt t, Real.sqrt_pos.2 (show 0 < t from ht), Real.sq_sqrt (show 0 ≤ t from le_of_lt ht)⟩
    have hinj : Set.InjOn (fun r : ℝ => r ^ 2) (Set.Ioi 0) := by
      intro x hx y hy hxy
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hxy).resolve_right (by
        intro h
        have hx' : 0 < x := hx
        have hy' : 0 < y := hy
        linarith)
    have hx := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ => ((hasDerivAt_pow 2 r).hasDerivWithinAt : _)) hinj (fun t => U (t ^ 2))
    rw [himage] at hx
    rw [hx, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr' : 0 < r := hr
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_of_pos (by positivity : 0 < 2 * r),
      Complex.real_smul, Complex.ofReal_mul]
    ring
  have hangle : (∫ t : ℝ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ Real.pi + Real.pi), Complex.real_smul, mul_one]
    push_cast
    ring
  unfold fourier fourierKernel
  simp only [mul_zero, neg_zero, hphase, mul_one]
  rw [haar, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hpol]
  change (2 / Real.sqrt 3 : ℝ) • (∫ p : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
    ((p.1 : ℂ) * U ((p.1 ^ 2) ^ 2)) * (1 : ℂ) ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun r : ℝ => (r : ℂ) * U ((r ^ 2) ^ 2)) (fun _ : ℝ => (1 : ℂ)),
    hangle, hsub, idealDensity]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem normSquared_dilation (u : ℝ) (z : ℂ) :
    normSquared (Real.exp (-(1 / 2) * u) • z) = normSquared z / Real.exp u := by
  simp only [normSquared, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  rw [pow_two, ← Real.exp_add, show -(1 / 2) * u + -(1 / 2) * u = -u by ring, Real.exp_neg,
    div_eq_mul_inv, mul_comm, pow_two]

private theorem square_sum_dilation (U : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (hg : ∀ z, g z = U (normSquared z ^ 2)) (u : ℝ) :
    (Summable fun l : NonzeroIdeal => U ((q l.val / Real.exp u) ^ 2)) ∧
    radialSum U (Real.exp u) = (1 / 6 : ℝ) • dilationSum 0 (-(1 / 2)) g u := by
  let r := Real.exp (-(1 / 2) * u)
  have hp := (Poisson.dilatedClass 1 one_ne_zero g 0 r (Real.exp_pos _)).1
  simp only [one_mul, zero_add] at hp
  have he (p : NonzeroIdeal × Fin 6) :
      g (r • embedding (idealGenerators p).val) = U ((q p.1.val / Real.exp u) ^ 2) := by
    rw [hg, normSquared_dilation, idealGenerators_norm]
  obtain ⟨hs, h⟩ := ideal_sum_transport _
    (fun p => U ((q p.val / Real.exp u) ^ 2)) hp.of_norm he
  refine ⟨hs, ?_⟩
  have hsplit :=
    hp.of_norm.tsum_eq_add_tsum_ite (0 : Integer)
  rw [h] at hsplit
  simp_rw [show (fun x : Integer => if x = 0 then 0 else g (r • embedding x)) =
    {x : Integer | x ≠ 0}.indicator (fun x => g (r • embedding x)) by
      funext x
      by_cases hx : x = 0 <;> simp [hx]] at hsplit
  rw [← tsum_subtype] at hsplit
  have h' : (6 : ℂ) * radialSum U (Real.exp u) = dilationSum 0 (-(1 / 2)) g u := by
    unfold dilationSum
    simp only [dilationTerm, zero_mul, Real.exp_zero, one_smul]
    exact add_left_cancel hsplit
  rw [← h', Complex.real_smul]
  push_cast
  ring

private theorem square_sum_poisson (U : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (hg : ∀ z, g z = U (normSquared z ^ 2)) (u : ℝ) :
    radialSum U (Real.exp u) - radialMain U (Real.exp u) =
      (1 / 6 : ℝ) • (dilationSum 1 (1 / 2) (transformMap g) u - g 0) := by
  let r := Real.exp (-(1 / 2) * u)
  let R := Real.exp u
  have hr2 : (normSquared (1 : ℂ) * r ^ 2)⁻¹ = R := by
    simp only [normSquared, norm_one, one_mul, r, R, pow_two, ← Real.exp_add]
    rw [show - (1 / 2) * u + - (1 / 2) * u = -u by ring, Real.exp_neg, inv_inv]
  have hri : r⁻¹ = Real.exp ((1 / 2) * u) := by
    dsimp only [r]
    rw [← Real.exp_neg, neg_mul, neg_neg]
  obtain ⟨hs, hs', he⟩ := Poisson.dilatedClass 1 one_ne_zero g 0 r (Real.exp_pos _)
  have hphase : phase (0 : ℂ) = 1 := by simpa only [map_zero] using phase_integral 0
  simp only [one_mul, zero_add, inv_one, zero_mul, hphase, mul_one, hr2, hri,
    ← transformMap_apply] at hs hs' he
  have hsub (f : Integer → ℂ) (hf : Summable f) :
      (∑' z : Integer, f z) = f 0 + ∑' z : LatticeInteger, f z.val := by
    rw [hf.tsum_eq_add_tsum_ite 0]
    congr 1
    change _ = ∑' z : {x : Integer | x ≠ 0}, f z.val
    rw [tsum_subtype]
    apply tsum_congr
    intro z
    by_cases hz : z = 0 <;> simp [hz]
  rw [hsub _ hs.of_norm, hsub _ hs'.of_norm] at he
  simp only [map_zero, smul_zero] at he
  have h₁ : (∑' z : LatticeInteger, g (r • embedding z.val)) =
      dilationSum 0 (-(1 / 2)) g u := by
    simp only [dilationSum, dilationTerm, zero_mul, Real.exp_zero, one_smul, r]
  have h₂ : R • (∑' z : LatticeInteger, transformMap g (Real.exp ((1 / 2) * u) • embedding z.val)) =
      dilationSum 1 (1 / 2) (transformMap g) u := by
    simp only [dilationSum, dilationTerm, one_mul, R, Complex.real_smul, tsum_mul_left]
  rw [h₁, smul_add, h₂, transformMap_apply, integral_radial_square U g hg] at he
  change g 0 + dilationSum 0 (-(1 / 2)) g u =
    R • ((6 * idealDensity : ℝ) • _) + _ at he
  rw [(square_sum_dilation U g hg u).2]
  unfold radialMain
  have hh : (1 / 6 : ℝ) • (R • ((6 * idealDensity : ℝ) •
      ∫ t : ℝ in Set.Ioi 0, U (t ^ 2))) =
      (idealDensity * Real.exp u : ℝ) • (∫ t : ℝ in Set.Ioi 0, U (t ^ 2)) := by
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [R]
    ring
  rw [← hh, ← smul_sub]
  congr 1
  exact (sub_eq_sub_iff_add_eq_add).mpr (by simpa only [add_comm, add_left_comm, add_assoc] using he)

theorem radialSum : radialSumStatement := by
  intro W hW U hU
  obtain ⟨g, hg⟩ := square_weight_schwartz W hW U hU
  let T (u : ℝ) := SieveKernelSpec.radialSum U (Real.exp u)
  let L (u : ℝ) := radialMain U (Real.exp u)
  have hT : T = fun u => (1 / 6 : ℝ) • dilationSum 0 (-(1 / 2)) g u :=
    funext (fun u => (square_sum_dilation U g hg u).2)
  have hL : L = fun u => Real.exp u •
      (idealDensity • ∫ t : ℝ in Set.Ioi 0, U (t ^ 2)) := by
    funext u
    dsimp only [L, radialMain]
    rw [smul_smul, mul_comm]
  have ht : ContDiff ℝ ∞ T := by
    rw [hT]
    exact (smooth_dilationSum _ _ _).const_smul _
  have hl : ContDiff ℝ ∞ L := by rw [hL]; fun_prop
  have eDeriv (k : ℕ) (u : ℝ) : iteratedDeriv k L u = L u := by
    rw [hL]
    rw [iteratedDeriv_smul_const (Real.contDiff_exp.contDiffAt)]
    have he := iteratedDeriv_exp_const_mul k 1
    simp only [one_mul, one_pow] at he
    rw [he]
  refine ⟨fun Z hZ => ?_, ht, ?_, ?_⟩
  · simpa only [Real.exp_log hZ] using (square_sum_dilation U g hg (Real.log Z)).1
  · intro k
    obtain ⟨C, hC, hsmall⟩ := norm_dilationSum_bound 0 (-(1 / 2))
      ((dilationDiff 0 (-(1 / 2)))^[k] g) 4 (by decide)
    obtain ⟨C', hC', hlarge⟩ := norm_dilationSum_bound 1 (1 / 2)
      ((dilationDiff 1 (1 / 2))^[k] (transformMap g)) 4 (by decide)
    let H := ‖idealDensity • ∫ t : ℝ in Set.Ioi 0, U (t ^ 2)‖
    refine ⟨C + C' + H + ‖g 0‖ + 1, by positivity, fun u => ?_⟩
    change ‖iteratedDeriv k (T - L) u‖ ≤ _
    by_cases hu : u ≤ 0
    · have hmin : min 1 (Real.exp u) = Real.exp u := min_eq_right (Real.exp_le_one_iff.mpr hu)
      rw [hmin, iteratedDeriv_sub (ht.of_le (by simp)).contDiffAt (hl.of_le (by simp)).contDiffAt,
        eDeriv, hT, iteratedDeriv_fun_const_smul_field, iteratedDeriv_dilationSum, hL]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), H]
      have hh := hsmall u
      norm_num at hh
      have hp : Real.exp (2 * u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      rw [show |(1 / 6 : ℝ)| = 1 / 6 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left hp hC.le, Real.exp_pos u, norm_nonneg (g 0),
        norm_nonneg (idealDensity • ∫ t : ℝ in Set.Ioi 0, U (t ^ 2))]
    · have hmin : min 1 (Real.exp u) = 1 := min_eq_left (Real.one_le_exp_iff.mpr (le_of_lt (lt_of_not_ge hu)))
      rw [hmin, mul_one,
        show (T - L) =
          (fun u => (1 / 6 : ℝ) • (dilationSum 1 (1 / 2) (transformMap g) u - g 0))
          from funext (square_sum_poisson U g hg),
        iteratedDeriv_fun_const_smul_field,
        iteratedDeriv_fun_sub (smooth_dilationSum _ _ _ |>.of_le (by simp)).contDiffAt
          contDiffAt_const, iteratedDeriv_dilationSum, norm_smul]
      have hp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hf := hlarge u
      norm_num at hf
      have hg0 : ‖iteratedDeriv k (fun _ : ℝ => g 0) u‖ ≤ ‖g 0‖ := by
        rw [iteratedDeriv_const]
        split_ifs <;> simp
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
      norm_num
      have hh : 0 ≤ H := norm_nonneg _
      linarith [hf.trans (mul_le_of_le_one_right hC'.le hp), norm_nonneg (g 0)]
  · intro k A hA
    obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (2 * A))
    obtain ⟨C, hC, h⟩ := norm_dilationSum_bound 0 (-(1 / 2))
      ((dilationDiff 0 (-(1 / 2)))^[k] g) n (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn))
    refine ⟨C, hC, fun u hu => ?_⟩
    change ‖iteratedDeriv k T u‖ ≤ _
    rw [hT, iteratedDeriv_fun_const_smul_field, iteratedDeriv_dilationSum, norm_smul]
    have hp : Real.exp ((0 - n * (-(1 / 2))) * u) ≤ Real.exp (A * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by
        linarith [lt_of_le_of_lt (le_max_right _ _) hn]) hu.le)
    have he := (h u).trans (mul_le_mul_of_nonneg_left hp hC.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1 / 6 : ℝ)‖ ≤ 1)).trans he


open private idealFinset mem_idealFinset idealFinset_linear_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem ideal_count_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, ((idealFinset Y).card : ℝ) ≤ C * max 0 Y := by
  obtain ⟨C, hC, hc⟩ := idealFinset_linear_bound
  refine ⟨C, hC, fun Y => ?_⟩
  by_cases hY : 1 ≤ Y
  · simpa [max_eq_right (by linarith : 0 ≤ Y)] using hc Y hY
  · have he : idealFinset Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun I hI =>
      hY ((one_le_q I).trans (mem_idealFinset.mp hI))
    simp [he, mul_nonneg hC.le]

private theorem ideal_scale_sum (V : ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ y : ℝ, 0 < y → 0 ≤ V y ∧ V y ≤ C ∧ y ^ 2 * V y ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 0 < T →
      (Summable fun j : NonzeroIdeal => V (q j.val / T)) ∧
        (∑' j : NonzeroIdeal, V (q j.val / T)) ≤ K * T := by
  obtain ⟨D, hD, hd⟩ := ideal_count_linear
  refine ⟨4 * C * D, by positivity, fun T hT => ?_⟩
  let f (j : NonzeroIdeal) := V (q j.val / T)
  let B (p : ℕ × NonzeroIdeal) :=
    if p.2 ∈ idealFinset (2 ^ (p.1 + 1) * T) then C * (1 / 4 : ℝ) ^ p.1 else 0
  have hB (p : ℕ × NonzeroIdeal) : 0 ≤ B p := by dsimp [B]; split_ifs <;> positivity
  have hs (n : ℕ) : Summable fun j => B (n, j) := by
    apply summable_of_ne_finset_zero (s := idealFinset (2 ^ (n + 1) * T))
    intro j hj
    exact ite_eq_right hj
  have hsum (n : ℕ) : (∑' j, B (n, j)) ≤ (2 * C * D * T) * (1 / 2 : ℝ) ^ n := by
    rw [tsum_eq_sum (s := idealFinset (2 ^ (n + 1) * T)) (fun j hj => ite_eq_right hj)]
    have he : (∑ j ∈ idealFinset (2 ^ (n + 1) * T), B (n, j)) =
        ((idealFinset (2 ^ (n + 1) * T)).card : ℝ) * (C * (1 / 4 : ℝ) ^ n) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_left hj
    rw [he]
    have hc : ((idealFinset (2 ^ (n + 1) * T)).card : ℝ) ≤ D * (2 ^ (n + 1) * T) := by
      simpa [max_eq_right (by positivity : 0 ≤ 2 ^ (n + 1) * T)] using hd (2 ^ (n + 1) * T)
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [pow_succ, show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]
    ring
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum' : Summable fun n => ∑' j, B (n, j) :=
    (hgeom.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => hB _)) hsum
  have hprod : Summable B := (summable_prod_of_nonneg hB).mpr ⟨hs, hsum'⟩
  have hprod' := (Equiv.prodComm NonzeroIdeal ℕ).summable_iff.mpr hprod
  have hfnon (j : NonzeroIdeal) : 0 ≤ f j := (hV _ (div_pos (q_pos j) hT)).1
  have hdom (j : NonzeroIdeal) : f j ≤ ∑' n, B (n, j) := by
    let y := q j.val / T
    have hy : 0 < y := div_pos (q_pos j) hT
    have hs' := hprod.comp_injective (i := fun n => (n, j)) (fun _ _ h => congrArg Prod.fst h)
    suffices ∃ n : ℕ, f j ≤ B (n, j) from by
      obtain ⟨n, hn⟩ := this
      exact hn.trans (hs'.le_tsum n (fun _ _ => hB _))
    by_cases h : y < 1
    · refine ⟨0, ?_⟩
      have hm : j ∈ idealFinset (2 ^ (0 + 1) * T) :=
        mem_idealFinset.mpr ((div_le_iff₀ hT).mp
          (show y ≤ 2 ^ (0 + 1) from by norm_num; linarith))
      rw [show B (0, j) = C by dsimp only [B]; rw [ite_eq_left hm, pow_zero, mul_one]]
      exact (hV y hy).2.1
    · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (le_of_not_gt h) (by norm_num : 1 < (2 : ℝ))
      have hm : j ∈ idealFinset (2 ^ (n + 1) * T) :=
        mem_idealFinset.mpr ((div_le_iff₀ hT).mp hn'.le)
      refine ⟨n, ?_⟩
      rw [show B (n, j) = C * (1 / 4 : ℝ) ^ n from ite_eq_left hm]
      rw [show (1 / 4 : ℝ) ^ n = (((2 : ℝ) ^ n) ^ 2)⁻¹ by
        rw [← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]
        norm_num, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < ((2 : ℝ) ^ n) ^ 2)).mpr
      rw [mul_comm]
      have hsquare : ((2 : ℝ) ^ n) ^ 2 ≤ y ^ 2 := by gcongr
      exact (mul_le_mul_of_nonneg_right hsquare (hfnon j)).trans ((hV y hy).2.2)
  have hsumJ : Summable (fun j => ∑' n, B (n, j)) := hprod'.prod
  have hf := hsumJ.of_nonneg_of_le hfnon hdom
  refine ⟨hf, (hf.tsum_le_tsum hdom hsumJ).trans ?_⟩
  change (∑' j : NonzeroIdeal, ∑' n : ℕ, (B ∘ (Equiv.prodComm NonzeroIdeal ℕ)) (j, n)) ≤ _
  rw [← hprod'.tsum_prod]
  change (∑' p, B ((Equiv.prodComm NonzeroIdeal ℕ) p)) ≤ _
  rw [(Equiv.prodComm NonzeroIdeal ℕ).tsum_eq B, hprod.tsum_prod]
  refine (hsum'.tsum_le_tsum hsum (hgeom.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private theorem dualWeight_bound (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      (Summable fun j : NonzeroIdeal => ‖dualWeight W (q j.val / T)‖) ∧
        (∑' j : NonzeroIdeal, ‖dualWeight W (q j.val / T)‖) ≤ C * T := by
  obtain ⟨f, hf⟩ := weight_schwartz W hW
  let g := transformMap f
  have he (y : ℝ) : g (Real.sqrt y : ℂ) = dualWeight W y := by
    dsimp only [g]
    rw [transformMap_apply, dualWeight, RadialSpec.profile,
      show (⇑f : ℂ → ℂ) = _ from funext hf]
  obtain ⟨C, hC, hc⟩ := g.decay 0 0
  obtain ⟨D, hD, hd⟩ := g.decay 4 0
  apply ideal_scale_sum (fun y => ‖dualWeight W y‖) (C + D) (by positivity)
  intro y hy
  rw [← he]
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at hc hd
  have hnorm : ‖(Real.sqrt y : ℂ)‖ ^ 4 = y ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hy.le]
  have h₁ := hc (Real.sqrt y : ℂ)
  have h₂ := hd (Real.sqrt y : ℂ)
  rw [pow_zero, one_mul] at h₁
  rw [hnorm] at h₂
  exact ⟨norm_nonneg _, h₁.trans (le_add_of_nonneg_right hD.le),
    h₂.trans (le_add_of_nonneg_left hC.le)⟩


private def sieveWeight (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (3 - x)

private theorem sieveWeight_le_one (x : ℝ) : sieveWeight x ≤ 1 := by
  unfold sieveWeight
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

private theorem isWeight_sieveWeight : IsWeight sieveWeight := by
  refine ⟨by unfold sieveWeight; fun_prop, ?_, fun x => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  · intro x hx
    have hx' := mul_ne_zero_iff.mp (show sieveWeight x ≠ 0 from hx)
    have h₁ := not_le.mp (mt Real.smoothTransition.zero_of_nonpos hx'.1)
    have h₂ := not_le.mp (mt Real.smoothTransition.zero_of_nonpos hx'.2)
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    unfold sieveWeight
    rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

private theorem mobius_norm_le (I : NonzeroIdeal) : ‖(idealMobius I : ℂ)‖ ≤ 1 := by
  unfold idealMobius
  split_ifs <;> simp

open private factor_pairs_card idealMul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem card_divisors (d : NonzeroIdeal) :
    Nat.card {e : NonzeroIdeal // d.val ≤ e.val} = idealDivisorCount d := by
  let F (e : {e : NonzeroIdeal // d.val ≤ e.val}) :
      {p : NonzeroIdeal × NonzeroIdeal //
        idealMul p = d} := by
    let k := (multiplesEquiv e.val).symm ⟨d, e.property⟩
    have h := (multiplesEquiv e.val).apply_symm_apply ⟨d, e.property⟩
    exact ⟨(e.val, k), congrArg Subtype.val h⟩
  have hf : Function.Bijective F := by
    constructor
    · intro e e' he
      exact Subtype.ext (congrArg (fun p => p.val.1) he)
    · intro p
      have h : d.val ≤ p.val.1.val := by
        exact (congrArg Subtype.val p.property).symm.le.trans Ideal.mul_le_left
      refine ⟨⟨p.val.1, h⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      apply (multiplesEquiv p.val.1).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext p.property.symm
  exact (Nat.card_congr (Equiv.ofBijective F hf)).trans (factor_pairs_card d)

private theorem rowKernel_abs_bound (W : ℝ → ℝ) (hW : IsWeight W) {C : ℝ} (hC : 0 < C)
    (hdual : ∀ T : ℝ, 0 < T →
      (Summable fun j : NonzeroIdeal => ‖dualWeight W (q j.val / T)‖) ∧
        (∑' j : NonzeroIdeal, ‖dualWeight W (q j.val / T)‖) ≤ C * T)
    {moduli S} (hS : ValidExclusions moduli S) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {n₁ n₂ : SieveNormSpec.Band S N} {d b c : NonzeroIdeal} (hn : ColumnPair n₁ n₂ d b c) :
    ‖rowKernel W M d b c‖ ≤ C * Real.sqrt (q b.val * q c.val) * idealDivisorCount d := by
  have hb := good_mul_right hn.1 n₁.property.1
  have hc := good_mul_right hn.2.1 n₂.property.1
  have hχ (j : NonzeroIdeal) : ‖pairCharacter b c j‖ ≤ 1 := by
    rw [pairCharacter, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (quadratic_norm_le_one hS hb _)).trans
      (quadratic_norm_le_one hS hc _)
  let P := q b.val * q c.val
  have hP : 0 < P := mul_pos (q_pos b) (q_pos c)
  have hM' : 0 < M := by linarith
  let Dv := (finite_divisors d).toFinset
  have hmem (e : NonzeroIdeal) : e ∈ Dv ↔ d.val ≤ e.val := Set.Finite.mem_toFinset _
  let J (e j : NonzeroIdeal) := pairCharacter b c j * dualWeight W (M * q j.val / (P * q e.val))
  have hsum (e : NonzeroIdeal) : ‖∑' j : NonzeroIdeal, J e j‖ ≤ C * (P * q e.val / M) := by
    let T := P * q e.val / M
    have hT : 0 < T := div_pos (mul_pos hP (q_pos e)) hM'
    have he (j : NonzeroIdeal) : M * q j.val / (P * q e.val) = q j.val / T := by
      dsimp [T]
      field_simp [hP.ne', (q_pos e).ne', hM'.ne']
    have hle (j : NonzeroIdeal) : ‖J e j‖ ≤ ‖dualWeight W (q j.val / T)‖ := by
      rw [show J e j = pairCharacter b c j * _ from rfl, norm_mul, he]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ j)
    have hsum := (hdual T hT).1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hsum).trans
      ((hsum.tsum_le_tsum hle (hdual T hT).1).trans (hdual T hT).2)
  let F (e : NonzeroIdeal) := (idealMobius e : ℂ) * pairCharacter b c e / q e.val * ∑' j, J e j
  have hF (e : NonzeroIdeal) : ‖F e‖ ≤ C * P / M := by
    dsimp only [F]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (q_pos e)]
    have hnum : ‖(idealMobius e : ℂ)‖ * ‖pairCharacter b c e‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (mobius_norm_le _)).trans (hχ e)
    have hh := mul_le_mul (div_le_div_of_nonneg_right hnum (q_pos e).le)
      (hsum e) (norm_nonneg _) (div_nonneg zero_le_one (q_pos e).le)
    refine hh.trans_eq ?_
    field_simp [(q_pos e).ne', hM'.ne']
  have hcard : Dv.card = idealDivisorCount d := by
    have he : Nat.card (↥Dv : Type) = Nat.card {e : NonzeroIdeal // d.val ≤ e.val} :=
      Nat.card_congr (Equiv.subtypeEquivRight hmem)
    exact (by simpa using he.trans (card_divisors d))
  rw [(poissonKernel moduli S hS M N hM hN W hW n₁ n₂ d b c hn).2]
  change ‖(M / Real.sqrt P : ℝ) • (∑ᶠ e, if d.val ≤ e.val then F e else 0)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    finsum_eq_sum_of_support_subset (s := Dv) _ (by
      intro e he
      exact hmem e |>.mpr (by
        by_contra hn
        exact he (ite_eq_right hn)))]
  have hh :
      ‖∑ e ∈ Dv, if d.val ≤ e.val then F e else 0‖ ≤ (Dv.card : ℝ) * (C * P / M) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    rw [ite_eq_left ((hmem e).mp he)]
    exact hF e
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [hcard]
  have hp : Real.sqrt P ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  field_simp [hp, hM'.ne']
  change (idealDivisorCount d : ℝ) * P =
    Real.sqrt P * (idealDivisorCount d : ℝ) * Real.sqrt P
  calc
    _ = (idealDivisorCount d : ℝ) * Real.sqrt P ^ 2 := by rw [Real.sq_sqrt hP.le]
    _ = _ := by ring


private theorem weighted_gram_bound {ι κ : Type} [Fintype κ]
    (s : Finset ι) (w : ι → ℝ) (A : ι → κ → ℂ) (z : κ → ℂ)
    {D E : ℝ} (hE : 0 ≤ E)
    (hdiag : ∀ j, ‖∑ i ∈ s, (w i : ℂ) * (A i j * star (A i j))‖ ≤ D)
    (hoff : ∀ j k, j ≠ k → ‖∑ i ∈ s, (w i : ℂ) * (A i j * star (A i k))‖ ≤ E) :
    (∑ i ∈ s, w i * ‖∑ j, z j * A i j‖ ^ 2) ≤
      (D + E * Fintype.card κ) * ∑ j, ‖z j‖ ^ 2 := by
  classical
  let U (i : ι) := ∑ j, z j * A i j
  let G (j k : κ) := ∑ i ∈ s, (w i : ℂ) * (A i j * star (A i k))
  let T (i : ι) (j k : κ) := z j * star (z k) * ((w i : ℂ) * (A i j * star (A i k)))
  have hu (i : ι) : w i * ‖U i‖ ^ 2 = ((w i : ℂ) * (U i * star (U i))).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have he (i : ι) : (w i : ℂ) * (U i * star (U i)) = ∑ j, ∑ k, T i j k := by
    unfold U
    simp only [Complex.star_def, map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    unfold T
    simp only [Complex.star_def]
    ring
  have ht : (∑ i ∈ s, ∑ j, ∑ k, T i j k) = ∑ j, ∑ k, z j * star (z k) * G j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [T, G, Finset.mul_sum]
  have hG (j k : κ) : ‖G j k‖ ≤ (if j = k then D else 0) + E := by
    by_cases h : j = k
    · subst k
      simpa only [ite_true] using (hdiag j).trans (le_add_of_nonneg_right hE)
    · simpa only [ite_eq_right h, zero_add] using hoff j k h
  have hre (j k : κ) :
      (z j * star (z k) * G j k).re ≤
        (if j = k then D * ‖z j‖ ^ 2 else 0) + E * (‖z j‖ * ‖z k‖) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    refine (mul_le_mul_of_nonneg_left (hG j k) (by positivity)).trans_eq ?_
    split_ifs with h
    · rw [h]
      ring
    · ring
  have hCS : (∑ j : κ, ‖z j‖) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ j, ‖z j‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ => (1 : ℝ)) (fun j => ‖z j‖)
  change (∑ i ∈ s, w i * ‖U i‖ ^ 2) ≤ _
  simp_rw [hu, he, ← Complex.re_sum, ht, Complex.re_sum]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hre j k).trans ?_
  let s₁ : ℝ := ∑ j : κ, ‖z j‖
  let s₂ : ℝ := ∑ j : κ, ‖z j‖ ^ 2
  have hpiece (j : κ) :
      (∑ k : κ, ((if j = k then D * ‖z j‖ ^ 2 else 0) + E * (‖z j‖ * ‖z k‖))) =
        D * ‖z j‖ ^ 2 + (E * ‖z j‖) * s₁ := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp only [← mul_assoc, ← Finset.mul_sum, s₁]
  calc
    _ = ∑ j : κ, (D * ‖z j‖ ^ 2 + E * (‖z j‖ * s₁)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hpiece, mul_assoc]
    _ = D * s₂ + E * s₁ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      exact congrArg (fun r => D * s₂ + E * r) (pow_two s₁).symm
    _ ≤ D * s₂ + E * ((Fintype.card κ : ℝ) * s₂) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hCS hE) _
    _ = _ := by ring

private theorem restrict_column_classes {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]
    (c : κ → γ) (A : ι → κ → ℂ) (z : κ → ℂ) (b : ℝ)
    (h : ∀ g : γ, ∀ y : {k : κ // c k = g} → ℂ,
      (∑ i : ι, ‖∑ k : {k : κ // c k = g}, y k * A i k.val‖ ^ 2) ≤
        b * ∑ k : {k : κ // c k = g}, ‖y k‖ ^ 2) :
    (∑ i : ι, ‖∑ j : κ, z j * A i j‖ ^ 2) ≤
      (Fintype.card γ : ℝ) * b * ∑ j : κ, ‖z j‖ ^ 2 := by
  classical
  let Y (g : γ) (i : ι) := ∑ j : {k : κ // c k = g}, z j.val * A i j.val
  have hsplit {R : Type} [AddCommMonoid R] (F : κ → R) :
      (∑ k : κ, F k) = ∑ g : γ, ∑ k : {k : κ // c k = g}, F k.val := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv c).symm _ _
      (fun k => by simp [Equiv.sigmaFiberEquiv])
  calc
    _ = ∑ i : ι, ‖∑ g, Y g i‖ ^ 2 := by simp only [hsplit (fun k => z k * A _ k), Y]
    _ ≤ ∑ i : ι, (Fintype.card γ : ℝ) * ∑ g, ‖Y g i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ (∑ g : γ, ‖Y g i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
        _ ≤ _ := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : γ => (1 : ℝ))
            (fun g => ‖Y g i‖)
    _ = (Fintype.card γ : ℝ) * ∑ g : γ, ∑ i : ι, ‖Y g i‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card γ : ℝ) * ∑ g : γ, b * ∑ j : {k : κ // c k = g}, ‖z j.val‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun g _ => h g (fun k => z k.val)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, ← hsplit (fun k => ‖z k‖ ^ 2), mul_assoc]

private theorem columnPair_exists {S : Set (Ideal Integer)} {N : ℝ}
    (n₁ n₂ : SieveNormSpec.Band S N) (hne : n₁ ≠ n₂)
    (hr : QuadraticSpec.residue 4 (normalizedGenerator n₁.val) =
      QuadraticSpec.residue 4 (normalizedGenerator n₂.val)) :
    ∃ d b c, ColumnPair n₁ n₂ d b c := by
  let d : NonzeroIdeal := ⟨n₁.val.val ⊔ n₂.val.val, fun he =>
    n₁.val.property (le_bot_iff.mp ((show n₁.val.val ≤ _ from le_sup_left).trans he.le))⟩
  let b := (multiplesEquiv d).symm ⟨n₁.val, le_sup_left⟩
  let c := (multiplesEquiv d).symm ⟨n₂.val, le_sup_right⟩
  have hb : n₁.val.val = d.val * b.val :=
    (congrArg (fun p : {m : NonzeroIdeal // m.val ≤ d.val} => p.val.val)
      ((multiplesEquiv d).apply_symm_apply ⟨n₁.val, le_sup_left⟩)).symm
  have hc : n₂.val.val = d.val * c.val :=
    (congrArg (fun p : {m : NonzeroIdeal // m.val ≤ d.val} => p.val.val)
      ((multiplesEquiv d).apply_symm_apply ⟨n₂.val, le_sup_right⟩)).symm
  refine ⟨d, b, c, hb, hc, ?_, ?_, hr⟩
  · have hmul : d.val * (b.val ⊔ c.val) = d.val * ⊤ := by
      rw [Ideal.mul_sup, ← hb, ← hc, ← Ideal.one_eq_top, mul_one]
    exact mul_left_cancel₀ d.property hmul
  · intro he
    exact hne (Subtype.ext (Subtype.ext (hb.trans (he ▸ hc.symm))))


private theorem offDiagonal_gram {moduli S} (hS : ValidExclusions moduli S)
    {M N : ℝ} (hM : 1 ≤ M)
    {n₁ n₂ : SieveNormSpec.Band S N} {d b c : NonzeroIdeal}
    (hn : ColumnPair n₁ n₂ d b c) :
    (∑ m ∈ idealFinset (3 * M), (sieveWeight (q m.val / M) : ℂ) *
      (quadraticSymbol n₁.val (normalizedGenerator m) *
        star (quadraticSymbol n₂.val (normalizedGenerator m)))) =
      rowKernel sieveWeight M d b c := by
  have hd := good_mul_left hn.1 n₁.property.1
  have hq (m : NonzeroIdeal) : quadraticSymbol d (normalizedGenerator m) ^ 2 =
      if Coprime m.val d.val then 1 else 0 := by
    by_cases h : Coprime m.val d.val
    · rw [ite_eq_left h]
      exact quadratic_sq_on_unit hS hd _ (unit_of_coprime (by simpa only [Coprime, sup_comm] using h))
    · have h' : ¬ Coprime d.val m.val := by simpa only [Coprime, sup_comm] using h
      rw [entry_zero_of_common_prime hS hd h', ite_eq_right h, zero_pow (by decide : 2 ≠ 0)]
  let F (m : NonzeroIdeal) :=
    if Coprime m.val d.val then (sieveWeight (q m.val / M) : ℂ) * pairCharacter b c m else 0
  change _ = ∑ᶠ m, F m
  rw [finsum_eq_sum_of_support_subset (s := idealFinset (3 * M)) _ (by
    intro m hm
    have hw : sieveWeight (q m.val / M) ≠ 0 := fun hz => hm (by simp [F, hz])
    exact mem_idealFinset.mpr ((div_le_iff₀ (by linarith : 0 < M)).mp
      (isWeight_sieveWeight.2.1 hw).2))]
  apply Finset.sum_congr rfl
  intro m _
  have hreal : star (quadraticSymbol n₂.val (normalizedGenerator m)) =
      quadraticSymbol n₂.val (normalizedGenerator m) := by
    rcases quadratic_values hS n₂.property.1 (normalizedGenerator m) with h | h | h <;> simp [h]
  rw [hreal]
  have hden (I J K : NonzeroIdeal) (h : K.val = I.val * J.val) :
      quadraticSymbol K (normalizedGenerator m) =
        quadraticSymbol I (normalizedGenerator m) * quadraticSymbol J (normalizedGenerator m) :=
    Symbols.symbol_mul_denominator 2 1 I J K _ h
  rw [hden d b _ hn.1, hden d c _ hn.2.1, ← mul_mul_mul_comm, ← pow_two, hq]
  split_ifs with hm
  · simp [F, hm, pairCharacter]
  · simp [F, hm]

private theorem q_column_factors {N S} {n₁ n₂ : SieveNormSpec.Band S N} {d b c : NonzeroIdeal}
    (hn : ColumnPair n₁ n₂ d b c) :
    q d.val ≤ 2 * N ∧ Real.sqrt (q b.val * q c.val) ≤ 2 * N := by
  have hd : q d.val ≤ 2 * N :=
    (divides_norm_le (I := n₁.val) (J := d) (hn.1 ▸ Ideal.mul_le_left)).trans n₁.property.2.2.2.le
  have hb : q b.val ≤ 2 * N :=
    (divides_norm_le (I := n₁.val) (J := b) (hn.1 ▸ Ideal.mul_le_right)).trans n₁.property.2.2.2.le
  have hc : q c.val ≤ 2 * N :=
    (divides_norm_le (I := n₂.val) (J := c) (hn.2.1 ▸ Ideal.mul_le_right)).trans n₂.property.2.2.2.le
  exact ⟨hd, Real.sqrt_le_iff.mpr ⟨(q_pos b).le.trans hb,
    (mul_le_mul hb hc (q_pos c).le ((q_pos b).le.trans hb)).trans_eq (pow_two _).symm⟩⟩

private theorem normBand_card {S : Set (Ideal Integer)} {X : ℝ}
    [Fintype (SieveNormSpec.Band S X)] :
    Fintype.card (SieveNormSpec.Band S X) ≤ (idealFinset (2 * X)).card := by
  let f (m : SieveNormSpec.Band S X) : ↥(idealFinset (2 * X)) :=
    ⟨m.val, mem_idealFinset.mpr m.property.2.2.2.le⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun j : ↥(idealFinset (2 * X)) => j.val) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem weight_majorizes_band {S : Set (Ideal Integer)} {M : ℝ} (hM : 1 ≤ M)
    [Fintype (SieveNormSpec.Band S M)] (Y : NonzeroIdeal → ℝ) (hY : ∀ m, 0 ≤ Y m) :
    (∑ m : SieveNormSpec.Band S M, Y m.val) ≤
      ∑ m ∈ idealFinset (3 * M), sieveWeight (q m.val / M) * Y m := by
  let s : Finset NonzeroIdeal := Finset.univ.image (fun m : SieveNormSpec.Band S M => m.val)
  let w (m : NonzeroIdeal) := sieveWeight (q m.val / M)
  have hsubset : s ⊆ idealFinset (3 * M) := by
    intro m hm
    obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hm
    exact mem_idealFinset.mpr (le_trans m'.property.2.2.2.le (by linarith))
  have hweight (m : SieveNormSpec.Band S M) : 1 ≤ w m.val := by
    have ha : M ≤ q m.val.val := m.property.2.2.1
    have hb : q m.val.val ≤ 2 * M := m.property.2.2.2.le
    have hp : 0 < M := by linarith
    exact isWeight_sieveWeight.2.2.2 _ ⟨(le_div_iff₀ hp).mpr (by simpa only [one_mul] using ha), (div_le_iff₀ hp).mpr hb⟩
  calc
    _ ≤ ∑ m : SieveNormSpec.Band S M, w m.val * Y m.val :=
      Finset.sum_le_sum fun m _ => le_mul_of_one_le_left (hY _) (hweight m)
    _ = ∑ m ∈ s, w m * Y m := by
      dsimp only [s]
      symm
      exact Finset.sum_image (fun a _ b _ h => Subtype.ext h)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun m _ _ => mul_nonneg (isWeight_sieveWeight.2.2.1 _) (hY _))

set_option maxHeartbeats 700000 in
theorem preliminaryBound : preliminaryBoundStatement := by
  classical
  intro moduli S hS
  refine ⟨fun X _ => ⟨(ZSieveNorm.least_bound S _ _ X.1.property X.2.property).1.1, ?_⟩, ?_⟩
  · have h := X.1.property
    change 1 ≤ X.1.val at h
    positivity
  intro ε hε
  obtain ⟨C, hC, hdual⟩ := dualWeight_bound sieveWeight isWeight_sieveWeight
  obtain ⟨A, hA, hcount⟩ := ideal_count_linear
  obtain ⟨B, hB, hdiv⟩ := ZCount.divisor_power_bound 1 ε zero_le_one hε
  let I4 : NonzeroIdeal := ⟨principal 4, (principal_nonzero _).mpr (by decide)⟩
  let γ := QuadraticSpec.Residues 4
  letI : Finite γ := Symbols.finite_residue I4
  letI : Fintype γ := Fintype.ofFinite _
  let R : ℝ := Fintype.card γ
  have hR : 0 < R := by
    haveI : Nonempty γ := ⟨0⟩
    change (0 : ℝ) < (Fintype.card γ : ℝ)
    exact Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨R * (3 * A + 4 * C * B * A), by positivity, fun X hX => ?_⟩
  let M := X.1.val
  let N := X.2.val
  let D := 2 * M * N
  have hM : 1 ≤ M := X.1.property
  have hN : 1 ≤ N := X.2.property
  have hD : 1 ≤ D := by
    dsimp only [D]
    nlinarith [mul_le_mul hM hN zero_le_one (by linarith : 0 ≤ M)]
  have hDe : 1 ≤ D ^ ε := Real.one_le_rpow hD hε.le
  let BM := SieveNormSpec.Band S M
  let BN := SieveNormSpec.Band S N
  letI : Finite BM := ZSieveNorm.finite_band S M
  letI : Finite BN := ZSieveNorm.finite_band S N
  letI : Fintype BM := Fintype.ofFinite _
  letI : Fintype BN := Fintype.ofFinite _
  let c (n : BN) : γ := QuadraticSpec.residue 4 (normalizedGenerator n.val)
  let F (m : NonzeroIdeal) (n : BN) := quadraticSymbol n.val (normalizedGenerator m)
  let w (m : NonzeroIdeal) := sieveWeight (q m.val / M)
  let s := idealFinset (3 * M)
  let b := 3 * A * M + 4 * C * B * A * D ^ ε * N ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hdiag (n : BN) : ‖∑ m ∈ s, (w m : ℂ) * (F m n * star (F m n))‖ ≤ 3 * A * M := by
    have h1 (m : NonzeroIdeal) : ‖(w m : ℂ) * (F m n * star (F m n))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg
        (isWeight_sieveWeight.2.2.1 _)]
      have hf : ‖F m n‖ ≤ 1 := quadratic_norm_le_one hS n.property.1 _
      have hw : w m ≤ 1 := sieveWeight_le_one _
      exact (mul_le_of_le_one_left (by positivity) hw).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hf).trans hf)
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => h1 m)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (hcount _).trans_eq (by rw [max_eq_right (by positivity)]; ring)
  have hoff (j k : BN) (hjk : j ≠ k) (hc : c j = c k) :
      ‖∑ m ∈ s, (w m : ℂ) * (F m j * star (F m k))‖ ≤ 2 * C * B * N * D ^ ε := by
    obtain ⟨d, a, b', hp⟩ := columnPair_exists j k hjk hc
    have ⟨hqd, hqs⟩ := q_column_factors hp
    have hqd' : q d.val ≤ D := hqd.trans (by dsimp [D]; nlinarith)
    have hτ : (idealDivisorCount d : ℝ) ≤ B * D ^ ε := by
      have hh := hdiv d
      rw [Real.rpow_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (q_pos d).le hqd' hε.le) hB.le)
    rw [show (∑ m ∈ s, (w m : ℂ) * (F m j * star (F m k))) = rowKernel sieveWeight M d a b' from
      offDiagonal_gram hS hM hp]
    refine (rowKernel_abs_bound sieveWeight isWeight_sieveWeight hC hdual hS hM hN hp).trans ?_
    calc
      _ ≤ (C * (2 * N)) * (B * D ^ ε) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqs hC.le) hτ (by positivity) (by positivity)
      _ = _ := by ring
  have hlocal (g : γ) (z : {n : BN // c n = g} → ℂ) :
      (∑ m : BM, ‖∑ n : {n : BN // c n = g}, z n * F m.val n.val‖ ^ 2) ≤
        b * ∑ n : {n : BN // c n = g}, ‖z n‖ ^ 2 := by
    have hm := weight_majorizes_band (S := S) hM
      (fun m => ‖∑ n : {n : BN // c n = g}, z n * F m n.val‖ ^ 2)
      (fun _ => sq_nonneg _)
    refine hm.trans ?_
    have hgram := weighted_gram_bound s w (fun m (n : {n : BN // c n = g}) => F m n.val) z
      (show 0 ≤ 2 * C * B * N * D ^ ε by positivity)
      (fun n => hdiag n.val)
      (fun j k hjk => hoff j.val k.val (fun h => hjk (Subtype.ext h))
        (j.property.trans k.property.symm))
    refine hgram.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hsub : Fintype.card {n : BN // c n = g} ≤ Fintype.card BN :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hnat := hsub.trans (normBand_card (S := S) (X := N))
    have hreal : (Fintype.card {n : BN // c n = g} : ℝ) ≤ (idealFinset (2 * N)).card := by
      exact_mod_cast hnat
    have hcol : (Fintype.card {n : BN // c n = g} : ℝ) ≤ A * (2 * N) :=
      hreal.trans (by simpa only [max_eq_right (by positivity : 0 ≤ 2 * N)] using hcount (2 * N))
    dsimp [b]
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left hcol
      (show 0 ≤ 2 * C * B * N * D ^ ε by positivity)).trans_eq ?_
    ring
  have hBnd : SieveNormSpec.IsBound S M N (R * b) := by
    refine ⟨mul_nonneg hR.le hb, fun z => ?_⟩
    have hbnd := restrict_column_classes (ι := BM) c (fun m n => F m.val n) z b hlocal
    unfold SieveNormSpec.outputMass SieveNormSpec.mass
    simp only [finsum_eq_sum_of_fintype]
    exact hbnd
  change SieveNormSpec.sieveBoundValue S M N ≤ R * (3 * A + 4 * C * B * A) * D ^ ε * (M + N ^ 2)
  refine ((ZSieveNorm.least_bound S M N hM hN).2 hBnd).trans ?_
  have hh : 3 * A * M ≤ 3 * A * D ^ ε * M := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hDe) (by positivity)
  have hcross₁ : 0 ≤ 3 * A * D ^ ε * N ^ 2 := by positivity
  have hcross₂ : 0 ≤ 4 * C * B * A * D ^ ε * M := by positivity
  calc
    R * b ≤ R * ((3 * A + 4 * C * B * A) * D ^ ε * (M + N ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hR.le
      dsimp only [b]
      linarith
    _ = _ := by ring


private theorem squarefreeProduct_eq (I J : NonzeroIdeal) :
    squarefreeProduct I J = idealSquarefreePart (mulIdeal I J) := by
  unfold squarefreeProduct idealSquarefreePart
  simp_rw [valuation_mul (I := I) (J := J) (K := mulIdeal I J) rfl]

private theorem join_split (I : NonzeroIdeal) :
    mulIdeal (splitByExponent I (· % 2))
      (mulIdeal (splitByExponent I (· / 2)) (splitByExponent I (· / 2))) = I := by
  apply ideals_eq_of_valuation
  intro p
  let a := splitByExponent I (· % 2)
  let l := splitByExponent I (· / 2)
  change idealValuation p (mulIdeal a (mulIdeal l l)) = _
  have h₁ := valuation_mul (I := a) (J := mulIdeal l l) (K := mulIdeal a (mulIdeal l l)) rfl p
  have h₂ := valuation_mul (I := l) (J := l) (K := mulIdeal l l) rfl p
  rw [h₁, h₂]
  dsimp only [a, l]
  rw [valuation_splitByExponent I (· % 2) rfl, valuation_splitByExponent I (· / 2) rfl]
  omega

/-- Reindexing by the squarefree part after multiplying by a fixed squarefree ideal. -/
private def squarefreeShift (e : NonzeroIdeal) (a : SquarefreeIdeal) : SquarefreeIdeal :=
  ⟨splitByExponent (mulIdeal a.val e) (· % 2), fun p => by
    rw [valuation_splitByExponent _ _ rfl]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))⟩

private theorem squarefreeShift_val (e : NonzeroIdeal) (a : SquarefreeIdeal) :
    (squarefreeShift e a).val.val = squarefreeProduct a.val e := by
  change (splitByExponent (mulIdeal a.val e) (· % 2)).val = _
  rw [squarefree_split_val, squarefreeProduct_eq]

private theorem squarefreeShift_involutive (e : NonzeroIdeal) (he : IsSquarefree e) :
    Function.Involutive (squarefreeShift e) := by
  intro a
  apply Subtype.ext
  apply ideals_eq_of_valuation
  intro p
  have h (a : SquarefreeIdeal) : idealValuation p (squarefreeShift e a).val =
      (idealValuation p a.val + idealValuation p e) % 2 := by
    change idealValuation p (splitByExponent _ _) = _
    rw [valuation_splitByExponent _ _ rfl, valuation_mul (I := a.val) (J := e) rfl]
  rw [h, h]
  have ha : idealValuation p a.val ≤ 1 := a.property p
  have he' : idealValuation p e ≤ 1 := he p
  omega

private theorem squarefreeShift_character {moduli S} (hS : ValidExclusions moduli S)
    {b c e : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (heb : Coprime e.val b.val) (hec : Coprime e.val c.val) (a : SquarefreeIdeal) :
    pairCharacter b c a.val * pairCharacter b c e =
      pairCharacter b c (squarefreeShift e a).val := by
  let I := mulIdeal a.val e
  let l := splitByExponent I (· / 2)
  have hl : e.val ≤ l.val := by
    rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors l.property e.property,
      Multiset.le_iff_count]
    intro p
    rw [← valuation_count, ← valuation_count]
    change idealValuation p (splitByExponent (mulIdeal a.val e) (· / 2)) ≤ idealValuation p e
    rw [valuation_splitByExponent _ _ rfl, valuation_mul (I := a.val) (J := e) rfl]
    have ha : idealValuation p a.val ≤ 1 := a.property p
    omega
  have hcp {q' : NonzeroIdeal} (h : Coprime e.val q'.val) : Coprime l.val q'.val :=
    top_unique (h ▸ sup_le_sup_right hl q'.val)
  have hsplit : mulIdeal (squarefreeShift e a).val (mulIdeal l l) = mulIdeal a.val e :=
    join_split I
  rw [← pairCharacter_mul (ideal_odd hS hb) (ideal_odd hS hc), ← hsplit,
    pairCharacter_mul (ideal_odd hS hb) (ideal_odd hS hc),
    pairCharacter_mul (ideal_odd hS hb) (ideal_odd hS hc), ← pow_two, pairCharacter_sq hS hb hc,
    ite_eq_left ⟨hcp heb, hcp hec⟩, mul_one]

/-- The summand before reindexing the retained dual sum has the grouped
coefficient used in the cancellation statement. -/
private theorem retained_dual_main_term {moduli S} (hS : ValidExclusions moduli S)
    {b c e : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (heb : Coprime e.val b.val) (hec : Coprime e.val c.val) (he : IsSquarefree e)
    (a : SquarefreeIdeal) (U : ℝ → ℂ) {M P : ℝ} (hM : 0 < M) (hP : 0 < P) :
    let a' := (squarefreeShift e a).val
    ((M / Real.sqrt P : ℝ) : ℂ) *
      ((idealMobius e : ℂ) * pairCharacter b c e / q e.val) *
      pairCharacter b c a.val * radialMain U (Real.sqrt (P * q e.val / (M * q a.val.val))) =
      pairCharacter b c a' * (idealMobius e : ℂ) *
        (Real.sqrt (q a'.val / (q (squarefreeProduct a' e) * q e.val)) : ℂ) *
        radialMain U (Real.sqrt (M / q a'.val)) := by
  intro a'
  have ha : squarefreeProduct a' e = a.val.val := by
    rw [← squarefreeShift_val e (squarefreeShift e a), squarefreeShift_involutive e he a]
  have hq := q_pos a.val
  have hq' := q_pos a'
  have hqe := q_pos e
  have hfac : M / Real.sqrt P / q e.val * Real.sqrt (P * q e.val / (M * q a.val.val)) =
      Real.sqrt (q a'.val / (q a.val.val * q e.val)) * Real.sqrt (M / q a'.val) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ q a'.val / (q a.val.val * q e.val))]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, Real.sq_sqrt hP.le,
      Real.sq_sqrt (by positivity)]
    field_simp [hM.ne', hP.ne', hq.ne', hq'.ne', hqe.ne']
  rw [ha]
  unfold radialMain
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hχ := squarefreeShift_character hS hb hc heb hec a
  change pairCharacter b c a.val * pairCharacter b c e = pairCharacter b c a' at hχ
  rw [← hχ]
  have hcast := congrArg Complex.ofReal hfac
  push_cast at hcast ⊢
  linear_combination ((idealMobius e : ℂ) * pairCharacter b c a.val * pairCharacter b c e *
    (idealDensity : ℂ) * (∫ t : ℝ in Set.Ioi 0, U (t ^ 2))) * hcast


/-- Inclusion over the prime divisors gives the coprimality density. -/
theorem eulerDensity_divisor_sum (I : NonzeroIdeal) (hI : IsSquarefree I) :
    (∑ᶠ r : NonzeroIdeal, if I.val ≤ r.val then (idealMobius r : ℝ) / q r.val else 0) =
      eulerDensity I := by
  classical
  calc
    _ = ∑ᶠ r : NonzeroIdeal, if I.val ≤ r.val then
          ∏ p ∈ primes r, -(q p)⁻¹ else 0 := by
      apply finsum_congr
      intro r
      split_ifs with hr
      · have hs := squarefree_of_le hI hr
        have hnorm : q r.val = ∏ p ∈ primes r, q p := by
          rw [← prod_primes_eq r hs, q_prod _ (fun p hp => (prime_mem_primes hp).ne_zero)]
        rw [mobius_real r hs, hnorm, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        simp only [neg_one_mul]
      · rfl
    _ = ∑ t ∈ (primes I).powerset, ∏ p ∈ t, -(q p)⁻¹ :=
      sum_over_squarefree_divisors I hI (fun t => ∏ p ∈ t, -(q p)⁻¹)
    _ = _ := by
      rw [eulerDensity_eq]
      simpa only [sub_eq_add_neg] using
        (Finset.prod_one_add (f := fun p => -(q p)⁻¹) (primes I)).symm

theorem coprime_radial_main (I : NonzeroIdeal) (hI : IsSquarefree I) (U : ℝ → ℂ) (Z : ℝ) :
    (∑ᶠ r : NonzeroIdeal, if I.val ≤ r.val then
      (idealMobius r : ℂ) * radialMain U (Z / q r.val) else 0) =
      (eulerDensity I : ℂ) * radialMain U Z := by
  have hfun : Function.HasFiniteSupport
      (fun r : NonzeroIdeal => if I.val ≤ r.val then (idealMobius r : ℝ) / q r.val else 0) := by
    apply (finite_divisors I).subset
    intro r hr
    by_contra hn
    exact hr (ite_eq_right hn)
  have hmap :
      Complex.ofReal (∑ᶠ r : NonzeroIdeal, if I.val ≤ r.val then (idealMobius r : ℝ) / q r.val else 0) =
        ∑ᶠ r : NonzeroIdeal, Complex.ofReal
          (if I.val ≤ r.val then (idealMobius r : ℝ) / q r.val else 0) :=
    Complex.ofRealCLM.toAddMonoidHom.map_finsum hfun
  rw [← eulerDensity_divisor_sum I hI, hmap, finsum_mul]
  apply finsum_congr
  intro r
  split_ifs
  · simp only [radialMain, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast]
    ring
  · simp


/-- The two sums of main terms before subtracting the small-squarefree-part rows.
The retained dual rows are tested at the squarefree part of the product with e. -/
theorem retainedMain_eq_removedMain : retainedMainEqualityStatement := by
  classical
  intro moduli S hS M N hM W hW n₁ n₂ d b c bc bcd hn hbc hbcd K
  intro P
  have hP : 0 < P := mul_pos (q_pos b) (q_pos c)
  obtain ⟨hd, hcop⟩ := columnFactors hn hbc
  have hb := good_mul_right hn.1 n₁.property.1
  have hc := good_mul_right hn.2.1 n₂.property.1
  have hE (e : NonzeroIdeal) (he : d.val ≤ e.val) :
      Coprime e.val b.val ∧ Coprime e.val c.val := by
    have h : Coprime e.val bc.val := top_unique
      ((show d.val ⊔ bc.val = ⊤ by simpa only [Coprime, sup_comm] using hcop) ▸
        sup_le_sup_right he bc.val)
    simpa only [Coprime, hbc, ← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff] using h
  let f (a : SquarefreeIdeal) (e : NonzeroIdeal) : ℝ :=
    if d.val ≤ e.val then (idealMobius e : ℝ) *
      Real.sqrt (q a.val.val / (q (squarefreeProduct a.val e) * q e.val))
    else 0
  let T (p : NonzeroIdeal × SquarefreeIdeal) : ℂ :=
    if q p.2.val.val ≤ K then
      pairCharacter b c p.2.val * (eulerDensity bc : ℂ) * (f p.2 p.1 : ℂ) *
        radialMain (dualWeight W) (Real.sqrt (M / q p.2.val.val))
    else 0
  have hsmall : {a : SquarefreeIdeal | q a.val.val ≤ K}.Finite :=
    (ZCount.ideals_up_to_finite K).preimage Subtype.val_injective.injOn
  have hT : T.HasFiniteSupport := by
    apply ((finite_divisors d).prod hsmall).subset
    intro p hp
    constructor
    · by_contra hn
      change ¬ d.val ≤ p.1.val at hn
      exact hp (by
        simp only [T, f, hn, ite_false, Complex.ofReal_zero, mul_zero, zero_mul, ite_self])
    · by_contra hn
      exact hp (ite_eq_right hn)
  have hT' : (fun p : SquarefreeIdeal × NonzeroIdeal => T p.swap).HasFiniteSupport :=
    hT.preimage (Equiv.prodComm SquarefreeIdeal NonzeroIdeal).injective.injOn
  calc
    _ = ∑ᶠ e : NonzeroIdeal, ∑ᶠ a : SquarefreeIdeal, T (e, a) := by
      apply finsum_congr
      intro e
      by_cases he : d.val ≤ e.val
      · rw [ite_eq_left he]
        have hs := squarefree_of_le hd he
        let shift : SquarefreeIdeal ≃ SquarefreeIdeal :=
          (squarefreeShift_involutive e hs).toPerm _
        rw [← finsum_comp_equiv shift]
        apply finsum_congr
        intro a
        have hshift : squarefreeShift e (shift a) = a := squarefreeShift_involutive e hs a
        have hsq : squarefreeProduct (shift a).val e = a.val.val := by
          rw [← squarefreeShift_val, hshift]
        dsimp only [T, f]
        rw [hsq, ite_eq_left he]
        split_ifs
        · have hh := retained_dual_main_term hS hb hc (hE e he).1 (hE e he).2 hs (shift a)
            (dualWeight W) hM hP
          rw [hh, hshift]
          push_cast
          ring
        · rfl
      · simp only [T, f, he, ite_false, Complex.ofReal_zero, mul_zero, zero_mul, ite_self,
          finsum_zero]
    _ = ∑ᶠ a : SquarefreeIdeal, ∑ᶠ e : NonzeroIdeal, T (e, a) := by
      rw [← finsum_curry T hT, ← finsum_comp_equiv (Equiv.prodComm _ _)]
      exact finsum_curry (fun p => T p.swap) hT'
    _ = _ := by
      apply finsum_congr
      intro a
      dsimp only [T]
      by_cases ha : q a.val.val ≤ K
      · simp only [ha, ite_true]
        have hf : (f a).HasFiniteSupport := by
          apply (finite_divisors d).subset
          intro e he
          by_contra hh
          exact he (ite_eq_right hh)
        have hcast : Complex.ofReal (∑ᶠ e, f a e) = ∑ᶠ e, Complex.ofReal (f a e) :=
          Complex.ofRealCLM.toAddMonoidHom.map_finsum hf
        simp only [← finsum_mul, ← mul_finsum, ← hcast]
        rw [mul_assoc (pairCharacter b c a.val), ← Complex.ofReal_mul]
        change pairCharacter b c a.val * (dualCoefficient d bc a.val : ℂ) * _ = _
        rw [mainCoefficient d bc bcd a.val hd a.property hbcd hcop]
        unfold radialMain
        rw [radial_integrals_agree W hW]
      · simp [ha]

end

end LocalUniformity.Eisenstein.ZSieveKernel

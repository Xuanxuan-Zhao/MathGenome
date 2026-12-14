import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SieveWeights
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace LocalUniformity.SieveWeights

open SieveWeightSpec
noncomputable section

private def residueProduct {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (a : ℕ) (z : Fin d → ZMod a) : ZMod a :=
  ∏ i, ((t i : ZMod a) + ∑ j, (A i j : ZMod a) * z j)

private theorem residueDensity_eq {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (a : ℕ) [NeZero a] :
    residueDensity A t a = 𝔼 z : Fin d → ZMod a, (if residueProduct A t a z = 0 then 1 else 0) := by
  classical
  unfold residueDensity; rw [dite_eq_right (NeZero.ne a)]; rfl

private theorem cast_affineProduct {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (a : ℕ) (z : Fin d → ℤ) :
    (affineProduct A t z : ZMod a) = residueProduct A t a (fun j => (z j : ZMod a)) := by
  simp [affineProduct, affineValue, residueProduct, Int.cast_sum, Int.cast_prod]

private theorem expect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : ∀ i, κ i → ℝ) :
    (𝔼 z : ∀ i, κ i, ∏ i, f i (z i)) = ∏ i, 𝔼 x, f i x := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]

theorem squarefreeDensity : squarefreeDensityStatement := by
  classical
  intro m d A t a ha
  let : NeZero a := ⟨ha.ne_zero⟩
  let ι := ↥a.primeFactors
  let p : ι → ℕ := Subtype.val
  have hp (i : ι) : (p i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hprod : ∏ i, p i = a := by
    change (∏ i ∈ a.primeFactors.attach, id (i : ℕ)) = a
    rw [Finset.prod_attach]
    exact Nat.prod_primeFactors_of_squarefree ha
  have (i : ι) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  obtain ⟨e, eu, he, heu⟩ := LocalUniformity.Congruences.chineseRemainder p
    (fun i => (hp i).pos)
    (fun i j hij => (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hij (Subtype.ext h)))
  let E : ZMod a ≃+* (∀ i, ZMod (p i)) := hprod ▸ e
  have hE (x : ℤ) (i : ι) : E (x : ZMod a) i = (x : ZMod (p i)) := by
    dsimp [E]
    clear E heu eu
    change (hprod ▸ e : ZMod a ≃+* (∀ i, ZMod (p i))) (x : ZMod a) i = _
    generalize ∏ i, p i = n at e he hprod
    subst n
    exact he x i
  let F : (Fin d → ZMod a) ≃ (∀ i : ι, Fin d → ZMod (p i)) :=
    (Equiv.piCongrRight fun _ => E.toEquiv).trans (Equiv.piComm (fun (_ : Fin d) (i : ι) => ZMod (p i)))
  have hz (z : Fin d → ZMod a) :
      residueProduct A t a z = 0 ↔ ∀ i, residueProduct A t (p i) (F z i) = 0 := by
    have heq (i : ι) : E (residueProduct A t a z) i = residueProduct A t (p i) (F z i) := by
      simp only [residueProduct, map_prod, map_add, map_sum, map_mul, Finset.prod_apply,
        Finset.sum_apply, Pi.add_apply, Pi.mul_apply, hE]
      rfl
    constructor
    · intro h i
      rw [← heq, h, map_zero]
      rfl
    · intro h
      apply E.injective
      rw [map_zero]
      funext i
      exact (heq i).trans (h i)
  rw [residueDensity_eq, alpha, ArithmeticFunction.prodPrimeFactors_apply ha.ne_zero,
    ← Finset.prod_attach a.primeFactors (residueDensity A t)]
  trans (𝔼 z : ∀ i : ι, Fin d → ZMod (p i),
    ∏ i, (if residueProduct A t (p i) (z i) = 0 then (1 : ℝ) else 0))
  · apply Fintype.expect_equiv F
    intro z
    by_cases h : residueProduct A t a z = 0
    · simp [h, hz z |>.mp h]
    · obtain ⟨i, hi⟩ := not_forall.mp (mt (hz z).mpr h)
      rw [ite_eq_right h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · rw [expect_pi_prod (fun i z => if residueProduct A t (p i) z = 0 then (1 : ℝ) else 0)]
    exact Finset.prod_congr rfl fun i _ => (residueDensity_eq A t (p i)).symm

private theorem primeProduct_squarefree (q₀ R : ℕ) :
    Squarefree (primeProduct q₀ R) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hn
    exact Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hn
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.squarefree

theorem mem_sieveDivisors {q₀ R b : ℕ} :
    b ∈ sieveDivisors q₀ R ↔ b ∣ primeProduct q₀ R ∧ b ≤ R := by
  simp [sieveDivisors, Nat.mem_divisors, (primeProduct_squarefree q₀ R).ne_zero]


/-- The minor condition is equivalent to the source's rational nonproportionality. -/
theorem rowHypotheses_iff {m d : ℕ} (A : Rows m d) :
    RowHypotheses A ↔
      (∀ i, ∃ j, A i j ≠ 0) ∧
        ∀ i k, i ≠ k → ¬ ∃ c : ℚ, ∀ j, (A k j : ℚ) = c * (A i j : ℚ) := by
  constructor
  · rintro ⟨hne, hminor⟩
    refine ⟨hne, ?_⟩
    rintro i k hik ⟨c, hc⟩
    obtain ⟨j, l, hjl⟩ := hminor i k hik
    apply hjl
    have hz : ((A i j * A k l - A i l * A k j : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hc l, hc j]
      ring
    exact_mod_cast hz
  · rintro ⟨hne, hnonprop⟩
    refine ⟨hne, ?_⟩
    intro i k hik
    by_contra! hzero
    obtain ⟨j, hj⟩ := hne i
    refine hnonprop i k hik ⟨(A k j : ℚ) / (A i j : ℚ), ?_⟩
    intro l
    have hj' : (A i j : ℚ) ≠ 0 := by exact_mod_cast hj
    rw [div_mul_eq_mul_div, eq_div_iff hj']
    have hh : (A i j : ℚ) * A k l = (A i l : ℚ) * A k j := by
      exact_mod_cast sub_eq_zero.mp (hzero j l)
    simpa only [mul_comm] using hh

/-- The divisors used at level R are exactly the squarefree numbers up to R
whose prime factors exceed the fixed cutoff. -/
theorem mem_sieveDivisors_iff {q₀ R b : ℕ} :
    b ∈ sieveDivisors q₀ R ↔
      Squarefree b ∧ b ≤ R ∧ ∀ p ∈ b.primeFactors, q₀ < p := by
  have hP := primeProduct_squarefree q₀ R
  have hpf : (primeProduct q₀ R).primeFactors = sievePrimes q₀ R :=
    Nat.primeFactors_prod (fun _ h => (Finset.mem_filter.mp h).2)
  rw [mem_sieveDivisors]
  constructor
  · rintro ⟨hb, hbR⟩
    refine ⟨hP.squarefree_of_dvd hb, hbR, ?_⟩
    intro p hp
    have hp' := Nat.primeFactors_mono hb hP.ne_zero hp
    rw [hpf] at hp'
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp').1).1
  · rintro ⟨hsq, hbR, hp⟩
    refine ⟨?_, hbR⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hP.ne_zero,
      hpf]
    intro p hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp p hp',
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp')).trans hbR⟩,
      Nat.prime_of_mem_primeFactors hp'⟩

private theorem residue_frequency {S a : ℕ} (hS : 0 < S) (ha : 0 < a)
    [NeZero a] (v : ZMod a) :
    |(𝔼 n : Fin S, (if ((n : ℕ) : ZMod a) = v then (1 : ℝ) else 0)) -
      (a : ℝ)⁻¹| ≤ (S : ℝ)⁻¹ := by
  classical
  have hv := ZMod.val_lt v
  have hcount : (∑ n : Fin S, (if ((n : ℕ) : ZMod a) = v then (1 : ℝ) else 0)) =
      (S / a : ℕ) + (if v.val < S % a then 1 else 0) := by
    conv_lhs =>
      rw [Fin.sum_univ_eq_sum_range (fun n => if (n : ZMod a) = v then (1 : ℝ) else 0)]
    have heq (n : ℕ) : (n : ZMod a) = v ↔ n ≡ v.val [MOD a] := by
      nth_rw 1 [← ZMod.natCast_zmod_val v]
      exact ZMod.natCast_eq_natCast_iff _ _ _
    simp_rw [heq]
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ ha, Nat.mod_eq_of_lt hv]
    push_cast
    split_ifs <;> norm_num
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, hcount]
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hmod : (↑(S % a) : ℝ) < a := by exact_mod_cast Nat.mod_lt S ha
  have hdiv : (S : ℝ) = (a : ℝ) * (↑(S / a) : ℝ) + ↑(S % a) := by
    exact_mod_cast (Nat.div_add_mod S a).symm
  rw [abs_le]
  split_ifs <;> constructor <;> field_simp <;> nlinarith [show (0 : ℝ) ≤ ↑(S % a) by positivity]

private theorem residue_expect_error {S a : ℕ} (hS : 0 < S) (ha : 0 < a)
    [NeZero a] (f : ZMod a → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    |(𝔼 n : Fin S, f ((n : ℕ) : ZMod a)) - (𝔼 x : ZMod a, f x)| ≤ (a : ℝ) / S := by
  classical
  let w (x : ZMod a) : ℝ := 𝔼 n : Fin S, (if ((n : ℕ) : ZMod a) = x then 1 else 0)
  have hf : (𝔼 n : Fin S, f ((n : ℕ) : ZMod a)) = ∑ x, w x * f x := by
    simp only [w, Finset.expect_mul, ← Finset.expect_sum_comm, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, mem_univ, ite_true]
  rw [hf, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul, mul_sum, ← sum_sub_distrib]
  calc
    |∑ x, (w x * f x - (a : ℝ)⁻¹ * f x)| ≤
        ∑ x, |w x * f x - (a : ℝ)⁻¹ * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ZMod a, (S : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hf₀ x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf₁ x) |>.trans
        (residue_frequency hS ha x)
    _ = (a : ℝ) / S := by simp [ZMod.card, div_eq_mul_inv]

private theorem box_expect_error {S a : ℕ} (hS : 0 < S) (ha : 0 < a) [NeZero a]
    (d : ℕ) (f : (Fin d → ZMod a) → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    |(𝔼 z : Fin d → Fin S, f (fun j => ((z j : ℕ) : ZMod a))) -
      (𝔼 z : Fin d → ZMod a, f z)| ≤ (d : ℝ) * ((a : ℝ) / S) := by
  classical
  let : NeZero S := ⟨hS.ne'⟩
  induction d with
  | zero =>
      have hconst (x : Fin 0 → ZMod a) : f x = f 0 :=
        congrArg f (Subsingleton.elim x 0)
      simp [hconst]
  | succ d ih =>
      let castFin (n : Fin S) : ZMod a := ((n : ℕ) : ZMod a)
      let E (z : Fin d → ZMod a) : ℝ := 𝔼 x : ZMod a, f (Fin.cons x z)
      have hbox :
          (𝔼 z : Fin (d + 1) → Fin S, f (fun j => castFin (z j))) =
            𝔼 z : Fin d → Fin S, 𝔼 n : Fin S, f (Fin.cons (castFin n) (castFin ∘ z)) := by
        rw [← Finset.expect_comm, ← Finset.expect_product']
        apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Fin S)).symm
        intro z
        change f (castFin ∘ z) = f (Fin.cons (castFin (z 0)) (castFin ∘ Fin.tail z))
        congr 1
        funext j
        refine Fin.cases ?_ (fun _ => ?_) j <;> simp [Function.comp_def, Fin.tail]
      have hres :
          (𝔼 z : Fin (d + 1) → ZMod a, f z) = 𝔼 z : Fin d → ZMod a, E z := by
        unfold E
        rw [← Finset.expect_comm, ← Finset.expect_product']
        exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => ZMod a)).symm
          _ _ (fun z => congrArg f ((Fin.consEquiv _).apply_symm_apply z).symm)
      rw [hbox, hres]
      refine (abs_sub_le _ (𝔼 z : Fin d → Fin S, E (castFin ∘ z)) _).trans ?_
      have hhead :
          |(𝔼 z : Fin d → Fin S, 𝔼 n : Fin S, f (Fin.cons (castFin n) (castFin ∘ z))) -
            (𝔼 z : Fin d → Fin S, E (castFin ∘ z))| ≤ (a : ℝ) / S := by
        rw [← Finset.expect_sub_distrib]
        refine (Finset.abs_expect_le _ _).trans ?_
        rw [← Fintype.expect_const (ι := Fin d → Fin S) ((a : ℝ) / S)]
        apply Finset.expect_le_expect
        intro z _
        exact residue_expect_error hS ha (fun x => f (Fin.cons x (castFin ∘ z)))
          (fun _ => hf₀ _) (fun _ => hf₁ _)
      have htail := ih E
        (fun _ => Finset.expect_nonneg fun _ _ => hf₀ _)
        (fun z => by
          rw [← Fintype.expect_const (ι := ZMod a) (1 : ℝ)]
          exact Finset.expect_le_expect fun _ _ => hf₁ _)
      push_cast
      rw [add_mul, one_mul, add_comm]
      exact add_le_add htail hhead

theorem boxDensity : boxDensityStatement := by
  classical
  intro d
  refine ⟨d, by positivity, ?_⟩
  intro m A t S a hS ha
  let : NeZero a := ⟨ha.ne'⟩
  rw [residueDensity_eq]
  let f (z : Fin d → ZMod a) : ℝ := if residueProduct A t a z = 0 then 1 else 0
  have hbox : SieveWeightSpec.boxDensity A t S a =
      𝔼 z : Fin d → Fin S, f (fun j => ((z j : ℕ) : ZMod a)) := by
    unfold SieveWeightSpec.boxDensity boxAverage finiteAverage
    apply Finset.expect_congr rfl
    intro z _
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (affineProduct A t (fun j => (z j : ℕ))) a).symm
    rw [cast_affineProduct] at hz
    simp only [Int.cast_natCast] at hz
    simp only [f, hz]
  rw [hbox, mul_div_assoc]
  exact box_expect_error hS ha d f (fun z => by dsimp [f]; split_ifs <;> norm_num)
    (fun z => by dsimp [f]; split_ifs <;> norm_num)

open Classical in
private theorem uniform_fiber {X Y : Type*} [AddGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq Y] (f L : X → Y) (hL : Function.Surjective L)
    (hadd : ∀ x w, f (x + w) = f x + L w) (y : Y) :
    (𝔼 x, (if f x = y then (1 : ℝ) else 0)) = (Fintype.card Y : ℝ)⁻¹ := by
  classical
  let p (z : Y) : ℝ := 𝔼 x, if f x = z then 1 else 0
  have hp (z : Y) : p y = p z := by
    obtain ⟨w, hw⟩ := hL (z - y)
    apply Fintype.expect_equiv (Equiv.addRight w)
    intro x
    change (if f x = y then (1 : ℝ) else 0) = if f (x + w) = z then 1 else 0
    have hz : f x + L w = z ↔ f x = y := by
      rw [hw]
      calc f x + (z - y) = z ↔ f x + (z - y) = y + (z - y) := by
             rw [show y + (z - y) = z by abel]
           _ ↔ f x = y := add_left_inj _
    rw [hadd]
    simp only [hz]
  have hsum : (∑ z, p z) = 1 := by
    simp only [p, ← Finset.expect_sum_comm, Finset.sum_ite_eq, mem_univ, ite_true]
    exact Fintype.expect_const 1
  have hc : (Fintype.card Y : ℝ) ≠ 0 := by
    have : Nonempty Y := ⟨y⟩
    positivity
  change p y = _
  rw [← one_div, eq_div_iff hc]
  simpa [← hp, mul_comm] using hsum

private def rowLinear {m d : ℕ} (A : Rows m d) (q : ℕ) (i : Fin m)
    (z : Fin d → ZMod q) : ZMod q :=
  ∑ j, (A i j : ZMod q) * z j

private theorem rowLinear_add {m d : ℕ} (A : Rows m d) (q : ℕ) (i : Fin m)
    (x y : Fin d → ZMod q) :
    rowLinear A q i (x + y) = rowLinear A q i x + rowLinear A q i y := by
  simp [rowLinear, mul_add, Finset.sum_add_distrib]

private theorem rowLinear_single {m d : ℕ} (A : Rows m d) (q : ℕ) (i : Fin m)
    (j : Fin d) (x : ZMod q) :
    rowLinear A q i (Pi.single j x) = (A i j : ZMod q) * x := by
  classical
  unfold rowLinear
  refine (Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_
  · simp [Pi.single_eq_of_ne hk]
  · simp

private theorem row_surjective {m d q : ℕ} [Fact q.Prime] (A : Rows m d)
    (i : Fin m) (j : Fin d) (h : (A i j : ZMod q) ≠ 0) :
    Function.Surjective (rowLinear A q i) := by
  intro x
  refine ⟨Pi.single j (x / (A i j : ZMod q)), ?_⟩
  rw [rowLinear_single]
  field_simp

private theorem row_pair_surjective {m d q : ℕ} [Fact q.Prime] (A : Rows m d)
    (i k : Fin m) (j l : Fin d)
    (h : (A i j : ZMod q) * A k l - (A i l : ZMod q) * A k j ≠ 0) :
    Function.Surjective (fun z => (rowLinear A q i z, rowLinear A q k z)) := by
  rintro ⟨x, y⟩
  let Δ : ZMod q := (A i j : ZMod q) * A k l - (A i l : ZMod q) * A k j
  refine ⟨Pi.single j ((A k l * x - A i l * y) / Δ) +
    Pi.single l ((A i j * y - A k j * x) / Δ), ?_⟩
  apply Prod.ext <;> simp only [rowLinear_add, rowLinear_single] <;>
    field_simp [show Δ ≠ 0 from h] <;> dsimp [Δ] <;> ring

open Classical in
private theorem bonferroni {X I : Type*} [Fintype X] [Fintype I]
    (event : I → X → Prop) [∀ i z, Decidable (event i z)] (p r : ℝ)
    (h₁ : ∀ i, (𝔼 z, (if event i z then (1 : ℝ) else 0)) = p)
    (h₂ : ∀ i j, i ≠ j → (𝔼 z, (if event i z ∧ event j z then (1 : ℝ) else 0)) = r) :
    (Fintype.card I : ℝ) * p - (Nat.choose (Fintype.card I) 2 : ℝ) * r ≤
      (𝔼 z, (if ∃ i, event i z then (1 : ℝ) else 0)) ∧
    (𝔼 z, (if ∃ i, event i z then (1 : ℝ) else 0)) ≤ (Fintype.card I : ℝ) * p := by
  classical
  let U (z : X) := (Finset.univ : Finset I).filter (fun i => event i z)
  let pairs := (Finset.univ : Finset I).powersetCard 2
  have hcount₁ (z : X) : (U z).card = ∑ i, (if event i z then (1 : ℝ) else 0) := by
    simp [U]
  have hcount₂ (z : X) : ((U z).card.choose 2 : ℝ) =
      ∑ s ∈ pairs, if ∀ i ∈ s, event i z then (1 : ℝ) else 0 := by
    rw [← Finset.card_powersetCard, ← Finset.sum_filter]
    have he : pairs.filter (fun s => ∀ i ∈ s, event i z) = (U z).powersetCard 2 := by
      ext s
      simp [pairs, U, Finset.subset_iff, and_comm]
    simp [he]
  have he₁ : (𝔼 z, ((U z).card : ℝ)) = (Fintype.card I : ℝ) * p := by
    simp only [hcount₁, Finset.expect_sum_comm, h₁, sum_const, card_univ, nsmul_eq_mul]
  have he₂ : (𝔼 z, ((U z).card.choose 2 : ℝ)) = (Nat.choose (Fintype.card I) 2 : ℝ) * r := by
    rw [show (fun z => ((U z).card.choose 2 : ℝ)) =
      (fun z => ∑ s ∈ pairs, if ∀ i ∈ s, event i z then (1 : ℝ) else 0) from funext hcount₂,
      Finset.expect_sum_comm]
    trans ∑ _s ∈ pairs, r
    · apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      simpa using h₂ i j hij
    · simp [pairs, Finset.card_powersetCard]
  constructor
  · rw [← he₁, ← he₂, ← Finset.expect_sub_distrib]
    apply Finset.expect_le_expect
    intro z _
    by_cases h : ∃ i, event i z
    · obtain ⟨i, hi⟩ := h
      have hpos : 0 < (U z).card := Finset.card_pos.mpr ⟨i, by simp [U, hi]⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hchoose : n ≤ (n + 1).choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
      rw [ite_eq_left (show ∃ i, event i z from ⟨i, hi⟩), hn]
      have hc : (n : ℝ) ≤ ((n + 1).choose 2 : ℝ) := by exact_mod_cast hchoose
      push_cast
      linarith
    · have hU : U z = ∅ := by
        ext i
        simp only [U, mem_filter, mem_univ, true_and, notMem_empty]
        exact iff_false_intro (fun hi => h ⟨i, hi⟩)
      simp [h, hU]
  · rw [← he₁]
    apply Finset.expect_le_expect
    intro z _
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact_mod_cast Finset.card_pos.mpr (show (U z).Nonempty from ⟨i, by simp [U, hi]⟩)
    · positivity

theorem primeDensities : primeDensitiesStatement := by
  classical
  intro m d A hA
  let minor (i k : Fin m) (j l : Fin d) : ℤ := A i j * A k l - A i l * A k j
  let entries := (Finset.univ : Finset (Fin m × Fin d)).sup (fun v => (A v.1 v.2).natAbs)
  let minors := (Finset.univ : Finset ((Fin m × Fin m) × (Fin d × Fin d))).sup
    (fun v => (minor v.1.1 v.1.2 v.2.1 v.2.2).natAbs)
  let q₀ := 2 * m + 1 + entries + minors
  refine ⟨q₀, by dsimp [q₀]; omega, ?_⟩
  intro t q hq hq₀
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hcast (x : ℤ) (hx : x ≠ 0) (hxq : x.natAbs ≤ q₀) : (x : ZMod q) ≠ 0 := by
    intro h
    have hh := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp h) hx
    simp only [Int.natAbs_natCast] at hh
    omega
  let f (i : Fin m) (z : Fin d → ZMod q) : ZMod q := t i + rowLinear A q i z
  let event (i : Fin m) (z : Fin d → ZMod q) : Prop := f i z = 0
  let (i : Fin m) (z : Fin d → ZMod q) : Decidable (event i z) := ZMod.decidableEq q _ _
  have hadd (i : Fin m) (z w : Fin d → ZMod q) :
      f i (z + w) = f i z + rowLinear A q i w := by
    simp [f, rowLinear_add, add_assoc]
  have hsingle (i : Fin m) :
      (𝔼 z, (if event i z then (1 : ℝ) else 0)) = (q : ℝ)⁻¹ := by
    obtain ⟨j, hj⟩ := hA.1 i
    have hb : (A i j).natAbs ≤ entries := Finset.le_sup (f := fun v : Fin m × Fin d =>
      (A v.1 v.2).natAbs) (Finset.mem_univ (i, j))
    have hsurj := row_surjective A i j (q := q) (hcast _ hj (by dsimp [q₀]; omega))
    simpa [event, ZMod.card] using uniform_fiber (f i) (rowLinear A q i) hsurj (hadd i) 0
  have hpair (i k : Fin m) (hik : i ≠ k) :
      (𝔼 z, (if event i z ∧ event k z then (1 : ℝ) else 0)) = ((q : ℝ)^2)⁻¹ := by
    obtain ⟨j, l, hminor⟩ := hA.2 i k hik
    have hb : (minor i k j l).natAbs ≤ minors := Finset.le_sup
      (f := fun v : (Fin m × Fin m) × (Fin d × Fin d) =>
        (minor v.1.1 v.1.2 v.2.1 v.2.2).natAbs) (Finset.mem_univ ((i, k), (j, l)))
    have hc := hcast (minor i k j l) hminor (by dsimp [q₀]; omega)
    have hsurj := row_pair_surjective A i k j l (q := q)
      (by simpa [minor, Int.cast_sub, Int.cast_mul] using hc)
    have hu := uniform_fiber (fun z => (f i z, f k z)) _ hsurj
      (fun z w => Prod.ext (hadd i z w) (hadd k z w)) (0, 0)
    simpa [event, Prod.mk.injEq, Fintype.card_prod, ZMod.card, pow_two] using hu
  let (z : Fin d → ZMod q) : Decidable (∃ i, event i z) := Fintype.decidableExistsFintype
  have hr : residueDensity A t q = 𝔼 z, (if ∃ i, event i z then (1 : ℝ) else 0) := by
    rw [residueDensity_eq]
    apply Fintype.expect_equiv (Equiv.refl (Fin d → ZMod q))
    intro z
    simp [residueProduct, Finset.prod_eq_zero_iff, event, f, rowLinear]
    split_ifs <;> simp_all
  have hbounds := bonferroni event _ _ hsingle hpair
  rw [hr]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fintype.card_fin, div_eq_mul_inv] using hbounds.1
  · simpa [Fintype.card_fin, div_eq_mul_inv] using hbounds.2
  · intro hm
    let i : Fin m := ⟨0, hm⟩
    refine lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hq.pos) : 0 < (q : ℝ)⁻¹) ?_
    rw [← hsingle i]
    exact Finset.expect_le_expect fun z _ => by
        by_cases h : event i z
        · simp [h, show ∃ j, event j z from ⟨i, h⟩]
        · simp [h]; split_ifs <;> norm_num

private theorem sum_multiples_divisor {P b : ℕ} (hP : P ≠ 0) (hb : b ∣ P)
    (f : ℕ → ℝ) :
    (∑ a ∈ P.divisors, if b ∣ a then f a else 0) = ∑ u ∈ (P / b).divisors, f (b * u) := by
  classical
  have hb₀ : 0 < b := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hb)
  have hdiv : b * (P / b) = P := Nat.mul_div_cancel' hb
  have hPb : P / b ≠ 0 := by intro h; exact hP (by simpa [h] using hdiv.symm)
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun a _ => a / b)
  · intro a ha
    obtain ⟨ha, hba⟩ := Finset.mem_filter.mp ha
    have hmul := Nat.mul_div_cancel' hba
    refine Nat.mem_divisors.mpr ⟨?_, hPb⟩
    exact (Nat.dvd_div_iff_mul_dvd hb).mpr (by simpa [mul_comm, hmul] using Nat.dvd_of_mem_divisors ha)
  · intro a ha c hc hac
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2, hac]
  · intro u hu
    have huP := Nat.dvd_of_mem_divisors hu
    refine ⟨b * u, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP⟩, dvd_mul_right _ _⟩, ?_⟩
    · rw [← hdiv]
      exact Nat.mul_dvd_mul_left _ huP
    · simp [hb₀]
  · intro a ha
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

/-- Reverse the divisor order by taking complementary divisors and apply
ordinary Möbius inversion. -/
private theorem invert_multiples {P : ℕ} (hP : P ≠ 0) (y : ℕ → ℝ) :
    let x (b : ℕ) := ∑ u ∈ (P / b).divisors, (μ u : ℝ) * y (b * u)
    ∀ b, b ∣ P → (∑ a ∈ P.divisors, if b ∣ a then x a else 0) = y b := by
  intro x b hb
  let F (n : ℕ) := x (P / n)
  let H (n : ℕ) := y (P / n)
  have hdiv {n : ℕ} (hn : n ∣ P) : P / (P / n) = n := by
    have hPdiv : 0 < P / n := by
      have h := Nat.div_mul_cancel hn
      by_contra! hh
      exact hP (by simpa [Nat.eq_zero_of_le_zero hh] using h.symm)
    exact Nat.div_eq_of_eq_mul_left hPdiv (Nat.mul_div_cancel' hn).symm
  have hquot {n u : ℕ} (hn : n ∣ P) (hu : u ∈ n.divisors) :
      P / (n / u) = P / n * u := by
    have hnu : n / u ∣ n := ⟨u, (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hu)).symm⟩
    apply Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP (hnu.trans hn)))
    rw [Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu), Nat.div_mul_cancel hn]
  have hsum := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := F) (g := H) {n | n ∣ P} (fun _ _ h₁ h₂ => h₁.trans h₂)).2 (by
      intro n hn hnP
      change n ∣ P at hnP
      rw [Nat.sum_divisorsAntidiagonal (fun u v => (μ u : ℝ) * H v)]
      simp only [F, x, hdiv hnP, H]
      exact Finset.sum_congr rfl fun u hu => by rw [hquot hnP hu])
  have hb' : P / b ∣ P := ⟨b, (Nat.div_mul_cancel hb).symm⟩
  have hpos : 0 < P / b := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hb')
  rw [sum_multiples_divisor hP hb]
  rw [← show H (P / b) = y b by simp [H, hdiv hb], ← hsum _ hpos hb']
  rw [← Nat.sum_div_divisors (P / b) F]
  apply Finset.sum_congr rfl
  intro u hu
  change x (b * u) = x (P / (P / b / u))
  rw [hquot hb' hu, hdiv hb]

/-- Choose the inner sums of Mathlib's diagonal form by Möbius inversion.
The coefficient bound uses multiplicativity on the complementary divisors. -/
private theorem selberg_weights (s : BoundingSieve) (R : ℕ) (hR : 0 < R)
    (hsmall : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1 / 2) :
    let D := s.prodPrimes.divisors.filter (· ≤ R)
    let G := ∑ a ∈ D, s.selbergTerms a
    0 < G ∧ ∃ ρ : ℕ → ℝ, ρ 1 = 1 ∧
      (∀ b ∉ D, ρ b = 0) ∧ (∀ b, |ρ b| ≤ (b : ℝ)) ∧
      (∑ b ∈ D, ∑ c ∈ D, ρ b * ρ c * s.nu (b.lcm c)) = G⁻¹ := by
  classical
  intro D G
  let P := s.prodPrimes
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  have hmem {a : ℕ} : a ∈ D ↔ a ∣ P ∧ a ≤ R := by simp [D, Nat.mem_divisors, P, hP]
  have hone : 1 ∈ D := hmem.mpr ⟨one_dvd _, hR⟩
  have hg : 0 < G :=
    Finset.sum_pos' (fun a ha => (s.selbergTerms_pos (hmem.mp ha).1).le)
      ⟨1, hone, s.selbergTerms_pos (one_dvd _)⟩
  let y (a : ℕ) := if a ≤ R then (μ a : ℝ) * s.selbergTerms a / G else 0
  let x (b : ℕ) := ∑ u ∈ (P / b).divisors, (μ u : ℝ) * y (b * u)
  let ρ (b : ℕ) := if b ∈ D then x b / s.nu b else 0
  have hx (b : ℕ) (hb : b ∣ P) : s.nu b * ρ b = x b := by
    dsimp [ρ]
    split_ifs with h
    · rw [mul_div_cancel₀ _ (s.nu_ne_zero hb)]
    · rw [mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      have hu₀ := Nat.pos_of_mem_divisors hu
      have hn : ¬ b * u ≤ R := fun hh => h (hmem.mpr ⟨hb, (Nat.le_mul_of_pos_right _ hu₀).trans hh⟩)
      simp [y, hn]
  have hmu {b : ℕ} (hb : b ∣ P) : |(μ b : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hb)
  have hμsq {b : ℕ} (hb : b ∣ P) : (μ b : ℝ)^2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hb)
  have hsum (b : ℕ) (hb : b ∣ P) :
      (∑ a ∈ P.divisors, if b ∣ a then s.nu a * ρ a else 0) = y b := by
    rw [← invert_multiples hP y b hb]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hx _ (Nat.dvd_of_mem_divisors ha)]
  have hxone : x 1 = 1 := by
    simp only [x, Nat.div_one, one_mul, y, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    trans ∑ a ∈ D, s.selbergTerms a / G
    · apply Finset.sum_congr rfl
      intro a ha
      rw [← mul_div_assoc, ← mul_assoc, ← sq, hμsq (hmem.mp ha).1, one_mul]
    · rw [← Finset.sum_div]
      exact div_self hg.ne'
  refine ⟨hg, ρ, ?_, ?_, ?_, ?_⟩
  · simpa [s.nu_mult.map_one, hxone] using hx 1 (one_dvd P)
  · intro b hb
    simp [ρ, hb]
  · intro b
    by_cases hb : b ∈ D
    · have hbP := (hmem.mp hb).1
      have hν := s.nu_pos_of_dvd_prodPrimes hbP
      have hgu (u : ℕ) (hu : u ∈ (P / b).divisors) : b * u ∣ P :=
        (Nat.mul_dvd_mul_left b (Nat.dvd_of_mem_divisors hu)).trans (by simp [Nat.mul_div_cancel' hbP])
      have hbound : |x b| ≤ s.selbergTerms b := by
        calc
          |x b| ≤ ∑ u ∈ (P / b).divisors, |(μ u : ℝ) * y (b * u)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ ((P / b).divisors.filter (fun u => b * u ≤ R)),
                s.selbergTerms b * (s.selbergTerms u / G) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro u hu
            have hbu := hgu u hu
            have huP : u ∣ P := (dvd_mul_left u b).trans hbu
            have hcop := Nat.coprime_of_squarefree_mul (s.squarefree_of_dvd_prodPrimes hbu)
            by_cases hh : b * u ≤ R
            · simp [y, hh, abs_mul, abs_div, hmu huP, hmu hbu, abs_of_pos hg,
                abs_of_pos (s.selbergTerms_pos hbP), abs_of_pos (s.selbergTerms_pos huP),
                s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, mul_div_assoc]
            · simp [y, hh]
          _ ≤ s.selbergTerms b := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
            apply mul_le_of_le_one_right (s.selbergTerms_pos hbP).le
            rw [div_le_one hg]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro u hu
              have hu' := (Finset.mem_filter.mp hu).1
              have hbpos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
              exact hmem.mpr ⟨(dvd_mul_left u b).trans (hgu u hu'),
                (Nat.le_mul_of_pos_left u hbpos).trans (Finset.mem_filter.mp hu).2⟩
            · intro u hu _
              exact (s.selbergTerms_pos (hmem.mp hu).1).le
      calc
        |ρ b| = |x b| / s.nu b := by simp [ρ, hb, abs_div, abs_of_pos hν]
        _ ≤ s.selbergTerms b / s.nu b := div_le_div_of_nonneg_right hbound hν.le
        _ ≤ (b : ℝ) := by
          rw [s.selbergTerms_apply, mul_div_cancel_left₀ _ hν.ne']
          conv_rhs =>
            rw [← Nat.prod_primeFactors_of_squarefree (s.squarefree_of_dvd_prodPrimes hbP), Nat.cast_prod]
          apply Finset.prod_le_prod₀
          · intro p hp
            have hp' := Nat.prime_of_mem_primeFactors hp
            have hd := (Nat.dvd_of_mem_primeFactors hp).trans hbP
            exact inv_nonneg.mpr (sub_nonneg.mpr (s.nu_lt_one_of_prime p hp' hd).le)
          · intro p hp
            have hp' := Nat.prime_of_mem_primeFactors hp
            have hd := (Nat.dvd_of_mem_primeFactors hp).trans hbP
            have hl := hsmall p hp' hd
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
            apply le_trans ?_ hp2
            rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - s.nu p)]
            linarith
    · simp [ρ, hb]
  · have hdiag := s.mainSum_lambdaSquared_eq_sum_mul_sum_sq ρ
    have hmain : s.mainSum (BoundingSieve.lambdaSquared ρ) = G⁻¹ := by
      rw [hdiag]
      trans ∑ l ∈ D, s.selbergTerms l / G ^ 2
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro l hl
        rw [hsum _ (Nat.dvd_of_mem_divisors hl)]
        by_cases hh : l ≤ R
        · have hpos := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)
          simp only [y, hh, ite_true, div_pow, mul_pow, hμsq (Nat.dvd_of_mem_divisors hl), one_mul]
          field_simp
        · simp [y, hh]
      · rw [← Finset.sum_div]
        field_simp
        rfl
    rw [s.mainSum_lambdaSquared_eq_sum_sum_mul] at hmain
    rw [← hmain]
    simp only [D, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    split_ifs with hbr
    · apply Finset.sum_congr rfl
      intro c hc
      by_cases hcr : c ≤ R
      · rw [ite_eq_left hcr, s.nu_mult.map_lcm (s.nu_ne_zero
          ((Nat.gcd_dvd_left b c).trans (Nat.dvd_of_mem_divisors hb)))]
        rw [div_eq_mul_inv]
        ring
      · simp [ρ, D, hcr, Nat.mem_divisors.mp hc]
    · simp [ρ, D, hbr]

/-- On a vector that passes the sieve, the divisor sum consists of its term at one. -/
theorem sieveSquare_majorizes {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (q₀ R : ℕ) (hR : 0 < R) (ρ : ℕ → ℝ) (hρ : ρ 1 = 1) (z : Fin d → ℤ) :
    (if ∀ p ∈ sievePrimes q₀ R, ¬ (p : ℤ) ∣ affineProduct A t z then (1 : ℝ) else 0)
      ≤ sieveSquare A t q₀ R ρ z := by
  classical
  unfold sieveSquare
  split_ifs with hz
  · have h1 : 1 ∈ sieveDivisors q₀ R := mem_sieveDivisors.mpr ⟨one_dvd _, hR⟩
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [hρ]
    · intro b hb hb1
      apply ite_eq_right
      intro hd
      obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
      have hbP := (mem_sieveDivisors.mp hb).1
      have hp' : p ∈ (primeProduct q₀ R).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, hpb.trans hbP, (primeProduct_squarefree q₀ R).ne_zero⟩
      have hpf : (primeProduct q₀ R).primeFactors = sievePrimes q₀ R :=
        Nat.primeFactors_prod (fun _ h => (Finset.mem_filter.mp h).2)
      rw [hpf] at hp'
      exact hz p hp' ((Int.natCast_dvd_natCast.mpr hpb).trans hd)
  · exact sq_nonneg _

private theorem square_average {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (q₀ R S : ℕ) (ρ : ℕ → ℝ) :
    boxAverage S d (sieveSquare A t q₀ R ρ) =
      ∑ b ∈ sieveDivisors q₀ R, ∑ c ∈ sieveDivisors q₀ R,
        ρ b * ρ c * SieveWeightSpec.boxDensity A t S (b.lcm c) := by
  classical
  unfold boxAverage sieveSquare SieveWeightSpec.boxDensity finiteAverage
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  unfold boxAverage finiteAverage
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro z _
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

private theorem sieve_box_error {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (q₀ R S : ℕ) (hS : 0 < S) (ρ : ℕ → ℝ) (hρ : ∀ b, |ρ b| ≤ (b : ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbox : ∀ a : ℕ, 0 < a →
      |SieveWeightSpec.boxDensity A t S a - residueDensity A t a| ≤ C * (a : ℝ) / S) :
    |boxAverage S d (sieveSquare A t q₀ R ρ) -
      (∑ b ∈ sieveDivisors q₀ R, ∑ c ∈ sieveDivisors q₀ R, ρ b * ρ c * alpha A t (b.lcm c))|
      ≤ C * (R : ℝ)^6 / S := by
  classical
  let D := sieveDivisors q₀ R
  have hcard : D.card ≤ R := by
    calc D.card ≤ (Finset.Icc 1 R).card := by
          apply Finset.card_le_card
          intro b hb
          have hp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
          exact Finset.mem_Icc.mpr ⟨hp, (mem_sieveDivisors.mp hb).2⟩
         _ = R := by simp [Nat.card_Icc]
  have hbound (b c : ℕ) (hb : b ∈ D) (hc : c ∈ D) :
      |ρ b * ρ c * (SieveWeightSpec.boxDensity A t S (b.lcm c) - alpha A t (b.lcm c))|
        ≤ C * (R : ℝ)^4 / S := by
    have hd := Nat.lcm_dvd_iff.mpr ⟨(mem_sieveDivisors.mp hb).1, (mem_sieveDivisors.mp hc).1⟩
    have hs := (primeProduct_squarefree q₀ R).squarefree_of_dvd hd
    have hbR : (b : ℝ) ≤ R := by exact_mod_cast (mem_sieveDivisors.mp hb).2
    have hcR : (c : ℝ) ≤ R := by exact_mod_cast (mem_sieveDivisors.mp hc).2
    have hlcm : (b.lcm c : ℝ) ≤ (R : ℝ)^2 := by
      have hprod : 0 < b * c := Nat.mul_pos
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1)
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hc).1)
      calc (b.lcm c : ℝ) ≤ (b : ℝ) * c := by exact_mod_cast Nat.le_of_dvd hprod (Nat.lcm_dvd_mul b c)
           _ ≤ _ := by rw [sq]; gcongr
    rw [← squarefreeDensity m d A t _ hs, abs_mul, abs_mul]
    calc
      |ρ b| * |ρ c| * |SieveWeightSpec.boxDensity A t S (b.lcm c) -
          residueDensity A t (b.lcm c)| ≤
          (R : ℝ) * R * (C * (R : ℝ)^2 / S) := by
        gcongr
        · exact (hρ b).trans hbR
        · exact (hρ c).trans hcR
        · exact (hbox (b.lcm c) (Nat.pos_of_ne_zero hs.ne_zero)).trans (by gcongr)
      _ = C * (R : ℝ)^4 / S := by ring
  rw [square_average, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ b ∈ D, ∑ c ∈ D, |ρ b * ρ c *
        (SieveWeightSpec.boxDensity A t S (b.lcm c) - alpha A t (b.lcm c))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _b ∈ D, ∑ _c ∈ D, C * (R : ℝ)^4 / S :=
      Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => hbound b c hb hc
    _ ≤ C * (R : ℝ)^6 / S := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        (D.card : ℝ) * ((D.card : ℝ) * (C * (R : ℝ)^4 / S)) ≤
            (R : ℝ) * ((R : ℝ) * (C * (R : ℝ)^4 / S)) := by
          have hcard' : (D.card : ℝ) ≤ R := by exact_mod_cast hcard
          gcongr
        _ = _ := by ring

theorem alpha_prime {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    {p : ℕ} (hp : p.Prime) : alpha A t p = residueDensity A t p := by
  simp [alpha, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

theorem g_prime {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    {p : ℕ} (hp : p.Prime) :
    g A t p = residueDensity A t p / (1 - residueDensity A t p) := by
  simp [g, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

private theorem terms_eq_g {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (s : BoundingSieve) (hν : s.nu = alpha A t) (a : ℕ) (ha : a ≠ 0) :
    s.selbergTerms a = g A t a := by
  rw [s.selbergTerms_apply, hν, alpha, ArithmeticFunction.prodPrimeFactors_apply ha,
    g, ArithmeticFunction.prodPrimeFactors_apply ha, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  change residueDensity A t p * (1 - alpha A t p)⁻¹ = _
  rw [alpha_prime A t (Nat.prime_of_mem_primeFactors hp), div_eq_mul_inv]

private theorem empty_rows_weights {d : ℕ} (A : Rows 0 d) (t : Fin 0 → ℤ)
    (q₀ R : ℕ) (hR : 0 < R) :
    let D := sieveDivisors q₀ R
    let ρ : ℕ → ℝ := fun b => if b = 1 then 1 else 0
    0 < G A t q₀ R ∧ ρ 1 = 1 ∧ (∀ b ∉ D, ρ b = 0) ∧
      (∀ b, |ρ b| ≤ (b : ℝ)) ∧
      (∑ b ∈ D, ∑ c ∈ D, ρ b * ρ c * alpha A t (b.lcm c)) = (G A t q₀ R)⁻¹ := by
  classical
  intro D ρ
  have h1 : 1 ∈ D := mem_sieveDivisors.mpr ⟨one_dvd _, hR⟩
  have hg : G A t q₀ R = 1 := by
    unfold G
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [g, ArithmeticFunction.prodPrimeFactors_apply]
    · intro b hb hb1
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero p := ⟨hp.ne_zero⟩
      rw [g, ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hb'.1).ne']
      apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr
        ⟨hp, hpb, (Nat.pos_of_mem_divisors hb'.1).ne'⟩)
      simp [residueDensity_eq, residueProduct, one_ne_zero]
  refine ⟨by simp [hg], by simp [ρ], ?_, ?_, ?_⟩
  · intro b hb
    have : b ≠ 1 := fun h => hb (h ▸ h1)
    simp [ρ, this]
  · intro b
    by_cases hb : b = 1 <;> simp [ρ, hb]
  · rw [Finset.sum_eq_single_of_mem 1 h1]
    · rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp [ρ, hg, alpha, ArithmeticFunction.prodPrimeFactors_apply]
      · intro b _ hb
        simp [ρ, hb]
    · intro b _ hb
      simp [ρ, hb]

theorem sieveWeights : sieveWeightsStatement := by
  classical
  intro d
  obtain ⟨C, hC, hbox⟩ := boxDensity d
  refine ⟨C, hC, ?_⟩
  intro m A hA
  obtain ⟨q₀, hq₀, hprime⟩ := primeDensities m d A hA
  refine ⟨q₀, hq₀, hprime, ?_⟩
  intro t R hR
  have hw :
      0 < G A t q₀ R ∧ ∃ ρ : ℕ → ℝ, ρ 1 = 1 ∧
        (∀ b ∉ sieveDivisors q₀ R, ρ b = 0) ∧ (∀ b, |ρ b| ≤ (b : ℝ)) ∧
        (∑ b ∈ sieveDivisors q₀ R, ∑ c ∈ sieveDivisors q₀ R,
          ρ b * ρ c * alpha A t (b.lcm c)) = (G A t q₀ R)⁻¹ := by
    by_cases hm : m = 0
    · subst m
      obtain ⟨hG, h1, hsupport, hbound, hmain⟩ := empty_rows_weights A t q₀ R hR
      exact ⟨hG, _, h1, hsupport, hbound, hmain⟩
    have hcuts (p : ℕ) (hp : p.Prime) (hd : p ∣ primeProduct q₀ R) :
        0 < alpha A t p ∧ alpha A t p < 1 / 2 := by
      have hpf : (primeProduct q₀ R).primeFactors = sievePrimes q₀ R :=
        Nat.primeFactors_prod (fun _ h => (Finset.mem_filter.mp h).2)
      have hmem : p ∈ sievePrimes q₀ R := by
        rw [← hpf, Nat.mem_primeFactors]
        exact ⟨hp, hd, (primeProduct_squarefree q₀ R).ne_zero⟩
      have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1
      obtain ⟨_, hu, hpos⟩ := hprime t p hp hlt
      rw [alpha_prime A t hp]
      refine ⟨hpos (Nat.pos_of_ne_zero hm), hu.trans_lt ?_⟩
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hh : 2 * m < p := hq₀.trans hlt
      rw [div_lt_iff₀ hp']
      have hh' : (2 : ℝ) * m < p := by exact_mod_cast hh
      linarith
    let s : BoundingSieve := {
      support := ∅
      prodPrimes := primeProduct q₀ R
      prodPrimes_squarefree := primeProduct_squarefree q₀ R
      weights := fun _ => 0
      weights_nonneg := fun _ => le_rfl
      totalMass := 0
      nu := alpha A t
      nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
      nu_pos_of_prime := fun p hp hd => (hcuts p hp hd).1
      nu_lt_one_of_prime := fun p hp hd => (hcuts p hp hd).2.trans (by norm_num) }
    have hG : (∑ a ∈ sieveDivisors q₀ R, s.selbergTerms a) = G A t q₀ R := by
      apply Finset.sum_congr rfl
      intro a ha
      exact terms_eq_g A t s rfl a (Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1).ne'
    have h := selberg_weights s R hR (fun p hp hd => (hcuts p hp hd).2)
    obtain ⟨hpos, ρ, h1, hsupport, hbound, hmain⟩ := h
    change 0 < (∑ a ∈ sieveDivisors q₀ R, s.selbergTerms a) at hpos
    change _ = (∑ a ∈ sieveDivisors q₀ R, s.selbergTerms a)⁻¹ at hmain
    rw [hG] at hpos hmain
    exact ⟨hpos, ρ, h1, hsupport, hbound, hmain⟩
  obtain ⟨hG, ρ, h1, hsupport, hbound, hmain⟩ := hw
  refine ⟨hG, ρ, h1, hsupport, hbound, hmain, ?_⟩
  intro S hS
  rw [← hmain]
  exact sieve_box_error A t q₀ R S hS ρ hbound C hC (fun a ha => hbox m A t S a hS ha)

end
end LocalUniformity.SieveWeights

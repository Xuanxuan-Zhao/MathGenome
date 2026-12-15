import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPowerfulRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import Mathlib.Data.Nat.Log
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticPowerfulRows

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.CompletedSpec
open scoped BigOperators
open UniqueFactorizationMonoid

noncomputable section

open private valuation_eq_count from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

def rowSplit : Spec.rowSplitType := Spec.rowSplitValue

private def mulIdeal (a b : NonzeroIdeal) : NonzeroIdeal :=
  ⟨a.val * b.val, mul_ne_zero a.property b.property⟩

private def powIdeal (a : NonzeroIdeal) (n : ℕ) : NonzeroIdeal :=
  ⟨a.val ^ n, pow_ne_zero n a.property⟩

private theorem val_count (P : Ideal Integer) (a : NonzeroIdeal) :
    idealValuation P a = (normalizedFactors a.val).count P := valuation_eq_count P a

private theorem val_mul (a b : NonzeroIdeal) (P : Ideal Integer) :
    idealValuation P (mulIdeal a b) = idealValuation P a + idealValuation P b := by
  classical
  simp only [val_count, mulIdeal, normalizedFactors_mul a.property b.property,
    Multiset.count_add]

private theorem val_pow (a : NonzeroIdeal) (P : Ideal Integer) (n : ℕ) :
    idealValuation P (powIdeal a n) = n * idealValuation P a := by
  classical
  simp only [val_count, powIdeal, normalizedFactors_pow, Multiset.count_nsmul]

private theorem val_ext {a b : NonzeroIdeal}
    (h : ∀ P, idealValuation P a = idealValuation P b) : a = b := by
  apply Subtype.ext
  rw [← (Eis.prime_ideal_factorization a).2, ← (Eis.prime_ideal_factorization b).2]
  simp_rw [h]

private theorem val_prime (P Q : Ideal Integer) (hp : P.IsPrime) (hn : P ≠ ⊥) :
    idealValuation Q ⟨P, hn⟩ = if Q = P then 1 else 0 := by
  classical
  rw [val_count, normalizedFactors_irreducible (Ideal.prime_of_isPrime hn hp).irreducible,
    normalize_eq]
  by_cases h : Q = P <;> simp [h]

private theorem val_ne_zero_prime {P : Ideal Integer} {a : NonzeroIdeal}
    (h : idealValuation P a ≠ 0) : P.IsPrime ∧ P ≠ ⊥ := by
  classical
  by_contra hn
  exact h (ite_eq_right hn)

private theorem val_one_le {P : Ideal Integer} {a : NonzeroIdeal}
    (hp : P.IsPrime) (hn : P ≠ ⊥) : idealValuation P a ≠ 0 ↔ a.val ≤ P := by
  rw [← Nat.one_le_iff_ne_zero]
  simpa using Eis.valuation_le_iff P a hp hn 1

private theorem val_dvd (a b : NonzeroIdeal) :
    a.val ∣ b.val ↔ ∀ P, idealValuation P a ≤ idealValuation P b := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors a.property b.property,
    Multiset.le_iff_count]
  simp only [val_count]

private theorem val_coprime (a b : NonzeroIdeal)
    (h : ∀ P, idealValuation P a = 0 ∨ idealValuation P b = 0) :
    a.val ⊔ b.val = ⊤ := by
  by_contra htop
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ htop
  have ha := le_sup_left.trans hle
  have hb := le_sup_right.trans hle
  have hn : P ≠ ⊥ := fun he => a.property (le_bot_iff.mp (he ▸ ha))
  exact (h P).elim ((val_one_le hP.isPrime hn).2 ha) ((val_one_le hP.isPrime hn).2 hb)

private theorem val_prod (s : Finset (Ideal Integer)) (e : Ideal Integer → ℕ)
    (h : ∀ P ∈ s, e P ≠ 0 → P.IsPrime ∧ P ≠ ⊥) :
    ∃ a : NonzeroIdeal, a.val = ∏ P ∈ s, P ^ e P ∧
      ∀ P, idealValuation P a = if P ∈ s then e P else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1, one_ne_zero⟩, by simp, fun P => ?_⟩
    rw [val_count]
    change (normalizedFactors (1 : Ideal Integer)).count P = _
    rw [normalizedFactors_one]
    simp
  | @insert Q s hQs ih =>
    obtain ⟨a, ha, hva⟩ := ih (fun P hP => h P (Finset.mem_insert_of_mem hP))
    by_cases he : e Q = 0
    · refine ⟨a, by rw [Finset.prod_insert hQs, he, pow_zero, one_mul, ha], fun P => ?_⟩
      by_cases hp : P = Q
      · subst P
        simp [hva, he, hQs]
      · simpa [hp] using hva P
    · obtain ⟨hp, hn⟩ := h Q (Finset.mem_insert_self _ _) he
      refine ⟨mulIdeal (powIdeal ⟨Q, hn⟩ (e Q)) a, ?_, fun P => ?_⟩
      · rw [Finset.prod_insert hQs, ← ha]
        rfl
      · by_cases hP : P = Q
        · subst P
          simp [val_mul, val_pow, val_prime _ _ hp hn, hva, hQs]
        · simp [val_mul, val_pow, val_prime _ _ hp hn, hva, hP]

private theorem exists_valuation (I : NonzeroIdeal) (e : Ideal Integer → ℕ)
    (h : ∀ P, e P ≠ 0 → idealValuation P I ≠ 0) :
    ∃ a : NonzeroIdeal, ∀ P, idealValuation P a = e P := by
  classical
  let s := (Eis.prime_ideal_factorization I).1.toFinset
  obtain ⟨a, _, ha⟩ := val_prod s e
    (fun P _ hP => val_ne_zero_prime (h P hP))
  refine ⟨a, fun P => ?_⟩
  rw [ha]
  by_cases hP : P ∈ s
  · simp [hP]
  · have hz : e P = 0 := by
      by_contra hn
      exact hP ((Set.Finite.mem_toFinset _).2 (h P hn))
    simp [hP, hz]

private theorem generator_span (a : NonzeroIdeal) :
    principal (normalizedGenerator a) = a.val :=
  (Eis.normalized_generator_spec a).1.1

private theorem generator_ne_zero (a : NonzeroIdeal) : normalizedGenerator a ≠ 0 := by
  intro h
  exact a.property (by simpa [h, principal] using (generator_span a).symm)

private theorem principal_mul_eq (x y : Integer) : principal (x * y) = principal x * principal y :=
  (Ideal.span_singleton_mul_span_singleton x y).symm

private theorem split_product {S f I k a} (h : Spec.RowSplit S f I k a) :
    I = mulIdeal (mulIdeal a.2.1 a.2.2.1) a.2.2.2 := by
  classical
  apply val_ext
  intro P
  have hP := h.2 P
  simp only [val_mul, hP.1, hP.2.1, hP.2.2]
  by_cases he : idealValuation P I = 1 <;>
    by_cases hx : P ∈ S ∨ f.val ≤ P <;>
    simp [he, hx] <;> omega

theorem decomposition : Spec.decomposition := by
  classical
  intro S f k I hI
  let et := fun P => if 2 ≤ idealValuation P I then idealValuation P I else 0
  let ed := fun P => if idealValuation P I = 1 ∧ (P ∈ S ∨ f.val ≤ P) then 1 else 0
  let em := fun P => if idealValuation P I = 1 ∧ ¬(P ∈ S ∨ f.val ≤ P) then 1 else 0
  obtain ⟨t, ht⟩ := exists_valuation I et (by intro P h; simp [et] at h; exact h.2)
  obtain ⟨d, hd⟩ := exists_valuation I ed (by intro P h; simp [ed] at h; omega)
  obtain ⟨m, hm⟩ := exists_valuation I em (by intro P h; simp [em] at h; omega)
  have he : I = mulIdeal (mulIdeal t d) m := by
    apply val_ext
    intro P
    simp only [val_mul, ht, hd, hm, et, ed, em]
    by_cases h1 : idealValuation P I = 1 <;>
      by_cases hx : P ∈ S ∨ f.val ≤ P <;>
      simp [h1, hx] <;> omega
  have ha : principal (normalizedGenerator t * normalizedGenerator d * normalizedGenerator m) =
      principal k.val := by
    rw [principal_mul_eq, principal_mul_eq, generator_span, generator_span, generator_span, ← hI]
    exact congrArg Subtype.val he.symm
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ha
  have heq : k.val = (u : Integer) * normalizedGenerator t * normalizedGenerator d *
      normalizedGenerator m := by
    rw [← hu]
    ac_rfl
  refine ⟨(u,t,d,m), ⟨heq, fun P => ⟨ht P, hd P, hm P⟩⟩, ?_⟩
  rintro ⟨u',t',d',m'⟩ ⟨hu', hv⟩
  have ht' : t' = t := val_ext fun P => (hv P).1.trans (ht P).symm
  have hd' : d' = d := val_ext fun P => (hv P).2.1.trans (hd P).symm
  have hm' : m' = m := val_ext fun P => (hv P).2.2.trans (hm P).symm
  subst t' d' m'
  have he' : u' = u := by
    apply Units.ext
    apply mul_right_cancel₀ (generator_ne_zero t)
    apply mul_right_cancel₀ (generator_ne_zero d)
    apply mul_right_cancel₀ (generator_ne_zero m)
    exact hu'.symm.trans heq
  rw [he']

private theorem norm_mul (a b : NonzeroIdeal) :
    (idealNorm (mulIdeal a b) : ℝ) = (idealNorm a : ℝ) * idealNorm b := by
  have hn (L : NonzeroIdeal) : (idealNorm L : ℝ) =
      normSquared (embedding (normalizedGenerator L)) := by
    rw [idealNorm, ← generator_span L]
    exact SexticIdealSizes.norm_index _ (generator_ne_zero L)
  rw [hn, hn a, hn b, Eis.normalized_generator_mul a b _ rfl, map_mul]
  simp [normSquared, mul_pow]

private theorem norm_one_le (I : NonzeroIdeal) : (1 : ℝ) ≤ idealNorm I := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem split_norm {S f I} {k : NonzeroElement} {u t d m}
    (hI : I.val = principal k.val) (h : Spec.RowSplit S f I k.val (u,t,d,m)) :
    (idealNorm t : ℝ) * idealNorm d * idealNorm m = normSquared (embedding k.val) := by
  have hn : (idealNorm I : ℝ) = normSquared (embedding k.val) := by
    rw [idealNorm, hI]
    exact SexticIdealSizes.norm_index _ k.property
  rwa [split_product h, norm_mul, norm_mul] at hn

theorem split_properties : Spec.splitProperties := by
  classical
  rintro S f k I ⟨u,t,d,m⟩ hS hI h
  have ht P := (h.2 P).1
  have hd P := (h.2 P).2.1
  have hm P := (h.2 P).2.2
  refine ⟨?_, ?_, ?_, ?_, val_coprime _ _ ?_, val_coprime _ _ ?_,
    val_coprime _ _ ?_, val_coprime _ _ ?_, ?_⟩
  · intro P
    rw [ht]
    split_ifs <;> omega
  · intro P
    rw [hd]
    split_ifs <;> omega
  · intro P
    rw [hm]
    split_ifs <;> omega
  · intro P hP hle
    obtain ⟨hn, hp⟩ := hS P hP
    have hv := (val_one_le hp hn).mpr hle
    rw [hm] at hv
    simp [hP] at hv
  · intro P
    rw [ht, hd]
    split_ifs <;> omega
  · intro P
    rw [ht, hm]
    split_ifs <;> omega
  · intro P
    rw [hd, hm]
    split_ifs <;> tauto
  · intro P
    by_cases hp : idealValuation P f = 0
    · exact Or.inl hp
    · obtain ⟨hpr, hn⟩ := val_ne_zero_prime hp
      exact Or.inr (by simp [hm, (val_one_le hpr hn).1 hp])
  · exact split_norm hI h

theorem block_bound : Spec.blockBound := by
  rintro S f H k I ⟨u,t,d,m⟩ J M hI h hJ hband hM hmband
  have he := split_norm hI h
  apply (le_div_iff₀ (by linarith)).2
  calc
    M * J ≤ (idealNorm m : ℝ) * idealNorm t :=
      mul_le_mul hmband.1 hband.1 (by linarith) (by positivity)
    _ = (idealNorm t : ℝ) * 1 * idealNorm m := by ring
    _ ≤ (idealNorm t : ℝ) * idealNorm d * idealNorm m := by
      gcongr
      exact norm_one_le d
    _ = normSquared (embedding k.val.val) := he
    _ ≤ H := k.property.2

theorem row_exceptional : Spec.rowExceptional := by
  classical
  rintro S f I k ⟨u,t,d,m⟩ h
  refine ⟨fun P => ?_, fun P hp => ?_⟩
  · rw [(h.2 P).2.1]
    split_ifs <;> omega
  · rw [(h.2 P).2.1] at hp
    split_ifs at hp with he
    · exact he.2
    · exact (hp rfl).elim


private theorem square_cube_valuation (l j : NonzeroIdeal) (P : Ideal Integer) :
    idealValuation P (mulIdeal (powIdeal l 2) (powIdeal j 3)) =
      2 * idealValuation P l + 3 * idealValuation P j := by
  rw [val_mul, val_pow, val_pow]

theorem powerful_representation : Spec.powerfulRepresentation := by
  intro t
  constructor
  · intro ht
    let el := fun P => (idealValuation P t - 3 * (idealValuation P t % 2)) / 2
    let ej := fun P => idealValuation P t % 2
    obtain ⟨l, hl⟩ := exists_valuation t el (by intro P h he; simp [el, he] at h)
    obtain ⟨j, hj⟩ := exists_valuation t ej (by intro P h he; simp [ej, he] at h)
    have hs : CoeffSpec.Squarefree j := fun P => by rw [hj]; dsimp [ej]; omega
    have he : t = mulIdeal (powIdeal l 2) (powIdeal j 3) := by
      apply val_ext
      intro P
      rw [square_cube_valuation, hl, hj]
      have h := ht P
      dsimp [el, ej]
      omega
    refine ⟨(l,j), ⟨hs, congrArg Subtype.val he⟩, ?_⟩
    rintro ⟨l', j'⟩ ⟨hs', he'⟩
    have he' : t = mulIdeal (powIdeal l' 2) (powIdeal j' 3) := Subtype.ext he'
    have hv (P : Ideal Integer) := congrArg (idealValuation P) (he.symm.trans he')
    simp only [square_cube_valuation] at hv
    have hj' : j' = j := val_ext fun P => by
      have h₁ := hs P
      have h₂ : idealValuation P j' ≤ 1 := hs' P
      have h₃ := hv P
      omega
    subst j'
    have hl' : l' = l := val_ext fun P => by have h := hv P; omega
    rw [hl']
  · rintro ⟨⟨l,j⟩, ⟨_, he⟩, _⟩ P
    have he : t = mulIdeal (powIdeal l 2) (powIdeal j 3) := Subtype.ext he
    rw [he, square_cube_valuation]
    omega

private theorem norm_pow (a : NonzeroIdeal) (n : ℕ) :
    (idealNorm (powIdeal a n) : ℝ) = (idealNorm a : ℝ) ^ n := by
  induction n with
  | zero =>
    have h : (powIdeal a 0).val = principal 1 := by simp [powIdeal, principal]
    rw [idealNorm, h, SexticIdealSizes.norm_index 1 one_ne_zero]
    simp [normSquared]
  | succ n ih =>
    have he : powIdeal a (n + 1) = mulIdeal (powIdeal a n) a :=
      Subtype.ext (pow_succ a.val n)
    rw [he, norm_mul, ih, pow_succ]

private theorem ideal_count_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (Nat.card (idealsUpTo x) : ℝ) ≤ C * x := by
  obtain ⟨C, hC, hcount⟩ := SexticIdealSizes.ideal_count
  let A := Real.pi / (3 * Real.sqrt 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A + C, by linarith, fun x hx => ?_⟩
  by_cases h : 1 ≤ x
  · have hs : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr h)
    have hc := le_abs_self ((Nat.card (idealsUpTo x) : ℝ) - A * x)
    linarith [hc.trans (hcount x h), mul_le_mul_of_nonneg_left hs hC.le]
  · have : IsEmpty (idealsUpTo x) := ⟨fun I => h ((norm_one_le I.val).trans I.property)⟩
    simp [mul_nonneg (add_nonneg hA hC.le) hx]

private theorem powerful_finite (J : ℝ) : (Spec.powerfulBand J).Finite :=
  (ZCount.ideals_up_to_finite (2 * J)).subset fun _ h => h.2.2.le

private theorem sqrt_norm_quotient (J : ℝ) (j : NonzeroIdeal) (hJ : 0 ≤ J) :
    Real.sqrt (2 * J / (idealNorm j : ℝ) ^ 3) =
      Real.sqrt (2 * J) * (idealNorm j : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hp : 0 ≤ (idealNorm j : ℝ) := by positivity
  rw [Real.sqrt_div (by positivity), div_eq_mul_inv, Real.rpow_neg hp,
    Real.sqrt_eq_rpow ((idealNorm j : ℝ) ^ 3)]
  congr 2
  rw [← Real.rpow_natCast_mul hp]
  norm_num

theorem powerful_count : Spec.powerfulCount := by
  classical
  obtain ⟨C, hC, hcount⟩ := ideal_count_linear
  let w := fun j : NonzeroIdeal => (idealNorm j : ℝ) ^ (-(3 / 2) : ℝ)
  have hw : Summable w := SexticIdealSizes.norm_series
  have hw₀ (j : NonzeroIdeal) : 0 ≤ w j := Real.rpow_nonneg (by positivity) _
  have hwSum : 0 ≤ ∑' j, w j := tsum_nonneg hw₀
  refine ⟨C * Real.sqrt 2 * (∑' j, w j) + 1, by positivity, fun J hJ => ?_⟩
  have hJ₀ : 0 ≤ J := by linarith
  have ht := powerful_finite J
  let s := ht.toFinset
  have hs (t : ↥s) : Spec.Powerful t.val := (ht.mem_toFinset.mp t.property).1
  let pair (t : ↥s) := (powerful_representation t.val).mp (hs t) |>.exists.choose
  have hp (t : ↥s) : t.val.val = (pair t).1.val ^ 2 * (pair t).2.val ^ 3 :=
    ((powerful_representation t.val).mp (hs t) |>.exists.choose_spec).2
  let image := Finset.univ.image (fun t : ↥s => (pair t).2)
  let fiber (j : NonzeroIdeal) := Finset.univ.filter (fun t : ↥s => (pair t).2 = j)
  have hcard : s.card = ∑ j ∈ image, (fiber j).card := by
    rw [← Fintype.card_coe s, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image_of_mem _ ht)
  have hfb (j : NonzeroIdeal) :
      ((fiber j).card : ℝ) ≤ C * (Real.sqrt (2 * J) * w j) := by
    let X := 2 * J / (idealNorm j : ℝ) ^ 3
    let g (t : ↥(fiber j)) : idealsUpTo (Real.sqrt X) := by
      have hb : (pair t.val).2 = j := (Finset.mem_filter.mp t.property).2
      have he : t.val.val = mulIdeal (powIdeal (pair t.val).1 2) (powIdeal j 3) :=
        Subtype.ext (by simpa [hb, mulIdeal, powIdeal] using hp t.val)
      have hband := (ht.mem_toFinset.mp t.val.property).2.2
      rw [he, norm_mul, norm_pow, norm_pow] at hband
      refine ⟨(pair t.val).1, Real.le_sqrt_of_sq_le ?_⟩
      exact (le_div_iff₀ (by have := norm_one_le j; positivity)).2 hband.le
    have hg : Function.Injective g := by
      intro a b hab
      have h1 : (pair a.val).1 = (pair b.val).1 := congrArg Subtype.val hab
      have h2 : (pair a.val).2 = (pair b.val).2 :=
        ((Finset.mem_filter.mp a.property).2).trans (Finset.mem_filter.mp b.property).2.symm
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rw [hp a.val, hp b.val, h1, h2]
    let := (ZCount.ideals_up_to_finite (Real.sqrt X)).fintype
    have hc := Nat.card_le_card_of_injective g hg
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    have hbound := hcount (Real.sqrt X) (Real.sqrt_nonneg _)
    have hc' : ((fiber j).card : ℝ) ≤ Nat.card (idealsUpTo (Real.sqrt X)) := by
      exact_mod_cast hc
    rw [← sqrt_norm_quotient J j hJ₀]
    exact hc'.trans hbound
  refine ⟨ht, ?_⟩
  let := ht.fintype
  rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset ht]
  change (s.card : ℝ) ≤ _
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ image, C * (Real.sqrt (2 * J) * w j) :=
      Finset.sum_le_sum fun j _ => hfb j
    _ = C * Real.sqrt (2 * J) * ∑ j ∈ image, w j := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    _ ≤ C * Real.sqrt (2 * J) * ∑' j, w j :=
      mul_le_mul_of_nonneg_left (hw.sum_le_tsum image (fun j _ => hw₀ j)) (by positivity)
    _ ≤ (C * Real.sqrt 2 * (∑' j, w j) + 1) * Real.sqrt J := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.sqrt_nonneg J]


private theorem exceptional_support {S : Set (Ideal Integer)} {f d : NonzeroIdeal}
    (hd : d ∈ Spec.exceptionalDivisors S f) :
    Function.support (fun P => idealValuation P d) ⊆
      S ∪ Function.support (fun P => idealValuation P f) := by
  intro P hP
  rcases hd.2 P hP with hp | hf
  · exact Or.inl hp
  · obtain ⟨hprime, hn⟩ := val_ne_zero_prime hP
    exact Or.inr ((val_one_le hprime hn).2 hf)

theorem exceptional_count : Spec.exceptionalCount := by
  classical
  intro moduli S hS f
  let s := hS.2.1.toFinset
  let v := (Eis.prime_ideal_factorization f).1.toFinset
  let support (d : NonzeroIdeal) := (Eis.prime_ideal_factorization d).1.toFinset
  let g (d : Spec.exceptionalDivisors S f) : ↥(s ∪ v).powerset :=
    ⟨support d.val, Finset.mem_powerset.mpr fun P hP => by
      have hh := exceptional_support d.property ((Set.Finite.mem_toFinset _).mp hP)
      exact Finset.mem_union.mpr
        (hh.imp ((Set.Finite.mem_toFinset _).mpr) ((Set.Finite.mem_toFinset _).mpr))⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply val_ext
    intro P
    have h₁ : idealValuation P a.val ≤ 1 := a.property.1 P
    have h₂ : idealValuation P b.val ≤ 1 := b.property.1 P
    have h₃ : idealValuation P a.val ≠ 0 ↔ idealValuation P b.val ≠ 0 := by
      change P ∈ Function.support (fun Q => idealValuation Q a.val) ↔
        P ∈ Function.support (fun Q => idealValuation Q b.val)
      have he : support a.val = support b.val := congrArg Subtype.val hab
      calc
        _ ↔ P ∈ support a.val := (Set.Finite.mem_toFinset _).symm
        _ ↔ P ∈ support b.val := by rw [he]
        _ ↔ _ := Set.Finite.mem_toFinset _
    omega
  have hτ : 2 ^ v.card ≤ idealDivisorCount f := by
    unfold idealDivisorCount
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := v)]
    · rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun P hP => by
        have hne : idealValuation P f ≠ 0 := (Set.Finite.mem_toFinset _).mp hP
        omega
    · intro P hP
      apply (Set.Finite.mem_toFinset _).mpr
      change idealValuation P f + 1 ≠ 1 at hP
      change idealValuation P f ≠ 0
      omega
  have hScard : s.card = Nat.card S := by
    let := hS.2.1.fintype
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective g hg), ?_, ?_⟩
  · have hc := Nat.card_le_card_of_injective g hg
    rw [Nat.card_eq_fintype_card (α := ↥(s ∪ v).powerset), Fintype.card_coe, Finset.card_powerset] at hc
    calc
      _ ≤ 2 ^ (s ∪ v).card := hc
      _ ≤ 2 ^ (s.card + v.card) := Nat.pow_le_pow_right (by decide) (Finset.card_union_le ..)
      _ ≤ 2 ^ Nat.card S * idealDivisorCount f := by
        rw [pow_add, hScard]
        exact Nat.mul_le_mul_left _ hτ
  · intro d hd
    obtain ⟨a, ha, hv⟩ := val_prod s (fun _ => 1)
      (fun P hP _ => (hS.2.2.1 P ((Set.Finite.mem_toFinset _).mp hP)).symm)
    have haS : a.val = ∏ᶠ P : S, P.val := by
      let := hS.2.1.fintype
      rw [ha, finprod_eq_prod_of_fintype]
      simp only [pow_one]
      exact Finset.prod_subtype s (fun P => Set.Finite.mem_toFinset _) id
    rw [← haS]
    change d.val ∣ (mulIdeal f a).val
    rw [val_dvd]
    intro P
    rw [val_mul, hv]
    have h₁ : idealValuation P d ≤ 1 := hd.1 P
    by_cases h : idealValuation P d = 0
    · simp [h]
    · rcases hd.2 P h with hP | hP
      · have hm : P ∈ s := (Set.Finite.mem_toFinset _).2 hP
        simp [hm]
        omega
      · obtain ⟨hp, hn⟩ := val_ne_zero_prime h
        have h₂ := (val_one_le hp hn).2 hP
        omega

theorem small_exceptional_count : Spec.smallExceptionalCount := by
  intro moduli S hS ratios hUpper ε hε
  obtain ⟨C, hC, hdiv⟩ := SexticIdealSizes.divisor_power_bound 1 ε zero_le_one hε
  have hUpperRatio : 0 < ratios.upper := ratios.lower_pos.trans_le ratios.lower_le_upper
  refine ⟨(2 : ℝ) ^ Nat.card S * C * ratios.upper ^ ε, by positivity,
    fun f D R F H hRange hF => ?_⟩
  have hD := hRange.1
  have hnorm := hRange.2.2.2.2.1
  have hDpos : 0 ≤ D := by linarith
  have hDF : F ≤ D :=
    hF.le.trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  have hn : (idealNorm f.val.val : ℝ) ≤ ratios.upper * D :=
    hnorm.trans (mul_le_mul_of_nonneg_left hDF hUpperRatio.le)
  have hc := (exceptional_count moduli S hS f.val.val).2.1
  have hdiv' := hdiv f.val.val
  rw [Real.rpow_one] at hdiv'
  calc
    _ ≤ (2 : ℝ) ^ Nat.card S * (idealDivisorCount f.val.val : ℝ) := by exact_mod_cast hc
    _ ≤ (2 : ℝ) ^ Nat.card S * (C * (idealNorm f.val.val : ℝ) ^ ε) := by gcongr
    _ ≤ (2 : ℝ) ^ Nat.card S * (C * (ratios.upper * D) ^ ε) := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hUpperRatio.le hDpos]; ring

private theorem unit_card : Nat.card Integerˣ ≤ 6 := by
  classical
  let s : Finset Integer :=
    {1, -1, integralOmega, -integralOmega, integralOmega ^ 2, -(integralOmega ^ 2)}
  let g (u : Integerˣ) : ↥s :=
    ⟨u.val, by simpa [s] using (Eis.units_classification u.val).mp u.isUnit⟩
  have hg : Function.Injective g := fun _ _ h => Units.ext (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at hc
  exact hc.trans (Finset.card_le_six)

theorem small_group_count : Spec.smallGroupCount := by
  intro moduli S hS ratios hUpper ε hε
  obtain ⟨C, hC, h⟩ := small_exceptional_count moduli S hS ratios hUpper ε hε
  obtain ⟨B, hB, hb⟩ := powerful_count
  refine ⟨6 * B * C, by positivity, fun f D R F H J hRange hF hJ => ?_⟩
  rw [Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hu : (Nat.card Integerˣ : ℝ) ≤ 6 := by exact_mod_cast unit_card
  have h₁ := (hb J hJ).2
  have h₂ := h f D R F H hRange hF
  calc
    _ ≤ 6 * ((B * Real.sqrt J) * (C * D ^ ε)) := by
      gcongr
    _ = _ := by ring

private def rowIdeal (k : NonzeroElement) : NonzeroIdeal :=
  ⟨principal k.val, by simpa [principal] using k.property⟩

private theorem dyadic_band_exists_unique (n : ℕ) (hn : n ≠ 0) :
    ∃! j : ℕ, InDyadicBand (2 ^ j) (n : ℝ) := by
  have h₁ := Nat.pow_log_le_self 2 hn
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ'] at h₂
  refine ⟨Nat.log 2 n, ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩, fun j hj => ?_⟩
  have hl : (2 : ℕ) ^ j ≤ n := by exact_mod_cast hj.1
  have hu : n < 2 * 2 ^ j := by exact_mod_cast hj.2
  rw [← pow_succ'] at hu
  exact (Nat.log_eq_of_pow_le_of_lt_pow hl hu).symm

theorem partition : Spec.partition := by
  intro S f k
  obtain ⟨⟨u,t,d,m⟩, ha, hu⟩ := decomposition S f k (rowIdeal k) rfl
  obtain ⟨j, hj, hj'⟩ := dyadic_band_exists_unique (idealNorm t)
    (ZCount.ideal_norm_pos t).ne'
  obtain ⟨b, hb, hb'⟩ := dyadic_band_exists_unique (idealNorm m)
    (ZCount.ideal_norm_pos m).ne'
  refine ⟨(j,b,u,t,d), ⟨rowIdeal k, rfl, m, ha, hj, hb⟩, ?_⟩
  rintro ⟨j',b',u',t',d'⟩ ⟨I,hI,m',hs,hj₁,hb₁⟩
  have hI' : I = rowIdeal k := Subtype.ext hI
  subst I
  have he := hu (u',t',d',m') hs
  injection he with hU hrest
  injection hrest with hT hrest
  injection hrest with hD hM
  subst u' t' d' m'
  rw [hj' j' hj₁, hb' b' hb₁]

theorem partition_mass : Spec.partitionMass := by
  classical
  intro S f H c hc
  let fiber (g : Spec.Group) :=
    {k : SexticRows.Spec.rowIndexValue H // Spec.InGroup S f k.val g}
  let forget : (Σ g, fiber g) → SexticRows.Spec.rowIndexValue H := fun a => a.2.val
  have hf : Function.Bijective forget := by
    constructor
    · rintro ⟨g,k,hk⟩ ⟨g',k',hk'⟩ h
      change k = k' at h
      subst k'
      obtain ⟨a, _, ha⟩ := partition S f k.val
      have he := (ha g hk).trans (ha g' hk').symm
      subst g'
      rfl
    · intro k
      obtain ⟨g, hg, _⟩ := partition S f k.val
      exact ⟨⟨g,k,hg⟩, rfl⟩
  let e := Equiv.ofBijective forget hf
  let g (a : Σ g, fiber g) := ‖c (forget a)‖ ^ 2
  have hkf : Finite (SexticRows.Spec.rowIndexValue H) := by
    let e' (k : SexticRows.Spec.rowIndexValue H) : SexticIdealSizes.Spec.elementsUpTo H :=
      ⟨k.val.val, k.val.property, k.property.2⟩
    have he' : Function.Injective e' := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun a : SexticIdealSizes.Spec.elementsUpTo H => a.val) h))
    let := ((SexticIdealSizes.element_count.1 H).1).fintype
    exact Finite.of_injective e' he'
  let : Finite (Σ g, fiber g) := Finite.of_injective forget hf.1
  let := Fintype.ofFinite (Σ g, fiber g)
  have hsum : Summable g := (hasSum_fintype g).summable
  have hfib (a : Spec.Group) : Summable (fun k : fiber a => ‖c k.val‖ ^ 2) := by
    let : Fintype (fiber a) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  change (∑' a : Spec.Group, ∑' k : fiber a, ‖c k.val‖ ^ 2) ≤ 1
  rw [← hsum.tsum_sigma' hfib]
  exact (e.tsum_eq (fun k => ‖c k‖ ^ 2)).trans_le hc

end

end OrdinaryV89.SexticPowerfulRows

import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CuspCubeSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.CuspCubeSeries

noncomputable section
open Classical
open scoped BigOperators
open CuspSpec ZZetaSpec
open private principal_nonzero principal_pow primary_iff primary_not_lambda
  lambda_ne_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private idealMul idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private divisorEquiv unitIdeal mobius_fiber_sum mobius_summable term_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta

private abbrev Divisors (I : NonzeroIdeal) := {D : NonzeroIdeal // I.val ≤ D.val}

private theorem divisor_norm_le (I : NonzeroIdeal) (D : Divisors I) :
    idealNorm D.val ≤ idealNorm I := by
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr D.property
  have hk : K ≠ 0 := by
    rintro rfl
    exact I.property (by simpa using hK)
  let p : NonzeroIdeal × NonzeroIdeal := (D.val, ⟨K, hk⟩)
  have he : idealMul p = I := Subtype.ext hK.symm
  have hn := (congrArg idealNorm he).symm.trans (idealNorm_mul p)
  rw [hn]
  exact Nat.le_mul_of_pos_right _ (ZCount.ideal_norm_pos p.2)

private instance (I : NonzeroIdeal) : Finite (Divisors I) := by
  let : Finite (idealsUpTo (idealNorm I)) := (ZCount.ideals_up_to_finite _).to_subtype
  exact Finite.of_injective
    (fun D : Divisors I => (⟨D.val, by
      change (idealNorm D.val : ℝ) ≤ (idealNorm I : ℝ)
      exact_mod_cast divisor_norm_le I D⟩ : idealsUpTo (idealNorm I)))
    (fun _ _ h => Subtype.ext (congrArg (fun Q : idealsUpTo (idealNorm I) => Q.val) h))

private instance (I : NonzeroIdeal) : Fintype (Divisors I) := Fintype.ofFinite _

private def idealCube (I : NonzeroIdeal) : NonzeroIdeal := ⟨I.val ^ 3, pow_ne_zero _ I.property⟩

private theorem norm_cube (I : NonzeroIdeal) : idealNorm (idealCube I) = idealNorm I ^ 3 := by
  have he : idealCube I = idealMul (idealMul (I, I), I) := Subtype.ext (by
    change I.val ^ 3 = I.val * I.val * I.val
    simp [pow_succ])
  rw [he, idealNorm_mul, idealNorm_mul]
  simp [pow_succ]

private theorem unit_iff_sup (I : Ideal Integer) (a : Integer) :
    IsUnit (Ideal.Quotient.mk I a) ↔ I ⊔ principal a = ⊤ := by
  rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span]
  rw [← Ideal.comap_eq_top_iff (f := Ideal.Quotient.mk I),
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  rfl

private theorem mobius_count (I : NonzeroIdeal) (a : Integer) :
    (∑ D : Divisors I, if a ∈ D.val.val then (idealMobius D.val : ℂ) else 0) =
      if IsUnit (Ideal.Quotient.mk I.val a) then 1 else 0 := by
  let J : NonzeroIdeal := ⟨I.val ⊔ principal a, fun h =>
    I.property (eq_bot_iff.mpr (le_sup_left.trans (le_of_eq h)))⟩
  have hJ (D : Divisors I) : a ∈ D.val.val ↔ J.val ≤ D.val.val := by
    change _ ↔ I.val ⊔ principal a ≤ D.val.val
    rw [sup_le_iff, and_iff_right D.property]
    exact ⟨fun h => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h),
      fun h => h (Ideal.mem_span_singleton_self a)⟩
  let E : {D : Divisors I // J.val ≤ D.val.val} ≃ Divisors J :=
    { toFun := fun D => ⟨D.val.val, D.property⟩
      invFun := fun D => ⟨⟨D.val, le_sup_left.trans D.property⟩, D.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (∑' D : Divisors J, (idealMobius D.val : ℂ)) = if J = unitIdeal then 1 else 0 := by
    have h := mobius_fiber_sum J
    rw [← (divisorEquiv J).symm.tsum_eq] at h
    have hfirst (D : Divisors J) : ((divisorEquiv J).symm D).val.1 = D.val :=
      congrArg Subtype.val ((divisorEquiv J).apply_symm_apply D)
    simpa only [hfirst] using h
  simp only [hJ, ← Finset.sum_filter]
  let : Fintype {D : Divisors I // J.val ≤ D.val.val} := Fintype.ofFinite _
  rw [Finset.sum_subtype (p := fun D : Divisors I => J.val ≤ D.val.val)
    (Finset.univ.filter fun D : Divisors I => J.val ≤ D.val.val) (by simp)
    (fun D => (idealMobius D.val : ℂ))]
  rw [tsum_fintype] at he
  rw [Fintype.sum_equiv E (fun D => (idealMobius D.val.val : ℂ))
    (fun D => (idealMobius D.val : ℂ)) (fun _ => rfl), he]
  have : J = unitIdeal ↔ I.val ⊔ principal a = ⊤ :=
    ⟨fun h => (congrArg Subtype.val h).trans Ideal.one_eq_top,
      fun h => Subtype.ext (h.trans Ideal.one_eq_top.symm)⟩
  simp only [this, unit_iff_sup]

private theorem kernel_count {I D : NonzeroIdeal} [Fintype (Integer ⧸ I.val)]
    (h : I.val ≤ D.val) :
    (∑ x : Integer ⧸ I.val, if Ideal.Quotient.factor h x = 0 then (1 : ℂ) else 0) =
      (idealNorm I : ℂ) / (idealNorm D : ℂ) := by
  let q := (Ideal.Quotient.factor h).toAddMonoidHom
  have hker := AddSubgroup.card_ker_mul_card_of_surjective (f := q)
    (Ideal.Quotient.factor_surjective h)
  change Nat.card q.ker * idealNorm D = idealNorm I at hker
  have hd : (idealNorm D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ZCount.ideal_norm_pos D).ne'
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply (eq_div_iff hd).mpr
  have hc : (Finset.univ.filter (fun x : Integer ⧸ I.val => Ideal.Quotient.factor h x = 0)).card =
      Nat.card q.ker := by
    let : Fintype q.ker := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    symm
    exact Fintype.card_of_subtype _ (fun x => by simp [q])
  rw [hc]
  exact_mod_cast hker

private def idealTotient (I : NonzeroIdeal) : ℕ := Nat.card (Integer ⧸ I.val)ˣ

/-- Möbius inversion applied to the reduction of units modulo the cube. -/
private theorem totient_cube (I : NonzeroIdeal) :
    (idealTotient (idealCube I) : ℂ) =
      (idealNorm I : ℂ) ^ 3 * ∑ D : Divisors I, (idealMobius D.val : ℂ) / idealNorm D.val := by
  let T := idealCube I
  let : Finite (Integer ⧸ T.val) := Nat.finite_of_card_ne_zero (ZCount.ideal_norm_pos T).ne'
  let : Fintype (Integer ⧸ T.val) := Fintype.ofFinite _
  let hle : T.val ≤ I.val := Ideal.pow_le_self (by decide : (3 : ℕ) ≠ 0)
  let q (D : Divisors I) := Ideal.Quotient.factor (hle.trans D.property)
  have hs (x : Integer ⧸ T.val) : (if IsUnit x then (1 : ℂ) else 0) =
      ∑ D : Divisors I, if q D x = 0 then (idealMobius D.val : ℂ) else 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [show IsUnit (Ideal.Quotient.mk T.val a) ↔ IsUnit (Ideal.Quotient.mk I.val a) from
      Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I.val (by decide : (3 : ℕ) ≠ 0)]
    simp only [q, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (mobius_count I a).symm
  have hc : (idealTotient T : ℂ) = ∑ x : Integer ⧸ T.val, if IsUnit x then (1 : ℂ) else 0 := by
    let e : (Integer ⧸ T.val)ˣ ≃ {x : Integer ⧸ T.val // IsUnit x} :=
      { toFun := fun u => ⟨u.val, u.isUnit⟩
        invFun := fun x => x.property.unit
        left_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit)
        right_inv := fun x => Subtype.ext x.property.unit_spec }
    rw [idealTotient, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter fun x : Integer ⧸ T.val => IsUnit x) (by simp),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (idealTotient T : ℂ) = _
  rw [hc, Finset.sum_congr rfl (fun x _ => hs x), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  have hm (x : Integer ⧸ T.val) :
      (if q D x = 0 then (idealMobius D.val : ℂ) else 0) =
        (if q D x = 0 then (1 : ℂ) else 0) * idealMobius D.val := by
    split <;> simp
  simp_rw [hm, ← Finset.sum_mul]
  rw [kernel_count (hle.trans D.property), show idealNorm T = idealNorm I ^ 3 from norm_cube I,
    Nat.cast_pow]
  ring

private def allowedIdeal (f : Family) (I : NonzeroIdeal) : Prop :=
  ∀ P : PrimeIdeal, removed f P → ¬ I.val ≤ P.val.val

private def allowedWeight (f : Family) (I : NonzeroIdeal) : ℂ :=
  if allowedIdeal f I then 1 else 0

private theorem allowedWeight_complete (f : Family) : IsCompleteWeight (allowedWeight f) := by
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro I h
    exact ite_eq_left fun P _ hp => P.property.ne_top (top_le_iff.mp (h ▸ hp))
  · intro I J K hK
    have h : allowedIdeal f K ↔ allowedIdeal f I ∧ allowedIdeal f J := by
      unfold allowedIdeal
      have hp (P : PrimeIdeal) : K.val ≤ P.val.val ↔ I.val ≤ P.val.val ∨ J.val ≤ P.val.val :=
        hK ▸ P.property.mul_le
      simp only [hp, not_or, imp_and, forall_and]
    simp only [allowedWeight, h]
    split_ifs <;> simp_all
  · intro I
    unfold allowedWeight
    split <;> simp

private theorem series_convolution (w : NonzeroIdeal → ℂ) (hw : IsCompleteWeight w)
    (t : ℂ) (ht : 1 < t.re) (ht' : 1 < (t + 1).re) :
    (∑' I : NonzeroIdeal, dirichletTerm w t I *
      ∑ D : Divisors I, (idealMobius D.val : ℂ) / idealNorm D.val) =
        idealSeries w t / idealSeries w (t + 1) := by
  let a := dirichletTerm (fun I => (idealMobius I : ℂ) * w I) (t + 1)
  let b := dirichletTerm w t
  have ha := mobius_summable hw ht'
  have hb := ZZeta.absolute_convergence w t hw.2.2 ht
  have hab : Summable (fun p : NonzeroIdeal × NonzeroIdeal => a p.1 * b p.2) :=
    summable_mul_of_summable_norm ha hb
  have hresult : (∑' I, a I) * (∑' I, b I) = idealSeries w t / idealSeries w (t + 1) := by
    change idealSeries (fun I => (idealMobius I : ℂ) * w I) (t + 1) * idealSeries w t = _
    rw [ZZeta.reciprocal w _ hw ht', div_eq_mul_inv, mul_comm]
  rw [← hresult, ha.of_norm.tsum_mul_tsum hb.of_norm hab,
    ← (Equiv.sigmaFiberEquiv idealMul).tsum_eq]
  have hsum := (Equiv.sigmaFiberEquiv idealMul).summable_iff.mpr hab
  change _ = ∑' p, ((fun q : NonzeroIdeal × NonzeroIdeal => a q.1 * b q.2) ∘
    Equiv.sigmaFiberEquiv idealMul) p
  rw [hsum.tsum_sigma' (fun _ => hsum.comp_injective sigma_mk_injective)]
  apply tsum_congr
  intro I
  change b I * (∑ D : Divisors I, _) =
    ∑' p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I}, a p.val.1 * b p.val.2
  have hterm (p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I}) :
      a p.val.1 * b p.val.2 = b I * ((idealMobius p.val.1 : ℂ) / idealNorm p.val.1) := by
    have hz : (idealNorm p.val.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ZCount.ideal_norm_pos _).ne'
    rw [← congrArg b p.property]
    change a p.val.1 * b p.val.2 = dirichletTerm w t (idealMul p.val) * _
    rw [term_mul hw]
    have hexp : -(t + 1) = -t - 1 := by ring
    simp only [a, b, dirichletTerm, hexp, Complex.cpow_sub _ _ hz, Complex.cpow_one]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← (divisorEquiv I).symm.tsum_eq]
  have hfirst (D : Divisors I) : ((divisorEquiv I).symm D).val.1 = D.val :=
    congrArg Subtype.val ((divisorEquiv I).apply_symm_apply D)
  simp_rw [hfirst]
  rw [tsum_fintype]

private def primaryPrincipal (a : Integer) (ha : IsPrimary a) : NonzeroIdeal :=
  ⟨principal a, (principal_nonzero a).mpr fun h => primary_not_lambda ha (h ▸ dvd_zero _)⟩

private def ramifiedPrime : PrimeIdeal :=
  ⟨⟨principal ramifiedInteger, (principal_nonzero _).mpr lambda_ne_zero⟩,
    Eis.ramified_prime.2.2.2.2.1⟩

private def auxiliaryPrime (π : ZSeriesSpec.PrimaryPrime) : PrimeIdeal :=
  ⟨ZSeriesSpec.primeIdeal π, Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr π.property.2)⟩

private theorem allowed_iff (f : Family) (I : NonzeroIdeal) :
    allowedIdeal f I ↔ ¬ I.val ≤ principal ramifiedInteger ∧
      match f with
      | .base => True
      | .u π | .v π => ¬ I.val ≤ principal π.val := by
  constructor
  · intro h
    refine ⟨h ramifiedPrime (Or.inl rfl), ?_⟩
    cases f with
    | base => trivial
    | u π => exact h (auxiliaryPrime π) (Or.inr rfl)
    | v π => exact h (auxiliaryPrime π) (Or.inr rfl)
  · rintro ⟨hRam, hπ⟩ P (hp | hp)
    · simpa only [hp] using hRam
    · cases f with
      | base => exact False.elim hp
      | u π => simpa only [hp] using hπ
      | v π => simpa only [hp] using hπ

private theorem allowed_primary (f : Family) (a : Integer) (ha : IsPrimary a) :
    allowedIdeal f (primaryPrincipal a ha) ↔ allowedBase f a := by
  rw [allowed_iff]
  have hp (x : Integer) : (primaryPrincipal a ha).val ≤ principal x ↔ x ∣ a :=
    Ideal.span_singleton_le_span_singleton
  cases f <;> simp [allowedBase, hp, ha, primary_not_lambda ha]

private theorem ideal_coprime_three (I : NonzeroIdeal) (h : ¬ I.val ≤ principal ramifiedInteger) :
    I.val ⊔ principal 3 = ⊤ := by
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
  have h3 : (3 : Integer) ∈ P := le_sup_right.trans hle (Ideal.mem_span_singleton_self _)
  have hRam := Eis.ramified_prime.2.2.2.2.2 P hP.isPrime h3
  exact h (hRam ▸ le_sup_left.trans hle)

private abbrev AllowedElements (f : Family) := {a : Integer // allowedBase f a}
private abbrev AllowedIdeals (f : Family) := {I : NonzeroIdeal // allowedIdeal f I}
private abbrev AllowedCubes (f : Family) :=
  {b : AllowedElements f // ∃ a : Integer, IsPrimary a ∧ b.val = a ^ 3}

private def primaryIdealEquiv (f : Family) : AllowedElements f ≃ AllowedIdeals f :=
  Equiv.ofBijective (fun a => ⟨primaryPrincipal a.val a.property.1,
    (allowed_primary f a.val a.property.1).2 a.property⟩) <| by
    constructor
    · intro a b h
      let I := primaryPrincipal a.val a.property.1
      have hI := ideal_coprime_three I ((allowed_iff f I).mp
        ((allowed_primary f a.val a.property.1).mpr a.property)).1
      obtain ⟨x, _, hx⟩ := Eis.primary_generator I hI
      have hb : principal b.val = I.val := congrArg (fun J : AllowedIdeals f => J.val.val) h.symm
      exact Subtype.ext ((hx a.val ⟨rfl, a.property.1⟩).trans (hx b.val ⟨hb, b.property.1⟩).symm)
    · intro I
      obtain ⟨a, ⟨ha, hprima⟩, _⟩ :=
        Eis.primary_generator I.val (ideal_coprime_three I.val ((allowed_iff f I.val).mp I.property).1)
      have h : primaryPrincipal a hprima = I.val := Subtype.ext ha
      exact ⟨⟨a, (allowed_primary f a hprima).mp (h ▸ I.property)⟩, Subtype.ext h⟩

private theorem primary_pow_three {a : Integer} (ha : IsPrimary a) : IsPrimary (a ^ 3) := by
  rw [primary_iff] at ha ⊢
  simp [ha]

private theorem allowed_pow_three (f : Family) {a : Integer} (ha : IsPrimary a) :
    allowedBase f (a ^ 3) ↔ allowedBase f a := by
  have hp := primary_pow_three ha
  cases f with
  | base => simp [allowedBase, ha, hp]
  | u π => simp [allowedBase, ha, hp, π.property.2.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0)]
  | v π => simp [allowedBase, ha, hp, π.property.2.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0)]

private def cubeEquiv (f : Family) : AllowedElements f ≃ AllowedCubes f :=
  Equiv.ofBijective (fun a => ⟨⟨a.val ^ 3, (allowed_pow_three f a.property.1).2 a.property⟩,
    a.val, a.property.1, rfl⟩) <| by
    constructor
    · intro a b h
      have hp : a.val ^ 3 = b.val ^ 3 := congrArg (fun c : AllowedCubes f => c.val.val) h
      apply (primaryIdealEquiv f).injective
      apply Subtype.ext
      apply Subtype.ext
      have hh (x y : Integer) (hxy : x ^ 3 = y ^ 3) : principal x ≤ principal y := by
        apply Ideal.span_singleton_le_span_singleton.mpr
        exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0)).mp (hxy ▸ dvd_refl _)
      exact le_antisymm (hh _ _ hp) (hh _ _ hp.symm)
    · intro b
      obtain ⟨a, ha, hb⟩ := b.property
      have hab : allowedBase f a := (allowed_pow_three f ha).mp (hb ▸ b.val.property)
      exact ⟨⟨a, hab⟩, Subtype.ext (Subtype.ext hb.symm)⟩

private theorem cube_series_eq (f : Family) (s : ℂ) :
    (∑' b : AllowedElements f, cubeCoefficient b.val * (elementNorm b.val : ℂ) ^ (-s)) =
      ∑' I : AllowedIdeals f,
        (idealTotient (idealCube I.val) : ℂ) * ((idealNorm I.val : ℂ) ^ 3) ^ (-s) := by
  let S : Set (AllowedElements f) := {b | ∃ a : Integer, IsPrimary a ∧ b.val = a ^ 3}
  have hleft : (∑' b : AllowedElements f, cubeCoefficient b.val * (elementNorm b.val : ℂ) ^ (-s)) =
      ∑' b : S, (totient b.val.val : ℂ) * (elementNorm b.val.val : ℂ) ^ (-s) := by
    rw [_root_.tsum_subtype S (fun b : AllowedElements f =>
      (totient b.val : ℂ) * (elementNorm b.val : ℂ) ^ (-s))]
    apply tsum_congr
    intro b
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, cubeCoefficient, ite_eq_left (show ∃ a : Integer, IsPrimary a ∧ b.val = a ^ 3 from hb)]
    · simp only [Set.indicator_of_notMem hb, cubeCoefficient, ite_eq_right (show ¬ ∃ a : Integer, IsPrimary a ∧ b.val = a ^ 3 from hb), zero_mul]
  rw [hleft]
  change (∑' b : AllowedCubes f, (totient b.val.val : ℂ) *
    (elementNorm b.val.val : ℂ) ^ (-s)) = _
  rw [← (cubeEquiv f).tsum_eq, ← (primaryIdealEquiv f).tsum_eq]
  apply tsum_congr
  intro a
  let I := primaryPrincipal a.val a.property.1
  change (totient (a.val ^ 3) : ℂ) * (elementNorm (a.val ^ 3) : ℂ) ^ (-s) =
    (idealTotient (idealCube I) : ℂ) * ((idealNorm I : ℂ) ^ 3) ^ (-s)
  have hn : a.val ≠ 0 := fun h => primary_not_lambda a.property.1 (h ▸ dvd_zero _)
  have ht : totient (a.val ^ 3) = idealTotient (idealCube I) := by
    unfold totient idealTotient
    rw [principal_pow]
    rfl
  have hq : (elementNorm (a.val ^ 3) : ℂ) = (idealNorm I : ℂ) ^ 3 := by
    have h := Eis.norm_index (a.val ^ 3) (pow_ne_zero _ hn)
    rw [principal_pow] at h
    change (idealNorm (idealCube I) : ℝ) = elementNorm (a.val ^ 3) at h
    rw [← h, Complex.ofReal_natCast, norm_cube, Nat.cast_pow]
  rw [ht, hq]

/-- The cube series is the quotient of the two ideal series with the cusp primes deleted. -/
theorem cube_euler_product_conditional : CuspCubeSeriesSpec.eulerStatement := by
  intro f s hs
  let t : ℂ := 3 * s - 3
  have ht : 1 < t.re := by
    change 1 < (3 * s - 3).re
    simp [Complex.mul_re]
    linarith
  have ht' : 1 < (t + 1).re := by
    simp
    linarith
  have he : t + 1 = 3 * s - 2 := by dsimp [t]; ring
  change _ = idealSeries (allowedWeight f) t / idealSeries (allowedWeight f) (3 * s - 2)
  rw [← he, ← series_convolution _ (allowedWeight_complete f) t ht ht', cube_series_eq]
  let S : Set NonzeroIdeal := {I | allowedIdeal f I}
  change (∑' I : S, (idealTotient (idealCube I.val) : ℂ) *
    ((idealNorm I.val : ℂ) ^ 3) ^ (-s)) = _
  rw [_root_.tsum_subtype S (fun I : NonzeroIdeal =>
    (idealTotient (idealCube I) : ℂ) * ((idealNorm I : ℂ) ^ 3) ^ (-s))]
  apply tsum_congr
  intro I
  by_cases hI : I ∈ S
  · rw [Set.indicator_of_mem hI, totient_cube, dirichletTerm, allowedWeight, ite_eq_left (show allowedIdeal f I from hI), one_mul]
    have hN : (idealNorm I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ZCount.ideal_norm_pos I).ne'
    rw [← Complex.natCast_cpow_natCast_mul (idealNorm I) 3 (-s)]
    change _ = (idealNorm I : ℂ) ^ (-t) * _
    have htEq : -t = 3 + 3 * -s := by dsimp [t]; ring
    rw [htEq, Complex.cpow_add _ _ hN, Complex.cpow_ofNat, Nat.cast_ofNat]
    ring
  · rw [Set.indicator_of_notMem hI, dirichletTerm, allowedWeight, ite_eq_right (show ¬ allowedIdeal f I from hI), zero_mul, zero_mul]

end
end LocalUniformity.Eisenstein.CuspCubeSeries

theorem _root_.«LocalUniformity».«Eisenstein».«CuspCubeSeries».«cube_euler_product» : _root_.«LocalUniformity».«Eisenstein».«CuspCubeSeriesSpec».«eulerStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CuspCubeSeries».«cube_euler_product_conditional»

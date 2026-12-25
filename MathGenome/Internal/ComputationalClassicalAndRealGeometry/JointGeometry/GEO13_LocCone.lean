import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocCone

/-! The localization and certificate steps of GEO13-C02-03. -/

namespace JointGeometry.GEO13

abbrev QuotientLocalization := @Specs.JointGeometry.GEO13.QuotientLocalization
abbrev quotientLocalizationMap := @Specs.JointGeometry.GEO13.quotientLocalizationMap
abbrev localizedPreordering := @Specs.JointGeometry.GEO13.localizedPreordering

variable {A : Type*} [CommRing A] (I : Ideal A) (S : Submonoid A)

private abbrev localizationDenominator (s : S) : S.map (Ideal.Quotient.mk I) :=
  ⟨Ideal.Quotient.mk I ↑s, S.apply_coe_mem_map (Ideal.Quotient.mk I) s⟩

private theorem localizationDenominator_one :
    localizationDenominator I S 1 = 1 := by
  apply Subtype.ext
  exact map_one (Ideal.Quotient.mk I)

private theorem localizationDenominator_mul (s r : S) :
    localizationDenominator I S (s * r) =
      localizationDenominator I S s * localizationDenominator I S r := by
  apply Subtype.ext
  exact map_mul (Ideal.Quotient.mk I) (s : A) (r : A)

private theorem localizationDenominator_surjective :
    Function.Surjective (localizationDenominator I S) := by
  intro d
  obtain ⟨s, hs, he⟩ := Submonoid.mem_map.mp d.property
  exact ⟨⟨s, hs⟩, Subtype.ext he⟩

local notation "B" => QuotientLocalization I S

theorem localizedPreordering_isLeast (T : Set A) (hT : IsPreordering T) :
    IsLeast {P : Set B | IsPreordering P ∧ quotientLocalizationMap I S '' T ⊆ P}
      (localizedPreordering I S T) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x
    obtain ⟨⟨b, d⟩, rfl⟩ := IsLocalization.mk'_surjective
      (S.map (Ideal.Quotient.mk I)) (S := B) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨s, rfl⟩ := localizationDenominator_surjective I S d
    refine ⟨a ^ 2, hT.1 a, s, ?_⟩
    rw [map_pow, IsLocalization.mk'_pow]
  · rintro _ _ ⟨t, ht, s, rfl⟩ ⟨v, hv, r, rfl⟩
    refine ⟨t * (r : A) ^ 2 + v * (s : A) ^ 2,
      hT.2.1 (hT.2.2 ht (hT.1 r)) (hT.2.2 hv (hT.1 s)), s * r, ?_⟩
    change IsLocalization.mk' B _ (localizationDenominator I S s ^ 2) +
      IsLocalization.mk' B _ (localizationDenominator I S r ^ 2) =
      IsLocalization.mk' B _ (localizationDenominator I S (s * r) ^ 2)
    rw [← IsLocalization.mk'_add, localizationDenominator_mul, mul_pow]
    congr 1
  · rintro _ _ ⟨t, ht, s, rfl⟩ ⟨v, hv, r, rfl⟩
    refine ⟨t * v, hT.2.2 ht hv, s * r, ?_⟩
    change IsLocalization.mk' B _ (localizationDenominator I S s ^ 2) *
      IsLocalization.mk' B _ (localizationDenominator I S r ^ 2) =
      IsLocalization.mk' B _ (localizationDenominator I S (s * r) ^ 2)
    rw [← IsLocalization.mk'_mul, localizationDenominator_mul, mul_pow, map_mul]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ht, 1, ?_⟩
    change (algebraMap (A ⧸ I) B) (Ideal.Quotient.mk I t) =
      IsLocalization.mk' B _ (localizationDenominator I S 1 ^ 2)
    rw [localizationDenominator_one, one_pow, IsLocalization.mk'_one]
  · intro P hP
    change IsPreordering P ∧ quotientLocalizationMap I S '' T ⊆ P at hP
    rintro _ ⟨t, ht, s, rfl⟩
    change IsLocalization.mk' B (Ideal.Quotient.mk I t)
      (localizationDenominator I S s ^ 2) ∈ P
    have hsquare : IsLocalization.mk' B 1 (localizationDenominator I S s ^ 2) =
        IsLocalization.mk' B 1 (localizationDenominator I S s) ^ 2 := by
      rw [← IsLocalization.mk'_pow, one_pow]
    rw [IsLocalization.mk'_eq_mul_mk'_one, hsquare]
    exact hP.1.2.2 (hP.2 ⟨t, ht, rfl⟩) (hP.1.1 _)

theorem neg_one_mem_localizedPreordering_iff (T : Set A) (hT : IsPreordering T) :
    -1 ∈ localizedPreordering I S T ↔
      ∃ s ∈ S, ∃ t ∈ T, ∃ i ∈ I, s ^ 2 + t + i = 0 := by
  let f := quotientLocalizationMap I S
  have fraction_eq (t : A) (s : S) :
      (-1 : B) = IsLocalization.mk' B (Ideal.Quotient.mk I t)
        (localizationDenominator I S s ^ 2) ↔ f ((s : A) ^ 2 + t) = 0 := by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, neg_one_mul]
    change f t = -(f ((s : A) ^ 2)) ↔ f ((s : A) ^ 2 + t) = 0
    rw [map_add, add_eq_zero_iff_eq_neg']
  constructor
  · rintro ⟨t, ht, s, he⟩
    have hz := (fraction_eq t s).mp he
    change (algebraMap (A ⧸ I) B) (Ideal.Quotient.mk I ((s : A) ^ 2 + t)) = 0 at hz
    rw [← map_zero (algebraMap (A ⧸ I) B)] at hz
    obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq
      (M := S.map (Ideal.Quotient.mk I)) hz
    obtain ⟨r, rfl⟩ := localizationDenominator_surjective I S d
    have hmem : (r : A) * ((s : A) ^ 2 + t) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul]
      simpa [localizationDenominator] using hd
    -- Multiply by the annihilator again to obtain a square multiplier.
    have hsum : ((r : A) * (s : A)) ^ 2 + (r : A) ^ 2 * t ∈ I := by
      rw [mul_pow, ← mul_add, pow_two, mul_assoc]
      exact I.mul_mem_left (r : A) hmem
    exact ⟨r * s, S.mul_mem r.property s.property, (r : A) ^ 2 * t,
      hT.2.2 (hT.1 r) ht, _, I.neg_mem hsum, add_neg_cancel _⟩
  · rintro ⟨s, hs, t, ht, i, hi, he⟩
    refine ⟨t, ht, ⟨s, hs⟩, (fraction_eq t ⟨s, hs⟩).mpr ?_⟩
    have hqi : Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    have hfi : f i = 0 := by
      change (algebraMap (A ⧸ I) B) (Ideal.Quotient.mk I i) = 0
      rw [hqi, map_zero]
    simpa only [map_add, hfi, add_zero, map_zero] using congrArg f he

end JointGeometry.GEO13

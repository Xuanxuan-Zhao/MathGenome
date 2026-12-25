import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocCone

/-! Localizing a preordering and detecting infeasibility (GEO13-C02-03). -/

namespace JointGeometry.GEO13

universe u

variable {A : Type u} [CommRing A]

theorem exists_orderedField_evaluation_iff_no_certificate
    (T : Set A) (I : Ideal A) (S : Submonoid A) (hT : IsPreordering T) :
    (∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (f : A →+* K),
      (∀ t ∈ T, 0 ≤ f t) ∧ (∀ i ∈ I, f i = 0) ∧ (∀ s ∈ S, f s ≠ 0)) ↔
      ¬ ∃ s ∈ S, ∃ t ∈ T, ∃ i ∈ I, s ^ 2 + t + i = 0 := by
  constructor
  · rintro ⟨K, _, _, _, f, hfT, hfI, hfS⟩ ⟨s, hs, t, ht, i, hi, he⟩
    have hzero : f s ^ 2 + f t = 0 := by
      simpa only [map_add, map_pow, hfI i hi, add_zero, map_zero] using congrArg f he
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hfS s hs)) (hfT t ht)))
      hzero
  · intro hcertificate
    obtain ⟨hP, hTP⟩ := (localizedPreordering_isLeast I S T hT).1
    have hproper : IsProperPreordering (localizedPreordering I S T) :=
      ⟨hP, fun hneg => hcertificate ((neg_one_mem_localizedPreordering_iff I S T hT).mp hneg)⟩
    obtain ⟨K, _, _, _, g, hg⟩ :=
      (properPreordering_iff_exists_orderedField_evaluation hP).mp hproper
    refine ⟨K, inferInstance, inferInstance, inferInstance,
      g.comp (quotientLocalizationMap I S), ?_, ?_, ?_⟩
    · intro t ht
      exact hg _ (hTP ⟨t, ht, rfl⟩)
    · intro i hi
      change g ((algebraMap (A ⧸ I) (QuotientLocalization I S)) (Ideal.Quotient.mk I i)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero, map_zero]
    · intro s hs
      let d : S.map (Ideal.Quotient.mk I) :=
        ⟨Ideal.Quotient.mk I s, Submonoid.mem_map.mpr ⟨s, hs, rfl⟩⟩
      have hunit : IsUnit (quotientLocalizationMap I S s) :=
        IsLocalization.map_units (S := QuotientLocalization I S) d
      exact (hunit.map g).ne_zero

theorem exists_orderedField_evaluation_iff_exists_primeCone
    (T : Set A) (I : Ideal A) (S : Submonoid A) :
    (∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (f : A →+* K),
      (∀ t ∈ T, 0 ≤ f t) ∧ (∀ i ∈ I, f i = 0) ∧ (∀ s ∈ S, f s ≠ 0)) ↔
      ∃ P : Set A, IsPrimeCone P ∧ T ⊆ P ∧ (I : Set A) ⊆ coneSupport P ∧
        Disjoint (S : Set A) (coneSupport P) := by
  constructor
  · rintro ⟨K, _, _, _, f, hfT, hfI, hfS⟩
    obtain ⟨hP, hker⟩ := nonnegativePullback_prime_and_support f
    refine ⟨nonnegativePullback f, hP, fun {_} ht => hfT _ ht, ?_, ?_⟩
    · rw [← hker]
      intro i hi
      exact hfI i hi
    · rw [← hker, Set.disjoint_left]
      intro s hs hzero
      exact hfS s hs hzero
  · rintro ⟨P, hP, hTP, hI, hS⟩
    obtain ⟨o, _, ho⟩ := primeCones_residueOrder_bijOn.surjOn hP
    let _ := o.isPrime
    let _ := o.order
    let _ := o.ordered
    let f := residueEvaluation o.ideal
    have hker : (RingHom.ker f : Set A) = coneSupport P :=
      (nonnegativePullback_prime_and_support f).2.trans (congrArg coneSupport ho)
    refine ⟨FractionRing (A ⧸ o.ideal), inferInstance, o.order, o.ordered, f, ?_, ?_, ?_⟩
    · intro t ht
      change t ∈ residuePullback o
      rw [ho]
      exact hTP ht
    · intro i hi
      change i ∈ (RingHom.ker f : Set A)
      rw [hker]
      exact hI hi
    · intro s hs hzero
      apply Set.disjoint_left.mp hS hs
      rw [← hker]
      exact hzero

end JointGeometry.GEO13

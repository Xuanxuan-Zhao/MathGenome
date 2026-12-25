import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones

/-! Cone definitions and their correspondence with Mathlib's ring orderings. -/

namespace JointGeometry.GEO13

abbrev IsPreordering := @Specs.JointGeometry.GEO13.IsPreordering
abbrev IsProperPreordering := @Specs.JointGeometry.GEO13.IsProperPreordering
abbrev coneSupport := @Specs.JointGeometry.GEO13.coneSupport
abbrev IsPrimeCone := @Specs.JointGeometry.GEO13.IsPrimeCone
abbrev sumOfSquares := @Specs.JointGeometry.GEO13.sumOfSquares
abbrev generatedPreordering := @Specs.JointGeometry.GEO13.generatedPreordering
abbrev generatedQuadraticModule := @Specs.JointGeometry.GEO13.generatedQuadraticModule
abbrev IsQuadraticModule := @Specs.JointGeometry.GEO13.IsQuadraticModule
abbrev basicClosedSet := @Specs.JointGeometry.GEO13.basicClosedSet

variable {A : Type*} [CommRing A]

/-- Bundle a proper preordering with its original carrier. -/
def IsProperPreordering.toRingPreordering {P : Set A}
    (h : IsProperPreordering P) : RingPreordering A where
  carrier := P
  zero_mem' := by simpa using h.1.1 (0 : A)
  one_mem' := by simpa using h.1.1 (1 : A)
  add_mem' ha hb := h.1.2.1 ha hb
  mul_mem' ha hb := h.1.2.2 ha hb
  mem_of_isSquare' := by
    rintro x ⟨a, rfl⟩
    simpa only [pow_two] using h.1.1 a
  neg_one_notMem' := h.2

@[simp]
theorem IsProperPreordering.coe_toRingPreordering {P : Set A}
    (h : IsProperPreordering P) : (h.toRingPreordering : Set A) = P :=
  rfl

theorem isProperPreordering_coe (T : RingPreordering A) :
    IsProperPreordering (T : Set A) :=
  ⟨⟨T.pow_two_mem, fun {_ _} ha hb => add_mem ha hb,
    fun {_ _} ha hb => mul_mem ha hb⟩, T.neg_one_notMem⟩

theorem properPreordering_iff_exists_ringPreordering (P : Set A) :
    IsProperPreordering P ↔ ∃ T : RingPreordering A, (T : Set A) = P := by
  constructor
  · intro h
    exact ⟨h.toRingPreordering, h.coe_toRingPreordering⟩
  · rintro ⟨T, rfl⟩
    exact isProperPreordering_coe T

theorem isPrimeCone_coe_iff (T : RingPreordering A) :
    IsPrimeCone (T : Set A) ↔ T.IsOrdering := by
  constructor
  · rintro ⟨_, total, I, hPrime, hSupport⟩
    let _ : HasMemOrNegMem T := ⟨total⟩
    have hEq : I = T.support := SetLike.coe_injective hSupport
    exact { toIsPrime := hEq ▸ hPrime }
  · intro h
    let _ : T.IsOrdering := h
    exact ⟨isProperPreordering_coe T, mem_or_neg_mem T, T.support, inferInstance, rfl⟩

theorem primeCone_iff_exists_ringOrdering (P : Set A) :
    IsPrimeCone P ↔ ∃ T : RingPreordering A, T.IsOrdering ∧ (T : Set A) = P := by
  constructor
  · intro h
    have hp : IsProperPreordering P := h.1
    let T := hp.toRingPreordering
    exact ⟨T, (isPrimeCone_coe_iff T).mp h, hp.coe_toRingPreordering⟩
  · rintro ⟨T, h, rfl⟩
    exact (isPrimeCone_coe_iff T).mpr h

end JointGeometry.GEO13

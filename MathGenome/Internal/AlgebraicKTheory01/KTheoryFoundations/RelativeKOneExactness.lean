import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.RelativeWhitehead
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma

/-! Exactness of the relative K₁ sequence at absolute K₁. -/

noncomputable section

universe u

namespace KTheoryFoundations.RelativeKOneExactness

open RelativeWhitehead

variable {R : Type u} [Ring R]

private theorem class_eq_one_iff {g : StableGL R} :
    KOne.of g = 1 ↔ g ∈ ElementarySubgroup R := by
  change g ∈ (Abelianization.of (G := StableGL R)).ker ↔ _
  rw [Abelianization.ker_of, elementarySubgroup_eq_commutator]

/-- The map on K₁ induced by including the congruence subgroup in the stable general
linear group. -/
def inclusion (I : TwoSidedIdeal R) : relativeKOne I →* KOne R :=
  QuotientGroup.lift ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I))
    (KOne.of.comp (congruenceSubgroup I).subtype)
    (fun _ he => class_eq_one_iff.mpr (relativeElementary_le_elementary I he))

@[simp]
theorem inclusion_mk (I : TwoSidedIdeal R) (g : congruenceSubgroup I) :
    inclusion I (QuotientGroup.mk g) = KOne.of g.val := rfl

private theorem elementary_le_map (I : TwoSidedIdeal R) :
    ElementarySubgroup I.ringCon.Quotient ≤
      (ElementarySubgroup R).map (StableGL.map I.ringCon.mk') := by
  change Subgroup.closure (Set.range (transvection (R := I.ringCon.Quotient))) ≤ _
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, ha⟩ := I.ringCon.mk'_surjective g.coeff
  let lift : ElementaryGenerator R := ⟨g.row, g.col, g.distinct, a⟩
  refine ⟨transvection lift, (elementary lift).property, ?_⟩
  rw [StableGL.map_transvection]
  change transvection ⟨g.row, g.col, g.distinct, I.ringCon.mk' a⟩ = transvection g
  rw [ha]

/-- The image of the relative K₁ map is the kernel of entrywise reduction on K₁. -/
theorem range_inclusion (I : TwoSidedIdeal R) :
    (inclusion I).range = (KOne.map I.ringCon.mk').ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change KOne.map I.ringCon.mk' (inclusion I (QuotientGroup.mk g)) = 1
    have hg : StableGL.map I.ringCon.mk' g.val = 1 := g.property
    rw [inclusion_mk, KOne.map_of, hg, map_one]
  · intro x hx
    obtain ⟨g, rfl⟩ : ∃ g : StableGL R, KOne.of g = x := QuotientGroup.mk_surjective x
    change KOne.map I.ringCon.mk' (KOne.of g) = 1 at hx
    rw [KOne.map_of, class_eq_one_iff] at hx
    obtain ⟨e, he, hred⟩ := elementary_le_map I hx
    let h : congruenceSubgroup I := ⟨g * e⁻¹, by
      change StableGL.map I.ringCon.mk' (g * e⁻¹) = 1
      rw [map_mul, map_inv, hred, mul_inv_cancel]⟩
    refine ⟨QuotientGroup.mk h, ?_⟩
    rw [inclusion_mk]
    change KOne.of (g * e⁻¹) = KOne.of g
    rw [map_mul, map_inv, class_eq_one_iff.mpr he, inv_one, mul_one]

/-- The inclusion-induced homomorphism exists and is exact with reduction at K₁(R). -/
theorem exactness {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    ∃ h : ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)).Normal,
      letI := h
      ∃ incl : relativeKOne I →* KOne R,
        (∀ g : congruenceSubgroup I, incl (QuotientGroup.mk g) = KOne.of g.val) ∧
        incl.range = (KOne.map I.ringCon.mk').ker :=
  ⟨relativeElementary_normal I, inclusion I, inclusion_mk I, range_inclusion I⟩

end KTheoryFoundations.RelativeKOneExactness

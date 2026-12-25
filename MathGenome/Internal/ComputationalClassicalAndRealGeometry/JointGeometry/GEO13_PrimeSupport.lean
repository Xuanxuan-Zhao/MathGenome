import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_01
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO13

variable {A : Type*} [CommRing A]

private theorem exists_mul_eq_one_add_of_neg_notMem {P : Set A}
    (hP : Maximal IsProperPreordering P) {a : A} (ha : -a ∉ P) :
    ∃ p ∈ P, ∃ r ∈ P, a * r = 1 + p := by
  classical
  let Q : Set A := {x | ∃ p ∈ P, ∃ r ∈ P, x = p + (-a) * r}
  have hQ : IsPreordering Q ∧ insert (-a) P ⊆ Q :=
    (adjoin_preordering_isLeast hP.prop.1 (-a)).1
  have hneg : (-1 : A) ∈ Q := by
    by_contra hproper
    have heq := hP.eq_of_superset ⟨hQ.1, hproper⟩
      (fun _ hx => hQ.2 (Set.mem_insert_of_mem (-a) hx))
    exact ha (heq ▸ hQ.2 (Set.mem_insert (-a) P))
  obtain ⟨p, hp, r, hr, heq⟩ := hneg
  exact ⟨p, hp, r, hr, by linear_combination heq⟩

/-- A maximal proper preordering has prime support and hence is a prime cone. -/
theorem maximal_properPreordering_isPrimeCone {P : Set A}
    (hP : Maximal IsProperPreordering P) : IsPrimeCone P := by
  classical
  have total := maximal_properPreordering_total hP
  let T := hP.prop.toRingPreordering
  let _ : HasMemOrNegMem T := ⟨total⟩
  let I := T.support
  have mem_I {x : A} : x ∈ I ↔ x ∈ P ∧ -x ∈ P := Iff.rfl
  have strict_product {a b : A} (ha : -a ∉ P) (hb : b ∈ P) (hnb : -b ∉ P)
      (hab : a * b ∈ I) : False := by
    obtain ⟨p, hp, r, hr, har⟩ := exists_mul_eq_one_add_of_neg_notMem hP ha
    have heq : -b = -(a * b) * r + p * b := by
      linear_combination b * har
    apply hnb
    rw [heq]
    exact hP.prop.1.2.1 (hP.prop.1.2.2 (mem_I.mp hab).2 hr) (hP.prop.1.2.2 hp hb)
  refine ⟨hP.prop, total, I, Ideal.isPrime_iff.mpr ⟨?_, ?_⟩, rfl⟩
  · exact (Ideal.ne_top_iff_one I).mpr fun h => hP.prop.2 (mem_I.mp h).2
  · intro a b hab
    by_contra! h
    have orient {x : A} (hx : x ∉ I) : -x ∉ P ∨ x ∉ P := by
      rcases total x with hpos | hneg
      · exact Or.inl fun hneg => hx (mem_I.mpr ⟨hpos, hneg⟩)
      · exact Or.inr fun hpos => hx (mem_I.mpr ⟨hpos, hneg⟩)
    have positive {x : A} (hx : -x ∉ P) : x ∈ P := (total x).resolve_right hx
    have negative {x : A} (hx : x ∉ P) : -x ∈ P := (total x).resolve_left hx
    have neg_product : -(a * b) ∈ I := I.neg_mem hab
    rcases orient h.1 with ha | ha <;> rcases orient h.2 with hb | hb
    · exact strict_product (a := a) (b := b) ha (positive hb) hb hab
    · exact strict_product (a := a) (b := -b) ha (negative hb) (by simpa using hb)
        (by simpa only [mul_neg] using neg_product)
    · exact strict_product (a := -a) (b := b) (by simpa using ha) (positive hb) hb
        (by simpa only [neg_mul] using neg_product)
    · exact strict_product (a := -a) (b := -b) (by simpa using ha) (negative hb) (by simpa using hb)
        (by simpa only [neg_mul_neg] using hab)

end JointGeometry.GEO13

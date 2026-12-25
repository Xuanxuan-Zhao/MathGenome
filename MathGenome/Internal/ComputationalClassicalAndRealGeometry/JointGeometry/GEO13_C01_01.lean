import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.LinearCombination

/-! Extending a proper preordering to a total one (GEO13-C01-01). -/

namespace JointGeometry.GEO13

section Ring

variable {A : Type*} [CommRing A]

theorem exists_maximal_properPreordering {T : Set A} (hT : IsProperPreordering T) :
    ∃ P : Set A, T ⊆ P ∧ Maximal IsProperPreordering P := by
  refine zorn_subset_nonempty {P : Set A | IsProperPreordering P} ?_ T hT
  rintro c hc hchain ⟨P, hPc⟩
  refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun Q hQc => Set.subset_sUnion_of_mem hQc⟩
  · intro a
    exact Set.mem_sUnion_of_mem ((hc hPc).1.1 a) hPc
  · rintro a b ⟨Q, hQc, ha⟩ ⟨R, hRc, hb⟩
    rcases hchain.total hQc hRc with hQR | hRQ
    · exact Set.mem_sUnion_of_mem ((hc hRc).1.2.1 (hQR ha) hb) hRc
    · exact Set.mem_sUnion_of_mem ((hc hQc).1.2.1 ha (hRQ hb)) hQc
  · rintro a b ⟨Q, hQc, ha⟩ ⟨R, hRc, hb⟩
    rcases hchain.total hQc hRc with hQR | hRQ
    · exact Set.mem_sUnion_of_mem ((hc hRc).1.2.2 (hQR ha) hb) hRc
    · exact Set.mem_sUnion_of_mem ((hc hQc).1.2.2 ha (hRQ hb)) hQc
  · rintro ⟨Q, hQc, hneg⟩
    exact (hc hQc).2 hneg

theorem maximal_properPreordering_total {P : Set A} (hP : Maximal IsProperPreordering P)
    (a : A) : a ∈ P ∨ -a ∈ P := by
  classical
  let extension (b : A) : Set A := {x | ∃ p ∈ P, ∃ q ∈ P, x = p + b * q}
  have hExtension (b : A) : IsPreordering (extension b) ∧ insert b P ⊆ extension b :=
    (adjoin_preordering_isLeast hP.prop.1 b).1
  have improper (b : A) (hb : b ∉ P) : -1 ∈ extension b := by
    by_contra hneg
    have heq := hP.eq_of_superset ⟨(hExtension b).1, hneg⟩
      (fun _ hx => (hExtension b).2 (Set.mem_insert_of_mem b hx))
    exact hb (heq ▸ (hExtension b).2 (Set.mem_insert b P))
  by_contra h
  push Not at h
  obtain ⟨p, hp, q, hq, hplus⟩ := improper a h.1
  obtain ⟨r, hr, s, hs, hminus⟩ := improper (-a) h.2
  have hq' : a * q = -(1 + p) := by linear_combination -hplus
  have hs' : a * s = 1 + r := by linear_combination hminus
  have hsum : (-1 : A) = p + r + p * r + a ^ 2 * (q * s) := calc
    _ = p + r + p * r + (-(1 + p)) * (1 + r) := by ring
    _ = _ := by
      rw [← hq', ← hs']
      ring
  have ⟨hsq, hadd, hmul⟩ := hP.prop.1
  apply hP.prop.2
  rw [hsum]
  exact hadd (hadd (hadd hp hr) (hmul hp hr)) (hmul (hsq a) (hmul hq hs))

end Ring

theorem maximal_properPreordering_fieldOrder {F : Type*} [Field F] {P : Set F}
    (hP : Maximal IsProperPreordering P) :
    ∃ order : LinearOrder F, letI : LinearOrder F := order
      IsStrictOrderedRing F ∧ ∀ x : F, 0 ≤ x ↔ x ∈ P := by
  classical
  have h₀ : (0 : F) ∈ P := by simpa using hP.prop.1.1 (0 : F)
  let order : LinearOrder F :=
    { le := fun a b => b - a ∈ P
      le_refl := fun a => by simpa only [sub_self] using h₀
      le_trans := by
        intro a b c hab hbc
        change b - a ∈ P at hab
        change c - b ∈ P at hbc
        simpa only [sub_add_sub_cancel] using hP.prop.1.2.1 hbc hab
      le_antisymm := by
        intro a b hab hba
        have hzero : b - a = 0 :=
          RingPreordering.eq_zero_of_mem_of_neg_mem (P := hP.prop.toRingPreordering) hab
            (by
              change -(b - a) ∈ P
              simpa only [neg_sub] using hba)
        exact (sub_eq_zero.mp hzero).symm
      le_total := fun a b => by
        simpa only [neg_sub] using maximal_properPreordering_total hP (b - a)
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  have hNonneg (x : F) : 0 ≤ x ↔ x ∈ P := by
    change x - 0 ∈ P ↔ x ∈ P
    rw [sub_zero]
  let _ : IsOrderedAddMonoid F :=
    { add_le_add_left := fun a b hab c => by
        change b - a ∈ P at hab
        change (b + c) - (a + c) ∈ P
        simpa using hab }
  let _ : ZeroLEOneClass F := ⟨(hNonneg 1).2 (by simpa using hP.prop.1.1 (1 : F))⟩
  let _ : IsOrderedRing F := IsOrderedRing.of_mul_nonneg fun a b ha hb =>
    (hNonneg (a * b)).2 (hP.prop.1.2.2 ((hNonneg a).1 ha) ((hNonneg b).1 hb))
  exact ⟨order, inferInstance, hNonneg⟩

end JointGeometry.GEO13

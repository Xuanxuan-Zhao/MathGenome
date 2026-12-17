import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountableFieldEmbedding
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace ArithmeticShiftLaws

open Cardinal

universe u

/-- A countable extension of a countable subfield of ℂ embeds into ℂ over that subfield. -/
theorem countableFieldEmbedding (K : Subfield ℂ) [Countable K]
    (E : Type u) [Field E] [Algebra K E] [Countable E] :
    Nonempty (E →ₐ[K] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  -- If the complex basis were countable, the field it generates and its algebraic
  -- extension ℂ would both be countable.
  have ht_large : ℵ₀ < #t := by
    refine lt_of_not_ge fun ht_small ↦ ?_
    let L := IntermediateField.adjoin K (Set.range ((↑) : t → ℂ))
    have : Algebra.IsAlgebraic L ℂ := ht.isAlgebraic_field
    have hL : #L ≤ ℵ₀ :=
      (IntermediateField.cardinalMk_adjoin_le K _).trans
        (sup_le (sup_le (mk_le_aleph0 (α := K))
          (mk_range_le.trans ht_small)) le_rfl)
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max L ℂ).trans (sup_le hL le_rfl)
    exact (not_le_of_gt (mk_complex ▸ aleph0_lt_continuum)) hC
  obtain ⟨e⟩ : Nonempty (s ↪ t) := lift_mk_le'.1 <| calc
    lift #s ≤ ℵ₀ := by simp
    _ ≤ lift #t := by simpa using ht_large.le
  let y : s → ℂ := Subtype.val ∘ e
  have hy : AlgebraicIndependent K y := ht.1.comp e e.injective
  let L := IntermediateField.adjoin K (Set.range ((↑) : s → E))
  let M := IntermediateField.adjoin K (Set.range y)
  let f : L →ₐ[K] ℂ :=
    M.val.comp (hy.aevalEquivField.toAlgHom.comp hs.1.reprField)
  have : Algebra.IsAlgebraic L E := hs.isAlgebraic_field
  obtain ⟨g, _⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E) f
  exact ⟨g⟩

end ArithmeticShiftLaws

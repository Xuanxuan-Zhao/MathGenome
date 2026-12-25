import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07_Reduced
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Normal

/-! # Normal monomials and homogeneous reduced Gröbner bases -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open Specs.JointGeometry.Groebner (standardMonomialSpanValue)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

variable (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K))

noncomputable abbrev standardMonomialSpan := @standardMonomialSpanValue

theorem mem_standardMonomialSpan_iff (f : P) :
    f ∈ standardMonomialSpan m I ↔ hasStandardSupport (initialIdeal m I) f := by
  change f ∈ Submodule.span K ((fun a : Fin n →₀ ℕ => monomial a (1 : K)) ''
    {a | monomial a (1 : K) ∉ initialIdeal m I}) ↔ _
  rw [← restrictSupport_eq_span]
  exact mem_restrictSupport_iff K

private theorem standardSupport_homogeneousComponent (f : P)
    (hf : hasStandardSupport (initialIdeal m I) f) (d : ℕ) :
    hasStandardSupport (initialIdeal m I) (homogeneousComponent d f) := by
  classical
  intro a ha
  rw [support_homogeneousComponent] at ha
  exact hf a (Finset.mem_filter.mp ha).1

private theorem eq_zero_of_mem_of_standardSupport {f : P} (hf : f ∈ I)
    (hs : hasStandardSupport (initialIdeal m I) f) : f = 0 := by
  by_contra hne
  exact hs _ (m.degree_mem_support hne) (Ideal.subset_span ⟨f, hf, hne, rfl⟩)

private theorem exists_sub_mem_and_mem_standardMonomialSpan (f : P) :
    ∃ r ∈ standardMonomialSpan m I, f - r ∈ I := by
  obtain ⟨G, hG⟩ := existsReducedGroebnerBasis m I
  obtain ⟨r, ⟨hr, hs⟩, _⟩ := existsUniqueNormalForm m I G hG.1 (Ideal.Quotient.mk I f)
  refine ⟨r, (mem_standardMonomialSpan_iff m I r).mpr ?_, Ideal.Quotient.eq.mp hr.symm⟩
  intro a ha hm
  have hEq : leadingMonomialIdeal m G = initialIdeal m I := hG.1.2
  rw [← hEq] at hm
  obtain ⟨i, hi⟩ := (monomial_mem_leadingMonomialIdeal_iff m G a).mp hm
  exact hs a ha i hi

/-- The ideal and the standard monomial span split the whole polynomial
space, with a compatible splitting in each total degree. -/
theorem standardMonomialSpanGradedComplement
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    IsCompl (I.restrictScalars K) (standardMonomialSpan m I) ∧
      ∀ d : ℕ,
        (I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K d) ⊔
          (standardMonomialSpan m I ⊓ homogeneousSubmodule (Fin n) K d) =
          homogeneousSubmodule (Fin n) K d := by
  constructor
  · constructor
    · rw [disjoint_iff_inf_le]
      intro f hf
      obtain ⟨hfI, hfV⟩ := Submodule.mem_inf.mp hf
      exact (Submodule.mem_bot K).2
        (eq_zero_of_mem_of_standardSupport m I hfI ((mem_standardMonomialSpan_iff m I f).mp hfV))
    · rw [codisjoint_iff_le_sup]
      intro f _
      obtain ⟨r, hrV, hrI⟩ := exists_sub_mem_and_mem_standardMonomialSpan m I f
      exact Submodule.mem_sup.mpr ⟨f - r, hrI, r, hrV, sub_add_cancel f r⟩
  · intro d
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro f hf
    obtain ⟨r, hrV, hrI⟩ := exists_sub_mem_and_mem_standardMonomialSpan m I f
    refine Submodule.mem_sup.mpr
      ⟨homogeneousComponent d (f - r), ⟨?_, homogeneousComponent_mem _ _⟩,
        homogeneousComponent d r, ⟨?_, homogeneousComponent_mem _ _⟩, ?_⟩
    · exact homogeneousComponent_mem_of_mem hI hrI d
    · apply (mem_standardMonomialSpan_iff m I _).mpr
      exact standardSupport_homogeneousComponent m I r
        ((mem_standardMonomialSpan_iff m I r).mp hrV) d
    · rw [← map_add, sub_add_cancel, homogeneousComponent_eq_self hf]

/-- In a reduced basis element, all terms lie in the homogeneous component
of its leader. The other components are in the ideal with standard support. -/
theorem reducedGroebnerBasisHomogeneousLifts
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (G : List P) (hG : isReducedGroebnerBasis m I G) :
    (∀ g ∈ G, g.IsHomogeneous (m.degree g).degree ∧ g.totalDegree = (m.degree g).degree) ∧
    ∀ a : Fin n →₀ ℕ, (∃ g ∈ G, m.degree g = a) ↔
      Minimal (fun b : Fin n →₀ ℕ => monomial b (1 : K) ∈ initialIdeal m I) a := by
  refine ⟨?_, reducedGroebnerBasisMinimalLeaders m I G hG⟩
  intro g hg
  obtain ⟨hgn, hgI⟩ := hG.1.1 g hg
  let d := (m.degree g).degree
  have hrI : g - homogeneousComponent d g ∈ I :=
    I.sub_mem hgI (homogeneousComponent_mem_of_mem hI hgI d)
  have hsupport : hasStandardSupport (initialIdeal m I) (g - homogeneousComponent d g) := by
    intro a ha
    rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at ha
    have had : a.degree ≠ d := by
      intro he
      simp [he] at ha
    have hal : m.degree g ≠ a := fun he => had (congrArg Finsupp.degree he.symm)
    apply hG.2.2.2 g hg a
    rw [mem_support_iff, coeff_sub, MonomialOrder.leadingTerm, coeff_monomial]
    simpa [hal] using (show g.coeff a ≠ 0 by simpa [had] using ha)
  have he := sub_eq_zero.mp (eq_zero_of_mem_of_standardSupport m I hrI hsupport)
  have hh : g.IsHomogeneous d := he ▸ homogeneousComponent_isHomogeneous d g
  exact ⟨hh, hh.totalDegree hgn⟩

end JointGeometry.Groebner

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BlockBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GroebnerDefs
import Mathlib.RingTheory.MvPolynomial.Ideal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_01

namespace JointGeometry.Groebner

open MvPolynomial VariableBlocks
open scoped MonomialOrder

universe u v w

/-- A monomial lies in the leader ideal of a list exactly when one of the
listed leaders divides it. -/
private theorem monomial_mem_leadingMonomialIdeal_iff {n : ℕ} {K : Type u} [Field K]
    (order : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))
    (a : Fin n →₀ ℕ) :
    monomial a (1 : K) ∈ leadingMonomialIdeal order G ↔
      ∃ g ∈ G, order.degree g ≤ a := by
  classical
  let degrees : Set (Fin n →₀ ℕ) := Set.range fun i : Fin G.length => order.degree (G.get i)
  have generators :
      (fun b => monomial b (1 : K)) '' degrees =
        Set.range (fun i : Fin G.length => leadingMonomial order (G.get i)) := by
    ext t
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  change monomial a (1 : K) ∈
    Ideal.span (Set.range fun i : Fin G.length => leadingMonomial order (G.get i)) ↔ _
  rw [← generators, mem_ideal_span_monomial_image]
  have support_one : (monomial a (1 : K)).support = {a} := by
    simp [support_monomial]
  rw [support_one]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨G.get i, List.mem_iff_get.mpr ⟨i, rfl⟩, h⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨_, ⟨i, rfl⟩, h⟩

/-- Elimination by a block order. The selected polynomials are identified with their
preimages in the retained ring. -/
theorem groebnerBasisContraction {m r : ℕ} {K : Type u} [Field K]
    (small : MonomialOrder.{0, v} (Fin m))
    (large : MonomialOrder.{0, w} (Fin (m + r)))
    (hrestrict : Specs.BlockBridge.IsRestriction small large)
    (hblock : ∀ (a : Fin m →₀ ℕ) (b : Fin (m + r) →₀ ℕ),
      (∃ j : Fin r, 0 < b (addedIndex m r j)) → extendExponent r a ≺[large] b)
    (I : Ideal (MvPolynomial (Fin (m + r)) K)) (G : List (MvPolynomial (Fin (m + r)) K))
    (_hfg : I.FG) (hG : isGroebnerBasis large I G) :
    ∃ H : List (MvPolynomial (Fin m) K),
      (∀ f, f ∈ H ↔ inclusion K m r f ∈ G) ∧
      isGroebnerBasis small (contraction I) H := by
  let lift := inclusion K m r
  let restrict : MvPolynomial (Fin (m + r)) K →ₐ[K] MvPolynomial (Fin m) K :=
    killCompl (Fin.castAddEmb r).injective
  have restrict_lift (f : MvPolynomial (Fin m) K) : restrict (lift f) = f :=
    killCompl_rename_app (Fin.castAddEmb r).injective f
  let H := (G.filter fun g => decide
    (∀ a ∈ g.support, ∀ j : Fin r, a (addedIndex m r j) = 0)).map restrict
  have hH (f : MvPolynomial (Fin m) K) : f ∈ H ↔ lift f ∈ G := by
    simp only [H, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨g, ⟨hg, hs⟩, rfl⟩
      obtain ⟨p, rfl⟩ := (memRangeInclusion g).mpr hs
      change lift (restrict (lift p)) ∈ G
      rwa [restrict_lift]
    · intro hf
      exact ⟨lift f, ⟨hf, (memRangeInclusion (lift f)).mp ⟨f, rfl⟩⟩, restrict_lift f⟩
  have hmembers (f : MvPolynomial (Fin m) K) (hf : f ∈ H) :
      f ≠ 0 ∧ f ∈ contraction I := by
    obtain ⟨hnz, hI⟩ := hG.1 (lift f) ((hH f).mp hf)
    exact ⟨fun hz => hnz (by simp [hz]), hI⟩
  refine ⟨H, hH, hmembers, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨hne, hI⟩ := hmembers (H.get i) (List.mem_iff_get.mpr ⟨i, rfl⟩)
    exact Ideal.subset_span ⟨H.get i, hI, hne, rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hfI, hfnz, rfl⟩
    have hfLarge : lift f ∈ I := hfI
    have hfnzLarge : lift f ≠ 0 := by
      intro hz
      apply hfnz
      exact inclusionInjective K m r (hz.trans lift.map_zero.symm)
    have hlead : leadingMonomial large (lift f) ∈ leadingMonomialIdeal large G := by
      have hEq : leadingMonomialIdeal large G = initialIdeal large I := hG.2
      rw [hEq]
      exact Ideal.subset_span ⟨lift f, hfLarge, hfnzLarge, rfl⟩
    obtain ⟨g, hg, hdiv⟩ :=
      (monomial_mem_leadingMonomialIdeal_iff large G (large.degree (lift f))).mp hlead
    rw [degreeInclusion small large hrestrict] at hdiv
    have hgAdded (j : Fin r) : large.degree g (addedIndex m r j) = 0 := by
      have hj := hdiv (addedIndex m r j)
      rw [extendExponent_added] at hj
      exact Nat.eq_zero_of_le_zero hj
    obtain ⟨p, rfl⟩ := (memRangeInclusionIffDegree large hblock g).mpr hgAdded
    rw [degreeInclusion small large hrestrict] at hdiv
    have hdivSmall : small.degree p ≤ small.degree f := by
      intro i
      simpa only [extendExponent_retained] using hdiv (retainedIndex m r i)
    exact (monomial_mem_leadingMonomialIdeal_iff small H (small.degree f)).mpr
      ⟨p, (hH p).mpr hg, hdivSmall⟩

end JointGeometry.Groebner

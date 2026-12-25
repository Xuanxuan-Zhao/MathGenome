import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComparisonPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveComparisonModel
import Mathlib.Algebra.Module.ULift
import Mathlib.RingTheory.MvPolynomial.Basic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveInitialCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveModelComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveMonomialComparison

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveActualPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveInitialCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveMonomialComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressivePageIdentification
/-! The polynomial generators from comparison with the additive Koszul pages. -/

noncomputable section

open scoped BigOperators DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveModelComparison

open JointGeometry.ComparisonPages (Comparison Pages length)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.TransgressiveBasis.Specs (Cohomology Grade Total squarefreeProduct)
open JointGeometry.TransgressiveComparisonModel.Koszul
open JointGeometry.TransgressiveInitialCoordinates.Specs
  (InitialFormula evaluate secondPageBaseEdge secondPageFiberEdge)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section GradedBases

variable {k : Type*} [Field k] {I : Type*} [DecidableEq I]
  {V W : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)] {α : I → Type*}

private theorem directSumBasis_apply (b : ∀ i, Module.Basis (α i) k (V i))
    (i : I) (a : α i) :
    DFinsupp.basis b ⟨i, a⟩ = DirectSum.lof k I V i (b i a) := by
  apply (DFinsupp.basis b).repr.injective
  simp only [Module.Basis.repr_self]
  change Finsupp.single ⟨i, a⟩ 1 =
    (sigmaFinsuppLequivDFinsupp k).symm
      (DFinsupp.mapRange.linearEquiv (fun j => (b j).repr) (DFinsupp.single i (b i a)))
  apply (sigmaFinsuppLequivDFinsupp k).injective
  simp

private theorem components_bijective_of_basis
    (b : ∀ i, Module.Basis (α i) k (V i)) {β : Type*}
    (c : Module.Basis β k (⨁ i, W i)) (e : (Σ i, α i) ≃ β) (f : ∀ i, V i →ₗ[k] W i)
    (h : ∀ i a, DirectSum.lof k I W i (f i (b i a)) = c (e ⟨i, a⟩)) :
    ∀ i, Function.Bijective (f i) := by
  let g := (DFinsupp.basis b).equiv c e
  have he : DirectSum.lmap f = g.toLinearMap := by
    apply (DFinsupp.basis b).ext
    rintro ⟨i, a⟩
    change DirectSum.lmap f ((DFinsupp.basis b) ⟨i, a⟩) =
      (DFinsupp.basis b).equiv c e ((DFinsupp.basis b) ⟨i, a⟩)
    rw [Module.Basis.equiv_apply, directSumBasis_apply, DirectSum.lmap_lof]
    exact h i a
  have hg : Function.Bijective (DirectSum.lmap f) := by
    rw [he]
    exact g.bijective
  exact fun i =>
    ⟨(DirectSum.lmap_injective (f := f)).mp hg.1 i, (DirectSum.lmap_surjective (f := f)).mp hg.2 i⟩

private theorem total_bijective_of_basis
    (b : ∀ i, Module.Basis (α i) k (V i)) {U : Type*} [AddCommGroup U] [Module k U]
    {β : Type*} (c : Module.Basis β k U) (e : (Σ i, α i) ≃ β)
    (f : U →ₗ[k] (⨁ i, W i)) (g : ∀ i, V i →ₗ[k] W i) (hg : ∀ i, Function.Bijective (g i))
    (h : ∀ i a, f (c (e ⟨i, a⟩)) = DirectSum.lof k I W i (g i (b i a))) :
    Function.Bijective f := by
  let v := (DFinsupp.basis b).equiv c e
  let w := DirectSum.congrLinearEquiv (fun i => LinearEquiv.ofBijective (g i) (hg i))
  have he : f.comp v.toLinearMap = w.toLinearMap := by
    apply (DFinsupp.basis b).ext
    rintro ⟨i, a⟩
    change f (v ((DFinsupp.basis b) ⟨i, a⟩)) = w ((DFinsupp.basis b) ⟨i, a⟩)
    rw [Module.Basis.equiv_apply, h, directSumBasis_apply]
    exact (DirectSum.lmap_lof (fun j => (LinearEquiv.ofBijective (g j) (hg j)).toLinearMap) i
      (b i a)).symm
  apply (Function.Bijective.of_comp_iff f v.bijective).mp
  change Function.Bijective (f.comp v.toLinearMap)
  rw [he]
  exact w.bijective

end GradedBases

section Axes

variable {ι : Type u} [DecidableEq ι] {X : TopCat.{u}} {d : ι → ℕ}

private def fiberBasisIndices (hpos : ∀ i, 0 < d i) :
    (Σ q : ℕ, ModelIndex d 0 0 q) ≃ Finset ι :=
  (Equiv.sigmaCongrRight fun q : ℕ =>
    (initialFiberIndices d hpos q).trans (Equiv.subtypeEquivRight fun s => by
      change (∑ i ∈ s, (d i : ℤ)) = (q : ℤ) ↔ _
      norm_cast)).trans (Equiv.sigmaFiberEquiv fun s : Finset ι => ∑ i ∈ s, d i)

private def baseBasisIndices (hpos : ∀ i, 0 < d i) :
    (Σ p : ℕ, ModelIndex d 0 p 0) ≃ (ι →₀ ℕ) :=
  (Equiv.sigmaCongrRight fun p : ℕ =>
    (initialBaseIndices d hpos p).trans (Equiv.subtypeEquivRight fun m => by
      change (∑ i ∈ m.support, ((d i : ℤ) + 1) * (m i : ℤ)) = (p : ℤ) ↔ _
      norm_cast)).trans (Equiv.sigmaFiberEquiv
        fun m : ι →₀ ℕ => ∑ i ∈ m.support, (d i + 1) * m i)

/-- The given squarefree basis identifies the comparison on the fiber column
degree by degree. -/
private theorem fiberColumn_bijective (K : ModelData d) (hpos : ∀ i, 0 < d i)
    (x : ∀ i, Cohomology X (d i)) (b : Module.Basis (Finset ι) F₂ (Total X))
    (hb : ∀ s, b s = squarefreeProduct d x s)
    (f : ∀ q : ℕ, K.pages.term 0 0 q →ₗ[F₂] Grade X q)
    (hf : ∀ q i, DirectSum.of (Grade X) q (f q (K.basis 0 0 q i)) =
      squarefreeProduct d x (initialFiberIndices d hpos q i).val) :
    ∀ q, Function.Bijective (f q) := by
  refine components_bijective_of_basis
    (V := fun q : ℕ => ↥(K.pages.term 0 0 q)) (W := Grade X)
    (fun q => K.basis 0 0 q) b (fiberBasisIndices hpos) f ?_
  intro q i
  rw [hb]
  exact hf q i

/-- The direct sum of the base-row isomorphisms is the polynomial evaluation
map, as can be checked on its monomial basis. -/
private theorem polynomialGenerators_of_baseRow (K : ModelData d) (hpos : ∀ i, 0 < d i)
    (y : ∀ i, Cohomology X (d i + 1))
    (f : ∀ p : ℕ, K.pages.term 0 p 0 →ₗ[F₂] Grade X p)
    (hb : ∀ p, Function.Bijective (f p))
    (hf : ∀ p i, DirectSum.of (Grade X) p (f p (K.basis 0 p 0 i)) =
      evaluate y (MvPolynomial.monomial (initialBaseIndices d hpos p i).val 1)) :
    ∃ e : MvPolynomial ι F₂ ≃ₐ[F₂] Total X,
      ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade X) (d i + 1) (y i) := by
  have he := total_bijective_of_basis
    (V := fun p : ℕ => ↥(K.pages.term 0 p 0)) (W := Grade X)
    (fun p => K.basis 0 p 0) (MvPolynomial.basisMonomials ι F₂) (baseBasisIndices hpos)
    (evaluate y).toLinearMap f hb (fun p i => (hf p i).symm)
  exact ⟨AlgEquiv.ofBijective (evaluate y) he, MvPolynomial.aeval_X _⟩

end Axes

private theorem bijective_of_scalar_image {V : Type u} [AddCommGroup V] [Module F₂ V]
    (e : V ≃ₗ[F₂] ULift.{u} F₂) (f : F₂ →ₗ[F₂] V) (h : f 1 ≠ 0) :
    Function.Bijective f := by
  let coord := e.trans ULift.moduleEquiv
  let g := coord.toLinearMap.comp f
  have hn : g 1 ≠ 0 := fun he => h (coord.injective (he.trans (map_zero coord).symm))
  have cases₂ : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
  have hg : g = LinearMap.id :=
    LinearMap.ext_ring ((cases₂ (g 1)).resolve_left hn)
  apply (Function.Bijective.of_comp_iff' coord.bijective f).mp
  change Function.Bijective g
  rw [hg]
  exact Function.bijective_id

/-- The stable model and target vanish away from the origin. At the origin
the comparison carries the model unit to a nonzero element of the scalar line. -/
private theorem limitIsomorphism_of_unit {ι : Type u} [DecidableEq ι] {d : ι → ℕ}
    (K : ModelData d) {G : Pages.{0,u} F₂} (f : Comparison K.pages G) (hpos : ∀ i, 0 < d i)
    (hzero : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
      ∃ s : ℕ, ∀ r : ℕ, s ≤ r → Subsingleton (G.term r p q))
    (hunit : ∃ s : ℕ, ∀ r : ℕ, s ≤ r → Nonempty (G.term r 0 0 ≃ₗ[F₂] ULift.{u} F₂))
    (hu : ∀ r, f.app r 0 0 (K.stableUnit hpos r 1) ≠ 0) :
    f.LimitIsomorphism := by
  intro p q
  by_cases h : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨s, hs⟩ := hunit
    refine ⟨s, fun r hr => ?_⟩
    obtain ⟨e⟩ := hs r hr
    let v := K.stableUnit hpos r
    exact (Function.Bijective.of_comp_iff (f.app r 0 0) v.bijective).mp
      (bijective_of_scalar_image e ((f.app r 0 0).comp v.toLinearMap) (hu r))
  · have hn : p ≠ 0 ∨ q ≠ 0 := by omega
    obtain ⟨s, hs⟩ := hzero p q hn
    refine ⟨max s ((p + 2 * q).toNat + 1), fun r hr => ?_⟩
    have ha := K.stableZero hpos r p q (by unfold length; omega) hn
    have hb := hs r (le_trans (le_max_left _ _) hr)
    exact ⟨fun _ _ _ => ha.elim _ _, fun y => ⟨0, hb.elim _ _⟩⟩

open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.TransgressiveMonomialComparison.Specs (monomialTotal)
open JointGeometry.TransgressivePageIdentification.Specs (cupUnit)

-- Identifying the two page-two folds reduces the origin's quotient and degree coordinates.
set_option maxHeartbeats 800000 in
/-- The model comparison proves that evaluation at the prescribed base classes
is an equivalence of ordinary mod-two cup algebras. -/
theorem polynomialGenerators_conditional
    (actualPages : TransgressiveActualPages.Specs.Expected.actualPages.{u})
    (initialCoordinates : TransgressiveInitialCoordinates.Specs.Expected.initialCoordinates.{u})
    (monomialComparison : TransgressiveMonomialComparison.Specs.Expected.monomialComparison.{u})
    (persistentOrigin : TransgressivePageIdentification.Specs.Expected.persistentOrigin.{u}) :
    Specs.Expected.polynomialGenerators.{u} := by
  classical
  intro B F D C P M E hQ hProducts hAlgebra hAbutment ι d x y hpos _hfinite hb hTransgression
  obtain ⟨b, hb⟩ := hb
  let K : ModelData d := model d
  obtain ⟨A⟩ := actualPages B (F := F) D C P M E hQ hProducts hAlgebra hAbutment
  obtain ⟨g, o, f, hFiberInitial, hBaseInitial, hOriginInitial, hOrigin, hMonomial, hUnit⟩ :=
    monomialComparison d K A x y hTransgression (persistentOrigin B (F := F) D C P M E hQ)
  have hInitial : InitialFormula K A x y f := by
    intro p q i
    rw [hMonomial]
    have hOriginAtZero : o (length 0) =
        E.iso 0 0 (cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B)) := hOriginInitial
    unfold monomialTotal
    rw [funext hBaseInitial, funext hFiberInitial, hOriginAtZero]
    rfl
  obtain ⟨a, b₀, _, _, hBase, hFiber, T, _, _⟩ :=
    initialCoordinates d hpos B (F := F) D C P M E K A x y f hInitial
  have hu (r : ℕ) : f.app r 0 0 (K.stableUnit hpos r 1) ≠ 0 := by
    rw [K.unit_basis]
    intro hz
    apply (hOrigin (length r) (by unfold length; omega)).1
    rw [← hUnit r, hz, map_zero]
  have hlim := limitIsomorphism_of_unit K f hpos A.adapter.stable_zero A.adapter.stable_unit hu
  let fiberEdge (q : ℕ) := (secondPageFiberEdge E A.adapter a q).symm
  have hfiber := fiberColumn_bijective K hpos x b hb
    (fun q => (fiberEdge q).toLinearMap.comp (f.app 0 0 q)) hFiber
  have hleft (q : ℤ) (hq : 0 ≤ q) : Function.Bijective (f.app 0 0 q) := by
    lift q to ℕ using hq
    exact (Function.Bijective.of_comp_iff' (fiberEdge q).bijective (f.app 0 0 q)).mp (hfiber q)
  have hrow := JointGeometry.ComparisonPages.baseRow f T hleft hlim
  let baseEdge (p : ℕ) := (secondPageBaseEdge E A.adapter b₀ p).symm
  exact polynomialGenerators_of_baseRow K hpos y
    (fun p => (baseEdge p).toLinearMap.comp (f.app 0 p 0))
    (fun p => (baseEdge p).bijective.comp (hrow p (by positivity))) hBase

end JointGeometry.TransgressiveModelComparison

universe v8_closure_b9df457ecfd88526_u0
theorem _root_.«JointGeometry».«TransgressiveModelComparison».«polynomialGenerators» : _root_.«JointGeometry».«TransgressiveModelComparison».«Specs».«Expected».«polynomialGenerators».{v8_closure_b9df457ecfd88526_u0} :=
  @_root_.«JointGeometry».«TransgressiveModelComparison».«polynomialGenerators_conditional».{v8_closure_b9df457ecfd88526_u0} (@_root_.«JointGeometry».«TransgressiveActualPages».«actualPages».{v8_closure_b9df457ecfd88526_u0}) (@_root_.«JointGeometry».«TransgressiveInitialCoordinates».«initialCoordinates».{v8_closure_b9df457ecfd88526_u0}) (@_root_.«JointGeometry».«TransgressiveMonomialComparison».«monomialComparison».{v8_closure_b9df457ecfd88526_u0}) (@_root_.«JointGeometry».«TransgressivePageIdentification».«persistentOrigin».{v8_closure_b9df457ecfd88526_u0})

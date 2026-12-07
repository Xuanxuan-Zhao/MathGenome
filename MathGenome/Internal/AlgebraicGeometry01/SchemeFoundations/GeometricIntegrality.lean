import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GeometricIntegrality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Nontrivial

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u

namespace SchemeFoundations.GeometricIntegrality

private theorem exists_specialization {K A : Type u} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    {a : A} (ha : a ≠ 0) : ∃ f : A →ₐ[K] K, f a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have : JacobsonSpace (PrimeSpectrum A) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp inferInstance
  have hn : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)).Nonempty :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, ha⟩
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints hn (PrimeSpectrum.basicOpen a).isOpen.isLocallyClosed
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hxc
  obtain ⟨e, he, _⟩ := WeakNullstellensatz.algHom_maximalSpectrum K A
  obtain ⟨f, hf⟩ := e.surjective ⟨x.asIdeal, hm⟩
  refine ⟨f, fun h => hx ?_⟩
  rw [← show (e f).asIdeal = x.asIdeal from congrArg MaximalSpectrum.asIdeal hf, he,
    RingHom.mem_ker]
  exact h

/-- Specializing both tensors at one rational point detects their product.
A basis of the second factor works for an arbitrary domain in that factor. -/
private theorem tensor_isDomain {K A B : Type u} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    [CommRing B] [Algebra K B] [IsDomain B] : IsDomain (A ⊗[K] B) := by
  classical
  let b := Module.Free.chooseBasis K B
  let ba := b.baseChange A
  have nonzeroCoeff (z : A ⊗[K] B) (hz : z ≠ 0) : ∃ i, ba.repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply ba.repr.injective
    ext i
    simpa using h i
  have : Nontrivial (A ⊗[K] B) := inferInstance
  suffices NoZeroDivisors (A ⊗[K] B) by exact NoZeroDivisors.to_isDomain _
  constructor
  intro x y hxy
  by_contra! h
  obtain ⟨i, hi⟩ := nonzeroCoeff x h.1
  obtain ⟨j, hj⟩ := nonzeroCoeff y h.2
  obtain ⟨f, hf⟩ := exists_specialization (K := K) (mul_ne_zero hi hj)
  let ev : A ⊗[K] B →ₐ[K] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId K B).comp f) (AlgHom.id K B)
      (fun _ _ => .all _ _)
  have coeff (z : A ⊗[K] B) (l : _) : b.repr (ev z) l = f (ba.repr z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul a r =>
      have hEval : ev (a ⊗ₜ[K] r) = f a • r := by
        simp only [ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply]
        exact (Algebra.smul_def (f a) r).symm
      rw [hEval, map_smul]
      simp [ba, Algebra.smul_def, mul_comm]
    | add z w hz hw => simp [hz, hw]
  have eval_ne_zero (z : A ⊗[K] B) (l : _) (hl : f (ba.repr z l) ≠ 0) :
      ev z ≠ 0 := by
    intro hz
    apply hl
    rw [← coeff, hz, map_zero, Finsupp.zero_apply]
  rw [map_mul] at hf
  exact (mul_ne_zero (eval_ne_zero x i (left_ne_zero_of_mul hf))
    (eval_ne_zero y j (right_ne_zero_of_mul hf))) (by rw [← map_mul, hxy, map_zero])


open CommRingCat in
private theorem integral_affine_baseChange {K L : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {X : Scheme.{u}} [IsAffine X] [IsIntegral X]
    (f : X ⟶ Spec (of K)) [LocallyOfFiniteType f] :
    IsIntegral (pullback f (Spec.map (ofHom (algebraMap K L)))) := by
  let g := Spec.map (ofHom (algebraMap K L))
  let j := X.isoSpec.inv
  have : IsIntegral (Spec Γ(X, ⊤)) := IsIntegral.of_isIso X.isoSpec.hom
  have hf : LocallyOfFiniteType (j ≫ f) := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  have hfin : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (hφ ▸ hf)
  algebraize [φ.hom]
  have hdom : IsDomain (Γ(X, ⊤) ⊗[K] L) := tensor_isDomain
  have hb : IsIntegral (pullback (j ≫ f) g) := by
    rw [← hφ]
    exact IsIntegral.of_isIso (pullbackSpecIso K Γ(X, ⊤) L).inv
  let e := pullbackRightPullbackFstIso f g j
  have : IsIntegral (pullback j (pullback.fst f g)) := IsIntegral.of_isIso e.inv
  exact IsIntegral.of_isIso (pullback.snd j (pullback.fst f g))

private theorem surjective_fieldMap {K L : Type u} [Field K] [Field L]
    (a : K →+* L) : Surjective (Spec.map (CommRingCat.ofHom a)) := by
  constructor
  intro x
  exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ x⟩


open CommRingCat in
private theorem integral_of_field_baseChange {K L : Type u} [Field K] [Field L]
    {X : Scheme.{u}} (f : X ⟶ Spec (of K)) (a : K →+* L)
    [IsIntegral (pullback f (Spec.map (ofHom a)))] : IsIntegral X := by
  let g := Spec.map (ofHom a)
  have : Surjective g := surjective_fieldMap a
  have : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  let p := pullback.fst f g
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨p.surjective.irreducibleSpace p.continuous, IsSchemeTheoreticallyDominant.isReduced p⟩

open CommRingCat in
private theorem integral_baseChange_over_algClosed {K L : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (of K)) [LocallyOfFiniteType f] :
    IsIntegral (pullback f (Spec.map (ofHom (algebraMap K L)))) := by
  let g := Spec.map (ofHom (algebraMap K L))
  let p := pullback.fst f g
  let cover := X.affineCover.pullback₁ p
  have chart_integral (i : X.affineCover.I₀) [Nonempty (X.affineCover.X i)] :
      IsIntegral (cover.X i) := by
    let j := X.affineCover.f i
    have : IsIntegral (X.affineCover.X i) := isIntegral_of_isOpenImmersion j
    have h : IsIntegral (pullback (j ≫ f) g) := integral_affine_baseChange (j ≫ f)
    let e : cover.X i ≅ pullback (j ≫ f) g :=
      pullbackSymmetry p j ≪≫ pullbackRightPullbackFstIso f g j
    exact IsIntegral.of_isIso e.inv
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · obtain ⟨i, x, _⟩ := X.affineCover.exists_eq (Nonempty.some (inferInstance : Nonempty X))
    have : Nonempty (X.affineCover.X i) := ⟨x⟩
    have : IsIntegral (cover.X i) := chart_integral i
    have hd : Dense (Set.range (cover.f i)) := by
      change Dense (Set.range (pullback.fst p (X.affineCover.f i)))
      rw [IsOpenImmersion.range_pullbackFst]
      exact ((X.affineCover.f i).opensRange.isOpen.dense ⟨_, x, rfl⟩).preimage p.isOpenMap
    have hirr : IsIrreducible (Set.range (cover.f i)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (cover.f i).continuous.continuousOn
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set ↥(pullback f g))
    simpa only [hd.closure_eq] using hirr.closure
  · apply (IsReduced.iff_of_openCover _ cover).mpr
    intro i
    by_cases hi : Nonempty (X.affineCover.X i)
    · let := hi
      exact @isReduced_of_isIntegral _ (chart_integral i)
    · have : ∀ x : cover.X i, _root_.IsReduced ((cover.X i).presheaf.stalk x) :=
        fun x => (hi ⟨pullback.snd p (X.affineCover.f i) x⟩).elim
      exact isReduced_of_isReduced_stalk _

open CommRingCat in
/-- An algebraic closure detects geometric integrality, including nonemptiness. -/
theorem geometricallyIntegral_iff_isIntegral_algebraicClosure :
    Specs.SchemeFoundations.GeometricIntegrality.algebraicClosureCriterion.{u} := by
  intro k _ X f _ _
  refine ⟨fun h => pullback_of_geometrically h.geometrically_isIntegral (AlgebraicClosure k) _,
    fun h => ⟨(geometrically_iff_of_commRing (P := IsIntegral)).mpr ?_⟩⟩
  intro L _ _ Y fst snd hpb
  let K := AlgebraicClosure k
  let C := AlgebraicClosure L
  let ι : K →ₐ[k] C := IsAlgClosed.lift
  let : Algebra K C := ι.toRingHom.toAlgebra
  let a := Spec.map (ofHom (algebraMap k K))
  let b := Spec.map (ofHom (algebraMap k L))
  let c := Spec.map (ofHom (algebraMap L C))
  let d := Spec.map (ofHom (algebraMap K C))
  have hcomp : d ≫ a = c ≫ b := by
    change Spec.map (ofHom ι.toRingHom) ≫ a = c ≫ b
    dsimp only [a, b, c]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact ι.commutes x
  have : IsIntegral (pullback f a) := h
  have : IsIntegral (pullback (pullback.snd f a) d) :=
    integral_baseChange_over_algClosed (pullback.snd f a)
  have hC : IsIntegral (pullback f (c ≫ b)) := by
    rw [← hcomp]
    exact IsIntegral.of_isIso (pullbackLeftPullbackSndIso f a d).hom
  have : IsIntegral (pullback (pullback.snd f b) c) :=
    IsIntegral.of_isIso (pullbackLeftPullbackSndIso f b c).inv
  have : IsIntegral (pullback f b) :=
    integral_of_field_baseChange (pullback.snd f b) (algebraMap L C)
  exact IsIntegral.of_isIso hpb.isoPullback.inv

end SchemeFoundations.GeometricIntegrality

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomAction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LeadingSq
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import Mathlib.Order.PiLex
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JointGeometry.ThomAction

open _root_.Specs.JointGeometry.GEO13 (SqPolynomial squareOnProduct exponentLexLT
  LeadingSqMonomial weight)
open JointGeometry.StableBasis.Specs (Index)

/-- The coefficient at the largest leading exponent detects a nonzero relation. -/
theorem squareOnProduct_linearIndependent (n q : ℕ) (hq : q ≤ n) :
    LinearIndependent (ZMod 2) (fun i : Index q => squareOnProduct n i.val) := by
  classical
  have hlead (i : Index q) : ∃ d, LeadingSqMonomial i.val d :=
    JointGeometry.GEO13.admissibleSquareLeadingMonomial n i.val (i.property.trans_le hq)
  choose d hd using hlead
  have hinj : Function.Injective d := by
    intro i j h
    by_contra hij
    exact (JointGeometry.GEO13.admissibleSquareLeadingMonomialsDistinct n q i.val j.val
      hq i.property j.property (d i) (d j) (hd i) (hd j)
      (fun hv => hij (Subtype.ext hv))) h
  let e (i : Index q) : Lex (Fin n → ℕ) := toLex (d i : Fin n → ℕ)
  apply linearIndependent_iff'.mpr
  intro s g hsum j hj
  by_contra hjg
  let t := s.filter (fun i => g i ≠ 0)
  have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hj, hjg⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image t e ⟨j, hjt⟩
  have hms : m ∈ s := (Finset.mem_filter.mp hm).1
  have hmg : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hcoeff := congrArg (fun p : SqPolynomial n => p.coeff (d m)) hsum
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hcoeff
  · rw [MvPolynomial.coeff_smul, (hd m).2.1, smul_eq_mul, mul_one,
      show (0 : SqPolynomial n).coeff (d m) = 0 from rfl] at hcoeff
    exact hmg hcoeff
  · intro i hi him
    rw [MvPolynomial.coeff_smul]
    by_cases hgi : g i = 0
    · rw [hgi, zero_smul]
    have hle := hmax i (Finset.mem_filter.mpr ⟨hi, hgi⟩)
    have hzero : (squareOnProduct n i.val).coeff (d m) = 0 := by
      by_contra hne
      rcases (hd i).2.2 _ hne with heq | hlt
      · exact him (hinj heq.symm)
      · exact (not_lt_of_ge hle) (show e m < e i from hlt)
    rw [hzero, smul_zero]
  · exact fun h => (h hms).elim


section Cartan

open CategoryTheory
open JointGeometry.BO.Specs (homogeneous cohomology projectiveProduct productGenerator)
open JointGeometry.Homology.Specs (HC cup)
open JointGeometry.HigherDiagonals.Specs (F₂ Operation)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Cartan.Specs (Internal regrade)
open P202Specs.CupProduct (H)
open scoped JointGeometry.BO.Specs DirectSum BigOperators
open _root_.Specs.JointGeometry.GEO13 (totalSquare square)

@[instance_reducible] private def cohomologyCommRing (X : TopCat.{0}) : CommRing (cohomology X) :=
  { (inferInstance : Ring (cohomology X)) with
    mul_comm := P202.Cohomology.RealProjectiveRing.modTwoCommutative X
      (JointGeometry.CohomologyRing.Specs.naturalRing.ring X) }

attribute [local instance] cohomologyCommRing

private abbrev absoluteOnH (A : AbsoluteFamily.{0}) (X : TopCat.{0}) (d j : ℕ) :
    H F₂ X d →ₗ[F₂] H F₂ X (d+j) := A X d j

private def homogeneousTotal (A : AbsoluteFamily.{0}) (X : TopCat.{0}) (d : ℕ) :
    H F₂ X d →+ Polynomial (cohomology X) where
  toFun x := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (homogeneous (d + j) (absoluteOnH A X d j x))
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]

private theorem homogeneousTotal_coeff {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (X : TopCat.{0}) (d j : ℕ) (x : H F₂ X d) :
    (homogeneousTotal A X d x).coeff j = homogeneous (d+j) (absoluteOnH A X d j x) := by
  change (∑ i ∈ Finset.range (d + 1),
    Polynomial.monomial i (homogeneous (d+i) (absoluteOnH A X d i x))).coeff j = _
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    have hz : absoluteOnH A X d j x = 0 :=
      LinearMap.congr_fun (laws.absolute_unstable X d j (by simpa using hj)) x
    simp only [ite_eq_left, hz, map_zero]

private theorem homogeneous_regrade {X : TopCat.{0}} {p q : ℕ}
    (h : p = q) (x : HC F₂ X p) :
    homogeneous q (regrade (fun k => ↥(HC F₂ X k)) h x) = homogeneous p x := by
  subst q
  rfl

set_option maxHeartbeats 500000 in
private def cartanTotal {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (cartan : Internal A) (X : TopCat.{0}) :
    cohomology X →+* Polynomial (cohomology X) :=
  DirectSum.toSemiring (homogeneousTotal A X)
    (by
      change (∑ j ∈ Finset.range (0 + 1), Polynomial.monomial j
        (homogeneous (0+j) (absoluteOnH A X 0 j (GradedMonoid.GOne.one : H F₂ X 0)))) = 1
      rw [Finset.sum_range_one]
      have h : absoluteOnH A X 0 0 GradedMonoid.GOne.one = (GradedMonoid.GOne.one : H F₂ X 0) := by
          change A X 0 0 (GradedMonoid.GOne.one : H F₂ X 0) = _
          rw [laws.absolute_zero]
          rfl
      rw [h, Polynomial.monomial_zero_left]
      exact (congrArg Polynomial.C (DirectSum.one_def (H F₂ X)).symm).trans Polynomial.C_1)
    (by
      intro p q x y
      apply Polynomial.ext
      intro j
      rw [homogeneousTotal_coeff laws, Polynomial.coeff_mul]
      simp_rw [homogeneousTotal_coeff laws, DirectSum.of_mul_of]
      change homogeneous (p+q+j) (absoluteOnH A X (p+q) j (cup F₂ X p q x y)) =
        ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j, homogeneous ((p+i.1)+(q+i.2))
          (cup F₂ X (p+i.1) (q+i.2) (absoluteOnH A X p i.1 x) (absoluteOnH A X q i.2 y))
      have hc := congrArg (fun a : HC F₂ X (p+q+j) => homogeneous (p+q+j) a)
        (cartan X p q j x y)
      refine hc.trans ?_
      rw [map_sum, ← Finset.sum_attach (s := Finset.HasAntidiagonal.antidiagonal j)]
      apply Finset.sum_congr rfl
      intro a _
      exact homogeneous_regrade _ _)

private theorem cartanTotal_of_coeff {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (cartan : Internal A) (X : TopCat.{0}) (d j : ℕ) (x : H F₂ X d) :
    (cartanTotal laws cartan X (homogeneous d x)).coeff j =
      homogeneous (d+j) (absoluteOnH A X d j x) := by
  unfold cartanTotal
  rw [DirectSum.toSemiring_of]
  exact homogeneousTotal_coeff laws X d j x

private theorem cartanTotal_degreeOne {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (cartan : Internal A) (X : TopCat.{0}) (x : H F₂ X 1) :
    cartanTotal laws cartan X (homogeneous 1 x) =
      Polynomial.C (homogeneous 1 x) + Polynomial.C (homogeneous 1 x ^ 2) * Polynomial.X := by
  unfold cartanTotal
  rw [DirectSum.toSemiring_of]
  change ∑ j ∈ Finset.range (1 + 1), Polynomial.monomial j
    (homogeneous (1+j) (absoluteOnH A X 1 j x)) = _
  have h₀ : absoluteOnH A X 1 0 x = x := LinearMap.congr_fun (laws.absolute_zero X 1) x
  have h₁ : absoluteOnH A X 1 1 x = cup F₂ X 1 1 x x := laws.absolute_top X 1 x
  rw [Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁, pow_two, DirectSum.of_mul_of,
    Polynomial.monomial_zero_left]
  congr 1
  rw [Polynomial.C_mul_X_eq_monomial]
  rfl

/-- Cartan, instability and the top square give exactly the marker substitution
on the actual cohomology ring in the sum-of-lines coordinates. -/
theorem cartanTotal_projectiveProduct {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (cartan : Internal A)
    {n : ℕ} {v : H F₂ JointGeometry.RPInfinite.Specs.space 1}
    (P : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n))
    (hP : ∀ i, P (MvPolynomial.X i) = homogeneous 1 (productGenerator v i))
    {d : ℕ} {x : H F₂ (projectiveProduct n) d} {p : SqPolynomial n}
    (hp : P p = homogeneous d x) (j : ℕ) :
    P (square j p) = homogeneous (d+j) (A (projectiveProduct n) d j x) := by
  have h : (cartanTotal laws cartan (projectiveProduct n)).comp P.toRingHom =
      (Polynomial.mapRingHom P.toRingHom).comp totalSquare := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rcases (show a = 0 ∨ a = 1 from by
        decide +revert) with rfl | rfl <;> simp
    · intro i
      change cartanTotal laws cartan (projectiveProduct n) (P (MvPolynomial.X i)) =
        Polynomial.mapRingHom P.toRingHom (totalSquare (MvPolynomial.X i))
      rw [hP, cartanTotal_degreeOne]
      simp [totalSquare, hP]
  have h' := congrArg (fun f : SqPolynomial n →+* Polynomial (cohomology (projectiveProduct n)) =>
    (f p).coeff j) h
  change (cartanTotal laws cartan (projectiveProduct n) (P p)).coeff j =
    ((totalSquare p).map P.toRingHom).coeff j at h'
  rw [hp, cartanTotal_of_coeff, Polynomial.coeff_map] at h'
  exact h'.symm


private def iterateAbsolute (A : AbsoluteFamily.{0}) (X : TopCat.{0})
    (n : ℕ) (x : HC F₂ X n) :
    (I : List ℕ) → HC F₂ X ((n + I.sum : ℕ) : ℤ)
  | [] => x
  | j :: I => regrade (fun k => ↥(HC F₂ X k)) (by simp; omega)
      (A X (n + I.sum) j (iterateAbsolute A X n x I))

private theorem iterateAbsolute_polynomial {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (cartan : Internal A)
    {n : ℕ} {v : H F₂ JointGeometry.RPInfinite.Specs.space 1}
    (P : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n))
    (hP : ∀ i, P (MvPolynomial.X i) = homogeneous 1 (productGenerator v i))
    {d : ℕ} {x : HC F₂ (projectiveProduct n) d} {p : SqPolynomial n}
    (hp : P p = homogeneous d x) (I : List ℕ) :
    P (I.foldr square p) = homogeneous (d + I.sum)
      (iterateAbsolute A (projectiveProduct n) d x I) := by
  induction I with
  | nil => exact hp
  | cons j I ih =>
    rw [List.foldr_cons, iterateAbsolute, homogeneous_regrade]
    exact cartanTotal_projectiveProduct laws cartan P hP ih j

end Cartan

section Detection

open scoped BigOperators
open Function

/-- A finite family of independent observations detects any element of a finite
type with the cardinality of its coefficient space. This form only uses the
additive structure on the actual maps in the observation. -/
private theorem injective_of_basis_observations {ι M V : Type*} [Fintype ι]
    [AddCommGroup M] [AddCommGroup V] [Module (ZMod 2) V]
    (e : M ≃ (ι → ZMod 2)) (observe : M →+ V) (a : ι → M)
    (ha : LinearIndependent (ZMod 2) (observe ∘ a)) :
    Injective observe := by
  classical
  let sumChoice (r : ι → ZMod 2) : M := ∑ i, if r i = 0 then 0 else a i
  have hsum (r : ι → ZMod 2) :
      observe (sumChoice r) = ∑ i, r i • observe (a i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hb : r i = 0 ∨ r i = 1 := by
      have h (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
      exact h (r i)
    rcases hb with h | h <;> simp [h]
  have hinj : Injective (observe ∘ sumChoice) := by
    intro r t h
    apply (linearIndependent_iff_injective_fintypeLinearCombination.mp ha)
    simpa only [Fintype.linearCombination_apply, Function.comp_apply, hsum] using h
  let : Fintype M := Fintype.ofEquiv _ e.symm
  have hsurj : Surjective sumChoice :=
    (Finite.injective_iff_surjective_of_equiv e.symm).mp hinj.of_comp
  intro x y h
  obtain ⟨r, rfl⟩ := hsurj x
  obtain ⟨t, rfl⟩ := hsurj y
  exact congrArg sumChoice (hinj h)

end Detection

section StableComparison

open CategoryTheory
open JointGeometry.EM.Specs
open JointGeometry.StableBasis.Specs
open JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.Squares.Specs (ReducedFamily)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Telescope.Specs (approximation)

private theorem normalized_agrees {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀) (X : BasedCW.{0}) (n : ℕ)
    (x : Cohomology (convenientSuspensionSpectrum X) (spectrum D) n) :
    c X n (shiftedClassEquiv S D _ n x) = c₀ X n x := by
  obtain ⟨e, he⟩ := D.represents n X
  obtain ⟨a, ha⟩ := e.surjective (c₀ X n x)
  obtain ⟨f⟩ := a
  have hf : c₀ X n (classOfMap D X n f) = c₀ X n x :=
    (hc₀.1 X n f).trans ((he f).symm.trans ha)
  rw [← (c₀ X n).injective hf]
  exact (hc X n f).trans (hc₀.1 X n f).symm

open JointGeometry.ThomAction.Specs (stageArrow)

private theorem cast_action {S : ShiftModel.{0}} {D : Family.{0}} {E : ConvenientSpectrum.{0}}
    {p q k : ℤ} (a : HClass S D p) (x : ShiftedClass S D E q) (h : p + q = k) :
    letI := S.shift
    cast (congrArg (ShiftedClass S D E) h) (operationAction S D a x) =
      ShiftedHom.comp x a h := by
  subst k
  rfl

/-- Precomposing by the rank-`n` inclusion commutes with the stable operation,
with degree raised by `n` on the suspension spectrum. -/
private theorem stageArrow_monomial {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {sq : ∀ j : ℕ, HClass S D j} {U : ReducedFamily.{0}}
    (actionOrdinary : ∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
        (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
        c X ((n + I.sum : ℕ) : ℤ)
          (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
            (by simp [Nat.cast_add, add_comm]))
              (operationAction S D (stableMonomial sq I) x)) =
          iterate U X.space n (c X n x) I)
    {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n : ℕ) (X : BasedCW.{0})
    (h : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (I : List ℕ) :
    letI := S.shift
    c X ((n + I.sum : ℕ) : ℤ)
      ((stageArrow S E n X h).comp
        (operationAction S D (stableMonomial sq I) (shiftedClassEquiv S D E 0 u))
        (by push_cast; omega)) =
      iterate U X.space n
        (c X n ((stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _))) I := by
  let := S.shift
  rw [← actionOrdinary, cast_action]
  apply congrArg (c X ((n + I.sum : ℕ) : ℤ))
  exact (ShiftedHom.comp_assoc _ _ _ (zero_add (n : ℤ)) rfl (by push_cast; omega)).symm


open Opposite
open JointGeometry.Homology.Specs (HC cohomologyFunctor reducedCohomologyFunctor)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily Laws)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Cartan.Specs (regrade)
open JointGeometry.ThomAction.Specs (toReduced)
open P202.AlexanderDuality (forgetAugmentation_naturality reducedCochainProjection_square)
open P202Specs.CohomologyPairs (dualComplexFunctor)

private theorem toReduced_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℤ) :
    (cohomologyFunctor F₂ k).map f.op ≫ toReduced X k =
      toReduced Y k ≫ (reducedCohomologyFunctor F₂ k).map f.op := by
  unfold toReduced
  change HomologicalComplex.homologyMap _ k ≫ HomologicalComplex.homologyMap _ k =
    HomologicalComplex.homologyMap _ k ≫ HomologicalComplex.homologyMap _ k
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  change (dualComplexFunctor F₂ F₂ (.down ℤ)).map _ ≫
      (dualComplexFunctor F₂ F₂ (.down ℤ)).map _ =
    (dualComplexFunctor F₂ F₂ (.down ℤ)).map _ ≫
      (dualComplexFunctor F₂ F₂ (.down ℤ)).map _
  let O := P202Specs.SingularChains.ordinaryFunctor F₂ F₂
  let R := P202Specs.SingularChains.reducedFunctor F₂ F₂
  change (dualComplexFunctor F₂ F₂ (.down ℤ)).map
      ((O.map f).op ≫ (P202.AlexanderDuality.forgetAugmentation F₂ X).op) =
    (dualComplexFunctor F₂ F₂ (.down ℤ)).map
      ((P202.AlexanderDuality.forgetAugmentation F₂ Y).op ≫ (R.map f).op)
  rw [← op_comp, ← op_comp, forgetAugmentation_naturality]

private theorem pointPairToReduced_eq (X : BasedSpace.{0}) (k : ℤ)
    (y : Geo0702.Cohomology.Spec.Relative F₂ (MOClasses.Specs.pointPair X) k) :
    MOClasses.Specs.pointPairToReduced X k y =
      toReduced X.space k (Geo0702.Cohomology.Spec.forgetRelative F₂ (MOClasses.Specs.pointPair X) k y) := by
  let P := MOClasses.Specs.pointPair X
  have hc := reducedCochainProjection_square F₂ P
  have h := congrArg (fun f => HomologicalComplex.homologyMap f k) hc
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  have h' := congrArg (fun f : Geo0702.Cohomology.Spec.Relative F₂ P k ⟶ reducedHC F₂ X.space k => f y) h
  refine (?_ : MOClasses.Specs.pointPairToReduced X k y = _) |>.trans h'
  change HomologicalComplex.homologyMap
    ((dualComplexFunctor F₂ F₂ (.down ℤ)).map (_ ≫ _).op) k y = _
  rw [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  have he : (P202.GoodPairQuotient.relativeComparison F₂ P).hom =
      (P202.MayerVietoris.reducedOrdinaryRelativeIso F₂ P).hom := by
    apply HomologicalComplex.Hom.ext
    funext i
    cases i with
    | ofNat n =>
      apply (cancel_mono (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).hom).mp
      refine (P202.GoodPairQuotient.relativeComparison_coordinates F₂ P n).trans ?_
      change _ = (_ ≫ (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).inv) ≫ _
      simp
    | negSucc n =>
      exact ((P202.RelativeSingularChains.ordinary_negative F₂ F₂ P _ (by omega)).1).eq_of_tgt _ _
  change (_ ≫ _ : Geo0702.Cohomology.Spec.Relative F₂ P k ⟶ reducedHC F₂ X.space k) y = _
  rw [he]

private theorem iterate_pullback_toReduced {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U)
    (comm : ∀ (X : TopCat.{0}) (d j : ℕ) (a : HC F₂ X d),
      U X d j (toReduced X d a) = toReduced X (d+j : ℕ) (A X d j a))
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (x : reducedHC F₂ Y n) (y : HC F₂ X n)
    (h : (reducedCohomologyFunctor F₂ n).map f.op x = toReduced X n y)
    (I : List ℕ) :
    (reducedCohomologyFunctor F₂ ((n+I.sum : ℕ) : ℤ)).map f.op (iterate U Y n x I) =
      toReduced X ((n+I.sum : ℕ) : ℤ) (iterateAbsolute A X n y I) := by
  induction I with
  | nil => exact h
  | cons j I ih =>
    let d := n + I.sum
    have hdeg : d + j = n + (j :: I).sum := by simp [d]; omega
    change (reducedCohomologyFunctor F₂ ((n + (j :: I).sum : ℕ) : ℤ)).map f.op
      (regrade (fun k => ↥(reducedHC F₂ Y k)) hdeg (U Y d j (iterate U Y n x I))) =
      toReduced X ((n + (j :: I).sum : ℕ) : ℤ)
        (regrade (fun k => ↥(HC F₂ X k)) hdeg (A X d j (iterateAbsolute A X n y I)))
    have hstep := (laws.reduced_natural f d j (iterate U Y n x I)).symm
    rw [ih] at hstep
    have hstep := hstep.trans (comm X d j (iterateAbsolute A X n y I))
    generalize n + (j :: I).sum = k at hdeg ⊢
    subst k
    exact hstep


open JointGeometry.Telescope.Specs (approximationMap)
open CategoryTheory.Limits

private theorem comparison_map_zero {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (X : BasedCW.{0}) (n : ℕ) :
    letI := P
    c X n 0 = 0 := by
  let := P
  let x : Cohomology (convenientSuspensionSpectrum X) (spectrum D) n := 0
  have hz := hab P X n x x
  change c₀ X n (x + x) = c₀ X n x + c₀ X n x at hz
  have hxx : x + x = x := zero_add _
  rw [hxx] at hz
  have hz₀ : c₀ X n x = 0 := by
    have hcancel := add_left_cancel (show c₀ X n x + 0 = c₀ X n x + c₀ X n x by simpa using hz)
    exact hcancel.symm
  have hx : shiftedClassEquiv S D _ n x = 0 := by
    change (0 : Cohomology (convenientSuspensionSpectrum X) (spectrum D) n) ≫ _ = _
    exact Limits.zero_comp
  simpa only [hx] using (normalized_agrees hc hc₀ X n x).trans hz₀

/-- Shifting a rank-stage restriction by its rank preserves whether it vanishes. -/
private theorem stageArrow_zero_iff {D : Family.{0}} {S : ShiftModel.{0}}
    (P : Preadditive stableCategory.{0})
    {E : ConvenientSpectrum.{0}} (n : ℕ) (X : BasedCW.{0})
    (h : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (u : Cohomology E (spectrum D) 0) :
    letI := P
    letI := S.shift
    (stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _) = 0 ↔
      MOClasses.Specs.evaluate E (spectrum D) n 0 u = 0 := by
  let := P
  let := S.shift
  let L := stableLocalization.obj (convenientSuspensionSpectrum X)
  let F := shiftFunctor (stableCategory.{0}) (n : ℤ)
  let i : L ≅ F.obj ((shiftFunctor (stableCategory.{0}) (-(n : ℤ))).obj L) :=
    (shiftFunctorZero' (stableCategory.{0}) (-(n : ℤ) + n) (by omega)).symm.app L ≪≫
      (shiftFunctorAdd (stableCategory.{0}) (-(n : ℤ)) (n : ℤ)).app L
  let j : ((shiftFunctor (stableCategory.{0}) (-(n : ℤ))).obj L) ≅
      stableLocalization.obj (approximation E n) :=
    (S.comparison (-(n : ℤ)) (convenientSuspensionSpectrum X)).symm ≪≫
      eqToIso (congrArg stableLocalization.obj h.symm)
  let l := S.comparison 0 (spectrum D)
  let m := (shiftFunctorAdd' (stableCategory.{0}) 0 (n : ℤ) n (zero_add _)).app
    (stableLocalization.obj (spectrum D))
  have hform :
      (stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _) =
        i.hom ≫ F.map (j.hom ≫ MOClasses.Specs.evaluate E (spectrum D) n 0 u ≫ l.hom) ≫ m.inv := by
    have app : shiftedClassEquiv S D E 0 u =
        (u ≫ l.hom : ShiftedClass S D E 0) := rfl
    rw [ShiftedHom.comp, app]
    dsimp [stageArrow, i, j, l, m, F, MOClasses.Specs.evaluate, Iso.app]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  rw [hform]
  constructor
  · intro hz
    have h₁ : F.map (j.hom ≫ MOClasses.Specs.evaluate E (spectrum D) n 0 u ≫ l.hom) = 0 := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
        Limits.zero_comp, Limits.comp_zero] using congrArg (fun a => i.inv ≫ a ≫ m.hom) hz
    have h₂ : j.hom ≫ MOClasses.Specs.evaluate E (spectrum D) n 0 u ≫ l.hom = 0 :=
      F.map_injective (h₁.trans (F.map_zero _ _).symm)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
        Limits.zero_comp, Limits.comp_zero] using congrArg (fun a => j.inv ≫ a ≫ l.inv) h₂
  · intro hz
    simp [hz]


open JointGeometry.MOClasses.Specs (BaseCohomology base stageCohomology)
open JointGeometry.BO.Specs (homogeneous cohomology)
open P202Specs.CupProduct (H)
open scoped JointGeometry.BO.Specs

private theorem base_degreeZero_cases (hbase : BaseCohomology) (n : ℕ)
    (x : H F₂ (base n) 0) :
    x = 0 ∨ x = JointGeometry.Flags.Specs.cohomologyUnit (base n) := by
  obtain ⟨w, P, s, p, hw, hP, hp, hs, hb⟩ := hbase
  let y := (p n 0).symm x
  have hy := MvPolynomial.weightedHomogeneousComponent_eq_self y.property
  rw [MvPolynomial.weightedHomogeneousComponent_zero (w := MOClasses.Specs.weight n)
    _ (fun i => Nat.succ_ne_zero i.val)] at hy
  have hxy : P n y.val = homogeneous 0 x :=
    (hp n 0 y).trans (congrArg (homogeneous 0) ((p n 0).apply_symm_apply x))
  have h01 (a : F₂) : a = 0 ∨ a = 1 := by decide +revert
  have hinj := DirectSum.of_injective (β := H F₂ (base n)) 0
  rw [← hy] at hxy
  rcases h01 (y.val.coeff 0) with h | h
  · left
    apply hinj
    simpa [h] using hxy.symm
  · right
    apply hinj
    change homogeneous 0 x = (1 : cohomology (base n))
    simpa [h] using hxy.symm

private theorem reduced_eqToHom_apply {X Y : TopCat.{0}} (h : X = Y) (k : ℤ)
    (x : reducedHC F₂ Y k) :
    (reducedCohomologyFunctor F₂ k).map (eqToHom h).op x =
      cast (congrArg (fun T => ↥(reducedHC F₂ T k)) h.symm) x := by
  subst Y
  rw [eqToHom_refl, op_id]
  change (reducedCohomologyFunctor F₂ k).map (𝟙 (op X)) x = x
  exact congrArg (fun f : reducedHC F₂ X k ⟶ reducedHC F₂ X k => f x)
    ((reducedCohomologyFunctor F₂ k).map_id (op X))

private theorem selectedThomClass {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (hbase : BaseCohomology) {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n : ℕ) (X : BasedCW.{0})
    (h : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (hx : X.toBasedSpace = MO.Specs.thomStage n)
    (b : Cohomology (approximation E n) (spectrum D) 0 ≃ stageCohomology n 0)
    (hb : letI := P; ∀ x y, b (x + y) = b x + b y)
    (iso : H F₂ (base n) 0 ≃ₗ[F₂] stageCohomology n 0)
    (hu : b (MOClasses.Specs.evaluate E (spectrum D) n 0 u) =
      iso (Flags.Specs.cohomologyUnit (base n)))
    (hn : b (MOClasses.Specs.evaluate E (spectrum D) n 0 u) ≠ 0) :
    letI := S.shift
    cast (congrArg (fun Z : BasedSpace.{0} => ↥(reducedHC F₂ Z.space (n : ℤ))) hx)
      (c X n ((stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _))) =
        (show reducedHC F₂ (MO.Specs.thomStage n).space n from
          (by simpa [stageCohomology] using b (MOClasses.Specs.evaluate E (spectrum D) n 0 u))) := by
  let := P
  let := S.shift
  let t := (stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _)
  have hb₀ : b 0 = 0 := by
    have ha := hb 0 0
    rw [zero_add] at ha
    exact (add_left_cancel (show b 0 + 0 = b 0 + b 0 by simpa using ha)).symm
  have ht : t ≠ 0 := by
    intro hz
    apply hn
    rw [(stageArrow_zero_iff P n X h u).mp hz, hb₀]
  have hct : c X n t ≠ 0 :=
    fun hz => ht ((c X n).injective (hz.trans (comparison_map_zero hc hc₀ P hab X n).symm))
  let r : reducedHC F₂ X.space n ≃ₗ[F₂] stageCohomology n 0 := by
    have he : reducedHC F₂ X.space n = stageCohomology n 0 := by
      change reducedHC F₂ X.space n = reducedHC F₂ (MO.Specs.thomStage n).space ((n : ℤ) + 0)
      rw [add_zero, show X.space = (MO.Specs.thomStage n).space from congrArg BasedSpace.space hx]
    exact (eqToIso he).toLinearEquiv
  have r_apply (x : reducedHC F₂ X.space n) :
      r x = cast (congrArg (fun Z : BasedSpace.{0} => ↥(reducedHC F₂ Z.space (n : ℤ))) hx) x := by
    let hspace := congrArg BasedSpace.space hx
    have aux {Y : TopCat.{0}} (hY : X.space = Y) :
        (eqToIso (congrArg (fun T => reducedHC F₂ T (n : ℤ)) hY)).toLinearEquiv x =
          cast (congrArg (fun T => ↥(reducedHC F₂ T (n : ℤ))) hY) x := by
      cases hY
      rfl
    exact aux hspace
  have hct' : r (c X n t) ≠ 0 := fun hz => hct (r.injective (hz.trans r.map_zero.symm))
  have hchoice := base_degreeZero_cases hbase n (iso.symm (r (c X n t)))
  have heq : r (c X n t) = b (MOClasses.Specs.evaluate E (spectrum D) n 0 u) := by
    rcases hchoice with hzero | hone
    · have hh := congrArg iso hzero
      rw [iso.apply_symm_apply, map_zero] at hh
      exact (hct' hh).elim
    · rw [hu, ← hone, iso.apply_symm_apply]
  rw [← r_apply]
  exact heq


open JointGeometry.BO.Specs (projectiveProduct productGenerator)
open P202Specs.CupProduct (hPullback)
open scoped BigOperators

private theorem base_unit_ne_zero (hbase : BaseCohomology) (n : ℕ) :
    Flags.Specs.cohomologyUnit (base n) ≠ 0 := by
  obtain ⟨_, P, _⟩ := hbase
  intro hz
  have h := congrArg (homogeneous 0) hz
  change (1 : cohomology (base n)) = homogeneous 0 0 at h
  rw [map_zero] at h
  exact one_ne_zero ((P n).injective (by simpa using h))

private theorem pullback_euler_reduced {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (hbase : BaseCohomology) {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n : ℕ) (X : BasedCW.{0})
    (h : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (hx : X.toBasedSpace = MO.Specs.thomStage n)
    (b : Cohomology (approximation E n) (spectrum D) 0 ≃ stageCohomology n 0)
    (hb : letI := P; ∀ x y, b (x + y) = b x + b y)
    (iso : H F₂ (base n) 0 ≃ₗ[F₂] stageCohomology n 0)
    (hu : b (MOClasses.Specs.evaluate E (spectrum D) n 0 u) =
      iso (Flags.Specs.cohomologyUnit (base n)))
    (f : projectiveProduct n ⟶ base n) (z : base n ⟶ (MO.Specs.thomStage n).space)
    (y : Geo0702.Cohomology.Spec.Relative F₂ (MOClasses.Specs.pointPair (MO.Specs.thomStage n)) n)
    (hy : MOClasses.Specs.pointPairToReduced (MO.Specs.thomStage n) n y =
      (show reducedHC F₂ (MO.Specs.thomStage n).space n from
        (by simpa [stageCohomology] using b (MOClasses.Specs.evaluate E (spectrum D) n 0 u)))) :
    letI := S.shift
    (reducedCohomologyFunctor F₂ n).map
      (f ≫ z ≫ eqToHom (congrArg BasedSpace.space hx.symm)).op
      (c X n ((stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _))) =
    toReduced (projectiveProduct n) n (hPullback F₂ f n (hPullback F₂ z n
      (Geo0702.Cohomology.Spec.forgetRelative F₂ (MOClasses.Specs.pointPair (MO.Specs.thomStage n)) n y))) := by
  let := S.shift
  have hn : b (MOClasses.Specs.evaluate E (spectrum D) n 0 u) ≠ 0 := by
    rw [hu]
    exact fun hzero => base_unit_ne_zero hbase n (iso.injective (hzero.trans iso.map_zero.symm))
  have hclass := selectedThomClass hc hc₀ P hab hbase u n X h hx b hb iso hu hn
  let F := reducedCohomologyFunctor F₂ (n : ℤ)
  let fz := f ≫ z
  let w := c X n ((stageArrow S E n X h).comp (shiftedClassEquiv S D E 0 u) (zero_add _))
  have hⱼ : F.map (eqToHom (congrArg BasedSpace.space hx.symm)).op w =
      MOClasses.Specs.pointPairToReduced (MO.Specs.thomStage n) n y := by
    rw [reduced_eqToHom_apply, hy]
    exact hclass
  change F.map (f ≫ z ≫ eqToHom (congrArg BasedSpace.space hx.symm)).op w = _
  rw [← Category.assoc, op_comp, Functor.map_comp]
  change F.map fz.op (F.map _ w) = _
  rw [hⱼ, pointPairToReduced_eq]
  let y' := Geo0702.Cohomology.Spec.forgetRelative F₂ (MOClasses.Specs.pointPair (MO.Specs.thomStage n)) n y
  have hnat := congrArg
    (fun k : HC F₂ (MO.Specs.thomStage n).space n ⟶ reducedHC F₂ (projectiveProduct n) n => k y')
    (toReduced_natural fz n)
  refine hnat.symm.trans ?_
  apply congrArg (fun t : HC F₂ (projectiveProduct n) n => toReduced (projectiveProduct n) n t)
  change ((cohomologyFunctor F₂ n).map fz.op) y' = _
  have hh := (cohomologyFunctor F₂ (n : ℤ)).map_comp z.op f.op
  exact congrArg (fun g : HC F₂ (MO.Specs.thomStage n).space n ⟶ HC F₂ (projectiveProduct n) n => g y') hh


open JointGeometry.Cartan.Specs (Internal)
open _root_.Specs.JointGeometry.GEO13 (AdmissibleSequence)

private theorem stageFormula {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {sq : ∀ j : ℕ, HClass S D j}
    {T : ∀ i, Operation.{0} i} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (laws : Laws T A R U) (cartan : Internal A)
    (comm : ∀ (X : TopCat.{0}) (d j : ℕ) (a : HC F₂ X d),
      U X d j (toReduced X d a) = toReduced X (d+j : ℕ) (A X d j a))
    (actionOrdinary : ∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
      (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
      c X ((n + I.sum : ℕ) : ℤ)
        (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
          (by simp [Nat.cast_add, add_comm]))
            (operationAction S D (stableMonomial sq I) x)) =
        iterate U X.space n (c X n x) I)
    {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n : ℕ) (X : BasedCW.{0})
    (ha : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (f : projectiveProduct n ⟶ X.space) (y : HC F₂ (projectiveProduct n) n)
    {v : H F₂ JointGeometry.RPInfinite.Specs.space 1}
    (P : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n))
    (hP : ∀ i, P (MvPolynomial.X i) = homogeneous 1 (productGenerator v i))
    (hy : homogeneous n y = P (∏ x : Fin n, MvPolynomial.X x))
    (initial : letI := S.shift;
      (reducedCohomologyFunctor F₂ n).map f.op
        (c X n ((stageArrow S E n X ha).comp (shiftedClassEquiv S D E 0 u) (zero_add _))) =
        toReduced (projectiveProduct n) n y)
    (i : AdmissibleSequence) :
    let k := n + weight i
    letI := S.shift
    let a := operationAction S D (stableMonomial sq i.val) (shiftedClassEquiv S D E 0 u)
    ∃ y' : HC F₂ (projectiveProduct n) k,
      homogeneous k y' = P (squareOnProduct n i) ∧
      toReduced (projectiveProduct n) k y' =
        (reducedCohomologyFunctor F₂ k).map f.op
          (c X k ((stageArrow S E n X ha).comp a (by
            change ((i.val.sum : ℕ) : ℤ) + 0 + n = (k : ℤ)
            simp [k, weight, add_comm]))) := by
  let := S.shift
  refine ⟨iterateAbsolute A (projectiveProduct n) n y i.val, ?_, ?_⟩
  · exact (iterateAbsolute_polynomial laws cartan P hP hy.symm i.val).symm
  · refine (iterate_pullback_toReduced laws comm f n _ y initial i.val).symm.trans ?_
    exact congrArg (fun t : reducedHC F₂ X.space ((n+i.val.sum : ℕ) : ℤ) =>
      (reducedCohomologyFunctor F₂ ((n+i.val.sum : ℕ) : ℤ)).map f.op t)
      (stageArrow_monomial actionOrdinary u n X ha i.val).symm

private theorem normalized_map_add {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (X : BasedCW.{0}) (k : ℕ) :
    letI := P
    ∀ a b : ShiftedClass S D (convenientSuspensionSpectrum X) k,
      c X k (a + b) = c X k a + c X k b := by
  let := P
  intro a b
  let e := shiftedClassEquiv S D (convenientSuspensionSpectrum X) k
  let x : Cohomology (convenientSuspensionSpectrum X) (spectrum D) k := e.symm a
  let y : Cohomology (convenientSuspensionSpectrum X) (spectrum D) k := e.symm b
  have hadd : e (x + y) = e x + e y := Preadditive.add_comp _ _ _ x y _
  have h₁ := normalized_agrees hc hc₀ X k (x + y)
  have h₂ := normalized_agrees hc hc₀ X k x
  have h₃ := normalized_agrees hc hc₀ X k y
  change c X k (e (x + y)) = _ at h₁
  change c X k (e x) = _ at h₂
  change c X k (e y) = _ at h₃
  rw [hadd, e.apply_symm_apply a, e.apply_symm_apply b] at h₁
  rw [e.apply_symm_apply a] at h₂
  rw [e.apply_symm_apply b] at h₃
  exact h₁.trans ((hab P X k x y).trans (congrArg₂ (· + ·) h₂.symm h₃.symm))

private def observeAction {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (hadd : letI := P; letI := S.shift; ∀ j : ℤ, (shiftFunctor (stableCategory.{0}) j).Additive)
    {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n q : ℕ) (hn : 0 < n) (X : BasedCW.{0})
    (ha : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (f : projectiveProduct n ⟶ X.space)
    (Q : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n)) :
    letI := P; HClass S D q →+ SqPolynomial n := by
  letI := P
  letI := S.shift
  letI (j : ℤ) := hadd j
  let k := n + q
  let j := stageArrow S E n X ha
  let t := shiftedClassEquiv S D E 0 u
  let e := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ (projectiveProduct n) k (by omega)
  let g : HClass S D q →+ reducedHC F₂ X.space k :=
    { toFun := fun a => c X k (j.comp (operationAction S D a t) (by omega))
      map_zero' := by
        simp only [operationAction, ShiftedHom.comp_zero]
        exact comparison_map_zero hc hc₀ P hab X k
      map_add' := by
        intro a b
        simp only [operationAction, ShiftedHom.comp_add]
        exact normalized_map_add hc hc₀ P hab X k _ _ }
  exact Q.symm.toLinearMap.toAddMonoidHom.comp
    ((homogeneous k).comp (e.inv.hom.toAddMonoidHom.comp
      ((((reducedCohomologyFunctor F₂ k).map f.op).hom).toAddMonoidHom.comp g)))

private theorem observeAction_eq {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (hadd : letI := P; letI := S.shift; ∀ j : ℤ, (shiftFunctor (stableCategory.{0}) j).Additive)
    {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n q : ℕ) (hn : 0 < n) (X : BasedCW.{0})
    (ha : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (f : projectiveProduct n ⟶ X.space)
    (Q : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n))
    (a : HClass S D q) (p : SqPolynomial n)
    (y : HC F₂ (projectiveProduct n) (n+q : ℕ))
    (hy : homogeneous (n+q) y = Q p)
    (h : letI := S.shift;
      toReduced (projectiveProduct n) (n+q : ℕ) y =
        (reducedCohomologyFunctor F₂ (n+q : ℕ)).map f.op
          (c X (n+q : ℕ) ((stageArrow S E n X ha).comp
            (operationAction S D a (shiftedClassEquiv S D E 0 u)) (by push_cast; omega)))) :
    letI := P
    observeAction hc hc₀ P hab hadd u n q hn X ha f Q a = p := by
  let := S.shift
  let e := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ (projectiveProduct n)
    (n+q) (by omega)
  unfold observeAction
  dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AlgEquiv.toLinearMap_apply]
  change Q.symm (homogeneous (n+q) (e.inv
    ((reducedCohomologyFunctor F₂ (n+q : ℕ)).map f.op
      (c X (n+q : ℕ) ((stageArrow S E n X ha).comp
         (operationAction S D a (shiftedClassEquiv S D E 0 u)) (by omega)))))) = p
  rw [← h]
  have he : e.inv (toReduced (projectiveProduct n) (n+q : ℕ) y) = y :=
    e.toLinearEquiv.symm_apply_apply y
  rw [he, hy, AlgEquiv.symm_apply_apply]


private theorem observe_basis {D : Family.{0}} {S : ShiftModel.{0}}
    {c : ShiftedComparison S D} {c₀ : Comparison D}
    {sq : ∀ j : ℕ, HClass S D j}
    (hc : Normalized c) (hc₀ : IsOrdinaryComparison D c₀)
    (P : Preadditive stableCategory.{0}) (hab : IsAdditiveComparison D c₀)
    (hadd : letI := P; letI := S.shift; ∀ j : ℤ, (shiftFunctor (stableCategory.{0}) j).Additive)
    {E : ConvenientSpectrum.{0}} (u : Cohomology E (spectrum D) 0)
    (n q : ℕ) (hn : 0 < n) (X : BasedCW.{0})
    (ha : approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X))
    (f : projectiveProduct n ⟶ X.space)
    (Q : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n))
    (i : AdmissibleSequence) (hi : weight i = q)
    (hpoly : let k := n + weight i
      letI := S.shift
      let a := operationAction S D (stableMonomial sq i.val) (shiftedClassEquiv S D E 0 u)
      ∃ y : HC F₂ (projectiveProduct n) k,
        homogeneous k y = Q (squareOnProduct n i) ∧
        toReduced (projectiveProduct n) k y =
          (reducedCohomologyFunctor F₂ k).map f.op
            (c X k ((stageArrow S E n X ha).comp a (by
              change ((i.val.sum : ℕ) : ℤ) + 0 + n = (k : ℤ)
              simp [k, weight, add_comm])))) :
    letI := P
    observeAction hc hc₀ P hab hadd u n q hn X ha f Q
      (cast (congrArg (HClass S D) (congrArg Nat.cast hi)) (stableMonomial sq i.val)) =
      squareOnProduct n i := by
  subst q
  obtain ⟨y, hy, h⟩ := hpoly
  exact observeAction_eq hc hc₀ P hab hadd u n (weight i) hn X ha f Q _ _ y hy h

open JointGeometry.BO.Specs (projectiveProductPresentationType IsFlagProjection)
open JointGeometry.GEO13.Specs.Expected (stableOperationDegreeSeries)
open JointGeometry.MOClasses.Specs (StableClasses stableThomSpectrum)
open JointGeometry.ThomAction.Specs (thomActionInjective)
open JointGeometry.HigherDiagonals.Specs (Coherent IsAlexanderWhitney)
open JointGeometry.UniversalClassifying (OrderedFlags)
open JointGeometry.UniversalBundle (BO)

private theorem thomAction_of
    (cartan : JointGeometry.Cartan.Specs.Expected.internalCartan.{0})
    (comm : ∀ {T : ∀ i, Operation.{0} i} {A : AbsoluteFamily.{0}}
      {R : RelativeFamily.{0}} {U : ReducedFamily.{0}},
      Laws T A R U → ∀ (X : TopCat.{0}) (d j : ℕ) (a : HC F₂ X d),
        U X d j (toReduced X d a) = toReduced X (d+j : ℕ) (A X d j a))
    (presentation : projectiveProductPresentationType)
    (additiveShift : ∀ (S : ShiftModel.{0}) (P : Preadditive stableCategory.{0}),
      letI := P; letI := S.shift; ∀ j : ℤ, (shiftFunctor (stableCategory.{0}) j).Additive)
    (degreeSeries : stableOperationDegreeSeries) (hbase : BaseCohomology)
    (stable : StableClasses) : thomActionInjective := by
  intro T A R U hT hAW laws
  obtain ⟨D, S₀, c₀, maps, hConvenient, P, V₀, b, iso, z, s, htail, u, v,
    hline, hOrd, hAdd, hStage, hIso, hb, hneg, hstep, hstab, hneg', hMOseries,
    hu, hv, heuler⟩ := stable
  obtain ⟨S, c, G, V, sq, basis, hc, hbilinear, hassoc, hunit, hact,
    hnegative, hbasis, hunitbasis, hfin, hseries⟩ := degreeSeries D T A R U hT hAW laws
  let E := stableThomSpectrum maps hConvenient
  let hshift := additiveShift S P
  obtain ⟨X, hx, ha, hstageEq⟩ := hStage
  have hstage (n : ℕ) :
      ∃ (f : projectiveProduct n ⟶ base n)
        (p : C(OrderedFlags n, BO n))
        (e : RPInfinite.Specs.Projective ≃ₜ BO 1)
        (l : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → RPInfinite.Specs.Projective))
        (Q : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n)),
        IsFlagProjection p ∧ (∀ L i, l.toFun L i = e.symm (L.val i)) ∧
        f = TopCat.ofHom (p.comp l.invFun) ∧
        (∀ i, Q (MvPolynomial.X i) = homogeneous 1 (productGenerator v i)) ∧
        ∀ i : AdmissibleSequence,
          let k := n + weight i
          letI := S.shift
          let a := operationAction S D (stableMonomial sq i.val) (shiftedClassEquiv S D E 0 u)
          ∃ y : HC F₂ (projectiveProduct n) k,
            homogeneous k y = Q (squareOnProduct n i) ∧
            toReduced (projectiveProduct n) k y =
              (reducedCohomologyFunctor F₂ k).map
                (f ≫ z n ≫ eqToHom (congrArg BasedSpace.space (hx n).symm)).op
                (c (X n) k ((stageArrow S E n (X n) (ha n)).comp a (by
                  change ((i.val.sum : ℕ) : ℤ) + 0 + n = (k : ℤ)
                  simp [k, weight, add_comm]))) := by
    obtain ⟨f, p, e, l, hp, hl, hf, y, hy, h_euler⟩ := heuler n
    obtain ⟨Q, hQ⟩ := presentation v hv n
    refine ⟨f, p, e, l, Q, hp, hl, hf, hQ, ?_⟩
    let f' := f ≫ z n ≫ eqToHom (congrArg BasedSpace.space (hx n).symm)
    let y' := hPullback F₂ f n (hPullback F₂ (z n) n
      (Geo0702.Cohomology.Spec.forgetRelative F₂ (MOClasses.Specs.pointPair (MO.Specs.thomStage n)) n y))
    have h_y' : homogeneous n y' = Q (∏ i : Fin n, MvPolynomial.X i) := by
      let := cohomologyCommRing (projectiveProduct n)
      refine h_euler.trans ((List.prod_ofFn (f := fun i : Fin n =>
        homogeneous 1 (productGenerator v i))).trans ?_)
      rw [map_prod]
      exact Finset.prod_congr rfl (fun i _ => (hQ i).symm)
    have hinit := pullback_euler_reduced hc hOrd P hAdd hbase u n (X n) (ha n) (hx n)
      (b n 0) (hb n 0) (iso n 0) (hu n) f (z n) y hy
    exact stageFormula laws (cartan T A R U hT hAW laws) (comm laws) hact u n (X n)
      (ha n) f' y' Q hQ h_y' hinit
  refine ⟨D, S, S₀, c, c₀, sq, maps, hConvenient, u, b, iso, z, v, hline, hc, hact, ?_,
    fun n => ⟨(hIso n).1, (hIso n).2.1⟩, hu, hv, ?_, ?_⟩
  · exact ⟨X, hx, ha, hstageEq⟩
  · intro q
    by_cases hn : q < 0
    · exact fun a b _ => (hnegative q hn).elim a b
    let j := q.toNat
    have hj : (j : ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hj]
    let n := j + 1
    have hn' : 0 < n := by omega
    have hq' : j ≤ n := by omega
    obtain ⟨f, p, e, l, Q, hp, hl, hf, hQ, hpoly⟩ := hstage n
    let f' := f ≫ z n ≫ eqToHom (congrArg BasedSpace.space (hx n).symm)
    have hindex : Finite (Index j) := by
      let := G (spectrum D) j
      let := V (spectrum D) j
      let := hfin j
      exact Module.Finite.finite_basis (basis j)
    let : Fintype (Index j) := Fintype.ofFinite _
    have e_basis : HClass S D j ≃ (Index j → F₂) := by
      let := G (spectrum D) j
      let := V (spectrum D) j
      exact (basis j).equivFun.toEquiv
    let := P
    let := S.shift
    let obs := observeAction hc hOrd P hAdd hshift u n j hn' (X n) (ha n) f' Q
    let a (i : Index j) : HClass S D j :=
      cast (congrArg (HClass S D) (congrArg Nat.cast i.property)) (stableMonomial sq i.val.val)
    have hob (i : Index j) : obs (a i) = squareOnProduct n i.val :=
      observe_basis hc hOrd P hAdd hshift u n j hn' (X n) (ha n) f' Q
        i.val i.property (hpoly i.val)
    have hlin : LinearIndependent F₂ (obs ∘ a) := by
      convert squareOnProduct_linearIndependent n j hq' using 1
      exact funext hob
    have hinj : Function.Injective obs :=
      @injective_of_basis_observations (Index j) (HClass S D j) (SqPolynomial n)
        inferInstance (P.homGroup _ _) inferInstance inferInstance e_basis obs a hlin
    intro a₁ a₂ h
    apply hinj
    let k := n + j
    let eRed := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ (projectiveProduct n) k (by omega)
    exact congrArg (fun x : ShiftedClass S D E ((j : ℤ) + 0) =>
      Q.symm (homogeneous k (eRed.inv ((reducedCohomologyFunctor F₂ k).map f'.op
        (c (X n) k ((stageArrow S E n (X n) (ha n)).comp x (by omega))))))) h
  · intro n
    obtain ⟨f, p, e, l, Q, hp, hl, hf, hQ, hpoly⟩ := hstage n
    exact ⟨X n, hx n, ha n, f, p, e, l, Q, hp, hl, hf, hQ, fun i _ => hpoly i⟩

open private absComparison_square from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan

/-- The stable Thom action, conditional on the frozen basis and Thom cohomology
theorems. All other comparisons use their supplied implementations. -/
theorem thomActionInjective_conditional
    (degreeSeries : stableOperationDegreeSeries) (hbase : BaseCohomology)
    (stable : StableClasses) : thomActionInjective := by
  refine thomAction_of Cartan.internalCartan
    (fun laws X d j a => absComparison_square laws X d j a)
    JointGeometry.BO.projectiveProductPresentation ?_ degreeSeries hbase stable
  intro S P
  let := P
  let := S.shift
  let : HasFiniteBiproducts (stableCategory.{0}) :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts inferInstance
  intro j
  exact Functor.additive_of_preserves_binary_products (shiftFunctor (stableCategory.{0}) j)

end StableComparison

end JointGeometry.ThomAction

theorem _root_.«JointGeometry».«ThomAction».«thomActionInjective» : _root_.«JointGeometry».«ThomAction».«Specs».«thomActionInjective» :=
  @_root_.«JointGeometry».«ThomAction».«thomActionInjective_conditional» (@_root_.«JointGeometry».«GEO13».«stableOperationDegreeSeries») (@_root_.«JointGeometry».«MOClasses».«baseCohomology») (@_root_.«JointGeometry».«MOClasses».«stableClasses»)

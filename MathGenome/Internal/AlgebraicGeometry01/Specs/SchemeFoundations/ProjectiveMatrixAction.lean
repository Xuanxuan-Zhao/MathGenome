import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u v w

namespace Specs.SchemeFoundations.ProjectiveMatrixAction

noncomputable section

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts projectiveSpace)

section Polynomial

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

open MvPolynomial Graded HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The contravariant polynomial substitution for a matrix acting on column
vectors of homogeneous coordinates. -/
def matrixSubstitution (M : Matrix I I R) : MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  MvPolynomial.aeval (fun i ↦ ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j)

theorem matrixSubstitution_one :
    matrixSubstitution (1 : Matrix I I R) = AlgHom.id R (MvPolynomial I R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [matrixSubstitution, Matrix.one_apply, apply_ite]

omit [DecidableEq I] in
theorem matrixSubstitution_mul (A B : Matrix I I R) :
    matrixSubstitution (A * B) = (matrixSubstitution B).comp (matrixSubstitution A) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [matrixSubstitution, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, MvPolynomial.algebraMap_eq]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [DecidableEq I] in
theorem matrixSubstitution_map {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix I I R) (P : MvPolynomial I R) :
    MvPolynomial.map f (matrixSubstitution M P) =
      matrixSubstitution (M.map f) (MvPolynomial.map f P) := by
  have h : (MvPolynomial.map f).comp (matrixSubstitution M).toRingHom =
      (matrixSubstitution (M.map f)).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [matrixSubstitution]
    · intro i
      simp [matrixSubstitution]
  exact DFunLike.congr_fun h P

omit [DecidableEq I] in
theorem matrixSubstitution_homogeneous (M : Matrix I I R)
    {n : ℕ} {P : MvPolynomial I R} (h : P.IsHomogeneous n) :
    (matrixSubstitution M P).IsHomogeneous n := by
  have hM (i : I) :
      (∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j).IsHomogeneous 1 := by
    apply Submodule.sum_mem (MvPolynomial.homogeneousSubmodule I R 1)
    intro j _
    exact MvPolynomial.isHomogeneous_C_mul_X (M i j) j
  simpa only [one_mul, matrixSubstitution] using h.aeval _ hM

abbrev PolynomialGrading := MvPolynomial.homogeneousSubmodule I R

omit [Fintype I] [DecidableEq I] in
def matrixGradedSubstitution (M : Matrix I I R) :
    PolynomialGrading (I := I) (R := R) →+*ᵍ PolynomialGrading (I := I) (R := R) :=
  ⟨(matrixSubstitution M).toRingHom, fun h ↦ matrixSubstitution_homogeneous M h⟩

private lemma matrixGradedSubstitution_cancel (A B : Matrix I I R) (h : A * B = 1) :
    (matrixGradedSubstitution B).comp (matrixGradedSubstitution A) =
      GradedRingHom.id _ := by
  have hc : (matrixSubstitution B).comp (matrixSubstitution A) = AlgHom.id R _ := by
    rw [← matrixSubstitution_mul, h, matrixSubstitution_one]
  apply GradedRingHom.ext
  intro p
  exact DFunLike.congr_fun hc p

private lemma matrixGradedSubstitution_irrelevant (g : Matrix.GeneralLinearGroup I R) :
    (irrelevant (PolynomialGrading (I := I) (R := R))) ≤
      (irrelevant (PolynomialGrading (I := I) (R := R))).map (matrixGradedSubstitution g.val) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd P hP
  let B := matrixGradedSubstitution g⁻¹.val
  let A := matrixGradedSubstitution g.val
  have hBP : B P ∈ (irrelevant (PolynomialGrading (I := I) (R := R))) :=
    mem_irrelevant_of_mem _ hd (B.map_mem hP)
  have h := Ideal.mem_map_of_mem A.toRingHom hBP
  have hc : A.comp B = GradedRingHom.id _ := matrixGradedSubstitution_cancel _ _ g.inv_val
  have he : A (B P) = P := DFunLike.congr_fun hc P
  change P ∈ ((irrelevant (PolynomialGrading (I := I) (R := R))).map A).toIdeal
  rw [← he]
  exact h

omit [Fintype I] [DecidableEq I] in
private lemma projMap_of_identity (f : PolynomialGrading (I := I) (R := R) →+*ᵍ
    PolynomialGrading (I := I) (R := R))
    (hf : (irrelevant (PolynomialGrading (I := I) (R := R))) ≤
      (irrelevant (PolynomialGrading (I := I) (R := R))).map f)
    (h : f = GradedRingHom.id _) :
    Proj.map f hf = 𝟙 _ := by
  subst f
  exact Proj.map_id

/-- The automorphism on polynomial Proj given by homogeneous linear substitution. -/
def polynomialProjTranslation (g : Matrix.GeneralLinearGroup I R) :
    Proj (PolynomialGrading (I := I) (R := R)) ≅
      Proj (PolynomialGrading (I := I) (R := R)) where
  hom := Proj.map (matrixGradedSubstitution g.val) (matrixGradedSubstitution_irrelevant g)
  inv := Proj.map (matrixGradedSubstitution g⁻¹.val) (matrixGradedSubstitution_irrelevant g⁻¹)
  hom_inv_id := by
    rw [← Proj.map_comp]
    apply projMap_of_identity
    exact matrixGradedSubstitution_cancel _ _ g.inv_val
  inv_hom_id := by
    rw [← Proj.map_comp]
    apply projMap_of_identity
    exact matrixGradedSubstitution_cancel _ _ g.val_inv

omit [DecidableEq I] in
def MatrixSubstitutionType :=
  Matrix I I R → MvPolynomial I R →ₐ[R] MvPolynomial I R

def PolynomialProjTranslationType :=
  Matrix.GeneralLinearGroup I R →
    (Proj (PolynomialGrading (I := I) (R := R)) ≅
      Proj (PolynomialGrading (I := I) (R := R)))

def MatrixSubstitutionOneType : Prop :=
  matrixSubstitution (1 : Matrix I I R) = AlgHom.id R (MvPolynomial I R)

omit [DecidableEq I] in
def MatrixSubstitutionMulType : Prop :=
  ∀ A B : Matrix I I R,
    matrixSubstitution (A * B) = (matrixSubstitution B).comp (matrixSubstitution A)

omit [DecidableEq I] in
def MatrixSubstitutionMapType : Prop :=
  ∀ {S : Type w} [CommRing S] (f : R →+* S) (M : Matrix I I R) (P : MvPolynomial I R),
    MvPolynomial.map f (matrixSubstitution M P) =
      matrixSubstitution (M.map f) (MvPolynomial.map f P)

omit [DecidableEq I] in
def MatrixSubstitutionHomogeneousType : Prop :=
  ∀ (M : Matrix I I R) {n : ℕ} {P : MvPolynomial I R}, P.IsHomogeneous n →
    (matrixSubstitution M P).IsHomogeneous n

def PolynomialProjTranslationOneType : Prop :=
  (polynomialProjTranslation (1 : Matrix.GeneralLinearGroup I R)).hom = 𝟙 _

def PolynomialProjTranslationMulType : Prop :=
  ∀ g h : Matrix.GeneralLinearGroup I R,
    (polynomialProjTranslation (g * h)).hom =
      (polynomialProjTranslation h).hom ≫ (polynomialProjTranslation g).hom

def MatrixSubstitutionStatement :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I], MatrixSubstitutionType (I := I) (R := R)

def PolynomialProjTranslationStatement :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I] [DecidableEq I],
    PolynomialProjTranslationType (I := I) (R := R)

def MatrixSubstitutionOneStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I] [DecidableEq I],
    MatrixSubstitutionOneType (I := I) (R := R)

def MatrixSubstitutionMulStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I], MatrixSubstitutionMulType (I := I) (R := R)

def MatrixSubstitutionMapStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I]
    {S : Type w} [CommRing S] (f : R →+* S) (M : Matrix I I R) (P : MvPolynomial I R),
    MvPolynomial.map f (matrixSubstitution M P) =
      matrixSubstitution (M.map f) (MvPolynomial.map f P)

def MatrixSubstitutionHomogeneousStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I],
    MatrixSubstitutionHomogeneousType (I := I) (R := R)

def PolynomialProjTranslationOneStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I] [DecidableEq I],
    PolynomialProjTranslationOneType (I := I) (R := R)

def PolynomialProjTranslationMulStatement : Prop :=
  ∀ {R : Type u} {I : Type v} [CommRing R] [Fintype I] [DecidableEq I],
    PolynomialProjTranslationMulType (I := I) (R := R)

end Polynomial

section Coefficients

open MvPolynomial Graded HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type v} {R S : Type (max v w)} [CommRing R] [CommRing S]

/-- The graded polynomial homomorphism induced by changing coefficients. -/
def polynomialCoefficientMap (e : R →+* S) :
    PolynomialGrading (I := I) (R := R) →+*ᵍ PolynomialGrading (I := I) (R := S) where
  __ := MvPolynomial.map e
  map_mem := fun h ↦ MvPolynomial.IsHomogeneous.map h e

private lemma polynomialCoefficientMap_irrelevant (e : R →+* S) :
    irrelevant (PolynomialGrading (I := I) (R := S)) ≤
      (irrelevant (PolynomialGrading (I := I) (R := R))).map
        (polynomialCoefficientMap e) := by
  apply (toIdeal_irrelevant_le _).mpr
  intro d hd x hx
  let J := (irrelevant (PolynomialGrading (I := I) (R := R))).map
    (polynomialCoefficientMap e)
  have hvars : MvPolynomial.idealOfVars I S ≤ J.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hXi : (MvPolynomial.X i : MvPolynomial I R) ∈
        irrelevant (PolynomialGrading (I := I) (R := R)) :=
      mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X R i)
    have hh := Ideal.mem_map_of_mem (polynomialCoefficientMap e).toRingHom hXi
    change MvPolynomial.map e (MvPolynomial.X i) ∈ J.toIdeal at hh
    rwa [MvPolynomial.map_X] at hh
  apply hvars
  rw [← pow_one (MvPolynomial.idealOfVars I S), MvPolynomial.mem_pow_idealOfVars_iff]
  intro m hm
  rw [Finsupp.degree_eq_weight_one]
  change x.IsHomogeneous d at hx
  exact hd.trans_eq (hx (MvPolynomial.mem_support_iff.mp hm)).symm

def PolynomialCoefficientMapType :=
  (R →+* S) → (PolynomialGrading (I := I) (R := R) →+*ᵍ PolynomialGrading (I := I) (R := S))

/-- The map on Proj induced by extending coefficients. -/
def polynomialBaseChange (e : R →+* S) :
    Proj (PolynomialGrading (I := I) (R := S)) ⟶ Proj (PolynomialGrading (I := I) (R := R)) :=
  Proj.map (polynomialCoefficientMap e) (polynomialCoefficientMap_irrelevant e)

def PolynomialProjTranslationOverType [Fintype I] [DecidableEq I] : Prop :=
  ∀ g : Matrix.GeneralLinearGroup I R,
    (polynomialProjTranslation g).hom ≫
        ProjAffineBaseChange.structureMap (PolynomialGrading (I := I) (R := R)) =
      ProjAffineBaseChange.structureMap (PolynomialGrading (I := I) (R := R))

def PolynomialProjTranslationNaturalType [Fintype I] [DecidableEq I] : Prop :=
  ∀ (e : R →+* S) (g : Matrix.GeneralLinearGroup I R),
    polynomialBaseChange e ≫ (polynomialProjTranslation g).hom =
      (polynomialProjTranslation (Matrix.GeneralLinearGroup.map e g)).hom ≫ polynomialBaseChange e

def PolynomialCoefficientMapStatement :=
  ∀ {I : Type v} {R S : Type (max v w)} [CommRing R] [CommRing S],
    PolynomialCoefficientMapType (I := I) (R := R) (S := S)

def PolynomialProjTranslationOverStatement : Prop :=
  ∀ {I : Type v} {R : Type (max v w)} [CommRing R] [Fintype I] [DecidableEq I],
    PolynomialProjTranslationOverType (I := I) (R := R)

def PolynomialProjTranslationNaturalStatement : Prop :=
  ∀ {I : Type v} {R S : Type (max v w)} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I],
    PolynomialProjTranslationNaturalType (I := I) (R := R) (S := S)

end Coefficients

section Family

variable {k : Type u} [Field k] {N : ℕ}

abbrev Projective (k : Type u) [CommRing k] (N : ℕ) :=
  (projectiveSpace (Spec (.of k)) N).left

abbrev projectiveProjection (k : Type u) [CommRing k] (N : ℕ) :
    Projective k N ⟶ Spec (.of k) :=
  (projectiveSpace (Spec (.of k)) N).hom

abbrev specMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

abbrev scalarMap (k R : Type u) [Field k] [CommRing R] [Algebra k R] :=
  specMap (algebraMap k R)

/-- The actual fibre product of the canonical projective space with the affine base. -/
abbrev Family (k : Type u) [Field k] (N : ℕ) (R : Type u) [CommRing R] [Algebra k R] :=
  pullback (projectiveProjection k N) (scalarMap k R)

abbrev first (k : Type u) [Field k] (N : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    Family k N R ⟶ Projective k N :=
  pullback.fst _ _

abbrev second (k : Type u) [Field k] (N : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    Family k N R ⟶ Spec (.of R) :=
  pullback.snd _ _

def familyMap {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R →ₐ[k] S) : Family k N S ⟶ Family k N R :=
  pullback.map _ _ _ _ (𝟙 _) (specMap e.toRingHom) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp]
      have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom e.toRingHom =
          CommRingCat.ofHom (algebraMap k S) := by
        apply CommRingCat.hom_ext
        exact RingHom.ext e.commutes
      rw [h])

def fibreInclusion {R : Type u} [CommRing R] [Algebra k R] (e : R →ₐ[k] k) :
    Projective k N ⟶ Family k N R :=
  pullback.lift (𝟙 _) (projectiveProjection k N ≫ specMap e.toRingHom) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext e.commutes)
    rw [h, Spec.map_id, Category.comp_id])

/-- The equations in the actual P06 ratio charts. -/
def IsMatrixAction {N : ℕ} {S : Scheme.{u}} (D : StandardCharts (Spec (.of k)) N)
    (source target : S ⟶ Projective k N)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) Γ(S, ⊤)) : Prop :=
  ∀ i j : Fin (N + 1),
    let U := source ⁻¹ᵁ D.opens i
    let y (l : Fin (N + 1)) : Γ(S, U) :=
      ∑ h : Fin (N + 1),
        S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (M l h) *
          source.appLE (D.opens i) U le_rfl (D.coord i h)
    let W := U ⊓ target ⁻¹ᵁ D.opens j
    W = S.basicOpen (y j) ∧
      ∀ l : Fin (N + 1),
        target.appLE (D.opens j) W inf_le_right (D.coord j l) *
            S.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op (y j) =
          S.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op (y l)

def matrixSections {R : Type u} [CommRing R] [Algebra k R]
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) Γ(Family k N R, ⊤) :=
  G.val.map fun r => (second k N R).appTop ((Scheme.ΓSpecIso (.of R)).inv r)

set_option linter.dupNamespace false in
/-- The projective action, its chart equations and functoriality on the affine
bases and on every rational fibre. -/
structure ProjectiveMatrixAction (D : StandardCharts (Spec (.of k)) N) where
  action {R : Type u} [CommRing R] [Algebra k R]
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) : Family k N R ≅ Family k N R
  overBase {R : Type u} [CommRing R] [Algebra k R]
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    (action G).hom ≫ second k N R = second k N R
  coordinates {R : Type u} [CommRing R] [Algebra k R]
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    IsMatrixAction D (first k N R) ((action G).hom ≫ first k N R) (matrixSections (k := k) G)
  one {R : Type u} [CommRing R] [Algebra k R] :
    (action (1 : Matrix.GeneralLinearGroup (Fin (N + 1)) R)).hom = 𝟙 _
  mul {R : Type u} [CommRing R] [Algebra k R]
    (G H : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    (action (G * H)).hom = (action H).hom ≫ (action G).hom
  baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R →ₐ[k] S) (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    familyMap e ≫ (action G).hom =
      (action (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom ≫ familyMap e
  translate (G : Matrix.GeneralLinearGroup (Fin (N + 1)) k) : Projective k N ≅ Projective k N
  translate_over (G : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (translate G).hom ≫ projectiveProjection k N = projectiveProjection k N
  fibre {R : Type u} [CommRing R] [Algebra k R]
    (e : R →ₐ[k] k) (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    fibreInclusion e ≫ (action G).hom ≫ first k N R =
      (translate (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom

def ProjectiveMatrixActionType : Prop :=
  ∀ {k : Type u} [Field k] {N : ℕ} (D : StandardCharts (Spec (.of k)) N),
    Nonempty (ProjectiveMatrixAction D)

end Family

end

end Specs.SchemeFoundations.ProjectiveMatrixAction

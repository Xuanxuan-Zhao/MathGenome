import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperProjectiveTranslate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFibreDimensionBound
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.KrullDimension.Polynomial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry Matrix

universe u v

namespace SchemeFoundations.ProperProjectiveTranslate

open _root_.Specs.SchemeFoundations.ProperProjectiveTranslate

noncomputable section

set_option backward.isDefEq.respectTransparency false

def stabilizerMatrix_conditional : StabilizerMatrixType.{u, v} :=
  @stabilizerMatrix

section NormalizedColumn

variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]

/-- The elementary matrix that adds the coordinates of a normalized vector
to the pivot column of the identity. -/
private def pivotColumnUpdate (i : I) (v : I → R) : Matrix I I R :=
  fun a b ↦ if b = i then v a - (if a = i then 1 else 0) else 0

private lemma pivotColumnUpdate_sq (i : I) (v : I → R) (hv : v i = 1) :
    pivotColumnUpdate i v * pivotColumnUpdate i v = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i
  · subst j
    simp [pivotColumnUpdate, hv]
  · simp [pivotColumnUpdate, h]

/-- A vector normalized in one coordinate is the corresponding column of an
invertible matrix over the same ring. This gives sections on the standard
charts for the action on projective space. -/
theorem exists_matrix_with_normalized_column_conditional (i : I) (v : I → R) (hv : v i = 1) :
    ∃ g : Matrix.GeneralLinearGroup I R, ∀ a, g.val a i = v a := by
  let E := pivotColumnUpdate i v
  have hE : E * E = 0 := pivotColumnUpdate_sq i v hv
  have h₁ : (1 + E) * (1 - E) = 1 := by
    simp [mul_sub, add_mul, hE]
  have h₂ : (1 - E) * (1 + E) = 1 := by
    simp [sub_mul, mul_add, hE]
  refine ⟨⟨1 + E, 1 - E, h₁, h₂⟩, ?_⟩
  intro a
  by_cases h : a = i <;> simp [E, pivotColumnUpdate, h, add_comm]

end NormalizedColumn

section MatrixParameterDimensions

open MvPolynomial

variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]

private lemma stabilizerMatrix_det_ne_zero (i : I) :
    (stabilizerMatrix k i).det ≠ 0 := by
  let f : MvPolynomial (StabilizerEntries i) k →+* k :=
    MvPolynomial.eval fun ab ↦ (1 : Matrix I I k) ab.val.1 ab.val.2
  have hf : (stabilizerMatrix k i).map f = (1 : Matrix I I k) := by
    ext a b
    by_cases h : b ≠ i ∨ a = i
    · simp [f, stabilizerMatrix, h]
    · have hab : a ≠ b := by
        intro e
        subst b
        exact h ((em (a = i)).elim Or.inr Or.inl)
      simp [f, stabilizerMatrix, h, Matrix.one_apply, hab]
  have hdet : f (stabilizerMatrix k i).det = 1 := by
    rw [RingHom.map_det]
    change ((stabilizerMatrix k i).map f).det = 1
    rw [hf, Matrix.det_one]
  intro hz
  rw [hz, map_zero] at hdet
  exact zero_ne_one hdet

private lemma card_stabilizerEntries (i : I) :
    Fintype.card (StabilizerEntries i) = Fintype.card I ^ 2 - (Fintype.card I - 1) := by
  let p (ab : I × I) := ab.2 = i ∧ ab.1 ≠ i
  let e : {ab // p ab} ≃ {j : I // j ≠ i} :=
    { toFun := fun ab ↦ ⟨ab.val.1, ab.property.2⟩
      invFun := fun j ↦ ⟨(j.val, i), rfl, j.property⟩
      left_inv := fun ab ↦ Subtype.ext (Prod.ext rfl ab.property.1.symm)
      right_inv := fun _ ↦ rfl }
  let E : StabilizerEntries i ≃ {ab // ¬ p ab} :=
    Equiv.subtypeEquivRight (fun ab ↦ by
      simp only [p, not_and_or, not_ne_iff])
  rw [Fintype.card_congr E, Fintype.card_subtype_compl, Fintype.card_congr e,
    Fintype.card_subtype_compl (fun j : I ↦ j = i), Fintype.card_subtype_eq,
    Fintype.card_prod, pow_two]

private lemma polynomialPrincipalOpen_dimension {k : Type (max u v)} [Field k]
    {J : Type v} [Fintype J]
    (f : MvPolynomial J k) (hf : f ≠ 0) :
    topologicalKrullDim (Spec (.of (Localization.Away f))) =
      (Fintype.card J : WithBot ℕ∞) := by
  let B := MvPolynomial J k
  let Y := Spec (.of B)
  let s : Y ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* B))
  let U := Spec (.of (Localization.Away f))
  let v : U ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f)))
  have : IsDomain (Localization.Away f) := Localization.Away.isDomain hf
  have : IsOpenImmersion v := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of B) f
  have : LocallyOfFiniteType s :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k B))
  have : QuasiCompact s := by dsimp [s]; infer_instance
  let e : U ≃ₜ v.opensRange := v.isOpenEmbedding.isEmbedding.toHomeomorph
  have : Nonempty v.opensRange := Nonempty.map e inferInstance
  refine (e.isHomeomorph.topologicalKrullDim_eq _).trans
    ((IntegralSchemeDimension.open_dimension k Y s v.opensRange).trans ?_)
  change topologicalKrullDim (PrimeSpectrum B) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  simp [Nat.card_eq_fintype_card]

/-- The determinant open for the stabilizer of a coordinate line has
dimension ((N+1)^2-N). -/
theorem stabilizer_dimension_conditional (k : Type u) [Field k] {N : ℕ} (i : ULift.{u} (Fin (N + 1))) :
    topologicalKrullDim (Spec (.of (Localization.Away (stabilizerMatrix k i).det))) =
      (((N + 1)^2 - N : ℕ) : WithBot ℕ∞) := by
  rw [polynomialPrincipalOpen_dimension _ (stabilizerMatrix_det_ne_zero i),
    card_stabilizerEntries]
  simp

/-- Every nonzero polynomial condition on matrices over an infinite field
is attained by an invertible matrix. -/
theorem exists_invertible_matrix_avoiding_conditional :
    ExistsInvertibleMatrixAvoidingStatement.{u, v} := by
  intro k _ _ I _ _ f hf
  let M : Matrix I I (MvPolynomial (I × I) k) := fun a b ↦ X (a, b)
  let e : (I × I) → k := fun ab ↦ (1 : Matrix I I k) ab.1 ab.2
  have hM : M.map (MvPolynomial.eval e) = 1 := by
    ext a b
    exact MvPolynomial.eval_X _
  have hd : M.det ≠ 0 := by
    intro h
    have he := RingHom.map_det (MvPolynomial.eval e) M
    change MvPolynomial.eval e M.det = (M.map (MvPolynomial.eval e)).det at he
    rw [h, hM, Matrix.det_one, map_zero] at he
    exact zero_ne_one he
  have h : ∃ v : (I × I) → k, MvPolynomial.eval v (M.det * f) ≠ 0 := by
    by_contra! he
    exact mul_ne_zero hd hf (MvPolynomial.funext fun v ↦ by simpa using he v)
  obtain ⟨v, hv⟩ := h
  let A : Matrix I I k := fun a b ↦ v (a, b)
  have hh : M.map (MvPolynomial.eval v) = A := by
    ext a b
    exact MvPolynomial.eval_X _
  rw [map_mul, RingHom.map_det] at hv
  change (M.map (MvPolynomial.eval v)).det * MvPolynomial.eval v f ≠ 0 at hv
  rw [hh] at hv
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hv))
  refine ⟨ha.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact right_ne_zero_of_mul hv

end MatrixParameterDimensions

section MatrixParameters

open MvPolynomial

variable {k : Type u} [Field k] {I : Type} [Fintype I] [DecidableEq I]

private def genericMatrix : Matrix I I (MvPolynomial (I × I) k) :=
  fun a b ↦ X (a, b)

private lemma genericMatrix_det_ne_zero : (genericMatrix (I := I) (k := k)).det ≠ 0 := by
  let e := MvPolynomial.eval fun ab : I × I ↦ (1 : Matrix I I k) ab.1 ab.2
  have h : (genericMatrix.map e : Matrix I I k) = 1 := by
    ext a b
    exact MvPolynomial.eval_X _
  intro hz
  have he := RingHom.map_det e (genericMatrix (I := I) (k := k))
  change e _ = (genericMatrix.map e).det at he
  rw [hz, map_zero, h, Matrix.det_one] at he
  exact zero_ne_one he

private abbrev matrixRing (k : Type u) [Field k] (I : Type) [Fintype I] [DecidableEq I] :=
  Localization.Away (genericMatrix (I := I) (k := k)).det

private abbrev stabilizerRing (k : Type u) [Field k] (i : I) :=
  Localization.Away (stabilizerMatrix k i).det

private def localizedMatrix {J : Type} (M : Matrix I I (MvPolynomial J k)) :
    Matrix.GeneralLinearGroup I (Localization.Away M.det) :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr
    (show IsUnit (M.map (algebraMap _ (Localization.Away M.det))).det by
      change IsUnit ((algebraMap _ (Localization.Away M.det)).mapMatrix M).det
      rw [← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit M.det)).unit

private lemma localizedMatrix_val {J : Type} (M : Matrix I I (MvPolynomial J k)) :
    (localizedMatrix M).val = M.map (algebraMap _ (Localization.Away M.det)) :=
  IsUnit.unit_spec _

private abbrev universalMatrix (k : Type u) [Field k] (I : Type) [Fintype I] [DecidableEq I] :=
  localizedMatrix (genericMatrix (I := I) (k := k))

private def evalMatrix {B : Type u} [CommRing B] [Algebra k B]
    (g : Matrix.GeneralLinearGroup I B) : matrixRing k I →ₐ[k] B := by
  let e : MvPolynomial (I × I) k →ₐ[k] B :=
    MvPolynomial.aeval (fun ab : I × I ↦ g.val ab.1 ab.2)
  have hg : genericMatrix.map e = g.val := by
    ext a b
    exact MvPolynomial.aeval_X _ _
  refine IsLocalization.Away.liftAlgHom (genericMatrix (k := k) (I := I)).det (f := e) ?_
  rw [AlgHom.map_det]
  change IsUnit (genericMatrix.map e).det
  rw [hg]
  exact g.det.isUnit

set_option maxHeartbeats 1000000 in
private lemma evalMatrix_universal {B : Type u} [CommRing B] [Algebra k B]
    (g : Matrix.GeneralLinearGroup I B) :
    Matrix.GeneralLinearGroup.map (evalMatrix g).toRingHom (universalMatrix k I) = g := by
  apply Units.ext
  change (localizedMatrix genericMatrix).val.map (evalMatrix g) = g.val
  rw [localizedMatrix_val]
  apply Matrix.ext
  intro a b
  simp only [Matrix.map_apply, genericMatrix, evalMatrix, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe]
  exact MvPolynomial.aeval_X _ _

private lemma matrixRingAlgHom_ext {B : Type u} [CommRing B] [Algebra k B]
    {f g : matrixRing k I →ₐ[k] B}
    (h : Matrix.GeneralLinearGroup.map f.toRingHom (universalMatrix k I) =
      Matrix.GeneralLinearGroup.map g.toRingHom (universalMatrix k I)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (genericMatrix (k := k) (I := I)).det)
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (algebraMap _ _ (MvPolynomial.C a)) = g (algebraMap _ _ (MvPolynomial.C a))
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      f.commutes, g.commutes]
  · intro ab
    have h' := congrArg (fun G : Matrix.GeneralLinearGroup I B ↦ G.val ab.1 ab.2) h
    change f ((localizedMatrix genericMatrix).val ab.1 ab.2) =
      g ((localizedMatrix genericMatrix).val ab.1 ab.2) at h'
    rwa [localizedMatrix_val] at h'

private lemma matrixParameter_dimension :
    topologicalKrullDim (Spec (.of (matrixRing k I))) =
      ((Fintype.card I ^ 2 : ℕ) : WithBot ℕ∞) := by
  rw [polynomialPrincipalOpen_dimension _ genericMatrix_det_ne_zero]
  simp [Fintype.card_prod, pow_two]

private def evalStabilizer {B : Type u} [CommRing B] [Algebra k B] (i : I)
    (g : Matrix.GeneralLinearGroup I B) (hg : ∀ l, l ≠ i → g.val l i = 0) :
    stabilizerRing k i →ₐ[k] B := by
  let e : MvPolynomial (StabilizerEntries i) k →ₐ[k] B :=
    MvPolynomial.aeval (fun ab ↦ g.val ab.val.1 ab.val.2)
  have he : (stabilizerMatrix k i).map e = g.val := by
    ext a b
    by_cases h : b ≠ i ∨ a = i
    · simp [stabilizerMatrix, h, e]
    · have hb : b = i := by by_contra hb; exact h (Or.inl hb)
      subst b
      have ha : a ≠ i := fun ha ↦ h (Or.inr ha)
      simp [stabilizerMatrix, ha, hg a ha]
  refine IsLocalization.Away.liftAlgHom (stabilizerMatrix k i).det (f := e) ?_
  rw [AlgHom.map_det]
  change IsUnit ((stabilizerMatrix k i).map e).det
  rw [he]
  exact g.det.isUnit

private lemma evalStabilizer_universal {B : Type u} [CommRing B] [Algebra k B] (i : I)
    (g : Matrix.GeneralLinearGroup I B) (hg : ∀ l, l ≠ i → g.val l i = 0) :
    Matrix.GeneralLinearGroup.map (evalStabilizer i g hg).toRingHom
      (localizedMatrix (stabilizerMatrix k i)) = g := by
  apply Units.ext
  change (localizedMatrix (stabilizerMatrix k i)).val.map (evalStabilizer i g hg) = g.val
  rw [localizedMatrix_val]
  ext a b
  change evalStabilizer i g hg (algebraMap (MvPolynomial (StabilizerEntries i) k)
    (stabilizerRing k i) (stabilizerMatrix k i a b)) = g.val a b
  simp only [evalStabilizer, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  by_cases h : b ≠ i ∨ a = i
  · simp [stabilizerMatrix, h]
  · have hb : b = i := by by_contra hb; exact h (Or.inl hb)
    subst b
    have ha : a ≠ i := fun ha ↦ h (Or.inr ha)
    simp [stabilizerMatrix, ha, hg a ha]

private lemma stabilizerRingAlgHom_ext {B : Type u} [CommRing B] [Algebra k B]
    (i : I) {f g : stabilizerRing k i →ₐ[k] B}
    (h : Matrix.GeneralLinearGroup.map f.toRingHom (localizedMatrix (stabilizerMatrix k i)) =
      Matrix.GeneralLinearGroup.map g.toRingHom (localizedMatrix (stabilizerMatrix k i))) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (stabilizerMatrix k i).det)
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (algebraMap _ _ (MvPolynomial.C a)) = g (algebraMap _ _ (MvPolynomial.C a))
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      f.commutes, g.commutes]
  · intro ab
    have h' := congrArg (fun G : Matrix.GeneralLinearGroup I B ↦ G.val ab.val.1 ab.val.2) h
    change f ((localizedMatrix (stabilizerMatrix k i)).val ab.val.1 ab.val.2) =
      g ((localizedMatrix (stabilizerMatrix k i)).val ab.val.1 ab.val.2) at h'
    rw [localizedMatrix_val] at h'
    change f (algebraMap _ _ (MvPolynomial.X ab)) = g (algebraMap _ _ (MvPolynomial.X ab))
    simpa only [Matrix.map_apply, stabilizerMatrix, dite_eq_left ab.property] using h' 


end MatrixParameters

section Transporter

variable {R : Type u} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]

private def pivotMatrix (i : I) (x : I → R) (hx : x i = 1) : Matrix.GeneralLinearGroup I R :=
  let E := pivotColumnUpdate i x
  have hE : E * E = 0 := pivotColumnUpdate_sq i x hx
  ⟨1 + E, 1 - E, by simp [mul_sub, add_mul, hE], by simp [sub_mul, mul_add, hE]⟩

private lemma pivotMatrix_column (i : I) (x : I → R) (hx : x i = 1) (l : I) :
    (pivotMatrix i x hx).val l i = x l := by
  by_cases h : l = i <;> simp [pivotMatrix, pivotColumnUpdate, h, add_comm]

private def swapMatrix (i j : I) : Matrix.GeneralLinearGroup I R :=
  Units.map (Matrix.permMatrixHom (R := R)) (toUnits (Equiv.swap i j))

private lemma swapMatrix_mulVec (i j : I) (x : I → R) :
    (swapMatrix i j).val *ᵥ x = x ∘ Equiv.swap i j := by
  change ((Equiv.swap i j)⁻¹).permMatrix R *ᵥ x = _
  rw [Matrix.permMatrix_mulVec]
  simp

private lemma swapMatrix_basis (i j : I) :
    (swapMatrix i j).val *ᵥ Pi.single i (1 : R) = Pi.single j 1 := by
  rw [swapMatrix_mulVec]
  ext l
  simp [Pi.single_apply, ← Equiv.eq_symm_apply]

private abbrev targetPivot (i j : I) (y : I → R) (hy : y j = 1) :
    Matrix.GeneralLinearGroup I R :=
  pivotMatrix j y hy * swapMatrix i j

private lemma targetPivot_mulVec (i j : I) (y : I → R) (hy : y j = 1) :
    (targetPivot i j y hy).val *ᵥ Pi.single i 1 = y := by
  change ((pivotMatrix j y hy).val * (swapMatrix i j).val) *ᵥ Pi.single i 1 = _
  rw [← Matrix.mulVec_mulVec, swapMatrix_basis, Matrix.mulVec_single_one]
  exact funext (pivotMatrix_column j y hy)

private lemma transporter_column_iff (i : I) (x y : I → R)
    (P T g : Matrix.GeneralLinearGroup I R)
    (hx : P.val *ᵥ Pi.single i 1 = x) (hy : T.val *ᵥ Pi.single i 1 = y) :
    (∃ a : R, g.val *ᵥ x = a • y) ↔
      ∀ l, l ≠ i → (T⁻¹ * g * P).val l i = 0 := by
  constructor
  · rintro ⟨a, h⟩ l hl
    have hh : (T⁻¹ * g * P).val *ᵥ Pi.single i 1 = a • Pi.single i 1 := by
      change ((T⁻¹.val * g.val) * P.val) *ᵥ Pi.single i 1 = _
      rw [← Matrix.mulVec_mulVec, hx, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul,
        ← hy, Matrix.mulVec_mulVec]
      have hT : T⁻¹.val * T.val = 1 := T.inv_val
      rw [hT, Matrix.one_mulVec]
    have hh' := congrFun hh l
    rw [Matrix.mulVec_single_one] at hh'
    simpa [Pi.single_apply, hl] using hh'
  · intro h
    let H := T⁻¹ * g * P
    let a := H.val i i
    have hcol : H.val *ᵥ Pi.single i 1 = a • Pi.single i 1 := by
      rw [Matrix.mulVec_single_one]
      ext l
      by_cases hl : l = i
      · subst l; simp [a]
      · have hzero : H.val l i = 0 := h l hl
        simp [hl, hzero]
    have hg : T * H = g * P := by
      dsimp [H]
      group
    refine ⟨a, ?_⟩
    calc
      g.val *ᵥ x = (g * P).val *ᵥ Pi.single i 1 := by
        change _ = (g.val * P.val) *ᵥ _
        rw [← Matrix.mulVec_mulVec, hx]
      _ = T.val *ᵥ (H.val *ᵥ Pi.single i 1) := by
        rw [← hg, Matrix.mulVec_mulVec]
        rfl
      _ = a • y := by rw [hcol, Matrix.mulVec_smul, hy]


end Transporter

section Incidence

open _root_.Specs.SchemeFoundations.ProjectiveMatrixAction
open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

variable {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}

private abbrev sectionsMap {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

private def morphismOfSections {R : Type u} [CommRing R] (f : R →+* Γ(X, ⊤)) :
    X ⟶ Spec (.of R) :=
  (ΓSpec.adjunction.homEquiv X (Opposite.op (CommRingCat.of R)))
    (CommRingCat.ofHom f).op

private lemma sectionsMap_morphismOfSections {R : Type u} [CommRing R]
    (f : R →+* Γ(X, ⊤)) :
    sectionsMap (morphismOfSections f) = f :=
  congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom f))

private lemma sectionsMap_comp {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : X ⟶ S) (g : S ⟶ Spec (.of R)) :
    sectionsMap (f ≫ g) = f.appTop.hom.comp (sectionsMap g) := rfl

private lemma sectionsMap_comp_specMap {B R : Type u} [CommRing B] [CommRing R]
    (f : X ⟶ Spec (.of R)) (g : B →+* R) :
    sectionsMap (f ≫ specMap g) = (sectionsMap f).comp g := by
  change ((Scheme.ΓSpecIso (.of B)).inv ≫ (f ≫ specMap g).appTop).hom =
    (CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

private lemma sectionsMap_injective {R : Type u} [CommRing R] :
    Function.Injective (sectionsMap (X := X) (R := R)) :=
  fun _ _ h ↦ ext_to_Spec (CommRingCat.hom_ext h)

private abbrev sectionsAlgebra (p : X ⟶ Spec (.of k)) : Algebra k Γ(X, ⊤) :=
  (sectionsMap p).toAlgebra

private def sectionsAlgHom {R : Type u} [CommRing R] [Algebra k R]
    (p : X ⟶ Spec (.of k)) (f : X ⟶ Spec (.of R)) (hf : f ≫ scalarMap k R = p) :
    letI := sectionsAlgebra p
    R →ₐ[k] Γ(X, ⊤) := by
  letI := sectionsAlgebra p
  exact ⟨sectionsMap f, fun a ↦ RingHom.congr_fun
    ((sectionsMap_comp_specMap f (algebraMap k R)).symm.trans
      (congrArg sectionsMap hf)) a⟩

private lemma morphismOfSections_over {R : Type u} [CommRing R] [Algebra k R]
    (p : X ⟶ Spec (.of k)) (f : R →+* Γ(X, ⊤))
    (hf : f.comp (algebraMap k R) = sectionsMap p) :
    morphismOfSections f ≫ scalarMap k R = p := by
  apply sectionsMap_injective
  rw [sectionsMap_comp_specMap, sectionsMap_morphismOfSections, hf]

private def chartVector (D : StandardCharts (Spec (.of k)) N)
    (m : X ⟶ Projective k N) (i : Fin (N + 1)) (hm : ⊤ ≤ m ⁻¹ᵁ D.opens i) :
    Fin (N + 1) → Γ(X, ⊤) :=
  fun l ↦ m.appLE _ _ hm (D.coord i l)

private lemma chartVector_self (D : StandardCharts (Spec (.of k)) N)
    (m : X ⟶ Projective k N) (i : Fin (N + 1)) (hm : ⊤ ≤ m ⁻¹ᵁ D.opens i) :
    chartVector D m i hm i = 1 := by
  simp [chartVector, D.self]

private lemma chartVector_congr (D : StandardCharts (Spec (.of k)) N)
    {m m' : X ⟶ Projective k N} (e : m = m') (i : Fin (N + 1))
    (hm : ⊤ ≤ m ⁻¹ᵁ D.opens i) (hm' : ⊤ ≤ m' ⁻¹ᵁ D.opens i) :
    chartVector D m i hm = chartVector D m' i hm' := by subst m'; rfl

private lemma chartVector_ext (D : StandardCharts (Spec (.of k)) N)
    {m m' : X ⟶ Projective k N} (i : Fin (N + 1))
    (hm : ⊤ ≤ m ⁻¹ᵁ D.opens i) (hm' : ⊤ ≤ m' ⁻¹ᵁ D.opens i)
    (hp : m ≫ projectiveProjection k N = m' ≫ projectiveProjection k N)
    (hv : chartVector D m i hm = chartVector D m' i hm') : m = m' := by
  let U := D.opens i
  let f := IsOpenImmersion.lift U.ι m (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hm trivial)
  let g := IsOpenImmersion.lift U.ι m' (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hm' trivial)
  have hf : f ≫ U.ι = m := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ U.ι = m' := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨e, he, hc⟩ := D.affineCoordinates i
  let s := (D.affineIso i).hom ≫ e.hom
  have hs : s ≫ _ ↘ Spec (.of k) = U.ι ≫ projectiveProjection k N := by
    rw [Category.assoc, he, D.over i]
  have hfg : f ≫ s = g ≫ s := by
    apply AffineSpace.hom_ext
    · have H (q : X ⟶ U.toScheme) :
          (q ≫ s) ≫ _ ↘ Spec (.of k) = (q ≫ U.ι) ≫ projectiveProjection k N :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun t ↦ q ≫ t) hs).trans (Category.assoc _ _ _).symm)
      rw [H f, H g, hf, hg]
      exact hp
    · intro l
      have hcoord : U.topIso.hom (s.appTop (AffineSpace.coord _ l)) = D.coord i l.down :=
        hc l.down
      have hi : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        congr 1
      have H (q : X ⟶ U.toScheme) :
          (q ≫ s).appTop (AffineSpace.coord _ l) =
            (q ≫ U.ι).appLE U ⊤ (by simp) (D.coord i l.down) := by
        have heq := Scheme.Hom.appLE_comp_appLE q U.ι U ⊤ ⊤ (by simp) (by simp)
        rw [hi, show q.appLE ⊤ ⊤ (by simp) = q.appTop by
          simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, homOfLE_refl, op_id]
          exact (congrArg (fun t ↦ q.app ⊤ ≫ t) (X.presheaf.map_id _)).trans
            (Category.comp_id _)] at heq
        rw [Scheme.Hom.comp_appTop, ← heq, CommRingCat.comp_apply, CommRingCat.comp_apply]
        have hc' : U.topIso.inv (D.coord i l.down) = s.appTop (AffineSpace.coord _ l) := by
          rw [← hcoord]
          exact Iso.hom_inv_id_apply (C := CommRingCat) _ _
        rw [hc']
      rw [H f, H g]
      exact congrFun ((chartVector_congr D hf i _ hm).trans
        (hv.trans (chartVector_congr D hg i _ hm').symm)) l.down
  have : f = g := (cancel_mono s).mp hfg
  rw [← hf, ← hg, this]

section ChartEquations

variable {S : Scheme.{u}} {source target : S ⟶ Projective k N}
  {D : StandardCharts (Spec (.of k)) N}
  {M : Matrix (Fin (N + 1)) (Fin (N + 1)) Γ(S, ⊤)}
  (q : X ⟶ S) (i j : Fin (N + 1)) (hi : ⊤ ≤ (q ≫ source) ⁻¹ᵁ D.opens i)

private abbrev movedCoordinate (l : Fin (N + 1)) : Γ(S, source ⁻¹ᵁ D.opens i) :=
  ∑ h : Fin (N + 1),
    S.presheaf.map (homOfLE (show source ⁻¹ᵁ D.opens i ≤ ⊤ from le_top)).op (M l h) *
      source.appLE (D.opens i) (source ⁻¹ᵁ D.opens i) le_rfl (D.coord i h)

private lemma movedCoordinate_eq (l : Fin (N + 1)) :
    q.appLE (source ⁻¹ᵁ D.opens i) ⊤ hi (movedCoordinate (M := M) i l) =
      (M.map q.appTop *ᵥ chartVector D (q ≫ source) i hi) l := by
  let U := source ⁻¹ᵁ D.opens i
  have hu : ⊤ ≤ q ⁻¹ᵁ U := hi
  have hm : S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ q.appLE U ⊤ hu =
      q.appTop := by
    rw [q.map_appLE]
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, TopologicalSpace.Opens.map_top,
      homOfLE_refl, op_id, X.presheaf.map_id, Category.comp_id]
  have hsrc := Scheme.Hom.appLE_comp_appLE q source (D.opens i) U ⊤ le_rfl hu
  simp only [movedCoordinate, Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.map_apply,
    map_sum, map_mul, chartVector, ← CommRingCat.comp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hm, hsrc]

private lemma movedChart_preimage (H : IsMatrixAction D source target M) :
    (q ≫ target) ⁻¹ᵁ D.opens j =
      X.basicOpen ((M.map q.appTop *ᵥ chartVector D (q ≫ source) i hi) j) := by
  have h : source ⁻¹ᵁ D.opens i ⊓ target ⁻¹ᵁ D.opens j =
      S.basicOpen (movedCoordinate (M := M) i j) := (H i j).1
  have hu : ⊤ ≤ q ⁻¹ᵁ (source ⁻¹ᵁ D.opens i) := hi
  rw [← movedCoordinate_eq q i hi j]
  change (q ≫ target) ⁻¹ᵁ D.opens j =
    X.basicOpen (q.appLE _ _ hu (movedCoordinate (M := M) i j))
  rw [Scheme.basicOpen_appLE, ← h, top_inf_eq, Scheme.Hom.preimage_inf,
    show q ⁻¹ᵁ (source ⁻¹ᵁ D.opens i) = ⊤ from top_unique hu, top_inf_eq]
  rfl

private lemma movedChart_coordinates (H : IsMatrixAction D source target M)
    (hj : ⊤ ≤ (q ≫ target) ⁻¹ᵁ D.opens j) :
    let z := M.map q.appTop *ᵥ chartVector D (q ≫ source) i hi
    z = z j • chartVector D (q ≫ target) j hj := by
  let U := source ⁻¹ᵁ D.opens i
  let W := U ⊓ target ⁻¹ᵁ D.opens j
  have hW : ⊤ ≤ q ⁻¹ᵁ W := le_inf hi hj
  have hre : S.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op ≫
      q.appLE W ⊤ hW = q.appLE U ⊤ hi :=
    q.map_appLE _ _
  have htarg := Scheme.Hom.appLE_comp_appLE q target (D.opens j) W ⊤ inf_le_right hW
  ext l
  have hh : target.appLE (D.opens j) W inf_le_right (D.coord j l) *
      S.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op
        (movedCoordinate (M := M) i j) =
      S.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op
        (movedCoordinate (M := M) i l) := (H i j).2 l
  have he := congrArg (q.appLE W ⊤ hW) hh
  simp only [map_mul, ← CommRingCat.comp_apply, hre, htarg] at he
  change chartVector D (q ≫ target) j hj l *
      q.appLE U ⊤ hi (movedCoordinate (M := M) i j) =
      q.appLE U ⊤ hi (movedCoordinate (M := M) i l) at he
  rw [movedCoordinate_eq q i hi l, movedCoordinate_eq q i hi j] at he
  exact he.symm.trans (mul_comm _ _)

private lemma movedChart_eq_iff (H : IsMatrixAction D source target M)
    {m : X ⟶ Projective k N} (hm : ⊤ ≤ m ⁻¹ᵁ D.opens j)
    (hbase : (q ≫ target) ≫ projectiveProjection k N = m ≫ projectiveProjection k N)
    (P T g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤))
    (hg : g.val = M.map q.appTop)
    (hP : P.val *ᵥ Pi.single i 1 = chartVector D (q ≫ source) i hi)
    (hT : T.val *ᵥ Pi.single i 1 = chartVector D m j hm) :
    q ≫ target = m ↔ ∀ l, l ≠ i → (T⁻¹ * g * P).val l i = 0 := by
  let x := chartVector D (q ≫ source) i hi
  let y := chartVector D m j hm
  constructor
  · intro he
    apply (transporter_column_iff i x y P T g hP hT).mp
    have hj : ⊤ ≤ (q ≫ target) ⁻¹ᵁ D.opens j := he.symm ▸ hm
    have H₁ := movedChart_coordinates q i j hi H hj
    change M.map q.appTop *ᵥ x =
      (M.map q.appTop *ᵥ x) j • chartVector D (q ≫ target) j hj at H₁
    rw [← hg, chartVector_congr D he j hj hm] at H₁
    exact ⟨_, H₁⟩
  · intro h
    obtain ⟨a, ha⟩ := (transporter_column_iff i x y P T g hP hT).mpr h
    have hay : (g.val *ᵥ x) j = a := by
      rw [ha, Pi.smul_apply, smul_eq_mul, show y j = 1 from chartVector_self .., mul_one]
    have hunit : IsUnit a := by
      -- Invertibility follows from the equation for the normalized column.
      have hg₁ : g⁻¹.val *ᵥ (g.val *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec]
        have he : g⁻¹.val * g.val = 1 := g.inv_val
        rw [he, Matrix.one_mulVec]
      rw [ha, Matrix.mulVec_smul] at hg₁
      have he := congrFun hg₁ i
      change (a • (g⁻¹.val *ᵥ y)) i = x i at he
      rw [Pi.smul_apply, smul_eq_mul, show x i = 1 from chartVector_self ..] at he
      exact IsUnit.of_mul_eq_one _ he
    have hj : ⊤ ≤ (q ≫ target) ⁻¹ᵁ D.opens j := by
      rw [movedChart_preimage q i j hi H, ← hg]
      change ⊤ ≤ X.basicOpen ((g.val *ᵥ x) j)
      rw [hay, X.basicOpen_of_isUnit hunit]
    apply chartVector_ext D j hj hm hbase
    have H₁ := movedChart_coordinates q i j hi H hj
    change M.map q.appTop *ᵥ x =
      (M.map q.appTop *ᵥ x) j • chartVector D (q ≫ target) j hj at H₁
    rw [← hg, hay, ha] at H₁
    ext l
    have H₂ := congrFun H₁ l
    exact (hunit.mul_left_cancel (by simpa only [Pi.smul_apply, smul_eq_mul] using H₂)).symm

end ChartEquations

variable {k : Type u} [Field k] {N : ℕ}
  {D : StandardCharts (Spec (.of k)) N} (A : ProjectiveMatrixAction D)
  {R : Type u} [CommRing R] [Algebra k R]
  (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
  {C Y : Scheme.{u}} (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)

private abbrev sourceProduct :=
  pullback (iC ≫ projectiveProjection k N) (scalarMap k R)

private def sourceInclusion : sourceProduct (R := R) iC ⟶ Family k N R :=
  pullback.lift (pullback.fst _ _ ≫ iC) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition])

private def movedSource : sourceProduct (R := R) iC ⟶ Projective k N :=
  sourceInclusion iC ≫ (A.action G).hom ≫ first k N R

private lemma movedSource_over :
    movedSource A G iC ≫ projectiveProjection k N =
      pullback.snd _ _ ≫ scalarMap k R := by
  simp only [movedSource, Category.assoc]
  rw [show first k N R ≫ projectiveProjection k N =
    second k N R ≫ scalarMap k R from pullback.condition, ← Category.assoc
      (A.action G).hom, A.overBase G]
  exact pullback.lift_snd_assoc _ _ _ _

/-- The incidence scheme (g(c)=y), with its scheme structure from the
pullback along the closed immersion of the target subvariety. -/
private abbrev incidence := pullback (movedSource A G iC) iY

private abbrev incidenceProjection : incidence A G iC iY ⟶ Spec (.of R) :=
  pullback.fst _ _ ≫ pullback.snd _ _

private def incidenceInclusion :
    incidence A G iC iY ⟶
      pullback (movedSource A G iC ≫ projectiveProjection k N)
        (iY ≫ projectiveProjection k N) :=
  pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (projectiveProjection k N)
    (Category.id_comp _).symm (Category.id_comp _).symm

private lemma incidenceInclusion_closed [IsSeparated (projectiveProjection k N)] :
    IsClosedImmersion (incidenceInclusion A G iC iY) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (pullback_map_diagonal_isPullback (movedSource A G iC) iY
      (projectiveProjection k N)) inferInstance

private def sourceSection (e : R →ₐ[k] k) : C ⟶ sourceProduct (R := R) iC :=
  pullback.lift (𝟙 _) ((iC ≫ projectiveProjection k N) ≫ specMap e.toRingHom) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext e.commutes)
    rw [h, Spec.map_id, Category.comp_id])

private lemma sourceSection_moved (e : R →ₐ[k] k) :
    sourceSection iC e ≫ movedSource A G iC =
      iC ≫ (A.translate (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom := by
  have h : sourceSection iC e ≫ sourceInclusion iC = iC ≫ fibreInclusion e := by
    apply pullback.hom_ext
    · simp [sourceSection, sourceInclusion, fibreInclusion]
    · simp [sourceSection, sourceInclusion, fibreInclusion, Category.assoc]
  simp only [movedSource, ← Category.assoc, h]
  simp only [Category.assoc, A.fibre e G]

private lemma sourceSection_isPullback (e : R →ₐ[k] k) :
    IsPullback (sourceSection iC e) (iC ≫ projectiveProjection k N)
      (pullback.snd _ _) (specMap e.toRingHom) := by
  let p := iC ≫ projectiveProjection k N
  let a := specMap e.toRingHom
  let π := scalarMap k R
  have ha : a ≫ π = 𝟙 _ := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext e.commutes)
    rw [h, Spec.map_id]
  have outer : IsPullback (sourceSection iC e ≫ pullback.fst p π) p p (a ≫ π) := by
    rw [ha]
    rw [show sourceSection iC e ≫ pullback.fst p π = 𝟙 C by
      simp only [sourceSection, p, π, pullback.lift_fst]]
    exact IsPullback.of_id_fst
  exact outer.of_right (by simp [sourceSection, p, a]) (IsPullback.of_hasPullback p π)

/-- Pulling incidence back along a rational parameter gives the actual
scheme-theoretic intersection with the translated source. -/
private def rationalIncidenceFibreIso (e : R →ₐ[k] k) :
    pullback (iC ≫ (A.translate (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom) iY ≅
      pullback (incidenceProjection A G iC iY) (specMap e.toRingHom) := by
  let t := movedSource A G iC
  let s := sourceSection iC e
  let T := pullback (s ≫ t) iY
  let f : T ⟶ incidence A G iC iY :=
    pullback.map (s ≫ t) iY t iY s (𝟙 _) (𝟙 _) (by simp) (by simp)
  have h₁ : IsPullback f (pullback.fst (s ≫ t) iY)
      (pullback.fst t iY) s := by
    have outer : IsPullback (f ≫ pullback.snd t iY) (pullback.fst (s ≫ t) iY) iY (s ≫ t) := by
      rw [show f ≫ pullback.snd t iY = pullback.snd (s ≫ t) iY by simp [f]]
      exact (IsPullback.of_hasPullback (s ≫ t) iY).flip
    exact outer.of_right (by simp [f]) (IsPullback.of_hasPullback t iY).flip
  have h₂ := h₁.paste_vert (sourceSection_isPullback iC e)
  exact (pullback.congrHom (sourceSection_moved A G iC e).symm rfl) ≪≫ h₂.isoPullback

private lemma spec_section_algHom {R : Type u} [CommRing R] [Algebra k R]
    (a : Spec (.of k) ⟶ Spec (.of R)) (ha : a ≫ scalarMap k R = 𝟙 _) :
    ∃ e : R →ₐ[k] k, specMap e.toRingHom = a := by
  let f := (Spec.preimage a).hom
  have hf : specMap f = a := Spec.map_preimage _
  have hc : f.comp (algebraMap k R) = RingHom.id k := by
    have h : Spec.map (CommRingCat.ofHom (f.comp (algebraMap k R))) =
        Spec.map (𝟙 (CommRingCat.of k)) := by
      rw [show CommRingCat.ofHom (f.comp (algebraMap k R)) =
        CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom f from rfl,
        Spec.map_comp, Spec.map_id]
      change specMap f ≫ scalarMap k R = 𝟙 _
      rwa [hf]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  exact ⟨⟨f, RingHom.congr_fun hc⟩, hf⟩

private lemma proper_of_dimension {P C Y : Scheme.{u}} (f : C ⟶ P) (g : Y ⟶ P)
    [IsClosedImmersion f] [IsClosedImmersion g] (e : ℤ)
    (hd : topologicalKrullDim ↥(pullback f g) ≤ ChowCycleSpecs.dimBound e) :
    (_root_.Specs.SchemeFoundations.ProperIntersectionTorCycle.ProperIn
      (_root_.Specs.SchemeFoundations.ProperIntersectionTorCycle.IntersectionSupport g f) e) ∧
      (e < 0 → Set.range g ∩ Set.range f = ∅) := by
  let h := pullback.fst f g ≫ f
  have hS : Set.range h = Set.range g ∩ Set.range f :=
    (Scheme.Pullback.range_fst_comp f g).trans (Set.inter_comm _ _)
  let S : Set P := Set.range g ∩ Set.range f
  let E : ↥(pullback f g) ≃ₜ S :=
    h.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS)
  have hdim : topologicalKrullDim S ≤ ChowCycleSpecs.dimBound e :=
    (E.isHomeomorph.topologicalKrullDim_eq _).ge.trans hd
  have hclosed : IsClosed S := by
    change IsClosed (Set.range g ∩ Set.range f)
    rw [← hS]
    exact h.isClosedEmbedding.isClosed_range
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxS : x ∈ S := by
      obtain ⟨z, _, rfl⟩ := hx
      exact z.property
    let ι : closure ({x} : Set P) → S :=
      fun z ↦ ⟨z.val, hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxS) z.property⟩
    have hi : Topology.IsInducing ι :=
      (Topology.IsInducing.of_comp_iff (g := Subtype.val) Topology.IsInducing.subtypeVal).mp
        Topology.IsInducing.subtypeVal
    exact hi.topologicalKrullDim_le.trans hdim
  · intro he
    have hb : topologicalKrullDim S = ⊥ := by
      apply le_bot_iff.mp
      exact hdim.trans_eq (ite_eq_right (show ¬(0 : ℤ) ≤ e by omega))
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      let z' : S := ⟨z, hz⟩
      have hnonempty : Nonempty (IrreducibleCloseds S) :=
        ⟨⟨closure ({z'} : Set S), isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact (Order.krullDim_ne_bot_iff.mpr hnonempty) hb

private lemma proper_at_closed_parameter [IsAlgClosed k]
    [LocallyOfFiniteType (scalarMap k R)] [IsClosedImmersion iC] [IsClosedImmersion iY]
    (x : Spec (.of R)) (hx : IsClosed {x}) (e : R →ₐ[k] k)
    (he : specMap e.toRingHom = pointOfClosedPoint (scalarMap k R) x hx)
    (d : ℤ)
    (hd : topologicalKrullDim ((incidenceProjection A G iC iY).fiber x) ≤
      ChowCycleSpecs.dimBound d) :
    let i := iC ≫ (A.translate (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom
    (_root_.Specs.SchemeFoundations.ProperIntersectionTorCycle.ProperIn
      (_root_.Specs.SchemeFoundations.ProperIntersectionTorCycle.IntersectionSupport iY i) d) ∧
      (d < 0 → Set.range iY ∩ Set.range i = ∅) := by
  let f := incidenceProjection A G iC iY
  let E := Scheme.Spec.mapIso (residueFieldIsoBase (scalarMap k R) x hx).op
  have H : E.hom ≫ (Spec (.of R)).fromSpecResidueField x = specMap e.toRingHom :=
    he.symm
  let q : pullback f (specMap e.toRingHom) ⟶ f.fiber x :=
    pullback.map _ _ _ _ (𝟙 _) E.hom (𝟙 _) (by simp) (by simpa using H.symm)
  let : IsIso q := inferInstanceAs (IsIso (pullback.map _ _ _ _ _ _ _ _ _))
  let I := rationalIncidenceFibreIso A G iC iY e ≪≫ asIso q
  have hI := I.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  exact proper_of_dimension _ _ d (hI.trans_le hd)


section MatrixCharts

variable {k : Type u} [Field k] {N : ℕ} {X C Y : Scheme.{u}}

private abbrev MatrixParameter (k : Type u) [Field k] (N : ℕ) :=
  Spec (.of (matrixRing k (Fin (N + 1))))

private abbrev StabParameter (k : Type u) [Field k] {N : ℕ} (i : Fin (N + 1)) :=
  Spec (.of (stabilizerRing k i))

private abbrev matrixProjection (k : Type u) [Field k] (N : ℕ) :
    MatrixParameter k N ⟶ Spec (.of k) :=
  scalarMap k (matrixRing k (Fin (N + 1)))

private abbrev stabProjection (k : Type u) [Field k] {N : ℕ} (i : Fin (N + 1)) :
    StabParameter k i ⟶ Spec (.of k) :=
  scalarMap k (stabilizerRing k i)

private def readMatrix (f : X ⟶ MatrixParameter k N) :
    Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤) :=
  Matrix.GeneralLinearGroup.map (sectionsMap f) (universalMatrix k (Fin (N + 1)))

private lemma readMatrix_comp {S : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ MatrixParameter k N) :
    readMatrix (f ≫ g) = Matrix.GeneralLinearGroup.map f.appTop.hom (readMatrix g) := by
  unfold readMatrix
  rw [sectionsMap_comp]
  rfl

private def writeMatrix (p : X ⟶ Spec (.of k)) (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) :
    X ⟶ MatrixParameter k N :=
  letI := sectionsAlgebra p
  morphismOfSections (evalMatrix g).toRingHom

private lemma writeMatrix_over (p : X ⟶ Spec (.of k))
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) :
    writeMatrix p g ≫ matrixProjection k N = p :=
  letI := sectionsAlgebra p
  morphismOfSections_over p (evalMatrix g).toRingHom (RingHom.ext (evalMatrix g).commutes)

private lemma readMatrix_writeMatrix (p : X ⟶ Spec (.of k))
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) :
    readMatrix (writeMatrix p g) = g := by
  let : Algebra k Γ(X, ⊤) := sectionsAlgebra p
  unfold readMatrix writeMatrix
  rw [sectionsMap_morphismOfSections]
  exact evalMatrix_universal g

private lemma readMatrix_ext {p : X ⟶ Spec (.of k)} {f g : X ⟶ MatrixParameter k N}
    (hf : f ≫ matrixProjection k N = p) (hg : g ≫ matrixProjection k N = p)
    (h : readMatrix f = readMatrix g) : f = g := by
  let : Algebra k Γ(X, ⊤) := sectionsAlgebra p
  apply sectionsMap_injective
  change (sectionsAlgHom p f hf).toRingHom = (sectionsAlgHom p g hg).toRingHom
  apply congrArg AlgHom.toRingHom
  exact matrixRingAlgHom_ext h

private def readStabilizer (i : Fin (N + 1)) (f : X ⟶ StabParameter k i) :
    Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤) :=
  Matrix.GeneralLinearGroup.map (sectionsMap f) (localizedMatrix (stabilizerMatrix k i))

private lemma readStabilizer_column (i : Fin (N + 1)) (f : X ⟶ StabParameter k i) (l) (hl : l ≠ i) :
    (readStabilizer i f).val l i = 0 := by
  change sectionsMap f ((localizedMatrix (stabilizerMatrix k i)).val l i) = 0
  rw [localizedMatrix_val]
  change sectionsMap f (algebraMap _ _ (stabilizerMatrix k i l i)) = 0
  simp [stabilizerMatrix, hl]

private lemma readStabilizer_comp {S : Scheme.{u}} (i : Fin (N + 1)) (f : X ⟶ S)
    (g : S ⟶ StabParameter k i) :
    readStabilizer i (f ≫ g) = Matrix.GeneralLinearGroup.map f.appTop.hom (readStabilizer i g) := by
  unfold readStabilizer
  rw [sectionsMap_comp]
  rfl

private def writeStabilizer (p : X ⟶ Spec (.of k)) (i : Fin (N + 1))
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) (hg : ∀ l, l ≠ i → g.val l i = 0) :
    X ⟶ StabParameter k i :=
  letI := sectionsAlgebra p
  morphismOfSections (evalStabilizer i g hg).toRingHom

private lemma writeStabilizer_over (p : X ⟶ Spec (.of k)) (i : Fin (N + 1))
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) (hg : ∀ l, l ≠ i → g.val l i = 0) :
    writeStabilizer p i g hg ≫ stabProjection k i = p :=
  letI := sectionsAlgebra p
  morphismOfSections_over p (evalStabilizer i g hg).toRingHom
    (RingHom.ext (evalStabilizer i g hg).commutes)

private lemma readStabilizer_writeStabilizer (p : X ⟶ Spec (.of k)) (i : Fin (N + 1))
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(X, ⊤)) (hg : ∀ l, l ≠ i → g.val l i = 0) :
    readStabilizer i (writeStabilizer p i g hg) = g := by
  let : Algebra k Γ(X, ⊤) := sectionsAlgebra p
  unfold readStabilizer writeStabilizer
  rw [sectionsMap_morphismOfSections]
  exact evalStabilizer_universal i g hg

private lemma readStabilizer_ext (i : Fin (N + 1)) {p : X ⟶ Spec (.of k)} {f g : X ⟶ StabParameter k i}
    (hf : f ≫ stabProjection k i = p) (hg : g ≫ stabProjection k i = p)
    (h : readStabilizer i f = readStabilizer i g) : f = g := by
  let : Algebra k Γ(X, ⊤) := sectionsAlgebra p
  apply sectionsMap_injective
  change (sectionsAlgHom p f hf).toRingHom = (sectionsAlgHom p g hg).toRingHom
  apply congrArg AlgHom.toRingHom
  exact stabilizerRingAlgHom_ext i h

private abbrev UniversalIncidence {D : StandardCharts (Spec (.of k)) N}
    (A : ProjectiveMatrixAction D) (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N) :=
  incidence A (universalMatrix k (Fin (N + 1))) iC iY

private lemma chartVector_comp (D : StandardCharts (Spec (.of k)) N) {S : Scheme.{u}}
    (f : X ⟶ S) (m : S ⟶ Projective k N) (i : Fin (N + 1)) (hm : ⊤ ≤ m ⁻¹ᵁ D.opens i) :
    chartVector D (f ≫ m) i (by rw [Scheme.Hom.comp_preimage, top_unique hm]; simp) =
      f.appTop ∘ chartVector D m i hm := by
  funext l
  have he := Scheme.Hom.appLE_comp_appLE f m (D.opens i) ⊤ ⊤ hm (by simp)
  have htop : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, homOfLE_refl, op_id]
    exact (congrArg (fun t ↦ f.app ⊤ ≫ t) (X.presheaf.map_id _)).trans (Category.comp_id _)
  rw [htop] at he
  exact (congrArg (fun h ↦ h (D.coord i l)) he).symm

private lemma chartVector_of_column (D : StandardCharts (Spec (.of k)) N) {S : Scheme.{u}}
    (f : X ⟶ S) (m : S ⟶ Projective k N) (i j : Fin (N + 1)) (hm : ⊤ ≤ m ⁻¹ᵁ D.opens j)
    (P : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(S, ⊤))
    (hP : P.val *ᵥ Pi.single i 1 = chartVector D m j hm) :
    (Matrix.GeneralLinearGroup.map f.appTop.hom P).val *ᵥ Pi.single i 1 =
      chartVector D (f ≫ m) j (by rw [Scheme.Hom.comp_preimage, top_unique hm]; simp) := by
  rw [Matrix.mulVec_single_one] at hP ⊢
  rw [chartVector_comp D f m j hm]
  exact congrArg (fun v : Fin (N + 1) → Γ(S, ⊤) ↦ f.appTop ∘ v) hP

private lemma incidence_chart_iff {D : StandardCharts (Spec (.of k)) N} (A : ProjectiveMatrixAction D)
    (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (i j : Fin (N + 1)) (hi : ⊤ ≤ iC ⁻¹ᵁ D.opens i) (hj : ⊤ ≤ iY ⁻¹ᵁ D.opens j)
    (P : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(C, ⊤))
    (T : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(Y, ⊤))
    (hP : P.val *ᵥ Pi.single i 1 = chartVector D iC i hi)
    (hT : T.val *ᵥ Pi.single i 1 = chartVector D iY j hj)
    (c : X ⟶ C) (y : X ⟶ Y) (r : X ⟶ MatrixParameter k N)
    (hc : c ≫ iC ≫ projectiveProjection k N = r ≫ matrixProjection k N)
    (hy : y ≫ iY ≫ projectiveProjection k N = r ≫ matrixProjection k N) :
    (pullback.lift c r hc ≫ movedSource A (universalMatrix k _) iC = y ≫ iY) ↔
      ∀ l, l ≠ i →
        ((Matrix.GeneralLinearGroup.map y.appTop.hom T)⁻¹ * readMatrix r *
          Matrix.GeneralLinearGroup.map c.appTop.hom P).val l i = 0 := by
  let G := universalMatrix k (Fin (N + 1))
  let m := pullback.lift c r hc
  let q := m ≫ sourceInclusion iC
  have hq : q ≫ first k N (matrixRing k (Fin (N + 1))) = c ≫ iC := by
    simp [q, m, sourceInclusion]
  have hp : q ≫ second k N (matrixRing k (Fin (N + 1))) = r := by
    simp [q, m, sourceInclusion]
  have hi' : ⊤ ≤ (q ≫ first k N (matrixRing k (Fin (N + 1)))) ⁻¹ᵁ D.opens i := by
    rw [hq, Scheme.Hom.comp_preimage, top_unique hi]
    simp
  have hj' : ⊤ ≤ (y ≫ iY) ⁻¹ᵁ D.opens j := by
    rw [Scheme.Hom.comp_preimage, top_unique hj]
    simp
  have he : q ≫ ((A.action G).hom ≫ first k N (matrixRing k (Fin (N + 1)))) =
      m ≫ movedSource A G iC := by simp [q, movedSource]
  have hbase : (q ≫ (A.action G).hom ≫ first k N (matrixRing k (Fin (N + 1)))) ≫
      projectiveProjection k N = (y ≫ iY) ≫ projectiveProjection k N := by
    rw [he, Category.assoc, movedSource_over, pullback.lift_snd_assoc, Category.assoc, hy]
  have hread : (readMatrix r).val = (matrixSections (k := k) G).map q.appTop := by
    ext a b
    change sectionsMap r (G.val a b) =
      q.appTop ((second k N _).appTop ((Scheme.ΓSpecIso _).inv (G.val a b)))
    rw [← hp]
    rfl
  have hP' := (chartVector_of_column D c iC i i hi P hP).trans
    (chartVector_congr D hq i hi' _).symm
  have hT' := chartVector_of_column D y iY i j hj T hT
  have H := movedChart_eq_iff q i j hi' (A.coordinates G) hj' hbase _ _ _ hread hP' hT'
  simpa only [he] using H


private abbrev chartProduct (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (i : Fin (N + 1)) :=
  pullback
    (pullback.fst (iC ≫ projectiveProjection k N) (iY ≫ projectiveProjection k N) ≫
      iC ≫ projectiveProjection k N)
    (stabProjection k i)

set_option maxHeartbeats 1600000 in
private def incidenceChartIso {D : StandardCharts (Spec (.of k)) N} (A : ProjectiveMatrixAction D)
    (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (i j : Fin (N + 1)) (hi : ⊤ ≤ iC ⁻¹ᵁ D.opens i) (hj : ⊤ ≤ iY ⁻¹ᵁ D.opens j) :
    UniversalIncidence A iC iY ≅ chartProduct iC iY i := by
  let p := projectiveProjection k N
  let π := matrixProjection k N
  let G := universalMatrix k (Fin (N + 1))
  let M := movedSource A G iC
  let I := incidence A G iC iY
  let B := pullback (iC ≫ p) (iY ≫ p)
  let pB : B ⟶ Spec (.of k) := pullback.fst _ _ ≫ iC ≫ p
  let S := chartProduct iC iY i
  let P := pivotMatrix i (chartVector D iC i hi) (chartVector_self D iC i hi)
  let T := targetPivot i j (chartVector D iY j hj) (chartVector_self D iY j hj)
  have hP : P.val *ᵥ Pi.single i 1 = chartVector D iC i hi := by
    rw [Matrix.mulVec_single_one]
    exact funext (pivotMatrix_column i (chartVector D iC i hi) (chartVector_self D iC i hi))
  have hT : T.val *ᵥ Pi.single i 1 = chartVector D iY j hj :=
    targetPivot_mulVec _ _ _ _
  let c : I ⟶ C := pullback.fst M iY ≫ pullback.fst (iC ≫ p) π
  let y : I ⟶ Y := pullback.snd M iY
  let r : I ⟶ MatrixParameter k N := incidenceProjection A G iC iY
  have hc : c ≫ iC ≫ p = r ≫ π := by
    simpa only [c, r, p, π, incidenceProjection, Category.assoc] using
      congrArg (fun h ↦ pullback.fst M iY ≫ h) (pullback.condition (f := iC ≫ p) (g := π))
  have hy : y ≫ iY ≫ p = r ≫ π := by
    change (pullback.snd M iY ≫ iY) ≫ p = _
    rw [← pullback.condition, Category.assoc, movedSource_over]
    rfl
  let norm {W : Scheme.{u}} (c : W ⟶ C) (y : W ⟶ Y)
      (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(W, ⊤)) :=
    (Matrix.GeneralLinearGroup.map y.appTop.hom T)⁻¹ * g *
      Matrix.GeneralLinearGroup.map c.appTop.hom P
  let denorm {W : Scheme.{u}} (c : W ⟶ C) (y : W ⟶ Y)
      (h : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(W, ⊤)) :=
    Matrix.GeneralLinearGroup.map y.appTop.hom T * h *
      (Matrix.GeneralLinearGroup.map c.appTop.hom P)⁻¹
  have hn {W : Scheme.{u}} (c : W ⟶ C) (y : W ⟶ Y)
      (h : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(W, ⊤)) :
      norm c y (denorm c y h) = h := by dsimp [norm, denorm]; group
  have hd {W : Scheme.{u}} (c : W ⟶ C) (y : W ⟶ Y)
      (g : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(W, ⊤)) :
      denorm c y (norm c y g) = g := by dsimp [norm, denorm]; group
  have hst : ∀ l, l ≠ i → (norm c y (readMatrix r)).val l i = 0 := by
    apply (incidence_chart_iff A iC iY i j hi hj P T hP hT c y r hc hy).mp
    have hl : pullback.lift c r hc = pullback.fst M iY := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    rw [hl, pullback.condition]
  let s := writeStabilizer (r ≫ π) i (norm c y (readMatrix r)) hst
  let b : I ⟶ B := pullback.lift c y (hc.trans hy.symm)
  have hb : b ≫ pB = s ≫ stabProjection k i := by
    rw [writeStabilizer_over]
    simpa [b, pB] using hc
  let F : I ⟶ S := pullback.lift b s hb
  let c' : S ⟶ C := pullback.fst pB (stabProjection k i) ≫ pullback.fst _ _
  let y' : S ⟶ Y := pullback.fst pB (stabProjection k i) ≫ pullback.snd _ _
  let s' : S ⟶ StabParameter k i := pullback.snd pB (stabProjection k i)
  let r' := writeMatrix (s' ≫ stabProjection k i) (denorm c' y' (readStabilizer i s'))
  have hcr' : c' ≫ iC ≫ p = r' ≫ π := by
    rw [writeMatrix_over]
    exact pullback.condition (f := pB) (g := stabProjection k i)
  have hyr' : y' ≫ iY ≫ p = r' ≫ π := by
    rw [← hcr']
    exact congrArg (fun h ↦ pullback.fst pB (stabProjection k i) ≫ h) pullback.condition.symm
  have hr' : pullback.lift c' r' hcr' ≫ M = y' ≫ iY := by
    apply (incidence_chart_iff A iC iY i j hi hj P T hP hT c' y' r' hcr' hyr').mpr
    change ∀ l, l ≠ i → (norm c' y' (readMatrix r')).val l i = 0
    rw [readMatrix_writeMatrix, hn]
    exact readStabilizer_column i s'
  let E : S ⟶ I := pullback.lift (pullback.lift c' r' hcr') y' hr'
  have EFc : E ≫ c = c' :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have EFy : E ≫ y = y' := pullback.lift_snd _ _ _
  have EFr : E ≫ r = r' :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have FEc : F ≫ c' = c :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have FEy : F ≫ y' = y :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have FEs : F ≫ s' = s := pullback.lift_snd _ _ _
  have mapComp {K L W : Scheme.{u}} (a : K ⟶ L) (b : L ⟶ W)
      (g₀ : Matrix.GeneralLinearGroup (Fin (N + 1)) Γ(W, ⊤)) :
      Matrix.GeneralLinearGroup.map a.appTop.hom (Matrix.GeneralLinearGroup.map b.appTop.hom g₀) =
        Matrix.GeneralLinearGroup.map (a ≫ b).appTop.hom g₀ := rfl
  have EFm : E ≫ s = s' := by
    apply readStabilizer_ext i (p := s' ≫ stabProjection k i)
    · rw [Category.assoc, writeStabilizer_over, ← Category.assoc, EFr, writeMatrix_over]
    · rfl
    · rw [readStabilizer_comp, readStabilizer_writeStabilizer]
      change Matrix.GeneralLinearGroup.map E.appTop.hom (norm c y (readMatrix r)) = _
      simp only [norm, map_mul, map_inv]
      rw [mapComp E y, EFy, ← readMatrix_comp, EFr, readMatrix_writeMatrix,
        mapComp E c, EFc]
      exact hn c' y' _
  have FEm : F ≫ r' = r := by
    apply readMatrix_ext (p := r ≫ π)
    · rw [Category.assoc, writeMatrix_over, ← Category.assoc, FEs, writeStabilizer_over]
    · rfl
    · rw [readMatrix_comp, readMatrix_writeMatrix]
      change Matrix.GeneralLinearGroup.map F.appTop.hom (denorm c' y' (readStabilizer i s')) = _
      simp only [denorm, map_mul, map_inv]
      rw [mapComp F y', FEy, ← readStabilizer_comp, FEs, readStabilizer_writeStabilizer,
        mapComp F c', FEc]
      exact hd c y _
  refine ⟨F, E, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp]
        change F ≫ E ≫ c = c
        rw [EFc, FEc]
      · simp only [Category.assoc, Category.id_comp]
        change F ≫ E ≫ r = r
        rw [EFr, FEm]
    · simp only [Category.assoc, Category.id_comp]
      change F ≫ E ≫ y = y
      rw [EFy, FEy]
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp]
        change E ≫ F ≫ c' = c'
        rw [FEc, EFc]
      · simp only [Category.assoc, Category.id_comp]
        change E ≫ F ≫ y' = y'
        rw [FEy, EFy]
    · simp only [Category.assoc, Category.id_comp]
      change E ≫ F ≫ s' = s'
      rw [FEs, EFm]


private abbrev projectiveChart {D : StandardCharts (Spec (.of k)) N}
    (m : C ⟶ Projective k N) (i : Fin (N + 1)) :=
  m ⁻¹ᵁ D.opens i

private lemma chartInclusion_le {D : StandardCharts (Spec (.of k)) N}
    (m : C ⟶ Projective k N) (i : Fin (N + 1)) :
    ⊤ ≤ ((projectiveChart (D := D) m i).ι ≫ m) ⁻¹ᵁ D.opens i := by
  rw [Scheme.Hom.comp_preimage]
  intro x _
  exact x.property

private def incidenceChartInclusion {D : StandardCharts (Spec (.of k)) N}
    (A : ProjectiveMatrixAction D) (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (i j : Fin (N + 1)) :
    UniversalIncidence A ((projectiveChart (D := D) iC i).ι ≫ iC)
      ((projectiveChart (D := D) iY j).ι ≫ iY) ⟶ UniversalIncidence A iC iY := by
  let a := (projectiveChart (D := D) iC i).ι
  let b := (projectiveChart (D := D) iY j).ι
  let p := projectiveProjection k N
  let π := matrixProjection k N
  let G := universalMatrix k (Fin (N + 1))
  let m := pullback.map ((a ≫ iC) ≫ p) π (iC ≫ p) π a (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm : sourceInclusion (R := matrixRing k _) (a ≫ iC) = m ≫ sourceInclusion iC := by
    apply pullback.hom_ext
    · simp only [Category.assoc, sourceInclusion, pullback.lift_fst]
      change pullback.fst ((a ≫ iC) ≫ p) π ≫ a ≫ iC =
        m ≫ pullback.fst (iC ≫ p) π ≫ iC
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
    · simp only [Category.assoc, sourceInclusion, pullback.lift_snd]
      change pullback.snd ((a ≫ iC) ≫ p) π = m ≫ pullback.snd (iC ≫ p) π
      exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
  exact pullback.map (movedSource A G (a ≫ iC)) (b ≫ iY) (movedSource A G iC) iY
    m b (𝟙 _) (by simp [movedSource, hm]) (by simp)

private instance incidenceChartInclusion_open {D : StandardCharts (Spec (.of k)) N}
    (A : ProjectiveMatrixAction D) (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (i j : Fin (N + 1)) :
    IsOpenImmersion (incidenceChartInclusion A iC iY i j) := by
  unfold incidenceChartInclusion
  infer_instance

private lemma incidenceChartInclusion_covers {D : StandardCharts (Spec (.of k)) N}
    (A : ProjectiveMatrixAction D) (iC : C ⟶ Projective k N) (iY : Y ⟶ Projective k N)
    (x : UniversalIncidence A iC iY) :
    ∃ i j, x ∈ Set.range (incidenceChartInclusion A iC iY i j) := by
  let G := universalMatrix k (Fin (N + 1))
  let M := movedSource A G iC
  let c := pullback.fst (iC ≫ projectiveProjection k N) (matrixProjection k N)
  have covered (z : Projective k N) : ∃ i, z ∈ D.opens i := by
    have hcover : (⋃ i, (D.opens i : Set (Projective k N))) = Set.univ := by
      rw [← Opens.coe_iSup, D.cover, Opens.coe_top]
    exact Set.mem_iUnion.mp (by rw [hcover]; trivial)
  obtain ⟨i, hi⟩ := covered (iC (c (pullback.fst M iY x)))
  obtain ⟨j, hj⟩ := covered (iY (pullback.snd M iY x))
  refine ⟨i, j, ?_⟩
  unfold incidenceChartInclusion
  rw [Scheme.Pullback.range_map, Scheme.Pullback.range_map]
  have hid : Set.range (𝟙 (MatrixParameter k N)) = Set.univ := Set.range_id
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, hid, Set.preimage_univ, Set.inter_univ]
  exact ⟨hi, hj⟩

open private dimension_le_of_open_cover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFibreDimensionBound

private lemma localization_finiteType {J : Type} (f : MvPolynomial J k) [Finite J] :
    Algebra.FiniteType k (Localization.Away f) := by
  have hl : (algebraMap (MvPolynomial J k) (Localization.Away f)).FiniteType :=
    RingHom.finiteType_holdsForLocalizationAway (R := MvPolynomial J k)
      (S := Localization.Away f) f
  apply RingHom.finiteType_algebraMap.mp
  rw [IsScalarTower.algebraMap_eq k (MvPolynomial J k) (Localization.Away f)]
  exact hl.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

private lemma incidence_dimension {D : StandardCharts (Spec (.of k)) N} [IsAlgClosed k]
    (A : ProjectiveMatrixAction D) [IsIntegral C] [IsIntegral Y]
    (iC : C ⟶ Projective k N) [IsClosedImmersion iC]
    (iY : Y ⟶ Projective k N) [IsClosedImmersion iY]
    (c d : ℕ) (hc : topologicalKrullDim C = (c : WithBot ℕ∞))
    (hd : topologicalKrullDim Y = (d : WithBot ℕ∞)) :
    topologicalKrullDim ↥(UniversalIncidence A iC iY) ≤
      ((c + d + ((N + 1)^2 - N) : ℕ) : WithBot ℕ∞) := by
  let p := projectiveProjection k N
  have : IsProper p := ProperProjectiveSpace.isProper (Spec (.of k)) N
  let pc := iC ≫ p
  let py := iY ≫ p
  have : IsProper pc := inferInstanceAs (IsProper (iC ≫ p))
  have : IsProper py := inferInstanceAs (IsProper (iY ≫ p))
  let f := fun ij : Fin (N + 1) × Fin (N + 1) ↦ incidenceChartInclusion A iC iY ij.1 ij.2
  apply dimension_le_of_open_cover (fun ij ↦ f ij)
    (fun ij ↦ (f ij).isOpenEmbedding)
  · intro x
    obtain ⟨i, j, h⟩ := incidenceChartInclusion_covers A iC iY x
    exact ⟨(i, j), h⟩
  · rintro ⟨i, j⟩
    let U := projectiveChart (D := D) iC i
    let V := projectiveChart (D := D) iY j
    let I := UniversalIncidence A (U.ι ≫ iC) (V.ι ≫ iY)
    change topologicalKrullDim I ≤ _
    by_cases hI : Nonempty I
    · obtain ⟨x⟩ := hI
      let M := movedSource A (universalMatrix k (Fin (N + 1))) (U.ι ≫ iC)
      let π := matrixProjection k N
      have : Nonempty U := ⟨pullback.fst (U.ι ≫ iC ≫ p) π (pullback.fst M (V.ι ≫ iY) x)⟩
      have : Nonempty V := ⟨pullback.snd M (V.ι ≫ iY) x⟩
      have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
      have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
      have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian pc
      have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian py
      have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace pc
      have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace py
      have : IsNoetherian C := {}
      have : IsNoetherian Y := {}
      let fU := U.ι ≫ pc
      let fV := V.ι ≫ py
      have : LocallyOfFiniteType fU := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ pc))
      have : LocallyOfFiniteType fV := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ py))
      have : QuasiCompact fU := inferInstance
      have : QuasiCompact fV := inferInstance
      have hU := (IntegralSchemeDimension.open_dimension k C pc U).trans hc
      have hV := (IntegralSchemeDimension.open_dimension k Y py V).trans hd
      obtain ⟨hB, hD⟩ := ProperIntersectionTorCycle.integralProductDimension fU fV c d hU hV
      let B := pullback ((U.ι ≫ iC) ≫ p) ((V.ι ≫ iY) ≫ p)
      let pB : B ⟶ Spec (.of k) := pullback.fst _ _ ≫ (U.ι ≫ iC) ≫ p
      let he : B ≅ pullback fU fV := pullback.congrHom (Category.assoc _ _ _) (Category.assoc _ _ _)
      have : IsIntegral B := IsIntegral.of_isIso he.inv
      have : LocallyOfFiniteType pB := by
        simp only [pB, Category.assoc]
        infer_instance
      have : QuasiCompact pB := by
        simp only [pB, Category.assoc]
        infer_instance
      let e := incidenceChartIso A (U.ι ≫ iC) (V.ι ≫ iY) i j
        (chartInclusion_le iC i) (chartInclusion_le iY j)
      have : Algebra.FiniteType k (stabilizerRing k i) := localization_finiteType _
      have : IsDomain (stabilizerRing k i) := Localization.Away.isDomain (stabilizerMatrix_det_ne_zero i)
      have : LocallyOfFiniteType (stabProjection k i) :=
        HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
      have hdim := polynomialPrincipalOpen_dimension _ (stabilizerMatrix_det_ne_zero (k := k) i)
      rw [card_stabilizerEntries] at hdim
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at hdim
      rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
      exact (ProperIntersectionTorCycle.integralProductDimension pB (stabProjection k i)
        (c + d) ((N + 1)^2 - N)
        ((he.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans hD) hdim).2.le
    · have : IsEmpty I := not_nonempty_iff.mp hI
      have : IsEmpty (IrreducibleCloseds I) :=
        ⟨fun s ↦ let ⟨x, _⟩ := s.isIrreducible.nonempty; isEmptyElim x⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]
      exact bot_le


set_option maxHeartbeats 1400000 in
/-- The finite intersection of the generic fibre opens contains a rational
matrix parameter, and its rational fibres are the required intersections. -/
theorem exists_proper_translate_conditional : ExistsProperTranslateStatement.{u} := by
  classical
  intro k _ _ N D A C _ iC _ c hc J _ Y _ iY _ d hd
  let p := projectiveProjection k N
  have : IsProper p := ProperProjectiveSpace.isProper (Spec (.of k)) N
  let B := MatrixParameter k N
  let R := matrixRing k (Fin (N + 1))
  let π := matrixProjection k N
  let g := universalMatrix k (Fin (N + 1))
  have : IsDomain R := Localization.Away.isDomain genericMatrix_det_ne_zero
  have : IsIntegral B := inferInstanceAs (IsIntegral (Spec (.of R)))
  have : IsAffine B := inferInstanceAs (IsAffine (Spec (.of R)))
  have : Algebra.FiniteType k R := localization_finiteType _
  have : LocallyOfFiniteType π :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact π := inferInstanceAs (QuasiCompact (Spec.map _))
  have hB : topologicalKrullDim B = (((N + 1)^2 : ℕ) : WithBot ℕ∞) := by
    simpa using (matrixParameter_dimension (k := k) (I := Fin (N + 1)))
  let f (j : J) := incidenceProjection A g iC (iY j)
  have hgood (j : J) :
      ∃ U : B.Opens, Nonempty U ∧ ∀ x : B, x ∈ U →
        topologicalKrullDim ((f j).fiber x) ≤ ChowCycleSpecs.dimBound ((d j : ℤ) + c - N) := by
    let M := movedSource A g iC
    have : IsClosedImmersion (pullback.fst M (iY j)) := inferInstance
    have : IsProper (pullback.snd (iC ≫ p) π) := inferInstance
    have : LocallyOfFiniteType (f j ≫ π) :=
      inferInstanceAs (LocallyOfFiniteType ((pullback.fst M (iY j) ≫ pullback.snd (iC ≫ p) π) ≫ π))
    have : QuasiCompact (f j ≫ π) :=
      inferInstanceAs (QuasiCompact ((pullback.fst M (iY j) ≫ pullback.snd (iC ≫ p) π) ≫ π))
    have hN : N ≤ (N + 1)^2 := by nlinarith
    have he : ((c + d j + ((N + 1)^2 - N) : ℕ) : ℤ) - ((N + 1)^2 : ℕ) =
        (d j : ℤ) + c - N := by
      push_cast [Nat.cast_sub hN]
      ring
    rw [← he]
    exact GenericFibreDimensionBound.genericFibreDimensionBound k _ B π (f j)
      (c + d j + ((N + 1)^2 - N)) ((N + 1)^2) hB
      (incidence_dimension A iC (iY j) c (d j) hc (hd j))
  choose U hU hF using hgood
  let W : B.Opens := ⨅ j, U j
  have hη : genericPoint B ∈ W := by
    change genericPoint B ∈ (W : Set B)
    rw [show (W : Set B) = ⋂ j, (U j : Set B) from Opens.coe_iInf U, Set.mem_iInter]
    intro j
    exact ((genericPoint_spec B).mem_open_set_iff (U j).isOpen).mpr
      ⟨(hU j).some.val, trivial, (hU j).some.property⟩
  let : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨x, hxW, hx⟩ := nonempty_inter_closedPoints
    (Z := (W : Set B)) ⟨genericPoint B, hη⟩ W.isOpen.isLocallyClosed
  let a := pointOfClosedPoint π x hx
  obtain ⟨e, he⟩ := spec_section_algHom a (pointOfClosedPoint_comp π x hx)
  refine ⟨Matrix.GeneralLinearGroup.map e.toRingHom g, fun j ↦ ?_⟩
  have hxj : x ∈ U j := (iInf_le U j) hxW
  exact proper_at_closed_parameter A g iC (iY j) x hx e he _
    (hF j x hxj)


end MatrixCharts


end Incidence

end

end SchemeFoundations.ProperProjectiveTranslate

universe v8_closure_38c9d0e46d31f61e_u0 v8_closure_38c9d0e46d31f61e_u1
theorem _root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_invertible_matrix_avoiding» : _root_.«Specs».«SchemeFoundations».«ProperProjectiveTranslate».«ExistsInvertibleMatrixAvoidingStatement».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1} :=
  @_root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_invertible_matrix_avoiding_conditional».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1}
theorem _root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_matrix_with_normalized_column» : _root_.«Specs».«SchemeFoundations».«ProperProjectiveTranslate».«ExistsMatrixWithNormalizedColumnStatement».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1} :=
  @_root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_matrix_with_normalized_column_conditional».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1}
theorem _root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_proper_translate» : _root_.«Specs».«SchemeFoundations».«ProperProjectiveTranslate».«ExistsProperTranslateStatement».{v8_closure_38c9d0e46d31f61e_u0} :=
  @_root_.«SchemeFoundations».«ProperProjectiveTranslate».«exists_proper_translate_conditional».{v8_closure_38c9d0e46d31f61e_u0}
noncomputable def _root_.«SchemeFoundations».«ProperProjectiveTranslate».«stabilizerMatrix» : _root_.«Specs».«SchemeFoundations».«ProperProjectiveTranslate».«StabilizerMatrixType».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1} :=
  @_root_.«SchemeFoundations».«ProperProjectiveTranslate».«stabilizerMatrix_conditional».{v8_closure_38c9d0e46d31f61e_u0, v8_closure_38c9d0e46d31f61e_u1}
theorem _root_.«SchemeFoundations».«ProperProjectiveTranslate».«stabilizer_dimension» : _root_.«Specs».«SchemeFoundations».«ProperProjectiveTranslate».«StabilizerDimensionStatement».{v8_closure_38c9d0e46d31f61e_u0} :=
  @_root_.«SchemeFoundations».«ProperProjectiveTranslate».«stabilizer_dimension_conditional».{v8_closure_38c9d0e46d31f61e_u0}

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MoritaProjectiveRestriction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MatrixCornerEquivalence
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MoritaKZero

/-! Morita invariance of the projective Grothendieck group. -/

noncomputable section

namespace KTheoryFoundations.Morita

open CategoryTheory CategoryTheory.Limits

universe uR uS vR vS

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]

-- The small class monoid is also represented by objects of the module category
-- in which the equivalence acts.
private theorem classSurjective : Function.Surjective
    (ProjectiveClass.of : FiniteProjective.{uR, max uR vR} R → ProjectiveClass R) := by
  intro a
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
  let Q : FiniteProjective.{uR, max uR vR} R :=
    ⟨ModuleCat.of Rᵐᵒᵖ (ULift.{vR} P.obj), inferInstance, inferInstance⟩
  exact ⟨Q, (ProjectiveClass.of_eq_iff Q P).mpr ⟨ULift.moduleEquiv⟩⟩

private def imageClass (F : FiniteProjective.{uR, max uR vR} R ⥤
    FiniteProjective.{uS, max uS vS} S) (a : ProjectiveClass R) : ProjectiveClass S :=
  ProjectiveClass.of (F.obj ((classSurjective a).choose))

private theorem imageClass_of (F : FiniteProjective.{uR, max uR vR} R ⥤
    FiniteProjective.{uS, max uS vS} S) (P : FiniteProjective.{uR, max uR vR} R) :
    imageClass F (ProjectiveClass.of P) = ProjectiveClass.of (F.obj P) := by
  let h := (classSurjective.{uR,vR} (ProjectiveClass.of P)).choose_spec
  obtain ⟨i⟩ := (ProjectiveClass.of_eq_iff_iso _ _).mp h
  exact (ProjectiveClass.of_eq_iff_iso _ _).mpr ⟨F.mapIso i⟩

private def classMap (F : FiniteProjective.{uR, max uR vR} R ⥤
    FiniteProjective.{uS, max uS vS} S) [F.Additive] : ProjectiveClass R →+ ProjectiveClass S where
  toFun := imageClass F
  map_zero' := by
    rw [← ProjectiveClass.of_zero R, imageClass_of, ← ProjectiveClass.of_zero S]
    exact (ProjectiveClass.of_eq_iff_iso _ _).mpr
      ⟨(F.map_isZero (FiniteProjective.zero_isZero R)).iso (FiniteProjective.zero_isZero S)⟩
  map_add' := by
    intro a b
    obtain ⟨P, rfl⟩ := classSurjective.{uR,vR} a
    obtain ⟨Q, rfl⟩ := classSurjective.{uR,vR} b
    rw [← ProjectiveClass.of_directSum, imageClass_of, imageClass_of, imageClass_of,
      ← ProjectiveClass.of_directSum]
    let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    let hF := isBinaryBilimitOfPreserves F (FiniteProjective.directSumBilimit P Q)
    exact (ProjectiveClass.of_eq_iff_iso _ _).mpr
      ⟨hF.isLimit.conePointUniqueUpToIso
        (FiniteProjective.directSumBilimit (F.obj P) (F.obj Q)).isLimit⟩

private def kZeroMap (F : FiniteProjective.{uR, max uR vR} R ⥤
    FiniteProjective.{uS, max uS vS} S) [F.Additive] : KZero R →+ KZero S :=
  MonoidCompletion.lift (KZero.ofClass.comp (classMap F))

private theorem kZeroMap_of (F : FiniteProjective.{uR, max uR vR} R ⥤
    FiniteProjective.{uS, max uS vS} S) [F.Additive] (P : FiniteProjective.{uR, max uR vR} R) :
    kZeroMap F (KZero.of P) = KZero.of (F.obj P) := by
  exact (DFunLike.congr_fun (MonoidCompletion.lift_comp_of (KZero.ofClass.comp (classMap F)))
    (ProjectiveClass.of P)).trans (congrArg KZero.ofClass (imageClass_of F P))

private theorem kZeroHom_ext (f g : KZero R →+ KZero S)
    (h : ∀ P : FiniteProjective.{uR, max uR vR} R, f (KZero.of P) = g (KZero.of P)) :
    f = g := by
  ext x
  obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
  obtain ⟨P, rfl⟩ := classSurjective.{uR,vR} a
  obtain ⟨Q, rfl⟩ := classSurjective.{uR,vR} b
  rw [MonoidCompletion.mk_eq_sub]
  change f (KZero.of P - KZero.of Q) = g (KZero.of P - KZero.of Q)
  rw [map_sub, map_sub, h P, h Q]

private theorem kZeroOfIso {P Q : FiniteProjective.{uR,vR} R} (i : P ≅ Q) :
    KZero.of P = KZero.of Q :=
  congrArg KZero.ofClass ((ProjectiveClass.of_eq_iff_iso P Q).mpr ⟨i⟩)

private theorem inverse_kZeroMap
    (e : FiniteProjective.{uR, max uR vR} R ≌ FiniteProjective.{uS, max uS vS} S)
    [e.functor.Additive] [e.inverse.Additive] :
    Function.LeftInverse (kZeroMap e.inverse) (kZeroMap e.functor) := by
  have h : (kZeroMap e.inverse).comp (kZeroMap e.functor) = AddMonoidHom.id (KZero R) := by
    apply kZeroHom_ext.{uR,uR,vR}
    intro P
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, kZeroMap_of]
    exact kZeroOfIso (e.unitIso.app P).symm
  exact DFunLike.congr_fun h

private def kZeroEquivalence
    (e : FiniteProjective.{uR, max uR vR} R ≌ FiniteProjective.{uS, max uS vS} S)
    [e.functor.Additive] [e.inverse.Additive] : KZero R ≃+ KZero S where
  toFun := kZeroMap e.functor
  invFun := kZeroMap e.inverse
  left_inv := inverse_kZeroMap e
  right_inv := by
    let : e.symm.functor.Additive := show e.inverse.Additive from inferInstance
    let : e.symm.inverse.Additive := show e.functor.Additive from inferInstance
    exact inverse_kZeroMap e.symm
  map_add' := map_add (kZeroMap e.functor)

/-- The Morita isomorphism is uniquely determined by its action on projective classes. -/
theorem inducesKZeroEquivalence : Specs.Morita.InducesKZeroEquivalence.{uR,uS,vR,vS} := by
  intro R S _ _ e
  obtain ⟨e', hF, hG, hfun, _⟩ := restrictsToFiniteProjectives e
  let φ := kZeroEquivalence e'
  have obj_eq (P : FiniteProjective.{uR, max uR vR} R) :
      (e'.functor.obj P).obj = e.functor.obj P.obj :=
    congrArg (fun F => F.obj P) hfun
  have hφ : Specs.Morita.IsInduced e φ := by
    intro P Q hQ
    obtain ⟨i⟩ := hQ
    change kZeroMap e'.functor (KZero.of P) = KZero.of Q
    rw [kZeroMap_of]
    exact kZeroOfIso (ObjectProperty.isoMk (IsFiniteProjective S) (eqToIso (obj_eq P) ≪≫ i))
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  apply AddEquiv.ext
  have h : ψ.toAddMonoidHom = φ.toAddMonoidHom := by
    apply kZeroHom_ext.{uR,uS,vR}
    intro P
    have hi := Nonempty.intro ((eqToIso (obj_eq P)).symm)
    exact (hψ P (e'.functor.obj P) hi).trans (hφ P (e'.functor.obj P) hi).symm
  intro x
  change ψ.toAddMonoidHom x = φ.toAddMonoidHom x
  exact DFunLike.congr_fun h x

/-- For the matrix corner isomorphism, the free class goes to the class of free columns. -/
theorem matrixKZeroEquivalence : Specs.Morita.MatrixKZeroEquivalence.{uR} := by
  intro R _ n _
  obtain ⟨φ, hφ, _⟩ := inducesKZeroEquivalence (MatrixCorner.equivalence.{uR,uR} R n)
  refine ⟨φ, hφ, ?_⟩
  change φ (KZero.freeClass (Specs.MatrixCorner.MatrixRing R n)) =
    KZero.of (FiniteProjective.freeColumns R n)
  rw [KZero.freeClass_eq_regular]
  obtain ⟨i, _⟩ := MatrixCorner.regularImage R n
  exact hφ (KZero.regularModule _) (FiniteProjective.freeColumns R n) ⟨i⟩

end KTheoryFoundations.Morita

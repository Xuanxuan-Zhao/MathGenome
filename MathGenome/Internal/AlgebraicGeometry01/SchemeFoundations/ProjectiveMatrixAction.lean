import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMatrixAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

universe u v w

namespace SchemeFoundations.ProjectiveMatrixAction

open _root_.Specs.SchemeFoundations.ProjectiveMatrixAction hiding
  matrixSubstitution matrixSubstitution_one matrixSubstitution_mul matrixSubstitution_map
  matrixSubstitution_homogeneous polynomialProjTranslation polynomialCoefficientMap
open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace
  (StandardCharts projectiveSpace PolynomialPieces grading affineProj ratio)
open _root_.Specs.SchemeFoundations.RelativeProj
open MvPolynomial HomogeneousLocalization Graded HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

open private projMap_of_identity matrixGradedSubstitution_irrelevant
  from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMatrixAction
open private projMap_congr chart_structure from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
open private polynomialCoefficientMap_irrelevant from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMatrixAction

section Polynomial

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
abbrev matrixSubstitution (M : Matrix I I R) : MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.matrixSubstitution M

abbrev polynomialProjTranslation (g : Matrix.GeneralLinearGroup I R) :
    Proj (PolynomialGrading (I := I) (R := R)) ≅ Proj (PolynomialGrading (I := I) (R := R)) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.polynomialProjTranslation g

theorem matrixSubstitution_one : MatrixSubstitutionOneType (I := I) (R := R) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.matrixSubstitution_one

omit [DecidableEq I] in
theorem matrixSubstitution_mul : MatrixSubstitutionMulType (I := I) (R := R) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.matrixSubstitution_mul

omit [DecidableEq I] in
theorem matrixSubstitution_map : MatrixSubstitutionMapType (I := I) (R := R) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.matrixSubstitution_map

omit [DecidableEq I] in
theorem matrixSubstitution_homogeneous : MatrixSubstitutionHomogeneousType (I := I) (R := R) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.matrixSubstitution_homogeneous

theorem polynomialProjTranslation_one : PolynomialProjTranslationOneType (I := I) (R := R) := by
  unfold PolynomialProjTranslationOneType
  change Proj.map (matrixGradedSubstitution (1 : Matrix I I R)) _ = _
  apply projMap_of_identity
  apply GradedRingHom.ext
  intro p
  exact DFunLike.congr_fun (matrixSubstitution_one (I := I) (R := R)) p

theorem polynomialProjTranslation_mul : PolynomialProjTranslationMulType (I := I) (R := R) := by
  intro g h
  change Proj.map (matrixGradedSubstitution (g.val * h.val)) _ =
    Proj.map (matrixGradedSubstitution h.val) _ ≫ Proj.map (matrixGradedSubstitution g.val) _
  rw [← Proj.map_comp]
  apply projMap_congr
  apply GradedRingHom.ext
  intro p
  exact DFunLike.congr_fun (matrixSubstitution_mul g.val h.val) p

end Polynomial

section Coefficients

variable {I : Type v} {R S : Type (max v w)} [CommRing R] [CommRing S]

abbrev polynomialCoefficientMap (e : R →+* S) :
    PolynomialGrading (I := I) (R := R) →+*ᵍ PolynomialGrading (I := I) (R := S) :=
  _root_.Specs.SchemeFoundations.ProjectiveMatrixAction.polynomialCoefficientMap e

set_option backward.isDefEq.respectTransparency false in
theorem polynomialProjTranslation_over {I : Type v} {R : Type (max v w)}
    [CommRing R] [Fintype I] [DecidableEq I] (g : Matrix.GeneralLinearGroup I R) :
    (polynomialProjTranslation g).hom ≫
        _root_.Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
          (PolynomialGrading (I := I) (R := R)) =
      _root_.Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
        (PolynomialGrading (I := I) (R := R)) := by
  let G := PolynomialGrading (I := I) (R := R)
  let f := matrixGradedSubstitution g.val
  let hf := matrixGradedSubstitution_irrelevant g
  let p := _root_.Specs.SchemeFoundations.ProjAffineBaseChange.structureMap G
  change Proj.map f hf ≫ p = p
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s ↦ ?_
  change (Proj.affineOpenCover G).I₀ at s
  change Proj.awayι G (f s.2) _ s.1.2 ≫ Proj.map f hf ≫ p =
    Proj.awayι G (f s.2) _ s.1.2 ≫ p
  rw [Proj.awayι_comp_map_assoc f hf s.1.2 s.2.1 s.2.2 p, chart_structure, chart_structure,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let z := _root_.Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero G r
  change HomogeneousLocalization.Away.map f s.2
    (HomogeneousLocalization.mk ⟨0, z, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, z, 1, one_mem _⟩
  rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk]
  change Localization.mk (matrixSubstitution g.val (MvPolynomial.C r)) _ =
    Localization.mk (MvPolynomial.C r) _
  rw [show matrixSubstitution g.val (MvPolynomial.C r) = MvPolynomial.C r by
    exact MvPolynomial.aeval_C _ _]
  congr 1
  apply Subtype.ext
  exact map_one f



theorem polynomialProjTranslation_natural [Fintype I] [DecidableEq I] :
    PolynomialProjTranslationNaturalType (I := I) (R := R) (S := S) := by
  intro e g
  change Proj.map (polynomialCoefficientMap e) _ ≫ Proj.map (matrixGradedSubstitution g.val) _ =
    Proj.map (matrixGradedSubstitution (Matrix.GeneralLinearGroup.map e g).val) _ ≫ Proj.map (polynomialCoefficientMap e) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  exact projMap_congr (GradedRingHom.ext fun P => matrixSubstitution_map e g.val P) _ _

private theorem polynomialBaseChange_comp {T : Type (max v w)} [CommRing T]
    (a : R →+* S) (b : S →+* T) :
    polynomialBaseChange (I := I) b ≫ polynomialBaseChange a =
      polynomialBaseChange (b.comp a) := by
  unfold polynomialBaseChange
  rw [← Proj.map_comp]
  exact projMap_congr (GradedRingHom.ext fun x => MvPolynomial.map_map _ _ x) _ _

private theorem polynomialBaseChange_id :
    polynomialBaseChange (I := I) (RingHom.id R) = 𝟙 _ := by
  have h : polynomialCoefficientMap (I := I) (RingHom.id R) = GradedRingHom.id _ :=
    GradedRingHom.ext MvPolynomial.map_id
  change Proj.map (polynomialCoefficientMap (RingHom.id R)) _ = _
  exact (projMap_congr h _ (by simp)).trans Proj.map_id

end Coefficients

section Canonical

open private topAffine affineProjFromTop projectiveIsoOfTop projIsoOfGradedInverse
  chart_affineRatio fractionSection map_fractionSection fractionSection_unitOpen
  appLE_of_hom_eq appLE_top_injective map_structureMap
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private abbrev PolynomialProj (R : Type u) [CommRing R] (N : ℕ) :=
  Proj (PolynomialGrading (I := Fin (N + 1)) (R := R))

private abbrev polynomialProjection (R : Type u) [CommRing R] (N : ℕ) :
    PolynomialProj R N ⟶ Spec (.of R) :=
  _root_.Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
    (PolynomialGrading (I := Fin (N + 1)) (R := R))

/-- The top affine comparison determined by the gluing in the given standard charts. -/
private def toCanonical {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) :
    PolynomialProj R N ≅ Projective R N :=
  (Over.forget _).mapIso (projectiveIsoOfTop D.gluing)

private theorem toCanonical_over {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) :
    (toCanonical D).hom ≫ projectiveProjection R N = polynomialProjection R N :=
  Over.w (projectiveIsoOfTop D.gluing).hom

private theorem toCanonical_hom {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) :
    (toCanonical D).hom =
      (affineProjFromTop (Classical.choice D.pieces)).hom ≫ D.gluing.ι.app (topAffine _) := rfl

private theorem coefficient_over {R S : Type u} [CommRing R] [CommRing S]
    {N : ℕ} (e : R →+* S) :
    polynomialBaseChange (I := Fin (N + 1)) e ≫ polynomialProjection R N =
      polynomialProjection S N ≫ specMap e := by
  exact map_structureMap _ _ e (MvPolynomial.map_C e)

open private polynomialProj_comparison polynomialSectionMap polynomialSectionMap_onPair
  projectiveSpace_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

set_option backward.isDefEq.respectTransparency false in
private theorem topComparison_hom {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) :
    let B := (Classical.choice D.pieces).algebra
    let U := topAffine (CommRingCat.of R)
    ∃ (f : B.grading U.1 →+*ᵍ grading R N)
      (hf : irrelevant (grading R N) ≤ (irrelevant (B.grading U.1)).map f),
      (∀ x, f x = MvPolynomial.map (Scheme.ΓSpecIso (.of R)).hom.hom x) ∧
      (affineProjFromTop (Classical.choice D.pieces)).hom = Proj.map f hf := by
  unfold affineProjFromTop
  dsimp only [projIsoOfGradedInverse]
  exact ⟨_, _, fun _ => rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem toCanonical_preimage {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) (i : Fin (N + 1)) :
    (toCanonical D).hom ⁻¹ᵁ D.opens i = Proj.basicOpen (grading R N) (X i) := by
  rw [toCanonical_hom]
  change (affineProjFromTop (Classical.choice D.pieces)).hom ⁻¹ᵁ
    (D.gluing.ι.app (topAffine _) ⁻¹ᵁ D.opens i) = _
  obtain ⟨φ, hφ, hφapp, h⟩ := topComparison_hom D
  rw [D.localOpen, h, Proj.map_preimage_basicOpen, hφapp, MvPolynomial.map_X]

set_option backward.isDefEq.respectTransparency false in
private theorem coefficient_comparison {R S : Type u} [CommRing R] [CommRing S]
    {N : ℕ} (D : StandardCharts (Spec (.of R)) N) (E : StandardCharts (Spec (.of S)) N)
    (e : R →+* S) :
    IsPullback (polynomialBaseChange (I := Fin (N + 1)) e ≫ (toCanonical D).hom)
      (polynomialProjection S N) (projectiveProjection R N) (specMap e) := by
  let U := topAffine (CommRingCat.of R)
  let V := topAffine (CommRingCat.of S)
  let f := specMap e
  have hV : V.1 ≤ f ⁻¹ᵁ U.1 := by simp [U, V]
  obtain ⟨g, ⟨hg, hpb⟩, _⟩ :=
    polynomialProj_comparison f N D.pieces E.pieces D.gluing E.gluing
      (projectiveSpace_eq D.pieces) (projectiveSpace_eq E.pieces)
  obtain ⟨hk, heq⟩ := hg U V hV
  obtain ⟨φD, hD, hDapp, hDeq⟩ := topComparison_hom D
  obtain ⟨φE, hE, hEapp, hEeq⟩ := topComparison_hom E
  let ψ := (polynomialSectionMap f (Classical.choice D.pieces) (Classical.choice E.pieces)).onPair hV
  have hring :
      (Scheme.ΓSpecIso (.of S)).hom.hom.comp f.appTop.hom =
        e.comp (Scheme.ΓSpecIso (.of R)).hom.hom := by
    exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))
  have hmaps : Proj.map φE hE ≫ Proj.map ψ hk =
      polynomialBaseChange (I := Fin (N + 1)) e ≫ Proj.map φD hD := by
    unfold polynomialBaseChange
    rw [← Proj.map_comp, ← Proj.map_comp]
    apply projMap_congr
    apply GradedRingHom.ext
    intro x
    change φE (ψ x) = polynomialCoefficientMap e (φD x)
    rw [hEapp, hDapp]
    have hψ : ψ x = MvPolynomial.map (f.appTop.hom) x := by
      dsimp only [ψ]
      rw [polynomialSectionMap_onPair]
      change MvPolynomial.map (f.appLE ⊤ ⊤ _).hom x = MvPolynomial.map (f.appTop.hom) x
      rw [show f.appLE ⊤ ⊤ le_top = f.appTop from Scheme.Hom.appLE_eq_app f]
    rw [hψ]
    change MvPolynomial.map _ (MvPolynomial.map _ x) = MvPolynomial.map e (MvPolynomial.map _ x)
    rw [MvPolynomial.map_map, MvPolynomial.map_map, hring]
  have hg' : (toCanonical E).hom ≫ g =
      polynomialBaseChange (I := Fin (N + 1)) e ≫ (toCanonical D).hom := by
    rw [toCanonical_hom E, toCanonical_hom D, hEeq, hDeq, Category.assoc, heq,
      ← Category.assoc, hmaps, Category.assoc]
  refine hpb.of_iso' (toCanonical E) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa using hg'
  · simpa using toCanonical_over E
  · simp
  · simp [f]

section Families

variable {k : Type u} [Field k] {N : ℕ} (D : StandardCharts (Spec (.of k)) N)
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private def coefficientProjection (R : Type u) [CommRing R] [Algebra k R] :
    PolynomialProj R N ⟶ Projective k N :=
  polynomialBaseChange (I := Fin (N + 1)) (algebraMap k R) ≫ (toCanonical D).hom

private theorem familyPullback :
    IsPullback (coefficientProjection D R) (polynomialProjection R N)
      (projectiveProjection k N) (scalarMap k R) := by
  obtain ⟨E⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of R)) N
  exact coefficient_comparison D E (algebraMap k R)

private def familyIso : Family k N R ≅ PolynomialProj R N :=
  (familyPullback (R := R) D).isoPullback.symm

private theorem familyIso_hom_first :
    (familyIso (R := R) D).hom ≫ coefficientProjection D R = first k N R :=
  (familyPullback (R := R) D).isoPullback_inv_fst

private theorem familyIso_hom_second :
    (familyIso (R := R) D).hom ≫ polynomialProjection R N = second k N R :=
  (familyPullback (R := R) D).isoPullback_inv_snd

private theorem familyIso_inv_first :
    (familyIso (R := R) D).inv ≫ first k N R = coefficientProjection D R :=
  (familyPullback (R := R) D).isoPullback_hom_fst

private theorem familyIso_inv_second :
    (familyIso (R := R) D).inv ≫ second k N R = polynomialProjection R N :=
  (familyPullback (R := R) D).isoPullback_hom_snd

private theorem coefficientProjection_comp (e : R →ₐ[k] S) :
    polynomialBaseChange (I := Fin (N + 1)) e.toRingHom ≫ coefficientProjection D R =
      coefficientProjection D S := by
  unfold coefficientProjection
  rw [← Category.assoc, polynomialBaseChange_comp]
  congr 2
  exact RingHom.ext e.commutes

private theorem familyIso_natural (e : R →ₐ[k] S) :
    familyMap e ≫ (familyIso (R := R) D).hom =
      (familyIso (R := S) D).hom ≫ polynomialBaseChange (I := Fin (N + 1)) e.toRingHom := by
  apply (familyPullback (R := R) D).hom_ext
  · simp only [Category.assoc, familyIso_hom_first, coefficientProjection_comp]
    simp [familyMap, first]
  · rw [Category.assoc, Category.assoc, familyIso_hom_second D, coefficient_over,
      ← Category.assoc, familyIso_hom_second D]
    simp [familyMap, second]

private def familyAction (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    Family k N R ≅ Family k N R :=
  familyIso D ≪≫ polynomialProjTranslation G ≪≫ (familyIso D).symm

private theorem familyAction_over (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    (familyAction D G).hom ≫ second k N R = second k N R := by
  change (familyIso D).hom ≫ (polynomialProjTranslation G).hom ≫
    (familyIso D).inv ≫ second k N R = _
  rw [familyIso_inv_second, polynomialProjTranslation_over, familyIso_hom_second]

private theorem familyAction_one :
    (familyAction D (1 : Matrix.GeneralLinearGroup (Fin (N + 1)) R)).hom = 𝟙 _ := by
  have h : (polynomialProjTranslation (1 : Matrix.GeneralLinearGroup (Fin (N + 1)) R)).hom =
      𝟙 _ := polynomialProjTranslation_one
  simp only [familyAction, Iso.trans_hom, Iso.symm_hom, h, Category.id_comp, Iso.hom_inv_id]

private theorem familyAction_mul (G H : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    (familyAction D (G * H)).hom = (familyAction D H).hom ≫ (familyAction D G).hom := by
  have h : (polynomialProjTranslation (G * H)).hom =
      (polynomialProjTranslation H).hom ≫ (polynomialProjTranslation G).hom :=
    polynomialProjTranslation_mul G H
  simp only [familyAction, Iso.trans_hom, Iso.symm_hom, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem familyAction_natural (e : R →ₐ[k] S)
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    familyMap e ≫ (familyAction D G).hom =
      (familyAction D (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom ≫ familyMap e := by
  apply (cancel_mono (familyIso (R := R) D).hom).1
  simp only [familyAction, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [familyIso_natural D e, Iso.inv_hom_id_assoc, ← Category.assoc, familyIso_natural D e,
    Category.assoc, polynomialProjTranslation_natural]

private def groundAction (G : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    Projective k N ≅ Projective k N :=
  (toCanonical D).symm ≪≫ polynomialProjTranslation G ≪≫ toCanonical D

private theorem groundAction_over (G : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (groundAction D G).hom ≫ projectiveProjection k N = projectiveProjection k N := by
  change (toCanonical D).inv ≫ (polynomialProjTranslation G).hom ≫
    (toCanonical D).hom ≫ projectiveProjection k N = _
  rw [toCanonical_over, polynomialProjTranslation_over]
  change (toCanonical D).inv ≫ polynomialProjection k N = _
  rw [← toCanonical_over D, Iso.inv_hom_id_assoc]

private theorem fibreInclusion_polynomial (e : R →ₐ[k] k) :
    fibreInclusion (N := N) e ≫ (familyIso (R := R) D).hom =
      (toCanonical D).inv ≫ polynomialBaseChange (I := Fin (N + 1)) e.toRingHom := by
  apply (familyPullback (R := R) D).hom_ext
  · have h : e.toRingHom.comp (algebraMap k R) = RingHom.id k := RingHom.ext e.commutes
    rw [Category.assoc, familyIso_hom_first D, Category.assoc]
    unfold coefficientProjection
    rw [← Category.assoc (polynomialBaseChange e.toRingHom), polynomialBaseChange_comp, h,
      polynomialBaseChange_id, Category.id_comp, Iso.inv_hom_id]
    simp [fibreInclusion, first]
  · rw [Category.assoc, familyIso_hom_second D, Category.assoc, coefficient_over]
    rw [← Category.assoc _ (polynomialProjection k N), ← toCanonical_over D, Iso.inv_hom_id_assoc]
    simp [fibreInclusion, second]

private theorem familyAction_fibre (e : R →ₐ[k] k)
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    fibreInclusion e ≫ (familyAction D G).hom ≫ first k N R =
      (groundAction D (Matrix.GeneralLinearGroup.map e.toRingHom G)).hom := by
  have h : e.toRingHom.comp (algebraMap k R) = RingHom.id k := RingHom.ext e.commutes
  simp only [familyAction, groundAction, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    familyIso_inv_first, coefficientProjection]
  rw [← Category.assoc (fibreInclusion e), fibreInclusion_polynomial D e,
    Category.assoc, ← Category.assoc (polynomialBaseChange e.toRingHom),
    polynomialProjTranslation_natural, Category.assoc, ← Category.assoc (polynomialBaseChange e.toRingHom),
    polynomialBaseChange_comp, h, polynomialBaseChange_id, Category.id_comp]

end Families

private abbrev variableOpen {R : Type u} [CommRing R] {N : ℕ} (i : Fin (N + 1)) :
    (PolynomialProj R N).Opens :=
  Proj.basicOpen (grading R N) (X i)

private abbrev variableRatio {R : Type u} [CommRing R] {N : ℕ} (i j : Fin (N + 1)) :
    Γ(PolynomialProj R N, variableOpen i) :=
  fractionSection (G := grading R N) (isHomogeneous_X R i) (isHomogeneous_X R j)

set_option backward.isDefEq.respectTransparency false in
private theorem toCanonical_ratio {R : Type u} [CommRing R] {N : ℕ}
    (D : StandardCharts (Spec (.of R)) N) (i j : Fin (N + 1))
    (h : variableOpen (R := R) i ≤ (toCanonical D).hom ⁻¹ᵁ D.opens i) :
    (toCanonical D).hom.appLE _ _ h (D.coord i j) = variableRatio i j := by
  let U := topAffine (CommRingCat.of R)
  let B := (Classical.choice D.pieces).algebra
  let := B.graded U.1
  let m := D.gluing.ι.app U
  obtain ⟨f, hf, hfapp, hfeq⟩ := topComparison_hom D
  have hx (l : Fin (N + 1)) : f (X l) = X l := (hfapp _).trans (MvPolynomial.map_X _ _)
  have h₁ : variableOpen (R := R) i ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen (B.grading U.1) (X i) := by
    rw [Proj.map_preimage_basicOpen, hx]
  have h₂ : Proj.basicOpen (B.grading U.1) (X i) ≤ m ⁻¹ᵁ D.opens i :=
    (D.localOpen U i).ge
  have eq : (toCanonical D).hom = Proj.map f hf ≫ m := by
    rw [toCanonical_hom, hfeq]
  rw [appLE_of_hom_eq eq h (h₁.trans ((Proj.map f hf).preimage_mono h₂))]
  have hcoord : m.appLE (D.opens i) (Proj.basicOpen (B.grading U.1) (X i)) h₂ (D.coord i j) =
      fractionSection (G := B.grading U.1) (isHomogeneous_X _ i) (isHomogeneous_X _ j) :=
    chart_affineRatio D U i j h₂
  rw [← Scheme.Hom.appLE_comp_appLE (Proj.map f hf) m _ _ _ h₂ h₁,
    CommRingCat.comp_apply]
  exact (congrArg (fun s => (Proj.map f hf).appLE _ _ h₁ s) hcoord).trans
    (map_fractionSection f hf (isHomogeneous_X _ i) (isHomogeneous_X _ j)
      (hx i) (hx j) (isHomogeneous_X _ i) (isHomogeneous_X _ j) h₁)

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientProjection_preimage {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {N : ℕ} (D : StandardCharts (Spec (.of k)) N) (i : Fin (N + 1)) :
    coefficientProjection D R ⁻¹ᵁ D.opens i = variableOpen (R := R) i := by
  change polynomialBaseChange (algebraMap k R) ⁻¹ᵁ ((toCanonical D).hom ⁻¹ᵁ D.opens i) = _
  rw [toCanonical_preimage, polynomialBaseChange, Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen (grading R N)) (MvPolynomial.map_X (algebraMap k R) i)

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientProjection_ratio {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {N : ℕ} (D : StandardCharts (Spec (.of k)) N) (i j : Fin (N + 1))
    (h : variableOpen (R := R) i ≤ coefficientProjection D R ⁻¹ᵁ D.opens i) :
    (coefficientProjection D R).appLE _ _ h (D.coord i j) = variableRatio i j := by
  let f := polynomialCoefficientMap (I := Fin (N + 1)) (algebraMap k R)
  let hf := polynomialCoefficientMap_irrelevant (I := Fin (N + 1)) (algebraMap k R)
  have hx (l : Fin (N + 1)) : f (X l) = X l := MvPolynomial.map_X _ _
  have h₁ : variableOpen (R := R) i ≤ Proj.map f hf ⁻¹ᵁ variableOpen (R := k) i := by
    change _ ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen (grading k N) (X i)
    rw [Proj.map_preimage_basicOpen, hx]
  change (Proj.map f hf ≫ (toCanonical D).hom).appLE _ _ h (D.coord i j) = _
  rw [← Scheme.Hom.appLE_comp_appLE (Proj.map f hf) (toCanonical D).hom _ _ _
    (toCanonical_preimage D i).ge h₁, CommRingCat.comp_apply, toCanonical_ratio]
  exact map_fractionSection f hf (isHomogeneous_X _ i) (isHomogeneous_X _ j)
    (hx i) (hx j) (isHomogeneous_X _ i) (isHomogeneous_X _ j) h₁

section FractionEquations

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {G : ℕ → σ} [GradedRing G]

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_fractionSection {x y z : A} (hx : x ∈ G 1) (hy : y ∈ G 1)
    (hz : z ∈ G 1) {w : A} (hw : w = x * y) :
    (Proj G).presheaf.map (homOfLE (Proj.basicOpen_mono G _ _ ⟨y, hw⟩)).op
        (fractionSection hx hz) =
      Proj.awayToSection G w (awayMap G hy hw (Away.mk G hx 1 z hz)) := by
  exact (congrArg (fun a : CommRingCat.of (Away G x) ⟶ _ => a (Away.mk G hx 1 z hz))
    (Proj.awayMap_awayToSection G hy hw)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fractionSection_mul_cross {x y z : A}
    (hx : x ∈ G 1) (hy : y ∈ G 1) (hz : z ∈ G 1) :
    let W := Proj.basicOpen G x ⊓ Proj.basicOpen G y
    let resX := (Proj G).presheaf.map (homOfLE (show W ≤ Proj.basicOpen G x from inf_le_left)).op
    let resY := (Proj G).presheaf.map (homOfLE (show W ≤ Proj.basicOpen G y from inf_le_right)).op
    resY (fractionSection hy hz) * resX (fractionSection hx hy) = resX (fractionSection hx hz) := by
  dsimp only
  have e := Proj.basicOpen_mul G x y
  have h : (Proj G).presheaf.map
      (homOfLE (Proj.basicOpen_mono G _ _ ⟨x, mul_comm x y⟩)).op (fractionSection hy hz) *
      (Proj G).presheaf.map
        (homOfLE (Proj.basicOpen_mono G _ _ ⟨y, rfl⟩)).op (fractionSection hx hy) =
      (Proj G).presheaf.map
        (homOfLE (Proj.basicOpen_mono G _ _ ⟨y, rfl⟩)).op (fractionSection hx hz) := by
    rw [restrict_fractionSection hy hx hz (mul_comm x y),
      restrict_fractionSection hx hy hy rfl, restrict_fractionSection hx hy hz rfl, ← map_mul]
    apply congrArg (fun a => Proj.awayToSection G (x * y) a)
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, awayMap_mk, Away.val_mk, pow_one, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]; ring⟩
  let r := (Proj G).presheaf.map (homOfLE e.le).op
  have : IsIso (homOfLE e.le) := by
    rw [show homOfLE e.le = eqToHom e from Subsingleton.elim _ _]
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso r).injective
  change r (_ * _) = r _
  simp only [map_mul, r, ← CommRingCat.comp_apply, ← Functor.map_comp]
  exact h

end FractionEquations

section Coordinates

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {N : ℕ}
variable (D : StandardCharts (Spec (.of k)) N)

private def scalarFraction (i : Fin (N + 1)) (r : R) : Away (grading R N) (X i) :=
  HomogeneousLocalization.mk ⟨0, ⟨C r, isHomogeneous_C _ _⟩, 1, one_mem _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialProjection_scalar (i : Fin (N + 1)) (r : R) :
    (polynomialProjection R N).appLE ⊤ (variableOpen i) le_top
        ((Scheme.ΓSpecIso (.of R)).inv r) =
      Proj.awayToSection (grading R N) (X i) (scalarFraction i r) := by
  let p := polynomialProjection R N
  let U := variableOpen (R := R) i
  let m := Proj.awayι (grading R N) (X i) (isHomogeneous_X R i) Nat.one_pos
  have hm : ⊤ ≤ m ⁻¹ᵁ U := by
    intro y _
    exact (Proj.opensRange_awayι _ _ _ _).le ⟨y, rfl⟩
  apply appLE_top_injective m (Proj.opensRange_awayι _ _ _ _) hm
  have hmp : p.appLE ⊤ U le_top ≫ m.appLE U ⊤ hm = (m ≫ p).appTop :=
    (Scheme.Hom.appLE_comp_appLE m p _ _ _ le_top hm).trans
      (Scheme.Hom.appLE_eq_app (m ≫ p))
  have hsec : m.appLE U ⊤ hm (Proj.awayToSection (grading R N) (X i) (scalarFraction i r)) =
      (Scheme.ΓSpecIso _).inv (scalarFraction i r) := by
    let e := Proj.basicOpenIsoSpec (grading R N) (X i) (isHomogeneous_X R i) Nat.one_pos
    change (e.inv ≫ U.ι).appLE U ⊤ hm _ = _
    have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    have ht : e.inv.appLE ⊤ ⊤ (by simp) = e.inv.appTop :=
      Scheme.Hom.appLE_eq_app e.inv
    rw [← Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤ (by simp) (by simp), ht, hι]
    have happ : e.hom.appTop =
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (grading R N) (X i) ≫ U.topIso.inv :=
      Proj.basicOpenToSpec_app_top (grading R N) (X i)
    have eq : Proj.awayToSection (grading R N) (X i) ≫ U.topIso.inv ≫ e.inv.appTop =
        (Scheme.ΓSpecIso _).inv := by
      calc
        _ = (Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ e.inv.appTop := by rw [happ]; simp
        _ = _ := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp
    exact congrArg (fun a : CommRingCat.of (Away (grading R N) (X i)) ⟶ _ =>
      a (scalarFraction i r)) eq
  rw [hsec]
  change m.appLE U ⊤ hm (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv r)) = _
  rw [← CommRingCat.comp_apply, hmp]
  rw [show m ≫ p = _ from chart_structure (grading R N) (isHomogeneous_X R i) Nat.one_pos]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

private def transformed (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (j : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) R :=
  matrixGradedSubstitution G.val (X j)

private theorem transformed_mem (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (j : Fin (N + 1)) : transformed G j ∈ grading R N 1 :=
  (matrixGradedSubstitution G.val).map_mem (isHomogeneous_X R j)

private theorem transformed_eq (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (j : Fin (N + 1)) :
    transformed G j = ∑ l, C (G.val j l) * X l :=
  aeval_X _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fractionSection_transformed (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (i j : Fin (N + 1)) :
    (∑ l, (polynomialProjection R N).appLE ⊤ (variableOpen i) le_top
        ((Scheme.ΓSpecIso (.of R)).inv (G.val j l)) * variableRatio i l) =
      fractionSection (G := grading R N) (isHomogeneous_X R i) (transformed_mem G j) := by
  have hs (l : Fin (N + 1)) := polynomialProjection_scalar i (G.val j l)
  simp only [hs, variableRatio, fractionSection, ← map_mul, ← map_sum]
  apply congrArg (fun a => Proj.awayToSection (grading R N) (X i) a)
  apply HomogeneousLocalization.val_injective
  rw [← HomogeneousLocalization.algebraMap_apply, map_sum]
  simp only [HomogeneousLocalization.algebraMap_apply]
  simp only [HomogeneousLocalization.val_mul,
    scalarFraction, HomogeneousLocalization.val_mk, Away.val_mk, pow_one,
    Localization.mk_mul, transformed_eq, Localization.mk_sum]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  apply Subtype.ext
  simp

private theorem transformed_preimage (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (j : Fin (N + 1)) :
    ((polynomialProjTranslation G).hom ≫ coefficientProjection D R) ⁻¹ᵁ D.opens j =
      Proj.basicOpen (grading R N) (transformed G j) := by
  change (polynomialProjTranslation G).hom ⁻¹ᵁ (coefficientProjection D R ⁻¹ᵁ D.opens j) = _
  rw [coefficientProjection_preimage]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transformed_ratio (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R)
    (j l : Fin (N + 1))
    (h : Proj.basicOpen (grading R N) (transformed G j) ≤
      ((polynomialProjTranslation G).hom ≫ coefficientProjection D R) ⁻¹ᵁ D.opens j) :
    ((polynomialProjTranslation G).hom ≫ coefficientProjection D R).appLE _ _ h (D.coord j l) =
      fractionSection (transformed_mem G j) (transformed_mem G l) := by
  have h₁ : Proj.basicOpen (grading R N) (transformed G j) ≤
      (polynomialProjTranslation G).hom ⁻¹ᵁ variableOpen (R := R) j := le_rfl
  rw [← Scheme.Hom.appLE_comp_appLE (polynomialProjTranslation G).hom (coefficientProjection D R)
    _ _ _ (coefficientProjection_preimage D j).ge h₁, CommRingCat.comp_apply,
    coefficientProjection_ratio]
  exact map_fractionSection (matrixGradedSubstitution G.val)
    (matrixGradedSubstitution_irrelevant G) (isHomogeneous_X R j) (isHomogeneous_X R l)
    rfl rfl (transformed_mem G j) (transformed_mem G l) h₁

private theorem appLE_restrict_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : X.Opens} {O : Y.Opens} (h : V ≤ U) (hU : U ≤ f ⁻¹ᵁ O) (a : Γ(Y, O)) :
    X.presheaf.map (homOfLE h).op (f.appLE O U hU a) = f.appLE O V (h.trans hU) a :=
  congrArg (fun g : Γ(Y, O) ⟶ Γ(X, V) => g a) (f.appLE_map hU (homOfLE h).op)

set_option backward.isDefEq.respectTransparency false in
private theorem action_coordinates_pullback {Y : Scheme.{u}} (t : Y ⟶ PolynomialProj R N)
    (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    IsMatrixAction D (t ≫ coefficientProjection D R)
      (t ≫ (polynomialProjTranslation G).hom ≫ coefficientProjection D R)
      (G.val.map fun r => (t ≫ polynomialProjection R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
  intro i j
  dsimp only
  let q := coefficientProjection D R
  let a := (polynomialProjTranslation G).hom ≫ q
  let I := variableOpen (R := R) i
  let J := Proj.basicOpen (grading R N) (transformed G j)
  let U := (t ≫ q) ⁻¹ᵁ D.opens i
  let W := U ⊓ (t ≫ a) ⁻¹ᵁ D.opens j
  have hI : I ≤ q ⁻¹ᵁ D.opens i := (coefficientProjection_preimage D i).ge
  have hJ : J ≤ a ⁻¹ᵁ D.opens j := (transformed_preimage D G j).ge
  have hu : U = t ⁻¹ᵁ I := congrArg (fun O => t ⁻¹ᵁ O) (coefficientProjection_preimage D i)
  have hv : (t ≫ a) ⁻¹ᵁ D.opens j = t ⁻¹ᵁ J :=
    congrArg (fun O => t ⁻¹ᵁ O) (transformed_preimage D G j)
  have hw : W = t ⁻¹ᵁ (I ⊓ J) := by
    change U ⊓ (t ≫ a) ⁻¹ᵁ D.opens j = _
    rw [hu, hv]
    rfl
  let y (l : Fin (N + 1)) : Γ(Y, U) :=
    ∑ h : Fin (N + 1), Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      ((t ≫ polynomialProjection R N).appTop ((Scheme.ΓSpecIso (.of R)).inv (G.val l h))) *
        (t ≫ q).appLE (D.opens i) U le_rfl (D.coord i h)
  let z (l : Fin (N + 1)) : Γ(PolynomialProj R N, I) :=
    fractionSection (isHomogeneous_X R i) (transformed_mem G l)
  change W = Y.basicOpen (y j) ∧
    ∀ l, (t ≫ a).appLE (D.opens j) W inf_le_right (D.coord j l) *
      Y.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op (y j) =
      Y.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op (y l)
  have hy (l : Fin (N + 1)) : y l = t.appLE I U hu.le (z l) := by
    rw [← show _ = z l from fractionSection_transformed G i l]
    dsimp only [y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [map_mul]
    congr 1
    · rw [← show (t ≫ polynomialProjection R N).appLE ⊤ ⊤ le_top =
          (t ≫ polynomialProjection R N).appTop from Scheme.Hom.appLE_eq_app _]
      rw [appLE_restrict_apply]
      exact congrArg (fun g : Γ(Spec (.of R), ⊤) ⟶ Γ(Y, U) =>
        g ((Scheme.ΓSpecIso (.of R)).inv (G.val l h)))
        (Scheme.Hom.appLE_comp_appLE t (polynomialProjection R N) _ _ _ le_top hu.le).symm
    · rw [← coefficientProjection_ratio D i h hI, ← CommRingCat.comp_apply,
        Scheme.Hom.appLE_comp_appLE]
  constructor
  · rw [hy, Scheme.basicOpen_appLE]
    change W = U ⊓ t ⁻¹ᵁ (Proj (grading R N)).basicOpen
      (fractionSection (isHomogeneous_X R i) (transformed_mem G j))
    rw [fractionSection_unitOpen, hw]
    change t ⁻¹ᵁ (I ⊓ J) = U ⊓ t ⁻¹ᵁ (I ⊓ J)
    exact (inf_eq_right.mpr ((t.preimage_mono inf_le_left).trans hu.ge)).symm
  · intro l
    rw [hy, hy, appLE_restrict_apply, appLE_restrict_apply]
    have he₁ : W ≤ t ⁻¹ᵁ J := hw.le.trans (t.preimage_mono inf_le_right)
    rw [← Scheme.Hom.appLE_comp_appLE t a _ _ _ hJ he₁, CommRingCat.comp_apply,
      show a.appLE (D.opens j) J hJ (D.coord j l) = _ from transformed_ratio D G j l hJ]
    let B := I ⊓ J
    let rI := (PolynomialProj R N).presheaf.map (homOfLE (show B ≤ I from inf_le_left)).op
    let rJ := (PolynomialProj R N).presheaf.map (homOfLE (show B ≤ J from inf_le_right)).op
    have resI (s : Γ(PolynomialProj R N, I)) :
        t.appLE B W hw.le (rI s) = t.appLE I W (hw.le.trans (t.preimage_mono inf_le_left)) s :=
      congrArg (fun g : Γ(PolynomialProj R N, I) ⟶ Γ(Y, W) => g s)
        (t.map_appLE hw.le (homOfLE (show B ≤ I from inf_le_left)).op)
    have resJ (s : Γ(PolynomialProj R N, J)) :
        t.appLE B W hw.le (rJ s) = t.appLE J W he₁ s :=
      congrArg (fun g : Γ(PolynomialProj R N, J) ⟶ Γ(Y, W) => g s)
        (t.map_appLE hw.le (homOfLE (show B ≤ J from inf_le_right)).op)
    rw [← resI, ← resI, ← resJ, ← map_mul]
    exact congrArg (fun s => t.appLE B W hw.le s)
      (fractionSection_mul_cross (isHomogeneous_X R i) (transformed_mem G j) (transformed_mem G l))

set_option backward.isDefEq.respectTransparency false in
private theorem familyAction_coordinates (G : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    IsMatrixAction D (first k N R) ((familyAction D G).hom ≫ first k N R) (matrixSections G) := by
  have h := action_coordinates_pullback D (familyIso (R := R) D).hom G
  rw [familyIso_hom_first, familyIso_hom_second] at h
  simpa only [familyAction, Iso.trans_hom, Iso.symm_hom, Category.assoc, familyIso_inv_first,
    matrixSections] using h

end Coordinates

theorem projectiveMatrixAction : ProjectiveMatrixActionType.{u} := by
  intro k _ N D
  exact ⟨{
    action := familyAction D
    overBase := familyAction_over D
    coordinates := familyAction_coordinates D
    one := familyAction_one D
    mul := familyAction_mul D
    baseChange := familyAction_natural D
    translate := groundAction D
    translate_over := groundAction_over D
    fibre := familyAction_fibre D
  }⟩

/-- The action on the ground fibre takes the identity matrix to the identity morphism. -/
theorem translate_one {k : Type u} [Field k] {N : ℕ} {D : StandardCharts (Spec (.of k)) N}
    (A : ProjectiveMatrixAction D) : (A.translate 1).hom = 𝟙 _ := by
  have h := A.fibre (AlgHom.id k k) (1 : Matrix.GeneralLinearGroup (Fin (N + 1)) k)
  rw [map_one, A.one, Category.id_comp] at h
  simpa [fibreInclusion, first] using h.symm

end Canonical

end

end SchemeFoundations.ProjectiveMatrixAction

import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingByProjectiveTranslation
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMatrixAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionSpecialization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveTranslate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HorizontalCycleSpecialization
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.MovingByProjectiveTranslation

open _root_.Specs.SchemeFoundations.MovingByProjectiveTranslation
open _root_.Specs.SchemeFoundations.ProperIntersectionSpecialization

noncomputable section

variable {k : Type u} [Field k]

theorem parameterChart_of_projectiveLine
    (h : _root_.Specs.SchemeFoundations.RelativeProjectiveSpace.ProjectiveLineStatement.{u})
    (D : _root_.Specs.SchemeFoundations.RelativeProjectiveSpace.StandardCharts
      (Spec (.of k)) 1) :
    Nonempty (ParameterChart k) := by
  obtain ⟨_, hD⟩ := h k D
  obtain ⟨a, _, ha, ht⟩ := hD false
  exact ⟨⟨D, a, ha, ht⟩⟩

theorem endpoints_point_ne (D : ParameterChart k) :
    (D.endpoint (0 : k)).val (IsLocalRing.closedPoint k) ≠
      (D.endpoint (1 : k)).val (IsLocalRing.closedPoint k) := by
  intro h
  have hi : IsOpenImmersion D.inclusion :=
    inferInstanceAs (IsOpenImmersion (D.iso.hom ≫ (D.charts.opens 0).ι))
  have ha : affinePoint (0 : k) (IsLocalRing.closedPoint k) =
      affinePoint (1 : k) (IsLocalRing.closedPoint k) :=
    D.inclusion.isOpenEmbedding.injective h
  have hX : (Polynomial.X : Polynomial k) ∈
      (affinePoint (1 : k) (IsLocalRing.closedPoint k)).asIdeal := by
    rw [← ha]
    change Polynomial.evalRingHom (0 : k) Polynomial.X ∈ IsLocalRing.maximalIdeal k
    simp
  change Polynomial.evalRingHom (1 : k) Polynomial.X ∈ IsLocalRing.maximalIdeal k at hX
  simp [IsLocalRing.maximalIdeal_eq_bot] at hX

theorem endpoints_ne (D : ParameterChart k) : D.endpoint (0 : k) ≠ D.endpoint (1 : k) := by
  intro h
  apply endpoints_point_ne D
  exact congrArg (fun a : ParameterPoint k => a.val (IsLocalRing.closedPoint k)) h

theorem projectiveProjection_smooth {N : ℕ}
    (D : _root_.Specs.SchemeFoundations.RelativeProjectiveSpace.StandardCharts
      (Spec (.of k)) N) :
    Smooth (projectiveProjection k N) := by
  let 𝒰 := (Projective k N).openCoverOfIsOpenCover D.opens D.cover
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) 𝒰).2
  intro i
  obtain ⟨e, he, _⟩ := D.affineCoordinates i
  change Smooth ((D.opens i).ι ≫ projectiveProjection k N)
  rw [← D.over i, ← he, ← Category.assoc]
  infer_instance

private lemma evalMatrix_zero {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (interpolatingMatrix g).map (Polynomial.evalRingHom (0 : k)) = 1 := by
  ext i j
  classical
  by_cases h : i = j <;> simp [interpolatingMatrix, Matrix.one_apply, h]

private lemma evalMatrix_one {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (interpolatingMatrix g).map (Polynomial.evalRingHom (1 : k)) = g.val := by
  ext i j
  classical
  simp [interpolatingMatrix, Matrix.one_apply]

private lemma evalDet_zero {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    Polynomial.eval (0 : k) (interpolatingMatrix g).det = 1 := by
  change Polynomial.evalRingHom (0 : k) _ = 1
  rw [RingHom.map_det]
  change ((interpolatingMatrix g).map (Polynomial.evalRingHom (0 : k))).det = 1
  rw [evalMatrix_zero, Matrix.det_one]

private lemma evalDet_one {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    Polynomial.eval (1 : k) (interpolatingMatrix g).det = (g.det : k) := by
  change Polynomial.evalRingHom (1 : k) _ = _
  rw [RingHom.map_det]
  change ((interpolatingMatrix g).map (Polynomial.evalRingHom (1 : k))).det = _
  rw [evalMatrix_one, Matrix.GeneralLinearGroup.val_det_apply]

theorem interpolatingDet_ne_zero {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (interpolatingMatrix g).det ≠ 0 := by
  intro h
  simpa [h] using evalDet_zero g

theorem parameterOpen_isIntegral {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    IsIntegral (parameterOpen g) := by
  have : IsDomain (parameterRing g) := Localization.Away.isDomain (interpolatingDet_ne_zero g)
  exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (parameterRing g))))

theorem parameterOpen_dimension {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    topologicalKrullDim (parameterOpen g) = 1 := by
  let R := parameterRing g
  let a := algebraMap (Polynomial k) R
  let det := (interpolatingMatrix g).det
  have hd : det ≠ 0 := interpolatingDet_ne_zero g
  have : IsDomain R := Localization.Away.isDomain hd
  have : IsPrincipalIdealRing R := by
    constructor
    intro J
    rw [← IsLocalization.map_under (Submonoid.powers det) R J]
    exact (inferInstance : (J.under (Polynomial k)).IsPrincipal).map_ringHom a
  have hinj : Function.Injective a :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have heval : IsUnit (Polynomial.evalRingHom (0 : k) det) := by
    change IsUnit (Polynomial.eval (0 : k) (interpolatingMatrix g).det)
    rw [evalDet_zero]
    exact isUnit_one
  let f : R →+* k := IsLocalization.Away.lift det heval
  have hfield : ¬ IsField R := by
    intro H
    have hx : a Polynomial.X ≠ 0 := by
      intro hx
      exact Polynomial.X_ne_zero (hinj (hx.trans a.map_zero.symm))
    obtain ⟨b, hb⟩ := H.mul_inv_cancel hx
    have hf : f (a Polynomial.X) = 0 := by
      change (IsLocalization.Away.lift det heval : R →+* k)
          (algebraMap (Polynomial k) R Polynomial.X) = 0
      simp
    have h := congrArg f hb
    simp [map_mul, hf] at h
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one R hfield)

theorem parameterOpen_locallyOfFiniteType {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    LocallyOfFiniteType (toAffineLine g ≫ affineProjection k) := by
  rw [toAffineLine, affineProjection, ← Spec.map_comp, HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)]
  change ((algebraMap (Polynomial k) (parameterRing g)).comp Polynomial.C).FiniteType
  have hl : (algebraMap (Polynomial k) (parameterRing g)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (interpolatingMatrix g).det) _)
  have hp : (Polynomial.C : k →+* Polynomial k).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (Polynomial k))
  exact hl.comp hp

/-- The interpolating matrix becomes a unit after inverting its determinant. -/
def localizedTranslationMatrix {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    Matrix.GeneralLinearGroup (Fin (N + 1)) (parameterRing g) := by
  let f := algebraMap (Polynomial k) (parameterRing g)
  let A := (interpolatingMatrix g).map f
  have h : IsUnit A.det := by
    change IsUnit (f.mapMatrix (interpolatingMatrix g)).det
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (interpolatingMatrix g).det
  exact ((Matrix.isUnit_iff_isUnit_det A).2 h).unit

@[simp] theorem localizedTranslationMatrix_val {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    (localizedTranslationMatrix g).val =
      (interpolatingMatrix g).map (algebraMap (Polynomial k) (parameterRing g)) :=
  IsUnit.unit_spec _

open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open _root_.Specs.SchemeFoundations.ProjectiveMatrixAction
  (ProjectiveMatrixAction specMap scalarMap matrixSections)

private def endpointEvaluation {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k)
    (t : k) (h : IsUnit (Polynomial.evalRingHom t (interpolatingMatrix g).det)) :
    parameterRing g →ₐ[k] k := {
  __ := IsLocalization.Away.lift (interpolatingMatrix g).det
    (g := Polynomial.evalRingHom t) h
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) (parameterRing g)]
    exact (IsLocalization.Away.lift_eq _ h (Polynomial.C z)).trans Polynomial.eval_C
}

private theorem endpointEvaluation_apply {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (t : k)
    (h : IsUnit (Polynomial.evalRingHom t (interpolatingMatrix g).det)) (f : Polynomial k) :
    endpointEvaluation g t h (algebraMap (Polynomial k) (parameterRing g) f) =
      Polynomial.eval t f :=
  IsLocalization.Away.lift_eq _ h f

private theorem endpointEvaluation_over {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (t : k)
    (h : IsUnit (Polynomial.evalRingHom t (interpolatingMatrix g).det)) :
    specMap (endpointEvaluation g t h).toRingHom ≫ toAffineLine g = affinePoint t := by
  rw [specMap, toAffineLine, affinePoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (endpointEvaluation_apply g t h)

private theorem endpointEvaluation_base {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (t : k)
    (h : IsUnit (Polynomial.evalRingHom t (interpolatingMatrix g).det)) :
    specMap (endpointEvaluation g t h).toRingHom ≫ toAffineLine g ≫ affineProjection k =
      𝟙 _ := by
  rw [← Category.assoc, endpointEvaluation_over]
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
    ext f
    simp
  simpa [affinePoint, affineProjection, ← Spec.map_comp] using
    congrArg (fun f : k →+* k => Spec.map (CommRingCat.ofHom f)) he

/-- Restrict the shared projective action to the line of interpolating matrices. -/
theorem translationFamily_of_action {N : ℕ}
    {D : StandardCharts (Spec (.of k)) N} (A : ProjectiveMatrixAction D)
    (B : ParameterChart k) (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    ∃ F : TranslationFamily g, F.translate = A.translate g ∧ F.parameter = B := by
  let p := projectiveProjection k N
  let R := parameterRing g
  let G := localizedTranslationMatrix g
  have h₀ : IsUnit (Polynomial.evalRingHom (0 : k) (interpolatingMatrix g).det) := by
    change IsUnit (Polynomial.eval 0 (interpolatingMatrix g).det)
    rw [evalDet_zero]
    exact isUnit_one
  have h₁ : IsUnit (Polynomial.evalRingHom (1 : k) (interpolatingMatrix g).det) := by
    change IsUnit (Polynomial.eval 1 (interpolatingMatrix g).det)
    rw [evalDet_one]
    exact g.det.isUnit
  let e₀ := endpointEvaluation g 0 h₀
  let e₁ := endpointEvaluation g 1 h₁
  let z := specMap e₀.toRingHom
  let o := specMap e₁.toRingHom
  have hG₀ : Matrix.GeneralLinearGroup.map e₀.toRingHom G = 1 := by
    apply Units.ext
    ext i j
    change e₀ ((localizedTranslationMatrix g).val i j) = _
    rw [localizedTranslationMatrix_val, Matrix.map_apply]
    exact (endpointEvaluation_apply g 0 h₀ _).trans
      (congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) k => M i j)
        (evalMatrix_zero g))
  have hG₁ : Matrix.GeneralLinearGroup.map e₁.toRingHom G = g := by
    apply Units.ext
    ext i j
    change e₁ ((localizedTranslationMatrix g).val i j) = _
    rw [localizedTranslationMatrix_val, Matrix.map_apply]
    exact (endpointEvaluation_apply g 1 h₁ _).trans
      (congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) k => M i j)
        (evalMatrix_one g))
  have hq : toAffineLine g ≫ affineProjection k = scalarMap k R := by
    rw [toAffineLine, affineProjection, scalarMap, specMap, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq k (Polynomial k) R).symm
  let Q (q : parameterOpen g ⟶ Spec (.of k)) : Prop :=
    ∃ a : pullback p q ≅ pullback p q,
      a.hom ≫ pullback.snd p q = pullback.snd p q ∧
      IsMatrixAction D (pullback.fst p q) (a.hom ≫ pullback.fst p q)
        ((interpolatingMatrix g).map fun f =>
          (pullback.snd p q).appTop
            ((Scheme.ΓSpecIso (.of R)).inv (algebraMap (Polynomial k) R f))) ∧
      ∀ (hz : z ≫ q = 𝟙 _) (ho : o ≫ q = 𝟙 _),
        pullback.lift (𝟙 _) (p ≫ z) (by simp [hz]) ≫ a.hom ≫ pullback.fst p q = 𝟙 _ ∧
        pullback.lift (𝟙 _) (p ≫ o) (by simp [ho]) ≫ a.hom ≫ pullback.fst p q =
          (A.translate g).hom
  have hA : Q (scalarMap k R) := by
    refine ⟨A.action G, A.overBase G, ?_, ?_⟩
    · have hc := A.coordinates G
      simp only [matrixSections, G, localizedTranslationMatrix_val, Matrix.map_map] at hc
      exact hc
    · intro hz ho
      constructor
      · have h := A.fibre e₀ G
        rw [hG₀, SchemeFoundations.ProjectiveMatrixAction.translate_one A] at h
        exact h
      · have h := A.fibre e₁ G
        rw [hG₁] at h
        exact h
  obtain ⟨a, ha, hcoord, hfibre⟩ : Q (toAffineLine g ≫ affineProjection k) := hq.symm ▸ hA
  have hz : z ≫ toAffineLine g ≫ affineProjection k = 𝟙 _ := endpointEvaluation_base g 0 h₀
  have ho : o ≫ toAffineLine g ≫ affineProjection k = 𝟙 _ := endpointEvaluation_base g 1 h₁
  obtain ⟨hzero, hone⟩ := hfibre hz ho
  exact ⟨{
    parameter := B
    charts := D
    action := a
    overOpen := ha
    coordinates := hcoord
    zero := z
    one := o
    zero_over := endpointEvaluation_over g 0 h₀
    one_over := endpointEvaluation_over g 1 h₁
    zero_base := hz
    one_base := ho
    translate := A.translate g
    zero_agrees := hzero
    one_agrees := hone
  }, rfl, rfl⟩


/-- The scheme-theoretic image of a closed subscheme of an open subscheme
restricts on that open to the original closed subscheme. -/
theorem isPullback_schemeImage_of_closedInOpen {A U Y : Scheme.{u}}
    (i : A ⟶ U) (j : U ⟶ Y) [IsClosedImmersion i] [IsOpenImmersion j]
    [QuasiCompact (i ≫ j)] :
    IsPullback (i ≫ j).toImage i (i ≫ j).imageι j := by
  let f := i ≫ j
  have hj : Set.range j ⊆ Set.range f.coborderRange.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change j y ∈ coborder (Set.range f)
    rw [mem_coborder_iff_imp]
    intro hy
    have hcl := j.isEmbedding.isInducing.closure_eq_preimage_closure_image (Set.range i)
    rw [i.isClosedEmbedding.isClosed_range.closure_eq, ← Set.range_comp] at hcl
    have hy' : y ∈ Set.range i := hcl.symm ▸ hy
    obtain ⟨z, rfl⟩ := hy'
    exact ⟨z, rfl⟩
  let l := IsOpenImmersion.lift f.coborderRange.ι j hj
  have hl : l ≫ f.coborderRange.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift _ _ hj))
  have hi : i ≫ l = f.liftCoborder := by
    rw [← cancel_mono f.coborderRange.ι, Category.assoc, hl, f.liftCoborder_ι]
  have H : IsPullback (𝟙 A) i f.liftCoborder l :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa using hi.symm⟩
  simpa [hl] using H.paste_horiz (IsImmersion.isPullback_toImage_liftCoborder f)

private lemma productOpen_isPullback {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (D : ParameterChart k) :
    IsPullback (productOpenInclusion p g D) (pullback.snd _ _)
      (projection p) (toAffineLine g ≫ D.inclusion) := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback p (parameterProjection k))
  · simpa only [productOpenInclusion, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      Category.assoc, ParameterChart.inclusion, D.overBase] using
      (IsPullback.of_hasPullback p (toAffineLine g ≫ affineProjection k))
  · simp [productOpenInclusion]

private lemma translatedProduct_isClosedImmersion {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g) :
    IsClosedImmersion (translatedProduct c F) := by
  let p := projectiveProjection k N
  let q := toAffineLine g ≫ affineProjection k
  let m : pullback (c ≫ p) q ⟶ pullback p q :=
    pullback.map _ _ _ _ c (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm : IsPullback m (pullback.fst _ _) (pullback.fst _ _) c := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback p q).flip
    · simpa [m] using (IsPullback.of_hasPullback (c ≫ p) q).flip
    · simp [m]
  have : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hm.flip inferInstance
  exact inferInstanceAs (IsClosedImmersion (m ≫ F.action.hom))

private lemma parameterInclusion_isOpenImmersion {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (D : ParameterChart k) :
    IsOpenImmersion (toAffineLine g ≫ D.inclusion) := by
  have : IsOpenImmersion D.inclusion :=
    IsOpenImmersion.comp D.iso.hom (D.charts.opens 0).ι
  have : IsOpenImmersion (toAffineLine g) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (Polynomial k)) (interpolatingMatrix g).det
  exact IsOpenImmersion.comp _ _

private lemma productOpenInclusion_isOpenImmersion {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k)
    (D : ParameterChart k) :
    IsOpenImmersion (productOpenInclusion p g D) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (productOpen_isPullback p g D).flip
    (parameterInclusion_isOpenImmersion g D)

theorem graphFamilyMap_quasiCompact {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [LocallyOfFiniteType (projectiveProjection k N)] [QuasiCompact (projectiveProjection k N)] :
    QuasiCompact (graphFamilyMap c F) := by
  let p := projectiveProjection k N
  let q := toAffineLine g ≫ affineProjection k
  let s := pullback.snd (c ≫ p) q ≫ q
  have : LocallyOfFiniteType q := parameterOpen_locallyOfFiniteType g
  have : QuasiCompact q := by
    dsimp only [q]
    rw [toAffineLine, affineProjection, ← Spec.map_comp]
    infer_instance
  have : IsNoetherian (productOverOpen (c ≫ p) g) :=
    _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType s
  exact ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩

set_option maxHeartbeats 1000000 in
theorem graphFamily_isPullback {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)] :
    IsPullback (graphFamilyMap c F).toImage (translatedProduct c F)
      (graphFamilyMap c F).imageι (productOpenInclusion _ g F.parameter) := by
  let p := projectiveProjection k N
  let D := F.parameter
  let j := productOpenInclusion p g D
  have hj : IsOpenImmersion j := productOpenInclusion_isOpenImmersion p g D
  have hi := translatedProduct_isClosedImmersion c F
  change IsPullback (translatedProduct c F ≫ j).toImage (translatedProduct c F)
    (translatedProduct c F ≫ j).imageι j
  exact isPullback_schemeImage_of_closedInOpen (translatedProduct c F) j

private lemma openFiber_isPullback {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k)
    (a : Spec (.of k) ⟶ parameterOpen g)
    (h : a ≫ toAffineLine g ≫ affineProjection k = 𝟙 _) :
    IsPullback (openFiberInclusion p g a h) p (pullback.snd _ _) a := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback p
    (toAffineLine g ≫ affineProjection k))
  · simpa [openFiberInclusion, h] using IsPullback.id_horiz p
  · simp [openFiberInclusion]

private lemma translatedProduct_snd {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N)
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g) :
    translatedProduct c F ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [translatedProduct, Category.assoc, F.overOpen]

theorem graphFamily_dominant {N : ℕ} {C : Scheme.{u}} [Nonempty C]
    (c : C ⟶ Projective k N)
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [IsIntegral (parameterLine k)] :
    IsDominant ((graphFamilyMap c F).imageι ≫ projection (projectiveProjection k N)) := by
  let p := projectiveProjection k N
  let f := graphFamilyMap c F
  let D := F.parameter
  let u := toAffineLine g ≫ D.inclusion
  have : IsOpenImmersion u := parameterInclusion_isOpenImmersion g D
  have : IsDominant u := by
    let z := F.zero (IsLocalRing.closedPoint k)
    exact ⟨u.isOpenEmbedding.isOpen_range.dense ⟨u z, Set.mem_range_self z⟩⟩
  have : Surjective (c ≫ p) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty C›
    exact fun y ↦ ⟨x, Subsingleton.elim _ y⟩
  have hq : f ≫ projection p = pullback.snd (c ≫ p) (toAffineLine g ≫ affineProjection k) ≫ u := by
    have h := (productOpen_isPullback p g D).w
    change (translatedProduct c F ≫ productOpenInclusion p g D) ≫ projection p = _
    rw [Category.assoc, h, ← Category.assoc, translatedProduct_snd]
  have : IsDominant (f ≫ projection p) := by rw [hq]; infer_instance
  have : IsDominant (f.toImage ≫ f.imageι ≫ projection p) := by
    rwa [Scheme.Hom.toImage_imageι_assoc]
  exact IsDominant.of_comp f.toImage _

private lemma schemeImage_isIntegral {A Y : Scheme.{u}} (f : A ⟶ Y)
    [QuasiCompact f] [IsIntegral A] : IsIntegral f.image := by
  let V (U : Y.affineOpens) := f.imageι ⁻¹ᵁ U.1
  let cover := f.image.openCoverOfIsOpenCover V
    (f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))
  have hr (U : Y.affineOpens) : IsReduced (V U).toScheme := by
    have : IsAffine (V U).toScheme := U.2.preimage f.imageι
    have h : _root_.IsReduced Γ(f.image, V U) :=
      isReduced_of_injective (f.toImage.app (V U)).hom (f.toImage_app_injective U)
    have : _root_.IsReduced Γ((V U).toScheme, ⊤) :=
      isReduced_of_injective ((V U).topIso.hom).hom
        (ConcreteCategory.bijective_of_isIso (V U).topIso.hom).injective
    exact isReduced_of_isAffine_isReduced (V U).toScheme
  have : IsReduced f.image := (IsReduced.iff_of_openCover f.image cover).2 hr
  have h := (IrreducibleSpace.isIrreducible_univ A).image f.toImage f.toImage.continuous.continuousOn
  rw [Set.image_univ] at h
  have hc := h.closure
  rw [f.toImage.denseRange.closure_range] at hc
  have : IrreducibleSpace f.image := (irreducibleSpace_def f.image).2 hc
  exact isIntegral_of_irreducibleSpace_of_isReduced f.image

theorem graphFamily_isIntegral {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N)
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)]
    [IsIntegral (productOverOpen (c ≫ projectiveProjection k N) g)] :
    IsIntegral (graphFamilyMap c F).image :=
  schemeImage_isIntegral _

/-- The graph closure has the dimension of the product on its dense parameter open. -/
theorem graphFamily_dimension {k : Type u} [Field k] [IsAlgClosed k]
    {N d : ℕ} {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [LocallyOfFiniteType (projectiveProjection k N)] [QuasiCompact (projectiveProjection k N)]
    [LocallyOfFiniteType (parameterProjection k)] [QuasiCompact (parameterProjection k)]
    (hd : topologicalKrullDim C = (d : WithBot ℕ∞)) :
    IsIntegral (graphFamilyMap c F).image ∧
      topologicalKrullDim (graphFamilyMap c F).image = (↑(d + 1) : WithBot ℕ∞) := by
  let p := projectiveProjection k N
  let l := parameterProjection k
  let q := toAffineLine g ≫ affineProjection k
  let f := graphFamilyMap c F
  have : LocallyOfFiniteType q := parameterOpen_locallyOfFiniteType g
  have : QuasiCompact q := by
    dsimp only [q]
    rw [toAffineLine, affineProjection, ← Spec.map_comp]
    infer_instance
  have : IsIntegral (parameterOpen g) := parameterOpen_isIntegral g
  have hq : topologicalKrullDim (parameterOpen g) = ((1 : ℕ) : WithBot ℕ∞) :=
    parameterOpen_dimension g
  obtain ⟨hprod, hdim⟩ :=
    _root_.SchemeFoundations.ProperIntersectionTorCycle.integralProductDimension (c ≫ p) q d 1 hd hq
  have : QuasiCompact f := graphFamilyMap_quasiCompact c F
  have hA : IsIntegral f.image := graphFamily_isIntegral c F
  refine ⟨hA, ?_⟩
  have : IsOpenImmersion f.toImage :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (graphFamily_isPullback c F).flip
      (productOpenInclusion_isOpenImmersion p g F.parameter)
  let W := f.toImage.opensRange
  let e : productOverOpen (c ≫ p) g ≃ₜ W := f.toImage.isOpenEmbedding.isEmbedding.toHomeomorph
  have : Nonempty W := Nonempty.map e inferInstance
  let s := f.imageι ≫ pullback.fst p l ≫ p
  exact (_root_.SchemeFoundations.IntegralSchemeDimension.open_dimension k f.image s W).symm.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm.trans hdim)

/-- Pulling the graph closure back along a point of the determinant open
recovers the actual translated fibre, including its scheme structure. -/
theorem graphFamily_fiber {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)]
    (t : k) (a : Spec (.of k) ⟶ parameterOpen g)
    (ha : a ≫ toAffineLine g = affinePoint t)
    (hₐ : a ≫ toAffineLine g ≫ affineProjection k = 𝟙 _)
    (e : Projective k N ⟶ Projective k N)
    (he : openFiberInclusion (projectiveProjection k N) g a hₐ ≫
        F.action.hom ≫ pullback.fst _ _ = e) :
    ∃ σ : familyFiber (projectiveProjection k N) (graphFamilyMap c F).imageι
        (F.parameter.endpoint t) ≅ C,
      σ.hom ≫ c ≫ e =
        familyFiberι (projectiveProjection k N) (graphFamilyMap c F).imageι
          (F.parameter.endpoint t) := by
  let p := projectiveProjection k N
  let f := graphFamilyMap c F
  let u := toAffineLine g ≫ F.parameter.inclusion
  let q := toAffineLine g ≫ affineProjection k
  let v := openFiberInclusion (c ≫ p) g a hₐ
  have hs : IsPullback f.toImage (pullback.snd (c ≫ p) q)
      (f.imageι ≫ projection p) u := by
    have HH := (graphFamily_isPullback c F).paste_vert (productOpen_isPullback p g F.parameter)
    rw [translatedProduct_snd c F] at HH
    exact HH
  have hparam : a ≫ u = (F.parameter.endpoint t).val := by
    simp only [u, ParameterChart.endpoint, ← Category.assoc, ha]
  have H := (openFiber_isPullback (c ≫ p) g a hₐ).paste_horiz hs
  rw [hparam] at H
  let H₀ := IsPullback.of_hasPullback (f.imageι ≫ projection p) (F.parameter.endpoint t).val
  let σ := H₀.isoIsPullback _ _ H
  refine ⟨σ, ?_⟩
  let m : productOverOpen (c ≫ p) g ⟶ productOverOpen p g :=
    pullback.map (c ≫ p) q p q c (𝟙 _) (𝟙 _) (by simp) (by simp)
  let j := productOpenInclusion p g F.parameter
  have hm : v ≫ m = c ≫ openFiberInclusion p g a hₐ := by
    apply pullback.hom_ext <;> simp [m, v, openFiberInclusion, p, q]
  have hj : j ≫ pullback.fst p (parameterProjection k) = pullback.fst p q := by
    simp [j, productOpenInclusion, q]
  have hf : v ≫ f ≫ pullback.fst p (parameterProjection k) = c ≫ e := by
    change v ≫ (m ≫ F.action.hom) ≫ j ≫ pullback.fst p (parameterProjection k) = _
    rw [hj, Category.assoc, ← Category.assoc v, hm, Category.assoc]
    exact congrArg (c ≫ ·) he
  calc
    σ.hom ≫ c ≫ e = σ.hom ≫ v ≫ f ≫ pullback.fst p (parameterProjection k) :=
      congrArg (σ.hom ≫ ·) hf.symm
    _ = _ := by
      have hσ : σ.hom ≫ v ≫ f.toImage =
          pullback.fst (f.imageι ≫ projection p) (F.parameter.endpoint t).val :=
        H₀.isoIsPullback_hom_fst _ _ H
      calc
        _ = (σ.hom ≫ v ≫ f.toImage) ≫ f.imageι ≫ pullback.fst p (parameterProjection k) := by
          simp only [Category.assoc, Scheme.Hom.toImage_imageι_assoc]
        _ = _ := by rw [hσ]; rfl

theorem graphFamily_fiber_zero {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)] :
    ∃ σ : familyFiber (projectiveProjection k N) (graphFamilyMap c F).imageι
        (F.parameter.endpoint 0) ≅ C,
      σ.hom ≫ c = familyFiberι (projectiveProjection k N) (graphFamilyMap c F).imageι
        (F.parameter.endpoint 0) := by
  simpa using graphFamily_fiber c F 0 F.zero F.zero_over F.zero_base _ F.zero_agrees

theorem graphFamily_fiber_one {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)] :
    ∃ σ : familyFiber (projectiveProjection k N) (graphFamilyMap c F).imageι
        (F.parameter.endpoint 1) ≅ C,
      σ.hom ≫ c ≫ F.translate.hom =
        familyFiberι (projectiveProjection k N) (graphFamilyMap c F).imageι
          (F.parameter.endpoint 1) :=
  graphFamily_fiber c F 1 F.one F.one_over F.one_base _ F.one_agrees


section AmbientProjectiveSpace

section PolynomialProj

variable {R : Type u} {I : Type v} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial Graded HomogeneousIdeal

private theorem polynomialProj_isIntegral [IsDomain R] [Nonempty I] :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule I R)) := by
  let G := MvPolynomial.homogeneousSubmodule I R
  let Z := Proj G
  have hr : IsReduced Z := by
    let 𝒰 := (Proj.affineOpenCover G).openCover
    apply (IsReduced.iff_of_openCover Z 𝒰).2
    intro i
    let A := HomogeneousLocalization.Away G i.2.1
    have hA : _root_.IsReduced A :=
      isReduced_of_injective (algebraMap A (Localization.Away i.2.1))
        (HomogeneousLocalization.val_injective _)
    exact inferInstanceAs (IsReduced (Spec (CommRingCat.of A)))
  obtain ⟨i⟩ := ‹Nonempty I›
  let η : ProjectiveSpectrum G :=
    ⟨⊥, Ideal.isPrime_bot, fun h ↦ MvPolynomial.X_ne_zero i (by
      have hx : MvPolynomial.X i ∈ irrelevant G :=
        mem_irrelevant_of_mem G Nat.one_pos (MvPolynomial.isHomogeneous_X _ _)
      exact h hx)⟩
  have hc : closure ({η} : Set (ProjectiveSpectrum G)) = Set.univ := by
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.zeroLocus_bot G
  have h : IsIrreducible (Set.univ : Set Z) := by
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
    rw [← hc]
    exact isIrreducible_singleton.closure
  have : IrreducibleSpace Z := (irreducibleSpace_def Z).2 h
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end PolynomialProj

theorem projective_isIntegral (N : ℕ) :
    IsIntegral (Projective k N) := by
  obtain ⟨e⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.projectiveSpecialization (CommRingCat.of k) N
  have : IsIntegral (_root_.Specs.SchemeFoundations.RelativeProjectiveSpace.affineProj
      (CommRingCat.of k) N).left :=
    polynomialProj_isIntegral (I := Fin (N + 1)) (R := k)
  let E : Projective k N ≅ (_root_.Specs.SchemeFoundations.RelativeProjectiveSpace.affineProj
      (CommRingCat.of k) N).left := (Over.forget _).mapIso e
  exact IsIntegral.of_isIso E.inv

theorem projective_dimension
    {N : ℕ} (D : StandardCharts (Spec (.of k)) N)
    [QuasiCompact (projectiveProjection k N)] :
    topologicalKrullDim (Projective k N) = (N : WithBot ℕ∞) := by
  have : IsIntegral (Projective k N) := projective_isIntegral N
  have : Smooth (projectiveProjection k N) := projectiveProjection_smooth D
  obtain ⟨e⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.standardChartDimension D 0
  obtain ⟨a⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.affineModel (Spec (.of k)) (ULift.{u} (Fin N))
  let b := AffineSpace.SpecIso (ULift.{u} (Fin N)) (CommRingCat.of k)
  let E := (Over.forget _).mapIso (e ≪≫ a) ≪≫ b
  have : Nonempty (D.opens 0) := Nonempty.map E.inv inferInstance
  have hd := IsHomeomorph.topologicalKrullDim_eq _ E.hom.homeomorph.isHomeomorph
  refine (_root_.SchemeFoundations.IntegralSchemeDimension.open_dimension k (Projective k N) (projectiveProjection k N) (D.opens 0)).symm.trans
    (hd.trans ?_)
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin N)) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  simp [Nat.card_eq_fintype_card]

end AmbientProjectiveSpace


section Specialization

open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle
  (ProperIn IntersectionSupport cycleProduct)
open _root_.Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open _root_.SchemeFoundations.ChowCycleSpecs

private lemma range_eq_of_iso {A B P : Scheme.{u}} (i : A ⟶ P) (j : B ⟶ P)
    (e : A ≅ B) (h : e.hom ≫ j = i) : Set.range i = Set.range j := by
  rw [← h]
  change Set.range (j ∘ e.hom) = Set.range j
  exact (Scheme.homeoOfIso e).surjective.range_comp j

set_option maxHeartbeats 1200000 in
/-- Specialization on the ambient projective space for a constructed graph
family. Properness at the endpoints is checked on the actual fibres. -/
theorem graphFamily_ambientSpecialization {k : Type u} [Field k] [IsAlgClosed k]
    {N dX dC : ℕ} {X C : Scheme.{u}} [IsIntegral X]
    (x : X ⟶ Projective k N) [IsClosedImmersion x]
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k} (F : TranslationFamily g)
    [QuasiCompact (graphFamilyMap c F)]
    [IsIntegral (Projective k N)] [Smooth (projectiveProjection k N)]
    [IsIntegral (graphFamilyMap c F).image]
    (hdom : IsDominant ((graphFamilyMap c F).imageι ≫ projection (projectiveProjection k N)))
    (hP : topologicalKrullDim (Projective k N) = (N : WithBot ℕ∞))
    (hX : topologicalKrullDim X = (dX : WithBot ℕ∞))
    (hA : topologicalKrullDim (graphFamilyMap c F).image = (↑(dC + 1) : WithBot ℕ∞))
    (h₀ : ProperIn (IntersectionSupport x c) ((dX : ℤ) + dC - N))
    (h₁ : ProperIn (IntersectionSupport x (c ≫ F.translate.hom)) ((dX : ℤ) + dC - N)) :
    let p := projectiveProjection k N
    let i := (graphFamilyMap c F).imageι
    let a := F.parameter.endpoint 0
    let b := F.parameter.endpoint 1
    let r : ℤ := (dX : ℤ) + dC - N
    ∃ inst : IsNoetherian (Projective k N),
      let := inst
      ∃ γ : Cycles (totalSpace p) (r + 1),
        Horizontal p γ ∧ cycleSupport γ ⊆ IntersectionSupport (constantFamilyι p x) i ∧
        toCycle (fiberCycle p γ a) =
          toCycle (cycleProduct N (closedCycle dX x) (closedCycle dC c)) ∧
        toCycle (fiberCycle p γ b) =
          toCycle (cycleProduct N (closedCycle dX x) (closedCycle dC (c ≫ F.translate.hom))) := by
  let p := projectiveProjection k N
  let i := (graphFamilyMap c F).imageι
  let a := F.parameter.endpoint 0
  let b := F.parameter.endpoint 1
  obtain ⟨ea, hea⟩ := graphFamily_fiber_zero c F
  obtain ⟨eb, heb⟩ := graphFamily_fiber_one c F
  have ha : Set.range (familyFiberι p i a) = Set.range c :=
    range_eq_of_iso _ _ ea hea
  have hb : Set.range (familyFiberι p i b) = Set.range (c ≫ F.translate.hom) :=
    range_eq_of_iso _ _ eb heb
  have hpr : _root_.Specs.SchemeFoundations.ClassicalProjectiveMorphisms.ClassicallyProjective p :=
    ⟨N, 𝟙 _, inferInstance, Category.id_comp p⟩
  have hd : (↑(dC + 1) : ℤ) - 1 = dC := by omega
  have hSpecialize := _root_.SchemeFoundations.ProperIntersectionSpecialization.specialization
    p hpr i x hdom a b (endpoints_ne F.parameter) N dX (dC + 1) hP hX hA
  dsimp only at hSpecialize
  rw [hd] at hSpecialize
  obtain ⟨hN, γ, hHorizontal, hSupport, hZero, hOne⟩ :=
    hSpecialize (by simpa only [IntersectionSupport, ha] using h₀)
      (by simpa only [IntersectionSupport, hb] using h₁)
  let := hN
  have hZeroCycle :=
    _root_.SchemeFoundations.SpecializationCycleTransport.closedCycle_iso dC
      (familyFiberι p i a) c ea hea
  have hOneCycle :=
    _root_.SchemeFoundations.SpecializationCycleTransport.closedCycle_iso dC
      (familyFiberι p i b) (c ≫ F.translate.hom) eb heb
  let product := fun z : Cycles (Projective k N) (dC : ℤ) ↦
    toCycle (cycleProduct N (closedCycle dX x) z)
  exact ⟨hN, γ, hHorizontal, hSupport, hZero.trans (congrArg product hZeroCycle),
    hOne.trans (congrArg product hOneCycle)⟩

end Specialization

section LiftSpecializationCycle

open _root_.Specs.SchemeFoundations.HorizontalCycleSpecialization
  (totalSpaceMap)
open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle (IntersectionSupport)
open _root_.Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)

private theorem lift_specialization_cycle
    {P X Z : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian P]
    (x : X ⟶ P) [IsClosedImmersion x] (i : Z ⟶ totalSpace p)
    (r : ℤ) (η : Cycles (totalSpace p) r) (hη : Horizontal p η)
    (hs : cycleSupport η ⊆ IntersectionSupport (constantFamilyι p x) i)
    (a b : ParameterPoint k) (hab : a ≠ b) :
    ∃ hX : IsNoetherian X,
      let := hX
      ∃ γ : Cycles (totalSpace (x ≫ p)) r,
        Horizontal (x ≫ p) γ ∧
        totalSpaceMap p x '' cycleSupport γ ⊆ IntersectionSupport (constantFamilyι p x) i ∧
        (∀ t : ParameterPoint k,
          properPush x (r - 1) (fiberCycle (x ≫ p) γ t) = fiberCycle p η t) ∧
        QuotientAddGroup.mk' (RationalEquivalence X (r - 1)) (fiberCycle (x ≫ p) γ a) =
          QuotientAddGroup.mk' (RationalEquivalence X (r - 1)) (fiberCycle (x ≫ p) γ b) := by
  obtain ⟨γ, hγ, _, himage, hfiber⟩ :=
    _root_.SchemeFoundations.HorizontalCycleSpecialization.liftHorizontalCycle p x r η hη (fun _ hy ↦ (hs hy).1)
  exact ⟨noetherianOfFiniteType (x ≫ p), γ, hγ, himage.trans hs, hfiber,
    _root_.SchemeFoundations.HorizontalCycleSpecialization.horizontalFibresChow (x ≫ p) r γ hγ a b hab⟩

end LiftSpecializationCycle

open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle (ProperIn IntersectionSupport)

private theorem exists_simultaneous_translate
    {k : Type u} [Field k] [IsAlgClosed k] {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    {N : ℕ} {D : StandardCharts (Spec (.of k)) N}
    (A : Specs.SchemeFoundations.ProjectiveMatrixAction.ProjectiveMatrixAction D)
    (dX dC : ℕ) (x : X ⟶ Projective k N) [IsClosedImmersion x]
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    (hdX : topologicalKrullDim X = (dX : WithBot ℕ∞))
    (hdC : topologicalKrullDim C = (dC : WithBot ℕ∞))
    {ι : Type u} [Finite ι] (T : ι → TestSubvariety X) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (N + 1)) k,
      ProperIn (IntersectionSupport x (c ≫ (A.translate g).hom)) ((dX : ℤ) + dC - N) ∧
      ∀ i, ProperIn (IntersectionSupport ((T i).ι ≫ x) (c ≫ (A.translate g).hom))
        ((T i).dim + (dC : ℤ) - N) := by
  -- Include X itself in the finite family of tests.
  let Y : Option ι → Scheme.{u}
    | none => X
    | some i => (T i).scheme
  let iY : ∀ j, Y j ⟶ Projective k N
    | none => x
    | some i => (T i).ι ≫ x
  let d : Option ι → ℕ
    | none => dX
    | some i => (T i).dim
  let (j : Option ι) : IsIntegral (Y j) := by
    cases j with
    | none => exact inferInstanceAs (IsIntegral X)
    | some i => exact (T i).integral
  let (j : Option ι) : IsClosedImmersion (iY j) := by
    cases j with
    | none => exact inferInstanceAs (IsClosedImmersion x)
    | some i =>
      let := (T i).closed
      exact inferInstanceAs (IsClosedImmersion ((T i).ι ≫ x))
  have hd : ∀ j, topologicalKrullDim (Y j) = (d j : WithBot ℕ∞) := by
    intro j
    cases j with
    | none => exact hdX
    | some i => exact (T i).dimension
  obtain ⟨g, hg⟩ :=
    _root_.SchemeFoundations.ProperProjectiveTranslate.exists_proper_translate A c dC hdC Y iY d hd
  exact ⟨g, (hg none).1, fun i => (hg (some i)).1⟩

section MovingDeformation

open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle (ProperIn IntersectionSupport)
open _root_.SchemeFoundations.ChowCycleSpecs

/-- An integral closed subvariety and a general projective translate are joined
by the graph closure of the determinant-open matrix family. Its horizontal
intersection cycle specializes to the two Tor products. -/
theorem movingDeformation : movingDeformationType.{u} := by
  intro k _ _ X C _ _ N dX dC x _ c _ _ hdX hdC ι _ T
  dsimp only
  intro h₀
  obtain ⟨D⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of k)) N
  obtain ⟨D₁⟩ := _root_.SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1
  obtain ⟨B⟩ := parameterChart_of_projectiveLine
    _root_.SchemeFoundations.RelativeProjectiveSpace.projectiveLine D₁
  obtain ⟨A⟩ := _root_.SchemeFoundations.ProjectiveMatrixAction.projectiveMatrixAction D
  obtain ⟨g, hgX, hgT⟩ := exists_simultaneous_translate A dX dC x c hdX hdC T
  obtain ⟨F, hF, _⟩ := translationFamily_of_action A B g
  let p := projectiveProjection k N
  let f := graphFamilyMap c F
  let r : ℤ := (dX : ℤ) + dC - N
  let a := F.parameter.endpoint (0 : k)
  let b := F.parameter.endpoint (1 : k)
  have h₁ : ProperIn (IntersectionSupport x (c ≫ F.translate.hom)) r := by
    rw [hF]
    exact hgX
  have hT (j : ι) :
      ProperIn (IntersectionSupport ((T j).ι ≫ x) (c ≫ F.translate.hom))
        ((T j).dim + (dC : ℤ) - N) := by
    rw [hF]
    exact hgT j
  have : IsProper p := _root_.SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) N
  have : IsProper (parameterProjection k) :=
    _root_.SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) 1
  have : IsIntegral (Projective k N) := projective_isIntegral N
  have : IsIntegral (parameterLine k) := projective_isIntegral 1
  have : Smooth p := projectiveProjection_smooth D
  have : QuasiCompact f := graphFamilyMap_quasiCompact c F
  obtain ⟨hIntegral, hdA⟩ := graphFamily_dimension c F hdC
  have hDominant := graphFamily_dominant c F
  have hdP := projective_dimension D
  obtain ⟨hP, η, hHorizontal, hSupport, ha, hb⟩ :=
    graphFamily_ambientSpecialization x c F hDominant hdP hdX hdA h₀ h₁
  let := hP
  obtain ⟨hX, γ, hγ, hγSupport, hPush, hγChow⟩ :=
    lift_specialization_cycle p x f.imageι (r + 1) η
      hHorizontal hSupport a b (endpoints_ne F.parameter)
  refine ⟨g, F, h₁, hT, hIntegral, hDominant, graphFamily_isPullback c F,
    graphFamily_fiber_zero c F, graphFamily_fiber_one c F,
    hP, hX, γ, hγ, hγSupport, ?_, ?_, hγChow⟩
  · exact (congrArg (fun δ => toCycle δ) (hPush a)).trans ha
  · exact (congrArg (fun δ => toCycle δ) (hPush b)).trans hb

end MovingDeformation

end
end SchemeFoundations.MovingByProjectiveTranslation

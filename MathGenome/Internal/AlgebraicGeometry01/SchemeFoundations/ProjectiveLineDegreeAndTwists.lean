import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveLineDegreeAndTwists
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ProjectiveLineDegreeAndTwists

open DivisorSpecs LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ChowFirstChernAction (RationalSection IsSectionDivisor IsDivisorCycle)
open Specs.SchemeFoundations.CurveDivisorDegree
open Specs.SchemeFoundations.ProjectiveLineDegreeAndTwists (projectiveLineDegreeType)
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open ChowCycleSpecs (pointDim HasDimension cutCycle)

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private FrameAt FrameAt.mk frameValueUnit divisorFromFrames divisorFromFrames_equation
  genericFractionalHom genericFractionalHom_isIso fractionalModelIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private frameStalkEquiv germ_smul isIso_sectionMap_iff germ_restrict
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- A divisor of a nonzero rational section determines the original line bundle. -/
private theorem sectionDivisor_line {X : Scheme.{u}} [IsIntegral X] {L : LineBundle X}
    {s : RationalSection L.val} {D : CartierDiv X} (h : IsSectionDivisor s D) :
    Nonempty (L.val ≅ associatedModule D) := by
  classical
  choose U hx hη t ht a ha hD using h
  let F : ∀ x : X, FrameAt L.val x := fun x ↦ FrameAt.mk (U x) (hx x) (t x) (ht x)
  let c := (frameStalkEquiv (t (genericPoint X)) (ht (genericPoint X)) _ (hη (genericPoint X))).symm
  let b : X.functionFieldˣ := Units.mk0 (c s.val) (by
    intro hz
    exact s.property (c.injective (hz.trans (map_zero c).symm)))
  let e := c.trans (LinearEquiv.smulOfUnit b⁻¹)
  have he : e s.val = 1 := by
    change (↑b⁻¹ : X.functionField) * (b : X.functionField) = 1
    exact Units.inv_mul b
  have hEqD : divisorFromFrames e F = D := by
    apply Subtype.ext
    funext x
    have hvalue : (frameValueUnit e (t x.val) (ht x.val) ⟨x.val, hx x.val⟩)⁻¹ = a x.val := by
      let v := frameValueUnit e (t x.val) (ht x.val) ⟨x.val, hx x.val⟩
      have hv := congrArg e (ha x.val)
      rw [he, map_smul] at hv
      change 1 = (a x.val : X.functionFieldˣ).val * v.val at hv
      apply Units.ext
      change (v⁻¹ : X.functionFieldˣ).val = _
      rw [← mul_one (↑v⁻¹ : X.functionField), hv, mul_left_comm, v.inv_mul, mul_one]
    exact (divisorFromFrames_equation e F x.val ⟨x.val, hx x.val⟩).trans
      ((congrArg (equationClass x.val) hvalue).trans ((hD x.val) ⟨x.val, hx x.val⟩).symm)
  letI := genericFractionalHom_isIso e F
  exact ⟨asIso (genericFractionalHom e F) ≪≫ fractionalModelIso _ ≪≫
    eqToIso (congrArg associatedModule hEqD)⟩

variable {k : Type u} [Field k]

private def chartToSpec {n : ℕ} (charts : StandardCharts (Spec (.of k)) n)
    (i : Fin (n + 1)) :
    (charts.opens i).toScheme ≅ Spec (.of (MvPolynomial (ULift.{u} (CoordinateIndices i)) k)) :=
  charts.affineIso i ≪≫ (Over.forget _).mapIso
    (Classical.choice (RelativeProjectiveSpace.affineSpecialization (.of k) _))

private theorem projectiveLine_normal :
    Specs.SchemeFoundations.NormalSchemes.isNormal (projectiveSpace (Spec (.of k)) 1).left := by
  let charts := Classical.choice (RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1)
  intro x
  have hx : x ∈ ⨆ i, charts.opens i := by rw [charts.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let e := chartToSpec charts i
  let z : charts.opens i := ⟨x, hi⟩
  let y := e.hom z
  let E := (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv
  let F := (asIso ((charts.opens i).ι.stalkMap z)).commRingCatIsoToRingEquiv
  let R := MvPolynomial (ULift.{u} (CoordinateIndices i)) k
  let G := (StructureSheaf.stalkIso R y).toRingEquiv
  let e' : Localization.AtPrime y.asIdeal ≃+* ((projectiveSpace (Spec (.of k)) 1).left.presheaf.stalk x) :=
    G.trans (E.trans F.symm)
  letI : IsDomain (Localization.AtPrime y.asIdeal) := inferInstance
  letI : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) := inferInstance
  exact ⟨e'.symm.injective.isDomain e'.symm, IsIntegrallyClosed.of_equiv e'⟩

private theorem projectiveLine_proper :
    IsProper ((projectiveSpace (Spec (.of k)) 1).hom) := by
  let A := CommRingCat.of k
  let M := Classical.choice (ProjectiveTwistCohomology.projectiveComparison A 1)
  let f := M.C.compare.hom
  haveI : IsIso f := M.C.compare.isIso_hom
  have hf := M.C.over_base
  haveI : IsProper (f ≫ (Specs.SchemeFoundations.ProjectiveTwistSheaves.Model M.p).hom) :=
    hf.symm ▸ LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.projectiveSpace_proper A 1
  haveI : IsProper (Specs.SchemeFoundations.ProjectiveTwistSheaves.Model M.p).hom :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) f _).mp inferInstance
  rw [Specs.SchemeFoundations.ProjectiveTwistSheaves.model_eq A 1 M.p]
  infer_instance

private def normalProperCurve {C : Scheme.{u}} [IsIntegral C] (p : C ⟶ Spec (.of k))
    (hdim : topologicalKrullDim C = 1)
    (e : Over.mk p ≅ projectiveSpace (Spec (.of k)) 1) : NormalProperCurve k := by
  let f := e.hom.left
  haveI : IsIso f := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
  have hp : f ≫ (projectiveSpace (Spec (.of k)) 1).hom = p := Over.w e.hom
  haveI : IsProper ((projectiveSpace (Spec (.of k)) 1).hom) := projectiveLine_proper
  haveI : IsProper p := hp ▸ inferInstanceAs (IsProper (f ≫ (projectiveSpace (Spec (.of k)) 1).hom))
  exact ⟨C, p, ⟨inferInstance, inferInstance, inferInstance, hdim⟩, fun x ↦
    letI := (projectiveLine_normal (k := k) (f x)).2
    ⟨inferInstance, IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv⟩⟩

open private closed_of_coheight_one from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private theorem curveDegree_eq_cut (X : NormalProperCurve k) (W : WeilDiv X.scheme) :
    degreeValue X W = ChowCycleSpecs.degree X.structureMap (cutCycle 0 W.val) := by
  classical
  let p := X.structureMap
  have hpt (x : X.scheme) (hx : W.val x ≠ 0) : HasDimension (pointDim x) 0 := by
    have hclosed : IsClosed ({x} : Set X.scheme) := closed_of_coheight_one X (W.property (a := x) hx)
    refine ⟨le_rfl, ?_⟩
    unfold pointDim
    rw [hclosed.closure_eq]
    letI : Unique ({x} : Set X.scheme) := Set.uniqueSingleton x
    have hle := topologicalKrullDim_zero_of_discreteTopology ({x} : Set X.scheme)
    haveI : Nonempty (IrreducibleCloseds ({x} : Set X.scheme)) :=
      ⟨⟨{⟨x, rfl⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
    have hlo : 0 ≤ topologicalKrullDim ({x} : Set X.scheme) := Order.krullDim_nonneg
    exact le_antisymm hle hlo
  rw [degreeValue]
  change AlgebraicCycle.degree p W.val = _
  let c := cutCycle 0 W.val
  let ι : ChowCycleSpecs.CyclePoint X.scheme 0 ↪ X.scheme := ⟨Subtype.val, Subtype.val_injective⟩
  have hcut (x : ChowCycleSpecs.CyclePoint X.scheme 0) : c x = W.val x.val := rfl
  have he (x : X.scheme) : c.embDomain ι x = W.val x := by
    by_cases h : HasDimension (pointDim x) 0
    · exact (Finsupp.embDomain_apply_self ι c ⟨x, h⟩).trans (hcut ⟨x, h⟩)
    · rw [Finsupp.embDomain_of_notMem_range]
      · exact (not_ne_iff.mp (fun hn ↦ h (hpt x hn))).symm
      · rintro ⟨y, rfl⟩
        exact h y.property
  simp only [AlgebraicCycle.degree_apply, ← he]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := (c.embDomain ι).support)]
  · change (c.embDomain ι).sum (fun x a ↦ p.residueDegree x • a) =
      ChowCycleSpecs.degree p c
    rw [Finsupp.sum_embDomain]
    unfold ChowCycleSpecs.degree
    simp only [Finsupp.liftAddHom_apply, nsmul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  · intro x hx
    exact Finsupp.mem_support_iff.mpr (fun h ↦ hx (by simp [h]))


private theorem degree_of_section {X : NormalProperCurve k} {G : CommGroup (Pic X.scheme)} :
    letI : CommGroup (Pic X.scheme) := G
    ∀ (d : Additive (Pic X.scheme) →+ ℤ)
      (_h : ∀ (C : CartierDiv X.scheme) (W : WeilDiv X.scheme)
        (hC : IsLineBundle (associatedModule C)), IsWeilImage X C W →
        d (Additive.ofMul (picClass ⟨associatedModule C, hC⟩)) = degreeValue X W)
      (L : LineBundle X.scheme) (s : RationalSection L.val)
      (C : CartierDiv X.scheme) (W : WeilDiv X.scheme),
      IsSectionDivisor s C → IsDivisorCycle C W →
      d (Additive.ofMul (picClass L)) = ChowCycleSpecs.degree X.structureMap (cutCycle 0 W.val) := by
  intro d h L s C W hC hW
  obtain ⟨e⟩ := sectionDivisor_line hC
  let hL := CartierAndWeilDivisors.associatedLine X.scheme C
  rw [show picClass L = picClass ⟨associatedModule C, hL⟩ from Quotient.sound ⟨e⟩,
    h C W hL (fun U f hf x ↦ hW x.val U x.property f hf), curveDegree_eq_cut]

section Cohomology

open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue rightDerivedPostcompose)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private def pushforwardEquiv {X Y : Scheme.{u}} (f : X ≅ Y) : X.Modules ≌ Y.Modules := by
  let μ {S T : Scheme.{u}} (g : S ⟶ T) (h : T ⟶ S) (eq : g ≫ h = 𝟙 S) :
      Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward h ≅ 𝟭 S.Modules :=
    Scheme.Modules.pushforwardComp g h ≪≫ Scheme.Modules.pushforwardCongr eq ≪≫
      Scheme.Modules.pushforwardId S
  exact CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward f.hom) (Scheme.Modules.pushforward f.inv)
    (μ f.hom f.inv f.hom_inv_id).symm (μ f.inv f.hom f.inv_hom_id)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private def cohomologyPushforward {A : CommRingCat.{u}} {X Y : Scheme.{u}} (f : X ≅ Y)
    (p : Y ⟶ Spec A) (M : X.Modules) (q : ℕ) :
    (baseCohomologyValue (f.hom ≫ p) ⊤ q).obj M ≅
      (baseCohomologyValue p ⊤ q).obj ((Scheme.Modules.pushforward f.hom).obj M) := by
  let E := pushforwardEquiv f
  let P := Scheme.Modules.pushforward f.hom
  letI : P.IsEquivalence := E.isEquivalence_functor
  let F := sections (⊤ : X.Opens) ⋙ baseScalars (f.hom ≫ p) ⊤
  let G := sections (⊤ : Y.Opens) ⋙ baseScalars p ⊤
  let I := Classical.choice (HasInjectiveResolution.out (Z := M))
  let P' := P.mapHomologicalComplex (ComplexShape.up ℕ)
  haveI : QuasiIso (P'.map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι P
  let α := HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℕ) 0
  let J : InjectiveResolution (P.obj M) := {
    cocomplex := P'.obj I.cocomplex
    injective := fun i ↦ E.map_injective_iff _ |>.mpr (I.injective i)
    ι := α.inv.app M ≫ P'.map I.ι
    quasiIso := inferInstance }
  have hScalar :
      ((Scheme.ΓSpecIso A).inv ≫ (f.hom ≫ p).appTop).hom =
        (f.hom.appTop).hom.comp ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  let θ : F ≅ P ⋙ G := by
    change sections (⊤ : X.Opens) ⋙ ModuleCat.restrictScalars _ ≅
      (sections (⊤ : X.Opens) ⋙ ModuleCat.restrictScalars (f.hom.appTop).hom) ⋙ baseScalars p ⊤
    apply Iso.trans _ (Functor.associator _ _ _).symm
    apply Functor.isoWhiskerLeft
    apply ModuleCat.restrictScalarsComp'
    have happ {V W : Scheme.{u}} (g : V ⟶ W) :
        g.appLE ⊤ (⊤ : V.Opens) le_top = g.appTop := by
      change g.appTop ≫ V.presheaf.map ((𝟙 (⊤ : V.Opens)).op) = g.appTop
      simp
    rw [happ, happ]
    exact hScalar
  let homology := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℕ) q
  exact (rightDerivedPostcompose (sections (⊤ : X.Opens)) (baseScalars (f.hom ≫ p) ⊤) q).symm.app M ≪≫
    I.isoRightDerivedObj F q ≪≫
    homology.mapIso (((NatIso.mapHomologicalComplex θ _).app I.cocomplex) ≪≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ G)) _).app I.cocomplex).symm) ≪≫
    (J.isoRightDerivedObj G q).symm ≪≫
    (rightDerivedPostcompose (sections (⊤ : Y.Opens)) (baseScalars p ⊤) q).app _

end Cohomology

section Sections

private theorem existsFrame {Y : Scheme.{u}} (L : LineBundle Y) (x : Y) :
    ∃ (U : Y.Opens) (_ : x ∈ U) (t : Section L.val U), IsIso (sectionMap t) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
  obtain ⟨s, hs⟩ := (LineBundles.sectionsAsMaps Y L.val U).surjective e.inv
  exact ⟨U, hx, s, hs.symm ▸ e.isIso_inv⟩

private theorem generic_mem {Y : Scheme.{u}} [IsIntegral Y] {U : Y.Opens} {x : Y} (hx : x ∈ U) :
    genericPoint Y ∈ U :=
  (genericPoint_spec Y).mem_open_set_iff U.isOpen |>.mpr ⟨x, trivial, hx⟩

private theorem exists_sectionDivisor {Y : Scheme.{u}} [IsIntegral Y] (L : LineBundle Y)
    (s : RationalSection L.val) : ∃ D : CartierDiv Y, IsSectionDivisor s D := by
  classical
  choose U hx t ht using existsFrame L
  let η := genericPoint Y
  let c := (frameStalkEquiv (t η) (ht η) η (hx η)).symm
  let b : Y.functionFieldˣ := Units.mk0 (c s.val) (by
    intro h
    exact s.property (c.injective (h.trans (map_zero c).symm)))
  let e := c.trans (LinearEquiv.smulOfUnit b⁻¹)
  have he : e s.val = 1 := by
    change (↑b⁻¹ : Y.functionField) * (b : Y.functionField) = 1
    exact Units.inv_mul b
  let F : ∀ x : Y, FrameAt L.val x := fun x ↦ FrameAt.mk (U x) (hx x) (t x) (ht x)
  refine ⟨divisorFromFrames e F, ?_⟩
  intro x
  let v := frameValueUnit e (t x) (ht x) ⟨x, hx x⟩
  refine ⟨U x, hx x, generic_mem (hx x), t x, ht x, v⁻¹, ?_, divisorFromFrames_equation e F x⟩
  apply e.injective
  rw [he, map_smul]
  change 1 = (↑v⁻¹ : Y.functionField) * (v : Y.functionField)
  exact (Units.inv_mul v).symm

variable {X : Scheme.{u}} [IsIntegral X] {L : LineBundle X}

private lemma coordinate_of_global_section (v : Section L.val ⊤) {U : X.Opens}
    (hη : genericPoint X ∈ U) (t : Section L.val U) (ht : IsIso (sectionMap t)) :
    ∃ r : Γ(X, U), restrictSection (homOfLE le_top) v = r • t ∧
      germ (genericPoint X) (show genericPoint X ∈ (⊤ : X.Opens) from trivial) v =
        (X.presheaf.germ U (genericPoint X) hη r : X.functionField) •
          germ (genericPoint X) hη t := by
  obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff t).mp ht U le_rfl).surjective
    (restrictSection (homOfLE le_top) v)
  simp only [LineBundles.restrictSection_self] at hr
  refine ⟨r, hr.symm, ?_⟩
  exact (germ_restrict v (homOfLE le_top) (genericPoint X) hη).symm.trans
    ((congrArg (germ (genericPoint X) hη) hr.symm).trans (germ_smul t r _ hη))

private lemma globalGerm_injective (L : LineBundle X) :
    Function.Injective (germ (M := L.val) (genericPoint X)
      (show genericPoint X ∈ (⊤ : X.Opens) from trivial)) := by
  intro v w he
  apply L.val.isSheaf.section_ext
  intro x hx
  obtain ⟨U, hxU, t, ht⟩ := existsFrame L x
  let η := genericPoint X
  let hη := generic_mem hxU
  obtain ⟨r, hr, hrg⟩ := coordinate_of_global_section v hη t ht
  obtain ⟨s, hs, hsg⟩ := coordinate_of_global_section w hη t ht
  have hrs := (frameStalkEquiv t ht η hη).injective (hrg.symm.trans (he.trans hsg))
  have h := germ_injective_of_isIntegral X η hη hrs
  have hh : restrictSection (homOfLE le_top) v = restrictSection (homOfLE le_top) w :=
    hr.trans ((congrArg (fun r : Γ(X, U) ↦ r • t) h).trans hs.symm)
  exact ⟨U, le_top, hxU, hh⟩

private lemma divisorCycle_nonnegative [IsLocallyNoetherian X]
    (v : Section L.val ⊤)
    (s : RationalSection L.val)
    (hs : s.val = germ (genericPoint X) (show genericPoint X ∈ (⊤ : X.Opens) from trivial) v)
    (D : CartierDiv X) (W : WeilDiv X) (hD : IsSectionDivisor s D)
    (hW : IsDivisorCycle D W) (x : X) : 0 ≤ W.val x := by
  obtain ⟨U, hx, hη, t, ht, a, ha, heq⟩ := hD x
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨r, hr, hg⟩ := coordinate_of_global_section v hη t ht
  have har : (a : X.functionField) = X.presheaf.germ U (genericPoint X) hη r :=
    (frameStalkEquiv t ht _ hη).injective (ha.symm.trans (hs.trans hg))
  have hg' : (a : X.functionField) = X.germToFunctionField U r := har
  have hn : r ≠ 0 := fun h ↦ a.ne_zero (by rw [hg', h, map_zero])
  rw [hW x U hx a heq, hg']
  have h1 : Scheme.ord (1 : X.functionField) x = 0 := by
    by_cases hc : Order.coheight x = 1
    · rw [Scheme.ord_eq_iff hc one_ne_zero]
      simp
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hc 1
  simpa [h1, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using
    (Scheme.ord_le_smul hx hn (1 : X.functionField))

private theorem effectiveDegree (X : NormalProperCurve k) (W : WeilDiv X.scheme)
    (hW : ∀ x, 0 ≤ W.val x) :
    0 ≤ degreeValue X W ∧ (degreeValue X W = 0 → W = 0) := by
  let a (x : X.scheme) : ℤ := X.structureMap.residueDegree x • W.val x
  have ha (x : X.scheme) : 0 ≤ a x := nsmul_nonneg (hW x) _
  have hf : Function.HasFiniteSupport a :=
    W.val.finite_support.subset (fun x hx hz ↦ hx (by simp [a, hz]))
  change 0 ≤ ∑ᶠ x, a x ∧ ((∑ᶠ x, a x) = 0 → W = 0)
  refine ⟨finsum_nonneg ha, fun hz ↦ ?_⟩
  apply Subtype.ext
  ext x
  change W.val x = 0
  by_contra h
  have hc := W.property (a := x) h
  letI := residueAlgebra X x
  letI := CurveDivisorDegree.residueFieldFinite X x (closed_of_coheight_one X hc)
  have hp : 0 < X.structureMap.residueDegree x := by
    rw [X.structureMap.residueDegree_eq_finrank]
    exact Module.finrank_pos
  have hpos : 0 < a x := nsmul_pos (lt_of_le_of_ne (hW x) (Ne.symm h)) (Nat.ne_of_gt hp)
  exact (not_lt_of_ge (hz ▸ single_le_finsum x hf ha)) hpos

end Sections

section ProjectiveComparison

open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison Upper Lower Exponent)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model model_eq modelTwist)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open private chart_affine chart_covers line_quasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
open private eulerOfBound finrankZero eulerIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private abbrev lineModel (k : Type u) [Field k] :=
  Classical.choice (ProjectiveTwistCohomology.projectiveComparison (CommRingCat.of k) 1)

private def modelIso (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1) :
    X.scheme ≅ (Model (lineModel k).p).left :=
  (Over.forget _).mapIso (e ≪≫ eqToIso (model_eq (.of k) 1 (lineModel k).p))

private theorem modelIso_over (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1) :
    (modelIso X e).hom ≫ (Model (lineModel k).p).hom = X.structureMap :=
  Over.w (e ≪≫ eqToIso (model_eq (.of k) 1 (lineModel k).p)).hom

private theorem cohomologyAboveOne (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)
    (L : LineBundle X.scheme) (q : ℕ) (hq : 2 ≤ q) : IsZero (H X L.val q) := by
  let M := lineModel k
  let f := modelIso X e
  let U (i : Specs.SchemeFoundations.ProjectiveTwistCohomology.J.{u} 1) :
      X.scheme.Opens := f.hom ⁻¹ᵁ Specs.SchemeFoundations.ProjectiveTwistCohomology.Cover M.G i
  have hc : (⨆ i, U i) = ⊤ := f.hom.iSup_preimage_eq_top (chart_covers M.C)
  have ha (i) : IsAffineOpen (U i) := (chart_affine M.C (Finset.singleton_nonempty i.down)).preimage_of_isIso f.hom
  obtain ⟨cmp, -, -⟩ := AffineCoverCohomology.separatedCoverComparison X.structureMap U hc ha
  let K := (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue X.structureMap U).obj L.val
  have hz : IsZero (K.X q) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk X.structureMap) U L.val q (by simpa using hq)
  exact ((K.sc q).isZero_homology_of_isZero_X₂ hz).of_iso
    (cmp L.val (line_quasicoherent L.val L.property) q)

private def modelTwistLine (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)
    (d : ℤ) : LineBundle X.scheme := by
  let M := lineModel k
  let f := modelIso X e
  let h₀ := (ProjectiveTwistSheaves.twistCoordinates (.of k) 1 M.p).1 d
  exact ⟨_, LineBundles.pullbackIsLineBundle f.hom _ h₀⟩

private def modelTwistCohomology (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)
    (d : ℤ) (q : ℕ) :
    H X (modelTwistLine X e d).val q ≅
      Specs.SchemeFoundations.ProjectiveTwistCohomology.H (lineModel k).p d q := by
  let M := lineModel k
  let f := modelIso X e
  let P := Scheme.Modules.pushforward f.hom
  letI : P.IsEquivalence := (pushforwardEquiv f).isEquivalence_functor
  let α := (Scheme.Modules.pullbackPushforwardAdjunction f.hom).unit.app (modelTwist M.p d)
  have h := cohomologyPushforward f (Model M.p).hom (modelTwistLine X e d).val q
  rw [modelIso_over X e] at h
  exact h ≪≫ (baseCohomologyValue (Model M.p).hom ⊤ q).mapIso (asIso α).symm

private theorem modelTwist_H1 (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)
    (d : ℕ) : IsZero (H X (modelTwistLine X e d).val 1) := by
  letI : IsEmpty (Upper 1 d) := ⟨fun a ↦ by
    have h := a.property.resolve_left (by decide)
    have h₀ := h 0
    have h₁ := h 1
    have hsum := a.val.property
    rw [Fin.sum_univ_two] at hsum
    omega⟩
  letI : Subsingleton (Upper 1 d →₀ k) :=
    ⟨fun g h ↦ Finsupp.ext fun i ↦ isEmptyElim i⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (((modelTwistCohomology X e d 1).toLinearEquiv.trans ((lineModel k).upper d)).injective.subsingleton)

private def lowerEquiv (d : ℕ) : Lower 1 d ≃ Fin (d + 1) where
  toFun a := ⟨(a.val.val 0).toNat, by
    have h₀ := (a.property.resolve_left (by decide)) 0
    have h₁ := (a.property.resolve_left (by decide)) 1
    have h := a.val.property
    rw [Fin.sum_univ_two] at h
    omega⟩
  invFun i :=
    ⟨⟨(![(i.val : ℤ), (d : ℤ) - i.val] : Fin 2 → ℤ), by
        change ∑ j : Fin 2, (![↑(i.val), (d : ℤ) - i.val] : Fin 2 → ℤ) j = d
        simp [Fin.sum_univ_two]⟩,
      Or.inr (fun j ↦ by
        fin_cases j
        · simp
        · simp
          omega)⟩
  left_inv a := by
    have h₀ := (a.property.resolve_left (by decide)) 0
    have h := a.val.property
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    fin_cases j <;> simp <;> omega
  right_inv i := by ext; simp

private theorem eulerTwist (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)
    (d : ℕ) : eulerCharacteristicValue X (modelTwistLine X e d).val = (d : ℤ) + 1 := by
  letI := Fintype.ofEquiv (Fin (d + 1)) (lowerEquiv d).symm
  have hr : Module.finrank k (H X (modelTwistLine X e d).val 0) = d + 1 := by
    rw [((modelTwistCohomology X e d 0).toLinearEquiv.trans ((lineModel k).lower d)).finrank_eq,
      Module.finrank_finsupp_self, Fintype.card_congr (lowerEquiv d), Fintype.card_fin]
  change CurveDivisorDegree.eulerCharacteristic X _ = _
  rw [eulerOfBound X _ 2 (cohomologyAboveOne X e _), Finset.sum_range_succ, Finset.sum_range_one,
    hr, finrankZero (modelTwist_H1 X e d)]
  simp

private def zeroTwistIso (X : NormalProperCurve k)
    (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1) :
    (modelTwistLine X e 0).val ≅ unit X.scheme :=
  LineBundles.pullbackUnitIso (modelIso X e).hom

end ProjectiveComparison

section Degree

open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private eulerOfBound eulerIso zero_associated_isUnit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open Specs.SchemeFoundations.ProjectiveTwistCohomology (Lower)

variable (X : NormalProperCurve k)
variable (e : Over.mk X.structureMap ≅ projectiveSpace (Spec (.of k)) 1)

private def globalSectionsIso (M : X.scheme.Modules) :
    H X M 0 ≅ ((sections (⊤ : X.scheme.Opens)) ⋙ baseScalars X.structureMap ⊤).obj M :=
  ((baseScalars X.structureMap ⊤).mapIso
    (((sections (⊤ : X.scheme.Opens)).rightDerivedZeroIsoSelf).app M))

include e in
private theorem eulerUnit : eulerCharacteristicValue X (unit X.scheme) = 1 := by
  calc
    eulerCharacteristicValue X (unit X.scheme) =
        eulerCharacteristicValue X (modelTwistLine X e 0).val := (eulerIso X (zeroTwistIso X e)).symm
    _ = 1 := by simpa only [Nat.cast_zero, zero_add] using eulerTwist X e 0

include e in
private theorem exists_nonzero_global (L : LineBundle X.scheme)
    (h : 0 < eulerCharacteristicValue X L.val) : ∃ s : Section L.val ⊤, s ≠ 0 := by
  have he := eulerOfBound X L.val 2 (cohomologyAboveOne X e L)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at he
  have he' : (0 : ℤ) < (Module.finrank k (H X L.val 0) : ℤ) -
      (Module.finrank k (H X L.val 1) : ℤ) := by
    change 0 < CurveDivisorDegree.eulerCharacteristic X L.val at h
    simpa [he] using h
  have hpos : 0 < Module.finrank k (H X L.val 0) := by omega
  let : Nontrivial (H X L.val 0) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : H X L.val 0)
  let α := (globalSectionsIso X L.val).toLinearEquiv
  exact ⟨α v, fun h ↦ hv (α.injective (h.trans (map_zero α).symm))⟩

private theorem degree_of_nonzero_global {L : LineBundle X.scheme}
    (v : Section L.val ⊤) (hv : v ≠ 0) :
    0 ≤ eulerCharacteristicValue X L.val - eulerCharacteristicValue X (unit X.scheme) ∧
      (eulerCharacteristicValue X L.val = eulerCharacteristicValue X (unit X.scheme) →
        Nonempty (L.val ≅ unit X.scheme)) := by
  let η := genericPoint X.scheme
  let hη : η ∈ (⊤ : X.scheme.Opens) := trivial
  have hg : germ (M := L.val) η hη (0 : Section L.val ⊤) = 0 :=
    (L.val.presheaf.germ ⊤ η hη).hom.map_zero
  let s : RationalSection L.val := ⟨germ (M := L.val) η hη v, fun h ↦
    hv ((globalGerm_injective L) (h.trans hg.symm))⟩
  obtain ⟨D, hD⟩ := exists_sectionDivisor L s
  let W := CartierWeilComparison.toWeil X.scheme D
  have hW : IsDivisorCycle D W := fun x U hx f hf ↦
    CartierWeilComparison.toWeil_equation hf ⟨x, hx⟩
  obtain ⟨j⟩ := sectionDivisor_line hD
  have hdeg : degreeValue X W =
      eulerCharacteristicValue X L.val - eulerCharacteristicValue X (unit X.scheme) := by
    have hχ := (CurveDivisorDegree.eulerFormula X).2 D W (fun U f hf x ↦ hW x.val U x.property f hf)
    exact hχ.trans (congrArg (fun a ↦ a - eulerCharacteristicValue X (unit X.scheme)) (eulerIso X j).symm)
  have he := effectiveDegree X W (divisorCycle_nonnegative v s rfl D W hD hW)
  refine ⟨hdeg ▸ he.1, fun h ↦ ?_⟩
  have hw0 : W = 0 := he.2 (hdeg.trans (sub_eq_zero.mpr h))
  have hD0 : D = 0 := CartierWeilComparison.toWeil_injective X.normal (hw0.trans (map_zero _).symm)
  exact ⟨j ≪≫ eqToIso (congrArg associatedModule hD0) ≪≫ Classical.choice (zero_associated_isUnit X)⟩

include e in
private theorem degreeZero_trivial {L : LineBundle X.scheme}
    (hχ : eulerCharacteristicValue X L.val = eulerCharacteristicValue X (unit X.scheme)) :
    Nonempty (L.val ≅ unit X.scheme) := by
  have hpos : 0 < eulerCharacteristicValue X L.val := by rw [hχ, eulerUnit X e]; decide
  obtain ⟨v, hv⟩ := exists_nonzero_global X e L hpos
  exact (degree_of_nonzero_global X v hv).2 hχ

include e in
private theorem fieldToGlobal_bijective :
    Function.Bijective
      (((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appTop).hom : k →+* Γ(X.scheme, ⊤)) := by
  let R := Γ(X.scheme, ⊤)
  let f : k →+* R := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appLE ⊤ ⊤ le_top).hom
  letI : Algebra k R := f.toAlgebra
  have hr : Module.finrank k R = 1 := by
    have h := ((globalSectionsIso X (unit X.scheme)).toLinearEquiv).finrank_eq.symm
    change Module.finrank k R = _ at h
    rw [h, ← ((baseCohomologyValue X.structureMap ⊤ 0).mapIso (zeroTwistIso X e)).toLinearEquiv.finrank_eq]
    rw [((modelTwistCohomology X e 0 0).toLinearEquiv.trans ((lineModel k).lower 0)).finrank_eq]
    letI := Fintype.ofEquiv (Fin 1) (lowerEquiv 0).symm
    rw [Module.finrank_finsupp_self]
    change Fintype.card (Lower 1 ((0 : ℕ) : ℤ)) = 1
    rw [Fintype.card_congr (lowerEquiv 0), Fintype.card_fin]
  have hbij : Function.Bijective f := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr
  have hh : X.structureMap.appLE ⊤ (⊤ : X.scheme.Opens) le_top = X.structureMap.appTop := by
    change X.structureMap.appTop ≫ X.scheme.presheaf.map ((𝟙 (⊤ : X.scheme.Opens)).op) =
      X.structureMap.appTop
    simp
  simpa only [f, hh] using hbij

private theorem exists_nonzero_coordinate {n : ℕ} (q : Tuple X.scheme n) :
    ∃ i : Fin (n + 1),
      genericPoint X.scheme ∈ nonvanishing (q.sectionAt i) ∧ q.sectionAt i ≠ 0 := by
  have hcover := (LineBundles.generationCover _ _ _ _).mp q.generates
  have hη : genericPoint X.scheme ∈
      ⨆ i : ULift.{u} (Fin (n + 1)), nonvanishing (q.sectionAt i.down) := by
    rw [hcover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hη
  have hi' : q.sectionAt i.down ≠ 0 := by
    intro h
    let x := genericPoint X.scheme
    obtain ⟨U, hx, ⟨v⟩⟩ := q.line.property x
    obtain ⟨t, ht⟩ := (LineBundles.sectionsAsMaps X.scheme q.line.val U).surjective v.inv
    have ht' : IsIso (sectionMap t) := ht.symm ▸ v.isIso_inv
    letI : Nontrivial (ModuleStalk q.line.val x) :=
      (frameStalkEquiv t ht' x hx).injective.nontrivial
    have hh := (LineBundles.nonvanishingGerm X.scheme _ q.line.property ⊤ _ x trivial).mp hi
    rw [h] at hh
    simp [GermGenerates, germ] at hh
  exact ⟨i.down, hi, hi'⟩

include e in
private theorem no_trivial_closedImmersion_tuple
    {n : ℕ}
    (charts : StandardCharts (Spec (.of k)) n)
    (q : Tuple X.scheme n) (f : Over.mk X.structureMap ⟶ projectiveSpace (Spec (.of k)) n)
    (hf : IsClosedImmersion f.left) (hcoords : HasChartCoordinates charts q f)
    (nontriv : Nonempty (q.line.val ≅ unit X.scheme)) : False := by
  classical
  letI := hf
  let g : k →+* Γ(X.scheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appTop).hom
  have hg := fieldToGlobal_bijective X e
  let j := Classical.choice nontriv
  obtain ⟨i, -, hi'⟩ := exists_nonzero_coordinate X q
  let s := q.sectionAt i
  let r : Section (unit X.scheme) ⊤ := j.hom.app ⊤ s
  have hr : r ≠ 0 := fun h ↦ hi' ((ConcreteCategory.bijective_of_isIso
    (j.hom.app ⊤)).injective (h.trans ((j.hom.app ⊤).hom.map_zero).symm))
  obtain ⟨a, ha⟩ := hg.surjective r
  have ha0 : a ≠ 0 := fun h ↦ hr (ha.symm.trans (h ▸ map_zero g))
  have hu : IsUnit (show Γ(X.scheme, ⊤) from r) := ha ▸ (isUnit_iff_ne_zero.mpr ha0).map g
  have hframe : IsIso (sectionMap (M := unit X.scheme) r) := by
    apply (isIso_sectionMap_iff (M := unit X.scheme) (U := ⊤) r).mpr
    intro V hV
    have hh := hu.map (X.scheme.presheaf.map (homOfLE hV).op).hom
    obtain ⟨a, ha⟩ := hh
    change Function.Bijective (fun z : Γ(X.scheme, V) ↦
      z * (X.scheme.presheaf.map (homOfLE hV).op r))
    rw [← ha]
    exact a.mulRight_bijective
  have htop : nonvanishing (M := unit X.scheme) (U := ⊤) r = ⊤ := by
    apply top_unique
    apply le_sSup
    exact ⟨le_rfl, by simpa [restrictSection] using hframe⟩
  have hnv : nonvanishing s = ⊤ :=
    (nonvanishing_iso q.line.property (LineBundles.unitIsLineBundle X.scheme) j s).symm.trans htop
  have hpre : f.left ⁻¹ᵁ charts.opens i = ⊤ :=
    (hcoords i).choose.symm.trans hnv
  have hA : IsAffineOpen (charts.opens i) := by
    exact IsAffine.of_isIso (chartToSpec charts i).hom
  have hC := hA.preimage f.left
  rw [hpre] at hC
  letI : IsAffine ((⊤ : X.scheme.Opens).toScheme) := hC
  letI : IsAffine X.scheme := IsAffine.of_isIso (Scheme.topIso X.scheme).inv
  let a := RingEquiv.ofBijective g hg
  let iso : X.scheme ≅ Spec (.of k) :=
    X.scheme.isoSpec ≪≫ Scheme.Spec.mapIso a.toCommRingCatIso.op
  haveI : Subsingleton X.scheme := iso.hom.homeomorph.injective.subsingleton
  have hh : topologicalKrullDim X.scheme ≤ 0 := topologicalKrullDim_zero_of_discreteTopology X.scheme
  rw [X.isCurve.2.2.2] at hh
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hh

private theorem line_iso_of_same_degree {G : CommGroup (Pic X.scheme)} :
    letI : CommGroup (Pic X.scheme) := G
    ∀ (d : Additive (Pic X.scheme) →+ ℤ)
      (_one : ∀ h : IsLineBundle (unit X.scheme), (1 : Pic X.scheme) = picClass ⟨unit X.scheme, h⟩)
      (_hzero : ∀ L : LineBundle X.scheme, d (Additive.ofMul (picClass L)) = 0 →
        Nonempty (L.val ≅ unit X.scheme))
      (L N : LineBundle X.scheme),
      d (Additive.ofMul (picClass L)) = d (Additive.ofMul (picClass N)) → Nonempty (L.val ≅ N.val) := by
  intro d one hzero L N h
  obtain ⟨D, hD⟩ := Quotient.exists_rep (s := lineBundleIso X.scheme)
    ((picClass L : Pic X.scheme) / picClass N)
  change picClass D = _ at hD
  have hd : d (Additive.ofMul (picClass D)) = 0 := by
    rw [hD]
    change d (Additive.ofMul (picClass L) - Additive.ofMul (picClass N)) = 0
    rw [map_sub, h, sub_self]
  have hp : picClass D = 1 := (Quotient.sound (hzero D hd)).trans
    (one (LineBundles.unitIsLineBundle X.scheme)).symm
  have he : picClass L = picClass N := div_eq_one.mp (hD.symm.trans hp)
  exact @Quotient.exact _ (lineBundleIso _) L N he

/-- Divisor degree on the Picard group, with the projective-line vanishing and positivity. -/
theorem projectiveLineDegree : projectiveLineDegreeType.{u} := by
  intro k _ _ C _ _ p hdim ⟨e⟩
  let X := normalProperCurve p hdim e
  obtain ⟨G, hone, hmul, d, hdχ, hdcycle⟩ := CurveDivisorDegree.picardDegree X
  letI : CommGroup (Pic X.scheme) := G
  have hz (L : LineBundle X.scheme) (h : d (Additive.ofMul (picClass L)) = 0) :
      Nonempty (L.val ≅ unit X.scheme) := by
    apply degreeZero_trivial X e
    exact sub_eq_zero.mp ((hdχ L).symm.trans h)
  refine ⟨G, hone, hmul, d, fun L s D W hD hW ↦ degree_of_section d hdcycle L s D W hD hW,
    hz, ?_, ?_⟩
  · intro L hL
    let n := (d (Additive.ofMul (picClass L))).toNat
    have hn : (n : ℤ) = d (Additive.ofMul (picClass L)) := Int.toNat_of_nonneg hL
    let N := modelTwistLine X e n
    have hN : d (Additive.ofMul (picClass N)) = (n : ℤ) := by
      rw [hdχ N, eulerTwist X e n, eulerUnit X e, add_sub_cancel_right]
    obtain ⟨j⟩ := line_iso_of_same_degree X d hone hz L N (hn.symm.trans hN.symm)
    exact (modelTwist_H1 X e n).of_iso ((baseCohomologyValue p ⊤ 1).mapIso j)
  · intro n charts q f hf hc
    obtain ⟨i, -, hi⟩ := exists_nonzero_coordinate X q
    have hnonneg := (degree_of_nonzero_global X (q.sectionAt i) hi).1
    rw [← hdχ q.line] at hnonneg
    exact lt_of_le_of_ne hnonneg (fun h ↦ no_trivial_closedImmersion_tuple X e charts q f hf hc
      (hz q.line h.symm))

end Degree

end

end SchemeFoundations.ProjectiveLineDegreeAndTwists

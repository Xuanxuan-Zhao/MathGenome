import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveLineDualTwistFrames
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace SchemeFoundations.ProjectiveLineDualTwistFrames

open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.ProjectiveLineDualTwistFrames
open SchemeFoundations.LineBundleSpecs

open private isIso_sectionMap_iff homPresheafIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private appLE_of_hom_eq fractionSection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles


set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem res_smul {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (i : V ⟶ U) (r : Γ(X, U)) (s : Γ(L, U)) :
    restrictSection i (r • s) =
      X.presheaf.map i.op r • restrictSection i s :=
  L.map_smul _ _ _

private theorem res_comp {X : Scheme.{u}} {L : X.Modules} {U V W : X.Opens}
    (i : W ⟶ V) (j : V ⟶ U) (s : Γ(L, U)) :
    restrictSection i (restrictSection j s) = restrictSection (i ≫ j) s :=
  SchemeFoundations.LineBundles.restrictSection_comp i j s

private def frameEquiv {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) (V : Over U) :
    Γ(X, V.left) ≃ₗ[Γ(X, V.left)] Γ(L, V.left) :=
  LinearEquiv.ofBijective
    ((LinearMap.id : Γ(X, V.left) →ₗ[Γ(X, V.left)] Γ(X, V.left)).smulRight
      (restrictSection V.hom s))
    ((isIso_sectionMap_iff s).mp hs V.left V.hom.le)

private theorem frameEquiv_apply {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) (V : Over U) (r : Γ(X, V.left)) :
    frameEquiv s hs V r = r • restrictSection V.hom s := rfl

/-- Read the coefficient of the frame on each subopen. -/
private def dualFunctional {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) : HomOn L (unit X) U :=
  ⟨{ app := fun V ↦ AddCommGrpCat.ofHom (frameEquiv s hs V.unop).symm.toAddMonoidHom
     naturality := by
       intro V W i
       apply AddCommGrpCat.ext
       intro m
       change (frameEquiv s hs W.unop).symm (restrictSection i.unop.left m) =
         X.presheaf.map i.unop.left.op ((frameEquiv s hs V.unop).symm m)
       apply (frameEquiv s hs W.unop).injective
       rw [LinearEquiv.apply_symm_apply, frameEquiv_apply]
       conv_lhs => rw [← (frameEquiv s hs V.unop).apply_symm_apply m]
       rw [frameEquiv_apply]
       exact (res_smul i.unop.left _ _).trans
         (congrArg (_ • ·) (by rw [res_comp, Over.w])) },
    fun V r m ↦ (frameEquiv s hs V).symm.map_smul r m⟩

private def dualFrame {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) : Γ(dual L, U) :=
  (homPresheafIso L (unit X)).hom.app (op U) (dualFunctional s hs)

private theorem dualFunctional_apply_frame {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) (V : Over U) :
    (show Γ(X, V.left) from (dualFunctional s hs).val.apply V (restrictSection V.hom s)) =
      (1 : Γ(X, V.left)) := by
  change (frameEquiv s hs V).symm (restrictSection V.hom s) = _
  apply (frameEquiv s hs V).injective
  rw [LinearEquiv.apply_symm_apply, frameEquiv_apply, one_smul]

private theorem restrict_dualFrame {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) (i : V ⟶ U) :
    restrictSection i (dualFrame s hs) =
      (homPresheafIso L (unit X)).hom.app (op V) ((dualFunctional s hs).restrict i) := by
  exact (PresheafOfModules.naturality_apply (homPresheafIso L (unit X)).hom i.op
    (dualFunctional s hs)).symm

private theorem isFrame_dualFrame {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) : IsIso (sectionMap (dualFrame s hs)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V hV
  change Function.Bijective (fun r : Γ(X, V) ↦ r •
    restrictSection (homOfLE hV) (dualFrame s hs))
  rw [restrict_dualFrame]
  let i : V ⟶ U := homOfLE hV
  let d := (dualFunctional s hs).restrict i
  let e := (homPresheafIso L (unit X)).hom.app (op V)
  let E := (PresheafOfModules.evaluation (R := X.presheaf ⋙ forget₂ CommRingCat RingCat) (op V)).mapIso
    (homPresheafIso L (unit X))
  have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso E.hom
  change Function.Bijective (fun r : Γ(X, V) ↦ r • e d)
  simp_rw [← e.hom.map_smul]
  apply he.comp
  have heval (r : Γ(X, V)) :
      (r • d).val.apply (Over.mk (𝟙 V)) (restrictSection i s) = r := by
    change X.presheaf.map (𝟙 V).op r *
      (show Γ(X, V) from (dualFunctional s hs).val.apply ((Over.map i).obj (Over.mk (𝟙 V)))
        (restrictSection i s)) = r
    have he' := dualFunctional_apply_frame s hs ((Over.map i).obj (Over.mk (𝟙 V)))
    change (show Γ(X, V) from (dualFunctional s hs).val.apply ((Over.map i).obj (Over.mk (𝟙 V)))
      (restrictSection (𝟙 V ≫ i) s)) = (1 : Γ(X, V)) at he'
    let F (a : V ⟶ U) : Γ(X, V) :=
      (dualFunctional s hs).val.apply ((Over.map i).obj (Over.mk (𝟙 V))) (restrictSection a s)
    have hOne : F i = 1 := (congrArg F (Category.id_comp i)).symm.trans he'
    exact (congrArg (X.presheaf.map (𝟙 V).op r * ·) hOne).trans (by simp)
  constructor
  · intro a b hab
    simpa only [heval] using congrArg
      (fun f : HomOn L (unit X) V ↦
        (show Γ(X, V) from f.val.apply (Over.mk (𝟙 V)) (restrictSection i s))) hab
  · intro f
    refine ⟨f.val.apply (Over.mk (𝟙 V)) (restrictSection i s), ?_⟩
    apply homOn_ext
    intro W m
    let j : W ⟶ Over.mk (𝟙 V) := Over.homMk W.hom
    let t := restrictSection (W.hom ≫ i) s
    let r : Γ(X, W.left) := (frameEquiv s hs ((Over.map i).obj W)).symm m
    have hm : r • t = m := (frameEquiv s hs ((Over.map i).obj W)).apply_symm_apply m
    have hn := congr($(f.val.naturality j.op) (restrictSection i s))
    change f.val.apply W (restrictSection W.hom (restrictSection i s)) =
      X.presheaf.map W.hom.op (f.val.apply (Over.mk (𝟙 V)) (restrictSection i s)) at hn
    rw [res_comp] at hn
    change f.val.apply W t = _ at hn
    change X.presheaf.map W.hom.op (f.val.apply (Over.mk (𝟙 V)) (restrictSection i s)) * r =
      (show Γ(X, W.left) from f.val.apply W m)
    rw [← hn, mul_comm]
    exact (f.map_smul W r t).symm.trans (congrArg (f.val.apply W) hm)

private theorem dual_changeFrame {X : Scheme.{u}} {L : X.Modules} {U V W : X.Opens}
    {s : Γ(L, U)} {t : Γ(L, V)} (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (i : W ⟶ U) (j : W ⟶ V) (g : (Γ(X, W))ˣ)
    (h : restrictSection j t = (g : Γ(X, W)) • restrictSection i s) :
    restrictSection j (dualFrame t ht) =
      (↑g⁻¹ : Γ(X, W)) • restrictSection i (dualFrame s hs) := by
  rw [restrict_dualFrame, restrict_dualFrame, ← ((homPresheafIso L (unit X)).hom.app (op W)).hom.map_smul]
  apply congrArg ((homPresheafIso L (unit X)).hom.app (op W))
  apply homOn_ext
  intro O m
  let a : (Γ(X, O.left))ˣ := Units.map (X.presheaf.map O.hom.op).hom g
  have hh : restrictSection (O.hom ≫ j) t = (a : Γ(X, O.left)) • restrictSection (O.hom ≫ i) s := by
    have eq := congrArg (restrictSection O.hom) h
    rwa [res_smul O.hom, res_comp, res_comp] at eq
  change (frameEquiv t ht ((Over.map j).obj O)).symm m =
    (↑a⁻¹ : Γ(X, O.left)) *
      (show Γ(X, O.left) from (frameEquiv s hs ((Over.map i).obj O)).symm m)
  apply (frameEquiv t ht ((Over.map j).obj O)).injective
  rw [LinearEquiv.apply_symm_apply, frameEquiv_apply]
  change m = (_ : Γ(X, O.left)) • restrictSection (O.hom ≫ j) t
  rw [hh, smul_smul, mul_assoc, mul_comm _ (a : Γ(X, O.left)), ← mul_assoc,
    Units.inv_mul, one_mul]
  exact ((frameEquiv s hs ((Over.map i).obj O)).apply_symm_apply m).symm

private theorem polynomialGenerated {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n) :
    Specs.SchemeFoundations.ProjTwistingLine.GeneratedInDegreeOne D.algebra := by
  intro U
  rw [eq_top_iff]
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩ :
      D.algebra.grading U.1 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    exact mul_mem hp (Algebra.subset_adjoin ⟨⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _⟩, rfl⟩)

open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateProjectiveSpace constants)

private theorem projectiveLine_proper (k : Type u) [Field k] :
    IsProper (lineStructure k) := by
  let I := ULift.{u} (Fin 2)
  let G := MvPolynomial.homogeneousSubmodule I k
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.fieldModel k 1
  have hc : IsIso (CommRingCat.ofHom (constants k I)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a b h
      exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
    · intro p
      have hp : (p : MvPolynomial I k) ∈ G 0 := p.property
      change (p : MvPolynomial I k) ∈ MvPolynomial.homogeneousSubmodule I k 0 at hp
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
      obtain ⟨a, ha⟩ := hp
      exact ⟨a, Subtype.ext ha⟩
  let : Algebra.FiniteType (G 0) (MvPolynomial I k) := by
    classical
    use Finset.univ.image MvPolynomial.X
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro p hpTop
    clear hpTop
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (constants k I a)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h : IsProper (coordinateProjectiveSpace k I).hom := by
    change IsProper (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (constants k I)))
    infer_instance
  change IsProper (projectiveSpace (Spec (CommRingCat.of k)) 1).hom
  rw [← Over.w e.hom]
  infer_instance

private theorem app_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (h : V ≤ U) (r : Γ(Y, U)) :
    X.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app U r) =
      f.app V (Y.presheaf.map (homOfLE h).op r) := by
  exact (congrArg (fun m : Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ V) ↦ m r)
    (f.naturality (homOfLE h).op)).symm

/-- Carry the chart opens and their coordinates along a comparison of Proj gluings. -/
private def chartsWithGluing {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (H : RelativeProj.Gluing (Classical.choice C.pieces).algebra (projectiveSpace S n))
    (E : projectiveSpace S n ≅ projectiveSpace S n)
    (hE : ∀ U, H.ι.app U ≫ E.hom.left = C.gluing.ι.app U) :
    StandardCharts S n := by
  let f := E.hom.left
  letI : IsIso f := ((Over.forget S).mapIso E).isIso_hom
  let O (i : Fin (n+1)) := f ⁻¹ᵁ C.opens i
  have eqIso (i : Fin (n+1)) : (f.preimageIso (C.opens i)).hom =
      f.resLE (C.opens i) (O i) le_rfl := by
    rw [← cancel_mono (C.opens i).ι, Scheme.Hom.preimageIso_hom_ι,
      Scheme.Hom.resLE_comp_ι]
  refine {
    pieces := C.pieces
    gluing := H
    opens := O
    cover := f.iSup_preimage_eq_top C.cover
    affineIso := fun i ↦ f.preimageIso (C.opens i) ≪≫ C.affineIso i
    over := ?_
    coord := fun i j ↦ f.app (C.opens i) (C.coord i j)
    self := fun i ↦ by rw [C.self, map_one]
    affineCoordinates := ?_
    localOpen := ?_
    localCoord := ?_
    overlapUnit := ?_
    overlap := ?_ }
  · intro i
    change ((f.preimageIso (C.opens i)).hom ≫ (C.affineIso i).hom) ≫ _ = _
    rw [Category.assoc, C.over, Scheme.Hom.preimageIso_hom_ι_assoc, Over.w E.hom]
  · intro i
    obtain ⟨e, he, hc⟩ := C.affineCoordinates i
    refine ⟨e, he, fun j ↦ ?_⟩
    change (O i).topIso.hom ((((f.preimageIso (C.opens i)).hom ≫ (C.affineIso i).hom) ≫
      e.hom).appTop (AffineSpace.coord S (ULift.up j))) = _
    rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, eqIso]
    change (O i).topIso.hom ((f.resLE (C.opens i) (O i) le_rfl).app ⊤ _) = _
    rw [Scheme.Hom.resLE_app_top, CommRingCat.comp_apply, CommRingCat.comp_apply,
      Scheme.Hom.appLE_eq_app]
    exact (CommRingCat.hom_inv_apply (O i).topIso _).trans
      (congrArg (f.app (C.opens i)) (hc j))
  · intro U i
    change (H.ι.app U ≫ f) ⁻¹ᵁ C.opens i = _
    rw [hE U]
    exact C.localOpen U i
  · intro U i j
    obtain ⟨h, hh⟩ := C.localCoord U i j
    have eq : localChartInclusion H U i ≫ f = localChartInclusion C.gluing U i := by
      simp only [localChartInclusion, Category.assoc, hE U, f]
    have h' : ⊤ ≤ (localChartInclusion H U i) ⁻¹ᵁ O i := by
      change ⊤ ≤ (localChartInclusion H U i ≫ f) ⁻¹ᵁ C.opens i
      rw [eq]
      exact h
    refine ⟨h', ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appLE, appLE_of_hom_eq eq _ h]
    exact hh
  · intro i j
    change IsUnit ((projectiveSpace S n).left.presheaf.map
      (homOfLE (inf_le_left : O i ⊓ O j ≤ O i)).op (f.app _ (C.coord i j)))
    have e := app_restrict f (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i) (C.coord i j)
    exact e.symm ▸ (C.overlapUnit i j).map (f.app (C.opens i ⊓ C.opens j)).hom
  · intro i j l
    let R := (projectiveSpace S n).left.presheaf
    change R.map (homOfLE (inf_le_right : O i ⊓ O j ≤ O j)).op (f.app _ (C.coord j l)) *
      R.map (homOfLE (inf_le_left : O i ⊓ O j ≤ O i)).op (f.app _ (C.coord i j)) =
      R.map (homOfLE (inf_le_left : O i ⊓ O j ≤ O i)).op (f.app _ (C.coord i l))
    let W := C.opens i ⊓ C.opens j
    let r := f.app W
    exact (congrArg₂ (· * ·)
      (app_restrict f (inf_le_right : W ≤ C.opens j) (C.coord j l))
      (app_restrict f (inf_le_left : W ≤ C.opens i) (C.coord i j))).trans
        (((r.hom.map_mul _ _).symm.trans (congrArg r (C.overlap i j l))).trans
          (app_restrict f (inf_le_left : W ≤ C.opens i) (C.coord i l)).symm)

private def gluingAt {S : Scheme.{u}} {B : RelativeProj.QCGradedAlgebra S} {P Q : Over S}
    (h : P = Q) (H : RelativeProj.Gluing B Q) : RelativeProj.Gluing B P :=
  h.symm ▸ H

private theorem gluingAt_ι {S : Scheme.{u}} {B : RelativeProj.QCGradedAlgebra S}
    {P Q : Over S} (h : P = Q) (H : RelativeProj.Gluing B Q) (U : S.affineOpens) :
    (gluingAt h H).ι.app U ≫ (eqToIso h).hom.left = H.ι.app U := by
  subst Q
  simp [gluingAt]

private theorem exists_normalizedCharts (k : Type u) [Field k] :
    ∃ C : StandardCharts (base k) 1,
      let S := base k
      let B := (Classical.choice C.pieces).algebra
      ∃ (H : RelativeProj.Gluing B (Specs.SchemeFoundations.RelativeProj.relativeProj S B)),
        ProjTwistingLine.gluingModel B = some H ∧
        ∃ h : projectiveSpace S 1 = Specs.SchemeFoundations.RelativeProj.relativeProj S B,
          C.gluing = gluingAt h H := by
  let S := base k
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S 1
  let B := (Classical.choice C.pieces).algebra
  let h : projectiveSpace S 1 = Specs.SchemeFoundations.RelativeProj.relativeProj S B := by
    simp only [projectiveSpace, dite_eq_left C.pieces, B]
  obtain ⟨_, H, hh, _⟩ := SchemeFoundations.ProjTwistingLine.construction S B
    (polynomialGenerated (Classical.choice C.pieces))
  obtain ⟨e, he, _⟩ := SchemeFoundations.RelativeProj.uniqueGluing S B _ H C.gluing
  let E := eqToIso h ≪≫ e
  have hE (U : S.affineOpens) : (gluingAt h H).ι.app U ≫ E.hom.left = C.gluing.ι.app U := by
    change (gluingAt h H).ι.app U ≫ (eqToIso h).hom.left ≫ e.hom.left = _
    rw [← Category.assoc, gluingAt_ι]
    exact he U
  exact ⟨chartsWithGluing C (gluingAt h H) E hE, H, hh, h, rfl⟩

open MvPolynomial (X isHomogeneous_X)
open Specs.SchemeFoundations.ProjTwistingLine
  (LocalDegreeOne standardOpen standardOpen_le chartRatio TwistingData restrictModule)
open private chart_affineRatio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private abbrev variableOne {S : Scheme.{u}} (D : PolynomialPieces S 1)
    (U : S.affineOpens) (i : Fin 2) : LocalDegreeOne D.algebra U :=
  ⟨X i, isHomogeneous_X _ _⟩

private abbrev polynomialBasic {S : Scheme.{u}} (D : PolynomialPieces S 1)
    (U : S.affineOpens) (i : Fin 2) : (D.algebra.chart U).Opens :=
  letI := D.algebra.graded U.1
  Proj.basicOpen (D.algebra.grading U.1) (X i)

private abbrev polynomialFraction {S : Scheme.{u}} (D : PolynomialPieces S 1)
    (U : S.affineOpens) (i j : Fin 2) : Γ(D.algebra.chart U, polynomialBasic D U i) :=
  letI := D.algebra.graded U.1
  fractionSection (G := D.algebra.grading U.1) (isHomogeneous_X _ i) (isHomogeneous_X _ j)

/-- On the affine top, the coordinate sections of the chosen P07 line give the frames. -/
private theorem twistOnCharts {S : Scheme.{u}} (D : PolynomialPieces S 1)
    (G : RelativeProj.Gluing D.algebra (Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra))
    (L : (Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra).left.Modules) (d : TwistingData G L)
    (U : S.affineOpens)
    (O : Fin 2 → (Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra).left.Opens)
    (c : ∀ i (_j : Fin 2), Γ((Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra).left, O i))
    (hO : ∀ i, G.ι.app U ⁻¹ᵁ O i = polynomialBasic D U i)
    (htop : U.1 = ⊤)
    (hc : ∀ i j,
      (G.ι.app U).appLE (O i) (polynomialBasic D U i) (hO i).ge (c i j) =
        polynomialFraction D U i j) :
    ∃ s : ∀ i, Γ(L, O i),
      (∀ i, IsIso (sectionMap (s i))) ∧
      ∀ i j, restrictSection (homOfLE inf_le_right) (s j) =
        ((Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra).left.presheaf.map (homOfLE inf_le_left).op
          (c i j) : Γ((Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra).left, O i ⊓ O j)) •
          restrictSection (homOfLE inf_le_left) (s i) := by
  let f := G.ι.app U
  let R := Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra
  let x := variableOne D U
  have : IsIso U.1.ι := by
    rw [htop]
    exact inferInstanceAs (IsIso (Scheme.topIso S).hom)
  have : IsIso f := (G.isPullback U).isIso_snd_of_isIso
  have he : O = fun i ↦ standardOpen G U (x i) := by
    funext i
    change O i = f ''ᵁ polynomialBasic D U i
    rw [← hO i, f.image_preimage_eq_opensRange_inf, f.opensRange_of_isIso]
    exact (inf_eq_right.mpr le_top).symm
  subst O
  have hratio (i j : Fin 2) : c i j = chartRatio G U (x i) (x j) := by
    let V := polynomialBasic D U i
    have h := congrArg (fun r : Γ(D.algebra.chart U, V) ↦ (f.appIso V).inv r) (hc i j)
    have hh : f.appLE (f ''ᵁ V) V (hO i).ge ≫ (f.appIso V).inv = 𝟙 _ := by
      rw [f.appLE_appIso_inv]
      change R.left.presheaf.map (homOfLE (_ : f ''ᵁ V ≤ f ''ᵁ V)).op = _
      simp
      rfl
    have eq := congrArg (fun q : Γ(R.left, f ''ᵁ V) ⟶ Γ(R.left, f ''ᵁ V) ↦ q (c i j)) hh
    exact eq.symm.trans h
  refine ⟨fun i ↦ restrictModule (standardOpen_le G U (x i)) (d.sections U (x i)),
    fun i ↦ d.isFrame U (x i), ?_⟩
  intro i j
  rw [hratio]
  have hv := congrArg
    (restrictSection (M := L) (homOfLE (inf_le_left :
      standardOpen G U (x i) ⊓ standardOpen G U (x j) ≤ standardOpen G U (x i))))
    (d.value U (x i) (x j))
  rw [res_smul (homOfLE inf_le_left)] at hv
  change restrictSection (homOfLE inf_le_left)
      (restrictSection (homOfLE (standardOpen_le G U (x i))) (d.sections U (x j))) = _ at hv
  rw [res_comp] at hv
  change restrictSection (homOfLE inf_le_right)
    (restrictSection (homOfLE (standardOpen_le G U (x j))) (d.sections U (x j))) = _
  rw [res_comp]
  exact hv

/-- Transport the dual frame through the equality defining the shared dual twist. -/
private theorem framesAfterIdentification {S : Scheme.{u}} (D : PolynomialPieces S 1)
    (G : RelativeProj.Gluing D.algebra (Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra))
    (d : TwistingData G (ProjTwistingLine.twisting S D.algebra))
    (hL : IsLineBundle (ProjTwistingLine.twisting S D.algebra))
    (P : Over S) (h : P = Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra)
    (U : S.affineOpens) (htop : U.1 = ⊤)
    (O : Fin 2 → P.left.Opens) (c : ∀ i (_j : Fin 2), Γ(P.left, O i))
    (hO : ∀ i, (gluingAt h G).ι.app U ⁻¹ᵁ O i = polynomialBasic D U i)
    (hc : ∀ i j,
      ((gluingAt h G).ι.app U).appLE (O i) (polynomialBasic D U i)
          (hO i).ge (c i j) =
        polynomialFraction D U i j)
    (hcov : (⨆ i, O i) = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hg : ∀ i j, IsUnit (P.left.presheaf.map (homOfLE inf_le_left).op (c i j) :
      Γ(P.left, O i ⊓ O j))) :
    ∃ (M : LineBundle P.left)
      (_ : M.val = cast (congrArg (fun Z : Over S ↦ Z.left.Modules) h.symm)
        (dual (ProjTwistingLine.twisting S D.algebra)))
      (T : AffineFrames M.val (ULift.{u} (Fin 2))) (hT : T.opens = O ∘ ULift.down),
        ∀ i j, Units.map (P.left.presheaf.map
          (eqToHom (by simp only [hT, Function.comp_apply] :
            O i.down ⊓ O j.down = T.opens i ⊓ T.opens j)).op).hom
          (T.transition i j) = (hg i.down j.down).unit⁻¹ := by
  subst P
  let R := Specs.SchemeFoundations.RelativeProj.relativeProj S D.algebra
  let L := ProjTwistingLine.twisting S D.algebra
  obtain ⟨s, hs, hchange⟩ := twistOnCharts D G L d U O c hO htop hc
  let hl : IsLineBundle (dual L) := SchemeFoundations.LineBundles.dualIsLineBundle R.left L hL
  let T : AffineFrames (dual L) (ULift.{u} (Fin 2)) := {
    opens := O ∘ ULift.down
    cover := by
      apply le_antisymm le_top
      rw [← hcov]
      exact iSup_le (fun i ↦ le_iSup (O ∘ ULift.down) (ULift.up i))
    isAffine := fun i ↦ hAff i.down
    frame := fun i ↦ dualFrame (s i.down) (hs i.down)
    isFrame := fun i ↦ isFrame_dualFrame (s i.down) (hs i.down)
    transition := fun i j ↦ (hg i.down j.down).unit⁻¹
    transition_eq := fun i j ↦ by
      let i' := i.down
      let j' := j.down
      let W := O i' ⊓ O j'
      let g := (hg i' j').unit
      exact dual_changeFrame (hs i') (hs j') (homOfLE inf_le_left) (homOfLE inf_le_right) g
        ((hchange i' j').trans
          (congrArg (fun r : Γ(R.left, W) ↦ r • restrictSection (homOfLE inf_le_left) (s i'))
            (hg i' j').unit_spec).symm) }
  refine ⟨⟨dual L, hl⟩, rfl, T, rfl, fun i j ↦ ?_⟩
  apply Units.ext
  change R.left.presheaf.map (𝟙 (op (O i.down ⊓ O j.down))) (↑(hg i.down j.down).unit⁻¹) = _
  simp

open private lineChart_model from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

/-- The ordered transition for the transported dual of the actual twisting line. -/
theorem dualTwistFrames : DualTwistFramesStatement.{u} := by
  intro k _
  have := projectiveLine_proper k
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨C, H, hH, h, hG⟩ := exists_normalizedCharts k
  let S := base k
  let D := Classical.choice C.pieces
  let U : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  obtain ⟨hL, H', hH', ⟨d⟩⟩ := SchemeFoundations.ProjTwistingLine.construction S D.algebra
    (polynomialGenerated D)
  have he : H' = H := Option.some.inj (hH'.symm.trans hH)
  subst H'
  have normalized (G : RelativeProj.Gluing D.algebra (projectiveSpace S 1))
      (he : C.gluing = G) :
      ∃ hO : ∀ i, G.ι.app U ⁻¹ᵁ C.opens i =
        polynomialBasic D U i,
        ∀ i j, (G.ι.app U).appLE (C.opens i) (polynomialBasic D U i)
          (hO i).ge (C.coord i j) =
          polynomialFraction D U i j := by
    subst G
    exact ⟨C.localOpen U, fun i j ↦ chart_affineRatio C U i j (C.localOpen U i).ge⟩
  obtain ⟨hO, hc⟩ := normalized _ hG
  have hAff (i : Fin 2) : IsAffineOpen (C.opens i) := by
    have aux (b : Bool) : IsAffineOpen (C.opens (lineIndex b)) := by
      obtain ⟨a, _, _⟩ := lineChart_model k C b
      exact IsAffine.of_isIso a.inv
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact aux false
    · exact aux true
  obtain ⟨M, hM, T, hT, htransition⟩ := framesAfterIdentification
    D H d hL _ h U rfl C.opens C.coord hO hc C.cover hAff C.overlapUnit
  exact ⟨C, M, hM, T, hT, (C.overlapUnit 0 1).unit,
    (C.overlapUnit 0 1).unit_spec, htransition (ULift.up 0) (ULift.up 1)⟩

end SchemeFoundations.ProjectiveLineDualTwistFrames

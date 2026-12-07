import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ChowFirstChernAction
open Specs.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor

open private projectiveLineModel_isIntegral projectiveLineModel_dimension
  residueDegree_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private affineLine_order_coordinate stalkFractionOrder ord_ringEquiv
  coheight_eq_one_of_ne_generic order_generic_eq_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private generic_mem sectionDivisor_hasEquation
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

namespace SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor

universe u
noncomputable section
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] specializationOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace
open _root_.Specs.SchemeFoundations.ProjTwistingLine
open _root_.Specs.SchemeFoundations.RelativeProj (relativeProj QCGradedAlgebra Gluing)
open _root_.Specs.SchemeFoundations.GluedAffineLines (affineLine origin projectiveLineModel)
open MvPolynomial (X isHomogeneous_X)
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)

theorem projectiveLineGeometry : projectiveLineGeometryType.{u} := by
  intro k _ _
  let S := Spec (CommRingCat.of k)
  let P := projectiveSpace S 1
  letI : IsProper P.hom := ProperProjectiveSpace.isProper S 1
  have hN := noetherianOfFiniteType P.hom
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S 1
  obtain ⟨e, -⟩ := RelativeProjectiveSpace.projectiveLine k C
  letI : IsIntegral (projectiveLineModel k) := projectiveLineModel_isIntegral k
  letI : Nonempty P.left := ⟨e.hom (genericPoint (projectiveLineModel k))⟩
  have hI : IsIntegral P.left := isIntegral_of_isOpenImmersion e.inv
  have hd := projectiveLineModel_dimension k (e.hom ≫ P.hom)
  exact ⟨hI, hN, (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans hd⟩

open private gluing_chart_range irrelevant_le_span_variables awayι_appLE_fractionSection
  fractionSection lineIndex_ne
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

theorem polynomialGradingGeneratedInDegreeOne : polynomialGradingGeneratedInDegreeOneType.{u} := by
  intro S A U
  let B := A.algebra
  let T := Algebra.adjoin (B.grading U.1 0)
    (Set.range (fun x : B.grading U.1 1 ↦ (x : B.ring U.1)))
  apply top_unique
  intro f hfTop
  clear hfTop
  have hf : f ∈ Algebra.adjoin Γ(S, U.1) (Set.range (X : Fin 2 → B.ring U.1)) := by
    rw [MvPolynomial.adjoin_range_X]
    trivial
  change f ∈ T
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨⟨X i, isHomogeneous_X _ i⟩, rfl⟩
  | algebraMap r =>
    exact T.algebraMap_mem ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  | add _ _ _ _ hp hq => exact T.add_mem hp hq
  | mul _ _ _ _ hp hq => exact T.mul_mem hp hq


section Charts

variable (k : Type u) [Field k]

private abbrev fieldBase := Spec (CommRingCat.of k)
private abbrev baseOpen : (fieldBase k).affineOpens := ⟨⊤, isAffineOpen_top _⟩

variable (A : PolynomialPieces (fieldBase k) 1)

private abbrev polynomialProj := relativeProj (fieldBase k) A.algebra
private abbrev coordinate (i : Fin 2) : LocalDegreeOne A.algebra (baseOpen k) :=
  ⟨X i, isHomogeneous_X _ i⟩

private abbrev coefficientRing := Γ(fieldBase k, (baseOpen k).1)

private def chartGradingEquiv (i : Fin 2) :
    HomogeneousLocalization.Away (A.algebra.grading (baseOpen k).1) (coordinate k A i).val ≃+*
      Specs.SchemeFoundations.ProjectiveDehomogenization.DegreeZero (coefficientRing k) i := by
  let R := coefficientRing k
  let G := A.algebra.grading (baseOpen k).1
  let H := grading R 1
  let f : G →+*ᵍ H := { RingHom.id (MvPolynomial (Fin 2) R) with map_mem := fun hx ↦ hx }
  let g : H →+*ᵍ G := { RingHom.id (MvPolynomial (Fin 2) R) with map_mem := fun hx ↦ hx }
  let t : MvPolynomial (Fin 2) R := X i
  have hf : Submonoid.powers t ≤ (Submonoid.powers t).comap f := fun _ hx ↦ hx
  have hg : Submonoid.powers t ≤ (Submonoid.powers t).comap g := fun _ hx ↦ hx
  refine RingEquiv.ofRingHom (HomogeneousLocalization.map f hf)
    (HomogeneousLocalization.map g hg) ?_ ?_
  · ext x
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective x
    rfl
  · ext x
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective x
    rfl

private theorem chartGradingEquiv_ratio (i j : Fin 2) :
    chartGradingEquiv k A i
      (Specs.SchemeFoundations.ProjTwistingLine.ratio (A.algebra.grading (baseOpen k).1)
        (coordinate k A i).property (coordinate k A j).property) =
      Specs.SchemeFoundations.RelativeProjectiveSpace.ratio (coefficientRing k) i j :=
  rfl

private instance chartVariablesUnique (b : Bool) :
    Unique (CoordinateIndices (lineIndex b)) where
  default := ⟨lineIndex (!b), lineIndex_ne b⟩
  uniq z := by
    obtain ⟨z, hz⟩ := z
    apply Subtype.ext
    cases b <;> fin_cases z <;> first | rfl | exact (hz rfl).elim

private def chartPolynomialRingEquiv (b : Bool) :
    HomogeneousLocalization.Away (A.algebra.grading (baseOpen k).1)
      (coordinate k A (lineIndex b)).val ≃+* Polynomial k := by
  let i := lineIndex b
  letI : Unique (CoordinateIndices i) := chartVariablesUnique b
  let R := Γ(fieldBase k, (baseOpen k).1)
  exact (chartGradingEquiv k A i).trans <|
    (SchemeFoundations.ProjectiveDehomogenization.chartEquiv R i).symm.toRingEquiv.trans
    ((MvPolynomial.uniqueAlgEquiv R (CoordinateIndices i)).toRingEquiv.trans
      (Polynomial.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv))

private theorem chartPolynomialRingEquiv_ratio (b : Bool) :
    chartPolynomialRingEquiv k A b
      (Specs.SchemeFoundations.ProjTwistingLine.ratio (A.algebra.grading (baseOpen k).1)
        (coordinate k A (lineIndex b)).property (coordinate k A (lineIndex (!b))).property) =
      Polynomial.X := by
  let R := Γ(fieldBase k, (baseOpen k).1)
  let j : CoordinateIndices (lineIndex b) := ⟨lineIndex (!b), lineIndex_ne b⟩
  have h : (SchemeFoundations.ProjectiveDehomogenization.chartEquiv R (lineIndex b)) (X j) =
      Specs.SchemeFoundations.RelativeProjectiveSpace.ratio R (lineIndex b) j.val := by
    change Specs.SchemeFoundations.ProjectiveDehomogenization.ratios R (lineIndex b) (X j) =
      Specs.SchemeFoundations.RelativeProjectiveSpace.ratio R (lineIndex b) j.val
    exact (RelativeProjectiveSpace.laurentGrading R (lineIndex b)).2.2.2.2 j
  change Polynomial.map (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toRingHom
    ((MvPolynomial.uniqueAlgEquiv R (CoordinateIndices (lineIndex b)))
      ((SchemeFoundations.ProjectiveDehomogenization.chartEquiv R (lineIndex b)).symm
        (chartGradingEquiv k A (lineIndex b)
          (Specs.SchemeFoundations.ProjTwistingLine.ratio (A.algebra.grading (baseOpen k).1)
            (coordinate k A (lineIndex b)).property (coordinate k A (lineIndex (!b))).property)))) = _
  rw [chartGradingEquiv_ratio, ← h, AlgEquiv.symm_apply_apply]
  change Polynomial.map _ (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
    (fun _ ↦ Polynomial.X) (X j)) = _
  rw [MvPolynomial.eval₂_X, Polynomial.map_X]

private theorem covers_by_coordinates (G : Gluing A.algebra (polynomialProj k A)) (x : (polynomialProj k A).left) :
    ∃ i : Fin 2, x ∈ standardOpen G (baseOpen k) (coordinate k A i) := by
  let U := baseOpen k
  letI := A.algebra.graded U.1
  have h := gluing_chart_range G U
  have hx : x ∈ Set.range (G.ι.app U) := h.symm ▸ (by simp [U, baseOpen])
  obtain ⟨z, rfl⟩ := hx
  have hz : z ∈ ⨆ i : Fin 2, Proj.basicOpen (A.algebra.grading U.1) (X i) := by
    rw [show (⨆ i : Fin 2, Proj.basicOpen (A.algebra.grading U.1) (X i)) = ⊤ from
      Proj.iSup_basicOpen_eq_top _ _
        (irrelevant_le_span_variables _ fun _ _ ↦ Iff.rfl)]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
  exact ⟨i, ⟨z, hi, rfl⟩⟩

set_option maxHeartbeats 900000 in
private theorem coordinateChart (G : Gluing A.algebra (polynomialProj k A)) (b : Bool) :
    let U := baseOpen k
    let f := coordinate k A (lineIndex b)
    let g := coordinate k A (lineIndex (!b))
    let V := standardOpen G U f
    ∃ (j : affineLine k ⟶ (polynomialProj k A).left) (_ : IsOpenImmersion j)
      (h : (⊤ : (affineLine k).Opens) ≤ j ⁻¹ᵁ V),
      Set.range j = (V : Set (polynomialProj k A).left) ∧
      j.appLE V ⊤ h (chartRatio G U f g) = (Scheme.ΓSpecIso _).inv Polynomial.X := by
  intro U f g V
  let E := A.algebra.grading U.1
  let W := Proj.basicOpen E f.val
  let m := Proj.awayι E f.val f.property Nat.one_pos
  let l : A.algebra.chart U ⟶ (polynomialProj k A).left := G.ι.app U
  letI : IsOpenImmersion l := Specs.SchemeFoundations.ProjTwistingLine.chartOpenImmersion G U
  let r := CommRingCat.ofHom (chartPolynomialRingEquiv k A b).toRingHom
  let a := Spec.map r
  let j := a ≫ m ≫ l
  letI : IsIso r := (chartPolynomialRingEquiv k A b).toCommRingCatIso.isIso_hom
  have hmw : Set.range m = (W : Set (A.algebra.chart U)) := by
    change Set.range ((Proj.basicOpenIsoSpec E f.val f.property Nat.one_pos).inv ≫ W.ι) = _
    let b := (Proj.basicOpenIsoSpec E f.val f.property Nat.one_pos).inv
    have hbs : Function.Surjective (b : _ → _) := b.homeomorph.surjective
    change Set.range ((W.ι : _ → _) ∘ (b : _ → _)) = _
    rw [hbs.range_comp, W.range_ι]
  have hj : Set.range j = (V : Set (polynomialProj k A).left) := by
    change Set.range (((l : _ → _) ∘ (m : _ → _)) ∘ (a : _ → _)) = (l : _ → _) '' (W : Set _)
    have has : Function.Surjective (a : _ → _) := a.homeomorph.surjective
    rw [has.range_comp, Set.range_comp, hmw]
  have h : (⊤ : (affineLine k).Opens) ≤ j ⁻¹ᵁ V := by
    intro z _
    change j z ∈ (V : Set _)
    rw [← hj]
    exact ⟨z, rfl⟩
  refine ⟨j, inferInstance, h, hj, ?_⟩
  have hl : W ≤ l ⁻¹ᵁ V := (l.preimage_image_eq W).ge
  have hm : ⊤ ≤ m ⁻¹ᵁ W := by
    intro z _
    change m z ∈ (W : Set _)
    rw [← hmw]
    exact ⟨z, rfl⟩
  have ha : ⊤ ≤ a ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away E f.val))).Opens) := by simp
  have hml : ⊤ ≤ (m ≫ l) ⁻¹ᵁ V := hm.trans (m.preimage_mono hl)
  rw [← Scheme.Hom.appLE_comp_appLE a (m ≫ l) V ⊤ ⊤ hml ha,
    ← Scheme.Hom.appLE_comp_appLE m l V W ⊤ hl hm]
  change (a.appLE ⊤ ⊤ ha)
    ((m.appLE W ⊤ hm) ((l.appLE (l ''ᵁ W) W (l.preimage_image_eq W).ge) ((l.appIso W).inv _))) = _
  rw [← Scheme.Hom.appIso_hom', Iso.inv_hom_id_apply]
  change (a.appLE ⊤ ⊤ ha) (m.appLE W ⊤ hm (fractionSection f.property g.property)) = _
  rw [awayι_appLE_fractionSection f.property g.property]
  have ha' : a.appLE ⊤ ⊤ ha = a.appTop := by simp [Scheme.Hom.appTop, Scheme.Hom.appLE]
  rw [ha']
  change (Spec.map r).appTop ((Scheme.ΓSpecIso _).inv _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg (Scheme.ΓSpecIso _).inv (chartPolynomialRingEquiv_ratio k A b)

end Charts

variable {k : Type u} [Field k] {C : Scheme.{u}}

private theorem closed_residue_degree [IsAlgClosed k] (p : C ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (x : C) (hx : IsClosed ({x} : Set C)) : p.residueDegree x = 1 := by
  let z := IsLocalRing.closedPoint k
  have H := congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) ↦ g.residueDegree z)
    (pointOfClosedPoint_comp p x hx)
  rw [residueDegree_comp, pointOfClosedPoint_apply, Scheme.Hom.residueDegree_id] at H
  exact Nat.eq_one_of_dvd_one ⟨_, H.symm⟩

private theorem polynomial_chart_order [IsIntegral C] [IsNoetherian C]
    (hd : topologicalKrullDim C = 1) (U : C.Opens) [Nonempty U] (v : Γ(C, U)) (hv : v ≠ 0)
    (j : affineLine k ⟶ C) [IsOpenImmersion j]
    (h : (⊤ : (affineLine k).Opens) ≤ j ⁻¹ᵁ U)
    (hc : j.appLE U ⊤ h v = (Scheme.ΓSpecIso _).inv Polynomial.X) :
    ∀ z : affineLine k,
      Scheme.ord (C.germToFunctionField U v) (j z) =
        @ite ℤ (z = origin k) (Classical.propDecidable _) 1 0 := by
  classical
  intro z
  have hz := h (show z ∈ (⊤ : (affineLine k).Opens) by trivial)
  let r := C.presheaf.germ U (j z) hz v
  have hnon : j (origin k) ≠ genericPoint C := by
    intro he
    have hη := j.isOpenEmbedding.injective (he.trans (genericPoint_eq_of_isOpenImmersion j).symm)
    have hp : (origin k).asIdeal = ⊥ := by rw [hη, genericPoint_eq_bot_of_affine]; rfl
    exact Polynomial.X_ne_zero (show (Polynomial.X : Polynomial k) ∈ (⊥ : Ideal (Polynomial k))
      from hp ▸ Ideal.mem_span_singleton_self _)
  by_cases hdim : Order.coheight (j z) = 1
  · have hr : r ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral C (j z) hz)).mpr hv
    have he := stalkFractionOrder (j z) hdim hr (one_ne_zero : (1 : C.presheaf.stalk (j z)) ≠ 0)
    have hcomp : C.presheaf.germ U (j z) hz ≫ j.stalkMap z =
        j.appLE U ⊤ h ≫ (affineLine k).presheaf.germ ⊤ z trivial := by
      rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    have hstalk : j.stalkMap z r = StructureSheaf.toStalk (Polynomial k) z Polynomial.X := by
      have H := congrArg (fun m : Γ(C, U) ⟶ (affineLine k).presheaf.stalk z ↦ m v) hcomp
      change _ = (affineLine k).presheaf.germ ⊤ z trivial (j.appLE U ⊤ h v) at H
      rw [hc] at H
      exact H
    change Scheme.ord (algebraMap _ C.functionField (C.presheaf.germ U (j z) hz v) / _) (j z) = _ at he
    rw [map_one, div_one, C.algebraMap_germ_eq_germToFunctionField hz v, Ring.ord_one,
      ← ord_ringEquiv (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv r] at he
    change _ = ((Ring.ord _ (j.stalkMap z r)).toNat : ℤ) - _ at he
    rw [hstalk, affineLine_order_coordinate k z] at he
    by_cases hh : z = origin k <;> simpa [hh] using he
  · have hz' : z ≠ origin k := fun h ↦ hdim (h ▸ coheight_eq_one_of_ne_generic hd hnon)
    rw [ite_eq_right hz']
    exact Scheme.ord_eq_zero_of_coheight_neq_one hdim _

theorem coordinateDivisor : coordinateDivisorType.{u} := by
  classical
  dsimp only [coordinateDivisorType]
  intro k _ _ A hP _ _
  let P := polynomialProj k A
  let C := P.left
  let S := fieldBase k
  let U := baseOpen k
  let f := coordinate k A
  have hd : topologicalKrullDim C = 1 := by
    change topologicalKrullDim (relativeProj S A.algebra).left = 1
    rw [← hP]
    exact (projectiveLineGeometry k).2.2
  letI : IsProper P.hom := by
    change IsProper (relativeProj S A.algebra).hom
    rw [← hP]
    exact ProperProjectiveSpace.isProper S 1
  obtain ⟨hL, G, hG, ⟨d⟩⟩ := ProjTwistingLine.construction S A.algebra (polynomialGradingGeneratedInDegreeOne A)
  let V (i : Fin 2) := standardOpen G U (f i)
  obtain ⟨j₀, hj₀, _, hr₀, _⟩ := coordinateChart k A G false
  obtain ⟨j₁, hj₁, hj, hr₁, hc⟩ := coordinateChart k A G true
  let x := j₁ (origin k)
  have hx : x ∈ V 1 := by
    change x ∈ (standardOpen G (baseOpen k) (coordinate k A (lineIndex true)) : Set C)
    rw [← hr₁]
    exact ⟨origin k, rfl⟩
  have hx₀ : j₀ (origin k) ∈ V 0 := by
    change j₀ (origin k) ∈ (standardOpen G (baseOpen k) (coordinate k A (lineIndex false)) : Set C)
    rw [← hr₀]
    exact ⟨origin k, rfl⟩
  have hη (i : Fin 2) : genericPoint C ∈ V i := by
    fin_cases i
    · exact generic_mem hx₀
    · exact generic_mem hx
  let t (i : Fin 2) : Section (twisting S A.algebra) (V i) :=
    restrictModule (standardOpen_le G U (f i)) (d.sections U (f i))
  have ht (i : Fin 2) : IsIso (sectionMap (t i)) := d.isFrame U (f i)
  let F := frameStalkEquiv (t 0) (ht 0) (genericPoint C) (hη 0)
  have hF : F 1 = germ (genericPoint C) (hη 0) (t 0) := by
    change (1 : StalkRing (genericPoint C)) • germ (genericPoint C) (hη 0) (t 0) = _
    exact one_smul _ _
  let s : RationalSection (twisting S A.algebra) :=
    ⟨germ (genericPoint C) (hη 0) (t 0),
      fun e ↦ one_ne_zero (F.injective (hF.trans (e.trans F.map_zero.symm)))⟩
  obtain ⟨D, hD, _⟩ := ChowFirstChernAction.sectionDivisorExists ⟨_, hL⟩ s
  obtain ⟨W, hW, _⟩ := ChowFirstChernAction.divisorCycleExists D
  let v := chartRatio G U (f 1) (f 0)
  letI : Nonempty (V 1) := ⟨⟨x, hx⟩⟩
  have hv : v ≠ 0 := by
    intro he
    change j₁.appLE (V 1) ⊤ hj v = _ at hc
    rw [he, map_zero] at hc
    let i := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv
    have hX : i Polynomial.X ≠ 0 :=
      (map_ne_zero_iff i.hom (ConcreteCategory.bijective_of_isIso i).1).mpr Polynomial.X_ne_zero
    exact hX hc.symm
  let a := Units.mk0 (C.germToFunctionField (V 1) v)
    ((map_ne_zero_iff _ (C.germToFunctionField_injective (V 1))).mpr hv)
  have he₀ : HasEquation D (V 0) 1 :=
    sectionDivisor_hasEquation hD (hη 0) (t 0) (ht 0) 1 (one_smul _ _).symm
  have he₁ : HasEquation D (V 1) a := by
    apply sectionDivisor_hasEquation hD (hη 1) (t 1) (ht 1) a
    let h₀ := standardOpen_le G U (f 0)
    let h₁ := standardOpen_le G U (f 1)
    let w := d.sections U (f 0)
    have hval : restrictModule h₁ w = v • t 1 := d.value U (f 1) (f 0)
    change germ (genericPoint C) (hη 0) (restrictModule h₀ w) = _
    calc
      _ = germ (genericPoint C) (h₀ (hη 0)) w :=
        TopCat.Presheaf.germ_res_apply _ (homOfLE h₀) (genericPoint C) (hη 0) w
      _ = germ (genericPoint C) (hη 1) (restrictModule h₁ w) :=
        (TopCat.Presheaf.germ_res_apply _ (homOfLE h₁) (genericPoint C) (hη 1) w).symm
      _ = germ (genericPoint C) (hη 1) (v • t 1) := congrArg (germ (genericPoint C) (hη 1)) hval
      _ = (a : C.functionField) • germ (genericPoint C) (hη 1) (t 1) :=
        PresheafOfModules.germ_smul (R := C.presheaf) (twisting S A.algebra).val
          (genericPoint C) (V 1) (hη 1) v (t 1)
  have hord := polynomial_chart_order hd (V 1) v hv j₁ hj hc
  have hWx : W.val x = 1 := by
    rw [hW x (V 1) hx a he₁]
    exact (hord (origin k)).trans (ite_eq_left rfl)
  have hclosed : IsClosed ({x} : Set C) := by
    apply IntegralCurves.isClosed_singleton_of_ne_genericPoint hd
    intro he
    apply one_ne_zero (α := ℤ)
    calc
      1 = W.val x := hWx.symm
      _ = Scheme.ord a.val x := hW x (V 1) hx a he₁
      _ = Scheme.ord a.val (genericPoint C) :=
        congrArg (fun y : C ↦ Scheme.ord a.val y) he
      _ = 0 := order_generic_eq_zero _
  refine ⟨G, d, hη 0, x, s, D, W, hG, hx, hclosed, closed_residue_degree P.hom x hclosed,
    rfl, hD, hW, ?_⟩
  intro y
  by_cases h : y = x
  · subst y
    exact hWx.trans (ite_eq_left rfl).symm
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := covers_by_coordinates k A G y
  fin_cases i
  · rw [hW y (V 0) hi 1 he₀, Units.val_one]
    have H := Scheme.ord_mul (x := y) (one_ne_zero : (1 : C.functionField) ≠ 0) one_ne_zero
    rw [one_mul] at H
    omega
  · obtain ⟨z, rfl⟩ : y ∈ Set.range j₁ := hr₁.symm ▸ hi
    rw [hW _ (V 1) hi a he₁]
    exact (hord z).trans (ite_eq_right (fun h' ↦ h (congrArg j₁ h')))


end

end SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor

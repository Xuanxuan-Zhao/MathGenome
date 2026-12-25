import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PlaneCurve
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Charts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Polynomial
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Smooth.LocalJacobianCriterion
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import Mathlib.RingTheory.Ideal.Basis
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

noncomputable section

open AlgebraicGeometry
open CategoryTheory hiding evaluation
open Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace JointGeometry.PlaneCurveCharts

open Specs.JointGeometry.PlaneCurveCharts
open Specs.JointGeometry.PlaneCurve (Data scheme inclusion structureMap standardOpen ideal)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading CoordinateIndices)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart chartEquation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates ratios dehomogenize)

open private projStructureMapIsProper from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
open private polynomialCover from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private chart_structure from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
open private regularStalks_of_smooth from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {k : Type u} [Field k]

private theorem ambientAffine (i : Fin 3) : IsAffineOpen (fixedChart k i) :=
  Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X k i) one_pos

theorem chartCover : ChartCover.{u} := by
  intro k _ C
  letI := PlaneCurve.inclusion_closed C
  exact ⟨fun i => (ambientAffine i).preimage (inclusion C),
    (inclusion C).iSup_preimage_eq_top (polynomialCover k 2)⟩

theorem proper : Proper.{u} := by
  intro k _ C
  letI : IsClosedImmersion (inclusion C) := PlaneCurve.inclusion_closed C
  letI : IsProper (Specs.SchemeFoundations.RelativeProjectiveSpace.affineProj (.of k) 2).hom :=
    projStructureMapIsProper (grading k 2) (by
      change Function.Bijective (fun a : k =>
        (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ : grading k 2 0))
      refine ⟨fun a b h => MvPolynomial.C_injective _ _ (congrArg Subtype.val h), ?_⟩
      intro f
      exact ⟨f.val.coeff 0, Subtype.ext
        ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr f.property)).symm⟩)
  change IsProper (inclusion C ≫ _)
  infer_instance

private def ambientPolynomials (i : Fin 3) :
    Coordinates k i ≃+* Γ(Proj (grading k 2), fixedChart k i) :=
  (SchemeFoundations.ProjectiveDehomogenization.chartEquiv k i).toRingEquiv.trans
    (Proj.basicOpenIsoAway _ _ (MvPolynomial.isHomogeneous_X k i) one_pos).commRingCatIsoToRingEquiv

private theorem polynomialKernel (C : Data k) (i : Fin 3) :
    RingHom.ker (chartPolynomials C i) = Ideal.span {equation C i} := by
  let f := ((inclusion C).app (fixedChart k i)).hom
  let e := ambientPolynomials (k := k) i
  change Ideal.comap e.toRingHom (RingHom.ker f) = _
  have hk : RingHom.ker f = Ideal.span {chartEquation C.equation i} :=
    SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartKernel_eq_span
      C.equation (ideal C) rfl i
  have he : e (equation C i) = chartEquation C.equation i := rfl
  rw [hk, ← he, ← Set.image_singleton]
  change Ideal.comap e.toRingHom (Ideal.span (e.toRingHom '' {equation C i})) = _
  rw [← Ideal.map_span, Ideal.comap_map_of_bijective e.toRingHom e.bijective]

private theorem polynomialSurjective (C : Data k) (i : Fin 3) :
    Function.Surjective (chartPolynomials C i) := by
  letI := PlaneCurve.inclusion_closed C
  exact ((inclusion C).app_surjective _ (ambientAffine i)).comp (ambientPolynomials i).surjective

private def chartEquiv (C : Data k) (i : Fin 3) :
    ChartRing C i ≃+* Γ(scheme C, standardOpen C i) :=
  RingEquiv.ofBijective (Ideal.Quotient.lift _ (chartPolynomials C i) (polynomialKernel C i).ge)
    ⟨(Ideal.injective_lift_iff _).mpr (polynomialKernel C i),
     by
      intro z
      obtain ⟨p, rfl⟩ := polynomialSurjective C i z
      exact ⟨Ideal.Quotient.mk _ p, rfl⟩⟩

set_option maxHeartbeats 800000 in
private theorem ambientScalars (i : Fin 3) :
    CommRingCat.ofHom (MvPolynomial.C : k →+* Coordinates k i) ≫
      CommRingCat.ofHom (ambientPolynomials (k := k) i).toRingHom =
        (Scheme.ΓSpecIso (.of k)).inv ≫
          (Specs.SchemeFoundations.RelativeProjectiveSpace.affineProj (.of k) 2).hom.appLE
            ⊤ (fixedChart k i) (by simp) := by
  let V := fixedChart k i
  let f : Proj (grading k 2) ⟶ Spec (.of k) :=
    Specs.SchemeFoundations.ProjAffineBaseChange.structureMap (grading k 2)
  let e := Proj.basicOpenIsoSpec (grading k 2) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X k i) one_pos
  let phi := CommRingCat.ofHom
    (algebraMap k (Specs.SchemeFoundations.ProjectiveDehomogenization.DegreeZero k i))
  have h : V.ι ≫ f = e.hom ≫ Spec.map phi :=
    e.inv_comp_eq.mp (chart_structure _ (MvPolynomial.isHomogeneous_X k i) one_pos)
  have hres : V.ι.appTop ≫ V.topIso.hom =
      (Proj (grading k 2)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp, ← op_comp]
    rfl
  have ha : f.appTop ≫ V.ι.appTop = (Spec.map phi).appTop ≫ e.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop]
  have hb : CommRingCat.ofHom (MvPolynomial.C : k →+* Coordinates k i) ≫
      CommRingCat.ofHom (ambientPolynomials (k := k) i).toRingHom =
      phi ≫ Proj.awayToSection (grading k 2) (MvPolynomial.X i) := by
    ext a
    change Proj.awayToSection _ _ ((SchemeFoundations.ProjectiveDehomogenization.chartEquiv k i)
      (algebraMap k (Coordinates k i) a)) = _
    rw [AlgEquiv.commutes]
    rfl
  rw [hb]
  change _ = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
    (Proj (grading k 2)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  rw [← hres, ← Category.assoc f.appTop, ha]
  simp only [Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Proj.basicOpenIsoSpec_hom,
    Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
  simp [V]

private theorem chartScalars (C : Data k) (i : Fin 3) (a : k) :
    chartEquiv C i (algebraMap k (ChartRing C i) a) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫
        (structureMap C).appLE ⊤ (standardOpen C i) (by simp)) a := by
  have h := congrArg (fun f : CommRingCat.of k ⟶ _ =>
    ((inclusion C).app (fixedChart k i)) (f a)) (ambientScalars (k := k) i)
  change chartPolynomials C i (MvPolynomial.C a) = _
  refine h.trans ?_
  have hc := Scheme.Hom.appLE_comp_appLE (inclusion C)
    (Specs.SchemeFoundations.RelativeProjectiveSpace.affineProj (.of k) 2).hom
    ⊤ (fixedChart k i) (standardOpen C i) (by simp) le_rfl
  have h' : (inclusion C).appLE (fixedChart k i) (standardOpen C i) le_rfl =
      (inclusion C).app (fixedChart k i) := Scheme.Hom.appLE_eq_app ..
  rw [h'] at hc
  exact ConcreteCategory.congr_hom hc ((Scheme.ΓSpecIso (.of k)).inv a)

theorem chartPresentation : ChartPresentation.{u} := by
  intro k _ C i
  exact ⟨chartEquiv C i, rfl, chartScalars C i⟩

private theorem equation_ne_zero (C : Data k) (i : Fin 3) : equation C i ≠ 0 := by
  intro h
  apply SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartEquation_ne_zero
    C.equation C.nonzero i
  change ratios k i (equation C i) = 0
  rw [h, map_zero]

private theorem chartDimension (C : Data k) (i : Fin 3)
    [Nontrivial (ChartRing C i)] : ringKrullDim (ChartRing C i) = 1 := by
  let R := Coordinates k i
  let I : Ideal R := Ideal.span {equation C i}
  obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  letI := hm
  have hcard : Nat.card (Indices i) = 2 := by
    rw [← Nat.card_congr (SchemeFoundations.RelativeProjectiveSpace.coordinateIndicesEquiv i)]
    simp
  have hd : ringKrullDim R = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, hcard]
    rfl
  have hh : (m.height : WithBot ℕ∞) = ringKrullDim R := by
    rw [AdvCommAlg.Smooth.polynomial_maximal_height k _ m hm, hcard, hd]
    rfl
  have h := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (equation_ne_zero C i)) hh
    (him (Ideal.subset_span (Set.mem_singleton _)))
  change ringKrullDim (ChartRing C i) + 1 = ringKrullDim R at h
  rw [hd] at h
  exact (ENat.WithBot.add_one_cancel).mp (h.trans (by norm_num : (2 : WithBot ℕ∞) = 1 + 1))

theorem dimension : Dimension.{u} := by
  intro k _ C h
  letI : IsIntegral (scheme C) := PlaneCurve.integral_of_geometricallyIntegral C h
  obtain ⟨x⟩ := (inferInstance : Nonempty (scheme C))
  obtain ⟨i, hi⟩ : ∃ i, x ∈ standardOpen C i := by
    have hmem : x ∈ (⨆ i, standardOpen C i) := by rw [(chartCover C).2]; trivial
    exact Opens.mem_iSup.mp hmem
  let U := standardOpen C i
  let hU := (chartCover C).1 i
  letI : Nonempty U := ⟨⟨x, hi⟩⟩
  letI : Nontrivial Γ(scheme C, U) := inferInstance
  letI : Nontrivial (ChartRing C i) := (chartEquiv C i).symm.injective.nontrivial
  letI : IsProper (structureMap C) := proper C
  rw [← SchemeFoundations.IntegralSchemeDimension.open_dimension k
    (scheme C) (structureMap C) U,
    hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum Γ(scheme C, standardOpen C i)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← (chartEquiv C i).ringKrullDim]
  exact chartDimension C i

theorem normal : Normal.{u} := by
  intro k _ C hs hg x
  letI : IsIntegral (scheme C) := PlaneCurve.integral_of_geometricallyIntegral C hg
  letI : Smooth (structureMap C) := hs
  letI := regularStalks_of_smooth (structureMap C) x
  apply AdvCommAlg.Normality.regularLocal_low_dimension_integrallyClosed
  rw [ringKrullDim_stalk_eq_coheight,
    ← Order.coheight_orderIso (irreducibleSetEquivPoints (α := scheme C)).symm]
  exact (Order.coheight_le_krullDim _).trans_eq (dimension C hg)


theorem closedPointDVR : ClosedPointDVR.{u} := by
  intro k _ C hs hg P
  letI : IsIntegral (scheme C) := PlaneCurve.integral_of_geometricallyIntegral C hg
  letI : Smooth (structureMap C) := hs
  letI : IsProper (structureMap C) := proper C
  let X := scheme C
  have hne : P.val ≠ genericPoint X := by
    intro h
    have hclosed : IsClosed ({genericPoint X} : Set X) := h ▸ P.property
    have hu : ({genericPoint X} : Set X) = Set.univ :=
      hclosed.closure_eq.symm.trans (genericPoint_spec X).def
    haveI : Subsingleton (↥X) := ⟨fun y z => by
      have hy : y = genericPoint X := Set.mem_singleton_iff.mp (hu.symm ▸ Set.mem_univ y)
      have hz : z = genericPoint X := Set.mem_singleton_iff.mp (hu.symm ▸ Set.mem_univ z)
      exact hy.trans hz.symm⟩
    haveI : Subsingleton (IrreducibleCloseds X) :=
      (irreducibleSetEquivPoints (α := X)).injective.subsingleton
    letI : Nonempty (IrreducibleCloseds X) :=
      ⟨irreducibleSetEquivPoints.symm P.val⟩
    have hz : topologicalKrullDim X = 0 := Order.krullDim_eq_zero
    exact one_ne_zero ((dimension C hg).symm.trans hz)
  have hco : Order.coheight P.val = 1 := by
    apply le_antisymm
    · apply WithBot.coe_le_coe.mp
      rw [← Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)).symm]
      exact (Order.coheight_le_krullDim _).trans_eq (dimension C hg)
    · apply Order.one_le_iff_pos.mpr
      exact Order.coheight_pos.mpr (fun h =>
        hne (((genericPoint_specializes P.val).antisymm (h (genericPoint_specializes P.val))).eq.symm))
  refine ⟨inferInstance, ?_⟩
  letI := regularStalks_of_smooth (structureMap C) P.val
  have hr : ringKrullDim (PlaneCurve.localRing C P) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hco]
    rfl
  have ht := AdvCommAlg.Normality.dimension_one_dvr_equivalences
    (PlaneCurve.localRing C P) hr
  exact ht.2.mp (ht.1.mp (normal C hs hg P.val).2)

open Specs.AdvCommAlg.Smooth.LocalJacobianCriterion
open TensorProduct

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
theorem chartJacobian : ChartJacobian.{u} := by
  classical
  intro k _ C i q
  let P := MvPolynomial (Fin 2) k
  let B := ChartRing C i
  let e := SchemeFoundations.RelativeProjectiveSpace.coordinateIndicesEquiv i
  let r : P ≃ₐ[k] Coordinates k i := MvPolynomial.renameEquiv k e
  let g : P →+* B := (Ideal.Quotient.mk (Ideal.span {equation C i})).comp r.toRingHom
  letI : Algebra P B := g.toAlgebra
  have hg : Function.Surjective (algebraMap P B) := by
    change Function.Surjective g
    exact (Ideal.Quotient.mk_surjective (I := Ideal.span {equation C i})).comp r.surjective
  letI : IsScalarTower k P B := IsScalarTower.of_algebraMap_eq' (by
    ext a
    change (algebraMap k B) a = Ideal.Quotient.mk (Ideal.span {equation C i}) (r (algebraMap k P a))
    rw [r.commutes]
    rfl)
  let F := r.symm (equation C i)
  have hF : F ≠ 0 := r.symm.map_ne_zero_iff.mpr (equation_ne_zero C i)
  have hk : RingHom.ker (algebraMap P B) = Ideal.span {F} := by
    change Ideal.comap r.toRingHom (RingHom.ker (Ideal.Quotient.mk _)) = _
    rw [Ideal.mk_ker]
    have hh : r (F) = equation C i := r.apply_symm_apply _
    rw [← hh, ← Set.image_singleton]
    change Ideal.comap r.toRingHom (Ideal.span (r.toRingHom '' {F})) = _
    rw [← Ideal.map_span, Ideal.comap_map_of_bijective r.toRingHom r.bijective]
  let f : Fin 1 → RingHom.ker (algebraMap P B) :=
    fun _ => ⟨F, hk.symm ▸ Ideal.subset_span (Set.mem_singleton _)⟩
  let b := (Ideal.basisSpanSingleton (Module.Basis.singleton (Fin 1) P) hF).map
    (LinearEquiv.ofEq _ _ hk.symm)
  have hb (j : Fin 1) : b j = f j := by
    apply Subtype.ext
    simp [b, f]
  have hrel : IsRelationBasis q f := by
    refine ⟨b.baseChange q.asIdeal.ResidueField, fun j => ?_⟩
    rw [Module.Basis.baseChange_apply, hb]
  letI : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have hc := AdvCommAlg.Smooth.local_jacobian_criterion k B 2 hg q 1 f hrel
  have hlocal : Algebra.IsSmoothAt k q.asIdeal ↔
      Specs.AdvCommAlg.Smooth.isSmoothAtValue k B q := by
    constructor
    · intro h
      exact Algebra.IsSmoothAt.exists_notMem_smooth k q.asIdeal
    · rintro ⟨p, hp, hs⟩
      exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hs) hp
  rw [hlocal, hc]
  have hentry (j : Fin 2) : residueJacobian q f j 0 =
      algebraMap B q.asIdeal.ResidueField
        (Ideal.Quotient.mk _ (MvPolynomial.pderiv (e j) (equation C i))) := by
    rw [residueJacobian, IsScalarTower.algebraMap_apply P B]
    congr 1
    change Ideal.Quotient.mk _ (r (MvPolynomial.pderiv j F)) = _
    congr 1
    have heq := MvPolynomial.pderiv_rename e.injective j F
    change MvPolynomial.pderiv (e j) (r F) = r (MvPolynomial.pderiv j F) at heq
    rw [← heq, r.apply_symm_apply]
  constructor
  · intro hr
    by_contra! hn
    have hz : residueJacobian q f = 0 := by
      ext j l
      rw [Subsingleton.elim l 0, hentry]
      exact Ideal.algebraMap_residueField_eq_zero.mpr (hn (e j))
    rw [hz, Matrix.rank_zero] at hr
    omega
  · rintro ⟨j, hj⟩
    apply le_antisymm ((Matrix.rank_le_card_width _).trans (by simp))
    let l := e.symm j
    let M := (residueJacobian q f).submatrix (fun _ : Fin 1 => l) id
    have hM : M 0 0 ≠ 0 := by
      change residueJacobian q f l 0 ≠ 0
      rw [hentry, e.apply_symm_apply]
      exact fun h => hj (Ideal.algebraMap_residueField_eq_zero.mp h)
    have hr : M.rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero (A := M) (by simpa [Matrix.det_unique] using hM)
    calc
      1 = M.rank := hr.symm
      _ ≤ (residueJacobian q f).rank := Matrix.rank_submatrix_le
        (residueJacobian q f) (fun _ : Fin 1 => l) id


private theorem appTop_chart (C : Data k) (i : Fin 3) :
    (Scheme.ΓSpecIso (.of k)).inv ≫ ((standardOpen C i).ι ≫ structureMap C).appTop ≫
        (standardOpen C i).topIso.hom =
      CommRingCat.ofHom (algebraMap k (ChartRing C i)) ≫
        CommRingCat.ofHom (chartEquiv C i).toRingHom := by
  let U := standardOpen C i
  have h₁ : U.ι.appTop ≫ U.topIso.hom =
      (scheme C).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp, ← op_comp]
    rfl
  change (Scheme.ΓSpecIso (.of k)).inv ≫
    (structureMap C).appTop ≫ U.ι.appTop ≫ U.topIso.hom = _
  rw [h₁]
  have h₂ : (structureMap C).appTop ≫
      (scheme C).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
      (structureMap C).appLE ⊤ U (by simp) := by
    change _ = (structureMap C).app ⊤ ≫ _
    simp only [Scheme.Hom.appTop, Scheme.Hom.preimage_top]
  have hcomp := congrArg (fun t : Γ(Spec (.of k), ⊤) ⟶ Γ(scheme C, U) =>
    (Scheme.ΓSpecIso (.of k)).inv ≫ t) h₂
  refine hcomp.trans ?_
  ext a
  exact (chartScalars C i a).symm

set_option maxHeartbeats 600000 in
theorem chartSmooth : ChartSmooth.{u} := by
  intro k _ C
  simp_rw [← chartJacobian C]
  let U := standardOpen C
  let cov := (scheme C).openCoverOfIsOpenCover U (chartCover C).2
  letI (i : Fin 3) : IsAffine (cov.X i) := (chartCover C).1 i
  change Smooth (structureMap C) ↔ _
  rw [HasRingHomProperty.iff_of_source_openCover (P := @Smooth) cov]
  apply forall_congr'
  intro i
  let B := ChartRing C i
  let g := ((U i).ι ≫ structureMap C).appTop
  have h := appTop_chart C i
  have hc : g.hom.Smooth ↔ (algebraMap k B).Smooth := by
    have ha := RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv g
    have hb := RingHom.Smooth.respectsIso.cancel_right_isIso
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g) (U i).topIso.hom
    let e := (chartEquiv C i).toCommRingCatIso
    have hd := RingHom.Smooth.respectsIso.cancel_right_isIso
      (CommRingCat.ofHom (algebraMap k B)) e.hom
    refine ha.symm.trans (hb.symm.trans ?_)
    have h' : ((Scheme.ΓSpecIso (.of k)).inv ≫ g) ≫ (U i).topIso.hom =
        CommRingCat.ofHom (algebraMap k B) ≫ e.hom :=
      (Category.assoc _ _ _).trans h
    exact (congrArg (fun t : CommRingCat.of k ⟶ Γ(scheme C, U i) =>
      t.hom.Smooth) h').to_iff.trans hd
  change g.hom.Smooth ↔ _
  rw [hc, RingHom.smooth_algebraMap]
  letI : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  change Algebra.Smooth k B ↔ ∀ q : PrimeSpectrum B, q ∈ Algebra.smoothLocus k B
  rw [← Set.eq_univ_iff_forall, Algebra.smoothLocus_eq_univ_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate)
open private affineRatioSection affineRatioSelf affineRatio_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private basicOpen_ratio from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

private theorem polynomial_coordinate (C : Data k) (i j : Fin 3) :
    chartPolynomials C i (coordinate k i j) =
      (inclusion C).app (fixedChart k i) (affineRatioSection k i j) := by
  by_cases h : j = i
  · subst j
    rw [show coordinate k i i = 1 by simp [coordinate], map_one]
    unfold affineRatioSection
    rw [affineRatioSelf, map_one, map_one]
  · simp only [coordinate, dite_eq_right h, chartPolynomials, RingHom.comp_apply]
    change (inclusion C).app _ (Proj.awayToSection _ _
       (ratios k i (MvPolynomial.X ⟨j, h⟩))) = _
    simp only [ratios, MvPolynomial.aeval_X]
    rfl

theorem coordinateChange : CoordinateChange.{u} := by
  intro k _ C P i hi j
  let X := Proj (grading k 2)
  let f := inclusion C
  let y := f P.val
  let z (i l : Fin 3) (h : y ∈ fixedChart k i) :=
    X.evaluation (fixedChart k i) y h (affineRatioSection k i l)
  have he (i l : Fin 3) (h : P.val ∈ standardOpen C i) :
      evaluation C P i h (coordinate k i l) =
        f.residueFieldMap P.val (z i l h) := by
    change (scheme C).evaluation _ P.val h (chartPolynomials C i (coordinate k i l)) = _
    rw [polynomial_coordinate]
    exact (Scheme.evaluation_naturality_apply f P.val h _).symm
  have hopen : y ∈ fixedChart k j ↔ z i j hi ≠ 0 := by
    rw [X.evaluation_ne_zero_iff_mem_basicOpen]
    have hb : X.basicOpen (affineRatioSection k i j) = fixedChart k i ⊓ fixedChart k j :=
      basicOpen_ratio _ (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.isHomogeneous_X k j)
    rw [hb]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  have hne : P.val ∈ standardOpen C j ↔ evaluation C P i hi (coordinate k i j) ≠ 0 := by
    rw [he, map_ne_zero_iff _ (RingHom.injective (f.residueFieldMap P.val).hom)]
    exact hopen
  refine ⟨hne, fun hj l => ?_⟩
  apply (eq_div_iff (hne.mp hj)).mpr
  rw [he, he, he, ← map_mul]
  congr 1
  let V := Proj.basicOpen (grading k 2) (MvPolynomial.X i * MvPolynomial.X j)
  have hy : y ∈ V := by
    change y ∈ Proj.basicOpen (grading k 2) _
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hj⟩
  let li : V ≤ fixedChart k i := Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩
  let lj : V ≤ fixedChart k j := Proj.basicOpen_mono _ _ _ ⟨_, mul_comm _ _⟩
  have ht (a : Fin 3) (ha : V ≤ fixedChart k a) (b : Fin 3) :
      X.evaluation V y hy (X.presheaf.map (homOfLE ha).op (affineRatioSection k a b)) =
        z a b (ha hy) := by
    have hh := X.presheaf.germ_res (homOfLE ha) y hy
    exact ConcreteCategory.congr_hom (congrArg (fun m => m ≫ X.residue y) hh)
      (affineRatioSection k a b)
  have hr := congrArg (fun t : Γ(X, V) => X.evaluation V y hy t)
    (affineRatio_restrict k i j l)
  change X.evaluation V y hy
      (X.presheaf.map (homOfLE lj).op (affineRatioSection k j l) *
       X.presheaf.map (homOfLE li).op (affineRatioSection k i j)) = _ at hr
  rw [map_mul, ht, ht, ht] at hr
  exact hr


private theorem evaluation_scalars (C : Data k) (P : PlaneCurve.ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) (a : k) :
    evaluation C P i hi (MvPolynomial.C a) = PlaneCurve.residueScalars C P a := by
  let f := structureMap C
  have ha : chartPolynomials C i (MvPolynomial.C a) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (standardOpen C i) (by simp)) a :=
    chartScalars C i a
  change (scheme C).evaluation (standardOpen C i) P.val hi
    (chartPolynomials C i (MvPolynomial.C a)) = _
  rw [ha]
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (standardOpen C i) (by simp) ≫
      (scheme C).presheaf.germ _ P.val hi ≫ (scheme C).residue P.val) a = _
  have hb : f.appLE ⊤ (standardOpen C i) (by simp) =
      f.appTop ≫ (scheme C).presheaf.map (homOfLE (le_top : standardOpen C i ≤ ⊤)).op := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rw [hb, Category.assoc, TopCat.Presheaf.germ_res_assoc]
  rfl

private theorem residue_finite (C : Data k) (P : PlaneCurve.ClosedPoint C) :
    letI : Algebra k (PlaneCurve.residueField C P) := (PlaneCurve.residueScalars C P).toAlgebra
    Module.Finite k (PlaneCurve.residueField C P) := by
  let X := scheme C
  let f := structureMap C
  let x := P.val
  letI : IsProper f := proper C
  letI : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp P.property
  have hf : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have h : Spec.map (CommRingCat.ofHom (PlaneCurve.residueScalars C P)) =
      X.fromSpecResidueField x ≫ f := by
    change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x) = _
    rw [← f.residueFieldIsoOfField_inv_residueFieldMap, Spec.map_comp]
    have hf' : Spec.map (Scheme.Spec.residueFieldIsoOfField (f x)).inv =
        (Spec (.of k)).fromSpecResidueField (f x) := by
      rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp,
        ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
      rfl
    rw [hf', f.SpecMap_residueFieldMap_fromSpecResidueField]
  exact (IsFinite.SpecMap_iff _).mp (h.symm ▸ hf)

private theorem eval_surjective (C : Data k) (P : PlaneCurve.ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) :
    Function.Surjective (evaluation C P i hi) := by
  let X := scheme C
  let U := standardOpen C i
  let g := X.fromSpecResidueField P.val
  letI : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp P.property
  have hg : g (IsLocalRing.closedPoint (PlaneCurve.residueField C P)) ∈ U := by simpa [g] using hi
  have hsurj := g.app_surjective U ((chartCover C).1 i)
  have h₁ := Scheme.germ_stalkClosedPointTo g U hg
  letI : IsLocalHom (X.residue P.val).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk P.val)))
  have h₂ := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (X.residue P.val) U hg
  change X.presheaf.germ U _ hg ≫ Scheme.stalkClosedPointTo g = _ at h₂
  have hs : Function.Surjective (X.evaluation U P.val hi) := by
    have h := h₂.symm.trans h₁
    change X.evaluation U P.val hi = _ at h
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso
      ((Spec (X.residueField P.val)).presheaf.mapIso
        (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem g hg).symm).op ≪≫
          Scheme.ΓSpecIso (X.residueField P.val)).hom).2.comp hsurj
  exact hs.comp (polynomialSurjective C i)

theorem closedPointCoordinates : ClosedPointCoordinates.{u} := by
  intro k _ C P i hi
  letI : Algebra k (PlaneCurve.residueField C P) := (PlaneCurve.residueScalars C P).toAlgebra
  refine ⟨residue_finite C P, eval_surjective C P i hi, ?_, ?_⟩
  · let g : Coordinates k i →ₐ[k] PlaneCurve.residueField C P :=
      { __ := evaluation C P i hi, commutes' := evaluation_scalars C P i hi }
    have h : MvPolynomial.aeval
        (fun j : Indices i => evaluation C P i hi (MvPolynomial.X j)) = g := by
      ext j
      simp [g]
    exact congrArg AlgHom.toRingHom h
  · have h : chartPolynomials C i (equation C i) = 0 := by
      apply RingHom.mem_ker.mp
      rw [polynomialKernel]
      exact Ideal.subset_span (Set.mem_singleton _)
    change (scheme C).evaluation (standardOpen C i) P.val hi
      (chartPolynomials C i (equation C i)) = _
    rw [h, map_zero]


section FieldPoint

variable {X : Scheme.{u}} {U : X.Opens} {K : Type u} [Field K]

private theorem pullback_eq_germ (g : Spec (.of K) ⟶ X)
    (h : g (IsLocalRing.closedPoint K) ∈ U) :
    g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
        (Scheme.ΓSpecIso (.of K)).hom =
      X.presheaf.germ U _ h ≫ Scheme.stalkClosedPointTo g := by
  rw [Scheme.germ_stalkClosedPointTo]
  rfl

private theorem fromSpec_pullback (a : IsAffineOpen U)
    (phi : Γ(X, U) ⟶ CommRingCat.of K) :
    let g := Spec.map phi ≫ a.fromSpec
    ∀ h : g (IsLocalRing.closedPoint K) ∈ U,
      g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
        (Scheme.ΓSpecIso (.of K)).hom = phi := by
  intro g h
  dsimp only [g]
  rw [Scheme.Hom.comp_appLE, a.fromSpec_app_of_le U le_rfl]
  simp [Scheme.Hom.appLE, ← Functor.map_comp, ← op_comp]

private theorem fromSpec_factor (a : IsAffineOpen U) (g : Spec (.of K) ⟶ X)
    (h : g (IsLocalRing.closedPoint K) ∈ U) :
    Spec.map (g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
      (Scheme.ΓSpecIso (.of K)).hom) ≫ a.fromSpec = g := by
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec g a (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, ← Category.assoc]
  rw [SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_isoSpec_inv, Category.id_comp]

private theorem point_evaluation (g : Spec (.of K) ⟶ X)
    (h : g (IsLocalRing.closedPoint K) ∈ U) :
    let x := g (IsLocalRing.closedPoint K)
    X.evaluation U x h ≫ X.descResidueField (Scheme.stalkClosedPointTo g) =
      g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
        (Scheme.ΓSpecIso (.of K)).hom := by
  intro x
  rw [pullback_eq_germ]
  change (X.presheaf.germ _ _ _ ≫ X.residue _) ≫ _ = _
  rw [Category.assoc, Scheme.residue_descResidueField]

private theorem point_evaluation_of_factor (x : X) (hx : x ∈ U)
    (e : X.residueField x ⟶ CommRingCat.of K) :
    let g := Spec.map e ≫ X.fromSpecResidueField x
    ∀ h : g (IsLocalRing.closedPoint K) ∈ U,
      X.evaluation U x hx ≫ e =
        g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
          (Scheme.ΓSpecIso (.of K)).hom := by
  intro g h
  rw [pullback_eq_germ]
  change _ = X.presheaf.germ _ _ _ ≫ Scheme.stalkClosedPointTo g
  letI : IsLocalHom e.hom := ⟨fun a ha => isUnit_iff_ne_zero.mpr
    (fun h => ha.ne_zero (by rw [h, map_zero]))⟩
  letI : IsLocalHom (X.residue x).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk x)))
  letI : IsLocalHom (X.residue x ≫ e).hom :=
    CommRingCat.isLocalHom_comp (X.residue x) e
  have hg : g = Spec.map (X.residue x ≫ e) ≫ X.fromSpecStalk x := by
    simp [g, Scheme.fromSpecResidueField, Spec.map_comp, Category.assoc]
  have aux (v : Spec (.of K) ⟶ X)
      (hv : v = Spec.map (X.residue x ≫ e) ≫ X.fromSpecStalk x)
      (hm : v (IsLocalRing.closedPoint K) ∈ U) :
      X.presheaf.germ U _ hm ≫ Scheme.stalkClosedPointTo v = X.evaluation U x hx ≫ e := by
    subst v
    rw [Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk]
    rfl
  exact (aux g hg h).symm

end FieldPoint

set_option maxHeartbeats 900000 in
theorem coordinatesClosedPoint : CoordinatesClosedPoint.{u} := by
  intro k _ C i K _ _ _ x hx
  let X := scheme C
  let U := standardOpen C i
  let a : IsAffineOpen U := (chartCover C).1 i
  let B := ChartRing C i
  have hker : Ideal.span {equation C i} ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom :=
    Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr ((Set.mem_singleton_iff.mp hp).symm ▸ hx)
  let psi : B →+* K := Ideal.Quotient.lift _ (MvPolynomial.aeval x).toRingHom hker
  let phi := CommRingCat.ofHom (psi.comp (chartEquiv C i).symm.toRingHom)
  let g := Spec.map phi ≫ a.fromSpec
  let y := g (IsLocalRing.closedPoint K)
  have hy : y ∈ U := by
    have h : y ∈ Set.range a.fromSpec := ⟨Spec.map phi (IsLocalRing.closedPoint K), rfl⟩
    change y ∈ (U : Set X)
    exact a.range_fromSpec ▸ h
  have halg : phi.hom.comp ((chartEquiv C i).toRingHom.comp (algebraMap k B)) =
      algebraMap k K := by
    ext t
    change psi ((chartEquiv C i).symm (chartEquiv C i (algebraMap k B t))) = _
    rw [RingEquiv.symm_apply_apply]
    change MvPolynomial.aeval x (MvPolynomial.C t) = _
    simp
  have hover : g ≫ structureMap C = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    have h₁ : a.fromSpec ≫ structureMap C =
        Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫
          (structureMap C).appLE ⊤ U (by simp)) := by
      have h := IsAffineOpen.SpecMap_appLE_fromSpec (structureMap C)
        (isAffineOpen_top _) a (by simp)
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
      exact h.symm
    rw [Category.assoc, h₁, ← Spec.map_comp]
    congr 1
    ext t
    change phi (((Scheme.ΓSpecIso (.of k)).inv ≫
      (structureMap C).appLE ⊤ U (by simp)) t) = _
    rw [← chartScalars C i t]
    exact DFunLike.congr_fun halg t
  letI : IsProper (structureMap C) := proper C
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  letI : IsProper (g ≫ structureMap C) := by rw [hover]; infer_instance
  letI : IsProper g := IsProper.of_comp g (structureMap C)
  have hclosed : IsClosed ({y} : Set X) := by
    have h : Set.range g = {y} := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg g (Subsingleton.elim _ _))
      · rintro rfl
        exact ⟨_, rfl⟩
    rw [← h]
    exact g.isClosedMap.isClosed_range
  let P : PlaneCurve.ClosedPoint C := ⟨y, hclosed⟩
  let e := X.descResidueField (Scheme.stalkClosedPointTo g)
  have heval : X.evaluation U y hy ≫ e = phi :=
    (point_evaluation g hy).trans (fromSpec_pullback a phi hy)
  have hcomp : e.hom.comp (evaluation C P i hy) = (MvPolynomial.aeval x).toRingHom := by
    apply RingHom.ext
    intro p
    change (X.evaluation U y hy ≫ e) (chartPolynomials C i p) = _
    rw [heval]
    change psi ((chartEquiv C i).symm (chartEquiv C i (Ideal.Quotient.mk _ p))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  refine ⟨P, hy, e.hom, RingHom.injective e.hom, ?_, hcomp, ?_⟩
  · ext t
    have h := DFunLike.congr_fun hcomp (MvPolynomial.C t)
    rw [RingHom.comp_apply, evaluation_scalars] at h
    simpa using h
  · intro Q hQ eQ hQeq
    let gQ := Spec.map (CommRingCat.ofHom eQ) ≫ X.fromSpecResidueField Q.val
    have hgQpoint : gQ (IsLocalRing.closedPoint K) = Q.val :=
      X.fromSpecResidueField_apply Q.val _
    have hgQ : gQ (IsLocalRing.closedPoint K) ∈ U := hgQpoint.symm ▸ hQ
    have hphi : X.evaluation U Q.val hQ ≫ CommRingCat.ofHom eQ = phi := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      obtain ⟨p, rfl⟩ := polynomialSurjective C i b
      exact (DFunLike.congr_fun hQeq p).trans
        ((DFunLike.congr_fun hcomp p).symm.trans (ConcreteCategory.congr_hom heval _))
    have heq : gQ = g := by
      rw [← fromSpec_factor a gQ hgQ, ← point_evaluation_of_factor Q.val hQ
        (CommRingCat.ofHom eQ) hgQ, hphi]
    apply Subtype.ext
    have hh := congrArg (fun f : Spec (.of K) ⟶ X => f (IsLocalRing.closedPoint K)) heq
    exact hgQpoint.symm.trans hh

end JointGeometry.PlaneCurveCharts

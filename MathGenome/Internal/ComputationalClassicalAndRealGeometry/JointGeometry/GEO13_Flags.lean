import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Flags
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (bundlePair)
open P202Specs.CupProduct (H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (F₂ projection formula)
open _root_.Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open _root_.Specs.Geo0702.Spin.OrientationClass (w1)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (SatisfiesRelation MetricBundleMap)
open Geo0702.Spin.Lines (realizeFrames)
open Geo0702.Spin.Projectivization (tautologicalPresentation)
open Geo0702.Spin.ProjectiveFormula (rankOneFormula)

namespace JointGeometry.Flags

universe u v w
open _root_.JointGeometry.Flags.Specs

noncomputable def whitney : Specs.whitney_type.{u,v} := @Specs.whitneyValue.{u,v}

noncomputable def whitneyZero : Specs.whitneyZero_type.{u} := Specs.whitneyZeroValue.{u}

section CoverComparison

open CategoryTheory.Limits HomologicalComplex ComplexShape
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (Tuple)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (Coefficient term)
open _root_.Specs.Geo0702.Spin.ProjectiveGridOperator
  (CoverGrid Coordinates shift shiftSum inverseImageCover ProjectiveGridModel)
open private sourceIntersection targetIntersection intersectionMap intersectionInclusion
  columnCohomologyEquiv shiftedColumnCohomologyEquiv component_homology_formula
  productHomologyEquiv productHomologyEquiv_apply columnCohomologyEquiv_apply
  moduleProductsExact from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison

universe z

variable {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
  (f : X ⟶ Y) (U : OpenCover Y α) (x : H F₂ X 1) (r : ℕ)

/-- The finite cup-power formula on the intersection indexed by a tuple
of members of the cover. -/
private abbrev intersectionFormula (p : ℕ) (t : Tuple α p) (k : ℕ) :=
  formula (intersectionMap (f := f) (U := U) p t) cupRing
    (hPullback F₂ (intersectionInclusion (f := f) (U := U) p t) 1 x) r k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem columnQuasiIso_of_intersections
    (localBijective : ∀ (p : ℕ) (t : Tuple α p) (k : ℕ), Function.Bijective (intersectionFormula f U x r p t k))
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K)
    (eX : Coordinates (inverseImageCover f U) L)
    (g : shiftSum K r ⟶ L) (hg : ProjectiveGridModel eY eX cupRing x g) (p : ℕ) :
    QuasiIso (g.f p) := by
  classical
  obtain ⟨b, hb, h, hh, rfl⟩ := hg
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let V : Fin r → CoverGrid.{max u z} := fun j => shift j.val K
  let : HasExactLimitsOfShape (Discrete (Fin r)) (ModuleCat.{max u z} F₂) :=
    (@AB4StarOfSize_shrink.{0,max u z,max u z,max (u+1) (z+1)}
      (ModuleCat.{max u z} F₂) _ _ (moduleProductsExact.{max u z})).ofShape (Fin r)
  let evalCol := HomologicalComplex.eval (CochainComplex (ModuleCat.{max u z} F₂) ℕ) (up ℕ) p
  let eProd := PreservesProduct.iso evalCol V
  let eShift (j : Fin r) := shiftedColumnCohomologyEquiv eY p j.val k
  let eSource := ((productHomologyEquiv (fun j => (V j).X p) eProd k).trans
    (Equiv.piCongrRight eShift)).trans
    (Equiv.piComm fun (j : Fin r) (t : Tuple α p) =>
      Coefficient (TopCat.of (sourceIntersection (U := U) p t)) k j.val)
  let eTarget := columnCohomologyEquiv eX p k
  let eLocal := Equiv.piCongrRight fun t =>
    Equiv.ofBijective (intersectionFormula f U x r p t k) (localBijective p t k)
  let eGlobal := eSource.trans (eLocal.trans eTarget.symm)
  let G := ∑ j : Fin r, Pi.π V j ≫ h j
  change Function.Bijective (fun a => homologyMap (G.f p) k a)
  have hIdent : (fun a => homologyMap (G.f p) k a) = eGlobal := by
    funext a
    apply eTarget.injective
    funext t
    have hProj (j : Fin r) :
        eSource a t j = eShift j (homologyMap ((Pi.π V j).f p) k a) t := by
      change eShift j (productHomologyEquiv (fun j => (V j).X p) eProd k a j) t = _
      have hπ : eProd.hom ≫ Pi.π (fun j => (V j).X p) j = (Pi.π V j).f p :=
        piComparison_comp_π evalCol V j
      rw [productHomologyEquiv_apply, hπ]
      rfl
    have hSum : homologyMap (G.f p) k =
        ∑ j : Fin r, homologyMap ((Pi.π V j).f p) k ≫ homologyMap ((h j).f p) k := by
      have hEval : G.f p = ∑ j : Fin r, (Pi.π V j).f p ≫ (h j).f p := by
        change evalCol.map G = _
        dsimp only [G]
        rw [Functor.map_sum]
        rfl
      rw [hEval]
      change (homologyFunctor _ (up ℕ) k).map _ = _
      rw [Functor.map_sum]
      simp only [homologyFunctor_map, homologyMap_comp]
    have hLocal : eTarget (eGlobal a) t = intersectionFormula f U x r p t k (eSource a t) := by
      change eTarget (eTarget.symm (eLocal (eSource a))) t = _
      rw [eTarget.apply_symm_apply]
      rfl
    rw [hLocal]
    change columnCohomologyEquiv eX p k (homologyMap (G.f p) k a) t = _
    rw [columnCohomologyEquiv_apply, hSum]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      map_sum]
    change (ULift.moduleEquiv.toLinearMap :
      _ →ₗ[F₂] H F₂ (TopCat.of (targetIntersection (f := f) (U := U) p t)) k) (∑ j : Fin r, _) = _
    rw [map_sum]
    unfold intersectionFormula formula
    apply Finset.sum_congr rfl
    intro j _
    rw [hProj, ← component_homology_formula eY eX cupRing x j.val (b j) (hb j) (h j) (hh j) p k t,
      columnCohomologyEquiv_apply]
    rfl
  rw [hIdent]
  exact eGlobal.bijective

/-- The cochain comparison glues the finite cup-power formula from a
trivializing open cover, once the local multiplication maps are bijective. -/
private theorem formula_of_intersections
    (h : ∀ (p : ℕ) (t : Tuple α p) (k : ℕ), Function.Bijective (intersectionFormula f U x r p t k)) (k : ℕ) :
    Function.Bijective (formula f cupRing x r k) := by
  obtain ⟨K, L, eY, eX, makeMap⟩ := Geo0702.Spin.ProjectiveGridOperator.projectiveGridOperator f U
  obtain ⟨g, hg⟩ := makeMap cupRing x r
  have hcol := columnQuasiIso_of_intersections f U x r h eY eX g hg
  have htotal := Geo0702.TotalComparison.columnComparison g hcol
  exact Geo0702.Spin.ProjectiveTotalFormula.formulaOfTotalQuasiIso f U eY eX cupRing x g hg htotal k

end CoverComparison

section ProductCohomology

open P202Specs.GoodPairQuotient (emptyPair)
open _root_.Specs.Geo0702.Spin.ProjectiveFibre (HasPowerBasis)
open Top03Specs.AbsoluteProductAlgebra (crossGrade empty_open)

open private crossGrade_bijective from
  MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth

/-- The power-basis result makes the projective fiber a finite factor in
the cohomological Künneth theorem, including all degrees above the rank. -/
private theorem productCross_bijective (X F : TopCat.{u}) (v : H F₂ F 1) (m : ℕ)
    (hv : HasPowerBasis (cupRing.ring F) v m) (k : ℕ) :
    Function.Bijective (crossGrade F₂ X F k) := by
  have hFinite (q : ℕ) : FiniteDimensional F₂ (H F₂ F q) := by
    by_cases h : q ≤ m
    · let e : F₂ ≃ₗ[F₂] H F₂ F q := LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton F₂ _ (cupPower (cupRing.ring F) v q)) (hv.1 q h)
      exact Module.Finite.of_surjective e.toLinearMap e.surjective
    · have : Subsingleton (H F₂ F q) := ⟨fun a b =>
        (hv.2 q (Nat.lt_of_not_ge h) a).trans (hv.2 q (Nat.lt_of_not_ge h) b).symm⟩
      infer_instance
  have hFiniteHomology (q : ℕ) :
      FiniteDimensional F₂ (Top03Specs.RelativeHomologyKunneth.H F₂ (emptyPair F) q) := by
    let C := P202Specs.RelativeSingularChains.ordinary F₂ F₂ (emptyPair F)
    let eval := P202Specs.UniversalCoefficients.evaluation F₂ F₂ C (q : ℤ)
    let e := Top03Specs.AbsoluteProductAlgebra.emptyCohomology F₂ F q
    have := hFinite q
    have hDual : FiniteDimensional F₂ (Module.Dual F₂ (C.homology (q : ℤ))) :=
      Module.Finite.of_surjective (eval.comp e.symm.toLinearMap)
        ((P202.UniversalCoefficients.evaluation_bijective F₂ C (q : ℤ)).surjective.comp
          e.symm.surjective)
    exact Module.Finite.of_injective (Module.Dual.eval F₂ (C.homology (q : ℤ)))
      (Module.eval_apply_injective F₂)
  apply crossGrade_bijective F₂ X F _ k
  intro n
  exact (Top03.Products.relativeCohomologyKunneth F₂).1
    ⟨emptyPair X, empty_open X⟩ ⟨emptyPair F, empty_open F⟩
    (Or.inr hFiniteHomology) n


open P202Specs.AlexanderWhitney (Diagonal productSpace firstProjection secondProjection)
open Top03Specs.AbsoluteProductAlgebra (Bidegree Grade cross)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (Coefficient term)
open private negativeCohomology from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison
open scoped TensorProduct

private def diagonalIndex (k j : ℕ) (h : j ≤ k) : Diagonal k :=
  ⟨(k-j,j), Nat.sub_add_cancel h⟩

private theorem diagonalIndex_eq {k : ℕ} (d : Diagonal k) :
    diagonalIndex k d.val.2 (by have := d.property; omega) = d := by
  apply Subtype.ext
  apply Prod.ext
  · have := d.property
    change k - d.val.2 = d.val.1
    omega
  · rfl

open private product_eq from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney

private theorem castLinear_apply {M : Type u} [AddCommMonoid M] [Module F₂ M]
    (N : ℕ → Type u) [∀ i, AddCommMonoid (N i)] [∀ i, Module F₂ (N i)] {i j : ℕ} (h : i = j) (f : M →ₗ[F₂] N i) (a : M) :
    (cast (congrArg (fun n => M →ₗ[F₂] N n) h) f) a =
      cast (congrArg N h) (f a) := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each tensor summand is identified with its base-degree coefficient by
the corresponding fiber power. The cross map then evaluates the formula. -/
private theorem productFormula (X F : TopCat.{u}) (v : H F₂ F 1) (m : ℕ)
    (hv : HasPowerBasis (cupRing.ring F) v m) (k : ℕ) :
    Function.Bijective (formula (firstProjection X F) cupRing
      (hPullback F₂ (secondProjection X F) 1 v) (m+1) k) := by
  classical
  let C := fun j : Fin (m+1) => Coefficient X k j.val
  let M := fun d : Diagonal k => Bidegree F₂ X F d.val
  let e (d : Diagonal k) (h : d.val.2 ≤ m) :
      C ⟨d.val.2, by omega⟩ ≃ M d := by
    have hdeg : (k : ℤ) - d.val.2 = (d.val.1 : ℤ) := by have := d.property; omega
    let ea : C ⟨d.val.2, by omega⟩ ≃ H F₂ X d.val.1 :=
      Equiv.cast (congrArg (fun n : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ X n : Type u)) hdeg)
    let eb := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton F₂ _ (cupPower (cupRing.ring F) v d.val.2)) (hv.1 _ h)
    exact ea.trans ((TensorProduct.rid F₂ _).symm.trans
      (TensorProduct.congr (LinearEquiv.refl _ _) eb)).toEquiv
  have e_apply (j : Fin (m+1)) (hj : j.val ≤ k) (a : C j) :
      e (diagonalIndex k j.val hj) (Nat.le_of_lt_succ j.isLt) a =
        (cast (congrArg (fun n : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ X n : Type u))
          (show (k : ℤ) - j.val = ((k-j.val : ℕ) : ℤ) by omega)) a)
          ⊗ₜ[F₂] cupPower (cupRing.ring F) v j.val := by
    change TensorProduct.congr (LinearEquiv.refl _ _)
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton F₂ _ _) (hv.1 j.val (Nat.le_of_lt_succ j.isLt)))
      ((TensorProduct.rid F₂ _).symm (cast _ a)) = _
    rw [TensorProduct.rid_symm_apply, TensorProduct.congr_tmul]
    simp [LinearMap.toSpanSingleton_apply]
  let g (a : ∀ j, C j) (d : Diagonal k) : M d :=
    if h : d.val.2 ≤ m then e d h (a ⟨d.val.2, by omega⟩) else 0
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      funext j
      by_cases hj : j.val ≤ k
      · apply (e (diagonalIndex k j.val hj) (Nat.le_of_lt_succ j.isLt)).injective
        have hh := congrFun hab (diagonalIndex k j.val hj)
        change (if h : j.val ≤ m then e (diagonalIndex k j.val hj) h (a j) else 0) =
          (if h : j.val ≤ m then e (diagonalIndex k j.val hj) h (b j) else 0) at hh
        simpa only [dite_eq_left (Nat.le_of_lt_succ j.isLt)] using hh
      · have hneg : (k : ℤ) - j.val < 0 := by omega
        let := negativeCohomology X _ hneg
        exact Subsingleton.elim _ _
    · intro b
      let a (j : Fin (m+1)) : C j :=
        if hj : j.val ≤ k then (e (diagonalIndex k j.val hj) (Nat.le_of_lt_succ j.isLt)).symm
          (b (diagonalIndex k j.val hj)) else 0
      refine ⟨a, ?_⟩
      funext d
      by_cases hd : d.val.2 ≤ m
      · have hdk : d.val.2 ≤ k := by have := d.property; omega
        have inverse (q : ℕ) (hq : q ≤ k) (hm : q ≤ m)
            (d' : Diagonal k) (hd' : d'.val.2 ≤ m)
            (hqd : q = d'.val.2) (hdd : diagonalIndex k q hq = d') :
            e d' hd' (cast (congrArg (fun j : Fin (m+1) => (C j : Type u)) (Fin.ext hqd))
              ((e (diagonalIndex k q hq) hm).symm (b (diagonalIndex k q hq)))) = b d' := by
          subst d'
          exact (e (diagonalIndex k q hq) hm).apply_symm_apply _
        change (if h : d.val.2 ≤ m then
          e d h (if hj : d.val.2 ≤ k then
            (e (diagonalIndex k d.val.2 hj) hd).symm (b (diagonalIndex k d.val.2 hj)) else 0)
          else 0) = _
        rw [dite_eq_left hd, dite_eq_left hdk]
        exact inverse _ hdk hd d hd rfl (diagonalIndex_eq d)
      · change (if h : d.val.2 ≤ m then _ else 0) = b d
        rw [dite_eq_right hd]
        have : Subsingleton (H F₂ F d.val.2) := ⟨fun l r =>
          (hv.2 _ (by omega) l).trans (hv.2 _ (by omega) r).symm⟩
        exact Subsingleton.elim _ _
  let ep := DirectSum.linearEquivFunOnFintype F₂ (Diagonal k) M
  let aCross := crossGrade F₂ X F k
  have hEq : formula (firstProjection X F) cupRing
      (hPullback F₂ (secondProjection X F) 1 v) (m+1) k =
      aCross ∘ ep.symm ∘ g := by
    funext a
    have hs : ep.symm (g a) = ∑ d : Diagonal k, DirectSum.lof F₂ _ M d (g a d) := by
      apply ep.injective
      rw [ep.apply_symm_apply, map_sum]
      ext d
      simp [ep, DirectSum.linearEquivFunOnFintype_lof]
    change (∑ j : Fin (m+1), _) = aCross (ep.symm (g a))
    rw [hs, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m+1) => j.val ≤ k),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Diagonal k => d.val.2 ≤ m)]
    have hzeroL : (∑ j ∈ Finset.univ.filter (fun j : Fin (m+1) => ¬j.val ≤ k),
        term (firstProjection X F) cupRing (hPullback F₂ (secondProjection X F) 1 v) k j.val (a j)) = 0 :=
      Finset.sum_eq_zero fun j hj => dite_eq_right ((Finset.mem_filter.mp hj).2)
    have hzeroR : (∑ d ∈ Finset.univ.filter (fun d : Diagonal k => ¬d.val.2 ≤ m),
        aCross (DirectSum.lof F₂ _ M d (g a d))) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp [g, (Finset.mem_filter.mp hd).2]
    rw [hzeroL, hzeroR, add_zero, add_zero]
    refine Finset.sum_bij (fun j hj => diagonalIndex k j.val (Finset.mem_filter.mp hj).2)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩)
      (fun i hi j hj hij => Fin.ext (congrArg (fun d : Diagonal k => d.val.2) hij))
      (fun d hd => ?_) (fun j hj => ?_)
    · have hl : d.val.2 ≤ m := (Finset.mem_filter.mp hd).2
      have hk : d.val.2 ≤ k := by have := d.property; omega
      exact ⟨⟨d.val.2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, diagonalIndex_eq d⟩
    · have hj' : j.val ≤ k := (Finset.mem_filter.mp hj).2
      have hga : g a (diagonalIndex k j.val hj') =
          e (diagonalIndex k j.val hj') (Nat.le_of_lt_succ j.isLt) (a j) := by
        change (if h : j.val ≤ m then e (diagonalIndex k j.val hj') h (a j) else 0) = _
        rw [dite_eq_left (Nat.le_of_lt_succ j.isLt)]
      rw [hga, e_apply j hj' (a j)]
      unfold term
      rw [dite_eq_left hj']
      change _ = (DirectSum.toModule F₂ _ _ _) (DirectSum.lof F₂ _ M _ _)
      rw [DirectSum.toModule_lof]
      dsimp only [diagonalIndex]
      have hcross := Top03.Products.absoluteCross_cup F₂ X F (k-j.val) j.val
        (cast (congrArg (fun n : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ X n : Type u))
          (show (k : ℤ) - j.val = ((k-j.val : ℕ) : ℤ) by omega)) (a j))
        (cupPower (cupRing.ring F) v j.val)
      have hpow := P202.Cohomology.RealProjectiveRing.cupPower_natural cupRing
        (secondProjection X F) v j.val
      rw [hpow, product_eq (Top03Specs.AbsoluteProductAlgebra.cupRing F₂ |>.ring _)
        (cupRing.ring _) (k-j.val) j.val] at hcross
      rw [castLinear_apply (H F₂ (productSpace X F)) (Nat.sub_add_cancel hj')]
      exact (congrArg (cast (congrArg (H F₂ (productSpace X F)) (Nat.sub_add_cancel hj'))) hcross).symm
  rw [hEq]
  exact (productCross_bijective X F v m hv k).comp (ep.symm.bijective.comp hg)

end ProductCohomology

section TrivializingCover

open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (Tuple intersection AbsolutePair)
open Geo0702.Spin.ProjectiveColumnComparison (restrictedProjection)
open private sourceIntersection targetIntersection intersectionMap intersectionInclusion
  restrictProjectiveChart from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

private def projectiveChartCover (B : MetricBundle m I E) : OpenCover (TopCat.of X) I :=
  ⟨fun i => (B.chart i).baseSet, fun i => (B.chart i).open_baseSet, B.covers⟩

/-- Restrict an actual projective bundle chart to any subset of its base
domain, with the restricted projection still the first coordinate. -/
private def projectiveProduct (B : MetricBundle m I E) {S : Set X} (i : I)
    (hS : S ⊆ (B.chart i).baseSet) :
    {e : (B.projection ⁻¹' S : Set B.Space) ≃ₜ S × MetricBundle.StandardProjective m //
      ∀ l, (e l).1 = restrictedProjection B S l} := by
  let c := restrictProjectiveChart B S i
  let V : Set S := (Subtype.val : S → X) ⁻¹' (B.chart i).baseSet
  have hV : ∀ q : S, q ∈ V := fun q => hS q.property
  let base : V ≃ₜ S :=
    { toFun := Subtype.val
      invFun := fun q => ⟨q, hV q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let total : (B.projection ⁻¹' S : Set B.Space) ≃ₜ
      ((restrictedProjection B S) ⁻¹' V : Set (B.projection ⁻¹' S : Set B.Space)) :=
    { toFun := fun l => ⟨l, hV (restrictedProjection B S l)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  refine ⟨total.trans (c.val.trans (base.prodCongr (Homeomorph.refl _))), fun l => ?_⟩
  exact c.property (total l)

set_option backward.isDefEq.respectTransparency false in
private theorem formula_of_chart_restrictions (B : MetricBundle m I E) (x : H F₂ (TopCat.of B.Space) 1)
    (onChart : ∀ (i : I) (S : Set X), IsOpen S → S ⊆ (B.chart i).baseSet →
      ∀ k, Function.Bijective (formula (TopCat.ofHom (restrictedProjection B S)) cupRing
        (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal (B.projection ⁻¹' S))) 1 x)
        (m + 1) k)) (k : ℕ) :
    Function.Bijective (formula (projection B) cupRing x (m+1) k) := by
  classical
  let := (inferInstance : IsWellOrder I WellOrderingRel).linearOrder
  let U := projectiveChartCover B
  apply formula_of_intersections (projection B) U x (m+1) _ k
  intro p t n
  let S := sourceIntersection (U := U) p t
  have hOpen : IsOpen S := isOpen_iInter_of_finite fun j => U.isOpen (t j)
  have hSub : S ⊆ (B.chart (t 0)).baseSet := fun _ hp => Set.mem_iInter.mp hp 0
  have transfer (W : Set B.Space) (hW : W = B.projection ⁻¹' S)
      (fW : TopCat.of W ⟶ TopCat.of S) (hf : ∀ a : W, (fW a).val = B.projection a.val) :
      Function.Bijective (formula fW cupRing
        (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal W)) 1 x) (m+1) n) := by
    subst W
    have hEq : fW = TopCat.ofHom (restrictedProjection B S) := by
      apply TopCat.hom_ext
      exact ContinuousMap.ext fun a => Subtype.ext (hf a)
    rw [hEq]
    exact onChart (t 0) S hOpen hSub n
  exact transfer _ (Geo0702.Spin.ProjectiveGridOperator.intersection_inverseImage (projection B) U p t)
    _ (fun _ => rfl)


open _root_.Specs.Geo0702.Spin.ProjectiveFibre (Fibre fibreInclusion HasPowerBasis)
open P202Specs.RealProjectiveHomology (quotientMap)
open private sphereChart sphereChart_fst sphereChart_antipodal quotientHomeomorph
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
open private unitFrameHomeomorph pullback_comp
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
open private Frames toFrames continuous_toFrames toFrames_antipodal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open _root_.Specs.Geo0702.Spin.Lines (Sign)
private def productFibreChart {A S Z : Type*}
    [TopologicalSpace A] [TopologicalSpace S] [TopologicalSpace Z]
    (p : C(A,S)) (e : A ≃ₜ S × Z) (he : ∀ a, (e a).1 = p a) (s : S) :
    {a : A // p a = s} ≃ₜ Z where
  toFun a := (e a.val).2
  invFun z := ⟨e.symm (s,z), (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply _))⟩
  left_inv a := Subtype.ext (e.symm_apply_eq.mpr
    (Prod.ext ((he a.val).trans a.property).symm rfl))
  right_inv z := congrArg Prod.snd (e.apply_symm_apply (s,z))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).snd
  continuous_invFun := (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

open private restrictedFibreHomeomorph
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison

private theorem projectiveChart_unit (B : MetricBundle m I E) (i : I) (v : B.UnitVectors)
    (hv : v.val.proj ∈ (B.chart i).baseSet) :
    ((Geo0702.Spin.Projectivization.projectiveChart B i).val ⟨B.quotient v, hv⟩).2 =
      quotientMap m (sphereChart B i ⟨v, hv⟩).2 := by
  unfold Geo0702.Spin.Projectivization.projectiveChart
  dsimp only
  generalize_proofs hf hg he
  exact congrArg Prod.snd ((quotientHomeomorph hf hg he).property ⟨v, hv⟩)

private theorem projectiveProduct_unit (B : MetricBundle m I E) {S : Set X} (i : I)
    (hS : S ⊆ (B.chart i).baseSet) (v : B.UnitVectors) (hv : v.val.proj ∈ S) :
    ((projectiveProduct B i hS).val ⟨B.quotient v, hv⟩).2 =
      quotientMap m (sphereChart B i ⟨v, hS hv⟩).2 :=
  projectiveChart_unit B i v (hS hv)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Radial coordinates identify the sign cover on a chart restriction
with the pullback of the sign cover on one fiber. -/
private theorem chartClass (B : MetricBundle m I E) {J : Type (max u v)}
    (T : B.TautologicalPresentation J)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    {S : Set X} (i : I) (hS : S ⊆ (B.chart i).baseSet) (s : S) :
    let W := (B.projection ⁻¹' S : Set B.Space)
    let e := (projectiveProduct B i hS).val
    let f := (restrictedFibreHomeomorph B S s).trans
      (productFibreChart (restrictedProjection B S) e (projectiveProduct B i hS).property s)
    let j := TopCat.ofHom (ContinuousMap.subtypeVal W)
    let q := TopCat.ofHom (⟨fun l : W => f.symm (e l).2,
      f.symm.continuous.comp e.continuous.snd⟩ : C(W, Fibre B s.val))
    hPullback F₂ j 1 (w1 D) = hPullback F₂ q 1
      (hPullback F₂ (fibreInclusion B s.val) 1 (w1 D)) := by
  dsimp only
  obtain ⟨D', hD'⟩ := realizeFrames (liftTransitions T.transitions)
  rw [Geo0702.Spin.OrientationClass.dual T.transitions D' D hD' hD]
  let W := (B.projection ⁻¹' S : Set B.Space)
  let j : C(W, B.Space) := ContinuousMap.subtypeVal W
  let e := (projectiveProduct B i hS).val
  let f := (restrictedFibreHomeomorph B S s).trans
    (productFibreChart (restrictedProjection B S) e (projectiveProduct B i hS).property s)
  let q : C(W, B.Space) :=
    ⟨fun l => (f.symm (e l).2).val, continuous_subtype_val.comp (f.symm.continuous.comp e.continuous.snd)⟩
  let A := _root_.Specs.Geo0702.Core.Principal.pullback D' j j.continuous
  let P := _root_.Specs.Geo0702.Core.Principal.PullbackTotal D' j
  let eu := unitFrameHomeomorph B T D' hD'
  let raw (z : P) : B.UnitVectors := eu.symm z.val.2
  have hraw : Continuous raw := eu.symm.continuous.comp
    (continuous_snd.comp continuous_subtype_val)
  have raw_base (z : P) : B.quotient (raw z) = z.val.1.val := by
    calc
      B.quotient (raw z) = D'.proj (toFrames B T (raw z)) := (hD'.1 (toFrames B T (raw z))).symm
      _ = D'.proj z.val.2 := congrArg D'.proj (eu.apply_symm_apply z.val.2)
      _ = z.val.1.val := z.property.symm
  have raw_mem (z : P) : (raw z).val.proj ∈ S := by
    change B.projection (B.quotient (raw z)) ∈ S
    rw [raw_base]
    exact z.val.1.property
  let c := sphereChart B i
  let rad (z : P) := c ⟨raw z, hS (raw_mem z)⟩
  let move (z : P) : B.UnitVectors := (c.symm (⟨s.val, hS s.property⟩, (rad z).2)).val
  have hmove : Continuous move := continuous_subtype_val.comp (c.symm.continuous.comp
    (continuous_const.prodMk (c.continuous.comp (hraw.subtype_mk _)).snd))
  have cmove (z : P) :
      c ⟨move z, (c.symm (⟨s.val, hS s.property⟩, (rad z).2)).property⟩ =
        (⟨s.val, hS s.property⟩, (rad z).2) := c.apply_symm_apply _
  have move_base (z : P) : (move z).val.proj = s.val := by
    exact (sphereChart_fst B i (move z) _).symm.trans
      (congrArg (fun r => r.1.val) (cmove z))
  have move_proj (z : P) : B.quotient (move z) = q z.val.1 := by
    let l : Fibre B s.val := ⟨B.quotient (move z), move_base z⟩
    suffices f l = (e z.val.1).2 by exact congrArg Subtype.val (f.toEquiv.eq_symm_apply.mpr this)
    have hmem : (move z).val.proj ∈ S := (move_base z).symm ▸ s.property
    change (e ⟨B.quotient (move z), hmem⟩).2 = _
    rw [projectiveProduct_unit B i hS (move z) hmem]
    have heq : (sphereChart B i ⟨move z, hS hmem⟩).2 = (rad z).2 :=
      congrArg (fun p => p.2) (cmove z)
    rw [heq]
    have hz := projectiveProduct_unit B i hS (raw z) (raw_mem z)
    have hel : (⟨B.quotient (raw z), raw_mem z⟩ : W) = z.val.1 := Subtype.ext (raw_base z)
    exact (congrArg (fun p : W => (e p).2) hel ▸ hz).symm
  let G : C(P, Frames B T) := ⟨toFrames B T ∘ move, (continuous_toFrames B T).comp hmove⟩
  have raw_act (z : P) :
      raw (A.action.act z (ULift.up (-1 : Sign))) = B.antipodal (raw z) := by
    apply eu.injective
    change eu (eu.symm (D'.action.act z.val.2 _)) = toFrames B T _
    rw [eu.apply_symm_apply, toFrames_antipodal]
    rw [← hD'.2.1, show toFrames B T (raw z) = z.val.2 from eu.apply_symm_apply _]
  have move_act (z : P) :
      move (A.action.act z (ULift.up (-1 : Sign))) = B.antipodal (move z) := by
    let z' := A.action.act z (ULift.up (-1 : Sign))
    have hra : (rad z').2 = P202Specs.RealProjectiveHomology.antipodal m (rad z).2 := by
      exact congrArg Prod.snd (show rad z' = _ from
        (congrArg c (Subtype.ext (raw_act z))).trans (sphereChart_antipodal B i (raw z) _))
    have hc : c ⟨B.antipodal (move z), (c.symm (⟨s.val, hS s.property⟩, (rad z).2)).property⟩ =
        (⟨s.val, hS s.property⟩, (rad z').2) := by
      rw [show c ⟨B.antipodal (move z), _⟩ = _ from sphereChart_antipodal B i (move z) _,
        cmove, hra]
    exact congrArg Subtype.val (c.injective ((cmove z').trans hc.symm))
  have hn := Geo0702.Spin.OrientationClass.natural q D' A G
    (by intro z; exact (hD'.1 _).trans (move_proj z))
    (by
      intro z g
      rcases sign_cases g.down with h | h
      · rw [show g = 1 from ULift.ext h, A.action.act_one, D'.action.act_one]
      · have he : g = ULift.up (-1 : Sign) := ULift.ext h
        subst g
        change toFrames B T (move (A.action.act z _)) = D'.action.act (toFrames B T (move z)) _
        rw [move_act, toFrames_antipodal, hD'.2.1])
  let Jmap : C(P, Frames B T) :=
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hj := Geo0702.Spin.OrientationClass.natural j D' A Jmap
    (fun z => z.property.symm) (fun _ _ => rfl)
  rw [← pullback_comp]
  exact hj.symm.trans hn

end TrivializingCover

section Relation

open private dualClass_independent power_eq formula_ring_eq projectiveMap projective_square
  dualClass_natural formula_natural cast_pullback pullback_comp pullback_id from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney

private def HasProjectiveFormula : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))),
    FramePrincipalFormula (liftTransitions (dual T.transitions)) D →
    ∀ k : ℕ, Function.Bijective (formula (projection B) cupRing (w1 D) (m+1) k)

private theorem projectiveEuler_of_formula
    (hFormula : HasProjectiveFormula.{u,v})
    (hEuler : JointGeometry.EulerBundle.Specs.transitionLineEuler_type.{u,max u v}) :
    Specs.projectiveBundle_type.{u,v} := by
  intro X _ I E _ _ m _ B J T t ht k
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  rw [hEuler (dual T.transitions) D hD t ht]
  exact hFormula B T D hD k

/-- The fiber calculation for the Euler normalization uses the actual
unit-frame presentation of the dual tautological line. -/
theorem fibreEulerPowerBasis
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (t : Geo0702.Cohomology.Spec.Relative F₂
      (bundlePair (JointGeometry.EulerBundle.Specs.lineAtlas (dual T.transitions))) 1)
    (ht : JointGeometry.ThomIso.Specs.Normalized
      (JointGeometry.EulerBundle.Specs.lineAtlas (dual T.transitions)) t) (y : X) :
    let P := TopCat.of (_root_.Specs.Geo0702.Spin.ProjectiveFibre.Fibre B y)
    let j := _root_.Specs.Geo0702.Spin.ProjectiveFibre.fibreInclusion B y
    _root_.Specs.Geo0702.Spin.ProjectiveFibre.HasPowerBasis (cupRing.ring P)
      (hPullback F₂ j 1 (JointGeometry.EulerBundle.Specs.lineEuler (dual T.transitions) t)) m := by
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  dsimp only
  rw [JointGeometry.EulerBundle.transitionLineEuler (dual T.transitions) D hD t ht]
  exact Geo0702.Spin.ProjectiveFibre.fibrePowerBasis B T D hD y cupRing

private theorem projectivePullbackInjective (hFormula : HasProjectiveFormula.{u,v})
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) (k : ℕ) :
    Function.Injective (hPullback F₂ (projection B) k) := by
  obtain ⟨_, T⟩ := tautologicalPresentation B
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  exact Geo0702.Spin.ProjectiveFormula.pullback_injective_of_formula
    (projection B) cupRing (w1 D) m k (hFormula B T D hD k).injective

private theorem relation_of_bijective
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (bij : Function.Bijective (formula (projection B) cupRing (w1 D) (m+1) (m+1))) :
    SatisfiesRelation B (coefficients B) ∧ ∀ a, SatisfiesRelation B a → a = coefficients B := by
  let x := w1 D
  let r := m + 1
  let p := cupPower (cupRing.ring (TopCat.of B.Space)) x r
  obtain ⟨a, ha⟩ := bij.surjective (-p)
  have hA : SatisfiesRelation B a := by
    intro K S L hL ν
    rw [dualClass_independent B T S D L hD hL, ← power_eq _ (ν.ring _),
      ← formula_ring_eq (projection B) cupRing ν]
    exact congrArg (p + ·) ha |>.trans (add_neg_cancel p)
  classical
  have hR : SatisfiesRelation B (coefficients B) := by
    change SatisfiesRelation B
      (if h : ∃ a, SatisfiesRelation B a then Classical.choose h else 0)
    have he : ∃ b, SatisfiesRelation B b := ⟨a, hA⟩
    rw [dite_eq_left he]
    intro K S L hL ν
    exact (@Classical.choose_spec (RelationCoefficients B)
      (fun b => SatisfiesRelation B b) he) S L hL ν
  exact ⟨hR, fun b hb => bij.injective
    (add_left_cancel ((hb T D hD cupRing).trans (hR T D hD cupRing).symm))⟩

private theorem relation_of_formula (hFormula : HasProjectiveFormula.{u,v}) :
    Specs.relation_type.{u,v} := by
  intro X _ I E _ _ m _ B
  obtain ⟨_, T⟩ := tautologicalPresentation B
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  exact relation_of_bijective B T D hD (hFormula B T D hD (m+1))

private theorem eulerRelation_of_formula
    (hFormula : HasProjectiveFormula.{u,v})
    (hEuler : JointGeometry.EulerBundle.Specs.transitionLineEuler_type.{u,max u v}) :
    Specs.eulerRelation_type.{u,v} := by
  intro X _ I E _ _ m _ B J T t ht
  dsimp only
  intro a
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  change (_ + formula (projection B) cupRing _ (m+1) (m+1) a = 0) ↔ _
  simp only [hEuler (dual T.transitions) D hD t ht]
  have h := (relation_of_formula hFormula B).1 T D hD cupRing
  exact ⟨fun ha => (hFormula B T D hD (m+1)).injective
    (add_left_cancel (ha.trans h.symm)), fun ha => ha.symm ▸ h⟩

private theorem whitneyNatural_of_relation (source : Specs.relation_type.{u,v})
    (target : Specs.relation_type.{u,w}) : Specs.whitneyNatural_type.{u,v,w} := by
  intro X _ I E _ _ m _ Y _ J F _ _ _ A B f g i
  classical
  by_cases hz : i = 0
  · subst i
    have h := cupRing.pullback_homogeneous (TopCat.ofHom f) 0 (cohomologyUnit (TopCat.of Y))
    unfold whitneyValue
    simp only [dite_true]
    apply DirectSum.of_injective (β := H F₂ (TopCat.of X)) 0
    rw [← h]
    let := (cupRing.ring (TopCat.of X)).gradedRing
    let := (cupRing.ring (TopCat.of X)).algebra
    let := (cupRing.ring (TopCat.of Y)).gradedRing
    let := (cupRing.ring (TopCat.of Y)).algebra
    exact (map_one (cupRing.pullback (TopCat.ofHom f))).symm
  by_cases hr : i ≤ m + 1
  · obtain ⟨_, hA⟩ := source A
    obtain ⟨hB, _⟩ := target B
    let a : RelationCoefficients A :=
      fun j => Geo0702.Cohomology.Spec.pullback F₂ (TopCat.ofHom f) _ (coefficients B j)
    have ha : SatisfiesRelation A a := by
      intro τ S L hL μ
      obtain ⟨_, T⟩ := tautologicalPresentation B
      obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
      have h := congrArg (hPullback F₂ (TopCat.ofHom (projectiveMap B g)) (m+1))
        (hB T D hD μ)
      rw [map_add, map_zero, P202.Cohomology.RealProjectiveRing.cupPower_natural,
        formula_natural (projection A) (projection B) (TopCat.ofHom f) _
          (projective_square B g), ← dualClass_natural B T g S D L hD hL] at h
      exact h
    have hc := hA a ha
    simp only [whitneyValue, dite_eq_right hz, dite_eq_left hr]
    unfold _root_.Specs.Geo0702.Spin.StiefelWhitney.w
    change a = _root_.Specs.Geo0702.Spin.StiefelWhitney.coefficients A at hc
    rw [← hc]
    exact cast_pullback _ (by
      change ((m+1 : ℕ) : ℤ) - ((m+1-i : ℕ) : ℤ) = (i : ℤ)
      omega) _
  · simp [whitneyValue, hz, hr]


open Geo0702.Spin.ProjectiveColumnComparison (restrictedProjection)
open private restrictedFibreHomeomorph negativeCohomology from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison
open _root_.Specs.Geo0702.Spin.ProjectiveFibre (Fibre fibreInclusion)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (Coefficient)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem projectiveFormula : HasProjectiveFormula.{u,v} := by
  intro X _ I E _ _ m _ B J T D hD k
  apply formula_of_chart_restrictions B (w1 D) _ k
  intro i S _ hS n
  let W := (B.projection ⁻¹' S : Set B.Space)
  by_cases hs : Nonempty S
  · let s : S := Classical.choice hs
    let e := (projectiveProduct B i hS).val
    let f := (restrictedFibreHomeomorph B S s).trans
      (productFibreChart (restrictedProjection B S) e (projectiveProduct B i hS).property s)
    let U := TopCat.of S
    let F := TopCat.of (Fibre B s.val)
    let e' := e.trans ((Homeomorph.refl S).prodCongr f.symm)
    let g : TopCat.of W ⟶ P202Specs.AlexanderWhitney.productSpace U F := TopCat.ofHom (⟨e', e'.continuous⟩ : C(W, S × Fibre B s.val))
    let g' : P202Specs.AlexanderWhitney.productSpace U F ⟶ TopCat.of W := TopCat.ofHom (⟨e'.symm, e'.symm.continuous⟩ : C(S × Fibre B s.val, W))
    let p := TopCat.ofHom (restrictedProjection B S)
    let a := hPullback F₂ (fibreInclusion B s.val) 1 (w1 D)
    let x := hPullback F₂ (P202Specs.AlexanderWhitney.secondProjection U F) 1 a
    have hp : g ≫ P202Specs.AlexanderWhitney.firstProjection U F = p ≫ 𝟙 U := by
      rw [Category.comp_id]
      apply TopCat.hom_ext
      exact ContinuousMap.ext (projectiveProduct B i hS).property
    have hg : g ≫ g' = 𝟙 (TopCat.of W) := by
      apply TopCat.hom_ext
      exact ContinuousMap.ext e'.symm_apply_apply
    have hg' : g' ≫ g = 𝟙 (P202Specs.AlexanderWhitney.productSpace U F) := by
      apply TopCat.hom_ext
      exact ContinuousMap.ext e'.apply_symm_apply
    have hb : Function.Bijective (hPullback F₂ g n) := by
      apply Function.bijective_iff_has_inverse.mpr
      refine ⟨hPullback F₂ g' n, fun a => ?_, fun a => ?_⟩
      · rw [← pullback_comp, hg', pullback_id]
      · rw [← pullback_comp, hg, pullback_id]
    have hx : hPullback F₂ g 1 x =
        hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal W)) 1 (w1 D) := by
      rw [← pullback_comp]
      exact (chartClass B T D hD i hS s).symm
    have hnat (a' : ∀ j : Fin (m+1), Coefficient U n j.val) := formula_natural p
      (P202Specs.AlexanderWhitney.firstProjection U F) (𝟙 U) g hp cupRing x (m+1) n a'
    have hEq : formula p cupRing (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal W)) 1 (w1 D))
        (m+1) n = hPullback F₂ g n ∘ formula
          (P202Specs.AlexanderWhitney.firstProjection U F) cupRing x (m+1) n := by
      funext a'
      rw [Function.comp_apply, hnat, hx]
      congr 1
      funext j
      change a' j = ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ ((n : ℤ) - j.val)).map
        (𝟙 U).op) (a' j)
      let G := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ ((n : ℤ) - j.val)
      have hG : G.map (𝟙 U).op = 𝟙 (G.obj (Opposite.op U)) := G.map_id _
      exact (congrArg (fun (f : G.obj (Opposite.op U) ⟶ G.obj (Opposite.op U)) => f (a' j)) hG).symm
    change Function.Bijective (formula p cupRing _ (m+1) n)
    rw [hEq]
    exact hb.comp (productFormula U F a m (Geo0702.Spin.ProjectiveFibre.fibrePowerBasis B T D hD s.val cupRing) n)
  · let : IsEmpty S := not_nonempty_iff.mp hs
    let : IsEmpty W := Function.isEmpty (restrictedProjection B S)
    have := Geo0702.Spin.ProjectiveColumnComparison.emptyCohomology (TopCat.of W) n
    let (j : Fin (m+1)) : Subsingleton (Coefficient (TopCat.of S) n j.val) := by
      by_cases h : j.val ≤ n
      · have e : (n : ℤ) - j.val = ((n-j.val : ℕ) : ℤ) := by omega
        change Subsingleton (Geo0702.Cohomology.Spec.Absolute F₂ (TopCat.of S) _)
        rw [e]
        exact Geo0702.Spin.ProjectiveColumnComparison.emptyCohomology (TopCat.of S) (n-j.val)
      · exact negativeCohomology (TopCat.of S) _ (by omega)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ _⟩⟩

theorem projectiveBundle : Specs.projectiveBundle_type.{u,v} :=
  projectiveEuler_of_formula projectiveFormula JointGeometry.EulerBundle.transitionLineEuler

theorem relation : Specs.relation_type.{u,v} := relation_of_formula projectiveFormula

theorem eulerRelation : Specs.eulerRelation_type.{u,v} :=
  eulerRelation_of_formula projectiveFormula JointGeometry.EulerBundle.transitionLineEuler

theorem whitneyNatural : Specs.whitneyNatural_type.{u,v,w} :=
  whitneyNatural_of_relation relation relation


theorem rankOneRelation
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E) :
    SatisfiesRelation B (coefficients B) ∧ ∀ a, SatisfiesRelation B a → a = coefficients B := by
  obtain ⟨_, T⟩ := tautologicalPresentation B
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  exact relation_of_bijective B T D hD (rankOneFormula B cupRing (w1 D) 1)

end Relation

section LineNormalization

open _root_.Specs.Geo0702.Core.Principal (PrincipalBundle PrincipalChart RightAction PullbackTotal)
open _root_.Specs.Geo0702.Spin.Lines (Sign)
open JointGeometry.ThomIso.Specs (FiberNorm)
open JointGeometry.EulerBundle.Specs (UnitVectors IsUnitCover)
open Geo0702.Spin.ProjectiveFormula (rankOneProjection term_degree_zero)
open private unitFrameHomeomorph pullback_comp pullback_id from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
open private Frames toFrames toFrames_antipodal continuous_sameFibrePairing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private bilinear_smul_sq from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization

private def transferPrincipal {G X P Q : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
    (A : PrincipalBundle G X P) (e : Q ≃ₜ P) : PrincipalBundle G X Q := by
  let act : RightAction G Q :=
    ⟨fun q g => e.symm (A.action.act (e q) g),
      fun q => by rw [A.action.act_one, e.symm_apply_apply],
      fun q g h => by rw [e.apply_symm_apply, A.action.act_mul]⟩
  let proj := A.proj ∘ e
  have proj_act (q : Q) (g : G) : proj (act.act q g) = proj q := by
    change A.proj (e (e.symm (A.action.act (e q) g))) = A.proj (e q)
    rw [e.apply_symm_apply, A.proj_act]
  let chart (c : PrincipalChart A.proj A.action) : PrincipalChart proj act :=
    { baseSet := c.baseSet
      isOpen_baseSet := c.isOpen_baseSet
      trivialization := (e.subtype fun _ => Iff.rfl).trans c.trivialization
      over_base := fun q => c.over_base _
      equivariant := by
        intro q g h
        have hh : A.proj (A.action.act (e q.val) g) ∈ c.baseSet :=
          (A.proj_act _ _).symm ▸ q.property
        have hq : (⟨e (act.act q.val g), h⟩ : A.proj ⁻¹' c.baseSet) =
            ⟨A.action.act (e q.val) g, hh⟩ := Subtype.ext (e.apply_symm_apply _)
        change (c.trivialization ⟨e (act.act q.val g), h⟩).2 = _
        rw [hq]
        exact c.equivariant ⟨e q.val, q.property⟩ g hh }
  exact {
    group_topology := A.group_topology
    proj := proj
    continuous_proj := A.continuous_proj.comp e.continuous
    action := act
    continuous_action := e.symm.continuous.comp
      (A.continuous_action.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd))
    proj_act := proj_act
    charts := chart '' A.charts
    covers := fun x => by
      obtain ⟨c, hc, hx⟩ := A.covers x
      exact ⟨chart c, ⟨c, hc, rfl⟩, hx⟩ }

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E)

private def lineNorm : FiberNorm (lineAtlasOfMetric B) where
  length p := √(B.metric p.proj p.snd p.snd)
  continuous_length := (continuous_sameFibrePairing B id (fun p => p.snd)
    continuous_id continuous_id).sqrt
  nonnegative _ := Real.sqrt_nonneg _
  zero_iff p := by
    by_cases hp : p.snd = 0
    · simp [hp]
    · simp [hp, (Real.sqrt_pos.2 (B.positive _ _ hp)).ne']
  smul c x a := by
    change √(B.metric x (c • a) (c • a)) = |c| * √(B.metric x a a)
    rw [bilinear_smul_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private def unitNormHomeomorph : UnitVectors (lineAtlasOfMetric B) (lineNorm B) ≃ₜ B.UnitVectors :=
  (Homeomorph.refl (TotalSpace (Euclidean 1) E)).subtype fun _ => Real.sqrt_eq_one

private theorem rankOne_class_pullback {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (hEuler : JointGeometry.EulerBundle.Specs.realLineEuler_type.{u,v})
    (t : Geo0702.Cohomology.Spec.Relative F₂ (bundlePair (lineAtlasOfMetric B)) 1)
    (ht : JointGeometry.ThomIso.Specs.Normalized (lineAtlasOfMetric B) t) :
    Geo0702.ThomData.Spec.eulerClass F₂ (lineAtlasOfMetric B) t =
      hPullback F₂ (TopCat.ofHom (⟨(rankOneProjection B).symm, (rankOneProjection B).symm.continuous⟩ : C(X, B.Space))) 1 (w1 D) := by
  obtain ⟨A, hA⟩ := realizeFrames (liftTransitions T.transitions)
  let base := rankOneProjection B
  let f : C(X, B.Space) := ⟨base.symm, base.symm.continuous⟩
  let Q := _root_.Specs.Geo0702.Core.Principal.pullback A f f.continuous
  let e := (unitNormHomeomorph B).trans (unitFrameHomeomorph B T A hA)
  have he (q : UnitVectors (lineAtlasOfMetric B) (lineNorm B)) :
      A.proj (e q) = B.quotient (unitNormHomeomorph B q) := hA.1 _
  have hbase (q : UnitVectors (lineAtlasOfMetric B) (lineNorm B)) :
      base (A.proj (e q)) = q.val.proj := by rw [he]; rfl
  let j : Frames B T ≃ₜ PullbackTotal A f :=
    { toFun := fun p => ⟨(base (A.proj p), p), base.symm_apply_apply _⟩
      invFun := fun q => q.val.2
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext ((base.toEquiv.eq_symm_apply).mp
        q.property.symm) rfl)
      continuous_toFun := ((base.continuous.comp A.continuous_proj).prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_subtype_val.snd }
  let P := transferPrincipal Q (e.trans j)
  have hCover : IsUnitCover (lineAtlasOfMetric B) (lineNorm B) P := by
    refine ⟨hbase, ?_⟩
    intro q g
    rcases sign_cases g.down with h | h
    · have hg : g = 1 := ULift.ext h
      subst g
      rw [P.action.act_one]
      change (q.val : TotalSpace (Euclidean 1) E) =
        ⟨q.val.proj, ((1 : Sign) : ℝ) • q.val.snd⟩
      rw [show ((1 : Sign) : ℝ) = 1 from rfl, one_smul]
      exact (TotalSpace.eta (q.val : TotalSpace (Euclidean 1) E)).symm
    · have hg : g = ULift.up (-1 : Sign) := ULift.ext h
      subst g
      let q' := (unitNormHomeomorph B).symm (B.antipodal (unitNormHomeomorph B q))
      have hAct : P.action.act q (ULift.up (-1 : Sign)) = q' := by
        apply (e.trans j).injective
        change (e.trans j) ((e.trans j).symm (Q.action.act ((e.trans j) q) _)) =
          (e.trans j) q'
        rw [Homeomorph.apply_symm_apply]
        apply Subtype.ext
        apply Prod.ext
        · change base (A.proj (e q)) = base (A.proj (e q'))
          rw [he, he]
          have hq' : unitNormHomeomorph B q' = B.antipodal (unitNormHomeomorph B q) :=
            (unitNormHomeomorph B).apply_symm_apply _
          rw [hq']
          exact congrArg base (Quotient.sound (Or.inr rfl)).symm
        · change A.action.act (e q) (ULift.up (-1 : Sign)) = e q'
          rw [hA.2.1]
          change _ = toFrames B T (unitNormHomeomorph B q')
          rw [show unitNormHomeomorph B q' = B.antipodal (unitNormHomeomorph B q) from
            (unitNormHomeomorph B).apply_symm_apply _, toFrames_antipodal]
          rfl
      rw [hAct]
      change (⟨q.val.proj, -q.val.snd⟩ : TotalSpace (Euclidean 1) E) =
        ⟨q.val.proj, ((-1 : Sign) : ℝ) • q.val.snd⟩
      simp
  have hn := Geo0702.Spin.OrientationClass.natural f A P (⟨e, e.continuous⟩ : C(_, _))
    (fun q => (j (e q)).property.symm) (by
      intro q g
      change e ((e.trans j).symm (Q.action.act ((e.trans j) q) g)) = _
      change e (e.symm (j.symm (Q.action.act (j (e q)) g))) = _
      rw [e.apply_symm_apply]
      rfl)
  exact (hEuler (lineAtlasOfMetric B) (lineNorm B) P hCover t ht).trans
    (hn.trans (congrArg (hPullback F₂ (TopCat.ofHom f) 1)
      (Geo0702.Spin.OrientationClass.dual T.transitions A D hA hD).symm))

theorem whitneyLine : Specs.whitneyLine_type.{u,v} := by
  intro X _ I E _ _ _ B t ht
  obtain ⟨_, T⟩ := tautologicalPresentation B
  obtain ⟨D, hD⟩ := realizeFrames (liftTransitions (dual T.transitions))
  have he := rankOne_class_pullback B T D hD JointGeometry.EulerBundle.realLineEuler t ht
  let a := whitneyValue B 1
  have hr := (rankOneRelation B).1 T D hD cupRing
  have ha : formula (projection B) cupRing (w1 D) 1 1 (coefficients B) =
      hPullback F₂ (projection B) 1 a := by
    unfold formula
    rw [Fin.sum_univ_one]
    exact term_degree_zero (projection B) cupRing (w1 D) 1 a
  rw [P202.Cohomology.RealProjectiveRing.cupPower_one, ha] at hr
  have hneg : -(w1 D) = w1 D := by
    have hd : w1 D + w1 D = 0 := by
      rw [← two_smul F₂]
      exact (show (2 : F₂) = 0 by decide) ▸ zero_smul _ _
    exact neg_eq_of_add_eq_zero_left hd
  have hp : hPullback F₂ (projection B) 1 a = w1 D :=
    (eq_neg_of_add_eq_zero_right hr).trans hneg
  rw [he, ← hp]
  have hcomp : TopCat.ofHom (⟨(rankOneProjection B).symm, (rankOneProjection B).symm.continuous⟩ : C(X, B.Space)) ≫ projection B =
      𝟙 (TopCat.of X) := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext (rankOneProjection B).apply_symm_apply
  rw [← pullback_comp, hcomp, pullback_id]

end LineNormalization

section Geometry

open Geo0702.Spin.Projectivization (localUnitFrames tautological_at_quotient unitGenerator_unit)
open private fiberDim fiberFinite from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m I E)

private theorem metric_cast {x y : X} (h : x = y) (a b : E x) :
    B.metric y (cast (congrArg E h) a) (cast (congrArg E h) b) = B.metric x a b := by
  subst y
  rfl

omit [TopologicalSpace X] in
private theorem span_cast {x y : X} (h : x = y) (a : E x) :
    (ℝ ∙ cast (congrArg E h) a) = (h ▸ (ℝ ∙ a) : Submodule ℝ (E y)) := by
  subst y
  rfl

omit [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] in
private theorem total_cast {x y : X} (h : x = y) (a : E x) :
    (⟨y, cast (congrArg E h) a⟩ : TotalSpace (Euclidean (m + 1)) E) = ⟨x, a⟩ := by
  subst y
  rfl

private def flagGenerator (p : FlagSpace B) (i : Fin (m + 1)) : E p.val.1 :=
  cast (congrArg E (p.property.choose i)) (B.unitGenerator (p.val.2 i))

private theorem flagLine_eq_span (p : FlagSpace B) (i : Fin (m + 1)) :
    flagLine B i p = ℝ ∙ flagGenerator B p i :=
  (span_cast (p.property.choose i) _).symm

private theorem flagGenerator_unit (p : FlagSpace B) (i : Fin (m + 1)) :
    B.metric p.val.1 (flagGenerator B p i) (flagGenerator B p i) = 1 :=
  (metric_cast B (p.property.choose i) _ _).trans (unitGenerator_unit B (p.val.2 i))

private theorem flagGenerator_ne_zero (p : FlagSpace B) (i : Fin (m + 1)) :
    flagGenerator B p i ≠ 0 := by
  intro h
  simpa [h] using flagGenerator_unit B p i

private theorem flagGenerator_independent (p : FlagSpace B) :
    LinearIndependent ℝ (flagGenerator B p) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (B.metric p.val.1 (flagGenerator B p i)) hc
  rw [map_sum, map_zero] at he
  rw [Finset.sum_eq_single i] at he
  · simpa [flagGenerator_unit B p i] using he
  · intro j _ hji
    rw [map_smul, show B.metric p.val.1 (flagGenerator B p i)
      (flagGenerator B p j) = 0 from p.property.choose_spec i j hji.symm, smul_zero]
  · simp

private theorem flagLine_local_frame (i : Fin (m + 1)) (p : FlagSpace B) :
    ∃ (U : Set (FlagSpace B)) (_ : IsOpen U) (_ : p ∈ U) (s : ∀ q : U, flagLine B i q.val),
      (∀ q : U, (s q).val ≠ 0) ∧ Continuous (fun q : U =>
        (⟨q.val.val.1, (s q).val⟩ : TotalSpace (Euclidean (m + 1)) E)) := by
  let view : FlagSpace B → B.Space := fun p => p.val.2 i
  have hview : Continuous view := (continuous_apply i).comp continuous_subtype_val.snd
  obtain ⟨V, hV, hp, s, hs, hq⟩ := localUnitFrames B (view p)
  let U := view ⁻¹' V
  let r (q : U) : V := ⟨view q.val, q.property⟩
  have hr : Continuous r := (hview.comp continuous_subtype_val).subtype_mk _
  let a (q : U) := s (r q)
  have hbase (q : U) : (a q).val.proj = q.val.val.1 :=
    (congrArg B.projection (hq (r q))).trans (q.val.property.choose i)
  let b (q : U) := cast (congrArg E (hbase q)) (a q).val.2
  have hb (q : U) : (ℝ ∙ b q) = flagLine B i q.val := by
    have transported (v : B.UnitVectors) (l : B.Space) (h : B.quotient v = l)
        (y : X) (hy : B.projection l = y) :
        (ℝ ∙ cast (congrArg E ((congrArg B.projection h).trans hy)) v.val.2) =
          (hy ▸ B.tautological l : Submodule ℝ (E y)) := by
      subst l
      subst y
      exact (tautological_at_quotient B v).symm
    exact transported (a q) _ (hq (r q)) _ (q.val.property.choose i)
  refine ⟨U, hV.preimage hview, hp,
    fun q => ⟨b q, hb q ▸ Submodule.mem_span_singleton_self _⟩, ?_, ?_⟩
  · intro q he
    have hunit := (metric_cast B (hbase q) (a q).val.2 (a q).val.2).trans (a q).property
    change B.metric q.val.val.1 (b q) (b q) = 1 at hunit
    change b q = 0 at he
    simp only [he, map_zero, zero_ne_one] at hunit
  · exact (continuous_subtype_val.comp (hs.comp hr)).congr
      (fun q => (total_cast (hbase q) (a q).val.2).symm)

theorem flagSplitting : Specs.flagSplitting_type.{u,v} := by
  intro X _ I E _ _ m _ B
  refine ⟨flagLine_local_frame B, fun p => ⟨?_, ?_, ?_⟩⟩
  · intro i
    rw [flagLine_eq_span]
    exact finrank_span_singleton (flagGenerator_ne_zero B p i)
  · intro i j hij a b
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((flagLine_eq_span B p i) ▸ a.property : a.val ∈ ℝ ∙ flagGenerator B p i)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      ((flagLine_eq_span B p j) ▸ b.property : b.val ∈ ℝ ∙ flagGenerator B p j)
    have hzero : B.metric p.val.1 (flagGenerator B p i) (flagGenerator B p j) = 0 :=
      p.property.choose_spec i j hij
    simp only [← hc, ← hd, map_smul, LinearMap.smul_apply, hzero, smul_zero]
  · let := fiberFinite B p.val.1
    have hspan := (flagGenerator_independent B p).span_eq_top_of_card_eq_finrank (by
      rw [fiberDim B, Fintype.card_fin])
    simpa only [flagLine_eq_span, ← Submodule.span_iUnion, Set.iUnion_singleton_eq_range] using hspan

/-- The full flag in a one-dimensional fiber is unique, continuously
parametrized by the original basepoint. -/
def rankOneFlag {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E) :
    FlagSpace B ≃ₜ X := by
  let e := Geo0702.Spin.ProjectiveFormula.rankOneProjection B
  let point : X → FlagSpace B := fun x =>
    ⟨(x, fun _ => e.symm x), ⟨fun _ => e.apply_symm_apply x, fun i j h => (h (Fin.ext (by omega))).elim⟩⟩
  refine ⟨⟨fun p => p.val.1, point, ?_, fun _ => rfl⟩,
    continuous_subtype_val.fst, ?_⟩
  · intro p
    apply Subtype.ext
    change (p.val.1, fun _ : Fin 1 => e.symm p.val.1) = p.val
    refine Prod.ext rfl (funext fun i => ?_)
    exact (e.toEquiv.eq_symm_apply.mpr (p.property.choose i)).symm
  · exact (continuous_id.prodMk (continuous_pi fun _ => e.symm.continuous)).subtype_mk _

end Geometry


section FlagTower

open private pullback_comp pullback_id
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney

open private continuous_sameFibrePairing
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 2)) E)]
  (B : MetricBundle (m+1) I E)

private abbrev ComplementFiber (l : B.Space) := ↥(B.orthogonalComplement l)

private def complementEmbedding (p : TotalSpace (Euclidean (m+1)) (ComplementFiber B)) :
    B.Space × TotalSpace (Euclidean (m+2)) E :=
  (p.proj, ⟨B.projection p.proj, p.2.val⟩)

private local instance complementTopology :
    TopologicalSpace (TotalSpace (Euclidean (m+1)) (ComplementFiber B)) :=
  .induced (complementEmbedding B) inferInstance

private theorem continuous_complementEmbedding : Continuous (complementEmbedding B) :=
  continuous_induced_dom

private def complementInclude :
    C(TotalSpace (Euclidean (m+1)) (ComplementFiber B), TotalSpace (Euclidean (m+2)) E) :=
  ⟨fun p => ⟨B.projection p.proj, p.2.val⟩, continuous_snd.comp (continuous_complementEmbedding B)⟩

private def complementRetag :
    letI := B.subbundleTopology B.orthogonalComplement
    TotalSpace (Euclidean (m+1)) (ComplementFiber B) ≃ₜ
      TotalSpace (Euclidean (m+2)) (ComplementFiber B) := by
  letI := B.subbundleTopology B.orthogonalComplement
  exact
    { toFun := fun p => ⟨p.proj,p.2⟩
      invFun := fun p => ⟨p.proj,p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr (continuous_complementEmbedding B)
      continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom }

private structure ComplementPatch where
  U : Set B.Space
  open_U : IsOpen U
  coord : ∀ l : U, ComplementFiber B l.val ≃ₗ[ℝ] Euclidean (m+1)
  continuous_coord : Continuous (fun p : {p : TotalSpace (Euclidean (m+1)) (ComplementFiber B) //
      p.proj ∈ U} => coord ⟨p.val.proj,p.property⟩ p.val.2)
  continuous_inv : Continuous (fun q : U × Euclidean (m+1) =>
    (⟨q.1.val,(coord q.1).symm q.2⟩ : TotalSpace (Euclidean (m+1)) (ComplementFiber B)))

set_option backward.isDefEq.respectTransparency false in
private theorem complementPatches_cover (l : B.Space) : ∃ P : ComplementPatch B, l ∈ P.U := by
  have H := Geo0702.Spin.Projectivization.complementCharts B l
  obtain ⟨U, hU, hl, e, he, hinv⟩ := H
  let := B.subbundleTopology B.orthogonalComplement
  let r := complementRetag B
  refine ⟨⟨U,hU,e, ?_, ?_⟩, hl⟩
  · let f (p : {p : TotalSpace (Euclidean (m+1)) (ComplementFiber B) // p.proj ∈ U}) :
        {p : TotalSpace (Euclidean (m+2)) (ComplementFiber B) // p.proj ∈ U} :=
      ⟨r p.val, by change p.val.proj ∈ U; exact p.property⟩
    exact he.comp (show Continuous f from (r.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact r.symm.continuous.comp hinv

private def ComplementPatch.chart (P : ComplementPatch B) :
    Trivialization (Euclidean (m+1)) (TotalSpace.proj (F := Euclidean (m+1)) (E := ComplementFiber B)) := by
  classical
  let F := Euclidean (m+1)
  let V := TotalSpace F (ComplementFiber B)
  let go (p : V) : B.Space × F :=
    (p.proj, if h : p.proj ∈ P.U then P.coord ⟨p.proj,h⟩ p.2 else 0)
  let inv (p : B.Space × F) : V :=
    ⟨p.1, if h : p.1 ∈ P.U then (P.coord ⟨p.1,h⟩).symm p.2 else 0⟩
  have hp : Continuous (TotalSpace.proj (F := F) (E := ComplementFiber B)) :=
    continuous_fst.comp (continuous_complementEmbedding B)
  refine {
    toFun := go
    invFun := inv
    source := TotalSpace.proj ⁻¹' P.U
    target := P.U ×ˢ Set.univ
    map_source' := fun p h => ⟨h,Set.mem_univ _⟩
    map_target' := fun p h => h.1
    left_inv' := ?_
    right_inv' := ?_
    open_source := P.open_U.preimage hp
    open_target := P.open_U.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := P.U
    open_baseSet := P.open_U
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }
  · intro p h
    have h' : p.proj ∈ P.U := h
    cases p
    simp [go,inv,h']
  · intro p h
    have h' : p.1 ∈ P.U := h.1
    simp [go,inv,h']
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((hp.comp continuous_subtype_val).prodMk P.continuous_coord).congr
      (fun p => by
        have h : p.val.proj ∈ P.U := p.property
        change (p.val.proj, P.coord ⟨p.val.proj, h⟩ p.val.2) = go p.val
        simp [go, h])
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : P.U ×ˢ (Set.univ : Set F) =>
        ((⟨p.val.1,p.property.1⟩ : P.U), p.val.2)) :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    exact (P.continuous_inv.comp hc).congr (fun p => by
      have ht : p.val.1 ∈ P.U := p.property.1
      simp [inv, ht])

private theorem ComplementPatch.chart_coord (P : ComplementPatch B)
    (p : P.U) (a : ComplementFiber B p.val) :
    ((P.chart B) (⟨p.val,a⟩ : TotalSpace (Euclidean (m+1)) (ComplementFiber B))).2 = P.coord p a := dite_eq_left p.property

private def complementBundle : MetricBundle m (ComplementPatch B) (ComplementFiber B) where
  chart := ComplementPatch.chart B
  covers := complementPatches_cover B
  linear P := by
    refine ⟨fun l hl => ?_⟩
    change l ∈ P.U at hl
    refine ⟨?_, ?_⟩
    · intro a b
      simp only [P.chart_coord B ⟨l,hl⟩, map_add]
    · intro r a
      simp only [P.chart_coord B ⟨l,hl⟩, map_smul]
  metric := B.orthogonalComplementMetric
  symmetric l a b := B.symmetric _ a.val b.val
  positive l a ha := B.positive _ a.val (fun h => ha (Subtype.ext h))
  continuousMetric P := by
    have hs (l : P.U) (z : Euclidean (m+1)) :
        (P.chart B).symm l.val z = (P.coord l).symm z := by
      rw [← (P.chart B).symm_apply_apply_mk l.property ((P.coord l).symm z), P.chart_coord B]
      simp
    let V := P.U × Euclidean (m+1) × Euclidean (m+1)
    let a (p : V) : TotalSpace (Euclidean (m+2)) E := ⟨B.projection p.1.val, ((P.coord p.1).symm p.2.2).val⟩
    let b (p : V) := ((P.coord p.1).symm p.2.1).val
    have ha : Continuous a := (complementInclude B).continuous.comp
      (P.continuous_inv.comp (continuous_fst.prodMk continuous_snd.snd))
    have hb : Continuous (fun p : V => (⟨(a p).proj,b p⟩ : TotalSpace (Euclidean (m+2)) E)) :=
      (complementInclude B).continuous.comp (P.continuous_inv.comp (continuous_fst.prodMk continuous_snd.fst))
    change Continuous (fun p : V => B.orthogonalComplementMetric p.1.val
      ((P.chart B).symm p.1.val p.2.1) ((P.chart B).symm p.1.val p.2.2))
    simp only [hs]
    exact continuous_sameFibrePairing B a b ha hb


private def complementUnitMap :
    C((complementBundle B).UnitVectors, B.UnitVectors) :=
  ⟨fun v => ⟨complementInclude B v.val, v.property⟩,
    ((complementInclude B).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem complementUnit_antipodal (z : (complementBundle B).UnitVectors) :
    complementUnitMap B ((complementBundle B).antipodal z) =
      B.antipodal (complementUnitMap B z) := rfl

private def complementProjectiveMap : C((complementBundle B).Space, B.Space) :=
  ⟨Quotient.lift (B.quotient ∘ complementUnitMap B) (by
      intro a b h
      rcases h with rfl | h
      · rfl
      · exact Quotient.sound (Or.inr ((congrArg (complementUnitMap B) h).trans
          (complementUnit_antipodal B b)))),
    (Geo0702.Spin.Projectivization.openQuotient (complementBundle B)).isQuotientMap.continuous_iff.mpr
      ((Geo0702.Spin.Projectivization.openQuotient B).continuous.comp (complementUnitMap B).continuous)⟩

private theorem complementProjective_base (z : (complementBundle B).Space) :
    B.projection (complementProjectiveMap B z) = B.projection ((complementBundle B).projection z) := by
  induction z using Quotient.ind
  rfl

private theorem quotient_unitGenerator {Y : Type u} [TopologicalSpace Y] {J : Type*}
    {V : Y → Type u} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] {n : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (n+1)) V)] (D : MetricBundle n J V) (l : D.Space) :
    D.quotient ⟨⟨D.projection l, D.unitGenerator l⟩,
      Geo0702.Spin.Projectivization.unitGenerator_unit D l⟩ = l := by
  have he : (⟨⟨D.projection l, D.unitGenerator l⟩,
      Geo0702.Spin.Projectivization.unitGenerator_unit D l⟩ : D.UnitVectors) = l.out := by
    apply Subtype.ext
    exact total_cast (congrArg D.projection (Quotient.out_eq l)) l.out.val.2
  rw [he]
  exact Quotient.out_eq l

private theorem complementProjective_generator (z : (complementBundle B).Space) :
    ∃ r : ℝ, cast (congrArg E (complementProjective_base B z))
      (B.unitGenerator (complementProjectiveMap B z)) = r • ((complementBundle B).unitGenerator z).val := by
  let C := complementBundle B
  let v : C.UnitVectors := ⟨⟨C.projection z,C.unitGenerator z⟩,
    Geo0702.Spin.Projectivization.unitGenerator_unit C z⟩
  have h := Geo0702.Spin.Projectivization.tautological_at_quotient B (complementUnitMap B v)
  have hz : B.quotient (complementUnitMap B v) = complementProjectiveMap B z :=
    congrArg (complementProjectiveMap B) (quotient_unitGenerator C z)
  have hspan :
      ℝ ∙ cast (congrArg E (complementProjective_base B z))
        (B.unitGenerator (complementProjectiveMap B z)) = ℝ ∙ (C.unitGenerator z).val := by
    rw [span_cast]
    unfold MetricBundle.tautological at h
    -- Transport the equality of lines to the common base fiber.
    exact Eq.rec (motive := fun l hl => ∀ hb : B.projection l = B.projection (C.projection z),
      (hb ▸ (ℝ ∙ B.unitGenerator l) : Submodule ℝ (E (B.projection (C.projection z)))) =
        ℝ ∙ (C.unitGenerator z).val)
      (fun hb => by have hh : hb = rfl := Subsingleton.elim _ _; cases hh; exact h)
      hz (complementProjective_base B z)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_span_singleton_self _)
  exact ⟨r, hr.symm⟩

/-- Prepend the tautological line to a flag in its orthogonal complement.
The resulting map over the original base suffices for the injection. -/
private def flagExtend : C(FlagSpace (complementBundle B), FlagSpace B) := by
  let C := complementBundle B
  let map (p : FlagSpace C) : X × (Fin (m+2) → B.Space) :=
    (B.projection p.val.1, Fin.cons p.val.1 (fun i => complementProjectiveMap B (p.val.2 i)))
  have hmap : Continuous map := by
    apply ((projection B).hom.continuous.comp continuous_subtype_val.fst).prodMk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [map] using (continuous_subtype_val.fst : Continuous (fun p : FlagSpace C => p.val.1))
    · change Continuous (fun a : FlagSpace C => complementProjectiveMap B (a.val.2 j))
      exact (complementProjectiveMap B).continuous.comp
        ((continuous_apply j).comp continuous_subtype_val.snd)
  have valid (p : FlagSpace C) :
      ∃ h : ∀ i, B.projection ((map p).2 i) = (map p).1,
        ∀ i j, i ≠ j →
          B.metric (map p).1
            (cast (congrArg E (h i)) (B.unitGenerator ((map p).2 i)))
            (cast (congrArg E (h j)) (B.unitGenerator ((map p).2 j))) = 0 := by
    let b := p.val.1
    let l := p.val.2
    let h (j : Fin (m+1)) : C.projection (l j) = b := p.property.choose j
    let tail (j : Fin (m+1)) : ComplementFiber B b :=
      cast (congrArg (ComplementFiber B) (h j)) (C.unitGenerator (l j))
    let hs : ∀ j, B.projection ((map p).2 j) = (map p).1 :=
      Fin.cases rfl (fun j => (complementProjective_base B (l j)).trans (congrArg B.projection (h j)))
    refine ⟨hs, ?_⟩
    let g (j : Fin (m+2)) := cast (congrArg E (hs j)) (B.unitGenerator ((map p).2 j))
    have g_zero : g 0 = B.unitGenerator b := rfl
    have g_succ (j : Fin (m+1)) : ∃ r : ℝ, g j.succ = r • (tail j).val := by
      obtain ⟨r, hr⟩ := complementProjective_generator B (l j)
      refine ⟨r, ?_⟩
      have ht : g j.succ = cast (congrArg E (congrArg B.projection (h j)))
          (cast (congrArg E (complementProjective_base B (l j)))
            (B.unitGenerator (complementProjectiveMap B (l j)))) := by
        change cast (congrArg E ((complementProjective_base B (l j)).trans (congrArg B.projection (h j))))
          (B.unitGenerator (complementProjectiveMap B (l j))) = cast _ (cast _ _)
        simp only [cast_cast]
      rw [ht, hr]
      have cast_smul {x y : B.Space} (he : x = y) (a : ComplementFiber B x) :
          cast (congrArg E (congrArg B.projection he)) (r • a.val) =
            r • (cast (congrArg (ComplementFiber B) he) a).val := by
        subst y
        rfl
      exact cast_smul (h j) _
    change ∀ i j, i ≠ j → B.metric (B.projection b) (g i) (g j) = 0
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j, rfl⟩
    · exact (hij (hi.trans hj.symm)).elim
    · subst i
      obtain ⟨r, hr⟩ := g_succ j
      have hz : B.metric (B.projection b) (B.unitGenerator b) (tail j).val = 0 :=
        (tail j).property
      simp only [g_zero, hr, map_smul, hz, smul_zero]
    · subst j
      rw [B.symmetric]
      obtain ⟨r, hr⟩ := g_succ i
      have hz : B.metric (B.projection b) (B.unitGenerator b) (tail i).val = 0 :=
        (tail i).property
      simp only [g_zero, hr, map_smul, hz, smul_zero]
    · obtain ⟨r, hr⟩ := g_succ i
      obtain ⟨s, hs⟩ := g_succ j
      have hz : B.metric (B.projection b) (tail i).val (tail j).val = 0 :=
        p.property.choose_spec i j (fun h => hij (congrArg Fin.succ h))
      simp only [hr, hs, map_smul, LinearMap.smul_apply, hz, smul_zero]
  exact ⟨fun p => ⟨map p, valid p⟩, hmap.subtype_mk valid⟩


private theorem flagSuccessorInjective
    (hc : ∀ k, Function.Injective (hPullback F₂ (flagProjection (complementBundle B)) k))
    (k : ℕ) : Function.Injective (hPullback F₂ (flagProjection B) k) := by
  have hcomp :
      TopCat.ofHom (flagExtend B) ≫ flagProjection B =
        flagProjection (complementBundle B) ≫ projection B := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    rfl
  intro a b hab
  apply projectivePullbackInjective projectiveFormula B k
  apply hc k
  rw [← pullback_comp, ← pullback_comp, ← hcomp, pullback_comp, pullback_comp, hab]

private theorem rankOneFlagInjective
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E) (k : ℕ) :
    Function.Injective (hPullback F₂ (flagProjection B) k) := by
  let e := rankOneFlag B
  let s := TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(X, FlagSpace B))
  have h : s ≫ flagProjection B = 𝟙 (TopCat.of X) := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext e.apply_symm_apply
  intro a b hab
  have hh := congrArg (hPullback F₂ s k) hab
  rwa [← pullback_comp, ← pullback_comp, h, pullback_id, pullback_id] at hh

private theorem flagInjectiveSameUniverse (m : ℕ) :
    ∀ {X : Type u} [TopologicalSpace X] {I : Type u} {E : X → Type u}
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (Euclidean (m+1)) E)] (B : MetricBundle m I E) (k : ℕ),
      Function.Injective (hPullback F₂ (flagProjection B) k) := by
  induction m with
  | zero => intros; exact rankOneFlagInjective _ _
  | succ m ih =>
    intro X _ I E _ _ _ B k
    exact flagSuccessorInjective B (ih (complementBundle B)) k

theorem flagInjective : Specs.flagInjective_type.{u,v} := by
  intro X _ I E _ _ m _ B k
  cases m with
  | zero => exact rankOneFlagInjective B k
  | succ m => exact flagSuccessorInjective B (flagInjectiveSameUniverse m (complementBundle B)) k

end FlagTower

end JointGeometry.Flags

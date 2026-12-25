import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_CoalgebraLaws
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
noncomputable section

open CategoryTheory Opposite
open scoped DirectSum TensorProduct

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs
open EMSpaces.Specs (F₂)
open P202Specs.AlexanderWhitney (Diagonal)
open Spectra.Specs UniversalBundle MO.Specs
open SpaceCofibers.Specs (pullback)

open private finiteToUniversal_closedEmbedding from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- The finite inclusion in rank zero is a homeomorphism of the two-point Thom spaces. -/
private theorem rankZeroFinitePullback_bijective {W : StableModel} (r : Restrictions W) :
    Function.Bijective (pullback F₂ 0 (r.finite 0 0)) := by
  obtain ⟨e, _⟩ := rankZeroThom 0
  obtain ⟨f, _⟩ := universalRankZeroThom
  let g := r.finite 0 0
  have hg : Function.Injective g := by
    intro a b h
    apply (finiteToUniversal_closedEmbedding 0 0).injective
    exact (r.finite_eq 0 0 a).symm.trans (h.trans (r.finite_eq 0 0 b))
  let b : Bool → Bool := f ∘ g ∘ e.symm
  have hb : Function.Injective b := f.injective.comp (hg.comp e.symm.injective)
  have hbs := (Finite.injective_iff_surjective (f := b)).mp hb
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hbs (f y)
    exact ⟨e.symm x, f.injective hx⟩
  let E₀ : FiniteThom 0 (Fin 0) ≃ UniversalThom 0 :=
    Equiv.ofBijective g ⟨hg, hgs⟩
  let E : FiniteThom 0 (Fin 0) ≃ₜ UniversalThom 0 := {
    toEquiv := E₀
    continuous_toFun := g.hom.continuous
    continuous_invFun := by
      change Continuous (fun x => E₀.symm x)
      have hc : Continuous (fun b : Bool => E₀.symm (f.symm b)) :=
        continuous_of_discreteTopology
      simpa only [Function.comp_def, f.symm_apply_apply] using hc.comp f.continuous }
  exact (((Homology.Specs.reducedCohomologyFunctor F₂ 0).mapIso
    (@TopCat.isoOfHomeo (T 0 0).space (thomStage 0).space E).op).toLinearEquiv).bijective

private theorem cohomologyUnit_ne_zero (X : TopCat.{0}) (x : X) :
    Flags.Specs.cohomologyUnit X ≠ 0 := by
  open P202.CupProduct P202Specs.CupProduct in
  intro h
  obtain ⟨a, ha, hunit⟩ := (Flags.Specs.cupRing.ring X).unit_represents
  change Flags.Specs.cohomologyUnit X = _ at hunit
  rw [h] at hunit
  have hzero := (homologyπ_eq_zero_iff_zero F₂ X a).mp hunit.symm
  rw [hzero, cocycleValue_zero] at ha
  have hsample := congrArg (fun c : P202Specs.CupProduct.Cochain F₂ X 0 =>
    c (Finsupp.single (TopCat.toSSetObj₀Equiv.symm x) 1)) ha
  exact zero_ne_one (by
    simpa only [LinearMap.zero_apply, oneCochain, P202.SingularChains.augmentationLinear_single]
      using hsample)

private theorem rankZeroThomClass_ne_zero {W : StableModel} (r : Restrictions W) :
    r.r 0 0 0 W.u ≠ 0 := by
  rw [r.evaluation, restriction, W.uNormalized]
  intro h
  apply cohomologyUnit_ne_zero (MOClasses.Specs.base 0)
    (ofStage (coordinateInclusion 0) 0 (zeroPlane (Fin 0)))
  apply (W.thom 0 0).injective
  rw [map_zero]
  exact (rankZeroFinitePullback_bijective r).injective (h.trans (map_zero _).symm)

open Homology.Specs (HCR)
open private zero_disk_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

/-- Rank zero has precisely the basepoint and the disk representative. -/
private theorem rankZero_cases (x : T 0 0) :
    x = (T 0 0).point ∨ x = diskClass onSphere rankZeroDisk := by
  induction x using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨⟩ | p
    · exact Or.inl rfl
    · exact Or.inr (congrArg (diskClass onSphere) (zero_disk_eq 0 p))

open P202.ThomClass (relativeZeroCochain relativeZeroValue relativeZeroValue_ext
  relativeZeroValue_of_mem)
open P202Specs.SingularChains (ordinaryFunctor ordinaryNonnegativeIso)
open P202Specs.RelativeSingularChains (projection)

private abbrev RankZeroPair := MOClasses.Specs.pointPair (T 0 0)

private def rankZeroCoefficient : HCR F₂ RankZeroPair 0 →ₗ[F₂] F₂ :=
  (LinearMap.applyₗ (R := F₂)
    ((projection (ordinaryFunctor F₂ F₂) RankZeroPair).f 0
      ((ordinaryNonnegativeIso F₂ F₂ RankZeroPair.space 0).inv
        (Finsupp.single (P202.ThomClass.constantSimplex RankZeroPair.space
          (diskClass onSphere rankZeroDisk) 0) 1)))).comp
    (relativeZeroCochain F₂ F₂ RankZeroPair).hom

private theorem rankZeroCoefficient_injective : Function.Injective rankZeroCoefficient := by
  intro a b h
  apply relativeZeroValue_ext
  intro x
  rcases rankZero_cases x with hx | hx
  · subst x
    exact (relativeZeroValue_of_mem F₂ F₂ RankZeroPair a _ rfl).trans
      (relativeZeroValue_of_mem F₂ F₂ RankZeroPair b _ rfl).symm
  · subst x
    exact h

open P202Specs.CohomologyPairs (dualComplexFunctor)
open P202Specs.UniversalCoefficients (evaluation)

private def pointPairReduction (X : BasedSpace.{0}) (k : ℕ) :
    HCR F₂ (MOClasses.Specs.pointPair X) k ≃ₗ[F₂] Reduced X k :=
  let P := MOClasses.Specs.pointPair X
  letI : Nonempty P.sub := ⟨⟨X.point, rfl⟩⟩
  letI : Subsingleton P.sub := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  FieldProducts.reducedCohomologyOfPointPair F₂ P k

private theorem pointPairReduction_apply (X : BasedSpace.{0}) (k : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair X) k) :
    pointPairReduction X k a = MOClasses.Specs.pointPairToReduced X k a := by
  let P := MOClasses.Specs.pointPair X
  let F := P202Specs.SingularChains.reducedFunctor F₂ F₂
  let f := projection F P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  let ev := evaluation F₂ F₂ (F.obj P.space) (k : ℤ)
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ _ _).injective (f := ev)
  ext z
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    f (LinearMap.id (R := F₂) (M := F₂)) (k : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  change ev (MOClasses.Specs.pointPairToReduced X k a) z = _ at h
  rw [h]
  let E := LinearEquiv.ofBijective ev
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ _)
  change E (E.symm _) z = _
  rw [E.apply_symm_apply]
  rw [HomologicalComplex.homologyMap_comp]
  rfl

private abbrev rankZeroReduction := pointPairReduction (T 0 0) 0

private def rankZeroEvaluation {W : StableModel} (r : Restrictions W) :
    Reduced (T 0 0) 0 ≃ₗ[F₂] F₂ :=
  LinearEquiv.ofBijective rankZeroCoefficient
    ⟨rankZeroCoefficient_injective, by
      let a := rankZeroReduction.symm (r.r 0 0 0 W.u)
      have h : rankZeroCoefficient a ≠ 0 := fun h =>
        rankZeroThomClass_ne_zero r (by
          have ha : a = 0 := rankZeroCoefficient_injective (h.trans (map_zero _).symm)
          simpa only [a, LinearEquiv.apply_symm_apply, map_zero]
            using congrArg rankZeroReduction ha)
      intro t
      refine ⟨(t / rankZeroCoefficient a) • a, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]⟩
    |> rankZeroReduction.symm.trans

private theorem rankZeroEvaluation_unit {W : StableModel} (r : Restrictions W) :
    rankZeroEvaluation r (r.r 0 0 0 W.u) = 1 := by
  have h : rankZeroEvaluation r (r.r 0 0 0 W.u) ≠ 0 := fun h =>
    rankZeroThomClass_ne_zero r ((rankZeroEvaluation r).injective (h.trans (map_zero _).symm))
  have hall : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  exact (hall _).resolve_left h

open P202Specs.CohomologyPairs (ordinaryCochains ordinaryCochainFunctor relativeCochains
  relativeToAbsolute ordinaryCochainsEquiv)
open P202Specs.CupProduct (hPullback oneCochain cocycleValue)
open P202Specs.SingularChains (Chains)
open P202.CupProduct (cocycleValue_pullback cocycleValue_injective
  hPullback_homologyπ cocycleValue_smul)

set_option backward.isDefEq.respectTransparency false in
private theorem point_pullback_forget (X : BasedSpace.{0}) (x : X)
    (a : HCR F₂ (MOClasses.Specs.pointPair X) 0) :
    hPullback F₂ (TopCat.ofHom (ContinuousMap.const Unit x)) 0
      (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair X) 0 a) =
        relativeZeroValue F₂ F₂ (MOClasses.Specs.pointPair X) a x •
          Flags.Specs.cohomologyUnit (TopCat.of Unit) := by
  let P := MOClasses.Specs.pointPair X
  let U := TopCat.of Unit
  let p : P.space := x
  let f : U ⟶ P.space := TopCat.ofHom (ContinuousMap.const Unit p)
  obtain ⟨c, rfl⟩ := P202.RelativeCupProduct.relativeClassMap_surjective F₂ P 0 a
  obtain ⟨u, hu, he⟩ := (Flags.Specs.cupRing.ring U).unit_represents
  let α := relativeToAbsolute F₂ F₂ P
  let γ := HomologicalComplex.cyclesMap α 0 c
  have ha : FieldProducts.Specs.forget F₂ P 0 ((relativeCochains F₂ F₂ P).homologyπ 0 c) =
      (ordinaryCochains F₂ F₂ P.space).homologyπ 0 γ :=
    congrArg (fun k => k c) (HomologicalComplex.homologyπ_naturality α 0)
  change hPullback F₂ f 0 (FieldProducts.Specs.forget F₂ P 0
      ((relativeCochains F₂ F₂ P).homologyπ 0 c)) =
    relativeZeroValue F₂ F₂ P ((relativeCochains F₂ F₂ P).homologyπ 0 c) p •
      Flags.Specs.cohomologyUnit U
  change Flags.Specs.cohomologyUnit U = _ at he
  rw [ha]
  refine (hPullback_homologyπ F₂ f 0 γ).trans ?_
  rw [he]
  refine Eq.trans ?_ (((ordinaryCochains F₂ F₂ U).homologyπ 0).hom.map_smul _ u)
  apply congrArg ((ordinaryCochains F₂ F₂ U).homologyπ 0)
  apply cocycleValue_injective F₂ U 0
  rw [cocycleValue_pullback, cocycleValue_smul, hu]
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ U 0)).ext
  intro z
  have hz : z = P202.ThomClass.constantSimplex U () 0 :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim _ _)
  subst z
  simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, oneCochain,
    P202.SingularChains.augmentationLinear_single, smul_eq_mul, mul_one]
  change cocycleValue F₂ P.space 0 γ
      (((P202Specs.SingularChains.chainMap F₂ F₂ f).f 0)
        (Finsupp.single (P202.ThomClass.constantSimplex U () 0) 1)) = _
  rw [P202.SingularChains.chainMap_single, P202.ThomClass.map_constantSimplex]
  have hi := congrArg (fun m => m c) (HomologicalComplex.cyclesMap_i α 0)
  change (ordinaryCochains F₂ F₂ P.space).iCycles 0 γ =
    α.f 0 ((relativeCochains F₂ F₂ P).iCycles 0 c) at hi
  unfold cocycleValue
  erw [hi]
  have hc : relativeZeroCochain F₂ F₂ P ((relativeCochains F₂ F₂ P).homologyπ 0 c) =
      (relativeCochains F₂ F₂ P).iCycles 0 c := by
    unfold relativeZeroCochain
    let K := relativeCochains F₂ F₂ P
    have hd : K.d (-1) 0 = 0 :=
      ((P202.CohomologyPairs.negative F₂ F₂).2 P (-1) (by decide)).1.eq_of_src _ _
    have hprev : (ComplexShape.down ℤ).symm.prev 0 = -1 := by
      exact (ComplexShape.down ℤ).symm.prev_eq' (by change (-1 : ℤ) + 1 = 0; decide)
    have hh := HomologicalComplex.isoHomologyπ_hom_inv_id_assoc K (-1) 0 hprev hd (K.iCycles 0)
    exact congrArg (fun m : K.cycles 0 ⟶ K.X 0 => m c) hh
  unfold relativeZeroValue P202.ThomClass.relativeZeroCocycle
  rw [hc]
  rfl

private theorem rankZeroEvaluation_spec {W : StableModel} (r : Restrictions W) :
    IsRankZeroEvaluation (rankZeroEvaluation r) := by
  intro a
  erw [← pointPairReduction_apply (T 0 0) 0 a]
  have hv : rankZeroEvaluation r (rankZeroReduction a) = rankZeroCoefficient a := by
    simp only [rankZeroEvaluation, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [hv]
  exact point_pullback_forget (T 0 0) (diskClass onSphere rankZeroDisk) a

open HomologicalComplex (homologyMap homologyMap_comp)
open Homology.Specs (HC reducedHC cohomologyFunctor reducedCohomologyFunctor
  relativeCohomologyFunctor cohomologyCross Pair)
open P202.Homology.CellularDegrees.PositiveComparison (reducedToOrdinary reducedToOrdinary_f
  reducedToOrdinary_natural)
open P202Specs.SingularChains (reducedFunctor reducedNonnegativeIso)
open P202Specs.RelativeSingularChains (ordinaryDegreeIso)
open P202.GoodPairQuotient (relativeComparison relativeComparison_coordinates)
open P202Specs.GoodPairQuotient (quotientProjection quotientPair quotientPairMap)

private theorem compareRelativeProjection (P : Pair.{0}) :
    projection (reducedFunctor F₂ F₂) P ≫ (relativeComparison F₂ P).hom =
      reducedToOrdinary F₂ F₂ P.space ≫ projection (ordinaryFunctor F₂ F₂) P := by
  apply HomologicalComplex.Hom.ext
  funext k
  cases k with
  | negSucc n =>
    exact (P202.RelativeSingularChains.ordinary_negative F₂ F₂ P _ (by omega)).1.eq_of_tgt _ _
  | ofNat n =>
    apply (cancel_mono (ordinaryDegreeIso F₂ F₂ P n).hom).mp
    change ((projection (reducedFunctor F₂ F₂) P).f (n : ℤ) ≫
        (relativeComparison F₂ P).hom.f (n : ℤ)) ≫ (ordinaryDegreeIso F₂ F₂ P n).hom =
      ((reducedToOrdinary F₂ F₂ P.space).f (n : ℤ) ≫
        (projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ)) ≫ (ordinaryDegreeIso F₂ F₂ P n).hom
    simp only [Category.assoc]
    erw [relativeComparison_coordinates F₂ P n, P202.RelativeSingularChains.reduced_degree F₂ F₂ P n]
    erw [reducedToOrdinary_f]
    erw [Category.assoc, Category.assoc, P202.RelativeSingularChains.ordinary_degree F₂ F₂ P n]
    simp only [Iso.inv_hom_id_assoc]
    rfl

private def ordinaryToReduced (X : TopCat.{0}) (k : ℤ) : HC F₂ X k ⟶ reducedHC F₂ X k :=
  homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
    (reducedToOrdinary F₂ F₂ X).op) k

private theorem ordinaryToReduced_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℤ) :
    (cohomologyFunctor F₂ k).map f.op ≫ ordinaryToReduced X k =
      ordinaryToReduced Y k ≫ (reducedCohomologyFunctor F₂ k).map f.op := by
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  change homologyMap (D.map ((ordinaryFunctor F₂ F₂).map f).op) k ≫
      homologyMap (D.map (reducedToOrdinary F₂ F₂ X).op) k =
    homologyMap (D.map (reducedToOrdinary F₂ F₂ Y).op) k ≫
      homologyMap (D.map ((reducedFunctor F₂ F₂).map f).op) k
  erw [← homologyMap_comp, ← homologyMap_comp, ← D.map_comp, ← D.map_comp,
    ← op_comp, ← op_comp, reducedToOrdinary_natural]
  rfl

private theorem ordinaryToReduced_forget (P : Pair.{0}) (k : ℕ) :
    (homologyMap (relativeToAbsolute F₂ F₂ P) (k : ℤ)) ≫ ordinaryToReduced P.space k =
      homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
        (projection (reducedFunctor F₂ F₂) P ≫ (relativeComparison F₂ P).hom).op) (k : ℤ) := by
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  change homologyMap (D.map (projection (ordinaryFunctor F₂ F₂) P).op) (k : ℤ) ≫
      homologyMap (D.map (reducedToOrdinary F₂ F₂ P.space).op) (k : ℤ) = _
  erw [← homologyMap_comp, ← D.map_comp, ← op_comp, compareRelativeProjection]
  rfl

private theorem relativeForget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℕ) :
    (relativeCohomologyFunctor F₂ (k : ℤ)).map f.op ≫
        homologyMap (relativeToAbsolute F₂ F₂ P) (k : ℤ) =
      homologyMap (relativeToAbsolute F₂ F₂ Q) (k : ℤ) ≫
        (cohomologyFunctor F₂ (k : ℤ)).map f.map.op := by
  have h := congrArg (fun g => homologyMap g (k : ℤ))
    (P202Specs.CohomologyPairs.cochainSequenceMap F₂ F₂ f).comm₁₂
  change homologyMap ((P202Specs.CohomologyPairs.relativeCochainFunctor F₂ F₂).map f.op) (k : ℤ) ≫
      homologyMap (relativeToAbsolute F₂ F₂ P) (k : ℤ) =
    homologyMap (relativeToAbsolute F₂ F₂ Q) (k : ℤ) ≫
      homologyMap ((ordinaryCochainFunctor F₂ F₂).map f.map.op) (k : ℤ)
  change homologyMap (_ ≫ relativeToAbsolute F₂ F₂ P) (k : ℤ) =
    homologyMap (relativeToAbsolute F₂ F₂ Q ≫ _) (k : ℤ) at h
  erw [← homologyMap_comp, ← homologyMap_comp]
  exact h

private def smashQuotient (e : ExteriorProducts) (n m N L : ℕ) :
    (wedgePair (T n N) (T m L)).space ⟶ (StagePair n m N L).space :=
  let P := wedgePair (T n N) (T m L)
  quotientProjection P ≫ (@TopCat.isoOfHomeo (quotientPair P).space
    (StagePair n m N L).space (e.smashComparison n m N L)).hom

/-- On the product of the two finite stages, the normalized reduced cross class
is obtained by reducing the exterior cup of the underlying ordinary classes. -/
private theorem exterior_pullback_product (e : ExteriorProducts) (n m N L p q : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair (T n N)) p)
    (b : HCR F₂ (MOClasses.Specs.pointPair (T m L)) q) :
    (reducedCohomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map
        (smashQuotient e n m N L).op
      (e.cross n m N L p q (MOClasses.Specs.pointPairToReduced _ _ a)
        (MOClasses.Specs.pointPairToReduced _ _ b)) =
    ordinaryToReduced (wedgePair (T n N) (T m L)).space ((p + q : ℕ) : ℤ)
      (cohomologyCross F₂ (T n N).space (T m L).space p q
        (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) p a)
        (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T m L)) q b)) := by
  let P := wedgePair (T n N) (T m L)
  let Q := quotientPair P
  let k : ℤ := ((p + q : ℕ) : ℤ)
  let F := reducedCohomologyFunctor F₂ k
  let E := @TopCat.isoOfHomeo Q.space (StagePair n m N L).space (e.smashComparison n m N L)
  let π := quotientPairMap P
  obtain ⟨y, hy, hc⟩ := e.normalized n m N L p q a b
  change F.map ((quotientProjection P ≫ E.hom).op) _ = _
  erw [op_comp, F.map_comp]
  change F.map (quotientProjection P).op (F.map E.hom.op _) = _
  erw [hy, ← hc]
  have hh := congrArg (fun g => g y) (ordinaryToReduced_forget Q (p + q))
  change _ = homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
    (projection (reducedFunctor F₂ F₂) Q ≫ (relativeComparison F₂ Q).hom).op) k y at hh
  erw [← hh]
  have hn := congrArg (fun g => g
    (homologyMap (relativeToAbsolute F₂ F₂ Q) k y))
    (ordinaryToReduced_natural (quotientProjection P) k)
  change ordinaryToReduced P.space k
    ((cohomologyFunctor F₂ k).map (quotientProjection P).op
      (homologyMap (relativeToAbsolute F₂ F₂ Q) k y)) = _ at hn
  erw [← hn]
  exact congrArg (ordinaryToReduced P.space k)
    (congrArg (fun g => g y) (relativeForget_natural π (p + q))).symm

open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)
open Homology.Specs (cup)
open P202.CupProduct (hCup hCup_represents hOne represented_product_laws
  represented_product_natural unitClass_pullback)

private theorem pullback_comp_apply {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℕ) (a : HC F₂ Z k) :
    hPullback F₂ (f ≫ g) k a = hPullback F₂ f k (hPullback F₂ g k a) := by
  let F := cohomologyFunctor F₂ (k : ℤ)
  have h := F.map_comp g.op f.op
  exact congrArg (fun j => j a) h

private theorem cup_right_unit (X : TopCat.{0}) (p : ℕ) (a : HC F₂ X p) :
    cup F₂ X p 0 a (Flags.Specs.cohomologyUnit X) = a := by
  have h := (represented_product_laws F₂ X (hCup F₂ X) (hOne F₂ X)
    (hCup_represents F₂ X) (P202.CupProduct.representedCup F₂ X).unit_represents).2.1 p a
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem positive_cohomology_subsingleton (X : TopCat.{0}) [Nonempty X]
    [ContractibleSpace X] (q : ℕ) (hq : q ≠ 0) : Subsingleton (HC F₂ X q) := by
  let C := (ordinaryFunctor F₂ F₂).obj X
  have hz : CategoryTheory.Limits.IsZero (C.homology (q : ℤ)) :=
    (P202Specs.EilenbergZilber.ordinaryHomologyIso F₂ X q).isZero_iff.mpr
      (P202.CupProduct.contractible_positive_homology F₂ X q hq)
  let := ModuleCat.subsingleton_of_isZero hz
  let E := evaluation F₂ F₂ C (q : ℤ)
  have he := (P202.UniversalCoefficients.evaluation_bijective F₂ C (q : ℤ)).injective
  refine ⟨fun a b => he ?_⟩
  change E a = E b
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

private def rightPointSection (X Y : TopCat.{0}) (y : Y) : X ⟶ productSpace X Y :=
  TopCat.ofHom ⟨fun x => (x, y), continuous_id.prodMk continuous_const⟩

private theorem cross_right_point (X Y : TopCat.{0}) (y : Y) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    hPullback F₂ (rightPointSection X Y y) (p + q) (cohomologyCross F₂ X Y p q a b) =
      cup F₂ X p q a
        (hPullback F₂ (TopCat.ofHom (ContinuousMap.const X y)) q b) := by
  let f := rightPointSection X Y y
  change hPullback F₂ f (p + q)
    (hCup F₂ _ p q (hPullback F₂ (firstProjection X Y) p a)
      (hPullback F₂ (secondProjection X Y) q b)) = _
  refine (represented_product_natural F₂ (hCup F₂) (hCup_represents F₂) f p q _ _).trans ?_
  rw [← pullback_comp_apply, ← pullback_comp_apply]
  change cup F₂ X p q (hPullback F₂ (𝟙 X) p a) _ = _
  have ha : hPullback F₂ (𝟙 X) p a = a :=
    congrArg (fun g => g a) ((cohomologyFunctor F₂ (p : ℤ)).map_id (op X))
  rw [ha]
  have hf : f ≫ secondProjection X Y = TopCat.ofHom (ContinuousMap.const X y) := by
    apply TopCat.hom_ext
    ext x
    rfl
  rw [hf]

private def leftPointSection (X Y : TopCat.{0}) (x : X) : Y ⟶ productSpace X Y :=
  TopCat.ofHom ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩

private theorem cross_left_point (X Y : TopCat.{0}) (x : X) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    hPullback F₂ (leftPointSection X Y x) (p + q) (cohomologyCross F₂ X Y p q a b) =
      cup F₂ Y p q (hPullback F₂ (TopCat.ofHom (ContinuousMap.const Y x)) p a) b := by
  let f := leftPointSection X Y x
  change hPullback F₂ f (p + q)
    (hCup F₂ _ p q (hPullback F₂ (firstProjection X Y) p a)
      (hPullback F₂ (secondProjection X Y) q b)) = _
  refine (represented_product_natural F₂ (hCup F₂) (hCup_represents F₂) f p q _ _).trans ?_
  rw [← pullback_comp_apply, ← pullback_comp_apply]
  change cup F₂ Y p q _ (hPullback F₂ (𝟙 Y) q b) = _
  have hb : hPullback F₂ (𝟙 Y) q b = b :=
    congrArg (fun g => g b) ((cohomologyFunctor F₂ (q : ℤ)).map_id (op Y))
  rw [hb]
  have hf : f ≫ firstProjection X Y = TopCat.ofHom (ContinuousMap.const Y x) := by
    apply TopCat.hom_ext
    ext y
    rfl
  rw [hf]

private theorem continuous_stagePair (e : ExteriorProducts) (n m N L : ℕ) :
    Continuous (fun p : T n N × T m L => smashClass p.1 p.2) := by
  let P := wedgePair (T n N) (T m L)
  have h := (e.smashComparison n m N L).continuous.comp (quotientProjection P).hom.continuous
  exact h.congr (e.onPairs n m N L)

private def rightBlockUnit (e : ExteriorProducts) (n N : ℕ) :
    BasedMap (T n N) (StagePair n 0 N 0) :=
  ⟨⟨fun x => smashClass x (diskClass onSphere rankZeroDisk),
    (continuous_stagePair e n 0 N 0).comp (continuous_id.prodMk continuous_const)⟩,
    Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

private def leftBlockUnit (e : ExteriorProducts) (n N : ℕ) :
    BasedMap (T n N) (StagePair 0 n 0 N) :=
  ⟨⟨fun x => smashClass (diskClass onSphere rankZeroDisk) x,
    (continuous_stagePair e 0 n 0 N).comp (continuous_const.prodMk continuous_id)⟩,
    Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩⟩

set_option maxHeartbeats 950000 in
private theorem rightBlockUnit_cross (e : ExteriorProducts) (n N p q : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair (T n N)) p)
    (b : HCR F₂ (MOClasses.Specs.pointPair (T 0 0)) q) :
    pullback F₂ ((p + q : ℕ) : ℤ) (rightBlockUnit e n N)
      (e.cross n 0 N 0 p q (MOClasses.Specs.pointPairToReduced _ _ a)
        (MOClasses.Specs.pointPairToReduced _ _ b)) =
      ordinaryToReduced (T n N).space ((p + q : ℕ) : ℤ)
        (cup F₂ (T n N).space p q
          (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) p a)
          (hPullback F₂ (TopCat.const (X := (T n N).space) (Y := (T 0 0).space)
            (diskClass onSphere rankZeroDisk)) q
              (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T 0 0)) q b))) := by
  let X := (T n N).space
  let Y := (T 0 0).space
  let y : Y := diskClass onSphere rankZeroDisk
  let f := rightPointSection X Y y
  let k : ℤ := ((p + q : ℕ) : ℤ)
  let F := reducedCohomologyFunctor F₂ k
  have hf : f ≫ smashQuotient e n 0 N 0 = TopCat.ofHom (rightBlockUnit e n N).hom := by
    apply TopCat.hom_ext
    ext x
    exact e.onPairs n 0 N 0 (x, y)
  have hg := congrArg (fun g => g
    (e.cross n 0 N 0 p q (MOClasses.Specs.pointPairToReduced _ _ a)
      (MOClasses.Specs.pointPairToReduced _ _ b))) (F.map_comp (smashQuotient e n 0 N 0).op f.op)
  change F.map (f ≫ smashQuotient e n 0 N 0).op _ =
    F.map f.op (F.map (smashQuotient e n 0 N 0).op _) at hg
  erw [hf, exterior_pullback_product e n 0 N 0 p q a b] at hg
  refine hg.trans ?_
  let a₀ := FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) p a
  let b₀ := FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T 0 0)) q b
  let z := cohomologyCross F₂ X Y p q a₀ b₀
  have hn := congrArg (fun g => g z) (ordinaryToReduced_natural f k)
  refine hn.symm.trans ?_
  exact congrArg (ordinaryToReduced X k) (cross_right_point X Y y p q _ _)

private theorem constantPullbackRankZero {W : StableModel} (r : Restrictions W) (X : TopCat.{0})
    (b : HCR F₂ RankZeroPair 0) :
    hPullback F₂ (TopCat.const (X := X) (Y := (T 0 0).space)
      (diskClass onSphere rankZeroDisk)) 0
      (FieldProducts.Specs.forget F₂ RankZeroPair 0 b) =
    rankZeroEvaluation r (MOClasses.Specs.pointPairToReduced (T 0 0) 0 b) •
      Flags.Specs.cohomologyUnit X := by
  let f : X ⟶ TopCat.of Unit := TopCat.const ()
  let g : TopCat.of Unit ⟶ (T 0 0).space := TopCat.const (diskClass onSphere rankZeroDisk)
  let b₀ := FieldProducts.Specs.forget F₂ RankZeroPair 0 b
  have hc : TopCat.const (diskClass onSphere rankZeroDisk) = f ≫ g := by
    apply TopCat.hom_ext
    ext x
    rfl
  rw [hc]
  refine (pullback_comp_apply f g 0 b₀).trans ?_
  have h : hPullback F₂ g 0 b₀ =
      rankZeroEvaluation r (MOClasses.Specs.pointPairToReduced (T 0 0) 0 b) •
        Flags.Specs.cohomologyUnit (TopCat.of Unit) := rankZeroEvaluation_spec r b
  rw [h, map_smul]
  exact congrArg (fun z => rankZeroEvaluation r
    (MOClasses.Specs.pointPairToReduced (T 0 0) 0 b) • z) (unitClass_pullback F₂ f)

private theorem constantPullbackPositive (X Y : TopCat.{0}) (y : Y)
    (q : ℕ) (hq : q ≠ 0) (b : HC F₂ Y q) :
    hPullback F₂ (TopCat.const (X := X) y) q b = 0 := by
  let f : X ⟶ TopCat.of Unit := TopCat.const ()
  let g : TopCat.of Unit ⟶ Y := TopCat.const y
  have hc : TopCat.const y = f ≫ g := by
    apply TopCat.hom_ext
    ext x
    rfl
  rw [hc, pullback_comp_apply]
  have hz : hPullback F₂ g q b = 0 :=
    (positive_cohomology_subsingleton (TopCat.of Unit) q hq).elim _ _
  rw [hz, map_zero]

set_option maxHeartbeats 1100000 in
private theorem rightBlockUnit_cross_zero {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (n N p : ℕ) (a : Reduced (T n N) p) (b : Reduced (T 0 0) 0) :
    pullback F₂ (p : ℤ) (rightBlockUnit e n N) (e.cross n 0 N 0 p 0 a b) =
      rankZeroEvaluation r b • a := by
  obtain ⟨A, rfl⟩ := (pointPairReduction (T n N) p).surjective a
  obtain ⟨B, rfl⟩ := rankZeroReduction.surjective b
  rw [pointPairReduction_apply (T n N) p A, pointPairReduction_apply (T 0 0) 0 B]
  refine (rightBlockUnit_cross e n N p 0 A B).trans ?_
  let X := (T n N).space
  let P := MOClasses.Specs.pointPair (T n N)
  let a₀ : HC F₂ X p := FieldProducts.Specs.forget F₂ P p A
  let c := rankZeroEvaluation r (MOClasses.Specs.pointPairToReduced (T 0 0) 0 B)
  have hcup : cup F₂ X p 0 a₀ (c • Flags.Specs.cohomologyUnit X) = c • a₀ := by
    erw [(cup F₂ X p 0 a₀).map_smul, cup_right_unit X p a₀]
  erw [constantPullbackRankZero r X B, hcup]
  change ordinaryToReduced X (p : ℤ) (c • a₀) = c • _
  refine ((ordinaryToReduced X (p : ℤ)).hom.map_smul c a₀).trans ?_
  exact congrArg (fun z => c • z)
    (congrArg (fun j => j A) (ordinaryToReduced_forget P p))

private theorem rightBlockUnit_cross_positive (e : ExteriorProducts) (n N p q : ℕ) (hq : q ≠ 0)
    (a : Reduced (T n N) p) (b : Reduced (T 0 0) q) :
    pullback F₂ ((p + q : ℕ) : ℤ) (rightBlockUnit e n N) (e.cross n 0 N 0 p q a b) = 0 := by
  obtain ⟨A, rfl⟩ := (pointPairReduction (T n N) p).surjective a
  obtain ⟨B, rfl⟩ := (pointPairReduction (T 0 0) q).surjective b
  rw [pointPairReduction_apply (T n N) p A, pointPairReduction_apply (T 0 0) q B]
  refine (rightBlockUnit_cross e n N p q A B).trans ?_
  have h := constantPullbackPositive (T n N).space (T 0 0).space
    (diskClass onSphere rankZeroDisk) q hq (FieldProducts.Specs.forget F₂ RankZeroPair q B)
  erw [h, map_zero, map_zero]

set_option maxHeartbeats 950000 in
private theorem leftBlockUnit_cross (e : ExteriorProducts) (n N p q : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair (T 0 0)) p)
    (b : HCR F₂ (MOClasses.Specs.pointPair (T n N)) q) :
    pullback F₂ ((p + q : ℕ) : ℤ) (leftBlockUnit e n N)
      (e.cross 0 n 0 N p q (MOClasses.Specs.pointPairToReduced _ _ a)
        (MOClasses.Specs.pointPairToReduced _ _ b)) =
      ordinaryToReduced (T n N).space ((p + q : ℕ) : ℤ)
        (cup F₂ (T n N).space p q
          (hPullback F₂ (TopCat.const (X := (T n N).space) (Y := (T 0 0).space)
            (diskClass onSphere rankZeroDisk)) p
              (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T 0 0)) p a))
          (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) q b)) := by
  let X := (T 0 0).space
  let Y := (T n N).space
  let x : X := diskClass onSphere rankZeroDisk
  let f := leftPointSection X Y x
  let k : ℤ := ((p + q : ℕ) : ℤ)
  let F := reducedCohomologyFunctor F₂ k
  have hf : f ≫ smashQuotient e 0 n 0 N = TopCat.ofHom (leftBlockUnit e n N).hom := by
    apply TopCat.hom_ext
    ext y
    exact e.onPairs 0 n 0 N (x, y)
  have hg := congrArg (fun g => g
    (e.cross 0 n 0 N p q (MOClasses.Specs.pointPairToReduced _ _ a)
      (MOClasses.Specs.pointPairToReduced _ _ b))) (F.map_comp (smashQuotient e 0 n 0 N).op f.op)
  change F.map (f ≫ smashQuotient e 0 n 0 N).op _ =
    F.map f.op (F.map (smashQuotient e 0 n 0 N).op _) at hg
  erw [hf, exterior_pullback_product e 0 n 0 N p q a b] at hg
  refine hg.trans ?_
  let a₀ := FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T 0 0)) p a
  let b₀ := FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) q b
  let z := cohomologyCross F₂ X Y p q a₀ b₀
  have hn := congrArg (fun g => g z) (ordinaryToReduced_natural f k)
  refine hn.symm.trans ?_
  exact congrArg (ordinaryToReduced Y k) (cross_left_point X Y x p q _ _)

private theorem leftBlockUnit_cross_positive (e : ExteriorProducts) (n N p q : ℕ) (hp : p ≠ 0)
    (a : Reduced (T 0 0) p) (b : Reduced (T n N) q) :
    pullback F₂ ((p + q : ℕ) : ℤ) (leftBlockUnit e n N) (e.cross 0 n 0 N p q a b) = 0 := by
  obtain ⟨A, rfl⟩ := (pointPairReduction (T 0 0) p).surjective a
  obtain ⟨B, rfl⟩ := (pointPairReduction (T n N) q).surjective b
  rw [pointPairReduction_apply (T 0 0) p A, pointPairReduction_apply (T n N) q B]
  refine (leftBlockUnit_cross e n N p q A B).trans ?_
  have h := constantPullbackPositive (T n N).space (T 0 0).space
    (diskClass onSphere rankZeroDisk) p hp (FieldProducts.Specs.forget F₂ RankZeroPair p A)
  erw [h, map_zero, LinearMap.zero_apply, map_zero]

private theorem cup_left_unit_cast (X : TopCat.{0}) (p : ℕ) (a : HC F₂ X p) :
    (eqToHom (congrArg (HC F₂ X) (congrArg Nat.cast (Nat.zero_add p) :
      ((0 + p : ℕ) : ℤ) = p)))
      (cup F₂ X 0 p (Flags.Specs.cohomologyUnit X) a) = a := by
  have h := (represented_product_laws F₂ X (hCup F₂ X) (hOne F₂ X)
    (hCup_represents F₂ X) (P202.CupProduct.representedCup F₂ X).unit_represents).1 p a
  have he := (Sigma.mk.inj_iff.mp h).2
  have ht {i j : ℤ} (hij : i = j) (u : HC F₂ X i) :
      HEq ((eqToHom (congrArg (HC F₂ X) hij)) u) u := by
    subst j
    rfl
  exact eq_of_heq ((ht (congrArg Nat.cast (Nat.zero_add p)) _).trans he)

private theorem ordinaryToReduced_degreeCast (X : BasedSpace.{0}) {i j : ℤ} (h : i = j) (a : HC F₂ X.space i) :
    degreeCast X h (ordinaryToReduced X.space i a) =
      ordinaryToReduced X.space j ((eqToHom (congrArg (HC F₂ X.space) h)) a) := by
  subst j
  rfl

set_option maxHeartbeats 1100000 in
private theorem leftBlockUnit_cross_zero {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (n N q : ℕ) (a : Reduced (T 0 0) 0) (b : Reduced (T n N) q) :
    degreeCast (T n N) (congrArg Nat.cast (Nat.zero_add q))
      (pullback F₂ ((0 + q : ℕ) : ℤ) (leftBlockUnit e n N) (e.cross 0 n 0 N 0 q a b)) =
      rankZeroEvaluation r a • b := by
  obtain ⟨A, rfl⟩ := rankZeroReduction.surjective a
  obtain ⟨B, rfl⟩ := (pointPairReduction (T n N) q).surjective b
  rw [pointPairReduction_apply (T 0 0) 0 A, pointPairReduction_apply (T n N) q B]
  rw [leftBlockUnit_cross e n N 0 q A B, ordinaryToReduced_degreeCast]
  let X := (T n N).space
  let Q := MOClasses.Specs.pointPair (T n N)
  let b₀ : HC F₂ X q := FieldProducts.Specs.forget F₂ Q q B
  let c := rankZeroEvaluation r (MOClasses.Specs.pointPairToReduced (T 0 0) 0 A)
  erw [constantPullbackRankZero r X A]
  have hc : cup F₂ X 0 q (c • Flags.Specs.cohomologyUnit X) b₀ =
      c • cup F₂ X 0 q (Flags.Specs.cohomologyUnit X) b₀ := by
    erw [(cup F₂ X 0 q).map_smul, LinearMap.smul_apply]
  erw [hc]
  let E := eqToHom (congrArg (HC F₂ X) (congrArg Nat.cast (Nat.zero_add q) :
    ((0 + q : ℕ) : ℤ) = q))
  erw [E.hom.map_smul, cup_left_unit_cast X q b₀, (ordinaryToReduced X (q : ℤ)).hom.map_smul]
  exact congrArg (fun z => c • z)
    (congrArg (fun j => j B) (ordinaryToReduced_forget Q q))

private def thomIndexMap {n m N L : ℕ} (hn : n = m) (hN : N = L) :
    BasedMap (T n N) (T m L) := by
  subst m
  subst L
  exact BasedMap.id _

private theorem thomIndexMap_disk {n m N L : ℕ} (hn : n = m) (hN : N = L) (p : Disk n (Fin N)) :
    thomIndexMap hn hN (diskClass onSphere p) =
      diskClass onSphere (orderedDisk hn (finCongr hN) p) := by
  subst m
  subst L
  apply congrArg (diskClass onSphere)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    rfl
  · rfl

private theorem blockMap_disk {W : StableModel} {r : Restrictions W} (β : BlockStages W r)
    {n m N L : ℕ} (p : Disk n (Fin N)) (q : Disk m (Fin L)) :
    β.β n m N L (smashClass (diskClass onSphere p) (diskClass onSphere q)) =
      diskClass onSphere (productDisk p q) := by
  obtain ⟨_, _, he, hp⟩ := β.geometric n m N L
  rw [← he, hp]

private theorem rightBlockUnit_comp {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (β : BlockStages W r) (n N : ℕ) :
    (thomIndexMap (Nat.add_zero n) (Nat.add_zero N)).comp
      ((β.β n 0 N 0).comp (rightBlockUnit e n N)) = BasedMap.id _ := by
  apply BasedMap.ext
  intro x
  induction x using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨⟩ | p
    · exact (BasedMap.comp _ _).point_eq
    · change thomIndexMap (Nat.add_zero n) (Nat.add_zero N)
        (β.β n 0 N 0 (smashClass (diskClass onSphere p) (diskClass onSphere rankZeroDisk))) = _
      rw [blockMap_disk, thomIndexMap_disk]
      exact congrArg (diskClass onSphere) (MO.blockUnit n N p).2

private theorem leftBlockUnit_comp {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (β : BlockStages W r) (n N : ℕ) :
    (thomIndexMap (Nat.zero_add n) (Nat.zero_add N)).comp
      ((β.β 0 n 0 N).comp (leftBlockUnit e n N)) = BasedMap.id _ := by
  apply BasedMap.ext
  intro x
  induction x using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨⟩ | p
    · exact (BasedMap.comp _ _).point_eq
    · change thomIndexMap (Nat.zero_add n) (Nat.zero_add N)
        (β.β 0 n 0 N (smashClass (diskClass onSphere rankZeroDisk) (diskClass onSphere p))) = _
      rw [blockMap_disk, thomIndexMap_disk]
      exact congrArg (diskClass onSphere) (MO.blockUnit n N p).1

/-- A stable two-factor comparison detects each first-factor restriction.
The second factor is tested against the degree-zero Thom class. -/
private theorem restriction_injective_of_comparison {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (q n m N L : ℕ)
    (h : Function.Injective (comparison r e q n m N L)) :
    Function.Injective (r.r n N q) := by
  classical
  let i : Diagonal q := ⟨(q, 0), Nat.add_zero q⟩
  let ι := DirectSum.lof F₂ (Diagonal q)
    (fun j => Grade W j.val.1 ⊗[F₂] Grade W j.val.2) i
  intro x y hxy
  have hs : comparison r e q n m N L (ι (x ⊗ₜ[F₂] W.u)) =
      comparison r e q n m N L (ι (y ⊗ₜ[F₂] W.u)) := by
    dsimp only [ι, comparison]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [show r.r n N (i.val.1 : ℤ) x = r.r n N (i.val.1 : ℤ) y from hxy]
  have ht := congrArg (DirectSum.component F₂ (Diagonal q)
    (fun j => Grade W j.val.1 ⊗[F₂] Grade W j.val.2) i) (h hs)
  change DirectSum.component F₂ _ _ i (ι (x ⊗ₜ[F₂] W.u)) =
    DirectSum.component F₂ _ _ i (ι (y ⊗ₜ[F₂] W.u)) at ht
  simp only [ι, DirectSum.component.lof_self] at ht
  let c : Grade W 0 →ₗ[F₂] F₂ :=
    (rankZeroEvaluation r).toLinearMap ∘ₗ r.r 0 0 0
  have he := congrArg (fun z =>
    TensorProduct.rid F₂ (Grade W q) (c.lTensor (Grade W q) z)) ht
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, c, LinearMap.comp_apply,
    LinearEquiv.coe_coe] at he
  change rankZeroEvaluation r (r.r 0 0 0 W.u) • x =
    rankZeroEvaluation r (r.r 0 0 0 W.u) • y at he
  simpa only [rankZeroEvaluation_unit, one_smul] using he

private theorem restriction_right_injective_of_comparison {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (q n m N L : ℕ)
    (h : Function.Injective (comparison r e q n m N L)) :
    Function.Injective (r.r m L q) := by
  classical
  let i : Diagonal q := ⟨(0, q), Nat.zero_add q⟩
  let ι := DirectSum.lof F₂ (Diagonal q)
    (fun j => Grade W j.val.1 ⊗[F₂] Grade W j.val.2) i
  intro x y hxy
  have hs : comparison r e q n m N L (ι (W.u ⊗ₜ[F₂] x)) =
      comparison r e q n m N L (ι (W.u ⊗ₜ[F₂] y)) := by
    dsimp only [ι, comparison]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [show r.r m L (i.val.2 : ℤ) x = r.r m L (i.val.2 : ℤ) y from hxy]
  have ht := congrArg (DirectSum.component F₂ (Diagonal q)
    (fun j => Grade W j.val.1 ⊗[F₂] Grade W j.val.2) i) (h hs)
  change DirectSum.component F₂ _ _ i (ι (W.u ⊗ₜ[F₂] x)) =
    DirectSum.component F₂ _ _ i (ι (W.u ⊗ₜ[F₂] y)) at ht
  simp only [ι, DirectSum.component.lof_self] at ht
  let c : Grade W 0 →ₗ[F₂] F₂ :=
    (rankZeroEvaluation r).toLinearMap ∘ₗ r.r 0 0 0
  have he := congrArg (fun z =>
    TensorProduct.lid F₂ (Grade W q) (c.rTensor (Grade W q) z)) ht
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, c, LinearMap.comp_apply,
    LinearEquiv.coe_coe] at he
  change rankZeroEvaluation r (r.r 0 0 0 W.u) • x =
    rankZeroEvaluation r (r.r 0 0 0 W.u) • y at he
  simpa only [rankZeroEvaluation_unit, one_smul] using he

/-- One positive stage can be chosen simultaneously for the finitely many
stable degrees that appear in a fixed graded tensor. -/
private theorem commonStableStage {W : StableModel} {r : Restrictions W} {e : ExteriorProducts}
    (h : InStableRange r e) (d : ℕ) :
    ∃ n N : ℕ, 0 < n ∧ ∀ p ≤ d, Function.Bijective (comparison r e p n n N N) := by
  classical
  choose k hk using h
  let S := Finset.range (d + 1)
  let n := S.sup k + 1
  have hn (p : ℕ) (hp : p ∈ S) : k p ≤ n :=
    (Finset.le_sup (f := k) hp).trans (Nat.le_succ _)
  choose B C hBC using fun p : S => hk p n n (hn p p.property) (hn p p.property)
  let N := Finset.univ.sup (fun p : S => max (B p) (C p))
  refine ⟨n, N, Nat.succ_pos _, ?_⟩
  intro p hp
  let j : S := ⟨p, Finset.mem_range.mpr (by omega)⟩
  have hN : max (B j) (C j) ≤ N := Finset.le_sup (f := fun j : S => max (B j) (C j)) (Finset.mem_univ j)
  exact hBC j N N ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)

/-- Homogeneous right-associated triples, before including the factors in the
total graded module. The second summand is grouped by its total degree. -/
private abbrev TripleDegree (W : StableModel) (d : ℕ) :=
  ⨁ i : Diagonal d, Grade W i.val.1 ⊗[F₂] TensorDegree W i.val.2

private def gradedComul (W : StableModel) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q) :
    Total W →ₗ[F₂] Total W ⊗[F₂] Total W :=
  DirectSum.toModule F₂ ℕ _ (fun q => inclTensor W q ∘ₗ Δ q)

private def gradedCounit (W : StableModel) (r : Restrictions W)
    (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂) : Total W →ₗ[F₂] F₂ :=
  DirectSum.toModule F₂ ℕ _ (fun
    | 0 => v.toLinearMap ∘ₗ r.r 0 0 0
    | _ + 1 => 0)

@[simp] private theorem gradedComul_incl (W : StableModel)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q) (q : ℕ) (x : Grade W q) :
    gradedComul W Δ (incl W q x) = inclTensor W q (Δ q x) :=
  DirectSum.toModule_lof _ _ _

@[simp] private theorem gradedCounit_incl_zero (W : StableModel) (r : Restrictions W)
    (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂) (x : Grade W 0) :
    gradedCounit W r v (incl W 0 x) = v (r.r 0 0 0 x) :=
  DirectSum.toModule_lof _ _ _

@[simp] private theorem gradedCounit_incl_succ (W : StableModel) (r : Restrictions W)
    (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂) (q : ℕ) (x : Grade W (q + 1)) :
    gradedCounit W r v (incl W (q + 1) x) = 0 :=
  DirectSum.toModule_lof _ _ _

private theorem exists_degreeZero_tensor_scalar (W : StableModel)
    (spanZero : ∀ x : Grade W 0, ∃ t : F₂, x = t • W.u)
    (z : TensorDegree W 0) :
    ∃ t : F₂, inclTensor W 0 z = t • (incl W 0 W.u ⊗ₜ[F₂] incl W 0 W.u) := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · intro i z
    rcases i with ⟨⟨p, q⟩, h⟩
    have hp : p = 0 := by change p + q = 0 at h; omega
    have hq : q = 0 := by change p + q = 0 at h; omega
    subst p
    subst q
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        obtain ⟨s, rfl⟩ := spanZero a
        obtain ⟨t, rfl⟩ := spanZero b
        refine ⟨s * t, ?_⟩
        change inclTensor W 0
          (DirectSum.lof F₂ _ _ ⟨(0, 0), h⟩ ((s • W.u) ⊗ₜ[F₂] (t • W.u))) = _
        rw [inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul]
        simp only [map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, mul_comm t s]
    | add a b ha hb =>
        obtain ⟨s, hs⟩ := ha
        obtain ⟨t, ht⟩ := hb
        exact ⟨s + t, by rw [map_add, map_add, hs, ht, add_smul]⟩
  · intro a b ha hb
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s + t, by rw [map_add, hs, ht, add_smul]⟩

/-- The counit law and degree-zero spanning force the normalized class to be group-like. -/
private theorem gradedComul_unit (W : StableModel) (r : Restrictions W)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂)
    (spanZero : ∀ x : Grade W 0, ∃ t : F₂, x = t • W.u)
    (hunit : v (r.r 0 0 0 W.u) = 1)
    (hleft : (gradedCounit W r v).rTensor (Total W)
        (gradedComul W Δ (incl W 0 W.u)) = 1 ⊗ₜ[F₂] incl W 0 W.u) :
    gradedComul W Δ (incl W 0 W.u) = incl W 0 W.u ⊗ₜ[F₂] incl W 0 W.u := by
  obtain ⟨t, ht⟩ := exists_degreeZero_tensor_scalar W spanZero (Δ 0 W.u)
  rw [gradedComul_incl] at hleft ⊢
  rw [ht, map_smul, LinearMap.rTensor_tmul, gradedCounit_incl_zero, hunit] at hleft
  have hf := congrArg
    (fun z => (TensorProduct.lid F₂ (Total W)).toLinearMap z) hleft
  have hs : t • incl W 0 W.u = incl W 0 W.u := by
    simpa only [map_smul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul] using hf
  have hu := congrArg (gradedCounit W r v) hs
  simp only [map_smul, gradedCounit_incl_zero, hunit, smul_eq_mul, mul_one] at hu
  rw [ht, hu, one_smul]

/-- Assemble the global laws from the equations on homogeneous inclusions. -/
@[instance_reducible] private def coalgebraOfHomogeneousLaws (W : StableModel) (r : Restrictions W)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂)
    (hassoc : ∀ q x, TensorProduct.assoc F₂ (Total W) (Total W) (Total W)
      ((gradedComul W Δ).rTensor (Total W) (gradedComul W Δ (incl W q x))) =
        (gradedComul W Δ).lTensor (Total W) (gradedComul W Δ (incl W q x)))
    (hleft : ∀ q x, (gradedCounit W r v).rTensor (Total W)
        (gradedComul W Δ (incl W q x)) = 1 ⊗ₜ[F₂] incl W q x)
    (hright : ∀ q x, (gradedCounit W r v).lTensor (Total W)
        (gradedComul W Δ (incl W q x)) = incl W q x ⊗ₜ[F₂] 1) :
    Coalgebra F₂ (Total W) where
  comul := gradedComul W Δ
  counit := gradedCounit W r v
  coassoc := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    exact hassoc q
  rTensor_counit_comp_comul := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    exact hleft q
  lTensor_counit_comp_comul := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    exact hright q

private theorem pullback_based_comp {X Y Z : BasedSpace.{0}} (f : BasedMap X Y)
    (g : BasedMap Y Z) (k : ℤ) (x : Reduced Z k) :
    pullback F₂ k (g.comp f) x = pullback F₂ k f (pullback F₂ k g x) :=
  congrArg (fun j => j x) ((reducedCohomologyFunctor F₂ k).map_comp
    (TopCat.ofHom g.hom).op (TopCat.ofHom f.hom).op)

private theorem pullback_based_id (X : BasedSpace.{0}) (k : ℤ) (x : Reduced X k) :
    pullback F₂ k (BasedMap.id X) x = x :=
  congrArg (fun j => j x) ((reducedCohomologyFunctor F₂ k).map_id (op X.space))

private theorem degreeCast_comp_apply (X : BasedSpace.{0}) {i j k : ℤ}
    (h : i = j) (h' : j = k) (a : Reduced X i) :
    degreeCast X h' (degreeCast X h a) = degreeCast X (h.trans h') a := by
  subst j
  subst k
  rfl

private theorem degreeCast_same_apply (X : BasedSpace.{0}) (i : ℤ) (a : Reduced X i) :
    degreeCast X rfl a = a := rfl

private theorem degreeCast_pullback {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    {i j : ℤ} (h : i = j) (a : Reduced Y i) :
    degreeCast X h (pullback F₂ i f a) = pullback F₂ j f (degreeCast Y h a) := by
  subst j
  rfl

private def gradeZeroCounit (W : StableModel) (r : Restrictions W) : Grade W 0 →ₗ[F₂] F₂ :=
  (rankZeroEvaluation r).toLinearMap ∘ₗ r.r 0 0 0

private def rightCounitContraction (W : StableModel) (r : Restrictions W) (q : ℕ) :
    TensorDegree W q →ₗ[F₂] Grade W q :=
  (TensorProduct.rid F₂ (Grade W q)).toLinearMap ∘ₗ
    (gradeZeroCounit W r).lTensor (Grade W q) ∘ₗ
      DirectSum.component F₂ (Diagonal q) (fun i => Grade W i.val.1 ⊗[F₂] Grade W i.val.2)
        ⟨(q, 0), Nat.add_zero q⟩

private theorem rightCounitContraction_incl (W : StableModel) (r : Restrictions W) (q : ℕ)
    (z : TensorDegree W q) :
    (gradedCounit W r (rankZeroEvaluation r)).lTensor (Total W) (inclTensor W q z) =
      incl W q (rightCounitContraction W r q z) ⊗ₜ[F₂] 1 := by
  let L := (gradedCounit W r (rankZeroEvaluation r)).lTensor (Total W) ∘ₗ inclTensor W q
  let R := (TensorProduct.mk F₂ (Total W) F₂).flip 1 ∘ₗ
    incl W q ∘ₗ rightCounitContraction W r q
  change L z = R z
  suffices h : L = R from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  rcases i with ⟨⟨p, s⟩, h⟩
  change p + s = q at h
  cases s with
  | zero =>
    have hp : p = q := by omega
    subst p
    change L (DirectSum.lof F₂ _ _ ⟨(q, 0), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(q, 0), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, LinearMap.comp_apply, inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, gradedCounit_incl_zero, rightCounitContraction,
      DirectSum.component.lof_self, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      gradeZeroCounit, map_smul]
    let c := rankZeroEvaluation r (r.r 0 0 0 b)
    change incl W q a ⊗ₜ[F₂] c = c • (incl W q a ⊗ₜ[F₂] (1 : F₂))
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  | succ s =>
    have hne : (⟨(p, s + 1), h⟩ : Diagonal q) ≠ ⟨(q, 0), Nat.add_zero q⟩ := by
      intro h'
      exact Nat.succ_ne_zero s (congrArg (fun j : Diagonal q => j.val.2) h')
    change L (DirectSum.lof F₂ _ _ ⟨(p, s + 1), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(p, s + 1), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, LinearMap.comp_apply, inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, gradedCounit_incl_succ, rightCounitContraction,
      DirectSum.component.of, dite_eq_right hne, map_zero, TensorProduct.tmul_zero]

private theorem rightCounitContraction_comparison (W : StableModel) (r : Restrictions W)
    (e : ExteriorProducts) (q n N : ℕ) (z : TensorDegree W q) :
    r.r n N q (rightCounitContraction W r q z) =
      pullback F₂ ((n : ℤ) + q) (rightBlockUnit e n N)
        (degreeCast (StagePair n 0 N 0) (by push_cast; rfl)
          (comparison r e q n 0 N 0 z)) := by
  let L := r.r n N q ∘ₗ rightCounitContraction W r q
  let R := (pullback F₂ ((n : ℤ) + q) (rightBlockUnit e n N)).hom ∘ₗ
    degreeCast (StagePair n 0 N 0) (by push_cast; rfl) ∘ₗ comparison r e q n 0 N 0
  change L z = R z
  suffices h : L = R from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  rcases i with ⟨⟨p, s⟩, h⟩
  change p + s = q at h
  cases s with
  | zero =>
    have hp : p = q := by omega
    subst p
    change L (DirectSum.lof F₂ _ _ ⟨(q, 0), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(q, 0), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, rightCounitContraction, LinearMap.comp_apply, DirectSum.component.lof_self,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, gradeZeroCounit, map_smul]
    rw [comparison, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rw [degreeCast_comp_apply, ← degreeCast_pullback]
    erw [rightBlockUnit_cross_zero r e n N (n + q)]
    rfl
  | succ s =>
    have hne : (⟨(p, s + 1), h⟩ : Diagonal q) ≠ ⟨(q, 0), Nat.add_zero q⟩ := by
      intro h'
      exact Nat.succ_ne_zero s (congrArg (fun j : Diagonal q => j.val.2) h')
    change L (DirectSum.lof F₂ _ _ ⟨(p, s + 1), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(p, s + 1), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, rightCounitContraction, LinearMap.comp_apply, DirectSum.component.of,
      dite_eq_right hne, map_zero]
    rw [comparison, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rw [degreeCast_comp_apply, ← degreeCast_pullback,
      rightBlockUnit_cross_positive e n N _ (0 + (s + 1)) (by omega), map_zero]

private theorem normalized_right_counit (W : StableModel) (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (hr : InStableRange r e) (q : ℕ) (x : Grade W q) :
    (gradedCounit W r (rankZeroEvaluation r)).lTensor (Total W)
      (gradedComul W Δ (incl W q x)) = incl W q x ⊗ₜ[F₂] 1 := by
  obtain ⟨k, hk⟩ := hr q
  obtain ⟨N, L, hNL⟩ := hk k k le_rfl le_rfl
  have hinj := restriction_injective_of_comparison r e q k k N L (hNL N L le_rfl le_rfl).injective
  rw [gradedComul_incl, rightCounitContraction_incl]
  congr 1
  apply congrArg (incl W q)
  apply hinj
  rw [rightCounitContraction_comparison, hΔ q x k 0 N 0, blockPullback,
    degreeCast_pullback, degreeCast_comp_apply, degreeCast_same_apply, ← pullback_based_comp]
  have hgeom : (β.β k 0 N 0).comp (rightBlockUnit e k N) = BasedMap.id _ := by
    exact rightBlockUnit_comp e β k N
  rw [hgeom, pullback_based_id]
  rfl

private def leftCounitContraction (W : StableModel) (r : Restrictions W) (q : ℕ) :
    TensorDegree W q →ₗ[F₂] Grade W q :=
  (TensorProduct.lid F₂ (Grade W q)).toLinearMap ∘ₗ
    (gradeZeroCounit W r).rTensor (Grade W q) ∘ₗ
      DirectSum.component F₂ (Diagonal q) (fun i => Grade W i.val.1 ⊗[F₂] Grade W i.val.2)
        ⟨(0, q), Nat.zero_add q⟩

private theorem leftCounitContraction_incl (W : StableModel) (r : Restrictions W) (q : ℕ)
    (z : TensorDegree W q) :
    (gradedCounit W r (rankZeroEvaluation r)).rTensor (Total W) (inclTensor W q z) =
      1 ⊗ₜ[F₂] incl W q (leftCounitContraction W r q z) := by
  let L := (gradedCounit W r (rankZeroEvaluation r)).rTensor (Total W) ∘ₗ inclTensor W q
  let R := TensorProduct.mk F₂ F₂ (Total W) 1 ∘ₗ
    incl W q ∘ₗ leftCounitContraction W r q
  change L z = R z
  suffices h : L = R from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  rcases i with ⟨⟨p, s⟩, h⟩
  change p + s = q at h
  cases p with
  | zero =>
    have hs : s = q := by omega
    subst s
    change L (DirectSum.lof F₂ _ _ ⟨(0, q), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(0, q), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, LinearMap.comp_apply, inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, gradedCounit_incl_zero, leftCounitContraction,
      DirectSum.component.lof_self, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      gradeZeroCounit, map_smul]
    let c := rankZeroEvaluation r (r.r 0 0 0 a)
    change c ⊗ₜ[F₂] incl W q b = c • ((1 : F₂) ⊗ₜ[F₂] incl W q b)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | succ p =>
    have hne : (⟨(p + 1, s), h⟩ : Diagonal q) ≠ ⟨(0, q), Nat.zero_add q⟩ := by
      intro h'
      exact Nat.succ_ne_zero p (congrArg (fun j : Diagonal q => j.val.1) h')
    change L (DirectSum.lof F₂ _ _ ⟨(p + 1, s), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(p + 1, s), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, LinearMap.comp_apply, inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, gradedCounit_incl_succ, leftCounitContraction,
      DirectSum.component.of, dite_eq_right hne, map_zero, TensorProduct.zero_tmul]

private theorem leftCounitContraction_comparison (W : StableModel) (r : Restrictions W)
    (e : ExteriorProducts) (q n N : ℕ) (z : TensorDegree W q) :
    r.r n N q (leftCounitContraction W r q z) =
      pullback F₂ ((n : ℤ) + q) (leftBlockUnit e n N)
        (degreeCast (StagePair 0 n 0 N) (by push_cast; simp)
          (comparison r e q 0 n 0 N z)) := by
  let L := r.r n N q ∘ₗ leftCounitContraction W r q
  let R := (pullback F₂ ((n : ℤ) + q) (leftBlockUnit e n N)).hom ∘ₗ
    degreeCast (StagePair 0 n 0 N) (by push_cast; simp) ∘ₗ comparison r e q 0 n 0 N
  change L z = R z
  suffices h : L = R from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  rcases i with ⟨⟨p, s⟩, h⟩
  change p + s = q at h
  cases p with
  | zero =>
    have hs : s = q := by omega
    subst s
    change L (DirectSum.lof F₂ _ _ ⟨(0, q), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(0, q), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, leftCounitContraction, LinearMap.comp_apply, DirectSum.component.lof_self,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, gradeZeroCounit, map_smul]
    rw [comparison, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rw [degreeCast_comp_apply, ← degreeCast_pullback]
    let X := T n N
    let c₁ := degreeCast (T 0 0) (Nat.cast_add 0 0).symm (r.r 0 0 0 a)
    let c₂ := degreeCast X (Nat.cast_add n q).symm (r.r n N q b)
    let u := pullback F₂ ((0 + (n + q) : ℕ) : ℤ) (leftBlockUnit e n N)
      (e.cross 0 n 0 N 0 (n + q) c₁ c₂)
    change _ = degreeCast X (by omega : ((0 + (n + q) : ℕ) : ℤ) = (n : ℤ) + q) u
    have hc := leftBlockUnit_cross_zero r e n N (n + q) c₁ c₂
    have ht := congrArg (degreeCast X (Nat.cast_add n q)) hc
    erw [degreeCast_comp_apply] at ht
    rw [ht, map_smul, degreeCast_comp_apply, degreeCast_same_apply]
    rfl
  | succ p =>
    have hne : (⟨(p + 1, s), h⟩ : Diagonal q) ≠ ⟨(0, q), Nat.zero_add q⟩ := by
      intro h'
      exact Nat.succ_ne_zero p (congrArg (fun j : Diagonal q => j.val.1) h')
    change L (DirectSum.lof F₂ _ _ ⟨(p + 1, s), h⟩ (a ⊗ₜ[F₂] b)) =
      R (DirectSum.lof F₂ _ _ ⟨(p + 1, s), h⟩ (a ⊗ₜ[F₂] b))
    simp only [L, R, leftCounitContraction, LinearMap.comp_apply, DirectSum.component.of,
      dite_eq_right hne, map_zero]
    rw [comparison, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rw [degreeCast_comp_apply, ← degreeCast_pullback,
      leftBlockUnit_cross_positive e n N (0 + (p + 1)) _ (by omega), map_zero]

private theorem thomIndexMap_restriction {W : StableModel} (r : Restrictions W)
    {n m N L : ℕ} (hn : n = m) (hN : N = L) (q : ℤ) (x : W.M q) :
    pullback F₂ ((m : ℤ) + q) (thomIndexMap hn hN) (r.r m L q x) =
      degreeCast (T n N) (congrArg (fun k : ℕ => (k : ℤ) + q) hn) (r.r n N q x) := by
  subst m
  subst L
  exact pullback_based_id (T n N) ((n : ℤ) + q) (r.r n N q x)

private theorem normalized_left_counit (W : StableModel) (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (hr : InStableRange r e) (q : ℕ) (x : Grade W q) :
    (gradedCounit W r (rankZeroEvaluation r)).rTensor (Total W)
      (gradedComul W Δ (incl W q x)) = 1 ⊗ₜ[F₂] incl W q x := by
  obtain ⟨k, hk⟩ := hr q
  obtain ⟨N, L, hNL⟩ := hk k k le_rfl le_rfl
  have hinj := restriction_right_injective_of_comparison r e q k k N L (hNL N L le_rfl le_rfl).injective
  rw [gradedComul_incl, leftCounitContraction_incl]
  congr 1
  apply congrArg (incl W q)
  apply hinj
  rw [leftCounitContraction_comparison, hΔ q x 0 k 0 L, blockPullback,
    degreeCast_pullback, degreeCast_comp_apply, ← pullback_based_comp]
  let f := (β.β 0 k 0 L).comp (leftBlockUnit e k L)
  let g := thomIndexMap (Nat.zero_add k) (Nat.zero_add L)
  let a := degreeCast (T (0 + k) (0 + L)) (by omega : ((0 + k : ℕ) : ℤ) + q = (k : ℤ) + q)
    (r.r (0 + k) (0 + L) q x)
  change pullback F₂ ((k : ℤ) + q) f a = _
  have hgeom : g.comp f = BasedMap.id _ := leftBlockUnit_comp e β k L
  have hunit := pullback_based_comp f g ((k : ℤ) + q) (r.r k L q x)
  have ha : pullback F₂ ((k : ℤ) + q) g (r.r k L q x) = a :=
    thomIndexMap_restriction r (Nat.zero_add k) (Nat.zero_add L) q x
  rw [hgeom, pullback_based_id, ha] at hunit
  exact hunit.symm

/-- The normalized maps satisfy the coalgebra conclusion once coassociativity
has been checked on the homogeneous inclusions. -/
private theorem assembleBlockCoalgebra (W : StableModel) (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (hr : InStableRange r e)
    (spanZero : ∀ x : Grade W 0, ∃ t : F₂, x = t • W.u)
    (hassoc : ∀ q x, TensorProduct.assoc F₂ (Total W) (Total W) (Total W)
      ((gradedComul W Δ).rTensor (Total W) (gradedComul W Δ (incl W q x))) =
        (gradedComul W Δ).lTensor (Total W) (gradedComul W Δ (incl W q x))) :
    ∃ (C : Coalgebra F₂ (Total W)) (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂),
      IsRankZeroEvaluation v ∧
      (∀ q x, C.comul (incl W q x) = inclTensor W q (Δ q x)) ∧
      (∀ x, C.counit (incl W 0 x) = v (r.r 0 0 0 x)) ∧
      (∀ q x, C.counit (incl W (q + 1) x) = 0) ∧
      C.counit (incl W 0 W.u) = 1 ∧
      C.comul (incl W 0 W.u) = incl W 0 W.u ⊗ₜ[F₂] incl W 0 W.u := by
  let v := rankZeroEvaluation r
  have hl := normalized_left_counit W r e β Δ hΔ hr
  have hh := normalized_right_counit W r e β Δ hΔ hr
  let C := coalgebraOfHomogeneousLaws W r Δ v hassoc hl hh
  exact ⟨C, v, rankZeroEvaluation_spec r, gradedComul_incl W Δ, gradedCounit_incl_zero W r v,
    gradedCounit_incl_succ W r v, (gradedCounit_incl_zero W r v W.u).trans (rankZeroEvaluation_unit r),
    gradedComul_unit W r Δ v spanZero (rankZeroEvaluation_unit r) (hl 0 W.u)⟩

open Topology
open private collapse_eq_iff compactDisk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private abbrev threeFaces {A B D : Type} (S : A → Prop) (T : B → Prop) (U : D → Prop)
    (x : A × B × D) : Prop :=
  S x.1 ∨ T x.2.1 ∨ U x.2.2

private def rawTripleCollapse {A B D : Type} (S : A → Prop) (T : B → Prop) (U : D → Prop) :
    (Unit ⊕ A) × (Unit ⊕ B) × (Unit ⊕ D) → BasedCollapse (threeFaces S T U)
  | (.inr x, .inr y, .inr z) => diskClass _ (x, y, z)
  | _ => basepoint _

private theorem continuous_rawTripleCollapse {A B D : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace D] (S : A → Prop) (T : B → Prop) (U : D → Prop) :
    Continuous (rawTripleCollapse S T U) := by
  let e₁ := (@Homeomorph.sumProdDistrib Unit A ((Unit ⊕ B) × (Unit ⊕ D)) _ _ _)
  let e₂ := (Homeomorph.prodCongr (Homeomorph.refl A)
    (@Homeomorph.sumProdDistrib Unit B (Unit ⊕ D) _ _ _)).trans
    (@Homeomorph.prodSumDistrib A (Unit × (Unit ⊕ D)) (B × (Unit ⊕ D)) _ _ _)
  let e₃ := (Homeomorph.prodAssoc A B (Unit ⊕ D)).symm.trans
    (@Homeomorph.prodSumDistrib (A × B) Unit D _ _ _)
  have h₃ : Continuous (fun p : A × B × (Unit ⊕ D) =>
      rawTripleCollapse S T U (.inr p.1, .inr p.2.1, p.2.2)) := by
    let d (p : (A × B) × D) := diskClass (threeFaces S T U) (p.1.1, p.1.2, p.2)
    have hd : Continuous d :=
      (continuous_quot_mk.comp continuous_inr).comp (Homeomorph.prodAssoc A B D).continuous
    let g : ((A × B) × Unit) ⊕ ((A × B) × D) → BasedCollapse (threeFaces S T U) :=
      Sum.elim (fun _ => basepoint _) d
    have hg : Continuous g := continuous_sum_dom.mpr ⟨continuous_const, hd⟩
    refine (hg.comp e₃.continuous).congr ?_
    rintro ⟨a, b, (c | c)⟩ <;> rfl
  have h₂ : Continuous (fun p : A × (Unit ⊕ B) × (Unit ⊕ D) =>
      rawTripleCollapse S T U (.inr p.1, p.2)) := by
    let g : (A × Unit × (Unit ⊕ D)) ⊕ (A × B × (Unit ⊕ D)) → BasedCollapse (threeFaces S T U) :=
      Sum.elim (fun _ => basepoint _) (fun p => rawTripleCollapse S T U (.inr p.1, .inr p.2.1, p.2.2))
    have hg : Continuous g := continuous_sum_dom.mpr ⟨continuous_const, h₃⟩
    refine (hg.comp e₂.continuous).congr ?_
    rintro ⟨a, (b | b), c⟩ <;> rfl
  let g : (Unit × (Unit ⊕ B) × (Unit ⊕ D)) ⊕ (A × (Unit ⊕ B) × (Unit ⊕ D)) →
      BasedCollapse (threeFaces S T U) :=
    Sum.elim (fun _ => basepoint _) (fun p => rawTripleCollapse S T U (.inr p.1, p.2))
  have hg : Continuous g := continuous_sum_dom.mpr ⟨continuous_const, h₂⟩
  refine (hg.comp e₁.continuous).congr ?_
  rintro ⟨(a | a), b, c⟩ <;> rfl

private theorem rawTripleCollapse_fibers {A B D : Type} (S : A → Prop) (T : B → Prop) (U : D → Prop)
    (a a' : Unit ⊕ A) (b b' : Unit ⊕ B) (c c' : Unit ⊕ D)
    (ha : Quot.mk (basedCollapseRel S) a = Quot.mk (basedCollapseRel S) a')
    (hb : Quot.mk (basedCollapseRel T) b = Quot.mk (basedCollapseRel T) b')
    (hc : Quot.mk (basedCollapseRel U) c = Quot.mk (basedCollapseRel U) c') :
    rawTripleCollapse S T U (a, b, c) = rawTripleCollapse S T U (a', b', c') := by
  have left (x : Unit ⊕ A) (y : Unit ⊕ B) (z : Unit ⊕ D)
      (h : Sum.elim (fun _ => True) S x) :
      rawTripleCollapse S T U (x, y, z) = basepoint _ := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;> rcases z with ⟨⟩ | z
    all_goals try rfl
    exact Quot.sound ⟨Or.inl h, trivial⟩
  have mid (x : Unit ⊕ A) (y : Unit ⊕ B) (z : Unit ⊕ D)
      (h : Sum.elim (fun _ => True) T y) :
      rawTripleCollapse S T U (x, y, z) = basepoint _ := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;> rcases z with ⟨⟩ | z
    all_goals try rfl
    exact Quot.sound ⟨Or.inr (Or.inl h), trivial⟩
  have right (x : Unit ⊕ A) (y : Unit ⊕ B) (z : Unit ⊕ D)
      (h : Sum.elim (fun _ => True) U z) :
      rawTripleCollapse S T U (x, y, z) = basepoint _ := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;> rcases z with ⟨⟩ | z
    all_goals try rfl
    exact Quot.sound ⟨Or.inr (Or.inr h), trivial⟩
  rcases (collapse_eq_iff a a').1 ha with rfl | ⟨h, h'⟩
  · rcases (collapse_eq_iff b b').1 hb with rfl | ⟨h, h'⟩
    · rcases (collapse_eq_iff c c').1 hc with rfl | ⟨h, h'⟩
      · rfl
      · exact (right a b c h).trans (right a b c' h').symm
    · exact (mid a b c h).trans (mid a b' c' h').symm
  · exact (left a b c h).trans (left a' b' c' h').symm

private theorem tripleCollapse_exists {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [CompactSpace A] [CompactSpace B] [CompactSpace D]
    (S : A → Prop) (T : B → Prop) (U : D → Prop)
    [T2Space (BasedCollapse S)] [T2Space (BasedCollapse T)] [T2Space (BasedCollapse U)] :
    ∃ f : C(BasedCollapse S × BasedCollapse T × BasedCollapse U, BasedCollapse (threeFaces S T U)),
      ∀ a b c, f (Quot.mk _ a, Quot.mk _ b, Quot.mk _ c) =
        rawTripleCollapse S T U (a, b, c) := by
  let Q : (Unit ⊕ A) × (Unit ⊕ B) × (Unit ⊕ D) →
      BasedCollapse S × BasedCollapse T × BasedCollapse U :=
    Prod.map (Quot.mk (basedCollapseRel S))
      (Prod.map (Quot.mk (basedCollapseRel T)) (Quot.mk (basedCollapseRel U)))
  have hsurj : Function.Surjective Q :=
    Quot.mk_surjective.prodMap (Quot.mk_surjective.prodMap Quot.mk_surjective)
  have hQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous hsurj
    (continuous_quot_mk.prodMap (continuous_quot_mk.prodMap continuous_quot_mk))
  let f := rawTripleCollapse S T U ∘ Function.invFun Q
  have hf (x : (Unit ⊕ A) × (Unit ⊕ B) × (Unit ⊕ D)) : f (Q x) = rawTripleCollapse S T U x := by
    let y := Function.invFun Q (Q x)
    have h := Function.rightInverse_invFun (f := Q) hsurj (Q x)
    change Q y = Q x at h
    exact rawTripleCollapse_fibers S T U y.1 x.1 y.2.1 x.2.1 y.2.2 x.2.2
      (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd) h)
  refine ⟨⟨f, hQ.continuous_iff.mpr ((continuous_rawTripleCollapse S T U).congr
    (fun x => (hf x).symm))⟩, fun a b c => hf (a, b, c)⟩

open scoped unitInterval
open private finiteThom_t2 from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

private theorem smashClass_point_left (X Y : BasedSpace.{0}) (y : Y) :
    smashClass X.point y = (smash X Y).point :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

private theorem smashClass_point_right (X Y : BasedSpace.{0}) (x : X) :
    smashClass x Y.point = (smash X Y).point :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

private def blockOnProduct {W : StableModel} {r : Restrictions W} (e : ExteriorProducts)
    (β : BlockStages W r) (n m N L : ℕ) :
    C(T n N × T m L, T (n + m) (N + L)) :=
  (β.β n m N L).hom.comp ⟨fun p => smashClass p.1 p.2, continuous_stagePair e n m N L⟩

private theorem blockOnProduct_left {W : StableModel} {r : Restrictions W} (e : ExteriorProducts)
    (β : BlockStages W r) (n m N L : ℕ) (y : T m L) :
    blockOnProduct e β n m N L ((T n N).point, y) = (T (n + m) (N + L)).point :=
  (congrArg (β.β n m N L) (smashClass_point_left _ _ y)).trans (β.β n m N L).point_eq

private theorem blockOnProduct_right {W : StableModel} {r : Restrictions W} (e : ExteriorProducts)
    (β : BlockStages W r) (n m N L : ℕ) (x : T n N) :
    blockOnProduct e β n m N L (x, (T m L).point) = (T (n + m) (N + L)).point :=
  (congrArg (β.β n m N L) (smashClass_point_right _ _ x)).trans (β.β n m N L).point_eq

private def blockOnProductLeftAssoc {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (β : BlockStages W r) (n m k N M K : ℕ) :
    C(T n N × T m M × T k K, T ((n + m) + k) ((N + M) + K)) :=
  (blockOnProduct e β (n + m) k (N + M) K).comp
    (((blockOnProduct e β n m N M).comp
      ⟨fun p => (p.1, p.2.1), continuous_fst.prodMk (continuous_fst.comp continuous_snd)⟩).prodMk
      ⟨fun p => p.2.2, continuous_snd.comp continuous_snd⟩)

private def blockOnProductRightAssoc {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (β : BlockStages W r) (n m k N M K : ℕ) :
    C(T n N × T m M × T k K, T ((n + m) + k) (N + (M + K))) :=
  (thomIndexMap (Nat.add_assoc n m k).symm rfl).hom.comp
    ((blockOnProduct e β n (m + k) N (M + K)).comp
      ((ContinuousMap.fst).prodMk ((blockOnProduct e β m k M K).comp (ContinuousMap.snd))))

set_option maxHeartbeats 1100000 in
/-- Both composites of the ordered block maps agree up to homotopy after
inclusion in the rankwise universal stage, with the ranks relabelled by associativity. -/
private theorem blockOnProduct_assoc_homotopic {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (β : BlockStages W r) (n m k N M K : ℕ) :
    ((r.finite ((n + m) + k) ((N + M) + K)).hom.comp
        (blockOnProductLeftAssoc e β n m k N M K)).Homotopic
      ((r.finite ((n + m) + k) (N + (M + K))).hom.comp
        (blockOnProductRightAssoc e β n m k N M K)) := by
  let : CompactSpace (Disk n (Fin N)) := compactDisk n
  let : CompactSpace (Disk m (Fin M)) := compactDisk m
  let : CompactSpace (Disk k (Fin K)) := compactDisk k
  let : T2Space (FiniteThom n (Fin N)) := finiteThom_t2 n N
  let : T2Space (FiniteThom m (Fin M)) := finiteThom_t2 m M
  let : T2Space (FiniteThom k (Fin K)) := finiteThom_t2 k K
  obtain ⟨f, hf⟩ := tripleCollapse_exists (@onSphere n (Fin N) _)
    (@onSphere m (Fin M) _) (@onSphere k (Fin K) _)
  obtain ⟨B, H, hpoint, h₀, h₁⟩ := MO.blockAssociativity n m k N M K
  let G : C(unitInterval × (T n N × T m M × T k K), thomStage ((n + m) + k)) :=
    (r.finite ((n + m) + k) B).hom.comp
      (H.comp ((ContinuousMap.fst).prodMk (f.comp (ContinuousMap.snd))))
  refine ⟨⟨G, ?_, ?_⟩⟩
  · rintro ⟨x, y, z⟩
    induction x using Quot.inductionOn with | _ a =>
    induction y using Quot.inductionOn with | _ b =>
    induction z using Quot.inductionOn with | _ c =>
    change r.finite _ B (H (0, f (Quot.mk _ a, Quot.mk _ b, Quot.mk _ c))) =
      r.finite _ _ (blockOnProduct e β (n + m) k (N + M) K
        (blockOnProduct e β n m N M (Quot.mk _ a, Quot.mk _ b), Quot.mk _ c))
    erw [hf, r.finite_eq, r.finite_eq]
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> rcases c with ⟨⟩ | c
    all_goals first
    | change finiteToUniversalThom _ B (H (0, basepoint _)) = _
      rw [hpoint]
      first
      | erw [blockOnProduct_right]
        rfl
      | erw [blockOnProduct_left, blockOnProduct_left]
        rfl
      | erw [blockOnProduct_right, blockOnProduct_left]
        rfl
    | change finiteToUniversalThom _ B (H (0, diskClass _ (a, b, c))) = _
      erw [h₀ (a, b, c)]
      apply congrArg (finiteToUniversalThom _ _)
      change diskClass onSphere (productDisk (productDisk a b) c) =
        β.β (n + m) k (N + M) K (smashClass
          (β.β n m N M (smashClass (diskClass onSphere a) (diskClass onSphere b)))
          (diskClass onSphere c))
      rw [blockMap_disk, blockMap_disk]
  · rintro ⟨x, y, z⟩
    induction x using Quot.inductionOn with | _ a =>
    induction y using Quot.inductionOn with | _ b =>
    induction z using Quot.inductionOn with | _ c =>
    change r.finite _ B (H (1, f (Quot.mk _ a, Quot.mk _ b, Quot.mk _ c))) =
      r.finite _ _ ((thomIndexMap (Nat.add_assoc n m k).symm rfl)
        (blockOnProduct e β n (m + k) N (M + K)
          (Quot.mk _ a, blockOnProduct e β m k M K (Quot.mk _ b, Quot.mk _ c))))
    erw [hf, r.finite_eq, r.finite_eq]
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> rcases c with ⟨⟩ | c
    all_goals first
    | change finiteToUniversalThom _ B (H (1, basepoint _)) = _
      rw [hpoint]
      first
      | erw [blockOnProduct_left, (thomIndexMap _ _).point_eq]
        rfl
      | erw [blockOnProduct_left, blockOnProduct_right, (thomIndexMap _ _).point_eq]
        rfl
      | erw [blockOnProduct_right, blockOnProduct_right, (thomIndexMap _ _).point_eq]
        rfl
    | change finiteToUniversalThom _ B (H (1, diskClass _ (a, b, c))) = _
      erw [h₁ (a, b, c)]
      apply congrArg (finiteToUniversalThom _ _)
      change diskClass onSphere (orderedDisk _ _ (productDisk a (productDisk b c))) =
        (thomIndexMap (Nat.add_assoc n m k).symm rfl)
          (β.β n (m + k) N (M + K) (smashClass (diskClass onSphere a)
            (β.β m k M K (smashClass (diskClass onSphere b) (diskClass onSphere c)))))
      rw [blockMap_disk, blockMap_disk, thomIndexMap_disk]
      rfl

/-- The outer degree splitting groups the ordinary triple cross product with
the second and third factors parenthesized together. -/
private abbrev TripleCohomologySum (X Y Z : TopCat.{0}) (d : ℕ) :=
  ⨁ i : Diagonal d, HC F₂ X i.val.1 ⊗[F₂]
    FieldProducts.Specs.CohomologySum F₂ Y Z i.val.2

private theorem ordinaryTripleProduct_injective (X Y Z : TopCat.{0})
    (hf : FieldProducts.Specs.FiniteFactor F₂ X (productSpace Y Z))
    (hg : FieldProducts.Specs.FiniteFactor F₂ Y Z) (d : ℕ) :
    ∃ E : TripleCohomologySum X Y Z d →ₗ[F₂] HC F₂ (productSpace X (productSpace Y Z)) d,
      Function.Injective E ∧
        ∀ (i : Diagonal d) (j : Diagonal i.val.2)
          (a : HC F₂ X i.val.1) (b : HC F₂ Y j.val.1) (c : HC F₂ Z j.val.2),
          E (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ j (b ⊗ₜ[F₂] c))) =
            i.property ▸ cohomologyCross F₂ X (productSpace Y Z) i.val.1 i.val.2 a
              (j.property ▸ cohomologyCross F₂ Y Z j.val.1 j.val.2 b c) := by
  classical
  obtain ⟨outer, ho⟩ := FieldProducts.productKunneth F₂ X (productSpace Y Z) hf d
  choose inner hi using FieldProducts.productKunneth F₂ Y Z hg
  let f (i : Diagonal d) :=
    TensorProduct.congr (LinearEquiv.refl F₂ (HC F₂ X i.val.1)) (inner i.val.2)
  let F : TripleCohomologySum X Y Z d →ₗ[F₂]
      FieldProducts.Specs.CohomologySum F₂ X (productSpace Y Z) d :=
    DirectSum.lmap fun i => (f i).toLinearMap
  have hF : Function.Injective F := by
    intro x y hxy
    ext i
    exact (f i).injective (congrArg (fun z : FieldProducts.Specs.CohomologySum F₂ X (productSpace Y Z) d =>
      z i) hxy)
  refine ⟨outer.toLinearMap ∘ₗ F, outer.injective.comp hF, ?_⟩
  intro i j a b c
  simp only [LinearMap.comp_apply, F, DirectSum.lmap_lof, f, LinearEquiv.coe_toLinearMap,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, ho, hi]

open P202.Homology.CellularDegrees.PositiveComparison (reducedToOrdinary_homology_isIso)

private theorem ordinaryToReduced_bijective (X : TopCat.{0}) (k : ℕ) (hk : 0 < k) :
    Function.Bijective (ordinaryToReduced X (k : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let C := (reducedFunctor F₂ F₂).obj X
  let D := (ordinaryFunctor F₂ F₂).obj X
  let f : C ⟶ D := reducedToOrdinary F₂ F₂ X
  let j : ℤ := ((k + 1 : ℕ) : ℤ)
  have : IsIso (homologyMap f j) := reducedToOrdinary_homology_isIso F₂ F₂ X k
  let E₁ := LinearEquiv.ofBijective (evaluation F₂ F₂ D j)
    (P202.UniversalCoefficients.evaluation_bijective F₂ D j)
  let E₂ := LinearEquiv.ofBijective (evaluation F₂ F₂ C j)
    (P202.UniversalCoefficients.evaluation_bijective F₂ C j)
  let e := E₁.trans ((asIso (homologyMap f j)).toLinearEquiv.dualMap.trans E₂.symm)
  have he (x : HC F₂ X j) : ordinaryToReduced X j x = e x := by
    apply E₂.injective
    ext z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      f (LinearMap.id (R := F₂) (M := F₂)) j x z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    change E₂ (ordinaryToReduced X j x) z = _ at h
    rw [h]
    change _ = E₂ (E₂.symm _) z
    rw [E₂.apply_symm_apply]
    rfl
  exact ⟨fun x y h => e.injective ((he x).symm.trans (h.trans (he y))),
    fun y => ⟨e.symm y, (he _).trans (e.apply_symm_apply y)⟩⟩

private def ordinaryLift (X : TopCat.{0}) (k : ℕ) (hk : 0 < k) :
    reducedHC F₂ X k ≃ₗ[F₂] HC F₂ X k :=
  (LinearEquiv.ofBijective (ordinaryToReduced X (k : ℤ)).hom
    (ordinaryToReduced_bijective X k hk)).symm

private theorem ordinaryLift_pointReduction (X : BasedSpace.{0}) (k : ℕ) (hk : 0 < k)
    (a : HCR F₂ (MOClasses.Specs.pointPair X) k) :
    ordinaryLift X.space k hk (MOClasses.Specs.pointPairToReduced X k a) =
      FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair X) k a := by
  apply (ordinaryLift X.space k hk).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (congrArg (fun m => m a)
    (ordinaryToReduced_forget (MOClasses.Specs.pointPair X) k)).symm

private theorem ordinaryLift_cross (e : ExteriorProducts) (n m N L p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (a : Reduced (T n N) p) (b : Reduced (T m L) q) :
    hPullback F₂ (smashQuotient e n m N L) (p + q)
      (ordinaryLift (StagePair n m N L).space (p + q) (by omega)
        (e.cross n m N L p q a b)) =
      cohomologyCross F₂ (T n N).space (T m L).space p q
        (ordinaryLift (T n N).space p hp a) (ordinaryLift (T m L).space q hq b) := by
  obtain ⟨A, rfl⟩ := (pointPairReduction (T n N) p).surjective a
  obtain ⟨B, rfl⟩ := (pointPairReduction (T m L) q).surjective b
  rw [pointPairReduction_apply (T n N) p A, pointPairReduction_apply (T m L) q B,
    ordinaryLift_pointReduction, ordinaryLift_pointReduction]
  let k := p + q
  let f := smashQuotient e n m N L
  let X := (wedgePair (T n N) (T m L)).space
  let Y := (StagePair n m N L).space
  let z := e.cross n m N L p q (MOClasses.Specs.pointPairToReduced _ _ A)
    (MOClasses.Specs.pointPairToReduced _ _ B)
  let w := ordinaryLift Y k (by omega) z
  change hPullback F₂ f k w = _
  apply (ordinaryToReduced_bijective X k (by omega)).injective
  have h := congrArg (fun g => g w) (ordinaryToReduced_natural f (k : ℤ))
  change ordinaryToReduced X k (hPullback F₂ f k w) =
    (reducedCohomologyFunctor F₂ k).map f.op (ordinaryToReduced Y k w) at h
  have hw : ordinaryToReduced Y k w = z := (ordinaryLift Y k (by omega)).symm_apply_apply z
  rw [hw] at h
  exact h.trans (exterior_pullback_product e n m N L p q A B)

private theorem ordinaryLift_natural {X Y : TopCat.{0}} (f : X ⟶ Y)
    (k : ℕ) (hk : 0 < k) (y : reducedHC F₂ Y k) :
    hPullback F₂ f k (ordinaryLift Y k hk y) =
      ordinaryLift X k hk ((reducedCohomologyFunctor F₂ k).map f.op y) := by
  apply (ordinaryLift X k hk).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have h := congrArg (fun g => g (ordinaryLift Y k hk y)) (ordinaryToReduced_natural f (k : ℤ))
  change (ordinaryLift X k hk).symm (hPullback F₂ f k (ordinaryLift Y k hk y)) =
    (reducedCohomologyFunctor F₂ k).map f.op ((ordinaryLift Y k hk).symm (ordinaryLift Y k hk y))
    at h
  simpa only [LinearEquiv.symm_apply_apply] using h

private def tripleIncl (W : StableModel) (d : ℕ) :
    TripleDegree W d →ₗ[F₂] Total W ⊗[F₂] (Total W ⊗[F₂] Total W) :=
  DirectSum.toModule F₂ _ _ fun i => TensorProduct.map (incl W i.val.1) (inclTensor W i.val.2)

private def iterateRight (W : StableModel) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (d : ℕ) : TensorDegree W d →ₗ[F₂] TripleDegree W d :=
  DirectSum.lmap fun i : Diagonal d => (Δ i.val.2).lTensor (Grade W i.val.1)

private theorem iterateRight_incl (W : StableModel) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (d : ℕ) (z : TensorDegree W d) :
    tripleIncl W d (iterateRight W Δ d z) =
      (gradedComul W Δ).lTensor (Total W) (inclTensor W d z) := by
  suffices h : tripleIncl W d ∘ₗ iterateRight W Δ d =
      (gradedComul W Δ).lTensor (Total W) ∘ₗ inclTensor W d from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, iterateRight, DirectSum.lmap_lof, LinearMap.lTensor_tmul,
    tripleIncl, inclTensor, DirectSum.toModule_lof, TensorProduct.map_tmul, gradedComul_incl]

private abbrev tripleOuterIndex {d : ℕ} (i : Diagonal d) (j : Diagonal i.val.1) : Diagonal d :=
  ⟨(j.val.1, j.val.2 + i.val.2), by have hi := i.property; have hj := j.property; omega⟩

private abbrev tripleInnerIndex {d : ℕ} (i : Diagonal d) (j : Diagonal i.val.1) :
    Diagonal (tripleOuterIndex i j).val.2 :=
  ⟨(j.val.2, i.val.2), rfl⟩

private def associateTripleGrades (W : StableModel) {d : ℕ} (i : Diagonal d) :
    (TensorDegree W i.val.1 ⊗[F₂] Grade W i.val.2) →ₗ[F₂] TripleDegree W d :=
  (DirectSum.toModule F₂ _ _ fun j : Diagonal i.val.1 =>
    DirectSum.lof F₂ _ _ (tripleOuterIndex i j) ∘ₗ
      TensorProduct.map LinearMap.id (DirectSum.lof F₂ _ _ (tripleInnerIndex i j)) ∘ₗ
        (TensorProduct.assoc F₂ (Grade W j.val.1) (Grade W j.val.2) (Grade W i.val.2)).toLinearMap) ∘ₗ
  (TensorProduct.directSumLeft F₂ F₂
    (fun j : Diagonal i.val.1 => Grade W j.val.1 ⊗[F₂] Grade W j.val.2) (Grade W i.val.2)).toLinearMap

private theorem associateTripleGrades_incl (W : StableModel) {d : ℕ} (i : Diagonal d)
    (a : TensorDegree W i.val.1) (b : Grade W i.val.2) :
    tripleIncl W d (associateTripleGrades W i (a ⊗ₜ[F₂] b)) =
      TensorProduct.assoc F₂ (Total W) (Total W) (Total W)
        (inclTensor W i.val.1 a ⊗ₜ[F₂] incl W i.val.2 b) := by
  let F := tripleIncl W d ∘ₗ associateTripleGrades W i ∘ₗ
    (TensorProduct.mk F₂ (TensorDegree W i.val.1) (Grade W i.val.2)).flip b
  let G := (TensorProduct.assoc F₂ (Total W) (Total W) (Total W)).toLinearMap ∘ₗ
    (TensorProduct.mk F₂ (Total W ⊗[F₂] Total W) (Total W)).flip (incl W i.val.2 b) ∘ₗ
      inclTensor W i.val.1
  change F a = G a
  suffices h : F = G from LinearMap.congr_fun h a
  apply DirectSum.linearMap_ext
  intro j
  apply TensorProduct.ext'
  intro u v
  simp only [F, G, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    associateTripleGrades, LinearEquiv.coe_coe, TensorProduct.directSumLeft_tmul_lof,
    DirectSum.toModule_lof, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq, tripleIncl, inclTensor]

private def iterateLeft (W : StableModel) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (d : ℕ) : TensorDegree W d →ₗ[F₂] TripleDegree W d :=
  DirectSum.toModule F₂ _ _ fun i => associateTripleGrades W i ∘ₗ (Δ i.val.1).rTensor (Grade W i.val.2)

private theorem iterateLeft_incl (W : StableModel) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (d : ℕ) (z : TensorDegree W d) :
    tripleIncl W d (iterateLeft W Δ d z) =
      TensorProduct.assoc F₂ (Total W) (Total W) (Total W)
        ((gradedComul W Δ).rTensor (Total W) (inclTensor W d z)) := by
  suffices h : tripleIncl W d ∘ₗ iterateLeft W Δ d =
      (TensorProduct.assoc F₂ (Total W) (Total W) (Total W)).toLinearMap ∘ₗ
        (gradedComul W Δ).rTensor (Total W) ∘ₗ inclTensor W d from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, iterateLeft, inclTensor, DirectSum.toModule_lof,
    LinearMap.rTensor_tmul, TensorProduct.map_tmul, gradedComul_incl, LinearEquiv.coe_coe]
  exact associateTripleGrades_incl W i (Δ i.val.1 a) b

private theorem directSum_injective_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : ι → Type*) (B : κ → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module F₂ (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module F₂ (B j)]
    (g : ι ↪ κ) (f : ∀ i, A i →ₗ[F₂] B (g i)) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (DirectSum.toModule F₂ ι (⨁ j, B j)
      (fun i => DirectSum.lof F₂ κ B (g i) ∘ₗ f i)) := by
  let F := DirectSum.toModule F₂ ι (⨁ j, B j)
    (fun i => DirectSum.lof F₂ κ B (g i) ∘ₗ f i)
  have h (i : ι) : DirectSum.component F₂ κ B (g i) ∘ₗ F =
      f i ∘ₗ DirectSum.component F₂ ι A i := by
    apply DirectSum.linearMap_ext
    intro l
    apply LinearMap.ext
    intro x
    by_cases hl : l = i
    · subst l
      simp only [LinearMap.comp_apply, F, DirectSum.toModule_lof, DirectSum.component.lof_self]
    · have hg : g l ≠ g i := fun h => hl (g.injective h)
      simp only [LinearMap.comp_apply, F, DirectSum.toModule_lof, DirectSum.component.of,
        dite_eq_right hl, dite_eq_right hg, map_zero]
  intro x y hxy
  apply DirectSum.ext_component (R := F₂)
  intro i
  apply hf i
  exact (LinearMap.congr_fun (h i) x).symm.trans
    ((congrArg (DirectSum.component F₂ κ B (g i)) hxy).trans (LinearMap.congr_fun (h i) y))

private abbrev shiftDegrees (d n m : ℕ) : Diagonal d ↪ Diagonal (n + m + d) where
  toFun i := ⟨(n + i.val.1, m + i.val.2), by have := i.property; omega⟩
  inj' := by
    intro i j h
    have h₁ := congrArg (fun k : Diagonal (n + m + d) => k.val.1) h
    have h₂ := congrArg (fun k : Diagonal (n + m + d) => k.val.2) h
    apply Subtype.ext
    apply Prod.ext <;> simp only at * <;> omega

private def stageOrdinaryRestriction {W : StableModel} (r : Restrictions W)
    (n N p : ℕ) (hn : 0 < n) : Grade W p →ₗ[F₂] HC F₂ (T n N).space (n + p : ℕ) :=
  (ordinaryLift (T n N).space (n + p) (by omega)).toLinearMap ∘ₗ
    degreeCast (T n N) (Nat.cast_add n p).symm ∘ₗ r.r n N p

private theorem stageOrdinaryRestriction_injective {W : StableModel} (r : Restrictions W)
    (n N p : ℕ) (hn : 0 < n) (h : Function.Injective (r.r n N p)) :
    Function.Injective (stageOrdinaryRestriction r n N p hn) := by
  have hc (X : BasedSpace.{0}) {i j : ℤ} (hij : i = j) :
      Function.Injective (degreeCast X hij) := by
    subst j
    exact Function.injective_id
  intro x y he
  apply h
  apply hc (T n N) (Nat.cast_add n p).symm
  exact (ordinaryLift (T n N).space (n + p) (by omega)).injective he

private def stagePairOrdinaryGrades {W : StableModel} (r : Restrictions W)
    (d n N : ℕ) (hn : 0 < n) : TensorDegree W d →ₗ[F₂]
      FieldProducts.Specs.CohomologySum F₂ (T n N).space (T n N).space (n + n + d) :=
  DirectSum.toModule F₂ _ _ fun i : Diagonal d =>
    DirectSum.lof F₂ _ _ (shiftDegrees d n n i) ∘ₗ
      TensorProduct.map (stageOrdinaryRestriction r n N i.val.1 hn)
        (stageOrdinaryRestriction r n N i.val.2 hn)

private theorem stagePairOrdinaryGrades_injective {W : StableModel} (r : Restrictions W)
    (d n N : ℕ) (hn : 0 < n) (h : ∀ p ≤ d, Function.Injective (r.r n N p)) :
    Function.Injective (stagePairOrdinaryGrades r d n N hn) := by
  apply directSum_injective_reindex _ _ (shiftDegrees d n n)
  intro i
  have hi := i.property
  exact TensorProduct.map_injective_of_flat_flat _ _
    (stageOrdinaryRestriction_injective r n N _ hn (h _ (by omega)))
    (stageOrdinaryRestriction_injective r n N _ hn (h _ (by omega)))

private def stageTripleOrdinaryGrades {W : StableModel} (r : Restrictions W)
    (d n N : ℕ) (hn : 0 < n) : TripleDegree W d →ₗ[F₂]
      TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) :=
  DirectSum.toModule F₂ _ _ fun i : Diagonal d =>
    DirectSum.lof F₂ _ _ (shiftDegrees d n (n + n) i) ∘ₗ
      TensorProduct.map (stageOrdinaryRestriction r n N i.val.1 hn)
        (stagePairOrdinaryGrades r i.val.2 n N hn)

private theorem stageTripleOrdinaryGrades_injective {W : StableModel} (r : Restrictions W)
    (d n N : ℕ) (hn : 0 < n) (h : ∀ p ≤ d, Function.Injective (r.r n N p)) :
    Function.Injective (stageTripleOrdinaryGrades r d n N hn) := by
  apply directSum_injective_reindex _ _ (shiftDegrees d n (n + n))
  intro i
  have hi := i.property
  exact TensorProduct.map_injective_of_flat_flat _ _
    (stageOrdinaryRestriction_injective r n N _ hn (h _ (by omega)))
    (stagePairOrdinaryGrades_injective r i.val.2 n N hn (fun p hp => h p (by omega)))

private theorem finiteStageHomology (hCW : JointGeometry.MOCoalgebra.Specs.FiniteStages.Expected.finiteBasedCW) (n N p : ℕ) :
    FiniteDimensional F₂ (Homology.Specs.H F₂ (T n N).space (p : ℤ)) := by
  obtain ⟨C, hC, hfinite⟩ := hCW n N
  rw [← hC]
  let := SpaceCofibers.cwStructure C
  have : Finite (P202.Cellular.Cell C.toBasedSpace p) := hfinite p
  exact P202.Homology.EulerPoincare.singularFinite C.toBasedSpace F₂

private theorem stableTripleDetection {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (hCW : JointGeometry.MOCoalgebra.Specs.FiniteStages.Expected.finiteBasedCW) (hr : InStableRange r e) (d : ℕ) :
    ∃ (n N : ℕ) (hn : 0 < n)
      (E : TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) →ₗ[F₂]
        HC F₂ (productSpace (T n N).space (productSpace (T n N).space (T n N).space))
          (n + (n + n) + d : ℕ)),
      Function.Injective (E ∘ₗ stageTripleOrdinaryGrades r d n N hn) ∧
        ∀ (i : Diagonal (n + (n + n) + d)) (j : Diagonal i.val.2)
          (a : HC F₂ (T n N).space i.val.1) (b : HC F₂ (T n N).space j.val.1)
          (c : HC F₂ (T n N).space j.val.2),
          E (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ j (b ⊗ₜ[F₂] c))) =
            i.property ▸ cohomologyCross F₂ (T n N).space (productSpace (T n N).space (T n N).space)
              i.val.1 i.val.2 a
              (j.property ▸ cohomologyCross F₂ (T n N).space (T n N).space j.val.1 j.val.2 b c) := by
  obtain ⟨n, N, hn, h⟩ := commonStableStage hr d
  obtain ⟨E, hE, hprod⟩ := ordinaryTripleProduct_injective (T n N).space (T n N).space
    (T n N).space (Or.inl (finiteStageHomology hCW n N)) (Or.inl (finiteStageHomology hCW n N))
    (n + (n + n) + d)
  refine ⟨n, N, hn, E, ?_, hprod⟩
  exact hE.comp (stageTripleOrdinaryGrades_injective r d n N hn
    (fun p hp => restriction_injective_of_comparison r e p n n N N (h p hp).injective))

open P202Specs.AlexanderWhitney (productMap)

private theorem ordinaryCross_natural {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) (a : HC F₂ X' p) (b : HC F₂ Y' q) :
    hPullback F₂ (productMap f g) (p + q) (cohomologyCross F₂ X' Y' p q a b) =
      cohomologyCross F₂ X Y p q (hPullback F₂ f p a) (hPullback F₂ g q b) := by
  let F := productMap f g
  change hPullback F₂ F (p + q) (hCup F₂ _ p q _ _) = hCup F₂ _ p q _ _
  refine (represented_product_natural F₂ (hCup F₂) (hCup_represents F₂) F p q _ _).trans ?_
  rw [← pullback_comp_apply, ← pullback_comp_apply, ← pullback_comp_apply, ← pullback_comp_apply]
  have hf : F ≫ firstProjection X' Y' = firstProjection X Y ≫ f := by
    apply TopCat.hom_ext
    ext z
    rfl
  have hg : F ≫ secondProjection X' Y' = secondProjection X Y ≫ g := by
    apply TopCat.hom_ext
    ext z
    rfl
  rw [hf, hg]

private def productReassociate (X Y Z : TopCat.{0}) :
    productSpace X (productSpace Y Z) ⟶ productSpace (productSpace X Y) Z :=
  TopCat.ofHom ⟨(Homeomorph.prodAssoc X Y Z).symm, (Homeomorph.prodAssoc X Y Z).symm.continuous⟩

private theorem ordinaryCross_associative (X Y Z : TopCat.{0}) (p q s : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) (c : HC F₂ Z s) :
    HEq (hPullback F₂ (productReassociate X Y Z) ((p + q) + s)
      (cohomologyCross F₂ (productSpace X Y) Z (p + q) s (cohomologyCross F₂ X Y p q a b) c))
        (cohomologyCross F₂ X (productSpace Y Z) p (q + s) a (cohomologyCross F₂ Y Z q s b c)) := by
  let P := productSpace X (productSpace Y Z)
  let F := productReassociate X Y Z
  let f := F ≫ firstProjection (productSpace X Y) Z
  let g := F ≫ secondProjection (productSpace X Y) Z
  let x := firstProjection X (productSpace Y Z)
  let yz := secondProjection X (productSpace Y Z)
  let y := yz ≫ firstProjection Y Z
  let z := yz ≫ secondProjection Y Z
  have fx : f ≫ firstProjection X Y = x := by apply TopCat.hom_ext; ext u; rfl
  have fy : f ≫ secondProjection X Y = y := by apply TopCat.hom_ext; ext u; rfl
  have gz : g = z := by apply TopCat.hom_ext; ext u; rfl
  let A := hPullback F₂ x p a
  let B := hPullback F₂ y q b
  let C := hPullback F₂ z s c
  have hl : hPullback F₂ F (p + q + s)
        (cohomologyCross F₂ (productSpace X Y) Z (p + q) s (cohomologyCross F₂ X Y p q a b) c) =
      hCup F₂ P (p + q) s (hCup F₂ P p q A B) C := by
    change hPullback F₂ F (p + q + s) (hCup F₂ _ _ _ _ _) = _
    rw [represented_product_natural F₂ (hCup F₂) (hCup_represents F₂),
      ← pullback_comp_apply, ← pullback_comp_apply]
    change hCup F₂ P (p + q) s (hPullback F₂ f (p + q) (hCup F₂ _ p q _ _))
      (hPullback F₂ g s c) = _
    rw [represented_product_natural F₂ (hCup F₂) (hCup_represents F₂),
      ← pullback_comp_apply, ← pullback_comp_apply, fx, fy, gz]
  have hr : cohomologyCross F₂ X (productSpace Y Z) p (q + s) a (cohomologyCross F₂ Y Z q s b c) =
      hCup F₂ P p (q + s) A (hCup F₂ P q s B C) := by
    change hCup F₂ P p (q + s) A (hPullback F₂ yz (q + s) (hCup F₂ _ q s _ _)) = _
    rw [represented_product_natural F₂ (hCup F₂) (hCup_represents F₂),
      ← pullback_comp_apply, ← pullback_comp_apply]
  rw [hl, hr]
  have h := (represented_product_laws F₂ P (hCup F₂ P) (hOne F₂ P)
    (hCup_represents F₂ P) (P202.CupProduct.representedCup F₂ P).unit_represents).2.2 p q s A B C
  exact (Sigma.mk.inj_iff.mp h).2

private def stagePairEvaluation {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (d n m N L : ℕ) (hnm : 0 < n + m) :
    TensorDegree W d →ₗ[F₂] HC F₂ (productSpace (T n N).space (T m L).space) (n + m + d : ℕ) :=
  hPullback F₂ (smashQuotient e n m N L) (n + m + d) ∘ₗ
    (ordinaryLift (StagePair n m N L).space (n + m + d) (by omega)).toLinearMap ∘ₗ
      comparison r e d n m N L

private theorem ordinaryLift_cast_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    {k l : ℕ} (h : k = l) (hk : 0 < k) (hl : 0 < l) (a : reducedHC F₂ Y k) :
    HEq (hPullback F₂ f l (ordinaryLift Y l hl
      ((eqToHom (congrArg (reducedHC F₂ Y) (congrArg Nat.cast h : (k : ℤ) = l))) a)))
      (hPullback F₂ f k (ordinaryLift Y k hk a)) := by
  subst l
  rfl

private theorem stagePairEvaluation_lof {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (d n m N L : ℕ) (hn : 0 < n) (hm : 0 < m) (i : Diagonal d)
    (a : Grade W i.val.1) (b : Grade W i.val.2) :
    HEq (stagePairEvaluation r e d n m N L (by omega)
      (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)))
      (cohomologyCross F₂ (T n N).space (T m L).space (n + i.val.1) (m + i.val.2)
        (stageOrdinaryRestriction r n N i.val.1 hn a)
        (stageOrdinaryRestriction r m L i.val.2 hm b)) := by
  have h : (n + i.val.1) + (m + i.val.2) = n + m + d := by have := i.property; omega
  let a₀ := degreeCast (T n N) (Nat.cast_add n i.val.1).symm (r.r n N i.val.1 a)
  let b₀ := degreeCast (T m L) (Nat.cast_add m i.val.2).symm (r.r m L i.val.2 b)
  change HEq (hPullback F₂ (smashQuotient e n m N L) (n + m + d)
    (ordinaryLift (StagePair n m N L).space (n + m + d) (by omega)
      (comparison r e d n m N L (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b))))) _
  rw [comparison, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  refine (ordinaryLift_cast_pullback (smashQuotient e n m N L) h (by omega) (by omega)
    (e.cross n m N L (n + i.val.1) (m + i.val.2) a₀ b₀)).trans ?_
  exact heq_of_eq (ordinaryLift_cross e n m N L (n + i.val.1) (m + i.val.2)
    (by omega) (by omega) a₀ b₀)

private theorem stagePairEvaluation_block {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (d n m N L : ℕ) (h : 0 < n + m) (x : Grade W d) :
    stagePairEvaluation r e d n m N L h (Δ d x) =
      hPullback F₂ (TopCat.ofHom (blockOnProduct e β n m N L)) (n + m + d)
        (stageOrdinaryRestriction r (n + m) (N + L) d h x) := by
  let f := smashQuotient e n m N L
  let g : (StagePair n m N L).space ⟶ (T (n + m) (N + L)).space :=
    @TopCat.ofHom (StagePair n m N L).space (T (n + m) (N + L)).space _ _ (β.β n m N L).hom
  have hf : f ≫ g = TopCat.ofHom (blockOnProduct e β n m N L) := by
    apply TopCat.hom_ext
    ext p
    exact congrArg (β.β n m N L) (e.onPairs n m N L p)
  let a := degreeCast (T (n + m) (N + L)) (Nat.cast_add (n + m) d).symm
    (r.r (n + m) (N + L) d x)
  let k := n + m + d
  let Y := (T (n + m) (N + L)).space
  have hh := ordinaryLift_natural g k (by omega) a
  change hPullback F₂ g k (ordinaryLift Y k (by omega) a) =
    ordinaryLift (StagePair n m N L).space k (by omega) (blockPullback r β.β d n m N L x) at hh
  change hPullback F₂ f k
    (ordinaryLift (StagePair n m N L).space k (by omega)
      (comparison r e d n m N L (Δ d x))) = _
  rw [hΔ d x n m N L]
  refine (congrArg (hPullback F₂ f k) hh.symm).trans ?_
  exact (pullback_comp_apply f g k (ordinaryLift Y k (by omega) a)).symm.trans
    (congrArg (fun j => hPullback F₂ j k (ordinaryLift Y k (by omega) a)) hf)

private def ordinaryDegreeCast (X : TopCat.{0}) {p q : ℕ} (h : p = q) :
    HC F₂ X p →ₗ[F₂] HC F₂ X q :=
  (eqToHom (congrArg (HC F₂ X) (congrArg Nat.cast h : (p : ℤ) = q))).hom

private theorem ordinaryDegreeCast_eq (X : TopCat.{0}) {p q : ℕ} (h : p = q) (a : HC F₂ X p) :
    ordinaryDegreeCast X h a = h ▸ a := by
  subst q
  rfl

private theorem ordinaryDegreeCast_of_heq (X : TopCat.{0}) {p q : ℕ} (h : p = q)
    {a : HC F₂ X p} {b : HC F₂ X q} (hab : HEq a b) :
    ordinaryDegreeCast X h a = b := by
  subst q
  exact eq_of_heq hab

private theorem heq_ordinaryDegreeCast (X : TopCat.{0}) {p q : ℕ} (h : p = q)
    (a : HC F₂ X p) : HEq (ordinaryDegreeCast X h a) a := by
  subst q
  rfl

private theorem ordinaryDegreeCast_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    {p q : ℕ} (h : p = q) (a : HC F₂ Y p) :
    ordinaryDegreeCast X h (hPullback F₂ f p a) =
      hPullback F₂ f q (ordinaryDegreeCast Y h a) := by
  subst q
  rfl

private theorem stableTripleEvaluation_grouped {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (d n N : ℕ) (hn : 0 < n)
    (E : TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) →ₗ[F₂]
      HC F₂ (productSpace (T n N).space (productSpace (T n N).space (T n N).space))
        (n + (n + n) + d : ℕ))
    (hE : ∀ (i : Diagonal (n + (n + n) + d)) (j : Diagonal i.val.2)
        (a : HC F₂ (T n N).space i.val.1) (b : HC F₂ (T n N).space j.val.1)
        (c : HC F₂ (T n N).space j.val.2),
        E (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ j (b ⊗ₜ[F₂] c))) =
          i.property ▸ cohomologyCross F₂ (T n N).space (productSpace (T n N).space (T n N).space)
            i.val.1 i.val.2 a
            (j.property ▸ cohomologyCross F₂ (T n N).space (T n N).space j.val.1 j.val.2 b c))
    (i : Diagonal d) (a : Grade W i.val.1) (b : TensorDegree W i.val.2) :
    E (stageTripleOrdinaryGrades r d n N hn (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b))) =
      ordinaryDegreeCast _ (shiftDegrees d n (n + n) i).property
        (cohomologyCross F₂ (T n N).space (productSpace (T n N).space (T n N).space)
          (n + i.val.1) (n + n + i.val.2) (stageOrdinaryRestriction r n N i.val.1 hn a)
          (stagePairEvaluation r e i.val.2 n n N N (by omega) b)) := by
  let X := (T n N).space
  let P := productSpace X (productSpace X X)
  let s := stageOrdinaryRestriction r n N i.val.1 hn a
  let i' := shiftDegrees d n (n + n) i
  let F := E ∘ₗ DirectSum.lof F₂ _ _ i' ∘ₗ
    TensorProduct.mk F₂ (HC F₂ X i'.val.1)
      (FieldProducts.Specs.CohomologySum F₂ X X i'.val.2) s ∘ₗ stagePairOrdinaryGrades r i.val.2 n N hn
  let G := ordinaryDegreeCast P i'.property ∘ₗ
    hCup F₂ P i'.val.1 i'.val.2 (hPullback F₂ (firstProjection X (productSpace X X)) i'.val.1 s) ∘ₗ
    hPullback F₂ (secondProjection X (productSpace X X)) i'.val.2 ∘ₗ
    stagePairEvaluation r e i.val.2 n n N N (by omega)
  have h : F = G := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext'
    intro b₁ b₂
    let j' := shiftDegrees i.val.2 n n j
    change E (DirectSum.lof F₂ _ _ i'
      (s ⊗ₜ[F₂] stagePairOrdinaryGrades r i.val.2 n N hn (DirectSum.lof F₂ _ _ j (b₁ ⊗ₜ[F₂] b₂)))) =
      ordinaryDegreeCast P i'.property
        (cohomologyCross F₂ X (productSpace X X) i'.val.1 i'.val.2 s
          (stagePairEvaluation r e i.val.2 n n N N (by omega) (DirectSum.lof F₂ _ _ j (b₁ ⊗ₜ[F₂] b₂))))
    rw [stagePairOrdinaryGrades, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply]
    erw [hE i' j']
    have he := ordinaryDegreeCast_of_heq (productSpace X X) j'.property
      (stagePairEvaluation_lof r e i.val.2 n n N N hn hn j b₁ b₂).symm
    rw [← he]
    erw [ordinaryDegreeCast_eq, ordinaryDegreeCast_eq]
    rfl
  have hx := LinearMap.congr_fun h b
  rw [stageTripleOrdinaryGrades, DirectSum.toModule_lof]
  exact (congrArg (fun z => E (DirectSum.lof F₂ _ _ i' z))
    (TensorProduct.map_tmul (stageOrdinaryRestriction r n N i.val.1 hn)
      (stagePairOrdinaryGrades r i.val.2 n N hn) a b)).trans hx

private def IsTripleProductMap (X : TopCat.{0}) (d : ℕ)
    (E : TripleCohomologySum X X X d →ₗ[F₂] HC F₂ (productSpace X (productSpace X X)) d) : Prop :=
  ∀ (i : Diagonal d) (j : Diagonal i.val.2)
    (a : HC F₂ X i.val.1) (b : HC F₂ X j.val.1) (c : HC F₂ X j.val.2),
    E (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ j (b ⊗ₜ[F₂] c))) =
      i.property ▸ cohomologyCross F₂ X (productSpace X X) i.val.1 i.val.2 a
        (j.property ▸ cohomologyCross F₂ X X j.val.1 j.val.2 b c)

set_option maxHeartbeats 1400000 in
private theorem stableTripleEvaluation_right {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (d n N : ℕ) (hn : 0 < n)
    (E : TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) →ₗ[F₂]
      HC F₂ (productSpace (T n N).space (productSpace (T n N).space (T n N).space))
        (n + (n + n) + d : ℕ))
    (hE : IsTripleProductMap (T n N).space (n + (n + n) + d) E)
    (z : TensorDegree W d) :
    E (stageTripleOrdinaryGrades r d n N hn (iterateRight W Δ d z)) =
      hPullback F₂ (productMap (𝟙 (T n N).space) (TopCat.ofHom (blockOnProduct e β n n N N)))
        (n + (n + n) + d) (stagePairEvaluation r e d n (n + n) N (N + N) (by omega) z) := by
  let X := (T n N).space
  let p := n + (n + n) + d
  let P := productSpace X (productSpace X X)
  let bmap : productSpace X X ⟶ (T (n + n) (N + N)).space :=
    TopCat.ofHom (blockOnProduct e β n n N N)
  let f := productMap (𝟙 X) bmap
  let F := E ∘ₗ stageTripleOrdinaryGrades r d n N hn ∘ₗ iterateRight W Δ d
  let G := hPullback F₂ f p ∘ₗ stagePairEvaluation r e d n (n + n) N (N + N) (by omega)
  change F z = G z
  suffices h : F = G from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  let i' := shiftDegrees d n (n + n) i
  let a₀ := stageOrdinaryRestriction r n N i.val.1 hn a
  let b₀ := stageOrdinaryRestriction r (n + n) (N + N) i.val.2 (by omega) b
  let U := (T (n + n) (N + N)).space
  let c₀ := cohomologyCross F₂ X U i'.val.1 i'.val.2 a₀ b₀
  let l : TensorDegree W d := DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)
  have hm : iterateRight W Δ d l =
      DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] Δ i.val.2 b) := by
    simp only [iterateRight, l, DirectSum.lmap_lof, LinearMap.lTensor_tmul]
  change E (stageTripleOrdinaryGrades r d n N hn (iterateRight W Δ d l)) =
    hPullback F₂ f p (stagePairEvaluation r e d n (n + n) N (N + N) (by omega) l)
  rw [hm]
  have hgroup := stableTripleEvaluation_grouped r e d n N hn E hE i a (Δ i.val.2 b)
  have hnorm := stagePairEvaluation_block r e β Δ hΔ i.val.2 n n N N (by omega) b
  have hp : ordinaryDegreeCast (productSpace X U) i'.property c₀ =
      stagePairEvaluation r e d n (n + n) N (N + N) (by omega) l :=
    ordinaryDegreeCast_of_heq _ i'.property
      (stagePairEvaluation_lof r e d n (n + n) N (N + N) hn (by omega) i a b).symm
  have ha : hPullback F₂ (𝟙 X) i'.val.1 a₀ = a₀ :=
    congrArg (fun g => g a₀) ((cohomologyFunctor F₂ (i'.val.1 : ℤ)).map_id (op X))
  have hnat := ordinaryCross_natural (𝟙 X) bmap i'.val.1 i'.val.2 a₀ b₀
  rw [ha] at hnat
  exact hgroup.trans ((congrArg (fun y => ordinaryDegreeCast P i'.property
    (cohomologyCross F₂ X (productSpace X X) i'.val.1 i'.val.2 a₀ y)) hnorm).trans
    ((congrArg (ordinaryDegreeCast P i'.property) hnat.symm).trans
      ((ordinaryDegreeCast_pullback f i'.property c₀).trans (congrArg (hPullback F₂ f p) hp))))

private theorem ordinaryCross_heq_right (X Y : TopCat.{0}) (p : ℕ) {q s : ℕ}
    (hs : q = s) (a : HC F₂ X p) {b : HC F₂ Y q} {c : HC F₂ Y s} (h : HEq b c) :
    HEq (cohomologyCross F₂ X Y p q a b) (cohomologyCross F₂ X Y p s a c) := by
  subst s
  rw [eq_of_heq h]

private theorem ordinaryCross_heq_left (X Y : TopCat.{0}) (s : ℕ) {p q : ℕ}
    (hq : p = q) {a : HC F₂ X p} {b : HC F₂ X q} (h : HEq a b) (c : HC F₂ Y s) :
    HEq (cohomologyCross F₂ X Y p s a c) (cohomologyCross F₂ X Y q s b c) := by
  subst q
  rw [eq_of_heq h]

private theorem ordinaryPullback_heq {X Y : TopCat.{0}} (f : X ⟶ Y) {p q : ℕ}
    (hq : p = q) {a : HC F₂ Y p} {b : HC F₂ Y q} (h : HEq a b) :
    HEq (hPullback F₂ f p a) (hPullback F₂ f q b) := by
  subst q
  rw [eq_of_heq h]

set_option maxHeartbeats 1400000 in
private theorem stableTripleEvaluation_associate {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (d n N : ℕ) (hn : 0 < n)
    (E : TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) →ₗ[F₂]
      HC F₂ (productSpace (T n N).space (productSpace (T n N).space (T n N).space))
        (n + (n + n) + d : ℕ))
    (hE : IsTripleProductMap (T n N).space (n + (n + n) + d) E)
    (i : Diagonal d) (a : TensorDegree W i.val.1) (b : Grade W i.val.2) :
    E (stageTripleOrdinaryGrades r d n N hn (associateTripleGrades W i (a ⊗ₜ[F₂] b))) =
      ordinaryDegreeCast _ (by have := i.property; omega :
        (n + n + i.val.1) + (n + i.val.2) = n + (n + n) + d)
        (hPullback F₂ (productReassociate (T n N).space (T n N).space (T n N).space)
          ((n + n + i.val.1) + (n + i.val.2))
          (cohomologyCross F₂ (productSpace (T n N).space (T n N).space) (T n N).space
            (n + n + i.val.1) (n + i.val.2)
            (stagePairEvaluation r e i.val.1 n n N N (by omega) a)
            (stageOrdinaryRestriction r n N i.val.2 hn b))) := by
  let X := (T n N).space
  let P := productSpace X (productSpace X X)
  let f := productReassociate X X X
  let q := (n + n + i.val.1) + (n + i.val.2)
  let b₀ := stageOrdinaryRestriction r n N i.val.2 hn b
  let F := E ∘ₗ stageTripleOrdinaryGrades r d n N hn ∘ₗ associateTripleGrades W i ∘ₗ
    (TensorProduct.mk F₂ (TensorDegree W i.val.1) (Grade W i.val.2)).flip b
  let G := ordinaryDegreeCast P (by have := i.property; omega : q = n + (n + n) + d) ∘ₗ
    hPullback F₂ f q ∘ₗ
    ((hCup F₂ (productSpace (productSpace X X) X) (n + n + i.val.1) (n + i.val.2)).flip
      (hPullback F₂ (secondProjection (productSpace X X) X) (n + i.val.2) b₀)) ∘ₗ
    hPullback F₂ (firstProjection (productSpace X X) X) (n + n + i.val.1) ∘ₗ
    stagePairEvaluation r e i.val.1 n n N N (by omega)
  change F a = G a
  suffices h : F = G from LinearMap.congr_fun h a
  apply DirectSum.linearMap_ext
  intro j
  apply TensorProduct.ext'
  intro u v
  let u₀ := stageOrdinaryRestriction r n N j.val.1 hn u
  let v₀ := stageOrdinaryRestriction r n N j.val.2 hn v
  let s₁ := n + j.val.1
  let s₂ := n + j.val.2
  let s₃ := n + i.val.2
  let j' := tripleOuterIndex i j
  let w : TensorDegree W j'.val.2 :=
    DirectSum.lof F₂ _ _ (tripleInnerIndex i j) (v ⊗ₜ[F₂] b)
  simp only [F, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    associateTripleGrades, LinearEquiv.coe_coe, TensorProduct.directSumLeft_tmul_lof,
    DirectSum.toModule_lof, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  change E (stageTripleOrdinaryGrades r d n N hn (DirectSum.lof F₂ _ _ j' (u ⊗ₜ[F₂] w))) = _
  rw [stableTripleEvaluation_grouped r e d n N hn E hE]
  have h₁ := stagePairEvaluation_lof r e i.val.1 n n N N hn hn j u v
  have h₂ := stagePairEvaluation_lof r e j'.val.2 n n N N hn hn (tripleInnerIndex i j) v b
  have hsum₁ : n + n + i.val.1 = s₁ + s₂ := by
    dsimp only [s₁, s₂]
    have := j.property
    omega
  have hsum₂ : n + n + j'.val.2 = s₂ + s₃ := by
    dsimp only [s₂, s₃, j', tripleOuterIndex]
    omega
  have hL := ordinaryCross_heq_right X (productSpace X X) s₁ hsum₂ u₀ h₂
  have hR := ordinaryCross_heq_left (productSpace X X) X s₃ hsum₁ h₁ b₀
  have hR' := ordinaryPullback_heq f (congrArg (· + s₃) hsum₁) hR
  have hAssoc := ordinaryCross_associative X X X s₁ s₂ s₃ u₀ v₀ b₀
  exact eq_of_heq ((heq_ordinaryDegreeCast P _ _).trans
    (hL.trans (hAssoc.symm.trans (hR'.symm.trans (heq_ordinaryDegreeCast P _ _).symm))))

set_option maxHeartbeats 1400000 in
private theorem stableTripleEvaluation_left {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (d n N : ℕ) (hn : 0 < n)
    (E : TripleCohomologySum (T n N).space (T n N).space (T n N).space (n + (n + n) + d) →ₗ[F₂]
      HC F₂ (productSpace (T n N).space (productSpace (T n N).space (T n N).space))
        (n + (n + n) + d : ℕ))
    (hE : IsTripleProductMap (T n N).space (n + (n + n) + d) E)
    (z : TensorDegree W d) :
    E (stageTripleOrdinaryGrades r d n N hn (iterateLeft W Δ d z)) =
      ordinaryDegreeCast _ (by omega : n + n + n + d = n + (n + n) + d)
        (hPullback F₂ (productReassociate (T n N).space (T n N).space (T n N).space ≫
          productMap (TopCat.ofHom (blockOnProduct e β n n N N)) (𝟙 (T n N).space))
          (n + n + n + d) (stagePairEvaluation r e d (n + n) n (N + N) N (by omega) z)) := by
  let X := (T n N).space
  let U := (T (n + n) (N + N)).space
  let p := n + n + n + d
  let P := productSpace X (productSpace X X)
  let bmap : productSpace X X ⟶ U := TopCat.ofHom (blockOnProduct e β n n N N)
  let f := productReassociate X X X
  let g := productMap bmap (𝟙 X)
  let F := E ∘ₗ stageTripleOrdinaryGrades r d n N hn ∘ₗ iterateLeft W Δ d
  let G := ordinaryDegreeCast P (by omega : p = n + (n + n) + d) ∘ₗ
    hPullback F₂ (f ≫ g) p ∘ₗ stagePairEvaluation r e d (n + n) n (N + N) N (by omega)
  change F z = G z
  suffices h : F = G from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  let i' := shiftDegrees d (n + n) n i
  let a₀ := stageOrdinaryRestriction r (n + n) (N + N) i.val.1 (by omega) a
  let b₀ := stageOrdinaryRestriction r n N i.val.2 hn b
  let c₀ := cohomologyCross F₂ U X i'.val.1 i'.val.2 a₀ b₀
  let l : TensorDegree W d := DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)
  let hP : p = n + (n + n) + d := by omega
  let j := i'.val.1 + i'.val.2
  have hm : iterateLeft W Δ d l = associateTripleGrades W i (Δ i.val.1 a ⊗ₜ[F₂] b) := by
    simp only [iterateLeft, l, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  change E (stageTripleOrdinaryGrades r d n N hn (iterateLeft W Δ d l)) =
    ordinaryDegreeCast P hP (hPullback F₂ (f ≫ g) p
      (stagePairEvaluation r e d (n + n) n (N + N) N (by omega) l))
  rw [hm]
  have hgroup := stableTripleEvaluation_associate r e d n N hn E hE i (Δ i.val.1 a) b
  have hnorm := stagePairEvaluation_block r e β Δ hΔ i.val.1 n n N N (by omega) a
  have hp : ordinaryDegreeCast (productSpace U X) i'.property c₀ =
      stagePairEvaluation r e d (n + n) n (N + N) N (by omega) l :=
    ordinaryDegreeCast_of_heq _ i'.property
      (stagePairEvaluation_lof r e d (n + n) n (N + N) N (by omega) hn i a b).symm
  have hb : hPullback F₂ (𝟙 X) i'.val.2 b₀ = b₀ :=
    congrArg (fun g => g b₀) ((cohomologyFunctor F₂ (i'.val.2 : ℤ)).map_id (op X))
  have hnat := ordinaryCross_natural bmap (𝟙 X) i'.val.1 i'.val.2 a₀ b₀
  rw [hb] at hnat
  have hc (u v w : ℕ) (h₁ : u = v) (h₂ : v = w) (a : HC F₂ P u) :
      ordinaryDegreeCast P h₂ (ordinaryDegreeCast P h₁ a) =
        ordinaryDegreeCast P (h₁.trans h₂) a := by
    subst v
    subst w
    rfl
  refine hgroup.trans ((congrArg (fun y => ordinaryDegreeCast P (i'.property.trans hP)
    (hPullback F₂ f j (cohomologyCross F₂ (productSpace X X) X i'.val.1 i'.val.2 y b₀))) hnorm).trans ?_)
  refine (congrArg (fun y => ordinaryDegreeCast P (i'.property.trans hP)
    (hPullback F₂ f j y)) hnat.symm).trans ?_
  refine (congrArg (ordinaryDegreeCast P (i'.property.trans hP))
    (pullback_comp_apply f g j c₀).symm).trans ?_
  exact (hc j p _ i'.property hP (hPullback F₂ (f ≫ g) j c₀)).symm.trans
    ((congrArg (ordinaryDegreeCast P hP)
      (ordinaryDegreeCast_pullback (f ≫ g) i'.property c₀)).trans
      (congrArg (fun y => ordinaryDegreeCast P hP (hPullback F₂ (f ≫ g) p y)) hp))

private def universalOrdinaryRestriction (W : StableModel) (n p : ℕ) (hn : 0 < n) :
    Grade W p → HC F₂ (thomStage n).space (n + p : ℕ) :=
  fun x => ordinaryLift (thomStage n).space (n + p) (by omega)
    (degreeCast (thomStage n) (Nat.cast_add n p).symm
      (W.b n p (MOClasses.Specs.evaluate W.E (EM.Specs.spectrum W.D) n p x)))

private theorem stageOrdinaryRestriction_universal {W : StableModel} (r : Restrictions W)
    (n N p : ℕ) (hn : 0 < n) (x : Grade W p) :
    stageOrdinaryRestriction r n N p hn x =
      hPullback F₂ (TopCat.ofHom (r.finite n N).hom) (n + p)
        (universalOrdinaryRestriction W n p hn x) := by
  let f := r.finite n N
  let u := W.b n p (MOClasses.Specs.evaluate W.E (EM.Specs.spectrum W.D) n p x)
  let k := n + p
  let h : (n : ℤ) + p = k := (Nat.cast_add n p).symm
  have hr : r.r n N p x = pullback F₂ ((n : ℤ) + p) f u := r.evaluation n N p x
  change ordinaryLift (T n N).space k (by omega) (degreeCast (T n N) h (r.r n N p x)) = _
  exact (congrArg (fun y => ordinaryLift (T n N).space k (by omega) (degreeCast (T n N) h y))
    hr).trans ((congrArg (ordinaryLift (T n N).space k (by omega))
      (degreeCast_pullback f h u)).trans
    (ordinaryLift_natural (TopCat.ofHom f.hom) k (by omega) (degreeCast (thomStage n) h u)).symm)

private theorem stageOrdinaryRestriction_reindex {W : StableModel} (r : Restrictions W)
    {n m N L : ℕ} (hn : n = m) (hN : N = L) (p : ℕ) (hnpos : 0 < n) (hmpos : 0 < m) (x : Grade W p) :
    ordinaryDegreeCast (T n N).space (congrArg (· + p) hn)
      (stageOrdinaryRestriction r n N p hnpos x) =
      hPullback F₂ (TopCat.ofHom (thomIndexMap hn hN).hom) (m + p)
        (stageOrdinaryRestriction r m L p hmpos x) := by
  subst m
  subst L
  exact (congrArg (fun g => g (stageOrdinaryRestriction r n N p hnpos x))
    ((cohomologyFunctor F₂ ((n + p : ℕ) : ℤ)).map_id (op (T n N).space))).symm

private theorem ordinaryPullback_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (p : ℕ) (a : HC F₂ Y p) :
    hPullback F₂ f p a = hPullback F₂ g p a := by
  obtain ⟨H⟩ := h
  let prism := P202.PrismHomotopy.ordinaryPrism F₂ F₂ (f := f) (g := g) H
  have hdual := ((P202Specs.CohomologyPairs.dualFunctor F₂ F₂).mapHomotopy prism.op).homologyMap_eq (p : ℤ)
  exact congrArg (fun g => g a) hdual.symm

set_option maxHeartbeats 1600000 in
private theorem stableTripleEvaluation_block_assoc {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (d n N : ℕ) (hn : 0 < n) (x : Grade W d) :
    HEq (hPullback F₂ (productReassociate (T n N).space (T n N).space (T n N).space ≫
        productMap (TopCat.ofHom (blockOnProduct e β n n N N)) (𝟙 (T n N).space))
        (n + n + n + d) (stagePairEvaluation r e d (n + n) n (N + N) N (by omega) (Δ d x)))
      (hPullback F₂ (productMap (𝟙 (T n N).space) (TopCat.ofHom (blockOnProduct e β n n N N)))
        (n + (n + n) + d) (stagePairEvaluation r e d n (n + n) N (N + N) (by omega) (Δ d x))) := by
  let X := (T n N).space
  let S := productSpace X (productSpace X X)
  let L := n + n + n
  let R := n + (n + n)
  let leftN := N + N + N
  let rightN := N + (N + N)
  let hR : R = L := (Nat.add_assoc n n n).symm
  let B : productSpace X X ⟶ (T (n + n) (N + N)).space := TopCat.ofHom (blockOnProduct e β n n N N)
  let f := productReassociate X X X ≫ productMap B (𝟙 X)
  let g := productMap (𝟙 X) B
  let l := TopCat.ofHom (blockOnProduct e β (n + n) n (N + N) N)
  let t := TopCat.ofHom (blockOnProduct e β n (n + n) N (N + N))
  let c := TopCat.ofHom (thomIndexMap hR (rfl : rightN = rightN)).hom
  let incL := TopCat.ofHom (r.finite L leftN).hom
  let incR := TopCat.ofHom (r.finite L rightN).hom
  let a := universalOrdinaryRestriction W L d (by omega) x
  have hl : (f ≫ l) ≫ incL = TopCat.ofHom
      ((r.finite L leftN).hom.comp (blockOnProductLeftAssoc e β n n n N N N)) := by
    apply TopCat.hom_ext
    ext p
    rfl
  have hh : ((g ≫ t) ≫ c) ≫ incR = TopCat.ofHom
      ((r.finite L rightN).hom.comp (blockOnProductRightAssoc e β n n n N N N)) := by
    apply TopCat.hom_ext
    ext p
    rfl
  have hg : hPullback F₂ ((f ≫ l) ≫ incL) (L + d) a =
      hPullback F₂ (((g ≫ t) ≫ c) ≫ incR) (L + d) a := by
    rw [hl, hh]
    exact ordinaryPullback_homotopic (blockOnProduct_assoc_homotopic e β n n n N N N) (L + d) a
  have hc := stageOrdinaryRestriction_reindex r hR (rfl : rightN = rightN) d (by omega) (by omega) x
  erw [stagePairEvaluation_block r e β Δ hΔ d (n + n) n (N + N) N (by omega) x,
    stagePairEvaluation_block r e β Δ hΔ d n (n + n) N (N + N) (by omega) x]
  have huL := stageOrdinaryRestriction_universal r L leftN d (by omega) x
  have huR := stageOrdinaryRestriction_universal r L rightN d (by omega) x
  have hLeft : hPullback F₂ f (L + d) (hPullback F₂ l (L + d)
      (stageOrdinaryRestriction r L leftN d (by omega) x)) =
      hPullback F₂ ((f ≫ l) ≫ incL) (L + d) a := by
    erw [huL, ← pullback_comp_apply f l, ← pullback_comp_apply (f ≫ l) incL]
  have hRight : ordinaryDegreeCast S (congrArg (· + d) hR)
      (hPullback F₂ g (R + d) (hPullback F₂ t (R + d)
        (stageOrdinaryRestriction r R rightN d (by omega) x))) =
      hPullback F₂ (((g ≫ t) ≫ c) ≫ incR) (L + d) a := by
    erw [ordinaryDegreeCast_pullback g, ordinaryDegreeCast_pullback t, hc, huR]
    erw [← pullback_comp_apply g t, ← pullback_comp_apply (g ≫ t) c,
      ← pullback_comp_apply ((g ≫ t) ≫ c) incR]
  exact (heq_of_eq (hLeft.trans (hg.trans hRight.symm))).trans (heq_ordinaryDegreeCast S _ _)

/-- The block coalgebra laws using the finite CW witnesses for ordinary Künneth
in the two stages of the triple comparison. -/
theorem blockCoalgebraLaws_conditional
    (hCW : JointGeometry.MOCoalgebra.Specs.FiniteStages.Expected.finiteBasedCW) :
    JointGeometry.MOCoalgebra.Specs.Expected.blockCoalgebraLaws := by
  intro W r e β Δ hΔ hr spanZero
  apply assembleBlockCoalgebra W r e β Δ hΔ hr spanZero
  intro d x
  obtain ⟨n, N, hn, E, hdetect, hE⟩ := stableTripleDetection r e hCW hr d
  have heq : iterateLeft W Δ d (Δ d x) = iterateRight W Δ d (Δ d x) := by
    apply hdetect
    change E (stageTripleOrdinaryGrades r d n N hn (iterateLeft W Δ d (Δ d x))) =
      E (stageTripleOrdinaryGrades r d n N hn (iterateRight W Δ d (Δ d x)))
    rw [stableTripleEvaluation_left r e β Δ hΔ d n N hn E hE,
      stableTripleEvaluation_right r e β Δ hΔ d n N hn E hE]
    exact ordinaryDegreeCast_of_heq _ (by omega)
      (stableTripleEvaluation_block_assoc r e β Δ hΔ d n N hn x)
  rw [gradedComul_incl, ← iterateLeft_incl, ← iterateRight_incl, heq]

end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«blockCoalgebraLaws» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«blockCoalgebraLaws» :=
  @_root_.«JointGeometry».«MOCoalgebra».«blockCoalgebraLaws_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«finiteBasedCW»)

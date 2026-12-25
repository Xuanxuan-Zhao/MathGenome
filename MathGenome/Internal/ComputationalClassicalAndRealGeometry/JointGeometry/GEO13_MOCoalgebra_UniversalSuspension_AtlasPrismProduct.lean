import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_AtlasPrismProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_ThomStabilization_PrismProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_DiskGeometry
noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite HomologicalComplex
open scoped unitInterval
open JointGeometry.UniversalBundle JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.MOClasses.Specs (pointPair pointPairToReduced)
open JointGeometry.MOCoalgebra.DiskGeometry.Specs
open JointGeometry.Homology.Specs (Pair HCR HR reducedHC relativeKronecker
  relativeHomologyFunctor relativeCohomologyFunctor reducedCohomologyFunctor)
open JointGeometry.ThomIso.Specs (F₂)
open P202Specs.SingularChains (ordinaryFunctor reducedFunctor chainFunctor)
open P202Specs.RelativeSingularChains (relativeMap projection ordinaryDegreeIso PairMap)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)

namespace JointGeometry.MOCoalgebra.AtlasPrismProduct

private theorem ordinaryRelativeMap_degree {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ) :
    (relativeMap (ordinaryFunctor F₂ F₂) f).f (n : ℤ) ≫ (ordinaryDegreeIso F₂ F₂ Q n).hom =
      (ordinaryDegreeIso F₂ F₂ P n).hom ≫ (relativeMap (chainFunctor F₂ F₂) f).f n := by
  have hOrd := congrArg (fun k => k.f (n : ℤ))
    (P202Specs.RelativeSingularChains.projection_map (ordinaryFunctor F₂ F₂) f)
  have hNat := congrArg (fun k => k.f n)
    (P202Specs.RelativeSingularChains.projection_map (chainFunctor F₂ F₂) f)
  simp only [HomologicalComplex.comp_f] at hOrd hNat
  apply (cancel_epi ((projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ))).mp
  rw [← Category.assoc, hOrd, Category.assoc, P202.RelativeSingularChains.ordinary_degree,
    ← Category.assoc, P202.Homology.CellularDegrees.PositiveComparison.ordinary_map_degree,
    Category.assoc, ← hNat, ← Category.assoc, ← P202.RelativeSingularChains.ordinary_degree,
    Category.assoc]

private theorem relativeComparison_natural {P Q : Pair.{0}} (f : P ⟶ Q) :
    relativeMap (reducedFunctor F₂ F₂) f ≫ (P202.GoodPairQuotient.relativeComparison F₂ Q).hom =
      (P202.GoodPairQuotient.relativeComparison F₂ P).hom ≫ relativeMap (ordinaryFunctor F₂ F₂) f := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc j =>
    exact ((P202.RelativeSingularChains.ordinary_negative F₂ F₂ Q _ (by omega)).1).eq_of_tgt _ _
  | ofNat j =>
    let cP := (P202.GoodPairQuotient.relativeComparison F₂ P).hom.f (j : ℤ)
    let cQ := (P202.GoodPairQuotient.relativeComparison F₂ Q).hom.f (j : ℤ)
    let dP := (ordinaryDegreeIso F₂ F₂ P j).hom
    let dQ := (ordinaryDegreeIso F₂ F₂ Q j).hom
    let eP := (P202Specs.RelativeSingularChains.reducedDegreeIso F₂ F₂ P j).hom
    let eQ := (P202Specs.RelativeSingularChains.reducedDegreeIso F₂ F₂ Q j).hom
    let r := (relativeMap (reducedFunctor F₂ F₂) f).f (j : ℤ)
    let o := (relativeMap (ordinaryFunctor F₂ F₂) f).f (j : ℤ)
    let m := (relativeMap (chainFunctor F₂ F₂) f).f j
    have hP : cP ≫ dP = eP := (P202.GoodPairQuotient.relativeComparison_coordinates F₂ P) j
    have hQ : cQ ≫ dQ = eQ := (P202.GoodPairQuotient.relativeComparison_coordinates F₂ Q) j
    have hr : r ≫ eQ = eP ≫ m := P202.GoodPairQuotient.reduced_relative_map_degree F₂ f j
    have ho : o ≫ dQ = dP ≫ m := ordinaryRelativeMap_degree f j
    change r ≫ cQ = cP ≫ o
    apply (cancel_mono dQ).mp
    rw [Category.assoc, hQ, hr, Category.assoc, ho, ← Category.assoc, hP]

private abbrev ordinaryRelativeToReduced (P : Pair.{0}) (k : ℤ) :
    HCR F₂ P k ⟶ reducedHC F₂ P.space k :=
  homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
    (projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom).op) k

private theorem ordinaryRelativeToReduced_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ) :
    ordinaryRelativeToReduced Q k ≫ (reducedCohomologyFunctor F₂ k).map f.map.op =
      (relativeCohomologyFunctor F₂ k).map f.op ≫ ordinaryRelativeToReduced P k := by
  let G := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ) ⋙
    homologyFunctor (ModuleCat.{0} F₂) (ComplexShape.up ℤ) k
  change G.map (projection (reducedFunctor F₂ F₂) Q ≫
      (P202.GoodPairQuotient.relativeComparison F₂ Q).hom).op ≫
      G.map ((reducedFunctor F₂ F₂).map f.map).op =
    G.map (relativeMap (ordinaryFunctor F₂ F₂) f).op ≫
      G.map (projection (reducedFunctor F₂ F₂) P ≫
        (P202.GoodPairQuotient.relativeComparison F₂ P).hom).op
  rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, ← Category.assoc,
    ← P202Specs.RelativeSingularChains.projection_map, Category.assoc,
    relativeComparison_natural, ← Category.assoc]

section Atlas

variable {n : ℕ} {ι : Type} {V : BO n → Type}
    [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]
    (B : RealBundleAtlas n ι V) (m : ThomIso.Specs.FiberNorm B)

private def diskPairIso (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (hg : ∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2) :
    ThomIso.Specs.diskPair B m ≅ universalDiskPair n :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ g (by
    intro x
    change m.length x.val = 1 ↔ universalSquaredLength n (g x) = 1
    rw [hg x, sq_eq_one_iff]
    exact ⟨Or.inl, fun h => h.resolve_right (by linarith [m.nonnegative x.val])⟩)

private def thomPairIso (e : ThomIso.Specs.ThomSpace B m ≃ₜ UniversalThom n)
    (he : e (Quot.mk _ (Sum.inl ())) = basepoint _) :
    ThomIso.Specs.thomPair B m ≅ pointPair (thomStage n) :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e (by
    intro x
    change x = Quot.mk _ (Sum.inl ()) ↔ e x = (thomStage n).point
    change e (Quot.mk _ (Sum.inl ())) = (thomStage n).point at he
    rw [← he]
    exact e.injective.eq_iff.symm)

set_option maxHeartbeats 700000 in
private theorem transportDiskClass
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (e : ThomIso.Specs.ThomSpace B m ≃ₜ UniversalThom n)
    (hg : ∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2)
    (he : e (Quot.mk _ (Sum.inl ())) = basepoint _)
    (hge : ∀ x, e (Quot.mk _ (Sum.inr x)) = diskClass _ (g x))
    (k : ℤ) (a : HCR F₂ (pointPair (thomStage n)) k)
    (y : HCR F₂ (ThomIso.Specs.thomPair B m) k)
    (z : HCR F₂ (ThomIso.Specs.diskPair B m) k)
    (ha : (reducedCohomologyFunctor F₂ k).map
      (TopCat.ofHom ⟨e, e.continuous⟩).op (pointPairToReduced (thomStage n) k a) =
        ThomIso.Specs.thomPairToReduced B m k y)
    (hy : (relativeCohomologyFunctor F₂ k).map (ThomIso.Specs.collapse B m).op y = z) :
    (relativeCohomologyFunctor F₂ k).map (diskPairIso B m g hg).hom.op
      ((relativeCohomologyFunctor F₂ k).map (universalDiskCollapse n).op a) = z := by
  let G := diskPairIso B m g hg
  let E := thomPairIso B m e he
  let F := relativeCohomologyFunctor F₂ k
  have hComm : G.hom ≫ universalDiskCollapse n = ThomIso.Specs.collapse B m ≫ E.hom := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact (hge x).symm
  have hE : F.map E.hom.op a = y := by
    let := ThomIso.thomPairToReduced_isIso B m k
    apply (ConcreteCategory.bijective_of_isIso (f := ThomIso.Specs.thomPairToReduced B m k)).injective
    exact (congrArg (fun f => f a) (ordinaryRelativeToReduced_natural E.hom k)).symm.trans ha
  have h := congrArg (fun f => F.map f.op) hComm
  rw [op_comp, op_comp, F.map_comp, F.map_comp] at h
  exact (congrArg (fun f => f a) h).trans (by
    change F.map (ThomIso.Specs.collapse B m).op (F.map E.hom.op a) = z
    rw [hE, hy])

end Atlas


section Prism

open Geo0702.Cohomology.Spec (Relative productSubspaces relativeExterior relativeEval)
open EulerBundle.Specs (realPair relativeProduct IsLineGenerator)
open MOClasses.ThomStabilization.PrismProduct.Specs (productOpen reflectedPrismMap)
open P202Specs.SingularChains (Chains)
open P202Specs.RelativeSingularChains (ordinary)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (prismChain)
open P202Specs.ChainLES (cycleClass)

private theorem evaluation_pullback {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ)
    (a : HCR F₂ Q k) (x : HR F₂ P k) :
    relativeKronecker F₂ P k ((relativeCohomologyFunctor F₂ k).map f.op a) x =
      relativeKronecker F₂ Q k a ((relativeHomologyFunctor F₂ k).map f x) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    (relativeMap (ordinaryFunctor F₂ F₂) f) LinearMap.id k a x
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

set_option maxHeartbeats 1200000 in
private theorem evaluatePrismFromProduct
    {Q : Pair.{0}} (n k : ℕ) (i : universalDiskPair n ⟶ Q)
    (hQ : IsOpen Q.subspace) (a : Relative F₂ Q k)
    (s : Relative F₂ realPair 1) (hs : IsLineGenerator s)
    (w : Relative F₂ (diskCylinderPair n) ((k + 1 : ℕ) : ℤ))
    (hw : (relativeCohomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map (Specs.reflectCylinder n).op w =
      (relativeCohomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map (reflectedPrismMap i).op
        (relativeExterior F₂ relativeProduct (productOpen Q hQ) k 1 a s))
    (c : Chains F₂ (universalDiskPair n).space k)
    (hc : (ordinary F₂ F₂ (universalDiskPair n)).d (k : ℤ)
      ((ComplexShape.down ℤ).next (k : ℤ)) (quotientChain F₂ (universalDiskPair n) k c) = 0)
    (hp : (ordinary F₂ F₂ (diskCylinderPair n)).d ((k + 1 : ℕ) : ℤ) (k : ℤ)
      (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) = 0) :
    let x := cycleClass (ordinary F₂ F₂ (universalDiskPair n))
      ((ComplexShape.down ℤ).next (k : ℤ)) rfl (quotientChain F₂ (universalDiskPair n) k c) hc
    let z := cycleClass (ordinary F₂ F₂ (diskCylinderPair n)) (k : ℤ) (by simp)
      (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) hp
    relativeKronecker F₂ (diskCylinderPair n) ((k + 1 : ℕ) : ℤ) w
      ((relativeHomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map (Specs.reflectCylinder n) z) =
    relativeKronecker F₂ (universalDiskPair n) (k : ℤ)
      ((relativeCohomologyFunctor F₂ (k : ℤ)).map i.op a) x := by
  dsimp only
  rw [← evaluation_pullback (Specs.reflectCylinder n), hw, evaluation_pullback i]
  let t := relativeExterior F₂ relativeProduct (productOpen Q hQ) k 1 a s
  let z := cycleClass (ordinary F₂ F₂ (diskCylinderPair n)) (k : ℤ) (by simp)
    (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) hp
  exact (evaluation_pullback (reflectedPrismMap i) ((k + 1 : ℕ) : ℤ) t z).trans
    (JointGeometry.MOClasses.ThomStabilization.PrismProduct.evaluateOnReflectedPrism
      i hQ k a s hs c hc hp)

end Prism


section ProductAtlas

open Bundle (TotalSpace)
open EulerBundle.Specs (IsStabilizationTopology)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {ι : Type} {V : X → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace (Euclidean n) V)]

private abbrev ProductTotal (V : X → Type) (n : ℕ) :=
  TotalSpace (Euclidean (n + 1)) (fun p => V p × ULift.{0} ℝ)

private def productTotalEquiv :
    ProductTotal V n ≃ TotalSpace (Euclidean n) V × ULift.{0} ℝ where
  toFun x := (⟨x.proj, x.snd.1⟩, x.snd.2)
  invFun x := ⟨x.1.proj, (x.1.snd, x.2)⟩
  left_inv := by rintro ⟨x, v, t⟩; rfl
  right_inv := by rintro ⟨⟨x, v⟩, t⟩; rfl

local instance productTotalTopology : TopologicalSpace (ProductTotal V n) :=
  TopologicalSpace.induced (productTotalEquiv (V := V) (n := n)) inferInstance

private def productTotalHomeomorph :
    ProductTotal V n ≃ₜ TotalSpace (Euclidean n) V × ULift.{0} ℝ :=
  productTotalEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

private def joinCoordinatesHomeomorph (n : ℕ) :
    Euclidean n × ULift.{0} ℝ ≃ₜ Euclidean (n + 1) :=
  ((Homeomorph.refl (Euclidean n)).prodCongr
    (Homeomorph.ulift.trans EulerBundle.Specs.lineCoordinates.toContinuousLinearEquiv.toHomeomorph)).trans
      (Fin.appendHomeomorph (X := ℝ) n 1)

private def productChart (B : RealBundleAtlas n ι V) (i : ι) :
    Bundle.Trivialization (Euclidean (n + 1))
      (TotalSpace.proj (F := Euclidean (n + 1)) (E := fun p => V p × ULift.{0} ℝ)) := by
  let t := B.trivialization i
  let e := (productTotalHomeomorph (V := V) (n := n)).transOpenPartialHomeomorph
    (t.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl (ULift.{0} ℝ)))
  let h := (Homeomorph.prodAssoc X (Euclidean n) (ULift.{0} ℝ)).trans
    ((Homeomorph.refl X).prodCongr (joinCoordinatesHomeomorph n))
  exact
    { toOpenPartialHomeomorph := e.transHomeomorph h
      baseSet := t.baseSet
      open_baseSet := t.open_baseSet
      source_eq := by
        ext x
        change ((⟨x.proj, x.snd.1⟩ : TotalSpace (Euclidean n) V) ∈ t.source ∧ True) ↔
          x.proj ∈ t.baseSet
        simpa only [and_true] using t.mem_source (x := ⟨x.proj, x.snd.1⟩)
      target_eq := by
        ext x
        change ((h.symm x).1 ∈ t.target ∧ True) ↔ x ∈ t.baseSet ×ˢ Set.univ
        rw [and_true, t.target_eq]
        change (x.1 ∈ t.baseSet ∧ True) ↔ x.1 ∈ t.baseSet ∧ True
        rfl
      proj_toFun := fun x hx => by
        apply t.proj_toFun
        exact hx.1 }

private def productAtlas (B : RealBundleAtlas n ι V) :
    RealBundleAtlas (n + 1) ι (fun p => V p × ULift.{0} ℝ) where
  trivialization := productChart B
  covers := B.covers
  linear i := by
    constructor
    intro x hx
    change x ∈ (B.trivialization i).baseSet at hx
    let L := B.fiberCoordinates i x hx
    have h (v : V x × ULift.{0} ℝ) :
        (productChart B i ⟨x, v⟩).2 = Fin.append (L v.1) (fun _ : Fin 1 => v.2.down) := rfl
    constructor
    · intro u v
      rw [h, h, h]
      funext j
      induction j using Fin.addCases with
      | left j => simp [Fin.append_left, map_add]
      | right j => simp [Fin.append_right]
    · intro c v
      rw [h, h]
      funext j
      induction j using Fin.addCases with
      | left j => simp [Fin.append_left, map_smul]
      | right j => simp [Fin.append_right]
  zero_continuous := productTotalHomeomorph.symm.continuous.comp
    (B.zero_continuous.prodMk continuous_const)

private theorem productAtlas_inducing (B : RealBundleAtlas n ι V) :
    IsStabilizationTopology B (productAtlas B) :=
  productTotalHomeomorph.isInducing

end ProductAtlas

attribute [local instance] productTotalTopology


section LineGenerator

open P202Specs.ThomClass (modelPair)
open Geo0702.Cohomology.Spec (Relative relativeEval relativePullback)
open Geo0702.ThomData.Spec (simplexClass)
open EulerBundle.Specs (realPair IsLineGenerator unitIntervalGeneratorMap lineCoordinates)
open private realModelMap modelEvaluation_bijective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
open private modelBasisSimplex relativePullback_comp from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

private def modelToLine : (modelPair.{0} 1).space ≃ₜ realPair.{0}.space :=
  (Homeomorph.ulift.trans lineCoordinates.symm.toContinuousLinearEquiv.toHomeomorph).trans
    Homeomorph.ulift.symm

private theorem existsLineGenerator : ∃ s : Relative F₂ realPair.{0} 1, IsLineGenerator s := by
  let b := Pi.basisFun ℝ (Fin 1)
  let e := P202.GoodPairQuotient.pairIsoOfHomeomorph (modelPair 1) realPair modelToLine (by
    intro x
    change x.down ≠ 0 ↔ (ULift.up (x.down 0) : ULift.{0} ℝ) ≠ 0
    constructor
    · intro h he
      apply h
      funext j
      fin_cases j
      exact congrArg ULift.down he
    · intro h he
      apply h
      exact congrArg (fun z : Euclidean 1 => (ULift.up (z 0) : ULift.{0} ℝ)) he)
  have hm : e.hom = realModelMap := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    rfl
  have he : modelBasisSimplex b ≫ e.hom = unitIntervalGeneratorMap := by
    rw [hm]
    apply PairMap.ext
    apply TopCat.ext
    intro x
    rfl
  obtain ⟨u, hu⟩ := (modelEvaluation_bijective b).surjective 1
  let s : Relative F₂ realPair 1 := relativePullback F₂ e.inv 1 u
  have hsu : relativePullback F₂ e.hom 1 s = u := by
    change relativePullback F₂ e.hom 1 (relativePullback F₂ e.inv 1 u) = u
    rw [relativePullback_comp, e.hom_inv_id]
    change (relativeCohomologyFunctor F₂ 1).map (𝟙 (modelPair 1)).op u = u
    erw [op_id, (relativeCohomologyFunctor F₂ 1).map_id]
    rfl
  refine ⟨s, ?_⟩
  have hv := evaluation_pullback e.hom 1 s
    ((relativeHomologyFunctor F₂ 1).map (modelBasisSimplex b) (simplexClass F₂ 1))
  change relativeEval F₂ (modelPair 1) 1 (relativePullback F₂ e.hom 1 s) _ = _ at hv
  rw [hsu] at hv
  change relativeEval F₂ (modelPair 1) 1 u
    ((relativeHomologyFunctor F₂ 1).map (modelBasisSimplex b) (simplexClass F₂ 1)) = 1 at hu
  rw [hu] at hv
  unfold IsLineGenerator
  rw [← he, Functor.map_comp]
  exact hv.symm

end LineGenerator


section FiberTransport

open Geo0702.Cohomology.Spec (Relative relativePullback)
open ThomIso.Specs (Normalized mem_punctured)
open P202Specs.ThomClass (modelPair)
open Bundle (TotalSpace)
open private fiberModel fiberModel_generates normalized_of_fiberModel_ne_zero model_generates_iff_ne_zero from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {ι κ : Type}
    {V : X → Type} {W : Y → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (TotalSpace (Euclidean r) V)]
    [TopologicalSpace (TotalSpace (Euclidean r) W)]

private abbrev BundleFiber (V : X → Type) (r : ℕ)
    [TopologicalSpace (TotalSpace (Euclidean r) V)] (x : X) :=
  {v : TotalSpace (Euclidean r) V // v.proj = x}

private def chartBasis (B : RealBundleAtlas r ι V) (x : X) : Module.Basis (Fin r) ℝ (V x) :=
  (Pi.basisFun ℝ (Fin r)).map
    (B.fiberCoordinates (B.covers x).choose x (B.covers x).choose_spec).symm

private def modelFiberHomeomorph (B : RealBundleAtlas r ι V) (x : X) :
    (modelPair.{0} r).space ≃ₜ BundleFiber V r x := by
  let i := (B.covers x).choose
  let hx := (B.covers x).choose_spec
  let t := B.trivialization i
  let L := B.fiberCoordinates i x hx
  let b := chartBasis B x
  let M := fiberModel B x b.equivFun.symm
  have hL (z : Euclidean r) : b.equivFun.symm z = L.symm z := by simp [b, chartBasis, L, i]
  letI := B.linear i
  refine
    { toFun := fun v => ⟨M.map v, rfl⟩
      invFun := fun v => ULift.up (t v.val).2
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := M.map.hom.continuous.subtype_mk _
      continuous_invFun := continuous_uliftUp.comp ?_ }
  · intro z
    change ULift.up (t ⟨x, b.equivFun.symm z.down⟩).2 = z
    rw [hL, ← t.linearEquivAt_apply (R := ℝ) x hx]
    exact congrArg ULift.up (L.apply_symm_apply z.down)
  · rintro ⟨⟨p, v⟩, hp⟩
    change p = x at hp
    subst p
    apply Subtype.ext
    change (⟨x, b.equivFun.symm (t ⟨x, v⟩).2⟩ : TotalSpace (Euclidean r) V) = ⟨x, v⟩
    rw [hL, ← t.linearEquivAt_apply (R := ℝ) x hx]
    exact congrArg (TotalSpace.mk x) (L.symm_apply_apply v)
  · apply (t.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val ?_).snd
    intro z
    exact t.mem_source.mpr (z.property.symm ▸ hx)

private def fiberComparison (f : X → Y)
    (E : TotalSpace (Euclidean r) V ≃ₜ
      {y : X × TotalSpace (Euclidean r) W // f y.1 = y.2.proj})
    (hE : ∀ v, (E v).val.1 = v.proj) (x : X) :
    BundleFiber V r x ≃ₜ BundleFiber W r (f x) where
  toFun v := ⟨(E v.val).val.2, (E v.val).property.symm.trans
    (congrArg f ((hE v.val).trans v.property))⟩
  invFun w :=
    let z := E.symm ⟨(x, w.val), w.property.symm⟩
    ⟨z, (hE z).symm.trans (congrArg (fun y => y.val.1) (E.apply_symm_apply _))⟩
  left_inv v := by
    apply Subtype.ext
    have hh : (⟨(x, (E v.val).val.2), (congrArg f ((hE v.val).trans v.property).symm).trans
          (E v.val).property⟩ : {y : X × TotalSpace (Euclidean r) W // f y.1 = y.2.proj}) = E v.val :=
      Subtype.ext (Prod.ext ((hE v.val).trans v.property).symm rfl)
    exact (congrArg E.symm hh).trans (E.symm_apply_apply v.val)
  right_inv w := Subtype.ext (congrArg (fun y => y.val.2) (E.apply_symm_apply _))
  continuous_toFun := (continuous_snd.comp
    (continuous_subtype_val.comp (E.continuous.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := (E.symm.continuous.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

private def atlasTotalMap (B : RealBundleAtlas r ι V) (D : RealBundleAtlas r κ W)
    {f : X → Y} (E : TotalSpace (Euclidean r) V ≃ₜ
      {y : X × TotalSpace (Euclidean r) W // f y.1 = y.2.proj})
    (hE : ∀ v, v.snd ≠ 0 ↔ (E v).val.2.snd ≠ 0) : bundlePair B ⟶ bundlePair D :=
  ⟨TopCat.ofHom ⟨fun v => (E v).val.2,
    continuous_snd.comp (continuous_subtype_val.comp E.continuous)⟩,
    fun v hv => (mem_punctured D _).2 ((hE v).1 ((mem_punctured B v).1 hv))⟩

set_option maxHeartbeats 700000 in
private theorem normalized_atlasTotalMap
    (B : RealBundleAtlas r ι V) (D : RealBundleAtlas r κ W)
    {f : X → Y} (E : TotalSpace (Euclidean r) V ≃ₜ
      {y : X × TotalSpace (Euclidean r) W // f y.1 = y.2.proj})
    (hE : ∀ v, (E v).val.1 = v.proj)
    (hzero : ∀ v, v.snd ≠ 0 ↔ (E v).val.2.snd ≠ 0)
    (u : Relative F₂ (bundlePair D) r) (hu : Normalized D u) :
    Normalized B (relativePullback F₂ (atlasTotalMap B D E hzero) r u) := by
  apply normalized_of_fiberModel_ne_zero B _ (fun x => (chartBasis B x).equivFun.symm)
  intro x hz
  let b := chartBasis B x
  let d := chartBasis D (f x)
  let j := atlasTotalMap B D E hzero
  let K := (modelFiberHomeomorph B x).trans
    ((fiberComparison f E hE x).trans (modelFiberHomeomorph D (f x)).symm)
  have hK (v : (modelPair.{0} r).space) :
      (fiberModel D (f x) d.equivFun.symm).map (K v) =
        j.map ((fiberModel B x b.equivFun.symm).map v) := by
    exact congrArg Subtype.val
      ((modelFiberHomeomorph D (f x)).apply_symm_apply
        (fiberComparison f E hE x (modelFiberHomeomorph B x v)))
  have hne {Z : Type} [TopologicalSpace Z] {η : Type} {U : Z → Type}
      [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)]
      [TopologicalSpace (TotalSpace (Euclidean r) U)]
      (C : RealBundleAtlas r η U) (z : Z) (v : (modelPair.{0} r).space) :
      v ∈ (modelPair.{0} r).subspace ↔
        ((fiberModel C z (chartBasis C z).equivFun.symm).map v).snd ≠ 0 :=
    ((chartBasis C z).equivFun.symm.map_ne_zero_iff).symm
  let e := P202.GoodPairQuotient.pairIsoOfHomeomorph (modelPair r) (modelPair r) K (by
    intro v
    refine (hne B x v).trans ((hzero _).trans ?_)
    have he := (hne D (f x) (K v)).symm
    change (j.map ((fiberModel B x b.equivFun.symm).map v)).snd ≠ 0 ↔ _
    exact (hK v ▸ he))
  have hs : fiberModel B x b.equivFun.symm ≫ j = e.hom ≫ fiberModel D (f x) d.equivFun.symm := by
    apply PairMap.ext
    apply TopCat.ext
    intro v
    exact (hK v).symm
  change relativePullback F₂ (fiberModel B x b.equivFun.symm) r
    (relativePullback F₂ j r u) = 0 at hz
  rw [relativePullback_comp, hs, ← relativePullback_comp] at hz
  have hi : Function.Injective (relativePullback F₂ e.hom (r : ℤ)) :=
    (ConcreteCategory.bijective_of_isIso
      (f := (relativeCohomologyFunctor F₂ r).map e.hom.op)).injective
  exact (model_generates_iff_ne_zero _).1 (fiberModel_generates D (f x) d u hu)
    (hi (hz.trans (map_zero _).symm))

end FiberTransport


section Cup

open Geo0702.Cohomology.Spec (Absolute Relative relativePullback forgetRelative pullback)
open P202Specs.GoodPairQuotient (emptyPair)
open JointGeometry.ThomIso (absoluteLift absoluteLift_bijective projectedCup)
open JointGeometry.ThomIso.Specs (multiply punctured_open)
open private projectedCup_natural forget_natural_apply emptyLift_forget from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open private rightCupMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

private def emptyPairMap {X Y : TopCat.{0}} (f : X ⟶ Y) : emptyPair X ⟶ emptyPair Y :=
  ⟨f, fun _ h => h⟩

private theorem absoluteLift_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (d : ℕ)
    (a : Absolute F₂ Y d) :
    relativePullback F₂ (emptyPairMap f) d (absoluteLift Y d a) =
      absoluteLift X d (pullback F₂ f d a) := by
  have h (Z : TopCat.{0}) (x : Absolute F₂ Z d) :
      forgetRelative F₂ (emptyPair Z) d (absoluteLift Z d x) = x :=
    emptyLift_forget Z d x
  obtain ⟨b, hb⟩ := (absoluteLift_bijective X d).surjective
    (relativePullback F₂ (emptyPairMap f) d (absoluteLift Y d a))
  have hs := congrArg (forgetRelative F₂ (emptyPair X) d) hb
  rw [h, forget_natural_apply, h] at hs
  exact hb.symm.trans (congrArg (absoluteLift X d) hs)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {ι κ : Type}
    {V : X → Type} {W : Y → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) V)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) W)]

set_option maxHeartbeats 600000 in
private theorem multiply_pullback
    (B : RealBundleAtlas r ι V) (D : RealBundleAtlas r κ W)
    (g : bundlePair B ⟶ bundlePair D) (f : TopCat.of X ⟶ TopCat.of Y)
    (h : g.map ≫ ThomIso.Specs.projection D = ThomIso.Specs.projection B ≫ f)
    (d : ℕ) (u : Relative F₂ (bundlePair D) r) (a : Absolute F₂ (TopCat.of Y) d) :
    relativePullback F₂ g (d + r : ℕ) (multiply D d u a) =
      multiply B d (relativePullback F₂ g r u) (pullback F₂ f d a) := by
  change relativePullback F₂ g (d + r : ℕ)
    (projectedCup (bundlePair D) (punctured_open D)
      (ThomIso.Specs.projection D) d r (absoluteLift (TopCat.of Y) d a) u) =
        projectedCup (bundlePair B) (punctured_open B) (ThomIso.Specs.projection B) d r
          (absoluteLift (TopCat.of X) d (pullback F₂ f d a)) (relativePullback F₂ g r u)
  rw [projectedCup_natural (punctured_open B) (punctured_open D), h, ← absoluteLift_natural]
  have hcomp : rightCupMap (bundlePair B) (ThomIso.Specs.projection B) ≫ emptyPairMap f =
      rightCupMap (bundlePair B) (ThomIso.Specs.projection B ≫ f) := rfl
  unfold projectedCup ThomIso.FoundationSpecs.projectedCup
  rw [← hcomp, relativePullback_comp]

end Cup


section Stabilization

open Bundle (TotalSpace)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback pullback productSubspaces relativeExterior)
open ThomIso.Specs (Normalized multiply mem_punctured punctured_open diskInclusion)
open EulerBundle.Specs (realPair IsLineGenerator relativeProduct suspendClass stabilizationPairMap)
open MOClasses.ThomStabilization.PrismProduct.Specs (productOpen reflectedPrismMap)
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

variable {n : ℕ} {ι κ : Type} {V : BO n → Type} {W : BO (n + 1) → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (TotalSpace (Euclidean n) V)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) W)]

private def productPairIso (B : RealBundleAtlas n ι V) :
    bundlePair (productAtlas B) ≅ (productSubspaces (bundlePair B) realPair).unionPair :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ productTotalHomeomorph (by
    intro p
    rw [mem_punctured]
    change p.snd ≠ 0 ↔
      (⟨p.proj, p.snd.1⟩ : (bundlePair B).space) ∈ (bundlePair B).subspace ∨ p.snd.2 ≠ 0
    rw [mem_punctured]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      exact h (Prod.ext hn.1 hn.2)
    · rintro (h | h) he
      · exact h (congrArg Prod.fst he)
      · exact h (congrArg Prod.snd he))

private def reorderProduct :
    ProductTotal V n ≃ₜ ℝ × TotalSpace (Euclidean n) V :=
  productTotalHomeomorph.trans
    ((Homeomorph.prodComm _ _).trans (Homeomorph.ulift.prodCongr (Homeomorph.refl _)))

private def productToTarget (B : RealBundleAtlas n ι V)
    (D : RealBundleAtlas (n + 1) κ W) {f : C(BO n, BO (n + 1))}
    (E : ℝ × TotalSpace (Euclidean n) V ≃ₜ AtlasTotalPullback f D)
    (hzero : ∀ p, (p.1 ≠ 0 ∨ p.2.snd ≠ 0) ↔ (E p).val.2.snd ≠ 0) :
    bundlePair (productAtlas B) ⟶ bundlePair D :=
  atlasTotalMap (productAtlas B) D (reorderProduct.trans E) (fun p => by
    have hs : p.snd ≠ 0 ↔ p.snd.2.down ≠ 0 ∨ p.snd.1 ≠ 0 := by
      constructor
      · intro h
        by_contra hn
        push Not at hn
        exact h (Prod.ext hn.2 (ULift.ext hn.1))
      · rintro (h | h) he
        · exact h (congrArg (fun x : V p.proj × ULift.{0} ℝ => x.2.down) he)
        · exact h (congrArg Prod.fst he)
    exact hs.trans (hzero (reorderProduct p)))

set_option maxHeartbeats 1000000 in
private theorem stabilizedCupProduct (B : RealBundleAtlas n ι V)
    (D : RealBundleAtlas (n + 1) κ W) {f : C(BO n, BO (n + 1))}
    (E : ℝ × TotalSpace (Euclidean n) V ≃ₜ AtlasTotalPullback f D)
    (hE : ∀ p, (E p).val.1 = p.2.proj)
    (hzero : ∀ p, (p.1 ≠ 0 ∨ p.2.snd ≠ 0) ↔ (E p).val.2.snd ≠ 0)
    (u : Relative F₂ (bundlePair B) n) (v : Relative F₂ (bundlePair D) (n + 1 : ℕ))
    (hu : Normalized B u) (hv : Normalized D v)
    (s : Relative F₂ realPair 1) (hs : IsLineGenerator s)
    (d k : ℕ) (hk : d + n = k) (a : Absolute F₂ (TopCat.of (BO (n + 1))) d) :
    relativePullback F₂ ((productPairIso B).inv ≫ productToTarget B D E hzero)
      ((k + 1 : ℕ) : ℤ)
      (cast (congrArg (fun j : ℕ => ↥(Relative F₂ (bundlePair D) (j : ℤ)))
        (by omega : d + (n + 1) = k + 1)) (multiply D d v a)) =
      relativeExterior F₂ relativeProduct (productOpen (bundlePair B) (punctured_open B)) k 1
        (cast (congrArg (fun j : ℕ => ↥(Relative F₂ (bundlePair B) (j : ℤ))) hk)
          (multiply B d u (pullback F₂ (TopCat.ofHom f) d a))) s := by
  subst k
  let C := productAtlas B
  let j := productToTarget B D E hzero
  let e := productPairIso B
  let hC := productAtlas_inducing B
  have hnorm : Normalized C (relativePullback F₂ j (n + 1 : ℕ) v) :=
    normalized_atlasTotalMap C D (reorderProduct.trans E) (fun p => hE (reorderProduct p)) _ v hv
  obtain ⟨w, _, hw⟩ := ThomIso.thomClass_existsUnique C
  have huv : relativePullback F₂ j (n + 1 : ℕ) v = suspendClass B C hC n u s :=
    (hw _ hnorm).trans ((hw _ (EulerBundle.thomStabilization B C hC u s hu hs)).symm)
  have hbase : j.map ≫ ThomIso.Specs.projection D = ThomIso.Specs.projection C ≫ TopCat.ofHom f := by
    apply TopCat.ext
    intro p
    exact (E (reorderProduct p)).property.symm.trans (congrArg f (hE (reorderProduct p)))
  have hcup := multiply_pullback C D j (TopCat.ofHom f) hbase d v a
  rw [huv] at hcup
  have heq := EulerBundle.thomCupStabilization B C hC u s hu hs d (pullback F₂ (TopCat.ofHom f) d a)
  have hcomp : e.hom = stabilizationPairMap B C hC := by
    apply PairMap.ext
    rfl
  let b := relativeExterior F₂ relativeProduct (productOpen (bundlePair B) (punctured_open B))
    (d + n) 1 (multiply B d u (pullback F₂ (TopCat.ofHom f) d a)) s
  have hpush : relativePullback F₂ j ((d + n + 1 : ℕ) : ℤ)
      (cast (congrArg (fun j : ℕ => ↥(Relative F₂ (bundlePair D) (j : ℤ)))
        (Nat.add_assoc d n 1).symm) (multiply D d v a)) =
      relativePullback F₂ e.hom ((d + n + 1 : ℕ) : ℤ) b := by
    rw [hcomp]
    let D₁ := fun j : ℕ => ↥(Relative F₂ (bundlePair C) (j : ℤ))
    have hcast : ∀ (q q' : ℕ) (hh : q = q') (a : Relative F₂ (bundlePair D) (q : ℤ)),
        relativePullback F₂ j (q' : ℤ)
          (cast (congrArg (fun t : ℕ => ↥(Relative F₂ (bundlePair D) (t : ℤ))) hh) a) =
          cast (congrArg D₁ hh) (relativePullback F₂ j (q : ℤ) a) := by
      intro q q' hh a
      subst q'
      rfl
    rw [hcast _ _ (Nat.add_assoc d n 1).symm, hcup]
    exact heq.symm
  change relativePullback F₂ (e.inv ≫ j) ((d + n + 1 : ℕ) : ℤ) _ = b
  rw [← relativePullback_comp, hpush, relativePullback_comp, e.inv_hom_id]
  let F := relativeCohomologyFunctor F₂ ((d + n + 1 : ℕ) : ℤ)
  exact congrArg (fun m : F.obj (op _) ⟶ F.obj (op _) => m b) (F.map_id (op _))

end Stabilization


section Comparison

open Bundle (TotalSpace)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback pullback productSubspaces relativeExterior)
open ThomIso.Specs (Normalized multiply punctured_open diskInclusion)
open EulerBundle.Specs (realPair IsLineGenerator relativeProduct)
open MOClasses.ThomStabilization.PrismProduct.Specs (productOpen reflectedPrismMap)
open MOCoalgebra.Specs (StableModel degreeCast)
open P202Specs.CupProduct (hPullback)
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

private theorem inversePairPullback {P Q R : Pair.{0}} (e : P ≅ Q)
    (i : P ⟶ R) (k : ℤ) (a : Relative F₂ Q k) (b : Relative F₂ R k)
    (h : relativePullback F₂ e.hom k a = relativePullback F₂ i k b) :
    a = relativePullback F₂ (e.inv ≫ i) k b := by
  have h' := congrArg (relativePullback F₂ e.inv k) h
  rw [relativePullback_comp, relativePullback_comp, e.inv_hom_id] at h'
  let F := relativeCohomologyFunctor F₂ k
  exact (congrArg (fun m : F.obj (op Q) ⟶ F.obj (op Q) => m a) (F.map_id (op Q))).symm.trans h'

variable {n : ℕ} {ι : Type} {V : BO n → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace (Euclidean n) V)]

set_option maxHeartbeats 900000 in
private theorem transportCupCoordinate
    (B : RealBundleAtlas n ι V) (m : ThomIso.Specs.FiberNorm B)
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (e : ThomIso.Specs.ThomSpace B m ≃ₜ UniversalThom n)
    (hg : ∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2)
    (he : e (Quot.mk _ (Sum.inl ())) = basepoint _)
    (hge : ∀ x, e (Quot.mk _ (Sum.inr x)) = diskClass _ (g x))
    {l j k : ℤ} (hlj : l = j) (hjk : j = k)
    (x : reducedHC F₂ (thomStage n).space j)
    (a : HCR F₂ (pointPair (thomStage n)) k)
    (y : HCR F₂ (ThomIso.Specs.thomPair B m) j)
    (t : HCR F₂ (bundlePair B) l)
    (ha : pointPairToReduced (thomStage n) k a = degreeCast (thomStage n) hjk x)
    (hx : (reducedCohomologyFunctor F₂ j).map (TopCat.ofHom ⟨e, e.continuous⟩).op x =
      ThomIso.Specs.thomPairToReduced B m j y)
    (hy : relativePullback F₂ (ThomIso.Specs.collapse B m) j y =
      relativePullback F₂ (diskInclusion B m) j
        (cast (congrArg (fun i : ℤ => ↥(HCR F₂ (bundlePair B) i)) hlj) t)) :
    relativePullback F₂ (universalDiskCollapse n) k a =
      relativePullback F₂ ((diskPairIso B m g hg).inv ≫ diskInclusion B m) k
        (cast (congrArg (fun i : ℤ => ↥(HCR F₂ (bundlePair B) i)) (hlj.trans hjk)) t) := by
  subst j
  subst k
  apply inversePairPullback
  apply transportDiskClass B m g e hg he hge _ a y
  · have ha' : pointPairToReduced (thomStage n) l a = x := by simpa [degreeCast] using ha
    rw [ha']
    exact hx
  · exact hy

variable {κ : Type} {W : BO (n + 1) → Type}
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) W)]

set_option maxHeartbeats 900000 in
private theorem reflectedDiskDiagram
    (B : RealBundleAtlas n ι V) (D : RealBundleAtlas (n + 1) κ W)
    (m : ThomIso.Specs.FiberNorm B) (l : ThomIso.Specs.FiberNorm D)
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (h : ThomIso.Specs.Disk D l ≃ₜ UniversalDisk (n + 1))
    (hg : ∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2)
    (hh : ∀ x, universalSquaredLength (n + 1) (h x) = l.length x.val ^ 2)
    {f : C(BO n, BO (n + 1))}
    {lift : ∀ n, C(I × UniversalDisk n, UniversalDisk (n + 1))}
    {pairMap : ∀ n, diskCylinderPair n ⟶ universalDiskPair (n + 1)}
    (hp : PairMapFormula lift pairMap)
    (e : I × ThomIso.Specs.Disk B m ≃ₜ AtlasDiskPullback f D l)
    (E : ℝ × TotalSpace (Euclidean n) V ≃ₜ AtlasTotalPullback f D)
    (he : ∀ p, (e p).val = (p.2.val.proj, h.symm (lift n (p.1, g p.2))))
    (hzero : ∀ p, (p.1 ≠ 0 ∨ p.2.snd ≠ 0) ↔ (E p).val.2.snd ≠ 0)
    (hE : ∀ p, (E ((lineParameter p.1).val, p.2.val)).val =
      ((e p).val.1, (e p).val.2.val)) :
    (Specs.reflectCylinder n ≫ pairMap n) ≫ ((diskPairIso D l h hh).inv ≫ diskInclusion D l) =
      reflectedPrismMap ((diskPairIso B m g hg).inv ≫ diskInclusion B m) ≫
        ((productPairIso B).inv ≫ productToTarget B D E hzero) := by
  apply PairMap.ext
  apply TopCat.ext
  intro p
  let t := unitInterval.symm p.1
  let x := g.symm p.2
  change (h.symm ((pairMap n).map (t, p.2))).val =
    (E ((lineParameter t).val, x.val)).val.2
  rw [hp n (t, p.2)]
  rw [congrArg Prod.snd (hE (t, x)), congrArg (fun q => q.2.val) (he (t, x))]
  change (h.symm (lift n (t, p.2))).val = (h.symm (lift n (t, g (g.symm p.2)))).val
  rw [g.apply_symm_apply]

end Comparison


open Geo0702.Cohomology.Spec (Relative relativePullback pullback relativeExterior)
open ThomIso.Specs (multiply punctured_open diskInclusion)
open MOClasses.ThomStabilization.PrismProduct.Specs (productOpen reflectedPrismMap)
open EulerBundle.Specs (relativeProduct)
open MOCoalgebra.Specs (StableModel degreeCast)
open P202Specs.CupProduct (hPullback)
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

set_option maxHeartbeats 1800000 in
theorem evaluateStabilizedThomPrism_conditional
    (atlasPullback : DiskGeometry.Specs.Expected.diskStabilizationAtlasPullback) :
    Specs.evaluateStabilizedThomPrism_type := by
  intro lift pairMap hLift hPair S n d f hf a
  dsimp only
  intro uRel vRel huRel hvRel c hc hp
  obtain ⟨ι, V, av, mv, tv, B, m, U, g, e, hU, hProj, hLen, hZero, he, hge, hB⟩ :=
    S.thomNormalized n
  let := av
  let := mv
  let := tv
  obtain ⟨κ, W, aw, mw, tw, D, l, T, h, e', hT, hProj', hLen', hZero', he', hge', hD⟩ :=
    S.thomNormalized (n + 1)
  let := aw
  let := mw
  let := tw
  obtain ⟨ed, E, hed, hE, hPuncture, hDisk⟩ := atlasPullback hLift n f hf ι κ V W av aw mv mw tv tw
    B D m l g h ⟨hProj, hLen, hZero⟩ ⟨hProj', hLen', hZero'⟩
  let a₀ := hPullback F₂ (TopCat.ofHom f) d a
  obtain ⟨u, hu, hu'⟩ := hB d a₀
  obtain ⟨v, hv, hv'⟩ := hD d a
  obtain ⟨s, hs⟩ := existsLineGenerator
  let k := n + d
  let G := diskPairIso B m g hLen
  let H := diskPairIso D l h hLen'
  let i := G.inv ≫ diskInclusion B m
  let j := (productPairIso B).inv ≫ productToTarget B D E hPuncture
  let b : Relative F₂ (bundlePair B) (k : ℤ) :=
    cast (congrArg (fun j : ℕ => ↥(Relative F₂ (bundlePair B) (j : ℤ))) (Nat.add_comm d n))
      (multiply B d U a₀)
  let b' : Relative F₂ (bundlePair D) ((k + 1 : ℕ) : ℤ) :=
    cast (congrArg (fun j : ℕ => ↥(Relative F₂ (bundlePair D) (j : ℤ)))
      (by dsimp [k]; omega : d + (n + 1) = k + 1)) (multiply D d T a)
  have huDisk : relativePullback F₂ (universalDiskCollapse n) k uRel =
      relativePullback F₂ i k b :=
    transportCupCoordinate B m g e hLen he hge (by omega) (Nat.cast_add n d).symm
      (S.thom n d a₀) uRel u (multiply B d U a₀) huRel hu' hu
  have hvDisk : relativePullback F₂ (universalDiskCollapse (n + 1)) (k + 1 : ℕ) vRel =
      relativePullback F₂ (H.inv ≫ diskInclusion D l) (k + 1 : ℕ) b' :=
    transportCupCoordinate D l h e' hLen' he' hge' (by omega) (by dsimp [k]; omega)
      (S.thom (n + 1) d a) vRel v (multiply D d T a) hvRel hv' hv
  let w : Relative F₂ (diskCylinderPair n) ((k + 1 : ℕ) : ℤ) :=
    relativePullback F₂ (pairMap n ≫ universalDiskCollapse (n + 1)) (k + 1 : ℕ) vRel
  have hw : relativePullback F₂ (Specs.reflectCylinder n) (k + 1 : ℕ) w =
      relativePullback F₂ (reflectedPrismMap i) (k + 1 : ℕ)
        (relativeExterior F₂ relativeProduct (productOpen (bundlePair B) (punctured_open B)) k 1 b s) := by
    have hmap := reflectedDiskDiagram B D m l g h hLen hLen' hPair ed E hed hPuncture hDisk
    change relativePullback F₂ (Specs.reflectCylinder n) (k + 1 : ℕ)
      (relativePullback F₂ (pairMap n ≫ universalDiskCollapse (n + 1)) (k + 1 : ℕ) vRel) = _
    rw [← relativePullback_comp F₂ (pairMap n), hvDisk,
      relativePullback_comp F₂ (Specs.reflectCylinder n), relativePullback_comp F₂,
      hmap, ← relativePullback_comp F₂]
    exact congrArg (relativePullback F₂ (reflectedPrismMap i) (k + 1 : ℕ))
      (stabilizedCupProduct B D E hE hPuncture U T hU hT s hs d k (Nat.add_comm d n) a)
  have hEval := evaluatePrismFromProduct n k i (punctured_open B) b s hs w hw c hc hp
  change _ = relativeKronecker F₂ (universalDiskPair n) k
    (relativePullback F₂ (universalDiskCollapse n) k uRel) _
  rw [huDisk]
  exact hEval

end JointGeometry.MOCoalgebra.AtlasPrismProduct

theorem _root_.«JointGeometry».«MOCoalgebra».«AtlasPrismProduct».«evaluateStabilizedThomPrism» : _root_.«JointGeometry».«MOCoalgebra».«AtlasPrismProduct».«Specs».«evaluateStabilizedThomPrism_type» :=
  @_root_.«JointGeometry».«MOCoalgebra».«AtlasPrismProduct».«evaluateStabilizedThomPrism_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«DiskGeometry».«diskStabilizationAtlasPullback»)

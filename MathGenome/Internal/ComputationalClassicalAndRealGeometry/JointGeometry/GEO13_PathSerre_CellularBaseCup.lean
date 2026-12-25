import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_CellularBaseCup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite Set
open AdvancedHomologicalAlgebra FilteredPage FiniteFiltrationConvergence

universe u

namespace JointGeometry.PathSerre

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open SkeletalSpecs (baseFiltration skeletalFiltration skeletalLayerComparison)
open CellularBaseCupSpecs
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open Top03Specs.HomologyCrossProduct (unionPair)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem baseClosedSurjective_conditional :
    CellularBaseCupSpecs.Expected.baseClosedSurjective.{u} := by
  intro B p
  let F := baseFiltration B
  have ht : cohomologyPiece F p p = ⊤ := by
    change cohomologyPiece (skeletalFiltration (𝟙 B.space)) p p = ⊤
    rw [cohomologyPiece_skeletal]
    let j := restrictTotal (𝟙 B.space) p p
    change kernelSubobject j = ⊤
    have hz := baseStage_cohomology_isZero B p p le_rfl
    rw [hz.eq_of_tgt j 0, kernelSubobject_zero]
  have : IsIso (cohomologyPiece F p p).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).mpr ht
  exact (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi (closedClass F p p ≫ (cohomologyPiece F p p).arrow)))

private theorem productStage_subset_relativeFaces {B : BasedCW.{u}} {X : TopCat.{u}}
    (f : X ⟶ B.space) (p s : ℕ) :
    ProductDiagonalSpecs.productStage f (p+s) ⊆
      (stageSet f p ×ˢ Set.univ) ∪ (Set.univ ×ˢ stageSet f s) := by
  intro z hz
  simp only [ProductDiagonalSpecs.productStage, Set.mem_iUnion] at hz
  obtain ⟨i, j, hij, hzi, hzj⟩ := hz
  by_cases h : i+1 ≤ p
  · exact Or.inl ⟨skeletonBelow_mono B h hzi, Set.mem_univ _⟩
  · have h' : j+1 ≤ s := by omega
    exact Or.inr ⟨Set.mem_univ _, skeletonBelow_mono B h' hzj⟩

/-- The given cellular diagonal as a map to the pair of exterior faces. -/
def baseDiagonalRelativePair (B : BasedCW.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace))
    (hδ : ProductProbeSpecs.BaseStagePreserving B δ) (p s : ℕ) :
    boundaryPair B.toBasedSpace (skeletonBelow B (p+s)) ⟶
      unionPair (boundaryPair B.toBasedSpace (skeletonBelow B p))
        (boundaryPair B.toBasedSpace (skeletonBelow B s)) where
  map := TopCat.ofHom δ
  mapsTo z hz := by
    have h := productStage_subset_relativeFaces (𝟙 B.space) p s (hδ (p+s) hz)
    exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)


open scoped TensorProduct

open P202Specs.RelativeCupProduct (relativePullback forget)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct)
open Top03.Products.Expected (productPairMap)

open private relativePullbackEquiv from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
open private forget_pullback from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct

private abbrev basePair (B : BasedCW.{u}) (p : ℕ) :=
  boundaryPair B.toBasedSpace (skeletonBelow B p)

open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem openBasePair (B : BasedCW.{u}) (p : ℕ) :
    ∃ W : Set B.toBasedSpace, IsOpen W ∧
      P202.Cellular.StrongDeformationRetracts (skeletonBelow B p) W := by
  let := JointGeometry.SpaceCofibers.cwStructure B
  let A := P202.Homology.CellLocalization.skeletalSubcomplex B.toBasedSpace p
  have h := P202.Topology.subcomplexNeighborhood A
  simpa only [A, P202.Homology.CellLocalization.skeletalSubcomplex_carrier,
    skeletonLT_eq B p, skeletonBelow] using h

private abbrev enlarge {P : Pair.{u}} {W : Set P.space} (h : P.subspace ⊆ W) :
    P ⟶ (⟨P.space, W⟩ : Pair.{u}) :=
  ⟨𝟙 _, h⟩

/-- The relative cup on the union of the closed faces, obtained by restriction
from open SDR neighborhoods. Its absolute image and ordered cross evaluations
are independent of the neighborhoods. -/
private theorem closedFaceCross (P Q : Pair.{u}) (p s : ℕ)
    (W : Set P.space) (V : Set Q.space) (hW : IsOpen W) (hV : IsOpen V)
    (hP : P202.Cellular.StrongDeformationRetracts P.subspace W)
    (hQ : P202.Cellular.StrongDeformationRetracts Q.subspace V)
    (a : HCR F₂ P p) (b : HCR F₂ Q s) :
    ∃ e : HCR F₂ (unionPair P Q) (↑(p+s) : ℤ),
      forget F₂ (unionPair P Q) (p+s) e =
        cohomologyCross F₂ P.space Q.space p s (forget F₂ P p a) (forget F₂ Q s b) ∧
      ∀ v : HR F₂ P p, ∀ w : HR F₂ Q s,
        relativeKronecker F₂ _ _ e (homologyCrossProduct F₂ P Q p s (v ⊗ₜ[F₂] w)) =
          relativeKronecker F₂ P p a v * relativeKronecker F₂ Q s b w := by
  let P' : Pair.{u} := ⟨P.space, W⟩
  let Q' : Pair.{u} := ⟨Q.space, V⟩
  let f : P ⟶ P' := enlarge hP.1
  let g : Q ⟶ Q' := enlarge hQ.1
  let ef := relativePullbackEquiv F₂ f p (P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ P W hP p)
  let eg := relativePullbackEquiv F₂ g s (P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ Q V hQ s)
  let a' := ef.symm a
  let b' := eg.symm b
  have ha : relativePullback F₂ f p a' = a := ef.apply_symm_apply a
  have hb : relativePullback F₂ g s b' = b := eg.apply_symm_apply b
  let J := (productPairMap f g).unionMap
  let e' := Top03Specs.CohomologyCrossProduct.product F₂ P' Q' hW hV p s (a' ⊗ₜ[F₂] b')
  refine ⟨relativePullback F₂ J (p+s) e', ?_, ?_⟩
  · have hf : forget F₂ P p a = forget F₂ P' p a' := by
      rw [← ha]
      refine (forget_pullback F₂ f p a').trans ?_
      change ((cohomologyFunctor F₂ p).map (𝟙 (op P.space))) _ = _
      exact congrArg (fun m : HC F₂ _ _ ⟶ HC F₂ _ _ => m _) ((cohomologyFunctor F₂ _).map_id _)
    have hg : forget F₂ Q s b = forget F₂ Q' s b' := by
      rw [← hb]
      refine (forget_pullback F₂ g s b').trans ?_
      change ((cohomologyFunctor F₂ s).map (𝟙 (op Q.space))) _ = _
      exact congrArg (fun m : HC F₂ _ _ ⟶ HC F₂ _ _ => m _) ((cohomologyFunctor F₂ _).map_id _)
    refine (forget_pullback F₂ J (p+s) e').trans ?_
    rw [hf, hg]
    have hJ : J.map = 𝟙 _ := TopCat.ext (fun _ => rfl)
    change ((cohomologyFunctor F₂ (↑(p+s) : ℤ)).map J.map.op) _ = _
    erw [hJ, op_id]
    refine (congrArg (fun m : HC F₂ _ _ ⟶ HC F₂ _ _ => m _)
      ((cohomologyFunctor F₂ _).map_id _)).trans ?_
    change forget F₂ (unionPair P' Q') (p+s) e' = _
    exact Top03.Products.cohomologyCrossProduct_absolute F₂ P' Q' hW hV p s a' b'
      ((Top03Specs.AbsoluteProductAlgebra.cupRing F₂).ring _)
  · intro v w
    let F := relativeHomologyFunctor F₂ (↑(p+s) : ℤ)
    have hcross := LinearMap.congr_fun
      (Top03.Products.homologyCrossProduct_natural F₂ f g p s) (v ⊗ₜ[F₂] w)
    change F.map J (homologyCrossProduct F₂ P Q p s (v ⊗ₜ[F₂] w)) =
      homologyCrossProduct F₂ P' Q' p s
        (TensorProduct.map ((relativeHomologyFunctor F₂ p).map f).hom
          ((relativeHomologyFunctor F₂ s).map g).hom (v ⊗ₜ[F₂] w)) at hcross
    rw [TensorProduct.map_tmul] at hcross
    change relativeKronecker F₂ _ _ (((relativeCohomologyFunctor F₂ _).map J.op) e') _ = _
    refine (JointGeometry.CohomologyRing.evaluationNaturality.2 J _ e' _).trans ?_
    rw [hcross]
    refine (Top03.Products.relativeExternalProducts.pairing.matching F₂ P' Q'
      hW hV p s a' b' _ _).trans ?_
    exact congrArg₂ (· * ·)
      ((JointGeometry.CohomologyRing.evaluationNaturality.2 f p a' v).symm.trans
        (congrArg (fun t => relativeKronecker F₂ _ _ t v) ha))
      ((JointGeometry.CohomologyRing.evaluationNaturality.2 g s b' w).symm.trans
        (congrArg (fun t => relativeKronecker F₂ _ _ t w) hb))

open private stepIso stepIso_comm layerDesc layerDesc_projection stageComparisonSecond
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_SkeletalPages

private def baseLayerInclusion (B : BasedCW.{u}) (p : ℕ) :
    layer (𝟙 B.space) p ⟶ basePair B p :=
  P202Specs.RelativeFundamentalClass.Triple.tripleInclusion
    (stageSet (𝟙 B.space) p) (stageSet (𝟙 B.space) (p+1))

private def closedToStepCycles (B : BasedCW.{u}) (p : ℕ) :
    ClosedBase B p ⟶ ((baseFiltration B).step p).cycles p :=
  let F := baseFiltration B
  (F.step p).liftCycles (Subobject.ofLE _ _ inf_le_left) ((p : ℤ)+1)
    (by simp) (closed_step_d F p p)

private theorem closedToStepCycles_epi (B : BasedCW.{u}) (p : ℕ) :
    Epi (closedToStepCycles B p) := by
  let F := baseFiltration B
  let K := JointGeometry.PathSerre.Specs.Cochains B.space
  let C := (F.step p).cycles p
  let i : C ⟶ (F.step p).X p := (F.step p).iCycles p
  let j : (F.step p).X p ⟶ K.X p := (F.inclusion p).f p
  have h : (i ≫ j) ≫ K.d p ((p : ℤ)+1) = 0 := by
    change (i ≫ (F.inclusion p).f _) ≫ K.d _ _ = 0
    calc
      _ = i ≫ ((F.inclusion p).f p ≫ K.d p ((p : ℤ)+1)) := Category.assoc _ _ _
      _ = i ≫ ((F.step p).d p ((p : ℤ)+1) ≫ (F.inclusion p).f ((p : ℤ)+1)) :=
        congrArg (fun m => i ≫ m) ((F.inclusion p).comm p ((p : ℤ)+1))
      _ = 0 := by simp [i, ← Category.assoc]
  have hf : (closed F p p).Factors (i ≫ j) := by
    apply (Subobject.inf_factors (i ≫ j)).mpr
    exact ⟨Subobject.factors_comp_arrow i, kernelSubobject_factors _ _ h⟩
  let r := (closed F p p).factorThru (i ≫ j) hf
  have hr : r ≫ closedToStepCycles B p = 𝟙 C := by
    apply (cancel_mono (i ≫ j)).mp
    simp only [Category.assoc, Category.id_comp]
    have he : closedToStepCycles B p ≫ i ≫ j = (closed F p p).arrow := by
      rw [← Category.assoc]
      change (F.step p).liftCycles _ ((p : ℤ)+1) (by simp) (closed_step_d F p p) ≫
        (F.step p).iCycles p ≫ j = _
      rw [← Category.assoc, HomologicalComplex.liftCycles_i]
      change Subobject.ofLE _ _ (inf_le_left : closed F p p ≤ F.piece p p) ≫
        (F.piece p p).arrow = _
      exact Subobject.ofLE_arrow (inf_le_left : closed F p p ≤ F.piece p p)
    rw [he]
    exact Subobject.factorThru_arrow _ _ _
  constructor
  intro Z g h e
  simpa only [← Category.assoc, hr, Category.id_comp] using
    congrArg (fun k => r ≫ k) e

private def baseRelativeClass (B : BasedCW.{u}) (p : ℕ) :
    ClosedBase B p ⟶ HCR F₂ (basePair B p) p :=
  closedToStepCycles B p ≫ ((baseFiltration B).step p).homologyπ p ≫
    HomologicalComplex.homologyMap (stepIso (𝟙 B.space) (p : ℤ)).hom p

private theorem baseRelativeClass_surjective (B : BasedCW.{u}) (p : ℕ) :
    Function.Surjective (baseRelativeClass B p) := by
  have := closedToStepCycles_epi B p
  apply (ModuleCat.epi_iff_surjective _).mp
  unfold baseRelativeClass
  infer_instance

private theorem baseRelativeClass_forget (B : BasedCW.{u}) (p : ℕ) (x : ClosedBase B p) :
    forget F₂ (basePair B p) p (baseRelativeClass B p x) = totalClass B p x := by
  let F := baseFiltration B
  have h := stepIso_comm (𝟙 B.space) (p : ℤ)
  change ((baseRelativeClass B p ≫ HomologicalComplex.homologyMap
    (P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ (basePair B p)) p) x) = _
  apply congrArg (fun m : ClosedBase B p ⟶ HC F₂ B.space p => m x)
  change (closedToStepCycles B p ≫ (F.step p).homologyπ p ≫
    HomologicalComplex.homologyMap (stepIso (𝟙 B.space) (p : ℤ)).hom p) ≫
    HomologicalComplex.homologyMap (P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂
      (basePair B p)) p = totalClass B p
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp]
  erw [h]
  simp only [totalClass, closedClass, closedToStepCycles, F, Category.assoc,
    imageSubobject_arrow_comp]

private theorem baseRelativeClass_layer (B : BasedCW.{u}) (p : ℕ) (x : ClosedBase B p) :
    relativePullback F₂ (baseLayerInclusion B p) p (baseRelativeClass B p x) =
      layerClass B p x := by
  let F := baseFiltration B
  change ((baseRelativeClass B p ≫ (relativeCohomologyFunctor F₂ p).map
    (baseLayerInclusion B p).op) x) = _
  apply congrArg (fun m : ClosedBase B p ⟶ HCR F₂ (layer (𝟙 B.space) p) p => m x)
  change (closedToStepCycles B p ≫ (F.step p).homologyπ p ≫
    HomologicalComplex.homologyMap (stepIso (𝟙 B.space) (p : ℤ)).hom p) ≫
      HomologicalComplex.homologyMap (stageComparisonSecond (𝟙 B.space) p) p = _
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp]
  change _ = closedToStepCycles B p ≫ (F.step p).homologyπ p ≫
    HomologicalComplex.homologyMap (F.projection p ≫ layerDesc (𝟙 B.space) p) p
  erw [layerDesc_projection]

open ProductProbeSpecs (baseProductLayer baseRectangleMap baseRectangleClass
  ProductBasis BaseStagePreserving baseLayerMap DiskGenerators)
open ProductDiagonalSpecs (baseProductStage diagonal)

private def baseProductToFaces (B : BasedCW.{u}) (n p s : ℕ) (hn : n ≤ p+s) :
    baseProductLayer B n ⟶ unionPair (basePair B p) (basePair B s) := by
  refine ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, ?_⟩
  intro z hz
  change z.val ∈ baseProductStage B n at hz
  have hm : z.val ∈ ProductDiagonalSpecs.productStage (𝟙 B.space) (p+s) := by
    simp only [baseProductStage, ProductDiagonalSpecs.productStage, mem_iUnion] at hz ⊢
    obtain ⟨i, j, hij, hz⟩ := hz
    exact ⟨i, j, by omega, hz⟩
  have h := productStage_subset_relativeFaces (𝟙 B.space) p s hm
  exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

private theorem baseDiagonal_layer_square (B : BasedCW.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace))
    (hδ : BaseStagePreserving B δ) (p s : ℕ) :
    baseLayerMap B δ hδ (p+s) ≫ baseProductToFaces B (p+s) p s le_rfl =
      baseLayerInclusion B (p+s) ≫ baseDiagonalRelativePair B δ hδ p s := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  rfl

private theorem matchingRectangle_square (B : BasedCW.{u}) (p s : ℕ) :
    baseRectangleMap B p s ≫ baseProductToFaces B (p+s) p s le_rfl =
      (productPairMap (baseLayerInclusion B p) (baseLayerInclusion B s)).unionMap := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  rfl

private theorem factorThroughFullPair_zero {P Q : Pair.{u}}
    (f : P ⟶ Q) (hf : ∀ x, f.map x ∈ Q.subspace) (n : ℕ) (a : HCR F₂ Q n) :
    relativePullback F₂ f n a = 0 := by
  -- Use the full pair of the source, on which the map to Q is defined everywhere.
  let S : Pair.{u} := ⟨P.space, Set.univ⟩
  let i : P ⟶ S := ⟨𝟙 _, fun _ _ => Set.mem_univ _⟩
  let j : S ⟶ Q := ⟨f.map, fun x _ => hf x⟩
  have he : i ≫ j = f := P202Specs.RelativeSingularChains.PairMap.ext _ _ (by change 𝟙 P.space ≫ f.map = f.map; exact Category.id_comp _)
  have hz : IsZero (HCR F₂ S n) := P202.TransverseThomProduct.fullPair_cohomology F₂ P.space n
  have h0 : relativePullback F₂ j n a = 0 := by
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
  change ((relativeCohomologyFunctor F₂ n).map f.op) a = 0
  rw [← he, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  change relativePullback F₂ i n (relativePullback F₂ j n a) = 0
  rw [h0, map_zero]

private theorem productCell_cast_val (B : BasedCW.{u}) {n m : ℕ} (h : n = m)
    (d : RelativeShuffleSpecs.ProductCell B n) :
    ((h ▸ d : RelativeShuffleSpecs.ProductCell B m)).val = d.val := by
  cases h
  rfl

set_option maxHeartbeats 650000 in
private theorem baseRectangle_evaluation (B : BasedCW.{u}) (g : DiskGenerators B)
    (p s : ℕ) (x : ClosedBase B p) (y : ClosedBase B s)
    (n : ℕ) (hn : n = p+s)
    (e : HCR F₂ (unionPair (basePair B p) (basePair B s)) n)
    (he : ∀ v : HR F₂ (basePair B p) p, ∀ w : HR F₂ (basePair B s) s,
      relativeKronecker F₂ _ _ (hn ▸ e)
          (homologyCrossProduct F₂ _ _ p s (v ⊗ₜ[F₂] w)) =
        relativeKronecker F₂ _ _ (baseRelativeClass B p x) v *
          relativeKronecker F₂ _ _ (baseRelativeClass B s y) w)
    (d : RelativeShuffleSpecs.ProductCell B n) :
    relativeKronecker F₂ _ _ (relativePullback F₂ (baseProductToFaces B n p s hn.le) n e)
      (baseRectangleClass B g n d) =
      rectangleValue B p s (cellValue B g p x) (cellValue B g s y) (hn ▸ d) := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,hij⟩ := d
  change i+j=n at hij
  cases hij
  let P := layer (𝟙 B.space) i
  let Q := layer (𝟙 B.space) j
  let v := (relativeHomologyFunctor F₂ i).map (characteristic B i c) (g i)
  let w := (relativeHomologyFunctor F₂ j).map (characteristic B j d) (g j)
  let f := baseProductToFaces B (i+j) p s hn.le
  let R := baseRectangleMap B i j
  let H := relativeHomologyFunctor F₂ (↑(i+j) : ℤ)
  have hev :
      relativeKronecker F₂ _ _ (relativePullback F₂ f (i+j) e)
        (baseRectangleClass B g (i+j) ⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩) =
      relativeKronecker F₂ _ _ (relativePullback F₂ (R ≫ f) (i+j) e)
        (homologyCrossProduct F₂ P Q i j (v ⊗ₜ[F₂] w)) := by
    refine (JointGeometry.CohomologyRing.evaluationNaturality.2 f _ e _).trans ?_
    refine Eq.trans ?_ (JointGeometry.CohomologyRing.evaluationNaturality.2 (R ≫ f)
      _ e _).symm
    change relativeKronecker F₂ _ _ e (H.map f (H.map R _)) = _
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
  refine hev.trans ?_
  by_cases hi : i = p
  · have hj : j = s := by omega
    subst i
    subst j
    change relativeKronecker F₂ _ _ (relativePullback F₂
      (baseRectangleMap B p s ≫ baseProductToFaces B (p+s) p s le_rfl) (p+s) e)
        (homologyCrossProduct F₂ _ _ p s (v ⊗ₜ[F₂] w)) = _
    rw [matchingRectangle_square]
    let a := baseLayerInclusion B p
    let b := baseLayerInclusion B s
    refine (JointGeometry.CohomologyRing.evaluationNaturality.2 (productPairMap a b).unionMap
      _ e _).trans ?_
    have hcross := LinearMap.congr_fun
      (Top03.Products.homologyCrossProduct_natural F₂ a b p s) (v ⊗ₜ[F₂] w)
    simp only [LinearMap.comp_apply] at hcross
    erw [hcross, he]
    have ha := (JointGeometry.CohomologyRing.evaluationNaturality.2 a p
      (baseRelativeClass B p x) v).symm
    have hb := (JointGeometry.CohomologyRing.evaluationNaturality.2 b s
      (baseRelativeClass B s y) w).symm
    refine Eq.trans (congrArg₂ (· * ·) ha hb) ?_
    change relativeKronecker F₂ _ _ (relativePullback F₂ a p (baseRelativeClass B p x)) v *
      relativeKronecker F₂ _ _ (relativePullback F₂ b s (baseRelativeClass B s y)) w = _
    calc
      _ = cellValue B g p x c * cellValue B g s y d :=
        congrArg₂ (· * ·)
          (congrArg (fun t => relativeKronecker F₂ _ _ t v) (baseRelativeClass_layer B p x))
          (congrArg (fun t => relativeKronecker F₂ _ _ t w) (baseRelativeClass_layer B s y))
      _ = _ := by
        have hr : hn = rfl := Subsingleton.elim _ _
        cases hr
        simp only [rectangleValue, dite_true]
  · have hm : ∀ z : (unionPair P Q).space, (R ≫ f).map z ∈
        (unionPair (basePair B p) (basePair B s)).subspace := by
      intro z
      by_cases hip : i+1 ≤ p
      · exact Or.inl (skeletonBelow_mono B hip z.1.property)
      · have hjs : j+1 ≤ s := by omega
        exact Or.inr (skeletonBelow_mono B hjs z.2.property)
    erw [factorThroughFullPair_zero (R ≫ f) hm, map_zero, LinearMap.zero_apply]
    have hv := productCell_cast_val B hn
      (⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩ : RelativeShuffleSpecs.ProductCell B (i+j))
    simp only [rectangleValue, hv, dite_eq_right hi]

private theorem diagonalExteriorCup {X : TopCat.{u}} (a b : ℕ)
    (x : HC F₂ X a) (y : HC F₂ X b) :
    P202Specs.CupProduct.hPullback F₂ (TopCat.ofHom (diagonal X)) (a+b)
      (cohomologyCross F₂ X X a b x y) = cup F₂ X a b x y := by
  let Δ : X ⟶ productSpace X X := TopCat.ofHom (diagonal X)
  have hcomp (f : productSpace X X ⟶ X) (hf : Δ ≫ f = 𝟙 X) (n : ℕ) (z : HC F₂ X n) :
      P202Specs.CupProduct.hPullback F₂ Δ n (P202Specs.CupProduct.hPullback F₂ f n z) =
      z := by
    change ((cohomologyFunctor F₂ n).map Δ.op) (((cohomologyFunctor F₂ n).map f.op) z) = z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hf, op_id]
    rw [(cohomologyFunctor F₂ (n : ℤ)).map_id]
    rfl
  exact (P202.CupProduct.represented_product_natural F₂ (P202.CupProduct.hCup F₂)
    (P202.CupProduct.hCup_represents F₂) Δ a b _ _).trans
    (congrArg₂ (fun x y => cup F₂ X a b x y)
      (hcomp (P202Specs.AlexanderWhitney.firstProjection X X) rfl a x)
      (hcomp (P202Specs.AlexanderWhitney.secondProjection X X) rfl b y))

theorem cellularBaseCup_conditional : CellularBaseCupSpecs.Expected.cellularBaseCup.{u} := by
  intro B δ hδ hH g _ p s b hb x y
  obtain ⟨W, hW, hP⟩ := openBasePair B p
  obtain ⟨V, hV, hQ⟩ := openBasePair B s
  obtain ⟨e, he, hmatch⟩ := closedFaceCross (basePair B p) (basePair B s) p s
    W V hW hV hP hQ (baseRelativeClass B p x) (baseRelativeClass B s y)
  let f := baseDiagonalRelativePair B δ hδ p s
  obtain ⟨z,hz⟩ := baseRelativeClass_surjective B (p+s) (relativePullback F₂ f (p+s) e)
  refine ⟨z, ?_, ?_⟩
  · rw [← baseRelativeClass_forget, hz]
    refine (forget_pullback F₂ f (p+s) e).trans ?_
    rw [he, baseRelativeClass_forget, baseRelativeClass_forget]
    obtain ⟨H⟩ := hH
    have H' : TopCat.Homotopy f.map (TopCat.ofHom (diagonal B.space)) := H
    have hh := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 H' (↑(p+s) : ℤ)
    change (cohomologyFunctor F₂ _).map f.map.op =
      (cohomologyFunctor F₂ _).map (TopCat.ofHom (diagonal B.space)).op at hh
    change ((cohomologyFunctor F₂ _).map f.map.op) _ = _
    erw [hh]
    exact diagonalExteriorCup p s _ _
  · let J := baseProductToFaces B (p+s) p s le_rfl
    let K := baseLayerMap B δ hδ (p+s)
    let L := baseLayerInclusion B (p+s)
    let γ := relativePullback F₂ J (p+s) e
    let T := relativeCohomologyFunctor F₂ (↑(p+s) : ℤ)
    have hγ : layerClass B (p+s) z = relativePullback F₂ K (p+s) γ := by
      rw [← baseRelativeClass_layer, hz]
      change T.map L.op (T.map f.op e) = T.map K.op (T.map J.op e)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, baseDiagonal_layer_square]
    let Ψ := relativeKronecker F₂ _ _ γ
    let v := rectangleValue B p s (cellValue B g p x) (cellValue B g s y)
    have hΨ : Ψ = b.constr F₂ v := by
      apply b.ext
      intro d
      rw [Module.Basis.constr_basis, hb]
      exact baseRectangle_evaluation B g p s x y (p+s) rfl e hmatch d
    intro c
    unfold cellValue
    rw [hγ]
    refine (JointGeometry.CohomologyRing.evaluationNaturality.2 K _ γ _).trans ?_
    let F := relativeHomologyFunctor F₂ (↑(p+s) : ℤ)
    change Ψ (F.map K (F.map (characteristic B (p+s) c) (g (p+s)))) =
      (b.repr (F.map (characteristic B (p+s) c ≫ K) (g (p+s)))).sum (fun d a => a * v d)
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hΨ, Module.Basis.constr_apply]
    rfl

end JointGeometry.PathSerre

universe v8_closure_f823bb083114455e_u0
theorem _root_.«JointGeometry».«PathSerre».«baseClosedSurjective» : _root_.«JointGeometry».«PathSerre».«CellularBaseCupSpecs».«Expected».«baseClosedSurjective».{v8_closure_f823bb083114455e_u0} :=
  @_root_.«JointGeometry».«PathSerre».«baseClosedSurjective_conditional».{v8_closure_f823bb083114455e_u0}
theorem _root_.«JointGeometry».«PathSerre».«cellularBaseCup» : _root_.«JointGeometry».«PathSerre».«CellularBaseCupSpecs».«Expected».«cellularBaseCup».{v8_closure_f823bb083114455e_u0} :=
  @_root_.«JointGeometry».«PathSerre».«cellularBaseCup_conditional».{v8_closure_f823bb083114455e_u0}

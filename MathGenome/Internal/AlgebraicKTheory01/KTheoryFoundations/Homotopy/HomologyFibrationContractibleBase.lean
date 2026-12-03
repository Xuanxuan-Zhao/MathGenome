import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.HomologyFibrationContractibleBase
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.NerveMonodromy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.NerveVertexHomology
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.AugmentedDoubleComplexComparison
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

noncomputable section

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.HomologyFibrationContractibleBase

open TopologyModelSpec HomologyFibrationContractibleBaseSpec
open NerveVertexHomologySpec (vertexChains)

/-- Pulling back a simplex preimage along the change of base gives the
preimage of the composite simplex in the original total space. -/
private theorem simplexPreimageMap_baseChange {E B A : SSet.{u}} (p : E ⟶ B) (f : A ⟶ B)
    {m n : SimplexCategory} (a : m ⟶ n) (σ : SSet.stdSimplex.obj n ⟶ A) :
    (pullbackLeftPullbackSndIso p f (SSet.stdSimplex.map a ≫ σ)).hom ≫
        (pullback.congrHom (f₁ := p) rfl (Category.assoc (SSet.stdSimplex.map a) σ f)).hom ≫
        simplexPreimageMap p a (σ ≫ f) =
      simplexPreimageMap (pullback.snd p f) a σ ≫ (pullbackLeftPullbackSndIso p f σ).hom := by
  apply pullback.hom_ext
  · simp [simplexPreimageMap, pullback.map]
  · simp [simplexPreimageMap, pullback.map]

/-- The homology transport condition is preserved by arbitrary base change. -/
theorem homologyTransportBaseChange : HomologyFibrationContractibleBaseSpec.homologyTransportBaseChange.{u} := by
  intro E B A p f hp m n a σ q
  let H := normalizedIntegralHomology.{u} q
  let e := pullbackLeftPullbackSndIso p f σ
  change IsIso (H.map (simplexPreimageMap (pullback.snd p f) a σ))
  have := hp a (σ ≫ f) q
  have hcomp := congrArg H.map (simplexPreimageMap_baseChange p f a σ)
  simp only [Functor.map_comp] at hcomp
  have : IsIso (H.map (simplexPreimageMap (pullback.snd p f) a σ) ≫ H.map e.hom) := by
    rw [← hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map e.hom)

section SimplexPreimageDiagram

set_option backward.isDefEq.respectTransparency false

/-- The category of simplices, with homs lifted to the universe of simplicial sets. -/
abbrev SimplexIndex (B : SSet.{u}) := ULiftHom.{u} B.Elementsᵒᵖ

private def representedSimplex {B : SSet.{u}} (σ : SimplexIndex B) :
    SSet.stdSimplex.obj σ.objDown.unop.obj.unop ⟶ B :=
  SSet.yonedaEquiv.symm σ.objDown.unop.val

private theorem representedSimplex_comp {B : SSet.{u}} {σ τ : SimplexIndex B}
    (a : σ ⟶ τ) :
    SSet.stdSimplex.map a.down.unop.hom.unop ≫ representedSimplex τ = representedSimplex σ :=
  (SSet.yonedaEquiv_symm_naturality_left a.down.unop.hom.unop τ.objDown.unop.val).trans
    (congrArg SSet.yonedaEquiv.symm a.down.unop.map_val)

/-- The diagram of strict preimages indexed by the category of simplices. -/
def simplexPreimages {E B : SSet.{u}} (p : E ⟶ B) : SimplexIndex B ⥤ SSet.{u} where
  obj σ := pullback p (representedSimplex σ)
  map a := pullback.map _ _ _ _ (𝟙 E) (SSet.stdSimplex.map a.down.unop.hom.unop) (𝟙 B)
    (by simp) (by simpa using (representedSimplex_comp a).symm)
  map_id σ := by
    apply pullback.hom_ext
    · simp [pullback.map]
    · simp only [pullback.map, Category.id_comp, pullback.lift_snd, Category.comp_id]
      change _ ≫ SSet.stdSimplex.map (𝟙 σ.objDown.unop.obj.unop) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp a b := by
    apply pullback.hom_ext
    · simp [pullback.map]
    · simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
        ← Functor.map_comp]
      rfl

private theorem simplexPreimages_map_fst {E B : SSet.{u}} (p : E ⟶ B)
    {σ τ : SimplexIndex B} (a : σ ⟶ τ) :
    (simplexPreimages p).map a ≫ pullback.fst p (representedSimplex τ) =
      pullback.fst p (representedSimplex σ) := by
  simp [simplexPreimages, pullback.map]

private theorem simplexPreimages_map_snd {E B : SSet.{u}} (p : E ⟶ B)
    {σ τ : SimplexIndex B} (a : σ ⟶ τ) :
    (simplexPreimages p).map a ≫ pullback.snd p (representedSimplex τ) =
      pullback.snd p (representedSimplex σ) ≫ SSet.stdSimplex.map a.down.unop.hom.unop := by
  simp [simplexPreimages, pullback.map]

/-- For a map with homology transport, every arrow of the simplex-preimage
diagram acts by a homology isomorphism. -/
theorem simplexPreimages_homologyIsIso {E B : SSet.{u}} {p : E ⟶ B}
    (hp : HasHomologyTransport p) {σ τ : SimplexIndex B} (a : σ ⟶ τ) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map ((simplexPreimages p).map a)) := by
  let e := pullback.congrHom (f₁ := p) rfl (representedSimplex_comp a).symm
  have ha : (simplexPreimages p).map a =
      e.hom ≫ simplexPreimageMap p a.down.unop.hom.unop (representedSimplex τ) := by
    apply pullback.hom_ext
    · simp [e, simplexPreimageMap, simplexPreimages, pullback.map]
    · simp [e, simplexPreimageMap, simplexPreimages, pullback.map]
  rw [ha, Functor.map_comp]
  have := hp a.down.unop.hom.unop (representedSimplex τ) q
  infer_instance

open HomotopyColimitSpec (simplicialSetReplacement replacementSetSummand replacementSetOperator
  initialArrow)

/-- The augmentation of the simplicial replacement to the constant outer
simplicial object on the total simplicial set. -/
def simplexPreimageAugmentation {E B : SSet.{u}} (p : E ⟶ B) :
    simplicialSetReplacement.{u,u,u} (simplexPreimages p) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj E where
  app n := Sigma.desc fun c ↦ pullback.fst p (representedSimplex c.left)
  naturality n m g := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages p) n) c ≫
      replacementSetOperator.{u,u,u} (simplexPreimages p) g ≫ Sigma.desc _ =
        Sigma.ι _ c ≫ Sigma.desc _ ≫ 𝟙 _
    simp only [replacementSetOperator, Sigma.ι_comp_desc_assoc, Category.assoc,
      Sigma.ι_comp_desc, Category.comp_id]
    exact simplexPreimages_map_fst p (initialArrow g c)

@[reassoc (attr := simp)]
theorem simplexPreimageAugmentation_ι {E B : SSet.{u}} (p : E ⟶ B)
    {n : SimplexCategoryᵒᵖ} (c : (nerve (SimplexIndex B)).obj n) :
    Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages p) n) c ≫
      (simplexPreimageAugmentation p).app n = pullback.fst p (representedSimplex c.left) :=
  Sigma.ι_comp_desc _ _


open private representableSum representableSumLabel representableSumSection
  representableSumContraction nerveLabelMap nerveLabelMap_weakEquivalence
  replacementSliceMap replacementSliceMap_isIso weakEquivalence_of_precomp
  isoHom_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def sliceBase {E B : SSet.{u}} (p : E ⟶ B) (k : SimplexCategoryᵒᵖ)
    (x : E.obj k) : SimplexIndex B :=
  ULiftHom.objUp (op (B.elementsMk k (p.app k x)))

private theorem preimageIsPullbackAt {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) :
    IsPullback ((pullback.fst p (representedSimplex σ)).app k)
      ((pullback.snd p (representedSimplex σ)).app k) (p.app k)
      ((representedSimplex σ).app k) :=
  (IsPullback.of_hasPullback p (representedSimplex σ)).map ((evaluation _ _).obj k)

private theorem sliceChart_exists {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) (x : E.obj k) (a : sliceBase p k x ⟶ σ) :
    ∃ z : ((simplexPreimages p).obj σ).obj k,
      (pullback.fst p (representedSimplex σ)).app k z = x ∧
      (pullback.snd p (representedSimplex σ)).app k z =
        SSet.stdSimplex.objEquiv.symm a.down.unop.hom.unop := by
  apply Types.exists_of_isPullback (preimageIsPullbackAt p k σ)
  exact a.down.unop.map_val.symm

private def sliceChart {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) (x : E.obj k) (a : sliceBase p k x ⟶ σ) :
    ((simplexPreimages p).obj σ).obj k :=
  (sliceChart_exists p k σ x a).choose

private theorem sliceChart_fst {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) (x : E.obj k) (a : sliceBase p k x ⟶ σ) :
    (pullback.fst p (representedSimplex σ)).app k (sliceChart p k σ x a) = x :=
  (sliceChart_exists p k σ x a).choose_spec.1

private theorem sliceChart_snd {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) (x : E.obj k) (a : sliceBase p k x ⟶ σ) :
    (pullback.snd p (representedSimplex σ)).app k (sliceChart p k σ x a) =
      SSet.stdSimplex.objEquiv.symm a.down.unop.hom.unop :=
  (sliceChart_exists p k σ x a).choose_spec.2

private def simplexPreimageSliceEquiv {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) (σ : SimplexIndex B) :
    (representableSum (sliceBase p k)).obj σ ≃ ((simplexPreimages p).obj σ).obj k :=
  Equiv.ofBijective (fun a ↦ sliceChart p k σ a.1 a.2) (by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      change sliceChart p k σ x a = sliceChart p k σ y b at h
      have hx := congrArg ((pullback.fst p (representedSimplex σ)).app k) h
      rw [sliceChart_fst, sliceChart_fst] at hx
      subst y
      have hs := congrArg ((pullback.snd p (representedSimplex σ)).app k) h
      rw [sliceChart_snd, sliceChart_snd] at hs
      have ha : a = b := by
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        apply Functor.Elements.hom_ext
        apply Quiver.Hom.unop_inj
        exact SSet.stdSimplex.objEquiv.symm.injective hs
      exact congrArg (Sigma.mk x) ha
    · intro z
      let x := (pullback.fst p (representedSimplex σ)).app k z
      let t := (pullback.snd p (representedSimplex σ)).app k z
      have ht : B.map (SSet.stdSimplex.objEquiv t).op σ.objDown.unop.val = p.app k x :=
        (ConcreteCategory.congr_hom (preimageIsPullbackAt p k σ).w z).symm
      let a : sliceBase p k x ⟶ σ :=
        ⟨(Functor.Elements.homMk (SSet.stdSimplex.objEquiv t).op ht).op⟩
      refine ⟨⟨x, a⟩, Types.ext_of_isPullback (preimageIsPullbackAt p k σ)
        (sliceChart_fst p k σ x a) ?_⟩
      rw [sliceChart_snd]
      exact SSet.stdSimplex.objEquiv.symm_apply_apply t)

/-- In a fixed simplex degree, the preimage diagram is the sum of one
covariant representable per simplex of the total space. -/
private def simplexPreimageSliceIso {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) :
    representableSum (sliceBase p k) ≅ (simplexPreimages p).flip.obj k :=
  NatIso.ofComponents (fun σ ↦ (simplexPreimageSliceEquiv p k σ).toIso) (by
    intro σ τ g
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a⟩
    let z := sliceChart p k σ x a
    change sliceChart p k τ x (a ≫ g) = ((simplexPreimages p).map g).app k z
    apply Types.ext_of_isPullback (preimageIsPullbackAt p k τ)
    · rw [sliceChart_fst]
      exact ((ConcreteCategory.congr_hom
        (congrArg (fun f : (simplexPreimages p).obj σ ⟶ E ↦ f.app k)
          (simplexPreimages_map_fst p g)) z).trans (sliceChart_fst p k σ x a)).symm
    · rw [sliceChart_snd]
      have hs := ConcreteCategory.congr_hom
        (congrArg (fun f : (simplexPreimages p).obj σ ⟶ SSet.stdSimplex.obj τ.objDown.unop.obj.unop ↦
          f.app k) (simplexPreimages_map_snd p g)) z
      change (pullback.snd p (representedSimplex τ)).app k (((simplexPreimages p).map g).app k z) =
        (SSet.stdSimplex.map g.down.unop.hom.unop).app k
          ((pullback.snd p (representedSimplex σ)).app k z) at hs
      rw [hs, sliceChart_snd]
      exact SSet.stdSimplex.objEquiv_symm_comp _ _)


open private flipBisimplicial iteratedRealization iteratedRealizationInterchangeIso
  iteratedRealization_weakEquivalence_of_flipped iteratedRealization_preserves_degreewise_weakEquivalences
  realizeDegreesConstantIso constantRealizationIso weakEquivalence_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def preimageSliceNerveIso {E B : SSet.{u}} (p : E ⟶ B) (k : SimplexCategoryᵒᵖ) :
    nerve (representableSum (sliceBase p k)).Elements ≅
      (flipBisimplicial.obj (simplicialSetReplacement.{u,u,u} (simplexPreimages p))).obj k := by
  let F := simplexPreimages p
  have : IsIso (replacementSliceMap.{u,u,u} F k) := replacementSliceMap_isIso.{u,u,u} F k
  exact nerveFunctor.mapIso (Functor.elementsFunctor.mapIso (simplexPreimageSliceIso p k)) ≪≫
    asIso (replacementSliceMap.{u,u,u} F k)

private theorem preimageSliceNerveIso_comp_augmentation {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) :
    (preimageSliceNerveIso p k).hom ≫ (flipBisimplicial.map (simplexPreimageAugmentation p)).app k =
      nerveLabelMap (representableSumLabel (sliceBase p k)) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro c
  let F := simplexPreimages p
  let e := simplexPreimageSliceIso p k
  let d : (nerve (F.flip.obj k).Elements).obj n := c ⋙ e.hom.mapElements
  let b : (nerve (SimplexIndex B)).obj n := d ⋙ Functor.Elements.π (F.flip.obj k)
  change ((Sigma.ι (replacementSetSummand.{u,u,u} F n) b ≫
    (simplexPreimageAugmentation p).app n).app k) d.left.val = c.left.val.1
  rw [simplexPreimageAugmentation_ι]
  exact sliceChart_fst p k c.left.obj c.left.val.1 c.left.val.2

private theorem simplexPreimageAugmentation_onSlices {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (realization.map ((flipBisimplicial.map (simplexPreimageAugmentation p)).app k)).hom := by
  let j := preimageSliceNerveIso p k
  apply weakEquivalence_of_precomp (realization.map j.hom) _ (isoHom_isWeakEquivalence (realization.mapIso j))
  rw [← realization.map_comp, preimageSliceNerveIso_comp_augmentation]
  let base := sliceBase p k
  exact nerveLabelMap_weakEquivalence (representableSumLabel base) (representableSumSection base)
    (fun _ ↦ rfl) (representableSumContraction base)

/-- The augmented geometric simplicial replacement computes the total space
up to weak homotopy equivalence. -/
theorem simplexPreimageRealizedAugmentation_weakEquivalence {E B : SSet.{u}} (p : E ⟶ B) :
    IsWeakEquivalence
      (iteratedRealization.map (simplexPreimageAugmentation p) ≫
        (HomotopyColimitSpec.realizeSimplicialSpace.mapIso (realizeDegreesConstantIso E) ≪≫
          (constantRealizationIso (realization.obj E)).symm).hom).hom := by
  apply weakEquivalence_comp
  · apply iteratedRealization_weakEquivalence_of_flipped
      iteratedRealization_preserves_degreewise_weakEquivalences iteratedRealizationInterchangeIso
    exact simplexPreimageAugmentation_onSlices p
  · apply isoHom_isWeakEquivalence


/-- The stage inclusion in the simplicial replacement, using the constant
string at the specified simplex of the base. -/
def simplexPreimageStage {E B : SSet.{u}} (p : E ⟶ B) (σ : SimplexIndex B) :
    (Functor.const SimplexCategoryᵒᵖ).obj ((simplexPreimages p).obj σ) ⟶
      simplicialSetReplacement.{u,u,u} (simplexPreimages p) where
  app n := Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages p) n)
    ((Functor.const (Fin (n.unop.len + 1))).obj σ)
  naturality n m g := by
    change 𝟙 _ ≫ _ = Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages p) n)
      ((Functor.const (Fin (n.unop.len + 1))).obj σ) ≫
        replacementSetOperator.{u,u,u} (simplexPreimages p) g
    rw [Category.id_comp, replacementSetOperator, Sigma.ι_comp_desc]
    change _ = (simplexPreimages p).map (𝟙 σ) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    congr 1

theorem simplexPreimageStage_augmentsToProjection {E B : SSet.{u}} (p : E ⟶ B)
    (σ : SimplexIndex B) :
    simplexPreimageStage p σ ≫ simplexPreimageAugmentation p =
      (Functor.const SimplexCategoryᵒᵖ).map (pullback.fst p (representedSimplex σ)) := by
  ext n : 1
  exact simplexPreimageAugmentation_ι p ((Functor.const (Fin (n.unop.len + 1))).obj σ)

open private realizedConstantToDiscrete discreteRealizationIso
  homotopyEquivalence_isWeakEquivalence topologicalSimplex_contractible
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def preimageReplacementToIndex {E B : SSet.{u}} (p : E ⟶ B) :
    simplicialSetReplacement.{u,u,u} (simplexPreimages p) ⟶
      nerve (SimplexIndex B) ⋙ Functor.const SimplexCategoryᵒᵖ where
  app n := Sigma.desc fun c ↦ { app := fun _ ↦ ↾fun _ ↦ c }
  naturality n m g := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages p) n) c ≫
      replacementSetOperator.{u,u,u} (simplexPreimages p) g ≫ Sigma.desc _ =
        Sigma.ι _ c ≫ Sigma.desc _ ≫ _
    simp only [replacementSetOperator, Category.assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    rfl

private def pointSimplexIso : (Δ[0] : SSet.{u}) ≅ (Functor.const SimplexCategoryᵒᵖ).obj (PUnit : Type u) :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)

private def simplexPointCoproductIso (I : Type u) :
    (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ≅ (Functor.const SimplexCategoryᵒᵖ).obj I :=
  Limits.Sigma.mapIso (fun _ : I ↦ pointSimplexIso) ≪≫
    (PreservesCoproduct.iso (Functor.const SimplexCategoryᵒᵖ)
      (fun _ : I ↦ (PUnit : Type u))).symm ≪≫
    (Functor.const SimplexCategoryᵒᵖ).mapIso
      (Types.coproductIso (fun _ : I ↦ (PUnit : Type u)) ≪≫ (Equiv.sigmaPUnit I).toIso)

private theorem simplexPointCoproductIso_ι (I : Type u) (i : I) :
    Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ (simplexPointCoproductIso I).hom =
      { app := fun _ ↦ ↾fun _ ↦ i } := by
  unfold simplexPointCoproductIso
  simp only [Iso.trans_hom, Iso.symm_hom, Limits.Sigma.ι_mapIso_hom_assoc,
    PreservesCoproduct.inv_hom, sigmaComparison, Sigma.ι_comp_desc_assoc]
  ext k : 1
  apply ConcreteCategory.hom_ext
  intro x
  change ((Types.coproductIso (fun _ : I ↦ (PUnit : Type u))).hom
    (Sigma.ι (fun _ : I ↦ (PUnit : Type u)) i (pointSimplexIso.hom.app k x))).1 = i
  have h := ConcreteCategory.congr_hom (Types.coproductIso_ι_comp_hom
    (fun _ : I ↦ (PUnit : Type u)) i) (pointSimplexIso.hom.app k x)
  exact congrArg Sigma.fst h

private theorem preimageReplacementToIndex_weakOnDegrees (B : SSet.{u})
    (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (realization.map ((preimageReplacementToIndex (𝟙 B)).app n)).hom := by
  let I := (nerve (SimplexIndex B)).obj n
  let t (c : I) := SSet.stdSimplex.isTerminalObj₀.from ((simplexPreimages (𝟙 B)).obj c.left)
  have h : (preimageReplacementToIndex (𝟙 B)).app n =
      Limits.Sigma.map t ≫ (simplexPointCoproductIso I).hom := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (replacementSetSummand.{u,u,u} (simplexPreimages (𝟙 B)) n) c ≫
      Sigma.desc _ = _ ≫ _
    simp only [Sigma.ι_comp_desc, (reassoc_of% Limits.Sigma.ι_map)]
    change _ = t c ≫ Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) c ≫ (simplexPointCoproductIso I).hom
    rw [simplexPointCoproductIso_ι I c]
    rfl
  rw [h, CategoryTheory.Functor.map_comp]
  apply weakEquivalence_comp _ _ (Topology.realizationWeakEquivalenceOfCoproduct t ?_)
    (isoHom_isWeakEquivalence (realization.mapIso (simplexPointCoproductIso I)))
  intro c
  let a := representedSimplex c.left
  let e : (simplexPreimages (𝟙 B)).obj c.left ≅ SSet.stdSimplex.obj c.left.objDown.unop.obj.unop :=
    asIso (pullback.snd (𝟙 B) a)
  have ht : ContractibleSpace (realization.obj (SSet.stdSimplex.obj c.left.objDown.unop.obj.unop)) :=
    (SimplexCategory.toTopHomeo _).contractibleSpace_iff.mpr (topologicalSimplex_contractible _)
  let := (TopCat.homeoOfIso (realization.mapIso e)).contractibleSpace_iff.mpr ht
  obtain ⟨e'⟩ := ContractibleSpace.hequiv
    (realization.obj ((simplexPreimages (𝟙 B)).obj c.left))
    (realization.obj (Δ[0] : SSet.{u}))
  let r := (realization.map (t c)).hom
  have he' : e'.toFun = r := ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  change IsWeakEquivalence r
  rw [← he']
  exact homotopyEquivalence_isWeakEquivalence e'


/-- The simplex category has weakly contractible nerve when the original
simplicial set has weakly contractible realization. -/
theorem simplexIndex_weaklyContractible {B : SSet.{u}} (hB : IsWeaklyContractible B) :
    IsWeaklyContractible (nerve (SimplexIndex B)) := by
  let N := nerve (SimplexIndex B)
  let e := HomotopyColimitSpec.realizeSimplicialSpace.mapIso (realizedConstantToDiscrete N) ≪≫
    discreteRealizationIso N
  let f := iteratedRealization.map (preimageReplacementToIndex (𝟙 B)) ≫ e.hom
  have hf : IsWeakEquivalence f.hom :=
    weakEquivalence_comp _ _
      (iteratedRealization_preserves_degreewise_weakEquivalences _ (preimageReplacementToIndex_weakOnDegrees B))
      (isoHom_isWeakEquivalence e)
  let g := iteratedRealization.map (simplexPreimageAugmentation (𝟙 B)) ≫
    (HomotopyColimitSpec.realizeSimplicialSpace.mapIso (realizeDegreesConstantIso B) ≪≫
      (constantRealizationIso (realization.obj B)).symm).hom
  have hg : IsWeakEquivalence g.hom := simplexPreimageRealizedAugmentation_weakEquivalence (𝟙 B)
  let h : realization.obj B ⟶ TopCat.of (PUnit.{u + 1}) := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let c : realization.obj N ⟶ TopCat.of (PUnit.{u + 1}) := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  change IsWeakEquivalence c.hom
  apply weakEquivalence_of_precomp f c hf
  have heq : f ≫ c = g ≫ h := by
    ext x : 1
    rfl
  rw [heq]
  exact weakEquivalence_comp g h hg hB

/-- The weak contractibility hypothesis gives an actual contraction of
the realized simplicial set by the CW Whitehead theorem. -/
theorem contractibleRealization {B : SSet.{u}} (hB : IsWeaklyContractible B) :
    ContractibleSpace (realization.obj B) := by
  let P := realization.obj (Δ[0] : SSet.{u})
  let f := ContinuousMap.const (realization.obj B) (default : P)
  let e : P ≃ₜ PUnit.{u + 1} :=
    { toEquiv := Equiv.equivPUnit P
      continuous_toFun := continuous_const
      continuous_invFun := continuous_of_discreteTopology }
  have he : P202Specs.Topology.IsWeakHomotopyEquivalence (e : C(P, PUnit.{u + 1})) :=
    P202.Topology.homeomorph_weakHomotopyEquivalence e
  have hf : IsWeakEquivalence f := (Topology.whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_comp f (e : C(P, PUnit.{u + 1})) he
      ((Topology.whiteheadCompatibility _).mp hB))
  obtain ⟨r, hr, hl⟩ := Topology.realizationWhitehead f hf
  exact (show ContinuousMap.HomotopyEquiv (realization.obj B) P from ⟨f, r, hr, hl⟩).contractibleSpace

end SimplexPreimageDiagram


section PreimageChains
open HomotopyColimitSpec (initialArrow)

abbrev IntegralModule := ModuleCat.{u} ℤ

abbrev IntegralChainComplex := ChainComplex (IntegralModule.{u}) ℕ



private abbrev freeIntegralModule := P202Specs.SingularChains.finsuppFunctor.{0,0,u} ℤ ℤ

private abbrev alternatingIntegralChains : SSet.{u} ⥤ IntegralChainComplex.{u} :=
  (SimplicialObject.whiskering _ _).obj freeIntegralModule ⋙ AlgebraicTopology.alternatingFaceMapComplex _

open private nerveLabelSection nerveLabelMap representableSumLabel representableSumSection
  representableSumContraction flipBisimplicial from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private natTransSimplicialCylinder natTransSimplicialCylinder_zero natTransSimplicialCylinder_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

set_option backward.isDefEq.respectTransparency false in
private def alternatingIntegralChains_nerveHomotopy {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (τ : F ⟶ G) :
    Homotopy (alternatingIntegralChains.map (nerveMap F)) (alternatingIntegralChains.map (nerveMap G)) := by
  let H : SSet.Homotopy (nerveMap F) (nerveMap G) :=
    { h := natTransSimplicialCylinder τ
      h₀ := natTransSimplicialCylinder_zero τ
      h₁ := natTransSimplicialCylinder_one τ
      rel := by
        ext n : 1
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨x, hx⟩, t⟩
        exact False.elim hx }
  exact (H.toSimplicialObjectHomotopy.whiskerRight freeIntegralModule).toChainHomotopy

set_option backward.isDefEq.respectTransparency false in
private theorem alternatingIntegralChains_nerveLabel_quasiIso {C A : Type u} [Category.{u} C]
    (P : C ⥤ Discrete A) (Q : Discrete A ⥤ C)
    (section_label : ∀ a, (P.obj (Q.obj (Discrete.mk a))).as = a) (η : P ⋙ Q ⟶ 𝟭 C) :
    QuasiIso (alternatingIntegralChains.map (nerveLabelMap P)) := by
  let a := nerveLabelMap P
  let s := nerveLabelSection Q
  let chains := alternatingIntegralChains.{u}
  have comp_section : a ≫ s = nerveMap (P ⋙ Q) := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro c
    let Dc := c ⋙ P
    let Cc := (Functor.const (Fin (n.unop.len + 1))).obj (P.obj c.left)
    have h : Cc = Dc := by
      refine CategoryTheory.Functor.ext (fun i ↦
        Discrete.ext (Discrete.eq_of_hom (P.map (c.map (homOfLE (Fin.zero_le i)))))) ?_
      intros
      exact Subsingleton.elim _ _
    change (Functor.const (Fin (n.unop.len + 1))).obj (Q.obj (P.obj c.left)) = Dc ⋙ Q
    rw [← h]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (by intros; simp [Cc])
  have section_comp : s ≫ a = 𝟙 _ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro x
    exact section_label x
  have left_comp : chains.map a ≫ chains.map s = chains.map (nerveMap (P ⋙ Q)) := by
    rw [← chains.map_comp, comp_section]
  have right_comp : chains.map s ≫ chains.map a = 𝟙 _ := by
    rw [← chains.map_comp, section_comp, chains.map_id]
  have hId : nerveMap (𝟭 C) = 𝟙 (nerve C) := nerveFunctor.map_id (Cat.of C)
  have H := alternatingIntegralChains_nerveHomotopy η
  change Homotopy (chains.map (nerveMap (P ⋙ Q))) (chains.map (nerveMap (𝟭 C))) at H
  rw [← left_comp, hId, chains.map_id] at H
  exact (show HomotopyEquiv _ _ from ⟨chains.map a, chains.map s, H, Homotopy.ofEq right_comp⟩).quasiIso_hom

/-- At a fixed vertical degree, the augmentation quasi-isomorphism follows
from contraction of the category of elements over each simplex of the total space. -/
theorem simplexPreimageAugmentation_quasiIso_onSlices {E B : SSet.{u}} (p : E ⟶ B)
    (k : SimplexCategoryᵒᵖ) :
    QuasiIso (alternatingIntegralChains.map
      ((flipBisimplicial.map (simplexPreimageAugmentation p)).app k)) := by
  let chains := alternatingIntegralChains.{u}
  let j := preimageSliceNerveIso p k
  have hc : QuasiIso (chains.map (j.hom ≫ (flipBisimplicial.map (simplexPreimageAugmentation p)).app k)) := by
    rw [preimageSliceNerveIso_comp_augmentation p k]
    let b := sliceBase p k
    exact alternatingIntegralChains_nerveLabel_quasiIso (representableSumLabel b)
      (representableSumSection b) (fun _ ↦ rfl) (representableSumContraction b)
  rw [chains.map_comp] at hc
  exact (quasiIso_iff_comp_left _ _).1 hc

/-- In each homology degree the transport diagram factors through the
category of simplices with all arrows inverted. -/
def preimageHomologyOnGroupoid {E B : SSet.{u}} {p : E ⟶ B}
    (hp : HasHomologyTransport p) (q : ℕ) :
    FreeGroupoid (SimplexIndex B) ⥤ IntegralModule.{u} :=
  Localization.lift (W := ⊤) (simplexPreimages p ⋙ normalizedIntegralHomology q)
    (fun _ _ a _ ↦ simplexPreimages_homologyIsIso hp a q) (FreeGroupoid.of _)

private def preimageHomologyOnGroupoidIso {E B : SSet.{u}} {p : E ⟶ B}
    (hp : HasHomologyTransport p) (q : ℕ) :
    FreeGroupoid.of _ ⋙ preimageHomologyOnGroupoid hp q ≅
      simplexPreimages p ⋙ normalizedIntegralHomology q :=
  Localization.fac (W := ⊤) (simplexPreimages p ⋙ normalizedIntegralHomology q)
    (fun _ _ a _ ↦ simplexPreimages_homologyIsIso hp a q) (FreeGroupoid.of _)

/-- If the groupoid of simplex paths has unique arrows, transport
identifies the homology diagram with its value at the chosen simplex. -/
def constantPreimageHomologyIso {E B : SSet.{u}} {p : E ⟶ B}
    (hp : HasHomologyTransport p) (q : ℕ) (σ : SimplexIndex B)
    (paths : ∀ x y : FreeGroupoid (SimplexIndex B), Unique (x ⟶ y)) :
    (Functor.const (SimplexIndex B)).obj
        ((normalizedIntegralHomology q).obj ((simplexPreimages p).obj σ)) ≅
      simplexPreimages p ⋙ normalizedIntegralHomology q := by
  let L := FreeGroupoid.of (SimplexIndex B)
  let G := preimageHomologyOnGroupoid hp q
  let e := preimageHomologyOnGroupoidIso hp q
  let start := L.obj σ
  let I : (Functor.const (SimplexIndex B)).obj (G.obj start) ≅ L ⋙ G :=
    NatIso.ofComponents (fun t ↦ G.mapIso (asIso (paths start (L.obj t)).default)) (by
      intro a b f
      change 𝟙 _ ≫ G.map (paths start (L.obj b)).default =
        G.map (paths start (L.obj a)).default ≫ G.map (L.map f)
      rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
      exact congrArg G.map ((paths start (L.obj b)).uniq _).symm)
  exact (Functor.const (SimplexIndex B)).mapIso (e.app σ).symm ≪≫ I ≪≫ e

private theorem normalizedIntegralChains_preservesColimits :
    PreservesColimits (normalizedIntegralChains.{u}) := by
  let F := P202Specs.SingularChains.finsuppFunctor.{0,0,u} ℤ ℤ
  have lift_single (X : Type u) (M : IntegralModule.{u}) (g : X → M) (x : X) :
      Finsupp.lift M ℤ X g (Finsupp.single x 1) = g x := by
    rw [Finsupp.lift_apply, Finsupp.sum_single_index]
    · exact @MulAction.one_smul ℤ M _ M.isModule.toMulAction (g x)
    · exact @Module.zero_smul ℤ M _ _ M.isModule (g x)
  let h (X : Type u) (M : IntegralModule.{u}) :
      (F.obj X ⟶ M) ≃ (X ⟶ (forget IntegralModule.{u}).obj M) :=
    { toFun := fun f ↦ ↾fun x ↦ f (Finsupp.single x 1)
      invFun := fun g ↦ ModuleCat.ofHom (Finsupp.lift M ℤ X g)
      left_inv := by
        intro f
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'
        intro x
        apply LinearMap.ext_ring
        exact lift_single X M (fun x ↦ f (Finsupp.single x 1)) x
      right_inv := by
        intro g
        apply ConcreteCategory.hom_ext
        intro x
        exact lift_single X M g x }
  have adj : F ⊣ forget IntegralModule.{u} :=
    Adjunction.mkOfHomEquiv
      { homEquiv := h
        homEquiv_naturality_left_symm := by
          intro X Y M f g
          apply ModuleCat.hom_ext
          apply Finsupp.lhom_ext'
          intro x
          apply LinearMap.ext_ring
          change (Finsupp.lift M ℤ X (fun x ↦ g (f x))) (Finsupp.single x 1) =
            (Finsupp.lift M ℤ Y g) (Finsupp.mapDomain f (Finsupp.single x 1))
          rw [Finsupp.mapDomain_single, lift_single, lift_single] }
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  have : (AlgebraicTopology.normalizedMooreComplex (IntegralModule.{u})).IsEquivalence :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := IntegralModule.{u})).isEquivalence_functor
  unfold normalizedIntegralChains
  infer_instance


open AlgebraicTopology in
/-- Applying alternating face chains to an augmented simplicial object
also records the augmentation as an arrow of chain complexes. -/
private def alternatingAugmentationArrow :
    SimplicialObject.Augmented IntegralModule.{u} ⥤ Arrow IntegralChainComplex.{u} where
  obj Z := Arrow.mk (AlternatingFaceMapComplex.ε.app Z)
  map f := Arrow.homMk ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex _).map f)
    ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ _).map f)
    (AlternatingFaceMapComplex.ε.naturality f)
  map_id := by intro Z; ext <;> simp
  map_comp := by intro X Y Z f g; ext <;> simp

private def augmentedPreimageSimplicialSet {E B : SSet.{u}} (p : E ⟶ B) :
    SimplicialObject.Augmented SSet.{u} where
  left := HomotopyColimitSpec.simplicialSetReplacement.{u,u,u} (simplexPreimages p)
  right := E
  hom := simplexPreimageAugmentation p

private abbrev evaluatedNormalizedChains (q : ℕ) :=
  normalizedIntegralChains.{u} ⋙ HomologicalComplex.eval IntegralModule.{u} (ComplexShape.down ℕ) q

private abbrev freeChainsInDegree (q : ℕ) :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋q⦌) ⋙ freeIntegralModule.{u}

open AlgebraicTopology in
private def evaluatedNormalizedRetract (q : ℕ) :
    Retract (evaluatedNormalizedChains.{u} q) (freeChainsInDegree.{u} q) where
  i := Functor.whiskerRight
    (Functor.whiskerLeft ((SimplicialObject.whiskering _ _).obj freeIntegralModule)
      (inclusionOfMooreComplex IntegralModule.{u}))
    (HomologicalComplex.eval IntegralModule.{u} (ComplexShape.down ℕ) q)
  r :=
    { app X := (DoldKan.PInftyToNormalizedMooreComplex (X ⋙ freeIntegralModule)).f q
      naturality := by
        intro X Y f
        exact congrArg (fun h ↦ h.f q)
          (DoldKan.PInftyToNormalizedMooreComplex_naturality (Functor.whiskerRight f freeIntegralModule)) }
  retract := by
    apply NatTrans.ext
    funext X
    exact congrArg (fun h ↦ h.f q)
      (DoldKan.splitMonoInclusionOfMooreComplexMap (X ⋙ freeIntegralModule)).id

private abbrev chainsOfAugmentedPreimage {E B : SSet.{u}} (p : E ⟶ B)
    (F : SSet.{u} ⥤ IntegralModule.{u}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj F).obj (augmentedPreimageSimplicialSet p)

set_option backward.isDefEq.respectTransparency false in
private theorem freePreimageRowAugmentation_quasiIso {E B : SSet.{u}} (p : E ⟶ B) (q : ℕ) :
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
      (chainsOfAugmentedPreimage p (freeChainsInDegree q))) := by
  let Z := chainsOfAugmentedPreimage p (freeChainsInDegree q)
  let Y := SimplicialObject.Augmented.const.obj Z.right
  let β : Z ⟶ Y :=
    { left := Z.hom
      right := 𝟙 _
      w := (Category.comp_id _).trans (Category.comp_id _).symm }
  let C := AlgebraicTopology.alternatingFaceMapComplex IntegralModule.{u}
  have hZ : QuasiIso (C.map β.left) := by
    let a := (flipBisimplicial.map (simplexPreimageAugmentation p)).app (op ⦋q⦌)
    let e := Functor.constComp SimplexCategoryᵒᵖ (E.obj (op ⦋q⦌)) freeIntegralModule
    have hw : β.left = Functor.whiskerRight a freeIntegralModule ≫ e.hom := by
      apply NatTrans.ext
      funext n
      rfl
    rw [hw, CategoryTheory.Functor.map_comp]
    have ha : QuasiIso (C.map (Functor.whiskerRight a freeIntegralModule)) :=
      simplexPreimageAugmentation_quasiIso_onSlices p (op ⦋q⦌)
    exact quasiIso_comp _ _
  have hY : QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app Y) :=
    (SimplicialObject.Augmented.ExtraDegeneracy.const Z.right).homotopyEquiv.quasiIso_hom
  have h := AlgebraicTopology.AlternatingFaceMapComplex.ε.naturality β
  change C.map β.left ≫ AlgebraicTopology.AlternatingFaceMapComplex.ε.app Y =
    AlgebraicTopology.AlternatingFaceMapComplex.ε.app Z ≫ (ChainComplex.single₀ _).map (𝟙 _) at h
  rw [CategoryTheory.Functor.map_id] at h
  have h' := h.trans (Category.comp_id _)
  exact h' ▸ (quasiIso_comp _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedPreimageRowAugmentation_quasiIso {E B : SSet.{u}} (p : E ⟶ B) (q : ℕ) :
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
      (chainsOfAugmentedPreimage p (evaluatedNormalizedChains q))) := by
  let eval := (evaluation (SimplicialObject.Augmented SSet.{u})
    (SimplicialObject.Augmented IntegralModule.{u})).obj (augmentedPreimageSimplicialSet p)
  let F := SimplicialObject.Augmented.whiskering _ _ ⋙ eval ⋙ alternatingAugmentationArrow
  let R : RetractArrow
      (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (chainsOfAugmentedPreimage p (evaluatedNormalizedChains q)))
      (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (chainsOfAugmentedPreimage p (freeChainsInDegree q))) :=
    (evaluatedNormalizedRetract q).map F
  have := freePreimageRowAugmentation_quasiIso p q
  exact quasiIso_of_retractArrow R

/-- The double complex formed by taking normalized chains in the simplex
preimages and alternating face chains in the replacement direction. -/
def simplexPreimageBicomplex {E B : SSet.{u}} (p : E ⟶ B) :
    HomologicalComplex₂ (IntegralModule.{u}) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (AlgebraicTopology.alternatingFaceMapComplex (IntegralChainComplex.{u})).obj
    (HomotopyColimitSpec.simplicialSetReplacement.{u,u,u} (simplexPreimages p) ⋙
      normalizedIntegralChains)

private def simplexPreimageBicomplexColumnIso {E B : SSet.{u}} (p : E ⟶ B) (n : ℕ) :
    ((simplexPreimageBicomplex p).X n) ≅
      ∐ (fun c : (nerve (SimplexIndex B)).obj (op ⦋n⦌) ↦
        normalizedIntegralChains.obj ((simplexPreimages p).obj c.left)) := by
  have := normalizedIntegralChains_preservesColimits.{u}
  exact PreservesCoproduct.iso normalizedIntegralChains
    (HomotopyColimitSpec.replacementSetSummand.{u,u,u} (simplexPreimages p) (op ⦋n⦌))


private def complexOfDiagram {J : Type u} [Category J]
    (D : J ⥤ IntegralChainComplex.{u}) :
    ChainComplex (J ⥤ IntegralModule.{u}) ℕ where
  X n := D ⋙ HomologicalComplex.eval _ _ n
  d n m := Functor.whiskerLeft D (HomologicalComplex.dNatTrans _ _ n m)
  shape n m h := by
    apply NatTrans.ext
    funext j
    exact (D.obj j).shape n m h
  d_comp_d' n m l _ _ := by
    apply NatTrans.ext
    funext j
    exact (D.obj j).d_comp_d n m l

private def diagramHomologyIso {I : Type u} (K : I → IntegralChainComplex.{u}) (q : ℕ) :
    (complexOfDiagram (Discrete.functor K)).homology q ≅ Discrete.functor (fun i ↦ (K i).homology q) :=
  NatIso.ofComponents (fun i ↦
    (((complexOfDiagram (Discrete.functor K)).sc q).mapHomologyIso
      ((evaluation (Discrete I) IntegralModule.{u}).obj i)).symm)
    (by
      rintro ⟨i⟩ ⟨j⟩ f
      have hij := Discrete.eq_of_hom f
      change i = j at hij
      subst j
      have : f = 𝟙 _ := Subsingleton.elim _ _
      rw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])

private def coproductHomologyIso {I : Type u} (K : I → IntegralChainComplex.{u}) (q : ℕ) :
    (∐ K).homology q ≅ ∐ (fun i ↦ (K i).homology q) := by
  let D := Discrete.functor K
  let L : (Discrete I ⥤ IntegralModule.{u}) ⥤ IntegralModule.{u} := colim
  let C := HomologicalComplex.coconeOfHasColimitEval D
  let c : (∐ K) ≅ C.pt := (colimit.isColimit D).coconePointUniqueUpToIso
    (HomologicalComplex.isColimitCoconeOfHasColimitEval D)
  let : HasExactColimitsOfShape (Discrete I) IntegralModule.{u} :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ IntegralModule.{u} AddCommGrpCat.{u})
  let : PreservesFiniteLimits L := HasExactColimitsOfShape.preservesFiniteLimits
  have : L.PreservesHomology := Functor.preservesHomologyOfExact L
  exact (HomologicalComplex.homologyFunctor _ _ q).mapIso c ≪≫
    ((complexOfDiagram D).sc q).mapHomologyIso L ≪≫ L.mapIso (diagramHomologyIso K q)

/-- The column homology consists of one copy of the preimage homology
for each simplex string, evaluated at the first simplex of the string. -/
def simplexPreimageColumnHomologyIso {E B : SSet.{u}} (p : E ⟶ B) (n q : ℕ) :
    ((simplexPreimageBicomplex p).X n).homology q ≅
      ∐ (fun c : (nerve (SimplexIndex B)).obj (op ⦋n⦌) ↦
        (normalizedIntegralHomology q).obj ((simplexPreimages p).obj c.left)) :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (simplexPreimageBicomplexColumnIso p n) ≪≫
    coproductHomologyIso _ q



set_option backward.isDefEq.respectTransparency false in
private theorem coproductHomologyIso_ι {I : Type u} (K : I → IntegralChainComplex.{u}) (q : ℕ)
    (i : I) :
    (HomologicalComplex.homologyFunctor _ _ q).map (Sigma.ι K i) ≫
      (coproductHomologyIso K q).hom = Sigma.ι (fun j ↦ (K j).homology q) i := by
  let D := Discrete.functor K
  let A := complexOfDiagram D
  let L : (Discrete I ⥤ IntegralModule.{u}) ⥤ IntegralModule.{u} := colim
  let C := HomologicalComplex.coconeOfHasColimitEval D
  let S := A.sc q
  let : HasExactColimitsOfShape (Discrete I) IntegralModule.{u} :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ IntegralModule.{u} AddCommGrpCat.{u})
  let : PreservesFiniteLimits L := HasExactColimitsOfShape.preservesFiniteLimits
  have : L.PreservesHomology := Functor.preservesHomologyOfExact L
  let e := S.mapHomologyIso L
  let T := (evaluation (Discrete I) IntegralModule.{u}).obj ⟨i⟩
  let h := S.mapHomologyIso T
  let η : T ⟶ L :=
    { app M := colimit.ι M ⟨i⟩
      naturality _ _ f := (colimit.ι_map f ⟨i⟩).symm }
  let F := HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q
  let c : (∐ K) ≅ C.pt := (colimit.isColimit D).coconePointUniqueUpToIso
    (HomologicalComplex.isColimitCoconeOfHasColimitEval D)
  have hchain : Sigma.ι K i ≫ c.hom = C.ι.app ⟨i⟩ :=
    (colimit.isColimit D).comp_coconePointUniqueUpToIso_hom
      (HomologicalComplex.isColimitCoconeOfHasColimitEval D) ⟨i⟩
  have hH : F.map (C.ι.app ⟨i⟩) ≫ e.hom = h.hom ≫ colimit.ι (A.homology q) ⟨i⟩ := by
    have he := NatTrans.app_homology η S
    rw [Iso.eq_inv_comp] at he
    exact he.symm
  change F.map (Sigma.ι K i) ≫ F.map c.hom ≫ e.hom ≫ L.map (diagramHomologyIso K q).hom = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hchain, ← Category.assoc, hH, Category.assoc]
  change h.hom ≫ colimit.ι (A.homology q) ⟨i⟩ ≫ colimMap (diagramHomologyIso K q).hom = _
  trans h.hom ≫ (diagramHomologyIso K q).hom.app ⟨i⟩ ≫
      colimit.ι (Discrete.functor (fun j ↦ (K j).homology q)) ⟨i⟩
  · exact congrArg (h.hom ≫ ·) (colimit.ι_map (diagramHomologyIso K q).hom ⟨i⟩)
  · change h.hom ≫ h.inv ≫ _ = _
    exact Iso.hom_inv_id_assoc h _

set_option backward.isDefEq.respectTransparency false in
theorem simplexPreimageColumnHomologyIso_ι {E B : SSet.{u}} (p : E ⟶ B) (n q : ℕ)
    (c : (nerve (SimplexIndex B)).obj (op ⦋n⦌)) :
    (normalizedIntegralHomology q).map
      (Sigma.ι (HomotopyColimitSpec.replacementSetSummand.{u,u,u} (simplexPreimages p) (op ⦋n⦌)) c) ≫
        (simplexPreimageColumnHomologyIso p n q).hom =
      Sigma.ι (fun d ↦ (normalizedIntegralHomology q).obj ((simplexPreimages p).obj d.left)) c := by
  have := normalizedIntegralChains_preservesColimits.{u}
  let K := HomotopyColimitSpec.replacementSetSummand.{u,u,u} (simplexPreimages p) (op ⦋n⦌)
  let H := HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q
  let e := simplexPreimageBicomplexColumnIso p n
  have h : normalizedIntegralChains.map (Sigma.ι K c) ≫ e.hom =
      Sigma.ι (fun d ↦ normalizedIntegralChains.obj (K d)) c := by
    change normalizedIntegralChains.map (Sigma.ι K c) ≫
      (PreservesCoproduct.iso normalizedIntegralChains K).hom = _
    exact IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitOfHasCoproductOfPreservesColimit normalizedIntegralChains K)
      (colimit.isColimit _) ⟨c⟩
  change H.map (normalizedIntegralChains.map (Sigma.ι K c)) ≫
    H.map e.hom ≫ (coproductHomologyIso (fun d ↦ normalizedIntegralChains.obj (K d)) q).hom = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h]
  exact coproductHomologyIso_ι _ q c


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The horizontal differential on column homology is the alternating
sum of preimage transport maps associated to the faces of a string. -/
theorem simplexPreimageColumnHomology_d {E B : SSet.{u}} (p : E ⟶ B) (n q : ℕ)
    (c : (nerve (SimplexIndex B)).obj (op ⦋n + 1⦌)) :
    Sigma.ι (fun d : (nerve (SimplexIndex B)).obj (op ⦋n + 1⦌) ↦
      (normalizedIntegralHomology q).obj ((simplexPreimages p).obj d.left)) c ≫
      (simplexPreimageColumnHomologyIso p (n + 1) q).inv ≫
      (HomologicalComplex.homologyFunctor _ _ q).map ((simplexPreimageBicomplex p).d (n + 1) n) ≫
      (simplexPreimageColumnHomologyIso p n q).hom =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        ((normalizedIntegralHomology q).map
          ((simplexPreimages p).map (initialArrow (SimplexCategory.δ i).op c)) ≫
          Sigma.ι (fun d : (nerve (SimplexIndex B)).obj (op ⦋n⦌) ↦
            (normalizedIntegralHomology q).obj ((simplexPreimages p).obj d.left))
            ((nerve (SimplexIndex B)).map (SimplexCategory.δ i).op c)) := by
  let S := HomotopyColimitSpec.simplicialSetReplacement.{u,u,u} (simplexPreimages p)
  let Y := S ⋙ normalizedIntegralChains
  let H := HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q
  let s := HomotopyColimitSpec.replacementSetSummand.{u,u,u} (simplexPreimages p) (op ⦋n + 1⦌)
  rw [← simplexPreimageColumnHomologyIso_ι p (n + 1) q c, Category.assoc, Iso.hom_inv_id_assoc]
  change H.map (normalizedIntegralChains.map (Sigma.ι s c)) ≫
    H.map ((AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (n + 1) n) ≫
    (simplexPreimageColumnHomologyIso p n q).hom = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_zsmul, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let g := (SimplexCategory.δ i).op
  let d := (nerve (SimplexIndex B)).map g c
  let t := HomotopyColimitSpec.replacementSetSummand.{u,u,u} (simplexPreimages p) (op ⦋n⦌)
  change (normalizedIntegralHomology q).map (Sigma.ι s c) ≫
    (normalizedIntegralHomology q).map (S.map g) ≫ (simplexPreimageColumnHomologyIso p n q).hom = _
  rw [← CategoryTheory.Functor.map_comp_assoc]
  have hg : Sigma.ι s c ≫ S.map g =
      (simplexPreimages p).map (initialArrow g c) ≫ Sigma.ι t d :=
    Sigma.ι_comp_desc _ _
  rw [hg, CategoryTheory.Functor.map_comp, Category.assoc, simplexPreimageColumnHomologyIso_ι]


/-- Take the vertical homology in a fixed degree, retaining the
horizontal chain differential. -/
abbrev preimageHorizontalHomology {E B : SSet.{u}} (p : E ⟶ B) (q : ℕ) :
    IntegralChainComplex.{u} :=
  ((HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (simplexPreimageBicomplex p)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A constant trivialization of the transport identifies the horizontal
complex on column homology with the simplicial chains of the index nerve. -/
def nerveChainsIsoPreimageHorizontalHomology {E B : SSet.{u}} (p : E ⟶ B) (q : ℕ)
    (M : IntegralModule.{u})
    (e : (Functor.const (SimplexIndex B)).obj M ≅ simplexPreimages p ⋙ normalizedIntegralHomology q) :
    SSet.chainComplex (nerve (SimplexIndex B)) M ≅ preimageHorizontalHomology p q := by
  let N := nerve (SimplexIndex B)
  let φ (n : ℕ) := Limits.Sigma.mapIso (fun c : N.obj (op ⦋n⦌) ↦ e.app c.left)
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ φ n ≪≫ (simplexPreimageColumnHomologyIso p n q).symm) ?_
  intro m n h
  have hm : n + 1 = m := h
  subst m
  apply (cancel_mono (simplexPreimageColumnHomologyIso p n q).hom).mp
  apply SSet.chainComplex_hom_ext
  intro c
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change SSet.ιChainComplex N c ≫ (φ (n+1)).hom ≫
    (simplexPreimageColumnHomologyIso p (n+1) q).inv ≫
    (HomologicalComplex.homologyFunctor _ _ q).map ((simplexPreimageBicomplex p).d (n+1) n) ≫
    (simplexPreimageColumnHomologyIso p n q).hom =
      SSet.ιChainComplex N c ≫
        (SSet.chainComplex N M).d (n+1) n ≫ (φ n).hom
  have hi (k : ℕ) (d : N.obj (op ⦋k⦌)) :
      SSet.ιChainComplex (R := M) N d ≫ (φ k).hom =
        (e.app d.left).hom ≫ Sigma.ι
          (fun x : N.obj (op ⦋k⦌) ↦ (normalizedIntegralHomology q).obj ((simplexPreimages p).obj x.left)) d :=
    Limits.Sigma.ι_mapIso_hom _ _
  rw [(reassoc_of% hi (n+1) c)]
  erw [simplexPreimageColumnHomology_d p n q c]
  rw [← Category.assoc (SSet.ιChainComplex N c),
    SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let a := (SimplexCategory.δ i).op
  let c' := N.map a c
  change _ = SSet.ιChainComplex N c' ≫ (φ n).hom
  erw [hi n c']
  have hh := e.hom.naturality (initialArrow a c)
  change 𝟙 M ≫ (e.app c'.left).hom =
      (e.app c.left).hom ≫
        (normalizedIntegralHomology q).map ((simplexPreimages p).map (initialArrow a c)) at hh
  rw [Category.id_comp] at hh
  exact ((reassoc_of% hh) _).symm

/-- The horizontal degree-zero inclusion of a simplex preimage in the
double complex. -/
def simplexPreimageBicomplexEntry {E B : SSet.{u}} (p : E ⟶ B) (σ : SimplexIndex B) :
    (ChainComplex.single₀ IntegralChainComplex.{u}).obj
      (normalizedIntegralChains.obj ((simplexPreimages p).obj σ)) ⟶ simplexPreimageBicomplex p :=
  (ChainComplex.fromSingle₀Equiv _ _).symm
    (normalizedIntegralChains.map ((simplexPreimageStage p σ).app (op ⦋0⦌)))

private def augmentedPreimageChains {E B : SSet.{u}} (p : E ⟶ B) :
    SimplicialObject.Augmented IntegralChainComplex.{u} where
  left := HomotopyColimitSpec.simplicialSetReplacement.{u,u,u} (simplexPreimages p) ⋙
    normalizedIntegralChains
  right := normalizedIntegralChains.obj E
  hom := Functor.whiskerRight (simplexPreimageAugmentation p) normalizedIntegralChains ≫
    (Functor.constComp _ _ _).hom

/-- The augmentation of the double complex to the chains of the total
space in horizontal degree zero. -/
def simplexPreimageBicomplexAugmentation {E B : SSet.{u}} (p : E ⟶ B) :
    simplexPreimageBicomplex p ⟶
      (ChainComplex.single₀ IntegralChainComplex.{u}).obj (normalizedIntegralChains.obj E) :=
  AlgebraicTopology.AlternatingFaceMapComplex.ε.app (augmentedPreimageChains p)

theorem simplexPreimageBicomplexEntry_augmentsToProjection
    {E B : SSet.{u}} (p : E ⟶ B) (σ : SimplexIndex B) :
    simplexPreimageBicomplexEntry p σ ≫ simplexPreimageBicomplexAugmentation p =
      (ChainComplex.single₀ _).map (normalizedIntegralChains.map (pullback.fst p (representedSimplex σ))) := by
  apply HomologicalComplex.from_single_hom_ext
  change (simplexPreimageBicomplexEntry p σ).f 0 ≫ (simplexPreimageBicomplexAugmentation p).f 0 = _
  simp only [simplexPreimageBicomplexEntry,
    simplexPreimageBicomplexAugmentation, AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero,
    ChainComplex.single₀_map_f_zero]
  change normalizedIntegralChains.map ((simplexPreimageStage p σ).app (op ⦋0⦌)) ≫
    (normalizedIntegralChains.map ((simplexPreimageAugmentation p).app (op ⦋0⦌)) ≫ 𝟙 _) = _
  rw [Category.comp_id, ← CategoryTheory.Functor.map_comp]
  exact congrArg normalizedIntegralChains.map
    (congrArg (fun t ↦ t.app (op ⦋0⦌)) (simplexPreimageStage_augmentsToProjection p σ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The horizontal homology of the stage map is computed using the
degree-zero summand at that very stage in the constant-coefficient nerve. -/
theorem preimageEntry_horizontalHomology_quasiIso {E B : SSet.{u}} {p : E ⟶ B}
    (hp : HasHomologyTransport p) (σ : SimplexIndex B) (q : ℕ)
    (paths : ∀ x y : FreeGroupoid (SimplexIndex B), Unique (x ⟶ y))
    (h : QuasiIso (vertexChains σ
      ((normalizedIntegralHomology q).obj ((simplexPreimages p).obj σ)))) :
    QuasiIso (((HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (simplexPreimageBicomplexEntry p σ)) := by
  let H := HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q
  let K := normalizedIntegralChains.obj ((simplexPreimages p).obj σ)
  let M := (normalizedIntegralHomology q).obj ((simplexPreimages p).obj σ)
  let R : IntegralModule.{u} ⥤ _ := Functor.const (SimplexIndex B)
  let e := constantPreimageHomologyIso hp q σ paths
  let u : R.obj M ≅ simplexPreimages p ⋙ normalizedIntegralHomology q :=
    R.mapIso (e.app σ).symm ≪≫ e
  have hu : (u.app σ).hom = 𝟙 M := (e.app σ).inv_hom_id
  let a := (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.down ℕ) 0).app K
  let b := nerveChainsIsoPreimageHorizontalHomology p q M u
  let f := simplexPreimageBicomplexEntry p σ
  let g := (H.mapHomologicalComplex (ComplexShape.down ℕ)).map f
  have eq : a.hom ≫ vertexChains σ M ≫ b.hom = g := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst n
      let N := nerve (SimplexIndex B)
      let c : N.obj (op ⦋0⦌) := ComposableArrows.mk₀ σ
      let v := simplexPreimageColumnHomologyIso p 0 q
      have ha : a.hom.f 0 = 𝟙 M := by
        change ((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.down ℕ) 0).hom.app K).f 0 =
          𝟙 (H.obj K)
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
        have h₀ : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 K).hom = 𝟙 K := rfl
        have h₁ : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (H.obj K)).inv =
            𝟙 (H.obj K) := rfl
        rw [h₀, h₁]
        exact (Category.comp_id _).trans (H.map_id K)
      have hb : (vertexChains σ M).f 0 = SSet.ιChainComplex N c :=
        ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _
      simp only [HomologicalComplex.comp_f, ha, hb]
      apply (cancel_mono v.hom).mp
      change SSet.ιChainComplex N c ≫ ((Limits.Sigma.mapIso
        (fun d : N.obj (op ⦋0⦌) ↦ u.app d.left)).hom ≫ v.inv) ≫ v.hom =
          H.map ((simplexPreimageBicomplexEntry p σ).f 0) ≫ v.hom
      have ht : (u.app c.left).hom = 𝟙 M := hu
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, SSet.ιChainComplex,
        Limits.Sigma.ι_mapIso_hom, ht]
      exact (simplexPreimageColumnHomologyIso_ι p 0 q c).symm
    · exact (H.map_isZero (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 K n hn)).eq_of_src _ _
  have hstage : QuasiIso (vertexChains σ M) := h
  have hb : QuasiIso (vertexChains σ M ≫ b.hom) := quasiIso_comp _ _
  have ht : QuasiIso (a.hom ≫ vertexChains σ M ≫ b.hom) := quasiIso_comp _ _
  change QuasiIso g
  exact eq ▸ ht

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the double complex is a quasi-isomorphism on
each horizontal row, with the target in horizontal degree zero. -/
theorem simplexPreimageBicomplexAugmentation_rowQuasiIso {E B : SSet.{u}} (p : E ⟶ B)
    (q : ℕ) :
    QuasiIso (((HomologicalComplex₂.flipFunctor IntegralModule.{u}
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map (simplexPreimageBicomplexAugmentation p)).f q) := by
  let F := HomologicalComplex.eval IntegralModule.{u} (ComplexShape.down ℕ) q
  let Z := augmentedPreimageChains p
  let X := chainsOfAugmentedPreimage p (evaluatedNormalizedChains q)
  let f := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (AlgebraicTopology.AlternatingFaceMapComplex.ε.app Z)
  let g := AlgebraicTopology.AlternatingFaceMapComplex.ε.app X
  let e₁ := (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F).app Z.left
  let e₂ := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app Z.right
  have eq : f ≫ e₂.hom = e₁.hom ≫ g := by
    apply HomologicalComplex.to_single_hom_ext
    simp only [HomologicalComplex.comp_f]
    have h₁ : e₁.hom.f 0 = 𝟙 _ := rfl
    have h₂ : e₂.hom.f 0 = 𝟙 (F.obj Z.right) := by
      change ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
        Z.right).f 0 = _
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      have hh : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z.right).hom =
          𝟙 Z.right := rfl
      have hi : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (F.obj Z.right)).inv =
          𝟙 (F.obj Z.right) := rfl
      rw [hh, hi]
      exact (Category.comp_id _).trans (F.map_id Z.right)
    rw [h₁, h₂]
    refine (Category.comp_id _).trans (?_ : f.f 0 = 𝟙 _ ≫ g.f 0)
    refine Eq.trans ?_ (Category.id_comp _).symm
    change F.map ((AlgebraicTopology.AlternatingFaceMapComplex.ε.app Z).f 0) =
      (AlgebraicTopology.AlternatingFaceMapComplex.ε.app X).f 0
    simp only [AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]
    change F.map (normalizedIntegralChains.map ((simplexPreimageAugmentation p).app (op ⦋0⦌)) ≫ 𝟙 _) =
      F.map (normalizedIntegralChains.map ((simplexPreimageAugmentation p).app (op ⦋0⦌))) ≫ 𝟙 _
    simp only [Category.comp_id]
  have h := normalizedPreimageRowAugmentation_quasiIso p q
  change QuasiIso f
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk e₁ e₂ eq.symm)).mpr h

end PreimageChains


section TotalComparison

abbrev HorizontalAxis : IntegralChainComplex.{u} ⥤
    HomologicalComplex₂ IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.single₀ IntegralChainComplex.{u}

private abbrev axisComplex (L : IntegralChainComplex.{u}) :
    HomologicalComplex₂ IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HorizontalAxis.obj L

abbrev PreimageTotal :=
  HomologicalComplex₂.totalFunctor IntegralModule.{u} (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)

set_option backward.isDefEq.respectTransparency false in
private def axisToTotal (L : IntegralChainComplex.{u}) :
    L ⟶ PreimageTotal.obj (HorizontalAxis.obj L) where
  f n := (axisComplex L).ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n)
  comm' n m h := by
    let K := axisComplex L
    change K.ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) ≫
      (K.D₁ (ComplexShape.down ℕ) n m + K.D₂ (ComplexShape.down ℕ) n m) =
        L.d n m ≫ K.ιTotal (ComplexShape.down ℕ) 0 m m (Nat.zero_add m)
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp),
      HomologicalComplex₂.d₂_eq _ _ _ h _ (Nat.zero_add m), zero_add]
    change ((ComplexShape.down ℕ).ε 0 : ℤ) • (L.d n m ≫ _) = _
    simp

set_option backward.isDefEq.respectTransparency false in
private instance axisToTotal_isIso (L : IntegralChainComplex.{u}) : IsIso (axisToTotal L) := by
  have component (n : ℕ) : IsIso ((axisToTotal L).f n) := by
    let K := axisComplex L
    let r : (PreimageTotal.obj K).X n ⟶ L.X n :=
      K.totalDesc (fun i j h ↦
        if hi : i = 0 then
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℕ) 0 L i hi).hom.f j) ≫
            (L.XIsoOfEq (by change i + j = n at h; omega : j = n)).hom
        else 0)
    refine ⟨⟨r, ?_, ?_⟩⟩
    · change K.ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) ≫ r = _
      dsimp only [r]
      rw [HomologicalComplex₂.ι_totalDesc]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
      rfl
    · apply HomologicalComplex₂.total.hom_ext (c₁₂ := ComplexShape.down ℕ)
      intro i j hij
      by_cases hi : i = 0
      · subst i
        have hj : j = n := by change 0 + j = n at hij; simpa using hij
        subst j
        change _ ≫ r ≫ K.ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) = _
        dsimp only [r]
        rw [HomologicalComplex₂.ι_totalDesc_assoc]
        have hzero : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℕ) 0 L 0 rfl).hom.f n =
            𝟙 (L.X n) := rfl
        simp [hzero]
        exact (Category.comp_id _).symm
      · have hzero := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 L i hi
        have hz : IsZero ((K.X i).X j) := by
          exact (HomologicalComplex.eval IntegralModule.{u} (ComplexShape.down ℕ) j).map_isZero hzero
        exact hz.eq_of_src _ _
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
private theorem axisToTotal_naturality {L M : IntegralChainComplex.{u}} (f : L ⟶ M) :
    axisToTotal L ≫ PreimageTotal.map (HorizontalAxis.map f) = f ≫ axisToTotal M := by
  apply HomologicalComplex.hom_ext
  intro n
  change (axisComplex L).ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) ≫
    (HomologicalComplex₂.total.map (HorizontalAxis.map f) (ComplexShape.down ℕ)).f n =
    f.f n ≫ (axisComplex M).ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n)
  rw [HomologicalComplex₂.ιTotal_map, ChainComplex.single₀_map_f_zero]

/-- A chain comparison through the preimage double complex computes the
map on normalized homology induced by the actual preimage projection. -/
theorem preimageProjection_homologyIso_of_totalQuasiIso {E B : SSet.{u}} (p : E ⟶ B)
    (σ : SimplexIndex B)
    (hentry : QuasiIso (PreimageTotal.map (simplexPreimageBicomplexEntry p σ)))
    (haug : QuasiIso (PreimageTotal.map (simplexPreimageBicomplexAugmentation p))) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p (representedSimplex σ))) := by
  let f := normalizedIntegralChains.map (pullback.fst p (representedSimplex σ))
  let F := HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q
  have h := congrArg PreimageTotal.map (simplexPreimageBicomplexEntry_augmentsToProjection p σ)
  rw [CategoryTheory.Functor.map_comp] at h
  have hc := quasiIso_comp
    (PreimageTotal.map (simplexPreimageBicomplexEntry p σ))
    (PreimageTotal.map (simplexPreimageBicomplexAugmentation p))
  have hf : QuasiIso (PreimageTotal.map (HorizontalAxis.map f)) := h ▸ hc
  have hcomp := congrArg F.map (axisToTotal_naturality f)
  simp only [CategoryTheory.Functor.map_comp] at hcomp
  have : IsIso (F.map (f ≫ axisToTotal (normalizedIntegralChains.obj E))) := by
    rw [CategoryTheory.Functor.map_comp, ← hcomp]
    have hfq : IsIso (F.map (PreimageTotal.map (HorizontalAxis.map f))) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hf q)
    exact IsIso.comp_isIso
  rw [CategoryTheory.Functor.map_comp] at this
  exact IsIso.of_isIso_comp_right (F.map f) (F.map (axisToTotal (normalizedIntegralChains.obj E)))


/-- Regard a vertex map as an object of the simplex category. -/
def vertexIndex {B : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ B) : SimplexIndex B :=
  ULiftHom.objUp (op (B.elementsMk (op ⦋0⦌) (SSet.yonedaEquiv b)))

private theorem representedSimplex_vertexIndex {B : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ B) :
    representedSimplex (vertexIndex b) = b :=
  SSet.yonedaEquiv.symm_apply_apply b

/-- The two quasi-isomorphisms in the double-complex calculation suffice
for the canonical vertex-preimage projection. -/
theorem vertexPreimageHomology_of_totalQuasiIso {E B : SSet.{u}} (p : E ⟶ B)
    (b : (Δ[0] : SSet.{u}) ⟶ B)
    (hentry : QuasiIso (PreimageTotal.map (simplexPreimageBicomplexEntry p (vertexIndex b))))
    (haug : QuasiIso (PreimageTotal.map (simplexPreimageBicomplexAugmentation p))) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p b)) := by
  exact (congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ B ↦
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p a)))
      (representedSimplex_vertexIndex b)).mp
        (preimageProjection_homologyIso_of_totalQuasiIso p (vertexIndex b) hentry haug q)

end TotalComparison




section CochainTotalComparison

open AdvancedHomologicalAlgebra FiniteDiagonalFiltrations DoubleComplexConvergence

private abbrev chainIndexEmbedding := ComplexShape.embeddingDownNat

set_option backward.isDefEq.respectTransparency false in
private def mapCochainExtensionIso {C : Type u} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type v} [Category D] [HasZeroMorphisms D] [HasZeroObject D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] :
    chainIndexEmbedding.extendFunctor C ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      G.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ chainIndexEmbedding.extendFunctor D := by
  classical
  let e := chainIndexEmbedding
  let S := G.mapHomologicalComplex (ComplexShape.down ℕ)
  let T := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let coord (K : ChainComplex C ℕ) (i : ℤ) :
      (T.obj (K.extend e)).X i ≅ ((S.obj K).extend e).X i :=
    if h : ∃ n, e.f n = i then
      G.mapIso (K.extendXIso e h.choose_spec) ≪≫ ((S.obj K).extendXIso e h.choose_spec).symm
    else
      (G.map_isZero (K.isZero_extend_X e i (fun n hn ↦ h ⟨n, hn⟩))).iso
        ((S.obj K).isZero_extend_X e i (fun n hn ↦ h ⟨n, hn⟩))
  have onRange (K : ChainComplex C ℕ) {i : ℤ} {n : ℕ} (hn : e.f n = i) :
      coord K i = G.mapIso (K.extendXIso e hn) ≪≫ ((S.obj K).extendXIso e hn).symm := by
    have h : ∃ n, e.f n = i := ⟨n, hn⟩
    dsimp only [coord]
    rw [dite_eq_left h]
    have he : h.choose = n := e.injective_f (h.choose_spec.trans hn.symm)
    cases he
    rfl
  refine NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents (coord K) ?_) ?_
  · intro i j _
    by_cases hi : ∃ n, e.f n = i
    · by_cases hj : ∃ m, e.f m = j
      · obtain ⟨n, hn⟩ := hi
        obtain ⟨m, hm⟩ := hj
        rw [onRange K hn, onRange K hm]
        change (G.map (K.extendXIso e hn).hom ≫ ((S.obj K).extendXIso e hn).inv) ≫
            ((S.obj K).extend e).d i j =
          G.map ((K.extend e).d i j) ≫
            (G.map (K.extendXIso e hm).hom ≫ ((S.obj K).extendXIso e hm).inv)
        rw [HomologicalComplex.extend_d_eq _ e hn hm, HomologicalComplex.extend_d_eq _ e hn hm,
          Category.assoc, Iso.inv_hom_id_assoc]
        have hh : G.map (K.extendXIso e hm).inv ≫ G.map (K.extendXIso e hm).hom = 𝟙 _ := by
          rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
        simp only [Functor.map_comp, Category.assoc, (reassoc_of% hh)]
        rfl
      · exact ((S.obj K).isZero_extend_X e j (fun n hn ↦ hj ⟨n, hn⟩)).eq_of_tgt _ _
    · exact (G.map_isZero (K.isZero_extend_X e i (fun n hn ↦ hi ⟨n, hn⟩))).eq_of_src _ _
  · intro K L f
    apply HomologicalComplex.hom_ext
    intro i
    change G.map ((HomologicalComplex.extendMap f e).f i) ≫ (coord L i).hom =
      (coord K i).hom ≫ (HomologicalComplex.extendMap (S.map f) e).f i
    by_cases hi : ∃ n, e.f n = i
    · obtain ⟨n, hn⟩ := hi
      rw [onRange K hn, onRange L hn, HomologicalComplex.extendMap_f _ _ hn,
        HomologicalComplex.extendMap_f _ _ hn]
      have hh : G.map (L.extendXIso e hn).inv ≫ G.map (L.extendXIso e hn).hom = 𝟙 _ := by
        rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
        Functor.map_comp, (reassoc_of% hh)]
      rfl
    · exact (G.map_isZero (K.isZero_extend_X e i (fun n hn ↦ hi ⟨n, hn⟩))).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
private def innerCochainExtensionFlipIso {C : Type u} [Category C] [Preadditive C] [HasZeroObject C]
    {I : Type v} (c : ComplexShape I) :
    (chainIndexEmbedding.extendFunctor C).mapHomologicalComplex c ⋙
        HomologicalComplex₂.flipFunctor C c (ComplexShape.up ℤ) ≅
      HomologicalComplex₂.flipFunctor C c (ComplexShape.down ℕ) ⋙
        chainIndexEmbedding.extendFunctor (HomologicalComplex C c) := by
  classical
  let e := chainIndexEmbedding
  let L (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) :=
    (HomologicalComplex₂.flipFunctor C c (ComplexShape.up ℤ)).obj (((e.extendFunctor C).mapHomologicalComplex c).obj K)
  let R (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) := (HomologicalComplex₂.flip K).extend e
  have hzero (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) {p : ℤ} (h : ¬ ∃ n, e.f n = p) :
      IsZero ((L K).X p) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro i
    exact ((K.X i).isZero_extend_X e p (fun n hn ↦ h ⟨n, hn⟩)).eq_of_src _ _
  let rangeIso (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) {p : ℤ} {n : ℕ}
      (h : e.f n = p) : (L K).X p ≅ (HomologicalComplex₂.flip K).X n :=
    HomologicalComplex.Hom.isoOfComponents (fun i ↦ (K.X i).extendXIso e h) (by
      intro i j _
      change _ = (HomologicalComplex.extendMap (K.d i j) e).f p ≫ _
      rw [HomologicalComplex.extendMap_f _ _ h]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl)
  let piece (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) (p : ℤ) :
      (L K).X p ≅ (R K).X p :=
    if h : ∃ n, e.f n = p then
      rangeIso K h.choose_spec ≪≫ ((HomologicalComplex₂.flip K).extendXIso e h.choose_spec).symm
    else
      (hzero K h).iso ((HomologicalComplex₂.flip K).isZero_extend_X e p (fun n hn ↦ h ⟨n, hn⟩))
  have onRange (K : HomologicalComplex₂ C c (ComplexShape.down ℕ)) {p : ℤ} {n : ℕ}
      (h : e.f n = p) : piece K p = rangeIso K h ≪≫ ((HomologicalComplex₂.flip K).extendXIso e h).symm := by
    have hn : ∃ n, e.f n = p := ⟨n, h⟩
    dsimp only [piece]
    rw [dite_eq_left hn]
    have eq : hn.choose = n := e.injective_f (hn.choose_spec.trans h.symm)
    cases eq
    rfl
  refine NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents (piece K) ?_) ?_
  · intro p q _
    by_cases hp : ∃ n, e.f n = p
    · by_cases hq : ∃ n, e.f n = q
      · obtain ⟨i, hi⟩ := hp
        obtain ⟨j, hj⟩ := hq
        rw [onRange K hi, onRange K hj]
        change ((rangeIso K hi).hom ≫ ((HomologicalComplex₂.flip K).extendXIso e hi).inv) ≫ (R K).d p q =
          (L K).d p q ≫ ((rangeIso K hj).hom ≫ ((HomologicalComplex₂.flip K).extendXIso e hj).inv)
        rw [HomologicalComplex.extend_d_eq _ e hi hj, Category.assoc, Iso.inv_hom_id_assoc]
        apply HomologicalComplex.hom_ext
        intro k
        simp only [HomologicalComplex.comp_f]
        change ((K.X k).extendXIso e hi).hom ≫ (K.X k).d i j ≫ _ =
          ((K.X k).extend e).d p q ≫ ((K.X k).extendXIso e hj).hom ≫ _
        rw [HomologicalComplex.extend_d_eq _ e hi hj]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · exact ((HomologicalComplex₂.flip K).isZero_extend_X e q (fun n hn ↦ hq ⟨n, hn⟩)).eq_of_tgt _ _
    · exact (hzero K hp).eq_of_src _ _
  · intro K K' f
    apply HomologicalComplex.hom_ext
    intro p
    by_cases hp : ∃ n, e.f n = p
    · obtain ⟨i, hi⟩ := hp
      change _ ≫ (piece K' p).hom = (piece K p).hom ≫ _
      rw [onRange K hi, onRange K' hi]
      change _ = ((rangeIso K hi).hom ≫ ((HomologicalComplex₂.flip K).extendXIso e hi).inv) ≫
        (HomologicalComplex.extendMap
          ((HomologicalComplex₂.flipFunctor C c (ComplexShape.down ℕ)).map f) e).f p
      rw [HomologicalComplex.extendMap_f _ _ hi]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      apply HomologicalComplex.hom_ext
      intro k
      simp only [HomologicalComplex.comp_f]
      change (HomologicalComplex.extendMap (f.f k) e).f p ≫
          ((K'.X k).extendXIso e hi).hom ≫ _ =
        ((K.X k).extendXIso e hi).hom ≫ (f.f k).f i ≫ _
      rw [HomologicalComplex.extendMap_f _ _ hi]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    · exact (hzero K hp).eq_of_src _ _

private abbrev cochainExtension (K : IntegralChainComplex.{u}) :=
  K.extend chainIndexEmbedding

private abbrev IntegralBicomplex :=
  HomologicalComplex₂ IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ)

private abbrev CochainBicomplex := Bicomplex IntegralModule.{u}

private abbrev doubleCochainExtension : IntegralBicomplex.{u} ⥤ CochainBicomplex.{u} :=
  (chainIndexEmbedding.extendFunctor IntegralModule.{u}).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    chainIndexEmbedding.extendFunctor (CochainComplex IntegralModule.{u} ℤ)


private abbrev natFlip :=
  HomologicalComplex₂.flipFunctor IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ)

private abbrev natSingle := ChainComplex.single₀ IntegralModule.{u}

private abbrev cochainSingle := HomologicalComplex.single IntegralModule.{u} (ComplexShape.up ℤ) 0

private abbrev cochainExtend := chainIndexEmbedding.extendFunctor IntegralModule.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem singleMapEvaluation_hom_f_zero (q : ℕ) (L : IntegralChainComplex.{u}) :
    ((HomologicalComplex.singleMapHomologicalComplex
      (HomologicalComplex.eval IntegralModule.{u} (ComplexShape.down ℕ) q)
      (ComplexShape.down ℕ) 0).hom.app L).f 0 = 𝟙 (L.X q) := by
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def flipAxisIso : HorizontalAxis.{u} ⋙ natFlip.{u} ≅
    natSingle.{u}.mapHomologicalComplex (ComplexShape.down ℕ) := by
  let c := ComplexShape.down ℕ
  let V (q : ℕ) := HomologicalComplex.eval IntegralModule.{u} c q
  let I (L : IntegralChainComplex.{u}) (q : ℕ) :
      (natFlip.obj (HorizontalAxis.obj L)).X q ≅ (natSingle.mapHomologicalComplex c |>.obj L).X q :=
    (HomologicalComplex.singleMapHomologicalComplex (V q) c 0).app L
  refine NatIso.ofComponents (fun L ↦ HomologicalComplex.Hom.isoOfComponents (I L) ?_) ?_
  · intro i j _
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst n
      change (I L i).hom.f 0 ≫ (natSingle.map (L.d i j)).f 0 =
        L.d i j ≫ (I L j).hom.f 0
      erw [singleMapEvaluation_hom_f_zero, singleMapEvaluation_hom_f_zero,
        ChainComplex.single₀_map_f_zero, Category.id_comp]
    · have hz := (HomologicalComplex.isZero_single_obj_X c 0 (L.X j) n hn)
      exact hz.eq_of_tgt _ _
  · intro L M f
    apply HomologicalComplex.hom_ext
    intro q
    exact (HomologicalComplex.singleMapHomologicalComplex (V q) c 0).hom.naturality f

set_option backward.isDefEq.respectTransparency false in
private def extendNatSingleIso : natSingle.{u} ⋙ cochainExtend.{u} ≅ cochainSingle.{u} :=
  NatIso.ofComponents (fun M ↦ HomologicalComplex.extendSingleIso chainIndexEmbedding M 0 0 rfl)
    (by
      intro M N f
      apply HomologicalComplex.to_single_hom_ext
      simp only [HomologicalComplex.comp_f]
      change (HomologicalComplex.extendMap (natSingle.map f) chainIndexEmbedding).f 0 ≫
        (HomologicalComplex.extendSingleIso chainIndexEmbedding N 0 0 rfl).hom.f 0 =
        (HomologicalComplex.extendSingleIso chainIndexEmbedding M 0 0 rfl).hom.f 0 ≫
          (cochainSingle.map f).f 0
      have hz : chainIndexEmbedding.f 0 = (0 : ℤ) := rfl
      rw [HomologicalComplex.extendMap_f _ _ hz,
        HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_hom_f,
        HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])

private theorem cochainExtension_outside {i : ℤ} (hi : 0 < i) :
    ∀ n, chainIndexEmbedding.f n ≠ i := by
  intro n
  change -(n : ℤ) ≠ i
  omega

private theorem doubleCochainExtension_isZero (K : IntegralBicomplex.{u})
    (p q : ℤ) (h : 0 < p ∨ 0 < q) :
    IsZero (((doubleCochainExtension.obj K).X p).X q) := by
  let L := ((chainIndexEmbedding.extendFunctor IntegralModule.{u}).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj K
  by_cases hp : 0 < p
  · exact (HomologicalComplex.eval IntegralModule.{u} (ComplexShape.up ℤ) q).map_isZero
      (L.isZero_extend_X chainIndexEmbedding p (cochainExtension_outside hp))
  · have eq : chainIndexEmbedding.f (-p).toNat = p := by
      change -(Int.toNat (-p) : ℤ) = p
      omega
    have hq := h.resolve_left hp
    let e := (HomologicalComplex.eval IntegralModule.{u} (ComplexShape.up ℤ) q).mapIso
      (L.extendXIso chainIndexEmbedding eq)
    exact e.isZero_iff.mpr ((K.X (-p).toNat).isZero_extend_X chainIndexEmbedding q
      (cochainExtension_outside hq))

private theorem doubleCochainExtension_finiteDiagonals (K : IntegralBicomplex.{u}) :
    FiniteDiagonals (doubleCochainExtension.obj K) := by
  intro n
  let j : ℤ → Diagonal n := fun p ↦ ⟨(p, n - p), by omega⟩
  apply ((Set.finite_Icc n 0).image j).subset
  intro x hx
  have bounds : x.val.1 ≤ 0 ∧ x.val.2 ≤ 0 := by
    by_contra hn
    apply hx (doubleCochainExtension_isZero K x.val.1 x.val.2 ?_)
    omega
  have he := x.property
  refine ⟨x.val.1, ⟨by omega, bounds.1⟩, Subtype.ext (Prod.ext rfl ?_)⟩
  change n - x.val.1 = x.val.2
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem doubleCochainExtension_columnQuasiIso {K L : IntegralBicomplex.{u}}
    (f : K ⟶ L) (h : ∀ n, QuasiIso (f.f n)) (p : ℤ) :
    QuasiIso ((doubleCochainExtension.map f).f p) := by
  let E := chainIndexEmbedding.extendFunctor IntegralModule.{u}
  let F := E.mapHomologicalComplex (ComplexShape.down ℕ)
  by_cases hp : 0 < p
  · have hK := (F.obj K).isZero_extend_X chainIndexEmbedding p (cochainExtension_outside hp)
    have hL := (F.obj L).isZero_extend_X chainIndexEmbedding p (cochainExtension_outside hp)
    have hh : IsIso ((doubleCochainExtension.map f).f p) :=
      hK.isIso hL _
    exact quasiIso_of_isIso _
  · have eq : chainIndexEmbedding.f (-p).toNat = p := by
      change -(Int.toNat (-p) : ℤ) = p
      omega
    have hq := (HomologicalComplex.quasiIso_extendMap_iff (f.f (-p).toNat) chainIndexEmbedding).2
      (h (-p).toNat)
    let J := chainIndexEmbedding.extendFunctorCompEvalIso (CochainComplex IntegralModule.{u} ℤ) eq
    have comm := J.hom.naturality (F.map f)
    change (doubleCochainExtension.map f).f p ≫ (J.app (F.obj L)).hom =
      (J.app (F.obj K)).hom ≫ HomologicalComplex.extendMap (f.f (-p).toNat) chainIndexEmbedding at comm
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (J.app (F.obj K)) (J.app (F.obj L)) comm.symm)).mpr hq

private abbrev flippedCochainExtension : IntegralBicomplex.{u} ⥤ CochainBicomplex.{u} :=
  HomologicalComplex₂.flipFunctor IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⋙
    doubleCochainExtension



private abbrev cochainFlip :=
  HomologicalComplex₂.flipFunctor IntegralModule.{u} (ComplexShape.up ℤ) (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
private def cochainExtensionFlipIso :
    doubleCochainExtension.{u} ⋙ cochainFlip.{u} ≅ natFlip.{u} ⋙ doubleCochainExtension.{u} := by
  let n := ComplexShape.down ℕ
  let z := ComplexShape.up ℤ
  let V := IntegralModule.{u}
  let E := cochainExtend.{u}
  let A := E.mapHomologicalComplex n
  let B := E.mapHomologicalComplex z
  let P := chainIndexEmbedding.extendFunctor (HomologicalComplex V n)
  let Q := chainIndexEmbedding.extendFunctor (HomologicalComplex V z)
  let T := HomologicalComplex₂.flipFunctor V n z
  let U := HomologicalComplex₂.flipFunctor V z n
  let W := cochainFlip.{u}
  let tu : 𝟭 _ ≅ T ⋙ U := HomologicalComplex₂.flipEquivalenceUnitIso V n z
  let ww : W ⋙ W ≅ 𝟭 _ := HomologicalComplex₂.flipEquivalenceCounitIso V z z
  let b : B ⋙ W ≅ U ⋙ Q := innerCochainExtensionFlipIso z
  let q : Q ⋙ W ≅ T ⋙ B :=
    calc
      Q ⋙ W ≅ (𝟭 _ ⋙ Q) ⋙ W := Functor.isoWhiskerRight (Functor.leftUnitor _).symm _
      _ ≅ ((T ⋙ U) ⋙ Q) ⋙ W := Functor.isoWhiskerRight (Functor.isoWhiskerRight tu _) _
      _ ≅ (T ⋙ U ⋙ Q) ⋙ W := Functor.isoWhiskerRight (Functor.associator ..) _
      _ ≅ (T ⋙ B ⋙ W) ⋙ W := Functor.isoWhiskerRight (Functor.isoWhiskerLeft T b.symm) _
      _ ≅ ((T ⋙ B) ⋙ W) ⋙ W := Functor.isoWhiskerRight (Functor.associator ..).symm _
      _ ≅ (T ⋙ B) ⋙ W ⋙ W := Functor.associator ..
      _ ≅ (T ⋙ B) ⋙ 𝟭 _ := Functor.isoWhiskerLeft _ ww
      _ ≅ T ⋙ B := Functor.rightUnitor _
  exact calc
    (A ⋙ Q) ⋙ W ≅ A ⋙ Q ⋙ W := Functor.associator ..
    _ ≅ A ⋙ T ⋙ B := Functor.isoWhiskerLeft _ q
    _ ≅ (A ⋙ T) ⋙ B := (Functor.associator ..).symm
    _ ≅ (natFlip ⋙ P) ⋙ B := Functor.isoWhiskerRight (innerCochainExtensionFlipIso n) _
    _ ≅ natFlip ⋙ P ⋙ B := Functor.associator ..
    _ ≅ natFlip ⋙ A ⋙ Q := Functor.isoWhiskerLeft _ (mapCochainExtensionIso E)

private def flippedCochainExtensionFlipIso :
    flippedCochainExtension.{u} ⋙ cochainFlip.{u} ≅ doubleCochainExtension.{u} :=
  Functor.associator .. ≪≫ Functor.isoWhiskerLeft natFlip cochainExtensionFlipIso ≪≫
    (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex₂.flipEquivalenceCounitIso
      IntegralModule.{u} (ComplexShape.down ℕ) (ComplexShape.down ℕ)) _ ≪≫
    Functor.leftUnitor _

private abbrev cochainAxis :=
  cochainSingle.{u}.mapHomologicalComplex (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
private def regradedAxisIso :
    HorizontalAxis.{u} ⋙ flippedCochainExtension.{u} ≅ cochainExtend.{u} ⋙ cochainAxis.{u} :=
  let c := ComplexShape.down ℕ
  let O := chainIndexEmbedding.extendFunctor (CochainComplex IntegralModule.{u} ℤ)
  calc
    HorizontalAxis ⋙ flippedCochainExtension ≅
        (HorizontalAxis ⋙ natFlip) ⋙ doubleCochainExtension := (Functor.associator ..).symm
    _ ≅ natSingle.mapHomologicalComplex c ⋙ doubleCochainExtension :=
      Functor.isoWhiskerRight flipAxisIso _
    _ ≅ (natSingle.mapHomologicalComplex c ⋙ cochainExtend.mapHomologicalComplex c) ⋙ O :=
      (Functor.associator ..).symm
    _ ≅ cochainSingle.mapHomologicalComplex c ⋙ O :=
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso extendNatSingleIso c) O
    _ ≅ cochainExtend ⋙ cochainAxis := (mapCochainExtensionIso cochainSingle).symm

private abbrev CochainTotal := HomologicalComplex₂.totalFunctor IntegralModule.{u}
  (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

open AugmentedDoubleComplexComparison in
set_option backward.isDefEq.respectTransparency false in
private def cochainAxisTotalIso : 𝟭 (CochainComplex IntegralModule.{u} ℤ) ≅
    cochainAxis.{u} ⋙ CochainTotal.{u} :=
  NatIso.ofComponents (fun L ↦ by
    have := AugmentedDoubleComplexComparison.axisInclusion_isIso L
    exact asIso (AugmentedDoubleComplexComparison.axisInclusion L)) (by
    intro L M f
    apply HomologicalComplex.hom_ext
    intro n
    let K := AugmentedDoubleComplexComparison.axisComplex L
    let K' := AugmentedDoubleComplexComparison.axisComplex M
    let g := cochainAxis.map f
    change f.f n ≫ ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (M.X n)).inv ≫
      K'.ιTotal (ComplexShape.up ℤ) n 0 n (Int.add_zero n)) =
        (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X n)).inv ≫
          K.ιTotal (ComplexShape.up ℤ) n 0 n (Int.add_zero n)) ≫
          (HomologicalComplex₂.total.map g (ComplexShape.up ℤ)).f n)
    rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
    change _ = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X n)).inv ≫
      (cochainSingle.map (f.f n)).f 0 ≫ _
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl)

private def regradedAxisTotalIso :
    HorizontalAxis.{u} ⋙ flippedCochainExtension.{u} ⋙ CochainTotal.{u} ≅ cochainExtend.{u} :=
  (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight regradedAxisIso CochainTotal ≪≫
    Functor.associator .. ≪≫ Functor.isoWhiskerLeft cochainExtend cochainAxisTotalIso.symm ≪≫
      Functor.rightUnitor _

/-- The augmentation to the total simplicial set induces a quasi-isomorphism
after regrading the row resolution as a cochain double complex. -/
theorem cochainPreimageAugmentation_quasiIso {E B : SSet.{u}} (p : E ⟶ B) :
    QuasiIso (HomologicalComplex₂.total.map
      (flippedCochainExtension.map (simplexPreimageBicomplexAugmentation p)) (ComplexShape.up ℤ)) := by
  apply double_complex_comparison
  · apply doubleCochainExtension_finiteDiagonals
  · apply doubleCochainExtension_finiteDiagonals
  · left
    exact doubleCochainExtension_columnQuasiIso _ (simplexPreimageBicomplexAugmentation_rowQuasiIso p)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A quasi-isomorphism on the horizontal-homology complexes of the flipped
model gives a quasi-isomorphism on totalizations. The finite filtrations are
the row filtrations, so their second pages have the specified iterated homology. -/
theorem cochainTotal_quasiIso_of_secondPage {K L : CochainBicomplex.{u}}
    (hK : FiniteDiagonals K) (hL : FiniteDiagonals L) (f : K ⟶ L)
    (hf : ∀ q, QuasiIso (DoubleComplexFirstPages.verticalHomologyMap K.flip
      ((HomologicalComplex₂.flipFunctor IntegralModule.{u} (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).map f) q)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) := by
  obtain ⟨_, F, _, hF, _, _⟩ := FiniteDiagonalFiltrations.filtrations K hK
  obtain ⟨_, G, _, hG, _, _⟩ := FiniteDiagonalFiltrations.filtrations L hL
  obtain ⟨g, hg⟩ := formula_filteredMap K L Prod.snd F G hF hG f
  let D := FilteredPage.pageData F
  let E := FilteredPage.pageData G
  let M := FilteredPageFunctoriality.mapData g D E
  have hpage (p n : ℤ) : IsIso (M.map 2 p n) := by
    let q := n - p
    have hn : n = p + q := by dsimp [q]; omega
    have h (p q : ℤ) : IsIso (M.map 2 p (p + q)) := by
      let e := DoubleComplexFirstPages.rowSecondIso L G hG E p q
      have he := DoubleComplexFirstPages.rowSecondIso_naturality K F hF G hG
        D E f g hg M p q
      change M.map 2 p (p + q) ≫ e.hom = _ at he
      have hc : IsIso (M.map 2 p (p + q) ≫ e.hom) := by
        rw [he]
        let a := DoubleComplexFirstPages.verticalHomologyMap K.flip
          ((HomologicalComplex₂.flipFunctor IntegralModule.{u} (ComplexShape.up ℤ)
            (ComplexShape.up ℤ)).map f) q
        have ha : IsIso (HomologicalComplex.homologyMap a p) :=
          (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hf q) p)
        exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _ e.hom
    exact hn ▸ h p q
  have ht := FiniteTargetComparison.target_isomorphisms g
    (formula_finite K hK _ (Or.inr rfl) F hF)
    (formula_finite L hL _ (Or.inr rfl) G hG) D E M 2 (by omega) hpage
  rw [quasiIso_iff]
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ n).2
  obtain ⟨e, he, _⟩ := ht n
  rw [← hg, ← he]
  infer_instance



private abbrev verticalCohomology (j : ℤ) :=
  HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.up ℤ) j

private abbrev verticalHomology (q : ℕ) :=
  HomologicalComplex.homologyFunctor IntegralModule.{u} (ComplexShape.down ℕ) q

set_option backward.isDefEq.respectTransparency false in
private def doubleExtensionVerticalHomologyIso {q : ℕ} {j : ℤ} (h : chainIndexEmbedding.f q = j) :
    doubleCochainExtension.{u} ⋙ (verticalCohomology.{u} j).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (verticalHomology.{u} q).mapHomologicalComplex (ComplexShape.down ℕ) ⋙ cochainExtend.{u} := by
  let n := ComplexShape.down ℕ
  let z := ComplexShape.up ℤ
  let E := cochainExtend.{u}
  let U := E.mapHomologicalComplex n
  let V := chainIndexEmbedding.extendFunctor (CochainComplex IntegralModule.{u} ℤ)
  let H := verticalCohomology.{u} j
  let e : E ⋙ H ≅ verticalHomology.{u} q :=
    NatIso.ofComponents (fun K ↦ K.extendHomologyIso chainIndexEmbedding h)
      (fun f ↦ HomologicalComplex.extendHomologyIso_hom_naturality f chainIndexEmbedding h)
  exact calc
    (U ⋙ V) ⋙ H.mapHomologicalComplex z ≅ U ⋙ V ⋙ H.mapHomologicalComplex z := Functor.associator ..
    _ ≅ U ⋙ H.mapHomologicalComplex n ⋙ E := Functor.isoWhiskerLeft _ (mapCochainExtensionIso H)
    _ ≅ (U ⋙ H.mapHomologicalComplex n) ⋙ E := (Functor.associator ..).symm
    _ ≅ (verticalHomology q).mapHomologicalComplex n ⋙ E :=
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e n) E

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem cochainTotal_quasiIso_of_horizontalHomology {K L : IntegralBicomplex.{u}} (f : K ⟶ L)
    (h : ∀ q : ℕ, QuasiIso (((verticalHomology q).mapHomologicalComplex (ComplexShape.down ℕ)).map f)) :
    QuasiIso (CochainTotal.map (flippedCochainExtension.map f)) := by
  apply cochainTotal_quasiIso_of_secondPage
  · apply doubleCochainExtension_finiteDiagonals
  · apply doubleCochainExtension_finiteDiagonals
  intro j
  let G := (verticalCohomology.{u} j).mapHomologicalComplex (ComplexShape.up ℤ)
  let F := doubleCochainExtension.{u} ⋙ G
  let e := Functor.isoWhiskerRight flippedCochainExtensionFlipIso G
  have hh : QuasiIso (F.map f) := by
    by_cases hj : 0 < j
    · have hzK (i : ℤ) : IsZero ((F.obj K).X i) := by
        apply HomologicalComplex.ExactAt.isZero_homology
        apply HomologicalComplex.ExactAt.of_isZero
        exact doubleCochainExtension_isZero K i j (Or.inr hj)
      have hzL (i : ℤ) : IsZero ((F.obj L).X i) := by
        apply HomologicalComplex.ExactAt.isZero_homology
        apply HomologicalComplex.ExactAt.of_isZero
        exact doubleCochainExtension_isZero L i j (Or.inr hj)
      have : ∀ i, IsIso ((F.map f).f i) := fun i ↦ (hzK i).isIso (hzL i) _
      have : IsIso (F.map f) := HomologicalComplex.Hom.isIso_of_components _
      exact quasiIso_of_isIso _
    · have eq : chainIndexEmbedding.f (-j).toNat = j := by
        change -(Int.toNat (-j) : ℤ) = j
        omega
      let a := doubleExtensionVerticalHomologyIso.{u} eq
      let hmap := ((verticalHomology (-j).toNat).mapHomologicalComplex (ComplexShape.down ℕ)).map f
      have hh' := (HomologicalComplex.quasiIso_extendMap_iff hmap chainIndexEmbedding).mpr (h (-j).toNat)
      exact (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (a.app K) (a.app L) (a.hom.naturality f).symm)).mpr hh'
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm)).mpr hh

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to compare the chosen stage with the total cochain resolution.
The augmentation back to the total simplicial set is a quasi-isomorphism. -/
theorem preimageProjection_homologyIso_of_cochainEntry {E B : SSet.{u}} (p : E ⟶ B)
    (σ : SimplexIndex B)
    (hentry : QuasiIso (CochainTotal.map
      (flippedCochainExtension.map (simplexPreimageBicomplexEntry p σ)))) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p (representedSimplex σ))) := by
  let f := normalizedIntegralChains.map (pullback.fst p (representedSimplex σ))
  let F := flippedCochainExtension ⋙ CochainTotal
  have hstage : QuasiIso (F.map (simplexPreimageBicomplexEntry p σ)) := hentry
  have haug : QuasiIso (F.map (simplexPreimageBicomplexAugmentation p)) :=
    cochainPreimageAugmentation_quasiIso p
  have hh : QuasiIso (F.map (HorizontalAxis.map f)) := by
    have hcomp := congrArg F.map (simplexPreimageBicomplexEntry_augmentsToProjection p σ)
    rw [F.map_comp] at hcomp
    exact hcomp ▸ (quasiIso_comp
      (F.map (simplexPreimageBicomplexEntry p σ)) (F.map (simplexPreimageBicomplexAugmentation p)))
  let e := regradedAxisTotalIso.{u}
  have he := e.hom.naturality f
  change F.map (HorizontalAxis.map f) ≫ (e.app _).hom =
    (e.app _).hom ≫ HomologicalComplex.extendMap f chainIndexEmbedding at he
  have hh' : QuasiIso (HomologicalComplex.extendMap f chainIndexEmbedding) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _) he.symm)).mp hh
  have hf := (HomologicalComplex.quasiIso_extendMap_iff f chainIndexEmbedding).1 hh'
  exact (quasiIsoAt_iff_isIso_homologyMap f q).mp ((quasiIso_iff f).mp hf q)

/-- The remaining comparison is the inclusion at the actual base vertex.
The result uses the canonical first projection in the Props of the Specs. -/
theorem vertexPreimageHomology_of_cochainEntry {E B : SSet.{u}} (p : E ⟶ B)
    (b : (Δ[0] : SSet.{u}) ⟶ B)
    (hentry : QuasiIso (CochainTotal.map
      (flippedCochainExtension.map (simplexPreimageBicomplexEntry p (vertexIndex b))))) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p b)) :=
  (congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ B ↦
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p a)))
      (representedSimplex_vertexIndex b)).mp
        (preimageProjection_homologyIso_of_cochainEntry p (vertexIndex b) hentry q)


/-- The geometric input remaining for the vertex comparison is the uniqueness
of simplex paths and the constant-coefficient homology of the index nerve. -/
theorem vertexPreimageHomology_of_indexComparison {E B : SSet.{u}} (p : E ⟶ B)
    (hp : HasHomologyTransport p) (b : (Δ[0] : SSet.{u}) ⟶ B)
    (paths : ∀ x y : FreeGroupoid (SimplexIndex B), Unique (x ⟶ y))
    (h : ∀ M : IntegralModule.{u}, QuasiIso (vertexChains (vertexIndex b) M)) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (pullback.fst p b)) := by
  apply vertexPreimageHomology_of_cochainEntry
  apply cochainTotal_quasiIso_of_horizontalHomology
  intro j
  exact preimageEntry_horizontalHomology_quasiIso hp (vertexIndex b) j paths (h _)

end CochainTotalComparison

/-- The vertex preimage over a weakly contractible base maps to the total
simplicial set by an integral homology isomorphism. -/
theorem vertexPreimageHomology : HomologyFibrationContractibleBaseSpec.vertexPreimageHomology.{u} := by
  intro E B p hp hB b q
  have hindex := contractibleRealization (simplexIndex_weaklyContractible hB)
  exact vertexPreimageHomology_of_indexComparison p hp b
    (fun x y ↦ Classical.choice (NerveMonodromy.freeGroupoidUnique (SimplexIndex B) hindex x y))
    (NerveVertexHomology.vertexChains_quasiIso hindex (vertexIndex b)) q

end KTheoryFoundations.HomologyFibrationContractibleBase

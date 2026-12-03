import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

noncomputable section

open CategoryTheory Limits Opposite Convexity MonoidalCategory
open scoped Simplicial Topology

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Topology

abbrev SimplicialSpace := @ReducedBarSpec.SimplicialSpace
abbrev ReducedSpace := @ReducedBarSpec.ReducedSpace
abbrev realizeSimplicialSpace := @ReducedBarSpec.realize
abbrev realizeSimplicialSpaceMap := @ReducedBarSpec.realizeMap
abbrev barRealizationFunctor := @ReducedBarSpec.barRealizationFunctor
abbrev barCharacteristic := @ReducedBarSpec.characteristic
abbrev barBasepoint := @ReducedBarSpec.basepoint
abbrev barEdge := @ReducedBarSpec.edge
abbrev groupCompletion := @ReducedBarSpec.groupCompletion
abbrev barMonoidalUnit := @ReducedBarSpec.monoidalUnit
abbrev groupCompletionUnit := @ReducedBarSpec.completionUnit
abbrev groupCompletionMap := @ReducedBarSpec.completionMap
abbrev TopologicalMonoid := @ReducedBarSpec.TopologicalMonoid
abbrev BarModules := @ReducedBarSpec.BarModules
abbrev BarHom := @ReducedBarSpec.BarHom
abbrev barLevel := @ReducedBarSpec.barLevel
abbrev barOperator := @ReducedBarSpec.barOperator
abbrev twoSidedBar := @ReducedBarSpec.twoSidedBar
abbrev twoSidedBarMap := @ReducedBarSpec.twoSidedBarMap
abbrev reducedBar := @ReducedBarSpec.reducedBar
abbrev reducedBarMap := @ReducedBarSpec.reducedBarMap
abbrev barAugmentation := @ReducedBarSpec.augmentation
abbrev realizedBarAugmentation := @ReducedBarSpec.realizedAugmentation
abbrev strictBarOneSimplex := @ReducedBarSpec.oneSimplex
abbrev strictCompletionUnit := @ReducedBarSpec.strictCompletionUnit
abbrev regularLeftModules := @ReducedBarSpec.regularLeftModules
abbrev leftBarModules := @ReducedBarSpec.leftBarModules
abbrev barPower := @ReducedBarSpec.barPower
abbrev reducedBarPower := @ReducedBarSpec.reducedBarPower
abbrev ReducedSimplicialBar := @ReducedBarSpec.ReducedSimplicialBar
abbrev IsBarSegal := @ReducedBarSpec.IsSegal
abbrev barSegalMap := @ReducedBarSpec.segalMap
abbrev realizedBarRows := @ReducedBarSpec.realizedRows
abbrev realizedBarRowsMap := @ReducedBarSpec.realizedRowsMap
abbrev barBisimplicialSet := @ReducedBarSpec.barBisimplicialSet
abbrev barBisimplicialMap := @ReducedBarSpec.barBisimplicialMap
/-- The prescribed right and left coherent module diagrams over the reduced bar. -/
abbrev CoherentTwoSidedBar := @ReducedBarSpec.CoherentTwoSidedBar
/-- The degreewise product condition for the strict pullback presentation. -/
abbrev IsTwoSidedBarSegal := @ReducedBarSpec.IsTwoSidedSegal
abbrev twoSidedSegalMap := @ReducedBarSpec.twoSidedSegalMap
abbrev coherentTwoSidedRealization := @ReducedBarSpec.coherentTwoSidedRealization
abbrev coherentBarAugmentation := @ReducedBarSpec.coherentAugmentation
abbrev singularReducedBar := @ReducedBarSpec.singularBar
abbrev singularBarComparison := @ReducedBarSpec.singularBarComparison
abbrev MonoidalString := @ReducedBarSpec.MonoidalString
abbrev monoidalBarCategories := @ReducedBarSpec.monoidalBarCategories
abbrev monoidalBarCategoriesMap := @ReducedBarSpec.monoidalBarCategoriesMap
abbrev monoidalCategoryBar := @ReducedBarSpec.monoidalCategoryBar
abbrev monoidalCategoryBarMap := @ReducedBarSpec.monoidalCategoryBarMap
abbrev monoidalCategorySpace := @ReducedBarSpec.monoidalCategorySpace
abbrev monoidalCategorySpaceMap := @ReducedBarSpec.monoidalCategorySpaceMap
abbrev monoidalCategoryUnit := @ReducedBarSpec.monoidalCategoryUnit
abbrev monoidalFirstRowComparison := @ReducedBarSpec.monoidalFirstRowComparison
abbrev monoidalClassifyingUnit := @ReducedBarSpec.monoidalClassifyingUnit
abbrev monoidalFirstRowLiftMapIso := @ReducedBarSpec.MonoidalString.firstRowLiftMapIso

theorem barCharacteristic_relation : ReducedBarSpec.barCharacteristicRelation.{u} :=
  ReducedBarSpec.characteristic_relation

theorem barCharacteristic_natural : ReducedBarSpec.barCharacteristicNaturality.{u} :=
  @ReducedBarSpec.realizeMap_characteristic

theorem groupCompletionUnit_natural : ReducedBarSpec.unitNaturality.{u} := by
  intro X Y _ _ f x
  ext t
  exact ReducedBarSpec.realizeMap_characteristic f ⦋1⦌ x _

theorem groupCompletionUnit_basepoint : ReducedBarSpec.unitPreservesBasepoint.{u} := by
  intro X _
  ext t
  exact (ReducedBarSpec.characteristic_relation X.space
    (SimplexCategory.σ (0 : Fin 1)) X.zero _).trans
      (congrArg (fun p ↦ barCharacteristic X.space ⦋0⦌ (X.zero, p))
        (Subsingleton.elim _ _))

theorem strictCompletionUnit_basepoint : ReducedBarSpec.strictMonoidalSpaceUnit.{u} := by
  intro M
  have := M.monoid
  let one : M.space := @One.one _ M.monoid.toOne
  have : CompactlyGeneratedSpace ((reducedBar M).space.obj (op ⦋1⦌)) :=
    ReducedBarSpec.kification_cg
      (TopCat.of (PUnit.{u + 1} × (Fin 1 → M.space) × PUnit.{u + 1}))
  have h : strictBarOneSimplex M one = barMonoidalUnit (reducedBar M) := by
    apply Prod.ext
    · exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · apply Prod.ext
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        symm
        let σ := SimplexCategory.σ (0 : Fin 1)
        have hv (k : ℕ) : ReducedBarSpec.vertexIndex σ k = 0 :=
          Nat.eq_zero_of_le_zero (ReducedBarSpec.vertexIndex_le σ k)
        have hb :
            (barOperator M (ReducedBarSpec.trivialModules M) σ
              (PUnit.unit, Fin.elim0, PUnit.unit)).2.1 0 = one := by
          simp only [barOperator, ReducedBarSpec.barOperator, hv, Nat.sub_self,
            ReducedBarSpec.block_zero]
          rfl
        exact hb
      · exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  unfold ReducedBarSpec.strictCompletionUnit
  rw [ContinuousMap.comp_apply]
  exact (congrArg (groupCompletionUnit (reducedBar M)) h).trans
    (groupCompletionUnit_basepoint (reducedBar M))

theorem monoidalCategory_segal : ReducedBarSpec.monoidalCategorySegal.{u} := by
  intro C _ _ n
  infer_instance

theorem monoidalCategory_segalCoordinates :
    ReducedBarSpec.monoidalCategorySegalCoordinates.{u} := by
  intro C _ _ n i
  rfl

private theorem realizedNerveMap_vertex {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (x : C) :
    realization.map (nerveMap F) (classifyingVertex x) = classifyingVertex (F.obj x) := by
  calc
    _ = vertex ((nerveMap F).app (op ⦋0⦌) (ComposableArrows.mk₀ x)) :=
      vertexNaturality (nerveMap F) (ComposableArrows.mk₀ x)
    _ = _ := by rw [nerveMap_app_mk₀]; rfl

theorem monoidalClassifyingUnit_basepoint : ReducedBarSpec.categoryUnitAtUnit.{u} := by
  intro C _ _
  let X := monoidalCategorySpace C
  have : CompactlyGeneratedSpace (X.space.obj (op ⦋1⦌)) :=
    ReducedBarSpec.kification_cg (SSet.toTop.obj ((monoidalCategoryBar C).rows.obj (op ⦋1⦌)))
  have h₁ : monoidalFirstRowComparison C (classifyingVertex (𝟙_ C)) =
      classifyingVertex (ReducedBarSpec.MonoidalString.unit C ⦋1⦌) := by
    have he : (ReducedBarSpec.MonoidalString.firstRowLift C).obj (𝟙_ C) =
        ReducedBarSpec.MonoidalString.unit C ⦋1⦌ := by
      classical
      simp [ReducedBarSpec.MonoidalString.firstRowLift, ReducedBarSpec.MonoidalString.firstRowObject]
    exact (realizedNerveMap_vertex (ReducedBarSpec.MonoidalString.firstRowLift C) _).trans
      (congrArg classifyingVertex he)
  have h₂ : barMonoidalUnit X = classifyingVertex (ReducedBarSpec.MonoidalString.unit C ⦋1⦌) := by
    let q := classifyingVertex (ReducedBarSpec.MonoidalString.unit C ⦋0⦌)
    have hq : X.zero = q := (X.eq_zero q).symm
    exact (congrArg (X.space.map (SimplexCategory.σ (0 : Fin 1)).op) hq).trans
      (realizedNerveMap_vertex
        (ReducedBarSpec.MonoidalString.restrict (SimplexCategory.σ (0 : Fin 1))) _)
  exact (congrArg (groupCompletionUnit X) (h₁.trans h₂.symm)).trans
    (groupCompletionUnit_basepoint X)

open CartesianMonoidalCategory

abbrev BarSide := ReducedBarSpec.BarSide
abbrev BarModuleDiagram := @ReducedBarSpec.BarModuleDiagram
abbrev barModulePullback := @ReducedBarSpec.barModulePullback
abbrev barRightProjection := @ReducedBarSpec.barRightProjection
abbrev barLeftProjection := @ReducedBarSpec.barLeftProjection
abbrev coherentTwoSidedBar := @ReducedBarSpec.coherentTwoSidedBar
abbrev coherentTwoSidedChart := @ReducedBarSpec.coherentTwoSidedChart
abbrev coherentTwoSidedZeroIso := @ReducedBarSpec.coherentTwoSidedZeroIso
abbrev coherentTwoSidedBarMap := @ReducedBarSpec.coherentTwoSidedBarMap
abbrev coherentLeftBar := @ReducedBarSpec.coherentLeftBar
abbrev coherentLeftBarIso := @ReducedBarSpec.coherentLeftBarIso
abbrev leftBarSpineIso := @ReducedBarSpec.leftBarSpineIso
abbrev coherentRightBar := @ReducedBarSpec.coherentRightBar
abbrev coherentRightBarIso := @ReducedBarSpec.coherentRightBarIso
abbrev regularCoherentLeftModule := @ReducedBarSpec.regularCoherentLeftModule
abbrev splitFinalBarEdge := @ReducedBarSpec.splitFinalBarEdge
abbrev singularBarModule := @ReducedBarSpec.singularBarModule
/-- The two-sided rows for arbitrary coherent actions, formed as mapping-path pullbacks. -/
abbrev derivedCoherentTwoSidedRows := @ReducedBarSpec.derivedCoherentTwoSidedRows
abbrev derivedBarRightProjection := @ReducedBarSpec.derivedBarRightProjection
abbrev derivedBarLeftProjection := @ReducedBarSpec.derivedBarLeftProjection
abbrev derivedBarPath := @ReducedBarSpec.derivedBarPath
abbrev derivedCoherentTwoSidedRealization := @ReducedBarSpec.derivedCoherentTwoSidedRealization
abbrev derivedCoherentBarAugmentation := @ReducedBarSpec.derivedCoherentBarAugmentation
abbrev realizedBarPower := @ReducedBarSpec.realizedBarPower
abbrev realizedBarPowerComparison := @ReducedBarSpec.realizedBarPowerComparison
abbrev realizedBarSegalMap := @ReducedBarSpec.realizedBarSegalMap
abbrev derivedTwoSidedSegalMap := @ReducedBarSpec.derivedTwoSidedSegalMap
abbrev derivedTwoSidedZeroIso := @ReducedBarSpec.derivedTwoSidedZeroIso
abbrev derivedBarRightVertex := @ReducedBarSpec.derivedBarRightVertex
abbrev derivedBarLeftVertex := @ReducedBarSpec.derivedBarLeftVertex
abbrev derivedBarBaseHomotopy := @ReducedBarSpec.derivedBarBaseHomotopy
abbrev derivedBarAugmentationRows := @ReducedBarSpec.derivedBarAugmentationRows
abbrev derivedCoherentTwoSidedBarMap := @ReducedBarSpec.derivedCoherentTwoSidedBarMap
abbrev derivedCoherentTwoSidedRealizationMap := @ReducedBarSpec.derivedCoherentTwoSidedRealizationMap

namespace BarSide
export ReducedBarSpec.BarSide (right left input output)
end BarSide

namespace BarModuleDiagram

variable {X : ReducedSimplicialBar.{u}} {side : BarSide}

abbrev space (P : BarModuleDiagram X side) := ReducedBarSpec.BarModuleDiagram.space P

abbrev vertex (P : BarModuleDiagram X side) {n : SimplexCategory} (i : Fin (n.len + 1)) :=
  ReducedBarSpec.BarModuleDiagram.vertex P i

abbrev chart (P : BarModuleDiagram X side) (n : SimplexCategory) :=
  ReducedBarSpec.BarModuleDiagram.chart P n

abbrev spineChart (P : BarModuleDiagram X side) (n : ℕ) :=
  ReducedBarSpec.BarModuleDiagram.spineChart P n

abbrev IsSegal (P : BarModuleDiagram X side) := ReducedBarSpec.BarModuleDiagram.IsSegal P

abbrev HasFibrantCharts (P : BarModuleDiagram X side) :=
  ReducedBarSpec.BarModuleDiagram.HasFibrantCharts P

abbrev action (P : BarModuleDiagram X side) := ReducedBarSpec.BarModuleDiagram.action P

abbrev trivial := ReducedBarSpec.BarModuleDiagram.trivial

abbrev Hom {Y : ReducedSimplicialBar.{u}} (P : BarModuleDiagram X side)
    (Q : BarModuleDiagram Y side) (baseMap : X.rows ⟶ Y.rows) :=
  ReducedBarSpec.BarModuleDiagram.Hom P Q baseMap

abbrev realizedRows (P : BarModuleDiagram X side) := ReducedBarSpec.BarModuleDiagram.realizedRows P

abbrev realizedAugmentation (P : BarModuleDiagram X side) :=
  ReducedBarSpec.BarModuleDiagram.realizedAugmentation P

end BarModuleDiagram

open ReducedBarSpec (appendLastMap appendLastMap_last appendLastMap_castSucc includeBeforeLast)

section ModulePullback

variable {X : ReducedSimplicialBar.{u}}
  (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)

@[reassoc]
theorem barProjection_over :
    barRightProjection R L ≫ R.augmentation = barLeftProjection R L ≫ L.augmentation := by
  ext1 n
  exact pullback.condition

@[reassoc]
theorem coherentTwoSidedBar_rightVertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    (coherentTwoSidedBar R L).rows.map (SimplexCategory.const ⦋0⦌ n i).op ≫
      (coherentTwoSidedBar R L).rightProjection =
    (barRightProjection R L).app (op n) ≫ R.vertex i :=
  (barRightProjection R L).naturality _

@[reassoc]
theorem coherentTwoSidedBar_leftVertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    (coherentTwoSidedBar R L).rows.map (SimplexCategory.const ⦋0⦌ n i).op ≫
      (coherentTwoSidedBar R L).leftProjection =
    (barLeftProjection R L).app (op n) ≫ L.vertex i :=
  (barLeftProjection R L).naturality _

/-- The first outer face on the right factor is the prescribed right action
on the restriction to the first edge. -/
@[reassoc]
theorem coherentTwoSidedBar_rightFace (n : ℕ) :
    let E := coherentTwoSidedBar R L
    E.rows.map (SimplexCategory.δ (0 : Fin (n + 2))).op ≫
      E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ≫ E.rightProjection =
    E.rows.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))).op ≫
      (barRightProjection R L).app (op ⦋1⦌) ≫ R.action := by
  dsimp only [BarModuleDiagram.action, ReducedBarSpec.BarModuleDiagram.action, BarSide.output]
  rw [← coherentTwoSidedBar_rightVertex R L (n := ⦋1⦌), ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  congr 2

/-- The last outer face on the left factor is the prescribed left action
on the restriction to the last edge. -/
@[reassoc]
theorem coherentTwoSidedBar_leftFace (n : ℕ) :
    let E := coherentTwoSidedBar R L
    E.rows.map (SimplexCategory.δ (Fin.last (n + 1))).op ≫
      E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op ≫ E.leftProjection =
    E.rows.map (SimplexCategory.mkOfSucc (Fin.last n)).op ≫
      (barLeftProjection R L).app (op ⦋1⦌) ≫ L.action := by
  dsimp only [BarModuleDiagram.action, ReducedBarSpec.BarModuleDiagram.action, BarSide.output]
  rw [← coherentTwoSidedBar_leftVertex R L (n := ⦋1⦌), ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  congr 2
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext
  ext i
  have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst i
  change ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom (Fin.last n) : ℕ) = n
  change ((Fin.last (n + 1)).succAbove (Fin.last n) : ℕ) = n
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)]
  rfl

private def rightChartProjection (n : SimplexCategory) :
    R.space ⊗ (X.rows.obj (op n) ⊗ L.space) ⟶ X.rows.obj (op n) ⊗ R.space :=
  lift (snd _ _ ≫ fst _ _) (fst _ _)

@[reassoc (attr := simp)]
private theorem coherentTwoSidedChart_right (n : SimplexCategory) :
    coherentTwoSidedChart R L n ≫ rightChartProjection R L n =
      (barRightProjection R L).app _ ≫ R.chart n := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [ReducedBarSpec.coherentTwoSidedChart, rightChartProjection,
      ReducedBarSpec.BarModuleDiagram.chart, BarSide.input]

@[reassoc (attr := simp)]
private theorem coherentTwoSidedChart_left (n : SimplexCategory) :
    coherentTwoSidedChart R L n ≫ snd _ _ = (barLeftProjection R L).app _ ≫ L.chart n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [ReducedBarSpec.coherentTwoSidedChart, ReducedBarSpec.BarModuleDiagram.chart,
      ReducedBarSpec.barRightProjection, ReducedBarSpec.barLeftProjection, pullback.condition]
  · simp [ReducedBarSpec.coherentTwoSidedChart, ReducedBarSpec.BarModuleDiagram.chart, BarSide.input]

/-- The two one-sided charts combine by pullback over their common base.
In the fibrant presentation the one-sided charts lift against monomorphisms,
so the resulting product chart has the same lifting property. -/
theorem coherentTwoSidedChart_lifts (n : SimplexCategory)
    (hR : (MorphismProperty.monomorphisms SSet.{u}).rlp (R.chart n))
    (hL : (MorphismProperty.monomorphisms SSet.{u}).rlp (L.chart n)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coherentTwoSidedChart R L n) := by
  intro A B i hi
  have := hR i hi
  have := hL i hi
  constructor
  intro a b square
  let r₀ := (barRightProjection R L).app (op n)
  let l₀ := (barLeftProjection R L).app (op n)
  let p := rightChartProjection R L n
  have sr : CommSq (a ≫ r₀) i (R.chart n) (b ≫ p) := ⟨by
    rw [Category.assoc, ← coherentTwoSidedChart_right, ← Category.assoc, square.w, Category.assoc]⟩
  have sl : CommSq (a ≫ l₀) i (L.chart n) (b ≫ snd _ _) := ⟨by
    rw [Category.assoc, ← coherentTwoSidedChart_left, ← Category.assoc, square.w, Category.assoc]⟩
  have over : sr.lift ≫ R.augmentation.app (op n) = sl.lift ≫ L.augmentation.app (op n) := by
    have hr := congrArg (fun f ↦ f ≫ fst _ _) sr.fac_right
    have hl := congrArg (fun f ↦ f ≫ fst _ _) sl.fac_right
    simp only [Category.assoc, ReducedBarSpec.BarModuleDiagram.chart, lift_fst] at hr hl
    rw [hr, hl]
    simp [p, rightChartProjection]
  refine ⟨⟨pullback.lift sr.lift sl.lift over, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst, r₀, ReducedBarSpec.barRightProjection]
        using sr.fac_left
    · simpa only [Category.assoc, pullback.lift_snd, l₀, ReducedBarSpec.barLeftProjection]
        using sl.fac_left
  · have hr := congrArg (fun f ↦ f ≫ snd _ _) sr.fac_right
    simp only [Category.assoc, ReducedBarSpec.BarModuleDiagram.chart, lift_snd] at hr
    apply CartesianMonoidalCategory.hom_ext
    · simpa [ReducedBarSpec.coherentTwoSidedChart, ReducedBarSpec.barRightProjection,
        BarSide.input, p, rightChartProjection] using hr
    · rw [Category.assoc, coherentTwoSidedChart_left]
      simpa only [← Category.assoc, l₀, ReducedBarSpec.barLeftProjection, pullback.lift_snd]
        using sl.fac_right

/-- The spine map applies the Segal comparison only to the middle factor. -/
theorem coherentTwoSidedBar_segalMap (n : ℕ) :
    twoSidedSegalMap (coherentTwoSidedBar R L) n =
      coherentTwoSidedChart R L ⦋n⦌ ≫ (R.space ◁ (barSegalMap X n ▷ L.space)) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro p
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact congrArg (fun f ↦ f.app k p) (coherentTwoSidedBar_rightVertex R L (n := ⦋n⦌) 0)
  · exact congrArg (fun f ↦ f.app k p)
      (coherentTwoSidedBar_leftVertex R L (n := ⦋n⦌) (Fin.last n))

private theorem sSetTensorMap_lifts {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B')
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f)
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (f ⊗ₘ g) := by
  intro U V i hi
  have := hf i hi
  have := hg i hi
  constructor
  intro a b c
  have c₁ : CommSq (a ≫ fst _ _) i f (b ≫ fst _ _) := ⟨by
    simpa [Category.assoc] using congrArg (fun h ↦ h ≫ fst _ _) c.w⟩
  have c₂ : CommSq (a ≫ snd _ _) i g (b ≫ snd _ _) := ⟨by
    simpa [Category.assoc] using congrArg (fun h ↦ h ≫ snd _ _) c.w⟩
  refine ⟨⟨lift c₁.lift c₂.lift, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- In a fibrant Segal presentation the product comparison of the constructed
bar is a trivial Kan fibration in every degree. -/
theorem coherentTwoSidedBar_segalLifts (n : ℕ) (hR : R.HasFibrantCharts)
    (hL : L.HasFibrantCharts)
    (hX : (MorphismProperty.monomorphisms SSet.{u}).rlp (barSegalMap X n)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (twoSidedSegalMap (coherentTwoSidedBar R L) n) := by
  rw [coherentTwoSidedBar_segalMap]
  apply MorphismProperty.comp_mem _ _ _ (coherentTwoSidedChart_lifts R L ⦋n⦌ (hR _) (hL _))
  exact sSetTensorMap_lifts (𝟙 _) _ (MorphismProperty.rlp_of_isIso _ _)
    (sSetTensorMap_lifts _ (𝟙 _) hX (MorphismProperty.rlp_of_isIso _ _))

@[reassoc]
theorem coherentTwoSidedBarMap_over {Y : ReducedSimplicialBar.{u}}
    {R' : BarModuleDiagram Y .right} {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) :
    coherentTwoSidedBarMap R L r l ≫ (coherentTwoSidedBar R' L').augmentation =
      (coherentTwoSidedBar R L).augmentation ≫ baseMap := by
  ext1 n
  simp [ReducedBarSpec.coherentTwoSidedBarMap, ReducedBarSpec.barRightProjection,
    r.app_over, Category.assoc, ReducedBarSpec.CoherentTwoSidedBar.augmentation]

end ModulePullback

section SimplicialHomotopy

private def cylinderEnds (A : SSet.{u}) : SSet.{u} where
  obj n := Bool × A.obj n
  map f := ↾fun p ↦ (p.1, A.map f p.2)
  map_id _ := by ext p <;> simp
  map_comp _ _ := by ext p <;> simp

private def cylinderEnd {A : SSet.{u}} (b : Bool) : A ⟶ cylinderEnds A where
  app _ := ↾fun x ↦ (b, x)
  naturality _ _ _ := rfl

private def cylinderEndsDesc {A B : SSet.{u}} (a b : A ⟶ B) : cylinderEnds A ⟶ B where
  app n := ↾fun (ε, x) ↦ (if ε then b else a).app n x
  naturality m n f := by
    ext ⟨ε, x⟩
    cases ε
    · exact congrArg (fun h ↦ h x) (a.naturality f)
    · exact congrArg (fun h ↦ h x) (b.naturality f)

private theorem cylinderEnds_mono (A : SSet.{u}) :
    Mono (cylinderEndsDesc (SSet.ι₀ (X := A)) SSet.ι₁) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  have hx : x = y := by
    cases s <;> cases t <;> exact congrArg Prod.fst h
  subst y
  cases s <;> cases t
  · rfl
  · have h' : (0 : Fin 2) = 1 := congrArg (fun z ↦ z.2 0) h
    exact (Fin.zero_ne_one h').elim
  · have h' : (1 : Fin 2) = 0 := congrArg (fun z ↦ z.2 0) h
    exact (Fin.zero_ne_one h'.symm).elim
  · rfl

private theorem simplicialHomotopyInverse_of_lifts {A B : SSet.{u}} (p : A ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    ∃ s : B ⟶ A, s ≫ p = 𝟙 B ∧ Nonempty (SSet.Homotopy (𝟙 A) (p ≫ s)) := by
  let j := (⊥ : B.Subcomplex).ι
  have := hp j (show Mono j from inferInstance)
  let c : CommSq (SSet.Subcomplex.isInitialBot.to A) j p (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := c.lift
  have hs : s ≫ p = 𝟙 B := c.fac_right
  let i : cylinderEnds A ⟶ A ⊗ Δ[1] := cylinderEndsDesc SSet.ι₀ SSet.ι₁
  have := hp i (cylinderEnds_mono A)
  let d : CommSq (cylinderEndsDesc (𝟙 A) (p ≫ s)) i p (fst _ _ ≫ p) := ⟨by
    ext k ⟨b, x⟩
    cases b
    · rfl
    · exact congrArg (fun f ↦ f.app k (p.app k x)) hs⟩
  refine ⟨s, hs, ⟨{ h := d.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · exact (Category.assoc (cylinderEnd false) i d.lift).trans
      (congrArg (fun f ↦ cylinderEnd false ≫ f) d.fac_left)
  · exact (Category.assoc (cylinderEnd true) i d.lift).trans
      (congrArg (fun f ↦ cylinderEnd true ≫ f) d.fac_left)
  · ext k p
    exact p.1.2.elim

/-- The product comparison for the fibrant two-sided bar has an actual
simplicial homotopy inverse. -/
theorem coherentTwoSidedBar_segalHomotopy {X : ReducedSimplicialBar.{u}}
    (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left) (n : ℕ)
    (hR : R.HasFibrantCharts) (hL : L.HasFibrantCharts)
    (hX : (MorphismProperty.monomorphisms SSet.{u}).rlp (barSegalMap X n)) :
    let f := twoSidedSegalMap (coherentTwoSidedBar R L) n
    ∃ s, s ≫ f = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 _) (f ≫ s)) :=
  simplicialHomotopyInverse_of_lifts _ (coherentTwoSidedBar_segalLifts R L n hR hL hX)

end SimplicialHomotopy

section WeakEquivalence

open P202Specs.Topology (PointedMap)

variable {A B C₀ : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C₀]

private theorem piZeroMap_id : piZeroMap (ContinuousMap.id A) = id := by
  funext x
  exact Quotient.inductionOn x (fun _ ↦ rfl)

private theorem piZeroMap_comp (f : C(A, B)) (g : C(B, C₀)) :
    piZeroMap (g.comp f) = piZeroMap g ∘ piZeroMap f := by
  funext x
  exact Quotient.inductionOn x (fun _ ↦ rfl)

private theorem piSuccMap_id (n : ℕ) (x : A) :
    (piSuccMap n (PointedMap.id x) : PiSucc n x → PiSucc n x) = id := by
  funext a
  exact Quotient.inductionOn a (fun _ ↦ rfl)

private theorem piSuccMap_comp (n : ℕ) {x : A} {y : B} {z : C₀}
    (f : BasedMap x y) (g : BasedMap y z) :
    (piSuccMap n (g.comp f) : PiSucc n x → PiSucc n z) = piSuccMap n g ∘ piSuccMap n f := by
  funext a
  exact Quotient.inductionOn a (fun _ ↦ rfl)

private theorem homeomorph_weakEquivalence (e : A ≃ₜ B) :
    IsWeakEquivalence (e : C(A, B)) := by
  let f : C(A, B) := e
  let g : C(B, A) := e.symm
  have hl : g.comp f = ContinuousMap.id A := by ext x; exact e.symm_apply_apply x
  have hr : f.comp g = ContinuousMap.id B := by ext y; exact e.apply_symm_apply y
  constructor
  · have hl₀ : piZeroMap g ∘ piZeroMap f = id := by rw [← piZeroMap_comp, hl, piZeroMap_id]
    have hr₀ : piZeroMap f ∘ piZeroMap g = id := by rw [← piZeroMap_comp, hr, piZeroMap_id]
    exact ⟨(show Function.LeftInverse (piZeroMap g) (piZeroMap f) from congrFun hl₀).injective,
      (show Function.RightInverse (piZeroMap g) (piZeroMap f) from congrFun hr₀).surjective⟩
  · intro n x
    let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
    let g₀ : BasedMap (f x) x := ⟨g, e.symm_apply_apply x⟩
    have hl₀ : g₀.comp f₀ = PointedMap.id x := by
      change PointedMap.mk (g.comp f) _ = PointedMap.mk (ContinuousMap.id A) _
      congr 1
    have hr₀ : f₀.comp g₀ = PointedMap.id (f x) := by
      change PointedMap.mk (f.comp g) _ = PointedMap.mk (ContinuousMap.id B) _
      congr 1
    have hleft : piSuccMap n g₀ ∘ piSuccMap n f₀ = id := by rw [← piSuccMap_comp, hl₀, piSuccMap_id]
    have hright : piSuccMap n f₀ ∘ piSuccMap n g₀ = id := by rw [← piSuccMap_comp, hr₀, piSuccMap_id]
    exact ⟨(show Function.LeftInverse (piSuccMap n g₀) (piSuccMap n f₀) from congrFun hleft).injective,
      (show Function.RightInverse (piSuccMap n g₀) (piSuccMap n f₀) from congrFun hright).surjective⟩

private theorem weakEquivalence_comp (f : C(A, B)) (g : C(B, C₀))
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (g.comp f) := by
  constructor
  · change Function.Bijective (piZeroMap (g.comp f))
    rw [piZeroMap_comp]
    exact hg.1.comp hf.1
  · intro n x
    let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
    let g₀ : BasedMap (f x) (g (f x)) := ⟨g, rfl⟩
    change Function.Bijective (piSuccMap n (g₀.comp f₀))
    rw [piSuccMap_comp]
    exact (hg.2 n (f x)).comp (hf.2 n x)

private theorem weakEquivalence_of_comp (f : C(A, B)) (g : C(B, C₀))
    (hg : IsWeakEquivalence g) (hgf : IsWeakEquivalence (g.comp f)) : IsWeakEquivalence f := by
  constructor
  · apply (hg.1.of_comp_iff' _).mp
    rw [← piZeroMap_comp]
    exact hgf.1
  · intro n x
    let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
    let g₀ : BasedMap (f x) (g (f x)) := ⟨g, rfl⟩
    apply ((hg.2 n (f x)).of_comp_iff' (piSuccMap n f₀)).mp
    rw [← piSuccMap_comp]
    exact hgf.2 n x

end WeakEquivalence

private theorem realizedIso_weakEquivalence {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    IsWeakEquivalence (SSet.toTop.map f).hom :=
  homeomorph_weakEquivalence (TopCat.homeoOfIso (asIso (SSet.toTop.map f)))

private theorem realizedComp_weakEquivalence {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsWeakEquivalence (SSet.toTop.map f).hom)
    (hg : IsWeakEquivalence (SSet.toTop.map g).hom) :
    IsWeakEquivalence (SSet.toTop.map (f ≫ g)).hom := by
  rw [Functor.map_comp]
  exact weakEquivalence_comp _ _ hf hg

private theorem realizedWeakEquivalence_of_compIso {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    [IsIso g] (h : IsWeakEquivalence (SSet.toTop.map (f ≫ g)).hom) :
    IsWeakEquivalence (SSet.toTop.map f).hom := by
  rw [Functor.map_comp] at h
  exact weakEquivalence_of_comp _ _ (realizedIso_weakEquivalence g) h

theorem trivialBarModule_segal (X : ReducedSimplicialBar.{u}) (side : BarSide) (hX : IsBarSegal X) :
    (BarModuleDiagram.trivial X side).IsSegal := by
  intro n
  apply realizedWeakEquivalence_of_compIso _ (ReducedBarSpec.trivialBarSpineIso X n).hom
  have h : (BarModuleDiagram.trivial X side).spineChart n ≫
      (ReducedBarSpec.trivialBarSpineIso X n).hom = barSegalMap X n := by
    change (ReducedBarSpec.BarModuleDiagram.chart (.trivial X side) ⦋n⦌ ≫
      (barSegalMap X n ▷ _)) ≫ fst _ _ = _
    simp [ReducedBarSpec.BarModuleDiagram.chart, ReducedBarSpec.BarModuleDiagram.trivial]
  rw [h]
  exact hX n

section LeftBar

variable {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left)

@[reassoc]
theorem coherentLeftBarIso_over :
    (coherentLeftBarIso L).hom ≫ L.augmentation = (coherentLeftBar L).augmentation :=
  (barProjection_over (BarModuleDiagram.trivial X .right) L).symm

theorem coherentLeftBar_segalCoordinates (n : ℕ) :
    twoSidedSegalMap (coherentLeftBar L) n ≫ (leftBarSpineIso L n).hom =
      (coherentLeftBarIso L).hom.app (op ⦋n⦌) ≫ L.spineChart n := by
  -- Both maps record the same base spine and the same last vertex of `L`.
  have hu := congrArg (fun f ↦ f.app (op ⦋n⦌)) (coherentLeftBarIso_over L)
  have hv := coherentTwoSidedBar_leftVertex (BarModuleDiagram.trivial X .right) L
    (n := ⦋n⦌) (Fin.last n)
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro p
  refine Prod.ext ?_ ?_
  · exact congrArg (fun f ↦ (barSegalMap X n).app k (f.app k p)) hu.symm
  · exact congrArg (fun f ↦ f.app k p) hv

/-- The Segal comparison for the bar on an arbitrary coherent left action. -/
theorem coherentLeftBar_segal (hX : IsBarSegal X) (hL : L.IsSegal) :
    IsTwoSidedBarSegal (coherentLeftBar L) := by
  refine ⟨trivialBarModule_segal X .right hX, hL, ?_⟩
  intro n
  let f := twoSidedSegalMap (coherentLeftBar L) n
  let g := (leftBarSpineIso L n).hom
  apply realizedWeakEquivalence_of_compIso f g
  rw [show f ≫ g = _ from coherentLeftBar_segalCoordinates L n]
  exact realizedComp_weakEquivalence _ _ (realizedIso_weakEquivalence _) (hL n)

end LeftBar

section RightBar

variable {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right)

@[reassoc]
theorem coherentRightBarIso_over :
    (coherentRightBarIso R).hom ≫ R.augmentation = (coherentRightBar R).augmentation := rfl

theorem coherentRightBar_segalCoordinates (n : ℕ) :
    twoSidedSegalMap (coherentRightBar R) n ≫ (ReducedBarSpec.rightBarSpineIso R n).hom =
      (coherentRightBarIso R).hom.app (op ⦋n⦌) ≫ R.spineChart n := by
  have hv := coherentTwoSidedBar_rightVertex R (BarModuleDiagram.trivial X .left) (n := ⦋n⦌) 0
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro p
  exact Prod.ext rfl (congrArg (fun f ↦ f.app k p) hv)

theorem coherentRightBar_segal (hX : IsBarSegal X) (hR : R.IsSegal) :
    IsTwoSidedBarSegal (coherentRightBar R) := by
  refine ⟨hR, trivialBarModule_segal X .left hX, ?_⟩
  intro n
  let f := twoSidedSegalMap (coherentRightBar R) n
  let g := (ReducedBarSpec.rightBarSpineIso R n).hom
  apply realizedWeakEquivalence_of_compIso f g
  rw [show f ≫ g = _ from coherentRightBar_segalCoordinates R n]
  exact realizedComp_weakEquivalence _ _ (realizedIso_weakEquivalence _) (hR n)

end RightBar

section RegularModule

private theorem regularLeftModule_lastEdge (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    (regularCoherentLeftModule X).vertex (Fin.last n) =
      X.rows.map (SimplexCategory.mkOfSucc (Fin.last n)).op := by
  apply congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1⦌ ↦ X.rows.map f.op)
  ext i : 3
  fin_cases i
  · exact appendLastMap_castSucc (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) 0
  · exact appendLastMap_last (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

/-- Transport for the regular action is the multiplication face of the
base bar, whose two inputs are the two consecutive edges. -/
theorem regularCoherentLeftModule_action (X : ReducedSimplicialBar.{u}) :
    (regularCoherentLeftModule X).action = X.rows.map (SimplexCategory.δ (1 : Fin 3)).op := by
  apply congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.rows.map f.op)
  decide

private theorem consecutiveEdge_includeBeforeLast {n : ℕ} (i : Fin n) :
    SimplexCategory.mkOfSucc i ≫ includeBeforeLast ⦋n⦌ =
      SimplexCategory.mkOfSucc i.castSucc := by
  ext j : 3
  fin_cases j
  · rfl
  · exact (Fin.succ_castSucc i).symm

theorem regularCoherentLeftModule_segalCoordinates (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    (regularCoherentLeftModule X).spineChart n =
      barSegalMap X (n + 1) ≫ (splitFinalBarEdge X n).hom := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro p
  refine Prod.ext ?_ ?_
  · funext i
    have h : X.rows.map (includeBeforeLast ⦋n⦌).op ≫
        X.rows.map (SimplexCategory.mkOfSucc i).op =
          X.rows.map (SimplexCategory.mkOfSucc i.castSucc).op := by
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ X.rows.map f.op) (consecutiveEdge_includeBeforeLast i)
    exact congrArg (fun f ↦ f.app k p) h
  · exact congrArg (fun f ↦ f.app k p) (regularLeftModule_lastEdge X n)

theorem regularCoherentLeftModule_segal (X : ReducedSimplicialBar.{u}) (hX : IsBarSegal X) :
    (regularCoherentLeftModule X).IsSegal := by
  intro n
  rw [regularCoherentLeftModule_segalCoordinates]
  exact realizedComp_weakEquivalence _ _ (hX (n + 1)) (realizedIso_weakEquivalence _)

end RegularModule

theorem derivedBarPath_natural : ReducedBarSpec.derivedBarPathNaturality.{u} := by
  intro X R L m n f p t
  rfl

section DerivedBar

open DerivedBarSegalComparison (kRealization powerProjection)
open private weakEquivalence_kRealization from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

theorem realizedBarPowerComparison_isIso : ReducedBarSpec.realizedBarPowerComparisonIso.{u} := by
  intro X n
  obtain ⟨e, he⟩ := DerivedBarSegalComparison.realizationPower (X.rows.obj (op ⦋1⦌)) n
  have h : realizedBarPowerComparison X n = e.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    exact funext fun i ↦ (he p i).symm
  change IsIso (realizedBarPowerComparison X n)
  rw [h]
  infer_instance

theorem realizedBarSegalMap_weakEquivalence : ReducedBarSpec.realizedBarSegal.{u} := by
  intro X hX n
  let := realizedBarPowerComparison_isIso X n
  exact weakEquivalence_comp _ _ (weakEquivalence_kRealization (hX n))
    (homeomorph_weakEquivalence (TopCat.homeoOfIso (asIso (realizedBarPowerComparison X n))))

open private kProductIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison in
private theorem kProdMap_isIso {A B C D : TopCat.{u}} (f : A ⟶ B) (g : C ⟶ D)
    [IsIso f] [IsIso g] : IsIso (ReducedBarSpec.kProdMap f g) := by
  let e := kProductIso (asIso f) (asIso g)
  have h : ReducedBarSpec.kProdMap f g = e.hom := by ext p; rfl
  rw [h]
  infer_instance

private theorem spineChart_eq {X : ReducedSimplicialBar.{u}} {side : BarSide}
    (P : BarModuleDiagram X side) (n : ℕ) :
    P.spineChart n =
      lift (P.augmentation.app _ ≫ barSegalMap X n) (P.vertex (BarSide.input side ⦋n⦌)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [BarModuleDiagram.spineChart, ReducedBarSpec.BarModuleDiagram.spineChart,
      ReducedBarSpec.BarModuleDiagram.chart]

/-- The comparison uses the ordinary Segal conditions of the base and the two modules. -/
theorem derivedTwoSidedBar_segal : ReducedBarSpec.derivedTwoSidedSegal.{u} := by
  intro X R L hX hR hL n
  have hc : IsWeakEquivalence (ReducedBarSpec.derivedBarSpineChart R L n).hom := by
    apply DerivedBarSegalComparison.chart_weakEquivalence
    · exact hX n
    · rw [← spineChart_eq R n]
      exact hR n
    · rw [← spineChart_eq L n]
      exact hL n
  let := realizedBarPowerComparison_isIso X n
  let e := ReducedBarSpec.kProdMap (realizedBarPowerComparison X n) (𝟙 (kRealization.obj L.space))
  let : IsIso e := kProdMap_isIso _ _
  let d := ReducedBarSpec.kProdMap (𝟙 (kRealization.obj R.space)) e
  let : IsIso d := kProdMap_isIso _ _
  exact weakEquivalence_comp _ d.hom hc
    (homeomorph_weakEquivalence (TopCat.homeoOfIso (asIso d)))

theorem derivedTwoSidedBar_segalCoordinates : ReducedBarSpec.derivedTwoSidedSegalCoordinates.{u} := by
  intro X R L n p
  refine ⟨rfl, ?_, rfl⟩
  intro i
  change kRealization.map (powerProjection (X.rows.obj (op ⦋1⦌)) i)
    (kRealization.map (R.augmentation.app _ ≫ barSegalMap X n) p.val.1) = _
  rw [← TopCat.comp_app, ← Functor.map_comp, Category.assoc,
    show barSegalMap X n ≫ powerProjection (X.rows.obj (op ⦋1⦌)) i = _ from rfl,
    Functor.map_comp]
  rfl

private theorem moduleVertex_restrict {X : ReducedSimplicialBar.{u}} {side : BarSide}
    (P : BarModuleDiagram X side) {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    P.rows.map f.op ≫ P.vertex i = P.vertex (f.toOrderHom i) := by
  unfold BarModuleDiagram.vertex ReducedBarSpec.BarModuleDiagram.vertex
  rw [← Functor.map_comp]
  rfl

theorem derivedTwoSidedBar_vertices : ReducedBarSpec.derivedTwoSidedVertices.{u} := by
  intro X R L m n f i
  constructor
  · ext p
    change kRealization.map (R.vertex i) (kRealization.map (R.rows.map f.op) p.val.1) = _
    rw [← TopCat.comp_app, ← Functor.map_comp, moduleVertex_restrict]
    rfl
  · ext p
    change kRealization.map (L.vertex i) (kRealization.map (L.rows.map f.op) p.val.2.1) = _
    rw [← TopCat.comp_app, ← Functor.map_comp, moduleVertex_restrict]
    rfl

private theorem derivedBar_baseEdge {X : ReducedSimplicialBar.{u}}
    (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left) {n : ℕ} (i : Fin n)
    (p : (derivedCoherentTwoSidedRows R L).obj (op ⦋n⦌)) :
    (derivedBarAugmentationRows R L).app (op ⦋1⦌)
        ((derivedCoherentTwoSidedRows R L).map (SimplexCategory.mkOfSucc i).op p) =
      (derivedTwoSidedSegalMap R L n p).2.1 i :=
  (ConcreteCategory.congr_hom ((derivedBarAugmentationRows R L).naturality
    (SimplexCategory.mkOfSucc i).op) p).trans
    ((derivedTwoSidedBar_segalCoordinates R L n p).2.1 i).symm

theorem derivedTwoSidedBar_rightActionFace : ReducedBarSpec.derivedTwoSidedRightAction.{u} := by
  intro X R L n p
  let α := SimplexCategory.mkOfSucc (0 : Fin (n + 1))
  let δ := SimplexCategory.δ (0 : Fin (n + 2))
  let q := (derivedCoherentTwoSidedRows R L).map δ.op p
  have source := derivedTwoSidedBar_segalCoordinates R L (n + 1) p
  have target := derivedTwoSidedBar_segalCoordinates R L n q
  refine ⟨?_, derivedBar_baseEdge R L 0 p, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L α 0).1 p).trans source.1.symm
  · exact (ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L α 1).1 p).trans
      ((ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L δ 0).1 p).symm.trans target.1.symm)
  · exact target.2.2.trans
      ((ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L δ (Fin.last n)).2 p).trans
        source.2.2.symm)

theorem derivedTwoSidedBar_leftActionFace : ReducedBarSpec.derivedTwoSidedLeftAction.{u} := by
  intro X R L n p
  let α := SimplexCategory.mkOfSucc (Fin.last n)
  let δ := SimplexCategory.δ (Fin.last (n + 1))
  let e := (derivedCoherentTwoSidedRows R L).map α.op p
  let q := (derivedCoherentTwoSidedRows R L).map δ.op p
  have source := derivedTwoSidedBar_segalCoordinates R L (n + 1) p
  have target := derivedTwoSidedBar_segalCoordinates R L n q
  have hlast : δ.toOrderHom (Fin.last n) = α.toOrderHom 0 :=
    Fin.succAbove_last_apply _
  have hzero : δ.toOrderHom 0 = 0 := by
    change (Fin.last (n + 1)).succAbove (0 : Fin (n + 1)) = 0
    rw [Fin.succAbove_last_apply]
    rfl
  refine ⟨?_, (derivedBarPath R L _ e).source.trans (derivedBar_baseEdge R L (Fin.last n) p),
    (derivedBarPath R L _ e).target, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L α 1).2 p).trans source.2.2.symm
  · have h := ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L δ (Fin.last n)).2 p
    rw [hlast] at h
    exact (ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L α 0).2 p).trans
      (h.symm.trans target.2.2.symm)
  · have h := ConcreteCategory.congr_hom (derivedTwoSidedBar_vertices R L δ 0).1 p
    rw [hzero] at h
    exact target.1.trans (h.trans source.1.symm)

theorem derivedCoherentTwoSidedBarMap_projections : ReducedBarSpec.derivedTwoSidedMapProjections.{u} := by
  intro X Y R L R' L' baseMap r l
  constructor <;> ext n p <;> rfl

theorem derivedCoherentTwoSidedBarMap_over : ReducedBarSpec.derivedTwoSidedMapOver.{u} := by
  intro X Y R L R' L' baseMap r l
  ext n p
  exact congrArg (fun h : R.realizedRows.obj n ⟶ (realizedBarRows Y).space.obj n ↦ h p.val.1)
    (r.realizedMap_app_over n)

theorem derivedCoherentTwoSidedRealizationMap_over :
    ReducedBarSpec.derivedTwoSidedRealizationMapOver.{u} := by
  intro X Y R L R' L' baseMap r l
  simp only [ReducedBarSpec.derivedCoherentTwoSidedRealizationMap,
    ReducedBarSpec.derivedCoherentBarAugmentation, ← ReducedBarSpec.realizeMap_composition,
    derivedCoherentTwoSidedBarMap_over r l]

theorem derivedCoherentTwoSidedBarMap_path : ReducedBarSpec.derivedTwoSidedMapPath.{u} := by
  intro X Y R L R' L' baseMap r l n p t
  rfl

theorem derivedCoherentTwoSidedBarMap_segalCoordinates :
    ReducedBarSpec.derivedTwoSidedMapCoordinates.{u} := by
  intro X Y R L R' L' baseMap r l n p
  let q := (derivedCoherentTwoSidedBarMap R L r l).app (op ⦋n⦌) p
  have a := derivedTwoSidedBar_segalCoordinates R L n p
  have b := derivedTwoSidedBar_segalCoordinates R' L' n q
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (derivedTwoSidedSegalMap R' L' n q).1 = _
    rw [b.1, a.1]
    change kRealization.map (R'.vertex 0) (kRealization.map (r.map.app (op ⦋n⦌)) p.val.1) =
      kRealization.map (r.map.app (op ⦋0⦌)) (kRealization.map (R.vertex 0) p.val.1)
    simp only [← TopCat.comp_app, ← Functor.map_comp, r.app_vertex]
  · intro i
    change (derivedTwoSidedSegalMap R' L' n q).2.1 i = _
    rw [b.2.1 i, a.2.1 i]
    let f := SimplexCategory.mkOfSucc i
    let x := (derivedBarAugmentationRows R L).app (op ⦋n⦌) p
    have h : (derivedBarAugmentationRows R' L').app (op ⦋n⦌) q =
        kRealization.map (baseMap.app (op ⦋n⦌)) x :=
      ConcreteCategory.congr_hom (congrArg
        (fun η : derivedCoherentTwoSidedRows R L ⟶ (realizedBarRows Y).space ↦ η.app (op ⦋n⦌))
        (derivedCoherentTwoSidedBarMap_over r l)) p
    rw [h]
    change kRealization.map (Y.rows.map f.op) (kRealization.map (baseMap.app _) x) =
      kRealization.map (baseMap.app _) (kRealization.map (X.rows.map f.op) x)
    simp only [← TopCat.comp_app, ← Functor.map_comp, baseMap.naturality]
  · change (derivedTwoSidedSegalMap R' L' n q).2.2 = _
    rw [b.2.2, a.2.2]
    change kRealization.map (L'.vertex (Fin.last n)) (kRealization.map (l.map.app _) p.val.2.1) =
      kRealization.map (l.map.app _) (kRealization.map (L.vertex (Fin.last n)) p.val.2.1)
    simp only [← TopCat.comp_app, ← Functor.map_comp, l.app_vertex]

end DerivedBar

section MonoidalCategoryComparison

open DerivedBarSegalComparison (simplicialPower)
open P202.Topology (weakHomotopyEquivalence_of_homotopic homeomorph_weakHomotopyEquivalence)
open P202Specs.Topology (HasHomotopyInverse)

private theorem weakEquivalence_of_homotopyInverse {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)} (h : HasHomotopyInverse f) :
    IsWeakEquivalence f := by
  obtain ⟨g, hl, hr⟩ := h
  have hl' : IsWeakEquivalence (g.comp f) := (whiteheadCompatibility _).2
    (weakHomotopyEquivalence_of_homotopic hl.symm (homeomorph_weakHomotopyEquivalence (.refl A)))
  have hr' : IsWeakEquivalence (f.comp g) := (whiteheadCompatibility _).2
    (weakHomotopyEquivalence_of_homotopic hr.symm (homeomorph_weakHomotopyEquivalence (.refl B)))
  constructor
  · have hl₀ : Function.Bijective (piZeroMap (g.comp f)) := hl'.1
    have hr₀ : Function.Bijective (piZeroMap (f.comp g)) := hr'.1
    rw [piZeroMap_comp] at hl₀ hr₀
    exact hl₀.of_comp_left hr₀.injective.of_comp
  · intro n x
    let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
    let g₀ : BasedMap (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : BasedMap (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    have hlₙ : Function.Bijective (piSuccMap n (g₀.comp f₀)) := hl'.2 n x
    have hrₙ : Function.Bijective (piSuccMap n (f₁.comp g₀)) := hr'.2 n (f x)
    rw [piSuccMap_comp] at hlₙ hrₙ
    exact hlₙ.of_comp_left hrₙ.injective.of_comp

private theorem realizedNerveEquivalence {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) [F.IsEquivalence] : IsWeakEquivalence (SSet.toTop.map (nerveMap F)).hom :=
  weakEquivalence_of_homotopyInverse (classifyingEquivalence F.asEquivalence)

private def nervePowerIso (C : Type u) [Category.{u} C] (n : ℕ) :
    nerve (Fin n → C) ≅ simplicialPower (nerve C) n :=
  NatIso.ofComponents (fun _ ↦
    { hom := ↾fun x i ↦ x ⋙ Pi.eval (fun _ : Fin n ↦ C) i
      inv := ↾fun x ↦ Functor.pi' x
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by intro m m' f; rfl)

/-- Restricting coherent strings to their consecutive edges gives the realized Segal maps. -/
theorem monoidalCategoryBar_isSegal : ReducedBarSpec.monoidalCategoryBarSegal.{u} := by
  intro C _ _ n
  let F : MonoidalString C ⦋n⦌ ⥤ (Fin n → MonoidalString C ⦋1⦌) :=
    Functor.pi' fun i ↦ ReducedBarSpec.MonoidalString.restrict (SimplexCategory.mkOfSucc i)
  let G := Functor.pi (fun _ : Fin n ↦ ReducedBarSpec.MonoidalString.evalOne C)
  have : (ReducedBarSpec.MonoidalString.evalOne C).IsEquivalence :=
    (ReducedBarSpec.MonoidalString.firstRowEquivalence C).isEquivalence_functor
  have : G.IsEquivalence := inferInstanceAs (Functor.pi _).IsEquivalence
  have : (F ⋙ G).IsEquivalence := monoidalCategory_segal C n
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F G
  let e := nervePowerIso (MonoidalString C ⦋1⦌) n
  change IsWeakEquivalence (SSet.toTop.map (nerveMap F ≫ e.hom)).hom
  exact realizedComp_weakEquivalence _ _ (realizedNerveEquivalence F) (realizedIso_weakEquivalence _)

open private weakEquivalence_kRealization from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison in
theorem monoidalFirstRowComparison_weakEquivalence : ReducedBarSpec.monoidalFirstRowWeakEquivalence.{u} := by
  intro C _ _
  let F := ReducedBarSpec.MonoidalString.firstRowLift C
  let G := ReducedBarSpec.MonoidalString.evalOne C
  have : G.IsEquivalence := (ReducedBarSpec.MonoidalString.firstRowEquivalence C).isEquivalence_functor
  have : (F ⋙ G).IsEquivalence :=
    Functor.isEquivalence_of_iso (ReducedBarSpec.MonoidalString.firstRowLiftIso C).symm
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F G
  exact weakEquivalence_kRealization (realizedNerveEquivalence F)

end MonoidalCategoryComparison

end KTheoryFoundations.Topology

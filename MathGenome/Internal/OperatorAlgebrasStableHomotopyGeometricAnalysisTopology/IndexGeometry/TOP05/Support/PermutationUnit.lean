import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationFreeUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationUnionUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationAttachmentUnit

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.SmallObject

namespace IndexGeometry.TOP05.PermutationUnit
open ConvolutionSpec PermutationSpec
open PermutationUnitSpec (boundaries)
universe u

variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
variable (F : ℕ → SSet.{u} ⥤ SimSpec.{u})

def Attachment : Prop :=
  ∀ {X Y : SimSpec.{u}} (i : X ⟶ Y), (coproducts.{u} (boundaries F)).pushouts i →
    cofibrant X → stable (adj.unit.app X) → stable (adj.unit.app Y)

def UnionStep : Prop :=
  ∀ (J : Type u) [LinearOrder J] [OrderBot J] [WellFoundedLT J]
    (G : J ⥤ SimSpec.{u}) (c : Cocone G), IsColimit c →
    (∀ i, cofibrant (G.obj i)) →
    (∀ {i j} (f : i ⟶ j), PermutationSpec.trivial.llp (G.map f)) →
    (∀ i, stable (adj.unit.app (G.obj i))) → stable (adj.unit.app c.pt)

/-- Factor the initial map to a cofibrant spectrum and split the resulting trivial map.
The union step applies both at limit stages and to the entire cell complex. -/
theorem ofCellSteps [HasColimitsOfSize.{u,u} SimSpec.{u}]
    [HasSmallObjectArgument.{u} (boundaries F)]
    (hr : (boundaries F).rlp = PermutationSpec.trivial)
    (ha : Attachment adj F) (hu : UnionStep adj)
    (X : SimSpec.{u}) (hx : cofibrant X) : stable (adj.unit.app X) := by
  obtain ⟨κ,hκ,ho,hI⟩ := HasSmallObjectArgument.exists_cardinal.{u} (I := boundaries F)
  let f := initial.to X
  let p := πObj (boundaries F) κ f
  have hp : PermutationSpec.trivial p := hr ▸ rlp_πObj (boundaries F) κ f
  obtain ⟨s,hs⟩ := hx p hp (𝟙 X)
  apply retractUnit adj s p hs
  obtain ⟨t⟩ := transfiniteCompositionsOfShape_ιObj (boundaries F) κ f
  have le : (coproducts.{u} (boundaries F)).pushouts ≤ PermutationSpec.trivial.llp := by
    rw [← hr]
    exact (pushouts_monotone (coproducts_le_llp_rlp _)).trans pushouts_le
  have hm {i j} (g : i ⟶ j) : PermutationSpec.trivial.llp (t.F.map g) :=
    (t.ofLE le).mem_map g
  have hb : IsInitial (t.F.obj ⊥) := initialIsInitial.ofIso t.isoBot.symm
  have hc (j) : cofibrant (t.F.obj j) :=
    Unions.cofibrantOfInitial hb (hm (homOfLE bot_le))
  apply hu _ t.F _ t.isColimit hc hm
  intro j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact initialUnit adj _ hb
  | succ j hj ih =>
    exact ha _ (t.map_mem j hj) (hc j) ih
  | isSuccLimit j hj ih =>
    let : OrderBot (Set.Iio j) :=
      { bot := ⟨⊥, hj.bot_lt⟩, bot_le i := (show ⊥ ≤ i.val from bot_le) }
    exact hu (Set.Iio j) _ _ (t.F.isColimitOfIsWellOrderContinuous j hj)
      (fun i => hc i.val) (fun g => hm _) (fun i => ih _ i.property)

/-- The unit of realization and orthogonal prolongation is a stable equivalence
on every cofibrant simplicial symmetric spectrum. -/
theorem stableUnit : PermutationUnitSpec.stableUnit.{u} := by
  intro P adj kan hp F a hc hs hr
  exact ofCellSteps adj F hr
    (attachmentUnit P adj kan hp F a hc hs hr)
    (unionUnit P adj kan hp F a hc hs hr)

end IndexGeometry.TOP05.PermutationUnit

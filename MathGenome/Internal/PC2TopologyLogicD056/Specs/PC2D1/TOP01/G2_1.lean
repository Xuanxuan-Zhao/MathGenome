import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimTest
import Mathlib.Topology.Homeomorph.Defs

namespace PC2D1.TOP01.G2_1.Expected
open TopologicalSpace DimValue Covers
universe u v w z

def pullback_refinement : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {ι : Type w} {κ : Type z} (U : ι → Set Y) (V : κ → Set Y),
    OpenCover V → Refines V U →
      OpenCover (fun j => e ⁻¹' V j) ∧
      Refines (fun j => e ⁻¹' V j) (fun i => e ⁻¹' U i) ∧
      ∀ r, OrderLE (fun j => e ⁻¹' V j) r ↔ OrderLE V r

def dimLE_homeomorph : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [CompactSpace X] [MetrizableSpace Y] [CompactSpace Y],
    (X ≃ₜ Y) → ∀ n, DimLE X n ↔ DimLE Y n

def dim_homeomorph : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [CompactSpace X] [MetrizableSpace Y] [CompactSpace Y],
    (X ≃ₜ Y) → Dim X = Dim Y

def dim_lt_top_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X],
    Dim X < ⊤ ↔ ∃ n, DimLE X n

end PC2D1.TOP01.G2_1.Expected

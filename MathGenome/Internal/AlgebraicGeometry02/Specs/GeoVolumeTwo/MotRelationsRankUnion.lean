import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.SetTheory.Cardinal.HasCardinalLT

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsRank
open Mot
variable {κ : Cardinal.{v}} {X : SSet.{u}}

def Parts (κ : Cardinal.{v}) (X : SSet.{u}) := { s : Set X.N // HasCardinalLT s κ }

instance : PartialOrder (Parts κ X) := inferInstanceAs (PartialOrder (Subtype _))

def stage (s : Parts κ X) : X.Subcomplex :=
  ⨆ i : s.val, i.val.subcomplex

/-- Required compatibility of colimits with the cover by subdiagrams.
The apices here may be chosen independently before the diagram is assembled. -/
def UnionColimit (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
    ∀ d : ∀ s : Parts κ J, Vertex (cocones ((stage s).ι ≫ f)),
    (∀ s, IsColimit _ (d s)) →
    ∃ g : nerve (Parts κ J) ⟶ C,
      (∀ j : Vertex (nerve (Parts κ J)), g.app _ j = apex _ (d (j.obj 0))) ∧
      ∃ b, IsColimit g b ∧ apex g b = apex f c

def Expected.unions : Prop :=
  ∀ (C : SSet.{u}), Presentable.{u,v} C → ∀ κ : Cardinal.{v},
    κ.IsRegular → Cardinal.aleph0 < κ → UnionColimit C κ

end GeoVolumeTwo.MotRelationsRank

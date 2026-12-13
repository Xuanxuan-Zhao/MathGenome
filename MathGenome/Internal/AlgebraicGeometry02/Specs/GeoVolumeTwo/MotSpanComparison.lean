import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanEdges

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanComparison
open Mot Mot.Motivic Mot.Relations MotSpanEdges

def squareEnd (i : Fin 3) (h : i ≠ 0) : Vertex Span.{u} :=
  (branch i h).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)

def DiscretePushout {f : Span ⟶ Spaces.{u}} (d : Vertex (cocones f)) : Prop :=
  ∃ (W U V T : Vertex Spaces.{u}) (a : Edge W U) (b : Edge W V) (j : Edge U T) (p : Edge V T),
    Truncated (Filtered.Obj W) ∧ Truncated (Filtered.Obj U) ∧
    Truncated (Filtered.Obj V) ∧ Truncated (Filtered.Obj T) ∧
    apex f d = T ∧
    SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
    SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge ∧
    component (legs f d) (squareEnd 2 (by decide)) = j.edge ∧
    component (legs f d) (squareEnd 1 (by decide)) = p.edge ∧
    Mono (onComponents b) ∧
    IsPushout (onComponents a) (onComponents b) (onComponents j) (onComponents p)
def Expected.comparison : Prop :=
  ∀ (F : Span ⟶ Spaces.{u}) (c d : Vertex (cocones F)),
    Mot.IsColimit F c → Truncated (Filtered.Obj (apex F c)) →
    DiscretePushout d → Mot.IsColimit F d

end GeoVolumeTwo.MotSpanComparison

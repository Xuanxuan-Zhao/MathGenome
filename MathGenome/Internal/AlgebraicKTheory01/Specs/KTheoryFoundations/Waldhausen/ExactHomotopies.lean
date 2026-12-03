import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction

open CategoryTheory

universe u v

namespace KTheoryFoundations.Waldhausen.ExactHomotopiesSpec

open SConstructionSpec
open _root_.Specs.KTheoryFoundations.Waldhausen

/-- A natural isomorphism of strictly zero-preserving exact functors gives a
homotopy of the realized maps relative to the chosen zero vertex. -/
def RealizedMapStrictHomotopicOfIso : Prop :=
  ∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F G : C ⥤ D} (hF : isExact W V F) (hG : isExact W V G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj W.zero = V.zero) (_ : F ≅ G),
    ContinuousMap.HomotopicRel (realizedMapStrict W V F hF zF).map
      (realizedMapStrict W V G hG zG).map {realizedBasepoint W}

/-- Naturally isomorphic exact functors give based homotopic maps of the
chosen-zero normalized K-spaces with their compact-open loop topology. -/
def KMapHomotopicOfIso : Prop :=
  ∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F G : C ⥤ D} (hF : isExact W V F) (hG : isExact W V G) (_ : F ≅ G),
    ContinuousMap.HomotopicRel (KMap W V F hF).map (KMap W V G hG).map {KBasepoint W}

end KTheoryFoundations.Waldhausen.ExactHomotopiesSpec

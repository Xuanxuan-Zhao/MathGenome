import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u t
noncomputable section

namespace GeoVolumeTwo.Descent

/-- Left adjoints of the scheme module adjunctions, including their coherence. -/
abbrev modules := Scheme.Modules.pseudofunctor.{u}.comp Bicategory.Adj.forget₁

/-- Equivalence on full subcategories, expressed in terms of the ambient
Hom sets and isomorphisms. In particular the maps need not be invertible. -/
def EffectiveModules (P : ∀ S : Scheme.{u}, S.Modules → Prop) : Prop :=
  ∀ {ι : Type t} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S),
    Presieve.ofArrows X f ∈ fpqcPrecoverage S →
    ∀ (sq : ∀ i j, ChosenPullback (f i) (f j))
      (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
    let R := restriction modules sq tr
    (∀ M : S.Modules, P S M → ∀ i, P (X i) ((R.obj M).obj i)) ∧
    (∀ M N : S.Modules, P S M → P S N →
      Function.Bijective (fun a : M ⟶ N => R.map a)) ∧
    (∀ D : Data modules sq tr, (∀ i, P (X i) (D.obj i)) →
      ∃ M : S.Modules, P S M ∧ Nonempty (R.obj M ≅ D))

end GeoVolumeTwo.Descent

namespace Specs.GeoVolumeTwo.DesModules
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Descent

def quasiCoherent : Prop := EffectiveModules.{u,t} (fun _ => IsQuasicoherent)
def finiteLocallyFree : Prop := EffectiveModules.{u,t} (fun _ => IsFiniteLocallyFree)
def fixedRank : Prop := ∀ d : ℕ, EffectiveModules.{u,t} (fun _ M => IsLocallyFreeOfRank M d)

end Specs.GeoVolumeTwo.DesModules

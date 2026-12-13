import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotAffineBundle
open MotSite Mot.Motivic

/-- Local triviality over a Zariski neighbourhood of each point.
The dimension may vary between connected components. -/
def Bundle {E X : Scheme.{u}} (p : E ⟶ X) : Prop :=
  ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
    ∃ (n : ℕ) (i : pullback p j ≅ 𝔸(ULift.{u} (Fin n); U)),
      i.hom ≫ (𝔸(ULift.{u} (Fin n); U) ↘ U) = pullback.snd p j

def Expected.equivalence : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) {E X : Site k} (p : E ⟶ X),
    Bundle (MotSite.arrow p) →
    IsIso (SSet.HomotopyCategory.homMk
      ((nerve.edgeMk p).map (M.j ≫ localization M)))
end GeoVolumeTwo.MotAffineBundle

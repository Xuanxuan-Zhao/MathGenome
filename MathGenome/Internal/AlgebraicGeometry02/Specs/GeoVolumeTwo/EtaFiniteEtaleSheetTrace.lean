import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Etale
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFiniteEtaleSheetTrace

def trace : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {U : Scheme.{u}}
    (p : U ⟶ Spec (.of k)) [IsSeparated p] [ConnectedSpace U],
    IsSmoothCurve p → ∀ (l : ℕ), l.Prime → ∀ L : AbSheaf U,
    finiteLocallyConstantAb L → l • 𝟙 L = 0 →
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Point U Ω)
      {V : Scheme.{u}} [ConnectedSpace V] (r : V ⟶ U) [IsFinite r]
      [AlgebraicGeometry.Etale r] {c : continuousChange.{u}}
      (s : Derived.System AddCommGrpCat.{u} c),
      ∃ tr : (direct AddCommGrpCat.{u} c r).obj ((inverseImage AddCommGrpCat.{u} r).obj L) ⟶ L,
        (s.adj r).unit.app L ≫ tr = Nat.card (Lifts r x) • 𝟙 L

end Specs.GeoVolumeTwo.EtaFiniteEtaleSheetTrace

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
universe u

namespace Specs.GeoVolumeTwo.EtaNonzeroLineCover

def line : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {U : Scheme.{u}}
    (p : U ⟶ Spec (.of k)) [IsSeparated p] [ConnectedSpace U],
    IsSmoothCurve p → ∀ (l : ℕ), l.Prime → ∀ (L : AbSheaf U),
    finiteLocallyConstantAb L → l • 𝟙 L = 0 →
    ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Point U Ω),
    finiteLocallyConstantSet ((sheafCompose U.smallEtaleTopology (forget AddCommGrpCat.{u})).obj L) →
    Finite ((stalkAb x).obj L) → ∀ [Module (ZMod l) ((stalkAb x).obj L)],
    IsZero L ∨ ∃ (V : Scheme.{u}) (r : V ⟶ U) (_ : IsFinite r) (_ : AlgebraicGeometry.Etale r)
      (_ : ConnectedSpace V) (y : Point V Ω), y ≫ r = x ∧ ¬ l ∣ Nat.card (Lifts r x) ∧
      ∃ a : (constantAb V).obj (AddCommGrpCat.of (cyclicCoefficients V l)) ⟶
        (inverseImage AddCommGrpCat.{u} r).obj L, Mono a

end Specs.GeoVolumeTwo.EtaNonzeroLineCover

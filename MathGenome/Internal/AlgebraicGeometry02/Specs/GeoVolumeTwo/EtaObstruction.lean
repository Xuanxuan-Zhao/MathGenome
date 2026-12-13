import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Obstruction
variable {c : continuousChange.{u}} (a : System AddCommGrpCat.{u} c)
    {V S U T : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)

abbrev vertical := pullback.snd p b

/-- Degree i of the derived base-change mate on a sheaf in degree zero. -/
def comparisonAt (i : ℕ) :=
  Functor.whiskerLeft (singleFunctor (AbSheaf T) 0)
    (Functor.whiskerRight (a.bc (pullback.condition (f := g) (g := vertical p b)))
      (homologyFunctor (AbSheaf (pullback p b)) (i : ℤ)))

def lower (n : ℤ) (q : ℕ) : Prop :=
  ∀ {U T : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    (F : AbSheaf T), n • 𝟙 F = 0 → ∀ i : ℕ, i < q → IsIso ((comparisonAt a p b g i).app F)

end GeoVolumeTwo.Etale.Obstruction

namespace Specs.GeoVolumeTwo.EtaObstruction
open _root_.GeoVolumeTwo.Etale.Obstruction
def compareType := Specs.GeoVolumeTwo.EtaDerived.declarationType (@comparisonAt.{u})
def result : Prop :=
  ∀ {c : continuousChange.{u}} (a : System AddCommGrpCat.{u} c)
    {V S : Scheme.{u}} (p : V ⟶ S) (n : ℤ) (q : ℕ), 0 < q → lower a p n q →
  ∀ {U T : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g],
    let t := comparisonAt a p b g q
    (∀ F : AbSheaf T, n • 𝟙 F = 0 → Mono (t.app F)) ∧
    ∀ (F G : AbSheaf T) (j : F ⟶ G) [Mono j], n • 𝟙 F = 0 → n • 𝟙 G = 0 →
      Mono (cokernel.map (t.app F) (t.app G) _ _ (t.naturality j).symm)
end Specs.GeoVolumeTwo.EtaObstruction

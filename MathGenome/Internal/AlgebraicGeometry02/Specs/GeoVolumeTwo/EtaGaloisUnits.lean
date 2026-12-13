import MathGenome.Internal.RingModuleAssociativeAlgebra.Specs.RM03.Brauer.AbsoluteIsomorphism
import MathGenome.Internal.FieldAndGaloisTheoryDeepening.Specs.GaloisFormalization.GH.Cochains
import MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.KrullLayers

noncomputable section
namespace GeoVolumeTwo.EtaGaloisUnits
open GaloisFormalization.GH.Model
open Specs.RM03.Brauer.ContinuousCohomology (H2ContinuousValue)
universe u v w
variable (k : Type u) (S : Type v) [Field k] [Field S] [Algebra k S] [IsSepClosure k S]
local instance : TopologicalSpace Sˣ := ⊥
local instance : DiscreteTopology Sˣ := ⟨rfl⟩
local instance : ContinuousSMul Gal(S/k) Sˣ :=
  GaloisFormalization.GH.KrullLayers.continuous_unitsAction k S

namespace Specs

def hOneAt : Prop := Subsingleton (ContinuousH Gal(S/k) (Additive Sˣ) 1)

def comparisonAt : Prop :=
  ∃ e : Additive (H2ContinuousValue k S) ≃+ ContinuousH Gal(S/k) (Additive Sˣ) 2,
    ∀ c : RM03.Brauer.ContinuousCohomology.continuousCocycles k S,
    ∀ a : continuousCocycles Gal(S/k) (Additive Sˣ) 2,
    (∀ g h, a.val.val ![g,h] = Additive.ofMul (c.val.val (g,h))) →
    e (Additive.ofMul (RM03.Brauer.ContinuousCohomology.continuousClass c)) =
      continuousClass Gal(S/k) (Additive Sˣ) 2 a

def brauerAt : Prop :=
  ∃ g : AddCommGroup (BrauerGroup.{u,max u v w} k),
    _root_.Specs.RM03.Brauer.GroupLaws.{u,max v w} k g ∧
    letI := g
    Nonempty (BrauerGroup.{u,max u v w} k ≃+ ContinuousH Gal(S/k) (Additive Sˣ) 2)

def hOne : Prop :=
  ∀ (K : Type u) (T : Type v) [Field K] [Field T] [Algebra K T] [IsSepClosure K T],
    hOneAt.{u,v} K T

def comparison : Prop :=
  ∀ (K : Type u) (T : Type v) [Field K] [Field T] [Algebra K T] [IsSepClosure K T],
    comparisonAt.{u,v} K T

def brauer : Prop :=
  ∀ (K : Type u) (T : Type v) [Field K] [Field T] [Algebra K T] [IsSepClosure K T],
    brauerAt.{u,v,w} K T

end Specs
end GeoVolumeTwo.EtaGaloisUnits

import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Image

namespace Specs.PC2D1.FND04

universe u v

def preimage_lfp : Prop :=
  ∀ {V : Type u} {W : Type v} (π : V → W)
    (F : Set W →o Set W) (G : Set V →o Set V),
    (∀ A : Set W, π ⁻¹' (F A) = G (π ⁻¹' A)) →
    π ⁻¹' F.lfp = G.lfp

def preimage_gfp : Prop :=
  ∀ {V : Type u} {W : Type v} (π : V → W)
    (F : Set W →o Set W) (G : Set V →o Set V),
    (∀ A : Set W, π ⁻¹' (F A) = G (π ⁻¹' A)) →
    π ⁻¹' F.gfp = G.gfp

end Specs.PC2D1.FND04

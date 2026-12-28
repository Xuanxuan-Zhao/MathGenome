import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFiniteModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup

noncomputable section
open P202.Cellular P202Specs.AlexanderWhitney P202Specs.CupProduct
open scoped TensorProduct
namespace JointTopology.BLerayKunneth
universe u w
variable (R : Type u) [CommRing R] (U F : TopCat.{w})

abbrev Piece (n : ℕ) (i : Diagonal n) :=
  H R U i.val.1 ⊗[R] H R F i.val.2

def Expected.kunneth : Prop :=
  ∀ (R : Type u) [CommRing R] (U F : TopCat.{w}) [CWStructure F]
    [Finite (Σ n, Cell F n)], Module.Free R (HStar R F) → Module.Finite R (HStar R F) →
    Nonempty (NaturalCohomologyRing.{u,w} R) ∧
    ∀ (c : NaturalCohomologyRing.{u,w} R) (n : ℕ),
    ∃ e : (DirectSum (Diagonal n) (Piece R U F n)) ≃ₗ[R] H R (productSpace U F) n,
      ∀ (p q : ℕ) (h : p + q = n) (a : H R U p) (b : H R F q),
        e (DirectSum.lof R _ (Piece R U F n) ⟨(p,q), h⟩ (a ⊗ₜ[R] b)) =
          h ▸ (c.ring (productSpace U F)).product p q
            (hPullback R (firstProjection U F) p a)
            (hPullback R (secondProjection U F) q b)
end JointTopology.BLerayKunneth

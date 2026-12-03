import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.CellularChains P202Specs.SingularChains
open P202Specs.RelativeSingularChains

universe u

namespace KTheoryFoundations.IntegralSkeletalLayers

variable (X : Type u) [TopologicalSpace X] [CWStructure X] (B : Subcomplex X)

/-- The skeleton with its intersection with the subcomplex, in the subspace topology. -/
def skeletalSubcomplexPair (m : ℕ) : Pair.{u} :=
  ⟨skeletalSpace X m, {x | x.val ∈ B.carrier}⟩

/-- Inclusion of consecutive relative stages. -/
def skeletalSubcomplexInclusion (m : ℕ) :
    skeletalSubcomplexPair X B m ⟶ skeletalSubcomplexPair X B (m + 1) :=
  ⟨P202Specs.CellularComparison.skeletonInclusion X (Nat.le_succ m), fun _ hx => hx⟩

/-- The quotient complex of two successive ordinary integral relative singular stages. -/
def integralSkeletalLayer (m : ℕ) : ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  cokernel ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map (skeletalSubcomplexInclusion X B m))

/-- Integral homology of the layer, with the basis specified by actual characteristic disks. -/
def IntegralLayerCalculation : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (B : Subcomplex X) (n : ℕ),
    (∀ g : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ),
      ∃ b : Module.Basis {d : Cell X n // d ∉ B.cells n} ℤ
          ((integralSkeletalLayer X B n).homology (n : ℤ)),
        ∀ d, ∃ F : ordinary ℤ ℤ (referenceDiskPair.{u} n) ⟶ integralSkeletalLayer X B n,
          projection (ordinaryFunctor ℤ ℤ) (referenceDiskPair.{u} n) ≫ F =
            (ordinaryFunctor ℤ ℤ).map (characteristicPairMap (X := X) n d.val).map ≫
              projection (ordinaryFunctor ℤ ℤ) (skeletalSubcomplexPair X B (n + 1)) ≫
                cokernel.π ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map
                  (skeletalSubcomplexInclusion X B n)) ∧
          b d = homologyMap F (n : ℤ) (g 1)) ∧
      ∀ j : ℤ, j ≠ (n : ℤ) → IsZero ((integralSkeletalLayer X B n).homology j)

end KTheoryFoundations.IntegralSkeletalLayers

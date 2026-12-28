import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.BoundaryClass

noncomputable section
namespace JointTopology.IntervalOrientation
open CategoryTheory SmoothManifolds ModelData DetData OrientationData
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
  P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass.PrismLift
universe u

def edge {W : Type u} [TopologicalSpace W] (γ : C(unitInterval, W)) :
    Simplex (TopCat.of W) 1 :=
  (simplexEquiv (TopCat.of W) 1).symm
    (γ.comp ⟨Convexity.StdSimplex.homeomorphI, Convexity.StdSimplex.homeomorphI.continuous⟩)

def Rep (P : Pair.{u}) (y : Chains ℤ P.space 1) (g : relativeHomology ℤ ℤ P 1) : Prop :=
  (ordinary ℤ ℤ P).homologyι 1 g = (ordinary ℤ ℤ P).pOpcycles 1 (quotientChain ℤ P 1 y)

def orientationType : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] (P : JointTopology.Manifold 1 .halfSpace W)
    (z : SmoothOrientation P)
    (A : P202Specs.LocalOrientation.Manifold 1 (Interior (JointTopology.boundary P))),
    ∃ s : SignedCharts P, RepresentsSignedCharts z.val s ∧
      ∃ o : P202Specs.LocalOrientation.Orientation ℤ A,
        ∀ (c : ModelChart 1 .halfSpace W) (hc : c ∈ P.smoothStructure.val)
          (x : Interior (JointTopology.boundary P)) (hx : x.val ∈ c.source)
          (γ : C(unitInterval, W)), (∀ t, γ t ∈ c.source) →
          (c (γ 0)).val 0 < (c x.val).val 0 →
          (c x.val).val 0 < (c (γ 1)).val 0 →
          Rep (localPair W x.val)
            (Finsupp.single (edge γ) (if s.sign c hc ⟨x.val,hx⟩ then 1 else -1))
            ((relativeHomologyFunctor ℤ ℤ 1).map
              (interiorLocalInclusion (JointTopology.boundary P) x) (o.val x))
end JointTopology.IntervalOrientation

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.LineValueSpec
open Bundles.Projective DiskSpec LinearSignSpec BundleOrientationSpec EulerSpec LocalSystems
attribute [-instance] AddCommGroup.toIntModule
variable {K : Type} [RCLike K] (V : VBundle ℝ (Lines K 1))

/-- A real bundle model for the dual. The two coordinate functionals and
their scalar multiples are continuous in total space. -/
structure Dual where
  identify : ∀ p : Lines K 1, V.E p ≃+ (p.space →ₗ[K] K)
  scalar : ∀ p (t : ℝ) v, identify p (t • v) = (RCLike.ofReal t : K) • identify p v
  coord : Fin 2 → ∀ p : Lines K 1, K → V.E p
  formula : ∀ i p t v, identify p (coord i p t) v = t * v.val i.val
  cont : ∀ i, Continuous (fun z : Lines K 1 × K => (⟨z.1, coord i z.1 z.2⟩ : V.Total))

def affineVector (z : K) : Fin 2 → K := ![1,z]

def localize (p : Lines K 1) : base (Lines K 1) ⟶ localPair (Lines K 1) p :=
  ⟨𝟙 _,fun _ h => h.elim⟩

/-- A fundamental cycle is specified by its image in local homology at
[1:0]. The positive disk is taken in the affine coordinate, in the same
ordered real basis as the fiber. In dimension one we evaluate on the
mod-two reduction of the integral fundamental cycle of the circle. -/
def Value (R : Type) [CommRing R] (std : E V.rank ≃L[ℝ] K) : Prop :=
  ∀ (D : Dual V) (hr : 0 < V.rank) (O : BOrientationSpec.Orientation V)
    (p : Lines K 1) (A : DiskSpec.punctured V.rank ⟶ localPair (Lines K 1) p),
    A.map (0 : E V.rank) = p →
    (∀ z, (A.map z : Lines K 1).space = Submodule.span K {pad (n := 1) (affineVector (std z))}) →
    ∀ b : BOrientationSpec.Frame V p, (∀ z, b z = D.coord 0 p (std z)) →
    ∀ g : relativeHomology ℤ ℤ (DiskSpec.punctured V.rank) V.rank,
    Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E V.rank)) 1 g →
    ∀ φ : O.system ⟶ constant (TopCat.of (Lines K 1)) (ModuleCat.of ℤ R),
    φ.app ⟨p⟩ (O.fiber p ((relativeHomologyFunctor ℤ ℤ V.rank).map (induced b) g)) = (1 : R) →
    ∀ c : P202Specs.SingularChains.Chains ℤ (TopCat.of (Lines K 1)) V.rank,
    ∀ z : ((ordinary ℤ ℤ (base (Lines K 1))).sc (V.rank : ℤ)).g.hom.ker,
    coords (base (Lines K 1)) V.rank z.val = Submodule.Quotient.mk c →
    (relativeHomologyFunctor ℤ ℤ V.rank).map (localize p)
      (cycleValue _ (V.rank : ℤ) z) = (relativeHomologyFunctor ℤ ℤ V.rank).map A g →
    ∀ a : ThomSpec.cycles ℤ (base (Lines K 1)) O.system V.rank,
    Submodule.Quotient.mk a = integralEuler V O hr →
    Compare.evaluate (TopCat.of (Lines K 1)) (ModuleCat.of ℤ R) V.rank
      (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s)) c = (1 : R)

def realType : Prop :=
  ∀ (V : VBundle ℝ (Lines ℝ 1)) (std : E V.rank ≃L[ℝ] ℝ),
    Value V (ZMod 2) std

def complexType : Prop :=
  ∀ (V : VBundle ℝ (Lines ℂ 1)) (std : E V.rank ≃L[ℝ] ℂ)
    (h : V.rank = 2), (∀ z, (std z).re = z ⟨0, by omega⟩ ∧
      (std z).im = z ⟨1, by omega⟩) → Value V ℤ std
end JointTopology.LineValueSpec

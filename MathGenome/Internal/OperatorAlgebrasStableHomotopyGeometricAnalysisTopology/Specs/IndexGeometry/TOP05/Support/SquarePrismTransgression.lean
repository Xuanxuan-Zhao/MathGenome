import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalSquareStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismConvergence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open P202Specs.SingularChains EMRepresentSpec UniversalHomologySpec ProductSpec
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Transgression
abbrev k := ZMod 2

def endpoint {B : Type} [TopologicalSpace B] {b : B} {p : ℕ}
    (u : Prisms.Cell b p 0) : Simplex (TopCat.of B) p :=
  (simplexEquiv _ _).symm ⟨fun a => u.eval (a,.single 0,1), by fun_prop⟩

def vertical {X B : BasedSpace.{0}} (f : BasedMap (suspension X) B) {j : ℕ}
    (s : Simplex X.space j) : Prisms.Cell B.point 0 j where
  eval := ⟨fun z => asPath (adjoint f (simplexEquiv _ _ s z.2.1)) z.2.2,
    f.hom.continuous.comp ((continuous_suspMk X).comp
      (continuous_snd.snd.prodMk ((simplexEquiv _ _ s).continuous.comp continuous_snd.fst)))⟩
  start _ _ := (asPath (adjoint f _)).source
  finish _ _ _ := (asPath (adjoint f _)).target.trans (asPath (adjoint f _)).target.symm

def Expected : Prop :=
  ∀ (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB k)) (n j : ℕ), 0 < n → ∀ hj : 0 < j,
    ∀ (x : Group 2 n j) (z : Group 2 (n+1) (j+1)),
    Suspended x (pullH (sigma k h n) k (j+1) z) →
    let b : (K k (n+1)).space := (K k (n+1)).point
    let A := Prisms.total b false
    ∃ (c : (RC (space 2 (n+1)) k).cycles ((j+1 : ℕ) : ℤ))
      (a : (RC (space 2 n) k).cycles (j : ℤ))
      (Y X : Prisms.Co b) (w : ProductSpec.Co (K k n).space (j-1) k),
      rClass _ k (j+1) c = z ∧ rClass _ k j a = x ∧
      Y ∈ A.F 0 j ∧ A.D Y = X ∧ X ∈ A.F (j+1) (j+1) ∧
      (∀ u, X (j+1) 0 u = rVal _ k (j+1) c (Finsupp.single (endpoint (B := (K k (n+1)).space) u) 1)) ∧
      ∀ s : Simplex (K k n).space j,
        Y 0 j (vertical (sigma k h n) s) =
        (rVal _ k j a + ((show j-1+1 = j by omega) ▸ (ProductSpec.d w)) :
          ProductSpec.Co (K k n).space j k) (Finsupp.single s 1)
end Transgression
end IndexGeometry.TOP05.UniversalSquareStep

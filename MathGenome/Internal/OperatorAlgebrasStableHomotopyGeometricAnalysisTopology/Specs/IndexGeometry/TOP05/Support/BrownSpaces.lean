import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BrownExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Homotopy
universe u
namespace IndexGeometry.TOP05.BrownSpec
open Cohomology

def extension : Prop :=
  ∀ (E : Theory.{u}) (j : ℤ) (K : CW.{u}) (a : E.H j K),
    PathConnectedSpace K.val → universal E j K a →
    ∀ (A X : CW.{u}) (i : BasedMap A.val X.val), subcomplex (Z := A) (K := X) i →
    PathConnectedSpace X.val → ∀ (f : BasedMap A.val K.val) (x : E.H j X),
    E.pull j f a = E.pull j i x →
    ∃ g : BasedMap X.val K.val, g.comp i = f ∧ E.pull j g a = x

def connectedRepresentation : Prop :=
  ∀ (E : Theory.{u}) (j : ℤ) (K : CW.{u}) (a : E.H j K),
    PathConnectedSpace K.val → universal E j K a →
    ∀ X : CW.{u}, PathConnectedSpace X.val → Function.Bijective (evaluate E j X K a)

def loopRepresentation : Prop :=
  ∀ (E : Theory.{u}) (j : ℤ) (K : CW.{u}) (a : E.H (j+1) K),
    PathConnectedSpace K.val → universal E (j+1) K a →
    ∃ (L : CW.{u}) (p : BasedMap L.val (Spaces.mappingSpace SpaceBridge.circle K.val))
      (b : E.H j L), HPi.Spec.weakEquivalence p.hom ∧
      ∀ X : CW.{u}, Function.Bijective (evaluate E j X L b)

def representation : Prop :=
  ∀ (E : Theory.{u}) (j : ℤ), ∃ (L : CW.{u}) (b : E.H j L),
    ∀ X : CW.{u}, Function.Bijective (evaluate E j X L b)

end IndexGeometry.TOP05.BrownSpec

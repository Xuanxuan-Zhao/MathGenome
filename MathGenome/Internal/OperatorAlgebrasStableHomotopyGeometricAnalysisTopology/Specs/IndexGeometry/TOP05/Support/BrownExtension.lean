import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ReducedTheory

noncomputable section
open JointGeometry.Spectra.Specs
universe u
namespace IndexGeometry.TOP05.BrownSpec
open Cohomology

def sphere (i : ℕ) : BasedSpace.{u} :=
  based (ULift.{u} (Spaces.sphere i)) (ULift.up (Spaces.sphere i).point)

def subcomplex {Z K : CW.{u}} (f : BasedMap Z.val K.val) : Prop :=
  Topology.IsEmbedding f.hom ∧
    ∃ (c : Spaces.basedCells K.val) (A : Spaces.pairs K.val c),
      letI := c.val
      Set.range f.hom = A.val.carrier

def evaluate (E : Theory.{u}) (j : ℤ) (S K : CW.{u}) (a : E.H j K) :
    Spaces.Classes S.val K.val → E.H j S :=
  Quotient.lift (fun f => E.pull j (X := S) (Y := K) f a)
    (fun f g h => DFunLike.congr_fun (E.homotopy j (X := S) (Y := K) f g h) a)

/-- Positive homotopy groups in their based sphere model. -/
def universal (E : Theory.{u}) (j : ℤ) (K : CW.{u}) (a : E.H j K) : Prop :=
  ∀ n : ℕ, ∃ s : IsObject (sphere.{u} (n+1)),
    Function.Bijective (evaluate E j ⟨_, s⟩ K a)

def enlargement : Prop :=
  ∀ (E : Theory.{u}) (j : ℤ) (Z : CW.{u}), PathConnectedSpace Z.val →
    ∀ z : E.H j Z, ∃ (K : CW.{u}) (f : BasedMap Z.val K.val) (a : E.H j K),
      PathConnectedSpace K.val ∧ subcomplex (Z := Z) (K := K) f ∧
      E.pull j (X := Z) (Y := K) f a = z ∧ universal E j K a

end IndexGeometry.TOP05.BrownSpec

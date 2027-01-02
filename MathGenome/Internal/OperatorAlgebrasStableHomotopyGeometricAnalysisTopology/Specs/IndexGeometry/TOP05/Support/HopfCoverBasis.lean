import Mathlib.Algebra.Module.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfRestriction
import Mathlib.Algebra.Module.Submodule.Basic

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]

abbrev SpaceLetter (p : ℕ) (I : Type) := Submodule (ZMod p) (I → ZMod p)
def pick (q i : I) : ZMod p := if i = q then 1 else 0
def component (A : Tables p I) (n : ℕ) (f : I → ZMod p) (i : I) :=
  if A.deg i = n then f i else 0
def dualProduct (A : Tables p I) (f g : I → ZMod p) (i : I) : ZMod p :=
  ∑ j, f j * ∑ k, A.d i j k * g k
def shiftL (A : Tables p I) (j : I) (f : I → ZMod p) (i : I) := ∑ k, A.m j i k * f k
def shiftR (A : Tables p I) (j : I) (f : I → ZMod p) (i : I) := ∑ k, A.m i j k * f k

structure Coordinates (A : Tables p I) (V : SpaceLetter p I) : Prop where
  unit : pick A.e ∈ V
  graded : ∀ n f, f ∈ V → component A n f ∈ V
  mul : ∀ f g, f ∈ V → g ∈ V → dualProduct A f g ∈ V
  left : ∀ j f, f ∈ V → shiftL A j f ∈ V
  right : ∀ j f, f ∈ V → shiftR A j f ∈ V

structure Extension (A : Tables p I) (U V : SpaceLetter p I) : Prop where
  small : Coordinates A U
  large : Coordinates A V
  lt : U < V
  cover : ∀ W, Coordinates A W → U ≤ W → W < V → W ≤ U

def power (A : Tables p I) (a : I → ZMod p) : ℕ → I → ZMod p
  | 0 => pick A.e
  | n+1 => dualProduct A (power A a n) a

def Homogeneous (A : Tables p I) (D : ℕ) (a : I → ZMod p) : Prop :=
  ∀ i, a i ≠ 0 → A.deg i = D

structure Generator (A : Tables p I) (U V : SpaceLetter p I) where
  D : ℕ
  a : I → ZMod p
  h : ℕ
  height : h = if D % 2 = 1 ∨ p = 2 then 2 else p
  pos : 0 < D
  homogeneous : Homogeneous A D a
  mem : a ∈ V
  outside : a ∉ U
  left : ∀ j, j ≠ A.e → shiftL A j a ∈ U
  right : ∀ j, j ≠ A.e → shiftR A j a ∈ U
  relation : power A a h ∈ U
  basis : ∀ f ∈ V, ∃! b : Fin h → U,
    (∑ j, dualProduct A (b j).val (power A a j.val)) = f

def coverBasisSpec : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V → Nonempty (Generator A U V)

end IndexGeometry.TOP05.HopfSeries

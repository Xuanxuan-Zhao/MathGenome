import Mathlib.Data.Finset.NatAntidiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor

noncomputable section
namespace IndexGeometry.TOP05.MilnorConvolutionSpec
open UniversalHomologySpec MilnorSpec

abbrev Fn (p : ℕ) := Word → ZMod p

def Supported (p d : ℕ) (f : Fn p) : Prop :=
  ∀ w, f w ≠ 0 → weight p w = d ∧ (p = 2 → 0 ∉ w)

def takePower (i : ℕ) (w : Word) : Word := if i = 0 then w else i :: w

/-- Sum a test over the signed Cartan splittings of the input. -/
def splitSum (p : ℕ) : Word → (Word → Word → ZMod p) → ZMod p
  | [], h => h [] []
  | 0 :: w, h => if p = 2 then 0 else
      splitSum p w (fun a b => h (0 :: a) b) +
      splitSum p w (fun a b => (-1)^weight p a * h a (0 :: b))
  | (i+1) :: w, h => ∑ t ∈ Finset.HasAntidiagonal.antidiagonal (i+1),
      splitSum p w (fun a b => h (takePower t.1 a) (takePower t.2 b))

def convolution (p : ℕ) (f g : Fn p) (w : Word) : ZMod p :=
  splitSum p w fun a b => f a * g b

def delta (p : ℕ) (v : Word) : Fn p := fun w => if w = v then 1 else 0

def prod (p : ℕ) (f : ℕ → Fn p) : List ℕ → Fn p
  | [] => delta p []
  | i :: l => convolution p (f i) (prod p f l)

def power (p : ℕ) (f : Fn p) : ℕ → Fn p
  | 0 => delta p []
  | n+1 => convolution p (power p f n) f

abbrev Lists := List ℕ × List ℕ
def mass (p : ℕ) (l : Lists) := (l.1.map (p^·)).sum + (l.2.map (p^·)).sum

def indices (p : ℕ) : Word → Lists
  | [] => ([],[])
  | 0 :: w => ((indices p w).1,0 :: (indices p w).2)
  | (i+1) :: w =>
    let l := indices p w
    (List.replicate (i+1 - mass p l) 1 ++ l.1.map Nat.succ,l.2.map Nat.succ)

def test (p : ℕ) (l : Lists) : Fn p :=
  convolution p (prod p (fun i => delta p (tower p i)) l.1)
    (prod p (fun i => delta p (tower p i ++ [0])) l.2)

-- Definitionally the key in UniversalOddIndependence.
def key (w : Word) : List (WithTop ℕ) :=
  w.map fun (i : ℕ) => if i = 0 then ⊤ else (i : WithTop ℕ)

def triangular : Prop :=
  ∀ p : ℕ, p.Prime → ∀ w, admissible p w →
    test p (indices p w) w ≠ 0 ∧
    ∀ z, admissible p z → weight p z = weight p w → key w < key z →
      test p (indices p w) z = 0

def frobeniusTower : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k i : ℕ,
    power p (delta p (tower p k)) (p^i) = delta p ((tower p k).map (p^i * ·))

def closure : Prop :=
  ∀ p : ℕ, p.Prime → ∀ d e f g, Supported p d f → Supported p e g →
    Supported p (d+e) (convolution p f g) ∧
    convolution p (delta p []) f = f ∧ convolution p f (delta p []) = f
end IndexGeometry.TOP05.MilnorConvolutionSpec

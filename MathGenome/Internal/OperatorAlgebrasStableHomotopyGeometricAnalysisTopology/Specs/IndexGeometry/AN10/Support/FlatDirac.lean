import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TorusFourier
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Triple

noncomputable section
open MeasureTheory UnitAddTorus FourVolumeAnalysis.AN09 ExpandedFA.Unbounded
open scoped InnerProductSpace
namespace IndexGeometry.AN10.FlatDirac
open Torus

abbrev H (d : ℕ) (S : Type) [NormedAddCommGroup S] := lp (fun _ : Freq d => S) 2
abbrev Wedge (d : ℕ) := EuclideanSpace ℂ (Finset (Fin d))

variable {d : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def Clifford [CompleteSpace S] (c : Fin d → S →L[ℂ] S) : Prop :=
  (∀ j, star (c j) = c j) ∧ ∀ j l,
    c j * c l + c l * c j = if j = l then 2 • (1 : S →L[ℂ] S) else 0

def lengthK (k : Freq d) := Real.sqrt (∑ j, (k j : ℝ)^2)
def weight (k : Freq d) := 2 * Real.pi * lengthK k
def block (c : Fin d → S →L[ℂ] S) (k : Freq d) : S →L[ℂ] S :=
  (2 * Real.pi : ℝ) • ∑ j, (k j : ℝ) • c j

def Acts (D : Operator ℂ (H d S) (H d S)) (B : Freq d → S →L[ℂ] S) : Prop :=
  ∀ x y, (x,y) ∈ D.graph ↔ ∀ k, y k = B k (x k)

def SquareGraph {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : Operator ℂ V V) (x z : V) := ∃ y, (x,y) ∈ D.graph ∧ (y,z) ∈ D.graph

def mode (k : Freq d) (v : S) : C(T d,S) := ⟨fun x => mFourier k x • v, by fun_prop⟩
def partialMode (k : Freq d) (j : Fin d) (x : T d) :=
  deriv (fun t : ℝ => mFourier k (x + project (Pi.single j t))) 0

def PolyGraph (c : Fin d → S →L[ℂ] S) : Set (H d S × H d S) :=
  ↑(Submodule.span ℂ {p | ∃ (k : Freq d) (v : S),
    p = (lp.single 2 k v, lp.single 2 k
      (-Complex.I • ∑ j, c j (partialMode k j 0 • v)))})

namespace Specs
def exterior : Prop := ∀ d : ℕ, 1 ≤ d →
  ∃ a : Fin d → Wedge d →L[ℂ] Wedge d,
    (∀ j (s : Finset (Fin d)), a j (EuclideanSpace.single s 1) =
      if j ∈ s then 0 else ((-1 : ℂ) ^ (s.filter (· < j)).card) •
        EuclideanSpace.single (insert j s) 1) ∧
    Clifford (fun j => a j + star (a j))

variable [FiniteDimensional ℂ S] [Nontrivial S]
local instance : CompleteSpace S := FiniteDimensional.complete ℂ S

def action : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ (S : Type) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S],
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    ∃ (U : Lp S 2 (haar d) ≃ₗᵢ[ℂ] H d S)
      (M : C(T d,ℂ) →⋆ₐ[ℂ] (H d S →L[ℂ] H d S)),
      (∀ f k, U f k = mFourierCoeff f k) ∧
      (∀ k v, U ((mode k v).toLp 2 (haar d) ℂ) = lp.single 2 k v) ∧
      Function.Injective M ∧
      ∀ f x, ∀ᵐ t ∂haar d, U.symm (M f (U x)) t = f t • x t

def dirac : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ (S : Type) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S],
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    ∀ c : Fin d → S →L[ℂ] S, Clifford c →
      (∀ (k : Freq d) j x, partialMode k j x = 2 * Real.pi * Complex.I * (k j : ℂ) * mFourier k x) ∧
      (∀ k v, block c k (block c k v) = weight k ^ 2 • v) ∧
      ∃ D L : Operator ℂ (H d S) (H d S),
        Acts D (block c) ∧ closure (PolyGraph c) = (D.graph : Set _) ∧
        (∀ x : H d S, x ∈ D.domain ↔ Summable (fun k => lengthK k ^ 2 * ‖x k‖ ^ 2)) ∧
        SymmetricSpec.selfAdjoint D ∧ Triple.Spec.CompactResolvent D ∧
        Acts L (fun k => weight k • (1 : S →L[ℂ] S)) ∧
        SymmetricSpec.selfAdjoint L ∧
        (∀ x : L.domain, 0 ≤ (inner ℂ (x : H d S) (L x)).re) ∧
        (∀ x z, SquareGraph L x z ↔ SquareGraph D x z)

end Specs
end IndexGeometry.AN10.FlatDirac

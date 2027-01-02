import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverFiltration
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.End

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Columns
open HopfRestrictionSpec Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (A : Tables p I) {U V : SpaceLetter p I}

variable {A}
def RawRem (G : Generator A U V) (r n : ℕ) (y : Co p I) : Prop :=
  y ∈ E G r n ∨ ∃ t b, n = t+1 ∧ b ∈ E G (r+1) t ∧ y - differential A b ∈ E G r n

namespace Vertical

abbrev Words (p : ℕ) := List ℕ → ZMod p
variable (h : ℕ)
def Valid (w : List ℕ) := ∀ a ∈ w, 0 < a ∧ a < h

def d (f : Words p) : Words p
  | [] => 0
  | [_] => 0
  | a::b::w => (if a+b < h then f ((a+b)::w) else 0) - d (fun u => f (a::u)) (b::w)

abbrev TensorCo (p : ℕ) (I : Type) := List ℕ → Co p I

def total (A : Tables p I) (f : TensorCo p I) (w : List ℕ) (u : List I) : ZMod p :=
  d h (fun v => f v u) w + (-1)^w.length * differential A (f w) u

end Vertical

open Vertical
/-- Pairing with the vertical monomial t^j in the dual algebra. -/
def Reads (G : Generator A U V) (L : ℕ → (I → ZMod p) →ₗ[ZMod p] ZMod p) :=
  ∀ j, 0 < j → j < G.h → ∀ k, k < G.h → ∀ b ∈ U,
    L j (dualProduct A b (power A G.a k)) = if j = k then (j.factorial : ZMod p) * b A.e else 0

abbrev Readers (p : ℕ) (I : Type) := ℕ → (I → ZMod p) →ₗ[ZMod p] ZMod p

def readWord (L : Readers p I) : List ℕ → Co p I →ₗ[ZMod p] ZMod p
  | [] => LinearMap.proj []
  | a::w =>
    { toFun := fun f => L a (fun i => readWord L w (fun u => f (i::u)))
      map_add' := by
        intro x y
        rw [← map_add]
        congr 1
        funext i
        exact (readWord L w).map_add (fun u => x (i::u)) (fun u => y (i::u))
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext i
        exact (readWord L w).map_smul c (fun u => x (i::u)) }

def slice (i : I) : Module.End (ZMod p) (Co p I) where
  toFun f u := f (i::u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (L : Readers p I) (a : ℕ) : Module.End (ZMod p) (Co p I) :=
  ∑ i, L a (pick i) • slice i

def signV (G : Generator A U V) (a : ℕ) (u : List I) : ZMod p :=
  (-1)^(G.D * a * (u.map A.deg).sum)

/-- Shuffles with vertical letters first in the source tensor. -/
def shuffle (G : Generator A U V) (L : Readers p I) :
    List ℕ → List I → Co p I →ₗ[ZMod p] ZMod p
  | [], u => LinearMap.proj u
  | a::v, [] => readWord L (a::v)
  | a::v, i::u =>
      signV G a (i::u) • ((shuffle G L v (i::u)).comp (pull L a)) +
      ((-1 : ZMod p)^(a::v).length) • ((shuffle G L (a::v) u).comp (slice i))
termination_by v u => v.length + u.length
decreasing_by all_goals simp <;> omega

def imageWord (G : Generator A U V) (L : Readers p I) (v : List ℕ) :
    Module.End (ZMod p) (Co p I) := LinearMap.pi (shuffle G L v)

def unscaled (G : Generator A U V) (L : Readers p I) (y : Co p I) : TensorCo p I :=
  fun v u => shuffle G L v u y

def ShuffleChain (G : Generator A U V) (L : Readers p I) :=
  ∀ r n y, y ∈ E G r n → ∀ v, Valid G.h v → v.sum = r → ∀ u, A.e ∉ u →
    shuffle G L v u (differential A y) = total G.h A (unscaled G L y) v u

def ShuffleKernel (G : Generator A U V) (L : Readers p I) :=
  ∀ r n y, y ∈ E G (r+1) n → differential A y ∈ E G r (n+1) →
    (∀ v, Valid G.h v → v.sum = r+1 → imageWord G L v y ∈ Invisible A) →
    RawRem G r n y

def readersSpec : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V →
      ∀ G : Generator A U V, ∃ L, Reads G L

namespace LeadingSpec
def tensor (f g : I → ZMod p) := fun i j => f i * g j
def mono (G : Generator A U V) (k : ℕ) (f : I → ZMod p) :=
  ∃ b ∈ U, f = dualProduct A b (power A G.a k)
def level (G : Generator A U V) (r : ℕ) :=
  Submodule.span (ZMod p) {z | ∃ k l f g, k+l ≤ r ∧ mono G k f ∧
    mono G l g ∧ z = tensor f g}
def coproduct (A : Tables p I) (b : I → ZMod p) := fun i => shiftL A i b
end LeadingSpec

open LeadingSpec in
def leadingSpec : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
    ∃ R : Module.End (ZMod p) (I → I → ZMod p),
      (∀ b ∈ U, ∀ j : ℕ, coproduct A (dualProduct A b (power A G.a (j+1))) -
        (R ^ (j+1)) (coproduct A b) ∈ level G j) ∧
      (∀ k : ℕ, k < G.h → ∀ f g : I → ZMod p, (R ^ k) (tensor f g) =
        ∑ m ∈ range (k+1), (k.choose m) • tensor
          (dualProduct A f (power A G.a m))
          (dualProduct A (fun i => (-1 : ZMod p)^(A.deg i * (G.D*m)) * g i)
            (power A G.a (k-m))))

end IndexGeometry.TOP05.HopfSeries.Columns

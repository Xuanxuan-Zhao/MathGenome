import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Constructions.SumProd

noncomputable section
namespace JointTopology.SurfaceModels
open Topology Real
open scoped ContDiff

abbrev Space3 := ℝ × ℂ
abbrev Space4 := ℂ × ℂ

def sphere : Set Space3 := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}
def torus : Set Space4 := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}

def project (p : Space3) : Space4 := (p.1 * p.2, p.2 ^ 2)

/-- Write a = exp(iu/2), b = exp(iv). The free involution is
(a,b) ↦ (-a,conj b), i.e. one turn in u and reversal of v. -/
def klein (p : Space4) : Space4 :=
  ((2 + (p.2.re : ℂ)) * p.1 ^ 2, (p.2.im : ℂ) * p.1)

def anti (x y : sphere) := x = y ∨ x.val = -y.val
def flip (x y : torus) := x = y ∨ x.val = (-y.val.1, star y.val.2)

abbrev Plane := ℝ × ℝ

/-- A parametrization of an open patch with smooth ambient coordinate functions. -/
def Patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (p : Plane → S) : Prop :=
  IsOpenEmbedding p ∧ ContDiff ℝ ∞ (fun u => (p u).val) ∧
  ∃ a : E → Plane, (∀ u, a (p u) = u) ∧ ∀ u, ContDiffAt ℝ ∞ a (p u).val

/-- Local homeomorphisms give charts by restriction to injective open sheets.
At every pair of matching parameters the local change of coordinates is
smooth. Reversing the pair gives the inverse change. -/
def SurfaceAtlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (r : S → S → Prop) (g : Quot r → Space4) : Prop :=
  (∀ x : S, ∃ p : Plane → S, Patch p ∧ x ∈ Set.range p) ∧
  (∀ p : Plane → S, Patch p →
    IsLocalHomeomorph (Quot.mk r ∘ p) ∧ ContDiff ℝ ∞ (g ∘ Quot.mk r ∘ p) ∧
    ∀ u, Function.Injective (fderiv ℝ (g ∘ Quot.mk r ∘ p) u)) ∧
  ∀ p q : Plane → S, Patch p → Patch q → ∀ u v, Quot.mk r (p u) = Quot.mk r (q v) →
    ∃ a : Plane → Plane, ContDiffAt ℝ ∞ a u ∧ a u = v ∧
      ∀ᶠ w in 𝓝 u, Quot.mk r (q (a w)) = Quot.mk r (p w)

def Embedded {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (r : S → S → Prop) (f : E → Space4) : Prop :=
  ContDiff ℝ ∞ f ∧
  (∀ (c : ℝ → E) (v : E), (∀ t, c t ∈ S) → HasDerivAt c v 0 →
    HasDerivAt (f ∘ c) 0 0 → v = 0) ∧
  (∀ x y : S, f x = f y ↔ r x y) ∧
  CompactSpace (Quot r) ∧
  ∃ g : Quot r → Space4, IsEmbedding g ∧ (∀ x, g (Quot.mk r x) = f x) ∧
    SurfaceAtlas S r g

def sphereType := Embedded sphere Eq (fun p => (p.1, p.2))
def torusType := Embedded torus Eq id
def projectiveType := Embedded sphere anti project ∧ IsLocalHomeomorph (Quot.mk anti)
def kleinType := Embedded torus flip klein ∧ IsLocalHomeomorph (Quot.mk flip) ∧
  ∀ u v : ℝ, let p : Space4 := (⟨cos (u/2), sin (u/2)⟩, ⟨cos v, sin v⟩)
    p ∈ torus ∧ klein p =
      (⟨(2 + cos v) * cos u, (2 + cos v) * sin u⟩,
       ⟨sin v * cos (u/2), sin v * sin (u/2)⟩)
def kleinAnglesType :=
    let p : ℝ → ℝ → Space4 := fun u v : ℝ => (⟨cos (u/2), sin (u/2)⟩, ⟨cos v, sin v⟩)
    (∀ x : torus, ∃ u v, p u v = x.val) ∧
    ∀ u v, p u (v + 2 * π) = p u v ∧
      p (u + 2 * π) v = (-(p u (-v)).1, star (p u (-v)).2)
end JointTopology.SurfaceModels

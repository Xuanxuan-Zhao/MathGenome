import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointTopology.Cap
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u

abbrev period : ℝ := 2 * Real.pi
abbrev Circle := AddCircle period

/-- Positive derivative in oriented angular charts, with any chosen representative
of the image point. -/
def Positive (e : Circle ≃ₜ Circle) : Prop :=
  ∀ x y : ℝ, e x = (y : Circle) → ∃ g : ℝ → ℝ, g x = y ∧
    ContDiffAt ℝ ∞ g x ∧ 0 < deriv g x ∧ ∀ᶠ (t : ℝ) in 𝓝 x, e t = (g t : Circle)

def Lift (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧ ∀ x, h (x + period) = h x + period

def liftType : Prop := ∀ e, Positive e → ∃ h, Lift h ∧ ∀ x : ℝ, e x = (h x : Circle)

def blend (h : ℝ → ℝ) (s x : ℝ) := (1-s)*x + s*h x

/-- Equivariant lifts describe the isotopy on the quotient. -/
def interpolationType : Prop := ∀ h, Lift h →
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => blend h p.1 p.2) ∧
  blend h 0 = id ∧ blend h 1 = h ∧
  ∀ s ∈ Icc (0:ℝ) 1, Lift (blend h s) ∧ StrictMono (blend h s) ∧
    ∃ e : Circle ≃ₜ Circle, Positive e ∧ ∀ x : ℝ, e x = (blend h s x : Circle)

def collarType : Prop := ∀ h, Lift h → ∀ r : ℝ, 0 < r →
  ∃ (χ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ < r ∧ ContDiff ℝ ∞ χ ∧
    (∀ t, χ t ∈ Icc (0:ℝ) 1) ∧ (∀ t ≤ δ, χ t = 1) ∧ (∀ t ≥ r, χ t = 0) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => blend h (χ p.1) p.2) ∧
    ∀ t, Lift (blend h (χ t)) ∧ ∃ e : Circle ≃ₜ Circle,
      Positive e ∧ ∀ x : ℝ, e x = (blend h (χ t) x : Circle)

/-- Choose cuts in matching gaps and enumerate the arcs in that order.
The given germs on the closed intervals include their endpoint jets. -/
def intervalsType : Prop := ∀ (n : ℕ) (a b : Fin n → ℝ) (g : Fin n → ℝ → ℝ),
  (∀ i, a i < b i) →
  (∀ i j, i < j → b i < a j ∧ g i (b i) < g j (a j)) →
  (∀ i j, b i < a j + period ∧ g i (b i) < g j (a j) + period) →
  (∀ i, ∀ x ∈ Icc (a i) (b i), ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ (g i) t ∧ 0 < deriv (g i) t) →
  ∃ h, Lift h ∧ ∀ i, ∀ x ∈ Icc (a i) (b i), h =ᶠ[𝓝 x] g i

def reflectionType : Prop := ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ,
  (∀ x y : ℝ, R (x + y * Complex.I) = x - y * Complex.I) ∧
  ∀ t : ℝ, R (Real.cos t + Real.sin t * Complex.I) = Real.cos (-t) + Real.sin (-t) * Complex.I

variable (D : Input.{u} 1)
def Full : Prop := range D.F.map = boundary D.M.smooth ∧ range D.G.map = boundary D.N.smooth

/-- Smooth closed result of joining along both full faces. -/
structure Joined where
  space : Space D
  kind : ModelKind
  smooth : Manifold 2 kind space.Y
  closed : IsClosedManifold smooth
  left : IsSmoothEmbedding D.M.smooth smooth space.i
  right : IsSmoothEmbedding D.N.smooth smooth space.j
  seam : openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts smooth) space.seam

def Disks (N : Body.{u} 2) (n : ℕ) : Prop :=
  ∃ d : (Fin n × Disk 2) ≃ₜ N.X,
    (∀ i p, matchesAt (ambient Subtype.val) (charts N.smooth) (fun z : Disk 2 => d (i,z)) p) ∧
    ∀ i p, d (i,p) ∈ boundary N.smooth ↔ ‖p.val‖ = 1

def capType : Prop := ∀ W : Body.{u} 2, CompactSpace W.X →
  ∃ D : Input 1, D.M = W ∧ Full D ∧ (∃ n, Disks D.N n) ∧ Nonempty (Joined D)

def joinType : Prop := ∀ D : Input.{u} 1, Full D → Nonempty (Joined D)

def independenceType : Prop := ∀ D : Input.{u} 1, Full D → (∃ n, Disks D.N n) →
  ∀ (h : D.A.X → D.B.X) (dh : IsDiffeomorphism D.A.smooth D.B.smooth h)
    (P : Joined D) (Q : Joined { D with h := h, diffeo := dh }),
    ∃ f, IsDiffeomorphism P.smooth Q.smooth f

/-- D.M is the complement of the two open disks in the old closed surface P.
The new gluing D records the precise map to the two annulus ends.
Distinct components give ordinary connected sum, while the same presentation
also describes surgery within a component. -/
def AnnulusReplacement (C : Input.{u} 1) (_P : Joined C) (_Q : Joined D) : Prop :=
  Full C ∧ Disks C.N 2 ∧ D.M = C.M ∧ Full D ∧
  ∃ a : (Sphere 2 × unitInterval) ≃ₜ D.N.X,
    (∀ p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts D.N.smooth) a p) ∧
    ∀ p, a p ∈ boundary D.N.smooth ↔ p.2 = 0 ∨ p.2 = 1

def connectedSumValue (C : Input.{u} 1) (P : Joined C) (Q : Joined D) : Prop :=
  AnnulusReplacement D C P Q ∧
  ∃ x y : C.N.X, P.space.j y ∉ connectedComponent (P.space.j x)

def connectedSumType := ∀ (D C : Input.{u} 1), Joined C → Joined D → Prop
end JointTopology.Cap

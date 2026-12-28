import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGerms

namespace JointTopology.SurfaceJets
noncomputable section
open SmoothManifolds JetAtlas RankJets
universe u v
abbrev J := JetCoordinates 2 2 3
abbrev Minor := Fin 2 × Fin 2
abbrev Four := ℝ × ℝ × ℝ × ℝ
abbrev Three := ℝ × ℝ × ℝ

def first (p : J) := forget (k := 1) (by decide) p
def axis (i : Fin 2) : ModelData.Euclidean 2 := Pi.single i 1
def other (i : Fin 2) := 1 - i
def entry (k : Fin 3) (w : Fin (k.val+1) → Fin 2) (i : Fin 2) (p : J) : ℝ :=
  (p.2.2 k).val (axis ∘ w) i

def a (m : Minor) := entry 0 ![m.2] m.1
def b (m : Minor) := entry 0 ![other m.2] m.1
def c (m : Minor) := entry 0 ![m.2] (other m.1)
def d (m : Minor) := entry 0 ![other m.2] (other m.1)
def patch (m : Minor) := {p | a m p ≠ 0}
def det (m : Minor) (p : J) := a m p * d m p - b m p * c m p

/-- Hessian on the level direction (-t,1) twice. -/
def H (x y i : Fin 2) (t : ℝ) (p : J) :=
  entry 1 ![y,y] i p - 2*t*entry 1 ![x,y] i p + t^2*entry 1 ![x,x] i p
def B (x y i : Fin 2) (t : ℝ) (p : J) :=
  entry 1 ![x,y] i p - t*entry 1 ![x,x] i p
def C (x y i : Fin 2) (t : ℝ) (p : J) :=
  entry 2 ![y,y,y] i p - 3*t*entry 2 ![x,y,y] i p +
    3*t^2*entry 2 ![x,x,y] i p - t^3*entry 2 ![x,x,x] i p

/-- Implicit differentiation in coordinates (f_i,y). The acceleration in x
along a level is -H_i/a, contributing the mixed term to the third derivative. -/
def tests (m : Minor) (p : J) : Four :=
  let x := m.2
  let y := other x
  let i := m.1
  let j := other i
  let t := b m p / a m p
  let s := c m p / a m p
  let mixed := (B x y j t p - s * B x y i t p) / a m p
  (det m p / a m p, H x y j t p - s * H x y i t p, mixed,
    C x y j t p - s * C x y i t p - 3 * mixed * H x y i t p)

def triple (l : Bool) (v : Four) : Three :=
  (v.1, v.2.1, if l then v.2.2.1 else v.2.2.2)
def bad (m : Minor) (l : Bool) := {p ∈ patch m | triple l (tests m p) = 0}
def good := {p : J | ∃ m, p ∈ patch m ∧ ∀ l, triple l (tests m p) ≠ 0}

def zeroType : Prop :=
  ∀ p : J, rank (first p) = 0 → CodimAt {q | rank (first q) = 0} p 4

def independentType : Prop :=
  ∀ m, IsOpen (patch m) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (tests m) (patch m) ∧
    ∀ p ∈ patch m, Function.Surjective (fderiv ℝ (tests m) p)
def badType : Prop :=
  ∀ m l, ∀ p ∈ bad m l, CodimAt (bad m l) p 3
def openType : Prop := IsOpen good
def minorType : Prop :=
  (∀ p : J, rank (first p) ≠ 0 → ∃ m, p ∈ patch m) ∧
  ∀ m, ∀ p ∈ patch m, (rank (first p) = 1 ↔ (tests m p).1 = 0) ∧
    (p ∈ good ↔ ∀ l, p ∉ bad m l)

def coverType : Prop :=
  ∀ {α β : ModelKind} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold 2 α M) (T : Manifold 2 β N), IsBoundaryless S → IsBoundaryless T →
    ∃ I : Set (Index S T), I.Countable ∧ ∀ z : Jet S T 3,
      ∃ i ∈ I, ∃ p, HasJetCoordinates i.1.val i.2.val z p

def invariantType : Prop :=
  ∀ {α β : ModelKind} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold 2 α M} {T : Manifold 2 β N}, IsBoundaryless S → IsBoundaryless T →
    ∀ (z : Jet S T 3) (i j : Index S T) (p q : J),
      HasJetCoordinates i.1.val i.2.val z p → HasJetCoordinates j.1.val j.2.val z q →
      (p ∈ good ↔ q ∈ good)
end
end JointTopology.SurfaceJets

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace JointTopology.Bundles.Clutch
open Specs.Geo0702.Core.Principal

abbrev Horizontal (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) :=
  {p : Horizontal n × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}
variable {n : ℕ}
def half (i : Bool) : Set (Sphere n) :=
  {x | if i then 0 ≤ x.val.2 else x.val.2 ≤ 0}
abbrev Rim (n : ℕ) := {x : Sphere n // x.val.2 = 0}
def edge (i : Bool) (x : Rim n) : ↥(half (n := n) i) :=
  ⟨x.val, by cases i <;> simp [half,x.property]⟩

variable {G E F : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
  [TopologicalSpace F]

structure Sections (B : PrincipalBundle G (Sphere n) E) where
  s : ∀ i, C(↥(half (n := n) i), E)
  proj : ∀ i x, B.proj (s i x) = x.val

def Presents (B : PrincipalBundle G (Sphere n) E) (p : E) (g : C(Rim n,G)) (b : Rim n) :=
  ∃ S : Sections B, (∀ i, S.s i (edge i b) = p) ∧
    ∀ x, B.action.act (S.s true (edge true x)) (g x) = S.s false (edge false x)

def Gauge (b : Rim n) (g h : C(Rim n,G)) (framed : Bool) :=
  ∃ a : ∀ i, C(↥(half (n := n) i), G),
    a true (edge true b) = a false (edge false b) ∧
    (framed = true → a true (edge true b) = 1) ∧
    ∀ x, h x = (a true (edge true x))⁻¹ * g x * a false (edge false x)

def constructStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (b : Rim n) (g : C(Rim n,G)), g b = 1 →
    ∃ P : PrincipalObject G (Sphere n), ∃ p : P.total,
      P.bundle.proj p = b.val ∧ Presents P.bundle p g b

def compareStatement : Prop :=
  ∀ {n : ℕ} {G E F : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [TopologicalSpace F] (B : PrincipalBundle G (Sphere n) E)
    (D : PrincipalBundle G (Sphere n) F) (p : E) (q : F) (b : Rim n)
    (g h : C(Rim n,G)), Presents B p g b → Presents D q h b → ∀ framed : Bool,
    (∃ e : PrincipalIso D B, framed = true → e.toHomeomorph q = p) ↔ Gauge b g h framed

def recoverStatement : Prop :=
  ∀ {n : ℕ} {G E : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    (B : PrincipalBundle G (Sphere n) E) (S : Sections B) (b : Rim n) (p : E),
    B.proj p = b.val → ∃ g : C(Rim n,G), g b = 1 ∧ Presents B p g b ∧
      ∀ {F : Type} [TopologicalSpace F] (D : PrincipalBundle G (Sphere n) F) (q : F),
        Presents D q g b → ∃ e : PrincipalIso D B, e.toHomeomorph q = p
end JointTopology.Bundles.Clutch

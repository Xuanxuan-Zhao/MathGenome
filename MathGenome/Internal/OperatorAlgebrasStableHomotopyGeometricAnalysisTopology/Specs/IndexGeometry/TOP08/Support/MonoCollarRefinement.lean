import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoRadialOpening

noncomputable section
open Set Topology P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.MonoCells

section Assembly
variable {X E L : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Fits (emb : X → E) (P U V : Set X) (n : ℕ) : Prop :=
  ∃ f : C(↥(Disk n),X), IsEmbedding f ∧ range (f ∘ interiorInclusion n) = U ∧ range f = V ∧
    ∀ p ∈ P, p ∈ U →
      f ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
      ∃ g : Eucl n → E, ContDiffAt ℝ ⊤ g 0 ∧ Function.Injective (fderiv ℝ g 0) ∧
        ∀ᶠ v in 𝓝 (0 : Eucl n), ∀ h : v ∈ Disk n, g v = emb (f ⟨v,h⟩)

structure Pattern (L X : Type) where
  dim : L → ℕ
  core : L → Set X
  body : L → Set X
  face : L → L → Prop
  rim : L → Prop

namespace Pattern
variable (D : Pattern L X)

def Neighbors (k : ℕ) (a b : {t // D.dim t = k+1}) :=
  ∃ d, D.dim d = k ∧ ¬ D.rim d ∧ D.face d a.val ∧ D.face d b.val

structure Rules (k : ℕ) (B P : Set X) : Prop where
  cover : ∀ x, ∃ a, x ∈ D.core a
  unique : ∀ a b x, x ∈ D.core a → x ∈ D.core b → a = b
  meet : ∀ a b x, x ∈ D.core a → x ∈ D.body b → D.face a b
  nested : ∀ a b, D.face a b → D.body a ⊆ D.body b
  lower : ∀ a b, D.face a b → a = b ∨ D.dim a < D.dim b
  bd : ∀ a x, x ∈ D.core a → (x ∈ B ↔ D.rim a)
  top : ∀ a, D.dim a = k+1 → ¬ D.rim a
  dim : ∀ a, D.dim a ≤ k+1
  pure : ∀ a, ∃ b, D.dim b = k+1 ∧ D.face a b
  two : ∀ d, D.dim d = k → ¬ D.rim d →
    ∃ a b, D.dim a = k+1 ∧ D.dim b = k+1 ∧ a ≠ b ∧
      ∀ c, D.dim c = k+1 → (D.face d c ↔ c = a ∨ c = b)
  dual : ∀ a b, Relation.ReflTransGen (D.Neighbors k) a b
  marks : ∀ x ∈ P, ∃ a, D.dim a = k+1 ∧ x ∈ D.core a

abbrev Level (n : ℕ) := {a // D.dim a = n}
end Pattern
end Assembly
namespace Pattern
section Carve
variable {L X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {P : Set X} {u : X → E}
  (D : Pattern L X) (U : Set X) (R : Set L)

def carve : Pattern (↥Rᶜ) U where
  dim a := D.dim a.val
  core a := Subtype.val ⁻¹' D.core a.val
  body a := Subtype.val ⁻¹' D.body a.val
  rim a := ∃ b ∈ R, D.face a.val b
  face a b := D.face a.val b.val
end Carve

variable {L X : Type} (D : Pattern L X)

structure Retained (k : ℕ) (P : Set X) (S : Set L) : Prop where
  top : ∀ a ∈ S, D.dim a = k+1
  clear : ∀ a ∈ S, Disjoint (D.body a) P
  pure : ∀ a ∉ S, ∃ b ∉ S, D.dim b = k+1 ∧ D.face a b
  dual : ∀ a b, Relation.ReflTransGen ((D.carve univ S).Neighbors k) a b

abbrev ProperFace (c : L) := {a // a ≠ c ∧ D.face a c}
abbrev Facet (k : ℕ) (c : L) := {a // D.dim a = k ∧ D.face a c}

def Across (k : ℕ) (c : L) (a b : D.Facet k c) :=
  ∃ d, D.dim d = k-1 ∧ D.face d c ∧ D.face d a.val ∧ D.face d b.val

structure LinkRules (k : ℕ) (c : L) : Prop where
  pure : ∀ d : D.ProperFace c, ∃ a : D.Facet k c, D.face d.val a.val
  two : ∀ d : D.ProperFace c, D.dim d.val = k-1 →
    ∃ a b : D.Facet k c, a ≠ b ∧ ∀ e : D.Facet k c,
      D.face d.val e.val ↔ e = a ∨ e = b
  dual : ∀ a b, Relation.ReflTransGen (D.Across k c) a b
end Pattern

def refinementStatement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k →
  ∀ (L : Type) [Finite L] (P : Set (↥(Sphere (k+2)))), P.Finite →
  ∀ (D : Pattern L (↥(Sphere (k+2)))), D.Rules k ∅ P →
  (∀ a, Fits Subtype.val P (D.core a) (D.body a) (D.dim a)) →
  ∀ S, D.Retained k P S → ∀ c, c ∉ S → D.dim c = k+1 → D.LinkRules k c →
  ∀ p ∈ P, p ∈ D.core c → ∀ r R : ℝ, 0 < r → r < R → R < 1 →
  Disjoint (Metric.closedBall p R) (P \ {p}) →
  (∀ a ∈ S, Disjoint (Metric.closedBall p R) (D.body a)) →
  ∃ (N : Type) (_ : Finite N) (E : Pattern N (↥(Sphere (k+2)))) (q : N)
    (i : {a // a ≠ c} ↪ N),
    E.Rules k ∅ (P \ {p}) ∧
    (∀ a, Fits Subtype.val (P \ {p}) (E.core a) (E.body a) (E.dim a)) ∧
    E.dim q = k+1 ∧ E.core q = {x | dist x p < r} ∧ E.body q = {x | dist x p ≤ r} ∧
    (∀ a, i a ≠ q) ∧ (∀ a, E.dim (i a) = D.dim a.val) ∧
    (∀ a b, E.face (i a) (i b) ↔ D.face a.val b.val) ∧
    (∀ a b, E.face b (i a) → b ∈ range i) ∧
    (∀ a, a.val ∈ S → E.core (i a) = D.core a.val ∧ E.body (i a) = D.body a.val) ∧
    (∀ a, ∀ x ∈ P \ {p}, x ∈ D.core a.val → x ∈ E.core (i a)) ∧
    E.Retained k (P \ {p}) (insert q (i '' {a | a.val ∈ S}))

end IndexGeometry.TOP08.MonoCells

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FamilyContinuity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Pure

namespace Specs.JointGeometry.GEO13_C05_03

open Set GEO13_OMin GEO13_Definability GEO13_Dimension GEO13_FamilyContinuity
open _root_.JointGeometry.OrderedRing (IsSemialgebraic IsSemialgebraicMap)

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- The cylinder over a base part, in split coordinates. -/
def cylinder {m n : ℕ} (B : Set (Fin m → F)) (P : Set (Fin n → F)) :
    Set (Fin m ⊕ Fin n → F) :=
  {z | z ∘ Sum.inl ∈ B ∧ z ∘ Sum.inr ∈ P}

/-- Compatible local product charts, with the target map and the marked subsets explicit. -/
def HasCompatibleCharts {m n : ℕ} {ι : Type} (X : Set (ι → F))
    (π : X → Fin m → F) {k : ℕ} (Y : Fin k → Set (ι → F))
    (B : Set (Fin m → F))
    (defSet : Set (Fin n → F) → Prop)
    (defChart : {D : Set (Fin m ⊕ Fin n → F)} → (D → ι → F) → Prop) : Prop :=
  letI : TopologicalSpace F := Preorder.topology F
  ∃ (P : Set (Fin n → F)) (marks : Fin k → Set (Fin n → F)),
    defSet P ∧ (∀ i, defSet (marks i) ∧ marks i ⊆ P) ∧
    ∃ h : cylinder B P ≃ₜ {z : X | π z ∈ B},
      defChart (fun z => (h z).val.val) ∧
      (∀ z, π (h z).val = z.val ∘ Sum.inl) ∧
      ∀ i z, z.val ∘ Sum.inr ∈ marks i ↔ (h z).val.val ∈ Y i

/-- Compatible Hardt triviality for a definable family. -/
def familyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} (X : Set (Fin m ⊕ Fin n → F)) (Y : Fin k → Set (Fin m ⊕ Fin n → F)),
      Definable E X → (∀ i, Definable E (Y i) ∧ Y i ⊆ X) →
      ∃ parts, IsDefinablePartition E univ parts ∧
        ∀ B ∈ parts, HasCompatibleCharts (n := n) X (fun z => z.val ∘ Sum.inl) Y B
          (Definable E) (fun {_} f => DefinableMap E f)

/-- Compatible Hardt triviality over a specified definable target of a continuous map. -/
def mapStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} (X : Set (Fin n → F)) (T : Set (Fin m → F))
      (f : X → Fin m → F) (Y : Fin k → Set (Fin n → F)),
      Definable E X → Definable E T → DefinableMap E f → (∀ x, f x ∈ T) →
      (∀ i, Definable E (Y i) ∧ Y i ⊆ X) →
      (letI : TopologicalSpace F := Preorder.topology F; Continuous f) →
      ∃ parts, IsDefinablePartition E T parts ∧
        ∀ B ∈ parts, HasCompatibleCharts (n := n) X f Y B
          (Definable E) (fun {_} g => DefinableMap E g)

/-- Semialgebraicity in split coordinates using the usual concatenation of finite tuples. -/
def SemialgebraicFamily {m n : ℕ} (S : Set (Fin m ⊕ Fin n → F)) : Prop :=
  IsSemialgebraic {x : Fin (m + n) → F | x ∘ finSumFinEquiv ∈ S}

/-- A semialgebraic map with its input in split coordinates. -/
def SemialgebraicChart {m n k : ℕ} {D : Set (Fin m ⊕ Fin n → F)}
    (f : D → Fin k → F) : Prop :=
  IsSemialgebraicMap (fun x : {x : Fin (m + n) → F | x ∘ finSumFinEquiv ∈ D} =>
    f ⟨x.val ∘ finSumFinEquiv, x.property⟩)

/-- Semialgebraic compatible charts for semialgebraic families. -/
def semialgebraicFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {m n k : ℕ} (X : Set (Fin m ⊕ Fin n → F)) (Y : Fin k → Set (Fin m ⊕ Fin n → F)),
      SemialgebraicFamily X → (∀ i, SemialgebraicFamily (Y i) ∧ Y i ⊆ X) →
      ∃ parts : Set (Set (Fin m → F)), parts.Finite ∧
        (∀ B ∈ parts, B.Nonempty ∧ IsSemialgebraic B) ∧
        (∀ b, ∃! B, B ∈ parts ∧ b ∈ B) ∧
        ∀ B ∈ parts, HasCompatibleCharts (n := n) X (fun z => z.val ∘ Sum.inl) Y B
          IsSemialgebraic (fun {_} f => SemialgebraicChart
            (fun z => f z ∘ finSumFinEquiv.symm))

/-- Semialgebraic compatible charts for continuous semialgebraic maps. -/
def semialgebraicMapStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {m n k : ℕ} (X : Set (Fin n → F)) (T : Set (Fin m → F))
    (f : X → Fin m → F) (Y : Fin k → Set (Fin n → F)),
      IsSemialgebraic X → IsSemialgebraic T → IsSemialgebraicMap f → (∀ x, f x ∈ T) →
      (∀ i, IsSemialgebraic (Y i) ∧ Y i ⊆ X) →
      (letI : TopologicalSpace F := Preorder.topology F; Continuous f) →
      ∃ parts : Set (Set (Fin m → F)), parts.Finite ∧
        (∀ B ∈ parts, B.Nonempty ∧ B ⊆ T ∧ IsSemialgebraic B) ∧
        (∀ b ∈ T, ∃! B, B ∈ parts ∧ b ∈ B) ∧
        ∀ B ∈ parts, HasCompatibleCharts (n := n) X f Y B
          IsSemialgebraic (fun {_} g => SemialgebraicChart g)

end Specs.JointGeometry.GEO13_C05_03

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension

namespace Specs.JointGeometry.GEO13_FamilyContinuity

open Set GEO13_OMin GEO13_Definability GEO13_Dimension

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {m n : ℕ}

/-- A finite partition by nonempty definable subsets of the given base. -/
def IsDefinablePartition (E : Expansion.{u,v,w} F) (B : Set (Fin m → F))
    (P : Set (Set (Fin m → F))) : Prop :=
  P.Finite ∧ (∀ C ∈ P, C.Nonempty ∧ C ⊆ B ∧ Definable E C) ∧
    ∀ x ∈ B, ∃! C, C ∈ P ∧ x ∈ C

/-- Over each part, taking the closure of the restricted family and then
taking its fiber agrees with taking the closure of the original fiber.
At parameters in the part, the ambient closure formula is the relative
closure formula by the subspace topology on the part times the fiber space. -/
def fiberClosurePartitionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {B : Set (Fin m → F)} {A : Set (Fin m ⊕ Fin n → F)},
      Definable E B → Definable E A →
      letI : TopologicalSpace F := Preorder.topology F
      ∃ P, IsDefinablePartition E B P ∧
        ∀ C ∈ P, ∀ x ∈ C, closure (fiber A x) = fiber (closure (restrictFamily A C)) x

/-- A definable family of fiberwise continuous maps is continuous on the
total domain over each member of a finite definable partition. -/
def familyContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} {B : Set (Fin m → F)} {D : Set (Fin m ⊕ Fin n → F)}
      {f : D → Fin k → F}, Definable E B → DefinableMap E f →
      letI : TopologicalSpace F := Preorder.topology F
      (∀ b ∈ B, ContinuousOn f {x : D | x.val ∘ Sum.inl = b}) →
      ∃ P, IsDefinablePartition E B P ∧
        ∀ C ∈ P, ContinuousOn f {x : D | x.val ∘ Sum.inl ∈ C}

/-- Two fiberwise continuous definable families admit a common partition.
This includes the forward and inverse output maps of a family of fiber
homeomorphisms, since the parameter coordinate of each total map is the
continuous projection to the base. -/
def simultaneousFamilyContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} {B : Set (Fin m → F)} {D : Set (Fin m ⊕ Fin n → F)}
      {T : Set (Fin m ⊕ Fin k → F)} {f : D → Fin k → F} {g : T → Fin n → F},
      Definable E B → DefinableMap E f → DefinableMap E g →
      letI : TopologicalSpace F := Preorder.topology F
      (∀ b ∈ B, ContinuousOn f {x : D | x.val ∘ Sum.inl = b}) →
      (∀ b ∈ B, ContinuousOn g {y : T | y.val ∘ Sum.inl = b}) →
      ∃ P, IsDefinablePartition E B P ∧ ∀ C ∈ P,
        ContinuousOn f {x : D | x.val ∘ Sum.inl ∈ C} ∧
        ContinuousOn g {y : T | y.val ∘ Sum.inl ∈ C}

end Specs.JointGeometry.GEO13_FamilyContinuity

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Pure

namespace Specs.JointGeometry.GEO13_C05_04

open Set GEO13_OMin
open _root_.JointGeometry.OrderedRing (IsSemialgebraic IsSemialgebraicMap)

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {n k : ℕ}

/-- Euclidean radius measured from the specified center. -/
noncomputable def radius (a x : Fin n → F) : F :=
  euclideanLength (fun j => x j - a j)

def closedBall (a : Fin n → F) (r : F) : Set (Fin n → F) :=
  {x | radius a x ≤ r}

def sphere (a : Fin n → F) (r : F) : Set (Fin n → F) :=
  {x | radius a x = r}

/-- Dilation about the point `a`. -/
def radialScale (a : Fin n → F) (t : F) (x : Fin n → F) : Fin n → F :=
  fun j => a j + t * (x j - a j)

/-- The positive radial segments over the marked section, with separate apex membership. -/
def markedCone (a : Fin n → F) (r : F) (A : Set (Fin n → F)) : Set (Fin n → F) :=
  {x | (x = a ∧ a ∈ A) ∨
    ∃ t ∈ Ioc (0 : F) 1, ∃ y ∈ sphere a r ∩ A, radialScale a t y = x}

/-- A radial trivialization of the marked ball, and compatible equivalences of its positive
sphere sections. The equivalence on each full sphere restricts to every marked section. -/
def HasRadialConicalStructure (a : Fin n → F) (A : Fin k → Set (Fin n → F))
    (defMap : {D : Set (Fin n → F)} → (D → Fin n → F) → Prop) : Prop :=
  letI : TopologicalSpace F := Preorder.topology F
  ∃ r : F, 0 < r ∧
    (∃ h : closedBall a r ≃ₜ closedBall a r,
      defMap (fun x => (h x).val) ∧
      (∀ x, radius a (h x).val = radius a x.val) ∧
      (∀ x, x.val = a → (h x).val = a) ∧
      (∀ i x, x.val ∈ markedCone a r (A i) ↔ (h x).val ∈ A i)) ∧
    ∀ s t : F, 0 < s → s ≤ r → 0 < t → t ≤ r →
      ∃ h : sphere a s ≃ₜ sphere a t,
        defMap (fun x => (h x).val) ∧
        ∀ i x, x.val ∈ A i ↔ (h x).val ∈ A i

def radialConicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n k : ℕ} (a : Fin n → F) (A : Fin k → Set (Fin n → F)),
      (∀ i, Definable E (A i)) →
      HasRadialConicalStructure a A (fun {_} f => DefinableMap E f)

def semialgebraicRadialConicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n k : ℕ} (a : Fin n → F) (A : Fin k → Set (Fin n → F)),
      (∀ i, IsSemialgebraic (A i)) →
      HasRadialConicalStructure a A (fun {_} f => IsSemialgebraicMap f)

end Specs.JointGeometry.GEO13_C05_04

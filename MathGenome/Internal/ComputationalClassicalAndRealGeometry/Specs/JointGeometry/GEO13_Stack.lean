import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Shear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Projections

namespace Specs.JointGeometry.GEO13_Stack

open Set GEO13_OMin GEO13_Cylinders GEO13_Cells GEO13_Dimension Polynomial

universe u v w

local instance {F : Type u} [LinearOrder F] : TopologicalSpace F := Preorder.topology F

/-- Replace finite markings inside a closed set by closed definable pieces and
their relative frontiers, whose differences recover the markings. -/
def closedMarkingsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (A : Set (Fin n → F)), IsClosed A →
      ∀ (marks : Set (Set (Fin n → F))), marks.Finite →
      (∀ S ∈ marks, Definable E S ∧ S ⊆ A) →
      ∃ closedMarks : Set (Set (Fin n → F)), closedMarks.Finite ∧
        (∀ S ∈ closedMarks, Definable E S ∧ IsClosed S ∧ S ⊆ A) ∧
        ∀ S ∈ marks, ∃ pieces : Set (Set (Fin n → F)), pieces.Finite ∧
          S = ⋃₀ pieces ∧ ∀ C ∈ pieces,
            closure C ∈ closedMarks ∧ closure C \ C ∈ closedMarks

/-- Before triangulating the base, choose polynomial coordinates and exact
boundary stacks compatible with the original markings. -/
def compatibleBoundaryStacksStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (A : Set (Fin (n + 1) → F)), Definable E A → IsClosed A →
      (∃ B : F, ∀ z ∈ A, ∀ i, |z i| ≤ B) →
      ∀ (marks : Set (Set (Fin (n + 1) → F))), marks.Finite →
      (∀ S ∈ marks, Definable E S ∧ S ⊆ A) →
      ∃ closedMarks : Set (Set (Fin (n + 1) → F)), closedMarks.Finite ∧
        (∀ S ∈ closedMarks, Definable E S ∧ IsClosed S ∧ S ⊆ A) ∧
      let H := ⋃ S ∈ insert A closedMarks, frontier S
      Definable E H ∧ IsClosed H ∧ H ⊆ A ∧
      intrinsicDimension E H < (↑(n + 1) : WithBot ℕ) ∧
      ∃ (p : Fin n → Polynomial F) (h : (Fin (n + 1) → F) ≃ₜ (Fin (n + 1) → F)),
        (∀ i, (p i).natDegree ≤ n) ∧
        (∀ x t, h (Fin.snoc x t) = Fin.snoc (fun i => x i - (p i).eval t) t) ∧
        (∀ x t, h.symm (Fin.snoc x t) = Fin.snoc (fun i => x i + (p i).eval t) t) ∧
        DefinableMap E (fun x : (Set.univ : Set (Fin (n + 1) → F)) => h x.val) ∧
        IsClosed (h '' H) ∧ (∃ B : F, ∀ z ∈ h '' H, ∀ i, |z i| ≤ B) ∧
        (∀ x, {t : F | Fin.snoc x t ∈ h '' H}.Finite) ∧
        let A' := h '' A
        let base := Fin.init '' A'
        IsClosed A' ∧ (∃ B : F, ∀ z ∈ A', ∀ i, |z i| ≤ B) ∧
        Definable E base ∧ IsClosed base ∧ (∃ B : F, ∀ x ∈ base, ∀ i, |x i| ≤ B) ∧
        base = Fin.init '' frontier A' ∧
        (∀ z ∈ A', ∃ a b : F, Fin.snoc (Fin.init z) a ∈ h '' H ∧
          Fin.snoc (Fin.init z) b ∈ h '' H ∧ a ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ b) ∧
        ∃ (d : CylindricalDecomposition F n) (s : ∀ c : d.1, Stack c.val),
          Compatible d {base} ∧
          (∀ (c : d.1) (x : c.val.carrier) (t : F),
            Fin.snoc x.val t ∈ h '' H ↔ ∃ i : Fin (s c).count, t = (s c).cut i x) ∧
          let lifted : CylindricalDecomposition F (n + 1) :=
            ⟨liftCells d.1 s, .succ d.2 s⟩
          IsDefinableDecomposition E lifted ∧
          Compatible lifted ((fun S => h '' S) '' insert A (closedMarks ∪ marks)) ∧
          ∀ c e : lifted.1, c.val.carrier ⊆ A' →
            (e.val.carrier ∩ closure c.val.carrier).Nonempty → e.val.carrier ⊆ A'

end Specs.JointGeometry.GEO13_Stack

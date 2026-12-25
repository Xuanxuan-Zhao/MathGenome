import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FaceLimits
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PolyhedralStacks

namespace Specs.JointGeometry.GEO13_StackGluing

open Set GEO13_OMin GEO13_Complexes GEO13_PolyhedralStacks

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}

local instance : TopologicalSpace F := Preorder.topology F

def targetClosedCell
    (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F)
    (c : Cell R) : Set (Fin (n + 1) → F) :=
  {p | Fin.init p ∈ closedBase c.face ∧
    g c.face c.lower (Fin.init p) ≤ p (Fin.last n) ∧
    p (Fin.last n) ≤ g c.face c.upper (Fin.init p)}

def targetOpenCell
    (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F)
    (c : Cell R) : Set (Fin (n + 1) → F) :=
  {p | Fin.init p ∈ openBase c.face ∧
    if c.lower = c.upper then p (Fin.last n) = g c.face c.lower (Fin.init p)
    else g c.face c.lower (Fin.init p) < p (Fin.last n) ∧
      p (Fin.last n) < g c.face c.upper (Fin.init p)}

 /-- The closed section extensions supply the target heights. A selection of cells
contains every boundary cell of each of its members. The resulting rational
triangulation respects each selected open cell and commutes with base projection. -/
def stackGluingStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} {K : FiniteSimplicialComplex F n}, K.HasRationalVertices →
    ∀ {R : FaceRanks K} (M : SectionModel R)
      (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F),
      (∀ s i, ContinuousOn (g s i) (closedBase s)) →
      (∀ s i, DefinableMap E (fun x : closedBase s => fun _ : Fin 1 => g s i x)) →
      (∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x)) →
      (∀ {t s : Face K} (h : FaceLE t s) i, EqOn (g s i) (g t (R.restrict h i))
        (closedBase t)) →
      ∀ C : Set (Cell R),
        (∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C) →
        ∃ L : FiniteSimplicialComplex F (n + 1), L.HasRationalVertices ∧
          ∃ S ⊆ L.faces,
          ∃ h : CoordinateHomeomorph (openFaceUnion S) (⋃ c ∈ C, targetClosedCell g c),
            openFaceUnion S = ⋃ c ∈ C, closedCell M c ∧
            DefinableMap E (fun p : openFaceUnion S => (h p).val) ∧
            (∀ p : openFaceUnion S, Fin.init (h p).val = Fin.init p.val) ∧
            ∀ c ∈ C, ∃ T ⊆ S, openFaceUnion T = openCell M c ∧
              (fun p : openFaceUnion S => (h p).val) ''
                (Subtype.val ⁻¹' openFaceUnion T) = targetOpenCell g c

end Specs.JointGeometry.GEO13_StackGluing

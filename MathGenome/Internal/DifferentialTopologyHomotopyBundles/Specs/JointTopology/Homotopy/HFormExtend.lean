import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11

open CategoryTheory
namespace JointTopology.Homotopy.HFormExtend
open PL

/-- A simplex of the boundary is a monotone map missing some vertex. -/
def Misses {m n : SimplexCategory} (f : m ⟶ n) (i : Vert n) : Prop :=
  ∀ x, f.toOrderHom x ≠ i

def Boundary {m n : SimplexCategory} (f : m ⟶ n) : Prop :=
  ∃ i, Misses f i

theorem precomp {l m n : SimplexCategory} (g : l ⟶ m) {f : m ⟶ n}
    (h : Boundary f) : Boundary (g ≫ f) :=
  h.elim fun i hi => ⟨i, fun x => hi (g.toOrderHom x)⟩

/-- Degreewise extension for compatible values on all boundary simplices,
including degenerate ones. The empty boundary is allowed. -/
def extensionSpec : Prop :=
  ∀ (S : SimplexSystem) (n : SimplexCategory) (d : ℕ)
    (a : ∀ m : SimplexCategory, ∀ f : m ⟶ n, Boundary f → (S.form m).A),
    (∀ m f h, a m f h ∈ (S.form m).A.grade d) →
    (∀ {l m : SimplexCategory} (g : l ⟶ m) (f : m ⟶ n) (h : Boundary f),
      (S.pull g).toAlgHom (a m f h) = a l (g ≫ f) (precomp g h)) →
    ∃ b ∈ (S.form n).A.grade d, ∀ m (f : m ⟶ n) (h : Boundary f),
      (S.pull f).toAlgHom b = a m f h

end JointTopology.Homotopy.HFormExtend

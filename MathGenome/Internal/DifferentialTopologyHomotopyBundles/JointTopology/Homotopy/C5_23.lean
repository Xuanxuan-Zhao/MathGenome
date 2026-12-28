import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_23
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_20

noncomputable section
open CategoryTheory Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial

/-- Degreewise coend with left translation on the coset coordinate. -/
abbrev L := Spec.L.{u}
/-- Fixed simplices, presented as equivariant maps out of the test orbit. -/
abbrev Phi := Spec.Phi.{u}
/-- Orbit Yoneda embedding followed by the constant simplicial set functor. -/
abbrev representable := Spec.representable.{u}

variable {G : Type u} [Group G] (F : Diagram G)
  {A B : Orbit G} {n m : SimplexCategoryᵒᵖ}

/-- The image of one summand in the coend. -/
def pair (A : Orbit G) (x : Coset A.subgroup) (v : (F.obj (op A)).obj n) :
    ((L G).obj F).V.obj n := Quot.mk (Spec.Glue F n) ⟨A,x,v⟩

theorem pair_relation (a : A ⟶ B) (x : Coset A.subgroup) (v : (F.obj (op B)).obj n) :
    pair F B (a.val x) v = pair F A x ((F.map a.op).app n v) :=
  Quot.sound (Spec.Glue.arrow a x v)

@[simp] theorem map_pair (t : n ⟶ m) (x : Coset A.subgroup) (v : (F.obj (op A)).obj n) :
    ((L G).obj F).V.map t (pair F A x v) = pair F A x ((F.obj (op A)).map t v) := rfl

@[simp] theorem action_pair (g : G) (x : Coset A.subgroup) (v : (F.obj (op A)).obj n) :
    (((L G).obj F).ρ g).asHom.app n (pair F A x v) = pair F A (g • x) v := rfl

@[simp] theorem L_map_pair {D : Diagram G} (η : F ⟶ D)
    (x : Coset A.subgroup) (v : (F.obj (op A)).obj n) :
    ((L G).map η).hom.app n (pair F A x v) = pair D A x ((η.app (op A)).app n v) := rfl

end JointTopology.Homotopy.Equivariant.Simplicial

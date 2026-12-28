import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

open CategoryTheory
open scoped Simplicial

namespace JointTopology.Homotopy.Bar
universe u

/-- Pullback along an ordinal map. In particular δ skips a position
and σ reads one position twice. Labels are treated as a discrete set. -/
def strings (G : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → G
  map f := TypeCat.ofHom fun x i => x (f.unop i)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (G : Type u) [Group G]

def translate (g : G) : strings G ⟶ strings G where
  app _ := TypeCat.ofHom fun x i => x i * g
  naturality _ _ _ := rfl

/-- A single multiplier for the entire tuple. -/
def orbit (n : SimplexCategoryᵒᵖ) : Setoid ((strings G).obj n) where
  r x y := ∃ g : G, ∀ i, x i * g = y i
  iseqv := by
    constructor
    · exact fun x => ⟨1, fun i => mul_one _⟩
    · rintro x y ⟨g,h⟩
      exact ⟨g⁻¹, fun i => by rw [← h i, mul_inv_cancel_right]⟩
    · rintro x y z ⟨g,h⟩ ⟨k,l⟩
      exact ⟨g * k, fun i => by rw [← mul_assoc, h i, l i]⟩

def orbits : SSet.{u} where
  obj n := Quotient (orbit G n)
  map {n m} f := TypeCat.ofHom (Quotient.map ((strings G).map f) (by
    rintro x y ⟨g,h⟩
    exact ⟨g, fun i => h (f.unop i)⟩))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)

def projection : strings G ⟶ orbits G where
  app n := TypeCat.ofHom (Quotient.mk (orbit G n))
  naturality _ _ _ := rfl

noncomputable section

abbrev EG : TopCat.{u} := SSet.toTop.obj (strings G)
abbrev BG : TopCat.{u} := SSet.toTop.obj (orbits G)

def barMap : EG G ⟶ BG G := SSet.toTop.map (projection G)

def action : JointTopology.Bundles.Expected.RightActionValue G (EG G) where
  act x g := SSet.toTop.map (translate G g) x
  act_one x := by
    have e : translate G 1 = 𝟙 _ := by
      ext n y
      funext i
      exact mul_one (y i)
    rw [e, SSet.toTop.map_id]
    rfl
  act_mul x g h := by
    have e : translate G (g * h) = translate G g ≫ translate G h := by
      ext n y
      funext i
      exact (mul_assoc (y i) g h).symm
    rw [e, SSet.toTop.map_comp]
    rfl

def identityVertex : EG G :=
  SSet.toTop.map (SSet.const (X := Δ[0]) (Y := strings G)
    (fun _ => (1 : G))) (default : SSet.toTop.obj (Δ[0] : SSet.{u}))

def vertex : BG G := barMap G (identityVertex G)

abbrev Cover := @JointTopology.Bundles.Expected.PrincipalCoverValue.{u}

end
end JointTopology.Homotopy.Bar

noncomputable section
namespace JointTopology.Homotopy.Bar.Expected
universe u
abbrev stringsType := type_of% @strings.{u}
abbrev stringsValue : stringsType.{u} := @strings.{u}
abbrev translateType := type_of% @translate.{u}
abbrev translateValue : translateType.{u} := @translate.{u}
abbrev orbitType := type_of% @orbit.{u}
abbrev orbitValue : orbitType.{u} := @orbit.{u}
abbrev orbitsType := type_of% @orbits.{u}
abbrev orbitsValue : orbitsType.{u} := @orbits.{u}
abbrev projectionType := type_of% @projection.{u}
abbrev projectionValue : projectionType.{u} := @projection.{u}
abbrev EGType := type_of% @EG.{u}
abbrev EGValue : EGType.{u} := @EG.{u}
abbrev BGType := type_of% @BG.{u}
abbrev BGValue : BGType.{u} := @BG.{u}
abbrev barMapType := type_of% @barMap.{u}
abbrev barMapValue : barMapType.{u} := @barMap.{u}
abbrev actionType := type_of% @action.{u}
abbrev actionValue : actionType.{u} := @action.{u}
abbrev identityVertexType := type_of% @identityVertex.{u}
abbrev identityVertexValue : identityVertexType.{u} := @identityVertex.{u}
abbrev vertexType := type_of% @vertex.{u}
abbrev vertexValue : vertexType.{u} := @vertex.{u}
abbrev CoverType := type_of% @Cover.{u}
abbrev CoverValue : CoverType.{u} := @Cover.{u}
end JointTopology.Homotopy.Bar.Expected
end

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day
variable {C L T : SSet.{v}} {x y z : Vertex C} (j : Vertex (mappingSpace x y))


abbrev fixed (T : SSet.{v}) := SSet.const (X := T) ((forgetEndpoints x y).app _ j)

variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}

abbrev allowed (a : T ⟶ Mapping Δ[1] Monoidal.Ambient.{v}) (F G : SymmetricMonoidal.{v}) : Prop :=
  ∀ t : Vertex T, ∃ (b : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    (forgetEndpoints _ _).app _ b = a.app _ t ∧ component (F := F) (G := G) b f ∧
      Relations.Preserves.{v,u} f

abbrev arities := nerve PointedArity.{v+1}

def diagram {k : ℕ} (t : T ⟶ Mapping Δ[k] Monoidal.Ambient.{v}) :
    arities ⊗ (Δ[k] ⊗ T) ⟶ Categories.{v} := uncurry (uncurry t)

abbrev restrictFace (s : arities ⊗ (Δ[2] ⊗ T) ⟶ Categories.{v}) (i : Fin 3) :=
  (arities ◁ (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ T)) ≫ s

/-- The two known sides are 01 and 02. The new side 12 is required to
preserve colimits only when the parameter simplex has no boundary vertices. -/
def DiagramExtension (j : Vertex (strong F G)) (E : SymmetricMonoidal.{v}) : Prop :=
  ∀ (n : ℕ) (a : arities ⊗ (Δ[2] ⊗ (∂Δ[n] : SSet)) ⟶ Categories.{v})
    (b : Δ[n] ⟶ strong F E),
    restrictFace a 2 = diagram (fixed j _) →
    restrictFace a 1 = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ diagram (b ≫ forgetEndpoints _ _) →
    allowed.{u,v} (curry (curry (restrictFace a 0))) G E →
    ∃ s : arities ⊗ (Δ[2] ⊗ Δ[n]) ⟶ Categories.{v},
      (arities ◁ (Δ[2] ◁ ∂Δ[n].ι)) ≫ s = a ∧
      restrictFace s 2 = diagram (fixed j _) ∧
      restrictFace s 1 = diagram (b ≫ forgetEndpoints _ _) ∧
      (n = 0 → allowed.{u,v} (curry (curry (restrictFace s 0))) G E)

namespace Expected

def coherentExtension : Prop :=
  ∀ (X : SSet.{u+1}) [X.Quasicategory], Small.{u} X.N →
  ∀ (F : SymmetricMonoidal.{max (u+1) v})
    (e : SSet.uliftFunctor.{v,u+1}.obj X ⟶ value F.val 1), CategoricalEquivalence e →
  ∀ (y : X ⟶ Yoneda.presheaves X), Yoneda.represents y → Yoneda.fullyFaithful y →
    Yoneda.dense.{u,u+1} y →
  ∀ (G : SymmetricMonoidal.{max (u+1) v})
    (q : SSet.uliftFunctor.{v,u+1}.obj (Yoneda.presheaves X) ⟶ value G.val 1)
    (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    CategoricalEquivalence q → component (F := F) (G := G) j f →
    NaturallyEquivalent (e ≫ f) (SSet.uliftFunctor.{v,u+1}.map y ≫ q) →
    HasSmallColimits.{max (u+1) v,u} (value G.val 1) → Compatible.{u,_} G →
    Yoneda.free.{u,_} f →
    (∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], HasSmallColimits.{_,u} D →
      ∀ n, CategoricalEquivalence (Operations.restriction.{u,_} f D n)) →
    ∀ E : SymmetricMonoidal.{max (u+1) v}, Presentable.{_,u} (value E.val 1) →
      Compatible.{u,_} E → DiagramExtension.{u,_} j E

end Expected
end GeoVolumeTwo.MotDay.Restriction

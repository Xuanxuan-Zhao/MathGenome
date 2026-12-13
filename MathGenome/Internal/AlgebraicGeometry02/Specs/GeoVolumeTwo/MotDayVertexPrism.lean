import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.PrismData
open Mot Mot.Day
variable {C : SSet.{v}} {x y : Vertex C} (j : Vertex (mappingSpace x y))

abbrev fixed (T : SSet.{v}) := SSet.const (X := T) ((forgetEndpoints x y).app _ j)

variable {T : SSet.{v+1}}

abbrev allowed (a : T ⟶ Mapping Δ[1] Monoidal.Ambient.{v}) (F G : SymmetricMonoidal.{v}) : Prop :=
  ∀ t : Vertex T, ∃ (b : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    (forgetEndpoints _ _).app _ b = a.app _ t ∧ component (F := F) (G := G) b f ∧
      Relations.Preserves.{v,u} f

abbrev arities := nerve PointedArity.{v+1}

/-- Uncurry a family of simplices in the category of pointed-arity diagrams. -/
def diagram {k : ℕ} (t : T ⟶ Mapping Δ[k] Monoidal.Ambient.{v}) :
    arities ⊗ (Δ[k] ⊗ T) ⟶ Categories.{v} := uncurry (uncurry t)

/-- Restrict the time simplex, keeping both the arity and the parameter. -/
abbrev restrictFace (s : arities ⊗ (Δ[2] ⊗ T) ⟶ Categories.{v}) (i : Fin 3) :=
  (arities ◁ (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ T)) ≫ s

end GeoVolumeTwo.MotDay.Restriction.PrismData
open GeoVolumeTwo.MotDay.Restriction.PrismData
namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day Opposite SSet
variable {n : ℕ} {E F G : SymmetricMonoidal.{v}}

abbrev whole (n : ℕ) := arities.{v} ⊗ (Δ[2] ⊗ Δ[n])
abbrev sides (n : ℕ) := arities.{v} ⊗ (Δ[1] ⊗ Δ[n])
def left (j : Vertex (strong F G)) (n : ℕ) := diagram (fixed j (Δ[n] : SSet))
def right (b : Δ[n] ⟶ strong F E) := diagram (b ≫ forgetEndpoints _ _)

def one : Vertex arities.{v} := nerveEquiv.symm ⟨1⟩

/-- Evaluate a side at arity one and at a parameter vertex. -/
def probe (t : Vertex (Δ[n] : SSet.{v+1})) : Δ[1] ⟶ sides.{v} n :=
  lift (SSet.const one) (lift (𝟙 _) (SSet.const t))

end GeoVolumeTwo.MotDay.Restriction.Initial
namespace GeoVolumeTwo.MotDay.Restriction.Expected
open Mot Mot.Day

/-- Extend a strong map across the Yoneda map at a single parameter vertex.
The two given edges are fixed strictly, and the remaining edge must preserve
small colimits when evaluated at arity one. -/
def vertexPrism : Prop :=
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
      Compatible.{u,_} E → ∀ x : Vertex (strong F E),
        ∃ s : Initial.whole.{max (u+1) v} 0 ⟶ Categories.{max (u+1) v},
          restrictFace s 2 = Initial.left j 0 ∧
          restrictFace s 1 = Initial.right (SSet.const (X := Δ[0]) x) ∧
          ∀ t : Vertex (Δ[0] : SSet.{max (u+1) v + 1}),
            ∃ g : value G.val 1 ⟶ value E.val 1,
              Monoidal.Realizes (SSet.yonedaEquiv (Initial.probe t ≫ restrictFace s 0)) g ∧
              Relations.Preserves.{max (u+1) v,u} g
end GeoVolumeTwo.MotDay.Restriction.Expected

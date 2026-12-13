import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.DiagramHorns
open MotYonedaFree MotYonedaFree.Transport

abbrev J := nerve PointedArity.{u+2}
abbrev D := Categories.{u+1}
abbrev SM := SymmetricMonoidal.{u+1}
abbrev H := Mapping J.{u} D.{u}
abbrev strong (F G : SM.{u}) := mappingSpace (Named F.val) (Named G.val)
abbrev Marking := J.{u} _⦋1⦌ → D.{u} _⦋1⦌ → Prop

variable {B F G : SM.{u}}
def prism (i : Vertex (strong B F)) : J ⊗ Δ[1] ⟶ D :=
  uncurry (unname i.val.2)

def family {T : SSet.{u+2}} (g : T ⟶ strong B G) : J ⊗ (Δ[1] ⊗ T) ⟶ D :=
  uncurry (uncurry (g ≫ forgetEndpoints _ _))

abbrev unitEdge : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.{u+2}.symm (𝟙 ⦋1⦌)

/-- Control the full 01 and 2 subfaces, and the crossing edges. -/
def Compatible (i : Vertex (strong B F)) (G : SM.{u}) (R : Marking.{u})
    {T : SSet.{u+2}} (s : T ⟶ J) (r : T ⟶ Δ[2]) (h : T ⟶ D) : Prop :=
  (∀ (m : SimplexCategoryᵒᵖ) (z : T.obj m) (a : Δ[1].obj m),
    r.app m z = (stdSimplex.δ 2).app m a →
    h.app m z = (prism i).app m (s.app m z, a)) ∧
  (∀ (m : SimplexCategoryᵒᵖ) (z : T.obj m),
    r.app m z = (SSet.const (X := T) (stdSimplex.const 2 2 _)).app m z →
    h.app m z = G.val.app m (s.app m z)) ∧
  ∀ z : T _⦋1⦌, r.app _ z = (stdSimplex.δ 0).app _ unitEdge →
    R (s.app _ z) (h.app _ z)

structure Local (i : Vertex (strong B F)) (G : SM.{u})
    (L : Vertex (strong F G) → Prop) (R : Marking.{u}) : Prop where
  detect : ∀ v : Vertex (strong F G), L v ↔
    ∀ α : J _⦋1⦌, R α ((prism v).app _ (α, unitEdge))
  triangle : ∀ (n : ℕ) (g : Δ[n] ⟶ strong B G) (α : J _⦋1⦌) (τ : Δ[n] _⦋1⦌),
    ∃ d : D _⦋2⦌,
      D.δ 2 d = (prism i).app _ (J.σ 0 (J.δ 1 α), unitEdge) ∧
      D.δ 1 d = (family g).app _ (α, unitEdge, τ) ∧ R α (D.δ 0 d)
  outer : ∀ (k : ℕ) (_ : 3 ≤ k) (σ : Δ[k] ⟶ J) (r : Δ[k] ⟶ Δ[2]),
    (yonedaEquiv r) 0 = 0 →
    (yonedaEquiv r) ⟨1, by omega⟩ = 1 →
    (yonedaEquiv r) (Fin.last k) = 2 →
    (∃ x : Vertex J, σ.app _ (stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin (k+1)),
        fun _ _ h => h⟩ : ⦋1⦌ ⟶ ⦋k⦌)) = J.σ 0 x) →
    ∀ h : (Λ[k,0] : SSet) ⟶ D,
      Compatible i G R (Λ[k,0].ι ≫ σ) (Λ[k,0].ι ≫ r) h →
      ∃ w : Δ[k] ⟶ D, Λ[k,0].ι ≫ w = h

def BoundaryTriangles (i : Vertex (strong B F)) (G : SM.{u})
    (L : Vertex (strong F G) → Prop) : Prop :=
  let X := fullPart (strong F G) L
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ (X : SSet))
    (t : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] H) (b : Δ[n] ⟶ strong B G),
    t ≫ edgeRestriction H 2 = SSet.const i.val.2 →
    t ≫ edgeRestriction H 0 = a ≫ X.ι ≫ forgetEndpoints _ _ →
    t ≫ edgeRestriction H 1 = ∂Δ[n].ι ≫ b ≫ forgetEndpoints _ _ →
    ∃ (d : Δ[n] ⟶ (X : SSet)) (w : Δ[n] ⟶ Mapping Δ[2] H),
      ∂Δ[n].ι ≫ d = a ∧ ∂Δ[n].ι ≫ w = t ∧
      w ≫ edgeRestriction H 2 = SSet.const i.val.2 ∧
      w ≫ edgeRestriction H 0 = d ≫ X.ι ≫ forgetEndpoints _ _ ∧
      w ≫ edgeRestriction H 1 = b ≫ forgetEndpoints _ _

def Expected.extension : Prop :=
  Quasicategory D.{u} → ∀ {B F G : SM.{u}} (i : Vertex (strong B F))
    (L : Vertex (strong F G) → Prop) (R : Marking.{u}),
    Local i G L R → BoundaryTriangles i G L

end GeoVolumeTwo.Mot.DiagramHorns

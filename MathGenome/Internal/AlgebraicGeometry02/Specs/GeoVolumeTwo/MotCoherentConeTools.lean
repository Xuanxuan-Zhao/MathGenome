import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotGerms
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCoherentDetection
open Mot MotSite MotGerms Mot.Motivic SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Components
open Mot.MappingCore
variable {C J : SSet.{u+1}}

lemma evalName (F : J ⟶ C) (j : Vertex J) : (evaluate C j).app _ (Named F) = F.app _ j := by
  have h : name F ≫ evaluate C j = SSet.const j ≫ F := by
    have e := uncurry_natural_left (name F) (𝟙 (Mapping J C))
    rw [Category.comp_id] at e
    change CartesianMonoidalCategory.lift (SSet.const j) (𝟙 (𝟙_ SSet)) ≫ uncurry (name F) = _
    rw [name,uncurry_curry]
    rfl
  simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

variable {F G : J ⟶ Spaces.{u}}
def atStage (e : Edge (Named F) (Named G)) (j : Vertex J) :
    Edge (F.app _ j) (G.app _ j) :=
  ⟨(e.map (evaluate _ j)).edge, (e.map (evaluate _ j)).src_eq.trans (evalName _ _),
    (e.map (evaluate _ j)).tgt_eq.trans (evalName _ _)⟩

abbrev π (x : Vertex Spaces.{u}) := SSet.π₀ (Filtered.Obj x)
abbrev push {x y : Vertex Spaces.{u}} (e : Edge x y) : π x → π y := mapπ₀ (Filtered.action e)

variable {I : Type (u+1)} [Category.{u} I]
def node (i : I) : Vertex (nerve I).op := opObjEquiv.symm (nerveEquiv.symm i)

def revEdge {i j : I} (f : j ⟶ i) : Edge (node i) (node j) :=
  Edge.mk (opObjEquiv.symm (nerve.edgeMk f).edge) (by
    rw [op_δ,Equiv.apply_symm_apply,show (1 : Fin 2).rev = 0 by decide,(nerve.edgeMk f).tgt_eq]; rfl)
    (by rw [op_δ,Equiv.apply_symm_apply,show (0 : Fin 2).rev = 1 by decide,(nerve.edgeMk f).src_eq]; rfl)

variable {k : Type u} [Field k] {X : Site k} (x : (obj X).left)
abbrev index := (nerve (Neighborhood x)).op
abbrev forget := SSet.opFunctor.map (nerveMap (forgetN x))
abbrev restrict : P k ⟶ Mapping (index x) Spaces.{u} := (pre (forget x)).app _

def sections (U : (B k).op ⟶ Spaces.{u}) (X : Site k) := π (U.app _ (node X))

def res (U : (B k).op ⟶ Spaces.{u}) {Y X : Site k} (f : Y ⟶ X) :
    sections U X → sections U Y := push ((revEdge f).map U)

variable (M : Model k)
abbrev Family (k : Type u) [Field k] := ∀ (Y : Site k) (y : (obj Y).left),
  Mapping (index y) Spaces.{u} ⟶ Spaces.{u}

variable (D : Family k)

structure TestArrow where
  source : (B k).op ⟶ Spaces.{u}
  target : (B k).op ⟶ Spaces.{u}
  edge : Edge (Named source) (Named target)
  left : Mot.Relations.Local (maps M.empty ∪ maps M.squares) (Named source)
  right : Mot.Relations.Local (maps M.empty ∪ maps M.squares) (Named target)
  germ : ∀ X x, Mot.Relations.Inverts {edge.edge} (restrict x ≫ D X x)

namespace TestArrow
variable {M D} (E : TestArrow M D)

def image (X : Site k) : sections E.source X → sections E.target X :=
  push (atStage E.edge (node X))

end TestArrow

def Colimits (D : Family k) : Prop := ∀ X x, Filtered.ColimitFunctor _ _ (D X x)

def ComponentSurj : Prop :=
  ∀ (E : TestArrow M D) (X : Site k), Function.Surjective (E.image X)

end Components

open Components
namespace Expected

def neighborhood : Prop :=
  ∀ {k : Type u} [Field k] {X : Site k} (x : (obj X).left)
    {U V : (B k).op ⟶ Spaces.{u}}
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u})
    (hq : Filtered.ColimitFunctor _ _ Q) (e : Edge (Named U) (Named V))
    (he : Mot.Relations.Inverts {e.edge} (restrict x ≫ Q)),
    (∀ b : π (V.app _ (node X)), ∃ A : Neighborhood x, ∃ a,
      push (atStage e (node A.base)) a = push ((revEdge A.p).map V) b) ∧
    (∀ a b : π (U.app _ (node X)), push (atStage e (node X)) a = push (atStage e (node X)) b →
      ∃ A : Neighborhood x, push ((revEdge A.p).map U) a = push ((revEdge A.p).map U) b)

def localLimit : Prop :=
  ∀ {J C : SSet.{u+1}} {f : J ⟶ C} [C.Quasicategory]
    (S : Set (Mot.Relations.Arrow C)) (c : Vertex (Mot.cones f)) (hc : Mot.IsLimit f c)
    (h : ∀ j : Vertex J, Mot.Relations.Local S (f.app _ j)),
    Mot.Relations.Local S c.val.1

def germFiniteLimit : Prop :=
  ∀ {k : Type u} [Field k] {X : Site k} {K : SSet.{u+1}}
    (x : (obj X).left) (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u})
    (hq : Filtered.ColimitFunctor _ _ Q) (f : K ⟶ P k)
    (h : Filtered.Below Cardinal.aleph0.{u} K)
    (c : Vertex (Mot.cones f)) (hc : IsLimit f c),
    ∃ d, Mot.Diagram.imageCone (restrict x ≫ Q) f c d ∧ IsLimit (f ≫ restrict x ≫ Q) d

end Expected
end GeoVolumeTwo.MotCoherentDetection

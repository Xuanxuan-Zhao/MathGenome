import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddUpperBound
noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.Bar
open CategoryTheory KTheoryFoundations.TopologyModelSpec
open KTheoryFoundations.GroupCompletionHomologySpec LinearizeSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {U V W : Pointed.{0}} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]


def action (f : U ⟶ V) (φ : A →+ B) : SumAt A U.point →+ SumAt B V.point :=
  Finsupp.liftAddHom fun i => (symbol B V.point (f.toFun i.val)).comp φ

lemma on_symbol (f : U ⟶ V) (φ : A →+ B) (u : U) (a : A) :
    action f φ (symbol A U.point u a) = symbol B V.point (f.toFun u) (φ a) := by
  classical
  by_cases h : u = U.point
  · subst u; simp [symbol,f.map_point]
  · rw [symbol,dite_eq_right h]
    change (Finsupp.liftAddHom _) (Finsupp.single _ a) = _
    rw [Finsupp.liftAddHom_apply_single]
    rfl

lemma ext_symbols {f g : SumAt A U.point →+ B}
    (h : ∀ u a, f (symbol A U.point u a) = g (symbol A U.point u a)) : f = g := by
  apply Finsupp.addHom_ext
  intro i a
  simpa [symbol,i.property] using h i.val a

abbrev pts (m : SimplexCategoryᵒᵖ) := (circle.obj m).obj
abbrev opMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) : pts m ⟶ pts n := (circle.map f).hom

abbrev Simp := SimplicialObject (ModuleCat.{0} ℤ)
/-- Reduced simplicial bar of D. Labels at cuts are added under restriction. -/
def rows (D : Simp) : BisimplicialSet.{0} where
  obj i := SumAt (D.obj i.2) (pts i.1).point
  map f := ↾(action (opMap f.1) (D.map f.2).hom.toAddMonoidHom)
  map_id i := by
    have h : action (opMap (𝟙 i.1)) (D.map (𝟙 i.2)).hom.toAddMonoidHom =
        AddMonoidHom.id (SumAt (D.obj i.2) (pts i.1).point) := by
      apply ext_symbols
      intro u a
      rw [on_symbol,D.map_id,opMap,circle.map_id]
      rfl
    apply ConcreteCategory.hom_ext
    intro z
    exact DFunLike.congr_fun h z
  map_comp {i j k} f g := by
    have h : action (opMap (f.1 ≫ g.1)) (D.map (f.2 ≫ g.2)).hom.toAddMonoidHom =
        (action (opMap g.1) (D.map g.2).hom.toAddMonoidHom).comp
          (action (opMap f.1) (D.map f.2).hom.toAddMonoidHom) := by
      apply ext_symbols
      intro u a
      rw [AddMonoidHom.comp_apply,on_symbol,on_symbol,on_symbol,D.map_comp,opMap,circle.map_comp]
      rfl
    apply ConcreteCategory.hom_ext
    intro z
    exact DFunLike.congr_fun h z


open Opposite
open scoped Simplicial Classical

def cutEquiv (n : SimplexCategory) :
    CircleEdge n ≃ {x : pts (op n) // x ≠ (pts (op n)).point} where
  toFun x := ⟨some x, by exact Option.some_ne_none x⟩
  invFun x := (show Option (CircleEdge n) from x.val).get
    (by exact Option.isSome_iff_ne_none.mpr x.property)
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Option.some_get _

open EMRepresentSpec (K)

abbrev underlying (D : Simp) : SSet.{0} := D ⋙ forget (ModuleCat ℤ)

structure Model (A : Type) [AddCommGroup A] (n : ℕ) where
  D : Simp
  sub : Subsingleton (D.obj (op ⦋0⦌))
  h : SSet.toTop.obj (underlying D) ≃ₜ K A n
  e : SSet.toTop.obj (bisimplicialDiagonal.obj (rows D)) ≃ₜ K A (n+1)
  zero : ∀ (m : SimplexCategoryᵒᵖ) t,
    h (atSimplex (underlying D) m (0 : D.obj m) t) = (K A n).point
  add : ∀ (m : SimplexCategoryᵒᵖ) (v w : D.obj m) t,
    h (atSimplex (underlying D) m (v+w : D.obj m) t) =
      (show SumAt A (S n).point from h (atSimplex (underlying D) m v t)) +
      (show SumAt A (S n).point from h (atSimplex (underlying D) m w t))

namespace Expected
def bar_model : Prop := ∀ (A : Type) [AddCommGroup A] (n : ℕ), 0 < n → Nonempty (Model A n)

def edges (D : Simp) (n m : SimplexCategory) :
    (rows D).obj (op n,op m) ≃ (CircleEdge n → D.obj (op m)) :=
  by
    have : Finite (pts (op n)) := (circle.obj (op n)).property
    exact Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr (cutEquiv n).symm (Equiv.refl _))

def edgesType := type_of% edges

def edge_vertical : Prop := ∀ (D : Simp) (n m l : SimplexCategory) (g : m ⟶ l)
    (x : (rows D).obj (op n,op l)) (a : CircleEdge n),
    edges D n m ((rows D).map (𝟙 (op n), g.op) x) a =
      D.map g.op (edges D n l x a)

local instance (n : SimplexCategory) : Fintype (CircleEdge n) := Fintype.ofFinite _

def horizontal : Prop := ∀ (D : Simp) {n m : SimplexCategory} (l : SimplexCategory)
    (f : m ⟶ n) (x : (rows D).obj (op n,op l)) (b : CircleEdge m),
    edges D m l ((rows D).map (f.op, 𝟙 (op l)) x) b =
      ∑ a : CircleEdge n, if (opMap f.op).toFun (some a) = some b
        then edges D n l x a else 0
end Expected
end IndexGeometry.TOP05.UniversalOddUpperBound.Bar

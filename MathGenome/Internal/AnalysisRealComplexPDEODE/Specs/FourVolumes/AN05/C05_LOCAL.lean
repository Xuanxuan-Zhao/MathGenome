import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ManifoldForms

open CategoryTheory TopologicalSpace Opposite
open FourVolumes.AN05.ManifoldForms
universe u
namespace FourVolumes.AN05.LocalDolbeault.Expected

/-- A closed germ represented on U has a primitive on a smaller neighbourhood. -/
def exactLocal : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} {p : ℕ} (C : Dolbeault A p)
    (q : ℕ) (U : Opens X) (x : U) (s : (C.smooth (q+1)).sheaf.obj.obj (op U)),
    (C.D (q+1)).hom.app (op U) s = 0 →
    ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ⟶ U)
      (b : (C.smooth q).sheaf.obj.obj (op V)),
      (C.D q).hom.app (op V) b = (C.smooth (q+1)).sheaf.obj.map i.op s

/-- The degree-zero kernel on every open set. -/
def kernel : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} {p : ℕ} (C : Dolbeault A p)
    (U : Opens X) (s : (C.smooth 0).sheaf.obj.obj (op U)),
    (C.D 0).hom.app (op U) s = 0 ↔
      ∃ t : C.omega.sheaf.obj.obj (op U), C.inc.hom.app (op U) t = s
end FourVolumes.AN05.LocalDolbeault.Expected

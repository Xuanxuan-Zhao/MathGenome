import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar

/-! The integral homology comparison for the homotopy fiber of the bar on a
coherent left action. The reduced Segal model retains the coherent associative
structure used by the fiber argument. -/

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Simplicial unitInterval

universe u

namespace KTheoryFoundations.HomologicalBarFiberSpec

open ReducedBarSpec
open TopologyModelSpec (HomotopyFiber fiberProjection integralHomology)

variable {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left)

/-- The module space, the realization of horizontal degree zero. -/
def moduleSpace : TopCat.{u} := L.realizedRows.obj (op ⦋0⦌)

/-- With point right endpoint the two-sided bar is the augmented left
module diagram, via `coherentLeftBarIso`. -/
abbrev leftBarRealization : TopCat.{u} := realize L.realizedRows

/-- Forget the module entry. -/
abbrev leftBarProjection : leftBarRealization L ⟶ realize (realizedRows X).space :=
  realizeMap L.realizedAugmentation

/-- Fixing the monoid entry in the degree-one action span uses a homotopy
fiber over the chosen point of the monoid. -/
abbrev translationDomain (m : (realizedRows X).space.obj (op ⦋1⦌)) : TopCat.{u} :=
  TopCat.of (HomotopyFiber (L.realizedAugmentation.app (op ⦋1⦌)).hom m)

/-- The incoming endpoint of the translation span, given by the last
vertex in degree one. The Segal condition identifies it with the module
space up to weak homotopy equivalence. -/
def translationInput (m : (realizedRows X).space.obj (op ⦋1⦌)) :
    translationDomain L m ⟶ moduleSpace L :=
  TopCat.ofHom (fiberProjection (L.realizedAugmentation.app (op ⦋1⦌)).hom m) ≫
    DerivedBarSegalComparisonSpec.kRealization.map (L.vertex (n := ⦋1⦌) 1)

/-- The outgoing endpoint of the translation span, given by the action
face. Its homology map represents left translation after identifying the
incoming endpoint with the module space. -/
def translationOutput (m : (realizedRows X).space.obj (op ⦋1⦌)) :
    translationDomain L m ⟶ moduleSpace L :=
  TopCat.ofHom (fiberProjection (L.realizedAugmentation.app (op ⦋1⦌)).hom m) ≫
    DerivedBarSegalComparisonSpec.kRealization.map L.action

def TranslationsInduceHomologyIsos : Prop :=
  ∀ (m : (realizedRows X).space.obj (op ⦋1⦌)) (n : ℤ),
    IsIso ((integralHomology n).map (translationOutput L m))

/-- The actual path homotopy fiber of the realized bar projection at the
distinguished vertex of the reduced bar. -/
abbrev barFiber : TopCat.{u} :=
  TopCat.of (HomotopyFiber (leftBarProjection L).hom (basepoint (realizedRows X)))

/-- The comparison sends a module point to its degree-zero bar point with
the constant path at the distinguished vertex. -/
def fiberComparison : moduleSpace L ⟶ barFiber L := by
  let t₀ : simplex.obj ⦋0⦌ := ULift.up (StdSimplex.single 0)
  let z := basepoint (realizedRows X)
  let ι : moduleSpace L ⟶ leftBarRealization L :=
    @TopCat.ofHom _ _ (moduleSpace L).str (leftBarRealization L).str
      ⟨fun t ↦ characteristic L.realizedRows ⦋0⦌ (t, t₀), by
        apply (characteristic L.realizedRows ⦋0⦌).hom.continuous.comp
        exact @continuous_into_kification (moduleSpace L)
          (TopCat.of (moduleSpace L × simplex.obj ⦋0⦌))
          (kification_cg (SSet.toTop.obj L.space)) _
          (continuous_id.prodMk continuous_const)⟩
  have h (t : moduleSpace L) : leftBarProjection L (ι t) = z :=
    (realizeMap_characteristic L.realizedAugmentation ⦋0⦌ t t₀).trans
      (congrArg (fun x ↦ characteristic (realizedRows X).space ⦋0⦌ (x, t₀))
        ((realizedRows X).eq_zero (L.realizedAugmentation.app (op ⦋0⦌) t)))
  exact @TopCat.ofHom _ _ (moduleSpace L).str (barFiber L).str
    ⟨fun t ↦ ⟨(ι t, ContinuousMap.const I z), (h t).symm, rfl⟩,
      (ι.hom.continuous.prodMk continuous_const).subtype_mk _⟩

/-- The homological fiber comparison, with the actual comparison map in
every integral homology degree. -/
def homologicalBarFiber : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (L : BarModuleDiagram X .left),
    IsSegal X → L.IsSegal → TranslationsInduceHomologyIsos L →
    ∀ n : ℤ, IsIso ((integralHomology n).map (fiberComparison L))

end KTheoryFoundations.HomologicalBarFiberSpec

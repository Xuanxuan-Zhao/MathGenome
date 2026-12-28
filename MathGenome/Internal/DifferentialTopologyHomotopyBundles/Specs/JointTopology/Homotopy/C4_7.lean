import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHopf

noncomputable section
namespace JointTopology.Homotopy.C4_7
open HHopf HSerreCo P202.Cellular Bundles.Grass JointTopology.HPages

/-- Filtration and total degree are both negated in the chain convention. -/
def Transgression (A : FilteredChain.{0}) : Prop :=
  let d := A.differential 2 0 (-1) (-2) (-2) rfl rfl
  Function.Bijective d ∧
  Nonempty (ℤ ≃+ A.E 2 0 (-1)) ∧ Nonempty (ℤ ≃+ A.E 2 (-2) (-2)) ∧
  ∀ (x : ℤ ≃+ A.E 2 0 (-1)) (y : ℤ ≃+ A.E 2 (-2) (-2)),
    d (x 1) = y 1 ∨ d (x 1) = -y 1

def result : Prop :=
  ∃ (a : C(S,F)) (p : C(S,L)) (e : L ≃ₜ B)
    (hs : C1_5.Spec.IsSerreFibration ((⟨e,e.continuous⟩ : C(L,B)).comp p))
    (c : CWStructure B) (hc : @skeletonLT B _ c.toCellStructure 3 = Set.univ),
    (∀ x j, columns (a x) 0 (j : Fin 2).val = x.val j) ∧
    (∀ x, p x = spanMap (a x)) ∧
    (∀ l, ∃ x : S, p x = l ∧ ∃ h : Circle ≃ₜ {y : S // p y = l},
      ∀ z, (h z).val.val = (z : ℂ) • x.val) ∧
    let X : BaseMap := {
      E := TopCat.of S
      B := TopCat.of B
      cw := c
      s := (⟨e,e.continuous⟩ : C(L,B)).comp p
      serre := hs
      dim := 2
      full := hc }
    ∃ h : Bounds X ℤ, Transgression (complex h)

end JointTopology.Homotopy.C4_7

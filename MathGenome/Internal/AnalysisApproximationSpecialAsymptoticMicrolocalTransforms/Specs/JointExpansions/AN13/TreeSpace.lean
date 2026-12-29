import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.HaarCube
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Grid
variable {d : ℕ}

abbrev TreeIndex (t : Tree d) := Option (↥(splits t) × {e : Bits d // e ≠ 0})

def treeHaar (t : Tree d) : TreeIndex t → Point d → ℝ
  | none => (omega d).indicator (fun _ => 1)
  | some (q,e) => haar q.val e.val

/-- Pointwise representatives extended by zero off the domain. -/
def leafSpace (K : Type) [RCLike K] (t : Tree d) : Submodule K (Point d → K) where
  carrier := {f | (∀ x, x ∉ omega d → f x = 0) ∧
    ∀ q ∈ leaves t, ∀ x ∈ box q, ∀ y ∈ box q, f x = f y}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨fun x hx => by simp [hf x hx,hg x hx],
      fun q hq x hx y hy => by simp only [Pi.add_apply,h q hq x hx y hy,k q hq x hx y hy]⟩
  smul_mem' := by
    rintro a f ⟨hf,h⟩
    exact ⟨fun x hx => by simp [hf x hx],
      fun q hq x hx y hy => by simp only [Pi.smul_apply,h q hq x hx y hy]⟩

open scoped Classical ComplexConjugate in
def Expected.treeBasis : Prop := ∀ {d : ℕ} (t : Tree d) (K : Type) [RCLike K],
  (∃ B : Module.Basis (TreeIndex t) K (leafSpace K t),
    (∀ i x, (B i).val x = (treeHaar t i x : K)) ∧
    (∀ i j, (∫ x, conj ((B i).val x) * (B j).val x ∂volume) =
      if i = j then 1 else 0)) ∧
  Module.finrank K (leafSpace K t) = complexity t

end JointExpansions.AN13.Grid

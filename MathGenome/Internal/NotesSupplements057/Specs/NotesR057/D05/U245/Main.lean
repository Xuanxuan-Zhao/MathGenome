import MathGenome.Internal.Specs.D05.M15.InnerTensor.ExteriorMetric
import Mathlib.Analysis.Complex.Basic

/-! R057-D05-245, D05/ch16.tex 281–294. -/
noncomputable section
namespace Specs.NotesR057.D05.U245
open scoped ComplexConjugate

def coordinate : Prop :=
  ∀ {F V I : Type*} [RCLike F] [AddCommGroup V] [Module F V]
    [Fintype I] [LinearOrder I] (b : Module.Basis I F V) (p : ℕ),
    D05.IsFirstInnerProduct (fun x y : ⋀[F]^p V =>
      ∑ s, (b.exteriorPower p).repr x s * starRingEnd F ((b.exteriorPower p).repr y s))

def negativeLine : Prop :=
  let e := exteriorPower.oneEquiv ℂ ℂ
  let h := fun z w : ℂ => -z * conj w
  let H := fun x y : ⋀[ℂ]^1 ℂ => h (e x) (e y)
  (∀ u v : Fin 1 → ℂ, H (exteriorPower.ιMulti ℂ 1 u) (exteriorPower.ιMulti ℂ 1 v) =
    Matrix.det (fun i j => h (u i) (v j))) ∧
  (∀ (a b : ℂ) x y z, H (a • x + b • y) z = a * H x z + b * H y z) ∧
  (∀ x y, H y x = conj (H x y)) ∧
  (∀ x, H x x = ((-‖e x‖ ^ 2 : ℝ) : ℂ)) ∧
  (∀ x, x ≠ 0 → (H x x).re < 0) ∧
  H 0 0 = 0 ∧
  (∀ x, H x x ≠ 1) ∧
  (∀ {I : Type*} (b : Module.Basis I ℂ (⋀[ℂ]^1 ℂ)), ¬ ∀ i, H (b i) (b i) = 1)

end Specs.NotesR057.D05.U245

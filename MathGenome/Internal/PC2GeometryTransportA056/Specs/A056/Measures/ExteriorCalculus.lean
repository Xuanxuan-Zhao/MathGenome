import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FormData
import Mathlib.Analysis.Normed.Module.Alternating.Curry

noncomputable section
open TopologicalSpace
open scoped Topology ContDiff
namespace A056.ExteriorCalculusSpec

def formD_continuous_linear : Prop :=
  ∀ {N : ℕ} (U : Opens (E N)) (m : ℤ),
    Continuous (formD U m) ∧ IsLinearMap ℝ (formD U m)

def formD_support : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (α : TestForm U m),
    tsupport (formD U m α) ⊆ tsupport α

def formD_square : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (α : TestForm U m),
    formD U (m+1) (formD U m α) = 0

def extDeriv_product : Prop :=
  ∀ {N k : ℕ} {g : E N → ℝ} {β : E N → Covector N k} {x : E N},
    DifferentiableAt ℝ g x → DifferentiableAt ℝ β x →
    extDeriv (n := k) (fun y => g y • β y) x =
      (show E N [⋀^Fin (k+1)]→L[ℝ] ℝ from wedgeDifferential (↑(k+1)) g (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact β) x) + g x • extDeriv (n := k) β x

def pullback_d : Prop :=
  ∀ {N M k : ℕ} {f : E N → E M} {α : E M → Covector M k} {x : E N},
    DifferentiableAt ℝ α (f x) → ContDiffAt ℝ 2 f x →
    extDeriv (n := k) (formPullback k f α) x =
      formPullback (↑(k+1)) f (extDeriv (n := k) α) x

def pullback_comp : Prop :=
  ∀ {N M P : ℕ} (m : ℤ) {f : E N → E M} {g : E M → E P}
    (α : E P → Covector P m) {x : E N},
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g (f x) →
    formPullback m (g ∘ f) α x = formPullback m f (formPullback m g α) x

def pullback_cutoff : Prop :=
  ∀ {N M : ℕ} {U : Opens (E N)} {K : Set (E N)} {f : E N → E M}
    (m : ℤ) {α : E M → Covector M m}, IsCompact K → K ⊆ U →
    ContDiffOn ℝ ∞ f U → (∀ x ∈ U, ContDiffAt ℝ ∞ α (f x)) →
    ∃ χ : E N → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∃ β : TestForm U m, ∀ x, β x = χ x • formPullback m f α x

def signed_components : Prop :=
  ∀ {N k : ℕ} {β : E N → Covector N k} {x : E N},
    DifferentiableAt ℝ β x → ∀ v : Fin (k+1) → E N,
    extDeriv (n := k) β x v =
      ∑ i, (-1 : ℝ) ^ i.val * fderiv ℝ (fun y => β y (i.removeNth v)) x (v i)

def contraction_component : Prop :=
  ∀ {k : ℕ} (dx : Covector (k+1) (↑k+1)) (X : E (k+1)) (i : Fin (k+1)),
    let e := EuclideanSpace.basisFun (Fin (k+1)) ℝ
    dx.curryLeft X (i.removeNth e) = (-1 : ℝ) ^ i.val * X i * dx e

def contraction_divergence : Prop :=
  ∀ {k : ℕ} (dx : Covector (k+1) (↑k+1)) {X : E (k+1) → E (k+1)} {x : E (k+1)},
    DifferentiableAt ℝ X x →
    extDeriv (n := k) (fun y => dx.curryLeft (X y)) x =
      (∑ i, fderiv ℝ X x (EuclideanSpace.basisFun (Fin (k+1)) ℝ i) i) • dx

end A056.ExteriorCalculusSpec

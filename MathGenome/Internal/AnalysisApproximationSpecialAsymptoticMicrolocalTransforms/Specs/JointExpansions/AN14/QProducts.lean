import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace JointExpansions.AN14.Specs

def finiteType := ℂ → ℂ → ℕ → ℂ
def infiniteType := ℂ → ℂ → ℂ

noncomputable def qProd (x Q : ℂ) (N : ℕ) : ℂ :=
  ∏ j ∈ Finset.range N, (1 - x * Q ^ j)

noncomputable def qProdInf (x Q : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - x * Q ^ j)

def qProd_hasProd : Prop :=
  ∀ {Q : ℂ}, ‖Q‖ < 1 → HasProdLocallyUniformlyOn
    (fun j : ℕ => fun x : ℂ => 1 - x * Q ^ j) (fun x => qProdInf x Q) Set.univ

def qProd_converges : Prop :=
  ∀ {Q : ℂ}, ‖Q‖ < 1 → TendstoLocallyUniformlyOn
    (fun N x => qProd x Q N) (fun x => qProdInf x Q) Filter.atTop Set.univ

def qProdInf_entire : Prop :=
  ∀ {Q : ℂ}, ‖Q‖ < 1 → Differentiable ℂ (fun x => qProdInf x Q)

def qProdInf_ne_zero : Prop :=
  ∀ {x Q : ℂ}, ‖Q‖ < 1 → (∀ j : ℕ, 1 - x * Q ^ j ≠ 0) → qProdInf x Q ≠ 0

def qProdInf_shift : Prop :=
  ∀ (x : ℂ) {Q : ℂ}, ‖Q‖ < 1 → qProdInf x Q = (1 - x) * qProdInf (Q * x) Q

end JointExpansions.AN14.Specs

import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.OrientedManifoldAndDensityIntegrals

/-! R057-D04-137. Intrinsic weights on compact supports. -/
open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.MetricTopFormsAndDensities.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model

namespace Specs.NotesR057.D04.U137

def extendWeightType : Prop :=
  ∀ {n : ℕ} {M : Set (E n)} {K : Set M}, IsCompact K →
    ∀ w : M → ℝ, Continuous w → ∃ W : C(E n, ℝ), ∀ x ∈ K, W x.val = w x

def extendTopWeightType : Prop :=
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)} (η : TangentTopField r k M),
    IsCompact (topSupport η) → ∀ w : M → ℝ, Continuous w →
    ∃ W : C(E n, ℝ), (∀ x ∈ topSupport η, W x.val = w x) ∧
      (fun x : M => w x • η x) = (fun x : M => W x.val • η x) ∧
      topSupport (r := r) (k := k) (M := M) (fun x => w x • η x) ⊆ topSupport η ∧
      topSupport (r := r) (k := k) (M := M) (fun x => W x.val • η x) ⊆ topSupport η

def extendDensityWeightType : Prop :=
  ∀ {n : ℕ} {M : Set (E n)} (ρ : DensityField M),
    IsCompact (tsupport ρ) → ∀ w : M → ℝ, Continuous w →
    ∃ W : C(E n, ℝ), (∀ x ∈ tsupport ρ, W x.val = w x) ∧
      (fun x : M => w x * ρ x) = (fun x : M => W x.val * ρ x) ∧
      tsupport (fun x : M => w x * ρ x) ⊆ tsupport ρ ∧
      tsupport (fun x : M => W x.val * ρ x) ⊆ tsupport ρ

def reciprocalNoExtensionType : Prop :=
  Continuous (fun x : Ioo (0 : ℝ) 1 => 1 / x.val) ∧
    ¬ ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, W x = 1 / x

end Specs.NotesR057.D04.U137

import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MixedGerm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ImplicitAnalytic

noncomputable section
open Filter Topology FourVolumes.EQ01.Series.Spec
open scoped Classical
namespace FourVolumes.EQ01.D01_05.Spec

variable {d N : ℕ}
abbrev ST (d : ℕ) := Option (Fin d) → ℝ
abbrev Values (N : ℕ) := Fin N → ℝ
abbrev Args (d : ℕ) (q : Fin N → ℕ) := Option (Fin d) ⊕ MixedJet d q → ℝ
def center (x : Fin d → ℝ) : ST d := fun i => i.elim 0 x
def lower (q : Fin N → ℕ) (u : ST d → Values N) (y : ST d) : Args d q :=
  arguments (y none) (fun j => y (some j))
    (fun r => mixedPartial (jetIndex r) (fun w => u w r.1) y)
def top (q : Fin N → ℕ) (u : ST d → Values N) (y : ST d) : Values N :=
  fun i => (partialAt none)^[q i] (fun w => u w i) y
def DataAt (q : Fin N → ℕ) (x : Fin d → ℝ) (g : MixedData d q ℝ)
    (u : ST d → Values N) : Prop :=
  AnalyticAt ℝ u (center x) ∧
  ∀ᶠ y in 𝓝 x, ∀ j (l : Fin (q j)),
    (partialAt none)^[l.val] (fun w => u w j) (center y) = g j l y

def Solution (q : Fin N → ℕ) (x : Fin d → ℝ) (g : MixedData d q ℝ)
    (G : Args d q × Values N → Values N) (b : Values N) (u : ST d → Values N) : Prop :=
  DataAt q x g u ∧ top q u (center x) = b ∧
    ∀ᶠ y in 𝓝 (center x), G (lower q u y, top q u y) = 0

def eliminationType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → ℝ) (g : MixedData d q ℝ)
    (G : Args d q × Values N → Values N) (b : Values N),
    (∀ j, 0 < q j) → (∀ j l, AnalyticAt ℝ (g j l) x) →
    let a := arguments 0 x (mixedInitial q g x)
    AnalyticAt ℝ G (a,b) → G (a,b) = 0 →
    (fderiv ℝ G (a,b) ∘L ContinuousLinearMap.inr ℝ (Args d q) (Values N)).IsInvertible →
    ∃ u, Solution q x g G b u ∧ ∀ v, Solution q x g G b v → SameGerm (center x) v u

def rootsType : Prop :=
  ∀ {d : ℕ} (x : Fin d → ℝ),
    ∃ u v : ST d → ℝ,
      (∀ w ∈ ({u,v} : Set (ST d → ℝ)), AnalyticAt ℝ w (center x) ∧
        (∀ y, w (center y) = 0) ∧ ∀ z, (partialAt none w z)^2 = 1) ∧
      partialAt none u (center x) = 1 ∧ partialAt none v (center x) = -1 ∧
      ¬ SameGerm (center x) u v

def coupling : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - p.2, p.2 - p.1)
def singularType : Prop :=
  (∀ p, ¬ (fderiv ℝ coupling p).IsInvertible) ∧
  ∀ {d : ℕ} (x : Fin d → ℝ) (w : ℝ → ℝ), AnalyticAt ℝ w 0 → w 0 = 0 →
    let u : ST d → ℝ := fun z => w (z none)
    AnalyticAt ℝ u (center x) ∧ (∀ y, u (center y) = 0) ∧
      ∀ z, coupling (partialAt none u z, partialAt none u z) = 0

end FourVolumes.EQ01.D01_05.Spec

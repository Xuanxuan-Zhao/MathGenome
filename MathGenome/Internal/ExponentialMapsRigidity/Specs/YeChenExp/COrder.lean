import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftDef
import Mathlib.Basic.ENNReal.Basic

open Filter Function Set
open scoped ENNReal NNReal

namespace Specs.YeChenExp.COrder

/-- Lexicographic order by return end time and then by disk index. -/
def earlier {m : ℕ} (T : Fin m → ℕ) (p q : ℕ × Fin m) : Prop :=
  p.1 + T p.2 < q.1 + T q.2 ∨
    (p.1 + T p.2 = q.1 + T q.2 ∧ p.2 < q.2)

/-- At each stage, the disk family is used through membership alone. In
particular the disks can be the inner Jordan domains from Section 6.3. -/
structure EntryOrderStage (M : ℝ) (f : ℂ → ℂ) where
  size : ℕ
  D : Fin size → Set ℂ
  T : Fin size → ℕ
  T_pos : ∀ i, 0 < T i
  depth : ∀ i, D i → ℝ≥0∞
  lift : CLiftDef.CLiftData M (ℕ × Fin size)
  admissible : ∀ x : lift.A, (f^[ (lift.label x).1 ]) (x : ℂ) ∈ D (lift.label x).2
  minimal : ∀ (x : lift.A) (p : ℕ × Fin size),
    (f^[p.1]) (x : ℂ) ∈ D p.2 → ¬ earlier T p (lift.label x)

namespace EntryOrderStage

variable {M : ℝ} {f : ℂ → ℂ}

/-- Extend depth by zero outside its disk. -/
noncomputable def extendedDepth (s : EntryOrderStage M f) (i : Fin s.size) (z : ℂ) : ℝ≥0∞ :=
  by
    classical
    exact if hz : z ∈ s.D i then s.depth i ⟨z, hz⟩ else 0

/-- Depth at the tested entry evaluated on the orbit of the lift output. -/
noncomputable def outputDepth (s : EntryOrderStage M f) (x : s.lift.A)
    (p : ℕ × Fin s.size) : ℝ≥0∞ :=
  s.extendedDepth p.2 ((f^[p.1]) (CLiftDef.endpoint s.lift x))

end EntryOrderStage

universe u

variable {ι : Type u} {M : ℝ} {f : ℂ → ℂ}

/-- The selected depths eventually exceed every finite threshold uniformly
over the inputs at each stage. -/
def SelectedDepthDiverges (F : Filter ι) (s : ι → EntryOrderStage M f) : Prop :=
  ∀ C : ℝ≥0, ∀ᶠ n in F, ∀ x : (s n).lift.A,
    (C : ℝ≥0∞) < (s n).outputDepth x ((s n).lift.label x)

/-- One finite bound over all unavailable pairs ending no later than the
selected return. With strict set to true, only lexicographically earlier
pairs are tested. -/
def UnavailableDepthBounded (strict : Bool) (F : Filter ι)
    (s : ι → EntryOrderStage M f) : Prop :=
  ∃ C : ℝ≥0, ∀ᶠ n in F, ∀ (x : (s n).lift.A) (p : ℕ × Fin (s n).size),
    (if strict then earlier (s n).T p ((s n).lift.label x)
      else p.1 + (s n).T p.2 ≤ ((s n).lift.label x).1 + (s n).T ((s n).lift.label x).2) →
    (f^[p.1]) (x : ℂ) ∉ (s n).D p.2 →
    (s n).outputDepth x p ≤ (C : ℝ≥0∞)

def EventuallyRecoversEntry (F : Filter ι) (s : ι → EntryOrderStage M f) : Prop :=
  ∀ᶠ n in F,
    (∀ ⦃x y : (s n).lift.A⦄, CLiftDef.endpoint (s n).lift x = CLiftDef.endpoint (s n).lift y →
      (s n).lift.label x = (s n).lift.label y) ∧
    Injective (CLiftDef.endpoint (s n).lift)

/-- Lemma 5.4 with the bound tested only at lexicographically earlier pairs.
The filter accommodates the default free ultrafilter, the product filter
in Section 25, and ordinary sequence limits. -/
def recover_entry_of_earlier_type : Prop :=
  ∀ {ι : Type u} {M : ℝ} {f : ℂ → ℂ}, Differentiable ℂ f →
    ∀ (F : Filter ι) (s : ι → EntryOrderStage M f),
      SelectedDepthDiverges F s → UnavailableDepthBounded true F s →
      EventuallyRecoversEntry F s

/-- Lemma 5.4 with the bound tested at all pairs ending no later. -/
def recover_entry_type : Prop :=
  ∀ {ι : Type u} {M : ℝ} {f : ℂ → ℂ}, Differentiable ℂ f →
    ∀ (F : Filter ι) (s : ι → EntryOrderStage M f),
      SelectedDepthDiverges F s → UnavailableDepthBounded false F s →
      EventuallyRecoversEntry F s

/-- The full competing return interval is inside the known time interval. -/
def entry_return_interval_type : Prop :=
  ∀ {m : ℕ} (T : Fin m → ℕ) (p q : ℕ × Fin m),
    p.1 + T p.2 ≤ q.1 + T q.2 → Icc p.1 (p.1 + T p.2) ⊆ Icc 0 (q.1 + T q.2)

end Specs.YeChenExp.COrder

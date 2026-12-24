import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.LMarkedBranches

abbrev IsMarkedEntrySequence_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Set ℂ →
    MeasureTheory.ProbabilityMeasure ℂ → ℂ → (ℕ → ℂ) → Prop

/-- A choice of first-entry sources converging to the mark in the entry support. -/
def IsMarkedEntrySequence : IsMarkedEntrySequence_type := fun c U r α E ν w x =>
  w ∈ LEntries.entrySupport ν ∧
    (∀ n, x n ∈ E) ∧
    Tendsto (fun n => LEntries.rescaledFirstEntry c r α n (x n))
      (Limits.freeFilter U) (𝓝 w)

abbrev rescaledLagPoint_type := ℂ → ℂ → ℝ → ℕ → ℕ → ℂ

/-- The mark at lag `i` of a segment of length `q`, in units of `r`.
Lag zero gives the terminal mark. -/
def rescaledLagPoint : rescaledLagPoint_type := fun c x r q i =>
  CPuzzleDef.lagPoint c x q i / (r : ℂ)

abbrev IsRelativeBranchHistory_type :=
  ℂ → Set ℂ → ℂ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℂ → ℂ) → Prop

/-- Branches marked by a segment at base depth `m`. For each positive lag the
branch is specified on its own disk in the relative terminal coordinate.
The widths governing those disks are `CWidthDef.relativeWidth c Γ x q m`. -/
def IsRelativeBranchHistory : IsRelativeBranchHistory_type := fun c Γ x q m ρ h =>
  let y₀ := CPuzzleDef.lagPoint c x q 0
  CPuzzleDef.PuzzleAdmissible c Γ x q m ∧ y₀ ≠ 0 ∧
    h 0 = CWidthDef.relativeTerminal y₀ ∧
    ∀ i, 1 ≤ i → i ≤ q →
      0 < ρ i ∧ h i 0 = CPuzzleDef.lagPoint c x q i ∧
      Base.UnivalentOn (Base.disk 0 (ρ i)) (h i) ∧
      MapsTo (h i) (Base.disk 0 (ρ i)) (CPuzzleDef.lagPiece c Γ x q m i) ∧
      EqOn ((Exp.f c)^[i] ∘ h i) (CWidthDef.relativeTerminal y₀) (Base.disk 0 (ρ i))

abbrev rescaledHistoryBranch_type := ℝ → ℂ → (ℕ → ℂ → ℂ) → ℕ → ℂ → ℂ

/-- The inverse branch in the rescaled plane, with terminal mark `a = y₀ / r`.
The length, terminal mark and branch family can come from any admissible
segment, including a second segment of arbitrary length. -/
def rescaledHistoryBranch : rescaledHistoryBranch_type := fun r a h i z =>
  if i = 0 then z else h i (z / a - 1) / (r : ℂ)

abbrev returnDistance_type := (ℕ → ℂ → ℂ) → ℂ → ℕ → ℝ

/-- The distance in the rescaled plane from the lag-`j` mark to the endpoint. -/
def returnDistance : returnDistance_type := fun γ a j => ‖γ j a - a‖

abbrev IsStrictReturnRecord_type := (ℕ → ℂ → ℂ) → ℂ → ℕ → ℕ → Prop

/-- A positive lag through `q` with a distance strictly below all earlier
positive-lag distances. This includes lag one whenever `1 ≤ q`. -/
def IsStrictReturnRecord : IsStrictReturnRecord_type := fun γ a q l =>
  1 ≤ l ∧ l ≤ q ∧ ∀ j, 1 ≤ j → j < l → returnDistance γ a l < returnDistance γ a j

def rescaledLagPoint_firstEntry_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (α : ℝ) (n : ℕ) (x : ℂ),
    rescaledLagPoint c x (r n) (LEntries.orbitFirstEntryTime c r α n x) 0 =
      LEntries.rescaledFirstEntry c r α n x

def rescaledHistoryBranch_zero_type : Prop :=
  ∀ (r : ℝ) (a : ℂ) (h : ℕ → ℂ → ℂ), rescaledHistoryBranch r a h 0 = id

def rescaledHistoryBranch_mark_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) (ρ : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
    (r : ℝ) (i : ℕ),
    r ≠ 0 → IsRelativeBranchHistory c Γ x q m ρ h → i ≤ q →
    rescaledHistoryBranch r (rescaledLagPoint c x r q 0) h i (rescaledLagPoint c x r q 0) =
      rescaledLagPoint c x r q i

/-- The inverse identity on the disk transported from relative terminal
coordinates to the common rescaled plane. -/
def rescaledHistoryBranch_inverse_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) (ρ : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
    (r : ℕ → ℝ) (n i : ℕ),
    r n ≠ 0 → IsRelativeBranchHistory c Γ x q m ρ h → i ≤ q →
    let a := rescaledLagPoint c x (r n) q 0
    EqOn (Scales.rescaledIterate c r (fun _ => i) n ∘ rescaledHistoryBranch (r n) a h i)
      id (Base.disk a (‖a‖ * ρ i))

end Specs.YeChenExp.LMarkedBranches

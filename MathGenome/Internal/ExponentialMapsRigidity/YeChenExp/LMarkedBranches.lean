import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthDef

noncomputable section

open Function Set
open Specs.YeChenExp

namespace YeChenExp

abbrev IsMarkedEntrySequence := LMarkedBranches.IsMarkedEntrySequence
abbrev rescaledLagPoint := LMarkedBranches.rescaledLagPoint
abbrev IsRelativeBranchHistory := LMarkedBranches.IsRelativeBranchHistory
abbrev rescaledHistoryBranch := LMarkedBranches.rescaledHistoryBranch
abbrev returnDistance := LMarkedBranches.returnDistance
abbrev IsStrictReturnRecord := LMarkedBranches.IsStrictReturnRecord

theorem rescaledLagPoint_firstEntry (c : ℂ) (r : ℕ → ℝ) (α : ℝ) (n : ℕ) (x : ℂ) :
    rescaledLagPoint c x (r n) (orbitFirstEntryTime c r α n x) 0 =
      rescaledFirstEntry c r α n x := by
  simp [LMarkedBranches.rescaledLagPoint, CPuzzleDef.lagPoint, LEntries.rescaledFirstEntry]

@[simp] theorem rescaledHistoryBranch_zero (r : ℝ) (a : ℂ) (h : ℕ → ℂ → ℂ) :
    rescaledHistoryBranch r a h 0 = id := by
  funext z
  simp [LMarkedBranches.rescaledHistoryBranch]

theorem rescaledHistoryBranch_mark
    (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) (ρ : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
    (r : ℝ) (i : ℕ) (hr : r ≠ 0) (hh : IsRelativeBranchHistory c Γ x q m ρ h)
    (hi : i ≤ q) :
    rescaledHistoryBranch r (rescaledLagPoint c x r q 0) h i (rescaledLagPoint c x r q 0) =
      rescaledLagPoint c x r q i := by
  by_cases hi₀ : i = 0
  · simp [hi₀]
  have ha : rescaledLagPoint c x r q 0 ≠ 0 :=
    div_ne_zero hh.2.1 (Complex.ofReal_ne_zero.mpr hr)
  have hmark := (hh.2.2.2 i (Nat.one_le_iff_ne_zero.mpr hi₀) hi).2.1
  let a := rescaledLagPoint c x r q 0
  change (if i = 0 then a else h i (a / a - 1) / (r : ℂ)) = rescaledLagPoint c x r q i
  rw [ite_eq_right hi₀, div_self (show a ≠ 0 from ha), sub_self, hmark]
  rfl

theorem rescaledHistoryBranch_inverse
    (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) (ρ : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
    (r : ℕ → ℝ) (n i : ℕ) (hr : r n ≠ 0) (hh : IsRelativeBranchHistory c Γ x q m ρ h)
    (hi : i ≤ q) :
    let a := rescaledLagPoint c x (r n) q 0
    EqOn (rescaledIterate c r (fun _ => i) n ∘ rescaledHistoryBranch (r n) a h i)
      id (disk a (‖a‖ * ρ i)) := by
  dsimp only
  by_cases hi₀ : i = 0
  · subst i
    rw [rescaledHistoryBranch_zero, rescaledIterate_zero_time c r n hr, comp_id]
    intro z _
    rfl
  let y₀ := lagPoint c x q 0
  let a := rescaledLagPoint c x (r n) q 0
  change EqOn (rescaledIterate c r (fun _ => i) n ∘ rescaledHistoryBranch (r n) a h i)
    id (disk a (‖a‖ * ρ i))
  have hrℂ : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have ha : a ≠ 0 := div_ne_zero hh.2.1 hrℂ
  obtain ⟨_, _, _, _, hbranch⟩ := hh.2.2.2 i (Nat.one_le_iff_ne_zero.mpr hi₀) hi
  intro z hz
  have hcoord : z / a - 1 = (z - a) / a := by
    rw [sub_div, div_self ha]
  have hv : z / a - 1 ∈ disk 0 (ρ i) := by
    change dist (z / a - 1) 0 < ρ i
    rw [dist_zero_right, hcoord, norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr ha)).2
    change dist z a < ‖a‖ * ρ i at hz
    simpa [dist_eq_norm, mul_comm] using hz
  have hy₀r : y₀ = (r n : ℂ) * a := (mul_div_cancel₀ y₀ hrℂ).symm
  have hτ : relativeTerminal y₀ (z / a - 1) = (r n : ℂ) * z := by
    change y₀ * (1 + (z / a - 1)) = (r n : ℂ) * z
    rw [add_comm 1, sub_add_cancel, hy₀r, mul_assoc, mul_div_cancel₀ _ ha]
  have heq : (f c)^[i] (h i (z / a - 1)) = relativeTerminal y₀ (z / a - 1) :=
    hbranch hv
  change (f c)^[i] ((r n : ℂ) *
    (if i = 0 then z else h i (z / a - 1) / (r n : ℂ))) / (r n : ℂ) = z
  rw [ite_eq_right hi₀, mul_div_cancel₀ _ hrℂ, heq, hτ,
    mul_comm (r n : ℂ), mul_div_cancel_right₀ _ hrℂ]

end YeChenExp

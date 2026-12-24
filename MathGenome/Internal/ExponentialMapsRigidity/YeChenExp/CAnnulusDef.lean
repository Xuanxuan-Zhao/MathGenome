import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef

/-! # Slice coordinates and marked inner disks -/

noncomputable section

open Set
open scoped ENNReal Function

namespace YeChenExp

abbrev IsAnnulusInterval := Specs.YeChenExp.CAnnulusDef.IsAnnulusInterval
abbrev annulusTime := Specs.YeChenExp.CAnnulusDef.annulusTime
abbrev annulusIterateChart := Specs.YeChenExp.CAnnulusDef.annulusIterateChart
abbrev annulusSliceHeight := Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
abbrev annulusBackwardReturn := Specs.YeChenExp.CAnnulusDef.annulusBackwardReturn
abbrev annulusTransition := Specs.YeChenExp.CAnnulusDef.annulusTransition
abbrev annulusBaseHeight := Specs.YeChenExp.CAnnulusDef.annulusBaseHeight
abbrev annulusSliceCoordinate := Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate
abbrev annulusSliceMap := Specs.YeChenExp.CAnnulusDef.annulusSliceMap
abbrev annulusPhi := Specs.YeChenExp.CAnnulusDef.annulusPhi
abbrev annulusCylinderMap := @Specs.YeChenExp.CAnnulusDef.annulusCylinderMap
abbrev annulusCrossSection := @Specs.YeChenExp.CAnnulusDef.annulusCrossSection
abbrev annulusInnerDisk := @Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
abbrev IsAnnulusInwardSign := Specs.YeChenExp.CAnnulusDef.IsAnnulusInwardSign
abbrev annulusInwardSign := @Specs.YeChenExp.CAnnulusDef.annulusInwardSign
abbrev annulusGreen := Specs.YeChenExp.CAnnulusDef.annulusGreen
abbrev IsAnnulusRiemannCoordinate := Specs.YeChenExp.CAnnulusDef.IsAnnulusRiemannCoordinate
abbrev annulusRiemannCoordinate := Specs.YeChenExp.CAnnulusDef.annulusRiemannCoordinate

@[simp] theorem annulusBaseHeight_zero (p q : ℕ) (a b : ℝ) :
    annulusBaseHeight p q a b 0 = 0 := by
  simp [annulusBaseHeight, Specs.YeChenExp.CAnnulusDef.annulusBaseHeight]

theorem annulusBaseHeight_succ (p q : ℕ) (a b : ℝ) (j : ℤ) :
    annulusBaseHeight p q a b (j + 1) - annulusBaseHeight p q a b j =
      annulusSliceHeight p q a b j := by
  unfold annulusBaseHeight Specs.YeChenExp.CAnnulusDef.annulusBaseHeight
  by_cases hj : 0 ≤ j
  · have hNext : 0 ≤ j + 1 := by omega
    have hNat : (j + 1).toNat = j.toNat + 1 := by omega
    rw [ite_eq_left hNext, ite_eq_left hj, hNat, Finset.sum_range_succ, Int.toNat_of_nonneg hj]
    abel
  · by_cases hNext : 0 ≤ j + 1
    · have hj' : j = -1 := by omega
      subst j
      simp
    · have hNat : (-j).toNat = (-(j + 1)).toNat + 1 := by omega
      have hIndex : (-((-(j + 1)).toNat : ℤ) - 1) = j := by omega
      rw [ite_eq_right hNext, ite_eq_right hj, hNat, Finset.sum_range_succ, hIndex]
      abel

theorem annulusBackwardReturn_spec {f chart : ℂ → ℂ} {U V : Set ℂ} {q : ℕ} {Z : ℂ}
    (hZ : Z ∈ returnMap f chart U q '' (V ∩ returnMapDomain f chart U q)) :
    annulusBackwardReturn f chart U V q Z ∈ V ∩ returnMapDomain f chart U q ∧
      (f^[q]) (chart (annulusBackwardReturn f chart U V q Z)) = chart Z := by
  obtain ⟨hMem, hEq⟩ := Function.invFunOn_pos hZ
  exact ⟨hMem, (returnMap_spec hMem.2).2.symm.trans (congrArg chart hEq)⟩

private theorem strictMono_annulusBaseHeight_nat {p q : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    StrictMono (fun j : ℕ => annulusBaseHeight p q a b j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h : 0 < annulusSliceHeight p q a b j := by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split <;> assumption
  rw [← annulusBaseHeight_succ] at h
  simpa only [Nat.cast_succ, sub_pos] using h

theorem annulusPhi_on_slice {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ}
    {a b x y : ℝ} {j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hH : 0 < returnHeight p q a b) (hj : j < returnSliceCount p q)
    (hy : y ∈ Ico 0 (returnHeight p q a b))
    (hs : y ∈ Ico (annulusBaseHeight p q a b j) (annulusBaseHeight p q a b ((j : ℤ) + 1))) :
    annulusPhi f chart U V p q a b x y =
      annulusSliceMap f chart U V p q a b j x (y - annulusBaseHeight p q a b j) := by
  classical
  let H := returnHeight p q a b
  let : Fact (0 < H) := ⟨hH⟩
  have hLift : (AddCircle.equivIco H 0 (y : AddCircle H)).1 = y :=
    AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hy)
  have hSlice : ∃ k : ℕ, k < returnSliceCount p q ∧
      y ∈ Ico (annulusBaseHeight p q a b k) (annulusBaseHeight p q a b ((k : ℤ) + 1)) :=
    ⟨j, hj, hs⟩
  have hMono := (strictMono_annulusBaseHeight_nat (p := p) (q := q) ha hb).monotone
  have hUnique (k : ℕ) (hk : y ∈ Ico (annulusBaseHeight p q a b k)
      (annulusBaseHeight p q a b ((k : ℤ) + 1))) : k = j := by
    apply le_antisymm
    · by_contra! h
      exact (not_lt_of_ge ((hMono (show j + 1 ≤ k by omega)).trans hk.1))
        (by simpa only [Nat.cast_succ] using hs.2)
    · by_contra! h
      exact (not_lt_of_ge ((hMono (show k + 1 ≤ j by omega)).trans hs.1))
        (by simpa only [Nat.cast_succ] using hk.2)
  dsimp only [H, returnHeight] at hLift
  simp only [annulusPhi, Specs.YeChenExp.CAnnulusDef.annulusPhi, dite_eq_left hH, hLift,
    dite_eq_left hSlice]
  rw [hUnique _ (Classical.choose_spec hSlice).2]

theorem annulusInwardSign_spec {ι : Type*} {l : Ultrafilter ι} {α γ : ℝ}
    {D : ι → ℝ → Set ℂ} (h : ∃ σ, ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α γ (D i) σ) :
    ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α γ (D i) (annulusInwardSign l α γ D) := by
  simpa only [annulusInwardSign, Specs.YeChenExp.CAnnulusDef.annulusInwardSign, dite_eq_left h]
    using Classical.choose_spec h

theorem annulusGreen_eq_log : Specs.YeChenExp.CAnnulusDef.annulusGreen_eq_log_type := by
  classical
  intro D c z hc hz
  simp only [Specs.YeChenExp.CAnnulusDef.annulusGreen,
    Specs.YeChenExp.Geometry.green, hc.2.1, not_true_eq_false, ite_false, hc, hz, and_self,
    ite_true, Specs.YeChenExp.CAnnulusDef.annulusRiemannCoordinate]

end YeChenExp

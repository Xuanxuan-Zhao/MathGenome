import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Inverse.ObservedInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.MomentInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped BigOperators Topology

namespace ShiftLimits

theorem moment_inverse : MomentInverseSpec.statement := by
  classical
  intro f N X hlim H a _ hmoment h hh
  let e : Fin H.card ≃ H := H.equivFin.symm
  let v : H → Phase := fun i => f ^ a i
  have hinj : Function.Injective (fun i => (e i : ℤ)) :=
    Subtype.val_injective.comp e.injective
  have hlimAvg := PhaseAverage.tendsto_mixedShiftAverage (fun _ => f) N X H a hlim
  let δ : ℝ := ‖MomentsSpec.processMoment X H a‖ / 2
  have hδlt : δ < ‖MomentsSpec.processMoment X H a‖ :=
    half_lt_self (norm_pos_iff.mpr hmoment)
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hmoment)
  obtain ⟨C, N₀, hC, hinverse⟩ :=
    ObservedInverse.twist_at_contributing_sites H.card (v ∘ e) (fun i => (e i : ℤ))
      hinj δ hδ
  have havg (n : ℕ) :
      Phase.mixedShiftAverage n (v ∘ e) (fun i => (e i : ℤ)) =
        Phase.mixedShiftAverage n v Subtype.val := by
    unfold Phase.mixedShiftAverage
    congr 1
    funext m
    exact e.prod_comp (fun i : H => (v i).zeroExtend ((m : ℤ) + i))
  have hlarge : ∀ᶠ j in atTop,
      δ ≤ ‖Phase.mixedShiftAverage (N j) (v ∘ e) (fun i => (e i : ℤ))‖ := by
    simp_rw [havg]
    exact ((tendsto_order.1 hlimAvg.norm).1 δ hδlt).mono (fun _ hj => hj.le)
  have hcut : ∀ᶠ j in atTop, N₀ ≤ (N j : ℕ) := hlim.1.eventually_ge_atTop N₀
  have hbase : ∀ᶠ j in atTop, C ≤ ((N j : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hlim.1).eventually_ge_atTop C
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hcut.and (hbase.and hlarge))
  let χ₀ := LocalUniformity.ModelSpec.zeroPair.xi
  let D (i : ℕ) := Phase.delta (N i) (f ^ a h) (Phase.characterStar χ₀ * Phase.twist 0)
  let B := 1 + ∑ i ∈ Finset.range J, |D i|
  let s := max H.card 2
  let A := max (max C ((s : ℝ) + 1)) B
  have hCA : C ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hsA : (s : ℝ) + 1 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hBA : B ≤ A := le_max_right _ _
  refine ⟨A, hC.trans_le hCA, fun j => ?_⟩
  by_cases hj : J ≤ j
  · obtain ⟨hN, hCN, hδN⟩ := hJ j hj
    let i : Fin H.card := e.symm ⟨h, hh⟩
    obtain ⟨χ, t, hχ, ht, hd⟩ := hinverse (N j) hN hδN i
    have hei : e i = ⟨h, hh⟩ := e.apply_symm_apply _
    refine ⟨χ, t, hχ.trans hCA, ?_, ?_⟩
    · have hNj : (0 : ℝ) < (N j : ℝ) := by positivity
      have hNj1 : (1 : ℝ) ≤ (N j : ℝ) := by
        exact_mod_cast (N j).pos
      calc
        |t| ≤ C * (N j : ℝ) ^ s := ht
        _ ≤ (N j : ℝ) * (N j : ℝ) ^ s := by gcongr
        _ = (N j : ℝ) ^ ((s : ℝ) + 1) := by
          rw [Real.rpow_add hNj, Real.rpow_natCast, Real.rpow_one, mul_comm]
        _ ≤ (N j : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le hNj1 hsA
    · have hv : (v ∘ e) i = f ^ a h := by simp [v, hei]
      exact (hv ▸ hd).trans hCA
  · have hjmem : j ∈ Finset.range J := Finset.mem_range.mpr (lt_of_not_ge hj)
    have hD : |D j| ≤ ∑ i ∈ Finset.range J, |D i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (D i)) hjmem
    have h1B : 1 ≤ B := by
      dsimp [B]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg (D i))
    have hχ₀ : (χ₀.character.conductor : ℝ) = 1 := by
      change ((1 : DirichletCharacter ℂ 1).conductor : ℝ) = 1
      simp [DirichletCharacter.conductor_one]
    refine ⟨χ₀, 0, hχ₀.le.trans (h1B.trans hBA), ?_, ?_⟩
    · rw [abs_zero]
      positivity
    · exact (le_abs_self (D j)).trans (hD.trans ((le_add_of_nonneg_left zero_le_one).trans hBA))

end ShiftLimits

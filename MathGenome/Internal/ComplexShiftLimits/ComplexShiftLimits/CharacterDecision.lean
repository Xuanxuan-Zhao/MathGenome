import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterDecision
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import Batteries.Tactic.OpenPrivate

open Filter Module
open scoped BigOperators Topology

namespace ComplexShiftLimits

open ShiftSpec LatticeSpec ApproximationSpec JointModelSpec ScaleBasisSpec
open ProjectedWordSpec CommonPartitionSpec NoiseSpec CharacterDecisionSpec

open private approx_subsequence characterHom from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
open private torusMoment_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonPartition

private theorem approximation_subsequence {v : Phase} {N : ℕ → Positive}
    (h : HasFixedCharacterApproximation v N) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasFixedCharacterApproximation v (N ∘ σ) := by
  obtain ⟨χ, t, ht⟩ := h
  exact ⟨χ, t ∘ σ, approx_subsequence ht σ hσ⟩

private theorem approximation_of_tail {v : Phase} {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (k : ℕ)
    (h : HasFixedCharacterApproximation v (N ∘ fun j => j + k)) :
    HasFixedCharacterApproximation v N := by
  obtain ⟨χ, t, _, C, hC⟩ := h
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hC
  refine ⟨χ, fun j => t (j - k), hN, C, eventually_atTop.mpr ⟨J + k, fun j hj => ?_⟩⟩
  have ht := hJ (j - k) (by omega)
  simpa only [Function.comp_apply, Nat.sub_add_cancel (by omega : k ≤ j)] using ht

private theorem factor_subsequence {u w : ℕ → ℕ}
    (hu : StrictMono u) (hw : StrictMono w) (hr : Set.range u ⊆ Set.range w) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ u = w ∘ κ := by
  have h (n : ℕ) := hr (Set.mem_range_self (f := u) n)
  choose κ hκ using h
  refine ⟨κ, fun i j hij => hw.lt_iff_lt.mp ?_, funext fun j => (hκ j).symm⟩
  simpa only [hκ] using hu hij

private def ApproximationDecided (v : Phase) (N : ℕ → Positive) : Prop :=
  HasFixedCharacterApproximation v N ∨
    ∀ κ : ℕ → ℕ, StrictMono κ → ¬ HasFixedCharacterApproximation v (N ∘ κ)

private theorem decide_one (v : Phase) (N : ℕ → Positive) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ApproximationDecided v (N ∘ κ) := by
  classical
  by_cases h : ∃ κ : ℕ → ℕ, StrictMono κ ∧ HasFixedCharacterApproximation v (N ∘ κ)
  · obtain ⟨κ, hκ, ha⟩ := h
    exact ⟨κ, hκ, Or.inl ha⟩
  · exact ⟨id, strictMono_id, Or.inr fun κ hκ ha => h ⟨κ, hκ, ha⟩⟩

private theorem decide_countably {ι : Type} [Countable ι] [Nonempty ι] (v : ι → Phase)
    (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i κ, StrictMono κ →
        (HasFixedCharacterApproximation (v i) (N ∘ σ) ↔
          HasFixedCharacterApproximation (v i) ((N ∘ σ) ∘ κ)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose ψ hψ hp using fun n u => decide_one (v (e n)) (N ∘ u)
  let u : ℕ → ℕ → ℕ := Nat.rec id (fun n un => un ∘ ψ n un)
  have hu (n : ℕ) : StrictMono (u n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hψ n (u n))
  have hnest (n : ℕ) : Set.range (u (n + 1)) ⊆ Set.range (u n) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨ψ n (u n) j, rfl⟩
  have hanti : Antitone (fun n => Set.range (u n)) := antitone_nat_of_succ_le hnest
  have hfreq (n : ℕ) : ∃ᶠ j in atTop, j ∈ Set.range (u (n + 1)) := by
    rw [frequently_atTop']
    intro j
    exact ⟨u (n + 1) (j + 1), (Nat.lt_succ_self j).trans_le ((hu (n + 1)).id_le (j + 1)), ⟨_, rfl⟩⟩
  obtain ⟨σ, hσ, hr⟩ := extraction_forall_of_frequently hfreq
  refine ⟨σ, hσ, fun i κ hκ => ⟨fun h => approximation_subsequence h hκ, ?_⟩⟩
  obtain ⟨n, rfl⟩ := he i
  let tail : ℕ → ℕ := fun j => j + n
  have htail : StrictMono tail := fun _ _ h => Nat.add_lt_add_right h n
  -- Every further subsequence of the diagonal eventually lies in the stage for `e n`.
  have factor (ξ : ℕ → ℕ) (hξ : StrictMono ξ) :
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ σ ∘ ξ ∘ tail = u (n + 1) ∘ θ := by
    apply factor_subsequence (hσ.comp (hξ.comp htail)) (hu (n + 1))
    rintro _ ⟨j, rfl⟩
    exact hanti (Nat.succ_le_succ (by
      change n ≤ ξ (j + n)
      exact (Nat.le_add_left n j).trans (hξ.id_le (j + n)))) (hr _)
  intro ha
  have hd : ApproximationDecided (v (e n)) (N ∘ u (n + 1)) := hp n (u n)
  rcases hd with hpos | hneg
  · obtain ⟨θ, hθ, heq⟩ := factor id strictMono_id
    apply approximation_of_tail (hN.comp hσ.tendsto_atTop) n
    change HasFixedCharacterApproximation _ (N ∘ (σ ∘ id ∘ tail))
    rw [heq]
    exact approximation_subsequence hpos hθ
  · obtain ⟨θ, hθ, heq⟩ := factor κ hκ
    have ht := approximation_subsequence ha htail
    change HasFixedCharacterApproximation _ (N ∘ (σ ∘ κ ∘ tail)) at ht
    rw [heq] at ht
    exact (hneg θ hθ ht).elim

private theorem successful_lattice {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ L : Submodule ℤ (ExponentVector s), ∀ v,
      v ∈ L ↔ HasFixedCharacterApproximation (phaseCharacter f v) N := by
  let S : Set (ExponentVector s) := {v | HasFixedCharacterApproximation (phaseCharacter f v) N}
  have hz : (0 : ExponentVector s) ∈ S := by
    obtain ⟨H, hH⟩ := ApproximationAlgebra.fixedCharacterPowersSubgroup (1 : Phase) N hN
    have h := (hH 0).mp H.zero_mem
    simpa [S, phaseCharacter] using h
  have hsub : ∀ v ∈ S, ∀ w ∈ S, v - w ∈ S := by
    rintro v ⟨χ, t, ht⟩ w ⟨ξ, u, hu⟩
    obtain ⟨η, hη⟩ := ApproximationAlgebra.fixedCharacterCombinations (ι := Fin 2) N
      ![phaseCharacter f v, phaseCharacter f w] ![χ, ξ] ![t, u] ![1, -1] hN (by
      intro i
      fin_cases i
      · exact ht
      · exact hu)
    rw [Fin.prod_univ_two] at hη
    change IsFixedCharacterApproximation
      (phaseCharacter f v ^ (1 : ℤ) * phaseCharacter f w ^ (-1 : ℤ)) N η _ at hη
    rw [zpow_one, zpow_neg_one] at hη
    have he : phaseCharacter f (v - w) = phaseCharacter f v * (phaseCharacter f w)⁻¹ :=
      map_sub (characterHom f) v w
    change HasFixedCharacterApproximation (phaseCharacter f (v - w)) N
    rw [he]
    exact ⟨η, _, hη⟩
  let H := AddSubgroup.ofSub S ⟨0, hz⟩ hsub
  exact ⟨H.toIntSubmodule, fun _ => Iff.rfl⟩

theorem characterDecision : characterDecisionStatement := by
  classical
  intro s f N hN
  obtain ⟨σ, hσ, hdec⟩ := decide_countably (phaseCharacter f) N hN
  let M := N ∘ σ
  have hM : Tendsto (fun j => (M j : ℕ)) atTop atTop := hN.comp hσ.tendsto_atTop
  obtain ⟨L, hL⟩ := successful_lattice f M hM
  obtain ⟨m, B⟩ := L.basisOfPid (Pi.basisFun ℤ (Fin s))
  have hb (i : Fin m) : HasFixedCharacterApproximation (phaseCharacter f (B i).val) M :=
    (hL _).1 (B i).property
  choose χ t ht using hb
  let τ : Frequency L := fun j => B.constr ℤ (fun i => t i j)
  have hτ (i : Fin m) : (fun j => τ j (B i)) = t i :=
    funext fun j => B.constr_basis ℤ (fun i => t i j) i
  have hχ (i : Fin m) : ∃ ξ, IsFixedCharacterApproximation (phaseCharacter f (B i).val) M ξ
      (fun j => τ j (B i)) :=
    ⟨χ i, by simpa only [hτ i] using ht i⟩
  choose C hC using fun i => (ht i).2
  let E : ℝ := ∑ i, max 0 (C i)
  let D : ℕ := ⌈E⌉₊ + 1
  have hD (i : Fin m) : BoundedAt (fun j => ((M j : ℕ) : ℝ)) τ D (B i) := by
    have hi : C i ≤ (D : ℝ) := calc
      C i ≤ max 0 (C i) := le_max_right _ _
      _ ≤ E := Finset.single_le_sum (fun k _ => le_max_left 0 (C k)) (Finset.mem_univ i)
      _ ≤ (⌈E⌉₊ : ℝ) := Nat.le_ceil E
      _ ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hC i] with j hj
    change ‖(fun j => τ j (B i)) j‖ ≤ 1 * ‖((M j : ℕ) : ℝ) ^ D‖
    rw [one_mul, hτ i, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast]
    exact hj.2.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (M j).pos) hi)
  obtain ⟨ψ, b, l, a, ha, hψ, he, hm, hw⟩ := projectedWord f B M τ hM hχ hD
  subst L
  have hcut : Tendsto (fun j => (((M ∘ ψ) j : Positive) : ℕ)) atTop atTop :=
    hM.comp hψ.tendsto_atTop
  refine ⟨σ ∘ ψ, b, l, D, a, τ ∘ ψ, hσ.comp hψ, Nat.succ_pos _, ?_, he, hm, hw, ?_⟩
  · intro v κ hκ
    exact (hL v).trans (hdec v (ψ ∘ κ) (hψ.comp hκ))
  · have hdata := he
    rcases hdata with ⟨_, _, _, _, _, _, hres, hsite⟩
    let g := residual f a (fun j i => (τ ∘ ψ) j (a.basis (Fin.natAdd b i)))
    obtain ⟨hstep, hdiff⟩ := commonPartitionApproximation l (M ∘ ψ) g hcut hres
    refine ⟨hstep, fun v => ?_⟩
    change Tendsto (fun j => singleSiteLaw ((M ∘ ψ) j) (g j)) atTop (𝓝 a.ρ) at hsite
    change Tendsto (fun j => torusFourierMoment
      (stepNoiseLaw (commonMark ((M ∘ ψ) j) (g j))) v) atTop (𝓝 (torusFourierMoment a.ρ v))
    have hc := (torusMoment_tendsto _ _).mp hsite v
    simpa only [sub_sub_cancel, sub_zero] using hc.sub (hdiff v)

end ComplexShiftLimits

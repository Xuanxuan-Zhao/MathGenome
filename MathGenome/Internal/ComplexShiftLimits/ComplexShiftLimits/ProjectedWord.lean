import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProjectedWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ScaleBasis
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonPartition
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Module

open Filter MeasureTheory Module
open scoped Topology BigOperators Asymptotics

namespace ComplexShiftLimits.ProjectedWord

open ShiftSpec ResidueSpec LatticeSpec ApproximationSpec JointModelSpec ScaleBasisSpec
open CommonPartitionSpec PolynomialSpec ProjectedWordSpec

noncomputable section

open private basis_mem_prefix coord_eq_zero_of_mem_prefix real_frequency_limit
  frequency_abs_tendsto not_bounded_of_abs_tendsto eventually_pow_ne_zero
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ScaleBasis

/-- The arithmetic row of basis characters is the sitewise torus projection
of the original tuple. -/
theorem projectedRow_eq {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (f : Fin s → Phase) (B : Basis (Fin m) ℤ L) :
    projectedRow f B = (LatticeSpec.torusProjection B) ∘
      jointRow (fun i n => f i n.val) := by
  funext h
  change ShiftSpec.jointRow (fun i n => phaseCharacter f (B i).val n.val) h =
    LatticeSpec.torusProjection B (ShiftSpec.jointRow (fun i n => f i n.val) h)
  rw [ComplexShiftLimits.jointExtension (fun i n => phaseCharacter f (B i).val n.val),
    ComplexShiftLimits.jointExtension (fun i n => f i n.val)]
  unfold ShiftSpec.extend
  by_cases hh : 0 < h
  · simp only [dite_eq_left hh]
    funext k
    change (phaseCharacter f (B k).val) h.toNat =
      ∏ i, (f i h.toNat) ^ (B k).val i
    let ev : Phase →* Circle :=
      { toFun := fun v => v h.toNat, map_one' := rfl, map_mul' := fun _ _ => rfl }
    change ev (∏ i, f i ^ (B k).val i) = _
    simp only [map_prod, map_zpow]
    rfl
  · simp only [dite_eq_right hh]
    exact (map_one (LatticeSpec.torusProjection B)).symm

private def characterHom {s : ℕ} (f : Fin s → Phase) :
    ExponentVector s →+ Additive Phase where
  toFun v := Additive.ofMul (phaseCharacter f v)
  map_zero' := by
    change (∏ i : Fin s, f i ^ (0 : ℤ)) = 1
    simp
  map_add' v w := by
    change (∏ i, f i ^ (v i + w i)) = (∏ i, f i ^ v i) * ∏ i, f i ^ w i
    simp only [zpow_add, Finset.prod_mul_distrib]

private theorem basis_change {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (f : Fin s → Phase) (basis : Basis (Fin m) ℤ L) (v : L) :
    phaseCharacter f v.val = ∏ i, phaseCharacter f (basis i).val ^ basis.repr v i := by
  have h := congrArg (fun u : L => characterHom f u.val) (basis.sum_repr v)
  change (characterHom f) (L.subtype (∑ i, basis.repr v i • basis i)) =
    characterHom f v.val at h
  simp only [map_sum, map_zsmul] at h
  exact h.symm

private theorem frequency_change {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (basis : Basis (Fin m) ℤ L) (τ : Frequency L) (v : L) (j : ℕ) :
    τ j v = ∑ i, (basis.repr v i : ℝ) * τ j (basis i) := by
  have h := congrArg (τ j) (basis.sum_repr v)
  simpa only [map_sum, map_smul, zsmul_eq_mul] using h.symm

private theorem approximate_on_lattice {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (f : Fin s → Phase) (basis : Basis (Fin m) ℤ L) (N : ℕ → Positive)
    (τ : Frequency L) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : ∀ i, ∃ χ, IsFixedCharacterApproximation (phaseCharacter f (basis i).val) N χ
      (fun j => τ j (basis i))) (v : L) :
    ∃ χ, IsFixedCharacterApproximation (phaseCharacter f v.val) N χ (fun j => τ j v) := by
  choose χ hχ using h
  obtain ⟨ξ, hξ⟩ := ApproximationAlgebra.fixedCharacterCombinations N
    (fun i => phaseCharacter f (basis i).val) χ (fun i j => τ j (basis i))
    (fun i => basis.repr v i) hN hχ
  refine ⟨ξ, ?_⟩
  simpa only [basis_change f basis v, frequency_change basis τ v] using hξ

private theorem height_on_lattice {s m D : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (basis : Basis (Fin m) ℤ L) (N : ℕ → ℝ) (τ : Frequency L)
    (h : ∀ i, BoundedAt N τ D (basis i)) (v : L) : BoundedAt N τ D v := by
  simp_rw [BoundedAt, frequency_change basis τ v]
  exact Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun i _ =>
    (h i).const_mul_left (basis.repr v i : ℝ)

private theorem adapted_subsequence {s m D : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {N : ℕ → ℝ} {τ : Frequency L} {B : Basis (Fin m) ℤ L} {d : Fin m → ℕ}
    {β : Fin m → ℝ} (h : IsAdaptedFrequencyBasis N τ D B d β)
    (hN : Tendsto N atTop atTop) (x : L → ℕ → EReal)
    (hx : ∀ v j, j ≤ D → Tendsto
      (fun n => (normalize N τ j v n : EReal)) atTop (𝓝 (x v j)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    IsAdaptedFrequencyBasis (N ∘ σ) (τ ∘ σ) D B d β := by
  have hs := hσ.tendsto_atTop
  have hr (v : L) (j : ℕ) (hj : j ≤ D) :
      BoundedAt (N ∘ σ) (τ ∘ σ) j v ↔ BoundedAt N τ j v := by
    refine ⟨fun hsub => ?_, fun ho => ho.comp_tendsto hs⟩
    by_contra hn
    have hd := (frequency_abs_tendsto hN (hx v j hj) hn).comp hs
    have habs : Tendsto (fun n => |normalize (N ∘ σ) (τ ∘ σ) j v n|) atTop atTop := by
      apply hd.congr'
      filter_upwards [(hN.comp hs).eventually_gt_atTop 0] with n hn
      change _ = |τ (σ n) v / N (σ n) ^ j|
      have hn' : 0 < N (σ n) := hn
      rw [abs_div, abs_of_pos (pow_pos hn' j)]
      rfl
    exact not_bounded_of_abs_tendsto habs (Asymptotics.div_isBoundedUnder_of_isBigO hsub)
  have ho (v : L) (j : ℕ) (hj : j ≤ D) :
      VanishingAt (N ∘ σ) (τ ∘ σ) j v ↔ VanishingAt N τ j v := by
    refine ⟨fun hsub => ?_, fun h => h.comp_tendsto hs⟩
    have hx' := real_frequency_limit (hx v j hj) ((hr v j hj).mp hsub.isBigO)
    have he : (x v j).toReal = 0 := tendsto_nhds_unique (hx'.comp hs) hsub.tendsto_div_nhds_zero
    rw [he] at hx'
    exact Asymptotics.isLittleO_of_tendsto'
      ((eventually_pow_ne_zero hN j).mono fun _ hn hz => (hn hz).elim) hx'
  refine ⟨?_, ?_, h.degree_le, ?_, fun i => (h.limit i).comp hs,
    fun i hi => (h.movingDiverges i hi).comp hs, h.independent,
    fun a ha c hc hn => (h.separates a ha c hc hn).comp hs⟩
  · intro j hj
    obtain ⟨r, hr', hb⟩ := h.boundedPrefix j hj
    exact ⟨r, hr', fun v => (hb v).trans (hr v j hj).symm⟩
  · intro j hj hjD
    obtain ⟨r, hr', hb⟩ := h.vanishingPrefix j hj hjD
    exact ⟨r, hr', fun v => (hb v).trans (ho v j hjD).symm⟩
  · exact fun i j hj => (hr _ j hj).trans (h.leastDegree i j hj)

/-- Finitely many subsequence extractions can be made jointly when each
condition persists under further subsequences. -/
private theorem extract_finitely {ι : Type*} (S : Finset ι)
    (P : ι → (ℕ → ℕ) → Prop)
    (hstable : ∀ i σ ψ, StrictMono ψ → P i σ → P i (σ ∘ ψ))
    (hex : ∀ i (σ : ℕ → ℕ), StrictMono σ → ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ P i (σ ∘ ψ))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ ψ, StrictMono ψ ∧ ∀ i ∈ S, P i (σ ∘ ψ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨ψ, hψ, hall⟩ := ih
    obtain ⟨ξ, hξ, hi⟩ := hex i (σ ∘ ψ) (hσ.comp hψ)
    refine ⟨ψ ∘ ξ, hψ.comp hξ, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · exact hstable k (σ ∘ ψ) ξ hξ (hall k hk)

private theorem approx_subsequence {v : Phase} {N : ℕ → Positive} {χ : ModelCharacter}
    {t : ℕ → ℝ} (h : IsFixedCharacterApproximation v N χ t)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    IsFixedCharacterApproximation v (N ∘ σ) χ (t ∘ σ) := by
  obtain ⟨hN, C, hC⟩ := h
  exact ⟨hN.comp hσ.tendsto_atTop, C, hσ.tendsto_atTop.eventually hC⟩

private theorem residual_subsequence {l : ℕ} {N : ℕ → Positive} {g : ℕ → Fin l → Phase}
    (h : ResidualRows N g) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ResidualRows (N ∘ σ) (g ∘ σ) := by
  intro i
  obtain ⟨hc, C, hC⟩ := h i
  exact ⟨fun p hp => (hc p hp).comp hσ.tendsto_atTop, C, fun j => hC (σ j)⟩

private theorem extract_fixed_vector {b : ℕ} (N : ℕ → Positive)
    (v : Fin b → Phase) (χ : Fin b → ModelCharacter) (t : ℕ → Fin b → ℝ) (T : Fin b → ℝ)
    (ha : ∀ i, IsFixedCharacterApproximation (v i) N (χ i) (fun j => t j i))
    (ht : ∀ i, Tendsto (fun j => t j i) atTop (𝓝 (T i))) :
    ∃ (σ : ℕ → ℕ) (w : Fin b → Phase) (η : Fin b → Circle), StrictMono σ ∧
      (∀ i, IsExactPretence (v i) (χ i) (w i) (T i)) ∧
      (∀ i, Tendsto (fun j => fixedPhaseCentre (w i) (T i) (N (σ j))) atTop (𝓝 (η i))) := by
  classical
  let P (i : Fin b) (σ : ℕ → ℕ) :=
    ∃ (w : Phase) (η : Circle), IsExactPretence (v i) (χ i) w (T i) ∧
      Tendsto (fun j => fixedPhaseCentre w (T i) (N (σ j))) atTop (𝓝 η)
  have hs : ∀ i σ ψ, StrictMono ψ → P i σ → P i (σ ∘ ψ) := by
    rintro i σ ψ hψ ⟨w, η, hw, hη⟩
    exact ⟨w, η, hw, hη.comp hψ.tendsto_atTop⟩
  have he : ∀ i (σ : ℕ → ℕ), StrictMono σ → ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ P i (σ ∘ ψ) := by
    intro i σ hσ
    obtain ⟨w, η, ψ, hψ, hw, hη⟩ := extractFixedPrimeData (v i) (N ∘ σ) (χ i)
      ((fun j => t j i) ∘ σ) (T i) (approx_subsequence (ha i) σ hσ)
      ((ht i).comp hσ.tendsto_atTop)
    exact ⟨ψ, hψ, w, η, hw, hη⟩
  obtain ⟨σ, hσ, hall⟩ := extract_finitely Finset.univ P hs he id strictMono_id
  have h i : P i σ := hall i (Finset.mem_univ i)
  choose w η hw hη using h
  exact ⟨σ, w, η, hσ, hw, hη⟩

private theorem extract_moving_vector {l : ℕ} (N : ℕ → Positive)
    (v : Fin l → Phase) (χ : Fin l → ModelCharacter) (t : ℕ → Fin l → ℝ)
    (ha : ∀ i, IsFixedCharacterApproximation (v i) N (χ i) (fun j => t j i)) :
    ∃ (σ : ℕ → ℕ) (w : Fin l → Phase), StrictMono σ ∧
      (∀ i, AdmissiblePhase (w i)) ∧
      (∀ i (p : Nat.Primes), Tendsto
        (fun j => v i p.val / (characterStar (χ i) p.val * twist (t (σ j) i) p.val))
        atTop (𝓝 (w i p.val))) ∧
      ResidualRows (N ∘ σ)
        (fun j i => movingResidual (v i) (χ i) (w i) (fun n => t (σ n) i) j) := by
  classical
  let P (i : Fin l) (σ : ℕ → ℕ) :=
    ∃ w : Phase, AdmissiblePhase w ∧
      (∀ p : Nat.Primes, Tendsto
        (fun j => v i p.val / (characterStar (χ i) p.val * twist (t (σ j) i) p.val))
        atTop (𝓝 (w p.val))) ∧
      ShiftLimits.Phase.PrimeConvergence
        (movingResidual (v i) (χ i) w (fun n => t (σ n) i)) ∧
      ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N (σ j) : ℕ))
        (movingResidual (v i) (χ i) w (fun n => t (σ n) i))
  have hs : ∀ i σ ψ, StrictMono ψ → P i σ → P i (σ ∘ ψ) := by
    rintro i σ ψ hψ ⟨w, hw, hlim, hc, C, hC⟩
    exact ⟨w, hw, fun p => (hlim p).comp hψ.tendsto_atTop,
      fun p hp => (hc p hp).comp hψ.tendsto_atTop, C, fun j => hC (ψ j)⟩
  have he : ∀ i (σ : ℕ → ℕ), StrictMono σ → ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ P i (σ ∘ ψ) := by
    intro i σ hσ
    obtain ⟨w, _, ψ, hψ, hw, hlim, hrow, _⟩ := extractPrimeRatios (v i) (N ∘ σ) (χ i)
      ((fun j => t j i) ∘ σ) (approx_subsequence (ha i) σ hσ)
    exact ⟨ψ, hψ, w, hw, hlim, hrow.2.2⟩
  obtain ⟨σ, hσ, hall⟩ := extract_finitely Finset.univ P hs he id strictMono_id
  have h i : P i σ := hall i (Finset.mem_univ i)
  choose w hw hlim hc hd using h
  exact ⟨σ, w, hσ, hw, hlim, fun i => ⟨hc i, hd i⟩⟩

private theorem fixed_ratio_limit {v : Phase} {χ : ModelCharacter} {w : Phase} {t : ℝ}
    {τ : ℕ → ℝ} (h : IsExactPretence v χ w t) (hτ : Tendsto τ atTop (𝓝 t)) (p : ℕ) :
    Tendsto (fun j => v p / (characterStar χ p * twist (τ j) p)) atTop (𝓝 (w p)) := by
  have hc : Continuous (fun u : ℝ => v p /
      (characterStar χ p * Circle.exp (u * Real.log (p : ℝ)))) :=
    continuous_const.div' (continuous_const.mul (Circle.exp.continuous.comp
      (continuous_id.mul continuous_const)))
  have he : v p / (characterStar χ p * twist t p) = w p := by
    have hv : v p = characterStar χ p * w p * twist t p := congrArg (fun f : Phase => f p) h.2
    rw [hv, mul_right_comm, mul_comm (_ * _) (w p), mul_div_cancel_right]
  rw [← he]
  exact hc.continuousAt.tendsto.comp hτ

private theorem moving_degree {s b l D : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {N : ℕ → ℝ} {τ : Frequency L} {B : Basis (Fin (b + l)) ℤ L}
    {d : Fin (b + l) → ℕ} {β : Fin (b + l) → ℝ} (hr : b ≤ b + l)
    (ha : IsAdaptedFrequencyBasis N τ D B d β)
    (hp : ∀ v : L, v.val ∈ basisPrefix B b hr ↔ BoundedAt N τ 0 v) :
    (∀ i : Fin b, d (Fin.castAdd l i) = 0) ∧ (∀ i : Fin l, 0 < d (Fin.natAdd b i)) := by
  constructor
  · intro i
    exact Nat.eq_zero_of_le_zero ((ha.leastDegree _ _ (Nat.zero_le _)).mp
      ((hp _).mp (basis_mem_prefix B hr _ i.isLt)))
  · intro i
    by_contra! hz
    have hmem := (hp _).mpr ((ha.leastDegree (Fin.natAdd b i) 0 (Nat.zero_le _)).mpr hz)
    have he := coord_eq_zero_of_mem_prefix
      (show b ≤ (Fin.natAdd b i).val by simp) hmem
    simp [Basis.coord_apply] at he

private theorem extract_arithmetic (s m D : ℕ) {L : Submodule ℤ (ExponentVector s)}
    (f : Fin s → Phase) (basis : Basis (Fin m) ℤ L) (N : ℕ → Positive) (τ : Frequency L)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hχ : ∀ i, ∃ χ, IsFixedCharacterApproximation (phaseCharacter f (basis i).val) N χ
      (fun j => τ j (basis i)))
    (hD : ∀ i, BoundedAt (fun j => ((N j : ℕ) : ℝ)) τ D (basis i)) :
    ∃ (σ : ℕ → ℕ) (b l : ℕ) (a : JointModelData s b l)
      (hL : a.lattice = L),
      StrictMono σ ∧ Extracted D f a (N ∘ σ) (hL ▸ (τ ∘ σ)) := by
  classical
  let U (j : ℕ) := ((N j : ℕ) : ℝ)
  have hU : Tendsto U atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  obtain ⟨σ, x, r, B, d, β, hσ, hx, hB⟩ :=
    separateFrequencyScales U τ hU (height_on_lattice basis U τ hD)
  obtain ⟨b, hb, hp⟩ := hB.boundedPrefix 0 (Nat.zero_le _)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨hfixed, hmoving⟩ := moving_degree hb hB hp
  let degree (i : Fin l) : Positive := ⟨d (Fin.natAdd b i), hmoving i⟩
  let t (i : Fin b) := β (Fin.castAdd l i)
  have hdegree : Fin.append (0 : Fin b → ℕ) (fun i => (degree i : ℕ)) = d := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left, hfixed]
      rfl
    · rw [Fin.append_right]
      rfl
  have hbeta : Fin.append t (fun i => β (Fin.natAdd b i)) = β := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  let v (i : Fin (b + l)) := phaseCharacter f (B i).val
  have hex (k : Fin (b + l)) := approximate_on_lattice f basis N τ hN hχ (B k)
  choose χ hχ' using hex
  have ht (i : Fin b) : Tendsto (fun j => τ (σ j) (B (Fin.castAdd l i))) atTop (𝓝 (t i)) := by
    have hh := hB.limit (Fin.castAdd l i)
    rw [hfixed i] at hh
    change Tendsto (fun j => τ (σ j) (B (Fin.castAdd l i)) / U (σ j) ^ 0) _ _ at hh
    simpa only [pow_zero, div_one] using hh
  obtain ⟨ψ, wF, η, hψ, hwF, hη⟩ := extract_fixed_vector (N ∘ σ)
    (fun i => v (Fin.castAdd l i)) (fun i => χ (Fin.castAdd l i))
    (fun j i => τ (σ j) (B (Fin.castAdd l i))) t
    (fun i => approx_subsequence (hχ' _) σ hσ) ht
  let σF := σ ∘ ψ
  have hσF : StrictMono σF := hσ.comp hψ
  obtain ⟨ξ, wM, hξ, hwM, hlim, hrows⟩ := extract_moving_vector (N ∘ σF)
    (fun i => v (Fin.natAdd b i)) (fun i => χ (Fin.natAdd b i))
    (fun j i => τ (σF j) (B (Fin.natAdd b i)))
    (fun i => approx_subsequence (hχ' _) σF hσF)
  let w := Fin.append wF wM
  let g (j : ℕ) (i : Fin l) := movingResidual (v (Fin.natAdd b i)) (χ (Fin.natAdd b i))
    (wM i) (fun n => τ (σF (ξ n)) (B (Fin.natAdd b i))) j
  obtain ⟨ρ, ζ, hζ, hρ⟩ := probabilityMeasureSubsequence
    (fun j => singleSiteLaw (N (σF (ξ j))) (g j))
  let θ := (σF ∘ ξ) ∘ ζ
  have hθ : StrictMono θ := (hσF.comp hξ).comp hζ
  let a : JointModelData s b l := ⟨L, B, χ, w, t, η, degree, fun i => β (Fin.natAdd b i), ρ⟩
  refine ⟨θ, b, l, a, rfl, hθ, ?_⟩
  have hpres := adapted_subsequence hB (hU.comp hσ.tendsto_atTop) x hx
    ((ψ ∘ ξ) ∘ ζ) ((hψ.comp hξ).comp hζ)
  refine ⟨?_, fun k => approx_subsequence (hχ' k) θ hθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsAdaptedFrequencyBasis (U ∘ θ) (τ ∘ θ) D B _ _
    rw [hdegree, hbeta]
    exact hpres
  · intro i
    simpa only [a, w, Fin.append_left] using hwF i
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [a, w, Fin.append_left] using (hwF i).1
    · simpa only [a, w, Fin.append_right] using hwM i
  · intro k p
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have ht' := (ht i).comp (((hψ.comp hξ).comp hζ).tendsto_atTop)
      simpa only [a, w, v, θ, σF, Function.comp_apply, Fin.append_left] using fixed_ratio_limit (hwF i) ht' p.val
    · rw [show a.w (Fin.natAdd b i) = wM i from Fin.append_right _ _ _]
      exact (hlim i p).comp hζ.tendsto_atTop
  · apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun j => fixedPhaseCentre (w (Fin.castAdd l i)) (t i) (N (θ j))) _ _
    rw [show w (Fin.castAdd l i) = wF i from Fin.append_left _ _ _]
    exact (hη i).comp (hξ.comp hζ).tendsto_atTop
  · have hg : ProjectedWordSpec.residual f a (fun j i => τ (θ j) (B (Fin.natAdd b i))) =
        g ∘ ζ := by
      funext j i
      change movingResidual (v (Fin.natAdd b i)) (χ (Fin.natAdd b i)) (w (Fin.natAdd b i))
        (fun n => τ (θ n) (B (Fin.natAdd b i))) j = g (ζ j) i
      rw [show w (Fin.natAdd b i) = wM i from Fin.append_right _ _ _]
      rfl
    change ResidualRows (N ∘ θ)
      (ProjectedWordSpec.residual f a fun j i => τ (θ j) (B (Fin.natAdd b i)))
    rw [hg]
    exact residual_subsequence hrows ζ hζ
  · change Tendsto (fun j => singleSiteLaw (N (θ j))
      (ProjectedWordSpec.residual f a (fun j i => τ (θ j) (B (Fin.natAdd b i))) j)) _ _
    have hg (j : ℕ) : ProjectedWordSpec.residual f a
        (fun j i => τ (θ j) (B (Fin.natAdd b i))) j = g (ζ j) := by
      funext i
      change movingResidual (v (Fin.natAdd b i)) (χ (Fin.natAdd b i)) (w (Fin.natAdd b i))
        (fun n => τ (θ n) (B (Fin.natAdd b i))) j = g (ζ j) i
      rw [show w (Fin.natAdd b i) = wM i from Fin.append_right _ _ _]
      rfl
    simp_rw [hg]
    exact hρ

private theorem unnormalized_model {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : Extracted D f a N τ) : IsUnnormalizedJointModel a := by
  obtain ⟨ha, _, _, hw, _, hη, hg, hρ⟩ := h
  refine ⟨hw, ⟨N, hN, hη⟩, ?_, ComplexShiftLimits.commonPartition _ _ _ hN hg _ hρ⟩
  intro d
  let e (i : {i : Fin l // a.degree i = d ∧ a.β i ≠ 0}) :
      {k : Fin (b + l) //
        Fin.append (0 : Fin b → ℕ) (fun i => (a.degree i : ℕ)) k = (d : ℕ) ∧
          Fin.append a.t a.β k ≠ 0} :=
    ⟨Fin.natAdd b i.val, by simpa only [Fin.append_right, i.property.1] using i.property⟩
  have he : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    exact Fin.natAdd_injective l b (congrArg Subtype.val h)
  simpa only [Function.comp_def, e, Fin.append_right] using
    (ha.independent (d : ℕ) d.property).comp e he

open ShiftLimits.ProcessSpec (iid pairPaths firstProcessMarginal secondProcessMarginal Stationary)
open EntropySpec (processEntropy)
open private map_comp stationary_map continuous_translate continuous_expand continuous_collect continuous_pairPaths
  markedEmpiricalLaw_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

private theorem map_empirical {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (a : Path E) (N : Positive) (f : E → F) (hf : Measurable f) :
    (markedEmpiricalLaw a N).map (fun x => (x.1, x.2.1, f ∘ x.2.2)) =
      markedEmpiricalLaw (f ∘ a) N := by
  simp only [ComplexShiftLimits.markedEmpiricalLaw, ShiftSpec.markedEmpiricalLaw]
  rw [map_comp _ (measurable_of_countable _)]
  · rfl
  · exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun h => hf.comp ((measurable_pi_apply h).comp
        (measurable_snd.comp measurable_snd))))

private abbrev ArchAlphabet (b l : ℕ) := Fin b ⊕ Fin l → Circle

private abbrev ArchInput {s b l : ℕ} (a : JointModelData s b l) :=
  ProfiniteInt × ℝ × JointLowerAngles a

private def archInputLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProbabilityMeasure (ArchInput a) :=
  ProbabilityMeasure.prod (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)
    (unitIntervalUniform.prod (jointLowerAngleLaw a))

private def archSample {s b l : ℕ} (a : JointModelData s b l) (x : ArchInput a) :
    ProfiniteInt × ℝ × Path (ArchAlphabet b l) :=
  (x.1, x.2.1, fun h => Sum.elim
    (fun i => fixedPhasePath (a.t i) (a.η i) x.2.1 h)
    (fun i => polynomialPhasePath (a.degree i) (a.β i) x.2.1 (x.2.2 i) h))

private theorem measurable_archSample {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (archSample a) := by
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun i => ?_))
  cases i with
  | inl i =>
    change Measurable (fun x : ArchInput a => fixedPhasePath (a.t i) (a.η i) x.2.1 h)
    exact (measurable_pi_apply h).comp ((measurable_fixedPhasePath _ _).comp measurable_snd.fst)
  | inr i =>
    change Measurable (fun x : ArchInput a =>
      polynomialPhasePath (a.degree i) (a.β i) x.2.1 (x.2.2 i) h)
    exact (measurable_pi_apply h).comp
      ((measurable_polynomialPhasePath _ _).comp (measurable_snd.fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd)))

private theorem archInputLaw_eq {s b l : ℕ} (a : JointModelData s b l) :
    archInputLaw a = (JointTaylorSpec.inputLaw a.degree).map
      (fun x => (x.1.1, x.1.2, fun i j => x.2 ⟨i, j⟩)) := by
  let curry (θ : JointTaylorSpec.LowerIndex a.degree → ℝ) : JointLowerAngles a :=
    fun i j => θ ⟨i, j⟩
  have hmc : Measurable curry := measurable_pi_iff.mpr fun _ =>
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hpi : (Measure.pi (fun _ : JointTaylorSpec.LowerIndex a.degree =>
      (uniformAngle : Measure ℝ))).map curry = (jointLowerAngleLaw a : Measure _) := by
    change _ = Measure.pi (fun i => Measure.pi
      (fun _ : Fin (a.degree i : ℕ) => (uniformAngle : Measure ℝ)))
    have h := Measure.infinitePi_map_piCurry (κ := fun i : Fin l => Fin (a.degree i : ℕ))
      (fun _ _ => (uniformAngle : Measure ℝ))
    simp only [Measure.infinitePi_eq_pi, MeasurableEquiv.coe_piCurry] at h
    exact h
  have hu : ResidueSamplingSpec.positionMeasure = (unitIntervalUniform : Measure ℝ) := by
    exact restrict_Ioo_eq_restrict_Icc.symm
  let A := (residueHaar.prod (unitIntervalUniform : Measure ℝ))
  let Θ := Measure.pi (fun _ : JointTaylorSpec.LowerIndex a.degree => (uniformAngle : Measure ℝ))
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable (fun x : (ProfiniteInt × ℝ) ×
      (JointTaylorSpec.LowerIndex a.degree → ℝ) => (x.1.1, x.1.2, curry x.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (hmc.comp measurable_snd))
  rw [ProbabilityMeasure.toMeasure_map]
  change residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod _) =
    ((residueHaar.prod ResidueSamplingSpec.positionMeasure).prod Θ).map _
  rw [hu, ← hpi]
  change _ = (A.prod Θ).map (MeasurableEquiv.prodAssoc ∘ Prod.map id curry)
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (measurable_id.prodMap hmc),
    ← Measure.map_prod_map _ _ measurable_id hmc, Measure.map_id]
  exact (measurePreserving_prodAssoc residueHaar _ _).map_eq.symm

private theorem archLimit_eq {s b l : ℕ} (a : JointModelData s b l) :
    JointTaylorSpec.limitLaw a.degree a.β a.t a.η = (archInputLaw a).map (archSample a) := by
  rw [archInputLaw_eq, map_comp _ (by fun_prop) (measurable_archSample a)]
  rfl

private theorem taylor_from_extraction {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (he : Extracted D f a N τ) :
    IsMarkedShiftLimitAlong (fun j => JointTaylorSpec.row a.t
      (fun i => τ j (a.basis (Fin.natAdd b i)))
      (fun i => centreRotation (a.w (Fin.castAdd l i)) (N j : ℕ))
      (fun i => centreRotation (a.w (Fin.natAdd b i)) (N j : ℕ))) N
      ((archInputLaw a).map (archSample a)) := by
  obtain ⟨ha, _, _, _, _, hη, _, _⟩ := he
  rw [← archLimit_eq]
  apply jointTaylor D N a.degree a.β _ a.t _ a.η _ hN
  · intro i
    simpa only [Fin.append_right] using ha.degree_le (Fin.natAdd b i)
  · intro i
    have hp : 0 < Fin.append (0 : Fin b → ℕ) (fun i => (a.degree i : ℕ)) (Fin.natAdd b i) := by
      rw [Fin.append_right]
      exact (a.degree i).property
    refine ⟨?_, ?_⟩
    · simpa only [Fin.append_right] using ha.movingDiverges (Fin.natAdd b i) hp
    · have hl := ha.limit (Fin.natAdd b i)
      change Tendsto (fun j => τ j (a.basis (Fin.natAdd b i)) /
        ((N j : ℕ) : ℝ) ^ Fin.append (0 : Fin b → ℕ) (fun i => (a.degree i : ℕ))
          (Fin.natAdd b i)) _ _ at hl
      rwa [Fin.append_right, Fin.append_right] at hl
  · intro k hk e hne hzero
    let e' := Fin.append (0 : Fin b → ℤ) e
    have hz (i) : Fin.append (0 : Fin b → ℕ) (fun i => (a.degree i : ℕ)) i ≤ k → e' i = 0 := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [e', Fin.append_left]
      · simpa only [e', Fin.append_right] using hzero i
    have hne' : ∃ i, e' i ≠ 0 := by
      by_contra! hz'
      apply hne
      funext i
      simpa only [e', Fin.append_right, Pi.zero_apply] using hz' (Fin.natAdd b i)
    simpa only [Fin.sum_univ_add, e', Fin.append_left, Fin.append_right, Pi.zero_apply,
      Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] using ha.separates k hk e' hz hne'
  · exact tendsto_pi_nhds.mp hη

private theorem residual_iid {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (he : Extracted D f a N τ) :
    IsShiftLimitAlong (fun j => jointRow
      (fun i n => ProjectedWordSpec.residual f a (fun j i => τ j (a.basis (Fin.natAdd b i))) j i n.val)) N
      (iid a.ρ) := by
  obtain ⟨_, _, _, _, _, _, hg, hρ⟩ := he
  apply PhaseRows.shiftLimitOfMarginal _ _ _ hN (fun i => (hg i).1) (fun i => (hg i).2)
  convert hρ using 1
  funext j
  unfold ShiftLimits.ProcessSpec.marginal ShiftSpec.empiricalLaw ShiftLimits.ProcessSpec.empiricalLaw
    singleSiteLaw
  rw [map_comp _ (measurable_of_countable _) (measurable_pi_apply _)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  have hz : ∀ᵐ n ∂(uniformPrefix (N j) : Measure ℕ), n ∈ Set.Icc 1 (N j : ℕ) := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N j : ℕ)), _
    unfold ProbabilityTheory.uniformOn
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc :
      MeasurableSet (Set.Icc 1 (N j : ℕ)))) _
  filter_upwards [hz] with n hn
  have hp : 0 < (n : ℤ) := by exact_mod_cast (show 0 < n from hn.1)
  funext i
  simp [Function.comp_apply, ShiftLimits.ProcessSpec.shiftedRow, ShiftSpec.jointRow,
    ShiftLimits.ProcessSpec.jointPath, ShiftSpec.extend, Nat.ne_of_gt (show 0 < n from hn.1)]

open BackgroundJoiningSpec (Marks expand collect expandedLaw expandedEmpiricalLaw)

private def backgroundPath {F : Type*} (x : ProfiniteInt × ℝ × Path F) : Path (F × Marks) :=
  fun h => (x.2.2 h, translate h x.1, Set.projIcc 0 1 (by norm_num) x.2.1)

private theorem continuous_backgroundPath {F : Type*} [TopologicalSpace F] :
    Continuous (backgroundPath (F := F)) :=
  continuous_pi fun h => ((continuous_apply h).comp continuous_snd.snd).prodMk
    ((continuous_translate h).comp continuous_fst |>.prodMk
      (continuous_projIcc.comp continuous_snd.fst))

private theorem expanded_background_map {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [PolishSpace E] [PolishSpace F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    (μ : MarkedLaw (E × F)) :
    secondProcessMarginal (expandedLaw μ) =
      μ.map (fun x => backgroundPath (x.1, x.2.1, fun h => (x.2.2 h).2)) := by
  unfold secondProcessMarginal BackgroundJoiningSpec.expandedLaw
  rw [map_comp _ continuous_expand.measurable (by
    exact measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_pi_apply h))]
  rfl

private theorem background_empirical {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [PolishSpace E] [PolishSpace F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    (e : Path E) (f : Path F) (N : Positive) :
    secondProcessMarginal (expandedEmpiricalLaw (pairPaths e f) N) =
      (markedEmpiricalLaw f N).map backgroundPath := by
  rw [BackgroundJoiningSpec.expandedEmpiricalLaw, expanded_background_map]
  have h := map_empirical (pairPaths e f) N Prod.snd measurable_snd
  change _ = (ShiftSpec.markedEmpiricalLaw f N).map backgroundPath
  rw [← show (ShiftSpec.markedEmpiricalLaw (pairPaths e f) N).map
      (fun x => (x.1, x.2.1, Prod.snd ∘ x.2.2)) = ShiftSpec.markedEmpiricalLaw f N from h]
  have hm : Measurable (fun x : ProfiniteInt × ℝ × Path (E × F) =>
      (x.1, x.2.1, Prod.snd ∘ x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_pi_iff.mpr fun h => measurable_snd.comp ((measurable_pi_apply h).comp measurable_snd.snd)))
  rw [map_comp _ hm continuous_backgroundPath.measurable]
  rfl

private theorem arch_marginal_entropy {s b l : ℕ} (a : JointModelData s b l)
    (i : Fin b ⊕ Fin l) :
    processEntropy (processMarginal i (((archInputLaw a).map (archSample a)).map
      (fun x => x.2.2))) = 0 := by
  let A := unitIntervalUniform.prod (jointLowerAngleLaw a)
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  have he : ((archInputLaw a).map Prod.snd) = A :=
    ProbabilityMeasure.map_snd_prod R A
  change processEntropy ((((archInputLaw a).map (archSample a)).map
    (fun x => x.2.2)).map (fun x h => x h i)) = 0
  have hm : Measurable (fun x : Path (ArchAlphabet b l) => fun j => x j i) :=
    measurable_pi_iff.mpr fun h => (measurable_pi_apply i).comp (measurable_pi_apply h)
  rw [map_comp _ (measurable_archSample a) measurable_snd.snd,
    map_comp _ (measurable_snd.snd.comp (measurable_archSample a)) hm]
  cases i with
  | inl i =>
    have hf := measurable_fixedPhasePath (a.t i) (a.η i)
    change processEntropy ((archInputLaw a).map
      ((fixedPhasePath (a.t i) (a.η i) ∘ Prod.fst) ∘ Prod.snd)) = 0
    rw [← map_comp _ measurable_snd (hf.comp measurable_fst), he,
      ← map_comp _ measurable_fst hf, ProbabilityMeasure.map_fst_prod]
    exact fixedPhaseEntropyZero _ _
  | inr i =>
    let proj : (ℝ × JointLowerAngles a) → ℝ × (Fin (a.degree i : ℕ) → ℝ) :=
      Prod.map id (fun θ => θ i)
    let F : ℝ × (Fin (a.degree i : ℕ) → ℝ) → Path Circle :=
      fun x => polynomialPhasePath (a.degree i) (a.β i) x.1 x.2
    have hF : Measurable F := measurable_polynomialPhasePath _ _
    have hproj : Measurable proj := measurable_id.prodMap (measurable_pi_apply i)
    have hθ : (jointLowerAngleLaw a).map (fun θ => θ i) = lowerAngleLaw (a.degree i) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      let M (k : Fin l) : Measure (Fin (a.degree k : ℕ) → ℝ) :=
        (lowerAngleLaw (a.degree k)).toMeasure
      let (k : Fin l) : IsProbabilityMeasure (M k) := (lowerAngleLaw (a.degree k)).prop
      change (Measure.pi M).map (Function.eval i) = M i
      simpa using Measure.pi_map_eval M i
    have hid : unitIntervalUniform.map id = unitIntervalUniform := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [ProbabilityMeasure.toMeasure_map]
    have hA : A.map proj = polynomialInputLaw (a.degree i) := by
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (measurable_pi_apply i), hid, hθ]
      rfl
    change processEntropy ((archInputLaw a).map ((F ∘ proj) ∘ Prod.snd)) = 0
    rw [← map_comp _ measurable_snd (hF.comp hproj), he, ← map_comp _ hproj hF, hA]
    exact polynomialPhaseEntropyZero _ _

private theorem background_entropy {s b l : ℕ} (a : JointModelData s b l)
    (N : ℕ → Positive) (p : ℕ → Path (ArchAlphabet b l))
    (hp : IsMarkedShiftLimitAlong p N ((archInputLaw a).map (archSample a))) :
    processEntropy (((archInputLaw a).map (archSample a)).map backgroundPath) = 0 := by
  let μ := (archInputLaw a).map (archSample a)
  let bind (x : ProfiniteInt × ℝ × Path (ArchAlphabet b l)) :=
    (x.1, x.2.1, fun h => ((1 : Circle), x.2.2 h))
  have hb : Continuous bind :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun h => continuous_const.prodMk ((continuous_apply h).comp continuous_snd.snd)))
  let p' := fun j => pairPaths (fun _ : ℤ => (1 : Circle)) (p j)
  have hp' : IsMarkedShiftLimitAlong p' N (μ.map bind) := by
    refine ⟨hp.1, ?_⟩
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp.2 hb
    convert hh using 1
    funext j
    exact (map_empirical (p j) (N j) (fun x => ((1 : Circle), x))
      (measurable_const.prodMk measurable_id)).symm
  let ρ := secondProcessMarginal (expandedLaw (μ.map bind))
  have hρ : ρ = μ.map backgroundPath := by
    unfold ρ
    rw [expanded_background_map, map_comp _ hb.measurable (by
      exact continuous_backgroundPath.measurable.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          (measurable_pi_iff.mpr fun h => measurable_snd.comp
            ((measurable_pi_apply h).comp measurable_snd.snd)))))]
    rfl
  have hstat := (BackgroundJoining.expandedStationary p' N (μ.map bind) hp').1
  have hs : Stationary ρ := stationary_map _ hstat _
    (measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_pi_apply h))
    (fun _ => rfl)
  have hfirst : firstProcessMarginal ρ = μ.map (fun x => x.2.2) := by
    unfold firstProcessMarginal
    have hm : Measurable (fun x : Path (ArchAlphabet b l × Marks) => fun j => (x j).1) :=
      measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_pi_apply h)
    rw [hρ, map_comp _ continuous_backgroundPath.measurable hm]
    rfl
  rw [← hρ]
  apply BackgroundJoining.backgroundEntropyZero p' N (μ.map bind) hp'
  have hs' : Stationary (firstProcessMarginal ρ) := stationary_map ρ hs _
    (measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_pi_apply h))
    (fun _ => rfl)
  apply processEntropyJoiningZero _ hs'
  rw [hfirst]
  exact arch_marginal_entropy a

private abbrev JointAlphabet (b l : ℕ) := NoiseSpec.Torus l × ArchAlphabet b l

private def pairSample {s b l : ℕ} (a : JointModelData s b l)
    (x : ArchInput a × Path (NoiseSpec.Torus l)) :
    ProfiniteInt × ℝ × Path (JointAlphabet b l) :=
  (x.1.1, x.1.2.1, pairPaths x.2 (archSample a x.1).2.2)

private theorem measurable_pairSample {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (pairSample a) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (continuous_pairPaths.measurable.comp (measurable_snd.prodMk
      (measurable_snd.snd.comp ((measurable_archSample a).comp measurable_fst)))))

private theorem position_ae {s b l : ℕ} (a : JointModelData s b l) :
    ∀ᵐ x : ArchInput a ∂(archInputLaw a : Measure (ArchInput a)), x.2.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hu : ∀ᵐ u ∂(unitIntervalUniform : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 := by
    change ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h =>
      ⟨h.1.le, h.2.le⟩
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae hu)

private theorem independent_limits {s b l : ℕ} (a : JointModelData s b l)
    (N : ℕ → Positive) (g : ℕ → Path (NoiseSpec.Torus l)) (p : ℕ → Path (ArchAlphabet b l))
    (hg : IsShiftLimitAlong g N (iid a.ρ))
    (hp : IsMarkedShiftLimitAlong p N ((archInputLaw a).map (archSample a))) :
    haveI : BorelSpace (JointAlphabet b l) := Prod.borelSpace
    IsMarkedShiftLimitAlong (fun j => pairPaths (g j) (p j)) N
      (((archInputLaw a).prod (iid a.ρ)).map (pairSample a)) := by
  let : BorelSpace (JointAlphabet b l) := Prod.borelSpace
  let : BorelSpace Marks := Prod.borelSpace
  let : BorelSpace (ArchAlphabet b l × Marks) := Prod.borelSpace
  let : BorelSpace (Path (ArchAlphabet b l × Marks)) := Pi.borelSpace
  let μ := (archInputLaw a).map (archSample a)
  let ρ := μ.map backgroundPath
  have hbg : Tendsto (fun j =>
      secondProcessMarginal (expandedEmpiricalLaw (pairPaths (g j) (p j)) (N j)))
      atTop (𝓝 ρ) := by
    simp_rw [background_empirical]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp.2 continuous_backgroundPath
  have hg' : Tendsto (fun j =>
      firstProcessMarginal (expandedEmpiricalLaw (pairPaths (g j) (p j)) (N j)))
      atTop (𝓝 (iid a.ρ)) := by
    simp_rw [BackgroundJoining.firstExpandedEmpiricalLaw]
    exact hg.2
  have h := BackgroundJoining.iidConvergence (fun j => pairPaths (g j) (p j))
    N a.ρ ρ hp.1 hg' hbg (background_entropy a N p hp)
  have he : ((iid a.ρ).prod ρ).map (fun y => collect (pairPaths y.1 y.2)) =
      ((archInputLaw a).prod (iid a.ρ)).map (pairSample a) := by
    let F := backgroundPath ∘ archSample a
    have hF : Measurable F := continuous_backgroundPath.measurable.comp (measurable_archSample a)
    have hρ : ρ = (archInputLaw a).map F :=
      map_comp _ (measurable_archSample a) continuous_backgroundPath.measurable
    have hid : (iid a.ρ).map id = iid a.ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [ProbabilityMeasure.toMeasure_map]
    have hc : Measurable (fun y : Path (NoiseSpec.Torus l) × Path (ArchAlphabet b l × Marks) =>
        collect (pairPaths y.1 y.2)) :=
      (continuous_collect.comp continuous_pairPaths).measurable
    rw [hρ, ← hid, ProbabilityMeasure.map_prod_map _ _ measurable_id hF,
      map_comp _ (measurable_id.prodMap hF) hc, ← ProbabilityMeasure.prod_swap,
      map_comp _ measurable_swap (hc.comp (measurable_id.prodMap hF)), hid]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (position_ae a)] with x hx
    have hpos : ((Set.projIcc 0 1 (by norm_num) x.1.2.1 : unitInterval) : ℝ) = x.1.2.1 :=
      congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hx)
    have hz : translate 0 x.1.1 = x.1.1 := by
      change x.1.1 + (0 : ℤ) = _
      simp
    exact Prod.ext hz (Prod.ext hpos rfl)
  rw [← he]
  exact h

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

private theorem adjoin_local_vector {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (N : ℕ → Positive) (x : ℕ → ℕ → A)
    (μ : ProbabilityMeasure (A × ProfiniteInt))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ)) {m : ℕ} (χ : Fin m → ModelCharacter) (w : Fin m → Phase)
    (hw : ∀ i, AdmissiblePhase (w i)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun i h =>
        CentredLocalSpec.integerLocalFactor (χ i) (w i) (N j : ℕ) ((n : ℤ) + h))))
      atTop (𝓝 (μ.map (fun y => (y, fun i => localFactorPath (χ i) (w i) y.2)))) := by
  induction m with
  | zero =>
    let F (y : A × ProfiniteInt) : (A × ProfiniteInt) × (Fin 0 → Path Circle) :=
      (y, Fin.elim0)
    have hF : Continuous F := continuous_id.prodMk continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hF
    simp_rw [map_comp _ (measurable_of_countable _) hF.measurable] at h
    have hent (j : ℕ) : (F ∘ fun n : ℕ => (x j n, (n : ProfiniteInt))) =
        (fun n => ((x j n, (n : ProfiniteInt)), fun i h =>
          CentredLocalSpec.integerLocalFactor (χ i) (w i) (N j : ℕ) ((n : ℤ) + h))) := by
      funext n
      exact Prod.ext rfl (Subsingleton.elim _ _)
    have hlim : F = (fun y => (y, fun i => localFactorPath (χ i) (w i) y.2)) := by
      funext y
      exact Prod.ext rfl (Subsingleton.elim _ _)
    simp_rw [hent, hlim] at h
    exact h
  | succ m ih =>
    let F (y : (A × ProfiniteInt) × (Fin m → Path Circle)) :=
      ((y.1.1, y.2), y.1.2)
    have hF : Continuous F :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
    let L (y : A × ProfiniteInt) := (y, fun i : Fin m => localFactorPath (χ i.succ) (w i.succ) y.2)
    have hL : Measurable L := measurable_id.prodMk (measurable_pi_iff.mpr fun i =>
      (measurableLocalFactorPath _ _).comp measurable_snd)
    let x' (j n : ℕ) := (x j n, fun (i : Fin m) (h : ℤ) =>
      CentredLocalSpec.integerLocalFactor (χ i.succ) (w i.succ) (N j : ℕ) ((n : ℤ) + h))
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ih (χ ∘ Fin.succ) (w ∘ Fin.succ) (fun i => hw i.succ)) hF
    simp_rw [map_comp _ (measurable_of_countable _) hF.measurable] at hh
    have hh' : Tendsto (fun j => (uniformPrefix (N j)).map
        (fun n => (x' j n, (n : ProfiniteInt)))) atTop (𝓝 ((μ.map L).map F)) := hh
    have ha := CentredLocal.adjoinLocalFactor N x' ((μ.map L).map F) (χ 0) (w 0) (hw 0) hN hh'
    let H (y : ((A × (Fin m → Path Circle)) × ProfiniteInt) × Path Circle) :=
      ((y.1.1.1, y.1.2), Fin.cons (α := fun _ : Fin (m + 1) => Path Circle) y.2 y.1.1.2)
    have hH : Continuous H := by
      refine (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk (continuous_pi fun i => ?_)
      refine Fin.cases ?_ (fun k => ?_) i
      · exact continuous_snd
      · simp only [Fin.cons_succ]
        exact (continuous_apply k).comp continuous_fst.fst.snd
    let G (y : (A × (Fin m → Path Circle)) × ProfiniteInt) :=
      (y, localFactorPath (χ 0) (w 0) y.2)
    have hG : Measurable G :=
      measurable_id.prodMk ((measurableLocalFactorPath _ _).comp measurable_snd)
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ha hH
    change Tendsto _ _ (𝓝 ((((μ.map L).map F).map G).map H)) at ht
    simp_rw [map_comp _ (measurable_of_countable _) hH.measurable] at ht
    rw [map_comp _ hG hH.measurable, map_comp _ hF.measurable (hH.measurable.comp hG),
      map_comp _ hL ((hH.measurable.comp hG).comp hF.measurable)] at ht
    convert ht using 2
    · rename_i j
      apply congrArg ((uniformPrefix (N j)).map)
      funext n
      dsimp only [Function.comp_apply, H, x']
      refine Prod.ext rfl ?_
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · apply congrArg μ.map
      funext y
      dsimp only [Function.comp_apply, H, G, F, L]
      refine Prod.ext rfl ?_
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private def observationWord {b l : ℕ}
    (x : ((ℝ × Path (JointAlphabet b l)) × ProfiniteInt) × (Fin (b + l) → Path Circle)) :
    ProfiniteInt × ℝ × Path (NoiseSpec.Torus (b + l)) :=
  (x.1.2, x.1.1.1, fun h i => x.2 i h *
    Fin.append (fun k => (x.1.1.2 h).2 (.inl k)) (fun k => (x.1.1.2 h).2 (.inr k)) i *
    jointNoiseEmbedding b (x.1.1.2 h).1 i)

private theorem continuous_observationWord {b l : ℕ} :
    Continuous (observationWord (b := b) (l := l)) := by
  refine continuous_fst.snd.prodMk (continuous_fst.fst.fst.prodMk (continuous_pi fun h =>
    continuous_pi fun i => ?_))
  have hp : Continuous (fun x : ((ℝ × Path (JointAlphabet b l)) × ProfiniteInt) ×
      (Fin (b + l) → Path Circle) => x.1.1.2 h) :=
    (continuous_apply h).comp continuous_fst.fst.snd
  have hlocal (k : Fin (b + l)) : Continuous (fun x :
      ((ℝ × Path (JointAlphabet b l)) × ProfiniteInt) × (Fin (b + l) → Path Circle) =>
      x.2 k h) := (continuous_apply h).comp ((continuous_apply k).comp continuous_snd)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Fin.append_left, JointModelSpec.jointNoiseEmbedding,
      ComplexShiftLimits.jointNoiseEmbedding, Pi.one_apply]
    exact ((hlocal (Fin.castAdd l k)).mul
      ((continuous_apply (Sum.inl k : Fin b ⊕ Fin l)).comp hp.snd)).mul continuous_const
  · simp only [Fin.append_right, JointModelSpec.jointNoiseEmbedding,
      ComplexShiftLimits.jointNoiseEmbedding]
    exact ((hlocal (Fin.natAdd b k)).mul
      ((continuous_apply (Sum.inr k : Fin b ⊕ Fin l)).comp hp.snd)).mul
        ((continuous_apply k).comp hp.fst)

private theorem iid_embed {l b : ℕ} (ρ : ProbabilityMeasure (NoiseSpec.Torus l)) :
    (iid ρ).map (fun g h => jointNoiseEmbedding b (g h)) =
      iid (ρ.map (jointNoiseEmbedding b)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.infinitePi_map_pi _ (fun _ => measurableJointNoiseEmbedding b l)

private def unpackPair {b l : ℕ} (x : ProfiniteInt × ℝ × Path (JointAlphabet b l)) :
    (ℝ × Path (JointAlphabet b l)) × ProfiniteInt :=
  (x.2, x.1)

private def appendLocal {s b l : ℕ} (a : JointModelData s b l)
    (x : (ℝ × Path (JointAlphabet b l)) × ProfiniteInt) :=
  (x, fun i => localFactorPath (a.χ i) (a.w i) x.2)

private theorem measurable_appendLocal {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (appendLocal a) :=
  measurable_id.prodMk (measurable_pi_iff.mpr fun i =>
    (measurableLocalFactorPath (a.χ i) (a.w i)).comp measurable_snd)

private theorem model_law_eq {s b l : ℕ} (a : JointModelData s b l) :
    ((((archInputLaw a).prod (iid a.ρ)).map (pairSample a)).map unpackPair
      |>.map (appendLocal a) |>.map observationWord) = jointProjectedMarkedLaw a := by
  let J := (archInputLaw a).prod (iid a.ρ)
  have hU : Measurable (unpackPair (b := b) (l := l)) := measurable_swap
  let : BorelSpace (JointAlphabet b l) := Prod.borelSpace
  let : BorelSpace (Path (JointAlphabet b l)) := Pi.borelSpace
  have hO : Measurable (observationWord (b := b) (l := l)) := continuous_observationWord.measurable
  have hL := measurable_appendLocal a
  let E (g : Path (NoiseSpec.Torus l)) : Path (NoiseSpec.Torus (b + l)) :=
    fun h => jointNoiseEmbedding b (g h)
  have hE : Measurable E := measurable_pi_iff.mpr fun h =>
    (measurableJointNoiseEmbedding b l).comp (measurable_pi_apply h)
  let R : (ArchInput a × Path (NoiseSpec.Torus l)) → JointModelSample a :=
    MeasurableEquiv.prodAssoc ∘ Prod.map id E
  have hR : Measurable R := MeasurableEquiv.prodAssoc.measurable.comp (measurable_id.prodMap hE)
  have hM : J.map R = jointModelInputLaw a := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, J, ProbabilityMeasure.toMeasure_prod]
    rw [
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (measurable_id.prodMap hE), ← Measure.map_prod_map _ _ measurable_id hE, Measure.map_id]
    have he : Measure.map E (iid a.ρ : Measure _) =
        (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l)))) := by
      rw [← ProbabilityMeasure.toMeasure_map]
      exact congrArg ProbabilityMeasure.toMeasure (iid_embed (b := b) a.ρ)
    change Measure.map (⇑MeasurableEquiv.prodAssoc) ((archInputLaw a).toMeasure.prod
      (Measure.map E (iid a.ρ).toMeasure)) = _
    rw [he]
    exact (measurePreserving_prodAssoc residueHaar
      (unitIntervalUniform.toMeasure.prod (jointLowerAngleLaw a).toMeasure)
      (iid (jointNoiseLaw a)).toMeasure).map_eq
  rw [map_comp _ (measurable_pairSample a) hU, map_comp _ (hU.comp (measurable_pairSample a)) hL,
    map_comp _ (hL.comp (hU.comp (measurable_pairSample a))) hO]
  change J.map _ = (jointModelInputLaw a).map _
  rw [← hM, map_comp _ hR (measurableJointProjectedSample a)]
  congr 1

private theorem reconstruct_row {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : Frequency a.lattice)
    (he : Extracted D f a N τ) (j n : ℕ) :
    observationWord
      ((((n : ℝ) / (N j : ℕ), ShiftLimits.ProcessSpec.shiftedRow
        (pairPaths (jointRow (fun i k => ProjectedWordSpec.residual f a
          (fun j i => τ j (a.basis (Fin.natAdd b i))) j i k.val))
          (JointTaylorSpec.row a.t (fun i => τ j (a.basis (Fin.natAdd b i)))
            (fun i => centreRotation (a.w (Fin.castAdd l i)) (N j : ℕ))
            (fun i => centreRotation (a.w (Fin.natAdd b i)) (N j : ℕ)))) n),
        (n : ProfiniteInt)),
        (fun i h => CentredLocalSpec.integerLocalFactor (a.χ i) (a.w i) (N j : ℕ) ((n : ℤ) + h))) =
      ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ),
        ShiftLimits.ProcessSpec.shiftedRow (projectedRow f a.basis) n) := by
  obtain ⟨_, _, hfixed, _, _, _, _, _⟩ := he
  unfold observationWord
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext h i
  have fixedFactorization (k : Fin b) (m : ℕ) :
      phaseCharacter f (a.basis (Fin.castAdd l k)).val m =
        characterStar (a.χ (Fin.castAdd l k)) m * a.w (Fin.castAdd l k) m * twist (a.t k) m :=
    congrArg (fun v : Phase => v m) (hfixed k).2
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [ShiftLimits.ProcessSpec.shiftedRow, pairPaths,
      JointModelSpec.jointNoiseEmbedding, Fin.append_left, Pi.one_apply, mul_one,
      JointTaylorSpec.row, CentredLocalSpec.integerLocalFactor, projectedRow, ShiftSpec.jointRow,
      ShiftLimits.ProcessSpec.jointPath, ShiftSpec.extend]
    split_ifs with hh
    · rw [fixedFactorization]
      let m := (↑n + h : ℤ).toNat
      let k' := Fin.castAdd l k
      let C := characterStar (a.χ k') m
      let W := a.w k' m
      let R := centreRotation (a.w k') (N j : ℕ)
      let T := twist (a.t k) m
      change (C * W / R) * (R * T) = C * W * T
      rw [← mul_assoc, div_mul_cancel]
    · simp
  · simp only [ShiftLimits.ProcessSpec.shiftedRow, pairPaths,
      JointModelSpec.jointNoiseEmbedding, Fin.append_right,
      JointTaylorSpec.row, CentredLocalSpec.integerLocalFactor, projectedRow, ShiftSpec.jointRow,
      ShiftLimits.ProcessSpec.jointPath, ShiftSpec.extend]
    split_ifs with hh
    · simp only [Sum.elim_inr]
      let m := (↑n + h : ℤ).toNat
      let k' := Fin.natAdd b k
      let C := characterStar (a.χ k') m
      let W := a.w k' m
      let R := centreRotation (a.w k') (N j : ℕ)
      let T := twist (τ j (a.basis k')) m
      let V := phaseCharacter f (a.basis k').val m
      change (C * W / R) * (R * T) * (V / (C * W * T)) = V
      rw [← mul_assoc (C * W / R) R T, div_mul_cancel, mul_comm, div_mul_cancel]
    · simp

private theorem convergence_from_extraction {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (he : Extracted D f a N τ) :
    IsMarkedShiftLimitAlong (fun _ => projectedRow f a.basis) N (jointProjectedMarkedLaw a) := by
  let : BorelSpace (JointAlphabet b l) := Prod.borelSpace
  let : BorelSpace (Path (JointAlphabet b l)) := Pi.borelSpace
  let : BorelSpace (ℝ × Path (JointAlphabet b l)) := Prod.borelSpace
  let : BorelSpace ((ℝ × Path (JointAlphabet b l)) × ProfiniteInt) := Prod.borelSpace
  let J := (archInputLaw a).prod (iid a.ρ)
  let g (j : ℕ) : Path (NoiseSpec.Torus l) := jointRow (fun i k =>
    ProjectedWordSpec.residual f a (fun j i => τ j (a.basis (Fin.natAdd b i))) j i k.val)
  let p (j : ℕ) := JointTaylorSpec.row a.t (fun i => τ j (a.basis (Fin.natAdd b i)))
    (fun i => centreRotation (a.w (Fin.castAdd l i)) (N j : ℕ))
    (fun i => centreRotation (a.w (Fin.natAdd b i)) (N j : ℕ))
  have h := independent_limits a N g p (residual_iid f a N τ hN he)
    (taylor_from_extraction f a N τ hN he)
  have hu : Continuous (unpackPair (b := b) (l := l)) := continuous_swap
  have hjoin := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hu
  let A (j n : ℕ) := ((n : ℝ) / (N j : ℕ),
    ShiftLimits.ProcessSpec.shiftedRow (pairPaths (g j) (p j)) n)
  simp_rw [markedEmpiricalLaw_eq, map_comp _ (measurable_of_countable _) hu.measurable] at hjoin
  have hw : ∀ i, AdmissiblePhase (a.w i) := he.2.2.2.1
  have hlocal := adjoin_local_vector N A _ hN hjoin a.χ a.w hw
  have hout := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hlocal continuous_observationWord
  change Tendsto _ _ (𝓝 ((((J.map (pairSample a)).map unpackPair).map (appendLocal a)).map
    observationWord)) at hout
  rw [model_law_eq] at hout
  simp_rw [map_comp _ (measurable_of_countable _) continuous_observationWord.measurable] at hout
  refine ⟨hN, ?_⟩
  convert hout using 1
  funext j
  simp only [ShiftSpec.markedEmpiricalLaw]
  congr 1
  funext n
  exact (reconstruct_row f a N τ he j n).symm

theorem _root_.ComplexShiftLimits.projectedWord : projectedWordStatement := by
  intro s m D L f B N τ hN hχ hD
  obtain ⟨σ, b, l, a, hL, hσ, he⟩ := extract_arithmetic s m D f B N τ hN hχ hD
  have hN' : Tendsto (fun j => ((N ∘ σ) j : ℕ)) atTop atTop :=
    hN.comp hσ.tendsto_atTop
  exact ⟨σ, b, l, a, hL, hσ, he, unnormalized_model f a _ _ hN' he,
    convergence_from_extraction f a _ _ hN' he⟩

end

end ComplexShiftLimits.ProjectedWord

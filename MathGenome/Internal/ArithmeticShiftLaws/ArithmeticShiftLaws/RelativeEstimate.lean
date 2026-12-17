import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RelativeEstimate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DenseCube
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CubeInterpolation

open scoped BigOperators

namespace ArithmeticShiftLaws.RelativeEstimate

open CoreSpec BalancedColour.Specs BandDetectionSpec MaxDetScaleSpec
  BinExperimentSpec SwitchCubeSpec NormalizeDataSpec BasisProbability
open Finset

private theorem basisOfEmbedding {ι : Type*} [DecidableEq ι] {d : ℕ}
    {s : ℝ} (edge : ι → Row d) (idx : Fin d ↪ ι)
    (good : ∀ S : Finset ι, S.card = d → BasisGood s (fun i : S => edge i)) :
    LinearIndependent ℝ (fun i => edge (idx i)) ∧
    Metric.ball 0 s ⊆ convexHull ℝ
      (Set.range (fun i => edge (idx i)) ∪ Set.range (fun i => -edge (idx i))) := by
  let S := univ.map idx
  have hS : S.card = d := by simp [S]
  let into : Fin d → S := fun i => ⟨idx i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective into := fun _ _ h => idx.injective (congrArg Subtype.val h)
  have hrange (g : ι → Row d) :
      Set.range (fun i => g (idx i)) = Set.range (fun i : S => g i) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨into i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, -, hj⟩ := mem_map.mp i.property
      exact ⟨j, congrArg g hj⟩
  refine ⟨(good S hS).1.comp into hinj, ?_⟩
  rw [hrange edge, hrange (fun i => -edge i)]
  exact Metric.ball_subset_closedBall.trans (good S hS).2.2

/-- Interpolate on a cube of successes at a vertex of largest modulus. -/
theorem relativeEstimate : RelativeEstimateSpec.relativeEstimateStatement := by
  classical
  intro m D hm hD ηmin hηmin
  let dims := Icc 1 m
  choose C hC interpolation using
    fun d : dims => cubeInterpolation d.val D (Nat.succ_le_iff.mp (mem_Icc.mp d.property).1) hD
  let Cmax : ℝ := 1 + ∑ d : dims, C d
  have hCmax : 0 < Cmax := by
    have hsum : 0 ≤ ∑ d : dims, C d := sum_nonneg (fun d _ => (hC d).le)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have le_Cmax (d : dims) : C d ≤ Cmax := by
    have h := single_le_sum (f := C) (fun i (_ : i ∈ (univ : Finset dims)) => (hC i).le)
      (mem_univ d)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  let smin : ℝ := ηmin / (2 * m)
  let q : ℝ := (1 + Cmax * D)⁻¹
  have hsmin : 0 < smin := by dsimp [smin]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    rw [inv_le_one₀ (by positivity)]
    have : 0 ≤ Cmax * (D : ℝ) := by positivity
    linarith
  let ρ := smin * q
  have hρ : 0 < ρ := mul_pos hsmin hq
  refine ⟨ρ, hρ, ?_⟩
  intro N ε α β M V w initial a data hN hε hαβ hβ hw hlarge hd P hP f r Y
  let E := (Icc 1 N).filter fun n =>
    P (r n) ≠ 0 ∧ ‖f (r n) (Y n)‖ ≤
      ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (f (r n)) (Y n)‖
  change (E.card : ℝ) < ε * N
  by_contra! hcard
  obtain ⟨scale⟩ := data.positive hd
  obtain ⟨sample, second, hvertex, hgood, -⟩ :=
    DenseCube.denseCube data hN hD hε hαβ hβ hηmin hw hlarge hd scale E
      (filter_subset _ _) hcard 0
  let n := cubeVertex sample second
  let F := primeContribution (primePool N α data.exceptions) data.coordinates.labels
  let Δ := fun i => matrixMul data.B (F (second i) - F (sample.2.2 i))
  let e := finCongr scale.k_eq
  let edge := fun i => Δ (e.symm i)
  let x₀ := Y (n (fun _ => false))
  let s : ℝ := scale.η / (2 * data.d)
  have hs : 0 < s := by
    have := hηmin.trans_le scale.η_ge
    dsimp [s]
    positivity
  have hss : smin ≤ s := by
    dsimp [smin, s]
    calc
      ηmin / (2 * (m : ℝ)) ≤ scale.η / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right scale.η_ge (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (hηmin.le.trans scale.η_ge) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast data.dim_le) (by norm_num))
  let d : dims := ⟨data.d, mem_Icc.mpr ⟨hd, data.dim_le⟩⟩
  let K := Fin (data.d * (D + 1))
  have hb (idx : Fin data.d ↪ K) :
      LinearIndependent ℝ (fun i => edge (idx i)) ∧
      Metric.ball 0 s ⊆ convexHull ℝ
        (Set.range (fun i => edge (idx i)) ∪ Set.range (fun i => -edge (idx i))) :=
    basisOfEmbedding Δ (idx.trans e.symm.toEmbedding) hgood
  let bits (t : Finset K) : Fin scale.k → Bool := fun i => decide (e i ∈ t)
  let x (t : Finset K) := x₀ + ∑ i ∈ t, edge i
  have hx (t : Finset K) : Y (n (bits t)) = x t := by
    have h := (hvertex (bits t)).2.2
    change Y (n (bits t)) = x₀ + ∑ i, if bits t i then Δ i else 0 at h
    rw [h]
    dsimp only [x, bits]
    congr 1
    simp only [decide_eq_true_eq]
    calc
      ∑ i : Fin scale.k, (if e i ∈ t then Δ i else 0) =
          ∑ i : K, if i ∈ t then edge i else 0 := by
        simpa [edge] using e.sum_comp (fun i => if i ∈ t then edge i else 0)
      _ = _ := by rw [← sum_filter]; simp
  have hsuccess (t : Finset K) :
      P sample.1 ≠ 0 ∧ ‖f sample.1 (x t)‖ ≤
        ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (f sample.1) (x t)‖ := by
    have h := mem_filter.mp (hvertex (bits t)).1 |>.2
    change P (r (n (bits t))) ≠ 0 ∧ ‖f (r (n (bits t))) (Y (n (bits t)))‖ ≤
      ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (f (r (n (bits t)))) (Y (n (bits t)))‖ at h
    have hr : r (n (bits t)) = sample.1 := (hvertex (bits t)).2.1
    rwa [hr, hx t] at h
  let verts : Finset (Finset K) := univ.powerset
  have hverts : verts.Nonempty := ⟨∅, by simp [verts]⟩
  let maxValue := verts.sup' hverts (fun t => ‖f sample.1 (x t)‖)
  have hinterp := interpolation d s hs x₀ edge hb (P sample.1) (hP _)
  change (∀ t j, 0 < j → j ≤ D →
    ‖iteratedFDeriv ℝ j (f sample.1) (x t)‖ ≤ C d * s⁻¹ ^ j * maxValue) ∧
    (maxValue = 0 → P sample.1 = 0) at hinterp
  obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' hverts (fun t => ‖f sample.1 (x t)‖)
  change maxValue = _ at ht
  have hmax : 0 < maxValue :=
    lt_of_le_of_ne (by rw [ht]; exact norm_nonneg _)
      (Ne.symm fun h => (hsuccess t).1 (hinterp.2 h))
  have hrq : ρ * s⁻¹ ≤ q := by
    rw [← div_eq_mul_inv, div_le_iff₀ hs]
    calc
      smin * q ≤ s * q := mul_le_mul_of_nonneg_right hss hq.le
      _ = q * s := mul_comm ..
  have hjbound (j : ℕ) (hj : j ∈ Icc 1 D) :
      ρ ^ j * ‖iteratedFDeriv ℝ j (f sample.1) (x t)‖ ≤ Cmax * q * maxValue := by
    have hj₁ : 1 ≤ j := (mem_Icc.mp hj).1
    have hjD : j ≤ D := (mem_Icc.mp hj).2
    calc
      _ ≤ ρ ^ j * (C d * s⁻¹ ^ j * maxValue) :=
        mul_le_mul_of_nonneg_left (hinterp.1 t j hj₁ hjD) (by positivity)
      _ = C d * (ρ * s⁻¹) ^ j * maxValue := by rw [mul_pow ρ s⁻¹ j]; ring
      _ ≤ Cmax * q * maxValue := by
        have hpow : (ρ * s⁻¹) ^ j ≤ q :=
          (pow_le_pow_left₀ (by positivity) hrq _).trans
            (by simpa using pow_le_pow_of_le_one hq.le hq₁ hj₁)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_Cmax d) hpow (by positivity) hCmax.le) hmax.le
  have hfinal := calc
    maxValue ≤ ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (f sample.1) (x t)‖ := by
      rw [ht]
      exact (hsuccess t).2
    _ ≤ ∑ _j ∈ Icc 1 D, Cmax * q * maxValue := sum_le_sum hjbound
    _ = (Cmax * D * q) * maxValue := by simp [Nat.card_Icc]; ring
  have hfactor : Cmax * D * q < 1 := by
    dsimp [q]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  exact (not_lt_of_ge hfinal) (mul_lt_of_lt_one_left hmax hfactor)

end ArithmeticShiftLaws.RelativeEstimate

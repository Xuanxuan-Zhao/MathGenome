import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.NonHaarWitness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {V : Submodule ℝ C(K, ℝ)} {d : ℕ}

omit [CompactSpace K] [T2Space K] in
private theorem coefficients {x : Fin d → K}
    (hn : ¬ Function.Surjective (nodeEval V x)) :
    ∃ a : Fin d → ℝ, (∑ i, |a i|) = 1 ∧
      ∀ v : V, (∑ i, a i * v.val (x i)) = 0 := by
  classical
  obtain ⟨y, hy⟩ := not_forall.mp hn
  have hny : y ∉ LinearMap.range (nodeEval V x) := hy
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hny
  let a := fun i : Fin d => g (Pi.single i 1)
  have expand (z : Fin d → ℝ) : (∑ i, a i * z i) = g z := by
    have hz : (∑ i, z i • (Pi.single i 1 : Fin d → ℝ)) = z := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [← hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hp : (∑ i, |a i|) ≠ 0 := by
    intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (a i))).mp h
    apply hg
    rw [← expand]
    exact Finset.sum_eq_zero fun i hi => by rw [abs_eq_zero.mp (hall i hi), zero_mul]
  refine ⟨fun i => (∑ j, |a j|)⁻¹ * a i, ?_, ?_⟩
  · simp only [abs_mul, abs_inv, abs_of_nonneg (Finset.sum_nonneg
      (s := Finset.univ) (fun j _ => abs_nonneg (a j))), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hp
  · intro v
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show (∑ i, a i * v.val (x i)) = g (nodeEval V x v) from expand _,
      LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self _ v)), mul_zero]

private theorem signs (x : Fin d → K) (hx : Function.Injective x) (a : Fin d → ℝ) :
    ∃ u : C(K, ℝ), (∀ t, |u t| ≤ 1) ∧ ∀ i, a i * u (x i) = |a i| := by
  let s := x '' {i | a i < 0}
  let t := x '' {i | 0 ≤ a i}
  have hs : IsClosed s := ((Set.toFinite _).image x).isClosed
  have ht : IsClosed t := ((Set.toFinite _).image x).isClosed
  have hd : Disjoint s t := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
    obtain rfl := hx he
    exact (show 0 ≤ a j from hj).not_gt hi
  obtain ⟨g, gs, gt, h⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
  refine ⟨⟨fun y => 2 * g y - 1, by fun_prop⟩, ?_, ?_⟩
  · intro y
    change |2 * g y - 1| ≤ 1
    obtain ⟨hl, hu⟩ := h y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i
    change a i * (2 * g (x i) - 1) = _
    rcases lt_or_ge (a i) 0 with hi | hi
    · have he : g (x i) = 0 := gs ⟨i, hi, rfl⟩
      simp [he, abs_of_neg hi]
    · have he : g (x i) = 1 := gt ⟨i, hi, rfl⟩
      rw [he, abs_of_nonneg hi]
      ring

theorem nonHaarWitness : Specs.JointExpansions.AN13.nonHaarWitness := by
  intro K _ _ _ V _ d _hd _hK hdim hn
  obtain ⟨x, hx⟩ := not_forall.mp hn
  obtain ⟨hi, hb⟩ := not_imp.mp hx
  have he : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) := by
    rw [hdim, Module.finrank_pi, Fintype.card_fin]
  have eqv := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := nodeEval V x) he
  have ns : ¬ Function.Surjective (nodeEval V x) := fun hs => hb ⟨eqv.mpr hs, hs⟩
  have nk : LinearMap.ker (nodeEval V x) ≠ ⊥ :=
    fun hk => ns (eqv.mp (LinearMap.ker_eq_bot.mp hk))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  have nv : v.val ≠ 0 := fun e => hv0 (Subtype.ext e)
  let h := ‖v.val‖⁻¹ • v.val
  have hm : h ∈ V := V.smul_mem _ v.property
  have hnorm : ‖h‖ = 1 := by
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr nv)]
  have hz (i : Fin d) : h (x i) = 0 := by
    have hzv : v.val (x i) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    simp [h, hzv]
  obtain ⟨a, ha, hann⟩ := coefficients ns
  obtain ⟨u, hu, hu'⟩ := signs x hi a
  let f : C(K, ℝ) := ⟨fun t => (1 - |h t|) * u t, by fun_prop⟩
  have hf (t : K) : ‖f t‖ ≤ 1 - ‖h t‖ := by
    have ht := (h.norm_coe_le_norm t).trans hnorm.le
    rw [Real.norm_eq_abs] at ht
    change ‖(1 - |h t|) * u t‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht) (hu t)
  have hf1 : ‖f‖ ≤ 1 := (f.norm_le zero_le_one).mpr fun t =>
    (hf t).trans (sub_le_self _ (norm_nonneg _))
  have hfh : ‖f - h‖ ≤ 1 := by
    apply ((f - h).norm_le zero_le_one).mpr
    intro t
    exact (norm_sub_le (f t) (h t)).trans (by linarith [hf t])
  have lower (w : C(K, ℝ)) (hw : w ∈ V) : 1 ≤ ‖f - w‖ := by
    have hsum : (∑ i, a i * f (x i)) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ha
      simpa [f, hz] using hu' i
    have hw' : (∑ i, a i * w (x i)) = 0 := hann ⟨w, hw⟩
    calc
      1 = ∑ i, a i * (f (x i) - w (x i)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hsum, hw', sub_zero]
      _ ≤ ∑ i, |a i| * ‖f - w‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply (le_abs_self _).trans
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (f - w).norm_coe_le_norm (x i)
      _ = ‖f - w‖ := by rw [← Finset.sum_mul, ha, one_mul]
  have ef := hf1.antisymm (by simpa using lower 0 V.zero_mem)
  have eh := hfh.antisymm (lower h hm)
  refine ⟨f, h, hm, norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero), ?_, ?_, ef, eh⟩
  · apply (isBest_iff _ _ _).mpr
    refine ⟨V.zero_mem, fun w hw => ?_⟩
    rw [sub_zero, ef]
    exact lower w hw
  · apply (isBest_iff _ _ _).mpr
    refine ⟨hm, fun w hw => ?_⟩
    rw [eh]
    exact lower w hw

end JointExpansions.AN13

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

open scoped TensorProduct
open Filter Topology
noncomputable section
namespace JointAnalysis.AN08.PiSeries
open AN07 AN07.TensorTopologySpec C06_01

-- Approximate u with errors r n summing to η / 8. Reserve another r n
-- for the excess cost of the finite representation of each increment.
private theorem increments {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (j : E →+ F) (hd : DenseRange j) (u : F) (η : ℝ) (hη : 0 < η) :
    ∃ (d : ℕ → E) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ HasSum (fun n => j (d n)) u ∧
      Summable (fun n => ‖j (d n)‖ + r n) ∧
      (∑' n, (‖j (d n)‖ + r n)) < ‖u‖ + η := by
  let r := fun n : ℕ => η / 8 / 2 / 2 ^ n
  have hr : HasSum r (η / 8) := hasSum_geometric_two' _
  have hp (n) : 0 < r n := by unfold r; positivity
  choose v hv using fun n => hd.exists_dist_lt u (hp n)
  have he (n) : ‖j (v n) - u‖ ≤ r n := by
    rw [← dist_eq_norm, dist_comm]
    exact (hv n).le
  have ht : Tendsto (fun n => j (v n)) atTop (𝓝 u) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) he hr.summable.tendsto_atTop_zero)
  let d : ℕ → E := fun k => Nat.casesOn k (v 0) (fun n => v (n+1) - v n)
  have hd1 (n) : j (d (n+1)) = j (v (n+1)) - j (v n) := map_sub j _ _
  have hb (n) : ‖j (d (n+1))‖ + r (n+1) ≤ 3 * r n := by
    rw [hd1]
    have h := norm_sub_le_norm_sub_add_norm_sub (j (v (n+1))) u (j (v n))
    rw [norm_sub_rev u] at h
    have h' : r (n+1) ≤ r n := by
      unfold r
      rw [pow_succ, ← div_div]
      linarith [hp n]
    linarith [he (n+1), he n]
  let C := fun n => ‖j (d n)‖ + r n
  have hs : Summable (fun n => C (n+1)) :=
    Summable.of_nonneg_of_le (fun n => add_nonneg (norm_nonneg _) (hp _).le)
      hb (hr.mul_left 3).summable
  refine ⟨d, r, hp, ?_, (summable_nat_add_iff 1).mp hs, ?_⟩
  · have hn : Summable (fun n => ‖j (d (n+1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => le_add_of_nonneg_right (hp (n+1)).le) hs
    have hsum : HasSum (fun n => j (d (n+1))) (u - j (v 0)) := by
      apply (hasSum_iff_tendsto_nat_of_summable_norm hn).mpr
      simp only [hd1, Finset.sum_range_sub (fun i => j (v i))]
      exact ht.sub_const _
    have H := (hasSum_nat_add_iff (f := fun n => j (d n)) 1).mp hsum
    simpa [Finset.sum_range_one, show d 0 = v 0 from rfl] using H
  · have h0 : C 0 ≤ ‖u‖ + 2 * r 0 := by
      change ‖j (v 0)‖ + r 0 ≤ _
      linarith [norm_le_norm_sub_add (j (v 0)) u, he 0]
    have htail := hs.tsum_le_tsum hb (hr.mul_left 3).summable
    rw [(hr.mul_left 3).tsum_eq] at htail
    change (∑' n, C n) < _
    rw [((hasSum_nat_add_iff (f := C) 1).mp hs.hasSum).tsum_eq, Finset.sum_range_one]
    simp only [r, pow_zero, div_one] at h0
    linarith

-- Nonnegative costs sum over the dependent index set. Their bound gives
-- unconditional summability of the tensors before we reindex by ℕ.
private theorem flatten {X Y F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup F] [CompleteSpace F] (T : X → Y → F)
    (hT : ∀ x y, ‖T x y‖ ≤ ‖x‖ * ‖y‖)
    {d : ℕ → F} {u : F} (hd : HasSum d u)
    {c : ℕ → ℝ} (hc : Summable c)
    (blocks : ∀ n, ∃ (m : ℕ) (x : Fin (m+1) → X) (y : Fin (m+1) → Y),
      (∑ i, T (x i) (y i)) = d n ∧ (∑ i, ‖x i‖ * ‖y i‖) ≤ c n) :
    ∃ (x : ℕ → X) (y : ℕ → Y), HasSum (fun i => T (x i) (y i)) u ∧
      Summable (fun i => ‖x i‖ * ‖y i‖) ∧
      (∑' i, ‖x i‖ * ‖y i‖) ≤ ∑' i, c i := by
  choose m x y hx hy using blocks
  let I := Σ n, Fin (m n + 1)
  let a : I → X := fun p => x p.1 p.2
  let b : I → Y := fun p => y p.1 p.2
  let cost : I → ℝ := fun p => ‖a p‖ * ‖b p‖
  let term : I → F := fun p => T (a p) (b p)
  have hn (p) : 0 ≤ cost p := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle (n) : (∑' i, cost ⟨n,i⟩) ≤ c n := by
    rw [tsum_fintype]
    exact hy n
  have hs : Summable (fun n => ∑' i, cost ⟨n,i⟩) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) hle hc
  have hcost : Summable cost :=
    (summable_sigma_of_nonneg hn).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  have hterm : HasSum term u := by
    refine hd.sigma_of_hasSum ?_ (hcost.of_norm_bounded (fun p => hT (a p) (b p)))
    intro n
    rw [← hx n]
    exact hasSum_fintype _
  let : Infinite I := Infinite.of_injective (fun n => (⟨n,0⟩ : I))
    (fun _ _ h => congrArg Sigma.fst h)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := I)
  have he := e.hasSum_iff.mpr hcost.hasSum
  refine ⟨a ∘ e, b ∘ e, e.hasSum_iff.mpr hterm, he.summable, ?_⟩
  change (∑' i, (cost ∘ e) i) ≤ _
  rw [he.tsum_eq, hcost.tsum_sigma]
  exact hs.tsum_le_tsum hle hc

section
variable (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

-- A leading zero makes every block nonempty, even for the empty decomposition.
private theorem finiteBlock (t : Space true 𝕜 X Y) (r : ℝ) (hr : 0 < r) :
    ∃ (m : ℕ) (x : Fin (m+1) → X) (y : Fin (m+1) → Y),
      (∑ i, inclusion true 𝕜 X Y (x i ⊗ₜ[𝕜] y i)) = inclusion true 𝕜 X Y t ∧
      (∑ i, ‖x i‖ * ‖y i‖) ≤ ‖inclusion true 𝕜 X Y t‖ + r := by
  rw [LinearIsometry.norm_map]
  obtain ⟨_, ⟨m,x,y,ht,rfl⟩, hcost⟩ := exists_lt_of_csInf_lt
    (TensorEstimates.costBounds (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) t).1
    (show ‖t‖ < ‖t‖ + r from lt_add_of_pos_right _ hr)
  refine ⟨m, Fin.cons (α := fun _ => X) 0 x, Fin.cons (α := fun _ => Y) 0 y, ?_, ?_⟩
  · let a : Fin (m+1) → X := Fin.cons 0 x
    let b : Fin (m+1) → Y := Fin.cons 0 y
    have h : (∑ i, a i ⊗ₜ[𝕜] b i) = t := by
      rw [Fin.sum_univ_succ]
      simpa [a, b] using ht
    exact (map_sum (inclusion true 𝕜 X Y)
      (fun i => (a i ⊗ₜ[𝕜] b i : Space true 𝕜 X Y)) Finset.univ).symm.trans
        (congrArg (inclusion true 𝕜 X Y) h)
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_zero, zero_mul, zero_add]
    exact hcost.le

theorem exists_series (u : Projective 𝕜 X Y) (η : ℝ) (hη : 0 < η) :
    ∃ (x : ℕ → X) (y : ℕ → Y),
      HasSum (fun i => inclusion true 𝕜 X Y (x i ⊗ₜ[𝕜] y i)) u ∧
      Summable (fun i => ‖x i‖ * ‖y i‖) ∧
      (∑' i, ‖x i‖ * ‖y i‖) < ‖u‖ + η := by
  let j := inclusion true 𝕜 X Y
  obtain ⟨d,r,hp,hd,hc,hlt⟩ := increments j.toLinearMap.toAddMonoidHom
    (dense_inclusion true 𝕜 X Y) u η hη
  have ht (x : X) (y : Y) : ‖j (x ⊗ₜ[𝕜] y)‖ ≤ ‖x‖ * ‖y‖ := by
    refine (j.norm_map (x ⊗ₜ[𝕜] y)).le.trans ?_
    exact TensorEstimates.projective_le_cost (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)
      (TensorEstimates.single_cost _ _ x y)
  obtain ⟨x,y,hs,hs',hle⟩ := flatten (fun x y => j (x ⊗ₜ[𝕜] y)) ht hd hc
    (fun n => finiteBlock 𝕜 X Y (d n) _ (hp n))
  exact ⟨x,y,hs,hs',hle.trans_lt hlt⟩
end

theorem representation : PiSeriesSpec.representation := by
  intro 𝕜 X Y _ _ _ _ _ _ _ _ c h
  exact exists_series 𝕜 X Y

end JointAnalysis.AN08.PiSeries

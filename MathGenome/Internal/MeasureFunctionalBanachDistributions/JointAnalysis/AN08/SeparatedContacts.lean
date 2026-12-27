import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_JOHN
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SeparatedContacts
open scoped RealInnerProductSpace Pointwise
open Module
namespace JointAnalysis.AN08.John
variable {n : ℕ} [NeZero n]

private theorem normBody (p : Seminorm ℝ (Space n)) (hp : ∀ x, p x = 0 → x = 0)
    (hj : IsJohnPosition {x | p x ≤ 1}) : IsSymmetricBody {x | p x ≤ 1} := by
  have hn : {x | p x ≤ 1} ∈ nhds (0 : Space n) :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one) hj.1
  have hc : Continuous p := Seminorm.continuous' (r := 1) (by
    rw [p.closedBall_zero_eq]
    exact hn)
  refine ⟨?_, by rw [← p.closedBall_zero_eq]; exact p.convex_closedBall 0 1,
    ⟨0, mem_interior_iff_mem_nhds.mpr hn⟩, ?_⟩
  · obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Space n) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have hpos : 0 < p z := (apply_nonneg p z).lt_of_ne fun he => by
      simp [hp z he.symm] at hz
    apply (isCompact_closedBall (0 : Space n) (1 / p z)).of_isClosed_subset
      (isClosed_le hc continuous_const)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos]
    by_cases h : x = 0
    · simp [h]
    have hle : p z ≤ p (‖x‖⁻¹ • x) := hmin (show ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) h)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr h), mul_comm] at hle
    exact hle.trans hx
  · ext x
    change p x ≤ 1 ↔ p (-x) ≤ 1
    rw [map_neg_eq_map]

omit [NeZero n] in
private theorem separatedNet {k : ℕ} (u : Fin k → Space n) :
    ∃ (m : ℕ) (f : Fin m → Fin k),
      (∀ i j, i ≠ j → 1 / 2 ≤ dist (u (f i)) (u (f j))) ∧
      ∀ i, ∃ j, dist (u i) (u (f j)) ≤ 1 / 2 := by
  classical
  let P := fun s : Finset (Fin k) => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / 2 ≤ dist (u i) (u j)
  let S := Finset.univ.filter P
  have mem (s) : s ∈ S ↔ P s := by simp [S]
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image Finset.card ⟨∅, (mem _).mpr (by simp [P])⟩
  have sep := (mem s).mp hs
  let e := s.equivFin.symm
  refine ⟨s.card, fun j => e j, fun i j h => sep _ (e i).property _ (e j).property
    (fun he => h (e.injective (Subtype.ext he))), ?_⟩
  intro i
  suffices ∃ j ∈ s, dist (u i) (u j) ≤ 1 / 2 by
    obtain ⟨j,hj,h⟩ := this
    exact ⟨e.symm ⟨j,hj⟩, by simpa using h⟩
  by_contra! h
  have hi : i ∉ s := fun hi => by have := h i hi; norm_num at this
  have ha : P (insert i s) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact (h _ hb').le
    · rw [dist_comm]; exact (h _ ha').le
    · exact sep _ ha' _ hb' hab
  have := hmax _ ((mem _).mpr ha)
  rw [Finset.card_insert_of_notMem hi] at this
  omega

/-- Sum the contact identity along an orthonormal basis of the complement.
Bessel's inequality bounds each contact's contribution using a nearby vector. -/
private theorem netSize {k m : ℕ} {K : Set (Space n)} {u : Fin k → Space n}
    {c : Fin k → ℝ} (h : IsContactDecomposition K u c) (v : Fin m → Space n)
    (cover : ∀ i, ∃ j, dist (u i) (v j) ≤ 1 / 2) : 3 * n ≤ 4 * m := by
  classical
  let V := Submodule.span ℝ (Set.range v)
  let d := finrank ℝ Vᗮ
  let b := stdOrthonormalBasis ℝ Vᗮ
  let w : Fin d → Space n := Vᗮ.subtypeₗᵢ ∘ b
  have hw : Orthonormal ℝ w := b.orthonormal.comp_linearIsometry Vᗮ.subtypeₗᵢ
  have bound (i : Fin k) : ∑ a, ⟪u i, w a⟫ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    obtain ⟨j,hj⟩ := cover i
    rw [dist_eq_norm] at hj
    have hz (a : Fin d) : ⟪v j, w a⟫ = 0 :=
      (V.mem_orthogonal _).mp (b a).property _ (Submodule.subset_span (Set.mem_range_self j))
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hj 2)
    refine le_trans (le_of_eq ?_) (hw.sum_inner_products_le (s := Finset.univ) (u i - v j))
    apply Finset.sum_congr rfl
    intro a _
    rw [real_inner_comm (u i - v j), inner_sub_left, hz, sub_zero, Real.norm_eq_abs, sq_abs]
  have hd : (d : ℝ) ≤ n * (1 / 2 : ℝ) ^ 2 := calc
    (d : ℝ) = ∑ a : Fin d, ‖w a‖ ^ 2 := by simp [hw.1]
    _ = ∑ i, c i * ∑ a, ⟪u i, w a⟫ ^ 2 := by
      simp_rw [contact_norm_sq h, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, c i * (1 / 2 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (h.2.1 i).le
    _ = _ := by rw [← Finset.sum_mul, h.2.2.1]
  have hdn : 4 * d ≤ n := by
    exact_mod_cast (show 4 * (d : ℝ) ≤ n by linarith)
  have hv : finrank ℝ V ≤ m := by
    simpa only [V, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) v
  have he : finrank ℝ V + d = n := by
    simpa [Space, Specs.JointAnalysis.AN08.John.Space] using V.finrank_add_finrank_orthogonal
  omega

theorem separatedContacts (p : Seminorm ℝ (Space n))
    (hp : ∀ x, p x = 0 → x = 0) (hj : IsJohnPosition {x | p x ≤ 1}) :
    ∃ (m : ℕ) (v : Fin m → Space n), 3 * n ≤ 4 * m ∧
      (∀ i, v i ∈ frontier {x | p x ≤ 1} ∩ frontier (ball n)) ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, p (v i) = 1) ∧
      (∀ i j, i ≠ j → 1 / 2 ≤ dist (v i) (v j)) ∧
      ∀ i x, |⟪v i, x⟫| ≤ p x := by
  obtain ⟨k,u,c,h⟩ := (johnBounds (normBody p hp hj) hj).1
  obtain ⟨m,f,sep,cover⟩ := separatedNet u
  let v := u ∘ f
  have unit (i : Fin m) : ‖v i‖ = 1 := by
    have hi : v i ∈ frontier (Metric.closedBall 0 1) := (h.1 (f i)).2
    rwa [frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hi
  have support (i : Fin m) (x : Space n) : |⟪v i, x⟫| ≤ p x := by
    by_cases hx : p x = 0
    · simp [hp x hx]
    have hpos := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hx)
    have hle : |⟪v i, (p x)⁻¹ • x⟫| ≤ 1 := h.2.2.2.2 (f i) _ (by
      change p ((p x)⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hx])
    rwa [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_eq_div, div_le_iff₀ hpos, one_mul] at hle
  refine ⟨m,v,netSize h v cover,fun i => h.1 (f i),unit,?_,sep,support⟩
  intro i
  apply le_antisymm (hj.1 (show v i ∈ Metric.closedBall 0 1 by
    rw [Metric.mem_closedBall, dist_zero_right, unit]))
  simpa only [real_inner_self_eq_norm_sq, unit, one_pow, abs_one] using support i (v i)

end JointAnalysis.AN08.John

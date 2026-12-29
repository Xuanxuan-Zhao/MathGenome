import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOffsetBody

open Filter Topology Metric
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

theorem offsetBody :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    (∃ c : ℝ, 0 < c ∧
      (∃ z : V, ‖z‖ = 1 ∧ IsGreatest (Set.range fun i => ⟪u i, z⟫) c) ∧
      (∀ z : V, ‖z‖ = 1 → ∃ i, c ≤ ⟪u i, z⟫) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ b : ι → ℝ, (∀ i, b i ≤ M) →
        rowPolyhedron u b ⊆ closedBall 0 (M / c)) ∧
    (∃ R : ℝ, ∀ᶠ b in 𝓝 a, rowPolyhedron u b ⊆ closedBall 0 R ∧
      (interior (rowPolyhedron u b)).Nonempty) ∧
    Tendsto (fun b => hausdorffDist (rowPolyhedron u b) (rowPolyhedron u a)) (𝓝 a) (𝓝 0) := by

  classical
  intro V _ _ _ ι _ u a hd _ hu hb hi
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨p,hp⟩ := hi
  obtain ⟨D,hD,hbound⟩ := hb.exists_pos_norm_le
  have hpa := interior_subset hp
  have direction (z : V) (hz : ‖z‖ = 1) : ∃ i, 0 < ⟪u i,z⟫ := by
    by_contra! h
    let t := D + ‖p‖ + 1
    have ht : 0 < t := by unfold t; positivity
    have hx : p + t • z ∈ rowPolyhedron u a := by
      intro i
      rw [inner_add_right, real_inner_smul_right]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (h i))).trans (hpa i)
    have q := norm_sub_le (p + t • z) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hz, mul_one] at q
    linarith [hbound _ hx, show t = D + ‖p‖ + 1 from rfl]
  have hs : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have : Nonempty ι := by
    obtain ⟨z,hz⟩ := hs
    exact (direction z (by simpa using hz)).nonempty
  let := Fintype.ofFinite ι
  let F (z : V) := Finset.univ.sup' Finset.univ_nonempty fun i => ⟪u i,z⟫
  have hc : Continuous F := Continuous.finset_sup'_apply
    (f := fun i (z : V) => ⟪u i,z⟫) Finset.univ_nonempty
    fun i _ => continuous_const.inner continuous_id
  have greatest (z : V) : IsGreatest (Set.range fun i => ⟪u i,z⟫) (F z) := by
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ⟪u i,z⟫
    refine ⟨⟨i,he.symm⟩, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact Finset.le_sup' (fun i => ⟪u i,z⟫) (Finset.mem_univ j)
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hs hc.continuousOn
  have hw' : ‖w‖ = 1 := by simpa using hw
  obtain ⟨j,hj⟩ := direction w hw'
  have pos : 0 < F w := hj.trans_le ((greatest w).2 ⟨j,rfl⟩)
  have lower (z : V) (hz : ‖z‖ = 1) : ∃ i, F w ≤ ⟪u i,z⟫ := by
    obtain ⟨i,he⟩ := (greatest z).1
    exact ⟨i,(hmin (show z ∈ sphere (0 : V) 1 by simpa using hz)).trans he.ge⟩
  have bound (M : ℝ) (hM : 0 ≤ M) (b : ι → ℝ) (hb' : ∀ i, b i ≤ M) :
      rowPolyhedron u b ⊆ closedBall 0 (M / F w) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ pos]
    by_cases h : x = 0
    · simpa [h] using hM
    have hn := norm_pos_iff.mpr h
    obtain ⟨i,hi⟩ := lower (‖x‖⁻¹ • x) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne'])
    rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hn, mul_comm] at hi
    exact hi.trans ((hx i).trans (hb' i))
  refine ⟨⟨F w,pos,⟨w,hw',greatest w⟩,lower,bound⟩, ?_⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have strict (i : ι) : ⟪u i,p⟫ < a i := by
    have hm : p + (r/2) • u i ∈ ball p r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have q := hball hm i
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at q
    linarith
  obtain ⟨M,hM,hMa⟩ := (Set.finite_range a).isBounded.exists_pos_norm_le
  let R := (M+1) / F w
  have hR : 0 < R := div_pos (by positivity) pos
  have near : ∀ᶠ b in 𝓝 a, rowPolyhedron u b ⊆ closedBall 0 R ∧
      (interior (rowPolyhedron u b)).Nonempty := by
    have ev : ∀ᶠ b in 𝓝 a, ∀ i, ⟪u i,p⟫ < b i ∧ b i < M+1 := by
      apply eventually_all.mpr
      intro i
      have hlt : a i < M+1 := by
        have q := hMa _ (Set.mem_range_self i)
        rw [Real.norm_eq_abs] at q
        linarith [le_abs_self (a i)]
      exact (continuous_apply i).continuousAt.eventually (Ioo_mem_nhds (strict i) hlt)
    filter_upwards [ev] with b hb'
    refine ⟨bound _ (by positivity) b (fun i => (hb' i).2.le), p,
      mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ x in 𝓝 p, ∀ i, ⟪u i,x⟫ ≤ b i
    apply eventually_all.mpr
    intro i
    exact ((innerSL ℝ (u i)).continuous.continuousAt.eventually
      (gt_mem_nhds (hb' i).1)).mono fun _ h => le_of_lt h
  refine ⟨⟨R,near⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let L := R + ‖p‖ + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min one_pos (div_pos hε hL))
  have ht1 := (lt_min_iff.mp ht').1
  have hε' := (lt_div_iff₀ hL).mp (lt_min_iff.mp ht').2
  have ev : ∀ᶠ b in 𝓝 a, ∀ i,
      (1-t)*b i + t*⟪u i,p⟫ < a i ∧ (1-t)*a i + t*⟪u i,p⟫ < b i := by
    apply eventually_all.mpr
    intro i
    have gap : (1-t)*a i + t*⟪u i,p⟫ < a i := by
      nlinarith [mul_lt_mul_of_pos_left (strict i) ht]
    have cont : Continuous (fun b : ι → ℝ => (1-t)*b i + t*⟪u i,p⟫) :=
      (continuous_const.mul (continuous_apply i)).add continuous_const
    exact (cont.continuousAt.eventually (gt_mem_nhds gap)).and
      ((continuous_apply i).continuousAt.eventually (lt_mem_nhds gap))
  have move (b d : ι → ℝ) (h : rowPolyhedron u b ⊆ closedBall 0 R)
      (hg : ∀ i, (1-t)*b i + t*⟪u i,p⟫ < d i) :
      ∀ x ∈ rowPolyhedron u b, ∃ y ∈ rowPolyhedron u d, dist x y ≤ t*L := by
    intro x hx
    refine ⟨(1-t) • x + t • p, ?_, ?_⟩
    · intro i
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht1.le)) le_rfl).trans (hg i).le
    · have hx' := h hx
      rw [mem_closedBall, dist_zero_right] at hx'
      rw [dist_eq_norm, show x - ((1-t) • x + t • p) = t • (x-p) by
        rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.le]
      apply mul_le_mul_of_nonneg_left _ ht.le
      unfold L
      linarith [norm_sub_le x p]
  filter_upwards [near, ev] with b hb' he
  rw [dist_zero_right, Real.norm_of_nonneg hausdorffDist_nonneg]
  exact lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (mul_pos ht hL).le
    (move b a hb'.1 (fun i => (he i).1))
    (move a b near.self_of_nhds.1 (fun i => (he i).2))) hε'

end A056.Geometry

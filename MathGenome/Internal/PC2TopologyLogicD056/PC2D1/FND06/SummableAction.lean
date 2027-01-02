import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SummableAction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Turbulent
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace PC2D1.FND06.SummableAction
open Filter Topology Set Turbulent TopologicalSpace

private theorem cont : Continuous (fun g : L => (g : X)) :=
  lp.uniformContinuous_coe.continuous

private theorem val_q (g : L) : (q g : X) = (g : X) := add_zero _

theorem comparison : Expected.comparison := by
  have bij : Function.Bijective q := by
    constructor
    · intro g h he
      apply Subtype.ext
      change (g : X) = (h : X)
      simpa only [val_q] using congrArg (fun z : O => (z : X)) he
    · rintro ⟨y, g, rfl⟩
      exact ⟨g.toAdd, rfl⟩
  have cq : Continuous q := by
    apply Continuous.subtype_mk
    exact cont.add continuous_const
  have op : IsOpen[quotientTopology] (q '' Metric.ball 0 1) := by
    change IsOpen (q ⁻¹' (q '' Metric.ball 0 1))
    rw [Set.preimage_image_eq _ bij.1]
    exact Metric.isOpen_ball
  have z : q 0 ∈ q '' Metric.ball 0 1 := mem_image_of_mem _ (Metric.mem_ball_self one_pos)
  have ex : ∀ n, ‖e n‖ = 1 ∧ q (e n) ∉ q '' Metric.ball 0 1 := by
    intro n
    have he : ‖e n‖ = 1 := by rw [e, lp.norm_single one_pos, norm_one]
    refine ⟨he, ?_⟩
    rintro ⟨g, hg, eq⟩
    rw [bij.1 eq, Metric.mem_ball, dist_zero_right, he] at hg
    exact lt_irrefl _ hg
  have lim : Tendsto (fun n => q (e n)) atTop (𝓝 (q 0)) := by
    rw [tendsto_subtype_rng]
    simp only [val_q]
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n 1 hn.ne).symm
  have no : ¬ IsOpen (q '' Metric.ball 0 1) := by
    intro ho
    obtain ⟨n, hn⟩ := (lim.eventually (ho.eventually_mem z)).exists
    exact (ex n).2 hn
  exact ⟨bij, cq, fun _ => Iff.rfl,
    lt_of_le_not_ge (continuous_iff_coinduced_le.mp cq) (fun h => no (h _ op)),
    op, z, ex, lim, no⟩

private def trunc (s : Finset ℕ) (x : X) : L := ∑ i ∈ s, lp.single 1 i (x i)

theorem polish : PolishSpace L := by
  have hs : IsSeparable (⋃ s, range (trunc s)) := by
    apply IsSeparable.iUnion
    intro s
    apply isSeparable_range
    unfold trunc
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (p := 1) i).continuous.comp (continuous_apply i)
  have : SeparableSpace L := by
    apply isSeparable_univ_iff.mp
    apply hs.closure.mono
    intro x _
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp) x)
    exact Eventually.of_forall fun s => mem_iUnion.mpr ⟨s, (x : X), rfl⟩
  infer_instance

private theorem denseOrbit (x : X) : Dense (MulAction.orbit G x) := by
  intro y
  have ht : Tendsto (fun s => (trunc s (y - x) : X) + x) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
    have hi : i ∈ s := hs (by simp)
    change y i = (trunc s (y - x)) i + x i
    simp only [trunc, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single, ite_eq_left hi, Pi.sub_apply, sub_add_cancel]
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun s =>
    ⟨Multiplicative.ofAdd (trunc s (y - x)), rfl⟩)

private def boundedOrbit (x : X) (r : ℝ) : Set X :=
  {y | ∃ g : L, ‖g‖ ≤ r ∧ (g : X) = y - x}

private theorem closedBoundedOrbit (x : X) (r : ℝ) : IsClosed (boundedOrbit x r) := by
  apply IsSeqClosed.isClosed
  intro u y hu h
  change ∀ n, ∃ g : L, ‖g‖ ≤ r ∧ (g : X) = u n - x at hu
  choose g hg eq using hu
  have lim : Tendsto (fun n => (g n : X)) atTop (𝓝 (y - x)) :=
    (h.sub tendsto_const_nhds).congr' (Eventually.of_forall fun n => (eq n).symm)
  have hb : Bornology.IsBounded (range g) :=
    isBounded_iff_forall_norm_le.mpr ⟨r, forall_mem_range.mpr hg⟩
  let a : L := ⟨y - x, lp.memℓp_of_tendsto hb lim⟩
  exact ⟨a, lp.norm_le_of_tendsto (F := g) (Eventually.of_forall hg) lim, rfl⟩

private theorem thin (x : X) (r : ℝ) : IsNowhereDense (boundedOrbit x r) := by
  rw [IsNowhereDense, (closedBoundedOrbit x r).closure_eq]
  apply eq_empty_of_forall_notMem
  intro y hy
  let u : ℕ → X := fun n => Function.update y n (r + 1 + x n)
  have ht : Tendsto u atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (Function.update_of_ne hn.ne _ _).symm
  obtain ⟨n, g, hg, he⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hy)).exists
  have hn := (lp.norm_apply_le_norm one_ne_zero g n).trans hg
  have eq : g n = r + 1 := by
    rw [he, Pi.sub_apply]
    simp [u]
  rw [eq, Real.norm_eq_abs] at hn
  exact (lt_add_one r).not_ge ((le_abs_self _).trans hn)

private theorem meagreOrbit (x : X) : IsMeagre (MulAction.orbit G x) := by
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun n : ℕ => (thin x n).isMeagre)
  rintro _ ⟨g, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖g.toAdd‖
  exact mem_iUnion.mpr ⟨n, g.toAdd, hn.le, (add_sub_cancel_right _ x).symm⟩

private theorem reach {x : X} {U C : Set X} {V : Set G}
    (hx : x ∈ C) (hc : Convex ℝ C) (sub : C ⊆ U)
    (hv : IsOpen V) (one : 1 ∈ V) (g : L) (hy : (g : X) + x ∈ C) :
    (g : X) + x ∈ localOrbit x U V := by
  have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • g) atTop (𝓝 (0 : L)) := by
    simpa only [zero_smul] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := g))
  have nb : {a : L | Multiplicative.ofAdd a ∈ V} ∈ 𝓝 (0 : L) := hv.mem_nhds one
  obtain ⟨n, hn, step⟩ := ((eventually_gt_atTop 0).and (lim.eventually nb)).exists
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have walk (k : ℕ) (hk : k ≤ n) :
      ((k : ℝ) / n) • (g : X) + x ∈ localOrbit x U V := by
    induction k with
    | zero =>
      simpa using (self_mem_localOrbit (V := V) (sub hx))
    | succ k ih =>
      have bound : (↑(k+1 : ℕ) : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_one pos).mpr (Nat.cast_le.mpr hk)⟩
      have landing := hc.add_smul_sub_mem hx hy bound
      rw [add_sub_cancel_right, add_comm] at landing
      have eq : Multiplicative.ofAdd ((n : ℝ)⁻¹ • g) •
          (((k : ℝ) / n) • (g : X) + x) =
          ((↑(k+1 : ℕ) : ℝ) / n) • (g : X) + x := by
        change (↑((n : ℝ)⁻¹ • g) : X) + _ = _
        rw [lp.coeFn_smul, ← add_assoc, ← add_smul, Nat.cast_succ, add_div,
          one_div, add_comm ((n : ℝ)⁻¹)]
      rw [← eq] at landing ⊢
      exact smul_mem_localOrbit (ih (Nat.le_of_succ_le hk)) step (sub landing)
  simpa only [div_self pos.ne', one_smul] using walk n le_rfl

theorem turbulent : Expected.turbulent := by
  have cg : ContinuousSMul G X := by
    constructor
    have h : Continuous (fun g : G => (g.toAdd : X)) := cont
    exact (h.comp continuous_fst).add continuous_snd
  refine ⟨polish, show PolishSpace G from polish, inferInstance, cg,
    fun x => ⟨denseOrbit x, meagreOrbit x⟩, ?_⟩
  intro x U hu hx V hv one _
  obtain ⟨C, ⟨hn, hc⟩, sub⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).mem_iff.mp (hu.mem_nhds hx)
  have incl : interior C ∩ MulAction.orbit G x ⊆ localOrbit x U V := by
    rintro _ ⟨hy, g, rfl⟩
    exact reach (mem_of_mem_nhds hn) hc sub hv one g.toAdd (interior_subset hy)
  refine ⟨x, interior_maximal (t := interior C) ?_ isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hn)⟩
  intro y hy
  exact closure_mono incl (isOpen_interior.inter_closure ⟨hy, denseOrbit x y⟩)

end PC2D1.FND06.SummableAction

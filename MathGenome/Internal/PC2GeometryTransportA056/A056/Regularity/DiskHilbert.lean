import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskHilbert
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskSobolevData
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace A056.Disk
variable {m q : ℕ} (D : Disk m)

private theorem testFunctional (i : Fin m) (j : Fin q) (φ : E m → ℝ) (h : D.IsTest φ) :
    ∃ z : D.Pair q, ∀ u : D.Pair q, ⟪z, u⟫_ℝ =
      (∫ x, u.fst x j * partialD φ i x ∂D.measure) +
      (∫ x, u.snd x i j * φ x ∂D.measure) := by
  let e : E q := EuclideanSpace.single j 1
  let b : Jacobian m q := PiLp.single 2 i e
  have he (x : E q) : ⟪e, x⟫_ℝ = x j := by simp [e, EuclideanSpace.inner_single_left]
  have hb (x : Jacobian m q) : ⟪b, x⟫_ℝ = x i j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [b, he]
    · intro k _ hk
      simp [b, hk]
    · simp
  letI : IsFiniteMeasureOnCompacts D.measure := by unfold measure; infer_instance
  have hd : Continuous (partialD φ i) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialD φ i) := h.2.1.fderiv_apply ℝ _
  let f := fun x => partialD φ i x • e
  let g := fun x => φ x • b
  have hf : MemLp f 2 D.measure :=
    (hd.smul continuous_const).memLp_of_hasCompactSupport
      (hs.comp_left (g := fun t : ℝ => t • e) (zero_smul _ _))
  have hg : MemLp g 2 D.measure :=
    (h.1.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (h.2.1.comp_left (g := fun t : ℝ => t • b) (zero_smul _ _))
  refine ⟨WithLp.toLp 2 (hf.toLp f, hg.toLp g), fun u => ?_⟩
  rw [WithLp.prod_inner_apply]
  change ⟪hf.toLp f, u.fst⟫_ℝ + ⟪hg.toLp g, u.snd⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, show f x = partialD φ i x • e from rfl, real_inner_smul_left, he, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, show g x = φ x • b from rfl, real_inner_smul_left, hb, mul_comm]

private theorem graphSpace (q : ℕ) :
    ∃ V : Submodule ℝ (D.Pair q), ↑V = D.W12 q ∧ IsClosed (D.W12 q) := by
  choose z hz using fun (i : Fin m) (j : Fin q) (φ : E m → ℝ) (h : D.IsTest φ) =>
    testFunctional D i j φ h
  let V : Submodule ℝ (D.Pair q) :=
    ⨅ i, ⨅ j, ⨅ φ, ⨅ h, LinearMap.ker (innerSL ℝ (z i j φ h)).toLinearMap
  have eq : (V : Set (D.Pair q)) = D.W12 q := by
    ext u
    simp only [V, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, hz, add_eq_zero_iff_eq_neg,
      W12, Set.mem_ofPred_eq]
  refine ⟨V, eq, ?_⟩
  rw [← eq]
  simp only [V, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun φ =>
    isClosed_iInter fun h => (innerSL ℝ (z i j φ h)).isClosed_ker

private def testSpace (q : ℕ) : Submodule ℝ (D.Pair q) where
  carrier := D.testPairs q
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, ?_, ?_⟩, ?_, ?_⟩
    · simp [HasCompactSupport]
    · simp
    · exact Lp.coeFn_zero _ _ _
    · have hz : jacobian (0 : E m → E q) = 0 := by
        ext x i j
        simp [jacobian, partialD]
      rw [hz]
      exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro u v ⟨f, hf, hu, hu'⟩ ⟨g, hg, hv, hv'⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩, ?_, ?_⟩
    · exact (Lp.coeFn_add u.fst v.fst).trans (hu.add hv)
    · have hj : jacobian (f + g) = jacobian f + jacobian g := by
        funext x
        apply PiLp.ext
        intro i
        simp only [jacobian, partialD, fderiv_add (hf.1.differentiable (by simp) x)
          (hg.1.differentiable (by simp) x)]
        rfl
      rw [hj]
      exact (Lp.coeFn_add u.snd v.snd).trans (hu'.add hv')
  smul_mem' := by
    rintro c u ⟨f, hf, hu, hu'⟩
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.1.comp_left (g := fun x => c • x) (smul_zero _),
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩, ?_, ?_⟩
    · exact (Lp.coeFn_smul c u.fst).trans (hu.const_smul c)
    · have hj : jacobian (c • f) = c • jacobian f := by
        funext x
        apply PiLp.ext
        intro i
        simp only [jacobian, partialD, fderiv_const_smul (hf.1.differentiable (by simp) x)]
        rfl
      rw [hj]
      exact (Lp.coeFn_smul c u.snd).trans (hu'.const_smul c)

theorem closedGraph : DiskHilbertSpec.closedGraph := by
  intro m D q S h
  rcases h with rfl | rfl
  · exact graphSpace D q
  obtain ⟨V, he, hc⟩ := graphSpace D q
  refine ⟨V ⊓ (testSpace D q).topologicalClosure, ?_, hc.inter isClosed_closure⟩
  change (V : Set (D.Pair q)) ∩ closure (D.testPairs q) = _
  rw [he]
  rfl

private theorem weakBall {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (u : ℕ → H) (R : ℝ) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (v : H) (σ : ℕ → ℕ), ‖v‖ ≤ R ∧ StrictMono σ ∧
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (u (σ n))) atTop (𝓝 (f v)) := by
  let w : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (toDual ℝ H (u n))
  have hw : ∀ n, w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    intro n
    change toDual ℝ H (u n) ∈ Metric.closedBall (0 : StrongDual ℝ H) R
    simpa [Metric.mem_closedBall] using hu n
  obtain ⟨g, hg, σ, hs, ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 R) hw
  let v := (toDual ℝ H).symm g.toStrongDual
  refine ⟨v, σ, ?_, hs, ?_⟩
  · change g.toStrongDual ∈ Metric.closedBall 0 R at hg
    simpa [v, Metric.mem_closedBall] using hg
  intro f
  let y := (toDual ℝ H).symm f
  have e (x : H) : f x = ⟪x, y⟫_ℝ := by rw [real_inner_comm, toDual_symm_apply]
  simp only [e]
  rw [show ⟪v, y⟫_ℝ = g y from toDual_symm_apply]
  exact ((WeakDual.eval_continuous (𝕜 := ℝ) y).tendsto g).comp ht

theorem energy_lsc : DiskHilbertSpec.energy_lsc := by
  intro m q D u v h a ha
  have ht := h (innerSL ℝ v.snd)
  change Tendsto (fun n => ⟪v.snd, (u n).snd⟫_ℝ) atTop (𝓝 ⟪v.snd, v.snd⟫_ℝ) at ht
  rw [real_inner_self_eq_norm_sq] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds (show (a + ‖v.snd‖ ^ 2) / 2 < ‖v.snd‖ ^ 2 by linarith))] with n hn
  have hp := sq_nonneg ‖v.snd - (u n).snd‖
  rw [norm_sub_sq_real] at hp
  linarith

theorem compactness : DiskHilbertSpec.compactness := by
  intro m q D S hS u R hu hb
  obtain ⟨V, rfl, hc⟩ := closedGraph D q S hS
  letI : CompleteSpace V := hc.completeSpace_coe
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  letI : SFinite D.measure := by unfold measure; infer_instance
  letI : SecondCountableTopology (D.Pair q) := by infer_instance
  let w : ℕ → V := fun n => ⟨u n, hu n⟩
  obtain ⟨v, σ, hv, hs, ht⟩ := weakBall w R hb
  have hg : ∀ f : Lp (Jacobian m q) 2 D.measure →L[ℝ] ℝ,
      Tendsto (fun n => f (u (σ n)).snd) atTop (𝓝 (f v.val.snd)) :=
    fun f => ht (f.comp ((WithLp.sndL 2 ℝ _ _).comp V.subtypeL))
  refine ⟨v, σ, v.property, hv, hs, fun f => ht (f.comp ((WithLp.fstL 2 ℝ _ _).comp V.subtypeL)), hg, ?_⟩
  have bd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖(u (σ n)).snd‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (a := R^2) (Eventually.of_forall fun n =>
      pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le _ _).trans (hb (σ n))) 2)
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  exact le_liminf_of_le bd.isCoboundedUnder_ge
    ((energy_lsc D (u ∘ σ) v hg a ha).mono fun _ h => h.le)

end A056.Disk

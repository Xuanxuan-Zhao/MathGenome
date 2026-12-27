import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.HahnBanach

noncomputable section
open MeasureTheory Filter TopologicalSpace P102.U4 Set
open scoped Topology
namespace JointAnalysis.AN11.VectorIntegral
open VectorIntegralSpec
variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem map : mapType := by
  intro d E _ _ _ F _ _ _ μ f z h T L
  exact h (L.comp T)

theorem scalar : scalarType := by
  intro d μ f z h
  exact h (ContinuousLinearMap.id ℂ ℂ)

private lemma approx (K : Set (Space d)) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∃ t : SimpleFunc (Space d) (Space d), ∀ x ∈ K, t x ∈ K ∧ dist x (t x) < ε := by
  suffices ∃ (t : SimpleFunc (Space d) (Space d)) (s : Set (Space d)), MeasurableSet s ∧
      K ⊆ s ∧ ∀ x ∈ s, t x ∈ K ∧ dist x (t x) < ε by
    obtain ⟨t,s,_,hs,h⟩ := this
    exact ⟨t, fun x hx => h x (hs hx)⟩
  apply IsCompact.induction_on (p := fun A =>
    ∃ (t : SimpleFunc (Space d) (Space d)) (s : Set (Space d)), MeasurableSet s ∧
      A ⊆ s ∧ ∀ x ∈ s, t x ∈ K ∧ dist x (t x) < ε) hK
  · exact ⟨0, ∅, by simp⟩
  · rintro A B h ⟨t,s,m,i,j⟩
    exact ⟨t,s,m,h.trans i,j⟩
  · rintro A B ⟨t,s,m,i,j⟩ ⟨u,r,n,k,l⟩
    refine ⟨t.piecewise s m u, s ∪ r, m.union n, union_subset_union i k, fun x hx => ?_⟩
    by_cases h : x ∈ s
    · simpa [SimpleFunc.piecewise_apply,h] using j x h
    · simpa [SimpleFunc.piecewise_apply,h] using l x (hx.resolve_left h)
  · intro x hx
    exact ⟨Metric.ball x ε, nhdsWithin_le_nhds (Metric.ball_mem_nhds x he),
      SimpleFunc.const _ x, Metric.ball x ε, Metric.isOpen_ball.measurableSet,
      Subset.rfl, fun y hy => ⟨hx, hy⟩⟩

theorem tags : tagsType := by
  intro d K hK
  obtain ⟨u,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose t ht using fun n => approx K hK (u n) (hu'.1 n)
  refine ⟨t, fun n x hx => (ht n x hx).1, fun ε he => ?_⟩
  filter_upwards [hu'.2.eventually (gt_mem_nhds he)] with n hn x hx
  exact (ht n x hx).2.trans hn

/-- Fine sequences can be chosen with each tag in its own cell. -/
theorem taggedPartitions (K : Set (Space d)) (hK : IsCompact K) :
    ∃ t, Fine K t ∧ ∀ n x, t n (t n x) = t n x := by
  classical
  obtain ⟨u,hu⟩ := tags K hK
  let A := fun n => Set.range (u n)
  let g := fun n => (A n).piecewise id (u n)
  have hg (n : ℕ) (x : Space d) : g n x ∈ A n := by
    by_cases hx : x ∈ A n
    · simp [g, hx]
    · rw [show g n x = u n x from Set.piecewise_eq_of_notMem _ _ _ hx]
      exact ⟨x,rfl⟩
  let t : ℕ → SimpleFunc (Space d) (Space d) := fun n =>
    { toFun := g n
      measurableSet_fiber' := fun y =>
        (measurable_id.piecewise (u n).finite_range.measurableSet (u n).measurable)
          (measurableSet_singleton y)
      finite_range' := (u n).finite_range.subset (Set.range_subset_iff.mpr (hg n)) }
  refine ⟨t, ⟨?_,?_⟩, ?_⟩
  · intro n x hx
    change g n x ∈ K
    by_cases h : x ∈ A n
    · simpa [g,h] using hx
    · simpa [g,h] using hu.1 n x hx
  · intro ε he
    filter_upwards [hu.2 ε he] with n hn x hx
    change dist x (g n x) < ε
    by_cases h : x ∈ A n
    · simpa [g,h] using he
    · simpa [g,h] using hn x hx
  · intro n x
    change g n (g n x) = g n x
    exact Set.piecewise_eq_of_mem _ _ _ (hg n x)

private lemma algebraicDual (q : Seminorm ℂ E) (x : E) :
    ∃ L : E →ₗ[ℂ] ℂ, ‖L x‖ = q x ∧ ∀ y, ‖L y‖ ≤ q y := by
  let := q.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun c y => (map_smul_eq_mul q c y).le }
  obtain ⟨L,hL,hx⟩ := exists_dual_vector'' ℂ x
  refine ⟨L.toLinearMap, ?_, fun y => (L.le_opNorm y).trans ?_⟩
  · change ‖L x‖ = ‖x‖
    rw [hx, RCLike.norm_ofReal, abs_norm]
  · exact (mul_le_mul_of_nonneg_right hL (norm_nonneg y)).trans (one_mul _).le

variable [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]

omit [IsUniformAddGroup E] in
private lemma dual (q : Seminorm ℂ E) (hq : Continuous q) (x : E) :
    ∃ L : E →L[ℂ] ℂ, ‖L x‖ = q x ∧ ∀ y, ‖L y‖ ≤ q y := by
  obtain ⟨L,hx,h⟩ := algebraicDual q x
  refine ⟨⟨L, ?_⟩, hx, h⟩
  apply (PolynormableSpace.withSeminorms ℂ E).continuous_normedSpace_rng ℂ L
  exact ⟨{⟨q,hq⟩}, 1, by simp; exact h⟩

theorem unique : uniqueType := by
  intro d E _ _ _ _ _ _ μ f z w hz hw
  have h : Tendsto (fun _ : ℕ => z) atTop (𝓝 w) := by
    apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
    intro q ε he
    obtain ⟨L,hL,_⟩ := dual q.val q.property (z-w)
    apply Eventually.of_forall
    intro n
    change q.val (z-w) < ε
    rw [← hL, map_sub, hz L, hw L, sub_self, norm_zero]
    exact he
  exact tendsto_nhds_unique tendsto_const_nhds h

variable {K : Set (Space d)} {f : Space d → E}

omit [IsUniformAddGroup E] [PolynormableSpace ℂ E] in
private lemma sum_scalar (hK : IsCompact K) (t : SimpleFunc (Space d) (Space d))
    (L : E →L[ℂ] ℂ) :
    IntegrableOn (fun x => L (f (t x))) K ∧
    L (sum K f t) = ∫ x in K, L (f (t x)) := by
  classical
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let g := fun y => (t ⁻¹' {y}).indicator (fun _ => L (f y))
  have h : (fun x => L (f (t x))) = fun x => ∑ y ∈ t.range, g y x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (t x) (t.mem_range_self x)]
    · simp [g]
    · intro y _ hy
      simp [g, Ne.symm hy]
  have hi : ∀ y ∈ t.range, Integrable (g y) (volume.restrict K) :=
    fun y _ => (integrable_const _).indicator (t.measurableSet_preimage {y})
  rw [h]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, VectorIntegralSpec.sum, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul, Complex.coe_smul]
  exact (integral_indicator_const _ (t.measurableSet_preimage {y})).symm

variable {t : ℕ → SimpleFunc (Space d) (Space d)}

omit [PolynormableSpace ℂ E] in
private lemma errorBound (hK : IsCompact K) (hf : ContinuousOn f K) (ht : Fine K t)
    (q : Seminorm ℂ E) (hq : Continuous q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ q y) →
      ‖L (sum K f (t n)) - ∫ x in K, L (f x)‖ < ε := by
  obtain ⟨r, hr, hrε⟩ := exists_pos_mul_lt he (volume.real K)
  have hu := uniformContinuousOn_iff_restrict.mp (hK.uniformContinuousOn_of_continuous hf)
  have hm : {p : E × E | q (p.1 - p.2) < r} ∈ uniformity E := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    exact ⟨_, Seminorm.ball_mem_nhds hq hr, fun p hp => q.mem_ball_zero.mp hp⟩
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp (Filter.mem_map.mp (hu hm))
  filter_upwards [ht.2 δ hδ] with n hn L hL
  obtain ⟨hi,hs⟩ := sum_scalar (f := f) hK (t n) L
  rw [hs, ← integral_sub (g := fun x => L (f x)) hi ((L.continuous.comp_continuousOn hf).integrableOn_compact hK)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (C := r) ?_) ((mul_comm _ _).trans_lt hrε)
  intro x hx
  rw [← map_sub]
  refine (hL _).trans (le_of_lt ?_)
  exact h (a := ⟨t n x, ht.1 n x hx⟩) (b := ⟨x,hx⟩) (by
    change dist (t n x) x < δ
    rw [dist_comm]
    exact hn x hx)

private lemma limit_exists [CompleteSpace E] (hK : IsCompact K) (hf : ContinuousOn f K)
    (ht : Fine K t) : ∃ z, Represents (volume.restrict K) f z := by
  let s := fun n => sum K f (t n)
  have hc : CauchySeq s := by
    refine (IsUniformAddGroup.cauchy_map_iff_tendsto atTop s).mpr ⟨inferInstance, ?_⟩
    apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
    intro q ε he
    have h := errorBound hK hf ht q.val q.property (half_pos he)
    filter_upwards [Eventually.prod_mk h h] with p hp
    obtain ⟨L,hL,hl⟩ := dual q.val q.property (s p.1 - s p.2)
    change q.val (s p.1 - s p.2 - 0) < ε
    rw [sub_zero, ← hL, map_sub]
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in K, L (f x)) _)
      ((add_lt_add (hp.1 L hl) (by rw [norm_sub_rev]; exact hp.2 L hl)).trans_eq
        (add_halves ε))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun L => tendsto_nhds_unique ((L.continuous.tendsto z).comp hz) ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [errorBound hK hf ht ((normSeminorm ℂ ℂ).comp L.toLinearMap)
    L.continuous.norm he] with n hn
  rw [dist_eq_norm]
  exact hn L (fun _ => le_rfl)

theorem compact : compactType := by
  intro d E _ _ _ _ _ _ K hK f hf
  obtain ⟨u,hu,_⟩ := taggedPartitions K hK
  obtain ⟨z,hz⟩ := limit_exists hK hf hu
  refine ⟨z,hz,?_,?_⟩
  · intro t ht
    apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
    intro q ε he
    filter_upwards [errorBound hK hf ht q.val q.property he] with n hn
    obtain ⟨L,hL,hl⟩ := dual q.val q.property (sum K f (t n) - z)
    change q.val (sum K f (t n) - z) < ε
    rw [← hL, map_sub, hz L]
    exact hn L hl
  · intro q hq
    obtain ⟨L,hL,hl⟩ := dual q hq z
    rw [← hL, hz L]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
        ((hq.comp_continuousOn hf).integrableOn_compact hK)
        (Eventually.of_forall fun x => hl (f x)))

theorem integral : integralType := by
  intro d E _ _ _ _ _ _ f hf hc
  obtain ⟨z,hz,ht,hq⟩ := compact (tsupport f) hc f hf.continuousOn
  refine ⟨z, fun L => (hz L).trans ?_, ht, fun q h => (hq q h).trans_eq ?_⟩
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

theorem step : stepType := by
  intro d m S _ K hK f hf
  let : PolynormableSpace ℂ (FixedSupport m ℂ S) :=
    (ContDiffMapSupportedIn.withSeminorms ℂ (Space m) ℂ ⊤ S).toPolynormableSpace
  exact compact K hK f hf

end JointAnalysis.AN11.VectorIntegral

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HeatExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatEdgeExample
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FaceBasis
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace FourVolumes.EQ01.HeatEdgeExample
open Spatial.Spec Modes.Spec Triple.Spec HeatExpansion.Spec Real Filter Set FaceBasis
open MeasureTheory hiding Lp
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

private abbrev A : Fin 1 → ℝ := fun _ => π
private def mode (j : ℕ) : Mode 1 := fun _ => ⟨j+1, by omega⟩
private lemma kpos (j : ℕ) : 0 < k j := by unfold k; positivity

private lemma formula (j : ℕ) (x : Space 1) : wave A (mode j) x = sine j (x 0) := by
  simp [wave, factor, A, mode, sine, k, mul_div_cancel_right₀ _ pi_ne_zero]

private lemma dom : (interval : Set (Space 1)) = face A := by
  ext x
  exact ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩

private lemma meas : domainMeasure interval = measure A :=
  congrArg volume.restrict dom

private lemma lip : P201.IsBoundedLipschitzOpen interval := by
  have h := P102.Sobolev.Geometry.interval_union_lipschitz (fun _ : Fin 1 => (0 : ℝ)) A
    (fun _ => pi_pos) (by
      intro i j h
      cases i <;> cases j <;> simp [A, pi_ne_zero, Ne.symm pi_ne_zero] at h ⊢
      all_goals exact Subsingleton.elim _ _) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  simp only [A, iUnion_const] at h
  change P102.Sobolev.Geometry.IsLipschitzOpen
    {z | P201.graphFrame 0 z 0 ∈ Ioo 0 π}
  have he (z : P102.U4.GraphPieces.Ambient 0) : P201.graphFrame 0 z 0 = z.ofLp.2 := by
    let c := P102.Trace.Ordinary.alignedCoordinates 0
    exact (P102.Trace.Ordinary.alignedCoordinates_height 0 (c.symm z)).symm.trans
      (congrArg (fun w => w.ofLp.2) (c.apply_symm_apply z))
  simp_rw [he]
  exact h

private lemma ends (j : ℕ) {a : ℝ} (ha : a ∈ ({0, π} : Set ℝ)) : sin (k j * a) = 0 := by
  rcases ha with rfl | ha
  · simp
  · rw [mem_singleton_iff.mp ha]; exact sin_nat_mul_pi _

theorem corners : Spec.corners := by
  intro a ha
  have side (t : ℝ) (ht : 0 < t) : temperature t a = 0 := by
    simp [temperature, ht.ne', term, ends _ ha]
  refine ⟨by unfold temperature; simpa using
    (tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[Ioo 0 π] a)), side, ?_⟩
  exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => (side t ht).symm)

theorem uniform : Spec.uniform := by
  intro t ht
  unfold temperature
  simp only [ht.ne', ↓reduceIte]
  apply tendstoUniformly_tsum_nat ((summable_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left (4 / π))
  intro j s
  have hk : 1 ≤ k j := by simp [k]
  have he : exp (-ev j * t) ≤ exp (-t) ^ j := by
    rw [← exp_nat_mul, exp_le_exp]
    have hj : (j : ℝ) ≤ ev j := by unfold ev k; push_cast; nlinarith
    nlinarith
  unfold term
  split
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div (sin _), abs_of_pos (exp_pos _),
      abs_of_pos (kpos j), abs_of_pos (show (0:ℝ) < 4 / π by positivity)]
    have hs : |sin (k j * s)| / k j ≤ 1 := (div_le_one (kpos j)).mpr
      ((abs_sin_le_one _).trans hk)
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hs) he (by positivity) (by positivity)
  · rw [norm_zero]; positivity

private lemma zero_boundary (j : ℕ) {x : Space 1}
    (hx : x ∈ frontier (interval : Set (Space 1))) : wave A (mode j) x = 0 := by
  have hc : x 0 ∈ Icc 0 π := closure_minimal
    (show (interval : Set (Space 1)) ⊆ {x | x 0 ∈ Icc 0 π} from fun _ h => Ioo_subset_Icc_self h)
    (isClosed_Icc.preimage (by fun_prop : Continuous fun x : Space 1 => x 0)) hx.1
  have hn : x 0 ∉ Ioo 0 π := by rw [frontier, interval.isOpen.interior_eq] at hx; exact hx.2
  have ha : x 0 ∈ ({0, π} : Set ℝ) := by
    simp only [mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff] at *
    grind
  rw [formula, sine, ends j ha, mul_zero]

open P102.U4 in
private lemma smoothClass (f : Spatial.Spec.Space 1 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ u : H ℝ interval 1, ⇑(P201.hUnderlying interval 1 u) =ᵐ[domainMeasure interval] f ∧
      ⇑(P201.hFirstDerivative u 0) =ᵐ[domainMeasure interval] part 0 f := by
  have : IsFiniteMeasure (domainMeasure interval) := by rw [meas]; infer_instance
  have hm (α : SobolevIndex 1 1) : MemLp (P102.U4.multiPartial f α.val) 2
      (domainMeasure interval) := by
    rw [meas]
    apply continuous_mem
    by_cases h : α.val.card = 0
    · simpa [Multiset.card_eq_zero.mp h, P102.U4.multiPartial, partialWord] using hf.continuous
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp (show α.val.card = 1 from by
      have := α.property; omega)
    simp only [hi, P102.U4.multiPartial, Multiset.sort_singleton]
    exact (smooth_part i hf).continuous
  let v (α : SobolevIndex 1 1) := (hm α).toLp _
  have hv (α : SobolevIndex 1 1) : ⇑(v α) =ᵐ[domainMeasure interval]
      P102.U4.multiPartial f α.val := (hm α).coeFn_toLp
  have hz : ⇑(v (zeroSobolevIndex 1 1)) =ᵐ[domainMeasure interval] f := by
    simpa [zeroSobolevIndex, P102.U4.multiPartial, partialWord] using hv (zeroSobolevIndex 1 1)
  have hmem : WithLp.toLp 1 v ∈ sobolevSubmodule ℝ interval 1 2 := by
    apply (mem_sobolevSubmodule_iff interval 1 2 _).mpr
    intro α
    apply (distributionPartial_eq_regularLp_iff interval 2 α.val (v (zeroSobolevIndex 1 1))
      (v α)).mp
    have hreg := (regular_injectivity 1 ℝ interval _ _
      (domainLp_locallyIntegrable interval 2 (v (zeroSobolevIndex 1 1)))
      (hf.continuous.continuousOn.locallyIntegrableOn interval.isOpen.measurableSet)).mpr hz
    rw [hreg, derivative_classicalCompatibility 1 ℝ interval α.val f
      (hf.of_le (by simp)).contDiffOn]
    exact ((regular_injectivity 1 ℝ interval _ _ (domainLp_locallyIntegrable interval 2 (v α))
      ((show IntegrableOn _ (interval : Set (Spatial.Spec.Space 1)) volume from (hm α).integrable (by norm_num)).locallyIntegrableOn)).mpr (hv α)).symm
  let w : Sobolev ℝ interval 1 2 := ⟨_, hmem⟩
  refine ⟨(P201.hToW ℝ interval 1).symm w, ?_, ?_⟩
  · change ⇑(sobolevUnderlying ((P201.hToW ℝ interval 1) ((P201.hToW ℝ interval 1).symm w))) =ᵐ[_] _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  · change ⇑(sobolevDerivative ((P201.hToW ℝ interval 1) _) ⟨{0}, by simp⟩) =ᵐ[_] _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h := hv ⟨{0}, by simp⟩
    simp only [P102.U4.multiPartial, Multiset.sort_singleton] at h
    exact h

private abbrev embed := P201.hZeroUnderlying (𝕜 := ℝ) interval
private abbrev Wv (j : ℕ) := wave A (mode j)

private lemma makeMode (j : ℕ) :
    ∃ u : H10 ℝ interval, ⇑(embed u) =ᵐ[domainMeasure interval] Wv j ∧
      ∀ᵐ x ∂domainMeasure interval, P201.hGradient u.val x 0 = part 0 (Wv j) x := by
  obtain ⟨u, hu, hd⟩ := smoothClass (Wv j) (smooth_wave _)
  obtain ⟨T, ht, hker⟩ := P201.Trace.ordinary_trace interval lip
  have hz : T u = 0 := by
    apply MeasureTheory.Lp.ext
    apply (ht u _ (smooth_wave _) hu).trans
    apply EventuallyEq.trans _ (MeasureTheory.Lp.coeFn_zero _ _ _).symm
    filter_upwards [P102.Trace.Ordinary.boundaryMeasure_ae_frontier interval] with x hx
    exact zero_boundary j hx
  have hm : u ∈ P201Specs.hZeroSubmodule ℝ interval := by rw [← hker]; exact hz
  refine ⟨⟨u, hm⟩, hu, ?_⟩
  have hg : ⇑(P201.hGradient u) =ᵐ[domainMeasure interval]
      fun x => WithLp.toLp 2 (fun i => P201.hFirstDerivative u i x) := MemLp.coeFn_toLp _
  filter_upwards [hg, hd] with x hx h
  rw [hx]
  exact h

private lemma pairing {u v : Lp ℝ interval 2} {j : ℕ} {f : Space 1 → ℝ}
    (hu : ⇑u =ᵐ[domainMeasure interval] Wv j) (hv : ⇑v =ᵐ[domainMeasure interval] f) :
    inner ℝ u v = coeff A (mode j) f := by
  rw [L2.inner_def]
  unfold coeff
  rw [← meas]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy, real_inner_comm]
  rfl

private lemma eigenMode (j : ℕ) (u : H10 ℝ interval)
    (hu : ⇑(embed u) =ᵐ[domainMeasure interval] Wv j)
    (hd : ∀ᵐ x ∂domainMeasure interval, P201.hGradient u.val x 0 = part 0 (Wv j) x)
    (v : H10 ℝ interval) :
    inner ℝ (P201.hGradient u.val) (P201.hGradient v.val) =
      ev j * inner ℝ (embed u) (embed v) := by
  let F := P201.hGradient u.val
  let L : Hminus1 ℝ interval := ev j • (innerSL ℝ (embed u)).comp embed
  rw [L2.inner_def]
  apply P201.InteriorTesting.energyTesting (by decide : 1 ≤ 1) interval F L _ v
  intro φ w hw
  rw [P201.InteriorTesting.negativeDivergenceDistribution_pairing]
  change (∫ x, inner ℝ (F x) (P201.gradient φ x) ∂domainMeasure interval) =
    ev j * inner ℝ (embed u) (embed w)
  have hw' : ⇑(embed w) =ᵐ[domainMeasure interval] φ := by
    change embed w = _ at hw
    rw [hw]
    exact P102.U4.testToDomainLp_ae _ _ _
  rw [pairing hu hw', coeff_full (φ.tsupport_subset.trans dom.subset)]
  have h : (∫ x, inner ℝ (F x) (P201.gradient φ x) ∂domainMeasure interval) =
      ∫ x, part 0 (Wv j) x • part 0 (φ : Space 1 → ℝ) x := by
    trans ∫ x, part 0 (Wv j) x • part 0 (φ : Space 1 → ℝ) x ∂domainMeasure interval
    · apply integral_congr_ae
      filter_upwards [hd] with x hx
      rw [PiLp.inner_apply, Fin.sum_univ_one, real_inner_comm]
      change F x 0 * _ = _
      change F x 0 = _ at hx
      rw [hx]; rfl
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (part 0 (φ : Space 1 → ℝ)) from
        fun h => hx (φ.tsupport_subset (part_support 0 h))), smul_zero]
  rw [h, parts (smooth_part 0 (smooth_wave _)) φ.contDiff φ.hasCompactSupport]
  have he (x : Space 1) : part 0 (part 0 (Wv j)) x = -ev j * Wv j x := by
    rw [part_twice_wave]
    simp [ev, k, mode, A, mul_div_cancel_right₀ _ pi_ne_zero]
  simp_rw [he, mul_smul, neg_smul, integral_neg, neg_neg, integral_smul]
  rfl

private lemma constantCoeff (j : ℕ) : coeff A (mode j) (fun _ => (1:ℝ)) = amplitude j := by
  let e := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  have h := (PiLp.volume_preserving_toLp (Fin 1)).restrict_preimage_emb
    e.measurableEmbedding (face A)
  have he : WithLp.toLp 2 ⁻¹' face A = univ.pi (fun i => Ioo 0 (A i)) := by
    ext x
    simp [face, Set.mem_pi]
  rw [he, show (volume : Measure (Fin 1 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi] at h
  unfold coeff FaceBasis.measure
  rw [← h.integral_comp e.measurableEmbedding]
  simp only [wave, smul_eq_mul, mul_one]
  rw [integral_fintype_prod_eq_prod (fun i t => factor (A i) (mode j i) t), Fin.prod_univ_one]
  change (∫ s in Ioo 0 π, √(2 / π) * sin (k j * π / π * s)) = _
  rw [mul_div_cancel_right₀ _ pi_ne_zero, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left sin (kpos j).ne', integral_sin, mul_zero, cos_zero,
    show cos (k j * π) = (-1:ℝ)^(j+1) from cos_nat_mul_pi _, smul_eq_mul]
  unfold amplitude
  split
  · next ho => rw [ho.neg_one_pow]; ring
  · next ho => rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow]; ring

private lemma ontoMode (p : Mode 1) : ∃ j, mode j = p := by
  refine ⟨(p 0).val - 1, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  apply Subtype.ext
  exact Nat.sub_add_cancel (p 0).property

theorem basis : Spec.basis := by
  choose e he hd using makeMode
  have hm : MemLp (fun _ : Space 1 => (1:ℝ)) 2 (domainMeasure interval) := by
    rw [meas]
    exact continuous_mem continuous_const
  refine ⟨e, ?_, fun j => (he j).trans (Eventually.of_forall (formula j)),
    hm.toLp _, hm.coeFn_toLp, fun j => (pairing (he j) hm.coeFn_toLp).trans (constantCoeff j)⟩
  refine ⟨⟨WithLp.toLp 2 (fun _ => π/2), show π/2 ∈ Ioo (0:ℝ) π from
    ⟨by positivity, by linarith [pi_pos]⟩⟩, lip, ?_, ?_, fun j => pow_pos (kpos j) 2, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have hij : mode i = mode j ↔ i = j := by
      constructor
      · intro h
        exact Nat.succ.inj (congrArg (fun p : Mode 1 => (p 0).val) h)
      · exact congrArg mode
    exact (pairing (he i) (he j)).trans (by
      simp only [(orthogonality (by decide : 1 ≤ 1) A (fun _ => pi_pos) (mode i) (mode j)).2, hij])
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hmy : MemLp (⇑y) 2 (measure A) := by
      rw [← meas]; exact MeasureTheory.Lp.memLp y
    have hz : ⇑y =ᵐ[measure A] 0 := by
      apply completeness (by decide : 1 ≤ 1) A (fun _ => pi_pos) _ hmy
      intro p
      obtain ⟨j, rfl⟩ := ontoMode p
      rw [← pairing (he j) (EventuallyEq.refl _ (⇑y))]
      exact hy (embed (e j)) (Submodule.subset_span (Set.mem_range_self j))
    rw [← meas] at hz
    exact MeasureTheory.Lp.ext (hz.trans (MeasureTheory.Lp.coeFn_zero _ _ _).symm)
  · intro j v
    exact eigenMode j (e j) (he j) (hd j) v

private lemma factorization (j : ℕ) (t s : ℝ) :
    exp (-ev j * t) * (amplitude j * sine j s) = term j t s := by
  unfold amplitude sine term
  split
  · linear_combination (2 * sin (k j * s) * exp (-ev j * t) / k j) *
      (Real.sq_sqrt (show 0 ≤ 2 / π by positivity))
  · ring

private lemma partialValues (e : ℕ → H10 ℝ interval) (g : Lp ℝ interval 2)
    (he : ∀ j, ⇑(embed (e j)) =ᵐ[domainMeasure interval] fun x => sine j (x 0))
    (hc : ∀ j, coefficient e g j = amplitude j) (t : ℝ) (m : ℕ) :
    ⇑(embed (partialHeat e ev g m t)) =ᵐ[domainMeasure interval]
      fun x => ∑ j ∈ Finset.range m, term j t (x 0) := by
  let f (j : ℕ) := exp (-ev j * t) • (amplitude j • embed (e j))
  have hf (j : ℕ) : ⇑(f j) =ᵐ[domainMeasure interval] fun x => term j t (x 0) := by
    apply (MeasureTheory.Lp.coeFn_smul _ _).trans
    filter_upwards [MeasureTheory.Lp.coeFn_smul (amplitude j) (embed (e j)), he j] with x hx hy
    simp only [Pi.smul_apply, hx, hy, smul_eq_mul]
    exact factorization j t (x 0)
  simp only [partialHeat, map_sum, map_smul, hc]
  apply (MeasureTheory.Lp.coeFn_fun_finsetSum (Finset.range m) f).trans
  filter_upwards [ae_all_iff.mpr hf] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j

theorem solution : Spec.solution := by
  intro T
  obtain ⟨e, hb, he, g, hg, hc⟩ := basis
  obtain ⟨i, hi, p, r, hr, h0, hconv, _, _, hs, _⟩ := HeatExpansion.heatSeries hb g T
  refine ⟨i, g, p, r, hi, hg, hs, hr, h0, ?_, ?_⟩
  · have h := hr.1 0 (left_mem_Icc.mpr T.property.le)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE T.property, h0] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simpa [temperature, h0] using hg
  rw [hi] at hconv
  obtain ⟨n, hn, ha⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hconv.tendsto_at ht)).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr (partialValues e g he hc t)] with x hx hvals
  exact tendsto_nhds_unique hx (((uniform t h).tendsto_at (x 0) |>.comp hn.tendsto_atTop).congr'
    (Eventually.of_forall fun m => (hvals (n m)).symm))

end FourVolumes.EQ01.HeatEdgeExample

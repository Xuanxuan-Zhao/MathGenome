import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAreaNecessary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAreaDiscrete
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBalancedApprox
import Batteries.Tactic.OpenPrivate
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal
namespace A056.Geometry
open Approx
open private comparisonBall from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAreaMaximizer
namespace Minkowski
variable {n m : ℕ}

private lemma finiteAtoms (μ : Measure (S n)) [IsFiniteMeasure μ] (h : μ.support.Finite) :
    ∃ (s : Finset (S n)) (w : S n → ℝ), (∀ u ∈ s, 0 < w u) ∧ μ = atoms s w := by
  classical
  let w := fun u : S n => μ.real {u}
  have aux (s : Finset (S n)) : μ.restrict (s : Set (S n)) = atoms s w := by
    unfold atoms
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.coe_insert, ← singleton_union, Measure.restrict_union
        (by simpa using ha) s.measurableSet, Measure.restrict_singleton, ih,
        Finset.sum_insert ha]
      simp [w, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨h.toFinset.filter (fun u => 0 < w u), w, fun u hu => (Finset.mem_filter.mp hu).2, ?_⟩
  have he := aux h.toFinset
  rw [Set.Finite.coe_toFinset, Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := μ.support) Measure.support_mem_ae] at he
  refine he.trans ?_
  unfold atoms
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro u hu hnu
  have hn : ¬ 0 < w u := fun hp => hnu (Finset.mem_filter.mpr ⟨hu,hp⟩)
  rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hn), zero_smul]

private lemma discrete (hm : 1 ≤ m) (s : Finset (S (m+1))) (w : S (m+1) → ℝ)
    (hw : ∀ u ∈ s, 0 < w u) (hz : (∫ u, u.val ∂atoms s w) = 0)
    (hs : Submodule.span ℝ (Subtype.val '' (s : Set (S (m+1)))) = ⊤) :
    ∃ (K : ConvexBody (E (m+1))) (t : ℝ), (0 : E (m+1)) ∈ K ∧
      (∫ u, bodySupport K u.val ∂atoms s w) ≤ 1 ∧
      0 < (∫ _ : S (m+1), (1 : ℝ) ∂atoms s w) ∧
      volume (closedBall (0 : E (m+1)) (∫ _ : S (m+1), (1 : ℝ) ∂atoms s w)⁻¹) ≤
        volume (K : Set (E (m+1))) ∧
      0 < t ∧ t ^ m * (((m+1 : ℕ) : ℝ) * volume.real (K : Set (E (m+1)))) = 1 ∧
      IsPolytope ((t • K : ConvexBody _) : Set (E (m+1))) ∧
      (interior ((t • K : ConvexBody _) : Set (E (m+1)))).Nonempty ∧
      (mixedAreaMeasure (fun _ : Fin m => t • K) : Measure (S (m+1))) = atoms s w := by
  classical
  let u : s → E (m+1) := fun i => i.val.val
  let v : s → ℝ := fun i => w i.val
  have hd : Module.finrank ℝ (E (m+1)) = m+1 := finrank_euclideanSpace_fin
  have hi : Function.Injective u := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hu (i : s) : ‖u i‖ = 1 := by simp [u]
  have hv (i : s) : 0 < v i := hw _ i.property
  have hr : Submodule.span ℝ (range u) = ⊤ := by
    rw [show range u = Subtype.val '' (s : Set (S (m+1))) from by
      ext x
      exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩, fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩]
    exact hs
  have hb : ∑ i, v i • u i = 0 := by
    rw [atomInt hw continuous_subtype_val] at hz
    exact (s.sum_coe_sort (fun x => w x • x.val)).trans hz
  obtain ⟨a,K,ha,han,hK,h0,hmax,hvol,hbud⟩ :=
    areaMaximizer u v (by omega) hi hu hr hv hb
  obtain ⟨_,_,_,t,ht,htv,hpol,hint,he⟩ :=
    (areaDiscrete u v hd hm hi hu hr hv hb).1 a K ha han hK h0 hmax
  rw [hd] at htv
  have hn : Nonempty (↥s) := by
    by_contra! h
    simp at han
  have hp := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  refine ⟨K,t,interior_subset h0,?_,?_,?_,ht,htv,hpol,hint,he.trans ?_⟩
  · rw [atomInt hw (F := fun x => bodySupport K x.val) ((continuous_bodySupport K).comp continuous_subtype_val)]
    exact (s.sum_coe_sort (fun x => w x * bodySupport K x.val)).symm.le.trans hbud
  · rw [atomInt hw continuous_const]
    simp only [smul_eq_mul,mul_one,← s.sum_coe_sort w]
    exact hp
  ·
    rw [atomInt hw continuous_const]
    simp only [smul_eq_mul,mul_one]
    rw [← s.sum_coe_sort w, comparisonBall hp]
    exact hvol
  · exact s.sum_coe_sort (fun x => ENNReal.ofReal (w x) • Measure.dirac x)

private lemma budgetBound (K : ConvexBody (E n)) (μ : Measure (S n)) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 < c) (hl : ∀ e : S n, c ≤ ∫ u, test e u ∂μ)
    (h0 : (0 : E n) ∈ K) (hb : (∫ u, bodySupport K u.val ∂μ) ≤ 1)
    {x : E n} (hx : x ∈ K) : ‖x‖ ≤ 1 / c := by
  by_cases h : x = 0
  · rw [h,norm_zero]
    positivity
  let e : S n := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) h⟩
  have he : ‖x‖ • e.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left (hl e) (norm_nonneg _)).trans (le_trans ?_ hb)
  rw [← integral_const_mul]
  apply integral_mono (intC (continuous_const.mul (test e).continuous))
    (intC ((continuous_bodySupport K).comp continuous_subtype_val))
  intro u
  change ‖x‖ * max ⟪u.val,e.val⟫ 0 ≤ bodySupport K u.val
  rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero,real_inner_comm,← real_inner_smul_left,he]
  exact max_le (inner_le_bodySupport hx _) (by simpa using inner_le_bodySupport h0 u.val)

private lemma scaleBound (hm : 1 ≤ m) {t a b : ℝ} (ht : 0 < t)
    (ha : 0 < a) (hab : a ≤ b) (he : t ^ m * (((m+1 : ℕ) : ℝ) * b) = 1) :
    t ≤ max 1 (1 / a) := by
  rcases le_total t 1 with h|h
  · exact h.trans (le_max_left _ _)
  apply le_max_of_le_right
  rw [le_div_iff₀ ha, ← he]
  have hpow : t ≤ t^m := by simpa using pow_le_pow_right₀ h hm
  exact mul_le_mul hpow (hab.trans (le_mul_of_one_le_left (ha.le.trans hab)
    (by norm_cast; omega))) ha.le (by positivity)

private def lowerVol (n : ℕ) (M : ℝ) : ℝ :=
  volume.real (ball (0 : E n) M⁻¹)

private lemma boundedDiscrete (hm : 1 ≤ m) (μ : Measure (S (m+1)))
    (hz : (∫ u, u.val ∂μ) = 0) {c M : ℝ} (hc : 0 < c)
    (hl : ∀ e : S (m+1), c ≤ ∫ u, test e u ∂μ)
    (hM : (∫ _, (1 : ℝ) ∂μ) ≤ M)
    (s : Finset (S (m+1))) (w : S (m+1) → ℝ) (hw : ∀ u ∈ s, 0 < w u)
    (he : μ = atoms s w) (hs : Submodule.span ℝ (Subtype.val '' (s : Set (S (m+1)))) = ⊤) :
    ∃ P : ConvexBody (E (m+1)),
      (P : Set (E (m+1))) ⊆ closedBall 0 (max 1 (1 / lowerVol (m+1) M) * (1 / c)) ∧
      (mixedAreaMeasure (fun _ : Fin m => P) : Measure (S (m+1))) = μ := by
  subst μ
  obtain ⟨K,t,h0,hb,hpos,hvol,ht,htv,_,_,heq⟩ := discrete hm s w hw hz hs
  have hp : 0 < lowerVol (m+1) M :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (inv_pos.mpr (hpos.trans_le hM))).ne'
      measure_ball_ne_top
  have hv : lowerVol (m+1) M ≤ volume.real (K : Set (E (m+1))) := by
    apply ENNReal.toReal_mono K.isCompact.measure_lt_top.ne
    exact (measure_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (inv_anti₀ hpos hM)))).trans hvol
  refine ⟨t • K,?_,heq⟩
  rw [ConvexBody.coe_smul]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul (scaleBound hm ht hp hv htv) (budgetBound K _ hc hl h0 hb hy)
    (norm_nonneg _) (by positivity)

private lemma limitRealization (hm : 1 ≤ m) (μ : Measure (S (m+1))) [IsFiniteMeasure μ]
    (hne : μ ≠ 0) (hz : (∫ u, u.val ∂μ) = 0)
    (hg : ∀ e : S (m+1), 0 < μ {u | ⟪u.val,e.val⟫ ≠ 0}) :
    ∃ K : ConvexBody (E (m+1)),
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (S (m+1))) = μ := by
  obtain ⟨ν,c,hc,ha,hl,hw⟩ := balancedApprox (by omega : 2 ≤ m+1) μ hne hz hg
  obtain ⟨M,hM⟩ := (hw (fun _ => 1) continuous_const).bddAbove_range
  have hP (k : ℕ) : ∃ P : ConvexBody (E (m+1)),
      (P : Set (E (m+1))) ⊆ closedBall 0 (max 1 (1 / lowerVol (m+1) M) * (1 / c)) ∧
      (mixedAreaMeasure (fun _ : Fin m => P) : Measure (S (m+1))) = ν k := by
    obtain ⟨_,hz',s,w,hw',he,hs⟩ := ha k
    exact boundedDiscrete hm (ν k) hz' hc (fun e => (hl e).2 k)
      (show (∫ _, (1 : ℝ) ∂ν k) ≤ M from hM (mem_range_self k)) s w hw' he hs
  choose P hb he using hP
  obtain ⟨K,_,φ,hφ,hlim⟩ := (isCompact_bodies_closedBall (0 : E (m+1))
    (max 1 (1 / lowerVol (m+1) M) * (1 / c))).tendsto_subseq (x := P) hb
  have hd : Module.finrank ℝ (E (m+1)) = m+1 := finrank_euclideanSpace_fin
  have ht : Tendsto (fun k => fun _ : Fin m => P (φ k)) atTop
      (𝓝 (fun _ : Fin m => K)) := tendsto_pi_nhds.mpr (fun _ => hlim)
  have ht' := ((continuous_mixedAreaMeasure hd hm).tendsto _).comp ht
  suffices h : mixedAreaMeasure (fun _ : Fin m => K) = (⟨μ,inferInstance⟩ : FiniteMeasure (S (m+1))) from
    ⟨K,congrArg (fun ρ : FiniteMeasure (S (m+1)) => (ρ : Measure (S (m+1)))) h⟩
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  apply tendsto_nhds_unique_of_eventuallyEq
    (((FiniteMeasure.continuous_integral_boundedContinuousFunction f).tendsto _).comp ht')
    ((hw f f.continuous).comp hφ.tendsto_atTop)
  exact Eventually.of_forall fun k => by simp only [Function.comp_apply,he]

end Minkowski

theorem minkowskiExistence : C04_08Spec.minkowskiExistence := by
  intro m hm μ hfin hne realizes balanced
  have hd : Module.finrank ℝ (E (m+1)) = m+1 := finrank_euclideanSpace_fin
  have hg (h : balanced) (e : S (m+1)) : 0 < μ {u | ⟪u.val,e.val⟫ ≠ 0} := by
    simp_rw [real_inner_comm e.val _]
    exact h.2 e.val (by simp)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨K,hK,he⟩
    have h := (surface_interior_iff hd hm K).mp hK
    rwa [he] at h
  · intro h
    obtain ⟨K,he⟩ := Minkowski.limitRealization hm μ hne h.1 (hg h)
    refine ⟨K,(surface_interior_iff hd hm K).mpr ?_,he⟩
    rwa [he]
  · intro h hf
    obtain ⟨s,w,hw,he⟩ := Minkowski.finiteAtoms μ hf
    have hz : (∫ u, u.val ∂atoms s w) = 0 := he ▸ h.1
    have hs := Approx.spans hw (fun e => by
      rw [← he]
      exact Approx.positive h.1 e (hg h e))
    obtain ⟨K,t,_,_,_,_,_,_,hp,hi,ha⟩ := Minkowski.discrete hm s w hw hz hs
    exact ⟨t • K,hp,hi,ha.trans he.symm⟩

end A056.Geometry

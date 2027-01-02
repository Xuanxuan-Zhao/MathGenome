import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureOriginal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureExteriorYM
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureWeakYM
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeOpen
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12Mazur
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeClosed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanValue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Filter Set TopologicalSpace P102.U4
open scoped Matrix ENNReal ContDiff Topology
namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge GaugeSpaces GaugeClosed GaugeBounds CurvatureRegularityD0202
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem cutoff_cost : cutoffCost := by
  obtain ⟨D,hD,chooseCut⟩ := Support.MeanValue.cutoffs (d := 4)
  let V₁ := volume.real (Metric.ball (0 : X) 1)
  have hV : 0 ≤ V₁ := measureReal_nonneg
  refine ⟨16*V₁*D^2 + 1, by positivity, ?_⟩
  intro r hr
  obtain ⟨η,hη,_,hs,hrange,hone,hgrad⟩ := chooseCut 0 r (2*r) hr (by linarith)
  let χ : X → ℝ := fun x => 1 - η x
  refine ⟨χ,contDiff_const.sub hη,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨hl,hu⟩ := hrange x
    exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩
  · intro x hx
    simp [χ,hone x hx]
  · intro x hx
    simp [χ,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  let f : X → ℝ := fun x => ‖gradient χ x‖ ^ 2
  have eq (x : X) : f x = ‖fderiv ℝ η x‖ ^ 2 := by
    simp [f,gradient,χ,fderiv_const_sub]
  have hc : Continuous f := by
    rw [funext eq]
    exact (hη.continuous_fderiv (by simp)).norm.pow 2
  have zero (x : X) (hx : x ∉ Metric.closedBall 0 (2*r)) : f x = 0 := by
    have hn : x ∉ tsupport η := fun h => hx (Metric.ball_subset_closedBall (hs h))
    simp [eq x, fderiv_of_notMem_tsupport ℝ hn]
  have hi : IntegrableOn f (Metric.closedBall 0 (2*r)) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (fun x hx => by_contra fun h => hx (zero x h))).mp hi, ?_⟩
  change (∫ x, f x) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  calc
    _ ≤ ∫ _x in Metric.closedBall (0 : X) (2*r), (D/r)^2 := by
      apply setIntegral_mono_on hi (integrableOn_const measure_closedBall_lt_top.ne)
        measurableSet_closedBall
      intro x _
      rw [eq]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [gradient,show 2*r-r = r by ring] using hgrad x
    _ = 16*V₁*D^2*r^2 := by
      rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall volume _ (by positivity)]
      change (2*r) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) * V₁ * (D/r)^2 = _
      rw [finrank_euclideanSpace,Fintype.card_fin]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg r)

/-- Simultaneous extraction for finitely many entries, usable both for the
connections on the ball and the matrix entries of frames on an annulus. -/
theorem weak_entries {ι : Type} [Fintype ι] (Ω : Opens X)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (ht : q < ⊤)
    (b : ℕ → ι → Sobolev ℂ Ω 1 q) {C : ℝ} (hb : ∀ j i, ‖b j i‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : ι → Sobolev ℂ Ω 1 q,
      ∀ i, weakSeq (fun j => b (σ j) i) (a i) := by
  classical
  suffices H : ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ a : ι → Sobolev ℂ Ω 1 q, ∀ i ∈ s, weakSeq (fun j => b (σ j) i) (a i) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hσ,a,ha⟩ := ih
    obtain ⟨τ,hτ,v,hv⟩ := WeakEmbedding.weakExtraction 4 1 Ω ℂ q hq ht
      (fun j => b (σ j) i) (isBounded_iff_forall_norm_le.mpr
        ⟨C,Set.forall_mem_range.mpr fun j => hb _ i⟩)
    refine ⟨σ ∘ τ,hσ.comp hτ,Function.update a i v,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [Function.update_self]
      exact hv
    · rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
      exact fun L => (ha k hk L).comp hτ.tendsto_atTop

theorem weak_forms {n : ℕ} (b : ℕ → Forms n 2) {C : ℝ} (hb : ∀ j, ‖b j‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : Forms n 2,
      ∀ i u v, weakSeq (fun j => b (σ j) i u v) (a i u v) := by
  obtain ⟨σ,hσ,a,ha⟩ := weak_entries BoundaryHodge.ball
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
    (fun j (z : I × Fin n × Fin n) => b j z.1 z.2.1 z.2.2)
    (C := C) (fun j z => (norm_le_pi_norm _ z.2.2).trans
      ((norm_le_pi_norm _ z.2.1).trans ((norm_le_pi_norm _ z.1).trans (hb j))))
  exact ⟨σ,hσ,fun i u v => a (i,u,v),fun i u v => ha (i,u,v)⟩

/-- Eventual membership suffices because each fixed annulus misses the
cut shell from some index onwards. -/
theorem strong_frames {n : ℕ} {G : StructureGroup n} {ν : Measure X} [IsFiniteMeasure ν]
    (h : ℕ → X → Mat n) (g : X → Mat n)
    (hmem : ∀ᶠ j in atTop, ∀ᵐ x ∂ν, h j x ∈ G.carrier)
    (hmeas : ∀ᶠ j in atTop, ∀ u v, AEStronglyMeasurable (fun x => h j x u v) ν)
    (hg : ∀ u v, AEStronglyMeasurable (fun x => g x u v) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun j => h j x) atTop (𝓝 (g x))) :
    (∀ᵐ x ∂ν, g x ∈ G.carrier) ∧
    ∀ q : ℝ≥0∞, 1 ≤ q → q < ⊤ → ∀ u v,
      Tendsto (fun j => eLpNorm (fun x => h j x u v - g x u v) q ν) atTop (𝓝 0) := by
  have hG : ∀ᵐ x ∂ν, g x ∈ G.carrier := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 hmem
    have H : ∀ᵐ x ∂ν, ∀ j : ℕ, k ≤ j → h j x ∈ G.carrier :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hk j hj
    filter_upwards [H,hlim] with x hx ht
    exact G.compact.isClosed.mem_of_tendsto ht (eventually_atTop.2 ⟨k,hx⟩)
  refine ⟨hG,?_⟩
  intro q hq ht u v
  have hn : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp := ENNReal.toReal_pos hn ht.ne
  obtain ⟨C,hC⟩ := G.compact.exists_bound_of_continuousOn
    (f := fun a => a u v) (by fun_prop)
  let F := fun j x => h j x u v - g x u v
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable (F j) ν :=
    hmeas.mono fun j hj => (hj u v).sub (hg u v)
  have lim : Tendsto (fun j => ∫⁻ x, ‖F j x‖ₑ ^ q.toReal ∂ν) atTop (𝓝 0) := by
    have H := tendsto_lintegral_filter_of_dominated_convergence' (μ := ν) (l := atTop)
      (F := fun j x => ‖F j x‖ₑ ^ q.toReal) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (C+C) ^ q.toReal)
    rw [lintegral_zero] at H
    apply H
    · exact hm.mono fun j hj => hj.enorm.pow_const _
    · filter_upwards [hmem] with j hj
      filter_upwards [hj,hG] with x hx hy
      apply ENNReal.rpow_le_rpow _ hp.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (hC _ hx) (hC _ hy)))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
    · filter_upwards [hlim] with x hx
      have he : Tendsto (fun j => F j x) atTop (𝓝 0) := by
        simpa [F] using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx u) v).sub
          (tendsto_const_nhds (x := g x u v)))
      simpa [ENNReal.zero_rpow_of_pos hp] using!
        (ENNReal.continuous_rpow_const (y := q.toReal)).continuousAt.tendsto.comp he.enorm
  have H := (ENNReal.continuous_rpow_const (y := 1 / q.toReal)).continuousAt.tendsto.comp lim
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q.toReal)] at H
  exact H.congr' (hm.mono fun j hj => (eLpNorm_eq_lintegral_rpow_enorm_toReal hn ht.ne hj).symm)

/-- Removal of a point in the integral identity. Here f is the entire
weak integrand for one test, extended by zero, and B is an L² envelope
for the coefficient of the derivative of the scalar cutoff. -/
theorem remove_point {f B : X → ℝ} (hf : Integrable f)
    (hB : Integrable (fun x => B x ^ 2))
    (test : ∀ χ : X → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r, χ x = 0) →
      ∃ e : X → ℝ, (∫ x, χ x * f x) = ∫ x, e x ∧
        ∀ᵐ x, ‖e x‖ ≤ B x * ‖gradient χ x‖) :
    (∫ x, f x) = 0 := by
  obtain ⟨C,_,H⟩ := cutoff_cost
  obtain ⟨r,_,pos,hr⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  have ht : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  choose χ smooth ran zero one int bound using fun j => H (r j) (pos j)
  have lim : Tendsto (fun j => ∫ x, χ j x * f x) atTop (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
    · exact fun j => (smooth j).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · intro j
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (ran j x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ran j x).2

    · filter_upwards [volume.ae_ne (0 : X)] with x hx
      have hh : Tendsto (fun j => 2*r j) atTop (𝓝 0) := by simpa using ht.const_mul 2
      apply tendsto_const_nhds.congr'
      filter_upwards [hh.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with j hj
      rw [one j x (by simpa [Metric.mem_ball] using (not_lt.mpr hj.le)),one_mul]
  have est (j : ℕ) : ‖∫ x, χ j x * f x‖ ≤ r j * ((∫ x, B x ^ 2) + C) := by
    obtain ⟨e,he,he'⟩ := test (χ j) (smooth j) (ran j) ⟨r j,pos j,zero j⟩
    rw [he]
    have hj : 0 < r j := pos j
    refine (norm_integral_le_of_norm_le ((hB.const_mul (r j)).add
      ((int j).div_const (r j))) ?_).trans ?_
    · filter_upwards [he'] with x hx
      apply hx.trans
      show _ ≤ r j * B x ^ 2 + ‖gradient (χ j) x‖ ^ 2 / r j
      rw [← sub_le_iff_le_add',le_div_iff₀ hj]
      nlinarith [sq_nonneg (r j * B x - ‖gradient (χ j) x‖),
        sq_nonneg (r j * B x + ‖gradient (χ j) x‖)]
    · simp only [Pi.add_apply]
      rw [integral_add (hB.const_mul (r j)) ((int j).div_const (r j)),integral_const_mul,
        integral_div,mul_add]
      apply add_le_add le_rfl
      rw [div_le_iff₀ hj]
      exact (bound j).trans_eq (by ring)
  have ht' := ht.mul_const ((∫ x, B x ^ 2) + C)
  rw [zero_mul] at ht'
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' lim.norm ht' est)

open Support.GaugeClosed

/-- Weak compactness and preservation of the entire scalar Coulomb
identity (including boundary tests) on the fixed rescaled ball. -/
theorem coulomb_extraction {n : ℕ} {G : StructureGroup n}
    {T : Type} [TopologicalSpace T] {m : BoundaryHodge.Metrics T} {t : T}
    (b : ℕ → Forms n 2) {C : ℝ} (hb : ∀ j, ‖b j‖ ≤ C)
    (hG : ∀ j, Connection G (b j)) (hc : ∀ j, Coulomb m t (b j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : Forms n 2, ‖a‖ ≤ C ∧
      (∀ i u v, weakSeq (fun j => b (σ j) i u v) (a i u v)) ∧
      LpLimit (b ∘ σ) a ∧ Connection G a ∧ Coulomb m t a ∧
      ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
        Tendsto (fun j => value (b (σ j) i) x) atTop (𝓝 (value (a i) x)) := by
  obtain ⟨σ,hσ,a,ha⟩ := weak_forms b hb
  obtain ⟨τ,c,hτ,hcC,hl⟩ := extractForms (by norm_num : (1 : ℝ≥0∞) < 2)
    (by norm_num) (b ∘ σ) ((norm_nonneg _).trans (hb 0)) (fun j => hb _)
  have he : c = a := by
    funext i u v
    apply sobolevUnderlying_injective
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    exact tendsto_nhds_unique ((L.continuous.tendsto _).comp (hl i u v))
      ((ha i u v (L.comp (sobolevUnderlyingCLM BoundaryHodge.ball 1 2))).comp hτ.tendsto_atTop)
  subst c
  obtain ⟨ρ,hρ,he⟩ := matrixExtract (fun j => components (b (σ (τ j)))) (components a) hl
  let k := σ ∘ τ ∘ ρ
  have hk : StrictMono k := hσ.comp (hτ.comp hρ)
  have H : LpLimit (b ∘ k) a := fun i u v => (hl i u v).comp hρ.tendsto_atTop
  refine ⟨k,hk,a,hcC,fun i u v L => (ha i u v L).comp (hτ.comp hρ).tendsto_atTop,
    H,?_,coulombLimit H (fun j => hc _),he⟩
  have Hmem : ∀ᵐ x ∂BoundaryHodge.μ, ∀ j i, value (b j i) x ∈ G.lie :=
    ae_all_iff.mpr hG
  filter_upwards [Hmem,he] with x hx hy
  exact fun i => G.lie.closed_of_finiteDimensional.mem_of_tendsto (hy i)
    (Eventually.of_forall fun j => hx (k j) i)

/-- A pointwise identity for a weak limit can be read off from converging
right hand sides. Mazur combinations avoid any domination hypothesis. -/
theorem identify_weak {ν : Measure X} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : ℕ → Lp ℂ q ν} {a : Lp ℂ q ν} {g : X → ℂ}
    (hw : weakSeq f a) (h : ∀ᵐ x ∂ν, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    ⇑a =ᵐ[ν] g := by
  have H := ExpandedFA.P1.C12Mazur.mazur_tail_combinations ℂ (Lp ℂ q ν)
  rw [NormedSpace.restrictScalars_eq] at H
  obtain ⟨m,c,_,hc,_,hs,ht⟩ := H f a (by
    rw [ExpandedFA.P1.dualPairTopology_evaluation ℂ _,nhds_iInf]
    simp only [tendsto_iInf,nhds_induced,tendsto_comap_iff,Function.comp_def]
    exact hw)
  obtain ⟨σ,hσ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂ν, ∀ k, (∑ j ∈ Finset.Icc k (m k), c k j • f j : Lp ℂ q ν) x =
      ∑ j ∈ Finset.Icc k (m k), c k j • f j x := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc k (m k)) (fun j => c k j • f j),
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (c k j) (f j))] with x hx hy
    exact hx.trans (Finset.sum_congr rfl fun j _ => hy j)
  filter_upwards [hlim,he,h] with x hx ex hg
  suffices htend : Tendsto (fun k => (∑ j ∈ Finset.Icc k (m k), c k j • f j : Lp ℂ q ν) x) atTop (𝓝 (g x)) from
    tendsto_nhds_unique hx (htend.comp hσ.tendsto_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε) |>.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [ex,dist_eq_norm]
  calc
    _ = ‖∑ j ∈ Finset.Icc k (m k), c k j • (f j x - g x)‖ := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
    _ ≤ ∑ j ∈ Finset.Icc k (m k), c k j * (ε/2) := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_smul,Real.norm_of_nonneg (hc k j),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hN j (hk.trans (Finset.mem_Icc.mp hj).1)).le (hc k j)
    _ < ε := by rw [← Finset.sum_mul,hs,one_mul]; exact half_lt_self hε

open P102.Sobolev

/-- The first order equation for weak frames. On a fixed annulus all
restrictions of the equations are needed only eventually. -/
theorem frame_equation {n : ℕ} {Ω : Opens X} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (A : I → X → Mat n) (b : ℕ → Forms n 2) (a : Forms n 2)
    (w : ℕ → Coeff Ω q n 1) (z : Coeff Ω q n 1)
    (hw : ∀ u v, weakSeq (fun j => w j u v) (z u v))
    (ha : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i,
      Tendsto (fun j => value (b j i) x) atTop (𝓝 (value (a i) x)))
    (hz : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      Tendsto (fun j => value (w j) x) atTop (𝓝 (value z x)))
    (he : ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i,
      partialAt (w j) i x = value (w j) x * value (b j i) x - A i x * value (w j) x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i,
      partialAt z i x = value z x * value (a i) x - A i x * value z x := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  have E : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ j : ℕ, k ≤ j → ∀ i,
      partialAt (w j) i x = value (w j) x * value (b j i) x - A i x * value (w j) x :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hk j hj
  apply ae_all_iff.mpr
  intro i
  let D : Sobolev ℂ Ω 1 q →L[ℂ] DomainLp ℂ Ω q :=
    (PiLp.proj 1 _ (firstIndex i)).comp (sobolevSubmodule ℂ Ω 1 q).subtypeL
  suffices hh : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ u v, partialAt z i x u v =
      (value z x * value (a i) x - A i x * value z x) u v from
    hh.mono fun x hx => Matrix.ext hx
  simp only [ae_all_iff]
  intro u v
  apply identify_weak (f := fun j => D (w j u v)) (a := D (z u v))
    (fun L => hw u v (L.comp D))
  filter_upwards [ha,hz,E] with x hx hy ex
  have h := (hy.mul (hx i)).sub ((tendsto_const_nhds (x := A i x)).mul hy)
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h u) v).congr'
  filter_upwards [eventually_ge_atTop k] with j hj
  exact congrArg (fun M : Mat n => M u v) (ex j hj i).symm

/-- Smooth curvature covariance passes to the limit by identifying the
weak limit of the exterior derivatives, entry by entry. -/
theorem curvature_equation {n : ℕ} (F : I → I → X → Mat n)
    (b : ℕ → Forms n 2) (a : Forms n 2) (h : ℕ → X → Mat n) (g : X → Mat n)
    (hw : ∀ i u v, weakSeq (fun j => b j i u v) (a i u v))
    (ha : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
      Tendsto (fun j => value (b j i) x) atTop (𝓝 (value (a i) x)))
    (hg : ∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (he : ∀ᵐ x ∂BoundaryHodge.μ, ∀ᶠ j in atTop, ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * F i k x * h j x) :
    ∀ᵐ x ∂BoundaryHodge.μ, ∀ i k, strength a i k x = (g x)ᴴ * F i k x * g x := by
  let D (i : I) : Sobolev ℂ BoundaryHodge.ball 1 2 →L[ℂ] DomainLp ℂ BoundaryHodge.ball 2 :=
    (PiLp.proj 1 _ (firstIndex i)).comp (sobolevSubmodule ℂ BoundaryHodge.ball 1 2).subtypeL
  let bracket (c : Forms n 2) (i k : I) (x : X) :=
    value (c i) x * value (c k) x - value (c k) x * value (c i) x
  simp only [ae_all_iff]
  intro i k
  have E (u v : Fin n) :
      ⇑(D i (a k u v) - D k (a i u v)) =ᵐ[BoundaryHodge.μ]
        fun x => ((g x)ᴴ * F i k x * g x - bracket a i k x) u v := by
    apply identify_weak (f := fun j => D i (b j k u v) - D k (b j i u v))
    · intro L
      simp only [map_sub]
      exact (hw k u v (L.comp (D i))).sub (hw i u v (L.comp (D k)))
    filter_upwards [ha,hg,he,ae_all_iff.mpr (fun j =>
      Lp.coeFn_sub (D i (b j k u v)) (D k (b j i u v)))] with x hx hy ex eq
    have hstar := (continuous_id.matrix_conjTranspose.tendsto _).comp hy
    have H := ((hstar.mul (tendsto_const_nhds (x := F i k x))).mul hy).sub
      (((hx i).mul (hx k)).sub ((hx k).mul (hx i)))
    apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp H u) v).congr'
    filter_upwards [ex] with j hj
    rw [eq j]
    exact congrArg (fun M : Mat n => M u v) (eq_sub_of_add_eq (hj i k)).symm
  have K (u v : Fin n) := (Lp.coeFn_sub (D i (a k u v)) (D k (a i u v))).symm.trans (E u v)
  filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (K u))] with x hx
  exact (eq_sub_iff_add_eq.mp (show partialAt (a k) i x - partialAt (a i) k x =
    (g x)ᴴ * F i k x * g x - bracket a i k x from Matrix.ext fun u v => hx u v))

attribute [local instance] fourFact

/-- Each row has a good subsequence even after prior extractions.
The diagonal agrees eventually with a reindexing of each good row. -/
theorem diagonal_rows (P : ℕ → (ℕ → ℕ) → Prop)
    (step : ∀ i σ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ P i (σ ∘ τ))
    (stable : ∀ i σ τ, P i σ → (∃ ρ, Tendsto ρ atTop atTop ∧ τ =ᶠ[atTop] σ ∘ ρ) → P i τ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, P i σ := by
  choose next hn hp using step
  let s : ℕ → ℕ → ℕ := Nat.rec id (fun i σ => σ ∘ next i σ)
  have sm (i : ℕ) : StrictMono (s i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hn i (s i))
  have sub : Antitone (fun i => Set.range (s i)) := by
    apply antitone_nat_of_succ_le
    rintro i _ ⟨j,rfl⟩
    exact ⟨next i (s i) j,rfl⟩
  let d := fun i => s i i
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun i =>
    sm i ((Nat.lt_succ_self i).trans_le ((hn i (s i)).id_le (i+1)))
  refine ⟨d,hd,fun i => stable i (s (i+1)) d (hp i (s i)) ?_⟩
  have h (j : ℕ) : ∃ k, s (i+1) k = d (max (i+1) j) :=
    sub (le_max_left (i+1) j) (Set.mem_range_self _)
  choose ρ hρ using h
  refine ⟨ρ,tendsto_atTop.2 fun k => ?_,?_⟩
  · filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop (s (i+1) k))] with j hj
    apply (sm (i+1)).le_iff_le.mp
    rw [hρ]
    exact hj.trans (hd.monotone (le_max_right _ _))
  · filter_upwards [eventually_ge_atTop (i+1)] with j hj
    simpa only [max_eq_right hj,Function.comp_apply] using (hρ j).symm

variable {n : ℕ}
abbrev WholeFrame (n : ℕ) := Coeff (⊤ : Opens X) 4 n 1

def FrameLimit (w : ℕ → WholeFrame n) (z : WholeFrame n) : Prop :=
  (∀ u v, weakSeq (fun j => w j u v) (z u v)) ∧
    ∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => value (w j) x) atTop (𝓝 (value z x))

theorem frame_subsequence (w : ℕ → WholeFrame n) {C : ℝ} (hb : ∀ j, ‖w j‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z, FrameLimit (w ∘ σ) z := by
  obtain ⟨σ,hσ,a,ha⟩ := weak_entries ⊤ (by norm_num : (1 : ℝ≥0∞) < 4) (by norm_num)
    (fun j (z : Fin n × Fin n) => w j z.1 z.2) (C := C)
    (fun j z => (norm_le_pi_norm _ z.2).trans ((norm_le_pi_norm _ z.1).trans (hb j)))
  let z : WholeFrame n := fun u v => a (u,v)
  let L : Sobolev ℂ (⊤ : Opens X) 1 4 →L[ℂ] Sobolev ℂ BoundaryHodge.ball 1 4 :=
    sobolevRestrictCLM BoundaryHodge.ball
  let f := fun j (k : Fin n × Fin n) => L (w (σ j) k.1 k.2)
  obtain ⟨τ,c,hτ,_,hc,_⟩ := extract (by norm_num : (1 : ℝ≥0∞) < 4) (by norm_num)
    f (R := C) fun j k => (sobolevRestrict_norm_le _ _).trans
      ((norm_le_pi_norm _ k.2).trans ((norm_le_pi_norm _ k.1).trans (hb _)))
  have he (k : Fin n × Fin n) : sobolevUnderlying (c k) = sobolevUnderlying (L (a k)) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro M
    exact tendsto_nhds_unique ((M.continuous.tendsto _).comp (hc k))
      ((ha k ((M.comp (sobolevUnderlyingCLM BoundaryHodge.ball 1 4)).comp L)).comp hτ.tendsto_atTop)
  obtain ⟨ρ,hρ,hval⟩ := aeExtract (fun j k => sobolevUnderlying (f (τ j) k))
    (fun k => sobolevUnderlying (c k)) hc
  refine ⟨σ ∘ τ ∘ ρ,hσ.comp (hτ.comp hρ),z,
    fun u v M => (ha (u,v) M).comp (hτ.comp hρ).tendsto_atTop,?_⟩
  have E (u : Sobolev ℂ (⊤ : Opens X) 1 4) :
      ⇑(sobolevUnderlying (L u)) =ᵐ[BoundaryHodge.μ] sobolevUnderlying u :=
    domainLpRestrict_ae _ _
  filter_upwards [hval, ae_all_iff.mpr (fun k => E (a k)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun u => ae_all_iff.mpr
      (fun v => E (w j u v))))] with x hx ex ey
  apply tendsto_pi_nhds.mpr
  intro u
  apply tendsto_pi_nhds.mpr
  intro v
  have H := hx (u,v)
  rw [he,ex] at H
  exact H.congr fun j => ey _ u v

theorem simultaneous_frames (w : ℕ → ℕ → WholeFrame n) (hb : ∀ i, ∃ C, ∀ j, ‖w i j‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∃ z, FrameLimit (w i ∘ σ) z := by
  apply diagonal_rows (fun i σ => ∃ z, FrameLimit (w i ∘ σ) z)
  · intro i σ
    obtain ⟨C,hC⟩ := hb i
    exact frame_subsequence (w i ∘ σ) (C := C) (fun j => hC _)
  · rintro i σ τ ⟨z,hz,hv⟩ ⟨ρ,hρ,he⟩
    refine ⟨z,fun u v L => ((hz u v L).comp hρ).congr' ?_,?_⟩
    · filter_upwards [he] with j hj
      simp only [Function.comp_apply,hj]
    · filter_upwards [hv] with x hx
      exact (hx.comp hρ).congr' (he.mono fun j hj => by simp only [Function.comp_apply,hj])

def restrictFrame (Ω : Opens X) (w : WholeFrame n) : Coeff Ω 4 n 1 :=
  fun u v => sobolevRestrict Ω (w u v)

theorem restrictFrame_le (Ω : Opens X) (w : WholeFrame n) : ‖restrictFrame Ω w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun v =>
      (sobolevRestrict_norm_le Ω (w u v)).trans
        ((norm_le_pi_norm _ v).trans (norm_le_pi_norm _ u))

theorem restrictFrame_ae (Ω : Opens X) (w : WholeFrame n) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value (restrictFrame Ω w) x = value w x ∧
      ∀ i, partialAt (restrictFrame Ω w) i x = partialAt w i x := by
  filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (fun v =>
    ae_all_iff.mpr (fun α => domainLpRestrict_ae Ω (sobolevDerivative (w u v) α))))] with x hx
  exact ⟨Matrix.ext fun u v => hx u v (zeroSobolevIndex 4 1),
    fun i => Matrix.ext fun u v => hx u v (firstIndex i)⟩

def RestrictedLimit (Ω : Opens X) (h : ℕ → X → Mat n) (g : X → Mat n) : Prop :=
  let ν := volume.restrict (Ω : Set X)
  (∀ᵐ x ∂ν, Tendsto (fun j => h j x) atTop (𝓝 (g x))) ∧
  ∃ (w : ℕ → Coeff Ω 4 n 1) (z : Coeff Ω 4 n 1),
    (∀ᶠ j in atTop, ∀ᵐ x ∂ν, value (w j) x = h j x ∧
      ∀ i, partialAt (w j) i x = dTest (h j) i x) ∧ value z =ᵐ[ν] g ∧
    (∃ C : ℝ, ∀ j, ‖w j‖ ≤ C) ∧
    (∀ u v, weakSeq (fun j => w j u v) (z u v))

theorem restrict_limit (Ω : Opens X) (hs : Ω ≤ BoundaryHodge.ball)
    {w : ℕ → WholeFrame n} {z : WholeFrame n} (hw : FrameLimit w z)
    {C : ℝ} (hb : ∀ j, ‖w j‖ ≤ C) (h : ℕ → X → Mat n)
    (he : ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value (w j) x = h j x ∧ ∀ i, partialAt (w j) i x = dTest (h j) i x) :
    RestrictedLimit Ω h (fun x => limUnder atTop (fun j => h j x)) := by
  let ν := volume.restrict (Ω : Set X)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  have E : ∀ᵐ x ∂ν, ∀ j : ℕ, k ≤ j → value (w j) x = h j x :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => (hk j hj).mono fun _ hx => hx.1
  have H : ∀ᵐ x ∂ν, Tendsto (fun j => h j x) atTop (𝓝 (value z x)) := by
    filter_upwards [E,ae_restrict_of_ae_restrict_of_subset
      (show (Ω : Set X) ⊆ BoundaryHodge.ball from hs) hw.2] with x hx hy
    exact hy.congr' (eventually_atTop.mpr ⟨k,hx⟩)
  refine ⟨H.mono fun x hx => tendsto_nhds_limUnder ⟨_,hx⟩,
    restrictFrame Ω ∘ w, restrictFrame Ω z,?_,?_,
    ⟨C,fun j => (restrictFrame_le Ω _).trans (hb j)⟩,
    fun u v L => hw.1 u v (L.comp (sobolevRestrictCLM Ω))⟩
  · filter_upwards [he] with j hj
    filter_upwards [hj,restrictFrame_ae Ω (w j)] with x hx hy
    exact ⟨hy.1.trans hx.1,fun i => (hy.2 i).trans (hx.2 i)⟩
  · filter_upwards [H,restrictFrame_ae Ω z] with x hx hy
    exact hy.1.trans hx.limUnder_eq.symm

def LocalFrames (h : ℕ → X → Mat n) : Prop :=
  ∀ l s : ℝ, 0 < l → l < s → s < 1 →
    ∃ w : ℕ → WholeFrame n, (∃ C : ℝ, ∀ j, ‖w j‖ ≤ C) ∧
      ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (shell l s : Set X),
        value (w j) x = h j x ∧ ∀ i, partialAt (w j) i x = dTest (h j) i x

lemma shell_le {l s t u : ℝ} (hl : t ≤ l) (hs : s ≤ u) : shell l s ≤ shell t u :=
  fun _ hx => ⟨hl.trans_lt hx.1,hx.2.trans_le hs⟩

lemma shell_ball {l s : ℝ} (hs : s ≤ 1) : shell l s ≤ BoundaryHodge.ball := by
  intro x hx
  change x ∈ Metric.ball (0 : X) 1
  rw [Metric.mem_ball,dist_zero_right]
  exact hx.2.trans_le hs

theorem annular_compactness {h : ℕ → X → Mat n} (localize : LocalFrames h) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : X → Mat n,
      (∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h (σ j) x) atTop (𝓝 (g x))) ∧
      ∀ l s : ℝ, 0 < l → l < s → s < 1 → RestrictedLimit (shell l s) (h ∘ σ) g := by
  obtain ⟨r,_,pos,hr⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let t := fun j => min (r j) (1/4)
  have small (j : ℕ) : 0 < t j := lt_min (pos j) (by norm_num)
  have gap (j : ℕ) : t j < 1 - t j := by
    have : t j ≤ 1/4 := min_le_right _ _
    linarith
  have ex {l s : ℝ} (hl : 0 < l) (hs : s < 1) : ∃ i, t i ≤ l ∧ s ≤ 1 - t i := by
    have ht : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (lt_min hl (sub_pos.mpr hs)))).exists
    have H : t j ≤ min l (1-s) := (min_le_left _ _).trans hj.le
    exact ⟨j,H.trans (min_le_left _ _),le_sub_comm.mp (H.trans (min_le_right _ _))⟩
  choose w hb he using fun i => localize (t i) (1-t i) (small i) (gap i)
    (sub_lt_self _ (small i))
  obtain ⟨σ,hσ,z⟩ := simultaneous_frames w hb
  let g := fun x => limUnder atTop (fun j => h (σ j) x)
  have row (i : ℕ) (Ω : Opens X) (hs : Ω ≤ shell (t i) (1-t i)) :
      RestrictedLimit Ω (h ∘ σ) g := by
    obtain ⟨y,hy⟩ := z i
    obtain ⟨C,hC⟩ := hb i
    apply restrict_limit Ω (hs.trans (shell_ball (sub_le_self _ (small i).le))) hy
      (C := C) (fun _ => hC _) (h ∘ σ)
    exact (hσ.tendsto_atTop.eventually (he i)).mono fun j hj =>
      ae_restrict_of_ae_restrict_of_subset (show (Ω : Set X) ⊆ shell (t i) (1-t i) from hs) hj
  refine ⟨σ,hσ,g,?_,fun l s hl _ hs => ?_⟩
  · have H (i : ℕ) := (ae_restrict_iff' (shell (t i) (1-t i)).isOpen.measurableSet).mp
      (row i _ le_rfl).1
    filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet,
      ae_restrict_of_ae (ae_all_iff.mpr H),ae_restrict_of_ae (volume.ae_ne (0 : X))]
      with x hx hx' hn
    change x ∈ Metric.ball (0 : X) 1 at hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    obtain ⟨i,hi,hi'⟩ := ex (half_pos (norm_pos_iff.mpr hn))
      (show (‖x‖+1)/2 < 1 by linarith)
    exact hx' i ⟨hi.trans_lt (half_lt_self (norm_pos_iff.mpr hn)),
      lt_of_lt_of_le (by linarith) hi'⟩
  · obtain ⟨i,hi,hi'⟩ := ex hl hs
    exact row i _ (shell_le hi hi')

variable {p : Patch} {G : StructureGroup n} {R : ℝ} {A : Form p.M n 1}
  {F : Form p.M n 2} {r : ℕ → ℝ} {b : ℕ → Forms n 2} {a : Forms n 2}
  {h : ℕ → X → Mat n} {g : X → Mat n}

theorem on_annulus_of_limit {l s : ℝ} (hl : 0 < l) (hs : s < 1)
    (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ j, approx G p R (r j) A (b j) (h j))
    (ha : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
      Tendsto (fun j => value (b j i) x) atTop (𝓝 (value (a i) x)))
    (hc : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i k,
      strength a i k x = (g x)ᴴ * pullF p R F i k x * g x)
    (hg : RestrictedLimit (shell l s) h g) : onAnnulus G p R A F a h g l s := by
  let Ω := shell l s
  let ν := volume.restrict (Ω : Set X)
  have sub : (Ω : Set X) ⊆ BoundaryHodge.ball := shell_ball hs.le
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono sub).trans_lt (show volume (Metric.ball (0 : X) 1) < ⊤ from measure_ball_lt_top)).ne
  obtain ⟨ht,w,z,hw,hz,hb,hweak⟩ := hg
  have ev : ∀ᶠ j in atTop, (Ω : Set X) ⊆ shell (r j) 1 :=
    (hr.eventually (gt_mem_nhds hl)).mono fun j hj => shell_le hj.le hs.le
  have mem : ∀ᶠ j in atTop, ∀ᵐ x ∂ν, h j x ∈ G.carrier :=
    ev.mono fun j hj => (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      (hp j).2.2.2.2.1 x (hj hx)
  have meas (u : Coeff Ω 4 n 1) (f : X → Mat n) (e : value u =ᵐ[ν] f) (i k : Fin n) :
      AEStronglyMeasurable (fun x => f x i k) ν :=
    (Lp.aestronglyMeasurable (sobolevUnderlying (u i k))).congr
      (e.fun_comp (fun M => M i k))
  have val : ∀ᶠ j in atTop, value (w j) =ᵐ[ν] h j :=
    hw.mono fun j hj => hj.mono fun x hx => hx.1
  obtain ⟨hG,hq⟩ := strong_frames h g mem
    (val.mono fun j hj => meas _ _ hj) (meas z g hz) ht
  refine ⟨hG.and ht,hq,w,z,val,hz,hb,hweak,?_⟩
  have hv : ∀ᵐ x ∂ν, Tendsto (fun j => value (w j) x) atTop (𝓝 (value z x)) := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp val
    have he : ∀ᵐ x ∂ν, ∀ j : ℕ, k ≤ j → value (w j) x = h j x :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hk j hj
    filter_upwards [he,ht,hz] with x ex tx zx
    rw [zx]
    exact tx.congr' (eventually_atTop.mpr ⟨k,fun j hj => (ex j hj).symm⟩)
  have eqn : ∀ᶠ j in atTop, ∀ᵐ x ∂ν, ∀ i,
      partialAt (w j) i x = value (w j) x * value (b j i) x - pullA p R A i x * value (w j) x := by
    filter_upwards [hw,ev] with j hj sj
    filter_upwards [hj,ae_restrict_of_ae_restrict_of_subset sj (hp j).2.2.2.2.2] with x hx dx
    intro i
    rw [hx.2 i,hx.1,dx i]
  have E := frame_equation (pullA p R A) b a w z hweak
    (ae_restrict_of_ae_restrict_of_subset sub ha) hv eqn
  filter_upwards [E,hz,ae_restrict_of_ae_restrict_of_subset sub hc] with x ex zx cx
  rw [zx] at ex
  exact fun i => ⟨ex i,cx i⟩

private theorem whole_norm {u : DomainLp ℂ (⊤ : Opens X) 4} {f : X → ℂ}
    {v : DomainLp ℂ BoundaryHodge.ball 4} (hu : ⇑u =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[BoundaryHodge.μ] f) (hs : Function.support f ⊆ BoundaryHodge.ball) :
    ‖u‖ = ‖v‖ := by
  have hm : AEStronglyMeasurable f volume := by
    have H := Lp.aestronglyMeasurable u
    simp only [Opens.coe_top,Measure.restrict_univ] at H
    exact H.congr hu
  simp only [Lp.norm_def,Lp.norm_def,Opens.coe_top,Measure.restrict_univ,
    eLpNorm_congr_ae hu,eLpNorm_congr_ae hv]
  exact congrArg ENNReal.toReal (eLpNorm_restrict_eq_of_support_subset hm hs).symm

theorem whole_representative (f : X → Mat n)
    (hf : ∀ u v, ContDiff ℝ ∞ (fun x => f x u v))
    (hs : ∀ u v, tsupport (fun x => f x u v) ⊆ BoundaryHodge.ball)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (cap : Cap 4 f B)
    (der : ∀ i, Cap 4 (dTest f i) C) :
    ∃ w : WholeFrame n, ‖w‖ ≤ Fintype.card (SobolevIndex 4 1) * (B+C) ∧
      ∀ᵐ x ∂volume, value w x = f x ∧ ∀ i, partialAt w i x = dTest f i x := by
  let φ (u v : Fin n) : WholeTests 4 ℂ :=
    ⟨fun x => f x u v,hf u v,
      (isCompact_closedBall (0 : X) 1).of_isClosed_subset (isClosed_tsupport _)
        ((hs u v).trans Metric.ball_subset_closedBall), subset_univ _⟩
  choose w hw using fun u v => smoothTest_hasSobolevRepresentative 1 4 (φ u v)
  have val (u v : Fin n) : ⇑(sobolevUnderlying (w u v)) =ᵐ[volume] fun x => f x u v := by
    simpa [multiPartial,zeroSobolevIndex,partialWord,sobolevUnderlying,φ] using!
      hw u v (zeroSobolevIndex 4 1)
  have dv (i : I) (u v : Fin n) :
      ⇑(sobolevDerivative (w u v) (firstIndex i)) =ᵐ[volume] fun x => dTest f i x u v := by
    simpa [multiPartial,firstIndex,partialWord,coordinateVector,φ,dTest] using! hw u v (firstIndex i)
  refine ⟨w,?_,?_⟩
  · have nn : 0 ≤ (Fintype.card (SobolevIndex 4 1) : ℝ) * (B+C) := by positivity
    refine (pi_norm_le_iff_of_nonneg nn).mpr fun u =>
      (pi_norm_le_iff_of_nonneg nn).mpr fun v => ?_
    rw [sobolev_norm]
    calc
      _ ≤ ∑ _ : SobolevIndex 4 1, (B+C) := by
        apply Finset.sum_le_sum
        rintro ⟨α,hα⟩ _
        rcases (show α.card = 0 ∨ α.card = 1 by omega) with h|h
        · obtain rfl := Multiset.card_eq_zero.mp h
          obtain ⟨y,hy,by'⟩ := cap u v
          exact (whole_norm (val u v) hy ((subset_tsupport _).trans (hs u v))).le.trans
            (by'.trans (le_add_of_nonneg_right hC))
        · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
          obtain ⟨y,hy,by'⟩ := der i u v
          have sub : Function.support (fun x => dTest f i x u v) ⊆ BoundaryHodge.ball :=
            (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ
              (EuclideanSpace.single i 1) (f := fun x => f x u v)).trans (hs u v))
          exact (whole_norm (dv i u v) hy sub).le.trans (by'.trans (le_add_of_nonneg_left hB))
      _ = _ := by simp [mul_add]
  · filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (val u)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun u => ae_all_iff.mpr (dv i u)))] with x hx hy
    exact ⟨Matrix.ext hx,fun i => Matrix.ext (hy i)⟩

private theorem four_embedding :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms n 2) i, Cap 4 (value (w i)) (L*‖w‖) := by
  have he : criticalExponent 4 2 = 4 := by norm_num [criticalExponent]; apply NNReal.eq; norm_num
  let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (criticalExponent 4 2 : ℝ≥0∞)) := ⟨by rw [he]; norm_num⟩
  have h := embeddingCap (r := n) 2 (by norm_num) (by norm_num)
  norm_num only [he,ENNReal.coe_ofNat] at h
  exact h

open scoped Matrix.Norms.Elementwise

private theorem bounded_caps (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : X → Mat n, (∀ u v,
      AEStronglyMeasurable (fun x => f x u v) BoundaryHodge.μ) →
      (∀ᵐ x ∂BoundaryHodge.μ, ‖f x‖ ≤ C) → Cap 4 f B ∧ Cap ⊤ f C := by
  let : IsFiniteMeasure BoundaryHodge.μ :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨(measureUnivNNReal BoundaryHodge.μ : ℝ) ^ (4 : ℝ≥0∞).toReal⁻¹ * C,
    by positivity,?_⟩
  intro f hm hb
  have bound (u v : Fin n) : ∀ᵐ x ∂BoundaryHodge.μ, ‖f x u v‖ ≤ C :=
    hb.mono fun x hx => (norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans hx)
  constructor
  · intro u v
    have h : MemLp (fun x => f x u v) 4 BoundaryHodge.μ := MemLp.of_bound (hm u v) C (bound u v)
    refine ⟨_,h.coeFn_toLp,Lp.norm_le_of_ae_bound hC ?_⟩
    filter_upwards [h.coeFn_toLp,bound u v] with x hx hy
    exact (congrArg norm hx).le.trans hy
  · intro u v
    have h := memLp_top_of_bound (hm u v) C (bound u v)
    refine ⟨_,h.coeFn_toLp,?_⟩
    rw [Lp.norm_toLp,eLpNorm_exponent_top (hm u v)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
      (eLpNormEssSup_le_of_ae_bound (bound u v))).trans (ENNReal.toReal_ofReal hC).le

theorem annular_cutoff {l s : ℝ} (hl : 0 < l) (hls : l < s) (hs : s < 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ shell (l/4) 1 ∧ ∀ x ∈ shell l s, χ =ᶠ[𝓝 x] 1 := by
  let u : ContDiffBump (0 : X) := ⟨l/2,l,half_pos hl,half_lt_self hl⟩
  let v : ContDiffBump (0 : X) := ⟨s,(s+1)/2,hl.trans hls,by linarith⟩
  let χ := fun x => v x * (1 - u x)
  have sub : tsupport χ ⊆ tsupport v := tsupport_mul_subset_left
  refine ⟨χ,v.contDiff.mul (contDiff_const.sub u.contDiff),
    v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) sub,?_,?_⟩
  · intro x hx
    have hv := sub hx
    rw [v.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at hv
    change ‖x‖ ≤ (s+1)/2 at hv
    refine ⟨?_,by linarith⟩
    by_contra! h
    have hu := u.eventuallyEq_one_of_mem_ball (x := x)
      (by rw [Metric.mem_ball,dist_zero_right]; change ‖x‖ < l/2; linarith)
    refine (show x ∉ tsupport χ from ?_) hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hu] with y hy
    simp [χ,hy]
  · intro x hx
    have hv := v.eventuallyEq_one_of_mem_ball (x := x)
      (by rw [Metric.mem_ball,dist_zero_right]; exact hx.2)
    filter_upwards [hv, (isOpen_lt (continuous_const (y := l)) continuous_norm).mem_nhds hx.1]
      with y hy h
    have hu := u.zero_of_le_dist (x := y) (by rw [dist_zero_right]; exact le_of_lt h)
    simp [χ,hu,hy]

def cutFrame (χ : X → ℝ) (H : X → Mat n) (x : X) := χ x • H x
def cutError (χ : X → ℝ) (P : I → X → Mat n) (x : X) (M : Mat n) (i : I) :=
  fderiv ℝ χ x (EuclideanSpace.single i 1) • M - P i x * (χ x • M)

theorem cut_smooth {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ)
    {H : X → Mat n} (hH : ∀ u v, ∀ x ∈ tsupport χ,
      ContDiffAt ℝ ∞ (fun y => H y u v) x) :
    ∀ u v, ContDiff ℝ ∞ (fun y => cutFrame χ H y u v) := by
  intro u v
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hc.contDiffAt.smul (hH u v x hx)
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [cutFrame,hy]

theorem cut_derivative {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ)
    {H : X → Mat n} {x : X} (hH : ∀ u v, ContDiffAt ℝ ∞ (fun y => H y u v) x)
    (P : I → X → Mat n) (B : Mat n) (i : I)
    (he : dTest H i x = H x * B - P i x * H x) :
    dTest (cutFrame χ H) i x = cutFrame χ H x * B + cutError χ P x (H x) i := by
  have h : dTest (cutFrame χ H) i x = χ x • dTest H i x +
      fderiv ℝ χ x (EuclideanSpace.single i 1) • H x := by
    ext u v
    change fderiv ℝ (χ • (fun y => H y u v)) x _ = _
    rw [fderiv_smul (hc.differentiable (by simp) x) ((hH u v).differentiableAt (by simp))]
    rfl
  rw [h,he,smul_sub,cutFrame,cutError,smul_mul_assoc,mul_smul_comm]
  abel

private theorem error_bound (G : StructureGroup n) {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (P : I → X → Mat n)
    (hp : ∀ i, ContinuousOn (P i) (tsupport χ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport χ, ∀ y ∈ G.carrier,
      ‖χ x • y‖ ≤ M ∧ ∀ i, ‖cutError χ P x y i‖ ≤ M := by
  let K := tsupport χ ×ˢ G.carrier
  let f := fun z : X × Mat n => (χ z.1 • z.2,cutError χ P z.1 z.2)
  have H : ContinuousOn f K := by
    apply ContinuousOn.prodMk
    · exact (hc.continuous.comp continuous_fst).continuousOn.smul continuous_snd.continuousOn
    apply continuousOn_pi.mpr
    intro i
    have ha : ContinuousOn (fun z : X × Mat n => P i z.1) K :=
      (hp i).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact ((((hc.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_const).continuousOn.smul continuous_snd.continuousOn).sub
        (ha.mul ((hc.continuous.comp continuous_fst).continuousOn.smul continuous_snd.continuousOn))
  obtain ⟨M,hM⟩ := (hk.prod G.compact).exists_bound_of_continuousOn H
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x hx y hy
  have b := (hM (x,y) ⟨hx,hy⟩).trans (le_max_left M 0)
  exact ⟨(norm_fst_le _).trans b,fun i => (norm_le_pi_norm _ i).trans ((norm_snd_le _).trans b)⟩

private theorem cap_mono {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : X → Mat n} {c d : ℝ}
    (hf : Cap q f c) (h : c ≤ d) : Cap q f d := by
  intro i j
  obtain ⟨y,hy,by'⟩ := hf i j
  exact ⟨y,hy,by'.trans h⟩

private theorem cut_caps {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (P : I → X → Mat n)
    (hp : ∀ i, ContinuousOn (P i) (tsupport χ)) (G : StructureGroup n)
    {B : ℝ} (hb : ∀ j, ‖b j‖ ≤ B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (j : ℕ) (H : X → Mat n),
      (∀ u v, ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ (fun y => H y u v) x) →
      (∀ x ∈ tsupport χ, H x ∈ G.carrier) →
      (∀ᵐ x ∂BoundaryHodge.μ, x ∈ tsupport χ → ∀ i,
        dTest H i x = H x * value (b j i) x - P i x * H x) →
      Cap 4 (cutFrame χ H) C ∧ ∀ i, Cap 4 (dTest (cutFrame χ H) i) D := by
  obtain ⟨M,hM,m⟩ := error_bound G hc hk P hp
  obtain ⟨C,hC,caps⟩ := bounded_caps (n := n) M hM
  obtain ⟨L,hL,embed⟩ := four_embedding (n := n)
  have hB := (norm_nonneg _).trans (hb 0)
  have hK : 0 ≤ mulK n := mulK_nonneg
  refine ⟨C,mulK n * M * (L * B) + C,hC,by positivity,?_⟩
  intro j H hH hm he
  let f := cutFrame χ H
  have hf := cut_smooth hc hH
  have z (x : X) (hx : x ∉ tsupport χ) : f x = 0 := by
    simp [f,cutFrame,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨cf,ct⟩ := caps f (fun u v => (hf u v).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport χ
      · exact (m x hx _ (hm x hx)).1
      · simpa [z x hx] using hM)
  refine ⟨cf,?_⟩
  intro i
  have cm := ct.mul (s := 4) (cap_mono (embed (b j) i) (mul_le_mul_of_nonneg_left (hb j) hL))
  let e := fun x => dTest f i x - f x * value (b j i) x
  have me (u v : Fin n) : AEStronglyMeasurable (fun x => e x u v) BoundaryHodge.μ := by
    obtain ⟨y,hy,_⟩ := cm u v
    exact (((hf u v).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
      ((Lp.aestronglyMeasurable y).congr hy)
  have be : ∀ᵐ x ∂BoundaryHodge.μ, ‖e x‖ ≤ M := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ tsupport χ
    · have eq := cut_derivative hc (fun u v => hH u v x h) P _ i (hx h i)
      unfold e f
      rw [eq,add_sub_cancel_left]
      exact (m x h _ (hm x h)).2 i
    · have dz : dTest f i x = 0 := by
        apply Matrix.ext
        intro u v
        have sub : tsupport (fun y => f y u v) ⊆ tsupport χ :=
          tsupport_smul_subset_left χ (fun y => H y u v)
        change fderiv ℝ (fun y => f y u v) x _ = 0
        rw [fderiv_of_notMem_tsupport ℝ (mt (@sub x) h)]
        rfl
      simpa [e,dz,z x h] using hM
  exact (cm.add (caps e me be).1).congr (Eventually.of_forall fun x => by
    change f x * value (b j i) x + (dTest f i x - f x * value (b j i) x) = dTest f i x
    abel)

/-- The W¹⁴ bounds on annuli use only the first order equation, compactness
of the structure group, and the critical embedding on the full ball. -/
theorem local_frames (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ j, approx G p R (r j) A (b j) (h j))
    {B : ℝ} (hb : ∀ j, ‖b j‖ ≤ B)
    (hA : ∀ i, ContinuousOn (pullA p R A i) (shell 0 1)) :
    LocalFrames h := by
  intro l s hl hls hs
  obtain ⟨χ,hc,hk,sub,one⟩ := annular_cutoff hl hls hs
  have h4 : 0 < l/4 := by positivity
  have sb : tsupport χ ⊆ BoundaryHodge.ball := sub.trans
    (show (shell (l/4) 1 : Set X) ⊆ BoundaryHodge.ball from shell_ball le_rfl)
  obtain ⟨C,D,hC,hD,caps⟩ := cut_caps hc hk (pullA p R A)
    (fun i => (hA i).mono fun x hx => ⟨h4.trans (sub hx).1,(sub hx).2⟩) G hb
  let L := (Fintype.card (SobolevIndex 4 1) : ℝ) * (C+D)
  have make (j : ℕ) : ∃ w : WholeFrame n, ‖w‖ ≤ L ∧
      (r j < l/4 → ∀ᵐ x ∂volume.restrict (shell l s : Set X),
        value w x = h j x ∧ ∀ i, partialAt w i x = dTest (h j) i x) := by
    by_cases hj : r j < l/4
    swap
    · exact ⟨0,by rw [norm_zero]; unfold L; positivity,fun H => (hj H).elim⟩
    obtain ⟨_,_,_,sm,mem,eq⟩ := hp j
    have inc : tsupport χ ⊆ shell (r j) 1 := fun x hx => ⟨hj.trans (sub hx).1,(sub hx).2⟩
    have sm' := fun u v x (hx : x ∈ tsupport χ) =>
      (sm u v).contDiffAt ((shell (r j) 1).isOpen.mem_nhds (inc hx))
    obtain ⟨c,d⟩ := caps j (h j) sm' (fun x hx => mem x (inc hx)) (by
      filter_upwards [ae_restrict_of_ae
        ((ae_restrict_iff' (shell (r j) 1).isOpen.measurableSet).mp eq)] with x hx
      exact fun hx' => hx (inc hx'))
    obtain ⟨w,bw,hw⟩ := whole_representative (cutFrame χ (h j)) (cut_smooth hc sm')
      (fun u v => (tsupport_smul_subset_left χ (fun x => h j x u v)).trans sb) hC hD c d
    refine ⟨w,bw,fun _ => ?_⟩
    filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem (shell l s).isOpen.measurableSet]
      with x hx hxs
    have he : cutFrame χ (h j) =ᶠ[𝓝 x] h j := by
      filter_upwards [one x hxs] with y hy
      simp [cutFrame,hy]
    refine ⟨hx.1.trans he.eq_of_nhds,fun i => (hx.2 i).trans ?_⟩
    apply Matrix.ext
    intro u v
    exact congrArg (fun f : X →L[ℝ] ℂ => f (EuclideanSpace.single i 1))
      (he.fun_comp (fun M => M u v)).fderiv_eq
  choose w bw hw using make
  exact ⟨w,⟨L,bw⟩,(hr.eventually (gt_mem_nhds h4)).mono hw⟩

open scoped _root_.Manifold

open PunctureExteriorYM (chart_vector)

theorem pullA_continuous (hR : 0 < R) (hRp : R < p.R)
    (sA : SmoothOnForm (p.e '' (Metric.ball 0 R \ {0})) A) (i : I) :
    ContinuousOn (pullA p R A i) (shell 0 1) := by
  let U := Metric.ball (0 : V) R \ {0}
  have sub : U ⊆ p.e.source := by
    rw [p.src]
    exact sdiff_subset.trans (Metric.ball_subset_ball hRp.le)
  have o : IsOpen (p.e '' U) :=
    (p.e.isOpen_image_iff_of_subset_source sub).mpr
      (Metric.isOpen_ball.sdiff isClosed_singleton)
  have vsub : p.e '' U ⊆ p.e.target := (image_mono sub).trans p.e.image_source_eq_target.subset
  obtain ⟨Y,hy,eq⟩ := chart_vector p (R • unitVec i)
  have sm := sA _ o Subset.rfl (fun _ => Y) (fun _ => hy.mono vsub)
  have inc : MapsTo (fun x : X => R • x) (shell 0 1) U := by
    intro x hx
    have nx : ‖R • x‖ = R * ‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hR.le]
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,nx]
      exact mul_lt_of_lt_one_right hR hx.2
    · exact norm_pos_iff.mp (nx.symm ▸ mul_pos hR hx.1)
  have he : ContinuousOn (fun x : X => p.e (R • x)) (shell 0 1) :=
    p.e.continuousOn.comp (show Continuous (fun x : X => R • x) by fun_prop).continuousOn
      (fun x hx => sub (inc hx))
  apply continuousOn_pi.mpr
  intro u
  apply continuousOn_pi.mpr
  intro v
  apply ((sm u v).continuousOn.comp he (fun x hx => mem_image_of_mem _ (inc hx))).congr
  intro x hx
  simp only [Function.comp_apply,eq _ (sub (inc hx))]
  rfl

/-- Extract a single frame on the entire deleted ball, retaining all
finite exponents on every smaller annulus and curvature covariance. -/
theorem annulus_limit (hR : 0 < R) (hRp : R < p.R)
    (sA : SmoothOnForm (p.e '' (Metric.ball 0 R \ {0})) A)
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, approx G p R (r j) A (b j) (h j))
    {B : ℝ} (hb : ∀ j, ‖b j‖ ≤ B)
    (hw : ∀ i u v, weakSeq (fun j => b j i u v) (a i u v))
    (ha : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
      Tendsto (fun j => value (b j i) x) atTop (𝓝 (value (a i) x)))
    (he : ∀ j, ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * pullF p R F i k x * h j x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : X → Mat n,
      (∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h (σ j) x) atTop (𝓝 (g x))) ∧
      (∀ᵐ x ∂BoundaryHodge.μ, ∀ i k, strength a i k x = (g x)ᴴ * pullF p R F i k x * g x) ∧
      ∀ l s : ℝ, 0 < l → l < s → s < 1 → onAnnulus G p R A F a (h ∘ σ) g l s := by
  obtain ⟨σ,hσ,y,hy,lim⟩ := annular_compactness
    (local_frames hr hp hb (pullA_continuous hR hRp sA))
  have ha' : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
      Tendsto (fun j => value (b (σ j) i) x) atTop (𝓝 (value (a i) x)) :=
    ha.mono fun x hx i => (hx i).comp hσ.tendsto_atTop
  have hc := curvature_equation (pullF p R F) (b ∘ σ) a (h ∘ σ) y
    (fun i u v L => (hw i u v L).comp hσ.tendsto_atTop) ha' hy (by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun j =>
        (ae_restrict_iff' (shell (r j) 1).isOpen.measurableSet).mp (he j)),
        ae_restrict_of_ae (volume.ae_ne (0 : X)),
        ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet] with x hx hn hx'
      change x ∈ Metric.ball (0 : X) 1 at hx'
      rw [Metric.mem_ball,dist_zero_right] at hx'
      filter_upwards [(hr.comp hσ.tendsto_atTop).eventually
        (gt_mem_nhds (norm_pos_iff.mpr hn))] with j hj
      exact hx (σ j) ⟨hj,hx'⟩)
  exact ⟨σ,hσ,y,hy,hc,fun l s hl hls hs => on_annulus_of_limit hl hs
    (hr.comp hσ.tendsto_atTop) (b := b ∘ σ) (fun j => hp _) ha' hc (lim l s hl hls hs)⟩
end IndexGeometry.GEO12.YM.Puncture.Limit

namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge GaugeSpaces GaugeClosed GaugeBounds
open scoped Matrix.Norms.L2Operator
open Support.GaugeOpen (weakTest testField testWeight weakCLM unitMat expand)
open GaugeOpen (entry dim)
variable {T : Type} [TopologicalSpace T] {m : BoundaryHodge.Metrics T} {t : T}
    {n : ℕ} {G : StructureGroup n} {a : Forms n 2}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem test_components {φ : X → Mat n} (h : Test BoundaryHodge.ball G φ) :
    ∃ ψ : Fin (dim n) → Support.GaugeOpen.Test, ∀ x i l,
      BoundaryHodge.partialAt (ψ l).val i x = entry l (dTest φ i x) := by
  let e := (Fintype.equivFin (GaugeOpen.Entries n)).symm
  let D (l : Fin (dim n)) : ℂ →L[ℝ] ℝ :=
    if (e l).2.2 then Complex.reCLM else Complex.imCLM
  let f (l : Fin (dim n)) := fun x => φ x (e l).1 (e l).2.1
  have hf (l) : ContDiff ℝ ∞ (f l) := h.2.2.2 _ _
  refine ⟨fun l => ⟨D l ∘ f l,(D l).contDiff.comp (hf l)⟩,?_⟩
  intro x i l
  change fderiv ℝ (D l ∘ f l) x (coordinateVector 4 i) = _
  rw [((D l).hasFDerivAt.comp x ((hf l).differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [D,e,entry,ContinuousLinearMap.comp_apply,dTest,Matrix.of_apply,f,
    coordinateVector,EuclideanSpace.basisFun_apply]
  split <;> rfl

/-- Convert the componentwise adjoint equation from D02.01 into the
invariant-pairing equation used for interior regularity. -/
theorem weak_coulomb_of_scalar (M : MetricField)
    (hm : ∀ x ∈ BoundaryHodge.ball, m.inv t x = (M x)⁻¹)
    (ha : Connection G a) (hc : Coulomb m t a) : WeakCoulomb G M a := by
  refine ⟨ha,?_⟩
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := test_components hφ
  let L (l : Fin (dim n)) := (G.inner.flip (unitMat l)).toContinuousLinearMap
  let f := fun l => testField m t (ψ l) (fun j => value (a j))
  have hi (l) : Integrable (f l) BoundaryHodge.μ := by
    obtain ⟨_,H⟩ := weakCLM (p := 2) (r := n) m t (ψ l)
    exact (H a).2
  have hz (l) : (∫ x, f l x ∂BoundaryHodge.μ) = 0 :=
    Support.GaugeOpen.coulomb_iff.mp hc (ψ l)
  have int (l) : Integrable (fun x => L l (f l x)) BoundaryHodge.μ :=
    (L l).integrable_comp (hi l)
  have eq : (fun x => Real.sqrt (M x).det * ∑ i, ∑ j,
      (M x)⁻¹ i j * G.inner (value (a i) x) (dTest φ j x)) =ᵐ[BoundaryHodge.μ]
      fun x => ∑ l, L l (f l x) := by
    filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet] with x hx
    have sym (i j) : m.inv t x i j = m.inv t x j i := by
      simpa using (m.positive t x (Metric.ball_subset_closedBall hx)).isHermitian.apply j i
    have dens : m.density t x = Real.sqrt (M x).det := by
      simp [BoundaryHodge.Metrics.density,hm x hx,Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv,Real.sqrt_inv]
    simp only [f,testField,map_sum,map_smul,testWeight,hψ,dens,smul_eq_mul]
    rw [← hm x hx,Finset.sum_comm,Finset.sum_comm (f := fun l i => ∑ j,
      Real.sqrt (M x).det * m.inv t x i j * entry l (dTest φ i x) *
        L l (value (a j) x))]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun l j =>
      Real.sqrt (M x).det * m.inv t x i j * entry l (dTest φ i x) *
        L l (value (a j) x))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sym i j]
    conv_lhs => rhs; rhs; rw [← expand (dTest φ i x)]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change _ = _ * G.inner (value (a j) x) (unitMat l)
    ring
  refine ⟨(integrable_finsetSum _ (fun l _ => int l)).congr eq.symm,?_⟩
  refine (integral_congr_ae eq).trans ?_
  rw [integral_finsetSum _ (fun l _ => int l)]
  exact Finset.sum_eq_zero fun l _ => by rw [(L l).integral_comp_comm (hi l),hz,map_zero]


/-- All limit statements preceding passage of the Yang--Mills tests, for
a bounded sequence of smooth Coulomb forms with exterior gauge identities. -/
theorem compact_coulomb_frames {p : CurvatureRegularityD0202.Patch}
    {R : ℝ} {A : Form p.M n 1} {F : Form p.M n 2}
    {r : ℕ → ℝ} {b : ℕ → Forms n 2} {h : ℕ → X → Mat n}
    (hR : 0 < R) (hRp : R < p.R)
    (sA : SmoothOnForm (p.e '' (Metric.ball 0 R \ {0})) A)
    (hm : ∀ x ∈ BoundaryHodge.ball, m.inv t x = (metricField p R x)⁻¹)
    (hr : Tendsto r atTop (𝓝 0))
    {B : ℝ} (hb : ∀ j, ‖b j‖ ≤ B)
    (hG : ∀ j, Connection G (b j)) (hc : ∀ j, Coulomb m t (b j))
    (hs : ∀ j i, SmoothRep (b j i))
    (hg : ∀ j u v, ContDiffOn ℝ ∞ (fun x => h j x u v) (shell (r j) 1))
    (mem : ∀ j x, x ∈ shell (r j) 1 → h j x ∈ G.carrier)
    (hd : ∀ j, ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i,
      dTest (h j) i x = h j x * value (b j i) x - pullA p R A i x * h j x)
    (he : ∀ j, ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * pullF p R F i k x * h j x) :
    (∀ j, approx G p R (r j) A (b j) (h j)) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c : Forms n 2) (g : X → Mat n),
      ‖c‖ ≤ B ∧ (∀ i u v, weakSeq (fun j => b (σ j) i u v) (c i u v)) ∧
      Support.GaugeClosed.LpLimit (b ∘ σ) c ∧
      WeakCoulomb G (metricField p R) c ∧
      (∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h (σ j) x) atTop (𝓝 (g x))) ∧
      (∀ᵐ x ∂BoundaryHodge.μ, ∀ i k, strength c i k x = (g x)ᴴ * pullF p R F i k x * g x) ∧
      ∀ l s : ℝ, 0 < l → l < s → s < 1 → onAnnulus G p R A F c (h ∘ σ) g l s := by
  have hp (j : ℕ) : approx G p R (r j) A (b j) (h j) :=
    ⟨hG j,hs j,weak_coulomb_of_scalar _ hm (hG j) (hc j),hg j,mem j,hd j⟩
  obtain ⟨σ,hσ,c,bc,hw,hl,cG,cc,ha⟩ := coulomb_extraction b hb hG hc
  obtain ⟨τ,hτ,g,ht,hf,han⟩ := annulus_limit hR hRp sA (hr.comp hσ.tendsto_atTop)
    (b := b ∘ σ) (h := h ∘ σ) (G := G) (B := B) (F := F) (fun j => hp (σ j))
    (fun j => hb (σ j)) hw ha (fun j => he (σ j))
  exact ⟨hp,σ ∘ τ,hσ.comp hτ,c,g,bc,fun i u v L => (hw i u v L).comp hτ.tendsto_atTop,
    fun i u v => (hl i u v).comp hτ.tendsto_atTop,weak_coulomb_of_scalar _ hm cG cc,ht,hf,han⟩

open CurvatureRegularityD0202 BoundaryHodge.Localization
open PunctureExteriorYM (chart_vector)
open scoped _root_.Manifold

/-- A singleton family on the closed ball of radius p.R/2, before taking
all smaller dilations. No compact ambient manifold is needed. -/
theorem patch_metric (p : Patch) :
    ∃ m : BoundaryHodge.Metrics Unit, ∀ x, m.inv () x = (metricField p (p.R/2) x)⁻¹ := by
  let K := Metric.closedBall (0 : V) 1
  let R := p.R/2
  have hr : 0 < R := half_pos p.pos
  have inc : MapsTo (fun x => R • x) K p.e.source := by
    intro x hx
    rw [p.src,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (by simpa [K,Metric.mem_closedBall] using hx)).trans_lt
      (half_lt_self p.pos)
  have pos (x : V) (hx : x ∈ K) : (metricField p R x).PosDef := by
    have e : metricField p R x = NormalGauge.Coordinates.pullGram p.g 1 p.e (R • x) := by
      apply Matrix.ext
      intro i j
      simp [metricField,Patch.metric,Patch.push,unitVec,NormalGauge.Coordinates.pullGram,
        NormalGauge.Coordinates.pullPair]
      rfl
    rw [e]
    exact NormalGauge.Coordinates.gram_positive p.g 1 one_pos p.e p.smooth p.invSmooth (inc hx)
  have smooth (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => metricField p R x i j) K := by
    obtain ⟨U,hu,eu⟩ := chart_vector p (unitVec i)
    obtain ⟨W,hw,ew⟩ := chart_vector p (unitVec j)
    have q := (p.g.smooth _ p.e.open_target _ _ hu hw).comp p.smooth p.e.mapsTo
    have H : ContDiffOn ℝ ∞ (fun y => p.metric y (unitVec i) (unitVec j)) p.e.source := by
      apply (contMDiffOn_iff_contDiffOn.mp q).congr
      intro x hx
      simp [Patch.metric,eu _ hx,ew _ hx]
    exact H.comp (f := fun x => R • x) (by fun_prop) inc
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : V) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact Metric.nonempty_ball.mpr zero_lt_one)
  have hE : EntryFamily K (fun _ : Unit => metricField p R) :=
    fun i j => Family.fixed hu (smooth i j)
  have hI := hE.inv fun _ x hx => (pos x hx).isUnit
  exact ⟨⟨fun _ x => (metricField p R x)⁻¹,fun _ x hx => (pos x hx).inv,
    fun t i j => (hI i j).smooth t,fun k i j => (hI i j).jets k⟩,fun _ => rfl⟩

theorem patch_family (p : Patch) :
    ∃ m : BoundaryHodge.Metrics (Unit × NormalGauge.Scale),
      ∀ R : ℝ, 0 < R → R ≤ p.R/2 → ∃ t, ∀ x, m.inv t x = (metricField p R x)⁻¹ := by
  obtain ⟨m,hm⟩ := patch_metric p
  refine ⟨NormalGauge.scaledFamily m,?_⟩
  intro R hr hs
  have hp := half_pos p.pos
  let s : NormalGauge.Scale := ⟨R/(p.R/2),div_nonneg hr.le hp.le,(div_le_one hp).mpr hs⟩
  refine ⟨((),s),fun x => ?_⟩
  change m.inv () (s.val • x) = _
  rw [hm]
  simp only [metricField,smul_smul,show p.R/2 * s.val = R from mul_div_cancel₀ R hp.ne']
end IndexGeometry.GEO12.YM.Puncture.Limit

namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge GaugeSpaces GaugeClosed GaugeBounds
open scoped Matrix.Norms.Operator NNReal
open private coeffJet smoothJet pd Jet.unique allInGroup from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {T : Type} [TopologicalSpace T] {m : BoundaryHodge.Metrics T} {t : T}
    {n : ℕ} {G : StructureGroup n} {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem smooth_gauge_equation {A a : Forms n q}
    {u : Coeff BoundaryHodge.ball q n 2}
    (hu : GaugeMap G u) (hs : SmoothRep u) (ha : Acts A u a) :
    ∃ g : X → Mat n, (∀ v w, ContDiffOn ℝ ∞ (fun x => g x v w) BoundaryHodge.ball) ∧
      (∀ x ∈ BoundaryHodge.ball, g x ∈ G.carrier) ∧
      value u =ᵐ[BoundaryHodge.μ] g ∧
      ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
        dTest g i x = g x * value (a i) x - value (A i) x * g x := by
  obtain ⟨g,he,hg⟩ := hs
  have sm (v w) : ContDiffOn ℝ ∞ (fun x => g x v w) BoundaryHodge.ball :=
    (hg v w).mono Metric.ball_subset_closedBall
  have H : ContDiffOn ℝ ∞ g BoundaryHodge.ball := by
    let L : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat n :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    exact L.contDiff.comp_contDiffOn (f := fun x v w => g x v w)
      (contDiffOn_pi.mpr fun v => contDiffOn_pi.mpr (sm v))
  refine ⟨g,sm,allInGroup G BoundaryHodge.ball.isOpen g H.continuousOn ?_,he,ae_all_iff.mpr ?_⟩
  · filter_upwards [he,hu] with x hx hy
    exact hx ▸ hy
  intro i
  have z := coeffJet (Support.GaugeBounds.piece u (zeroSobolevIndex 4 1)) i
  rw [Support.GaugeBounds.pieceZero,Support.GaugeBounds.pieceFirst] at z
  have d := Jet.unique z (smoothJet (Ω := BoundaryHodge.ball) H i) he
  filter_upwards [d,Support.GaugeBounds.gaugeEq hu ha i,he,
    ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet] with x dx ax ex hx
  have e : dTest g i x = pd i g x := by
    apply Matrix.ext
    intro v w
    let L := (Matrix.entryLinearMap ℝ ℂ v w : Mat n →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hd := (H.contDiffAt (BoundaryHodge.ball.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (L ∘ g) x (EuclideanSpace.single i 1) = _
    rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,pd,coordinateVector,EuclideanSpace.basisFun_apply]
    rfl
  rw [e,← dx,← ex,ax,add_sub_cancel_left]

theorem change_exponent {A a : Forms n q} {b : Forms n 2}
    {u : Coeff BoundaryHodge.ball q n 2}
    (hA : Connection G A) (hu : GaugeMap G u) (hs : SmoothRep u) (ha : Acts A u a)
    (sm : ∀ i, SmoothRep (a i)) (hc : Coulomb m t a)
    (hb : ∀ i, value (b i) =ᵐ[BoundaryHodge.μ] value (a i)) :
    Connection G b ∧ Coulomb m t b ∧ (∀ i, SmoothRep (b i)) ∧
    ∃ g : X → Mat n, (∀ v w, ContDiffOn ℝ ∞ (fun x => g x v w) BoundaryHodge.ball) ∧
      (∀ x ∈ BoundaryHodge.ball, g x ∈ G.carrier) ∧
      ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
        dTest g i x = g x * value (b i) x - value (A i) x * g x ∧
        ∀ k, strength b i k x = (g x)ᴴ * strength A i k x * g x := by
  have ev := ae_all_iff.mpr hb
  obtain ⟨g,hg,mem,eq,der⟩ := smooth_gauge_equation hu hs ha
  refine ⟨?_,?_,?_,g,hg,mem,?_⟩
  · filter_upwards [ev,GaugeSpaces.preserves G u A a hu hA ha] with x hx hy
    exact fun i => (hx i).symm ▸ hy i
  · intro v w φ hφ
    refine (integral_congr_ae ?_).trans (hc v w φ hφ)
    filter_upwards [ev] with x hx
    simp only [hx]
  · intro i
    obtain ⟨f,hf,hf'⟩ := sm i
    exact ⟨f,(hb i).trans hf,hf'⟩
  · have e (i k : I) := Jet.unique (coeffJet (b i) k) (coeffJet (a i) k) (hb i)
    filter_upwards [ev,eq,der,ae_all_iff.mpr (fun i => ae_all_iff.mpr (e i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (Support.GaugeBounds.covariance hu ha i))]
      with x hx ex dx dex cx
    intro i
    refine ⟨by rw [hx,dx],fun k => ?_⟩
    rw [← ex,← cx i k]
    simp only [strength,hx,dex]


open CurvatureRegularityD0202
/-- A threshold uniform down to the puncture. Both the input energy
and the selected metric use the scaled unit-ball coordinates. -/
theorem scaled_gauges (p : Patch) (G : StructureGroup n) :
    ∃ (m : BoundaryHodge.Metrics (Unit × NormalGauge.Scale)) (ε B : ℝ),
    0 < ε ∧ 0 < B ∧ ∀ R : ℝ, 0 < R → R ≤ p.R/2 →
    ∃ t, (∀ x, m.inv t x = (metricField p R x)⁻¹) ∧
    let q : ℝ≥0 := 3
    letI : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
    ∀ A : Forms n q, Connection G A → (∀ i, SmoothRep (A i)) →
      NormalGauge.energy m t G A < ENNReal.ofReal ε →
      ∃ (b : Forms n 2), ‖b‖ ≤ B ∧ Connection G b ∧ Coulomb m t b ∧
        (∀ i, SmoothRep (b i)) ∧
      ∃ g : X → Mat n, (∀ v w, ContDiffOn ℝ ∞ (fun x => g x v w) BoundaryHodge.ball) ∧
        (∀ x ∈ BoundaryHodge.ball, g x ∈ G.carrier) ∧
        ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
          dTest g i x = g x * value (b i) x - value (A i) x * g x ∧
          ∀ k, strength b i k x = (g x)ᴴ * strength A i k x * g x := by
  obtain ⟨m,hm⟩ := patch_family p
  obtain ⟨ε,C,he,hC,H⟩ := criticalCoulomb _ m n G
  obtain ⟨D,hD,cmp⟩ := NormalGauge.uniform_energy m G
  refine ⟨m,(ε/2)/D,C*(ε/2),by positivity,by positivity,?_⟩
  intro R hr hs
  obtain ⟨t,ht⟩ := hm R hr hs
  refine ⟨t,ht,?_⟩
  intro q A hA sm hsmall
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
  have bound : ENNReal.ofReal D * NormalGauge.energy m t G A ≤ ENNReal.ofReal (ε/2) := by
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (ε/2/D) := mul_le_mul_right hsmall.le _
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le,mul_div_cancel₀ _ hD.ne']
  obtain ⟨u,a,b,hu,hsm,ha,sma,hc,hb,hn⟩ := H t A hA sm (ε/2)
    (half_pos he).le (half_lt_self he) (fun i j v w => (cmp t A hA i j v w).trans bound)
  exact ⟨b,hn,change_exponent hA hu hsm ha sma hc hb⟩

open PunctureExteriorYM (dTest_mul)

variable {p : Patch} {R r : ℝ} {A : Form p.M n 1} {F : Form p.M n 2}

/-- Smooth exterior agreement in the rescaled chart, before or after a
further smooth change of gauge on the full ball. -/
def ExteriorGauge (G : StructureGroup n) (p : Patch) (R r : ℝ)
    (A : Form p.M n 1) (F : Form p.M n 2) (c : Forms n q) (u : X → Mat n) : Prop :=
  (∀ v w, ContDiffOn ℝ ∞ (fun x => u x v w) (shell r 1)) ∧
  (∀ x ∈ shell r 1, u x ∈ G.carrier) ∧
  ∀ᵐ x ∂volume.restrict (shell r 1 : Set X), ∀ i,
    dTest u i x = u x * value (c i) x - pullA p R A i x * u x ∧
    ∀ k, strength c i k x = (u x)ᴴ * pullF p R F i k x * u x

theorem ExteriorGauge.comp {c : Forms n q} {u v : X → Mat n} {b : Forms n 2}
    (hu : ExteriorGauge G p R r A F c u)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun x => v x i j) BoundaryHodge.ball)
    (mem : ∀ x ∈ BoundaryHodge.ball, v x ∈ G.carrier)
    (he : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i,
      dTest v i x = v x * value (b i) x - value (c i) x * v x ∧
      ∀ k, strength b i k x = (v x)ᴴ * strength c i k x * v x) :
    ExteriorGauge G p R r A F b (fun x => u x * v x) := by
  have sub : (shell r 1 : Set X) ⊆ BoundaryHodge.ball := shell_ball le_rfl
  refine ⟨?_,fun x hx => G.mul _ (hu.2.1 x hx) _ (mem x (sub hx)),?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _ => (hu.1 i k).mul ((hv k j).mono sub))
  filter_upwards [hu.2.2,ae_restrict_of_ae_restrict_of_subset sub he,
    ae_restrict_mem (shell r 1).isOpen.measurableSet] with x hx hy hz
  intro i
  have hd := dTest_mul (u := u) (v := v) (x := x)
    (fun k l => ((hu.1 k l).contDiffAt ((shell r 1).isOpen.mem_nhds hz)).differentiableAt
      (by simp))
    (fun k l => ((hv k l).contDiffAt (BoundaryHodge.ball.isOpen.mem_nhds (sub hz))).differentiableAt
      (by simp)) i
  constructor
  · rw [hd,(hx i).1,(hy i).1,mul_sub,sub_mul]
    simp only [mul_assoc]
    abel
  · intro k
    rw [(hy i).2 k,(hx i).2 k,Matrix.conjTranspose_mul]
    simp only [mul_assoc]

/-- The compactness theorem in unit-ball coordinates, with no assumptions
on any weak limits. The input sequence consists of smooth small-energy
cutoffs agreeing with the original in smooth exterior frames. -/
theorem cutoff_compactness (p : Patch) (G : StructureGroup n) :
    ∃ (m : BoundaryHodge.Metrics (Unit × NormalGauge.Scale)) (ε : ℝ),
      0 < ε ∧ ∀ R : ℝ, 0 < R → R ≤ p.R/2 →
      ∃ t, (∀ x, m.inv t x = (metricField p R x)⁻¹) ∧
      let q : ℝ≥0 := 3
      letI : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
      ∀ (A : Form p.M n 1) (F : Form p.M n 2),
      SmoothOnForm (p.e '' (Metric.ball 0 R \ {0})) A →
      ∀ (r : ℕ → ℝ) (c : ℕ → Forms n q) (u : ℕ → X → Mat n),
      Tendsto r atTop (𝓝 0) → (∀ j, Connection G (c j)) → (∀ j i, SmoothRep (c j i)) →
      (∀ j, NormalGauge.energy m t G (c j) < ENNReal.ofReal ε) →
      (∀ j, ExteriorGauge G p R (r j) A F (c j) (u j)) →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (b : ℕ → Forms n 2) (a : Forms n 2) (h : ℕ → X → Mat n) (g : X → Mat n),
        (∀ j, approx G p R (r (σ j)) A (b j) (h j)) ∧
        (∀ j, ExteriorGauge G p R (r (σ j)) A F (b j) (h j)) ∧
        (∃ C : ℝ, ∀ j, ‖b j‖ ≤ C) ∧
        (∀ i v w, weakSeq (fun j => b j i v w) (a i v w)) ∧
        Support.GaugeClosed.LpLimit b a ∧ WeakCoulomb G (metricField p R) a ∧
        (∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h j x) atTop (𝓝 (g x))) ∧
        (∀ᵐ x ∂BoundaryHodge.μ, ∀ i k, strength a i k x = (g x)ᴴ * pullF p R F i k x * g x) ∧
        ∀ l s : ℝ, 0 < l → l < s → s < 1 → onAnnulus G p R A F a h g l s := by
  obtain ⟨m,ε,B,hε,_,H⟩ := scaled_gauges p G
  refine ⟨m,ε,hε,?_⟩
  intro R hR hRp
  obtain ⟨t,ht,chooseGauge⟩ := H R hR hRp
  refine ⟨t,ht,?_⟩
  intro q A F sA r c u hr hc sm he hu
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
  choose b hb hG co sb v sv mv hv using fun j => chooseGauge (c j) (hc j) (sm j) (he j)
  let f := fun j x => u j x * v j x
  have hf (j : ℕ) : ExteriorGauge G p R (r j) A F (b j) (f j) :=
    (hu j).comp (sv j) (mv j) (hv j)
  obtain ⟨hp,σ,hσ,a,g,_,hw,hl,ha,hg,hF,ann⟩ := compact_coulomb_frames
    (F := F) (h := f) hR (hRp.trans_lt (half_lt_self p.pos)) sA
    (fun x _ => ht x) hr hb hG co sb (fun j => (hf j).1) (fun j => (hf j).2.1)
    (fun j => (hf j).2.2.mono fun _ hx i => (hx i).1)
    (fun j => (hf j).2.2.mono fun _ hx i => (hx i).2)
  exact ⟨σ,hσ,b ∘ σ,a,f ∘ σ,g,fun j => hp _,fun j => hf _,⟨B,fun j => hb _⟩,
    hw,hl,ha,hg,hF,ann⟩
end IndexGeometry.GEO12.YM.Puncture.Limit

namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge _root_.IndexGeometry.GEO12.Geometry C601 CurvatureEstimate CurvatureRegularityD0202 GaugeSpaces
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {n d : ℕ} {G : StructureGroup n} {p : Patch}
    {T : Type} [TopologicalSpace T] {m : BoundaryHodge.Metrics T} {t : T}

open PunctureExteriorYM (trace_basis chart_vector dTest_comp dTest_congr)

lemma pair_basis (g : RiemannianMetric M) (G : StructureGroup n) {x : M} (hd : M.dim = d)
    (e : Module.Basis (Fin d) ℝ (Tangent M x)) {U : Set M} {F : Form M n 2}
    (hf : SmoothOnForm U F) (hx : x ∈ U) :
    let K := (Matrix.of (fun a b => g.g x (e a) (e b)))⁻¹
    formPair g (fun a b => G.inner a b) F F x =
      (∑ i, ∑ j, ∑ k, ∑ l, K i k * K j l * G.inner (F x ![e i,e j]) (F x ![e k,e l])) / 2 := by
  intro K
  have innerTrace (v w : Tangent M x) :
      oncePair g G F F x v w = ∑ j, ∑ l, K j l * G.inner (F x ![v,e j]) (F x ![w,e l]) := by
    apply trace_basis g x hd e
    · intro z
      constructor
      · intro a b
        simp only [← rightMap_apply, map_add, LinearMap.add_apply]
      · intro t a
        simp only [← rightMap_apply, map_smul, LinearMap.smul_apply]
    · intro z
      constructor
      · intro a b
        simp only [← rightMap_apply, map_add]
      · intro t a
        simp only [← rightMap_apply, map_smul]
  rw [formPair_eq]
  change traceMetric g x (oncePair g G F F x) / 2 = _
  have k := once_regular g G hf hf
  rw [trace_basis g x hd e _ (k.left x hx) (k.right x hx)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun j k => ∑ l, K i k * K j l *
    G.inner (F x ![e i,e j]) (F x ![e k,e l]))]
  simp only [innerTrace,Finset.mul_sum,mul_assoc,K]

lemma scaled_tensor {R : ℝ} {x : X} (hm : m.inv t x = (metricField p R x)⁻¹)
    (hz : R • x ∈ p.e.source) {U : Set p.M} {F : Form p.M n 2}
    (hf : SmoothOnForm U F) (hx : p.e (R • x) ∈ U) (G : StructureGroup n) :
    NormalGauge.tensorSq m t G x (fun i j => pullF p R F i j x) / 2 =
    R^4 * formPair p.g (fun a b => G.inner a b) F F (p.e (R • x)) := by
  let L := LinearEquiv.ofBijective (p.push (R • x)).toLinearMap (Data.Truncate.push_bij hz)
  rw [pair_basis p.g G p.dim (unitVec.map L) hf hx,← mul_div_assoc]
  congr 1
  simp only [NormalGauge.tensorSq,hm,metricField,Patch.metric,Module.Basis.map_apply,
    L,LinearEquiv.ofBijective_apply,ContinuousLinearMap.coe_coe,Finset.mul_sum,pullF,map_smul,
    firstMap_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [← rightMap_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring
open Metric

open scoped Pointwise
open private norm_pow_int from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanValue

lemma scale_energy {E : X → ℝ} {ε S R : ℝ} (hR : 0 < R) (rs : R ≤ S)
    (he : 0 < ε) (hn : ∀ z, 0 ≤ E z)
    (hi : IntegrableOn E (Metric.ball 0 S)) (hb : (∫ z in Metric.ball 0 S, E z) < ε^2) :
    eLpNorm (fun x => Real.sqrt (R^4 * E (R • x))) 2 BoundaryHodge.μ < ENNReal.ofReal ε := by
  let f := fun x : X => R^4 * E (R • x)
  have hf (x) : 0 ≤ f x := mul_nonneg (by positivity) (hn _)
  have fi : Integrable f BoundaryHodge.μ := by
    have h := (hi.integrable_indicator Metric.isOpen_ball.measurableSet).comp_smul hR.ne'
    refine (h.restrict (s := (BoundaryHodge.ball : Set X))).const_mul (R^4) |>.congr ?_
    filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet] with x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hz : R • x ∈ Metric.ball (0 : X) S := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hR.le]
      exact (mul_lt_of_lt_one_right hR hx').trans_le rs
    simp only [indicator_of_mem hz,f]
  let g := fun x => Real.sqrt (f x)
  have gs (x) : g x ^ 2 = f x := Real.sq_sqrt (hf x)
  have gm : MemLp g 2 BoundaryHodge.μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      fi.aestronglyMeasurable)).mpr
    exact fi.congr (Eventually.of_forall fun x => (gs x).symm)
  have eq : (eLpNorm g 2 BoundaryHodge.μ).toReal ^ 2 = ∫ z in Metric.ball 0 R, E z := by
    have h := norm_pow_int g 2 (by decide) (μ := BoundaryHodge.μ) (by simpa using gm)
    rw [Nat.cast_ofNat] at h
    rw [← h]
    simp only [Real.norm_eq_abs,sq_abs,gs]
    change (∫ x in Metric.ball (0 : X) 1, R^4 * E (R • x)) = _
    rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos _ E _ hR,
      smul_ball hR.ne',smul_zero,mul_one,Real.norm_of_nonneg hR.le,smul_eq_mul,
      show Module.finrank ℝ X = 4 by simp [X],← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),one_mul]
  have hlt := lt_of_le_of_lt (setIntegral_mono_set hi (Eventually.of_forall hn)
    (Eventually.of_forall (Metric.ball_subset_ball rs))) hb
  rw [← eq] at hlt
  apply (ENNReal.toReal_lt_toReal gm.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal he.le]
  exact lt_of_pow_lt_pow_left₀ 2 he.le hlt

open GaugeBounds GaugeClosed
lemma small_energy {R S ε : ℝ} (hR : 0 < R) (rs : R ≤ S) (sp : S ≤ p.R)
    (he : 0 < ε) (hm : ∀ x, m.inv t x = (metricField p R x)⁻¹)
    {B : Form p.M n 1} {H : Form p.M n 2} (sb : SmoothOnForm (p.domain S) B)
    (lb : ∀ x ∈ p.domain S, ∀ v, part B x v ∈ G.lie) (hc : Curvature (p.domain S) B H)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {c : Forms n q}
    (hf : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i j, strength c i j x = pullF p R H i j x)
    (hi : IntegrableOn (fun z => p.density z * size p.g H G (p.e z)^2) (ball 0 S))
    (hb : (∫ z in ball 0 S, p.density z * size p.g H G (p.e z)^2) < ε^2) :
    NormalGauge.energy m t G c < ENNReal.ofReal ε := by
  have hs := hR.trans_le rs
  have o : IsOpen (p.domain S) := by
    rw [← p.image hs sp]
    exact p.e.isOpen_image_of_subset_source isOpen_ball (p.sub sp)
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) (scale_energy hR rs he
    (fun z => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hi hb)
  filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet,hf] with x hx fx
  have hz : R • x ∈ ball (0 : X) S := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hR.le]
    exact (mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hx)).trans_le rs
  have hy : p.e (R • x) ∈ p.domain S := p.image hs sp ▸ mem_image_of_mem p.e hz
  have dens : m.density t x = p.density (R • x) := by
    simp [BoundaryHodge.Metrics.density,hm x,Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv,Real.sqrt_inv,metricField,Patch.density]
  simp only [fx,dens,mul_div_assoc,scaled_tensor (hm x) (p.sub sp hz) hc.1 hy G,
    size,Real.sq_sqrt (formPair_nonneg p.g G o sb lb hc hy)]
  rw [mul_left_comm]
  rfl

lemma pullA_smooth {R S : ℝ} (hR : 0 < R) (rs : R < S) (sp : S ≤ p.R)
    {B : Form p.M n 1} (sb : SmoothOnForm (p.domain S) B)
    (i : I) (u v : Fin n) :
    ContDiffOn ℝ ∞ (fun x => pullA p R B i x u v) (ball 0 (S/R)) := by
  have o : IsOpen (p.domain S) := by
    rw [← p.image (hR.trans rs) sp]
    exact p.e.isOpen_image_of_subset_source isOpen_ball (p.sub sp)
  have sub : p.domain S ⊆ p.e.target := by
    rw [← p.image (hR.trans rs) sp]
    exact (image_mono (p.sub sp)).trans p.e.image_source_eq_target.subset
  obtain ⟨Y,hy,eq⟩ := chart_vector p (R • unitVec i)
  have sm := sb _ o Subset.rfl (fun _ => Y) (fun _ => hy.mono sub)
  have map : MapsTo p.e (ball 0 S) (p.domain S) := by
    rw [← p.image (hR.trans rs) sp]
    exact mapsTo_image _ _
  have H := contMDiffOn_iff_contDiffOn.mp ((sm u v).comp (p.smooth.mono (p.sub sp)) map)
  have inc : MapsTo (fun x : X => R • x) (ball 0 (S/R)) (ball 0 S) := by
    intro x hx
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hR.le,mul_comm]
    exact (lt_div_iff₀ hR).mp (mem_ball_zero_iff.mp hx)
  apply (H.comp (f := fun x => R • x) (by fun_prop) inc).congr
  intro x hx
  simp only [Function.comp_apply,eq _ (p.sub sp (inc hx))]
  rfl
open P102.Sobolev

lemma smooth_coeff {q : ℝ≥0∞} [Fact (1 ≤ q)] {s : ℝ} (hs : 1 < s)
    {H : X → Mat n} (h : ∀ u v, ContDiffOn ℝ ∞ (fun x => H x u v) (ball 0 s)) :
    ∃ a : Coeff BoundaryHodge.ball q n 1, SmoothRep a ∧
      ∀ᵐ x ∂BoundaryHodge.μ, value a x = H x ∧ ∀ i, partialAt a i x = dTest H i x := by
  let χ : ContDiffBump (0 : X) := ⟨1,(1+s)/2,one_pos,by linarith⟩
  let f := cutFrame χ H
  have sm := cut_smooth χ.contDiff (H := H) fun u v x hx =>
    (h u v).contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (show χ.rOut < s from show (1+s)/2 < s by linarith)
        (χ.tsupport_eq ▸ hx)))
  have cp (u v : Fin n) : HasCompactSupport (fun x => f x u v) := by
    apply χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    exact tsupport_smul_subset_left χ (fun x => H x u v)
  let φ (u v : Fin n) : WholeTests 4 ℂ :=
    ⟨fun x => f x u v,sm u v,cp u v,subset_univ _⟩
  choose w hw using fun u v => smoothTest_hasSobolevRepresentative 1 q (φ u v)
  let a : Coeff BoundaryHodge.ball q n 1 := fun u v => sobolevRestrict BoundaryHodge.ball (w u v)
  have rep (u v : Fin n) (α : SobolevIndex 4 1) :=
    (domainLpRestrict_ae BoundaryHodge.ball (sobolevDerivative (w u v) α)).trans
      (ae_restrict_of_ae (hw u v α))
  have val (u v : Fin n) :
      ⇑(sobolevUnderlying (a u v)) =ᵐ[BoundaryHodge.μ] fun x => f x u v := by
    simpa [multiPartial,zeroSobolevIndex,partialWord,φ] using! rep u v (zeroSobolevIndex 4 1)
  have dv (i : I) (u v : Fin n) :
      ⇑(sobolevDerivative (a u v) (firstIndex i)) =ᵐ[BoundaryHodge.μ] fun x => dTest f i x u v := by
    simpa [multiPartial,firstIndex,partialWord,coordinateVector,φ,dTest] using! rep u v (firstIndex i)
  suffices ha : ∀ᵐ x ∂BoundaryHodge.μ, value a x = H x ∧ ∀ i, partialAt a i x = dTest H i x from
    ⟨a,⟨H,ha.mono fun _ hx => hx.1,fun u v => (h u v).mono (closedBall_subset_ball hs)⟩,ha⟩
  filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet,
    ae_all_iff.mpr (fun u => ae_all_iff.mpr (val u)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun u => ae_all_iff.mpr (dv i u)))] with x hx hv hd
  have eq : f =ᶠ[𝓝 x] H := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := x) hx] with y hy
    simp [f,cutFrame,hy]
  refine ⟨(Matrix.ext hv).trans eq.eq_of_nhds,fun i => (Matrix.ext (hd i)).trans ?_⟩
  exact dTest_congr eq i

open scoped _root_.Manifold
open VectorField
lemma chart_commute {z : X} (hz : z ∈ p.e.source) {Y Z : TangentField p.M}
    (hy : VectorFieldOn p.M p.e.target Y) (hw : VectorFieldOn p.M p.e.target Z)
    {v w : X} (ey : ∀ a ∈ p.e.source, Y (p.e a) = p.push a v)
    (ew : ∀ a ∈ p.e.source, Z (p.e a) = p.push a w) :
    Geometry.bracket Y Z (p.e z) = 0 := by
  have h : p.e.MDifferentiable 𝓘(ℝ,V) p.M.model :=
    ⟨p.smooth.mdifferentiableOn (by simp),p.invSmooth.mdifferentiableOn (by simp)⟩
  have inv (a) (ha : a ∈ p.e.source) : (p.push a).IsInvertible := ⟨h.mfderiv ha,rfl⟩
  have aux {W : TangentField p.M} {b : X} (e : ∀ a ∈ p.e.source, W (p.e a) = p.push a b) :
      mpullback 𝓘(ℝ,V) p.M.model p.e W =ᶠ[𝓝 z] (fun a : V => (b : TangentSpace 𝓘(ℝ,V) a)) := by
    filter_upwards [p.e.open_source.mem_nhds hz] with a ha
    exact (inv a ha).inverse_apply_eq.mpr (e a ha)
  have H := p.e.open_target.mem_nhds (p.e.map_source hz)
  have : IsManifold p.M.model (minSmoothness ℝ 2) p.M := .of_le (n := ∞) (by simp)
  have k := mpullback_mlieBracket
    ((hy.contMDiffAt H).mdifferentiableAt (by simp))
    ((hw.contMDiffAt H).mdifferentiableAt (by simp))
    (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)) (by simp)
  rw [← mlieBracketWithin_univ (I := 𝓘(ℝ,V)),(aux ey).mlieBracketWithin_vectorField_eq_nhds (aux ew),
    mlieBracketWithin_eq_lieBracketWithin] at k
  rw [← (p.push z).map_zero,(inv z hz).inverse_apply_eq.symm]
  exact k.trans (by simp [lieBracketWithin])

lemma pull_curvature {R : ℝ} {x : X} {U : Set p.M}
    (hz : R • x ∈ p.e.source) (hy : p.e (R • x) ∈ U) (o : IsOpen U)
    {B : Form p.M n 1} {H : Form p.M n 2} (sb : SmoothOnForm U B)
    (hc : Curvature U B H) (i j : I) :
    dTest (pullA p R B j) i x - dTest (pullA p R B i) j x +
      (pullA p R B i x * pullA p R B j x - pullA p R B j x * pullA p R B i x) =
      pullF p R H i j x := by
  choose Y sy ey using fun k => chart_vector p (R • unitVec k)
  have sv (k) : ∀ᶠ a in 𝓝 (p.e (R • x)), VF a (Y k) := by
    filter_upwards [p.e.open_target.mem_nhds (p.e.map_source hz)] with a ha
    exact (sy k).contMDiffAt (p.e.open_target.mem_nhds ha)
  have deriv (k l : I) : dTest (pullA p R B l) k x = dir (Y k) (ev B (Y l)) (p.e (R • x)) := by
    rw [dir,ey k _ hz,← dTest_comp hz (evS o sb hy (sv l))]
    ext u v
    have h : (fun y => pullA p R B l y u v) =ᶠ[𝓝 x]
        fun y => ev B (Y l) (p.e (R • y)) u v := by
      filter_upwards [(show Continuous (fun y : X => R • y) by fun_prop).continuousAt
        (p.e.open_source.mem_nhds hz)] with y hh
      simp only [ev,ey l _ hh,pullA]
    exact DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) _
  have df (k) := (sv k).self_of_nhds.mdifferentiableAt (by simp)
  have eq := bil_eq o sb hy (df i) (df j)
  rw [ey i _ hz,ey j _ hz] at eq
  rw [deriv,deriv,pullF,hc.2 _ hy,curv,← bil_eq o sb hy (extDF _) (extDF _),ext_self,ext_self,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,eq,C601.R,lev B (Geometry.bracket _ _),
    chart_commute hz (sy i) (sy j) (ey i) (ey j),map_zero]
  simp only [pullA,ev,ey i _ hz,ey j _ hz]
  abel

/-- A smooth full-ball connection gives a Sobolev representative after dilation.
Its curvature and energy use the metric in the same scaled coordinates. -/
theorem scaled_cutoff (q : ℝ≥0∞) [Fact (1 ≤ q)] {R S ε : ℝ}
    (hR : 0 < R) (rs : R < S) (sp : S ≤ p.R)
    (he : 0 < ε) (hm : ∀ x, m.inv t x = (metricField p R x)⁻¹)
    {B : Form p.M n 1} {H : Form p.M n 2} (sb : SmoothOnForm (p.domain S) B)
    (lb : ∀ x ∈ p.domain S, ∀ v, part B x v ∈ G.lie) (hc : Curvature (p.domain S) B H)
    (hi : IntegrableOn (fun z => p.density z * size p.g H G (p.e z)^2) (ball 0 S))
    (hb : (∫ z in ball 0 S, p.density z * size p.g H G (p.e z)^2) < ε^2) :
    ∃ c : Forms n q, Connection G c ∧ (∀ i, SmoothRep (c i)) ∧
      NormalGauge.energy m t G c < ENNReal.ofReal ε ∧
      (∀ᵐ x ∂BoundaryHodge.μ, ∀ i, value (c i) x = pullA p R B i x) ∧
      ∀ᵐ x ∂BoundaryHodge.μ, ∀ i j, strength c i j x = pullF p R H i j x := by
  have hs := hR.trans rs
  have o : IsOpen (p.domain S) := by
    rw [← p.image hs sp]
    exact p.e.isOpen_image_of_subset_source isOpen_ball (p.sub sp)
  choose c sm rep using fun i =>
    smooth_coeff (q := q) ((one_lt_div hR).mpr rs) (pullA_smooth hR rs sp sb i)
  have loc : ∀ᵐ x ∂BoundaryHodge.μ, R • x ∈ p.e.source ∧ p.e (R • x) ∈ p.domain S := by
    filter_upwards [ae_restrict_mem BoundaryHodge.ball.isOpen.measurableSet] with x hx
    have hz : R • x ∈ ball (0 : X) S := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hR.le]
      exact (mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hx)).trans rs
    exact ⟨p.sub sp hz,p.image hs sp ▸ mem_image_of_mem p.e hz⟩
  have hf : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i j, strength c i j x = pullF p R H i j x := by
    filter_upwards [loc,ae_all_iff.mpr rep] with x hx f
    intro i j
    rw [strength,(f i).1,(f j).1,(f i).2,(f j).2]
    exact pull_curvature hx.1 hx.2 o sb hc i j
  refine ⟨c,?_,sm,small_energy hR rs.le sp he hm sb lb hc hf hi hb,
    (ae_all_iff.mpr rep).mono fun _ h i => (h i).1,hf⟩
  filter_upwards [loc,ae_all_iff.mpr rep] with x hx f
  intro i
  rw [(f i).1]
  exact lb _ hx.2 _

open private curvature_change from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureOriginal

lemma diff_frame {x : M} {A B : Form M n 1} {g : M → Mat n}
    (hu : Unitary (g x)) (he : ∀ v, part B x v = transform A g x v)
    (v : Tangent M x) :
    Gauge.diff g x v = g x * part B x v - part A x v * g x := by
  rw [he, transform, mul_add,← mul_assoc,← mul_assoc,hu.2,one_mul,
    ← mul_assoc,hu.2,one_mul,add_sub_cancel_left]

lemma relative_diff {x : M} {C A B : Form M n 1} {u v f : M → Mat n}
    (su : S x u) (sf : S x f) (hu : Unitary (u x)) (hv : Unitary (v x))
    (eu : ∀ a, part A x a = transform C u x a)
    (ev' : ∀ a, part B x a = transform C v x a)
    (ef : u * f =ᶠ[𝓝 x] v) (w : Tangent M x) :
    Gauge.diff f x w = f x * part B x w - part A x w * f x := by
  have e := dir_congr (X := Geometry.extend x w) ef
  rw [dir_mul su sf,dir,dir,dir,ext_self,diff_frame hu eu,diff_frame hv ev',
    ← ef.self_of_nhds,Pi.mul_apply] at e
  apply_fun (u x * ·) using (show Function.Injective (u x * ·) from by
    intro a b h
    simpa only [← mul_assoc,hu.1,one_mul] using congrArg ((u x)ᴴ * ·) h)
  change u x * Gauge.diff f x w = u x * (f x * part B x w - part A x w * f x)
  rw [eq_sub_of_add_eq' e]
  noncomm_ring

/-- Two frames in the same atlas determine a smooth relative frame wherever
both are defined. The transition functions cancel in the product uᴴ v. -/
lemma relative_frame (d : Data p G) {R S r : ℝ} {W : Set p.M}
    (o : IsOpen W) (hp : R ≤ p.R) (sa : W ⊆ Data.deleted p R)
    (sb : W ⊆ p.e '' {z : V | r < ‖z‖ ∧ ‖z‖ < S})
    {A B : Form p.M n 1} (ea : d.exterior A R 0) (eb : d.exterior B S r) :
    ∃ f : p.M → Mat n, SmoothMatrix W f ∧ (∀ x ∈ W, f x ∈ G.carrier) ∧
      ∀ x ∈ W, ∀ w, Gauge.diff f x w = f x * part B x w - part A x w * f x := by
  unfold Data.exterior at ea eb
  dsimp only at ea eb
  rw [← Data.deleted_eq] at ea
  obtain ⟨u,su,hu,tu⟩ := ea
  obtain ⟨v,sv,hv,tv⟩ := eb
  have cover := sa.trans (d.deleted_cover hp)
  have point (x : p.M) : ∃ a : Mat n, ∀ i, x ∈ d.U i ∩ W → a = (u i x)ᴴ * v i x := by
    by_cases hx : x ∈ W
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hx)
      refine ⟨(u j x)ᴴ * v j x,?_⟩
      intro i hi
      have ht := (G.unitary _ (d.group i j x ⟨hi.1,hj⟩)).1
      rw [← tu i j x ⟨⟨hi.1,hj⟩,sa hx⟩,← tv i j x ⟨⟨hi.1,hj⟩,sb hx⟩,
        Matrix.conjTranspose_mul,mul_assoc,← mul_assoc (d.t i j x)ᴴ,ht,one_mul]
    · exact ⟨0,fun _ hi => (hx hi.2).elim⟩
  choose f hf using point
  have loc (x : p.M) (hx : x ∈ W) : C601.S x f ∧ f x ∈ G.carrier ∧
      ∀ w, Gauge.diff f x w = f x * part B x w - part A x w * f x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    have nh := ((d.opened i).inter o).mem_nhds (show x ∈ d.U i ∩ W from ⟨hi,hx⟩)
    have U : C601.S x (u i) := fun a b => (su i a b).contMDiffAt
      (mem_of_superset nh (fun _ h => ⟨h.1,sa h.2⟩))
    have V' : C601.S x (v i) := fun a b => (sv i a b).contMDiffAt
      (mem_of_superset nh (fun _ h => ⟨h.1,sb h.2⟩))
    have sf : C601.S x f := by
      intro a b
      apply (U.star.times V' a b).congr_of_eventuallyEq
      filter_upwards [nh] with y hy
      exact congrArg (fun z : Mat n => z a b) (hf y i hy)
    obtain ⟨mu,eu⟩ := hu i x ⟨hi,sa hx⟩
    obtain ⟨mv,ev'⟩ := hv i x ⟨hi,sb hx⟩
    refine ⟨sf,?_,relative_diff U sf (G.unitary _ mu) (G.unitary _ mv) eu ev' ?_⟩
    · rw [hf x i ⟨hi,hx⟩]
      exact G.mul _ (G.inv _ mu) _ mv
    filter_upwards [nh] with y hy
    rw [Pi.mul_apply,hf y i hy,← mul_assoc,(G.unitary _ (hu i y ⟨hy.1,sa hy.2⟩).1).2,one_mul]
  exact ⟨f,fun a b x hx => ((loc x hx).1 a b).contMDiffWithinAt,
    fun x hx => (loc x hx).2.1,fun x hx => (loc x hx).2.2⟩

open PunctureExteriorYM (region region_open region_sub source_mem)

/-- Transport the two geometric connection forms and their curvature to
the unit chart in the common relative frame. -/
theorem exterior_scaled (d : Data p G) {R S r : ℝ}
    (hR : 0 < R) (rs : R < S) (sp : S ≤ p.R) (hr : 0 < r)
    {A B : Form p.M n 1} {F H : Form p.M n 2}
    (ha : original d R A F) (eb : d.exterior B S r) (hc : Curvature (p.domain S) B H)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {c : Forms n q}
    (hv : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i, value (c i) x = pullA p R B i x)
    (hf : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i j, strength c i j x = pullF p R H i j x) :
    ∃ u, ExteriorGauge G p R (r/R) A F c u := by
  let W := region p R (r/R)
  have hp := rs.trans_le sp
  have o : IsOpen W := region_open hR hp
  have sub : W ⊆ Data.deleted p R := region_sub p hR (div_pos hr hR)
  have sub' : W ⊆ p.e '' {z : V | r < ‖z‖ ∧ ‖z‖ < S} := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨R • x,?_,rfl⟩
    change r < ‖R • x‖ ∧ ‖R • x‖ < S
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hR).mp hx.1,
      (mul_lt_of_lt_one_right hR hx.2).trans rs⟩
  have subB : W ⊆ p.domain S := by
    rw [← p.image (hR.trans rs) sp]
    exact sub'.trans (image_mono fun _ hz => mem_ball_zero_iff.mpr hz.2)
  obtain ⟨f,sf,mf,df⟩ := relative_frame d o hp.le sub sub' ha.1 eb
  have frame : FrameChange W f := ⟨sf,fun y hy => G.unitary _ (mf y hy)⟩
  have eq (y) (hy : y ∈ W) (w) : part B y w = transform A f y w := by
    rw [transform,df y hy w,mul_sub,← mul_assoc (f y)ᴴ (f y),← mul_assoc (f y)ᴴ (part A y w),(frame.2 y hy).1,one_mul]
    abel
  have s : SmoothOnForm W A := fun V hv hs => ha.2.1 V hv (hs.trans sub)
  have ca : Curvature W A F := ⟨fun V hv hs => ha.2.2.2.1.1 V hv (hs.trans sub),
    fun y hy => ha.2.2.2.1.2 y (sub hy)⟩
  have cb : Curvature W B H := ⟨fun V hv hs => hc.1 V hv (hs.trans subB),
    fun y hy => hc.2 y (subB hy)⟩
  have cur (y) (hy : y ∈ W) (v) : H y v = (f y)ᴴ * F y v * f y := by
    have h := curvature_change o s ca cb frame eq hy v
    simpa only [← mul_assoc,(frame.2 y hy).1,one_mul] using congrArg ((f y)ᴴ * ·) h
  have inc (x) (hx : x ∈ shell (r/R) 1) : p.e (R • x) ∈ W := ⟨_,⟨_,hx,rfl⟩,rfl⟩
  have smooth (x) (hx : x ∈ shell (r/R) 1) : C601.S (p.e (R • x)) f :=
    fun a b => (sf a b).contMDiffAt (o.mem_nhds (inc x hx))
  refine ⟨fun x => f (p.e (R • x)),?_,fun x hx => mf _ (inc x hx),?_⟩
  · intro a b x hx
    have h := (smooth x hx a b).comp (R • x) (p.smooth.contMDiffAt
      (p.e.open_source.mem_nhds (source_mem hR hp hx.2)))
    exact (h.contDiffAt.comp x (f := fun y : X => R • y) (by fun_prop)).contDiffWithinAt
  have shr : (shell (r/R) 1 : Set X) ⊆ BoundaryHodge.ball := shell_ball le_rfl
  filter_upwards [ae_restrict_mem (shell (r/R) 1).isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset shr hv,ae_restrict_of_ae_restrict_of_subset shr hf]
    with x hx val str
  intro i
  constructor
  · rw [val,dTest_comp (source_mem hR hp hx.2) (smooth x hx),df _ (inc x hx)]
    rfl
  · intro k
    rw [str]
    exact cur _ (inc x hx) _

open scoped NNReal

/-- The exterior equations persist for the approximating Coulomb gauges.
Test there first, and use the weak limit and zero-capacity cutoff to test
on the entire ball. -/
lemma limit_yang_mills (d : Data p G) {R : ℝ} {A : Form p.M n 1} {F : Form p.M n 2}
    {r : ℕ → ℝ} {b : ℕ → Forms n 2} {a : Forms n 2}
    {h : ℕ → X → Mat n} {g : X → Mat n}
    (hR : 0 < R) (hp : R < p.R) (ha : original d R A F)
    (hr : Tendsto r atTop (𝓝 0)) (size : ∀ j, 0 < r j ∧ r j < 1)
    (ap : ∀ j, approx G p R (r j) A (b j) (h j))
    (ext : ∀ j, ExteriorGauge G p R (r j) A F (b j) (h j))
    (bd : ∃ C : ℝ, ∀ j, ‖b j‖ ≤ C)
    (hl : Support.GaugeClosed.LpLimit b a) (hw : WeakCoulomb G (metricField p R) a)
    (hg : ∀ᵐ x ∂BoundaryHodge.μ, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (hf : ∀ᵐ x ∂BoundaryHodge.μ, ∀ i k,
      strength a i k x = (g x)ᴴ * pullF p R F i k x * g x) :
    WeakYangMills G (metricField p R) a := by
  have cur (j : ℕ) : ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * pullF p R F i k x * h j x :=
    (ext j).2.2.mono fun _ hx i => (hx i).2
  exact weak_tests_limit cutoff_cost remove_point d hR hp ha hr size ap cur bd hl hw hg hf
    (fun j => exterior_tests d hR hp ha (size j).1 (size j).2 (ap j) (cur j))

theorem limit_of_finite_energy (d : Data p G) (hi : IntegrableOn d.energy (ball 0 p.R)) :
    conclusion d := by
  obtain ⟨m,ε,he,compact⟩ := cutoff_compactness p G
  obtain ⟨a₀,ha₀,_,orig⟩ := original_exists d (d.decay_of_integrable hi)
  obtain ⟨S,hS,sp,_,ρ,B,H,_,hρ,cut,_⟩ :=
    d.cutoff_sequence (d.integrableOn_deleted_iff.mpr hi) (ε^2) (by positivity)
  let R := min (S/2) (a₀/2)
  have hR : 0 < R := lt_min (half_pos hS) (half_pos ha₀)
  have rs : R < S := (min_le_left _ _).trans_lt (half_lt_self hS)
  have hp : R < p.R := rs.trans sp
  have rp : R ≤ p.R/2 := (min_le_left _ _).trans (by linarith)
  obtain ⟨A,F,ha⟩ := orig R hR ((min_le_right _ _).trans_lt (half_lt_self ha₀))
  obtain ⟨t,ht,extract⟩ := compact R hR rp
  have lim : Tendsto ρ atTop (𝓝 0) := hρ.mono_right nhdsWithin_le_nhds
  obtain ⟨τ,hτ,sub⟩ := extraction_forall_of_eventually
    (fun _ : ℕ => lim.eventually (gt_mem_nhds hR))
  let r := fun j : ℕ => ρ (τ j) / R
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_apply,zero_div] using (lim.comp hτ.tendsto_atTop).div_const R
  have size (j : ℕ) : 0 < r j ∧ r j < 1 :=
    ⟨div_pos (cut (τ j)).1 hR,(div_lt_one hR).mpr (sub j)⟩
  let q : ℝ≥0 := 3
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
  have make (j : ℕ) : ∃ (c : Forms n q) (u : X → Mat n),
      Connection G c ∧ (∀ i, SmoothRep (c i)) ∧
      NormalGauge.energy m t G c < ENNReal.ofReal ε ∧ ExteriorGauge G p R (r j) A F c u := by
    obtain ⟨pos,_,sb,lb,hc,_,eb,int,bound⟩ := cut (τ j)
    obtain ⟨c,con,sm,energy,val,cur⟩ := scaled_cutoff q hR rs sp.le he ht sb lb hc int bound
    obtain ⟨u,eu⟩ := exterior_scaled d hR rs sp.le pos ha eb hc val cur
    exact ⟨c,u,con,sm,energy,eu⟩
  choose c u con sm energy eu using make
  obtain ⟨σ,hσ,b,a,h,g,ap,ext,bd,weak,hl,hw,hg,hf,ann⟩ :=
    extract A F ha.2.1 r c u hr con sm energy eu
  have hr' := hr.comp hσ.tendsto_atTop
  have ym := limit_yang_mills d hR hp ha hr' (fun j => size (σ j)) ap ext bd hl hw hg hf
  exact ⟨R,hR,hp,A,F,ha,r ∘ σ,b,a,h,g,hr',fun j => ⟨(size (σ j)).1,(size (σ j)).2,ap j⟩,
    bd,weak,hw,ym,ann⟩

end IndexGeometry.GEO12.YM.Puncture.Limit

namespace IndexGeometry.GEO12.YM.Puncture

theorem punctureLimit : Specs.IndexGeometry.GEO12.punctureLimit :=
  ⟨Limit.cutoff_cost,fun d hi => Limit.limit_of_finite_energy d hi⟩

end IndexGeometry.GEO12.YM.Puncture

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSupportDensity
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal Pointwise
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}

local notation "S" => Metric.sphere (0 : V) 1

abbrev GMixedMeasure.mixedAreaMeasure (P : Fin m → ConvexBody V) : FiniteMeasure S :=
  A056.Geometry.mixedAreaMeasure P

private def representsArea (P : Fin m → ConvexBody V) (μ : FiniteMeasure S) : Prop :=
  ∀ L : ConvexBody V, ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
    ∫ x : S, bodySupport L x.val ∂μ

private lemma mvCont (hd : Module.finrank ℝ V = m + 1) :
    Continuous (fun p : ConvexBody V × (Fin m → ConvexBody V) =>
      ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons p.1 p.2)) := by
  refine continuous_const.mul ((continuous_mixedVolume hd).comp (continuous_pi fun i => ?_))
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact continuous_fst
  | succ i => simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd

omit [MeasurableSpace V] [BorelSpace V] in
private lemma supportCont (w : V) (hw : ‖w‖ = 1) :
    Continuous (fun L : ConvexBody V => bodySupport L w) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun K L => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact (dist_le_iff_support K L _ dist_nonneg).mp le_rfl w hw

private lemma discreteArea (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P : Fin m → ConvexBody V) (hp : ∀ i, IsPolytope (P i : Set V))
    (hi : (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty) :
    ∃ (μ : FiniteMeasure S), representsArea P μ ∧
    ∃ F : (w : facetNormals (∑ i, P i)) → Fin m → ConvexBody (ℝ ∙ (w : V))ᗮ,
      (∀ (w : facetNormals (∑ i, P i)) i, (F w i : Set (ℝ ∙ (w : V))ᗮ) =
        translatedFace (P i) w w.property.1) ∧
      (μ : Measure S) =
        ∑ᶠ w : facetNormals (∑ i, P i), ENNReal.ofReal (mixedVolume (F w)) •
          Measure.dirac (⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩ : S) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨F,hF,_,ht⟩ := mixedVolume_faces hd hm P hp hi
  let W := facetNormals (∑ i, P i)
  let : Fintype W := (weighted_sum_facets P hp hi (fun _ => 1) (fun _ => one_pos)).2.2.fintype
  let u (w : W) : S := ⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩
  let a (w : W) := mixedVolume (F w)
  have ha (w : W) : 0 ≤ a w := by
    let : Fact (Module.finrank ℝ V = m + 1) := ⟨hd⟩
    exact mixedVolume_nonneg (Submodule.finrank_orthogonal_span_singleton
      (show (w : V) ≠ 0 by intro h; simpa [h] using w.property.1)) (F w)
  let D (w : W) := ENNReal.ofReal (a w) • Measure.dirac (u w)
  have (w : W) : IsFiniteMeasure (D w) := ⟨by simp [D, Measure.smul_apply]⟩
  let μ : FiniteMeasure S := ⟨∑ w : W, D w, by infer_instance⟩
  refine ⟨μ, ?_, F, hF, ?_⟩
  · intro L
    obtain ⟨Q,hq,tq⟩ := exists_inscribed_polytopes L
    have tc : Continuous (fun K : ConvexBody V => ∑ w : W, bodySupport K w * a w) :=
      continuous_finsetSum _ fun w _ => (supportCont (w : V) w.property.1).mul continuous_const
    have eq := tendsto_nhds_unique_of_eventuallyEq
      (((mvCont hd).tendsto (L,P)).comp (tq.prodMk_nhds (tendsto_const_nhds (x := P))))
      ((tc.tendsto L).comp tq) (Eventually.of_forall fun k => by
        have e := ht (Q k) (hq k).1
        rw [finsum_eq_sum_of_fintype] at e
        exact e)
    refine eq.trans ?_
    change (∑ w : W, bodySupport L w * a w) =
      ∫ x : S, bodySupport L x.val ∂(∑ w : W, D w)
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun w _ => ?_
      unfold D
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha w), smul_eq_mul,
        mul_comm]
    · intro w _
      exact ((continuous_bodySupport L).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · rw [finsum_eq_sum_of_fintype]
    rfl

private def testIntegral (μ : FiniteMeasure S) : C(S, ℝ) →L[ℝ] ℝ :=
  let T : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x : S, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
  T.mkContinuous ((μ : Measure S).real Set.univ) (by
    intro f
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm))

private lemma areaUnique (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    {P : Fin m → ConvexBody V} {μ ν : FiniteMeasure S}
    (h : representsArea P μ) (g : representsArea P ν) : μ = ν := by
  have d := dense_support_span (V := V) (by omega)
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let T := testIntegral μ - testIntegral ν
  suffices f.toContinuousMap ∈ T.ker by
    exact sub_eq_zero.mp (show testIntegral μ f.toContinuousMap - testIntegral ν f.toContinuousMap = 0 from this)
  refine closure_minimal ?_ T.isClosed_ker (d _)
  apply Submodule.span_le.mpr
  rintro q ⟨L,hL⟩
  change (∫ x : S, q x ∂μ) - (∫ x : S, q x ∂ν) = 0
  simp_rw [hL]
  exact sub_eq_zero.mpr ((h L).symm.trans (g L))

set_option maxHeartbeats 250000 in
private lemma areaLimit (hd : Module.finrank ℝ V = m + 1)
    {ι : Type*} (l : Ultrafilter ι) {P : Fin m → ConvexBody V}
    (Q : ι → Fin m → ConvexBody V) (t : Tendsto Q l (𝓝 P))
    (μ : ι → FiniteMeasure S) (h : ∀ i, representsArea (Q i) (μ i)) :
    ∃ ν : FiniteMeasure S, representsArea P ν ∧ Tendsto μ l (𝓝 ν) := by
  let A (L : ConvexBody V) (R : Fin m → ConvexBody V) :=
    ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L R)
  have ta (L : ConvexBody V) : Tendsto (fun i => A L (Q i)) l (𝓝 (A L P)) := by
    have tc : Tendsto (fun _ : ι => L) (l : Filter ι) (𝓝 L) := tendsto_const_nhds
    have tp := tc.prodMk_nhds t
    have tt := ((mvCont hd).tendsto (L,P)).comp tp
    simp only [Function.comp_def] at tt
    exact tt
  have mass (i : ι) : A (unitBody V) (Q i) = ((μ i).mass : ℝ) := by
    refine (h i (unitBody V)).trans ?_
    have e (x : S) : bodySupport (unitBody V) x.val = 1 :=
      support_unitBody _ (by simp [Metric.mem_sphere])
    simp_rw [e]
    simp [FiniteMeasure.mass]
  let C := (A (unitBody V) P + 1).toNNReal
  have bound : ∀ᶠ i in (l : Filter ι), (μ i).mass ≤ C := by
    filter_upwards [(ta (unitBody V)).eventually (Iio_mem_nhds
      (lt_add_one (A (unitBody V) P)))] with i hi
    apply NNReal.coe_le_coe.mp
    rw [← mass]
    exact le_trans (le_of_lt hi) (Real.le_coe_toNNReal _)
  obtain ⟨ν,_,tν⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace S C).ultrafilter_le_nhds'
    (l.map μ) bound
  have tv : Tendsto μ l (𝓝 ν) := tν
  refine ⟨ν, ?_, tv⟩
  intro L
  let f : C(S, ℝ) := ⟨_, (continuous_bodySupport L).comp continuous_subtype_val⟩
  exact tendsto_nhds_unique_of_eventuallyEq (ta L)
    (((FiniteMeasure.continuous_integral_continuousMap f).tendsto ν).comp tv)
    (Eventually.of_forall fun i => h i L)

private lemma areaExists (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P : Fin m → ConvexBody V) : representsArea P (mixedAreaMeasure P) := by
  classical
  choose Q hQ tQ using fun i => exists_polytopes_withInterior (P i)
  let R (k : ℕ) (i : Fin m) := Q i k
  have ex (k : ℕ) : ∃ μ, representsArea (R k) μ := by
    let i : Fin m := ⟨0,hm⟩
    have hi : (interior ((∑ j, R k j : ConvexBody V) : Set V)).Nonempty := by
      rw [← Finset.sum_erase_add _ (R k) (Finset.mem_univ i)]
      exact ((∑ j ∈ Finset.univ.erase i, R k j).nonempty.add (hQ i k).2).mono
        subset_interior_add_right
    obtain ⟨μ,hμ,_⟩ := discreteArea hd hm (R k) (fun j => (hQ j k).1) hi
    exact ⟨μ,hμ⟩
  choose μ hμ using ex
  have t : Tendsto R atTop (𝓝 P) := tendsto_pi_nhds.mpr tQ
  obtain ⟨ν,hν,_⟩ := areaLimit hd (Ultrafilter.of atTop) R
    (t.mono_left (Ultrafilter.of_le _)) μ hμ
  exact Classical.epsilon_spec (p := representsArea P) ⟨ν,hν⟩

theorem mixedAreaMeasure_iff (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P : Fin m → ConvexBody V) (μ : FiniteMeasure S) :
    μ = mixedAreaMeasure P ↔ ∀ L : ConvexBody V,
      ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
        ∫ x : S, bodySupport L x.val ∂μ := by
  constructor
  · rintro rfl
    exact areaExists hd hm P
  · exact fun h => areaUnique hd hm h (areaExists hd hm P)

theorem mixedAreaMeasure_poly : GMixedMeasureSpec.mixedAreaMeasure_poly.{u} := by
  intro V _ _ _ _ _ m hd hm P hp hi
  obtain ⟨μ,hμ,h⟩ := discreteArea hd hm P hp hi
  rw [← (mixedAreaMeasure_iff hd hm P μ).mpr hμ]
  exact h

theorem continuous_mixedAreaMeasure (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m) :
    Continuous (mixedAreaMeasure : (Fin m → ConvexBody V) → FiniteMeasure S) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨ν,hν,tν⟩ := areaLimit hd l id (tendsto_id.mono_left hl)
    mixedAreaMeasure (areaExists hd hm)
  rwa [(mixedAreaMeasure_iff hd hm P ν).mpr hν] at tν

end A056.Geometry

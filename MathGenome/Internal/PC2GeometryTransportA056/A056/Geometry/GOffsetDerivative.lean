import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetStability
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOffsetDerivative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
open Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι]

private def areaAt (u : ι → V) (b : ι → ℝ) (i : ι) :=
  volume.real {y : (ℝ ∙ u i)ᗮ | (y : V) + b i • u i ∈ rowPolyhedron u b}

omit [FiniteDimensional ℝ V] in
private lemma rowsMeas (u : ι → V) (b : ι → ℝ) :
    MeasurableSet (rowPolyhedron u b) := by
  unfold rowPolyhedron
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

private lemma slabBound (u : ι → V) (i : ι) (hu : ‖u i‖ = 1)
    (b c : ι → ℝ) (he : ∀ j, j ≠ i → b j = c j) (hl : b i ≤ c i)
    (hc : Bornology.IsBounded (rowPolyhedron u c)) (A ε : ℝ)
    (h : ∀ d : ι → ℝ, (∀ j, j ≠ i → d j = b j) → d i ∈ Set.Ioc (b i) (c i) →
      ‖areaAt u d i - A‖ ≤ ε) :
    ‖volume.real (rowPolyhedron u c) - volume.real (rowPolyhedron u b) -
      A * (c i - b i)‖ ≤ ε * ‖c i - b i‖ := by
  classical
  let U := ℝ ∙ u i
  let S := rowPolyhedron u c \ rowPolyhedron u b
  have ms : MeasurableSet S := (rowsMeas u c).diff (rowsMeas u b)
  have sub : rowPolyhedron u b ⊆ rowPolyhedron u c := by
    intro x hx j
    by_cases hj : j = i
    · subst j
      exact (hx i).trans hl
    rw [← he j hj]
    exact hx j
  let f := S.indicator (1 : V → ℝ)
  have hf : Integrable f volume :=
    (integrable_indicator_iff ms).mpr (integrableOn_const
      (hc.subset Set.sdiff_subset).measure_lt_top.ne)
  let T (p : ℝ × Uᗮ) := p.1 • u i + (p.2 : V)
  have hp : MeasurePreserving T ((volume : Measure ℝ).prod (volume : Measure Uᗮ)) volume := by
    let e : ℝ ≃ₗᵢ[ℝ] U := LinearIsometryEquiv.toSpanUnitSingleton (u i) hu
    exact (U.orthogonalDecomposition.symm.measurePreserving.comp
      (WithLp.volume_preserving_toLp U Uᗮ)).comp
        (e.measurePreserving.prod (MeasurePreserving.id volume))
  have hg := hp.integrable_comp_of_integrable hf
  let g (t : ℝ) := ∫ y : Uᗮ, f (T (t,y))
  have ig : Integrable g volume := hg.integral_prod_left
  have eq : volume.real S = ∫ t, g t := by
    rw [← integral_indicator_one ms]
    refine Eq.trans ?_ (integral_prod _ hg)
    change (∫ x, f x ∂volume) = _
    rw [← hp.map_eq] at hf ⊢
    exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
  have inner_eq (t : ℝ) (y : Uᗮ) : ⟪u i, T (t,y)⟫ = t := by
    simp [T, inner_add_right, real_inner_smul_right, hu,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property]
  let I := Set.Ioc (b i) (c i)
  have mem (t : ℝ) (y : Uᗮ) :
      T (t,y) ∈ S ↔ t ∈ I ∧ ∀ j, j ≠ i → ⟪u j, T (t,y)⟫ ≤ b j := by
    constructor
    · rintro ⟨hc',hb'⟩
      have ho (j) (hj : j ≠ i) : ⟪u j, T (t,y)⟫ ≤ b j := by
        rw [he j hj]
        exact hc' j
      refine ⟨⟨lt_of_not_ge fun hle => hb' ?_, (inner_eq t y).symm.trans_le (hc' i)⟩, ho⟩
      intro j
      by_cases hj : j = i
      · subst j
        exact (inner_eq t y).trans_le hle
      exact ho j hj
    · rintro ⟨⟨ht,ht'⟩,ho⟩
      refine ⟨?_, fun hb' => ht.not_ge ((inner_eq t y).symm.trans_le (hb' i))⟩
      intro j
      by_cases hj : j = i
      · subst j
        exact (inner_eq t y).trans_le ht'
      rw [← he j hj]
      exact ho j hj
  have cut : I.indicator g = g := by
    ext t
    by_cases ht : t ∈ I
    · exact Set.indicator_of_mem ht _
    rw [Set.indicator_of_notMem ht]
    have hz (y : Uᗮ) : f (T (t,y)) = 0 :=
      Set.indicator_of_notMem (fun hy => ht ((mem t y).mp hy).1) _
    simp [g, hz]
  have bound (t : ℝ) (ht : t ∈ I) : ‖g t - A‖ ≤ ε := by
    let d := Function.update b i t
    have di : d i = t := Function.update_self ..
    have dj (j) (hj : j ≠ i) : d j = b j := Function.update_of_ne hj ..
    have md : MeasurableSet {y : Uᗮ | (y : V) + d i • u i ∈ rowPolyhedron u d} :=
      (rowsMeas u d).preimage (continuous_subtype_val.add continuous_const).measurable
    have eg : g t = areaAt u d i := by
      unfold g areaAt
      rw [← integral_indicator_one md]
      apply integral_congr_ae
      filter_upwards with y
      have iff : T (t,y) ∈ S ↔ (y : V) + d i • u i ∈ rowPolyhedron u d := by
        rw [di, add_comm, mem, and_iff_right ht]
        change _ ↔ ∀ j, ⟪u j, T (t,y)⟫ ≤ d j
        constructor
        · intro ho j
          by_cases hj : j = i
          · subst j
            rw [inner_eq, di]
          rw [dj j hj]
          exact ho j hj
        · intro hd j hj
          rw [← dj j hj]
          exact hd j
      simp only [f, Set.indicator, Set.mem_ofPred_eq, iff, Pi.one_apply]
    rw [eg]
    exact h d dj (di.symm ▸ ht : d i ∈ I)
  have mI : volume I < ⊤ := measure_Ioc_lt_top
  have est := norm_setIntegral_le_of_norm_le_const mI
    (f := fun t => g t - A) bound
  have len : volume.real I = c i - b i := Real.volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hl))
  rw [integral_sub ig.integrableOn (integrableOn_const mI.ne), setIntegral_const,
    len, smul_eq_mul, mul_comm _ A, ← integral_indicator measurableSet_Ioc, cut] at est
  rw [← measureReal_sdiff sub (rowsMeas u b) hc.measure_lt_top.ne, eq,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact est

private lemma coordinateBound (u : ι → V) (a : ι → ℝ) (i : ι) (hu : ‖u i‖ = 1)
    {ε r : ℝ} (hr : 0 < r)
    (good : ∀ d : ι → ℝ, ‖d - a‖ < r → Bornology.IsBounded (rowPolyhedron u d) ∧
      ‖areaAt u d i - areaAt u a i‖ ≤ ε)
    (b c : ι → ℝ) (hb : ‖b - a‖ < r) (hc : ‖c - a‖ < r)
    (he : ∀ j, j ≠ i → b j = c j) :
    ‖volume.real (rowPolyhedron u c) - volume.real (rowPolyhedron u b) -
      areaAt u a i * (c i - b i)‖ ≤ ε * ‖c i - b i‖ := by
  have forward (x y : ι → ℝ) (hx : ‖x - a‖ < r) (hy : ‖y - a‖ < r)
      (ho : ∀ j, j ≠ i → x j = y j) (hle : x i ≤ y i) :
      ‖volume.real (rowPolyhedron u y) - volume.real (rowPolyhedron u x) -
        areaAt u a i * (y i - x i)‖ ≤ ε * ‖y i - x i‖ := by
    apply slabBound u i hu x y ho hle (good y hy).1
    intro d hd ht
    apply (good d ?_).2
    rw [pi_norm_lt_iff hr] at hx hy ⊢
    intro j
    by_cases hj : j = i
    · subst j
      have h₁ := hx i
      have h₂ := hy i
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h₁ h₂ ⊢
      constructor <;> linarith [ht.1, ht.2]
    rw [Pi.sub_apply, hd j hj]
    exact hx j
  rcases le_total (b i) (c i) with h | h
  · exact forward b c hb hc he h
  have rev := forward c b hc hb (fun j hj => (he j hj).symm) h
  rw [← norm_neg (_ - _ - _), show -(volume.real (rowPolyhedron u c) -
      volume.real (rowPolyhedron u b) - areaAt u a i * (c i - b i)) =
      volume.real (rowPolyhedron u b) - volume.real (rowPolyhedron u c) -
      areaAt u a i * (b i - c i) by ring, norm_sub_rev (c i)]
  exact rev

private lemma volumeDifferential (u : ι → V) (a : ι → ℝ)
    (hd : 2 ≤ Module.finrank ℝ V) (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1)
    (hb : Bornology.IsBounded (rowPolyhedron u a)) (hi : (interior (rowPolyhedron u a)).Nonempty) :
    HasFDerivAt (fun b => volume.real (rowPolyhedron u b))
      (∑ i, areaAt u a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) a := by
  classical
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro δ hδ
  let ε := δ / ((Fintype.card ι : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR⟩ := (offsetBody u a hd hinj hu hb hi).2.1
  have ev : ∀ᶠ d in 𝓝 a, ∀ i, ‖areaAt u d i - areaAt u a i‖ ≤ ε := by
    apply eventually_all.mpr
    intro i
    have cont : ContinuousAt (fun d => areaAt u d i) a :=
      continuousAt_offsetArea u a hd hinj hu hb hi i
    filter_upwards [cont.eventually (ball_mem_nhds _ hε)] with d h
    rw [← dist_eq_norm]
    exact (mem_ball.mp h).le
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hR.and ev)
  have good (d : ι → ℝ) (hd' : ‖d - a‖ < r) :
      Bornology.IsBounded (rowPolyhedron u d) ∧ ∀ i, ‖areaAt u d i - areaAt u a i‖ ≤ ε := by
    have H := hs (show d ∈ ball a r by rwa [mem_ball, dist_eq_norm])
    exact ⟨isBounded_closedBall.subset H.1.1,H.2⟩
  filter_upwards [ball_mem_nhds a hr] with b h
  rw [mem_ball, dist_eq_norm] at h
  let p (s : Finset ι) (j : ι) := if j ∈ s then b j else a j
  have near (s : Finset ι) : ‖p s - a‖ < r := by
    rw [pi_norm_lt_iff hr] at h ⊢
    intro j
    by_cases hj : j ∈ s
    · simpa [p,hj] using h j
    simp [p,hj,hr]
  let F (d : ι → ℝ) := volume.real (rowPolyhedron u d)
  have est (s : Finset ι) :
      ‖F (p s) - F a - ∑ i ∈ s, areaAt u a i * (b i - a i)‖ ≤
        s.card * (ε * ‖b - a‖) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show p ∅ = a by ext; simp [p]]
      simp
    | @insert i s hi' ih =>
      have step := coordinateBound u a i (hu i) hr
        (fun d hd' => ⟨(good d hd').1,(good d hd').2 i⟩)
        (p s) (p (insert i s)) (near _) (near _) (by
          intro j hj
          simp [p,hj])
      rw [show p (insert i s) i = b i by simp [p], show p s i = a i by simp [p,hi']] at step
      have step' := step.trans (mul_le_mul_of_nonneg_left
        (show ‖b i - a i‖ ≤ ‖b - a‖ from norm_le_pi_norm (b - a) i) hε.le)
      rw [Finset.sum_insert hi', Finset.card_insert_of_notMem hi', Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      convert (norm_add_le _ _).trans (add_le_add ih step') using 2
      unfold F
      ring
  have last := est Finset.univ
  rw [show p Finset.univ = b by ext; simp [p], Finset.card_univ, ← mul_assoc] at last
  have small : (Fintype.card ι : ℝ) * ε ≤ δ := by
    have e : ((Fintype.card ι : ℝ) + 1) * ε = δ :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
  exact last.trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))

private lemma radialVolume (u : ι → V) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    volume.real (rowPolyhedron u (t • a)) =
      t ^ Module.finrank ℝ V * volume.real (rowPolyhedron u a) := by
  have sets : rowPolyhedron u (t • a) = t • rowPolyhedron u a := by
    ext x
    constructor
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      intro i
      rw [real_inner_smul_right, inv_mul_le_iff₀ ht]
      exact hx i
    · rintro ⟨y,hy,rfl⟩ i
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hy i) ht.le
  rw [sets, Measure.real, Measure.addHaar_smul_of_nonneg volume ht.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem offsetDerivative :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    let A := fun i => volume.real
      {y : (ℝ ∙ u i)ᗮ | (y : V) + a i • u i ∈ rowPolyhedron u a}
    HasFDerivAt (fun b => volume.real (rowPolyhedron u b))
      (∑ i, A i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) a ∧
    (Module.finrank ℝ V : ℝ) * volume.real (rowPolyhedron u a) = ∑ i, a i * A i := by
  intro V _ _ _ _ _ ι _ u a hd hinj hu hb hi A
  have H := volumeDifferential u a hd hinj hu hb hi
  refine ⟨H, ?_⟩
  let F (b : ι → ℝ) := volume.real (rowPolyhedron u b)
  let L := ∑ i, A i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have H' : HasFDerivAt F L ((fun t : ℝ => t • a) 1) := by
    simp only [one_smul]
    exact H
  have radial := H'.comp_hasDerivAt 1 ((hasDerivAt_id' (1 : ℝ)).smul_const a)
  have poly := ((hasDerivAt_id' (1 : ℝ)).pow (Module.finrank ℝ V)).mul_const (F a)
  have same : HasDerivAt (fun t : ℝ => t ^ Module.finrank ℝ V * F a) (L ((1 : ℝ) • a)) 1 := by
    apply radial.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (radialVolume u a ht).symm
  have e := poly.unique same
  simp only [one_pow, mul_one, one_smul, L, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at e
  exact e.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end A056.Geometry

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_05

open MeasureTheory
namespace A056.OT

variable {d : ℕ}

private theorem pm_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (L : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

variable {Ω : Type*} [MeasurableSpace Ω] {L : ProbabilityMeasure Ω}
  {x y z : Ω → E d} {μ ν : Pp (E d) 2 (by norm_num)}

private theorem pair_iff (hx : Measurable x) (hy : Measurable y) :
    L.map (fun a => (x a, y a)) ∈ couplings μ.law ν.law ↔
      L.map x = μ.law ∧ L.map y = ν.law := by
  unfold couplings
  rw [Set.mem_ofPred_eq, pm_comp L measurable_fst (hx.prodMk hy),
    pm_comp L measurable_snd (hx.prodMk hy)]
  rfl

private theorem pair_cost (hx : Measurable x) (hy : Measurable y)
    (h : L.map (fun a => (x a, y a)) ∈ couplings μ.law ν.law) :
    Integrable (fun a => ‖x a - y a‖ ^ 2) L.toMeasure ∧
    Wp μ ν ^ 2 ≤ (∫ a, ‖x a - y a‖ ^ 2 ∂L.toMeasure) ∧
    (IsPowerOptimal μ ν (L.map (fun a => (x a, y a))) →
      Wp μ ν ^ 2 = ∫ a, ‖x a - y a‖ ^ 2 ∂L.toMeasure) := by
  have hi := couplingMoment (by norm_num : (1 : ℝ) ≤ 2) μ.2 ν.2 h
  have e := planCost_power (μ := μ) (ν := ν) h
  rw [ProbabilityMeasure.toMeasure_map] at hi e
  rw [MeasureTheory.integral_map (hx.prodMk hy).aemeasurable hi.aestronglyMeasurable] at e
  have hw := wp_rpow μ ν
  simp only [Real.rpow_two, dist_eq_norm] at hw e
  refine ⟨?_, EReal.coe_le_coe_iff.mp (hw.le.trans ((iInf₂_le _ h).trans e.le)), ?_⟩
  · simpa only [Function.comp_def, Real.rpow_two, dist_eq_norm] using
      hi.comp_measurable (hx.prodMk hy)
  · intro ho
    exact EReal.coe_eq_coe_iff.mp (hw.trans (ho.2.symm.trans e))

private theorem point_identity (t : ℝ) (a b c : E d) :
    ‖interpolatePoint t (a,b) - c‖ ^ 2 =
    (1 - t) * ‖a - c‖ ^ 2 + t * ‖b - c‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  simp only [interpolatePoint, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm b a]
  ring

private theorem integrated_identity (t : ℝ)
    (hxz : Integrable (fun a => ‖x a - z a‖ ^ 2) L.toMeasure)
    (hyz : Integrable (fun a => ‖y a - z a‖ ^ 2) L.toMeasure)
    (hxy : Integrable (fun a => ‖x a - y a‖ ^ 2) L.toMeasure) :
    (∫ a, ‖interpolatePoint t (x a,y a) - z a‖ ^ 2 ∂L.toMeasure) =
    (1 - t) * (∫ a, ‖x a - z a‖ ^ 2 ∂L.toMeasure) +
    t * (∫ a, ‖y a - z a‖ ^ 2 ∂L.toMeasure) -
    t * (1 - t) * (∫ a, ‖x a - y a‖ ^ 2 ∂L.toMeasure) := by
  simp_rw [point_identity]
  rw [integral_sub (f := fun a => (1-t) * ‖x a - z a‖ ^ 2 + t * ‖y a - z a‖ ^ 2)
    ((hxz.const_mul (1-t)).add (hyz.const_mul t)) (hxy.const_mul (t*(1-t))),
    MeasureTheory.integral_add (hxz.const_mul _) (hyz.const_mul _)]
  simp only [integral_const_mul]

theorem generalizedUpper : Spec.generalizedUpper := by
  intro d μ₀ μ₁ ν L ox oy t
  have mx : Measurable (fun a : (E d × E d) × E d => a.1.1) := measurable_fst.fst
  have my : Measurable (fun a : (E d × E d) × E d => a.1.2) := measurable_fst.snd
  have mz : Measurable (fun a : (E d × E d) × E d => a.2) := measurable_snd
  obtain ⟨lx,lz⟩ := (pair_iff mx mz).mp ox.1
  have ly := ((pair_iff my mz).mp oy.1).1
  have xy := (pair_iff (μ := μ₀) (ν := μ₁) mx my).mpr ⟨lx,ly⟩
  let ρ : Pp (E d) 2 (by norm_num) :=
    ⟨interpolationLaw (L.map Prod.fst) t, interpolationLaw_moment (μ := μ₀) (ν := μ₁) xy t⟩
  have mu := (continuous_interpolatePoint (d := d) t).measurable
  have law : ρ.law = L.map (fun a => interpolatePoint t a.1) :=
    pm_comp L mu measurable_fst
  refine ⟨ρ, law, ?_⟩
  have u : Measurable (fun a : (E d × E d) × E d => interpolatePoint t a.1) := mu.comp measurable_fst
  have uz := (pair_iff (μ := ρ) (ν := ν) u mz).mpr ⟨law.symm,lz⟩
  obtain ⟨ix,_,ex⟩ := pair_cost mx mz ox.1
  obtain ⟨iy,_,ey⟩ := pair_cost my mz oy.1
  rw [ex ox, ey oy]
  exact (pair_cost u mz uz).2.1.trans_eq
    (integrated_identity t ix iy (pair_cost mx my xy).1)

/-- Lift a plan along a deterministic first marginal, retaining the entire input law. -/
private theorem lift_plan {X : Type} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (π : ProbabilityMeasure X) {f : X → E d} (hf : Measurable f)
    {q : ProbabilityMeasure (E d × E d)} (hq : q ∈ couplings (π.map f) ν.law) :
    ∃ L : ProbabilityMeasure (X × E d), L.map Prod.fst = π ∧
      L.map (fun a => (f a.1,a.2)) = q := by
  let g : X → X × E d := fun a => (a, f a)
  have mg : Measurable g := measurable_id.prodMk hf
  have hp : π.map g ∈ couplings π (π.map f) := by
    constructor
    · rw [pm_comp π measurable_fst mg]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
    · rw [pm_comp π measurable_snd mg]
      rfl
  obtain ⟨G,hg,hq',_⟩ := exists_glued_triple hp hq
  let p : X × E d × E d → X × E d := fun a => (a.1,a.2.1)
  let r : X × E d × E d → X × E d := fun a => (a.1,a.2.2)
  have mp : Measurable p := measurable_fst.prodMk measurable_snd.fst
  have mr : Measurable r := measurable_fst.prodMk measurable_snd.snd
  change G.map p = π.map g at hg
  have mf : Measurable (fun a : X × E d => f a.1) := hf.comp measurable_fst
  have he : ∀ᵐ a ∂G.toMeasure, f a.1 = a.2.1 := by
    apply ae_of_ae_map (p := fun b => f b.1 = b.2) mp.aemeasurable
    rw [← ProbabilityMeasure.toMeasure_map, hg, ProbabilityMeasure.toMeasure_map,
      ae_map_iff mg.aemeasurable (measurableSet_eq_fun mf measurable_snd)]
    exact Filter.Eventually.of_forall fun _ => rfl
  refine ⟨G.map r, ?_, ?_⟩
  · rw [pm_comp G measurable_fst mr]
    change G.map (Prod.fst ∘ p) = π
    rw [← pm_comp G measurable_fst mp, hg]
    exact hp.1
  · rw [pm_comp G (mf.prodMk measurable_snd) mr, ← hq']
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [he] with a ha
    exact Prod.ext ha rfl

theorem displacementLower : Spec.displacementLower := by
  rintro d μ₀ μ₁ ν γ ⟨π,opt,law⟩ t
  obtain ⟨q,oq⟩ := exists_powerOptimal (γ t) ν
  have mu := (continuous_interpolatePoint (d := d) t).measurable
  obtain ⟨L,lp,lq⟩ := lift_plan (ν := ν) (q := q) π mu (by
    change q ∈ couplings (interpolationLaw π t) ν.law
    rw [← law]
    exact oq.1)
  have mx : Measurable (fun a : (E d × E d) × E d => a.1.1) := measurable_fst.fst
  have my : Measurable (fun a : (E d × E d) × E d => a.1.2) := measurable_fst.snd
  have mz : Measurable (fun a : (E d × E d) × E d => a.2) := measurable_snd
  have u : Measurable (fun a : (E d × E d) × E d => interpolatePoint t a.1) :=
    mu.comp measurable_fst
  rw [← lp] at opt
  rw [← lq] at oq
  obtain ⟨lx,ly⟩ := (pair_iff mx my).mp opt.1
  have lz := ((pair_iff u mz).mp oq.1).2
  obtain ⟨ix,bx,_⟩ := pair_cost (μ := μ₀) (ν := ν) mx mz
    ((pair_iff mx mz).mpr ⟨lx,lz⟩)
  obtain ⟨iy,by',_⟩ := pair_cost (μ := μ₁) (ν := ν) my mz
    ((pair_iff my mz).mpr ⟨ly,lz⟩)
  obtain ⟨ixy,_,exy⟩ := pair_cost mx my opt.1
  rw [exy opt, (pair_cost u mz oq.1).2.2 oq, integrated_identity t ix iy ixy]
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left bx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left by' t.2.1)) le_rfl

end A056.OT

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInverseTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInverseMaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTResolvent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION

open MeasureTheory
namespace A056.OT

variable {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)}

private theorem half_optimal (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    (hp : IsOptimalPlan (powerCost 2) μ ν π) :
    IsOptimalPlan (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ ν π := by
  let f : E d × E d → ℝ := fun z => ‖z.1 - z.2‖ ^ 2
  have eq : powerCost 2 = fun z : E d × E d => (f z : EReal) := by
    funext z
    simp only [powerCost, dist_eq_norm, Real.rpow_two, f]
  have hi : ∀ ρ ∈ couplings μ ν, Integrable f (ρ : Measure (E d × E d)) := by
    intro ρ hρ
    simpa only [Real.rpow_two] using
      euclideanCouplingMoment (by norm_num : (1 : ℝ) ≤ 2) hμ hν hρ
  refine ⟨hp.1, le_antisymm ?_ (iInf₂_le _ hp.1)⟩
  apply le_iInf₂
  intro ρ hρ
  have h : planCost (powerCost 2) π ≤ planCost (powerCost 2) ρ :=
    hp.2.le.trans (iInf₂_le _ hρ)
  rw [eq, planCost, planCost, integral_real (hi π hp.1), integral_real (hi ρ hρ),
    EReal.coe_le_coe_iff] at h
  change planCost (fun z => ((f z / 2 : ℝ) : EReal)) π ≤
    planCost (fun z => ((f z / 2 : ℝ) : EReal)) ρ
  rw [planCost, planCost, integral_real ((hi π hp.1).div_const 2),
    integral_real ((hi ρ hρ).div_const 2), EReal.coe_le_coe_iff,
    integral_div, integral_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

private theorem ac_of_endpoint {m : Measure (E d)} {S : E d → E d} {K : NNReal}
    (hs : LipschitzWith K S) (he : m.map S = μ)
    (ha : (μ : Measure (E d)) ≪ euclideanVolume d) : m ≪ euclideanVolume d := by
  intro N hn
  have hi := H_image_le_lipschitz (hs.lipschitzOnWith (s := N)) (Nat.cast_nonneg d)
  rw [H_eq_euclideanVolume, hn, mul_zero] at hi
  obtain ⟨B, hB, hm, hz⟩ := exists_measurable_superset_of_null (nonpos_iff_eq_zero.mp hi)
  have hb := ha hz
  rw [← he, Measure.map_apply hs.continuous.measurable hm] at hb
  exact measure_mono_null (show N ⊆ S ⁻¹' B from fun x hx => hB ⟨x, hx, rfl⟩) hb

private theorem image_borel {S G : E d → E d} {D A : Set (E d)}
    (hs : Measurable S) (hg : Measurable G) (hi : Set.LeftInvOn G S D)
    (h : A ⊆ D) (ha : MeasurableSet A) : MeasurableSet (S '' A) := by
  have he : S '' A = G ⁻¹' A ∩ {v | S (G v) = v} := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      change G (S z) ∈ A ∧ S (G (S z)) = S z
      rw [hi (h hz)]
      exact ⟨hz, rfl⟩
    · exact fun hv => ⟨G v, hv.1, hv.2⟩
  rw [he]
  exact (ha.preimage hg).inter (measurableSet_eq_fun (hs.comp hg) measurable_id)

private theorem both_graphs (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    (ha : (μ : Measure (E d)) ≪ euclideanVolume d)
    (hb : (ν : Measure (E d)) ≪ euclideanVolume d)
    (hp : IsOptimalPlan (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ ν π) :
    let c : E d × E d → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    ∃ F R, IsOptimalMap c μ ν F ∧ IsOptimalMap c ν μ R ∧
      ∀ᵐ p ∂(π : Measure (E d × E d)), p.2 = F p.1 ∧ p.1 = R p.2 := by
  obtain ⟨hu, _, F, hf, hplan, _⟩ := brenier hμ hν ha
  obtain ⟨_, _, R, hr, _⟩ := brenier hν hμ hb
  obtain ⟨_, _, _, hi, _⟩ := brenier_inverse hμ hν ha hb hf hr
  refine ⟨F, R, hf, hr, ?_⟩
  rw [hu.unique hp hplan, graphLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (measurable_id.prodMk hf.1.1).aemeasurable
    ((measurableSet_eq_fun measurable_snd (hf.1.1.comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_fst (hr.1.1.comp measurable_snd)))).mpr
  exact hi.mono fun x hx => ⟨rfl, hx.symm⟩

theorem inverseTransport : Spec.inverseTransport := by
  intro d hd μ ν π hμ hν ha hb c ho t ht ht' a b m
  have hp : IsOptimalPlan c μ ν π := ho.elim id (half_optimal hμ hν)
  obtain ⟨u, hu, hl, hsupp, ⟨p, _, hsub⟩, hae, _⟩ := brenierGraph hμ hν ha hp
  obtain ⟨S, T, hlin, hs, hinv, _, _, hgs, hgt, ls, lt⟩ :=
    OTPotential.interpolation hd hu hl ⟨p.1, p.2, hsub⟩ ht ht'
  have ms := ls.continuous.measurable
  have mt := lt.continuous.measurable
  have mp := ms.prodMk mt
  have mi : Measurable (interpolatePoint (d := d) b) :=
    ((continuous_const (y := a) |>.smul (continuous_fst (X := E d) (Y := E d))).add
      ((continuous_const (y := b)).smul continuous_snd)).measurable
  have hj : m.map (fun z => (S z, T z)) = (π : Measure (E d × E d)) := by
    unfold m interpolationLaw
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map mp mi]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [hae] with q hq
    exact Prod.ext (hinv _ _ hq).1 (hinv _ _ hq).2
  obtain ⟨h₀, h₁⟩ := mem_couplings_iff.mp hp.1
  rw [← hj, Measure.map_map measurable_fst mp] at h₀
  rw [← hj, Measure.map_map measurable_snd mp] at h₁
  refine ⟨ac_of_endpoint ls h₀ ha, u, S, T, hu, hl, hsupp, hlin, fun z => (hs z).2,
    hinv, hgs, hgt, ls, lt, hj, h₀, h₁, ?_⟩
  obtain ⟨F, R, hf, hr, hpair⟩ := both_graphs hμ hν ha hb hp
  let D := {z | T z = F (S z)} ∩ {z | S z = R (T z)}
  let G := fun x => a • x + b • F x
  let H := fun y => a • R y + b • y
  have mg : Measurable G :=
    (measurable_const (a := a) |>.smul measurable_id).add (measurable_const (a := b) |>.smul hf.1.1)
  have mh : Measurable H :=
    (measurable_const (a := a) |>.smul hr.1.1).add (measurable_const (a := b) |>.smul measurable_id)
  have md : MeasurableSet D := (measurableSet_eq_fun mt (hf.1.1.comp ms)).inter
    (measurableSet_eq_fun ms (hr.1.1.comp mt))
  have full : ∀ᵐ z ∂m, z ∈ D := by
    rw [← hj] at hpair
    exact ae_of_ae_map mp.aemeasurable hpair
  have ig : Set.LeftInvOn G S D := by
    intro z hz
    unfold G
    rw [← hz.1]
    exact hlin z
  have ih : Set.LeftInvOn H T D := by
    intro z hz
    unfold H
    rw [← hz.2]
    exact hlin z
  exact ⟨F, R, D, hf, hr, hpair, mg, mh, md, full, fun _ hz => hz, ig, ih,
    ig.injOn, ih.injOn, fun _ h hm => ⟨image_borel ms mg ig h hm, image_borel mt mh ih h hm⟩⟩

end A056.OT

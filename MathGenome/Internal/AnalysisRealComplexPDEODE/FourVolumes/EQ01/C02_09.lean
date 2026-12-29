import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_09
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace FourVolumes.EQ01.C02_09
open Spec
variable {φ : Plane → ℝ}

private abbrev HalfTest (ψ : Plane → ℝ) := Spatial.Spec.InitialSpaceTimeTest ψ
private abbrev future : Set Plane := Ici 0 ×ˢ univ

private lemma restrictTest (h : Test φ) : HalfTest φ :=
  ⟨h.1.contDiffOn, h.2.isCompact.closure_of_subset
    (inter_subset_left.trans (subset_tsupport φ))⟩

private lemma futureNhds {z : Plane} (hz : 0 < z.1) : future ∈ 𝓝 z :=
  mem_of_superset (continuous_fst.continuousAt (Ici_mem_nhds hz)) fun _ hy => ⟨hy, trivial⟩

-- Restrict the continuous within-derivative to the compact part of the future.
private lemma pullInt (h : HalfTest φ) (v : Plane)
    {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {g : X → Plane}
    (he : IsClosedEmbedding g) (hp : ∀ᵐ x ∂μ, 0 < (g x).1) :
    Integrable (D φ v ∘ g) μ := by
  let K := closure (Function.support φ ∩ future)
  have hk : IsCompact K := h.2
  have hs : K ⊆ future := closure_minimal inter_subset_right (isClosed_Ici.prod isClosed_univ)
  let F := fun z => fderivWithin ℝ φ future z v
  have hc : ContinuousOn F future :=
    (h.1.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
      (by simp)).clm_apply continuousOn_const
  have hi : IntegrableOn (F ∘ g) (g ⁻¹' K) μ :=
    (hc.comp he.continuous.continuousOn (fun _ hx => hs hx)).integrableOn_compact
      (he.isCompact_preimage hk)
  refine ((integrable_indicator_iff (he.isCompact_preimage hk).measurableSet).2 hi).congr ?_
  filter_upwards [hp] with x hx
  by_cases hm : g x ∈ K
  · rw [indicator_of_mem (show x ∈ g ⁻¹' K from hm)]
    simp only [Function.comp_apply, F, D, fderivWithin_of_mem_nhds (futureNhds hx)]
  rw [indicator_of_notMem (show x ∉ g ⁻¹' K from hm)]
  have hz : φ =ᶠ[𝓝 (g x)] fun _ => 0 := by
    filter_upwards [futureNhds hx, hk.isClosed.isOpen_compl.mem_nhds hm] with y hy hy'
    by_contra hn
    exact hy' (subset_closure (show y ∈ Function.support φ ∩ future from ⟨hn,hy⟩))
  simp [D, hz.fderiv_eq]

private lemma dint (h : HalfTest φ) (v : Plane) : Integrable (D φ v) slab :=
  pullInt h v IsClosedEmbedding.id
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))

private lemma along (h : HalfTest φ) (g : ℝ → Plane) (v : Plane)
    (he : IsClosedEmbedding g) (hd : ∀ t, HasDerivAt g v t) (a : ℝ)
    (ha : 0 ≤ (g a).1) (hp : ∀ t ∈ Ioi a, 0 < (g t).1) :
    ∫ t in Ioi a, D φ v (g t) = -φ (g a) := by
  have hm : MapsTo g (Ici a) future := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht'
    · exact ⟨ha,trivial⟩
    exact ⟨(hp t ht').le,trivial⟩
  have hc := (h.1.continuousOn.comp he.continuous.continuousOn hm) a self_mem_Ici
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (m := 0) hc, zero_sub]
  · rfl
  · intro t ht
    have hn := futureNhds (hp t ht)
    exact ((h.1.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
      ).hasFDerivAt.comp_hasDerivAt t (hd t)
  · exact pullInt h v he ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hp)
  · have hk := (he.isCompact_preimage h.2).compl_mem_cocompact
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_atTop a, atTop_le_cocompact hk] with t ht ht'
    symm
    by_contra hn
    exact ht' (subset_closure (show g t ∈ Function.support φ ∩ future from
      ⟨hn, hm (Ioi_subset_Ici_self ht)⟩))

private def side (s : ℝ) : Set Plane := {z | s * z.1 < z.2}
private lemma ms (s : ℝ) : MeasurableSet (side s) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

private def shear (s : ℝ) : Plane ≃ₜ Plane where
  toFun z := (z.1, z.2 + s*z.1)
  invFun z := (z.1, z.2 - s*z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- The shear x = y + st fixes the moving domain. FTC in t retains the initial trace.
private lemma transport (h : HalfTest φ) (s : ℝ) :
    ∫ z, (side s).indicator (D φ (1,s)) z ∂slab =
      -(∫ x : ℝ in Ioi 0, φ (0,x)) := by
  let F := D φ (1,s)
  have hi : Integrable (F ∘ shear s) (pos.prod pos) :=
    pullInt h (1,s) (shear s).isClosedEmbedding
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  rw [integral_prod _ ((dint h (1,s)).indicator (ms s))]
  trans ∫ z, (F ∘ shear s) z ∂pos.prod pos
  · rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_add_right_eq_self (fun x : ℝ => (side s).indicator F (t,x)) (s*t)]
    change _ = ∫ x in Ioi (0:ℝ), F (t,x+s*t)
    rw [← integral_indicator measurableSet_Ioi]
    simp [Set.indicator, side]
  rw [integral_prod_symm _ hi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  let g := fun t : ℝ => (t,x+s*t)
  have he : Function.LeftInverse Prod.fst g := fun _ => rfl
  have hd : ∀ t, HasDerivAt g (1,s) t := by
    intro t
    simpa using (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).const_mul s).const_add x)
  have ha := along h g (1,s)
    (he.isClosedEmbedding continuous_fst (by unfold g; fun_prop)) hd 0 le_rfl (fun _ ht => ht)
  simpa [g, F, Function.comp_def, shear, pos] using ha

private lemma space (h : HalfTest φ) (s : ℝ) :
    ∫ z, (side s).indicator (D φ (0,1)) z ∂slab =
      -(∫ t : ℝ in Ioi 0, φ (t,s*t)) := by
  rw [integral_prod _ ((dint h (0,1)).indicator (ms s)), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  let g := fun x : ℝ => (t,x)
  have he : Function.LeftInverse Prod.snd g := fun _ => rfl
  have ha := along h g (0,1)
    (he.isClosedEmbedding continuous_snd (by unfold g; fun_prop))
    (fun x => (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)) (s*t) (le_of_lt ht) (fun _ _ => ht)
  rw [← integral_indicator measurableSet_Ioi] at ha
  exact ha

private lemma expandD (φ : Plane → ℝ) (z : Plane) (s : ℝ) :
    D φ (1,s) z = D φ (1,0) z + s * D φ (0,1) z := by
  have e : ((1,s) : Plane) = (1,0) + s • ((0,1) : Plane) := by ext <;> simp
  unfold D
  rw [e, map_add, map_smul, smul_eq_mul]

private lemma init (φ : Plane → ℝ) (A : ℝ → ℝ) (ha : A 0 = 0) :
    (∫ x : ℝ, A (initial x) * φ (0,x)) = A 1 * ∫ x : ℝ in Ioi 0, φ (0,x) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x <;> simp [initial, indicator, hx, ha]

private lemma jumpEq (h : HalfTest φ) (A B : ℝ → ℝ) (ha : A 0 = 0) (hb : B 0 = 0) :
    -balance jump A B φ = (B 1 - A 1 / 2) * ∫ t : ℝ in Ioi 0, φ (t,t/2) := by
  let s : ℝ := 1/2
  have e : bulk jump A B φ = fun z =>
      A 1 * (side s).indicator (D φ (1,s)) z +
      (B 1 - A 1 / 2) * (side s).indicator (D φ (0,1)) z := by
    funext z
    have es : s*z.1 = z.1/2 := by unfold s; ring
    by_cases hz : z.1/2 < z.2
    · simp [bulk, jump, indicator, side, es, hz, expandD φ z s]
      unfold s
      ring
    · simp [bulk, jump, indicator, side, es, hz, ha, hb]
  unfold balance
  rw [e, integral_add (((dint h (1,s)).indicator (ms s)).const_mul _)
    (((dint h (0,1)).indicator (ms s)).const_mul _), integral_const_mul, integral_const_mul,
    transport h, space h, init φ A ha]
  simp_rw [show ∀ t : ℝ, s*t = t/2 by intro t; unfold s; ring]
  ring

private abbrev speeds : Measure ℝ := volume.restrict (Ioo 0 1)
private def layer (φ : Plane → ℝ) (w : ℝ → ℝ) (s : ℝ) (z : Plane) :=
  w s * (side s).indicator (D φ (1,s)) z

private lemma layerInt (h : HalfTest φ) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (Function.uncurry (layer φ w)) (speeds.prod slab) := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f speeds :=
    fun _ hf => (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  let S : Set (ℝ × Plane) := {p | p.1*p.2.1 < p.2.2}
  have hm : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  refine ((((hi w hw).mul_prod (dint h (1,0))).add
    ((hi (fun s => w s * s) (by fun_prop)).mul_prod (dint h (0,1)))).indicator hm).congr ?_
  filter_upwards with p
  by_cases hp : p.1*p.2.1 < p.2.2 <;>
    simp [indicator, S, hp, Function.uncurry, layer, side, expandD φ p.2 p.1]
  ring

-- At positive time the contributing speeds form the interval (0, fan z).
private lemma cut (φ : Plane → ℝ) (w : ℝ → ℝ) (z : Plane) (hz : 0 < z.1) :
    (∫ s, layer φ w s z ∂speeds) =
      ∫ s in Ioo 0 (fan z), w s * D φ (1,s) z := by
  have e : (fun s => layer φ w s z) =
      (Iio (z.2/z.1)).indicator (fun s => w s * D φ (1,s) z) := by
    funext s
    simp [layer, side, indicator, lt_div_iff₀ hz]; split <;> simp [*]
  have es : Ioo 0 1 ∩ Iio (z.2/z.1) = Ioo 0 (fan z) := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Iio, fan, lt_max_iff, lt_min_iff]
    grind
  unfold speeds
  rw [e, setIntegral_indicator measurableSet_Iio, es]

-- Average the transport identity with weight 1 for mass and speed for entropy.
private lemma fanEq (h : HalfTest φ) (A B w : ℝ → ℝ) (ha : A 0 = 0) (hw : Continuous w)
    (hwA : ∀ r : ℝ, 0 ≤ r → (∫ s in Ioo 0 r, w s) = A r)
    (hwB : ∀ r : ℝ, 0 ≤ r → (∫ s in Ioo 0 r, w s * s) = B r) :
    balance fan A B φ = 0 := by
  have e : (∫ z, bulk fan A B φ z ∂slab) =
      ∫ z, ∫ s, layer φ w s z ∂speeds ∂slab := by
    apply integral_congr_ae
    have ht : ∀ᵐ z ∂slab, 0 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with z hz
    rw [cut φ w z hz]
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo 0 (fan z)) :=
      fun _ hf => (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hr : 0 ≤ fan z := le_max_left _ _
    have ee (s : ℝ) : w s * D φ (1,s) z = w s * D φ (1,0) z + w s * s * D φ (0,1) z := by
      rw [expandD φ z s]; ring
    simp_rw [ee]
    rw [integral_add ((hi w hw).mul_const _) ((hi (fun s => w s * s) (by fun_prop)).mul_const _),
      integral_mul_const, integral_mul_const, hwA _ hr, hwB _ hr]
    rfl
  unfold balance
  rw [e, ← integral_integral_swap (layerInt h hw), init φ A ha]
  unfold layer
  simp_rw [integral_const_mul, transport h]
  rw [integral_mul_const, hwA 1 zero_le_one]
  ring

private lemma moments₀ (r : ℝ) (hr : 0 ≤ r) :
    (∫ _ : ℝ in Ioo 0 r, (1:ℝ)) = id r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_const]
  simp

private lemma moments₁ (r : ℝ) (hr : 0 ≤ r) :
    (∫ s in Ioo 0 r, s) = flux r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_id]
  simp [flux]

private lemma moments₂ (r : ℝ) (hr : 0 ≤ r) :
    (∫ s in Ioo 0 r, s*s) = q r := by
  simp_rw [← sq]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_pow]
  norm_num [q]

private lemma interior (h : tsupport φ ⊆ {z | 0 < z.1}) (u : Plane → ℝ) :
    balance u flux q φ = ∫ z, bulk u flux q φ z ∂slab := by
  have hz (x : ℝ) : φ (0,x) = 0 := by
    by_contra hn
    exact lt_irrefl (0:ℝ) (h (subset_tsupport φ (show (0,x) ∈ Function.support φ from hn)))
  simp [balance, hz]

private lemma violation : ¬ entropy jump := by
  intro he
  have hn : {z : Plane | 0 < z.1} ∈ 𝓝 ((1,1/2) : Plane) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (0:ℝ) < 1; norm_num)
  obtain ⟨ψ, hs, hc, hd, hr, hv⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
  have ht : Test ψ := ⟨hd, hc⟩
  have hp : ∀ z, 0 ≤ ψ z := fun z => (hr ⟨z,rfl⟩).1
  let g := fun t : ℝ => (t,t/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hl : Function.LeftInverse Prod.fst g := fun _ => rfl
  have hi : 0 < ∫ t : ℝ in Ioi 0, ψ (t,t/2) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_pos_of_integrable_nonneg_nonzero (x := 1) (hd.continuous.comp hg)
        ((hd.continuous.comp hg).integrable_of_hasCompactSupport
          (hc.comp_isClosedEmbedding (hl.isClosedEmbedding continuous_fst hg)))
        (fun t => hp (g t)) (ne_of_eq_of_ne hv one_ne_zero)
    · intro t ht'
      by_contra hn'
      exact ht' (hs (subset_tsupport ψ (show g t ∈ Function.support ψ from hn')))
  have hj := jumpEq (restrictTest ht) flux q (by norm_num [flux]) (by norm_num [q])
  rw [interior hs] at hj
  norm_num [flux, q] at hj
  have hh := he ψ ht hp hs
  linarith

theorem initialBalances : Spec.initialBalances := by
  intro ψ h
  refine ⟨?_, fanEq h id flux (fun _ => 1) rfl continuous_const moments₀ ?_,
    fanEq h flux q id (by norm_num [flux]) continuous_id moments₁ moments₂, ?_⟩
  · have hj := jumpEq h id flux rfl (by norm_num [flux])
    norm_num [flux] at hj
    exact hj
  · intro r hr
    simpa using moments₁ r hr
  · have hj := jumpEq h flux q (by norm_num [flux]) (by norm_num [q])
    convert hj using 2
    norm_num [q, flux]

theorem burgers : Spec.burgers := by
  refine ⟨fun ψ h => initialBalances ψ (restrictTest h), ?_, violation⟩
  intro ψ h _ hs
  rw [← interior hs, (initialBalances ψ (restrictTest h)).2.2.1]

end FourVolumes.EQ01.C02_09

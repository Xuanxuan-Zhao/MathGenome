import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedData
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
namespace A056.OrientedSuperposition
open private unit_integrable from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

variable {N : ℕ} {U : Opens (E N)} {m : ℤ}
private lemma signed_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : F) :
    ‖(-1 : ℝ) • x‖ = ‖x‖ := by rw [neg_one_smul, norm_neg]

set_option maxHeartbeats 1500000 in
theorem mass_of_polar (T : Current U m) (μ : Measure (E N))
    (hs : ∀ᵐ x ∂μ, x ∈ U)
    (hf : ∀ K : Set (E N), IsCompact K → K ⊆ U → μ K < ⊤)
    (τ : E N → ExteriorVector N m) (hm : AEStronglyMeasurable τ μ)
    (hu : ∀ᵐ x ∂μ, ‖τ x‖ = 1)
    (ha : ∀ α : TestForm U m, T α = ∫ x, τ x (α x) ∂μ) :
    ∃ h : HasLocallyFiniteMass T, (currentMeasure T h).map Subtype.val = μ := by
  have := U.isOpen.locallyCompactSpace
  let ν := μ.comap (Subtype.val : U → E N)
  have hv : ν.map Subtype.val = μ :=
    (map_comap_subtype_coe U.isOpen.measurableSet μ).trans
      (Measure.restrict_eq_self_of_ae_mem hs)
  have : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    unfold ν
    apply lt_of_eq_of_lt (comap_subtype_coe_apply U.isOpen.measurableSet μ K)
    exact hf _ (hK.image continuous_subtype_val) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  have hr : IsRadon ν := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  letI := borel (ExteriorVector N m)
  have : BorelSpace (ExteriorVector N m) := ⟨rfl⟩
  let g := hm.mk τ
  let σ : U → ExteriorVector N m := fun x => hm.mk τ x
  have hσ : Measurable σ := hm.stronglyMeasurable_mk.measurable.comp measurable_subtype_coe
  have hunit : ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
    filter_upwards [hu,hm.ae_eq_mk] with x hx he using (congrArg Norm.norm he.symm).trans hx
  have he := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hunit' : ∀ᵐ x ∂ν, ‖σ x‖ = 1 := by
    rw [← hv] at hunit
    exact he.ae_map_iff.mp hunit
  have hi := unit_integrable (m := m) hr hσ hunit'
  obtain ⟨⟨ρ,hρ⟩,hvar⟩ := LocalVectorMeasure.density ν hr σ hi
  have eq : ρ.variation = ν := by
    rw [hvar ρ hρ]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hunit'] with x hx
    rw [← ofReal_norm,hx,ENNReal.ofReal_one]; rfl
  have rep : CurrentRepresentation T ρ := by
    refine ⟨ρ.variation_radon,σ,hσ,?_,?_,?_⟩
    · rw [eq]
      simpa only [massNorm_eq_norm] using hunit'
    · rw [eq]
      exact hρ
    · intro α
      rw [eq,ha]
      calc
        _ = ∫ x, g x (α x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hm.ae_eq_mk] with x hx using congrArg (fun z : ExteriorVector N m => z (α x)) hx
        _ = _ := by rw [← hv]; exact he.integral_map (μ := ν) (fun x => g x (α x))
  have h := (CurrentMeasure.converse ρ).2 T rep
  exact ⟨h,by rw [(CurrentMeasure.representation T h).2.1 ρ rep,eq,hv]⟩

set_option maxHeartbeats 1800000 in
theorem mass : OrientedSuperpositionSpec.mass := by
  intro N U m M θ ξ b hc
  have happ := orientedCurrent_apply hc
  obtain ⟨_,_,hM,hn,_,ht,hξ,_,P,_,hp⟩ := hc
  let μ := (H (exteriorArity N m)).restrict M
  have hm : AEStronglyMeasurable θ μ := by
    have h := ht.aestronglyMeasurable
    rw [Measure.restrict_restrict U.isOpen.measurableSet, Set.inter_eq_self_of_subset_right hM] at h
    exact h
  let f := fun x => ENNReal.ofReal |θ x|
  have hfm : AEMeasurable f μ := by simpa only [Real.norm_eq_abs] using hm.aemeasurable.norm.ennreal_ofReal
  let s := fun x => if θ x < 0 then (-1 : ℝ) else 1
  have hs : AEStronglyMeasurable s μ := by
    have hsm : Measurable (fun t : ℝ => if t < 0 then (-1 : ℝ) else 1) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (hsm.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  refine mass_of_polar _ (μ.withDensity f) ?_ ?_ (fun x => s x • ξ x)
    ((hs.smul hξ).mono_ac (withDensity_absolutelyContinuous _ _)) ?_ ?_
  · apply (ae_withDensity_iff' hfm).mpr
    filter_upwards [ae_restrict_mem₀ hn] with x hx _ using hM hx
  · intro K hk hku
    rw [withDensity_apply _ hk.measurableSet]
    have hi := ht.integrableOn_compact_subset hku hk
    simpa only [HasFiniteIntegral, f, ← Real.norm_eq_abs, ofReal_norm] using hi.hasFiniteIntegral
  · apply (ae_withDensity_iff' hfm).mpr
    filter_upwards [hp] with x hx _
    have h : ‖ξ x‖ = 1 :=
      (massNorm_eq_norm (m := m) (ξ x)).symm.trans (unit_mass (m := m) hx.1)
    unfold s
    split
    · exact (signed_norm (F := ExteriorVector N m) _).trans h
    · exact (congrArg Norm.norm (one_smul ℝ (ξ x))).trans h
  · intro α
    rw [happ, integral_withDensity_eq_integral_toReal_smul₀ hfm
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f, ENNReal.toReal_ofReal (abs_nonneg _), ContinuousLinearMap.smul_apply,
      smul_eq_mul,s]
    split
    · rename_i h
      rw [abs_of_neg h]; ring
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)]; ring


theorem integer_support {ι : Type*} {f : ι → ℝ} (h : Summable f)
    (hi : ∀ i, ∃ z : ℤ, f i = z) : (Function.support f).Finite := by
  have he : ∀ᶠ i in cofinite, f i = 0 := by
    filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const zero_lt_one,
      h.tendsto_cofinite_zero.eventually_const_lt neg_one_lt_zero] with i h₁ h₂
    obtain ⟨z,hz⟩ := hi i
    rw [hz] at h₁ h₂ ⊢
    have h₃ : z < 1 := by exact_mod_cast h₁
    have h₄ : -1 < z := by exact_mod_cast h₂
    simp [show z = 0 by omega]
  exact he

theorem integer_sum {ι : Type*} {f : ι → ℝ} (h : Summable f)
    (hi : ∀ i, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑' i, f i = z := by
  classical
  have hf := integer_support h hi
  choose z hz using hi
  refine ⟨∑ i ∈ hf.toFinset, z i, ?_⟩
  rw [tsum_eq_sum (s := hf.toFinset) (fun i hi => by simpa using hi)]
  simp only [hz,Int.cast_sum]

theorem point_summable {w : ℕ → E N → ℝ} {K : Set (E N)}
    (h : (∑' i, ∑' x : K, ENNReal.ofReal |w i x|) < ⊤) :
    Summable (fun p : ℕ × K => w p.1 p.2) := by
  apply Summable.of_norm
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  rw [ENNReal.tsum_prod']
  simpa only [← Real.norm_eq_abs, ofReal_norm] using h.ne


private theorem test_sums (α : TestForm U 0) (w : ℕ → E N → ℝ)
    (hl : ∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, ∑' x : K, ENNReal.ofReal |w i x|) < ⊤)
    (v : E N → ℝ) (hv : ∀ x, HasSum (fun i => w i x) (v x)) :
    Summable (fun x => v x * α x (fun _ => 0)) ∧
    HasSum (fun i => ∑' x, w i x * α x (fun _ => 0))
      (∑' x, v x * α x (fun _ => 0)) := by
  let K := tsupport α
  let a := fun x => α x (fun _ => 0)
  have hk : IsCompact K := α.hasCompactSupport
  have ha : Continuous a :=
    (ContinuousAlternatingMap.apply ℝ (E N) ℝ (fun _ : Fin 0 => 0)).continuous.comp α.continuous
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  have h := point_summable (w := w) (hl K hk α.tsupport_subset)
  let F := fun i x => w i x * a x
  have hs : Summable (fun p : ℕ × K => F p.1 p.2) := by
    refine (h.norm.mul_right C).of_norm_bounded ?_
    intro p
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ p.2.property) (abs_nonneg _)
  have hz (x) (hx : x ∉ K) : a x = 0 := by
    unfold a
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  have he (i) : (∑' x : K, F i x) = ∑' x, F i x :=
    tsum_subtype_eq_of_support_subset (by
      intro x hx
      by_contra hn
      exact hx (by simp [F,hz x hn]))
  have he' (x : K) : (∑' i, F i x) = v x * a x := ((hv x).mul_right _).tsum_eq
  have hs' : Summable (fun x : K => v x * a x) :=
    hs.prod_symm.prod.congr he'
  have hsub : Function.support (fun x => v x * a x) ⊆ K := by
    intro x hx
    by_contra hn
    exact hx (by simp [hz x hn])
  have ht := (hasSum_subtype_iff_of_support_subset hsub).mp hs'.hasSum
  refine ⟨ht.summable, ?_⟩
  change HasSum (fun i => ∑' x, F i x) (∑' x, v x * a x)
  rw [ht.tsum_eq]
  simp_rw [← he, ← he']
  have hh : Summable (Function.uncurry (fun i (x : K) => F i x)) := hs
  rw [hh.tsum_comm]
  exact hs.prod.hasSum

set_option maxHeartbeats 2000000 in
theorem points : OrientedSuperpositionSpec.points := by
  classical
  intro N U b w hw hb hl
  let v := fun x => ∑' i, w i x
  have hsub : Function.support v ⊆ ⋃ i, Function.support (w i) := by
    intro x hx
    by_contra hn
    have he (i) : w i x = 0 := by
      by_contra hi
      exact hn (Set.mem_iUnion.mpr ⟨i,hi⟩)
    exact hx (by simp [v,he])
  have hvu := hsub.trans (Set.iUnion_subset fun i => (hw i).1)
  have hvc := (Set.countable_iUnion fun i => (hw i).2).mono hsub
  have hv (x) : HasSum (fun i => w i x) (v x) := by
    apply Summable.hasSum
    by_cases hx : x ∈ U
    · have h := point_summable (w := w) (hl {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx))
      exact h.prod_symm.prod_factor ⟨x,rfl⟩
    · have he (i) : w i x = 0 := by
        by_contra hn
        exact hx ((hw i).1 hn)
      simp [he]
  have hvK (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
      Summable (fun x : K => v x) :=
    (point_summable (w := w) (hl K hk hu)).prod_symm.prod
  let c := fun x => ENNReal.ofReal |v x|
  let μ := Measure.sum fun x => c x • Measure.dirac x
  have hμ (K) (hk : MeasurableSet K) : μ K = ∑' x : K, c x := by
    unfold μ
    rw [Measure.sum_apply _ hk]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ hk,smul_eq_mul,
      Set.indicator, Pi.one_apply,mul_ite,mul_one,mul_zero]
    exact (tsum_subtype K c).symm
  have hfin (K) (hk : IsCompact K) (hu : K ⊆ U) : μ K < ⊤ := by
    rw [hμ _ hk.measurableSet]
    exact lt_top_iff_ne_top.mpr (by
      simpa only [c,← Real.norm_eq_abs,ofReal_norm] using
        tsum_enorm_ne_top_iff_summable_norm.mpr (hvK K hk hu).norm)
  have hmem : ∀ᵐ x ∂μ, x ∈ U := by
    rw [ae_iff]
    change μ (U : Set (E N))ᶜ = 0
    rw [hμ _ U.isOpen.measurableSet.compl, ENNReal.tsum_eq_zero]
    intro x
    have hz : v x = 0 := by by_contra hn; exact x.property (hvu hn)
    simp [c,hz]
  let e := frameVector (fun _ : Fin 0 => (0 : E N))
  have he : ‖e‖ = 1 := frame_norm ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let τ : E N → ExteriorVector N 0 := fun x => if v x < 0 then -e else e
  have hm : AEStronglyMeasurable τ μ := by
    have hs : MeasurableSet {x | v x < 0} :=
      (hvc.mono fun _ h => ne_of_lt h).measurableSet
    exact (stronglyMeasurable_const.ite hs stronglyMeasurable_const).aestronglyMeasurable
  have hu (x) : ‖τ x‖ = 1 := by
    unfold τ
    split
    · exact (norm_neg (E := ExteriorVector N 0) e).trans he
    · exact he
  have hi : LocallyIntegrableOn τ U μ := by
    apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hku hk
    have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hfin K hk hku⟩
    exact (integrable_const (μ := μ.restrict K) (1 : ℝ)).mono' (f := τ) hm.restrict
      (ae_of_all _ fun x => (hu x).le)
  let T : Current U 0 := TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.apply ℝ ℝ) μ τ
  have ha (α : TestForm U 0) : T α = ∫ x, τ x (α x) ∂μ := by
    unfold T
    rw [TestFunction.integralAgainstBilinCLM_eq_integral hi]
    rfl
  have heq : μ = Measure.sum (fun x : Function.support v => c x • Measure.dirac x.val) := by
    ext K hk
    unfold μ
    rw [Measure.sum_apply _ hk,Measure.sum_apply _ hk]
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun x => (c x • Measure.dirac x) K) (s := Function.support v)
    intro x hx
    by_contra hn
    apply hx
    have hz : v x = 0 := not_ne_iff.mp hn
    simp [c,hz]
  have hT (α : TestForm U 0) : HasSum (fun x => v x * α x (fun _ => 0)) (T α) := by
    haveI : Countable (Function.support v) := hvc.to_subtype
    have h := (test_sums α w hl v hv).1
    rw [ha,heq,integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    have heval (x) : (c x).toReal • τ x (α x) = v x * α x (fun _ => 0) := by
      simp only [c,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,τ]
      split
      · rename_i hneg
        rw [abs_of_neg hneg]
        change -v x * -(α x (fun _ => 0)) = _
        ring
      · rename_i hpos
        rw [abs_of_nonneg (le_of_not_gt hpos)]
        rfl
    change HasSum _ (∑' x : Function.support v, (c x).toReal • τ x (α x))
    simp_rw [heval]
    rw [tsum_subtype_eq_of_support_subset (f := fun x => v x * α x (fun _ => 0))
      (Function.support_mul_subset_left _ _)]
    exact h.hasSum
  refine ⟨v,T,hv,⟨rfl,v,hvu,hvc,?_,hT⟩,?_,mass_of_polar T μ hmem hfin τ hm (ae_of_all _ hu) ha⟩
  · split
    · rename_i h
      have hz (x) := integer_sum (hv x).summable (fun i => hb h i x)
      refine ⟨hz,fun K hk hku => ?_⟩
      have hf := integer_support (hvK K hk hku) (fun x => hz x)
      exact (hf.image Subtype.val).subset fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · exact fun K hk hku => (hvK K hk hku).abs
  · intro α
    exact ⟨hT α, (hT α).tsum_eq ▸ (test_sums α w hl v hv).2⟩

open Set
variable {k : ℕ}

private lemma norm_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) (x : F) : ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul,Real.norm_eq_abs]
private lemma nz {F : Type} [NormedAddCommGroup F] {x : F} (h : x ≠ 0) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
private lemma frame_cont : Continuous (frameVector (N := N) (k := k)) := by
  apply continuous_clm_apply.mpr
  intro a
  exact a.cont

private lemma span_frame {P : G N k} {v : Fin k → E N}
    (h : ∀ i, v i ∈ planeSubspace P) (hv : frameVector v ≠ 0) :
    Submodule.span ℝ (range v) = planeSubspace P := by
  have hi : LinearIndependent ℝ v := by
    by_contra hd
    apply hv
    exact ContinuousLinearMap.ext fun a => a.toAlternatingMap.map_linearDependent v hd
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (range_subset_iff.mpr h)
  · rw [finrank_span_eq_card hi, Fintype.card_fin]
    exact P.property.2.symm

private lemma unit_of_frame (hk : 1 ≤ k) {P : G N k} (v : Fin k → E N)
    (h : ∀ i, v i ∈ planeSubspace P) (hv : frameVector v ≠ 0) :
    OrientsPlane (m := k) (‖frameVector v‖⁻¹ • frameVector v) P := by
  have hi : LinearIndependent ℝ v := by
    by_contra hd
    apply hv
    exact ContinuousLinearMap.ext fun a => a.toAlternatingMap.map_linearDependent v hd
  obtain ⟨u,t,hu,he,_⟩ := frame_decomp v hi
  have eq : exteriorLength (m := k) (frameVector v) = ‖frameVector v‖ := by
    rw [he,length_smul,(orthonormal_unit hu).2]
    exact (show ‖t • frameVector u‖ = |t| * 1 by
      exact (norm_scale (F := ExteriorVector N k) t _).trans (by rw [frame_norm hu])).symm
  let i : Fin k := ⟨0,hk⟩
  let w := Function.update v i (‖frameVector v‖⁻¹ • v i)
  have e : ‖frameVector v‖⁻¹ • frameVector v = frameVector w := by
    apply ContinuousLinearMap.ext
    intro a
    change E N [⋀^Fin k]→L[ℝ] ℝ at a
    change ‖frameVector v‖⁻¹ • a.toAlternatingMap v = a.toAlternatingMap w
    unfold w
    rw [AlternatingMap.map_update_smul,Function.update_eq_self]
  have hu' : exteriorLength (m := k) (‖frameVector v‖⁻¹ • frameVector v) = 1 := by
    rw [length_smul,eq,abs_of_nonneg (by positivity),inv_mul_cancel₀ (nz (F := ExteriorVector N k) hv)]
  refine ⟨⟨⟨by omega,Or.inr ⟨w,e⟩⟩,hu'⟩,w,span_frame ?_ ?_,e⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [w,Function.update_self] using (planeSubspace P).smul_mem ‖frameVector v‖⁻¹ (h i)
    · simpa only [w,Function.update_of_ne hj] using h j
  · rw [← e]
    exact smul_ne_zero (inv_ne_zero (nz (F := ExteriorVector N k) hv)) hv

set_option maxHeartbeats 1000000 in
theorem choose_plane (hk : 1 ≤ k) :
    ∃ F : G N k → ExteriorVector N k, StronglyMeasurable F ∧
      ∀ P, OrientsPlane (m := k) (F P) P := by
  classical
  letI := borel (ExteriorVector N k)
  have : BorelSpace (ExteriorVector N k) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector N k)
  let d := denseSeq (Fin k → E N)
  let v := fun i (P : G N k) (j : Fin k) => P.val (d i j)
  let g := fun i (P : G N k) => frameVector (v i P)
  have hc (i) : Continuous (g i) := frame_cont.comp (continuous_pi fun j => by
    change Continuous (fun P : G N k => P.val (d i j))
    fun_prop)
  have hex (P : G N k) : ∃ i, g i P ≠ 0 := by
    let V := planeSubspace P
    have hd : Module.finrank ℝ V = k := P.property.2
    let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
    let u : Fin k → E N := V.subtypeₗᵢ ∘ b
    have hu : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry _
    have he : P.val ∘ u = u := by
      funext j
      rw [Function.comp_apply,plane_projection,Submodule.starProjection_eq_self_iff]
      exact (b j).property
    have ho : IsOpen {w : Fin k → E N | frameVector (P.val ∘ w) ≠ 0} :=
      isOpen_ne_fun (frame_cont.comp (continuous_pi fun j => P.val.continuous.comp
        (continuous_apply j))) continuous_const
    have hm : u ∈ {w : Fin k → E N | frameVector (P.val ∘ w) ≠ 0} := by
      change frameVector (P.val ∘ u) ≠ 0
      rw [he]
      exact fun hz => one_ne_zero ((frame_norm hu).symm.trans (congrArg Norm.norm hz |>.trans (norm_zero (E := ExteriorVector N k))))
    obtain ⟨w,hi,⟨i,rfl⟩⟩ := (show Dense (range d) from denseRange_denseSeq _).inter_open_nonempty _ ho ⟨u,hm⟩
    exact ⟨i,hi⟩
  let f := fun i (P : G N k) => ‖g i P‖⁻¹ • g i P
  have hf : ∀ i, Measurable (f i) := fun i =>
    (Continuous.norm (E := ExteriorVector N k) (hc i)).measurable.inv.smul (hc i).measurable
  have hme := Measurable.find (p := fun i P => g i P ≠ 0) hf
    (fun i => (isOpen_ne_fun (hc i) continuous_const).measurableSet) hex
  refine ⟨_,hme.stronglyMeasurable,fun P => ?_⟩
  exact unit_of_frame hk (v _ P) (fun j => ⟨d _ j,rfl⟩) (Nat.find_spec (hex P))


open private rectSubset ae_chartPiece from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY

theorem sigma_carrier (hk : 1 ≤ k) (hn : k ≤ N) {S : Set (E N)}
    (hr : CountablyRectifiable k S) : SigmaFinite ((H k).restrict S) := by
  obtain ⟨C,hC,hcov,hh⟩ := RectifiableStructure.parametrizations hk hn hr 1 one_pos
  apply Measure.sigmaFinite_of_countable (hC.insert (⋃₀ C)ᶜ)
  · intro A ha
    rcases ha with rfl | ha
    · rw [Measure.restrict_apply (by
        apply MeasurableSet.compl
        apply MeasurableSet.sUnion hC
        intro t ht
        obtain ⟨K,f,L,B,hK,hf,rfl,_⟩ := hh t ht
        exact (hK.image hf.continuous).measurableSet)]
      simpa [sdiff_eq,inter_comm] using hcov.trans_lt ENNReal.zero_lt_top
    obtain ⟨K,f,L,B,hK,hf,rfl,_⟩ := hh A ha
    apply lt_of_le_of_lt (Measure.restrict_le_self _)
    apply lt_of_le_of_lt (H_image_le_lipschitz hf.lipschitzOnWith (Nat.cast_nonneg k))
    rw [H_eq_euclideanVolume]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      hK.measure_lt_top
  · simp

theorem chart_field (hk : 1 ≤ k) (hn : k ≤ N) {S : Set (E N)}
    (hs : NullMeasurableSet S (H k)) (hr : CountablyRectifiable k S) :
    ∃ P : E N → G N k, Measurable P ∧ HasChartTangents S P := by
  let μ := (H k).restrict S
  have : SigmaFinite μ := sigma_carrier hk hn hr
  let W := disjointed (spanningSets μ)
  have hw : ∀ i, MeasurableSet (W i) := MeasurableSet.disjointed (measurableSet_spanningSets _)
  let D := fun i => W i ∩ S
  have hd (i) : NullMeasurableSet (D i) (H k) := (hw i).nullMeasurableSet.inter hs
  have hf (i) : H k (D i) < ⊤ := by
    rw [show D i = W i ∩ S from rfl,← Measure.restrict_apply (hw i)]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ i)
  have hp (i) : ∃ P : E N → G N k, Measurable P ∧
      ∀ᵐ x ∂(H k).restrict (D i), HasApproxTangent (D i) x (P x) := by
    have : IsFiniteMeasure ((H k).restrict (D i)) := isFiniteMeasure_restrict.mpr (hf i).ne
    obtain ⟨P,hP,ht,_⟩ := flatBlowup hk hn (hd i) (rectSubset inter_subset_right hr) inferInstance
    exact ⟨P,hP,ht.mono fun x hx => hx.2.2.2.1⟩
  choose P hP ht using hp
  obtain ⟨T,hT,he⟩ := exists_measurable_piecewise W hw P hP
    (fun i j hij x hx => False.elim (Set.disjoint_left.mp (disjoint_disjointed _ hij) hx.1 hx.2))
  refine ⟨T,hT,D,?_,fun i => ⟨inter_subset_right,hf i,?_⟩⟩
  · simp [D,W,← iUnion_inter,iUnion_disjointed,iUnion_spanningSets]
  · have ht' : ∀ᵐ x ∂H k, x ∈ D i → HasApproxTangent (D i) x (T x) := by
      filter_upwards [(ae_restrict_iff'₀ (hd i)).mp (ht i)] with x hx h
      rw [he i h.1]
      exact hx h
    simpa only [ae_iff,not_imp] using ht'

theorem chart_to_approx (hk : 1 ≤ k) (hn : k ≤ N) {S : Set (E N)}
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (hf : IsLocallyFiniteMeasure ((H k).restrict S)) :
    ∀ᵐ x ∂H k, x ∈ S → HasApproxTangent S x (P x) := by
  obtain ⟨D,hD,hd⟩ := hp
  have h (i) : ∀ᵐ x ∂H k, x ∈ D i → HasApproxTangent (D i) x (P x) →
      HasApproxTangent S x (P x) := by
    have : IsFiniteMeasure ((H k).restrict (D i)) := isFiniteMeasure_restrict.mpr (hd i).2.1.ne
    filter_upwards [tangentCompatibility hk hn (rectSubset (hd i).1 hr) inferInstance hr hf]
      with x hx h ht
    obtain ⟨Q,_,hq,hu⟩ := hx ⟨h,(hd i).1 h⟩
    rwa [hu _ (.inl ht)]
  filter_upwards [ae_all_iff.mpr h,ae_chartPiece hD (fun i => (hd i).2.2)] with x hx hx' hs
  obtain ⟨i,hi,ht⟩ := hx' hs
  exact hx i hi ht

theorem orientation : OrientedSuperpositionSpec.orientation := by
  intro N m hm hn M hs hr
  cases m with
  | negSucc j => omega
  | ofNat k =>
    change 1 ≤ (k : ℤ) at hm
    change (k : ℤ) ≤ N at hn
    have hk : 1 ≤ k := by omega
    have hN : k ≤ N := by omega
    obtain ⟨P,hP,ht⟩ := chart_field hk hN hs hr
    obtain ⟨F,hF,ho⟩ := choose_plane (N := N) hk
    exact ⟨P,F ∘ P,ht,(hF.comp_measurable hP).aestronglyMeasurable,
      ae_of_all _ (fun x => ho (P x)),fun hf =>
        (ae_restrict_iff'₀ hs).mpr (chart_to_approx hk hN hr ht hf)⟩


private lemma frame_coeff (P : G N k) (v : Fin k → E N)
    (hv : Submodule.span ℝ (range v) = planeSubspace P)
    (b : OrthonormalBasis (Fin k) ℝ (planeSubspace P)) :
    ∃ t : ℝ, frameVector v = t • frameVector ((planeSubspace P).subtypeₗᵢ ∘ b) := by
  let u : Fin k → planeSubspace P := fun j => ⟨v j, by
    rw [← hv]; exact Submodule.subset_span (mem_range_self j)⟩
  refine ⟨b.toBasis.det u,?_⟩
  apply ContinuousLinearMap.ext
  intro a
  change E N [⋀^Fin k]→L[ℝ] ℝ at a
  let g := a.toAlternatingMap.compLinearMap (planeSubspace P).subtype
  have e := DFunLike.congr_fun (g.eq_smul_basis_det b.toBasis) u
  rw [AlternatingMap.smul_apply,smul_eq_mul,mul_comm] at e
  exact e

theorem orientation_sign {P : G N k} {ξ η : ExteriorVector N k}
    (hξ : OrientsPlane (m := k) ξ P) (hη : OrientsPlane (m := k) η P) :
    ξ = η ∨ ξ = -η := by
  have hd : Module.finrank ℝ (planeSubspace P) = k := P.property.2
  let b := (stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hd)
  let u : Fin k → E N := (planeSubspace P).subtypeₗᵢ ∘ b
  have hu : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry _
  have aux (z : ExteriorVector N k) (h : OrientsPlane (m := k) z P) :
      z = frameVector u ∨ z = -frameVector u := by
    obtain ⟨h, v,hv,rfl⟩ := h
    change Fin k → E N at v
    obtain ⟨t,ht⟩ := frame_coeff P v hv b
    have he : exteriorLength (m := k) (frameVector v) = 1 := h.2
    change frameVector v = frameVector u ∨ frameVector v = -frameVector u
    rw [ht,length_smul,(orthonormal_unit hu).2,mul_one] at he
    rw [ht]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp he with rfl | rfl
    · exact Or.inl (one_smul ℝ _)
    · exact Or.inr (neg_one_smul ℝ (frameVector u))
  rcases aux ξ hξ with rfl | rfl <;> rcases aux η hη with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (neg_neg (frameVector u)).symm

private lemma flip_plane {P : G N k} (hk : 1 ≤ k) {ξ : ExteriorVector N k}
    (h : OrientsPlane (m := k) ξ P) : OrientsPlane (m := k) (-ξ) P := by
  obtain ⟨h,v,hv,rfl⟩ := h
  change Fin k → E N at v
  change Submodule.span ℝ (range v) = planeSubspace P at hv
  let i : Fin k := ⟨0,hk⟩
  let w := Function.update v i ((-1 : ℝ) • v i)
  have e : -frameVector v = frameVector w := by
    rw [← neg_one_smul ℝ (frameVector v)]
    apply ContinuousLinearMap.ext
    intro a
    change E N [⋀^Fin k]→L[ℝ] ℝ at a
    change (-1 : ℝ) • a.toAlternatingMap v = a.toAlternatingMap w
    unfold w
    rw [AlternatingMap.map_update_smul,Function.update_eq_self]
  have he : exteriorLength (m := k) (-frameVector v) = 1 := by
    rw [← neg_one_smul ℝ (frameVector v),length_smul,abs_neg,abs_one,one_mul]
    exact h.2
  refine ⟨⟨⟨by omega,Or.inr ⟨w,e⟩⟩,he⟩,w,span_frame ?_ ?_,e⟩
  · intro j
    have hm (j) : v j ∈ planeSubspace P := by
      rw [← hv]; exact Submodule.subset_span (mem_range_self j)
    by_cases hj : j = i
    · subst j
      simpa only [w,Function.update_self] using (planeSubspace P).smul_mem (-1 : ℝ) (hm i)
    · simpa only [w,Function.update_of_ne hj] using hm j
  · have hn := unit_mass (m := k) h
    rw [massNorm_eq_norm] at hn
    rw [← e]
    change ‖frameVector v‖ = 1 at hn
    intro hz
    have hzero : frameVector v = 0 := (neg_eq_zero (a := frameVector v)).mp hz
    exact one_ne_zero (hn.symm.trans ((congrArg Norm.norm hzero).trans (norm_zero (E := ExteriorVector N k))))


theorem rect_union {M : ℕ → Set (E N)} (hr : ∀ i, CountablyRectifiable k (M i)) :
    CountablyRectifiable k (⋃ i, M i) := by
  choose D f h hl using hr
  let e := Nat.pairEquiv.symm
  refine ⟨fun j => D (e j).1 (e j).2,fun j => f (e j).1 (e j).2,
    fun j => h _ _,measure_mono_null ?_ (measure_iUnion_null hl)⟩
  rintro x ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,hi,fun hz => hy ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨e.symm (i,j),by simpa using hj⟩

theorem ae_compact {μ : Measure (E N)} {p : E N → Prop}
    (h : ∀ K : Set (E N), IsCompact K → K ⊆ U → ∀ᵐ x ∂μ, x ∈ interior K → p x) :
    ∀ᵐ x ∂μ, x ∈ U → p x := by
  by_cases he : Nonempty U
  · choose K hk hi hs using fun x : U => exists_compact_subset U.isOpen x.property
    have hc : (U : Set (E N)) ⊆ ⋃ x, interior (K x) :=
      fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi _⟩
    obtain ⟨a,ha⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover
      (fun x => interior (K x)) (fun _ => isOpen_interior) hc
    filter_upwards [ae_all_iff.mpr (fun i => h _ (hk (a i)) (hs _))] with x hx hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ha hu)
    exact hx i hi
  · exact ae_of_all _ fun x hx => (he ⟨⟨x,hx⟩⟩).elim

open scoped Topology in
private lemma tangent_local {A K : Set (E N)} {x : E N} {P : G N k}
    (hx : x ∈ interior K) (h : HasApproxTangent (A ∩ K) x P) : HasApproxTangent A x P := by
  obtain ⟨δ,hδ,hK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, (A ∩ K) ∩ Metric.ball x r = A ∩ Metric.ball x r := by
    filter_upwards [(nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (gt_mem_nhds hδ)] with r hr
    have hr : r < δ := hr
    rw [inter_assoc,inter_eq_self_of_subset_right ((Metric.ball_subset_ball hr.le).trans hK)]
  have hd : setDensityRatio k (A ∩ K) x =ᶠ[𝓝[>] 0] setDensityRatio k A x := by
    filter_upwards [he] with r hr
    unfold setDensityRatio
    rw [hr]
  refine ⟨?_,fun a ha => (h.2 a ha).congr' ?_⟩
  · unfold setUpperDensity
    rw [← limsup_congr hd]
    exact h.1
  · filter_upwards [he] with r hr
    rw [hr]


private lemma agree_chart (hk : 1 ≤ k) (hn : k ≤ N) {S A : Set (E N)}
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (ha : A ⊆ S) (hf : H k A < ⊤) :
    ∀ᵐ x ∂H k, x ∈ A → HasApproxTangent A x (P x) ∧
      ∀ Q, HasApproxTangent A x Q → Q = P x := by
  obtain ⟨D,hD,hd⟩ := hp
  have : IsFiniteMeasure ((H k).restrict A) := isFiniteMeasure_restrict.mpr hf.ne
  have h (i) : ∀ᵐ x ∂H k, x ∈ D i → x ∈ A → HasApproxTangent (D i) x (P x) →
      HasApproxTangent A x (P x) ∧ ∀ Q, HasApproxTangent A x Q → Q = P x := by
    have : IsFiniteMeasure ((H k).restrict (D i)) := isFiniteMeasure_restrict.mpr (hd i).2.1.ne
    filter_upwards [tangentCompatibility hk hn (rectSubset (hd i).1 hr) inferInstance
      (rectSubset ha hr) inferInstance] with x hx h h' ht
    obtain ⟨Q,_,hq,hu⟩ := hx ⟨h,h'⟩
    rw [hu _ (.inl ht)]
    exact ⟨hq,fun R hR => hu R (.inr hR)⟩
  filter_upwards [ae_all_iff.mpr h,ae_chartPiece hD (fun i => (hd i).2.2)] with x hx hx' hs
  obtain ⟨i,hi,ht⟩ := hx' (ha hs)
  exact hx i hi hs ht

private lemma subset_chart (hk : 1 ≤ k) (hn : k ≤ N) {S A : Set (E N)}
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (ha : A ⊆ S) : HasChartTangents A P := by
  obtain ⟨D,hD,hd⟩ := hp
  refine ⟨fun i => A ∩ D i,measure_mono_null ?_ hD,fun i => ?_⟩
  · exact fun x hx => ⟨ha hx.1,fun h => hx.2 (by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i,hx.1,hi⟩)⟩
  have hf := (measure_mono (inter_subset_right (s := A))).trans_lt (hd i).2.1
  refine ⟨inter_subset_left,hf,?_⟩
  have he := (agree_chart hk hn hr (P := P) ⟨D,hD,hd⟩
    (inter_subset_left.trans ha) hf).mono fun x h hx => (h hx).1
  simpa only [ae_iff,not_imp] using he

private lemma integer_approx (hk : 1 ≤ k) (hn : k ≤ N) {S A : Set (E N)}
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (ha : A ⊆ S) (hu : A ⊆ U) (hm : NullMeasurableSet A (H k))
    {w : E N → ℝ} (hi : LocallyIntegrableOn w U ((H k).restrict A))
    (hz : ∀ᵐ x ∂(H k).restrict A, ∃ n : ℕ, 0 < n ∧ w x = n) :
    ∀ᵐ x ∂(H k).restrict A, HasApproxTangent A x (P x) := by
  have h : ∀ᵐ x ∂H k, x ∈ U → x ∈ A → HasApproxTangent A x (P x) := by
    apply ae_compact
    intro K hc hku
    have hf : H k (A ∩ K) < ⊤ := by
      rw [inter_comm,← Measure.restrict_apply hc.measurableSet]
      have hi' := hi.integrableOn_compact_subset hku hc
      have : IntegrableOn (fun _ => (1 : ℝ)) K ((H k).restrict A) := by
        refine hi'.mono' aestronglyMeasurable_const ?_ 
        filter_upwards [ae_restrict_of_ae hz] with x hx
        obtain ⟨n,hp,he⟩ := hx
        rw [he,Real.norm_eq_abs,abs_one]
        exact_mod_cast hp
      simpa using (integrableOn_const_iff (C := (1 : ℝ)) (by simp)).mp this
    filter_upwards [agree_chart hk hn hr hp (inter_subset_left.trans ha) hf] with x hx hK hA
    exact tangent_local hK (hx ⟨hA,interior_subset hK⟩).1
  exact (ae_restrict_iff'₀ hm).mpr (h.mono fun _ hx hA => hx (hu hA) hA)


private lemma chart_unique (hk : 1 ≤ k) (hn : k ≤ N) {S A : Set (E N)}
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (ha : A ⊆ S) :
    ∀ᵐ x ∂H k, x ∈ A → ∀ Q, HasApproxTangent A x Q → Q = P x := by
  obtain ⟨D,hD,hd⟩ := subset_chart hk hn hr hp ha
  have h := ae_all_iff.mpr (fun i => agree_chart hk hn hr hp
    ((hd i).1.trans ha) (hd i).2.1)
  filter_upwards [h,ae_chartPiece hD (fun i => (hd i).2.2)] with x hx h' hA Q hQ
  obtain ⟨i,hi,ht⟩ := h' hA
  exact (hx i hi).2 Q (hQ.of_subset (hd i).1 ht.1)

private lemma sign_data {b : Bool} {A S : Set (E N)} {θ : E N → ℝ}
    {ξ η : E N → ExteriorVector N k} (hk : 1 ≤ k) (hn : k ≤ N)
    (hr : CountablyRectifiable k S) {P : E N → G N k} (hp : HasChartTangents S P)
    (ha : A ⊆ S) (he : ∀ x, OrientsPlane (m := k) (η x) (P x))
    (hem : StronglyMeasurable η) (hc : OrientedCarrier b U k A θ ξ) :
    ∃ s : E N → ℝ, (∀ x, s x = 1 ∨ s x = -1) ∧
      AEStronglyMeasurable (A.indicator (fun x => s x * θ x)) (H k) ∧
      ∀ᵐ x ∂H k, x ∈ A → ξ x = s x • η x ∧
        (b = true → ∃ z : ℤ, s x * θ x = z) := by
  classical
  obtain ⟨_,_,hU,hm,hrA,hi,hξ,hz,Q,hQ,ho⟩ := hc
  change NullMeasurableSet A (H k) at hm
  have ht : AEStronglyMeasurable θ ((H k).restrict A) := by
    have h := hi.aestronglyMeasurable
    rw [Measure.restrict_restrict U.isOpen.measurableSet,inter_eq_self_of_subset_right hU] at h
    exact h
  let s := fun x => if ξ x = η x then (1 : ℝ) else -1
  have hs (x) : s x = 1 ∨ s x = -1 := by unfold s; split <;> simp
  have hsm : AEStronglyMeasurable s ((H k).restrict A) :=
    AEStronglyMeasurable.piecewise (hξ.nullMeasurableSet_eq_fun hem.aestronglyMeasurable)
      (f := fun _ => (1 : ℝ)) (g := fun _ => -1) aestronglyMeasurable_const aestronglyMeasurable_const
  refine ⟨s,hs,(aestronglyMeasurable_indicator_iff₀ hm).mpr (hsm.mul ht),?_⟩
  have hq : ∀ᵐ x ∂H k, x ∈ A → Q x = P x := by
    split at hQ
    · filter_upwards [(ae_restrict_iff'₀ hm).mp hQ,chart_unique hk hn hr hp ha] with x hx hx' h
      exact hx' h _ (hx h)
    · filter_upwards [chartTangentCompatibility hk hn hrA hr hQ hp] with x hx h
      exact hx ⟨h,ha h⟩
  have hz' : ∀ᵐ x ∂(H k).restrict A, b = true → ∃ n : ℕ, 0 < n ∧ θ x = n := by
    by_cases h : b = true
    · exact (hz h).mono fun x hx _ => hx
    · simp [h]
  filter_upwards [hq,(ae_restrict_iff'₀ hm).mp ho,(ae_restrict_iff'₀ hm).mp hz'] with x hx hx' hzx h
  constructor
  · have hy : OrientsPlane (m := k) (ξ x) (P x) := hx h ▸ hx' h
    unfold s
    split
    · rename_i e
      exact e.trans (one_smul ℝ (η x)).symm
    · rename_i e
      exact ((orientation_sign hy (he x)).resolve_left e).trans (neg_one_smul ℝ (η x)).symm
  · intro hb
    obtain ⟨n,_,en⟩ := hzx h hb
    rcases hs x with h'|h'
    · exact ⟨n,by simp [h',en]⟩
    · exact ⟨-(n : ℤ),by simp [h',en]⟩

private lemma series_local {μ : Measure (E N)} {g : ℕ → E N → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hf : ∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, ∫⁻ x in K, ‖g i x‖ₑ ∂μ) < ⊤) :
    LocallyIntegrableOn (fun x => ∑' i, g i x) U μ ∧
    ∀ᵐ x ∂μ, x ∈ U → Summable (fun i => g i x) := by
  have h (K) (hc : IsCompact K) (hu : K ⊆ U) :
      (∫⁻ x in K, ∑' i, ‖g i x‖ₑ ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun i => (hm i).restrict.enorm)]
    exact hf K hc hu
  constructor
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hu hc
    refine ⟨(AEMeasurable.tsum (fun i => (hm i).aemeasurable)).aestronglyMeasurable.restrict,?_⟩
    exact lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) (h K hc hu)
  · apply ae_compact
    intro K hc hu
    have he := ae_lt_top' (AEMeasurable.ennreal_tsum (fun i => (hm i).restrict.enorm)) (h K hc hu).ne
    filter_upwards [(ae_restrict_iff' hc.measurableSet).mp he] with x hx hxK
    exact Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.mp (hx (interior_subset hxK)).ne)


private lemma series_test {μ : Measure (E N)} {g : ℕ → E N → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hf : ∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, ∫⁻ x in K, ‖g i x‖ₑ ∂μ) < ⊤)
    {η : E N → ExteriorVector N k} (he : StronglyMeasurable η)
    (hu : ∀ x, IsUnitSimple (m := k) (η x)) (α : TestForm U k) :
    HasSum (fun i => ∫ x, g i x * η x (α x) ∂μ)
      (∫ x, (∑' i, g i x) * η x (α x) ∂μ) := by
  let K := tsupport α
  have hc : IsCompact K := α.hasCompactSupport
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn α.continuous.continuousOn
  let F := fun i x => g i x * η x (α x)
  have ha : StronglyMeasurable (fun x => η x (α x)) := by
    have h : Continuous (fun p : ExteriorVector N k × Covector N k => p.1 p.2) := by fun_prop
    exact h.comp_stronglyMeasurable (he.prodMk α.continuous.stronglyMeasurable)
  have hm' (i) : AEStronglyMeasurable (F i) μ := (hm i).mul ha.aestronglyMeasurable
  have hfin : (∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ) < ⊤ := by
    apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (hf K hc α.tsupport_subset)
      (ENNReal.ofReal_lt_top (r := C)))
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator hc.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · unfold F
      rw [indicator_of_mem hx]
      change ‖g i x * η x (α x)‖ₑ ≤ ‖g i x‖ₑ * ENNReal.ofReal C
      have em (a b : ℝ) : ‖a*b‖ₑ = ‖a‖ₑ * ENNReal.ofReal |b| := by
        simp only [← ofReal_norm,Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
      rw [em]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((eval_unit_le (m := k) (hu x) _).trans (hC x hx))) _
    · simp [F,image_eq_zero_of_notMem_tsupport hx,hx]
  have hi (i) : Integrable (F i) μ :=
    ⟨hm' i,lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ∫⁻ x, ‖F j x‖ₑ ∂μ) i) hfin⟩
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    simp_rw [integral_norm_eq_lintegral_enorm (hm' _)]
    exact ENNReal.summable_toReal hfin.ne
  have e (x) : (∑' i, F i x) = (∑' i, g i x) * η x (α x) := tsum_mul_right
  simpa only [e] using hasSum_integral_of_summable_integral_norm hi hs

private lemma signed_mass {A K : Set (E N)} (hm : NullMeasurableSet A (H k))
    (hc : IsCompact K) (s θ : E N → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (∫⁻ x in K, ‖A.indicator (fun x => s x * θ x) x‖ₑ ∂H k) = orientedMassMeasure k A θ K := by
  have he : (fun x => ‖A.indicator (fun x => s x * θ x) x‖ₑ) =
      A.indicator (fun x => ENNReal.ofReal |θ x|) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem hx,← ofReal_norm,Real.norm_eq_abs]
      rcases hs x with h|h <;> simp [h]
    · simp [hx]
  unfold orientedMassMeasure
  rw [he,setLIntegral_indicator₀ _ (hm.mono Measure.restrict_le_self),withDensity_apply _ hc.measurableSet,
    Measure.restrict_restrict hc.measurableSet,inter_comm]


private lemma sum_integer_abs {f : ℕ → ℝ} (h : Summable f)
    (hi : ∀ i, ∃ z : ℤ, f i = z) (hne : (∑' i, f i) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ |∑' i, f i| = n := by
  obtain ⟨z,he⟩ := integer_sum h hi
  rw [he] at hne ⊢
  refine ⟨z.natAbs,Int.natAbs_pos.mpr (by exact_mod_cast hne),?_⟩
  rw [Nat.cast_natAbs,Int.cast_abs]

private lemma neg_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (x : F) : r • x = (-r) • (-x) := by simp
private lemma neg_meas {F : Type} [NormedAddCommGroup F] {f : E N → F} (h : StronglyMeasurable f) : StronglyMeasurable (fun x => - f x) := h.neg
set_option maxHeartbeats 3000000 in
open Classical in
theorem superposition : OrientedSuperpositionSpec.superposition := by
  intro N U m b M θ ξ hc hl
  have hdeg := (hc 0).1
  have htop := (hc 0).2.1
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
  ·
    change 1 ≤ (k : ℤ) at hdeg
    change (k : ℤ) ≤ N at htop
    have hk : 1 ≤ k := by omega
    have hn : k ≤ N := by omega
    let S := ⋃ i, M i
    have hU : S ⊆ U := iUnion_subset fun i => (hc i).2.2.1
    have hM (i) : NullMeasurableSet (M i) (H k) := (hc i).2.2.2.1
    have hS : NullMeasurableSet S (H k) := NullMeasurableSet.iUnion hM
    have hr : CountablyRectifiable k S := rect_union (fun i => (hc i).2.2.2.2.1)
    obtain ⟨P,hP,hp⟩ := chart_field hk hn hS hr
    obtain ⟨F,hF,ho⟩ := choose_plane (N := N) hk
    let η := F ∘ P
    have he : StronglyMeasurable η := hF.comp_measurable hP
    have hu (x) : OrientsPlane (m := k) (η x) (P x) := ho _
    choose s hs hm ha using fun i =>
      sign_data hk hn hr hp (subset_iUnion M i) hu he (hc i)
    let g := fun i => (M i).indicator (fun x => s i x * θ i x)
    have hf (K : Set (E N)) (hcK : IsCompact K) (hKU : K ⊆ U) :
        (∑' i, ∫⁻ x in K, ‖g i x‖ₑ ∂H k) < ⊤ := by
      unfold g
      simp_rw [signed_mass (hM _) hcK _ _ (hs _)]
      exact hl K hcK hKU
    obtain ⟨hi,hg⟩ := series_local (g := g) hm hf
    let z := fun x => ∑' i, g i x
    let A := Function.support z
    let w := fun x => |z x|
    let ψ := fun x => if z x < 0 then -η x else η x
    have hzm : AEStronglyMeasurable z (H k) :=
      (AEMeasurable.tsum (f := g) fun i => (hm i).aemeasurable).aestronglyMeasurable
    have hA : NullMeasurableSet A (H k) := hzm.nullMeasurableSet_support
    have hsub : A ⊆ S := by
      intro x hx
      by_contra hn
      have hn' (i) : x ∉ M i := fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
      exact hx (by simp [z,g,hn'])
    have hwi : LocallyIntegrableOn w U ((H k).restrict A) := by
      simpa only [Real.norm_eq_abs] using hi.norm.mono_measure (Measure.restrict_le_self (s := A))
    have hψ : AEStronglyMeasurable ψ (H k) :=
      AEStronglyMeasurable.piecewise (hzm.nullMeasurableSet_lt (aestronglyMeasurable_const (b := (0 : ℝ))))
        (f := fun x => -η x) (g := η) (neg_meas (F := ExteriorVector N k) he).aestronglyMeasurable he.aestronglyMeasurable
    have hz (hb : b = true) : ∀ᵐ x ∂(H k).restrict A, ∃ n : ℕ, 0 < n ∧ w x = n := by
      apply (ae_restrict_iff'₀ hA).mpr
      filter_upwards [hg,ae_all_iff.mpr ha] with x hx hx' h
      refine sum_integer_abs (hx (hU (hsub h))) (fun i => ?_) h
      by_cases hy : x ∈ M i
      · simpa only [g,indicator_of_mem hy] using (hx' i hy).2 hb
      · exact ⟨0,by simp [g,hy]⟩
    have hcar : OrientedCarrier b U k A w ψ := by
      refine ⟨hdeg,htop,hsub.trans hU,hA,rectSubset hsub hr,hwi,hψ.restrict,hz,P,?_,?_⟩
      · split
        · rename_i hb
          exact integer_approx hk hn hr hp hsub (hsub.trans hU) hA hwi (hz hb)
        · exact subset_chart hk hn hr hp hsub
      · apply ae_of_all
        intro x
        unfold ψ
        split
        · exact flip_plane hk (hu x)
        · exact hu x
    refine ⟨A,w,ψ,hcar,hsub,by ext x; simp [A,w,Function.mem_support],?_,?_⟩
    · filter_upwards [hg,ae_all_iff.mpr ha] with x hx hx' h
      have hsum : HasSum (fun i => if x ∈ M i then s i x * θ i x else 0) (z x) :=
        (hx (hU h)).hasSum
      by_cases hneg : z x < 0
      · refine ⟨fun i => -s i x,fun i hi => ⟨?_,?_⟩,?_⟩
        · rcases hs i x with h'|h' <;> simp [h']
        · rw [(hx' i hi).1]
          simp only [ψ,if_pos hneg]
          exact neg_pair (F := ExteriorVector N k) _ _
        · simpa only [w,abs_of_neg hneg,neg_mul,neg_ite,neg_zero] using hsum.neg
      · refine ⟨fun i => s i x,fun i hi => ⟨hs i x,?_⟩,?_⟩
        · simpa only [ψ,if_neg hneg] using (hx' i hi).1
        · simpa only [w,abs_of_nonneg (le_of_not_gt hneg)] using hsum
    · intro α
      have hin (i) : orientedCurrent U k (M i) (θ i) (ξ i) α =
          ∫ x, g i x * η x (α x) ∂H k := by
        rw [orientedCurrent_apply (hc i)]
        change (∫ x in M i, θ i x * ξ i x (α x) ∂H k) = _
        rw [← integral_indicator₀ (hM i)]
        apply integral_congr_ae
        filter_upwards [ha i] with x hx
        by_cases hy : x ∈ M i
        · simp only [g,indicator_of_mem hy,(hx hy).1,ContinuousLinearMap.smul_apply,smul_eq_mul]
          ring
        · simp [g,hy]
      have hout : orientedCurrent U k A w ψ α = ∫ x, z x * η x (α x) ∂H k := by
        rw [orientedCurrent_apply hcar]
        change (∫ x in A, w x * ψ x (α x) ∂H k) = _
        rw [← integral_indicator₀ hA]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          unfold ψ w
          split
          · rename_i hn'
            rw [abs_of_neg hn']
            change -z x * -(η x (α x)) = _
            ring
          · rename_i hn'
            rw [abs_of_nonneg (le_of_not_gt hn')]
        · have he : z x = 0 := not_ne_iff.mp hx
          simp [hx,he]
      simp_rw [hin,hout]
      exact series_test (g := g) hm hf he (fun x => (hu x).1) α

end A056.OrientedSuperposition

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GRID
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CubicalRigidity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MeanFlatExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatRandomExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridStabilization
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace UniformSpace Set
open scoped ENNReal
namespace A056.Flat
open GridSweep RandomGrid GridStabilization
variable {N : ℕ} {m : ℤ} {δ : ℝ}

private lemma shifts_meas : MeasurableSet (gridShifts N δ) := by
  simp only [gridShifts, ofPred_forall]
  exact MeasurableSet.iInter fun i => isOpen_Ioo.measurableSet.preimage
    (PiLp.continuous_apply 2 _ i).measurable

private lemma law_mem : ∀ᵐ v ∂gridLaw N δ, v ∈ gridShifts N δ :=
  Measure.ae_smul_measure (ae_restrict_mem shifts_meas) _

private lemma law_restrict : (gridLaw N δ).restrict (gridShifts N δ) = gridLaw N δ :=
  Measure.restrict_eq_self_of_ae_mem law_mem

private lemma enlarged {K : Set (E N)} (hk : IsChainBox K) {r : ℝ} (hr : 0 ≤ r) :
    ∃ J, IsChainBox J ∧ nearby r K ⊆ J := by
  obtain ⟨a,b,h,rfl⟩ := hk
  let l : E N := WithLp.toLp 2 (fun i => a i - r)
  let u : E N := WithLp.toLp 2 (fun i => b i + r)
  refine ⟨_,⟨l,u,fun i => ?_,rfl⟩,?_⟩
  · change a i - r ≤ b i + r
    linarith [h i]
  · rintro y ⟨x,hx,hy⟩ i
    have hi := (PiLp.dist_apply_le y x i).trans hy
    rw [Real.dist_eq, abs_le] at hi
    change a i - r ≤ y i ∧ y i ≤ b i + r
    constructor <;> linarith [(hx i).1,(hx i).2]

-- Any subset of the bounded cubical range is closed by eventual constancy.
private lemma closed_faces (hδ : 0 < δ) {J : Set (E N)} (hj : IsChainBox J)
    (s : Set (PolyhedralChain N m))
    (hs : ∀ P ∈ s, IsCubical δ P ∧ currentSupport P.val ⊆ J) :
    IsClosed (embed '' s) := by
  apply IsSeqClosed.isClosed
  intro f x hf hx
  choose p hp he using hf
  have hlim : Tendsto (fun i => embed (p i)) atTop (𝓝 x) := by simp_rw [he]; exact hx
  suffices ∃ l, ∀ i ≥ l, p i = p l by
    obtain ⟨l,hl⟩ := this
    refine ⟨p l,hp l,tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)⟩
    filter_upwards [eventually_ge_atTop l] with i hi using congrArg embed (hl i hi)
  by_cases h : m < 0 ∨ (N : ℤ) < m
  · have := polyhedral_outside h
    exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat,by omega⟩
  apply CubicalRigidity.stabilization hδ (by omega : k ≤ N) hj p
    (fun i => (hs _ (hp i)).1) (fun i => (hs _ (hp i)).2)
  intro ε hε
  obtain ⟨l,hl⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  refine ⟨l,fun i hi j hj' => ?_⟩
  have ht := hl i hi j hj'
  rw [embed,embed,Completion.dist_eq,dist_eq_norm_sub] at ht
  exact ht

private lemma representative (hδ : 0 < δ) {K : Set (E N)} (hk : IsChainBox K)
    (g : E N → Chain N m) (hg : @Measurable _ _ _ (borel (Chain N m)) g)
    (ha : ∀ᵐ v ∂gridLaw N δ, g v ∈ embed '' {P : PolyhedralChain N m |
      IsCubical δ P ∧ currentSupport P.val ⊆ nearby (2*N*δ) K}) :
    ∃ Q : E N → PolyhedralChain N m,
      (∀ s : Set (PolyhedralChain N m), MeasurableSet (Q ⁻¹' s)) ∧
      (∀ v, IsCubical δ (Q v) ∧ currentSupport (Q v).val ⊆ nearby (2*N*δ) K) ∧
      (g =ᵐ[gridLaw N δ] fun v => embed (Q v)) := by
  classical
  let := borel (Chain N m)
  have : BorelSpace (Chain N m) := ⟨rfl⟩
  obtain ⟨J,hj,hs⟩ := enlarged hk (by positivity : 0 ≤ 2*N*δ)
  let s := {P : PolyhedralChain N m | IsCubical δ P ∧ currentSupport P.val ⊆ nearby (2*N*δ) K}
  have hcl (t : Set (PolyhedralChain N m)) (ht : t ⊆ s) :=
    closed_faces hδ hj t (fun P hp => ⟨(ht hp).1,(ht hp).2.trans hs⟩)
  let f := (embed '' s).indicator id
  have h0 : (0 : PolyhedralChain N m) ∈ s :=
    ⟨(cubicalGroup N δ m).zero_mem, ((PolyhedralOperations.support_any _).2.2 _).mp
      (polyhedralIn _ m).zero_mem⟩
  have hr (v) : f (g v) ∈ embed '' s := by
    by_cases hv : g v ∈ embed '' s
    · simp [f, hv]
    · simpa [f, hv] using (show (0 : Chain N m) ∈ embed '' s from ⟨0,h0,Completion.coe_zero⟩)
  choose Q hQ he using hr
  refine ⟨Q,?_,hQ,?_⟩
  · intro t
    have hm : Measurable (f ∘ g) :=
      (measurable_id.indicator (hcl s Subset.rfl).measurableSet).comp hg
    have eq : Q ⁻¹' t = (f ∘ g) ⁻¹' (embed '' (s ∩ t)) := by
      ext v
      change Q v ∈ t ↔ f (g v) ∈ embed '' (s ∩ t)
      rw [← he]
      exact ⟨fun ht => ⟨_,⟨hQ v,ht⟩,rfl⟩,by
        rintro ⟨p,hp,heq⟩
        exact (show p = Q v from Completion.coe_injective _ heq) ▸ hp.2⟩
    rw [eq]
    exact hm (hcl _ inter_subset_left).measurableSet
  · filter_upwards [ha] with v hv
    exact (he v).trans (indicator_of_mem hv id) |>.symm

private lemma width_eventually : ∀ᶠ η in 𝓝[>] (0 : ℝ), gridWidthOK η := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with η ha hb using ⟨ha,hb⟩

section
variable {X Ω : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma poly_convergence [IsFiniteMeasure μ] {f : ℝ → Ω → X} {g : Ω → X}
    (hf : ∀ η, Measurable (f η))
    (hl : ∀ (u : ℕ → ℝ), Tendsto u atTop (𝓝[>] 0) →
      ∀ᵐ v ∂μ, ∀ᶠ n in atTop, f (u n) v = g v) :
    TendstoInMeasure μ f (𝓝[>] 0) g := by
  intro ε hε
  apply tendsto_of_seq_tendsto
  intro u hu
  exact tendstoInMeasure_of_tendsto_ae (f := fun n => f (u n)) (g := g)
    (fun n => (hf _).aestronglyMeasurable)
    ((hl u hu).mono fun v hv => tendsto_const_nhds.congr' (hv.mono fun _ he => he.symm)) ε hε

-- Split the exceptional set between the polyhedral error and the sum of the two
-- approximation errors. Only the latter term needs Markov’s inequality.
private lemma approximation_limit {c d : ℝ≥0∞} (hc : c < ∞) (hd : d < ∞)
    {F : ℝ → X → Ω → X} {G : X → Ω → X}
    (hm : ∀ η A, Measurable (F η A)) (hg : ∀ A, Measurable (G A))
    (hb : ∀ η A B, (∫⁻ v, edist (F η A v) (F η B v) ∂μ) ≤ c * edist A B)
    (hk : ∀ A B, (∫⁻ v, edist (G A v) (G B v) ∂μ) ≤ d * edist A B)
    (A : X) {p : ℕ → X} (hp : Tendsto p atTop (𝓝 A))
    (hconv : ∀ i, TendstoInMeasure μ (fun η => F η (p i)) (𝓝[>] 0) (G (p i))) :
    TendstoInMeasure μ (fun η => F η A) (𝓝[>] 0) (G A) := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε htop
  have hh := ENNReal.half_pos hε.ne'
  have hfin : ε / 2 ≠ ∞ := ((ENNReal.half_lt_self hε.ne' htop).trans_le le_top).ne
  apply ENNReal.tendsto_nhds_zero.mpr
  intro r hr
  have he : Tendsto (fun i => edist A (p i)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A)).edist hp
  have he' := ENNReal.Tendsto.div_const
    ((ENNReal.Tendsto.const_mul he (Or.inr hc.ne)).add
      (ENNReal.Tendsto.const_mul he (Or.inr hd.ne))) (Or.inr hh.ne')
  simp only [mul_zero,add_zero,ENNReal.zero_div] at he'
  obtain ⟨i,hi⟩ := (ENNReal.tendsto_nhds_zero.mp he' _ (ENNReal.half_pos hr.ne')).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hconv i _ hh) _ (ENNReal.half_pos hr.ne')]
    with η hη
  let a := fun v => edist (F η A v) (F η (p i) v)
  let b := fun v => edist (G A v) (G (p i) v)
  have ma : Measurable a := (hm _ _).edist (hm _ _)
  have mb : Measurable b := (hg _).edist (hg _)
  have err : μ {v | ε/2 ≤ a v + b v} ≤ r/2 := by
    refine (meas_ge_le_lintegral_div (ma.add mb).aemeasurable hh.ne' hfin).trans ?_
    simp only [Pi.add_apply, lintegral_add_left ma]
    exact (ENNReal.div_le_div_right (add_le_add (hb η A (p i)) (hk A (p i))) _).trans hi
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add err hη).trans_eq (ENNReal.add_halves r)))
  intro v hv
  by_contra hn
  have h1 : a v + b v < ε/2 := lt_of_not_ge (fun h => hn (Or.inl h))
  have h2 : edist (F η (p i) v) (G (p i) v) < ε/2 := lt_of_not_ge (fun h => hn (Or.inr h))
  have ht := edist_triangle4 (F η A v) (F η (p i) v) (G (p i) v) (G A v)
  rw [edist_comm (G (p i) v),add_right_comm] at ht
  exact (not_lt_of_ge hv) (ht.trans_lt ((ENNReal.add_lt_add h1 h2).trans_eq (ENNReal.add_halves ε)))

private lemma fatou_error {f : ℝ → Ω → X} {g : Ω → X} (A : X) (b : ℝ≥0∞)
    (hf : ∀ η, Measurable (f η))
    (hb : ∀ η, (∫⁻ v, edist (f η v) A ∂μ) ≤ b)
    (ht : TendstoInMeasure μ f (𝓝[>] 0) g) :
    (∫⁻ v, edist A (g v) ∂μ) ≤ b := by
  obtain ⟨u,_,hu⟩ := ht.exists_seq_tendsto_ae'
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop)
    (fun i => (hf (u i)).edist (measurable_const (a := A)))).trans ?_)
  · filter_upwards [hu] with v hv
    rw [edist_comm]
    exact ((hv.edist tendsto_const_nhds).liminf_eq).ge
  · exact (liminf_le_liminf (Eventually.of_forall fun i => hb (u i))).trans_eq
      tendsto_const_nhds.liminf_eq
end

private lemma transfer_ae {p : E N → Prop}
    (h : ∀ᵐ v ∂(gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N), p v.val) :
    ∀ᵐ v ∂gridLaw N δ, p v := by
  rw [← law_restrict, ae_restrict_iff_subtype shifts_meas]
  exact h

private lemma transfer_integral (f : E N → ℝ≥0∞) :
    (∫⁻ v, f v ∂gridLaw N δ) =
    ∫⁻ v, f v.val ∂(gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N) := by
  rw [lintegral_subtype_comap shifts_meas,law_restrict]

private lemma flat_edist (A B : Chain N m) : edist A B = norm (A-B) := by
  rw [edist_dist,dist_eq_norm_sub]; rfl

set_option maxHeartbeats 1200000 in
private lemma stable_extension (hδ : 0 < δ) (sep : SeparableSpace (Chain N m))
    {d : ℝ≥0∞} (hd : d < ∞)
    (P : PolyhedralChain N m → ↥(gridShifts N δ) → PolyhedralChain N m)
    (hp : ∀ A, (∀ s : Set (PolyhedralChain N m), MeasurableSet (P A ⁻¹' s)) ∧
      (∀ v, IsCubical δ (P A v) ∧ currentSupport (P A v).val ⊆
        nearby (2*N*δ) (currentSupport A.val)) ∧
      (∀ᵐ v ∂(gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N),
        Stable δ v.val A (P A v)) ∧
      (∫⁻ v, polyhedralMass (P A v) ∂(gridLaw N δ).comap Subtype.val) ≤ d * polyhedralMass A ∧
      (∫⁻ v, polyhedralFlat (P A v) ∂(gridLaw N δ).comap Subtype.val) ≤ d * polyhedralFlat A)
    (hadd : ∀ A B (v : ↥(gridShifts N δ)), Stable δ v.val A (P A v) → Stable δ v.val B (P B v) →
      Stable δ v.val (A+B) (P (A+B) v) → P (A+B) v = P A v + P B v) :
    ∃ G : Chain N m → E N → Chain N m,
      (∀ A, @Measurable _ _ _ (borel (Chain N m)) (G A)) ∧
      (∀ A B, ∀ᵐ v ∂gridLaw N δ, G (A+B) v = G A v + G B v) ∧
      (∀ A B, (∫⁻ v, edist (G A v) (G B v) ∂gridLaw N δ) ≤ (d+1) * edist A B) ∧
      (∀ A, (∫⁻ v, mass (G A v) ∂gridLaw N δ) ≤ (d+1) * mass A) ∧
      (∀ T, ∀ᵐ v ∂gridLaw N δ, ∃ B, Stable δ v T B ∧ G (embed T) v = embed B) ∧
      ∀ K, IsChainBox K → ∀ A ∈ inSet K m,
        ∃ Q : E N → PolyhedralChain N m,
          (∀ s : Set (PolyhedralChain N m), MeasurableSet (Q ⁻¹' s)) ∧
          (∀ v, IsCubical δ (Q v) ∧ currentSupport (Q v).val ⊆ nearby (2*N*δ) K) ∧
          (G A =ᵐ[gridLaw N δ] fun v => embed (Q v)) := by
  let := borel (Chain N m)
  have hm (T) : Measurable (fun v => embed (P T v)) := fun s _ => (hp T).1 (embed ⁻¹' s)
  choose R hr he using fun T =>
    (MeasurableEmbedding.subtype_coe shifts_meas).exists_measurable_extend (hm T)
      (fun _ => ⟨0⟩)
  have eq (T) (v : ↥(gridShifts N δ)) : R T v.val = embed (P T v) := congrFun (he T) v
  have ha (A B) : ∀ᵐ v ∂gridLaw N δ, R (A+B) v = R A v + R B v := by
    apply transfer_ae
    filter_upwards [(hp A).2.2.1,(hp B).2.2.1,(hp (A+B)).2.2.1] with v h1 h2 h3
    rw [eq,eq,eq,hadd A B v h1 h2 h3]
    exact Completion.coe_add _ _
  have hnorm (T) : (∫⁻ v, norm (R T v) ∂gridLaw N δ) ≤ (d+1) * polyhedralFlat T := by
    rw [transfer_integral]
    simp_rw [eq,norm_embed]
    exact (hp T).2.2.2.2.trans (mul_le_mul_of_nonneg_right le_self_add bot_le)
  have hmass (T) : (∫⁻ v, mass (R T v) ∂gridLaw N δ) ≤ (d+1) * polyhedralMass T := by
    rw [transfer_integral]
    simp_rw [eq,mass_embed]
    exact (hp T).2.2.2.1.trans (mul_le_mul_of_nonneg_right le_self_add bot_le)
  have hfin : d + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨hd,ENNReal.one_lt_top⟩
  obtain ⟨_,ext⟩ := meanFlatExtension
  obtain ⟨G,hg,hpG,hga,hgb,_,hgm,hgc⟩ := ext hδ sep R (d+1) hfin hr ha hnorm
  refine ⟨G,hg,hga,hgb,hgm _ (by positivity) hfin hmass,?_,?_⟩
  · intro T
    filter_upwards [hpG T, transfer_ae (p := fun v => ∃ B, Stable δ v T B ∧ R T v = embed B)
      ((hp T).2.2.1.mono fun v hv => ⟨_,hv,eq T v⟩)] with v h1 h2
    rw [h1]
    exact h2
  · intro K hk A hA
    apply representative hδ hk _ (hg A)
    obtain ⟨J,hj,hj'⟩ := enlarged hk (by positivity : 0 ≤ 2*N*δ)
    refine hgc K _ (closed_faces hδ hj _ (fun T ht => ⟨ht.1,ht.2.trans hj'⟩)) ?_ A hA
    intro T hT
    have ht := ((PolyhedralOperations.support_any T).2.2 K).mp hT
    apply transfer_ae
    apply Eventually.of_forall
    intro v
    refine ⟨P T v,⟨((hp T).2.1 v).1,?_⟩,(eq T v).symm⟩
    intro y hy
    obtain ⟨x,hx,hdx⟩ := ((hp T).2.1 v).2 hy
    exact ⟨x,ht hx,hdx⟩

set_option maxHeartbeats 2000000 in
theorem grid_conditional (random : RandomGrid.Spec.extension)
    (stable : GridStabilization.Spec.stabilization) : Spec.grid := by
  classical
  obtain ⟨_,_,random⟩ := random
  refine ⟨metricLaws,boundaryClosed,?_⟩
  intro N
  obtain ⟨c,hc,hcf,hc'⟩ := random N
  obtain ⟨d,hd,hd'⟩ := stable N
  have hdf : d + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨hd,ENNReal.one_lt_top⟩
  refine ⟨c,d+1,hc,hcf,by positivity,hdf,?_⟩
  intro δ hδ μ
  have hμ : IsProbabilityMeasure μ := gridLaw_probability N hδ
  -- Extend the parameter family outside the allowed interval for use in filter limits.
  let w (η : ℝ) := if gridWidthOK η then η else 1/8
  have hw (η) : gridWidthOK (w η) := by
    unfold w
    split
    · assumption
    · norm_num [gridWidthOK]
  choose P S F H hs ht hf using fun η => hc' hδ (hw η)
  have sep (m) := (hf 0 m).1
  choose U hu ha using hd' hδ
  choose G hg hga hgb hgm hgs hgq using fun m =>
    stable_extension hδ (sep m) hd (U m) (hu m) (ha m)
  refine ⟨hμ,F,H,G,?_,?_⟩
  · intro η hη
    have e : w η = η := ite_eq_left hη
    exact ⟨P η,S η,by simpa only [e] using hs η,by simpa only [e] using ht η,
      by simpa only [e] using hf η⟩
  intro m
  let := borel (Chain N m)
  have : BorelSpace (Chain N m) := ⟨rfl⟩
  have := sep m
  have := UniformSpace.secondCountable_of_separable (Chain N m)
  have hm (η A) : Measurable (F η m A) := (hf η m).2.1.1 A
  have hcvg (T : PolyhedralChain N m) :
      TendstoInMeasure μ (fun η => F η m (embed T)) (𝓝[>] 0) (G m (embed T)) := by
    apply poly_convergence (fun η => hm η _)
    intro u hu
    filter_upwards [hgs m T, law_mem (N := N) (δ := δ),
      ae_all_iff.mpr (fun n => (hf (u n) m).2.1.2.1 T)] with v hv hv' hv''
    obtain ⟨B,⟨ε,hε,hst⟩,he⟩ := hv
    filter_upwards [hu.eventually width_eventually,
      (tendsto_nhds_of_tendsto_nhdsWithin hu).eventually (gt_mem_nhds hε)] with i hi hi'
    have heq : w (u i) = u i := ite_eq_left hi
    have hpush := ((hs (u i) v hv').2.1 N le_rfl m T).1
    rw [heq] at hpush
    exact (hv'' i).trans ((congrArg embed (Subtype.ext
      (NormalPush.unique hpush (hst _ hi hi')))).trans he.symm)
  have conv (A : Chain N m) :
      TendstoInMeasure μ (fun η => F η m A) (𝓝[>] 0) (G m A) := by
    obtain ⟨q,hq,htq⟩ := mem_closure_iff_seq_limit.mp
      (show A ∈ closure (range (embed (N := N) (m := m))) from Completion.denseRange_coe A)
    choose p he using hq
    have hp : Tendsto (fun i => embed (p i)) atTop (𝓝 A) := by simp_rw [he]; exact htq
    exact approximation_limit hcf hdf hm (hg m)
      (fun η => (hf η m).2.1.2.2.2.1) (hgb m) A
      (p := fun i => embed (p i)) hp (fun i => hcvg _)
  have err (A : Chain N m) :
      (∫⁻ v, norm (A - G m A v) ∂μ) ≤ c * ENNReal.ofReal δ * normalMass A := by
    simp_rw [← flat_edist]
    apply fatou_error A _ (fun η => hm η _) _ (conv A)
    intro η
    simp_rw [flat_edist]
    exact ((hf η m).2.2.2 A).2.2
  refine ⟨hg m,hga m,hgb m,hgm m,conv,err,?_⟩
  intro K hk A hA
  obtain ⟨Q,hQ,hQ',he⟩ := hgq m K hk A hA
  refine ⟨Q,hQ,hQ',he,le_trans (lintegral_mono_ae ?_) (hgm m A),
    le_trans (lintegral_mono_ae ?_) (err A)⟩
  · filter_upwards [he] with v hv
    exact (mass_embed _).symm.le.trans (congrArg mass hv.symm).le
  · filter_upwards [he] with v hv
    exact le_of_eq (congrArg (fun B => norm (A-B)) hv.symm)

end A056.Flat

theorem _root_.«A056».«Flat».«grid» : _root_.«A056».«Flat».«Spec».«grid» :=
  @_root_.«A056».«Flat».«grid_conditional» (@_root_.«A056».«Flat».«RandomGrid».«extension») (@_root_.«A056».«GridStabilization».«stabilization»)

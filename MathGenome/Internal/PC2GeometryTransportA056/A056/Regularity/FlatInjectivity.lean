import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatInjectivity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSweep

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GRID
noncomputable section
open TopologicalSpace MeasureTheory Filter Topology UniformSpace
open scoped ENNReal NNReal
namespace A056.Flat
open GridSweep
attribute [local instance] group uniform topology compatible
variable {N : ℕ} {m : ℤ} {δ : ℝ}

private lemma flatEdist (A B : Chain N m) : edist A B = norm (A-B) := by
  rw [edist_dist, dist_eq_norm_sub]
  rfl

private lemma estimate [SeparableSpace (Chain N m)] [IsProbabilityMeasure (gridLaw N δ)]
    {c d C : ℝ≥0∞} (hc : c ≤ C) (hd : d ≤ C)
    (G : Chain N m → E N → Chain N m)
    (hg : ∀ A, @Measurable _ _ _ (borel (Chain N m)) (G A))
    (hl : ∀ A B, (∫⁻ v, edist (G A v) (G B v) ∂gridLaw N δ) ≤ d * edist A B)
    (hb : ∀ A, (∫⁻ v, norm (A - G A v) ∂gridLaw N δ) ≤ c * ENNReal.ofReal δ * normalMass A)
    (A B : Chain N m) :
    (∫⁻ v, norm (A - G A v) ∂gridLaw N δ) ≤
      (1+C) * norm (A-B) + C * ENNReal.ofReal δ * normalMass B := by
  let : MeasurableSpace (Chain N m) := borel _
  let : BorelSpace (Chain N m) := ⟨rfl⟩
  have hm : Measurable (fun v => edist (G B v) (G A v)) := (hg B).edist (hg A)
  simp only [← flatEdist] at hb ⊢
  refine le_trans (lintegral_mono (g := fun v =>
    edist A B + edist (G B v) (G A v) + edist B (G B v)) ?_) ?_
  · intro v
    change edist A (G A v) ≤ edist A B + edist (G B v) (G A v) + edist B (G B v)
    rw [add_right_comm, add_assoc]
    exact (edist_triangle _ B _).trans (add_le_add le_rfl (edist_triangle _ (G B v) _))
  rw [lintegral_add_left (f := fun v => edist A B + edist (G B v) (G A v))
      (measurable_const.add hm), lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, add_mul, one_mul]
  have h := hl B A
  rw [edist_comm B A] at h
  exact add_le_add (add_le_add le_rfl (h.trans (by gcongr)))
    ((hb B).trans (by gcongr))

-- Choose the polyhedron first. Only its normal mass needs to be finite.
private lemma meanLimit {C : ℝ≥0∞} (hc : C < ∞) (A : Chain N m) (u : ℝ → ℝ≥0∞)
    (h : ∀ δ, 0 < δ → ∀ D : PolyhedralChain N m,
      u δ ≤ (1+C) * norm (A - embed D) + C * ENNReal.ofReal δ * normalMass (embed D)) :
    Tendsto u (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro ε he
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe A)
  have ht' := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := A)).edist ht)
    (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hc.ne⟩))
  rw [edist_self, mul_zero] at ht'
  obtain ⟨i,hi⟩ := (ht'.eventually (gt_mem_nhds he)).exists
  obtain ⟨D,hd⟩ := hx i
  change (1+C) * edist A (x i) < ε at hi
  rw [← hd, flatEdist] at hi
  have fin : normalMass (embed D) ≠ ∞ := by
    rw [normalMass, boundary_embed, mass_embed, mass_embed]
    exact ENNReal.add_ne_top.mpr ⟨(IntegerFlatMetric.mass_finite _).ne,
      (IntegerFlatMetric.mass_finite _).ne⟩
  have hδ : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := (1+C) * norm (A - embed D))).add
    (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hδ (Or.inr hc.ne)) (Or.inr fin))
  rw [mul_zero, zero_mul, add_zero] at hlim
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hi)] with δ hd' hε
  exact (h δ hd' D).trans_lt hε

private lemma shifts_ae : ∀ᵐ v ∂gridLaw N δ, v ∈ gridShifts N δ := by
  apply Measure.ae_smul_measure
  apply ae_restrict_mem
  have e : gridShifts N δ = ⋂ i : Fin N, {v : E N | v i ∈ Set.Ioo 0 δ} := by
    ext v
    simp [gridShifts]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    (isOpen_Ioo.preimage (show Continuous (fun v : E N => v i) by fun_prop)).measurableSet

private lemma extendLarger {L R : ℝ≥0} {f : E N → E N} {P F}
    (h : ExtendsPush f L P F) (hl : L ≤ R) : ExtendsPush f R P F := by
  intro k
  have he : flatFactor L k ≤ flatFactor R k := by unfold flatFactor; gcongr
  refine ⟨(h k).1.weaken he,(h k).2.1,fun A => ?_⟩
  obtain ⟨a,b,c⟩ := (h k).2.2 A
  exact ⟨a,b.trans (by gcongr),c.trans (by gcongr)⟩

private lemma boxMono {K J : Set (E N)} (h : K ⊆ J) : inSet K m ≤ inSet J m := by
  apply AddSubgroup.topologicalClosure_mono
  apply AddSubgroup.closure_mono
  rintro _ ⟨D,hD,rfl⟩
  refine ⟨D,AddSubgroup.closure_mono (show polyhedralGenerators K m ⊆
    polyhedralGenerators J m from ?_) hD,rfl⟩
  cases m with
  | negSucc => exact Set.Subset.rfl
  | ofNat k =>
    cases k with
    | zero =>
      rintro T ⟨x,hx,he⟩
      exact ⟨x,h hx,he⟩
    | succ =>
      rintro T ⟨f,P,hp,hs,he⟩
      exact ⟨f,P,hp,hs.trans h,he⟩

private lemma largerBox {K J : Set (E N)} (hk : IsChainBox K) (hj : IsChainBox J) :
    ∃ U, IsChainBox U ∧ K ⊆ U ∧ J ⊆ U := by
  obtain ⟨a,b,hab,rfl⟩ := hk
  obtain ⟨c,d,_,rfl⟩ := hj
  let l : E N := WithLp.toLp 2 fun i => min (a i) (c i)
  let u : E N := WithLp.toLp 2 fun i => max (b i) (d i)
  refine ⟨_,⟨l,u,fun i => (min_le_left _ _).trans ((hab i).trans (le_max_left _ _)),rfl⟩,
    fun x hx i => ?_,fun x hx i => ?_⟩
  · exact ⟨(min_le_left _ _).trans (hx i).1,(hx i).2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hx i).1,(hx i).2.trans (le_max_right _ _)⟩

private lemma stableZero (hd : 0 < δ) (T : Chain N m →+ AmbientCurrent N m)
    (he : ∀ D : PolyhedralChain N m, T (embed D) = D.val)
    (hc : ∀ α : AmbientTest N m, Continuous (fun A => T A α))
    {K : Set (E N)} (hk : IsChainBox K) {A : Chain N m} (ha : A ∈ inSet K m)
    (hz : T A = 0) {G : E N → Chain N m} {F : ℝ → E N → Chain N m}
    (ht : TendstoInMeasure (gridLaw N δ) F (𝓝[>] (0 : ℝ)) G)
    (hf : ∀ η, gridWidthOK η → ∀ᵐ v ∂gridLaw N δ,
      ∃ L P R, ExtendsPush (gridCompression δ η v) L P R ∧ F η v = R m A)
    (hg : ∀ᵐ v ∂gridLaw N δ, ∃ Q, IsCubical δ Q ∧ G v = embed Q) :
    ∀ᵐ v ∂gridLaw N δ, G v = 0 := by
  obtain ⟨_,_,hp⟩ := pushEvaluation
  have hzero (η : ℝ) (hw : gridWidthOK η) :
      ∀ᵐ v ∂gridLaw N δ, T (F η v) = 0 := by
    filter_upwards [hf η hw] with v hv
    obtain ⟨L,P,R,hr,eq⟩ := hv
    have lip := compress_lipschitz hd hw v (fun i => i.val < N)
    have pa := compress_piecewise hd hw v (fun i => i.val < N)
    rw [eq]
    exact (hp hk (lip.weaken (le_max_right L _)) pa
      (extendLarger hr (le_max_left _ _)) T he hc A ha).2.2 hz
  obtain ⟨s,hs,hlim⟩ := ht.exists_seq_tendsto_ae'
  have hw : ∀ᶠ i in atTop, gridWidthOK (s i) :=
    (hs.eventually self_mem_nhdsWithin).and
      (hs.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))))
  -- Intersect over the sequence before choosing a test form.
  have hall : ∀ᵐ v ∂gridLaw N δ, ∀ i, gridWidthOK (s i) → T (F (s i) v) = 0 := by
    rw [ae_all_iff]
    intro i
    by_cases hi : gridWidthOK (s i)
    · exact (hzero _ hi).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [hall,hlim,hg] with v hv hlimv hgv
  have hG : T (G v) = 0 := by
    apply ContinuousLinearMap.ext
    intro α
    refine tendsto_nhds_unique (((hc α).tendsto _).comp hlimv) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with i hi
    exact congrArg (fun U : AmbientCurrent N m => U α) (hv i hi).symm
  -- Polyhedral chains are a subgroup of currents, so equality of all
  -- evaluations already determines the cubical representative.
  obtain ⟨Q,_,hQ⟩ := hgv
  rw [hQ,he] at hG
  rw [hQ,show Q = 0 from Subtype.ext hG]
  exact Completion.coe_zero

set_option maxHeartbeats 800000 in
theorem injectivity_conditional : Spec.grid → Spec.injectivity := by
  classical
  rintro ⟨_,_,hgrid⟩
  refine ⟨metricLaws,boundaryClosed,?_⟩
  intro N
  obtain ⟨c,d,hc,hcf,_,hdf,h⟩ := hgrid N
  let C := max c d
  have hC : C < ∞ := max_lt hcf hdf
  refine ⟨C,hc.trans_le (le_max_left _ _),hC,?_⟩
  intro m
  choose! F H G hFG using fun δ (hd : 0 < δ) => (h hd).2
  let g := fun δ => G δ m
  have data (δ : ℝ) (hd : 0 < δ) (A : Chain N m) :
      @Measurable _ _ _ (borel (Chain N m)) (g δ A) ∧
      (∃ R : ℝ → E N → Chain N m,
        TendstoInMeasure (gridLaw N δ) R (𝓝[>] (0 : ℝ)) (g δ A) ∧
        ∀ η, gridWidthOK η → ∀ᵐ v ∂gridLaw N δ,
          ∃ L P T, ExtendsPush (gridCompression δ η v) L P T ∧ R η v = T m A) ∧
      (∀ D : PolyhedralChain N m,
        (∫⁻ v, norm (A - g δ A v) ∂gridLaw N δ) ≤
          (1+C) * norm (A - embed D) + C * ENNReal.ofReal δ * normalMass (embed D)) ∧
      ∀ K, IsChainBox K → A ∈ inSet K m →
        ∀ᵐ v ∂gridLaw N δ, ∃ Q, IsCubical δ Q ∧ g δ A v = embed Q := by
    have hprob : IsProbabilityMeasure (gridLaw N δ) := (h hd).1
    obtain ⟨hf,hg⟩ := hFG δ hd
    obtain ⟨hm,_,hl,_,ht,hb,hq⟩ := hg m
    refine ⟨hm A,⟨fun η => F δ η m A,ht A,?_⟩,?_,?_⟩
    · intro η hw
      obtain ⟨P,S,_,hp,hf'⟩ := hf η hw
      filter_upwards [shifts_ae,((hf' m).2.2.2 A).1] with v hv he
      obtain ⟨L,T,hr⟩ := hp v hv
      exact ⟨L,P v N,T,hr,he L T hr⟩
    · obtain ⟨_,_,_,_,hs⟩ := hf (1/8) (by constructor <;> norm_num)
      have hsep := (hs m).1
      exact fun D => estimate (le_max_left c d) (le_max_right c d) (g δ) hm hl hb A (embed D)
    · intro K hk ha
      obtain ⟨Q,_,hQ,he,_⟩ := hq K hk A ha
      filter_upwards [he] with v hv using ⟨Q v,(hQ v).1,hv⟩
  have lim (A : Chain N m) := meanLimit hC A
    (fun δ => ∫⁻ v, norm (A - g δ A v) ∂gridLaw N δ) (fun δ hd => (data δ hd A).2.2.1)
  refine ⟨g,lim,data,?_⟩
  intro T he hc'
  have zero (δ : ℝ) (hd : 0 < δ) (K : Set (E N)) (hk : IsChainBox K)
      (A : Chain N m) (ha : A ∈ inSet K m) (hz : T A = 0) :
      ∀ᵐ v ∂gridLaw N δ, g δ A v = 0 := by
    obtain ⟨_,⟨R,ht,hr⟩,_,hq⟩ := data δ hd A
    exact stableZero hd T he hc' hk ha hz ht hr (hq K hk ha)
  refine ⟨zero,?_⟩
  intro K J hk hj A ha B hb heq
  obtain ⟨U,hu,hk',hj'⟩ := largerBox hk hj
  have hab := (inSet U m).sub_mem (boxMono hk' ha) (boxMono hj' hb)
  have hz : T (A-B) = 0 := by rw [map_sub,heq,sub_self]
  have eq : norm (A-B) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds ((lim (A-B)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have hprob : IsProbabilityMeasure (gridLaw N δ) := (h hd).1
    change (∫⁻ v, norm (A-B - g δ (A-B) v) ∂gridLaw N δ) = norm (A-B)
    refine (lintegral_congr_ae (g := fun _ => norm (A-B)) ?_).trans ?_
    · filter_upwards [zero δ hd U hu _ hab hz] with v hv
      rw [hv,sub_zero]
    · rw [lintegral_const,measure_univ,mul_one]
  exact edist_eq_zero.mp ((flatEdist A B).trans eq)

end A056.Flat

theorem _root_.«A056».«Flat».«injectivity» : _root_.«A056».«Flat».«Spec».«injectivity» :=
  @_root_.«A056».«Flat».«injectivity_conditional» (@_root_.«A056».«Flat».«grid»)

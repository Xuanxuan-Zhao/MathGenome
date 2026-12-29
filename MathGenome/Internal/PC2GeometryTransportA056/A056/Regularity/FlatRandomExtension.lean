import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRandomExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridExpectations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MeanFlatExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.OrderedPrism
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace UniformSpace
open scoped ENNReal
namespace A056.Flat.RandomGrid
open GridSweep
attribute [local instance] group uniform topology compatible
variable [Fact IntegerFlatMetric.Spec.laws]
variable {N : ℕ} {m k : ℤ} {δ η : ℝ}

theorem extendDegree (mean : Flat.Spec.meanFlatExtension) (properties : Flat.Spec.properties) (hd : 0 < δ) (hs : SeparableSpace (Chain N k))
    (R : E N → PolyhedralChain N m →+ PolyhedralChain N k)
    {L C : ℝ≥0∞} (hL : L < ∞) (hC : 0 < C) (hC' : C < ∞)
    (hm : ∀ T, @Measurable _ _ _ (borel (Chain N k)) (fun v => embed (R v T)))
    (hf : ∀ T, (∫⁻ v, polyhedralFlat (R v T) ∂gridLaw N δ) ≤ L * polyhedralFlat T)
    (hb : ∀ T, (∫⁻ v, polyhedralMass (R v T) ∂gridLaw N δ) ≤ C * polyhedralMass T)
    (hbox : ∀ K, IsChainBox K → ∀ J, IsChainBox J → nearby (2*N*δ) K ⊆ J →
      ∀ T : PolyhedralChain N m, T.val ∈ polyhedralIn K m →
      ∀ᵐ v ∂gridLaw N δ, (R v T).val ∈ polyhedralIn J k) :
    ∃ F, Extension δ L C R F := by
  obtain ⟨_, _, hr⟩ := properties.1
  obtain ⟨_, _, hl⟩ := properties.2.2
  obtain ⟨_, hu⟩ := hl N
  have norm_embed := fun T => ((hr N k).1 T).1
  have mass_embed := fun T => ((hu k).1 T).2
  obtain ⟨_, h⟩ := mean
  obtain ⟨F, hmF, he, ha, hdF, ht, hmass, hK⟩ :=
    h (N := N) (m := m) hd hs (fun T v => embed (R v T)) L hL hm
      (fun T U => Eventually.of_forall fun v => by rw [map_add]; exact Completion.coe_add _ _)
      (fun T => by simpa only [norm_embed] using hf T)
  refine ⟨F, hmF, he, ha, hdF, hmass C hC hC' ?_, fun A T hT => (ht A T hT).2.1, ?_⟩
  · intro T
    simpa only [mass_embed] using hb T
  intro K hk J hj hsub
  apply hK K (inSet J k) (AddSubgroup.isClosed_topologicalClosure _)
  intro T hT
  filter_upwards [hbox K hk J hj hsub T hT] with v hv
  exact subset_closure (AddSubgroup.subset_closure ⟨R v T, hv, rfl⟩)

private theorem rapidApprox (A : Chain N m) :
    ∃ T : ℕ → PolyhedralChain N m, Tendsto (fun i => embed (T i)) atTop (𝓝 A) ∧
      (∑' i, edist (embed (T i)) (embed (T (i+1)))) < ∞ := by
  have h : A ∈ closure (embed '' (Set.univ : Set (PolyhedralChain N m))) := by
    rw [Set.image_univ]
    exact Completion.denseRange_coe A
  obtain ⟨ε, he, hs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  have a (i : ℕ) : ∃ T : PolyhedralChain N m, edist (embed T) A ≤ ε i := by
    obtain ⟨_, ⟨T, _, rfl⟩, ht⟩ := EMetric.mem_closure_iff.mp h _ (ENNReal.coe_pos.mpr (he i))
    exact ⟨T, (edist_comm ..).le.trans ht.le⟩
  choose T ht using a
  refine ⟨T, EMetric.tendsto_nhds.mpr ?_, ?_⟩
  · intro r hr
    filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne).eventually
      (gt_mem_nhds hr)] with i hi using (ht i).trans_lt hi
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun i => ε i + ε (i+1)) ?_) ?_
    · intro i
      exact (edist_triangle _ A _).trans (add_le_add (ht i) (by rw [edist_comm]; exact ht _))
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hs,
      (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun i => ε i)).trans_lt hs⟩

variable [Fact PolyhedralOperations.Spec.boundary]
theorem agreePush {P : E N → Pushes N} {F : Chain N m → E N → Chain N m}
    {L C : ℝ≥0∞} (h : Extension δ L C (fun v => P v N m) F) (A : Chain N m) :
    ∀ᵐ v ∂gridLaw N δ, ∀ l G, ExtendsPush (gridCompression δ η v) l (P v N) G →
      F A v = G m A := by
  obtain ⟨T, ht, hs⟩ := rapidApprox A
  filter_upwards [h.2.2.2.2.2.1 A T ht hs] with v hv
  intro l G hG
  have ht' := ((hG m).1.continuous.tendsto A).comp ht
  simp only [Function.comp_def, fun T => ((hG m).2.1 T).2] at ht'
  exact tendsto_nhds_unique hv ht'

omit [Fact PolyhedralOperations.Spec.boundary] in
private lemma castNorm (e : k = m) (x : Chain N k) :
    norm (e ▸ x : Chain N m) = norm x := by subst m; rfl

variable {F : Family N (fun i => i)} {H : Family N (· + 1)}

theorem errorBound (properties : Flat.Spec.properties) (A : Chain N m)
    (hi : ∀ᵐ v ∂gridLaw N δ, Identity F H A v)
    {C : ℝ≥0∞}
    (hm : @Measurable _ _ _ (borel (Chain N (m+1))) (H m A))
    (hb : ∀ j (B : Chain N j), (∫⁻ v, mass (H j B v) ∂gridLaw N δ) ≤ C * mass B) :
    (∫⁻ v, norm (F m A v - A) ∂gridLaw N δ) ≤ C * normalMass A := by
  obtain ⟨_, _, hr⟩ := properties.2.2
  obtain ⟨_, hu⟩ := hr N
  obtain ⟨_, _, ht⟩ := properties.2.1
  obtain ⟨_, hw⟩ := ht N
  have hn {j} (B : Chain N j) := ((hu j).2.2.2 B).2.2.1
  let _ := borel (Chain N (m+1))
  have : BorelSpace (Chain N (m+1)) := ⟨rfl⟩
  have hmeas : Measurable (fun v => mass (H m A v)) :=
    (hu (m+1)).2.2.1.measurable.comp hm
  refine le_trans (b := ∫⁻ v, mass (H m A v) + mass (H (m-1) (boundary A) v)
    ∂gridLaw N δ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hi] with v hv
    unfold Identity at hv
    rw [hv]
    have tri (X Y : Chain N m) : norm (X+Y) ≤ norm X + norm Y := by
      unfold norm
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    refine (tri _ _).trans ?_
    rw [castNorm, castNorm]
    exact add_le_add (((hw (m+1)).1 _).2.1.trans (hn _)) (hn _)
  · rw [lintegral_add_left hmeas, normalMass, mul_add]
    exact add_le_add (hb _ _) (hb _ _)

omit [Fact PolyhedralOperations.Spec.boundary] in
private lemma castLimit (e : k = m) {x : Chain N k} {p : ℕ → Chain N k}
    (h : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun i => (e ▸ p i : Chain N m)) atTop (𝓝 (e ▸ x : Chain N m)) := by
  subst m
  exact h

omit [Fact PolyhedralOperations.Spec.boundary] in
private lemma embedCast (e : k = m) (T : PolyhedralChain N k) :
    (e ▸ embed T : Chain N m) = embed (e ▸ T : PolyhedralChain N m) := by subst m; rfl

omit [Fact IntegerFlatMetric.Spec.laws] [Fact PolyhedralOperations.Spec.boundary] in
private lemma valCast (e : k = m) (T : PolyhedralChain N k) :
    (e ▸ T : PolyhedralChain N m).val = (e ▸ T.val : AmbientCurrent N m) := by subst m; rfl

theorem transferIdentity (hr : Flat.Spec.realization)
    {P : E N → Pushes N} {S : E N → Fin N → Step N}
    (hs : ∀ᵐ v ∂gridLaw N δ, IsSweep δ η v (P v) (S v))
    {L C D : ℝ≥0∞}
    (hf : Extension δ C C (fun v => P v N m) (F m))
    (hh : ∀ j, Extension δ L D (fun v => total (P v) (S v) j) (H j))
    (A : Chain N m) : ∀ᵐ v ∂gridLaw N δ, Identity F H A v := by
  obtain ⟨_, _, r⟩ := hr
  have he {j} (T : PolyhedralChain N j) := ((r N j).1 T).2
  have hl := (r N m).2.1
  obtain ⟨T, ht, hsum⟩ := rapidApprox A
  let B (i : ℕ) := polyBoundary N m (T i)
  have hbt : Tendsto (fun i => embed (B i)) atTop (𝓝 (boundary A)) := by
    simpa only [Function.comp_def, he, B] using (hl.continuous.tendsto A).comp ht
  have hbs : (∑' i, edist (embed (B i)) (embed (B (i+1)))) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum
    intro i
    simpa only [he, B, ENNReal.coe_one, one_mul] using
      hl.edist_le_mul (embed (T i)) (embed (T (i+1)))
  filter_upwards [hs, hf.2.2.2.2.2.1 A T ht hsum,
    (hh m).2.2.2.2.2.1 A T ht hsum,
    (hh (m-1)).2.2.2.2.2.1 (boundary A) B hbt hbs] with v hv hp hu hw
  have hd := ((r N (m+1)).2.1.continuous.tendsto (H m A v)).comp hu
  have hright := (castLimit (add_sub_cancel_right m 1) hd).add
    (castLimit (sub_add_cancel m 1) hw)
  unfold Identity
  apply tendsto_nhds_unique (hp.sub ht)
  refine hright.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [he, embedCast, embedCast]
  have eq : P v N m (T i) - T i =
      (add_sub_cancel_right m 1 ▸ polyBoundary N (m+1)
        (total (P v) (S v) m (T i)) : PolyhedralChain N m) +
      (sub_add_cancel m 1 ▸ total (P v) (S v) (m-1) (B i) : PolyhedralChain N m) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, valCast, valCast]
    exact (hv.2.2 m (T i)).2.2 (B i) rfl
  exact (Completion.coe_add _ _).symm.trans
    ((congrArg embed eq.symm).trans (Completion.coe_sub _ _))

section Shift
omit [Fact IntegerFlatMetric.Spec.laws] [Fact PolyhedralOperations.Spec.boundary]

lemma measurableShifts : MeasurableSet (gridShifts N δ) := by
  unfold gridShifts
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous).measurableSet

lemma aeShift : ∀ᵐ v ∂gridLaw N δ, v ∈ gridShifts N δ :=
  Measure.ae_smul_measure (ae_restrict_mem measurableShifts) _

lemma shiftIntegral (f : E N → ℝ≥0∞) :
    (∫⁻ v, f v ∂gridLaw N δ) =
      ∫⁻ v : ↥(gridShifts N δ), f v ∂(gridLaw N δ).comap Subtype.val := by
  rw [lintegral_subtype_comap measurableShifts, Measure.restrict_eq_self_of_ae_mem aeShift]

lemma closedBox {K : Set (E N)} (h : IsChainBox K) : IsClosed K := by
  obtain ⟨a,b,_,rfl⟩ := h
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

lemma boxTransfer (supp : PolyhedralOperations.Spec.support)
    (R : E N → PolyhedralChain N m →+ PolyhedralChain N k)
    (hs : ∀ v ∈ gridShifts N δ, ∀ T, currentSupport (R v T).val ⊆
      nearby (2*N*δ) (currentSupport T.val))
    (K : Set (E N)) (hK : IsChainBox K) (J : Set (E N)) (hJ : IsChainBox J)
    (hj : nearby (2*N*δ) K ⊆ J) (T : PolyhedralChain N m) (ht : T.val ∈ polyhedralIn K m) :
    ∀ᵐ v ∂gridLaw N δ, (R v T).val ∈ polyhedralIn J k := by
  filter_upwards [aeShift] with v hv
  apply ((supp _).2.2 J (closedBox hJ)).mpr
  intro x hx
  obtain ⟨y, hy, hd⟩ := hs v hv T hx
  exact hj ⟨y, ((supp T).2.2 K (closedBox hK)).mp ht hy, hd⟩

end Shift

omit [Fact PolyhedralOperations.Spec.boundary] in
lemma embedMeasurable (R : E N → PolyhedralChain N k)
    (h : @Measurable _ _ _ (borel (PolyhedralChain N k))
      (fun v : ↥(gridShifts N δ) => R v))
    (hz : ∀ v ∉ gridShifts N δ, R v = 0) :
    @Measurable _ _ _ (borel (Chain N k)) (fun v => embed (R v)) := by
  let _ := borel (PolyhedralChain N k)
  let _ := borel (Chain N k)
  have : BorelSpace (PolyhedralChain N k) := ⟨rfl⟩
  have : BorelSpace (Chain N k) := ⟨rfl⟩
  have he : Continuous (embed (N := N) (m := k)) := Completion.continuous_coe _
  refine he.measurable.comp (f := R) ?_
  refine measurable_of_restrict_of_restrict_compl measurableShifts h ?_
  have eq : (gridShifts N δ)ᶜ.domRestrict R = fun _ => 0 := funext fun v => hz _ v.property
  rw [eq]
  exact measurable_const

omit [Fact PolyhedralOperations.Spec.boundary] in
theorem extendShifts (mean : Flat.Spec.meanFlatExtension) (properties : Flat.Spec.properties)
    (supp : PolyhedralOperations.Spec.support) (hd : 0 < δ) (hs : SeparableSpace (Chain N k))
    (R : E N → PolyhedralChain N m →+ PolyhedralChain N k)
    {L C : ℝ≥0∞} (hL : L < ∞) (hC : 0 < C) (hC' : C < ∞)
    (hz : ∀ v ∉ gridShifts N δ, R v = 0)
    (hm : ∀ T, @Measurable _ _ _ (borel (PolyhedralChain N k))
      (fun v : ↥(gridShifts N δ) => R v T))
    (hf : ∀ T, (∫⁻ v : ↥(gridShifts N δ), polyhedralFlat (R v T)
      ∂(gridLaw N δ).comap Subtype.val) ≤ L * polyhedralFlat T)
    (hb : ∀ T, (∫⁻ v : ↥(gridShifts N δ), polyhedralMass (R v T)
      ∂(gridLaw N δ).comap Subtype.val) ≤ C * polyhedralMass T)
    (hbox : ∀ v ∈ gridShifts N δ, ∀ T, currentSupport (R v T).val ⊆
      nearby (2*N*δ) (currentSupport T.val)) :
    ∃ F, Extension δ L C R F := by
  apply extendDegree mean properties hd hs R hL hC hC'
  · exact fun T => embedMeasurable (fun v => R v T) (hm T) fun v hv => by rw [hz v hv]; rfl
  · intro T
    rw [shiftIntegral]
    exact hf T
  · intro T
    rw [shiftIntegral]
    exact hb T
  · exact boxTransfer supp R hbox

theorem extendSweeps (mean : Flat.Spec.meanFlatExtension) (properties : Flat.Spec.properties)
    (supp : PolyhedralOperations.Spec.support) (bounds : GridExpectations.Spec.bounds)
    (sep : ∀ j, SeparableSpace (Chain N j)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
    ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∀ (P : E N → Pushes N) (S : E N → Fin N → Step N),
    (∀ v ∈ gridShifts N δ, IsSweep δ η v (P v) (S v)) →
    (∀ v ∉ gridShifts N δ, P v = 0) →
    (∀ j (T : PolyhedralChain N j),
      @Measurable _ _ _ (borel (PolyhedralChain N j))
        (fun v : ↥(gridShifts N δ) => P v N j T) ∧
      @Measurable _ _ _ (borel (PolyhedralChain N (j+1)))
        (fun v : ↥(gridShifts N δ) => total (P v) (S v) j T)) →
    ∃ (F : Family N (fun j => j)) (H : Family N (· + 1)), ∀ j,
      Extension δ c c (fun v => P v N j) (F j) ∧
      Extension δ (c * (1 + ENNReal.ofReal δ)) (c * ENNReal.ofReal δ)
        (fun v => total (P v) (S v) j) (H j) ∧
      ∀ A : Chain N j,
        (∀ᵐ v ∂gridLaw N δ, ∀ L G, ExtendsPush (gridCompression δ η v) L (P v N) G →
          F j A v = G j A) ∧
        (∀ᵐ v ∂gridLaw N δ, Identity F H A v) ∧
        (∫⁻ v, norm (F j A v - A) ∂gridLaw N δ) ≤ c * ENNReal.ofReal δ * normalMass A := by
  obtain ⟨b, hb, h⟩ := bounds N
  let c := b + 1
  have hc : c < ∞ := ENNReal.add_lt_top.mpr ⟨hb, ENNReal.one_lt_top⟩
  have cp : 0 < c := zero_lt_one.trans_le le_add_self
  have bc : b ≤ c := le_self_add
  refine ⟨c, cp, hc, ?_⟩
  intro δ η hd he P S hw hz hm
  have hh := h hd he (fun v => P v.val) (fun v => S v.val) (fun v => hw _ v.property)
  have pushes (j : ℤ) : ∃ F, Extension δ c c (fun v => P v N j) F := by
    refine extendShifts mean properties supp hd (sep j) _ hc cp hc
      (fun v hv => by rw [hz v hv]; rfl) (fun T => (hm j T).1) ?_ ?_ ?_
    · exact fun T => ((hh j T).2.2.1 N le_rfl).trans (mul_le_mul_left bc _)
    · exact fun T => ((hh j T).1 N le_rfl).trans (mul_le_mul_left bc _)
    · exact fun v hv T => ((hw v hv).2.1 N le_rfl j T).2.1
  have sweeps (j : ℤ) : ∃ H, Extension δ (c * (1 + ENNReal.ofReal δ))
      (c * ENNReal.ofReal δ) (fun v => total (P v) (S v) j) H := by
    refine extendShifts mean properties supp hd (sep (j+1)) _
      (ENNReal.mul_lt_top hc (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩))
      (ENNReal.mul_pos cp.ne' (ENNReal.ofReal_pos.mpr hd).ne') (ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top)
      ?_ (fun T => (hm j T).2) ?_ ?_ ?_
    · intro v hv
      simp [total, hz v hv]
    · intro T
      exact (hh j T).2.2.2.trans (by gcongr)
    · intro T
      exact (hh j T).2.1.trans (by gcongr)
    · exact fun v hv T => ((hw v hv).2.2 j T).2.1
  choose F hf using pushes
  choose H hH using sweeps
  refine ⟨F, H, fun j => ⟨hf j, hH j, fun A => ?_⟩⟩
  have hi := transferIdentity (F := F) (H := H) (P := P) (S := S) (η := η)
    properties.1 (aeShift.mono hw) (hf j) hH A
  exact ⟨agreePush (hf j) A, hi, errorBound properties A hi ((hH j).1 A)
    (fun i => (hH i).2.2.2.2.1)⟩

end A056.Flat.RandomGrid

namespace A056.Flat.RandomGrid
open GridSweep Set
open scoped RealInnerProductSpace NNReal
variable {N : ℕ} {δ η : ℝ}

private lemma periodBounds (hd : 0 < δ) (v x : ℝ) :
    let j := ⌊(x-v+η*δ)/δ⌋
    v + j * δ - η * δ ≤ x ∧ x < v + (j + 1 : ℝ) * δ - η * δ := by
  dsimp
  constructor
  · linarith [(le_div_iff₀ hd).mp (Int.floor_le ((x-v+η*δ)/δ))]
  · linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((x-v+η*δ)/δ))]

private lemma coordBounds (hd : 0 < δ) (he : gridWidthOK η) (v x : ℝ) :
    let j := ⌊(x-v+η*δ)/δ⌋
    j * δ ≤ gridCoordinate δ η v x ∧ gridCoordinate δ η v x ≤ (j + 1 : ℝ) * δ ∧
    (1-2*η)*j*δ ≤ x-v+η*δ - 2*η*gridCoordinate δ η v x ∧
    x-v+η*δ - 2*η*gridCoordinate δ η v x ≤ (1-2*η)*(j+1 : ℝ)*δ := by
  let j := ⌊(x-v+η*δ)/δ⌋
  obtain ⟨hl,hu⟩ := periodBounds (η := η) hd v x
  have hp := he.1
  have hq := mul_lt_mul_of_pos_right he.2 hd
  by_cases hx : x ≤ v + j*δ + η*δ
  · rw [gridCoordinate_ramp hd he v x j ⟨hl,hx⟩]
    have ht : 0 < 2*η := by positivity
    have hz := div_nonneg (sub_nonneg.mpr hl) ht.le
    have hh : (x - (v + j*δ - η*δ))/(2*η) ≤ δ := (div_le_iff₀ ht).mpr (by linarith)
    have eq := mul_div_cancel₀ (x - (v + j*δ - η*δ)) ht.ne'
    dsimp only
    change _ ≤ j * δ + _ ∧ _
    refine ⟨le_add_of_nonneg_right hz, ?_, ?_, ?_⟩ <;> linarith
  · rw [gridCoordinate_gap hd he v x j ⟨le_of_not_ge hx,hu.le⟩]
    dsimp only
    refine ⟨?_, le_rfl, ?_, ?_⟩ <;> linarith

private lemma coordDist (hd : 0 < δ) (he : gridWidthOK η) (v x y : ℝ) :
    dist (gridCoordinate δ η v x) (gridCoordinate δ η v y) ≤
      (2*η)⁻¹ * dist x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y x (le_of_not_ge hxy)
  have hp : 0 < 2*η := by linarith [he.1]
  let j := ⌊(x-v+η*δ)/δ⌋
  let k := ⌊(y-v+η*δ)/δ⌋
  have hj : j ≤ k := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  rcases hj.eq_or_lt with h | h
  · unfold gridCoordinate
    dsimp only
    unfold j k at h
    rw [h, Real.dist_eq, add_sub_add_left_eq_sub, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, sub_sub_sub_cancel_right,
      add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_eq_inv_mul]
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
  have h1 := coordBounds hd he v x
  have h2 := coordBounds hd he v y
  have hle : gridCoordinate δ η v x ≤ gridCoordinate δ η v y :=
    h1.2.1.trans ((mul_le_mul_of_nonneg_right hjk hd.le).trans h2.1)
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hjk (by linarith [he.2] : 0 ≤ 1-2*η)) hd.le
  have h4 := h1.2.2.2.trans (h3.trans h2.2.2.1)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle),
    abs_of_nonpos (sub_nonpos.mpr hxy), le_inv_mul_iff₀ hp]
  linarith

lemma compressionLip (hd : 0 < δ) (he : gridWidthOK η) (v : E N) :
    ∃ L : ℝ≥0, LipschitzWith L (gridCompression δ η v) := by
  have hp : 0 ≤ (2*η)⁻¹ := inv_nonneg.mpr (by linarith [he.1])
  refine ⟨⟨_,hp⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  change _ ≤ (2*η)⁻¹ * _
  rw [← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  simpa only [gridCompression, partialCompression, WithLp.ofLp_toLp, ite_eq_left i.isLt] using
    coordDist hd he (v i) (x i) (y i)

private def diagonal (a : Fin N → ℝ) : E N →ₗ[ℝ] E N where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

private lemma scalarCells (hd : 0 < δ) (he : gridWidthOK η) (v : ℝ)
    (K : Set ℝ) (hk : IsCompact K) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ x ∈ K, ∃ l ∈ D, ∃ u ∈ D, x ∈ Icc l u ∧
      ∃ a b : ℝ, ∀ y ∈ Icc l u, gridCoordinate δ η v y = b + a*y := by
  let f := fun x : ℝ => (x-v+η*δ)/δ
  have hf : ContinuousOn f K := by unfold f; fun_prop
  obtain ⟨s,hs⟩ := hk.bddBelow_image hf
  obtain ⟨t,ht⟩ := hk.bddAbove_image hf
  let J := Icc ⌊s⌋ ⌊t⌋
  let l := fun j : ℤ => v + j*δ - η*δ
  let r := fun j : ℤ => v + j*δ + η*δ
  let u := fun j : ℤ => v + (j+1 : ℝ)*δ - η*δ
  have hj : J.Finite := finite_Icc _ _
  refine ⟨l '' J ∪ r '' J ∪ u '' J, ((hj.image _).union (hj.image _)).union (hj.image _), ?_⟩
  intro x hx
  let j := ⌊f x⌋
  have h : j ∈ J := ⟨Int.floor_mono (hs (mem_image_of_mem f hx)),
    Int.floor_mono (ht (mem_image_of_mem f hx))⟩
  obtain ⟨h1,h2⟩ := periodBounds (η := η) hd v x
  by_cases hr : x ≤ r j
  · refine ⟨l j, .inl (.inl ⟨j,h,rfl⟩), r j, .inl (.inr ⟨j,h,rfl⟩), ⟨h1,hr⟩,
      (2*η)⁻¹, j*δ - l j/(2*η), fun y hy => ?_⟩
    rw [gridCoordinate_ramp hd he v y j hy]
    unfold l
    ring
  · refine ⟨r j, .inl (.inr ⟨j,h,rfl⟩), u j, .inr ⟨j,h,rfl⟩, ⟨le_of_not_ge hr,h2.le⟩,
      0, (j+1 : ℝ)*δ, fun y hy => ?_⟩
    rw [gridCoordinate_gap hd he v y j hy, zero_mul, add_zero]

lemma compressionPiecewise (hd : 0 < δ) (he : gridWidthOK η) (v : E N) :
    PolyhedralPush.PiecewiseAffine (gridCompression δ η v) := by
  intro K hk
  choose D hD hc using fun i : Fin N => scalarCells hd he (v i) _
    (hk.image (EuclideanSpace.proj i).continuous)
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let H : Set (E N × ℝ) := ⋃ i, ((fun t => (e i,t)) '' D i ∪ (fun t => (-e i,-t)) '' D i)
  have fin : H.Finite := finite_iUnion fun i =>
    ((hD i).image _).union ((hD i).image _)
  refine ⟨H,fin,?_⟩
  intro x hx
  choose l hl u hu hcell using fun i => hc i _ (mem_image_of_mem _ hx)
  choose a b hab using fun i => (hcell i).2
  refine ⟨{h ∈ H | ⟪h.1,x⟫ ≤ h.2}, fun _ h => h.1, fun _ h => h.2,
    (diagonal a).toContinuousLinearMap, WithLp.toLp 2 b, ?_⟩
  intro y hy
  ext i
  have hlo : l i ≤ y i := by
    have h : (-e i,-l i) ∈ H := mem_iUnion.mpr ⟨i,.inr ⟨_,hl i,rfl⟩⟩
    simpa only [inner_neg_left, e, EuclideanSpace.basisFun_inner, neg_le_neg_iff] using
      hy.2 (-e i,-l i) ⟨h, by
        simpa only [inner_neg_left, e, EuclideanSpace.basisFun_inner, neg_le_neg_iff] using!
          (hcell i).1.1⟩
  have hhi : y i ≤ u i := by
    have h : (e i,u i) ∈ H := mem_iUnion.mpr ⟨i,.inl ⟨_,hu i,rfl⟩⟩
    simpa only [e, EuclideanSpace.basisFun_inner] using
      hy.2 (e i,u i) ⟨h, by simpa only [e, EuclideanSpace.basisFun_inner] using! (hcell i).1.2⟩
  change (if i.val < N then gridCoordinate δ η (v i) (y i) else y i) = b i + a i * y i
  rw [ite_eq_left i.isLt]
  exact hab i _ ⟨hlo,hhi⟩

attribute [local instance] group uniform topology compatible

lemma sweepPush [Fact IntegerFlatMetric.Spec.laws] [Fact PolyhedralOperations.Spec.boundary]
    (flat : Flat.Spec.pushforward) (poly : PolyhedralPush.Spec.push)
    (hd : 0 < δ) (he : gridWidthOK η) {v : E N} {P : Pushes N} {S : Fin N → Step N}
    (hs : IsSweep δ η v P S) :
    ∃ L G, ExtendsPush (gridCompression δ η v) L (P N) G := by
  obtain ⟨L,hl⟩ := compressionLip hd he v
  have ha := compressionPiecewise hd he v
  obtain ⟨_,_,push⟩ := flat
  obtain ⟨Q,G,hG⟩ := push hl ha
  obtain ⟨R,_,_,uniq⟩ := poly hl ha
  have eq : P N = Q := by
    funext j
    apply AddMonoidHom.ext
    intro T
    apply Subtype.ext
    exact (uniq j T _ ((hs.2.1 N le_rfl j T).1)).symm.trans
      (uniq j T _ (((hG j).2.1 T).1))
  rw [eq]
  exact ⟨L,G,hG⟩

/-- A countable dense set of generators suffices after taking differences of finite sums. -/
private lemma generatedSeparable {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {s : Set G} (hs : IsSeparable s)
    (gen : ∀ H : AddSubgroup G, s ⊆ H → ∀ x, x ∈ H) : SeparableSpace G := by
  obtain ⟨c,hc,hsc⟩ := hs
  have : Countable c := hc.to_subtype
  let f (l : List c) : G := (l.map Subtype.val).sum
  let H : AddSubgroup G :=
    { carrier := range (fun p : List c × List c => f p.1 - f p.2)
      zero_mem' := ⟨([],[]), sub_self _⟩
      add_mem' := by
        rintro _ _ ⟨⟨l,r⟩,rfl⟩ ⟨⟨a,b⟩,rfl⟩
        refine ⟨(l++a,r++b),?_⟩
        simp only [f,List.map_append,List.sum_append]
        abel
      neg_mem' := by
        rintro _ ⟨⟨l,r⟩,rfl⟩
        exact ⟨(r,l), (neg_sub _ _).symm⟩ }
  have sub : c ⊆ H := fun x hx => ⟨([⟨x,hx⟩],[]), by simp [f]⟩
  exact isSeparable_univ_iff.mp ⟨H, countable_range _, fun x _ =>
    gen H.topologicalClosure (hsc.trans (closure_mono sub)) x⟩

lemma completionSeparable [Fact IntegerFlatMetric.Spec.laws]
    (prism : OrderedPrism.Spec.flatContinuous) (cut : PolyhedralPush.Spec.cut)
    (realized : Flat.Spec.realization) (j : ℤ) : SeparableSpace (Chain N j) := by
  by_cases hj : j < 0
  · obtain ⟨_,_,hr⟩ := realized
    have := (hr N j).2.2.2 (.inl hj)
    infer_instance
  lift j to ℕ using (not_lt.mp hj)
  obtain ⟨S,hs,ht⟩ := prism N j
  have cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp (ht x)
    simp only [Function.comp_def, ENNReal.toReal_zero] at h
    simp only [dist_eq_norm_sub]
    exact h
  have aff : PolyhedralPush.PiecewiseAffine (id : E N → E N) := by
    intro K _
    exact ⟨∅,finite_empty,fun x _ => ⟨∅,Subset.rfl,by simp,ContinuousLinearMap.id ℝ _,0,
      fun y _ => (zero_add y).symm⟩⟩
  have : SeparableSpace (PolyhedralChain N j) := by
    apply generatedSeparable (isSeparable_range cont)
    intro H sub T
    let U := H.map (polyhedralIn (Set.univ : Set (E N)) j).subtype
    have hT : T.val ∈ U := by
      refine (AddSubgroup.closure_le U).mpr ?_ (cut aff T.property)
      rintro _ ⟨v,_,_,rfl⟩
      exact ⟨S v,sub ⟨v,rfl⟩,hs v⟩
    obtain ⟨Q,hQ,he⟩ := hT
    exact (show Q = T from Subtype.ext he) ▸ hQ
  exact Completion.separableSpace_completion

theorem ofMeasurableSweeps
    (mean : Flat.Spec.meanFlatExtension) (properties : Flat.Spec.properties)
    (supp : PolyhedralOperations.Spec.support)
    (flat : Flat.Spec.pushforward) (poly : PolyhedralPush.Spec.push)
    (prism : OrderedPrism.Spec.flatContinuous) (cut : PolyhedralPush.Spec.cut)
    (outputs : GridMeasurable.Spec.outputs)
    (bounds : GridExpectations.Spec.bounds) : Spec.extension := by
  classical
  obtain ⟨hl,hb,_⟩ := properties.1
  let _ := hl
  let _ := hb
  refine ⟨hl,hb,?_⟩
  intro N
  have distEq (j : ℤ) (A B : PolyhedralChain N j) :
      dist A B = (polyhedralFlat (A-B)).toReal := dist_eq_norm_sub A B
  have hs (j : ℤ) : SeparableSpace (Chain N j) :=
    completionSeparable prism cut properties.1 j
  obtain ⟨c,cp,cf,hc⟩ := extendSweeps mean properties supp bounds hs
  refine ⟨c,cp,cf,?_⟩
  intro δ η hd he
  obtain ⟨P,S,hw,hm⟩ := outputs (N := N) hd he
  let p : E N → Pushes N := fun v => if h : v ∈ gridShifts N δ then P ⟨v,h⟩ else 0
  let s : E N → Fin N → Step N := fun v => if h : v ∈ gridShifts N δ then S ⟨v,h⟩ else 0
  have hw' (v) (hv : v ∈ gridShifts N δ) : IsSweep δ η v (p v) (s v) := by
    simpa only [p,s,dite_eq_left hv] using hw ⟨v,hv⟩
  have hz (v) (hv : v ∉ gridShifts N δ) : p v = 0 := dite_eq_right hv
  have hp (v : ↥(gridShifts N δ)) : p v = P v := dite_eq_left v.property
  have hS (v : ↥(gridShifts N δ)) : s v = S v := dite_eq_left v.property
  have ho := hm (gauge N) distEq
  obtain ⟨F,H,hFH⟩ := hc hd he p s hw' hz (fun j T => by
    simp only [hp,hS]
    exact ⟨(ho j T).1 N le_rfl, (ho j T).2.2.2⟩)
  exact ⟨p,s,F,H,hw',fun v hv => sweepPush flat poly hd he (hw' v hv),
    fun j => ⟨hs j,hFH j⟩⟩

end A056.Flat.RandomGrid

namespace A056.Flat.RandomGrid

/-- Reduction to the measurable polyhedral sweep and its four averaged estimates. -/
theorem extensionOfOutputs (outputs : GridMeasurable.Spec.outputs)
    (bounds : GridExpectations.Spec.bounds) : Spec.extension :=
  ofMeasurableSweeps Flat.meanFlatExtension Flat.properties PolyhedralOperations.support
    Flat.pushforward PolyhedralPush.push OrderedPrism.flatContinuous PolyhedralPush.cut outputs bounds

end A056.Flat.RandomGrid

namespace A056.Flat.RandomGrid
open GridSweep

variable {N : ℕ} {m k : ℤ} {δ : ℝ} {L C : ℝ≥0∞}
  {R : E N → PolyhedralChain N m →+ PolyhedralChain N k}
  {F : Chain N m → E N → Chain N k}

/-- One exceptional set suffices for the entire subgroup generated by a finite list. -/
theorem Extension.additiveOnSpan (h : Extension δ L C R F) {ι : Type} [Fintype ι]
    (A : ι → Chain N m) :
    ∀ᵐ v ∂gridLaw N δ, ∀ z w : ι → ℤ,
      F ((∑ i, z i • A i) + ∑ i, w i • A i) v =
        F (∑ i, z i • A i) v + F (∑ i, w i • A i) v :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => h.2.2.1 _ _

/-- Any two representatives of the same polyhedral operator agree per input. -/
theorem Extension.uniqueAE (h : Extension δ L C R F)
    {L' C' : ℝ≥0∞} {G : Chain N m → E N → Chain N k}
    (g : Extension δ L' C' R G) (A : Chain N m) :
    F A =ᵐ[gridLaw N δ] G A := by
  obtain ⟨T,ht,hs⟩ := rapidApprox A
  filter_upwards [h.2.2.2.2.2.1 A T ht hs, g.2.2.2.2.2.1 A T ht hs]
    with v hv gv using tendsto_nhds_unique hv gv

/-- The box works simultaneously for every degree, width and operator at this mesh. -/
theorem enlargedBox (hd : 0 < δ) {K : Set (E N)} (hK : IsChainBox K) :
    ∃ J, IsChainBox J ∧ nearby (2*N*δ) K ⊆ J ∧
      ∀ {j l : ℤ} {B D : ℝ≥0∞}
        {T : E N → PolyhedralChain N j →+ PolyhedralChain N l}
        {G : Chain N j → E N → Chain N l}, Extension δ B D T G →
        ∀ A ∈ inSet K j, ∀ᵐ v ∂gridLaw N δ, G A v ∈ inSet J l := by
  let d : ℝ := 2*N*δ
  have hd' : 0 ≤ d := by unfold d; positivity
  have hex : ∃ J, IsChainBox J ∧ nearby d K ⊆ J := by
    obtain ⟨a,b,hab,rfl⟩ := hK
    let u : E N := WithLp.toLp 2 fun i => a i - d
    let w : E N := WithLp.toLp 2 fun i => b i + d
    refine ⟨{y | ∀ i, y i ∈ Set.Icc (u i) (w i)}, ⟨u,w,?_,rfl⟩,?_⟩
    · intro i
      change a i - d ≤ b i + d
      linarith [hab i]
    · rintro y ⟨x,hx,hxy⟩ i
      obtain ⟨hl,hu⟩ := hx i
      have hi := (PiLp.dist_apply_le y x i).trans hxy
      rw [Real.dist_eq, abs_le] at hi
      change a i - d ≤ y i ∧ y i ≤ b i + d
      constructor <;> linarith
  obtain ⟨J,hJ,hsub⟩ := hex
  exact ⟨J,hJ,hsub,fun {_ _ _ _ _ _} h => h.2.2.2.2.2.2 K hK J hJ hsub⟩

end A056.Flat.RandomGrid

namespace A056.Flat.RandomGrid

/-- Extend the random grid compression and its sweep to integer flat chains. -/
theorem extension : Spec.extension :=
  extensionOfOutputs GridMeasurable.outputs GridExpectations.bounds

end A056.Flat.RandomGrid

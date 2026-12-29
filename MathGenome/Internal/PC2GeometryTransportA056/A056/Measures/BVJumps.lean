import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ReducedBorel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVJumps
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace A056.Jumps
variable {Ω s : Set (E 1)} {μ : Measure Ω} {ν : Ω → E 1}

lemma counting [SFinite μ] (h : ∀ x ∈ μ.support, μ {x} = 1) :
    μ = Measure.count.restrict μ.support := by
  have hc : μ.support.Countable := by
    apply (Measure.countable_meas_level_set_pos (μ := μ) measurable_id).mono
    intro x hx
    change 0 < μ {x}
    simp [h x hx]
  ext A hA
  rw [Measure.restrict_apply hA]
  have he : μ A = μ (A ∩ μ.support) := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact propext ⟨fun ha => ⟨ha,hx⟩,fun ha => ha.1⟩
  rw [he]
  have ht (m : Measure Ω) : (∑' x : ↥(A ∩ μ.support), m {x.val}) = m (A ∩ μ.support) :=
    tsum_measure_preimage_singleton (f := id) (hc.mono inter_subset_right)
      (fun x _ => measurableSet_singleton x)
  rw [← ht, ← ht Measure.count]
  exact tsum_congr fun x => by simp [h x.val x.property.2]

lemma compactFinite [IsLocallyFiniteMeasure μ]
    (hc : μ = Measure.count.restrict μ.support) (K : Set Ω) (hk : IsCompact K) :
    (K ∩ μ.support).Finite := by
  have he := congrArg (fun m : Measure Ω => m K) hc
  change μ K = Measure.count.restrict μ.support K at he
  rw [Measure.restrict_apply hk.measurableSet] at he
  exact Measure.count_apply_lt_top.mp (he ▸ hk.measure_lt_top (μ := μ) : Measure.count (K ∩ μ.support) < ∞)


lemma atomNorm (hp : IsOutwardPolar s μ ν) (x : Ω) (hx : μ {x} ≠ 0) :
    ‖ν x‖ = 1 := by
  by_contra hn
  exact hx (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hp.2.1))

lemma isolated [LocallyCompactSpace Ω] [IsLocallyFiniteMeasure μ]
    (hc : μ = Measure.count.restrict μ.support) (x : Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, y ∈ μ.support → y = x := by
  obtain ⟨K,hkc,hK⟩ := exists_compact_mem_nhds x
  have hf : ((K ∩ μ.support) \ {x}).Finite := (compactFinite hc K hkc).sdiff
  have ho := hf.isClosed.isOpen_compl.mem_nhds (show x ∈ ((K ∩ μ.support) \ {x})ᶜ from
    fun h => h.2 rfl)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hK ho)
  exact ⟨r,hr,fun y hy hs => by
    by_contra hn
    exact (hsub hy).2 ⟨⟨(hsub hy).1,hs⟩,hn⟩⟩

lemma normal [LocallyCompactSpace Ω] [IsLocallyFiniteMeasure μ]
    (hp : IsOutwardPolar s μ ν) (h : ∀ x ∈ μ.support, μ {x} = 1)
    (x : Ω) (hx : x ∈ μ.support) :
    x.val ∈ reducedBoundary μ ν ∧ reducedNormal μ ν x = ν x := by
  obtain ⟨r,hr,hr'⟩ := isolated (counting h) x
  have ht : Tendsto (polarAverage μ ν x.val) (𝓝[>] 0) (𝓝 (ν x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    let B : Set Ω := Subtype.val ⁻¹' ball x.val t
    have he : B =ᵐ[μ] ({x} : Set Ω) := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      apply propext
      exact ⟨fun hb => hr' y (ball_subset_ball ht.2.le (show y ∈ ball x t from hb)) hy,
        fun hb => by rw [show y = x from hb]; exact mem_ball_self ht.1⟩
    change ν x = (μ B).toReal⁻¹ • ∫ y in B, ν y ∂μ
    rw [measure_congr he,Measure.restrict_congr_set he,Measure.restrict_singleton,h x hx]
    simp
  have hb : x.val ∈ reducedBoundary μ ν :=
    ⟨⟨x.property,hx⟩,ν x,ht,atomNorm hp x (by simp [h x hx])⟩
  exact ⟨hb,by rw [reducedNormal,ite_eq_left hb,ht.limUnder_eq]⟩

def coord : E 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ => t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by change ‖x 0‖ = ‖x‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

lemma ballVol (x : E 1) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (2*r) := by
  rw [← Real.volume_ball (coord x), ← coord.measurePreserving.measure_preimage
    measurableSet_ball.nullMeasurableSet]
  congr 1
  ext y
  simp [mem_ball]

open scoped Classical
lemma phaseVol (x : E 1) (r : ℝ) (hr : 0 < r) (P Q : Prop)
    (A : Set (E 1)) (ha : ∀ᵐ y ∂volume, y ∈ ball x r →
      (y ∈ A ↔ if coord y < coord x then P else Q)) :
    volume (A ∩ ball x r) / volume (ball x r) =
      (if P ↔ Q then (if P then 1 else 0) else ENNReal.ofReal (1/2)) := by
  classical
  have he : ∀ B : Set ℝ, MeasurableSet B →
      (∀ t : ℝ, ((if t < coord x then P else Q) ∧ t ∈ ball (coord x) r) ↔ t ∈ B) →
      volume (A ∩ ball x r) = volume B := by
    intro B hm hb
    rw [← coord.measurePreserving.measure_preimage hm.nullMeasurableSet]
    apply measure_congr
    filter_upwards [ha] with y hy
    apply propext
    rw [mem_preimage,hb (coord y) |>.symm]
    have h : coord y ∈ ball (coord x) r ↔ y ∈ ball x r := by
      simp [mem_ball]
    rw [h,mem_inter_iff]
    exact and_congr_left hy
  rw [ballVol]
  by_cases hp : P <;> by_cases hq : Q
  · rw [he (ball (coord x) r) measurableSet_ball (by simp [hp,hq]),Real.volume_ball,
      ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top]
    simp [hp,hq]
  · rw [he (Ioo (coord x - r) (coord x)) measurableSet_Ioo (by
      intro t; simp [hp,hq,Real.ball_eq_Ioo]; grind),Real.volume_Ioo]
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [hp,hq,iff_false,not_true_eq_false,ite_false,sub_sub_cancel]
    congr 1
    field_simp
  · rw [he (Ico (coord x) (coord x + r)) measurableSet_Ico (by
      intro t; simp [hp,hq,Real.ball_eq_Ioo]; grind),Real.volume_Ico]
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [hp,hq,ite_false,add_sub_cancel_left]
    congr 1
    field_simp
  · rw [he ∅ MeasurableSet.empty (by simp [hp,hq])]
    simp [hp,hq]

lemma essential (x : E 1) (hx : x ∈ Ω) {r l u : ℝ} (hr : 0 < r)
    (hl : l = 0 ∨ l = 1) (hu : u = 0 ∨ u = 1)
    (hf : ∀ᵐ y ∂volume, y ∈ ball x r →
      characteristic s y = if coord y < coord x then l else u) :
    x ∈ essentialBoundary Ω s ↔ l ≠ u := by
  have hd (A : Set (E 1)) (c : ℝ) (ha : ∀ y, y ∈ A ↔ characteristic s y = c) :
      limsup (fun t => volume (A ∩ ball x t) / volume (ball x t)) (𝓝[>] 0) =
      (if l = c ↔ u = c then (if l = c then 1 else 0) else ENNReal.ofReal (1/2)) := by
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    symm
    apply phaseVol x t ht.1
    filter_upwards [hf] with y hy hb
    rw [ha,hy (ball_subset_ball ht.2.le hb)]
    split <;> simp
  have hs := hd s 1 (by intro y; by_cases h : y ∈ s <;> simp [characteristic,h])
  have hc := hd sᶜ 0 (by intro y; by_cases h : y ∈ s <;> simp [characteristic,h])
  simp only [show ∀ t : ℝ, sᶜ ∩ ball x t = ball x t \ s from fun t => inter_comm _ _] at hc
  simp only [essentialBoundary,mem_ofPred_eq,hx,true_and,euclideanVolume,hs,hc]
  rcases hl with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num

lemma atom_sign [IsLocallyFiniteMeasure μ] (hp : IsOutwardPolar s μ ν)
    (x : Ω) {l u : ℝ} (hl : l = 0 ∨ l = 1) (hu : u = 0 ∨ u = 1)
    (he : l - u = (μ {x}).toReal * ν x 0) :
    |u - l| = (μ {x}).toReal ∧
    (l ≠ u → μ {x} = 1 ∧ ν x 0 = l - u) := by
  have hf : μ {x} < ∞ := measure_singleton_lt_top
  have hab : |u - l| = (μ {x}).toReal := by
    rw [abs_sub_comm, he, abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hn : μ {x} = 0
    · simp [hn]
    have hnorm : |ν x 0| = 1 := by
      rw [← Real.norm_eq_abs]
      exact (coord.norm_map (ν x)).trans (atomNorm hp x hn)
    rw [hnorm,mul_one]
  refine ⟨hab,fun hn => ?_⟩
  have h1 : (μ {x}).toReal = 1 := by
    rw [← hab]
    rcases hl with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num at *
  rw [h1,one_mul] at he
  exact ⟨by rw [← ENNReal.ofReal_toReal hf.ne,h1,ENNReal.ofReal_one],he.symm⟩

lemma support_iff [IsLocallyFiniteMeasure μ] (hp : IsOutwardPolar s μ ν)
    (x : Ω) {l u r : ℝ} (hl : l = 0 ∨ l = 1) (hu : u = 0 ∨ u = 1)
    (he : l - u = (μ {x}).toReal * ν x 0)
    (_hr : 0 < r) (hf : ∀ᵐ y ∂volume, y ∈ ball x.val r →
      characteristic s y = if coord y < coord x.val then l else u)
    (hpos : x ∈ μ.support → 0 < volume (s ∩ ball x.val r) ∧
      0 < volume (ball x.val r \ s)) :
    x ∈ μ.support ↔ l ≠ u := by
  constructor
  · intro hx h
    subst u
    have hc : ∀ᵐ y ∂volume, y ∈ ball x.val r → characteristic s y = l := by
      simpa using hf
    rcases hl with rfl | rfl
    · apply (hpos hx).1.ne'
      apply compl_mem_ae_iff.mp
      filter_upwards [hc] with y hy
      intro hm
      simpa [characteristic,hm.1] using hy hm.2
    · apply (hpos hx).2.ne'
      apply compl_mem_ae_iff.mp
      filter_upwards [hc] with y hy
      intro hm
      simpa [characteristic,hm.2] using hy hm.1
  · intro hn
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hx := ((atom_sign hp x hl hu he).2 hn).1
    exact lt_of_lt_of_le (by rw [hx]; exact zero_lt_one : 0 < μ {x})
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

def prim (μ : Measure Ω) (g : Ω → ℝ) (c t : ℝ) :=
  c - ∫ y in {y : Ω | coord y.val ≤ t}, g y ∂μ

lemma primLimit {g : Ω → ℝ} (hg : Integrable g μ) (c : ℝ)
    {L : Filter ℝ} [L.IsCountablyGenerated] (S : Set Ω) (hs : MeasurableSet S)
    (he : ∀ y : Ω, ∀ᶠ t in L, coord y.val ≤ t ↔ y ∈ S) :
    Tendsto (prim μ g c) L (𝓝 (c - ∫ y in S, g y ∂μ)) := by
  let B (t : ℝ) := {y : Ω | coord y.val ≤ t}
  have hb (t : ℝ) : MeasurableSet (B t) :=
    measurableSet_le (coord.continuous.measurable.comp measurable_subtype_coe) measurable_const
  have ht : Tendsto (fun t => ∫ y, (B t).indicator g y ∂μ) L
      (𝓝 (∫ y, S.indicator g y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
    · exact Eventually.of_forall fun t => (hg.indicator (hb t)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun y =>
        norm_indicator_le_norm_self g y
    · exact hg.norm
    · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
      filter_upwards [he y] with t ht
      simp only [indicator,show y ∈ B t ↔ y ∈ S from ht]
  simp only [integral_indicator (hb _),integral_indicator hs] at ht
  exact tendsto_const_nhds.sub ht

lemma rightPrim {g : Ω → ℝ} (hg : Integrable g μ) (c x : ℝ) :
    Tendsto (prim μ g c) (𝓝[≥] x) (𝓝 (prim μ g c x)) := by
  refine primLimit hg c _ (measurableSet_le
    (coord.continuous.measurable.comp measurable_subtype_coe) measurable_const) ?_
  intro y
  by_cases h : coord y.val ≤ x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_true (h.trans ht) h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with t ht
    exact iff_of_false (not_le.mpr ht) h

lemma leftPrim {g : Ω → ℝ} (hg : Integrable g μ) (c : ℝ) (x : Ω) :
    Tendsto (prim μ g c) (𝓝[<] (coord x.val))
      (𝓝 (prim μ g c (coord x.val) + (μ {x}).toReal * g x)) := by
  let S := {y : Ω | coord y.val < coord x.val}
  have hm : MeasurableSet S := measurableSet_lt
    (coord.continuous.measurable.comp measurable_subtype_coe) measurable_const
  have he : {y : Ω | coord y.val ≤ coord x.val} = S ∪ {x} := by
    ext y
    simp [S,le_iff_lt_or_eq,coord.injective.eq_iff,Subtype.val_inj,or_comm]
  unfold prim
  rw [he,setIntegral_union (disjoint_singleton_right.mpr (show x ∉ S from lt_irrefl (coord x.val)))
    (measurableSet_singleton _) hg.integrableOn hg.integrableOn,
    Measure.restrict_singleton,integral_smul_measure,integral_dirac,smul_eq_mul,
    ← sub_sub,sub_add_cancel]
  apply primLimit hg c S hm
  intro y
  by_cases h : coord y.val < coord x.val
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht
    exact iff_of_true (le_of_lt ht) h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_false (not_le.mpr (lt_of_lt_of_le ht (le_of_not_gt h))) h

lemma frequentRight {p : ℝ → Prop} (hp : ∀ᵐ t ∂volume, p t) (x : ℝ) :
    ∃ᶠ t in 𝓝[>] x, p t := by
  intro hn
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hu)).ne'
    (measure_mono_null hsub (ae_iff.mp hp))

lemma traceRight {a b : ℝ} {v : ℝ → ℝ} (hv : ∀ x, Tendsto v (𝓝[≥] x) (𝓝 (v x)))
    (he : ∀ᵐ t ∂volume, t ∈ Ioo a b → v t = characteristic s (coord.symm t))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    v x = 0 ∨ v x = 1 := by
  have hf : ∃ᶠ t in 𝓝[>] x, v t ∈ ({0,1} : Set ℝ) := by
    apply ((frequentRight he x).and_eventually
      (show ∀ᶠ t in 𝓝[>] x, t ∈ Ioo a b from
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))).mono
    rintro t ⟨ht,ht'⟩
    rw [ht ht']
    by_cases h : coord.symm t ∈ s <;> simp [characteristic,h]
  exact ((finite_singleton (1 : ℝ)).insert 0).isClosed.mem_of_frequently_of_tendsto hf
    ((hv x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))

lemma discreteLimit {v : ℝ → ℝ} {L : Filter ℝ} [L.NeBot] {l : ℝ}
    (he : ∀ᶠ t in L, v t = 0 ∨ v t = 1)
    (ht : Tendsto v L (𝓝 l)) :
    (l = 0 ∨ l = 1) ∧ ∀ᶠ t in L, v t = l := by
  have hl : l = 0 ∨ l = 1 :=
    ((finite_singleton (1 : ℝ)).insert 0).isClosed.mem_of_frequently_of_tendsto
      he.frequently ht
  refine ⟨hl,?_⟩
  filter_upwards [he,ht (ball_mem_nhds l zero_lt_one)] with t h h'
  rw [mem_preimage,mem_ball,Real.dist_eq] at h'
  rcases hl with rfl|rfl <;> rcases h with h|h <;> simp [h] at h' ⊢

def rep (s : Set (E 1)) (x : E 1) : ℝ :=
  limUnder (𝓝[>] (coord x) ⊓ ae volume) (fun t => characteristic s (coord.symm t))

lemma rep_eq {a b : ℝ} {v : ℝ → ℝ} (hv : ∀ x, Tendsto v (𝓝[≥] x) (𝓝 (v x)))
    (he : ∀ᵐ t ∂volume, t ∈ Ioo a b → v t = characteristic s (coord.symm t))
    {x : E 1} (hx : coord x ∈ Ioo a b) : rep s x = v (coord x) := by
  have : (𝓝[>] (coord x) ⊓ ae volume).NeBot := by
    exact inf_neBot_iff_frequently_right.mpr fun hp => frequentRight hp _
  apply Tendsto.limUnder_eq
  apply ((hv (coord x)).mono_left
    (le_trans inf_le_left (nhdsWithin_mono _ Ioi_subset_Ici_self))).congr'
  filter_upwards [mem_inf_of_right he,mem_inf_of_left
    (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))] with t ht ht'
  exact ht ht'


def piece (Ω : Set (E 1)) (ν : Ω → E 1) (a b : ℝ) : Ω → ℝ :=
  {y : Ω | coord y.val ∈ Ioo a b}.indicator (fun y => ν y 0)

def LocalFormula (s : Set (E 1)) (μ : Measure Ω) (ν : Ω → E 1) : Prop :=
  ∀ a b : ℝ, coord ⁻¹' Icc a b ⊆ Ω →
    Integrable (piece Ω ν a b) μ ∧
    ∃ c : ℝ, ∀ᵐ t ∂volume, t ∈ Ioo a b →
      prim μ (piece Ω ν a b) c t = characteristic s (coord.symm t)

lemma intervalAt (ho : IsOpen Ω) (x : Ω) :
    ∃ a b : ℝ, coord x.val ∈ Ioo a b ∧ coord ⁻¹' Icc a b ⊆ Ω := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
  refine ⟨coord x.val - r,coord x.val + r,⟨by linarith,by linarith⟩,?_⟩
  intro y hy
  apply hb
  rw [mem_closedBall,← coord.isometry.dist_eq y x.val,Real.dist_eq,abs_le]
  change coord x.val - r ≤ coord y ∧ coord y ≤ coord x.val + r at hy
  constructor <;> linarith

lemma rep_ae (ho : IsOpen Ω) (hf : LocalFormula s μ ν) :
    rep s =ᵐ[volume.restrict Ω] characteristic s := by
  choose a b hx hsub using intervalAt ho
  let U (x : Ω) := coord ⁻¹' Ioo (a x) (b x)
  have hu (x : Ω) : IsOpen (U x) := isOpen_Ioo.preimage coord.continuous
  obtain ⟨T,hT,ht⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  have he : Ω = ⋃ x ∈ T, U x := by
    rw [ht]
    exact Subset.antisymm (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
      (iUnion_subset fun i _ hy => hsub i (Ioo_subset_Icc_self hy))
  change ∀ᵐ y ∂volume.restrict Ω, rep s y = characteristic s y
  rw [he,ae_restrict_biUnion_iff _ hT]
  intro i _
  obtain ⟨hg,c,hc⟩ := hf _ _ (hsub i)
  rw [ae_restrict_iff' (hu i).measurableSet]
  filter_upwards [coord.measurePreserving.quasiMeasurePreserving.ae hc] with y hy h
  rw [rep_eq (rightPrim hg c) hc h,hy h,coord.symm_apply_apply]

lemma localStep (ho : IsOpen Ω) (hf : LocalFormula s μ ν) (x : Ω) :
    ∃ l r : ℝ, 0 < r ∧ ball x.val r ⊆ Ω ∧ (l = 0 ∨ l = 1) ∧
      (rep s x = 0 ∨ rep s x = 1) ∧
      (∀ y ∈ ball x.val r, rep s y = if coord y < coord x.val then l else rep s x) ∧
      l - rep s x = (μ {x}).toReal * ν x 0 := by
  obtain ⟨a,b,hx,hsub⟩ := intervalAt ho x
  obtain ⟨hg,c,hc⟩ := hf a b hsub
  let v := prim μ (piece Ω ν a b) c
  let z := coord x.val
  let l := v z + (μ {x}).toReal * piece Ω ν a b x
  have hb : ∀ᶠ t in 𝓝 z, v t = 0 ∨ v t = 1 :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht => traceRight (rightPrim hg c) hc ht
  obtain ⟨hl,hL⟩ := discreteLimit (hb.filter_mono nhdsWithin_le_nhds) (leftPrim hg c x)
  obtain ⟨hu,hR⟩ := discreteLimit (hb.filter_mono nhdsWithin_le_nhds) (rightPrim hg c z)
  obtain ⟨u,hu',hu''⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hL
  obtain ⟨w,hw,hw'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hR.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (coord.continuous.continuousAt (inter_mem (isOpen_Ioo.mem_nhds hx)
      (Ioo_mem_nhds hu' hw)))
  have he : rep s x = v z := rep_eq (rightPrim hg c) hc hx
  refine ⟨l,r,hr,fun y hy => hsub (Ioo_subset_Icc_self (hr' hy).1),hl,he.symm ▸ hu,?_,?_⟩
  · intro y hy
    obtain ⟨h1,h2⟩ := hr' hy
    rw [rep_eq (rightPrim hg c) hc h1,he]
    split
    · next h => exact hu'' ⟨h2.1,h⟩
    · next h =>
        rcases (not_lt.mp h).eq_or_lt with h'|h'
        · rw [← h']
        · exact hw' ⟨h',h2.2⟩
  · rw [he]
    dsimp only [l]
    rw [add_sub_cancel_left,piece,indicator_of_mem (show x ∈ {y : Ω | coord y.val ∈ Ioo a b} from hx)]

lemma rep_formula (hf : LocalFormula s μ ν) (a b : ℝ)
    (hsub : coord ⁻¹' Icc a b ⊆ Ω) :
    ∃ c : ℝ, ∀ t : E 1, t 0 ∈ Ioo a b →
      rep s t = c - ∫ y in {y : Ω | y.val 0 ∈ Ioc a (t 0)}, ν y 0 ∂μ := by
  obtain ⟨hg,c,hc⟩ := hf a b hsub
  refine ⟨c,fun t ht => ?_⟩
  have hm : MeasurableSet {y : Ω | coord y.val ∈ Ioo a b} :=
    (coord.continuous.measurable.comp measurable_subtype_coe) measurableSet_Ioo
  have he : {y : Ω | coord y.val ≤ coord t} ∩ {y : Ω | coord y.val ∈ Ioo a b} =
      {y : Ω | y.val 0 ∈ Ioc a (t 0)} := by
    ext y
    change (y.val 0 ≤ t 0 ∧ a < y.val 0 ∧ y.val 0 < b) ↔ a < y.val 0 ∧ y.val 0 ≤ t 0
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt ht.2⟩⟩
  rw [rep_eq (rightPrim hg c) hc (show coord t ∈ Ioo a b from ht),prim,piece,
    integral_indicator hm,Measure.restrict_restrict hm,inter_comm,he]

lemma finish (core : ∀ {Ω s : Set (E 1)}, IsOpen Ω → HasLocallyFinitePerimeter Ω s →
    ∀ {μ : Measure Ω} {ν : Ω → E 1}, IsOutwardPolar s μ ν → LocalFormula s μ ν) :
    bvJumpsSpec := by
  intro Ω s ho hs μ ν hp
  have := ho.locallyCompactSpace
  have : IsLocallyFiniteMeasure μ := by
    obtain ⟨_,_,D,_,rfl,_⟩ := hp
    exact D.variation_radon.2.1
  have hf := core ho hs hp
  have he := rep_ae ho hf
  have hpos := (reducedBorel ho hs hp).2.2.2.2.2
  have data (x : Ω) : (x.val ∈ essentialBoundary Ω s ↔ x ∈ μ.support) ∧
      ∃ l r : ℝ, 0 < r ∧ (l = 0 ∨ l = 1) ∧ (rep s x = 0 ∨ rep s x = 1) ∧
      (∀ y ∈ ball x.val r, rep s y = if y 0 < x.val 0 then l else rep s x) ∧
      (x ∈ μ.support ↔ l ≠ rep s x) ∧
      (x ∈ μ.support → μ {x} = 1 ∧ |rep s x - l| = 1 ∧ ν x 0 = l - rep s x) := by
    obtain ⟨l,r,hr,hsub,hl,hu,ht,hj⟩ := localStep ho hf x
    have ha : ∀ᵐ y ∂volume, y ∈ ball x.val r →
        characteristic s y = if coord y < coord x.val then l else rep s x := by
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with y hy hb
      exact (hy (hsub hb)).symm.trans (ht y hb)
    have hi := support_iff hp x hl hu hj hr ha (fun hx => hpos x hx r hr hsub)
    refine ⟨(essential x.val x.property hr hl hu ha).trans hi.symm,l,r,hr,hl,hu,ht,hi,?_⟩
    intro hx
    obtain ⟨hab,hn⟩ := atom_sign hp x hl hu hj
    obtain ⟨hm,hν⟩ := hn (hi.mp hx)
    exact ⟨hm,by simpa [hm] using hab,hν⟩
  have hat (x : Ω) (hx : x ∈ μ.support) : μ {x} = 1 := by
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := (data x).2
    exact (hh hx).1
  have hc := counting hat
  refine ⟨hc,compactFinite hc,?_,?_,rep s,he,?_,rep_formula hf⟩
  · exact Subset.antisymm (fun y hy => by
      obtain ⟨hy',hx⟩ := hy.1
      exact ⟨⟨y,hy'⟩,hx,rfl⟩) (by
      rintro _ ⟨x,hx,rfl⟩
      exact (normal hp hat x hx).1)
  · apply Subset.antisymm
    · intro y hy
      exact ⟨⟨y,hy.1⟩,(data ⟨y,hy.1⟩).1.mp hy,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (data x).1.mpr hx
  · intro x
    obtain ⟨l,r,hr,hl,hu,ht,hi,hh⟩ := (data x).2
    exact ⟨l,r,hr,hl,hu,ht,hi,fun hx =>
      ⟨(hh hx).2.1,(hh hx).2.2,(normal hp hat x hx).2⟩⟩

def cumulative (μ : Measure Ω) (g : Ω → ℝ) (x : E 1) : ℝ :=
  ∫ y in {y : Ω | coord y.val ≤ coord x}, g y ∂μ

def kernel (d : E 1 → ℝ) (g : Ω → ℝ) (x : E 1) (y : Ω) : ℝ :=
  if coord y.val ≤ coord x then d x * g y else 0

lemma kernelInt [SFinite μ] {m : Measure (E 1)} {d : E 1 → ℝ} {g : Ω → ℝ}
    (hd : Integrable d m) (hg : Integrable g μ) :
    Integrable (Function.uncurry (kernel d g)) (m.prod μ) := by
  let B := {p : E 1 × Ω | coord p.2.val ≤ coord p.1}
  have hm : MeasurableSet B := measurableSet_le
    (coord.continuous.measurable.comp (measurable_subtype_coe.comp measurable_snd))
    (coord.continuous.measurable.comp measurable_fst)
  exact (hd.mul_prod hg).indicator hm

lemma intKernel (d : E 1 → ℝ) (g : Ω → ℝ) (x : E 1) :
    (∫ y, kernel d g x y ∂μ) = d x * cumulative μ g x := by
  have hm : MeasurableSet {y : Ω | coord y.val ≤ coord x} :=
    measurableSet_le (coord.continuous.measurable.comp measurable_subtype_coe) measurable_const
  rw [cumulative,← integral_const_mul,← integral_indicator hm]
  rfl

lemma cumulInt [SFinite μ] {g : Ω → ℝ} (hg : Integrable g μ) (K : Set (E 1))
    (hk : IsCompact K) : IntegrableOn (cumulative μ g) K := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hi := (kernelInt (m := volume.restrict K) (integrable_const (1 : ℝ)) hg).integral_prod_left
  exact hi.congr (Eventually.of_forall fun x => (intKernel _ _ x).trans (one_mul _))

def axial (φ : E 1 → ℝ) (x : E 1) := fderiv ℝ φ x (coord.symm 1)

lemma intAxial {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (g : Ω → ℝ) (y : Ω) :
    (∫ x, kernel (axial φ) g x y) = -(φ y.val * g y) := by
  let ψ := φ ∘ coord.symm
  have hψ : ContDiff ℝ 1 ψ := hφ.comp coord.symm.contDiff
  have hs : HasCompactSupport ψ := hc.comp_homeomorph coord.symm.toHomeomorph
  have hd (t : ℝ) : deriv ψ t = axial φ (coord.symm t) :=
    ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (⇑coord.symm) (coord.symm 1) t from
        coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt)).deriv
  rw [← coord.symm.measurePreserving.integral_comp
    coord.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have he : (fun t => kernel (axial φ) g (coord.symm t) y) =
      (Ici (coord y.val)).indicator (fun t => deriv ψ t * g y) := by
    ext t
    simp [kernel,hd,indicator]
  rw [he,integral_indicator measurableSet_Ici,integral_mul_const,integral_Ici_eq_integral_Ioi,
    hs.integral_Ioi_deriv_eq hψ]
  simp [ψ]

lemma cumulPair [SFinite μ] {g : Ω → ℝ} (hg : Integrable g μ)
    {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, axial φ x * cumulative μ g x) = -(∫ y, φ y.val * g y ∂μ) := by
  have hd : Integrable (axial φ) :=
    (ContinuousLinearMap.apply ℝ ℝ (coord.symm 1)).integrable_comp
      ((hφ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ))
  have he := integral_integral_swap (f := kernel (axial φ) g) (kernelInt hd hg)
  simp_rw [intKernel,intAxial hφ hc,integral_neg] at he
  exact he

open scoped RealInnerProductSpace
lemma polarAction (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν)
    {X : E 1 → E 1} (hX : IsBVTest Ω X) :
    BV.action (characteristic s) X = ∫ y, ⟪X y.val,ν y⟫ ∂μ := by
  have := ho.locallyCompactSpace
  obtain ⟨ha,hb,D,hD,rfl,hd⟩ := hp
  let σ := fun y => -ha.mk ν y
  have hm : Measurable σ := ha.measurable_mk.neg
  have hn : ∀ᵐ y ∂D.variation, ‖σ y‖ = 1 := by
    filter_upwards [ha.ae_eq_mk,hb] with y hy h
    simp [σ,← hy,h]
  have he (W : RCOpen Ω) :
      D.val W = (D.variation.restrict W.val).withDensityᵥ σ := by
    have : IsFiniteMeasure (D.variation.restrict W.val) := by
      rw [D.variation_restrict]
      exact D.property.1 W
    ext1 A hA
    rw [hd W A hA,withDensityᵥ_apply (BV.unitInt hm (ae_restrict_of_ae hn)) hA,
      Measure.restrict_restrict hA,← integral_neg]
    exact integral_congr_ae ((ae_restrict_of_ae ha.ae_eq_mk).mono fun y hy => congrArg Neg.neg hy)
  let f := BV.testOf ho hX
  obtain ⟨U,hU,hs,hc⟩ :=
    exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
  let W : RCOpen Ω := ⟨U,hU,hc⟩
  have h := hD.2 X hX W (by rw [← BV.suppEq ho]; exact hs)
  change (∫ᵛ x, f.val x ∂[innerSL ℝ; D.val W]) = _ at h
  rw [BV.polarPair hm hn he f.val W hs,distributionalGradient,BV.action_eq _ hX.2.2] at h
  apply neg_injective
  rw [← h,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha.ae_eq_mk] with y hy
  change ⟪X y.val,-ha.mk ν y⟫ = -⟪X y.val,ν y⟫
  rw [hy,inner_neg_right]

lemma axialTest {U : Set (E 1)} {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    IsBVTest U (fun x => φ x • coord.symm 1) := by
  refine ⟨hφ.smul contDiff_const,hc.smul_right (f' := fun _ => coord.symm 1),?_⟩
  apply Subset.trans _ hs
  apply closure_mono
  intro x hx
  exact fun he => hx (by simp [he])

lemma divAxial {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E 1) :
    divergence (fun z => φ z • coord.symm 1) x = axial φ x := by
  rw [divergence,((hφ.differentiable one_ne_zero x).hasFDerivAt.smul_const
    (coord.symm 1)).fderiv]
  exact LinearMap.trace_smulRight (fderiv ℝ φ x).toLinearMap (coord.symm 1)

lemma charPair (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν)
    {a b : ℝ} (hsub : coord ⁻¹' Ioo a b ⊆ Ω)
    {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ coord ⁻¹' Ioo a b) :
    (∫ x, axial φ x * characteristic s x) = ∫ y, φ y.val * piece Ω ν a b y ∂μ := by
  have he := polarAction ho hp (axialTest hφ hc (hs.trans hsub))
  unfold BV.action at he
  simp_rw [divAxial hφ,mul_comm (characteristic s _)] at he
  refine he.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [real_inner_smul_left,← coord.inner_map_map (coord.symm 1) (ν y),coord.apply_symm_apply]
  by_cases hy : coord y.val ∈ Ioo a b
  · rw [piece,indicator_of_mem (show y ∈ {z : Ω | coord z.val ∈ Ioo a b} from hy),Real.inner_apply,one_mul]; rfl
  · have hz := image_eq_zero_of_notMem_tsupport (show y.val ∉ tsupport φ from fun h => hy (hs h))
    simp [hz]

lemma pieceInt [IsLocallyFiniteMeasure μ] (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν)
    {a b : ℝ} (hsub : coord ⁻¹' Icc a b ⊆ Ω) :
    Integrable (piece Ω ν a b) μ := by
  let K := coord ⁻¹' Icc a b
  have hk : IsCompact K := by
    rw [show K = coord.symm '' Icc a b by
      ext x
      exact ⟨fun h => ⟨coord x,h,coord.symm_apply_apply x⟩,by
        rintro ⟨t,ht,rfl⟩; simpa [K] using ht⟩]
    exact isCompact_Icc.image coord.symm.continuous
  have hkc : IsCompact (Subtype.val ⁻¹' K : Set Ω) := by
    rw [ho.isOpenEmbedding_subtypeVal.toIsEmbedding.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_right.mpr hsub]
    exact hk
  let U := {y : Ω | coord y.val ∈ Ioo a b}
  have hu : MeasurableSet U :=
    (coord.continuous.measurable.comp measurable_subtype_coe) measurableSet_Ioo
  have : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt
      (measure_mono (show U ⊆ (Subtype.val ⁻¹' K : Set Ω) from
        fun _ hy => Ioo_subset_Icc_self hy)) hkc.measure_lt_top).ne
  rw [piece,integrable_indicator_iff hu]
  apply (integrable_const (1 : ℝ)).mono'
  · exact (coord.continuous.measurable.comp_aemeasurable
      hp.1.restrict).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae hp.2.1] with y hy
    exact ((coord.norm_map (ν y)).trans hy).le

lemma testPair {U : Set (E 1)} {u : E 1 → ℝ} (hu : L1Loc U u)
    {φ : E 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    Integrable (fun x => axial φ x * u x) ∧
    (∫ x in U, axial φ x * u x) = ∫ x, axial φ x * u x := by
  have ht := axialTest hφ hc hs
  have hi := BV.intTest hu ht
  have he := BV.action_eq u ht.2.2
  unfold BV.action at he
  simp_rw [divAxial hφ,mul_comm (u _)] at hi he
  exact ⟨hi,he⟩

open Smoothing

lemma localFormula (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) : LocalFormula s μ ν := by
  have := ho.locallyCompactSpace
  have : IsLocallyFiniteMeasure μ := by
    obtain ⟨_,_,D,_,rfl,_⟩ := hp
    exact D.variation_radon.2.1
  intro a b hsub
  let U := coord ⁻¹' Ioo a b
  let g := piece Ω ν a b
  have hg : Integrable g μ := pieceInt ho hp hsub
  refine ⟨hg,?_⟩
  have hU : IsOpen U := isOpen_Ioo.preimage coord.continuous
  have hconn : IsPreconnected U := by
    rw [show U = coord.symm '' Ioo a b by
      ext x
      exact ⟨fun h => ⟨coord x,h,coord.symm_apply_apply x⟩,by
        rintro ⟨t,ht,rfl⟩; simpa [U] using ht⟩]
    exact isPreconnected_Ioo.image _ coord.symm.continuous.continuousOn
  have hinc : U ⊆ Ω := fun _ hy => hsub (Ioo_subset_Icc_self hy)
  let w := fun x => characteristic s x + cumulative μ g x
  have hi : L1Loc U (characteristic s) := fun K hk hK => hs.2.2.1 K hk (hK.trans hinc)
  have hj : L1Loc U (cumulative μ g) := fun K hk _ => cumulInt hg K hk
  have hw : LocallyIntegrableOn w U := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    exact fun K hK hk => (hi K hk hK).add (hj K hk hK)
  have hz (v : E 1) : weak U [v] (byFunction U w) 0 := by
    intro φ hφ hc hts
    have hd : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    obtain ⟨hi',he⟩ := testPair hi hd hc hts
    obtain ⟨hj',he'⟩ := testPair hj hd hc hts
    have hz : (∫ x in U, axial φ x * w x) = 0 := by
      simp only [w,mul_add]
      rw [integral_add hi'.integrableOn hj'.integrableOn,he,he',
        charPair ho hp hinc hd hc hts,cumulPair hg hd hc]
      exact add_neg_cancel _
    have hv (x : E 1) : fderiv ℝ φ x v = coord v * axial φ x := by
      have h : coord v • coord.symm 1 = v := coord.injective (by simp)
      exact (congrArg (fderiv ℝ φ x) h.symm).trans (map_smul _ _ _)
    simp only [byFunction,Pi.zero_apply,List.length_singleton,pow_one,diff,smul_eq_mul,hv]
    simp_rw [mul_assoc,integral_const_mul,hz,mul_zero]
  obtain ⟨c,he⟩ := constantFunction U w hU hconn hw hz
  refine ⟨c,?_⟩
  filter_upwards [coord.symm.measurePreserving.quasiMeasurePreserving.ae
    ((ae_restrict_iff' hU.measurableSet).mp he)] with t ht ht'
  have h := ht (by simpa [U] using ht')
  unfold w cumulative at h
  rw [coord.apply_symm_apply] at h
  exact sub_eq_iff_eq_add.mpr h.symm

end Jumps

theorem bvJumps : bvJumpsSpec := by
  apply Jumps.finish
  intro Ω s ho hs μ ν hp
  exact Jumps.localFormula ho hs hp

end A056

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatRelaxation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MeanFlatExtension
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace UniformSpace
open scoped ENNReal
namespace A056.Flat

section
variable {X Y Ω D : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace Ω]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {μ : Measure Ω} {L : ℝ≥0∞}

private lemma rapid {x : X} {p : ℕ → X} {ε : ℕ → ℝ≥0∞}
    (h : (∑' i, ε i) < ∞) (hp : ∀ i, edist (p i) x ≤ ε i) :
    Tendsto p atTop (𝓝 x) ∧ (∑' i, edist (p i) (p (i+1))) < ∞ := by
  constructor
  · apply EMetric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne).eventually
      (gt_mem_nhds hr)] with i hi using (hp i).trans_lt hi
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun i => ε i + ε (i+1)) ?_) ?_
    · intro i
      exact (edist_triangle _ x _).trans (add_le_add (hp i) (by rw [edist_comm]; exact hp _))
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨h,
      (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective ε).trans_lt h⟩

private lemma approximate (e : D → X) (s : Set D) (x : X) (hx : x ∈ closure (e '' s)) :
    ∃ p : ℕ → D, (∀ i, p i ∈ s) ∧ Tendsto (fun i => e (p i)) atTop (𝓝 x) ∧
      (∑' i, edist (e (p i)) (e (p (i+1)))) < ∞ := by
  obtain ⟨ε, he, hs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  have a (i : ℕ) : ∃ d ∈ s, edist (e d) x ≤ ε i := by
    obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := EMetric.mem_closure_iff.mp hx _ (ENNReal.coe_pos.mpr (he i))
    exact ⟨d, hd, (edist_comm ..).le.trans h.le⟩
  choose p hp h using a
  exact ⟨p, hp, rapid hs h⟩

private lemma limitExists [CompleteSpace Y] {f : ℕ → Ω → Y}
    (hf : ∀ i, Measurable (f i)) {d : ℕ → ℝ≥0∞} (hd : (∑' i, d i) < ∞)
    (hL : L < ∞)
    (h : ∀ i, (∫⁻ v, edist (f i v) (f (i+1) v) ∂μ) ≤ L * d i) :
    ∃ g, Measurable g ∧ ∀ᵐ v ∂μ, Tendsto (fun i => f i v) atTop (𝓝 (g v)) := by
  let u (i : ℕ) (v : Ω) := edist (f i v) (f (i+1) v)
  have hu (i) : Measurable (u i) := (hf i).edist (hf _)
  have ht : (∫⁻ v, ∑' i, u i v ∂μ) < ∞ := by
    rw [lintegral_tsum (fun i => (hu i).aemeasurable)]
    refine (ENNReal.tsum_le_tsum h).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hL.ne hd.ne)
  obtain ⟨g, hg, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (μ := μ) (fun i => (hf i).aestronglyMeasurable)
    ((ae_lt_top (Measurable.tsum hu) ht.ne).mono fun v hv =>
      cauchySeq_tendsto_of_complete
        (cauchySeq_of_edist_le_of_tsum_ne_top (fun i => u i v) (fun _ => le_rfl) hv.ne))
  exact ⟨g, hg.measurable, hlim⟩

private lemma compareLimits {p q : ℕ → X} {x y : X}
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y))
    {f g : ℕ → Ω → Y} {a b : Ω → Y}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (ha : ∀ᵐ v ∂μ, Tendsto (fun i => f i v) atTop (𝓝 (a v)))
    (hb : ∀ᵐ v ∂μ, Tendsto (fun i => g i v) atTop (𝓝 (b v)))
    (hL : L < ∞) (h : ∀ i, (∫⁻ v, edist (f i v) (g i v) ∂μ) ≤ L * edist (p i) (q i)) :
    (∫⁻ v, edist (a v) (b v) ∂μ) ≤ L * edist x y := by
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le
    (u := atTop) (fun i => (hf i).edist (hg i))).trans ?_)
  · filter_upwards [ha, hb] with v hv hw using (hv.edist hw).liminf_eq.symm.le
  exact (liminf_le_liminf (Eventually.of_forall h)).trans_eq
    (ENNReal.Tendsto.const_mul (hp.edist hq) (Or.inr hL.ne)).liminf_eq
end

attribute [local instance] group uniform topology compatible
variable {N : ℕ} {m k : ℤ}

private lemma flatDist (A B : Chain N m) : edist A B = norm (A-B) := by
  rw [edist_dist, dist_eq_norm_sub]; rfl

private lemma boxDense (K : Set (E N)) (A : Chain N m) (h : A ∈ inSet K m) :
    A ∈ closure (embed '' {P : PolyhedralChain N m | P.val ∈ polyhedralIn K m}) := by
  let H : AddSubgroup (Chain N m) :=
    { carrier := embed '' {P : PolyhedralChain N m | P.val ∈ polyhedralIn K m}
      zero_mem' := ⟨0, (polyhedralIn K m).zero_mem, Completion.coe_zero⟩
      add_mem' := by
        rintro _ _ ⟨P, hp, rfl⟩ ⟨Q, hq, rfl⟩
        exact ⟨P+Q, (polyhedralIn K m).add_mem hp hq, Completion.coe_add P Q⟩
      neg_mem' := by
        rintro _ ⟨P, hp, rfl⟩
        exact ⟨-P, (polyhedralIn K m).neg_mem hp, Completion.coe_neg P⟩ }
  have ht : AddSubgroup.closure {B : Chain N m | ∃ P : PolyhedralChain N m,
      P.val ∈ polyhedralIn K m ∧ embed P = B} ≤ H :=
    (AddSubgroup.closure_le H).mpr (fun _ hB => hB)
  exact closure_mono (show _ ⊆ (H : Set _) from ht) h

private lemma transferMass [MeasurableSpace (Chain N k)] [BorelSpace (Chain N k)]
    {μ : Measure (E N)} {R : PolyhedralChain N m → E N → Chain N k}
    {F : Chain N m → E N → Chain N k}
    (hm : ∀ P, Measurable (R P))
    (hlim : ∀ A (P : ℕ → PolyhedralChain N m),
      Tendsto (fun i => embed (P i)) atTop (𝓝 A) →
      (∑' i, edist (embed (P i)) (embed (P (i+1)))) < ∞ →
      ∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (F A v)))
    (C : ℝ≥0∞) (hc : 0 < C) (hc' : C < ∞)
    (hb : ∀ P, (∫⁻ v, mass (R P v) ∂μ) ≤ C * polyhedralMass P) (A : Chain N m) :
    (∫⁻ v, mass (F A v) ∂μ) ≤ C * mass A := by
  rcases eq_or_ne (mass A) ∞ with ha|ha
  · rw [ha, ENNReal.mul_top hc.ne']; exact le_top
  obtain ⟨ε, he, hs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose P hp hq _ using fun i => exists_approx A (lt_top_iff_ne_top.mpr ha) _ (ENNReal.coe_pos.mpr (he i))
  obtain ⟨ht, hd⟩ := rapid (p := fun i => embed (P i)) (x := A) hs
    (fun i => (flatDist _ _).le.trans (hp i).le)
  have hl := hlim A P ht hd
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le
    (u := atTop) (fun i => mass_lsc.measurable.comp (hm (P i)))).trans ?_)
  · filter_upwards [hl] with v hv
    exact (mass_lsc.le_liminf _).trans ((liminf_le_liminf_of_le hv).trans_eq
      (liminf_comp mass (fun i => R (P i) v) atTop).symm)
  · refine (liminf_le_liminf (Eventually.of_forall fun i =>
      (hb (P i)).trans (mul_le_mul_of_nonneg_left (hq i).le bot_le))).trans_eq ?_
    have ht' := tendsto_const_nhds (x := mass A) |>.add
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne)
    rw [add_zero] at ht'
    exact (ENNReal.Tendsto.const_mul ht' (Or.inr hc'.ne)).liminf_eq

theorem meanFlatExtension : Spec.meanFlatExtension := by
  refine ⟨metricLaws, ?_⟩
  intro N m k δ _ hsep μ
  let _ := borel (Chain N k)
  have : BorelSpace (Chain N k) := ⟨rfl⟩
  have := UniformSpace.secondCountable_of_separable (Chain N k)
  intro R L hL hm hadd hb
  have bound (P Q : PolyhedralChain N m) :
      (∫⁻ v, edist (R P v) (R Q v) ∂μ) ≤ L * edist (embed P) (embed Q) := by
    rw [flatDist, show embed P - embed Q = embed (P-Q) from (Completion.coe_sub P Q).symm,
      norm_embed]
    refine le_trans (lintegral_mono_ae ?_) (hb (P-Q))
    filter_upwards [hadd (P-Q) Q] with v hv
    rw [sub_add_cancel] at hv
    rw [flatDist, hv, add_sub_cancel_right]
  have build (P : ℕ → PolyhedralChain N m)
      (hd : (∑' i, edist (embed (P i)) (embed (P (i+1)))) < ∞) :
      ∃ g, Measurable g ∧ ∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (g v)) :=
    limitExists (fun i => hm (P i)) hd hL (fun i => bound _ _)
  have dense (A : Chain N m) : A ∈ closure (embed '' (Set.univ : Set (PolyhedralChain N m))) := by
    rw [Set.image_univ]
    exact Completion.denseRange_coe A
  choose p _ hp hd using fun A => approximate embed _ A (dense A)
  choose F hF hf using fun A => build (p A) (hd A)
  have unique (A : Chain N m) (P : ℕ → PolyhedralChain N m)
      (ht : Tendsto (fun i => embed (P i)) atTop (𝓝 A)) (g : E N → Chain N k)
      (hg : ∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (g v))) :
      g =ᵐ[μ] F A := by
    have h := compareLimits ht (hp A) (fun i => hm (P i)) (fun i => hm (p A i))
      hg (hf A) hL (fun i => bound _ _)
    rw [edist_self, mul_zero] at h
    have mg := aemeasurable_of_tendsto_metrizable_ae' (fun i => (hm (P i)).aemeasurable) hg
    exact ((lintegral_eq_zero_iff' (mg.edist (hF A).aemeasurable)).mp
      (le_antisymm h bot_le)).mono fun _ h0 => edist_eq_zero.mp h0
  have ext (P : PolyhedralChain N m) : F (embed P) =ᵐ[μ] R P :=
    (unique _ (fun _ => P) tendsto_const_nhds _ (Eventually.of_forall fun _ =>
      tendsto_const_nhds)).symm
  have lip (A B : Chain N m) : (∫⁻ v, edist (F A v) (F B v) ∂μ) ≤ L * edist A B :=
    compareLimits (hp A) (hp B) (fun i => hm (p A i)) (fun i => hm (p B i))
      (hf A) (hf B) hL (fun i => bound _ _)
  have conv (A : Chain N m) (P : ℕ → PolyhedralChain N m)
      (ht : Tendsto (fun i => embed (P i)) atTop (𝓝 A))
      (hs : (∑' i, edist (embed (P i)) (embed (P (i+1)))) < ∞) :
      ∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (F A v)) := by
    obtain ⟨g, _, hg⟩ := build P hs
    filter_upwards [hg, unique A P ht g hg] with v hv he using he ▸ hv
  refine ⟨F, hF, ext, ?_, lip, ?_, transferMass hm conv, ?_⟩
  · intro A B
    have hsum : Tendsto (fun i => embed (p A i + p B i)) atTop (𝓝 (A+B)) := by
      simp only [embed, Completion.coe_add]
      exact (hp A).add (hp B)
    apply EventuallyEq.symm
    apply unique _ _ hsum
    filter_upwards [hf A, hf B, ae_all_iff.mpr (fun i => hadd (p A i) (p B i))] with v ha hb' hv
    simp only [hv]
    exact ha.add hb'
  · intro A P ht
    refine ⟨?_, conv A P ht, unique A P ht⟩
    have hz := ENNReal.Tendsto.const_mul (ht.edist (tendsto_const_nhds (x := A))) (Or.inr hL.ne)
    rw [edist_self, mul_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => bot_le) (fun i => ?_)
    refine le_trans (lintegral_mono_ae ?_) (lip (embed (P i)) A)
    filter_upwards [ext (P i)] with v hv using (congrArg (edist · (F A v)) hv.symm).le
  · intro K S hS hR A hA
    obtain ⟨P, hP, ht, hs⟩ := approximate embed _ A (boxDense K A hA)
    filter_upwards [conv A P ht hs, ae_all_iff.mpr (fun i => hR (P i) (hP i))] with v hv hw
    exact hS.mem_of_tendsto hv (Eventually.of_forall hw)

end A056.Flat

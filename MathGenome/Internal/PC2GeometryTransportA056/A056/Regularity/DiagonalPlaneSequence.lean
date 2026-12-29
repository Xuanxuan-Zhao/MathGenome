import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiagonalPlaneSequence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiablePush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal CompactlySupported
namespace A056.DiagonalPlane
open A056.WeightPortmanteau
open private upper bundleCompact from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

abbrev diagFilter : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

instance : NeBot diagFilter := by
  rw [← frequently_true_iff_neBot, diagFilter, frequently_curry_iff]
  simp
  infer_instance

lemma choosePair {Y : Type} (f : ℕ × ℕ → Y) (l : Filter Y)
    [l.IsCountablyGenerated] (h : Tendsto f diagFilter l) :
    ∃ u : ℕ → ℕ × ℕ, StrictMono (fun n => (u n).1) ∧
      StrictMono (fun n => (u n).2) ∧ Tendsto (f ∘ u) atTop l := by
  have hle : diagFilter ≤ comap f l ⊓ ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) :=
    le_inf (tendsto_iff_comap.mp h) curry_le_prod
  have := neBot_of_le hle
  obtain ⟨v,hv⟩ := exists_seq_tendsto (comap f l ⊓ ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)))
  obtain ⟨hf,hp⟩ := tendsto_inf.mp hv
  obtain ⟨s,hs,hs'⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hp)
  obtain ⟨t,ht,ht'⟩ := strictMono_subseq_of_tendsto_atTop
    ((tendsto_snd.comp hp).comp hs.tendsto_atTop)
  exact ⟨v ∘ s ∘ t, hs'.comp ht, ht',
    ((tendsto_comap_iff.mp hf).comp hs.tendsto_atTop).comp ht.tendsto_atTop⟩

section Dense
variable {X : Type} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

lemma tests (X : Type) [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ d : ℕ × ℕ → C_c(X, ℝ), ∀ f : C_c(X, ℝ), ∃ b, ∀ δ : ℝ, 0 < δ →
      ∃ i, ∀ x, |f x - d i x| ≤ δ * d b x := by
  let K := CompactExhaustion.choice X
  have cut (n : ℕ) : ∃ g : C(X, ℝ), EqOn g (fun _ => 1) (K n) ∧
      HasCompactSupport g ∧ ∀ x, 0 ≤ g x := by
    obtain ⟨g,hg,hc,_,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (K.isCompact n) isOpen_univ (subset_univ _)
    exact ⟨g,hg,hc,fun x => (hb x).1⟩
  choose g hg hc hb using cut
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  let d : ℕ × ℕ → C_c(X, ℝ) := fun p =>
    ⟨g p.1 * Nat.casesOn p.2 (1 : C(X, ℝ)) u, (hc p.1).mul_right⟩
  refine ⟨d,fun f => ?_⟩
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  refine ⟨(n,0),fun δ hδ => ?_⟩
  let S := tsupport (g n)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (hc n).isCompact
  obtain ⟨i,hi⟩ := hu.exists_mem_open ((isOpen_ball (x := f.toContinuousMap.restrict S)
    (ε := δ)).preimage (ContinuousMap.continuous_restrict S))
    ⟨f.toContinuousMap,mem_ball_self hδ⟩
  refine ⟨(n,i+1),fun x => ?_⟩
  change |f x - g n x * u i x| ≤ δ * (g n x * 1)
  have he : g n x * f x = f x := by
    by_cases hf : f x = 0
    · simp [hf]
    rw [show g n x = 1 from hg n (hn (subset_tsupport f hf)),one_mul]
  rw [← he, ← mul_sub, abs_mul, abs_of_nonneg (hb n x), mul_one, mul_comm δ]
  by_cases hx : x ∈ S
  · apply mul_le_mul_of_nonneg_left _ (hb n x)
    have ht : dist ((u i).restrict S) (f.toContinuousMap.restrict S) < δ := hi
    have hh := (ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap.restrict S)
      (g := (u i).restrict S) (⟨x,hx⟩ : S)).trans ((dist_comm _ _).trans_le ht.le)
    rwa [Real.dist_eq] at hh
  · simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (g n) from hx)]

lemma extract (F : ℕ × ℕ → C_c(X, ℝ) → ℝ) (L : C_c(X, ℝ) → ℝ)
    (A : ℕ × ℕ → ℕ → ℝ≥0∞)
    (hF : ∀ f, Tendsto (fun p => F p f) diagFilter (𝓝 (L f)))
    (hA : ∀ k, Tendsto (fun p => A p k) diagFilter (𝓝 0))
    (hb : ∀ f g b : C_c(X, ℝ), ∀ δ : ℝ, (∀ x, |f x - g x| ≤ δ * b x) →
      ∀ᶠ n in atTop, ∀ j, |F (n,j) f - F (n,j) g| ≤ δ * F (n,j) b) :
    ∃ u : ℕ → ℕ × ℕ, StrictMono (fun n => (u n).1) ∧ StrictMono (fun n => (u n).2) ∧
      (∀ f, Tendsto (fun n => F (u n) f) atTop (𝓝 (L f))) ∧
      ∀ k, Tendsto (fun n => A (u n) k) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := tests X
  obtain ⟨u,hu,hj,ht⟩ := choosePair (fun p => (F p ∘ d, A p))
    (𝓝 (L ∘ d, (0 : ℕ → ℝ≥0∞)))
    ((tendsto_pi_nhds.mpr fun i => hF (d i)).prodMk_nhds (tendsto_pi_nhds.mpr hA))
  have hd' (i) : Tendsto (fun n => F (u n) (d i)) atTop (𝓝 (L (d i))) :=
    tendsto_pi_nhds.mp ht.fst_nhds i
  refine ⟨u,hu,hj,?_,tendsto_pi_nhds.mp ht.snd_nhds⟩
  intro f
  obtain ⟨b,hb'⟩ := hd f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * L (d b) < ε / 3 := by
    have h : Tendsto (fun t : ℝ => t * L (d b)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (L (d b))
    exact (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) (h.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  obtain ⟨i,hi⟩ := hb' δ hδ
  have hh := hb _ _ _ _ hi
  have hl : |L f - L (d i)| ≤ δ * L (d b) :=
    le_of_tendsto_of_tendsto ((hF f).sub (hF (d i))).abs ((hF (d b)).const_mul δ)
      (eventually_curry_iff.mpr (hh.mono fun n h => Eventually.of_forall h))
  filter_upwards [hu.tendsto_atTop.eventually hh, ((hd' b).const_mul δ).eventually
    (gt_mem_nhds hsmall), Metric.tendsto_nhds.mp (hd' i) (ε/3) (by positivity)] with n hn hn' hn''
  have h1 := hn (u n).2
  rw [Real.dist_eq] at hn'' ⊢
  change |F (u n) f - F (u n) (d i)| ≤ δ * F (u n) (d b) at h1
  change δ * F (u n) (d b) < ε / 3 at hn'
  rw [abs_lt] at hn'' ⊢
  rw [abs_le] at hl h1
  constructor <;> linarith
end Dense

variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m}
  {r : ℕ → ℝ} {a : U}

lemma compactSmall [LocallyCompactSpace U] (a : U) (ht : Tendsto r atTop (𝓝[>] 0)) (R : ℝ) :
    ∀ᶠ n in atTop, IsCompact (closedBall a (r n * R)) := by
  obtain ⟨K,hk,hn⟩ := exists_compact_mem_nhds a
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hn
  have h0 : Tendsto (fun n => r n * R) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp ht).1.mul_const R
  filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn
  exact hk.of_isClosed_subset isClosed_closedBall ((closedBall_subset_ball hn).trans h)

abbrev Test (N m : ℕ) := C_c(E N × G N m, ℝ)

def pull (a : U) (s : ℝ) (f : Test N m) (z : GrassmannBundle U m) :=
  f (η a.val s z.1.val,z.2)

lemma pulls (a : U) (hu : IsOpen U) (hr : ∀ n, 0 < r n)
    (ht : Tendsto r atTop (𝓝[>] 0)) (f : Test N m) :
    ∀ᶠ n in atTop, Continuous (pull a (r n) f) ∧ HasCompactSupport (pull a (r n) f) := by
  have := hu.locallyCompactSpace
  have := plane_compact N m
  obtain ⟨R,_,hR⟩ := VarifoldTheory.test_radius (x := a.val) f
  filter_upwards [compactSmall a ht R] with n hn
  refine ⟨f.continuous.comp ?_,?_⟩
  · unfold η
    fun_prop
  · apply (bundleCompact (m := m) hn).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (bundleCompact (m := m) hn).isClosed
    intro z hz
    exact ball_subset_closedBall (show z.1 ∈ ball a (r n * R) from
      by_contra fun h => hz (hR _ (hr n) _ h _))

def eval (a : U) (s : ℝ) (V : Varifold U m) (f : Test N m) :=
  (s ^ m)⁻¹ * ∫ z, pull a s f z ∂V.val

lemma eval_eq (a : U) (s : ℝ) (hs : 0 < s) (h : V.IsIntegral ∨ V.IsRectifiable)
    (f : Test N m) :
    eval a s V f = ∫ z, f (z.1.val,z.2) ∂V.rescale a.val s hs := by
  have h' : V.IsRectifiable := by
    rcases h with ⟨M,w,T,h,_⟩ | h
    · exact ⟨M,w,T,h⟩
    exact h
  obtain ⟨M,w,T,h⟩ := h'
  have hc : Continuous (η a.val s) := by unfold η; fun_prop
  rw [VarifoldTheory.rescale_integral h f _ _ hs, ← VarifoldTheory.graph_integral h
    (fun y S => f (η a.val s y,S))
    (f.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)).measurable]
  rfl

lemma evalBound (a : U) (v : ℕ → Varifold U m) (hr : ∀ n, 0 < r n)
    (ht : Tendsto r atTop (𝓝[>] 0)) (f g b : Test N m) (δ : ℝ)
    (h : ∀ x, |f x - g x| ≤ δ * b x) :
    ∀ᶠ n in atTop, ∀ j, |eval a (r n) (v j) f - eval a (r n) (v j) g| ≤
      δ * eval a (r n) (v j) b := by
  have hu := (v 0).property.1
  filter_upwards [pulls a hu hr ht f,pulls a hu hr ht g,pulls a hu hr ht b]
    with n hf hg hb
  intro j
  have := (v j).property.2.2.2.1
  have hi (q : Test N m) (hq : Continuous (pull a (r n) q) ∧ HasCompactSupport (pull a (r n) q)) :=
    hq.1.integrable_of_hasCompactSupport (μ := (v j).val) hq.2
  unfold eval
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (hr n) m)), mul_left_comm δ,
    ← integral_sub (hi f hf) (hi g hg), ← integral_const_mul, ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (hr n).le m))
  apply norm_integral_le_of_norm_le ((hi b hb).const_mul δ)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact h _

lemma covering (U : Set (E N)) : HasBesicovitchCovering U := by
  obtain ⟨k,t,ht,h⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E N)
  exact ⟨k,t,ht,⟨fun s => h.false ⟨fun i => (s.c i).val,s.r,s.rpos,s.h,s.hlast,s.inter⟩⟩⟩

def factor (m : ℕ) (s : ℝ) := ENNReal.ofReal (s⁻¹ ^ m * s)

lemma factor_cancel (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    factor m s * (ω m * ENNReal.ofReal (s * R) ^ m) =
      ENNReal.ofReal s * (ω m * ENNReal.ofReal R ^ m) := by
  rw [factor, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos hs, ← ENNReal.inv_pow, ENNReal.ofReal_mul hs.le, mul_pow]
  have he := ENNReal.inv_mul_cancel (pow_ne_zero m (ENNReal.ofReal_pos.mpr hs).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc
    _ = ((ENNReal.ofReal s ^ m)⁻¹ * ENNReal.ofReal s ^ m) *
        (ENNReal.ofReal s * (ω m * ENNReal.ofReal R ^ m)) := by ac_rfl
    _ = _ := by rw [he,one_mul]

lemma scaledMass {c : ℝ} (hd : V.HasTheta a.val (ENNReal.ofReal c))
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => factor m (r n) * V.weight (ball a (r n * R))) atTop (𝓝 0) := by
  have h1 := (show hasDensity m V.ambientWeight a.val (ENNReal.ofReal c) from hd).comp
    ((VarifoldTheory.scale_radius hR).comp ht)
  have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_iff.mp ht).1)
    (Or.inr (ENNReal.mul_ne_top (ω_lt_top m).ne
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) :
        ENNReal.ofReal 0 ≠ 0 ∨ ω m * ENNReal.ofReal R ^ m ≠ ∞)
  rw [ENNReal.ofReal_zero,zero_mul] at h2
  have h3 := ENNReal.Tendsto.mul h2 (.inr ENNReal.ofReal_ne_top) h1 (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h3
  apply h3.congr
  intro n
  simp only [Function.comp_apply,densityRatio]
  rw [← factor_cancel _ _ (hr n) hR, mul_assoc, mul_comm (ω m * _),
    ENNReal.div_mul_cancel, Varifold.ambientWeight,
    Measure.map_apply measurable_subtype_coe measurableSet_ball]
  · rfl
  · exact mul_ne_zero (ω_pos m).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr
      (mul_pos (hr n) hR)).ne')
  · exact ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma scaledVar {c : ℝ} (hd : V.HasTheta a.val (ENNReal.ofReal c))
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0))
    (ν : Measure U) (ha : a ∈ V.weight.support)
    (hdv : Tendsto (fun s => ν (closedBall a s) / V.weight (closedBall a s))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv V.weight a))) (hf : ν.rnDeriv V.weight a < ∞)
    [IsLocallyFiniteMeasure V.weight] {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => factor m (r n) * ν (closedBall a (r n * R))) atTop (𝓝 0) := by
  have := V.property.1.locallyCompactSpace
  have h1 := hdv.comp ((VarifoldTheory.scale_radius hR).comp ht)
  have h2 := scaledMass hd hr ht (lt_trans hR (lt_add_one R))
  have h3 := ENNReal.Tendsto.mul h1 (.inr ENNReal.zero_ne_top) h2 (.inr hf.ne)
  rw [mul_zero] at h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [compactSmall a ht R] with n hn
  have hp := (Measure.mem_support_iff_forall a).mp ha _
    (closedBall_mem_nhds a (mul_pos (hr n) hR))
  simp only [Function.comp_apply]
  rw [mul_left_comm _ (factor m (r n))]
  apply mul_le_mul_right
  conv_lhs => rw [← ENNReal.div_mul_cancel hp.ne' hn.measure_lt_top.ne
    (b := ν (closedBall a (r n * R)))]
  exact mul_le_mul_right (measure_mono (closedBall_subset_ball
    (mul_lt_mul_of_pos_left (lt_add_one R) (hr n)))) _

lemma variationLimit (σ : ℕ → Measure U) (ν : Measure U)
    [LocallyCompactSpace U] [IsLocallyFiniteMeasure ν] [∀ j, IsLocallyFiniteMeasure (σ j)]
    (hv : VaguelyConverges atTop σ ν) (ht : Tendsto r atTop (𝓝[>] 0)) (R : ℝ)
    (hl : Tendsto (fun n => factor m (r n) * ν (closedBall a (r n * R))) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => factor m (r p.1) * σ p.2 (closedBall a (r p.1 * R)))
      diagFilter (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  apply eventually_curry_iff.mpr
  filter_upwards [compactSmall a ht R,hl.eventually (gt_mem_nhds he)] with n hn hn'
  let K := closedBall a (r n * R)
  let c := factor m (r n)
  have hu : limsup (fun j => σ j K) atTop ≤ ν K :=
    upper (fun _ hk => Eventually.of_forall fun _ => hk.measure_lt_top) hv hn
      (fun _ => K) (fun _ _ h => Eventually.of_forall fun _ => h)
  have hc : limsup (fun _ : ℕ => c) atTop = c := tendsto_const_nhds.limsup_eq
  have h1 := ENNReal.limsup_mul_le' (u := fun _ : ℕ => c) (v := fun j => σ j K)
    (f := atTop) (.inr (hu.trans_lt hn.measure_lt_top).ne)
    (.inl (hc.trans_ne (show c ≠ ∞ from ENNReal.ofReal_ne_top)))
  rw [hc] at h1
  exact (eventually_lt_of_limsup_lt (h1.trans_lt
    (lt_of_le_of_lt (mul_le_mul_right hu c) hn'))).mono fun _ h => h.le

open Rescaling in
set_option maxHeartbeats 1600000 in
lemma transport (V : Varifold U m) (a : U) (s : ℝ) (hs : 0 < s)
    (hm : 1 ≤ m) (hi : V.IsIntegral) (σ : Measure U) (hσ : V.HasFirstVariationNorm σ) :
    ∃ (B : Varifold (η a.val s '' U) m) (τ : Measure ↥(η a.val s '' U)),
      B.val = V.rescale a.val s hs ∧ B.IsIntegral ∧ B.HasFirstVariationNorm τ ∧
      ∀ R : ℝ, τ (Subtype.val ⁻¹' ball (0 : E N) R) ≤
        factor m s * σ (closedBall a (s * R)) := by
  obtain ⟨M,w,T,h,_⟩ := id hi
  obtain ⟨B,hB,_,_,hiB⟩ := RectifiablePush.push hm h (V.rescaleDiffeo a.val s hs)
  obtain ⟨ν,hν,rfl⟩ := hσ
  let Q := LinearIsometryEquiv.refl ℝ (E N)
  let D := η a.val s '' U
  let j : D → U := fun y => ⟨s • y.val + a.val,
    (V.rescaleDiffeo a.val s hs).property.2.2.2.1 y.property⟩
  have hD : IsOpen D := B.property.1
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    V.property.1.isOpenEmbedding_subtypeVal
    ((simHomeo a.val s Q hs).symm.isOpenEmbedding.comp hD.isOpenEmbedding_subtypeVal)
  have he : B.val = (V.push (simDiff a.val s Q hs V.property.1)).comap
      (fun z : GrassmannBundle D m => (inclusion (show D ⊆ forward a.val s Q '' U from
        Subset.rfl) z.1,z.2)) := by
    change B.val = (V.push (V.rescaleDiffeo a.val s hs)).comap (fun z => z)
    rwa [Measure.comap_id]
  have hf := transport_first a.val s Q hj ν hs V (show D ⊆ forward a.val s Q '' U
    from Subset.rfl) B he (fun _ => rfl) hν
  refine ⟨B,_,hB,hiB hi,⟨_,hf,rfl⟩,fun R => ?_⟩
  rw [scaled_var Q hj ν hD (by positivity : 0 < s⁻¹ ^ m * s),
    Measure.smul_apply,smul_eq_mul,hj.measurableEmbedding.comap_apply]
  apply mul_le_mul_right
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩
  change dist (s • y.val + a.val) a.val ≤ s * R
  change dist y.val 0 < R at hy
  rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hs.le]
  rw [dist_zero_right] at hy
  exact (mul_lt_mul_of_pos_left hy hs).le

lemma evalLimit (v : ℕ → Varifold U m) (hw : Varifold.WeaklyConverges atTop v V)
    (a : U) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0))
    (f : Test N m) (l : ℝ) (hl : Tendsto (fun n => eval a (r n) V f) atTop (𝓝 l)) :
    Tendsto (fun p : ℕ × ℕ => eval a (r p.1) (v p.2) f) diagFilter (𝓝 l) := by
  intro S hS
  obtain ⟨O,hO,ho,hlO⟩ := _root_.mem_nhds_iff.mp hS
  apply mem_curry_iff.mpr
  filter_upwards [hl (ho.mem_nhds hlO), pulls a V.property.1 hr ht f] with n hn hf
  have h := (hw ⟨⟨_,hf.1⟩,hf.2⟩).const_mul ((r n ^ m)⁻¹)
  exact (h.eventually (ho.mem_nhds hn)).mono fun _ h => hO h

set_option maxHeartbeats 2200000 in
theorem diagonal : DiagonalPlaneSpec.diagonal := by
  intro N m U V M θ T v σ ν hm hV hi hw _ hσ hν hv
  have := V.property.1.locallyCompactSpace
  have := plane_compact N m
  have := covering U
  have : IsLocallyFiniteMeasure V.weight := hV.weight_eq.symm ▸ hV.1.2.2.2.2.2.2.2
  have : IsLocallyFiniteMeasure ν := hν.2.1
  have : ∀ j, IsLocallyFiniteMeasure (σ j) := by
    intro j
    obtain ⟨ρ,_,he⟩ := hσ j
    rw [he]
    exact (LocalVectorMeasure.variation_radon ρ).2.1
  filter_upwards [VarifoldTheory.tangent hm hV, Measure.support_mem_ae (μ := V.weight),
    Besicovitch.ae_tendsto_rnDeriv ν V.weight, Measure.rnDeriv_lt_top ν V.weight]
    with a htan ha hdv hf
  obtain ⟨r,hanti,hr,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let L : Test N m → ℝ := fun f => θ a * ∫ y, f (y,T a.val)
    ∂(H m).restrict (planeSubspace (T a.val) : Set (E N))
  let F : ℕ × ℕ → Test N m → ℝ := fun p => eval a (r p.1) (v p.2)
  let A : ℕ × ℕ → ℕ → ℝ≥0∞ := fun p k =>
    factor m (r p.1) * σ p.2 (closedBall a (r p.1 * (k + 1 : ℝ)))
  have hF (f) : Tendsto (fun p => F p f) diagFilter (𝓝 (L f)) := by
    apply evalLimit v hw a hr ht
    apply ((htan.2.1 f).comp ht).congr
    intro n
    simp only [Function.comp_apply,dif_pos (hr n)]
    exact (eval_eq a _ (hr n) (.inr ⟨M,θ,T,hV⟩) f).symm
  have hA (k) : Tendsto (fun p => A p k) diagFilter (𝓝 0) :=
    variationLimit σ ν hv ht _ (scaledVar htan.1 hr ht ν ha hdv hf (by positivity))
  obtain ⟨u,hu,hj,hlim,hvar⟩ := extract F L A hF hA (evalBound a v hr ht)
  let s := fun i => r (u i).1
  let j := fun i => (u i).2
  have hs : ∀ i, 0 < s i := fun i => hr _
  choose W τ hW using fun i => transport (v (j i)) a (s i) (hs i) hm (hi _) (σ _) (hσ _)
  refine ⟨s,j,hs,W,τ,hanti.comp_strictMono hu,ht.comp hu.tendsto_atTop,hj,
    fun i => ⟨(hW i).1,(hW i).2.1,(hW i).2.2.1⟩,?_,?_⟩
  · intro f
    apply (hlim f).congr
    intro i
    rw [(hW i).1]
    exact eval_eq a _ (hs i) (.inl (hi (j i))) f
  · intro R
    obtain ⟨k,hk⟩ := exists_nat_gt R
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε he
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (hvar k) ε he] with i hi'
    exact (measure_mono (preimage_mono (ball_subset_ball (hk.trans (lt_add_one _)).le))).trans
      (((hW i).2.2.2 (k+1 : ℝ)).trans hi')

end A056.DiagonalPlane

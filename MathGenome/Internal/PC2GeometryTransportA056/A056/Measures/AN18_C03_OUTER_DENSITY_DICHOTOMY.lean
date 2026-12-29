import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_OUTER_DENSITY_DICHOTOMY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SphericalCaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace A056
noncomputable section

namespace OuterDensity
variable {d m : ℕ} {S A : Set (E d)} {ν : OuterMeasure (E d)} {μ : Measure (E d)}
  {a b : ℝ≥0∞}

private theorem cover (ha : 0 < a) (haf : a ≠ ∞)
    (lower : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r < 1/2 →
      a * ENNReal.ofReal r ^ m ≤ μ (ball z r))
    (support : ∀ B, ν B = ν (S ∩ B)) (hn : ν (closure A) = 0)
    (j : ℕ) (δ : ℝ)
    (bound : ∀ y ∈ A, ∀ r : ℝ, 0 < r → r < δ →
      ν (ball y r) ≤ j * ENNReal.ofReal r ^ m)
    {e : E d} (he : e ∈ A) {t : ℝ} (ht : t < 1/2) (hs : 10*t < δ) :
    ν (ball e t) ≤ (j * (10 : ℝ≥0∞)^m / a) * μ (ball e (2*t) \ closure A) := by
  let U := (S ∩ ball e t) \ closure A
  let r := fun z => infDist z A / 2
  have hp (z) (hz : z ∈ U) : 0 < r z :=
    half_pos ((infDist_pos_iff_notMem_closure ⟨e, he⟩).mp hz.2)
  have hr (z) (hz : z ∈ U) : r z < t := by
    have h := (infDist_le_dist_of_mem (x := z) he).trans_lt (mem_ball.mp hz.1.2)
    have := hp z hz
    unfold r at *
    linarith
  obtain ⟨V, hv, hc, hd, hcov⟩ := fiveBalls U id r t hp (fun z hz => (hr z hz).le)
  have hsub : (⋃ z ∈ V, ball z (r z)) ⊆ ball e (2*t) \ closure A := by
    refine iUnion₂_subset fun z hz x hx => ?_
    have h := hv hz
    have h1 := mem_ball.mp hx
    refine ⟨mem_ball.mpr (by linarith [dist_triangle x z e, hr z h, mem_ball.mp h.1.2]), ?_⟩
    apply notMem_of_dist_lt_infDist (x := z)
    rw [infDist_closure, dist_comm]
    unfold r at h1
    linarith [dist_nonneg (x := x) (y := z)]
  have hbig : S ∩ ball e t ⊆ closure A ∪ ⋃ z ∈ V, ball z (5*r z) := by
    intro x hx
    by_cases h : x ∈ closure A
    · exact Or.inl h
    exact Or.inr (hcov (mem_iUnion₂.mpr ⟨x, ⟨hx,h⟩, mem_ball_self (hp x ⟨hx,h⟩)⟩))
  let C := j * (10 : ℝ≥0∞)^m / a
  have each (z) (hz : z ∈ V) : ν (ball z (5*r z)) ≤ C * μ (ball z (r z)) := by
    have h := hv hz
    have p := hp z h
    have q := hr z h
    obtain ⟨y, hy, hyz⟩ := (infDist_lt_iff (x := z) (r := 5*r z) ⟨e,he⟩).mp
      (by unfold r at *; linarith)
    calc
      _ ≤ ν (ball y (10*r z)) := measure_mono (fun x hx => mem_ball.mpr
        (by linarith [mem_ball.mp hx, dist_triangle x z y]))
      _ ≤ j * ENNReal.ofReal (10*r z) ^ m := bound y hy _ (by linarith) (by linarith)
      _ = C * (a * ENNReal.ofReal (r z)^m) := by
        unfold C
        rw [← mul_assoc, ENNReal.div_mul_cancel ha.ne' haf, ENNReal.ofReal_mul (by norm_num),
          mul_pow, mul_assoc]
        norm_num
      _ ≤ _ := mul_le_mul_right (lower z h.1.1 _ p (q.trans ht)) _
  rw [support (ball e t)]
  refine (measure_mono hbig).trans ((measure_union_le _ _).trans ?_)
  rw [hn, zero_add, biUnion_eq_iUnion]
  have := hc.to_subtype
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun z : V => each z z.property)).trans ?_)
  rw [ENNReal.tsum_mul_left, ← measure_biUnion (μ := μ) (f := fun z => ball z (r z)) hc hd (fun _ _ => measurableSet_ball)]
  exact mul_le_mul_right (measure_mono hsub) _

private theorem zeroLimit [IsFiniteMeasure μ]
    (ha : 0 < a) (hab : a ≤ b) (hb : b < ∞)
    (caps : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r < 1/2 →
      a * ENNReal.ofReal r ^ m ≤ μ (ball z r) ∧ μ (ball z r) ≤ b * ENNReal.ofReal r ^ m)
    (support : ∀ B, ν B = ν (S ∩ B)) (hn : ν (closure A) = 0)
    (j : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (bound : ∀ y ∈ A, ∀ r : ℝ, 0 < r → r < δ →
      ν (ball y r) ≤ j * ENNReal.ofReal r ^ m)
    {e : E d} (he : e ∈ A) (hes : e ∈ S)
    (hd : Tendsto (fun r => μ (ball e r \ closure A) / μ (ball e r)) (𝓝[>] 0) (𝓝 0)) :
    limsup (fun t : ℝ => ν (ball e t) / ENNReal.ofReal t ^ m) (𝓝[>] 0) = 0 := by
  let C := j * (10 : ℝ≥0∞)^m / a
  let D := C * (b * 2^m)
  have hD : D ≠ ∞ := by
    have hb' := hb.ne
    have ha' := ha.ne'
    unfold D C
    finiteness
  have scale : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos (by norm_num) ht
  have hlim := ENNReal.Tendsto.mul_const (hd.comp scale) (Or.inr hD)
  rw [zero_mul] at hlim
  apply Tendsto.limsup_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ/10 by positivity))] with t (ht : 0 < t) (ht' : t < 1/4)
      (htδ : t < δ/10)
  obtain ⟨hl,hu⟩ := caps e hes (2*t) (by positivity) (by linarith)
  have hp : 0 < μ (ball e (2*t)) := lt_of_lt_of_le (by positivity) hl
  let R := μ (ball e (2*t) \ closure A) / μ (ball e (2*t))
  apply (ENNReal.div_le_iff (by positivity) (by finiteness)).mpr
  calc
    _ ≤ C * μ (ball e (2*t) \ closure A) :=
      cover ha (hab.trans_lt hb).ne (fun z hz r hr hr' => (caps z hz r hr hr').1)
        support hn j δ bound he (by linarith) (by linarith)
    _ = C * (R * μ (ball e (2*t))) := by
      unfold R
      rw [ENNReal.div_mul_cancel hp.ne' (measure_ne_top _ _)]
    _ ≤ C * (R * (b * ENNReal.ofReal (2*t)^m)) :=
      mul_le_mul_right (mul_le_mul_right hu _) _
    _ = R * D * ENNReal.ofReal t ^ m := by
      rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]
      unfold D
      ac_rfl

private theorem compact_case [IsFiniteMeasure μ]
    (ha : 0 < a) (hab : a ≤ b) (hb : b < ∞)
    (caps : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r < 1/2 →
      a * ENNReal.ofReal r ^ m ≤ μ (ball z r) ∧ μ (ball z r) ≤ b * ENNReal.ofReal r ^ m)
    (support : ∀ B, ν B = ν (S ∩ B))
    {K : Set (E d)} (hk : IsCompact K) (hks : K ⊆ S) (hn : ν K = 0) :
    ∀ᵐ e ∂μ, e ∈ K →
      limsup (fun t : ℝ => ν (ball e t) / ENNReal.ofReal t ^ m)
        (𝓝[>] 0) ∈ ({0, ∞} : Set ℝ≥0∞) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let A (j n : ℕ) := {y ∈ K | ∀ r : ℝ, 0 < r → r < δ n →
      ν (ball y r) ≤ j * ENNReal.ofReal r ^ m}
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun n =>
    ae_relative_density (μ := μ) (isClosed_closure (s := A j n)).measurableSet.nullMeasurableSet))]
    with e hd
  intro he
  rw [mem_insert_iff, mem_singleton_iff]
  refine or_iff_not_imp_right.mpr fun hf => ?_
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hf
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_lt_of_limsup_lt hj)
  obtain ⟨n,hnu⟩ := exists_nat_one_div_lt (show 0 < u from hu)
  have heA : e ∈ A j n := by
    refine ⟨he, fun r hr hr' => ?_⟩
    exact (ENNReal.div_le_iff (by positivity) (by finiteness)).mp
      (le_of_lt (hu' (show r ∈ Ioo 0 u from ⟨hr,hr'.trans hnu⟩)))
  have hsub : closure (A j n) ⊆ K := closure_minimal (fun _ h => h.1) hk.isClosed
  exact zeroLimit ha hab hb caps support (measure_mono_null hsub hn) j
    (show 0 < δ n by unfold δ; positivity) (fun _ h => h.2) heA (hks he)
    (hd j n (subset_closure heA))

private theorem by_compacts [IsFiniteMeasure μ] [Measure.Regular μ]
    {F : Set (E d)} (hf : NullMeasurableSet F μ) {P : E d → Prop}
    (h : ∀ K ⊆ F, IsCompact K → ∀ᵐ x ∂μ, x ∈ K → P x) :
    ∀ᵐ x ∂μ, x ∈ F → P x := by
  obtain ⟨G, hgf, hg, heq⟩ := hf.exists_measurable_subset_ae_eq
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  refine le_of_forall_gt fun ε hε => ?_
  obtain ⟨K, hkg, hk, he⟩ := hg.exists_isCompact_sdiff_lt (measure_ne_top μ G) hε.ne'
  refine lt_of_le_of_lt (measure_mono_ae ?_) he
  filter_upwards [heq, h K (hkg.trans hgf) hk] with x hx hp
  intro hbad
  change ¬ (x ∈ F → P x) at hbad
  have hxf : x ∈ F := by_contra fun hn => hbad (fun h' => (hn h').elim)
  exact ⟨hx.symm ▸ hxf, fun hxk => hbad fun _ => hp hxk⟩

end OuterDensity

/-- AN-18-01, Lemma 3.8. The preimages under inclusion are chordal caps. -/
theorem outerDensityDichotomy
    (m : ℕ) (τ : OuterMeasure (sphere (0 : E (m+1)) 1)) (F : Set (E (m+1)))
    (hs : F ⊆ sphere 0 1)
    (hf : NullMeasurableSet F ((H m).restrict (sphere 0 1)))
    (hn : τ (Subtype.val ⁻¹' F) = 0) :
    ∀ᵐ e ∂(H m).restrict (sphere (0 : E (m+1)) 1), e ∈ F →
      limsup (fun t : ℝ => τ (Subtype.val ⁻¹' ball e t) / ENNReal.ofReal t ^ m)
        (𝓝[>] 0) ∈ ({0, ∞} : Set ℝ≥0∞) := by
  let S := sphere (0 : E (m+1)) 1
  let μ := (H m).restrict S
  let ν := OuterMeasure.map (Subtype.val : S → E (m+1)) τ
  have : IsFiniteMeasure μ := (sphereSurface m).1
  have : Measure.Regular μ := (sphereSurface m).2.2
  have support (B) : ν B = ν (S ∩ B) := by
    unfold ν
    rw [OuterMeasure.map_apply, OuterMeasure.map_apply]
    congr 1
    ext x
    exact (and_iff_right x.property).symm
  obtain ⟨a,b,ha,hab,hb,hcap⟩ := sphericalCaps m
  have caps : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r < 1/2 →
      a * ENNReal.ofReal r ^ m ≤ μ (ball z r) ∧ μ (ball z r) ≤ b * ENNReal.ofReal r ^ m := by
    intro z hz r hr hr'
    unfold μ
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    exact hcap z hz r hr hr'
  refine OuterDensity.by_compacts hf fun K hk hkc => ?_
  exact OuterDensity.compact_case ha hab hb caps support hkc (hk.trans hs)
    (measure_mono_null hk (show ν F = 0 from hn))

end
end A056

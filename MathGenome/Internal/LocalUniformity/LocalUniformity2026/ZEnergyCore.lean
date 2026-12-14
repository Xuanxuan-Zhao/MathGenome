import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCore
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyBox
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyBox
namespace LocalUniformity.Eisenstein.ZEnergy

open MeasureTheory Topology Metric Filter
open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec
open KubSpec (Group)
open scoped ContDiff ENNReal InnerProductSpace
attribute [local instance] ZEnergySpec.orbitBorel

noncomputable section

private def latticeLower (s : ℝ) (k : Fin 3 → ℤ) : Coordinates :=
  fun i => ((k i : ℝ) - 1) * s

private def latticeUpper (s : ℝ) (k : Fin 3 → ℤ) : Coordinates :=
  fun i => (k i : ℝ) * s

private theorem mem_latticeBox (s : ℝ) (hs : 0 < s) (x : Coordinates) :
    x ∈ BoxSpec.box (latticeLower s (fun i => ⌈x i / s⌉))
      (latticeUpper s (fun i => ⌈x i / s⌉)) := by
  intro i _
  exact ⟨(lt_div_iff₀ hs).mp (by linarith [Int.ceil_lt_add_one (x i / s)]),
    (div_le_iff₀ hs).mp (Int.le_ceil _)⟩

private theorem latticeBox_index {s : ℝ} (hs : 0 < s) {k : Fin 3 → ℤ} {x : Coordinates}
    (hx : x ∈ BoxSpec.box (latticeLower s k) (latticeUpper s k)) (i : Fin 3) :
    ⌈x i / s⌉ = k i := by
  obtain ⟨hlo, hhi⟩ := hx i (Set.mem_univ i)
  apply le_antisymm
  · exact Int.ceil_le.mpr ((div_le_iff₀ hs).mpr hhi)
  · apply Int.le_ceil_iff.mpr
    exact (lt_div_iff₀ hs).mpr hlo

private theorem latticeBox_diameter {s : ℝ} (hs : 0 ≤ s) {k : Fin 3 → ℤ}
    {x y : Coordinates} (hx : x ∈ Set.Icc (latticeLower s k) (latticeUpper s k))
    (hy : y ∈ Set.Icc (latticeLower s k) (latticeUpper s k)) : dist x y ≤ s := by
  refine (dist_pi_le_iff hs).mpr fun i => ?_
  have hxlo : ((k i : ℝ) - 1) * s ≤ x i := hx.1 i
  have hxhi : x i ≤ (k i : ℝ) * s := hx.2 i
  have hylo : ((k i : ℝ) - 1) * s ≤ y i := hy.1 i
  have hyhi : y i ≤ (k i : ℝ) * s := hy.2 i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem box_subset_closed (a b : Coordinates) :
    BoxSpec.box a b ⊆ Set.Icc a b := by
  intro x hx
  exact ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2⟩

/-- The boxes meeting a compact support stay within a fixed compact neighborhood
in the chart, for every mesh size. -/
private theorem exists_chartGrid {H : Subgroup Group} (c : Chart H)
    (f : Coordinates → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ c.domain) :
    ∃ S : Set Coordinates, IsCompact S ∧ S ⊆ c.domain ∧
      ∀ δ > 0, ∃ g : ChartGrid H δ, g.chart = c ∧ g.cutoff = f ∧
        (∀ k, Set.Icc (g.lower k) (g.upperCorner k) ⊆ S) ∧
        tsupport f ⊆ ⋃ k, g.box k := by
  classical
  obtain ⟨r, hr, hrsub⟩ := hc.exists_cthickening_subset_open c.open_domain hsupp
  refine ⟨cthickening r (tsupport f), hc.cthickening, hrsub, ?_⟩
  intro δ hδ
  let s := min δ r
  have hs : 0 < s := lt_min hδ hr
  let I := {k : Fin 3 → ℤ | ∃ x ∈ tsupport f,
    x ∈ BoxSpec.box (latticeLower s k) (latticeUpper s k)}
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (continuous_id : Continuous (id : Coordinates → Coordinates)).continuousOn
  let N : ℤ := ⌈B / s⌉ + 1
  have hIfin : I.Finite := by
    refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-N) N)).subset ?_
    rintro k ⟨x, hxf, hx⟩ i
    have hb : |x i| ≤ B := (norm_le_pi_norm x i).trans (hB x hxf)
    rw [← latticeBox_index hs hx i]
    constructor
    · have hdiv : -(B / s) ≤ x i / s := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp hb).1 hs.le
      have hN : (B / s : ℝ) ≤ ((⌈B / s⌉ : ℤ) : ℝ) := Int.le_ceil _
      have hceil : (x i / s : ℝ) ≤ ((⌈x i / s⌉ : ℤ) : ℝ) := Int.le_ceil _
      exact_mod_cast (show ((-N : ℤ) : ℝ) ≤ ((⌈x i / s⌉ : ℤ) : ℝ) by
        dsimp [N]
        push_cast
        linarith)
    · exact (Int.ceil_mono (div_le_div_of_nonneg_right (abs_le.mp hb).2 hs.le)).trans
        (by dsimp [N]; omega)
  let : Fintype I := hIfin.fintype
  let e := (Fintype.equivFin I).symm
  have hclose (k : Fin (Fintype.card I)) :
      Set.Icc (latticeLower s (e k).val) (latticeUpper s (e k).val) ⊆
        cthickening r (tsupport f) := by
    intro x hx
    obtain ⟨y, hyf, hy⟩ := (e k).property
    exact mem_cthickening_of_dist_le x y r _ hyf
      ((latticeBox_diameter hs.le hx (box_subset_closed _ _ hy)).trans (min_le_right δ r))
  let g : ChartGrid H δ :=
    { chart := c
      cutoff := f
      smooth_cutoff := hf
      compact_cutoff := hc
      supported_cutoff := hsupp
      count := Fintype.card I
      lower := fun k => latticeLower s (e k).val
      upperCorner := fun k => latticeUpper s (e k).val
      side := by
        intro k i
        change _ * s < _ * s ∧ _ * s - _ * s ≤ δ
        constructor
        · apply mul_lt_mul_of_pos_right _ hs
          linarith
        · have h : s ≤ δ := min_le_left _ _
          linarith
      contained := fun k => (hclose k).trans hrsub
      disjoint := by
        intro k l hkl
        apply Set.disjoint_left.mpr
        intro x hx hy
        apply hkl (e.injective (Subtype.ext (funext fun i => ?_)))
        exact (latticeBox_index hs (fun j _ => hx j) i).symm.trans
          (latticeBox_index hs (fun j _ => hy j) i) }
  refine ⟨g, rfl, rfl, hclose, ?_⟩
  intro x hx
  let k : I := ⟨fun i => ⌈x i / s⌉, x, hx, mem_latticeBox s hs x⟩
  refine Set.mem_iUnion.mpr ⟨e.symm k, ?_⟩
  intro i
  change x i ∈ Set.Ioc (latticeLower s (e (e.symm k)).val i)
    (latticeUpper s (e (e.symm k)).val i)
  rw [e.apply_symm_apply]
  exact mem_latticeBox s hs x i (Set.mem_univ i)

private theorem isOpen_upper_core : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private def liftReal {H : Subgroup Group} (f : OrbitSpace H → ℝ) (x : Coordinates) : ℝ := by
  classical
  exact if hx : x ∈ upper then f (project H ⟨x, hx⟩) else 0

private def quotientBump {H : Subgroup Group} (c : Chart H) (b : Coordinates → ℝ) :
    OrbitSpace H → ℝ :=
  Function.extend c.chartMap (fun p : c.domain => b p.val) 0

private theorem quotientBump_apply {H : Subgroup Group} (c : Chart H)
    (b : Coordinates → ℝ) (p : c.domain) :
    quotientBump c b (c.chartMap p) = b p.val :=
  c.open_embedding.injective.extend_apply _ _ _

private theorem quotientBump_nonneg {H : Subgroup Group} (c : Chart H)
    {b : Coordinates → ℝ} (hb : ∀ x, 0 ≤ b x) (x : OrbitSpace H) :
    0 ≤ quotientBump c b x := by
  by_cases hx : x ∈ Set.range c.chartMap
  · obtain ⟨p, rfl⟩ := hx
    rw [quotientBump_apply]
    exact hb _
  · rw [quotientBump, Function.extend_apply' _ _ _ hx]
    exact le_rfl

private theorem lift_quotientBump_smooth {H : Subgroup Group} (h : QuotientCharts H)
    (c : Chart H) {b : Coordinates → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ c.domain) :
    ContDiffOn ℝ ∞ (liftReal (quotientBump c b)) upper := by
  classical
  let : T2Space (OrbitSpace H) := h.1
  let K := c.chartMap '' ((Subtype.val : c.domain → Coordinates) ⁻¹' tsupport b)
  have hK : IsCompact K := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    (by rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hbs])).image
      c.open_embedding.continuous
  have hz (x : OrbitSpace H) (hx : x ∉ K) : quotientBump c b x = 0 := by
    by_cases hmem : x ∈ Set.range c.chartMap
    · obtain ⟨p, rfl⟩ := hmem
      rw [quotientBump_apply]
      by_contra hne
      exact hx ⟨p, subset_tsupport b hne, rfl⟩
    · exact Function.extend_apply' _ _ _ hmem
  apply isOpen_upper_core.contDiffOn_iff.mpr
  intro x hx
  by_cases hmem : project H ⟨x, hx⟩ ∈ K
  · obtain ⟨p, _, hp⟩ := hmem
    obtain ⟨a, ha, hap, hsm, _⟩ :=
      h.2.2.2 ⟨x, hx⟩ ⟨p.val, c.upper_domain p.property⟩ hp.symm
    have hsm' : ContDiffAt ℝ ∞ (integralAction a) x :=
      (hsm.of_le le_top).contDiffAt (isOpen_upper_core.mem_nhds hx)
    have hmap : ∀ᶠ y in 𝓝 x, integralAction a y ∈ c.domain :=
      hsm'.continuousAt.eventually_mem (c.open_domain.mem_nhds (by rw [hap]; exact p.property))
    apply (hb.contDiffAt.comp x hsm').congr_of_eventuallyEq
    filter_upwards [isOpen_upper_core.mem_nhds hx, hmap] with y hy hay
    have hq : project H ⟨y, hy⟩ = c.chartMap ⟨integralAction a y, hay⟩ :=
      Quot.sound ⟨a, ha, rfl⟩
    simp only [liftReal, dite_eq_left hy, hq, quotientBump_apply, Function.comp_apply]
  · let U := (project H) ⁻¹' Kᶜ
    have hU : IsOpen U :=
      hK.isClosed.isOpen_compl.preimage isQuotientMap_quot_mk.continuous
    have hN : ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ upper, (⟨y, hy⟩ : Upper) ∈ U := by
      have hN := (isOpen_upper_core.isOpenEmbedding_subtypeVal.isOpenMap _ hU).mem_nhds
        (show x ∈ Subtype.val '' U from ⟨⟨x, hx⟩, hmem, rfl⟩)
      filter_upwards [hN] with y hy
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨q.property, hq⟩
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    obtain ⟨hy, hyK⟩ := hy
    simp only [liftReal, dite_eq_left hy, hz _ hyK]

private theorem quotientContinuous_of_lift {H : Subgroup Group} {f : OrbitSpace H → ℝ}
    (hf : ContinuousOn (liftReal f) upper) : Continuous f := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  have h := continuousOn_iff_continuous_domRestrict.mp hf
  convert h using 1
  funext p
  simp [liftReal, p.property]

private def smoothReciprocal (η t : ℝ) : ℝ :=
  t / (t ^ 2 + (1 - Real.smoothTransition (t / η)))

private theorem contDiff_smoothReciprocal {η : ℝ} :
    ContDiff ℝ ∞ (smoothReciprocal η) := by
  apply contDiff_id.div
  · exact (contDiff_id.pow 2).add
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η)))
  · intro t
    apply ne_of_gt
    by_cases ht : t = 0
    · simp [ht, Real.smoothTransition.zero_of_nonpos]
    · have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hle := Real.smoothTransition.le_one (t / η)
      linarith

private theorem smoothReciprocal_eq {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) :
    smoothReciprocal η t = t⁻¹ := by
  rw [smoothReciprocal, Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr ht)]
  have hne : t ≠ 0 := (hη.trans_le ht).ne'
  field_simp [hne]
  ring

private def localizedCutoff {H : Subgroup Group} (c : Chart H) (b : Coordinates → ℝ)
    (G : OrbitSpace H → ℝ) (η : ℝ) (x : Coordinates) : ℝ := by
  classical
  exact if hx : x ∈ c.domain then b x * smoothReciprocal η (G (c.chartMap ⟨x, hx⟩)) else 0

private theorem localizedCutoff_support {H : Subgroup Group}
    (c : Chart H) (b : Coordinates → ℝ) (G : OrbitSpace H → ℝ) (η : ℝ) :
    tsupport (localizedCutoff c b G η) ⊆ tsupport b := by
  apply closure_mono
  intro x hx
  by_contra hz
  have hzero : b x = 0 := by simpa [Function.mem_support] using hz
  simp [localizedCutoff, Function.mem_support, hzero] at hx

private theorem localizedCutoff_smooth {H : Subgroup Group}
    (c : Chart H) {b : Coordinates → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbs : tsupport b ⊆ c.domain) {G : OrbitSpace H → ℝ}
    (hG : ContDiffOn ℝ ∞ (liftReal G) upper) (η : ℝ) :
    ContDiff ℝ ∞ (localizedCutoff c b G η) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ c.domain
  · apply (hb.contDiffAt.mul ((contDiff_smoothReciprocal (η := η)).contDiffAt.comp x
      (hG.contDiffAt (isOpen_upper_core.mem_nhds (c.upper_domain hx))))).congr_of_eventuallyEq
    filter_upwards [c.open_domain.mem_nhds hx] with y hy
    simp [localizedCutoff, liftReal, hy, c.upper_domain hy, Chart.chartMap]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∉ tsupport b from
      fun hx' => hx (hbs hx'))] with y hy
    have hzero : b y = 0 := by
      by_contra hn
      exact hy (subset_tsupport b hn)
    simp [localizedCutoff, hzero]

/-- Smooth chart cutoffs obtained by normalizing a positive family of bumps near
the compact set. Their extensions sum to one there. -/
private theorem normalized_cutoff_cover {H : Subgroup Group} {m : Integer}
    (h : Geometry H m) {K : Set (OrbitSpace H)} (hK : IsCompact K) :
    ∃ (n : ℕ) (c : Fin n → Chart H) (b : Fin n → Coordinates → ℝ),
      (∀ j, ContDiff ℝ ∞ (b j) ∧ HasCompactSupport (b j) ∧ tsupport (b j) ⊆ (c j).domain) ∧
      ∃ N : Set (OrbitSpace H), IsOpen N ∧ K ⊆ N ∧
        ∀ x ∈ N, (∑ j, quotientBump (c j) (b j) x) = 1 := by
  classical
  obtain ⟨n, c, b, W, hb, _, hKW, hW⟩ := cutoff_cover H m h K hK
  let G (x : OrbitSpace H) : ℝ := ∑ j, quotientBump (c j) (b j) x
  have hGpos (x : OrbitSpace H) (hx : x ∈ K) : 0 < G x := by
    obtain ⟨j, p, rfl, hj⟩ := hW x (hKW hx)
    have hle : quotientBump (c j) (b j) ((c j).chartMap p) ≤ G ((c j).chartMap p) :=
      Finset.single_le_sum (fun i _ => quotientBump_nonneg (c i) (hb i).2.2.2 _) (Finset.mem_univ j)
    rw [quotientBump_apply] at hle
    exact hj.trans_le hle
  have hG : ContDiffOn ℝ ∞ (liftReal G) upper := by
    apply ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun j _ =>
      lift_quotientBump_smooth h.2.2.1 (c j) (hb j).1 (hb j).2.1 (hb j).2.2.1)
    intro x hx
    simp [G, liftReal, hx]
  have hGc : Continuous G := quotientContinuous_of_lift hG.continuousOn
  obtain ⟨η, hη, hmin⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, η < G x := by
    by_cases hn : K.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hn hGc.continuousOn
      exact ⟨G p / 2, by linarith [hGpos p hp],
        fun x hx => (show G p / 2 < G p by linarith [hGpos p hp]).trans_le (hmin hx)⟩
    · exact ⟨1, one_pos, fun x hx => (hn ⟨x, hx⟩).elim⟩
  let b' (j : Fin n) := localizedCutoff (c j) (b j) G η
  refine ⟨n, c, b', fun j => ⟨localizedCutoff_smooth (c j) (hb j).1 (hb j).2.2.1 hG η,
    (hb j).2.1.of_isClosed_subset isClosed_closure (localizedCutoff_support _ _ _ _),
    (localizedCutoff_support _ _ _ _).trans (hb j).2.2.1⟩,
    G ⁻¹' Set.Ioi η, isOpen_Ioi.preimage hGc, hmin, ?_⟩
  intro x hx
  have he (j : Fin n) : quotientBump (c j) (b' j) x =
      quotientBump (c j) (b j) x * smoothReciprocal η (G x) := by
    by_cases hj : x ∈ Set.range (c j).chartMap
    · obtain ⟨p, rfl⟩ := hj
      simp [quotientBump_apply, b', localizedCutoff, p.property]
    · simp only [quotientBump, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_mul]
  simp_rw [he]
  rw [← Finset.sum_mul, ← show G x = _ from rfl, smoothReciprocal_eq hη hx.le,
    mul_inv_cancel₀ (hη.trans hx).ne']

local instance coreOrbitBorelSpace (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

open private chart_pairing complexLp_norm_sq smoothGradient_norm_sq
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem gridBox_measurable {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (k : Fin g.count) : MeasurableSet (g.box k) := by
  have he : g.box k = ⋂ j : Fin 3, (fun p : Coordinates => p j) ⁻¹'
      Set.Ioc (g.lower k j) (g.upperCorner k j) := by
    ext x
    simp [ChartGrid.box]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_Ioc.preimage (measurable_pi_apply i))

private theorem gridBox_subset_closed {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (k : Fin g.count) : g.box k ⊆ Set.Icc (g.lower k) (g.upperCorner k) :=
  fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩

private theorem gridBoxImage_measurable {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (k : Fin g.count) : MeasurableSet (g.boxImage k) :=
  g.chart.open_embedding.measurableEmbedding.measurableSet_image.mpr
    ((gridBox_measurable g k).preimage measurable_subtype_coe)

private theorem gridBoxImage_disjoint {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ) :
    Pairwise (fun k l => Disjoint (g.boxImage k) (g.boxImage l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  obtain rfl := g.chart.open_embedding.injective he
  exact Set.disjoint_left.mp (g.disjoint hkl) hp hq

private theorem exists_boxAverageCLM {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {δ : ℝ} (g : ChartGrid H δ) (k : Fin g.count) :
    ∃ L : ScalarL2 d →L[ℂ] ℂ, ∀ u, L u = g.average (fun x => u x) k := by
  classical
  let : T2Space (OrbitSpace H) := h.1
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  let b : Coordinates → ℂ := (g.box k).indicator (fun p => (g.cutoff p : ℂ))
  let c := g.chart
  let B := Set.Icc (g.lower k) (g.upperCorner k)
  let V := c.chartMap '' ((Subtype.val : c.domain → Coordinates) ⁻¹' B)
  let v : OrbitSpace H → ℂ :=
    Function.extend c.chartMap (fun p : c.domain => (p.val 2 ^ 3) • b p.val) 0
  have hv : Measurable v := c.open_embedding.measurableEmbedding.measurable_extend
    ((((continuous_apply 2).comp continuous_subtype_val).measurable.pow_const 3).smul
      (((Complex.continuous_ofReal.comp g.smooth_cutoff.continuous).measurable.indicator
        (gridBox_measurable g k)).comp measurable_subtype_coe)) measurable_const
  have hV : IsCompact V := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    (by rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.mpr (g.contained k)]; exact isCompact_Icc)).image c.open_embedding.continuous
  have hvzero (x : OrbitSpace H) (hx : x ∉ V) : v x = 0 := by
    by_cases hmem : x ∈ Set.range c.chartMap
    · obtain ⟨p, rfl⟩ := hmem
      have hnp : p.val ∉ g.box k :=
        fun hp => hx ⟨p, gridBox_subset_closed g k hp, rfl⟩
      rw [show v (c.chartMap p) = (p.val 2 ^ 3) • b p.val from
        c.open_embedding.injective.extend_apply _ _ _]
      simp [b, hnp]
    · exact Function.extend_apply' _ _ _ hmem
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := g.lower k) (b := g.upperCorner k)).exists_bound_of_continuousOn
    (show ContinuousOn (fun p : Coordinates => (p 2 ^ 3) • (g.cutoff p : ℂ)) B by
      apply Continuous.continuousOn
      exact ((continuous_apply 2).pow 3).smul (Complex.continuous_ofReal.comp g.smooth_cutoff.continuous))
  have hvbound (x : OrbitSpace H) : ‖v x‖ ≤ max R 0 := by
    by_cases hmem : x ∈ V
    · obtain ⟨p, hp, rfl⟩ := hmem
      rw [show v (c.chartMap p) = (p.val 2 ^ 3) • b p.val from
        c.open_embedding.injective.extend_apply _ _ _]
      by_cases hb : p.val ∈ g.box k
      · rw [show b p.val = (g.cutoff p.val : ℂ) from Set.indicator_of_mem hb _]
        exact (hR p.val hp).trans (le_max_left _ _)
      · simp [b, hb]
    · simp [hvzero x hmem]
  have hmemv : MemLp v 2 d.measure := by
    have : IsFiniteMeasure (d.measure.restrict V) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hV.measure_lt_top⟩
    have hvr := MemLp.of_bound (p := (2 : ℝ≥0∞))
      (μ := d.measure.restrict V) hv.aestronglyMeasurable (max R 0) (ae_of_all _ hvbound)
    have he : V.indicator v = v := Set.indicator_eq_self.mpr
      (fun x hx => by by_contra hnot; exact hx (hvzero x hnot))
    rw [← he]
    exact (memLp_indicator_iff_restrict hV.isClosed.measurableSet.nullMeasurableSet).mpr hvr
  let factor := (∏ i : Fin 3, (g.upperCorner k i - g.lower k i : ℝ))⁻¹
  refine ⟨(factor : ℂ) • innerSL ℂ (hmemv.toLp v), fun u => ?_⟩
  change (factor : ℂ) * ⟪hmemv.toLp v, u⟫_ℂ = _
  have hpair := (chart_pairing d c b u).1
  change (∫ x, ⟪v x, u x⟫_ℂ ∂d.measure) =
    ∫ p in c.domain, (if hp : p ∈ upper then ⟪b p, u (project H ⟨p, hp⟩)⟫_ℂ else 0) at hpair
  have hinner : ⟪hmemv.toLp v, u⟫_ℂ = ∫ x, ⟪v x, u x⟫_ℂ ∂d.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmemv.coeFn_toLp] with x hx using congrArg (fun z : ℂ => ⟪z, u x⟫_ℂ) hx
  rw [hinner, hpair]
  unfold ChartGrid.average
  rw [Complex.real_smul]
  congr 1
  rw [← Set.inter_eq_right.mpr ((gridBox_subset_closed g k).trans (g.contained k) :
    g.box k ⊆ c.domain), ← setIntegral_indicator (gridBox_measurable g k)]
  apply setIntegral_congr_fun c.open_domain.measurableSet
  intro p _
  by_cases hb : p ∈ g.box k
  · have hp := c.upper_domain (g.contained k (gridBox_subset_closed g k hb))
    rw [Set.indicator_of_mem hb]
    simp only [b, Set.indicator_of_mem hb, liftScalar, dite_eq_left hp]
    change (u (project H ⟨p, hp⟩) * star (g.cutoff p : ℂ)) = _
    rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
  · simp [b, hb]

private theorem exists_coreApproximation {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {K : Set (OrbitSpace H)} (hK : IsCompact K)
    {δ : ℝ} {n : ℕ} (grids : Fin n → ChartGrid H δ) :
    ∃ A : ScalarL2 d →L[ℂ] ScalarL2 d, finiteRank A ∧
      ∀ u, ⇑(A u) =ᵐ[d.measure]
        K.indicator (fun x => ∑ j, (grids j).approximate (fun z => u z) x) := by
  classical
  let : T2Space (OrbitSpace H) := h.1
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  choose L hL using fun j k => exists_boxAverageCLM h d (grids j) k
  let ι := (j : Fin n) × Fin (grids j).count
  let E (i : ι) := K ∩ (grids i.1).boxImage i.2
  let v (i : ι) : ScalarL2 d := indicatorConstLp 2
    (hK.isClosed.measurableSet.inter (gridBoxImage_measurable (grids i.1) i.2))
    ((measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top).ne (1 : ℂ)
  let A : ScalarL2 d →L[ℂ] ScalarL2 d := ∑ i : ι, (L i.1 i.2).smulRight (v i)
  have hA (u : ScalarL2 d) : A u = ∑ i : ι, L i.1 i.2 u • v i := by
    simp [A, ContinuousLinearMap.smulRight_apply]
  refine ⟨A, ?_, fun u => ?_⟩
  · let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range v))
    rintro _ ⟨u, rfl⟩
    change A u ∈ Submodule.span ℂ (Set.range v)
    rw [hA]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  · rw [hA]
    have hv (i : ι) : ⇑(v i) =ᵐ[d.measure] (E i).indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm (i : ι) :
        ⇑(L i.1 i.2 u • v i) =ᵐ[d.measure]
          (E i).indicator (fun _ => (grids i.1).average (fun z => u z) i.2) := by
      filter_upwards [Lp.coeFn_smul (L i.1 i.2 u) (v i), hv i] with x hx hx'
      rw [hx]
      change L i.1 i.2 u • v i x = _
      rw [hx', hL]
      by_cases he : x ∈ E i <;> simp [he]
    refine (eventuallyEq_sum (s := Finset.univ) (fun i _ => hterm i)).trans ?_
    apply ae_of_all
    intro x
    simp only [ChartGrid.approximate]
    rw [Fintype.sum_sigma]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      simp [E, hx, Finset.sum_apply, Set.indicator_apply]
    · rw [Set.indicator_of_notMem hx]
      simp [E, hx, Finset.sum_apply]

private theorem setIntegral_chart {H : Subgroup Group} (d : VolumeFrame H) (c : Chart H)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSc : S ⊆ c.domain)
    (F : OrbitSpace H → ℝ) (f : Coordinates → ℝ)
    (he : ∀ p : c.domain, p.val ∈ S → F (c.chartMap p) = f p.val) :
    (∫ x in c.chartMap '' (Subtype.val ⁻¹' S), F x ∂d.measure) =
      ∫ p in S, (1 / p 2 ^ 3) * f p := by
  let E := (Subtype.val : c.domain → Coordinates) ⁻¹' S
  have hC : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
  have hC' : MeasurePreserving c.chartMap _ (d.measure.restrict (Set.range c.chartMap)) :=
    ⟨hC.measurable, d.local_volume c⟩
  have hE : MeasurableSet (c.chartMap '' E) :=
    hC.measurableSet_image.mpr (hS.preimage measurable_subtype_coe)
  have hV : Subtype.val '' E = S := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hSc]
  calc
    _ = ∫ x in c.chartMap '' E, F x ∂d.measure.restrict (Set.range c.chartMap) := by
      rw [Measure.restrict_restrict hE, Set.inter_eq_left.mpr (Set.image_subset_range _ _)]
    _ = ∫ p in E, F (c.chartMap p) ∂(Measure.comap Subtype.val hyperbolicVolume) :=
      hC'.setIntegral_image_emb hC _ E
    _ = ∫ p in E, f p.val ∂(Measure.comap Subtype.val hyperbolicVolume) :=
      setIntegral_congr_fun (hS.preimage measurable_subtype_coe) he
    _ = ∫ p in S, f p ∂hyperbolicVolume := by
      have hemb := MeasurableEmbedding.subtype_coe c.open_domain.measurableSet
      rw [hemb.restrict_comap, hV, integral_subtype_comap c.open_domain.measurableSet,
        Measure.restrict_restrict c.open_domain.measurableSet, Set.inter_eq_right.mpr hSc]
    _ = _ := by
      let ρ (p : Coordinates) := ENNReal.ofReal (1 / p 2 ^ 3)
      have hρ : Measurable ρ := by dsimp [ρ]; fun_prop
      unfold hyperbolicVolume
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hS,
        Measure.restrict_restrict hS, Set.inter_eq_left.mpr (hSc.trans c.upper_domain)]
      exact setIntegral_congr_fun hS fun p hp => by
        rw [show (ρ p).toReal = 1 / p 2 ^ 3 from ENNReal.toReal_ofReal
          (one_div_nonneg.mpr (pow_nonneg (c.upper_domain (hSc hp)).le _))]
        rfl

private theorem gridAverage_congr {H : Subgroup Group} (d : VolumeFrame H)
    {δ : ℝ} (g : ChartGrid H δ) (k : Fin g.count) {u v : OrbitSpace H → ℂ}
    (he : u =ᵐ[d.measure] v) : g.average u k = g.average v k := by
  have h := chart_ae_euclidean_of_ae d g.chart
    (P := fun p => liftScalar u p = liftScalar v p)
    (he.mono fun x hx p hp => by
      rw [← hp] at hx
      simp only [liftScalar, dite_eq_left (g.chart.upper_domain p.property)]
      exact hx)
  unfold ChartGrid.average
  congr 1
  apply integral_congr_ae
  exact (ae_restrict_of_ae_restrict_of_subset
    ((gridBox_subset_closed g k).trans (g.contained k)) h).mono
      fun p hp => congrArg ((g.cutoff p : ℂ) * ·) hp

private theorem gridApproximate_congr {H : Subgroup Group} (d : VolumeFrame H)
    {δ : ℝ} (g : ChartGrid H δ) {u v : OrbitSpace H → ℂ} (he : u =ᵐ[d.measure] v) :
    g.approximate u = g.approximate v := by
  funext x
  simp only [ChartGrid.approximate]
  exact Finset.sum_congr rfl fun k _ => by rw [gridAverage_congr d g k he]

private def localizedFunction {H : Subgroup Group} (b : Coordinates → ℝ)
    (u : OrbitSpace H → ℂ) (p : Coordinates) : ℂ :=
  (b p : ℂ) * liftScalar u p

private def derivativeDensity (f : Coordinates → ℂ) (p : Coordinates) : ℝ :=
  ∑ i : Fin 3, ‖partialDerivative i f p‖ ^ 2

private theorem derivativeDensity_nonneg (f : Coordinates → ℂ) (p : Coordinates) :
    0 ≤ derivativeDensity f p := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem partialDerivative_continuousOn {f : Coordinates → ℂ}
    (h : ContDiffOn ℝ ∞ f upper) (i : Fin 3) :
    ContinuousOn (partialDerivative i f) upper := by
  let v : Coordinates := Pi.single i 1
  change ContinuousOn (fun p => fderiv ℝ f p v) upper
  have hd : ContinuousOn (fderiv ℝ f) upper :=
    h.continuousOn_fderiv_of_isOpen isOpen_upper_core (by simp)
  have hv : ContinuousOn (fun _ : Coordinates => v) upper := continuousOn_const
  exact hd.clm_apply hv

private theorem derivativeDensity_continuousOn {f : Coordinates → ℂ}
    (h : ContDiffOn ℝ ∞ f upper) : ContinuousOn (derivativeDensity f) upper := by
  unfold derivativeDensity
  exact continuousOn_finsetSum _ fun i _ => (partialDerivative_continuousOn h i).norm.pow 2

private theorem localizedFunction_smooth {H : Subgroup Group} {u : OrbitSpace H → ℂ}
    {b : Coordinates → ℝ} (hb : ContDiff ℝ ∞ b) (hu : SmoothTest u) :
    ContDiffOn ℝ ∞ (localizedFunction b u) upper :=
  (Complex.ofRealCLM.contDiff.comp hb).contDiffOn.mul hu.2

set_option maxHeartbeats 1000000 in
private theorem setIntegral_chartDerivative_le {H : Subgroup Group} (d : VolumeFrame H)
    (c : Chart H) {b : Coordinates → ℝ} (hb : ContDiff ℝ ∞ b)
    {S : Set Coordinates} (hS : IsCompact S) (hSc : S ⊆ c.domain) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : OrbitSpace H → ℂ) (w : OrbitSpace H → Gradient),
      SmoothTest u → (∀ p : Upper, w (project H p) = smoothGradient d u p) →
      MemLp u 2 d.measure → MemLp w 2 d.measure →
      (∫ p in S, derivativeDensity (localizedFunction b u) p) ≤
        D * ∫ x, (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂d.measure := by
  let a : Coordinates → ℂ := fun p => (b p : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hb
  have hSup : S ⊆ upper := hSc.trans c.upper_domain
  let J (p : Coordinates) := (∑ i : Fin 3, ‖partialDerivative i a p‖) + ‖a p‖ / p 2
  have hJ : ContinuousOn J upper := by
    apply ContinuousOn.add
    · exact continuousOn_finsetSum _ fun i _ =>
        (partialDerivative_continuousOn ha.contDiffOn i).norm
    · exact ha.continuous.norm.continuousOn.div (continuous_apply 2).continuousOn
        fun p hp => ne_of_gt hp
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (hJ.mono hSup)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    ((continuous_apply (2 : Fin 3)).pow 3).continuousOn
  let B := max R 0
  let P := max M 0
  let D := 6 * B ^ 2 * P
  have hP : 0 ≤ P := le_max_right _ _
  refine ⟨D, by dsimp [D]; positivity, fun u w hu hw hmu hmw => ?_⟩
  let v := localizedFunction b u
  let E (x : OrbitSpace H) := ‖u x‖ ^ 2 + ‖w x‖ ^ 2
  let F (p : Coordinates) := ‖liftScalar u p‖ ^ 2 +
    ∑ i : Fin 3, ‖(p 2 : ℂ) * partialDerivative i (liftScalar u) p‖ ^ 2
  let ρ (p : Coordinates) := 1 / p 2 ^ 3
  have hF : ContinuousOn F upper := by
    apply hu.2.continuousOn.norm.pow 2 |>.add
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (((Complex.continuous_ofReal.comp (continuous_apply 2)).continuousOn.mul
      (partialDerivative_continuousOn hu.2 i)).norm.pow 2)
  have hρ : ContinuousOn ρ upper :=
    continuousOn_const.div ((continuous_apply 2).pow 3).continuousOn
      (fun p hp => pow_ne_zero _ (ne_of_gt hp))
  have hFeq (p : c.domain) : E (c.chartMap p) = F p.val := by
    dsimp only [F]
    rw [show liftScalar u p.val = u (c.chartMap p) by simp [liftScalar,
      c.upper_domain p.property, Chart.chartMap]]
    change ‖u (c.chartMap p)‖ ^ 2 + ‖w (c.chartMap p)‖ ^ 2 = _
    rw [Chart.chartMap, hw, smoothGradient_norm_sq]
  have hJbound (p : Coordinates) (hp : p ∈ S) : J p ≤ B :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hR p hp).trans (le_max_left _ _))
  have hpoint (p : Coordinates) (hp : p ∈ S) : derivativeDensity v p ≤ D * (ρ p * F p) := by
    have hy : 0 < p 2 := hSup hp
    let x := project H ⟨p, hy⟩
    have hF' : F p = E x := by
      symm
      exact hFeq ⟨p, hSc hp⟩
    have hU : liftScalar u p = u x := by simp only [liftScalar, dite_eq_left (show p ∈ upper from hy), x]
    have hderiv (i : Fin 3) :
        ‖partialDerivative i (liftScalar u) p‖ ≤ ‖w x‖ / p 2 := by
      rw [le_div_iff₀ hy, mul_comm]
      have hlist : (p 2 * ‖partialDerivative i (liftScalar u) p‖) ^ 2 ≤ ‖w x‖ ^ 2 := by
        rw [show w x = smoothGradient d u ⟨p, hy⟩ from hw _, smoothGradient_norm_sq]
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin 3 => ‖(p 2 : ℂ) * partialDerivative j (liftScalar u) p‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le] using hsingle
      exact le_of_sq_le_sq hlist (norm_nonneg _)
    have hbdiv : ‖a p‖ / p 2 ≤ B := by
      have hsum : 0 ≤ ∑ i : Fin 3, ‖partialDerivative i a p‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hh := hJbound p hp
      dsimp [J] at hh
      linarith
    have hba (i : Fin 3) : ‖partialDerivative i a p‖ ≤ B := by
      have hh := hJbound p hp
      dsimp [J] at hh
      exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
        norm_nonneg (partialDerivative j a p)) (Finset.mem_univ i)).trans
        (le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hy.le)) hh)
    have hsq (i : Fin 3) : ‖partialDerivative i v p‖ ^ 2 ≤ 2 * B ^ 2 * E x := by
      have hprod : partialDerivative i v p =
          a p * partialDerivative i (liftScalar u) p +
            liftScalar u p * partialDerivative i a p := by
        unfold partialDerivative
        change fderiv ℝ (fun q => a q * liftScalar u q) p _ = _
        rw [fderiv_fun_mul (ha.differentiable (by simp)).differentiableAt
          ((hu.2.contDiffAt (isOpen_upper_core.mem_nhds hy)).differentiableAt (by simp))]
        rfl
      have hlin : ‖partialDerivative i v p‖ ≤ B * (‖u x‖ + ‖w x‖) := by
        calc
          _ ≤ ‖a p‖ * ‖partialDerivative i (liftScalar u) p‖ +
                ‖liftScalar u p‖ * ‖partialDerivative i a p‖ := by
              rw [hprod]
              simpa only [norm_mul] using norm_add_le
                (a p * partialDerivative i (liftScalar u) p)
                (liftScalar u p * partialDerivative i a p)
          _ ≤ ‖a p‖ * (‖w x‖ / p 2) + ‖u x‖ * B := by
              rw [hU]
              exact add_le_add (mul_le_mul_of_nonneg_left (hderiv i) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hba i) (norm_nonneg _))
          _ = (‖a p‖ / p 2) * ‖w x‖ + ‖u x‖ * B := by ring
          _ ≤ B * ‖w x‖ + ‖u x‖ * B :=
            add_le_add_left (mul_le_mul_of_nonneg_right hbdiv (norm_nonneg _)) _
          _ = _ := by ring
      calc
        _ ≤ (B * (‖u x‖ + ‖w x‖)) ^ 2 := by gcongr
        _ = B ^ 2 * (‖u x‖ + ‖w x‖) ^ 2 := by ring
        _ ≤ B ^ 2 * (2 * E x) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          dsimp [E]
          nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]
        _ = _ := by ring
    have hpow : p 2 ^ 3 ≤ P :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM p hp).trans (le_max_left _ _))
    have hrho : 0 ≤ ρ p := one_div_nonneg.mpr (pow_nonneg hy.le _)
    calc
      _ ≤ 6 * B ^ 2 * F p := by
        rw [hF']
        unfold derivativeDensity
        calc
          _ ≤ ∑ _i : Fin 3, 2 * B ^ 2 * E x := Finset.sum_le_sum (fun i _ => hsq i)
          _ = _ := by simp; ring
      _ = (6 * B ^ 2 * p 2 ^ 3) * (ρ p * F p) := by
        dsimp [ρ]
        field_simp [hy.ne']
      _ ≤ D * (ρ p * F p) := by
        have hF0 : 0 ≤ F p := by rw [hF']; dsimp [E]; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (mul_nonneg hrho hF0)
  calc
    _ ≤ ∫ p in S, D * (ρ p * F p) := by
      exact setIntegral_mono_on
        ((derivativeDensity_continuousOn (localizedFunction_smooth hb hu)).mono hSup
          |>.integrableOn_compact hS)
        ((continuousOn_const.mul (hρ.mul hF)).mono hSup |>.integrableOn_compact hS)
        hS.isClosed.measurableSet hpoint
    _ = D * (∫ x in c.chartMap '' (Subtype.val ⁻¹' S), E x ∂d.measure) := by
      rw [integral_const_mul, setIntegral_chart d c hS.isClosed.measurableSet hSc E F
        (fun p _ => hFeq p)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (hmu.norm.integrable_sq.add hmw.norm.integrable_sq)
        (ae_of_all _ fun x => by show 0 ≤ E x; dsimp [E]; positivity)) (by dsimp [D]; positivity)

private theorem quotientBump_compactSupport {H : Subgroup Group} [T2Space (OrbitSpace H)]
    (c : Chart H) {b : Coordinates → ℝ} (hb : HasCompactSupport b)
    (hbs : tsupport b ⊆ c.domain) : HasCompactSupport (quotientBump c b) := by
  classical
  let K := c.chartMap '' ((Subtype.val : c.domain → Coordinates) ⁻¹' tsupport b)
  have hK : IsCompact K := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    (by rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hbs])).image
      c.open_embedding.continuous
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  by_cases hmem : x ∈ Set.range c.chartMap
  · obtain ⟨p, rfl⟩ := hmem
    change quotientBump c b (c.chartMap p) ≠ 0 at hx
    rw [quotientBump_apply] at hx
    exact ⟨p, subset_tsupport b hx, rfl⟩
  · exact (hx (Function.extend_apply' _ _ _ hmem)).elim

private theorem smoothTest_continuous {H : Subgroup Group} {u : OrbitSpace H → ℂ}
    (hu : SmoothTest u) : Continuous u := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  have hc := continuousOn_iff_continuous_domRestrict.mp hu.2.continuousOn
  convert hc using 1
  funext p
  simp [liftScalar, p.property]

private theorem gridApproximate_memLp {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {δ : ℝ} (g : ChartGrid H δ) (u : OrbitSpace H → ℂ) :
    MemLp (g.approximate u) 2 d.measure := by
  let : T2Space (OrbitSpace H) := h.1
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  unfold ChartGrid.approximate
  apply memLp_finsetSum
  intro k _
  apply memLp_indicator_const _ (gridBoxImage_measurable g k).nullMeasurableSet
  right
  let S := Set.Icc (g.lower k) (g.upperCorner k)
  let V := g.chart.chartMap '' ((Subtype.val : g.chart.domain → Coordinates) ⁻¹' S)
  have hV : IsCompact V := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
      (by rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
        Set.inter_eq_left.mpr (g.contained k)]; exact isCompact_Icc)).image
        g.chart.open_embedding.continuous
  exact ((measure_mono (show g.boxImage k ⊆ V from
    Set.image_mono fun _ hx => gridBox_subset_closed g k hx)).trans_lt hV.measure_lt_top).ne

private def gridError {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (u : OrbitSpace H → ℂ) (x : OrbitSpace H) : ℂ :=
  (quotientBump g.chart g.cutoff x : ℂ) * u x - g.approximate u x

private theorem gridError_memLp {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {δ : ℝ} (g : ChartGrid H δ) {u : OrbitSpace H → ℂ}
    (hu : SmoothTest u) : MemLp (gridError g u) 2 d.measure := by
  let : T2Space (OrbitSpace H) := h.1
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  have hq := quotientContinuous_of_lift
    (lift_quotientBump_smooth h g.chart g.smooth_cutoff g.compact_cutoff g.supported_cutoff).continuousOn
  have hs := quotientBump_compactSupport g.chart g.compact_cutoff g.supported_cutoff
  have hq' : HasCompactSupport (fun x => (quotientBump g.chart g.cutoff x : ℂ)) :=
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hmem := ((Complex.continuous_ofReal.comp hq).mul
    (smoothTest_continuous hu)).memLp_of_hasCompactSupport (μ := d.measure)
      (p := 2) hq'.mul_right
  exact hmem.sub (gridApproximate_memLp h d g u)

private theorem gridApproximate_of_mem {H : Subgroup Group} {δ : ℝ}
    (g : ChartGrid H δ) (u : OrbitSpace H → ℂ) {k : Fin g.count} {x : OrbitSpace H}
    (hx : x ∈ g.boxImage k) : g.approximate u x = g.average u k := by
  classical
  unfold ChartGrid.approximate
  rw [Finset.sum_eq_single k, Set.indicator_of_mem hx]
  · intro l _ hl
    exact Set.indicator_of_notMem (fun hxl =>
      Set.disjoint_left.mp (gridBoxImage_disjoint g hl) hxl hx) _
  · simp

private theorem gridError_zero {H : Subgroup Group} {δ : ℝ}
    (g : ChartGrid H δ) (u : OrbitSpace H → ℂ) {x : OrbitSpace H}
    (hcover : tsupport g.cutoff ⊆ ⋃ k, g.box k) (hx : x ∉ ⋃ k, g.boxImage k) :
    gridError g u x = 0 := by
  classical
  have hA : g.approximate u x = 0 := by
    unfold ChartGrid.approximate
    apply Finset.sum_eq_zero
    intro k _
    exact Set.indicator_of_notMem (fun hk => hx (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
  have hb : quotientBump g.chart g.cutoff x = 0 := by
    by_cases hmem : x ∈ Set.range g.chart.chartMap
    · obtain ⟨p, rfl⟩ := hmem
      rw [quotientBump_apply]
      by_contra hne
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover (subset_tsupport _ hne))
      exact hx (Set.mem_iUnion.mpr ⟨k, p, hk, rfl⟩)
    · exact Function.extend_apply' _ _ _ hmem
  simp [gridError, hA, hb]

private theorem gridError_le {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {C : ℝ} (hC : 0 ≤ C)
    (hbox : ∀ {a b : Coordinates} {δ : ℝ}, 0 < δ →
      (∀ i, a i < b i ∧ b i - a i ≤ δ) →
      ∀ {U : Set Coordinates}, IsOpen U → Set.Icc a b ⊆ U →
        ∀ {f : Coordinates → ℂ}, ContDiffOn ℝ ∞ f U →
          (∫ x in BoxSpec.box a b, ‖f x - BoxSpec.boxMean a b f‖ ^ 2) ≤
            C * δ ^ 2 * ∫ x in BoxSpec.box a b, derivativeDensity f x)
    {S : Set Coordinates} (hS : IsCompact S) {P : ℝ} (hP : 0 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) (g : ChartGrid H δ)
    (hSc : S ⊆ g.chart.domain) (hρ : ∀ p ∈ S, 1 / p 2 ^ 3 ≤ P)
    (hclose : ∀ k, Set.Icc (g.lower k) (g.upperCorner k) ⊆ S)
    (hcover : tsupport g.cutoff ⊆ ⋃ k, g.box k)
    {u : OrbitSpace H → ℂ} (hu : SmoothTest u) :
    (∫ x, ‖gridError g u x‖ ^ 2 ∂d.measure) ≤
      P * C * δ ^ 2 * ∫ p in S, derivativeDensity (localizedFunction g.cutoff u) p := by
  classical
  let f := localizedFunction g.cutoff u
  have hf : ContDiffOn ℝ ∞ f upper := localizedFunction_smooth g.smooth_cutoff hu
  have hderiv : IntegrableOn (derivativeDensity f) S :=
    ((derivativeDensity_continuousOn hf).mono (hSc.trans g.chart.upper_domain)).integrableOn_compact hS
  have hsub (k : Fin g.count) : g.box k ⊆ S := (gridBox_subset_closed g k).trans (hclose k)
  have hcell (k : Fin g.count) :
      (∫ x in g.boxImage k, ‖gridError g u x‖ ^ 2 ∂d.measure) ≤
        P * C * δ ^ 2 * ∫ p in g.box k, derivativeDensity f p := by
    let err (p : Coordinates) := ‖f p - g.average u k‖ ^ 2
    have hEq (p : g.chart.domain) (hp : p.val ∈ g.box k) :
        ‖gridError g u (g.chart.chartMap p)‖ ^ 2 = err p.val := by
      rw [gridError, quotientBump_apply, gridApproximate_of_mem g u ⟨p, hp, rfl⟩]
      simp [err, f, localizedFunction, liftScalar, g.chart.upper_domain p.property, Chart.chartMap]
    have herr : ContinuousOn err upper := (hf.continuousOn.sub continuousOn_const).norm.pow 2
    have hweight : ContinuousOn (fun p : Coordinates => 1 / p 2 ^ 3) upper :=
      continuousOn_const.div ((continuous_apply 2).pow 3).continuousOn
        (fun p hp => pow_ne_zero _ (ne_of_gt hp))
    rw [show g.boxImage k = g.chart.chartMap '' (Subtype.val ⁻¹' g.box k) from rfl,
      setIntegral_chart d g.chart (gridBox_measurable g k) ((hsub k).trans hSc) _ err hEq]
    calc
      _ ≤ ∫ p in g.box k, P * err p := by
        refine setIntegral_mono_on ?_ ?_ (gridBox_measurable g k) ?_
        · exact ((hweight.mul herr).mono (hSc.trans g.chart.upper_domain)
            |>.integrableOn_compact (μ := volume) hS).mono_set (hsub k)
        · exact (((continuousOn_const (c := P)).mul herr).mono (hSc.trans g.chart.upper_domain)
            |>.integrableOn_compact (μ := volume) hS).mono_set (hsub k)
        · exact fun p hp => mul_le_mul_of_nonneg_right (hρ p (hsub k hp)) (sq_nonneg _)
      _ = P * ∫ p in g.box k, err p := integral_const_mul _ _
      _ ≤ P * (C * δ ^ 2 * ∫ p in g.box k, derivativeDensity f p) := by
        apply mul_le_mul_of_nonneg_left _ hP
        have he : g.box k = BoxSpec.box (g.lower k) (g.upperCorner k) := by
          ext
          simp [ChartGrid.box, BoxSpec.box]
        have hm : g.average u k = BoxSpec.boxMean (g.lower k) (g.upperCorner k) f := by
          simp only [ChartGrid.average, BoxSpec.boxMean, he, f, localizedFunction]
        simpa only [err, he, hm] using hbox hδ (g.side k) isOpen_upper_core
          ((hclose k).trans (hSc.trans g.chart.upper_domain)) hf
      _ = _ := by ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ k, g.boxImage k)
    (fun x hx => by simp [gridError_zero g u hcover hx]),
    integral_iUnion_fintype (gridBoxImage_measurable g) (gridBoxImage_disjoint g)
      (fun _ => (gridError_memLp h d g hu).norm.integrable_sq.integrableOn)]
  calc
    _ ≤ ∑ k, P * C * δ ^ 2 * ∫ p in g.box k, derivativeDensity f p :=
      Finset.sum_le_sum fun k _ => hcell k
    _ = P * C * δ ^ 2 * ∫ p in ⋃ k, g.box k, derivativeDensity f p := by
      rw [integral_iUnion_fintype (gridBox_measurable g) g.disjoint
        (fun k => hderiv.mono_set (hsub k)), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hderiv (ae_of_all _ (derivativeDensity_nonneg f))
        (ae_of_all _ (Set.iUnion_subset hsub))) (by positivity)

private theorem norm_sq_sum_le {n : ℕ} (f : Fin n → ℂ) :
    ‖∑ i, f i‖ ^ 2 ≤ (n : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖f i‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun i => ‖f i‖)

private theorem integral_coreError_le {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {K : Set (OrbitSpace H)} (hK : MeasurableSet K) {δ : ℝ} {n : ℕ}
    (grids : Fin n → ChartGrid H δ) (E : Fin n → ℝ)
    {u : OrbitSpace H → ℂ} (hu : SmoothTest u)
    (hpart : ∀ x ∈ K, ∑ j, quotientBump (grids j).chart (grids j).cutoff x = 1)
    (herr : ∀ j, (∫ x, ‖gridError (grids j) u x‖ ^ 2 ∂d.measure) ≤ E j) :
    (∫ x in K, ‖u x - ∑ j, (grids j).approximate u x‖ ^ 2 ∂d.measure) ≤
      (n : ℝ) * ∑ j, E j := by
  classical
  have hI (j : Fin n) : Integrable (fun x => ‖gridError (grids j) u x‖ ^ 2) d.measure :=
    (gridError_memLp h d (grids j) hu).norm.integrable_sq
  have hbound (x : OrbitSpace H) : ‖∑ j, gridError (grids j) u x‖ ^ 2 ≤
      (n : ℝ) * ∑ j, ‖gridError (grids j) u x‖ ^ 2 := norm_sq_sum_le _
  have hsum (x : OrbitSpace H) (hx : x ∈ K) :
      u x - (∑ j, (grids j).approximate u x) = ∑ j, gridError (grids j) u x := by
    simp only [gridError, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hpart x hx, Complex.ofReal_one, one_mul]
  have hmem : MemLp (fun x => ∑ j, gridError (grids j) u x) 2 d.measure :=
    memLp_finsetSum Finset.univ fun j _ => gridError_memLp h d (grids j) hu
  have hright : Integrable (fun x => (n : ℝ) * ∑ j, ‖gridError (grids j) u x‖ ^ 2) d.measure :=
    (integrable_finsetSum _ fun j _ => hI j).const_mul _
  -- The integral comparison uses the restricted measure and then the full measure.
  calc
    _ ≤ ∫ x in K, (n : ℝ) * ∑ j, ‖gridError (grids j) u x‖ ^ 2 ∂d.measure := by
      rw [setIntegral_congr_fun hK (fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hsum x hx))]
      exact setIntegral_mono_on hmem.norm.integrable_sq.integrableOn hright.integrableOn hK
        (fun x _ => hbound x)
    _ ≤ ∫ x, (n : ℝ) * ∑ j, ‖gridError (grids j) u x‖ ^ 2 ∂d.measure :=
      setIntegral_le_integral hright (ae_of_all _ fun _ => by positivity)
    _ = (n : ℝ) * ∑ j, ∫ x, ‖gridError (grids j) u x‖ ^ 2 ∂d.measure := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => hI j]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => herr j) (by positivity)

private theorem gradientLp_norm_sq {H : Subgroup Group} {d : VolumeFrame H}
    (v : GradientL2 d) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂d.measure := by
  apply Complex.ofReal_injective
  calc
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = ∫ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) ∂d.measure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ⟪v x, v x⟫_ℂ = ((‖v x‖ ^ 2 : ℝ) : ℂ)
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
    _ = _ := integral_complex_ofReal

private theorem smoothGraph_norm_sq {H : Subgroup Group} {d : VolumeFrame H}
    {u : OrbitSpace H → ℂ} {w : OrbitSpace H → Gradient}
    (hu : MemLp u 2 d.measure) (hw : MemLp w 2 d.measure) :
    ‖(WithLp.toLp 2 (hu.toLp u, hw.toLp w) : Ambient d)‖ ^ 2 =
      ∫ x, (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂d.measure := by
  rw [WithLp.prod_norm_sq_eq_of_L2, integral_add hu.norm.integrable_sq hw.norm.integrable_sq]
  change ‖hu.toLp u‖ ^ 2 + ‖hw.toLp w‖ ^ 2 = _
  rw [complexLp_norm_sq, gradientLp_norm_sq]
  congr 1
  · exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx => congrArg (fun v : ℂ => ‖v‖ ^ 2) hx)
  · exact integral_congr_ae (hw.coeFn_toLp.mono fun x hx => congrArg (fun v : Gradient => ‖v‖ ^ 2) hx)

set_option maxHeartbeats 1000000 in
/-- Compact-core approximation, conditional on the independent Euclidean box estimate. -/
theorem core_grid_conditional (hbox : BoxSpec.boxPoincareStatement) : coreStatement := by
  classical
  intro H m geom T hT d e Y hY
  let : T2Space (OrbitSpace H) := geom.2.2.1.1
  let K := (tail e Y)ᶜ
  have hK : IsCompact K := compact_truncation e (by linarith) (by linarith)
  obtain ⟨C, hC, hbox⟩ := hbox 3
  obtain ⟨n, c, b, hb, N, _, hKN, hpart⟩ := normalized_cutoff_cover geom hK
  choose S hS hSc hgrid using fun j => exists_chartGrid (c j) (b j)
    (hb j).1 (hb j).2.1 (hb j).2.2
  choose D hD hder using fun j => setIntegral_chartDerivative_le d (c j) (hb j).1 (hS j) (hSc j)
  have hPexists (j : Fin n) : ∃ P : ℝ, 0 ≤ P ∧ ∀ p ∈ S j, 1 / p 2 ^ 3 ≤ P := by
    have hh : ContinuousOn (fun p : Coordinates => 1 / p 2 ^ 3) (S j) :=
      continuousOn_const.div ((continuous_apply 2).pow 3).continuousOn
        (fun p hp => pow_ne_zero _ (ne_of_gt ((c j).upper_domain (hSc j hp))))
    obtain ⟨P, hP⟩ := (hS j).exists_bound_of_continuousOn hh
    refine ⟨max P 0, le_max_right _ _, fun p hp => ?_⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hP p hp).trans (le_max_left _ _))
  choose P hP hρ using hPexists
  let C' := (n : ℝ) * ∑ j, P j * C * D j
  refine ⟨C', mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hP j) hC) (hD j)), fun δ hδ => ?_⟩
  choose grids hc hg hclose hcover using fun j => hgrid j δ hδ
  obtain ⟨A, hA, hAE⟩ := exists_coreApproximation geom.2.2.1 d hK grids
  let A' := A.comp (scalarMap d)
  refine ⟨n, grids, A', ?_, ?_, ?_, ?_⟩
  · let : FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := hA
    exact Submodule.finiteDimensional_of_le
      (LinearMap.range_comp_le_range (scalarMap d).toLinearMap A.toLinearMap)
  · intro u
    filter_upwards [ae_restrict_of_ae (hAE (scalarMap d u)),
      ae_restrict_mem (μ := d.measure) hK.isClosed.measurableSet] with x hx hxK
    rw [Set.indicator_of_mem hxK] at hx
    exact hx
  · intro u
    have ht : MeasurableSet (tail e Y) := by simpa [K] using hK.isClosed.measurableSet.compl
    filter_upwards [ae_restrict_of_ae (hAE (scalarMap d u)),
      ae_restrict_mem (μ := d.measure) ht] with x hx hxK
    rw [Set.indicator_of_notMem (show x ∉ K from fun h => h hxK)] at hx
    exact hx
  · let hμ : d.measure.restrict K ≤ (1 : ℝ≥0∞) • d.measure := by
      simpa using (Measure.restrict_le_self : d.measure.restrict K ≤ d.measure)
    let R : ScalarL2 d →L[ℝ] Lp ℂ 2 (d.measure.restrict K) := Lp.LpToLpOfMeasureLeSMul (by simp) hμ
    let r (a : Ambient d) := R (a.fst - A a.fst)
    have hfst : Continuous (fun a : Ambient d => a.fst) := WithLp.continuous_fst 2 _ _
    have hr : Continuous r := R.continuous.comp (hfst.sub (A.continuous.comp hfst))
    have hrEq (z : ScalarL2 d) :
        ‖R (z - A z)‖ ^ 2 = ∫ x in K, ‖z x - A z x‖ ^ 2 ∂d.measure := by
      rw [complexLp_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hμ (z - A z),
        ae_restrict_of_ae (Lp.coeFn_sub z (A z))] with x hx hx'
      rw [hx, hx']
      rfl
    have hclosed : IsClosed {a : Ambient d | ‖r a‖ ^ 2 ≤ C' * δ ^ 2 * ‖a‖ ^ 2} :=
      isClosed_le (hr.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
    have hdense : closure {a | SmoothGraph d a} ⊆
        {a : Ambient d | ‖r a‖ ^ 2 ≤ C' * δ ^ 2 * ‖a‖ ^ 2} := by
      apply hclosed.closure_subset_iff.mpr
      rintro _ ⟨u, w, hmu, hmw, hu, hw, rfl⟩
      let z := hmu.toLp u
      change ‖R (z - A z)‖ ^ 2 ≤ _
      rw [hrEq, smoothGraph_norm_sq]
      have hae : (fun x => ‖z x - A z x‖ ^ 2) =ᵐ[d.measure.restrict K]
          (fun x => ‖u x - ∑ j, (grids j).approximate u x‖ ^ 2) := by
        filter_upwards [ae_restrict_of_ae (hAE z), ae_restrict_of_ae hmu.coeFn_toLp,
          ae_restrict_mem (μ := d.measure) hK.isClosed.measurableSet] with x hx hu' hxK
        rw [Set.indicator_of_mem hxK] at hx
        have hz : z x = u x := hu'
        have hg' (j : Fin n) :
            (grids j).approximate (fun y => z y) = (grids j).approximate u :=
          gridApproximate_congr d (grids j) hmu.coeFn_toLp
        simp only [hz, hx, hg']
      rw [integral_congr_ae hae]
      let L := ∫ x, (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂d.measure
      have he (j : Fin n) :
          (∫ x, ‖gridError (grids j) u x‖ ^ 2 ∂d.measure) ≤
              P j * C * D j * (δ ^ 2 * L) := by
        have hle := gridError_le geom.2.2.1 d hC hbox (hS j) (hP j)
          hδ (grids j) (by rw [hc]; exact hSc j) (hρ j) (hclose j) (by rw [hg]; exact hcover j) hu
        refine hle.trans ?_
        rw [hg]
        calc
          _ ≤ P j * C * δ ^ 2 * (D j * L) := mul_le_mul_of_nonneg_left
            (hder j u w hu hw hmu hmw) (mul_nonneg (mul_nonneg (hP j) hC) (sq_nonneg _))
          _ = _ := by ring
      have hp (x : OrbitSpace H) (hx : x ∈ K) :
          ∑ j, quotientBump (grids j).chart (grids j).cutoff x = 1 := by
        simp_rw [hc, hg]
        exact hpart x (hKN hx)
      refine (integral_coreError_le geom.2.2.1 d (K := K) hK.isClosed.measurableSet grids _ hu hp he).trans ?_
      change (n : ℝ) * (∑ j, (P j * C * D j) * (δ ^ 2 * L)) ≤ C' * δ ^ 2 * L
      rw [← Finset.sum_mul]
      dsimp only [C']
      simp only [mul_assoc, le_refl]
    intro u
    have hmem := hdense (by
      rw [← energySubmodule_eq_closure d]
      exact u.property)
    change ‖r u.val‖ ^ 2 ≤ C' * δ ^ 2 * ‖u.val‖ ^ 2 at hmem
    change (∫ x in K, ‖u.val.fst x - A u.val.fst x‖ ^ 2 ∂d.measure) ≤
      C' * δ ^ 2 * ‖u.val‖ ^ 2
    rw [← hrEq]
    exact hmem

end
end LocalUniformity.Eisenstein.ZEnergy

theorem _root_.«LocalUniformity».«Eisenstein».«ZEnergy».«core_grid» : _root_.«LocalUniformity».«Eisenstein».«ZEnergySpec».«coreStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZEnergy».«core_grid_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZEnergy».«box_poincare»)

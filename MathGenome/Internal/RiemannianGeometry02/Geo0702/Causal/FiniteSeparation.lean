import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.FiniteSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.TangentBundleData
open P202.CurveData (speed velocity)
open P202.MetricData (RiemannianMetric tangentNorm tangentStructure)
open P202.Geometry.SmoothMetrics (tangentNorm_nonneg tangentNorm_eq_zero_iff tangentNorm_smul)
open Specs.Geo0702.Causal.Conventions (LorentzMetric)
open Specs.Geo0702.Causal.FiniteSeparation
open Set Filter MeasureTheory
open scoped Topology

open private integral_congr_Ioo lorentzianSpeed_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem closedCausalArcConstant : ClosedCausalArcConstant.{u} := by
  intro n M _ S X hX c a b hc hend t ht
  let : T2Space M := S.topologicalManifold.hausdorff
  change c t = c a
  by_contra hne
  obtain ⟨V, hV, ha, hsub⟩ := hX (c a) ({c t} : Set M)ᶜ
    isClosed_singleton.isOpen_compl (by simpa using Ne.symm hne)
  exact (hsub (hV.2 a b c hc ha (hend ▸ ha) ht)) rfl

theorem causalReachable_antisymm : CausalReachableAntisymm.{u} := by
  intro n M _ S X hX p q hpq hqp
  obtain ⟨a, b, c, hc, hca, hcb⟩ := hpq
  obtain ⟨l, r, d, hd, hdl, hdr⟩ := hqp
  let z := r - l + b
  let e := fun t => d (1 * t + (l - b))
  have hb : 1 * b + (l - b) = l := by ring
  have hz : 1 * z + (l - b) = r := by dsimp [z]; ring
  have hbz : b ≤ z := by dsimp [z]; linarith [hd.1]
  have he : IsFutureCausalOn X.timeOrientation e b z :=
    (causal_affine (m := 1) (k := l - b) hbz zero_lt_one (by rwa [hb, hz])).1
  have hmatch : c b = e b := by simpa only [e, hb, hdl] using hcb
  have hj := causal_join hc he hmatch
  let j := Specs.Geo0702.Causal.ArcRules.join c e b
  have hja : j a = p := by
    simpa [j, Specs.Geo0702.Causal.ArcRules.join, hc.1] using hca
  have hjb : j b = q := by simpa [j, Specs.Geo0702.Causal.ArcRules.join] using hcb
  have hjz : j z = p := by
    by_cases hzb : z ≤ b
    · have hzb' := le_antisymm hzb hbz
      have hez : e z = p := by simpa only [e, hz] using hdr
      simpa [j, Specs.Geo0702.Causal.ArcRules.join, hzb', hmatch] using hez
    · rw [show j z = e z from ite_eq_right hzb]
      simpa only [e, hz] using hdr
  have h := closedCausalArcConstant X hX hj (hja.trans hjz.symm) ⟨hc.1, hbz⟩
  change j b = j a at h
  exact hja.symm.trans (h.symm.trans hjb)

noncomputable local instance : TopologicalSpace (TotalSpace S) := (tangentStructure S).topology

private theorem lorentzNorm_smul (g : LorentzMetric S) (p : M)
    (v : TangentSpace S p) (k : ℝ) :
    Real.sqrt (-g.toPseudoMetric.form p (k • v) (k • v)) =
      |k| * Real.sqrt (-g.toPseudoMetric.form p v v) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show -(k * (k * g.toPseudoMetric.form p v v)) =
    k ^ 2 * (-g.toPseudoMetric.form p v v) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]

private theorem exists_speed_neighborhood (g : LorentzMetric S) (h : RiemannianMetric S)
    (p : M) : ∃ U : Set M, ∃ A : ℝ, IsOpen U ∧ p ∈ U ∧ 0 ≤ A ∧
      ∀ q ∈ U, ∀ v : TangentSpace S q,
        Real.sqrt (-g.toPseudoMetric.form q v v) ≤ A * tangentNorm h q v := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨D, hD, hpD, hDe⟩ := exists_compact_subset e.open_source hp
  let K := (tangentStructure S).fiberCoordinates
  obtain ⟨T, hT⟩ := SmoothManifolds.TangentBundle.locallyTrivial S (tangentStructure S) e he
  let F (z : e.source × Euclidean n) : TotalSpace S := (T.symm z).val
  have hF : Continuous F := continuous_subtype_val.comp T.symm.continuous
  have hdecode (q : e.source) (v : TangentSpace S q.val) :
      F (q, K.equiv e he q.val q.property v) = ⟨q.val, v⟩ := by
    let z : projection S ⁻¹' e.source := ⟨⟨q.val, v⟩, q.property⟩
    have hz : T z = (q, K.equiv e he q.val q.property v) :=
      Prod.ext (Subtype.ext (hT z).1) (hT z).2
    change (T.symm _).val = z.val
    rw [← hz, T.symm_apply_apply]
  let N (z : e.source × Euclidean n) := tangentNorm h (F z).1 (F z).2
  let L (z : e.source × Euclidean n) :=
    Real.sqrt (-g.toPseudoMetric.form (F z).1 (F z).2 (F z).2)
  have hpair (m : Geo0701.PseudoMetricData.Specs.PseudoMetric S) :
      Continuous (fun z => m.form (F z).1 (F z).2 (F z).2) :=
    continuous_iff_continuousAt.mpr fun _ =>
      ConeTopology.continuousAt_pairing m (fun z => (F z).1) (fun z => (F z).2)
        (fun z => (F z).2) hF.continuousAt hF.continuousAt
  have hN : Continuous N :=
    Real.continuous_sqrt.comp (hpair (Geo0701.PseudoMetricData.Specs.ofRiemannian h))
  have hL : Continuous L := Real.continuous_sqrt.comp (hpair g.toPseudoMetric).neg
  let W := Metric.sphere (0 : Euclidean n) 1
  let D' : Set e.source := Subtype.val ⁻¹' D
  have hD' : IsCompact D' := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hD (by
    rwa [Subtype.range_coe])
  have hunit {w : Euclidean n} : w ∈ W ↔ ‖w‖ = 1 := by
    simp only [W, Metric.mem_sphere, dist_zero_right]
  have hnonzero (z : e.source × Euclidean n) (hz : z ∈ D' ×ˢ W) : N z ≠ 0 := by
    obtain ⟨q, w⟩ := z
    let v := (K.equiv e he q.val q.property).symm w
    have hv : K.equiv e he q.val q.property v = w := LinearEquiv.apply_symm_apply _ _
    change tangentNorm h (F (q, w)).1 (F (q, w)).2 ≠ 0
    rw [← hv, hdecode]
    intro hzero
    change tangentNorm h q.val v = 0 at hzero
    rw [(tangentNorm_eq_zero_iff h _ _).mp hzero, map_zero] at hv
    have hw := hunit.mp hz.2
    simp [← hv] at hw
  have hratio : ContinuousOn (fun z => L z / N z) (D' ×ˢ W) :=
    hL.continuousOn.div hN.continuousOn hnonzero
  obtain ⟨A, hA⟩ := (hD'.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hratio
  refine ⟨interior D, max 0 A, isOpen_interior, hpD, le_max_left _ _, ?_⟩
  intro q hq v
  by_cases hv0 : v = 0
  · simp [hv0]
  let x : e.source := ⟨q, hDe (interior_subset hq)⟩
  let E := K.equiv e he q x.property
  let r := ‖E v‖
  have hr : 0 < r := norm_pos_iff.mpr (fun hz => hv0 (E.injective (hz.trans (map_zero E).symm)))
  let u := r⁻¹ • v
  have hu : ‖E u‖ = 1 := by
    rw [show u = r⁻¹ • v from rfl, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hx : (x, E u) ∈ D' ×ˢ W := ⟨show q ∈ D from interior_subset hq, hunit.mpr hu⟩
  have hn : 0 < N (x, E u) := lt_of_le_of_ne (tangentNorm_nonneg h _ _) (hnonzero _ hx).symm
  have hle : L (x, E u) ≤ max 0 A * N (x, E u) :=
    (div_le_iff₀ hn).mp ((le_abs_self _).trans ((hA _ hx).trans (le_max_right _ _)))
  change Real.sqrt (-g.toPseudoMetric.form (F (x, E u)).1 (F (x, E u)).2 (F (x, E u)).2) ≤
    max 0 A * tangentNorm h (F (x, E u)).1 (F (x, E u)).2 at hle
  rw [hdecode] at hle
  change Real.sqrt (-g.toPseudoMetric.form q u u) ≤ max 0 A * tangentNorm h q u at hle
  rw [show u = r⁻¹ • v from rfl, lorentzNorm_smul, tangentNorm_smul,
    abs_of_pos (inv_pos.mpr hr), mul_left_comm (max 0 A)] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr hr)

theorem compactSpeedComparison : CompactSpeedComparison.{u} := by
  intro n M _ S g h K hK
  classical
  choose U A hOpen hmem hA hlocal using exists_speed_neighborhood g h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hOpen
    (fun p _ => mem_iUnion.mpr ⟨p, hmem p⟩)
  refine ⟨∑ p ∈ s, A p, Finset.sum_nonneg (fun p _ => hA p), ?_⟩
  intro p hp v
  obtain ⟨q, hqs, hq⟩ := mem_iUnion₂.mp (hs hp)
  exact (hlocal q p hq v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hA j) hqs) (tangentNorm_nonneg h _ _))

private theorem connector_mapsTo_diamond (X : Spacetime S) {p q : M} {c : ℝ → M} {a b : ℝ}
    (hc : IsFutureCausalOn X.timeOrientation c a b) (ha : c a = p) (hb : c b = q) :
    MapsTo c (Icc a b) (causalDiamond X p q) := by
  intro t ht
  exact ⟨⟨a, t, c, causal_restrict hc le_rfl ht.1 ht.2, ha, rfl⟩,
    ⟨t, b, c, causal_restrict hc ht.1 ht.2 le_rfl, rfl, hb⟩⟩

private theorem realCausalLengths_bddAbove (X : Spacetime S) (hX : GloballyHyperbolic X)
    (p q : M) : BddAbove (realCausalLengths X p q) := by
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  let K := causalDiamond X p q
  obtain ⟨A, hA, hspeed⟩ := compactSpeedComparison X.metric h K (hX.2 p q)
  obtain ⟨B, _, hlen⟩ := compactLengthBound X hX.1 h K (hX.2 p q)
  refine ⟨A * B, ?_⟩
  rintro _ ⟨a, b, c, hc, ha, hb, rfl⟩
  have hmap := connector_mapsTo_diamond X hc ha hb
  obtain ⟨hh, hg⟩ := speeds_intervalIntegrable hc.1 hc.2.1
  have hae : lorentzianSpeed X.metric.toPseudoMetric c ≤ᵐ[volume.restrict (Icc a b)]
      (fun t => A * speed h c t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hspeed (c t) (hmap ht) (velocity S c t)
  calc
    lorentzianLength X.metric.toPseudoMetric c a b ≤ ∫ t in a..b, A * speed h c t :=
      intervalIntegral.integral_mono_ae_restrict hc.1 (hg X.metric) ((hh h).const_mul A) hae
    _ = A * (∫ t in a..b, speed h c t) := intervalIntegral.integral_const_mul _ _
    _ ≤ A * B := mul_le_mul_of_nonneg_left (hlen c a b hc hmap) hA

private theorem timeSeparation_eq_sSup_image (X : Spacetime S) (p q : M) :
    Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation X p q =
      sSup (ENNReal.ofReal '' realCausalLengths X p q) := by
  unfold Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation
  congr 1
  ext L
  constructor
  · rintro ⟨a, b, c, hc, ha, hb, rfl⟩
    exact ⟨_, ⟨a, b, c, hc, ha, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, b, c, hc, ha, hb, rfl⟩, rfl⟩
    exact ⟨a, b, c, hc, ha, hb, rfl⟩

theorem timeSeparation_lt_top : TimeSeparationFinite.{u} := by
  intro n M _ S X hX p q
  obtain ⟨B, hB⟩ := realCausalLengths_bddAbove X hX p q
  rw [timeSeparation_eq_sSup_image]
  exact lt_of_le_of_lt (sSup_le (by
    rintro _ ⟨L, hL, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hB hL))) ENNReal.ofReal_lt_top

theorem timeSeparation_self : TimeSeparationSelf.{u} := by
  intro n M _ S X hX p
  rw [timeSeparation_eq_sSup_image]
  apply le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨_, ⟨a, b, c, hc, ha, hb, rfl⟩, rfl⟩
  have hconst := closedCausalArcConstant X hX hc (ha.trans hb.symm)
  have hzero : Specs.Geo0702.Causal.Conventions.lorentzianLength
      X.metric.toPseudoMetric c a b = 0 := by
    unfold Specs.Geo0702.Causal.Conventions.lorentzianLength
    rw [integral_congr_Ioo hc.1
      (j := Specs.Geo0702.Causal.Conventions.lorentzianSpeed
        X.metric.toPseudoMetric (fun _ => c a)) ?_]
    · simp [Specs.Geo0702.Causal.Conventions.lorentzianSpeed,
        P202.Geometry.PiecewiseCurves.velocity_const]
    filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t ht htab
    exact lorentzianSpeed_congr ht.1
      (mem_of_superset (Icc_mem_nhds htab.1 htab.2) (fun s hs => hconst hs))
  simp [hzero]

theorem timeSeparation_eq_realSup : TimeSeparationRealSup.{u} := by
  intro n M _ S X hX p q
  have hB := realCausalLengths_bddAbove X hX p q
  refine ⟨hB, ?_, ?_⟩
  · by_cases hne : (realCausalLengths X p q).Nonempty
    · have htop := (timeSeparation_lt_top X hX p q).ne
      have hle : ∀ L ∈ realCausalLengths X p q, ENNReal.ofReal L ≤
          Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation X p q := by
        intro L hL
        rw [timeSeparation_eq_sSup_image]
        exact le_sSup ⟨L, hL, rfl⟩
      apply le_antisymm
      · rw [timeSeparation_eq_sSup_image]
        apply sSup_le
        rintro _ ⟨L, hL, rfl⟩
        exact ENNReal.ofReal_le_ofReal (le_csSup hB hL)
      · rw [← ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        apply csSup_le hne
        rintro _ ⟨a, b, c, hc, ha, hb, rfl⟩
        have hnonneg : 0 ≤ Specs.Geo0702.Causal.Conventions.lorentzianLength
            X.metric.toPseudoMetric c a b :=
          intervalIntegral.integral_nonneg_of_forall hc.1 (fun _ => Real.sqrt_nonneg _)
        simpa only [ENNReal.toReal_ofReal hnonneg] using
          ENNReal.toReal_mono htop (hle _ ⟨a, b, c, hc, ha, hb, rfl⟩)
    · rw [timeSeparation_eq_sSup_image, Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · intro hn
    have hempty : realCausalLengths X p q = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨_, a, b, c, hc, ha, hb, _⟩
      exact hn ⟨a, b, c, hc, ha, hb⟩
    rw [hempty, Real.sSup_empty]

end Geo0702.Causal

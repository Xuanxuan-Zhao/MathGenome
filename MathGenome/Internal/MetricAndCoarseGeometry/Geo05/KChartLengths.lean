import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KEndpointCharts
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartLengths
import Batteries.Tactic.OpenPrivate

/-! Length estimates in the metric Cartan–Hadamard endpoint charts. -/

open Filter Set unitInterval
open scoped BigOperators ENNReal Topology

namespace Geo05.KChartLengths

open ChartMeshSpec (meshTime)
open EndpointChartSpec (Samples)
open KGridUpdate (Fixed IsUpdate edgeLength polygonalLength)
open LocalGeodesic (endpoint)

open private order_pos time_le edge_span from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KEndpointCharts

universe u

variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

/-- Real length on the full parameter interval of a based local geodesic. -/
noncomputable abbrev length := @ChartLengthSpec.length

private theorem length_eq_polygonal (G : KChartGrid o δ n) {c : LocalGeodesic o}
    {p : Fin (n + 1) → X} (hc : EndpointChartSpec.Interpolates p c) :
    length c = polygonalLength p := by
  obtain ⟨v, hv⟩ := c.property.2
  let q : Path o (endpoint c) := ⟨c.val, c.property.1, rfl⟩
  have hn := order_pos G
  have hedge (i : Fin n) : edgeLength p i = v * (1 / n) := by
    obtain ⟨s, hs⟩ := hc i
    have he : ∀ t : I, q.subpath (meshTime i.castSucc) (meshTime i.succ) t = s.val t := hs
    have hfun : ((q.subpath (meshTime i.castSucc) (meshTime i.succ)).extend : ℝ → X) =
        s.val.extend := by
      funext t
      exact he _
    have hl := KLocalJoins.subpathLength q hv (meshTime i.castSucc) (meshTime i.succ)
    have hle : (meshTime i.castSucc : ℝ) ≤ (meshTime i.succ : ℝ) :=
      time_le hn (by simp)
    change curveLength (q.subpath (meshTime i.castSucc) (meshTime i.succ)).extend 0 1 = _ at hl
    rw [hfun, curveLength_geodesicSegment s, edist_dist, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle), edge_span hn] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (mul_nonneg hv.1 (one_div_nonneg.mpr hn.le))).mp hl
  change (pathLength q).toReal = ∑ i : Fin n, edgeLength p i
  rw [KLocalJoins.length q hv, ENNReal.toReal_ofReal hv.1]
  simp only [hedge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn.ne']

private theorem polygonalLength_continuous :
    Continuous (polygonalLength (X := X) (n := n)) := by
  change Continuous (fun p : Fin (n + 1) → X => ∑ i : Fin n, dist (p i.castSucc) (p i.succ))
  exact continuous_finsetSum _ fun i _ => (continuous_apply i.castSucc).dist (continuous_apply i.succ)

private theorem polygonalLength_replaceLast (G : KChartGrid o δ n)
    (p : Fin (n + 1) → X) (y : X) :
    polygonalLength (Function.update p (Fin.last n) y) ≤
      polygonalLength p + dist (p (Fin.last n)) y := by
  have hn := G.order_ge_two
  let last : Fin n := ⟨n - 1, by omega⟩
  let q := Function.update p (Fin.last n) y
  have hcast (i : Fin n) : i.castSucc ≠ Fin.last n := by
    intro hi
    have h := congrArg Fin.val hi
    simp at h
    omega
  have hlast : last.succ = Fin.last n := by
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  have hother (i : Fin n) (hi : i ∈ Finset.univ.erase last) : i.succ ≠ Fin.last n := by
    intro he
    have h := congrArg Fin.val (he.trans hlast.symm)
    have h' : i = last := Fin.ext (Nat.succ.inj h)
    exact (Finset.mem_erase.mp hi).1 h'
  have hedge (i : Fin n) (hi : i ∈ Finset.univ.erase last) :
      edgeLength q i = edgeLength p i := by
    change dist (q i.castSucc) (q i.succ) = _
    simp [q, Function.update_of_ne (hother i hi),
      GridUpdateSpec.edgeLength]
  have hb : edgeLength q last ≤ edgeLength p last + dist (p (Fin.last n)) y := by
    change dist (q last.castSucc) (q last.succ) ≤ dist (p last.castSucc) (p last.succ) + _
    simpa [q, hlast, Function.update_of_ne (hcast last)] using
      dist_triangle (p last.castSucc) (p (Fin.last n)) y
  change (∑ i : Fin n, edgeLength q i) ≤ (∑ i : Fin n, edgeLength p i) + _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last),
    ← Finset.sum_erase_add _ (edgeLength p) (Finset.mem_univ last),
    Finset.sum_congr rfl hedge, add_assoc]
  exact add_le_add_right hb _

private theorem polygonalLength_fixed_le [CompleteSpace X] (G : KChartGrid o δ n)
    {y : X} {p a₀ : Fin (n + 1) → X} (hp : G.MidpointEquations y p)
    (ha₀ : Fixed G y a₀) : polygonalLength p ≤ polygonalLength a₀ := by
  let b : ℕ → KChartTuples.Tuple G y :=
    fun k => (KChartTuples.update G y)^[k] ⟨a₀, ha₀⟩
  let a (k : ℕ) : Fin (n + 1) → X := (b k).val
  have hs (k : ℕ) : IsUpdate (a k) (a (k + 1)) := by
    simpa only [a, b, Function.iterate_succ_apply'] using
      KChartTuples.isUpdate_update G y (b k)
  have ht := (KChartTuples.iterationConverges G hp (show Fixed G y (a 0) from ha₀) hs).2
  apply le_of_tendsto' (polygonalLength_continuous.continuousAt.tendsto.comp ht)
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (KGridUpdate.lengthNonincrease G (b k).property.1 (hs k)).trans ih

private theorem fixed_length_comparison [CompleteSpace X] (G : KChartGrid o δ n)
    {y z : X} {p q : Fin (n + 1) → X}
    (hp : G.MidpointEquations y p) (hq : G.MidpointEquations z q) :
    polygonalLength q ≤ polygonalLength p + dist y z := by
  let a₀ := Function.update p (Fin.last n) z
  have h₀ : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hn := G.order_ge_two
    have h := congrArg Fin.val he
    simp at h
    omega
  have ha : Fixed G z a₀ := by
    refine ⟨⟨?_, ?_⟩, by simp [a₀]⟩
    · simpa [a₀, Function.update_of_ne h₀] using hp.1.1
    · intro i
      by_cases hi : i = Fin.last n
      · subst i
        simpa [a₀, hq.2.1] using hq.1.2 (Fin.last n)
      · simpa [a₀, Function.update_of_ne hi] using hp.1.2 i
  exact (polygonalLength_fixed_le G hq ha).trans (by
    simpa only [a₀, hp.2.1] using polygonalLength_replaceLast G p z)

/-- Length is 1-Lipschitz in the endpoint throughout the sampled chart. -/
theorem lengthEstimate : ChartLengthSpec.lengthEstimate.{u} := by
  intro X _ _ o δ n G c hG c₁ h₁ c₂ h₂
  obtain ⟨hp, hpc⟩ := KEndpointCharts.recoverTuple G hG c₁ (Metric.mem_closedBall.mp h₁)
  obtain ⟨hq, hqc⟩ := KEndpointCharts.recoverTuple G hG c₂ (Metric.mem_closedBall.mp h₂)
  change |length c₁ - length c₂| ≤ _
  rw [length_eq_polygonal G hpc, length_eq_polygonal G hqc, abs_le]
  have hforward := fixed_length_comparison G hp hq
  have hbackward := fixed_length_comparison G hq hp
  rw [dist_comm (endpoint c₂) (endpoint c₁)] at hbackward
  exact ⟨by linarith, by linarith⟩

/-- Every based local geodesic has an endpoint chart with the length bound. -/
theorem existsChartWithLengthEstimate : ChartLengthSpec.existsChartWithLengthEstimate.{u} := by
  intro X _ _ hX hloc o c
  obtain ⟨δ, n, G, _, hs, hl⟩ := KChartMesh.meshExists hX hloc c
  have hG : Samples G c := ⟨hs, hl⟩
  exact ⟨δ, G.radius_pos, KEndpointCharts.endpointCharts G hG, lengthEstimate G hG⟩

end Geo05.KChartLengths

import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry01.Geo0701.InjectivityRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularExp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FixedAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NativeReferenceLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpacetimeExtraction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciLimitEquation

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Manifold Topology
namespace IndexGeometry.GEO12.ReferenceSlice
open _root_.IndexGeometry.GEO12.Pointed _root_.IndexGeometry.GEO12.Geometry
open FixedAtlas RicciFlow

section InjectivityRadius
open SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData
open private regular_normalChart from MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularExp

/-- The same half of the lower bound works at every point and in every
orthonormal frame, including when the injectivity radius is infinite. -/
theorem normalRadius_of_lower_bound {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : SmoothManifolds.SmoothManifold n .euclidean X}
    {m : P202.MetricData.RiemannianMetric S}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    (hc : P202.LeviCivitaData.IsLeviCivita m C) (hf : IsMaximalFamily S C F)
    {r : ℝ} (hr : 0 < r) (hinj : ENNReal.ofReal r ≤ Geo0701.InjectivityRadius.inj m F) :
    NormalBounds.NormalRadius m F (r / 2) := by
  intro p E hE
  have hρ := half_pos hr
  have hlt : ENNReal.ofReal (r / 2) < Geo0701.InjectivityRadius.injAt m F p :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)).trans_le
      (hinj.trans (iInf_le (Geo0701.InjectivityRadius.injAt m F) p))
  have hd := Geo0701.RegularExp.diffeo_ball_of_lt_inj_at m F p _ hρ hlt
  exact regular_normalChart Geo0701.EndpointInverse.local_inverse m C F hc hf p _ hρ
    ((Geo0701.RegularExp.diffeo_ball_iff S m C F hc hf p _ hρ).mp hd) E hE

/-- Apply the all-center bound to the transported metric of the original slice. -/
theorem injectivity_of_lower_bound {n : ℕ} (P : NativeReference.Presented n)
    (b : RiemannianMetric P.native) {F : CurveFamily (Phase P.S)}
    (hf : IsMaximalFamily P.S (Transport.connection b) F)
    {r : ℝ} (hr : 0 < r)
    (hinj : ENNReal.ofReal r ≤ Geo0701.InjectivityRadius.inj (Transport.metric b) F) :
    Injectivity b (r / 2) := by
  have hc := Transport.isLeviCivita b
  refine ⟨Transport.metric b, Transport.connection b, Transport.pairing_eq b, hc, ?_⟩
  exact ⟨F, hf, normalRadius_of_lower_bound hc hf hr hinj⟩

end InjectivityRadius

variable {M : Manifold} {b g : RiemannianMetric M} {C : ℝ}

theorem distance_le (hC : 0 < C)
    (h : ∀ x v, g.g x v v ≤ C * b.g x v v) (x y : M) :
    distance g x y ≤ ENNReal.ofReal (Real.sqrt C) * distance b x y := by
  have h0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC)).ne'
  unfold distance
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun c => iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => ?_
  unfold Geometry.length
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h _ _))

theorem complete_of_comparable (hb : completeMetric b)
    (hC : 0 < C) (hc : Comparable b g C) : completeMetric g := by
  let R := ENNReal.ofReal (Real.sqrt C)
  have h0 : R ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC)).ne'
  have hf : R ≠ ∞ := ENNReal.ofReal_ne_top
  have step {u v ε : ℝ≥0∞} (hu : u ≤ R * v) (hv : v < ε / R) : u < ε := by
    rw [mul_comm] at hu
    exact hu.trans_lt ((ENNReal.lt_div_iff_mul_lt (.inl h0) (.inl hf)).mp hv)
  intro x hx
  have cauchy (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, distance b (x i) (x j) < ε := by
    obtain ⟨n,hn⟩ := hx (ε / R) (ENNReal.div_pos hε.ne' hf)
    exact ⟨n,fun i hi j hj => step (distance_le hC (fun z v => (hc z v).2) _ _)
      (hn i hi j hj)⟩
  obtain ⟨y,hy⟩ := hb x cauchy
  refine ⟨y,fun ε hε => ?_⟩
  filter_upwards [hy (ε / R) (ENNReal.div_pos hε.ne' hf)] with i hi
  exact step (distance_le hC (fun z v => (hc z v).1) _ _) hi

variable {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {E : Comparison p q}
  {B G : ∀ i, RiemannianMetric (A i)}

theorem eval_tendsto (h : sliceAlong E B b) (x : M) (v w : Tangent M x) :
    Tendsto (fun i => (B i).g (E.map i x)
      (mfderiv M.model (A i).model (E.map i) x v)
      (mfderiv M.model (A i).model (E.map i) x w)) atTop (𝓝 (b.g x v w)) := by
  refine Support.SpacetimeExtraction.basisLimit
    (P := fun i => Support.SpacetimeExtraction.pull E (fun i _ => B i) i 0 x)
    (Q := b.g x) ?_ v w
  intro j k
  let z := extChartAt M.model x x
  have ht := ((h x j k).2 {z} isCompact_singleton
    (singleton_subset_iff.mpr (mem_extChartAt_target x))).2 0
  have hv := ((continuousMultilinearCurryFin0 ℝ (Model M) ℝ).continuous.tendsto _).comp
    (ht.tendsto_at (mem_singleton z))
  change Tendsto (fun i => pulledCoefficient (E.map i) (B i) x j k z) atTop
    (𝓝 (coefficient b x j k z)) at hv
  have hz : (extChartAt M.model x).symm z = x :=
    (extChartAt M.model x).left_inv (mem_extChartAt_source x)
  simp only [pulledCoefficient, coefficient] at hv
  rw [hz] at hv
  simp only [Support.SpacetimeExtraction.center] at hv
  exact hv

theorem comparable_limit (hb : sliceAlong E B b) (hg : sliceAlong E G g)
    (hc : ∀ᶠ i in atTop, Comparable (B i) (G i) C) : Comparable b g C := by
  intro x v
  have h₁ := eval_tendsto hb x v v
  have h₂ := eval_tendsto hg x v v
  constructor
  · exact le_of_tendsto_of_tendsto h₂ (tendsto_const_nhds.mul h₁)
      (hc.mono fun i hi => (hi _ _).1)
  · exact le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.mul h₂)
      (hc.mono fun i hi => (hi _ _).2)

variable {a : ℝ} {I : Set ℝ} {J : ℕ → Set ℝ}
  {F : ∀ i, ℝ → RiemannianMetric (A i)}

/-- Restriction to a compact subinterval preserves the equation at its endpoints. -/
theorem FlowData.of_exhaustion (hi : Convex ℝ I) (ha : a ∈ I) (hb : ∀ i, F i a = B i)
    (hf : ∀ i, IsFlow (F i) (J i))
    (hk : ∀ L : Set ℝ, IsCompact L → Convex ℝ L → a ∈ L → L ⊆ I →
      ∃ K : ℕ → ℝ, ∀ᶠ i in atTop, L ⊆ J i ∧ Controls (F i) L K) :
    FlowData B a I J F := by
  refine ⟨hi, ha, hb, ?_⟩
  intro L hl hc haL hL
  obtain ⟨K,hK⟩ := hk L hl hc haL hL
  refine ⟨K, ?_⟩
  filter_upwards [hK] with i hi
  refine ⟨hi.1, ⟨?_, ?_⟩, hi.2⟩
  · intro U ho X Y hx hy
    exact ((hf i).1 U ho X Y hx hy).mono (Set.prod_mono hi.1 (Subset.refl U))
  · intro t ht x v w
    exact ((hf i).2 t (hi.1 ht) x v w).mono hi.1

theorem FlowData.of_common_interval (hi : Convex ℝ I) (ha : a ∈ I)
    (hb : ∀ i, F i a = B i) (hf : ∀ i, IsFlow (F i) I)
    {K : ℕ → ℝ} (hk : ∀ i, Controls (F i) I K) :
    FlowData B a I (fun _ => I) F :=
  FlowData.of_exhaustion hi ha hb hf fun _ _ _ _ hL =>
    ⟨K, Eventually.of_forall fun i => ⟨hL, fun t ht => hk i t (hL ht)⟩⟩

theorem FlowData.exhausts (d : FlowData B a I J F) (D : Set ℝ) (hD : IsCompact D)
    (hd : D ⊆ I) : ∀ᶠ i in atTop, D ⊆ J i := by
  obtain ⟨L,hl,hc,ha,hi,he⟩ := Support.SpacetimeExtraction.slab d.1 d.2.1 hD hd
  obtain ⟨_,hk⟩ := d.2.2.2 L hl hc ha hi
  exact hk.mono fun _ h t ht => h.1 (mem_of_mem_nhdsWithin (hd ht) (he t ht))

theorem slab_estimates {n : ℕ} (hdim : ∀ i, (A i).dim = n) (d : FlowData B a I J F) :
    Support.SpacetimeExtraction.Estimates B F a I := by
  intro L hl hc ha hi
  obtain ⟨K,hK⟩ := d.2.2.2 L hl hc ha hi
  obtain ⟨R,_,H,hR,he⟩ := Support.fixedAtlas n (Metric.diam L) K
  refine ⟨R,H,hR,?_⟩
  filter_upwards [hK] with i hi
  rw [← d.2.2.1 i]
  have h := he (A i) (hdim i) (F i) L hc (fun s hs t ht => by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem hl.isBounded ht hs) hi.2.1 hi.2.2 a ha
  exact ⟨h.1,h.2.2⟩

theorem slice_restrict (hs : sliceAlong E B b) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    sliceAlong (restrict E ψ hψ) (fun i => B (ψ i)) b := by
  intro x j k
  refine ⟨(hs x j k).1,fun D hd hD => ?_⟩
  have hx := (hs x j k).2 D hd hD
  exact ⟨hψ.tendsto_atTop.eventually hx.1,fun r u hu => hψ.tendsto_atTop.eventually (hx.2 r u hu)⟩

theorem slice_unique (hb : sliceAlong E B b) (hg : sliceAlong E B g) : b = g := by
  have he : b.g = g.g := by
    funext x
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact tendsto_nhds_unique (eval_tendsto hb x v w) (eval_tendsto hg x v w)
  cases b
  cases g
  cases he
  rfl

theorem complete_slices
    {n : ℕ} (hdim : ∀ i, (A i).dim = n) (d : FlowData B a I J F)
    (hb : completeMetric b) (hs : sliceAlong E B b)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {H : ℝ → RiemannianMetric M}
    (h : ∀ t ∈ I, sliceAlong (restrict E ψ hψ) (fun i => F (ψ i) t) (H t)) :
    ∀ t ∈ I, completeMetric (H t) := by
  intro t ht
  obtain ⟨R,_,hR,hr⟩ := slab_estimates hdim d (uIcc a t) isCompact_uIcc
    (convex_uIcc _ _) left_mem_uIcc (d.1.ordConnected.uIcc_subset d.2.1 ht)
  have sub := slice_restrict hs hψ
  apply complete_of_comparable hb (zero_lt_one.trans_le hR)
  exact comparable_limit sub (h t ht) (hψ.tendsto_atTop.eventually
    (hr.mono fun _ h => h.1 t right_mem_uIcc))

/-- At the reference time the two pullback limits agree. On every compact
interval containing that time, metric comparison transfers completeness. -/
theorem finish_flow
    {n : ℕ} (hdim : ∀ i, (A i).dim = n) (d : FlowData B a I J F)
    (ref : ReferenceLimit n E B b)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {H : ℝ → RiemannianMetric M}
    (h : flowAlong (restrict E ψ hψ) (fun i => J (ψ i)) (fun i => F (ψ i)) I H) :
    H a = b ∧ ∀ t ∈ I, completeMetric (H t) := by
  obtain ⟨_,_,_,hb,hs⟩ := ref
  refine ⟨?_,complete_slices hdim d hb hs hψ h.2.1⟩
  have ha := h.2.1 a d.2.1
  simp only [d.2.2.1] at ha
  exact slice_unique ha (slice_restrict hs hψ)

theorem FlowData.subseq (d : FlowData B a I J F) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    FlowData (A := fun i => A (ψ i)) (fun i => B (ψ i)) a I
      (fun i => J (ψ i)) (fun i => F (ψ i)) := by
  refine ⟨d.1, d.2.1, fun i => d.2.2.1 (ψ i), ?_⟩
  intro L hl hconv ha hi
  obtain ⟨K,hK⟩ := d.2.2.2 L hl hconv ha hi
  exact ⟨K,hψ.tendsto_atTop.eventually hK⟩

theorem ReferenceLimit.subseq {n : ℕ} (ref : ReferenceLimit n E B b)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ReferenceLimit n (restrict E ψ hψ) (fun i => B (ψ i)) b := by
  obtain ⟨hdim,hkind,hconn,hb,hs⟩ := ref
  exact ⟨hdim,hkind,hconn,hb,slice_restrict hs hψ⟩

end IndexGeometry.GEO12.ReferenceSlice

namespace IndexGeometry.GEO12
open ReferenceSlice

/-- Smooth pointed compactness at a reference slice and, through the same
embeddings, on compact time intervals or an exhaustion by such intervals. -/
theorem resultD04_A04 : Specs.IndexGeometry.GEO12.resultD04_A04 := by
  intro n ρ hρ K A q B data
  obtain ⟨φ,M,p,b,E,hφ,ref⟩ := Support.NativeReferenceLimit.result n ρ hρ K A q B data
  refine ⟨φ,M,p,b,E,hφ,ref,?_⟩
  intro a I J F d
  have hd : ReferenceData n ρ K (A := fun i => A (φ i)) (fun i => B (φ i)) :=
    fun i => data (φ i)
  have dim := fun i => (hd i).1
  obtain ⟨ψ,hψ,H,h⟩ := Support.SpacetimeExtraction.result hρ hd ref d d.exhausts
    (slab_estimates dim d)
  obtain ⟨ha,hc⟩ := finish_flow dim d ref hψ h
  refine ⟨ψ,hψ,H,ha,?_,hc,h⟩
  exact Support.RicciLimitEquation.result (K := K) hρ (fun i => hd (ψ i))
    (ref.subseq hψ) (d.subseq hψ) h

end IndexGeometry.GEO12

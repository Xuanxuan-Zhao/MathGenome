import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedCWDominance
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.LoopSpaceCW
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods

noncomputable section

open CategoryTheory P202.Cellular P202Specs.Topology
open scoped Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.Topology

section Loops

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

/-- A based homotopy acts pointwise on paths and fixes the constant loop. -/
def loopMapHomotopy {f g : BasedMap x y} (H : f.BasedHomotopy g) :
    (loopMap f).BasedHomotopy (loopMap g) := by
  have hbase (s : I) : H (s, x) = y :=
    (H.prop' s x (Set.mem_singleton x)).trans f.point
  let G (s : I × Loops x) : Loops y :=
    ⟨⟨fun t => H (s.1, s.2 t),
        H.continuous.comp (continuous_const.prodMk s.2.continuous)⟩,
      by change H (s.1, s.2 0) = y; rw [s.2.source]; exact hbase s.1,
      by change H (s.1, s.2 1) = y; rw [s.2.target]; exact hbase s.1⟩
  have hG : Continuous G := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun p : (I × Loops x) × I => H (p.1.1, p.1.2 p.2))
    exact H.continuous.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.eval continuous_snd))
  refine ⟨⟨⟨G, hG⟩, ?_, ?_⟩, ?_⟩
  · intro p
    apply Path.ext
    funext t
    exact H.map_zero_left (p t)
  · intro p
    apply Path.ext
    funext t
    exact H.map_one_left (p t)
  · intro s p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    apply Path.ext
    funext t
    exact (hbase s).trans f.point.symm

/-- Based homotopy equivalences of spaces induce based homotopy equivalences
of their actual compact-open loop spaces. -/
def loopMapHomotopyEquiv (e : BasedHomotopyEquiv x y) :
    BasedHomotopyEquiv (loopBasepoint x) (loopBasepoint y) where
  forward := loopMap e.forward
  backward := loopMap e.backward
  left := loopMapHomotopy e.left
  right := loopMapHomotopy e.right

end Loops

/-- An open neighborhood of a strongly retracting basepoint gives an open
neighborhood of the constant loop retracting by pointwise application. -/
theorem loopSpace_neighborhood_of_strongDeformationRetract
    {X : Type u} [TopologicalSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (h : StrongDeformationRetracts {x} U) :
    ∃ V : Set (Loops x), IsOpen V ∧ StrongDeformationRetracts {Path.refl x} V := by
  obtain ⟨hsub, H, hzero, hone, hfixed⟩ := h
  let V : Set (Loops x) := {p | Set.range p ⊆ U}
  have hx : x ∈ U := hsub (Set.mem_singleton x)
  have hbase : Path.refl x ∈ V := by
    rintro _ ⟨t, rfl⟩
    exact hx
  have hV : IsOpen V :=
    (ContinuousMap.isOpen_setOfPred_range_subset hU).preimage
      (continuous_induced_dom : Continuous (fun p : Loops x => p.toContinuousMap))
  let point (p : V) (t : I) : U := ⟨p.1 t, p.2 ⟨t, rfl⟩⟩
  have hpoint : Continuous (fun p : V × I => point p.1 p.2) :=
    (continuous_subtype_val.comp continuous_fst |>.eval continuous_snd).subtype_mk _
  let move (p : V) (s : I) : Loops x :=
    ⟨⟨fun t => (H (point p t, s)).1,
        continuous_subtype_val.comp (H.continuous.comp
          ((hpoint.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))⟩,
      by
        change (H (point p 0, s)).1 = x
        rw [hfixed _ _ (Set.mem_singleton_iff.mpr p.1.source)]
        exact p.1.source,
      by
        change (H (point p 1, s)).1 = x
        rw [hfixed _ _ (Set.mem_singleton_iff.mpr p.1.target)]
        exact p.1.target⟩
  have hmove : Continuous (fun q : V × I => move q.1 q.2) := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun q : (V × I) × I => (H (point q.1.1 q.2, q.1.2)).1)
    exact continuous_subtype_val.comp (H.continuous.comp
      ((hpoint.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd))
  have hmem (q : V × I) : move q.1 q.2 ∈ V := by
    rintro _ ⟨t, rfl⟩
    exact (H (point q.1 t, q.2)).2
  let G : C(V × I, V) := ⟨fun q => ⟨move q.1 q.2, hmem q⟩, hmove.subtype_mk hmem⟩
  refine ⟨V, hV, Set.singleton_subset_iff.mpr hbase, G, ?_, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Path.ext
    funext t
    exact congrArg Subtype.val (hzero (point p t))
  · intro p
    apply Set.mem_singleton_iff.mpr
    apply Path.ext
    funext t
    exact Set.mem_singleton_iff.mp (hone (point p t))
  · intro p s hp
    apply Subtype.ext
    apply Path.ext
    funext t
    exact congrArg Subtype.val (hfixed (point p t) s (by simp [point, Set.mem_singleton_iff.mp hp]))

/-- The constant loop of a simplicial vertex is a strong deformation retract
of an open neighborhood in the ordinary compact-open loop space. -/
theorem realizationLoopSpace_constant_neighborhood (X : SSet.{u}) (a : X _⦋0⦌) :
    ∃ V : Set (Loops (vertex a)), IsOpen V ∧ StrongDeformationRetracts {Path.refl (vertex a)} V := by
  let : CWStructure (realization.obj X) := realizationCWStructure X
  obtain ⟨A, hA⟩ := realizationVertexSubcomplex a
  obtain ⟨U, hU, h⟩ := P202.Topology.subcomplexNeighborhood A
  rw [hA] at h
  exact loopSpace_neighborhood_of_strongDeformationRetract hU h

/-- Milnor's local interpolation data. Each point lies in an open set that
is preserved by the specified interpolation of pairs in that set. -/
structure LocalInterpolation (X : Type u) [TopologicalSpace X] where
  domain : Set (X × X)
  isOpen_domain : IsOpen domain
  diag : ∀ x, (x, x) ∈ domain
  line : C(domain × I, X)
  zero : ∀ p : domain, line (p, 0) = p.1.1
  one : ∀ p : domain, line (p, 1) = p.1.2
  fixed : ∀ (x : X) (t : I), line (⟨(x, x), diag x⟩, t) = x
  exists_open : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    (∀ a ∈ U, ∀ b ∈ U, (a, b) ∈ domain) ∧
    ∀ (p : domain) (t : I), p.1.1 ∈ U → p.1.2 ∈ U → line (p, t) ∈ U

namespace LocalInterpolation

open Set

variable {X : Type u} [TopologicalSpace X]

/-- Local interpolation lifts to based compact-open loops. Compactness of the
interval supplies a finite cover by compact subsets for the interpolation
neighborhood of an entire loop. -/
def loops (E : LocalInterpolation X) (x : X) : LocalInterpolation (Loops x) := by
  classical
  let D : Set (Loops x × Loops x) :=
    {p | ∀ t : I, (p.1 t, p.2 t) ∈ E.domain}
  have hopen : IsOpen D := by
    let eval (p : Loops x × Loops x) : C(I, X × X) :=
      p.1.toContinuousMap.prodMk p.2.toContinuousMap
    have heval : Continuous eval := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (continuous_fst.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.eval continuous_snd)
    have hD : D = eval ⁻¹' {f | range f ⊆ E.domain} := by
      ext p
      change (∀ t : I, (p.1 t, p.2 t) ∈ E.domain) ↔ range (eval p) ⊆ E.domain
      rw [range_subset_iff]
      rfl
    rw [hD]
    exact (ContinuousMap.isOpen_setOfPred_range_subset E.isOpen_domain).preimage heval
  have hd (p : Loops x) : (p, p) ∈ D := fun t => E.diag (p t)
  let ev (p : D) (t : I) : E.domain :=
    ⟨(p.1.1 t, p.1.2 t), p.2 t⟩
  have hev : Continuous (fun p : D × I => ev p.1 p.2) :=
    (((continuous_subtype_val.comp continuous_fst).fst.eval continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).snd.eval continuous_snd)).subtype_mk _
  let move (p : D) (s : I) : Loops x :=
    ⟨⟨fun t => E.line (ev p t, s),
        E.line.continuous.comp ((hev.comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const)⟩,
      by
        change E.line (ev p 0, s) = x
        have he : ev p 0 = ⟨(x, x), E.diag x⟩ :=
          Subtype.ext (Prod.ext p.1.1.source p.1.2.source)
        rw [he, E.fixed],
      by
        change E.line (ev p 1, s) = x
        have he : ev p 1 = ⟨(x, x), E.diag x⟩ :=
          Subtype.ext (Prod.ext p.1.1.target p.1.2.target)
        rw [he, E.fixed]⟩
  have hmove : Continuous (fun q : D × I => move q.1 q.2) := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun p : (D × I) × I => E.line (ev p.1.1 p.2, p.1.2))
    exact E.line.continuous.comp ((hev.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd)
  refine ⟨D, hopen, hd, ⟨fun p => move p.1 p.2, hmove⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    apply Path.ext
    funext t
    exact E.zero (ev p t)
  · intro p
    apply Path.ext
    funext t
    exact E.one (ev p t)
  · intro p s
    apply Path.ext
    funext t
    exact E.fixed (p t) s
  · intro p
    choose U hU hpU hpair hconv using fun t : I => E.exists_open (p t)
    let A : I → Set I := fun t => p ⁻¹' U t
    have hA (t : I) : IsOpen (A t) := (hU t).preimage p.continuous
    have hcover : (univ : Set I) ⊆ ⋃ t, A t :=
      fun t _ => mem_iUnion.mpr ⟨t, hpU t⟩
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover A hA hcover
    obtain ⟨B, hB, hBA, hcoverB⟩ := isCompact_univ.finite_compact_cover J A
      (fun t _ => hA t) hJ
    let N (t : I) : Set (Loops x) := {q | MapsTo q (B t) (U t)}
    let W : Set (Loops x) := ⋂ t ∈ J, N t
    have htest (t : I) : IsOpen (N t) :=
      (ContinuousMap.isOpen_setOfPred_mapsTo (hB t) (hU t)).preimage
        (continuous_induced_dom : Continuous (fun q : Loops x => q.toContinuousMap))
    refine ⟨W, isOpen_biInter_finset (fun t _ => htest t),
      mem_iInter.mpr (fun t => mem_iInter.mpr (fun _ => hBA t)), ?_, ?_⟩
    · intro q hq r hr t
      have ht : t ∈ ⋃ j ∈ J, B j := hcoverB ▸ mem_univ t
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      obtain ⟨hjJ, htB⟩ := mem_iUnion.mp hj
      exact hpair j (q t) ((mem_iInter.mp (mem_iInter.mp hq j) hjJ) htB)
        (r t) ((mem_iInter.mp (mem_iInter.mp hr j) hjJ) htB)
    · intro q s hq hr
      refine mem_iInter.mpr (fun t => mem_iInter.mpr (fun ht => ?_))
      intro y hy
      exact hconv t (ev q y) s ((mem_iInter.mp (mem_iInter.mp hq t) ht) hy)
        ((mem_iInter.mp (mem_iInter.mp hr t) ht) hy)

/-- A metric space has an open cover whose stars refine any given open
cover. The refining balls are indexed by their own centers. -/
theorem exists_ball_star_refinement {M : Type u} [MetricSpace M]
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) :
    ∃ R : M → ℝ, (∀ x, 0 < R x) ∧
      ∀ x, ∃ j, x ∈ U j ∧
        ∀ y, x ∈ Metric.ball y (R y) → Metric.ball y (R y) ⊆ U j := by
  let suitable (x : M) : Set ℝ :=
    {r | 0 < r ∧ r ≤ 1 ∧ ∃ j, Metric.ball x r ⊆ U j}
  have hsuitable (x : M) : (suitable x).Nonempty := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hU x) x (hx x)
    exact ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, x,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub⟩
  have hbounded (x : M) : BddAbove (suitable x) := ⟨1, fun _ hr => hr.2.1⟩
  let S (x : M) := sSup (suitable x)
  have hS (x : M) : 0 < S x := by
    obtain ⟨r, hr⟩ := hsuitable x
    exact hr.1.trans_le (le_csSup (hbounded x) hr)
  have hlarge (x : M) : ∃ r ∈ suitable x, S x / 2 < r := by
    exact exists_lt_of_lt_csSup (hsuitable x) (half_lt_self (hS x))
  refine ⟨fun x => S x / 32, fun x => div_pos (hS x) (by norm_num), ?_⟩
  intro x
  obtain ⟨r, hr, hrS⟩ := hlarge x
  obtain ⟨j, hj⟩ := hr.2.2
  refine ⟨j, hj (Metric.mem_ball_self hr.1), ?_⟩
  intro y hy z hz
  have hxy : dist x y < S y / 32 := hy
  obtain ⟨s, hs, hsS⟩ := hlarge y
  obtain ⟨k, hk⟩ := hs.2.2
  have hgood : s - dist x y ∈ suitable x := by
    refine ⟨by linarith [hS y], by linarith [dist_nonneg (x := x) (y := y), hs.2.1], k, ?_⟩
    intro w hw
    apply hk
    apply Metric.mem_ball.mpr
    have h := Metric.mem_ball.mp hw
    linarith [dist_triangle w x y]
  have hcompare : s - dist x y ≤ S x := le_csSup (hbounded x) hgood
  apply hj
  apply Metric.mem_ball.mpr
  have hzy : dist z y < S y / 32 := hz
  have hyx : dist y x = dist x y := dist_comm y x
  linarith [dist_triangle z y x, hS y]

end LocalInterpolation

namespace SimplicialMetric

open Convexity Set _root_.Topology Filter
open scoped ENNReal

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The same finitely supported barycentric points with the sup metric. -/
@[ext] structure Realization where
  point : StdSimplex ℝ V
  property : point.weights.support ∈ K.simplices

private def ofWeak (p : K.Realization) : Realization K := ⟨p.1, p.2⟩

private def finiteVector (w : V →₀ ℝ) : lp (fun _ : V => ℝ) ∞ :=
  ⟨(fun v => w v), by
    change Memℓp (fun v => w v) ∞
    exact (memℓp_zero w.hasFiniteSupport).of_exponent_ge zero_le⟩

private def weightedVector (p : Realization K) : lp (fun _ : V => ℝ) ∞ :=
  finiteVector p.1.weights

private theorem weightedVector_injective : Function.Injective (weightedVector K) := by
  intro p q h
  exact Realization.ext (StdSimplex.ext (Finsupp.ext fun v =>
    congrArg (fun f : lp (fun _ : V => ℝ) ∞ => f v) h))

instance metricSpace : MetricSpace (Realization K) :=
  MetricSpace.induced (weightedVector K) (weightedVector_injective K) inferInstance

private theorem continuous_weights : Continuous (weightedVector K : Realization K → _) :=
  continuous_induced_dom

private theorem continuous_coefficient (v : V) :
    Continuous (fun p : Realization K => p.1.weights v) := by
  exact (lp.evalCLM ℝ (fun _ : V => ℝ) ∞ v).continuous.comp (continuous_weights K)

private theorem continuous_metric_chart (s : K.Simplex) :
    Continuous (ofWeak K ∘ K.simplexChart s) := by
  classical
  rw [continuous_induced_rng]
  change Continuous (fun t => weightedVector K (ofWeak K (K.simplexChart s t)))
  have he (t : K.GeometricSimplex s) :
      weightedVector K (ofWeak K (K.simplexChart s t)) =
        ∑ v : s.1, lp.single (E := fun _ : V => ℝ) ∞ v.1 (t.weights v) := by
    apply lp.ext
    funext v
    rw [lp.coeFn_sum, Finset.sum_apply]
    change ((K.simplexChart s t).1.weights) v =
      ∑ a : s.1, lp.single (E := fun _ : V => ℝ) ∞ a.1 (t.weights a) v
    by_cases hv : v ∈ s.1
    · rw [Finset.sum_eq_single (⟨v, hv⟩ : s.1)]
      · rw [lp.single_apply, Pi.single_eq_same]
        exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective t.weights ⟨v, hv⟩
      · intro a _ ha
        rw [lp.single_apply, Pi.single_eq_of_ne]
        intro h
        exact ha (Subtype.ext h.symm)
      · simp
    · have hzero : v ∉ range (Subtype.val : s.1 → V) := by
        rintro ⟨a, rfl⟩
        exact hv a.2
      change (Finsupp.mapDomain Subtype.val t.weights) v = _
      rw [Finsupp.mapDomain_of_notMem_range _ _ hzero, Finset.sum_eq_zero]
      intro a _
      rw [lp.single_apply, Pi.single_eq_of_ne]
      intro h
      exact hv (h ▸ a.2)
  simp only [he]
  apply continuous_finsetSum
  intro v _
  have hsingle : Continuous (lp.single (E := fun _ : V => ℝ) ∞ v.1 : ℝ → lp (fun _ : V => ℝ) ∞) := by
    apply Isometry.continuous
    intro a b
    simp [edist_dist, dist_eq_norm, ← lp.single_sub, lp.norm_single]
  exact hsingle.comp (StdSimplex.continuous_weights_apply (R := ℝ) v)

/-- The identity on barycentric points, from the weak topology to the sup metric. -/
def toMetric : C(K.Realization, Realization K) where
  toFun := ofWeak K
  continuous_toFun := by
    change Continuous[⨆ s : K.Simplex, TopologicalSpace.coinduced (K.simplexChart s)
      inferInstance, _] (ofWeak K)
    rw [continuous_iSup_dom]
    intro s
    exact continuous_coinduced_dom.mpr (continuous_metric_chart K s)

private def height (p : Realization K) : ℝ := ‖weightedVector K p‖ / 2

private theorem height_pos (p : Realization K) : 0 < height K p := by
  obtain ⟨v, hv⟩ := p.1.support_weights_nonempty
  have hn : weightedVector K p ≠ 0 := by
    intro h
    exact (Finsupp.mem_support_iff.mp hv)
      (congrArg (fun f : lp (fun _ : V => ℝ) ∞ => f v) h)
  exact half_pos (norm_pos_iff.mpr hn)

private def cut (p : Realization K) : V →₀ ℝ :=
  Finsupp.onFinset p.1.weights.support (fun v => max (p.1.weights v - height K p) 0)
    (by
      intro v hv
      by_contra h
      rw [Finsupp.notMem_support_iff.mp h, max_eq_right (by linarith [height_pos K p])] at hv
      exact hv rfl)

private theorem cut_apply (p : Realization K) (v : V) :
    cut K p v = max (p.1.weights v - height K p) 0 := rfl

private theorem cut_support (p : Realization K) : (cut K p).support ⊆ p.1.weights.support :=
  Finsupp.support_onFinset_subset

private theorem cut_total_pos (p : Realization K) :
    0 < (cut K p).sum (fun _ r => r) := by
  have hv : ∃ v, height K p < p.1.weights v := by
    by_contra! h
    have hnorm : ‖weightedVector K p‖ ≤ height K p := by
      apply lp.norm_le_of_forall_le (height_pos K p).le
      intro v
      change ‖p.1.weights v‖ ≤ height K p
      simpa [Real.norm_eq_abs, abs_of_nonneg (p.1.nonneg v)] using h v
    linarith [height_pos K p, show height K p = ‖weightedVector K p‖ / 2 from rfl]
  obtain ⟨v, hv⟩ := hv
  have hvpos : 0 < cut K p v := by
    rw [cut_apply]
    exact (sub_pos.mpr hv).trans_le (le_max_left _ _)
  exact Finset.sum_pos' (fun w _ => by rw [cut_apply]; exact le_max_right _ _)
    ⟨v, Finsupp.mem_support_iff.mpr hvpos.ne', hvpos⟩

private def trim (p : Realization K) : K.Realization := by
  let w : StdSimplex ℝ V :=
    { weights := ((cut K p).sum (fun _ r => r))⁻¹ • cut K p
      nonneg := fun v => mul_nonneg (inv_nonneg.mpr (cut_total_pos K p).le)
        (show 0 ≤ cut K p v by rw [cut_apply]; exact le_max_right _ _)
      total := by
        rw [Finsupp.sum_smul_index (fun _ => rfl)]
        simp only [Finsupp.sum, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (cut_total_pos K p).ne' }
  have hs : w.weights.support ⊆ p.1.weights.support :=
    Finsupp.support_smul.trans (cut_support K p)
  exact ⟨w, K.face p.2 hs w.support_weights_nonempty⟩

private theorem trim_coefficient (p : Realization K) (v : V) :
    (trim K p).1.weights v =
      ((cut K p).sum (fun _ r => r))⁻¹ * max (p.1.weights v - height K p) 0 := rfl

private theorem trim_support (p : Realization K) :
    (trim K p).1.weights.support ⊆ p.1.weights.support :=
  Finsupp.support_smul.trans (cut_support K p)

private theorem continuous_height : Continuous (height K) :=
  (continuous_weights K).norm.div_const _

private theorem cut_local_support (p : Realization K) :
    ∀ᶠ q in 𝓝 p, (cut K q).support ⊆ p.1.weights.support := by
  have hclose : ∀ᶠ q in 𝓝 p, dist (weightedVector K q) (weightedVector K p) < height K q := by
    apply (isOpen_lt ((continuous_weights K).dist continuous_const) (continuous_height K)).mem_nhds
    simpa only [mem_ofPred_eq, dist_self] using height_pos K p
  filter_upwards [hclose] with q hq v hv
  by_contra h
  have hd : ‖weightedVector K q v - weightedVector K p v‖ ≤
      dist (weightedVector K q) (weightedVector K p) := by
    rw [dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedVector K q - weightedVector K p) v
  have hz : weightedVector K p v = 0 := Finsupp.notMem_support_iff.mp h
  have hle : q.1.weights v ≤ height K q := by
    rw [hz, sub_zero] at hd
    change ‖q.1.weights v‖ ≤ _ at hd
    rw [Real.norm_eq_abs, abs_of_nonneg (q.1.nonneg v)] at hd
    exact (hd.trans_lt hq).le
  exact Finsupp.mem_support_iff.mp hv (by rw [cut_apply, max_eq_right (sub_nonpos.mpr hle)])

private theorem continuous_cut_total :
    Continuous (fun p : Realization K => (cut K p).sum (fun _ r => r)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have he : (fun q : Realization K => (cut K q).sum (fun _ r => r)) =ᶠ[𝓝 p]
      fun q => ∑ v ∈ p.1.weights.support, max (q.1.weights v - height K q) 0 := by
    filter_upwards [cut_local_support K p] with q hq
    rw [Finsupp.sum_of_support_subset _ hq _ (fun _ _ => rfl)]
    rfl
  refine (Continuous.continuousAt ?_).congr he.symm
  exact continuous_finsetSum _ (fun v _ =>
    ((continuous_coefficient K v).sub (continuous_height K)).max continuous_const)

private theorem continuous_trim_coefficient (v : V) :
    Continuous (fun p : Realization K => (trim K p).1.weights v) := by
  simp only [trim_coefficient]
  exact ((continuous_cut_total K).inv₀ (fun p => (cut_total_pos K p).ne')).mul
    (((continuous_coefficient K v).sub (continuous_height K)).max continuous_const)

/-- Continuity into a weak realization at a point follows from continuity
of coordinates and a common finite simplex on a neighborhood. -/
private theorem continuousAt_of_supported {T : Type v} [TopologicalSpace T]
    (f : T → K.Realization) (p : T) (s : K.Simplex)
    (hs : ∀ᶠ q in 𝓝 p, (f q).1.weights.support ⊆ s.1)
    (hc : ∀ v, ContinuousAt (fun q => (f q).1.weights v) p) : ContinuousAt f p := by
  classical
  let e := P202.Topology.simplicialChartEmbedding K s
  let S := range (K.simplexChart s)
  have hS : ∀ᶠ q in 𝓝 p, f q ∈ S :=
    hs.mono fun q h => (P202.Topology.simplicialChart_range K s (f q)).mpr h
  have hp : f p ∈ S := hS.self_of_nhds
  let g (q : T) : S := if h : f q ∈ S then ⟨f q, h⟩ else ⟨f p, hp⟩
  let g' := e.toHomeomorph.symm ∘ g
  have hchart (q : T) (hq : f q ∈ S) : K.simplexChart s (g' q) = f q := by
    change ((e.toHomeomorph (e.toHomeomorph.symm (g q))) : K.Realization) = f q
    rw [Homeomorph.apply_symm_apply]
    simp [g, hq]
  have hcoord (v : s.1) :
      (fun q => (g' q).weights v) =ᶠ[𝓝 p] (fun q => (f q).1.weights v.1) := by
    filter_upwards [hS] with q hq
    rw [← hchart q hq]
    exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective (g' q).weights v).symm
  have hcont : ContinuousAt g' p := by
    apply (P202.Topology.finiteSimplexTopology s.1).isInducing.continuousAt_iff.mpr
    exact continuousAt_pi.mpr (fun v => (hc v.1).congr (hcoord v).symm)
  exact ((P202.Topology.simplicialChartContinuous K s).continuousAt.comp hcont).congr
    (hS.mono hchart)

private theorem continuous_trim : Continuous (trim K) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply continuousAt_of_supported K _ p ⟨p.1.weights.support, p.2⟩
  · exact (cut_local_support K p).mono (fun q hq => Finsupp.support_smul.trans hq)
  · exact fun v => (continuous_trim_coefficient K v).continuousAt

private def weakMotion (q : Realization K × I) : K.Realization := by
  classical
  let w : StdSimplex ℝ V := convexCombPair (1 - (q.2 : ℝ)) (q.2 : ℝ)
    (sub_nonneg.mpr q.2.2.2) q.2.2.1 (by ring) q.1.1 (trim K q.1).1
  have hw : w.weights.support ⊆ q.1.1.weights.support := by
    dsimp [w]
    rw [StdSimplex.weights_convexCombPair]
    exact Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul
      (Finsupp.support_smul.trans (trim_support K q.1)))
  exact ⟨w, K.face q.1.2 hw w.support_weights_nonempty⟩

private theorem weakMotion_weights (q : Realization K × I) :
    (weakMotion K q).1.weights =
      (1 - (q.2 : ℝ)) • q.1.1.weights + (q.2 : ℝ) • (trim K q.1).1.weights :=
  StdSimplex.weights_convexCombPair _ _ _ _ _ _ _

private theorem weakMotion_support (q : Realization K × I) :
    (weakMotion K q).1.weights.support ⊆ q.1.1.weights.support := by
  classical
  rw [weakMotion_weights]
  exact Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul
    (Finsupp.support_smul.trans (trim_support K q.1)))

private theorem continuous_weakMotion_coefficient (v : V) :
    Continuous (fun q => (weakMotion K q).1.weights v) := by
  simp only [weakMotion_weights, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have ht : Continuous (fun q : Realization K × I => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).mul ((continuous_coefficient K v).comp continuous_fst)).add
    (ht.mul ((continuous_trim_coefficient K v).comp continuous_fst))

set_option maxHeartbeats 800000 in
private theorem continuous_weakMotion_in_charts :
    Continuous (fun q : K.Realization × I => weakMotion K (toMetric K q.1, q.2)) := by
  let chart (q : Σ s : K.Simplex, K.GeometricSimplex s) : K.Realization :=
    K.simplexChart q.1 q.2
  have hchart : IsQuotientMap chart := by
    refine ⟨⟨?_⟩, ?_⟩
    · ext U
      change IsOpen U ↔ IsOpen (chart ⁻¹' U)
      rw [P202.Topology.simplicialWeakTopology K U, isOpen_sigma_iff]
      rfl
    · intro p
      obtain ⟨t, ht⟩ := (P202.Topology.simplicialChart_range K ⟨p.1.weights.support, p.2⟩ p).mpr
        (Finset.Subset.refl _)
      exact ⟨⟨⟨p.1.weights.support, p.2⟩, t⟩, ht⟩
  refine hchart.continuous_lift_prod_left (g := fun q : K.Realization × I =>
    weakMotion K (toMetric K q.1, q.2)) ?_
  change Continuous (fun q : (Σ s : K.Simplex, K.GeometricSimplex s) × I =>
    weakMotion K (toMetric K (chart q.1), q.2))
  have hs (s : K.Simplex) : Continuous (fun q : K.GeometricSimplex s × I =>
      weakMotion K (toMetric K (K.simplexChart s q.1), q.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply continuousAt_of_supported K _ p s
    · exact Eventually.of_forall fun q =>
        (weakMotion_support K _).trans
          ((P202.Topology.simplicialChart_range K s (K.simplexChart s q.1)).mp ⟨q.1, rfl⟩)
    · intro v
      exact ((continuous_weakMotion_coefficient K v).comp
        (((continuous_metric_chart K s).comp continuous_fst).prodMk continuous_snd)).continuousAt
  let F (q : Σ s : K.Simplex, K.GeometricSimplex s) : C(I, K.Realization) :=
    ⟨(fun p : K.GeometricSimplex q.1 × I =>
        weakMotion K (toMetric K (K.simplexChart q.1 p.1), p.2)) ∘ (fun t => (q.2, t)),
      (hs q.1).comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := by
    rw [continuous_sigma_iff]
    intro s
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hs s)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

private theorem continuous_metricMotion :
    Continuous (fun q => toMetric K (weakMotion K q)) := by
  rw [continuous_induced_rng]
  change Continuous (fun q => weightedVector K (toMetric K (weakMotion K q)))
  have he (q : Realization K × I) :
      weightedVector K (toMetric K (weakMotion K q)) =
        (1 - (q.2 : ℝ)) • weightedVector K q.1 +
          (q.2 : ℝ) • weightedVector K (toMetric K (trim K q.1)) := by
    apply lp.ext
    funext v
    change (weakMotion K q).1.weights v =
      (1 - (q.2 : ℝ)) * q.1.1.weights v + (q.2 : ℝ) * (trim K q.1).1.weights v
    rw [weakMotion_weights, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
    rfl
  simp only [he]
  have ht : Continuous (fun q : Realization K × I => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).smul ((continuous_weights K).comp continuous_fst)).add
    (ht.smul ((continuous_weights K).comp
      ((toMetric K).continuous.comp ((continuous_trim K).comp continuous_fst))))

private theorem weakMotion_zero (p : Realization K) :
    weakMotion K (p, 0) = ⟨p.1, p.2⟩ := by
  apply Subtype.ext
  apply StdSimplex.ext
  simp [weakMotion_weights]

private theorem weakMotion_one (p : Realization K) :
    weakMotion K (p, 1) = trim K p := by
  apply Subtype.ext
  apply StdSimplex.ext
  simp [weakMotion_weights]

private theorem point_eq_single_of_support {w : StdSimplex ℝ V} {a : V}
    (h : w.weights.support ⊆ {a}) : w = StdSimplex.single a := by
  classical
  have hval : w.weights a = 1 := by
    have hsum := Finsupp.sum_of_support_subset w.weights h (fun _ r => r) (fun _ _ => rfl)
    simpa using hsum.symm
  apply StdSimplex.ext
  ext v
  by_cases hv : v = a
  · subst v
    simpa using hval
  · have hz : w.weights v = 0 :=
      Finsupp.notMem_support_iff.mp (fun ht => hv (Finset.mem_singleton.mp (h ht)))
    simp [StdSimplex.single, hv, hz]

set_option maxHeartbeats 800000 in
/-- The identity from the weak realization to the metric realization is a
pointed homotopy equivalence at each simplicial vertex. -/
def basedHomotopyEquiv (a : V) (ha : ({a} : Finset V) ∈ K.simplices) :
    let p : K.Realization := ⟨StdSimplex.single a, by simpa [StdSimplex.single] using ha⟩
    BasedHomotopyEquiv p (toMetric K p) := by
  intro p
  have hs : p.1.weights.support = {a} := by simp [p, StdSimplex.single]
  have htrim : trim K (toMetric K p) = p := by
    apply Subtype.ext
    change _ = StdSimplex.single a
    apply point_eq_single_of_support
    exact (trim_support K (toMetric K p)).trans hs.subset
  have hfix (t : I) : weakMotion K (toMetric K p, t) = p := by
    apply Subtype.ext
    change _ = StdSimplex.single a
    apply point_eq_single_of_support
    exact (weakMotion_support K _).trans hs.subset
  let f : BasedMap p (toMetric K p) := ⟨toMetric K, rfl⟩
  let g : BasedMap (toMetric K p) p := ⟨⟨trim K, continuous_trim K⟩, htrim⟩
  refine ⟨f, g, ?_, ?_⟩
  · apply ContinuousMap.HomotopyRel.symm
    let W : C(I × K.Realization, K.Realization) :=
      ⟨(fun q : K.Realization × I => weakMotion K (toMetric K q.1, q.2)) ∘ Prod.swap,
        (continuous_weakMotion_in_charts K).comp continuous_swap⟩
    refine ⟨⟨W, ?_, ?_⟩, ?_⟩
    · exact fun z => weakMotion_zero K (toMetric K z)
    · exact fun z => weakMotion_one K (toMetric K z)
    · intro t z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact hfix t
  · apply ContinuousMap.HomotopyRel.symm
    let W : C(I × Realization K, Realization K) :=
      ⟨(fun q : Realization K × I => toMetric K (weakMotion K q)) ∘ Prod.swap,
        (continuous_metricMotion K).comp continuous_swap⟩
    refine ⟨⟨W, ?_, ?_⟩, ?_⟩
    · intro z
      exact congrArg (toMetric K) (weakMotion_zero K z)
    · intro z
      exact congrArg (toMetric K) (weakMotion_one K z)
    · intro t z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact congrArg (toMetric K) (hfix t)

private def overlapWeights (q : Realization K × Realization K) : V →₀ ℝ :=
  q.1.1.weights ⊓ q.2.1.weights

private theorem overlap_apply (q : Realization K × Realization K) (v : V) :
    overlapWeights K q v = min (q.1.1.weights v) (q.2.1.weights v) := rfl

private theorem overlap_nonneg (q : Realization K × Realization K) (v : V) :
    0 ≤ overlapWeights K q v :=
  le_min (q.1.1.nonneg v) (q.2.1.nonneg v)

private theorem overlap_support (q : Realization K × Realization K) :
    (overlapWeights K q).support ⊆ q.1.1.weights.support ∧
      (overlapWeights K q).support ⊆ q.2.1.weights.support := by
  constructor
  · intro v hv
    by_contra h
    rw [Finsupp.notMem_support_iff] at h
    exact (Finsupp.mem_support_iff.mp hv) (by
      rw [overlap_apply, h]
      exact min_eq_left (q.2.1.nonneg v))
  · intro v hv
    by_contra h
    rw [Finsupp.notMem_support_iff] at h
    exact (Finsupp.mem_support_iff.mp hv) (by
      rw [overlap_apply, h]
      exact min_eq_right (q.1.1.nonneg v))

private def overlapMass (q : Realization K × Realization K) : ℝ :=
  (overlapWeights K q).sum (fun _ r => r)

private theorem overlap_truncation_bounds
    (q : Realization K × Realization K) (S : Finset V) :
    (∑ i ∈ S, overlapWeights K q i) ≤ overlapMass K q ∧
      overlapMass K q ≤ (∑ i ∈ S, overlapWeights K q i) + (1 - ∑ i ∈ S, q.1.1.weights i) := by
  classical
  let T := S ∪ q.1.1.weights.support
  have hST : S ⊆ T := Finset.subset_union_left
  have hqT : q.1.1.weights.support ⊆ T := Finset.subset_union_right
  have hoT := (overlap_support K q).1.trans hqT
  have hm : overlapMass K q = ∑ i ∈ T, overlapWeights K q i :=
    Finsupp.sum_of_support_subset _ hoT _ (fun _ _ => rfl)
  have hw : (1 : ℝ) = ∑ i ∈ T, q.1.1.weights i :=
    q.1.1.total.symm.trans (Finsupp.sum_of_support_subset _ hqT _ (fun _ _ => rfl))
  rw [hm, hw, ← Finset.sum_sdiff hST (f := overlapWeights K q),
    ← Finset.sum_sdiff hST (f := q.1.1.weights)]
  have hn : 0 ≤ ∑ i ∈ T \ S, overlapWeights K q i :=
    Finset.sum_nonneg (fun i _ => overlap_nonneg K q i)
  have hb : (∑ i ∈ T \ S, overlapWeights K q i) ≤ ∑ i ∈ T \ S, q.1.1.weights i :=
    Finset.sum_le_sum (fun i _ => min_le_left _ _)
  constructor <;> linarith

private theorem continuous_overlapMass : Continuous (overlapMass K) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let S := p.1.1.weights.support
  let low (q : Realization K × Realization K) := ∑ i ∈ S, overlapWeights K q i
  let high (q : Realization K × Realization K) := low q + (1 - ∑ i ∈ S, q.1.1.weights i)
  have hlo : Continuous low :=
    continuous_finsetSum _ (fun i _ => ((continuous_coefficient K i).comp continuous_fst).min
      ((continuous_coefficient K i).comp continuous_snd))
  have hhi : Continuous high :=
    hlo.add (continuous_const.sub (continuous_finsetSum _ (fun i _ =>
      (continuous_coefficient K i).comp continuous_fst)))
  have heq : low p = overlapMass K p :=
    (Finsupp.sum_of_support_subset _ (overlap_support K p).1 (fun _ r => r)
      (fun _ _ => rfl)).symm
  have htotal : (∑ i ∈ S, p.1.1.weights i) = 1 := p.1.1.total
  have heq' : high p = overlapMass K p := by simp [high, htotal, heq]
  have hlo' : Tendsto low (𝓝 p) (𝓝 (overlapMass K p)) := by
    rw [← heq]
    exact hlo.continuousAt
  have hhi' : Tendsto high (𝓝 p) (𝓝 (overlapMass K p)) := by
    rw [← heq']
    exact hhi.continuousAt
  change Tendsto (overlapMass K) (𝓝 p) (𝓝 (overlapMass K p))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo' hhi'
  · exact fun q => (overlap_truncation_bounds K q S).1
  · exact fun q => (overlap_truncation_bounds K q S).2

private theorem continuous_overlapVector :
    Continuous (fun q => finiteVector (overlapWeights K q)) := by
  apply (LipschitzWith.continuous (K := 1))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  apply lp.norm_le_of_forall_le dist_nonneg
  intro i
  change |min (p.1.1.weights i) (p.2.1.weights i) -
      min (q.1.1.weights i) (q.2.1.weights i)| ≤ _
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  change max _ _ ≤ max (dist (weightedVector K p.1) (weightedVector K q.1))
    (dist (weightedVector K p.2) (weightedVector K q.2))
  rw [dist_eq_norm, dist_eq_norm]
  exact max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (weightedVector K p.1 - weightedVector K q.1) i)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedVector K p.2 - weightedVector K q.2) i)

private def commonSupport : Set (Realization K × Realization K) := {q | 0 < overlapMass K q}

private def center (p : commonSupport K) : Realization K := by
  let w : StdSimplex ℝ V :=
    { weights := (overlapMass K p.1)⁻¹ • overlapWeights K p.1
      nonneg := fun v => mul_nonneg (inv_nonneg.mpr p.2.le) (overlap_nonneg K p.1 v)
      total := by
        rw [Finsupp.sum_smul_index (fun _ => rfl)]
        simp only [Finsupp.sum, ← Finset.mul_sum]
        exact inv_mul_cancel₀ p.2.ne' }
  exact ⟨w, K.face p.1.1.2 (Finsupp.support_smul.trans (overlap_support K p.1).1)
    w.support_weights_nonempty⟩

private theorem center_weights (p : commonSupport K) :
    (center K p).1.weights = (overlapMass K p.1)⁻¹ • overlapWeights K p.1 := rfl

private theorem center_support (p : commonSupport K) :
    (center K p).1.weights.support ⊆ p.1.1.1.weights.support ∧
      (center K p).1.weights.support ⊆ p.1.2.1.weights.support := by
  rw [center_weights]
  exact ⟨Finsupp.support_smul.trans (overlap_support K p.1).1,
    Finsupp.support_smul.trans (overlap_support K p.1).2⟩

private theorem continuous_center : Continuous (center K) := by
  rw [continuous_induced_rng]
  change Continuous (fun p : commonSupport K => weightedVector K (center K p))
  have h (p : commonSupport K) :
      weightedVector K (center K p) =
        (overlapMass K p.1)⁻¹ • finiteVector (overlapWeights K p.1) := by
    apply lp.ext
    funext v
    rfl
  simp only [h]
  exact (((continuous_overlapMass K).comp continuous_subtype_val).inv₀
    (fun p => p.2.ne')).smul ((continuous_overlapVector K).comp continuous_subtype_val)

private def segment (p q : Realization K)
    (h : q.1.weights.support ⊆ p.1.weights.support) (t : I) : Realization K := by
  classical
  let w : StdSimplex ℝ V := convexCombPair (1 - (t : ℝ)) (t : ℝ)
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring) p.1 q.1
  have hw : w.weights.support ⊆ p.1.weights.support := by
    dsimp [w]
    rw [StdSimplex.weights_convexCombPair]
    exact Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul
      (Finsupp.support_smul.trans h))
  exact ⟨w, K.face p.2 hw w.support_weights_nonempty⟩

private theorem segment_vector (p q : Realization K) (h) (t : I) :
    weightedVector K (segment K p q h t) =
      (1 - (t : ℝ)) • weightedVector K p + (t : ℝ) • weightedVector K q := by
  apply lp.ext
  funext v
  change (convexCombPair (1 - (t : ℝ)) (t : ℝ) _ _ _ p.1 q.1).weights v = _
  rw [StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  rfl

private theorem segment_star (p q : Realization K) (h) (t : I) (v : V)
    (hp : 0 < p.1.weights v) (hq : 0 < q.1.weights v) :
    0 < (segment K p q h t).1.weights v := by
  have he := congrArg (fun w : lp (fun _ : V => ℝ) ∞ => w v) (segment_vector K p q h t)
  change (segment K p q h t).1.weights v =
    (1 - (t : ℝ)) * p.1.weights v + (t : ℝ) * q.1.weights v at he
  rw [he]
  rcases eq_or_lt_of_le t.2.1 with hz | ht
  · simp [← hz, hp]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hp.le) (mul_pos ht hq)

private def segmentHomotopy (f g : C(commonSupport K, Realization K))
    (h : ∀ p, (g p).1.weights.support ⊆ (f p).1.weights.support) : f.Homotopy g := by
  let S (q : I × commonSupport K) := segment K (f q.2) (g q.2) (h q.2) q.1
  have hS : Continuous S := by
    rw [continuous_induced_rng]
    change Continuous fun q => weightedVector K (S q)
    have he (q : I × commonSupport K) :
        weightedVector K (S q) =
          (1 - (q.1 : ℝ)) • weightedVector K (f q.2) +
            (q.1 : ℝ) • weightedVector K (g q.2) :=
      segment_vector K _ _ _ _
    simp only [he]
    have ht : Continuous (fun q : I × commonSupport K => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul ((continuous_weights K).comp
      (f.continuous.comp continuous_snd))).add
      (ht.smul ((continuous_weights K).comp (g.continuous.comp continuous_snd)))
  refine ⟨⟨S, hS⟩, ?_, ?_⟩
  · intro p
    apply weightedVector_injective K
    change weightedVector K (segment K (f p) (g p) (h p) 0) = _
    rw [segment_vector]
    simp
  · intro p
    apply weightedVector_injective K
    change weightedVector K (segment K (f p) (g p) (h p) 1) = _
    rw [segment_vector]
    simp

private theorem center_star (p : commonSupport K) (v : V)
    (h₁ : 0 < p.1.1.1.weights v) (h₂ : 0 < p.1.2.1.weights v) :
    0 < (center K p).1.weights v :=
  mul_pos (inv_pos.mpr p.2) (lt_min h₁ h₂)

private theorem commonSupport_of_star (p q : Realization K) (v : V)
    (h₁ : 0 < p.1.weights v) (h₂ : 0 < q.1.weights v) :
    (p, q) ∈ commonSupport K := by
  have hpos : 0 < overlapWeights K (p, q) v := lt_min h₁ h₂
  exact Finset.sum_pos' (fun i _ => overlap_nonneg K (p, q) i)
    ⟨v, Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩

private theorem center_diag (p : commonSupport K) (h : p.1.1 = p.1.2) :
    center K p = p.1.1 := by
  have ho : overlapWeights K p.1 = p.1.1.1.weights := by
    unfold overlapWeights
    rw [← h, inf_idem]
  have hm : overlapMass K p.1 = 1 := by rw [overlapMass, ho, StdSimplex.total]
  apply Realization.ext
  apply StdSimplex.ext
  simp [center_weights, hm, ho]

private theorem segment_eq_of_eq (p q : Realization K) (hs) (h : q = p) (t : I) :
    segment K p q hs t = p := by
  apply weightedVector_injective K
  rw [segment_vector, h, ← add_smul, sub_add_cancel, one_smul]

set_option maxHeartbeats 800000 in
/-- Milnor's interpolation for the metric realization via normalized common
barycentric weights. All open stars are preserved by the interpolation. -/
def localInterpolation : LocalInterpolation (Realization K) := by
  let f : C(commonSupport K, Realization K) := ⟨fun p => p.1.1, continuous_subtype_val.fst⟩
  let g : C(commonSupport K, Realization K) := ⟨fun p => p.1.2, continuous_subtype_val.snd⟩
  let m : C(commonSupport K, Realization K) := ⟨center K, continuous_center K⟩
  let L := segmentHomotopy K f m (fun p => (center_support K p).1)
  let R := segmentHomotopy K g m (fun p => (center_support K p).2)
  let H := L.trans R.symm
  have hd (p : Realization K) : (p, p) ∈ commonSupport K := by
    obtain ⟨v, hv⟩ := p.1.support_weights_nonempty
    have hpos := lt_of_le_of_ne (p.1.nonneg v) (Finsupp.mem_support_iff.mp hv).symm
    exact commonSupport_of_star K p p v hpos hpos
  refine ⟨commonSupport K, isOpen_lt continuous_const (continuous_overlapMass K),
    hd, ⟨H ∘ Prod.swap, H.continuous.comp continuous_swap⟩, H.map_zero_left, H.map_one_left,
    ?_, ?_⟩
  · intro p t
    let r : commonSupport K := ⟨(p, p), hd p⟩
    have hm : center K r = p := center_diag K r rfl
    have hL (s : I) : L (s, r) = p := by
      change segment K p (center K r) (center_support K r).1 s = p
      exact segment_eq_of_eq K p (center K r) _ hm s
    have hR (s : I) : R (s, r) = p := by
      change segment K p (center K r) (center_support K r).2 s = p
      exact segment_eq_of_eq K p (center K r) _ hm s
    change H (t, r) = p
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hL _
    · rw [ContinuousMap.Homotopy.symm_apply]
      exact hR _
  · intro p
    obtain ⟨v, hv⟩ := p.1.support_weights_nonempty
    let U : Set (Realization K) := {q | 0 < q.1.weights v}
    refine ⟨U, isOpen_lt continuous_const (continuous_coefficient K v),
      lt_of_le_of_ne (p.1.nonneg v) (Finsupp.mem_support_iff.mp hv).symm,
      fun q hq r hr => commonSupport_of_star K q r v hq hr, ?_⟩
    intro q t hq₁ hq₂
    have hc := center_star K q v hq₁ hq₂
    have hL (s : I) : 0 < (L (s, q)).1.weights v := by
      change 0 < (segment K _ _ (center_support K q).1 s).1.weights v
      exact segment_star K _ _ _ s v hq₁ hc
    have hR (s : I) : 0 < (R (s, q)).1.weights v := by
      change 0 < (segment K _ _ (center_support K q).2 s).1.weights v
      exact segment_star K _ _ _ s v hq₂ hc
    change 0 < (H (t, q)).1.weights v
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hL _
    · rw [ContinuousMap.Homotopy.symm_apply]
      exact hR _

/-- The uniform metric on the loop space of the metric realization induces
the endpoint-fixed compact-open topology. -/
@[instance_reducible] def loopMetric (p : Realization K) : MetricSpace (Loops p) :=
  MetricSpace.induced (fun f : Loops p => f.toContinuousMap)
    (fun _ _ h => Path.ext (funext fun t => ContinuousMap.congr_fun h t)) inferInstance

theorem loopMetric_topology (p : Realization K) :
    (loopMetric K p).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Loops p)) := rfl

/-- Local interpolation in every component of the actual loop space of
the metric realization. -/
def loopInterpolation (p : Realization K) : LocalInterpolation (Loops p) :=
  (localInterpolation K).loops p

end SimplicialMetric

namespace CoverNerve

open Convexity Set Filter

variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- The nerve with one vertex for each nonempty member of the cover. A simplex
records a finite nonempty family with a common point. -/
def complex (U : J → Set X) : AbstractSimplicialComplex J where
  simplices := {S | S.Nonempty ∧ ∃ x, ∀ i ∈ S, x ∈ U i}
  nonempty := fun _ h => h.1
  face := by
    rintro S T ⟨_, x, hx⟩ hTS hT
    exact ⟨hT, x, fun i hi => hx i (hTS hi)⟩

private def weights (ρ : PartitionOfUnity J X univ) (x : X) : StdSimplex ℝ J :=
  { weights := Finsupp.onFinset (ρ.finsupport x) (fun j => ρ j x)
      (fun _ hj => ρ.mem_finsupport x |>.mpr hj)
    nonneg := fun j => ρ.nonneg j x
    total := (Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset (fun _ r => r)
      (fun _ _ => rfl)).trans (ρ.sum_finsupport (mem_univ x)) }

private theorem weighted_support_mem {U : J → Set X} {ρ : PartitionOfUnity J X univ}
    (hρ : ρ.IsSubordinate U) {x : X} {i : J} (hi : i ∈ (weights ρ x).weights.support) :
    x ∈ U i :=
  hρ i (subset_closure (Finsupp.mem_support_iff.mp hi))

/-- A subordinate partition gives a continuous map to the weak realization
of the nerve, with its support in cover members containing the point. -/
def partitionMap {U : J → Set X} (hU : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity J X univ) (hρ : ρ.IsSubordinate U) :
    C(X, (complex U).Realization) := by
  let p (x : X) : (complex U).Realization :=
    ⟨weights ρ x, (weights ρ x).support_weights_nonempty, x,
      fun _ hi => weighted_support_mem hρ hi⟩
  refine ⟨p, continuous_iff_continuousAt.mpr ?_⟩
  intro x
  obtain ⟨F, N, hNx, hNU, hN⟩ := ρ.exists_finset_nhds_support_subset hρ hU x
  have hxN : x ∈ N := mem_of_mem_nhds hNx
  have hF : (p x).1.weights.support ⊆ F :=
    fun i hi => hN x hxN (Finsupp.mem_support_iff.mp hi)
  let s : (complex U).Simplex :=
    ⟨F, (p x).1.support_weights_nonempty.mono hF, x,
      fun i hi => mem_iInter.mp (mem_iInter.mp (hNU hxN) i) hi⟩
  apply SimplicialMetric.continuousAt_of_supported (complex U) p x s
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ N from hNx).mono fun y hy i hi =>
      hN y hy (Finsupp.mem_support_iff.mp hi)
  · exact fun i => (ρ i).continuous.continuousAt

/-- A designated member containing the basepoint can receive the entire
weight at that point. The support property holds throughout the space. -/
theorem exists_basedPartitionMap [NormalSpace X] [ParacompactSpace X] [T1Space X]
    (U : J → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i)
    (x : X) (j : J) (hj : x ∈ U j) :
    let y : (complex U).Realization :=
      ⟨StdSimplex.single j, by
        simp [complex, StdSimplex.single]
        exact ⟨x, hj⟩⟩
    ∃ f : BasedMap x y, ∀ z i, i ∈ (f.map z).1.weights.support → z ∈ U i := by
  classical
  intro y
  let U' (i : J) := if i = j then U i else U i \ {x}
  have hU' (i : J) : IsOpen (U' i) := by
    dsimp [U']
    split_ifs
    · exact hU i
    · exact (hU i).sdiff isClosed_singleton
  have hincl (i : J) : U' i ⊆ U i := by
    dsimp [U']
    split_ifs
    · exact Subset.rfl
    · exact sdiff_subset
  have hcover' : (univ : Set X) ⊆ ⋃ i, U' i := by
    intro z hz
    by_cases he : z = x
    · subst z
      exact mem_iUnion.mpr ⟨j, by simpa [U'] using hj⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      dsimp [U']
      split_ifs
      · exact hi
      · exact ⟨hi, he⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U' hU' hcover'
  have hρU : ρ.IsSubordinate U := fun i => (hρ i).trans (hincl i)
  let f := partitionMap hU ρ hρU
  have hpoint : f x = y := by
    apply Subtype.ext
    change weights ρ x = StdSimplex.single j
    apply SimplicialMetric.point_eq_single_of_support
    intro i hi
    have hx := weighted_support_mem hρ hi
    by_contra h
    have hne : i ≠ j := fun h' => h (Finset.mem_singleton.mpr h')
    simp [U', hne] at hx
  exact ⟨⟨f, hpoint⟩, fun _ _ h => weighted_support_mem hρU h⟩

end CoverNerve

namespace LocalInterpolation

open Set Filter Convexity

variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- The sets preserved by an interpolation and on which it is defined for all pairs. -/
def IsConvex (E : LocalInterpolation X) (U : Set X) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, (a, b) ∈ E.domain) ∧
    ∀ (p : E.domain) (t : I), p.1.1 ∈ U → p.1.2 ∈ U → E.line (p, t) ∈ U

private def join (E : LocalInterpolation X) (a b : X) (t : I) : X := by
  classical
  exact if h : (a, b) ∈ E.domain then E.line (⟨(a, b), h⟩, t) else a

private theorem join_of_mem (E : LocalInterpolation X) {a b : X} (t : I)
    (h : (a,b) ∈ E.domain) : E.join a b t = E.line (⟨(a,b), h⟩, t) := by
  simp [join, h]

private def mass (l : List J) (w : J → ℝ) : ℝ := (l.map w).sum

private theorem mass_cons (a : J) (l : List J) (w : J → ℝ) :
    mass (a :: l) w = w a + mass l w := rfl

private theorem mass_congr (l : List J) {w z : J → ℝ}
    (h : ∀ i ∈ l, w i = z i) : mass l w = mass l z := by
  unfold mass
  congr 1
  exact List.map_congr_left h

private theorem mass_smul (l : List J) (w : J → ℝ) (c : ℝ) :
    mass l (fun i => c * w i) = c * mass l w := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => rw [mass_cons, mass_cons, ih, mul_add]

private theorem mass_nonneg (l : List J) (w : J → ℝ)
    (h : ∀ i ∈ l, 0 ≤ w i) : 0 ≤ mass l w := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact h i hi

private def hasWeight (w : J → ℝ) (a : J) : Bool := decide (w a ≠ 0)

private theorem hasWeight_eq_true {w : J → ℝ} {a : J} :
    hasWeight w a = true ↔ w a ≠ 0 := decide_eq_true_iff

private theorem mass_filter (l : List J) (w : J → ℝ) :
    mass (l.filter (hasWeight w)) w = mass l w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : w a = 0
    · rw [List.filter_cons_of_neg (fun hp => (hasWeight_eq_true.mp hp) h), ih, mass_cons, h,
        zero_add]
    · rw [List.filter_cons_of_pos (hasWeight_eq_true.mpr h), mass_cons, mass_cons, ih]

/-- Evaluate a finite list of representatives with barycentric interpolation.
The default is used for the empty list. All applications have positive mass. -/
private def interpolate (E : LocalInterpolation X) (z : X) (r : J → X)
    (w : J → ℝ) (l : List J) : X :=
  match l with
  | [] => z
  | a :: l =>
    if mass l w = 0 then r a
    else if w a = 0 then interpolate E z r w l
    else E.join (r a) (interpolate E z r w l)
      (projIcc 0 1 zero_le_one (mass l w / mass (a :: l) w))

private theorem interpolate_eq_of_weights (E : LocalInterpolation X) (z : X)
    (r : J → X) (l : List J) {w w' : J → ℝ} (h : ∀ j ∈ l, w j = w' j) :
    E.interpolate z r w l = E.interpolate z r w' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' : ∀ j ∈ l, w j = w' j := fun j hj => h j (List.mem_cons_of_mem a hj)
    simp only [interpolate, h a (List.mem_cons_self), mass_congr l h',
      mass_congr (a :: l) h, ih h']

private theorem interpolate_smul (E : LocalInterpolation X) (z : X) (r : J → X)
    (l : List J) (w : J → ℝ) {c : ℝ} (hc : c ≠ 0) :
    E.interpolate z r (fun a => c * w a) l = E.interpolate z r w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [interpolate, mass_smul, hc, ih, mul_div_mul_left]

private theorem interpolate_filter (E : LocalInterpolation X) (z : X) (r : J → X)
    (l : List J) (w : J → ℝ) (hm : mass l w ≠ 0) :
    E.interpolate z r w (l.filter (hasWeight w)) =
      E.interpolate z r w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : w a = 0
    · have ht : mass l w ≠ 0 := by simpa [mass_cons, ha] using hm
      rw [List.filter_cons_of_neg (fun hp => (hasWeight_eq_true.mp hp) ha), ih ht]
      simp [interpolate, ht, ha]
    · rw [List.filter_cons_of_pos (hasWeight_eq_true.mpr ha)]
      by_cases ht : mass l w = 0
      · simp [interpolate, mass_filter, ht]
      · have hf : mass (a :: l.filter (hasWeight w)) w = mass (a :: l) w := by
          rw [mass_cons, mass_filter, mass_cons]
        simp [interpolate, mass_filter, ht, ha, ih ht, hf]

private theorem interpolate_mem (E : LocalInterpolation X) (z : X) (r : J → X)
    (l : List J) (w : J → ℝ) (hm : mass l w ≠ 0)
    {U : Set X} (hU : E.IsConvex U) (hrep : ∀ j ∈ l, r j ∈ U) :
    E.interpolate z r w l ∈ U := by
  induction l with
  | nil => exact (hm rfl).elim
  | cons a l ih =>
    have ha := hrep a List.mem_cons_self
    by_cases ht : mass l w = 0
    · simpa [interpolate, ht] using ha
    · have hb := ih ht (fun j hj => hrep j (List.mem_cons_of_mem _ hj))
      have hab := hU.1 _ ha _ hb
      by_cases hw : w a = 0
      · simpa [interpolate, ht, hw] using hb
      · simpa only [interpolate, ite_eq_right ht, ite_eq_right hw, join_of_mem E _ hab] using
          hU.2 ⟨_, hab⟩ (projIcc 0 1 zero_le_one (mass l w / mass (a :: l) w)) ha hb

private theorem mass_eq_sum [DecidableEq J] (l : List J) (hl : l.Nodup) (w : J → ℝ) :
    mass l w = ∑ a ∈ l.toFinset, w a := by
  classical
  exact (List.sum_toFinset w hl).symm

private theorem continuous_mass (l : List J) : Continuous (mass l : (J → ℝ) → ℝ) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous (fun w : J → ℝ => w a + mass l w)
    exact (continuous_apply a).add ih

/-- A simplex on an ordered list of distinct vertices, in ambient coordinates. -/
private def Chart (l : List J) :=
  {w : J → ℝ // (∀ a, 0 ≤ w a) ∧ (∀ a ∉ l, w a = 0) ∧ mass l w = 1}

private instance chartTopology (l : List J) : TopologicalSpace (Chart l) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

private instance chartT2 (l : List J) : T2Space (Chart l) :=
  inferInstanceAs (T2Space (Subtype _))

private theorem weight_le_mass (l : List J) (hl : l.Nodup) (w : J → ℝ)
    (hw : ∀ a, 0 ≤ w a) {a : J} (ha : a ∈ l) : w a ≤ mass l w := by
  classical
  rw [mass_eq_sum l hl]
  exact Finset.single_le_sum (fun b _ => hw b) (List.mem_toFinset.mpr ha)

private theorem chartCompact (l : List J) (hl : l.Nodup) : CompactSpace (Chart l) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_pi_infinite (fun _ : J => isCompact_Icc (α := ℝ) (a := 0) (b := 1))).of_isClosed_subset
  · have h₁ : IsClosed (Set.ofPred fun w : J → ℝ => ∀ a, 0 ≤ w a) := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun a => isClosed_le continuous_const (continuous_apply a))
    have h₂ : IsClosed (Set.ofPred fun w : J → ℝ => ∀ a ∉ l, w a = 0) := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun a => isClosed_iInter
        (fun _ => isClosed_eq (continuous_apply a) continuous_const))
    have h₃ : IsClosed (Set.ofPred fun w : J → ℝ => mass l w = 1) :=
      isClosed_eq (continuous_mass l) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · intro w hw a
    refine ⟨hw.1 a, ?_⟩
    by_cases ha : a ∈ l
    · exact (weight_le_mass l hl w hw.1 ha).trans_eq hw.2.2
    · simp [hw.2.1 a ha]

private def chartVertex (l : List J) (hl : l.Nodup) (a : J) (ha : a ∈ l) : Chart l := by
  classical
  refine ⟨fun j => if j = a then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, ?_, ?_⟩
  · intro j hj
    simp [show j ≠ a from fun h => hj (h.symm ▸ ha)]
  · rw [mass_eq_sum l hl]
    simp [List.mem_toFinset.mpr ha]

private def coneWeights {l : List J} (a : J) (p : Chart l × I) (j : J) : ℝ := by
  classical
  exact if j = a then 1 - (p.2 : ℝ) else (p.2 : ℝ) * p.1.1 j

private theorem coneWeights_mass {l : List J} {a : J} (ha : a ∉ l) (p : Chart l × I) :
    mass l (coneWeights a p) = (p.2 : ℝ) := by
  have he : mass l (coneWeights a p) = mass l (fun j => (p.2 : ℝ) * p.1.1 j) := by
    apply mass_congr
    intro j hj
    simp [coneWeights, show j ≠ a from fun h => ha (h ▸ hj)]
  rw [he, mass_smul, p.1.2.2.2, mul_one]

private def cone {l : List J} (a : J) (ha : a ∉ l) (p : Chart l × I) : Chart (a :: l) := by
  refine ⟨coneWeights a p, ?_, ?_, ?_⟩
  · intro j
    unfold coneWeights
    split_ifs
    · exact sub_nonneg.mpr p.2.2.2
    · exact mul_nonneg p.2.2.1 (p.1.2.1 j)
  · intro j hj
    rw [List.mem_cons, not_or] at hj
    simp [coneWeights, hj.1, p.1.2.2.1 j hj.2]
  · rw [mass_cons, coneWeights_mass ha p]
    simp [coneWeights]

private theorem continuous_cone {l : List J} (a : J) (ha : a ∉ l) :
    Continuous (cone a ha) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have ht : Continuous (fun p : Chart l × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  by_cases hj : j = a
  · have hh (p : Chart l × I) : coneWeights a p j = 1 - (p.2 : ℝ) := by
      simp [coneWeights, hj]
    simp only [hh]
    exact continuous_const.sub ht
  · have hh (p : Chart l × I) : coneWeights a p j = (p.2 : ℝ) * p.1.1 j := by
      simp [coneWeights, hj]
    simp only [hh]
    exact ht.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))

private theorem cone_surjective {l : List J} {a : J} (h : (a :: l).Nodup) (hl : l ≠ []) :
    Function.Surjective (cone a (List.nodup_cons.mp h).1) := by
  classical
  have ha := (List.nodup_cons.mp h).1
  have hd := (List.nodup_cons.mp h).2
  intro w
  let t : I := ⟨mass l w.1, mass_nonneg l w.1 (fun j _ => w.2.1 j), by
    have hw := w.2.1 a
    have hs := w.2.2.2
    rw [mass_cons] at hs
    linarith⟩
  have hat : w.1 a = 1 - (t : ℝ) := by
    have hs := w.2.2.2
    rw [mass_cons] at hs
    change w.1 a = 1 - mass l w.1
    linarith
  by_cases ht : (t : ℝ) = 0
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l hl
    refine ⟨(chartVertex l hd j hj, t), Subtype.ext (funext fun i => ?_)⟩
    by_cases hi : i = a
    · subst i
      simpa [cone, coneWeights] using hat.symm
    · have hiz : w.1 i = 0 := by
        by_cases hil : i ∈ l
        · exact (weight_le_mass l hd w.1 w.2.1 hil).trans_eq ht |>.antisymm (w.2.1 i)
        · exact w.2.2.1 i (by simp [hi, hil])
      simp [cone, coneWeights, hi, ht, hiz]
  · let q : Chart l := ⟨fun j => if j = a then 0 else (t : ℝ)⁻¹ * w.1 j, by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        dsimp
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr t.2.1) (w.2.1 j)
      · intro j hj
        by_cases hja : j = a
        · simp [hja]
        · simp [hja, w.2.2.1 j (by simp [hja, hj])]
      · have he : mass l (fun j => if j = a then 0 else (t : ℝ)⁻¹ * w.1 j) =
            mass l (fun j => (t : ℝ)⁻¹ * w.1 j) := by
          apply mass_congr
          intro j hj
          simp [show j ≠ a from fun h => ha (h ▸ hj)]
        rw [he, mass_smul]
        exact inv_mul_cancel₀ ht⟩
    refine ⟨(q, t), Subtype.ext (funext fun i => ?_)⟩
    by_cases hi : i = a
    · subst i
      simpa [cone, coneWeights] using hat.symm
    · simp [cone, coneWeights, q, hi, ht]

private theorem interpolate_cone (E : LocalInterpolation X) (z : X) (r : J → X)
    {a : J} {l : List J} (ha : a ∉ l) (q : Chart l) (t : I)
    (hd : (r a, E.interpolate z r q.1 l) ∈ E.domain) :
    E.interpolate z r (cone a ha (q, t)).1 (a :: l) =
      E.line (⟨(r a, E.interpolate z r q.1 l), hd⟩, t) := by
  have hm : mass l (cone a ha (q, t)).1 = (t : ℝ) := coneWeights_mass ha _
  have htotal : mass (a :: l) (cone a ha (q, t)).1 = 1 :=
    (cone a ha (q, t)).2.2.2
  have hhead : (cone a ha (q, t)).1 a = 1 - (t : ℝ) := by simp [cone, coneWeights]
  by_cases ht : (t : ℝ) = 0
  · have hzero : t = 0 := Subtype.ext ht
    rw [interpolate, hm, ite_eq_left ht, hzero]
    exact (E.zero ⟨_, hd⟩).symm
  · have ht' : E.interpolate z r (cone a ha (q, t)).1 l = E.interpolate z r q.1 l := by
      rw [E.interpolate_eq_of_weights z r l (w' := fun j => (t : ℝ) * q.1 j)]
      · exact E.interpolate_smul z r l q.1 ht
      · intro j hj
        simp [cone, coneWeights, show j ≠ a from fun h => ha (h ▸ hj)]
    rw [interpolate, hm, ite_eq_right ht, hhead, ht']
    by_cases hone : (t : ℝ) = 1
    · have he : t = 1 := Subtype.ext hone
      rw [sub_eq_zero.mpr hone.symm, ite_eq_left rfl, he]
      exact (E.one ⟨_, hd⟩).symm
    · have hn : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hone)
      rw [ite_eq_right hn, htotal, div_one, Set.projIcc_val, join_of_mem E t hd]

private theorem continuous_interpolate (E : LocalInterpolation X) (z : X) (r : J → X)
    (l : List J) (hl : l.Nodup) {U : Set X} (hU : E.IsConvex U)
    (hrep : ∀ j ∈ l, r j ∈ U) :
    Continuous (fun q : Chart l => E.interpolate z r q.1 l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    have ha := (List.nodup_cons.mp hl).1
    have htail := (List.nodup_cons.mp hl).2
    by_cases he : l = []
    · subst l
      simp [interpolate, mass, continuous_const]
    · have hrep' : ∀ j ∈ l, r j ∈ U := fun j hj => hrep j (List.mem_cons_of_mem a hj)
      have hr : r a ∈ U := hrep a List.mem_cons_self
      have hv : Continuous (fun q : Chart l => E.interpolate z r q.1 l) :=
        ih htail hrep'
      have hd (q : Chart l) : (r a, E.interpolate z r q.1 l) ∈ E.domain :=
        hU.1 _ hr _ (E.interpolate_mem z r l q.1
          (q.2.2.2.trans_ne one_ne_zero) hU hrep')
      let : CompactSpace (Chart l) := chartCompact l htail
      have hq := (continuous_cone a ha).isClosedMap.isQuotientMap
        (continuous_cone a ha) (cone_surjective hl he)
      apply hq.continuous_iff.mpr
      have hc : Continuous (fun p : Chart l × I =>
          (⟨(r a, E.interpolate z r p.1.1 l), hd p.1⟩ : E.domain)) :=
        (continuous_const.prodMk (hv.comp continuous_fst)).subtype_mk _
      have hC := E.line.continuous.comp (hc.prodMk continuous_snd)
      exact hC.congr (fun p => (E.interpolate_cone z r ha p.1 p.2 (hd p.1)).symm)

section Evaluation

variable [LinearOrder J]

private theorem sortedWeights (S : Finset J) (w : J → ℝ) :
    (S.sort).filter (hasWeight w) = (S.filter fun a => w a ≠ 0).sort := by
  classical
  let l := S.sort.filter (hasWeight w)
  have hl : l.Nodup := (Finset.sort_nodup _ _).filter _
  have he : l.toFinset = S.filter (fun a => w a ≠ 0) := by
    ext j
    simp [l, hasWeight_eq_true]
  rw [← he]
  exact ((List.toFinset_sort _ hl).mpr ((Finset.pairwise_sort _ _).filter _)).symm

private theorem mass_sort_eq_one (S : Finset J) (w : StdSimplex ℝ J)
    (hS : w.weights.support ⊆ S) : mass S.sort w.weights = 1 := by
  calc
    mass S.sort w.weights = ∑ a ∈ S.sort.toFinset, w.weights a :=
      mass_eq_sum _ (Finset.sort_nodup S (· ≤ ·)) w.weights
    _ = ∑ a ∈ S, w.weights a := by rw [Finset.sort_toFinset]
    _ = 1 := (Finsupp.sum_of_support_subset w.weights hS (fun _ r => r)
      (fun _ _ => rfl)).symm.trans w.total

private def evaluate (E : LocalInterpolation X) (z : X) (r : J → X)
    (K : AbstractSimplicialComplex J) (p : K.Realization) : X :=
  E.interpolate z r p.1.weights p.1.weights.support.sort

private theorem evaluate_mem (E : LocalInterpolation X) (z : X) (r : J → X)
    (K : AbstractSimplicialComplex J) (p : K.Realization) {U : Set X}
    (hU : E.IsConvex U) (h : ∀ j ∈ p.1.weights.support, r j ∈ U) :
    E.evaluate z r K p ∈ U :=
  E.interpolate_mem z r _ _ ((mass_sort_eq_one _ p.1 (Finset.Subset.refl _)).trans_ne one_ne_zero)
    hU (fun j hj => h j ((Finset.mem_sort (· ≤ ·)).mp hj))

private theorem evaluate_single (E : LocalInterpolation X) (z : X) (r : J → X)
    (K : AbstractSimplicialComplex J) (p : K.Realization)
    (a : J) (hp : p.1 = StdSimplex.single a) :
    E.evaluate z r K p = r a := by
  unfold evaluate
  rw [hp]
  simp [StdSimplex.single, interpolate, mass]

private def chartWeights (K : AbstractSimplicialComplex J) (s : K.Simplex)
    (p : K.GeometricSimplex s) : Chart s.1.sort := by
  let q := K.simplexChart s p
  have hs := (P202.Topology.simplicialChart_range K s q).mp ⟨p, rfl⟩
  refine ⟨q.1.weights, q.1.nonneg, ?_, mass_sort_eq_one _ q.1 hs⟩
  intro a ha
  exact Finsupp.notMem_support_iff.mp (fun h => ha ((Finset.mem_sort (· ≤ ·)).mpr (hs h)))

private theorem continuous_chartWeights (K : AbstractSimplicialComplex J) (s : K.Simplex) :
    Continuous (chartWeights K s) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (StdSimplex.continuous_weights_apply ℝ j).comp
    (StdSimplex.continuous_map ℝ (Subtype.val : s.1 → J))

/-- Ordered interpolation of vertex representatives is continuous on the weak
realization when a common interpolation set exists for each simplex. -/
private theorem continuous_evaluate (E : LocalInterpolation X) (z : X) (r : J → X)
    (K : AbstractSimplicialComplex J)
    (h : ∀ S ∈ K.simplices, ∃ U, E.IsConvex U ∧ ∀ j ∈ S, r j ∈ U) :
    Continuous (E.evaluate z r K) := by
  change Continuous[⨆ s : K.Simplex, TopologicalSpace.coinduced (K.simplexChart s)
    inferInstance, _] (E.evaluate z r K)
  rw [continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  obtain ⟨U, hU, hs⟩ := h s.1 s.2
  have hc := (E.continuous_interpolate z r s.1.sort (Finset.sort_nodup _ _) hU
    (fun j hj => hs j ((Finset.mem_sort (· ≤ ·)).mp hj))).comp (continuous_chartWeights K s)
  apply hc.congr
  intro p
  let q := K.simplexChart s p
  let w := q.1.weights
  have hsup : w.support ⊆ s.1 :=
    (P202.Topology.simplicialChart_range K s q).mp ⟨p, rfl⟩
  have hfilter : s.1.filter (fun a => w a ≠ 0) = w.support := by
    ext a
    simp only [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨And.right, fun ha => ⟨hsup (Finsupp.mem_support_iff.mpr ha), ha⟩⟩
  have hlist : s.1.sort.filter (hasWeight w) = w.support.sort := by
    rw [sortedWeights, hfilter]
  change E.interpolate z r w s.1.sort = E.interpolate z r w w.support.sort
  rw [← hlist]
  exact (E.interpolate_filter z r s.1.sort w
    ((mass_sort_eq_one s.1 q.1 hsup).trans_ne one_ne_zero)).symm

end Evaluation

/-- A pointed domination by a CW space, with the distinguished model point a vertex. -/
def PointedCWDominated {X : Type u} [TopologicalSpace X] (x : X) : Prop :=
  ∃ (Y : Type u) (t : TopologicalSpace Y) (c : @CWStructure Y t) (y : Y),
    letI : TopologicalSpace Y := t
    letI : CWStructure Y := c
    (∃ b : Cell Y 0, y ∈ openCell Y 0 b) ∧
      ∃ (f : BasedMap x y) (g : BasedMap y x),
        Nonempty ((g.comp f).BasedHomotopy (PointedMap.id x))

set_option maxHeartbeats 800000 in
/-- Milnor's nerve domination for a metrizable interpolation space with a
marked point. The partition and the ordered interpolation fix the mark. -/
theorem pointedCWDominated {M : Type u} [MetricSpace M] (E : LocalInterpolation M)
    (x : M) : PointedCWDominated x := by
  classical
  choose U hU hx hpair hconv using E.exists_open
  have hUc (z : M) : E.IsConvex (U z) := ⟨hpair z, hconv z⟩
  obtain ⟨R, hR, hstar⟩ := exists_ball_star_refinement U hU hx
  let W (z : M) : Set M := Metric.ball z (R z)
  have hself (z : M) : z ∈ W z := Metric.mem_ball_self (hR z)
  have hcover : (univ : Set M) ⊆ ⋃ z, W z :=
    fun z _ => mem_iUnion.mpr ⟨z, hself z⟩
  let K := CoverNerve.complex W
  let y : K.Realization := ⟨StdSimplex.single x, by
    simp [K, CoverNerve.complex, StdSimplex.single]
    exact ⟨x, hself x⟩⟩
  obtain ⟨f, hf⟩ := CoverNerve.exists_basedPartitionMap W
    (fun z => Metric.isOpen_ball) hcover x x (hself x)
  unfold PointedCWDominated
  change BasedMap x y at f
  let : LinearOrder M := linearOrderOfSTO (WellOrderingRel : M → M → Prop)
  have hcarrier (S : Finset M) (hS : S ∈ K.simplices) :
      ∃ V, E.IsConvex V ∧ ∀ i ∈ S, i ∈ V := by
    obtain ⟨_, z, hz⟩ := hS
    obtain ⟨j, _, hj⟩ := hstar z
    exact ⟨U j, hUc j, fun i hi => hj i (hz i hi) (hself i)⟩
  let gMap : C(K.Realization, M) :=
    ⟨E.evaluate x id K, E.continuous_evaluate x id K hcarrier⟩
  let g : BasedMap y x := ⟨gMap, E.evaluate_single x id K y x rfl⟩
  have hclose (z : M) : (g.map (f.map z), z) ∈ E.domain := by
    obtain ⟨j, hz, hj⟩ := hstar z
    refine (hUc j).1 _ ?_ _ hz
    exact E.evaluate_mem x id K (f.map z) (hUc j) (fun i hi => hj i (hf z i hi) (hself i))
  let pair (z : M) : E.domain := ⟨(g.map (f.map z), z), hclose z⟩
  have hpairCont : Continuous pair :=
    ((g.map.continuous.comp f.map.continuous).prodMk continuous_id).subtype_mk hclose
  have hPair : pair x = ⟨(x, x), E.diag x⟩ := by
    apply Subtype.ext
    change (g.map (f.map x), x) = _
    rw [f.point, g.point]
  have hH : (g.comp f).BasedHomotopy (PointedMap.id x) := by
    refine ⟨⟨⟨fun p => E.line (pair p.2, p.1),
      E.line.continuous.comp ((hpairCont.comp continuous_snd).prodMk continuous_fst)⟩,
      fun z => E.zero (pair z), fun z => E.one (pair z)⟩, ?_⟩
    intro s z hz
    have he : z = x := Set.mem_singleton_iff.mp hz
    subst z
    change E.line (pair x, s) = g.map (f.map x)
    rw [hPair, E.fixed, f.point, g.point]
  obtain ⟨c, e, hc⟩ := P202.Topology.simplicialRealizationCW K
  let : CWStructure K.Realization := c
  let s : K.Simplex := ⟨{x}, by
    exact ⟨Finset.singleton_nonempty x, x, fun z hz => (Finset.mem_singleton.mp hz) ▸ hself x⟩⟩
  let b : Cell K.Realization 0 := (e 0).symm ⟨s, by simp [s]⟩
  refine ⟨K.Realization, inferInstance, c, y, ⟨b, ?_⟩, f, g, ⟨hH⟩⟩
  have hb := (hc 0 b).1
  have he : (e 0 b).1 = s := congrArg Subtype.val ((e 0).apply_symm_apply _)
  rw [hb, he]
  apply (P202.Topology.simplicialChart_interior K s y).mpr
  simp [y, s, StdSimplex.single]

end LocalInterpolation


section PointedDomination

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

open private precomposePointedHomotopy from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel

/-- Pointed CW domination is preserved by pointed homotopy equivalence. -/
theorem pointedCWDominated_of_basedHomotopyEquiv (e : BasedHomotopyEquiv x y)
    (h : LocalInterpolation.PointedCWDominated y) :
    LocalInterpolation.PointedCWDominated x := by
  obtain ⟨W, t, c, w, hw, f, g, ⟨H⟩⟩ := h
  let : TopologicalSpace W := t
  let : CWStructure W := c
  let F := f.comp e.forward
  let G := e.backward.comp g
  have H' : (G.comp F).BasedHomotopy (e.backward.comp e.forward) :=
    (precomposePointedHomotopy H e.forward).compContinuousMap e.backward.map
  exact ⟨W, t, c, w, hw, F, G, ⟨H'.trans e.left⟩⟩

end PointedDomination

/-- The compact-open loop space at any point of a metric simplicial complex
is pointedly dominated by a CW complex with a marked vertex. -/
theorem SimplicialMetric.loopSpaceDominated {V : Type u} (K : AbstractSimplicialComplex V)
    (p : SimplicialMetric.Realization K) :
    LocalInterpolation.PointedCWDominated (Path.refl p) :=
  @LocalInterpolation.pointedCWDominated (Loops p) (SimplicialMetric.loopMetric K p)
    (SimplicialMetric.loopInterpolation K p) (Path.refl p)

/-- A pointed CW domination of loops on the weak realization of an abstract
simplicial complex, with the basepoint the constant loop at any vertex. -/
theorem abstractSimplicialLoopSpaceDominated {V : Type u} (K : AbstractSimplicialComplex V)
    (a : V) (ha : ({a} : Finset V) ∈ K.simplices) :
    let p : K.Realization := ⟨Convexity.StdSimplex.single a, by
      simpa [Convexity.StdSimplex.single] using ha⟩
    LocalInterpolation.PointedCWDominated (Path.refl p) := by
  intro p
  exact pointedCWDominated_of_basedHomotopyEquiv
    (loopMapHomotopyEquiv (SimplicialMetric.basedHomotopyEquiv K a ha))
    (SimplicialMetric.loopSpaceDominated K (SimplicialMetric.toMetric K p))

/-- The full compact-open loop space of a simplicial realization has pointed
CW homotopy type at the constant loop of any simplicial vertex. -/
theorem loopSpaceCW : TopologyLoopSpaceCWSpec.loopSpaceCW.{u} := by
  intro X a
  obtain ⟨V, K, b, hb, ⟨e⟩⟩ := pointedSimplicialModel X a
  let p : K.Realization := ⟨Convexity.StdSimplex.single b, by
    simpa [Convexity.StdSimplex.single] using hb⟩
  let maps : BasedHomotopyEquiv (vertex a) p := e
  have hdom : LocalInterpolation.PointedCWDominated (Path.refl p) :=
    abstractSimplicialLoopSpaceDominated K b hb
  exact pointedCWDominance (Loops (vertex a)) (Path.refl (vertex a))
    (pointedCWDominated_of_basedHomotopyEquiv (Y := Loops p)
      (loopMapHomotopyEquiv maps) hdom)

private theorem weakEquivalence_id (Z : Type u) [TopologicalSpace Z] :
    IsWeakHomotopyEquivalence (ContinuousMap.id Z) := by
  apply P202.Topology.weakHomotopyEquivalence_of_deformation (ContinuousMap.id Z)
    (ContinuousMap.id Z) (fun _ => rfl)
  rw [ContinuousMap.id_comp]
  exact ContinuousMap.Homotopy.refl _

private theorem weakEquivalence_of_hasHomotopyInverse
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : HasHomotopyInverse f) : IsWeakHomotopyEquivalence f := by
  obtain ⟨g, hl, hr⟩ := hf
  have hw₁ := P202.Topology.weakHomotopyEquivalence_of_homotopic hl.symm (weakEquivalence_id X)
  have hw₂ := P202.Topology.weakHomotopyEquivalence_of_homotopic hr.symm (weakEquivalence_id Y)
  constructor
  · have h₁ := hw₁.1
    have h₂ := hw₂.1
    rw [P202.Topology.componentMap_comp] at h₁ h₂
    exact h₁.of_comp_left (Function.Injective.of_comp h₂.injective)
  · intro n x
    let f₀ : PointedMap X Y x (f x) := ⟨f, rfl⟩
    let g₀ : PointedMap Y X (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : PointedMap X Y (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    have h₁ := hw₁.2 n x
    have h₂ := hw₂.2 n (f x)
    change Function.Bijective (higherInduced n (g₀.comp f₀)) at h₁
    change Function.Bijective (higherInduced n (f₁.comp g₀)) at h₂
    simp only [P202.Topology.higherInduced_comp, MonoidHom.coe_comp] at h₁ h₂
    exact h₁.of_comp_left (Function.Injective.of_comp h₂.injective)

/-- Transport Whitehead's theorem through a pointed CW model of the loop space. -/
theorem loopSpaceWhitehead_of_CW (hCW : TopologyLoopSpaceCWSpec.loopSpaceCW.{u}) :
    TopologyLoopSpaceCWSpec.loopSpaceWhitehead.{u,v} := by
  intro X a W _ _ f hf
  obtain ⟨Y, t, c, y, _, ⟨e⟩⟩ := hCW X a
  let : TopologicalSpace Y := t
  let : CWStructure Y := c
  have hforward : HasHomotopyInverse e.forward.map :=
    ⟨e.backward.map, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  have hbackward : HasHomotopyInverse e.backward.map :=
    ⟨e.forward.map, ⟨e.right.toHomotopy⟩, ⟨e.left.toHomotopy⟩⟩
  have hweak : IsWeakHomotopyEquivalence (e.forward.map.comp f) :=
    P202.Topology.weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility f).mp hf)
      (weakEquivalence_of_hasHomotopyInverse _ hforward)
  have hmodel := P202.Topology.whitehead (e.forward.map.comp f) hweak
  have htransport := P202.Topology.homotopyInverse_comp _ _ hmodel hbackward
  have hleft : (e.backward.map.comp e.forward.map).Homotopic (ContinuousMap.id _) :=
    ⟨e.left.toHomotopy⟩
  have hreplace : (e.backward.map.comp (e.forward.map.comp f)).Homotopic f := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hleft.comp (ContinuousMap.Homotopic.refl f)
  exact P202.Topology.homotopyInverse_of_homotopic hreplace.symm htransport

/-- A weak equivalence from a CW space to the actual loop space admits a
homotopy inverse for the given map. -/
theorem loopSpaceWhitehead : TopologyLoopSpaceCWSpec.loopSpaceWhitehead.{u,v} :=
  loopSpaceWhitehead_of_CW loopSpaceCW

end KTheoryFoundations.Topology

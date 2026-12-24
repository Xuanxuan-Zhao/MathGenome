import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Filter
open scoped Topology BigOperators

noncomputable section

namespace YeChenII

open GermSpec CompactConvergenceSpec
open private chart_open chart_continuous chart_inverse_continuous chart_inverse_open_preimage
  coordinate_holomorphic analytic_germ holomorphic_restrict coordinate_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem modelMetric (N : Model) :
    ∃ m : MetricSpace N.Point,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace N.Point) ∧
      ∀ p q, @dist N.Point m.toDist p q = distance N p q := by
  cases N with
  | plane => exact ⟨inferInstanceAs (MetricSpace ℂ), rfl, fun _ _ => rfl⟩
  | sphere =>
    obtain ⟨m, ht, hd, _⟩ := sphericalMetric
    exact ⟨m, ht, hd⟩

private theorem continuousOn_of_compact_convergence
    {ι X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {t : TopologicalSpace Y} (m : MetricSpace Y)
    (ht : m.toUniformSpace.toTopologicalSpace = t)
    {δ : Y → Y → ℝ} (hd : ∀ p q, @dist Y m.toDist p q = δ p q)
    {l : Filter ι} [l.NeBot] {D : ι → Set X} {F : ι → X → Y}
    {U : Set X} {f : X → Y} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, @ContinuousOn X Y _ t (F i) (D i))
    (h : LimitSpec.TendstoLocallyUniformlyOn l δ D F U f) :
    @ContinuousOn X Y _ t f U := by
  subst t
  let := m
  intro x hx
  obtain ⟨K, ⟨hxK, hK⟩, hKU⟩ :=
    (compact_basis_nhds x).mem_iff.mp (hU.mem_nhds hx)
  have hu : _root_.TendstoUniformlyOn F f l K := Metric.tendstoUniformlyOn_iff.mpr
    (fun ε hε => (h.2 K hK hKU ε hε).mono fun _ hi y hy =>
      by rw [dist_comm, hd]; exact hi y hy)
  have hc : ContinuousOn f K := hu.continuousOn
    (by
      have he : ∀ᶠ i in l, ContinuousOn (F i) K := by
        filter_upwards [hF, h.1 K hK hKU] with i hi hKi using hi.mono hKi
      exact he.frequently)
  exact (hc.continuousAt hxK).continuousWithinAt

private theorem limit_continuous
    {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point} (h : HolomorphicConvergence l D F U f) :
    ContinuousOn f U := by
  have : LocallyCompactSpace M.Point := by
    cases M
    · exact inferInstanceAs (LocallyCompactSpace ℂ)
    · exact inferInstanceAs (LocallyCompactSpace DiskSpec.S)
  obtain ⟨m, ht, hd⟩ := modelMetric N
  refine continuousOn_of_compact_convergence m ht hd h.1 ?_ h.2.2
  exact h.2.1.mono fun i hi x hx =>
    (((Germs.holomorphic_iff _ _).mp hi).2 x hx).1.continuousWithinAt

/-- Uniform convergence to a compact set in an open chart gives eventual
membership in that chart and uniform convergence after applying it. -/
private theorem uniform_chart
    {ι X Y : Type*} [TopologicalSpace X] {t : TopologicalSpace Y}
    (m : MetricSpace Y) (ht : m.toUniformSpace.toTopologicalSpace = t)
    {δ : Y → Y → ℝ} (hd : ∀ p q, @dist Y m.toDist p q = δ p q)
    {l : Filter ι} {F : ι → X → Y} {f : X → Y} {K : Set X}
    {V : Set Y} {c : Y → ℂ} (hK : IsCompact K)
    (hf : @ContinuousOn X Y _ t f K) (hV : @IsOpen Y t V)
    (hc : ∀ y ∈ V, @ContinuousAt Y ℂ t _ c y) (hKV : MapsTo f K V)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, δ (F i x) (f x) < ε) :
    (∀ᶠ i in l, MapsTo (F i) K V) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, dist (c (F i x)) (c (f x)) < ε := by
  subst t
  let := m
  have hL := hK.image_of_continuousOn hf
  have hLV : f '' K ⊆ V := mapsTo_iff_image_subset.mp hKV
  constructor
  · obtain ⟨η, hη, hthin⟩ := hL.exists_thickening_subset_open hV hLV
    filter_upwards [h η hη] with i hi x hx
    exact hthin (Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, by
      rw [hd]; exact hi x hx⟩)
  · intro ε hε
    have hu := hL.uniformContinuousAt_of_continuousAt c
      (fun y hy => hc y (hLV hy)) (Metric.dist_mem_uniformity (α := ℂ) hε)
    obtain ⟨η, hη, hηc⟩ := Metric.mem_uniformity_dist.mp hu
    filter_upwards [h η hη] with i hi x hx
    have hp : dist (f x) (F i x) < η := by rw [dist_comm, hd]; exact hi x hx
    have hh : dist (c (f x)) (c (F i x)) < ε := hηc hp (mem_image_of_mem f hx)
    rwa [dist_comm] at hh

private theorem coordinate_domain_open {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hU : IsOpen U) (hf : ContinuousOn f U)
    (c : M.Chart) (d : N.Chart) : IsOpen (coordinateDomain c d U f) := by
  apply chart_inverse_open_preimage c
  exact hf.isOpen_inter_preimage hU (chart_open d)

private theorem coordinate_values
    {ι : Type*} {M N : Model} {l : Filter ι}
    {D : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point}
    (hf : ContinuousOn f U)
    (h : LimitSpec.TendstoLocallyUniformlyOn l (distance N) D F U f)
    (c : M.Chart) (d : N.Chart) :
    LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun i => coordinateDomain c d (D i) (F i))
      (fun i => coordinateMap c d (F i))
      (coordinateDomain c d U f) (coordinateMap c d f) := by
  have step (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ coordinateDomain c d U f) :
      (∀ᶠ i in l, K ⊆ coordinateDomain c d (D i) (F i)) ∧
        ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K,
          dist (coordinateMap c d (F i) z) (coordinateMap c d f z) < ε := by
    let L := (chart c).symm '' K
    have hL : IsCompact L := hK.image_of_continuousOn fun z hz =>
      (chart_inverse_continuous c (hKV hz).1).continuousWithinAt
    have hLU : L ⊆ U := image_subset_iff.mpr fun z hz => (hKV hz).2.1
    have hLV : MapsTo f L (chart d).source := by
      rintro y ⟨z, hz, rfl⟩
      exact (hKV hz).2.2
    obtain ⟨m, ht, hd⟩ := modelMetric N
    have hc := uniform_chart m ht hd hL (hf.mono hLU) (chart_open d)
      (fun _ hx => chart_continuous d hx) hLV (h.2 L hL hLU)
    constructor
    · filter_upwards [hc.1, h.1 L hL hLU] with i hi hDi z hz
      have hzL := mem_image_of_mem (chart c).symm hz
      exact ⟨(hKV hz).1, hDi hzL, hi hzL⟩
    · intro ε hε
      exact (hc.2 ε hε).mono fun i hi z hz => hi _ (mem_image_of_mem (chart c).symm hz)
  exact ⟨fun K hK hKV => (step K hK hKV).1, fun K hK hKV => (step K hK hKV).2⟩

private theorem compact_convergence_complex
    {ι X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {l : Filter ι} {D : ι → Set X} {F : ι → X → ℂ} {U : Set X} {f : X → ℂ}
    (hU : IsOpen U) (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F U f) :
    _root_.TendstoLocallyUniformlyOn F f l U := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr fun K hKU hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact (h.2 K hK hKU ε hε).mono fun _ hi x hx => (dist_comm (F _ x) (f x)) ▸ hi x hx

private theorem differentiable_limit
    {ι : Type*} {l : Filter ι} [l.NeBot] {D : ι → Set ℂ}
    {F : ι → ℂ → ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (D i))
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F U f) :
    DifferentiableOn ℂ f U := by
  intro z hz
  obtain ⟨K, ⟨hzK, hK⟩, hKU⟩ :=
    (compact_basis_nhds z).mem_iff.mp (hU.mem_nhds hz)
  have hu := (compact_convergence_complex hU h).mono (interior_subset.trans hKU)
  have hh : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (interior K) := by
    filter_upwards [hF, h.1 K hK hKU] with i hi hKi using hi.mono (interior_subset.trans hKi)
  exact ((hu.differentiableOn hh isOpen_interior).differentiableAt
    (interior_mem_nhds.mpr hzK)).differentiableWithinAt

theorem holomorphicLimit : holomorphicLimit_type := by
  intro ι M N l _ D F U f h
  have hf := limit_continuous h
  refine (Germs.holomorphic_iff U f).mpr ⟨h.1, fun x hx => ⟨
    hf.continuousAt (h.1.mem_nhds hx), fun c d hxc hfd => ?_⟩⟩
  have hH := differentiable_limit (coordinate_domain_open h.1 hf c d)
    (h.2.1.mono fun i hi z hz =>
      ((coordinate_holomorphic hi c d).2 z hz).differentiableWithinAt)
    (coordinate_values hf h.2.2 c d)
  have hz : chart c x ∈ coordinateDomain c d U f := by
    exact ⟨(chart c).map_source hxc, by
      change (chart c).symm (chart c x) ∈ U ∩ f ⁻¹' (chart d).source
      rw [(chart c).left_inv hxc]
      exact ⟨hx, hfd⟩⟩
  have ho := coordinate_domain_open h.1 hf c d
  exact analytic_germ.mpr (hH.analyticOnNhd ho _ hz)

/-- Passing to applicable source and target coordinates preserves holomorphic
convergence on the varying coordinate domains. -/
theorem holomorphicConvergence_in_charts
    {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point}
    (h : HolomorphicConvergence l D F U f) (c : M.Chart) (d : N.Chart) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun i => coordinateDomain c d (D i) (F i)) (fun i => coordinateMap c d (F i))
      (coordinateDomain c d U f) (coordinateMap c d f) :=
  let hf := limit_continuous h
  ⟨coordinate_domain_open h.1 hf c d,
    h.2.1.mono fun _ hi => coordinate_holomorphic hi c d,
    coordinate_values hf h.2.2 c d⟩

private theorem iterated_deriv_converges
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) V)
    (h : _root_.TendstoLocallyUniformlyOn F f l V) (k : ℕ) :
    _root_.TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i))
      (iteratedDeriv k f) l V := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (hF.mono fun i hi z hz => by
      have ha := hi.analyticOnNhd hV z hz
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv k).differentiableAt.differentiableWithinAt) hV

theorem coordinateDerivativeConvergence : coordinateDerivativeConvergence_type := by
  intro ι M N l _ D F U f h c d k
  have hf := limit_continuous h
  have hc := coordinate_values hf h.2.2 c d
  have hV := coordinate_domain_open h.1 hf c d
  refine ⟨hc.1, fun K hK hKV => ?_⟩
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  have ho := isOpen_interior (s := L)
  have h0 := (compact_convergence_complex hV hc).mono (interior_subset.trans hLV)
  have hF : ∀ᶠ i in l, DifferentiableOn ℂ (coordinateMap c d (F i)) (interior L) := by
    filter_upwards [h.2.1, hc.1 L hL hLV] with i hi hLi z hz
    exact ((coordinate_holomorphic hi c d).2 z (hLi (interior_subset hz))).differentiableWithinAt
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (iterated_deriv_converges ho hF h0 k) K hKL hK
  intro ε hε
  exact ((Metric.tendstoUniformlyOn_iff.mp hu) ε hε).mono fun i hi z hz => by
    rw [dist_comm]
    exact hi z hz

/-- The strict boundary inequality preserves the count and prevents new
boundary zeros. A third of the boundary gap can be spent on each perturbation. -/
private theorem rouche_boundary_gap
    {ι : Type*} {l : Filter ι} {D : ι → Set ℂ} {F : ι → ℂ → ℂ}
    {U : Set ℂ} {f : ℂ → ℂ} {a w : ℂ} {r : ℝ}
    (hF : ∀ᶠ i in l, D12Complex.HolomorphicOn (D i) (F i))
    (hf : D12Complex.HolomorphicOn U f)
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F U f)
    (hr : 0 < r) (hclosed : Metric.closedBall a r ⊆ U)
    (hboundary : ∀ z ∈ Metric.sphere a r, f z ≠ w) :
    ∃ η > 0, ∀ᶠ i in l, Metric.closedBall a r ⊆ D i ∧
      ∀ v ∈ Metric.ball w η,
        (∀ z ∈ Metric.sphere a r, F i z ≠ v) ∧
        (∀ z ∈ Metric.ball a r,
          D12Complex.LocalZeroFactorization.HasFiniteOrder
            (fun z => f z - w) z (analyticOrderNatAt (fun z => f z - w) z)) ∧
        ∃ s t : Finset ℂ,
          (∀ z, z ∈ s ↔ z ∈ Metric.ball a r ∧ f z = w) ∧
          (∀ z, z ∈ t ↔ z ∈ Metric.ball a r ∧ F i z = v) ∧
          (∑ z ∈ s, analyticOrderNatAt (fun x => f x - w) z) =
            ∑ z ∈ t, analyticOrderNatAt (fun x => F i x - v) z := by
  have hbU := Metric.sphere_subset_closedBall.trans hclosed
  have hfw : D12Complex.HolomorphicOn U (fun z => f z - w) :=
    ⟨hf.1, fun z hz => (hf.2 z hz).sub_const _⟩
  have hcont : ContinuousOn (fun z => ‖f z - w‖) (Metric.sphere a r) :=
    fun z hz => (hfw.2 z (hbU hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨ε, hε, hlow⟩ := (isCompact_sphere a r).exists_forall_le' hcont
    (fun z hz => norm_pos_iff.mpr (sub_ne_zero.mpr (hboundary z hz)))
  refine ⟨ε / 3, by positivity, ?_⟩
  filter_upwards [hF, h.1 _ (isCompact_closedBall a r) hclosed,
    h.2 _ (isCompact_sphere a r) hbU (ε / 3) (by positivity)] with i hi hDi herror
  refine ⟨hDi, fun v hv => ?_⟩
  have hstrict z (hz : z ∈ Metric.sphere a r) :
      ‖(F i z - v) - (f z - w)‖ < ‖f z - w‖ := by
    have hz' := herror z hz
    rw [dist_eq_norm] at hz'
    have hv' := Metric.mem_ball.mp hv
    rw [dist_eq_norm] at hv'
    calc
      _ = ‖(F i z - f z) - (v - w)‖ := by congr 1; ring
      _ ≤ ‖F i z - f z‖ + ‖v - w‖ := norm_sub_le _ _
      _ < _ := by linarith [hlow z hz]
  -- Apply Rouché on the common open domain.
  obtain ⟨horders, s, t, hs, ht, heq⟩ :=
    D12Complex.Rouche.circle (U ∩ D i) a r (fun z => f z - w) (fun z => F i z - v) hr
      ⟨hf.1.inter hi.1, fun z hz => hfw.2 z hz.1⟩
      ⟨hf.1.inter hi.1, fun z hz => (hi.2 z hz.2).sub_const _⟩
      (subset_inter hclosed hDi) hstrict
  refine ⟨fun z hz hzero => ?_, fun z hz => (horders z hz).1, s, t, ?_, ?_, heq⟩
  · simpa only [hzero, sub_self, zero_sub, norm_neg, lt_self_iff_false] using hstrict z hz
  · simpa only [sub_eq_zero] using hs
  · simpa only [sub_eq_zero] using ht

theorem mappingMultiplicityPersistence : mappingMultiplicityPersistence_type := by
  intro ι l _ D F U f w W h hW a r hr hclosed hboundary
  obtain ⟨η, hη, hηevent⟩ := rouche_boundary_gap h.2.1 (holomorphicLimit h)
    h.2.2 hr hclosed hboundary
  filter_upwards [hηevent, hW (Metric.ball_mem_nhds w hη)] with i hi hw
  obtain ⟨hb, _, hcount⟩ := hi.2 (W i) hw
  exact ⟨hi.1, hb, hcount⟩

private theorem hits_ball
    {ι : Type*} {l : Filter ι} {D : ι → Set ℂ} {F : ι → ℂ → ℂ}
    {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hF : ∀ᶠ i in l, D12Complex.HolomorphicOn (D i) (F i))
    (hf : D12Complex.HolomorphicOn U f)
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F U f)
    (hr : 0 < r) (hclosed : Metric.closedBall a r ⊆ U)
    (hboundary : ∀ z ∈ Metric.sphere a r, f z ≠ f a) :
    ∃ η > 0, ∀ᶠ i in l, Metric.closedBall a r ⊆ D i ∧
      Metric.ball (f a) η ⊆ F i '' Metric.ball a r := by
  classical
  obtain ⟨η, hη, he⟩ := rouche_boundary_gap hF hf h hr hclosed hboundary
  refine ⟨η, hη, ?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.1, fun v hv => ?_⟩
  obtain ⟨_, horder, s, t, hs, ht, heq⟩ := hi.2 v hv
  have ha := Metric.mem_ball_self (x := a) hr
  have hpos := (D12Complex.LocalZeroFactorization.finiteOrder_zero_iff
    _ _ _ (horder a ha)).mp (sub_self _)
  have hsum : 0 < ∑ z ∈ t, analyticOrderNatAt (fun x => F i x - v) z := by
    rw [← heq]
    exact hpos.trans_le (Finset.single_le_sum (f := fun z =>
      analyticOrderNatAt (fun x => f x - f a) z) (fun _ _ => Nat.zero_le _)
      ((hs a).mpr ⟨ha, rfl⟩))
  have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hempty => by
    rw [hempty, Finset.sum_empty] at hsum
    exact (lt_irrefl 0) hsum)
  obtain ⟨z, hz⟩ := htne
  exact (ht z).mp hz |> fun hz' => ⟨z, hz'.1, hz'.2⟩

private theorem localCoverage
    {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point} {P : Set M.Point}
    (h : HolomorphicConvergence l D F U f) (hn : ComponentwiseNonconstant U f)
    (hx : x ∈ U) (hP : P ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 (f x), ∀ᶠ i in l, V ⊆ F i '' (D i ∩ P) := by
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := Germs.chart_valid M x
  have hd := Germs.chart_valid N (f x)
  have hf := holomorphicLimit h
  obtain ⟨_, W, φ, ψ, _, _, hxW, hWU, hpair, _, _, _, _, hroot⟩ :=
    Germs.power_normal_form c d hf hn hx hc hd
  have hP' : W ∩ (chart c).symm ⁻¹' P ∈ 𝓝 (chart c x) := by
    refine inter_mem (hpair.1.1.mem_nhds hxW) ?_
    have hc' := chart_inverse_continuous c ((chart c).map_source hc)
    apply hc'
    rwa [(chart c).left_inv hc]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hP'
  obtain ⟨η, hη, he⟩ := hits_ball
    (holomorphicConvergence_in_charts h c d).2.1
    (coordinate_holomorphic hf c d) (holomorphicConvergence_in_charts h c d).2.2
    hr (hball.trans (inter_subset_left.trans hWU)) (fun z hz hzero => by
      have hzW := (hball (Metric.sphere_subset_closedBall hz)).1
      rw [coordinate_at hc] at hzero
      have heq := (hroot z hzW).mp hzero
      subst z
      exact hr.ne (by simpa using hz))
  let V := (chart d).source ∩ chart d ⁻¹' Metric.ball (coordinateMap c d f (chart c x)) η
  refine ⟨V, inter_mem ((chart_open d).mem_nhds hd) ((chart_continuous d hd)
    (by rw [coordinate_at hc]; exact Metric.ball_mem_nhds _ hη)), ?_⟩
  filter_upwards [he] with i hi y hy
  obtain ⟨z, hz, hzy⟩ := hi.2 hy.2
  have hzD := hi.1 (Metric.ball_subset_closedBall hz)
  refine ⟨(chart c).symm z, ⟨hzD.2.1, (hball (Metric.ball_subset_closedBall hz)).2⟩, ?_⟩
  exact (chart d).injOn hzD.2.2 hy.1 hzy

/-- A limit of omitted values is omitted by a componentwise nonconstant
limit. The approximating omitted points may move in the sphere. -/
theorem omittedMovingValuePersistence
    {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point} {W : ι → N.Point} {w : N.Point}
    (h : HolomorphicConvergence l D F U f) (hn : ComponentwiseNonconstant U f)
    (hW : Tendsto W l (𝓝 w)) (hfree : ∀ᶠ i in l, ∀ x ∈ D i, F i x ≠ W i) :
    ∀ x ∈ U, f x ≠ w := by
  intro x hx hfx
  obtain ⟨V, hV, he⟩ := localCoverage h hn hx (univ_mem : (univ : Set M.Point) ∈ 𝓝 x)
  have hV' : V ∈ 𝓝 w := hfx ▸ hV
  obtain ⟨i, hi, hifree, hWi⟩ := (he.and (hfree.and (hW hV'))).exists
  obtain ⟨y, hy, hfiy⟩ := hi hWi
  exact hifree y hy.1 hfiy

theorem omittedValuePersistence : omittedValuePersistence_type := by
  intro ι M N l _ D F U f w h hn hfree
  exact omittedMovingValuePersistence h hn tendsto_const_nhds hfree

private theorem pointwise_tendsto
    {ι : Type*} {M N : Model} {l : Filter ι} {D : ι → Set M.Point}
    {F : ι → M.Point → N.Point} {U : Set M.Point} {f : M.Point → N.Point}
    (h : LimitSpec.TendstoLocallyUniformlyOn l (distance N) D F U f)
    {x : M.Point} (hx : x ∈ U) : Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  obtain ⟨m, ht, hd⟩ := modelMetric N
  change Tendsto (fun i => F i x) l (@nhds _ (inferInstance : TopologicalSpace N.Point) (f x))
  rw [← ht]
  let := m
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (h.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε).mono
    fun i hi => by rw [hd]; exact hi x (mem_singleton x)

theorem injectiveOrConstantLimit : injectiveOrConstantLimit_type := by
  intro ι M N l _ D F U f h hU hinj
  by_cases hc : ∃ w, EqOn f (fun _ => w) U
  · exact Or.inr hc
  left
  have hn : ComponentwiseNonconstant U f := fun x hx hcx =>
    hc ⟨f x, hU.connectedComponentIn hx ▸ hcx⟩
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨V, hV, he⟩ := localCoverage h hn hx
    (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set M.Point)ᶜ from hne))
  have hFy := pointwise_tendsto h.2.2 hy
  have hDy := h.2.2.1 {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  have hV' : V ∈ 𝓝 (f y) := hxy ▸ hV
  have he' := he.and (hinj.and (hDy.and (hFy hV')))
  obtain ⟨i, hi, hIi, hD, hFi⟩ := he'.exists
  obtain ⟨z, hz, heq⟩ := hi hFi
  exact hz.2 (hIi hz.1 (hD (mem_singleton y)) heq)

private theorem componentwiseNonconstant_of_injOn {M N : Model}
    {U : Set M.Point} {f : M.Point → N.Point} (hU : IsOpen U) (hi : InjOn f U) :
    ComponentwiseNonconstant U f := by
  intro x hx he
  let c := chosenChart M x
  have hc := Germs.chart_valid M x
  let V := (chart c).target ∩ (chart c).symm ⁻¹' U
  have hV := chart_inverse_open_preimage c hU
  have hxV : chart c x ∈ V := by
    exact ⟨(chart c).map_source hc, by
      change (chart c).symm (chart c x) ∈ U
      rwa [(chart c).left_inv hc]⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV _ hxV
  have hsub : (chart c).symm '' Metric.ball (chart c x) r ⊆ U :=
    image_subset_iff.mpr fun z hz => (hb hz).2
  have hconn := (convex_ball (chart c x) r).isPreconnected.image (chart c).symm
    (fun z hz => (chart_inverse_continuous c (hb hz).1).continuousWithinAt)
  have hximg : x ∈ (chart c).symm '' Metric.ball (chart c x) r :=
    ⟨chart c x, Metric.mem_ball_self hr, (chart c).left_inv hc⟩
  have hC := hconn.subset_connectedComponentIn hximg hsub
  have hevent : ∀ᶠ z in 𝓝[≠] chart c x, z ∈ Metric.ball (chart c x) r ∧ z ≠ chart c x :=
    (show ∀ᶠ z in 𝓝[≠] chart c x, z ∈ Metric.ball (chart c x) r from
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)).and self_mem_nhdsWithin
  obtain ⟨z, hz, hne⟩ := hevent.exists
  have hy := mem_image_of_mem (chart c).symm hz
  have heq := hi (hsub hy) hx (he (hC hy))
  apply hne
  rw [← (chart c).right_inv (hb hz).1, heq]

private theorem degree_one_of_injOn {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f) (hi : InjOn f U)
    (hx : x ∈ U) : degree f x = 1 := by
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hU := ((Germs.holomorphic_iff U f).mp hf).1
  obtain ⟨r, W, φ, ψ, hr, hdeg, _, hW, _, _, _, _, hcount, _⟩ :=
    Germs.power_normal_form c d hf (componentwiseNonconstant_of_injOn hU hi) hx
      (Germs.chart_valid M x) (Germs.chart_valid N (f x))
  have hevent : ∀ᶠ w in 𝓝[≠] chart d (f x),
      w ∈ Metric.ball (chart d (f x)) (r ^ degree f x) ∧ w ≠ chart d (f x) :=
    (show ∀ᶠ w in 𝓝[≠] chart d (f x),
      w ∈ Metric.ball (chart d (f x)) (r ^ degree f x) from
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (pow_pos hr _))).and self_mem_nhdsWithin
  obtain ⟨w, hw, hwne⟩ := hevent.exists
  obtain ⟨hfin, hcard⟩ := hcount w hw hwne
  have hl : degree f x ≤ 1 := by
    rw [← hcard]
    refine (Set.ncard_le_one hfin).mpr ?_
    intro a ha b hb
    have ha' := hW ha.1
    have hb' := hW hb.1
    apply (chart c).symm.injOn ha'.1 hb'.1
    apply hi ha'.2.1 hb'.2.1
    exact (chart d).injOn ha'.2.2 hb'.2.2 (ha.2.trans hb.2.symm)
  omega

private theorem inverse_holomorphic {M N : Model} [Nonempty M.Point] {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) (hi : InjOn f U) :
    Holomorphic (f '' U) (LimitSpec.chartInverse U f) := by
  have hU := ((Germs.holomorphic_iff U f).mp hf).1
  refine (Germs.holomorphic_iff _ _).mpr ⟨
    Germs.open_image hf (componentwiseNonconstant_of_injOn hU hi) hU Subset.rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨P, V, g, hxP, hVx, hPU, _, hg, _, hgP, _, hfg⟩ :=
    Germs.local_inverse hf hx (degree_one_of_injOn hf hi hx)
  let G := LimitSpec.chartInverse U f
  have hgo := (Germs.holomorphic_iff V g).mp hg
  have he : G =ᶠ[𝓝 (f x)] g :=
    (show ∀ᶠ y in 𝓝 (f x), y ∈ V from hgo.1.mem_nhds hVx).mono fun y hy => by
      change Function.invFunOn f U y = g y
      exact (congrArg (Function.invFunOn f U) (hfg hy).symm).trans
        (hi.leftInvOn_invFunOn (hPU (hgP hy)))
  refine ⟨(hgo.2 _ hVx).1.congr he.symm, fun c d hc hd => ?_⟩
  have hd' : g (f x) ∈ (chart d).source := he.self_of_nhds ▸ hd
  apply D12Complex.HolomorphicGermAt.congr ((hgo.2 _ hVx).2 c d hc hd')
  have ht := chart_inverse_continuous c ((chart c).map_source hc)
  change Tendsto (chart c).symm (𝓝 (chart c (f x))) (𝓝 ((chart c).symm (chart c (f x)))) at ht
  rw [(chart c).left_inv hc] at ht
  filter_upwards [ht he] with z hz
  exact congrArg (chart d) hz.symm

private theorem metric_near {M : Model} (x : M.Point) {ε : ℝ} (hε : 0 < ε) :
    {y | distance M y x < ε} ∈ 𝓝 x := by
  obtain ⟨m, ht, hd⟩ := modelMetric M
  change _ ∈ @nhds _ (inferInstance : TopologicalSpace M.Point) x
  rw [← ht]
  let := m
  simpa only [Metric.ball, hd] using Metric.ball_mem_nhds x hε

private theorem metric_near_pair {M : Model} {x y z : M.Point} {ε : ℝ}
    (hx : distance M x z < ε / 2) (hy : distance M y z < ε / 2) :
    distance M x y < ε := by
  obtain ⟨m, _, hd⟩ := modelMetric M
  let := m
  have h := dist_triangle_right x y z
  rw [hd, hd, hd] at h
  linarith

theorem inverseOnCompacta : inverseOnCompacta_type := by
  intro ι M N l _ _ D F U f h hi hFi
  have hf := holomorphicLimit h
  have hinv := inverse_holomorphic hf hi
  let G := LimitSpec.chartInverse U f
  let GI := fun i => LimitSpec.chartInverse (D i) (F i)
  have hG := (Germs.holomorphic_iff (f '' U) G).mp hinv
  refine ⟨hG.1, (h.2.1.and hFi).mono fun i hi => inverse_holomorphic hi.1 hi.2, ?_⟩
  have hcover (K : Set N.Point) (hK : IsCompact K) (hKU : K ⊆ f '' U)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ y ∈ K, y ∈ F i '' D i ∧ distance M (GI i y) (G y) < ε := by
    have hp (y : N.Point) (hy : y ∈ K) : {p : ι × N.Point |
        p.2 ∈ F p.1 '' D p.1 ∧ distance M (GI p.1 p.2) (G p.2) < ε} ∈ l ×ˢ 𝓝 y := by
      obtain ⟨x, hx, rfl⟩ := hKU hy
      let P := {z | distance M z x < ε / 2}
      obtain ⟨V, hV, he⟩ := localCoverage h (componentwiseNonconstant_of_injOn h.1 hi) hx
        (metric_near x (half_pos hε))
      have hGx : G (f x) = x := hi.leftInvOn_invFunOn hx
      have hc := (hG.2 (f x) (mem_image_of_mem f hx)).1
      have hPV : G ⁻¹' P ∈ 𝓝 (f x) := by
        apply hc
        rw [hGx]
        exact metric_near x (half_pos hε)
      refine mem_prod_iff.mpr ⟨_, he.and hFi, _, inter_mem hV hPV, ?_⟩
      rintro ⟨i, y⟩ ⟨⟨hiV, hiI⟩, hyV, hyP⟩
      change V ⊆ F i '' (D i ∩ P) at hiV
      change InjOn (F i) (D i) at hiI
      change y ∈ V at hyV
      change G y ∈ P at hyP
      obtain ⟨z, ⟨hz, hzP⟩, rfl⟩ := hiV hyV
      have hz' : GI i (F i z) = z := hiI.leftInvOn_invFunOn hz
      refine ⟨mem_image_of_mem _ hz, ?_⟩
      change distance M (GI i (F i z)) (G (F i z)) < ε
      rw [hz']
      exact metric_near_pair hzP hyP
    obtain ⟨A, hA, V, hV, hpV⟩ := mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall hp)
    exact (show ∀ᶠ i in l, i ∈ A from hA).mono fun i hi y hy =>
      hpV (show (i, y) ∈ A ×ˢ V from ⟨hi, subset_of_mem_nhdsSet hV hy⟩)
  exact ⟨fun K hK hKU => (hcover K hK hKU 1 zero_lt_one).mono
      (fun _ hi y hy => (hi y hy).1),
    fun K hK hKU ε hε => (hcover K hK hKU ε hε).mono (fun _ hi y hy => (hi y hy).2)⟩

private theorem injOn_of_derivative_close {g : ℂ → ℂ} {B : Set ℂ} {A : ℂ}
    (hB : Convex ℝ B) (hA : A ≠ 0)
    (hg : ∀ z ∈ B, DifferentiableAt ℂ g z)
    (h : ∀ z ∈ B, ‖deriv g z - A‖ ≤ ‖A‖ / 2) : InjOn g B := by
  have hD (z : ℂ) (hz : z ∈ B) :
      HasDerivAt (fun w => g w - A * w) (deriv g z - A) z := by
    have hz' := (hg z hz).hasDerivAt
    change HasDerivAt (g - fun w => A * w) (deriv g z - A) z
    simpa only [id_eq, mul_one] using hz'.sub ((hasDerivAt_id z).const_mul A)
  intro x hx y hy heq
  have hnorm := hB.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hD z hz).hasDerivWithinAt) h hy hx
  change ‖(g x - A * x) - (g y - A * y)‖ ≤ ‖A‖ / 2 * ‖x - y‖ at hnorm
  rw [heq, show (g y - A * x) - (g y - A * y) = -(A * (x - y)) by ring,
    norm_neg, norm_mul] at hnorm
  by_contra hne
  have hpos : 0 < ‖A‖ * ‖x - y‖ :=
    mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [show ‖A‖ / 2 * ‖x - y‖ = (‖A‖ * ‖x - y‖) / 2 by ring]

theorem regularInverseGermConvergence : regularInverseGermConvergence_type := by
  intro ι M N l _ D F U f x c d h hx hc hd hdeg
  let a := chart c x
  let g := coordinateMap c d f
  let G := fun i => coordinateMap c d (F i)
  let E := coordinateDomain c d U f
  let Ei := fun i => coordinateDomain c d (D i) (F i)
  have ha : a ∈ E := by
    refine ⟨(chart c).map_source hc, ?_⟩
    change (chart c).symm (chart c x) ∈ U ∩ f ⁻¹' (chart d).source
    rw [(chart c).left_inv hc]
    exact ⟨hx, hd⟩
  have hfa : g a = chart d (f x) := coordinate_at hc
  have hf := holomorphicLimit h
  have hg : D12Complex.HolomorphicOn E g := coordinate_holomorphic hf c d
  have hG : ∀ᶠ i in l, D12Complex.HolomorphicOn (Ei i) (G i) :=
    h.2.1.mono fun i hi => coordinate_holomorphic hi c d
  let A := deriv g a
  have hana' : AnalyticAt ℂ g a :=
    (show DifferentiableOn ℂ g E from fun z hz => (hg.2 z hz).differentiableWithinAt)
      |>.analyticOnNhd hg.1 a ha
  have hA : A ≠ 0 := by
    have horder := Germs.degree_in_charts c d hf hx hc hd
    change analyticOrderNatAt (fun z => g z - chart d (f x)) a = degree f x at horder
    rw [← hfa, hdeg] at horder
    have hfinite : analyticOrderAt (fun z => g z - g a) a ≠ ⊤ := by
      intro ht
      simp [analyticOrderNatAt, ht] at horder
    have hval : analyticOrderAt (fun z => g z - g a) a = 1 := by
      rw [← Nat.cast_analyticOrderNatAt hfinite, horder]
      rfl
    have hsub : AnalyticAt ℂ (fun z => g z - g a) a := hana'.sub analyticAt_const
    have ht := (analyticOrderAt_deriv_eq_iff (n := 0) hsub
      (sub_self (g a))).mp (by simpa using hval)
    rw [deriv_sub_const_fun, Nat.cast_zero, hana'.deriv.analyticOrderAt_eq_zero] at ht
    exact ht
  have hApos := norm_pos_iff.mpr hA
  have hnear : E ∩ {z | ‖deriv g z - A‖ < ‖A‖ / 4} ∈ 𝓝 a := by
    refine inter_mem (hg.1.mem_nhds ha) ?_
    have hm := hana'.deriv.continuousAt (Metric.ball_mem_nhds A (show 0 < ‖A‖ / 4 by positivity))
    change (deriv g) ⁻¹' Metric.ball A (‖A‖ / 4) ∈ 𝓝 a at hm
    have he : ∀ᶠ z in 𝓝 a, deriv g z ∈ Metric.ball A (‖A‖ / 4) := hm
    exact he.mono fun z hz => by
      have hh := Metric.mem_ball.mp hz
      rwa [dist_eq_norm] at hh
  obtain ⟨r, hr, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let B := Metric.ball a r
  have hBE : B ⊆ E := Metric.ball_subset_closedBall.trans (hclosed.trans inter_subset_left)
  have hBg : D12Complex.HolomorphicOn B g := ⟨Metric.isOpen_ball, fun z hz => hg.2 z (hBE hz)⟩
  have hgiClosed : InjOn g (Metric.closedBall a r) :=
    injOn_of_derivative_close (convex_closedBall a r) hA
      (fun z hz => hg.2 z (hclosed hz).1) fun z hz =>
        ((hclosed hz).2 : ‖deriv g z - A‖ < ‖A‖ / 4).le.trans (by linarith)
  have hgi : InjOn g B := hgiClosed.mono Metric.ball_subset_closedBall
  have hconv := coordinate_values (limit_continuous h) h.2.2 c d
  have hder := (coordinateDerivativeConvergence h c d 1).2 _ (isCompact_closedBall a r)
    (hclosed.trans inter_subset_left) (‖A‖ / 4) (by positivity)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hder
  have hboundary : ∀ z ∈ Metric.sphere a r, g z ≠ g a := by
    intro z hz heq
    have hza := hgiClosed (Metric.sphere_subset_closedBall hz)
      (Metric.mem_closedBall_self hr.le) heq
    subst z
    exact hr.ne (by simpa using hz)
  obtain ⟨η, hη, hcov⟩ := hits_ball hG hg hconv hr
    (hclosed.trans inter_subset_left) hboundary
  have hGo : IsOpen (g '' B) := Germs.open_image (M := .plane) (N := .plane)
    hBg (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hBg.1 hgi)
    hBg.1 Subset.rfl
  obtain ⟨s, hs, hsV⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hGo.mem_nhds (mem_image_of_mem g (Metric.mem_ball_self hr)))
      (Metric.ball_mem_nhds (g a) hη))
  let V := Metric.ball (g a) s
  have hVg : V ⊆ g '' B := hsV.trans inter_subset_left
  have hVi : V ⊆ Metric.ball (g a) η := hsV.trans inter_subset_right
  have hEevent : ∀ᶠ i in l, Metric.closedBall a r ⊆ Ei i ∧
      D12Complex.HolomorphicOn B (G i) ∧ InjOn (G i) B ∧ V ⊆ G i '' B := by
    filter_upwards [hG, hder, hcov] with i hi herr ⟨hBi, hiV⟩
    have hh : D12Complex.HolomorphicOn B (G i) :=
      ⟨Metric.isOpen_ball, fun z hz => hi.2 z (hBi (Metric.ball_subset_closedBall hz))⟩
    refine ⟨hBi, hh, injOn_of_derivative_close (convex_ball _ _) hA
      (fun z hz => hh.2 z hz) ?_, hVi.trans hiV⟩
    intro z hz
    have hz' := Metric.ball_subset_closedBall hz
    have hzsmall : ‖deriv g z - A‖ < ‖A‖ / 4 := (hclosed hz').2
    have he := herr z hz'
    rw [dist_eq_norm] at he
    calc
      ‖deriv (G i) z - A‖ ≤ ‖deriv (G i) z - deriv g z‖ + ‖deriv g z - A‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖A‖ / 2 := by linarith
  have hconvB : HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun _ => B) G B g :=
    ⟨Metric.isOpen_ball, hEevent.mono fun _ hi => hi.2.1,
      fun _ _ hKB => Eventually.of_forall fun _ => hKB,
      fun K hK hKB => hconv.2 K hK (hKB.trans hBE)⟩
  have hInv := inverseOnCompacta hconvB hgi (hEevent.mono fun _ hi => hi.2.2.1)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hInvV : HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => V)
      (fun i => LimitSpec.chartInverse B (G i)) V (LimitSpec.chartInverse B g) := by
    refine ⟨hVopen, ?_, fun _ _ hKV => Eventually.of_forall fun _ => hKV,
      fun K hK hKV => hInv.2.2.2 K hK (hKV.trans hVg)⟩
    filter_upwards [hInv.2.1, hEevent] with i hi hVi'
    exact holomorphic_restrict hi hVopen hVi'.2.2.2
  rw [← hfa]
  exact ⟨r, s, hr, hs, hclosed.trans inter_subset_left, hgi, hVg,
    hEevent.mono fun _ hi => ⟨hi.1, hi.2.2⟩, hInvV⟩

end YeChenII

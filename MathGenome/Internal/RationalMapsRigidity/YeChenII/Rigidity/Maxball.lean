import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Maxball
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFinite
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTrap
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
import Mathlib.Dynamics.PeriodicPts.Defs
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology Function

namespace YeChenII

open private criticalWeight_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFinite
open private forwardOrbit_eq_cycle attractingCycles_eq_of_mem_basins from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
open private pointwise_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private jointRatIterate from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTrap
open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

namespace Maxball

private local instance parameterRatTopology (d : ℕ) : TopologicalSpace (Rat d) :=
  RatdefsSpec.ratTopology d

open ClParamdefsSpec (ParameterSpace CoefficientIndex)
open ClRootsSpec (simpleCriticalLocus criticalWeight rootRelation)
open ClBallSpec (ratOnBall)

private abbrev Par (d : ℕ) := ParameterSpace (2 * d + 1)

private abbrev chartRat {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d) :=
  ClParamdefsSpec.ratInCoefficientChart (by omega : 1 ≤ d) i

private abbrev domain {d : ℕ} (i : CoefficientIndex d) :=
  ClParamdefsSpec.rationalChartDomain i

private theorem holo_mono {n : ℕ} {U V : Set (ParameterSpace n)} {f : ParameterSpace n → S}
    (hf : ClParamdefsSpec.ParameterSphereHolomorphicOn U f)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    ClParamdefsSpec.ParameterSphereHolomorphicOn V f := by
  refine ⟨hV, fun t ht => ?_⟩
  obtain ⟨c, W, hW, htW, hWU, hm, hd⟩ := hf.2 t (hVU ht)
  exact ⟨c, W ∩ V, hW.inter hV, ⟨htW, ht⟩, inter_subset_right,
    hm.mono_left inter_subset_left, hd.mono inter_subset_left⟩

private theorem initialBall {d : ℕ} (hd : 2 ≤ d) {U : Set (Rat d)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (i : CoefficientIndex d) (a : Par d) (r : ℝ), 0 < r ∧
      ∃ hB : Metric.ball a r ⊆ domain i,
        ∀ t : Metric.ball a r, ratOnBall hd i hB t ∈ U ∩ simpleCriticalLocus d := by
  obtain ⟨f, hfU, hfs⟩ := (simpleCritical_properties hd).2.2.inter_open_nonempty _ hU hne
  obtain ⟨ho, he, hc⟩ := rat_coefficient_charts hd
  obtain ⟨i, t, ht⟩ := hc f
  let V := chartRat hd i ⁻¹' (U ∩ simpleCriticalLocus d)
  have hV : IsOpen V := (hU.inter (simpleCritical_properties hd).1).preimage (he i).continuous
  have htV : t ∈ V := by
    change chartRat hd i t ∈ U ∩ simpleCriticalLocus d
    rw [show chartRat hd i t = f from ht]
    exact ⟨hfU, hfs⟩
  have hW := (ho i).isOpenMap_subtype_val _ hV
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (show t.val ∈ Subtype.val '' V from ⟨t, htV, rfl⟩))
  have hB : Metric.ball t.val r ⊆ domain i := by
    intro y hy
    obtain ⟨s, _, rfl⟩ := hsub hy
    exact s.property
  refine ⟨i, t.val, r, hr, hB, fun y => ?_⟩
  obtain ⟨s, hs, hsy⟩ := hsub y.property
  have e : s = ⟨y.val, hB y.property⟩ := Subtype.ext hsy
  change chartRat hd i s ∈ U ∩ simpleCriticalLocus d at hs
  change chartRat hd i ⟨y.val, hB y.property⟩ ∈ U ∩ simpleCriticalLocus d
  rwa [← e]

private theorem criticalLabels {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (a : Par d) {r : ℝ} (hr : 0 < r) (hB : Metric.ball a r ⊆ domain i)
    (hs : ∀ t : Metric.ball a r, ratOnBall hd i hB t ∈ simpleCriticalLocus d) :
    ∃ c : Fin (2 * d - 2) → Par d → S,
      (∀ j, ClParamdefsSpec.ParameterSphereHolomorphicOn (Metric.ball a r) (c j)) ∧
      (∀ t : Metric.ball a r, Injective (fun j => c j t.val)) ∧
      (∀ t : Metric.ball a r, range (fun j => c j t.val) =
        DegreeDefsSpec.criticalSet univ (ratOnBall hd i hB t).val) := by
  classical
  let B := Metric.ball a r
  let t₀ : B := ⟨a, Metric.mem_ball_self hr⟩
  let lift (t : B) : domain i := ⟨t.val, hB t.property⟩
  let f (t : B) := ratOnBall hd i hB t
  let R := rootRelation (criticalWeight i)
  have hcrit (t : B) (z : S) : R t.val z ↔ z ∈ DegreeDefsSpec.criticalSet univ (f t).val :=
    criticalWeight_pos hd i (lift t) z
  have hsimple (t : B) (z : S) (hz : R t.val z) : criticalWeight i t.val z = 1 := by
    rw [(criticalRootVariation hd i).2.2 (lift t) z]
    change DegreeDefsSpec.localDegree (f t).val z - 1 = 1
    rw [hs t z ((hcrit t z).mp hz)]
  obtain ⟨g, ⟨hg, hall⟩, _⟩ := (criticalRootVariation hd i).2.1.2.2 a r hB
    (fun t ht z hz => hsimple ⟨t, ht⟩ z hz) t₀
  obtain ⟨K, hK, hsum⟩ := rat_total_ramification hd (f t₀)
  have hcard : K.card = 2 * d - 2 := by
    calc
      K.card = ∑ z ∈ K, (DegreeDefsSpec.localDegree (f t₀).val z - 1) := by
        rw [Finset.sum_congr rfl (g := fun _ => 1) (fun z hz => by
          rw [hs t₀ z ((hK z).mp hz)])]
        simp
      _ = _ := hsum
  let e : Fin (2 * d - 2) ≃ ↥K := (Finset.equivFinOfCardEq hcard).symm
  let e' : ↥K ≃ {z : S // R t₀.val z} :=
    Equiv.subtypeEquivRight fun z => (hK z).trans (hcrit t₀ z).symm
  let l := e.trans e'
  let c (j : Fin (2 * d - 2)) (t : Par d) :=
    if ht : t ∈ B then g (l j) ⟨t, ht⟩ else DiskSpec.sphereInfty
  have hval (j) (t : B) : c j t.val = g (l j) t := dite_eq_left t.property
  refine ⟨c, fun j => (hg (l j)).1.2, fun t j k h => ?_, fun t => ?_⟩
  · change c j t.val = c k t.val at h
    rw [hval, hval] at h
    exact l.injective ((hall t).1 h)
  · ext z
    constructor
    · rintro ⟨j, rfl⟩
      change c j t.val ∈ DegreeDefsSpec.criticalSet univ (f t).val
      rw [hval]
      exact (hcrit t _).mp ((hg (l j)).1.1 t)
    · intro hz
      obtain ⟨j, hj⟩ := (hall t).2 z ((hcrit t z).mpr hz)
      obtain ⟨k, rfl⟩ := l.surjective j
      exact ⟨k, (hval k t).trans hj⟩

private theorem cycle_phases {d : ℕ} {f : Rat d} {C : Cycle f} {a : S} {p : ℕ}
    (hp : HasExactPeriod f a p) (hC : C.val = forwardOrbit f a) :
    range (fun j : Fin p => ratIterate f j.val a) = C.val ∧
      Injective (fun j : Fin p => ratIterate f j.val a) := by
  have hper : IsPeriodicPt f.val p a := hp.2.1
  have hm : minimalPeriod f.val a = p := by
    have hle := hper.minimalPeriod_le hp.1
    exact hle.antisymm (le_of_not_gt fun h => hp.2.2 _ (hper.minimalPeriod_pos hp.1) h
      (isPeriodicPt_minimalPeriod f.val a))
  constructor
  · rw [hC]
    apply Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨j.val, rfl⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨⟨n % p, Nat.mod_lt _ hp.1⟩, hper.iterate_mod_apply n⟩
  · intro j k he
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hm]; exact j.isLt)
      (by rw [hm]; exact k.isLt)).mp he)

private theorem cycle_critical {d : ℕ} (hd : 2 ≤ d) {f : Rat d} {C : Cycle f}
    (hC : IsAttractingCycle C) :
    ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, TendsToCycle c C := by
  obtain ⟨U, hU, c, hc, hcrit⟩ := attractingCycle_has_criticalPoint hd hC
  obtain ⟨_, a, _, _, rfl⟩ := hU
  exact ⟨c, hcrit, connectedComponentIn_subset _ a hc⟩

private theorem strictEntry {d : ℕ} {f : Rat d} {C : Cycle f} (hC : IsAttractingCycle C)
    {a y : S} {p : ℕ} (ha : a ∈ C.val) (hp : HasExactPeriod f a p)
    (hy : TendsToCycle y C) (D : Fin p → Set S)
    (hD : ∀ j, IsOpen (D j) ∧ ratIterate f j.val a ∈ D j) :
    ∃ (n : ℕ) (j : Fin p), ratIterate f n y ∈ D j := by
  obtain ⟨U, b, _, hyU, _, hbC, hlim⟩ := (attracting_basin C hC).2.2.2 y hy a p ha hp
  obtain ⟨j, hj⟩ := (cycle_phases hp (forwardOrbit_eq_cycle ha).symm).1.symm ▸ hbC
  have ht : Tendsto (fun n : ℕ => ratIterate f (p * n) y) atTop (𝓝 b) := by
    have h := pointwise_at (hlim 0 hp.1) hyU
    change Tendsto (fun n : ℕ => RatdefsSpec.ratIterate f (p * n + 0) y) atTop (𝓝 b) at h
    change Tendsto (fun n : ℕ => RatdefsSpec.ratIterate f (p * n) y) atTop (𝓝 b)
    simpa only [Nat.add_zero] using h
  obtain ⟨n, hn⟩ := (ht.eventually ((hD j).1.mem_nhds (hj ▸ (hD j).2))).exists
  exact ⟨p * n, j, hn⟩

private structure ContinuedCycle {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (t₀ : domain i) (p : ℕ) (x : Fin p → S) (W : Fin p → Set S) where
  V : Set (Par d)
  open_V : IsOpen V
  base_mem : t₀.val ∈ V
  subset_chart : V ⊆ domain i
  disks : Fin p → Set S
  disk_open : ∀ j, IsOpen (disks j)
  disk_center : ∀ j, x j ∈ disks j
  disk_subset : ∀ j, disks j ⊆ W j
  points : Par d → Fin p → S
  holomorphic : ∀ j, ClParamdefsSpec.ParameterSphereHolomorphicOn V (fun t => points t j)
  cycle : (t : V) → Cycle (chartRat hd i ⟨t.val, subset_chart t.property⟩)
  attracting : ∀ t, IsAttractingCycle (cycle t)
  range_points : ∀ t, (cycle t).val = range (points t.val)
  inside : ∀ (t : V) j, points t.val j ∈ disks j
  exact_period : ∀ (t : V) j, HasExactPeriod (chartRat hd i ⟨t.val, subset_chart t.property⟩)
    (points t.val j) p
  next : ∀ (t : V) j, (chartRat hd i ⟨t.val, subset_chart t.property⟩).val (points t.val j) =
    points t.val (ClTrapSpec.next j)
  captures : ∀ (t : V) y n j,
    ratIterate (chartRat hd i ⟨t.val, subset_chart t.property⟩) n y ∈ disks j →
      TendsToCycle y (cycle t)

private theorem continueCycle {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (t₀ : domain i) {C : Cycle (chartRat hd i t₀)} (hC : IsAttractingCycle C)
    {a : S} {p : ℕ} (ha : a ∈ C.val) (hp : HasExactPeriod (chartRat hd i t₀) a p)
    (W : Fin p → Set S)
    (hW : ∀ j, IsOpen (W j) ∧ ratIterate (chartRat hd i t₀) j.val a ∈ W j) :
    Nonempty (ContinuedCycle hd i t₀ p (fun j => ratIterate (chartRat hd i t₀) j.val a) W) := by
  obtain ⟨r, V, hV, h₀, hsub, b, μ, C', _, hD, _, hb, _, hdata, hcap⟩ :=
    attracting_cycle_trapping hd i t₀ C hC a p ha hp W hW
  exact ⟨⟨V, hV, h₀, hsub, _, fun j => (hD j).2.1, fun j => (hD j).2.2.1,
    fun j => subset_closure.trans (hD j).2.2.2.1,
    b, hb, C', fun t => (hdata t).1, fun t => (hdata t).2.2.1,
    fun t j => ((hdata t).2.2.2 j).1, fun t j => ((hdata t).2.2.2 j).2.1,
    fun t j => ((hdata t).2.2.2 j).2.2.1, hcap⟩⟩

private theorem packageBall {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (center : Par d) (radius : ℝ) (hr : 0 < radius)
    (hB : Metric.ball center radius ⊆ domain i) (U : Set (Rat d))
    (hU : ∀ t : Metric.ball center radius, ratOnBall hd i hB t ∈ U)
    (c : Fin (2 * d - 2) → Par d → S)
    (hcHol : ∀ l, ClParamdefsSpec.ParameterSphereHolomorphicOn (Metric.ball center radius) (c l))
    (hcInj : ∀ t : Metric.ball center radius, Injective (fun l => c l t.val))
    (hcAll : ∀ t : Metric.ball center radius, range (fun l => c l t.val) =
      DegreeDefsSpec.criticalSet univ (ratOnBall hd i hB t).val)
    (hcSimple : ∀ t : Metric.ball center radius, ratOnBall hd i hB t ∈ simpleCriticalLocus d)
    {m : ℕ} (p : Fin m → ℕ) (hp : ∀ j, 0 < p j)
    {t₀ : domain i} {x : (j : Fin m) → Fin (p j) → S} {W : S → Set S}
    (L : ∀ j, ContinuedCycle hd i t₀ (p j) (x j) (fun k => W (x j k)))
    (hL : ∀ j, Metric.ball center radius ⊆ (L j).V)
    (hX : Injective (fun jk : Σ j, Fin (p j) => x jk.1 jk.2))
    (hW : (range (fun jk : Σ j, Fin (p j) => x jk.1 jk.2)).PairwiseDisjoint W)
    (A : Finset (Fin (2 * d - 2))) (hA : A.card < 2 * d - 2)
    (assign : ↥A → Fin m) (hassign : Surjective assign)
    (hkept : ∀ (t : Metric.ball center radius) (l : ↥A),
      TendsToCycle (c l.val t.val) ((L (assign l)).cycle ⟨t.val, hL (assign l) t.property⟩))
    (hno : ∀ (t : Metric.ball center radius) (l : Fin (2 * d - 2)), l ∉ A →
      ∀ D : Cycle (ratOnBall hd i hB t), IsAttractingCycle D → ¬ TendsToCycle (c l t.val) D) :
    ∃ B : ParameterBall d, ∀ t : B.ball, B.rat t ∈ U := by
  let T := Metric.ball center radius
  let lift (t : T) (j : Fin m) : (L j).V := ⟨t.val, hL j t.property⟩
  let K (t : T) (j : Fin m) : Cycle (ratOnBall hd i hB t) := (L j).cycle (lift t j)
  have hK (t : T) (j : Fin m) : IsAttractingCycle (K t j) := (L j).attracting (lift t j)
  let X (jk : Σ j, Fin (p j)) := x jk.1 jk.2
  have hsep (t : T) {j j' : Fin m} {k : Fin (p j)} {k' : Fin (p j')}
      (he : (L j).points t.val k = (L j').points t.val k') :
      (⟨j, k⟩ : Σ j, Fin (p j)) = ⟨j', k'⟩ := by
    by_contra hne
    have hdis := hW (mem_range_self (f := X) ⟨j, k⟩)
      (mem_range_self (f := X) ⟨j', k'⟩) (hX.ne hne)
    have hk := (L j).disk_subset k ((L j).inside (lift t j) k)
    have hk' := (L j').disk_subset k' ((L j').inside (lift t j') k')
    exact Set.disjoint_left.mp hdis hk (he ▸ hk')
  have hexhaustive (t : T) (D : Cycle (ratOnBall hd i hB t)) (hD : IsAttractingCycle D) :
      ∃ j, K t j = D := by
    classical
    obtain ⟨v, hv, hlim⟩ := cycle_critical hd hD
    rw [← hcAll t] at hv
    obtain ⟨l, rfl⟩ := hv
    have hl : l ∈ A := by
      by_contra hl
      exact hno t l hl D hD hlim
    let label : ↥A := ⟨l, hl⟩
    exact ⟨assign label, attractingCycles_eq_of_mem_basins (hK t _) hD (hkept t label) hlim⟩
  let ball : ParameterBall d :=
    { degree_ge_two := hd
      chart := i
      center := center
      radius := radius
      radius_pos := hr
      ball_subset_chart := hB
      criticalPoint := c
      critical_holomorphic := hcHol
      critical_injective := fun t ht => hcInj ⟨t, ht⟩
      critical_exhaustive := hcAll
      critical_simple := fun t l => hcSimple t _ (by
        rw [← hcAll t]
        exact mem_range_self l)
      cycleCount := m
      period := p
      period_pos := hp
      cyclePoint := fun j k t => (L j).points t k
      cycle_holomorphic := fun j k =>
        holo_mono ((L j).holomorphic k) Metric.isOpen_ball (hL j)
      cycle_injective := fun t ht j k k' he =>
        @sigma_mk_injective (Fin m) (fun j => Fin (p j)) j k k' (hsep ⟨t, ht⟩ he)
      cycle_exact_period := fun t j k => (L j).exact_period (lift t j) k
      cycle_next := fun t j k => (L j).next (lift t j) k
      cycle := K
      cycle_points := fun t j => (L j).range_points (lift t j)
      cycle_attracting := hK
      cycle_disjoint := by
        intro t j j' hj
        rw [(L j).range_points (lift t j), (L j').range_points (lift t j')]
        apply Set.disjoint_left.mpr
        rintro y ⟨k, rfl⟩ ⟨k', he⟩
        exact hj (congrArg Sigma.fst (hsep t he.symm))
      cycle_exhaustive := hexhaustive
      attracted := A
      attracted_lt := hA
      assignedCycle := assign
      assignedCycle_surjective := hassign
      attracted_tends := hkept
      remaining_unattracted := hno }
  exact ⟨ball, hU⟩

private theorem continueAllCycles {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (tChart : domain i) :
    let f := chartRat hd i tChart
    ∃ (m : ℕ) (C : Fin m → Cycle f),
      (∀ j, IsAttractingCycle (C j)) ∧ Injective C ∧
      (∀ D : Cycle f, IsAttractingCycle D → ∃ j, C j = D) ∧
      ∃ (z : Fin m → S) (p : Fin m → ℕ),
        (∀ j, HasExactPeriod f (z j) (p j)) ∧ (∀ j, z j ∈ (C j).val) ∧
        ∃ W : S → Set S,
          let x (j : Fin m) (k : Fin (p j)) := ratIterate f k.val (z j)
          let X (jk : Σ j, Fin (p j)) := x jk.1 jk.2
          Injective X ∧ (range X).PairwiseDisjoint W ∧
          Nonempty (∀ j, ContinuedCycle hd i tChart (p j) (x j) (fun k => W (x j k))) := by
  classical
  let f := chartRat hd i tChart
  let A := {C : Cycle f | IsAttractingCycle C}
  let : Fintype A := (attractingCycles_finite f hd).fintype
  let J := Fin (Fintype.card A)
  let e : J ≃ A := (Fintype.equivFin A).symm
  let C (j : J) : Cycle f := (e j).val
  have hC (j : J) : IsAttractingCycle (C j) := (e j).property
  have hCin : Injective C := fun _ _ h => e.injective (Subtype.ext h)
  have hCsurj (K : Cycle f) (hK : IsAttractingCycle K) : ∃ j, C j = K := by
    obtain ⟨j, hj⟩ := e.surjective ⟨K, hK⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  choose z p hp hrepr using fun j : J => (C j).property
  let x (j : J) (k : Fin (p j)) := ratIterate f k.val (z j)
  have phase (j : J) : range (x j) = (C j).val ∧ Injective (x j) :=
    cycle_phases (hp j) (hrepr j)
  let X : (Σ j : J, Fin (p j)) → S := fun jk => x jk.1 jk.2
  have hX : Injective X := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    change x j k = x j' k' at h
    have h₁ : x j k ∈ (C j).val := (phase j).1 ▸ mem_range_self k
    have h₂ : x j' k' ∈ (C j').val := (phase j').1 ▸ mem_range_self k'
    have heq : j = j' := by
      apply hCin
      apply Subtype.ext
      rw [← forwardOrbit_eq_cycle h₁, ← forwardOrbit_eq_cycle h₂, h]
    subst j'
    obtain rfl := (phase j).2 h
    rfl
  obtain ⟨W, hW, hWdisj⟩ := (finite_range X).t2_separation
  have hbase (j : J) : z j ∈ (C j).val := by
    rw [hrepr j]
    exact ⟨0, rfl⟩
  let L (j : J) : ContinuedCycle hd i tChart (p j) (x j) (fun k => W (x j k)) :=
    Classical.choice (continueCycle hd i tChart (hC j) (hbase j) (hp j)
      (fun k => W (x j k)) (fun k => ⟨(hW _).2, (hW _).1⟩))
  exact ⟨Fintype.card A, C, hC, hCin, hCsurj, z, p, hp, hbase, W, hX, hWdisj, ⟨L⟩⟩

private theorem shrinkBall {X J : Type} [MetricSpace X] [Finite J] {a : X} {r : ℝ}
    (t₀ : Metric.ball a r) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (htV : ∀ j, t₀.val ∈ V j) (P : Metric.ball a r → Prop) (hevent : ∀ᶠ t in 𝓝 t₀, P t) :
    ∃ s > 0, ∃ hsub : Metric.ball t₀.val s ⊆ Metric.ball a r,
      (∀ j, Metric.ball t₀.val s ⊆ V j) ∧
      ∀ t : Metric.ball t₀.val s, P ⟨t.val, hsub t.property⟩ := by
  obtain ⟨N, hNsub, hNopen, htN⟩ := mem_nhds_iff.mp hevent
  have hN' : IsOpen (Subtype.val '' N : Set X) :=
    Metric.isOpen_ball.isOpenMap_subtype_val _ hNopen
  have hnbhd : (Subtype.val '' N : Set X) ∩ ⋂ j, V j ∈ 𝓝 t₀.val :=
    inter_mem (hN'.mem_nhds ⟨t₀, htN, rfl⟩)
      (iInter_mem.mpr fun j => (hV j).mem_nhds (htV j))
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp hnbhd
  have hsub : Metric.ball t₀.val s ⊆ Metric.ball a r := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := (hsmall ht).1
    exact u.property
  refine ⟨s, hs, hsub, fun j _ ht => mem_iInter.mp (hsmall ht).2 j, fun t => ?_⟩
  obtain ⟨u, hu, he⟩ := (hsmall t.property).1
  have heq : u = ⟨t.val, hsub t.property⟩ := Subtype.ext he
  exact heq ▸ hNsub hu

private theorem parameterIterateContinuous {d : ℕ} (hd : 2 ≤ d)
    (i : CoefficientIndex d) {a : Par d} {r : ℝ}
    (hB : Metric.ball a r ⊆ domain i) {c : Par d → S}
    (hc : ClParamdefsSpec.ParameterSphereHolomorphicOn (Metric.ball a r) c)
    (t₀ : Metric.ball a r) (n : ℕ) :
    ContinuousAt (fun t : Metric.ball a r =>
      ratIterate (ratOnBall hd i hB t) n (c t.val)) t₀ := by
  let f : Metric.ball a r → Rat d := ratOnBall hd i hB
  have hf : Continuous f :=
    (rat_coefficient_charts hd).2.1 i |>.continuous.comp
      (continuous_subtype_val.subtype_mk (fun t : Metric.ball a r => hB t.property))
  have hcrit := (parameterSphereContinuousAt hc t₀.property).comp
    continuous_subtype_val.continuousAt
  exact (jointRatIterate n).continuousAt.comp (hf.continuousAt.prodMk hcrit)

private theorem commonBall {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    {a : Par d} {r : ℝ} (hB : Metric.ball a r ⊆ domain i) (t₀ : Metric.ball a r)
    {J E : Type} [Finite J] [Finite E]
    (V : J → Set (Par d)) (hV : ∀ j, IsOpen (V j)) (htV : ∀ j, t₀.val ∈ V j)
    (c : E → Par d → S)
    (hcHol : ∀ l, ClParamdefsSpec.ParameterSphereHolomorphicOn (Metric.ball a r) (c l))
    (D : E → Set S) (hD : ∀ l, IsOpen (D l)) (n : E → ℕ)
    (hentry : ∀ l, ratIterate (ratOnBall hd i hB t₀) (n l) (c l t₀.val) ∈ D l) :
    ∃ s > 0, ∃ hsmall : Metric.ball t₀.val s ⊆ Metric.ball a r,
      (∀ j, Metric.ball t₀.val s ⊆ V j) ∧
      ∀ (t : Metric.ball t₀.val s) l,
        ratIterate (ratOnBall hd i hB ⟨t.val, hsmall t.property⟩) (n l) (c l t.val) ∈ D l := by
  have hentries : ∀ᶠ t : Metric.ball a r in 𝓝 t₀, ∀ l,
      ratIterate (ratOnBall hd i hB t) (n l) (c l t.val) ∈ D l := by
    apply eventually_all.2
    intro l
    exact parameterIterateContinuous hd i hB (hcHol l) t₀ (n l) ((hD l).mem_nhds (hentry l))
  exact shrinkBall t₀ V hV htV (fun t => ∀ l,
    ratIterate (ratOnBall hd i hB t) (n l) (c l t.val) ∈ D l) hentries

private theorem maximizeAttracted {d : ℕ} {B : Type} {M : ℕ}
    (f : B → Rat d) (c : Fin M → B → S) (tBase : B) :
    ∃ attracted : B → Finset (Fin M),
      (∀ t j, j ∈ attracted t ↔ ∃ C : Cycle (f t), IsAttractingCycle C ∧ TendsToCycle (c j t) C) ∧
      ∃ t₀, ∀ t, (attracted t).card ≤ (attracted t₀).card := by
  classical
  let attracted (t : B) : Finset (Fin M) := Finset.univ.filter fun j =>
    ∃ C : Cycle (f t), IsAttractingCycle C ∧ TendsToCycle (c j t) C
  have hmem (t : B) (j : Fin M) : j ∈ attracted t ↔
      ∃ C : Cycle (f t), IsAttractingCycle C ∧ TendsToCycle (c j t) C := by
    simp [attracted]
  let count (t : B) := (attracted t).card
  have hbound (t : B) : count t ≤ M := by
    simpa [count] using Finset.card_le_univ (attracted t)
  have hfinite : (range count).Finite :=
    (finite_Iic (M)).subset (forall_mem_range.mpr hbound)
  obtain ⟨_, hn, hmax⟩ := Finset.exists_max_image hfinite.toFinset id
    (hfinite.toFinset_nonempty.mpr ⟨_, ⟨tBase, rfl⟩⟩)
  obtain ⟨t₀, rfl⟩ := hfinite.mem_toFinset.mp hn
  have hmax' (t : B) : count t ≤ count t₀ := hmax _ (hfinite.mem_toFinset.mpr (mem_range_self t))
  exact ⟨attracted, hmem, t₀, hmax'⟩

private theorem assignAttracted {d n m : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (c : Fin n → S) (hcAll : range c = DegreeDefsSpec.criticalSet univ f.val)
    (A : Finset (Fin n)) (hA : ∀ l, l ∈ A ↔
      ∃ D : Cycle f, IsAttractingCycle D ∧ TendsToCycle (c l) D)
    (C : Fin m → Cycle f) (hC : ∀ j, IsAttractingCycle (C j))
    (hCin : Injective C) (hCsurj : ∀ D : Cycle f, IsAttractingCycle D → ∃ j, C j = D) :
    ∃ assign : ↥A → Fin m, Surjective assign ∧ ∀ l, TendsToCycle (c l.val) (C (assign l)) := by
  have hassign (l : ↥A) : ∃ j, TendsToCycle (c l.val) (C j) := by
    obtain ⟨K, hK, hlim⟩ := (hA l.val).mp l.property
    obtain ⟨j, rfl⟩ := hCsurj K hK
    exact ⟨j, hlim⟩
  choose assign htends using hassign
  refine ⟨assign, ?_, htends⟩
  intro j
  obtain ⟨v, hv, hlim⟩ := cycle_critical hd (hC j)
  rw [← hcAll] at hv
  obtain ⟨l, rfl⟩ := hv
  let label : ↥A := ⟨l, (hA l).mpr ⟨C j, hC j, hlim⟩⟩
  exact ⟨label, hCin (attractingCycles_eq_of_mem_basins (hC (assign label)) (hC j)
    (htends label) hlim)⟩

private theorem persistenceBall {d m : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    {a : Par d} {r : ℝ} (hB : Metric.ball a r ⊆ domain i)
    (t₀ : Metric.ball a r) (C : Fin m → Cycle (ratOnBall hd i hB t₀))
    (hC : ∀ j, IsAttractingCycle (C j)) (z : Fin m → S) (p : Fin m → ℕ)
    (hp : ∀ j, HasExactPeriod (ratOnBall hd i hB t₀) (z j) (p j))
    (hz : ∀ j, z j ∈ (C j).val)
    {W : S → Set S}
    (L : ∀ j,
      let x (k : Fin (p j)) := ratIterate (ratOnBall hd i hB t₀) k.val (z j)
      ContinuedCycle hd i ⟨t₀.val, hB t₀.property⟩ (p j) x (fun k => W (x k)))
    {E : Type} [Finite E] (c : E → Par d → S)
    (hcHol : ∀ l, ClParamdefsSpec.ParameterSphereHolomorphicOn (Metric.ball a r) (c l))
    (assign : E → Fin m) (htends : ∀ l, TendsToCycle (c l t₀.val) (C (assign l))) :
    ∃ s > 0, Metric.ball t₀.val s ⊆ Metric.ball a r ∧
      ∃ hL : ∀ j, Metric.ball t₀.val s ⊆ (L j).V,
        ∀ (t : Metric.ball t₀.val s) l, TendsToCycle (c l t.val)
          ((L (assign l)).cycle ⟨t.val, hL (assign l) t.property⟩) := by
  have hentry (l : E) : ∃ n k,
      ratIterate (ratOnBall hd i hB t₀) n (c l t₀.val) ∈ (L (assign l)).disks k :=
    strictEntry (hC (assign l)) (hz (assign l)) (hp (assign l)) (htends l)
      (L (assign l)).disks (fun k => ⟨(L (assign l)).disk_open k, (L (assign l)).disk_center k⟩)
  choose n k hk using hentry
  obtain ⟨s, hs, hsub, hL, hentries⟩ := commonBall hd i hB t₀
    (fun j => (L j).V) (fun j => (L j).open_V) (fun j => (L j).base_mem)
    c hcHol (fun l => (L (assign l)).disks (k l)) (fun l => (L (assign l)).disk_open (k l)) n hk
  refine ⟨s, hs, hsub, hL, fun t l => ?_⟩
  have h := hentries t l
  change ratIterate (chartRat hd i ⟨t.val, hB (hsub t.property)⟩) (n l) (c l t.val) ∈
    (L (assign l)).disks (k l) at h
  exact (L (assign l)).captures ⟨t.val, hL (assign l) t.property⟩ (c l t.val) (n l) (k l) h

private theorem ratOnBall_restrict {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    {a b : Par d} {r s : ℝ} (hB : Metric.ball a r ⊆ domain i)
    (hsub : Metric.ball b s ⊆ Metric.ball a r) (t : Metric.ball b s) :
    ratOnBall hd i (hsub.trans hB) t = ratOnBall hd i hB ⟨t.val, hsub t.property⟩ :=
  Eq.refl (chartRat hd i ⟨t.val, hB (hsub t.property)⟩)

private theorem exists_ball {d : ℕ} (hd : 2 ≤ d) (U : Set (Rat d))
    (hU : IsOpen U) (hne : U.Nonempty) (hno : ∀ f ∈ U, ¬ Hyperbolic f) :
    ∃ B : ParameterBall d, ∀ t : B.ball, B.rat t ∈ U := by
  classical
  obtain ⟨i, a, r, hr, hB, hBU⟩ := initialBall hd hU hne
  obtain ⟨c, hcHol, hcInj, hcAll⟩ := criticalLabels hd i a hr hB (fun t => (hBU t).2)
  let B := Metric.ball a r
  let f : B → Rat d := ratOnBall hd i hB
  let I := Fin (2 * d - 2)
  obtain ⟨attracted, hmem, t₀, hmax'⟩ :=
    maximizeAttracted f (fun (j : I) t => c j t.val) ⟨a, Metric.mem_ball_self hr⟩
  have hproper : (attracted t₀).card < 2 * d - 2 := by
    suffices (attracted t₀).card < Fintype.card I by simpa [I] using this
    apply (Finset.card_lt_iff_ne_univ _).mpr
    intro hall
    apply hno (f t₀) (hBU t₀).1
    intro z hz
    change z ∈ DegreeDefsSpec.criticalSet univ (ratOnBall hd i hB t₀).val at hz
    rw [← hcAll t₀] at hz
    obtain ⟨j, rfl⟩ := hz
    exact (hmem t₀ j).mp (hall.symm ▸ Finset.mem_univ j)
  let tChart : domain i := ⟨t₀.val, hB t₀.property⟩
  obtain ⟨m, C, hC, hCin, hCsurj, z, p, hp, hbase, W, hX, hWdisj, ⟨L⟩⟩ :=
    continueAllCycles hd i tChart
  let J := Fin m
  obtain ⟨assign, hassSurj, htends⟩ :=
    assignAttracted hd (f t₀) (fun l => c l t₀.val) (hcAll t₀)
      (attracted t₀) (hmem t₀) C hC hCin hCsurj
  obtain ⟨s, hs, hsub, hjSub, hkept⟩ := persistenceBall hd i hB t₀ C hC z p hp hbase L
    (fun l : ↥(attracted t₀) => c l.val) (fun l => hcHol l.val) assign htends
  let B' := Metric.ball t₀.val s
  let lift (t : B') : B := ⟨t.val, hsub t.property⟩
  let liftCycle (t : B') (j : J) : (L j).V := ⟨t.val, hjSub j t.property⟩
  let K (t : B') (j : J) : Cycle (f (lift t)) := (L j).cycle (liftCycle t j)
  have hK (t : B') (j : J) : IsAttractingCycle (K t j) := (L j).attracting (liftCycle t j)
  have hsame (t : B') : attracted t₀ = attracted (lift t) :=
    Finset.eq_of_subset_of_card_le
      (fun l hl => (hmem (lift t) l).mpr
        ⟨K t (assign ⟨l, hl⟩), hK t _, hkept t ⟨l, hl⟩⟩) (hmax' (lift t))
  have hfEq (t : B') : ratOnBall hd i (hsub.trans hB) t = f (lift t) :=
    ratOnBall_restrict hd i hB hsub t
  have hfinalU (t : B') : ratOnBall hd i (hsub.trans hB) t ∈ U := by
    rw [hfEq t]
    exact (hBU (lift t)).1
  have hfinalSimple (t : B') : ratOnBall hd i (hsub.trans hB) t ∈ simpleCriticalLocus d := by
    rw [hfEq t]
    exact (hBU (lift t)).2
  have hfinalAll (t : B') : range (fun l => c l t.val) =
      DegreeDefsSpec.criticalSet univ (ratOnBall hd i (hsub.trans hB) t).val := by
    rw [hfEq t]
    exact hcAll (lift t)
  have hfinalNo (t : B') (l : I) (hl : l ∉ attracted t₀) :
      ∀ D : Cycle (ratOnBall hd i (hsub.trans hB) t),
        IsAttractingCycle D → ¬ TendsToCycle (c l t.val) D := by
    rw [hfEq t]
    intro D hD hlim
    have hnew := (hmem (lift t) l).mpr ⟨D, hD, hlim⟩
    rw [← hsame t] at hnew
    exact hl hnew
  exact packageBall hd i t₀.val s hs (hsub.trans hB) U hfinalU
    c (fun l => holo_mono (hcHol l) Metric.isOpen_ball hsub) (fun t => hcInj (lift t))
    hfinalAll hfinalSimple p (fun j => (hp j).1)
    L hjSub hX hWdisj (attracted t₀) hproper assign hassSurj hkept hfinalNo

end Maxball

theorem exists_parameterBall : MaxballSpec.exists_parameterBall_type :=
  Maxball.exists_ball

end YeChenII

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTests
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOrbitAvoid
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndTwo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.Finite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiTestChoicesSpec
open LimitSpec (FreeUltrafilter freeFilter)
open CoefficientSpec (planeSphereBeltramiPull)
open AngularSpec (NormalizedRegularLimit AngularSingularity)
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem active_finite {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S) :
    (activeCriticalSet f x).Finite := by
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  exact C.finite_toSet.subset fun c hc => (hC c).mpr hc.2

private theorem active_subset_julia {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S)
    (hx : x ∈ juliaSet f) (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val) :
    activeCriticalSet f x ⊆ juliaSet f := by
  have hdisj : Disjoint (forwardOrbit f x) (criticalSet univ f.val) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨j, rfl⟩ hc
    exact havoid j hc
  have h := (orbitAvoid hd f x hx hdisj).2.2.1
  exact fun _ hc => h hc.1

private theorem max_radius_tendsto {d : ℕ} {f : Rat d} {x : S} {H : Fin 2 → Set S}
    (hH : IsTwoLevelSystem f x H) {c : S} (hc : c ∈ juliaSet f)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => maxLevelRadius f H (b n) c) atTop (𝓝 0) := by
  obtain ⟨hpos, _, _, hshrink⟩ := maxLevelRadius_properties f x H hH
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n => hl.trans (hpos c (b n)), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hshrink ε hε
  exact (hb.eventually (eventually_ge_atTop N)).mono fun n hn => hN (b n) hn c hc

theorem firstEntryTestSizes : firstEntryTestSizes_type := by
  classical
  intro d hd f x H u b μ k phase σ aStar R kStar vStar hsetup hμ hx havoid hleb hv hchart
  have hH : IsTwoLevelSystem f x H := hsetup.1
  have haStar := hsetup.2.2.2.1
  have hJulia := active_subset_julia hd f x hx havoid
  have hsize : ∀ c ∈ firstEntryGood f x H u b, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∃ θ > aStar * t, NormalizedRegularLimit (freeFilter u) (k c) (phase c) c
        (fun n => maxLevelRadius f H (b n) c) μ θ := by
    intro c hc
    obtain ⟨hc, B, hB⟩ := hc
    have h8 : 8 ≤ B := by
      let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
      obtain ⟨_, L, I, hI⟩ := hB.exists
      exact hI.2.2.2.2.1
    have hs := max_radius_tendsto hH (hJulia hc) hsetup.2.1
    obtain ⟨θ, hθ, hlim⟩ := weakWitnessRegularLimit B h8
    have hregular := (hlim f μ hμ u x c _ kStar (k c) (phase c) vStar hleb hv
      (hchart c hc) (hs.mono_left u.property) hB).2
    refine ⟨min 1 (θ / (2 * aStar)), lt_min (by norm_num) (by positivity),
      min_le_left .., θ, ?_, hregular⟩
    calc
      aStar * min 1 (θ / (2 * aStar)) ≤ aStar * (θ / (2 * aStar)) :=
        mul_le_mul_of_nonneg_left (min_le_right ..) haStar.le
      _ = θ / 2 := by field_simp
      _ < θ := by linarith
  choose tc htc using hsize
  let t : S → ℝ := fun c => if hc : c ∈ firstEntryGood f x H u b then tc c hc else 1
  refine ⟨t, hchart, fun c hc => ?_, fun c hc => ?_⟩
  · dsimp only [t]
    rw [dite_eq_left hc]
    exact htc c hc
  · simp [t, hc.2]

private theorem test_size_pos {d : ℕ} {f : Rat d} {x : S} {H : Fin 2 → Set S}
    {u : FreeUltrafilter} {b : ℕ → ℕ} {μ : CoefficientSpec.SphereCoefficient univ}
    {k : S → SphereCoordinate} {phase : S → UnitPhase} {aStar : ℝ} {t : S → ℝ}
    (h : IsFirstEntryTestSizes f x H u b μ k phase aStar t)
    {c : S} (hc : c ∈ activeCriticalSet f x) : 0 < t c := by
  classical
  by_cases hg : c ∈ firstEntryGood f x H u b
  · exact (h.2.1 c hg).1
  · rw [h.2.2 c ⟨hc, hg⟩]
    exact zero_lt_one

theorem firstEntryRetainedTests : firstEntryRetainedTests_type := by
  classical
  intro d hd f x H u b μ k phase aStar t ha ht
  let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  let singular : S → Set ℂ := fun c =>
    {Z | AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A (k c) (phase c) c (maxLevelRadius f H (b n) c)) μ) Z}
  let excluded : Set ℝ :=
    ⋃ c ∈ activeCriticalSet f x, (fun Z : ℂ => ‖Z‖ / t c) '' singular c
  have hexc : excluded.Countable := (active_finite hd f x).countable.biUnion fun c _ =>
    (trAngular_countable (l := freeFilter u) (domains := fun _ => univ)
      (v := fun n => planeSphereBeltramiPull (A (k c) (phase c) c (maxLevelRadius f H (b n) c)) μ)).image _
  have hretain {lam : ℝ} (hl : lam ∈ Ioo (aStar / 2) (3 * aStar / 4))
      (h : lam ∉ excluded) : IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam := by
    refine ⟨hl.1, hl.2, fun c hc Z hZ hz => h ?_⟩
    refine mem_iUnion₂.2 ⟨c, hc, Z, hz, ?_⟩
    exact (div_eq_iff (test_size_pos ht hc).ne').2 hZ
  refine ⟨hexc.mono (fun lam hl => by
    by_contra hn
    exact hl.2 (hretain hl.1 hn)), ?_⟩
  by_contra! h
  have hsub : Ioo (aStar / 2) (3 * aStar / 4) ⊆ excluded := by
    intro lam hmem
    by_contra hn
    exact h lam (hretain hmem hn)
  have hzero := (hexc.mono hsub).measure_zero volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

private theorem ofReal_lt_critical_distance {c y : S} (hne : y ≠ c)
    {r : ℝ} (hr : r < sphericalDist y c) :
    ENNReal.ofReal r < criticalCoordinateDistance c y := by
  let : MetricSpace S := sphericalSpace
  have hdpos : 0 < sphericalDist y c := by
    rw [← sphericalSpace_dist]
    exact dist_pos.mpr hne
  have hhalf : sphericalDist y c ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  rw [criticalCoordinateDistance]
  split_ifs with h
  · exact ENNReal.ofReal_lt_top
  · exact (ENNReal.ofReal_lt_ofReal_iff
      (hdpos.trans (Real.lt_tan hdpos (lt_of_le_of_ne hhalf h)))).2
      (hr.trans (Real.lt_tan hdpos (lt_of_le_of_ne hhalf h)))

private theorem critical_distance_lt_of_sphericalDist_lt {c y : S} {r : ℝ}
    (h : sphericalDist y c < Real.arctan r) :
    criticalCoordinateDistance c y < ENNReal.ofReal r := by
  let : MetricSpace S := sphericalSpace
  have hnonneg : 0 ≤ sphericalDist y c := by
    rw [← sphericalSpace_dist]
    exact dist_nonneg
  have hhalf := Real.arctan_lt_pi_div_two r
  have htan := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hnonneg hhalf h
  rw [Real.tan_arctan] at htan
  rw [criticalCoordinateDistance, ite_eq_right (h.trans hhalf).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((Real.arctan_pos).1 (hnonneg.trans_lt h))).2 htan

theorem firstEntryVisitDepths : firstEntryVisitDepths_type := by
  classical
  intro d hd f x H u b σ aStar R a hsetup hx havoid hbad ha _
  have hH : IsTwoLevelSystem f x H := hsetup.1
  have hJulia := active_subset_julia hd f x hx havoid
  have hFin := active_finite hd f x
  have hPos := (maxLevelRadius_properties f x H hH).1
  let Q := badFirstVisit f x H u b a
  let visit (n j : ℕ) := ∃ q ∈ firstEntryBad f x H u b,
    criticalCoordinateDistance q (ratIterate f j x) ≤
      ENNReal.ofReal (a * maxLevelRadius f H (b n) q)
  have hQ (n : ℕ) : Q n = firstVisitTime (visit n) := rfl
  have hne {c : S} (hc : c ∈ activeCriticalSet f x) (j : ℕ) : ratIterate f j x ≠ c :=
    fun h => havoid j (by
      change ratIterate f j x ∈ criticalSet univ f.val
      rw [h]
      exact hc.2)
  have hfinite (n : ℕ) : Q n ≠ ⊤ := by
    intro htop
    have hnone := (firstVisitTime_eq_top (visit n)).1 ((hQ n).symm.trans htop)
    obtain ⟨q, hq⟩ := hbad
    have hcl : q ∈ closure ((fun j => ratIterate f j x) '' Ici 0) :=
      mem_iInter.mp hq.1.1 0
    let : MetricSpace S := sphericalSpace
    obtain ⟨y, ⟨j, _, hy⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl
      (Real.arctan (a * maxLevelRadius f H (b n) q))
      (Real.arctan_pos.2 (mul_pos ha (hPos q (b n))))
    rw [← hy, dist_comm, sphericalSpace_dist] at hdist
    exact hnone j ⟨q, hq, (critical_distance_lt_of_sphericalDist_lt hdist).le⟩
  have hsmall {c : S} (hc : c ∈ activeCriticalSet f x) (j : ℕ)
      {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
      ∀ᶠ n in atTop, ENNReal.ofReal (s n) < criticalCoordinateDistance c (ratIterate f j x) := by
    have hn := hne hc j
    have hdist : 0 < sphericalDist (ratIterate f j x) c := by
      let : MetricSpace S := sphericalSpace
      rw [← sphericalSpace_dist]
      exact dist_pos.mpr hn
    exact ((tendsto_order.mp hs).2 _ hdist).mono fun _ hr => ofReal_lt_critical_distance hn hr
  have hall (j : ℕ) : ∀ᶠ n in atTop, ∀ l ≤ j, ∀ c ∈ activeCriticalSet f x,
      ENNReal.ofReal (a * maxLevelRadius f H (b n) c) <
        criticalCoordinateDistance c (ratIterate f l x) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun l _ =>
      (eventually_all_finite hFin).2 fun c hc => hsmall hc l ?_
    simpa using (max_radius_tendsto hH (hJulia hc) hsetup.2.1).const_mul a
  refine ⟨hfinite, fun j => (hall j).mono fun n hn => ?_, ?_⟩
  · rcases WithTop.ne_top_iff_exists.mp (hfinite n) with ⟨q, hq⟩
    have hv := ((firstVisitTime_eq_coe (visit n) q).1 ((hQ n).symm.trans hq.symm)).1
    change (j : WithTop ℕ) < Q n
    rw [← hq]
    apply WithTop.coe_lt_coe.2
    by_contra! hqj
    obtain ⟨c, hc, hv⟩ := hv
    exact (not_le_of_gt (hn q hqj c hc.1)) hv
  have hD (n : ℕ) : ∃ D, IsFirstEntryDepth f x H u b a n D := by
    rcases WithTop.ne_top_iff_exists.mp (hfinite n) with ⟨q, hq⟩
    have hb' : Tendsto (fun D : ℕ => b n + D) atTop atTop :=
      tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono fun D hD =>
        hD.trans (Nat.le_add_left D (b n))
    have he : ∀ᶠ D in atTop, ∀ l ≤ q, ∀ c ∈ activeCriticalSet f x,
        ENNReal.ofReal (maxLevelRadius f H (b n + D) c) <
          criticalCoordinateDistance c (ratIterate f l x) :=
      (eventually_all_finite (finite_Iic q)).2 fun l _ =>
        (eventually_all_finite hFin).2 fun c hc =>
          hsmall hc l (max_radius_tendsto hH (hJulia hc) hb')
    obtain ⟨D, hD, hclose⟩ := ((eventually_ge_atTop 1).and he).exists
    refine ⟨D, hD, hfinite n, fun p hp j hj => hclose j ?_ p hp.1⟩
    change (j : WithTop ℕ) ≤ Q n at hj
    rw [← hq] at hj
    exact WithTop.coe_le_coe.1 hj
  choose D hD using hD
  exact ⟨D, hD⟩

theorem firstEntryUnitTests : firstEntryUnitTests_type := by
  classical
  intro d f x H u b σ aStar R n D lam t hsetup z hz
  let m := firstEntryCutoff f x H u b n D lam t z
  have hH : IsTwoLevelSystem f x H := hsetup.1
  have hR := hsetup.2.2.2.2.1
  have hbound := hsetup.2.2.2.2.2.1
  have hmax : maxLevelRadius f H (b n + m) z ≤ R :=
    max_le (hbound 0 _ _) (hbound 1 _ _)
  refine ⟨?_, firstEntry_avoidance f x H u b n D lam t z hz⟩
  change 0 < firstEntryUnit f x H u b n D lam t R z ∧
    firstEntryUnit f x H u b n D lam t R z ≤ R ∧
    ∀ i, twoLevelRadius f H i (b n + m) z ≤ firstEntryUnit f x H u b n D lam t R z
  unfold firstEntryUnit HiTestsSpec.firstEntryUnit
  split_ifs
  · refine ⟨(maxLevelRadius_properties f x H hH).1 z _, hmax, fun i => ?_⟩
    change twoLevelRadius f H i (b n + m) z ≤
      max (twoLevelRadius f H 0 (b n + m) z) (twoLevelRadius f H 1 (b n + m) z)
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  · exact ⟨hR, le_rfl, fun i => hbound i _ _⟩

theorem firstEntrySlack : firstEntrySlack_type := by
  intro d hd f x H u b μ k phase aStar a t haStar ht ha ha'
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ activeCriticalSet f x, δ < aStar * t c / 8 :=
    (eventually_all_finite (active_finite hd f x)).2 fun c hc =>
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (div_pos (mul_pos haStar (test_size_pos ht hc)) (by norm_num)))
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < a :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
  obtain ⟨δ, hδ, hδ1, hδ2, hδc⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and (h1.and (h2.and he))).exists
  exact ⟨δ, ha, ha', hδ, hδ1, hδ2, hδc⟩

end YeChenII

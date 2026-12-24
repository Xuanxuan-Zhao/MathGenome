import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolatedMin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

open Set Metric Filter Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open YeChenII.IsolationSpec YeChenII.IsolatedMinSpec

noncomputable section
namespace YeChenII

open private physicalChart_injective physicalChart_holomorphic
  physicalChart_velocity sphericalDist_triangle
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private componentwiseNonconstant_of_injOn degree_one_of_injOn inverse_holomorphic
  injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private normalized_chart sphericalDist_finite_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion

private theorem physical_hol {c : SphereCoordinate} {u : UnitPhase} {y : S} {s : ℝ}
    (hs : 0 < s) : PlaneSphereHolomorphicOn univ (A c u y s) :=
  ⟨isOpen_univ, fun z _ => physicalChart_holomorphic c u y s hs z⟩

private theorem physical_zero {c : SphereCoordinate} {u : UnitPhase} {y : S}
    (hy : y ∈ (sphereCoordinate c).source) (s : ℝ) : A c u y s 0 = y := by
  simpa [A, DiskSpec.A] using rotationAt_center c u y hy

private theorem physical_deriv {c : SphereCoordinate} {u : UnitPhase} {y : S} {s : ℝ}
    (hs : 0 < s) (z : ℂ) :
    planeSphericalDeriv (A c u y s) z = s / (1 + s ^ 2 * ‖z‖ ^ 2) := by
  let P := A c u y s
  let T := D12Complex.Chordal.stereographic ∘ P
  have hcalc := D12Complex.Marty.stereographic_differential P z
    (physicalChart_holomorphic c u y s hs z)
  have hcurve : HasDerivAt (fun t : ℝ => z + t • (1 : ℂ)) (1 : ℂ) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z using 1 <;> simp
  have hT : HasFDerivAt T (fderiv ℝ T z) (z + (0 : ℝ) • (1 : ℂ)) := by
    simpa only [zero_smul, add_zero] using hcalc.1.hasFDerivAt
  have h := hT.comp_hasDerivAt 0 hcurve
  obtain ⟨W, hW, hn⟩ := physicalChart_velocity c u y s hs z 1
  change HasDerivAt (fun t : ℝ => T (z + t • (1 : ℂ))) _ 0 at h
  have hv := hcalc.2 (1 : ℂ)
  rw [h.unique hW] at hv
  simp only [norm_one, mul_one] at hv hn
  change ‖W‖ = 2 * planeSphericalDeriv P z at hv
  linarith

private theorem iterate_hol {d : ℕ} (f : Rat d) (n : ℕ) :
    SphereHolomorphicOn univ (f.val^[n]) := by
  obtain ⟨g, hg⟩ := rat_iterate f n
  change g.val = f.val^[n] at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem prefix_hol {f : S → S} (hf : ∀ n, SphereHolomorphicOn univ (f^[n]))
    {P : ℂ → S} (hP : PlaneSphereHolomorphicOn univ P) (i : ℕ) :
    PlaneSphereHolomorphicOn univ (physicalPrefix f P i) :=
  Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    hP (hf i) (mapsTo_univ _ _)

private theorem coord_hol {P H : ℂ → S} (hP : PlaneSphereHolomorphicOn univ P)
    (hi : Injective P) (hH : PlaneSphereHolomorphicOn univ H) {U : Set ℂ}
    (hU : IsOpen U) (hm : MapsTo H U (P '' univ)) :
    HolomorphicOn U (LimitSpec.chartInverse univ P ∘ H) :=
  Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    (show PlaneSphereHolomorphicOn U H from ⟨hU, fun z _ => hH.2 z (mem_univ _)⟩)
    (inverse_holomorphic (M := .plane) (N := .sphere) hP hi.injOn) hm

private theorem coord_eq {P H : ℂ → S} {U : Set ℂ} (hm : MapsTo H U (P '' univ)) :
    EqOn (P ∘ (LimitSpec.chartInverse univ P ∘ H)) H U :=
  fun _ hz => Function.invFunOn_eq (hm hz)

private theorem physical_chain {c : SphereCoordinate} {u : UnitPhase} {y : S} {s : ℝ}
    (hs : 0 < s) {G : ℂ → ℂ} {H : ℂ → S} {U : Set ℂ} (hG : HolomorphicOn U G)
    (he : EqOn H (A c u y s ∘ G) U) {z : ℂ} (hz : z ∈ U) :
    planeSphericalDeriv H z = s * ‖deriv G z‖ / (1 + s ^ 2 * ‖G z‖ ^ 2) := by
  have hc := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    hG (physical_hol hs : PlaneSphereHolomorphicOn univ (A c u y s)) (mapsTo_univ _ _) hz
  change planeSphericalDeriv (A c u y s ∘ G) z =
    planeSphericalDeriv (A c u y s) (G z) * ‖deriv G z‖ at hc
  have he' : H =ᶠ[𝓝 z] A c u y s ∘ G := he.eventuallyEq_of_mem (hG.1.mem_nhds hz)
  change D12Complex.SphericalDerivative.sphericalDeriv H z = _
  rw [D12Complex.SphericalDerivative.sphericalDeriv_congr he']
  change planeSphericalDeriv (A c u y s ∘ G) z = _
  rw [hc, physical_deriv hs]
  ring

private theorem strict_prefix {d : ℕ} (f : Rat d) {P : ℂ → S} {h i : ℕ}
    (hi : i < h) (hP : PlaneSphereHolomorphicOn univ P) {U : Set ℂ}
    (hU : IsOpen U) (hh : InjOn (physicalPrefix f.val P h) U) :
    PlaneSphereUnivalentOn U (physicalPrefix f.val P i) ∧
    Disjoint (physicalPrefix f.val P i '' U) (DegreeDefsSpec.criticalSet univ f.val) := by
  let H := physicalPrefix f.val P i
  have hf (z : ℂ) : physicalPrefix f.val P h z = (f.val^[h-i]) (H z) := by
    change (f.val^[h]) (P z) = _
    nth_rw 1 [show h = h-i+i by omega]
    exact Function.iterate_add_apply _ _ _ _
  have hH : PlaneSphereHolomorphicOn U H :=
    ⟨hU, fun z _ => (prefix_hol (iterate_hol f) hP i).2 z (mem_univ _)⟩
  have hHi : InjOn H U := fun x hx z hz e => hh hx hz (by rw [hf, hf, e])
  refine ⟨⟨hH, hHi⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hcrit
  have hV : IsOpen (H '' U) := Germs.open_image (M := .plane) (N := .sphere)
    hH (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hU hHi) hU Subset.rfl
  have htail : InjOn (f.val^[h-i]) (H '' U) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    exact congrArg H (hh ha hb (by rw [hf, hf]; exact he))
  have hdeg := degree_one_of_injOn (M := .sphere) (N := .sphere)
    (show SphereHolomorphicOn (H '' U) (f.val^[h-i]) from
      ⟨hV, fun p _ => (iterate_hol f (h-i)).2 p (mem_univ _)⟩)
    htail (mem_image_of_mem H hx)
  change DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f (h-i)) (H x) = 1 at hdeg
  rw [show DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f (h-i)) (H x) =
    ∏ j ∈ Finset.range (h-i), DegreeDefsSpec.localDegree f.val (RatdefsSpec.ratIterate f j (H x))
      from rat_iterate_localDegree f (h-i) (H x)] at hdeg
  have hd := Finset.dvd_prod_of_mem
    (fun j => DegreeDefsSpec.localDegree f.val (RatdefsSpec.ratIterate f j (H x)))
    (Finset.mem_range.mpr (show 0 < h-i by omega))
  rw [hdeg] at hd
  change DegreeDefsSpec.localDegree f.val (H x) ∣ 1 at hd
  exact (Nat.ne_of_gt hcrit.2) (Nat.dvd_one.mp hd)

private theorem uniform_round_return {ι : Type} {l : Filter ι}
    {F : ι → S → S} {h : ι → ℕ} {c : ι → SphereCoordinate} {phase : ι → UnitPhase}
    {y : ι → S} {s : ι → ℝ} {R r : ℝ}
    (hf : ∀ a n, SphereHolomorphicOn univ ((F a)^[n]))
    (hpos : ∀ᶠ a in l, 0 < s a) (_hr : 0 < r) (hrR : r < R)
    (hl : ChartIdentityLimit l F h (fun a => A (c a) (phase a) (y a) (s a))
      (fun _ => univ) (disk 0 R)) :
    ∀ᶠ a in l, InjOn (physicalPrefix (F a) (A (c a) (phase a) (y a) (s a)) (h a))
      (disk 0 r) := by
  let P := fun a => A (c a) (phase a) (y a) (s a)
  let M := fun a => chartPrefix (F a) (P a) univ (h a)
  let u := (r + R) / 2
  have hru : r < u := by dsimp [u]; linarith
  have huR : u < R := by dsimp [u]; linarith
  have hdomain := hl.1 (closedBall 0 u) (isCompact_closedBall _ _)
    (closedBall_subset_ball huR)
  have hhol : ∀ᶠ a in l, HolomorphicOn (disk 0 u) (M a) := by
    filter_upwards [hpos, hdomain] with a ha hs
    exact coord_hol (physical_hol ha) (physicalChart_injective _ _ _ _ ha)
      (prefix_hol (hf a) (physical_hol ha) (h a)) isOpen_ball
      (fun z hz => (hs (ball_subset_closedBall hz)).2)
  have hlim : _root_.TendstoLocallyUniformlyOn M id l (disk 0 u) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
      (fun K hKU hK => Metric.tendstoUniformlyOn_iff.mpr
        (fun ε hε => (hl.2 K hK (hKU.trans (ball_subset_ball huR.le)) ε hε).mono
          (fun _ h z hz => by simpa only [dist_comm, M, P, chartPrefix] using h z hz)))
  have hd := hlim.deriv (hhol.mono fun _ hM z hz => (hM.2 z hz).differentiableWithinAt) isOpen_ball
  have hdK := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hd
    (closedBall 0 r) (closedBall_subset_ball hru) (isCompact_closedBall _ _)
  have hnear := Metric.tendstoUniformlyOn_iff.mp hdK (1/2) (by norm_num)
  filter_upwards [hhol, hnear, hdomain] with a hM hclose hdom
  have hMi : InjOn (M a) (disk 0 r) := injOn_of_derivative_close (convex_ball _ _)
    one_ne_zero (fun z hz => hM.2 z (ball_subset_ball hru.le hz)) (fun z hz => by
      apply le_of_lt
      simpa [Function.comp_apply, deriv_id'', dist_eq_norm, norm_sub_rev] using
        hclose z (ball_subset_closedBall hz))
  intro z hz w hw e
  apply hMi hz hw
  exact congrArg (LimitSpec.chartInverse univ (P a)) e


/-- The separated omitted pair makes the spherical growth estimate uniform even
when the central derivative tends to zero. -/
private theorem spherical_growth {R r σ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hσ : 0 < σ) :
    ∃ K > (0 : ℝ), ∀ H ∈ GeomDistortionSpec.family (disk 0 R) σ,
      ∀ z ∈ closedBall (0 : ℂ) r,
        sphericalDist (H 0) (H z) ≤ K * planeSphericalDeriv H 0 := by
  have hR : 0 < R := hr.trans hrR
  obtain ⟨L, hL, hb⟩ := koebeTwoPoint (r/R) (by positivity) ((div_lt_one hR).2 hrR)
  let K := Real.pi / 2 * L * (1 + (Real.pi / σ)^2) * r
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro H hH z hz
  obtain ⟨T, G, _, hT, hG, he, hd, h0, _⟩ := normalized_chart hR hσ hH
  have h_z := closedBall_subset_ball hrR hz
  have h_0 : (0 : ℂ) ∈ disk 0 R := mem_ball_self hR
  have hz' : z ∈ closedBall (0 : ℂ) (r/R*R) := by rwa [div_mul_cancel₀ _ hR.ne']
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (r/R*R) := mem_closedBall_self (by positivity)
  have hu := (hb G 0 R hR hG z hz' 0 hz0).2.2.2
  have hd0 := hd 0 h_0
  have hd0' : ‖deriv G 0‖ = planeSphericalDeriv H 0 * (1 + ‖G 0‖ ^ 2) :=
    (eq_div_iff (by positivity)).mp hd0 |>.symm
  have hle : ‖G 0‖^2 ≤ (Real.pi / σ)^2 := by
    gcongr
  have hrz : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  calc
    sphericalDist (H 0) (H z) = sphericalDist (sphereFinite (G 0)) (sphereFinite (G z)) := by
      rw [← hT (H 0) (H z)]
      exact congrArg₂ sphericalDist (he h_0) (he h_z)
    _ ≤ Real.pi / 2 * ‖G z - G 0‖ := by
      rw [norm_sub_rev]
      exact sphericalDist_finite_le _ _
    _ ≤ K * planeSphericalDeriv H 0 := by
      dsimp [K]
      rw [hd0', sub_zero] at hu
      calc
        _ ≤ Real.pi / 2 * (L * (planeSphericalDeriv H 0 * (1 + ‖G 0‖ ^ 2)) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ _ := by
          rw [show Real.pi / 2 * L * (1 + (Real.pi / σ)^2) * r * planeSphericalDeriv H 0 =
            Real.pi / 2 * (L * (planeSphericalDeriv H 0 * (1 + (Real.pi / σ)^2)) * r) by ring]
          have := D12Complex.SphericalDerivative.sphericalDeriv_nonneg H 0
          change 0 ≤ planeSphericalDeriv H 0 at this
          gcongr

private theorem physical_disk_arctan {c : SphereCoordinate} {u : UnitPhase} {y : S}
    {s r : ℝ} (hy : y ∈ (sphereCoordinate c).source) (hs : 0 < s) (hr : 0 ≤ r) :
    A c u y s '' disk 0 r = sphericalDisk y (Real.arctan (s * r)) := by
  have h := physicalChart_disk c u y hy s hs (Real.arctan (s * r)) (Real.arctan_nonneg.mpr (by positivity))
    (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan, mul_div_cancel_left₀ _ hs.ne'] at h

private theorem arctan_lower {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) : x / 2 ≤ Real.arctan x := by
  have hsq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx₁)]
  have hbound : Real.sqrt (1 + x ^ 2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hden : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  calc
    x / 2 ≤ x / Real.sqrt (1 + x ^ 2) := div_le_div_of_nonneg_left hx hden hbound
    _ = Real.sin (Real.arctan x) := (Real.sin_arctan x).symm
    _ ≤ Real.arctan x := Real.sin_le (Real.arctan_nonneg.mpr hx)

private theorem diam_mono {U V : Set S} (h : U ⊆ V) : sphericalDiam U ≤ sphericalDiam V := by
  change sSup {d | ∃ p ∈ U, ∃ q ∈ U, d = sphericalDist p q} ≤
    sSup {d | ∃ p ∈ V, ∃ q ∈ V, d = sphericalDist p q}
  by_cases he : U.Nonempty
  · apply csSup_le
    · obtain ⟨p, hp⟩ := he
      exact ⟨sphericalDist p p, p, hp, p, hp, rfl⟩
    · rintro d ⟨p, hp, q, hq, rfl⟩
      apply le_csSup
      · refine ⟨Real.pi / 2, ?_⟩
        rintro d ⟨x, _, z, _, rfl⟩
        exact Real.arcsin_le_pi_div_two _
      · exact ⟨p, h hp, q, h hq, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    simp only [notMem_empty, false_and, exists_const, ofPred_false, Real.sSup_empty]
    apply Real.sSup_nonneg
    rintro d ⟨p, _, q, _, rfl⟩
    exact Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg p q)

private theorem prefix_restrict {ι : Type} {l : Filter ι} {F : ι → S → S}
    {h : ι → ℕ} {P Q : ι → ℂ → S} {U V : Set ℂ}
    (he : ∀ᶠ a in l, ∀ i < h a, ∃ j < h a,
      physicalPrefix (F a) (Q a) i '' U ⊆ physicalPrefix (F a) (P a) j '' V)
    (hs : PrefixDiametersShrink l F h P V) : PrefixDiametersShrink l F h Q U := by
  intro ε hε
  filter_upwards [he, hs ε hε] with a hsub hbound i hi
  obtain ⟨j, hj, hij⟩ := hsub i hi
  exact (diam_mono hij).trans_lt (hbound j hj)

private theorem rotate_time_inj {h t : ℕ} (_ht : t < h) :
    InjOn (fun i : ℕ => if t+i < h then t+i else t+i-h) (Iio h) := by
  intro i hi j hj he
  change i < h at hi
  change j < h at hj
  dsimp at he
  split at he <;> split at he <;> omega

private theorem bounded_coordinates {c : SphereCoordinate} {u : UnitPhase} {y : S}
    {s L : ℝ} (hy : y ∈ (sphereCoordinate c).source) (hs : 0 < s)
    (hL : 0 < L) (hsmall : s * (2 * L) ≤ 1)
    {H : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hH : PlaneSphereHolomorphicOn univ H)
    (hi : InjOn H U) (hb : ∀ z ∈ U, sphericalDist y (H z) < s * L) :
    let P := A c u y s
    let G := LimitSpec.chartInverse univ P ∘ H
    UnivalentOn U G ∧ MapsTo G U (disk 0 (2 * L)) ∧ EqOn (P ∘ G) H U := by
  dsimp only
  have hmaps : MapsTo H U (A c u y s '' disk 0 (2 * L)) := by
    rw [physical_disk_arctan hy hs (by positivity)]
    intro z hz
    exact (hb z hz).trans_le
      (by
        convert arctan_lower (by positivity : 0 ≤ s * (2 * L)) hsmall using 1
        ring)
  have hm : MapsTo H U (A c u y s '' univ) :=
    hmaps.mono_right (image_mono (subset_univ _))
  have he := coord_eq hm
  refine ⟨⟨coord_hol (physical_hol hs) (physicalChart_injective _ _ _ _ hs) hH hU hm,
    ?_⟩, ?_, he⟩
  · intro z hz w hw hzw
    exact hi hz hw ((he hz).symm.trans ((congrArg (A c u y s) hzw).trans (he hw)))
  · intro z hz
    obtain ⟨w, hw, ew⟩ := hmaps hz
    change LimitSpec.chartInverse univ (A c u y s) (H z) ∈ _
    rw [← ew]
    change invFunOn (A c u y s) univ (A c u y s w) ∈ _
    rw [(physicalChart_injective c u y s hs).injOn.leftInvOn_invFunOn (mem_univ w)]
    exact hw

private theorem finite_prefix_minimum {h : ℕ} (hh : 0 < h) (β : ℕ → ℝ) :
    ∃ t < h, ∀ i < h, β t ≤ β i := by
  classical
  have hn : (Finset.range h).Nonempty := ⟨0, Finset.mem_range.mpr hh⟩
  obtain ⟨t, ht, hb⟩ := Finset.exists_min_image (Finset.range h) β hn
  exact ⟨t, Finset.mem_range.mp ht, fun i hi => hb i (Finset.mem_range.mpr hi)⟩

private theorem iterate_prefix_deriv {f : S → S}
    (hf : ∀ i, SphereHolomorphicOn univ (f^[i])) {P Q : ℂ → S}
    (hP : PlaneSphereHolomorphicOn univ P) (hQ : PlaneSphereHolomorphicOn univ Q)
    {h t : ℕ} {B M : ℂ → ℂ} {U : Set ℂ} (hB : HolomorphicOn U B)
    (hM : HolomorphicOn U M) (h0 : (0 : ℂ) ∈ U) (hB0 : B 0 = 0)
    (hB' : ‖deriv B 0‖ = 1)
    (he : EqOn (Q ∘ B) (physicalPrefix f P t) U)
    (hm : EqOn (physicalPrefix f P h) (P ∘ M) U) (i : ℕ) :
    planeSphericalDeriv (physicalPrefix f Q i) 0 =
      if t+i < h then planeSphericalDeriv (physicalPrefix f P (t+i)) 0
      else planeSphericalDeriv (physicalPrefix f P (t+i-h)) (M 0) * ‖deriv M 0‖ := by
  have hc := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    hB (prefix_hol hf hQ i) (mapsTo_univ _ _) h0
  change planeSphericalDeriv (physicalPrefix f Q i ∘ B) 0 =
    planeSphericalDeriv (physicalPrefix f Q i) (B 0) * ‖deriv B 0‖ at hc
  rw [hB0, hB', mul_one] at hc
  rw [← hc]
  have heq : EqOn (physicalPrefix f Q i ∘ B) (physicalPrefix f P (t+i)) U := by
    intro z hz
    have hQz := he hz
    change Q (B z) = (f^[t]) (P z) at hQz
    change (f^[i]) (Q (B z)) = (f^[t+i]) (P z)
    rw [hQz, Nat.add_comm t i, Function.iterate_add_apply]
  change D12Complex.SphericalDerivative.sphericalDeriv _ _ = _
  rw [D12Complex.SphericalDerivative.sphericalDeriv_congr
    (heq.eventuallyEq_of_mem (hB.1.mem_nhds h0))]
  by_cases hti : t+i < h
  · simp [hti, planeSphericalDeriv, DiskSpec.planeSphericalDeriv]
  · simp only [ite_eq_right hti]
    have hh : EqOn (physicalPrefix f P (t+i)) (physicalPrefix f P (t+i-h) ∘ M) U := by
      intro z hz
      have hMz := hm hz
      change (f^[h]) (P z) = P (M z) at hMz
      change (f^[t+i]) (P z) = (f^[t+i-h]) (P (M z))
      conv_lhs => rw [show t+i = (t+i-h)+h by omega, Function.iterate_add_apply, hMz]
    rw [D12Complex.SphericalDerivative.sphericalDeriv_congr
      (hh.eventuallyEq_of_mem (hB.1.mem_nhds h0))]
    exact Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
      hM (prefix_hol hf hP _) (mapsTo_univ _ _) h0

private theorem transfer_round_local {f : S → S} {h t : ℕ} {P Q : ℂ → S}
    {B M : ℂ → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hQ : Injective Q) (hB : UnivalentOn (disk 0 (2*a)) B)
    (hB0 : B 0 = 0) (hB' : ‖deriv B 0‖ = 1) (hb' : b ≤ a/4)
    (hM : MapsTo M (disk 0 a) (disk 0 (2*a)))
    (he : EqOn (Q ∘ B) (physicalPrefix f P t) (disk 0 (2*a)))
    (hm : EqOn (physicalPrefix f P h) (P ∘ M) (disk 0 a)) :
    MapsTo (physicalPrefix f Q h) (disk 0 b) (Q '' univ) ∧
    ∀ z ∈ disk 0 b, ∃ w ∈ disk 0 a,
      B w = z ∧ chartPrefix f Q univ h z = B (M w) ∧
      Q z = physicalPrefix f P t w := by
  have hau : disk (0 : ℂ) a ⊆ disk 0 (2*a) := ball_subset_ball (by linarith)
  have hBu : UnivalentOn (disk 0 a) B :=
    ⟨⟨isOpen_ball, fun z hz => hB.1.2 z (hau hz)⟩, hB.2.mono hau⟩
  have hcov := quarter B 0 a ha hBu
  rw [hB0, hB', mul_one] at hcov
  have hrelation (z : ℂ) (hz : z ∈ disk 0 b) :
      ∃ w ∈ disk 0 a, B w = z ∧ physicalPrefix f Q h z = Q (B (M w)) ∧
        Q z = physicalPrefix f P t w := by
    obtain ⟨w, hw, rfl⟩ := hcov (ball_subset_ball hb' hz)
    refine ⟨w, hw, rfl, ?_, he (hau hw)⟩
    have hew := he (hau hw)
    have hem := he (hM hw)
    have hmw := hm hw
    change Q (B w) = (f^[t]) (P w) at hew
    change Q (B (M w)) = (f^[t]) (P (M w)) at hem
    change (f^[h]) (P w) = P (M w) at hmw
    change (f^[h]) (Q (B w)) = Q (B (M w))
    rw [hew, hem, ← hmw, ← iterate_add_apply, add_comm, iterate_add_apply]
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, _, eq, _⟩ := hrelation z hz
    exact ⟨B (M w), mem_univ _, eq.symm⟩
  · intro z hz
    obtain ⟨w, hw, hwz, eq, eq'⟩ := hrelation z hz
    refine ⟨w, hw, hwz, ?_, eq'⟩
    change LimitSpec.chartInverse univ Q (physicalPrefix f Q h z) = _
    rw [eq]
    exact hQ.injOn.leftInvOn_invFunOn (mem_univ _)


private theorem choose_minimizing_chart {ι : Type} (l : Filter ι) (f : ι → S → S)
    (h : ι → ℕ) (P : ι → ℂ → S) {s : ι → ℝ} {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (hh : ∀ᶠ a in l, 0 < h a)
    (hzero : ∀ᶠ a in l, planeSphericalDeriv (P a) 0 = s a)
    (hfamily : ∀ᶠ a in l, ∀ i < h a,
      physicalPrefix (f a) (P a) i ∈ GeomDistortionSpec.family (disk 0 R) σ) :
    ∃ (t : ι → ℕ) (c' : ι → SphereCoordinate) (u' : ι → UnitPhase)
        (y' : ι → S) (s' : ι → ℝ),
      MinimizingStart l f h P t y' s' ∧
      (∀ᶠ a in l, y' a ∈ (sphereCoordinate (c' a)).source ∧ 0 < s' a ∧ s' a ≤ s a) := by
  classical
  let β := fun a i => planeSphericalDeriv (physicalPrefix (f a) (P a) i) 0
  have hchoose (a : ι) : ∃ t : ℕ, 0 < h a → t < h a ∧ ∀ i < h a, β a t ≤ β a i := by
    by_cases ha : 0 < h a
    · obtain ⟨t, ht, hb⟩ := finite_prefix_minimum ha (β a)
      exact ⟨t, fun _ => ⟨ht, hb⟩⟩
    · exact ⟨0, fun h => False.elim (ha h)⟩
  choose t ht using hchoose
  let y' := fun a => physicalPrefix (f a) (P a) (t a) 0
  let s' := fun a => β a (t a)
  choose c' hc' using fun a => localPhysicalRotations.1 (y' a)
  let u' : ι → UnitPhase := fun _ => ⟨1, norm_one⟩
  refine ⟨t, c', u', y', s', hh.mono (fun a hha =>
    ⟨(ht a hha).1, rfl, rfl, (ht a hha).2⟩), ?_⟩
  obtain ⟨⟨B, M, hB, hM, hd⟩, _⟩ := sphericalDistortionDerivatives
    0 0 R 0 σ hR le_rfl hσ (closedBall_subset_ball hR)
  filter_upwards [hh, hzero, hfamily] with a hha hza hfa
  refine ⟨hc' a, (hd _ (hfa _ (ht a hha).1) 0 (mem_closedBall_self le_rfl)).1, ?_⟩
  have he : physicalPrefix (f a) (P a) 0 = P a := rfl
  exact ((ht a hha).2 0 hha).trans_eq (by dsimp [β]; rwa [he])

private theorem local_transition {ι : Type} {l : Filter ι} {f : ι → S → S}
    {h t : ι → ℕ} {P : ι → ℂ → S} {c' : ι → SphereCoordinate}
    {u' : ι → UnitPhase} {y' : ι → S} {s' : ι → ℝ} {R r σ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hσ : 0 < σ)
    (hf : ∀ᶠ a in l, ∀ i, PlaneSphereHolomorphicOn univ (physicalPrefix (f a) (P a) i))
    (ht : MinimizingStart l f h P t y' s')
    (hq : ∀ᶠ a in l, y' a ∈ (sphereCoordinate (c' a)).source ∧ 0 < s' a)
    (hs' : Tendsto s' l (𝓝 0))
    (hfamily : ∀ᶠ a in l, ∀ i < h a,
      physicalPrefix (f a) (P a) i ∈ GeomDistortionSpec.family (disk 0 R) σ) :
    let Q := fun a => A (c' a) (u' a) (y' a) (s' a)
    let B := fun a => LimitSpec.chartInverse univ (Q a) ∘ physicalPrefix (f a) (P a) (t a)
    ∀ᶠ a in l, UnivalentOn (disk 0 r) (B a) ∧ B a 0 = 0 ∧ ‖deriv (B a) 0‖ = 1 ∧
      EqOn (Q a ∘ B a) (physicalPrefix (f a) (P a) (t a)) (disk 0 r) := by
  dsimp only
  obtain ⟨K, hK, hg⟩ := spherical_growth hr hrR hσ
  have hL : 0 < K+1 := by positivity
  have hs : ∀ᶠ a in l, s' a < 1 / (2 * (K+1)) :=
    (tendsto_order.mp hs').2 _ (by positivity)
  filter_upwards [ht, hq, hs, hfamily, hf] with a ha hqa hsa hfa hfaH
  obtain ⟨hat, hay, has, _⟩ := ha
  let H := physicalPrefix (f a) (P a) (t a)
  let Q := A (c' a) (u' a) (y' a) (s' a)
  let B := LimitSpec.chartInverse univ Q ∘ H
  change y' a = H 0 at hay
  change s' a = planeSphericalDeriv H 0 at has
  have hsmall : s' a * (2 * (K+1)) ≤ 1 :=
    ((lt_div_iff₀ (by positivity : 0 < 2 * (K+1))).mp hsa).le
  obtain ⟨hB, _, he⟩ := bounded_coordinates hqa.1 hqa.2 hL hsmall
    isOpen_ball (hfaH (t a)) ((hfa _ hat).1.2.mono (ball_subset_ball hrR.le))
    (fun z hz => by
      have hh := hg H (hfa _ hat) z (ball_subset_closedBall hz)
      rw [← hay, ← has] at hh
      exact hh.trans_lt (by linarith only [hqa.2]))
  change UnivalentOn (disk 0 r) B ∧ B 0 = 0 ∧ ‖deriv B 0‖ = 1 ∧
    EqOn (Q ∘ B) H (disk 0 r)
  have h0 : (0 : ℂ) ∈ disk 0 r := mem_ball_self hr
  have hB0 : B 0 = 0 := (physicalChart_injective _ _ _ _ hqa.2)
    ((he h0).trans (hay.symm.trans (physical_zero hqa.1 _).symm))
  have hd := physical_chain hqa.2 hB.1 he.symm h0
  change planeSphericalDeriv H 0 = s' a * ‖deriv B 0‖ / (1 + s' a ^ 2 * ‖B 0‖ ^ 2) at hd
  rw [hB0] at hd
  simp at hd
  rw [← has] at hd
  have hd' : ‖deriv B 0‖ = 1 := by nlinarith only [hd, hqa.2]
  exact ⟨hB, hB0, hd', he⟩


private theorem coordinate_return_tests {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h : ι → ℕ} {P : ι → ℂ → S} {R r : ℝ}
    (hf : ∀ᶠ a in l, ∀ i, PlaneSphereHolomorphicOn univ (physicalPrefix (f a) (P a) i))
    (hP : ∀ᶠ a in l, PlaneSphereUnivalentOn univ (P a))
    (hr : 0 < r) (hrR : r < R)
    (hl : ChartIdentityLimit l f h P (fun _ => univ) (disk 0 R)) :
    let M := fun a => chartPrefix (f a) (P a) univ (h a)
    (∀ᶠ a in l, HolomorphicOn (disk 0 r) (M a) ∧
      EqOn (physicalPrefix (f a) (P a) (h a)) (P a ∘ M a) (disk 0 r)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ a in l, ‖deriv (M a) 0 - 1‖ < ε) := by
  dsimp only
  let M := fun a => chartPrefix (f a) (P a) univ (h a)
  have hdom := hl.1 (closedBall 0 r) (isCompact_closedBall _ _)
    (closedBall_subset_ball hrR)
  have hhol : ∀ᶠ a in l, HolomorphicOn (disk 0 r) (M a) ∧
      EqOn (physicalPrefix (f a) (P a) (h a)) (P a ∘ M a) (disk 0 r) := by
    filter_upwards [hP, hdom, hf] with a hp hd hfaH
    have hm : MapsTo (physicalPrefix (f a) (P a) (h a)) (disk 0 r) (P a '' univ) :=
      fun z hz => (hd (ball_subset_closedBall hz)).2
    exact ⟨coord_hol hp.1 (fun _ _ e => hp.2 (mem_univ _) (mem_univ _) e)
      (hfaH _) isOpen_ball hm, (coord_eq hm).symm⟩
  refine ⟨hhol, ?_⟩
  have hlim : _root_.TendstoLocallyUniformlyOn M id l (disk 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
      (fun K hKU hK => Metric.tendstoUniformlyOn_iff.mpr
        (fun ε hε => (hl.2 K hK (hKU.trans (ball_subset_ball hrR.le)) ε hε).mono
          (fun _ h z hz => by simpa only [dist_comm, M, chartPrefix] using h z hz)))
  have hd := hlim.deriv
    (hhol.mono fun _ hM z hz => (hM.1.2 z hz).differentiableWithinAt) isOpen_ball
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hd
    ({0} : Set ℂ) (singleton_subset_iff.mpr (mem_ball_self hr)) isCompact_singleton
  intro ε hε
  exact (Metric.tendstoUniformlyOn_iff.mp ht ε hε).mono
    (fun a ha => by
      simpa [M, chartPrefix, Function.comp_apply, deriv_id'', dist_eq_norm, norm_sub_rev]
        using ha 0 (mem_singleton 0))

private theorem normalized_chart_transport {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h t : ι → ℕ} {P Q : ι → ℂ → S} {B : ι → ℂ → ℂ}
    {R a δ : ℝ} (ha : 0 < a) (haδ : a < δ) (haR : a < R)
    (hh : ∀ᶠ i in l, t i < h i ∧ Injective (Q i) ∧
      IsolatedUpTo (f i) (h i) (P i '' disk 0 δ))
    (hB : ∀ᶠ i in l, UnivalentOn (disk 0 (2*a)) (B i) ∧ B i 0 = 0 ∧
      ‖deriv (B i) 0‖ = 1 ∧
      EqOn (Q i ∘ B i) (physicalPrefix (f i) (P i) (t i)) (disk 0 (2*a)))
    (hm : ∀ᶠ i in l, EqOn (physicalPrefix (f i) (P i) (h i))
       (P i ∘ chartPrefix (f i) (P i) univ (h i)) (disk 0 a))
    (hl : ChartIdentityLimit l f h P (fun _ => univ) (disk 0 R)) :
    let b := a/8
    (∀ᶠ i in l, ChartReturnOn (f i) (h i) (Q i) (chartPrefix (f i) (Q i) univ (h i))
        univ (disk 0 b) ∧ IsolatedUpTo (f i) (h i) (Q i '' disk 0 (b/2))) ∧
    ChartIdentityLimit l f h Q (fun _ => univ) (disk 0 b) ∧
    (∀ᶠ i in l, ∀ j < h i, ∃ k < h i,
      physicalPrefix (f i) (Q i) j '' disk 0 (b/2) ⊆
        physicalPrefix (f i) (P i) k '' disk 0 δ) := by
  dsimp only
  let b := a/8
  have hb : 0 < b := by dsimp [b]; positivity
  let M := fun i => chartPrefix (f i) (P i) univ (h i)
  have hMclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ w ∈ disk 0 a, ‖M i w - w‖ < ε := by
    have h := hl.2 (closedBall 0 a) (isCompact_closedBall _ _)
      (closedBall_subset_ball haR) ε hε
    exact h.mono (fun i h w hw => by
      simpa only [dist_eq_norm, id_eq, M, chartPrefix] using h w (ball_subset_closedBall hw))
  let G := fun i => chartPrefix (f i) (Q i) univ (h i)
  have htest : ∀ᶠ i in l,
      MapsTo (physicalPrefix (f i) (Q i) (h i)) (disk 0 b) (Q i '' univ) ∧
        ∀ z ∈ disk 0 b, ∃ w ∈ disk 0 a,
          B i w = z ∧ G i z = B i (M i w) ∧
          Q i z = physicalPrefix (f i) (P i) (t i) w := by
    filter_upwards [hh, hB, hm, hMclose (a/2) (by positivity)] with i hi hbi hmi hclose
    refine transfer_round_local ha hb hi.2.1 hbi.1 hbi.2.1 hbi.2.2.1
      (by dsimp [b]; linarith) ?_ hbi.2.2.2 hmi
    intro w hw
    rw [show disk (0 : ℂ) (2*a) = ball 0 (2*a) from rfl, mem_ball, dist_zero_right]
    have hw' : ‖w‖ < a := by simpa [disk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw
    linarith only [ha, norm_le_norm_sub_add (M i w) w, hw', hclose w hw]
  have hsub : ∀ᶠ i in l, ∀ j < h i,
      physicalPrefix (f i) (Q i) j '' disk 0 (b/2) ⊆
      physicalPrefix (f i) (P i) (if t i+j < h i then t i+j else t i+j-h i) '' disk 0 δ := by
    filter_upwards [htest, hm, hMclose (δ-a) (by linarith)] with i hi hmi hclose j hj
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, _, _, hwQ⟩ := hi.2 z (ball_subset_ball (by linarith) hz)
    have he : physicalPrefix (f i) (Q i) j z = physicalPrefix (f i) (P i) (t i+j) w := by
      change ((f i)^[j]) (Q i z) = ((f i)^[t i+j]) (P i w)
      rw [hwQ, add_comm (t i) j, iterate_add_apply]
      rfl
    by_cases hti : t i+j < h i
    · simp only [ite_eq_left hti]
      exact ⟨w, ball_subset_ball haδ.le hw, he.symm⟩
    · simp only [ite_eq_right hti]
      have hw' : ‖w‖ < a := by simpa [disk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw
      have hMw : M i w ∈ disk 0 δ := by
        rw [show disk (0 : ℂ) δ = ball 0 δ from rfl, mem_ball, dist_zero_right]
        linarith only [norm_le_norm_sub_add (M i w) w, hw', hclose w hw]
      refine ⟨M i w, hMw, ?_⟩
      rw [he]
      change ((f i)^[t i+j-h i]) (P i (M i w)) = ((f i)^[t i+j]) (P i w)
      conv_rhs => rw [show t i+j = (t i+j-h i)+h i by omega, iterate_add_apply]
      exact congrArg ((f i)^[t i+j-h i]) (hmi hw).symm
  have hsubset : ∀ᶠ i in l, ∀ j < h i, ∃ k < h i,
      physicalPrefix (f i) (Q i) j '' disk 0 (b/2) ⊆
        physicalPrefix (f i) (P i) k '' disk 0 δ := by
    filter_upwards [hh, hsub] with i ht hi j hj
    exact ⟨_, (show (if t i+j < h i then t i+j else t i+j-h i) < h i from by
      have := ht.1
      split <;> omega), hi j hj⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hh, htest, hsub] with i hi htesti hsubi
    refine ⟨⟨subset_univ _, mapsTo_univ _ _, (coord_eq htesti.1).symm⟩,
      ⟨hi.2.2.1, ?_⟩⟩
    intro j k hjk hk
    let rot := fun j => if t i+j < h i then t i+j else t i+j-h i
    have hj : j < h i := hjk.trans hk
    have hrot (j : ℕ) (hj : j < h i) : rot j < h i := by dsimp [rot]; split <;> omega
    have hne : rot j ≠ rot k := fun e => hjk.ne (rotate_time_inj hi.1 hj hk e)
    have hdis : Disjoint (physicalPrefix (f i) (P i) (rot j) '' disk 0 δ)
        (physicalPrefix (f i) (P i) (rot k) '' disk 0 δ) := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · simpa only [physicalPrefix, IsolationSpec.physicalPrefix, image_comp] using
          hi.2.2.2 _ _ hl (hrot _ hk)
      · simpa only [physicalPrefix, IsolationSpec.physicalPrefix, image_comp] using
          (hi.2.2.2 _ _ hl (hrot _ hj)).symm
    simpa only [physicalPrefix, IsolationSpec.physicalPrefix, image_comp] using
      hdis.mono (hsubi j hj) (hsubi k hk)
  · intro K hK hKb
    exact htest.mono fun i hi z hz => ⟨mem_univ _, hi.1 (hKb hz)⟩
  · intro K hK hKb ε hε
    obtain ⟨C, hC, hd⟩ := koebeTwoPoint (3/4) (by norm_num) (by norm_num)
    have hCpos : 0 < C := by linarith
    filter_upwards [htest, hB, hMclose (min (a/2) (ε/(C*C))) (lt_min (by positivity) (by positivity))]
      with i hi hbi hclose z hz
    obtain ⟨w, hw, he, hg, _⟩ := hi.2 z (hKb hz)
    have hw' : ‖w‖ < a := by simpa [disk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw
    have hmw : M i w ∈ closedBall 0 ((3/4) * (2*a)) := by
      rw [mem_closedBall, dist_zero_right]
      linarith only [norm_le_norm_sub_add (M i w) w, hw', (lt_min_iff.mp (hclose w hw)).1]
    have hwc : w ∈ closedBall 0 ((3/4) * (2*a)) := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    have hbound := (hd (B i) 0 (2*a) (by positivity) hbi.1 (M i w) hmw w hwc).2.2.2
    have hder := (hd (B i) 0 (2*a) (by positivity) hbi.1 w hwc 0
      (mem_closedBall_self (by positivity))).2.1
    rw [hbi.2.2.1, mul_one] at hder
    change dist (G i z) z < ε
    rw [hg, ← he, dist_eq_norm]
    calc
      _ ≤ C * ‖deriv (B i) w‖ * ‖M i w - w‖ := hbound
      _ ≤ (C*C) * ‖M i w - w‖ := by gcongr
      _ < ε := by
        rw [mul_comm (C*C)]
        exact (lt_div_iff₀ (by positivity : 0 < C*C)).mp (lt_min_iff.mp (hclose w hw)).2
  · exact hsubset


private theorem uniform_rotated_derivative {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h t : ι → ℕ} {P Q : ι → ℂ → S}
    {y' : ι → S} {s' : ι → ℝ} {B : ι → ℂ → ℂ} {U : Set ℂ} {R σ : ℝ}
    (hf : ∀ a n, SphereHolomorphicOn univ ((f a)^[n]))
    (hp : ∀ᶠ a in l, PlaneSphereHolomorphicOn univ (P a) ∧ PlaneSphereHolomorphicOn univ (Q a))
    (h0 : (0 : ℂ) ∈ U) (hR : 0 < R) (hσ : 0 < σ)
    (ht : MinimizingStart l f h P t y' s')
    (hB : ∀ᶠ a in l, HolomorphicOn U (B a) ∧ B a 0 = 0 ∧ ‖deriv (B a) 0‖ = 1 ∧
      EqOn (Q a ∘ B a) (physicalPrefix (f a) (P a) (t a)) U)
    (hm : ∀ᶠ a in l, HolomorphicOn U (chartPrefix (f a) (P a) univ (h a)) ∧
      EqOn (physicalPrefix (f a) (P a) (h a))
        (P a ∘ chartPrefix (f a) (P a) univ (h a)) U)
    (hder : ∀ ε > (0 : ℝ), ∀ᶠ a in l, ‖deriv (chartPrefix (f a) (P a) univ (h a)) 0 - 1‖ < ε)
    (hval : ∀ ε > (0 : ℝ), ∀ᶠ a in l, ‖chartPrefix (f a) (P a) univ (h a) 0‖ < ε)
    (hfamily : ∀ᶠ a in l, ∀ i < h a,
      physicalPrefix (f a) (P a) i ∈ GeomDistortionSpec.family (disk 0 R) σ) :
    UniformDerivativeEstimate l f h Q s' := by
  let M := fun a => chartPrefix (f a) (P a) univ (h a)
  intro ε hε
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hε' : 2*η ≤ ε := by linarith [min_le_left (ε/2) (1/2)]
  obtain ⟨⟨_, _, _, _, hpos⟩, hrat⟩ := sphericalDistortionDerivatives
    0 0 R (R/2) σ hR (by positivity) hσ (closedBall_subset_ball (by linarith))
  obtain ⟨τ, hτ, he⟩ := hrat η hη
  filter_upwards [hp, ht, hB, hm, hder η hη,
    hval (min (R/2) τ) (lt_min (by positivity) hτ), hfamily] with a hpa hta hba hma hda hva hfa
  intro i hi
  have hnorm : 1 - η ≤ ‖deriv (M a) 0‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (deriv (M a) 0)
    rw [norm_one, norm_sub_rev] at h
    change ‖deriv (M a) 0 - 1‖ < η at hda
    linarith only [h, hda]
  have h0K : (0 : ℂ) ∈ closedBall 0 (R/2) := mem_closedBall_self (by positivity)
  have hMK : M a 0 ∈ closedBall 0 (R/2) := by
    rw [mem_closedBall, dist_zero_right]
    exact (lt_min_iff.mp hva).1.le
  have hclose : dist (M a 0) 0 < τ := by
    rw [dist_zero_right]
    exact (lt_min_iff.mp hva).2
  have hmain := iterate_prefix_deriv (hf a) hpa.1 hpa.2 hba.1 hma.1 h0 hba.2.1
    hba.2.2.1 hba.2.2.2 hma.2 i
  change (1-ε) * s' a ≤ planeSphericalDeriv (physicalPrefix (f a) (Q a) i) 0
  rw [hmain]
  have hs : 0 ≤ s' a := by
    rw [hta.2.2.1]
    exact D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _
  split
  · rename_i hh
    have hb := mul_le_mul_of_nonneg_right (show 1-ε ≤ 1 by linarith) hs
    rw [one_mul] at hb
    exact hb.trans (hta.2.2.2 _ hh)
  · have hti : t a+i-h a < h a := by have := hta.1; omega
    let H := physicalPrefix (f a) (P a) (t a+i-h a)
    have hH := hfa _ hti
    have hden := (hpos H hH 0 h0K).1
    have hratio := he H hH (M a 0) hMK 0 h0K hclose
    have hratio' : (1-η) * planeSphericalDeriv H 0 ≤ planeSphericalDeriv H (M a 0) :=
      (le_div_iff₀ hden).mp (by linarith [(abs_lt.mp hratio).1])
    have hmin : s' a ≤ planeSphericalDeriv H 0 := hta.2.2.2 _ hti
    calc
      _ ≤ ((1-η)*(1-η)) * s' a := by
        apply mul_le_mul_of_nonneg_right _ hs
        nlinarith [sq_nonneg η]
      _ = (1-η) * ((1-η) * s' a) := by ring
      _ ≤ ‖deriv (M a) 0‖ * planeSphericalDeriv H (M a 0) := by
        have hn : 0 ≤ 1 - η := by linarith
        exact mul_le_mul hnorm ((mul_le_mul_of_nonneg_left hmin hn).trans hratio')
          (mul_nonneg hn hs) (norm_nonneg _)
      _ = _ := mul_comm _ _


/-- Quarter-theorem coverage on larger disks gives a preimage of every point
in an old compact set. Two-point distortion bounds the conjugacy error there. -/
private theorem transfer_compact_identity {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h k : ι → ℕ} {P Q : ι → ℂ → S} {J : ℝ}
    (hJ : 0 ≤ J) (hP : ∀ᶠ a in l, Injective (P a))
    (hC : ∀ r > (0 : ℝ), ∀ᶠ a in l,
      let H := physicalPrefix (f a) (Q a) (k a)
      let C := LimitSpec.chartInverse univ (P a) ∘ H
      UnivalentOn (disk 0 r) C ∧ EqOn (P a ∘ C) H (disk 0 r) ∧
        ‖C 0‖ ≤ J ∧ 1/2 ≤ ‖deriv C 0‖ ∧ ‖deriv C 0‖ ≤ 2) :
    TransfersExtension l f h P Q := by
  intro hlim
  let H := fun a => physicalPrefix (f a) (Q a) (k a)
  let C := fun a => LimitSpec.chartInverse univ (P a) ∘ H a
  let G := fun a => chartPrefix (f a) (Q a) univ (h a)
  have ht (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a in l, ∀ z ∈ K, z ∈ chartPrefixDomain (f a) (P a) univ (h a) ∧
        dist (chartPrefix (f a) (P a) univ (h a) z) z < ε := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
    let R := 8 * (|r| + J + 1)
    have hR : 0 < R := by dsimp [R]; positivity
    have hR' : r+J < R/8 := by dsimp [R]; linarith [le_abs_self r]
    obtain ⟨L, hL, hd⟩ := koebeTwoPoint (3/4) (by norm_num) (by norm_num)
    have hLp : 0 < L := by linarith
    have hR₁ : 0 < R/2 := by positivity
    have hcovQ := hlim.1 (closedBall 0 R) (isCompact_closedBall _ _) (subset_univ _)
    have hnear := hlim.2 (closedBall 0 R) (isCompact_closedBall _ _) (subset_univ _)
      (min (R/2) (ε/(2*L*L))) (lt_min hR₁ (by positivity))
    filter_upwards [hC (2*R) (by positivity), hcovQ, hnear, hP] with a ha hdom hdist hp z hz
    change UnivalentOn (disk 0 (2*R)) (C a) ∧ EqOn (P a ∘ C a) (H a) (disk 0 (2*R)) ∧
      ‖C a 0‖ ≤ J ∧ 1/2 ≤ ‖deriv (C a) 0‖ ∧ ‖deriv (C a) 0‖ ≤ 2 at ha
    have hsmall : disk (0 : ℂ) R ⊆ disk 0 (2*R) := ball_subset_ball (by linarith)
    have hCr : UnivalentOn (disk 0 R) (C a) :=
      ⟨⟨isOpen_ball, fun w hw => ha.1.1.2 w (hsmall hw)⟩, ha.1.2.mono hsmall⟩
    have hz' : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hr hz
    have hzC : z ∈ disk (C a 0) (R * ‖deriv (C a) 0‖ / 4) := by
      change dist z (C a 0) < _
      rw [dist_eq_norm]
      have hd₀ := mul_le_mul_of_nonneg_left ha.2.2.2.1 hR.le
      linarith only [norm_sub_le z (C a 0), hz', ha.2.2.1, hR', hd₀]
    obtain ⟨w, hw, rfl⟩ := quarter (C a) 0 R hR hCr hzC
    have hw' : ‖w‖ < R := by
      simpa only [disk, DiskSpec.disk, mem_ball, dist_zero_right] using hw
    have hwd := hdom (ball_subset_closedBall hw)
    have hG : Q a (G a w) = physicalPrefix (f a) (Q a) (h a) w :=
      Function.invFunOn_eq hwd.2
    have hnear' : ‖G a w - w‖ < min (R/2) (ε/(2*L*L)) := by
      simpa only [G, chartPrefix, dist_eq_norm, id_eq] using hdist w (ball_subset_closedBall hw)
    have hGc : G a w ∈ closedBall 0 ((3/4)*(2*R)) := by
      rw [mem_closedBall, dist_zero_right]
      linarith only [norm_le_norm_sub_add (G a w) w, hw', (lt_min_iff.mp hnear').1]
    have hwc : w ∈ closedBall (0 : ℂ) ((3/4)*(2*R)) := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    have hsub : closedBall (0 : ℂ) ((3/4)*(2*R)) ⊆ disk 0 (2*R) :=
      closedBall_subset_ball (by linarith)
    have he : physicalPrefix (f a) (P a) (h a) (C a w) = P a (C a (G a w)) := by
      have hw1 := ha.2.1 (hsub hwc)
      have hw2 := ha.2.1 (hsub hGc)
      change P a (C a w) = ((f a)^[k a]) (Q a w) at hw1
      change P a (C a (G a w)) = ((f a)^[k a]) (Q a (G a w)) at hw2
      change Q a (G a w) = ((f a)^[h a]) (Q a w) at hG
      change ((f a)^[h a]) (P a (C a w)) = P a (C a (G a w))
      rw [hw1, hw2, hG, ← iterate_add_apply, ← iterate_add_apply, add_comm]
    refine ⟨⟨mem_univ _, C a (G a w), mem_univ _, he.symm⟩, ?_⟩
    -- The inverse on the old physical chart is used within its image here.
    have hder := (hd (C a) 0 (2*R) (by positivity) ha.1 w hwc 0
      (mem_closedBall_self (by positivity))).2.1
    have hsec := (hd (C a) 0 (2*R) (by positivity) ha.1 (G a w) hGc w hwc).2.2.2
    have hb : ‖C a (G a w) - C a w‖ < ε := by
      apply hsec.trans_lt
      calc
        _ ≤ (2*L*L) * ‖G a w - w‖ := by
          have hh : ‖deriv (C a) w‖ ≤ L * 2 :=
            hder.trans (mul_le_mul_of_nonneg_left ha.2.2.2.2 hLp.le)
          rw [show 2*L*L = L*(L*2) by ring]
          gcongr
        _ < ε := by
          rw [mul_comm (2*L*L)]
          exact (lt_div_iff₀ (by positivity : 0 < 2*L*L)).mp (lt_min_iff.mp hnear').2
    rw [dist_eq_norm]
    change ‖LimitSpec.chartInverse univ (P a) (physicalPrefix (f a) (P a) (h a) (C a w)) -
      C a w‖ < ε
    rw [he]
    change ‖invFunOn (P a) univ (P a (C a (G a w))) - C a w‖ < ε
    rw [hp.injOn.leftInvOn_invFunOn (mem_univ _)]
    exact hb
  exact ⟨fun K hK _ => (ht K hK 1 zero_lt_one).mono (fun _ h z hz => (h z hz).1),
    fun K hK _ ε hε => (ht K hK ε hε).mono (fun _ h z hz => (h z hz).2)⟩


private theorem prefix_family {ι : Type} {l : Filter ι} {d : ι → ℕ}
    (f : ∀ a, Rat (d a)) {h : ι → ℕ} {P : ι → ℂ → S} {r σ : ℝ}
    (hp : ∀ᶠ a in l, PlaneSphereHolomorphicOn univ (P a))
    (hh : ∀ᶠ a in l, InjOn (physicalPrefix (f a).val (P a) (h a)) (disk 0 r))
    (hsep : ∀ a, ∃ p ∈ DegreeDefsSpec.criticalSet univ (f a).val,
      ∃ q ∈ DegreeDefsSpec.criticalSet univ (f a).val, σ ≤ sphericalDist p q) :
    ∀ᶠ a in l, ∀ i < h a,
      physicalPrefix (f a).val (P a) i ∈ GeomDistortionSpec.family (disk 0 r) σ := by
  filter_upwards [hp, hh] with a hpa hha i hi
  obtain ⟨hu, hd⟩ := strict_prefix (f a) hi hpa isOpen_ball hha
  obtain ⟨p, hp, q, hq, hs⟩ := hsep a
  exact ⟨hu, p, q, fun h => Set.disjoint_left.mp hd h hp,
    fun h => Set.disjoint_left.mp hd h hq, hs⟩

/-- At time zero use the chart transition itself. At positive time the
complementary prefix has length strictly less than the return time. -/
private theorem complementary_prefix {f : S → S} {P Q : ℂ → S} {h t : ℕ}
    {B M : ℂ → ℂ} {U : Set ℂ} (ht : t < h)
    (hb : EqOn (Q ∘ B) (physicalPrefix f P t) U)
    (hm : EqOn (physicalPrefix f P h) (P ∘ M) U) :
    let k := if t = 0 then 0 else h-t
    let D := if t = 0 then id else M
    k < h ∧ EqOn (physicalPrefix f Q k ∘ B) (P ∘ D) U := by
  dsimp only
  by_cases h0 : t = 0
  · subst t
    simp only [ite_true]
    exact ⟨ht, hb⟩
  · simp only [ite_eq_right h0]
    refine ⟨by omega, ?_⟩
    intro z hz
    have hEq := hb hz
    change Q (B z) = (f^[t]) (P z) at hEq
    change (f^[h-t]) (Q (B z)) = P (M z)
    rw [hEq, ← iterate_add_apply, show h-t+t = h by omega]
    exact hm hz

private theorem return_extension_after_rotation {ι : Type} {l : Filter ι} {d : ι → ℕ}
    (f : ∀ a, Rat (d a)) {h t : ι → ℕ}
    {c c' : ι → SphereCoordinate} {u u' : ι → UnitPhase}
    {y y' : ι → S} {s s' : ι → ℝ} {r σ : ℝ} {B : ι → ℂ → ℂ}
    (hr : 0 < r) (hσ : 0 < σ) (hs : Tendsto s l (𝓝 0))
    (hp : ∀ᶠ a in l, y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a ∧ 0 < s' a)
    (hsep : ∀ a, ∃ p ∈ DegreeDefsSpec.criticalSet univ (f a).val,
      ∃ q ∈ DegreeDefsSpec.criticalSet univ (f a).val, σ ≤ sphericalDist p q)
    (ht : ∀ᶠ a in l, t a < h a) :
    let F := fun a => (f a).val
    let P := fun a => A (c a) (u a) (y a) (s a)
    let Q := fun a => A (c' a) (u' a) (y' a) (s' a)
    let M := fun a => chartPrefix (F a) (P a) univ (h a)
    (∀ᶠ a in l, HolomorphicOn (disk 0 r) (B a) ∧ B a 0 = 0 ∧ ‖deriv (B a) 0‖ = 1 ∧
      EqOn (Q a ∘ B a) (physicalPrefix (F a) (P a) (t a)) (disk 0 r)) →
    (∀ᶠ a in l, HolomorphicOn (disk 0 r) (M a) ∧
      EqOn (physicalPrefix (F a) (P a) (h a)) (P a ∘ M a) (disk 0 r) ∧
      ‖M a 0‖ ≤ 1 ∧ ‖deriv (M a) 0 - 1‖ < 1/2) →
    TransfersExtension l F h P Q := by
  dsimp only
  intro hB hM hnew
  let F := fun a => (f a).val
  let P := fun a => A (c a) (u a) (y a) (s a)
  let Q := fun a => A (c' a) (u' a) (y' a) (s' a)
  let M := fun a => chartPrefix (F a) (P a) univ (h a)
  let k := fun a => if t a = 0 then 0 else h a-t a
  let H := fun a => physicalPrefix (F a) (Q a) (k a)
  let D := fun a => if t a = 0 then id else M a
  have hbase : ∀ᶠ a in l, k a < h a ∧ HolomorphicOn (disk 0 r) (D a) ∧
      EqOn (H a ∘ B a) (P a ∘ D a) (disk 0 r) ∧ ‖D a 0‖ ≤ 1 ∧
        1/2 ≤ ‖deriv (D a) 0‖ ∧ ‖deriv (D a) 0‖ ≤ 2 := by
    filter_upwards [ht, hB, hM] with a hta hba hma
    have hc := complementary_prefix hta hba.2.2.2 hma.2.1
    refine ⟨hc.1, ?_, hc.2, ?_⟩
    · by_cases ha : t a = 0
      · simpa [D, ha] using (show HolomorphicOn (disk 0 r) id from
          ⟨isOpen_ball, fun _ _ => differentiableAt_id⟩)
      · simpa [D, ha, M] using hma.1
    by_cases ha : t a = 0
    · norm_num [D, ha, deriv_id'']
    · simp only [D, ite_eq_right ha]
      have h1 := norm_sub_norm_le (1 : ℂ) (deriv (M a) 0)
      have h2 := norm_sub_norm_le (deriv (M a) 0) (1 : ℂ)
      rw [norm_one, norm_sub_rev] at h1
      rw [norm_one] at h2
      have hdm : ‖deriv (M a) 0 - 1‖ < 1/2 := hma.2.2.2
      exact ⟨hma.2.2.1, by linarith only [h1, hdm], by linarith only [h2, hdm]⟩
  have hhor : ∀ᶠ a in l, sphericalDist (y a) (H a 0) ≤ s a ∧
      planeSphericalDeriv (H a) 0 ≤ 2*s a := by
    filter_upwards [hp, hB, hbase] with a hpa hba hba'
    have h0 : (0 : ℂ) ∈ disk 0 r := mem_ball_self hr
    have hEq := hba'.2.2.1 h0
    change H a (B a 0) = P a (D a 0) at hEq
    rw [hba.2.1] at hEq
    have hdist := physicalChart_dist (c a) (u a) (y a) hpa.1 (s a) hpa.2.1 (D a 0)
    have hh : sphericalDist (y a) (H a 0) ≤ s a := by
      rw [hEq]
      change DiskSpec.sphericalDist (y a) (DiskSpec.A (c a) (u a) (y a) (s a) (D a 0)) ≤ s a
      rw [hdist]
      exact (Real.arctan_le_self (mul_nonneg hpa.2.1.le (norm_nonneg _))).trans
        (mul_le_of_le_one_right hpa.2.1.le hba'.2.2.2.1)
    have hHd : PlaneSphereHolomorphicOn univ (H a) :=
      prefix_hol (iterate_hol (f a)) (physical_hol hpa.2.2) _
    have hc := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
      hba.1 hHd (mapsTo_univ _ _) h0
    change planeSphericalDeriv (H a ∘ B a) 0 =
      planeSphericalDeriv (H a) (B a 0) * ‖deriv (B a) 0‖ at hc
    rw [hba.2.1, hba.2.2.1, mul_one] at hc
    have hd := physical_chain hpa.2.1 hba'.2.1 hba'.2.2.1 h0
    change planeSphericalDeriv (H a ∘ B a) 0 =
      s a * ‖deriv (D a) 0‖ / (1 + (s a)^2 * ‖D a 0‖^2) at hd
    refine ⟨hh, ?_⟩
    rw [← hc, hd]
    exact (div_le_self (mul_nonneg hpa.2.1.le (norm_nonneg _)) (by nlinarith [sq_nonneg (s a * ‖D a 0‖)])).trans
      (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hba'.2.2.2.2.2 hpa.2.1.le)
  refine transfer_compact_identity (k := k) (J := 1) (by norm_num)
    (hp.mono (fun a ha => physicalChart_injective (c a) (u a) (y a) (s a) ha.2.1))
    ?_ hnew
  intro ρ hρ
  let w := max r ρ + 1
  have hw : 0 < w := by dsimp [w]; linarith [le_max_left r ρ]
  have hrw : r < w := by dsimp [w]; linarith [le_max_left r ρ]
  have hρw : ρ < w := by dsimp [w]; linarith [le_max_right r ρ]
  have hw2 : w < 2*w := by linarith
  have hQh := uniform_round_return (fun a => iterate_hol (f a))
    (hp.mono fun _ hp => hp.2.2) (by positivity : 0 < 2*w) (lt_add_one (2*w))
    (show ChartIdentityLimit l F h Q (fun _ => univ) (disk 0 (2*w+1)) from
      ⟨fun K hK _ => hnew.1 K hK (subset_univ _),
        fun K hK _ => hnew.2 K hK (subset_univ _)⟩)
  have hfam := prefix_family f (hp.mono fun _ hp => physical_hol hp.2.2) hQh hsep
  obtain ⟨K, hK, hst⟩ := spherical_growth hw hw2 hσ
  let L := 2 + 2*K
  have hL : 0 < L := by dsimp [L]; positivity
  have hsmall := (tendsto_order.mp hs).2 (1/(2*L)) (by positivity)
  filter_upwards [hfam, hhor, hbase, hp, hB, hsmall] with a hfa hha hba hpa hb hsa
  have hHg := hfa _ hba.1
  obtain ⟨hC, _, hPC⟩ := bounded_coordinates hpa.1 hpa.2.1 hL
    ((lt_div_iff₀ (by positivity : 0 < 2*L)).mp hsa).le
    (show IsOpen (disk (0 : ℂ) w) from isOpen_ball)
    (show PlaneSphereHolomorphicOn univ (H a) from
      prefix_hol (iterate_hol (f a)) (physical_hol hpa.2.2) _)
    (hHg.1.2.mono (ball_subset_ball hw2.le))
    (fun z hz => by
      have h1 := hst (H a) hHg z (ball_subset_closedBall hz)
      have h2 := sphericalDist_triangle (y a) (H a 0) (H a z)
      have h3 := mul_le_mul_of_nonneg_left hha.2 hK.le
      linarith only [h1, h2, h3, hha.1, hpa.2.1, show s a * L = s a * (2+2*K) from rfl])
  let C := LimitSpec.chartInverse univ (P a) ∘ H a
  change UnivalentOn (disk 0 w) C at hC
  change EqOn (P a ∘ C) (H a) (disk 0 w) at hPC
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ disk 0 r ∧ B a z ∈ disk 0 w := by
    have hbd := (hb.1.2 0 (mem_ball_self hr)).continuousAt
    have hz : B a 0 ∈ disk 0 w := by rw [hb.2.1]; exact mem_ball_self hw
    have hz₀ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ disk 0 r := isOpen_ball.mem_nhds (mem_ball_self hr)
    exact hz₀.and (hbd (isOpen_ball.mem_nhds hz))
  have hcomp : C ∘ B a =ᶠ[𝓝 0] D a := hnear.mono fun z hz =>
    (physicalChart_injective _ _ _ _ hpa.2.1)
      ((hPC hz.2).trans (hba.2.2.1 hz.1))
  have hC0 : C 0 = D a 0 := by simpa only [comp_apply, hb.2.1] using hcomp.self_of_nhds
  have houter : HasDerivAt C (deriv C 0) (B a 0) := by
    rw [hb.2.1]
    exact (hC.1.2 0 (mem_ball_self hw)).hasDerivAt
  have hder := houter.comp 0 (hb.1.2 0 (mem_ball_self hr)).hasDerivAt
  have heq : deriv C 0 * deriv (B a) 0 = deriv (D a) 0 :=
    (hder.congr_of_eventuallyEq hcomp.symm).deriv.symm
  have hen := congrArg norm heq
  rw [norm_mul, hb.2.2.1, mul_one] at hen
  change UnivalentOn (disk 0 ρ) C ∧ EqOn (P a ∘ C) (H a) (disk 0 ρ) ∧
    ‖C 0‖ ≤ 1 ∧ 1/2 ≤ ‖deriv C 0‖ ∧ ‖deriv C 0‖ ≤ 2
  rw [hC0, hen]
  exact ⟨⟨⟨isOpen_ball, fun z hz => hC.1.2 z (ball_subset_ball hρw.le hz)⟩,
    hC.2.mono (ball_subset_ball hρw.le)⟩, hPC.mono (ball_subset_ball hρw.le),
    hba.2.2.2.1, hba.2.2.2.2.1, hba.2.2.2.2.2⟩


private theorem squeeze_scales {ι : Type} {l : Filter ι} {s s' : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (he : ∀ᶠ a in l, 0 < s' a ∧ s' a ≤ s a) :
    Tendsto s' l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => he.mono (fun _ h => hx.trans h.1), ?_⟩
  intro x hx
  filter_upwards [he, (tendsto_order.mp hs).2 x hx] with a ha hb
  exact ha.2.trans_lt hb

/-- Construct the new data at the joint or ordinary filter. The final image
inclusion also lets the joint specialization transfer the separate inner limit. -/
private theorem minimum_chart_data {ι : Type} (l : Filter ι) {d : ι → ℕ}
    (f : ∀ a, Rat (d a)) (h : ι → ℕ)
    (c : ι → SphereCoordinate) (u : ι → UnitPhase) (y : ι → S) (s : ι → ℝ)
    (R δ σ : ℝ) (hσ : 0 < σ)
    (hsep : ∀ a, ∃ p ∈ DegreeDefsSpec.criticalSet univ (f a).val,
      ∃ q ∈ DegreeDefsSpec.criticalSet univ (f a).val, σ ≤ sphericalDist p q)
    (hs : Tendsto s l (𝓝 0))
    (hn : NormalizedReturnOn l (fun a => (f a).val) h c u y s R δ) :
    ∃ (t : ι → ℕ) (c' : ι → SphereCoordinate) (u' : ι → UnitPhase)
      (y' : ι → S) (s' : ι → ℝ) (R' δ' : ℝ),
      let F := fun a => (f a).val
      let P := fun a => A (c a) (u a) (y a) (s a)
      let Q := fun a => A (c' a) (u' a) (y' a) (s' a)
      MinimizingStart l F h P t y' s' ∧
      (∀ᶠ a in l, 0 < s' a ∧ s' a ≤ s a) ∧
      NormalizedReturnOn l F h c' u' y' s' R' δ' ∧
      UniformDerivativeEstimate l F h Q s' ∧
      TransfersExtension l F h P Q ∧
      (∀ᶠ a in l, ∀ i < h a, ∃ j < h a,
        physicalPrefix (F a) (Q a) i '' disk 0 δ' ⊆ physicalPrefix (F a) (P a) j '' disk 0 δ) := by
  let F := fun a => (f a).val
  let P := fun a => A (c a) (u a) (y a) (s a)
  let M := fun a => chartPrefix (F a) (P a) univ (h a)
  obtain ⟨hδ, hδR, hh, hl⟩ := hn
  have hf (a : ι) (i : ℕ) : SphereHolomorphicOn univ ((F a)^[i]) := iterate_hol (f a) i
  have hp : ∀ᶠ a in l, PlaneSphereUnivalentOn univ (P a) :=
    hh.mono (fun a ha => ⟨physical_hol ha.2.1,
      (physicalChart_injective (c a) (u a) (y a) (s a) ha.2.1).injOn⟩)
  have hret := uniform_round_return hf (hh.mono fun _ h => h.2.1) hδ hδR hl
  have hfamily := prefix_family f (hp.mono fun _ hp => hp.1) hret hsep
  obtain ⟨t, c', u', y', s', ht, hsmall⟩ := choose_minimizing_chart l F h P hδ hσ
    (hh.mono fun _ ha => ha.2.2.2.1)
    (hh.mono fun a ha => by
      change planeSphericalDeriv (P a) 0 = s a
      simp only [P, physical_deriv ha.2.1, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, div_one]) hfamily
  let Q := fun a => A (c' a) (u' a) (y' a) (s' a)
  let B := fun a => LimitSpec.chartInverse univ (Q a) ∘ physicalPrefix (F a) (P a) (t a)
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; linarith
  have h2r : 2*r < δ := by dsimp [r]; linarith
  have hq : ∀ᶠ a in l, PlaneSphereUnivalentOn univ (Q a) :=
    hsmall.mono (fun a ha => ⟨physical_hol ha.2.1,
      (physicalChart_injective (c' a) (u' a) (y' a) (s' a) ha.2.1).injOn⟩)
  have hscale := hsmall.mono (fun _ ha => ha.2)
  have hB := local_transition (u' := u') (r := 2*r) (by positivity) h2r hσ
    (hp.mono fun a hp i => prefix_hol (hf a) hp.1 i)
    ht (hsmall.mono fun _ ha => ⟨ha.1, ha.2.1⟩) (squeeze_scales hs hscale) hfamily
  have hm := coordinate_return_tests
    (hp.mono fun a hp i => prefix_hol (hf a) hp.1 i)
    hp hr (hrδ.trans hδR) hl
  have hMh : ∀ ε > (0 : ℝ), ∀ᶠ a in l, ‖M a 0‖ < ε := by
    intro ε hε
    exact (hl.2 {0} isCompact_singleton (singleton_subset_iff.mpr
      (mem_ball_self (hδ.trans hδR))) ε hε).mono
        (fun _ ha => by simpa only [M, chartPrefix, id_eq, dist_zero_right] using ha 0 (mem_singleton 0))
  have hloc := normalized_chart_transport (B := B) hr hrδ (hrδ.trans hδR)
    (by
      filter_upwards [ht, hsmall, hh] with a hta hsa hha
      exact ⟨hta.1, physicalChart_injective _ _ _ _ hsa.2.1, hha.2.2.2⟩)
    hB (hm.1.mono fun _ hm => hm.2) hl
  have hBr : ∀ᶠ a in l, HolomorphicOn (disk 0 r) (B a) ∧ B a 0 = 0 ∧
      ‖deriv (B a) 0‖ = 1 ∧
      EqOn (Q a ∘ B a) (physicalPrefix (F a) (P a) (t a)) (disk 0 r) := by
    filter_upwards [hB] with a ha
    have hsub : disk (0 : ℂ) r ⊆ disk 0 (2*r) := ball_subset_ball (by linarith)
    exact ⟨⟨isOpen_ball, fun z hz => ha.1.1.2 z (hsub hz)⟩,
      ha.2.1, ha.2.2.1, ha.2.2.2.mono hsub⟩
  have hder := uniform_rotated_derivative hf
    (by filter_upwards [hp, hq] with a hp hq; exact ⟨hp.1, hq.1⟩)
    (mem_ball_self hr) hδ hσ ht hBr hm.1 hm.2 hMh hfamily
  have hext := return_extension_after_rotation f hr hσ hs
    (by
      filter_upwards [hh, hsmall] with a ha hb
      exact ⟨ha.1, ha.2.1, hb.2.1⟩)
    hsep (ht.mono fun _ ht => ht.1) hBr
    (by
      filter_upwards [hm.1, hm.2 (1/2) (by norm_num), hMh 1 zero_lt_one]
        with a ha hb hc
      exact ⟨ha.1, ha.2, hc.le, hb⟩)
  refine ⟨t, c', u', y', s', r/8, (r/8)/2, ht, hscale, ?_, hder, hext, hloc.2.2⟩
  refine ⟨by positivity, by linarith, ?_, hloc.2.1⟩
  filter_upwards [hsmall, hloc.1] with a ha hb
  exact ⟨ha.1, ha.2.1, hb⟩

private theorem half_bound {ι : Type} {l : Filter ι} {f : ι → S → S} {h : ι → ℕ}
    {Q : ι → ℂ → S} {s : ι → ℝ} (hd : UniformDerivativeEstimate l f h Q s) :
    PrefixDerivativeLowerBound l f h Q s := by
  filter_upwards [hd (1/2) (by norm_num)] with a ha i hi
  convert ha i hi using 1
  ring

theorem isolatedMinFixed : IsolatedMinSpec.isolatedMinFixed_type := by
  intro d f h c u y s R δ hh
  obtain ⟨hd, hs, hn, hshrink⟩ := hh
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  have hσ : 0 < sphericalDist p q := by
    obtain ⟨m, _, hm, _⟩ := sphericalMetric
    change 0 < DiskSpec.sphericalDist p q
    rw [← hm]
    exact (@dist_pos S m _ _).mpr hpq
  obtain ⟨t, c', u', y', s', R', δ', ht, hscale, hnorm, hder, hext, hsub⟩ :=
    minimum_chart_data LimitSpec.ordinaryFilter (fun _ => f) h c u y s R δ
      (sphericalDist p q) hσ (fun _ => ⟨p, hp, q, hq, le_rfl⟩) hs hn
  exact ⟨t, c', u', y', s', R', δ', ht,
    ⟨⟨hd, squeeze_scales hs hscale, hnorm, prefix_restrict hsub hshrink⟩, half_bound hder⟩,
    hder, hext⟩

theorem isolatedMinJoint : IsolatedMinSpec.isolatedMinJoint_type := by
  intro d f outer inner h c u y s R δ hh
  let L := LimitSpec.freeFilter outer
  let N := LimitSpec.freeFilter inner
  let l := LimitSpec.jointFilter L N
  obtain ⟨hsep, hh, hn, hs, hshrink⟩ := hh
  obtain ⟨σ, hσ, hcrit⟩ := hsep.2
  have hsj : Tendsto s l (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro x hx
      exact eventually_curry_iff.mpr (hs.mono (fun _ ha => (tendsto_order.mp ha).1 x hx))
    · intro x hx
      exact eventually_curry_iff.mpr (hs.mono (fun _ ha => (tendsto_order.mp ha).2 x hx))
  obtain ⟨t, c', u', y', s', R', δ', ht, hscale, hnorm, hder, hext, hsub⟩ :=
    minimum_chart_data l (fun a : ℕ × ℕ => f a.1) h c u y s R δ σ hσ
      (fun a => hcrit a.1) hsj hn
  have hs' : LimitSpec.InnerTendsto L N (fun a n => s' (a,n)) 0 := by
    filter_upwards [hs, eventually_curry_iff.mp hscale] with a ha hb
    exact squeeze_scales ha hb
  have hshrink' : ∀ᶠ a in L, PrefixDiametersShrink N (fun _ => (f a).val) (fun n => h (a,n))
      (fun n => A (c' (a,n)) (u' (a,n)) (y' (a,n)) (s' (a,n))) (disk 0 δ') := by
    filter_upwards [hshrink, eventually_curry_iff.mp hsub] with a ha hb
    exact prefix_restrict hb ha
  exact ⟨t, c', u', y', s', R', δ', ht,
    ⟨⟨hsep, hh, hnorm, hs', hshrink'⟩, half_bound hder⟩, hder, hext⟩

end YeChenII

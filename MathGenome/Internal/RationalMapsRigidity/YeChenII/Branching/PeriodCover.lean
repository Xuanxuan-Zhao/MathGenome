import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.PeriodCover
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.CoverFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import Mathlib.Topology.Algebra.GroupWithZero
import Batteries.Tactic.OpenPrivate

open Set Filter Function Topology
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (UnitPhase)
open D12Complex (SphereCoordinate sphereCoordinate)
open RatdefsSpec (Rat ratIterate)
open CoverdefsSpec
open LimitSpec (FreeUltrafilter freeFilter ordinaryFilter jointFilter)
open PeriodCoverSpec
open GermSpec
open MobiusSpec (MobiusTriple tripleSeparation)
open MovingSpec (OmitsTriple)

open private sphericalDist_triangle sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalDiam_le sphericalDiam_mono sphericalDist_le_diam small_ball_exterior
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
open private sphericalSpace sphericalSpace_dist pointwise_of_compact_convergence
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopSeparation
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private rational_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill

private theorem physicalChart_openEmbedding (c : SphereCoordinate) (u : UnitPhase) (y : S)
    {s : ℝ} (hs : 0 < s) : IsOpenEmbedding (DiskSpec.A c u y s) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u y
  let e := Homeomorph.mulLeft₀ (s : ℂ) (Complex.ofReal_ne_zero.mpr hs.ne')
  have hf : IsOpenEmbedding DiskSpec.sphereFinite := OnePoint.isOpenEmbedding_coe
  have h := (mobiusHomeomorph M hM).isOpenEmbedding.comp (hf.comp e.isOpenEmbedding)
  change IsOpenEmbedding (fun z => DiskSpec.rotationAt c u y (DiskSpec.sphereFinite ((s : ℂ) * z)))
  rw [show DiskSpec.rotationAt c u y = _ from hrot]
  exact h

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (i : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f i) := by
  change Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[i])
  induction i with
  | zero => exact holomorphic_id
  | succ i hi =>
      rw [iterate_succ]
      exact Germs.holomorphic_comp (rat_holomorphic f) hi (mapsTo_univ _ _)

private theorem iterate_to_terminal {f : S → S} {h i : ℕ} (hi : i ≤ h) (x : S) :
    (f^[h-i]) ((f^[i]) x) = (f^[h]) x := by
  have he : f^[h-i] ∘ f^[i] = f^[h] := by rw [← iterate_add, Nat.sub_add_cancel hi]
  exact congrFun he x

private theorem terminal_image_subset {f : S → S} {h : ℕ} {V : Set S} {y : S}
    {p : ℂ → S} (hp : PointedPeriodCover f h V y p) :
    MapsTo ((f^[h]) ∘ p) DiskSpec.unitDisk V :=
  fun _ hz => connectedComponentIn_subset ((f^[h]) ⁻¹' V) y (hp.2.1.2.2.1.choose hz)

/-- On a fixed-map inner limit, a moving omitted value approaching the central
value forces every compact image to shrink when three fixed points are omitted. -/
private theorem omitted_near_center_shrinks (u : FreeUltrafilter)
    (F : ℕ → ℂ → S) (w : ℕ → S) (t : MobiusTriple)
    (hF : ∀ᶠ n in freeFilter u, Holomorphic (M := .plane) (N := .sphere) DiskSpec.unitDisk (F n) ∧
      OmitsTriple DiskSpec.unitDisk (F n) (fun _ => t) ∧ ∀ z ∈ DiskSpec.unitDisk, F n z ≠ w n)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter u, DiskSpec.sphericalDist (F n 0) (w n) < ε)
    {r ε : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hε : 0 < ε) :
    ∀ᶠ n in freeFilter u, DiskSpec.sphericalDiam (F n '' Metric.closedBall 0 r) < ε := by
  let : MetricSpace S := sphericalSpace
  have : (freeFilter u).NeBot := u.val.neBot
  have hu : IsOpen DiskSpec.unitDisk := Metric.isOpen_ball
  let a := t.val.1
  let b := t.val.2.1
  let c := t.val.2.2
  let η := min (DiskSpec.sphericalDist a b) (min (DiskSpec.sphericalDist a c) (DiskSpec.sphericalDist b c))
  have hη : 0 < η := by
    simp only [η, ← sphericalSpace_dist, lt_min_iff]
    exact ⟨dist_pos.mpr t.property.1, dist_pos.mpr t.property.2.1, dist_pos.mpr t.property.2.2⟩
  have ht : tripleSeparation η t :=
    ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  let family : Set (ℂ → S) :=
    {g | Holomorphic (M := .plane) (N := .sphere) DiskSpec.unitDisk g ∧
      ∃ t' : MobiusTriple, tripleSeparation η t' ∧ OmitsTriple DiskSpec.unitDisk g (fun _ => t')}
  have hn : NormalSpec.NormalOn DiskSpec.unitDisk family :=
    (separatedOmissions (M := .plane) η hu hη).1
  have hFam : ∀ᶠ n in freeFilter u, F n ∈ family :=
    hF.mono fun _ hn => ⟨hn.1, t, ht, hn.2.1⟩
  have hCont : ∀ g ∈ family, ContinuousOn g DiskSpec.unitDisk := by
    intro g hg z hz
    have hh := (Germs.holomorphic_iff (M := .plane) (N := .sphere) DiskSpec.unitDisk g).mp hg.1
    exact (hh.2 z hz).1.continuousWithinAt
  obtain ⟨g, _, hg, _⟩ := normalOn_ultralimit u F hn hCont hFam
  have h0 : (0 : ℂ) ∈ DiskSpec.unitDisk := Metric.mem_ball_self zero_lt_one
  have hw : Tendsto w (freeFilter u) (𝓝 (g 0)) := by
    have hg0 := Metric.tendsto_nhds.mp (pointwise_of_compact_convergence hg h0)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hclose (η / 2) (by positivity), hg0 (η / 2) (by positivity)] with n hn hn'
    rw [sphericalSpace_dist] at hn' ⊢
    have htri := sphericalDist_triangle (w n) (F n 0) (g 0)
    rw [sphericalDist_comm (w n) (F n 0)] at htri
    linarith
  have hconstant : EqOn g (fun _ => g 0) DiskSpec.unitDisk := by
    by_contra hnc
    have hc : ComponentwiseNonconstant DiskSpec.unitDisk g := by
      intro z hz he
      have hdisk : IsPreconnected DiskSpec.unitDisk :=
        (Metric.isConnected_ball (x := (0 : ℂ)) zero_lt_one).2
      rw [hdisk.connectedComponentIn hz] at he
      exact hnc (fun x hx => (he hx).trans (he h0).symm)
    have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .sphere)
        (freeFilter u) (fun _ => DiskSpec.unitDisk) F DiskSpec.unitDisk g :=
      ⟨hu, hF.mono fun _ hn => hn.1, hg⟩
    exact (omittedMovingValuePersistence hconv hc hw (hF.mono fun _ hn => hn.2.2) 0 h0) rfl
  let K : Set ℂ := Metric.closedBall 0 r
  have hK : K ⊆ DiskSpec.unitDisk := Metric.closedBall_subset_ball hr
  have hKn : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr0⟩
  filter_upwards [hg.2 K (isCompact_closedBall _ _) hK (ε / 4) (by positivity)] with n hn
  apply lt_of_le_of_lt (sphericalDiam_le (hKn.image (F n)) ?_) (show ε / 2 < ε by linarith)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have htri := sphericalDist_triangle (F n x) (g 0) (F n y)
  rw [sphericalDist_comm (g 0)] at htri
  have hx' := hconstant (hK hx)
  have hy' := hconstant (hK hy)
  have h₁ := hn x hx
  have h₂ := hn y hy
  rw [hx'] at h₁
  rw [hy'] at h₂
  linarith

theorem periodCoverInner : periodCoverInner_type := by
  classical
  intro d f l hd hl h c u y s δ D B Q P V hδ hchart hs hprefix hobs
  obtain ⟨hD, ⟨eD⟩, ⟨R, hR, hDR⟩, ⟨b, hb⟩, hB, _, hthree, hinv, _, hobs⟩ := hobs
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h₁₂, h₁₃, h₂₃⟩ := hthree
  have ha₁ : a₁ ∈ Q := by simpa using ha₁
  have ha₂ : a₂ ∈ Q := by simpa using ha₂
  have ha₃ : a₃ ∈ Q := by simpa using ha₃
  let t : MobiusTriple := ⟨(a₁, a₂, a₃), h₁₂, h₁₃, h₂₃⟩
  have hgeometry : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ V n, DiskSpec.sphericalDist (y n) z < ε := by
    intro ε hε
    have hlim : Tendsto (fun n => s n * R) l (𝓝 0) := by simpa using hs.mul tendsto_const_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hε), hchart] with n hn hc z hz
    obtain ⟨w, hw, rfl⟩ := hz
    change DiskSpec.sphericalDist (y n) (DiskSpec.A (c n) (u n) (y n) (s n) w) < ε
    rw [physicalChart_dist (c n) (u n) (y n) hc.1 (s n) hc.2 w]
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hDR hw
    change s n * R < ε at hn
    exact (Real.arctan_le_self (mul_nonneg hc.2.le (norm_nonneg _))).trans_lt
      ((mul_le_mul_of_nonneg_left hwR hc.2.le).trans_lt hn)
  have hopen : ∀ᶠ n in l, IsOpen (V n) ∧ Nonempty (V n ≃ₜ ↥DiskSpec.unitDisk) :=
    hchart.mono fun n hc =>
      let hP := physicalChart_openEmbedding (c n) (u n) (y n) hc.2
      ⟨hP.isOpenMap D hD, ⟨(hP.isEmbedding.homeomorphImage D).symm.trans eD⟩⟩
  have havoids {n : ℕ} (hdis : Disjoint (V n) Q) {x : S}
      (hx : (f.val^[h n]) x ∈ V n) {i : ℕ} (hi : i ≤ h n) :
      (f.val^[i]) x ∉ Q := by
    intro hxQ
    have hterm := (hinv.iterate (h n - i)) hxQ
    rw [iterate_to_terminal hi] at hterm
    exact disjoint_left.mp hdis hx hterm
  refine ⟨?_, ?_⟩
  · filter_upwards [hopen, hobs] with n ho hn
    have ho' := ho.1.preimage ((rational_continuous f).iterate (h n))
    have hO : LoopSeparationSpec.OmitsThree ((f.val^[h n]) ⁻¹' V n) :=
      ⟨a₁, fun ha => havoids hn.2.1 ha (Nat.zero_le _) ha₁,
        a₂, fun ha => havoids hn.2.1 ha (Nat.zero_le _) ha₂,
        a₃, fun ha => havoids hn.2.1 ha (Nat.zero_le _) ha₃, h₁₂, h₁₃, h₂₃⟩
    exact (isHyperbolic_of_omitsThree _ ho' hO).2 _ hn.1
  intro p hp
  have hshrink : ∀ r : ℝ, r < 1 → ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ i ≤ h n,
      DiskSpec.sphericalDiam ((f.val^[i]) '' (p n '' Metric.closedBall 0 r)) < ε := by
    intro r hr ε hε
    by_cases hr0 : 0 ≤ r
    swap
    · have he : Metric.closedBall (0 : ℂ) r = ∅ := Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr0)
      simp [he, DiskSpec.sphericalDiam, hε]
    let K : Set ℂ := Metric.closedBall 0 r
    have hK : K ⊆ DiskSpec.unitDisk := Metric.closedBall_subset_ball hr
    have hKn : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr0⟩
    have hlast : ∀ᶠ n in l, DiskSpec.sphericalDiam ((f.val^[h n]) '' (p n '' K)) < ε := by
      filter_upwards [hp, hgeometry (ε / 4) (by positivity)] with n hn hg
      apply lt_of_le_of_lt (sphericalDiam_le ((hKn.image _).image _) ?_)
        (show ε / 2 < ε by linarith)
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have h₁ := hg _ (terminal_image_subset hn (hK hx))
      have h₂ := hg _ (terminal_image_subset hn (hK hz))
      simp only [Function.comp_apply] at h₁ h₂
      have htri := sphericalDist_triangle ((f.val^[h n]) (p n x)) (y n)
        ((f.val^[h n]) (p n z))
      rw [sphericalDist_comm _ (y n)] at htri
      linarith
    suffices hproper : ∀ᶠ n in l, ∀ i < h n,
        DiskSpec.sphericalDiam ((f.val^[i]) '' (p n '' K)) < ε by
      filter_upwards [hproper, hlast] with n hn hh i hi
      rcases lt_or_eq_of_le hi with hi' | rfl
      · exact hn _ hi'
      · exact hh
    -- Refine the inner filter along a set of indices witnessing failure.
    let bad : Set ℕ := {n | ∃ i < h n, ε ≤ DiskSpec.sphericalDiam ((f.val^[i]) '' (p n '' K))}
    by_contra hgood
    have hbad : ∃ᶠ n in l, n ∈ bad := by
      intro hno
      apply hgood
      filter_upwards [hno] with n hn j hj
      exact lt_of_not_ge (fun hge => hn ⟨j, hj, hge⟩)
    have hne : (l ⊓ 𝓟 bad).NeBot := frequently_mem_iff_neBot.mp hbad
    obtain ⟨v, hv⟩ := exists_ultrafilter_iff.mpr hne
    have hvl : v.toFilter ≤ l := hv.trans inf_le_left
    let uv : FreeUltrafilter := ⟨v, hvl.trans hl⟩
    have hsel : ∀ᶠ n in freeFilter uv, n ∈ bad :=
      (hv.trans inf_le_right) (mem_principal_self bad)
    let i (n : ℕ) : ℕ := if hn : n ∈ bad then hn.choose else 0
    have hi : ∀ᶠ n in freeFilter uv, i n < h n ∧
        ε ≤ DiskSpec.sphericalDiam ((f.val^[i n]) '' (p n '' K)) :=
      hsel.mono fun n hn => by simpa [i, hn] using hn.choose_spec
    let F (n : ℕ) := (f.val^[i n]) ∘ p n
    let w (n : ℕ) := IsolationSpec.physicalPrefix f.val (P n) (i n) b
    have hF : ∀ᶠ n in freeFilter uv,
        Holomorphic (M := .plane) (N := .sphere) DiskSpec.unitDisk (F n) ∧
        OmitsTriple DiskSpec.unitDisk (F n) (fun _ => t) ∧ ∀ z ∈ DiskSpec.unitDisk, F n z ≠ w n := by
      filter_upwards [hvl hp, hvl hobs, hi] with n hpn hn hin
      refine ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        hpn.2.1.1 (iterate_holomorphic f (i n)) (mapsTo_univ _ _),
        ?_, ?_⟩
      · intro z hz
        have hmiss := havoids hn.2.1 (terminal_image_subset hpn hz) hin.1.le
        change F n z ∉ Q at hmiss
        change F n z ≠ a₁ ∧ F n z ≠ a₂ ∧ F n z ≠ a₃
        exact ⟨fun he => hmiss (he ▸ ha₁), fun he => hmiss (he ▸ ha₂), fun he => hmiss (he ▸ ha₃)⟩
      · intro z hz he
        have hzV := terminal_image_subset hpn hz
        have hwV : (f.val^[h n-i n]) (w n) ∈ V n := by
          rw [← he]
          change (f.val^[h n-i n]) ((f.val^[i n]) (p n z)) ∈ V n
          rwa [iterate_to_terminal hin.1.le]
        exact disjoint_left.mp (hn.2.2 _ hin.1 _ (Nat.sub_le _ _))
          ⟨w n, ⟨b, hb, rfl⟩, rfl⟩ hwV
    have hclose : ∀ η > (0 : ℝ), ∀ᶠ n in freeFilter uv, DiskSpec.sphericalDist (F n 0) (w n) < η := by
      intro η hη
      filter_upwards [hvl (hprefix η hη), hvl hp, hvl hchart, hi] with n hn hpn hc hin
      have hP0 : P n 0 = y n := by
        change DiskSpec.rotationAt (c n) (u n) (y n) (DiskSpec.sphereFinite ((s n : ℂ) * 0)) = y n
        rw [mul_zero, rotationAt_center (c n) (u n) (y n) hc.1]
      have h₀ : F n 0 ∈ IsolationSpec.physicalPrefix f.val (P n) (i n) '' DiskSpec.disk 0 δ := by
        refine ⟨0, Metric.mem_ball_self hδ, ?_⟩
        change (f.val^[i n]) (P n 0) = (f.val^[i n]) (p n 0)
        rw [hP0, hpn.2.2]
      exact (sphericalDist_le_diam h₀ ⟨b, hB hb, rfl⟩).trans_lt (hn _ hin.1)
    have hsmall := omitted_near_center_shrinks uv F w t hF hclose hr0 hr hε
    have : (freeFilter uv).NeBot := v.neBot
    obtain ⟨n, hlarge, hsmall⟩ := (hi.and hsmall).exists
    apply not_lt_of_ge hlarge.2
    rw [Set.image_image]
    exact hsmall
  obtain ⟨ν, hν, _, hfill⟩ := cover_fill hd f
  have hcomp : ∀ᶠ n in l, Real.pi / 3 ≤ DiskSpec.sphericalDiam (V n)ᶜ := by
    filter_upwards [hgeometry (Real.pi / 8) (by positivity)] with n hn
    obtain ⟨he, hdiam⟩ := small_ball_exterior (y n) (r := Real.pi / 8) (by positivity)
      (by linarith [Real.pi_pos])
    refine hdiam.trans (sphericalDiam_mono he.nonempty ?_)
    exact fun _ hz hv => (not_lt_of_ge (le_of_lt hz)) (hn _ hv)
  have hfilled (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
      ∀ᶠ n in l, FillSpec.fill (p n '' Metric.closedBall 0 r) ⊆
        connectedComponentIn ((f.val^[h n]) ⁻¹' V n) (y n) ∧ InjOn (p n) (DiskSpec.disk 0 r) := by
    filter_upwards [hp, hopen, hcomp, hshrink r hr ν hν] with n hn ho hco hsm
    refine hfill ho.1 hn.1 hn.2.1 hr0 hr hsm ho.1 ho.2 (Subset.rfl) hco ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact terminal_image_subset hn (Metric.closedBall_subset_ball hr hz)
  refine ⟨hshrink, fun r hr0 hr => (hfilled r hr0 hr).mono fun _ hn => hn.1, ?_⟩
  intro r hr
  by_cases hr0 : 0 ≤ r
  · exact (hfilled r hr0 hr).mono fun _ hn => hn.2
  · exact Eventually.of_forall fun _ => by simp [DiskSpec.disk, Metric.ball_eq_empty.mpr (le_of_not_ge hr0)]

theorem periodCoverFixed : periodCoverFixed_type := by
  intro d f h c u y s R δ D B Q P V hdata hobs
  obtain ⟨⟨hd, hs, hnorm, hprefix⟩, _⟩ := hdata
  exact periodCoverInner f ordinaryFilter hd le_rfl h c u y s δ D B Q hnorm.1
    (hnorm.2.2.1.mono fun _ hn => ⟨hn.1, hn.2.1⟩) hs hprefix hobs

theorem periodCoverJoint : periodCoverJoint_type := by
  intro d f outer inner h c u y s R δ D B Q L N P V hdata hobs
  obtain ⟨⟨hsep, _, hnorm, hs, hprefix⟩, _⟩ := hdata
  obtain ⟨⟨_, hd⟩, _⟩ := hsep
  have hc := eventuallyJoint L N _ |>.mp hnorm.2.2.1
  have hinner : ∀ᶠ a in L,
      (∀ᶠ n in N, ∃ p, PointedPeriodCover (f a).val (h (a, n)) (V (a, n)) (y (a, n)) p) ∧
      ∀ p : ℕ → ℂ → S,
        (∀ᶠ n in N, PointedPeriodCover (f a).val (h (a, n)) (V (a, n)) (y (a, n)) (p n)) →
        CoverConclusion N (f a).val (fun n => h (a, n)) (fun n => V (a, n))
          (fun n => y (a, n)) p := by
    filter_upwards [hc, hs, hprefix, hobs] with a hca hsa hpa hoa
    exact periodCoverInner (f a) N (hd a).1 inner.property
      (fun n => h (a, n)) (fun n => c (a, n)) (fun n => u (a, n))
      (fun n => y (a, n)) (fun n => s (a, n)) δ (D a) (B a) (Q a) hnorm.1
      (hca.mono fun _ hn => ⟨hn.1, hn.2.1⟩) hsa hpa hoa
  refine ⟨(eventuallyJoint L N _).mpr (hinner.mono fun _ ha => ha.1), ?_⟩
  intro p hp
  have hpi := (eventuallyJoint L N _).mp hp
  have hcon := (hinner.and hpi).mono fun a ha => ha.1.2 (fun n => p (a, n)) ha.2
  exact ⟨hcon, fun r hr => (eventuallyJoint L N _).mpr (hcon.mono fun _ ha => ha.2.2 r hr)⟩

end YeChenII

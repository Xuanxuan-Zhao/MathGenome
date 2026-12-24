import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.PeriodWeight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Branch
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFlux
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Batteries.Tactic.OpenPrivate

open Set Function Metric Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

namespace YeChenII

open PeriodWeightSpec
open DiskSpec (S disk unitDisk)
open RatdefsSpec (Rat)
open IsolationSpec (physicalPrefix)
open BranchdefsSpec (IsProperAnalyticBoundaryMap)
open GermSpec
open GreenSpec (sphereGreen sphereGreenExtended)
open ChangeSpec (fiberMultiplicity)

open private bordered_extended_symm proper_weight_on_finset from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Branch
open private rat_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential

theorem obstacleDiskParameters : obstacleDiskParameters_type := by
  intro δ ε b hε hsub
  have hb : b ∈ ball (0 : ℂ) δ := hsub (mem_closedBall_self hε.le)
  have hb' : ‖b‖ < δ := mem_ball_zero_iff.mp hb
  have hδ : 0 < δ := (norm_nonneg b).trans_lt hb'
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  let a : ℂ := b / δ
  have ha : a ∈ unitDisk := by
    apply mem_ball_zero_iff.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact (div_lt_iff₀ hδ).mpr (by simpa using hb')
  let g := D12Complex.DiskPhiInv a
  let ψ : ℂ → ℂ := fun z => (δ : ℂ) * g z
  obtain ⟨_, hg, hforward, hback, hleft, hright⟩ :=
    D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  have hψ0 : ψ 0 = b := by
    dsimp [ψ, g, a, D12Complex.DiskPhiInv]
    simp [hδc, mul_comm (δ : ℂ)]
  have hψ : DiskSpec.HolomorphicOn unitDisk ψ :=
    ⟨hg.1, fun z hz => (hg.2 z hz).const_mul (δ : ℂ)⟩
  have hginj : InjOn g unitDisk := (show LeftInvOn (D12Complex.DiskPhi a) g unitDisk from hright).injOn
  have hψinj : InjOn ψ unitDisk := fun z hz w hw he =>
    hginj hz hw (mul_left_cancel₀ hδc he)
  have hmul (v : ℂ) : ‖(δ : ℂ) * v‖ = δ * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hψim : ψ '' unitDisk = disk 0 δ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      apply mem_ball_zero_iff.mpr
      change ‖(δ : ℂ) * g z‖ < δ
      rw [hmul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hback hz)) hδ
    · intro w hw
      have hz : w / (δ : ℂ) ∈ unitDisk := by
        apply mem_ball_zero_iff.mpr
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        exact (div_lt_iff₀ hδ).mpr (by simpa using (mem_ball_zero_iff.mp hw))
      refine ⟨_, hforward hz, ?_⟩
      change (δ : ℂ) * g (D12Complex.DiskPhi a (w / (δ : ℂ))) = w
      rw [show g (D12Complex.DiskPhi a (w / (δ : ℂ))) = _ from hleft hz]
      rw [mul_comm, div_mul_cancel₀ _ hδc]
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hcont : ContinuousAt ψ 0 := (hψ.2 _ h0).continuousAt
  obtain ⟨R, hR, hnear⟩ := Metric.mem_nhds_iff.mp
    (hcont (ball_mem_nhds (ψ 0) hε))
  rw [hψ0] at hnear
  obtain ⟨z, hz, hz0⟩ := (show (0 : ℂ) ∈ ψ '' unitDisk by
    rw [hψim]; exact mem_ball_self hδ)
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine ⟨ψ, (‖z‖ + 1) / 2, min R (1 / 2), by linarith [norm_nonneg z],
    by linarith, lt_min hR (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    hψ, hψinj, hψim, hψ0, ?_, ⟨z, mem_ball_zero_iff.mpr (by linarith), hz0⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ball_subset_closedBall (hnear (ball_subset_ball (min_le_left _ _) hw))

private theorem plane_nonconstant_of_injOn {Y : Type} {U : Set ℂ} {f : ℂ → Y}
    (ho : IsOpen U) (hi : InjOn f U) : ComponentwiseNonconstant U f := by
  intro a ha he
  have h := (ho.connectedComponentIn (x := a)).mem_nhds (mem_connectedComponentIn ha)
  have hnear : ∀ᶠ b in 𝓝[≠] a, b ∈ connectedComponentIn U a :=
    nhdsWithin_le_nhds h
  obtain ⟨b, hb, hba⟩ := (hnear.and self_mem_nhdsWithin).exists
  exact hba (hi (connectedComponentIn_subset _ _ hb) ha (he hb))

private theorem planeSphere_degree_one {U : Set ℂ} {f : ℂ → S}
    (hf : Holomorphic (M := .plane) (N := .sphere) U f)
    (hi : InjOn f U) {x : ℂ} (hx : x ∈ U) : degree (M := .plane) (N := .sphere) f x = 1 := by
  let c := chosenChart .plane x
  let d := chosenChart .sphere (f x)
  let F := coordinateMap (M := .plane) (N := .sphere) c d f
  have ho := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) U f).mp hf).1
  obtain ⟨R, W, u, v, hR, hpos, _, hW, _, _, _, _, hcount, _⟩ :=
    Germs.power_normal_form c d hf (plane_nonconstant_of_injOn ho hi)
      hx (Germs.chart_valid .plane x) (Germs.chart_valid .sphere (f x))
  have hne : ∃ w ∈ ball (chart d (f x)) (R ^ degree (M := .plane) (N := .sphere) f x), w ≠ chart d (f x) := by
    have hn := ball_mem_nhds (chart d (f x)) (pow_pos hR (degree (M := .plane) (N := .sphere) f x))
    have hn' : ∀ᶠ w in 𝓝[≠] (chart d (f x)), w ∈ ball (chart d (f x))
        (R ^ degree (M := .plane) (N := .sphere) f x) := nhdsWithin_le_nhds hn
    exact (hn'.and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwa⟩ := hne
  obtain ⟨hfinite, hcard⟩ := hcount w hw hwa
  have hle : {z ∈ W | F z = w}.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff hfinite).mpr
    intro z z' hz hz'
    have hcoords : (chart d) (f z) = (chart d) (f z') := hz.2.trans hz'.2.symm
    exact hi (hW hz.1).2.1 (hW hz'.1).2.1
      ((chart d).injOn (hW hz.1).2.2 (hW hz'.1).2.2 hcoords)
  change {z ∈ W | F z = w}.ncard = degree (M := .plane) (N := .sphere) f x at hcard
  omega

private theorem disjoint_injective_fiber_bound {ι : Type} [Fintype ι] {φ : ι → ℂ → S}
    (hinj : ∀ i, InjOn (φ i) unitDisk)
    (hdisj : Pairwise fun i j => Disjoint (φ i '' unitDisk) (φ j '' unitDisk)) (p : S) :
    ∑ i, fiberMultiplicity unitDisk (φ i) p ≤ 1 := by
  classical
  have hone (i) : fiberMultiplicity unitDisk (φ i) p ≤ 1 := by
    change ENat.toENNReal (unitDisk ∩ φ i ⁻¹' {p}).encard ≤ 1
    have he : (unitDisk ∩ φ i ⁻¹' {p}).encard ≤ 1 :=
      Set.encard_le_one_iff.mpr fun a b ha hb =>
        hinj i ha.1 hb.1 ((mem_singleton_iff.mp ha.2).trans (mem_singleton_iff.mp hb.2).symm)
    simpa only [Nat.cast_one] using (ENat.toENNReal_le_natCast (n := 1)).mpr he
  have hzero (i) (hi : p ∉ φ i '' unitDisk) :
      fiberMultiplicity unitDisk (φ i) p = 0 := by
    have he : unitDisk ∩ φ i ⁻¹' {p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hi ⟨z, hz.1, hz.2⟩
    simp [ChangeSpec.fiberMultiplicity, he]
  by_cases he : ∃ i, p ∈ φ i '' unitDisk
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single i]
    · exact hone i
    · intro j _ hji
      exact hzero j (fun hj => Set.disjoint_left.mp (hdisj hji) hj hi)
    · simp
  · exact (Finset.sum_eq_zero fun i _ => hzero i (fun hi => he ⟨i, hi⟩)).le.trans zero_le

private theorem iterate_mem_add {d : ℕ} (f : Rat d) (y : S) {i h : ℕ} (hi : i ≤ h) :
    RatdefsSpec.ratIterate f i (RatdefsSpec.ratIterate f (h - i) y) = RatdefsSpec.ratIterate f h y := by
  change f.val^[i] (f.val^[h - i] y) = f.val^[h] y
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]

set_option maxHeartbeats 1200000 in
theorem periodWeight : periodWeight_type := by
  classical
  intro d h f P δ B₀ Dstar E ψ r ρ hd hδ hr hr₁ hρ hρ₁ hP hHh hiso
    hD hcD hγ hreturn hregPos hE hDE hob hψ hψinj hψmap hψsmall hψr
  dsimp only
  let y := P 0
  let V := returnComponent f h y Dstar
  let x := fun i => RatdefsSpec.ratIterate f (h - i) y
  let H := physicalPrefix f.val P
  change IsProperAnalyticBoundaryMap (V h) Dstar (RatdefsSpec.ratIterate f h) ∧
    (∀ i < h, IsProperAnalyticBoundaryMap (V (i + 1)) (V i) f.val) ∧
    (∀ i ≤ h, Disjoint (V i) E) ∧ _
  have hx (i) (hi : i ≤ h) : x i ∈ V i := by
    apply mem_connectedComponentIn
    change RatdefsSpec.ratIterate f i (RatdefsSpec.ratIterate f (h - i) y) ∈ Dstar
    rw [iterate_mem_add f y hi]
    exact hreturn
  have hVsub (i) : V i ⊆ RatdefsSpec.ratIterate f i ⁻¹' Dstar :=
    connectedComponentIn_subset _ _
  have hxnext (i) (hi : i < h) : f.val (x (i + 1)) = x i := by
    change f.val (f.val^[h - (i + 1)] y) = f.val^[h - i] y
    rw [show h - i = (h - (i + 1)) + 1 by omega, Function.iterate_succ_apply']
  have hcritZero (U : Set S) : DegreeDefsSpec.criticalSet U (RatdefsSpec.ratIterate f 0) = ∅ := by
    ext z
    have hdeg : DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f 0) z = 1 := by
      have he := rat_iterate_localDegree f 0 z
      simpa using he
    simp [DegreeDefsSpec.criticalSet, hdeg]
  have hreg (i : ℕ) (hi : i ≤ h) : Disjoint (frontier Dstar)
      (RatdefsSpec.ratIterate f i '' DegreeDefsSpec.criticalSet univ (RatdefsSpec.ratIterate f i)) := by
    cases i with
    | zero => simp [hcritZero]
    | succ i => exact hregPos _ (Nat.succ_pos _) hi
  have hVproper (i) (hi : i ≤ h) :
      IsProperAnalyticBoundaryMap (V i) Dstar (RatdefsSpec.ratIterate f i) := by
    obtain ⟨g, hg⟩ := rat_iterate f i
    have hh : RatdefsSpec.ratIterate f i (x i) ∈ Dstar := hVsub i (hx i hi)
    rw [← hg] at hh
    have hgreg : Disjoint (frontier Dstar) (g.val '' DegreeDefsSpec.criticalSet univ g.val) := by
      rw [hg]
      exact hreg i hi
    have hgmap := AnalyticBoundary.pullback g hD hcD hγ hgreg hh
    rw [hg] at hgmap
    exact hgmap
  have harrow (i) (hi : i < h) : IsProperAnalyticBoundaryMap (V (i + 1)) (V i) f.val := by
    have hh : RatdefsSpec.ratIterate f (i + 1) (x (i + 1)) ∈ Dstar := hVsub _ (hx _ (by omega))
    have hA := AnalyticBoundary.iterate_arrow f hD hcD hγ
      (show 1 ≤ i + 1 by omega) hh (hreg _ (by omega))
      (hreg ((i + 1) - 1) (by omega))
    have hn : RatdefsSpec.ratIterate f 1 (x (i + 1)) = x i := hxnext i hi
    rw [Nat.add_sub_cancel, hn, show RatdefsSpec.ratIterate f 1 = f.val from rfl] at hA
    exact hA
  refine ⟨hVproper h le_rfl, harrow, ?_, ?_⟩
  · intro i _
    exact Set.disjoint_left.mpr fun z hz hzE =>
      Set.disjoint_left.mp hDE (hVsub i hz) (hE.iterate i hzE)
  -- Add the one-step weights at the orbit points by proper composition.
  have htel (n : ℕ) (hn : n ≤ h) :
      BranchdefsSpec.weightedRamification (V n) (RatdefsSpec.ratIterate f n) (x n) =
        ∑ i ∈ Finset.range n, BranchdefsSpec.weightedRamification (V (i + 1)) f.val (x (i + 1)) := by
    induction n with
    | zero =>
      let : IsEmpty (DegreeDefsSpec.criticalSet (V 0) (RatdefsSpec.ratIterate f 0)) :=
        ⟨fun z => by simpa only [hcritZero, Set.mem_empty_iff_false] using z.property⟩
      rw [Finset.range_zero, Finset.sum_empty, BranchdefsSpec.weightedRamification]
      exact finsum_of_isEmpty _
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      rw [show RatdefsSpec.ratIterate f (n + 1) = RatdefsSpec.ratIterate f n ∘ f.val from rfl,
        weightedRamification_comp (harrow n (by omega)) (hVproper n (by omega)) _
          (hx _ hn), hxnext n (by omega), add_comm]
  have hy : x h = y := by simp [x, RatdefsSpec.ratIterate]
  change BranchdefsSpec.weightedRamification (V h) (RatdefsSpec.ratIterate f h) y ≤ _
  rw [← hy, htel h le_rfl]
  obtain ⟨C, hC, hcard⟩ := rat_total_ramification hd f
  let t := (1 + r) / 2
  let K := (t + r) / (t - r) * Real.log (1 / ρ)
  let G (i : ℕ) (c : S) := if c ∈ V (i + 1) then
    sphereGreenExtended (V (i + 1)) (x (i + 1)) c else 0
  let m (c : S) := DegreeDefsSpec.localDegree f.val c - 1
  have hweight (i : ℕ) (hi : i < h) :
      BranchdefsSpec.weightedRamification (V (i + 1)) f.val (x (i + 1)) =
        ∑ c ∈ C, (m c : ℝ≥0∞) * G i c := by
    rw [proper_weight_on_finset (harrow i hi) _
      (s := C.filter (fun c => c ∈ V (i + 1)))
      (fun c hc => Finset.mem_filter.mpr ⟨(hC c).mpr ⟨mem_univ _, hc.2⟩, hc.1⟩)
      (fun c hc => (Finset.mem_filter.mp hc).2), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c ∈ V (i + 1) <;> simp [G, m, BranchdefsSpec.ramificationOrder, hc]
  have hH (j : ℕ) : Holomorphic (M := .plane) (N := .sphere) (disk 0 δ) (H j) := by
    obtain ⟨g, hg⟩ := rat_iterate f j
    have hgj : DiskSpec.SphereHolomorphicOn univ (RatdefsSpec.ratIterate f j) := by
      rw [← hg]
      exact rat_holomorphic g
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hP
      hgj (fun _ _ => mem_univ _)
  have hHinj (j : ℕ) (hj : j ≤ h) : InjOn (H j) (disk 0 δ) := by
    intro z hz w hw he
    apply hHh.2 hz hw
    change H h z = H h w
    change f.val^[j] (P z) = f.val^[j] (P w) at he
    change f.val^[h] (P z) = f.val^[h] (P w)
    rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply, Function.iterate_add_apply]
    exact congrArg (f.val^[h - j]) he
  have hHomit (j : ℕ) (hj : j < h) {z : ℂ} (hz : z ∈ disk 0 δ) :
      H j z ∉ DegreeDefsSpec.criticalSet univ f.val := by
    intro hbad
    have hcomp : f.val ∘ H j = H (j + 1) := by
      funext w
      exact (Function.iterate_succ_apply' f.val j (P w)).symm
    have he := Germs.degree_comp (M := .plane) (N := .sphere) (P := .sphere)
      (hH j) (rat_holomorphic f) (fun _ _ => mem_univ _)
      (plane_nonconstant_of_injOn isOpen_ball (hHinj j hj.le))
      (Proper.sphere_componentwiseNonconstant (rat_data f).2.2) hz
    rw [hcomp, planeSphere_degree_one (hH _) (hHinj _ (by omega)) hz,
      planeSphere_degree_one (hH j) (hHinj j hj.le) hz, one_mul] at he
    exact (Nat.ne_of_gt hbad.2) he.symm
  -- For a fixed pole, only the components containing that pole contribute.
  have hsum (c : S) (hc : c ∈ C) : ∑ i ∈ Finset.range h, G i c ≤ ENNReal.ofReal K := by
    let J := (Finset.range h).filter (fun i => c ∈ V (i + 1))
    have hj (i : J) : i.val < h := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    have hcv (i : J) : c ∈ V (i.val + 1) := (Finset.mem_filter.mp i.property).2
    let j (i : J) := h - (i.val + 1)
    have hjh (i : J) : j i < h := by
      dsimp [j]
      have := hj i
      omega
    let φ (i : J) := H (j i) ∘ ψ
    have hφ (i : J) : Holomorphic (M := .plane) (N := .sphere) unitDisk (φ i) :=
      Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) hψ (hH _) hψmap
    have hφinj (i : J) : InjOn (φ i) unitDisk :=
      (hHinj _ (hjh i).le).comp hψinj hψmap
    have hφdisj : Pairwise fun i k : J => Disjoint (φ i '' unitDisk) (φ k '' unitDisk) := by
      have hji : Injective j := by
        intro i k he
        apply Subtype.ext
        dsimp [j] at he
        have := hj i
        have := hj k
        omega
      have hsub (i : J) : φ i '' unitDisk ⊆
          RatdefsSpec.ratIterate f (j i) '' (P '' disk 0 δ) := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨P (ψ z), ⟨ψ z, hψmap hz, rfl⟩, rfl⟩
      intro i k hik
      rcases lt_or_gt_of_ne (fun he => hik (hji he)) with hlt | hlt
      · exact (hiso.2 _ _ hlt (hjh k)).mono (hsub i) (hsub k)
      · exact (hiso.2 _ _ hlt (hjh i)).symm.mono (hsub i) (hsub k)
    obtain ⟨_, hflux⟩ := commonPoleGreenSum (fun i : J => V (i.val + 1)) c
      (fun i => x (i.val + 1)) φ 1 ρ r hρ hρ₁ hr hr₁
      (fun i => ⟨(harrow _ (hj i)).1.1, (harrow _ (hj i)).1.2.1⟩) hcv
      (fun i => hx _ (by have := hj i; omega)) hφ
      (fun i z hz he => by
        have hc' : φ i z ∈ DegreeDefsSpec.criticalSet univ f.val := by
          rw [show φ i z = c from he]
          exact (hC c).mp hc
        exact hHomit _ (hjh i) (hψmap hz) hc')
      (fun i z hz => planeSphere_degree_one (hφ i) (hφinj i) hz)
      (fun p => by simpa using disjoint_injective_fiber_bound hφinj hφdisj p)
      (fun i => by
        obtain ⟨z, hz, he⟩ := hψr
        exact ⟨z, hz, congrArg (H (j i)) he⟩)
      (fun i => by
        apply Set.disjoint_left.mpr
        rintro _ ⟨z, hz, rfl⟩ hk
        obtain ⟨k, hkv⟩ := mem_iUnion.mp hk
        exact Set.disjoint_left.mp (hob (k.val + 1) (by have := hj k; omega) (j i) (hjh i))
          ⟨H (j i) (ψ z), ⟨ψ z, hψsmall ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ (hVsub (k.val + 1) hkv))
    have hneq (i : J) : x (i.val + 1) ≠ c := by
      intro he
      have h0 : (0 : ℂ) ∈ disk 0 δ := mem_ball_self hδ
      have hxcrit : x (i.val + 1) ∈ DegreeDefsSpec.criticalSet univ f.val := by
        rw [he]
        exact (hC c).mp hc
      exact hHomit (j i) (hjh i) h0 hxcrit
    have hG (i : J) : G i.val c = ENNReal.ofReal (sphereGreen (V (i.val + 1)) c (x (i.val + 1))) := by
      simp only [G, ite_eq_left (hcv i)]
      exact (bordered_extended_symm (harrow _ (hj i)).1
        (hx _ (by have := hj i; omega)) (hcv i)).trans (sphereGreenExtended_of_ne (hneq i))
    calc
      ∑ i ∈ Finset.range h, G i c = ∑ i ∈ J, G i c := by
        apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro i hi hnot
        exact ite_eq_right (fun hm => hnot (Finset.mem_filter.mpr ⟨hi, hm⟩))
      _ = ∑ i : J, G i.val c := Finset.sum_subtype J (fun _ => Iff.rfl) _
      _ = ENNReal.ofReal (∑ i : J, sphereGreen (V (i.val + 1)) c (x (i.val + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => green_nonnegative _ _ _)]
        exact Finset.sum_congr rfl (fun i _ => hG i)
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by simpa [K, t] using hflux)
  change (∑ i ∈ Finset.range h, BranchdefsSpec.weightedRamification (V (i + 1)) f.val (x (i + 1))) ≤
    ((2 * d - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K
  calc
    _ = ∑ i ∈ Finset.range h, ∑ c ∈ C, (m c : ℝ≥0∞) * G i c :=
      Finset.sum_congr rfl (fun i hi => hweight i (Finset.mem_range.mp hi))
    _ = ∑ c ∈ C, (m c : ℝ≥0∞) * ∑ i ∈ Finset.range h, G i c := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ c ∈ C, (m c : ℝ≥0∞) * ENNReal.ofReal K :=
      Finset.sum_le_sum fun c hc => mul_le_mul_right (hsum c hc) _
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact congrArg (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal K) hcard

end YeChenII

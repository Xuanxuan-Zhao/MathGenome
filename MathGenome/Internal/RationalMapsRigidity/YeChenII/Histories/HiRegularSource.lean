import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRegularSource
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLogder

open Set Filter Metric
open D12Complex (finiteCoordinate)
open D12Complex.Mobius

namespace YeChenII

open HiPatchesSpec HiRegularSourceSpec

variable {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
variable {h : HiRescaledSpec.RescaledHistory f u}

private def Clearance (h : HiRescaledSpec.RescaledHistory f u) (V : Set ℂ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ n in LimitSpec.freeFilter u, ∀ z ∈ V, ∀ l : ℕ,
      h.startTime ≤ l → l < (h.levels.history n).length →
      ∀ c : HistorySpec.HistoryCriticalPoint f,
        γ * (h.units n c).val ≤
          DiskSpec.sphericalDist (RatdefsSpec.ratIterate f l (h.sourceChart n z)) c.val

private theorem truncated_mul_bound {A x y : ℝ} (hA : 1 ≤ A) (hxy : x ≤ A * y) :
    min 1 x ≤ A * min 1 y := by
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ A), mul_one]
  exact le_min ((min_le_left ..).trans hA) ((min_le_right ..).trans hxy)

private theorem disk_log_norm_comparison {a : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {b : ℂ → ℂ} (hb : DiskSpec.HolomorphicOn (ball a R) b)
    (hbound : ∀ z ∈ ball a R, b z ≠ 0 ∧ ‖deriv b z / b z‖ ≤ 4 / (R - ‖z - a‖))
    {x y : ℂ} (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
    min 1 ‖b x‖ ≤ Real.exp (8 * Real.log (R / (R - r))) * min 1 ‖b y‖ := by
  have hR := hr.trans hrR
  have hgap := sub_pos.mpr hrR
  let A := Real.exp (8 * Real.log (R / (R - r)))
  have hA : 1 ≤ A := Real.one_le_exp (by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg ((le_div_iff₀ hgap).mpr (by linarith)))
  have hlog (z : ℂ) (hz : z ∈ ball a r) :
      |Real.log ‖b z‖ - Real.log ‖b a‖| ≤ 4 * Real.log (R / (R - r)) := by
    have hnorm : ‖z - a‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    refine (logNorm_radial_distortion b a R hR hb hbound z
      (ball_subset_ball hrR.le hz)).1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hR (sub_pos.mpr (hnorm.trans hrR)))
        (div_le_div_of_nonneg_left hR.le hgap (sub_le_sub_left hnorm.le R)))
      (by norm_num)
  apply truncated_mul_bound hA
  have hx0 := norm_pos_iff.mpr (hbound x (ball_subset_ball hrR.le hx)).1
  have hy0 := norm_pos_iff.mpr (hbound y (ball_subset_ball hrR.le hy)).1
  apply (Real.log_le_log_iff hx0 (mul_pos (Real.exp_pos _) hy0)).mp
  rw [Real.log_mul (Real.exp_ne_zero _) hy0.ne', Real.log_exp]
  linarith [(abs_le.mp (hlog x hx)).2, (abs_le.mp (hlog y hy)).1]

private theorem clearance_regular_disk (hd : 2 ≤ d)
    {B : ℝ} (hB : 0 < B)
    (hunits : ∀ᶠ n in LimitSpec.freeFilter u, ∀ c, (h.units n c).val ≤ B)
    {D : ℂ × ℝ} (hD : IsRescaledRegularDisk h D)
    {x : ℂ} (hx : x ∈ diskInterior D) (hc : Clearance h {x}) :
    Clearance h (diskInterior D) := by
  obtain ⟨hr, R, hrR, _, hreg⟩ := hD
  obtain ⟨pole, M, hM, hcomp⟩ := criticalMobius_uniform_coordinates hd f
  obtain ⟨K, hK, hcomparison⟩ := hcomp B hB
  obtain ⟨γ, hγ, hclear⟩ := hc
  let A := Real.exp (8 * Real.log (R / (R - D.2)))
  let C := K * (A * K)
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hC : 0 < C := mul_pos hK0 (mul_pos (Real.exp_pos _) hK0)
  refine ⟨min 1 γ / C, div_pos (lt_min zero_lt_one hγ) hC, ?_⟩
  filter_upwards [hreg, hunits, hclear] with n ⟨_, _, _, _, _, _, hp⟩ hn hbase
  let N := (h.levels.history n).length
  have hsource : DiskSpec.PlaneSphereUnivalentOn (ball D.1 R) (h.sourceChart n) := by
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, N, RatdefsSpec.ratIterate] using
      (hp N le_rfl).1
  have hfull : DiskSpec.PlaneSphereUnivalentOn (ball D.1 R)
      (RatdefsSpec.ratIterate f N ∘ h.sourceChart n) := by
    simpa only [HiRescaledSpec.RescaledHistory.physicalPrefix, Nat.sub_zero] using
      (hp 0 (Nat.zero_le N)).1
  intro y hy l hlo hlt c
  let s := (h.units n c).val
  have hs : 0 < s := (h.units n c).property
  let p := RatdefsSpec.ratIterate f l ∘ h.sourceChart n
  let b := HiLogderSpec.scaledCriticalPrefix f (h.sourceChart n) l (M c.val) s
  obtain ⟨hpole, _, hmob, hzero, hinfty⟩ := hM c.val c.property
  have hfinite (z : ℂ) (hz : z ∈ diskInterior D) : M c.val (p z) ≠ DiskSpec.sphereInfty := by
    intro he
    have hinj : Function.Injective (M c.val) := by
      obtain ⟨m, hm, heq⟩ := hmob
      rw [heq]
      exact (mobiusMap_bijective m hm).injective
    have hpz : p z = pole c.val := hinj (he.trans hinfty.symm)
    exact (strictPrefix_univalent_omits f (h.sourceChart n) D.1 R N hsource hfull l hlt).2
      z (ball_subset_ball hrR.le hz) (show p z ∈ DegreeDefsSpec.criticalSet univ f.val by
        rw [hpz]
        exact hpole)
  obtain ⟨hb, hbound⟩ := criticalPrefix_logDeriv f (h.sourceChart n) D.1 R N hsource hfull
    l hlt c.val (pole c.val) c.property hpole (M c.val) hmob hzero hinfty s hs
  have hcmp (z : ℂ) (hz : z ∈ diskInterior D) :
      min 1 (DiskSpec.sphericalDist (p z) c.val / s) / K ≤ min 1 ‖b z‖ ∧
      min 1 ‖b z‖ ≤ K * min 1 (DiskSpec.sphericalDist (p z) c.val / s) := by
    simpa [b, HiLogderSpec.scaledCriticalPrefix, p, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using
      hcomparison c.val c.property s hs (hn c) (p z) (hfinite z hz)
  have hstart : min 1 γ ≤ min 1 (DiskSpec.sphericalDist (p x) c.val / s) :=
    min_le_min_left 1 ((le_div_iff₀ hs).mpr (hbase x (mem_singleton x) l hlo hlt c))
  have hxy : min 1 ‖b x‖ ≤ A * min 1 ‖b y‖ :=
    disk_log_norm_comparison hr hrR hb.1 hbound hx hy
  have hfin : min 1 γ ≤
      C * (DiskSpec.sphericalDist (p y) c.val / s) := by
    calc
      min 1 γ ≤ min 1 (DiskSpec.sphericalDist (p x) c.val / s) := hstart
      _ ≤ min 1 ‖b x‖ * K := (div_le_iff₀ hK0).mp (hcmp x hx).1
      _ ≤ (A * min 1 ‖b y‖) * K := mul_le_mul_of_nonneg_right hxy hK0.le
      _ ≤ (A * (K * min 1 (DiskSpec.sphericalDist (p y) c.val / s))) * K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcmp y hy).2 (Real.exp_pos _).le) hK0.le
      _ = C * min 1 (DiskSpec.sphericalDist (p y) c.val / s) := by
        simp only [C, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ C * (DiskSpec.sphericalDist (p y) c.val / s) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
  exact (le_div_iff₀ hs).mp ((div_le_iff₀ hC).mpr (by rw [mul_comm]; exact hfin))

private theorem clearance_chain
    (step : ∀ D, IsRescaledRegularDisk h D → ∀ x ∈ diskInterior D,
      Clearance h {x} → Clearance h (diskInterior D))
    (L : List (ℂ × ℝ)) (hL : ∀ D ∈ L, IsRescaledRegularDisk h D)
    (hchain : L.IsChain diskOverlap)
    (x : ℂ) (hx : Clearance h {x})
    (hhead : ∀ D, L.head? = some D → x ∈ diskInterior D) :
    ∀ D ∈ L, Clearance h (diskInterior D) := by
  induction L generalizing x with
  | nil => simp
  | cons A L ih =>
    have hA := step A (hL A (by simp)) x (hhead A rfl) hx
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hA
    obtain ⟨T, L', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hD)
    have hpair := List.isChain_cons.mp hchain
    obtain ⟨w, hwA, hwT⟩ := hpair.1 T (by simp)
    have hw : Clearance h {w} := by
      obtain ⟨γ, hγ, hγ'⟩ := hA
      refine ⟨γ, hγ, hγ'.mono fun n hn z hz => ?_⟩
      rw [mem_singleton_iff.mp hz]
      exact hn w hwA
    exact ih (fun E hE => hL E (List.mem_cons_of_mem _ hE)) hpair.2 w hw
      (fun E hE => (Option.some.inj hE) ▸ hwT) D hD

private theorem clearance_finset_union {ι : Type*} (I : Finset ι) (V : ι → Set ℂ)
    (hI : ∀ i ∈ I, Clearance h (V i)) : Clearance h (⋃ i ∈ I, V i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Eventually.of_forall (by simp)⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, hae⟩ := hI i (Finset.mem_insert_self ..)
    obtain ⟨b, hb, hbe⟩ := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
    refine ⟨min a b, lt_min ha hb, ?_⟩
    filter_upwards [hae, hbe] with n hna hnb
    intro z hz l hlo hlt c
    rw [Finset.set_biUnion_insert] at hz
    rcases hz with hz | hz
    · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (h.units n c).property.le).trans
        (hna z hz l hlo hlt c)
    · exact (mul_le_mul_of_nonneg_right (min_le_right a b) (h.units n c).property.le).trans
        (hnb z hz l hlo hlt c)

private theorem full_iterate_convergence
    (hF : HiRescaledSpec.HasRescaledPrefixLimit (HiRescaledSpec.RescaledLag.zero h) h.F) :
    LimitSpec.TendstoLocallyUniformlyOn (LimitSpec.freeFilter u) dist
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F := by
  obtain ⟨_, k, hk, hconv⟩ := hF
  have he : ∀ᶠ n in LimitSpec.freeFilter u, k.val n = 0 := Quotient.exact hk
  constructor
  · intro K hK hsub
    filter_upwards [he, hconv.1 K hK hsub] with n hn hKn
    simpa only [hn] using hKn
  · intro K hK hsub ε hε
    filter_upwards [he, hconv.2 K hK hsub ε hε] with n hn hKn
    simpa only [hn] using hKn

theorem rescaledPastClearanceOnCompacts : rescaledPastClearanceOnCompacts_type := by
  intro d f u h hh K hK hsub
  have hdata : HiRescaledSpec.HasRescaledHistory h := hh.elim And.left And.left
  rcases hdata with ⟨_, hcutoffs, ⟨_, _, _, hsource⟩, hkernel, _, htarget, hF, hnc, hpast⟩
  have ht : ∀ᶠ n in LimitSpec.freeFilter u, 0 < h.sourceScale n ∧
      match h.terminal with
      | .positiveScale => 0 < h.r n
      | .smallerScale _ _ _ t _ => 0 < t n := by
    rcases hh with hp | hs
    · obtain ⟨lower, upper, he⟩ := htarget
      filter_upwards [he, hsource] with n hn hs
      simpa only [hp.2.1] using And.intro hs.2 hn.2.2.2.1
    · have he := hs.2
      cases hterm : h.terminal with
      | positiveScale => simp [hterm] at he
      | smallerScale coord phase y t start =>
        simp only [hterm] at he ⊢
        filter_upwards [hsource, he.2.1] with n hs htn
        exact ⟨hs.2, htn.2.2⟩
  have hpatch : HasRescaledPatchConvergence h := ⟨hkernel, ht, full_iterate_convergence hF⟩
  obtain ⟨B, hB, he⟩ := hcutoffs
  have hunits := he.mono fun _ hn => hn.1
  have hd : 2 ≤ d := (h.levels.history 0).admissible.1
  obtain ⟨x, hxB, hxF, γ, hγ, hγe⟩ := hpast
  have hx : Clearance h {x} :=
    ⟨γ, hγ, hγe.mono fun n hn z hz => (mem_singleton_iff.mp hz).symm ▸ hn⟩
  obtain ⟨C, hC, hcover⟩ := rescaledRegularDiskChains hpatch hnc x ⟨hxB, hxF⟩ K hK hsub
  have hC' (c : List (ℂ × ℝ) × (ℂ × ℝ)) (hc : c ∈ C) :
      Clearance h (diskInterior c.2) := by
    obtain ⟨hdisks, hchain, D, hhead, hxD⟩ := hC c hc
    exact clearance_chain (fun _ hD _ hz => clearance_regular_disk hd hB hunits hD hz)
      (c.1 ++ [c.2]) hdisks hchain x hx
      (fun E hE => Option.some.inj (hhead.symm.trans hE) ▸ hxD) c.2 (by simp)
  obtain ⟨δ, hδ, hδe⟩ := clearance_finset_union C (fun c => diskInterior c.2) hC'
  exact ⟨δ, hδ, hδe.mono fun n hn z hz => hn z (hcover hz)⟩

end YeChenII

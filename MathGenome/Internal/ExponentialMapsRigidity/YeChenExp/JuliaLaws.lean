import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaLaws
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open D12Complex Function Set Filter Metric
open D12Complex.SphericalCompleteness
open scoped Topology

namespace YeChenExp

private theorem disk_domain {w : ℂ} {r : ℝ} (hr : 0 < r) : IsDomain (disk w r) :=
  ⟨⟨w, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩

private theorem iterate_holo (c : ℂ) (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    HolomorphicOn U (f c)^[n] :=
  ⟨hU, fun z _ => (hasDerivAt_iterate c n z).differentiableAt⟩

private theorem normal_seq_iff {U : Set ℂ} {g : ℕ → ℂ → ℂ}
    (hU : IsDomain U) (hg : ∀ n, HolomorphicOn U (g n)) :
    NormalOn U (range g) ↔ ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalLineElement (g n z) (deriv (g n) z) ≤ M := by
  have hh : ∀ h ∈ range g, HolomorphicOn U h := by
    rintro _ ⟨n, rfl⟩
    exact hg n
  simpa only [forall_mem_range] using normal_iff_sphericalDeriv_bounded U _ hU hh

private theorem normal_iterates {c : ℂ} {U : Set ℂ} :
    NormalOn U (range fun n : ℕ => (f c)^[n]) ↔ SphericallyNormal U (iterateFamily c) := by
  change SphericallyNormal U ((fun g : ℂ → ℂ => sphereFinite ∘ g) '' _) ↔ _
  rw [← range_comp]
  rfl

private theorem normal_tail_iff {c : ℂ} {U : Set ℂ} (hU : IsDomain U) :
    NormalOn U (range fun n : ℕ => (f c)^[n + 1]) ↔
      NormalOn U (range fun n : ℕ => (f c)^[n]) := by
  rw [normal_seq_iff hU (fun n => iterate_holo c U hU.2.1 (n + 1)),
    normal_seq_iff hU (iterate_holo c U hU.2.1)]
  constructor
  · intro h K hK hKU
    obtain ⟨M, hM⟩ := h K hK hKU
    refine ⟨max M 1, ?_⟩
    intro n z hz
    cases n with
    | zero =>
        apply le_trans _ (le_max_right M 1)
        change sphericalLineElement z (deriv id z) ≤ 1
        rw [(hasDerivAt_id z).deriv]
        change ‖(1 : ℂ)‖ / (1 + ‖z‖ ^ 2) ≤ 1
        rw [norm_one, div_le_iff₀ (by positivity)]
        linarith [sq_nonneg ‖z‖]
    | succ n => exact (hM n z hz).trans (le_max_left M 1)
  · intro h K hK hKU
    obtain ⟨M, hM⟩ := h K hK hKU
    exact ⟨M, fun n => hM (n + 1)⟩

private theorem normal_comp {U V : Set ℂ} {a b : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hU : IsDomain U) (hV : IsDomain V)
    (ha : ∀ n, HolomorphicOn U (a n)) (hb : ∀ n, HolomorphicOn V (b n))
    (hmap : MapsTo g V U) (hg : ContDiffOn ℂ 1 g V)
    (heq : ∀ n, EqOn (b n) (a n ∘ g) V)
    (hn : NormalOn U (range a)) : NormalOn V (range b) := by
  rw [normal_seq_iff hU ha] at hn
  rw [normal_seq_iff hV hb]
  intro K hK hKV
  obtain ⟨M, hM⟩ := hn (g '' K) (hK.image_of_continuousOn (hg.continuousOn.mono hKV))
    (image_subset_iff.mpr fun _ hz => hmap (hKV hz))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_deriv_of_isOpen hV.2.1 le_rfl).mono hKV)
  refine ⟨max M 0 * max B 0, fun n z hz => ?_⟩
  have hzV := hKV hz
  have hgd : DifferentiableAt ℂ g z :=
    ((hg z hzV).contDiffAt (hV.2.1.mem_nhds hzV)).differentiableAt (by norm_num)
  have hda := (ha n).2 (g z) (hmap hzV)
  have dh : deriv (b n) z = deriv (a n) (g z) * deriv g z :=
    ((heq n).eventuallyEq_of_mem (hV.2.1.mem_nhds hzV)).deriv_eq.trans
      (hda.hasDerivAt.comp z hgd.hasDerivAt).deriv
  have hbound := hM n (g z) (mem_image_of_mem g hz)
  rw [heq n hzV, dh]
  change ‖deriv (a n) (g z) * deriv g z‖ / (1 + ‖a n (g z)‖ ^ 2) ≤ _
  rw [norm_mul, mul_comm ‖deriv (a n) (g z)‖, mul_div_assoc]
  exact mul_le_mul (le_max_of_le_left (hB z hz)) (le_max_of_le_left hbound)
    (by unfold sphericalLineElement Specs.YeChenExp.Base.sphericalLineElement; positivity)
    (le_max_right B 0) |>.trans_eq (mul_comm _ _)

theorem fatou_isOpen : Specs.YeChenExp.JuliaLaws.fatou_isOpen_type := by
  intro c
  apply Metric.isOpen_iff.mpr
  rintro z ⟨w, r, hz, hn⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ball : IsOpen (disk w r)) z hz
  exact ⟨δ, hδ, fun y hy => ⟨w, r, hsub hy, hn⟩⟩

theorem julia_isClosed : Specs.YeChenExp.JuliaLaws.julia_isClosed_type := by
  intro c
  exact (fatou_isOpen c).isClosed_compl

theorem preimage_fatou : Specs.YeChenExp.JuliaLaws.preimage_fatou_type := by
  intro c hc
  ext z
  change f c z ∈ Fatou c ↔ z ∈ Fatou c
  constructor
  · rintro ⟨w, r, hz, hn⟩
    have hr : 0 < r := dist_nonneg.trans_lt hz
    have hexp : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    have hf : ContDiff ℂ 1 (f c) := contDiff_const.mul hexp
    have hopen : IsOpen (f c ⁻¹' disk w r) := isOpen_ball.preimage hf.continuous
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen z hz
    refine ⟨z, δ, mem_ball_self hδ, normal_iterates.mp ((normal_tail_iff (disk_domain hδ)).mp ?_)⟩
    exact normal_comp (disk_domain hr) (disk_domain hδ)
      (iterate_holo c _ isOpen_ball) (fun n => iterate_holo c _ isOpen_ball (n + 1))
      (fun _ hy => hsub hy) hf.contDiffOn (fun n x _ => iterate_succ_apply (f c) n x)
      (normal_iterates.mpr hn)
  · rintro ⟨w, r, hz, hn⟩
    have hr : 0 < r := dist_nonneg.trans_lt hz
    have hne := f_ne_zero hc z
    let g : ℂ → ℂ := fun y => z + Complex.log (y / f c z)
    have hgz : g (f c z) = z := by simp [g, hne]
    have hslit : f c z / f c z ∈ Complex.slitPlane := by
      rw [div_self hne]
      exact Complex.one_mem_slitPlane
    have hg (y : ℂ) (hy : y / f c z ∈ Complex.slitPlane) : ContDiffAt ℂ 1 g y := by
      have hlog : ContDiffAt ℂ 1 Complex.log (y / f c z) := Complex.contDiffAt_log hy
      have hdiv : ContDiffAt ℂ 1 (fun t : ℂ => t / f c z) y := contDiffAt_id.div_const _
      have hcomp : ContDiffAt ℂ 1 (fun t : ℂ => Complex.log (t / f c z)) y :=
        ContDiffAt.comp (g := Complex.log) y hlog hdiv
      exact contDiffAt_const.add hcomp
    have hquot : Continuous fun y : ℂ => y / f c z := continuous_id.div_const _
    have hnear : {y : ℂ | y / f c z ∈ Complex.slitPlane} ∈ 𝓝 (f c z) :=
      (Complex.isOpen_slitPlane.preimage hquot).mem_nhds hslit
    have hgmem : g (f c z) ∈ disk w r := by rwa [hgz]
    have hgnear : g ⁻¹' disk w r ∈ 𝓝 (f c z) :=
      (hg _ hslit).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hgmem)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hnear hgnear)
    refine ⟨f c z, δ, mem_ball_self hδ, normal_iterates.mp ?_⟩
    refine normal_comp (disk_domain hr) (disk_domain hδ)
      (fun n => iterate_holo c _ isOpen_ball (n + 1)) (iterate_holo c _ isOpen_ball)
      (fun _ hy => (hsub hy).2) (fun y hy => (hg y (hsub hy).1).contDiffWithinAt)
      (fun n y hy => ?_) ((normal_tail_iff (disk_domain hr)).mpr (normal_iterates.mpr hn))
    have hfg : f c (g y) = y := by
      change c * Complex.exp (z + Complex.log (y / f c z)) = y
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hsub hy).1),
        ← mul_assoc]
      change f c z * (y / f c z) = y
      field_simp
    rw [comp_apply, iterate_succ_apply, hfg]

theorem preimage_julia : Specs.YeChenExp.JuliaLaws.preimage_julia_type := by
  intro c hc
  change f c ⁻¹' (Fatou c)ᶜ = (Fatou c)ᶜ
  rw [preimage_compl]
  exact congrArg Set.compl (preimage_fatou c hc)

theorem normal_on_fatouComponent : Specs.YeChenExp.JuliaLaws.normal_on_fatouComponent_type := by
  intro c z hz
  let U := fatouComponent c z
  have hU : IsDomain U :=
    ⟨⟨z, mem_connectedComponentIn hz⟩, (fatou_isOpen c).connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
  have itHol : ∀ g ∈ range (fun n : ℕ => (f c)^[n]), HolomorphicOn U g := by
    rintro _ ⟨n, rfl⟩
    exact iterate_holo c U hU.2.1 n
  apply normal_iterates.mp
  apply (normal_iff_locally_normal U _ hU itHol).mpr
  intro x hx
  obtain ⟨w, r, hx', hn⟩ := connectedComponentIn_subset (Fatou c) z hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hU.2.1.inter isOpen_ball) x ⟨hx, hx'⟩
  refine ⟨δ, hδ, fun y hy => (hsub hy).1, ?_⟩
  have hr : 0 < r := (dist_nonneg (x := x) (y := w)).trans_lt hx'
  apply (normal_seq_iff (disk_domain hδ) (iterate_holo c _ isOpen_ball)).mpr
  intro K hK hKV
  exact (normal_seq_iff (disk_domain hr) (iterate_holo c _ isOpen_ball)).mp
    (normal_iterates.mpr hn) K hK (fun y hy => (hsub (hKV hy)).2)

theorem repelling_mem_julia : Specs.YeChenExp.JuliaLaws.repelling_mem_julia_type := by
  intro c _ p z hp
  change z ∉ Fatou c
  rintro ⟨w, r, hz, hn⟩
  have hr : 0 < r := dist_nonneg.trans_lt hz
  obtain ⟨M, hM⟩ := (normal_seq_iff (disk_domain hr) (iterate_holo c _ isOpen_ball)).mp
    (normal_iterates.mpr hn) {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M * (1 + ‖z‖ ^ 2)) hp.2
  have hfix : IsFixedPt ((f c)^[p]) z := hp.1.2
  have hper : (f c)^[p * k] z = z := by
    rw [iterate_mul]
    exact hfix.iterate k
  have hbound := hM (p * k) z (mem_singleton z)
  rw [hper] at hbound
  change ‖multiplier c (p * k) z‖ / (1 + ‖z‖ ^ 2) ≤ M at hbound
  rw [multiplier_mul_period hp.1, norm_pow, div_le_iff₀ (by positivity)] at hbound
  exact (not_lt_of_ge hbound) hk

theorem forward_images_disk_eq_punctured :
    Specs.YeChenExp.JuliaLaws.forward_images_disk_eq_punctured_type := by
  intro c hc w r hmeet
  obtain ⟨z, hz, hzJ⟩ := hmeet
  have hr : 0 < r := dist_nonneg.trans_lt hz
  apply Subset.antisymm
  · intro y hy
    obtain ⟨n, x, _, rfl⟩ := mem_iUnion.mp hy
    exact iterate_ne_zero hc (Nat.succ_pos n) x
  · intro y hy
    by_contra hmiss
    have homit : ∀ g ∈ range (fun n : ℕ => (f c)^[n + 1]), ∀ x ∈ disk w r,
        g x ≠ 0 ∧ g x ≠ y := by
      rintro _ ⟨n, rfl⟩ x hx
      exact ⟨iterate_ne_zero hc (Nat.succ_pos n) x, fun heq =>
        hmiss (mem_iUnion.mpr ⟨n, x, hx, heq⟩)⟩
    have htail := normal_of_omits_two (disk w r) _ 0 y (disk_domain hr) (Ne.symm hy)
      (by rintro _ ⟨n, rfl⟩; exact iterate_holo c _ isOpen_ball (n + 1)) homit
    exact hzJ ⟨w, r, hz, normal_iterates.mp ((normal_tail_iff (disk_domain hr)).mp htail)⟩

end YeChenExp

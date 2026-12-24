import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTubeCutoff
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageLimits
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Analysis.Complex.Schwarz
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace YeChenExp

private theorem cutoff_avoids_compact (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKB : Disjoint K (closedSingularSet c U r))
    (δ : Specs.YeChenExp.MSingularSet.PositiveRational) :
    ∀ᶠ n in freeFilter U,
      ∀ j, 1 ≤ j → j ≤ Specs.YeChenExp.MRescale.cutoffTime c r (δ.1 : ℝ) n →
        rescaledOrbit c r (fun _ => j) n ∉ K := by
  let N := Specs.YeChenExp.MRescale.cutoffTime c r (δ.1 : ℝ)
  let L := D12Complex.sphereFinite '' K
  have hL : IsClosed L := (hK.image OnePoint.continuous_coe).isClosed
  have hsub : cutoffSingularSet c U r (δ.1 : ℝ) ⊆ closedSingularSet c U r := by
    intro z hz
    apply subset_closure
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨δ, hz⟩)
  have havoid : (singularOrbitLimit c U r N : Set Sphere) ⊆ Lᶜ := by
    rintro w hw ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp hKB hz (hsub hw)
  have he := (tendsto_singularOrbitCompacts c U r N).eventually_mem
    ((NonemptyCompacts.isOpen_subsets_of_isOpen hL.isOpen_compl).mem_nhds havoid)
  filter_upwards [he] with n hn j hj₁ hj₂ hjK
  exact hn (show D12Complex.sphereFinite (rescaledOrbit c r (fun _ => j) n) ∈
      singularOrbitCompacts c r N n from
    Set.mem_insert_of_mem _ ⟨j, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩, rfl⟩)
    ⟨_, hjK, rfl⟩

private theorem slow_tube_cutoff
    (hslow : Specs.YeChenExp.MCutoffBound.slow_cutoff_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {K : Set ℂ}
    (hc : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ)
    (hr : IsScale U r) (hK : IsCompact K) (hKB : Disjoint K (closedSingularSet c U r)) :
    ∃ δ : ℕ → Specs.YeChenExp.MSingularSet.PositiveRational,
      Tendsto (fun n => ((δ n).1 : ℝ)) (freeFilter U) (𝓝 0) ∧
      let N := fun n => Specs.YeChenExp.MRescale.cutoffTime c r ((δ n).1 : ℝ) n
      (∀ᶠ n in freeFilter U, 1 ≤ N n ∧
        ∀ j, 1 ≤ j → j ≤ N n → rescaledOrbit c r (fun _ => j) n ∉ K) ∧
      Tendsto (fun n => (Specs.YeChenExp.Exp.b c (N n)).toReal / r n)
        (freeFilter U) (𝓝 0) := by
  let d (k : ℕ) : Specs.YeChenExp.MSingularSet.PositiveRational :=
    ⟨1 / ((k : ℚ) + 1), by positivity⟩
  have hd : ∀ k, ((d k).1 : ℝ) = 1 / ((k : ℝ) + 1) := by
    intro k
    simp [d]
  have ht : Tendsto (fun k => ((d k).1 : ℝ)) atTop (𝓝 0) := by
    simp_rw [hd]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let P (k _ n : ℕ) := ∀ j, 1 ≤ j →
    j ≤ Specs.YeChenExp.MRescale.cutoffTime c r ((d k).1 : ℝ) n →
      rescaledOrbit c r (fun _ => j) n ∉ K
  obtain ⟨A, C, -, -, h⟩ := hslow c μ Γ hc hΓ
  obtain ⟨k, hk, htests, hratio⟩ :=
    h U r hr (fun k => ((d k).1 : ℝ)) (fun k => by rw [hd]; positivity) ht P
      (fun k _ _ => cutoff_avoids_compact c U r K hK hKB (d k))
  refine ⟨d ∘ k, ht.comp hk, ?_, hratio⟩
  exact htests.mono fun n hn => ⟨hn.1, hn.2.2.2 0 (Nat.zero_le _)⟩

open Metric
open D12Complex.HalfplaneAutomorphisms (pair_comp)
open private deriv_eq_of_eqOn_open zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

private def rotateHistory (H : SourceDiskData) (phase : ℕ → ℕ → ℂ) : SourceDiskData :=
  { H with
    chart := fun n i z => H.chart n i (phase n i * z)
    invChart := fun n i w => (phase n i)⁻¹ * H.invChart n i w }

private theorem rotate_lag_pair {c x p : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {χ φ : ℂ → ℂ} (h : IsLagRiemannPair c Γ x q m i χ φ) (hp : ‖p‖ = 1) :
    IsLagRiemannPair c Γ x q m i (fun z => χ (p * z)) (fun z => p⁻¹ * φ z) := by
  have hne : p ≠ 0 := by intro he; simp [he] at hp
  have h₁ := D12Complex.Schwarz.rotation_converse p hp
  have h₂ := D12Complex.Schwarz.rotation_converse p⁻¹ (by rw [norm_inv, hp, inv_one])
  have hrot : D12Complex.BiholomorphicPair unitDisk unitDisk
      (fun z => p * z) (fun z => p⁻¹ * z) :=
    ⟨h₁.1, h₂.1, h₁.2.1, h₂.2.1,
      fun z _ => by change p⁻¹ * (p * z) = z; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul],
      fun z _ => by change p * (p⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]⟩
  exact ⟨pair_comp hrot h.1, by simpa only [Function.comp_apply, mul_zero] using h.2⟩

private theorem transition_successor {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n i : ℕ} (hi : i < H.q n)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    deriv (sourceTransition c H n i) 0 =
      deriv (lagTransition c (i+1) i (H.chart n (i+1)) (H.invChart n i)) 0 *
      deriv (sourceTransition c H n (i+1)) 0 := by
  let ψ := sourceTransition c H n (i+1)
  let step := lagTransition c (i+1) i (H.chart n (i+1)) (H.invChart n i)
  have hj := Nat.succ_le_of_lt hi
  have ⟨hψ, _, hψ0⟩ := sourceTransition_on_disk c Γ m H n (i+1) hj ha (hp _ le_rfl) (hp _ hj)
  have hstep : DifferentiableAt ℂ step 0 := by
    have hF : Differentiable ℂ (f c)^[i+1-i] :=
      (Complex.differentiable_exp.const_mul c : Differentiable ℂ (f c)).iterate _
    have hmaps := lagPiece_mapsTo_iterate (c := c) (Γ := Γ) (x := H.x n)
      (m := m) (q := H.q n) (i := i) (j := i+1) ha (by omega) hj
    exact ((hp i hi.le).1.2.1.2 _ (hmaps ((hp _ hj).1.2.2.1 zero_mem_unitDisk))).comp 0
      ((hF _).comp 0 ((hp _ hj).1.1.2 _ zero_mem_unitDisk))
  have he : EqOn (sourceTransition c H n i) (step ∘ ψ) unitDisk := by
    intro z hz
    have hmaps := lagPiece_mapsTo_iterate (c := c) (Γ := Γ) (x := H.x n)
      (m := m) (q := H.q n) (i := i+1) (j := H.q n) ha hj le_rfl
    have hinv := (hp _ hj).1.2.2.2.2.2 (hmaps ((hp _ le_rfl).1.2.2.1 hz))
    change H.invChart n i ((f c)^[H.q n-i] (H.chart n (H.q n) z)) =
      H.invChart n i ((f c)^[i+1-i] (H.chart n (i+1)
        (H.invChart n (i+1) ((f c)^[H.q n-(i+1)] (H.chart n (H.q n) z)))))
    rw [hinv, ← iterate_add_apply, show i+1-i+(H.q n-(i+1)) = H.q n-i by omega]
  rw [deriv_eq_of_eqOn_open Metric.isOpen_ball zero_mem_unitDisk he,
    deriv_comp 0 (hψ0.symm ▸ hstep) (hψ.2 _ zero_mem_unitDisk), hψ0]

private theorem transition_norm_prod {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n : ℕ}
    (hΓ : PuzzleBoundary c Γ)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    ∀ i ≤ H.q n, ‖deriv (sourceTransition c H n i) 0‖ =
      ∏ j ∈ Finset.Ico i (H.q n), B (lagHeight c Γ (H.x n) (H.q n) m j).toReal := by
  let q := H.q n
  have hq : EqOn (sourceTransition c H n q) id unitDisk := by
    intro z hz
    change H.invChart n q ((f c)^[q-q] (H.chart n q z)) = z
    simpa only [Nat.sub_self, iterate_zero, id_eq] using (hp q le_rfl).1.2.2.2.2.1 hz
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [deriv_eq_of_eqOn_open Metric.isOpen_ball zero_mem_unitDisk hq, deriv_id,
      Finset.Ico_self, Finset.prod_empty, norm_one]
  | of_succ i hi ih =>
    let step := lagTransition c (i+1) i (H.chart n (i+1)) (H.invChart n i)
    have h := lagStep_factor hΓ ha hi (hp _ hi) (hp _ hi.le)
    have hz := lagTransition_zero c Γ (H.x n) q m (i+1) i _ _ _ _
      (by omega) hi (hp _ hi) (hp _ hi.le)
    have hdisk : Specs.YeChenExp.Geometry.hyperbolicDensity unitDisk 0 = (2 : ℝ) := by
      have hd := density_disk zero_mem_unitDisk
      norm_num at hd
      exact hd
    have hstep : ‖deriv step 0‖ = B (lagHeight c Γ (H.x n) q m i).toReal := by
      have he := h.1.trans h.2
      change Specs.YeChenExp.CLossDef.hyperbolicDeriv unitDisk unitDisk step 0 = _ at he
      unfold Specs.YeChenExp.CLossDef.hyperbolicDeriv at he
      rw [show step 0 = 0 from hz, hdisk, mul_div_cancel_right₀ _ (by norm_num)] at he
      exact he
    rw [transition_successor hi ha hp, norm_mul, hstep, ih,
      Finset.prod_eq_prod_Ico_succ_bot hi]

private theorem transition_norm_pos {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n i : ℕ} (hΓ : PuzzleBoundary c Γ)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) (hi : i ≤ H.q n) :
    0 < ‖deriv (sourceTransition c H n i) 0‖ := by
  rw [transition_norm_prod hΓ ha hp i hi]
  apply Finset.prod_pos
  intro j _
  let t := (lagHeight c Γ (H.x n) (H.q n) m j).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  change 0 < (if t = 0 then 1 else t / Real.sinh t)
  split
  · exact zero_lt_one
  · exact div_pos (lt_of_le_of_ne ht (Ne.symm ‹t ≠ 0›))
      (Real.sinh_pos_iff.mpr (lt_of_le_of_ne ht (Ne.symm ‹t ≠ 0›)))

private theorem transition_width_ratio {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n i : ℕ} (hΓ : PuzzleBoundary c Γ)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) (hi₁ : 1 ≤ i) (hi : i ≤ H.q n)
    (hw : Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) ≠ 0) :
    ‖deriv (sourceTransition c H n i) 0‖ =
      Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) /
      Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m i := by
  let b j := B (lagHeight c Γ (H.x n) (H.q n) m j).toReal
  let u := (lagHeight c Γ (H.x n) (H.q n) m 0).toReal
  rw [transition_norm_prod hΓ ha hp i hi]
  change (∏ j ∈ Finset.Ico i (H.q n), b j) =
    (u * ∏ j ∈ Finset.Ico 1 (H.q n), b j) / (u * ∏ j ∈ Finset.Ico 1 i, b j)
  have he := Finset.prod_Ico_consecutive b hi₁ hi
  change u * (∏ j ∈ Finset.Ico 1 (H.q n), b j) ≠ 0 at hw
  rw [← he, ← mul_assoc] at hw ⊢
  exact (mul_div_cancel_left₀ _ (left_ne_zero_of_mul hw)).symm

private def transitionPhase (c : ℂ) (H : SourceDiskData) (n i : ℕ) : ℂ :=
  let d := deriv (sourceTransition c H n i) 0
  if i = H.q n ∨ d = 0 then 1 else d / (‖d‖ : ℂ)

private theorem transitionPhase_norm (c : ℂ) (H : SourceDiskData) (n i : ℕ) :
    ‖transitionPhase c H n i‖ = 1 := by
  simp only [transitionPhase]
  split
  · exact norm_one
  · rename_i h
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (not_or.mp h).2)]

private theorem transitionPhase_top (c : ℂ) (H : SourceDiskData) (n : ℕ) :
    transitionPhase c H n (H.q n) = 1 := by simp [transitionPhase]

private theorem rotated_transition_deriv {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n i : ℕ} (hΓ : PuzzleBoundary c Γ)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) (hi : i ≤ H.q n) :
    deriv (sourceTransition c (rotateHistory H (transitionPhase c H)) n i) 0 =
      (‖deriv (sourceTransition c H n i) 0‖ : ℂ) := by
  let d := deriv (sourceTransition c H n i) 0
  have hd : d ≠ 0 := norm_ne_zero_iff.mp (transition_norm_pos hΓ ha hp hi).ne'
  have hχ : (sourceTransition c (rotateHistory H (transitionPhase c H)) n i) =
      fun z => (transitionPhase c H n i)⁻¹ * sourceTransition c H n i z := by
    funext z
    change (transitionPhase c H n i)⁻¹ * H.invChart n i
      ((f c)^[H.q n-i] (H.chart n (H.q n) (transitionPhase c H n (H.q n) * z))) = _
    rw [transitionPhase_top, one_mul]
    rfl
  have h := (sourceTransition_on_disk c Γ m H n i hi ha (hp _ le_rfl) (hp _ hi)).1.2
    0 zero_mem_unitDisk
  rw [hχ, (h.hasDerivAt.const_mul _).deriv]
  change (transitionPhase c H n i)⁻¹ * d = (‖d‖ : ℂ)
  by_cases he : i = H.q n
  · subst i
    have hq : EqOn (sourceTransition c H n (H.q n)) id unitDisk := by
      intro z hz
      change H.invChart n (H.q n) ((f c)^[H.q n-H.q n] (H.chart n (H.q n) z)) = z
      simpa only [Nat.sub_self, iterate_zero, id_eq] using (hp _ le_rfl).1.2.2.2.2.1 hz
    dsimp only [d]
    rw [transitionPhase_top, deriv_eq_of_eqOn_open Metric.isOpen_ball zero_mem_unitDisk hq,
      deriv_id, inv_one, norm_one, Complex.ofReal_one, one_mul]
  · have hphase : transitionPhase c H n i = d / (‖d‖ : ℂ) := ite_eq_right (not_or.mpr ⟨he, hd⟩)
    rw [hphase, inv_div, div_mul_cancel₀ _ hd]


open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

private theorem sphere_tendsto_of_chordal {l : Filter ℕ} {p : ℕ → Sphere} {w : Sphere}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, chordal w (p n) < ε) :
    Tendsto p l (𝓝 w) := by
  let : MetricSpace Sphere := sphereMetric
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rwa [dist_comm, sphere_dist]

private theorem terminal_euclidean_limit
    (himages : Specs.YeChenExp.MImageLimits.source_image_limits_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hH : IsSourceDiskHistory c μ Γ U r m H) (hcap : SourceCapHypotheses c Γ U r m H G₀) :
    TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀ (freeFilter U) unitDisk ∧
      D12Complex.HolomorphicOn unitDisk G₀ := by
  obtain ⟨F, hF, hhol, _⟩ := (himages c μ Γ U r m H hH).1
  let : (freeFilter U).NeBot := U.1.neBot
  have he : EqOn F G₀ unitDisk := by
    intro z hz
    apply OnePoint.coe_injective
    refine tendsto_nhds_unique (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (hF.tendsto_at hz)) (sphere_tendsto_of_chordal ?_)
    intro ε hε
    exact (hcap.2.1.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
      fun n hn => hn z (mem_singleton z)
  refine ⟨hF.congr_right he, hhol.1, fun z hz => ?_⟩
  apply (hhol.2 z hz).congr_of_eventuallyEq
  exact (show F =ᶠ[𝓝 z] G₀ from mem_of_superset (hhol.1.mem_nhds hz) he).symm

private theorem disk_maps_tendsto_id (U : FreeUltrafilter) (ψ : ℕ → ℂ → ℂ)
    (hψ : ∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn unitDisk (ψ n) ∧
      MapsTo (ψ n) unitDisk unitDisk ∧ ψ n 0 = 0)
    (hd : Tendsto (fun n => deriv (ψ n) 0) (freeFilter U) (𝓝 1)) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk ψ id := by
  let : (freeFilter U).NeBot := U.1.neBot
  have hD : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, zero_mem_unitDisk⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  obtain ⟨S, hS⟩ := spherical_ultralimit_of_bounded U (fun _ => unitDisk) unitDisk ψ hD
    (hψ.mono fun _ h => h.1) (fun K _ hKD => ⟨1, hψ.mono fun _ h =>
      ⟨hKD, fun z hz => (mem_ball_zero_iff.mp (h.2.1 (hKD hz))).le⟩⟩)
  have hS0 : S 0 = D12Complex.sphereFinite 0 := by
    refine tendsto_nhds_unique (sphere_tendsto_of_chordal ?_)
      (tendsto_const_nhds.congr' (hψ.mono fun n hn => congrArg D12Complex.sphereFinite hn.2.2.symm))
    intro ε hε
    exact ((hS {0} isCompact_singleton (singleton_subset_iff.mpr zero_mem_unitDisk)).2 ε hε).mono
      fun n hn => hn 0 (mem_singleton 0)
  obtain ⟨_, hc⟩ | hinfty := finite_spherical_ultralimit U (fun _ => unitDisk) unitDisk ψ S hD
    (hψ.mono fun _ h => h.1) hS
  · let g := D12Complex.scalarFinitePart S
    have hpoint (z : ℂ) (hz : z ∈ unitDisk) : Tendsto (fun n => ψ n z)
        (freeFilter U) (𝓝 (g z)) :=
      (hc.2.2 (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)).2.tendsto_at
        (mem_singleton z)
    have hg0 : g 0 = 0 := tendsto_nhds_unique (hpoint 0 zero_mem_unitDisk)
      (tendsto_const_nhds.congr' (hψ.mono fun n hn => hn.2.2.symm))
    have hgm : MapsTo g unitDisk unitDisk := by
      intro z hz
      apply mem_ball_zero_iff.mpr
      refine (isClosed_Iic.mem_of_tendsto ((continuous_norm.tendsto (g z)).comp (hpoint z hz)) ?_).trans_lt
        (mem_ball_zero_iff.mp hz)
      filter_upwards [hψ] with n hn
      exact D12Complex.Schwarz.norm_le_norm (ψ n) hn.1 hn.2.1 hn.2.2 z hz
    have hder := (iteratedDeriv_compactConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      ψ g hc 1 (isCompact_singleton (x := (0 : ℂ)))
      (singleton_subset_iff.mpr zero_mem_unitDisk)).2.tendsto_at (mem_singleton (0 : ℂ))
    simp only [iteratedDeriv_one] at hder
    have hdg : deriv g 0 = 1 := tendsto_nhds_unique hder hd
    have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
      (f := g) (c := 0) (R₁ := 1) (R₂ := 1) (z₀ := 0)
      (fun z hz => (hc.1.2 z hz).differentiableWithinAt)
      (fun z hz => by rw [hg0]; exact ball_subset_closedBall (hgm hz))
      zero_mem_unitDisk (by simp [dslope_same, hdg])
    have hid : EqOn g id unitDisk := fun z hz => by
      simpa [hg0, dslope_same, hdg] using he hz
    refine ⟨⟨isOpen_ball, fun z _ => differentiableAt_id⟩, hc.2.1, fun K hK hKD => ?_⟩
    exact ⟨Eventually.of_forall fun _ => hKD, (hc.2.2 hK hKD).2.congr_right (hid.mono hKD)⟩
  · exact False.elim (OnePoint.coe_ne_infty (0 : ℂ) (hS0.symm.trans (hinfty zero_mem_unitDisk)))

private theorem transfer_through_disk_maps (U : FreeUltrafilter) (ψ f : ℕ → ℂ → ℂ)
    (G : ℂ → ℂ)
    (hψ : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk ψ id)
    (hG : D12Complex.HolomorphicOn unitDisk G)
    (hconv : TendstoLocallyUniformlyOn (fun n => f n ∘ ψ n) G (freeFilter U) unitDisk) :
    TendstoLocallyUniformlyOn f G (freeFilter U) unitDisk := by
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨V, g, J, _, _, hg, hJ, hJconv, _⟩ :=
    inverseOnCompacta (freeFilter U) (fun _ => unitDisk) unitDisk ψ id hψ
      (fun _ _ _ _ h => h)
  have hgid : EqOn g id unitDisk := by
    intro z hz
    exact hg.2.2.2.2.2 ⟨z, hz, rfl⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
  intro K hKD hK
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK Metric.isOpen_ball hKD
  obtain ⟨δ, hδ, hδL⟩ := hK.exists_thickening_subset_open isOpen_interior hKL
  have hK' : K ⊆ id '' unitDisk := fun z hz => ⟨z, hKD hz, rfl⟩
  obtain ⟨hinc, huni⟩ := hJconv.2.2 hK hK'
  have hjid := huni.congr_right (hgid.mono hKD)
  have hc := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp
    hconv L hLD hL
  have hcon : ContinuousOn G L := fun z hz => (hG.2 z (hLD hz)).continuousAt.continuousWithinAt
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hηG⟩ := Metric.uniformContinuousOn_iff.mp (hL.uniformContinuousOn_of_continuous hcon)
    (ε / 2) (half_pos hε)
  filter_upwards [hinc, hJ, Metric.tendstoUniformlyOn_iff.mp hjid (min δ η) (lt_min hδ hη),
    Metric.tendstoUniformlyOn_iff.mp hc (ε / 2) (half_pos hε)] with n hn hj hclose hcomp z hz
  have hdist : dist z (J n z) < min δ η := hclose z hz
  have hzL : z ∈ L := interior_subset (hKL hz)
  have hjL : J n z ∈ L := interior_subset (hδL
    (mem_thickening_iff.mpr ⟨z, hz, by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _)⟩))
  have he := hcomp (J n z) hjL
  change dist (G (J n z)) (f n (ψ n (J n z))) < ε / 2 at he
  rw [hj.2.2.2.2.2 (hn hz)] at he
  exact (dist_triangle (G z) (G (J n z)) (f n z)).trans_lt (by
    have hh := hηG z hzL (J n z) hjL (hdist.trans_le (min_le_right _ _))
    linarith)


theorem source_tube_cutoff_conditional
    (hslow : Specs.YeChenExp.MCutoffBound.slow_cutoff_type)
    (himages : Specs.YeChenExp.MImageLimits.source_image_limits_type) :
    Specs.YeChenExp.MTubeCutoff.source_tube_cutoff_type := by
  intro c μ Γ U r m H G₀ hH hcap
  let l := freeFilter U
  let phase := transitionPhase c H
  let H' := rotateHistory H phase
  have hH' : IsSourceDiskHistory c μ Γ U r m H' := by
    refine ⟨hH.1, hH.2.1, hH.2.2.1, ?_, hH.2.2.2.2⟩
    filter_upwards [hH.2.2.2.1] with n hn
    exact ⟨hn.1, hn.2.1, fun i hi => rotate_lag_pair (hn.2.2 i hi) (transitionPhase_norm c H n i)⟩
  have hrot : ∀ᶠ n in l, ∀ i ≤ H.q n,
      deriv (sourceTransition c H' n i) 0 = (‖deriv (sourceTransition c H n i) 0‖ : ℂ) := by
    filter_upwards [hH.2.2.2.1] with n hn
    exact fun i hi => rotated_transition_deriv hH.2.1 hn.2.1 hn.2.2 hi
  refine ⟨phase, transitionPhase_norm c H, transitionPhase_top c H, hH', ?_, ?_⟩
  · filter_upwards [hrot, hH.2.2.2.1] with n hn hvalid i _ hi
    exact ⟨_, transition_norm_pos hH.2.1 hvalid.2.1 hvalid.2.2 hi, hn i hi⟩
  intro w γ T _ hT _ hTB
  obtain ⟨δ, hδ, hav, hb⟩ := slow_tube_cutoff hslow hH.1 hH.2.1 hH.2.2.1 hT hTB
  let N n := Specs.YeChenExp.MRescale.cutoffTime c r ((δ n).1 : ℝ) n
  let a n := min (H.q n) (N n)
  let ψ n := sourceTransition c H' n (a n)
  let F n z := (f c)^[a n] (H'.chart n (a n) z) / (r n : ℂ)
  have ha (n : ℕ) : a n ≤ H.q n := min_le_left _ _
  have hψ : ∀ᶠ n in l, D12Complex.HolomorphicOn unitDisk (ψ n) ∧
      MapsTo (ψ n) unitDisk unitDisk ∧ ψ n 0 = 0 := by
    filter_upwards [hH'.2.2.2.1] with n hn
    exact sourceTransition_on_disk c Γ m H' n (a n) (ha n) hn.2.1
      (hn.2.2 _ le_rfl) (hn.2.2 _ (ha n))
  have hd : Tendsto (fun n => deriv (ψ n) 0) l (𝓝 1) := by
    rcases U.1.em (fun n => H.q n ≤ N n) with hq | hq
    · apply tendsto_const_nhds.congr'
      filter_upwards [hq, hrot, hH.2.2.2.1] with n hn hrotₙ hval
      have hprod := transition_norm_prod hH.2.1 hval.2.1 hval.2.2 (H.q n) le_rfl
      simp only [Finset.Ico_self, Finset.prod_empty] at hprod
      change (1 : ℂ) = deriv (sourceTransition c H' n (min (H.q n) (N n))) 0
      rw [min_eq_left hn, hrotₙ _ le_rfl, hprod, Complex.ofReal_one]
    · have haN : a =ᶠ[l] N := hq.mono fun n hn => min_eq_right (le_of_lt (lt_of_not_ge hn))
      have hr := hH.2.2.1.1
      have hb' : Tendsto (fun n => Specs.YeChenExp.Exp.b c (N n) / ENNReal.ofReal (r n))
          l (𝓝 0) := by
        have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
        rw [ENNReal.ofReal_zero] at hc
        apply hc.congr'
        filter_upwards [hav] with n hn
        have hn' : 0 < N n := hn.1
        change ENNReal.ofReal ((Specs.YeChenExp.Exp.b c (N n)).toReal / r n) = _
        rw [ENNReal.ofReal_div_of_pos (hr n), ENNReal.ofReal_toReal (show Specs.YeChenExp.Exp.b c (N n) ≠ ⊤ from (b_finite c hn').ne)]
      have hba := hb'.congr' (haN.symm.mono fun n hn =>
        congrArg (fun t => Specs.YeChenExp.Exp.b c t / ENNReal.ofReal (r n)) hn)
      have hal : ∀ᶠ n in l, 1 ≤ a n ∧ a n ≤ H.q n := by
        filter_upwards [hav, haN] with n hn hn'
        exact ⟨hn' ▸ hn.1, ha n⟩
      have hlim := hcap.1 a hal hba
      obtain ⟨C, _, hW⟩ := hH.2.2.2.2.2.2.2
      have hw : ∀ᶠ n in l,
          Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) ≠ 0 := by
        filter_upwards [hW] with n hn
        intro h
        change 1 ≤ C * Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) at hn
        rw [h, mul_zero] at hn
        linarith
      have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
      rw [Complex.ofReal_one] at hlimC
      apply hlimC.congr'
      filter_upwards [hrot, hH.2.2.2.1, hal, hw] with n hro hn hi hw
      exact ((hro _ hi.2).trans (congrArg Complex.ofReal
        (transition_width_ratio hH.2.1 hn.2.1 hn.2.2 hi.1 hi.2 hw))).symm
  have hψlim := disk_maps_tendsto_id U ψ hψ hd
  obtain ⟨hG, hhol⟩ := terminal_euclidean_limit himages hH hcap
  have hfactor : ∀ᶠ n in l, EqOn (fun z => sourceImage c r H n 0 z) (F n ∘ ψ n) unitDisk := by
    filter_upwards [hH'.2.2.2.1] with n hn z hz
    have hm := lagPiece_mapsTo_iterate (c := c) (Γ := Γ) (x := H.x n)
      (m := m) (q := H.q n) (i := a n) (j := H.q n) hn.2.1 (ha n) le_rfl
    have hinv := (hn.2.2 (a n) (ha n)).1.2.2.2.2.2
      (hm ((hn.2.2 _ le_rfl).1.2.2.1 hz))
    change (f c)^[H.q n-0] (H.chart n (H.q n) z) / (r n : ℂ) =
      (f c)^[a n] (H'.chart n (a n) (H'.invChart n (a n)
        ((f c)^[H.q n-a n] (H'.chart n (H'.q n) z)))) / (r n : ℂ)
    rw [hinv, ← iterate_add_apply, Nat.sub_zero, Nat.add_sub_of_le (ha n)]
    change _ = (f c)^[H.q n] (H.chart n (H.q n) (phase n (H.q n) * z)) / (r n : ℂ)
    rw [show phase n (H.q n) = 1 from transitionPhase_top c H n, one_mul]
  have hcomp : TendstoLocallyUniformlyOn (fun n => F n ∘ ψ n) G₀ l unitDisk := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
    intro K hKD hK
    exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hG K hKD hK).congr
      (hfactor.mono fun _ hn => hn.mono hKD)
  refine ⟨δ, hδ, hav, hb, ?_, transfer_through_disk_maps U ψ F G₀ hψlim hhol hcomp⟩
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
    fun K hKD hK => (hψlim.2.2 hK hKD).2

end YeChenExp

theorem _root_.«YeChenExp».«source_tube_cutoff» : _root_.«Specs».«YeChenExp».«MTubeCutoff».«source_tube_cutoff_type» :=
  @_root_.«YeChenExp».«source_tube_cutoff_conditional» (@_root_.«YeChenExp».«slow_cutoff») (@_root_.«YeChenExp».«source_image_limits»)

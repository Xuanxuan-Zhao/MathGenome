import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordCommute
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRecognize
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LThreshold
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.LRecordCommute
open Specs.YeChenExp.LBranchBounds
open Specs.YeChenExp.Limits
open Specs.YeChenExp.LEntries
open Specs.YeChenExp.LMarkedBranches
open Specs.YeChenExp.Scales
open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.CPuzzleDef
open Specs.YeChenExp.CWidthDef

private theorem record_mem_disk {a z : ℂ} {e R S : ℝ} (he : 0 < e)
    (hS : e * R ≤ S) (hz : z ∈ disk 0 R) :
    a + (e : ℂ) * z ∈ disk a S := by
  change dist (a + (e : ℂ) * z) a < S
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos he]
  apply lt_of_lt_of_le _ hS
  apply mul_lt_mul_of_pos_left _ he
  exact mem_ball_zero_iff.mp hz

private theorem record_conjugate_inverse {γ A : ℂ → ℂ} {a : ℂ} {e R S : ℝ}
    (he : 0 < e) (hS : e * R ≤ S) (hγ : UnivalentOn (disk a S) γ)
    (hinv : EqOn (A ∘ γ) id (disk a S)) :
    UnivalentOn (disk 0 R) (fun z => (γ (a + (e : ℂ) * z) - a) / (e : ℂ)) ∧
    EqOn ((fun z => (A (a + (e : ℂ) * z) - a) / (e : ℂ)) ∘
      (fun z => (γ (a + (e : ℂ) * z) - a) / (e : ℂ))) id (disk 0 R) := by
  have hne : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  refine ⟨⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    exact ((hγ.1.2 _ (record_mem_disk he hS hz)).comp z
      ((differentiableAt_id.const_mul _).const_add _)).sub_const _ |>.div_const _
  · intro z hz w hw heq
    have hc := hγ.2 (record_mem_disk he hS hz) (record_mem_disk he hS hw)
      (by exact sub_left_injective ((div_left_inj' hne).mp heq))
    exact mul_left_cancel₀ hne (add_left_cancel hc)
  · intro z hz
    have hc := hinv (record_mem_disk (a := a) he hS hz)
    simp only [comp_apply, id_eq] at hc ⊢
    rw [mul_div_cancel₀ _ hne, add_sub_cancel, hc, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hne]

private theorem recordForward_affine (c : ℂ) {r e : ℝ} {a : ℂ}
    (hr : r ≠ 0) (he : e ≠ 0) (j : ℕ) :
    recordForward c r e a j = fun z =>
      ((Specs.YeChenExp.Exp.f c)^[j] ((r : ℂ) * a + ((r : ℂ) * (e : ℂ)) * z) -
        (r : ℂ) * a) / ((r : ℂ) * (e : ℂ)) := by
  funext z
  unfold recordForward Specs.YeChenExp.Scales.rescaledIterate
  simp only
  rw [mul_add, mul_assoc]
  field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr he]

private theorem record_deriv_bound {c : ℂ} {r e R : ℝ} {a : ℂ} {j : ℕ}
    {g : ℂ → ℂ} (hc₀ : c ≠ 0) (hc : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc₀⟩)
    (hr : r ≠ 0) (he : e ≠ 0) (hj : 0 < j) (hR : 0 < R)
    (hzero : ‖g 0‖ < R) (hg : UnivalentOn (disk 0 R) g)
    (hi : EqOn (recordForward c r e a j ∘ g) id (disk 0 R)) :
    ‖deriv g 0‖ ≤ 8 := by
  by_contra! hlarge
  have hsub : closedBall (0 : ℂ) R ⊆ g '' disk 0 R := by
    refine Subset.trans ?_ (quarter g 0 R hR hg)
    intro z hz
    change dist z (g 0) < R * ‖deriv g 0‖ / 4
    calc
      dist z (g 0) ≤ dist z 0 + dist 0 (g 0) := dist_triangle _ _ _
      _ < R * ‖deriv g 0‖ / 4 := by
        rw [dist_zero_left]
        have hz' := mem_closedBall.mp hz
        have hmul := mul_lt_mul_of_pos_left hlarge hR
        linarith
  refine (no_trapping_affine (c := ⟨c, hc₀⟩) (x := 0)
    (a := (r : ℂ) * a) hc hj (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr)
    (Complex.ofReal_ne_zero.mpr he)) hR) ?_
  rw [← recordForward_affine c hr he j]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hsub hz
  have hval : recordForward c r e a j (g v) = v := hi hv
  rw [hval]
  exact hv

@[simp] private theorem record_unpair_pair (p : ℕ × ℕ) :
    Nat.unpair (Nat.pairEquiv p) = p := Nat.pairEquiv.symm_apply_apply p

@[simp] private theorem record_unpair_uncurry (p : ℕ × ℕ) :
    Nat.unpair (Function.uncurry Nat.pair p) = p := Nat.pairEquiv.symm_apply_apply p

@[simp] private theorem record_pair_unpair (n : ℕ) :
    Nat.pairEquiv (Nat.unpair n) = n := Nat.pairEquiv.apply_symm_apply n

private theorem record_pair_filter (V U : FreeUltrafilter) :
    ∃ T : FreeUltrafilter,
      freeFilter T = map Nat.pairEquiv (jointFilter (freeFilter V) (freeFilter U)) := by
  let T := (jointUltrafilter V.1 U.1).map Nat.pairEquiv
  have hT : T.toFilter = map Nat.pairEquiv (jointFilter (freeFilter V) (freeFilter U)) := by
    change map Nat.pairEquiv (jointUltrafilter V.1 U.1).toFilter = _
    rw [jointUltrafilter_toFilter]
    rfl
  refine ⟨⟨T, ?_⟩, hT⟩
  rw [hT]
  apply Filter.tendsto_atTop.2
  intro b
  change ∀ᶠ p in (freeFilter V).curry (freeFilter U), b ≤ Nat.pair p.1 p.2
  exact eventually_curry_iff.2 <| Eventually.of_forall fun i =>
    (show ∀ᶠ n in freeFilter U, b ≤ n from U.2 (eventually_ge_atTop b)).mono fun n hn => hn.trans (Nat.right_le_pair i n)

private theorem record_bounded_normal (V U : FreeUltrafilter)
    {f : ℕ × ℕ → ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U),
      D12Complex.HolomorphicOn (disk 0 R) (f p) ∧ ∀ z ∈ disk 0 R, ‖f p z‖ ≤ M) :
    ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn (disk 0 R) g ∧
      CompactConvergesOn (jointFilter (freeFilter V) (freeFilter U))
        (fun _ => disk 0 R) (disk 0 R) f g := by
  obtain ⟨T, hT⟩ := record_pair_filter V U
  let f' : ℕ → ℂ → ℂ := f ∘ Nat.unpair
  have hf' : ∀ᶠ n in freeFilter T,
      D12Complex.HolomorphicOn (disk 0 R) (f' n) ∧ ∀ z ∈ disk 0 R, ‖f' n z‖ ≤ M := by
    rw [hT, eventually_map]
    simpa [f', record_unpair_uncurry] using hf
  have hD : D12Complex.IsDomain (disk (0 : ℂ) R) :=
    ⟨⟨0, mem_ball_self hR⟩, isOpen_ball, isPreconnected_ball⟩
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded T (fun _ => disk 0 R) (disk 0 R) f' hD
    (hf'.mono fun _ hn => hn.1)
    (fun K _ hK => ⟨M, hf'.mono fun _ hn => ⟨hK, fun z hz => hn.2 z (hK hz)⟩⟩)
  rcases finite_spherical_ultralimit T (fun _ => disk 0 R) (disk 0 R) f'
    G hD (hf'.mono fun _ hn => hn.1) hG with ⟨_, hg⟩ | hinfty
  · refine ⟨_, hg.1, fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, ?_⟩⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have hconv := Metric.tendstoUniformlyOn_iff.mp (hg.2.2 hK hsub).2 ε hε
    change ∀ᶠ n in freeFilter T, ∀ z ∈ K, dist (D12Complex.scalarFinitePart G z) (f' n z) < ε at hconv
    rw [hT, eventually_map] at hconv
    simpa [f', record_unpair_uncurry] using hconv
  · have hG0 : G 0 = D12Complex.sphereInfty := hinfty (mem_ball_self hR)
    let δ : ℝ := 1 / Real.sqrt (1 + M ^ 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have he := (hG {0} isCompact_singleton (singleton_subset_iff.mpr (mem_ball_self hR))).2 δ hδ
    have hne : (freeFilter T).NeBot := T.1.neBot
    obtain ⟨n, hn, hclose⟩ := (hf'.and he).exists
    have hlt := hclose 0 (mem_singleton 0)
    change Specs.YeChenExp.Base.chordal (G 0) (D12Complex.sphereFinite (f' n 0)) < δ at hlt
    rw [hG0, Specs.YeChenExp.Base.chordal,
      (D12Complex.Chordal.chordal_infty.2 (f' n 0)).2] at hlt
    have hbound := hn.2 0 (mem_ball_self hR)
    have hpow : ‖f' n 0‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [norm_nonneg (f' n 0), mul_nonneg
        (sub_nonneg.mpr hbound) (add_nonneg (norm_nonneg (f' n 0)) hM)]
    have hle : δ ≤ 1 / Real.sqrt (1 + ‖f' n 0‖ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    exact (not_lt_of_ge hle hlt).elim

private theorem record_branch_agrees {c : ℂ} {j : ℕ} {τ h₁ h₂ : ℂ → ℂ} {R : ℝ}
    (hc : c ≠ 0) (hR : 0 < R) (he : h₁ 0 = h₂ 0)
    (hh₁ : D12Complex.HolomorphicOn (disk 0 R) h₁)
    (hh₂ : D12Complex.HolomorphicOn (disk 0 R) h₂)
    (h₁inv : EqOn ((Specs.YeChenExp.Exp.f c)^[j] ∘ h₁) τ (disk 0 R))
    (h₂inv : EqOn ((Specs.YeChenExp.Exp.f c)^[j] ∘ h₂) τ (disk 0 R)) :
    EqOn h₁ h₂ (disk 0 R) := by
  have hcon := iterate_conformal hc j
  obtain ⟨O, _, k, hmem, _, _, hp, _, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse univ
      ((Specs.YeChenExp.Exp.f c)^[j]) (h₁ 0) hcon.1 (mem_univ _) (hcon.2 _ (mem_univ _))
  have h0 : (0 : ℂ) ∈ disk 0 R := mem_ball_self hR
  have hO₁ := (hh₁.2 0 h0).continuousAt.eventually_mem (hp.1.1.mem_nhds hmem)
  have hO₂ := (hh₂.2 0 h0).continuousAt.eventually_mem (hp.1.1.mem_nhds (he ▸ hmem))
  have heq : h₁ =ᶠ[𝓝 0] h₂ := by
    filter_upwards [hO₁, hO₂, ball_mem_nhds (0 : ℂ) hR] with z hz₁ hz₂ hz
    exact (hp.2.2.2.2.1 hz₁).symm.trans
      ((congrArg k ((h₁inv hz).trans (h₂inv hz).symm)).trans (hp.2.2.2.2.1 hz₂))
  exact (DifferentiableOn.analyticOnNhd
    (fun z hz => (hh₁.2 z hz).differentiableWithinAt) isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd
      (fun z hz => (hh₂.2 z hz).differentiableWithinAt) isOpen_ball)
    isPreconnected_ball h0 heq

private theorem record_limit_of_inverse {V U : FreeUltrafilter}
    {c : ℂ} {r e : ℕ × ℕ → ℝ} {a : ℕ × ℕ → ℂ} {l : ℕ × ℕ → ℕ}
    {g : ℕ × ℕ → ℂ → ℂ} {R : ℝ}
    (hc₀ : c ≠ 0) (hc : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc₀⟩) (hR : 0 < R)
    (hzero : Tendsto (fun p => g p 0) (jointFilter (freeFilter V) (freeFilter U)) (𝓝 0))
    (hdata : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U),
      r p ≠ 0 ∧ e p ≠ 0 ∧ 0 < l p ∧ UnivalentOn (disk 0 R) (g p) ∧
      EqOn (recordForward c (r p) (e p) (a p) (l p) ∘ g p) id (disk 0 R)) :
    (∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), ‖deriv (g p) 0‖ ≤ 8) ∧
    ∃ G, D12Complex.HolomorphicOn (disk 0 (R / 2)) G ∧
      CompactConvergesOn (jointFilter (freeFilter V) (freeFilter U))
        (fun _ => disk 0 (R / 2)) (disk 0 (R / 2)) g G := by
  have hz : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), ‖g p 0‖ < R :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hzero).eventually_lt_const hR
  have hbound : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), ‖deriv (g p) 0‖ ≤ 8 :=
    (hz.and hdata).mono fun _ ⟨hp, hr, he, hl, hg, hi⟩ =>
      record_deriv_bound hc₀ hc hr he hl hR hp hg hi
  obtain ⟨k, K, _, hK, hKoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨hbound, record_bounded_normal V U (half_pos hR)
    (M := R + K * 8 * (R / 2)) (by positivity) ?_⟩
  filter_upwards [hz, hdata, hbound] with p hp hdat hb
  have hsub : disk (0 : ℂ) (R / 2) ⊆ disk 0 R := ball_subset_ball (half_le_self hR.le)
  refine ⟨⟨isOpen_ball, fun z hz => hdat.2.2.2.1.1.2 z (hsub hz)⟩, ?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    exact hp.le.trans (le_add_of_nonneg_right (by positivity))
  have hρ : (1 / 2 : ℝ) * R = R / 2 := by ring
  have hz' : z ∈ closedBall (0 : ℂ) ((1 / 2) * R) := by
    rw [hρ]; exact ball_subset_closedBall hz
  have hq := (hKoebe (g p) 0 R hR hdat.2.2.2.1 0
    (mem_closedBall_self (by positivity)) z hz').2 (Ne.symm hz0)
  rw [sub_zero, norm_div] at hq
  have hd : ‖g p z - g p 0‖ ≤ K * 8 * (R / 2) := calc
    _ ≤ K * ‖deriv (g p) 0‖ * ‖z‖ := (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp hq.2
    _ ≤ K * 8 * (R / 2) := mul_le_mul (mul_le_mul_of_nonneg_left hb hK.le)
      (mem_ball_zero_iff.mp hz).le (norm_nonneg _) (by positivity)
  calc
    ‖g p z‖ = ‖g p 0 + (g p z - g p 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g p 0‖ + ‖g p z - g p 0‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hp.le hd

private theorem eventual_record_inner {U V : FreeUltrafilter} {P : ℕ → Prop}
    (hP : ∀ᶠ n in freeFilter U, P n) :
    ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p.2 :=
  eventually_curry_iff.2 (Eventually.of_forall fun _ => hP)

private theorem tendsto_record_inner {U V : FreeUltrafilter} {Y : Type*} {f : ℕ → Y}
    {L : Filter Y} (hf : Tendsto f (freeFilter U) L) :
    Tendsto (fun p => f p.2) (jointFilter (freeFilter V) (freeFilter U)) L :=
  fun _ hs => eventual_record_inner (hf hs)

private theorem record_center_limit {ι : Type*} {F : Filter ι}
    {r e D u : ι → ℝ} {a y : ι → ℂ} {l : ι → ℕ} {h : ι → ℕ → ℂ → ℂ}
    (hdata : ∀ᶠ p in F, 0 < e p ∧ 1 ≤ l p ∧
      rescaledHistoryBranch (r p) (a p) (h p) (l p) (a p) = y p ∧
      ‖y p - a p‖ = D p ∧ D p ≤ u p)
    (hu : Tendsto (fun p => u p / e p) F (𝓝 0)) :
    Tendsto (fun p => recordInverse (r p) (e p) (a p) (h p) (l p) 0) F (𝓝 0) := by
  apply squeeze_zero_norm' _ hu
  filter_upwards [hdata] with p hp
  rw [recordInverse, mul_zero, add_zero]
  change ‖(rescaledHistoryBranch (r p) (a p) (h p) (l p) (a p) - a p) / (e p : ℂ)‖ ≤ _
  rw [hp.2.2.1, norm_div, hp.2.2.2.1,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
  exact div_le_div_of_nonneg_right hp.2.2.2.2 hp.1.le

open Specs.YeChenExp.LSmallCrossing (historyFilter innerIndex)
open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.CHistoryDef (IsAffineInverseHistory normalizedBranch)

open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

private theorem record_width_antitone (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) :
    Antitone (relativeWidth c Γ x q m) := by
  intro i j hij
  unfold relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hB (k : ℕ) :
      0 < Specs.YeChenExp.CLossDef.B
        (Specs.YeChenExp.CHeightDef.lagHeight c Γ x q m k).toReal ∧
      Specs.YeChenExp.CLossDef.B
        (Specs.YeChenExp.CHeightDef.lagHeight c Γ x q m k).toReal ≤ 1 := by
    exact B_bounds ENNReal.toReal_nonneg
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (fun k hk => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.trans_le hij⟩)
    (fun k _ => (hB k).1.le) (fun k _ _ => (hB k).2)

private def record_encoded {Y : Type*} (f : ℕ × ℕ → Y) : ℕ → Y :=
  f ∘ Nat.unpair

private theorem record_eventually_encoded {U V : FreeUltrafilter} {P : ℕ × ℕ → Prop} :
    (∀ᶠ n in historyFilter U (some V), record_encoded P n) ↔
    ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p := by
  change (∀ᶠ n in map Nat.pairEquiv (jointFilter (freeFilter V) (freeFilter U)),
    record_encoded P n) ↔ _
  rw [eventually_map]
  simp [record_encoded, record_unpair_uncurry]

private theorem record_tendsto_encoded {U V : FreeUltrafilter} {Y : Type*}
    {f : ℕ × ℕ → Y} {L : Filter Y} :
    Tendsto (record_encoded f) (historyFilter U (some V)) L ↔
    Tendsto f (jointFilter (freeFilter V) (freeFilter U)) L := by
  change Tendsto (f ∘ Nat.unpair) (map Nat.pairEquiv _) L ↔ _
  rw [tendsto_map'_iff]
  simp [Function.comp_def, record_unpair_uncurry]

private structure RecordWidthBand (F : Filter ℕ) (c : ℂ) (Γ : Set ℂ)
    (x : ℕ → ℂ) (q : ℕ → ℕ) (m : ℕ) (v : ℕ → ℝ)
    (h : ℕ → ℕ → ℂ → ℂ) (I D : ℕ → ℕ) (b : ℝ) : Prop where
  radius_pos : 0 < b
  band : ∀ᶠ n in F,
    let y := lagPoint c (x n) (q n)
    let W := relativeWidth c Γ (x n) (q n) m
    0 < v n ∧ 0 < D n ∧ I n + D n < q n ∧ 1 ≤ I n ∧
    v n ≤ W (I n) ∧ W (I n) ≤ 2 * v n ∧
    v n ≤ W (I n + D n) ∧ W (I n + D n) ≤ 2 * v n ∧
    PuzzleActive c Γ (x n) (q n) m (I n) ∧ PuzzleActive c Γ (x n) (q n) m (I n + D n) ∧
    h n 0 = relativeTerminal (y 0) ∧
    (∀ j ≤ I n + D n, IsLagInverse c (lagPiece c Γ (x n) (q n) m j)
      j (y j) (relativeTerminal (y 0)) ((2 * b) * v n) (h n j)) ∧
    (∀ j ≤ I n + D n, ∀ t ≤ j, EqOn ((Specs.YeChenExp.Exp.f c)^[j - t] ∘ h n j)
      (h n t) (disk 0 ((2 * b) * v n))) ∧
    ∀ j ≤ I n, EqOn (h n (j + D n))
      (h n j ∘ affineInverseBranch (relativeTerminalInv (y 0)) (h n (D n)))
      (disk 0 (b * v n))
  limit : ∀ κ : ℝ, 0 < κ →
    let y₀ n := lagPoint c (x n) (q n) 0
    let H n := affineInverseBranch (relativeTerminalInv (y₀ n)) (h n (D n))
    let A n := affineForwardIterate c (D n) (relativeTerminal (y₀ n)) (relativeTerminalInv (y₀ n))
    TendstoUniformlyOn (fun n z => H n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ))
      id F (closedBall 0 (b / max 1 κ)) ∧
    TendstoUniformlyOn (fun n z => A n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ))
      id F (closedBall 0 (b / max 1 κ))

private theorem record_small_width_band
    (cross : Specs.YeChenExp.LSmallCrossing.smallCrossing_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    (reg : Specs.YeChenExp.MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ)
    (scale : IsScale U r) (src : FirstEntrySource c Γ μ E) (entry : IsEntryRadius c U r α)
    (νlim : IsEntryDistributionLimit c U r α E ν)
    {w : ℂ} (hw : w ∈ entrySupport ν) {m : ℕ} {k : ℝ} (hk : 0 < k)
    {x : ℕ → ℂ} {q : ℕ → ℕ} {v : ℕ → ℝ}
    (hdata : ∀ᶠ n in historyFilter U (some V),
      1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      0 < v n ∧ relativeWidth c Γ (x n) (q n) m (q n) < v n ∧
      ∀ j, 1 ≤ j → j ≤ q n →
        k * r (innerIndex (some V) n) ≤ ‖lagPoint c (x n) (q n) j‖)
    (hy : Tendsto (fun n => lagPoint c (x n) (q n) 0 /
      (r (innerIndex (some V) n) : ℂ)) (historyFilter U (some V)) (𝓝 w))
    (hv : Tendsto v (historyFilter U (some V)) (𝓝 0)) :
    ∃ h I D b, RecordWidthBand (historyFilter U (some V)) c Γ x q m v h I D b := by
  obtain ⟨_, _, p, a, L, K, b, _, hb, hinterval, _, _, _, _, _, _, h, I, D, hshift, _, hlim⟩ :=
    cross reg boundary scale src entry νlim w hw (some V) m k x q v hk hdata hy hv
  refine ⟨h, I, D, b, hb, ?_, hlim⟩
  filter_upwards [hdata, hinterval, hshift] with n hd hband hs
  obtain ⟨_, _, _, _, _, _, _, ht⟩ := hband
  obtain ⟨hzero, hinv, hcoh, hI, hID, haI, haID, hD, _, _, heq⟩ := hs
  obtain ⟨hpI, _, hvI, hVI⟩ := (ht (I n)).mpr hI
  obtain ⟨_, hpID, hvID, hVID⟩ := (ht (I n + D n)).mpr hID
  have hlast := (Finset.mem_Icc.mp hID).2
  exact ⟨hd.2.2.1, hD, hpID, hpI, hvI, hVI, hvID, hVID, haI, haID, hzero,
    fun j hj => hinv j (hj.trans hlast),
    fun j hj => hcoh j (hj.trans hlast), heq⟩

private theorem record_band_order {W : ℕ → ℝ} {l I₁ D₁ I₂ : ℕ} {e : ℝ}
    (hW : Antitone W) (he : 0 < e) (hWe : W l = e) (hD : 0 < D₁)
    (h₁ : 2 * e ≤ W (I₁ + D₁)) (h₂ : W I₂ ≤ 2 * (e / 4)) :
    1 ≤ D₁ ∧ D₁ < l ∧ l < I₂ := by
  have hbefore : I₁ + D₁ < l := by
    by_contra! h
    have := hW h
    linarith
  have hafter : l < I₂ := by
    by_contra! h
    have := hW h
    linarith
  omega

private def recordTerminalEquiv (y : ℂ) : ℂ ≃ᵃ[ℂ] ℂ :=
  if hy : y = 0 then AffineEquiv.refl ℂ ℂ else
    (LinearEquiv.smulOfNeZero ℂ (M := ℂ) y hy).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℂ ℂ y)

private theorem recordTerminalEquiv_apply {y : ℂ} (hy : y ≠ 0) (z : ℂ) :
    recordTerminalEquiv y z = relativeTerminal y z := by
  unfold recordTerminalEquiv
  rw [dite_eq_right hy]
  change y + y * z = y * (1 + z)
  ring

private theorem recordTerminalEquiv_symm_apply {y : ℂ} (hy : y ≠ 0) (z : ℂ) :
    (recordTerminalEquiv y).symm z = relativeTerminalInv y z := by
  apply (recordTerminalEquiv y).injective
  rw [AffineEquiv.apply_symm_apply, recordTerminalEquiv_apply hy]
  change z = y * (1 + (z - y) / y)
  field_simp
  ring

private theorem marked_record_inverse_limit
    (branch : Specs.YeChenExp.LBranchBounds.markedRescaledBranchBounds_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    (reg : Specs.YeChenExp.MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ)
    (scale : IsScale U r) (src : FirstEntrySource c Γ μ E) (entry : IsEntryRadius c U r α)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (marked : IsMarkedEntrySequence c U r α E ν w x)
    (l : ℕ × ℕ → ℕ) (u : ℕ × ℕ → ℝ)
    (hl : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), 1 ≤ l p ∧
      l p ≤ orbitFirstEntryTime c r α p.2 (x p.2)) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let a n := rescaledFirstEntry c r α n (x n)
    let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p.2) m (l p)
    Tendsto e F (𝓝 0) →
    (∀ᶠ p in F, ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (l p) - a p.2‖ ≤ u p) →
    Tendsto (fun p => u p / e p) F (𝓝 0) →
    ∃ (ρ : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℂ → ℂ) (H b C R : ℝ) (g : ℂ → ℂ),
      0 < H ∧ 0 < b ∧ 0 < C ∧ 0 < R ∧
      (∀ᶠ n in freeFilter U, HasRescaledBranchBounds c Γ (x n) (Q n) m (r n) H b C (ρ n) (h n)) ∧
      let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
      let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
      (∀ᶠ p in F, 0 < e p ∧ UnivalentOn (disk 0 R) (G p (l p)) ∧
        ‖deriv (G p (l p)) 0‖ ≤ 8 ∧ EqOn (A p (l p) ∘ G p (l p)) id (disk 0 R)) ∧
      Tendsto (fun p => G p (l p) 0) F (𝓝 0) ∧
      D12Complex.HolomorphicOn (disk 0 R) g ∧
      CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) g := by
  intro F Q a e he hu hu'
  obtain ⟨H, b, C, hH, hb, hC, hbranch⟩ :=
    branch c μ Γ E m U r α ν w reg boundary src scale entry
  have hsel (n : ℕ) : ∃ ρ h,
      (∃ ρ' h', HasRescaledBranchBounds c Γ (x n) (Q n) m (r n) H b C ρ' h') →
      HasRescaledBranchBounds c Γ (x n) (Q n) m (r n) H b C ρ h := by
    by_cases hs : ∃ ρ h, HasRescaledBranchBounds c Γ (x n) (Q n) m (r n) H b C ρ h
    · exact hs.imp fun _ hn => hn.imp fun _ hn' _ => hn'
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h => False.elim (hs h)⟩
  choose ρ h hsel' using hsel
  have hh : ∀ᶠ n in freeFilter U,
      HasRescaledBranchBounds c Γ (x n) (Q n) m (r n) H b C (ρ n) (h n) :=
    (hbranch x marked).mono fun n ⟨ρ', h', hbound, _⟩ => hsel' n ⟨ρ', h', hbound⟩
  have hcenter (n : ℕ) : Specs.YeChenExp.LMarkedBranches.rescaledLagPoint c (x n) (r n) (Q n) 0 = a n :=
    rescaledLagPoint_firstEntry c r α n (x n)
  have hhL := (eventual_record_inner (V := V) hh).and hl
  have hepos : ∀ᶠ p in F, 0 < e p := by
    filter_upwards [hhL] with p ⟨hp, hpos, hle⟩
    have hr := (hp.2.2 (l p) hpos hle).2.1
    change 0 < b * min 1 (e p) at hr
    exact (lt_min_iff.mp (pos_of_mul_pos_right hr hb.le)).2
  let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
  let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
  have hG0 : Tendsto (fun p => G p (l p) 0) F (𝓝 0) := by
    apply record_center_limit (y := fun p => rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (l p))
      (D := fun p => ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (l p) - a p.2‖) _ hu'
    filter_upwards [hhL, hepos, hu] with p ⟨hp, hpos, hle⟩ hep hup
    have hmark := (hp.2.2 (l p) hpos hle).2.2.2.2.1
    rw [hcenter] at hmark
    exact ⟨hep, hpos, hmark, rfl, hup⟩
  have hB : ∀ᶠ p in F, r p.2 ≠ 0 ∧ e p ≠ 0 ∧ 0 < l p ∧
      UnivalentOn (disk 0 b) (G p (l p)) ∧ EqOn (A p (l p) ∘ G p (l p)) id (disk 0 b) := by
    filter_upwards [hhL, hepos, he.eventually_lt_const zero_lt_one] with
      p ⟨hp, hpos, hle⟩ hep hsmall
    have hscale : e p * b ≤ b * min 1 (e p) := by rw [min_eq_right hsmall.le, mul_comm]
    obtain ⟨_, _, _, huni, _, hinv, _⟩ := hp.2.2 (l p) hpos hle
    rw [hcenter] at huni hinv
    exact ⟨(scale.1 p.2).ne', hep.ne', hpos,
      record_conjugate_inverse hep hscale huni hinv⟩
  have hn := not_hyperbolic_of_all_repelling (c := ⟨c, reg.1.1⟩) reg.1.2.2.1
  obtain ⟨hderiv, g, hg, hlim⟩ := record_limit_of_inverse (V := V) (U := U) reg.1.1 hn hb hG0 hB
  refine ⟨ρ, h, H, b, C, b / 2, g, hH, hb, hC, half_pos hb, hh, ?_, hG0, hg, hlim⟩
  filter_upwards [hepos, hB, hderiv] with p hp hdat hd
  have hsub : disk (0 : ℂ) (b / 2) ⊆ disk 0 b := ball_subset_ball (half_le_self hb.le)
  exact ⟨hp, ⟨⟨isOpen_ball, fun z hz => hdat.2.2.2.1.1.2 z (hsub hz)⟩,
    hdat.2.2.2.1.2.mono hsub⟩, hd, hdat.2.2.2.2.mono hsub⟩

private def recordScaleMap (e : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f ((e : ℂ) * z) / (e : ℂ)

private theorem recordScale_mem {z : ℂ} {e s : ℝ} (he : 0 < e) (hz : z ∈ disk 0 s) :
    (e : ℂ) * z ∈ disk 0 (s * e) := by
  simpa [mul_comm] using record_mem_disk (a := 0) he (S := e * s) le_rfl hz

private theorem record_compact_id {F : Filter ℕ} {f : ℕ → ℂ → ℂ} {R s : ℝ}
    (h : TendstoUniformlyOn f id F (closedBall 0 R)) (hs : s ≤ R) :
    CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) f id := by
  intro K hK hsub
  exact ⟨Eventually.of_forall fun _ => hsub,
    h.mono (hsub.trans ((ball_subset_ball hs).trans ball_subset_closedBall))⟩

private theorem record_recognize_crossings {F : Filter ℕ}
    {c : ℂ} {Γ : Set ℂ} {x : ℕ → ℂ} {q : ℕ → ℕ} {m : ℕ} {e : ℕ → ℝ}
    {h₁ h₂ : ℕ → ℕ → ℂ → ℂ} {I₁ d I D : ℕ → ℕ} {b₁ b₂ : ℝ}
    (hc : c ≠ 0) (hΓ : PuzzleBoundary c Γ)
    (h₁data : RecordWidthBand F c Γ x q m (fun n => 2 * e n) h₁ I₁ d b₁)
    (h₂data : RecordWidthBand F c Γ x q m (fun n => e n / 4) h₂ I D b₂)
    (hp : ∀ᶠ n in F, 0 < e n ∧ lagPoint c (x n) (q n) 0 ≠ 0 ∧
      PuzzleAdmissible c Γ (x n) (q n) m ∧ d n < I n) :
    let y₀ n := lagPoint c (x n) (q n) 0
    let H n j := affineInverseBranch (relativeTerminalInv (y₀ n)) (h₂ n j)
    let A n j := affineForwardIterate c j (relativeTerminal (y₀ n)) (relativeTerminalInv (y₀ n))
    ∃ s > 0,
      CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s)
        (fun n => recordScaleMap (e n) (H n (d n))) id ∧
      CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s)
        (fun n => recordScaleMap (e n) (A n (d n))) id ∧
      ∀ᶠ n in F, ∀ k ≤ I n - d n,
        EqOn (h₂ n (k + d n)) (h₂ n k ∘ H n (d n)) (disk 0 (s * e n)) := by
  intro y₀ H A
  let τ n := recordTerminalEquiv (y₀ n)
  have hchart : ∀ᶠ n in F, (⇑(τ n) : ℂ → ℂ) = relativeTerminal (y₀ n) ∧
      (⇑(τ n).symm : ℂ → ℂ) = relativeTerminalInv (y₀ n) :=
    hp.mono fun _ hn => ⟨funext (recordTerminalEquiv_apply hn.2.1),
      funext (recordTerminalEquiv_symm_apply hn.2.1)⟩
  let b := min b₁ (b₂ / 4)
  have hb : 0 < b := lt_min h₁data.radius_pos (by linarith [h₂data.radius_pos])
  have hB1 : b ≤ b₁ := min_le_left _ _
  have hB2 : b ≤ b₂ / 4 := min_le_right _ _
  have hshort₁ := (h₁data.limit (1 / 2) (by norm_num)).1
  have hforw₁ := (h₁data.limit (1 / 2) (by norm_num)).2
  have hlong := (h₂data.limit 4 (by norm_num)).1
  have hconv₁ : TendstoUniformlyOn
      (fun n => recordScaleMap (e n) (affineInverseBranch (relativeTerminalInv (y₀ n)) (h₁ n (d n))))
      id F (closedBall 0 b₁) := by
    simp only [div_one, show max (1 : ℝ) (1 / 2) = 1 by norm_num,
      show ∀ z : ℝ, 1 / 2 * (2 * z) = z by intro z; ring] at hshort₁
    exact hshort₁
  have hconvA : TendstoUniformlyOn (fun n => recordScaleMap (e n) (A n (d n)))
      id F (closedBall 0 b₁) := by
    simp only [div_one, show max (1 : ℝ) (1 / 2) = 1 by norm_num,
      show ∀ z : ℝ, 1 / 2 * (2 * z) = z by intro z; ring] at hforw₁
    exact hforw₁
  have hconvD : TendstoUniformlyOn (fun n => recordScaleMap (e n) (H n (D n)))
      id F (closedBall 0 (b₂ / 4)) := by
    simp only [show max (1 : ℝ) 4 = 4 by norm_num,
      show ∀ z : ℝ, 4 * (z / 4) = z by intro z; ring] at hlong
    exact hlong
  have hmatch : ∀ᶠ n in F, EqOn (h₁ n (d n)) (h₂ n (d n)) (disk 0 (b * e n)) := by
    filter_upwards [hp, h₁data.band, h₂data.band] with n hn h1 h2
    obtain ⟨he, hy, hadm, hdI⟩ := hn
    obtain ⟨_, hd, _, _, _, _, _, _, _, _, _, hh1, _, _⟩ := h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh2, _, _⟩ := h2
    obtain ⟨_, hm1, hu1, _, hi1⟩ := hh1 (d n) (by omega)
    obtain ⟨_, hm2, hu2, _, hi2⟩ := hh2 (d n) (by omega)
    have hs1 : disk (0 : ℂ) (b * e n) ⊆ disk 0 ((2 * b₁) * (2 * e n)) :=
      ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right hB1 he.le, mul_pos h₁data.radius_pos he])
    have hs2 : disk (0 : ℂ) (b * e n) ⊆ disk 0 ((2 * b₂) * (e n / 4)) :=
      ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right hB2 he.le, mul_pos h₂data.radius_pos he])
    exact record_branch_agrees hc (mul_pos hb he) (hm1.trans hm2.symm)
      ⟨isOpen_ball, fun z hz => hu1.1.2 z (hs1 hz)⟩
      ⟨isOpen_ball, fun z hz => hu2.1.2 z (hs2 hz)⟩ (hi1.mono hs1) (hi2.mono hs2)
  have hlater : ∀ᶠ n in F,
      0 < e n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      PuzzleActive c Γ (x n) (q n) m (I n) ∧ PuzzleActive c Γ (x n) (q n) m (I n + D n) ∧
      0 < D n ∧ 1 ≤ d n ∧ d n < I n ∧
      IsAffineInverseHistory (Specs.YeChenExp.Exp.f c) (τ n) (b * e n) (I n + D n) (h₂ n) ∧
      (∀ j ≤ I n + D n, h₂ n j 0 = lagPoint c (x n) (q n) j ∧
        MapsTo (h₂ n j) (disk 0 (b * e n)) (lagPiece c Γ (x n) (q n) m j)) ∧
      ∀ k ≤ I n, EqOn (h₂ n (k + D n))
        (h₂ n k ∘ normalizedBranch (τ n) (h₂ n) (D n)) (disk 0 (b * e n)) := by
    filter_upwards [hp, hchart, h₁data.band, h₂data.band] with n hn ht h1 h2
    obtain ⟨he, _, hadm, hdI⟩ := hn
    obtain ⟨_, hd, _⟩ := h1
    obtain ⟨_, hD, _, _, _, _, _, _, ha1, ha2, hz, hi, hcoh, hshift⟩ := h2
    have hsub : disk (0 : ℂ) (b * e n) ⊆ disk 0 ((2 * b₂) * (e n / 4)) :=
      ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right hB2 he.le, mul_pos h₂data.radius_pos he])
    refine ⟨he, hadm, ha1, ha2, hD, hd, hdI, ?_, ?_, ?_⟩
    · refine ⟨fun z => (hasDerivAt_f c z).differentiableAt, ?_, mul_pos hb he,
        ⟨?_, fun j hj t htle => (hcoh j hj t htle).mono hsub⟩, ?_⟩
      · exact ⟨0, 1, fun heq => by
          have h := (f_eq_iff hc 0 1).mp heq
          obtain ⟨k, hk⟩ := h
          have hre := congrArg Complex.re hk
          simp [Complex.mul_re] at hre⟩
      · intro j hj
        have hu := (hi j hj).2.2.1
        exact ⟨⟨isOpen_ball, fun z hz => hu.1.2 z (hsub hz)⟩, hu.2.mono hsub⟩
      · rw [hz, ht.1]
        exact Set.eqOn_refl _ _
    · exact fun j hj => ⟨(hi j hj).2.1, (hi j hj).2.2.2.1.mono_left hsub⟩
    · intro k hk z hz'
      have h := hshift k hk (ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right hB2 he.le]) hz')
      change h₂ n (k + D n) z = h₂ n k ((τ n).symm (h₂ n (D n) z))
      rw [show (τ n).symm (h₂ n (D n) z) = relativeTerminalInv (y₀ n) (h₂ n (D n) z) from
        congrFun ht.2 _]
      exact h

  have hlimD : CompactConvergesOn F (fun _ => disk 0 b) (disk 0 b)
      (fun n => recordScaleMap (e n) (normalizedBranch (τ n) (h₂ n) (D n))) id := by
    apply record_compact_id _ hB2
    refine hconvD.congr ?_
    exact hchart.mono fun n hn z _ => by
      change relativeTerminalInv (y₀ n) (h₂ n (D n) ((e n : ℂ) * z)) / (e n : ℂ) =
        (τ n).symm (h₂ n (D n) ((e n : ℂ) * z)) / (e n : ℂ)
      exact congrArg (· / (e n : ℂ)) (congrFun hn.2 _).symm
  have hlimd : CompactConvergesOn F (fun _ => disk 0 b) (disk 0 b)
      (fun n => recordScaleMap (e n) (normalizedBranch (τ n) (h₂ n) (d n))) id := by
    intro K hK hsub
    refine ⟨Eventually.of_forall fun _ => hsub, ?_⟩
    refine (hconv₁.mono (hsub.trans ((ball_subset_ball hB1).trans ball_subset_closedBall))).congr ?_
    filter_upwards [hp, hmatch, hchart] with n hn hm ht z hz
    change relativeTerminalInv (y₀ n) (h₁ n (d n) ((e n : ℂ) * z)) / (e n : ℂ) =
      (τ n).symm (h₂ n (d n) ((e n : ℂ) * z)) / (e n : ℂ)
    rw [hm (recordScale_mem hn.1 (hsub hz))]
    exact congrArg (· / (e n : ℂ)) (congrFun ht.2 _).symm
  obtain ⟨s', hs', hlim', heq⟩ :=
    recognize_shorter_inverse_branch (ι := ℕ) F c Γ x q (fun _ => m) I D d e τ h₂ b b
      hΓ hb hb hlater hlimD (Or.inl ⟨b, hb, hlimd⟩)
  let s := min b s'
  have hs : 0 < s := lt_min hb hs'
  have hss : s ≤ s' := min_le_right _ _
  refine ⟨s, hs, ?_, record_compact_id hconvA ((min_le_left _ _).trans hB1), ?_⟩
  · intro K hK hsub
    refine ⟨Eventually.of_forall fun _ => hsub, ?_⟩
    refine (hlim' hK (hsub.trans (ball_subset_ball hss))).2.congr ?_
    exact hchart.mono fun n hn z _ => by
      change (τ n).symm (h₂ n (d n) ((e n : ℂ) * z)) / (e n : ℂ) =
        relativeTerminalInv (y₀ n) (h₂ n (d n) ((e n : ℂ) * z)) / (e n : ℂ)
      exact congrArg (· / (e n : ℂ)) (congrFun hn.2 _)
  · filter_upwards [hp, hchart, heq] with n hn ht heq' k hk z hz
    have h := heq'.1 k hk (ball_subset_ball (mul_le_mul_of_nonneg_right hss hn.1.le) hz)
    change h₂ n (k + d n) z = h₂ n k ((τ n).symm (h₂ n (d n) z)) at h
    change h₂ n (k + d n) z = h₂ n k (relativeTerminalInv (y₀ n) (h₂ n (d n) z))
    exact h.trans (congrArg (h₂ n k) (congrFun ht.2 _))

open private near_identity_disk_coverage dist_image_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem record_commutation_finish {B L K A : ℂ → ℂ} {t : ℝ}
    (ht : 0 < t) (hB : UnivalentOn (disk 0 t) B)
    (hclose : ∀ z ∈ disk 0 t, ‖B z - z‖ ≤ t / 100)
    (hinv : EqOn (A ∘ B) id (disk 0 t))
    (hfirst : EqOn L (K ∘ B) (disk 0 t))
    (hsecond : EqOn (A ∘ L) K (disk 0 t)) :
    EqOn L (K ∘ B) (disk 0 (t / 2)) ∧
      EqOn (A ∘ L) K (disk 0 (t / 2)) ∧ EqOn (L ∘ A) K (disk 0 (t / 2)) := by
  have hs : disk (0 : ℂ) (t / 2) ⊆ disk 0 t := ball_subset_ball (by linarith)
  refine ⟨hfirst.mono hs, hsecond.mono hs, ?_⟩
  intro z hz
  have ha : AnalyticOnNhd ℂ B (ball 0 t) :=
    (show DifferentiableOn ℂ B (ball 0 t) from
      fun z hz => (hB.1.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball
  obtain ⟨v, hv, rfl⟩ := near_identity_disk_coverage ht ha hB.2 hclose
    (ball_subset_ball (show t / 2 ≤ 7 * t / 8 by linarith) hz)
  have hi : A (B v) = v := hinv hv
  change L (A (B v)) = K (B v)
  rw [hi]
  exact hfirst hv

private theorem record_scaled_branch_eq {e : ℝ} {y : ℂ} {h₁ h₂ : ℂ → ℂ}
    {s : ℝ} (he : 0 < e) (hh : EqOn h₁ h₂ (disk 0 (s * e))) :
    EqOn (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₁))
      (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₂)) (disk 0 s) := by
  intro z hz
  simp only [recordScaleMap, Specs.YeChenExp.CWidthDef.affineInverseBranch, comp_apply, hh (recordScale_mem he hz)]

private theorem record_relative_forward_project {c : ℂ} {e : ℝ} {y : ℂ}
    {h₁ h₂ : ℂ → ℂ} {j : ℕ} {s : ℝ} (he : 0 < e) (hy : y ≠ 0)
    (hproj : EqOn ((Specs.YeChenExp.Exp.f c)^[j] ∘ h₁) h₂ (disk 0 (s * e))) :
    EqOn (recordScaleMap e (affineForwardIterate c j (relativeTerminal y) (relativeTerminalInv y)) ∘
      recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₁))
      (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₂)) (disk 0 s) := by
  intro z hz
  have hh : (Specs.YeChenExp.Exp.f c)^[j] (h₁ ((e : ℂ) * z)) = h₂ ((e : ℂ) * z) :=
    hproj (recordScale_mem he hz)
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  change relativeTerminalInv y ((Specs.YeChenExp.Exp.f c)^[j]
    (relativeTerminal y ((e : ℂ) * (relativeTerminalInv y (h₁ ((e : ℂ) * z)) / (e : ℂ))))) / (e : ℂ)
      = relativeTerminalInv y (h₂ ((e : ℂ) * z)) / (e : ℂ)
  rw [mul_div_cancel₀ _ he', (relativeTerminal_inverse y hy).2, hh]

private theorem record_relative_shift {e : ℝ} {y : ℂ} {h₁ h₂ h₃ : ℂ → ℂ}
    {s : ℝ} (he : 0 < e)
    (hh : EqOn h₁ (h₂ ∘ affineInverseBranch (relativeTerminalInv y) h₃) (disk 0 (s * e))) :
    EqOn (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₁))
      (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₂) ∘
        recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h₃)) (disk 0 s) := by
  intro z hz
  simp only [recordScaleMap, Specs.YeChenExp.CWidthDef.affineInverseBranch, comp_apply,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
  exact congrArg (fun w => relativeTerminalInv y w / (e : ℂ)) (hh (recordScale_mem he hz))

private theorem record_univalent_scaled_branch {e s : ℝ} {y : ℂ} {h : ℂ → ℂ}
    (he : 0 < e) (hy : y ≠ 0) (hh : UnivalentOn (disk 0 (s * e)) h) :
    UnivalentOn (disk 0 s) (recordScaleMap e (affineInverseBranch (relativeTerminalInv y) h)) := by
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  refine ⟨⟨isOpen_ball, ?_⟩, ?_⟩
  · intro z hz
    have hdiff := (hh.1.2 _ (recordScale_mem he hz)).comp z (differentiableAt_id.const_mul (e : ℂ))
    exact (((hdiff.sub_const y).div_const y).div_const (e : ℂ))
  · intro v hv w hw heq
    change ((h ((e : ℂ) * v) - y) / y) / (e : ℂ) =
      ((h ((e : ℂ) * w) - y) / y) / (e : ℂ) at heq
    exact mul_left_cancel₀ he' (hh.2 (recordScale_mem he hv) (recordScale_mem he hw)
      (sub_left_injective ((div_left_inj' hy).mp ((div_left_inj' he').mp heq))))

private theorem record_inverse_change_coords {r e : ℝ} {a y : ℂ} {h : ℕ → ℂ → ℂ}
    {j : ℕ} (hr : (r : ℂ) ≠ 0) (he : (e : ℂ) ≠ 0) (ha : a ≠ 0)
    (hy : (r : ℂ) * a = y) (hj : j ≠ 0) (z : ℂ) :
    recordInverse r e a h j z =
      a * recordScaleMap e (affineInverseBranch (relativeTerminalInv y) (h j)) (z / a) := by
  subst y
  have harg : (a + (e : ℂ) * z) / a - 1 = (e : ℂ) * (z / a) := by field_simp; ring
  simp only [recordInverse, Specs.YeChenExp.LMarkedBranches.rescaledHistoryBranch, hj,
    ite_false, harg, recordScaleMap, Specs.YeChenExp.CWidthDef.affineInverseBranch, comp_apply, Specs.YeChenExp.CWidthDef.relativeTerminalInv]
  field_simp

private theorem record_forward_change_coords {c : ℂ} {r e : ℝ} {a y : ℂ}
    (hr : r ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) (hy : (r : ℂ) * a = y) (j : ℕ) (z : ℂ) :
    recordForward c r e a j z =
      a * recordScaleMap e (affineForwardIterate c j (relativeTerminal y) (relativeTerminalInv y))
        (z / a) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  rw [recordForward_affine c hr he j]
  subst y
  have harg : (r : ℂ) * a * (1 + (e : ℂ) * (z / a)) = (r : ℂ) * a + (r : ℂ) * (e : ℂ) * z := by
    field_simp
  change ((Specs.YeChenExp.Exp.f c)^[j] ((r : ℂ) * a + (r : ℂ) * (e : ℂ) * z) -
    (r : ℂ) * a) / ((r : ℂ) * (e : ℂ)) =
    a * (((Specs.YeChenExp.Exp.f c)^[j] ((r : ℂ) * a * (1 + (e : ℂ) * (z / a))) -
      (r : ℂ) * a) / ((r : ℂ) * a) / (e : ℂ))
  rw [harg]
  field_simp

private theorem record_compact_mul_conjugate {ι : Type*} {F : Filter ι}
    {a : ι → ℂ} {f g : ι → ℂ → ℂ} {t s A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hs : s ≤ A * (t / 2))
    (hdata : ∀ᶠ p in F, A ≤ ‖a p‖ ∧ ‖a p‖ ≤ B ∧
      ∀ z ∈ disk 0 s, g p z = a p * f p (z / a p))
    (hf : CompactConvergesOn F (fun _ => disk 0 t) (disk 0 t) f id) :
    CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) g id := by
  intro K hK hsub
  refine ⟨Eventually.of_forall fun _ => hsub, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have hconv := (hf (isCompact_closedBall 0 (t / 2))
    (closedBall_subset_ball (half_lt_self ht))).2
  filter_upwards [hdata, Metric.tendstoUniformlyOn_iff.mp hconv (ε / B) (div_pos hε hB)]
    with p hp hclose z hz
  have hne : a p ≠ 0 := norm_pos_iff.mp (hA.trans_le hp.1)
  have hzs : z / a p ∈ closedBall (0 : ℂ) (t / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_div]
    exact (div_le_iff₀ (hA.trans_le hp.1)).2 <|
      ((mem_ball_zero_iff.mp (hsub hz)).le.trans hs).trans
        (mul_comm A (t / 2) ▸ mul_le_mul_of_nonneg_left hp.1 (half_pos ht).le)
  have hlt : ‖z / a p - f p (z / a p)‖ < ε / B :=
    by simpa only [dist_eq_norm, id_eq] using hclose _ hzs
  have hzmul : a p * (z / a p) = z := mul_div_cancel₀ z hne
  have heq : dist (id z) (g p z) = ‖a p‖ * ‖z / a p - f p (z / a p)‖ := by
    rw [dist_eq_norm, id_eq, hp.2.2 z (hsub hz), ← norm_mul, mul_sub, hzmul]
  rw [heq]
  exact (mul_lt_mul_of_pos_left hlt (hA.trans_le hp.1)).trans_le <| by
    calc
      ‖a p‖ * (ε / B) ≤ B * (ε / B) :=
        mul_le_mul_of_nonneg_right hp.2.1 (by positivity)
      _ = ε := mul_div_cancel₀ _ hB.ne'

private theorem record_compact_decode {U V : FreeUltrafilter} {f : ℕ → ℂ → ℂ}
    {t : ℝ} (h : CompactConvergesOn (historyFilter U (some V)) (fun _ => disk 0 t)
      (disk 0 t) f id) :
    CompactConvergesOn (jointFilter (freeFilter V) (freeFilter U)) (fun _ => disk 0 t)
      (disk 0 t) (f ∘ Nat.pairEquiv) id := by
  intro K hK hsub
  refine ⟨Eventually.of_forall fun _ => hsub, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  exact eventually_map.mp (Metric.tendstoUniformlyOn_iff.mp (h hK hsub).2 ε hε)

private theorem record_relative_commutes {ι : Type*} {F : Filter ι}
    {c : ℂ} {e : ι → ℝ} {y : ι → ℂ} {l d : ι → ℕ}
    {h h₂ : ι → ℕ → ℂ → ℂ} {t : ℝ}
    (ht : 0 < t)
    (hdata : ∀ᶠ p in F,
      0 < e p ∧ y p ≠ 0 ∧ 1 ≤ d p ∧ d p < l p ∧
      (∀ j, 1 ≤ j → j ≤ l p → EqOn (h₂ p j) (h p j) (disk 0 (t * e p))) ∧
      UnivalentOn (disk 0 (t * e p)) (h₂ p (d p)) ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[d p] ∘ h₂ p (d p)) (relativeTerminal (y p))
        (disk 0 (t * e p)) ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[d p] ∘ h₂ p (l p)) (h₂ p (l p - d p))
        (disk 0 (t * e p)) ∧
      EqOn (h₂ p (l p)) (h₂ p (l p - d p) ∘
        affineInverseBranch (relativeTerminalInv (y p)) (h₂ p (d p))) (disk 0 (t * e p)))
    (hconv : CompactConvergesOn F (fun _ => disk 0 t) (disk 0 t)
      (fun p => recordScaleMap (e p) (affineInverseBranch (relativeTerminalInv (y p)) (h₂ p (d p)))) id) :
    let B p j := recordScaleMap (e p) (affineInverseBranch (relativeTerminalInv (y p)) (h p j))
    let A p := recordScaleMap (e p) (affineForwardIterate c (d p)
      (relativeTerminal (y p)) (relativeTerminalInv (y p)))
    CompactConvergesOn F (fun _ => disk 0 t) (disk 0 t) (fun p => B p (d p)) id ∧
    ∀ᶠ p in F,
      EqOn (B p (l p)) (B p (l p - d p) ∘ B p (d p)) (disk 0 (t / 4)) ∧
      EqOn (A p ∘ B p (l p)) (B p (l p - d p)) (disk 0 (t / 4)) ∧
      EqOn (B p (l p) ∘ A p) (B p (l p - d p)) (disk 0 (t / 4)) := by
  intro B A
  let B₂ p j := recordScaleMap (e p) (affineInverseBranch (relativeTerminalInv (y p)) (h₂ p j))
  have hmatch : ∀ᶠ p in F, ∀ j, 1 ≤ j → j ≤ l p → EqOn (B₂ p j) (B p j) (disk 0 t) :=
    hdata.mono fun p hp j hj hjl => record_scaled_branch_eq hp.1 (hp.2.2.2.2.1 j hj hjl)
  refine ⟨fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, (hconv hK hsub).2.congr ?_⟩, ?_⟩
  · filter_upwards [hdata, hmatch] with p hp hm
    exact (hm _ hp.2.2.1 hp.2.2.2.1.le).mono hsub
  have hnear := (hconv (isCompact_closedBall 0 (t / 2)) (closedBall_subset_ball (half_lt_self ht))).2
  have ht' : 0 < t / 2 := half_pos ht
  filter_upwards [hdata, hmatch, Metric.tendstoUniformlyOn_iff.mp hnear (t / 200) (by positivity)] with
    p hp hm hclose
  obtain ⟨he, hy, hd, hdl, _, hu, hinv, hproj, hshift⟩ := hp
  have hsmall : disk (0 : ℂ) (t / 2) ⊆ disk 0 t := ball_subset_ball (half_le_self ht.le)
  have hBm := hm (d p) hd hdl.le
  have hLm := hm (l p) (by omega) le_rfl
  have hKm := hm (l p - d p) (by omega) (Nat.sub_le _ _)
  have hu' := record_univalent_scaled_branch he hy hu
  have hcl : ∀ z ∈ disk (0 : ℂ) (t / 2), ‖B₂ p (d p) z - z‖ ≤ t / 200 := by
    intro z hz
    have h := hclose z (ball_subset_closedBall hz)
    rw [dist_comm, dist_eq_norm, id_eq] at h
    exact h.le
  have hBa : EqOn (A p ∘ B₂ p (d p)) id (disk 0 t) := by
    have hh := record_relative_forward_project he hy hinv
    intro z hz
    have hv := hh hz
    change A p (B₂ p (d p) z) = _ at hv
    change A p (B₂ p (d p) z) = z
    rw [hv]
    change relativeTerminalInv (y p) (relativeTerminal (y p) ((e p : ℂ) * z)) / (e p : ℂ) = z
    rw [(relativeTerminal_inverse _ hy).1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
  have hLf := record_relative_shift he hshift
  have hLa := record_relative_forward_project he hy hproj
  have hBmoves : MapsTo (B₂ p (d p)) (disk 0 (t / 2)) (disk 0 t) := by
    intro z hz
    exact ball_subset_ball (show t / 2 + t / 200 ≤ t by linarith) (dist_image_lt hz (hcl z hz))
  have hB : UnivalentOn (disk 0 (t / 2)) (B p (d p)) := by
    refine ⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩
    · exact ((hu'.1.2 z (hsmall hz)).congr_of_eventuallyEq
        (by
          filter_upwards [isOpen_ball.mem_nhds (hsmall hz)] with w hw
          exact (hBm hw).symm))
    · intro z hz w hw eq
      apply hu'.2 (hsmall hz) (hsmall hw)
      change B₂ p (d p) z = B₂ p (d p) w
      rwa [hBm (hsmall hz), hBm (hsmall hw)]
  have hBainv : EqOn (A p ∘ B p (d p)) id (disk 0 (t / 2)) := by
    intro z hz
    exact (congrArg (A p) (hBm (hsmall hz)).symm).trans (hBa (hsmall hz))
  have hLshift : EqOn (B p (l p)) (B p (l p - d p) ∘ B p (d p)) (disk 0 (t / 2)) := by
    intro z hz
    change B p (l p) z = B p (l p - d p) (B p (d p) z)
    rw [← hLm (hsmall hz), ← hBm (hsmall hz), ← hKm (hBmoves hz)]
    exact hLf (hsmall hz)
  have hLproj : EqOn (A p ∘ B p (l p)) (B p (l p - d p)) (disk 0 (t / 2)) := by
    intro z hz
    change A p (B p (l p) z) = B p (l p - d p) z
    rw [← hLm (hsmall hz), ← hKm (hsmall hz)]
    exact hLa (hsmall hz)
  have h := record_commutation_finish ht' hB
    (fun z hz => by rw [← hBm (hsmall hz)]; exact (hcl z hz).trans (by linarith))
    hBainv hLshift hLproj
  simpa only [show (t / 2) / 2 = t / 4 by ring] using h

private theorem record_marked_crossing
    (cross : Specs.YeChenExp.LSmallCrossing.smallCrossing_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    (reg : Specs.YeChenExp.MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ)
    (scale : IsScale U r) (src : FirstEntrySource c Γ μ E) (entry : IsEntryRadius c U r α)
    (νlim : IsEntryDistributionLimit c U r α E ν) {m : ℕ} {w : ℂ} {x : ℕ → ℂ}
    (marked : IsMarkedEntrySequence c U r α E ν w x)
    (e : ℕ × ℕ → ℝ) (factor : ℝ) (hfactor : 0 < factor) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let W n := relativeWidth c Γ (x n) (Q n) m
    (∀ᶠ p in F, 1 ≤ Q p.2 ∧ PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧ 0 < e p) →
    Tendsto e F (𝓝 0) →
    Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) →
    ∃ h' I' D' b', RecordWidthBand (historyFilter U (some V)) c Γ
      (record_encoded (fun p => x p.2)) (record_encoded (fun p => Q p.2))
      m (record_encoded (fun p => factor * e p)) h' I' D' b' := by
  intro F Q W hb helim htail
  have hc : c ≠ 0 := reg.1.1
  have hα : 0 < α := zero_lt_one.trans entry.1.1
  obtain ⟨δ, hδ, hent⟩ := firstEntryRecordBounds hc src entry 1 zero_lt_one
  have hlow : ∀ᶠ n in freeFilter U, ∀ j, 1 ≤ j → j ≤ Q n →
      α * r n ≤ ‖lagPoint c (x n) (Q n) j‖ := by
    filter_upwards [scale.2.eventually_lt_const hδ] with n hn j hj hjQ
    have hlt : Q n - j < Q n := by omega
    exact ((hent n (scale.1 n) hn (x n) (marked.2.1 n)).1 (Q n - j) hlt).le
  let x' := record_encoded (fun p => x p.2)
  let q' := record_encoded (fun p => Q p.2)
  have hy : Tendsto (fun p => lagPoint c (x p.2) (Q p.2) 0 / (r p.2 : ℂ)) F (𝓝 w) :=
    tendsto_record_inner marked.2.2
  have hsmall : ∀ᶠ p in F, W p.2 (Q p.2) / e p < factor := htail.eventually_lt_const hfactor
  have hdata : ∀ᶠ p in F,
      1 ≤ Q p.2 ∧ PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧
      0 < factor * e p ∧ W p.2 (Q p.2) < factor * e p ∧
      ∀ j, 1 ≤ j → j ≤ Q p.2 → α * r p.2 ≤ ‖lagPoint c (x p.2) (Q p.2) j‖ := by
    filter_upwards [hb, hsmall, eventual_record_inner (V := V) hlow] with p hp hs hd
    exact ⟨hp.1, hp.2.1, mul_pos hfactor hp.2.2, (div_lt_iff₀ hp.2.2).mp hs, hd⟩
  have hfactorlim : Tendsto (fun p => factor * e p) F (𝓝 0) := by
    simpa only [mul_zero] using helim.const_mul factor
  have hcdata := record_eventually_encoded.2 hdata
  have hcy := record_tendsto_encoded.2 hy
  have hclim := record_tendsto_encoded.2 hfactorlim
  exact record_small_width_band cross reg boundary scale src entry νlim marked.1 hα hcdata hcy hclim

set_option maxHeartbeats 2500000 in
/-- Compactness and commutation at a strict return record, conditional on the
marked-branch bounds, the small crossing, and the record threshold estimate. -/
theorem closestReturnCommutes_conditional
    (branch : Specs.YeChenExp.LBranchBounds.markedRescaledBranchBounds_type)
    (cross : Specs.YeChenExp.LSmallCrossing.smallCrossing_type)
    (threshold : Specs.YeChenExp.LThreshold.closestReturnThreshold_type) :
    Specs.YeChenExp.LRecordCommute.closestReturnCommutes_type := by
  intro c Γ E μ U r α ν reg boundary scale src entry νlim m w x marked V l u F Q a Δ e
    hrecord hΔ hu
  obtain ⟨_, _, helim, _, _, htail, _, huratio⟩ :=
    threshold reg boundary scale src entry νlim m marked V l u hrecord hΔ hu
  have hl : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 :=
    eventually_curry_iff.2 (Eventually.of_forall fun i =>
      (hrecord i).2.mono fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨ρ, h, H, b, C, R, g, hH, hb, hC, hR, hmarked, hnormal, hg0, hg, hglim⟩ :=
    marked_record_inverse_limit branch reg boundary scale src entry m marked l u (V := V)
      hl helim (hu.mono fun _ hp => hp.2.1) huratio
  let W n := relativeWidth c Γ (x n) (Q n) m
  let y₀ n := lagPoint c (x n) (Q n) 0
  let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
  let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
  have hae (n : ℕ) : (r n : ℂ) * a n = y₀ n := by
    have hn := rescaledLagPoint_firstEntry c r α n (x n)
    change y₀ n / (r n : ℂ) = a n at hn
    rw [← hn, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale.1 n).ne')]
  have hcenter (n : ℕ) : Specs.YeChenExp.LMarkedBranches.rescaledLagPoint c (x n) (r n) (Q n) 0 = a n :=
    rescaledLagPoint_firstEntry c r α n (x n)
  have hc : c ≠ 0 := reg.1.1
  have hα : 0 < α := zero_lt_one.trans entry.1.1
  have hw : ‖w‖ = α := (entrySupportCircle hc src scale entry νlim).2.2.2 marked.1
  have hAlim : Tendsto (fun n => ‖a n‖) (freeFilter U) (𝓝 α) := hw ▸ marked.2.2.norm
  let K := α + 1
  let k := α / 2
  have hk : 0 < k := half_pos hα
  have hK : 0 < K := by dsimp [K]; positivity
  have hA_bounds : ∀ᶠ n in freeFilter U, k ≤ ‖a n‖ ∧ ‖a n‖ ≤ K :=
    ((hAlim.eventually_const_lt (half_lt_self hα)).and
      (hAlim.eventually_lt_const (lt_add_one α))).mono fun _ hp => ⟨hp.1.le, hp.2.le⟩
  let F' := historyFilter U (some V)
  let x' := record_encoded (fun p => x p.2)
  let q' := record_encoded (fun p => Q p.2)
  let e' := record_encoded e
  have base : ∀ᶠ p in F, 1 ≤ Q p.2 ∧ PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧ 0 < e p := by
    filter_upwards [hl, eventual_record_inner (V := V) hmarked, hnormal] with p hp hm hn
    exact ⟨hp.1.trans hp.2, hm.1.1, hn.1⟩
  have hcross (factor : ℝ) (hfactor : 0 < factor) :
      ∃ h' I' D' b', RecordWidthBand F' c Γ x' q' m (fun n => factor * e' n) h' I' D' b' :=
    record_marked_crossing cross reg boundary scale src entry νlim marked e factor hfactor base helim htail
  obtain ⟨h₁, I₁, d', b₁, hbefore⟩ := hcross 2 (by norm_num)
  obtain ⟨h₂, I, D, b₂, hafter'⟩ := hcross (1 / 4) (by norm_num)
  have hafter : RecordWidthBand F' c Γ x' q' m (fun n => e' n / 4) h₂ I D b₂ := by
    simpa only [show ∀ z : ℝ, 1 / 4 * z = z / 4 by intro z; ring] using hafter'
  let d := d' ∘ Nat.pairEquiv
  let J := I ∘ Nat.pairEquiv
  let T := D ∘ Nat.pairEquiv
  let h₂p := h₂ ∘ Nat.pairEquiv
  have hbeforeP := eventually_map.mp (show ∀ᶠ n in map Nat.pairEquiv F, _ from hbefore.band)
  have hafterP := eventually_map.mp (show ∀ᶠ n in map Nat.pairEquiv F, _ from hafter.band)
  have horder : ∀ᶠ p in F, 1 ≤ d p ∧ d p < l p ∧ l p < J p := by
    filter_upwards [hnormal, hbeforeP, hafterP] with p hp h₁p h₂p'
    have h₁p' : 0 < d p ∧ 2 * e p ≤ W p.2 (I₁ (Nat.pairEquiv p) + d p) := by
      simpa only [e', x', q', d, record_encoded, comp_apply, record_unpair_pair] using
        And.intro h₁p.2.1 h₁p.2.2.2.2.2.2.1
    have h₂p'' : W p.2 (J p) ≤ 2 * (e p / 4) := by
      simpa only [e', x', q', J, record_encoded, comp_apply, record_unpair_pair] using
        h₂p'.2.2.2.2.2.1
    exact record_band_order (record_width_antitone c Γ (x p.2) (Q p.2) m)
      hp.1 rfl h₁p'.1 h₁p'.2 h₂p''
  have hprepare : ∀ᶠ n in F', 0 < e' n ∧ lagPoint c (x' n) (q' n) 0 ≠ 0 ∧
      PuzzleAdmissible c Γ (x' n) (q' n) m ∧ d' n < I n := by
    have hprep : ∀ᶠ p in F, 0 < e p ∧ y₀ p.2 ≠ 0 ∧
        PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧ d p < J p := by
      filter_upwards [base, horder, eventual_record_inner (V := V) hmarked] with p hp ho hm
      exact ⟨hp.2.2, hm.1.2.1, hp.2.1, ho.2.1.trans ho.2.2⟩
    have he := record_eventually_encoded.2 hprep
    simpa only [x', q', e', y₀, F', record_encoded, comp_apply, d, J, record_pair_unpair] using he
  obtain ⟨s₀, hs₀, hconv₂', hconvA', hshift'⟩ :=
    record_recognize_crossings hc boundary hbefore hafter hprepare
  let B₂ p j := recordScaleMap (e p) (affineInverseBranch (relativeTerminalInv (y₀ p.2)) (h₂p p j))
  let B p j := recordScaleMap (e p) (affineInverseBranch (relativeTerminalInv (y₀ p.2)) (h p.2 j))
  let P p := recordScaleMap (e p) (affineForwardIterate c (d p)
    (relativeTerminal (y₀ p.2)) (relativeTerminalInv (y₀ p.2)))
  have hconv₂ : CompactConvergesOn F (fun _ => disk 0 s₀) (disk 0 s₀) (fun p => B₂ p (d p)) id := by
    simpa only [B₂, h₂p, e', x', q', d, record_encoded, Function.comp_def, record_unpair_pair] using
      (record_compact_decode (U := U) (V := V) hconv₂')
  have hconvP : CompactConvergesOn F (fun _ => disk 0 s₀) (disk 0 s₀) P id := by
    simpa only [P, e', x', q', d, record_encoded, Function.comp_def, record_unpair_pair] using
      (record_compact_decode (U := U) (V := V) hconvA')
  have hshiftP := eventually_map.mp (show ∀ᶠ n in map Nat.pairEquiv F, _ from hshift')
  let t := min s₀ (min (b / K) (b₂ / 4))
  have ht : 0 < t := lt_min hs₀ (lt_min (div_pos hb hK) (by linarith [hafter.radius_pos]))
  have ht₀ : t ≤ s₀ := min_le_left _ _
  have ht₁ : t ≤ b / K := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ b₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have htdata : ∀ᶠ p in F,
      0 < e p ∧ y₀ p.2 ≠ 0 ∧ 1 ≤ d p ∧ d p < l p ∧
      (∀ j, 1 ≤ j → j ≤ l p → EqOn (h₂p p j) (h p.2 j) (disk 0 (t * e p))) ∧
      UnivalentOn (disk 0 (t * e p)) (h₂p p (d p)) ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[d p] ∘ h₂p p (d p)) (relativeTerminal (y₀ p.2))
        (disk 0 (t * e p)) ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[d p] ∘ h₂p p (l p)) (h₂p p (l p - d p))
        (disk 0 (t * e p)) ∧
      EqOn (h₂p p (l p)) (h₂p p (l p - d p) ∘
        affineInverseBranch (relativeTerminalInv (y₀ p.2)) (h₂p p (d p))) (disk 0 (t * e p)) := by
    filter_upwards [base, eventual_record_inner (V := V) hmarked, hl, horder, hafterP,
      hshiftP, eventual_record_inner (V := V) hA_bounds, helim.eventually_lt_const zero_lt_one]
      with p hp hm hl' ho ha' hs' ha he1
    have hep := hp.2.2
    have hy := hm.1.2.1
    have hsub₂ : disk (0 : ℂ) (t * e p) ⊆ disk 0 ((2 * b₂) * (e p / 4)) :=
      ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right ht₂ hep.le, mul_pos hafter.radius_pos hep])
    have hsub₀ : disk (0 : ℂ) (t * e p) ⊆ disk 0 (s₀ * e p) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right ht₀ hep.le)
    have hρ (j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l p) : t * e p ≤ ρ p.2 j := by
      have hmin : e p ≤ min 1 (W p.2 j) := le_min he1.le
        (record_width_antitone c Γ (x p.2) (Q p.2) m hjl)
      have hbound := (hm.2.2 j hj (hjl.trans hl'.2)).2.2.1
      rw [hcenter] at hbound
      have hρpos := (hm.1.2.2.2 j hj (hjl.trans hl'.2)).1
      have hKT : t * K ≤ b := (le_div_iff₀ hK).mp ht₁
      apply (mul_le_mul_iff_right₀ hK).mp
      calc
        K * (t * e p) = (t * K) * e p := by ring
        _ ≤ b * e p := mul_le_mul_of_nonneg_right hKT hep.le
        _ ≤ b * min 1 (W p.2 j) := mul_le_mul_of_nonneg_left hmin hb.le
        _ ≤ ‖a p.2‖ * ρ p.2 j := hbound
        _ ≤ K * ρ p.2 j := mul_le_mul_of_nonneg_right ha.2 hρpos.le
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, hcoh, _⟩ := ha'
    have hlag (j : ℕ) (hj : j ≤ l p) :
        IsLagInverse c (lagPiece c Γ (x p.2) (Q p.2) m j) j
          (lagPoint c (x p.2) (Q p.2) j) (relativeTerminal (y₀ p.2))
          ((2 * b₂) * (e p / 4)) (h₂p p j) := by
      simpa only [h₂p, x', q', e', record_encoded, comp_apply, record_unpair_pair] using
        hi j (by change j ≤ J p + T p; omega)
    obtain ⟨_, _, hUd, _, hid⟩ := hlag (d p) ho.2.1.le
    refine ⟨hep, hy, ho.1, ho.2.1, ?_,
      ⟨⟨isOpen_ball, fun z hz => hUd.1.2 z (hsub₂ hz)⟩, hUd.2.mono hsub₂⟩,
      hid.mono hsub₂, ?_, ?_⟩
    · intro j hj hjl
      obtain ⟨_, hmark₂, hu₂, _, hinv₂⟩ := hlag j hjl
      obtain ⟨_, hmark, hu', _, hinv⟩ := hm.1.2.2.2 j hj (hjl.trans hl'.2)
      have hsub : disk (0 : ℂ) (t * e p) ⊆ disk 0 (ρ p.2 j) := ball_subset_ball (hρ j hj hjl)
      exact record_branch_agrees hc (mul_pos ht hep) (hmark₂.trans hmark.symm)
        ⟨isOpen_ball, fun z hz => hu₂.1.2 z (hsub₂ hz)⟩
        ⟨isOpen_ball, fun z hz => hu'.1.2 z (hsub hz)⟩ (hinv₂.mono hsub₂) (hinv.mono hsub)
    · have hco := hcoh (l p) (by change l p ≤ J p + T p; omega) (l p - d p) (Nat.sub_le _ _)
      have htime : l p - (l p - d p) = d p := by omega
      have he' : e' (Nat.pairEquiv p) = e p := by simp only [e', record_encoded, comp_apply, record_unpair_pair]
      rw [he', htime] at hco
      exact hco.mono hsub₂
    · have hs := hs' (l p - d p) (by change l p - d p ≤ J p - d p; omega)
      have htime : l p - d p + d p = l p := by omega
      change EqOn (h₂p p (l p - d p + d p)) (h₂p p (l p - d p) ∘
        affineInverseBranch (relativeTerminalInv (lagPoint c (x' (Nat.pairEquiv p)) (q' (Nat.pairEquiv p)) 0))
          (h₂p p (d p))) (disk 0 (s₀ * e' (Nat.pairEquiv p))) at hs
      simp only [htime, e', x', q', record_encoded, comp_apply, record_unpair_pair] at hs
      exact hs.mono hsub₀
  have restrict_compact {f : ℕ × ℕ → ℂ → ℂ} (hf : CompactConvergesOn F (fun _ => disk 0 s₀)
      (disk 0 s₀) f id) :
      CompactConvergesOn F (fun _ => disk 0 t) (disk 0 t) f id :=
    fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, (hf hK (hsub.trans (ball_subset_ball ht₀))).2⟩
  obtain ⟨hconvB, hcomm⟩ := record_relative_commutes ht htdata (restrict_compact hconv₂)
  let s := min R (k * (t / 4))
  have hs : 0 < s := lt_min hR (by positivity)
  have hsR : s ≤ R := min_le_left _ _
  have hst : s ≤ k * (t / 4) := min_le_right _ _
  have hst' : s ≤ k * (t / 2) :=
    hst.trans (mul_le_mul_of_nonneg_left (by linarith) hk.le)
  have hcoord : ∀ᶠ p in F, k ≤ ‖a p.2‖ ∧ ‖a p.2‖ ≤ K ∧
      (∀ j, 1 ≤ j → ∀ z, G p j z = a p.2 * B p j (z / a p.2)) ∧
      ∀ z, A p (d p) z = a p.2 * P p (z / a p.2) := by
    filter_upwards [eventual_record_inner (V := V) hA_bounds, hnormal] with p hp hn
    have ha0 : a p.2 ≠ 0 := norm_pos_iff.mp (hk.trans_le hp.1)
    have hr := (scale.1 p.2).ne'
    have he := hn.1.ne'
    exact ⟨hp.1, hp.2, fun j hj z => record_inverse_change_coords
      (Complex.ofReal_ne_zero.mpr hr) (Complex.ofReal_ne_zero.mpr he) ha0 (hae p.2) (by omega) z,
      record_forward_change_coords hr he ha0 (hae p.2) (d p)⟩
  refine ⟨ρ, h, d, R, s, 8, g, hs, hsR, by norm_num, hmarked.mono (fun _ hh => hh.1), ?_,
    hg0, hg, hglim, ?_, ?_, ?_⟩
  · filter_upwards [hnormal, horder] with p hp ho
    exact ⟨hp.1, ho.1, ho.2.1, hp.2⟩
  · apply record_compact_mul_conjugate (a := fun p => a p.2) hk hK ht hst' _ hconvB
    filter_upwards [hcoord, horder] with p hp ho
    exact ⟨hp.1, hp.2.1, fun z _ => hp.2.2.1 _ ho.1 z⟩
  · apply record_compact_mul_conjugate (a := fun p => a p.2) hk hK ht hst' _ (restrict_compact hconvP)
    exact hcoord.mono fun _ hp => ⟨hp.1, hp.2.1, fun z _ => hp.2.2.2 z⟩
  · filter_upwards [hcoord, horder, hcomm] with p hp ho hcom
    have ha0 : a p.2 ≠ 0 := norm_pos_iff.mp (hk.trans_le hp.1)
    have hmem : ∀ z ∈ disk 0 s, z / a p.2 ∈ disk 0 (t / 4) := by
      intro z hz
      apply mem_ball_zero_iff.mpr
      rw [norm_div]
      exact (div_lt_iff₀ (hk.trans_le hp.1)).mpr ((mem_ball_zero_iff.mp hz).trans_le
        (hst.trans (by nlinarith [mul_nonneg (show 0 ≤ t / 4 by positivity) (sub_nonneg.mpr hp.1)])))
    have h₁ := hp.2.2.1 (d p) ho.1
    have h₂ := hp.2.2.1 (l p) (by omega)
    have h₃ := hp.2.2.1 (l p - d p) (by omega)
    have h₄ := hp.2.2.2
    refine ⟨?_, ?_, ?_⟩ <;> intro z hz
    · change G p (l p) z = G p (l p - d p) (G p (d p) z)
      rw [h₂, h₃, h₁, mul_div_cancel_left₀ _ ha0]
      exact congrArg (a p.2 * ·) (hcom.1 (hmem z hz))
    · change A p (d p) (G p (l p) z) = G p (l p - d p) z
      rw [h₄, h₂, h₃, mul_div_cancel_left₀ _ ha0]
      exact congrArg (a p.2 * ·) (hcom.2.1 (hmem z hz))
    · change G p (l p) (A p (d p) z) = G p (l p - d p) z
      rw [h₂, h₄, h₃, mul_div_cancel_left₀ _ ha0]
      exact congrArg (a p.2 * ·) (hcom.2.2 (hmem z hz))

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnCommutes» : _root_.«Specs».«YeChenExp».«LRecordCommute».«closestReturnCommutes_type» :=
  @_root_.«YeChenExp».«closestReturnCommutes_conditional» (@_root_.«YeChenExp».«markedRescaledBranchBounds») (@_root_.«YeChenExp».«smallCrossing») (@_root_.«YeChenExp».«closestReturnThreshold»)

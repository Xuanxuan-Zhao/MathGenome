import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCommonContinuation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Asymptotics.Lemmas
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCommonShift
noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped Asymptotics ENNReal Topology

namespace YeChenExp
open Specs.YeChenExp.LCommonContinuation
open Specs.YeChenExp.LCommonShift
open Specs.YeChenExp.Limits
open Specs.YeChenExp.LMarkedBranches
open Specs.YeChenExp.CHeightDef

/-- Restore agreement on the full disk after each application of the shift. -/
private theorem extend_shift_equality {w : ℂ} {R : ℝ} (hR : 0 < R)
    {d k : ℕ} (hd : 0 < d) {g g' : ℕ → ℂ → ℂ}
    (hg : ∀ j ≤ k, UnivalentOn (disk w R) (g j))
    (hg' : ∀ j ≤ k, UnivalentOn (disk w R) (g' j))
    (hsmall : MapsTo (g d) (disk w (R / 2)) (disk w R))
    (hbase : ∀ j ≤ d, EqOn (g j) (g' j) (disk w R))
    (hstep : ∀ j ≤ k - d,
      EqOn (g (j + d)) (g j ∘ g d) (disk w R) ∧
      EqOn (g' (j + d)) (g' j ∘ g d) (disk w R)) :
    ∀ j ≤ k, EqOn (g j) (g' j) (disk w R) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h : j ≤ d
    · exact hbase j h
    have hlt : j - d < j := by omega
    have he := ih (j - d) hlt (by omega)
    obtain ⟨hs, hs'⟩ := hstep (j - d) (by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ j)] at hs hs'
    have hhalf : EqOn (g j) (g' j) (disk w (R / 2)) := by
      intro z hz
      have hz' : z ∈ disk w R := ball_subset_ball (by linarith) hz
      exact (hs hz').trans ((he (hsmall hz)).trans (hs' hz').symm)
    have ha (f : ℂ → ℂ) (hf : UnivalentOn (disk w R) f) :
        AnalyticOnNhd ℂ f (disk w R) :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hf.1.2 z hz).differentiableWithinAt) isOpen_ball
    exact (ha _ (hg j hj)).eqOn_of_preconnected_of_eventuallyEq
      (ha _ (hg' j hj)) (convex_ball w R).isPreconnected (mem_ball_self hR)
      (Filter.mem_of_superset (ball_mem_nhds w (half_pos hR)) hhalf)

private theorem shift_maps_half {ι : Type*} {F : Filter ι} {e : ι → ℝ}
    {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (he : ∀ᶠ p in F, 0 < e p)
    {g : ι → ℂ → ℂ}
    (hg : CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
      (fun p z => (g p (w + (e p : ℂ) * z) - w) / (e p : ℂ)) id) :
    ∀ᶠ p in F, MapsTo (g p) (disk w (ρ * e p / 2)) (disk w (ρ * e p)) := by
  have hu := (hg (isCompact_closedBall (0 : ℂ) (ρ / 2))
    (closedBall_subset_ball (by linarith : ρ / 2 < ρ))).2
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp hu (ρ / 2) (half_pos hρ)] with p hp hclose
  intro z hz
  have hcast : (e p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let u := (z - w) / (e p : ℂ)
  have hzu : w + (e p : ℂ) * u = z := by dsimp [u]; field_simp; ring
  have hn (v : ℂ) : ‖(v - w) / (e p : ℂ)‖ = dist v w / e p := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, dist_eq_norm]
  have hzu' : ‖u‖ ≤ ρ / 2 := by
    change dist z w < _ at hz
    rw [hn]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hh := hclose u (mem_closedBall_zero_iff.mpr hzu')
  rw [hzu] at hh
  change dist u ((g p z - w) / (e p : ℂ)) < ρ / 2 at hh
  rw [dist_comm] at hh
  have hb := norm_le_norm_sub_add ((g p z - w) / (e p : ℂ)) u
  rw [← dist_eq_norm, hn] at hb
  change dist (g p z) w < _
  exact (div_lt_iff₀ hp).mp (by linarith)

private theorem crossing_agreement
    {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ} {m : ℕ} {w : ℂ}
    {F : Filter (ℕ × ℕ)} {e : (ℕ × ℕ) → ℝ}
    {X X' : (ℕ × ℕ) → ℂ} {Q Q' I I' D D' : (ℕ × ℕ) → ℕ}
    {g g' : (ℕ × ℕ) → ℕ → ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (he : ∀ᶠ p in F, 0 < e p)
    (h : CrossingBranches c Γ r m w F e X Q I D g ρ)
    (h' : CrossingBranches c Γ r m w F e X' Q' I' D' g' ρ)
    (hnear : CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
      (widthChartMap w e (fun p => g p (min (D p) (D' p)))) id)
    (hshift : ∀ᶠ p in F,
      let k := min (I p) (I' p)
      let d := min (D p) (D' p)
      let B := disk w (ρ * e p)
      0 < d ∧
      (∀ j ≤ d, EqOn (g p j) (g' p j) B) ∧
      (∀ j ≤ k - d, EqOn (g p (j + d)) (g p j ∘ g p d) B ∧
        EqOn (g' p (j + d)) (g' p j ∘ g p d) B)) :
    ∀ᶠ p in F,
      let k := min (I p) (I' p)
      (∀ j ≤ k, EqOn (g p j) (g' p j) (disk w (ρ * e p))) ∧
      lagPiece c Γ (X p) (Q p) m k = lagPiece c Γ (X' p) (Q' p) m k := by
  filter_upwards [he, h.1, h'.1, shift_maps_half hρ he hnear, hshift] with p hp hp₁ hp₂ hm hs
  let k := min (I p) (I' p)
  have hk₁ : k ≤ I p + D p := le_trans (min_le_left ..) (Nat.le_add_right ..)
  have hk₂ : k ≤ I' p + D' p := le_trans (min_le_right ..) (Nat.le_add_right ..)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ha, _, hg⟩ := hp₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hg'⟩ := hp₂
  have hag := extend_shift_equality (mul_pos hρ hp) hs.1
    (fun j hj => (hg j (hj.trans hk₁)).1) (fun j hj => (hg' j (hj.trans hk₂)).1)
    hm hs.2.1 hs.2.2
  refine ⟨hag, ?_⟩
  have hm₁ := (hg k hk₁).2.2.1 ha
  have hm₂ := (hg' k hk₂).2.2.1 ha
  change (r p.2 : ℂ) * g' p k _ ∈ _ at hm₂
  rw [← hag k le_rfl ha] at hm₂
  exact (connectedComponentIn_eq hm₁).trans (connectedComponentIn_eq hm₂).symm


open D12Complex (HolomorphicOn BiholomorphicPair)
open private disk_connected unitDisk_hyperbolic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private plane_cover_of_pair disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws

private theorem riemann_hyperbolic {P : Set ℂ} {y : ℂ} (hy : IsRiemannComponent P y) :
    IsHyperbolicComponent P y := by
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hy
  exact ⟨hy.1, _, plane_cover_of_pair hp, h0⟩

/-- Use a holomorphic disk through both marked points to compare their intrinsic metrics. -/
private theorem disk_probe_limits {ι : Type*} {F : Filter ι}
    {P : ι → Set ℂ} {y z : ι → ℂ} {g : ι → ℂ → ℂ} {t : ι → ℂ}
    (ht : Tendsto t F (𝓝 0))
    (hdata : ∀ᶠ p in F,
      IsPreconnected (P p) ∧ (∀ v ∈ P p, IsRiemannComponent (P p) v) ∧
      HolomorphicOn unitDisk (g p) ∧ MapsTo (g p) unitDisk (P p) ∧
      g p 0 = y p ∧ g p (t p) = z p) :
    Tendsto (fun p => hyperbolicDistance (P p) (y p) (z p)) F (𝓝 0) ∧
    Tendsto (fun p => conformalRadius (P p) (z p) / conformalRadius (P p) (y p)) F (𝓝 1) := by
  let ψ p := (normalizedRiemannPair (P p) (y p)).1
  let φ p := (normalizedRiemannPair (P p) (y p)).2
  let u p := φ p (z p)
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have htmem : ∀ᶠ p in F, t p ∈ unitDisk :=
    ht.eventually (isOpen_ball.eventually_mem hzero)
  have hcharts : ∀ᶠ p in F,
      IsPreconnected (P p) ∧ (∀ v ∈ P p, IsRiemannComponent (P p) v) ∧
      HolomorphicOn unitDisk (g p) ∧ MapsTo (g p) unitDisk (P p) ∧
      g p 0 = y p ∧ g p (t p) = z p ∧
      y p ∈ P p ∧ z p ∈ P p ∧
      BiholomorphicPair unitDisk (P p) (ψ p) (φ p) ∧ ψ p 0 = y p := by
    filter_upwards [hdata, htmem] with p hp htp
    obtain ⟨hc, hr, hg, hgm, hy, hz⟩ := hp
    have hym := hy ▸ hgm hzero
    have hzm := hz ▸ hgm htp
    obtain ⟨_, hpair, hψ, _⟩ := normalized_riemann_pair (hr _ hym)
    rw [hc.connectedComponentIn hym] at hpair
    exact ⟨hc, hr, hg, hgm, hy, hz, hym, hzm, hpair, hψ⟩
  have hule : ∀ᶠ p in F, ‖u p‖ ≤ ‖t p‖ := by
    filter_upwards [hcharts, htmem] with p hp htp
    obtain ⟨_, _, hg, hgm, hy, hz, _, hzm, hpair, hψ⟩ := hp
    have hφ0 : φ p (y p) = 0 := hψ ▸ hpair.2.2.2.2.1 hzero
    have hdiff : DifferentiableOn ℂ (φ p ∘ g p) (ball 0 1) :=
      fun v hv => ((hpair.2.1.2 _ (hgm hv)).comp v (hg.2 _ hv)).differentiableWithinAt
    have hm : MapsTo (φ p ∘ g p) (ball 0 1) (closedBall 0 1) :=
      (hpair.2.2.2.1.comp hgm).mono_right ball_subset_closedBall
    simpa only [comp_apply, hz, u] using
      Complex.norm_le_norm_of_mapsTo_ball hdiff hm (show (φ p ∘ g p) 0 = 0 from
        (congrArg (φ p) hy).trans hφ0) (mem_ball_zero_iff.mp htp)
  have hun : Tendsto (fun p => ‖u p‖) F (𝓝 0) :=
    tendsto_const_nhds.squeeze' (by simpa using ht.norm)
      (Eventually.of_forall fun _ => norm_nonneg _) hule
  have hart : ContinuousAt Real.artanh 0 := by
    unfold Real.artanh
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun p => ENNReal.ofReal (2 * Real.artanh ‖t p‖)) F (𝓝 0) := by
    have ht' : Tendsto (fun p => ‖t p‖) F (𝓝 0) := by simpa using ht.norm
    have hl := (tendsto_const_nhds (x := (2 : ℝ))).mul (hart.tendsto.comp ht')
    simpa only [Function.comp_def, Real.artanh_zero, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (show
        Tendsto (fun p => 2 * Real.artanh ‖t p‖) F (𝓝 (2 * Real.artanh 0)) from hl)
  refine ⟨tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => bot_le) ?_, ?_⟩
  · filter_upwards [hcharts, htmem] with p hp htp
    obtain ⟨_, hr, hg, hm, hy, hz, _, _, _, _⟩ := hp
    have hh := hyperbolicDistance_contract hg hm unitDisk_hyperbolic
      (fun v hv => riemann_hyperbolic (hr v hv)) (x := 0) (y := t p)
    rw [hy, hz, hyperbolicDistance_unitDisk hzero htp] at hh
    simpa [D12Complex.DiskPhi] using hh
  · obtain ⟨C, hC, hK⟩ := koebe_halfDiskQuotients
    have huHalf : ∀ᶠ p in F, ‖u p‖ ≤ 1 / 2 :=
      (hun.eventually_lt_const (by norm_num)).mono fun _ h => h.le
    have hderBound : ∀ᶠ p in F,
        |‖deriv (ψ p) (u p)‖ / ‖deriv (ψ p) 0‖ - 1| ≤ C * ‖u p‖ := by
      filter_upwards [hcharts, huHalf] with p hp hu
      obtain ⟨_, _, _, _, _, _, _, _, hpair, _⟩ := hp
      have hψu : UnivalentOn (disk 0 1) (ψ p) := ⟨hpair.1, hpair.2.2.2.2.1.injOn⟩
      have hB := (hK (ψ p) 0 1 zero_lt_one hψu
        0 (mem_closedBall_self (by norm_num)) (u p) (mem_closedBall_zero_iff.mpr hu)).1
      simpa only [← norm_div, ← norm_one (α := ℂ), sub_zero, div_one] using
        (abs_norm_sub_norm_le (deriv (ψ p) (u p) / deriv (ψ p) 0) (1 : ℂ)).trans hB
    have hderLim : Tendsto (fun p => ‖deriv (ψ p) (u p)‖ / ‖deriv (ψ p) 0‖) F (𝓝 1) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have ht' : Tendsto (fun p => C * ‖u p‖) F (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hun (a := C)
      filter_upwards [hderBound, ht'.eventually_lt_const hε] with p hp hq
      exact (Real.dist_eq _ _).trans_lt (hp.trans_lt hq)
    have hprod : Tendsto (fun p => (‖deriv (ψ p) (u p)‖ / ‖deriv (ψ p) 0‖) *
        (1 - ‖u p‖ ^ 2)) F (𝓝 1) := by
      simpa using hderLim.mul (tendsto_const_nhds.sub (hun.pow 2) (a := (1 : ℝ)))
    refine hprod.congr' ?_
    filter_upwards [hcharts] with p hp
    obtain ⟨hc, hr, _, _, _, _, hy, hz, hpair, hψ⟩ := hp
    have hu := hpair.2.2.2.1 hz
    have hψu : ψ p (u p) = z p := hpair.2.2.2.2.2 hz
    have hproper : unitDisk ≠ (univ : Set ℂ) := by
      intro he
      have hone : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
      exact (lt_irrefl (1 : ℝ)) (by simpa using mem_ball_zero_iff.mp hone)
    have hRu : IsRiemannComponent unitDisk (u p) :=
      isRiemannComponent_of_domain isOpen_ball disk_simplyConnected hproper hu
    have hR := conformalRadius_covariance (f := ψ p) hRu
      (hψu ▸ hr _ hz) (by
        rw [disk_connected.2.connectedComponentIn hu,
          hc.connectedComponentIn (hψu ▸ hz)]
        exact ⟨φ p, hpair⟩)
    change Specs.YeChenExp.Geometry.conformalRadius (P p) (ψ p (u p)) =
      ‖deriv (ψ p) (u p)‖ * Specs.YeChenExp.Geometry.conformalRadius unitDisk (u p) at hR
    rw [hψu, conformalRadius_unitDisk hu] at hR
    change _ = conformalRadius _ _ / ‖deriv (ψ p) 0‖
    change _ = Specs.YeChenExp.Geometry.conformalRadius (P p) (z p) / _
    rw [hR]
    change _ / _ * (1 - ‖u p‖ ^ 2) = _ * (1 - ‖u p‖ ^ 2) / _
    ring


open private centered_chart_height from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem central_chart {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (hrec : Specs.YeChenExp.Exp.Recurs c) (m : ℕ) :
    IsOpen (centralPiece c Γ m) ∧ (0 : ℂ) ∈ centralPiece c Γ m ∧
      ∃ φ η, BiholomorphicPair unitDisk (centralPiece c Γ m) φ η ∧ φ 0 = 0 := by
  have hd : PuzzlePieceDefined c Γ m 0 := recurs_centralOrbitAvoids hΓ hrec m
  have hm : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hd
  obtain ⟨ho, hs, hpr⟩ := puzzlePiece_domain hΓ hd
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair
    (isRiemannComponent_of_domain ho.2.1 hs hpr hm)
  rw [ho.2.2.connectedComponentIn hm] at hp
  exact ⟨ho.2.1, hm, _, _, hp, h0⟩

private theorem terminal_piece_eventually {ι : Type*} {F : Filter ι}
    {c : ℂ} {Γ : Set ℂ} {m : ℕ} {x : ι → ℂ} {q : ι → ℕ}
    (ho : IsOpen (centralPiece c Γ m)) (hm : (0 : ℂ) ∈ centralPiece c Γ m)
    (ht : Tendsto (fun p => lagPoint c (x p) (q p) 0) F (𝓝 0)) :
    ∀ᶠ p in F, lagPiece c Γ (x p) (q p) m 0 = centralPiece c Γ m := by
  filter_upwards [ht.eventually (ho.eventually_mem hm)] with p hp
  exact (connectedComponentIn_eq hp).symm

private theorem rescaled_inverse_deriv {c : ℂ} {r : ℕ → ℝ} {p : ℕ × ℕ} {k : ℕ}
    {B : Set ℂ} {g : ℂ → ℂ} {a : ℂ} (hr : r p.2 ≠ 0) (ha : a ∈ B)
    (hg : HolomorphicOn B g)
    (hinv : EqOn (pairIterate c r p k ∘ g) id B) :
    deriv ((f c)^[k]) ((r p.2 : ℂ) * g a) * deriv g a = 1 := by
  have hr' : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast hr
  have hEq : (fun z => (f c)^[k] ((r p.2 : ℂ) * g z)) =ᶠ[𝓝 a]
      (fun z => (r p.2 : ℂ) * z) := by
    filter_upwards [hg.1.eventually_mem ha] with z hz
    have hh := hinv hz
    change (f c)^[k] ((r p.2 : ℂ) * g z) / (r p.2 : ℂ) = z at hh
    exact ((div_eq_iff hr').mp hh).trans (mul_comm _ _)
  have hD := (hasDerivAt_iterate c k ((r p.2 : ℂ) * g a)).differentiableAt.hasDerivAt
  have he := ((hD.comp a ((hg.2 a ha).hasDerivAt.const_mul (r p.2 : ℂ))).congr_of_eventuallyEq
    hEq.symm).unique ((hasDerivAt_id a).const_mul (r p.2 : ℂ))
  exact (mul_right_cancel₀ hr') (by linear_combination he)

/-- Normalize the relative width by the conformal radius and the inverse derivative. -/
private theorem width_normalization {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ}
    {F : Filter (ℕ × ℕ)} {m : ℕ} {x : (ℕ × ℕ) → ℂ} {q k : (ℕ × ℕ) → ℕ}
    {g : (ℕ × ℕ) → ℂ → ℂ} {B : (ℕ × ℕ) → Set ℂ}
    (hΓ : PuzzleBoundary c Γ) (hrec : Specs.YeChenExp.Exp.Recurs c)
    (hr : ∀ n, 0 < r n)
    (ht : Tendsto (fun p => lagPoint c (x p) (q p) 0) F (𝓝 0))
    (hdata : ∀ᶠ p in F,
      let a := rescaledLagPoint c (x p) (r p.2) (q p) 0
      PuzzleAdmissible c Γ (x p) (q p) m ∧ 1 ≤ k p ∧ k p ≤ q p ∧
      0 < Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x p) (q p) m (k p) ∧
      a ∈ B p ∧ HolomorphicOn (B p) (g p) ∧
      g p a = rescaledLagPoint c (x p) (r p.2) (q p) (k p) ∧
      EqOn (pairIterate c r p (k p) ∘ g p) id (B p)) :
    Tendsto (fun p =>
      lagRadius c Γ (x p) (q p) m (k p) /
        (‖lagPoint c (x p) (q p) 0‖ *
          ‖deriv (g p) (rescaledLagPoint c (x p) (r p.2) (q p) 0)‖ *
          Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x p) (q p) m (k p))) F (𝓝 2) := by
  let y₀ p := lagPoint c (x p) (q p) 0
  let y p := lagPoint c (x p) (q p) (k p)
  let a p := rescaledLagPoint c (x p) (r p.2) (q p) 0
  let A p := lagRadius c Γ (x p) (q p) m (k p) /
        (‖y₀ p‖ * ‖deriv (g p) (a p)‖ * Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x p) (q p) m (k p))
  obtain ⟨ho, hm, φ, η, hpair, hφ⟩ := central_chart hΓ hrec m
  have hη : η 0 = 0 :=
    by simpa only [hφ] using hpair.2.2.2.2.1 (mem_ball_self zero_lt_one)
  have hηlim : Tendsto (fun p => ‖η (y₀ p)‖) F (𝓝 0) := by
    simpa [hη] using (((hpair.2.1.2 0 hm).continuousAt.tendsto).comp ht).norm
  have hcentr := terminal_piece_eventually ho hm ht
  obtain ⟨C, hC, herr⟩ := inverseLagMap_bounds.2.2.2.1
  have hbound : ∀ᶠ p in F, |A p - 2| ≤ C * ‖η (y₀ p)‖ := by
    filter_upwards [hdata, hcentr, hηlim.eventually_lt_const (Real.exp_pos (-1))] with p hp hc hsmall
    obtain ⟨hadm, hk, hkq, hW, ha, hg, hmark, hinv⟩ := hp
    let W := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x p) (q p) m (k p)
    let P := lagPiece c Γ (x p) (q p) m (k p)
    have hr' : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr p.2).ne'
    have hphys : (r p.2 : ℂ) * g p (a p) = y p := by
      rw [hmark]
      exact mul_div_cancel₀ _ hr'
    have hF := rescaled_inverse_deriv (hr p.2).ne' ha hg hinv
    rw [hphys] at hF
    have hFn := congrArg norm hF
    rw [norm_mul, norm_one] at hFn
    have hg' : 0 < ‖deriv (g p) (a p)‖ :=
      norm_pos_iff.mpr (fun h => by rw [h, mul_zero] at hF; exact zero_ne_one hF)
    have hy₀ : y₀ p ≠ 0 := by
      change (f c)^[q p - 0] (x p) ≠ 0
      exact iterate_ne_zero hΓ.1 (by omega) _
    have hdp := hadm _ hkq
    obtain ⟨hdom, hsc, hpr⟩ := puzzlePiece_domain hΓ hdp
    have hym : y p ∈ P := mem_connectedComponentIn hdp
    have hry := isRiemannComponent_of_domain hdom.2.1 hsc hpr hym
    let χ := (normalizedRiemannPair P (y p)).1
    let ψ := (normalizedRiemannPair P (y p)).2
    obtain ⟨_, hχψ, hχ0, _⟩ := normalized_riemann_pair hry
    rw [hdom.2.2.connectedComponentIn hym] at hχψ
    have hχ : IsLagRiemannPair c Γ (x p) (q p) m (k p) χ ψ := ⟨hχψ, hχ0⟩
    have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
    let L := relativeLagMap c (x p) (q p) (k p) χ
    have hL0 : L 0 = 0 := by
      change (f c)^[k p - 1] (χ 0) - lagPoint c (x p) (q p) 1 = 0
      rw [show χ 0 = y p from hχ0]
      change (f c)^[k p - 1] ((f c)^[q p - k p] (x p)) - (f c)^[q p - 1] (x p) = 0
      rw [← iterate_add_apply, show k p - 1 + (q p - k p) = q p - 1 by omega, sub_self]
    have hL : DifferentiableAt ℂ L 0 :=
      ((hasDerivAt_iterate c (k p - 1) (χ 0)).differentiableAt.comp 0
        (hχψ.1.2 0 hzero)).sub_const _
    have hleft := ((hasDerivAt_iterate c (k p) (χ 0)).differentiableAt.hasDerivAt.comp 0
      (hχψ.1.2 0 hzero).hasDerivAt)
    have hright := (Complex.hasDerivAt_exp (L 0)).comp 0 hL.hasDerivAt |>.const_mul (y₀ p)
    have hder := hleft.unique (hright.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      (inverseLagMap_bounds.1 hk hkq hχ z)))
    rw [show χ 0 = y p from hχ0, hL0, Complex.exp_zero, one_mul] at hder
    have hnorm := congrArg norm hder
    rw [norm_mul, norm_mul] at hnorm
    have hrad : lagRadius c Γ (x p) (q p) m (k p) = ‖deriv χ 0‖ := rfl
    have hA : A p = ‖deriv L 0‖ / W := by
      dsimp only [A]
      rw [hrad]
      apply (div_eq_div_iff (by positivity) hW.ne').mpr
      change ‖deriv (f c)^[k p] (y p)‖ * ‖deriv χ 0‖ = ‖y₀ p‖ * ‖deriv L 0‖ at hnorm
      change ‖deriv χ 0‖ * W = ‖deriv L 0‖ * (‖y₀ p‖ * ‖deriv (g p) (a p)‖ * W)
      linear_combination - (‖deriv χ 0‖ * W) * hFn + (‖deriv (g p) (a p)‖ * W) * hnorm
    obtain ⟨_, _, hheight, _⟩ :=
      centered_chart_height hΓ hadm (by omega : 0 < q p) (hc.symm ▸ hpair) hφ
    have hhigh : 1 ≤ (lagHeight c Γ (x p) (q p) m 0).toReal := by
      rw [hheight, Real.exp_lt_exp] at hsmall
      linarith
    have herr' := herr hΓ hadm hk hkq hχ hc hhigh
    change |‖deriv L 0‖ - 2 * W| ≤ C * Real.exp (-(lagHeight c Γ (x p) (q p) m 0).toReal) * W at herr'
    rw [hA, show ‖deriv L 0‖ / W - 2 = (‖deriv L 0‖ - 2 * W) / W by
      rw [sub_div, mul_div_cancel_right₀ _ hW.ne'], abs_div, abs_of_pos hW]
    apply (div_le_iff₀ hW).mpr
    rw [hheight]
    exact herr'
  change Tendsto A F (𝓝 2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun p => C * ‖η (y₀ p)‖) F (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hηlim
  filter_upwards [hbound, hlim.eventually_lt_const hε] with p hp hq
  exact (Real.dist_eq _ _).trans_lt (hp.trans_lt hq)


private theorem derivative_ratio_on_disks {ι : Type*} {F : Filter ι}
    {w : ℂ} {R : ι → ℝ} {g : ι → ℂ → ℂ} {a a' : ι → ℂ}
    (hdata : ∀ᶠ p in F, 0 < R p ∧ UnivalentOn (disk w (R p)) (g p) ∧
      a p ∈ closedBall w (R p / 2) ∧ a' p ∈ closedBall w (R p / 2))
    (hclose : Tendsto (fun p => ‖a p - a' p‖ / R p) F (𝓝 0)) :
    Tendsto (fun p => ‖deriv (g p) (a p)‖ / ‖deriv (g p) (a' p)‖) F (𝓝 1) := by
  obtain ⟨C, _, hK⟩ := koebe_halfDiskQuotients
  have hlim : Tendsto (fun p => C * (‖a p - a' p‖ / R p)) F (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hclose
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hdata, hlim.eventually_lt_const hε] with p hp hsmall
  obtain ⟨hR, hg, ha, ha'⟩ := hp
  have hB := (hK _ w _ hR hg _ ha' _ ha).1
  rw [Real.dist_eq, ← norm_div, ← norm_one (α := ℂ)]
  exact (abs_norm_sub_norm_le _ _).trans_lt (hB.trans_lt hsmall)

private theorem normalized_difference {ι : Type*} {F : Filter ι}
    {u : ι → ℂ} {e : ι → ℝ} (h : u =o[F] e) :
    Tendsto (fun p => u p / (e p : ℂ)) F (𝓝 0) := by
  apply Asymptotics.IsLittleO.tendsto_div_nhds_zero
  apply Asymptotics.IsLittleO.of_bound
  intro C hC
  exact (h.bound hC).mono fun p hp => by simpa using hp

private theorem curry_scale {U V : FreeUltrafilter} {r : ℕ → ℝ}
    (hr : Specs.YeChenExp.Scales.IsScale U r) :
    Tendsto (fun p : ℕ × ℕ => r p.2) (jointFilter (freeFilter V) (freeFilter U)) (𝓝 0) :=
  Tendsto.curry (f := fun (_ : ℕ) n => r n) (Eventually.of_forall fun _ => hr.2)

set_option maxHeartbeats 800000 in
theorem commonContinuation_conditional (hcommon : commonShift_type) : commonContinuation_type := by
  intro c Γ E μ U V r α ν hreg hΓ hr hE hα hν m w x hx T
  dsimp only
  intro hT he q x' b hx' hb ha' havoid
  let F := jointFilter (freeFilter V) (freeFilter U)
  let X (p : ℕ × ℕ) := x p.2
  let Q (p : ℕ × ℕ) := Specs.YeChenExp.LEntries.orbitFirstEntryTime c r α p.2 (X p)
  let W p := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (X p) (Q p) m
  let W' p := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x' p) (q p) m
  let e p := W p (T p)
  let a p := rescaledLagPoint c (X p) (r p.2) (Q p) 0
  let a' p := rescaledLagPoint c (x' p) (r p.2) (q p) 0
  obtain ⟨hepos, ha, _, _, _, I, D, I', D', g, g', ρ, hρ, h₁, h₂, _, hnear, hsh⟩ :=
    hcommon hreg hΓ hr hE hα hν m hx T hT he q x' b hx' hb ha' havoid
  let k p := min (I p) (I' p)
  let B p := disk w (ρ * e p)
  let P p := lagPiece c Γ (X p) (Q p) m (k p)
  let P' p := lagPiece c Γ (x' p) (q p) m (k p)
  let y p := lagPoint c (X p) (Q p) (k p)
  let z p := lagPoint c (x' p) (q p) (k p)
  let y₀ p := lagPoint c (X p) (Q p) 0
  let z₀ p := lagPoint c (x' p) (q p) 0
  let d p := min (D p) (D' p)
  change (∀ᶠ p in F, 0 < e p) at hepos
  change (∀ᶠ p in F, 0 < d p ∧ d p < k p ∧
    e p / 4 ≤ W p (k p) ∧ e p / 4 ≤ W' p (k p) ∧
    min (W p (k p)) (W' p (k p)) ≤ e p / 2 ∧
    (∀ j ≤ d p, EqOn (g p j) (g' p j) (B p)) ∧
    ∀ j ≤ k p - d p, EqOn (g p (j + d p)) (g p j ∘ g p (d p)) (B p) ∧
      EqOn (g' p (j + d p)) (g' p j ∘ g p (d p)) (B p)) at hsh
  have hsh' : ∀ᶠ p in F, 0 < d p ∧ (∀ j ≤ d p, EqOn (g p j) (g' p j) (B p)) ∧
      ∀ j ≤ k p - d p, EqOn (g p (j + d p)) (g p j ∘ g p (d p)) (B p) ∧
        EqOn (g' p (j + d p)) (g' p j ∘ g p (d p)) (B p) :=
    hsh.mono fun _ hp => ⟨hp.1, hp.2.2.2.2.2⟩
  have hag : ∀ᶠ p in F, (∀ j ≤ k p, EqOn (g p j) (g' p j) (B p)) ∧ P p = P' p :=
    crossing_agreement hρ hepos h₁ h₂ hnear hsh'
  refine ⟨I, D, I', D', g, g', ρ, hρ, h₁, h₂, ?_, ?_⟩
  · filter_upwards [hepos, hsh, hag] with p hp hs hg
    exact ⟨hp, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hg⟩
  have hreal := curry_scale (V := V) hr
  have haL : Tendsto a F (𝓝 w) := by
    simpa using (ha.tendsto_zero_of_tendsto he).add_const w
  have ha'L : Tendsto a' F (𝓝 w) := by
    simpa using (ha'.tendsto_zero_of_tendsto he).add_const w
  have hrscale (p : ℕ × ℕ) (j : ℕ) (u : ℂ) (s : ℕ) :
      (r p.2 : ℂ) * rescaledLagPoint c u (r p.2) s j = lagPoint c u s j := by
    have hn : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr.1 p.2).ne'
    exact mul_div_cancel₀ _ hn
  have hyL : Tendsto y₀ F (𝓝 0) := by
    have hl := (Complex.continuous_ofReal.tendsto 0).comp hreal |>.mul haL
    simpa only [Complex.ofReal_zero, zero_mul, hrscale, a, y₀, comp_apply] using hl
  have hzL : Tendsto z₀ F (𝓝 0) := by
    have hl := (Complex.continuous_ofReal.tendsto 0).comp hreal |>.mul ha'L
    simpa only [Complex.ofReal_zero, zero_mul, hrscale, a', z₀, comp_apply] using hl
  have haNorm : Tendsto (fun p => ‖(a p - w) / (e p : ℂ)‖) F (𝓝 0) := by
    simpa only [norm_zero] using (normalized_difference ha).norm
  have ha'Norm : Tendsto (fun p => ‖(a' p - w) / (e p : ℂ)‖) F (𝓝 0) := by
    simpa only [norm_zero] using (normalized_difference ha').norm
  have hhalves : ∀ᶠ p in F, a p ∈ closedBall w (ρ * e p / 2) ∧
      a' p ∈ closedBall w (ρ * e p / 2) := by
    filter_upwards [hepos, haNorm.eventually_lt_const (half_pos hρ),
      ha'Norm.eventually_lt_const (half_pos hρ)] with p hp h h'
    have hn (u : ℂ) : ‖(u - w) / (e p : ℂ)‖ = dist u w / e p := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, dist_eq_norm]
    rw [hn] at h h'
    exact ⟨(div_lt_iff₀ hp).mp h |>.le.trans_eq (by ring),
      (div_lt_iff₀ hp).mp h' |>.le.trans_eq (by ring)⟩
  have htL : Tendsto (fun p => (a' p - a p) / (e p : ℂ)) F (𝓝 0) := by
    have hlim := (normalized_difference ha').sub (normalized_difference ha)
    rw [sub_zero] at hlim
    refine hlim.congr fun p => ?_
    change (a' p - w) / (e p : ℂ) - (a p - w) / (e p : ℂ) = _
    rw [← sub_div, sub_sub_sub_cancel_right]
  have hnR (s : ℝ) :
      Tendsto (fun p => (a' p - a p) / ((s * e p : ℝ) : ℂ)) F (𝓝 0) := by
    have hl := htL.div_const (s : ℂ)
    simpa only [Complex.ofReal_mul, div_div, mul_comm (e _ : ℂ), zero_div] using hl
  let R p := ρ * e p
  let t p := (a' p - a p) / ((R p / 2 : ℝ) : ℂ)
  have ht : Tendsto t F (𝓝 0) := by
    simpa only [t, R, show ∀ v : ℝ, ρ * v / 2 = ρ / 2 * v from fun v => by ring]
      using hnR (ρ / 2)
  let G p := fun v => (r p.2 : ℂ) * g p (k p) (a p + ((R p / 2 : ℝ) : ℂ) * v)
  have hprobe : ∀ᶠ p in F,
      IsPreconnected (P p) ∧ (∀ v ∈ P p, IsRiemannComponent (P p) v) ∧
      HolomorphicOn unitDisk (G p) ∧ MapsTo (G p) unitDisk (P p) ∧
      G p 0 = y p ∧ G p (t p) = z p := by
    filter_upwards [h₁.1, h₂.1, hag, hhalves, hepos] with p h₁p h₂p hgp hh hep
    have hk₁ : k p ≤ I p + D p := le_trans (min_le_left ..) (Nat.le_add_right ..)
    have hk₂ : k p ≤ I' p + D' p := le_trans (min_le_right ..) (Nat.le_add_right ..)
    obtain ⟨_, _, hQ, hadm, _, _, _, _, _, _, ham, _, hgb⟩ := h₁p
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ha'm, _, hgb'⟩ := h₂p
    obtain ⟨hu, hmark, hm, _⟩ := hgb _ hk₁
    have hmark' := (hgb' _ hk₂).2.1
    obtain ⟨hdom, hsc, hpr⟩ := puzzlePiece_domain hΓ (hadm _ (hk₁.trans hQ))
    have hR : 0 < R p := mul_pos hρ hep
    have hins (v : ℂ) (hv : v ∈ unitDisk) :
        a p + ((R p / 2 : ℝ) : ℂ) * v ∈ B p := by
      change dist _ w < R p
      have hv' : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
      have H := dist_triangle (a p + ((R p / 2 : ℝ) : ℂ) * v) (a p) w
      rw [dist_eq_norm (a p + _ * v) (a p), add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)] at H
      have hhalf : dist (a p) w ≤ R p / 2 := hh.1
      exact H.trans_lt (by linarith [hhalf, mul_lt_mul_of_pos_left hv' (half_pos hR)])
    have htarg : a p + ((R p / 2 : ℝ) : ℂ) * t p = a' p := by
      have hne : ((R p / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hR).ne'
      dsimp [t]
      rw [mul_div_cancel₀ _ hne, add_sub_cancel]
    refine ⟨hdom.2.2, fun v hv => isRiemannComponent_of_domain hdom.2.1 hsc hpr hv,
      ⟨isOpen_ball, fun v hv => ?_⟩, fun v hv => hm (hins v hv), ?_, ?_⟩
    · exact ((hu.1.2 _ (hins v hv)).comp v
        (((differentiableAt_id (𝕜 := ℂ) (x := v)).const_mul _).const_add _)).const_mul _
    · change (r p.2 : ℂ) * g p (k p) (a p + _ * 0) = y p
      rw [mul_zero, add_zero, show g p (k p) (a p) = _ from hmark, hrscale]
    · change (r p.2 : ℂ) * g p (k p) (a p + _ * t p) = z p
      rw [htarg, hgp.1 _ le_rfl ha'm, hmark', hrscale]
  obtain ⟨hdist, hrad⟩ := disk_probe_limits ht hprobe
  refine ⟨hdist, hrad, ?_⟩
  have hdata₁ : ∀ᶠ p in F,
      PuzzleAdmissible c Γ (X p) (Q p) m ∧ 1 ≤ k p ∧ k p ≤ Q p ∧
      0 < W p (k p) ∧ a p ∈ B p ∧ UnivalentOn (B p) (g p (k p)) ∧
      g p (k p) (a p) = rescaledLagPoint c (X p) (r p.2) (Q p) (k p) ∧
      EqOn (pairIterate c r p (k p) ∘ g p (k p)) id (B p) := by
    filter_upwards [h₁.1, hepos, hsh] with p hp heₚ hsp
    have hk₁ : k p ≤ I p + D p := le_trans (min_le_left ..) (Nat.le_add_right ..)
    obtain ⟨_, _, hQ, hadm, _, _, _, _, _, _, ham, hg0, hgb⟩ := hp
    obtain ⟨hu, hmark, _, hinv⟩ := hgb _ hk₁
    refine ⟨hadm, by have := hsp.1; have := hsp.2.1; omega, hk₁.trans hQ,
      (by linarith [hsp.2.2.1]), ham, hu, hmark, ?_⟩
    simpa only [Nat.sub_zero, hg0, B, e, W, X, Q, disk, Specs.YeChenExp.Base.disk] using
      hinv 0 (Nat.zero_le _)
  have hdata₂ : ∀ᶠ p in F,
      PuzzleAdmissible c Γ (x' p) (q p) m ∧ 1 ≤ k p ∧ k p ≤ q p ∧
      0 < W' p (k p) ∧ a' p ∈ B p ∧ UnivalentOn (B p) (g' p (k p)) ∧
      g' p (k p) (a' p) = rescaledLagPoint c (x' p) (r p.2) (q p) (k p) ∧
      EqOn (pairIterate c r p (k p) ∘ g' p (k p)) id (B p) := by
    filter_upwards [h₂.1, hepos, hsh] with p hp heₚ hsp
    have hk₂ : k p ≤ I' p + D' p := le_trans (min_le_right ..) (Nat.le_add_right ..)
    obtain ⟨_, _, hQ, hadm, _, _, _, _, _, _, ham, hg0, hgb⟩ := hp
    obtain ⟨hu, hmark, _, hinv⟩ := hgb _ hk₂
    refine ⟨hadm, by have := hsp.1; have := hsp.2.1; omega, hk₂.trans hQ,
      (by linarith [hsp.2.2.2.1]), ham, hu, hmark, ?_⟩
    simpa only [Nat.sub_zero, hg0, B, e, W, X, Q, disk, Specs.YeChenExp.Base.disk] using
      hinv 0 (Nat.zero_le _)
  have hK := width_normalization hΓ hreg.2 hr.1 hyL
    (hdata₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1.1, h.2.2.2.2.2.2⟩)
  have hK' := width_normalization hΓ hreg.2 hr.1 hzL
    (hdata₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1.1, h.2.2.2.2.2.2⟩)
  have hdclose : Tendsto (fun p => ‖a p - a' p‖ / R p) F (𝓝 0) := by
    refine ((by simpa using (hnR ρ).norm) :
      Tendsto (fun p => ‖(a' p - a p) / ((ρ * e p : ℝ) : ℂ)‖) F (𝓝 0)).congr' ?_
    filter_upwards [hepos] with p hp
    change ‖(a' p - a p) / ((ρ * e p : ℝ) : ℂ)‖ = ‖a p - a' p‖ / (ρ * e p)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hρ hp), norm_sub_rev]
  have hdisks : ∀ᶠ p in F, 0 < R p ∧ UnivalentOn (disk w (R p)) (g p (k p)) ∧
      a p ∈ closedBall w (R p / 2) ∧ a' p ∈ closedBall w (R p / 2) := by
    filter_upwards [hepos, hdata₁, hhalves] with p hp h₁p hh
    exact ⟨mul_pos hρ hp, h₁p.2.2.2.2.2.1, hh⟩
  have hD := derivative_ratio_on_disks hdisks hdclose
  have hD' : Tendsto (fun p => ‖deriv (g p (k p)) (a p)‖ /
      ‖deriv (g' p (k p)) (a' p)‖) F (𝓝 1) := by
    refine hD.congr' ?_
    filter_upwards [hag, hdata₂] with p hp h₂p
    rw [(hp.1 _ le_rfl).deriv isOpen_ball h₂p.2.2.2.2.1]
  have hnormEq (p : ℕ × ℕ) :
      ‖y₀ p‖ / ‖z₀ p‖ = ‖a p‖ / ‖a' p‖ := by
    rw [show y₀ p = (r p.2 : ℂ) * a p from (hrscale p 0 (X p) (Q p)).symm,
      show z₀ p = (r p.2 : ℂ) * a' p from (hrscale p 0 (x' p) (q p)).symm]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 p.2)]
    exact mul_div_mul_left _ _ (hr.1 p.2).ne'
  have hbn : ∀ᶠ p in F, b ≤ ‖a' p‖ := by
    filter_upwards [havoid] with p hp
    change b ≤ ‖lagPoint c (x' p) (q p) 0 / (r p.2 : ℂ)‖
    simpa [norm_div, Complex.norm_real, abs_of_pos (hr.1 p.2), le_div_iff₀ (hr.1 p.2)]
      using hp 0 (Nat.zero_le _)
  have : NeBot (freeFilter U) := U.1.neBot
  have : NeBot (freeFilter V) := V.1.neBot
  have : NeBot F := by
    refine ⟨fun hbot => ?_⟩
    have hfalse : ∀ᶠ _ in F, False := by rw [hbot]; exact eventually_bot
    obtain ⟨_, hi⟩ := (eventually_curry_iff.mp hfalse).exists
    exact hi.exists.choose_spec
  have hw : ‖w‖ ≠ 0 := (hb.trans_le (ge_of_tendsto ha'L.norm hbn)).ne'
  have hynorm : Tendsto (fun p => ‖y₀ p‖ / ‖z₀ p‖) F (𝓝 1) := by
    have hl := haL.norm.div ha'L.norm hw
    rw [div_self hw] at hl
    exact hl.congr fun p => (hnormEq p).symm
  let K p := lagRadius c Γ (X p) (Q p) m (k p) /
    (‖y₀ p‖ * ‖deriv (g p (k p)) (a p)‖ * W p (k p))
  let K' p := lagRadius c Γ (x' p) (q p) m (k p) /
    (‖z₀ p‖ * ‖deriv (g' p (k p)) (a' p)‖ * W' p (k p))
  change Tendsto K F (𝓝 2) at hK
  change Tendsto K' F (𝓝 2) at hK'
  have hkdiv : Tendsto (fun p => K p / K' p) F (𝓝 1) := by
    have hl := hK.div hK' (show (2 : ℝ) ≠ 0 by norm_num)
    rw [div_self (show (2 : ℝ) ≠ 0 by norm_num)] at hl
    exact hl
  have hall := ((hrad.mul hynorm).mul hD').mul hkdiv
  rw [mul_one, mul_one, mul_one] at hall
  refine hall.congr' ?_
  filter_upwards [hag, hK.eventually_const_lt (by norm_num : (0 : ℝ) < 2),
    hK'.eventually_const_lt (by norm_num : (0 : ℝ) < 2)] with p hp hkp hk'p
  change 0 < K p at hkp
  change 0 < K' p at hk'p
  have factors {A B C D : ℝ} (h : 0 < A / (B * C * D)) :
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 := by
    refine ⟨fun hA => by simp [hA] at h, fun hB => by simp [hB] at h,
      fun hC => by simp [hC] at h, fun hD => by simp [hD] at h⟩
  obtain ⟨hR₀, hy₀, hg₀, hW₀⟩ := factors hkp
  obtain ⟨hR₁, hz₀, hg₁, hW₁⟩ := factors hk'p
  change conformalRadius (P p) (z p) / conformalRadius (P p) (y p) *
    (‖y₀ p‖ / ‖z₀ p‖) * (‖deriv (g p (k p)) (a p)‖ / ‖deriv (g' p (k p)) (a' p)‖) *
      (K p / K' p) = W' p (k p) / W p (k p)
  have hRz : conformalRadius (P p) (z p) = lagRadius c Γ (x' p) (q p) m (k p) :=
    congrArg (fun S => conformalRadius S (z p)) hp.2
  rw [hRz, show conformalRadius (P p) (y p) = lagRadius c Γ (X p) (Q p) m (k p) from rfl]
  dsimp only [K, K']
  field_simp [hR₀, hR₁, hy₀, hz₀, hg₀, hg₁, hW₀, hW₁]

end YeChenExp

theorem _root_.«YeChenExp».«commonContinuation» : _root_.«Specs».«YeChenExp».«LCommonContinuation».«commonContinuation_type» :=
  @_root_.«YeChenExp».«commonContinuation_conditional» (@_root_.«YeChenExp».«commonShift»)

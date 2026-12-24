import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LOutsideWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExpPull
import Mathlib.Analysis.Complex.Schwarz
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Metric Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LOutsideWidth
open private homeomorphOfPair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private pair_comp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private exists_marked_chart markedPiece_eq_component markedPiece_component
  iterate_mark from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse

private theorem disk_avoids_effective_orbit {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {i : ℕ → ℕ} {w : ℂ} {δ : ℝ}
    (hr : IsScale U r) (hc : Recurs c) (hi : i ∈ effectiveTimes c U r)
    (hdis : Disjoint (closedBall w δ) (closedSingularSet c U r)) :
    ∀ᶠ n in freeFilter U, ∀ j, 1 ≤ j → j ≤ i n →
      rescaledOrbit c r (fun _ => j) n ∉ closedBall w δ := by
  obtain ⟨d, hd, hi⟩ := hi
  obtain ⟨t, ht, htd⟩ := exists_rat_btwn hd
  let θ : Specs.YeChenExp.MSingularSet.PositiveRational :=
    ⟨t, by exact_mod_cast ht⟩
  let N := cutoffTime c r (t : ℝ)
  have hcut : ∀ᶠ n in freeFilter U, i n ≤ N n := by
    filter_upwards [hi] with n hn
    exact (le_cutoffTime_iff c r _ n _ hc (hr.1 n) ht).mpr
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htd.le (hr.1 n).le)).trans hn)
  let K := sphereFinite '' closedBall w δ
  have hK : IsClosed K :=
    ((isCompact_closedBall w δ).image OnePoint.continuous_coe).isClosed
  have hlim : (singularOrbitLimit c U r N : Set Sphere) ⊆ Kᶜ := by
    rintro _ hz ⟨v, hv, rfl⟩
    have hv' : v ∈ cutoffSingularSet c U r (θ.1 : ℝ) := hz
    exact Set.disjoint_left.mp hdis hv
      (subset_closure (mem_insert_of_mem _ (mem_iUnion.mpr ⟨θ, hv'⟩)))
  filter_upwards [hcut, (tendsto_singularOrbitCompacts c U r N).eventually_mem
    ((TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hK.isOpen_compl).mem_nhds hlim)]
    with n hn ha j hj hji hv
  have hjmem : sphereFinite (rescaledOrbit c r (fun _ => j) n) ∈ singularOrbitCompacts c r N n :=
    mem_insert_of_mem _ ⟨j, Finset.mem_Icc.mpr ⟨hj, hji.trans hn⟩, rfl⟩
  exact ha hjmem ⟨_, hv, rfl⟩

private theorem inverse_iterate_on_domain {c : ℂ} (hc : c ≠ 0) (i : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hsD : IsSimplyConnected D)
    {y : ℂ} (hy : (f c)^[i] y ∈ D) (ha : ∀ j < i, a c j ∉ D) :
    ∃ V : Set ℂ, ∃ g : ℂ → ℂ, y ∈ V ∧ IsSimplyConnected V ∧
      BiholomorphicPair V D ((f c)^[i]) g := by
  induction i generalizing y with
  | zero =>
    exact ⟨D, id, hy, hsD, ⟨⟨hD, fun _ _ => differentiableAt_id⟩,
      ⟨hD, fun _ _ => differentiableAt_id⟩, fun _ h => h, fun _ h => h,
        fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ i ih =>
    rw [iterate_succ_apply] at hy
    obtain ⟨V, g, hyV, hsV, hp⟩ := ih hy (fun j hj => ha j (by omega))
    have h0 : 0 ∉ V := fun h => ha i (Nat.lt_succ_self i) (hp.2.2.1 h)
    obtain ⟨h, hh⟩ := f_preimage_biholomorphic hc hp.1.1 hsV
      (fun he => h0 (he.symm ▸ mem_univ 0)) h0 y hyV
    have hsc : IsSimplyConnected (connectedComponentIn (f c ⁻¹' V) y) :=
      (homeomorphOfPair hh).toHomotopyEquiv.simplyConnectedSpace_iff.mpr hsV
    refine ⟨_, h ∘ g, mem_connectedComponentIn hyV, hsc, ?_⟩
    rw [iterate_succ]
    exact pair_comp hp hh

private theorem marked_inverse_on_disk {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {D : Set ℂ} (hc : c ≠ 0) (hD : IsOpen D) (hsD : IsSimplyConnected D)
    (hi : i ≤ q) (hy : lagPoint c x q 0 ∈ D) (hsub : D ⊆ centralPiece c Γ m)
    (ha : ∀ j < i, a c j ∉ D) :
    ∃ h : ℂ → ℂ, UnivalentOn D h ∧ MapsTo h D (lagPiece c Γ x q m i) ∧
      h (lagPoint c x q 0) = lagPoint c x q i ∧ EqOn ((f c)^[i] ∘ h) id D := by
  have he : (f c)^[i] (lagPoint c x q i) = lagPoint c x q 0 := by
    simpa using (iterate_mark (c := c) (x := x) (j := 0) (Nat.zero_le i) hi)
  obtain ⟨V, g, hmark, hsV, hp⟩ := inverse_iterate_on_domain hc i hD hsD (he.symm ▸ hy) ha
  have hV : V ⊆ (puzzleBoundaryAt c Γ (m + i))ᶜ := by
    intro z hz
    change (f c)^[m + i] z ∉ Γ
    rw [iterate_add_apply]
    exact connectedComponentIn_subset _ _ (hsub (hp.2.2.1 hz))
  exact ⟨g, ⟨hp.2.1, hp.2.2.2.2.2.injOn⟩,
    hp.2.2.2.1.mono_right
      (hsV.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hmark hV),
    he ▸ hp.2.2.2.2.1 hmark, hp.2.2.2.2.2⟩

private theorem inverse_disk_derivative {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {D : Set ℂ} {R : ℝ} {h : ℂ → ℂ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hR : 0 < R) (hball : disk (lagPoint c x q 0) R ⊆ D)
    (hh : UnivalentOn D h) (hm : MapsTo h D (lagPiece c Γ x q m i))
    (hh0 : h (lagPoint c x q 0) = lagPoint c x q i)
    (he : EqOn ((f c)^[i] ∘ h) id D) :
    R ≤ lagRadius c Γ x q m i * ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ := by
  let z := lagPoint c x q 0
  let y := lagPoint c x q i
  have hz : z ∈ D := hball (mem_ball_self hR)
  obtain ⟨χ, ψ, hp, hχ⟩ := exists_marked_chart hΓ hadm hi
  have h0 : ψ (h z) = 0 := by
    rw [hh0, ← hχ]
    exact hp.2.2.2.2.1 (mem_ball_self zero_lt_one)
  have hcomp : DifferentiableOn ℂ (ψ ∘ h) (ball z R) := fun v hv =>
    ((hp.2.1.2 _ (hm (hball hv))).comp v (hh.1.2 v (hball hv))).differentiableWithinAt
  have hmap : MapsTo (ψ ∘ h) (ball z R) (closedBall ((ψ ∘ h) z) 1) := by
    intro v hv
    change ψ (h v) ∈ closedBall (ψ (h z)) 1
    rw [h0]
    exact ball_subset_closedBall (hp.2.2.2.1 (hm (hball hv)))
  have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hcomp hmap hR
  have hd : HasDerivAt h (deriv h z) z := (hh.1.2 z hz).hasDerivAt
  have hdψ : HasDerivAt (ψ ∘ h) (deriv ψ (h z) * deriv h z) z :=
    (hp.2.1.2 _ (hm hz)).hasDerivAt.comp z hd
  have hdχ : HasDerivAt (χ ∘ (ψ ∘ h)) (deriv χ 0 * deriv (ψ ∘ h) z) z :=
    (show HasDerivAt χ (deriv χ 0) ((ψ ∘ h) z) by
      change HasDerivAt χ (deriv χ 0) (ψ (h z))
      rw [h0]
      exact (hp.1.2 _ (mem_ball_self zero_lt_one)).hasDerivAt).comp z
        (hdψ.deriv ▸ hdψ)
  have hDh : ∀ᶠ v in 𝓝 z, v ∈ D := hh.1.1.mem_nhds hz
  have hloc : (χ ∘ (ψ ∘ h)) =ᶠ[𝓝 z] h :=
    hDh.mono fun _ hv => hp.2.2.2.2.2 (hm hv)
  have hdEq : ‖deriv h z‖ = ‖deriv χ 0‖ * ‖deriv (ψ ∘ h) z‖ := by
    calc
      ‖deriv h z‖ = ‖deriv χ 0 * deriv (ψ ∘ h) z‖ :=
        congrArg norm (hdχ.congr_of_eventuallyEq hloc.symm).deriv
      _ = _ := norm_mul _ _
  have hpair : BiholomorphicPair unitDisk
      (connectedComponentIn (lagPiece c Γ x q m i) y) χ ψ := by
    rw [markedPiece_eq_component hΓ hadm hi]
    exact hp
  have hrad := conformalRadius_eq_norm_deriv (markedPiece_component hΓ hadm hi) hpair hχ
  have hf : HasDerivAt ((f c)^[i]) (deriv ((f c)^[i]) y) (h z) := by
    rw [hh0]
    exact (hasDerivAt_iterate c i y).differentiableAt.hasDerivAt
  have heq : ((f c)^[i] ∘ h) =ᶠ[𝓝 z] id :=
    hDh.mono fun _ hv => he hv
  have hone := ((hf.comp z hd).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id z)
  have hprod : ‖deriv ((f c)^[i]) y‖ * ‖deriv h z‖ = 1 := by
    rw [← norm_mul, hone, norm_one]
  have hle : ‖deriv h z‖ ≤ lagRadius c Γ x q m i * (1 / R) := by
    rw [hdEq]
    exact hrad ▸ mul_le_mul_of_nonneg_left hsch (norm_nonneg _)
  calc
    R = (‖deriv ((f c)^[i]) y‖ * ‖deriv h z‖) * R := by rw [hprod, one_mul]
    _ ≤ (‖deriv ((f c)^[i]) y‖ * (lagRadius c Γ x q m i * (1 / R))) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hR.le
    _ = _ := by field_simp; ring

open private centered_chart_height relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem relative_width_derivative {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hi : 1 ≤ i) (hiq : i ≤ q) :
    ∃ χ ψ : ℂ → ℂ, IsLagRiemannPair c Γ x q m i χ ψ ∧
      lagRadius c Γ x q m i * ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ =
        ‖lagPoint c x q 0‖ * ‖deriv (relativeLagMap c x q i χ) 0‖ := by
  obtain ⟨χ, ψ, hp, hχ0⟩ := exists_marked_chart hΓ hadm hiq
  have hχd := (hp.1.2 0 (mem_ball_self zero_lt_one)).hasDerivAt
  have hL0 : relativeLagMap c x q i χ 0 = 0 := by
    change (f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
    rw [hχ0, iterate_mark hi hiq, sub_self]
  have hLd : HasDerivAt (relativeLagMap c x q i χ)
      (deriv (relativeLagMap c x q i χ) 0) 0 := by
    apply DifferentiableAt.hasDerivAt
    exact (((hasDerivAt_iterate c (i - 1) (χ 0)).differentiableAt).comp 0
      hχd.differentiableAt).sub_const _
  have hex := (((Complex.hasDerivAt_exp _).comp 0 hLd).const_mul (lagPoint c x q 0))
  rw [hL0, Complex.exp_zero, one_mul] at hex
  have hEq : ((f c)^[i] ∘ χ) = fun z =>
      lagPoint c x q 0 * Complex.exp (relativeLagMap c x q i χ z) :=
    funext (relativeLagMap_exp hi hiq ⟨hp, hχ0⟩)
  have hderiv := ((hasDerivAt_iterate c i (χ 0)).differentiableAt.hasDerivAt.comp 0 hχd).deriv
  have hex' : deriv (fun z => lagPoint c x q 0 * Complex.exp (relativeLagMap c x q i χ z)) 0 =
      lagPoint c x q 0 * deriv (relativeLagMap c x q i χ) 0 := hex.deriv
  rw [hEq, hex', hχ0] at hderiv
  have hpair : BiholomorphicPair unitDisk
      (connectedComponentIn (lagPiece c Γ x q m i) (lagPoint c x q i)) χ ψ := by
    rw [markedPiece_eq_component hΓ hadm hiq]
    exact hp
  refine ⟨χ, ψ, ⟨hp, hχ0⟩, ?_⟩
  rw [show lagRadius c Γ x q m i = ‖deriv χ 0‖ from
    conformalRadius_eq_norm_deriv (markedPiece_component hΓ hadm hiq) hpair hχ0, mul_comm]
  simpa only [norm_mul] using congrArg norm hderiv.symm

private theorem scaled_disk_mem {r δ : ℝ} {z w : ℂ} (hr : 0 < r) :
    z ∈ disk ((r : ℂ) * w) (r * δ) ↔ dist (z / (r : ℂ)) w < δ := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change dist z ((r : ℂ) * w) < r * δ ↔ _
  rw [dist_eq_norm, dist_eq_norm, show z / (r : ℂ) - w = (z - (r : ℂ) * w) / (r : ℂ) by
    field_simp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [div_lt_iff₀ hr, mul_comm δ r]

theorem outsideWidth_conditional : outsideWidth_type := by
  intro c μ Γ U r x q m w hreg hΓ hr _ _ hq _ y hy _ hw
  let : NeBot (freeFilter U) := U.1.neBot
  let V := centralPiece c Γ m
  have hVdef : PuzzlePieceDefined c Γ m 0 := recurs_centralOrbitAvoids hΓ hreg.2 m
  obtain ⟨hVdom, hVsc, hVproper⟩ := puzzlePiece_domain hΓ hVdef
  have hV0 : 0 ∈ V := mem_connectedComponentIn hVdef
  have hVopen : IsOpen V := hVdom.2.1
  have hRV := isRiemannComponent_of_domain hVopen hVsc hVproper hV0
  obtain ⟨_, hφ, hφ0, _⟩ := normalized_riemann_pair hRV
  have hVeq : connectedComponentIn V 0 = V :=
    hVsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hV0
  rw [hVeq] at hφ
  let φ := (normalizedRiemannPair V 0).1
  let η := (normalizedRiemannPair V 0).2
  change BiholomorphicPair unitDisk V φ η at hφ
  change φ 0 = 0 at hφ0
  have hη0 : η 0 = 0 := by
    have hleft := hφ.2.2.2.2.1 (mem_ball_self zero_lt_one : (0 : ℂ) ∈ unitDisk)
    rwa [hφ0] at hleft
  have hrC : Tendsto (fun n => (r n : ℂ)) (freeFilter U) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2
  have hy0 : Tendsto (fun n => y n 0) (freeFilter U) (𝓝 0) := by
    have hmul := hrC.mul hy
    simp only [zero_mul] at hmul
    refine hmul.congr fun n => ?_
    have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    exact mul_div_cancel₀ _ hc
  have hη : Tendsto (fun n => η (y n 0)) (freeFilter U) (𝓝 0) := by
    have hc := (hφ.2.1.2 _ hV0).continuousAt.tendsto.comp hy0
    rwa [hη0] at hc
  have hsmall : ∀ᶠ n in freeFilter U, ‖η (y n 0)‖ < Real.exp (-1) :=
    (tendsto_order.mp (show Tendsto (fun n => ‖η (y n 0)‖) _ (𝓝 0) by
      simpa only [norm_zero] using hη.norm)).2 _ (Real.exp_pos _)
  have hB0 : 0 ∈ closedSingularSet c U r := subset_closure (mem_insert _ _)
  obtain ⟨d, hd, hdsub⟩ := Metric.isOpen_iff.mp
    (isClosed_closure (s := Specs.YeChenExp.MSingularSet.singularCandidateSet c U r)).isOpen_compl
    w hw
  let δ := d / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ < d := by dsimp [δ]; linarith
  have hdis : Disjoint (closedBall w δ) (closedSingularSet c U r) := by
    apply Set.disjoint_left.mpr
    intro z hz hb
    exact hdsub (lt_of_le_of_lt hz hδd) hb
  let k := δ / 2
  have hk : 0 < k := by dsimp [k]; positivity
  let M := ‖w‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨C, hC, herror⟩ := relativeLagMap_deriv_error
  let e := k / (M * (2 + C))
  have he : 0 < e := by dsimp [e]; positivity
  have hnear : ∀ᶠ n in freeFilter U, dist (y n 0 / (r n : ℂ)) w < k :=
    Metric.tendsto_nhds.mp hy k hk
  have hybound : ∀ᶠ n in freeFilter U, ‖y n 0‖ ≤ M * r n := by
    filter_upwards [Metric.tendsto_nhds.mp hy 1 zero_lt_one] with n hn
    have hn' : ‖y n 0 / (r n : ℂ)‖ ≤ M := by
      have := norm_le_norm_sub_add (y n 0 / (r n : ℂ)) w
      rw [dist_eq_norm] at hn
      dsimp [M]
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)] at hn'
    exact (div_le_iff₀ (hr.1 n)).mp hn'
  obtain ⟨v, hv, hvsub⟩ := Metric.isOpen_iff.mp hVopen 0 hV0
  have hscale : ∀ᶠ n in freeFilter U, r n * (δ + ‖w‖) < v := by
    have ht := hr.2.mul_const (δ + ‖w‖)
    rw [zero_mul] at ht
    exact (tendsto_order.mp ht).2 _ hv
  refine ⟨δ, k, e, hδ, hk, he, hdis, ?_⟩
  intro i hi hiq W
  have havo := disk_avoids_effective_orbit hr hreg.2 hi hdis
  have hall : ∀ᶠ n in freeFilter U,
      let D := disk ((r n : ℂ) * w) (r n * δ)
      let Ui := lagPiece c Γ (x n) (q n) m (i n)
      (y n 0 ∈ D ∧ 0 ∉ D ∧ (∀ j, 1 ≤ j → j ≤ i n → a c j ∉ D) ∧
        (∃ h : ℂ → ℂ, UnivalentOn D h ∧ MapsTo h D Ui ∧ h (y n 0) = y n (i n) ∧
          EqOn ((f c)^[i n] ∘ h) id D) ∧
        k * r n ≤ lagRadius c Γ (x n) (q n) m (i n) *
          ‖deriv ((f c)^[i n]) (y n (i n))‖) ∧ e ≤ W n := by
    filter_upwards [hiq, hq, havo, hnear, hybound, hsmall, hscale]
      with n hni hnq havoid hnnear hny hnp hnr
    let D := disk ((r n : ℂ) * w) (r n * δ)
    have hrn := hr.1 n
    have hyD : y n 0 ∈ D := (scaled_disk_mem hrn).mpr (hnnear.trans (by dsimp [k]; linarith))
    have hzero : 0 ∉ D := by
      intro hz
      have hz' := (scaled_disk_mem hrn).mp hz
      rw [zero_div] at hz'
      exact Set.disjoint_left.mp hdis hz'.le hB0
    have ha : ∀ j, 1 ≤ j → j ≤ i n → a c j ∉ D := by
      intro j hj hji hz
      exact havoid j hj hji ((scaled_disk_mem hrn).mp hz).le
    have hDV : D ⊆ V := by
      intro z hz
      apply hvsub
      change dist z 0 < v
      have ht := dist_triangle z ((r n : ℂ) * w) 0
      simp only [dist_zero_right] at ht ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn] at ht
      calc
        ‖z‖ ≤ dist z ((r n : ℂ) * w) + r n * ‖w‖ := ht
        _ < r n * δ + r n * ‖w‖ := add_lt_add_left hz _
        _ < v := by rwa [← mul_add]
    have hyV := hDV hyD
    have hadm : PuzzleAdmissible c Γ (x n) (q n) m :=
      (puzzleAdmissible_iff c Γ (x n) (q n) m).mpr (connectedComponentIn_subset _ _ hyV)
    have hterm : lagPiece c Γ (x n) (q n) m 0 = V := by
      change connectedComponentIn (puzzleBoundaryAt c Γ m)ᶜ (y n 0) = V
      exact (connectedComponentIn_eq hyV).symm
    have hheight := (centered_chart_height hΓ hadm hnq (hterm.symm ▸ hφ) hφ0).2.2.1
    change ‖η (y n 0)‖ = Real.exp (-(lagHeight c Γ (x n) (q n) m 0).toReal) at hheight
    rw [hheight] at hnp
    have hT : 1 ≤ (lagHeight c Γ (x n) (q n) m 0).toReal := by
      have := Real.exp_lt_exp.mp hnp
      linarith
    have hbranch := marked_inverse_on_disk hΓ.1 isOpen_ball
      (ball_simplyConnected _ (mul_pos hrn hδ)) hni.2 hyD hDV
      (fun j hj => by
        rcases j with _ | j
        · exact hzero
        · exact ha (j + 1) (Nat.succ_pos j) hj.le)
    obtain ⟨h, hh, hm, hh0, hright⟩ := hbranch
    have hball : disk (y n 0) (k * r n) ⊆ D := by
      intro z hz
      have hcent := (scaled_disk_mem hrn).mpr hnnear
      have ht := dist_triangle z (y n 0) ((r n : ℂ) * w)
      change dist z (y n 0) < k * r n at hz
      change dist (y n 0) ((r n : ℂ) * w) < r n * k at hcent
      change dist z ((r n : ℂ) * w) < r n * δ
      dsimp [k] at *
      nlinarith only [ht, hz, hcent]
    have hder := inverse_disk_derivative hΓ hadm hni.2 (mul_pos hk hrn)
      hball hh hm hh0 hright
    refine ⟨⟨hyD, hzero, ha, ⟨h, hh, hm, hh0, hright⟩, hder⟩, ?_⟩
    obtain ⟨χ, ψ, hχ, hprod⟩ := relative_width_derivative hΓ hadm hni.1 hni.2
    have hE := herror hΓ hadm hni.1 hni.2 hχ hterm hT
    have hexp : Real.exp (-(lagHeight c Γ (x n) (q n) m 0).toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hW : 0 ≤ W n := relativeWidth_nonneg c Γ (x n) (q n) m (i n)
    have hL : ‖deriv (relativeLagMap c (x n) (q n) (i n) χ) 0‖ ≤ (2 + C) * W n := by
      have hA := (le_abs_self _).trans hE
      have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) hW
      change ‖deriv (relativeLagMap c (x n) (q n) (i n) χ) 0‖ - 2 * W n ≤
        C * Real.exp (-(lagHeight c Γ (x n) (q n) m 0).toReal) * W n at hA
      nlinarith only [hA, hB]
    rw [hprod] at hder
    have hmult := hder.trans (mul_le_mul hny hL (norm_nonneg _) (by positivity))
    have hcancel : k ≤ M * (2 + C) * W n := by
      apply (mul_le_mul_iff_left₀ hrn).mp
      convert hmult using 1
      ring
    exact (div_le_iff₀ (by positivity : 0 < M * (2 + C))).mpr
      (by simpa only [mul_comm (W n)] using hcancel)
  refine ⟨hall.mono fun n hn => hn.1, ?_⟩
  exact ge_of_tendsto ((U.1.map (fun n => ENNReal.ofReal (W n))).le_nhds_lim)
    (hall.mono fun n hn => ENNReal.ofReal_le_ofReal hn.2)

end YeChenExp

theorem _root_.«YeChenExp».«outsideWidth» : _root_.«Specs».«YeChenExp».«LOutsideWidth».«outsideWidth_type» :=
  @_root_.«YeChenExp».«outsideWidth_conditional»

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverWidth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Filter Function Set Metric D12Complex
open D12Complex.SphericalLimits D12Complex.SphericalCompleteness
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LRecoverWidth

open private identity_convergence_on_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
open private eventually_on_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private iterate_mark markedPiece_component markedPiece_eq_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private B_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem terminal_scaled_limit {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {a : ℂ} (ha : a ∈ identityConvergenceSet c U r d) :
    Tendsto (fun n => returnLagPoint c r a d n 0 / (r n : ℂ)) (freeFilter U) (𝓝 a) := by
  have ham := mem_connectedComponentIn ha
  have hu := (identity_convergence_on_component ha).2.2 isCompact_singleton
    (singleton_subset_iff.mpr ham)
  have hp := hu.2.tendsto_at (mem_singleton a)
  exact hp

theorem returnOrbitBounds_conditional (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    returnOrbitBounds_type := by
  intro c μ Γ U r d a hreg hΓ hr ha hd
  obtain ⟨hdpos, hda, _, hlower⟩ := hd
  have ham := mem_connectedComponentIn hda
  have ht := terminal_scaled_limit hda
  refine ⟨ht, ?_⟩
  obtain ⟨ε, hε, hmin⟩ := hlower {a} isCompact_singleton (singleton_subset_iff.mpr ham)
  let y := returnLagPoint c r a d
  have hεr : ∀ᶠ n in freeFilter U, ∀ i : ℕ, i ≤ d n → ε * r n ≤ ‖y n i‖ := by
    filter_upwards [hmin] with n hn i hi
    have h := hn (d n - i) (Nat.sub_le ..) a (mem_singleton a)
    change ε ≤ ‖y n i / (r n : ℂ)‖ at h
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
      le_div_iff₀ (hr.1 n)] at h
  let B := ‖a‖ + 1
  have hB : ∀ᶠ n in freeFilter U, ‖y n 0‖ ≤ B * r n := by
    have h := ht.norm.eventually_lt_const (show ‖a‖ < B by dsimp [B]; linarith)
    filter_upwards [h] with n hn
    change ‖y n 0 / (r n : ℂ)‖ < B at hn
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
      div_lt_iff₀ (hr.1 n)] at hn
    exact hn.le
  have hzero : Tendsto (fun n => y n 0) (freeFilter U) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2).mul ht
    simp only [Complex.ofReal_zero, zero_mul] at h
    apply h.congr' (Eventually.of_forall fun n => ?_)
    change (r n : ℂ) * (y n 0 / (r n : ℂ)) = y n 0
    exact mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')
  let K := max 1 (B / ε)
  obtain ⟨_, _, _, _, _, _, _, hH⟩ := hscale c μ Γ hreg hΓ
  obtain ⟨H, hHpos, hh⟩ := hH K (le_max_left ..)
  intro m
  have hVm : IsOpen (centralPiece c Γ m) :=
    (puzzlePiece_domain hΓ (recurs_centralOrbitAvoids hΓ hreg.2 m)).1.2.1
  have hV0 : (0 : ℂ) ∈ centralPiece c Γ m :=
    mem_connectedComponentIn (recurs_centralOrbitAvoids hΓ hreg.2 m)
  refine ⟨ε, H, hε, hHpos, ?_⟩
  filter_upwards [hzero (hVm.mem_nhds hV0), hεr, hB] with n hn hlow hup
  have hadm : PuzzleAdmissible c Γ (returnStart r a n) (d n) m :=
    (puzzleAdmissible_iff c Γ _ _ _).2 (connectedComponentIn_subset _ _ hn)
  refine ⟨hn, hadm, hlow, ?_⟩
  intro i hi hi'
  have hx : returnStart r a n ≠ 0 := mul_ne_zero (by exact_mod_cast (hr.1 n).ne') ha
  have hratio : ‖y n 0‖ ≤ K * ‖y n i‖ := by
    have hBK : B ≤ K * ε := (div_le_iff₀ hε).mp (le_max_right ..)
    calc
      ‖y n 0‖ ≤ B * r n := hup
      _ ≤ (K * ε) * r n := mul_le_mul_of_nonneg_right hBK (hr.1 n).le
      _ = K * (ε * r n) := mul_assoc ..
      _ ≤ K * ‖y n i‖ := mul_le_mul_of_nonneg_left (hlow i hi')
        (zero_le_one.trans (le_max_left ..))
  exact (hh _ _ _ _ hadm hi hi' (Or.inl hx) hratio).2

private theorem scaled_image_mem_central {c : ℂ} {Γ A : Set ℂ} {m : ℕ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {s : ℕ → ℕ}
    (hV : (0 : ℂ) ∈ centralPiece c Γ m) (hVo : IsOpen (centralPiece c Γ m))
    (hr : IsScale U r)
    (hf : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A
      (rescaledIterate c r s) id)
    {K : Set ℂ} (hK : IsCompact K) (hKA : K ⊆ A) :
    ∀ᶠ n in freeFilter U, ∀ z ∈ K, (f c)^[s n] ((r n : ℂ) * z) ∈ centralPiece c Γ m := by
  obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hV)
  obtain ⟨B, hBpos, hB⟩ := hK.isBounded.exists_pos_norm_le
  have hsmall := hr.2.eventually_lt_const (show 0 < b / (1 + B) by positivity)
  have hclose := Metric.tendstoUniformlyOn_iff.mp (hf.2.2 hK hKA).2 1 zero_lt_one
  filter_upwards [hsmall, hclose] with n hn hfn z hz
  apply hsub
  have h₁ : ‖rescaledIterate c r s n z‖ ≤ B + 1 := by
    have hh := hfn z hz
    rw [dist_comm, dist_eq_norm, id_eq] at hh
    calc
      ‖rescaledIterate c r s n z‖ ≤ ‖rescaledIterate c r s n z - z‖ + ‖z‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ B + 1 := by linarith [hB z hz]
  have he : (f c)^[s n] ((r n : ℂ) * z) = (r n : ℂ) * rescaledIterate c r s n z :=
    (mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')).symm
  rw [mem_ball_zero_iff, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le]
  exact (mul_le_mul_of_nonneg_left h₁ (hr.1 n).le).trans_lt
    (by simpa [add_comm B] using (lt_div_iff₀ (show 0 < 1 + B by positivity)).mp hn)

private theorem eventual_piece_exhaustion {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {d s : ℕ → ℕ} {a : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hreg : Specs.YeChenExp.Exp.Recurs c) (hr : IsScale U r)
    (hs : a ∈ identityConvergenceSet c U r s)
    (hy : Tendsto (fun n => returnLagPoint c r a d n (s n) / (r n : ℂ))
      (freeFilter U) (𝓝 a)) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ returnComponent c U r s a →
      ∀ᶠ n in freeFilter U,
      (fun z : ℂ => (r n : ℂ) * z) '' K ⊆ lagPiece c Γ (returnStart r a n) (d n) m (s n) := by
  intro K hK hKA
  let A := returnComponent c U r s a
  have hA := returnComponent_isDomain hs
  have ha : a ∈ A := mem_connectedComponentIn hs
  have hpath : IsPathConnected A :=
    hA.2.1.isConnected_iff_isPathConnected.mp ⟨hA.1, hA.2.2⟩
  have hdef := recurs_centralOrbitAvoids hΓ hreg m
  have hVo : IsOpen (centralPiece c Γ m) := (puzzlePiece_domain hΓ hdef).1.2.1
  have hV : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hdef
  obtain ⟨t, ht, htA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.2.1.mem_nhds ha)
  suffices h : ∀ᶠ n in freeFilter U, ∀ z ∈ K,
      (r n : ℂ) * z ∈ lagPiece c Γ (returnStart r a n) (d n) m (s n) by
    exact h.mono fun _ hn => image_subset_iff.mpr hn
  apply eventually_on_compact hK
  intro z hz
  obtain ⟨u, hu, huA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.2.1.mem_nhds (hKA hz))
  obtain ⟨p, hp⟩ := hpath.joinedIn a ha z (hKA hz)
  let L := (closedBall a t ∪ range p) ∪ closedBall z u
  have hL : IsCompact L :=
    ((isCompact_closedBall _ _).union (isCompact_range p.continuous)).union
      (isCompact_closedBall _ _)
  have hLA : L ⊆ A := union_subset (union_subset htA (range_subset_iff.mpr hp)) huA
  have hpa : a ∈ range p := ⟨0, p.source⟩
  have hpz : z ∈ range p := ⟨1, p.target⟩
  have hpconn : IsPreconnected (range p) := isPreconnected_range p.continuous
  have hLconn : IsPreconnected L :=
    ((convex_closedBall a t).isPreconnected.union a (mem_closedBall_self ht.le) hpa hpconn).union
      z (Or.inr hpz) (mem_closedBall_self hu.le) (convex_closedBall z u).isPreconnected
  refine ⟨closedBall z u, closedBall_mem_nhds _ hu, ?_⟩
  have hmaps := scaled_image_mem_central hV hVo hr (identity_convergence_on_component hs) hL hLA
  filter_upwards [hmaps, hy (closedBall_mem_nhds a ht)] with n hmap hyn w hw
  let g : ℂ → ℂ := fun v => (r n : ℂ) * v
  have hmark : returnLagPoint c r a d n (s n) ∈ g '' L :=
    ⟨_, Or.inl (Or.inl hyn), mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')⟩
  have hC : g '' L ⊆ (puzzleBoundaryAt c Γ (m + s n))ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    have hh := connectedComponentIn_subset _ _ (hmap v hv)
    change (f c)^[m + s n] (g v) ∉ Γ
    rw [iterate_add_apply]
    exact hh
  exact hLconn.image g ((continuous_const.mul continuous_id).continuousOn) |>.subset_connectedComponentIn
    hmark hC ⟨w, Or.inr hw, rfl⟩


private theorem moving_evaluation {U : FreeUltrafilter} {O : ℕ → Set ℂ} {D : Set ℂ}
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ} {w : ℕ → ℂ}
    (h : HolomorphicConvergesOn (freeFilter U) O D F G) (hz : z ∈ D)
    (hw : Tendsto w (freeFilter U) (𝓝 z)) :
    Tendsto (fun n => F n (w n)) (freeFilter U) (𝓝 (G z)) := by
  obtain ⟨t, ht, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.1.1.mem_nhds hz)
  exact (h.2.2 (isCompact_closedBall _ _) hsub).2.tendsto_comp
    (h.1.2 z hz).continuousAt.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hw, hw (closedBall_mem_nhds _ ht)⟩)

private theorem bounded_holomorphic_ultralimit (U : FreeUltrafilter) (O : ℕ → Set ℂ)
    (D : Set ℂ) (g : ℕ → ℂ → ℂ) (hD : IsDomain D)
    (hh : ∀ᶠ n in freeFilter U, HolomorphicOn (O n) (g n))
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in freeFilter U, K ⊆ O n ∧ ∀ z ∈ K, ‖g n z‖ ≤ M) :
    ∃ G, HolomorphicConvergesOn (freeFilter U) O D g G := by
  let _ := freeFilter_neBot U
  obtain ⟨S, hS⟩ := spherical_ultralimit_of_bounded U O D g hD hh
    (fun K hK hKD => (hb K hK hKD).imp fun _ h => h.2)
  have hfinite : ¬ EqOn S (fun _ => sphereInfty) D := by
    intro h
    obtain ⟨z, hz⟩ := hD.1
    obtain ⟨M, hM, hbound⟩ := hb {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have hpos : 0 < 1 / Real.sqrt (1 + M ^ 2) := by positivity
    obtain ⟨n, hn, hc⟩ := (hbound.and
      ((hS {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2 _ hpos)).exists
    have hcz := hc z (mem_singleton z)
    change Chordal.chordal (S z) (sphereFinite (g n z)) < _ at hcz
    rw [h hz, (Chordal.chordal_infty.2 (g n z)).2] at hcz
    have hden : Real.sqrt (1 + ‖g n z‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) := by
      apply Real.sqrt_le_sqrt
      gcongr
      exact hn.2 z (mem_singleton z)
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hden)) hcz
  exact ⟨_, ((finite_spherical_ultralimit U O D g S hD hh hS).resolve_right hfinite).2⟩

private theorem chart_image_in_return {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {s : ℕ → ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ} {X H : ℂ → ℂ}
    (ha : a ∈ identityConvergenceSet c U r s)
    (hX : UnivalentOn unitDisk X) (hX0 : X 0 = a)
    (hZ : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk Z X)
    (hH : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => rescaledIterate c r s n ∘ Z n) H) :
    X '' unitDisk ⊆ returnComponent c U r s a := by
  let _ := freeFilter_neBot U
  let F := rescaledIterate c r s
  let A := returnComponent c U r s a
  have hA := returnComponent_isDomain ha
  have haz : a ∈ A := mem_connectedComponentIn ha
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hXA : X ⁻¹' A ∈ 𝓝 (0 : ℂ) := by
    apply (hX.1.2 0 h0).continuousAt
    rw [hX0]
    exact hA.2.1.mem_nhds haz
  have heq : H =ᶠ[𝓝 (0 : ℂ)] X := by
    filter_upwards [hXA, (show IsOpen unitDisk from isOpen_ball).mem_nhds h0] with z hz hzd
    have hzn := (hZ.2.2 isCompact_singleton (singleton_subset_iff.mpr hzd)).2.tendsto_at
      (mem_singleton z)
    have hl := moving_evaluation (identity_convergence_on_component ha) hz hzn
    have hn := (hH.2.2 isCompact_singleton (singleton_subset_iff.mpr hzd)).2.tendsto_at
      (mem_singleton z)
    exact tendsto_nhds_unique hn hl
  have analytic {g : ℂ → ℂ} (hg : HolomorphicOn unitDisk g) :
      AnalyticOnNhd ℂ g unitDisk :=
    (show DifferentiableOn ℂ g unitDisk from fun z hz =>
      (hg.2 z hz).differentiableWithinAt).analyticOnNhd hg.1
  have hHX : EqOn H X unitDisk :=
    (analytic hH.1).eqOn_of_preconnected_of_eventuallyEq (analytic hX.1)
      (convex_ball (0 : ℂ) 1).isPreconnected h0 heq
  have hi : X '' unitDisk ⊆ identityConvergenceSet c U r s := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, v, ht, hv, hsub, _, G, _, _, _, _, hG, _, _⟩ :=
      regularInverseGermConvergence (freeFilter U) (fun _ => unitDisk) unitDisk Z X z
        unitDisk hZ hz (deriv_ne_zero_of_univalent hX hz) isOpen_ball hz
    let K := closedBall z t
    have hKD : K ⊆ unitDisk := hsub.trans inter_subset_left
    have hconv : TendstoUniformlyOn F id (freeFilter U) (ball (X z) v) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have h₁ := Metric.tendstoUniformlyOn_iff.mp (hZ.2.2 (isCompact_closedBall _ _) hKD).2
        (ε / 2) (half_pos hε)
      have h₂ := Metric.tendstoUniformlyOn_iff.mp (hH.2.2 (isCompact_closedBall _ _) hKD).2
        (ε / 2) (half_pos hε)
      filter_upwards [hG, h₁, h₂] with n hn hn₁ hn₂ w hw
      have hGw : G n w ∈ K := ball_subset_closedBall (hn.2.2.1 hw)
      have he : Z n (G n w) = w := hn.2.2.2 hw
      have hh := hn₂ _ hGw
      rw [Function.comp_apply, he, hHX (hKD hGw)] at hh
      change dist w (rescaledIterate c r s n w) < ε
      have ht₁ := hn₁ _ hGw
      rw [he, dist_comm] at ht₁
      exact (dist_triangle w (X (G n w)) _).trans_lt (by linarith)
    exact mem_sUnion_of_mem (mem_ball_self hv) ⟨X z, v, hv, rfl, hconv.tendstoLocallyUniformlyOn⟩
  exact ((convex_ball (0 : ℂ) 1).isPreconnected.image X
      (fun z hz => (hX.1.2 z hz).continuousAt.continuousWithinAt)).subset_connectedComponentIn
    ⟨0, h0, hX0⟩ hi

private theorem chart_pair_on_limit {U : FreeUltrafilter} {O : ℕ → Set ℂ} {A : Set ℂ}
    {a : ℂ} {b : ℕ → ℂ} {Z I : ℕ → ℂ → ℂ} {X : ℂ → ℂ}
    (hA : IsDomain A) (ha : a ∈ A)
    (hX : UnivalentOn unitDisk X)
    (hZ : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk Z X)
    (hP : ∀ᶠ n in freeFilter U, BiholomorphicPair unitDisk (O n) (Z n) (I n) ∧ Z n 0 = b n)
    (hb : Tendsto b (freeFilter U) (𝓝 a))
    (hE : ∀ K : Set ℂ, IsCompact K → K ⊆ A → ∀ᶠ n in freeFilter U, K ⊆ O n)
    (hXA : MapsTo X unitDisk A) :
    ∃ J, BiholomorphicPair unitDisk A X J := by
  let _ := freeFilter_neBot U
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  obtain ⟨J, hJ⟩ := bounded_holomorphic_ultralimit U O A I hA
    (hP.mono fun _ hp => hp.1.2.1) (fun K hK hKA => by
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [hE K hK hKA, hP] with n hn hp
      exact ⟨hn, fun z hz => (mem_ball_zero_iff.mp (hp.1.2.2.2.1 (hn hz))).le⟩)
  have hJa : J a = 0 := by
    apply tendsto_nhds_unique (moving_evaluation hJ ha hb)
    apply tendsto_const_nhds.congr'
    filter_upwards [hP] with n hn
    rw [← hn.2]
    exact (hn.1.2.2.2.2.1 h0).symm
  have hJI : MapsTo J A unitDisk := by
    intro z hz
    have hlim := (hJ.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
      (mem_singleton z)
    have hle : ‖J z‖ ≤ 1 := le_of_tendsto hlim.norm (by
      filter_upwards [hP, hE {z} isCompact_singleton (singleton_subset_iff.mpr hz)] with n hn hinc
      exact (mem_ball_zero_iff.mp (hn.1.2.2.2.1 (hinc (mem_singleton z)))).le)
    apply mem_ball_zero_iff.mpr
    by_contra! hc
    have hval : ‖J z‖ = 1 := le_antisymm hle hc
    rcases omitted_moving_value_ultralimit U O A I J (fun _ => J z) (J z) hA hJ
        tendsto_const_nhds (hP.mono fun n hn w hw he => by
          have hh := mem_ball_zero_iff.mp (hn.1.2.2.2.1 hw)
          rw [he, hval] at hh
          exact (lt_irrefl _ hh)) with hn | he
    · exact hn z hz rfl
    · have e : (0 : ℂ) = J z := hJa.symm.trans (he ha)
      simp [← e] at hval
  have hr : RightInvOn J X A := by
    intro z hz
    have hlim := (hJ.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
      (mem_singleton z)
    apply tendsto_nhds_unique (moving_evaluation hZ (hJI hz) hlim)
    apply tendsto_const_nhds.congr'
    filter_upwards [hP, hE {z} isCompact_singleton (singleton_subset_iff.mpr hz)] with n hn hinc
    exact (hn.1.2.2.2.2.2 (hinc (mem_singleton z))).symm
  exact ⟨J, hX.1, hJ.1, hXA, hJI,
    fun z hz => hX.2 (hJI (hXA hz)) hz (hr (hXA hz)), hr⟩


private theorem lag_radius_lower {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d s : ℕ → ℕ} {a : ℂ} {m : ℕ} (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hs : a ∈ identityConvergenceSet c U r s)
    (hsq : ∀ᶠ n in freeFilter U, s n ≤ d n)
    (hadm : ∀ᶠ n in freeFilter U, PuzzleAdmissible c Γ (returnStart r a n) (d n) m)
    (hy : Tendsto (fun n => returnLagPoint c r a d n (s n) / (r n : ℂ))
      (freeFilter U) (𝓝 a))
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ returnComponent c U r s a →
      ∀ᶠ n in freeFilter U, (fun z : ℂ => (r n : ℂ) * z) '' K ⊆
        lagPiece c Γ (returnStart r a n) (d n) m (s n)) :
    ∃ t > 0, ∀ᶠ n in freeFilter U, t * r n ≤ lagRadius c Γ (returnStart r a n) (d n) m (s n) := by
  have hA := returnComponent_isDomain hs
  obtain ⟨t, ht, htA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hA.2.1.mem_nhds (mem_connectedComponentIn hs))
  refine ⟨t / 2, half_pos ht, ?_⟩
  filter_upwards [hex _ (isCompact_closedBall _ _) htA, hy (ball_mem_nhds a (half_pos ht)),
    hadm, hsq] with n hn hyn han hsn
  let y := returnLagPoint c r a d n (s n)
  let V := lagPiece c Γ (returnStart r a n) (d n) m (s n)
  obtain ⟨hV, hVs, hVp⟩ := puzzlePiece_domain hΓ (han _ hsn)
  have hyv : y ∈ V := mem_connectedComponentIn (han _ hsn)
  have hball : ball y (t / 2 * r n) ⊆ V := by
    intro w hw
    have hrn : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    apply hn
    refine ⟨w / (r n : ℂ), ?_, mul_div_cancel₀ _ hrn⟩
    rw [mem_closedBall]
    have hd : dist (w / (r n : ℂ)) (y / (r n : ℂ)) < t / 2 := by
      rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
        div_lt_iff₀ (hr.1 n), ← dist_eq_norm]
      exact hw
    exact (dist_triangle _ _ _).trans ((add_lt_add hd (mem_ball.mp hyn)).le.trans
      (add_halves t).le)
  have hfront : (frontier V).Nonempty := nonempty_frontier_iff.mpr ⟨hV.1, hVp⟩
  have hdist : t / 2 * r n ≤ infDist y (frontier V) := by
    apply (le_infDist hfront).mpr
    intro w hw
    by_contra! h
    have hnot : w ∉ V := by
      rw [← (show IsOpen V from hV.2.1).interior_eq]
      exact hw.2
    exact hnot (hball (by rwa [mem_ball, dist_comm]))
  exact hdist.trans (conformalRadius_boundary_bounds hV.2.1 hVs hVp hyv).1

private theorem terminal_height_tendsto {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {a : ℂ} {m : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hrec : Specs.YeChenExp.Exp.Recurs c)
    (hy : Tendsto (fun n => returnLagPoint c r a d n 0) (freeFilter U) (𝓝 0))
    (hc : ∀ᶠ n in freeFilter U, returnLagPoint c r a d n 0 ∈ centralPiece c Γ m)
    (hne : ∀ᶠ n in freeFilter U, returnLagPoint c r a d n 0 ≠ 0) :
    Tendsto (fun n => (lagHeight c Γ (returnStart r a n) (d n) m 0).toReal)
      (freeFilter U) atTop := by
  let V := centralPiece c Γ m
  let y := fun n => returnLagPoint c r a d n 0
  have hdef := recurs_centralOrbitAvoids hΓ hrec m
  obtain ⟨hV, hS, hP⟩ := puzzlePiece_domain hΓ hdef
  have h0 : (0 : ℂ) ∈ V := mem_connectedComponentIn hdef
  have hR := isRiemannComponent_of_domain hV.2.1 hS hP h0
  let φ := (normalizedRiemannPair V 0).1
  let η := (normalizedRiemannPair V 0).2
  obtain ⟨_, hφ, hφ0, _⟩ := normalized_riemann_pair hR
  have hcomp := hV.2.2.connectedComponentIn h0
  have h0D : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hη0 : η 0 = 0 := by
    have hh : η (φ 0) = 0 := hφ.2.2.2.2.1 h0D
    exact (congrArg η hφ0.symm).trans hh
  have ht := (hφ.2.1.2 0 (hcomp.symm ▸ h0)).continuousAt.tendsto.comp hy
  change Tendsto (fun n => η (y n)) (freeFilter U) (𝓝 (η 0)) at ht
  rw [hη0] at ht
  have hp : ∀ᶠ n in freeFilter U, 0 < ‖η (y n)‖ := by
    filter_upwards [hc, hne] with n hn hnn
    apply norm_pos_iff.mpr
    intro he
    have hh : φ (η (y n)) = y n := hφ.2.2.2.2.2 (hcomp.symm ▸ hn)
    exact hnn (hh.symm.trans ((congrArg φ he).trans hφ0))
  have hnorm := ht.norm
  rw [norm_zero] at hnorm
  have hlog := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hnorm, hp⟩)
  apply (tendsto_neg_atBot_atTop.comp hlog).congr'
  filter_upwards [hc, hne] with n hn hnn
  have hpiece : lagPiece c Γ (returnStart r a n) (d n) m 0 = V := by
    change connectedComponentIn (puzzleBoundaryAt c Γ (m + 0))ᶜ (y n) = V
    rw [Nat.add_zero]
    exact (connectedComponentIn_eq hn).symm
  change -(Real.log ‖η (y n)‖) = (Specs.YeChenExp.Geometry.green
    (lagPiece c Γ (returnStart r a n) (d n) m 0) 0 (y n)).toReal
  rw [hpiece]
  exact (planeGreen_eq_riemann hR hφ hφ0 (hcomp.symm ▸ hn) hnn).symm

private theorem relative_derivative_ratio {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {χ ψ : ℂ → ℂ} (hi : 1 ≤ i) (hq : i ≤ q)
    (hp : IsLagRiemannPair c Γ x q m i χ ψ) (hy : lagPoint c x q 0 ≠ 0)
    (hd : deriv χ 0 = (lagRadius c Γ x q m i : ℂ))
    (hρ : 0 ≤ lagRadius c Γ x q m i) :
    ‖deriv (relativeLagMap c x q i χ) 0‖ =
      lagRadius c Γ x q m i * ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ / ‖lagPoint c x q 0‖ := by
  let L := relativeLagMap c x q i χ
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hχ := hp.1.1.2 0 h0
  have hL : DifferentiableAt ℂ L 0 :=
    (((f_differentiable c).iterate (i - 1) _).comp 0 hχ).sub_const _
  have hL0 : L 0 = 0 := by
    change (f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
    rw [hp.2, iterate_mark hi hq, sub_self]
  have he : (f c)^[i] ∘ χ = fun z => lagPoint c x q 0 * Complex.exp (L z) :=
    funext (relativeLagMap_exp hi hq hp)
  have hde := (((Complex.hasDerivAt_exp (L 0)).comp 0 hL.hasDerivAt).const_mul
    (lagPoint c x q 0)).deriv
  have hn := congrArg (fun g : ℂ → ℂ => ‖deriv g 0‖) he
  rw [show ‖deriv (fun z => lagPoint c x q 0 * Complex.exp (L z)) 0‖ =
      ‖lagPoint c x q 0‖ * ‖deriv L 0‖ by rw [show deriv (fun z => lagPoint c x q 0 * Complex.exp (L z)) 0 = _ from hde,
        hL0, Complex.exp_zero, one_mul, norm_mul],
    deriv_comp 0 ((f_differentiable c).iterate i _) hχ, hp.2, hd, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ] at hn
  apply (eq_div_iff (norm_ne_zero_iff.mpr hy)).mpr
  rw [mul_comm ‖deriv L 0‖, ← hn, mul_comm]


private theorem recovered_lag {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d s : ℕ → ℕ} {a : ℂ} (m : ℕ)
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type)
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (ha : a ≠ 0) (hd : RecoveryReturn c U r d a)
    (hspos : PositiveTime U s) (hsd : ∀ᶠ n in freeFilter U, s n ≤ d n)
    (hys : Tendsto (fun n => returnLagPoint c r a d n (s n) / (r n : ℂ)) (freeFilter U) (𝓝 a))
    (hs : a ∈ identityConvergenceSet c U r s) :
    let A := returnComponent c U r d a
    let x := returnStart r a
    let y := returnLagPoint c r a d
    let ρ := fun n => lagRadius c Γ (x n) (d n) m (s n)
    let W := fun n => relativeWidth c Γ (x n) (d n) m (s n)
    let Q := fun n => ρ n * ‖deriv ((f c)^[s n]) (y n (s n))‖ / ‖y n 0‖
    (∀ K : Set ℂ, IsCompact K → K ⊆ A → ∀ᶠ n in freeFilter U,
      (fun z : ℂ => (r n : ℂ) * z) '' K ⊆ lagPiece c Γ (x n) (d n) m (s n)) ∧
    Asymp (freeFilter U) ρ r ∧ Asymp (freeFilter U) Q (fun _ => 1) ∧
    (∀ᶠ n in freeFilter U, 0 < W n) ∧
    Tendsto (fun n => Q n / W n) (freeFilter U) (𝓝 2) ∧
    (∃ χ ψ : ℕ → ℂ → ℂ, ∃ X J : ℂ → ℂ,
      (∀ᶠ n in freeFilter U, IsLagRiemannPair c Γ (x n) (d n) m (s n) (χ n) (ψ n) ∧
        deriv (χ n) 0 = (ρ n : ℂ)) ∧
      BiholomorphicPair unitDisk A X J ∧ X 0 = a ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
        (fun n z => χ n z / (r n : ℂ)) X) ∧
    Tendsto (fun n => ρ n / r n) (freeFilter U) (𝓝 (conformalRadius A a)) ∧
    Tendsto W (freeFilter U) (𝓝 (conformalRadius A a / ‖a‖ / 2)) := by
  dsimp only
  let _ := freeFilter_neBot U
  let A := returnComponent c U r s a
  let x := returnStart r a
  let y := returnLagPoint c r a d
  let V := fun n => lagPiece c Γ (x n) (d n) m (s n)
  let ρ := fun n => lagRadius c Γ (x n) (d n) m (s n)
  let W := fun n => relativeWidth c Γ (x n) (d n) m (s n)
  let Q := fun n => ρ n * ‖deriv ((f c)^[s n]) (y n (s n))‖ / ‖y n 0‖
  let b := fun n => y n (s n) / (r n : ℂ)
  let e := fun n => y n 0 / (r n : ℂ)
  let T := fun n => (lagHeight c Γ (x n) (d n) m 0).toReal
  let F := rescaledIterate c r s
  have hAs : A = returnComponent c U r d a := hd.2.2.1 s hspos hsd hs
  have hA := returnComponent_isDomain hs
  have haA : a ∈ A := mem_connectedComponentIn hs
  have h0D : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hD : IsDomain unitDisk :=
    ⟨⟨0, h0D⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  obtain ⟨he, Hm⟩ := returnOrbitBounds_conditional hscale hreg hΓ hr ha hd
  obtain ⟨ε, M, hε, hM, hbnd⟩ := Hm m
  have hadm := hbnd.mono fun _ hn => hn.2.1
  have hnz : ∀ᶠ n in freeFilter U, y n 0 ≠ 0 := hbnd.mono fun n hn =>
    norm_pos_iff.mp ((mul_pos hε (hr.1 n)).trans_le (hn.2.2.1 0 (Nat.zero_le _)))
  have hy0 : Tendsto (fun n => y n 0) (freeFilter U) (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2).mul he
    simp only [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr' (Eventually.of_forall fun n => ?_)
    change (r n : ℂ) * e n = y n 0
    exact mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')
  have ht := terminal_height_tendsto hΓ hreg.2 hy0 (hbnd.mono fun _ hn => hn.1) hnz
  have ht1 : ∀ᶠ n in freeFilter U, 1 ≤ T n := ht (eventually_ge_atTop 1)
  have hnormal : Tendsto (fun n => Real.exp (-T n)) (freeFilter U) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hE := eventual_piece_exhaustion (m := m) hΓ hreg.2 hr hs hys
  obtain ⟨k, hk, hlo⟩ := lag_radius_lower hΓ hr hs hsd hadm hys hE
  obtain ⟨C, hC, hUpper⟩ := lagRadius_le_of_height_le M hM.le
  have hbupper : ∀ᶠ n in freeFilter U, ‖b n‖ ≤ ‖a‖ + 1 :=
    (hys.norm.eventually_lt_const (by linarith : ‖a‖ < ‖a‖ + 1)).mono fun _ hn => hn.le
  have hyupper : ∀ᶠ n in freeFilter U, ρ n ≤ (C * (‖a‖ + 1)) * r n := by
    filter_upwards [hbupper, hbnd, hspos, hsd] with n hbn hnn hsn hdn
    have hh := hUpper hΓ hnn.2.1 hdn (hnn.2.2.2 _ hsn hdn)
    have hys' : ‖y n (s n)‖ ≤ (‖a‖ + 1) * r n := by
      change ‖y n (s n) / (r n : ℂ)‖ ≤ _ at hbn
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, div_le_iff₀ (hr.1 n)] at hbn
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hys' hC.le)
  let upper := C * (‖a‖ + 1)
  have hu : 0 < upper := by dsimp [upper]; positivity
  have har : Asymp (freeFilter U) ρ r := ⟨⟨upper, hu, hyupper⟩,
    ⟨k⁻¹, inv_pos.mpr hk, hlo.mono fun n hn => by
      rw [← div_eq_inv_mul, le_div_iff₀ hk, mul_comm]
      exact hn⟩⟩
  have hFn := identity_convergence_on_component hs
  have hdf := iteratedDeriv_compactConvergesOn (freeFilter U) (fun _ => univ) A F id hFn 1
  have hder : Tendsto (fun n => deriv ((f c)^[s n]) (y n (s n))) (freeFilter U) (𝓝 1) := by
    obtain ⟨t, ht', htA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.2.1.mem_nhds haA)
    have hh := (hdf (isCompact_closedBall _ _) htA).2.tendsto_comp
      (show ContinuousWithinAt (iteratedDeriv 1 (id : ℂ → ℂ)) (closedBall a t) a by
        rw [iteratedDeriv_one, deriv_id']; exact continuousWithinAt_const)
      (tendsto_nhdsWithin_iff.mpr ⟨hys, hys (closedBall_mem_nhds a ht')⟩)
    simp only [iteratedDeriv_one, deriv_id] at hh
    apply hh.congr' (Eventually.of_forall fun n => ?_)
    rw [deriv_rescaledIterate c r s n (b n) (hr.1 n).ne']
    change deriv ((f c)^[s n]) ((r n : ℂ) * (y n (s n) / (r n : ℂ))) = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')]
  let v := fun n => ‖deriv ((f c)^[s n]) (y n (s n))‖ / ‖e n‖
  have hnA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hv : Tendsto v (freeFilter U) (𝓝 (1 / ‖a‖)) := by
    have hh := hder.norm.div he.norm hnA.ne'
    rw [norm_one] at hh
    exact hh
  have hQ : ∀ n, Q n = (ρ n / r n) * v n := by
    intro n
    dsimp [Q, v, e]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le]
    rw [div_div_eq_mul_div]
    ring_nf
    simp [(hr.1 n).ne']
  have hqmin : ∀ᶠ n in freeFilter U, k * ((1 / ‖a‖) / 2) ≤ Q n := by
    filter_upwards [hlo, hv.eventually_const_lt (half_lt_self (one_div_pos.mpr hnA))] with n hn hnv
    rw [hQ]
    exact mul_le_mul ((le_div_iff₀ (hr.1 n)).mpr hn)
      hnv.le (by positivity) (hk.le.trans ((le_div_iff₀ (hr.1 n)).mpr hn))
  have hqmax : ∀ᶠ n in freeFilter U, Q n ≤ upper * (1 / ‖a‖ + 1) := by
    filter_upwards [hyupper, hv.eventually_lt_const (by linarith : 1 / ‖a‖ < 1 / ‖a‖ + 1),
      hlo] with n hn hnv hln
    rw [hQ]
    exact mul_le_mul ((div_le_iff₀ (hr.1 n)).mpr hn) hnv.le (by
      exact (div_nonneg (norm_nonneg _) (norm_nonneg _))) hu.le
  have haq : Asymp (freeFilter U) Q (fun _ => 1) :=
    ⟨⟨upper * (1 / ‖a‖ + 1), by positivity, hqmax.mono fun n hn => by simpa only [mul_one] using hn⟩,
      ⟨(k * ((1 / ‖a‖) / 2))⁻¹, by positivity, hqmin.mono fun _ hn => by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        exact hn⟩⟩
  have hp : ∀ᶠ n in freeFilter U, ∃ χ ψ,
      IsLagRiemannPair c Γ (x n) (d n) m (s n) χ ψ ∧ deriv χ 0 = (ρ n : ℂ) := by
    filter_upwards [hadm, hsd] with n hn hsn
    have hR := markedPiece_component hΓ hn hsn
    obtain ⟨_, hP, hmark, t, ht', hdt⟩ := normalized_riemann_pair hR
    have hρ := conformalRadius_eq_norm_deriv hR hP hmark
    rw [hdt, Complex.norm_real, Real.norm_of_nonneg ht'.le] at hρ
    rw [markedPiece_eq_component hΓ hn hsn] at hP
    exact ⟨_, _, ⟨hP, hmark⟩, by rw [hdt]; exact congrArg Complex.ofReal hρ.symm⟩
  classical
  let χ : ℕ → ℂ → ℂ := fun n => if h : ∃ χ ψ,
      IsLagRiemannPair c Γ (x n) (d n) m (s n) χ ψ ∧ deriv χ 0 = (ρ n : ℂ)
    then h.choose else fun _ => 0
  let ψ : ℕ → ℂ → ℂ := fun n => if h : ∃ χ ψ,
      IsLagRiemannPair c Γ (x n) (d n) m (s n) χ ψ ∧ deriv χ 0 = (ρ n : ℂ)
    then h.choose_spec.choose else fun _ => 0
  have hχ : ∀ᶠ n in freeFilter U, IsLagRiemannPair c Γ (x n) (d n) m (s n) (χ n) (ψ n) ∧
      deriv (χ n) 0 = (ρ n : ℂ) := hp.mono fun n hn => by
    simpa only [χ, ψ, dite_eq_left hn] using hn.choose_spec.choose_spec
  have hcent : ∀ᶠ n in freeFilter U, lagPiece c Γ (x n) (d n) m 0 = centralPiece c Γ m :=
    hbnd.mono fun n hn => by
      change connectedComponentIn (puzzleBoundaryAt c Γ (m + 0))ᶜ (y n 0) = centralPiece c Γ m
      rw [Nat.add_zero]
      exact (connectedComponentIn_eq hn.1).symm
  let L := fun n => relativeLagMap c (x n) (d n) (s n) (χ n)
  have hwpos : ∀ᶠ n in freeFilter U, 0 < W n := ht1.mono fun n hn =>
    mul_pos (zero_lt_one.trans_le hn) (Finset.prod_pos fun _ _ => B_positive _ ENNReal.toReal_nonneg)
  obtain ⟨C₁, hC₁, herror⟩ := relativeLagMap_deriv_error
  have herror' : ∀ᶠ n in freeFilter U, |Q n / W n - 2| ≤ C₁ * Real.exp (-T n) := by
    filter_upwards [hχ, hadm, hspos, hsd, hnz, hlo, hcent, ht1, hwpos] with
      n hn hnAdm hnPos hnle hny hnl hnc hnT hW
    have hde := relative_derivative_ratio hnPos hnle hn.1 hny hn.2
      ((mul_pos hk (hr.1 n)).le.trans hnl)
    have herr := herror hΓ hnAdm hnPos hnle hn.1 hnc hnT
    change |‖deriv (L n) 0‖ - 2 * W n| ≤ C₁ * Real.exp (-T n) * W n at herr
    change ‖deriv (L n) 0‖ = Q n at hde
    rw [hde] at herr
    have hquot : Q n / W n - 2 = (Q n - 2 * W n) / W n := by
      rw [sub_div, mul_div_cancel_right₀ _ hW.ne']
    rwa [hquot, abs_div, abs_of_pos hW, div_le_iff₀ hW]
  have hQW : Tendsto (fun n => Q n / W n) (freeFilter U) (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hz := (hnormal.const_mul C₁)
    rw [mul_zero] at hz
    filter_upwards [herror', hz.eventually_lt_const hδ] with n hn hn'
    rw [Real.dist_eq]
    exact hn.trans_lt hn'
  obtain ⟨Qmax, hQmax, hq⟩ := haq.1
  have hwmax : ∀ᶠ n in freeFilter U, W n ≤ Qmax := by
    filter_upwards [hQW.eventually_const_lt (one_lt_two : (1 : ℝ) < 2), hwpos, hq] with n hn hp hqn
    exact (by simpa only [one_mul] using (lt_div_iff₀ hp).mp hn : W n < Q n).le.trans
      (by simpa only [mul_one] using hqn)
  let Z := fun n z => χ n z / (r n : ℂ)
  let I := fun n z => ψ n ((r n : ℂ) * z)
  let O := fun n => (fun z : ℂ => (r n : ℂ) * z) ⁻¹' V n
  have hpScale : ∀ᶠ n in freeFilter U, BiholomorphicPair unitDisk (O n) (Z n) (I n) ∧
      Z n 0 = b n := by
    filter_upwards [hχ] with n hn
    obtain ⟨⟨hχh, hψh, hχm, hψm, hχl, hχr⟩, hmark⟩ := hn.1
    have hnz' : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    have e₁ (z : ℂ) : (r n : ℂ) * Z n z = χ n z := mul_div_cancel₀ _ hnz'
    have e₂ (z : ℂ) : ((r n : ℂ) * z) / (r n : ℂ) = z := mul_div_cancel_left₀ _ hnz'
    refine ⟨⟨⟨hχh.1, fun z hz => (hχh.2 z hz).div_const _⟩,
      ⟨hψh.1.preimage (continuous_const.mul continuous_id), fun z hz =>
        (hψh.2 _ hz).comp z (differentiableAt_id.const_mul _)⟩,
      fun z hz => ?_, fun z hz => hψm hz, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
    · change (r n : ℂ) * Z n z ∈ V n
      rw [e₁]
      exact hχm hz
    · change ψ n ((r n : ℂ) * Z n z) = z
      rw [e₁]
      exact hχl hz
    · change χ n (ψ n ((r n : ℂ) * z)) / (r n : ℂ) = z
      rw [hχr hz, e₂]
    · change χ n 0 / (r n : ℂ) = _
      rw [hmark]
  have hZd : ∀ᶠ n in freeFilter U, deriv (Z n) 0 = ((ρ n / r n : ℝ) : ℂ) := by
    filter_upwards [hχ] with n hn
    change deriv (fun z => χ n z / (r n : ℂ)) 0 = _
    rw [((hn.1.1.1.2 0 h0D).hasDerivAt.div_const (r n : ℂ)).deriv, hn.2, Complex.ofReal_div]
  have hZnorm : ∀ᶠ n in freeFilter U, ‖deriv (Z n) 0‖ = ρ n / r n := by
    filter_upwards [hZd, hlo] with n hn hln
    rw [hn, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      ((mul_pos hk (hr.1 n)).le.trans hln) (hr.1 n).le)]
  let S := closedBall (0 : ℂ) upper ∩ {z : ℂ | k ≤ ‖z‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have h0S : (0 : ℂ) ∉ S := fun h => hk.not_ge (by simpa using h.2)
  have hbB := hys (closedBall_mem_nhds a zero_lt_one)
  have hZev : ∀ᶠ n in freeFilter U, UnivalentOn unitDisk (Z n) ∧
      Z n 0 ∈ closedBall a 1 ∧ deriv (Z n) 0 ∈ S := by
    filter_upwards [hpScale, hbB, hZnorm, hlo, hyupper] with n hn hbn hnorm hln hun
    refine ⟨⟨hn.1.1, hn.1.2.2.2.2.1.injOn⟩, hn.2.symm ▸ hbn, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, hnorm]
      exact (div_le_iff₀ (hr.1 n)).mpr hun
    · change k ≤ ‖deriv (Z n) 0‖
      rw [hnorm]
      exact (le_div_iff₀ (hr.1 n)).mpr hln
  obtain ⟨X, hX, _, _, hZ⟩ := koebe_marked_ultralimit U (fun _ => unitDisk) unitDisk Z
    (fun _ => 0) 0 (closedBall a 1) S hD h0D tendsto_const_nhds
    (isCompact_closedBall _ _) hS h0S hZev (fun _ _ hKD => Eventually.of_forall fun _ => hKD)
  have hX0 : X 0 = a := tendsto_nhds_unique
    ((hZ.2.2 isCompact_singleton (singleton_subset_iff.mpr h0D)).2.tendsto_at (mem_singleton 0))
    (hys.congr' (hpScale.mono fun _ hn => hn.2.symm))
  have hFZ : ∃ H, HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => F n ∘ Z n) H := by
    apply bounded_holomorphic_ultralimit U _ _ _ hD
    · filter_upwards [hpScale] with n hn
      refine ⟨isOpen_ball, fun z hz => ?_⟩
      have hf := ((f_differentiable c).iterate (s n)).comp (differentiable_id.const_mul (r n : ℂ))
      exact (hf.div_const (r n : ℂ) (Z n z)).comp z (hn.1.1.2 z hz)
    · intro K hK hKD
      obtain ⟨_, _, B, _, _, hB, _, hbLocal⟩ := lagMap_local_bounds K hK hKD M hM.le
      refine ⟨(‖a‖ + 1) * Real.exp (B * Qmax), by positivity, ?_⟩
      have heup := he.norm.eventually_lt_const (by linarith : ‖a‖ < ‖a‖ + 1)
      filter_upwards [hχ, hbnd, hspos, hsd, hcent, ht1, heup, hwmax] with
        n hn hbn hnpos hnsd hnc hnt hne hnW
      refine ⟨hKD, fun z hz => ?_⟩
      have hbound := (hbLocal hΓ hbn.2.1 hnsd hn.1
        (fun j hj => hbn.2.2.2 j (Finset.mem_Ico.mp hj).1
          ((Finset.mem_Ico.mp hj).2.le.trans hnsd))).2 hnpos hnc hnt z hz
      have hrel := relativeLagMap_exp hnpos hnsd hn.1 z
      have hfnz : (F n ∘ Z n) z = e n * Complex.exp (L n z) := by
        change (f c)^[s n] ((r n : ℂ) * (χ n z / (r n : ℂ))) / (r n : ℂ) = _
        rw [mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')]
        rw [show (f c)^[s n] (χ n z) = y n 0 * Complex.exp (L n z) from hrel]
        exact mul_div_right_comm _ _ _
      rw [hfnz, norm_mul, Complex.norm_exp]
      refine mul_le_mul hne.le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
      exact (Complex.re_le_norm _).trans
        (hbound.2.2.2.trans (mul_le_mul_of_nonneg_left hnW hB.le))
  obtain ⟨H, hH⟩ := hFZ
  have hXA := chart_image_in_return hs hX hX0 hZ hH
  obtain ⟨J, hJ⟩ := chart_pair_on_limit hA haA hX hZ hpScale hys
    (fun K hK hKA => (hE K hK hKA).mono fun n hn z hz => hn ⟨z, hz, rfl⟩)
    (fun z hz => hXA ⟨z, hz, rfl⟩)
  have hRA := isRiemannComponent_of_domain hA.2.1
    (returnComponent_simplyConnected hs)
    (fun h => returnComponent_omits_zero hΓ.1 hr hspos hs (show (0 : ℂ) ∈ returnComponent c U r s a by rw [h]; trivial)) haA
  have hRadius : conformalRadius A a = ‖deriv X 0‖ :=
    conformalRadius_eq_norm_deriv hRA (by rwa [hA.2.2.connectedComponentIn haA]) hX0
  have hcr : Tendsto (fun n => ρ n / r n) (freeFilter U) (𝓝 (conformalRadius A a)) := by
    rw [hRadius]
    have hh := ((iteratedDeriv_compactConvergesOn _ _ _ _ _ hZ 1 isCompact_singleton
      (singleton_subset_iff.mpr h0D)).2.tendsto_at (mem_singleton 0)).norm
    simp only [iteratedDeriv_one] at hh
    exact hh.congr' hZnorm
  have hWlim : Tendsto W (freeFilter U) (𝓝 (conformalRadius A a / ‖a‖ / 2)) := by
    have hh := (hcr.mul hv).congr' (Eventually.of_forall fun n => (hQ n).symm)
    rw [mul_one_div] at hh
    apply (hh.div hQW two_ne_zero).congr'
    filter_upwards [hwpos, hqmin] with n hn hqn
    have hQpos : 0 < Q n := (by positivity : 0 < k * ((1 / ‖a‖) / 2)).trans_le hqn
    simp [hQpos.ne']
  rw [← hAs]
  exact ⟨hE, har, haq, hwpos, hQW, ⟨χ, ψ, X, J, hχ, hJ, hX0, hZ⟩, hcr, hWlim⟩

theorem recoverReturnWidths_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    recoverReturnWidths_type := by
  intro c μ Γ U r d s a m hreg hΓ hr ha hd hspos hsd hys hs
  obtain ⟨hE, hρ, hQ, hW, hratio, hχ, hcr, hWs⟩ :=
    recovered_lag m hscale hreg hΓ hr ha hd hspos hsd hys hs
  have hyD : Tendsto (fun n => returnLagPoint c r a d n (d n) / (r n : ℂ)) (freeFilter U) (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      change a = (f c)^[d n - d n] ((r n : ℂ) * a) / (r n : ℂ)
      simp [mul_div_cancel_left₀ _ (show (r n : ℂ) ≠ 0 by exact_mod_cast (hr.1 n).ne')]
  obtain ⟨_, _, _, _, _, _, _, hWd⟩ :=
    recovered_lag m hscale hreg hΓ hr ha hd hd.1 (Eventually.of_forall fun _ => le_rfl) hyD hd.2.1
  have hA := returnComponent_isDomain hd.2.1
  have haA := mem_connectedComponentIn hd.2.1
  have hR := isRiemannComponent_of_domain hA.2.1
    (returnComponent_simplyConnected hd.2.1)
    (fun h => returnComponent_omits_zero hΓ.1 hr hd.1 hd.2.1 (show (0 : ℂ) ∈ returnComponent c U r d a by rw [h]; trivial)) haA
  have hne : conformalRadius (returnComponent c U r d a) a / ‖a‖ / 2 ≠ 0 :=
    div_ne_zero (div_ne_zero (conformalRadius_pos hR).ne' (norm_ne_zero_iff.mpr ha)) two_ne_zero
  have hlim := hWs.div hWd hne
  rw [div_self hne] at hlim
  exact ⟨hE, hρ, hQ, hW, hratio, hχ, hcr, hlim⟩

end YeChenExp

theorem _root_.«YeChenExp».«recoverReturnWidths» : _root_.«Specs».«YeChenExp».«LRecoverWidth».«recoverReturnWidths_type» :=
  @_root_.«YeChenExp».«recoverReturnWidths_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)
theorem _root_.«YeChenExp».«returnOrbitBounds» : _root_.«Specs».«YeChenExp».«LRecoverWidth».«returnOrbitBounds_type» :=
  @_root_.«YeChenExp».«returnOrbitBounds_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)

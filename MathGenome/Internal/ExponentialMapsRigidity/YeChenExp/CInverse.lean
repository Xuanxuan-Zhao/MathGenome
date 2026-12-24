import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
noncomputable section

open Function Set Filter Metric D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CLocalWidth Specs.YeChenExp.CInverse

theorem inverseLagMap_bounds_conditional
    (hexp : relativeLagMap_exp_type) (hadd : additiveLagMap_deriv_zero_type)
    (hrel : relativeLagMap_deriv_zero_type) (herr : relativeLagMap_deriv_error_type)
    (hlocal : lagMap_local_bounds_type) : inverseLagMap_bounds_type :=
  ⟨hexp, hadd, hrel, herr, hlocal⟩

theorem relativeInverse_radius_le_one_conditional : relativeInverse_radius_le_one_type := by
  intro c y₀ i r h hc hi heq
  by_contra! hr
  have hmem : (-1 : ℂ) ∈ disk 0 r := by
    change dist (-1 : ℂ) 0 < r
    simpa using hr
  have hval : (f c)^[i] (h (-1)) = 0 := by
    have he := heq hmem
    change (f c)^[i] (h (-1)) = y₀ * (1 + -1) at he
    simpa using he
  exact iterate_ne_zero hc (by omega : 0 < i) _ hval

private theorem markedPiece_component {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q) :
    IsRiemannComponent (lagPiece c Γ x q m i) (lagPoint c x q i) := by
  obtain ⟨hU, hs, hp⟩ := puzzlePiece_domain hΓ (hadm i hi)
  exact isRiemannComponent_of_domain hU.2.1 hs hp (mem_connectedComponentIn (hadm i hi))

private theorem markedPiece_eq_component {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q) :
    connectedComponentIn (lagPiece c Γ x q m i) (lagPoint c x q i) =
      lagPiece c Γ x q m i := by
  obtain ⟨_, hs, _⟩ := puzzlePiece_domain hΓ (hadm i hi)
  exact hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn
    (mem_connectedComponentIn (hadm i hi))

private theorem exists_marked_chart {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q) :
    ∃ χ ψ, IsLagRiemannPair c Γ x q m i χ ψ := by
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair (markedPiece_component hΓ hadm hi)
  rw [markedPiece_eq_component hΓ hadm hi] at hp
  exact ⟨_, _, hp, h0⟩

private theorem iterate_mark {c x : ℂ} {q i j : ℕ} (hji : j ≤ i) (hiq : i ≤ q) :
    (f c)^[i - j] (lagPoint c x q i) = lagPoint c x q j := by
  change (f c)^[i - j] ((f c)^[q - i] x) = (f c)^[q - j] x
  rw [← iterate_add_apply]
  congr 2
  omega

private theorem inverse_from_displacement
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ L τ : ℂ → ℂ} {R d : ℝ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hχ : IsLagRiemannPair c Γ x q m i χ ψ)
    (hR : 0 < R) (hsub : disk 0 R ⊆ unitDisk)
    (hd : 0 < d) (hsize : d ≤ R * ‖deriv L 0‖ / 4)
    (hL : UnivalentOn (disk 0 R) L) (hL0 : L 0 = 0)
    (hτ : ∀ z, (f c)^[i] (χ z) = τ (L z)) :
    ∃ h, IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i) τ d h ∧
      ‖deriv h 0‖ = lagRadius c Γ x q m i / ‖deriv L 0‖ := by
  have hdom : IsDomain (disk 0 R) :=
    ⟨⟨0, mem_ball_self hR⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  obtain ⟨g, hg, hg'⟩ :=
    UnivalentHolomorphicInverse.injective_holomorphic_inverse _ _ hdom hL.1 hL.2
  have himage : disk 0 d ⊆ L '' disk 0 R := by
    apply Subset.trans (ball_subset_ball hsize)
    have hq := quarter L 0 R hR hL
    rw [hL0] at hq
    exact hq
  have hg0 : g 0 = 0 := by
    simpa only [hL0] using hg.2.2.2.2.1 (mem_ball_self hR)
  obtain ⟨hp, hχ0⟩ := hχ
  have hgmap : MapsTo g (disk 0 d) (disk 0 R) := fun _ hz => hg.2.2.2.1 (himage hz)
  have hgleft := hg.2.2.2.2.2
  have hgd := (hg' 0 (himage (mem_ball_self hd))).1
  rw [hg0] at hgd
  have hχd := (hp.1.2 0 (mem_ball_self zero_lt_one)).hasDerivAt
  have hcomp : HasDerivAt (χ ∘ g) (deriv χ 0 * (1 / deriv L 0)) 0 :=
    (show HasDerivAt χ (deriv χ 0) (g 0) by rwa [hg0]).comp 0 hgd
  refine ⟨χ ∘ g, ⟨hd, ?_, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · simpa only [comp_apply, hg0] using hχ0
  · intro z hz
    exact (hp.1.2 _ (hsub (hgmap hz))).comp z (hg.2.1.2 _ (himage hz))
  · intro z hz w hw he
    have hgw := congrArg ψ he
    change ψ (χ (g z)) = ψ (χ (g w)) at hgw
    rw [hp.2.2.2.2.1 (hsub (hgmap hz)), hp.2.2.2.2.1 (hsub (hgmap hw))] at hgw
    rw [← hgleft (himage hz), ← hgleft (himage hw), hgw]
  · exact fun _ hz => hp.2.2.1 (hsub (hgmap hz))
  · intro z hz
    change (f c)^[i] (χ (g z)) = τ z
    rw [hτ, hgleft (himage hz)]
  · rw [hcomp.deriv, norm_mul, norm_div, norm_one, mul_one_div]
    congr 1
    have hpair : BiholomorphicPair unitDisk
        (connectedComponentIn (lagPiece c Γ x q m i) (lagPoint c x q i)) χ ψ := by
      rw [markedPiece_eq_component hΓ hadm hi]
      exact hp
    exact (conformalRadius_eq_norm_deriv (markedPiece_component hΓ hadm hi) hpair hχ0).symm

private theorem coherent_inverse_family {c x : ℂ} {Γ : Set ℂ} {q m l : ℕ}
    {τ : ℂ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
    (hc : c ≠ 0) (hl : l ≤ q) (h0 : h 0 = τ)
    (hh : ∀ i ≤ l, 0 < i →
      IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i) τ (r i) (h i)) :
    LagInverseCoherent c l τ r h := by
  refine ⟨h0, ?_⟩
  intro i hi j hj hj0
  obtain ⟨hri, hi0, hui, _, hei⟩ := hh i hi (hj0.trans_le hj)
  obtain ⟨hrj, hjz, huj, _, hej⟩ := hh j (hj.trans hi) hj0
  let F := (f c)^[i - j] ∘ h i
  let G := h j
  let S := disk (0 : ℂ) (r i) ∩ disk 0 (r j)
  have hs0 : (0 : ℂ) ∈ S := ⟨mem_ball_self hri, mem_ball_self hrj⟩
  have hsOpen : IsOpen S := isOpen_ball.inter isOpen_ball
  have hsConn : IsPreconnected S := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hF : ∀ z ∈ S, DifferentiableAt ℂ F z :=
    fun z hz => (hasDerivAt_iterate c (i - j) (h i z)).differentiableAt.comp z (hui.1.2 z hz.1)
  have hG : ∀ z ∈ S, DifferentiableAt ℂ G z := fun z hz => huj.1.2 z hz.2
  have hcentF : F 0 = lagPoint c x q j := by
    change (f c)^[i - j] (h i 0) = _
    rw [hi0, iterate_mark hj (hi.trans hl)]
  have hcentG : G 0 = lagPoint c x q j := hjz
  have hcon := iterate_conformal hc j
  obtain ⟨U, V, k, hmem, _, _, hpair, _, _⟩ :=
    LocalHolomorphicInverse.local_holomorphic_inverse univ ((f c)^[j])
      (lagPoint c x q j) hcon.1 (mem_univ _) (hcon.2 _ (mem_univ _))
  have heF : ∀ᶠ z in 𝓝 (0 : ℂ), F z ∈ U :=
    (hF 0 hs0).continuousAt.eventually_mem (hpair.1.1.mem_nhds (hcentF.symm ▸ hmem))
  have heG : ∀ᶠ z in 𝓝 (0 : ℂ), G z ∈ U :=
    (hG 0 hs0).continuousAt.eventually_mem (hpair.1.1.mem_nhds (hcentG.symm ▸ hmem))
  have heq : F =ᶠ[𝓝 0] G := by
    filter_upwards [heF, heG, hsOpen.mem_nhds hs0] with z hzF hzG hz
    have hFτ : (f c)^[j] (F z) = τ z := by
      change (f c)^[j] ((f c)^[i - j] (h i z)) = _
      rw [← iterate_add_apply, Nat.add_sub_of_le hj]
      exact hei hz.1
    exact (hpair.2.2.2.2.1 hzF).symm.trans
      ((congrArg k (hFτ.trans (hej hz.2).symm)).trans (hpair.2.2.2.2.1 hzG))
  have haF : AnalyticOnNhd ℂ F S :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hF z hz).differentiableWithinAt) hsOpen
  have haG : AnalyticOnNhd ℂ G S :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hG z hz).differentiableWithinAt) hsOpen
  exact haF.eqOn_of_preconnected_of_eventuallyEq haG hsConn hs0 heq

/-- Compatibility on a common disk, including the terminal projection at lag zero. -/
theorem lagInverseCoherent_on_common_disk {c : ℂ} {l : ℕ} {τ : ℂ → ℂ}
    {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
    (hcoh : LagInverseCoherent c l τ r h)
    (he : ∀ i ≤ l, 0 < i → EqOn ((f c)^[i] ∘ h i) τ (disk 0 (r i)))
    {i j : ℕ} (hi : i ≤ l) (hj : j ≤ i) :
    EqOn ((f c)^[i - j] ∘ h i) (h j) (disk 0 (r i) ∩ disk 0 (r j)) := by
  by_cases hjz : j = 0
  · subst j
    by_cases hiz : i = 0
    · subst i
      intro z _
      rfl
    · rw [Nat.sub_zero, hcoh.1]
      exact (he i hi (Nat.pos_of_ne_zero hiz)).mono Set.inter_subset_left
  · exact hcoh.2 i hi j hj (Nat.pos_of_ne_zero hjz)

private theorem affine_inverse_family {c : ℂ} {l : ℕ} {τ τinv : ℂ → ℂ}
    {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ} (h0 : h 0 = τ)
    (hleft : LeftInverse τinv τ) (hright : RightInverse τinv τ)
    (he : ∀ i ≤ l, 0 < i → EqOn ((f c)^[i] ∘ h i) τ (disk 0 (r i))) :
    AffineLagInverseLaws c l τ τinv r h := by
  refine ⟨h0 ▸ affineInverseBranch_zero τ τinv hleft, ?_⟩
  intro i hi
  apply affineForwardIterate_inverse _ _ _ _ _ _ hleft hright
  by_cases hzi : i = 0
  · subst i
    simpa [h0] using (Set.eqOn_refl τ (disk 0 (r 0)))
  · exact he i hi (Nat.pos_of_ne_zero hzi)


private theorem zero_in_unitDisk : (0 : ℂ) ∈ unitDisk :=
  mem_ball_self zero_lt_one

private theorem singleton_in_unitDisk : ({0} : Set ℂ) ⊆ unitDisk :=
  singleton_subset_iff.mpr zero_in_unitDisk

private theorem initial_heights {c x : ℂ} {Γ : Set ℂ} {q m l i : ℕ} {M : ℝ}
    (hil : i ≤ l) (hb : ∀ j ∈ Finset.Ico 1 l, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) :
    ∀ j ∈ Finset.Ico 1 i, lagHeight c Γ x q m j ≤ ENNReal.ofReal M :=
  fun j hj => hb j (Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans_le hil⟩)

private theorem additive_inverse_zero {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {d : ℝ}
    {h : ℂ → ℂ}
    (hh : IsLagInverse c (lagPiece c Γ x q m 0) 0 (lagPoint c x q 0)
      (additiveTerminal (lagPoint c x q 0)) d h) :
    IsLagInverse c (lagPiece c Γ x q m 0) 0 (lagPoint c x q 0)
      (additiveTerminal (lagPoint c x q 0)) d (additiveTerminal (lagPoint c x q 0)) := by
  obtain ⟨hd, _, _, hmap, he⟩ := hh
  have heq : EqOn h (additiveTerminal (lagPoint c x q 0)) (disk 0 d) := by
    simpa using he
  refine ⟨hd, by simp [additiveTerminal, Specs.YeChenExp.CWidthDef.additiveTerminal],
    ⟨⟨isOpen_ball, ?_⟩, (additiveTerminal_inverse _).1.injective.injOn⟩, ?_, ?_⟩
  · intro z _
    exact (differentiableAt_id.const_add _)
  · intro z hz
    rw [← heq hz]
    exact hmap hz
  · exact fun _ _ => rfl

theorem additiveInverseDisks_conditional (hadd : additiveLagMap_deriv_zero_type)
    (hlocal : lagMap_local_bounds_type) : additiveInverseDisks_type := by
  intro M hM
  obtain ⟨R, A, B, hR, hA, _, hRsub, hloc⟩ :=
    hlocal {0} isCompact_singleton singleton_in_unitDisk M hM
  let δ := R * A / 4
  have hδ : 0 < δ := div_pos (mul_pos hR hA) (by norm_num)
  refine ⟨δ, 1, 1, hδ, zero_lt_one, zero_lt_one, ?_⟩
  intro c x Γ q m hΓ hadm l hl hheight hheights
  dsimp only
  let y := lagPoint c x q
  let W := additiveWidth c Γ x q m
  let ρ := lagRadius c Γ x q m
  let r := fun i => δ * W i
  let τ := additiveTerminal (y 0)
  have hW : ∀ i ≤ q, 0 < W i := fun i hi =>
    (width_steps false c Γ x q m hΓ hadm (by simp)).1 i (Nat.zero_le i) hi
  have hbranches (i : ℕ) (hi : i ≤ l) :
      ∃ h, IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) h ∧
        ‖deriv h 0‖ = ρ i / W i := by
    have hiq := hi.trans hl
    obtain ⟨χ, ψ, hχ⟩ := exists_marked_chart hΓ hadm hiq
    let L := additiveLagMap c x q i χ
    have hnorm : ‖deriv L 0‖ = W i := hadd hΓ hadm hiq hχ
    have hL0 : L 0 = 0 := by
      change (f c)^[i] (χ 0) - y 0 = 0
      rw [hχ.2]
      simpa only [Nat.sub_zero] using sub_eq_zero.mpr
        (iterate_mark (c := c) (x := x) (q := q) (Nat.zero_le i) hiq)
    obtain ⟨hu, ha, _, _⟩ :=
      (hloc hΓ hadm hiq hχ (initial_heights hi hheights)).1 hheight 0 (mem_singleton _)
    have hdsize : r i ≤ R * ‖deriv L 0‖ / 4 := by
      calc
        r i = R * (A * W i) / 4 := by dsimp [r, δ]; ring
        _ ≤ R * ‖deriv L 0‖ / 4 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hR.le) (by norm_num)
    obtain ⟨h, hbranch, hh⟩ := inverse_from_displacement hΓ hadm hiq hχ hR
      (hRsub 0 (mem_singleton _)) (mul_pos hδ (hW i hiq)) hdsize hu hL0
      (τ := τ) (by intro z; change _ = y 0 + ((f c)^[i] (χ z) - y 0); ring)
    exact ⟨h, hbranch, hh.trans (by rw [hnorm])⟩
  choose g hg using hbranches
  let h : ℕ → ℂ → ℂ := fun i => if hi : i = 0 then τ else if hil : i ≤ l then g i hil else τ
  have hh0 : h 0 = τ := by simp [h]
  have hh (i : ℕ) (hi : i ≤ l) :
      IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) (h i) ∧
      ‖deriv (h i) 0‖ = ρ i / W i := by
    by_cases hiz : i = 0
    · subst i
      refine ⟨hh0 ▸ additive_inverse_zero (hg 0 hi).1, ?_⟩
      have heq : EqOn (g 0 hi) τ (disk 0 (r 0)) := by simpa using (hg 0 hi).1.2.2.2.2
      have he : g 0 hi =ᶠ[𝓝 0] τ := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (hg 0 hi).1.1] with z hz
        exact heq hz
      rw [hh0, ← he.deriv_eq]
      exact (hg 0 hi).2
    · simpa only [h, dite_eq_right hiz, dite_eq_left hi] using hg i hi
  exact ⟨h, coherent_inverse_family hΓ.1 hl hh0 (fun i hi _ => (hh i hi).1),
    affine_inverse_family hh0 (additiveTerminal_inverse _).1 (additiveTerminal_inverse _).2
      (fun i hi _ => (hh i hi).1.2.2.2.2),
    fun i hi => ⟨(hh i hi).1, by rw [(hh i hi).2, one_mul]; exact le_rfl,
      by rw [(hh i hi).2, one_mul]; exact le_rfl⟩⟩


private theorem relative_from_logarithmic {c y y₀ : ℂ} {U : Set ℂ} {i : ℕ}
    {δ W : ℝ} {g : ℂ → ℂ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hW : 0 < W)
    (hg : IsLagInverse c U i y (logarithmicTerminal y₀) (2 * δ * W) g) :
    let h := fun z => g (Complex.log (1 + z))
    IsLagInverse c U i y (relativeTerminal y₀) (δ * min 1 W) h ∧
      deriv h 0 = deriv g 0 := by
  let ℓ := fun z : ℂ => Complex.log (1 + z)
  let r := δ * min 1 W
  have hr : 0 < r := mul_pos hδ (lt_min zero_lt_one hW)
  have hr' : r ≤ 1 / 2 :=
    (mul_le_of_le_one_right hδ.le (min_le_left 1 W)).trans hδ'
  have hrW : r ≤ δ * W := mul_le_mul_of_nonneg_left (min_le_right 1 W) hδ.le
  have hnorm (z : ℂ) (hz : z ∈ disk 0 r) : ‖z‖ < r := by
    change dist z 0 < r at hz
    simpa using hz
  have hslit (z : ℂ) (hz : z ∈ disk 0 r) : 1 + z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((hnorm z hz).trans_le (hr'.trans (by norm_num)))
  have hℓ (z : ℂ) (hz : z ∈ disk 0 r) : ℓ z ∈ disk 0 (2 * δ * W) := by
    have hz' := hnorm z hz
    have hh := Complex.norm_log_one_add_half_le_self (hz'.le.trans hr')
    change dist (ℓ z) 0 < 2 * δ * W
    rw [dist_zero_right]
    change ‖Complex.log (1 + z)‖ < 2 * δ * W
    have hmul := mul_lt_mul_of_pos_left (hz'.trans_le hrW) (by norm_num : 0 < (3 / 2 : ℝ))
    nlinarith [mul_pos hδ hW]
  have hexp (z : ℂ) (hz : z ∈ disk 0 r) : Complex.exp (ℓ z) = 1 + z :=
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))
  have hℓdiff (z : ℂ) (hz : z ∈ disk 0 r) : HasDerivAt ℓ (1 / (1 + z)) z :=
    ((hasDerivAt_id z).const_add 1).clog (hslit z hz)
  have hℓ0 : ℓ 0 = 0 := by simp [ℓ]
  obtain ⟨_, hg0, hgu, hgmap, hge⟩ := hg
  change IsLagInverse c U i y (relativeTerminal y₀) r (g ∘ ℓ) ∧ _
  refine ⟨⟨hr, by simpa [hℓ0] using hg0, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro z hz
    exact (hgu.1.2 _ (hℓ z hz)).comp z (hℓdiff z hz).differentiableAt
  · intro z hz w hw he
    exact add_left_cancel ((hexp z hz).symm.trans
      ((congrArg Complex.exp (hgu.2 (hℓ z hz) (hℓ w hw) he)).trans (hexp w hw)))
  · intro z hz
    exact hgmap (hℓ z hz)
  · intro z hz
    have he := hge (hℓ z hz)
    change (f c)^[i] (g (ℓ z)) = y₀ * Complex.exp (ℓ z) at he
    change (f c)^[i] (g (ℓ z)) = y₀ * (1 + z)
    rwa [hexp z hz] at he
  · have hdg := (hgu.1.2 _ (hℓ 0 (mem_ball_self hr))).hasDerivAt
    have hd := hdg.comp 0 (hℓdiff 0 (mem_ball_self hr))
    change deriv (g ∘ ℓ) 0 = deriv g 0
    simpa [hℓ0] using hd.deriv

theorem relativeInverseDisks_conditional (hexp : relativeLagMap_exp_type)
    (hlocal : lagMap_local_bounds_type) : relativeInverseDisks_type := by
  intro M hM
  obtain ⟨R, A, B, hR, hA, hB, hRsub, hloc⟩ :=
    hlocal {0} isCompact_singleton singleton_in_unitDisk M hM
  let δ := min (1 / 2) (R * A / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hR hA) (by norm_num))
  have hδ' : δ ≤ 1 / 2 := min_le_left _ _
  have hδ'' : δ ≤ R * A / 8 := min_le_right _ _
  refine ⟨δ, 1 / B, 1 / A, hδ, one_div_pos.mpr hB, one_div_pos.mpr hA, ?_⟩
  intro c x Γ q m hΓ hadm l hl hposl hpiece hlarge hheights
  dsimp only
  let y := lagPoint c x q
  let W := relativeWidth c Γ x q m
  let ρ := lagRadius c Γ x q m
  let r := fun i => if i = 0 then δ else δ * relativeInverseWidth (W i)
  let s := fun i => δ * W i
  let τ := relativeTerminal (y 0)
  let σ := logarithmicTerminal (y 0)
  have hy0 : y 0 ≠ 0 :=
    iterate_ne_zero hΓ.1 (by omega : 0 < q - 0) x
  have hmarked : y 0 ∈ lagPiece c Γ x q m 0 :=
    mem_connectedComponentIn (hadm 0 (Nat.zero_le q))
  change lagPiece c Γ x q m 0 = centralPiece c Γ m at hpiece
  have hcenter : (0 : ℂ) ∈ lagPiece c Γ x q m 0 := by
    rw [hpiece]
    have hn : (centralPiece c Γ m).Nonempty := ⟨y 0, hpiece ▸ hmarked⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hn)
  have hW : ∀ i, 1 ≤ i → i ≤ q → 0 < W i :=
    (width_steps true c Γ x q m hΓ hadm (fun _ => ⟨hcenter, hy0⟩)).1
  have hbranches (i : ℕ) (hi : i ≤ l) (hip : 0 < i) :
      ∃ h g, IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) h ∧
        IsLagInverse c (lagPiece c Γ x q m i) i (y i) σ (s i) g ∧
        (1 / B) * (ρ i / W i) ≤ ‖deriv h 0‖ ∧
        ‖deriv h 0‖ ≤ (1 / A) * (ρ i / W i) ∧
        (1 / B) * (ρ i / W i) ≤ ‖deriv g 0‖ ∧
        ‖deriv g 0‖ ≤ (1 / A) * (ρ i / W i) := by
    have hiq := hi.trans hl
    have hWi := hW i hip hiq
    have hρ : 0 ≤ ρ i := (conformalRadius_pos (markedPiece_component hΓ hadm hiq)).le
    obtain ⟨χ, ψ, hχ⟩ := exists_marked_chart hΓ hadm hiq
    let L := relativeLagMap c x q i χ
    have hL0 : L 0 = 0 := by
      change (f c)^[i - 1] (χ 0) - y 1 = 0
      rw [hχ.2]
      exact sub_eq_zero.mpr (iterate_mark hip hiq)
    obtain ⟨hu, ha, hb, _⟩ :=
      (hloc hΓ hadm hiq hχ (initial_heights hi hheights)).2 hip hpiece hlarge 0 (mem_singleton _)
    change A * W i ≤ ‖deriv L 0‖ at ha
    change ‖deriv L 0‖ ≤ B * W i at hb
    have hsize : 2 * δ * W i ≤ R * ‖deriv L 0‖ / 4 := by
      calc
        2 * δ * W i ≤ 2 * (R * A / 8) * W i := by gcongr
        _ = R * (A * W i) / 4 := by ring
        _ ≤ R * ‖deriv L 0‖ / 4 := by gcongr
    obtain ⟨g, hg, hgd⟩ := inverse_from_displacement hΓ hadm hiq hχ hR
      (hRsub 0 (mem_singleton _)) (by positivity : 0 < 2 * δ * W i)
      hsize hu hL0 (τ := σ) (hexp hip hiq hχ)
    obtain ⟨hh, hhd⟩ := relative_from_logarithmic hδ hδ' hWi hg
    have hLg : 0 < ‖deriv L 0‖ := (mul_pos hA hWi).trans_le ha
    have hlow : (1 / B) * (ρ i / W i) ≤ ‖deriv g 0‖ := by
      rw [hgd, one_div, inv_mul_eq_div, div_div, mul_comm (W i)]
      exact div_le_div_of_nonneg_left hρ hLg hb
    have hupp : ‖deriv g 0‖ ≤ (1 / A) * (ρ i / W i) := by
      rw [hgd, one_div, inv_mul_eq_div, div_div, mul_comm (W i)]
      exact div_le_div_of_nonneg_left hρ (mul_pos hA hWi) ha
    refine ⟨_, g, ?_, ?_, by rwa [hhd], by rwa [hhd], hlow, hupp⟩
    · simpa only [r, ite_eq_right hip.ne', relativeInverseWidth,
        Specs.YeChenExp.CWidthDef.relativeInverseWidth] using hh
    · have hsub : disk 0 (s i) ⊆ disk 0 (2 * δ * W i) := ball_subset_ball (by
        dsimp [s]
        nlinarith [mul_pos hδ hWi])
      obtain ⟨_, hg0, ⟨⟨_, hgdif⟩, hginj⟩, hgmap, hgeq⟩ := hg
      exact ⟨mul_pos hδ hWi, hg0,
        ⟨⟨isOpen_ball, fun z hz => hgdif z (hsub hz)⟩, hginj.mono hsub⟩,
        hgmap.mono hsub Subset.rfl, hgeq.mono hsub⟩
  choose h' g' hb using hbranches
  let h : ℕ → ℂ → ℂ := fun i => if hi : i ≤ l ∧ 0 < i then h' i hi.1 hi.2 else τ
  let g : ℕ → ℂ → ℂ := fun i => if hi : i ≤ l ∧ 0 < i then g' i hi.1 hi.2 else σ
  have hh0 : h 0 = τ := by simp [h]
  have hg0 : g 0 = σ := by simp [g]
  have hh (i : ℕ) (hi : i ≤ l) (hip : 0 < i) :
      IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) (h i) ∧
        IsLagInverse c (lagPiece c Γ x q m i) i (y i) σ (s i) (g i) ∧
        (1 / B) * (ρ i / W i) ≤ ‖deriv (h i) 0‖ ∧
        ‖deriv (h i) 0‖ ≤ (1 / A) * (ρ i / W i) ∧
        (1 / B) * (ρ i / W i) ≤ ‖deriv (g i) 0‖ ∧
        ‖deriv (g i) 0‖ ≤ (1 / A) * (ρ i / W i) := by
    simpa only [h, g, dite_eq_left (And.intro hi hip)] using hb i hi hip
  exact ⟨h, g, coherent_inverse_family hΓ.1 hl hh0 (fun i hi hip => (hh i hi hip).1),
    coherent_inverse_family hΓ.1 hl hg0 (fun i hi hip => (hh i hi hip).2.1),
    affine_inverse_family hh0 (relativeTerminal_inverse _ hy0).1 (relativeTerminal_inverse _ hy0).2
      (fun i hi hip => (hh i hi hip).1.2.2.2.2),
    fun i hip hi => hh i hi hip⟩

end YeChenExp

theorem _root_.«YeChenExp».«additiveInverseDisks» : _root_.«Specs».«YeChenExp».«CInverse».«additiveInverseDisks_type» :=
  @_root_.«YeChenExp».«additiveInverseDisks_conditional» (@_root_.«YeChenExp».«additiveLagMap_deriv_zero») (@_root_.«YeChenExp».«lagMap_local_bounds»)
theorem _root_.«YeChenExp».«inverseLagMap_bounds» : _root_.«Specs».«YeChenExp».«CInverse».«inverseLagMap_bounds_type» :=
  @_root_.«YeChenExp».«inverseLagMap_bounds_conditional» (@_root_.«YeChenExp».«relativeLagMap_exp») (@_root_.«YeChenExp».«additiveLagMap_deriv_zero») (@_root_.«YeChenExp».«relativeLagMap_deriv_zero») (@_root_.«YeChenExp».«relativeLagMap_deriv_error») (@_root_.«YeChenExp».«lagMap_local_bounds»)
theorem _root_.«YeChenExp».«relativeInverseDisks» : _root_.«Specs».«YeChenExp».«CInverse».«relativeInverseDisks_type» :=
  @_root_.«YeChenExp».«relativeInverseDisks_conditional» (@_root_.«YeChenExp».«relativeLagMap_exp») (@_root_.«YeChenExp».«lagMap_local_bounds»)
theorem _root_.«YeChenExp».«relativeInverse_radius_le_one» : _root_.«Specs».«YeChenExp».«CInverse».«relativeInverse_radius_le_one_type» :=
  @_root_.«YeChenExp».«relativeInverse_radius_le_one_conditional»

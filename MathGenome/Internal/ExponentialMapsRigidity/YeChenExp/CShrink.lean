import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Mathlib.Topology.Order.MonotoneConvergence

open D12Complex Filter Function Metric Set

namespace YeChenExp

private theorem iterateFamily_normal_of_omits {c b : ℂ} {r : ℝ}
    (hr : 0 < r) (hc : c ≠ 0) (hb : b ≠ 0)
    (homit : ∀ n : ℕ, ∀ z ∈ disk 0 r, (f c)^[n + 1] z ≠ b) :
    SphericalCompleteness.SphericallyNormal (disk 0 r) (iterateFamily c) := by
  let U := disk 0 r
  let positiveIterates : Set (ℂ → ℂ) := range fun n : ℕ => (f c)^[n + 1]
  let allIterates : Set (ℂ → ℂ) := range fun n : ℕ => (f c)^[n]
  have hU : IsDomain U := ⟨⟨0, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩
  have hHol : ∀ n : ℕ, HolomorphicOn U ((f c)^[n]) :=
    fun n => ⟨hU.2.1, fun z _ => (hasDerivAt_iterate c n z).differentiableAt⟩
  have hposHol : ∀ g ∈ positiveIterates, HolomorphicOn U g := by
    rintro _ ⟨n, rfl⟩
    exact hHol (n + 1)
  have hallHol : ∀ g ∈ allIterates, HolomorphicOn U g := by
    rintro _ ⟨n, rfl⟩
    exact hHol n
  have hnormal : NormalOn U positiveIterates := by
    apply normal_of_omits_two U positiveIterates 0 b hU hb.symm hposHol
    rintro _ ⟨n, rfl⟩ z hz
    exact ⟨iterate_ne_zero hc (Nat.succ_pos n) z, homit n z hz⟩
  have hallNormal : NormalOn U allIterates := by
    apply (normal_iff_sphericalDeriv_bounded U allIterates hU hallHol).mpr
    intro K hK hKU
    obtain ⟨M, hM⟩ :=
      (normal_iff_sphericalDeriv_bounded U positiveIterates hU hposHol).mp hnormal K hK hKU
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨n, rfl⟩ z hz
    cases n with
    | zero =>
        apply le_trans _ (le_max_right M 1)
        change Specs.YeChenExp.Base.sphericalLineElement (id z) (deriv id z) ≤ 1
        rw [deriv_id]
        change ‖(1 : ℂ)‖ / (1 + ‖z‖ ^ 2) ≤ 1
        rw [norm_one]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    | succ n =>
        exact (hM _ ⟨n, rfl⟩ z hz).trans (le_max_left M 1)
  have hfamily : (fun g : ℂ → ℂ => sphereFinite ∘ g) '' allIterates = iterateFamily c := by
    ext F
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
  change SphericalCompleteness.SphericallyNormal U
    ((fun g : ℂ → ℂ => sphereFinite ∘ g) '' allIterates) at hallNormal
  rwa [hfamily] at hallNormal

theorem centralRadius_tendsto_zero : Specs.YeChenExp.CShrink.centralRadius_tendsto_zero_type := by
  intro c Γ hΓ hJ havoid
  change Antitone (centralRadius c Γ) ∧ Tendsto (centralRadius c Γ) atTop (nhds 0)
  let V := centralPiece c Γ
  let R := centralRadius c Γ
  have hdefined (n : ℕ) : PuzzlePieceDefined c Γ n 0 := havoid n
  have hmem (n : ℕ) : (0 : ℂ) ∈ V n := mem_connectedComponentIn (hdefined n)
  have hdomain (n : ℕ) := puzzlePiece_domain hΓ (hdefined n)
  have hriemann (n : ℕ) : IsRiemannComponent (V n) 0 :=
    isRiemannComponent_of_domain (hdomain n).1.2.1 (hdomain n).2.1 (hdomain n).2.2 (hmem n)
  have hcomponent (n : ℕ) : connectedComponentIn (V n) 0 = V n :=
    (hdomain n).1.2.2.connectedComponentIn (hmem n)
  have hanti : Antitone R := by
    intro m n hmn
    have hsub : V n ⊆ V m := puzzlePiece_nested hΓ hmn ⟨0, hmem n, hmem m⟩
    have hmaps : MapsTo (id : ℂ → ℂ) (connectedComponentIn (V n) 0)
        (connectedComponentIn (V m) 0) := by
      rw [hcomponent n, hcomponent m]
      exact hsub
    have hhol : HolomorphicOn (connectedComponentIn (V n) 0) (id : ℂ → ℂ) := by
      rw [hcomponent n]
      exact ⟨(hdomain n).1.2.1, fun _ _ => differentiableAt_id⟩
    have hle := conformalRadius_comp_le (hriemann n) (hriemann m) hhol hmaps
    simp only [id_eq, deriv_id, norm_one, one_mul] at hle
    exact hle
  have hbdd : BddBelow (range R) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (conformalRadius_pos (hriemann n)).le⟩
  refine ⟨hanti, ?_⟩
  let L := ⨅ n, R n
  have hLle (n : ℕ) : L ≤ R n := ciInf_le hbdd n
  have hLnonneg : 0 ≤ L :=
    le_ciInf fun n => (conformalRadius_pos (hriemann n)).le
  have hLzero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hne)
    have hball (n : ℕ) : disk 0 (L / 4) ⊆ V n := by
      let ψ := (normalizedRiemannPair (V n) 0).1
      obtain ⟨_, hp, hψ0, _⟩ := normalized_riemann_pair (hriemann n)
      change ψ 0 = 0 at hψ0
      have hUniv : UnivalentOn unitDisk ψ := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
      have hR : R n = ‖deriv ψ 0‖ :=
        conformalRadius_eq_norm_deriv (hriemann n) hp hψ0
      have hquarter := quarter ψ 0 1 zero_lt_one hUniv
      rw [hψ0, one_mul, ← hR] at hquarter
      have hmaps : MapsTo ψ unitDisk (V n) := by
        have h := hp.2.2.1
        rwa [hcomponent n] at h
      exact (ball_subset_ball (div_le_div_of_nonneg_right (hLle n) (by norm_num))).trans
        (hquarter.trans hmaps.image_subset)
    obtain ⟨b, hb⟩ := hΓ.2.1
    have homit (n : ℕ) (z : ℂ) (hz : z ∈ disk 0 (L / 4)) : (f c)^[n + 1] z ≠ b := by
      have hsub : V (n + 1) ⊆ (puzzleBoundaryAt c Γ (n + 1))ᶜ :=
        connectedComponentIn_subset _ _
      have hoff : (f c)^[n + 1] z ∉ Γ := hsub (hball (n + 1) hz)
      exact fun he => hoff (he.symm ▸ hb)
    have hr : 0 < L / 4 := by positivity
    have hf : (0 : ℂ) ∈ Fatou c := ⟨0, L / 4, mem_ball_self hr,
      iterateFamily_normal_of_omits hr hΓ.1 (fun he => hΓ.2.2.2.2.1 (he ▸ hb)) homit⟩
    exact hJ hf
  simpa only [show (⨅ n, R n) = 0 from hLzero] using tendsto_atTop_ciInf hanti hbdd

end YeChenExp

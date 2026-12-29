import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open scoped ENNReal Topology
namespace FourVolumes.AN05.Hull

abbrev holomorphicHull := @FourVolumes.AN05.holomorphicHull
abbrev IsHolomorphicallyConvex := @FourVolumes.AN05.IsHolomorphicallyConvex
abbrev IsDomainOfHolomorphy := @FourVolumes.AN05.IsDomainOfHolomorphy
abbrev supComplementDistance := @FourVolumes.AN05.supComplementDistance

variable {n : ℕ} {D K : Set (Cn n)}

theorem distanceUniv (z : Cn n) : supComplementDistance Set.univ z = ∞ := by
  simp [supComplementDistance, FourVolumes.AN05.supComplementDistance]

theorem continuousOn_of_holomorphicOn {f : Cn n → ℂ} (hf : HolomorphicOn f D) :
    ContinuousOn f D := by
  intro a ha
  obtain ⟨r, _, c, hc, he⟩ := hf a ha
  let s : Polyradius n := ⟨fun j => r.val j / 2, fun j => half_pos (r.property j)⟩
  have hs : ∀ j, s.val j < r.val j := fun j => half_lt_self (r.property j)
  have hmem : polydisc a s ∈ 𝓝 a := by
    unfold polydisc
    rw [Set.ofPred_forall]
    apply Filter.iInter_mem.mpr
    intro j
    exact (isOpen_lt ((continuous_apply j).sub continuous_const).norm
      continuous_const).mem_nhds (by simp [s.property j])
  let F := fun (α : MultiIndex n) (z : Cn n) => c α * multiPow (z - a) α
  have ht : ContinuousOn (fun z => ∑' α, F α z) (polydisc a s) := by
    apply continuousOn_tsum _ (hc s hs)
    · intro α z hz
      unfold F multiPow radiusPow
      rw [norm_mul, norm_prod]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀
      · intro j _
        exact norm_nonneg _
      · intro j _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz j).le _
    · intro α
      apply Continuous.continuousOn
      unfold F multiPow
      exact continuous_const.mul (continuous_finsetProd _ fun j _ =>
        ((continuous_apply j).sub continuous_const).pow _)
  have hcont : ContinuousOn f (polydisc a s) :=
    ht.congr fun z hz => (he z (fun j => (hz j).trans (hs j))).tsum_eq.symm
  exact (hcont.continuousAt hmem).continuousWithinAt

theorem holomorphicOn_coordinate (hD : IsOpen D) (j : Fin n) :
    HolomorphicOn (fun z => z j) D := by
  classical
  intro a ha
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hD a ha
  let r : Polyradius n := ⟨fun _ => ε / 2, fun _ => half_pos hε⟩
  let e : MultiIndex n := Pi.single j 1
  let c := fun α : MultiIndex n => (if α = 0 then a j else 0) + (if α = e then (1 : ℂ) else 0)
  refine ⟨r, ?_, c, ?_, ?_⟩
  · intro z hz
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => (hz i).le).trans_lt
      (half_lt_self hε)
  · intro s _
    apply summable_of_ne_finset_zero (s := {0, e})
    intro α hα
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    simp [c, hα.1, hα.2]
  · intro z _
    have hpow : multiPow (z - a) e = z j - a j := by
      unfold multiPow
      rw [Finset.prod_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [e, Pi.single_eq_of_ne hij]
      · simp
    have h := (hasSum_ite_eq (0 : MultiIndex n) (a j)).add (hasSum_ite_eq e (z j - a j))
    rw [add_sub_cancel] at h
    apply h.congr_fun
    intro α
    simp only [c, add_mul, ite_mul, zero_mul, one_mul]
    congr 1
    · split
      · subst α
        simp [multiPow]
      · rfl
    · split
      · subst α
        exact hpow
      · rfl

theorem hullRelativelyClosed (_hD : IsDomain D) (_hsub : K ⊆ D) (_hne : K.Nonempty)
    (_hc : IsCompact K) :
    IsClosed ((Subtype.val : D → Cn n) ⁻¹' holomorphicHull D K) := by
  have heq : (Subtype.val : D → Cn n) ⁻¹' holomorphicHull D K =
      ⋂ (h : Cn n → ℂ) (_ : HolomorphicOn h D),
        {z : D | ‖h z.val‖ ≤ sSup ((fun w => ‖h w‖) '' K)} := by
    ext z
    simp [holomorphicHull, FourVolumes.AN05.holomorphicHull]
  rw [heq]
  exact isClosed_iInter fun h => isClosed_iInter fun hh =>
    isClosed_le (continuousOn_of_holomorphicOn hh).domRestrict.norm continuous_const

theorem hullCoordinateBound (hD : IsDomain D) (_hsub : K ⊆ D) (_hne : K.Nonempty)
    (_hc : IsCompact K) (z : Cn n) (hz : z ∈ holomorphicHull D K) (j : Fin n) :
    ‖z j‖ ≤ sSup ((fun w : Cn n => ‖w j‖) '' K) :=
  hz.2 _ (holomorphicOn_coordinate hD.1 j)

theorem hullBounded (hD : IsDomain D) (hsub : K ⊆ D) (hne : K.Nonempty)
    (hc : IsCompact K) : Bornology.IsBounded (holomorphicHull D K) := by
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  obtain ⟨x, hx⟩ := id hne
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun z hz =>
    (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (hC x hx))).mpr fun j => ?_⟩
  apply (hullCoordinateBound hD hsub ⟨x, hx⟩ hc z hz j).trans
  apply csSup_le (hne.image _)
  rintro _ ⟨w, hw, rfl⟩
  exact (norm_le_pi_norm w j).trans (hC w hw)

theorem subset_hull (hsub : K ⊆ D) (hc : IsCompact K) : K ⊆ holomorphicHull D K := by
  intro z hz
  refine ⟨hsub hz, fun h hh => le_csSup ?_ (Set.mem_image_of_mem _ hz)⟩
  exact (hc.image_of_continuousOn ((continuousOn_of_holomorphicOn hh).mono hsub).norm).bddAbove

theorem hullIdempotent (_hD : IsDomain D) (hsub : K ⊆ D) (hne : K.Nonempty)
    (hc : IsCompact K) (hhc : IsCompact (holomorphicHull D K)) :
    holomorphicHull D (holomorphicHull D K) = holomorphicHull D K := by
  refine Set.Subset.antisymm ?_ (subset_hull (fun _ hz => hz.1) hhc)
  intro z hz
  refine ⟨hz.1, fun h hh => (hz.2 h hh).trans ?_⟩
  apply csSup_le ((hne.mono (subset_hull hsub hc)).image _)
  rintro _ ⟨w, hw, rfl⟩
  exact hw.2 h hh

theorem exists_norm_maximizer (hsub : K ⊆ D) (hne : K.Nonempty) (hc : IsCompact K)
    {h : Cn n → ℂ} (hh : HolomorphicOn h D) :
    ∃ x ∈ K, sSup ((fun w => ‖h w‖) '' K) = ‖h x‖ := by
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hne
    ((continuousOn_of_holomorphicOn hh).mono hsub).norm
  refine ⟨x, hx, IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx, ?_⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hm hw

end FourVolumes.AN05.Hull

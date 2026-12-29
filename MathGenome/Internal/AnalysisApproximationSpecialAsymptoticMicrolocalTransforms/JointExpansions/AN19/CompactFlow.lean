import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactFlow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.LinearGrowth

noncomputable section
open Set Filter D13Unified D13Unified.Ch06.StateDerivative D13Unified.Ch11.Flow
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch01.SolutionConcepts
open scoped ContDiff Topology
namespace JointExpansions.AN19
variable {d : ℕ} {p : Phase d → ℝ}

theorem hamiltonField_smooth (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (hamiltonField p) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
  unfold hamiltonField
  apply ContDiff.prodMk
  · apply ContDiff.sum
    intro i _
    exact (h.clm_apply contDiff_const).smul contDiff_const
  · apply ContDiff.sum
    intro i _
    exact (h.clm_apply contDiff_const).neg.smul contDiff_const

theorem hamiltonField_zero {z : Phase d} (hz : z ∉ tsupport p) :
    hamiltonField p z = 0 := by
  simp [hamiltonField, fderiv_of_notMem_tsupport ℝ hz]

private theorem globalFlow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (v : V → V) (hv : ContDiff ℝ ∞ v)
    (hb : ∃ C, ∀ x, ‖v x‖ ≤ C) :
    ∃ Φ : ℝ → V → V, ContDiff ℝ ∞ (Function.uncurry Φ) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ z t, HasDerivAt (fun s => Φ s z) (v (Φ t z)) t) ∧
      (∀ t s z, Φ (t + s) z = Φ t (Φ s z)) ∧
      (∀ t z, v z = 0 → Φ t z = z) := by
  let F : AutonomousODE V := ⟨univ, isOpen_univ, fun x => v x.val,
    hv.continuous.comp continuous_subtype_val⟩
  have he : F.eval = v := by
    funext x
    change autonomousEvalValue F x = _
    simp [autonomousEvalValue, F]
  have hF : ContDiffOn ℝ ∞ F.eval F.domain := he.symm ▸ hv.contDiffOn
  have h1 := hF.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  have hL := F.locallyLipschitzInState_of_contDiffOn h1
  have hall (x : V) : (flowInterval F x).carrier = univ := by
    obtain ⟨hx, _, _, hm, _⟩ := ODE.canonical_solution F.toODE hL 0 x (mem_univ _)
    obtain ⟨C,hC⟩ := hb
    refine Ch04.LinearGrowth.global_existence F.toODE hL rfl ?_ _ hm
    intro B _
    refine ⟨C, 0, (norm_nonneg _).trans (hC 0), le_rfl, ?_⟩
    intro r _ y
    rw [AutonomousODE.toODE_eval, he, zero_mul, add_zero]
    exact hC y
  have hd : flowDomain F = univ := by
    ext q
    exact iff_of_true ⟨mem_univ _, by rw [hall]; trivial⟩ (mem_univ _)
  refine ⟨flow F, contDiff_infty.mpr ?_, fun z => (flow_zero F h1 z (mem_univ _)).2,
    ?_, ?_, ?_⟩
  · intro n
    have h := (flow_regularity (n+1) (Nat.succ_pos _) F (hF.of_le (by simp))).2.1
    rw [hd, contDiffOn_univ] at h
    exact h.of_le (by exact_mod_cast Nat.le_succ n)
  · intro z t
    have h := (flow_ivp F h1 (ξ := z) (mem_univ _)).1.2.2 t (by rw [hall]; trivial)
    rw [← he, ← F.toODE_eval t]
    exact h
  · intro t s z
    exact ((flow_translation F h1 z (mem_univ _) s (by rw [hall]; trivial)).2 t
      (by rw [hall]; trivial)).symm
  · intro t z hz
    let I : OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
    have hc : classicalIVPOnValue F.toODE I (fun _ => z) 0 z := by
      refine ⟨⟨contDiffOn_const, fun _ _ => mem_univ _, ?_⟩, mem_univ _, rfl⟩
      intro s _
      change HasDerivAt (fun _ : ℝ => z) (F.toODE.eval s z) s
      rw [AutonomousODE.toODE_eval, he, hz]
      exact hasDerivAt_const _ _
    obtain ⟨_, _, _, _, _, cover, _⟩ := ODE.canonical_solution F.toODE hL 0 z (mem_univ _)
    exact (cover I _ hc).2 (show t ∈ I.carrier from mem_univ _)

private theorem flowBounds (hc : HasCompactSupport p)
    (Φ : ℝ → Phase d → Phase d) (hs : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hf : ∀ t z, z ∉ tsupport p → Φ t z = z)
    (T : ℝ) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ T → ∀ z,
      ‖iteratedFDeriv ℝ k (Function.uncurry Φ) (t, z)‖ ≤ C := by
  have hK : IsCompact (Icc (-T) T ×ˢ tsupport p) := isCompact_Icc.prod hc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max C ‖ContinuousLinearMap.snd ℝ ℝ (Phase d)‖, ?_⟩
  intro t ht z
  by_cases hz : z ∈ tsupport p
  · exact le_max_of_le_left (hC (t,z) ⟨abs_le.mp ht, hz⟩)
  apply le_max_of_le_right
  have he : Function.uncurry Φ =ᶠ[𝓝 (t,z)] Prod.snd := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport p).isOpen_compl.mem_nhds hz)] with q hq
    exact hf q.1 q.2 hq
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  obtain _ | n := k
  · exact (lt_irrefl _ hk).elim
  cases n with
  | zero => simp [norm_iteratedFDeriv_one, fderiv_snd]
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (Prod.snd : ℝ × Phase d → Phase d) =
        fun _ => ContinuousLinearMap.snd ℝ ℝ (Phase d) from funext fun _ => fderiv_snd,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
    simp

private theorem fieldBound (hs : ContDiff ℝ ∞ (hamiltonField p))
    (hK : IsCompact (tsupport p)) : ∃ B, ∀ x, ‖hamiltonField p x‖ ≤ B := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport p
  · exact le_max_of_le_left (hC x hx)
  rw [hamiltonField_zero hx, norm_zero]
  exact le_max_right _ _

private theorem radius (hK : IsCompact (tsupport p)) :
    ∃ R : ℝ, ∀ z ∈ tsupport p, ‖z.2‖ ≤ R :=
  hK.exists_bound_of_continuousOn (f := fun z : Phase d => z.2) continuous_snd.continuousOn

private theorem fixedFinite (f : Phase d → Phase d) (x ξ : E d) (h : f (x,ξ) = (x,ξ)) :
    extendPhaseMap f (x, finiteFiber ξ) = (x, finiteFiber ξ) := by
  simp only [extendPhaseMap, finiteFiber, Sum.elim_inl, h]

private theorem largeFiber (hK : IsCompact (tsupport p))
    (Φ : ℝ → Phase d → Phase d) (hf : ∀ t z, z ∉ tsupport p → Φ t z = z) :
    ∃ R : ℝ, ∀ t x ξ, R < ‖ξ‖ →
      extendPhaseMap (Φ t) (x, finiteFiber ξ) = (x, finiteFiber ξ) := by
  obtain ⟨R,hR⟩ := radius hK
  refine ⟨R, fun t x ξ hξ => ?_⟩
  have hz : (x,ξ) ∉ tsupport p := fun h => hξ.not_ge (hR (x,ξ) h)
  exact fixedFinite (Φ t) x ξ (hf t (x,ξ) hz)

theorem compactFlow : Expected.compactFlow := by
  intro d p hp hc
  have hs := hamiltonField_smooth hp
  have hK : IsCompact (tsupport p) := hc
  have hb := fieldBound hs hK
  obtain ⟨Φ,hΦ,h0,hode,hadd,hfix⟩ := globalFlow _ hs hb
  have hf : ∀ t z, z ∉ tsupport p → Φ t z = z :=
    fun t z hz => hfix t z (hamiltonField_zero hz)
  refine ⟨Φ,hΦ,h0,hode,hadd,hf,largeFiber hK Φ hf,fun _ _ _ => rfl,flowBounds hc Φ hΦ hf⟩

end JointExpansions.AN19

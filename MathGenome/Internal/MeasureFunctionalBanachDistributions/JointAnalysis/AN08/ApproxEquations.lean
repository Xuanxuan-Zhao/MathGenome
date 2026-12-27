import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ApproxEquations
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_03
import Mathlib.Analysis.LocallyConvex.Separation

namespace JointAnalysis.AN08.ApproxEquations
open ExpandedFA.P1
universe u v
open NormedSpace
variable {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem scaled {M : ℝ} (hM : 0 ≤ M)
    (ξ : (X →L[𝕜] 𝕜) →L[𝕜] 𝕜) (hξ : ‖ξ‖ ≤ M) :
    StrongDual.toWeakDual ξ ∈ closure ((fun x : X =>
      StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' {x | ‖x‖ ≤ M}) := by
  rcases hM.eq_or_lt with rfl | hp
  · have hz : ξ = 0 := by
      ext f
      exact norm_le_zero_iff.mp ((ξ.le_opNorm f).trans
        (by simpa using mul_le_mul_of_nonneg_right hξ (norm_nonneg f)))
    subst ξ
    exact subset_closure ⟨0, by simp, by simp⟩
  have hn : ‖(M : 𝕜)‖ = M := (RCLike.norm_ofReal M).trans (abs_of_pos hp)
  have hm : (M : 𝕜) ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hp : 0 < ‖(M : 𝕜)‖)
  let η := (M : 𝕜)⁻¹ • ξ
  have he : ‖η‖ ≤ 1 := by
    unfold η
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_inv, hn, inv_mul_le_iff₀ hp, mul_one]
    exact hξ
  have hd : StrongDual.toWeakDual η ∈ closure (StrongDual.toWeakDual ''
      (C04CanonicalMap.Spec.CanonicalEvaluationValue 𝕜 X '' {x : X | ‖x‖ ≤ 1})) := by
    apply closure_induced.mp
    change η ∈ @closure _ (C12WeakStar.Spec.WeakStarTopologyValue 𝕜 (X →L[𝕜] 𝕜))
      (C04CanonicalMap.Spec.CanonicalEvaluationValue 𝕜 X '' {x : X | ‖x‖ ≤ 1})
    rw [AN07.C06_03.goldstine 𝕜 X]
    exact he
  have hc := (continuous_const_smul (M : 𝕜) (T := WeakDual 𝕜 (X →L[𝕜] 𝕜)))
    |>.continuousOn.image_closure (s := StrongDual.toWeakDual ''
      (C04CanonicalMap.Spec.CanonicalEvaluationValue 𝕜 X '' {x : X | ‖x‖ ≤ 1}))
  have eq : (M : 𝕜) • StrongDual.toWeakDual η = StrongDual.toWeakDual ξ := by
    rw [← map_smul, smul_inv_smul₀ hm]
  rw [← eq]
  refine closure_mono ?_ (hc ⟨_, hd, rfl⟩)
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  refine ⟨(M : 𝕜) • x, ?_, ?_⟩
  · change ‖_‖ ≤ M
    rw [norm_smul, hn]
    exact mul_le_of_le_one_right hM hx
  · dsimp only
    rw [map_smul, map_smul]
    rfl

private theorem split_test {m s : ℕ}
    (g : ((Fin m → X) × (Fin s → 𝕜)) →L[𝕜] 𝕜) :
    ∃ (p : Fin m → X →L[𝕜] 𝕜) (q : Fin s → 𝕜 →L[𝕜] 𝕜),
      ∀ y b, g (y,b) = (∑ i, p i (y i)) + ∑ l, q l (b l) := by
  let a := ContinuousLinearMap.inl 𝕜 (Fin m → X) (Fin s → 𝕜)
  let c := ContinuousLinearMap.inr 𝕜 (Fin m → X) (Fin s → 𝕜)
  refine ⟨fun i => (g.comp a).comp (ContinuousLinearMap.single 𝕜 (fun _ => X) i),
    fun l => (g.comp c).comp (ContinuousLinearMap.single 𝕜 (fun _ => 𝕜) l), ?_⟩
  intro y b
  change g (y,b) = (∑ i, (g.comp a) (Pi.single i (y i))) +
    ∑ l, (g.comp c) (Pi.single l (b l))
  rw [← map_sum, ← map_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  congr 1
  change (y,b) = ((∑ i, Pi.single i (y i)), 0) + (0, ∑ l, Pi.single l (b l))
  ext i <;> simp [Finset.sum_apply, Pi.single_apply]

theorem mem_closure : Spec.mem_closure.{u,v} := by
  intro 𝕜 X _ _ _ N m s A f y b M hM ξ hξ hy hb L hL
  let := NormedSpace.restrictScalars ℝ 𝕜 X
  let := IsScalarTower.restrictScalars ℝ 𝕜 X
  have hc : Convex ℝ (L '' Metric.closedBall 0 M) :=
    (convex_closedBall _ _).linear_image (L.restrictScalars ℝ).toLinearMap
  by_contra h
  obtain ⟨g, r, hr, hg⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := 𝕜) hc.closure isClosed_closure h
  obtain ⟨p,q,hg'⟩ := split_test g
  -- Extend the separating test along L to a weak-star continuous test on tuples.
  let T := fun z : Fin N → WeakDual 𝕜 (X →L[𝕜] 𝕜) =>
    (∑ i, ∑ j, A i j • z j (p i)) + ∑ l, q l (∑ j, z j (f l j))
  have ht : Continuous T := by
    have ev (j : Fin N) (d : X →L[𝕜] 𝕜) :
        Continuous (fun z : Fin N → WeakDual 𝕜 (X →L[𝕜] 𝕜) => z j d) :=
      (WeakDual.eval_continuous (𝕜 := 𝕜) d).comp (continuous_apply j)
    unfold T
    refine Continuous.add (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (ev j (p i)).const_smul (A i j)) ?_
    exact continuous_finsetSum _ fun l _ => (q l).continuous.comp
      (continuous_finsetSum _ fun j _ =>
        ev j (f l j))
  let J := fun x : X => StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)
  let D := Set.univ.pi (fun _ : Fin N => J '' {x : X | ‖x‖ ≤ M})
  let w := fun j => StrongDual.toWeakDual (ξ j)
  -- Product closure gives simultaneous approximation even for an empty tuple.
  have hw : w ∈ closure D := by
    unfold D
    rw [closure_pi_set]
    exact fun j _ => scaled hM (ξ j) (hξ j)
  have hsub : D ⊆ {z | RCLike.re (T z) ≤ r} := by
    intro z hz
    choose x hx he using (fun j => hz j (Set.mem_univ j))
    have hx' : x ∈ Metric.closedBall (0 : Fin N → X) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hM).mpr hx
    have heq : T z = g (L x) := by
      rw [hL, hg', ← funext he]
      change (∑ i, ∑ j, A i j • p i (x j)) + (∑ l, q l (∑ j, f l j (x j))) = _
      simp only [map_sum, map_smul]
    exact le_of_eq_of_le (congrArg RCLike.re heq)
      (hr _ (subset_closure ⟨x, hx', rfl⟩)).le
  have hw' : RCLike.re (T w) ≤ r :=
    closure_minimal hsub (isClosed_le (RCLike.continuous_re.comp ht) continuous_const) hw
  have hp (i : Fin m) : ∑ j, A i j • ξ j (p i) = p i (y i) := by
    have e := DFunLike.congr_fun (hy i) (p i)
    simpa only [sum_apply, smul_apply,
      dual_def] using e
  apply hg.not_ge
  rw [hg']
  change RCLike.re ((∑ i, ∑ j, A i j • ξ j (p i)) +
    ∑ l, q l (∑ j, ξ j (f l j))) ≤ r at hw'
  simpa only [hp, hb] using hw'

end JointAnalysis.AN08.ApproxEquations

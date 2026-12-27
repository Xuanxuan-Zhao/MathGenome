import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.FiniteDomination
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NormingLists
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.HullCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_02
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace JointAnalysis.AN08.FiniteDomination
open Summing
universe u v

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {K : Set (WeakDual 𝕜 X)} {p : ℝ} {m : ℕ}

private theorem scaled (hp : 0 < p) (x : Fin m → X)
    (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) (T : X →L[𝕜] Y) :
    listNorm p (T ∘ fun i => ((s i ^ p⁻¹ : ℝ) : 𝕜) • x i) ^ p =
      ∑ i, s i * ‖T (x i)‖ ^ p := by
  unfold listNorm
  rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (norm_nonneg _) _) hp.ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (hs i) _),
    Real.mul_rpow (Real.rpow_nonneg (hs i) _) (norm_nonneg _),
    Real.rpow_inv_rpow (hs i) hp.ne']

private theorem weighted (hK : NormingSet.IsNorming K) (hp : 1 ≤ p)
    {T : X →L[𝕜] Y} (hT : AbsolutelySumming p T) (hC : 0 < piNorm p T)
    (x : Fin m → X) (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∃ φ : K, ∑ i, s i * (‖T (x i)‖ / piNorm p T) ^ p ≤
      ∑ i, s i * ‖φ.val (x i)‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let y := fun i => ((s i ^ p⁻¹ : ℝ) : 𝕜) • x i
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2.1
  let : Nonempty K := hK.1.to_subtype
  have hc : Continuous (fun φ : K => listNorm p (φ.val ∘ y)) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (div_nonneg zero_le_one hp0.le))
    exact continuous_finsetSum _ fun i _ =>
      ((WeakDual.eval_continuous (y i)).comp continuous_subtype_val).norm.rpow_const
        (fun _ => Or.inr hp0.le)
  obtain ⟨φ, _, hφ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h := (isLeast_piNorm p T hT).1.2 m y
  rw [NormingLists.weakNorm_eq_iSup hK hp] at h
  have hle : listNorm p (T ∘ y) / piNorm p T ≤ listNorm p (φ.val ∘ y) := by
    rw [div_le_iff₀ hC, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (ciSup_le fun ψ => hφ (Set.mem_univ ψ)) hC.le)
  have hn : 0 ≤ listNorm p (T ∘ y) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hh := Real.rpow_le_rpow (div_nonneg hn hC.le) hle hp0.le
  rw [Real.div_rpow hn hC.le, scaled hp0 x s hs T,
    Finset.sum_div] at hh
  refine ⟨φ, ?_⟩
  simp_rw [Real.div_rpow (norm_nonneg _) hC.le, ← mul_div_assoc]
  exact hh.trans_eq (scaled hp0 x s hs φ.val.toStrongDual)

private theorem orthant {A : Type u} (g : A → Fin m → ℝ) (b : Fin m → ℝ)
    (hc : IsCompact (Set.range g))
    (hw : ∀ s : Fin m → ℝ, (∀ i, 0 ≤ s i) →
      ∃ a, ∑ i, s i * b i ≤ ∑ i, s i * g a i) :
    ∃ z ∈ convexHull ℝ (Set.range g), b ≤ z := by
  by_contra h
  have hd : Disjoint (convexHull ℝ (Set.range g)) (Set.Ici b) :=
    Set.disjoint_left.mpr fun z hz hb => h ⟨z, hz, hb⟩
  obtain ⟨f, r, t, hf, hrt, ht⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (isCompact_convexHull hc) (convex_Ici b) isClosed_Ici hd
  have hb : t < f b := ht b Set.self_mem_Ici
  let e : Fin m → Fin m → ℝ := fun i => Pi.single i 1
  have hn (i) : 0 ≤ f (e i) := by
    by_contra! hi
    let c := (t - f b) / f (e i)
    have hc' : 0 ≤ c := div_nonneg_of_nonpos (sub_nonpos.mpr hb.le) hi.le
    have he : 0 ≤ e i := Pi.single_nonneg.mpr zero_le_one
    have bad := ht (b + c • e i) (Set.mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg hc' he)))
    rw [map_add, map_smul, smul_eq_mul, show c * f (e i) = t - f b from
      div_mul_cancel₀ _ hi.ne, add_comm, sub_add_cancel] at bad
    exact lt_irrefl _ bad
  have rep (z : Fin m → ℝ) : ∑ i, f (e i) * z i = f z := by
    have hsum : ∑ i, z i • e i = z := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    calc
      _ = f (∑ i, z i • e i) := by simp [map_sum, mul_comm]
      _ = f z := congrArg f hsum
  obtain ⟨a, ha⟩ := hw (fun i => f (e i)) hn
  rw [rep, rep] at ha
  exact (hf _ (subset_convexHull ℝ _ (Set.mem_range_self a))).not_ge
    ((hrt.trans hb).le.trans ha)

/-- A common finitely supported probability for the finite Pietsch inequalities. -/
theorem finiteDomination (hK : NormingSet.IsNorming K) {p : ℝ} (hp : 1 ≤ p)
    {T : X →L[𝕜] Y} (hT : AbsolutelySumming p T) (hC : 0 < piNorm p T)
    {m : ℕ} (x : Fin m → X) :
    ∃ (n : ℕ) (φ : Fin n → K) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, (‖T (x i)‖ / piNorm p T) ^ p ≤
        ∑ j, w j * ‖(φ j).val (x i)‖ ^ p := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2.1
  let g := fun (φ : K) (i : Fin m) => ‖φ.val (x i)‖ ^ p
  have hg : Continuous g := continuous_pi fun i =>
    ((WeakDual.eval_continuous (x i)).comp continuous_subtype_val).norm.rpow_const
      (fun _ => Or.inr (zero_le_one.trans hp))
  obtain ⟨z, hz, hb⟩ := orthant g (fun i => (‖T (x i)‖ / piNorm p T) ^ p)
    (isCompact_range hg) (weighted hK hp hT hC x)
  obtain ⟨ι, inst, v, w, hv, _, hw, hsum, he⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  have liftv (j : ι) : ∃ φ, g φ = v j := hv (Set.mem_range_self j)
  choose φ hφ using liftv
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, φ ∘ e, w ∘ e, fun j => (hw _).le, (e.sum_comp w).trans hsum, ?_⟩
  intro i
  refine (hb i).trans_eq ?_
  rw [← he, Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← hφ]
  exact (e.sum_comp (fun j => w j * g (φ j) i)).symm

end JointAnalysis.AN08.FiniteDomination

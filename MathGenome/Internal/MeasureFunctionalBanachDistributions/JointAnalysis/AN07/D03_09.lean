import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_03

open scoped TensorProduct InnerProductSpace
open Filter
namespace JointAnalysis.AN07.D03_09
open TensorTopologySpec D03_01Spec D03_09Spec TensorEstimates
noncomputable section
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem coordBound {n : ℕ} {v : Fin n → H} (hv : Orthonormal 𝕜 v) (x : H) :
    Real.sqrt (∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ ‖x‖ :=
  (Real.sqrt_le_sqrt (hv.sum_inner_products_le x)).trans_eq (Real.sqrt_sq (norm_nonneg x))

private theorem pairing {n : ℕ} (f g : Fin n → 𝕜) :
    ‖∑ i, f i * g i‖ ≤ Real.sqrt (∑ i, ‖f i‖ ^ 2) * Real.sqrt (∑ i, ‖g i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem dualBound [CompleteSpace H] {n : ℕ} {v : Fin n → H}
    (hv : Orthonormal 𝕜 v) (f : H →L[𝕜] 𝕜) (hf : f ∈ dualDisk (normSeminorm 𝕜 H)) :
    Real.sqrt (∑ i, ‖f (v i)‖ ^ 2) ≤ 1 := by
  obtain ⟨x,hx,hn,_⟩ := C01_07.functional_representation 𝕜 H f
  have h : ‖f‖ ≤ 1 := f.opNorm_le_bound one_pos.le fun y => by
    rw [one_mul]
    exact hf y
  simp only [hx, norm_inner_symm (𝕜 := 𝕜) x]
  exact (coordBound hv x).trans (hn.symm.le.trans h)

open D03_01

private theorem epsilon [CompleteSpace H] {n : ℕ} {v : Fin n → H}
    (hv : Orthonormal 𝕜 v) (j : Fin n) :
    injectiveValue (normSeminorm 𝕜 H) (normSeminorm 𝕜 H)
      (∑ i, v i ⊗ₜ[𝕜] v i) = 1 := by
  let p := normSeminorm 𝕜 H
  apply IsGreatest.csSup_eq
  constructor
  · let f := innerSL 𝕜 (v j)
    have hf : f ∈ dualDisk p := by
      intro x
      change ‖⟪v j, x⟫_𝕜‖ ≤ ‖x‖
      simpa [hv.1 j] using norm_inner_le_norm (𝕜 := 𝕜) (v j) x
    refine ⟨f,hf,f,hf,?_⟩
    change ‖productEval f f (∑ i, v i ⊗ₜ[𝕜] v i)‖ = 1
    simp [f, map_sum, orthonormal_iff_ite.mp hv]
  · rintro _ ⟨f,hf,g,hg,rfl⟩
    change ‖productEval f g (∑ i, v i ⊗ₜ[𝕜] v i)‖ ≤ 1
    simp only [map_sum, productEval_tmul]
    exact (pairing (fun i => f (v i)) (fun i => g (v i))).trans
      ((mul_le_mul (dualBound hv f hf) (dualBound hv g hg) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem piNorm {n : ℕ} {v : Fin n → H} (hv : Orthonormal 𝕜 v) :
    projectiveValue (normSeminorm 𝕜 H) (normSeminorm 𝕜 H)
      (∑ i, v i ⊗ₜ[𝕜] v i) = n := by
  let p := normSeminorm 𝕜 H
  apply le_antisymm
  · exact projective_le_cost p p ⟨n,v,v,rfl,by simp [p,hv.1]⟩
  let c := fun i => (innerSL 𝕜 (v i)).toLinearMap
  let b : H →ₗ[𝕜] H →ₗ[𝕜] 𝕜 := ∑ i, (c i).smulRight (c i)
  have hb (x y : H) : b x y = ∑ i, ⟪v i, x⟫_𝕜 * ⟪v i, y⟫_𝕜 := by
    simp [b, c, LinearMap.sum_apply]
  have h (x y : H) : ‖b x y‖ ≤ ‖x‖ * ‖y‖ := by
    rw [hb]
    exact (pairing (fun i => ⟪v i, x⟫_𝕜) (fun i => ⟪v i, y⟫_𝕜)).trans
      (mul_le_mul (coordBound hv x) (coordBound hv y) (Real.sqrt_nonneg _) (norm_nonneg _))
  have he (j : Fin n) : b (v j) (v j) = 1 := by
    simp [hb, orthonormal_iff_ite.mp hv]
  refine le_trans ?_ (D03_03.lift_bound b p p (normSeminorm 𝕜 𝕜) h _)
  simp [map_sum, TensorProduct.lift.tmul, he]

theorem twoNorms : TwoNorms := by
  intro 𝕜 H _ _ _ _ e he p u
  have norms (n : ℕ) (hn : 0 < n) :
      injectiveValue p p (u n) = 1 ∧ projectiveValue p p (u n) = n := by
    have hv := he.comp (Fin.val : Fin n → ℕ) Fin.val_injective
    exact ⟨epsilon hv ⟨0, hn⟩, piNorm hv⟩
  refine ⟨norms, ?_, ?_⟩
  · apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(norms n hn).1, (norms n hn).2, div_one]
  · intro hc
    obtain ⟨S,hS,wS⟩ := TensorTopology.normTopology false 𝕜 H H
    obtain ⟨T,hT,wT⟩ := TensorTopology.normTopology true 𝕜 H H
    let L : Space false 𝕜 H H →ₗ[𝕜] Space true 𝕜 H H :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨s,C,hC,h⟩ := (C02_02.linearMapCriterion wS wT L).mp hc ()
    obtain ⟨n,hn⟩ := exists_nat_gt C
    have hn' : 0 < n := by exact_mod_cast hC.trans hn
    have hs : s.sup (fun _ : Unit => S) ≤ S := Finset.sup_le fun _ _ => le_rfl
    have bound : T (u n) ≤ C * S (u n) :=
      (h (u n)).trans (mul_le_mul_of_nonneg_left (Seminorm.le_def.mp hs _) hC.le)
    have hs' : S (u n) = 1 := (hS _).trans (norms n hn').1
    have ht' : T (u n) = n := (hT _).trans (norms n hn').2
    rw [hs', ht', mul_one] at bound
    exact hn.not_ge bound

end
end JointAnalysis.AN07.D03_09

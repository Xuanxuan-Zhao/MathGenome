import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TemperedVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SchwartzExpansion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_02

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07 P102.Specs.U3
open Specs.JointAnalysis.AN11.Schwartz TopologicalSpace Filter Topology
namespace JointAnalysis.AN11
open ExpansionSpec
noncomputable section
namespace TemperedVectorKernel

variable {a b d : ℕ} {I : Type}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  [PolynormableSpace ℂ E] [CompleteSpace E]

omit [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  [PolynormableSpace ℂ E] [CompleteSpace E] in
private lemma finite_bound (q : Seminorm ℂ E) (t : I → E) (s : Finset I) :
    q (∑ i ∈ s, t i) ≤ ∑ i ∈ s, q (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)

/-- A summable scalar majorant for each target seminorm controls both the
finite tails and the continuity of the sum. -/
lemma sum_linear (T : I → Test d →ₗ[ℂ] E)
    (h : ∀ q : Seminorm ℂ E, Continuous q →
      ∃ (p : Seminorm ℂ (Test d)) (w : I → ℝ), Continuous p ∧ Summable w ∧
        ∀ x i, q (T i x) ≤ p x * w i) :
    ∃ K : Test d →L[ℂ] E, ∀ x, HasSum (fun i => T i x) (K x) := by
  have hs (x : Test d) : Summable (fun i => T i x) := by
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
    intro U hU
    obtain ⟨q,hq,hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
    obtain ⟨p,w,_,hw,hb⟩ := h q hq
    obtain ⟨s,hs⟩ := (cauchySeq_finset_iff_sum_vanishing (f := fun i => p x * w i)).mp
      (summable_iff_cauchySeq_finset.mp (hw.mul_left (p x))) (Set.Iio 1) (gt_mem_nhds zero_lt_one)
    refine ⟨s,fun r hr => hsub ?_⟩
    rw [Seminorm.mem_ball_zero]
    exact lt_of_le_of_lt ((finite_bound q _ r).trans (Finset.sum_le_sum fun i _ => hb x i))
      (show ∑ i ∈ r, p x * w i < 1 from hs r hr)
  let L : Test d →ₗ[ℂ] E :=
    { toFun := fun x => ∑' i, T i x
      map_add' := fun x y => by
        simp only [map_add]
        exact (hs x).tsum_add (hs y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact (hs x).tsum_const_smul c }
  have hl (x) : HasSum (fun i => T i x) (L x) := (hs x).hasSum
  refine ⟨⟨L, ?_⟩, hl⟩
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨q,hq,hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
  obtain ⟨p,w,hp,hw,hb⟩ := h q hq
  have ht : Tendsto (fun x => p x * ∑' i, w i) (𝓝 0) (𝓝 0) := by
    simpa using (hp.tendsto 0).mul_const (∑' i, w i)
  change ∀ᶠ x in 𝓝 (0 : Test d), L x ∈ U
  have he : ∀ᶠ x in 𝓝 (0 : Test d), p x * ∑' i, w i < 1 := ht (gt_mem_nhds zero_lt_one)
  filter_upwards [he] with x hx
  apply hsub
  rw [Seminorm.mem_ball_zero]
  refine lt_of_le_of_lt ?_ (show p x * ∑' i, w i < 1 from hx)
  apply le_of_tendsto_of_tendsto ((hq.tendsto _).comp (hl x)) (hw.hasSum.mul_left (p x))
  filter_upwards with s
  exact (finite_bound q _ s).trans (Finset.sum_le_sum fun i _ => hb x i)

private lemma weight_pos (i : Pair a b) : 0 < weight i :=
  zero_lt_one.trans_le ((Expansion.pairGrid a b).one i)

private lemma left_weight (i j : Pair a b) :
    weight (i.1,j.1) ≤ weight i * weight j := by
  unfold weight
  nlinarith [frequencyNorm_nonneg i.1, frequencyNorm_nonneg i.2,
    frequencyNorm_nonneg j.1, frequencyNorm_nonneg j.2,
    mul_nonneg (add_nonneg (frequencyNorm_nonneg i.1) (frequencyNorm_nonneg i.2))
      (add_nonneg (frequencyNorm_nonneg j.1) (frequencyNorm_nonneg j.2))]

private lemma right_weight (i j : Pair a b) :
    weight (i.2,j.2) ≤ weight i * weight j := by
  unfold weight
  nlinarith [frequencyNorm_nonneg i.1, frequencyNorm_nonneg i.2,
    frequencyNorm_nonneg j.1, frequencyNorm_nonneg j.2,
    mul_nonneg (add_nonneg (frequencyNorm_nonneg i.1) (frequencyNorm_nonneg i.2))
      (add_nonneg (frequencyNorm_nonneg j.1) (frequencyNorm_nonneg j.2))]

omit [PolynormableSpace ℂ E] [CompleteSpace E] in
private lemma growth (B : Test a →ₗ[ℂ] Test b →ₗ[ℂ] E)
    (h₁ : ∀ y, Continuous (fun x => B x y)) (h₂ : ∀ x, Continuous (B x))
    {f : Pair a a → Test a} {g : Pair b b → Test b} {u v}
    (hf : Factor f u) (hg : Factor g v) (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ (A : ℝ) (m : ℕ), 0 ≤ A ∧ ∀ i j : Pair a b,
      q (B (f (i.1,j.1)) (g (i.2,j.2))) ≤ A * weight i ^ m * weight j ^ m := by
  obtain ⟨k,l,C,hC,hb⟩ := D04_02.schwartz B h₁ h₂ q hq
  obtain ⟨D,m,hD,hd⟩ := hf.1 (pValue k k) ((Schwartz.diagonal a).2.2.continuous_seminorm k)
  obtain ⟨F,n,hF,he⟩ := hg.1 (pValue l l) ((Schwartz.diagonal b).2.2.continuous_seminorm l)
  refine ⟨C*D*F,m+n,by positivity,fun i j => (hb _ _).trans ?_⟩
  have hi := weight_pos i
  have hj := weight_pos j
  have hx := (hd (i.1,j.1)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (weight_pos _).le (left_weight i j) m) hD)
  have hy := (he (i.2,j.2)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (weight_pos _).le (right_weight i j) n) hF)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx hC.le) hy (apply_nonneg _ _) (by positivity)).trans ?_
  rw [pow_add,pow_add,mul_pow,mul_pow]
  exact le_of_eq (by ring)

omit [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [CompleteSpace E] in
private lemma evaluate (B : Test a →ₗ[ℂ] Test b →ₗ[ℂ] E)
    (h₁ : ∀ y, Continuous (fun x => B x y)) (h₂ : ∀ x, Continuous (B x))
    {f : Pair a a → Test a} {g : Pair b b → Test b} {u v}
    (hf : Factor f u) (hg : Factor g v) (x : Test a) (y : Test b) {z : E}
    (hs : HasSum (fun i : Pair a b × Pair a b =>
      (u (i.1.1,i.2.1) x * v (i.1.2,i.2.2) y) • B (f (i.1.1,i.2.1)) (g (i.1.2,i.2.2))) z) :
    z = B x y := by
  -- Group the center and frequency of each factor before summing over the second.
  let e : Pair a a × Pair b b ≃ Pair a b × Pair a b := Equiv.prodProdProdComm _ _ _ _
  have h := e.hasSum_iff.mpr hs
  let L : Test a →L[ℂ] E := ⟨B.flip y,h₁ y⟩
  refine HasSum.unique (h.prod_fiberwise (g := fun i => L (u i x • f i)) ?_)
    ((hf.2 x).1.mapL L)
  intro i
  let R : Test b →L[ℂ] E := ⟨B (u i x • f i), h₂ _⟩
  change HasSum (fun j => (u i x * v j y) • B (f i) (g j)) (B (u i x • f i) y)
  have hr := (hg.2 y).1.mapL R
  change HasSum (fun j => B (u i x • f i) (v j y • g j)) (B (u i x • f i) y) at hr
  simpa only [map_smul, LinearMap.smul_apply, mul_smul, smul_comm (u i x)] using hr

end TemperedVectorKernel
open TemperedVectorKernel

theorem temperedVectorKernel : TemperedVectorKernelSpec.statement := by
  intro a b E _ _ _ _ _ _ _ _ B h₁ h₂
  obtain ⟨f,g,u,v,c,t,hf,hg,ht,hc,hd,hexp,_⟩ := schwartzExpansion a b
  let T (i : Pair a b × Pair a b) :=
    (c i).smulRight (B (f (i.1.1,i.2.1)) (g (i.1.2,i.2.2)))
  have major : ∀ q : Seminorm ℂ E, Continuous q →
      ∃ (p : Seminorm ℂ (Test (a+b))) (w : Pair a b × Pair a b → ℝ),
        Continuous p ∧ Summable w ∧ ∀ x i, q (T i x) ≤ p x * w i := by
    intro q hq
    obtain ⟨A,m,hA,ha⟩ := growth B h₁ h₂ hf hg q hq
    obtain ⟨r,hr⟩ := (Expansion.pairGrid a b).decay
    change Summable (fun i : Pair a b => (weight i ^ r)⁻¹) at hr
    have hn (i : Pair a b) := inv_nonneg.mpr (pow_nonneg (weight_pos i).le r)
    -- Reserve r powers of each weight for summation after absorbing growth.
    obtain ⟨C,k,hC,hb⟩ := hd (m+r) (m+r)
    refine ⟨pValue k k, _, (Schwartz.diagonal (a+b)).2.2.continuous_seminorm k,
      (hr.mul_of_nonneg hr hn hn).mul_left (C*A), fun φ i => ?_⟩
    change q (c i φ • B _ _) ≤ _
    rw [map_smul_eq_mul]
    have hi := weight_pos i.1
    have hj := weight_pos i.2
    have hp := apply_nonneg (pValue k k) φ
    refine (mul_le_mul (hb φ i) (ha i.1 i.2) (apply_nonneg _ _) (by positivity)).trans ?_
    exact le_of_eq (by rw [pow_add,pow_add]; field_simp)
  obtain ⟨K,hK⟩ := sum_linear T major
  have rep (x : Test a) (y : Test b) (φ : Test (a+b))
      (hφ : ∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2) :
      K φ = B x y := by
    apply evaluate B h₁ h₂ hf hg x y
    simpa only [T,LinearMap.smulRight_apply,hc x y φ hφ] using hK φ
  refine ⟨K,rep,fun J hJ => ?_⟩
  apply ContinuousLinearMap.ext
  intro φ
  have eq (i) : J (t i) = K (t i) :=
    (hJ _ _ _ (ht i)).trans (rep _ _ _ (ht i)).symm
  have hj := (hexp φ).1.mapL J
  have hk := (hexp φ).1.mapL K
  simp only [map_smul,eq] at hj hk
  exact hj.unique hk

end
end JointAnalysis.AN11

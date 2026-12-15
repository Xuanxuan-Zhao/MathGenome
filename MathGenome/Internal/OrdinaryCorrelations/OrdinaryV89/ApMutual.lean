import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMutual
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApMutual

open private atom atom_integrable law_eq_condExp entropy_pair_swap from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private entropyReal_sum posteriorEntropy_integrable
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
open private correctedTerm correctedTerm_nonneg relativeEntropy_eq_sum_correctedTerm
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence

noncomputable abbrev conditionalMutualInformation := @Specs.conditionalMutualInformation

theorem expectedPosteriorDivergence : Specs.ExpectedPosteriorDivergence := by
  intro α β Ω m _ _ _ mβ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  exact ApInformation.expectedDivergence μ le_sup_left (sup_le hG hB.comap_le) hA

theorem nonnegative : Specs.Nonnegative := by
  intro α β Ω m _ _ _ mβ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  exact sub_nonneg.mpr (ENNReal.toReal_mono (conditionalEntropy_ne_top_of_finite μ G A)
    (ApEntropy.conditioningDecreases μ le_sup_left (sup_le hG hB.comap_le) hA))

theorem chainRule : Specs.ChainRule := by
  intro α β γ Ω m _ _ _ mβ mγ μ _ G A B C _ _ _ _
  simp only [Specs.conditionalMutualInformation,
    MeasurableSpace.comap_prodMk, sup_assoc G (mβ.comap B) (mγ.comap C)]
  ring

section JointLaw

variable {α β Ω : Type*} [Fintype α] [Fintype β] [m : MeasurableSpace Ω]
  [mα : MeasurableSpace α] [MeasurableSingletonClass α]
  [mβ : MeasurableSpace β] [MeasurableSingletonClass β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β}

local notation "law[" m "," μ "]" => @conditionalLaw _ _ m μ
local notation "H[" m "," μ "]" => @conditionalEntropyReal _ _ m μ

/-- Finite marginalization of conditional masses follows by adding the atom indicators. -/
private theorem law_map [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace δ] [MeasurableSingletonClass δ] [DecidableEq δ]
    {J : Ω → ι} {f : ι → δ} (hJ : Measurable[m] J)
    (hfJ : Measurable[m] (f ∘ J)) (a : δ) :
    ∀ᵐ ω ∂μ, (∑ i : ι with f i = a, law[m, μ] G J ω i) =
      law[m, μ] G (f ∘ J) ω a := by
  classical
  let _ : MeasurableSpace Ω := m
  let s := Finset.univ.filter fun i : ι => f i = a
  have hatom : (∑ i ∈ s, atom J i) = atom (f ∘ J) a := by
    ext ω
    simp only [s, Finset.sum_apply, Finset.sum_filter, atom, Set.indicator_apply, Set.mem_preimage,
      Set.mem_singleton_iff, Pi.one_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (J ω)]
    · by_cases h : f (J ω) = a <;> simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have hsum := condExp_finsetSum (μ := μ) (s := s)
    (fun i _ => atom_integrable (μ := μ) hJ i) G
  rw [hatom] at hsum
  filter_upwards [hsum, law_eq_condExp (μ := μ) (G := G) hfJ a,
    ae_all_iff.mpr (fun i => law_eq_condExp (μ := μ) (G := G) hJ i)] with ω hω ha hi
  change (∑ i ∈ s, law[m, μ] G J ω i) = law[m, μ] G (f ∘ J) ω a
  rw [ha, hω, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hi i

private theorem law_pair_marginals (hA : Measurable[m] A) (hB : Measurable[m] B) :
    ∀ᵐ ω ∂μ,
      (∀ a, (∑ b, law[m, μ] G (fun x => (A x, B x)) ω (a, b)) = law[m, μ] G A ω a) ∧
      (∀ b, (∑ a, law[m, μ] G (fun x => (A x, B x)) ω (a, b)) = law[m, μ] G B ω b) := by
  classical
  let _ : MeasurableSpace Ω := m
  filter_upwards [ae_all_iff.mpr (fun a => law_map (G := G) (μ := μ)
      (f := Prod.fst) (hA.prodMk hB) hA a),
    ae_all_iff.mpr (fun b => law_map (G := G) (μ := μ)
      (f := Prod.snd) (hA.prodMk hB) hB b)] with ω hL hR
  constructor
  · intro a
    have h := hL a
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a] at h
    · simp at h
      exact h
    · intro i _ hi
      simp [hi]
    · simp
  · intro b
    have h := hR b
    rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_eq_single b] at h
    · simp at h
      exact h
    · intro i _ hi
      simp [hi]
    · simp

private theorem conditionalChainRuleReal (hG : G ≤ m) (hA : Measurable[m] A)
    (hB : Measurable[m] B) :
    H[m, μ] G (fun ω => (A ω, B ω)) =
      H[m, μ] G A + H[m, μ] (G ⊔ mα.comap A) B := by
  let _ : MeasurableSpace Ω := m
  exact (congrArg ENNReal.toReal (ApEntropy.conditionalChainRule μ hG hA hB)).trans
    (ENNReal.toReal_add (conditionalEntropy_ne_top_of_finite μ G A)
      (conditionalEntropy_ne_top_of_finite μ (G ⊔ mα.comap A) B))

omit mα [MeasurableSingletonClass α] mβ [MeasurableSingletonClass β] in
/-- The finite joint divergence is the sum of the marginal entropies minus the joint entropy. -/
private theorem joint_divergence_formula {p : α × β → ℝ} {u : α → ℝ} {v : β → ℝ}
    (hp : IsProbabilityVector p) (hu : IsProbabilityVector u) (hv : IsProbabilityVector v)
    (hL : ∀ a, (∑ b, p (a, b)) = u a) (hR : ∀ b, (∑ a, p (a, b)) = v b) :
    let d := entropyReal u + entropyReal v - entropyReal p
    0 ≤ d ∧ relativeEntropy p (fun ab => u ab.1 * v ab.2) = ENNReal.ofReal d := by
  classical
  let q : α × β → ℝ := fun ab => u ab.1 * v ab.2
  have hq0 (ab : α × β) : 0 ≤ q ab := mul_nonneg (hu.1 ab.1) (hv.1 ab.2)
  have hp1 : ∑ ab, p ab = 1 := by simpa only [tsum_fintype] using hp.tsum_eq_one
  have hu1 : ∑ a, u a = 1 := by simpa only [tsum_fintype] using hu.tsum_eq_one
  have hv1 : ∑ b, v b = 1 := by simpa only [tsum_fintype] using hv.tsum_eq_one
  have hq1 : ∑ ab, q ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, ← Finset.mul_sum, hv1, mul_one, hu1]
  have hq : IsProbabilityVector q := by
    refine ⟨hq0, ?_⟩
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun ab _ => hq0 ab), hq1, ENNReal.ofReal_one]
  have hleft (ab : α × β) : p ab ≤ u ab.1 := by
    rw [← hL ab.1]
    exact Finset.single_le_sum (fun b _ => hp.1 (ab.1, b)) (Finset.mem_univ ab.2)
  have hright (ab : α × β) : p ab ≤ v ab.2 := by
    rw [← hR ab.2]
    exact Finset.single_le_sum (fun a _ => hp.1 (a, ab.2)) (Finset.mem_univ ab.1)
  have hc : Covers p q := fun ab hab => mul_pos (hab.trans_le (hleft ab)) (hab.trans_le (hright ab))
  have hterm (ab : α × β) :
      relativeEntropyTerm (p ab) (q ab) =
        p ab * Real.log (p ab) - p ab * Real.log (u ab.1) - p ab * Real.log (v ab.2) := by
    rcases (hp.1 ab).eq_or_lt with hz | hz
    · simp [ApEntropyDefsSpec.relativeEntropyTerm, ← hz]
    · have hu' := hz.trans_le (hleft ab)
      have hv' := hz.trans_le (hright ab)
      change p ab * Real.log (p ab / q ab) = _
      rw [Real.log_div hz.ne' (hc ab hz).ne']
      change p ab * (Real.log (p ab) - Real.log (u ab.1 * v ab.2)) = _
      rw [Real.log_mul hu'.ne' hv'.ne']
      ring
  have hsL : (∑ ab : α × β, p ab * Real.log (u ab.1)) = ∑ a, u a * Real.log (u a) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ y, p (a, y) * Real.log (u a)) = _
    rw [← Finset.sum_mul, hL]
  have hsR : (∑ ab : α × β, p ab * Real.log (v ab.2)) = ∑ b, v b * Real.log (v b) := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ x, p (x, b) * Real.log (v b)) = _
    rw [← Finset.sum_mul, hR]
  have hs : (∑ ab, correctedTerm (p ab) (q ab)) =
      entropyReal u + entropyReal v - entropyReal p := by
    simp only [correctedTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm, hsL, hsR,
      hp1, hq1, entropyReal_sum hp, entropyReal_sum hu, entropyReal_sum hv,
      Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
    ring
  have hn (ab : α × β) : 0 ≤ correctedTerm (p ab) (q ab) :=
    correctedTerm_nonneg (hp.1 ab) (hq.1 ab) (hc ab)
  exact ⟨hs ▸ Finset.sum_nonneg (fun ab _ => hn ab), by
    rw [relativeEntropy_eq_sum_correctedTerm hp hq hc, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun ab _ => hn ab), hs]⟩

private theorem integral_posteriorEntropy {ι : Type*} [Fintype ι] (μ : @Measure Ω m)
    [IsProbabilityMeasure μ]
    (hG : G ≤ m) (C : Ω → ι) :
    (∫ ω, @ApInformation.Specs.posteriorEntropy ι Ω m μ G C ω ∂μ) = H[m, μ] G C := by
  let _ : MeasurableSpace Ω := m
  exact (conditionalEntropyReal_eq_integral μ hG C (conditionalEntropy_ne_top_of_finite μ G C)).symm

theorem expectedJointDivergence : Specs.ExpectedJointDivergence := by
  intro α β Ω m _ _ _ mβ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  let J := fun ω => (A ω, B ω)
  let eA := ApInformation.Specs.posteriorEntropy μ G A
  let eB := ApInformation.Specs.posteriorEntropy μ G B
  let eJ := ApInformation.Specs.posteriorEntropy μ G J
  let d : Ω → ℝ := fun ω => eA ω + eB ω - eJ ω
  have ha : Integrable eA μ := posteriorEntropy_integrable hG hA
  have hb : Integrable eB μ := posteriorEntropy_integrable hG hB
  have hj : Integrable eJ μ := posteriorEntropy_integrable hG (hA.prodMk hB)
  have hd : Integrable d μ := (ha.add hb).sub hj
  have hD : ∀ᵐ ω ∂μ, 0 ≤ d ω ∧
      relativeEntropy (law[m, μ] G J ω) (fun ab =>
        law[m, μ] G A ω ab.1 * law[m, μ] G B ω ab.2) = ENNReal.ofReal (d ω) := by
    filter_upwards [law_pair_marginals (μ := μ) (G := G) hA hB,
      conditionalLaw_ae_isProbabilityVector μ hG (hA.prodMk hB),
      conditionalLaw_ae_isProbabilityVector μ hG hA,
      conditionalLaw_ae_isProbabilityVector μ hG hB] with ω hm hp hu hv
    exact joint_divergence_formula hp hu hv hm.1 hm.2
  change (∫⁻ ω, relativeEntropy (law[m, μ] G J ω) (fun ab =>
      law[m, μ] G A ω ab.1 * law[m, μ] G B ω ab.2) ∂μ) =
        ENNReal.ofReal (H[m, μ] G A - H[m, μ] (G ⊔ mβ.comap B) A)
  rw [lintegral_congr_ae (hD.mono fun _ h => h.2),
    ← ofReal_integral_eq_lintegral_ofReal hd (hD.mono fun _ h => h.1)]
  congr 1
  change (∫ ω, ((eA + eB) - eJ) ω ∂μ) =
    H[m, μ] G A - H[m, μ] (G ⊔ mβ.comap B) A
  refine (integral_sub (ha.add hb) hj).trans ?_
  refine (congrArg (fun t : ℝ => t - ∫ ω, eJ ω ∂μ) (integral_add ha hb)).trans ?_
  change (∫ ω, ApInformation.Specs.posteriorEntropy μ G A ω ∂μ) +
    (∫ ω, ApInformation.Specs.posteriorEntropy μ G B ω ∂μ) -
    (∫ ω, ApInformation.Specs.posteriorEntropy μ G J ω ∂μ) = _
  rw [integral_posteriorEntropy μ hG A, integral_posteriorEntropy μ hG B,
    integral_posteriorEntropy μ hG J]
  have hs := congrArg ENNReal.toReal (entropy_pair_swap (μ := μ) hG hA hB)
  change H[m, μ] G J = H[m, μ] G (fun ω => (B ω, A ω)) at hs
  rw [hs, conditionalChainRuleReal hG hB hA]
  ring

theorem symmetry : Specs.Symmetry := by
  intro α β Ω m mα _ _ mβ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  have hs := congrArg ENNReal.toReal (entropy_pair_swap (μ := μ) hG hA hB)
  change H[m, μ] G (fun ω => (A ω, B ω)) = H[m, μ] G (fun ω => (B ω, A ω)) at hs
  rw [conditionalChainRuleReal hG hA hB, conditionalChainRuleReal hG hB hA] at hs
  change H[m, μ] G A - H[m, μ] (G ⊔ mβ.comap B) A =
    H[m, μ] G B - H[m, μ] (G ⊔ mα.comap A) B
  linarith only [hs]

end JointLaw

end OrdinaryV89.ApMutual

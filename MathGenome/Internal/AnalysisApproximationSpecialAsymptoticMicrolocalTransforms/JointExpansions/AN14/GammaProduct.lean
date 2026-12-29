import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EulerCompact
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION

open Filter Complex Finset
open scoped Topology
namespace JointExpansions.AN14

theorem harmonic_limit :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

private lemma inv_shift (z : ℂ) (n : ℕ) (hn : (n : ℂ) ≠ 0)
    (h : 1 + (z + 1) / n ≠ 0) :
    (GammaSeq z n)⁻¹ = z * (GammaSeq (z + 1) n)⁻¹ / (1 + (z + 1) / n) := by
  have he : z + 1 + n ≠ 0 := by
    intro e
    apply h
    field_simp
    linear_combination e
  have hp : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [GammaSeq, inv_div]
  rw [prod_range_succ', prod_range_succ _ n, cpow_add _ _ hn, cpow_one]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
    show ∀ k : ℕ, z + (k + 1 : ℂ) = z + 1 + k by intro k; ring]
  rw [show 1 + (z + 1) / n = (z + 1 + n) / n by field_simp; ring]
  field_simp

-- The recurrence only divides by a factor tending to one. In particular the
-- argument remains valid where any of the fixed initial factors vanish.
private lemma inv_limit {α : Type} {l : Filter α} {N : α → ℕ} (hN : Tendsto N l atTop)
    {w : α → ℂ} {z : ℂ} (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => (GammaSeq (w i) (N i))⁻¹) l (𝓝 (Gamma z)⁻¹) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-z.re)
  induction m generalizing z w with
  | zero =>
    have hz : 0 < z.re := by simpa using hm
    obtain ⟨K, hc, hi, hs⟩ := exists_compact_subset
      (isOpen_lt continuous_const continuous_re : IsOpen {x : ℂ | 0 < x.re})
      (show z ∈ {x : ℂ | 0 < x.re} from hz)
    have hK : Tendsto w l (𝓟 K) :=
      hw.mono_right (le_principal_iff.mpr (mem_interior_iff_mem_nhds.mp hi))
    have hu := (tendstoUniformlyOn_iff_tendsto.mp (GammaSeq_uniformOn_compact K hc hs)).comp
      (hN.prodMk hK)
    have hg : Tendsto (fun i => Gamma (w i)) l (𝓝 (Gamma z)) :=
      (Gamma_halfPlane z hz).2.1.continuousAt.tendsto.comp hw
    exact (hg.congr_uniformity hu).inv₀ (Gamma_ne_zero_of_re_pos hz)
  | succ m ih =>
    have hw' := hw.add_const 1
    have hrec := ih hw' (by simp at hm ⊢; linarith)
    have hn : Tendsto (fun i => (N i : ℂ)⁻¹) l (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded.comp hN)
    have hd : Tendsto (fun i => 1 + (w i + 1) / N i) l (𝓝 (1 : ℂ)) := by
      simpa [div_eq_mul_inv] using ((hw'.mul hn).const_add 1)
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
    have ht := (hw.mul hrec).div hd one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [hN.eventually (eventually_ne_atTop 0), hd.eventually_ne one_ne_zero]
      with i hi hi' using (inv_shift _ _ (by exact_mod_cast hi) hi').symm

private lemma product_eq (n : ℕ) (hn : (n : ℂ) ≠ 0) (z : ℂ) :
    z * exp (Real.eulerMascheroniConstant * z) *
        (∏ k ∈ range n, ((1 + z / (k + 1 : ℂ)) * exp (-(z / (k + 1 : ℂ))))) =
    (GammaSeq z n)⁻¹ * exp ((Real.eulerMascheroniConstant -
      ((harmonic n : ℝ) - Real.log n) : ℝ) * z) := by
  have ha (k : ℕ) : 1 + z / (k + 1 : ℂ) = (z + (k + 1 : ℂ)) / (k + 1 : ℂ) := by
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring
  have hb : ∑ k ∈ range n, -(z / (k + 1 : ℂ)) = -((harmonic n : ℂ) * z) := by
    unfold harmonic
    push_cast
    rw [sum_neg_distrib, mul_comm _ z, mul_sum]
    simp only [div_eq_mul_inv]
  rw [prod_mul_distrib, ← Complex.exp_sum, hb, GammaSeq, inv_div, prod_range_succ',
    cpow_def_of_ne_zero hn, Nat.factorial_eq_prod_range_add_one]
  simp only [ha, prod_div_distrib, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    add_zero, ofReal_sub, ofReal_ratCast, ofReal_log (Nat.cast_nonneg n), ofReal_natCast]
  rw [show ((Real.eulerMascheroniConstant : ℂ) - (↑(harmonic n) - log n)) * z =
    log n * z + Real.eulerMascheroniConstant * z + -(↑(harmonic n) * z) by ring,
    exp_add, exp_add]
  field_simp

theorem Gamma_product (K : Set ℂ) (hc : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) =>
      z * exp (Real.eulerMascheroniConstant * z) *
        ∏ k ∈ range n, ((1 + z / (k + 1 : ℂ)) * exp (-(z / (k + 1 : ℂ)))))
      (fun z => (Gamma z)⁻¹) atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[K] z
  have hw : Tendsto Prod.snd l (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hn : Tendsto Prod.fst l atTop := tendsto_fst
  have hg := (Gamma_reciprocal.2.1.continuous.continuousAt (x := z)).tendsto.comp hw
  have he := ((continuous_ofReal.tendsto _).comp
    ((harmonic_limit.comp hn).const_sub Real.eulerMascheroniConstant)).mul hw
  have ht := (inv_limit hn hw).mul he.cexp
  rw [sub_self, ofReal_zero, zero_mul, exp_zero, mul_one] at ht
  refine (Uniform.tendsto_nhds_right.mp hg).uniformity_symm.uniformity_trans
    (Uniform.tendsto_nhds_right.mp ?_)
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ne_atTop 0)] with i hi
  exact (product_eq i.1 (by exact_mod_cast hi) i.2).symm

end JointExpansions.AN14

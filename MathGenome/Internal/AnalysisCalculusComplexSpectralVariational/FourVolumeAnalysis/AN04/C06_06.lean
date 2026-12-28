import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HalfZeros
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C06_04

namespace FourVolumeAnalysis.AN04.C06_06
open HalfGrowth HalfZeros Filter D12Complex.OrderDivisorDefinitions
open Specs.D12Complex.Ch16.CanonicalFactors

private theorem enumerate (f : NonzeroEntireFunction) (hf : f.toFun = F) :
    ∃ e : ℕ ≃ RepeatedZero f, ∀ k, zeroLocation f (e k) = a k := by
  have mult (z : {z : ℂ // z ≠ 0 ∧ f.toFun z = 0}) :
      (analyticOrderAt f.toFun z.val).toNat = 1 := by
    have hz : F z.val = 0 := hf ▸ z.property.2
    rw [congrArg (fun g : ℂ → ℂ => analyticOrderAt g z.val) hf, (entire.analyticAt z.val).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (simple _ hz)]
    rfl
  let root (k : ℕ) : {z : ℂ // z ≠ 0 ∧ f.toFun z = 0} :=
    ⟨a k, nonzero k, by rw [hf]; exact zeros.mapsTo (Set.mem_univ k)⟩
  let g (k : ℕ) : RepeatedZero f :=
    ⟨root k, ⟨0, by rw [mult]; decide⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      exact zeros.injOn (Set.mem_univ i) (Set.mem_univ j) (congrArg (zeroLocation f) h)
    · rintro ⟨z, i⟩
      have hz : F z.val = 0 := hf ▸ z.property.2
      obtain ⟨k, _, hk⟩ := zeros.surjOn hz
      have h : root k = z := Subtype.ext hk
      refine ⟨k, Sigma.ext h ?_⟩
      subst z
      apply heq_of_eq
      have : Subsingleton (Fin (analyticOrderAt f.toFun (root k).val).toNat) := by
        rw [mult]
        infer_instance
      exact Subsingleton.elim _ _
  exact ⟨Equiv.ofBijective g bij, fun _ => rfl⟩

private theorem reindex {ι : Type} (e : ℕ ≃ ι) (b : ι → ℂ → ℂ)
    (h : HasProdLocallyUniformlyOn b F Set.univ) :
    HasProdLocallyUniformlyOn (fun k => b (e k)) F Set.univ := by
  have ht : Tendsto (fun s : Finset ℕ => s.map e.toEmbedding) atTop atTop := by
    refine tendsto_atTop.2 fun s => ?_
    filter_upwards [eventually_ge_atTop (s.map e.symm.toEmbedding)] with t ht
    intro i hi
    exact Finset.mem_map.mpr ⟨e.symm i, ht (Finset.mem_map.mpr ⟨i, hi, rfl⟩),
      e.apply_symm_apply i⟩
  intro v hv x hx
  obtain ⟨t, ht', he⟩ := h v hv x hx
  refine ⟨t, ht', ?_⟩
  simpa only [Finset.prod_map, Equiv.coe_toEmbedding] using ht.eventually he

open D12Complex.CanonicalLowerCircles

theorem half_order_product : example_type := by
  refine ⟨series, entire, halfOrder, zeros, nonzero, simple, threshold, exponent, ?_⟩
  obtain ⟨f, hf, ho⟩ := halfOrder
  obtain ⟨e, he⟩ := enumerate f hf
  have h0 : F 0 = 1 := by simpa using square 0
  have hm : analyticOrderAt f.toFun 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (by rw [hf, h0]; exact one_ne_zero))
  have hp : ⌊(order f).toReal⌋₊ = 0 := by
    rw [ho, ENNReal.toReal_ofReal (by norm_num), Nat.floor_eq_zero]
    norm_num
  obtain ⟨_, _, R, _, _, _, hR, _, _, _, hprod, hfac⟩ :=
    C06_04.hadamard f (by rw [ho]; exact ENNReal.ofReal_ne_top)
  rw [hp] at hR hprod hfac
  rw [hm, hf] at hfac
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hR)
  rw [hc] at hfac
  simp only [Polynomial.eval_C, ENat.toNat_zero, pow_zero, one_mul] at hfac
  have hex : Complex.exp (R.coeff 0) = 1 := by
    simpa [h0, canonicalProduct, factor_value] using (hfac 0).symm
  simp only [hex, one_mul] at hfac
  rw [← funext hfac] at hprod
  simpa [factor_value, he] using reindex e _ hprod

end FourVolumeAnalysis.AN04.C06_06

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiHalfplane
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set D12Complex ClCentralizerSpec HiHalfplaneSpec
open D12Complex.HalfplaneAutomorphisms (RealCoefficients realFraction pair_comp pair_symm
  positive_biholomorphicPair)

open private pair_forward pair_inverse pair_left pair_right biholo_mapsTo biholo_conjugate
  conjugateMap conjugate_restrict intertwining_matrices matrix_entries translationMatrix
  det_translationMatrix fraction_translationMatrix from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

local notation "H" => upperHalfPlane

private theorem fixedPointFree_normalForm_in_chart {U : Set ℂ} {P Pi f : ℂ → ℂ}
    (hP : BiholomorphicPair U H P Pi) (hf : IsBiholomorphism U U f)
    (hfree : ¬ ∃ z ∈ U, f z = z) : FixedPointFreeNormalForm U f := by
  let F := conjugateMap P Pi f
  have hF : IsBiholomorphism H H F := biholo_conjugate hP hf
  have hFfree : ¬ ∃ w ∈ H, F w = w := by
    rintro ⟨w, hw, he⟩
    have hz := pair_inverse hP hw
    have h := congrArg Pi he
    change Pi (P (f (Pi w))) = Pi w at h
    rw [pair_left hP (biholo_mapsTo hf hz)] at h
    exact hfree ⟨Pi w, hz, h⟩
  obtain ⟨C, Ci, hC, hD | hT⟩ := (halfPlaneAutomorphism_normalForm F hF).mp hFfree
  · obtain ⟨a, ha, ha₁, h⟩ := hD
    refine ⟨C ∘ P, Pi ∘ Ci, pair_comp hP hC, Or.inl ⟨a, ha, ha₁, ?_⟩⟩
    intro z hz
    have he : C (F (P z)) = (a : ℂ) * C (P z) := h (pair_forward hP hz)
    rw [show F (P z) = P (f z) from conjugate_restrict hP hz] at he
    exact he
  · obtain ⟨b, hb, h⟩ := hT
    refine ⟨C ∘ P, Pi ∘ Ci, pair_comp hP hC, Or.inr ⟨b, hb, ?_⟩⟩
    intro z hz
    have he : C (F (P z)) = C (P z) + (b : ℂ) := h (pair_forward hP hz)
    rw [show F (P z) = P (f z) from conjugate_restrict hP hz] at he
    exact he

theorem involution_has_fixedPoint : involution_has_fixedPoint_type := by
  intro U P Pi hP g hg hsq
  by_contra hfree
  obtain ⟨C, Ci, hC, hD | hT⟩ := fixedPointFree_normalForm_in_chart hP hg hfree
  all_goals
    have hi : Complex.I ∈ H := by simp [upperHalfPlane]
    have hz := pair_inverse hC hi
    have hCz : C (Ci Complex.I) = Complex.I := pair_right hC hi
    have hsqz : g (g (Ci Complex.I)) = Ci Complex.I := hsq hz
  · obtain ⟨a, ha, ha₁, h⟩ := hD
    have h₁ : C (g (Ci Complex.I)) = (a : ℂ) * C (Ci Complex.I) := h hz
    have h₂ : C (g (g (Ci Complex.I))) = (a : ℂ) * C (g (Ci Complex.I)) :=
      h (biholo_mapsTo hg hz)
    rw [hsqz, h₁, hCz] at h₂
    have him := congrArg Complex.im h₂
    simp [Complex.mul_im] at him
    exact ha₁ (by nlinarith)
  · obtain ⟨b, hb, h⟩ := hT
    have h₁ : C (g (Ci Complex.I)) = C (Ci Complex.I) + (b : ℂ) := h hz
    have h₂ : C (g (g (Ci Complex.I))) = C (g (Ci Complex.I)) + (b : ℂ) :=
      h (biholo_mapsTo hg hz)
    rw [hsqz, h₁, hCz] at h₂
    have hre := congrArg Complex.re h₂
    simp at hre
    exact hb (by linarith)

private theorem reciprocal_biholomorphism :
    IsBiholomorphism H H (fun z : ℂ => -1 / z) := by
  let J : RealCoefficients := !![0, -1; 1, 0]
  have hJ : 0 < J.det := by simp [J, Matrix.det_fin_two]
  apply (HalfplaneAutomorphisms.classification _).mpr
  exact ⟨J, hJ, fun z _ => by simp [J, realFraction]⟩

theorem halfPlane_dilation_reverser : halfPlane_dilation_reverser_type := by
  intro a ha ha₁ g hg he
  let J (z : ℂ) : ℂ := -1 / z
  obtain ⟨gi, hgPair⟩ := hg
  obtain ⟨Ji, hJPair⟩ := reciprocal_biholomorphism
  have hJg : IsBiholomorphism H H (J ∘ g) := ⟨gi ∘ Ji, pair_comp hgPair hJPair⟩
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hgnz {z : ℂ} (hz : z ∈ H) : g z ≠ 0 := by
    have hpos : 0 < (g z).im := pair_forward hgPair hz
    intro heq
    simp [heq] at hpos
  have hcomm :
      EqOn (fun z => (J ∘ g) ((a : ℂ) * z)) (fun z => (a : ℂ) * (J ∘ g) z) H := by
    intro z hz
    have hz' : g ((a : ℂ) * z) = ((a⁻¹ : ℝ) : ℂ) * g z := he hz
    change -1 / g ((a : ℂ) * z) = (a : ℂ) * (-1 / g z)
    rw [hz', Complex.ofReal_inv]
    field_simp [haC, hgnz hz]
  obtain ⟨s, hs, hscale⟩ := (halfPlane_dilation_centralizer a ha ha₁ _ hJg).mp hcomm
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  intro z hz
  have h : -1 / g z = (s : ℂ) * z := hscale hz
  have hznz : z ≠ 0 := by
    have hpos : 0 < z.im := hz
    intro heq
    simp [heq] at hpos
  have h' := (div_eq_iff (hgnz hz)).mp h
  change g z = -((s⁻¹ : ℝ) : ℂ) / z
  rw [Complex.ofReal_inv]
  apply (eq_div_iff hznz).mpr
  apply (mul_right_inj' hsC).mp
  simpa [mul_assoc, mul_comm, mul_left_comm, hsC] using h'.symm

private theorem halfPlane_translation_not_reversed (b : ℝ) (hb : b ≠ 0)
    {g : ℂ → ℂ} (hg : IsBiholomorphism H H g) :
    ¬ EqOn (fun z => g (z + (b : ℂ))) (fun z => g z - (b : ℂ)) H := by
  intro he
  obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification g).mp hg
  obtain ⟨r, _, hr⟩ := intertwining_matrices (P := translationMatrix b)
    (Q := translationMatrix (-b)) hM (by rw [det_translationMatrix]; exact zero_lt_one)
      (by rw [det_translationMatrix]; exact zero_lt_one) hEq (by
        simpa only [Function.comp_def, fraction_translationMatrix, Complex.ofReal_neg,
          sub_eq_add_neg] using he)
  have h00 := matrix_entries hr 0 0
  have h01 := matrix_entries hr 0 1
  have h10 := matrix_entries hr 1 0
  have h11 := matrix_entries hr 1 1
  simp [translationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have hc : M 1 0 = 0 := by
    by_contra hc
    have hr₁ : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (r - 1) * M 1 0 = 0 by linear_combination -h10)).resolve_right hc)
    subst r
    simp only [one_mul] at h00
    exact hc ((mul_eq_zero.mp (show b * M 1 0 = 0 by linear_combination h00)).resolve_left hb)
  have hd : M 1 1 ≠ 0 := by
    intro hd
    simp [Matrix.det_fin_two, hc, hd] at hM
  have hr₁ : r = 1 := by
    simp only [hc, zero_mul, zero_add] at h11
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (r - 1) * M 1 1 = 0 by linear_combination -h11)).resolve_right hd)
  subst r
  simp only [one_mul] at h01
  have hdiag : M 0 0 + M 1 1 = 0 :=
    (mul_eq_zero.mp (show (M 0 0 + M 1 1) * b = 0 by linear_combination h01)).resolve_right hb
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hM
  have hneg : M 0 0 = -M 1 1 := by linarith
  rw [hneg] at hM
  nlinarith [sq_nonneg (M 1 1)]

private theorem chart_reverses {U : Set ℂ} {C Ci f g R S : ℂ → ℂ}
    (hC : BiholomorphicPair U H C Ci) (hf : MapsTo f U U) (hg : MapsTo g U U)
    (hR : EqOn (C ∘ f) (R ∘ C) U) (hSR : Function.LeftInverse S R)
    (he : EqOn (f ∘ (g ∘ f)) g U) :
    EqOn (conjugateMap C Ci g ∘ R) (S ∘ conjugateMap C Ci g) H := by
  intro w hw
  have hz := pair_inverse hC hw
  have hw' : C (f (Ci w)) = R w := by
    have heq : C (f (Ci w)) = R (C (Ci w)) := hR hz
    rwa [pair_right hC hw] at heq
  change conjugateMap C Ci g (R w) = S (C (g (Ci w)))
  rw [← hw', conjugate_restrict hC (hf hz)]
  have h : R (C (g (f (Ci w)))) = C (g (Ci w)) := by
    have hr : C (f (g (f (Ci w)))) = R (C (g (f (Ci w)))) := hR (hg (hf hz))
    rw [show f (g (f (Ci w))) = g (Ci w) from he hz] at hr
    exact hr.symm
  rw [← h, hSR]

theorem involution_reverser_normalForm : involution_reverser_normalForm_type := by
  intro U P Pi hP f fi g hf hg hfree hsq hconj
  have hgU := biholo_mapsTo hg
  have hreverses : EqOn (f ∘ (g ∘ f)) g U := by
    intro z hz
    have h : g (f (g (f z))) = fi (f z) := hconj (pair_forward hf hz)
    rw [pair_left hf hz] at h
    have hgg : g (g (f (g (f z)))) = f (g (f z)) :=
      hsq (pair_forward hf (hgU (pair_forward hf hz)))
    change f (g (f z)) = g z
    rw [← hgg, h]
  obtain ⟨C, Ci, hC, hD | hT⟩ :=
    fixedPointFree_normalForm_in_chart hP ⟨fi, hf⟩ hfree
  · obtain ⟨a, ha, ha₁, hR⟩ := hD
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hSR : Function.LeftInverse (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z)
        (fun z : ℂ => (a : ℂ) * z) := by
      intro z
      simp [haC]
    have hG : IsBiholomorphism H H (conjugateMap C Ci g) := biholo_conjugate hC hg
    have he := chart_reverses hC (pair_forward hf) hgU hR hSR hreverses
    obtain ⟨s, hs, hGform⟩ := halfPlane_dilation_reverser a ha ha₁ _ hG he
    refine ⟨C, Ci, hC, a, s, ha, ha₁, hs, hR, ?_⟩
    intro z hz
    have h : conjugateMap C Ci g (C z) = -(s : ℂ) / C z :=
      hGform (pair_forward hC hz)
    rwa [conjugate_restrict hC hz] at h
  · obtain ⟨b, hb, hR⟩ := hT
    have hSR : Function.LeftInverse (fun z : ℂ => z - (b : ℂ))
        (fun z : ℂ => z + (b : ℂ)) := by
      intro z
      exact add_sub_cancel_right z _
    have hG : IsBiholomorphism H H (conjugateMap C Ci g) := biholo_conjugate hC hg
    exact (halfPlane_translation_not_reversed b hb hG
      (chart_reverses (R := fun z : ℂ => z + (b : ℂ))
        hC (pair_forward hf) hgU hR hSR hreverses)).elim

end YeChenII

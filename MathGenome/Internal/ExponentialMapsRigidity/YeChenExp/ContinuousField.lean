import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ContinuousField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HighFixed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Batteries.Tactic.OpenPrivate

open Set Function Filter MeasureTheory
open scoped Topology

namespace YeChenExp

open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem disk_subset_julia_of_unit_representative {c w : ℂ} {r : ℝ}
    {μ ν : ℂ → ℂ} (hμ : LineFieldOn (J c) μ) (hν : ContinuousOn ν (disk w r))
    (hunit : ∀ z ∈ disk w r, ‖ν z‖ = 1)
    (heq : ν =ᵐ[planeArea.restrict (disk w r)] μ) : disk w r ⊆ J c := by
  classical
  obtain ⟨_, E, hE, _, _, hmod⟩ := hμ
  let V := disk w r ∩ Fatou c
  have ho : IsOpen V := Metric.isOpen_ball.inter (fatou_isOpen c)
  have hsub : V ⊆ disk w r := inter_subset_left
  have hzero : (fun z => ‖ν z‖) =ᵐ[planeArea.restrict V] (fun _ => (0 : ℝ)) := by
    apply (ae_restrict_iff' ho.measurableSet).2
    filter_upwards [hmod, (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 heq] with z hz he hzV
    have hnE : z ∉ E := fun hzE => (hE hzE) hzV.2
    rw [he (hsub hzV), hz, indicator_of_notMem hnE]
  have hpoint := Measure.eqOn_open_of_ae_eq hzero ho (hν.mono hsub).norm continuousOn_const
  intro z hz
  by_contra hzJ
  have hzV : z ∈ V := ⟨hz, by simpa only [J, Specs.YeChenExp.Julia.J, mem_compl_iff,
    not_not] using hzJ⟩
  exact one_ne_zero ((hunit z hz).symm.trans (hpoint hzV))

private theorem iterate_contDiff (c : ℂ) (n : ℕ) : ContDiff ℂ 1 ((f c)^[n]) := by
  have hf : ContDiff ℂ 1 (f c) := contDiff_const.mul Complex.contDiff_exp
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [iterate_succ]
    exact ih.comp hf

/-- A conformal iterate transports the representative near any image point. -/
private theorem transport_unit_representative {c : ℂ} (hc : c ≠ 0) (n : ℕ)
    {U B : Set ℂ} (hU : IsOpen U) {μ ν : ℂ → ℂ}
    (hν : ContinuousOn ν U) (hunit : ∀ z ∈ U, ‖ν z‖ = 1)
    (hrep : EqOn ν μ (U \ B)) (hinv : EqOn (pullback ((f c)^[n]) μ) μ Bᶜ)
    (hB : (f c)^[n] ⁻¹' B = B) {x : ℂ} (hx : x ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ (f c)^[n] x ∈ V ∧
      ∃ ρ : ℂ → ℂ, ContinuousOn ρ V ∧ (∀ z ∈ V, ‖ρ z‖ = 1) ∧ EqOn ρ μ (V \ B) := by
  let F := (f c)^[n]
  have hF := iterate_contDiff c n
  have hd (z : ℂ) : deriv F z ≠ 0 := (iterate_conformal hc n).2 z (mem_univ _)
  have hs := (hF.contDiffAt (x := x)).hasStrictDerivAt'
    (hF.differentiable_one x).hasDerivAt one_ne_zero
  let e := (hs.hasStrictFDerivAt_equiv (hd x)).toOpenPartialHomeomorph F
  let g := e.restrOpen U hU
  have hg : (g : ℂ → ℂ) = F := rfl
  have hxs : x ∈ g.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hs.hasStrictFDerivAt_equiv (hd x)).mem_toOpenPartialHomeomorph_source, hx⟩
  have hmaps : MapsTo g.symm g.target U := by
    intro z hz
    have h := g.map_target hz
    rw [OpenPartialHomeomorph.restrOpen_source] at h
    exact h.2
  let d : ℂ → ℂ := fun z => deriv F (g.symm z)
  let ρ : ℂ → ℂ := fun z => ν (g.symm z) * (d z / starRingEnd ℂ (d z))
  have hcd : ContinuousOn d g.target :=
    hF.continuous_deriv_one.continuousOn.comp g.symm.continuousOn (mapsTo_univ _ _)
  have hρ : ContinuousOn ρ g.target :=
    (hν.comp g.symm.continuousOn hmaps).mul
      (hcd.div (Complex.continuous_conj.continuousOn.comp hcd (mapsTo_univ _ _))
        (fun z _ => (map_ne_zero (starRingEnd ℂ)).2 (hd (g.symm z))))
  have hxt : F x ∈ g.target := by
    simpa only [hg] using g.map_source hxs
  refine ⟨g.target, g.open_target, hxt, ρ, hρ, ?_, ?_⟩
  · intro z hz
    dsimp only [ρ]
    rw [norm_mul, hunit _ (hmaps hz), norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (hd (g.symm z))), mul_one]
  · intro z hz
    have hright : F (g.symm z) = z := by simpa only [← hg] using g.right_inv hz.1
    have hzB : g.symm z ∉ B := by
      intro hb
      have hmem : g.symm z ∈ F ⁻¹' B := hB.symm ▸ hb
      exact hz.2 (hright ▸ hmem)
    have h := hinv (show g.symm z ∈ Bᶜ from hzB)
    change μ (F (g.symm z)) * (starRingEnd ℂ (d z) / d z) = μ (g.symm z) at h
    change ν (g.symm z) * (d z / starRingEnd ℂ (d z)) = μ z
    rw [hrep (show g.symm z ∈ U \ B from ⟨hmaps hz.1, hzB⟩), ← h, hright, mul_assoc]
    rw [div_mul_div_comm, mul_comm (starRingEnd ℂ (d z)) (d z),
      div_self (mul_ne_zero (hd _) ((map_ne_zero (starRingEnd ℂ)).2 (hd _))), mul_one]

/-- Representatives outside a common null set agree on overlaps and glue. -/
private theorem glue_unit_representatives {W B : Set ℂ} {μ : ℂ → ℂ}
    (hB : planeArea B = 0)
    (hloc : ∀ z ∈ W, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∃ ρ : ℂ → ℂ, ContinuousOn ρ V ∧ (∀ x ∈ V, ‖ρ x‖ = 1) ∧ EqOn ρ μ (V \ B)) :
    ∃ η : ℂ → ℂ, ContinuousOn η W ∧ (∀ z ∈ W, ‖η z‖ = 1) ∧ EqOn η μ (W \ B) := by
  classical
  choose V ho hmem ρ hcont hunit hrep using fun z : W => hloc z z.property
  let η : ℂ → ℂ := fun z => if hz : z ∈ W then ρ ⟨z, hz⟩ z else 0
  have haeB : ∀ᵐ t ∂planeArea, t ∉ B := by
    apply ae_iff.2
    simpa only [not_not, ofPred_mem_eq] using hB
  have hη (z : W) : EqOn η (ρ z) (W ∩ V z) := by
    intro x hx
    let y : W := ⟨x, hx.1⟩
    have hae : ρ y =ᵐ[planeArea.restrict (V y ∩ V z)] ρ z := by
      apply (ae_restrict_iff' ((ho y).inter (ho z)).measurableSet).2
      filter_upwards [haeB] with t ht htv
      exact (hrep y ⟨htv.1, ht⟩).trans (hrep z ⟨htv.2, ht⟩).symm
    have he := Measure.eqOn_open_of_ae_eq hae ((ho y).inter (ho z))
      ((hcont y).mono inter_subset_left) ((hcont z).mono inter_subset_right)
    exact (dite_eq_left hx.1).trans (he ⟨hmem y, hx.2⟩)
  refine ⟨η, ?_, ?_, ?_⟩
  · intro x hx
    let z : W := ⟨x, hx⟩
    apply ((hcont z).continuousAt ((ho z).mem_nhds (hmem z))).continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((ho z).mem_nhds (hmem z)),
        self_mem_nhdsWithin] with y hyv hyW
      exact hη z ⟨hyW, hyv⟩
    · exact hη z ⟨hx, hmem z⟩
  · intro z hz
    rw [hη ⟨z, hz⟩ ⟨hz, hmem ⟨z, hz⟩⟩]
    exact hunit ⟨z, hz⟩ z (hmem ⟨z, hz⟩)
  · intro z hz
    exact (hη ⟨z, hz.1⟩ ⟨hz.1, hmem ⟨z, hz.1⟩⟩).trans
      (hrep ⟨z, hz.1⟩ ⟨hmem ⟨z, hz.1⟩, hz.2⟩)

theorem no_continuous_line_field_on_disk :
    Specs.YeChenExp.ContinuousField.no_continuous_line_field_on_disk_type := by
  classical
  intro c hc μ hμ w r hr
  rintro ⟨ν, hν, hunit, heq⟩
  let U := disk w r
  let W := ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := Metric.isOpen_ball
  have hW : IsOpen W := isClosed_singleton.isOpen_compl
  have hj := disk_subset_julia_of_unit_representative hμ.1 hν hunit heq
  have hcover : (⋃ n : ℕ, (f c)^[n + 1] '' U) = W :=
    forward_images_disk_eq_punctured c hc w r
      ⟨w, Metric.mem_ball_self hr, hj (Metric.mem_ball_self hr)⟩
  have hf := (iterate_conformal hc 1)
  simp only [iterate_one] at hf
  have hnc := component_nonconstant hf.1.1 hf.2
  have hi (n : ℕ) : pullback ((f c)^[n]) μ =ᵐ[planeArea] μ := by
    simpa only [Measure.restrict_univ] using invariant_pullback_iterate univ (f c) μ
      hf.1 hnc (mapsTo_univ _ _) (ae_restrict_of_ae hμ.2) n
  let N := {z | ¬ ((z ∈ U → ν z = μ z) ∧ ∀ n : ℕ, pullback ((f c)^[n]) μ z = μ z)}
  have hN : planeArea N = 0 := ae_iff.1
    (((ae_restrict_iff' hU.measurableSet).1 heq).and (ae_all_iff.2 hi))
  let B := {z | ∃ m n : ℕ, z ∈ (f c)^[m] ⁻¹' ((f c)^[n] '' N)}
  obtain ⟨hNB, hB, hinvB⟩ : N ⊆ B ∧ planeArea B = 0 ∧ f c ⁻¹' B = B :=
    grand_orbit_null (f c) N hf hN
  have hgood {z : ℂ} (hz : z ∉ B) :
      (z ∈ U → ν z = μ z) ∧ ∀ n : ℕ, pullback ((f c)^[n]) μ z = μ z :=
    not_not.mp (fun hzN => hz (hNB hzN))
  have hBiter (n : ℕ) : (f c)^[n] ⁻¹' B = B := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ, preimage_comp, ih, hinvB]
  have hloc (z : ℂ) (hz : z ∈ W) : ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∃ ρ : ℂ → ℂ, ContinuousOn ρ V ∧ (∀ x ∈ V, ‖ρ x‖ = 1) ∧ EqOn ρ μ (V \ B) := by
    rw [← hcover, mem_iUnion] at hz
    obtain ⟨n, x, hx, rfl⟩ := hz
    exact transport_unit_representative hc (n + 1) hU hν hunit
      (fun _ hz => (hgood hz.2).1 hz.1) (fun _ hz => (hgood hz).2 _) (hBiter _) hx
  obtain ⟨η, hη, hηunit, hηeq⟩ := glue_unit_representatives hB hloc
  have hmaps : MapsTo (f c) W W := fun z _ => f_ne_zero hc z
  have hfc : Continuous (f c) := by
    simpa only [iterate_one] using (iterate_contDiff c 1).continuous
  have hder : deriv (f c) = f c := funext fun z => (hasDerivAt_f c z).deriv
  have hpull : ContinuousOn (pullback (f c) η) W := by
    change ContinuousOn (fun z => η (f c z) *
      (starRingEnd ℂ (deriv (f c) z) / deriv (f c) z)) W
    rw [hder]
    exact (hη.comp hfc.continuousOn hmaps).mul
      ((Complex.continuous_conj.comp hfc).continuousOn.div hfc.continuousOn
        (fun z _ => f_ne_zero hc z))
  have haeB : ∀ᵐ z ∂planeArea, z ∉ B := by
    apply ae_iff.2
    simpa only [not_not, ofPred_mem_eq] using hB
  have hae : pullback (f c) η =ᵐ[planeArea.restrict W] η := by
    apply (ae_restrict_iff' hW.measurableSet).2
    filter_upwards [haeB] with z hz hzW
    have hfb : f c z ∉ B := fun hb => hz (hinvB ▸ (show z ∈ f c ⁻¹' B from hb))
    have hi₁ := (hgood hz).2 1
    rw [iterate_one] at hi₁
    change η (f c z) * (starRingEnd ℂ (deriv (f c) z) / deriv (f c) z) = η z
    rw [hηeq ⟨hmaps hzW, hfb⟩, hηeq ⟨hzW, hz⟩]
    exact hi₁
  have hpoint := Measure.eqOn_open_of_ae_eq hae hW hpull hη
  obtain ⟨K, _, hK⟩ := high_fixed_points hc
  obtain ⟨_, _, _, _, hp_exists⟩ := hK K le_rfl
  obtain ⟨p, _, _, hfix, him, _, _⟩ := hp_exists
  have hp : p ≠ 0 := hfix ▸ f_ne_zero hc p
  have hh := hpoint (show p ∈ W from hp)
  change η (f c p) * (starRingEnd ℂ (deriv (f c) p) / deriv (f c) p) = η p at hh
  rw [hder, hfix] at hh
  have hηp : η p ≠ 0 := norm_ne_zero_iff.mp (by rw [hηunit p hp]; exact one_ne_zero)
  have hratio : starRingEnd ℂ p / p = 1 :=
    mul_left_cancel₀ hηp (hh.trans (mul_one _).symm)
  have hcj : starRingEnd ℂ p = p := by
    simpa only [one_mul] using (div_eq_iff hp).mp hratio
  exact him (Complex.conj_eq_iff_im.mp hcj)

end YeChenExp

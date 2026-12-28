import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_SUFFICIENT
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PointDensity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MeasureExtraction
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Set
open scoped Topology ENNReal NNReal
namespace FourVolumeAnalysis.AN17
namespace Sufficiency
open private growth_integral from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral
open private CubeCompact.bounded from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubeCompact
variable {n m : ℕ} {Ω : Opens (Domain n)} {p : Exponent}

private lemma densityMeasures [IsFiniteMeasure (domainMeasure Ω)]
    (g : ℕ → Domain n → ℝ) (hi : ∀ i, Integrable (g i) (domainMeasure Ω))
    (hn : ∀ i x, 0 ≤ g i x) :
    ∃ u : ℕ → FiniteMeasure (Domain n), ∀ i,
      u i (closure (Ω : Set (Domain n)))ᶜ = 0 ∧
      ((u i).mass : ℝ) = ∫ x, g i x ∂domainMeasure Ω ∧
      ∀ s : Set (Domain n), s ⊆ Ω → (u i s : ℝ) = ∫ x in s, g i x := by
  let ρ := fun i => (domainMeasure Ω).withDensity (fun x => ENNReal.ofReal (g i x))
  have fin (i) : IsFiniteMeasure (ρ i) := by
    constructor
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top]
    exact (lintegral_ofReal_ne_top_iff_integrable (hi i).1 (ae_of_all _ (hn i))).mpr (hi i)
  refine ⟨fun i => ⟨ρ i, fin i⟩, fun i => ⟨?_, ?_, ?_⟩⟩
  · change (ρ i (closure (Ω : Set (Domain n)))ᶜ).toNNReal = 0
    suffices h : ρ i (closure (Ω : Set (Domain n)))ᶜ = 0 by simp [h]
    unfold ρ
    apply withDensity_absolutelyContinuous
    have hd : Disjoint (closure (Ω : Set (Domain n)))ᶜ (Ω : Set (Domain n)) := by
      exact Set.disjoint_left.mpr fun _ hx hy => hx (subset_closure hy)
    rw [domainMeasure, Measure.restrict_apply isClosed_closure.measurableSet.compl,
      hd.inter_eq, measure_empty]
  · change (ρ i univ).toReal = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn i)) (hi i).1]
    simp [ρ, withDensity_apply]
  · intro s hs
    change (ρ i s).toReal = _
    unfold ρ domainMeasure
    rw [withDensity_apply', Measure.restrict_restrict_of_subset hs,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn i))
        ((hi i).1.mono_measure (Measure.restrict_mono hs le_rfl))]

private lemma converge {K : Set (Domain n)} {u : ℕ → FiniteMeasure (Domain n)}
    {μ : FiniteMeasure (Domain n)} (h : CompactMeasureLimit K u μ)
    (s : Set (Domain n)) (hs : (μ : Measure (Domain n)) (frontier s) = 0)
    (a : ℕ → ℝ) (ha : ∀ i, (u i s : ℝ) = a i) :
    Tendsto a atTop (𝓝 ((μ : Measure (Domain n)).real s)) :=
  ((NNReal.continuous_coe.tendsto _).comp
    (h.2.2.2 s ((μ.null_iff_toMeasure_null _).mpr hs))).congr ha

private lemma integrate {g : Domain n → ℝ} (μ : FiniteMeasure (Domain n))
    (hg : Integrable g (domainMeasure Ω)) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ᵐ x ∂domainMeasure Ω, g x ≤
      ((μ : Measure (Domain n)).rnDeriv volume x).toReal) :
    (∫ x, g x ∂domainMeasure Ω) ≤ (μ.mass : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.1]
  change _ ≤ ((μ : Measure (Domain n)) univ).toReal
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans ?_ (le_trans (setLIntegral_le_lintegral (Ω : Set (Domain n)) _)
    (Measure.lintegral_rnDeriv_le (μ := (μ : Measure (Domain n))) (ν := volume)))
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le

private lemma shift [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {C : ℝ}
    (hp : 1 < p.real) (hf : Continuous f) (hq : IsQuasiconvex f)
    (hb : ∀ A, -C ≤ f A ∧ f A ≤ C * (1 + ‖A‖ ^ p.real)) :
    IsQuasiconvex (fun A => f A + C) ∧
    ∀ A, 0 ≤ f A + C ∧ f A + C ≤ (2*C) * (1 + ‖A‖ ^ p.real) := by
  have hc : 0 ≤ C := by
    have h := hb 0
    rw [norm_zero, Real.zero_rpow p.pos.ne'] at h
    linarith
  have hb' (A) : |f A| ≤ C * (1 + ‖A‖ ^ p.real) := by
    refine abs_le.mpr ⟨?_, (hb A).2⟩
    nlinarith [(hb A).1, mul_nonneg hc (Real.rpow_nonneg (norm_nonneg A) p.real)]
  have hg (A) : 0 ≤ f A + C ∧ f A + C ≤ (2*C) * (1 + ‖A‖ ^ p.real) := by
    constructor
    · linarith [(hb A).1]
    · nlinarith [(hb A).2, mul_nonneg hc (Real.rpow_nonneg (norm_nonneg A) p.real)]
  refine ⟨(quasiconvex_iff_zero_tests hp (hf.add continuous_const).upperSemicontinuous
    (fun A => (abs_of_nonneg (hg A).1).le.trans (hg A).2)).mpr ?_, hg⟩
  intro U hne hu A φ
  obtain ⟨hi, ht⟩ := (quasiconvex_iff_zero_tests hp hf.upperSemicontinuous hb').mp hq
    U hne hu A φ
  let : IsFiniteMeasure (domainMeasure U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hu.measure_lt_top⟩
  have hpos : 0 < volume.real (U : Set (Domain n)) :=
    ENNReal.toReal_pos (U.isOpen.measure_pos volume hne).ne' hu.measure_lt_top.ne
  refine ⟨hi.add (integrable_const C), ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const C), integral_const, smul_eq_mul,
    show (domainMeasure U).real univ = volume.real (U : Set (Domain n)) by simp [Measure.real, domainMeasure]]
  apply (le_div_iff₀ hpos).mpr
  change (f A + C) * volume.real (U : Set (Domain n)) ≤
    _ + volume.real (U : Set (Domain n)) * C
  linarith [(le_div_iff₀ hpos).mp ht]

private lemma uniform (u : ℕ → W1p Ω m p) (v : W1p Ω m p)
    (hw : Tendsto (fun j => toWeakSpace ℝ _ (u j)) atTop (𝓝 (toWeakSpace ℝ _ v))) :
    ∃ B : ℝ, ∀ j, ‖gradient Ω m p (u j)‖ ≤ B := by
  let D := gradient Ω m p
  obtain ⟨B,hB⟩ := CubeCompact.bounded (fun j => D (u j) - D v) (by
    intro l
    simp only [map_sub]
    simpa using (((weakTendsto_iff u v).mp hw (l.comp D)).sub_const (l (D v))))
  exact ⟨B + ‖D v‖, fun j => sub_le_iff_le_add.mp
    ((norm_sub_norm_le (D (u j)) (D v)).trans (hB j))⟩

set_option maxHeartbeats 800000 in
private lemma lower [NeZero m] [NeZero n] [IsFiniteMeasure (domainMeasure Ω)]
    (ho : Bornology.IsBounded (Ω : Set (Domain n)))
    (hp : 1 < p.real) {f : Gradient m n → ℝ} {C : ℝ}
    (hf : Continuous f) (hq : IsQuasiconvex f)
    (hb : ∀ A, 0 ≤ f A ∧ f A ≤ C * (1 + ‖A‖ ^ p.real))
    (u : ℕ → W1p Ω m p) (v : W1p Ω m p)
    (hw : Tendsto (fun j => toWeakSpace ℝ _ (u j)) atTop (𝓝 (toWeakSpace ℝ _ v)))
    (E : W1p Ω m p → ℝ) (t : ℝ)
    (he : ∀ w, (∫ x, f (gradient Ω m p w x) ∂domainMeasure Ω) = E w + t) :
    E v ≤ liminf (fun j => E (u j)) atTop := by
  let D := gradient Ω m p
  let g := fun (w : W1p Ω m p) x => f (D w x)
  let l := fun (w : W1p Ω m p) x => 1 + ‖D w x‖ ^ p.real
  have hi (w) : Integrable (g w) (domainMeasure Ω) := by
    apply (growth_integral hp C (m := m) (d := n) (μ := domainMeasure Ω) (D w)).1.mono
      (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (D w)))
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
      exact (hb _).2.trans (le_abs_self _)
  have hl (w) : Integrable (l w) (domainMeasure Ω) := by
    simpa only [one_mul] using (growth_integral hp 1 (m := m) (d := n)
      (μ := domainMeasure Ω) (D w)).1
  obtain ⟨B,hB⟩ := uniform u v hw
  let L := (∫ _ : Domain n, (1:ℝ) ∂domainMeasure Ω) + B ^ p.real
  have bl (j) : (∫ x, l (u j) x ∂domainMeasure Ω) ≤ L := by
    have h := (growth_integral hp 1 (m := m) (d := n) (μ := domainMeasure Ω) (D (u j))).2
    simp only [one_mul] at h
    unfold l L
    rw [h]
    exact add_le_add_right (Real.rpow_le_rpow (norm_nonneg _) (hB j) p.pos.le) _
  have bg (j) : E (u j) + t ≤ |C| * L := by
    rw [← he]
    calc
      _ ≤ ∫ x, |C| * l (u j) x ∂domainMeasure Ω :=
        integral_mono (hi _) ((hl _).const_mul _) fun x =>
          (hb _).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (bl j) (abs_nonneg _)
  have bn (j) : -t ≤ E (u j) := by
    have h : 0 ≤ E (u j) + t := by rw [← he]; exact integral_nonneg fun _ => (hb _).1
    linarith
  obtain ⟨ψ,hψ,hψ'⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun j => E (u j))
    (isCoboundedUnder_ge_of_le _ (fun j => le_sub_iff_add_le.mpr (bg j)))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall bn))
  obtain ⟨a,ha⟩ := densityMeasures (Ω := Ω) (fun j => g (u (ψ j))) (fun _ => hi _)
    (fun _ _ => (hb _).1)
  obtain ⟨b,hb'⟩ := densityMeasures (Ω := Ω) (fun j => l (u (ψ j))) (fun _ => hl _)
    (fun _ _ => by unfold l; positivity)
  let R := max (|C| * L) L
  obtain ⟨φ,μ,ν,hφ,hμ,hν⟩ := extractMeasures ho.isCompact_closure a b R.toNNReal
    (fun j => ⟨by
      apply NNReal.coe_le_coe.mp
      rw [(ha j).2.1]
      exact ((he _).le.trans (bg _)).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal R)),
      (ha j).1⟩)
    (fun j => ⟨by
      apply NNReal.coe_le_coe.mp
      rw [(hb' j).2.1]
      exact (bl _).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal R)), (hb' j).1⟩)
  have hd := pointDensity Ω p hp f hf hq C hb (fun j => u (ψ (φ j))) v
    (hw.comp (hψ'.comp hφ.tendsto_atTop)) μ ν (fun x r _ hs h₁ h₂ =>
      ⟨converge hμ _ h₁ _ (fun i => (ha (φ i)).2.2 _ hs),
       converge hν _ h₂ _ (fun i => (hb' (φ i)).2.2 _ hs)⟩)
  have hm : (μ.mass : ℝ) = liminf (fun j => E (u j)) atTop + t := by
    apply tendsto_nhds_unique ((NNReal.continuous_coe.tendsto _).comp hμ.2.2.1)
    apply ((hψ.comp hφ.tendsto_atTop).add_const t).congr
    intro i
    exact ((ha (φ i)).2.1.trans (he _)).symm
  have h := integrate μ (hi v) (fun _ => (hb _).1) hd
  rw [hm, show (∫ x, g v x ∂domainMeasure Ω) = E v + t from he v] at h
  exact le_of_add_le_add_right h

end Sufficiency
open private growth_integral from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral

theorem quasiconvex_sufficient : Specs.quasiconvex_sufficient := by
  intro m n _ _ Ω ho p hp f hf hq C hb u v hw
  let : IsFiniteMeasure (domainMeasure Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ho.measure_lt_top⟩
  obtain ⟨hq',hg⟩ := Sufficiency.shift hp hf hq hb
  refine Sufficiency.lower ho hp (f := fun A => f A + C) (hf.add continuous_const)
    hq' hg u v hw (fun w => ∫ x, f (gradient Ω m p w x) ∂domainMeasure Ω)
    (∫ _ : Domain n, C ∂domainMeasure Ω) ?_
  intro w
  let Y := gradient Ω m p w
  have hgi : Integrable (fun x => f (Y x) + C) (domainMeasure Ω) := by
    apply (growth_integral hp (2*C) (μ := domainMeasure Ω) (m := m) (d := n) Y).1.mono
      ((hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)).add aestronglyMeasurable_const)
    exact ae_of_all _ fun x => by
      change ‖f (Y x) + C‖ ≤ ‖2*C * (1 + ‖Y x‖ ^ p.real)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg _).1]
      exact (hg _).2.trans (le_abs_self _)
  have hi : Integrable (fun x => f (Y x)) (domainMeasure Ω) := by
    exact (hgi.sub (integrable_const C)).congr (ae_of_all _ fun x => add_sub_cancel_right (f (Y x)) C)
  exact integral_add hi (integrable_const C)

end FourVolumeAnalysis.AN17

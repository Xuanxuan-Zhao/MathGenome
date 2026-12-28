import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.TightMinimizing
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.TightCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MassEquation
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter VariationalNotes.Sobolev Metric
open scoped Topology ENNReal RealInnerProductSpace
namespace FourVolumeAnalysis.AN17.D03_05
open MassEnergy.Spec AnnularPartition
open WholeSobolev (scalar)
open private power_eq from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BindingBounds
open private square from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_03
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {d : ℕ} [NeZero d] {p m : ℝ}

omit [NeZero d] in
private lemma recenter (u v : Space d) (y : Domain d) (R : ℝ)
    (h : ∀ᵐ x ∂volume, valFn v x = valFn u (x + y)) :
    (∫ x in ball 0 R, density v x) = ∫ x in ball y R, density u x := by
  have hs : (fun x => x + y) ⁻¹' ball y R = ball 0 R := by
    ext x
    simp [mem_ball, dist_eq_norm]
  have ht := (measurePreserving_add_right volume y).setIntegral_preimage_emb
    (MeasurableEquiv.addRight y).measurableEmbedding (density u) (ball y R)
  rw [hs] at ht
  refine Eq.trans ?_ ht
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [h] with x hx
  intro _
  simp only [density, hx]

private lemma tails (v : ℕ → Space d) (hv : ∀ j, MassValue (v j) = m)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ j in atTop, m - δ < ∫ x in ball 0 R, density (v j) x)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop,
      eLpNorm (valFn (v j)) 2 (volume.restrict (ball 0 R)ᶜ) < ε := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨R,hR,h⟩ := ht (r ^ 2) (by positivity)
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with j hj
  have hs := integral_add_compl (measurableSet_ball (x := (0 : Domain d)) (ε := R))
    (density_integrable (v j))
  have he : (∫ x, density (v j) x) = m := (square (valFn (v j))).symm.trans (hv j)
  have hf := Lp.memLp (valFn (v j))
  simp only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
    show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal]] at hf
  apply lt_of_le_of_lt _ hr'
  rw [(hf.restrict _).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hr0.le,?_⟩
  simp only [Real.rpow_two]
  change (∫ x in (ball 0 R)ᶜ, density (v j) x) ≤ _
  linarith

private lemma powerLimit (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (a : ℕ → Space d) (u : Space d)
    (ht : Tendsto (fun j => eLpNorm (scalar d (a j - u)) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖valFn (a j) x‖ ^ p) atTop (𝓝 (∫ x, ‖valFn u x‖ ^ p)) := by
  have pp : 0 < p := by linarith [hp.1]
  obtain ⟨_,_,hb⟩ := WholeSobolev.embedding d (Nat.pos_of_ne_zero (NeZero.ne d)) _
    (BindingBounds.admissible hp)
  let H (v : Space d) := (hb v).1
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) (BindingBounds.admissible hp).1⟩
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => ⇑(scalar d (a j)))
    (fun j => H (a j)) _ (H u) (fi := atTop)).mpr (by
      refine ht.congr fun j => ?_
      rw [map_sub]
      apply eLpNorm_congr_ae
      simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
        using Lp.coeFn_sub (scalar d (a j)) (scalar d u))
  have hn := hl.norm.rpow_const (p := p) (Or.inr pp.le)
  simpa only [Lp.norm_toLp, power_eq pp _ (H _), valFn] using hn

private lemma distanceLimit {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2) {α : Type} [MeasurableSpace α] {μ : Measure α}
    (G : X →L[ℝ] Lp E q μ) (a : ℕ → X) (u : X) (L : ℝ)
    (hw : ∀ f : X →L[ℝ] ℝ, Tendsto (fun j => f (a j)) atTop (𝓝 (f u)))
    (hn : Tendsto (fun j => ‖G (a j)‖ ^ 2) atTop (𝓝 L)) :
    Tendsto (fun j => ‖G (a j) - G u‖ ^ 2) atTop (𝓝 (L - ‖G u‖ ^ 2)) := by
  subst q
  have hi : Tendsto (fun j => ⟪G u, G (a j)⟫) atTop (𝓝 ⟪G u, G u⟫) :=
    hw ((innerSL ℝ (G u)).comp G)
  rw [real_inner_self_eq_norm_sq] at hi
  have ht := (hn.sub (hi.const_mul 2)).add_const (‖G u‖ ^ 2)
  rw [show L - 2 * ‖G u‖ ^ 2 + ‖G u‖ ^ 2 = L - ‖G u‖ ^ 2 by ring] at ht
  exact ht.congr fun j => by rw [norm_sub_sq_real, real_inner_comm]

private lemma upgrade (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m)
    (a : ℕ → Space d) (u : Space d) (hu : MassValue u = m)
    (he : Tendsto (fun j => (EnergyValue p hp (a j) : EReal)) atTop (𝓝 (InfimumValue p hp m)))
    (hw : Tendsto (fun j => toWeakSpace ℝ _ (a j)) atTop (𝓝 (toWeakSpace ℝ _ u)))
    (hv : Tendsto (fun j => valFn (a j)) atTop (𝓝 (valFn u)))
    (ht : Tendsto (fun j => eLpNorm (scalar d (a j - u)) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 u) ∧ (EnergyValue p hp u : EReal) = InfimumValue p hp m := by
  obtain ⟨I,hI⟩ : ∃ I : ℝ, InfimumValue p hp m = ↑I := ⟨_,D03_04.scaling_real hp hm⟩
  have hi : I ≤ EnergyValue p hp u := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hI]
    exact sInf_le ⟨u,hu,rfl⟩
  rw [hI, EReal.tendsto_coe] at he
  let P := (∫ x, ‖valFn u x‖ ^ p) / p
  have hn : Tendsto (fun j => ‖gradFn (a j)‖ ^ 2) atTop (𝓝 (2 * (I + P))) := by
    refine ((he.add ((powerLimit hp a u ht).div_const p)).const_mul 2).congr fun j => ?_
    simp only [EnergyValue, valFn, gradFn, sub_add_cancel]
    ring
  have hd := distanceLimit (by norm_num [Exponent.two, Exponent.ennreal])
    (gradient ⊤ 1 Exponent.two) a u _ ((weakTendsto_iff a u).mp hw) hn
  have hnon := ge_of_tendsto hd (Eventually.of_forall fun j => sq_nonneg _)
  change I ≤ ‖gradFn u‖ ^ 2 / 2 - P at hi
  change 0 ≤ 2 * (I + P) - ‖gradFn u‖ ^ 2 at hnon
  have hz : 2 * (I + P) - ‖gradFn u‖ ^ 2 = 0 := by linarith
  refine ⟨?_,?_⟩
  · change Tendsto (fun j => ‖gradFn (a j) - gradFn u‖ ^ 2) atTop
      (𝓝 (2 * (I + P) - ‖gradFn u‖ ^ 2)) at hd
    rw [hz] at hd
    have hs := (((tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2).add hd).sqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_zero] at hs
    refine hs.congr fun j => ?_
    rw [Sobolev.norm_eq ⊤ Exponent.two, show Exponent.two.real = 2 from rfl,
      Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow, map_sub, map_sub]
  · rw [hI]
    apply congrArg (fun r : ℝ => (r : EReal))
    change ‖gradFn u‖ ^ 2 / 2 - P = I
    linarith

theorem compactness : Spec.Compactness := by
  intro d inst p hp m hm a ha he
  obtain ⟨φ,hφ,y,hy⟩ := TightMinimizing.tight_minimizing p hp m hm a ha he
  choose T hT using fun j => MassScaling.translation (-y j)
  let b := fun j => T j (a (φ j))
  have hval (j : ℕ) : ∀ᵐ x ∂volume, valFn (b j) x = valFn (a (φ j)) (x + y j) := by
    simpa only [sub_neg_eq_add] using (hT j (a (φ j))).1
  have hb (j : ℕ) : MassValue (b j) = m := (hT j (a (φ j))).2.2.1.trans (ha _)
  have hen : Tendsto (fun j => (EnergyValue p hp (b j) : EReal)) atTop
      (𝓝 (InfimumValue p hp m)) := by
    refine (he.comp hφ.tendsto_atTop).congr fun j => ?_
    exact congrArg (fun r : ℝ => (r : EReal)) ((hT j (a (φ j))).2.2.2.2.2 p hp).symm
  obtain ⟨C,hC⟩ := BindingBounds.bounded p hp m hm b hb hen
  have hbd := isBounded_iff_forall_norm_le.mpr
    (show ∃ C, ∀ x ∈ Set.range b, ‖x‖ ≤ C from ⟨C, Set.forall_mem_range.mpr hC⟩)
  have htail := tails b hb (by
    intro δ hδ
    obtain ⟨R,hR,h⟩ := hy δ hδ
    refine ⟨R,hR,?_⟩
    filter_upwards [h] with j hj
    rwa [recenter _ _ _ _ (hval j)])
  obtain ⟨k,hk,u,hw,hv,hu,ht⟩ := tightCompact hm hp b hbd hb htail
  obtain ⟨hs,hi⟩ := upgrade hp hm (b ∘ k) u hu (hen.comp hk.tendsto_atTop) hw hv ht
  exact ⟨φ ∘ k,hφ.comp hk,y ∘ k,b ∘ k,u,fun j => hval (k j),hs,hu,hi⟩

theorem attainment : Spec.Attainment := by
  intro d inst p hp m hm
  let S := {e : EReal | ∃ u : Space d, MassValue u = m ∧ e = (EnergyValue p hp u : EReal)}
  obtain ⟨w,hw⟩ := BindingBounds.competitors (d := d) m hm
  have hS : S.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨s,_,hs,hs'⟩ := exists_seq_tendsto_sInf hS (OrderBot.bddBelow _)
  choose a ha he using hs'
  have ht : Tendsto (fun j => (EnergyValue p hp (a j) : EReal)) atTop
      (𝓝 (InfimumValue p hp m)) := hs.congr he
  obtain ⟨_,_,_,_,u,_,_,hu,hi⟩ := compactness p hp m hm a ha ht
  exact ⟨u,hu,hi⟩

theorem equation : Spec.Equation := MassEquation.weakEquation

end FourVolumeAnalysis.AN17.D03_05

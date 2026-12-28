import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RectifiableOps
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.AbsolutelyContinuousContours
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.MonotoneReparameterization

noncomputable section
open Set D12Complex D12Complex.Stieltjes
open Specs.FourVolumeAnalysis.AN04.RectifiableOps
namespace FourVolumeAnalysis.AN04.RectifiableOps

theorem meshIntegral : meshIntegral_type := by
  intro γ hγ f hf
  have h := contourIntegral_hasIntegral γ hγ f hf
  refine ⟨fun I => ⟨fun hI => hasIntegral_unique γ.ordered hI h, ?_⟩,
    (γ.trace_compact.image_of_continuousOn hf.norm).isGreatest_sSup
      (γ.trace_nonempty.image _), contourIntegral_norm_le γ hγ f hf⟩
  rintro rfl
  exact h

theorem piecewiseFormula : piecewiseFormula_type := by
  intro γ f hf
  obtain ⟨hr, he⟩ := contourIntegral_piecewiseC1 γ f hf
  exact ⟨hr, he, he.trans (C1Partition.integral_eq_intervalIntegral γ.path γ.partition f hf)⟩

theorem reversal : reversal_type := by
  intro γ hγ
  let r := fun t => γ.a + γ.b - t
  have hc : ContinuousOn r (Icc γ.a γ.b) := (continuous_const.sub continuous_id).continuousOn
  have hm : AntitoneOn r (Icc γ.a γ.b) := fun _ _ _ _ h => sub_le_sub_left h _
  have maps : MapsTo r (Icc γ.a γ.b) (Icc γ.a γ.b) := by
    intro t ht
    dsimp [r]
    constructor <;> linarith [ht.1, ht.2]
  have hi : r '' Icc γ.a γ.b = Icc γ.a γ.b := by
    refine Subset.antisymm maps.image_subset ?_
    intro t ht
    exact ⟨r t, maps ht, sub_sub_cancel _ _⟩
  refine ⟨γ.reparameterize γ.ordered r hc hi, rfl, rfl, rfl, ?_, ?_⟩
  · change totalVariation (γ ∘ r) γ.a γ.b < ⊤
    rw [variation_antitone γ.ordered γ.ordered γ r hm hi]
    exact hγ
  · intro f hf
    exact (contour_antitone γ hγ f hf γ.ordered r hm hc hi).2.2

private theorem integral_congr_on {a b : ℝ} (hab : a ≤ b) {g k : ℝ → ℂ}
    (he : EqOn g k (Icc a b)) (f : ℂ → ℂ)
    (hc : ContinuousOn (f ∘ k) (Icc a b)) (hv : totalVariation k a b < ⊤) :
    integral a b (f ∘ g) g = integral a b (f ∘ k) k := by
  apply integral_eq_of_hasIntegral hab
  have h := hasIntegral_integral hab (f ∘ k) k hc hv
  intro ε hε
  obtain ⟨d, hd, hs⟩ := h ε hε
  refine ⟨d, hd, fun P hp t => ?_⟩
  have eq : taggedSum P t (f ∘ g) g = taggedSum P t (f ∘ k) k := by
    apply Finset.sum_congr rfl
    intro i _
    have mem (j : Fin (P.n+1)) : P.point j ∈ Icc a b :=
      (SingleVariableAnalysis.Riemann.endpoints P).2.2 _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp only [Function.comp_apply, he (mem i.succ), he (mem i.castSucc),
      he (SingleVariableAnalysis.Stieltjes.tag_mem_interval P t i)]
  dsimp only
  rw [eq]
  exact hs P hp t

private theorem variation_congr_on {a b : ℝ} (hab : a ≤ b) {g k : ℝ → ℂ}
    (he : EqOn g k (Icc a b)) : totalVariation g a b = totalVariation k a b := by
  rw [totalVariation_eq_eVariationOn g hab, totalVariation_eq_eVariationOn k hab,
    eVariationOn.congr he]

theorem concatenation : concatenation_type := by
  intro γ δ hg hd join
  let b := γ.b + (δ.b - δ.a)
  have hb : γ.b ≤ b := le_add_of_nonneg_right (sub_nonneg.mpr δ.ordered)
  let r : ℝ → ℝ := fun t => t - γ.b + δ.a
  have hc : ContinuousOn r (Icc γ.b b) :=
    ((continuous_id.sub continuous_const).add continuous_const).continuousOn
  have hm : MonotoneOn r (Icc γ.b b) := by
    intro x _ y _ h
    exact add_le_add_left (sub_le_sub_right h _) _
  have maps : MapsTo r (Icc γ.b b) (Icc δ.a δ.b) := by
    intro t ht
    change γ.b ≤ t ∧ t ≤ γ.b + (δ.b - δ.a) at ht
    dsimp [r]
    constructor <;> linarith
  have hi : r '' Icc γ.b b = Icc δ.a δ.b := by
    refine Subset.antisymm maps.image_subset ?_
    intro t ht
    refine ⟨t - δ.a + γ.b, ?_, ?_⟩
    · dsimp [b]
      constructor <;> linarith [ht.1, ht.2]
    · dsimp [r]
      ring
  let g := fun t => if t ≤ γ.b then γ t else δ (r t)
  have hl : EqOn g γ (Icc γ.a γ.b) := fun t ht => ite_eq_left ht.2
  have hr : EqOn g (δ ∘ r) (Icc γ.b b) := by
    intro t ht
    dsimp [g]
    split_ifs with h
    · have e := le_antisymm h ht.1
      subst t
      simpa only [r, sub_self, zero_add, ComplexPath.target, ComplexPath.source] using join
    · rfl
  have glue (u : ℝ → ℂ) (l : ContinuousOn u (Icc γ.a γ.b))
      (s : ContinuousOn u (Icc γ.b b)) : ContinuousOn u (Icc γ.a b) := by
    rw [← Icc_union_Icc_eq_Icc γ.ordered hb]
    exact l.union_of_isClosed s isClosed_Icc isClosed_Icc
  have cont := glue g (γ.continuousOn.congr hl) ((δ.continuousOn.comp hc maps).congr hr)
  have hv : totalVariation (δ ∘ r) γ.b b < ⊤ := by
    rw [variation_monotone δ.ordered hb δ r hm hi]
    exact hd
  have finite : totalVariation g γ.a b < ⊤ := by
    rw [← totalVariation_add γ.ordered hb, variation_congr_on γ.ordered hl,
      variation_congr_on hb hr]
    exact ENNReal.add_lt_top.mpr ⟨hg, hv⟩
  refine ⟨⟨γ.a, b, γ.ordered.trans hb, g, cont⟩, rfl, rfl, hl, hr, finite, ?_⟩
  intro f hf hk
  have cl : ContinuousOn (f ∘ γ) (Icc γ.a γ.b) :=
    hf.comp γ.continuousOn (fun x hx => ⟨x,hx,rfl⟩)
  have cd : ContinuousOn (f ∘ δ) (Icc δ.a δ.b) :=
    hk.comp δ.continuousOn (fun x hx => ⟨x,hx,rfl⟩)
  have cr : ContinuousOn (f ∘ (δ ∘ r)) (Icc γ.b b) := cd.comp hc maps
  have cg := glue (f ∘ g) (cl.congr (fun _ h => congrArg f (hl h)))
    (cr.congr (fun _ h => congrArg f (hr h)))
  change integral γ.a b (f ∘ g) g = _
  rw [integral_add_subinterval γ.ordered hb _ _ cg finite,
    integral_congr_on γ.ordered hl f cl hg, integral_congr_on hb hr f cr hv]
  exact congrArg (fun z => contourIntegral γ f + z)
    (integral_monotone δ.ordered hb (f ∘ δ) δ r cd hd hc hm hi)

end FourVolumeAnalysis.AN04.RectifiableOps

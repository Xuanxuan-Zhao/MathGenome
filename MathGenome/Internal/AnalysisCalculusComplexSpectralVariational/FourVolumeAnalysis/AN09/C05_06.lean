import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmLocal

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
namespace FourVolumeAnalysis.AN09
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pvmIntegral_same {S : Type*} [MeasurableSpace S]
    {E F : ProjectionValuedMeasure S H} (he : PVMSpec.samePVMValue E F)
    {f : S → ℂ} (hf : Measurable f) : pvmIntegral E f = pvmIntegral F f := by
  apply congrArg limitOperator
  funext n
  have hn := boundedMeasurable_truncation hf n
  obtain ⟨⟨a, ha⟩, hl⟩ := (boundedIntegral E).2 _ hn
  have ht := hl a ha
  have heq (b : SimpleFunc S ℂ) : E.simpleIntegral b = F.simpleIntegral b := by
    change (∑ c ∈ b.range, c • E (b ⁻¹' {c})) = ∑ c ∈ b.range, c • F (b ⁻¹' {c})
    exact Finset.sum_congr rfl fun c _ =>
      congrArg (fun T : H →L[ℂ] H => c • T) (he _ (b.measurable (measurableSet_singleton c)))
  simp_rw [heq] at ht
  exact tendsto_nhds_unique ht (((boundedIntegral F).2 _ hn).2 a ha)

private theorem integral_eq_iff_ae {E : ProjectionValuedMeasure ℂ H}
    (C : BoundedRealization E) (x : H) {f g : ℂ → ℂ}
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f)
    (hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g) :
    C.integral f x = C.integral g x ↔ f =ᵐ[C.measure x] g := by
  have hsq (a : ℝ) : a ^ 2 ≤ 0 ↔ a ^ 2 = 0 :=
    ⟨fun h => le_antisymm h (sq_nonneg a), Eq.le⟩
  have hz (y : H) : ENNReal.ofReal (‖y‖ ^ 2) = 0 ↔ y = 0 := by
    rw [ENNReal.ofReal_eq_zero, hsq]
    simp
  have h := bounded_sub hf hg
  rw [← sub_eq_zero, ← sub_apply, ← C.sub f g hf hg, ← hz,
    ← C.lintegral_norm_sq _ h x,
    lintegral_eq_zero_iff (f := fun s => ENNReal.ofReal (‖(f - g) s‖ ^ 2)) (ENNReal.measurable_ofReal.comp (h.1.norm.pow_const 2))]
  apply eventually_congr
  apply Eventually.of_forall
  intro z
  change ENNReal.ofReal (‖f z - g z‖ ^ 2) = 0 ↔ f z = g z
  rw [ENNReal.ofReal_eq_zero, hsq]
  simp [sub_eq_zero]

theorem pvmIntegral_eigenspace (E : ProjectionValuedMeasure ℂ H)
    (f : ℂ → ℂ) (hf : Measurable f) (w : ℂ) :
    {x : H | ∃ hx : x ∈ (pvmIntegral E f).domain, pvmIntegral E f ⟨x,hx⟩ = w • x} =
      Set.range (E {z | f z = w}) := by
  obtain ⟨⟨C⟩, hC⟩ := realizationLaws E
  obtain ⟨_, hi, he⟩ := hC C
  let B := {z | f z = w}
  have hb : MeasurableSet B := hf (measurableSet_singleton w)
  ext x
  have hfix : x ∈ Set.range (E B) ↔ ∀ᵐ z ∂C.measure x, f z = w := by
    have h := integral_eq_iff_ae C x (bounded_indicator B hb (bounded_const 1)) (bounded_const 1)
    rw [hi _ (bounded_indicator B hb (bounded_const 1)), integral_indicator_one E B hb,
      C.one, one_apply_eq_self] at h
    refine Iff.trans (b := E B x = x) ?_ (h.trans ?_)
    · constructor
      · rintro ⟨y, rfl⟩
        change (E B * E B) y = _
        rw [E.inter B B hb hb, Set.inter_self]
      · exact fun hx => ⟨x, hx⟩
    · apply eventually_congr
      apply Eventually.of_forall
      intro z
      by_cases hz : f z = w <;> simp [B, hz]
  rw [Set.mem_ofPred_eq, hfix]
  change (∃ hx : x ∈ (PVMSpec.pvmIntegralValue E f).domain,
    PVMSpec.pvmIntegralValue E f ⟨x,hx⟩ = w • x) ↔ _
  rw [← he f hf]
  let T := measurableIntegral C f
  have hg : (∃ hx : x ∈ T.domain, T ⟨x,hx⟩ = w • x) ↔ (x,w • x) ∈ T.graph := by
    rw [T.mem_graph_iff]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨x,hx⟩, rfl, h⟩
    · rintro ⟨⟨y,hy⟩, e, h⟩
      change y = x at e
      subst y
      exact ⟨hy, h⟩
  rw [hg]
  unfold T measurableIntegral
  rw [mem_limitOperator_graph_iff_localized _ _ (C.cutoff_tendsto hf) (C.cutoff_left hf)]
  have hn (n : ℕ) := integral_eq_iff_ae C x (boundedMeasurable_truncation hf n)
    ((boundedMeasurable_cutoffIndicator hf n).smul w)
  simp only [C.smul w _ (boundedMeasurable_cutoffIndicator hf _),
    smul_apply] at hn
  simp_rw [map_smul, hn]
  unfold EventuallyEq
  rw [← ae_all_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro z
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_ge ‖f z‖
    simpa [truncation, cutoffIndicator, hn] using h n
  · intro h n
    by_cases hz : ‖f z‖ ≤ (n : ℝ) <;> simp [truncation, cutoffIndicator, hz]
    exact h

theorem normalCalculusComposition : CompositionSpec.composition.{u} := by
  intro H _ _ _ N h f hf
  let E := normalSpectralMeasure N h
  let T := normalCalculus N h f
  let F := pvmImage E f hf
  have him := (pvmImageLaws E f hf).2.2.1
  have hid : PVMSpec.pvmIntegralValue F id = T := (him id measurable_id).1
  have ht : SymmetricSpec.normal T := hid ▸ (coordinateIntegralNormal F).1
  obtain ⟨_, _, hu, hs, _⟩ := normalSpectralRepresentation T ht
  have he := hu F hid
  refine ⟨ht, he, ?_, ?_, pvmIntegral_eigenspace E f hf⟩
  · intro g hg
    have hcomp : NormalSpectralSpec.calculusValue T ht g =
        NormalSpectralSpec.calculusValue N h (g ∘ f) :=
      (pvmIntegral_same he hg).trans (him g hg).1
    refine ⟨hcomp, ?_⟩
    rw [hcomp]
    exact (truncationLaws E _ (hg.comp hf)).1
  · rw [← hs]
    ext w
    have ball (ε : ℝ) : NormalSpectralSpec.measureValue T ht (Metric.ball w ε) =
        E {z | ‖f z - w‖ < ε} := by
      rw [he _ Metric.isOpen_ball.measurableSet]
      change E (f ⁻¹' Metric.ball w ε) = _
      congr 1
      ext z
      simp [Metric.mem_ball, dist_eq_norm]
    constructor
    · intro hw ε hε
      rw [← ball]
      exact hw _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    · intro hw U hU hwu hz
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU w hwu
      apply hw ε hε
      rw [← ball, ← Set.inter_eq_left.mpr hsub,
        ← ProjectionValuedMeasure.inter _ _ _ Metric.isOpen_ball.measurableSet hU.measurableSet,
        hz, mul_zero]

theorem normalCalculusReal : CompositionSpec.realRestriction.{u} := by
  intro H _ _ _ N h ha
  obtain ⟨_, F, he, _⟩ := (normalSpectralRepresentation N h).2.2.2.2 ha
  have hsame : PVMSpec.samePVMValue (normalSpectralMeasure N h)
      (pvmImage F Complex.ofReal Complex.measurable_ofReal) := fun B hB => (he B hB).symm
  have hcomp (g : ℂ → ℂ) (hg : Measurable g) :
      normalCalculus N h g = pvmIntegral F (g ∘ Complex.ofReal) :=
    (pvmIntegral_same hsame hg).trans
      ((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 g hg).1
  exact ⟨F, he, hcomp, fun f hf =>
    ⟨hcomp _ (hf.comp Complex.measurable_re), (truncationLaws F f hf).1⟩⟩

theorem normalCalculusContinuous : CompositionSpec.continuousAgreement.{u} := by
  intro H _ _ _ A h Φ hi hc f hf F hF
  let E := normalSpectralMeasure (A.toPMap ⊤) h
  change pvmIntegral E f = _
  cases subsingleton_or_nontrivial H with
  | inl hsub =>
    have he : pvmIntegral E f = pvmIntegral E (fun _ => 1) := by
      apply congrArg limitOperator
      funext n
      exact Subsingleton.elim _ _
    rw [he, pvmIntegral_bounded E _ (bounded_const 1)]
    exact congrArg (fun L : H →L[ℂ] H => L.toPMap ⊤) (Subsingleton.elim _ _)
  | inr hnon =>
    have hn : IsStarNormal A := by
      rw [← hc]
      constructor
      rw [← map_star]
      exact (Commute.all _ _).map Φ
    obtain ⟨G, _, _, hg, _, hcalc, _⟩ := projectionValuedSpectralTheorem A hn
    let i : spectrum ℂ A → ℂ := Subtype.val
    have mi : Measurable i := measurable_subtype_coe
    have him := (pvmImageLaws G i mi).2.2.1
    have hb (g : C(spectrum ℂ A, ℂ)) :
        ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g :=
      ⟨g.continuous.measurable, ‖g‖, g.norm_coe_le_norm⟩
    have hid : PVMSpec.pvmIntegralValue (pvmImage G i mi) id = A.toPMap ⊤ := by
      refine (him id measurable_id).1.trans ?_
      change pvmIntegral G i = _
      rw [pvmIntegral_bounded G i (hb ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)))]
      exact congrArg (fun L : H →L[ℂ] H => L.toPMap ⊤) hg
    have he := (normalSpectralRepresentation _ h).2.2.1 _ hid
    refine (pvmIntegral_same he hf).trans (((him f hf).1).trans ?_)
    change pvmIntegral G (f ∘ i) = _
    rw [show f ∘ i = ⇑F from funext fun z => (hF z).symm,
      pvmIntegral_bounded G _ (hb F), hcalc Φ hi hc F]

end FourVolumeAnalysis.AN09

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Fields
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.CaratheodoryIntegrands

noncomputable section
open MeasureTheory Filter VariationalNotes.Sobolev.CaratheodorySpecs
open scoped ENNReal Topology

namespace FourVolumeAnalysis.AN17

private theorem simple_substitution {Ω E : Type*} [MeasurableSpace Ω] [Nonempty E]
    {μ : Measure Ω} {H : Ω → E → ℝ} (h : ∀ z, AEMeasurable (fun x => H x z) μ)
    (y : SimpleFunc Ω E) : AEMeasurable (fun x => H x (y x)) μ := by
  classical
  induction y using SimpleFunc.induction' with
  | const c => exact h c
  | @pcw f g s hs hf hg =>
    refine ((hf.indicator hs).add (hg.indicator hs.compl)).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hx]

private theorem ae_substitution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    {μ : Measure Ω} {H : Ω → E → ℝ} (h : ∀ z, AEMeasurable (fun x => H x z) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (H x)) {y : Ω → E} (hy : AEMeasurable y μ) :
    AEMeasurable (fun x => H x (y x)) μ := by
  let a : E := Classical.ofNonempty
  let z := SimpleFunc.approxOn (hy.mk y) hy.measurable_mk Set.univ a (Set.mem_univ a)
  apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => simple_substitution h (z n))
  filter_upwards [hc, hy.ae_eq_mk] with x hx he
  rw [he]
  exact hx.continuousAt.tendsto.comp
    (SimpleFunc.tendsto_approxOn hy.measurable_mk (Set.mem_univ a) (by simp))

theorem substitution :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {u : Ω → State m} {A : Ω → Gradient m d},
    IsCaratheodory μ F → AEMeasurable u μ → AEMeasurable A μ →
    AEMeasurable (fun x => F x (u x) (A x)) μ := by
  intro Ω _ μ m d F u A hF hu hA
  exact ae_substitution (H := fun x (z : State m × Gradient m d) => F x z.1 z.2)
    (fun z => hF.1 z.1 z.2) hF.2 (hu.prodMk hA)

theorem substitution_congr :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F G : Integrand Ω m d} {u v : Ω → State m} {A B : Ω → Gradient m d},
    F =ᵐ[μ] G → u =ᵐ[μ] v → A =ᵐ[μ] B →
    let f := fun x => F x (u x) (A x)
    let g := fun x => G x (v x) (B x)
    f =ᵐ[μ] g ∧ (NegativePartIntegrable μ f ↔ NegativePartIntegrable μ g) ∧
      extendedIntegral μ f = extendedIntegral μ g := by
  intro Ω _ μ m d F G u v A B hF hu hA f g
  have he : f =ᵐ[μ] g := by
    filter_upwards [hF, hu, hA] with x hx hy hz
    simp only [f, g, hx, hy, hz]
  exact ⟨he, VariationalNotes.Sobolev.negativePartIntegrable_congr_ae he,
    VariationalNotes.Sobolev.extendedIntegral_congr_ae he⟩

theorem fieldEnergy_wellDefined :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {g : Ω → ℝ} {p : ℝ},
    IsCaratheodory μ F → Integrable g μ → (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    ∀ (u : StateLp μ p m) (A : GradientLp μ p m d),
    let f := fun x => F x (u x) (A x)
    AEMeasurable f μ ∧ NegativePartIntegrable μ f ∧
      (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ∞ ∧ fieldEnergy μ F u A ≠ ⊥ := by
  intro Ω _ μ m d F g p hF hg hl u A f
  have hf : AEMeasurable f μ := substitution hF
    (Lp.aestronglyMeasurable u).aemeasurable (Lp.aestronglyMeasurable A).aemeasurable
  have hn := VariationalNotes.Sobolev.negativePartIntegrable_of_lower_bound hf hg
    (hl.mono fun x hx => hx (u x) (A x))
  exact ⟨hf, hn, (VariationalNotes.Sobolev.negativePartIntegrable_iff hf).mp hn,
    VariationalNotes.Sobolev.extendedIntegral_ne_bot hf hn⟩

end FourVolumeAnalysis.AN17

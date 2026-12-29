import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetFilter

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16.FiberHilbert
variable {m n : ℕ}

-- The measurable frame is assembled from local orthonormal frames.
def Expected.frames : Prop :=
  (∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ W : Plane d n,
    ∃ (e : ∀ V : Plane d n, E (n-d) ≃ₗᵢ[ℝ] planeOffset V)
      (T : (Plane d n × E (n-d)) ≃ᵐ planeBundle d n),
      (∀ V x, T (V,x) = ⟨(V,(e V x).val),(e V x).property⟩) ∧
      MeasurePreserving T ((planeProbability W).prod volume) (planeBundleMeasure W)) ∧
  (∀ n : ℕ, 2 ≤ n →
    ∃ (e : ∀ v : Direction n, E (n-1) ≃ₗᵢ[ℝ] perp v)
      (T : (Direction n × E (n-1)) ≃ᵐ lineBundle n),
      (∀ v x, T (v,x) = ⟨(v,(e v x).val),(e v x).property⟩) ∧
      MeasurePreserving T ((surfaceMeasure n).prod volume) (lineBundleMeasure n)) ∧
  (∀ n : ℕ, 2 ≤ n →
    ∃ (e : E 1 ≃ₗᵢ[ℝ] ℝ) (T : (Direction n × E 1) ≃ᵐ (Direction n × ℝ)),
      (∀ v x, T (v,x) = (v,e x)) ∧
      MeasurePreserving T ((surfaceMeasure n).prod volume) ((surfaceMeasure n).prod offsetVolume))

def energy (q : ℝ) (f : E m → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, offsetDensity m q ‖x‖ * ‖f x‖ₑ ^ 2

def Expected.inversion : Prop :=
  ∀ {m : ℕ} (q : ℝ) (f : E m → ℂ), Measurable f →
    (energy q f < ⊤ ↔ ∃ u : SobolevSpace m q, isSobolevRepresentative q u.val f) ∧
    ∀ u : SobolevSpace m q, isSobolevRepresentative q u.val f →
      energy q f = ‖sobolevNorm u‖ₑ ^ 2 ∧
      ∀ v : SobolevSpace m q, isSobolevRepresentative q v.val f → v = u

-- Sections in measurable Fourier coordinates, with equality a.e. on the base.
-- This works for arbitrary spectra, in particular f = Fourier(g) and
-- f = |ξ|^a Fourier(g) for Schwartz g whenever the displayed integral is finite.
def Expected.sections : Prop :=
  ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {m : ℕ}
    (μ : Measure A) [SFinite μ] (ν : Measure B) (r : B → ℝ)
    (T : (A × E m) ≃ᵐ B), MeasurePreserving T (μ.prod volume) ν →
    (∀ p, r (T p) = ‖p.2‖) → ∀ q : ℝ,
    let dataMeasure := ν.withDensity fun b => offsetDensity m q (r b)
    CompleteSpace (Lp ℂ 2 dataMeasure) ∧
    ∀ F : B → ℂ, Measurable F →
      let f := fun a x => F (T (a,x))
      (MemLp F 2 dataMeasure ↔ (∫⁻ a, energy q (f a) ∂μ) < ⊤) ∧
      (∀ h : MemLp F 2 dataMeasure, ‖h.toLp F‖ₑ ^ 2 = ∫⁻ a, energy q (f a) ∂μ) ∧
      (MemLp F 2 dataMeasure ↔ ∃ u : A → SobolevSpace m q,
        (∀ᵐ a ∂μ, isSobolevRepresentative q (u a).val (f a)) ∧
        (∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ) < ⊤) ∧
      ∀ G : B → ℂ, Measurable G →
        (F =ᵐ[dataMeasure] G ↔ ∀ᵐ a ∂μ, f a =ᵐ[volume] fun x => G (T (a,x)))

def Expected.reflection : Prop :=
  (∀ n : ℕ, ∀ [NeZero n], ∀ q : ℝ, ∀ g : RadonSobolev n q,
    ⇑(radonReflection n q g) =ᵐ[radonSobolevMeasure n q] g ∘ signedReflection) ∧
  ∀ {m : ℕ} (q : ℝ) (u : SobolevSpace m q) (f : E m → ℂ),
    isSobolevRepresentative q u.val f →
    ∃ v : SobolevSpace m q, isSobolevRepresentative q v.val (fun x => f (-x)) ∧
      ∀ φ ψ : SchwartzTests m, (∀ x, ψ x = φ (-x)) → v.val φ = u.val ψ

def Expected.filters : Prop :=
  ∀ {m : ℕ} (q a : ℝ) (g : SchwartzTests m), (0 ≤ a ∨ 0 < m) →
    let f := OffsetFilter.Expected.weighted a (fourier g)
    energy q f < ⊤ →
    ∃ u : SobolevSpace m q, isSobolevRepresentative q u.val f ∧
      energy q f = ‖sobolevNorm u‖ₑ ^ 2 ∧
      ∃ w : Tempered m, P102.Specs.U3.TemperedFourier.Induces w g ∧
        OffsetFilter.Expected.absD a w u.val
/-- A section is measurable in Fourier coordinates when it has a jointly
measurable representative. The relation below identifies the two spaces
modulo their respective null sets. -/
def represents {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {q : ℝ} (T : (A × E m) ≃ᵐ B)
    (g : Lp ℂ 2 ν) (u : A → SobolevSpace m q) : Prop :=
  ∃ F : B → ℂ, Measurable F ∧ ⇑g =ᵐ[ν] F ∧
    ∀ᵐ a ∂μ, isSobolevRepresentative q (u a).val (fun x => F (T (a,x)))

def Expected.identification : Prop := ∀ {m : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (ν : Measure B) (r : B → ℝ)
    (T : (A × E m) ≃ᵐ B) (hT : MeasurePreserving T (μ.prod volume) ν)
    (hr : ∀ p, r (T p) = ‖p.2‖) (q : ℝ),
    let D := ν.withDensity fun b => offsetDensity m q (r b)
    (∀ g : Lp ℂ 2 D, ∃ u : A → SobolevSpace m q, represents (μ := μ) T g u) ∧
    (∀ u : A → SobolevSpace m q,
      (∃ g : Lp ℂ 2 D, represents (μ := μ) T g u) ↔
        (∃ F : B → ℂ, Measurable F ∧ ∀ᵐ a ∂μ,
          isSobolevRepresentative q (u a).val (fun x => F (T (a,x)))) ∧
        (∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ) < ⊤) ∧
    ∀ (g : Lp ℂ 2 D) (u : A → SobolevSpace m q), represents (μ := μ) T g u →
      ‖g‖ₑ ^ 2 = (∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ) ∧
      ∀ (h : Lp ℂ 2 D) (v : A → SobolevSpace m q), represents (μ := μ) T h v →
        (g = h ↔ u =ᵐ[μ] v)

-- a = 0 is the unfiltered Schwartz section.
def Expected.schwartzNorm : Prop :=
  ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {m : ℕ}
    (μ : Measure A) [SFinite μ] (ν : Measure B) (r : B → ℝ)
    (T : (A × E m) ≃ᵐ B), MeasurePreserving T (μ.prod volume) ν →
    (∀ p, r (T p) = ‖p.2‖) → ∀ (q a : ℝ) (g : A → SchwartzTests m),
    Measurable (fun p : A × E m => g p.1 p.2) →
    let f := fun v => OffsetFilter.Expected.weighted a (fourier (g v))
    let D := ν.withDensity fun b => offsetDensity m q (r b)
    (∫⁻ v, energy q (f v) ∂μ) < ⊤ →
    ∃ z : Lp ℂ 2 D, (⇑z =ᵐ[D] fun b => f (T.symm b).1 (T.symm b).2) ∧
      ‖z‖ₑ ^ 2 = ∫⁻ v, energy q (f v) ∂μ

end JointExpansions.AN16.FiberHilbert

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SpectralCompletion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_04

noncomputable section
open MeasureTheory JointExpansions.AN19 Specs.JointExpansions.AN13
open scoped ContDiff
namespace JointExpansions.AN16.Funk

def mult (l : ℕ) : ℂ := Complex.ofReal ((legendre l).eval 0)

def evenSector (s : ℝ) (u : SpectralSpace s) : Prop :=
  ∀ l, Odd l → spectralCoeff s l u = 0

def diagonal (s : ℝ) (F : SpectralSpace s →L[ℂ] SpectralSpace (s+1/2))
    (u : SpectralSpace s) : Prop :=
  ∀ l, spectralCoeff (s+1/2) l (F u) = mult l • spectralCoeff s l u

def Expected.inverse : Prop :=
  ∀ s : ℝ, ∃ (F : SpectralSpace s →L[ℂ] SpectralSpace (s+1/2))
    (D : SpectralSpace (s+1/2) →L[ℂ] SpectralSpace s),
    (∀ u, diagonal s F u) ∧
    (∀ G : SpectralSpace s →L[ℂ] SpectralSpace (s+1/2),
      (∀ u, Set.Finite {l | spectralCoeff s l u ≠ 0} → diagonal s G u) → G = F) ∧
    (∀ u, F u = 0 ↔ ∀ l, Even l → spectralCoeff s l u = 0) ∧
    (∀ g, (∃ u, F u = g) ↔ evenSector (s+1/2) g) ∧
    (∀ g l, spectralCoeff s l (D g) = (mult l)⁻¹ • spectralCoeff (s+1/2) l g) ∧
    (∀ g, evenSector s (D g) ∧ (evenSector (s+1/2) g → F (D g) = g) ∧
      HasSum (fun l => lp.single (E := fun j => harmonicL2 j) 2 l
        ((Real.sqrt (spectralWeight s l) : ℂ) • ((mult l)⁻¹ • spectralCoeff (s+1/2) l g))) (D g)) ∧
    (∀ u, evenSector s u → D (F u) = u) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u, evenSector s u →
      c * ‖u‖ ≤ ‖F u‖ ∧ ‖F u‖ ≤ C * ‖u‖

abbrev Blocks := ∀ l, harmonicL2 l
def rapid (v : Blocks) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ)+1)^N * ‖v l‖ ≤ C
def smooth (f : S → ℂ) : Prop := ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ

def expansion (v : Blocks) (F : S → ℂ) : Prop :=
  ∃ f : ℕ → S → ℂ, (∀ l, f l ∈ sphericalHarmonics l) ∧
    (∀ l, ⇑(v l).val =ᵐ[sphereAreaProb] f l) ∧
    (∀ x, HasSum (fun l => f l x) (F x)) ∧
    ∀ (d : ℕ) (q : E d → E 3) (U : Set (E d)), IsOpen U →
      ContDiffOn ℝ ∞ q U → (∀ x ∈ U, q x ≠ 0) →
      ∀ k : ℕ, (∀ K ⊆ U, IsCompact K → ∃ b : ℕ → ℝ, Summable b ∧
        ∀ l x, x ∈ K → ‖iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x‖ ≤ b l) ∧
        ∀ x ∈ U, HasSum (fun l => iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x)
          (iteratedFDeriv ℝ k (radialExtension F ∘ q) x)

def Expected.smoothInverse : Prop :=
  (∀ v : Blocks, rapid v → rapid (fun l => mult l • v l) ∧ rapid (fun l => (mult l)⁻¹ • v l)) ∧
  ∀ g : S → ℂ, smooth g →
    smooth (average g) ∧ (∀ x, average g (sphereAntipode x) = average g x) ∧
    (average g = 0 ↔ ∀ x, g (sphereAntipode x) = -g x) ∧
    ((∃ f, smooth f ∧ average f = g) ↔ ∀ x, g (sphereAntipode x) = g x) ∧
    ∃ (v : Blocks) (f : S → ℂ), rapid v ∧ expansion v g ∧
      smooth f ∧ (∀ x, f (sphereAntipode x) = f x) ∧
      expansion (fun l => (mult l)⁻¹ • v l) f ∧
      (∀ x, average f x = (g x + g (sphereAntipode x)) / 2)

def Expected.spectralAction : Prop :=
  (∀ (t : Finset ℕ) (f : ℕ → S → ℂ), (∀ l ∈ t, f l ∈ sphericalHarmonics l) →
    ∀ z, average (fun x => ∑ l ∈ t, f l x) z = ∑ l ∈ t, mult l * f l z) ∧
  ∀ (s : ℝ) (F : SpectralSpace s →L[ℂ] SpectralSpace (s+1/2)),
    (∀ u, diagonal s F u) → ∀ u,
    HasSum (fun l => lp.single (E := fun j => harmonicL2 j) 2 l
      ((Real.sqrt (spectralWeight (s+1/2) l) : ℂ) • (mult l • spectralCoeff s l u))) (F u)

end JointExpansions.AN16.Funk

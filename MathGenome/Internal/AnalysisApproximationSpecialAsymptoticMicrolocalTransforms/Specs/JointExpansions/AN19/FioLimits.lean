import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelPairing

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.FioLimits

variable {n m l N M : ℕ} {U : Opens (E n)} {V : Opens (E m)} {W : Opens (E l)}

structure Patch (U : Opens (E n)) (V : Opens (E m)) (N : ℕ) where
  Ω : Set ((E n × E m) × E N)
  φ : (E n × E m) × E N → ℝ
  a : (E n × E m) × E N → ℂ
  order : ℝ
  K : RectangleTest U V →L[ℂ] ℂ
  rep : productPhaseKernel U V Ω φ order a K
  properSupport : ∃ X : Set (E n), ∃ Y : Set (E m),
    IsCompact X ∧ X ⊆ U ∧ IsCompact Y ∧ Y ⊆ V ∧
    tsupport a ⊆ (X ×ˢ Y) ×ˢ Set.univ
  legs : ∀ q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a,
    fderiv ℝ (fun x => φ ((x,q.1.2),q.2)) q.1.1 ≠ 0 ∧
    fderiv ℝ (fun y => φ ((q.1.1,y),q.2)) q.1.2 ≠ 0

def cut (P : Patch U V N) (χ : E N → ℂ) :=
  phaseCutoffKernel (if N = 0 then fun _ => 0 else P.φ) P.a χ

abbrev Op (U : Opens (E n)) (V : Opens (E m)) :=
  TestSpace V →ₗ[ℂ] TestSpace U

def Jets (j : ℕ) (A : ℝ) (u : TestSpace U) :=
  ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (⇑u) x‖ ≤ A

structure SmoothLimit (T : Op U V) (S : ℝ → Op U V) : Prop where
  support : ∃ X : Set (E n), IsCompact X ∧ X ⊆ U ∧ ∀ u,
    tsupport (T u) ⊆ X ∧ ∀ ε : ℝ, 0 < ε → tsupport (S ε u) ⊆ X
  bound : ∀ j, ∃ k, ∃ C : ℝ, 0 < C ∧ ∀ u A, 0 ≤ A → Jets k A u →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Jets j (C * A) (S ε u)
  limit : ∀ u j, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Jets j δ (S ε u - T u)

def pair (v u : TestSpace U) := ∫ x, v x * u x

structure Realizes (P : Patch U V N) (χ : E N → ℂ)
    (T : Op U V) (R : Op V U) (S : ℝ → Op U V) (D : ℝ → Op V U) : Prop where
  forward : SmoothLimit T S
  backward : SmoothLimit R D
  action : ∀ v u, pair v (T u) = phaseAction P.K u v
  transpose : ∀ v u, pair (R v) u = phaseAction P.K u v
  eval : ∀ ε : ℝ, 0 < ε → ∀ (u : TestSpace V) x,
    S ε u x = ∫ y, cut P χ ε (x,y) * u y
  evalT : ∀ ε : ℝ, 0 < ε → ∀ (v : TestSpace U) y,
    D ε v y = ∫ x, v x * cut P χ ε (x,y)

def SingleSpec : Prop :=
  ∀ {n m N : ℕ} {U : Opens (E n)} {V : Opens (E m)} (P : Patch U V N),
    ∃ T R, ∀ χ, FrequencyCutoff χ → ∃ S D, Realizes P χ T R S D

def CompositeSpec : Prop :=
  ∀ {n m l N M : ℕ} {U : Opens (E n)} {V : Opens (E m)} {W : Opens (E l)}
    {P : Patch U V N} {Q : Patch V W M} {χ ψ T R S D A B F G},
    Realizes P χ T R S D → Realizes Q ψ A B F G →
    ∃! K : RectangleTest U W →L[ℂ] ℂ, ∀ v u,
      K (productTest v u) = phaseAction P.K (A u) v ∧
      Tendsto (fun r : ℝ × ℝ => pair v (S r.1 (F r.2 u)))
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (K (productTest v u)))

def Expected.limits : Prop := SingleSpec ∧ CompositeSpec

end JointExpansions.AN19.FioLimits

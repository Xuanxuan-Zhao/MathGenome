import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace IndexGeometry.AN10.Torus

abbrev T (d : ℕ) := UnitAddTorus (Fin d)
abbrev Freq (d : ℕ) := Fin d → ℤ
abbrev haar (d : ℕ) : Measure (T d) := Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))

def project {d : ℕ} (x : Fin d → ℝ) : T d := fun i => x i

/-- Smoothness in the periodic variables. For compact parameter P take
E = C(P, S →L[ℂ] S), so the target norm controls every parameter at once. -/
def Smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : C(T d, E)) : Prop :=
  ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (project x))

namespace Specs

def density : Prop := ∀ d : ℕ,
  (Submodule.span ℂ (Set.range (mFourier (d := Fin d)))).topologicalClosure = ⊤

def scalar : Prop := ∀ d : ℕ,
  ∃ b : HilbertBasis (Freq d) ℂ (Lp ℂ 2 (haar d)),
    ⇑b = mFourierLp (d := Fin d) 2 ∧ ∀ f k, b.repr f k = mFourierCoeff f k

def unitary : Prop := ∀ (d : ℕ) (S : Type) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S],
  ∃ U : Lp S 2 (haar d) ≃ₗᵢ[ℂ] lp (fun _ : Freq d => S) 2,
    ∀ f k, U f k = mFourierCoeff f k

def rapid : Prop := ∀ (d : ℕ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : C(T d, E)), Smooth f →
  ∀ r : ℕ, Summable (fun k : Freq d => (1 + ‖k‖) ^ r * ‖mFourierCoeff f k‖)

def inversion : Prop := ∀ (d : ℕ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : C(T d, E)), Smooth f →
  HasSum (fun k : Freq d => (⟨fun x => mFourier k x • mFourierCoeff f k,
    by fun_prop⟩ : C(T d, E))) f

/-- Only derivatives in x are needed. P can in particular be the unit
sphere, including the zero-dimensional sphere, and E an operator space. -/
def parameters : Prop := ∀ (d : ℕ) (P : Type) [TopologicalSpace P] [CompactSpace P]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : C(T d × P, E)),
  (∀ p, ContDiff ℝ ∞ (fun x => a (project x, p))) →
  (∀ n : ℕ, Continuous (fun z : (Fin d → ℝ) × P =>
    iteratedFDeriv ℝ n (fun x => a (project x, z.2)) z.1)) →
  (∀ k p, mFourierCoeff a.curry k p = mFourierCoeff (fun x => a (x,p)) k) ∧
  (∀ r : ℕ, Summable (fun k : Freq d => (1 + ‖k‖)^r * ‖mFourierCoeff a.curry k‖)) ∧
  HasSum (fun k : Freq d => (⟨fun x => mFourier k x • mFourierCoeff a.curry k,
    by fun_prop⟩ : C(T d, C(P, E)))) a.curry

end Specs
end IndexGeometry.AN10.Torus

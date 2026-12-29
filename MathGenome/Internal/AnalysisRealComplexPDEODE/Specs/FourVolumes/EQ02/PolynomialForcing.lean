import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open Polynomial ContDiff
open scoped ContDiff
namespace FourVolumes.EQ02.Resonance

def smooth : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by exact (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))
  add_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).add hg
  smul_mem' a f hf := contDiff_const.mul (show ContDiff ℝ ∞ f from hf)

def D : Module.End ℂ smooth where
  toFun f := ⟨deriv f.val, (contDiff_infty_iff_deriv.mp (show ContDiff ℝ ∞ f.val from f.property)).2⟩
  map_add' f g := by
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hg : ContDiff ℝ ∞ g.val := g.property
    apply Subtype.ext
    funext x
    exact deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  map_smul' a f := by
    have hf : ContDiff ℝ ∞ f.val := f.property
    apply Subtype.ext
    funext x
    exact deriv_const_smul a (hf.differentiable (by simp) x)

def wave (z : ℂ) (f : ℝ → ℂ) (t : ℝ) := Complex.exp (z * t) * f t

def mode (z : ℂ) (P : ℂ[X]) := wave z (fun t => P.eval (t : ℂ))

abbrev op (R : ℂ[X]) := aeval (derivative (R := ℂ)) R

def actionSpec : Prop :=
  ∀ (L : ℂ[X]) (f : smooth),
    (aeval D L f).val = ∑ j ∈ L.support, L.coeff j • iteratedDeriv j f.val

def conjugationSpec : Prop :=
  ∀ (L : ℂ[X]), L.Monic → 1 ≤ L.natDegree → ∀ z : ℂ,
    ∃ R : ℂ[X], L.comp (X + C z) = X ^ L.rootMultiplicity z * R ∧ R.eval 0 ≠ 0 ∧
    ∀ f : smooth, ∃ g : smooth, g.val = wave z f.val ∧
      (aeval D L g).val = wave z (((D ^ L.rootMultiplicity z) (aeval D R f)).val)

def filtrationSpec : Prop :=
  ∀ (R : ℂ[X]), R.eval 0 ≠ 0 → ∀ d : ℕ,
    (∀ P : ℂ[X], P.degree ≤ d → (op R P).degree ≤ d) ∧
    ∀ P : ℂ[X], P.degree ≤ d → ∃! H : ℂ[X], H.degree ≤ d ∧ op R H = P

def forcingSpec : Prop :=
  ∀ (L : ℂ[X]), L.Monic → 1 ≤ L.natDegree → ∀ (z : ℂ) (P : ℂ[X]),
    ∃ (Q : ℂ[X]) (f : smooth), Q.degree ≤ P.degree ∧
      f.val = (fun t : ℝ => Complex.exp (z * t) * (t : ℂ) ^ L.rootMultiplicity z *
        Q.eval (t : ℂ)) ∧ (aeval D L f).val = mode z P

def homogeneousSpec : Prop :=
  ∀ (L : ℂ[X]), L.Monic → 1 ≤ L.natDegree → ∀ (z : ℂ) (j : ℕ), j < L.rootMultiplicity z →
    ∃ f : smooth, f.val = mode z (X ^ j) ∧ aeval D L f = 0

abbrev Index (L : ℂ[X]) := (z : ↥L.roots.toFinset) × Fin (L.rootMultiplicity z.val)

def independenceSpec : Prop :=
  ∀ (L : ℂ[X]), L.Monic → 1 ≤ L.natDegree → ∀ I : Set ℝ, (interior I).Nonempty →
    LinearIndependent ℂ (fun i : Index L => fun t : I => mode i.1.val (X ^ i.2.val) t.val)
end FourVolumes.EQ02.Resonance

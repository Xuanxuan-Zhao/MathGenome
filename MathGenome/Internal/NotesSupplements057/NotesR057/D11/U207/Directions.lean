import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U207.Directions
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U207.Derivative
import MathGenome.Internal.RealAnalysis.D11.Ch11.SmoothMollifier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open Specs.D11.Ch11.SmoothMollifier (iterDirectional)
open D11.Ch11.SmoothMollifier (iterDirectional_properties)
open D11.Ch11.ConvolutionBound (convolution)
open scoped ContDiff

namespace NotesR057.D11.U207

/-- R057-D11-207. Each successive kernel is again smooth with compact support. -/
theorem convolution_directions {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜]
    {g k : Point d → 𝕜} (hg : HasCompactSupport g)
    (hi : letI := lebesgueSpace_value d; Integrable g (lebesgue_value d))
    (hk : HasCompactSupport k) (hs : ContDiff ℝ ∞ k)
    (vs : List (Point d)) (x : Point d) :
    letI := lebesgueSpace_value d
    Integrable (fun y => g y * iterDirectional vs k (x - y)) (lebesgue_value d) ∧
    iterDirectional vs (convolution d g k) x =
      ∫ y, g y * iterDirectional vs k (x - y) ∂lebesgue_value d := by
  have step (ws : List (Point d)) :=
    convolution_derivative hg hi (iterDirectional_properties hs hk ws).2
      (iterDirectional_properties hs hk ws).1
  refine ⟨((step vs).2.2.2 x).1, ?_⟩
  suffices h : iterDirectional vs (convolution d g k) =
      convolution d g (iterDirectional vs k) from congrFun h x
  induction vs with
  | nil => rfl
  | cons v ws ih =>
    dsimp only [iterDirectional]
    rw [ih]
    funext z
    obtain ⟨_, hD, hd⟩ := (step ws).2.2.2 z
    rw [hd.fderiv]
    letI := lebesgueSpace_value d
    exact ContinuousLinearMap.integral_apply hD v

/-- R057-D11-207. The list head acts on the derivative indexed by the tail. -/
theorem iterDirectional_ofFn {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {f : Point d → 𝕜}
    (hf : ContDiff ℝ ∞ f) {j : ℕ} (v : Fin j → Point d) (x : Point d) :
    iterDirectional (List.ofFn v) f x = iteratedFDeriv ℝ j f x v := by
  induction j generalizing x with
  | zero => rfl
  | succ n ih =>
    have hd := (hf.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n)) x
    have he : iterDirectional (List.ofFn (Fin.tail v)) f =
        fun y => iteratedFDeriv ℝ n f y (Fin.tail v) := funext (ih (Fin.tail v))
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    change fderiv ℝ (iterDirectional (List.ofFn (Fin.tail v)) f) x (v 0) = _
    rw [he]

end NotesR057.D11.U207

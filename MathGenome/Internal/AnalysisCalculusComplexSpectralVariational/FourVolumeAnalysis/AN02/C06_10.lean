import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Inertia
import MathGenome.Internal.MultivariableAnalysis.D04.C05.MorseIndex
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.FDeriv.Pow

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.Symmetry.Model
open Filter Topology

namespace FourVolumeAnalysis.AN02

theorem signedSquares_inertia :
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ 2 f U → fderiv ℝ f a = 0 →
    (hessian f a).det ≠ 0 →
    ∀ (χ : OpenPartialHomeomorph (E n) (E n)), a ∈ χ.source →
    ContDiffOn ℝ 1 χ χ.source → ContDiffOn ℝ 1 χ.symm χ.target →
    ∀ (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
    ∀ c : ℝ, (∀ᶠ x in 𝓝 a, f x = c + ∑ i, ε i * (χ x i)^2) →
    {i | 0 < ε i}.ncard = sigPos (hessian f a).toQuadraticForm' ∧
    {i | ε i < 0}.ncard = sigNeg (hessian f a).toQuadraticForm' := by
  intro n U f a hU ha hf hcrit hnd χ hs hχ hψ ε hε c hNF
  have ht := χ.map_source hs
  have hd : HasFDerivAt f (0 : E n →L[ℝ] ℝ) (χ.symm (χ a)) := by
    rw [χ.left_inv hs, ← hcrit]
    exact ((hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by decide)).hasFDerivAt
  have hinv := ((hψ.contDiffAt (χ.open_target.mem_nhds ht)).differentiableAt
    one_ne_zero).hasFDerivAt
  have he : (fun y : E n => c + ∑ i, ε i * (y i)^2) =ᶠ[𝓝 (χ a)] f ∘ χ.symm := by
    have htend : Tendsto χ.symm (𝓝 (χ a)) (𝓝 a) := by
      simpa only [χ.left_inv hs] using (χ.continuousAt_symm ht).tendsto
    filter_upwards [htend.eventually hNF, χ.open_target.mem_nhds ht] with y hy hyt
    rw [Function.comp_apply, hy, χ.right_inv hyt]
  have hzero : HasFDerivAt (fun y : E n => c + ∑ i, ε i * (y i)^2)
      (0 : E n →L[ℝ] ℝ) (χ a) := by
    simpa using (hd.comp (χ a) hinv).congr_of_eventuallyEq he
  -- Evaluate the zero differential in each coordinate direction.
  have hz : χ a = 0 := by
    let P (i : Fin n) : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (x := χ a)
      (fun i _ => ((P i).hasFDerivAt.pow 2).const_mul (ε i))
    have hlin := (hsum.const_add c).unique hzero
    ext i
    have hi := DFunLike.congr_fun hlin (PiLp.single 2 i (1 : ℝ) : E n)
    simp [P, PiLp.single_apply, mul_ite] at hi
    rcases hε i with h | h <;> simp [h] at hi <;> simpa using hi
  have hc : f a = c := by simpa [hz] using hNF.self_of_nhds
  obtain ⟨V, hV, ho, hav⟩ := mem_nhds_iff.mp hNF
  let e := χ.restrOpen V ho
  have h1 : ContDiffOn ℝ 1 e e.source := hχ.mono (fun _ hx => hx.1)
  have h2 : ContDiffOn ℝ 1 e.symm e.target := hψ.mono (fun _ hx => hx.1)
  have hform : ∀ x ∈ e.source, f x = f a + ∑ i, ε i * (e x i)^2 := by
    intro x hx
    rw [hc]
    exact hV hx.2
  obtain ⟨hn, hp⟩ := D04.morse_index U f a hU ha
    ((D04.crOn_iff_contDiffOn 2 U f hU).mpr hf) hcrit hnd e ⟨hs, hav⟩ hz
    ((D04.crOn_iff_contDiffOn 1 _ _ e.open_source).mpr h1)
    ((D04.crOn_iff_contDiffOn 1 _ _ e.open_target).mpr h2) ε hε hform
  have hequiv : QuadraticMap.Equivalent (D04.hessianQuadraticForm f a)
      (hessian f a).toQuadraticForm' :=
    ⟨{ coordinates n with map_app' := fun _ => rfl }⟩
  exact ⟨hp.symm.trans hequiv.sigPos_eq, hn.symm.trans hequiv.sigNeg_eq⟩

end FourVolumeAnalysis.AN02

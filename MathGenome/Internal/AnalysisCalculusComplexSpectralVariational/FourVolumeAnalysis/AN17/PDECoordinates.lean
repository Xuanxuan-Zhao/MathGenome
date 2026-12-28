import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PDECoordinates
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

noncomputable section
open TopologicalSpace MeasureTheory VariationalNotes.Sobolev
open scoped ENNReal
namespace FourVolumeAnalysis.AN17.PDECoordinates
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (Ω : Opens (Domain d))

/-- Transport the sum-norm tuple along the equality of exponents,
then change to the Hilbert tuple norm. -/
private theorem changeNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q = 2) :
    ∃ f : P102.U4.Sobolev ℝ Ω 1 q ≃L[ℝ] P201Specs.H ℝ Ω 1,
      (∀ u x, P201Specs.hUnderlying Ω 1 (f u) x = P102.U4.sobolevUnderlying u x) ∧
      (∀ u j x, P201Specs.hFirstDerivative (f u) j x =
        P102.U4.sobolevDerivative u ⟨{j}, by simp⟩ x) ∧
      (∀ u, u ∈ P102.U4.smoothSobolevSubmodule ℝ Ω 1 q ↔
        P201Specs.hToW ℝ Ω 1 (f u) ∈ P102.U4.smoothSobolevSubmodule ℝ Ω 1 2) := by
  subst q
  refine ⟨(P201Specs.hToW ℝ Ω 1).symm, fun u x => rfl, fun u j x => rfl, ?_⟩
  intro u
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem gradient_ae (u : P201Specs.H ℝ Ω 1) :
    ∀ᵐ x ∂domainMeasure Ω, ∀ j, P201Specs.hGradient u x j =
      P201Specs.hFirstDerivative u j x := by
  have h : MemLp (fun x => (WithLp.toLp 2 (fun j => P201Specs.hFirstDerivative u j x) : Domain d)) 2 (domainMeasure Ω) :=
    MemLp.of_eval_piLp (fun j => Lp.memLp (P201Specs.hFirstDerivative u j))
  filter_upwards [h.coeFn_toLp] with x hx
  intro j
  exact congrArg (fun v : Domain d => v j) hx

private theorem restrictZero (e : H1 Ω 1 ≃L[ℝ] P201Specs.H ℝ Ω 1)
    (hs : ∀ u, u ∈ smoothSubmodule Ω 1 Exponent.two ↔
      P201Specs.hToW ℝ Ω 1 (e u) ∈ P102.U4.smoothSobolevSubmodule ℝ Ω 1 2) :
    ∃ e₀ : H1Zero Ω 1 ≃L[ℝ] P201Specs.H10 ℝ Ω,
      (∀ u, (e₀ u).val = e u.val) ∧
      (∀ u, u ∈ zeroSubmodule Ω 1 Exponent.two ↔ e u ∈ P201Specs.hZeroSubmodule ℝ Ω) := by
  let T := (P102.U4.smoothSobolevSubmodule ℝ Ω 1 2).comap
    (P201Specs.hToW ℝ Ω 1).toLinearMap
  have he : (smoothSubmodule Ω 1 Exponent.two : Set _) =
      e.toHomeomorph ⁻¹' (T : Set _) := Set.ext hs
  have hz (u : H1 Ω 1) : u ∈ zeroSubmodule Ω 1 Exponent.two ↔
      e u ∈ P201Specs.hZeroSubmodule ℝ Ω := by
    change u ∈ closure (smoothSubmodule Ω 1 Exponent.two : Set _) ↔ e u ∈ closure (T : Set _)
    rw [he, ← e.toHomeomorph.preimage_closure]
    rfl
  have hm : (zeroSubmodule Ω 1 Exponent.two).map e.toLinearMap =
      P201Specs.hZeroSubmodule ℝ Ω := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hz u).mp hu
    · intro hv
      exact ⟨e.symm v, (hz _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply v⟩
  exact ⟨e.ofSubmodules _ _ hm, fun u => rfl, hz⟩

private theorem scalar_pairing (A B : Gradient 1 d) (u v : Domain d)
    (hu : ∀ j, u j = A (0,j)) (hv : ∀ j, v j = B (0,j)) :
    inner ℝ u v = frobenius A B := by
  simp [frobenius_eq_sum, PiLp.inner_apply, hu, hv, mul_comm]

theorem identification : Spec.Identification := by
  intro d Ω
  let p := Exponent.two
  obtain ⟨a, av, ad, _⟩ := Sobolev.scalar_identification Ω p
  obtain ⟨b, bv, bd, bs⟩ := changeNorm Ω p.ennreal (by norm_num [p, Exponent.two, Exponent.ennreal])
  let e := a.trans b
  have hs (u : H1 Ω 1) : u ∈ smoothSubmodule Ω 1 p ↔
      P201Specs.hToW ℝ Ω 1 (e u) ∈ P102.U4.smoothSobolevSubmodule ℝ Ω 1 2 := by
    refine Iff.trans ?_ (bs (a u))
    change u ∈ smoothSubmodule Ω 1 p ↔ P102.U4.sobolevUnderlying (a u) ∈
      LinearMap.range (P102.U4.testToDomainLp Ω p.ennreal)
    rw [av]
    simp only [smoothSubmodule, Submodule.mem_iInf, Submodule.mem_comap]
    constructor
    · exact fun h => h 0
    · intro h i
      rw [Subsingleton.elim i 0]
      exact h
  obtain ⟨e₀, he, hz⟩ := restrictZero Ω e hs
  have hv (u : H1 Ω 1) : P201Specs.hUnderlying Ω 1 (e u) =ᵐ[domainMeasure Ω]
      fun x => value Ω 1 p u x 0 := by
    filter_upwards [coordinateLp_ae Ω p (0 : Fin 1) (value Ω 1 p u)] with x hx
    exact (bv (a u) x).trans (by rw [av]; exact hx)
  have hd (u : H1 Ω 1) (j : Fin d) : P201Specs.hFirstDerivative (e u) j =ᵐ[domainMeasure Ω]
      fun x => gradient Ω 1 p u x (0,j) := by
    filter_upwards [coordinateLp_ae Ω p (0,j) (gradient Ω 1 p u)] with x hx
    exact (bd (a u) j x).trans (by rw [ad]; exact hx)
  have hg (u : H1 Ω 1) : ∀ᵐ x ∂domainMeasure Ω, ∀ j,
      P201Specs.hGradient (e u) x j = gradient Ω 1 p u x (0,j) := by
    filter_upwards [gradient_ae Ω (e u), Filter.eventually_all.mpr (hd u)] with x hx hy
    exact fun j => (hx j).trans (hy j)
  refine ⟨e, e₀, he, hv, hd, hg, ?_, hs, ?_, hz⟩
  · intro u v
    filter_upwards [hg u, hg v] with x hu hv'
    exact scalar_pairing _ _ _ _ hu hv'
  · intro φ
    obtain ⟨w, hw⟩ := P102.U4.zeroExtension_smoothInclusion Ω 1 2 φ
    let u := e.symm ((P201Specs.hToW ℝ Ω 1).symm w)
    have hu : P201Specs.hUnderlying Ω 1 (e u) = P102.U4.testToDomainLp Ω 2 φ := by
      unfold u
      rw [e.apply_symm_apply]
      exact hw
    refine ⟨u, (hv u).symm.trans ?_, hu⟩
    rw [hu]
    exact P102.U4.testToDomainLp_ae Ω 2 φ

end FourVolumeAnalysis.AN17.PDECoordinates

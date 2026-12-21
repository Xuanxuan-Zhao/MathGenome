import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeylFinite
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRotation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedReflections
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! The restricted root reflections and their representatives in the Cartan subgroup. -/

open scoped ContDiff Manifold
open NormedSpace

namespace GeoEleven.D01.RestrictedReflections

private theorem exp_apply_of_solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (D : F →L[ℝ] F) (x : F) (f : ℝ → F)
    (hf : ∀ s, HasDerivAt f (D (f s)) s) (hzero : f 0 = x) (s : ℝ) :
    exp (s • D) x = f s := by
  have he (r : ℝ) : HasDerivAt (fun q : ℝ => exp (q • D) x)
      (D (exp (r • D) x)) r := by
    simpa only [mul_apply_eq_comp, add_zero, map_zero] using
      (hasDerivAt_exp_smul_const' D r).clm_apply
        (hasDerivAt_const r x)
  have h := ODE_solution_unique_univ (v := fun _ y => D y) (s := fun _ => Set.univ)
    (t₀ := (0 : ℝ)) (fun _ => D.lipschitzWith.lipschitzOnWith)
    (fun r => ⟨he r, Set.mem_univ _⟩) (fun r => ⟨hf r, Set.mem_univ _⟩)
    (by rw [hzero, zero_smul, exp_zero, one_apply_eq_self])
  exact congrFun h s

private theorem exp_apply_eq_neg_of_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (D : F →L[ℝ] F) (x : F) (c : ℝ)
    (hc : 0 < c) (hx : D (D x) = (-c) • x) :
    exp ((Real.pi / Real.sqrt c) • D) x = -x := by
  let frequency := Real.sqrt c
  have hfrequency : frequency ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hfrequencysq : frequency ^ 2 = c := Real.sq_sqrt hc.le
  let f (s : ℝ) : F := Real.cos (frequency * s) • x + (Real.sin (frequency * s) / frequency) • D x
  have hf (s : ℝ) : HasDerivAt f (D (f s)) s := by
    have harg : HasDerivAt (fun r : ℝ => frequency * r) frequency s := by
      simpa using (hasDerivAt_id s).const_mul frequency
    have hcos := ((Real.hasDerivAt_cos (frequency * s)).comp s harg).smul_const x
    have hsin := (((Real.hasDerivAt_sin (frequency * s)).comp s harg).div_const frequency).smul_const (D x)
    have hderiv : HasDerivAt f
        ((-Real.sin (frequency * s) * frequency) • x + (Real.cos (frequency * s) * frequency / frequency) • D x) s :=
      hcos.add hsin
    convert hderiv using 1
    change D (Real.cos (frequency * s) • x + (Real.sin (frequency * s) / frequency) • D x) = _
    have hsin_coeff : Real.cos (frequency * s) * frequency / frequency = Real.cos (frequency * s) := by
      field_simp
    have hcos_coeff : Real.sin (frequency * s) / frequency * (-c) = -Real.sin (frequency * s) * frequency := by
      rw [← hfrequencysq]
      field_simp
    rw [map_add, map_smul, map_smul, hx, smul_smul, hcos_coeff, hsin_coeff, add_comm]
  have hzero : f 0 = x := by simp [f]
  have hangle : frequency * (Real.pi / frequency) = Real.pi := by field_simp
  rw [exp_apply_of_solution D x f hf hzero]
  change f (Real.pi / frequency) = -x
  simp [f, hangle]

open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.RestrictedReflections Specs.GeoEleven.D01.RestrictedWeyl
  Specs.GeoEleven.D01.RestrictedRootDefs Specs.GeoEleven.D01.CartanData
  Specs.GeoEleven.AutomorphismLie Specs.GeoEleven.D01.AdjointPolar
  Specs.GeoEleven.D01.RestrictedRotation
open GeoEleven.D01.RestrictedWeyl

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option maxHeartbeats 800000 in
theorem reflection_representative : reflectionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold reflectionConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro d _ A hA a ha χ hχ Y hY hY0
  let Hχ := killingDualValue L d a ha.1 χ
  let U := Y + d.theta Y
  let c := 2 * cartanFormValue L d.theta Y Y * χ Hχ
  let t := Real.pi / Real.sqrt c
  let g : G := Specs.GeoEleven.Exponential.expValue (E := E) (t • U)
  let K := cartanSubgroupValue d A
  let ρ := cartanActionValue d A
  let D : E →L[ℝ] E := adOperator (E := E) (G := G) U
  have hD (x : L) : D x = (⁅U,x⁆ : L) := rfl
  obtain ⟨hU, _, _, _, hker, hc, _, hsquare⟩ :=
    RestrictedRotation.rotation L d a ha χ hχ Y hY hY0
  have hχH : χ Hχ ≠ 0 := by
    intro h
    change 0 < c at hc
    simp [c, h] at hc
  have hAdj : Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) g = exp (t • D) := by
    change Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
      (Specs.GeoEleven.Exponential.expValue (E := E) (G := G) (t • U)) = _
    rw [adjoint_exp]
    congr 1
    ext x
    change (⁅t • U, (show L from x)⁆ : L) = t • (⁅U, (show L from x)⁆ : L)
    rw [smul_lie]
  have hθU : d.theta U = U := CartanAlgebra.mem_k_iff d |>.mp hU
  let T : E →L[ℝ] E := d.theta.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hT (x : L) : T x = d.theta x := rfl
  have hTD : Commute T D := by
    apply ContinuousLinearMap.ext
    intro x
    change T (D x) = D (T x)
    rw [hD, hT, hT, hD, d.theta.map_lie, hθU]
  have hTg : Commute T (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) g) := by
    rw [hAdj]
    exact (hTD.smul_right t).exp_right
  have hg : g ∈ K := by
    change (A g).val ∈ compactSubgroupValue d
    refine ⟨(A g).property, ?_⟩
    intro B hB
    rw [Set.mem_singleton_iff.mp hB]
    apply Units.ext
    refine DFunLike.ext _ _ (fun x => ?_)
    change d.theta ((A g).val.val x) = (A g).val.val (d.theta x)
    rw [hA, hA, ← hT, ← hT]
    exact congrArg (fun F : E →L[ℝ] E => F x) hTg.eq
  let k : K := ⟨g, hg⟩
  have hρ (x : L) : ρ k x = exp (t • D) x := by
    rw [cartanAction_apply d A, hA, hAdj]
  have hflip : exp (t • D) (Hχ : L) = -(Hχ : L) := by
    apply exp_apply_eq_neg_of_sq D _ c hc
    rw [hD, hD]
    exact hsquare (Hχ : L) (Submodule.subset_span (by simp [Hχ]))
  have hfix (H : a) (hH : χ H = 0) : exp (t • D) (H : L) = (H : L) := by
    have hz : D (H : L) = 0 := hker ⟨H, LinearMap.mem_ker.mpr hH⟩
    exact exp_apply_of_solution D (H : L) (fun _ => (H : L))
      (fun s => by rw [hz]; exact hasDerivAt_const s (show E from (H : L))) rfl t
  have hformula (H : a) : ρ k (H : L) = ((H - (2 * χ H / χ Hχ) • Hχ : a) : L) := by
    let r := χ H / χ Hχ
    let H₀ := H - r • Hχ
    have hzero : χ H₀ = 0 := by
      dsimp [H₀, r]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hχH, sub_self]
    have hsplit : (H₀ : L) + r • (Hχ : L) = (H : L) := sub_add_cancel _ _
    rw [hρ, ← hsplit, map_add, map_smul, hfix H₀ hzero, hflip]
    change (H : L) - r • (Hχ : L) + r • (-(Hχ : L)) =
      (H : L) - (2 * χ H / χ Hχ) • (Hχ : L)
    rw [mul_div_assoc]
    change _ = (H : L) - (2 * r) • (Hχ : L)
    module
  have hn : k ∈ normalizerValue ρ a := by
    apply (mem_normalizer_iff ρ a k).mpr
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x, hx, rfl⟩
      change ρ k x ∈ a
      rw [hformula ⟨x, hx⟩]
      exact Subtype.property _
    · rw [(ρ k).finrank_map_eq a]
  let n : normalizerValue ρ a := ⟨k, hn⟩
  refine ⟨n, rfl, fun H => Subtype.ext ?_⟩
  rw [action_mk ρ a, restriction_apply ρ a]
  exact hformula H

theorem contains_reflection : containsReflectionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold containsReflectionConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hcenter A hA a ha χ hχ
  obtain ⟨Y, hY, hY0⟩ := (rootSpaceValue L a χ).ne_bot_iff.mp hχ.2
  obtain ⟨n, _, hn⟩ := reflection_representative (E := E) (G := G)
    d hcenter A hA a ha χ hχ Y hY hY0
  exact ⟨QuotientGroup.mk n, hn⟩

end GeoEleven.D01.RestrictedReflections

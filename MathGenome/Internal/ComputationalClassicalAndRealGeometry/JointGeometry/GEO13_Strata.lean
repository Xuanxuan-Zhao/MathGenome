import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OMin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Strata
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace JointGeometry.GEO13

open Filter Set
open scoped Topology

noncomputable section

abbrev IsLocalSmoothGraph := @Specs.JointGeometry.GEO13_Strata.IsLocalSmoothGraph
abbrev IsEmbeddedManifold := @Specs.JointGeometry.GEO13_Strata.IsEmbeddedManifold
abbrev IsDefinableManifold := @Specs.JointGeometry.GEO13_Strata.IsDefinableManifold
abbrev IsStratum := @Specs.JointGeometry.GEO13_Strata.IsStratum
abbrev toEuclidean := Specs.JointGeometry.GEO13_Strata.toEuclidean
abbrev embeddedTangentSpace := @Specs.JointGeometry.GEO13_Strata.embeddedTangentSpace
abbrev tangentProjection := @Specs.JointGeometry.GEO13_Strata.tangentProjection
abbrev secantDirection := @Specs.JointGeometry.GEO13_Strata.secantDirection
abbrev WhitneyAFault := @Specs.JointGeometry.GEO13_Strata.WhitneyAFault
abbrev WhitneyBFault := @Specs.JointGeometry.GEO13_Strata.WhitneyBFault
abbrev IsStratification := @Specs.JointGeometry.GEO13_Strata.IsStratification
abbrev StratificationCompatible := @Specs.JointGeometry.GEO13_Strata.StratificationCompatible
abbrev IsWhitneyStratification := @Specs.JointGeometry.GEO13_Strata.IsWhitneyStratification
abbrev graphTangent := @Specs.JointGeometry.GEO13_Strata.graphTangent

/-- In any local graph chart, the tangent space is exactly the image of the
derivative of the graph parametrization. -/
theorem tangentSpace_of_localGraph :
    Specs.JointGeometry.GEO13_Strata.tangentSpaceOfLocalGraphStatement := by
  intro n d p S x e U f W hp hx hchart
  obtain ⟨hU, hf, hW, hxW, hgraph⟩ := hchart
  obtain ⟨hqU, hxGraph⟩ := (hgraph x hxW).mp hx
  let q := (e x).1
  let lift (a : Fin d → ℝ) := e.symm (a, f a)
  let B := e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod (fderiv ℝ f q))
  have hliftq : lift q = x := by
    change e.symm ((e x).1, f (e x).1) = x
    rw [← hxGraph, Prod.mk.eta, e.symm_apply_apply]
  have hfd : DifferentiableAt ℝ f q :=
    (hf.differentiableOn (by exact_mod_cast hp.ne') q hqU).differentiableAt
      (hU.mem_nhds hqU)
  have hlift : HasFDerivAt lift B q :=
    e.symm.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk hfd.hasFDerivAt)
  let J := toEuclidean n
  change Submodule.span ℝ _ = (J.toContinuousLinearMap.comp B).range
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨c, hc0, hcS, hcd⟩
    let A := (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (n - d) → ℝ)).comp
      e.toContinuousLinearMap
    let a (t : ℝ) := A (c t)
    have ha0 : a 0 = q := by
      change (e (c 0)).1 = (e x).1
      rw [hc0]
    have had : HasDerivAt a (A (J.symm v)) 0 := A.hasFDerivAt.comp_hasDerivAt 0 hcd
    have hcW : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ W :=
      hcd.continuousAt.eventually_mem (hW.mem_nhds (hc0.symm ▸ hxW))
    have hclift : c =ᶠ[𝓝 (0 : ℝ)] lift ∘ a := by
      filter_upwards [hcW, hcS] with t htW htS
      have heq := ((hgraph (c t) htW).mp htS).2
      change c t = e.symm ((e (c t)).1, f (e (c t)).1)
      rw [← heq, Prod.mk.eta, e.symm_apply_apply]
    have hcd' := (hlift.comp_hasDerivAt_of_eq 0 had ha0.symm).congr_of_eventuallyEq hclift
    have hv : B (A (J.symm v)) = J.symm v := hcd'.unique hcd
    exact ⟨A (J.symm v), by
      change J (B (A (J.symm v))) = v
      rw [hv, J.apply_symm_apply]⟩
  · rintro v ⟨a, rfl⟩
    apply Submodule.subset_span
    let line (t : ℝ) := q + t • a
    have hline0 : line 0 = q := by simp [line]
    have hline : HasDerivAt line a 0 := by
      simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add q
    have hc := hlift.comp_hasDerivAt_of_eq 0 hline hline0.symm
    have hc0 : (lift ∘ line) 0 = x := by simp [hline0, hliftq]
    have hlineU : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ U :=
      hline.continuousAt.eventually_mem (hU.mem_nhds (hline0.symm ▸ hqU))
    have hcW : ∀ᶠ t in 𝓝 (0 : ℝ), (lift ∘ line) t ∈ W :=
      hc.continuousAt.eventually_mem (hW.mem_nhds (hc0.symm ▸ hxW))
    refine ⟨lift ∘ line, hc0, ?_, ?_⟩
    · filter_upwards [hlineU, hcW] with t htU htW
      apply (hgraph _ htW).mpr
      simpa [Function.comp_def, lift] using htU
    · change HasDerivAt (lift ∘ line) (J.symm (J (B a))) 0
      rwa [J.symm_apply_apply]

end

end JointGeometry.GEO13

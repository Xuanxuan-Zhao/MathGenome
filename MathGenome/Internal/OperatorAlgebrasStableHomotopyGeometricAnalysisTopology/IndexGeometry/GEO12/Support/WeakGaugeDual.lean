import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeDual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.WeakGaugeDual
open GaugeSpaces Gauge WeakGaugeGain

variable {V : Domain 4} {r n : ℕ}

/-- Positivity is needed only on the Lie subspace. -/
theorem dual_surjective (G : StructureGroup r) :
    Function.Surjective (G.inner.flip.domRestrict₁₂ G.lie G.lie) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  apply Subtype.ext
  by_contra h
  exact (G.positive z z.property h).ne' (LinearMap.congr_fun hz z)

private theorem decompose (G : StructureGroup r) (e : Coordinates r n) (k : Fin n) :
    ∃ Z : I → G.lie, ∀ v : I → Mat r, (∀ i, v i ∈ G.lie) →
      e v k = ∑ i, G.inner (v i) (Z i) := by
  let L : (I → Mat r) →ₗ[ℝ] ℝ := (LinearMap.proj k).comp e.toLinearMap
  let F (i : I) := (L.comp (LinearMap.single ℝ (fun _ : I => Mat r) i)).domRestrict G.lie
  choose Z hZ using fun i => dual_surjective G (F i)
  refine ⟨Z, fun v hv => ?_⟩
  calc
    e v k = L (∑ i, Pi.single i (v i)) := by
      rw [LinearMap.sum_single_apply (fun _ : I => Mat r) v]
      rfl
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (LinearMap.congr_fun (hZ i) (⟨v i, hv i⟩ : G.lie)).symm

private theorem tested_local (G : StructureGroup r) (A : I → Coeff V 2 r 1)
    (e : Coordinates r n) (hu : ∀ k, LocallyMemLp V 4 (components e A k))
    (i : I) (Z : Mat r) :
    LocallyIntegrableOn (fun x => G.inner (value (A i) x) Z) V volume := by
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (G.inner.flip Z).comp ((LinearMap.proj i).comp e.symm.toLinearMap)
  have h : LocallyMemLp V 4 (fun x => F (fun k => components e A k x)) := by
    intro U hU
    exact F.toContinuousLinearMap.comp_memLp'
      (memLp_pi_iff.mpr (fun k => hu k U hU) :
        MemLp (fun x k => components e A k x) 4 (domainMeasure U))
  have he (x : X) : F (fun k => components e A k x) = G.inner (value (A i) x) Z := by
    change G.inner ((e.symm (e (fun j => value (A j) x))) i) Z = _
    rw [e.symm_apply_apply]
  simp_rw [he] at h
  exact h.locallyIntegrableOn (by norm_num)

private def action (H : I → I → SmoothCoefficient ℝ V) :
    Distribution ℝ V →+ Distribution ℝ V :=
  AddMonoidHom.mk' (fun T : Distribution ℝ V => ∑ i, ∑ s,
    P102.U4.distributionMultiplier (H i s)
      (P102.U4.distributionPartial {s} (P102.U4.distributionPartial {i} T))) (by
        intro T S
        simp only [P102.U4.distributionPartial_add, map_add, Finset.sum_add_distrib])

theorem coordinates (G : StructureGroup r) (A : I → Coeff V 2 r 1)
    (e : Coordinates r n) (H : I → I → SmoothCoefficient ℝ V)
    {E : Type} [AddCommGroup E] [Module ℝ E] (Q : Distribution ℝ V →ₗ[ℝ] E)
    (ha : Connection G A) (hu : ∀ k, LocallyMemLp V 4 (components e A k))
    (ht : ∀ i Z, Z ∈ G.lie → Q (principal H (fun x => G.inner (value (A i) x) Z)) = 0)
    (k : Fin n) : Q (principal H (components e A k)) = 0 := by
  obtain ⟨Z, hZ⟩ := decompose G e k
  let f (i : I) (x : X) := G.inner (value (A i) x) (Z i)
  have hf (i) : LocallyIntegrableOn (f i) V volume := tested_local G A e hu i (Z i)
  have hs : LocallyIntegrableOn (∑ i, f i) V volume :=
    Finset.sum_induction f (fun g => LocallyIntegrableOn g V volume)
      (fun _ _ => LocallyIntegrableOn.add) locallyIntegrableOn_zero (fun i _ => hf i)
  have he : regularDistribution V (components e A k) = regularDistribution V (∑ i, f i) := by
    apply (P102.U4.regular_injectivity 4 ℝ V _ _
      ((hu k).locallyIntegrableOn (by norm_num)) hs).mpr
    apply ha.mono
    intro x hx
    rw [Finset.sum_apply]
    exact hZ (fun i => value (A i) x) hx
  change Q (action H (regularDistribution V (components e A k))) = 0
  have hsum : regularDistribution V (∑ i, f i) = ∑ i, regularDistribution V (f i) :=
    P201.Heat.regularDistribution_sum Finset.univ f (fun i _ => hf i)
  rw [he, hsum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => ht i (Z i) (Z i).property

end IndexGeometry.GEO12.WeakGaugeDual

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RungeCompact
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.RungeAllowedPoles
import Mathlib.Analysis.Complex.Polynomial.Basic

open Set Filter D12Complex D12Complex.PoleMovement
open Specs.D12Complex.Ch07.RationalInfinity.Objects
open scoped Topology Polynomial

namespace FourVolumeAnalysis.AN04.RungeCompact

theorem allowedPoles : Specs.FourVolumeAnalysis.AN04.RungeCompact.allowedPoles :=
  D12Complex.RungeAllowedPoles.runge_allowed_poles

private theorem infty_mem (K : Set ℂ) : sphereInfty ∈ (sphereFinite '' K)ᶜ := by
  rintro ⟨z, _, he⟩
  exact OnePoint.coe_ne_infty z he

theorem connectedComplement : Specs.FourVolumeAnalysis.AN04.RungeCompact.connectedComplement := by
  intro K hK hc
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨b, _, hb⟩ := exists_norm_gt_of_unbounded (exterior_unbounded R) R
  have hbk : b ∈ Kᶜ := fun h => (not_lt.mpr (hbound b h)) hb
  have he : connectedComponentIn (sphereFinite '' K)ᶜ sphereInfty =
      insert sphereInfty (sphereFinite '' connectedComponentIn Kᶜ b) :=
    infinity_component_of_exterior ⟨K, hK⟩ R hR hbound b hb
  rw [hc.isPreconnected.connectedComponentIn hbk] at he
  have hsub : (sphereFinite '' K)ᶜ ⊆ connectedComponentIn (sphereFinite '' K)ᶜ sphereInfty := by
    rw [he]
    intro p hp
    rcases sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_image_of_mem _ (show z ∈ Kᶜ from
        fun hz => hp (mem_image_of_mem _ hz)))
  exact (hsub.antisymm (connectedComponentIn_subset _ _)).symm ▸
    (isConnected_connectedComponentIn_iff.mpr (infty_mem K))

open Polynomial in
private theorem cancelRoots (f : ℂ → ℂ) (hf : Continuous f) (P Q : ℂ[X]) (hQ : Q ≠ 0)
    (he : ∀ᶠ z in cofinite, f z * Q.eval z = P.eval z) :
    ∃ R : ℂ[X], ∀ z, f z = R.eval z := by
  have hall (z : ℂ) : f z * Q.eval z = P.eval z :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hf.mul Q.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (he.filter_mono (nhdsNE_le_cofinite z))
  by_cases hd : Q.natDegree = 0
  · have hC := eq_C_of_natDegree_eq_zero hd
    have hn : Q.coeff 0 ≠ 0 := fun h => hQ (hC.trans (by rw [h, map_zero]))
    refine ⟨P * C (Q.coeff 0)⁻¹, fun z => ?_⟩
    rw [eval_mul, eval_C, ← hall z, mul_assoc, show Q.eval z = Q.coeff 0 from
      (congrArg (eval z) hC).trans eval_C, mul_inv_cancel₀ hn, mul_one]
  obtain ⟨a, ha⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have hp : P.IsRoot a := by
    change P.eval a = 0
    rw [← hall a, ha.eq_zero, mul_zero]
  obtain ⟨S, hs⟩ := dvd_iff_isRoot.mpr ha
  obtain ⟨T, ht⟩ := dvd_iff_isRoot.mpr hp
  have hS : S ≠ 0 := right_ne_zero_of_mul (hs ▸ hQ : (X - C a) * S ≠ 0)
  refine cancelRoots f hf T S hS ?_
  filter_upwards [he, eventually_eval_ne_zero_cofinite (X_sub_C_ne_zero a)] with z hz hn
  rw [hs, ht, eval_mul, eval_mul, mul_left_comm] at hz
  exact mul_left_cancel₀ hn hz
termination_by Q.natDegree
decreasing_by
  rw [hs, natDegree_mul (X_sub_C_ne_zero _) hS, natDegree_X_sub_C]
  omega

theorem polynomialOfNoFinitePole :
    Specs.FourVolumeAnalysis.AN04.RungeCompact.polynomialOfNoFinitePole := by
  intro P Q hQ hfin
  let F := extension P Q ∘ sphereFinite
  let f := finiteCoordinate ∘ F
  obtain ⟨hm, he⟩ := D12Complex.RationalInfinity.meromorphic_extension P Q hQ
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (scalarMeromorphicOn_finite_analytic univ F hm.2.1 z (mem_univ _) (hfin z)).continuousAt
  have hh : ∀ᶠ z in cofinite, f z * Q.eval z = P.eval z := by
    filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite hQ] with z hz
    change finiteCoordinate (D12Complex.RationalInfinity.extension P Q (sphereFinite z)) * Q.eval z = P.eval z
    rw [he z hz, finiteCoordinate_sphereFinite, div_mul_cancel₀ _ hz]
  obtain ⟨R, hR⟩ := cancelRoots f hc P Q hQ hh
  refine ⟨R, fun z => ?_⟩
  rw [← hR z]
  change F z = sphereFinite (finiteCoordinate (F z))
  rcases sphere_eq_infty_or_finite (F z) with hi | ⟨c, heq⟩
  · exact (hfin z hi).elim
  · rw [heq, finiteCoordinate_sphereFinite]

theorem polynomialApproximation :
    Specs.FourVolumeAnalysis.AN04.RungeCompact.polynomialApproximation := by
  intro K U f hK hU hKU hf hc ε hε
  have hmeet : ∀ p ∈ (sphereFinite '' K)ᶜ,
      (connectedComponentIn (sphereFinite '' K)ᶜ p ∩ {sphereInfty}).Nonempty := by
    intro p hp
    rw [(connectedComplement K hK hc).isPreconnected.connectedComponentIn hp]
    exact ⟨sphereInfty, infty_mem K, rfl⟩
  obtain ⟨P, Q, hQ, hp, _, herr, hsup⟩ := allowedPoles K U f {sphereInfty}
    hK hU hKU hf (singleton_subset_iff.mpr (infty_mem K)) hmeet ε hε
  obtain ⟨R, hR⟩ := polynomialOfNoFinitePole P Q hQ
    (fun z hz => OnePoint.coe_ne_infty z (hp _ hz))
  refine ⟨R, ?_⟩
  simpa only [hR, finiteCoordinate_sphereFinite] using And.intro herr hsup

end FourVolumeAnalysis.AN04.RungeCompact

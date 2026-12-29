import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U176.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U174.Volume
import MathGenome.Internal.MultivariableAnalysis.D04.C12.GaussDivergenceTheorem

/-! R057-D04-176. Mixed Gauss theorem and its scalar flux interpretations. -/
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C12.GaussDivergenceTheorem.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U176
open NotesR057.D04.U173
open D04.Gauss

namespace NotesR057.D04.U176

theorem directed_gauss : directed_gaussType := by
  intro d m r O P a outer hm F hO hF
  obtain ⟨I, hI, he⟩ := Directed.directed P a outer hm (fluxForm F)
    (D04.Dictionary.fluxForm_isCr 1 O F hO hF)
  refine ⟨I, ?_, he⟩
  have hd : Set.EqOn (exteriorDerivative (fluxForm F)) (divergenceVolume F) O :=
    fun _ hx => exterior_flux O F hO hF _ hx
  intro j
  have h := hI j
  unfold HasBulkIntegral at h
  cases hb : (P j).body with
  | inl c =>
    rw [hb] at h
    exact (cell_integral_congrOn c _ _ hd).symm.trans h.2
  | inr M =>
    rw [hb] at h
    have ht : tangentRestriction 1 (d+1) M.carrier (exteriorDerivative (fluxForm F)) =
        ambientRestriction (r := 1) (M := M.carrier) (divergenceVolume F) := by
      funext x
      exact congrArg (fun b : Covector (E (d+1)) (d+1) => b.compLinearMap
        (Specs.D04.C14.ChartIndependentTangentSpaces.Model.tangentSpace 1 (d+1)
          M.carrier x).subtype) (hd (M.subset_domain x.property))
    have hp := h.2.2.2
    rw [ht] at hp
    exact fun Q => (hp Q).2

theorem riemann_gauss : riemann_gaussType := by
  intro d m r O P outer hm ha hs hover F hO hF
  obtain ⟨D, e, _, _, hvol⟩ := U174.mixed_volume hO (fun i => (P i).body) ha hs hover
  obtain ⟨hj, hi, he, _, hsum⟩ := hvol (divergence F) (divergence_continuousOn O F hO hF)
  obtain ⟨I, hI, heq⟩ := directed_gauss P _ outer hm F hO hF
  refine ⟨hj, hi, he.trans ((hsum I hI).trans ?_)⟩
  simpa only [Int.cast_one, one_mul] using heq

theorem outer_flux : outer_fluxType := by
  intro d m r O P outer F hO hF p w v reg
  choose! ν hν hi he using fun i (hr : reg i) =>
    patch_flux_exists (p i) hr F hO hF (w i) (outer i).weighted.continuous
      (outer i).orientation.val (outer i).orientation.property
  refine ⟨ν, fun i hr => ⟨hν i hr, hi i hr, he i hr⟩, ?_⟩
  intro hall
  simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, Int.cast_mul, Chains.signInt_cast (outer i).orientation, mul_assoc]
  exact congrArg _ (he i (hall i))

theorem normal_unique : normal_uniqueType := by
  intro d v s hs ν hn hp ho
  have h := frame_flux ν ν v hn hp s hs ho
  rw [real_inner_self_eq_norm_sq, hn, one_pow, one_mul] at h
  have hg : 0 < gramDensity v := h ▸ ho
  refine ⟨hg, ?_⟩
  intro μ hm hq hr
  apply ext_inner_left ℝ
  intro z
  exact mul_right_cancel₀ hg.ne' ((frame_flux z μ v hm hq s hs hr).symm.trans
    (frame_flux z ν v hn hp s hs ho))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem endpoint_flux : endpoint_fluxType := by
  intro m r O P outer F
  constructor
  · intro v
    unfold gramDensity
    rw [Matrix.det_fin_zero, Real.sqrt_one]
  have he : fluxForm F = fun x => scalarCovector (F x 0) := by
    funext x
    ext v
    rw [D04.Dictionary.fluxForm_volume]
    change Matrix.det (fun i j : Fin 1 => ((Fin.cons (F x) v : Fin 1 → E 1) j) i) = F x 0
    rw [Matrix.det_fin_one]
    rfl
  simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, Int.cast_mul, Chains.signInt_cast (outer i).orientation]
  refine (congrArg (fun t : ℝ => ((outer i).multiplicity : ℝ) *
    (outer i).orientation.val * t) (Refine.points (outer i).weighted (fun x => F x 0))).trans ?_
  split <;> ring

end NotesR057.D04.U176

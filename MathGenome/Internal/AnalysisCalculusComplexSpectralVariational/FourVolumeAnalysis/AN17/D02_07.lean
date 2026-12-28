import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PowerCoercivity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Obstacle
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C02_05

open Filter Topology MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open VariationalNotes.Flux.WeakDivergenceSpec
namespace FourVolumeAnalysis.AN17
open Obstacle.Spec

private theorem loaded_min_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} (hK : Convex ℝ K) {F : E → ℝ} (hc : ConvexOn ℝ Set.univ F)
    (A : E → E →L[ℝ] ℝ)
    (hd : ∀ u h, HasDerivAt (fun t : ℝ => F (u + t • h)) (A u h) 0)
    (f : E →L[ℝ] ℝ) (u : E) (hu : u ∈ K) :
    (∀ v ∈ K, F u - f u ≤ F v - f v) ↔ ∀ v ∈ K, 0 ≤ (A u - f) (v - u) := by
  let J := fun x => F x - f x
  have hJ : ConvexOn ℝ K J :=
    (hc.subset (Set.subset_univ K) hK).sub (f.toLinearMap.concaveOn hK)
  refine (stationarityConvex (ℓ := (A u - f).toLinearMap) hJ hu ?_).1
  intro v _
  have hf : HasDerivAt (fun t : ℝ => f (u + t • (v - u))) (f (v - u)) 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (f (v - u))).const_add (f u))
  have h : HasDerivAt (fun t : ℝ => J (u + t • (v - u))) ((A u - f) (v - u)) 0 :=
    (hd u (v - u)).sub hf
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul,
    ContinuousLinearMap.coe_coe] using h.tendsto_slope_zero_right

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
theorem nonlinearDirichletObstacle : Spec.nonlinearDirichletObstacle := by
  intro d hd Ω hΩ p hp f ψ
  let K := feasible Ω p ψ
  have hψ : ψ ∈ K := by unfold K feasible; simp
  obtain ⟨_, _, hclosed, hconv⟩ := Obstacle.geometry Ω p ψ
  obtain ⟨_, _, hF, A, hformula, _, _, hb, hh, hder⟩ := PowerFlux.power_flux Ω p hp
  have hA := fun w h => (hformula w h).2
  obtain ⟨hs, _, hco⟩ := PowerCoercivity.power_coercivity hd Ω hΩ p hp A hA
  have hm (u v : X Ω p) : 0 ≤ (A v - A u) (v - u) := by
    by_cases e : v = u
    · rw [e, sub_self u, map_zero]
    exact (hs v u e).le
  obtain ⟨hc, hr⟩ := Sobolev.zero_structure (m := 1) Ω p
  let : CompleteSpace (X Ω p) := hc
  obtain ⟨u, hu, hvi, huniq⟩ := coerciveMonotoneVI (hr hp) K hclosed hconv ψ hψ A hm hb hh
    (fun b => by
      obtain ⟨r, _, h⟩ := hco ψ b
      exact ⟨r, fun x _ hx => (h x hx).le⟩) f
  have unique := huniq (fun x _ y _ hxy => hs x y hxy)
  have opt := loaded_min_iff (E := X Ω p) hconv hF A hder f
  refine ⟨A, hA, u, hu, ?_, ?_, (opt u hu).mpr hvi, ?_,
    (Obstacle.criterion Ω p ψ u hu (A u - f)).mp hvi⟩
  · exact fun v hv => sub_nonneg.mp (hvi v hv)
  · exact fun w hw h => unique w hw fun v hv => sub_nonneg.mpr (h v hv)
  · exact fun w hw h => unique w hw ((opt w hw).mp h)

end FourVolumeAnalysis.AN17

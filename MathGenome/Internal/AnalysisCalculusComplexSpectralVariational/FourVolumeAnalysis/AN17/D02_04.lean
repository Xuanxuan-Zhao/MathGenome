import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_04

open Filter Topology

namespace FourVolumeAnalysis.AN17

theorem mintyTestingForm :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} (hK : Convex ℝ K) (F : K → X →L[ℝ] ℝ),
    (∀ u v : K, 0 ≤ (F v - F u) (v.val - u.val)) →
    (∀ u v : K, Tendsto (fun t : ℝ =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        F ⟨u.val + t • (v.val - u.val), hK.add_smul_sub_mem u.property v.property ht⟩
          (v.val - u.val)
      else 0) (𝓝[>] 0) (𝓝 (F u (v.val - u.val)))) →
    ∀ u : K, (∀ v : K, 0 ≤ F u (v.val - u.val)) ↔
      (∀ v : K, 0 ≤ F v (v.val - u.val)) := by
  intro X _ _ _ K hK F hmono hlim u
  constructor
  · intro hu v
    exact (hu v).trans (sub_nonneg.mp (hmono u v))
  · intro hv v
    apply ge_of_tendsto (hlim u v)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [dite_eq_left ht']
    let w : K := ⟨u.val + t • (v.val - u.val), hK.add_smul_sub_mem u.property v.property ht'⟩
    have hw := hv w
    have heq : w.val - u.val = t • (v.val - u.val) := add_sub_cancel_left _ _
    rw [heq, map_smul, smul_eq_mul] at hw
    exact nonneg_of_mul_nonneg_right hw ht.1

end FourVolumeAnalysis.AN17

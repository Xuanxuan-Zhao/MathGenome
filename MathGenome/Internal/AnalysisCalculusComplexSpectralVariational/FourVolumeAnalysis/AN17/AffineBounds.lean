import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.AffineBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.AffineCoercivity
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.Compactness

open VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.AffineBounds

theorem zero_estimate : Spec.ZeroEstimate := by
  intro d hd Ω hΩ m p _hp
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a, b, hab, hs⟩ := bounded_domain_strip Ω hΩ
  exact ⟨b - a + 1, add_pos (sub_pos.mpr hab) zero_lt_one,
    fun v => (slab_norm_equivalence Ω p _ a b hab hs v).2⟩

theorem affine_compactness : Spec.AffineCompactness := by
  intro d hd Ω hΩ m p _hp u₀ A hclass hgrad
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR⟩ := hgrad.exists_norm_le
  obtain ⟨a, b, _, hb, hcontrol⟩ := affine_norm_control Ω p hΩ u₀
  have hA : Bornology.IsBounded A := by
    refine isBounded_iff_forall_norm_le.mpr ⟨a + b * R, ?_⟩
    intro u hu
    have hDu : ‖gradient Ω m p u‖ ≤ R := hR _ ⟨u, hu, rfl⟩
    exact (hcontrol u (hclass hu)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDu hb))
  exact ⟨hA, compactness_affine hd Ω hΩ m p u₀ A hA hclass⟩

end FourVolumeAnalysis.AN17.AffineBounds

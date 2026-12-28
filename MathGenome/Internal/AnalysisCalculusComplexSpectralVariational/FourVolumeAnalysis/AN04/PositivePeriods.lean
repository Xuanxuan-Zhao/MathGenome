import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.LatticeGeometry

namespace FourVolumeAnalysis.AN04.PositivePeriods
open D12Complex.TorusSurface

theorem nondegenerate : Specs.FourVolumeAnalysis.AN04.PositivePeriods.nondegenerate := by
  intro a b h
  have ha : a ≠ 0 := h.ne_zero 0
  refine ⟨ha, fun hi => ?_⟩
  have hr : ((b / a).re : ℂ) = b / a := by
    apply Complex.ext <;> simp [hi]
  have hrel : (b / a).re • a + (-1 : ℝ) • b = 0 := by
    rw [Complex.real_smul, hr, div_mul_cancel₀ _ ha, neg_smul, one_smul, add_neg_cancel]
  exact neg_ne_zero.mpr one_ne_zero ((LinearIndependent.pair_iff.mp h _ _ hrel).2)

theorem orient : Specs.FourVolumeAnalysis.AN04.PositivePeriods.orient := by
  intro a b h
  obtain ⟨ha, hb⟩ := nondegenerate a b h
  rcases lt_or_gt_of_ne hb with hn | hp
  · obtain ⟨he, hpos⟩ := D12Complex.Ch22.LatticeGeometry.orientation a b
    exact ⟨-b, Or.inr rfl, ha, hpos hn, he⟩
  · exact ⟨b, Or.inl rfl, ha, hp, rfl⟩

theorem periodic_iff : Specs.FourVolumeAnalysis.AN04.PositivePeriods.periodic_iff := by
  intro a b c h A f
  unfold Periodic
  rw [h]

theorem quotient_iff : Specs.FourVolumeAnalysis.AN04.PositivePeriods.quotient_iff := by
  intro a b c h P
  exact Iff.of_eq (congrArg (fun L : Submodule ℤ ℂ => P L (QuotientAddGroup.mk' L.toAddSubgroup)) h)

private theorem matching_classes (L M : Submodule ℤ ℂ) (h : L = M) :
    ∃ e : (ℂ ⧸ L.toAddSubgroup) ≃+ (ℂ ⧸ M.toAddSubgroup),
      ∀ z, e (QuotientAddGroup.mk' L.toAddSubgroup z) =
        QuotientAddGroup.mk' M.toAddSubgroup z := by
  subst M
  exact ⟨AddEquiv.refl _, fun _ => rfl⟩

theorem class_equiv : Specs.FourVolumeAnalysis.AN04.PositivePeriods.class_equiv := by
  intro a b c h
  obtain ⟨e, he⟩ := matching_classes _ _ h
  have hp : ∀ z, e (projection a c z) = projection a b z := he
  refine ⟨e, hp, ?_, ?_⟩
  · intro S
    rw [Set.image_image]
    simp only [hp]
  · intro s g
    exact Finset.sum_map _ _ _

theorem lattice_sums : Specs.FourVolumeAnalysis.AN04.PositivePeriods.lattice_sums := by
  intro a b c h A _ _ f
  rw [h]
  exact ⟨rfl, rfl⟩

end FourVolumeAnalysis.AN04.PositivePeriods

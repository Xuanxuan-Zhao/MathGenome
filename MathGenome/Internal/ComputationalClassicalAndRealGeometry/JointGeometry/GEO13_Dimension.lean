import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OMin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension

namespace JointGeometry.GEO13

universe u v w i

noncomputable section

abbrev familyFiber := @Specs.JointGeometry.GEO13_Dimension.familyFiber
abbrev restrictFamily := @Specs.JointGeometry.GEO13_Dimension.restrictFamily
abbrev mapFiber := @Specs.JointGeometry.GEO13_Dimension.mapFiber
abbrev AdmitsDefinableInjection := @Specs.JointGeometry.GEO13_Dimension.AdmitsDefinableInjection
abbrev intrinsicDimension := @Specs.JointGeometry.GEO13_Dimension.intrinsicDimension

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable (E : Expansion.{u, v, w} F) {ι : Type i} [Finite ι]

@[simp]
theorem intrinsicDimension_empty : intrinsicDimension E (∅ : Set (ι → F)) = ⊥ := by
  have h : {d | AdmitsDefinableInjection E (∅ : Set (ι → F)) d} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro d ⟨f, _, _, hf⟩
    exact hf ⟨fun _ => 0, Set.mem_univ _⟩
  unfold intrinsicDimension Specs.JointGeometry.GEO13_Dimension.intrinsicDimension
  rw [h, Set.image_empty, csSup_empty]

theorem intrinsicDimension_eq_of_isGreatest (X : Set (ι → F)) {d : ℕ}
    (hd : IsGreatest {k | AdmitsDefinableInjection E X k} d) :
    intrinsicDimension E X = (d : WithBot ℕ) := by
  unfold intrinsicDimension Specs.JointGeometry.GEO13_Dimension.intrinsicDimension
  have hmax : IsGreatest
      ((fun k : ℕ => (k : WithBot ℕ)) '' {k | AdmitsDefinableInjection E X k})
      (d : WithBot ℕ) := by
    refine ⟨⟨d, hd.1, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact WithBot.coe_le_coe.mpr (hd.2 hk)
  exact hmax.isLUB.csSup_eq ⟨_, hmax.1⟩

end

end JointGeometry.GEO13

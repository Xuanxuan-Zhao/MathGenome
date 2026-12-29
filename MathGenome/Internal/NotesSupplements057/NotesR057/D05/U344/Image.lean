import MathGenome.Internal.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. Exterior images via the surjection onto the actual range. -/
namespace NotesR057.D05.U344

open D05.M15.WedgeSign.KernelRank

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem exteriorImage (f : V →ₗ[K] W) :
    (ExteriorAlgebra.map f).range = (ExteriorAlgebra.map (LinearMap.range f).subtype).range := by
  rw [← exterior_map_range_factor f]
  exact SetLike.coe_injective
    ((ExteriorAlgebra.map_surjective_iff.mpr f.surjective_rangeRestrict).range_comp
      (ExteriorAlgebra.map (LinearMap.range f).subtype))

theorem powerImage (f : V →ₗ[K] W) (p : ℕ) :
    LinearMap.range (exteriorPower.map p f) =
      LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype) := by
  rw [show exteriorPower.map p f = _ from
    exteriorPower.map_comp (n := p) f.rangeRestrict (LinearMap.range f).subtype]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (exteriorPower.map_surjective f.surjective_rangeRestrict))

theorem exteriorSubtype_injective (S : Submodule K W) :
    Function.Injective (ExteriorAlgebra.map S.subtype) :=
  image_embedding S

theorem powerSubtype_injective (S : Submodule K W) (p : ℕ) :
    Function.Injective (exteriorPower.map p S.subtype) :=
  exteriorPower.map_injective_field S.subtype_injective

end NotesR057.D05.U344

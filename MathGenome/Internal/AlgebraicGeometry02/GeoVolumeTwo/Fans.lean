import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Fans

noncomputable section
namespace GeoVolumeTwo.Fans
universe u v

abbrev IsLattice := @Toric.IsLattice.{u}
abbrev Character := @Toric.Character.{u}
abbrev RealSpace := @Toric.RealSpace.{u}
abbrev RealDual := @Toric.RealDual.{u}
abbrev toReal := @Toric.toReal.{u}
abbrev extendCharacter := @Toric.extendCharacter.{u}
abbrev pairing := @Toric.pairing.{u}
abbrev realMap := @Toric.realMap.{u, v}
abbrev positiveSpan := @Toric.positiveSpan.{u}
abbrev RationalPolyhedral := @Toric.RationalPolyhedral.{u}
abbrev StronglyConvex := @Toric.StronglyConvex.{u}
abbrev IsCone := @Toric.IsCone.{u}
abbrev dualCone := @Toric.dualCone.{u}
abbrev FaceOf := @Toric.FaceOf.{u}
abbrev relint := @Toric.relint.{u}
abbrev ray := @Toric.ray.{u}
abbrev Primitive := @Toric.Primitive.{u}
abbrev primitiveRays := @Toric.primitiveRays.{u}
abbrev Simplicial := @Toric.Simplicial.{u}
abbrev Regular := @Toric.Regular.{u}
abbrev spanLattice := @Toric.spanLattice.{u}
abbrev multiplicity := @Toric.multiplicity.{u}
abbrev chartMonoid := @Toric.chartMonoid.{u}
abbrev FanAxioms := @Toric.FanAxioms.{u}
abbrev IsFan := @Toric.IsFan.{u}
abbrev support := @Toric.support.{u}
abbrev star := @Toric.star.{u}
abbrev Compatible := @Toric.Compatible.{u, v}
abbrev Subdivides := @Toric.Subdivides.{u}

end GeoVolumeTwo.Fans

namespace GeoVolumeTwo.Toric
variable {N : Type*} [AddCommGroup N]

@[simp] theorem pairing_lattice (m : Character N) (x : N) :
    pairing (extendCharacter N m) (toReal N x) = (m x : ℝ) := by
  change (m x) • (1 : ℝ) = _
  simp

@[simp] theorem chartMonoid_zero :
    chartMonoid ({0} : Set (RealSpace N)) = ⊤ := by
  apply top_unique
  intro m _
  change extendCharacter N m ∈ dualCone ({0} : Set (RealSpace N))
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  simp [pairing]

theorem Subdivides.support_eq {Δ Γ : Set (Set (RealSpace N))} (h : Subdivides Δ Γ) :
    support Δ = support Γ := by
  apply Set.Subset.antisymm
  · rintro x ⟨σ, hσ, hx⟩
    obtain ⟨τ, hτ, hστ⟩ := h.1 σ hσ
    exact ⟨τ, hτ, hστ hx⟩
  · rintro x ⟨τ, hτ, hx⟩
    obtain ⟨σ, hσ, _, hmem⟩ := h.2 τ hτ x hx
    exact ⟨σ, hσ, hmem⟩

end GeoVolumeTwo.Toric

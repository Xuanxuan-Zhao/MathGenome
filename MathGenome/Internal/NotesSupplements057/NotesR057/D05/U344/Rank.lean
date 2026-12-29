import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Image
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! R057-D05-344. Rank via the exterior power of the actual image. -/
namespace NotesR057.D05.U344

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem powerRank (f : V →ₗ[K] W) [FiniteDimensional K (LinearMap.range f)] (p : ℕ) :
    FiniteDimensional K (LinearMap.range (exteriorPower.map p f)) ∧
    Module.finrank K (LinearMap.range (exteriorPower.map p f)) =
      (Module.finrank K (LinearMap.range f)).choose p := by
  rw [powerImage f p]
  refine ⟨inferInstance, ?_⟩
  rw [LinearMap.finrank_range_of_inj (powerSubtype_injective (LinearMap.range f) p)]
  exact D05.M15.ExteriorBasis.dimension p

theorem powerAboveRank (f : V →ₗ[K] W) [FiniteDimensional K (LinearMap.range f)] (p : ℕ)
    (hp : Module.finrank K (LinearMap.range f) < p) : exteriorPower.map p f = 0 := by
  obtain ⟨hfin, hr⟩ := powerRank f p
  apply LinearMap.range_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  rw [hr, Nat.choose_eq_zero_of_lt hp]

theorem powerZero (f : V →ₗ[K] W) :
    (exteriorPower.zeroEquiv K W).comp (exteriorPower.map 0 f) = exteriorPower.zeroEquiv K V ∧
    ExteriorAlgebra.map f 1 = 1 ∧
    FiniteDimensional K (LinearMap.range (exteriorPower.map 0 f)) ∧
    Module.finrank K (LinearMap.range (exteriorPower.map 0 f)) = 1 := by
  have hn := exteriorPower.zeroEquiv_naturality f
  have hi : Function.Injective (exteriorPower.map 0 f) := by
    intro x y h
    apply (exteriorPower.zeroEquiv K V).injective
    change (exteriorPower.zeroEquiv K V).toLinearMap x =
      (exteriorPower.zeroEquiv K V).toLinearMap y
    rw [← hn, LinearMap.comp_apply, LinearMap.comp_apply, h]
  have := Module.Finite.equiv (exteriorPower.zeroEquiv K V).symm
  refine ⟨hn, D05.M15.WedgeSign.KernelRank.fixes_unit f, inferInstance, ?_⟩
  rw [LinearMap.finrank_range_of_inj hi, (exteriorPower.zeroEquiv K V).finrank_eq,
    Module.finrank_self]

theorem coordinateExample (K : Type*) [Field K] :
    let f : (ℕ →₀ K) →ₗ[K] K := Finsupp.lapply 0
    ¬ FiniteDimensional K (ℕ →₀ K) ∧ Function.Surjective f ∧ f ≠ 0 ∧
    FiniteDimensional K (LinearMap.range f) ∧ Module.finrank K (LinearMap.range f) = 1 ∧
    ∀ p : ℕ, FiniteDimensional K (LinearMap.range (exteriorPower.map p f)) ∧
      Module.finrank K (LinearMap.range (exteriorPower.map p f)) = Nat.choose 1 p := by
  intro f
  have hs : Function.Surjective f := fun x =>
    ⟨Finsupp.single 0 x, Finsupp.single_eq_same⟩
  have hr : Module.finrank K (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self]
  refine ⟨?_, hs, ?_, inferInstance, hr, fun p => ?_⟩
  · intro h
    have : Finite ℕ := Module.Finite.finite_basis
      (Finsupp.basisSingleOne : Module.Basis ℕ K (ℕ →₀ K))
    exact not_finite ℕ
  · intro h
    obtain ⟨x, hx⟩ := hs 1
    rw [h, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  · exact ⟨(powerRank f p).1, (powerRank f p).2.trans (by rw [hr])⟩

end NotesR057.D05.U344

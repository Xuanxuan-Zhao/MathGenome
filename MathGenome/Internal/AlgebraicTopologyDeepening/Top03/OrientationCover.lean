import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationCover
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientedCoverManifold

/-! Proposition 2.6, the orientation cover and sign system. -/

open P202Specs.LocalOrientation
open scoped TensorProduct

universe u

namespace Top03.OrientationCover

open OrientationSignSystem

private theorem pairing_on_generator {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Manifold n M) (x : M) (g : IntegralFiber A x) :
    pairing n x (g.val ⊗ₜ[ℤ] g.val) = 1 := by
  simpa using pairingFormula A x g 1 1

set_option backward.isDefEq.respectTransparency false in
private theorem pairing_eq_of_normalization {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Manifold n M) (x : M) (q : (fiber n x ⊗[ℤ] fiber n x) →ₗ[ℤ] ℤ)
    (hq : ∀ g : IntegralFiber A x, q (g.val ⊗ₜ[ℤ] g.val) = 1) :
    q = pairing n x := by
  obtain ⟨e⟩ := (doubleCover A).2 x
  obtain ⟨g, hg⟩ := e.symm false
  have hqg : q (g ⊗ₜ[ℤ] g) = 1 := hq ⟨g, hg⟩
  have hpg : pairing n x (g ⊗ₜ[ℤ] g) = 1 := pairing_on_generator A x ⟨g, hg⟩
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨r, rfl⟩ := hg.surjective a
    obtain ⟨s, rfl⟩ := hg.surjective b
    have ht := TensorProduct.smul_tmul_smul r s g g
    have hsmul := int_smul_eq_zsmul
      (TensorProduct.instModule : Module ℤ (fiber n x ⊗[ℤ] fiber n x))
      (r * s) (g ⊗ₜ[ℤ] g)
    rw [ht.trans hsmul]
    simp only [map_zsmul, hqg, hpg]

/-- The orientation cover and sign system for a closed connected manifold. -/
theorem orientationCover : Top03Specs.OrientationCover.orientationCover.{u} := by
  intro n M _ _ _ A
  refine ⟨rankOne A, doubleCover A, fun p g => liftsUniquely A p g,
    fun γ => transportUnique A γ, systemTransport A, ?_,
    pairingMorphismFormula A, fun γ a b => pairingInvariant A γ a b, ?_⟩
  · have hp := OrientedCoverManifold.projectionContinuous A
    obtain ⟨hs, hi, hfiber⟩ := swapsSheets A
    obtain ⟨A', hA', _⟩ := OrientedCoverManifold.manifold A
    obtain ⟨o, ho, huniq⟩ := OrientedCoverManifold.orientation A hp A' hA'
    obtain ⟨_, _, hswap⟩ := OrientedCoverManifold.reversesOrientation A hp A' o ho
    exact ⟨hp, hs, hi, hfiber, OrientedCoverManifold.localComparison A hp,
      OrientedCoverManifold.compact A, A', hA', o, ⟨ho, hswap⟩,
      fun o' ho' => huniq o' ho'.1⟩
  · exact fun x => ⟨pairing_on_generator A x, fun q => pairing_eq_of_normalization A x q,
      pairingPerfect A x⟩

end Top03.OrientationCover

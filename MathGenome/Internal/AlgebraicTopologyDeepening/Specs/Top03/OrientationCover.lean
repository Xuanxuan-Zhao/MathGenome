import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientedCoverManifold

/-! Proposition 2.6, the orientation cover and sign system. -/

open CategoryTheory
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.OrientationSignSystem Top03Specs.OrientedCoverManifold
open scoped TensorProduct

universe u

namespace Top03Specs.OrientationCover

/-- The signed local homology cover of a closed connected manifold, its
orientation system, its tautological orientation, and the integral pairing. -/
def orientationCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M),
    (∀ x : M, Nonempty (fiber n x ≃ₗ[ℤ] ℤ)) ∧
    (P202Specs.Topology.Covering (projection A) ∧
      ∀ x : M, Nonempty (IntegralFiber A x ≃ Bool)) ∧
    (∀ {x y : M} (p : Path x y) (g : IntegralFiber A x), ∃! L, Lifts A p g L) ∧
    (∀ {x y : M} (γ : Path.Homotopic.Quotient x y),
      Realizes A γ (classMap A γ) ∧ ∀ T, Realizes A γ T → T = classMap A γ) ∧
    (∃ h : ∀ x, LocalSystem.fiber (system A) x = fiber n x,
      ∀ {x y : M} (γ : Path.Homotopic.Quotient x y) (a : LocalSystem.fiber (system A) x),
        fiberIso A y (h y) (LocalSystem.transport (system A) γ a) =
          classMap A γ (fiberIso A x (h x) a)) ∧
    (∃ (hp : Continuous (projection A)) (hs : Continuous (sheetSwap A))
        (hi : Function.Involutive (sheetSwap A)),
      (∀ z : IntegralCover A, projection A (sheetSwap A z) = projection A z ∧
        sheetSwap A z ≠ z ∧
        ∀ w : IntegralCover A, projection A w = projection A z → w = z ∨ w = sheetSwap A z) ∧
      (∀ (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n)
        (e : OpenPartialHomeomorph (IntegralCover A) M), IsSignedSheet B g e →
        ∀ (h : Set.InjOn (projection A) e.source) (z : e.source),
          IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (openLocalInclusion e.source z)) ∧
          IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
            (sheetProjectionPair A e.source hp h z))) ∧
      CompactSpace (IntegralCover A) ∧
      ∃ A' : Manifold n (IntegralCover A), A'.atlas = liftedAtlas A ∧
        ∃! o : Orientation ℤ A', LiftsGenerator A hp o.val ∧
          ∀ z, swapLocal A hs hi.injective z (o.val z) = -(o.val (sheetSwap A z))) ∧
    IsPairingMorphism A (pairingMorphism A) ∧
    (∀ {x y : M} (γ : Path.Homotopic.Quotient x y) (a b : fiber n x),
      pairing n y (classMap A γ a ⊗ₜ[ℤ] classMap A γ b) =
        pairing n x (a ⊗ₜ[ℤ] b)) ∧
    ∀ x : M,
      (∀ g : IntegralFiber A x, pairing n x (g.val ⊗ₜ[ℤ] g.val) = 1) ∧
      (∀ q : (fiber n x ⊗[ℤ] fiber n x) →ₗ[ℤ] ℤ,
        (∀ g : IntegralFiber A x, q (g.val ⊗ₜ[ℤ] g.val) = 1) → q = pairing n x) ∧
      Function.Bijective (bilinear n x)

end Top03Specs.OrientationCover

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra

noncomputable section

namespace JointGeometry.MOCoalgebra.Specs.FiniteCrossSuspension

open JointGeometry.Spectra.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)

def finiteCrossSuspensionLeft : Prop :=
    ∀ {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair (n + 1) m (1 + N) L))
    (hf : ∀ t x y, f (suspMk _ t (smashClass x y)) =
      smashClass (r.structureMap n N (suspMk _ t x)) y),
      ∀ (p q : ℕ)
        (s : Reduced (T n N) p ≃ₗ[F₂] Reduced (suspension (T n N)) ((p : ℤ) + 1))
        (t : Reduced (StagePair n m N L) (↑(p + q) : ℤ) ≃ₗ[F₂]
          Reduced (suspension (StagePair n m N L)) ((↑(p + q) : ℤ) + 1)),
      IsSuspension W (T n N) p s → IsSuspension W (StagePair n m N L) (↑(p + q) : ℤ) t →
      ∀ a : Reduced (T n N) p, ∀ b : Reduced (T m L) q,
      ∀ a' : Reduced (T (n + 1) (1 + N)) (↑(p + 1) : ℤ),
        s a = pullback F₂ _ (r.structureMap n N)
          (degreeCast (T (n + 1) (1 + N)) (Nat.cast_add p 1) a') →
        t (e.cross n m N L p q a b) =
          pullback F₂ _ f (degreeCast (StagePair (n + 1) m (1 + N) L) (by omega)
            (e.cross (n + 1) m (1 + N) L (p + 1) q a' b))

def finiteCrossSuspensionRight : Prop :=
    ∀ {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m + 1) N (1 + L)))
    (hf : ∀ t x y, f (suspMk _ t (smashClass x y)) =
      smashClass x (r.structureMap m L (suspMk _ t y))),
      ∀ (p q : ℕ)
        (s : Reduced (T m L) q ≃ₗ[F₂] Reduced (suspension (T m L)) ((q : ℤ) + 1))
        (t : Reduced (StagePair n m N L) (↑(p + q) : ℤ) ≃ₗ[F₂]
          Reduced (suspension (StagePair n m N L)) ((↑(p + q) : ℤ) + 1)),
      IsSuspension W (T m L) q s → IsSuspension W (StagePair n m N L) (↑(p + q) : ℤ) t →
      ∀ a : Reduced (T n N) p, ∀ b : Reduced (T m L) q,
      ∀ b' : Reduced (T (m + 1) (1 + L)) (↑(q + 1) : ℤ),
        s b = pullback F₂ _ (r.structureMap m L)
          (degreeCast (T (m + 1) (1 + L)) (Nat.cast_add q 1) b') →
        t (e.cross n m N L p q a b) =
          pullback F₂ _ f (degreeCast (StagePair n (m + 1) N (1 + L)) (by omega)
            (e.cross n (m + 1) N (1 + L) p (q + 1) a b'))

end JointGeometry.MOCoalgebra.Specs.FiniteCrossSuspension

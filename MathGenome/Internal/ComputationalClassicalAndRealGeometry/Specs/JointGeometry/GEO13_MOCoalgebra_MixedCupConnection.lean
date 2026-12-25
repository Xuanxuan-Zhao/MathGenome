import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

noncomputable section

open CategoryTheory Opposite HomologicalComplex

universe w

namespace JointGeometry.MOCoalgebra.Specs

open Homology.Specs (Pair HC HCR cup cochainCup)
open P202Specs.CohomologyPairs (ordinaryCochains ordinaryCochainFunctor relativeCochains relativeToAbsolute)
open P202Specs.CupProduct (cocycleValue hPullback)
open P202Specs.RelativeCupProduct (relativeCocycleValue relativePullback forget)
open P202Specs.ChainLES (connecting)

local notation "𝔽" => ZMod 2
local notation "C" => ordinaryCochains 𝔽 𝔽
local notation "R" => relativeCochains 𝔽 𝔽

/-- The ordinary relative cup with a chosen absolute cocycle, compatible with
the positive connecting map of the singular cochain sequence of every pair. -/
structure MixedCupProduct where
  product (P : Pair.{w}) (p q : ℕ) (b : (C P.space).cycles (q : ℤ)) :
    HCR 𝔽 P p →ₗ[𝔽] HCR 𝔽 P ((p + q : ℕ) : ℤ)
  represents (P : Pair.{w}) (p q : ℕ) (a : (R P).cycles (p : ℤ))
      (b : (C P.space).cycles (q : ℤ)) :
    ∃ c : (R P).cycles ((p + q : ℕ) : ℤ),
      relativeCocycleValue 𝔽 P (p + q) c =
        cochainCup 𝔽 P.space p q (relativeCocycleValue 𝔽 P p a)
          (cocycleValue 𝔽 P.space q b) ∧
      product P p q b ((R P).homologyπ (p : ℤ) a) =
        (R P).homologyπ ((p + q : ℕ) : ℤ) c
  natural {P Q : Pair.{w}} (f : P ⟶ Q) (p q : ℕ) (a : HCR 𝔽 Q p)
      (b : (C Q.space).cycles (q : ℤ)) :
    relativePullback 𝔽 f (p + q) (product Q p q b a) =
      product P p q (cyclesMap ((ordinaryCochainFunctor 𝔽 𝔽).map f.map.op) (q : ℤ) b)
        (relativePullback 𝔽 f p a)
  forget_product (P : Pair.{w}) (p q : ℕ) (a : HCR 𝔽 P p)
      (b : (C P.space).cycles (q : ℤ)) :
    forget 𝔽 P (p + q) (product P p q b a) =
      cup 𝔽 P.space p q (forget 𝔽 P p a) ((C P.space).homologyπ (q : ℤ) b)
  connecting_product (P : Pair.{w}) (p q : ℕ) (a : HC 𝔽 P.sub p)
      (b : (C P.space).cycles (q : ℤ)) :
    connecting (P202.CohomologyPairs.short_exact 𝔽 𝔽 P)
      ((p + q : ℕ) : ℤ) ((p + 1 + q : ℕ) : ℤ) (by simp [add_right_comm])
      (cup 𝔽 P.sub p q a (hPullback 𝔽 P.inclusion q ((C P.space).homologyπ (q : ℤ) b))) =
    product P (p + 1) q b
      (connecting (P202.CohomologyPairs.short_exact 𝔽 𝔽 P)
        (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) a)

def mixedCupProduct_exists_type : Prop := Nonempty MixedCupProduct.{w}

end JointGeometry.MOCoalgebra.Specs

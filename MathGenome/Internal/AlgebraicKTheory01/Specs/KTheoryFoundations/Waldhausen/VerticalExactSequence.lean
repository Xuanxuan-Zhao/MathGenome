import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.RelativeCofibrations

/-! Lifting an exact natural cofibration sequence to a stage of the S-construction. -/

noncomputable section

open CategoryTheory
open KTheoryFoundations.Waldhausen (WaldhausenStructure)
open KTheoryFoundations.Waldhausen.SConstructionSpec (S mapSStrict)
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec (IsRelativeStructure)

universe u

namespace KTheoryFoundations.Waldhausen.VerticalExactSequenceSpec

local notation "ExactFunctor" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor
local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "Sequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {W : WaldhausenStructure C} {V : WaldhausenStructure D}

/-- The induced transformation on quotient diagrams, evaluated interval by interval. -/
def mapTransformation {F G : ExactFunctor W V}
    (i : F.val ⟶ G.val) (hF : F.val.obj W.zero = V.zero)
    (hG : G.val.obj W.zero = V.zero) (n : ℕ) :
    mapSStrict W V F.val F.property hF n ⟶ mapSStrict W V G.val G.property hG n where
  app A := ⟨Functor.whiskerLeft A.obj i⟩
  naturality _ _ f := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun t => i.naturality (f.hom.app t))

def mapTransformationType := type_of% (@mapTransformation)

/-- Exact sequences remain exact at every S-stage with the relative Waldhausen
structures, given exactness of the three induced functors for those structures. -/
def MapExactSequence : Prop :=
  ∀ {C D : Type u} [SmallCategory C] [SmallCategory D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (n : ℕ) (Wn : WaldhausenStructure (S W n)) (Vn : WaldhausenStructure (S V n)),
    IsRelativeStructure W n Wn → IsRelativeStructure V n Vn →
    ∀ {F G H : ExactFunctor W V} (i : F.val ⟶ G.val) (p : G.val ⟶ H.val),
    @_root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence _ _ _ _ W V F G H i p →
    ∀ (hF : F.val.obj W.zero = V.zero) (hG : G.val.obj W.zero = V.zero)
      (hH : H.val.obj W.zero = V.zero)
      (eF : Exact Wn Vn (mapSStrict W V F.val F.property hF n))
      (eG : Exact Wn Vn (mapSStrict W V G.val G.property hG n))
      (eH : Exact Wn Vn (mapSStrict W V H.val H.property hH n)),
    @_root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence _ _ _ _ Wn Vn ⟨_, eF⟩ ⟨_, eG⟩ ⟨_, eH⟩
      (mapTransformation i hF hG n) (mapTransformation p hG hH n)

end KTheoryFoundations.Waldhausen.VerticalExactSequenceSpec

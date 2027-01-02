import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_12

noncomputable section
open JointTopology JointTopology.Bundles LineClass LineSpaces P202.Cellular
namespace IndexGeometry.TOP05.LineSpec

/-- Pullbacks exhaust all complex lines and their isomorphism classes
correspond exactly to free homotopy classes. -/
def Universal (L : VBundle ℂ (Infinite ℂ)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X],
    (∀ V : VBundle ℂ X, V.rank = 1 →
      ∃ f : C(X,Infinite ℂ), Nonempty (V.Iso (L.pullback f))) ∧
    ∀ f g : C(X,Infinite ℂ), Nonempty ((L.pullback f).Iso (L.pullback g)) ↔ f.Homotopic g

/-- The same first Chern class works for both universal-line conventions.
The fundamental cycle uses the real then imaginary coordinate orientation. -/
def classification : Prop :=
  Nonempty (CWStructure (Infinite ℂ)) ∧ Nonempty (CWStructure CP) ∧
  ∃ (a : H ℤ 2 (Infinite ℂ)) (c : Classifier ℂ ℤ 2),
    Classifies a c ∧ AdditiveLaws c ∧
    ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 a) g = -1 ∧
      eval (res ℂ ℤ 2 (-a)) g = 1 ∧
      ∀ T : VBundle ℂ (Infinite ℂ), Taut T → ∀ h : T.rank = 1,
        Universal T ∧ Universal T.dual ∧
        ∃ d : T.dual.rank = 1,
          (∀ [CWStructure (Infinite ℂ)], c T h = a ∧ c T.dual d = -a) ∧
          (∀ {X : Type} [TopologicalSpace X] [CWStructure X] (f : C(X,Infinite ℂ)),
            c (T.dual.pullback f) d = pull f (-a)) ∧
          ∀ [CWStructure CP], eval (c (T.dual.pullback (incl ℂ)) d) g = 1 ∧
            ∃ k : (T.pullback (incl ℂ)).dual.rank = 1,
              eval (c (T.pullback (incl ℂ)).dual k) g = 1

end IndexGeometry.TOP05.LineSpec

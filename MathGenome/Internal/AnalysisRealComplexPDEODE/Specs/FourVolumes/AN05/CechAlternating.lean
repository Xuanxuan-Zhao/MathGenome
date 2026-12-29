import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechDescent

open TopologicalSpace
universe u
namespace FourVolumes.AN05.Cech.Choice

def alternatingType : Prop :=
  ∀ {X : TopCat.{u}} (U : Cover X) (A : AbSheaf X) (k : ℕ)
    (P : (W : Opens X) → List (Idx U) → Sec A W → Prop),
    (∀ W T (h : T ≤ W) l x, Fits U W l → P W l x → P T l (res A h x)) →
    (∀ W (s : List (Idx U)) (i j : Idx U) t x, Fits U W (s ++ i :: j :: t) →
      P W (s ++ i :: j :: t) x → P W (s ++ j :: i :: t) (-x)) →
    (∀ W l, Fits U W l → (l.length ≠ k ∨ ¬l.Nodup) → P W l 0) →
    (∀ l : List (Idx U), l.length = k → l.Nodup → ∃ x, P (⨅ i ∈ l, U.sets i) l x) →
    ∃ a : Raw U A, Good k a ∧ ∀ W l, Fits U W l → P W l (a W l)

end FourVolumes.AN05.Cech.Choice

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteLogic

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def finiteRankTypes_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)] (q m : ℕ),
    Set.Finite {t : Set (TupleFormula L m) |
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (_ : Nonempty M)
        (a : Fin m → M), rankType_value L q a = t}

def characteristicFormula_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (q : ℕ) {m : ℕ} (a : Fin m → M),
    ∃ p : TupleFormula L m, quantifierRank_value p ≤ q ∧
      ∀ {N : Type z} [L.Structure N] [Finite N] [Nonempty N] (b : Fin m → N),
        p.Realize b ↔ rankType_value L q a = rankType_value L q b

def efWin_iff_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N]
    (q : ℕ) {m : ℕ} (a : Fin m → M) (b : Fin m → N),
    efWin_value L q a b ↔ ∀ p : TupleFormula L m, quantifierRank_value p ≤ q →
      (p.Realize a ↔ p.Realize b)

def efWin_sentences_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : Type w) [L.Structure M] [Finite M] [Nonempty M]
    (N : Type z) [L.Structure N] [Finite N] [Nonempty N] (q : ℕ),
    efWin_value L q (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ p : L.Sentence, quantifierRank_value p ≤ q → (M ⊨ p ↔ N ⊨ p)

end Specs.JointFoundations.FND03

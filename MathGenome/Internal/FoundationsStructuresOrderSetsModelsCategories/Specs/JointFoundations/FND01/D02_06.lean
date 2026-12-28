import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PairQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_05

universe u v
namespace JointFoundations.FND01.D02_06.Specs
open Polynomial AdjoinRoot PairQuotientSpecs

def model (F : Type u) [Field F] : Prop :=
  (∃! e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F, e (root (modulus F)) = Pair.i F) ∧
  ∀ e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F, e (root (modulus F)) = Pair.i F →
    ∃ s : AdjoinRoot (modulus F) ≃ₐ[F] AdjoinRoot (modulus F),
      Function.Involutive s ∧
      (∀ p : F[X], s (mk (modulus F) p) = mk (modulus F) (p.comp (-X))) ∧
      ∀ z, e (s z) = Pair.conj F (e z)

def square {F : Type u} {G : Type v} [Field F] [Field G] (σ : F ≃+* G) : Prop :=
  ∃ (q : AdjoinRoot (modulus F) ≃+* AdjoinRoot (modulus G)) (t : Pair F ≃+* Pair G),
    (∀ p : F[X], q (mk (modulus F) p) = mk (modulus G) (p.map σ.toRingHom)) ∧
    (∀ z : Pair F, Pair.coords G (t z) = (σ z.re, σ z.im)) ∧
    ∀ (e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F)
      (d : AdjoinRoot (modulus G) ≃ₐ[G] Pair G),
      e (root (modulus F)) = Pair.i F → d (root (modulus G)) = Pair.i G →
      ∀ z, d (q z) = t (e z)

def naturality : Prop :=
  ∀ (F : Type u) (G : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field G] [LinearOrder G] [IsStrictOrderedRing G],
    HasSuprema F → HasSuprema G → model F ∧ model G ∧
    ∃ σ : F ≃+*o G, D02_05.Specs.comparisonProperties σ ∧ square σ.toRingEquiv

def cauchyDedekind : Prop :=
  HasSuprema ℝ ∧ model ℝ ∧
  ∃ (f : Field D) (o : LinearOrder D),
    letI : Field D := f
    letI : LinearOrder D := o
    letI : PartialOrder D := o.toPartialOrder
    letI : Preorder D := o.toPreorder
    letI : LE D := o.toLE
    letI : LT D := o.toLT
    ∃ h : IsStrictOrderedRing D,
      letI : IsStrictOrderedRing D := h
      (∀ A B : D, A ≤ B ↔ A.val ⊆ B.val) ∧ @HasSuprema D f o h ∧ model D ∧
      ∃ σ : ℝ ≃+*o D, (∀ x, (σ x).val = lowerCut x) ∧
        D02_05.Specs.comparisonProperties σ ∧ square σ.toRingEquiv

end JointFoundations.FND01.D02_06.Specs

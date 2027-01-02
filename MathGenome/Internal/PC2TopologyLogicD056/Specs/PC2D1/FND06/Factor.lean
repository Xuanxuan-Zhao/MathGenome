import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a1

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u w
namespace PC2D1.FND06.Factor
noncomputable section
variable {V : Type u} {B : Base V V} {M : Set V}

def Trace (h : V → M) (E : Short B) :=
  ∀ (X : B.Input) (a : V), Names a X.val →
    ∀ b : B.Lg, b ∈ E.image X ↔ B.r b.val (h a).val

/-- Exact membership diagram for a subset of the support in the seed coordinates. -/
def Present (E : Short B) (rank : Rep B → Ordinal.{w}) (I : Fn B) (A : V) :=
  ∃ x, ∀ y, edge E rank y x ↔
    ∃ b : B.Lg, B.r b.val A ∧ y = name E rank (I,b)

def Agreement [Nonempty V] (h : V → M) (E : Short B) (rank : Rep B → Ordinal.{w})
    (j : V → Ult E rank) (I : Fn B) (k : Ult E rank → M) :=
  Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support) →
  ∀ R D, Core.hierarchy B.r R D → Reflection.Def₂ B.r R →
  ∀ K L, D B.κ K → D B.support L → (∀ x, B.r x L → x ∈ M) →
    (∀ x, B.r x L → ∃ y, (k y).val = x) ∧
    (∀ A, Core.boolSubset B.r A K → ∀ x, B.r x L → ∀ y, (k y).val = x →
      (edge E rank y (j A) ↔ B.r x (h A).val)) ∧
    (∀ ξ, B.r ξ B.support → ∀ A, Core.boolSubset B.r A ξ → Present E rank I A) ∧
    ∃ A, Core.boolSubset B.r A B.support ∧ ¬ Present E rank I A

structure Factorization [Nonempty V] (h : V → M) (E : Short B)
    (rank : Rep B → Ordinal.{w}) (j : V → Ult E rank) (I : Fn B)
    (k : Ult E rank → M) : Prop where
  seeds : SeedOrdinal.Conclusions E rank j I
  elementaryJ :
    letI : Nonempty (Ult E rank) := ⟨j B.κ⟩
    SetTheory.elementary B.r (edge E rank) j
  elementaryK :
    letI : Nonempty (Ult E rank) := ⟨j B.κ⟩
    letI : Nonempty M := ⟨h B.κ⟩
    SetTheory.elementary (edge E rank) (fun x y : M => B.r x.val y.val) k
  eval : ∀ (f : Fn B) (b : B.Lg) z, Core.graphValue B.r (h f.val).val b.val z ↔
    z = (k (name E rank (f,b))).val
  fixes : ∀ b, (k (name E rank (I,b))).val = b.val
  commutes : ∀ x, k (j x) = h x
  coded : ∀ A, (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) →
    ∃ g, Core.graphOn B.r g A ∧ ∀ p y, Core.graphValue B.r g p y ↔
      B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = (k (name E rank x)).val
  agreement : Agreement h E rank j I k

def expected : Prop :=
  ∀ {V : Type u} [Nonempty V] {B : Base V V}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ (M : Set V) (h : V → M),
    Core.classEmbedding B.r M h → Core.criticalPoint B.r M h B.κ →
    (B.support = (h B.κ).val ∨ B.r B.support (h B.κ).val) →
    ∃ E : Extender B, Trace h E.toShort ∧ Fragment B ∧
      ∀ rank : Rep B → Ordinal.{w}, ClassCodes E.toShort rank ∧
        ∃ j I k, Factorization h E.toShort rank j I k
end
end PC2D1.FND06.Factor

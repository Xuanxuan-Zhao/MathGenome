import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_02

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
namespace Specs.JointFoundations.FND02

def forcedCut (C : Atomic.Codes) (N : Names.Codes) {n : ℕ}
    (φ : Form (Option (Fin n))) (M : ZFSet.{u}) [Nonempty ↥M]
    (P R : ↥M) (G W : ZFSet.{u}) [Nonempty ↥W] :=
  let E := inner Vmem M
  ∀ (τ : ↥M) (v : Fin n → ↥M), name Vmem N P.val τ.val →
    (∀ i, name Vmem N P.val (v i).val) →
    ∃ b : ↥M, name Vmem N P.val b.val ∧
      (∀ z : ↥M, E z b ↔ ∃ s q : ↥M, kuratowski E s q z ∧ E q P ∧
        (∃ p, graphValue E τ s p ∧ stronger E R q p) ∧
        forces E C P R Set.univ (fun i => i.elim s v) (parse φ) Fin.elim0 q) ∧
      ∀ (a : ↥W) (w : Fin n → ↥W), val Vmem N G τ.val a.val →
        (∀ i, val Vmem N G (v i).val (w i).val) →
        ∃ y : ↥W, val Vmem N G b.val y.val ∧ ∀ t : ↥W,
          t.val ∈ y.val ↔ t.val ∈ a.val ∧
            satisfies (inner Vmem W) φ (fun i => i.elim t w)

def basicResult (C : Atomic.Codes) (N : Names.Codes) {n : ℕ}
    (φ : Form (Option (Fin n))) (f : Form (Params (Option (Fin n))))
    (M : ZFSet.{u}) [Nonempty ↥M] :=
  extensionFacts N M ∧ forcingConclusion C N φ f M ∧
  ∀ (P R : ↥M) (o G : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G →
    ∀ (W : ZFSet.{u}) [Nonempty ↥W],
      (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
      forcedCut C N φ M P R G W ∧
      ∀ σ ∈ ({extensionalityAx, emptySetAx, foundationAx, infinityAx, pairingAx,
        unionAx, powerSetAx, separation φ} : L.Theory), satisfies (inner Vmem W) σ default

def extensionBasic_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ {n : ℕ} (φ : Form (Option (Fin n))),
      ∃ (f : Form (Params (Option (Fin n)))) (S : Finset L.Sentence),
        (S : L.Theory) ⊆ ZF ∧ ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
          (modelsZF (inner Vmem M) → basicResult C N φ f M) ∧
          ((∀ σ ∈ S, satisfies (inner Vmem M) σ default) → basicResult C N φ f M)

end Specs.JointFoundations.FND02

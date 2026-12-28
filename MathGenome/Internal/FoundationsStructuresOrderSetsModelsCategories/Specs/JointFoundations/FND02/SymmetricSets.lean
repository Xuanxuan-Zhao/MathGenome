import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricTruth

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.Reduction
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.SymmetricSets

def fragment (σ : L.Sentence) :=
  σ = extensionalityAx ∨ σ = emptySetAx ∨ σ = pairingAx ∨ σ = unionAx ∨
  σ = powerSetAx ∨ σ = infinityAx ∨ σ = foundationAx ∨
  ∃ n, ∃ φ : Form (Option (Fin n)), σ = separation φ

def collect {A : Type w} [Nonempty A] (E : A → A → Prop)
    (C : Atomic.Codes) (c : ClassRec.Rel 1) (J : Names.Codes) (P R D F : A) :=
  ∀ (a : A) {n : ℕ} (φ : Form (Option (Fin n))) (v : Fin n → A),
    (∀ i, HS E c P D F (v i)) →
    ∃ y, HS E c P D F y ∧
      (∀ x p, graphValue E y x p ↔ level E J P a x ∧ HS E c P D F x ∧ E p P ∧
        forces E C P R (HS E c P D F) (fun i => i.elim x v) (parse φ) Fin.elim0 p) ∧
      (transSet E a → ∀ r, nameRank E J y r → setIncl E r a)

def ground_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J : Names.Codes),
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R o D F, System E P R o D F →
      Atomic.clauses E C P R ∧ laws E J ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      collect E C c J P R D F

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

/-- Includes the class ground with carrier ZFSet and its ambient membership. -/
def forcing_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J : Names.Codes),
    ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E → WellFounded E →
    ∀ P R o D F, System E P R o D F →
      Atomic.clauses E C P R ∧ laws E J ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      collect E C c J P R D F ∧
      ∀ σ, fragment σ → ∀ p, E p P →
        forces E C P R (HS E c P D F) default (parse σ) Fin.elim0 p

def actual_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, System (B M) P R o D F →
      laws (B M) J ∧ Atomic.clauses (B M) C P R ∧
      (∀ f, (B M) f D → translates (B M) P P (graphValue (B M) f) (trName (B M) c f)) ∧
      collect (B M) C c J P R D F ∧
      (∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W : ZFSet.{u}, (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
          transSet Vmem W ∧ M ⊆ W ∧ ∃ _ : Nonempty ↥W,
          (∀ σ, fragment σ → satisfies (B W) σ default) ∧
          ∀ x r : ↥M, HS (B M) c P D F x → nameRank (B M) J x r →
            ∀ z, val Vmem N G x.val z → ∀ t ∈ W, t ⊆ z →
              ∃ y s : ↥M, HS (B M) c P D F y ∧ nameRank (B M) J y s ∧
                setIncl (B M) s r ∧ val Vmem N G y.val t) ∧
      ∀ σ, fragment σ → ∀ p, (B M) p P →
        forces (B M) C P R (HS (B M) c P D F) default (parse σ) Fin.elim0 p

def preGround_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J : Names.Codes),
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R o D F, PreSystem E P R o D F →
      Atomic.clauses E C P R ∧ laws E J ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      collect E C c J P R D F

/-- Includes the class ground with carrier ZFSet and its ambient membership. -/
def preForcing_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J : Names.Codes),
    ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E → WellFounded E →
    ∀ P R o D F, PreSystem E P R o D F →
      Atomic.clauses E C P R ∧ laws E J ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      collect E C c J P R D F ∧
      ∀ σ, fragment σ → ∀ p, E p P →
        forces E C P R (HS E c P D F) default (parse σ) Fin.elim0 p

def preActual_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1) (J N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, PreSystem (B M) P R o D F →
      laws (B M) J ∧ Atomic.clauses (B M) C P R ∧
      (∀ f, (B M) f D → translates (B M) P P (graphValue (B M) f) (trName (B M) c f)) ∧
      collect (B M) C c J P R D F ∧
      (∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W : ZFSet.{u}, (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
          transSet Vmem W ∧ M ⊆ W ∧ ∃ _ : Nonempty ↥W,
          (∀ σ, fragment σ → satisfies (B W) σ default) ∧
          ∀ x r : ↥M, HS (B M) c P D F x → nameRank (B M) J x r →
            ∀ z, val Vmem N G x.val z → ∀ t ∈ W, t ⊆ z →
              ∃ y s : ↥M, HS (B M) c P D F y ∧ nameRank (B M) J y s ∧
                setIncl (B M) s r ∧ val Vmem N G y.val t) ∧
      ∀ σ, fragment σ → ∀ p, (B M) p P →
        forces (B M) C P R (HS (B M) c P D F) default (parse σ) Fin.elim0 p

end Specs.JointFoundations.FND02.SymmetricSets

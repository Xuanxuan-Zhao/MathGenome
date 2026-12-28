import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricNames

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.Reduction
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.SymmetricTruth

variable {α : Type}
abbrev Slots (α : Type) := Option (Option (Option (Option (Option α))))
def args {A : Type w} (P R D F p : A) (v : α → A) : Slots α → A :=
  fun i => i.elim p fun j => j.elim P fun k => k.elim R fun l => l.elim D fun m => m.elim F v

def computes (C : Atomic.Codes) (c : ClassRec.Rel 1) (φ : Form α) (code : Form (Slots α)) :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (P R D F p : A) (v : α → A),
    satisfies E code (args P R D F p v) ↔
      forces E C P R (HS E c P D F) v (parse φ) Fin.elim0 p

def symmetry_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1),
    (∀ {α : Type} (φ : Form α), ∃ code, computes.{w} C c φ code) ∧
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R o D F, System E P R o D F →
      Atomic.clauses E C P R ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      ∀ {α : Type} (φ : Form α) (v : α → A),
        let T := forces E C P R (HS E c P D F) v (parse φ) Fin.elim0
        good E P R T ∧ represented E P T ∧
        ∀ f, E f D → ∀ w : α → A,
          (∀ i, HS E c P D F (v i) ∧ trName E c f (v i) (w i)) →
          (∀ i, HS E c P D F (w i)) ∧
          ∀ p a, graphValue E f p a →
            (T p ↔ forces E C P R (HS E c P D F) w (parse φ) Fin.elim0 a)

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def holds (N : Names.Codes) (c : ClassRec.Rel 1) (M : ZFSet.{u}) [Nonempty ↥M]
    (P D F : ↥M) (G : ZFSet.{u}) (v : α → ↥M) (φ : Form α) :=
  ∃ W : ZFSet.{u}, (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
    ∃ w : α → ↥W, (∀ i, val Vmem N G (v i).val (w i).val) ∧
      @FirstOrder.Language.Formula.Realize L ↥W (interpret (B W)) α φ w

def truth_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (N : Names.Codes) (c₀ : ClassRec.Rel 1),
    laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R o D F, System E P R o D F →
        ∀ f, E f D → translates E P P (graphValue E f) (trName E c₀ f)) ∧
    ∀ (c : ClassRec.Rel 1) {α : Type} (φ : Form α),
    ∃ (code : Form (Slots α)) (S : Finset L.Sentence),
      computes.{u+1} C c φ code ∧ (S : L.Theory) ⊆ ZF ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (∀ σ ∈ S, satisfies (B M) σ default) →
        ∀ (P R : ↥M) (o : ZFSet.{u}), isForcing Vmem P.val R.val o →
          Atomic.clauses (B M) C P R ∧
          ∀ (D F : ↥M) (v : α → ↥M), (∀ i, HS (B M) c P D F (v i)) →
          let T := forces (B M) C P R (HS (B M) c P D F) v (parse φ) Fin.elim0
          good (B M) P R T ∧
          (∀ G, isGeneric Vmem M P.val R.val G →
            (holds N c M P D F G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧ T p)) ∧
          (Countable ↥M → ∀ p, (B M) p P →
            (T p ↔ ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → holds N c M P D F G v φ))

def preSymmetry_type : Prop :=
  ∃ (C : Atomic.Codes) (c : ClassRec.Rel 1),
    (∀ {α : Type} (φ : Form α), ∃ code, computes.{w} C c φ code) ∧
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R o D F, PreSystem E P R o D F →
      Atomic.clauses E C P R ∧
      (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
      ∀ {α : Type} (φ : Form α) (v : α → A),
        let T := forces E C P R (HS E c P D F) v (parse φ) Fin.elim0
        good E P R T ∧ represented E P T ∧
        ∀ f, E f D → ∀ w : α → A,
          (∀ i, HS E c P D F (v i) ∧ trName E c f (v i) (w i)) →
          (∀ i, HS E c P D F (w i)) ∧
          ∀ p a, graphValue E f p a →
            (T p ↔ forces E C P R (HS E c P D F) w (parse φ) Fin.elim0 a)

def preTruth_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (N : Names.Codes) (c₀ : ClassRec.Rel 1),
    laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R o D F, PreSystem E P R o D F →
        ∀ f, E f D → translates E P P (graphValue E f) (trName E c₀ f)) ∧
    ∀ (c : ClassRec.Rel 1) {α : Type} (φ : Form α),
    ∃ (code : Form (Slots α)) (S : Finset L.Sentence),
      computes.{u+1} C c φ code ∧ (S : L.Theory) ⊆ ZF ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (∀ σ ∈ S, satisfies (B M) σ default) →
        ∀ (P R : ↥M), isPreorder (B M) P R →
          Atomic.clauses (B M) C P R ∧
          ∀ (D F : ↥M) (v : α → ↥M), (∀ i, HS (B M) c P D F (v i)) →
          let T := forces (B M) C P R (HS (B M) c P D F) v (parse φ) Fin.elim0
          good (B M) P R T ∧
          (∀ G, isGeneric Vmem M P.val R.val G →
            (holds N c M P D F G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧ T p)) ∧
          (Countable ↥M → ∀ p, (B M) p P →
            (T p ↔ ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → holds N c M P D F G v φ))

def localTesting_type : Prop :=
  ∀ {α : Type} (c : ClassRec.Rel 1) (φ : Form α),
    ∃ (C : Atomic.Codes) (N : Names.Codes) (code : Form (Slots α)) (T : Finset L.Sentence),
      laws (M := ZFSet.{u}) Vmem N ∧ computes.{u+1} C c φ code ∧ (T : L.Theory) ⊆ ZF ∧
      ∀ S : Finset L.Sentence, T ⊆ S → ∀ {n} (ψ : TupleForm n),
      (∀ M : ZFSet.{u}, Specs.JointFoundations.FND02.LocalTest.Ground S M → ∀ [Nonempty ↥M],
        (∀ P R o D F : ↥M, System (B M) P R o D F →
          ∀ v : α → ↥M, (∀ i, HS (B M) c P D F (v i)) →
          ∀ p : ↥M, (B M) p P →
            (satisfies (B M) code (args P R D F p v) ↔
              ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → holds N c M P D F G v φ)) →
        ∀ v, JointFoundations.FND02.Core.truth (B M) ψ v) →
      (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (∀ σ ∈ S, JointFoundations.FND02.Core.truth (B M) σ default) → ∀ v, JointFoundations.FND02.Core.truth (B M) ψ v) ∧
      ((∀ σ ∈ S, JointFoundations.FND02.Core.truth (M := ZFSet.{u}) Vmem σ default) →
        ∀ v : Fin n → ZFSet.{u}, JointFoundations.FND02.Core.truth Vmem ψ v)

def preLocalTesting_type : Prop :=
  ∀ {α : Type} (c : ClassRec.Rel 1) (φ : Form α),
    ∃ (C : Atomic.Codes) (N : Names.Codes) (code : Form (Slots α)) (T : Finset L.Sentence),
      laws (M := ZFSet.{u}) Vmem N ∧ computes.{u+1} C c φ code ∧ (T : L.Theory) ⊆ ZF ∧
      ∀ S : Finset L.Sentence, T ⊆ S → ∀ {n} (ψ : TupleForm n),
      (∀ M : ZFSet.{u}, Specs.JointFoundations.FND02.LocalTest.Ground S M → ∀ [Nonempty ↥M],
        (∀ P R o D F : ↥M, PreSystem (B M) P R o D F →
          ∀ v : α → ↥M, (∀ i, HS (B M) c P D F (v i)) →
          ∀ p : ↥M, (B M) p P →
            (satisfies (B M) code (args P R D F p v) ↔
              ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → holds N c M P D F G v φ)) →
        ∀ v, JointFoundations.FND02.Core.truth (B M) ψ v) →
      (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (∀ σ ∈ S, JointFoundations.FND02.Core.truth (B M) σ default) → ∀ v, JointFoundations.FND02.Core.truth (B M) ψ v) ∧
      ((∀ σ ∈ S, JointFoundations.FND02.Core.truth (M := ZFSet.{u}) Vmem σ default) →
        ∀ v : Fin n → ZFSet.{u}, JointFoundations.FND02.Core.truth Vmem ψ v)

def preGenericThrough_type : Prop :=
  ∀ (M : ZFSet.{u}) [Countable ↥M], transSet Vmem M →
    ∀ P R p : ↥M, isPreorder (B M) P R → (B M) p P →
      ∃ G, isGeneric Vmem M P.val R.val G ∧ p.val ∈ G

end Specs.JointFoundations.FND02.SymmetricTruth

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.Reduction
open JointFoundations.FND02.Core.ForcingSyntax JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02.SymmetricModel

variable {n : ℕ} {A : Type w} [Nonempty A]
def rangeFormula (φ : Rel n) : Form (Option (Fin (n+1))) :=
  bex (some 0) (applyReplacement φ none (some none) (fun i => some (some i.succ)))

variable (E : A → A → Prop) (C : Atomic.Codes) (c : Rel 1) (J : Names.Codes)
  (P R D F : A)
def valueTest (φ : Rel n) (v : Fin n → A) (s y p : A) :=
  HS E c P D F y ∧ forces E C P R (HS E c P D F)
    (fun i => i.elim y (fun j => j.elim s v)) (parse φ) Fin.elim0 p

def images :=
  ∀ {k : ℕ} (φ : Rel k) (v : Fin k → A) (x : A),
    (∀ i, HS E c P D F (v i)) → HS E c P D F x →
    ∃ a b, isOrdSet E a ∧ HS E c P D F b ∧
      (∀ s, subname E s x → ∀ p, E p P →
        let T := valueTest E C c P R D F φ v s
        ((∃ y, T y p) → ∃ y r, T y p ∧ nameRank E J y r ∧ E r a ∧
          ∀ z t, T z p → nameRank E J z t → ¬ E t r) ∧
        (Atomic.denseAt E P R (fun q => ∃ y, T y q) p →
          Atomic.denseAt E P R (fun q => ∃ y, level E J P a y ∧ T y q) p)) ∧
      (∀ y q, graphValue E b y q ↔ level E J P a y ∧ HS E c P D F y ∧ E q P ∧
        forces E C P R (HS E c P D F) (fun i => i.elim y (Fin.cons x v))
          (parse (rangeFormula φ)) Fin.elim0 q) ∧
      ∀ f, E f D → trName E c f x x → (∀ i, trName E c f (v i) (v i)) → trName E c f b b

def conclusion :=
  Atomic.clauses E C P R ∧ laws E J ∧
  (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
  images E C c J P R D F ∧
  ∀ σ ∈ ZF, ∀ p, E p P → forces E C P R (HS E c P D F) default (parse σ) Fin.elim0 p

def forcing_type : Prop :=
  ∃ (C : Atomic.Codes) (c : Rel 1) (J : Names.Codes),
    ∀ {X : Type (u+1)} [Nonempty X] (e : X → X → Prop), modelsZF e → WellFounded e →
    ∀ P R o D F, System e P R o D F → conclusion e C c J P R D F

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
def actual_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (c : Rel 1) (J N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, System (B M) P R o D F →
      conclusion (B M) C c J P R D F ∧
      ∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W U : ZFSet.{u},
          (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
          (∀ z, z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ∧
          transSet Vmem W ∧ M ⊆ W ∧ W ⊆ U ∧
          (∀ z, isOrdSet Vmem z → (z ∈ W ↔ z ∈ M) ∧ (z ∈ U ↔ z ∈ M)) ∧
          ∃ _ : Nonempty ↥W, modelsZF (B W)


/-- The HS clauses for ¬∃ s (s ∈ x ∧ ¬∃ y φ(s,y)), expanded at the two
outer quantifiers, with the original parse for the matrix. -/
def forcesTotal (φ : Rel n) (v : Fin n → A) (x p₀ : A) :=
  negative E P R (Atomic.denseAt E P R (fun p =>
    ∃ s, HS E c P D F s ∧ Atomic.test E C.member P R s x p ∧
      negative E P R (Atomic.denseAt E P R (fun q =>
        ∃ y, valueTest E C c P R D F φ v s y q)) p)) p₀

/-- Specialize the uniform construction to a cone of forced totality.
The minimum here ranges over all further strengthenings. -/
def density_type : Prop :=
  ∀ {X : Type w} [Nonempty X] (e : X → X → Prop), modelsZF e → WellFounded e →
  ∀ (C : Atomic.Codes) (c : Rel 1) (J : Names.Codes) (P R o D F : X),
    System e P R o D F → conclusion e C c J P R D F →
    ∀ {k : ℕ} (φ : Rel k) (v : Fin k → X) (x : X),
      (∀ i, HS e c P D F (v i)) → HS e c P D F x →
      ∃ a b, isOrdSet e a ∧ HS e c P D F b ∧
        (∀ y q, graphValue e b y q ↔ level e J P a y ∧ HS e c P D F y ∧ e q P ∧
          forces e C P R (HS e c P D F) (fun i => i.elim y (Fin.cons x v))
            (parse (rangeFormula φ)) Fin.elim0 q) ∧
        (∀ f, e f D → trName e c f x x → (∀ i, trName e c f (v i) (v i)) → trName e c f b b) ∧
        ∀ p₀, e p₀ P → forcesTotal e C c P R D F φ v x p₀ →
        ∀ s, subname e s x → ∀ p, e p P → stronger e R p p₀ →
          Atomic.test e C.member P R s x p →
          let T := valueTest e C c P R D F φ v s
          Atomic.denseAt e P R (fun q => ∃ y, level e J P a y ∧ T y q) p ∧
          ∃ q y r, e q P ∧ stronger e R q p ∧ T y q ∧ nameRank e J y r ∧ e r a ∧
            ∀ q' y' r', e q' P → stronger e R q' p → T y' q' → nameRank e J y' r' → ¬ e r' r

end Specs.JointFoundations.FND02.SymmetricModel

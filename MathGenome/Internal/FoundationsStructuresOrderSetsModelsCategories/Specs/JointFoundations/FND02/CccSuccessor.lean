import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CccCover

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.TwoStep
namespace JointFoundations.FND02.Core.Successor

/-- Bound slots are f, x, n, optionally y. Read (x,n) or (y,n) in f. -/
def entryX : T 3 :=
  .ex (.conj (.member (.inr 3) (.inr 0))
    (.ex (.conj (two 1 1 4) (.ex (.conj (two 1 2 5) (two 4 5 3))))))

def entryY : T 4 :=
  .ex (.conj (.member (.inr 4) (.inr 0))
    (.ex (.conj (two 3 3 5) (.ex (.conj (two 3 2 6) (two 5 6 4))))))

/-- Injection into check omega, spelling out the totality and unique
preimage clauses also as a single bounded witness test. -/
def number : T 1 :=
  .conj Specs.JointFoundations.FND02.Cover.body
    (.neg (.ex (.conj (.member (.inr 1) (.inl 0))
      (.neg (.ex (.conj (.member (.inr 2) (.inl 1))
        (.conj entryX (.neg (.ex (.conj entryY (.neg (.equal (.inr 3) (.inr 1)))))))))))))

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (P R Q S : A)
local notation "IN" => test E C.member P R
local notation "LE" => TwoStep.below E C P R Q S

/-- Universal forcing clauses for subset and for two elements with
a common lower bound being equal. -/
def forcedAnti (D p : A) :=
  ∀ q, E q P → stronger E R q p →
    (∀ x, isName E P x → IN x D q → IN x Q q) ∧
    ∀ x y z, isName E P x → isName E P y → isName E P z →
      IN x D q → IN y D q → IN z Q q → LE z x q → LE z y q →
      test E C.equal P R x y q

def forcedCcc (cw : A) :=
  ∀ p D, E p P → isName E P D → forcedAnti E C P R Q S D p →
    forces E C P R Set.univ ![D,cw,Q] (.ex number) Fin.elim0 p

end JointFoundations.FND02.Core.Successor
namespace Specs.JointFoundations.FND02.Successor
open JointFoundations.FND02.Core.Successor

def ground_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C N P R o Q S t B I J w cw, isPreorder E P R → greatest E P R o →
    Core.Mixing.valid E C P R → laws E N → Omega.leastInductive E w → check E N o w cw →
    Factor E C P R Q S t → Iteration E C P R Q S B I J →
    ccc E P R → forcedCcc E C P R Q S cw → ccc E I J

def number_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (D w Q f : A),
    ForcingSyntax.truth E ![D,w,Q] number (fun _ => f) ↔
      setIncl E D Q ∧ graphOn E f D ∧ (∀ x y, graphValue E f x y → E y w) ∧
      ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → satisfies E choiceAx default →
    ∀ (P R o Q S t B I J w cw : ↥M), isForcing E P R o →
      Core.Mixing.valid E C P R ∧ laws E N ∧
      (Omega.leastInductive E w → check E N o w cw →
      Factor E C P R Q S t → Iteration E C P R Q S B I J →
      ccc E P R → forcedCcc E C P R Q S cw → ccc E I J ∧
      ∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W, extension N M P G W ∧ ∀ D, antichain E I J D →
          ∃ U V Z : ↥W, val Vmem N G Q.val U.val ∧ val Vmem N G S.val V.val ∧
            (∀ y, y ∈ Z.val ↔ slice N M G D y) ∧
            antichain (inner Vmem W) U V Z ∧ atMostCountable (inner Vmem W) Z ∧
            ∀ a b p x q y, E a D → E b D → kuratowski E p x a → kuratowski E q y b →
              p.val ∈ G → q.val ∈ G → a ≠ b → ∀ l r : ↥W,
                val Vmem N G x.val l.val → val Vmem N G y.val r.val →
                  l ≠ r ∧ incompatible (inner Vmem W) U V l r)

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.Successor

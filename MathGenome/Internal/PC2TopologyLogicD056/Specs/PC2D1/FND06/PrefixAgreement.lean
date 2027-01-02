import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TypeRecords

open JointFoundations.FND02
namespace PC2D1.FND06.PrefixAgreement
open Iteration ExtenderTruth FixedDelta
universe u

/-- A finite diagram in transitive coordinates of the root universe.
The edge indexed by i is supplied by stage i and ends at i+1.
Only vertices through h and edges strictly before h are used. -/
structure History {M : Type u} [Nonempty M] (W : TypeRecords.World M)
    {h : ℕ} (t : FiniteTree.{u} h) (p : ∀ i, (t.M i).X → M) : Prop where
  root : Function.Surjective (p 0)
  view : ∀ i, i ≤ h → View ⟨M, inferInstance, W.r⟩ (t.M i) (p i)
  zfc : ∀ i, i ≤ h → SetTheory.models (t.M i).r Core.ZFC
  domain : ∀ i, i ≤ h → Reflection.D W.r (fun s : Unit → M => ∃ x, p i x = s ())
  pads : ∀ i (hi : i < h), (t.step i hi).data = none →
    ∀ x, p (i+1) ((t.step i hi).map x) = p (t.parent i) x
  real : ∀ i a, t.At i a →
    RealStep (V := ⟨M, inferInstance, W.r⟩) a (p i) (p (t.parent i)) (p (i+1))
  nice : ∀ i a, t.At i a → a.Nice
  names : ∀ i a, t.At i a →
    Reflection.Def₂ W.r (fun x y => ∃ f : Fn a.B, ∃ b : a.B.Lg,
      Core.kuratowski W.r (p (t.parent i) f.val) (p i b.val) x ∧
      p (i+1) (a.repr (name a.F a.rank (f,b))) = y)
  increasing : ∀ j k, j < k → ∀ c d, t.At j c → t.At k d →
    W.r (p j c.B.support) (p k d.B.support)
  jump : ∀ k d, t.At k d → t.parent k < k →
    ∃ j, t.parent k ≤ j ∧ j < k ∧ ∃ c, t.At j c ∧
      (∀ l, t.parent k ≤ l → l < j → ∀ b, ¬ t.At l b) ∧
      W.r (p k d.B.κ) (p j c.B.support)

/-- The additional invariant for both the completed rounds and the
intermediate odd extensions in D01-09e3. At h = 0 there are no edges. -/
def Rounds {M : Type u} [Nonempty M] (W : TypeRecords.World M)
    {h : ℕ} (t : FiniteTree.{u} h) (p : ∀ i, (t.M i).X → M) : Prop :=
  History W t p ∧ ∀ i, i < h → ((∃ a, t.At i a) ↔ 0 < i)

namespace Expected
def HistoryType := ∀ {M : Type u} [Nonempty M], TypeRecords.World M →
  ∀ {h : ℕ} (t : FiniteTree.{u} h), (∀ i, (t.M i).X → M) → Prop
def HistoryValue := @History.{u}
def RoundsType := HistoryType.{u}
def RoundsValue := @Rounds.{u}

/-- Recover the ordinary tree interface and internal closure in the given
coordinates. Unused stages after h need no charts. -/
def presentation : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : TypeRecords.World M), SetTheory.models W.r Core.ZFC →
    ∀ {h : ℕ} (t : FiniteTree.{u} h) (p : ∀ i, (t.M i).X → M), History W t p →
      t.Nice ∧ t.Marked ∧
      ∀ i, i ≤ h → ∃ C : D01_09b1.Internal.Chart W.r (t.M i),
        C.code = p i ∧ D01_09b1.Internal.Founded C ∧ D01_09b1.Internal.Closed C

/-- Agreement below the earlier strength in chronological order.
The two sets of stage elements are compared inside the same root. -/
def overlap : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : TypeRecords.World M), SetTheory.models W.r Core.ZFC →
    ∀ {h : ℕ} (t : FiniteTree.{u} h) (p : ∀ i, (t.M i).X → M), History W t p →
      ∀ j c, t.At j c → ∀ k, j < k → k ≤ h →
        ∀ x, TypeRecords.inV W x (p j c.B.support) →
          ((∃ y, p j y = x) ↔ ∃ z, p k z = x)
end Expected
end PC2D1.FND06.PrefixAgreement

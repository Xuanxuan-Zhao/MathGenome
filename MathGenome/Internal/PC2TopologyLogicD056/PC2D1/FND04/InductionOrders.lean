import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders

namespace PC2D1.FND04.InductionOrders
namespace Interface

def Presentation := @PC2D1.FND04.InductionOrders.Presentation
def domain := @PC2D1.FND04.InductionOrders.Presentation.domain
def precedes := @PC2D1.FND04.InductionOrders.Presentation.precedes
def rel := @PC2D1.FND04.InductionOrders.Presentation.rel
def Ordered := @PC2D1.FND04.InductionOrders.Presentation.Ordered
noncomputable def otp := @PC2D1.FND04.InductionOrders.Presentation.otp
def member := @PC2D1.FND04.InductionOrders.Presentation.member
def before := @PC2D1.FND04.InductionOrders.Presentation.before
def segment := @PC2D1.FND04.InductionOrders.Presentation.segment
def progOn := @PC2D1.FND04.InductionOrders.progOn
def allOn := @PC2D1.FND04.InductionOrders.allOn
def tiOn := @PC2D1.FND04.InductionOrders.tiOn
def prog := @PC2D1.FND04.InductionOrders.Presentation.prog
def TI := @PC2D1.FND04.InductionOrders.Presentation.TI
def below := @PC2D1.FND04.InductionOrders.Presentation.below
def TIbelow := @PC2D1.FND04.InductionOrders.Presentation.TIbelow
def test := @PC2D1.FND04.InductionOrders.Presentation.test
def measured := @PC2D1.FND04.InductionOrders.Presentation.measured
noncomputable def inductionOrdinal := @PC2D1.FND04.InductionOrders.inductionOrdinal

end Interface

open Arithmetic HilbertSyntax

theorem prog_fresh (x : Nat) (Y : Fm [1]) :
    (insert x Y.fv).sup id + 1 ∉ insert x Y.fv := by
  intro h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)

theorem below_fresh (a : Tm [1]) (x : Nat) (Y : Fm [1]) :
    (insert x (a.varFinset ∪ Y.fv)).sup id + 1 ∉ insert x (a.varFinset ∪ Y.fv) := by
  intro h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)

theorem Presentation.otp_eq_zero_iff (p : Presentation) (h : p.Ordered) :
    p.otp h = 0 ↔ IsEmpty p.domain :=
  @Ordinal.type_eq_zero_iff_isEmpty p.domain p.rel h

theorem otp_le_inductionOrdinal (p : Presentation) (h : p.Ordered)
    (d : Proves PAX p.test) : p.otp h ≤ inductionOrdinal :=
  Ordinal.le_iSup (fun q : {q : Presentation // q.measured} =>
    q.val.otp q.property.1) ⟨p, h, d⟩

theorem inductionOrdinal_le_iff (o : Ordinal.{0}) :
    inductionOrdinal ≤ o ↔ ∀ p : Presentation, ∀ h : p.Ordered,
      Proves PAX p.test → p.otp h ≤ o := by
  constructor
  · intro bound p h d
    exact (otp_le_inductionOrdinal p h d).trans bound
  · intro bound
    exact Ordinal.iSup_le fun q => bound q.val q.property.1 q.property.2

end PC2D1.FND04.InductionOrders

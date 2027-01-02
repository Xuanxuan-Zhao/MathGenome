import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BoundedCertificates
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_07
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph PARecCodes
  PAInst C03_03 PARecordExist Function Graphs CertificateRules AtomicCertificates BoundedCertificates
open private closedNum from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofRep

variable {P : List Nat} {s : Presentation} {d : Code} {N : Model} {o : Ops N}
variable (h : Verified P s d) (hs : containsPA s)

include h hs in
theorem positive (c : Constructors P d o) (a : F) (ha : Sigma1 a)
    (ρ : Nat → N) : sat ρ a → Cert d o ρ a := by
  obtain ⟨xs,b,hb,rfl⟩ := ha
  induction xs generalizing ρ with
  | nil => exact (build h hs c b hb ρ).1
  | cons x xs ih =>
    change sat ρ (.ex x (exBlock xs b)) → Cert d o ρ (.ex x (exBlock xs b))
    rw [exn]
    rintro ⟨m,hm⟩
    have fresh : x ∉ (Formula.ex x (exBlock xs b)).fv := by
      simp [Formula.ex,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]
    apply (forget ρ _ fresh m).mp
    refine mp1 h hs c _ (exBlock xs b) _ ?_ (ih _ hm)
    intro M r u
    rw [exn]
    exact ⟨r x, by simpa using u⟩

include h in
theorem boxClosed (a : Fm P) : (box d a).fv = ∅ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,free,_⟩ := h.1
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  unfold box Formula.inst Formula.fv at hi
  rw [Hilbert.toSub,FOL.SubProof.free] at hi
  obtain ⟨j,hj,hi⟩ := hi
  simp [free j hj,FOL.single,closedNum] at hi

-- Apply completeness before instantiating the proof predicate. The equality
-- certificate transfers the result to its literal closed substitution.
include h hs in
theorem introspection (a : Fm P) :
    Derives PA ((box d a).imp (box d (box d a))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sig,_⟩ := h.1
  apply derive
  intro M ρ
  obtain ⟨op,c⟩ := h.2.1 M M.pa.out
  rw [impn]
  intro p
  rw [box,instn,thmSat h,update_self,literal]
  let t : T := numeral (form a)
  let r := update ρ 2 (t.realize ρ)
  have q : sat r d.thm := (instn ρ d.thm t 2).mp p
  have e : (v 2 : T).realize r = t.realize r := by
    simp [ev,r,t,literal]
  have u : Cert d op r (box d a) := by
    refine mp2 h hs c r (.equal (v 2) t) d.thm _ ?_ (eqYes h hs c r _ _ e)
      (positive h hs c _ sig r q)
    intro L η
    change sat η (.equal (v 2) t) → sat η d.thm → sat η (d.thm.inst 2 t)
    rw [eqn,ev,instn]
    intro eq
    rw [← eq,update_eq_self]
    exact id
  unfold Cert at u
  rw [fcDep (op.num ∘ r) (vars M) (box d a) (by simp [boxClosed h a]),fcLit] at u
  exact u

theorem derivability : expected := by
  intro P s d h hs
  refine ⟨?_, fun a => internalize h a.val, fun a b => distribution h a.val b.val,
    fun a => introspection h hs a.val⟩
  intro a ha xs hx cov
  apply validOf
  intro M ρ
  obtain ⟨op,c⟩ := h.2.1 M M.pa.out
  rw [impn,atSat h c xs hx v ρ a cov]
  exact positive h hs c a ha ρ

end PC2D1.FND04.C03_07

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_07
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_08
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck C03_03 CertificateRules
  AtomicCertificates Function
open private Sat instSat conjSat numRed from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
open private mp from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert

variable {P : List Nat} {s : Presentation} {d : Code}

theorem boxed_eq (d : Code) (a : Fm P) : boxed d a = extF P (box d a) := by
  unfold boxed
  rw [← codeF (P := P), parseF]

attribute [local irreducible] boxed
private theorem extFree (a : PABase.F) : (extF P a).fv = a.fv := by
  have et (t : PABase.T) : (extT P t).varFinset = t.varFinset := by
    induction t with
    | var => rfl
    | func f ts ih => ext i; simp [extT,ih]
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all [extF,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]

private abbrev Sen (P : List Nat) := Sentence (lang P)
private abbrev theoryOf (P : List Nat) (s : Presentation) := certified P s.toFlags (tester s.E)
private def arr (a b : Sen P) : Sen P :=
  ⟨a.val.imp b.val, show a.val.fv ∪ b.val.fv = ∅ by simp [a.property,b.property]⟩

private def bx (h : Verified P s d) (a : Sen P) : Sen P :=
  ⟨boxed d a.val, by rw [boxed_eq,extFree,C03_07.boxClosed h]⟩

variable (h : Verified P s d) (hs : containsPA s)

include hs
private theorem transfer {a : PABase.F} (p : Derives PA a) :
    Derives (theoryOf P s) (extF P a) := by
  apply Hilbert.weaken (extendProof a ?_) (includes hs)
  intro M ρ
  exact Hilbert.sound p M M.pa.out ρ

private theorem nec (a : Sen P) (p : Proves (theoryOf P s) a) :
    Proves (theoryOf P s) (bx h a) := by
  change Derives _ (boxed d a.val)
  rw [boxed_eq]
  exact transfer hs ((C03_07.derivability P s d h hs).2.1 a p)

omit hs in
private theorem extImp (x y : PABase.F) :
    extF P (x.imp y) = (extF P x).imp (extF P y) := by rw [extF]

private theorem dist (a b : Sen P) :
    Proves (theoryOf P s) (arr (bx h (arr a b)) (arr (bx h a) (bx h b))) := by
  have p := transfer (P := P) hs ((C03_07.derivability P s d h hs).2.2.1 a b)
  change Derives _ ((boxed d (a.val.imp b.val)).imp ((boxed d a.val).imp (boxed d b.val)))
  rw [boxed_eq,boxed_eq,boxed_eq]
  rw [extImp,extImp] at p
  exact p

private theorem four (a : Sen P) :
    Proves (theoryOf P s) (arr (bx h a) (bx h (bx h a))) := by
  have p := transfer (P := P) hs ((C03_07.derivability P s d h hs).2.2.2 a)
  change Derives _ ((boxed d a.val).imp (boxed d (boxed d a.val)))
  rw [extImp] at p
  rw [boxed_eq,boxed_eq]
  unfold box
  rw [codeF]
  exact p

omit hs in
private theorem proveImp {U : Theory (lang P)} {x y : Sen P}
    (f : ∀ (M : Type) [(lang P).Structure M] [Nonempty M],
      Hilbert.Models U M → ∀ ρ : Nat → M, Sat ρ x.val → Sat ρ y.val) :
    Proves U (arr x y) := (Hilbert.complete U (arr x y)).mpr f

omit hs in
private theorem fromEquiv {U : Theory (lang P)} (l x a : Sen P)
    (f : ∀ (M : Type) [(lang P).Structure M] [Nonempty M],
      Hilbert.Models U M → ∀ ρ : Nat → M, Sat ρ l.val ↔ (Sat ρ x.val → Sat ρ a.val)) :
    Proves U (arr l (arr x a)) ∧ Proves U (arr (arr x a) l) :=
  ⟨proveImp fun M _ _ H ρ => (f M H ρ).mp, proveImp fun M _ _ H ρ => (f M H ρ).mpr⟩

-- Substitution can rename bound variables. Compare the instance with the
-- intended implication in each model, then recover both Hilbert proofs.
private theorem fixed (a : Sen P) : ∃ l : Sen P,
    Proves (theoryOf P s) (arr l (arr (bx h l) a)) ∧
    Proves (theoryOf P s) (arr (arr (bx h l) a) l) := by
  let b := (extF P d.thm).imp a.val
  have free : ∀ i ∈ b.fv, i = 2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hf,_⟩ := h.1
    intro i hi
    change i ∈ (extF P d.thm).fv ∪ a.val.fv at hi
    rw [extFree,a.property,Finset.union_empty] at hi
    exact hf i hi
  obtain ⟨l,p⟩ := Diagonal.fixedPoint P 2 b free
  refine ⟨l,?_⟩
  apply fromEquiv l (bx h l) a
  intro M _ _ H ρ
  change Sat ρ l.val ↔ (Sat ρ (boxed d l.val) → Sat ρ a.val)
  let := reduct P M
  have q : Hilbert.Models (Q P) M := fun t ht => H t (.inl ⟨hs.1,ht⟩)
  have r := (conjSat (P := P) ρ (l.val.imp (b.inst 2 (numeral (form l.val)))) ((b.inst 2 (numeral (form l.val))).imp l.val)).mp (Hilbert.sound p M q ρ)
  have e : Sat ρ l.val ↔ Sat ρ (b.inst 2 (numeral (form l.val))) := ⟨r.1,r.2⟩
  rw [e,instSat,boxed_eq]
  let η := update ρ 2 ((numeral (P := P) (form l.val)).realize ρ)
  change (Sat η (extF P d.thm) → Sat η a.val) ↔ _
  have fixA : Sat η a.val ↔ Sat ρ a.val :=
    FOL.SubProof.dep _ _ _ (by change ∀ i ∈ a.val.fv, _; simp [a.property])
  unfold Sat at fixA ⊢
  refine imp_congr ?_ fixA
  refine (satExt (P := P) η d.thm).trans (Iff.trans ?_ (satExt (P := P) ρ (box d l.val)).symm)
  refine Iff.trans ?_ (PABase.instn ρ d.thm (numeral (form l.val)) 2).symm
  exact Iff.of_eq (congrArg (fun x : M => PABase.sat (update ρ 2 x) d.thm)
    (numRed (P := P) ρ (form l.val)).symm)

private theorem liftImp (a b : Sen P) (p : Proves (theoryOf P s) (arr a b)) :
    Proves (theoryOf P s) (arr (bx h a) (bx h b)) :=
  mp (dist h hs a b) (nec h hs (arr a b) p)

section
omit hs
variable {U : Theory (lang P)} {x y z : Sen P}

private theorem compose (p : Proves U (arr x y)) (q : Proves U (arr y z)) :
    Proves U (arr x z) :=
  proveImp fun M _ _ H ρ t => Hilbert.sound q M H ρ (Hilbert.sound p M H ρ t)

private theorem combine (p : Proves U (arr x (arr y z))) (q : Proves U (arr x y)) :
    Proves U (arr x z) :=
  proveImp fun M _ _ H ρ t => Hilbert.sound p M H ρ t (Hilbert.sound q M H ρ t)

private theorem precompose (z : Sen P) (p : Proves U (arr x y)) :
    Proves U (arr (arr y z) (arr x z)) :=
  proveImp fun M _ _ H ρ r t => r (Hilbert.sound p M H ρ t)

private theorem explode (x y : Sen P) (p : Derives U x.val.neg) : Proves U (arr x y) :=
  proveImp fun M _ _ H ρ t => False.elim (Hilbert.sound p M H ρ t)
end

-- First derive □L → □A. Precomposition then gives (□A → A) → L,
-- which can itself be internalized.
private theorem internalLoeb (a : Sen P) :
    Proves (theoryOf P s) (arr (bx h (arr (bx h a) a)) (bx h a)) := by
  obtain ⟨l,f,g⟩ := fixed h hs a
  have u := liftImp h hs l (arr (bx h l) a) f
  have v := combine (compose u (dist h hs (bx h l) a)) (four h hs l)
  have w := compose (precompose a v) g
  exact compose (liftImp h hs (arr (bx h a) a) l w) v

include h in
private theorem reflection (a : Sen P)
    (p : Proves (theoryOf P s) (arr (bx h a) a)) : Proves (theoryOf P s) a :=
  mp p (mp (internalLoeb h hs a) (nec h hs (arr (bx h a) a) p))

omit hs in
theorem loeb : expected := by
  intro P s d h hs
  refine ⟨fun a => ⟨internalLoeb h hs a,reflection h hs a⟩,?_⟩
  intro consistent con
  let a : Sen P := ⟨.equal zero (succ zero), by
    ext i
    simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,zero,succ]⟩
  have r := explode (U := theoryOf P s) (bx h a) a con
  apply consistent a (reflection h hs a r)
  let n : Sen P := ⟨a.val.neg, by
    change a.val.fv ∪ ∅ = ∅
    simp [a.property]⟩
  change Proves (theoryOf P s) n
  apply (Hilbert.complete _ n).mpr
  intro M _ _ H ρ e
  let := reduct P M
  have hp : Hilbert.Models (peano P .arithmetic) M := fun t ht => H t (includes hs ht)
  let : Fact (Hilbert.Models PA M) := ⟨reductPA hp⟩
  have eq : (numeral (P := P) 0).realize ρ = (numeral (P := P) 1).realize ρ := e
  rw [← numRed,← numRed] at eq
  simp only [numeral,PABase.ez] at eq
  exact PABase.nz _ eq.symm

end PC2D1.FND04.C03_08

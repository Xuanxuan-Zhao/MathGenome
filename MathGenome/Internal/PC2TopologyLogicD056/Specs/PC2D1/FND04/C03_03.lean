import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofRep
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PAInst

namespace PC2D1.FND04.C03_03
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph PARecCodes PAInst

def external : Prop :=
  SyntaxCodes.Spec.roundtrip ∧ SyntaxCodes.Spec.recognition ∧ SyntaxCodes.Spec.operations ∧
  SyntaxCodes.Spec.agreement ∧ ArithCodes.Spec.comparison ∧ ArithCodes.Spec.substitution ∧
  ArithCodes.Spec.bound ∧ ProofCheck.Spec.components ∧ ProofCheck.Spec.checking ∧
  ProofCheck.Spec.decoration ∧ ProofCheck.Spec.linearization ∧ ProofCheck.Spec.realization ∧
  ProofCheck.Spec.enumeration ∧ Machine.Spec.enumerateInputs

structure Code where
  graph : F
  ws : List Nat
  body : F
  leaf : F
  syntaxOps : Graphs

def Code.chk (d : Code) : F :=
  let t := LeastGraph.fresh d.body d.ws 0
  .ex 0 (.ex t ((LeastGraph.matrix d.body d.ws 0 t).conj (.equal (v 0) (numeral 1))))
def Code.thm (d : Code) : F := .ex 1 d.chk

def LeafAt (P : List Nat) (s : Presentation) (d b : Nat) :=
  ∃ a : Fm P, form a = b ∧ Leaf P s.toFlags (tester s.E b (cert d)) d a

def StandardCode (P : List Nat) (s : Presentation) (d : Code) :=
  Standard P d.syntaxOps ∧ Graphs.Internal P d.syntaxOps ∧
  (∃ l : (Fin 2 → Nat) → Nat, Coded d.leaf l ∧
    ∀ x, l x = 1 ↔ LeafAt P s (x 0) (x 1)) ∧
  ∃ c, ProofCheck.Correct P s.toFlags c ∧
    Coded d.graph (V c s.E).eval ∧ Delta0 d.body ∧ d.graph = exBlock d.ws d.body ∧
    C03_02.Decides 2 (fun x => (V c s.E).eval x = 1) d.chk ∧
    valid (equivalent d.chk (d.graph.inst 0 (numeral 1))) ∧
    (∀ ρ, TrueInNat d.chk ρ ↔ ∃ a, form a = ρ 2 ∧ Tree P s.toFlags (tester s.E) (ρ 1) a) ∧
    Sigma1 d.thm ∧ (∀ i ∈ d.thm.fv, i = 2) ∧
    ∀ ρ, TrueInNat d.thm ρ ↔
      ∃ a, form a = ρ 2 ∧ Derives (certified P s.toFlags (tester s.E)) a

variable {M : Type} [(lang []).Structure M] [Nonempty M]

def checks (d : Code) (p a : M) :=
  d.chk.toFOL.Realize (slots ![p,a] (lit 0))

structure Constructors (P : List Nat) (d : Code) (o : Ops M) : Prop where
  represented : Represents d.syntaxOps o
  laws : Laws P o
  mp : ∀ p q a b : M, checks d p (PAInst.node 7 [a,b]) → checks d q a →
    checks d (join b (PAInst.node 8 [p,q])) b
  gen : ∀ p a i : M, checks d p a →
    checks d (join (PAInst.node 8 [i,a]) (PAInst.node 9 [i,p])) (PAInst.node 8 [i,a])
  leaf : ∀ k a : M, d.leaf.toFOL.Realize (slots ![k,a] (lit 1)) →
    checks d (join a k) a
  inst : ∀ (i a n : M), o.kind a = lit 2 →
    let b := o.U i a n
    let c := PAInst.node 7 [PAInst.node 8 [i,a],b]
    checks d (join c (PAInst.node 1 [i,a,o.num n,b])) c

/-- The finite list assigns a numeral input slot to each quantified index. -/
def templates (P : List Nat) (s : Presentation) (d : Code) :=
  ∀ (n : Nat) (xs : List (Nat × Fin n)), (xs.map Prod.fst).Nodup →
  ∀ (a : Fm P) p, Tree P s.toFlags (tester s.E) p (allBlock (xs.map Prod.fst) a) →
  ∃ (f : (Fin n → Nat) → Nat) (g : F), Coded g f ∧
    ∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∃ o : Ops N, Constructors P d o ∧ ∀ (x : Fin n → N) (y : N),
      g.toFOL.Realize (slots x y) →
      checks d y (o.instances (lit (form a)) (xs.map fun z => (lit z.1,x z.2)))

def Verified (P : List Nat) (s : Presentation) (d : Code) := StandardCode P s d ∧
  (∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∃ o : Ops N, Constructors P d o) ∧
  (∀ b : F, (∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∀ o : Ops N, Constructors P d o → ∀ ρ : Nat → N, b.toFOL.Realize ρ) → valid b) ∧
  templates P s d

/-- The additional axiom test can itself be used on variable certificates. -/
def Extra (P : List Nat) (d : Code) (e : F) :=
  ∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
  ∀ (a : Sentence (lang P)) (w : N),
    let b := lit (M := N) (form a.val)
    checks d (join b (PAInst.node 7 [w])) b ↔ e.toFOL.Realize (slots ![b,w] (lit 1))

def internal : Prop := ∃ D : ProofRep.Data, ProofRep.Good D ∧
  ∀ P s, ∃ d, Verified P s d ∧ Coded (D.G s.E) s.E.eval ∧ Extra P d (D.G s.E) ∧
    d.graph = D.G (ProofRep.checker D P s) ∧ d.ws = D.ws P s ∧ d.body = D.body P s ∧
    d.chk = ProofRep.proof D P s ∧ d.thm = ProofRep.pr D P s

def expected : Prop := external ∧ PAInst.expected ∧ internal
end PC2D1.FND04.C03_03

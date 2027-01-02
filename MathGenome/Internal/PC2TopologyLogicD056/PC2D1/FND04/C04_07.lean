import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCalls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TActuals

universe u
namespace PC2D1.FND04.C04_07
open TheoryT TInterpret SetFamilies SetTrees C04_04 C04_05
noncomputable section
variable {m : Model.{u}} {ρ : Values.{u}} {Γ : Ctx} {t s A : Expr} {X : ZFSet.{u}}

theorem Holds.ty (h : Holds m Γ t s none) (p : Fits m Γ ρ) :
    ∃ x, Both m ρ t s x := by
  obtain ⟨x,hx,_⟩ := h ρ p
  exact ⟨x,hx⟩

theorem Holds.tm (h : Holds m Γ t s (some A)) (p : Fits m Γ ρ)
    (q : denote m ρ A = some X) : ∃ x : X, Both m ρ t s x.val := by
  obtain ⟨x,hx,k⟩ := h ρ p
  obtain ⟨Y,e,r⟩ := k A rfl
  cases Option.some.inj (q.symm.trans e)
  exact ⟨⟨x,r⟩,hx⟩

theorem Context.cons (h : Context m Γ) (a : Holds m Γ A A none) :
    Context m (A :: Γ) := by
  obtain ⟨G,r,tr,hr⟩ := h
  choose B hb using fun g => a.ty ((hr _).mpr ⟨g,rfl⟩)
  refine ⟨_,_,.cons B tr (fun g => (hb g).1),fun δ => ⟨?_,?_⟩⟩
  · intro p
    cases p with
    | cons x f e =>
      obtain ⟨g,rfl⟩ := (hr _).mp f
      cases Option.some.inj (e.symm.trans (hb g).1)
      exact ⟨tag B g x,by rw [components_tag]⟩
  · rintro ⟨z,rfl⟩
    exact .cons _ ((hr _).mpr ⟨_,rfl⟩) (hb _).1

theorem lookup (p : Fits m Γ ρ) {i} (h : Γ[i]? = some A) :
    ∃ Y, denote m ρ (up (i+1) A) = some Y ∧ ∃ x : Y, ρ[i]? = some x.val := by
  induction p generalizing i with
  | nil => simp at h
  | @cons Γ ρ B X x p e ih =>
    cases i with
    | zero =>
      cases Option.some.inj (show some B = some A from h)
      exact ⟨_,weaken e _,x,rfl⟩
    | succ i =>
      obtain ⟨Y,f,y,g⟩ := ih (i := i) h
      refine ⟨Y,?_,y,g⟩
      have eq : up (i+1+1) A = up 1 (up (i+1) A) := by
        simp [up, LiftT.rr, Function.comp_def, Nat.add_assoc]
      rw [eq]
      exact weaken f _

theorem sem_pi {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.pi e0 e1) (Syntax.pi u0 u1) (piSet A B) := by
  constructor
  · change dispatch m .pi [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.pi (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .pi [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.pi (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_cPi {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.cPi e0 e1) (Syntax.cPi u0 u1) (piSet A B) := by
  constructor
  · change dispatch m .cPi [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cPi (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .cPi [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cPi (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_sigma {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.sigma e0 e1) (Syntax.sigma u0 u1) (extend B) := by
  constructor
  · change dispatch m .sigma [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.sigma (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .sigma [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.sigma (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_cSigma {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.cSigma e0 e1) (Syntax.cSigma u0 u1) (extend B) := by
  constructor
  · change dispatch m .cSigma [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cSigma (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .cSigma [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cSigma (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_tree {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.tree e0 e1) (Syntax.tree u0 u1) (W B) := by
  constructor
  · change dispatch m .tree [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.tree (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .tree [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.tree (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_cTree {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (B : Family A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    : Both m ρ (Syntax.cTree e0 e1) (Syntax.cTree u0 u1) (W B) := by
  constructor
  · change dispatch m .cTree [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cTree (A := A) (B := B) ((h0 ).1) (fun x => (h1 x).1))
  · change dispatch m .cTree [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cTree (A := A) (B := B) ((h0 ).2) (fun x => (h1 x).2))

theorem sem_lam {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (B : Family A) (t : Term B)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : ∀ (x : A), Both m (x.val :: ρ) e2 u2 ((t x).val))
    : Both m ρ (Syntax.lam e0 e1 e2) (Syntax.lam u0 u1 u2) (termGraph (A := B) t) := by
  constructor
  · change dispatch m .lam [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m (Expr.scope e2) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.lam (A := A) (B := B) (t := t) ((h0 ).1) (fun x => (h1 x).1) (fun x => (h2 x).1))
  · change dispatch m .lam [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m (Expr.scope u2) ρ ys [])] = _
    exact dispatch_iff.mpr (Step.lam (A := A) (B := B) (t := t) ((h0 ).2) (fun x => (h1 x).2) (fun x => (h2 x).2))

theorem sem_app {e0 e1 e2 e3 u0 u1 u2 u3 : Expr} (A : ZFSet.{u}) (B : Family A) (f : ↥(piSet A B)) (a : ↥A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : Both m (ρ) e2 u2 (f.val))
    (h3 : Both m (ρ) e3 u3 (a.val))
    : Both m ρ (Syntax.app e0 e1 e2 e3) (Syntax.app u0 u1 u2 u3) ((eval A B f a).val) := by
  constructor
  · change dispatch m .app [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m e2 ρ ys []),(fun ys => run m e3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.app (A := A) (B := B) (f := f) (a := a) ((h0 ).1) (fun x => (h1 x).1) ((h2 ).1) ((h3 ).1))
  · change dispatch m .app [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m u2 ρ ys []),(fun ys => run m u3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.app (A := A) (B := B) (f := f) (a := a) ((h0 ).2) (fun x => (h1 x).2) ((h2 ).2) ((h3 ).2))

theorem sem_pair {e0 e1 e2 e3 u0 u1 u2 u3 : Expr} (A : ZFSet.{u}) (B : Family A) (a : ↥A) (t : ↥(B a))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : Both m (ρ) e2 u2 (a.val))
    (h3 : Both m (ρ) e3 u3 (t.val))
    : Both m ρ (Syntax.pair e0 e1 e2 e3) (Syntax.pair u0 u1 u2 u3) ((tag B a t).val) := by
  constructor
  · change dispatch m .pair [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m e2 ρ ys []),(fun ys => run m e3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.pair (A := A) (B := B) (a := a) (t := t) ((h0 ).1) (fun x => (h1 x).1) ((h2 ).1) ((h3 ).1))
  · change dispatch m .pair [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m u2 ρ ys []),(fun ys => run m u3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.pair (A := A) (B := B) (a := a) (t := t) ((h0 ).2) (fun x => (h1 x).2) ((h2 ).2) ((h3 ).2))

theorem sem_fst {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (B : Family A) (v : ↥(extend B))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : Both m (ρ) e2 u2 (v.val))
    : Both m ρ (Syntax.fst e0 e1 e2) (Syntax.fst u0 u1 u2) ((components B v).1.val) := by
  constructor
  · change dispatch m .fst [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.fst (A := A) (B := B) (v := v) ((h0 ).1) (fun x => (h1 x).1) ((h2 ).1))
  · change dispatch m .fst [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.fst (A := A) (B := B) (v := v) ((h0 ).2) (fun x => (h1 x).2) ((h2 ).2))

theorem sem_snd {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (B : Family A) (v : ↥(extend B))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : Both m (ρ) e2 u2 (v.val))
    : Both m ρ (Syntax.snd e0 e1 e2) (Syntax.snd u0 u1 u2) ((components B v).2.val) := by
  constructor
  · change dispatch m .snd [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.snd (A := A) (B := B) (v := v) ((h0 ).1) (fun x => (h1 x).1) ((h2 ).1))
  · change dispatch m .snd [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.snd (A := A) (B := B) (v := v) ((h0 ).2) (fun x => (h1 x).2) ((h2 ).2))

theorem sem_ident {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (a : ↥A) (b : ↥A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (a.val))
    (h2 : Both m (ρ) e2 u2 (b.val))
    : Both m ρ (Syntax.ident e0 e1 e2) (Syntax.ident u0 u1 u2) (idSet A a b) := by
  constructor
  · change dispatch m .ident [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.ident (A := A) (a := a) (b := b) ((h0 ).1) ((h1 ).1) ((h2 ).1))
  · change dispatch m .ident [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.ident (A := A) (a := a) (b := b) ((h0 ).2) ((h1 ).2) ((h2 ).2))

theorem sem_cId {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (a : ↥A) (b : ↥A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (a.val))
    (h2 : Both m (ρ) e2 u2 (b.val))
    : Both m ρ (Syntax.cId e0 e1 e2) (Syntax.cId u0 u1 u2) (idSet A a b) := by
  constructor
  · change dispatch m .cId [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cId (A := A) (a := a) (b := b) ((h0 ).1) ((h1 ).1) ((h2 ).1))
  · change dispatch m .cId [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cId (A := A) (a := a) (b := b) ((h0 ).2) ((h1 ).2) ((h2 ).2))

theorem sem_refl {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (a : ↥A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (a.val))
    : Both m ρ (Syntax.refl e0 e1) (Syntax.refl u0 u1) ((reflex A a).val) := by
  constructor
  · change dispatch m .refl [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.refl (A := A) (a := a) ((h0 ).1) ((h1 ).1))
  · change dispatch m .refl [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.refl (A := A) (a := a) ((h0 ).2) ((h1 ).2))

theorem sem_based {e0 e1 e2 e3 e4 e5 u0 u1 u2 u3 u4 u5 : Expr} (A : ZFSet.{u}) (a : ↥A) (D : ∀ y : A, Family (idSet A a y)) (d : ↥(D a (reflex A a))) (b : ↥A) (q : ↥(idSet A a b))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (a.val))
    (h2 : ∀ (y : A) (p : idSet A a y), Both m (p.val :: y.val :: ρ) e2 u2 (D y p))
    (h3 : Both m (ρ) e3 u3 (d.val))
    (h4 : Both m (ρ) e4 u4 (b.val))
    (h5 : Both m (ρ) e5 u5 (q.val))
    : Both m ρ (Syntax.based e0 e1 e2 e3 e4 e5) (Syntax.based u0 u1 u2 u3 u4 u5) ((based A a D d b q).val) := by
  constructor
  · change dispatch m .based [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m (Expr.scope (Expr.scope e2)) ρ ys []),(fun ys => run m e3 ρ ys []),(fun ys => run m e4 ρ ys []),(fun ys => run m e5 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.based (A := A) (a := a) (D := D) (d := d) (b := b) (q := q) ((h0 ).1) ((h1 ).1) (fun y p => (h2 y p).1) ((h3 ).1) ((h4 ).1) ((h5 ).1))
  · change dispatch m .based [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m (Expr.scope (Expr.scope u2)) ρ ys []),(fun ys => run m u3 ρ ys []),(fun ys => run m u4 ρ ys []),(fun ys => run m u5 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.based (A := A) (a := a) (D := D) (d := d) (b := b) (q := q) ((h0 ).2) ((h1 ).2) (fun y p => (h2 y p).2) ((h3 ).2) ((h4 ).2) ((h5 ).2))

theorem sem_void  
    : Both m ρ (Syntax.void) (Syntax.void) (nilSet) := by
  constructor
  · change dispatch m .void [] = _
    exact dispatch_iff.mpr (Step.void  )
  · change dispatch m .void [] = _
    exact dispatch_iff.mpr (Step.void  )

theorem sem_cVoid  
    : Both m ρ (Syntax.cVoid) (Syntax.cVoid) (nilSet) := by
  constructor
  · change dispatch m .cVoid [] = _
    exact dispatch_iff.mpr (Step.cVoid  )
  · change dispatch m .cVoid [] = _
    exact dispatch_iff.mpr (Step.cVoid  )

theorem sem_unit  
    : Both m ρ (Syntax.unit) (Syntax.unit) (oneSet) := by
  constructor
  · change dispatch m .unit [] = _
    exact dispatch_iff.mpr (Step.unit  )
  · change dispatch m .unit [] = _
    exact dispatch_iff.mpr (Step.unit  )

theorem sem_cUnit  
    : Both m ρ (Syntax.cUnit) (Syntax.cUnit) (oneSet) := by
  constructor
  · change dispatch m .cUnit [] = _
    exact dispatch_iff.mpr (Step.cUnit  )
  · change dispatch m .cUnit [] = _
    exact dispatch_iff.mpr (Step.cUnit  )

theorem sem_star  
    : Both m ρ (Syntax.star) (Syntax.star) (point.val) := by
  constructor
  · change dispatch m .star [] = _
    exact dispatch_iff.mpr (Step.star  )
  · change dispatch m .star [] = _
    exact dispatch_iff.mpr (Step.star  )

theorem sem_nat  
    : Both m ρ (Syntax.nat) (Syntax.nat) (N) := by
  constructor
  · change dispatch m .nat [] = _
    exact dispatch_iff.mpr (Step.nat  )
  · change dispatch m .nat [] = _
    exact dispatch_iff.mpr (Step.nat  )

theorem sem_cNat  
    : Both m ρ (Syntax.cNat) (Syntax.cNat) (N) := by
  constructor
  · change dispatch m .cNat [] = _
    exact dispatch_iff.mpr (Step.cNat  )
  · change dispatch m .cNat [] = _
    exact dispatch_iff.mpr (Step.cNat  )

theorem sem_zero  
    : Both m ρ (Syntax.zero) (Syntax.zero) (C04_05.zero.val) := by
  constructor
  · change dispatch m .zero [] = _
    exact dispatch_iff.mpr (Step.zero  )
  · change dispatch m .zero [] = _
    exact dispatch_iff.mpr (Step.zero  )

theorem sem_univ  
    : Both m ρ (Syntax.univ) (Syntax.univ) (ZFSet.vonNeumann m.κ.ord) := by
  constructor
  · change dispatch m .univ [] = _
    exact dispatch_iff.mpr (Step.univ  )
  · change dispatch m .univ [] = _
    exact dispatch_iff.mpr (Step.univ  )

theorem sem_el {e0 u0 : Expr} (c : ↥(ZFSet.vonNeumann m.κ.ord))
    (h0 : Both m (ρ) e0 u0 (c.val))
    : Both m ρ (Syntax.el e0) (Syntax.el u0) (c.val) := by
  constructor
  · change dispatch m .el [(fun ys => run m e0 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.el (c := c) ((h0 ).1))
  · change dispatch m .el [(fun ys => run m u0 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.el (c := c) ((h0 ).2))

theorem sem_plus {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (Y : ZFSet.{u})
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (Y))
    : Both m ρ (Syntax.plus e0 e1) (Syntax.plus u0 u1) (plusSet A Y) := by
  constructor
  · change dispatch m .plus [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.plus (A := A) (Y := Y) ((h0 ).1) ((h1 ).1))
  · change dispatch m .plus [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.plus (A := A) (Y := Y) ((h0 ).2) ((h1 ).2))

theorem sem_cPlus {e0 e1 u0 u1 : Expr} (A : ZFSet.{u}) (Y : ZFSet.{u})
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (Y))
    : Both m ρ (Syntax.cPlus e0 e1) (Syntax.cPlus u0 u1) (plusSet A Y) := by
  constructor
  · change dispatch m .cPlus [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cPlus (A := A) (Y := Y) ((h0 ).1) ((h1 ).1))
  · change dispatch m .cPlus [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cPlus (A := A) (Y := Y) ((h0 ).2) ((h1 ).2))

theorem sem_left {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (Y : ZFSet.{u}) (a : ↥A)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (Y))
    (h2 : Both m (ρ) e2 u2 (a.val))
    : Both m ρ (Syntax.left e0 e1 e2) (Syntax.left u0 u1 u2) ((inject A Y (.inl a)).val) := by
  constructor
  · change dispatch m .left [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.left (A := A) (Y := Y) (a := a) ((h0 ).1) ((h1 ).1) ((h2 ).1))
  · change dispatch m .left [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.left (A := A) (Y := Y) (a := a) ((h0 ).2) ((h1 ).2) ((h2 ).2))

theorem sem_right {e0 e1 e2 u0 u1 u2 : Expr} (A : ZFSet.{u}) (Y : ZFSet.{u}) (y : ↥Y)
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (Y))
    (h2 : Both m (ρ) e2 u2 (y.val))
    : Both m ρ (Syntax.right e0 e1 e2) (Syntax.right u0 u1 u2) ((inject A Y (.inr y)).val) := by
  constructor
  · change dispatch m .right [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.right (A := A) (Y := Y) (y := y) ((h0 ).1) ((h1 ).1) ((h2 ).1))
  · change dispatch m .right [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.right (A := A) (Y := Y) (y := y) ((h0 ).2) ((h1 ).2) ((h2 ).2))

theorem sem_succ {e0 u0 : Expr} (n : ↥N)
    (h0 : Both m (ρ) e0 u0 (n.val))
    : Both m ρ (Syntax.succ e0) (Syntax.succ u0) ((C04_05.succ n).val) := by
  constructor
  · change dispatch m .succ [(fun ys => run m e0 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.succ (n := n) ((h0 ).1))
  · change dispatch m .succ [(fun ys => run m u0 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.succ (n := n) ((h0 ).2))

theorem sem_abort {e0 e1 u0 u1 : Expr} (D : Family (nilSet)) (v : ↥(nilSet))
    (h0 : ∀ (x : nilSet), Both m (x.val :: ρ) e0 u0 (D x))
    (h1 : Both m (ρ) e1 u1 (v.val))
    : Both m ρ (Syntax.abort e0 e1) (Syntax.abort u0 u1) ((absurdAt D v).val) := by
  constructor
  · change dispatch m .abort [(fun ys => run m (Expr.scope e0) ρ ys []),(fun ys => run m e1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.abort (D := D) (v := v) (fun x => (h0 x).1) ((h1 ).1))
  · change dispatch m .abort [(fun ys => run m (Expr.scope u0) ρ ys []),(fun ys => run m u1 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.abort (D := D) (v := v) (fun x => (h0 x).2) ((h1 ).2))

theorem sem_unitRec {e0 e1 e2 u0 u1 u2 : Expr} (D : Family (oneSet)) (d : ↥(D point)) (v : ↥(oneSet))
    (h0 : ∀ (x : oneSet), Both m (x.val :: ρ) e0 u0 (D x))
    (h1 : Both m (ρ) e1 u1 (d.val))
    (h2 : Both m (ρ) e2 u2 (v.val))
    : Both m ρ (Syntax.unitRec e0 e1 e2) (Syntax.unitRec u0 u1 u2) ((only D d v).val) := by
  constructor
  · change dispatch m .unitRec [(fun ys => run m (Expr.scope e0) ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m e2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.unitRec (D := D) (d := d) (v := v) (fun x => (h0 x).1) ((h1 ).1) ((h2 ).1))
  · change dispatch m .unitRec [(fun ys => run m (Expr.scope u0) ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m u2 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.unitRec (D := D) (d := d) (v := v) (fun x => (h0 x).2) ((h1 ).2) ((h2 ).2))

theorem sem_cases {e0 e1 e2 e3 e4 e5 u0 u1 u2 u3 u4 u5 : Expr} (A : ZFSet.{u}) (Y : ZFSet.{u}) (D : Family (plusSet A Y)) (l : ∀ x : A, ↥(D (inject A Y (.inl x)))) (r : ∀ y : Y, ↥(D (inject A Y (.inr y)))) (v : ↥(plusSet A Y))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : Both m (ρ) e1 u1 (Y))
    (h2 : ∀ (x : plusSet A Y), Both m (x.val :: ρ) e2 u2 (D x))
    (h3 : ∀ (x : A), Both m (x.val :: ρ) e3 u3 ((l x).val))
    (h4 : ∀ (y : Y), Both m (y.val :: ρ) e4 u4 ((r y).val))
    (h5 : Both m (ρ) e5 u5 (v.val))
    : Both m ρ (Syntax.cases e0 e1 e2 e3 e4 e5) (Syntax.cases u0 u1 u2 u3 u4 u5) ((copair A Y D l r v).val) := by
  constructor
  · change dispatch m .cases [(fun ys => run m e0 ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m (Expr.scope e2) ρ ys []),(fun ys => run m (Expr.scope e3) ρ ys []),(fun ys => run m (Expr.scope e4) ρ ys []),(fun ys => run m e5 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cases (A := A) (Y := Y) (D := D) (l := l) (r := r) (v := v) ((h0 ).1) ((h1 ).1) (fun x => (h2 x).1) (fun x => (h3 x).1) (fun y => (h4 y).1) ((h5 ).1))
  · change dispatch m .cases [(fun ys => run m u0 ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m (Expr.scope u2) ρ ys []),(fun ys => run m (Expr.scope u3) ρ ys []),(fun ys => run m (Expr.scope u4) ρ ys []),(fun ys => run m u5 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.cases (A := A) (Y := Y) (D := D) (l := l) (r := r) (v := v) ((h0 ).2) ((h1 ).2) (fun x => (h2 x).2) (fun x => (h3 x).2) (fun y => (h4 y).2) ((h5 ).2))

theorem sem_natRec {e0 e1 e2 e3 u0 u1 u2 u3 : Expr} (D : Family (N)) (z : ↥(D C04_05.zero)) (s : ∀ n : N, ↥(D n) → ↥(D (C04_05.succ n))) (v : ↥(N))
    (h0 : ∀ (x : N), Both m (x.val :: ρ) e0 u0 (D x))
    (h1 : Both m (ρ) e1 u1 (z.val))
    (h2 : ∀ (n : N) (t : D n), Both m (t.val :: n.val :: ρ) e2 u2 ((s n t).val))
    (h3 : Both m (ρ) e3 u3 (v.val))
    : Both m ρ (Syntax.natRec e0 e1 e2 e3) (Syntax.natRec u0 u1 u2 u3) ((m.J ⟨D,z,s⟩ v).val) := by
  constructor
  · change dispatch m .natRec [(fun ys => run m (Expr.scope e0) ρ ys []),(fun ys => run m e1 ρ ys []),(fun ys => run m (Expr.scope (Expr.scope e2)) ρ ys []),(fun ys => run m e3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.natRec (D := D) (z := z) (s := s) (v := v) (fun x => (h0 x).1) ((h1 ).1) (fun n t => (h2 n t).1) ((h3 ).1))
  · change dispatch m .natRec [(fun ys => run m (Expr.scope u0) ρ ys []),(fun ys => run m u1 ρ ys []),(fun ys => run m (Expr.scope (Expr.scope u2)) ρ ys []),(fun ys => run m u3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.natRec (D := D) (z := z) (s := s) (v := v) (fun x => (h0 x).2) ((h1 ).2) (fun n t => (h2 n t).2) ((h3 ).2))

theorem sem_sup {e0 e1 e2 e3 u0 u1 u2 u3 : Expr} (A : ZFSet.{u}) (B : Family A) (a : ↥A) (f : ↥(piSet (B a) (fun _ => W B)))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : Both m (ρ) e2 u2 (a.val))
    (h3 : Both m (ρ) e3 u3 (f.val))
    : Both m ρ (Syntax.sup e0 e1 e2 e3) (Syntax.sup u0 u1 u2 u3) ((m.S B ⟨a,eval (B a) (fun _ => W B) f⟩).val) := by
  constructor
  · change dispatch m .sup [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m e2 ρ ys []),(fun ys => run m e3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.sup (A := A) (B := B) (a := a) (f := f) ((h0 ).1) (fun x => (h1 x).1) ((h2 ).1) ((h3 ).1))
  · change dispatch m .sup [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m u2 ρ ys []),(fun ys => run m u3 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.sup (A := A) (B := B) (a := a) (f := f) ((h0 ).2) (fun x => (h1 x).2) ((h2 ).2) ((h3 ).2))

theorem sem_treeRec {e0 e1 e2 e3 e4 u0 u1 u2 u3 u4 : Expr} (A : ZFSet.{u}) (B : Family A) (D : Family (W B)) (d : ∀ (x : A) (f : B x → W B), ((b : B x) → ↥(D (f b))) → ↥(D (m.S B ⟨x,f⟩))) (v : ↥(W B))
    (h0 : Both m (ρ) e0 u0 (A))
    (h1 : ∀ (x : A), Both m (x.val :: ρ) e1 u1 (B x))
    (h2 : ∀ (x : W B), Both m (x.val :: ρ) e2 u2 (D x))
    (h3 : ∀ (x : A) (f : B x → W B) (g : (b : B x) → ↥(D (f b))), Both m (graph (B x) (fun b => (g b).val) :: graph (B x) (fun b => (f b).val) :: x.val :: ρ) e3 u3 ((d x f g).val))
    (h4 : Both m (ρ) e4 u4 (v.val))
    : Both m ρ (Syntax.treeRec e0 e1 e2 e3 e4) (Syntax.treeRec u0 u1 u2 u3 u4) ((m.I ⟨A,B,D,fun p => d p.1 p.2⟩ v).val) := by
  constructor
  · change dispatch m .treeRec [(fun ys => run m e0 ρ ys []),(fun ys => run m (Expr.scope e1) ρ ys []),(fun ys => run m (Expr.scope e2) ρ ys []),(fun ys => run m (Expr.scope (Expr.scope (Expr.scope e3))) ρ ys []),(fun ys => run m e4 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.treeRec (A := A) (B := B) (D := D) (d := d) (v := v) ((h0 ).1) (fun x => (h1 x).1) (fun x => (h2 x).1) (fun x f g => (h3 x f g).1) ((h4 ).1))
  · change dispatch m .treeRec [(fun ys => run m u0 ρ ys []),(fun ys => run m (Expr.scope u1) ρ ys []),(fun ys => run m (Expr.scope u2) ρ ys []),(fun ys => run m (Expr.scope (Expr.scope (Expr.scope u3))) ρ ys []),(fun ys => run m u4 ρ ys [])] = _
    exact dispatch_iff.mpr (Step.treeRec (A := A) (B := B) (D := D) (d := d) (v := v) ((h0 ).2) (fun x => (h1 x).2) (fun x => (h2 x).2) (fun x f g => (h3 x f g).2) ((h4 ).2))

theorem instOne {a : Expr} {x : ZFSet.{u}} (b : denote m (x :: ρ) t = some X)
    (e : denote m ρ a = some x) : denote m ρ (inst t [a]) = some X := by
  apply simultaneous m (x :: ρ) ρ _ _ _ _ b
  intro i y h
  cases i with
  | zero => exact e.trans h
  | succ i => exact h

theorem instTwo {a b : Expr} {x y : ZFSet.{u}} (q : denote m (x :: y :: ρ) t = some X)
    (e : denote m ρ a = some x) (f : denote m ρ b = some y) :
    denote m ρ (inst t [a,b]) = some X := by
  apply simultaneous m (x :: y :: ρ) ρ _ _ _ _ q
  intro i z h
  match i with
  | 0 => exact e.trans h
  | 1 => exact f.trans h
  | i+2 => exact h

theorem fresh {a : Expr} {x : ZFSet.{u}} (l : Values.{u})
    (q : denote m (x :: ρ) t = some X) (e : denote m (l ++ ρ) a = some x) :
    denote m (l ++ ρ) (atNew l.length t a) = some X := by
  apply simultaneous m (x :: ρ) (l ++ ρ) (env l.length [a]) _ _ _ q
  intro i z h
  cases i with
  | zero => exact e.trans h
  | succ i =>
    change (l ++ ρ)[i+l.length]? = some z
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
    exact h

theorem Both.wk (p : Both m ρ t s X) (l : Values.{u}) :
    Both m (l ++ ρ) (up l.length t) (up l.length s) X := by
  have e : ∀ i z, ρ[i]? = some z → (l ++ ρ)[i+l.length]? = some z := by
    intro i z h
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
    exact h
  exact ⟨run_rename t _ e .nil p.1,run_rename s _ e .nil p.2⟩

theorem Both.binder {x : ZFSet.{u}} (p : Both m (x :: ρ) t s X) (l : Values.{u}) :
    Both m (x :: (l ++ ρ)) (under 1 l.length t) (under 1 l.length s) X := by
  have e : ∀ i z, (x :: ρ)[i]? = some z →
      (x :: (l ++ ρ))[liftRen (· + l.length) i]? = some z := by
    intro i z h
    cases i with
    | zero => exact h
    | succ i =>
      change (l ++ ρ)[i+l.length]? = some z
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
      exact h
  exact ⟨run_rename t _ e .nil p.1,run_rename s _ e .nil p.2⟩

theorem varAt {i x} (e : ρ[i]? = some x) : Both m ρ (.var i) (.var i) x := ⟨e,e⟩

def Compare (m : Model.{u}) (Γ : Ctx) (xs ys : List Arg) :=
  ∀ i : Fin (List.zipWith (Arg.compare Γ) xs ys).length,
    Sound m (List.zipWith (Arg.compare Γ) xs ys)[i]

def Checks (m : Model.{u}) (Γ : Ctx) (xs : List Arg) :=
  ∀ i : Fin xs.length, Sound m (Arg.check Γ xs[i])

set_option maxHeartbeats 2000000
theorem Both.diag (p : Both m ρ t s X) : Both m ρ t t X := ⟨p.1,p.1⟩

open TheoryT.Syntax TheoryT.Expr
theorem form_pi {A B A' B' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩]) :
    Holds m Γ (pi A B) (pi A' B') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  have result := sem_pi X Y hX hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_sigma {A B A' B' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩]) :
    Holds m Γ (sigma A B) (sigma A' B') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  have result := sem_sigma X Y hX hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_tree {A B A' B' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩]) :
    Holds m Γ (tree A B) (tree A' B') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  have result := sem_tree X Y hX hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_lam {A B b A' B' b' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[A], b, some (B)⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[A'], b', some (B')⟩]) :
    Holds m Γ (lam A B b) (lam A' B' b') (some (pi A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  choose b hb using fun x : X => Holds.tm p2 (.cons x h hX.1) (hY x).1
  have result := sem_lam X Y b hX hY hb (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_pi X Y hX hY).1, (C04_04.encode X Y b).property⟩

theorem form_app {A B f a A' B' f' a' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], f, some (pi A B)⟩, ⟨[], a, some (A)⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[], f', some (pi A' B')⟩, ⟨[], a', some (A')⟩]) :
    Holds m Γ (app A B f a) (app A' B' f' a') (some (inst B [a])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨f,hf⟩ := Holds.tm p2 h ((sem_pi X Y hX hY).1)
  obtain ⟨i,hi⟩ := Holds.tm p3 h (hX.1)
  have result := sem_app X Y f i hX hY hf hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hY i).1 hi.1, (eval X Y f i).property⟩

theorem form_pair {A B a b A' B' a' b' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[], a', some (A')⟩, ⟨[], b', some (inst B' [a'])⟩]) :
    Holds m Γ (pair A B a b) (pair A' B' a' b') (some (sigma A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hX.1)
  obtain ⟨j,hj⟩ := Holds.tm p3 h (instOne (hY i).1 hi.1)
  have result := sem_pair X Y i j hX hY hi hj (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_sigma X Y hX hY).1, (tag Y i j).property⟩

theorem form_fst {A B v A' B' v' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[], v', some (sigma A' B')⟩]) :
    Holds m Γ (fst A B v) (fst A' B' v') (some (A)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨v,hv⟩ := Holds.tm p2 h ((sem_sigma X Y hX hY).1)
  have result := sem_fst X Y v hX hY hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, hX.1, (components Y v).1.property⟩

theorem form_snd {A B v A' B' v' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[], v', some (sigma A' B')⟩]) :
    Holds m Γ (snd A B v) (snd A' B' v') (some (inst B [fst A B v])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨v,hv⟩ := Holds.tm p2 h ((sem_sigma X Y hX hY).1)
  have result := sem_snd X Y v hX hY hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hY (components Y v).1).1 (sem_fst X Y v hX hY hv).1, (components Y v).2.property⟩

theorem form_ident {A a b A' a' b' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (A)⟩]
      [⟨[], A', none⟩, ⟨[], a', some (A')⟩, ⟨[], b', some (A')⟩]) :
    Holds m Γ (ident A a b) (ident A' a' b') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨i,hi⟩ := Holds.tm p1 h (hX.1)
  obtain ⟨j,hj⟩ := Holds.tm p2 h (hX.1)
  have result := sem_ident X i j hX hi hj (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_refl {A a A' a' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], a, some (A)⟩]
      [⟨[], A', none⟩, ⟨[], a', some (A')⟩]) :
    Holds m Γ (refl A a) (refl A' a') (some (ident A a a)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨i,hi⟩ := Holds.tm p1 h (hX.1)
  have result := sem_refl X i hX hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_ident X i i hX hi hi).1, (reflex X i).property⟩

theorem form_void 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (void) (void) (none) := by
  intro ρ h
  have result := sem_void   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_unit 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (unit) (unit) (none) := by
  intro ρ h
  have result := sem_unit   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_nat 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (nat) (nat) (none) := by
  intro ρ h
  have result := sem_nat   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_univ 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (univ) (univ) (none) := by
  intro ρ h
  have result := sem_univ   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_star 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (star) (star) (some (unit)) := by
  intro ρ h
  have result := sem_star   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_unit.1, point.property⟩

theorem form_plus {A B A' B' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], B, none⟩]
      [⟨[], A', none⟩, ⟨[], B', none⟩]) :
    Holds m Γ (plus A B) (plus A' B') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  have result := sem_plus X Y hX hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_left {A B a A' B' a' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[], a, some (A)⟩]
      [⟨[], A', none⟩, ⟨[], B', none⟩, ⟨[], a', some (A')⟩]) :
    Holds m Γ (left A B a) (left A' B' a') (some (plus A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hX.1)
  have result := sem_left X Y i hX hY hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_plus X Y hX hY).1, (inject X Y (.inl i)).property⟩

theorem form_right {A B b A' B' b' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[], b, some (B)⟩]
      [⟨[], A', none⟩, ⟨[], B', none⟩, ⟨[], b', some (B')⟩]) :
    Holds m Γ (right A B b) (right A' B' b') (some (plus A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hY.1)
  have result := sem_right X Y i hX hY hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_plus X Y hX hY).1, (inject X Y (.inr i)).property⟩

theorem form_zero 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (zero) (zero) (some (nat)) := by
  intro ρ h
  have result := sem_zero   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_nat.1, C04_05.zero.property⟩

theorem form_succ {n n' : Expr}
    (hs : Compare m Γ [⟨[], n, some (nat)⟩]
      [⟨[], n', some (nat)⟩]) :
    Holds m Γ (succ n) (succ n') (some (nat)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_nat.1)
  have result := sem_succ i hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_nat.1, (C04_05.succ i).property⟩

theorem form_el {a a' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩]
      [⟨[], a', some (univ)⟩]) :
    Holds m Γ (el a) (el a') (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  have result := sem_el i hi (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz

theorem form_cVoid 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (cVoid) (cVoid) (some (univ)) := by
  intro ρ h
  have result := sem_cVoid   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (codes m).1⟩

theorem form_cUnit 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (cUnit) (cUnit) (some (univ)) := by
  intro ρ h
  have result := sem_cUnit   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (codes m).2.1⟩

theorem form_cNat 
    (hs : Compare m Γ []
      []) :
    Holds m Γ (cNat) (cNat) (some (univ)) := by
  intro ρ h
  have result := sem_cNat   (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (codes m).2.2.1⟩

theorem form_cPlus {a b a' b' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩, ⟨[], b, some (univ)⟩]
      [⟨[], a', some (univ)⟩, ⟨[], b', some (univ)⟩]) :
    Holds m Γ (cPlus a b) (cPlus a' b') (some (univ)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  obtain ⟨j,hj⟩ := Holds.tm p1 h (sem_univ.1)
  have result := sem_cPlus i j hi hj (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, ((codes m).2.2.2 _ i.property).1 _ j.property⟩

theorem form_cPi {a b a' b' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      [⟨[], a', some (univ)⟩, ⟨[el a'], b', some (univ)⟩]) :
    Holds m Γ (cPi a b) (cPi a' b') (some (univ)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b' (Y x) := hj
  have result := sem_cPi i.val Y hi hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).1⟩

theorem form_cSigma {a b a' b' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      [⟨[], a', some (univ)⟩, ⟨[el a'], b', some (univ)⟩]) :
    Holds m Γ (cSigma a b) (cSigma a' b') (some (univ)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b' (Y x) := hj
  have result := sem_cSigma i.val Y hi hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).2.1⟩

theorem form_cTree {a b a' b' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      [⟨[], a', some (univ)⟩, ⟨[el a'], b', some (univ)⟩]) :
    Holds m Γ (cTree a b) (cTree a' b') (some (univ)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b' (Y x) := hj
  have result := sem_cTree i.val Y hi hY (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).2.2⟩

theorem form_cId {a u v a' u' v' : Expr}
    (hs : Compare m Γ [⟨[], a, some (univ)⟩, ⟨[], u, some (el a)⟩, ⟨[], v, some (el a)⟩]
      [⟨[], a', some (univ)⟩, ⟨[], u', some (el a')⟩, ⟨[], v', some (el a')⟩]) :
    Holds m Γ (cId a u v) (cId a' u' v') (some (univ)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  obtain ⟨j,hj⟩ := Holds.tm p1 h ((sem_el i hi).1)
  obtain ⟨k,hk⟩ := Holds.tm p2 h ((sem_el i hi).1)
  have result := sem_cId i j k hi hj hk (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, sem_univ.1, ((codes m).2.2.2 _ i.property).2.1 j k⟩

theorem form_based {A a D d b q A' a' D' d' b' q' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[ident (up 1 A) (up 1 a) (var 0), A], D, none⟩, ⟨[], d, some (inst D [refl A a, a])⟩, ⟨[], b, some (A)⟩, ⟨[], q, some (ident A a b)⟩]
      [⟨[], A', none⟩, ⟨[], a', some (A')⟩, ⟨[ident (up 1 A') (up 1 a') (var 0), A'], D', none⟩, ⟨[], d', some (inst D' [refl A' a', a'])⟩, ⟨[], b', some (A')⟩, ⟨[], q', some (ident A' a' b')⟩]) :
    Holds m Γ (based A a D d b q) (based A' a' D' d' b' q') (some (inst D [q, b])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  have p5 := (hs ⟨5,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨i,hi⟩ := Holds.tm p1 h (hX.1)
  choose M hM using fun (x : X) (q : idSet X i x) =>
    Holds.ty p2 (.cons q (.cons x h hX.1)
      (sem_ident X i x (hX.wk [x.val]) (hi.wk [x.val])
        (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  obtain ⟨j,hj⟩ := Holds.tm p3 h (instTwo (hM i (reflex X i)).1 (sem_refl X i hX hi).1 hi.1)
  obtain ⟨k,hk⟩ := Holds.tm p4 h (hX.1)
  obtain ⟨v,hv⟩ := Holds.tm p5 h ((sem_ident X i k hX hi hk).1)
  have result := sem_based X i M j k v hX hi hM hj hk hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instTwo (hM k v).1 hv.1 hk.1, (C04_04.based X i M j k v).property⟩

theorem form_abort {D t D' t' : Expr}
    (hs : Compare m Γ [⟨[void], D, none⟩, ⟨[], t, some (void)⟩]
      [⟨[void], D', none⟩, ⟨[], t', some (void)⟩]) :
    Holds m Γ (abort D t) (abort D' t') (some (inst D [t])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨v,hv⟩ := Holds.tm p1 h (sem_void.1)
  exact (ZFSet.notMem_empty _ v.property).elim

theorem form_unitRec {D d t D' d' t' : Expr}
    (hs : Compare m Γ [⟨[unit], D, none⟩, ⟨[], d, some (inst D [star])⟩, ⟨[], t, some (unit)⟩]
      [⟨[unit], D', none⟩, ⟨[], d', some (inst D' [star])⟩, ⟨[], t', some (unit)⟩]) :
    Holds m Γ (unitRec D d t) (unitRec D' d' t') (some (inst D [t])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  choose M hM using fun x : oneSet.{u} => Holds.ty p0 (.cons x h (sem_unit.1))
  obtain ⟨i,hi⟩ := Holds.tm p1 h (instOne (hM point).1 sem_star.1)
  obtain ⟨v,hv⟩ := Holds.tm p2 h (sem_unit.1)
  have result := sem_unitRec M i v hM hi hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM v).1 hv.1, (only M i v).property⟩

theorem form_cases {A B D l r t A' B' D' l' r' t' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], t, some (plus A B)⟩]
      [⟨[], A', none⟩, ⟨[], B', none⟩, ⟨[plus A' B'], D', none⟩, ⟨[A'], l', some (atNew 1 D' (left (up 1 A') (up 1 B') (var 0)))⟩, ⟨[B'], r', some (atNew 1 D' (right (up 1 A') (up 1 B') (var 0)))⟩, ⟨[], t', some (plus A' B')⟩]) :
    Holds m Γ (cases A B D l r t) (cases A' B' D' l' r' t') (some (inst D [t])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  have p5 := (hs ⟨5,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  choose M hM using fun x : plusSet X Y => Holds.ty p2 (.cons x h ((sem_plus X Y hX hY).1))
  choose i hi using fun x : X =>
    Holds.tm p3 (.cons x h hX.1)
      (fresh [x.val] (hM (inject X Y (.inl x))).1
        (sem_left X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  choose j hj using fun x : Y =>
    Holds.tm p4 (.cons x h hY.1)
      (fresh [x.val] (hM (inject X Y (.inr x))).1
        (sem_right X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  obtain ⟨v,hv⟩ := Holds.tm p5 h ((sem_plus X Y hX hY).1)
  have result := sem_cases X Y M i j v hX hY hM hi hj hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM v).1 hv.1, (copair X Y M i j v).property⟩

theorem form_natRec {D z s t D' z' s' t' : Expr}
    (hs : Compare m Γ [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩, ⟨[], t, some (nat)⟩]
      [⟨[nat], D', none⟩, ⟨[], z', some (inst D' [zero])⟩, ⟨[D', nat], s', some (atNew 2 D' (succ (var 1)))⟩, ⟨[], t', some (nat)⟩]) :
    Holds m Γ (natRec D z s t) (natRec D' z' s' t') (some (inst D [t])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  choose M hM using fun x : N.{u} => Holds.ty p0 (.cons x h (sem_nat.1))
  obtain ⟨i,hi⟩ := Holds.tm p1 h (instOne (hM C04_05.zero).1 sem_zero.1)
  choose k hk using fun (x : N) (y : M x) =>
    Holds.tm p2 (.cons y (.cons x h sem_nat.1) (hM x).1)
      (fresh [y.val,x.val] (hM (C04_05.succ x)).1
        (sem_succ x (varAt (i := 1) (ρ := y.val :: x.val :: ρ) rfl)).1)
  obtain ⟨v,hv⟩ := Holds.tm p3 h (sem_nat.1)
  have result := sem_natRec M i k v hM hi hk hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM v).1 hv.1, (m.J ⟨M,i,k⟩ v).property⟩

theorem form_sup {A B a f A' B' a' f' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], f, some (arr (inst B [a]) (tree A B))⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[], a', some (A')⟩, ⟨[], f', some (arr (inst B' [a']) (tree A' B'))⟩]) :
    Holds m Γ (sup A B a f) (sup A' B' a' f') (some (tree A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hX.1)
  have hiY := instOne (hY i).1 hi.1
  have hW := sem_tree X Y hX hY
  obtain ⟨j,hj⟩ := Holds.tm p3 h ((sem_pi (e1 := up 1 (tree A B)) (u1 := up 1 (tree A B)) (Y i) (fun _ => W Y) ⟨hiY,hiY⟩ (fun x => (hW.wk [x.val]).diag)).1)
  have result := sem_sup X Y i j hX hY hi hj (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, hW.1, (m.S Y ⟨i,eval (Y i) (fun _ => W Y) j⟩).property⟩

theorem form_treeRec {A B D d w A' B' D' d' w' : Expr}
    (hs : Compare m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[tree A B], D, none⟩, ⟨[ihType A B D, arr B (up 1 (tree A B)), A], d, some (stepResult A B D)⟩, ⟨[], w, some (tree A B)⟩]
      [⟨[], A', none⟩, ⟨[A'], B', none⟩, ⟨[tree A' B'], D', none⟩, ⟨[ihType A' B' D', arr B' (up 1 (tree A' B')), A'], d', some (stepResult A' B' D')⟩, ⟨[], w', some (tree A' B')⟩]) :
    Holds m Γ (treeRec A B D d w) (treeRec A' B' D' d' w') (some (inst D [w])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  have hW := sem_tree X Y hX hY
  choose M hM using fun x : W Y => Holds.ty p2 (.cons x h (hW.1))
  have step : ∀ (x : X) (f : Y x → W Y) (g : (b : Y x) → ↥(M (f b))),
      ∃ z : M (m.S Y ⟨x,f⟩), Both m
        (graph (Y x) (fun b => (g b).val) :: graph (Y x) (fun b => (f b).val) :: x.val :: ρ)
        d d' z.val := by
    intro x f g
    let F := C04_04.encode (Y x) (fun _ => W Y) f
    let G := C04_04.encode (Y x) (fun b => M (f b)) g
    have hf : denote m (x.val :: ρ) (arr B (up 1 (tree A B))) =
        some (piSet (Y x) (fun _ => W Y)) :=
      (sem_pi (e1 := up 1 (up 1 (tree A B))) (u1 := up 1 (up 1 (tree A B)))
        (Y x) (fun _ => W Y) (hY x) (fun b => ((hW.wk [x.val]).wk [b.val]).diag)).1
    have hg : denote m (F.val :: x.val :: ρ) (ihType A B D) =
        some (piSet (Y x) (fun b => M (f b))) := by
      let R := atNew 3 D (app (up 2 B) (up 4 (tree A B)) (var 1) (var 0))
      apply And.left (b := denote m (F.val :: x.val :: ρ) (pi (up 1 B) R) = some (piSet (Y x) (fun b => M (f b))))
      apply sem_pi (Y x) (fun b => M (f b)) ((hY x).wk [F.val]).diag
      intro b
      have fb := sem_app (e1 := up 4 (tree A B)) (u1 := up 4 (tree A B))
        (Y x) (fun _ => W Y) F b ((hY x).wk [b.val,F.val])
        (fun y => (hW.wk [y.val,b.val,F.val,x.val]).diag)
        (varAt (i := 1) (ρ := b.val :: F.val :: x.val :: ρ) rfl)
        (varAt (i := 0) (ρ := b.val :: F.val :: x.val :: ρ) rfl)
      unfold F at fb
      rw [eval_encode] at fb
      have v := fresh [b.val,F.val,x.val] (hM (f b)).1 fb.1
      exact ⟨v,v⟩
    have hs' := sem_sup X Y x F (hX.wk [G.val,F.val,x.val])
      (fun y => (hY y).binder [G.val,F.val,x.val])
      (varAt (i := 2) (ρ := G.val :: F.val :: x.val :: ρ) rfl)
      (varAt (i := 1) (ρ := G.val :: F.val :: x.val :: ρ) rfl)
    unfold F at hs'
    rw [eval_encode] at hs'
    exact Holds.tm p3 (.cons G (.cons F (.cons x h hX.1) hf) hg)
      (fresh [G.val,F.val,x.val] (hM (m.S Y ⟨x,f⟩)).1 hs'.1)
  choose k hk using step
  obtain ⟨v,hv⟩ := Holds.tm p4 h (hW.1)
  have result := sem_treeRec X Y M k v hX hY hM hk hv (m := m) (ρ := ρ)
  refine ⟨_,result,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM v).1 hv.1, (m.I ⟨X,Y,M,fun p => k p.1 p.2⟩ v).property⟩

theorem formation {h xs ys t u c e} (a : Form h xs t c) (b : Form h ys u e)
    (k : Compare m Γ xs ys) : Holds m Γ t u c := by
  cases a with
  | pi => cases b; exact form_pi k
  | sigma => cases b; exact form_sigma k
  | tree => cases b; exact form_tree k
  | lam => cases b; exact form_lam k
  | app => cases b; exact form_app k
  | pair => cases b; exact form_pair k
  | fst => cases b; exact form_fst k
  | snd => cases b; exact form_snd k
  | ident => cases b; exact form_ident k
  | refl => cases b; exact form_refl k
  | based => cases b; exact form_based k
  | void => cases b; exact form_void k
  | unit => cases b; exact form_unit k
  | nat => cases b; exact form_nat k
  | univ => cases b; exact form_univ k
  | star => cases b; exact form_star k
  | plus => cases b; exact form_plus k
  | left => cases b; exact form_left k
  | right => cases b; exact form_right k
  | zero => cases b; exact form_zero k
  | succ => cases b; exact form_succ k
  | abort => cases b; exact form_abort k
  | unitRec => cases b; exact form_unitRec k
  | cases => cases b; exact form_cases k
  | natRec => cases b; exact form_natRec k
  | el => cases b; exact form_el k
  | cVoid => cases b; exact form_cVoid k
  | cUnit => cases b; exact form_cUnit k
  | cNat => cases b; exact form_cNat k
  | cPlus => cases b; exact form_cPlus k
  | cPi => cases b; exact form_cPi k
  | cSigma => cases b; exact form_cSigma k
  | cTree => cases b; exact form_cTree k
  | cId => cases b; exact form_cId k
  | sup => cases b; exact form_sup k
  | treeRec => cases b; exact form_treeRec k

theorem diagonal {xs} (p : Checks m Γ xs) : Compare m Γ xs xs := by
  induction xs with
  | nil => intro i; exact Fin.elim0 i
  | cons a xs ih =>
    intro i
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact p ⟨0,Nat.zero_lt_succ _⟩
    | succ i =>
      exact ih (fun j => p j.succ) ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem law_beta {A B b a : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[A], b, some (B)⟩, ⟨[], a, some (A)⟩]) :
    Holds m Γ (app A B (lam A B b) a) (inst b [a]) (some (inst B [a])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  choose k hk using fun x : X => Holds.tm p2 (.cons x h hX.1) (hY x).1
  obtain ⟨i,hi⟩ := Holds.tm p3 h (hX.1)
  have e := sem_app X Y (C04_04.encode X Y k) i hX hY (sem_lam X Y k hX hY hk) hi
  rw [eval_encode] at e
  refine ⟨_,⟨e.1, instOne (hk i).1 hi.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hY i).1 hi.1, (k i).property⟩

theorem law_eta {A B f : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], f, some (pi A B)⟩]) :
    Holds m Γ (lam A B (app (up 1 A) (under 1 1 B) (up 1 f) (var 0))) (f) (some (pi A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨v,hv⟩ := Holds.tm p2 h ((sem_pi X Y hX hY).1)
  have e := sem_lam (e2 := app (up 1 A) (under 1 1 B) (up 1 f) (var 0)) (u2 := app (up 1 A) (under 1 1 B) (up 1 f) (var 0)) X Y (eval X Y v) hX hY (fun x =>
    sem_app (e1 := under 1 1 B) (u1 := under 1 1 B) X Y v x
      (hX.wk [x.val]) (fun y => (hY y).binder [x.val])
      (hv.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl))
  have eq : termGraph (A := Y) (eval X Y v) = v.val := congrArg Subtype.val (encode_eval X Y v)
  rw [eq] at e
  refine ⟨_,⟨e.1, hv.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_pi X Y hX hY).1, v.property⟩

theorem law_first {A B a b : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]) :
    Holds m Γ (fst A B (pair A B a b)) (a) (some (A)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hX.1)
  obtain ⟨j,hj⟩ := Holds.tm p3 h (instOne (hY i).1 hi.1)
  have e := sem_fst X Y (tag Y i j) hX hY (sem_pair X Y i j hX hY hi hj)
  rw [components_tag] at e
  refine ⟨_,⟨e.1, hi.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, hX.1, i.property⟩

theorem law_second {A B a b : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]) :
    Holds m Γ (snd A B (pair A B a b)) (b) (some (inst B [a])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨i,hi⟩ := Holds.tm p2 h (hX.1)
  obtain ⟨j,hj⟩ := Holds.tm p3 h (instOne (hY i).1 hi.1)
  have e := sem_snd X Y (tag Y i j) hX hY (sem_pair X Y i j hX hY hi hj)
  rw [components_tag] at e
  refine ⟨_,⟨e.1, hj.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hY i).1 hi.1, j.property⟩

theorem law_pairEta {A B v : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]) :
    Holds m Γ (pair A B (fst A B v) (snd A B v)) (v) (some (sigma A B)) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  obtain ⟨v,hv⟩ := Holds.tm p2 h ((sem_sigma X Y hX hY).1)
  have e := sem_pair X Y (components Y v).1 (components Y v).2 hX hY
    (sem_fst X Y v hX hY hv) (sem_snd X Y v hX hY hv)
  rw [tag_components] at e
  refine ⟨_,⟨e.1, hv.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, (sem_sigma X Y hX hY).1, v.property⟩

theorem law_basedRefl {A a D d : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[ident (up 1 A) (up 1 a) (var 0), A], D, none⟩, ⟨[], d, some (inst D [refl A a, a])⟩]) :
    Holds m Γ (based A a D d a (refl A a)) (d) (some (inst D [refl A a, a])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨i,hi⟩ := Holds.tm p1 h (hX.1)
  choose M hM using fun (x : X) (q : idSet X i x) =>
    Holds.ty p2 (.cons q (.cons x h hX.1)
      (sem_ident X i x (hX.wk [x.val]) (hi.wk [x.val])
        (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  obtain ⟨j,hj⟩ := Holds.tm p3 h (instTwo (hM i (reflex X i)).1 (sem_refl X i hX hi).1 hi.1)
  refine ⟨_,⟨(sem_based X i M j i (reflex X i) hX hi hM hj hi (sem_refl X i hX hi)).1, hj.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instTwo (hM i (reflex X i)).1 (sem_refl X i hX hi).1 hi.1, j.property⟩

theorem law_atStar {D d : Expr}
    (hs : Checks m Γ [⟨[unit], D, none⟩, ⟨[], d, some (inst D [star])⟩]) :
    Holds m Γ (unitRec D d star) (d) (some (inst D [star])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  choose M hM using fun x : oneSet.{u} => Holds.ty p0 (.cons x h (sem_unit.1))
  obtain ⟨i,hi⟩ := Holds.tm p1 h (instOne (hM point).1 sem_star.1)
  refine ⟨_,⟨(sem_unitRec M i point hM hi sem_star).1, hi.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM point).1 sem_star.1, i.property⟩

theorem law_left {A B D l r a : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], a, some (A)⟩]) :
    Holds m Γ (cases A B D l r (left A B a)) (inst l [a]) (some (inst D [left A B a])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  have p5 := (hs ⟨5,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  choose M hM using fun x : plusSet X Y => Holds.ty p2 (.cons x h ((sem_plus X Y hX hY).1))
  choose i hi using fun x : X =>
    Holds.tm p3 (.cons x h hX.1)
      (fresh [x.val] (hM (inject X Y (.inl x))).1
        (sem_left X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  choose j hj using fun x : Y =>
    Holds.tm p4 (.cons x h hY.1)
      (fresh [x.val] (hM (inject X Y (.inr x))).1
        (sem_right X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  obtain ⟨v,hv⟩ := Holds.tm p5 h (hX.1)
  have hvv := sem_left X Y v hX hY hv
  have e := sem_cases X Y M i j (inject X Y (.inl v)) hX hY hM hi hj hvv
  rw [copair_inject] at e
  refine ⟨_,⟨e.1, instOne (hi v).1 hv.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM _).1 hvv.1, (i v).property⟩

theorem law_right {A B D l r b : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], b, some (B)⟩]) :
    Holds m Γ (cases A B D l r (right A B b)) (inst r [b]) (some (inst D [right A B b])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  have p5 := (hs ⟨5,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  obtain ⟨Y,hY⟩ := Holds.ty p1 h
  choose M hM using fun x : plusSet X Y => Holds.ty p2 (.cons x h ((sem_plus X Y hX hY).1))
  choose i hi using fun x : X =>
    Holds.tm p3 (.cons x h hX.1)
      (fresh [x.val] (hM (inject X Y (.inl x))).1
        (sem_left X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  choose j hj using fun x : Y =>
    Holds.tm p4 (.cons x h hY.1)
      (fresh [x.val] (hM (inject X Y (.inr x))).1
        (sem_right X Y x (hX.wk [x.val]) (hY.wk [x.val]) (varAt (i := 0) (ρ := x.val :: ρ) rfl)).1)
  obtain ⟨v,hv⟩ := Holds.tm p5 h (hY.1)
  have hvv := sem_right X Y v hX hY hv
  have e := sem_cases X Y M i j (inject X Y (.inr v)) hX hY hM hi hj hvv
  rw [copair_inject] at e
  refine ⟨_,⟨e.1, instOne (hj v).1 hv.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM _).1 hvv.1, (j v).property⟩

theorem law_atZero {D z s : Expr}
    (hs : Checks m Γ [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩]) :
    Holds m Γ (natRec D z s zero) (z) (some (inst D [zero])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  choose M hM using fun x : N.{u} => Holds.ty p0 (.cons x h (sem_nat.1))
  obtain ⟨i,hi⟩ := Holds.tm p1 h (instOne (hM C04_05.zero).1 sem_zero.1)
  choose k hk using fun (x : N) (y : M x) =>
    Holds.tm p2 (.cons y (.cons x h sem_nat.1) (hM x).1)
      (fresh [y.val,x.val] (hM (C04_05.succ x)).1
        (sem_succ x (varAt (i := 1) (ρ := y.val :: x.val :: ρ) rfl)).1)
  have e := sem_natRec M i k C04_05.zero hM hi hk sem_zero
  have eq : m.J ⟨M,i,k⟩ C04_05.zero = i := (m.natLaw ⟨M,i,k⟩).1
  rw [eq] at e
  refine ⟨_,⟨e.1, hi.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM _).1 sem_zero.1, i.property⟩

theorem law_atSucc {D z s n : Expr}
    (hs : Checks m Γ [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩, ⟨[], n, some (nat)⟩]) :
    Holds m Γ (natRec D z s (succ n)) (inst s [natRec D z s n, n]) (some (inst D [succ n])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  choose M hM using fun x : N.{u} => Holds.ty p0 (.cons x h (sem_nat.1))
  obtain ⟨i,hi⟩ := Holds.tm p1 h (instOne (hM C04_05.zero).1 sem_zero.1)
  choose k hk using fun (x : N) (y : M x) =>
    Holds.tm p2 (.cons y (.cons x h sem_nat.1) (hM x).1)
      (fresh [y.val,x.val] (hM (C04_05.succ x)).1
        (sem_succ x (varAt (i := 1) (ρ := y.val :: x.val :: ρ) rfl)).1)
  obtain ⟨v,hv⟩ := Holds.tm p3 h (sem_nat.1)
  have u := sem_natRec M i k v hM hi hk hv
  have e := sem_natRec M i k (C04_05.succ v) hM hi hk (sem_succ v hv)
  have eq : m.J ⟨M,i,k⟩ (C04_05.succ v) = k v (m.J ⟨M,i,k⟩ v) := (m.natLaw ⟨M,i,k⟩).2 v
  rw [eq] at e
  refine ⟨_,⟨e.1, instTwo (hk v _).1 u.1 hv.1⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_, instOne (hM _).1 (sem_succ v hv).1, (k v (m.J ⟨M,i,k⟩ v)).property⟩

theorem law_cVoid 
    (hs : Checks m Γ []) :
    Holds m Γ (el (cVoid)) (void) (none) := by
  intro ρ h
  have hc := sem_cVoid   (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (codes m).1
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, sem_void.1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cUnit 
    (hs : Checks m Γ []) :
    Holds m Γ (el (cUnit)) (unit) (none) := by
  intro ρ h
  have hc := sem_cUnit   (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (codes m).2.1
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, sem_unit.1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cNat 
    (hs : Checks m Γ []) :
    Holds m Γ (el (cNat)) (nat) (none) := by
  intro ρ h
  have hc := sem_cNat   (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (codes m).2.2.1
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, sem_nat.1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cPlus {a b : Expr}
    (hs : Checks m Γ [⟨[], a, some (univ)⟩, ⟨[], b, some (univ)⟩]) :
    Holds m Γ (el (cPlus a b)) (plus (el a) (el b)) (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  obtain ⟨j,hj⟩ := Holds.tm p1 h (sem_univ.1)
  have hc := sem_cPlus i j hi hj (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := ((codes m).2.2.2 _ i.property).1 _ j.property
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, (sem_plus i.val j.val (sem_el i hi) (sem_el j hj)).1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cPi {a b : Expr}
    (hs : Checks m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]) :
    Holds m Γ (el (cPi a b)) (pi (el a) (el b)) (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b (Y x) := hj
  have hc := sem_cPi i.val Y hi hY (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).1
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, (sem_pi i.val Y (sem_el i hi) (fun x => sem_el (j x) (hj x))).1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cSigma {a b : Expr}
    (hs : Checks m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]) :
    Holds m Γ (el (cSigma a b)) (sigma (el a) (el b)) (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b (Y x) := hj
  have hc := sem_cSigma i.val Y hi hY (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).2.1
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, (sem_sigma i.val Y (sem_el i hi) (fun x => sem_el (j x) (hj x))).1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cTree {a b : Expr}
    (hs : Checks m Γ [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]) :
    Holds m Γ (el (cTree a b)) (tree (el a) (el b)) (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  choose j hj using fun x : i.val => Holds.tm p1 (.cons x h (sem_el i hi).1) sem_univ.1
  let Y : Family i.val := fun x => (j x).val
  have hY : ∀ x : i.val, Both m (x.val :: ρ) b b (Y x) := hj
  have hc := sem_cTree i.val Y hi hY (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := (((codes m).2.2.2 _ i.property).2.2 Y (fun x => (j x).property)).2.2
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, (sem_tree i.val Y (sem_el i hi) (fun x => sem_el (j x) (hj x))).1⟩,?_⟩
  intro Z hz; cases hz

theorem law_cId {a u v : Expr}
    (hs : Checks m Γ [⟨[], a, some (univ)⟩, ⟨[], u, some (el a)⟩, ⟨[], v, some (el a)⟩]) :
    Holds m Γ (el (cId a u v)) (ident (el a) u v) (none) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  obtain ⟨i,hi⟩ := Holds.tm p0 h (sem_univ.1)
  obtain ⟨j,hj⟩ := Holds.tm p1 h ((sem_el i hi).1)
  obtain ⟨k,hk⟩ := Holds.tm p2 h ((sem_el i hi).1)
  have hc := sem_cId i j k hi hj hk (m := m) (ρ := ρ)
  have mem : _ ∈ ZFSet.vonNeumann m.κ.ord := ((codes m).2.2.2 _ i.property).2.1 j k
  refine ⟨_,⟨(sem_el ⟨_,mem⟩ hc).1, (sem_ident i.val j k (sem_el i hi) hj hk).1⟩,?_⟩
  intro Z hz; cases hz

theorem Both.three {x y z : ZFSet.{u}} (p : Both m (x :: y :: z :: ρ) t s X) (a : ZFSet.{u}) :
    Both m (x :: y :: z :: a :: ρ) (under 3 1 t) (under 3 1 s) X := by
  have e : ∀ i b, (x :: y :: z :: ρ)[i]? = some b →
      (x :: y :: z :: a :: ρ)[Nat.repeat liftRen 3 (· + 1) i]? = some b := by
    intro i b h
    match i with
    | 0 | 1 | 2 | _+3 => exact h
  exact ⟨run_rename t _ e .nil p.1,run_rename s _ e .nil p.2⟩

theorem instThree {a b c : Expr} {x y z : ZFSet.{u}}
    (q : denote m (x :: y :: z :: ρ) t = some X)
    (e : denote m ρ a = some x) (f : denote m ρ b = some y) (g : denote m ρ c = some z) :
    denote m ρ (inst t [a,b,c]) = some X := by
  apply simultaneous m (x :: y :: z :: ρ) ρ _ _ _ _ q
  intro i v h
  match i with
  | 0 => exact e.trans h
  | 1 => exact f.trans h
  | 2 => exact g.trans h
  | i+3 => exact h

theorem law_atSup {A B D d a f : Expr}
    (hs : Checks m Γ [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[tree A B], D, none⟩, ⟨[ihType A B D, arr B (up 1 (tree A B)), A], d, some (stepResult A B D)⟩, ⟨[], a, some (A)⟩, ⟨[], f, some (arr (inst B [a]) (tree A B))⟩]) :
    Holds m Γ (treeRec A B D d (sup A B a f)) (inst d [recursiveSection A B D d a f, f, a]) (some (inst D [sup A B a f])) := by
  intro ρ h
  have p0 := (hs ⟨0,of_decide_eq_true rfl⟩).2
  have p1 := (hs ⟨1,of_decide_eq_true rfl⟩).2
  have p2 := (hs ⟨2,of_decide_eq_true rfl⟩).2
  have p3 := (hs ⟨3,of_decide_eq_true rfl⟩).2
  have p4 := (hs ⟨4,of_decide_eq_true rfl⟩).2
  have p5 := (hs ⟨5,of_decide_eq_true rfl⟩).2
  obtain ⟨X,hX⟩ := Holds.ty p0 h
  choose Y hY using fun x : X => Holds.ty p1 (.cons x h hX.1)
  have hW := sem_tree X Y hX hY
  choose M hM using fun x : W Y => Holds.ty p2 (.cons x h (hW.1))
  have step : ∀ (x : X) (f : Y x → W Y) (g : (b : Y x) → ↥(M (f b))),
      ∃ z : M (m.S Y ⟨x,f⟩), Both m
        (graph (Y x) (fun b => (g b).val) :: graph (Y x) (fun b => (f b).val) :: x.val :: ρ)
        d d z.val := by
    intro x f g
    let F := C04_04.encode (Y x) (fun _ => W Y) f
    let G := C04_04.encode (Y x) (fun b => M (f b)) g
    have hf : denote m (x.val :: ρ) (arr B (up 1 (tree A B))) =
        some (piSet (Y x) (fun _ => W Y)) :=
      (sem_pi (e1 := up 1 (up 1 (tree A B))) (u1 := up 1 (up 1 (tree A B)))
        (Y x) (fun _ => W Y) (hY x) (fun b => ((hW.wk [x.val]).wk [b.val]).diag)).1
    have hg : denote m (F.val :: x.val :: ρ) (ihType A B D) =
        some (piSet (Y x) (fun b => M (f b))) := by
      let R := atNew 3 D (app (up 2 B) (up 4 (tree A B)) (var 1) (var 0))
      apply And.left (b := denote m (F.val :: x.val :: ρ) (pi (up 1 B) R) = some (piSet (Y x) (fun b => M (f b))))
      apply sem_pi (Y x) (fun b => M (f b)) ((hY x).wk [F.val]).diag
      intro b
      have fb := sem_app (e1 := up 4 (tree A B)) (u1 := up 4 (tree A B))
        (Y x) (fun _ => W Y) F b ((hY x).wk [b.val,F.val])
        (fun y => (hW.wk [y.val,b.val,F.val,x.val]).diag)
        (varAt (i := 1) (ρ := b.val :: F.val :: x.val :: ρ) rfl)
        (varAt (i := 0) (ρ := b.val :: F.val :: x.val :: ρ) rfl)
      unfold F at fb
      rw [eval_encode] at fb
      have v := fresh [b.val,F.val,x.val] (hM (f b)).1 fb.1
      exact ⟨v,v⟩
    have hs' := sem_sup X Y x F (hX.wk [G.val,F.val,x.val])
      (fun y => (hY y).binder [G.val,F.val,x.val])
      (varAt (i := 2) (ρ := G.val :: F.val :: x.val :: ρ) rfl)
      (varAt (i := 1) (ρ := G.val :: F.val :: x.val :: ρ) rfl)
    unfold F at hs'
    rw [eval_encode] at hs'
    exact Holds.tm p3 (.cons G (.cons F (.cons x h hX.1) hf) hg)
      (fresh [G.val,F.val,x.val] (hM (m.S Y ⟨x,f⟩)).1 hs'.1)
  choose k hk using step
  obtain ⟨i,hi⟩ := Holds.tm p4 h (hX.1)
  have hiY := instOne (hY i).1 hi.1
  obtain ⟨j,hj⟩ := Holds.tm p5 h ((sem_pi (e1 := up 1 (tree A B)) (u1 := up 1 (tree A B)) (Y i) (fun _ => W Y) ⟨hiY,hiY⟩ (fun x => (hW.wk [x.val]).diag)).1)
  let F := eval (Y i) (fun _ => W Y) j
  let data : TreeData m.S := ⟨X,Y,M,fun p => k p.1 p.2⟩
  let G : (b : Y i) → ↥(M (F b)) := fun b => m.I data (F b)
  have eq : graph (Y i) (fun b => (F b).val) = j.val :=
    congrArg Subtype.val (encode_eval (Y i) (fun _ => W Y) j)
  have recArg : Both m ρ (recursiveSection A B D d a f) (recursiveSection A B D d a f)
      (graph (Y i) (fun b => (G b).val)) := by
    let C := inst B [a]
    let fb := app (up 1 C) (up 2 (tree A B)) (up 1 f) (var 0)
    have appVal (b : Y i) : Both m (b.val :: ρ) fb fb (F b).val := by
      apply sem_app (Y i) (fun _ => W Y) j b
      · exact (Both.wk (m := m) (ρ := ρ) (t := C) (s := C) ⟨hiY,hiY⟩ [b.val])
      · intro y
        exact hW.wk [y.val,b.val]
      · exact hj.wk [b.val]
      · exact varAt rfl
    apply sem_lam (Y i) (fun b => M (F b)) G ⟨hiY,hiY⟩
    · intro b
      have r := fresh [b.val] (hM (F b)).1 (appVal b).1
      exact ⟨r,r⟩
    · intro b
      apply sem_treeRec X Y M k (F b)
      · exact hX.wk [b.val]
      · intro y
        exact (hY y).binder [b.val]
      · intro y
        exact (hM y).binder [b.val]
      · intro y l r
        exact (hk y l r).three b.val
      · exact appVal b
  have supVal := sem_sup X Y i j hX hY hi hj
  have e := sem_treeRec X Y M k (m.S Y ⟨i,F⟩) hX hY hM hk supVal
  have law : m.I data (m.S Y ⟨i,F⟩) = k i F G := m.treeLaw data ⟨i,F⟩
  have rhs := instThree (hk i F G).1 recArg.1 (hj.1.trans (congrArg some eq.symm)) hi.1
  refine ⟨(k i F G).val,⟨e.1.trans (congrArg (fun v => some v.val) law),rhs⟩,?_⟩
  intro Z hz; cases hz
  exact ⟨_,instOne (hM _).1 supVal.1,(k i F G).property⟩

theorem computation {l xs t u c} (a : Compute l xs t u c)
    (k : Checks m Γ xs) : Holds m Γ t u c := by
  cases a with
  | beta => exact law_beta k
  | eta => exact law_eta k
  | first => exact law_first k
  | second => exact law_second k
  | pairEta => exact law_pairEta k
  | basedRefl => exact law_basedRefl k
  | atStar => exact law_atStar k
  | left => exact law_left k
  | right => exact law_right k
  | atZero => exact law_atZero k
  | atSucc => exact law_atSucc k
  | atSup => exact law_atSup k
  | cVoid => exact law_cVoid k
  | cUnit => exact law_cUnit k
  | cNat => exact law_cNat k
  | cPlus => exact law_cPlus k
  | cPi => exact law_cPi k
  | cSigma => exact law_cSigma k
  | cTree => exact law_cTree k
  | cId => exact law_cId k

theorem Holds.convert {B} (p : Holds m Γ t s (some A)) (q : Holds m Γ A B none) :
    Holds m Γ t s (some B) := by
  intro δ d
  obtain ⟨Y,hY⟩ := q.ty d
  obtain ⟨v,hv⟩ := p.tm d hY.1
  refine ⟨_,hv,?_⟩
  intro Z hz
  cases hz
  exact ⟨Y,hY.2,v.property⟩

theorem soundness : Expected.soundness.{u} := by
  intro m j hj
  obtain ⟨d⟩ := hj
  induction d with
  | empty =>
    refine ⟨_,_,.nil,fun δ => ⟨?_,?_⟩⟩
    · intro h
      cases h
      exact ⟨point,rfl⟩
    · rintro ⟨_,rfl⟩
      exact .nil
  | extend _ _ v a => exact Context.cons v a.2
  | lookup _ h v =>
    refine ⟨v,fun δ p => ?_⟩
    obtain ⟨Y,e,x,hx⟩ := lookup p h
    refine ⟨_,varAt hx,?_⟩
    intro Z hz
    cases hz
    exact ⟨Y,e,x.property⟩
  | form _ f _ _ v a => exact ⟨v,formation f f (diagonal a)⟩
  | compute _ f _ _ v a => exact ⟨v,computation f a⟩
  | congr _ f g _ _ _ _ _ v _ _ z => exact ⟨v,formation f g z⟩
  | reflexive _ a => exact a
  | symmetric _ a =>
    refine ⟨a.1, fun δ p => ?_⟩
    obtain ⟨x,hx,c⟩ := a.2 δ p
    exact ⟨x,⟨hx.2,hx.1⟩,c⟩
  | transitive _ _ a b =>
    refine ⟨a.1, fun δ p => ?_⟩
    obtain ⟨x,hx,c⟩ := a.2 δ p
    obtain ⟨y,hy,_⟩ := b.2 δ p
    exact ⟨x,⟨hx.1,hy.2.trans (hy.1.symm.trans hx.2)⟩,c⟩
  | convert _ _ a b | convertEq _ _ a b => exact ⟨a.1,Holds.convert a.2 b.2⟩
  | additional g => exact False.elim g

theorem consistency : Expected.consistency.{u} := by
  intro κ h
  obtain ⟨m,_⟩ := existence κ h
  have noTerm : ∀ t, ¬ T (tm [] t Syntax.void) := by
    intro t ht
    obtain ⟨x,_⟩ := Holds.tm (soundness m _ ht).2 .nil sem_void.1
    exact ZFSet.notMem_empty _ x.property
  refine ⟨noTerm,?_⟩
  intro B hb t ht
  exact noTerm (C04_03.expand (C04_03.compile B) t) ((C04_03.expansion hb).2.2.2.1 ht)

theorem graphs : Expected.graphs.{u} := by
  intro m Γ t s C h
  obtain ⟨⟨G,r,tr,hr⟩,p⟩ := soundness m _ h
  choose f hf using fun g => p (r g) ((hr _).mpr ⟨g,rfl⟩)
  refine ⟨G,r,tr,f,(SetOperations.actual (H := G) f).1,fun g => (hf g).1,?_⟩
  intro A e
  choose B hB using fun g => (hf g).2 A e
  let v : Term B := fun g => ⟨f g,(hB g).2⟩
  exact ⟨B,fun g => (hB g).1,(SetOperations.actual (H := G) B).2.2.2.2.2.1 v⟩

theorem expanded : Expected.expanded.{u} := by
  intro m B hb j hj k
  have d : T k := (C04_03.expansion hb).2.2.2.1 hj
  exact ⟨soundness m k d,fun E Z c _ => (TCodes.adequacy E Z c).1 k d⟩

end
end PC2D1.FND04.C04_07

namespace PC2D1.FND04.C04_07.Internal
open TCodes TCodes.Alphabet TInterpret.Internal SetFamilies JointFoundations.FND02
open JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
open private evalD constD varD pD relD eqD tagEq pairEq shiftOne addLink matchesD tripleD
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {c : Alphabet M}
variable {R : Eval M} {G t v a U one o : M}
variable (Z : modelsZF E) (hc : Realizes E c)

include Z in
theorem realize (r : Readable E R) (f : Functional R) (h : Pointwise c E R G t v a) :
    Realized c E R G t v a := by
  have build (x : M) (p : ∀ i, E i G → ∃ z, At c R x i z) :
      ∃ g, graphOn E g G ∧ ∀ i z, graphValue E g i z → At c R x i z := by
    apply SetOperations.build Z G (At c R x)
    · exact evalD r (constD x) (varD true) (constD c.nil) (constD c.nil) (varD false)
    intro i hi
    obtain ⟨z,w⟩ := p i hi
    exact ⟨z,w,fun _ q => f _ _ _ _ _ _ q w⟩
  obtain ⟨g,b,w⟩ := build t fun i hi => (h i hi).imp fun _ q => q.1
  refine ⟨g,b,?_,?_⟩
  · intro i z hz
    obtain ⟨y,u,q,_⟩ := h i (SetOperations.dom b hz)
    exact ⟨w i z hz,(f _ _ _ _ _ _ u (w i z hz)) ▸ q⟩
  intro A ha
  obtain ⟨B,d,k⟩ := build A fun i hi => by
    obtain ⟨_,_,_,q⟩ := h i hi
    exact (q A ha).imp fun _ l => l.1
  refine ⟨B,⟨d,b,?_⟩,k⟩
  intro i X z hX hz
  obtain ⟨y,u,_,q⟩ := h i (SetOperations.dom b hz)
  obtain ⟨Y,p,l⟩ := q A ha
  rw [← f _ _ _ _ _ _ p (k i X hX), ← f _ _ _ _ _ _ u (w i z hz)]
  exact l

/-- A dispatcher may also implement extra heads. Primitive programs
and their interpretation remain fixed. -/
class Runtime (c : Alphabet M) (E : M → M → Prop) (U one o : M) where
  dispatch : HeadRule M
  laws : TCalls.Semantics c E U one o dispatch

abbrev evaluateWith (c : Alphabet M) (E : M → M → Prop) (U one o : M)
    [rt : Runtime c E U one o] := interpret c E rt.dispatch

open private foldD foldNil foldCons foldUniq extendByD extendByUnique
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
structure ContextLaws (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one : M) : Prop where
  formula : Reflection.Def₂ E (ContextSet c R E one)
  uniq : ∀ g G X, ContextSet c R E one g G → ContextSet c R E one g X → G = X
  empty : ∀ X, ContextSet c R E one c.nil X ↔ X = one
  cons : ∀ g e X, ContextSet c R E one (c.p e g) X ↔
    ∃ G, ContextSet c R E one g G ∧ ExtendBy c R E c.nil e G X
  extend : ∀ g G e, ContextSet c R E one g G → (∀ r, E r G → ∃ z, At c R e r z) →
    ∃ X, ContextSet c R E one (c.p e g) X

include Z hc in
theorem contextLaws (U one o : M) [rt : Runtime c E U one o] :
    ContextLaws c E (evaluateWith c E U one o) one := by
  obtain ⟨_,r,f,_⟩ := rt.laws
  let V := evaluateWith c E U one o
  have pe : HeadD E (ExtendBy c V E) := extendByD Z hc r
  refine ⟨?_,fun _ _ _ h v => foldUniq Z hc pe (extendByUnique Z hc f) h v,
    foldNil Z hc pe one c.nil,fun g e X => foldCons Z hc pe one c.nil e g X,?_⟩
  · intro α i j
    exact (foldD Z hc pe one (0 : Fin 3) 1 2).sub ![.inr c.nil,.inl i,.inl j]
  intro g G e h p
  have total (i) (hi : E i G) : ∃! z, At c V e i z := by
    obtain ⟨z,k⟩ := p i hi
    exact ⟨z,k,fun _ l => f _ _ _ _ _ _ l k⟩
  obtain ⟨F,b,w⟩ := SetOperations.build Z G (At c V e)
    (evalD r (constD e) (varD true) (constD c.nil) (constD c.nil) (varD false)) total
  obtain ⟨Y,t,_⟩ := SetOperations.extension Z b
  exact ⟨Y,(foldCons Z hc pe _ _ _ _ _).mpr ⟨G,h,F,t,w⟩⟩

variable [rt : Runtime c E U one o]

include Z hc
theorem voidValue (d z : M) :
    At c (evaluateWith c E U one o) (c.atom (c.encHead .void)) d z ↔ z = c.nil := by
  have k := (rt.laws).2.2.2.1
  refine (k 11 d c.nil z).trans ?_
  change Execute c E _ (table c E U one o 11) _ _ ↔ _
  simp [table,constResult,Execute,UniqueAt]
  exact Eq.symm

private theorem noSection {X x : M} (p : ∀ x, E x one ↔ x = c.nil)
    (q : ContextSet c (evaluateWith c E U one o) E one c.nil X)
    (l : Pointwise c E (evaluateWith c E U one o) X x x (c.someC (c.atom (c.encHead .void)))) :
    False := by
  have e := ((contextLaws Z hc U one o).empty X).mp q
  subst X
  obtain ⟨z,_,_,w⟩ := l c.nil ((p _).mpr rfl)
  obtain ⟨Y,y,b⟩ := w _ rfl
  exact hc.1 z ((voidValue Z hc _ _).mp y ▸ b)

theorem consequences (p : ∀ x, E x one ↔ x = c.nil)
    (h : Judgments c E (evaluateWith c E U one o) one (Pointwise c E (evaluateWith c E U one o))) :
    Judgments c E (evaluateWith c E U one o) one (Realized c E (evaluateWith c E U one o)) ∧
    Consistent c E c.nil := by
  obtain ⟨_,r,f,_⟩ := rt.laws
  refine ⟨⟨h.1,?_,?_⟩,?_⟩
  · intro g x b d
    obtain ⟨X,q,l⟩ := h.2.1 g x b d
    exact ⟨X,q,realize Z r f l⟩
  · intro g x y b d
    obtain ⟨X,q,l⟩ := h.2.2 g x y b d
    exact ⟨X,q,realize Z r f l⟩
  intro x d
  obtain ⟨X,q,l⟩ := h.2.1 _ _ _ d
  exact noSection Z hc p q l

omit Z hc in
private def Slot (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one j : M) :=
  ∀ g i A, j = c.get g i A → ∀ G, ContextSet c R E one g G →
    ∀ r, E r G → ∃ d X x, Matches c R E (c.shift (c.p c.nil i)) d r ∧
      At c R A d X ∧ At c R (c.v i) r x ∧ E x X

set_option maxHeartbeats 1500000 in
private theorem slotD (U one o : M) [rt : Runtime c E U one o] :
    D E (fun s : Unit → M => Slot c E (evaluateWith c E U one o) one (s ())) := by
  have r : Readable E (evaluateWith c E U one o) := (rt.laws).2.1
  have cd : Reflection.Def₂ E (ContextSet c (evaluateWith c E U one o) E one) := (contextLaws Z hc U one o).formula
  unfold Slot At
  simp only [Alphabet.get,Alphabet.v,shift,Alphabet.tag,seq,List.foldr_cons,List.foldr_nil]
  repeat' first
    | apply relD (P := ContextSet _ _ _ _) cd
    | apply tripleD (P := Matches _ _ _) (matchesD Z hc r)
    | apply evalD r
    | apply D.and
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem unpackPoint {g A r : M}
    (h : ContextSet c (evaluateWith c E U one o) E one (c.p A g) G) (hr : E r G) :
    ∃ H d X x, ContextSet c (evaluateWith c E U one o) E one g H ∧ E d H ∧
      At c (evaluateWith c E U one o) A d X ∧ E x X ∧ r = c.p d x := by
  obtain ⟨H,b,B,k,w⟩ := ((contextLaws Z hc U one o).cons g A G).mp h
  obtain ⟨d,X,x,s,t,u,q⟩ := (k.2 r).mp hr
  exact ⟨H,d,X,x,b,s,w _ _ t,u,(pairExists E Z d x).unique q (hc.2 d x)⟩

private theorem otherSlot (U one o : M) [rt : Runtime c E U one o] (n : Nat) (l : List M) (h : n ≠ 3) :
    Slot c E (evaluateWith c E U one o) one (c.tag n l) := by
  simp [Slot,Alphabet.get,tagEq Z hc,h]

set_option maxHeartbeats 1500000 in
private theorem slotStep (U one o : M) [rt : Runtime c E U one o] (j : M) (ps : List M) (a : c.Clause j ps)
    (ih : ∀ y ∈ ps, Slot c E (evaluateWith c E U one o) one y) :
    Slot c E (evaluateWith c E U one o) one j := by
  have m := (rt.laws).1
  cases a with
  | head A g =>
    intro g' i B eq G h r hr
    simp [Alphabet.get,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨H,d,X,x,_,_,u,b,rfl⟩ := unpackPoint Z hc h hr
    exact ⟨d,X,x,shiftOne Z hc d x,u,(m.newest _ _ _).mpr rfl,b⟩
  | tailGet A g i B =>
    intro g' i' B' eq G h r hr
    simp [Alphabet.get,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨H,d,_,x,k,l,_,_,rfl⟩ := unpackPoint Z hc h hr
    obtain ⟨w,X,y,⟨S,e,p⟩,u,t,b⟩ := ih _ (.head _) g i B rfl H k d l
    refine ⟨w,X,y,addLink Z hc p ?_,u,(m.older _ _ _ _).mpr t,b⟩
    exact .inr (.inl ⟨c.p c.nil i,d,x,rfl,rfl,e⟩)
  | _ => exact otherSlot Z hc U one o _ _ (by decide)

theorem lookup {g i A B : M}
    (h : ContextSet c (evaluateWith c E U one o) E one g G)
    (p : c.Accepted E (c.get g i A))
    (q : c.Accepted E (c.sub (c.shift (c.p c.nil i)) A B)) :
    Pointwise c E (evaluateWith c E U one o) G (c.v i) (c.v i) (c.someC B) := by
  have s := (TCodes.verification E Z c hc).2.2.2 _ (slotD Z hc U one o)
    (slotStep Z hc U one o) _ p
  intro r hr
  obtain ⟨d,X,x,k,l,t,b⟩ := s g i A rfl G h r hr
  refine ⟨x,t,t,?_⟩
  intro Y eq
  have e : B = Y := (((TCodes.coding E Z).2 c hc).1 _ _ _ _ eq).1
  subst Y
  exact ⟨X,(rt.laws).2.2.2.2.1 _ _ _ _ _ q k _ _ _ l,b⟩

open private merge from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section Descent
omit Z hc
variable (P : M → Prop)
private def Covered (c : Alphabet M) (E : M → M → Prop) (B : M) : Nat → M → Prop
  | 0, _ => True
  | n+1, l => ∀ y t, l = c.p y t → E y B ∧ Covered c E B n t

private def ClosedUnder (c : Alphabet M) (E : M → M → Prop) (P : M → Prop) (B : M) :=
  ∀ j l, E (c.p j l) B → P j ∧ Covered c E B 20 l

private def GoodNode (c : Alphabet M) (E : M → M → Prop) (P : M → Prop) (x : M) :=
  ∃ B, E x B ∧ ClosedUnder c E P B

def Safe (c : Alphabet M) (E : M → M → Prop) (P : M → Prop) (j : M) :=
  ∃ l, c.Checked E (c.p j l) ∧ GoodNode c E P (c.p j l)

theorem Safe.accepted {P : M → Prop} {j : M} (h : Safe c E P j) : c.Accepted E j :=
  h.imp fun _ q => q.1

theorem Safe.property {P : M → Prop} {j : M} (h : Safe c E P j) : P j := by
  obtain ⟨l,_,B,b,k⟩ := h
  exact (k j l b).1

private theorem coveredMono {A B : M} (h : ∀ x, E x A → E x B) (n : Nat) (l : M)
    (p : Covered c E A n l) : Covered c E B n l := by
  induction n generalizing l with
  | zero => trivial
  | succ n ih =>
    intro y t e
    exact ⟨h _ (p y t e).1,ih _ (p y t e).2⟩

private theorem coveredMem {B : M} (xs : List M) (n : Nat) (hn : xs.length ≤ n)
    (p : Covered c E B n (c.seq xs)) : ∀ x ∈ xs, E x B := by
  induction xs generalizing n with
  | nil => simp
  | cons y ys ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨a,b⟩ := p y (c.seq ys) rfl
      intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact a
      · exact ih n (Nat.le_of_succ_le_succ hn) b x u

include Z hc

private theorem coveredSeq {B : M} (xs : List M) (n : Nat) (h : ∀ x ∈ xs, E x B) :
    Covered c E B n (c.seq xs) := by
  induction n generalizing xs with
  | zero => trivial
  | succ n ih =>
    intro y t eq
    cases xs with
    | nil => exact (((TCodes.coding E Z).2 c hc).2.1 _ _ eq.symm).elim
    | cons x xs =>
      obtain ⟨rfl,rfl⟩ := ((TCodes.coding E Z).2 c hc).1 x (c.seq xs) y t eq
      exact ⟨h _ (.head _),ih xs fun z hz => h z (.tail _ hz)⟩

private theorem coveredD (n : Nat) {α : Type} (b l : α) :
    D E (fun s => Covered c E (s b) n (s l)) := by
  induction n generalizing α with
  | zero => exact (eqD E l l).cong fun _ => iff_of_true rfl trivial
  | succ n ih =>
    simp only [Covered]
    apply D.all
    apply D.all
    apply D.imp
    · apply relD (P := Eq) (eqD _) <;> first | apply varD | apply pD Z hc <;> apply varD
    exact (D.mem _ _ _).and (ih _ _)

private theorem goodNodeD (d : D E (fun s : Unit → M => P (s ()))) :
    D E (fun s : Unit → M => GoodNode c E P (s ())) := by
  unfold GoodNode ClosedUnder
  apply D.ex
  apply D.and
  · exact D.mem _ _ _
  apply D.all
  apply D.all
  apply D.imp
  · apply relD (P := _) (D.mem _) <;> first | apply varD | apply pD Z hc <;> apply varD
  exact (d.sub (fun _ => .inl (some none))).and (coveredD Z hc 20 _ _)

private theorem gather (xs : List M) (h : ∀ x ∈ xs, GoodNode c E P x) :
    ∃ B, ClosedUnder c E P B ∧ ∀ x ∈ xs, E x B := by
  induction xs with
  | nil => exact ⟨c.nil,fun _ _ a => (hc.1 _ a).elim,by simp⟩
  | cons x xs ih =>
    obtain ⟨A,a,b⟩ := h x (.head _)
    obtain ⟨B,k,l⟩ := ih fun y hy => h y (.tail _ hy)
    obtain ⟨C,w⟩ := merge Z A B
    refine ⟨C,?_,?_⟩
    · intro j t u
      rcases (w _).mp u with v|v
      · exact ⟨(b _ _ v).1,coveredMono (fun z hz => (w z).mpr (.inl hz)) _ _ (b _ _ v).2⟩
      · exact ⟨(k _ _ v).1,coveredMono (fun z hz => (w z).mpr (.inr hz)) _ _ (k _ _ v).2⟩
    intro y hy
    apply (w y).mpr
    rcases List.mem_cons.mp hy with rfl|q
    · exact .inl a
    · exact .inr (l _ q)

theorem Safe.children {P : M → Prop} {j : M} (h : Safe c E P j) :
    ∃ ps, c.Clause j ps ∧ ∀ y ∈ ps, Safe c E P y := by
  obtain ⟨l,w,B,b,k⟩ := h
  obtain ⟨i,qs,a,e,d⟩ := (TCodes.verifyNode Z c _).mp w
  obtain ⟨rfl,rfl⟩ := ((TCodes.coding E Z).2 c hc).1 _ _ _ _ e
  have bound := (TCodes.verification E Z c hc).1 _ _ a
  simp only [List.length_map] at bound
  refine ⟨_,a,?_⟩
  intro y hy
  obtain ⟨q,u,rfl⟩ := List.mem_map.mp hy
  refine ⟨q.2,d _ u,B,?_,k⟩
  exact coveredMem _ 20 (by simpa using bound) (k _ _ b).2 _
    (List.mem_map.mpr ⟨q,u,rfl⟩)

theorem ruleInduction (d : D E (fun s : Unit → M => P (s ())))
    (step : ∀ j ps, c.Clause j ps → (∀ y ∈ ps, Safe c E P y) → P j) :
    ∀ j, c.Accepted E j → P j := by
  intro j acc
  obtain ⟨l,S,w,hS⟩ := acc
  have g : GoodNode c E P (c.p j l) := by
    obtain ⟨n,p,v,r⟩ := Reflection.one (P := fun x => ¬ GoodNode c E P x)
      (goodNodeD Z hc P d).neg
    obtain ⟨B,hB,_⟩ := exactSubset E Z p v S
    have mark (z) : E z B ↔ E z S ∧ ¬ GoodNode c E P z := by rw [hB,r]
    by_contra h
    obtain ⟨x,_,hx,i,qs,a,rfl,t⟩ := hS B ⟨_,w,(mark _).mpr ⟨w,h⟩⟩
    apply ((mark _).mp hx).2
    let xs := qs.map fun q => c.p q.1 q.2
    have good : ∀ y ∈ xs, GoodNode c E P y := by
      intro y hy
      obtain ⟨q,u,rfl⟩ := List.mem_map.mp hy
      exact Classical.byContradiction fun hn => (t q u).2 ((mark _).mpr ⟨(t q u).1,hn⟩)
    have pi : P i := by
      apply step _ _ a
      intro y hy
      obtain ⟨q,u,rfl⟩ := List.mem_map.mp hy
      exact ⟨q.2,⟨S,(t q u).1,hS⟩,good _ (List.mem_map.mpr ⟨q,u,rfl⟩)⟩
    obtain ⟨A,b,k⟩ := gather Z hc P xs good
    let root := c.p i (c.seq xs)
    obtain ⟨T,vT⟩ := two Z root root
    obtain ⟨C,u⟩ := merge Z A T
    have sub (y) (hy : E y A) := (u y).mpr (.inl hy)
    refine ⟨C,(u root).mpr (.inr ((vT root).mpr (.inl rfl))),?_⟩
    intro j' l' e
    rcases (u _).mp e with q|q
    · exact ⟨(b _ _ q).1,coveredMono sub _ _ (b _ _ q).2⟩
    have eq := ((vT _).mp q).elim id id
    obtain ⟨rfl,rfl⟩ := ((TCodes.coding E Z).2 c hc).1 j' l' i (c.seq xs) eq
    exact ⟨pi,coveredSeq Z hc xs _ fun y hy => sub y (k y hy)⟩
  obtain ⟨_,b,k⟩ := g
  exact (k _ _ b).1
end Descent

section BaseRules
omit Z hc
def Related (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one g t v a : M) :=
  ∃ G, ContextSet c R E one g G ∧ Pointwise c E R G t v a

def Meaning (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one j : M) :=
  (∀ g, j = c.run c.full c.nil (c.valid g) → ∃ G, ContextSet c R E one g G) ∧
  (∀ g t a, j = c.run c.full c.nil (c.has g t a) → Related c E R one g t t a) ∧
  ∀ g t v a, j = c.run c.full c.nil (c.eqJ g t v a) → Related c E R one g t v a

include Z hc
set_option maxHeartbeats 2000000 in
theorem meaningD (U one o : M) [rt : Runtime c E U one o] :
    D E (fun s : Unit → M => Meaning c E (evaluateWith c E U one o) one (s ())) := by
  have r : Readable E (evaluateWith c E U one o) := (rt.laws).2.1
  have cd : Reflection.Def₂ E (ContextSet c (evaluateWith c E U one o) E one) :=
    (contextLaws Z hc U one o).formula
  unfold Meaning Related Pointwise At
  simp only [Alphabet.run,valid,has,eqJ,someC,Alphabet.tag,seq,List.foldr_cons,List.foldr_nil]
  repeat' first
    | apply relD (P := ContextSet _ _ _ _) cd
    | apply evalD r
    | apply D.and
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem validIff (m e g : M) :
    Meaning c E R one (c.run m e (c.valid g)) ↔
      (m = c.full → e = c.nil → ∃ G, ContextSet c R E one g G) := by
  simp [Meaning,Alphabet.run,valid,has,eqJ,tagEq Z hc,seq,pairEq Z hc]

private theorem hasIff (m e g t a : M) :
    Meaning c E R one (c.run m e (c.has g t a)) ↔
      (m = c.full → e = c.nil → Related c E R one g t t a) := by
  simp [Meaning,Alphabet.run,valid,has,eqJ,tagEq Z hc,seq,pairEq Z hc]
  constructor
  · exact fun h hm he => h g t a hm he rfl rfl rfl
  · rintro h _ _ _ hm he rfl rfl rfl
    exact h hm he

private theorem equalIff (m e g t v a : M) :
    Meaning c E R one (c.run m e (c.eqJ g t v a)) ↔
      (m = c.full → e = c.nil → Related c E R one g t v a) := by
  simp [Meaning,Alphabet.run,valid,has,eqJ,tagEq Z hc,seq,pairEq Z hc]
  constructor
  · exact fun h hm he => h g t v a hm he rfl rfl rfl rfl
  · rintro h _ _ _ _ hm he rfl rfl rfl rfl
    exact h hm he

private theorem noAppend (l x r : M) :
    ¬ c.Accepted E (c.append l (c.p x r) c.nil) := by
  intro p
  have h := TCalls.tailAppend Z hc _ _ _ p
  exact ((TCodes.coding E Z).2 c hc).2.1 x r ((TCalls.tailNil Z hc _).mp h)

variable {g w b : M}
theorem Related.trans (h : Related c E (evaluateWith c E U one o) one g t v a)
    (k : Related c E (evaluateWith c E U one o) one g v w a) :
    Related c E (evaluateWith c E U one o) one g t w a := by
  obtain ⟨G,q,l⟩ := h
  obtain ⟨H,p,s⟩ := k
  have e := (contextLaws Z hc U one o).uniq _ _ _ q p
  subst H
  refine ⟨G,q,?_⟩
  intro d hd
  obtain ⟨x,i,j,u⟩ := l d hd
  obtain ⟨y,m,n,_⟩ := s d hd
  exact ⟨x,i,(rt.laws).2.2.1 _ _ _ _ _ _ m j ▸ n,u⟩

theorem Related.convert (h : Related c E (evaluateWith c E U one o) one g t v (c.someC a))
    (k : Related c E (evaluateWith c E U one o) one g a b c.nil) :
    Related c E (evaluateWith c E U one o) one g t v (c.someC b) := by
  obtain ⟨G,q,l⟩ := h
  obtain ⟨H,p,s⟩ := k
  have e := (contextLaws Z hc U one o).uniq _ _ _ q p
  subst H
  refine ⟨G,q,?_⟩
  intro d hd
  obtain ⟨x,i,j,u⟩ := l d hd
  obtain ⟨X,m,n,_⟩ := s d hd
  obtain ⟨Y,y,z⟩ := u a rfl
  refine ⟨x,i,j,?_⟩
  intro B eq
  have bb : b = B := (((TCodes.coding E Z).2 c hc).1 _ _ _ _ eq).1
  subst B
  exact ⟨X,n,(rt.laws).2.2.1 _ _ _ _ _ _ y m ▸ z⟩

omit Z hc in
def Inputs (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one g xs : M) :=
  ∃ e P, Safe c E P (c.checks c.full e g xs) ∧
    ∀ j, P (c.run c.full e j) → Meaning c E R one (c.run c.full c.nil j)

omit Z hc in
def Compared (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one g xs ys : M) :=
  ∃ e P, Safe c E P (c.comparisons c.full e g xs ys) ∧
    ∀ j, P (c.run c.full e j) → Meaning c E R one (c.run c.full c.nil j)

omit Z hc in
def ConstructorRules (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one : M) :=
  (∀ g G h xs t a, ContextSet c R E one g G →
    c.Accepted E (c.form c.full h xs t a) → Inputs c E R one g xs →
    ∀ ys v b, c.Accepted E (c.form c.full h ys v b) →
    (xs = ys ∧ t = v ∨ Compared c E R one g xs ys) →
    Pointwise c E R G t v a) ∧
  ∀ g G h xs t v a, ContextSet c R E one g G →
    c.Accepted E (c.law c.full h xs t v a) → Inputs c E R one g xs →
    Pointwise c E R G t v a

section Extensions
open private bindD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
open TCalls (Tail)
local notation "𝓡" => evaluateWith c E U one o

/-- A defining judgment is interpreted using the same evaluator even when it
was checked before the more recent declarations were introduced. -/
private def Bodies (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one e : M) :=
  ∀ d t a r, Tail c E e (c.p (c.decl d t a) r) → Related c E R one d t t a

/-- Simultaneous invariant for full judgments, declarations and actuals.
Only suffixes of the fixed environment can use its dispatcher. The nil slot
in Meaning indexes the semantic test, without changing the proof code.
Actuals are needed only when the fixed environment contains declarations. -/
private def Verified (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one env j : M) :=
  (∀ e k, j = c.run c.full e k → Tail c E env e →
    Meaning c E R one (c.run c.full c.nil k)) ∧
  (∀ e, j = c.ok e → Tail c E env e → Bodies c E R one e) ∧
  (∀ e g d xs, j = c.typed e g d xs → Tail c E env e → env ≠ c.nil →
    TActuals.Maps c E R one g d xs xs) ∧
  ∀ e g d xs ys, j = c.same e g d xs ys → Tail c E env e → env ≠ c.nil →
    TActuals.Maps c E R one g d xs ys

set_option maxHeartbeats 2500000 in
private theorem verifiedD (env : M) :
    D E (fun s : Unit → M => Verified c E 𝓡 one env (s ())) := by
  obtain ⟨m,r,f,_⟩ := rt.laws
  have cd : Reflection.Def₂ E (ContextSet c 𝓡 E one) := (contextLaws Z hc U one o).formula
  have md {α : Type} (g d xs ys : α) := TActuals.mapsD E Z c hc 𝓡 m r f one g d xs ys
  have rd {α : Type} (k : α) :
      D E (fun s => Meaning c E 𝓡 one (c.run c.full c.nil (s k))) := by
    refine bindD (f := fun s : α → M => c.run c.full c.nil (s k)) ?_ id
      (fun _ v => Meaning c E 𝓡 one v) ((meaningD Z hc U one o).sub (fun _ => .inl none))
    simp only [Alphabet.run,Alphabet.tag,seq,List.foldr_cons,List.foldr_nil]
    repeat' first | apply varD | apply constD | apply pD Z hc
  unfold Verified Bodies Related Pointwise At
  simp only [Alphabet.run,ok,typed,same,decl,someC,Alphabet.tag,seq,List.foldr_cons,List.foldr_nil,Ne]
  repeat' first
    | apply rd
    | apply md
    | apply relD (P := Tail c E) (TCalls.tailD Z hc)
    | apply relD (P := ContextSet _ _ _ _) cd
    | apply evalD r
    | apply D.and
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD Z hc

variable {env e : M}

private theorem runVerified (m e k : M) :
    Verified c E R one env (c.run m e k) ↔
      (m = c.full → Tail c E env e → Meaning c E R one (c.run c.full c.nil k)) := by
  simp [Verified,Alphabet.run,ok,typed,same,tagEq Z hc,seq,pairEq Z hc]

private theorem okVerified (e : M) :
    Verified c E R one env (c.ok e) ↔ (Tail c E env e → Bodies c E R one e) := by
  simp [Verified,Alphabet.run,ok,typed,same,tagEq Z hc,seq,pairEq Z hc]

private theorem typedVerified (e g d xs : M) :
    Verified c E R one env (c.typed e g d xs) ↔
      (Tail c E env e → env ≠ c.nil → TActuals.Maps c E R one g d xs xs) := by
  simp [Verified,Alphabet.run,ok,typed,same,tagEq Z hc,seq,pairEq Z hc]
  constructor
  · exact fun h => h _ _ _ _ rfl rfl rfl rfl
  · rintro h _ _ _ _ rfl rfl rfl rfl
    exact h

private theorem sameVerified (e g d xs ys : M) :
    Verified c E R one env (c.same e g d xs ys) ↔
      (Tail c E env e → env ≠ c.nil → TActuals.Maps c E R one g d xs ys) := by
  simp [Verified,Alphabet.run,ok,typed,same,tagEq Z hc,seq,pairEq Z hc]
  constructor
  · exact fun h => h _ _ _ _ _ rfl rfl rfl rfl rfl
  · rintro h _ _ _ _ _ rfl rfl rfl rfl rfl
    exact h

private theorem otherVerified (n : Nat) (l : List M) (h : n ≠ 0 ∧ n ≠ 9 ∧ n ≠ 10 ∧ n ≠ 11) :
    Verified c E R one env (c.tag n l) := by
  simp [Verified,Alphabet.run,ok,typed,same,tagEq Z hc,h.1,h.2.1,h.2.2.1,h.2.2.2]

private theorem Bodies.cons {d : M} (prev : Bodies c E R one e)
    (body : Related c E R one d t t a) : Bodies c E R one (c.p (c.decl d t a) e) := by
  intro d' t' a' r suffix
  rcases (TCalls.tailCons Z hc _ _ _).mp suffix with eq|tail
  · have same := ((pairEq Z hc _ _ _ _).mp eq).1
    simp only [decl,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact body
  exact prev _ _ _ _ tail

private theorem earlier {x : M} (h : Tail c E env (c.p x e)) : Tail c E env e :=
  TCalls.tailTrans Z hc _ _ _ h
    ((TCalls.tailCons Z hc _ _ _).mpr (.inr (TCalls.tailRefl Z hc _)))

private theorem callRelated {l d r i xs ys u b : M}
    (unit : env ≠ c.nil → ∀ x, E x one ↔ x = c.nil)
    (calls : TCalls.Calls c E env 𝓡) (h : Tail c E env e)
    (bodies : Bodies c E 𝓡 one e)
    (app : c.Accepted E (c.append l (c.p (c.decl d t a) r) e))
    (len : c.Accepted E (c.sizeOfList r i))
    (maps : env ≠ c.nil → TActuals.Maps c E 𝓡 one g d xs ys)
    (left : c.Accepted E (c.call i xs u))
    (spec : c.Accepted E (c.specialize a xs b))
    (right : c.Accepted E (c.call i ys v) ∨ c.Accepted E (c.instanceOf t ys v)) :
    Related c E 𝓡 one g u v b := by
  have ne : env ≠ c.nil := by
    rintro rfl
    obtain rfl := (TCalls.tailNil Z hc e).mp h
    exact noAppend Z hc _ _ _ app
  obtain ⟨m,rd,f,_⟩ := rt.laws
  have body := bodies d t a r (TCalls.tailAppend Z hc _ _ _ app)
  refine TActuals.specialization E Z c hc 𝓡 m rd f one (unit ne) g d xs ys t a b u v
    (maps ne) body spec (fun δ ρ z => calls _ _ _ _ _ _ _ _ _ δ ρ z h app len left) ?_
  rcases right with q|q
  · exact fun δ ρ z => calls _ _ _ _ _ _ _ _ _ δ ρ z h app len q
  exact TActuals.instanceTransport E Z c hc 𝓡 m rd f _ _ _ q

omit Z hc in
private theorem Safe.meaning {k : M}
    (q : Safe c E (Verified c E R one env) (c.run c.full e k)) (h : Tail c E env e) :
    Meaning c E R one (c.run c.full c.nil k) := q.property.1 _ _ rfl h

/- Simultaneous induction on internal proof trees. In the empty environment
the call cases are impossible, even if the supplied runtime only satisfies
the primitive rules. -/
set_option maxHeartbeats 3500000 in
private theorem verified
    (unit : env ≠ c.nil → ∀ x, E x one ↔ x = c.nil)
    (calls : TCalls.Calls c E env 𝓡)
    (rules : ConstructorRules c E 𝓡 one) :
    ∀ j, c.Accepted E j → Verified c E 𝓡 one env j := by
  apply ruleInduction Z hc _ (verifiedD Z hc env)
  intro j ps clause ih
  have child (n : Nat) (hn : n < ps.length) : Safe c E (Verified c E 𝓡 one env) ps[n] :=
    ih _ (List.getElem_mem hn)
  have tel := contextLaws Z hc U one o
  have project {e : M} (s : Tail c E env e) (k : M)
      (p : Verified c E 𝓡 one env (c.run c.full e k)) := p.1 _ _ rfl s
  obtain ⟨mach,rd,fn,_⟩ := rt.laws
  cases clause with
  | empty =>
    exact (runVerified Z hc _ _ _).mpr fun _ _ =>
      (validIff Z hc _ _ _).mpr fun _ _ => ⟨one,(tel.empty _).mpr rfl⟩
  | extend m e g A =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (validIff Z hc _ _ _).mpr
    intro _ _
    obtain ⟨G,k,l⟩ := ((child 1 (by simp)).meaning s).2.1 g A c.nil rfl
    exact tel.extend _ _ _ k fun r hr => (l r hr).imp fun _ p => p.1
  | lookup m e g i A B =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (hasIff Z hc _ _ _ _ _).mpr
    intro _ _
    obtain ⟨G,k⟩ := ((child 0 (by simp)).meaning s).1 g rfl
    exact ⟨G,k,lookup Z hc k (child 1 (by simp)).accepted
      (child 2 (by simp)).accepted⟩
  | formation m e g h xs t a =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (hasIff Z hc _ _ _ _ _).mpr
    intro _ _
    obtain ⟨G,k⟩ := ((child 1 (by simp)).meaning s).1 g rfl
    have p := (child 0 (by simp)).accepted
    exact ⟨G,k,rules.1 _ _ _ _ _ _ k p ⟨_,_,child 2 (by simp),project s⟩ _ _ _ p
      (.inl ⟨rfl,rfl⟩)⟩
  | reflexive =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    exact ((child 0 (by simp)).meaning s).2.1 _ _ _ rfl
  | symmetric =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    obtain ⟨G,k,l⟩ := ((child 0 (by simp)).meaning s).2.2 _ _ _ _ rfl
    exact ⟨G,k,fun r hr => (l r hr).imp fun _ p => ⟨p.2.1,p.1,p.2.2⟩⟩
  | transitive =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    exact Related.trans Z hc (((child 0 (by simp)).meaning s).2.2 _ _ _ _ rfl)
      (((child 1 (by simp)).meaning s).2.2 _ _ _ _ rfl)
  | convert =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (hasIff Z hc _ _ _ _ _).mpr
    intro _ _
    exact Related.convert Z hc (((child 0 (by simp)).meaning s).2.1 _ _ _ rfl)
      (((child 1 (by simp)).meaning s).2.2 _ _ _ _ rfl)
  | convertEq =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    exact Related.convert Z hc (((child 0 (by simp)).meaning s).2.2 _ _ _ _ rfl)
      (((child 1 (by simp)).meaning s).2.2 _ _ _ _ rfl)
  | congr =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    obtain ⟨G,k⟩ := ((child 2 (by simp)).meaning s).1 _ rfl
    exact ⟨G,k,rules.1 _ _ _ _ _ _ k (child 0 (by simp)).accepted
      ⟨_,_,child 3 (by simp),project s⟩ _ _ _
      (child 1 (by simp)).accepted
      (.inr ⟨_,_,child 5 (by simp),project s⟩)⟩
  | compute =>
    apply (runVerified Z hc _ _ _).mpr
    rintro rfl s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    obtain ⟨G,k⟩ := ((child 1 (by simp)).meaning s).1 _ rfl
    exact ⟨G,k,rules.2 _ _ _ _ _ _ _ k (child 0 (by simp)).accepted
      ⟨_,_,child 2 (by simp),project s⟩⟩
  | noDefs =>
    apply (okVerified Z hc _).mpr
    intro _ d t a r h
    exact (((TCodes.coding E Z).2 c hc).2.1 _ _ ((TCalls.tailNil Z hc _).mp h)).elim
  | addDef e d t a =>
    apply (okVerified Z hc _).mpr
    intro suffix
    have s := earlier Z hc suffix
    have prev := (child 0 (by simp)).property.2.1 _ rfl s
    exact prev.cons Z hc (((child 2 (by simp)).meaning s).2.1 _ _ _ rfl)
  | typedNil e g =>
    apply (typedVerified Z hc _ _ _ _).mpr
    intro s ne
    exact TActuals.mapsNil E Z c hc 𝓡 mach rd fn one (unit ne) g
      (((child 0 (by simp)).meaning s).1 _ rfl)
  | sameNil e g =>
    apply (sameVerified Z hc _ _ _ _ _).mpr
    intro s ne
    exact TActuals.mapsNil E Z c hc 𝓡 mach rd fn one (unit ne) g
      (((child 0 (by simp)).meaning s).1 _ rfl)
  | typedCons e g d a xs x b =>
    apply (typedVerified Z hc _ _ _ _).mpr
    intro s ne
    exact TActuals.mapsCons E Z c hc 𝓡 mach rd fn one (unit ne) g d xs xs a b x x
      ((child 0 (by simp)).property.2.2.1 _ _ _ _ rfl s ne)
      (((child 1 (by simp)).meaning s).2.1 _ _ _ rfl)
      (child 2 (by simp)).accepted
      (((child 3 (by simp)).meaning s).2.1 _ _ _ rfl)
  | sameCons e g d a xs ys x y b f =>
    apply (sameVerified Z hc _ _ _ _ _).mpr
    intro s ne
    exact TActuals.mapsCons E Z c hc 𝓡 mach rd fn one (unit ne) g d xs ys a b x y
      ((child 0 (by simp)).property.2.2.2 _ _ _ _ _ rfl s ne)
      (((child 1 (by simp)).meaning s).2.1 _ _ _ rfl)
      (child 2 (by simp)).accepted
      (((child 6 (by simp)).meaning s).2.2 _ _ _ _ rfl)
  | «alias» e g l r d t a i xs u b =>
    apply (runVerified Z hc _ _ _).mpr
    intro _ s
    apply (hasIff Z hc _ _ _ _ _).mpr
    intro _ _
    have left := (child 4 (by simp)).accepted
    exact callRelated Z hc unit calls s
      ((child 0 (by simp)).property.2.1 _ rfl s)
      (child 1 (by simp)).accepted
      (child 2 (by simp)).accepted
      ((child 3 (by simp)).property.2.2.1 _ _ _ _ rfl s)
      left (child 5 (by simp)).accepted
      (.inl left)
  | unfoldAlias e g l r d t a i xs u b v =>
    apply (runVerified Z hc _ _ _).mpr
    intro _ s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    exact callRelated Z hc unit calls s
      ((child 0 (by simp)).property.2.1 _ rfl s)
      (child 1 (by simp)).accepted
      (child 2 (by simp)).accepted
      ((child 3 (by simp)).property.2.2.1 _ _ _ _ rfl s)
      (child 4 (by simp)).accepted
      (child 5 (by simp)).accepted
      (.inr (child 6 (by simp)).accepted)
  | compareAlias e g l r d t a i xs ys u v b =>
    apply (runVerified Z hc _ _ _).mpr
    intro _ s
    apply (equalIff Z hc _ _ _ _ _ _).mpr
    intro _ _
    exact callRelated Z hc unit calls s
      ((child 0 (by simp)).property.2.1 _ rfl s)
      (child 1 (by simp)).accepted
      (child 2 (by simp)).accepted
      ((child 3 (by simp)).property.2.2.2 _ _ _ _ _ rfl s)
      (child 4 (by simp)).accepted
      (child 6 (by simp)).accepted
      (.inl (child 5 (by simp)).accepted)
  | _ => exact otherVerified Z hc _ _ (by decide)

theorem soundInEnvironment
    (unit : env ≠ c.nil → ∀ x, E x one ↔ x = c.nil)
    (calls : TCalls.Calls c E env 𝓡)
    (rules : ConstructorRules c E 𝓡 one) (k : M)
    (h : c.Accepted E (c.run c.full env k)) :
    Meaning c E 𝓡 one (c.run c.full c.nil k) :=
  (verified Z hc unit calls rules _ h).1 _ _ rfl (TCalls.tailRefl Z hc env)

theorem baseSoundness
    (rules : ConstructorRules c E 𝓡 one) :
    Judgments c E 𝓡 one (Pointwise c E 𝓡) := by
  have calls : TCalls.Calls c E c.nil 𝓡 := by
    intro e l d t a r _ _ _ _ _ _ tail app
    obtain rfl := (TCalls.tailNil Z hc e).mp tail
    exact (noAppend Z hc _ _ _ app).elim
  have main := soundInEnvironment Z hc (fun h => (h rfl).elim) calls rules
  exact ⟨fun g p => (main _ p).1 g rfl,fun g t a p => (main _ p).2.1 g t a rfl,
    fun g t v a p => (main _ p).2.2 g t v a rfl⟩

end Extensions

private theorem appendCases {d g b : M} (h : c.Accepted E (c.append d g b)) :
    (d = c.nil ∧ g = b) ∨
    ∃ x ds bs, d = c.p x ds ∧ b = c.p x bs ∧ c.Accepted E (c.append ds g bs) := by
  obtain ⟨ps,k,v⟩ := ((TCodes.verification E Z c hc).2.2.1 _).mp h
  generalize he : c.append d g b = j at k
  have impossible (n : Nat) (xs : List M) (p : n ≠ 4) :
      c.append d g b ≠ c.tag n xs := by
    simp [Alphabet.append,tagEq Z hc,Ne.symm p]
  cases k with
  | nilAppend =>
    simp [Alphabet.append,tagEq Z hc,seq,pairEq Z hc] at he
    exact .inl ⟨he.1,he.2.1.trans he.2.2.symm⟩
  | consAppend x l r t =>
    simp [Alphabet.append,tagEq Z hc,seq,pairEq Z hc] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact .inr ⟨x,l,t,rfl,rfl,v _ (.head _)⟩
  | _ => exact (impossible _ _ (by decide) he).elim

theorem appendLocal (ds : List M) {g b : M} (h : c.Accepted E (c.append (c.seq ds) g b)) :
    b = ds.foldr c.p g := by
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  induction ds generalizing b with
  | nil =>
    rcases appendCases Z hc h with p|⟨x,l,_,e,_⟩
    · exact p.2.symm
    · exact (dis x l e.symm).elim
  | cons y ys ih =>
    rcases appendCases Z hc h with p|⟨x,l,u,e,rfl,k⟩
    · exact (dis y (c.seq ys) p.1).elim
    obtain ⟨rfl,rfl⟩ := ((TCodes.coding E Z).2 c hc).1 y (c.seq ys) x l e
    exact congrArg (c.p y) (ih k)

theorem Inputs.cons {ds : List M} {xs : M}
    (h : Inputs c E R one g (c.p (c.arg (c.seq ds) t a) xs)) :
    Related c E R one (ds.foldr c.p g) t t a ∧ Inputs c E R one g xs := by
  obtain ⟨env,P,h,ok⟩ := h
  obtain ⟨ps,k,v⟩ := Safe.children Z hc h
  generalize he : c.checks c.full env g (c.p (c.arg (c.seq ds) t a) xs) = j at k
  have impossible (n : Nat) (l : List M) (p : n ≠ 7) :
      c.checks c.full env g (c.p (c.arg (c.seq ds) t a) xs) ≠ c.tag n l := by
    simp [checks,tagEq Z hc,Ne.symm p]
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  cases k with
  | nilCheck => simp [checks,tagEq Z hc,seq,pairEq Z hc,dis] at he
  | consCheck m e g' d t' a' xs' b =>
    simp only [checks,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,
      true_and,and_true] at he
    obtain ⟨rfl,rfl,rfl,u,rfl⟩ := he
    change c.p (c.seq ds) (c.p t (c.p a c.nil)) = c.p d (c.p t' (c.p a' c.nil)) at u
    simp only [pairEq Z hc,and_true] at u
    obtain ⟨rfl,rfl,rfl⟩ := u
    have q := appendLocal Z hc ds (v _ (.head _)).accepted
    subst b
    exact ⟨(ok _ (v _ (.tail _ (.head _))).property).2.1 _ _ _ rfl,⟨env,P,v _ (.tail _ (.tail _ (.head _))),ok⟩⟩
  | _ => exact (impossible _ _ (by decide) he).elim

theorem Compared.cons {ds : List M} {xs ys d : M}
    (h : Compared c E R one g (c.p (c.arg (c.seq ds) t a) xs) (c.p (c.arg d v b) ys)) :
    Related c E R one (ds.foldr c.p g) t v a ∧ Compared c E R one g xs ys := by
  obtain ⟨env,P,h,ok⟩ := h
  obtain ⟨ps,k,w⟩ := Safe.children Z hc h
  generalize he : c.comparisons c.full env g (c.p (c.arg (c.seq ds) t a) xs)
    (c.p (c.arg d v b) ys) = j at k
  have impossible (n : Nat) (l : List M) (p : n ≠ 8) :
      c.comparisons c.full env g (c.p (c.arg (c.seq ds) t a) xs)
        (c.p (c.arg d v b) ys) ≠ c.tag n l := by
    simp [comparisons,tagEq Z hc,Ne.symm p]
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  cases k with
  | nilCmp => simp [comparisons,tagEq Z hc,seq,pairEq Z hc,dis] at he
  | consCmp m e g' d' t' a' xs' f u b' ys' r =>
    simp only [comparisons,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,
      true_and,and_true] at he
    obtain ⟨rfl,rfl,rfl,⟨p,rfl⟩,q,rfl⟩ := he
    simp only [Alphabet.arg,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true] at p q
    obtain ⟨rfl,rfl,rfl⟩ := p
    obtain ⟨rfl,rfl,rfl⟩ := q
    have z := appendLocal Z hc ds (w _ (.head _)).accepted
    subst r
    exact ⟨(ok _ (w _ (.tail _ (.head _))).property).2.2 _ _ _ _ rfl,⟨env,P,w _ (.tail _ (.tail _ (.head _))),ok⟩⟩
  | _ => exact (impossible _ _ (by decide) he).elim
end BaseRules

section Families
variable {g r A B A' B' X x : M}

omit Z hc in
def Point (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one g r : M) :=
  ∀ G, ContextSet c R E one g G → E r G

theorem Point.ofMem (k : ContextSet c (evaluateWith c E U one o) E one g G) (h : E r G) :
    Point c E (evaluateWith c E U one o) one g r := by
  intro H q
  exact (contextLaws Z hc U one o).uniq _ _ _ k q ▸ h

theorem Point.cons (p : Point c E (evaluateWith c E U one o) one g r)
    (k : At c (evaluateWith c E U one o) A r X) (h : E x X) :
    Point c E (evaluateWith c E U one o) one (c.p A g) (c.p r x) := by
  intro H q
  obtain ⟨G,b,F,d,u⟩ := ((contextLaws Z hc U one o).cons g A H).mp q
  obtain ⟨Y,w⟩ := (d.1.1.2 r (p G b)).exists
  have e := (rt.laws).2.2.1 _ _ _ _ _ _ (u _ _ w) k
  subst Y
  exact (d.2 _).mpr ⟨r,X,x,p G b,w,h,hc.2 _ _⟩

omit Z hc in
theorem Related.atPoint (q : Related c E R one g t v a) (p : Point c E R one g r) :
    ∃ z, At c R t r z ∧ At c R v r z ∧
      ∀ A, a = c.someC A → ∃ X, At c R A r X ∧ E z X := by
  obtain ⟨G,b,k⟩ := q
  exact k _ (p G b)

theorem commonFamily (p : Point c E (evaluateWith c E U one o) one g r)
    (k : At c (evaluateWith c E U one o) A r X)
    (q : Related c E (evaluateWith c E U one o) one (c.p A g) B B' a) :
    ∃ F, graphOn E F X ∧ ∀ i y, graphValue E F i y →
      At c (evaluateWith c E U one o) B (c.p r i) y ∧ At c (evaluateWith c E U one o) B' (c.p r i) y := by
  let R := evaluateWith c E U one o
  obtain ⟨_,rd,f,_⟩ := rt.laws
  have d : D E (fun s : Bool → M => At c R B (c.p r (s true)) (s false)) := by
    unfold At
    apply evalD rd <;> first | apply varD | apply constD | apply pD Z hc <;> first | apply constD | apply varD
  have total (i) (hi : E i X) : ∃! y, At c R B (c.p r i) y := by
    obtain ⟨y,b,_⟩ := q.atPoint (p.cons Z hc k hi)
    exact ⟨y,b,fun _ v => f _ _ _ _ _ _ v b⟩
  obtain ⟨F,b,w⟩ := SetOperations.build Z X (fun i y => At c R B (c.p r i) y) d total
  refine ⟨F,b,?_⟩
  intro i y u
  obtain ⟨z,v,t,_⟩ := q.atPoint (p.cons Z hc k (SetOperations.dom b u))
  exact ⟨w _ _ u,f _ _ _ _ _ _ v (w _ _ u) ▸ t⟩

omit Z hc in
def binaryBinder (c : Alphabet M) (n : Nat) (A B : M) :=
  c.join (c.join (c.atom (c.n n)) A) (c.scope B)

theorem binderValue (j : Fin 36) (P : M → M → M → Prop)
    (tableEq : table c E U one o j.val = dependent fun X F => .finish (P X F))
    {F z : M} (k : At c (evaluateWith c E U one o) A r X) (b : graphOn E F X)
    (w : ∀ i y, graphValue E F i y → At c (evaluateWith c E U one o) B (c.p r i) y)
    (u : UniqueAt (P X F) z) :
    At c (evaluateWith c E U one o) (binaryBinder c j.val A B) r z := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e j _ _ _).mpr ?_⟩⟩
  rw [tableEq]
  refine ⟨A,r,_,X,rfl,k,c.scope B,r,c.nil,F,rfl,b,?_,rfl,u⟩
  intro i y h
  exact (m.scope _ _ _ _ _).mpr ⟨rfl,i,c.nil,rfl,w _ _ h⟩

theorem binderFormation (j : Fin 36) (P : M → M → M → Prop)
    (tableEq : table c E U one o j.val = dependent fun X F => .finish (P X F))
    (total : ∀ X F, graphOn E F X → ∃! z, P X F z)
    (ctx : ContextSet c (evaluateWith c E U one o) E one g G)
    (d : Related c E (evaluateWith c E U one o) one g A A' c.nil)
    (q : Related c E (evaluateWith c E U one o) one (c.p A g) B B' c.nil) :
    Pointwise c E (evaluateWith c E U one o) G (binaryBinder c j.val A B)
      (binaryBinder c j.val A' B') c.nil := by
  intro r hr
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := d.atPoint p
  obtain ⟨F,b,w⟩ := commonFamily Z hc p k q
  obtain ⟨z,u,v⟩ := total X F b
  refine ⟨z,binderValue Z hc j P tableEq k b (fun i y h => (w i y h).1) ⟨u,v⟩,
    binderValue Z hc j P tableEq k' b (fun i y h => (w i y h).2) ⟨u,v⟩,?_⟩
  exact fun Y h => (((TCodes.coding E Z).2 c hc).2.1 Y c.nil h.symm).elim


omit Z hc in
def el (c : Alphabet M) (A : M) := c.join (c.atom (c.encHead .el)) A

theorem Related.term (q : Related c E (evaluateWith c E U one o) one g t v (c.someC A))
    (p : Point c E (evaluateWith c E U one o) one g r)
    (k : At c (evaluateWith c E U one o) A r X) :
    ∃ z, At c (evaluateWith c E U one o) t r z ∧ At c (evaluateWith c E U one o) v r z ∧ E z X := by
  obtain ⟨z,b,w,u⟩ := q.atPoint p
  obtain ⟨Y,y,h⟩ := u _ rfl
  exact ⟨z,b,w,(rt.laws).2.2.1 _ _ _ _ _ _ y k ▸ h⟩

theorem binderCode (j : Fin 36) (P : M → M → M → Prop)
    (tableEq : table c E U one o j.val = dependent fun X F => .finish (P X F))
    (total : ∀ X F, graphOn E F X → ∃! z, P X F z)
    (small : ∀ X F, E X U → graphOn E F X → (∀ i y, graphValue E F i y → E y U) →
      ∃ z, P X F z ∧ E z U)
    (ctx : ContextSet c (evaluateWith c E U one o) E one g G)
    (d : Related c E (evaluateWith c E U one o) one g A A' (c.someC (c.atom (c.encHead .univ))))
    (q : Related c E (evaluateWith c E U one o) one (c.p (el c A) g) B B'
      (c.someC (c.atom (c.encHead .univ)))) :
    Pointwise c E (evaluateWith c E U one o) G (binaryBinder c j.val A B)
      (binaryBinder c j.val A' B') (c.someC (c.atom (c.encHead .univ))) := by
  intro r hr
  obtain ⟨_,_,f,_,_,un,dec⟩ := rt.laws
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',hX⟩ := d.term Z hc p ((un _ _).mpr rfl)
  have hd := (dec _ _ _).mpr ⟨hX,k⟩
  obtain ⟨F,b,w⟩ := commonFamily Z hc p hd q
  have sm (i y) (h : graphValue E F i y) : E y U := by
    obtain ⟨z,u,_,v⟩ := q.term Z hc (p.cons Z hc hd (SetOperations.dom b h)) ((un _ _).mpr rfl)
    exact f _ _ _ _ _ _ u (w _ _ h).1 ▸ v
  obtain ⟨z,u,hz⟩ := small X F hX b sm
  have unique : UniqueAt (P X F) z := ⟨u,fun _ v => (total X F b).unique v u⟩
  refine ⟨z,binderValue Z hc j P tableEq k b (fun i y h => (w i y h).1) unique,
    binderValue Z hc j P tableEq k' b (fun i y h => (w i y h).2) unique,?_⟩
  intro Y eq
  have e : c.atom (c.encHead .univ) = Y := (((TCodes.coding E Z).2 c hc).1 _ _ _ _ eq).1
  subst Y
  exact ⟨U,(un _ _).mpr rfl,hz⟩

theorem binderDecode (j l : Fin 36) (P : M → M → M → Prop)
    (tj : table c E U one o j.val = dependent fun X F => .finish (P X F))
    (tl : table c E U one o l.val = dependent fun X F => .finish (P X F))
    (total : ∀ X F, graphOn E F X → ∃! z, P X F z)
    (small : ∀ X F, E X U → graphOn E F X → (∀ i y, graphValue E F i y → E y U) →
      ∃ z, P X F z ∧ E z U)
    (ctx : ContextSet c (evaluateWith c E U one o) E one g G)
    (d : Related c E (evaluateWith c E U one o) one g A A (c.someC (c.atom (c.encHead .univ))))
    (q : Related c E (evaluateWith c E U one o) one (c.p (el c A) g) B B
      (c.someC (c.atom (c.encHead .univ)))) :
    Pointwise c E (evaluateWith c E U one o) G (el c (binaryBinder c j.val A B))
      (binaryBinder c l.val (el c A) (el c B)) c.nil := by
  intro r hr
  obtain ⟨_,_,f,_,_,un,dec⟩ := rt.laws
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,hX⟩ := d.term Z hc p ((un _ _).mpr rfl)
  have hd := (dec _ _ _).mpr ⟨hX,k⟩
  obtain ⟨F,b,w⟩ := commonFamily Z hc p hd q
  have sm (i y) (h : graphValue E F i y) : E y U := by
    obtain ⟨z,u,_,v⟩ := q.term Z hc (p.cons Z hc hd (SetOperations.dom b h)) ((un _ _).mpr rfl)
    exact f _ _ _ _ _ _ u (w _ _ h).1 ▸ v
  obtain ⟨z,u,hz⟩ := small X F hX b sm
  have unique : UniqueAt (P X F) z := ⟨u,fun _ v => (total X F b).unique v u⟩
  refine ⟨z,(dec _ _ _).mpr ⟨hz,binderValue Z hc j P tj k b (fun i y h => (w i y h).1) unique⟩,
    binderValue Z hc l P tl hd b (fun i y h => (dec _ _ _).mpr ⟨sm i y h,(w i y h).1⟩) unique,?_⟩
  exact fun Y h => (((TCodes.coding E Z).2 c hc).2.1 Y c.nil h.symm).elim
end Families
end PC2D1.FND04.C04_07.Internal

namespace PC2D1.FND04.C04_07.Internal
open TCodes TCodes.Alphabet TInterpret.Internal SetFamilies JointFoundations.FND02
open JointFoundations.FND02.Core
open private tagEq pairEq shiftBase shiftOne addLink from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {c : Alphabet M}
variable {R : Eval M} {G g t v a U one o : M}
variable (Z : modelsZF E) (hc : Realizes E c)

/-- Both the diagonal and comparison rules use the left telescope. -/
def Aligned (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one g xs ys : M) :=
  (xs = ys ∧ Inputs c E R one g xs) ∨ Compared c E R one g xs ys

include Z hc in
theorem Aligned.cons {ds : List M} {xs ys d b : M}
    (h : Aligned c E R one g (c.p (c.arg (c.seq ds) t a) xs) (c.p (c.arg d v b) ys)) :
    Related c E R one (ds.foldr c.p g) t v a ∧ Aligned c E R one g xs ys := by
  rcases h with ⟨p,q⟩|p
  · obtain ⟨k,rfl⟩ := ((TCodes.coding E Z).2 c hc).1 _ _ _ _ p
    simp only [Alphabet.arg,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true] at k
    obtain ⟨rfl,rfl,rfl⟩ := k
    obtain ⟨u,w⟩ := Inputs.cons Z hc (ds := ds) q
    exact ⟨u,.inl ⟨rfl,w⟩⟩
  obtain ⟨u,w⟩ := Compared.cons Z hc (ds := ds) p
  exact ⟨u,.inr w⟩

/-- The argument annotations of the second formation may differ.
Only the head and its fixed binding pattern are used here. -/
private def Shape (c : Alphabet M) (ys v : M) : Nat → Prop
  | 0 => ∃ d0 A' k0 d1 B' k1, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .pi)) A') (c.scope B'))
  | 1 => ∃ d0 A' k0 d1 B' k1, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .sigma)) A') (c.scope B'))
  | 2 => ∃ d0 A' k0 d1 B' k1, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .tree)) A') (c.scope B'))
  | 3 => ∃ d0 A' k0 d1 B' k1 d2 b' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 b' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .lam)) A') (c.scope B')) (c.scope b'))
  | 4 => ∃ d0 A' k0 d1 B' k1 d2 f' k2 d3 a' k3, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 f' k2,c.arg d3 a' k3] ∧ v = (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A') (c.scope B')) f') a')
  | 5 => ∃ d0 A' k0 d1 B' k1 d2 a' k2 d3 b' k3, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 a' k2,c.arg d3 b' k3] ∧ v = (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A') (c.scope B')) a') b')
  | 6 => ∃ d0 A' k0 d1 B' k1 d2 v' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 v' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .fst)) A') (c.scope B')) v')
  | 7 => ∃ d0 A' k0 d1 B' k1 d2 v' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 v' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .snd)) A') (c.scope B')) v')
  | 8 => ∃ d0 A' k0 d1 a' k1 d2 b' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 a' k1,c.arg d2 b' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .ident)) A') a') b')
  | 9 => ∃ d0 A' k0 d1 a' k1, ys = c.seq [c.arg d0 A' k0,c.arg d1 a' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .refl)) A') a')
  | 10 => ∃ d0 A' k0 d1 a' k1 d2 D' k2 d3 d' k3 d4 b' k4 d5 q' k5, ys = c.seq [c.arg d0 A' k0,c.arg d1 a' k1,c.arg d2 D' k2,c.arg d3 d' k3,c.arg d4 b' k4,c.arg d5 q' k5] ∧ v = (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A') a') (c.scope (c.scope D'))) d') b') q')
  | 11 => ys = c.seq [] ∧ v = (c.atom (c.encHead .void))
  | 12 => ys = c.seq [] ∧ v = (c.atom (c.encHead .unit))
  | 13 => ys = c.seq [] ∧ v = (c.atom (c.encHead .star))
  | 14 => ∃ d0 A' k0 d1 B' k1, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .plus)) A') B')
  | 15 => ∃ d0 A' k0 d1 B' k1 d2 a' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 a' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .left)) A') B') a')
  | 16 => ∃ d0 A' k0 d1 B' k1 d2 b' k2, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 b' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .right)) A') B') b')
  | 17 => ys = c.seq [] ∧ v = (c.atom (c.encHead .nat))
  | 18 => ys = c.seq [] ∧ v = (c.atom (c.encHead .zero))
  | 19 => ∃ d0 n' k0, ys = c.seq [c.arg d0 n' k0] ∧ v = (c.join (c.atom (c.encHead .succ)) n')
  | 20 => ∃ d0 D' k0 d1 t' k1, ys = c.seq [c.arg d0 D' k0,c.arg d1 t' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .abort)) (c.scope D')) t')
  | 21 => ∃ d0 D' k0 d1 d' k1 d2 t' k2, ys = c.seq [c.arg d0 D' k0,c.arg d1 d' k1,c.arg d2 t' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D')) d') t')
  | 22 => ∃ d0 A' k0 d1 B' k1 d2 D' k2 d3 l' k3 d4 r' k4 d5 t' k5, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 D' k2,c.arg d3 l' k3,c.arg d4 r' k4,c.arg d5 t' k5] ∧ v = (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A') B') (c.scope D')) (c.scope l')) (c.scope r')) t')
  | 23 => ∃ d0 D' k0 d1 z' k1 d2 s' k2 d3 t' k3, ys = c.seq [c.arg d0 D' k0,c.arg d1 z' k1,c.arg d2 s' k2,c.arg d3 t' k3] ∧ v = (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D')) z') (c.scope (c.scope s'))) t')
  | 24 => ∃ d0 A' k0 d1 B' k1 d2 a' k2 d3 f' k3, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 a' k2,c.arg d3 f' k3] ∧ v = (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A') (c.scope B')) a') f')
  | 25 => ∃ d0 A' k0 d1 B' k1 d2 D' k2 d3 d' k3 d4 w' k4, ys = c.seq [c.arg d0 A' k0,c.arg d1 B' k1,c.arg d2 D' k2,c.arg d3 d' k3,c.arg d4 w' k4] ∧ v = (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A') (c.scope B')) (c.scope D')) (c.scope (c.scope (c.scope d')))) w')
  | 26 => ys = c.seq [] ∧ v = (c.atom (c.encHead .univ))
  | 27 => ∃ d0 a' k0, ys = c.seq [c.arg d0 a' k0] ∧ v = (c.join (c.atom (c.encHead .el)) a')
  | 28 => ys = c.seq [] ∧ v = (c.atom (c.encHead .cVoid))
  | 29 => ys = c.seq [] ∧ v = (c.atom (c.encHead .cUnit))
  | 30 => ys = c.seq [] ∧ v = (c.atom (c.encHead .cNat))
  | 31 => ∃ d0 a' k0 d1 b' k1, ys = c.seq [c.arg d0 a' k0,c.arg d1 b' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .cPlus)) a') b')
  | 32 => ∃ d0 a' k0 d1 b' k1, ys = c.seq [c.arg d0 a' k0,c.arg d1 b' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .cPi)) a') (c.scope b'))
  | 33 => ∃ d0 a' k0 d1 b' k1, ys = c.seq [c.arg d0 a' k0,c.arg d1 b' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .cSigma)) a') (c.scope b'))
  | 34 => ∃ d0 a' k0 d1 b' k1, ys = c.seq [c.arg d0 a' k0,c.arg d1 b' k1] ∧ v = (c.join (c.join (c.atom (c.encHead .cTree)) a') (c.scope b'))
  | 35 => ∃ d0 a' k0 d1 u' k1 d2 v' k2, ys = c.seq [c.arg d0 a' k0,c.arg d1 u' k1,c.arg d2 v' k2] ∧ v = (c.join (c.join (c.join (c.atom (c.encHead .cId)) a') u') v')
  | _ => False

include Z hc
set_option maxHeartbeats 2000000 in
private theorem rightShape {m ys b : M} {n : Nat}
    (h : c.Accepted E (c.form m (c.n n) ys v b)) : Shape c ys v n := by
  obtain ⟨ps,k,_⟩ := ((TCodes.verification E Z c hc).2.2.1 _).mp h
  generalize he : c.form m (c.n n) ys v b = j at k
  have impossible (i : Nat) (l : List M) (p : i ≠ 5) :
      c.form m (c.n n) ys v b ≠ c.tag i l := by
    simp [form,tagEq Z hc,Ne.symm p]
  have inj {i j : Nat} (p : c.n i = c.n j) : i = j :=
    ((tagEq Z hc i j [] []).mp (congrArg (fun x => c.p x (c.seq [])) p)).1
  cases k with
  | form_pi =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 0 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_sigma =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 1 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_tree =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 2 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_lam =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 3 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_app =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 4 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_pair =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 5 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_fst =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 6 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_snd =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 7 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_ident =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 8 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_refl =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 9 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_based =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 10 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_void =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 11 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_unit =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 12 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_nat =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 17 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_univ =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 26 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_star =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 13 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_plus =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 14 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_left =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 15 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_right =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 16 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_zero =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 18 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_succ =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 19 := inj hh
    subst n
    exact ⟨_, _, _, rfl,rfl⟩
  | form_abort =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 20 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_unitRec =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 21 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_cases =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 22 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_natRec =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 23 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_el =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 27 := inj hh
    subst n
    exact ⟨_, _, _, rfl,rfl⟩
  | form_cVoid =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 28 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_cUnit =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 29 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_cNat =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 30 := inj hh
    subst n
    exact ⟨rfl,rfl⟩
  | form_cPlus =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 31 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_cPi =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 32 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_cSigma =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 33 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_cTree =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 34 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, rfl,rfl⟩
  | form_cId =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 35 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_sup =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 24 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | form_treeRec =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,hh,rfl,rfl,_⟩ := he
    have hn : n = 25 := inj hh
    subst n
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,rfl⟩
  | _ => exact (impossible _ _ (by decide) he).elim

omit Z hc
namespace Cases
variable (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (one : M)

def form_pi := ∀ (g G A B A' B' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B)) (c.join (c.join (c.atom (c.encHead .pi)) A') (c.scope B')) c.nil

def form_sigma := ∀ (g G A B A' B' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B)) (c.join (c.join (c.atom (c.encHead .sigma)) A') (c.scope B')) c.nil

def form_tree := ∀ (g G A B A' B' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) (c.join (c.join (c.atom (c.encHead .tree)) A') (c.scope B')) c.nil

def form_lam := ∀ (g G A B b A' B' b' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one (c.p A g) b b' (c.someC B) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope b)) (c.join (c.join (c.join (c.atom (c.encHead .lam)) A') (c.scope B')) (c.scope b')) (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B)))

def form_app := ∀ (g G A B f a out0 A' B' f' a' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out0) →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one g f f' (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B))) →
  Related c E R one g a a' (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A) (c.scope B)) f) a) (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A') (c.scope B')) f') a') (c.someC out0)

def form_pair := ∀ (g G A B a b out0 A' B' a' b' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out0) →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one g a a' (c.someC A) →
  Related c E R one g b b' (c.someC out0) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A') (c.scope B')) a') b') (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B)))

def form_fst := ∀ (g G A B v A' B' v' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one g v v' (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v) (c.join (c.join (c.join (c.atom (c.encHead .fst)) A') (c.scope B')) v') (c.someC A)

def form_snd := ∀ (g G A B v out0 A' B' v' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v)])) B out0) →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one g v v' (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) v) (c.join (c.join (c.join (c.atom (c.encHead .snd)) A') (c.scope B')) v') (c.someC out0)

def form_ident := ∀ (g G A a b A' a' b' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one g a a' (c.someC A) →
  Related c E R one g b b' (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) b) (c.join (c.join (c.join (c.atom (c.encHead .ident)) A') a') b') c.nil

def form_refl := ∀ (g G A a A' a' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one g a a' (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .refl)) A) a) (c.join (c.join (c.atom (c.encHead .refl)) A') a') (c.someC (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) a))

def form_based := ∀ (g G A a D d b q out0 out1 out2 out3 A' a' D' d' b' q' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) a out1) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.atom (c.encHead .refl)) A) a),a])) D out2) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [q,b])) D out3) →
  Related c E R one g A A' c.nil →
  Related c E R one g a a' (c.someC A) →
  Related c E R one (c.p (c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))) (c.p A g)) D D' c.nil →
  Related c E R one g d d' (c.someC out2) →
  Related c E R one g b b' (c.someC A) →
  Related c E R one g q q' (c.someC (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) b)) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A) a) (c.scope (c.scope D))) d) b) q) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A') a') (c.scope (c.scope D'))) d') b') q') (c.someC out3)

def form_void := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .void)) (c.atom (c.encHead .void)) c.nil

def form_unit := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .unit)) (c.atom (c.encHead .unit)) c.nil

def form_nat := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .nat)) (c.atom (c.encHead .nat)) c.nil

def form_univ := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .univ)) (c.atom (c.encHead .univ)) c.nil

def form_star := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .star)) (c.atom (c.encHead .star)) (c.someC (c.atom (c.encHead .unit)))

def form_plus := ∀ (g G A B A' B' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one g B B' c.nil →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .plus)) A) B) (c.join (c.join (c.atom (c.encHead .plus)) A') B') c.nil

def form_left := ∀ (g G A B a A' B' a' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one g B B' c.nil →
  Related c E R one g a a' (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a) (c.join (c.join (c.join (c.atom (c.encHead .left)) A') B') a') (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B))

def form_right := ∀ (g G A B b A' B' b' : M),
  ContextSet c R E one g G →
  Related c E R one g A A' c.nil →
  Related c E R one g B B' c.nil →
  Related c E R one g b b' (c.someC B) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b) (c.join (c.join (c.join (c.atom (c.encHead .right)) A') B') b') (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B))

def form_zero := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .zero)) (c.atom (c.encHead .zero)) (c.someC (c.atom (c.encHead .nat)))

def form_succ := ∀ (g G n n' : M),
  ContextSet c R E one g G →
  Related c E R one g n n' (c.someC (c.atom (c.encHead .nat))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .succ)) n) (c.join (c.atom (c.encHead .succ)) n') (c.someC (c.atom (c.encHead .nat)))

def form_abort := ∀ (g G D t out0 D' t' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [t])) D out0) →
  Related c E R one (c.p (c.atom (c.encHead .void)) g) D D' c.nil →
  Related c E R one g t t' (c.someC (c.atom (c.encHead .void))) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .abort)) (c.scope D)) t) (c.join (c.join (c.atom (c.encHead .abort)) (c.scope D')) t') (c.someC out0)

def form_unitRec := ∀ (g G D d t out0 out1 D' d' t' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .star))])) D out0) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [t])) D out1) →
  Related c E R one (c.p (c.atom (c.encHead .unit)) g) D D' c.nil →
  Related c E R one g d d' (c.someC out0) →
  Related c E R one g t t' (c.someC (c.atom (c.encHead .unit))) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D)) d) t) (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D')) d') t') (c.someC out1)

def form_cases := ∀ (g G A B D l r t out0 out1 out2 out3 out4 A' B' D' l' r' t' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) B out1) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [t])) D out4) →
  Related c E R one g A A' c.nil →
  Related c E R one g B B' c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .plus)) A) B) g) D D' c.nil →
  Related c E R one (c.p A g) l l' (c.someC out2) →
  Related c E R one (c.p B g) r r' (c.someC out3) →
  Related c E R one g t t' (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B)) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) t) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A') B') (c.scope D')) (c.scope l')) (c.scope r')) t') (c.someC out4)

def form_natRec := ∀ (g G D z s t out0 out1 out2 D' z' s' t' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0) →
  c.Accepted E (c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [t])) D out2) →
  Related c E R one (c.p (c.atom (c.encHead .nat)) g) D D' c.nil →
  Related c E R one g z z' (c.someC out0) →
  Related c E R one (c.p D (c.p (c.atom (c.encHead .nat)) g)) s s' (c.someC out1) →
  Related c E R one g t t' (c.someC (c.atom (c.encHead .nat))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) t) (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D')) z') (c.scope (c.scope s'))) t') (c.someC out2)

def form_el := ∀ (g G a a' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) a) (c.join (c.atom (c.encHead .el)) a') c.nil

def form_cVoid := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .cVoid)) (c.atom (c.encHead .cVoid)) (c.someC (c.atom (c.encHead .univ)))

def form_cUnit := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .cUnit)) (c.atom (c.encHead .cUnit)) (c.someC (c.atom (c.encHead .univ)))

def form_cNat := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.atom (c.encHead .cNat)) (c.atom (c.encHead .cNat)) (c.someC (c.atom (c.encHead .univ)))

def form_cPlus := ∀ (g G a b a' b' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one g b b' (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .cPlus)) a) b) (c.join (c.join (c.atom (c.encHead .cPlus)) a') b') (c.someC (c.atom (c.encHead .univ)))

def form_cPi := ∀ (g G a b a' b' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b' (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .cPi)) a) (c.scope b)) (c.join (c.join (c.atom (c.encHead .cPi)) a') (c.scope b')) (c.someC (c.atom (c.encHead .univ)))

def form_cSigma := ∀ (g G a b a' b' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b' (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .cSigma)) a) (c.scope b)) (c.join (c.join (c.atom (c.encHead .cSigma)) a') (c.scope b')) (c.someC (c.atom (c.encHead .univ)))

def form_cTree := ∀ (g G a b a' b' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b' (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.join (c.atom (c.encHead .cTree)) a) (c.scope b)) (c.join (c.join (c.atom (c.encHead .cTree)) a') (c.scope b')) (c.someC (c.atom (c.encHead .univ)))

def form_cId := ∀ (g G a u v a' u' v' : M),
  ContextSet c R E one g G →
  Related c E R one g a a' (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one g u u' (c.someC (c.join (c.atom (c.encHead .el)) a)) →
  Related c E R one g v v' (c.someC (c.join (c.atom (c.encHead .el)) a)) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .cId)) a) u) v) (c.join (c.join (c.join (c.atom (c.encHead .cId)) a') u') v') (c.someC (c.atom (c.encHead .univ)))

def form_sup := ∀ (g G A B a f out0 out1 A' B' a' f' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out1) →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one g a a' (c.someC A) →
  Related c E R one g f f' (c.someC (c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out1))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f) (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A') (c.scope B')) a') f') (c.someC (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)))

def form_treeRec := ∀ (g G A B D d w out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 A' B' D' d' w' : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) B out0) →
  c.Accepted E (c.sub (c.shift (c.n 2)) B out1) →
  c.Accepted E (c.sub (c.shift (c.n 4)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out2) →
  c.Accepted E (c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out1) (c.scope out2)) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D out3) →
  c.Accepted E (c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out4) →
  c.Accepted E (c.sub (c.shift (c.n 1)) out4 out5) →
  c.Accepted E (c.sub (c.shift (c.n 3)) A out6) →
  c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 3))) B out7) →
  c.Accepted E (c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) out6) (c.scope out7)) (c.v (c.n 2))) (c.v (c.n 1))) c.nil)) D out8) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [w])) D out9) →
  Related c E R one g A A' c.nil →
  Related c E R one (c.p A g) B B' c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) g) D D' c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)) (c.p (c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)) (c.p A g))) d d' (c.someC out8) →
  Related c E R one g w w' (c.someC (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A) (c.scope B)) (c.scope D)) (c.scope (c.scope (c.scope d)))) w) (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A') (c.scope B')) (c.scope D')) (c.scope (c.scope (c.scope d')))) w') (c.someC out9)

def law_beta := ∀ (g G A B b a out0 out1 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) b out0) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out1) →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one (c.p A g) b b (c.someC B) →
  Related c E R one g a a (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A) (c.scope B)) (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope b))) a) out0 (c.someC out1)

def law_eta := ∀ (g G A B f out0 out1 out2 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 1))) B out1) →
  c.Accepted E (c.sub (c.shift (c.n 1)) f out2) →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one g f f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B))) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out0) (c.scope out1)) out2) (c.v (c.n 0))))) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B)))

def law_first := ∀ (g G A B a b out0 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out0) →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one g a a (c.someC A) →
  Related c E R one g b b (c.someC out0) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b)) a (c.someC A)

def law_second := ∀ (g G A B a b out0 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out0) →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one g a a (c.someC A) →
  Related c E R one g b b (c.someC out0) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b)) b (c.someC out0)

def law_pairEta := ∀ (g G A B v : M),
  ContextSet c R E one g G →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one g v v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v)) (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) v)) v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B)))

def law_basedRefl := ∀ (g G A a D d out0 out1 out2 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) a out1) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.atom (c.encHead .refl)) A) a),a])) D out2) →
  Related c E R one g A A c.nil →
  Related c E R one g a a (c.someC A) →
  Related c E R one (c.p (c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))) (c.p A g)) D D c.nil →
  Related c E R one g d d (c.someC out2) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A) a) (c.scope (c.scope D))) d) a) (c.join (c.join (c.atom (c.encHead .refl)) A) a)) d (c.someC out2)

def law_atStar := ∀ (g G D d out0 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .star))])) D out0) →
  Related c E R one (c.p (c.atom (c.encHead .unit)) g) D D c.nil →
  Related c E R one g d d (c.someC out0) →
  Pointwise c E R G (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D)) d) (c.atom (c.encHead .star))) d (c.someC out0)

def law_left := ∀ (g G A B D l r a out0 out1 out2 out3 out4 out5 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) B out1) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) l out4) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a)])) D out5) →
  Related c E R one g A A c.nil →
  Related c E R one g B B c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .plus)) A) B) g) D D c.nil →
  Related c E R one (c.p A g) l l (c.someC out2) →
  Related c E R one (c.p B g) r r (c.someC out3) →
  Related c E R one g a a (c.someC A) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) (c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a)) out4 (c.someC out5)

def law_right := ∀ (g G A B D l r b out0 out1 out2 out3 out4 out5 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out0) →
  c.Accepted E (c.sub (c.shift (c.n 1)) B out1) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [b])) r out4) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b)])) D out5) →
  Related c E R one g A A c.nil →
  Related c E R one g B B c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .plus)) A) B) g) D D c.nil →
  Related c E R one (c.p A g) l l (c.someC out2) →
  Related c E R one (c.p B g) r r (c.someC out3) →
  Related c E R one g b b (c.someC B) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) (c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b)) out4 (c.someC out5)

def law_atZero := ∀ (g G D z s out0 out1 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0) →
  c.Accepted E (c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1) →
  Related c E R one (c.p (c.atom (c.encHead .nat)) g) D D c.nil →
  Related c E R one g z z (c.someC out0) →
  Related c E R one (c.p D (c.p (c.atom (c.encHead .nat)) g)) s s (c.someC out1) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) (c.atom (c.encHead .zero))) z (c.someC out0)

def law_atSucc := ∀ (g G D z s n out0 out1 out2 out3 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0) →
  c.Accepted E (c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) n),n])) s out2) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.atom (c.encHead .succ)) n)])) D out3) →
  Related c E R one (c.p (c.atom (c.encHead .nat)) g) D D c.nil →
  Related c E R one g z z (c.someC out0) →
  Related c E R one (c.p D (c.p (c.atom (c.encHead .nat)) g)) s s (c.someC out1) →
  Related c E R one g n n (c.someC (c.atom (c.encHead .nat))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) (c.join (c.atom (c.encHead .succ)) n)) out2 (c.someC out3)

def law_atSup := ∀ (g G A B D d a f out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 out10 out11 out12 out13 out14 out15 out16 out17 out18 out19 : M),
  ContextSet c R E one g G →
  c.Accepted E (c.sub (c.shift (c.n 1)) B out0) →
  c.Accepted E (c.sub (c.shift (c.n 2)) B out1) →
  c.Accepted E (c.sub (c.shift (c.n 4)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out2) →
  c.Accepted E (c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out1) (c.scope out2)) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D out3) →
  c.Accepted E (c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out4) →
  c.Accepted E (c.sub (c.shift (c.n 1)) out4 out5) →
  c.Accepted E (c.sub (c.shift (c.n 3)) A out6) →
  c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 3))) B out7) →
  c.Accepted E (c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) out6) (c.scope out7)) (c.v (c.n 2))) (c.v (c.n 1))) c.nil)) D out8) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B out9) →
  c.Accepted E (c.sub (c.shift (c.n 1)) out9 out10) →
  c.Accepted E (c.sub (c.shift (c.n 2)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out11) →
  c.Accepted E (c.sub (c.shift (c.n 1)) f out12) →
  c.Accepted E (c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out10) (c.scope out11)) out12) (c.v (c.n 0))) c.nil)) D out13) →
  c.Accepted E (c.sub (c.shift (c.n 1)) A out14) →
  c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 1))) B out15) →
  c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 1))) D out16) →
  c.Accepted E (c.sub (c.lifts 3 (c.shift (c.n 1))) d out17) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .lam)) out9) (c.scope out13)) (c.scope (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) out14) (c.scope out15)) (c.scope out16)) (c.scope (c.scope (c.scope out17)))) (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out10) (c.scope out11)) out12) (c.v (c.n 0)))))),f,a])) d out18) →
  c.Accepted E (c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f)])) D out19) →
  Related c E R one g A A c.nil →
  Related c E R one (c.p A g) B B c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) g) D D c.nil →
  Related c E R one (c.p (c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)) (c.p (c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)) (c.p A g))) d d (c.someC out8) →
  Related c E R one g a a (c.someC A) →
  Related c E R one g f f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) out9) (c.scope out4))) →
  Pointwise c E R G (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A) (c.scope B)) (c.scope D)) (c.scope (c.scope (c.scope d)))) (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f)) out18 (c.someC out19)

def law_cVoid := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cVoid))) (c.atom (c.encHead .void)) c.nil

def law_cUnit := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cUnit))) (c.atom (c.encHead .unit)) c.nil

def law_cNat := ∀ (g G : M),
  ContextSet c R E one g G →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cNat))) (c.atom (c.encHead .nat)) c.nil

def law_cPlus := ∀ (g G a b : M),
  ContextSet c R E one g G →
  Related c E R one g a a (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one g b b (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cPlus)) a) b)) (c.join (c.join (c.atom (c.encHead .plus)) (c.join (c.atom (c.encHead .el)) a)) (c.join (c.atom (c.encHead .el)) b)) c.nil

def law_cPi := ∀ (g G a b : M),
  ContextSet c R E one g G →
  Related c E R one g a a (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cPi)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .pi)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil

def law_cSigma := ∀ (g G a b : M),
  ContextSet c R E one g G →
  Related c E R one g a a (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cSigma)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .sigma)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil

def law_cTree := ∀ (g G a b : M),
  ContextSet c R E one g G →
  Related c E R one g a a (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one (c.p (c.join (c.atom (c.encHead .el)) a) g) b b (c.someC (c.atom (c.encHead .univ))) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cTree)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .tree)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil

def law_cId := ∀ (g G a u v : M),
  ContextSet c R E one g G →
  Related c E R one g a a (c.someC (c.atom (c.encHead .univ))) →
  Related c E R one g u u (c.someC (c.join (c.atom (c.encHead .el)) a)) →
  Related c E R one g v v (c.someC (c.join (c.atom (c.encHead .el)) a)) →
  Pointwise c E R G (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.join (c.atom (c.encHead .cId)) a) u) v)) (c.join (c.join (c.join (c.atom (c.encHead .ident)) (c.join (c.atom (c.encHead .el)) a)) u) v) c.nil

end Cases
include Z hc

set_option maxHeartbeats 8000000 in
theorem formationCases
    (h_pi : Cases.form_pi c E R one)
    (h_sigma : Cases.form_sigma c E R one)
    (h_tree : Cases.form_tree c E R one)
    (h_lam : Cases.form_lam c E R one)
    (h_app : Cases.form_app c E R one)
    (h_pair : Cases.form_pair c E R one)
    (h_fst : Cases.form_fst c E R one)
    (h_snd : Cases.form_snd c E R one)
    (h_ident : Cases.form_ident c E R one)
    (h_refl : Cases.form_refl c E R one)
    (h_based : Cases.form_based c E R one)
    (h_void : Cases.form_void c E R one)
    (h_unit : Cases.form_unit c E R one)
    (h_nat : Cases.form_nat c E R one)
    (h_univ : Cases.form_univ c E R one)
    (h_star : Cases.form_star c E R one)
    (h_plus : Cases.form_plus c E R one)
    (h_left : Cases.form_left c E R one)
    (h_right : Cases.form_right c E R one)
    (h_zero : Cases.form_zero c E R one)
    (h_succ : Cases.form_succ c E R one)
    (h_abort : Cases.form_abort c E R one)
    (h_unitRec : Cases.form_unitRec c E R one)
    (h_cases : Cases.form_cases c E R one)
    (h_natRec : Cases.form_natRec c E R one)
    (h_el : Cases.form_el c E R one)
    (h_cVoid : Cases.form_cVoid c E R one)
    (h_cUnit : Cases.form_cUnit c E R one)
    (h_cNat : Cases.form_cNat c E R one)
    (h_cPlus : Cases.form_cPlus c E R one)
    (h_cPi : Cases.form_cPi c E R one)
    (h_cSigma : Cases.form_cSigma c E R one)
    (h_cTree : Cases.form_cTree c E R one)
    (h_cId : Cases.form_cId c E R one)
    (h_sup : Cases.form_sup c E R one)
    (h_treeRec : Cases.form_treeRec c E R one)
    : (∀ g G h xs t a, ContextSet c R E one g G →
    c.Accepted E (c.form c.full h xs t a) → Inputs c E R one g xs →
    ∀ ys v b, c.Accepted E (c.form c.full h ys v b) →
    (xs = ys ∧ t = v ∨ Compared c E R one g xs ys) →
    Pointwise c E R G t v a) := by
  intro g G head xs lhs cls ctx ha inp
  intro ys rhs cls' hb cmp
  have aln : Aligned c E R one g xs ys :=
    cmp.elim (fun e => .inl ⟨e.1,inp⟩) Or.inr
  obtain ⟨ps,k,hp⟩ := ((TCodes.verification E Z c hc).2.2.1 _).mp ha
  generalize he : c.form c.full head xs lhs cls = j at k
  have impossible (i : Nat) (l : List M) (p : i ≠ 5) :
      c.form c.full head xs lhs cls ≠ c.tag i l := by
    simp [form,tagEq Z hc,Ne.symm p]
  cases k with
  | form_pi _ A B =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,rfl,rfl⟩ := rightShape Z hc (n := 0) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    exact h_pi g G A B A' B' ctx arg0 arg1
  | form_sigma _ A B =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,rfl,rfl⟩ := rightShape Z hc (n := 1) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    exact h_sigma g G A B A' B' ctx arg0 arg1
  | form_tree A B =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,rfl,rfl⟩ := rightShape Z hc (n := 2) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    exact h_tree g G A B A' B' ctx arg0 arg1
  | form_lam _ A B b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,b',k2,rfl,rfl⟩ := rightShape Z hc (n := 3) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    exact h_lam g G A B b A' B' b' ctx arg0 arg1 arg2
  | form_app _ A B f a out0 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,f',k2,d3,a',k3,rfl,rfl⟩ := rightShape Z hc (n := 4) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_app g G A B f a out0 A' B' f' a' ctx (hp _ (.head _)) arg0 arg1 arg2 arg3
  | form_pair _ A B a b out0 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,a',k2,d3,b',k3,rfl,rfl⟩ := rightShape Z hc (n := 5) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_pair g G A B a b out0 A' B' a' b' ctx (hp _ (.head _)) arg0 arg1 arg2 arg3
  | form_fst _ A B v =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,v',k2,rfl,rfl⟩ := rightShape Z hc (n := 6) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_fst g G A B v A' B' v' ctx arg0 arg1 arg2
  | form_snd _ A B v out0 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,v',k2,rfl,rfl⟩ := rightShape Z hc (n := 7) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_snd g G A B v out0 A' B' v' ctx (hp _ (.head _)) arg0 arg1 arg2
  | form_ident _ A a b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,a',k1,d2,b',k2,rfl,rfl⟩ := rightShape Z hc (n := 8) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_ident g G A a b A' a' b' ctx arg0 arg1 arg2
  | form_refl _ A a =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,a',k1,rfl,rfl⟩ := rightShape Z hc (n := 9) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_refl g G A a A' a' ctx arg0 arg1
  | form_based _ A a D d b q out0 out1 out2 out3 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,a',k1,d2,D',k2,d3,d',k3,d4,b',k4,d5,q',k5,rfl,rfl⟩ := rightShape Z hc (n := 10) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))),A]) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg4,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg5,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_based g G A a D d b q out0 out1 out2 out3 A' a' D' d' b' q' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) arg0 arg1 arg2 arg3 arg4 arg5
  | form_void =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 11) hb
    exact h_void g G ctx
  | form_unit =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 12) hb
    exact h_unit g G ctx
  | form_nat =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 17) hb
    exact h_nat g G ctx
  | form_univ _ =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 26) hb
    exact h_univ g G ctx
  | form_star =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 13) hb
    exact h_star g G ctx
  | form_plus A B =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,rfl,rfl⟩ := rightShape Z hc (n := 14) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_plus g G A B A' B' ctx arg0 arg1
  | form_left A B a =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,a',k2,rfl,rfl⟩ := rightShape Z hc (n := 15) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_left g G A B a A' B' a' ctx arg0 arg1 arg2
  | form_right A B b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,b',k2,rfl,rfl⟩ := rightShape Z hc (n := 16) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_right g G A B b A' B' b' ctx arg0 arg1 arg2
  | form_zero =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 18) hb
    exact h_zero g G ctx
  | form_succ n =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,n',k0,rfl,rfl⟩ := rightShape Z hc (n := 19) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_succ g G n n' ctx arg0
  | form_abort D t out0 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,D',k0,d1,t',k1,rfl,rfl⟩ := rightShape Z hc (n := 20) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := [(c.atom (c.encHead .void))]) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_abort g G D t out0 D' t' ctx (hp _ (.head _)) arg0 arg1
  | form_unitRec D d t out0 out1 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,D',k0,d1,d',k1,d2,t',k2,rfl,rfl⟩ := rightShape Z hc (n := 21) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := [(c.atom (c.encHead .unit))]) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_unitRec g G D d t out0 out1 D' d' t' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) arg0 arg1 arg2
  | form_cases A B D l r t out0 out1 out2 out3 out4 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,D',k2,d3,l',k3,d4,r',k4,d5,t',k5,rfl,rfl⟩ := rightShape Z hc (n := 22) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg4,aln⟩ := Aligned.cons Z hc (ds := [B]) aln
    obtain ⟨arg5,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_cases g G A B D l r t out0 out1 out2 out3 out4 A' B' D' l' r' t' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) arg0 arg1 arg2 arg3 arg4 arg5
  | form_natRec D z s t out0 out1 out2 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,D',k0,d1,z',k1,d2,s',k2,d3,t',k3,rfl,rfl⟩ := rightShape Z hc (n := 23) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := [(c.atom (c.encHead .nat))]) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := [D,(c.atom (c.encHead .nat))]) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_natRec g G D z s t out0 out1 out2 D' z' s' t' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) arg0 arg1 arg2 arg3
  | form_el _ a =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,rfl,rfl⟩ := rightShape Z hc (n := 27) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_el g G a a' ctx arg0
  | form_cVoid =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 28) hb
    exact h_cVoid g G ctx
  | form_cUnit =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 29) hb
    exact h_cUnit g G ctx
  | form_cNat =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := rightShape Z hc (n := 30) hb
    exact h_cNat g G ctx
  | form_cPlus a b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,d1,b',k1,rfl,rfl⟩ := rightShape Z hc (n := 31) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_cPlus g G a b a' b' ctx arg0 arg1
  | form_cPi _ a b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,d1,b',k1,rfl,rfl⟩ := rightShape Z hc (n := 32) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) aln
    exact h_cPi g G a b a' b' ctx arg0 arg1
  | form_cSigma _ a b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,d1,b',k1,rfl,rfl⟩ := rightShape Z hc (n := 33) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) aln
    exact h_cSigma g G a b a' b' ctx arg0 arg1
  | form_cTree a b =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,d1,b',k1,rfl,rfl⟩ := rightShape Z hc (n := 34) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) aln
    exact h_cTree g G a b a' b' ctx arg0 arg1
  | form_cId _ a u v =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,a',k0,d1,u',k1,d2,v',k2,rfl,rfl⟩ := rightShape Z hc (n := 35) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_cId g G a u v a' u' v' ctx arg0 arg1 arg2
  | form_sup A B a f out0 out1 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,a',k2,d3,f',k3,rfl,rfl⟩ := rightShape Z hc (n := 24) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_sup g G A B a f out0 out1 A' B' a' f' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) arg0 arg1 arg2 arg3
  | form_treeRec A B D d w out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 =>
    simp only [form,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨d0,A',k0,d1,B',k1,d2,D',k2,d3,d',k3,d4,w',k4,rfl,rfl⟩ := rightShape Z hc (n := 25) hb
    obtain ⟨arg0,aln⟩ := Aligned.cons Z hc (ds := []) aln
    obtain ⟨arg1,aln⟩ := Aligned.cons Z hc (ds := [A]) aln
    obtain ⟨arg2,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))]) aln
    obtain ⟨arg3,aln⟩ := Aligned.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)),(c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)),A]) aln
    obtain ⟨arg4,aln⟩ := Aligned.cons Z hc (ds := []) aln
    exact h_treeRec g G A B D d w out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 A' B' D' d' w' ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) arg0 arg1 arg2 arg3 arg4
  | _ => exact (impossible _ _ (by decide) he).elim

set_option maxHeartbeats 8000000 in
theorem computationCases
    (h_beta : Cases.law_beta c E R one)
    (h_eta : Cases.law_eta c E R one)
    (h_first : Cases.law_first c E R one)
    (h_second : Cases.law_second c E R one)
    (h_pairEta : Cases.law_pairEta c E R one)
    (h_basedRefl : Cases.law_basedRefl c E R one)
    (h_atStar : Cases.law_atStar c E R one)
    (h_left : Cases.law_left c E R one)
    (h_right : Cases.law_right c E R one)
    (h_atZero : Cases.law_atZero c E R one)
    (h_atSucc : Cases.law_atSucc c E R one)
    (h_atSup : Cases.law_atSup c E R one)
    (h_cVoid : Cases.law_cVoid c E R one)
    (h_cUnit : Cases.law_cUnit c E R one)
    (h_cNat : Cases.law_cNat c E R one)
    (h_cPlus : Cases.law_cPlus c E R one)
    (h_cPi : Cases.law_cPi c E R one)
    (h_cSigma : Cases.law_cSigma c E R one)
    (h_cTree : Cases.law_cTree c E R one)
    (h_cId : Cases.law_cId c E R one)
    : ∀ g G h xs t v a, ContextSet c R E one g G →
    c.Accepted E (c.law c.full h xs t v a) → Inputs c E R one g xs →
    Pointwise c E R G t v a := by
  intro g G head xs lhs rhs cls ctx ha inp
  obtain ⟨ps,k,hp⟩ := ((TCodes.verification E Z c hc).2.2.1 _).mp ha
  generalize he : c.law c.full head xs lhs rhs cls = j at k
  have impossible (i : Nat) (l : List M) (p : i ≠ 6) :
      c.law c.full head xs lhs rhs cls ≠ c.tag i l := by
    simp [law,tagEq Z hc,Ne.symm p]
  cases k with
  | law_beta _ A B b a out0 out1 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_beta g G A B b a rhs out1 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) arg0 arg1 arg2 arg3
  | law_eta _ A B f out0 out1 out2 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_eta g G A B rhs out0 out1 out2 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) arg0 arg1 arg2
  | law_first _ A B a b out0 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_first g G A B rhs b out0 ctx (hp _ (.head _)) arg0 arg1 arg2 arg3
  | law_second _ A B a b out0 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_second g G A B a rhs out0 ctx (hp _ (.head _)) arg0 arg1 arg2 arg3
  | law_pairEta _ A B v =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_pairEta g G A B rhs ctx arg0 arg1 arg2
  | law_basedRefl _ A a D d out0 out1 out2 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))),A]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_basedRefl g G A a D rhs out0 out1 out2 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) arg0 arg1 arg2 arg3
  | law_atStar D d out0 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := [(c.atom (c.encHead .unit))]) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_atStar g G D rhs out0 ctx (hp _ (.head _)) arg0 arg1
  | law_left A B D l r a out0 out1 out2 out3 out4 out5 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg4,inp⟩ := Inputs.cons Z hc (ds := [B]) inp
    obtain ⟨arg5,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_left g G A B D l r a out0 out1 out2 out3 rhs out5 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) arg0 arg1 arg2 arg3 arg4 arg5
  | law_right A B D l r b out0 out1 out2 out3 out4 out5 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg4,inp⟩ := Inputs.cons Z hc (ds := [B]) inp
    obtain ⟨arg5,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_right g G A B D l r b out0 out1 out2 out3 rhs out5 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) arg0 arg1 arg2 arg3 arg4 arg5
  | law_atZero D z s out0 out1 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := [(c.atom (c.encHead .nat))]) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [D,(c.atom (c.encHead .nat))]) inp
    exact h_atZero g G D rhs s out0 out1 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) arg0 arg1 arg2
  | law_atSucc D z s n out0 out1 out2 out3 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := [(c.atom (c.encHead .nat))]) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [D,(c.atom (c.encHead .nat))]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_atSucc g G D z s n out0 out1 rhs out3 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) arg0 arg1 arg2 arg3
  | law_atSup A B D d a f out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 out10 out11 out12 out13 out14 out15 out16 out17 out18 out19 =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [A]) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))]) inp
    obtain ⟨arg3,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)),(c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)),A]) inp
    obtain ⟨arg4,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg5,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_atSup g G A B D d a f out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 out10 out11 out12 out13 out14 out15 out16 out17 rhs out19 ctx (hp _ (.head _)) (hp _ (.tail _ (.head _))) (hp _ (.tail _ (.tail _ (.head _)))) (hp _ (.tail _ (.tail _ (.tail _ (.head _))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) arg0 arg1 arg2 arg3 arg4 arg5
  | law_cVoid =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact h_cVoid g G ctx
  | law_cUnit =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact h_cUnit g G ctx
  | law_cNat =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact h_cNat g G ctx
  | law_cPlus a b =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_cPlus g G a b ctx arg0 arg1
  | law_cPi _ a b =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) inp
    exact h_cPi g G a b ctx arg0 arg1
  | law_cSigma _ a b =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) inp
    exact h_cSigma g G a b ctx arg0 arg1
  | law_cTree a b =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := [(c.join (c.atom (c.encHead .el)) a)]) inp
    exact h_cTree g G a b ctx arg0 arg1
  | law_cId _ a u v =>
    simp only [law,tagEq Z hc,seq,List.foldr_cons,List.foldr_nil,pairEq Z hc,and_true,true_and] at he
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨arg0,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg1,inp⟩ := Inputs.cons Z hc (ds := []) inp
    obtain ⟨arg2,inp⟩ := Inputs.cons Z hc (ds := []) inp
    exact h_cId g G a u v ctx arg0 arg1 arg2
  | _ => exact (impossible _ _ (by decide) he).elim


omit Z hc

/-- Data supplied by the internal rank and totality theorems. -/
structure Universe (c : Alphabet M) (E : M → M → Prop) (U one o : M) : Prop where
  unit : ∀ x, E x one ↔ x = c.nil
  omega : Omega.leastInductive E o
  small : Constructions E c.nil one o (fun x => E x U)
  unique : ∀ Q, Admissible c E one o Q → ∃! z, Q z

variable (D₀ : Universe c E U one o)
variable [rt : Runtime c E U one o]
local notation "𝓡" => evaluateWith c E U one o
local notation "𝕌" => c.atom (c.encHead TheoryT.Head.univ)
include Z hc
section Values
variable {X Y x y r A B : M}
theorem typeResult (q : At c R t r x) (p : At c R v r x) :
    ∃ z, At c R t r z ∧ At c R v r z ∧
      ∀ A, c.nil = c.someC A → ∃ X, At c R A r X ∧ E z X :=
  ⟨x,q,p,fun A h => (((TCodes.coding E Z).2 c hc).2.1 A c.nil h.symm).elim⟩

theorem termResult (q : At c R t r x) (p : At c R v r x) (k : At c R A r X) (h : E x X) :
    ∃ z, At c R t r z ∧ At c R v r z ∧
      ∀ B, c.someC A = c.someC B → ∃ Y, At c R B r Y ∧ E z Y := by
  refine ⟨x,q,p,?_⟩
  intro B eq
  have e : A = B := (((TCodes.coding E Z).2 c hc).1 _ _ _ _ eq).1
  exact ⟨X,e ▸ k,h⟩

theorem constAt (i : Fin 36) (e : table c E U one o i.val = constResult X) :
    At c 𝓡 (c.atom (c.n i.val)) r X := by
  apply ((rt.laws).2.2.2.1 i r c.nil X).mpr
  rw [e]
  exact ⟨rfl,rfl,fun _ h => h⟩

theorem univAt : At c 𝓡 𝕌 r U :=
  ((rt.laws).2.2.2.2.2.1 r U).mpr rfl

theorem decodeAt (h : E X U) (k : At c 𝓡 t r X) :
    At c 𝓡 (el c t) r X :=
  ((rt.laws).2.2.2.2.2.2 r t X).mpr ⟨h,k⟩

theorem form_el : Cases.form_el c E 𝓡 one := by
  intro g G a a' ctx ha r hr
  obtain ⟨x,p,q,h⟩ := ha.term Z hc (Point.ofMem Z hc ctx hr) (univAt Z hc)
  exact typeResult Z hc (decodeAt Z hc h p) (decodeAt Z hc h q)

theorem form_abort : Cases.form_abort c E 𝓡 one := by
  intro g G D t out D' t' ctx _ _ ht r hr
  obtain ⟨x,_,_,h⟩ := ht.term Z hc (Point.ofMem Z hc ctx hr) ((voidValue Z hc _ _).mpr rfl)
  exact (hc.1 x h).elim

end Values
include D₀

omit D₀ in
theorem form_void : Cases.form_void c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (constAt Z hc (X := c.nil) 11 rfl) (constAt Z hc (X := c.nil) 11 rfl)

omit D₀ in
theorem form_unit : Cases.form_unit c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (constAt Z hc (X := one) 12 rfl) (constAt Z hc (X := one) 12 rfl)

omit D₀ in
theorem form_nat : Cases.form_nat c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (constAt Z hc (X := o) 17 rfl) (constAt Z hc (X := o) 17 rfl)

omit D₀ in
theorem form_univ : Cases.form_univ c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (constAt Z hc (X := U) 26 rfl) (constAt Z hc (X := U) 26 rfl)

theorem form_cVoid : Cases.form_cVoid c E 𝓡 one := by
  intro g G ctx r hr
  exact termResult Z hc (constAt Z hc (X := c.nil) 28 rfl) (constAt Z hc (X := c.nil) 28 rfl) (univAt Z hc) D₀.small.1

theorem law_cVoid : Cases.law_cVoid c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (decodeAt Z hc D₀.small.1 (constAt Z hc (X := c.nil) 28 rfl)) (constAt Z hc 11 rfl)

theorem form_cUnit : Cases.form_cUnit c E 𝓡 one := by
  intro g G ctx r hr
  exact termResult Z hc (constAt Z hc (X := one) 29 rfl) (constAt Z hc (X := one) 29 rfl) (univAt Z hc) D₀.small.2.1

theorem law_cUnit : Cases.law_cUnit c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (decodeAt Z hc D₀.small.2.1 (constAt Z hc (X := one) 29 rfl)) (constAt Z hc 12 rfl)

theorem form_cNat : Cases.form_cNat c E 𝓡 one := by
  intro g G ctx r hr
  exact termResult Z hc (constAt Z hc (X := o) 30 rfl) (constAt Z hc (X := o) 30 rfl) (univAt Z hc) D₀.small.2.2.1

theorem law_cNat : Cases.law_cNat c E 𝓡 one := by
  intro g G ctx r hr
  exact typeResult Z hc (decodeAt Z hc D₀.small.2.2.1 (constAt Z hc (X := o) 30 rfl)) (constAt Z hc 17 rfl)

theorem form_pi : Cases.form_pi c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderFormation Z hc 0 (ProductSet E) rfl
    (fun _ _ b => D₀.unique _ (.inl (.pi b))) ctx d q

theorem form_cPi : Cases.form_cPi c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderCode Z hc 32 (ProductSet E) rfl
    (fun _ _ b => D₀.unique _ (.inl (.pi b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.2.1).exists) ctx d q

theorem law_cPi : Cases.law_cPi c E 𝓡 one := by
  intro g G A B ctx d q
  exact binderDecode Z hc 32 0 (ProductSet E) rfl rfl
    (fun _ _ b => D₀.unique _ (.inl (.pi b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.2.1).exists) ctx d q

theorem form_sigma : Cases.form_sigma c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderFormation Z hc 1 (IsExtension E) rfl
    (fun _ _ b => D₀.unique _ (.inl (.sigma b))) ctx d q

theorem form_cSigma : Cases.form_cSigma c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderCode Z hc 33 (IsExtension E) rfl
    (fun _ _ b => D₀.unique _ (.inl (.sigma b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.1).exists) ctx d q

theorem law_cSigma : Cases.law_cSigma c E 𝓡 one := by
  intro g G A B ctx d q
  exact binderDecode Z hc 33 1 (IsExtension E) rfl rfl
    (fun _ _ b => D₀.unique _ (.inl (.sigma b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.1).exists) ctx d q

theorem form_tree : Cases.form_tree c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderFormation Z hc 2 (TreeSet E c.nil o) rfl
    (fun _ _ b => D₀.unique _ (.inl (.trees b))) ctx d q

theorem form_cTree : Cases.form_cTree c E 𝓡 one := by
  intro g G A B A' B' ctx d q
  exact binderCode Z hc 34 (TreeSet E c.nil o) rfl
    (fun _ _ b => D₀.unique _ (.inl (.trees b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.2.2).exists) ctx d q

theorem law_cTree : Cases.law_cTree c E 𝓡 one := by
  intro g G A B ctx d q
  exact binderDecode Z hc 34 2 (TreeSet E c.nil o) rfl rfl
    (fun _ _ b => D₀.unique _ (.inl (.trees b)))
    (fun X F hx b h => ((D₀.small.2.2.2.2.2 X F hx b h).2.2.2).exists) ctx d q

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
section Primitive
variable {X Y x y z w r A B i : M}

theorem form_star : Cases.form_star c E 𝓡 one := by
  intro g G _ r _
  have k : At c 𝓡 (c.atom (c.encHead .star)) r c.nil := constAt Z hc 13 rfl
  exact termResult Z hc k k (constAt Z hc 12 rfl) ((D₀.unit _).mpr rfl)

theorem zeroMem : E c.nil o := by
  obtain ⟨n,h,p⟩ := D₀.omega.1.1
  have e : n = c.nil := extSet Z fun z => iff_of_false (p z) (hc.1 z)
  exact e ▸ h

theorem form_zero : Cases.form_zero c E 𝓡 one := by
  intro g G _ r _
  have k : At c 𝓡 (c.atom (c.encHead .zero)) r c.nil := constAt Z hc 18 rfl
  exact termResult Z hc k k (constAt Z hc 17 rfl) (zeroMem Z hc D₀)

omit D₀ in
theorem succAt (p : At c 𝓡 t r x) (q : Omega.nextSet E x y) :
    At c 𝓡 (c.join (c.atom (c.encHead .succ)) t) r y := by
  obtain ⟨m,_,_,k,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(k 19 _ _ _).mpr ?_⟩
  exact ⟨t,r,c.nil,x,rfl,p,rfl,q,fun _ w => extSet Z fun z => (w z).trans (q z).symm⟩

theorem form_succ : Cases.form_succ c E 𝓡 one := by
  intro g G n n' ctx hn r hr
  have k : At c 𝓡 (c.atom (c.encHead .nat)) r o := constAt Z hc 17 rfl
  obtain ⟨x,p,q,u⟩ := hn.term Z hc (Point.ofMem Z hc ctx hr) k
  obtain ⟨y,b,w⟩ := D₀.omega.1.2 x u
  exact termResult Z hc (succAt Z hc p w) (succAt Z hc q w) k b

omit D₀ in
theorem twoAt (j : Fin 36) (P : M → M → M → Prop)
    (tab : table c E U one o j.val = .read fun x => .read fun y => .finish (P x y))
    (p : At c 𝓡 A r X) (q : At c 𝓡 B r Y) (k : UniqueAt (P X Y) z) :
    At c 𝓡 (c.join (c.join (c.atom (c.n j.val)) A) B) r z := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e j _ _ _).mpr ?_⟩⟩
  rw [tab]
  exact ⟨A,r,_,X,rfl,p,B,r,c.nil,Y,rfl,q,rfl,k⟩

omit D₀ in
theorem threeAt (j : Fin 36) (P : M → M → M → M → Prop)
    (tab : table c E U one o j.val = .read fun x => .read fun y => .read fun v => .finish (P x y v))
    (p : At c 𝓡 A r X) (q : At c 𝓡 B r Y) (h : At c 𝓡 t r x) (k : UniqueAt (P X Y x) z) :
    At c 𝓡 (c.join (c.join (c.join (c.atom (c.n j.val)) A) B) t) r z := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e j _ _ _).mpr ?_⟩⟩⟩
  rw [tab]
  exact ⟨A,r,_,X,rfl,p,B,r,_,Y,rfl,q,t,r,c.nil,x,rfl,h,rfl,k⟩

omit D₀ in
theorem plusAt (p : At c 𝓡 A r X) (q : At c 𝓡 B r Y)
    (k : UniqueAt (EitherSet E c.nil one X Y) z) :
    At c 𝓡 (c.join (c.join (c.atom (c.encHead .plus)) A) B) r z :=
  twoAt Z hc 14 (EitherSet E c.nil one) rfl p q k

omit D₀ in
theorem identAt (p : At c 𝓡 A r X) (q : At c 𝓡 t r x) (h : At c 𝓡 v r y)
    (k : UniqueAt (EqualSet E c.nil x y) z) :
    At c 𝓡 (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) t) v) r z :=
  threeAt Z hc 8 (fun _ => EqualSet E c.nil) rfl p q h k

omit D₀ in
theorem reflAt (p : At c 𝓡 A r X) (q : At c 𝓡 t r x) :
    At c 𝓡 (c.join (c.join (c.atom (c.encHead .refl)) A) t) r c.nil :=
  twoAt Z hc 9 (fun _ _ z => z = c.nil) rfl p q ⟨rfl,fun _ h => h⟩

theorem form_plus : Cases.form_plus c E 𝓡 one := by
  intro g G A B A' B' ctx ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := ha.atPoint h
  obtain ⟨Y,q,q',_⟩ := hb.atPoint h
  obtain ⟨z,k,u⟩ := D₀.unique _ (.inl (.sum X Y))
  exact typeResult Z hc (plusAt Z hc p q ⟨k,u⟩) (plusAt Z hc p' q' ⟨k,u⟩)

theorem form_ident : Cases.form_ident c E 𝓡 one := by
  intro g G A a b A' a' b' ctx hA ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint h
  obtain ⟨x,q,q',_⟩ := ha.atPoint h
  obtain ⟨y,l,l',_⟩ := hb.atPoint h
  obtain ⟨z,k,u⟩ := D₀.unique _ (.inl (.identity x y))
  exact typeResult Z hc (identAt Z hc p q l ⟨k,u⟩) (identAt Z hc p' q' l' ⟨k,u⟩)

theorem form_refl : Cases.form_refl c E 𝓡 one := by
  intro g G A a A' a' ctx hA ha r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint h
  obtain ⟨x,q,q',_⟩ := ha.atPoint h
  obtain ⟨z,k,u⟩ := D₀.unique _ (.inl (.identity x x))
  exact termResult Z hc (reflAt Z hc p q) (reflAt Z hc p' q') (identAt Z hc p q q ⟨k,u⟩)
    ((k _).mpr ⟨rfl,rfl⟩)

theorem smallSum (p : E X U) (q : E Y U) :
    ∃ z, UniqueAt (EitherSet E c.nil one X Y) z ∧ E z U := by
  obtain ⟨z,⟨h,k⟩,_⟩ := D₀.small.2.2.2.2.1 X Y p q
  exact ⟨z,⟨h,fun _ v => (D₀.unique _ (.inl (.sum X Y))).unique v h⟩,k⟩

theorem smallId (x y : M) :
    ∃ z, UniqueAt (EqualSet E c.nil x y) z ∧ E z U := by
  obtain ⟨z,⟨h,k⟩,_⟩ := D₀.small.2.2.2.1 x y
  exact ⟨z,⟨h,fun _ v => (D₀.unique _ (.inl (.identity x y))).unique v h⟩,k⟩

theorem form_cPlus : Cases.form_cPlus c E 𝓡 one := by
  intro g G a b a' b' ctx ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',l⟩ := ha.term Z hc h (univAt Z hc)
  obtain ⟨Y,q,q',w⟩ := hb.term Z hc h (univAt Z hc)
  obtain ⟨z,k,u⟩ := smallSum Z hc D₀ l w
  exact termResult Z hc (twoAt Z hc 31 (EitherSet E c.nil one) rfl p q k)
    (twoAt Z hc 31 (EitherSet E c.nil one) rfl p' q' k) (univAt Z hc) u

theorem law_cPlus : Cases.law_cPlus c E 𝓡 one := by
  intro g G a b ctx ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,_,l⟩ := ha.term Z hc h (univAt Z hc)
  obtain ⟨Y,q,_,w⟩ := hb.term Z hc h (univAt Z hc)
  obtain ⟨z,k,u⟩ := smallSum Z hc D₀ l w
  exact typeResult Z hc (decodeAt Z hc u (twoAt Z hc 31 (EitherSet E c.nil one) rfl p q k))
    (plusAt Z hc (decodeAt Z hc l p) (decodeAt Z hc w q) k)

theorem form_cId : Cases.form_cId c E 𝓡 one := by
  intro g G a u v a' u' v' ctx ha hu hv r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := ha.atPoint h
  obtain ⟨x,q,q',_⟩ := hu.atPoint h
  obtain ⟨y,l,l',_⟩ := hv.atPoint h
  obtain ⟨z,k,w⟩ := smallId Z hc D₀ x y
  exact termResult Z hc (threeAt Z hc 35 (fun _ => EqualSet E c.nil) rfl p q l k)
    (threeAt Z hc 35 (fun _ => EqualSet E c.nil) rfl p' q' l' k) (univAt Z hc) w

theorem law_cId : Cases.law_cId c E 𝓡 one := by
  intro g G a u v ctx ha hu hv r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,_,s⟩ := ha.term Z hc h (univAt Z hc)
  obtain ⟨x,q,_,_⟩ := hu.atPoint h
  obtain ⟨y,l,_,_⟩ := hv.atPoint h
  obtain ⟨z,k,w⟩ := smallId Z hc D₀ x y
  exact typeResult Z hc (decodeAt Z hc w (threeAt Z hc 35 (fun _ => EqualSet E c.nil) rfl p q l k))
    (identAt Z hc (decodeAt Z hc s p) q l k)

omit D₀ in
theorem leftAt (p : At c 𝓡 A r X) (q : At c 𝓡 B r Y) (u : At c 𝓡 t r x) :
    At c 𝓡 (c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) t) r (c.p c.nil x) :=
  threeAt Z hc 15 (fun _ _ a z => z = c.p c.nil a) rfl p q u ⟨rfl,fun _ e => e⟩

omit D₀ in
theorem rightAt (p : At c 𝓡 A r X) (q : At c 𝓡 B r Y) (u : At c 𝓡 t r x) :
    At c 𝓡 (c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) t) r (c.p one x) :=
  threeAt Z hc 16 (fun _ _ a z => z = c.p one a) rfl p q u ⟨rfl,fun _ e => e⟩

theorem form_left : Cases.form_left c E 𝓡 one := by
  intro g G A B a A' B' a' ctx hA hB ha r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint h
  obtain ⟨Y,q,q',_⟩ := hB.atPoint h
  obtain ⟨x,l,l',u⟩ := ha.term Z hc h p
  obtain ⟨z,k,w⟩ := D₀.unique _ (.inl (.sum X Y))
  exact termResult Z hc (leftAt Z hc p q l) (leftAt Z hc p' q' l') (plusAt Z hc p q ⟨k,w⟩)
    ((k _).mpr (.inl ⟨x,u,hc.2 _ _⟩))

theorem form_right : Cases.form_right c E 𝓡 one := by
  intro g G A B b A' B' b' ctx hA hB hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint h
  obtain ⟨Y,q,q',_⟩ := hB.atPoint h
  obtain ⟨x,l,l',u⟩ := hb.term Z hc h q
  obtain ⟨z,k,w⟩ := D₀.unique _ (.inl (.sum X Y))
  exact termResult Z hc (rightAt Z hc p q l) (rightAt Z hc p' q' l') (plusAt Z hc p q ⟨k,w⟩)
    ((k _).mpr (.inr ⟨x,u,hc.2 _ _⟩))
end Primitive

omit D₀
section Replacement
variable {s d r x y z l B w : M}

theorem substValue (h : c.Accepted E (c.sub s t v)) (k : Matches c 𝓡 E s d r)
    (p : At c 𝓡 t d z) : At c 𝓡 v r z :=
  (rt.laws).2.2.2.2.1 _ _ _ _ _ h k _ _ _ p

theorem matchEmpty (h : Matches c R E (c.shift s) d r) :
    Matches c R E (c.repl s c.nil) d r := by
  obtain ⟨S,a,b⟩ := h
  exact addLink Z hc b (.inr (.inr (.inr (.inl ⟨s,rfl,a⟩))))

theorem matchCons (h : Matches c R E (c.repl s l) d r) (q : At c R t r x) :
    Matches c R E (c.repl s (c.p t l)) (c.p d x) r := by
  obtain ⟨S,a,b⟩ := h
  exact addLink Z hc b (.inr (.inr (.inr (.inr ⟨s,t,l,d,x,rfl,rfl,q,a⟩))))

theorem substOne (h : c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B w))
    (q : At c 𝓡 a r x) (p : At c 𝓡 B (c.p r x) z) : At c 𝓡 w r z :=
  substValue Z hc h (matchCons Z hc (matchEmpty Z hc (shiftBase Z hc (.inl rfl))) q) p

theorem substTwo (h : c.Accepted E (c.sub (c.repl c.nil (c.seq [t,a])) B w))
    (q : At c 𝓡 a r x) (u : At c 𝓡 t r y) (p : At c 𝓡 B (c.p (c.p r x) y) z) :
    At c 𝓡 w r z :=
  substValue Z hc h (matchCons Z hc
    (matchCons Z hc (matchEmpty Z hc (shiftBase Z hc (.inl rfl))) q) u) p
end Replacement

section Dependent
variable {A A' B B' b b' x y r X Y F f z w : M}

omit Z hc in
def FamilyAt (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (r X B F : M) :=
  graphOn E F X ∧ ∀ i y, graphValue E F i y → At c R B (c.p r i) y

theorem families (p : Point c E 𝓡 one g r) (k : At c 𝓡 A r X)
    (h : Related c E 𝓡 one (c.p A g) B B' a) :
    ∃ F, FamilyAt c E 𝓡 r X B F ∧ FamilyAt c E 𝓡 r X B' F := by
  obtain ⟨F,u,w⟩ := commonFamily Z hc p k h
  exact ⟨F,⟨u,fun _ _ l => (w _ _ l).1⟩,⟨u,fun _ _ l => (w _ _ l).2⟩⟩

theorem FamilyAt.value (q : FamilyAt c E 𝓡 r X B F) {i : M} (h : E i X) :
    ∃ y, graphValue E F i y ∧ At c 𝓡 B (c.p r i) y := by
  obtain ⟨y,v⟩ := (q.1.1.2 i h).exists
  exact ⟨y,v,q.2 _ _ v⟩

theorem familyTerm (p : Point c E 𝓡 one g r) (k : At c 𝓡 A r X)
    (q : FamilyAt c E 𝓡 r X B F) (h : Related c E 𝓡 one (c.p A g) b b' (c.someC B)) :
    ∃ f, IsTerm E X F f ∧ FamilyAt c E 𝓡 r X b f ∧ FamilyAt c E 𝓡 r X b' f := by
  obtain ⟨f,u,w⟩ := families Z hc p k h
  refine ⟨f,⟨q.1,u.1,?_⟩,u,w⟩
  intro i Y y hy hv
  obtain ⟨v,e,_,a⟩ := h.term Z hc (p.cons Z hc k (SetOperations.dom u.1 hv)) (q.2 _ _ hy)
  exact (rt.laws).2.2.1 _ _ _ _ _ _ e (u.2 _ _ hv) ▸ a

theorem FamilyAt.scope (q : FamilyAt c E 𝓡 r X B F) (i y : M) (h : graphValue E F i y) :
    𝓡 (c.scope B) r (boundInput c true i) c.nil y :=
  ((rt.laws).1.scope _ _ _ _ _).mpr ⟨rfl,i,c.nil,rfl,q.2 _ _ h⟩

theorem lamAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (u : FamilyAt c E 𝓡 r X b f) :
    At c 𝓡 (c.join (binaryBinder c 3 A B) (c.scope b)) r f := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e 3 _ _ _).mpr ?_⟩⟩⟩
  exact ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,
    c.scope b,r,c.nil,f,rfl,u.1,u.scope Z hc,rfl,rfl,fun _ h => h⟩

theorem appAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (u : At c 𝓡 t r f) (l : At c 𝓡 a r x) (d : graphOn E f X) (v : graphValue E f x y) :
    At c 𝓡 (c.join (c.join (binaryBinder c 4 A B) t) a) r y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 4 _ _ _).mpr ?_⟩⟩⟩⟩
  exact ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,
    t,r,_,f,rfl,u,a,r,c.nil,x,rfl,l,rfl,v,fun _ h => SetOperations.agree d h v⟩

theorem pairAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (u : At c 𝓡 a r x) (l : At c 𝓡 b r y) :
    At c 𝓡 (c.join (c.join (binaryBinder c 5 A B) a) b) r (c.p x y) := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 5 _ _ _).mpr ?_⟩⟩⟩⟩
  exact ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,
    a,r,_,x,rfl,u,b,r,c.nil,y,rfl,l,rfl,rfl,fun _ h => h⟩

theorem fstAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (u : At c 𝓡 v r (c.p x y)) :
    At c 𝓡 (c.join (binaryBinder c 6 A B) v) r x := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e 6 _ _ _).mpr ?_⟩⟩⟩
  refine ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,
    v,r,c.nil,c.p x y,rfl,u,rfl,⟨y,rfl⟩,?_⟩
  rintro z ⟨w,h⟩
  exact ((pairEq Z hc _ _ _ _).mp h).1.symm

theorem sndAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (u : At c 𝓡 v r (c.p x y)) :
    At c 𝓡 (c.join (binaryBinder c 7 A B) v) r y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e 7 _ _ _).mpr ?_⟩⟩⟩
  refine ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,
    v,r,c.nil,c.p x y,rfl,u,rfl,⟨x,rfl⟩,?_⟩
  rintro z ⟨w,h⟩
  exact ((pairEq Z hc _ _ _ _).mp h).2.symm

include D₀

theorem piAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F) :
    ∃ P, At c 𝓡 (binaryBinder c 0 A B) r P ∧ ProductSet E X F P := by
  obtain ⟨P,p,u⟩ := D₀.unique _ (.inl (.pi q.1))
  exact ⟨P,binderValue Z hc 0 (ProductSet E) rfl k q.1 q.2 ⟨p,u⟩,p⟩

theorem sigmaAt (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F) :
    ∃ P, At c 𝓡 (binaryBinder c 1 A B) r P ∧ IsExtension E X F P := by
  obtain ⟨P,p,u⟩ := D₀.unique _ (.inl (.sigma q.1))
  exact ⟨P,binderValue Z hc 1 (IsExtension E) rfl k q.1 q.2 ⟨p,u⟩,p⟩

theorem form_lam : Cases.form_lam c E 𝓡 one := by
  intro g G A B b A' B' b' ctx ha hb ht r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := ha.atPoint h
  obtain ⟨F,q,q'⟩ := families Z hc h k hb
  obtain ⟨f,t,u,u'⟩ := familyTerm Z hc h k q ht
  obtain ⟨P,p,d⟩ := piAt Z hc D₀ k q
  exact termResult Z hc (lamAt Z hc k q u) (lamAt Z hc k' q' u') p ((d _).mpr t)

theorem form_app : Cases.form_app c E 𝓡 one := by
  intro g G A B f a out A' B' f' a' ctx sub hA hB hf ha r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨F,q,q'⟩ := families Z hc h k hB
  obtain ⟨P,p,d⟩ := piAt Z hc D₀ k q
  obtain ⟨v,u,u',hv⟩ := hf.term Z hc h p
  obtain ⟨_,b,w⟩ := (d v).mp hv
  obtain ⟨x,l,l',hx⟩ := ha.term Z hc h k
  obtain ⟨Y,m,j⟩ := q.value Z hc hx
  obtain ⟨y,s⟩ := (b.1.2 x hx).exists
  exact termResult Z hc (appAt Z hc k q u l b s) (appAt Z hc k' q' u' l' b s)
    (substOne Z hc sub l j) (w _ _ _ m s)

theorem form_pair : Cases.form_pair c E 𝓡 one := by
  intro g G A B a b out A' B' a' b' ctx sub hA hB ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨F,q,q'⟩ := families Z hc h k hB
  obtain ⟨P,p,d⟩ := sigmaAt Z hc D₀ k q
  obtain ⟨x,l,l',hx⟩ := ha.term Z hc h k
  obtain ⟨Y,m,j⟩ := q.value Z hc hx
  obtain ⟨y,u,u',hy⟩ := hb.term Z hc h (substOne Z hc sub l j)
  exact termResult Z hc (pairAt Z hc k q l u) (pairAt Z hc k' q' l' u') p
    ((d.2 _).mpr ⟨x,Y,y,hx,m,hy,hc.2 _ _⟩)

theorem splitPair (h : Point c E 𝓡 one g r) (k : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (hv : Related c E 𝓡 one g v w (c.someC (binaryBinder c 1 A B))) :
    ∃ x y Y, At c 𝓡 v r (c.p x y) ∧ At c 𝓡 w r (c.p x y) ∧ E x X ∧
      At c 𝓡 B (c.p r x) Y ∧ E y Y := by
  obtain ⟨P,p,d⟩ := sigmaAt Z hc D₀ k q
  obtain ⟨z,u,u',hz⟩ := hv.term Z hc h p
  obtain ⟨x,Y,y,hx,b,hy,i⟩ := (d.2 z).mp hz
  have eq := (pairExists E Z x y).unique i (hc.2 _ _)
  subst z
  exact ⟨x,y,Y,u,u',hx,q.2 x Y b,hy⟩

theorem form_fst : Cases.form_fst c E 𝓡 one := by
  intro g G A B v A' B' v' ctx hA hB hv r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨F,q,q'⟩ := families Z hc h k hB
  obtain ⟨x,y,Y,u,u',hx,_,_⟩ := splitPair Z hc D₀ h k q hv
  exact termResult Z hc (fstAt Z hc k q u) (fstAt Z hc k' q' u') k hx

theorem form_snd : Cases.form_snd c E 𝓡 one := by
  intro g G A B v out A' B' v' ctx sub hA hB hv r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨F,q,q'⟩ := families Z hc h k hB
  obtain ⟨x,y,Y,u,u',_,m,hy⟩ := splitPair Z hc D₀ h k q hv
  exact termResult Z hc (sndAt Z hc k q u) (sndAt Z hc k' q' u')
    (substOne Z hc sub (fstAt Z hc k q u) m) hy
end Dependent

open private liftMatch from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
section Computation
variable {A B r X F s d A' B' : M}

theorem FamilyAt.subst (q : FamilyAt c E 𝓡 r X B F)
    (h : c.Accepted E (c.sub (c.lifts 1 s) B B')) (p : Matches c 𝓡 E s r d) :
    FamilyAt c E 𝓡 d X B' F :=
  ⟨q.1,fun i y w => substValue Z hc h (liftMatch Z hc i p) (q.2 i y w)⟩

theorem newestAt (r x : M) : At c 𝓡 (c.v (c.n 0)) (c.p r x) x :=
  ((rt.laws).1.newest _ _ _).mpr rfl

theorem law_beta : Cases.law_beta c E 𝓡 one := by
  intro g G A B b a u v ctx su sv hA hB hb ha r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨F,q,_⟩ := families Z hc h k hB
  obtain ⟨f,t,p,_⟩ := familyTerm Z hc h k q hb
  obtain ⟨x,l,_,hx⟩ := ha.term Z hc h k
  obtain ⟨Y,m,j⟩ := q.value Z hc hx
  obtain ⟨y,w,z⟩ := p.value Z hc hx
  exact termResult Z hc (appAt Z hc k q (lamAt Z hc k q p) l p.1 w)
    (substOne Z hc su l z) (substOne Z hc sv l j) (t.2.2 _ _ _ m w)

include D₀ in
theorem law_eta : Cases.law_eta c E 𝓡 one := by
  intro g G A B f A' B' f' ctx sA sB sf hA hB hf r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨F,q,_⟩ := families Z hc h k hB
  obtain ⟨P,p,d⟩ := piAt Z hc D₀ k q
  obtain ⟨v,u,_,hv⟩ := hf.term Z hc h p
  have b := ((d _).mp hv).2.1
  refine termResult Z hc (lamAt Z hc k q ⟨b,?_⟩) u p hv
  intro i y w
  have m : Matches c 𝓡 E (c.shift (c.n 1)) r (c.p r i) := shiftOne Z hc r i
  exact appAt Z hc (substValue Z hc sA m k) (q.subst Z hc sB m)
    (substValue Z hc sf m u) (newestAt Z hc _ _) b w

theorem law_first : Cases.law_first c E 𝓡 one := by
  intro g G A B a b out ctx sub hA hB ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨F,q,_⟩ := families Z hc h k hB
  obtain ⟨x,l,_,hx⟩ := ha.term Z hc h k
  obtain ⟨y,u,_,_⟩ := hb.atPoint h
  exact termResult Z hc (fstAt Z hc k q (pairAt Z hc k q l u)) l k hx

theorem law_second : Cases.law_second c E 𝓡 one := by
  intro g G A B a b out ctx sub hA hB ha hb r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨F,q,_⟩ := families Z hc h k hB
  obtain ⟨x,l,_,_⟩ := ha.atPoint h
  obtain ⟨y,u,_,v⟩ := hb.atPoint h
  exact ⟨y,sndAt Z hc k q (pairAt Z hc k q l u),u,v⟩

include D₀ in
theorem law_pairEta : Cases.law_pairEta c E 𝓡 one := by
  intro g G A B v ctx hA hB hv r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨F,q,_⟩ := families Z hc h k hB
  obtain ⟨P,p,d⟩ := sigmaAt Z hc D₀ k q
  obtain ⟨z,u,_,hz⟩ := hv.term Z hc h p
  obtain ⟨x,Y,y,_,_,_,i⟩ := (d.2 z).mp hz
  have eq := (pairExists E Z x y).unique i (hc.2 _ _)
  subst z
  exact termResult Z hc (pairAt Z hc k q (fstAt Z hc k q u) (sndAt Z hc k q u)) u p hz
end Computation

section SimpleEliminators
variable {A B D d q r X x y b F : M}

theorem basedAt (D : M) (k : At c 𝓡 A r X) (l : At c 𝓡 a r x)
    (u : At c 𝓡 d r y) (w : At c 𝓡 b r x) (p : At c 𝓡 q r c.nil) :
    At c 𝓡 (c.join (c.join (c.join (c.join (c.join (c.join
      (c.atom (c.encHead .based)) A) a) (c.scope (c.scope D))) d) b) q) r y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 10 _ _ _).mpr ?_⟩⟩⟩⟩⟩⟩
  exact ⟨A,r,_,X,rfl,k,a,r,_,x,rfl,l,c.scope (c.scope D),r,_,rfl,
    d,r,_,y,rfl,u,b,r,_,x,rfl,w,q,r,c.nil,c.nil,rfl,p,rfl,⟨rfl,rfl,rfl⟩,fun _ v => v.2.2⟩

theorem law_basedRefl : Cases.law_basedRefl c E 𝓡 one := by
  intro g G A a D d A' a' out ctx _ _ _ hA ha _ hd r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,_,_⟩ := hA.atPoint h
  obtain ⟨x,l,_,_⟩ := ha.atPoint h
  obtain ⟨y,u,_,p⟩ := hd.atPoint h
  exact ⟨y,basedAt Z hc D k l u l (reflAt Z hc k l),u,p⟩

include D₀ in
theorem form_based : Cases.form_based c E 𝓡 one := by
  intro g G A a D d b q A₁ a₁ out res A' a' D' d' b' q' ctx sA sa so sr hA ha hD hd hb hq r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨x,l,l',hx⟩ := ha.term Z hc h k
  obtain ⟨z,w,w',_⟩ := hb.atPoint h
  obtain ⟨I,i,u⟩ := D₀.unique _ (.inl (.identity x z))
  obtain ⟨j,p,p',hj⟩ := hq.term Z hc h (identAt Z hc k l w ⟨i,u⟩)
  obtain ⟨rfl,rfl⟩ := (i j).mp hj
  have m : Matches c 𝓡 E (c.shift (c.n 1)) r (c.p r x) := shiftOne Z hc r x
  have idAt := identAt Z hc (substValue Z hc sA m k) (substValue Z hc sa m l)
    (newestAt Z hc _ _) ⟨i,u⟩
  obtain ⟨Y,oD,_,_⟩ := hD.atPoint ((h.cons Z hc k hx).cons Z hc idAt hj)
  obtain ⟨y,v,v',hy⟩ := hd.term Z hc h (substTwo Z hc so l (reflAt Z hc k l) oD)
  exact termResult Z hc (basedAt Z hc D k l v w p) (basedAt Z hc D' k' l' v' w' p')
    (substTwo Z hc sr w p oD) hy

theorem unitAt (h : FamilyAt c E 𝓡 r one D F)
    (k : At c 𝓡 d r y) (l : At c 𝓡 t r c.nil) :
    At c 𝓡 (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D)) d) t) r y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e 21 _ _ _).mpr ?_⟩⟩⟩
  exact ⟨c.scope D,r,_,F,rfl,h.1,h.scope Z hc,d,r,_,y,rfl,k,t,r,c.nil,c.nil,rfl,l,rfl,
    ⟨rfl,rfl⟩,fun _ v => v.2⟩

theorem law_atStar : Cases.law_atStar c E 𝓡 one := by
  intro g G D d out ctx _ hD hd r hr
  have h := Point.ofMem Z hc ctx hr
  obtain ⟨F,q,_⟩ := families Z hc h (constAt Z hc (X := one) 12 rfl) hD
  obtain ⟨y,u,_,p⟩ := hd.atPoint h
  exact ⟨y,unitAt Z hc q u (constAt Z hc 13 rfl),u,p⟩

include D₀ in
theorem form_unitRec : Cases.form_unitRec c E 𝓡 one := by
  intro g G D d t out res D' d' t' ctx so sr hD hd ht r hr
  have h := Point.ofMem Z hc ctx hr
  have k : At c 𝓡 (c.atom (c.encHead .unit)) r one := constAt Z hc 12 rfl
  obtain ⟨F,q,q'⟩ := families Z hc h k hD
  obtain ⟨x,p,p',hx⟩ := ht.term Z hc h k
  obtain rfl := (D₀.unit x).mp hx
  obtain ⟨Y,_,w⟩ := q.value Z hc hx
  obtain ⟨y,u,u',hy⟩ := hd.term Z hc h (substOne Z hc so (constAt Z hc 13 rfl) w)
  exact termResult Z hc (unitAt Z hc q u p) (unitAt Z hc q' u' p') (substOne Z hc sr p w) hy
end SimpleEliminators

section Coproduct
include D₀
variable {A B D l r X Y S F L H ρ x y : M}
theorem casesAt (k : At c 𝓡 A ρ X) (j : At c 𝓡 B ρ Y)
    (s : UniqueAt (EitherSet E c.nil one X Y) S) (motive : FamilyAt c E 𝓡 ρ S D F)
    (u : FamilyAt c E 𝓡 ρ X l L) (w : FamilyAt c E 𝓡 ρ Y r H)
    (p : At c 𝓡 t ρ x) (hx : E x S) (v : CaseValue c E one L H x y) :
    At c 𝓡 (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B)
      (c.scope D)) (c.scope l)) (c.scope r)) t) ρ y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 22 _ _ _).mpr ?_⟩⟩⟩⟩⟩⟩
  exact ⟨A,ρ,_,X,rfl,k,B,ρ,_,Y,rfl,j,S,s,c.scope D,ρ,_,F,rfl,motive.1,motive.scope Z hc,
    c.scope l,ρ,_,L,rfl,u.1,u.scope Z hc,c.scope r,ρ,_,H,rfl,w.1,w.scope Z hc,
    t,ρ,c.nil,x,rfl,p,rfl,v,fun _ z => (D₀.unique _ (.inl (.cases s.1 u.1 w.1 hx))).unique z v⟩

theorem form_cases : Cases.form_cases c E 𝓡 one := by
  intro g G A B D l r t A₁ B₁ dl dr out A' B' D' l' r' t' ctx sA sB sl sr so hA hB hD hl hr ht ρ hρ
  have h := Point.ofMem Z hc ctx hρ
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨Y,j,j',_⟩ := hB.atPoint h
  obtain ⟨S,i,iu⟩ := D₀.unique _ (.inl (.sum X Y))
  have s : UniqueAt (EitherSet E c.nil one X Y) S := ⟨i,iu⟩
  have a := plusAt Z hc k j s
  obtain ⟨F,q,q'⟩ := families Z hc h a hD
  obtain ⟨L,u,u'⟩ := families Z hc h k hl
  obtain ⟨H,w,w'⟩ := families Z hc h j hr
  obtain ⟨v,p,p',hv⟩ := ht.term Z hc h a
  rcases (i v).mp hv with ⟨x,hx,e⟩|⟨x,hx,e⟩
  · have eq := (pairExists E Z c.nil x).unique e (hc.2 _ _)
    subst v
    obtain ⟨T,_,dt⟩ := q.value Z hc hv
    have shift : Matches c 𝓡 E (c.shift (c.n 1)) ρ (c.p ρ x) := shiftOne Z hc ρ x
    have inj := leftAt Z hc (substValue Z hc sA shift k) (substValue Z hc sB shift j) (newestAt Z hc _ _)
    have res := substValue Z hc sl (matchCons Z hc (matchEmpty Z hc shift) inj) dt
    obtain ⟨y,gy,ey⟩ := u.value Z hc hx
    obtain ⟨z,ez,_,hz⟩ := hl.term Z hc (h.cons Z hc k hx) res
    have eqz := (rt.laws).2.2.1 _ _ _ _ _ _ ez ey
    subst z
    have cv : CaseValue c E one L H (c.p c.nil x) y := .inl ⟨x,rfl,gy⟩
    exact termResult Z hc (casesAt Z hc D₀ k j s q u w p hv cv)
      (casesAt Z hc D₀ k' j' s q' u' w' p' hv cv) (substOne Z hc so p dt) hz
  · have eq := (pairExists E Z one x).unique e (hc.2 _ _)
    subst v
    obtain ⟨T,_,dt⟩ := q.value Z hc hv
    have shift : Matches c 𝓡 E (c.shift (c.n 1)) ρ (c.p ρ x) := shiftOne Z hc ρ x
    have inj := rightAt Z hc (substValue Z hc sA shift k) (substValue Z hc sB shift j) (newestAt Z hc _ _)
    have res := substValue Z hc sr (matchCons Z hc (matchEmpty Z hc shift) inj) dt
    obtain ⟨y,gy,ey⟩ := w.value Z hc hx
    obtain ⟨z,ez,_,hz⟩ := hr.term Z hc (h.cons Z hc j hx) res
    have eqz := (rt.laws).2.2.1 _ _ _ _ _ _ ez ey
    subst z
    have cv : CaseValue c E one L H (c.p one x) y := .inr ⟨x,rfl,gy⟩
    exact termResult Z hc (casesAt Z hc D₀ k j s q u w p hv cv)
      (casesAt Z hc D₀ k' j' s q' u' w' p' hv cv) (substOne Z hc so p dt) hz

theorem law_left : Cases.law_left c E 𝓡 one := by
  intro g G A B D l r t A₁ B₁ dl dr branch out ctx sA sB sl sr sb so hA hB hD hl hr ht ρ hρ
  have h := Point.ofMem Z hc ctx hρ
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨Y,j,j',_⟩ := hB.atPoint h
  obtain ⟨S,i,iu⟩ := D₀.unique _ (.inl (.sum X Y))
  have s : UniqueAt (EitherSet E c.nil one X Y) S := ⟨i,iu⟩
  have a := plusAt Z hc k j s
  obtain ⟨F,q,q'⟩ := families Z hc h a hD
  obtain ⟨L,u,u'⟩ := families Z hc h k hl
  obtain ⟨H,w,w'⟩ := families Z hc h j hr
  obtain ⟨x,b,_,hx⟩ := ht.term Z hc h k
  have p := leftAt Z hc k j b
  have hv : E (c.p c.nil x) S := (i _).mpr (.inl ⟨x,hx,hc.2 _ _⟩)
  obtain ⟨T,_,dt⟩ := q.value Z hc hv
  have shift : Matches c 𝓡 E (c.shift (c.n 1)) ρ (c.p ρ x) := shiftOne Z hc ρ x
  have inj := leftAt Z hc (substValue Z hc sA shift k) (substValue Z hc sB shift j) (newestAt Z hc _ _)
  have res := substValue Z hc sl (matchCons Z hc (matchEmpty Z hc shift) inj) dt
  obtain ⟨y,gy,ey⟩ := u.value Z hc hx
  obtain ⟨z,ez,_,hz⟩ := hl.term Z hc (h.cons Z hc k hx) res
  have eqz := (rt.laws).2.2.1 _ _ _ _ _ _ ez ey
  subst z
  have cv : CaseValue c E one L H (c.p c.nil x) y := .inl ⟨x,rfl,gy⟩
  exact termResult Z hc (casesAt Z hc D₀ k j s q u w p hv cv)
    (substOne Z hc sb b ey) (substOne Z hc so p dt) hz

theorem law_right : Cases.law_right c E 𝓡 one := by
  intro g G A B D l r t A₁ B₁ dl dr branch out ctx sA sB sl sr sb so hA hB hD hl hr ht ρ hρ
  have h := Point.ofMem Z hc ctx hρ
  obtain ⟨X,k,k',_⟩ := hA.atPoint h
  obtain ⟨Y,j,j',_⟩ := hB.atPoint h
  obtain ⟨S,i,iu⟩ := D₀.unique _ (.inl (.sum X Y))
  have s : UniqueAt (EitherSet E c.nil one X Y) S := ⟨i,iu⟩
  have a := plusAt Z hc k j s
  obtain ⟨F,q,q'⟩ := families Z hc h a hD
  obtain ⟨L,u,u'⟩ := families Z hc h k hl
  obtain ⟨H,w,w'⟩ := families Z hc h j hr
  obtain ⟨x,b,_,hx⟩ := ht.term Z hc h j
  have p := rightAt Z hc k j b
  have hv : E (c.p one x) S := (i _).mpr (.inr ⟨x,hx,hc.2 _ _⟩)
  obtain ⟨T,_,dt⟩ := q.value Z hc hv
  have shift : Matches c 𝓡 E (c.shift (c.n 1)) ρ (c.p ρ x) := shiftOne Z hc ρ x
  have inj := rightAt Z hc (substValue Z hc sA shift k) (substValue Z hc sB shift j) (newestAt Z hc _ _)
  have res := substValue Z hc sr (matchCons Z hc (matchEmpty Z hc shift) inj) dt
  obtain ⟨y,gy,ey⟩ := w.value Z hc hx
  obtain ⟨z,ez,_,hz⟩ := hr.term Z hc (h.cons Z hc j hx) res
  have eqz := (rt.laws).2.2.1 _ _ _ _ _ _ ez ey
  subst z
  have cv : CaseValue c E one L H (c.p one x) y := .inr ⟨x,rfl,gy⟩
  exact termResult Z hc (casesAt Z hc D₀ k j s q u w p hv cv)
    (substOne Z hc sb b ey) (substOne Z hc so p dt) hz
end Coproduct

section Many
open private evalD constD varD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
variable {x y z r d i S l s : M}

/- The non-unary program instruction uses a list as a single graph key. -/
omit Z hc in
def Multi (c : Alphabet M) (E : M → M → Prop) (R : Eval M) (r S t f : M) :=
  graphOn E f S ∧ ∀ l z, graphValue E f l z → R t r l c.nil z

theorem multiGraph (h : ∀ l, E l S → ∃ y, 𝓡 t r l c.nil y ∧ 𝓡 v r l c.nil y) :
    ∃ f, Multi c E 𝓡 r S t f ∧ Multi c E 𝓡 r S v f := by
  obtain ⟨_,rd,funct,_⟩ := rt.laws
  have k (l) (hl : E l S) : ∃! y, 𝓡 t r l c.nil y := by
    obtain ⟨y,w,_⟩ := h l hl
    exact ⟨y,w,fun _ u => funct _ _ _ _ _ _ u w⟩
  obtain ⟨f,b,w⟩ := SetOperations.build Z S (fun l y => 𝓡 t r l c.nil y)
    (evalD rd (constD t) (constD r) (varD true) (constD c.nil) (varD false)) k
  refine ⟨f,⟨b,w⟩,b,?_⟩
  intro l y q
  obtain ⟨a,u,p⟩ := h l (SetOperations.dom b q)
  exact funct _ _ _ _ _ _ u (w _ _ q) ▸ p

theorem scopeAt :
    𝓡 (c.scope t) r (c.p x l) c.nil z ↔ 𝓡 t (c.p r x) l c.nil z := by
  unfold evaluateWith
  rw [(rt.laws).1.scope]
  simp [pairEq Z hc]

theorem shiftMore (p : Matches c R E (c.shift i) r d) (x : M) :
    Matches c R E (c.shift (c.p c.nil i)) r (c.p d x) := by
  obtain ⟨S,a,b⟩ := p
  exact addLink Z hc b (.inr (.inl ⟨i,d,x,rfl,rfl,a⟩))

theorem olderAt (k : At c 𝓡 (c.v i) r z) (x : M) :
    At c 𝓡 (c.v (c.p c.nil i)) (c.p r x) z :=
  ((rt.laws).1.older _ _ _ _).mpr k
end Many

section Naturals
variable {D D' z z' s s' F S base step r n x y : M}

omit Z hc in
def NatArgs (c : Alphabet M) (E : M → M → Prop) (R : Eval M)
    (o r F S base step D z s : M) :=
  FamilyAt c E R r o D F ∧ At c R z r base ∧ Multi c E R r S (c.scope (c.scope s)) step

include D₀
theorem prepareNat {a b : M} (p : Point c E 𝓡 one g r)
    (sa : c.Accepted E (c.sub (c.repl c.nil (c.seq [c.atom (c.encHead .zero)])) D a))
    (sb : c.Accepted E (c.sub (c.repl (c.n 2)
      (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D b))
    (hd : Related c E 𝓡 one (c.p (c.atom (c.encHead .nat)) g) D D' c.nil)
    (hz : Related c E 𝓡 one g z z' (c.someC a))
    (hs : Related c E 𝓡 one (c.p D (c.p (c.atom (c.encHead .nat)) g)) s s' (c.someC b)) :
    ∃ F S base step, NatStep c E o F base step ∧ UniqueAt (NatInputs c E o F) S ∧
      NatArgs c E 𝓡 o r F S base step D z s ∧ NatArgs c E 𝓡 o r F S base step D' z' s' := by
  have k : At c 𝓡 (c.atom (c.encHead .nat)) r o := constAt Z hc 17 rfl
  obtain ⟨F,q,q'⟩ := families Z hc p k hd
  obtain ⟨X,gx,dx⟩ := q.value Z hc (zeroMem Z hc D₀)
  obtain ⟨base,u,u',bx⟩ := hz.term Z hc p (substOne Z hc sa (constAt Z hc 18 rfl) dx)
  obtain ⟨S,dom,un⟩ := D₀.unique _ (.inr (.natDomain q.1))
  obtain ⟨step,b,b'⟩ : ∃ step, Multi c E 𝓡 r S (c.scope (c.scope s)) step ∧
      Multi c E 𝓡 r S (c.scope (c.scope s')) step := by
    apply multiGraph Z hc
    intro l hl
    obtain ⟨i,Y,x,hi,gy,hx,rfl⟩ := (dom l).mp hl
    obtain ⟨y,w,w',_⟩ := hs.atPoint ((p.cons Z hc k hi).cons Z hc (q.2 _ _ gy) hx)
    exact ⟨y,(scopeAt Z hc).mpr ((scopeAt Z hc).mpr w),
      (scopeAt Z hc).mpr ((scopeAt Z hc).mpr w')⟩
  refine ⟨F,S,base,step,⟨q.1,⟨X,gx,bx⟩,⟨S,dom,b.1⟩,?_⟩,⟨dom,un⟩,⟨q,u,b⟩,q',u',b'⟩
  intro i j x y T nxt gt gy
  obtain ⟨i',Y,x',hi,gY,hx,e⟩ := (dom _).mp (SetOperations.dom b.1 gy)
  simp only [pairEq Z hc,and_true] at e
  obtain ⟨rfl,rfl⟩ := e
  have sh : Matches c 𝓡 E (c.shift (c.n 2)) r (c.p (c.p r i) x) :=
    shiftMore Z hc (shiftOne Z hc r i) x
  have sv : At c 𝓡 (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) (c.p (c.p r i) x) j :=
    succAt Z hc (olderAt Z hc (newestAt Z hc _ _) _) nxt
  have res := substValue Z hc sb (matchCons Z hc (matchEmpty Z hc sh) sv) (q.2 _ _ gt)
  obtain ⟨w,v,_,hw⟩ := hs.term Z hc ((p.cons Z hc k hi).cons Z hc (q.2 _ _ gY) hx) res
  have ey := (scopeAt Z hc).mp (b.2 _ _ gy)
  exact (rt.laws).2.2.1 _ _ _ _ _ _ v ((scopeAt Z hc).mp ey) ▸ hw

theorem natAt (data : NatArgs c E 𝓡 o r F S base step D z s)
    (h : NatStep c E o F base step) (dom : UniqueAt (NatInputs c E o F) S)
    (p : At c 𝓡 t r n) (hn : E n o) (ans : NatAnswer c E o F base step n y) :
    At c 𝓡 (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec))
      (c.scope D)) z) (c.scope (c.scope s))) t) r y := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  obtain ⟨q,u,b⟩ := data
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 23 _ _ _).mpr ?_⟩⟩⟩⟩
  exact ⟨c.scope D,r,_,F,rfl,q.1,q.scope Z hc,z,r,_,base,rfl,u,S,dom,
    c.scope (c.scope s),r,_,step,rfl,b.1,b.2,t,r,c.nil,n,rfl,p,rfl,ans,
    fun _ w => (D₀.unique _ (.inr (.nat h hn))).unique w ans⟩

theorem form_natRec : Cases.form_natRec c E 𝓡 one := by
  intro g G D z s t a b res D' z' s' t' ctx sa sb sr hd hz hs ht r hr
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨F,S,base,step,h,dom,k,k'⟩ := prepareNat Z hc D₀ p sa sb hd hz hs
  obtain ⟨n,l,l',hn⟩ := ht.term Z hc p (constAt Z hc 17 rfl)
  obtain ⟨y,ans,_⟩ := D₀.unique _ (.inr (.nat h hn))
  have ansCopy := ans
  obtain ⟨f,u,_,gy,_⟩ := ansCopy
  obtain ⟨Y,m,d⟩ := k.1.value Z hc hn
  exact termResult Z hc (natAt Z hc D₀ k h dom l hn ans) (natAt Z hc D₀ k' h dom l' hn ans)
    (substOne Z hc sr l d) (u.2.2 _ _ _ m gy)

theorem law_atZero : Cases.law_atZero c E 𝓡 one := by
  intro g G D z s a b ctx sa sb hd hz hs r hr
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨F,S,base,step,h,dom,k,_⟩ := prepareNat Z hc D₀ p sa sb hd hz hs
  have hn := zeroMem Z hc D₀
  obtain ⟨_,⟨f,u,gz,_,w⟩,_⟩ := D₀.unique _ (.inr (.nat h hn))
  obtain ⟨X,gx,hx⟩ := h.2.1
  have z0 : At c 𝓡 (c.atom (c.encHead .zero)) r c.nil := constAt Z hc 18 rfl
  exact termResult Z hc (natAt Z hc D₀ k h dom z0 hn ⟨f,u,gz,gz,w⟩) k.2.1
    (substOne Z hc sa z0 (k.1.2 _ _ gx)) hx

theorem law_atSucc : Cases.law_atSucc c E 𝓡 one := by
  intro g G D z s n a b branch res ctx sa sb su sr hd hz hs ht r hr
  have p := Point.ofMem Z hc ctx hr
  obtain ⟨F,S,base,step,h,dom,k,_⟩ := prepareNat Z hc D₀ p sa sb hd hz hs
  obtain ⟨i,l,_,hi⟩ := ht.term Z hc p (constAt Z hc 17 rfl)
  obtain ⟨j,hj,nxt⟩ := D₀.omega.1.2 i hi
  obtain ⟨x,⟨f,u,gz,gx,w⟩,_⟩ := D₀.unique _ (.inr (.nat h hi))
  obtain ⟨y,gy⟩ := (u.2.1.1.2 j hj).exists
  obtain ⟨Y,m,d⟩ := k.1.value Z hc hj
  have reci := natAt Z hc D₀ k h dom l hi ⟨f,u,gz,gx,w⟩
  have lj := succAt Z hc l nxt
  have stepAt := (scopeAt Z hc).mp ((scopeAt Z hc).mp (k.2.2.2 _ _ (w _ _ _ _ nxt gx gy)))
  exact termResult Z hc (natAt Z hc D₀ k h dom lj hj ⟨f,u,gz,gy,w⟩)
    (substTwo Z hc su l reci stepAt) (substOne Z hc sr lj d) (u.2.2 _ _ _ m gy)
end Naturals

section Trees
open private evalD constD varD pD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
variable {A B D d a' f f' w W r X Y F T x y z S step L : M}

theorem familyOfTotal (h : ∀ i, E i X → ∃ y, At c 𝓡 B (c.p r i) y) :
    ∃ F, FamilyAt c E 𝓡 r X B F := by
  obtain ⟨_,rd,funct,_⟩ := rt.laws
  apply SetOperations.build Z X (fun i y => At c 𝓡 B (c.p r i) y)
  · unfold At
    apply evalD rd <;> first | apply varD | apply constD | apply pD Z hc <;> first | apply constD | apply varD
  intro i hi
  obtain ⟨y,k⟩ := h i hi
  exact ⟨y,k,fun _ v => funct _ _ _ _ _ _ v k⟩

theorem constantFamily (h : ∀ i, E i X → At c 𝓡 B (c.p r i) W) :
    ∃ F, FamilyAt c E 𝓡 r X B F ∧ ∀ i y, graphValue E F i y → y = W := by
  obtain ⟨F,q⟩ := familyOfTotal Z hc (X := X) (B := B) (r := r) (fun i hi => ⟨W,h i hi⟩)
  exact ⟨F,q,fun i _ k => (rt.laws).2.2.1 _ _ _ _ _ _
    (q.2 _ _ k) (h i (SetOperations.dom q.1 k))⟩

omit Z hc in
def node (c : Alphabet M) (A B a f : M) := c.join (c.join (binaryBinder c 24 A B) a) f

omit Z hc in
def recTree (c : Alphabet M) (A B D d w : M) :=
  c.join (c.join (c.join (binaryBinder c 25 A B) (c.scope D))
    (c.scope (c.scope (c.scope d)))) w

include D₀

theorem supAt (p : At c 𝓡 A r X) (q : FamilyAt c E 𝓡 r X B F)
    (h : UniqueAt (TreeSet E c.nil o X F) W) (u : At c 𝓡 a r x) (l : At c 𝓡 f r y)
    (graft : Graft E c.nil F W x y w) : At c 𝓡 (node c A B a f) r w := by
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,(e 24 _ _ _).mpr ?_⟩⟩⟩⟩
  exact ⟨A,r,_,X,rfl,p,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,W,h,
    a,r,_,x,rfl,u,f,r,c.nil,y,rfl,l,rfl,graft,
    fun _ v => (D₀.unique _ (.inr (.node h.1 graft.1))).unique v graft⟩

theorem branchValues {C K : M}
    (pt : Point c E 𝓡 one g r) (q : FamilyAt c E 𝓡 r X B F)
    (s : c.Accepted E (c.sub (c.repl c.nil (c.seq [a])) B C))
    (sk : c.Accepted E (c.sub (c.shift (c.n 1)) (binaryBinder c 2 A B) K))
    (tw : At c 𝓡 (binaryBinder c 2 A B) r W) (u : At c 𝓡 a r x) (hx : E x X)
    (hf : Related c E 𝓡 one g f f' (c.someC (binaryBinder c 0 C K))) :
    ∃ Y y, graphValue E F x Y ∧ At c 𝓡 C r Y ∧ At c 𝓡 f r y ∧ At c 𝓡 f' r y ∧
      graphOn E y Y ∧ ∀ i t, graphValue E y i t → E t W := by
  obtain ⟨Y,v,k⟩ := q.value Z hc hx
  have m := substOne Z hc s u k
  obtain ⟨J,j,b⟩ := constantFamily Z hc (X := Y) (r := r) (B := K)
    (fun i _ => substValue Z hc sk (shiftOne Z hc r i) tw)
  obtain ⟨P,p,l⟩ := piAt Z hc D₀ m j
  obtain ⟨y,d,d',hy⟩ := hf.term Z hc pt p
  obtain ⟨_,gy,into⟩ := (l _).mp hy
  refine ⟨Y,y,v,m,d,d',gy,?_⟩
  intro i t v
  obtain ⟨V,hV⟩ := (j.1.1.2 i (SetOperations.dom gy v)).exists
  exact b _ _ hV ▸ into _ _ _ hV v

theorem form_sup : Cases.form_sup c E 𝓡 one := by
  intro g G A B a f C K A' B' a' f' ctx s sk hA hB ha hf r hr
  have pt := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint pt
  obtain ⟨F,q,q'⟩ := families Z hc pt p hB
  obtain ⟨W,h,hu⟩ := D₀.unique _ (.inl (.trees q.1))
  have wt := binderValue Z hc 2 (TreeSet E c.nil o) rfl p q.1 q.2 ⟨h,hu⟩
  obtain ⟨x,u,u',hx⟩ := ha.term Z hc pt p
  obtain ⟨Y,y,v,m,d,d',gy,b⟩ := branchValues Z hc D₀ pt q s sk wt u hx hf
  obtain ⟨w,k,_⟩ := D₀.unique _ (.inr (.node h (a := x) (f := y) ⟨Y,v,gy,b⟩))
  exact termResult Z hc (supAt Z hc D₀ p q ⟨h,hu⟩ u d k)
    (supAt Z hc D₀ p' q' ⟨h,hu⟩ u' d' k) wt k.2.1

omit D₀ in
def TreeArgs (c : Alphabet M) (E : M → M → Prop) (R : Eval M)
    (r X F W T S step A B D d : M) :=
  At c R A r X ∧ FamilyAt c E R r X B F ∧ FamilyAt c E R r W D T ∧
    Multi c E R r S (c.scope (c.scope (c.scope d))) step

theorem treeRecAt (args : TreeArgs c E 𝓡 r X F W T S step A B D d)
    (h : UniqueAt (TreeSet E c.nil o X F) W) (dom : UniqueAt (TreeInputs c E F W T) S)
    (hs : TreeStep c E F W T step) (p : At c 𝓡 w r x) (hx : E x W)
    (ans : TreeAnswer c E F W T step x y) : At c 𝓡 (recTree c A B D d w) r y := by
  obtain ⟨k,q,u,b⟩ := args
  obtain ⟨m,_,_,e,_⟩ := rt.laws
  refine (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(m.join _ _ _ _ _ _).mpr ⟨rfl,
    (m.join _ _ _ _ _ _).mpr ⟨rfl,(e 25 _ _ _).mpr ?_⟩⟩⟩⟩⟩
  exact ⟨A,r,_,X,rfl,k,c.scope B,r,_,F,rfl,q.1,q.scope Z hc,W,h,
    c.scope D,r,_,T,rfl,u.1,u.scope Z hc,S,dom,c.scope (c.scope (c.scope d)),r,_,step,
    rfl,b.1,b.2,w,r,c.nil,x,rfl,p,rfl,ans,fun _ v =>
      (D₀.unique _ (.inr (.tree h.1 hs hx))).unique v ans⟩
end Trees

section TreeStep
variable {A B D d D' d' r X Y F W T x f j S step : M}
variable {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ : M}
include D₀

theorem stepPoint (pt : Point c E 𝓡 one g r) (p : At c 𝓡 A r X)
    (q : FamilyAt c E 𝓡 r X B F) (wt : At c 𝓡 (binaryBinder c 2 A B) r W)
    (u : FamilyAt c E 𝓡 r W D T)
    (s0 : c.Accepted E (c.sub (c.shift (c.n 1)) B o₀))
    (s1 : c.Accepted E (c.sub (c.shift (c.n 2)) B o₁))
    (s2 : c.Accepted E (c.sub (c.shift (c.n 4)) (binaryBinder c 2 A B) o₂))
    (s3 : c.Accepted E (c.sub (c.repl (c.n 3) (c.p
      (c.join (c.join (binaryBinder c 4 o₁ o₂) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D o₃))
    (s4 : c.Accepted E (c.sub (c.shift (c.n 1)) (binaryBinder c 2 A B) o₄))
    (s5 : c.Accepted E (c.sub (c.shift (c.n 1)) o₄ o₅))
    (gy : graphValue E F x Y) (gf : graphOn E f Y)
    (into : ∀ i t, graphValue E f i t → E t W)
    (gj : graphOn E j Y)
    (values : ∀ i t V y, graphValue E f i t → graphValue E T t V → graphValue E j i y → E y V) :
    Point c E 𝓡 one (c.p (binaryBinder c 0 o₀ o₃) (c.p (binaryBinder c 0 B o₅) (c.p A g)))
      (c.p (c.p (c.p r x) f) j) := by
  have bx := q.2 _ _ gy
  have px := pt.cons Z hc p (SetOperations.dom q.1 gy)
  have hx := substValue Z hc s4 (shiftOne Z hc r x) wt
  obtain ⟨K,k,v⟩ := constantFamily Z hc (X := Y) (B := o₅) (r := c.p r x)
    (fun i _ => substValue Z hc s5 (shiftOne Z hc _ i) hx)
  obtain ⟨P,a,b⟩ := piAt Z hc D₀ bx k
  have hf : E f P := (b f).mpr ⟨k.1,gf,fun i V t hV ht => (v i V hV).symm ▸ into i t ht⟩
  have pf := px.cons Z hc a hf
  obtain ⟨J,m,_⟩ := SetOperations.reindexGraph Z (H := Y) (G := W) (r := f) ⟨gf,into⟩ u.1
  have byF : FamilyAt c E 𝓡 (c.p (c.p r x) f) Y o₃ J := by
    refine ⟨m.2.2.1,?_⟩
    intro i V hV
    obtain ⟨t,ht⟩ := (gf.1.2 i (SetOperations.dom m.2.2.1 hV)).exists
    have dt := u.2 _ _ ((m.2.2.2 i t ht V).mp hV)
    have sh : Matches c 𝓡 E (c.shift (c.n 3)) r (c.p (c.p (c.p r x) f) i) :=
      shiftMore Z hc (shiftMore Z hc (shiftOne Z hc r x) f) i
    obtain ⟨H,hH,_⟩ := constantFamily Z hc (X := Y) (B := o₂) (r := c.p (c.p (c.p r x) f) i)
      (fun z _ => substValue Z hc s2 (shiftMore Z hc sh z) wt)
    have dom := substValue Z hc s1 (shiftMore Z hc (shiftOne Z hc (c.p r x) f) i) bx
    have fb := appAt Z hc dom hH (olderAt Z hc (newestAt Z hc _ _) i) (newestAt Z hc _ _) gf ht
    exact substValue Z hc s3 (matchCons Z hc (matchEmpty Z hc sh) fb) dt
  have dom := substValue Z hc s0 (shiftOne Z hc _ f) bx
  obtain ⟨Q,ev,qv⟩ := piAt Z hc D₀ dom byF
  refine pf.cons Z hc ev ((qv j).mpr ⟨byF.1,gj,?_⟩)
  intro i V y hV hy
  obtain ⟨t,ht⟩ := (gf.1.2 i (SetOperations.dom gj hy)).exists
  exact values i t V y ht ((m.2.2.2 i t ht V).mp hV) hy

theorem prepareTree (pt : Point c E 𝓡 one g r) (p : At c 𝓡 A r X)
    (q : FamilyAt c E 𝓡 r X B F) (wt : At c 𝓡 (binaryBinder c 2 A B) r W)
    (h : UniqueAt (TreeSet E c.nil o X F) W) (u : FamilyAt c E 𝓡 r W D T)
    (s0 : c.Accepted E (c.sub (c.shift (c.n 1)) B o₀))
    (s1 : c.Accepted E (c.sub (c.shift (c.n 2)) B o₁))
    (s2 : c.Accepted E (c.sub (c.shift (c.n 4)) (binaryBinder c 2 A B) o₂))
    (s3 : c.Accepted E (c.sub (c.repl (c.n 3) (c.p
      (c.join (c.join (binaryBinder c 4 o₁ o₂) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D o₃))
    (s4 : c.Accepted E (c.sub (c.shift (c.n 1)) (binaryBinder c 2 A B) o₄))
    (s5 : c.Accepted E (c.sub (c.shift (c.n 1)) o₄ o₅))
    (s6 : c.Accepted E (c.sub (c.shift (c.n 3)) A o₆))
    (s7 : c.Accepted E (c.sub (c.lifts 1 (c.shift (c.n 3))) B o₇))
    (s8 : c.Accepted E (c.sub (c.repl (c.n 3)
      (c.p (node c o₆ o₇ (c.v (c.n 2)) (c.v (c.n 1))) c.nil)) D o₈))
    (hd : Related c E 𝓡 one (c.p (binaryBinder c 0 o₀ o₃) (c.p (binaryBinder c 0 B o₅)
      (c.p A g))) d d' (c.someC o₈)) :
    ∃ S step, UniqueAt (TreeInputs c E F W T) S ∧ TreeStep c E F W T step ∧
      Multi c E 𝓡 r S (c.scope (c.scope (c.scope d))) step ∧
      Multi c E 𝓡 r S (c.scope (c.scope (c.scope d'))) step := by
  obtain ⟨S,dom,un⟩ := D₀.unique _ (.inr (.treeDomain h.1 u.1))
  have fits (x f j) (hx : E (c.p x (c.p f (c.p j c.nil))) S) :
      Point c E 𝓡 one (c.p (binaryBinder c 0 o₀ o₃) (c.p (binaryBinder c 0 B o₅)
        (c.p A g))) (c.p (c.p (c.p r x) f) j) := by
    obtain ⟨x',f',j',Y,⟨Y',v,gf,into⟩,gy,gj,b,e⟩ := (dom _).mp hx
    simp only [pairEq Z hc,and_true] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have eq := SetOperations.agree q.1 v gy
    subst Y'
    exact stepPoint Z hc D₀ pt p q wt u s0 s1 s2 s3 s4 s5 gy gf into gj b
  obtain ⟨step,k,k'⟩ : ∃ step, Multi c E 𝓡 r S (c.scope (c.scope (c.scope d))) step ∧
      Multi c E 𝓡 r S (c.scope (c.scope (c.scope d'))) step := by
    apply multiGraph Z hc
    intro l hl
    obtain ⟨x,f,j,_,_,_,_,_,rfl⟩ := (dom _).mp hl
    obtain ⟨y,b,b',_⟩ := hd.atPoint (fits x f j hl)
    exact ⟨y,(scopeAt Z hc).mpr ((scopeAt Z hc).mpr ((scopeAt Z hc).mpr b)),
      (scopeAt Z hc).mpr ((scopeAt Z hc).mpr ((scopeAt Z hc).mpr b'))⟩
  refine ⟨S,step,⟨dom,un⟩,⟨u.1,⟨S,dom,k.1⟩,?_⟩,k,k'⟩
  intro x f j t y V graft gv gy
  have hx := SetOperations.dom k.1 gy
  have sh : Matches c 𝓡 E (c.shift (c.n 3)) r (c.p (c.p (c.p r x) f) j) :=
    shiftMore Z hc (shiftMore Z hc (shiftOne Z hc r x) f) j
  have st := supAt Z hc D₀ (substValue Z hc s6 sh p) (q.subst Z hc s7 sh) h
    (olderAt Z hc (olderAt Z hc (newestAt Z hc _ _) f) j)
    (olderAt Z hc (newestAt Z hc _ _) j) graft
  have w := u.2 t V gv
  have res := substValue Z hc s8 (matchCons Z hc (matchEmpty Z hc sh) st) w
  obtain ⟨z,b,_,hz⟩ := hd.term Z hc (fits x f j hx) res
  have byStep := (scopeAt Z hc).mp ((scopeAt Z hc).mp ((scopeAt Z hc).mp (k.2 _ _ gy)))
  exact (rt.laws).2.2.1 _ _ _ _ _ _ b byStep ▸ hz

theorem form_treeRec : Cases.form_treeRec c E 𝓡 one := by
  intro g G A B D d w o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ out A' B' D' d' w' ctx
    s0 s1 s2 s3 s4 s5 s6 s7 s8 so hA hB hD hd hw r hr
  have pt := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,p',_⟩ := hA.atPoint pt
  obtain ⟨F,q,q'⟩ := families Z hc pt p hB
  obtain ⟨W,v,un⟩ := D₀.unique _ (.inl (.trees q.1))
  have h : UniqueAt (TreeSet E c.nil o X F) W := ⟨v,un⟩
  have wt := binderValue Z hc 2 (TreeSet E c.nil o) rfl p q.1 q.2 h
  obtain ⟨T,u,u'⟩ := families Z hc pt wt hD
  obtain ⟨S,step,dom,b,k,k'⟩ := prepareTree Z hc D₀ pt p q wt h u s0 s1 s2 s3 s4 s5 s6 s7 s8 hd
  obtain ⟨x,l,l',hx⟩ := hw.term Z hc pt wt
  obtain ⟨y,ans,_⟩ := D₀.unique _ (.inr (.tree v b hx))
  have tmp := ans
  obtain ⟨I,t,gy,_⟩ := tmp
  obtain ⟨Y,m,w⟩ := u.value Z hc hx
  exact termResult Z hc (treeRecAt Z hc D₀ ⟨p,q,u,k⟩ h dom b l hx ans)
    (treeRecAt Z hc D₀ ⟨p',q',u',k'⟩ h dom b l' hx ans)
    (substOne Z hc so l w) (t.2.2 _ _ _ m gy)
end TreeStep

section GraftLaw
variable {s r δ d d' S step F W T : M}
theorem Multi.three (dom : TreeInputs c E F W T S) (h : Matches c 𝓡 E s r δ)
    (sub : c.Accepted E (c.sub (c.lifts 3 s) d d'))
    (k : Multi c E 𝓡 r S (c.scope (c.scope (c.scope d))) step) :
    Multi c E 𝓡 δ S (c.scope (c.scope (c.scope d'))) step := by
  refine ⟨k.1,?_⟩
  intro l z hz
  obtain ⟨x,f,j,_,_,_,_,_,rfl⟩ := (dom _).mp (SetOperations.dom k.1 hz)
  have b := (scopeAt Z hc).mp ((scopeAt Z hc).mp ((scopeAt Z hc).mp (k.2 _ _ hz)))
  exact (scopeAt Z hc).mpr ((scopeAt Z hc).mpr ((scopeAt Z hc).mpr
    (substValue Z hc sub (liftMatch Z hc j (liftMatch Z hc f (liftMatch Z hc x h))) b)))

theorem substThree {x y z b f l out : M}
    (h : c.Accepted E (c.sub (c.repl c.nil (c.seq [l,f,a])) d out))
    (p : At c 𝓡 a r x) (q : At c 𝓡 f r y) (u : At c 𝓡 l r z)
    (w : At c 𝓡 d (c.p (c.p (c.p r x) y) z) b) : At c 𝓡 out r b :=
  substValue Z hc h (matchCons Z hc (matchCons Z hc
    (matchCons Z hc (matchEmpty Z hc (shiftBase Z hc (.inl rfl))) p) q) u) w

omit hc in
private theorem compValue {f I j i y : M} (comp : isComposite E f I j)
    (k : graphValue E j i y) : ∃ t, graphValue E f i t ∧ graphValue E I t y := by
  obtain ⟨z,hz,p⟩ := k
  obtain ⟨i',t,y',b,w,q⟩ := (comp _).mp hz
  obtain ⟨rfl,rfl⟩ := SetOperations.coords Z p q
  exact ⟨t,b,w⟩

include D₀ in
set_option maxHeartbeats 1500000 in
theorem law_atSup : Cases.law_atSup c E 𝓡 one := by
  intro g G A B D d a f o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ C C' W' f' J A' B' D' d' out res ctx
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 hA hB hD hd ha hf r hr
  have pt := Point.ofMem Z hc ctx hr
  obtain ⟨X,p,_,_⟩ := hA.atPoint pt
  obtain ⟨F,q,_⟩ := families Z hc pt p hB
  obtain ⟨W,v,un⟩ := D₀.unique _ (.inl (.trees q.1))
  have h : UniqueAt (TreeSet E c.nil o X F) W := ⟨v,un⟩
  have wt := binderValue Z hc 2 (TreeSet E c.nil o) rfl p q.1 q.2 h
  obtain ⟨T,u,_⟩ := families Z hc pt wt hD
  obtain ⟨S,step,dom,b,k,_⟩ := prepareTree Z hc D₀ pt p q wt h u s0 s1 s2 s3 s4 s5 s6 s7 s8 hd
  obtain ⟨x,ax,_,hx⟩ := ha.term Z hc pt p
  obtain ⟨Y,y,gy,cy,fy,_,gf,into⟩ := branchValues Z hc D₀ pt q s9 s4 wt ax hx hf
  obtain ⟨t,graft,_⟩ := D₀.unique _ (.inr (.node v (a := x) (f := y) ⟨Y,gy,gf,into⟩))
  have st := supAt Z hc D₀ p q h ax fy graft
  obtain ⟨z,⟨I,term,gz,law⟩,_⟩ := D₀.unique _ (.inr (.tree v b graft.2.1))
  obtain ⟨j,comp,stepVal⟩ := law x y t z graft gz
  obtain ⟨x',y',j',Y',_,gy',gj,_,eq⟩ := (dom.1 _).mp (SetOperations.dom k.1 stepVal)
  simp only [pairEq Z hc,and_true] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have e := SetOperations.agree q.1 gy gy'
  subst Y'
  let app := c.join (c.join (binaryBinder c 4 C' W') f') (c.v (c.n 0))
  have ap (i w : M) (hw : graphValue E y i w) : At c 𝓡 app (c.p r i) w := by
    have si : Matches c 𝓡 E (c.shift (c.n 1)) r (c.p r i) := shiftOne Z hc r i
    obtain ⟨K,m,_⟩ := constantFamily Z hc (X := Y) (r := c.p r i) (B := W')
      (fun l _ => substValue Z hc s11 (shiftMore Z hc si l) wt)
    exact appAt Z hc (substValue Z hc s10 si cy) m (substValue Z hc s12 si fy)
      (newestAt Z hc _ _) gf hw
  obtain ⟨K,m⟩ := familyOfTotal Z hc (X := Y) (r := r) (B := J) (U := U) (o := o) (one := one)
    (fun i hi => by
      obtain ⟨w,hw⟩ := (gf.1.2 i hi).exists
      obtain ⟨V,_,dv⟩ := u.value Z hc (into i w hw)
      exact ⟨V,substValue Z hc s13 (matchCons Z hc (matchEmpty Z hc (shiftOne Z hc r i))
        (ap i w hw)) dv⟩)
  have recBody : FamilyAt c E 𝓡 r Y (recTree c A' B' D' d' app) j := by
    refine ⟨gj,?_⟩
    intro i l gl
    obtain ⟨w,hw,hl⟩ := compValue Z comp gl
    have si : Matches c 𝓡 E (c.shift (c.n 1)) r (c.p r i) := shiftOne Z hc r i
    exact treeRecAt Z hc D₀ ⟨substValue Z hc s14 si p,q.subst Z hc s15 si,
      u.subst Z hc s16 si,Multi.three Z hc dom.1 si s17 k⟩ h dom b (ap i w hw) (into i w hw)
      ⟨I,term,hl,law⟩
  have recLam := lamAt Z hc cy m recBody
  have stepAt := (scopeAt Z hc).mp ((scopeAt Z hc).mp ((scopeAt Z hc).mp (k.2 _ _ stepVal)))
  obtain ⟨V,gv,dv⟩ := u.value Z hc graft.2.1
  exact termResult Z hc (treeRecAt Z hc D₀ ⟨p,q,u,k⟩ h dom b st graft.2.1 ⟨I,term,gz,law⟩)
    (substThree Z hc s18 ax fy recLam stepAt) (substOne Z hc s19 st dv)
    (term.2.2 _ _ _ gv gz)
end GraftLaw

include D₀ in
theorem constructorRules : ConstructorRules c E 𝓡 one := by
  constructor
  · exact formationCases Z hc
      (form_pi Z hc D₀) (form_sigma Z hc D₀) (form_tree Z hc D₀)
      (form_lam Z hc D₀) (form_app Z hc D₀) (form_pair Z hc D₀)
      (form_fst Z hc D₀) (form_snd Z hc D₀) (form_ident Z hc D₀)
      (form_refl Z hc D₀) (form_based Z hc D₀) (form_void Z hc)
      (form_unit Z hc) (form_nat Z hc) (form_univ Z hc)
      (form_star Z hc D₀) (form_plus Z hc D₀) (form_left Z hc D₀)
      (form_right Z hc D₀) (form_zero Z hc D₀) (form_succ Z hc D₀)
      (form_abort Z hc) (form_unitRec Z hc D₀) (form_cases Z hc D₀)
      (form_natRec Z hc D₀) (form_el Z hc) (form_cVoid Z hc D₀)
      (form_cUnit Z hc D₀) (form_cNat Z hc D₀) (form_cPlus Z hc D₀)
      (form_cPi Z hc D₀) (form_cSigma Z hc D₀) (form_cTree Z hc D₀)
      (form_cId Z hc D₀) (form_sup Z hc D₀) (form_treeRec Z hc D₀)
  · exact computationCases Z hc
      (law_beta Z hc) (law_eta Z hc D₀) (law_first Z hc)
      (law_second Z hc) (law_pairEta Z hc D₀) (law_basedRefl Z hc)
      (law_atStar Z hc) (law_left Z hc D₀) (law_right Z hc D₀)
      (law_atZero Z hc D₀) (law_atSucc Z hc D₀) (law_atSup Z hc D₀)
      (law_cVoid Z hc D₀) (law_cUnit Z hc D₀) (law_cNat Z hc D₀)
      (law_cPlus Z hc D₀) (law_cPi Z hc D₀) (law_cSigma Z hc D₀)
      (law_cTree Z hc D₀) (law_cId Z hc D₀)

omit rt in
theorem extensionConsistency (data : Universe c E U one o) (env : M)
    (henv : c.Accepted E (c.ok env)) : Consistent c E env := by
  obtain ⟨H,_,laws,calls⟩ := TCalls.evaluator E Z c hc U one o env henv
  let inst : Runtime c E U one o := ⟨H,laws⟩
  intro t h
  have sound := soundInEnvironment Z hc (fun _ => data.unit) calls (constructorRules Z hc data) _ h
  obtain ⟨X,q,l⟩ := sound.2.1 _ _ _ rfl
  exact noSection Z hc data.unit q l

omit Z hc in
theorem soundness : expected.{u} := by
  intro M _ E Z choice α s i hi c hc
  obtain ⟨U,one,o,rank,tr,unit,omega,_,small,unique,_⟩ := defined E Z choice s i hi c hc
  have data : Universe c E U one o := ⟨unit,omega,small,unique⟩
  let inst : Runtime c E U one o := ⟨heads c E U one o,concrete E Z c hc U one o⟩
  have h := baseSoundness Z hc (constructorRules Z hc data)
  obtain ⟨graphs,cons⟩ := consequences Z hc unit h
  exact ⟨U,one,o,rank,tr,unit,omega,⟨h,graphs⟩,cons,extensionConsistency Z hc data⟩

omit Z hc in
theorem internalBase : baseExpected.{u} := by
  intro M _ E Z choice α s i hi c hc
  obtain ⟨U,one,o,rank,tr,unit,omega,judgments,cons,_⟩ := soundness E Z choice s i hi c hc
  exact ⟨U,one,o,rank,tr,unit,omega,judgments,cons⟩

end PC2D1.FND04.C04_07.Internal

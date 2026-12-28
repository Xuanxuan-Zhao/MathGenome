import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import Batteries.Tactic.OpenPrivate

universe u w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth
open Specs.JointFoundations.FND02.Decisions
open Specs.JointFoundations.FND02 (forcingConclusion extensionFacts atomicEquivalence)
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private pairUp useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
namespace DecisionProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {N : Names.Codes} {φ ψ : TupleForm 3}
local notation "sat" => @Formula.Realize L _ (interpret E) _

private def posF (P R o : α) : Form α :=
  ((exist (mem v0 (↑₁ P)) ⊓ ball R (productEntry (↑₁ P) (↑₁ P) v0) ⊓
    ball P (Core.eval (↑₁ R) v0 v0) ⊓
    ball P (ball (↑₁ P) (ball (↑₂ P) ((Core.eval (↑₃ R) v2 v1).imp
      ((Core.eval (↑₃ R) v1 v0).imp (Core.eval (↑₃ R) v2 v0)))))) ⊓
    ball P (ball (↑₁ P) ((Core.eval (↑₂ R) v1 v0).imp
      ((Core.eval (↑₂ R) v0 v1).imp (Core.eq v1 v0))))) ⊓
  (mem o P ⊓ ball P (Core.eval (↑₁ R) v0 (↑₁ o)))

private theorem prodReal (a b z : α) (s : α → A) :
    sat (productEntry a b z) s ↔ ∃ x, E x (s a) ∧ ∃ y, E y (s b) ∧ kuratowski E x y (s z) :=
  (graphFormulas E s a b z).2.2.2.1

private theorem posReal (P R o : α) (s : α → A) :
    sat (posF P R o) s ↔ isForcing E (s P) (s R) (s o) := by
  let _ := interpret E
  simp only [posF,Core.ball,existClause,univClause,Formula.realize_imp,Formula.realize_inf,
    prodReal,memReal,eqReal,realEval,Option.elim,isForcing,isPoset,isPreorder,greatest,stronger,
    and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr
    ⟨fun h r q p hr hq hp => h r hr q hq p hp,fun h r hr q hq p hp => h r q p hr hq hp⟩
    (and_congr_left' ⟨fun h p q hp hq => h p hp q hq,fun h p hp q hq => h p q hp hq⟩))))

private def atF (t : TupleForm 6) (P R p f a b : α) : Form α :=
  Formula.relabel ![P,R,p,f,a,b] t

private def CodesFor (C : Atomic.Codes) (φ : TupleForm 3) (t : TupleForm 6) :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (P R p f a b : A),
    satisfies E t ![P,R,p,f,a,b] ↔ forced E C φ P R f a b p

private theorem code (C : Atomic.Codes) (φ : TupleForm 3) : ∃ t, CodesFor.{w} C φ t := by
  obtain ⟨t,h⟩ := forcingFormula.{w} C (parse φ) (0 : Fin 6) 1 2 ⊤ ![3,4,5] Fin.elim0
  refine ⟨t,?_⟩
  intro A _ E P R p f a b
  let _ := interpret E
  let v := ![P,R,p,f,a,b]
  have k := h E v
  have e : v ∘ (![3,4,5] : Fin 3 → Fin 6) = ![f,a,b] := by funext i; fin_cases i <;> rfl
  have d : {x | satisfies E (⊤ : Form (Option (Fin 6))) (fun i => i.elim x v)} = Set.univ := by
    ext; simp [Core.satisfies]
  rw [d,e,Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → Fin 6)) (Fin.elim0 : Fin 0 → A)] at k
  exact k

variable {t l : TupleForm 6}
private theorem atReal (h : CodesFor.{w} C φ t) (P R p f a b : α) (s : α → A) :
    sat (atF t P R p f a b) s ↔ forced E C φ (s P) (s R) (s f) (s a) (s b) (s p) := by
  let _ := interpret E
  unfold atF
  rw [Formula.realize_relabel,← h]
  change Formula.Realize t _ ↔ Formula.Realize t ![s P,s R,s p,s f,s a,s b]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private def decFml (N : Names.Codes) (l : TupleForm 6) (P R o f cx r y : α) :=
  exist (useOne N.checkF (↑₁ o) (↑₁ y) v0 ⊓ atF l (↑₁ P) (↑₁ R) (↑₁ r) (↑₁ f) (↑₁ cx) v0)

private def outF (N : Names.Codes) (l : TupleForm 6) (P R o p f b cx : α) :=
  ball P ((Core.eval (↑₁ R) v0 (↑₁ p)).imp (bex (↑₁ P) (Core.eval (↑₂ R) v0 v1 ⊓
    bex (↑₂ b) (decFml N l (↑₃ P) (↑₃ R) (↑₃ o) (↑₃ f) (↑₃ cx) v1 v0)))) ⊓
  ball P ((Core.eval (↑₁ R) v0 (↑₁ p)).imp (ball (↑₁ P) ((Core.eval (↑₂ R) v0 (↑₂ p)).imp
    (univ (univ ((decFml N l (↑₄ P) (↑₄ R) (↑₄ o) (↑₄ f) (↑₄ cx) v3 v1).imp
      ((decFml N l (↑₄ P) (↑₄ R) (↑₄ o) (↑₄ f) (↑₄ cx) v2 v0).imp
        ((Core.eq v1 v0).not.imp (bex (↑₄ P) (Core.eval (some (↑₄ R)) v0 (some v3) ⊓
          Core.eval (some (↑₄ R)) v0 v3)).not))))))))

private theorem outReal (h : CodesFor.{w} C ψ l) (P R o p f b cx : α) (s : α → A) :
    sat (outF N l P R o p f b cx) s ↔ decisions E (s P) (s R) (s p) (s b)
      (fun r y => ∃ cy, check E N (s o) y cy ∧ forced E C ψ (s P) (s R) (s f) (s cx) cy r) := by
  let _ := interpret E
  simp only [outF,decFml,Core.ball,Core.bex,existClause,univClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,oneReal,atReal h,
    Option.elim,decisions,Atomic.denseAt,incompatible,compatible,stronger,check,ne_eq]

open private nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

private def testF (N : Names.Codes) (t l : TupleForm 6) (P R o p f a b x ca cb cx : α) :=
  (posF P R o ⊓ mem p P ⊓ app nameCode Fin.elim0 P f ⊓ mem x a ⊓
    useOne N.checkF o a ca ⊓ useOne N.checkF o b cb ⊓ useOne N.checkF o x cx ⊓
    atF t P R p f ca cb).imp (outF N l P R o p f b cx)

private def testProp (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ ψ : TupleForm 3) (P R o p f a b x ca cb cx : A) :=
  isForcing E P R o → E p P → isName E P f → E x a → check E N o a ca →
    check E N o b cb → check E N o x cx → forced E C φ P R f ca cb p →
    decisions E P R p b (fun r y => ∃ cy, check E N o y cy ∧ forced E C ψ P R f cx cy r)

private theorem testReal (h : CodesFor.{w} C φ t) (k : CodesFor.{w} C ψ l)
    (P R o p f a b x ca cb cx : α) (s : α → A) :
    sat (testF N t l P R o p f a b x ca cb cx) s ↔
    testProp E C N φ ψ (s P) (s R) (s o) (s p) (s f) (s a) (s b) (s x) (s ca) (s cb) (s cx) := by
  let _ := interpret E
  simp only [testF,Formula.realize_imp,Formula.realize_inf,posReal,memReal,nameAt,oneReal,
    atReal h,outReal k,testProp,check,and_imp]

private theorem liftRule (a : Supported.{u} fun M _ => Countable ↥M → rule (B M) C N φ ψ) :
    rule (A := ZFSet.{u}) Vmem C N φ ψ ∧ Supported.{u} fun M _ => rule (B M) C N φ ψ := by
  obtain ⟨S,hS,h⟩ := a
  obtain ⟨t,ht⟩ := code.{u+1} C φ
  obtain ⟨l,hl⟩ := code.{u+1} C ψ
  let T := testF N t l (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10
  have fromTest {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
      (d : ∀ v, Core.truth E T v) : rule E C N φ ψ := by
    intro P R o p f a b x ca cb cx
    exact (testReal (E := E) (N := N) ht hl (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10
      ![P,R,o,p,f,a,b,x,ca,cb,cx]).mp (d _)
  have j := LocalTest.liftTest.{u} S T (by
    intro M g v
    let _ := g.1
    exact (testReal (E := B M) (N := N) ht hl (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10 v).mpr
      (h M g.2.1 g.2.2.2.1 g.2.2.1 _ _ _ _ _ _ _ _ _ _ _))
  exact ⟨fromTest Vmem (j.2 fun σ hs => by
    have k := ambient.{u} σ (hS hs)
    unfold Core.satisfies at k
    unfold Core.truth
    exact (show ∀ s : Empty → ZFSet.{u}, Core.truth Vmem σ s from fun s => by
      unfold Core.truth
      convert k using 1) _),
    S,hS,fun M _ tr H => fromTest (B M) (j.1 M tr H)⟩

private def Sem (φ ψ : TupleForm 3) :=
  ∀ (W : ZFSet.{u}), transSet Vmem W → ∀ f a b x : ↥W, (B W) x a →
    Core.truth (B W) φ ![f,a,b] →
    ∃ y : ↥W, (B W) y b ∧ Core.truth (B W) ψ ![f,x,y] ∧
      ∀ z, Core.truth (B W) ψ ![f,x,z] → z = y

private theorem mapSem : Sem.{u} mapping valueAt := by
  intro W tr f a b x hx h
  let _ : Nonempty ↥W := ⟨x⟩
  obtain ⟨g,r⟩ := (graphFormulas (B W) ![f,a,b] 1 2 0).2.2.2.2.2.2.2.2.mp h
  obtain ⟨y,hy,hu⟩ := g.1.2 x hx
  have v (z : ↥W) := (graphFormulas (B W) ![f,x,z] 0 1 2).2.1
  refine ⟨y,?_,(v y).mpr hy,fun z hz => hu z ((v z).mp hz)⟩
  obtain ⟨d,hd,k⟩ := hy
  obtain ⟨i,_,j,hj,l⟩ := r d hd
  have e := ((pairEquality Vmem ambient _ _ _ _ _ _ (pairUp tr l) (pairUp tr k)).mp rfl).2
  exact (show j = y from Subtype.ext e) ▸ hj

private theorem memSem : Sem.{u} belongs equals := by
  intro W tr f a b x hx h
  exact ⟨f,h,rfl,fun z hz => Eq.symm (show f = z from hz)⟩

private structure Base (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  m : laws (B M) N
  ab : absolute Vmem N M
  ex : extensionFacts N M
  cl : ∀ P R, Atomic.clauses (B M) C P R
  law : Laws C M
  atom : atomicEquivalence C M

variable {M : ZFSet.{u}} [Nonempty ↥M]
private theorem absName (d : Base C N M) (P x : ↥M) :
    isName (B M) P x ↔ name Vmem N P.val x.val :=
  (d.m.1 P x).symm.trans (d.ab.1 P x)

private theorem localRule (l : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (d : Base C N M) (m : Sem.{u} φ ψ)
    (hφ : Ready C M (parse φ)) (hψ : Ready C M (parse ψ)) [Countable ↥M] :
    rule (B M) C N φ ψ := by
  intro P R o p f a b x ca cb cx pos hp nf hx ha hb hc H
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have fn := (absName d P f).mp nf
  let D := fun r y : ↥M => ∃ cy, check (B M) N o y cy ∧ forced (B M) C ψ P R f cx cy r
  have test (G : ZFSet.{u}) (gen : isGeneric Vmem M P.val R.val G) (pg : p.val ∈ G) :
      ∃ y : ↥M, (B M) y b ∧ (∃ r : ↥M, r.val ∈ G ∧ D r y) ∧
        ∀ z r : ↥M, r.val ∈ G → D r z → z = y := by
    obtain ⟨W,ext,tw,sub,_⟩ := d.ex _ _ o.val G P.property R.property po gen.1
    let j : ↥M → ↥W := fun i => ⟨i.val,sub i.property⟩
    obtain ⟨u,vu,_⟩ := (l.2.2.2.2.1 G).1 f.val
    let w : ↥W := ⟨u,(ext u).mpr ⟨_,f.property,fn,vu⟩⟩
    have truthF (t : TupleForm 3) (dt : Ready C M (parse t)) (i k ci ck : ↥M)
        (hi : check (B M) N o i ci) (hk : check (B M) N o k ck) :
        Core.truth (B W) t ![w,j i,j k] ↔
        ∃ r : ↥M, r.val ∈ G ∧ forced (B M) C t P R f ci ck r := by
      refine (parseCorrect (B W) t ![w,j i,j k] Fin.elim0).symm.trans
        (truthTree tr d.law d.atom l P R o.val G W po gen (absName d P) ext
          ![f,ci,ck] ![w,j i,j k] ?_ (parse t) dt Fin.elim0 Fin.elim0 (fun z => Fin.elim0 z))
      have chk (v cv : ↥M) (h : check (B M) N o v cv) :=
        And.intro (ev.1 _ _ po.2.1 _ _ ((d.ab.2.1 o v cv).mp h))
          ((ev.2.2.1 _ _ _ G po gen.1).1 _ _ ((d.ab.2.1 o v cv).mp h))
      intro z
      fin_cases z
      · exact ⟨fn,vu⟩
      · exact chk i ci hi
      · exact chk k ck hk
    obtain ⟨y,hy,ky,uniq⟩ := m W tw w (j a) (j b) (j x) hx
      ((truthF φ hφ a b ca cb ha hb).mpr ⟨p,pg,H⟩)
    let v : ↥M := ⟨y.val,tr _ b.property _ hy⟩
    obtain ⟨cv,hv,_⟩ := (d.m.2.2.1 o).1 v
    obtain ⟨r,rg,k⟩ := (truthF ψ hψ x v cx cv hc hv).mp ky
    refine ⟨v,hy,⟨r,rg,cv,hv,k⟩,?_⟩
    rintro z s sg ⟨cz,hz,kz⟩
    exact Subtype.ext (congrArg (fun a : ↥W => a.val)
      (uniq (j z) ((truthF ψ hψ x z cx cz hc hz).mpr ⟨s,sg,kz⟩)))
  constructor
  · intro q hq qp
    obtain ⟨G,g,qg⟩ := genericThrough M _ _ o.val q.val P.property po hq
    have fil := (transfer tr P R o.val G po g).2.1
    obtain ⟨y,hy,⟨r,rg,cy,hcy,k⟩,_⟩ := test G g (fil.2.2.1 q qg p hp qp)
    obtain ⟨s,sg,sq,sr⟩ := fil.2.2.2 q qg r rg
    exact ⟨s,fil.1 s sg,sq,y,hy,cy,hcy,(d.law P R o.val po ![f,cx,cy] (parse ψ) Fin.elim0).1
      r s (fil.1 r rg) (fil.1 s sg) sr k⟩
  · rintro q hq qp r hr _ y z dy dz ne ⟨s,hs,sq,sr⟩
    obtain ⟨G,g,sg⟩ := genericThrough M _ _ o.val s.val P.property po hs
    have up := (transfer tr P R o.val G po g).2.1.2.2.1
    have qg := up s sg q hq sq
    obtain ⟨_,_,_,k⟩ := test G g (up q qg p hp qp)
    exact ne ((k y q qg dy).trans (k z r (up s sg r hr sr) dz).symm)

private theorem bothRules (l : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (base : Supported.{u} fun M _ => Base C N M) (m : Sem.{u} φ ψ) :
    rule (A := ZFSet.{u}) Vmem C N φ ψ ∧ Supported.{u} fun M _ => rule (B M) C N φ ψ := by
  apply liftRule
  apply weaken (join base (join (readySupport C (parse φ)) (readySupport C (parse ψ))))
  rintro M _ tr ⟨d,h,k⟩ _
  exact localRule l ev tr d m h k

private theorem genericSupport (l : laws (M := ZFSet.{u}) Vmem N)
    (base : Supported.{u} fun M _ => Base C N M) (φ : Form α) :
    ∃ f : Form (Specs.JointFoundations.FND02.Params α),
      Supported.{u} fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M := by
  obtain ⟨f,hf⟩ := formulaCode.{u} C φ
  refine ⟨f,weaken (join base (readySupport C (parse φ))) ?_⟩
  rintro M _ tr ⟨d,k⟩
  refine ⟨d.ex,?_⟩
  intro P R o po v nv
  have h := fun G g => truthFormula tr d.law d.atom l d.ex P R o G po g (absName d P) v nv φ k
  have goodF := d.law P R o po v (parse φ) Fin.elim0
  refine ⟨fun p => hf M P R p v,goodF,h,?_⟩
  intro count
  exact allGenerics tr P R o po _ goodF _ h

end DecisionProof
open DecisionProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem ordinalDecisions : ordinalDecisions_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨s,z,k⟩ := atomicTruth.{u} C cl
  have atS : Supported.{u} fun M _ => atomicEquivalence C M :=
    ⟨s,z,fun M _ tr => (k M tr).2⟩
  obtain ⟨N,t,hn⟩ := names.{u+1}
  have ns := sentence.{u} t (fun E H =>
    (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  have base : Supported.{u} fun M _ => Base C N M := by
    apply weaken (join ns (join (lawSupport C cl) atS))
    rintro M _ tr ⟨h,⟨a,b⟩,c⟩
    have m := ((hn _).1.mp h).1
    have d := ab M tr h
    exact ⟨m,d,buildExtension l ev M tr m d,a,b,c⟩
  obtain ⟨am,sm⟩ := bothRules l ev base mapSem
  obtain ⟨ae,se⟩ := bothRules l ev base memSem
  refine ⟨C,N,⟨l,cl Vmem ambient,am,ae⟩,?_,fun φ => genericSupport l base φ⟩
  apply weaken (join base (join sm se))
  rintro M _ _ ⟨d,m,e⟩
  exact ⟨⟨d.m,d.cl,m,e⟩,d.ab⟩

end JointFoundations.FND02

namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Specs.JointFoundations.FND02.Decisions

/-- Eliminate the unused arguments of the membership rule, including when b is empty. -/
theorem decideMember {A : Type w} [Nonempty A] {E : A → A → Prop}
    {C : Atomic.Codes} {N : Names.Codes} (h : result E C N)
    {P R o p f b cb : A} (po : isForcing E P R o) (hp : E p P) (nf : isName E P f)
    (hb : check E N o b cb) (hm : Atomic.test E C.member P R f cb p) :
    decisions E P R p b (fun r y => ∃ cy, check E N o y cy ∧ Atomic.test E C.equal P R f cy r) := by
  obtain ⟨ca,ha,_⟩ := (h.1.2.2.1 o).1 P
  obtain ⟨cx,hx,_⟩ := (h.1.2.2.1 o).1 o
  exact h.2.2.2 P R o p f P b o ca cb cx po hp nf po.2.1 ha hb hx hm

end JointFoundations.FND02

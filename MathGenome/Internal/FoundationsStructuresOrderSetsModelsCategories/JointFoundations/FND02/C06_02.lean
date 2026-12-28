import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.Atomic Core.ForcingSyntax
open ExtensionProof TruthProof SyntaxProof NameProof AtomicProof
open private ambient consequence buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private transfer graphIff supp suppReal monoS monoM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private witnesses defines guardSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
namespace FormulaTruth
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
abbrev Property := ∀ (M : ZFSet.{u}) [Nonempty ↥M], Prop

def Supported (Q : Property.{u}) :=
  ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ Core.ZF ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, Core.satisfies (B M) σ default) → Q M

theorem join {Q T : Property.{u}} (a : Supported Q) (b : Supported T) :
    Supported fun M _inst => Q M ∧ T M := by
  classical
  obtain ⟨s,h,k⟩ := a
  obtain ⟨t,j,l⟩ := b
  refine ⟨s ∪ t,fun σ hs => (Finset.mem_union.mp hs).elim (@h σ) (@j σ),?_⟩
  exact fun M _ tr H => ⟨k M tr fun σ hs => H σ (Finset.mem_union_left _ hs),
    l M tr fun σ ht => H σ (Finset.mem_union_right _ ht)⟩

theorem weaken {Q T : Property.{u}} (a : Supported Q)
    (h : ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → Q M → T M) : Supported T := by
  obtain ⟨s,hz,k⟩ := a
  exact ⟨s,hz,fun M _ tr H => h M tr (k M tr H)⟩

theorem sentence (s : L.Sentence) (h : ∀ {A : Type (u+1)} [Nonempty A]
    (E : A → A → Prop), modelsZF E → Core.satisfies E s default) :
    Supported.{u} fun M _inst => Core.satisfies (B M) s default := by
  obtain ⟨S,hz,k⟩ := finite_consequence Core.ZF s (consequence s h)
  refine ⟨S,hz,?_⟩
  intro M _ _ H
  let _ := interpret (B M)
  let _ : ↥M ⊨ (S : L.Theory) := Theory.Model.mk fun σ hσ => H σ hσ
  exact entailsAt (S : L.Theory) s (default : Empty → ↥M) k

variable {α β : Type} {n : ℕ}

-- Restrict to the free variables before selecting a single Separation instance.
theorem cutSupport (f : Form (Option β)) :
    Supported.{u} fun M _inst => ∀ (P : ↥M) (s : β → ↥M) (F : ↥M → Prop),
      (∀ p, Core.satisfies (B M) f (fun i => i.elim p s) ↔ F p) → represented (B M) P F := by
  classical
  let e := Fintype.equivFin (↥f.freeVarFinset)
  let g := fun i : ↥f.freeVarFinset => i.val.map (fun _ => e i)
  let a := f.restrictFreeVar g
  apply weaken (sentence.{u} (Core.separation a) (fun E H =>
    H _ (.inl (.inr ⟨_,a,rfl⟩))))
  intro M _ _ h P s F hf
  let _ := interpret (B M)
  let v := fun j => (e.symm j).val.elim P s
  obtain ⟨d,hd⟩ := (separationSemantics _ a).mp h P v
  refine ⟨d,fun p => (hd p).trans (and_congr_right' (Iff.trans ?_ (hf p)))⟩
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  simp only [g,v]
  cases h : i.val <;> simp [Option.elim,h]

variable {A : Type w} {E : A → A → Prop} {P R : A} {G : Set A}

def Decided (E : A → A → Prop) (P R : A) (F : A → Prop) :=
  represented E P (fun p => F p ∨ negative E P R F p)

theorem meet (o : isPreorder E P R) (g : genericOver E P R G) {F : A → Prop}
    (d : Decided E P R F) : ∃ p ∈ G, F p ∨ negative E P R F p := by
  obtain ⟨D,h⟩ := d
  obtain ⟨p,pg,pd⟩ := g.2 D ⟨fun p hp => ((h p).mp hp).1,by
    intro p hp
    by_cases k : ∃ q, E q P ∧ stronger E R q p ∧ F q
    · obtain ⟨q,hq,qp,f⟩ := k
      exact ⟨q,(h q).mpr ⟨hq,.inl f⟩,qp⟩
    exact ⟨p,(h p).mpr ⟨hp,.inr fun q hq qp f => k ⟨q,hq,qp,f⟩⟩,o.2.2.1 p hp⟩⟩
  exact ⟨p,pg,((h p).mp pd).2⟩

theorem decisionSupport (f : Form (Option β)) (a b : β) :
    Supported.{u} fun M _inst => ∀ (s : β → ↥M) (F : ↥M → Prop),
      (∀ p, Core.satisfies (B M) f (fun i => i.elim p s) ↔ F p) →
        Decided (B M) (s a) (s b) F := by
  let t := f ⊔ (Core.bex (some a) (Core.eval (some (some b)) none (some none) ⊓
    Formula.relabel (Option.map some) f)).not
  apply weaken (cutSupport.{u} t)
  intro M _ _ h s F hf
  let _ := interpret (B M)
  apply h (s a) s
  intro p
  simp only [t,Core.satisfies,Formula.realize_sup,Formula.realize_not,Core.bex,
    existClause,Formula.realize_inf,memReal,realEval,Formula.realize_relabel,Option.elim]
  apply or_congr (hf p)
  simp only [not_exists,not_and,negative]
  refine forall_congr' fun q => imp_congr_right fun _ => imp_congr_right fun _ =>
    not_congr (Iff.trans ?_ (hf q))
  unfold Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

variable (C : Atomic.Codes)
abbrev Args (α : Type) (n : ℕ) := Option (Option (α ⊕ Fin n))
def env (P R : A) (v : α → A) (b : Fin n → A) : Args α n → A :=
  fun i => i.elim P (fun j => j.elim R (Sum.elim v b))

def F (E : A → A → Prop) [Nonempty A] (P R : A) (v : α → A)
    (t : Tree α n) (b : Fin n → A) := forces E C P R Set.univ v t b

def W (E : A → A → Prop) [Nonempty A] (P R : A) (v : α → A)
    (t : Tree α (n+1)) (b : Fin n → A) (p : A) :=
  ∃ x, isName E P x ∧ x ∈ (Set.univ : Set A) ∧ F C E P R v t (Fin.snoc b x) p

private theorem topGuard [Nonempty A] (s : β → A) :
    guardSet E ⊤ s = Set.univ := by
  let _ := interpret E
  ext x
  simp [guardSet,Core.satisfies]

theorem decF (t : Tree α n) :
    Supported.{u} fun M _inst => ∀ P R v b, Decided (B M) P R (F C (B M) P R v t b) := by
  obtain ⟨f,hf⟩ := defines.{u+1} C t (β := Option (Args α n)) (some none)
    (some (some none)) none ⊤ (fun i => some (some (some (.inl i))))
      (fun i => some (some (some (.inr i))))
  apply weaken (decisionSupport.{u} f none (some none))
  intro M _ _ h P R v b
  apply h (env P R v b)
  intro p
  let s : Option (Args α n) → ↥M := fun i => i.elim p (env P R v b)
  have k := hf (B M) s
  rw [topGuard] at k
  exact k

theorem decWit (t : Tree α (n+1)) :
    Supported.{u} fun M _inst => ∀ P R v b, Decided (B M) P R (W C (B M) P R v t b) := by
  obtain ⟨f,hf⟩ := witnesses (defines.{u+1} C t) (β := Option (Args α n)) (some none)
    (some (some none)) none ⊤ (fun i => some (some (some (.inl i))))
      (fun i => some (some (some (.inr i))))
  apply weaken (decisionSupport.{u} f none (some none))
  intro M _ _ h P R v b
  apply h (env P R v b)
  intro p
  let s : Option (Args α n) → ↥M := fun i => i.elim p (env P R v b)
  have k := hf (B M) s
  rw [topGuard] at k
  exact k

open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
theorem testSupport (T : Test) : Supported.{u} fun M _inst =>
    ∀ P R x y, represented (B M) P (test (B M) T P R x y) := by
  let a : Fin 5 → Option (Fin 4) := ![some 0,some 1,some 2,some 3,none]
  apply weaken (cutSupport.{u} (Formula.relabel a T))
  intro M _ _ h P R x y
  apply h P ![P,R,x,y]
  intro p
  exact atomAt (E := B M) T (some 0) (some 1) (some 2) (some 3) none
    (fun i : Option (Fin 4) => i.elim p ![P,R,x,y])

variable {M : ZFSet.{u}} [Nonempty ↥M]
omit [Nonempty ↥M] in
theorem preorder (tr : transSet Vmem M) (P R : ↥M) (o : ZFSet.{u})
    (pos : isForcing Vmem P.val R.val o) : isPreorder (B M) P R := by
  have h := pos.1.1
  have up (p q : ↥M) := (graphIff tr R p q).mp
  have down (p q : ↥M) := (graphIff tr R p q).mpr
  refine ⟨⟨⟨o,tr _ P.property _ pos.2.1⟩,pos.2.1⟩,?_,
    fun p hp => down p p (h.2.2.1 _ hp),fun r q p hr hq hp rq qp =>
      down r p (h.2.2.2 _ _ _ hr hq hp (up r q rq) (up q p qp))⟩
  intro z hz
  obtain ⟨q,hq,p,hp,k⟩ := h.2.1 z.val hz
  obtain ⟨qm,pm,j⟩ := pairDown tr (z := z) k
  exact ⟨⟨q,qm⟩,hq,⟨p,pm⟩,hp,j⟩

def Laws (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ (P R : ↥M) (o : ZFSet.{u}), isForcing Vmem P.val R.val o →
    ∀ {α : Type} {n : ℕ} (v : α → ↥M) (t : Tree α n) (b : Fin n → ↥M),
      good (B M) P R (F C (B M) P R v t b)

-- Recover regularity from the atomic clauses using only transitivity, the
-- ambient pair theorem, and the two instances representing the atomic tests.
theorem lawSupport (hc : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
    modelsZF E → ∀ P R, clauses E C P R) :
    Supported.{u} fun M _inst => (∀ P R, clauses (B M) C P R) ∧ Laws C M := by
  have a := sentence.{u} (supp C) (fun E H => (suppReal C).mpr fun P R =>
    ⟨hc E H P R,conditionSet H _ P R,conditionSet H _ P R⟩)
  apply weaken (join a (join (testSupport C.member) (testSupport C.equal)))
  rintro M _ tr ⟨s,m,e⟩
  have c := (suppReal C).mp s
  refine ⟨fun P R => (c P R).1,?_⟩
  intro P R o pos α n v t b
  have h := preorder tr P R o pos
  have l := (c P R).1
  have trans := h.2.2.2
  have refl := h.2.2.1
  have rm : regular (B M) P R (test (B M) C.member P R) := by
    intro x y
    refine ⟨m P R x y, fun p q hp hq qp => monoM l ⟨refl,trans⟩ hp hq qp,fun p hp =>
      ⟨?_,fun k q hq qp => ⟨q,hq,refl q hq,monoM l ⟨refl,trans⟩ hp hq qp k⟩⟩⟩
    intro d
    apply (l.1 _ _ _).mpr
    intro q hq qp
    obtain ⟨r,hr,rq,k⟩ := d q hq qp
    obtain ⟨z,hz,zr,w⟩ := (l.1 _ _ _).mp k r hr (refl r hr)
    exact ⟨z,hz,trans _ _ _ hz hr hq zr rq,w⟩
  have rs (x y p : ↥M) (hp : (B M) p P)
      (d : denseAt (B M) P R (test (B M) C.inclusion P R x y) p) :
      test (B M) C.inclusion P R x y p := by
    apply (l.2.1 _ _ _).mpr
    intro a s k q hq qp qs
    have hs : (B M) s P := by
      obtain ⟨z,hz,kz⟩ := (graphIff tr R q s).mp qs
      obtain ⟨i,_,j,hj,kj⟩ := pos.1.1.2.1 z hz
      change s.val ∈ P.val
      exact ((pairEquality Vmem ambient i j q.val s.val z z kj kz).mp rfl).2 ▸ hj
    apply ((rm a y).2.2 q hq).mp
    intro r hr rq
    obtain ⟨z,hz,zr,kz⟩ := d r hr (trans _ _ _ hr hq hp rq qp)
    have zq := trans _ _ _ hz hr hq zr rq
    exact ⟨z,hz,zr,(l.2.1 _ _ _).mp kz a s k z hz (refl z hz)
      (trans _ _ _ hz hq hs zq qs)⟩
  refine forcingLaws (B M) P R h C rm ?_ Set.univ v t b
  intro x y
  have mon (p q : ↥M) (hp : (B M) p P) (hq : (B M) q P) (qp : stronger (B M) R q p)
      (k : test (B M) C.equal P R x y p) := by
    have j := (l.2.2 _ _ _ hp).mp k
    exact (l.2.2 x y q hq).mpr ⟨monoS l ⟨refl,trans⟩ hp hq qp j.1,
      monoS l ⟨refl,trans⟩ hp hq qp j.2⟩
  refine ⟨e P R x y,mon,fun p hp => ⟨?_,fun k q hq qp => ⟨q,hq,refl q hq,mon p q hp hq qp k⟩⟩⟩
  intro d
  refine (l.2.2 _ _ _ hp).mpr ⟨rs x y p hp ?_,rs y x p hp ?_⟩
  · intro q hq qp
    obtain ⟨r,hr,rq,k⟩ := d q hq qp
    exact ⟨r,hr,rq,((l.2.2 _ _ _ hr).mp k).1⟩
  · intro q hq qp
    obtain ⟨r,hr,rq,k⟩ := d q hq qp
    exact ⟨r,hr,rq,((l.2.2 _ _ _ hr).mp k).2⟩

-- At an existential, decide the existence of a forcing witness at the condition.
-- A negative decision is impossible in a filter meeting the density clause.
def Ready (M : ZFSet.{u}) [Nonempty ↥M] : ∀ {n}, Tree α n → Prop
  | _, .neg t => Ready M t ∧ ∀ P R v b, Decided (B M) P R (F C (B M) P R v t b)
  | _, .conj t r => Ready M t ∧ Ready M r
  | _, .ex t => Ready M t ∧ ∀ P R v b, Decided (B M) P R (W C (B M) P R v t b)
  | _, _ => True

theorem readySupport (t : Tree α n) : Supported.{u} fun M _ => Ready C M t := by
  induction t with
  | neg t ih => exact join ih (decF C t)
  | conj t r ih j => exact join ih j
  | ex t ih => exact join ih (decWit C t)
  | _ => exact ⟨∅,by simp,fun _ _ _ _ => trivial⟩

open Specs.JointFoundations.FND02 (atomicEquivalence extensionFacts inExtension inputs Params)
variable {C} {N : Names.Codes}

def Matches (N : Names.Codes) (P G : ZFSet.{u}) {U : ZFSet.{u}}
    (v : α → ↥M) (w : α → ↥U) :=
  ∀ i, name Vmem N P (v i).val ∧ val Vmem N G (v i).val (w i).val

theorem truthTree (tr : transSet Vmem M) (law : Laws C M)
    (atEq : atomicEquivalence C M) (l : laws (M := ZFSet.{u}) Vmem N)
    (P R : ↥M) (o G U : ZFSet.{u})
    (pos : isForcing Vmem P.val R.val o) (gen : isGeneric Vmem M P.val R.val G)
    (abs : ∀ x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (ext : ∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y)
    (v : α → ↥M) (w : α → ↥U) (vw : Matches N P.val G v w)
    (t : Tree α n) (d : Ready C M t)
    (b : Fin n → ↥M) (c : Fin n → ↥U) (bc : Matches N P.val G b c) :
    ForcingSyntax.truth (B U) w t c ↔ ∃ p : ↥M, p.val ∈ G ∧ F C (B M) P R v t b p := by
  have ord := preorder tr P R o pos
  have g := (transfer tr P R o G pos gen).2
  have dir := g.1.2.2.2
  have part := g.1.1
  have atom {k} (i j : α ⊕ Fin k) (a : Fin k → ↥M) (z : Fin k → ↥U)
      (h : Matches N P.val G a z) := by
    have m : Matches N P.val G (Sum.elim v a) (Sum.elim w z) := by
      rintro (x|x)
      · exact vw x
      · exact h x
    exact atEq N l P R o G pos gen (Sum.elim v a i) (Sum.elim v a j)
      (Sum.elim w z i).val (Sum.elim w z j).val (m i).1 (m j).1 (m i).2 (m j).2
  induction t with
  | bot =>
    exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j =>
    exact Subtype.ext_iff.trans (atom i j b c bc).2.2
  | member i j => exact (atom i j b c bc).1
  | neg t ih =>
    refine (not_congr (ih d.1 b c bc)).trans ?_
    constructor
    · intro h
      obtain ⟨p,pg,k⟩ := meet ord g (d.2 P R v b)
      exact ⟨p,pg,k.resolve_left fun f => h ⟨p,pg,f⟩⟩
    rintro ⟨p,pg,k⟩ ⟨q,qg,f⟩
    obtain ⟨r,rg,rp,rq⟩ := dir p pg q qg
    exact k r (part r rg) rp ((law P R o pos v t b).1 q r (part q qg) (part r rg) rq f)
  | conj t r it ir =>
    refine (and_congr (it d.1 b c bc) (ir d.2 b c bc)).trans ?_
    constructor
    · rintro ⟨⟨p,pg,f⟩,q,qg,k⟩
      obtain ⟨z,zg,zp,zq⟩ := dir p pg q qg
      exact ⟨z,zg,(law P R o pos v t b).1 p z (part p pg) (part z zg) zp f,
        (law P R o pos v r b).1 q z (part q qg) (part z zg) zq k⟩
    rintro ⟨p,pg,f⟩
    exact ⟨⟨p,pg,f.1⟩,p,pg,f.2⟩
  | @ex n t ih =>
    have step (x : ↥M) (y : ↥U) (nx : name Vmem N P.val x.val)
        (vy : val Vmem N G x.val y.val) :=
      ih d.1 (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bc i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,xm,nx,vy⟩ := (ext _).mp y.property
      let a : ↥M := ⟨x,xm⟩
      obtain ⟨p,pg,k⟩ := (step a y nx vy).mp h
      refine ⟨p,pg,?_⟩
      intro q hq qp
      exact ⟨q,hq,ord.2.2.1 q hq,a,(abs a).mpr nx,Set.mem_univ _,
        (law P R o pos v t (Fin.snoc b a)).1 p q (part p pg) hq qp k⟩
    rintro ⟨p,pg,h⟩
    obtain ⟨q,qg,k⟩ := meet ord g (d.2 P R v b)
    obtain ⟨r,rg,rp,rq⟩ := dir p pg q qg
    obtain ⟨z,hz,zr,f⟩ := h r (part r rg) rp
    obtain ⟨x,hx,_,fx⟩ := k.resolve_right fun no =>
      no z hz (ord.2.2.2 z r q hz (part r rg) (part q qg) zr rq) f
    have nx := (abs x).mp hx
    obtain ⟨y,vy,_⟩ := (l.2.2.2.2.1 G).1 x.val
    let a : ↥U := ⟨y,(ext y).mpr ⟨_,x.property,nx,vy⟩⟩
    exact ⟨a,(step x a nx vy).mpr ⟨q,qg,fx⟩⟩

theorem truthFormula (tr : transSet Vmem M) (law : Laws C M)
    (atEq : atomicEquivalence C M) (l : laws (M := ZFSet.{u}) Vmem N)
    (ex : extensionFacts N M) (P R : ↥M) (o G : ZFSet.{u})
    (pos : isForcing Vmem P.val R.val o) (gen : isGeneric Vmem M P.val R.val G)
    (abs : ∀ x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (v : α → ↥M) (nv : ∀ i, name Vmem N P.val (v i).val)
    (φ : Form α) (d : Ready C M (parse φ)) :
    inExtension N M P.val G v φ ↔
      ∃ p : ↥M, p.val ∈ G ∧ F C (B M) P R v (parse φ) Fin.elim0 p := by
  have equiv (U : ZFSet.{u})
      (h : ∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y)
      (w : α → ↥U) (hw : ∀ i, val Vmem N G (v i).val (w i).val) :=
    (parseCorrect (B U) φ w Fin.elim0).symm.trans
      (truthTree tr law atEq l P R o G U pos gen abs h v w (fun i => ⟨nv i,hw i⟩)
        (parse φ) d Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
  constructor
  · rintro ⟨U,h,w,hw,k⟩
    exact (equiv U h w hw).mp k
  intro k
  obtain ⟨U,h,_⟩ := ex _ _ o G P.property R.property pos gen.1
  have totalV := (l.2.2.2.2.1 G).1
  have ev (i : α) : ∃ y : ↥U, val Vmem N G (v i).val y.val := by
    obtain ⟨y,hy,_⟩ := totalV (v i).val
    exact ⟨⟨y,(h y).mpr ⟨_,(v i).property,nv i,hy⟩⟩,hy⟩
  choose w hw using ev
  exact ⟨U,h,w,hw,(equiv U h w hw).mpr k⟩

omit [Nonempty ↥M] in
theorem allGenerics [Countable ↥M] (tr : transSet Vmem M)
    (P R : ↥M) (o : ZFSet.{u}) (pos : isForcing Vmem P.val R.val o)
    (D : ↥M → Prop) (h : good (B M) P R D)
    (T : ZFSet.{u} → Prop) (e : ∀ G, isGeneric Vmem M P.val R.val G →
      (T G ↔ ∃ p : ↥M, p.val ∈ G ∧ D p)) (p : ↥M) (hp : (B M) p P) :
    D p ↔ ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → T G := by
  refine ⟨fun d G g pg => (e G g).mpr ⟨p,pg,d⟩,fun k => (h.2.1 p hp).mp ?_⟩
  intro q hq qp
  obtain ⟨G,g,qg⟩ := genericThrough M _ _ o q.val P.property pos hq
  have f := (transfer tr P R o G pos g).2.1
  obtain ⟨r,rg,d⟩ := (e G g).mp (k G g (f.2.2.1 q qg p hp qp))
  obtain ⟨z,zg,zq,zr⟩ := f.2.2.2 q qg r rg
  exact ⟨z,f.1 z zg,zq,h.1 r z (f.1 r rg) (f.1 z zg) zr d⟩

theorem formulaCode (C : Atomic.Codes) (φ : Form α) :
    ∃ f : Form (Params α), ∀ (M : ZFSet.{u}) [Nonempty ↥M] (P R p : ↥M) (v : α → ↥M),
      Core.satisfies (B M) f (inputs P R p v) ↔ F C (B M) P R v (parse φ) Fin.elim0 p := by
  obtain ⟨f,h⟩ := defines.{u+1} C (parse φ) (β := Params α)
    (some none) (some (some none)) none ⊤ (fun i => some (some (some i))) Fin.elim0
  refine ⟨f,?_⟩
  intro M _ P R p v
  have k := h (B M) (inputs P R p v)
  rw [topGuard,Subsingleton.elim (inputs P R p v ∘ (Fin.elim0 : Fin 0 → Params α))
    (Fin.elim0 : Fin 0 → ↥M)] at k
  exact k

end FormulaTruth
open FormulaTruth
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem forcingTheorem : Specs.JointFoundations.FND02.forcingTheorem_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨a,az,ak⟩ := atomicTruth.{u} C cl
  have atS : Supported.{u} fun M _ => Specs.JointFoundations.FND02.atomicEquivalence C M :=
    ⟨a,az,fun M _ tr => (ak M tr).2⟩
  obtain ⟨N,s,hn⟩ := names.{u+1}
  have ns := sentence.{u} s (fun E H =>
    (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  refine ⟨C,N,l,?_⟩
  intro α φ
  obtain ⟨f,hf⟩ := formulaCode.{u} C φ
  obtain ⟨S,sz,k⟩ := join ns (join atS (join (lawSupport C cl) (readySupport C (parse φ))))
  refine ⟨f,S,sz,?_⟩
  intro M _ tr
  apply (show ∀ {Q : Prop}, ((∀ σ ∈ S, Core.satisfies (inner Vmem M) σ default) → Q) →
    (modelsZF (inner Vmem M) → Q) ∧
    ((∀ σ ∈ S, Core.satisfies (inner Vmem M) σ default) → Q) from
      fun h => ⟨fun H => h fun σ hs => H σ (sz hs),h⟩)
  intro H
  obtain ⟨sm,atEq,⟨cla,law⟩,d⟩ := k M tr H
  have m := ((hn _).1.mp sm).1
  have abs := ab M tr sm
  have ex := buildExtension l ev M tr m abs
  have na (P x : ↥M) := (m.1 P x).symm.trans (abs.1 P x)
  refine ⟨cla,na,ex,?_⟩
  intro P R o pos v nv
  have truthG := fun G g => truthFormula tr law atEq l ex P R o G pos g (na P) v nv φ d
  have goodF := law P R o pos v (parse φ) Fin.elim0
  refine ⟨fun p => hf M P R p v,goodF,truthG,?_⟩
  intro count
  exact allGenerics tr P R o pos _ goodF _ truthG

end JointFoundations.FND02

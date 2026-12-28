import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LiftedSliceWitness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcedIterandMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LabelledSliceName
open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Forcing Core.Names Core.ForcingSyntax
open Specs.JointFoundations.FND02
open Specs.JointFoundations.FND02.MasterSuccessor
open Specs.JointFoundations.FND02.LabelledSliceName
open Specs.JointFoundations.FND02.ForcedIterandMaster
open Specs.JointFoundations.FND02.SmallNames
namespace SliceProof
open private LocalTest.hull LocalTest.collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
set_option maxHeartbeats 1200000

lemma levels {X : Type (u+1)} [Nonempty X] {E : X → X → Prop}
    {C : Atomic.Codes} {N : Names.Codes} (Z : modelsZF E)
    (ac : satisfies E choiceAx default) (wf : WellFounded E)
    (res : Decisions.result E C N) (loc : facts.{u} C N) : groundPre E C N := by
  apply SmallNamesProof.preorderGround Z ac wf res
  apply SmallNamesProof.groundOfForces Z ac res.1
  obtain ⟨φ,hφ⟩ := SmallNamesProof.testCode.{u+1} C N
  intro P R o k c d p
  let a := ![P,R,o,k,c,d,p]
  apply (hφ E a).mp
  let := interpret E
  obtain ⟨H,hc,hn,ha⟩ := LocalTest.hull a
  let r : H → H → Prop := fun x y => E x.val y.val
  have ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    apply (extensionalitySemantics r).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    exact Z _ ((memZF _).mpr (.inl rfl))
  obtain ⟨M,tr,e,he⟩ := LocalTest.collapse r (InvImage.wf (fun x : H => x.val) wf) ext
  let B := inner Vmem M
  letI : Nonempty ↥M := hn.map e
  let := interpret B
  let iso : H ≃[L] ↥M := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := fun R v => he (v (Fin.cast R.down.symm 0)) (v (Fin.cast R.down.symm 1)) }
  let j : ↥M → X := H.subtype ∘ e.symm
  have agr {β : Type} (ψ : Form β) (v : β → ↥M) :
      Core.truth B ψ v ↔ Core.truth E ψ (j ∘ v) :=
    (StrongHomClass.realize_formula iso.symm ψ (v := v)).symm.trans
      (H.subtype.map_formula ψ (e.symm ∘ v)).symm
  have down (σ : L.Sentence) (h : satisfies E σ default) : satisfies B σ default := by
    apply (agr σ default).mpr
    rw [Unique.eq_default (j ∘ (default : Empty → ↥M))]
    exact h
  have gr := (loc M tr (fun σ h => down σ (Z σ h)) (down _ ac)).2.2.1
  let b := fun i => e (⟨a i,ha i⟩ : H)
  have eq : j ∘ b = a := by funext i; change (e.symm (e (⟨a i,ha i⟩ : H))).val = _; rw [e.symm_apply_apply]
  rw [← eq,← agr]
  apply (hφ B b).mpr
  intro po reg sm chk lev _ hp
  obtain ⟨c',d',hc',hd',_,f⟩ := gr _ _ _ _ po reg sm
  have ec := (((loc M tr (fun σ h => down σ (Z σ h)) (down _ ac)).1.1.2.2.1 (b 2)).1
    (b 3)).unique hc' chk
  have ed := extSet (E := B) (fun σ h => down σ (Z σ h)) (fun x => (hd' x).trans (lev x).symm)
  rw [← ec,← ed]
  exact f _ hp

open Core.Hereditary Codes Codes.Grid
open HProof (Part ed)
local notation "s" x:max => some x
local notation "ss" x:max => some (some x)
local notation "sss" x:max => some (some (some x))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
variable {α β : Type} {A : Type w} [Nonempty A] {E : A → A → Prop}

def overF (U S d x a : α) : Form α :=
  bex U (Core.eval (s d) (s a) v0 ⊓ Core.eval (s S) (s x) v0)

def closureF (U S d D : α) : Form α :=
  Core.subset D U ⊓ ball U ((mem v0 (s D)).iff
    (exist (overF (ss U) (ss S) (ss d) v1 v0)))

def Over (E : A → A → Prop) (U S d x a : A) :=
  ∃ z, E z U ∧ graphValue E d a z ∧ graphValue E S x z

lemma overReal (U S d x a : α) (v : α → A) :
    satisfies E (overF U S d x a) v ↔ Over E (v U) (v S) (v d) (v x) (v a) := by
  let _ := interpret E
  simp only [Core.satisfies,overF,Core.bex,existClause,Formula.realize_inf,memReal,realEval,
    Option.elim,Over]

lemma closureReal (U S d D : α) (v : α → A) :
    satisfies E (closureF U S d D) v ↔
      Omega.incl E (v D) (v U) ∧ ∀ x, E x (v U) →
        (E x (v D) ↔ ∃ a, Over E (v U) (v S) (v d) x a) := by
  simp only [closureF,Core.subset,Core.ball,sat_inf,sat_all,sat_imp,Truth.sat_iff,
    memClause,sat_ex,overReal,Option.elim,Omega.incl]

lemma closureIn {k ω H U S d N : A} (D : HProof.Data E k ω)
    (lev : ∀ x, E x H ↔ HProof.good E k x) [Nonempty (Part E H)]
    (inc : Omega.incl E N H) (ref : LiftProof.Reflects E N H)
    (un : E U N) (sn : E S N) (dn : E d N) :
    ∃ B, E B N ∧ (∀ x, E x B ↔ E x U ∧ ∃ a, Over E U S d x a) ∧
      ∀ x, E x B → E x N → ∃ a, E a N ∧ Over E U S d x a := by
  let u : Part E H := ⟨U,inc _ un⟩
  let r : Part E H := ⟨S,inc _ sn⟩
  let f : Part E H := ⟨d,inc _ dn⟩
  have over (x a : Part E H) :
      Over (ed E H) u r f x a ↔ Over E U S d x.val a.val := by
    constructor
    · rintro ⟨z,hz,g,b⟩
      exact ⟨z.val,hz,(HProof.valueIff D lev f a z).mp g,(HProof.valueIff D lev r x z).mp b⟩
    rintro ⟨z,hz,g,b⟩
    let t : Part E H := ⟨z,HProof.tr D lev U u.property z hz⟩
    exact ⟨t,hz,(HProof.valueIff D lev f a t).mpr g,(HProof.valueIff D lev r x t).mpr b⟩
  have ex (x : Part E H) : (∃ a, Over (ed E H) u r f x a) ↔ ∃ a, Over E U S d x.val a := by
    constructor
    · rintro ⟨a,h⟩
      exact ⟨_,(over x a).mp h⟩
    rintro ⟨a,z,hz,g,b⟩
    let t : Part E H := ⟨a,(HProof.values D lev f.property g).1⟩
    exact ⟨t,(over x t).mpr ⟨z,hz,g,b⟩⟩
  obtain ⟨B,hB⟩ := cut D.z U (fun x => ∃ a, Over E U S d x a)
    (exist (overF (ss 0) (ss 1) (ss 2) v1 v0)) ![U,S,d] (by
      intro x
      simp only [Core.satisfies,existClause]
      exact exists_congr fun a => overReal _ _ _ _ _ _)
  let b : Part E H := ⟨B,LiftProof.subsetIn D lev u.property (fun x hx => ((hB x).mp hx).1)⟩
  obtain ⟨c,cn,hc⟩ := ref (closureF (s 0) (s 1) (s 2) none) ![u,r,f]
    (by intro i; fin_cases i; exact un; exact sn; exact dn) ⟨b,(closureReal _ _ _ _ _).mpr
      ⟨fun x hx => ((hB x.val).mp hx).1,fun x hx =>
        (hB x.val).trans ((and_iff_right hx).trans (ex x).symm)⟩⟩
  have ct : Omega.incl (ed E H) c u ∧ ∀ x, ed E H x u →
      (ed E H x c ↔ ∃ a, Over (ed E H) u r f x a) := (closureReal _ _ _ _ _).mp hc
  refine ⟨c.val,cn,?_,?_⟩
  · intro x
    constructor
    · intro h
      let t : Part E H := ⟨x,HProof.tr D lev _ c.property _ h⟩
      exact ⟨ct.1 t h,(ex t).mp ((ct.2 t (ct.1 t h)).mp h)⟩
    rintro ⟨hx,o⟩
    let t : Part E H := ⟨x,HProof.tr D lev _ u.property _ hx⟩
    exact (ct.2 t hx).mpr ((ex t).mpr o)
  intro x hx xn
  let t : Part E H := ⟨x,inc _ xn⟩
  obtain ⟨a,ha⟩ := (ct.2 t (ct.1 t hx)).mp hx
  obtain ⟨y,yn,hy⟩ := ref (overF (s 0) (s 1) (s 2) (s 3) none) ![u,r,f,t]
    (by intro i; fin_cases i; exact un; exact sn; exact dn; exact xn)
    ⟨a,(overReal _ _ _ _ _ _).mpr ha⟩
  exact ⟨y.val,yn,(over t y).mp ((overReal _ _ _ _ _ _).mp hy)⟩

def denseF (U S d : α) := ball U (exist (bex (ss U) (Core.eval (sss d) v1 v0 ⊓ Core.eval (sss S) v0 v2)))
def transF (U S : α) :=
  ball U (ball (s U) (ball (ss U)
    ((Core.eval (sss S) v0 v1).imp ((Core.eval (sss S) v1 v2).imp (Core.eval (sss S) v0 v2)))))
def answerF (U S d N y : α) :=
  bex N (bex (s U) (Core.eval (ss d) v1 v0 ⊓
    bex (ss U) (Core.eval (sss S) v0 (sss y) ⊓ Core.eval (sss S) v0 v1)))

lemma semantic (Z : modelsZF E) (ac : satisfies E choiceAx default) (K : SyntaxPrograms.{w})
    (U S d N y m k : A) (reg : satisfies E (regularUncountable 0) ![k])
    (el : satisfies E (LiftMaster.assertion K.val) ![N,k])
    (un : E U N) (sn : E S N) (dn : E d N)
    (ma : satisfies E (masterF 0 1 2 3) ![U,S,N,m])
    (yu : E y U) (ym : graphValue E S y m)
    (den : satisfies E (denseF 0 1 2) ![U,S,d])
    (rf : satisfies E (ball (0 : Fin 2) (Core.eval (s 1) v0 v0)) ![U,S])
    (tr : satisfies E (transF 0 1) ![U,S]) :
    satisfies E (answerF 0 1 2 3 4) ![U,S,d,N,y] := by
  obtain ⟨H,f,g,lh,hf,hg,he,ct⟩ := LiftProof.decode Z K N k el
  obtain ⟨ω,D,_⟩ := LiftProof.regularData Z ac reg
  obtain ⟨J,lev⟩ := HProof.level D
  have e : H = J := (HProof.levelReal D lev ![k,H] 0 1 rfl).mp lh
  subst J
  letI : Nonempty (Part E H) := by
    obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
    obtain ⟨T,t,r,_⟩ := K.property E Z o ho
    exact ⟨⟨U,((LiftProof.elemReal (D := T) (K := K.val) ⟨Z,ho,t,r⟩ _ _ _ _ _).mp he).1.2.2.1 _ un⟩⟩
  obtain ⟨inc,ref⟩ := LiftProof.reflectsOfModel D lev
    (show properModel E K U S k N from ⟨un,sn,ct,H,f,g,lh,hf,hg,he⟩)
  obtain ⟨B,bn,hB,pick⟩ := closureIn D lev inc ref un sn dn
  simp only [masterF,denseOpenF,predenseF,Core.subset,Core.ball,sat_inf,sat_imp,sat_all,
    sat_bex,memClause,sat_eval,Option.elim] at ma
  simp only [denseF,transF,Core.ball,sat_inf,sat_all,sat_imp,memClause,sat_ex,sat_bex,sat_eval,
    Option.elim] at den tr rf
  have hit := ma.2 B bn
  have low (x : A) (hx : E x U) : ∃ z, E z B ∧ graphValue E S z x := by
    obtain ⟨a,z,hz,gz,zx⟩ := den x hx
    exact ⟨z,(hB z).mpr ⟨hz,a,z,hz,gz,rf z hz⟩,zx⟩
  have op (x : A) (hx : E x B) (b : A) (hb : E b U) (bx : graphValue E S b x) : E b B := by
    obtain ⟨xu,a,z,hz,gz,xz⟩ := (hB x).mp hx
    exact (hB b).mpr ⟨hb,a,z,hz,gz,tr z hz x xu b hb bx xz⟩
  obtain ⟨x,hx,xn,h,hu,hy,hx'⟩ := hit ⟨⟨fun x h => ((hB x).mp h).1,low⟩,op⟩ y yu ym
  obtain ⟨a,an,z,zu,az,xz⟩ := pick x hx xn
  simp only [answerF,sat_bex,sat_inf,sat_eval,Option.elim]
  exact ⟨a,an,z,zu,az,h,hu,hy,tr z zu x ((hB x).mp hx).1 h hu hx' xz⟩
variable {C : Atomic.Codes} {P R p q x y z : A}
local notation "IN" => Atomic.test E C.member P R
local notation "EQ" => Atomic.test E C.equal P R
local notation "Nm" => isName E P
local notation "Down" => stronger E R
local notation "Frc" => forces E C P R Set.univ
local notation "Dense" => Atomic.denseAt E P R

def F (E : A → A → Prop) (C : Atomic.Codes) (P R : A) (v : α → A) (φ : Form α) :=
  forces E C P R Set.univ v (parse φ) Fin.elim0

local notation "Fr" => F E C P R
open BoundedFormula in
lemma bindF (v : α → A) (φ : Form (Option α)) (x : A) :
    Frc v (parse (Core.bind φ)) (Fin.snoc Fin.elim0 x) = Fr (fun i => i.elim x v) φ := by
  let g : Option α → α ⊕ Fin 1 := fun i => i.elim (.inr 0) Sum.inl
  have aux {n} (ψ : L.BoundedFormula (Option α) n) (b : Fin (1+n) → A) :
      Frc v (parse (ψ.relabel g)) b =
      Frc (Sum.elim v (b ∘ Fin.castAdd n) ∘ g) (parse ψ) (b ∘ Fin.natAdd 1) := by
    have term {k} (t : L.Term (Option α ⊕ Fin k)) (b : Fin (1+k) → A) :
        Sum.elim v b (slot (t.relabel (relabelAux g k))) =
        Sum.elim (Sum.elim v (b ∘ Fin.castAdd k) ∘ g) (b ∘ Fin.natAdd 1) (slot t) := by
      cases t with
      | var i => exact congrFun (sumElim_comp_relabelAux (g := g) (v := v) (xs := b)) i
      | func f => cases f
    induction ψ with
    | falsum => rfl
    | equal => funext p; simp only [relabel,mapTermRel,parse,forces,term]
    | rel => funext p; simp only [relabel,mapTermRel,parse,forces,term,id]
    | imp a b i j =>
      unfold relabel at *
      funext p
      simp only [mapTermRel,parse,forces,i,j]
    | all a i =>
      unfold relabel at *
      funext p
      simp [mapTermRel,parse,forces,negative,Atomic.denseAt,i]
  have e := aux φ (Fin.snoc (Fin.elim0 : Fin 0 → A) x)
  rw [Subsingleton.elim (Fin.snoc (Fin.elim0 : Fin 0 → A) x ∘ Fin.natAdd 1) Fin.elim0] at e
  have j : Sum.elim v (Fin.snoc (Fin.elim0 : Fin 0 → A) x ∘ Fin.castAdd 0) ∘ g =
      fun i : Option α => i.elim x v := by
    funext i
    cases i <;> rfl
  rw [j] at e
  exact e
namespace Logic
variable {n : ℕ} (dt : TwoStep.Data E C P R)
  {v : α → A} {b : Fin n → A}
def imp (x y : Tree α n) : Tree α n := .neg (.conj x (.neg y))
def both (x y : Tree α n) : Tree α n := imp (imp x (imp y .bot)) .bot
local notation "Fr" => forces E C P R Set.univ v
include dt

theorem implication (x y : Tree α n) (hp : E p P) :
    Fr (imp x y) b p ↔ ∀ q, E q P → stronger E R q p → Fr x b q → Fr y b q := by
  simp only [imp,forces,negative]
  constructor
  · intro h q hq qp hx
    apply ((dt.goodF v y b).2.1 q hq).mp
    intro r hr rq
    by_contra! bad
    exact h r hr (dt.tr hr hq hp rq qp) ⟨(dt.goodF v x b).1 q r hq hr rq hx,bad⟩
  · rintro h q hq qp ⟨hx,hy⟩
    exact hy q hq (dt.refl hq) (h q hq qp hx)

theorem conjunction (x y : Tree α n) (hp : E p P) :
    Fr (both x y) b p ↔ Fr x b p ∧ Fr y b p := by
  rw [both,implication dt _ _ hp]
  constructor
  · intro h
    constructor
    · apply ((dt.goodF v x b).2.1 p hp).mp
      intro q hq qp
      by_contra! bad
      exact h q hq qp ((implication dt _ _ hq).mpr fun r hr rq hx => (bad r hr rq hx).elim)
    apply ((dt.goodF v y b).2.1 p hp).mp
    intro q hq qp
    by_contra! bad
    exact h q hq qp ((implication dt _ _ hq).mpr fun r hr rq _ =>
      (implication dt _ _ hr).mpr fun l hl lr hy => (bad l hl (dt.tr hl hr hq lr rq) hy).elim)
  rintro ⟨hx,hy⟩ q hq qp g
  have e := (implication dt _ _ hq).mp g q hq (dt.refl hq) ((dt.goodF v x b).1 p q hp hq qp hx)
  exact (implication dt _ _ hq).mp e q hq (dt.refl hq) ((dt.goodF v y b).1 p q hp hq qp hy)

theorem specialize (x : Tree α (n+1)) (hp : E p P)
    (h : Fr (.neg (.ex (.neg x))) b p) (t : A) (nt : isName E P t) :
    Fr x (Fin.snoc b t) p := by
  apply ((dt.goodF v x (Fin.snoc b t)).2.1 p hp).mp
  intro q hq qp
  by_contra! bad
  rw [forces] at h
  apply h q hq qp
  rw [forces]
  intro r hr rq
  refine ⟨r,hr,dt.refl hr,t,nt,Set.mem_univ _,?_⟩
  rw [forces]
  exact fun l hl lr => bad l hl (dt.tr hl hr hq lr rq)

lemma allF (a : Tree α (n+1)) (hp : E p P) :
    Fr (.neg (.ex (.neg a))) b p ↔ ∀ t, Nm t → Fr a (Fin.snoc b t) p := by
  refine ⟨specialize dt a hp,?_⟩
  intro h q hq qp g
  obtain ⟨r,hr,rq,t,nt,_,neg⟩ := g q hq (dt.refl hq)
  exact neg r hr (dt.refl hr) ((dt.goodF v a _).1 p r hp hr (dt.tr hr hq hp rq qp) (h t nt))

lemma univF (v : α → A) (a : Form (Option α)) (hp : E p P) :
    F E C P R v (univ a) p ↔ ∀ t, Nm t → F E C P R (fun i => i.elim t v) a p := by
  refine (allF dt (v := v) (b := Fin.elim0) (parse (Core.bind a)) hp).trans ?_
  simp only [bindF]

lemma impF (v : α → A) (a c : Form α) (hp : E p P) :
    F E C P R v (a.imp c) p ↔ ∀ q, E q P → Down q p →
      F E C P R v a q → F E C P R v c q :=
  implication dt (v := v) (b := Fin.elim0) (parse a) (parse c) hp

lemma andF (v : α → A) (a c : Form α) (hp : E p P) :
    F E C P R v (a ⊓ c) p ↔ F E C P R v a p ∧ F E C P R v c p :=
  conjunction dt (v := v) (b := Fin.elim0) (parse a) (parse c) hp

lemma exF (v : α → A) (a : Form (Option α)) (hp : E p P) :
    F E C P R v (exist a) p ↔ Dense (fun q => ∃ t, Nm t ∧
      F E C P R (fun i => i.elim t v) a q) p := by
  change F E C P R v (univ a.not).not p ↔ _
  rw [show (univ a.not).not = (univ a.not).imp ⊥ from rfl,impF dt _ _ _ hp]
  constructor
  · intro h q hq qp
    by_contra! no
    apply h q hq qp
    apply (univF dt _ _ hq).mpr
    intro t nt
    apply (impF dt _ a ⊥ hq).mpr
    exact fun r hr rq => no r hr rq t nt
  intro h q hq qp g
  obtain ⟨r,hr,rq,t,nt,b⟩ := h q hq qp
  exact (impF dt _ a ⊥ hq).mp ((univF dt _ _ hq).mp g t nt) r hr rq b

def Alt (E : A → A → Prop) (C : Atomic.Codes) (P R a x y : A) :=
  negative E P R (fun q => negative E P R (Atomic.test E C.equal P R a x) q ∧
    negative E P R (Atomic.test E C.equal P R a y) q)

def Double (E : A → A → Prop) (C : Atomic.Codes) (P R x y z p : A) :=
  ∀ a, isName E P a → ∀ q, E q P → stronger E R q p →
    (Atomic.test E C.member P R a z q ↔ Alt E C P R a x y q)

lemma orF (v : α → A) (a x y : α) (hp : E p P) :
    F E C P R v (Core.eq a x ⊔ Core.eq a y) p ↔ Alt E C P R (v a) (v x) (v y) p := by
  change F E C P R v ((Core.eq a x).not.imp (Core.eq a y)) p ↔ _
  rw [impF dt _ _ _ hp]
  constructor
  · rintro h q hq qp ⟨nx,ny⟩
    exact ny q hq (dt.refl hq) (h q hq qp ((impF dt _ _ ⊥ hq).mpr nx))
  intro h q hq qp nx
  apply ((dt.V.2.2 (v a) (v y)).2.2 q hq).mp
  intro r hr rq
  by_contra! no
  exact h r hr (dt.tr hr hq hp rq qp)
    ⟨fun t ht tr => (impF dt _ (Core.eq a x) ⊥ hq).mp nx t ht (dt.tr ht hr hq tr rq),no⟩

lemma doubleF (v : α → A) (x y z : α) (hp : E p P) :
    F E C P R v (Core.unordered x y z) p ↔ Double E C P R (v x) (v y) (v z) p := by
  rw [Core.unordered,univF dt _ _ hp]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro nt
  rw [Formula.iff,BoundedFormula.iff,andF dt _ _ _ hp,impF dt _ _ _ hp,impF dt _ _ _ hp]
  constructor
  · rintro ⟨h,k⟩ q hq qp
    exact (Iff.intro (h q hq qp) (k q hq qp)).trans (orF dt _ _ _ _ hq)
  intro h
  exact ⟨fun q hq qp g => (orF dt _ _ _ _ hq).mpr ((h q hq qp).mp g),
    fun q hq qp g => (h q hq qp).mpr ((orF dt _ _ _ _ hq).mp g)⟩

open Core.TwoStep
lemma twoF (v : Fin 3 → A) (b : Fin n → A) (i j k : Fin n) (hp : E p P) :
    Frc v (two i j k) b p ↔ Double E C P R (b i) (b j) (b k) p := by
  let m : T (n+1) := .member (.inr (Fin.last n)) (.inr k.castSucc)
  let e : T (n+1) := .neg (.conj (.neg (.equal (.inr (Fin.last n)) (.inr i.castSucc)))
    (.neg (.equal (.inr (Fin.last n)) (.inr j.castSucc))))
  change Frc v (.neg (.ex (.neg (.conj (imp m e) (imp e m))))) b p ↔ _
  rw [allF dt _ hp]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro nt
  rw [forces,implication dt _ _ hp,implication dt _ _ hp]
  have em (q) : Frc v m (Fin.snoc b t) q = IN t (b k) q := by simp [m,forces]
  have ee (q) : Frc v e (Fin.snoc b t) q = Alt E C P R t (b i) (b j) q := by
    simp [e,forces,negative,Alt]
  simp only [em,ee]
  exact ⟨fun ⟨h,g⟩ q hq qp => ⟨h q hq qp,g q hq qp⟩,
    fun h => ⟨fun q hq qp => (h q hq qp).mp,fun q hq qp => (h q hq qp).mpr⟩⟩

omit dt in
lemma denseCongr {f g : A → Prop} (h : ∀ q, E q P → (f q ↔ g q)) :
    Dense f p ↔ Dense g p := by
  constructor
  · intro a q hq qp
    obtain ⟨r,hr,rq,b⟩ := a q hq qp
    exact ⟨r,hr,rq,(h r hr).mp b⟩
  intro a q hq qp
  obtain ⟨r,hr,rq,b⟩ := a q hq qp
  exact ⟨r,hr,rq,(h r hr).mpr b⟩

def Pa (E : A → A → Prop) (C : Atomic.Codes) (P R x y z p : A) :=
  Atomic.denseAt E P R (fun q => ∃ a, isName E P a ∧ Double E C P R x x a q ∧
    Atomic.denseAt E P R (fun r => ∃ b, isName E P b ∧ Double E C P R x y b r ∧
      Double E C P R a b z r) q) p
local notation "PairF" => Pa E C P R

lemma pairF (v : α → A) (x y z : α) (hp : E p P) :
    F E C P R v (Core.pair x y z) p ↔ PairF (v x) (v y) (v z) p := by
  rw [Core.pair,exF dt _ _ hp]
  apply denseCongr
  intro q hq
  apply exists_congr
  intro a
  rw [andF dt _ _ _ hq,doubleF dt _ _ _ _ hq,exF dt _ _ hq]
  refine and_congr_right' (and_congr_right' (denseCongr ?_))
  intro r hr
  apply exists_congr
  intro b
  rw [andF dt _ _ _ hr,doubleF dt _ _ _ _ hr,doubleF dt _ _ _ _ hr]
  rfl

lemma evalF (v : α → A) (f x y : α) (hp : E p P) :
    F E C P R v (Core.eval f x y) p ↔
      Dense (fun q => ∃ a, Nm a ∧ IN a (v f) q ∧ PairF (v x) (v y) a q) p := by
  rw [Core.eval,Core.bex,exF dt _ _ hp]
  apply denseCongr
  intro q hq
  apply exists_congr
  intro a
  rw [andF dt _ _ _ hq,pairF dt _ _ _ _ hq]
  rfl

lemma edgeF (v : α → A) (f x y : α) (U : A) (hp : E p P) :
    F E C P R v (Core.eval f x y) p ↔ TwoStep.below E C P R U (v f) (v x) (v y) p := by
  rw [evalF dt _ _ _ _ hp,TwoStep.below,TwoStep.edge,forces]
  apply denseCongr
  intro q hq
  apply exists_congr
  intro a
  simp only [forces,Set.mem_univ,true_and]
  refine and_congr_right' (and_congr_right' (denseCongr ?_))
  intro r hr
  apply exists_congr
  intro b
  rw [twoF dt _ _ _ _ _ hr]
  refine and_congr_right' (and_congr_right' (denseCongr ?_))
  intro t ht
  apply exists_congr
  intro c
  rw [twoF dt _ _ _ _ _ ht,twoF dt _ _ _ _ _ ht]
  rfl

lemma entry {b t : A} (hp : E p P) (ht : E t P) (pt : Down p t)
    (h : graphValue E b x t) : IN x b p := by
  apply (dt.V.1.1 _ _ _).mpr
  intro q hq qp
  exact ⟨q,hq,dt.refl hq,x,t,h,dt.tr hq hp ht qp pt,dt.selfEq hq _⟩

lemma doubleName {t : A} (top : greatest E P R t)
    (h : doubletonName E t x y z) (hp : E p P) : Double E C P R x y z p := by
  intro a na q hq qp
  constructor
  · intro m r hr rq bad
    obtain ⟨b,hb,br,u,w,⟨j,hj,g⟩,_,e⟩ := (dt.V.1.1 _ _ _).mp m r hr rq
    rcases (h j).mp hj with hx|hy
    · obtain ⟨rfl,_⟩ := (pairEquality _ dt.H _ _ _ _ _ _ g hx).mp rfl
      exact bad.1 b hb br e
    · obtain ⟨rfl,_⟩ := (pairEquality _ dt.H _ _ _ _ _ _ g hy).mp rfl
      exact bad.2 b hb br e
  intro alt
  apply ((dt.V.2.1 a z).2.2 q hq).mp
  intro r hr rq
  by_contra! no
  obtain ⟨i,hi,_⟩ := pairExists E dt.H x t
  obtain ⟨j,hj,_⟩ := pairExists E dt.H y t
  exact alt r hr rq ⟨fun b hb br e => no b hb br (dt.substMem hb (dt.symEq hb e)
    (entry dt hb top.1 (top.2 b hb) ⟨i,(h i).mpr (.inl hi),hi⟩)),
    fun b hb br e => no b hb br (dt.substMem hb (dt.symEq hb e)
    (entry dt hb top.1 (top.2 b hb) ⟨j,(h j).mpr (.inr hj),hj⟩))⟩

lemma pairNameF {t : A} {N : Names.Codes} (law : laws E N) (top : greatest E P R t)
    (nx : Nm x) (ny : Nm y) (h : pairName E t x y z) (hp : E p P) : Nm z ∧ PairF x y z p := by
  have nm {a b c} (ha : Nm a) (hb : Nm b) (f : doubletonName E t a b c) : Nm c := by
    apply (law.1 P _).mp
    apply (law.2.1 P _).mpr
    intro i hi
    rcases (f i).mp hi with g|g
    · exact ⟨a,(law.1 _ _).mpr ha,t,top.1,g⟩
    exact ⟨b,(law.1 _ _).mpr hb,t,top.1,g⟩
  obtain ⟨a,b,h1,h2,h3⟩ := h
  have ha := nm nx nx h1
  have hb := nm nx ny h2
  exact ⟨nm ha hb h3,fun q hq _ => ⟨q,hq,dt.refl hq,a,ha,doubleName dt top h1 hq,
    fun r hr _ => ⟨r,hr,dt.refl hr,b,hb,doubleName dt top h2 hr,doubleName dt top h3 hr⟩⟩⟩

lemma forceAllMem (v : α → A) (a : α) (φ : Form (Option α)) (hp : E p P)
    (h : ∀ x, Nm x → ∀ q, E q P → Down q p → IN x (v a) q →
      F E C P R (fun i => i.elim x v) φ q) : F E C P R v (ball a φ) p :=
  (univF dt _ _ hp).mpr fun x nx => (impF dt _ _ _ hp).mpr (h x nx)

lemma forceEx (v : α → A) (φ : Form (Option α)) (hp : E p P) (nx : Nm x)
    (h : F E C P R (fun i => i.elim x v) φ p) : F E C P R v (exist φ) p :=
  (exF dt _ _ hp).mpr fun q hq qp => ⟨q,hq,dt.refl hq,x,nx,
    (dt.goodF _ (parse φ) Fin.elim0).1 _ _ hp hq qp h⟩

lemma getEx (v : α → A) (φ : Form (Option α)) (hp : E p P)
    (h : F E C P R v (exist φ) p) :
    ∃ q, E q P ∧ Down q p ∧ ∃ x, Nm x ∧ F E C P R (fun i => i.elim x v) φ q :=
  (exF dt _ _ hp).mp h p hp (dt.refl hp)

lemma orderF {U S t : A} (fac : Factor E C P R U S t) (hp : E p P) :
    F E C P R ![U,S] (ball 0 (Core.eval (s 1) v0 v0)) p ∧
    F E C P R ![U,S] (transF 0 1) p := by
  constructor
  · apply forceAllMem dt _ _ _ hp
    intro a na q hq _ ma
    exact (edgeF dt _ _ _ _ U hq).mpr (fac.refl q a hq na ma)
  apply forceAllMem dt _ _ _ hp
  intro z nz q hq _ mz
  apply forceAllMem dt _ _ _ hq
  intro y ny r hr rq my
  apply forceAllMem dt _ _ _ hr
  intro x nx b hb br mx
  apply (impF dt _ _ _ hb).mpr
  intro c hc cb xy
  apply (impF dt _ _ _ hc).mpr
  intro a ha ac yz
  have ab := dt.tr ha hc hb ac cb
  have ar := dt.tr ha hb hr ab br
  exact (edgeF dt _ _ _ _ U ha).mpr (fac.trans a x y z ha nx ny nz
    (dt.down hb ha ab mx) (dt.down hr ha ar my) (dt.down hq ha (dt.tr ha hr hq ar rq) mz)
    (dt.lower hc ha ac ((edgeF dt _ _ _ _ U hc).mp xy)) ((edgeF dt _ _ _ _ U ha).mp yz))

end Logic

open Logic Core.TwoStep
open private NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "PairF" => Logic.Pa E C P R
variable {o t i U S W d k : A} {N : Names.Codes}
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma buildPair (Z : modelsZF E) (t x y : A) : ∃ d, pairName E t x y d := by
  have db (a b : A) : ∃ d, doubletonName E t a b d := by
    obtain ⟨i,hi,_⟩ := pairExists E Z a t
    obtain ⟨j,hj,_⟩ := pairExists E Z b t
    obtain ⟨d,hd⟩ := two Z i j
    refine ⟨d,fun z => (hd z).trans ?_⟩
    exact or_congr ⟨fun e => e.symm ▸ hi,fun h => (pairEquality E Z _ _ _ _ _ _ h hi).mpr ⟨rfl,rfl⟩⟩
      ⟨fun e => e.symm ▸ hj,fun h => (pairEquality E Z _ _ _ _ _ _ h hj).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨a,ha⟩ := db x x
  obtain ⟨b,hb⟩ := db x y
  obtain ⟨c,hc⟩ := db a b
  exact ⟨c,a,b,ha,hb,hc⟩


structure Labels (E : A → A → Prop) [Nonempty A] (C : Atomic.Codes) (N : Names.Codes)
    (P R t i W U S d : A) : Prop where
  law : laws E N
  top : greatest E P R t
  rel : labelledRelation E N t i W d
  data : ∀ x w z, E x W → isRestriction E x i w → graphValue E x i z →
    E w P ∧ isName E P z ∧ Atomic.test E C.member P R z U w
  den : ∀ p y, E p P → isName E P y → Atomic.test E C.member P R y U p →
    ∃ x w z, E x W ∧ isRestriction E x i w ∧ graphValue E x i z ∧
      stronger E R w p ∧ TwoStep.below E C P R U S z y w

lemma nameCheck (dt : TwoStep.Data E C P R) (law : laws E N)
    (top : greatest E P R t) (h : check E N t x y) : Nm y :=
  (law.1 P _).mp (NameProof.checkFacts dt.H law P t P top.1 top.1 x y h).1

lemma labelledDense (dt : TwoStep.Data E C P R) (lab : Labels E C N P R t i W U S d)
    (hp : E p P) : Fr ![U,S,d] (denseF 0 1 2) p := by
  unfold denseF
  apply forceAllMem dt _ _ _ hp
  intro y ny q hq qp my
  apply (exF dt _ _ hq).mpr
  intro r hr rq
  obtain ⟨x,w,z,xw,xr,xz,wr,zy⟩ := lab.den r y hr ny (dt.down hq hr rq my)
  obtain ⟨hw,nz,mz⟩ := lab.data x w z xw xr xz
  obtain ⟨c,hc,_⟩ := (lab.law.2.2.1 t).1 x
  have nc := nameCheck dt lab.law lab.top hc
  -- The relation definition characterizes entries but does not assert pair existence.
  obtain ⟨b,hb⟩ := buildPair dt.H t c z
  obtain ⟨nb,pb⟩ := pairNameF dt lab.law lab.top nc nz hb hw
  obtain ⟨j,hj,_⟩ := pairExists E dt.H b w
  have mb := entry dt hw hw (dt.refl hw) (show graphValue E d b w from
    ⟨j,(lab.rel j).mpr ⟨x,w,z,c,b,xw,xr,xz,hc,hb,hj⟩,hj⟩)
  refine ⟨w,hw,wr,c,nc,?_⟩
  apply forceEx dt _ _ hw nz
  apply (andF dt _ _ _ hw).mpr
  refine ⟨mz,(andF dt _ _ _ hw).mpr ⟨?_,(edgeF dt _ _ _ _ U hw).mpr zy⟩⟩
  apply forceEx dt _ _ hw nb
  exact (andF dt _ _ _ hw).mpr ⟨mb,(pairF dt _ _ _ _ hw).mpr pb⟩

section Transfer
variable {X : Type (u+1)} [Nonempty X] {B : X → X → Prop} {P R p : X}

def Bridge (B : X → X → Prop) (C : Atomic.Codes) (P R : X) :=
  ∀ {p}, B p P → ∀ {n} (v : Fin n → X), (∀ i, isName B P (v i)) →
    ∀ {m} (φ : TupleForm m) (j : Fin m → Fin n),
    (∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory_value B C P R p v (inner Vmem W) w →
        Core.satisfies (inner Vmem W) φ (w ∘ j)) →
    F B C P R (v ∘ j) φ p

lemma uniquePair (dt : TwoStep.Data B C P R) (run : Bridge B C P R) (hp : B p P)
    {a b c x y z : X} (na : isName B P a) (nb : isName B P b) (nc : isName B P c)
    (nx : isName B P x) (ny : isName B P y) (nz : isName B P z)
    (k : Pa B C P R a b c p) (g : Pa B C P R x y z p) (e : Atomic.test B C.equal P R c z p) :
    Atomic.test B C.equal P R a x p ∧ Atomic.test B C.equal P R b y p := by
  let v := ![a,b,c,x,y,z]
  have nv : ∀ i, isName B P (v i) := by
    intro i
    fin_cases i
    exact na
    exact nb
    exact nc
    exact nx
    exact ny
    exact nz
  let φ : TupleForm 4 := Core.eq 0 1 ⊓ Core.eq 2 3
  have h := run hp v nv φ ![0,3,1,4]
  apply (andF dt (v ∘ (![0,3,1,4] : Fin 4 → Fin 6)) (Core.eq 0 1) (Core.eq 2 3) hp).mp
  apply h
  intro M _ Z _ w hw
  have l := hw (Core.pair (0 : Fin 3) 1 2) ![0,1,2] ((pairF dt _ _ _ _ hp).mpr k)
  have r := hw (Core.pair (0 : Fin 3) 1 2) ![3,4,5] ((pairF dt _ _ _ _ hp).mpr g)
  have eq := hw (Core.eq (0 : Fin 2) 1) ![2,5] e
  rw [sat_pair] at l r
  rw [sat_eq] at eq
  unfold φ
  rw [sat_inf,sat_eq,sat_eq]
  exact (pairEquality _ Z _ _ _ _ _ _ l r).mp eq

end Transfer

lemma checkEq (dt : TwoStep.Data E C P R) (law : laws E N) (wf : WellFounded E)
    (ot : greatest E P R o) (tt : greatest E P R t) (x : A) :
    ∀ a b p, check E N o x a → check E N t x b → E p P → EQ a b p := by
  induction x using wf.induction with
  | h x ih =>
    intro a b p ha hb hp
    apply (dt.V.1.2.2 a b p hp).mpr
    constructor
    · apply (dt.V.1.2.1 _ _ _).mpr
      rintro c u ⟨j,hj,jc⟩ q hq _ _
      obtain ⟨y,hy,f,hf,kf⟩ := ((law.2.2.1 o).2 _ _ ha j).mp hj
      obtain ⟨rfl,_⟩ := (pairEquality _ dt.H _ _ _ _ _ _ jc kf).mp rfl
      obtain ⟨g,hg,_⟩ := (law.2.2.1 t).1 y
      obtain ⟨i,hi,_⟩ := pairExists E dt.H g t
      exact dt.substMem hq (dt.symEq hq (ih y hy _ _ q hf hg hq)) (entry dt hq tt.1 (tt.2 q hq)
        ⟨i,((law.2.2.1 t).2 _ _ hb i).mpr ⟨y,hy,g,hg,hi⟩,hi⟩)
    apply (dt.V.1.2.1 _ _ _).mpr
    rintro c u ⟨j,hj,jc⟩ q hq _ _
    obtain ⟨y,hy,f,hf,kf⟩ := ((law.2.2.1 t).2 _ _ hb j).mp hj
    obtain ⟨rfl,_⟩ := (pairEquality _ dt.H _ _ _ _ _ _ jc kf).mp rfl
    obtain ⟨g,hg,_⟩ := (law.2.2.1 o).1 y
    obtain ⟨i,hi,_⟩ := pairExists E dt.H g o
    exact dt.substMem hq (ih y hy _ _ q hg hf hq) (entry dt hq ot.1 (ot.2 q hq)
      ⟨i,((law.2.2.1 o).2 _ _ ha i).mpr ⟨y,hy,g,hg,hi⟩,hi⟩)

lemma answerExtract (dt : TwoStep.Data E C P R) {l : A} (hp : E p P)
    (ans : Fr ![U,S,d,l,y] (answerF 0 1 2 3 4) p) :
    ∃ q a z h, E q P ∧ Down q p ∧ Nm a ∧ IN a l q ∧ Nm z ∧ Nm h ∧ IN h U q ∧
      TwoStep.below E C P R U S h y q ∧ TwoStep.below E C P R U S h z q ∧
      Fr ![d,a,z] (Core.eval 0 1 2) q := by
  unfold answerF at ans
  obtain ⟨b,hb,bp,a,na,g⟩ := getEx dt _ _ hp ans
  obtain ⟨al,f⟩ := (andF dt _ _ _ hb).mp g
  obtain ⟨r,hr,rb,z,nz,k⟩ := getEx dt _ _ hb f
  obtain ⟨az,j⟩ := (andF dt _ _ _ hr).mp ((andF dt _ _ _ hr).mp k).2
  obtain ⟨q,hq,qr,h,nh,m⟩ := getEx dt _ _ hr j
  obtain ⟨mu,lw⟩ := (andF dt _ _ _ hq).mp m
  obtain ⟨hy,hz⟩ := (andF dt _ _ _ hq).mp lw
  have qb := dt.tr hq hr hb qr rb
  refine ⟨q,a,z,h,hq,dt.tr hq hb hp qb bp,na,dt.down hb hq qb al,nz,nh,mu,
    (edgeF dt _ _ _ _ U hq).mp hy,(edgeF dt _ _ _ _ U hq).mp hz,?_⟩
  apply (dt.goodF ![d,a,z] (parse (Core.eval 0 1 2)) Fin.elim0).1 r q hr hq qr
  exact (evalF dt _ _ _ _ hr).mpr ((evalF dt _ _ _ _ hr).mp az)

open private Mixing.Context Mixing.Context.mk Mixing.Context.compose from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
lemma eqTrans (dt : TwoStep.Data E C P R) (hp : E p P) (h : EQ x y p) (g : EQ y z p) :
    EQ x z p :=
  Mixing.Context.compose (Mixing.Context.mk dt.H ((choiceEquivalences E dt.H).2.2.mpr dt.ac) dt.ord dt.V)
    y x z p hp h g

section
variable {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
  {P R p U S d l y m k b o t i W : A}

lemma answerForce (dt : TwoStep.Data E C P R) (run : Bridge E C P R)
    (K : SyntaxPrograms.{u+1}) (hp : E p P)
    (nu : isName E P U) (ns : isName E P S) (nd : isName E P d)
    (nl : isName E P l) (ny : isName E P y) (nm : isName E P m)
    (nk : isName E P k) (nb : isName E P b)
    (reg : F E C P R ![k,b] SmallNames.assertion p)
    (el : F E C P R ![l,k] (LiftMaster.assertion K.val) p)
    (un : Atomic.test E C.member P R U l p) (sn : Atomic.test E C.member P R S l p)
    (dn : Atomic.test E C.member P R d l p)
    (ma : F E C P R ![U,S,l,m] (masterF 0 1 2 3) p)
    (yu : Atomic.test E C.member P R y U p) (ym : TwoStep.below E C P R U S y m p)
    (den : F E C P R ![U,S,d] (denseF 0 1 2) p)
    (rf : F E C P R ![U,S] (ball 0 (Core.eval (s 1) v0 v0)) p)
    (tr : F E C P R ![U,S] (transF 0 1) p) :
    F E C P R ![U,S,d,l,y] (answerF 0 1 2 3 4) p := by
  let v := ![U,S,d,l,y,m,k,b]
  have nv : ∀ i, isName E P (v i) := by
    intro i
    fin_cases i
    exact nu
    exact ns
    exact nd
    exact nl
    exact ny
    exact nm
    exact nk
    exact nb
  have r := run hp v nv (answerF (0 : Fin 5) 1 2 3 4) ![0,1,2,3,4]
  rw [show v ∘ (![0,1,2,3,4] : Fin 5 → Fin 8) = ![U,S,d,l,y] by
    funext i; fin_cases i <;> rfl] at r
  apply r
  intro M _ Z ac w hw
  have vec {n} (j : Fin n → Fin 8) {a : Fin n → A} (e : v ∘ j = a) (ψ : TupleForm n)
      (h : F E C P R a ψ p) := hw ψ j (e.symm ▸ h)
  have memW (i j : Fin 8) (h : Atomic.test E C.member P R (v i) (v j) p) :
      inner Vmem M (w i) (w j) :=
    (memClause _ _ 0 1).mp (hw (Core.mem (0 : Fin 2) 1) ![i,j] h)
  have rg := hw SmallNames.assertion (![6,7] : Fin 2 → Fin 8) (by
    rw [show v ∘ (![6,7] : Fin 2 → Fin 8) = ![k,b] by funext i; fin_cases i <;> rfl]
    exact reg)
  have le := (sat_eval _ _ _ _).mp (hw (Core.eval (0 : Fin 3) 1 2) ![1,4,5]
    ((edgeF dt _ _ _ _ U hp).mpr ym))
  have elw := vec ![3,6] (by funext i; fin_cases i <;> rfl) _ el
  have maw := vec ![0,1,3,5] (by funext i; fin_cases i <;> rfl) _ ma
  have denw := vec ![0,1,2] (by funext i; fin_cases i <;> rfl) _ den
  have rfw := vec ![0,1] (by funext i; fin_cases i <;> rfl) _ rf
  have trw := vec ![0,1] (by funext i; fin_cases i <;> rfl) _ tr
  rw [show w ∘ (![3,6] : Fin 2 → Fin 8) = ![w 3,w 6] by funext i; fin_cases i <;> rfl] at elw
  rw [show w ∘ (![0,1,3,5] : Fin 4 → Fin 8) = ![w 0,w 1,w 3,w 5] by funext i; fin_cases i <;> rfl] at maw
  rw [show w ∘ (![0,1,2] : Fin 3 → Fin 8) = ![w 0,w 1,w 2] by funext i; fin_cases i <;> rfl] at denw
  rw [show w ∘ (![0,1] : Fin 2 → Fin 8) = ![w 0,w 1] by funext i; fin_cases i <;> rfl] at rfw trw
  rw [show w ∘ (![0,1,2,3,4] : Fin 5 → Fin 8) = ![w 0,w 1,w 2,w 3,w 4] by funext i; fin_cases i <;> rfl]
  exact semantic Z ac K _ _ _ _ _ _ (w 6) ((SmallNamesProof.assertionReal _).mp rg).1 elw
    (memW 0 3 un) (memW 1 3 sn) (memW 2 3 dn) maw (memW 4 0 yu) le denw rfw trw

lemma labelExtract (dt : TwoStep.Data E C P R) (run : Bridge E C P R)
    (wf : WellFounded E) (top : greatest E P R o) (lab : Labels E C N P R t i W U S d)
    {a z h : A} (hp : E p P) (na : isName E P a) (nz : isName E P z)
    (hz : TwoStep.below E C P R U S h z p)
    (ev : F E C P R ![d,a,z] (Core.eval 0 1 2) p) :
    ∃ q c, E q P ∧ stronger E R q p ∧ check E N o W c ∧ Atomic.test E C.member P R a c q ∧
      Atomic.denseAt E P R (fun e => ∃ x w y, E x W ∧ decides E C N P R o a e x ∧
        isRestriction E x i w ∧ graphValue E x i y ∧ stronger E R e w ∧
        TwoStep.below E C P R U S h y e) q := by
  obtain ⟨r,hr,rp,b,nb,mb,pb⟩ := (evalF dt _ _ _ _ hp).mp ev p hp (dt.refl hp)
  obtain ⟨q,hq,qr,f,w,⟨j,hj,jf⟩,qw,eq⟩ := (dt.V.1.1 b d r).mp mb r hr (dt.refl hr)
  obtain ⟨x,w',y,c',g,xw,xr,xy,cx,pg,jg⟩ := (lab.rel j).mp hj
  obtain ⟨rfl,rfl⟩ := (pairEquality _ dt.H _ _ _ _ _ _ jf jg).mp rfl
  obtain ⟨hw,ny,_⟩ := lab.data _ _ _ xw xr xy
  have nc := nameCheck dt lab.law lab.top cx
  obtain ⟨nf,pf⟩ := pairNameF dt lab.law lab.top nc ny pg hq
  have pq : Pa E C P R a z b q := by
    intro u hu uq
    exact pb u hu (dt.tr hu hq hr uq qr)
  obtain ⟨ea,ez⟩ := uniquePair dt run hq na nz nb nc ny nf pq pf eq
  obtain ⟨s',cs,_⟩ := (lab.law.2.2.1 o).1 x
  have es := eqTrans dt hq ea (checkEq dt lab.law wf lab.top top x _ _ q cx cs hq)
  obtain ⟨c,cc,_⟩ := (lab.law.2.2.1 o).1 W
  obtain ⟨u,hu,_⟩ := pairExists E dt.H s' o
  have mc := entry dt hq top.1 (top.2 q hq) (show graphValue E c s' o from
    ⟨u,((lab.law.2.2.1 o).2 _ _ cc u).mpr ⟨x,xw,s',cs,hu⟩,hu⟩)
  have qp := dt.tr hq hr hp qr rp
  have hy := dt.substLE hq (dt.selfEq hq h) ez (dt.lower hp hq qp hz)
  refine ⟨q,c,hq,qp,cc,dt.substMem hq (dt.symEq hq es) mc,?_⟩
  intro e he eq'
  exact ⟨e,he,dt.refl he,x,w,y,xw,⟨s',cs,(dt.V.2.2 _ _).2.1 q e hq he eq' es⟩,xr,xy,
    dt.tr he hq hw eq' qw,dt.lower hq he eq' hy⟩

end

end SliceProof

open SliceProof
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
set_option maxHeartbeats 1500000

theorem liftedSliceWitness_conditional.{v}
    (pre : ForcedIterandMaster.preorder_type.{v})
    (label : LabelledSliceName.labelledSliceName_type.{v+1}) :
    LiftedSliceWitness.liftedSliceWitness_type.{v} := by
  intro C L X _ E K P R o k θ N i W U S t l r v m sup loc law Z ac wf res ord top
    reg high lev model size ni nw sw coords den fac un su sn smallS nl hr lift contains
    hv vr nm _ ma p y hp pv ny yu ym
  obtain ⟨j,d,tj,_,dn,sd,rel⟩ := label E C L K P R o k θ N i W Z ac wf res ord top
    reg high lev model size ni nw sw (by
      intro x hx
      obtain ⟨w,z,xr,hw,xz,fn,sz,_⟩ := coords x hx
      exact ⟨w,z,xr,hw,xz,fn,sz⟩)
  have lab : Labels E C L P R j i W U S d := by
    refine ⟨res.1,tj,rel,?_,den⟩
    intro x w z hx xw xz
    obtain ⟨w',z',xr,hw,_,fn,sz,mz⟩ := coords x hx
    obtain rfl := extSet Z (a := w) (b := w') fun a => (xw a).trans (xr a).symm
    obtain rfl := fn z xz
    exact ⟨hw,sz.1,mz⟩
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z ord C (res.2.1 P R)
  have dt : TwoStep.Data E C P R := ⟨Z,ac,ord,res.2.1 P R,rm,re⟩
  have run : Bridge E C P R := by
    intro q hq n a ha t φ f h
    exact pre sup loc law wf Z ac res ord top hq a ha φ f h
  obtain ⟨c,b,ck,_,nb,regF⟩ := levels Z ac wf res loc P R o k ⟨ord,top⟩ reg size
  obtain ⟨c',ck',el⟩ := lift
  have ec := ((res.1.2.2.1 o).1 k).unique ck ck'
  subst c'
  have pr := dt.tr hp hv hr pv vr
  have ep := (dt.goodF ![l,c] (parse (LiftMaster.assertion K.val)) Fin.elim0).1 r p hr hp pr el
  have mp := (dt.goodF ![U,S,l,m] (parse (masterF 0 1 2 3)) Fin.elim0).1 v p hv hp pv ma
  obtain ⟨rf,tr⟩ := SliceProof.Logic.orderF dt fac hp
  have ans := answerForce dt run K hp su.1 smallS.1 sd.1 nl ny nm (nameCheck dt res.1 top ck) nb
    (regF p hp) ep (contains U un su p hp) (contains S sn smallS p hp) (contains d dn sd p hp)
    mp yu ym (labelledDense dt lab hp) rf tr
  obtain ⟨a',a,z,h,ha,ap,na,al,nz,nh,mh,hy,hz,ev⟩ := answerExtract dt hp ans
  obtain ⟨q,f,hq,qa,cf,af,hit⟩ := labelExtract dt run wf top lab ha na nz hz ev
  exact ⟨q,a,f,h,hq,dt.tr hq ha hp qa ap,na,dt.down ha hq qa al,cf,af,nh,
    dt.down ha hq qa mh,dt.lower ha hq qa hy,hit⟩

end JointFoundations.FND02

universe v8_closure_845f70017b10b04d_u0
theorem _root_.«JointFoundations».«FND02».«liftedSliceWitness» : _root_.«Specs».«JointFoundations».«FND02».«LiftedSliceWitness».«liftedSliceWitness_type».{v8_closure_845f70017b10b04d_u0} :=
  @_root_.«JointFoundations».«FND02».«liftedSliceWitness_conditional».{v8_closure_845f70017b10b04d_u0} (@_root_.«JointFoundations».«FND02».«ForcedIterandMaster».«Transfer».«preorder».{v8_closure_845f70017b10b04d_u0}) (@_root_.«JointFoundations».«FND02».«labelledSliceName».{(v8_closure_845f70017b10b04d_u0 + 1)})

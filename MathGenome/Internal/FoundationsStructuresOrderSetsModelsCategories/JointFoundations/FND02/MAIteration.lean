import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MACodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MANameViews
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAStageTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAViewChecks
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MAIteration
open Core Core.MAIteration Arithmetic
open Specs.JointFoundations.FND02.MAIteration
open private Arithmetic.uniform Arithmetic.upper from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem preservation : preservation_type.{w} := by
  intro A _ E C N o l k h Q S T F sys fac
  exact FiniteSupport.preservation E h.zf h.ac C N h.valid h.names k Q S T F o sys.1 sys.2.1 sys.2.2.1
    sys.2.2.2.1 h.omega fac

theorem localTests : local_type.{w} :=
  ⟨LocalTest.setTransfer, LocalTest.classTransfer, LocalTest.liftTest⟩

section
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {o k D B g x y z u a b i j : M}

-- The image of a ground injection from k into itself meets every strict tail.
private theorem unbounded (H : modelsZF E) (hk : isInitial E k)
    (ho : Omega.leastInductive E o) (sub : setIncl E o k)
    (ha : E a k) (hg : injection E k k g) :
    ∃ i b, graphValue E g i b ∧ E a b := by
  obtain ⟨c,hc,ac⟩ := Arithmetic.upper H hk ho sub ha
  by_contra no
  apply hk.2 c hc
  refine cantorBernstein E H k c ⟨g,hg.1,?_,hg.2.2⟩ (inclusionInjection H (hk.1.1 c hc))
  intro i b h
  rcases hk.1.2.2.2.1 b (hg.2.1 i b h) a ha with e|e|e
  · exact e.symm ▸ ac
  · exact (ordMember hk.1 hc).1 a ac b e
  · exact (no ⟨i,b,h,e⟩).elim

-- g embeds (k × k) × (k × k) in k. A fixed pair and tag leave k choices.
private def ticket (E : M → M → Prop) (g x z i b : M) :=
  ∃ p t, kuratowski E z i p ∧ kuratowski E x p t ∧ graphValue E g t b

private theorem distinct (H : modelsZF E) (hg : injection E B k g)
    (h : ticket E g x z i b) (h' : ticket E g y u j b) :
    x = y ∧ z = u ∧ i = j := by
  obtain ⟨p,t,hp,ht,e⟩ := h
  obtain ⟨q,s,hq,hs,e'⟩ := h'
  obtain rfl := hg.2.2 t s b e e'
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H ht hs
  exact ⟨rfl, Arithmetic.coords H hp hq⟩

local notation "v0" => none
local notation "v1" => some v0
local notation "v2" => some v1
local notation "v3" => some v2
local notation "v4" => some v3
local notation "v5" => some v4
local notation "v6" => some v5
local notation "v7" => some v6

private theorem row (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hd : isProduct E k k D) (hb : isProduct E D D B)
    (hg : injection E B k g) (hx : E x D) (hz : E z k) :
    ∃ r, injection E k k r ∧ ∀ i b, graphValue E r i b → ticket E g x z i b := by
  let F : Form (Option (Option (Fin 3))) := exist (exist
    (Core.pair (some (some (some (some 0)))) v3 v1 ⊓
      (Core.pair (some (some (some (some 1)))) v1 v0 ⊓
      Core.eval (some (some (some (some 2)))) v0 v2)))
  have spec (i b) : instanceRel E F ![z,x,g] i b ↔ ticket E g x z i b := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      Hartogs.rp,realEval,Option.elim,ticket]
    rfl
  have ex (i) (hi : E i k) : ∃ b, E b k ∧ ticket E g x z i b := by
    obtain ⟨p,hp,_⟩ := pairExists E H z i
    obtain ⟨t,ht,_⟩ := pairExists E H x p
    obtain ⟨b,e,_⟩ := hg.1.1.2 t ((hb t).mpr
      ⟨x,hx,p,(hd p).mpr ⟨z,hz,i,hi,hp⟩,ht⟩)
    exact ⟨b,hg.2.1 t b e,p,t,hp,ht,e⟩
  obtain ⟨r,hr,h⟩ := Arithmetic.uniform H ac k k _ F _ spec ex
  exact ⟨r,⟨hr,fun i b e => (h i b e).1,fun i j b e d =>
    (distinct H hg (h i b e).2 (h j b d).2).2.2⟩,fun i b e => (h i b e).2⟩

theorem scheduleExists : schedule_type.{w} := by
  intro A _ E C N o l k ground
  have H := ground.zf
  have ac := ground.ac
  have hk := ground.second.2.1
  have ho := ground.omega
  have sub : setIncl E o k := hk.1.1 o
    (hk.1.1 l ground.second.2.2.1 o ground.first.2.2.1)
  obtain ⟨D,hd,card⟩ := infiniteSquare E H ac k o hk ho sub
  obtain ⟨B,hb,_⟩ := existsProduct E H D D
  have small := (sizeInjections H card.2.1).1
  obtain ⟨g,hg⟩ := injectionTrans H (squareMap H hb hd small) small
  change injection E B k g at hg
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨u,hu,nu⟩ := ho.1.2 z hz
  obtain ⟨w,hw,_⟩ := pairExists E H z z
  obtain ⟨r,hr,tagged⟩ := row H ac hd hb hg
    ((hd w).mpr ⟨z,sub z hz,z,sub z hz,hw⟩) (sub z hz)
  let R := fun x b => ∃ a i j, kuratowski E a i x ∧ E a b ∧ ticket E g x u j b
  let F : Form (Option (Option (Fin 2))) := exist (exist (exist
    (Core.pair v2 v1 v4 ⊓ (Core.mem v2 v3 ⊓ exist (exist
      (Core.pair (some (some (some (some (some (some (some 0))))))) v2 v1 ⊓
      (Core.pair v6 v1 v0 ⊓
       Core.eval (some (some (some (some (some (some (some 1))))))) v0 v5)))))))
  have spec (x b) : instanceRel E F ![u,g] x b ↔ R x b := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      Hartogs.rp,realEval,memReal,Option.elim,R,ticket]
    rfl
  have ex (x) (hx : E x D) : ∃ b, E b k ∧ R x b := by
    obtain ⟨a,ha,i,_,p⟩ := (hd x).mp hx
    obtain ⟨s,hs,ts⟩ := row H ac hd hb hg hx (sub u hu)
    obtain ⟨j,b,e,h⟩ := unbounded H hk ho sub ha hs
    exact ⟨b,hs.2.1 j b e,a,i,j,p,h,ts j b e⟩
  obtain ⟨f,hf,chosen⟩ := Arithmetic.uniform H ac D k R F _ spec ex
  refine ⟨f,r,⟨D,hd,hf,fun x b e => (chosen x b e).1,?_⟩,hr,?_,?_⟩
  · intro x y b e d
    obtain ⟨_,_,_,_,_,t⟩ := (chosen x b e).2
    obtain ⟨_,_,_,_,_,s⟩ := (chosen y b d).2
    exact (distinct H hg t s).1
  · rintro a i b ⟨x,p,e⟩
    obtain ⟨a',_,_,p',h,_⟩ := (chosen x b e).2
    exact (Arithmetic.coords H p' p).1 ▸ h
  · intro x y b e d
    obtain ⟨_,_,_,_,_,t⟩ := (chosen x b e).2
    have eq := (distinct H hg t (tagged y b d)).2.1
    exact vz z (eq ▸ (nu z).mpr (.inr rfl))

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open Core.Reduction
variable {α : Type}
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private def recordFormula (a b x y t : α) : Form α :=
  exist (exist (Core.pair (↑₂ a) (↑₂ b) v1 ⊓
    (Core.pair (↑₂ x) (↑₂ y) v0 ⊓ Core.pair v1 v0 (↑₂ t))))

private def encodedFormula (z u q s d t : α) : Form α :=
  exist (Core.mem v0 (some q) ⊓ recordFormula (some z) (some z) v0 v0 (some t)) ⊔
  (exist (exist (Core.eval (↑₂ s) v1 v0 ⊓ recordFormula (↑₂ z) (↑₂ u) v1 v0 (↑₂ t))) ⊔
   exist (exist (exist (Core.eval (↑₃ d) v2 v1 ⊓
    (Core.mem v0 v1 ⊓ recordFormula (↑₃ u) (↑₃ z) v2 v0 (↑₃ t))))))

private theorem encodedReal (z u q s d t : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (encodedFormula z u q s d t) v ↔
      encoded E (v z) (v u) (v q) (v s) (v d) (v t) := by
  let _ := interpret E
  simp only [encodedFormula,recordFormula,encoded,record,existClause,Formula.realize_inf,
    Formula.realize_sup,realEval,Hartogs.rp,memReal,Option.elim]

private def indexedFormula (l z q s d : α) : Form α :=
  Core.subset q l ⊓ (Cohen.ForceF q s z ⊓ (Cohen.ChainF q s ⊓
    (Core.functionGraph d l ⊓ univ (univ ((Core.eval (↑₂ d) v1 v0).imp
      (Cohen.DenseF (↑₂ q) (↑₂ s) v0))))))

private theorem indexedReal (l z q s d : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (indexedFormula l z q s d) v ↔
      indexed E (v l) (v z) (v q) (v s) (v d) := by
  let _ := interpret E
  simp only [indexedFormula,indexed,Core.subset,Core.ball,Omega.incl,Cohen.rForce,
    Cohen.rChain,Cohen.rDense,univClause,Formula.realize_imp,Formula.realize_inf,
    realGraph,realEval,memReal,Option.elim]

def decodeFormula (n l z u q s : α) : Form α :=
  exist (indexedFormula (some l) (some z) (some q) (some s) v0 ⊓ univ
    ((Core.mem v0 (↑₂ n)).iff (encodedFormula (↑₂ z) (↑₂ u) (↑₂ q) (↑₂ s) v1 v0)))

theorem decodeReal (n l z u q s : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (decodeFormula n l z u q s) v ↔
      decodes E (v n) (v l) (v z) (v u) (v q) (v s) := by
  let _ := interpret E
  simp only [decodeFormula,decodes,indexedReal,encodedReal,existClause,univClause,
    Formula.realize_inf,Formula.realize_iff,memReal,Option.elim]

def branchFormula : Form (Fin 6) :=
  decodeFormula 0 1 2 3 4 5 ⊔
    ((exist (exist (decodeFormula (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0))).not ⊓
    (univ ((Core.mem v0 (some 4)).iff (Core.eq v0 (some 2))) ⊓
     univ ((Core.mem v0 (some 5)).iff (Core.pair (some 2) (some 2) v0))))

theorem branchCorrect : correct.{w} branchFormula := by
  intro A _ E v
  let _ := interpret E
  simp only [branchFormula,Core.satisfies,branch,Core.MAIteration.trivial,decodeReal,
    existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,
    Formula.realize_not,memReal,eqReal,Hartogs.rp,Option.elim]

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private JointFoundations.FND02.Reduction.renameTop JointFoundations.FND02.Reduction.orderImage
  JointFoundations.FND02.Reduction.compatibility JointFoundations.FND02.Reduction.cccImage
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction

theorem cohenExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hk : isSuccessorCardinal E o k)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) :
    ∃ q s, cohenCopy E o k z u q s ∧ Core.Forcing.ccc E q s := by
  obtain ⟨o',z',b,X,B,P,R,h⟩ := (Cohen.ground E H ac).1 u
  have eo : o' = o := extSet H fun t =>
    ⟨h.1.2 o ho.1 t, ho.2 o' h.1.1 t⟩
  have ez : z' = z := extSet H fun t => iff_of_false (h.2.1 t) (hz t)
  subst o' z'
  obtain ⟨z',hzo,hz'⟩ := ho.1.1
  have e : z' = z := extSet H fun t => iff_of_false (hz' t) (hz t)
  subst z'
  obtain ⟨u',huo,hu'⟩ := ho.1.2 z hzo
  have e : u' = u := extSet H fun t => (hu' t).trans (hu t).symm
  subst u'
  have ol := hk.2.1.1.1 o hk.2.2.1
  obtain ⟨pos,cc,cnt⟩ := (Cohen.ground E H ac).2 u o z b X B P R h
  obtain ⟨w,hw,emb⟩ := cnt (inclusionInjection H (hk.1.1.1 u huo))
  have e : w = o := extSet H fun t => ⟨hw.2 o ho.1 t,ho.2 w hw.1 t⟩
  subst w
  have small := injectionTrans H (a := P) emb (inclusionInjection H ol)
  obtain ⟨f,Q,hf,hq,inj,top,sub⟩ :=
    JointFoundations.FND02.Reduction.renameTop H ac small pos.2.1 (ol z hzo)
  have refl : Omega.incl E P P := fun _ h => h
  obtain ⟨S,po,tr⟩ := JointFoundations.FND02.Reduction.orderImage H pos refl hf hq inj top
  have co := JointFoundations.FND02.Reduction.compatibility refl hf hq tr (fun _ _ _ _ h => h)
  exact ⟨Q,S,⟨b,X,B,P,R,f,h,⟨hf,fun x y e => sub y ((hq y).mpr ⟨x,e⟩),inj⟩,
    hq,top,po,tr⟩,JointFoundations.FND02.Reduction.cccImage H ac refl hf hq inj co cc⟩

open Core.Names Core.ForcingSyntax
variable {C : Atomic.Codes} {P R t : M}

-- Replace the free variables by slots of a longer bound tuple. This permits
-- two applications of the maximum principle to a fixed six-parameter test.
private theorem bindSlots (E : M → M → Prop) (C : Atomic.Codes) (P R : M)
    {n} (φ : Tree α n) {m} (f : α ⊕ Fin n → Fin m) :
    ∃ ψ : Tree Empty m, ∀ (v : α → M) (b : Fin n → M) (c : Fin m → M),
      (∀ i, Sum.elim v b i = c (f i)) →
      forces E C P R Set.univ v φ b = forces E C P R Set.univ Empty.elim ψ c := by
  induction φ generalizing m with
  | bot => exact ⟨.bot,fun _ _ _ _ => rfl⟩
  | equal x y =>
    refine ⟨.equal (.inr (f x)) (.inr (f y)),fun v b c e => ?_⟩
    funext p
    simp only [forces,e,Sum.elim_inr]
  | member x y =>
    refine ⟨.member (.inr (f x)) (.inr (f y)),fun v b c e => ?_⟩
    funext p
    simp only [forces,e,Sum.elim_inr]
  | neg _ ih =>
    obtain ⟨ψ,h⟩ := ih f
    refine ⟨.neg ψ,fun v b c e => ?_⟩
    funext p
    simp only [forces,h v b c e]
  | conj _ _ ih ik =>
    obtain ⟨ψ,h⟩ := ih f
    obtain ⟨χ,k⟩ := ik f
    refine ⟨.conj ψ χ,fun v b c e => ?_⟩
    funext p
    simp only [forces,h v b c e,k v b c e]
  | @ex n φ ih =>
    let g : α ⊕ Fin (n+1) → Fin (m+1) := Sum.elim (fun i => (f (.inl i)).castSucc)
      (Fin.lastCases (Fin.last m) (fun j => (f (.inr j)).castSucc))
    obtain ⟨ψ,h⟩ := ih g
    refine ⟨.ex ψ,fun v b c e => ?_⟩
    have eq (x : M) := h v (Fin.snoc b x) (Fin.snoc c x) (by
      rintro (i|j)
      · simpa only [g,Sum.elim_inl,Fin.snoc_castSucc] using e (.inl i)
      · cases j using Fin.lastCases with
        | last => simp [g]
        | cast j => simpa only [g,Sum.elim_inr,Fin.lastCases_castSucc,Fin.snoc_castSucc] using e (.inr j))
    funext p
    simp only [forces,eq]

theorem mixPair (d : TwoStep.Data E C P R) (ht : E t P)
    (φ : Form (Fin 6)) (n l z u : M)
    (den : Atomic.denseAt E P R (fun p => ∃ q s, isName E P q ∧ isName E P s ∧
      forces E C P R Set.univ ![n,l,z,u,q,s] (parse φ) Fin.elim0 p) t) :
    ∃ q s, isName E P q ∧ isName E P s ∧
      forces E C P R Set.univ ![n,l,z,u,q,s] (parse φ) Fin.elim0 t := by
  obtain ⟨ψ,h⟩ := bindSlots E C P R (parse φ) (Sum.elim id (Fin.elim0 : Fin 0 → Fin 6))
  let b := ![n,l,z,u]
  have eq (q s : M) := h ![n,l,z,u,q,s] Fin.elim0 (Fin.snoc (Fin.snoc b q) s) (by
    rintro (i|j)
    · fin_cases i <;> rfl
    · exact Fin.elim0 j)
  have ex : forces E C P R Set.univ Empty.elim (.ex (.ex ψ)) b t := by
    intro p hp pt
    obtain ⟨r,hr,rp,q,s,nq,ns,a⟩ := den p hp pt
    rw [eq] at a
    refine ⟨r,hr,rp,q,nq,Set.mem_univ _,?_⟩
    intro x hx xr
    exact ⟨x,hx,d.refl hx,s,ns,Set.mem_univ _,(d.goodF Empty.elim ψ _).1 r x hr hx xr a⟩
  have mx := (Mixing.ground E d.H d.ac C P R d.ord d.V).2
  obtain ⟨q,nq,a⟩ := mx.1 Empty.elim b (.ex ψ) t ht ex
  obtain ⟨s,ns,a'⟩ := mx.1 Empty.elim (Fin.snoc b q) ψ t ht a
  exact ⟨q,s,nq,ns,by rw [eq]; exact a'⟩

omit [Nonempty M] in
theorem branchWitness (ext : ∀ a b, (∀ i, E i a ↔ E i b) → a = b)
    (pairing : ∀ a b, ∃ c, twoSet E a b c) (n l z u : M) :
    ∃ q s, branch E ![n,l,z,u,q,s] := by
  by_cases h : ∃ q s, decodes E n l z u q s
  · obtain ⟨q,s,a⟩ := h
    exact ⟨q,s,.inl a⟩
  obtain ⟨q,hq⟩ := pairing z z
  obtain ⟨p,hp⟩ := pairing q q
  obtain ⟨s,hs⟩ := pairing p p
  have unique {a b c d} (i : twoSet E a b c) (j : twoSet E a b d) : c = d :=
    ext c d fun t => (i t).trans (j t).symm
  refine ⟨q,s,.inr ⟨h,fun i => (hq i).trans (iff_of_eq (or_self _)),fun i => (hs i).trans ?_⟩⟩
  change i = p ∨ i = p ↔ kuratowski E z z i
  rw [or_self]
  constructor
  · rintro rfl
    exact ⟨q,hq,q,hq,hp⟩
  · rintro ⟨a,ha,b,hb,c⟩
    obtain rfl := unique ha hq
    obtain rfl := unique hb ha
    exact unique c hp

/-- A local test only needs pairing and extensionality in the extension to
produce both names. Validity and ccc are tested there on the translated code. -/
theorem conditionalNames (d : TwoStep.Data E C P R) (ht : E t P)
    {φ : Form (Fin 6)} (correctφ : correct.{w} φ)
    {n l : M} (hn : isName E P n) (hl : isName E P l) (hz : isName E P z) (hu : isName E P u)
    (views : ∀ p, E p P → ∃ (G : Set M) (Y : Type w) (J : Y → Y → Prop) (v : M → Y),
      p ∈ G ∧ TwoStep.View E C P R G J v ∧
      (∀ a b, (∀ i, J i a ↔ J i b) → a = b) ∧ (∀ a b, ∃ c, twoSet J a b c)) :
    ∃ q s, isName E P q ∧ isName E P s ∧
      forces E C P R Set.univ ![n,l,z,u,q,s] (parse φ) Fin.elim0 t := by
  apply mixPair d ht
  intro p hp _
  obtain ⟨G,Y,J,v,pg,h,ext,pairing⟩ := views p hp
  let _ : Nonempty Y := ⟨v n⟩
  obtain ⟨a,b,hb⟩ := branchWitness ext pairing (v n) (v l) (v z) (v u)
  obtain ⟨q,nq,rfl⟩ := h.onto a
  obtain ⟨s,ns,rfl⟩ := h.onto b
  let args := ![n,l,z,u,q,s]
  have eq : v ∘ args = ![v n,v l,v z,v u,v q,v s] := by funext i; fin_cases i <;> rfl
  have names : ∀ i, isName E P (args i) := by
    intro i
    fin_cases i
    · exact hn
    · exact hl
    · exact hz
    · exact hu
    · exact nq
    · exact ns
  have tr := h.sound args Fin.elim0 names (fun i => Fin.elim0 i) (parse φ)
  rw [parseCorrect,eq,show v ∘ (Fin.elim0 : Fin 0 → M) = (default : Fin 0 → Y) from
    funext fun i => Fin.elim0 i] at tr
  obtain ⟨r,rg,fr⟩ := tr.mp ((correctφ J _).mpr hb)
  obtain ⟨x,xg,xp,xr⟩ := h.gen.1.2.2.2 p pg r rg
  exact ⟨x,h.gen.1.1 x xg,xp,q,s,nq,ns,
    (d.goodF args _ Fin.elim0).1 r x (h.gen.1.1 r rg) (h.gen.1.1 x xg) xr fr⟩

open Core.Forcing
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem trivialExists (H : modelsZF E) (z : M) : ∃ q s, Core.MAIteration.trivial E z q s := by
  obtain ⟨q,hq⟩ := two H z z
  obtain ⟨p,hp,_⟩ := pairExists E H z z
  obtain ⟨s,hs⟩ := two H p p
  refine ⟨q,s,fun i => (hq i).trans (iff_of_eq (or_self _)),fun i => (hs i).trans ?_⟩
  rw [or_self]
  exact ⟨fun e => e.symm ▸ hp,fun h => peq H h hp⟩

theorem trivialFacts (H : modelsZF E) (ho : Omega.leastInductive E o)
    (hz : Omega.voidSet E z) (zl : E z k) (h : Core.MAIteration.trivial E z P R) :
    isForcing E P R z ∧ ccc E P R ∧ setIncl E P k := by
  have zp := (h.1 z).mpr rfl
  obtain ⟨p,hp,_⟩ := pairExists E H z z
  have zz : stronger E R z z := ⟨p,(h.2 p).mpr hp,hp⟩
  have eq := fun x y hx hy => ((h.1 x).mp hx).trans ((h.1 y).mp hy).symm
  have le : ∀ x y, E x P → E y P → stronger E R x y := by
    intro x y hx hy
    rw [(h.1 x).mp hx,(h.1 y).mp hy]
    exact zz
  refine ⟨⟨⟨⟨⟨z,zp⟩,fun i hi => ⟨z,zp,z,zp,(h.2 i).mp hi⟩,fun x hx => le x x hx hx,
    fun x _ y hx _ hy _ _ => le x y hx hy⟩,fun x y hx hy _ _ => eq x y hx hy⟩,
    zp,fun x hx => le x z hx zp⟩,?_,fun x hx => ((h.1 x).mp hx).symm ▸ zl⟩
  intro D anti
  obtain ⟨i,hi,vi⟩ := ho.1.1
  have iz : i = z := extSet H fun x => iff_of_false (vi x) (hz x)
  subst i
  exact ⟨o,ho,inclusionInjection H (fun x hx => ((h.1 x).mp (anti.1 x hx)).symm ▸ hi)⟩

theorem branchFacts (H : modelsZF E) (ho : Omega.leastInductive E o)
    (hz : Omega.voidSet E z) (zl : E z k) (h : branch E ![x,k,z,u,P,R]) :
    isForcing E P R z ∧ ccc E P R ∧ setIncl E P k := by
  rcases h with ⟨d,hd,_⟩|⟨_,h⟩
  · exact ⟨hd.2.1,hd.2.2.1,hd.1⟩
  · exact trivialFacts H ho hz zl h

theorem cohenFacts (H : modelsZF E) (ac : satisfies E choiceAx default)
    (h : cohenCopy E o k z u P R) :
    isForcing E P R z ∧ ccc E P R ∧ setIncl E P k := by
  obtain ⟨b,X,B,U,V,f,data,hf,rng,_,po,tr⟩ := h
  have cc := ((Cohen.ground E H ac).2 u o z b X B U V data).2.1
  have refl : Omega.incl E U U := fun _ h => h
  have co := JointFoundations.FND02.Reduction.compatibility refl hf.1 rng tr (fun _ _ _ _ h => h)
  refine ⟨po,JointFoundations.FND02.Reduction.cccImage H ac refl hf.1 rng hf.2.2 co cc,?_⟩
  intro x hx
  obtain ⟨a,e⟩ := (rng x).mp hx
  exact hf.2.1 a x e

open private TwoStep.edgeTruth from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
variable {Q S cw cl : M}
local notation "IN" => Atomic.test E C.member P R
local notation "LE" => Core.TwoStep.below E C P R Q S

private theorem edgeInView {Y : Type w} {J : Y → Y → Prop} {v : M → Y} {G : Set M}
    (h : TwoStep.View E C P R G J v) (nq : isName E P Q) (ns : isName E P S)
    (nx : isName E P x) (ny : isName E P y) :
    stronger J (v S) (v x) (v y) ↔ ∃ p ∈ G, LE x y p := by
  let _ : Nonempty Y := ⟨v Q⟩
  have e := h.sound ![S,Q,Q] ![y,x] (by
    intro j; fin_cases j; exact ns; exact nq; exact nq)
    (by intro j; fin_cases j; exact ny; exact nx) Core.TwoStep.edge
  rw [TwoStep.edgeTruth] at e
  exact e

/-- Convert local semantic tests to the three internal forcing requirements. -/
theorem stageFacts (d : TwoStep.Data E C P R)
    (nq : isName E P Q) (ns : isName E P S) (nt : isName E P t)
    (nw : isName E P cw) (nl : isName E P cl)
    (views : ∀ p, E p P → ∃ (G : Set M) (Y : Type w) (J : Y → Y → Prop) (v : M → Y),
      p ∈ G ∧ TwoStep.View E C P R G J v ∧ Omega.leastInductive J (v cw) ∧
      (∀ a b, (∀ i, J i a ↔ J i b) → a = b) ∧
      isForcing J (v Q) (v S) (v t) ∧ ccc J (v Q) (v S) ∧ setIncl J (v Q) (v cl)) :
    Core.TwoStep.Factor E C P R Q S t ∧ Core.Successor.forcedCcc E C P R Q S cw ∧
      ∀ x p, isName E P x → E p P → IN x Q p → IN x cl p := by
  have test {F : M → Prop} {p : M} (hp : E p P)
      (good : good E P R F)
      (ok : ∀ {G : Set M} {Y : Type w} {J : Y → Y → Prop} {v : M → Y},
        p ∈ G → TwoStep.View E C P R G J v → isForcing J (v Q) (v S) (v t) →
        setIncl J (v Q) (v cl) → ∃ a ∈ G, F a) : F p := by
    apply (good.2.1 p hp).mp
    intro q hq qp
    obtain ⟨G,Y,J,v,qg,h,_,_,pos,_,sub⟩ := views q hq
    have g := h.gen.1
    obtain ⟨a,ag,fa⟩ := ok (g.2.2.1 q qg p hp qp) h pos sub
    obtain ⟨b,bg,bq,ba⟩ := g.2.2.2 q qg a ag
    exact ⟨b,g.1 b bg,bq,good.1 a b (g.1 a ag) (g.1 b bg) ba fa⟩
  have mem (x y) : good E P R (IN x y) :=
    d.goodF ![x,y] (.member (.inl 0) (.inl 1)) Fin.elim0
  have edge (x y) : good E P R (LE x y) :=
    d.goodF ![S,Q,Q] Core.TwoStep.edge ![y,x]
  have fac : Core.TwoStep.Factor E C P R Q S t := by
    refine ⟨nq,ns,nt,?_,?_,?_,?_⟩
    · intro p hp
      apply test hp (mem t Q)
      intro G Y J v _ h pos _
      let _ : Nonempty Y := ⟨v t⟩
      exact (h.memIff nt nq).mp pos.2.1
    · intro p x hp nx hx
      apply test hp (edge x t)
      intro G Y J v pg h pos _
      let _ : Nonempty Y := ⟨v t⟩
      exact (edgeInView h nq ns nx nt).mp (pos.2.2 _ ((h.memIff nx nq).mpr ⟨p,pg,hx⟩))
    · intro p x hp nx hx
      apply test hp (edge x x)
      intro G Y J v pg h pos _
      let _ : Nonempty Y := ⟨v t⟩
      exact (edgeInView h nq ns nx nx).mp (pos.1.1.2.2.1 _ ((h.memIff nx nq).mpr ⟨p,pg,hx⟩))
    · intro p x y z hp nx ny nz hx hy hz xy yz
      apply test hp (edge x z)
      intro G Y J v pg h pos _
      let _ : Nonempty Y := ⟨v t⟩
      exact (edgeInView h nq ns nx nz).mp (pos.1.1.2.2.2 _ _ _
        ((h.memIff nx nq).mpr ⟨p,pg,hx⟩) ((h.memIff ny nq).mpr ⟨p,pg,hy⟩)
        ((h.memIff nz nq).mpr ⟨p,pg,hz⟩) ((edgeInView h nq ns nx ny).mpr ⟨p,pg,xy⟩)
        ((edgeInView h nq ns ny nz).mpr ⟨p,pg,yz⟩))
  refine ⟨fac,Successor.forcedCcc_of_views d fac nw ?_,?_⟩
  · intro p hp
    obtain ⟨G,Y,J,v,pg,h,w,ext,_,cc,_⟩ := views p hp
    exact ⟨G,Y,J,v,pg,h,w,ext,cc⟩
  · intro x p nx hp hx
    apply test hp (mem x cl)
    intro G Y J v pg h _ sub
    let _ : Nonempty Y := ⟨v t⟩
    exact (h.memIff nx nl).mp (sub _ ((h.memIff nx nq).mpr ⟨p,pg,hx⟩))

theorem branchInView {Y : Type w} {J : Y → Y → Prop} {v : M → Y} {G : Set M}
    {φ : Form (Fin 6)} (hφ : correct.{w} φ)
    (h : TwoStep.View E C P R G J v) {p n : M} (pg : p ∈ G)
    (hn : isName E P n) (hl : isName E P cl) (hz : isName E P t) (hu : isName E P u)
    (nq : isName E P Q) (ns : isName E P S)
    (fr : forces E C P R Set.univ ![n,cl,t,u,Q,S] (parse φ) Fin.elim0 p) :
    branch J ![v n,v cl,v t,v u,v Q,v S] := by
  let _ : Nonempty Y := ⟨v n⟩
  let args := ![n,cl,t,u,Q,S]
  have eq : v ∘ args = ![v n,v cl,v t,v u,v Q,v S] := by funext i; fin_cases i <;> rfl
  have names : ∀ i, isName E P (args i) := by
    intro i
    fin_cases i
    · exact hn
    · exact hl
    · exact hz
    · exact hu
    · exact nq
    · exact ns
  have tr := h.sound args Fin.elim0 names (fun i => Fin.elim0 i) (parse φ)
  rw [parseCorrect,eq,show v ∘ (Fin.elim0 : Fin 0 → M) = (default : Fin 0 → Y) from
    funext fun i => Fin.elim0 i] at tr
  exact (hφ J _).mp (tr.mpr ⟨p,pg,fr⟩)

/-- Test a scheduled stage in a ground with enough generic views. Only
the one-condition case needs an extra test in the extension. -/
theorem scheduledStage (d : TwoStep.Data E C P R) {p n : M} (top : greatest E P R p)
    {φ : Form (Fin 6)} (hφ : correct.{w} φ)
    (hn : isName E P n) (hl : isName E P cl) (hz : isName E P t) (hu : isName E P u)
    (nw : isName E P cw)
    (views : ∀ a, E a P → ∃ (G : Set M) (Y : Type w) (J : Y → Y → Prop) (v : M → Y),
      a ∈ G ∧ TwoStep.View E C P R G J v ∧ Omega.leastInductive J (v cw) ∧
      (∀ x y, (∀ i, J i x ↔ J i y) → x = y) ∧ (∀ x y, ∃ c, twoSet J x y c) ∧
      ∀ q s, Core.MAIteration.trivial J (v t) q s →
        isForcing J q s (v t) ∧ ccc J q s ∧ setIncl J q (v cl)) :
    ∃ q s, forces E C P R Set.univ ![n,cl,t,u,q,s] (parse φ) Fin.elim0 p ∧
      Core.TwoStep.Factor E C P R q s t ∧ Core.Successor.forcedCcc E C P R q s cw ∧
      ∀ x a, isName E P x → E a P → IN x q a → IN x cl a := by
  obtain ⟨q,s,nq,ns,fr⟩ := conditionalNames d top.1 hφ hn hl hz hu (by
    intro a ha
    obtain ⟨G,Y,J,v,ag,h,_,ext,pair,_⟩ := views a ha
    exact ⟨G,Y,J,v,ag,h,ext,pair⟩)
  refine ⟨q,s,fr,stageFacts d nq ns hz nw hl ?_⟩
  intro a ha
  obtain ⟨G,Y,J,v,ag,h,omega,ext,_,fallback⟩ := views a ha
  have pg := h.gen.1.2.2.1 a ag p top.1 (top.2 a ha)
  refine ⟨G,Y,J,v,ag,h,omega,ext,?_⟩
  rcases branchInView hφ h pg hn hl hz hu nq ns fr with ⟨_,hd,_⟩|⟨_,triv⟩
  · exact ⟨hd.2.1,hd.2.2.1,hd.1⟩
  · exact fallback _ _ triv

open Core.Iterations Core.MACodes Core.MAStageTransfer
open NameProof
open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

theorem checkName {N : Names.Codes} (H : modelsZF E) (law : laws E N)
    (hp : E t P) (h : check E N t x y) : isName E P y :=
  (law.1 P y).mp (checkFacts H law P t P hp hp x y h).1

/-- Test the two constant forcings and the conditional iterand through every
condition. The name quotient works for arbitrary countable membership models. -/
theorem countableTests
    (C : Atomic.Codes) (N : Names.Codes)
    {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop) (o l z u : A)
    (zf : modelsZF E) (ac : satisfies E choiceAx default) (law : laws E N)
    (ho : Omega.leastInductive E o) (hl : isSuccessorCardinal E o l)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) (zl : E z l) :
    Tests E C N branchFormula o l z u := by
  intro P R p cw cl t ord top valid wo wl wz
  let d : TwoStep.Data E C P R := ⟨zf,ac,ord,valid⟩
  have vw := MANameViews.through E zf ac C P R p ord top valid
  have nw := checkName zf law top.1 wo
  have nl := checkName zf law top.1 wl
  have nz := checkName zf law top.1 wz
  constructor
  · intro x y q s cq cs ok
    apply stageFacts d (checkName zf law top.1 cq) (checkName zf law top.1 cs) nz nw nl
    intro a ha
    obtain ⟨G,Y,J,v,ag,h⟩ := vw a ha
    let : Nonempty Y := ⟨v p⟩
    obtain ⟨ext,_,om,_,const⟩ := MAViewChecks.facts E zf ac C N law P R p ord top valid G J v h
      o l z u cw cl t ho hl hz hu zl wo wl wz
    exact ⟨G,Y,J,v,ag,⟨h.gen,h.onto,h.eval,h.sound⟩,om,ext,const x y q s ok cq cs⟩
  intro m cu nm wu
  apply scheduledStage d top branchCorrect nm nl nz (checkName zf law top.1 wu) nw
  intro a ha
  obtain ⟨G,Y,J,v,ag,h⟩ := vw a ha
  let : Nonempty Y := ⟨v p⟩
  obtain ⟨ext,pa,om,fall,_⟩ := MAViewChecks.facts E zf ac C N law P R p ord top valid G J v h
    o l z u cw cl t ho hl hz hu zl wo wl wz
  exact ⟨G,Y,J,v,ag,⟨h.gen,h.onto,h.eval,h.sound⟩,om,ext,pa,fall⟩

end

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}

open Reflection Iterations.Verification
open private realGraph restrOn realRestr cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Enumeration.fromChoice Enumeration.selector from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

namespace History
set_option linter.unusedSectionVars false

/-- A slot in a first-order definition is a variable or a ground parameter. -/
def Slot (x : (α → M) → M) : Prop :=
  ∃ a : α ⊕ M, ∀ s, Sum.elim s id a = x s

theorem varSlot (i : α) : Slot (M := M) (fun s => s i) := ⟨.inl i,fun _ => rfl⟩
theorem paramSlot (x : M) : Slot (α := α) (fun _ => x) := ⟨.inr x,fun _ => rfl⟩

variable {x y z : (α → M) → M}

theorem slotTerm (a : α ⊕ M) : Slot (fun v => Sum.elim v id a) := ⟨a,fun _ => rfl⟩

theorem compSlot (a : α ⊕ M) (v : Option α → M) :
    Sum.elim (v ∘ some) id a = Sum.elim v id (Sum.map some id a) := by
  cases a <;> rfl

theorem dMem (hx : Slot x) (hy : Slot y) : Reflection.D E (fun v => E (x v) (y v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  exact ⟨Fin 2,inferInstance,Core.mem 0 1,![a,b],fun v => by dsimp only; rw [← h,← g]; rfl⟩

theorem dEq (hx : Slot x) (hy : Slot y) : Reflection.D E (fun v => x v = y v) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  exact ⟨Fin 2,inferInstance,Core.eq 0 1,![a,b],fun v => by dsimp only; rw [← h,← g]; rfl⟩

theorem dVal (hx : Slot x) (hy : Slot y) (hz : Slot z) :
    Reflection.D E (fun v => graphValue E (x v) (y v) (z v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  obtain ⟨c,l⟩ := hz
  exact ⟨Fin 3,inferInstance,Core.eval 0 1 2,![a,b,c],fun v => by
    dsimp only; rw [← h,← g,← l]; exact realEval _ _ _ _⟩

theorem dPair (hx : Slot x) (hy : Slot y) (hz : Slot z) :
    Reflection.D E (fun v => kuratowski E (x v) (y v) (z v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  obtain ⟨c,l⟩ := hz
  exact ⟨Fin 3,inferInstance,Core.pair 0 1 2,![a,b,c],fun v => by
    dsimp only; rw [← h,← g,← l]; exact Hartogs.rp _ _ _ _⟩

theorem dRes (hx : Slot x) (hy : Slot y) (hz : Slot z) :
    Reflection.D E (fun v => isRestriction E (x v) (y v) (z v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  obtain ⟨c,l⟩ := hz
  exact ⟨Fin 3,inferInstance,Core.restriction 0 1 2,![a,b,c],fun v => by
    dsimp only; rw [← h,← g,← l]; exact realRestr _ _ _ _⟩

theorem dGraph (hx : Slot x) (hy : Slot y) :
    Reflection.D E (fun v => graphOn E (x v) (y v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  exact ⟨Fin 2,inferInstance,Core.functionGraph 0 1,![a,b],fun v => by
    dsimp only; rw [← h,← g]; exact realGraph _ _ _⟩

theorem dIff {P Q : (α → M) → Prop} (h : D E P) (k : D E Q) :
    Reflection.D E (fun s => P s ↔ Q s) :=
  ((h.imp k).and (k.imp h)).cong fun _ => iff_iff_implies_and_implies.symm

theorem dOr {P Q : (α → M) → Prop} (h : D E P) (k : D E Q) :
    Reflection.D E (fun s => P s ∨ Q s) :=
  (h.neg.imp k).cong fun _ => by tauto

abbrev DefStep (E : M → M → Prop) (S : M → M → M → Prop) :=
  ∀ ⦃α : Type⦄ ⦃x y z : (α → M) → M⦄, Slot x → Slot y → Slot z →
    Reflection.D E (fun v => S (x v) (y v) (z v))

end History

local macro "basicCode" : tactic =>
  `(tactic| first
    | apply D.and | apply D.neg | apply D.imp | apply D.ex | apply D.all
    | apply History.dIff | apply History.dOr | apply History.dMem | apply History.dEq
    | apply History.dVal | apply History.dRes | apply History.dGraph | apply History.dPair
    | apply History.varSlot | apply History.paramSlot | apply History.slotTerm
    | simp only [History.compSlot,Function.comp_apply])

namespace History
open Core.Recursion
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {x y : (α → M) → M}

def admissible (E : M → M → Prop) (i F g : M) :=
  graphOn E g i ∧ ∀ j y, graphValue E g j y → ∃ d, graphValue E F j d ∧ E y d

theorem admissibleD : DefStep E (admissible E) := by
  intro α x y z hx hy hz
  unfold admissible
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  simp only [← hx, ← hy, ← hz]
  with_reducible repeat' basicCode

theorem dOrd (hx : Slot x) : Reflection.D E (fun v => isOrdSet E (x v)) := by
  obtain ⟨a,h⟩ := hx
  exact ⟨Unit,inferInstance,Core.ordinal (),fun _ => a,fun v => by
    dsimp only; rw [← h]; exact (ordinalRealize E _ ()).2.1⟩

theorem dStage (q : ClassRec.Rel 0) (hx : Slot x) (hy : Slot y) :
    Reflection.D E (fun v => instanceRel E q Fin.elim0 (x v) (y v)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,g⟩ := hy
  refine ⟨Option (Option (Fin 0)),inferInstance,q,
    fun i => i.elim b (fun j => j.elim a Fin.elim0),?_⟩
  intro v
  dsimp only
  unfold instanceRel
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_|_|i)
  · exact g v
  · exact h v
  · exact Fin.elim0 i

variable {S : M → M → M → Prop} {k : M}

/-- Compile a definition with three distinguished slots to an ordinal recursion. -/
theorem run (H : modelsZF E) (hk : isOrdSet E k) (d : DefStep E S)
    (ht : ∀ i g, ∃! y, S i g y) :
    ∃ f, graphOn E f k ∧ ∀ i, E i k →
      ∃ g, isRestriction E f i g ∧ ∃ y, graphValue E f i y ∧ S i g y := by
  classical
  obtain ⟨ι,_,p,a,h⟩ := d (varSlot (0 : Fin 3)) (varSlot 1) (varSlot 2)
  let _ := interpret E
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let u : ι → M := fun j => (a j).elim (fun _ => Classical.arbitrary M) id
  let v := u ∘ e.symm
  let r : ι → Option (Option (Option (Fin (Fintype.card ι)))) :=
    fun j => (a j).elim ![some (some none),some none,none] (fun _ => some (some (some (e j))))
  let R : Rule (Fintype.card ι) := Formula.relabel r p
  have spec (i g y) : ruleValue E R v i g y ↔ S i g y := by
    refine Formula.realize_relabel.trans (Iff.trans ?_ (h ![i,g,y]))
    apply iff_of_eq
    change satisfies E p _ = satisfies E p _
    congr 1
    funext j
    simp only [r,Function.comp_apply]
    cases l : a j with
    | inl t => fin_cases t <;> rfl
    | inr b => simp [Option.elim,v,u,l]
  obtain ⟨_,recLaw⟩ := transfiniteRecursion.{w} R
  have t : OrdinalRec.total E R v := by
    intro i _ g _
    simp only [spec]
    exact ht i g
  obtain ⟨f,⟨gf,l⟩,_⟩ := (recLaw E H v t).2.1 k hk
  simp only [spec] at l
  exact ⟨f,gf,l⟩

def ample (E : M → M → Prop) (S : M → M → M → Prop) (i F d : M) :=
  ∀ g, admissible E i F g → (∃ y, S i g y) → ∃ y, E y d ∧ S i g y

theorem ampleD (d : DefStep E S) : DefStep E (ample E S) := by
  intro α x y z hx hy hz
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  unfold ample
  simp only [← hx, ← hy, ← hz]
  with_reducible repeat' first | apply admissibleD | apply d | basicCode

theorem ampleEx (H : modelsZF E) (d : DefStep E S) (i F : M) :
    ∃ b, ample E S i F b := by
  obtain ⟨r,hr,_⟩ := existsRange E H F
  obtain ⟨U,hu⟩ := unionSet H r
  obtain ⟨A,ha,_⟩ := existsMaps E H i U
  let R := fun g y => (∃ a, S i g a) → S i g y
  have code : Reflection.D E (fun v : Bool → M => R (v true) (v false)) := by
    unfold R
    with_reducible repeat' first | apply d | basicCode
  obtain ⟨n,p,v,hp⟩ := D.binary (R := R) code
  obtain ⟨b,hb⟩ := collectionScheme E H p v A (by
    intro g _
    simp only [hp]
    by_cases h : ∃ a, S i g a
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨i,fun h' => (h h').elim⟩)
  refine ⟨b,fun g hg ex => ?_⟩
  have m : E g A := by
    refine (ha g).mpr ⟨hg.1,?_⟩
    intro z hz
    obtain ⟨j,hj,y,l⟩ := hg.1.2 z hz
    obtain ⟨b,f,yb⟩ := hg.2 j y ⟨z,hz,l⟩
    exact ⟨j,hj,y,(hu y).mpr ⟨b,(hr b).mpr ⟨j,f⟩,yb⟩,l⟩
  obtain ⟨y,hy,l⟩ := hb g m
  exact ⟨y,hy,(hp g y).mp l ex⟩

/-- First recursion. Use the least rank level large enough for a witness
for each possible history bounded by the preceding levels. -/
theorem levels (H : modelsZF E) (hk : isOrdSet E k) (d : DefStep E S) :
    ∃ F, graphOn E F k ∧ ∀ i, E i k → ∃ f, isRestriction E F i f ∧
      ∃ b, graphValue E F i b ∧ ample E S i f b := by
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{w}
  have hv := h E H Fin.elim0
  let V := instanceRel E q Fin.elim0
  let A := fun i f a => ∃ b, V a b ∧ ample E S i f b
  let R := fun i f b => ∃ a, Least E (A i f) a ∧ V a b
  have ad := ampleD d
  have da : DefStep E A := by
    intro α x y z hx hy hz
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    obtain ⟨_,hz⟩ := hz
    unfold A V
    simp only [← hx,← hy,← hz]
    with_reducible repeat' first | apply ad | apply dStage | basicCode
  have dr : DefStep E R := by
    intro α x y z hx hy hz
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    obtain ⟨_,hz⟩ := hz
    unfold R Least V
    simp only [← hx,← hy,← hz]
    with_reducible repeat' first | apply da | apply dOrd | apply dStage | basicCode
  have tot (i f) : ∃! b, R i f b := by
    obtain ⟨u,ok⟩ := ampleEx H d i f
    obtain ⟨a,b,e,ub⟩ := hv.2.2.2.2 u
    have tr := (hv.2.2.2.1 a b e).1
    have ex : ∃ a, isOrdSet E a ∧ A i f a := by
      refine ⟨a,hv.2.1 a b e,b,e,fun g hg h => ?_⟩
      obtain ⟨y,hy,r⟩ := ok g hg h
      exact ⟨y,tr u ub y hy,r⟩
    obtain ⟨t,ht,un⟩ := Reflection.least H (P := A i f)
      (da (paramSlot _) (paramSlot _) (varSlot ())) ex
    obtain ⟨s,vs,_⟩ := ht.2.1
    refine ⟨s,⟨t,ht,vs⟩,?_⟩
    rintro z ⟨w,hw,vz⟩
    obtain rfl := un w hw
    exact (hv.2.2.1 w hw.1).unique vz vs
  obtain ⟨F,g,l⟩ := run H hk dr tot
  refine ⟨F,g,fun i hi => ?_⟩
  obtain ⟨f,hf,b,fb,a,ha,v⟩ := l i hi
  obtain ⟨u,w,h⟩ := ha.2.1
  exact ⟨f,hf,b,fb,(hv.2.2.1 a ha.1).unique w v ▸ h⟩

def completed (E : M → M → Prop) (S : M → M → M → Prop) (k f : M) :=
  graphOn E f k ∧ ∀ i, E i k →
    ∃ g, isRestriction E f i g ∧ ∃ y, graphValue E f i y ∧ S i g y

def pool (E : M → M → Prop) (S : M → M → M → Prop) (F i g y : M) :=
  ∃ b, graphValue E F i b ∧ E y b ∧ S i g y

theorem poolD (d : DefStep E S) (F : M) : DefStep E (pool E S F) := by
  intro α x y z hx hy hz
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  unfold pool
  simp only [← hx,← hy,← hz]
  with_reducible repeat' first | apply d | basicCode

theorem separation (H : modelsZF E) (A : M) {P : M → Prop}
    (d : Reflection.D E (fun v : Unit → M => P (v ()))) :
    ∃ B, ∀ x, E x B ↔ E x A ∧ P x := by
  obtain ⟨n,t,u,h⟩ := Reflection.one (P := P) d
  exact cut H A P t u h

/-- Second recursion, with a fixed selector on subsets of a single set.
The default branch makes the rule total, even on incoherent inputs. -/
theorem selections (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isOrdSet E k) (d : DefStep E S) (F : M) :
    ∃ f, graphOn E f k ∧ ∀ i, E i k → ∃ g, isRestriction E f i g ∧
      ∃ y, graphValue E f i y ∧ ((∃ a, pool E S F i g a) → pool E S F i g y) := by
  obtain ⟨r,hr,_⟩ := existsRange E H F
  obtain ⟨U,hu⟩ := unionSet H r
  obtain ⟨c,hc⟩ := Enumeration.fromChoice H U ac
  let A := pool E S F
  have dA : DefStep E A := poolD d F
  let R := fun i g y => ∃ B, (∀ x, E x B ↔ A i g x) ∧
    ((∃ x, E x B) → graphValue E c B y) ∧ ((¬ ∃ x, E x B) → y = i)
  have dr : DefStep E R := by
    intro α x y z hx hy hz
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    obtain ⟨_,hz⟩ := hz
    unfold R
    simp only [← hx,← hy,← hz]
    with_reducible repeat' first | apply dA | basicCode
  have sub (i g x) (h : A i g x) : E x U := by
    obtain ⟨b,v,e,_⟩ := h
    exact (hu x).mpr ⟨b,(hr b).mpr ⟨i,v⟩,e⟩
  have tot (i g) : ∃! y, R i g y := by
    obtain ⟨B,b⟩ := separation H U (P := A i g) (dA (paramSlot i) (paramSlot g) (varSlot ()))
    have l (x) := (b x).trans (and_iff_right_of_imp (sub i g x))
    have eq (D) (a : ∀ x, E x D ↔ A i g x) : D = B :=
      extSet H fun x => (a x).trans (l x).symm
    by_cases h : ∃ x, E x B
    · obtain ⟨y,v,u⟩ := (hc B (fun x hx => ((b x).mp hx).1) h).1
      refine ⟨y,⟨B,l,fun _ => v,fun hn => (hn h).elim⟩,?_⟩
      rintro z ⟨D,a,m,_⟩
      rw [eq D a] at m
      exact u z (m h)
    refine ⟨i,⟨B,l,fun h' => (h h').elim,fun _ => rfl⟩,?_⟩
    rintro z ⟨D,a,_,m⟩
    rw [eq D a] at m
    exact m h
  obtain ⟨f,g,m⟩ := run H hk dr tot
  refine ⟨f,g,fun i hi => ?_⟩
  obtain ⟨p,a,y,v,B,b,t,_⟩ := m i hi
  refine ⟨p,a,y,v,?_⟩
  rintro ⟨x,hx⟩
  have ex : ∃ y, E y B := ⟨x,(b x).mpr hx⟩
  exact (b y).mp ((hc B (fun z hz => sub i p z ((b z).mp hz)) ex).2 y (t ex))

/-- A least failure would have an admissible history, hence a witness in
the prescribed level. Thus the selector succeeds throughout the recursion. -/
theorem chooseSteps (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isOrdSet E k) (d : DefStep E S)
    (next : ∀ i, E i k → ∀ g, completed E S i g → ∃ y, S i g y) :
    ∃ f, completed E S k f := by
  obtain ⟨F,_,hF⟩ := levels H hk d
  obtain ⟨f,g,m⟩ := selections H ac hk d F
  let A := pool E S F
  let ok := fun i => ∃ p, isRestriction E f i p ∧ ∃ y, graphValue E f i y ∧ A i p y
  have dA : DefStep E A := poolD d F
  have ds : Reflection.D E (fun v : Unit → M => ¬ ok (v ())) := by
    unfold ok
    with_reducible repeat' first | apply dA | basicCode
  have success : ∀ i, E i k → ok i := by
    obtain ⟨b,hb⟩ := separation H k (P := fun i => ¬ ok i) ds
    intro j hj
    by_contra no
    obtain ⟨i,hi,minimal⟩ := hk.2.1 b (fun x hx => ((hb x).mp hx).1)
      ⟨j,(hb j).mpr ⟨hj,no⟩⟩
    obtain ⟨ik,fail⟩ := (hb i).mp hi
    have ih (x) (hx : E x i) : ok x := by
      by_contra n
      exact minimal x ((hb x).mpr ⟨hk.1 i ik x hx,n⟩) hx
    obtain ⟨p,r,y,v,hy⟩ := m i ik
    obtain ⟨t,rt,B,hB,amp⟩ := hF i ik
    have gp := restrOn H g (hk.1 i ik) r
    have adm : admissible E i t p := by
      refine ⟨gp,?_⟩
      intro a z az
      obtain ⟨ai,av⟩ := (subValue H r).mp az
      obtain ⟨_,_,u,au,b,ab,ub,_⟩ := ih a ai
      obtain rfl := (g.1.2 a (hk.1 i ik a ai)).unique au av
      exact ⟨b,(subValue H rt).mpr ⟨ai,ab⟩,ub⟩
    have comp : completed E S i p := by
      refine ⟨gp,fun a ha => ?_⟩
      obtain ⟨s,rs,z,az,_,_,_,h⟩ := ih a ha
      exact ⟨s,nested H ((ordMember hk ik).1 a ha) r rs,z,(subValue H r).mpr ⟨ha,az⟩,h⟩
    obtain ⟨u,ub,l⟩ := amp p adm (next i ik p comp)
    exact fail ⟨p,r,y,v,hy ⟨u,B,hB,ub,l⟩⟩
  refine ⟨f,g,fun i hi => ?_⟩
  obtain ⟨p,r,y,v,_,_,_,e⟩ := success i hi
  exact ⟨p,r,y,v,e⟩

end History

open Core.Names Core.Forcing Core.ForcingSyntax Core.Iterations Core.MACodes
  Core.MAStageTransfer Core.Reduction
open private valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private insertGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Iterations.Construction.cond Iterations.Construction.rel
  Iterations.Construction.fitsIff Iterations.Construction.carrierSet
  Iterations.Construction.orderSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations

namespace Build
open History
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

structure Setup (M : Type w) where
  C : Atomic.Codes
  N : Names.Codes
  c : Core.ClassRec.Rel 1
  o : M
  l : M
  k : M
  f : M
  r : M
  z : M
  u : M
  X : M
  T : M
  co : M
  cr : M
  tr : M
  sr : M

local notation "G" => graphValue E
variable (E) (d : Setup M)

structure Ready : Prop where
  g : Ground E d.C d.N d.o d.l d.k
  plan : schedule E d.k d.f d.r
  zero : Omega.voidSet E d.z
  one : Omega.nextSet E d.z d.u
  zl : E d.z d.l
  codes : ∃ B, isProduct E d.l d.l B ∧ isProduct E B B d.X ∧ isCardOf E d.X d.l
  cohen : cohenCopy E d.o d.l d.z d.u d.co d.cr
  triv : Core.MAIteration.trivial E d.z d.tr d.sr
  tops : graphOn E d.T d.k ∧ ∀ i p t, isRestriction E d.T i p → G d.T i t → check E d.N p d.z t
  push : ∀ U P e, (∀ x y, G e x y → E y P) → translates E U P (G e) (trName E d.c e)
  tests : Tests E d.C d.N branchFormula d.o d.l d.z d.u

def shape (F Q S i P R : M) :=
  (∀ p, E p P ↔ Iterations.Construction.cond E d.C false d.o d.T Q F i p) ∧
  (∀ x, E x R ↔ Iterations.Construction.rel E d.C Q S F i P x)

def reps (P R B q p : M) :=
  (∀ x, E x B → isName E P x) ∧
  (∀ y x, E y d.l → check E d.N p y x → E x B) ∧
  ∀ v x, E v P → isName E P x → Atomic.test E d.C.member P R x q v →
    ∃ y, E y B ∧ Atomic.test E d.C.equal P R x y v

def useCode (i P R p q s cl t a n U : M) :=
  ∃ e m cu, (∀ x y, G e x y ↔ E x U ∧ E y P ∧ pad E d.T a i x y) ∧
    trName E d.c e n m ∧ check E d.N p d.u cu ∧
    forces E d.C P R Set.univ ![m,cl,t,cu,q,s] (parse branchFormula) Fin.elim0 p

def planAt (F L i P R p q s cl t : M) :=
  ((∃ j, G d.r j i) → check E d.N p d.co q ∧ check E d.N p d.cr s) ∧
  ((¬ ∃ j, G d.r j i) → (¬ ∃ j, G d.f j i) →
     check E d.N p d.tr q ∧ check E d.N p d.sr s) ∧
  ∀ a j h n U V B, assigned E d.f a j i → G L a h → G h j n →
    stage E F a U V B → useCode E d i P R p q s cl t a n U

def good (F L i P R B q s h : M) :=
  listing E d.N d.T d.l d.k i P R d.X h ∧
  ∃ p t cw cl, isRestriction E d.T i p ∧ G d.T i t ∧ check E d.N p d.o cw ∧
    check E d.N p d.l cl ∧ Safe E d.C P R q s t cl cw ∧ reps E d P R B q p ∧
    planAt E d F L i P R p q s cl t

def rowAt (F Q S L i w q s h : M) :=
  (∀ x, G F i x ↔ x = w) ∧ (∀ x, G Q i x ↔ x = q) ∧
  (∀ x, G S i x ↔ x = s) ∧ ∀ x, G L i x ↔ x = h

def agrees (g F Q S L : M) :=
  ∀ i y w q s h, G g i y → record E w q s h y → rowAt E F Q S L i w q s h

def entry (P R B w : M) := ∃ b, kuratowski E P R b ∧ kuratowski E b B w

/-- One row stores the stage with its representatives, the two iterand
names and the listing. Only earlier rows of the four graphs are consulted. -/
def rule (i g y : M) :=
  ∃ F Q S L P R B w q s h, agrees E g F Q S L ∧ record E w q s h y ∧
    entry E P R B w ∧ shape E d F Q S i P R ∧ good E d F L i P R B q s h

variable {E d} {F Q S L g i y w q s h P R B t p j a b : M}

theorem rowUnique (H : modelsZF E) {w' q' s' h' : M}
    (r : record E w q s h y) (r' : record E w' q' s' h' y) :
    w = w' ∧ q = q' ∧ s = s' ∧ h = h' := by
  obtain ⟨_,_,k,l,m⟩ := r
  obtain ⟨_,_,u,v,n⟩ := r'
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H m n
  have e := Arithmetic.coords H k u
  exact ⟨e.1,e.2,Arithmetic.coords H l v⟩

theorem column (H : modelsZF E) (hist : completed E (rule E d) i g)
    (f : M → M → M → M → M)
    (df : Reflection.D E (fun v : Bool → M =>
      ∃ y w q s h, G g (v true) y ∧ record E w q s h y ∧ v false = f w q s h)) :
    ∃ F, graphOn E F i ∧ ∀ j y w q s h, G g j y → record E w q s h y → G F j (f w q s h) := by
  let W := fun j z => ∃ y w q s h, G g j y ∧ record E w q s h y ∧ z = f w q s h
  obtain ⟨n,φ,u,hu⟩ := D.binary (R := W) df
  have tot (j) (hj : E j i) : ∃! z, instanceRel E φ u j z := by
    simp only [hu]
    obtain ⟨_,_,y,m,_,_,_,_,_,_,_,w,q,s,h,_,r,_⟩ := hist.2 j hj
    refine ⟨_,⟨y,w,q,s,h,m,r,rfl⟩,?_⟩
    rintro _ ⟨_,_,_,_,_,l,r',rfl⟩
    obtain rfl := (hist.1.1.2 j hj).unique l m
    obtain ⟨rfl,rfl,rfl,rfl⟩ := rowUnique H r' r
    rfl
  obtain ⟨F,⟨gf,e⟩,_⟩ := exactGraph E H φ u i tot
  exact ⟨F,gf,fun j y w q s h m r => (e _ _).mpr
    ⟨(hist.1.1.1 j).mpr ⟨y,m⟩,(hu _ _).mpr ⟨y,w,q,s,h,m,r,rfl⟩⟩⟩

theorem single {f a x : M} (gf : graphOn E f a) (m : G f i x) :
    ∀ z, G f i z ↔ z = x := fun _z =>
  ⟨fun h => (gf.1.2 i ((gf.1.1 i).mpr ⟨x,m⟩)).unique h m,fun h => h.symm ▸ m⟩

theorem columns (H : modelsZF E) (hist : completed E (rule E d) i g) :
    ∃ F Q S L, graphOn E F i ∧ graphOn E Q i ∧ graphOn E S i ∧ graphOn E L i ∧
      agrees E g F Q S L := by
  obtain ⟨F,gf,m⟩ := column H hist (fun w _ _ _ => w) (by
    unfold record
    with_reducible repeat' basicCode)
  obtain ⟨Q,gq,n⟩ := column H hist (fun _ q _ _ => q) (by
    unfold record
    with_reducible repeat' basicCode)
  obtain ⟨S,gs,o⟩ := column H hist (fun _ _ s _ => s) (by
    unfold record
    with_reducible repeat' basicCode)
  obtain ⟨L,gl,t⟩ := column H hist (fun _ _ _ h => h) (by
    unfold record
    with_reducible repeat' basicCode)
  refine ⟨F,Q,S,L,gf,gq,gs,gl,?_⟩
  intro j y w q s h l r
  exact ⟨single gf (m _ _ _ _ _ _ l r),single gq (n _ _ _ _ _ _ l r),
    single gs (o _ _ _ _ _ _ l r),single gl (t _ _ _ _ _ _ l r)⟩

def sameBefore (E : M → M → Prop) (i F F' : M) :=
  ∀ j, E j i → ∀ v, graphValue E F j v ↔ graphValue E F' j v

variable {F' Q' S' L' : M}
theorem sameStage (same : sameBefore E i F F') (hj : E j i) (P R B : M) :
    stage E F j P R B ↔ stage E F' j P R B := by
  simp only [stage,same j hj]

theorem shape.move (m : shape E d F Q S i P R)
    (ef : sameBefore E i F F') (eq : sameBefore E i Q Q') (es : sameBefore E i S S') :
    shape E d F' Q' S' i P R := by
  constructor
  · intro p
    refine (m.1 p).trans (and_congr_right' (and_congr_right' (forall_congr' ?_)))
    intro j
    apply imp_congr_right
    intro hj
    simp only [legal,sameStage ef hj,eq j hj]
  intro z
  rw [m.2]
  unfold Iterations.Construction.rel
  refine exists_congr fun p => exists_congr fun q =>
    and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' ?_)))
  intro j
  apply imp_congr_right
  intro hj
  simp only [compares,sameStage ef hj,eq j hj,es j hj]

theorem good.move (m : good E d F L i P R B q s h) (rd : Ready E d)
    (ef : sameBefore E i F F') (el : sameBefore E i L L') :
    good E d F' L' i P R B q s h := by
  obtain ⟨l,p,t,cw,cl,r,g,c,e,v,b,k,u,j⟩ := m
  refine ⟨l,p,t,cw,cl,r,g,c,e,v,b,k,u,?_⟩
  intro a x y n U V D m z w l
  have ai := rd.plan.2.2.1 a x i m
  exact j a x y n U V D m ((el a ai y).mpr z) w ((sameStage ef ai U V D).mpr l)

theorem entry.eq {U V D : M} (H : modelsZF E)
    (m : entry E P R B w) (n : entry E U V D w) : P = U ∧ R = V ∧ B = D := by
  obtain ⟨_,a,b⟩ := m
  obtain ⟨_,c,e⟩ := n
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H b e
  exact ⟨(Arithmetic.coords H a c).1,(Arithmetic.coords H a c).2,rfl⟩

theorem readRow (rd : Ready E d) (hi : isOrdSet E i) (hist : completed E (rule E d) i g)
    (m : agrees E g F Q S L) (hj : E j i) :
    ∃ P R B q s h, stage E F j P R B ∧ G Q j q ∧ G S j s ∧ G L j h ∧
      shape E d F Q S j P R ∧ good E d F L j P R B q s h := by
  obtain ⟨v,r,y,gy,F₀,Q₀,S₀,L₀,P,R,B,w,q,s,h,t,e,⟨b,a,u⟩,c,k⟩ := hist.2 j hj
  obtain ⟨wf,qf,sf,hf⟩ := m _ _ _ _ _ _ gy e
  have same : sameBefore E j F₀ F ∧ sameBefore E j Q₀ Q ∧
      sameBefore E j S₀ S ∧ sameBefore E j L₀ L := by
    have l (x) (hx : E x j) :
        (∀ z, G F₀ x z ↔ G F x z) ∧ (∀ z, G Q₀ x z ↔ G Q x z) ∧
          (∀ z, G S₀ x z ↔ G S x z) ∧ ∀ z, G L₀ x z ↔ G L x z := by
      have xi := hi.1 j hj x hx
      obtain ⟨_,_,z,gz,_,_,_,_,_,_,_,w',q',s',h',_,e',_⟩ := hist.2 x xi
      obtain ⟨u₁,u₂,u₃,u₄⟩ := t _ _ _ _ _ _ ((subValue rd.g.zf r).mpr ⟨hx,gz⟩) e'
      obtain ⟨v₁,v₂,v₃,v₄⟩ := m _ _ _ _ _ _ gz e'
      exact ⟨fun z => (u₁ z).trans (v₁ z).symm,fun z => (u₂ z).trans (v₂ z).symm,
        fun z => (u₃ z).trans (v₃ z).symm,fun z => (u₄ z).trans (v₄ z).symm⟩
    exact ⟨fun x hx => (l x hx).1,fun x hx => (l x hx).2.1,
      fun x hx => (l x hx).2.2.1,fun x hx => (l x hx).2.2.2⟩
  exact ⟨P,R,B,q,s,h,⟨w,b,(wf w).mpr rfl,a,u⟩,(qf q).mpr rfl,(sf s).mpr rfl,(hf h).mpr rfl,
    c.move same.1 same.2.1 same.2.2.1,k.move rd same.1 same.2.2.2⟩

theorem stageEq (H : modelsZF E) {U V D : M} (gf : graphOn E F b)
    (m : stage E F i P R B) (n : stage E F i U V D) : P = U ∧ R = V ∧ B = D := by
  obtain ⟨_,a,l,u,v⟩ := m
  obtain ⟨_,c,r,p,q⟩ := n
  obtain rfl := (single gf r _).mp l
  exact entry.eq H ⟨a,u,v⟩ ⟨c,p,q⟩

structure Diagram (E : M → M → Prop) (d : Setup M) (i g F Q S L : M) : Prop where
  tab : agrees E g F Q S L
  dom : ∃ b, Omega.nextSet E i b ∧ graphOn E F b
  gq : graphOn E Q i
  gs : graphOn E S i
  gl : graphOn E L i
  full : ∀ j, E j i ∨ j = i → ∃ P R B, stage E F j P R B
  form : ∀ j P R B, stage E F j P R B → shape E d F Q S j P R
  data : ∀ j P R B, E j i → stage E F j P R B →
    ∃ q s h, graphValue E Q j q ∧ graphValue E S j s ∧ graphValue E L j h ∧ good E d F L j P R B q s h

/-- Add the terminal forcing of the prefix. It needs neither a listing
nor an iterand, so the empty set can serve as its representative set. -/
theorem diagram (rd : Ready E d) (hi : isOrdSet E i) (hist : completed E (rule E d) i g) :
    ∃ F Q S L, Diagram E d i g F Q S L := by
  have H := rd.g.zf
  obtain ⟨A,Q,S,L,ga,gq,gs,gl,m⟩ := columns H hist
  obtain ⟨P,hp⟩ := Iterations.Construction.carrierSet H d.C false d.o d.T Q A i
  obtain ⟨R,hr⟩ := Iterations.Construction.orderSet H d.C Q S A i P
  obtain ⟨b,hb,_⟩ := pairExists E H P R
  obtain ⟨w,hw,_⟩ := pairExists E H b d.z
  obtain ⟨a,_,ha⟩ := HierarchyProof.successorOrd H hi
  obtain ⟨F,gf,sub,v⟩ := insertGraph H ga (noSelf H i) ha w
  have st : stage E F i P R d.z := ⟨w,b,v,hb,hw⟩
  have t : agrees E g F Q S L := by
    intro j y w q s h gy e
    obtain ⟨f,x⟩ := m _ _ _ _ _ _ gy e
    exact ⟨single gf (valSub sub ((f w).mpr rfl)),x⟩
  have atj {j} (hj : E j i) := readRow rd hi hist t hj
  refine ⟨F,Q,S,L,t,⟨a,ha,gf⟩,gq,gs,gl,?_,?_,?_⟩
  · rintro j (hj|rfl)
    · obtain ⟨U,V,B,_,_,_,s,_⟩ := atj hj
      exact ⟨U,V,B,s⟩
    exact ⟨P,R,d.z,st⟩
  · intro j U V B s
    have s0 := s
    obtain ⟨w,_,e,_⟩ := s0
    have ja := (ha j).mp ((gf.1.1 j).mpr ⟨w,e⟩)
    rcases ja with h|rfl
    · obtain ⟨_,_,_,_,_,_,s',_,_,_,shape',_⟩ := atj h
      obtain ⟨rfl,rfl,_⟩ := stageEq H gf s s'
      exact shape'
    obtain ⟨rfl,rfl,_⟩ := stageEq H gf s st
    apply shape.move (F := A) (Q := Q) (S := S) ⟨hp,hr⟩ _ (fun _ _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl)
    intro j hj x
    obtain ⟨y,e⟩ := (ga.1.1 j).mp hj
    exact (single ga e x).trans (single gf (valSub sub e) x).symm
  intro j U V B hj s
  obtain ⟨_,_,_,q,s',h,u,l,r,v',_,d'⟩ := atj hj
  obtain ⟨rfl,rfl,rfl⟩ := stageEq H gf s u
  exact ⟨q,s',h,l,r,v',d'⟩

variable {T : M}

/-- Restriction of the top function does not affect support on an earlier graph. -/
theorem smallIff (H : modelsZF E) (r : isRestriction E d.T i T)
    (sub : setIncl E j i) (gp : graphOn E p j) :
    small E false d.T p ↔ small E false T p := by
  have h (a x) (v : G p a x) : G d.T a x ↔ G T a x :=
    ((subValue H r).trans (and_iff_right (sub a ((gp.1.1 a).mpr ⟨x,v⟩)))).symm
  unfold small
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_left' (forall_congr' fun a => ?_)
  exact iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun v => not_congr (h a x v))

theorem eqTop (H : modelsZF E) (sub : setIncl E j i) (r : isRestriction E d.T i T)
    (u : isRestriction E T j p) (v : isRestriction E d.T j t) : p = t :=
  (existsRestriction E H T j).unique u (nested H sub r v)

theorem verify (rd : Ready E d) (hi : isOrdSet E i) (ik : setIncl E i d.k)
    (m : Diagram E d i g F Q S L) (r : isRestriction E d.T i T) :
    iteration E d.C d.N d.l i Q S T F ∧ cccFactors E d.C d.N d.o i Q S F ∧
      Results E d.C F Q S T ∧ allCcc E F := by
  have H := rd.g.zf
  have gt := restrOn H rd.tops.1 ik r
  have inp : inputs E i Q S T := ⟨m.gq,m.gs,gt⟩
  have facts {j P R B q s t} (a : stage E F j P R B) (b : G Q j q)
      (c : G S j s) (e : G T j t) :
      ∃ p cw cl, isRestriction E T j p ∧ check E d.N p d.o cw ∧ check E d.N p d.l cl ∧
        Safe E d.C P R q s t cl cw ∧ reps E d P R B q p := by
    obtain ⟨ji,v⟩ := (subValue H r).mp e
    obtain ⟨_,_,_,l,z,_,_,p,t',cw,cl,u,v',wo,wl,safe,reps,_⟩ := m.data j P R B ji a
    obtain rfl := (single m.gq l _).mp b
    obtain rfl := (single m.gs z _).mp c
    obtain rfl := (single rd.tops.1 v' _).mp v
    exact ⟨p,cw,cl,nested H (hi.1 j ji) r u,wo,wl,safe,reps⟩
  have sys : System E d.C false i Q S T F := by
    refine ⟨m.dom,m.full,?_,fun j P R B a => (m.form j P R B a).2,?_⟩
    · intro j P R B a p
      have sub : setIncl E j i := by
        obtain ⟨z,n,gz⟩ := m.dom
        obtain ⟨w,_,v,_⟩ := a
        rcases (n j).mp ((gz.1.1 j).mpr ⟨w,v⟩) with e|rfl
        · exact hi.1 j e
        exact fun _ => id
      refine ((m.form j P R B a).1 p).trans (and_congr_right fun gp =>
        and_congr_left' ((Iterations.Construction.fitsIff H rd.g.omega).trans (smallIff H r sub gp)))
    intro j P R B q s t a b c e _ _
    obtain ⟨p,_,_,u,_,_,_,re⟩ := facts a b c e
    have ji := (subValue H r).mp e
    obtain ⟨v,hv,_⟩ := existsRestriction E H d.T j
    obtain rfl := eqTop H (hi.1 j ji.1) r u hv
    exact ⟨re.2.1 _ _ rd.zl (rd.tops.2 _ _ _ hv ji.2),re.1,re.2.2⟩
  have fac : factors E d.C F Q S T := by
    intro j P R B q s t a b c e _ _
    obtain ⟨_,_,_,_,_,_,u,_⟩ := facts a b c e
    exact u.1
  have code : Core.MADensity.coded E d.N d.C F Q T d.l := by
    intro j P R B q t p a b e u
    obtain ⟨ji,v⟩ := (subValue H r).mp e
    obtain ⟨s,c⟩ := (m.gs.1.1 j).mp ji
    obtain ⟨p',_,cl,u',_,wl,y,re⟩ := facts a b c e
    obtain rfl := (existsRestriction E H T j).unique u' u
    obtain ⟨x,hx,_⟩ := existsRestriction E H d.T j
    obtain rfl := eqTop H (hi.1 j ji) r u' hx
    refine ⟨⟨d.z,rd.zero,rd.tops.2 _ _ _ hx v⟩,re.2.1,?_⟩
    intro z hz
    obtain rfl := ((rd.g.names.2.2.1 _).1 d.l).unique wl hz
    exact y.2.2
  have res := Iterations.verification E H rd.g.ac d.C rd.g.valid false i Q S T F hi inp sys fac
  have cc : cccFactors E d.C d.N d.o i Q S F := by
    intro j P R B q s ji a b c
    obtain ⟨t,e⟩ := (gt.1.1 j).mp ji
    obtain ⟨p,cw,_,u,wo,_,y,_⟩ := facts a b c e
    obtain ⟨_,w,top,l⟩ := res.pre j P R B a
    obtain rfl := (existsRestriction E H T j).unique l u
    exact ⟨_,cw,top,wo,y.2.1⟩
  exact ⟨⟨hi,inp,sys,fac,code⟩,cc,res,FiniteSupport.preservation E H rd.g.ac
    d.C d.N rd.g.valid rd.g.names i Q S T F d.o hi inp sys fac rd.g.omega cc⟩

theorem listingFull (H : modelsZF E) (hi : isOrdSet E i) (r : isRestriction E d.T i T)
    (sys : System E d.C false i Q S T F) (st : stage E F i P R B)
    (l : listing E d.N T d.l d.k i P R d.X h) :
    listing E d.N d.T d.l d.k i P R d.X h := by
  obtain ⟨g,D,u,e,w⟩ := l
  refine ⟨g,D,u,e,fun n => (w n).trans ?_⟩
  have same {a b} (sub : setIncl E a i) : isRestriction E T a b ↔ isRestriction E d.T a b := by
    refine ⟨fun hb => ?_,nested H sub r⟩
    obtain ⟨v,m,_⟩ := existsRestriction E H d.T a
    exact (eqTop H sub r hb m).symm ▸ m
  have lit {p} (hp : E p P) :
      Core.MADensity.resolved E d.N T d.l p ↔ Core.MADensity.resolved E d.N d.T d.l p := by
    refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun v => ?_
    have ai := (((sys.carrier _ _ _ _ st p).mp hp).1.1.1 a).mpr ⟨x,v⟩
    exact exists_congr fun _ => exists_congr fun _ => and_congr_left' (same (hi.1 a ai))
  refine and_congr_right' (exists_congr fun _ => and_congr (same (fun _ => id))
    (and_congr_left' (forall_congr' fun _ => imp_congr_right fun _ => ?_)))
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' (and_congr_right fun hp => and_congr_left' (lit hp)))

theorem indices {k f r : M} (H : modelsZF E) (plan : schedule E k f r)
    (m : G f b i) : ∃ a j, E a i ∧ E j k ∧ assigned E f a j i ∧
      ∀ x y, assigned E f x y i → a = x ∧ j = y := by
  obtain ⟨⟨D,hd,g⟩,_,t,_⟩ := plan
  obtain ⟨a,_,j,hj,w⟩ := (hd b).mp ((g.1.1.1 b).mpr ⟨i,m⟩)
  have l : assigned E f a j i := ⟨b,w,m⟩
  refine ⟨a,j,t _ _ _ l,hj,l,?_⟩
  rintro x y ⟨v,u,e⟩
  obtain rfl := g.2.2 b v i m e
  exact Arithmetic.coords H w u

theorem selectPair (rd : Ready E d) (_ik : E i d.k)
    (m : Diagram E d i g F Q S L) (r : isRestriction E d.T i T)
    (res : Results E d.C F Q S T) (st : stage E F i P R B)
    (pre : isPreorder E P R) (top : greatest E P R T)
    {cw cl : M} (wo : check E d.N T d.o cw) (wl : check E d.N T d.l cl)
    (wz : check E d.N T d.z t) :
    ∃ q s, Safe E d.C P R q s t cl cw ∧ planAt E d F L i P R T q s cl t := by
  have H := rd.g.zf
  have tests := rd.tests P R T cw cl t pre top (rd.g.valid P R pre) wo wl wz
  have ck := (rd.g.names.2.2.1 T).1
  by_cases used : ∃ b, G d.f b i
  · obtain ⟨b,fb⟩ := used
    obtain ⟨a,j,ai,jk,asgn,uniq⟩ := indices H rd.plan fb
    obtain ⟨U,V,D,sa⟩ := m.full a (.inl ai)
    obtain ⟨_,_,h,_,_,lh,list,_⟩ := m.data a U V D ai sa
    obtain ⟨n,hn⟩ := (list.1.1.1 j).mp jk
    obtain ⟨gh,A,ran,_,all⟩ := list
    have nn := ((all n).mp ((ran n).mpr ⟨j,hn⟩)).1
    obtain ⟨e,_,_,emb,_⟩ := res.project _ _ _ _ _ _ _ _ sa st (.inl ai)
    have ep (x y) : G e x y ↔ E x U ∧ E y P ∧ pad E d.T a i x y := by
      refine (emb x y).trans (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
      exact forall_congr' fun k => imp_congr_right fun ki => imp_congr_right fun _ =>
        forall_congr' fun z => iff_congr Iff.rfl ((subValue H r).trans (and_iff_right ki))
    have tr := rd.push U P e (fun x y h => ((ep x y).mp h).2.1)
    obtain ⟨v,nv,_⟩ := tr.1 n
    obtain ⟨cu,wu,_⟩ := ck d.u
    obtain ⟨q,s,force,safe⟩ := tests.2 v cu (tr.2 n v nn nv).1 wu
    refine ⟨q,s,safe,?_,fun _ no => (no ⟨b,fb⟩).elim,?_⟩
    · rintro ⟨x,m⟩
      exact (rd.plan.2.2.2 b x i fb m).elim
    intro a' j' h' n' U' V' B' t l u k
    obtain ⟨rfl,rfl⟩ := uniq _ _ t
    obtain rfl := (single m.gl lh _).mp l
    obtain rfl := (single gh hn _).mp u
    obtain ⟨_,_,gg⟩ := m.dom
    obtain ⟨rfl,_,_⟩ := stageEq H gg sa k
    exact ⟨e,v,cu,ep,nv,wu,force⟩
  have no (a j) (l : assigned E d.f a j i) : False := by
    obtain ⟨b,_,e⟩ := l
    exact used ⟨b,e⟩
  by_cases reserve : ∃ j, G d.r j i
  · obtain ⟨q,cq,_⟩ := ck d.co
    obtain ⟨s,cs,_⟩ := ck d.cr
    exact ⟨q,s,tests.1 _ _ _ _ cq cs (.inl rd.cohen),fun _ => ⟨cq,cs⟩,
      fun h => (h reserve).elim,fun a j _ _ _ _ _ l => (no a j l).elim⟩
  obtain ⟨q,cq,_⟩ := ck d.tr
  obtain ⟨s,cs,_⟩ := ck d.sr
  exact ⟨q,s,tests.1 _ _ _ _ cq cs (.inr rd.triv),fun h => (reserve h).elim,
    fun _ _ => ⟨cq,cs⟩,fun a j _ _ _ _ _ l => (no a j l).elim⟩

/-- First verify the prefix and its ccc, then enumerate its names and
select the next iterand. Include all literal names below ω₁ among the
representatives to keep the iteration coded. -/
theorem progressStep (rd : Ready E d) (i : M) (ik : E i d.k)
    (g : M) (hist : completed E (rule E d) i g) : ∃ y, rule E d i g y := by
  have H := rd.g.zf
  have hi := ordMember rd.g.second.2.1.1 ik
  obtain ⟨F,Q,S,L,m⟩ := diagram rd hi hist
  obtain ⟨T,r,_⟩ := existsRestriction E H d.T i
  obtain ⟨it,_,res,cc⟩ := verify rd hi (rd.g.second.2.1.1.1 i ik) m r
  obtain ⟨P,R,D,st⟩ := m.full i (.inr rfl)
  obtain ⟨pre,p,top,rp⟩ := res.pre _ _ _ _ st
  have e : p = T := (existsRestriction E H T i).unique rp
    (fun z => ⟨fun l => ⟨l, it.2.1.2.2.2 z l⟩,And.left⟩)
  subst p
  obtain ⟨_,_,_,card⟩ := rd.codes
  obtain ⟨h,list⟩ := (MACodes.stageNames E d.C d.N d.o d.l d.k rd.g i Q S T F it i P R D d.X st
    ik (cc _ _ _ _ st) (sizeInjections H card.2.1).1).1
  obtain ⟨t,gt⟩ := (rd.tops.1.1.1 i).mp ik
  obtain ⟨cw,wo,_⟩ := (rd.g.names.2.2.1 T).1 d.o
  obtain ⟨cl,wl,_⟩ := (rd.g.names.2.2.1 T).1 d.l
  obtain ⟨q,s,safe,plan⟩ := selectPair rd ik m r res st pre top wo wl (rd.tops.2 _ _ _ r gt)
  obtain ⟨X,hX,_⟩ := existsDomain E H cl
  obtain ⟨B,names,inc,cov⟩ := (Mixing.ground E H rd.g.ac d.C P R pre
    (rd.g.valid _ _ pre)).2.2 q X safe.1.carrier
  have re : reps E d P R B q T := by
    refine ⟨names,?_,?_⟩
    · intro y x hy hx
      obtain ⟨z,k,_⟩ := pairExists E H x T
      exact inc x ((hX x).mpr ⟨T,z,((rd.g.names.2.2.1 T).2 d.l cl wl z).mpr
        ⟨y,hy,x,hx,k⟩,k⟩) (checkName H rd.g.names top.1 hx)
    intro v x hv nx l
    obtain ⟨y,hy,e,_⟩ := cov x v nx hv l
    exact ⟨y,hy,e⟩
  obtain ⟨b,hb,_⟩ := pairExists E H P R
  obtain ⟨w,hw,_⟩ := pairExists E H b B
  obtain ⟨x,hx,_⟩ := pairExists E H w q
  obtain ⟨v,hv,_⟩ := pairExists E H s h
  obtain ⟨y,hy,_⟩ := pairExists E H x v
  exact ⟨y,F,Q,S,L,P,R,B,w,q,s,h,m.tab,⟨x,v,hx,hv,hy⟩,⟨b,hb,hw⟩,m.form _ _ _ _ st,
    listingFull H hi r it.2.2.1 st list,T,t,cw,cl,r,gt,wo,wl,safe,re,plan⟩

theorem construct (rd : Ready E d) (dr : DefStep E (rule E d)) :
    ∃ L Q S F, Core.MAIteration.Construction E d.C d.N branchFormula d.o d.l d.k
      d.f d.r d.z d.u d.X L Q S d.T F ∧ allCcc E F := by
  have H := rd.g.zf
  have hk := rd.g.second.2.1.1
  obtain ⟨g,hg⟩ := chooseSteps H rd.g.ac hk dr (progressStep rd)
  obtain ⟨F,Q,S,L,m⟩ := diagram rd hk hg
  have r : isRestriction E d.T d.k d.T :=
    fun z => ⟨fun e => ⟨e,rd.tops.1.2 z e⟩,And.left⟩
  obtain ⟨it,fac,_,cc⟩ := verify rd hk (fun _ => id) m r
  have plan {i P R B p q s} (st : stage E F i P R B) (res : isRestriction E d.T i p)
      (vq : G Q i q) (vs : G S i s) :
      ∃ cl t, check E d.N p d.l cl ∧ check E d.N p d.z t ∧ planAt E d F L i P R p q s cl t := by
    obtain ⟨_,_,_,w,y,_,_,p',t,_,cl,h',v,_,wl,_,_,u⟩ :=
      m.data _ _ _ _ ((m.gq.1.1 i).mpr ⟨_,vq⟩) st
    obtain rfl := (single m.gq w _).mp vq
    obtain rfl := (single m.gs y _).mp vs
    obtain rfl := (existsRestriction E H d.T i).unique res h'
    exact ⟨cl,t,wl,rd.tops.2 _ _ _ res v,u⟩
  refine ⟨L,Q,S,F,⟨rd.plan,rd.zero,rd.one,rd.codes,it,m.gl,?_,fac,?_,?_,?_⟩,cc⟩
  · intro i P R B h st l
    obtain ⟨_,_,_,_,_,v,u,_⟩ := m.data _ _ _ _ ((m.gl.1.1 i).mpr ⟨_,l⟩) st
    exact (single m.gl v _).mp l ▸ u
  · intro i b P R D t q s w st r v z
    obtain ⟨_,_,_,_,l,_⟩ := plan st r v z
    exact ⟨d.co,d.cr,rd.cohen,l ⟨i,w⟩⟩
  · intro b P R D t q s w y st r v z
    obtain ⟨_,_,_,_,_,l,_⟩ := plan st r v z
    exact ⟨d.tr,d.sr,rd.triv,l w y⟩
  intro a i b h n U V B P R D p q s a' l u sa st r v z
  obtain ⟨cl,t,wl,wz,_,_,test⟩ := plan st r v z
  obtain ⟨e,y,cu,pad,tr,wu,f⟩ := test a i h n U V B a' l u sa
  exact ⟨e,d.c,y,cl,t,cu,pad,rd.push U P e (fun x y h => ((pad x y).mp h).2.1),tr,wl,wz,wu,f⟩

namespace Code
open Iterations.Construction SyntaxProof NameProof FormulaTruth HierarchyProof
open private Iterations.Construction.cond condF condReal Iterations.Construction.rel relF relReal edgeCode
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
open private nameAt defines from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameCode useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

theorem nameD {x0 x1 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1)
    : D E (fun v => isName E (x0 v) (x1 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  refine ⟨Fin 2,inferInstance,app nameCode Fin.elim0 0 1,![a0,a1],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1]
  exact nameAt _ _ _

theorem testD (T : Atomic.Test) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => Atomic.test E T (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  refine ⟨Fin 5,inferInstance,T,![a0,a1,a2,a3,a4],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4]
  unfold Atomic.test
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

theorem checkD (N : Names.Codes) {x0 x1 x2 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2)
    : D E (fun v => check E N (x0 v) (x1 v) (x2 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  refine ⟨Fin 3,inferInstance,useOne N.checkF 0 1 2,![a0,a1,a2],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2]
  exact oneReal _ _ _ _ _

theorem trD (c : ClassRec.Rel 1) {x0 x1 x2 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2)
    : D E (fun v => trName E c (x0 v) (x1 v) (x2 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  refine ⟨Fin 3,inferInstance,useOne c 0 1 2,![a0,a1,a2],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2]
  exact oneReal _ _ _ _ _

theorem condD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5)
    : D E (fun v => Iterations.Construction.cond E C false (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  refine ⟨Fin 6,inferInstance,condF C false 0 1 2 3 4 5,![a0,a1,a2,a3,a4,a5],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4,← e5]
  exact condReal _ _ _ _ _ _ _ _ _

theorem relD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5)
    : D E (fun v => Iterations.Construction.rel E C (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨e,he⟩ := edgeCode E C
  refine ⟨Fin 6,inferInstance,relF e 0 1 2 3 4 5,![a0,a1,a2,a3,a4,a5],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4,← e5]
  exact relReal he _ _ _ _ _ _ _

theorem edgeD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 x6 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6)
    : D E (fun v => Core.TwoStep.below E C (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v) (x6 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  obtain ⟨e,he⟩ := edgeCode E C
  refine ⟨Fin 7,inferInstance,e,![a0,a1,a2,a3,a4,a5,a6],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4,← e5,← e6]
  exact he _

theorem numberD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5)
    : D E (fun v => forces E C (x0 v) (x1 v) Set.univ ![(x2 v),(x3 v),(x4 v)] (.ex Core.Successor.number) Fin.elim0 (x5 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨f,hf⟩ := defines.{w} C (.ex Core.Successor.number) (β := Fin 6) 0 1 5 ⊤ ![2,3,4] Fin.elim0
  refine ⟨Fin 6,inferInstance,f,![a0,a1,a2,a3,a4,a5],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4,← e5]
  have h := hf E (Sum.elim v id ∘ ![a0,a1,a2,a3,a4,a5])
  rw [topGuard, Subsingleton.elim ((Sum.elim v id ∘ ![a0,a1,a2,a3,a4,a5]) ∘
    (Fin.elim0 : Fin 0 → Fin 6)) (Fin.elim0 : Fin 0 → M)] at h
  refine h.trans (iff_of_eq ?_)
  congr 1
  funext j
  fin_cases j <;> rfl

theorem branchD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 x6 x7 x8 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6) (h7 : Slot x7)
    (h8 : Slot x8)
    : D E (fun v => forces E C (x0 v) (x1 v) Set.univ ![(x2 v),(x3 v),(x4 v),(x5 v),(x6 v),(x7 v)] (parse branchFormula) Fin.elim0 (x8 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  obtain ⟨a7,e7⟩ := h7
  obtain ⟨a8,e8⟩ := h8
  obtain ⟨f,hf⟩ := defines.{w} C (parse branchFormula) (β := Fin 9) 0 1 8 ⊤ ![2,3,4,5,6,7] Fin.elim0
  refine ⟨Fin 9,inferInstance,f,![a0,a1,a2,a3,a4,a5,a6,a7,a8],?_⟩
  intro v
  dsimp only
  rw [← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8]
  have h := hf E (Sum.elim v id ∘ ![a0,a1,a2,a3,a4,a5,a6,a7,a8])
  rw [topGuard, Subsingleton.elim ((Sum.elim v id ∘ ![a0,a1,a2,a3,a4,a5,a6,a7,a8]) ∘
    (Fin.elim0 : Fin 0 → Fin 9)) (Fin.elim0 : Fin 0 → M)] at h
  refine h.trans (iff_of_eq ?_)
  congr 1
  funext j
  fin_cases j <;> rfl

local macro "atomCode" : tactic =>
  `(tactic| first
    | basicCode | apply nameD | apply testD | apply checkD | apply trD
    | apply condD | apply relD | apply edgeD | apply numberD | apply branchD)

theorem agreesD {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => agrees E (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, agrees, rowAt, record]
  with_reducible repeat' first | atomCode

theorem shapeD (d : Setup M) {x0 x1 x2 x3 x4 x5 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5)
    : D E (fun v => shape E d (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, shape]
  with_reducible repeat' first | atomCode

theorem repsD (d : Setup M) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => reps E d (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, reps]
  with_reducible repeat' first | atomCode

theorem niceD (d : Setup M) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => nice E d.N d.T d.l (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, nice, Core.MADensity.resolved, Core.MADensity.literal, antichain, Omega.incl, Ne, incompatible, compatible, stronger]
  with_reducible repeat' first | atomCode

theorem listingD (d : Setup M) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => listing E d.N d.T d.l d.k (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, listing, isRange, injectsInto]
  with_reducible repeat' first | apply niceD | atomCode

theorem useD (d : Setup M) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6) (h7 : Slot x7)
    (h8 : Slot x8) (h9 : Slot x9) (h10 : Slot x10)
    : D E (fun v => useCode E d (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v) (x6 v) (x7 v) (x8 v) (x9 v) (x10 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  obtain ⟨a7,e7⟩ := h7
  obtain ⟨a8,e8⟩ := h8
  obtain ⟨a9,e9⟩ := h9
  obtain ⟨a10,e10⟩ := h10
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, useCode, pad]
  with_reducible repeat' first | atomCode

theorem planD (d : Setup M) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6) (h7 : Slot x7)
    (h8 : Slot x8) (h9 : Slot x9)
    : D E (fun v => planAt E d (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v) (x6 v) (x7 v) (x8 v) (x9 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  obtain ⟨a7,e7⟩ := h7
  obtain ⟨a8,e8⟩ := h8
  obtain ⟨a9,e9⟩ := h9
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, planAt, assigned, stage]
  with_reducible repeat' first | apply useD | atomCode

theorem factorIff {C : Atomic.Codes} {P R q s t : M} :
    Core.TwoStep.Factor E C P R q s t ↔
    isName E P q ∧ isName E P s ∧ isName E P t ∧
    (∀ p, E p P → Atomic.test E C.member P R t q p) ∧
    (∀ p x, E p P → isName E P x → Atomic.test E C.member P R x q p →
      Core.TwoStep.below E C P R q s x t p) ∧
    (∀ p x, E p P → isName E P x → Atomic.test E C.member P R x q p →
      Core.TwoStep.below E C P R q s x x p) ∧
    ∀ p x y z, E p P → isName E P x → isName E P y → isName E P z →
      Atomic.test E C.member P R x q p → Atomic.test E C.member P R y q p →
      Atomic.test E C.member P R z q p → Core.TwoStep.below E C P R q s x y p →
      Core.TwoStep.below E C P R q s y z p → Core.TwoStep.below E C P R q s x z p :=
  ⟨fun f => ⟨f.carrier,f.order,f.top,f.mem,f.greatest,f.refl,f.trans⟩,
    fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem factorD (C : Atomic.Codes) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => Core.TwoStep.Factor E C (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, factorIff]
  with_reducible repeat' first | atomCode

theorem cccD (C : Atomic.Codes) {x0 x1 x2 x3 x4 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4)
    : D E (fun v => Core.Successor.forcedCcc E C (x0 v) (x1 v) (x2 v) (x3 v) (x4 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, Core.Successor.forcedCcc, Core.Successor.forcedAnti, stronger]
  with_reducible repeat' first | atomCode

theorem safeD (C : Atomic.Codes) {x0 x1 x2 x3 x4 x5 x6 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6)
    : D E (fun v => Safe E C (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v) (x6 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, Safe]
  with_reducible repeat' first | apply factorD | apply cccD | atomCode

theorem goodD (d : Setup M) {x0 x1 x2 x3 x4 x5 x6 x7 x8 : (α → M) → M}
    (h0 : Slot x0) (h1 : Slot x1) (h2 : Slot x2) (h3 : Slot x3)
    (h4 : Slot x4) (h5 : Slot x5) (h6 : Slot x6) (h7 : Slot x7)
    (h8 : Slot x8)
    : D E (fun v => good E d (x0 v) (x1 v) (x2 v) (x3 v) (x4 v) (x5 v) (x6 v) (x7 v) (x8 v)) := by
  obtain ⟨a0,e0⟩ := h0
  obtain ⟨a1,e1⟩ := h1
  obtain ⟨a2,e2⟩ := h2
  obtain ⟨a3,e3⟩ := h3
  obtain ⟨a4,e4⟩ := h4
  obtain ⟨a5,e5⟩ := h5
  obtain ⟨a6,e6⟩ := h6
  obtain ⟨a7,e7⟩ := h7
  obtain ⟨a8,e8⟩ := h8
  simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, good]
  with_reducible repeat' first | apply listingD | apply safeD | apply repsD | apply planD | atomCode

theorem ruleD (d : Setup M) : DefStep E (rule E d) := by
  intro α x y z hx hy hz
  obtain ⟨_,u⟩ := hx
  obtain ⟨_,v⟩ := hy
  obtain ⟨_,w⟩ := hz
  simp only [← u,← v,← w,rule,record,entry]
  with_reducible repeat' first | apply agreesD | apply shapeD | apply goodD | basicCode

end Code

theorem topSequence {k z : M} {N : Names.Codes}
    (H : modelsZF E) (hk : isOrdSet E k) (law : laws E N) :
    ∃ T, graphOn E T k ∧ ∀ i p t, isRestriction E T i p → graphValue E T i t →
      check E N p z t := by
  let S := fun (_ : M) p y => check E N p z y
  have d : DefStep E S := by
    intro α x y t _ hy ht
    exact Code.checkD N hy (paramSlot z) ht
  obtain ⟨T,g,r⟩ := run H hk d (fun _ p => (law.2.2.1 p).1 z)
  refine ⟨T,g,?_⟩
  intro i p t u v
  obtain ⟨a,b,y,w,l⟩ := r i ((g.1.1 i).mpr ⟨t,v⟩)
  obtain rfl := (existsRestriction E H T i).unique b u
  obtain rfl := (single g w _).mp v
  exact l

end Build

open private JointFoundations.FND02.Reduction.buildMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

/-- Construct the iteration inside the ground. Only the local test is transferred
from countable models. The schedule, listings and iterand names are ground sets. -/
theorem construction : construction_type.{w} := by
  refine ⟨branchFormula,branchCorrect,?_⟩
  intro A _ E C N o l k h
  obtain ⟨f,r,plan⟩ := scheduleExists E C N o l k h
  obtain ⟨z,zo,hz⟩ := h.omega.1.1
  obtain ⟨u,_,hu⟩ := h.omega.1.2 z zo
  have zl := h.first.2.1.1.1 o h.first.2.2.1 z zo
  obtain ⟨B,X,b,x,card,_⟩ := JointFoundations.FND02.Reduction.coding E h.zf h.ac
    o l z u h.omega h.first hz hu
  obtain ⟨co,cr,cohen,_⟩ := cohenExists h.zf h.ac h.omega h.first hz hu
  obtain ⟨tr,sr,triv⟩ := trivialExists h.zf z
  obtain ⟨T,tops⟩ := Build.topSequence (z := z) h.zf h.second.2.1.1 h.names
  obtain ⟨c,map⟩ := JointFoundations.FND02.Reduction.buildMap.{w} false
  let d : Build.Setup A := ⟨C,N,c,o,l,k,f,r,z,u,X,T,co,cr,tr,sr⟩
  have rd : Build.Ready E d :=
    ⟨h,plan,hz,hu,zl,⟨B,b,x,card⟩,cohen,triv,tops,fun U P e v => map E h.zf U P e v,
      MAStageTransfer.lift.{w} C N branchFormula (countableTests C N) E o l z u
        h.zf h.ac h.names h.omega h.first hz hu zl⟩
  obtain ⟨L,Q,S,F,it,cc⟩ := Build.construct rd (Build.Code.ruleD d)
  exact ⟨f,r,z,u,X,L,Q,S,T,F,it,cc⟩

/-- Specialize the construction to ZFC and GCH alone. The codes are uniform
in the ground, and the same valuation code also applies in the ambient universe
when using `actual`. -/
theorem fromGCH :
    ∃ (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)),
      correct.{w} φ ∧
      (∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → laws E N) ∧
      ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
        (∀ σ ∈ ZFC, satisfies E σ default) → satisfies E GCH default →
        ∃ o l k f r z u X L Q S T F, Ground E C N o l k ∧
          Construction E C N φ o l k f r z u X L Q S T F ∧ allCcc E F := by
  obtain ⟨C,_,_,atomic⟩ := atomicForcing.{w}
  obtain ⟨N,_,hn⟩ := JointFoundations.FND02.names.{w}
  obtain ⟨φ,hφ,build⟩ := construction.{w}
  refine ⟨C,N,φ,hφ,fun E H => ((hn E).2 H).1,?_⟩
  intro A _ E zfc gch
  have H : modelsZF E := fun σ h => zfc σ ((memZFC σ).mpr (.inr h))
  have ac := zfc choiceAx ((memZFC choiceAx).mpr (.inl rfl))
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨_,l,k,hl,hk,_⟩ := firstUncountables E H ac o ho
  have valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro P R pre
    obtain ⟨_,cl,reg⟩ := atomic E H P R
    obtain ⟨m,_,e⟩ := reg pre
    exact ⟨cl,m,e⟩
  have gr : Ground E C N o l k := ⟨H,ac,gch,ho,hl,hk,valid,((hn E).2 H).1⟩
  obtain ⟨f,r,z,u,X,L,Q,S,T,F,it,cc⟩ := build E C N o l k gr
  exact ⟨o,l,k,f,r,z,u,X,L,Q,S,T,F,gr,it,cc⟩

universe u
namespace Actual
open FormulaTruth TruthProof NameProof ExtensionProof AtomicProof
open private facts orderLaws hit hitM hitE from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private TwoStep.absoluteName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private JointFoundations.FND02.Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private graphDown graphUp checkAbs checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "I" U:max => inner Vmem U
variable {U W G : ZFSet.{u}} [Nonempty ↥U]
  {C : Atomic.Codes} {N : Names.Codes} {o l k P R p : ↥U}

/-- The ground supplies atomic clauses only on preorders. Recover the
atomic truth lemma on the forcings needed for formula truth. -/
theorem atomic (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (h : Ground (I U) C N o l k) : Specs.JointFoundations.FND02.atomicEquivalence C U := by
  intro N' lv' P R a G pos gen x y b c nx ny vx vy
  have pre := FormulaTruth.preorder tr P R a pos
  have cl := (h.valid P R pre).1
  let K : Set ↥U := {p | p.val ∈ G}
  have g : genericOver (I U) P R K :=
    (ExternalGround.groundGeneric U tr P R G gen.1.1).mpr gen
  have f : facts (I U) C P R := ⟨cl,conditionSet h.zf _ P R,conditionSet h.zf _ P R⟩
  have ord : orderLaws (I U) P R := pre.2.2
  have na := TwoStep.absoluteName lv' tr h.zf P
  have inc := MACodes.inclusionTruth tr h.zf lv h.names pre cl gen
  have xn := (na x).mpr nx
  have yn := (na y).mpr ny
  have bval := Preservation.changeVal lv' lv G b x.val vx
  have cval := Preservation.changeVal lv' lv G c y.val vy
  have eq (z : ↥U) (nz : isName (I U) P z) (w) (vz : val Vmem N G z.val w) :
      b = w ↔ hit (I U) P R K C.equal x z := by
    rw [hitE cl ord g]
    exact le_antisymm_iff.trans (and_congr (inc _ _ xn nz _ _ bval vz) (inc _ _ nz xn _ _ vz bval))
  refine ⟨?_,inc _ _ xn yn _ _ bval cval,eq y yn c cval⟩
  have child := fun t s v => JointFoundations.FND02.Reduction.childName h.zf yn (s := t)
    (show graphValue (I U) y t s from v)
  change b ∈ c ↔ hit (I U) P R K C.member x y
  rw [hitM f ord g x y (fun _ _ v => (child _ _ v).2)]
  refine ((lv.2.2.2.2.1 G).2 _ _ cval b).trans ?_
  constructor
  · rintro ⟨t,⟨s,hg,v⟩,vt⟩
    obtain ⟨tm,sm,m⟩ := graphDown tr (x := y) v
    exact ⟨⟨t,tm⟩,⟨s,sm⟩,m,hg,(eq _ (child _ _ m).1 b vt).mp rfl⟩
  rintro ⟨t,s,m,hg,e⟩
  obtain ⟨z,vz,_⟩ := (lv.2.2.2.2.1 G).1 t.val
  exact ⟨t.val,⟨s.val,hg,graphUp tr m⟩,((eq _ (child _ _ m).1 z vz).mpr e).symm ▸ vz⟩

theorem evaluateBranch (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (h : Ground (I U) C N o l k) (pos : isForcing (I U) P R p)
    (gen : isGeneric Vmem U P.val R.val G) (ext : Core.TwoStep.extension N U P G W)
    [Nonempty ↥W] {φ : Form (Fin 6)} (hφ : correct.{u+1} φ)
    (v : Fin 6 → ↥U) (b : Fin 6 → ↥W)
    (vb : ∀ i, isName (I U) P (v i) ∧ val Vmem N G (v i).val (b i).val)
    (force : forces (I U) C P R Set.univ v (parse φ) Fin.elim0 p) :
    branch (I W) b := by
  have law : Laws C U := by
    intro X Y y po β n a t c
    have pre := FormulaTruth.preorder tr X Y y po
    exact (TwoStep.Data.goodF ⟨h.zf,h.ac,pre,h.valid X Y pre⟩ a t c)
  have na := TwoStep.absoluteName lv tr h.zf P
  have po := (ExternalGround.groundPoset U tr P R p).mp pos
  obtain ⟨T,ts,ready⟩ := readySupport.{u} C (parse φ)
  have evaluated := truthTree tr law (atomic tr lv h) lv P R p.val G W po gen na ext v b
    (fun i => ⟨(na _).mp (vb i).1,(vb i).2⟩) (parse φ)
    (ready U tr (fun σ hσ => h.zf σ (ts hσ))) Fin.elim0 default (fun i => Fin.elim0 i)
  obtain ⟨x,hx⟩ := gen.1.2.1
  have pg := gen.1.2.2.1 x hx _ po.2.1 (po.2.2 x (gen.1.1 x hx))
  exact (hφ (I W) b).mp ((parseCorrect _ _ _ _).mp (evaluated.mpr ⟨p,pg,force⟩))

/-- Form the extension by identifying equivalent
conditions. Transfer the fixed forcing assertion and the valuations back
to the original preorder and the specified name codes. -/
theorem extension (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (h : Ground (I U) C N o l k) (pre : isPreorder (I U) P R)
    (top : greatest (I U) P R p) (gen : isGeneric Vmem U P.val R.val G)
    {φ : Form (Fin 6)} (hφ : correct.{u+1} φ) :
    ∃ W : ZFSet.{u}, Core.TwoStep.extension N U P G W ∧ Core.transSet Vmem W ∧ U ⊆ W ∧
      ∃ _ : Nonempty ↥W, modelsZF (I W) ∧ satisfies (I W) choiceAx default ∧
        ∀ (v : Fin 6 → ↥U) (b : Fin 6 → ↥W),
          (∀ i, isName (I U) P (v i) ∧ val Vmem N G (v i).val (b i).val) →
          forces (I U) C P R Set.univ v (parse φ) Fin.elim0 p → branch (I W) b := by
  obtain ⟨A,S,f,j,pos,_⟩ := JointFoundations.FND02.Reduction.quotientOrder (I U) h.zf
    P R p pre top
  obtain ⟨a,fa⟩ := (j.fn.1.1 p).mp top.1
  have po := pos a fa
  have pa := (ExternalGround.groundPoset U tr A S a).mp po
  obtain ⟨c,d,t⟩ := JointFoundations.FND02.Reduction.transport.{u+1}
  obtain ⟨m,inv⟩ := t (I U) h.zf P R A S f pre j
  obtain ⟨_,N',lv',ac⟩ := JointFoundations.FND02.Reduction.actual.{u}
  obtain ⟨_,_,_,_,give⟩ := ac φ
  obtain ⟨K,gk,_,eq,_,ext,_⟩ := give U tr h.zf P R p A S f pre top j c d m inv G gen
  obtain ⟨D,ld,pr,_⟩ := extensionTheorem.{u}
  obtain ⟨e,ax⟩ := pr U tr h.zf
  obtain ⟨W,xw,tw,inc,_⟩ := e _ _ _ K A.property S.property pa gk.1
  let nw : Nonempty ↥W := ⟨⟨P.val,inc P.property⟩⟩
  obtain ⟨zf,choice⟩ := ax A S a.val K pa gk W xw
  have extA : Core.TwoStep.extension N U A K W := Preservation.changeExt ld lv xw
  have extP : Core.TwoStep.extension N U P G W :=
    Preservation.changeExt lv' lv (fun y => (Preservation.changeExt ld lv' xw y).trans (ext y).symm)
  refine ⟨W,extP,tw,inc,nw,zf,choice h.ac,?_⟩
  intro v b vb force
  choose w hw using fun i => (m.1.1 (v i)).exists
  have vf := inv C (h.valid _ _ pre).1 (h.valid _ _ po.1.1).1 φ v w
    (fun i => ⟨(vb i).1,hw i⟩)
  apply evaluateBranch tr lv h po gk extA hφ w b _ ((vf p a fa).mp force)
  intro i
  have v' := Preservation.changeVal lv lv' G _ _ (vb i).2
  exact ⟨(m.1.2 _ _ (vb i).1 (hw i)).1,
    Preservation.changeVal lv' lv K _ _ ((eq _ _ (vb i).1 (hw i) _).mp v')⟩

open ExternalGround
open private CccProof.steps CccProof.finiteBij CccProof.bijAbs
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
open private Successor.omegaUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
open private graphIff smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

def up (sub : U ⊆ W) (x : ↥U) : ↥W := ⟨x.val,sub x.property⟩

theorem voidUp (tr : Core.transSet Vmem U) (sub : U ⊆ W) {z : ↥U} (hz : Omega.voidSet (I U) z) :
    Omega.voidSet (I W) (up sub z) :=
  fun x hx => hz ⟨x.val,tr _ z.property _ hx⟩ hx

theorem nextUp (tr : Core.transSet Vmem U) (sub : U ⊆ W) {x y : ↥U} (e : Omega.nextSet (I U) x y) :
    Omega.nextSet (I W) (up sub x) (up sub y) := by
  intro z
  constructor
  · intro h
    rcases (e ⟨z.val,tr _ y.property _ h⟩).mp h with r|r
    · exact .inl r
    exact .inr (Subtype.ext (congrArg (fun a : ↥U => a.val) r))
  rintro (h|rfl)
  · exact (e ⟨z.val,tr _ x.property _ h⟩).mpr (.inl h)
  exact (e x).mpr (.inr rfl)

theorem trivialUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    (H : modelsZF (I U)) {z q s : ↥U} (a : Core.MAIteration.trivial (I U) z q s) :
    Core.MAIteration.trivial (I W) (up sub z) (up sub q) (up sub s) := by
  constructor
  · intro x
    constructor
    · intro hx
      exact Subtype.ext (congrArg (fun a : ↥U => a.val) ((a.1 ⟨x.val,tr _ q.property _ hx⟩).mp hx))
    rintro rfl
    exact (a.1 z).mpr rfl
  intro x
  rw [groundPair W tw]
  constructor
  · intro hx
    exact (groundPair U tr _ _ _).mp ((a.2 ⟨x.val,tr _ s.property _ hx⟩).mp hx)
  intro e
  obtain ⟨t,k,_⟩ := pairExists (I U) H z z
  have eq : x.val = t.val := e.trans ((groundPair U tr z z t).mp k).symm
  change x.val ∈ s.val
  exact eq.symm ▸ (show t.val ∈ s.val from (a.2 t).mpr k)

variable [Nonempty ↥W]

theorem sizeUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    {a b : ↥U} (h : sameSize (I U) a b) :
    sameSize (I W) (up sub a) (up sub b) := by
  obtain ⟨f,l⟩ := h
  exact ⟨up sub f,(CccProof.bijAbs tw _ _ _).mpr ((CccProof.bijAbs tr a b f).mp l)⟩

/-- A set in the extension that is internally finite and has only ground
members belongs to the ground, with a ground bijection to a natural number. -/
theorem finiteDown (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    (H : modelsZF (I U)) (J : modelsZF (I W)) (ho : Omega.leastInductive (I U) o)
    (s : ↥W) (sm : s.val ⊆ U) (n : ↥W) (hn : (I W) n (up sub o)) (sz : sameSize (I W) s n) :
    ∃ a : ↥U, s = up sub a ∧ ∃ t, (I U) t o ∧ sameSize (I U) a t := by
  let t : ↥U := ⟨n.val,tr _ o.property _ hn⟩
  obtain ⟨j,k⟩ := sizeInjections J sz
  obtain ⟨f,b⟩ := cantorBernstein _ J _ _ k j
  obtain ⟨A,hA,c⟩ := BasicProof.closedSupport.{u}
  have cl := c U tr fun σ h => H σ (hA h)
  obtain ⟨z,_,vz⟩ := ho.1.1
  have steps : CccProof.steps (I U) o := fun x hx => ((omegaOrder _ H _ ho).2 x hx).2.2.1
  have bg := (CccProof.bijAbs tw n s f).mp b
  obtain ⟨hs,hf⟩ := CccProof.finiteBij tr cl steps ⟨z,vz⟩ t hn sm bg
  let a : ↥U := ⟨s.val,hs⟩
  have size : sameSize (I U) t a := ⟨⟨f.val,hf⟩,(CccProof.bijAbs tr _ _ _).mpr bg⟩
  obtain ⟨l,r⟩ := sizeInjections H size
  exact ⟨a,rfl,t,hn,cantorBernstein _ H _ _ r l⟩

theorem conditionUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    {X b p : ↥U} (h : Core.Cohen.condition (I U) X b o p) :
    Core.Cohen.condition (I W) (up sub X) (up sub b) (up sub o) (up sub p) := by
  obtain ⟨d,⟨n,hn,e⟩,incl,seq⟩ := h
  exact ⟨up sub d,⟨up sub n,hn,sizeUp tr tw sub e⟩,
    (groundSubset W tw _ _).mpr ((groundSubset U tr _ _).mp incl),
    (Cohen.seqAbs tw _ _ _).mpr ((Cohen.seqAbs tr _ _ _).mp seq)⟩

theorem conditionDown (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    (H : modelsZF (I U)) (J : modelsZF (I W)) (ho : Omega.leastInductive (I U) o)
    {X b : ↥U} {p : ↥W}
    (h : Core.Cohen.condition (I W) (up sub X) (up sub b) (up sub o) p) :
    ∃ x : ↥U, p = up sub x ∧ Core.Cohen.condition (I U) X b o x := by
  obtain ⟨d,⟨n,hn,sz⟩,incl,seq⟩ := h
  have sm : d.val ⊆ U := fun {y} hy => tr _ X.property y ((groundSubset _ tw _ _).mp incl hy)
  obtain ⟨a,rfl,l⟩ := finiteDown tr tw sub H J ho d sm n hn sz
  have pm : p.val ⊆ U := by
    intro y hy
    let w : ↥W := ⟨y,tw _ p.property _ hy⟩
    obtain ⟨x,hx,z,v⟩ := seq.1.2 w hy
    let x' : ↥U := ⟨x.val,tr _ a.property _ hx⟩
    let z' : ↥U := ⟨z.val,tr _ b.property _ (seq.2 x z ⟨w,hy,v⟩)⟩
    obtain ⟨u,hu,_⟩ := pairExists _ H x' z'
    have eq : y = u.val := ((groundPair W tw x z w).mp v).trans
      ((groundPair U tr x' z' u).mp hu).symm
    exact eq.symm ▸ u.property
  obtain ⟨x,rfl,_⟩ := finiteDown tr tw sub H J ho p pm n hn
    (sizeTrans J (Cohen.graphSize J seq.1) sz)
  exact ⟨x,rfl,a,l,(groundSubset _ tr _ _).mpr ((groundSubset _ tw _ _).mp incl),
    (Cohen.seqAbs tr _ _ _).mpr ((Cohen.seqAbs tw _ _ _).mp seq)⟩

theorem orderUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    (H : modelsZF (I U)) (h : Core.Cohen.order (I U) P R) :
    Core.Cohen.order (I W) (up sub P) (up sub R) := by
  intro z
  constructor
  · intro hz
    obtain ⟨q,hq,p,hp,s,k⟩ := (h ⟨z.val,tr _ R.property _ hz⟩).mp hz
    exact ⟨up sub q,hq,up sub p,hp,(groundSubset _ tw _ _).mpr ((groundSubset _ tr _ _).mp s),
      (groundPair _ tw _ _ _).mpr ((groundPair _ tr _ _ _).mp k)⟩
  rintro ⟨q,hq,p,hp,s,k⟩
  let x : ↥U := ⟨q.val,tr _ P.property _ hq⟩
  let y : ↥U := ⟨p.val,tr _ P.property _ hp⟩
  obtain ⟨b,e,_⟩ := pairExists (I U) H x y
  have m := (h b).mpr ⟨x,hq,y,hp,(groundSubset U tr _ _).mpr ((groundSubset W tw _ _).mp s),e⟩
  have eq : z.val = b.val := ((groundPair W tw _ _ _).mp k).trans ((groundPair U tr _ _ _).mp e).symm
  change z.val ∈ R.val
  rw [eq]
  exact m

theorem valUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    {f x y : ↥U} (v : graphValue (I U) f x y) :
    graphValue (I W) (up sub f) (up sub x) (up sub y) :=
  (graphIff tw _ _ _).mpr (graphUp tr v)

theorem valDown (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    {f : ↥U} {x y : ↥W} (v : graphValue (I W) (up sub f) x y) :
    ∃ a b, x = up sub a ∧ y = up sub b ∧ graphValue (I U) f a b := by
  obtain ⟨hx,hy,h⟩ := graphDown tr (x := f) (graphUp tw v)
  exact ⟨⟨x.val,hx⟩,⟨y.val,hy⟩,rfl,rfl,h⟩

/-- Keep the old finite conditions, order and renaming map. The set B
of all binary sequences is computed anew in the extension. -/
theorem cohenUp (tr : Core.transSet Vmem U) (tw : Core.transSet Vmem W) (sub : U ⊆ W)
    (H : modelsZF (I U)) (J : modelsZF (I W))
    {z u q s : ↥U} (h : cohenCopy (I U) o l z u q s) :
    cohenCopy (I W) (up sub o) (up sub l) (up sub z) (up sub u) (up sub q) (up sub s) := by
  obtain ⟨b,X,_,P,R,f,⟨ho,hz,⟨a,za,ab⟩,pr,_,cond,ord⟩,inj,rng,top,pos,rel⟩ := h
  obtain ⟨B,bb,_⟩ := existsMaps _ J (up sub o) (up sub b)
  have prod : isProduct (I W) (up sub u) (up sub o) (up sub X) :=
    (groundProduct W tw (J _ (by simp [Core.ZF])) _ _ _).mpr
      ((groundProduct U tr (H _ (by simp [Core.ZF])) u o X).mp pr)
  have eq (x) : (I W) x (up sub P) ↔
      Core.Cohen.condition (I W) (up sub X) (up sub b) (up sub o) x := by
    constructor
    · intro hx
      exact conditionUp tr tw sub ((cond ⟨x.val,tr _ P.property _ hx⟩).mp hx)
    intro hx
    obtain ⟨x,rfl,h⟩ := conditionDown tr tw sub H J ho hx
    exact (cond x).mpr h
  have range : isRange (I W) (up sub f) (up sub q) := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (rng ⟨y.val,tr _ q.property _ hy⟩).mp hy
      exact ⟨up sub x,valUp tr tw sub hx⟩
    rintro ⟨x,v⟩
    obtain ⟨a,b,rfl,rfl,l⟩ := valDown tr tw sub v
    exact (rng b).mpr ⟨a,l⟩
  refine ⟨up sub b,up sub X,B,up sub P,up sub R,up sub f,
    ⟨Successor.omegaUp tr tw sub H o ho,voidUp tr sub hz,⟨up sub a,nextUp tr sub za,nextUp tr sub ab⟩,
      prod,bb,eq,orderUp tr tw sub H ord⟩,
    ⟨(groundFunction W tw _ _).mpr ((groundFunction U tr _ _).mp inj.1),?_,?_⟩,range,
    valUp tr tw sub top,(groundPoset W tw _ _ _).mpr ((groundPoset U tr _ _ _).mp pos),?_⟩
  · intro x y v
    obtain ⟨a,b,rfl,rfl,m⟩ := valDown tr tw sub v
    exact inj.2.1 a b m
  · intro x y z v w
    obtain ⟨a,b,rfl,rfl,m⟩ := valDown tr tw sub v
    obtain ⟨c,e,rfl,l,n⟩ := valDown tr tw sub w
    have eq : b = e := Subtype.ext (congrArg (fun x : ↥W => x.val) l)
    subst e
    exact congrArg (up sub) (inj.2.2 a c b m n)
  intro x y i j v w
  obtain ⟨a,b,rfl,rfl,m⟩ := valDown tr tw sub v
  obtain ⟨c,e,rfl,rfl,n⟩ := valDown tr tw sub w
  have equiv (r x y : ↥U) :
      stronger (I W) (up sub r) (up sub x) (up sub y) ↔ stronger (I U) r x y :=
    (graphIff tw _ _ _).trans (graphIff tr _ _ _).symm
  exact (equiv R a c).trans ((rel _ _ _ _ m n).trans (equiv s b e).symm)

theorem valMem (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    {x : ↥U} {y : ZFSet.{u}} (v : val Vmem N G x.val y) (b : ZFSet.{u}) :
    b ∈ y ↔ ∃ t p : ↥U, graphValue (I U) x t p ∧ p.val ∈ G ∧ val Vmem N G t.val b := by
  refine ((lv.2.2.2.2.1 G).2 _ _ v b).trans ?_
  constructor
  · rintro ⟨t,⟨p,hp,j⟩,h⟩
    obtain ⟨ht,hp',l⟩ := graphDown tr (x := x) j
    exact ⟨⟨t,ht⟩,⟨p,hp'⟩,l,hp,h⟩
  rintro ⟨t,p,j,hp,h⟩
  exact ⟨t.val,⟨p.val,hp,graphUp tr j⟩,h⟩

/-- Valuation uses only the recursive graph clauses of the particular
translation in the construction, regardless of how its code was chosen. -/
theorem valTranslate (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (zf : modelsZF (I U)) {A e : ↥U} {H : ZFSet.{u}}
    {c : ClassRec.Rel 1}
    (m : translates (I U) A P (graphValue (I U) e) (trName (I U) c e))
    (back : ∀ p : ↥U, p.val ∈ H ↔ ∃ q : ↥U, q.val ∈ G ∧ graphValue (I U) e p q) :
    ∀ x : ↥U, isName (I U) A x → ∀ y : ↥U, trName (I U) c e x y →
    ∀ b, val Vmem N G y.val b → val Vmem N H x.val b := by
  intro x
  refine (InvImage.wf (fun x : ↥U => x.val.rank) wellFounded_lt).induction
    (C := fun x => isName (I U) A x → ∀ y : ↥U, trName (I U) c e x y →
      ∀ b, val Vmem N G y.val b → val Vmem N H x.val b) x ?_
  intro x ih nx y xy b vb
  have step := (m.2 x y nx xy).2
  obtain ⟨a,va,_⟩ := (lv.2.2.2.2.1 H).1 x.val
  suffices b = a by rwa [this]
  apply ZFSet.ext
  intro t
  rw [valMem tr lv (x := y) vb, valMem tr lv (x := x) va]
  constructor
  · rintro ⟨z,q,k,qg,vt⟩
    obtain ⟨s,p,l,sz,pq⟩ := (step _ _).mp k
    exact ⟨s,p,l,(back p).mpr ⟨q,qg,pq⟩,ih s (smaller tr l)
      (JointFoundations.FND02.Reduction.childName zf nx l).1 z sz t vt⟩
  rintro ⟨s,p,l,ph,vt⟩
  obtain ⟨q,qg,pq⟩ := (back p).mp ph
  obtain ⟨z,sz,_⟩ := m.1 s
  obtain ⟨u,vu,_⟩ := (lv.2.2.2.2.1 G).1 z.val
  have v := ih s (smaller tr l) (JointFoundations.FND02.Reduction.childName zf nx l).1 z sz u vu
  exact ⟨z,q,(step _ _).mpr ⟨s,p,l,sz,pq⟩,qg,((lv.2.2.2.2.1 H).1 s.val).unique v vt ▸ vu⟩

theorem earlier (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (zf : modelsZF (I U)) {F Q S T a b A V B D e n m : ↥U} {c : ClassRec.Rel 1}
    (res : Results (I U) C F Q S T)
    (sa : stage (I U) F a A V B) (sb : stage (I U) F b P R D) (ab : (I U) a b)
    (gen : isGeneric Vmem U P.val R.val G) (nn : isName (I U) A n)
    (emb : ∀ x y, graphValue (I U) e x y ↔ (I U) x A ∧ (I U) y P ∧ pad (I U) T a b x y)
    (push : translates (I U) A P (graphValue (I U) e) (trName (I U) c e))
    (nm : trName (I U) c e n m) :
    ∃ H, isGeneric Vmem U A.val V.val H ∧
      (∀ x : ↥U, x.val ∈ H ↔ ∃ p : ↥U, p.val ∈ G ∧ isRestriction (I U) p a x) ∧
      ∀ z, val Vmem N G m.val z → val Vmem N H n.val z := by
  obtain ⟨f,r,_,ef,rf,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sa sb (.inl ab)
  have g := (groundGeneric U tr P R G gen.1.1).mpr gen
  obtain ⟨kg,bk⟩ := pres.2.2 _ g
  obtain ⟨H,h,eq⟩ := MACodes.realizeGeneric tr kg
  refine ⟨H,h,fun x => (eq x).trans ?_,valTranslate tr lv zf push ?_ n nn m nm⟩
  · exact ⟨fun ⟨p,hp,l⟩ => ⟨p,hp,((rf p x).mp l).2⟩,fun ⟨p,hp,l⟩ =>
      ⟨p,hp,(rf p x).mpr ⟨g.1.1 _ hp,l⟩⟩⟩
  · intro x
    refine (eq x).trans ((Set.ext_iff.mp bk x).trans ?_)
    exact exists_congr fun y => and_congr_right' ((ef x y).trans (emb x y).symm)

theorem valueIn (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (zf : modelsZF (I U)) (ext : Core.TwoStep.extension N U P G W)
    (x : ↥U) (hx : isName (I U) P x) :
    ∃ y : ↥W, val Vmem N G x.val y.val := by
  obtain ⟨y,v,_⟩ := (lv.2.2.2.2.1 G).1 x.val
  exact ⟨⟨y,(ext y).mpr ⟨_,x.property,(TwoStep.absoluteName lv tr zf P x).mp hx,v⟩⟩,v⟩

theorem valueCheck (tr : Core.transSet Vmem U) (lv : laws (M := ZFSet.{u}) Vmem N)
    (zf : modelsZF (I U)) (law : laws (I U) N)
    (pg : p.val ∈ G) {x y : ↥U} (ck : check (I U) N p x y) :
    val Vmem N G y.val x.val :=
  (checkFacts ambient lv G p.val G pg pg _ _
    ((checkAbs ambient tr lv law (fun a b => (pairExists _ zf a b).exists) p x y).mp ck)).2

end Actual
open Actual
open private Successor.omegaUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

set_option maxHeartbeats 1800000 in
theorem actual : actual_type.{u} := by
  intro N lv U _ tr E C o l k g φ hφ f r z u X L Q S T F it b P R D q s st hq hs G gen
  obtain ⟨ord,inp,sys,fac,_⟩ := it.system
  have res := Iterations.verification E g.zf g.ac C g.valid false k Q S T F ord inp sys fac
  obtain ⟨pre,p,top,rp⟩ := res.pre _ _ _ _ st
  have bk := (inp.1.1.1 b).mpr ⟨q,hq⟩
  obtain ⟨t,ht⟩ := (inp.2.2.1.1 b).mp bk
  have factor := fac _ _ _ _ _ _ _ st hq hs ht pre ⟨p,top⟩
  have gg := (ExternalGround.groundGeneric U tr P R G gen.1.1).mpr gen
  obtain ⟨a,ag⟩ := gg.1.2.1
  have pg : p.val ∈ G := gg.1.2.2.1 a ag p top.1 (top.2 a (gg.1.1 a ag))
  obtain ⟨W,ext,tw,sub,ne,zf,ac,transfer⟩ := Actual.extension tr lv g pre top gen hφ
  let J := inner Vmem W
  let e := up sub
  obtain ⟨y,vy⟩ := valueIn tr lv g.zf ext q factor.carrier
  obtain ⟨d,vd⟩ := valueIn tr lv g.zf ext s factor.order
  have ck {x w : ↥U} (h : check E N p x w) : val Vmem N G w.val x.val :=
    valueCheck tr lv g.zf g.names pg h
  have names {x w : ↥U} (h : check E N p x w) : isName E P w := checkName g.zf g.names top.1 h
  have checked {x w} (h : check E N p x q) (v : check E N p w s) :
      y = e x ∧ d = e w :=
    ⟨Subtype.ext (((lv.2.2.2.2.1 G).1 q.val).unique vy (ck h)),
      Subtype.ext (((lv.2.2.2.2.1 G).1 s.val).unique vd (ck v))⟩
  have reserved (h : ∃ i, graphValue E r i b) : cohenCopy J (e o) (e l) (e z) (e u) y d := by
    obtain ⟨i,h⟩ := h
    obtain ⟨x,w,c,v,t⟩ := it.reserved _ _ _ _ _ _ _ _ h st rp hq hs
    rw [(checked v t).1,(checked v t).2]
    exact cohenUp tr tw sub g.zf zf c
  have unused (h : ¬ ∃ i, graphValue E r i b) (k : ¬ ∃ x, graphValue E f x b) :
      Core.MAIteration.trivial J (e z) y d := by
    obtain ⟨x,w,c,v,t⟩ := it.unused _ _ _ _ _ _ _ h k st rp hq hs
    rw [(checked v t).1,(checked v t).2]
    exact trivialUp tr tw sub g.zf c
  have sched (a i h n A V B) (m : assigned E f a i b) (w : graphValue E L a h)
      (l' : graphValue E h i n) (sa : stage E F a A V B) :
      ∃ H, isGeneric Vmem U A.val V.val H ∧
        (∀ x : ↥U, x.val ∈ H ↔ ∃ p : ↥U, p.val ∈ G ∧ isRestriction E p a x) ∧
        ∃ j : ↥W, val Vmem N H n.val j.val ∧ branch J ![j,e l,e z,e u,y,d] := by
    obtain ⟨f',c,τ,cl,cz,cu,emb,push,nτ,wl,wz,wu,force⟩ :=
      it.scheduled _ _ _ _ _ _ _ _ _ _ _ _ _ _ m w l' sa st rp hq hs
    obtain ⟨_,A',ran,_,all⟩ := it.enumerates _ _ _ _ _ sa w
    have nn := ((all n).mp ((ran n).mpr ⟨i,l'⟩)).1
    obtain ⟨H,hH,rH,vH⟩ := earlier tr lv g.zf res sa st (it.plan.2.2.1 a i b m) gen nn emb push nτ
    have nt := (push.2 n τ nn nτ).1
    obtain ⟨j,vj⟩ := valueIn tr lv g.zf ext τ nt
    refine ⟨H,hH,rH,j,vH _ vj,transfer ![τ,cl,cz,cu,q,s] _ ?_ force⟩
    intro i
    fin_cases i
    · exact ⟨nt,vj⟩
    · exact ⟨names wl,ck wl⟩
    · exact ⟨names wz,ck wz⟩
    · exact ⟨names wu,ck wu⟩
    · exact ⟨factor.carrier,vy⟩
    · exact ⟨factor.order,vd⟩
  have om := Successor.omegaUp tr tw sub g.zf o g.omega
  have hz := voidUp tr sub it.zero
  obtain ⟨z',zo,vz⟩ := g.omega.1.1
  have eq : z' = z := extSet g.zf fun x => iff_of_false (vz x) (it.zero x)
  subst z'
  have zl : J (e z) (e l) := g.first.2.1.1.1 o g.first.2.2.1 z zo
  have ok : isForcing J y d (e z) ∧ ccc J y d ∧ setIncl J y (e l) := by
    by_cases r' : ∃ i, graphValue E r i b
    · exact cohenFacts zf ac (reserved r')
    by_cases f' : ∃ x, graphValue E f x b
    · obtain ⟨x,fx⟩ := f'
      obtain ⟨a,i,ab,ik,m,_⟩ := Build.indices g.zf it.plan fx
      obtain ⟨A,V,B,sa⟩ := sys.full a (.inl (ord.1 b bk a ab))
      obtain ⟨h,w⟩ := (it.lists.1.1 a).mp (ord.1 b bk a ab)
      obtain ⟨n,v⟩ := ((it.enumerates _ _ _ _ _ sa w).1.1.1 i).mp ik
      obtain ⟨_,_,_,_,_,br⟩ := sched a i h n A V B m w v sa
      exact branchFacts zf om hz zl br
    exact trivialFacts zf om hz zl (unused r' f')
  exact ⟨W,ext,y,d,e l,e z,e u,vy,vd,rfl,rfl,rfl,ok.1,ok.2.1,ok.2.2,
    fun h => ⟨e o,rfl,reserved h⟩,unused,sched⟩

end JointFoundations.FND02.MAIteration

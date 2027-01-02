import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c5
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c2
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
open PC2D1.FND06.D01_09c2 PC2D1.FND06.D01_09c2.Uniform
open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
universe u
namespace PC2D1.FND06.D01_09c5
variable {M : Type u} {W : World M} {α : Type}

open FirstOrder.Language

def Entry (W : World M) (δ ν η l d c : M) : Prop :=
  ∃ n m x z κ b, c = W.pair x (Internal.pack W m κ b) ∧
    Internal.Succ W n m ∧ Internal.Get W z n ν ∧
    (∀ i, W.r i n → ∃ a, Internal.Get W x i a ∧ Internal.Get W z i a) ∧
    Real W l d η δ m z κ b

def Profile (φ : TupleForm 3) (W : World M) (K δ β a ν : M) : Prop :=
  letI : Nonempty M := ⟨ν⟩
  Domain W ν ∧ W.r β ν ∧ ∃ η l d, Internal.Succ W ν η ∧ IsOrdinal W.r η ∧
    Core.satisfies W.r φ ![η,l,d] ∧
    ∀ c, W.r c a ↔ W.r c K ∧ Entry W δ ν η l d c

local macro "code_def" : tactic =>
  `(tactic| repeat' first
    | refine uReal _ _ _ _ _ _ _ _
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.domain _
    | refine Uniform.ord _
    | refine Uniform.get _ _ _
    | refine Uniform.teq ?_ ?_
    | refine Uniform.var _
    | apply Uniform.tpair
    | apply U.ex | apply U.all | apply U.and | apply U.iff | apply U.imp | apply U.or)

set_option maxHeartbeats 800000 in
theorem uEntry (δ ν η l d c : α) :
    U.{u} (fun W s => Entry W (s δ) (s ν) (s η) (s l) (s d) (s c)) := by
  unfold Entry Internal.Succ Internal.pack
  code_def

theorem uPhi (φ : TupleForm 3) (i j k : α) :
    U.{u} (fun W s => 
      letI : Nonempty _ := ⟨s i⟩
      Core.satisfies W.r φ ![s i,s j,s k]) := by
  refine ⟨Formula.relabel ![i,j,k] φ,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  have e : s ∘ ![i,j,k] = ![s i,s j,s k] := by funext t; fin_cases t <;> rfl
  exact Formula.realize_relabel.trans (by rw [e]; rfl)

set_option maxHeartbeats 800000 in
theorem uProfile (φ : TupleForm 3) (K δ β a ν : α) :
    U.{u} (fun W s => Profile φ W (s K) (s δ) (s β) (s a) (s ν)) := by
  unfold Profile Internal.Succ
  repeat' first
    | refine uEntry _ _ _ _ _ _
    | refine uPhi φ _ _ _
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.domain _
    | refine Uniform.ord _
    | apply U.ex | apply U.all | apply U.and | apply U.iff | apply U.or

variable [Nonempty M]

theorem asOrd {x} : IsOrdinal W.r x ↔ isOrdSet W.r x :=
  (ordinalRealize W.r (fun _ => x) ()).2.1

theorem nextOrd (H : modelsZF W.r) {x} (o : IsOrdinal W.r x) :
    ∃ y, IsOrdinal W.r y ∧ Internal.Succ W x y ∧ W.r x y := by
  obtain ⟨y,oy,s⟩ := successorOrd H (asOrd.mp o)
  exact ⟨y,asOrd.mpr oy,s,(s x).mpr (.inr rfl)⟩

variable (Z : SetTheory.models W.r Core.ZFC)
include Z

/-- Replacement bounds a witness for each realized profile, including
when the ordinals of the ambient model are externally ill-founded. -/
theorem boundedProfiles (φ : TupleForm 3) (K δ β P : M) :
    ∃ t, IsOrdinal W.r t ∧ ∀ a, W.r a P → (∃ ν, Profile φ W K δ β a ν) →
      ∃ ν, W.r ν t ∧ Profile φ W K δ β a ν := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  let R := Profile φ W K δ β
  have d : Def₂ W.r R := by
    intro ι a ν
    obtain ⟨p,hp⟩ := uProfile.{u} φ (α := Fin 5) 0 1 2 3 4
    exact ⟨Fin 5,inferInstance,p,![.inr K,.inr δ,.inr β,.inl a,.inl ν],fun _ => hp W Z _⟩
  let S := fun a t => (∃ ν, R a ν) → ∃ ν, W.r ν t ∧ R a ν
  have ds : Def₂ W.r S := by
    intro ι a t
    exact D.imp (D.ex (d (some a) none))
      (D.ex ((D.mem _ none (some t)).and (d (some a) none)))
  have ex (a) (_ : W.r a P) : ∃ t, isOrdSet W.r t ∧ S a t := by
    by_cases h : ∃ ν, R a ν
    · obtain ⟨ν,hν⟩ := h
      obtain ⟨t,ot,ht⟩ := bigger H (asOrd.mp hν.1.1)
      exact ⟨t,ot,fun _ => ⟨ν,ht,hν⟩⟩
    · obtain ⟨ω,⟨ho,_⟩,_⟩ := omegaExists W.r H
      have k := omegaOrder W.r H ω ho
      exact ⟨ω,ordOfTransitiveMembers H k.1 (fun a ha => (k.2 a ha).1),fun e => (h e).elim⟩
  obtain ⟨t,ot,ht⟩ := Reflection.collect H P ds ex (by
    intro a _ b c _ oc hbc hb e
    obtain ⟨ν,hν,r⟩ := hb e
    exact ⟨ν,oc.1 _ hbc _ hν,r⟩)
  exact ⟨t,asOrd.mpr ot,ht⟩

theorem entrySet (K δ ν η l d : M) :
    ∃ a, ∀ c, W.r c a ↔ W.r c K ∧ Entry W δ ν η l d c := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨p,hp⟩ := uEntry.{u} (α := Fin 6) 0 1 2 3 4 5
  have hd : D W.r (fun s : Unit → M => Entry W δ ν η l d (s ())) :=
    ⟨Fin 6,inferInstance,p,![.inr δ,.inr ν,.inr η,.inr l,.inr d,.inl ()],fun _ => hp W Z _⟩
  obtain ⟨n,q,v,hq⟩ := one (P := Entry W δ ν η l d) hd
  obtain ⟨a,ha,_⟩ := exactSubset W.r H q v K
  simp_rw [hq] at ha
  exact ⟨a,ha⟩

omit Z in
theorem transOrd {a b c} (o : IsOrdinal W.r c) (ab : W.r a b) (bc : W.r b c) :
    W.r a c := (asOrd.mp o).1 b bc a ab

omit Z in
theorem belowLimit (H : modelsZF W.r) {a b c} (s : Internal.Succ W a b)
    (ob : IsOrdinal W.r b) (hc : Domain W c) (ac : W.r a c) : W.r b c := by
  obtain ⟨t,at',tc⟩ := hc.2.2 a ac
  have ot := ordMember (asOrd.mp hc.1) tc
  have sub : setIncl W.r b t := by
    intro x hx
    rcases (s x).mp hx with h|rfl
    · exact ot.1 _ at' _ h
    · exact at'
  rcases (ordinalComparison W.r H b t (asOrd.mp ob) ot).2.2.2.1.mp sub with h|rfl
  · exact transOrd hc.1 h tc
  · exact tc

variable {n : ℕ} {δ β η ν κ b : M} {A : M → Stage M}

omit Z in
theorem snocGet (H : modelsZF W.r) (y : Fin n → M) (v : M) (i : Fin n) :
    Internal.Get W (vectorCode W (n+1) (Fin.snoc y v)) (W.num i.val) (y i) := by
  have h := vectorGet H (Fin.snoc (α := fun _ : Fin (n+1) => M) y v) i.castSucc
  rw [Fin.snoc_castSucc] at h
  exact h

omit Z in
theorem lastGet (H : modelsZF W.r) (y : Fin n → M) (v : M) :
    Internal.Get W (vectorCode W (n+1) (Fin.snoc y v)) (W.num n) v := by
  have h := vectorGet H (Fin.snoc (α := fun _ : Fin (n+1) => M) y v) (Fin.last n)
  rw [Fin.snoc_last] at h
  exact h

theorem topType (A : M → Stage M) (o : IsOrdinal W.r η) (bv : W.r β ν)
    (ve : W.r ν η) (db : W.r δ β) (ob : IsOrdinal W.r β)
    (y : Fin n → M) (hy : ∀ i, inV W (y i) β) (hk : Domain W κ) (kd : W.r κ δ) :
    ∃ b, Realizes W A η δ (Fin.snoc y ν) ⟨κ,b⟩ := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have be := transOrd o bv ve
  refine types W Z A η δ _ _ κ o hk (transOrd o (transOrd ob kd db) be)
    (ordinalInV H o (transOrd o db be)) ⟨numNat H _,vectorVec H _,?_⟩
  intro i hi
  rcases (W.succ n i).mp hi with h|rfl
  · obtain ⟨k,rfl⟩ := numIndex h
    exact ⟨_,snocGet H y ν k,inVMono H o be (hy k)⟩
  · exact ⟨_,lastGet H y ν,ordinalInV H o ve⟩

omit Z in
theorem entryIff (H : modelsZF W.r) (A : M → Stage M) (y : Fin n → M) :
    Entry W δ ν η (A η).lower (A η).elastic
      (W.pair (vectorCode W n y) (Internal.pack W (W.num (n+1)) κ b)) ↔
    Realizes W A η δ (Fin.snoc y ν) ⟨κ,b⟩ := by
  constructor
  · rintro ⟨j,m,x,z,k,t,e,s,last,old,r⟩
    simp only [Internal.pack,pairEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    have ej := uniquePred H s (show Internal.Succ W (W.num n) _ from W.succ n)
    subst j
    have hr := (real_iff (A := A) rfl).mp r
    have ez : z = vectorCode W (n+1) (Fin.snoc y ν) := by
      refine vecExt H (numNat H _) hr.2.2.2.1.2.1 (vectorVec H _) ?_
      intro i hi
      rcases (W.succ n i).mp hi with h|rfl
      · obtain ⟨a,ha,hz⟩ := old i h
        obtain ⟨k,rfl⟩ := numIndex h
        have ea := getUnique H ha (vectorGet H y k)
        subst a
        exact ⟨_,hz,snocGet H y ν k⟩
      · exact ⟨_,last,lastGet H y ν⟩
    subst z
    exact hr
  · intro h
    refine ⟨W.num n,W.num (n+1),_,_,κ,b,rfl,W.succ n,lastGet H y ν,?_,
      (real_iff (A := A) rfl).mpr h⟩
    intro i hi
    obtain ⟨k,rfl⟩ := numIndex hi
    exact ⟨_,vectorGet H y k,snocGet H y ν k⟩

omit Z in
theorem oldMatch (H : modelsZF W.r) (y : Fin n → M) (v : M) :
    Internal.Match W (W.num n) (injectionCode W (keep n))
      (vectorCode W n y) (vectorCode W (n+1) (Fin.snoc y v)) := by
  intro i hi
  obtain ⟨k,rfl⟩ := numIndex hi
  exact ⟨_,_,vectorGet H (fun i => W.num (keep n i).val) k,
    vectorGet H y k,snocGet H y v k⟩

theorem dropLast (y : Fin n → M)
    (r : Realizes W A η δ (Fin.snoc y ν) ⟨κ,b⟩) :
    ∃ d, {c | W.r c d} = slots W (keep n) ⟨κ,b⟩ ∧ Realizes W A η δ y ⟨κ,d⟩ := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  exact subtuple W Z A η δ _ _ _ _ _ _ _ r (injectionValid H (keep n))
    (vectorVec H y) (oldMatch H y ν)

theorem codeSmall {l K} (hl : Domain W l) (bl : W.r β l) (C : ClosedLevel W l K)
    (ob : IsOrdinal W.r β) (db : W.r δ β) (kd : W.r κ δ)
    (y : Fin n → M) (hy : ∀ i, inV W (y i) β)
    (r : Realizes W A η δ (Fin.snoc y ν) ⟨κ,b⟩) :
    W.r (W.pair (vectorCode W n y) (Internal.pack W (W.num (n+1)) κ b)) K := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  apply C.pair
  · refine vecBound H C (numNat H n) (vectorVec H y) ?_
    intro i hi
    obtain ⟨k,rfl⟩ := numIndex hi
    exact ⟨_,vectorGet H y k,(C.level _).mp (inVMono H hl.1 bl (hy k))⟩
  have recd : Internal.Record W (W.num (n+1)) κ b := by
    refine ⟨numNat H _,r.1,?_⟩
    intro c hc
    have he := Set.ext_iff.mp r.2.2.2.2 c
    exact (he.mp hc).1
  exact (C.level _).mp ((ranks W Z _ _ _ recd).2 l hl (transOrd hl.1 (transOrd ob kd db) bl))

section Lists
omit Z
variable (H : modelsZF W.r)
include H

theorem appendVec {n m x} (hn : Internal.NatCode W n) (s : Internal.Succ W n m)
    (hx : Internal.Vec W n x) (ν : M) :
    ∃ z, Internal.Vec W m z ∧ Internal.Get W z n ν ∧
      ∀ i, W.r i n → ∀ a, Internal.Get W x i a → Internal.Get W z i a := by
  obtain ⟨o,ho,hno⟩ := natFacts H hn
  have f := omegaOrder W.r H o ho
  suffices ∀ k, W.r k o → ∀ j, Internal.Succ W k j → ∀ t, Internal.Vec W k t → ∀ v,
      ∃ z, Internal.Vec W j z ∧ Internal.Get W z k v ∧
        ∀ i, W.r i k → ∀ a, Internal.Get W t i a → Internal.Get W z i a from
    this n hno m s x hx ν
  refine setInduction H ?_ ?_
  · unfold Internal.Succ
    apply D.imp
    · exact dparam () o
    repeat' first | refine dGet H _ _ _ | refine dVec H _ _ | refine deq _ _ _
                  | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
                  | apply D01_09c2.diff | apply dor
  intro k ih hk j sk t ht v
  have head (u b) : Internal.Get W (W.pair u b) (W.num 0) u :=
    deriveAtom (fun _ => ⟨u,b,rfl,.inl ⟨rfl,rfl⟩⟩)
  have src := ht
  obtain ⟨g,hg,sg⟩ := ht
  rcases sg _ _ _ hg with ⟨rfl,rfl⟩|⟨l,u,b,sl,rfl,hb⟩
  · exact ⟨_,vecCons H sk v src,head _ _,fun i hi => (W.zero i hi).elim⟩
  have lk := (sl l).mpr (.inr rfl)
  obtain ⟨d,hd,gd,old⟩ := ih l lk (f.1 _ hk _ lk) k sl b ⟨g,hb,sg⟩ v
  refine ⟨_,vecCons H sk u hd,getCons H sl u gd,?_⟩
  intro i hi a ha
  rcases (f.2 i (f.1 _ hk _ hi)).2.2.1 with e|⟨r,_,sr⟩
  · have ei : i = W.num 0 := setExt H (fun z => iff_of_false (e z) (W.zero z))
    subst i
    rw [getUnique H ha (head u b)]
    exact head u d
  have rk := (f.2 k hk).1 i hi r ((sr r).mpr (.inr rfl))
  rcases (sl r).mp rk with rl|rfl
  · exact getCons H sr u (old r rl a (getTail H sr ha))
  · have eq := setExt H (fun z => (sr z).trans (sl z).symm)
    exact (irreflSet H k (eq ▸ hi : W.r k k)).elim

theorem identityVec {n} (hn : Internal.NatCode W n) :
    ∃ p, Internal.Vec W n p ∧ ∀ i, W.r i n → Internal.Get W p i i := by
  obtain ⟨o,ho,hno⟩ := natFacts H hn
  have f := omegaOrder W.r H o ho
  suffices ∀ k, W.r k o → ∃ p, Internal.Vec W k p ∧ ∀ i, W.r i k → Internal.Get W p i i from
    this n hno
  refine setInduction H ?_ ?_
  · apply D.imp
    · exact dparam () o
    repeat' first | refine dGet H _ _ _ | refine dVec H _ _ | refine D.mem _ _ _
                  | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk
  rcases (f.2 k hk).2.2.1 with e|⟨j,hj,s⟩
  · have ek : k = W.num 0 := setExt H (fun z => iff_of_false (e z) (W.zero z))
    subst k
    exact ⟨_,vectorVec H (Fin.elim0 : Fin 0 → M),fun i hi => (W.zero i hi).elim⟩
  obtain ⟨p,hp,gp⟩ := ih j ((s j).mpr (.inr rfl)) hj
  obtain ⟨q,hq,gq,old⟩ := appendVec H ⟨o,(UP.omegaReal _).mpr ho,hj⟩ s hp j
  refine ⟨q,hq,?_⟩
  intro i hi
  rcases (s i).mp hi with h|rfl
  · exact old i h i (gp i h)
  · exact gq
end Lists

set_option maxHeartbeats 800000 in
theorem internalTransfer (B : {A // Hierarchy W A})
    {K l L R L₁ L₃ R₁ gap : M} (hl : Domain W l) (bl : W.r β l) (C : ClosedLevel W l K)
    (ob : IsOrdinal W.r β) (db : W.r δ β)
    (br : W.r β R) (rr : W.r R R₁) (or₁ : IsOrdinal W.r R₁)
    (dl : W.r δ L₃) (ol₃ : IsOrdinal W.r L₃) (up : W.r L₁ L₃) (left : W.r L₃ gap) (right : W.r gap R₁)
    (transfer : ∀ c, W.r c K →
      Entry W δ R R₁ (B.val R₁).lower (B.val R₁).elastic c →
      Entry W δ L L₁ (B.val L₁).lower (B.val L₁).elastic c) :
    InternalTops W B δ β L R L₁ L₃ R₁ := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  intro n x hx κ hk kd
  obtain ⟨o,ho,no⟩ := natFacts H hx.1
  obtain ⟨m,mo,s,_⟩ := ((omegaOrder W.r H o ho).2 n no).2.2.2.2
  have hm : Internal.NatCode W m := ⟨o,(UP.omegaReal _).mpr ho,mo⟩
  obtain ⟨p,hp,gp⟩ := identityVec H hx.1
  have inj : Internal.Inj W n m p := by
    refine ⟨hx.1,hm,hp,fun i hi => ⟨i,gp i hi,(s i).mpr (.inl hi)⟩,?_⟩
    intro i j k hi hj gi gj
    exact (getUnique H (gp i hi) gi).trans (getUnique H gj (gp j hj))
  obtain ⟨w,hw,gw,old⟩ := appendVec H hx.1 s hx.2.1 R
  have be := transOrd or₁ br rr
  have wt : Internal.Tuple W R₁ m w := by
    refine ⟨hm,hw,?_⟩
    intro i hi
    rcases (s i).mp hi with h|rfl
    · obtain ⟨a,ga,ha⟩ := hx.2.2 i h
      exact ⟨a,old i h a ga,inVMono H or₁ be ha⟩
    · exact ⟨R,gw,ordinalInV H or₁ rr⟩
  obtain ⟨b,hb⟩ := types W Z B.val R₁ δ m w κ or₁ hk
    (transOrd or₁ (transOrd ob kd db) be) (ordinalInV H or₁ (transOrd or₁ db be)) wt
  have recd : Internal.Record W m κ b := by
    refine ⟨hm,hk,?_⟩
    intro c hc
    exact ((Set.ext_iff.mp hb.2.2.2.2 c).mp hc).1
  have small : W.r (W.pair x (Internal.pack W m κ b)) K := by
    refine C.pair (vecBound H C hx.1 hx.2.1 ?_) ((C.level _).mp
      ((ranks W Z _ _ _ recd).2 l hl (transOrd hl.1 (transOrd ob kd db) bl)))
    intro i hi
    obtain ⟨a,ga,ha⟩ := hx.2.2 i hi
    exact ⟨a,ga,(C.level _).mp (inVMono H hl.1 bl ha)⟩
  have mw : Internal.Match W n p x w := by
    intro i hi
    obtain ⟨a,ga,_⟩ := hx.2.2 i hi
    exact ⟨i,a,gp i hi,ga,old i hi a ga⟩
  have high : Entry W δ R R₁ (B.val R₁).lower (B.val R₁).elastic
      (W.pair x (Internal.pack W m κ b)) := by
    refine ⟨n,m,x,w,κ,b,rfl,s,gw,?_,(real_iff (A := B.val) rfl).mpr hb⟩
    intro i hi
    obtain ⟨a,ga,_⟩ := hx.2.2 i hi
    exact ⟨a,ga,old i hi a ga⟩
  obtain ⟨j,m',x',z,k,t,e,s',gz,hz,r⟩ := transfer _ small high
  simp only [Internal.pack,pairEq] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  have ej := uniquePred H s' s
  subst j
  have low := (real_iff (A := B.val) rfl).mp r
  have mz : Internal.Match W n p x z := fun i hi => ⟨i,_,gp i hi,(hz i hi).choose_spec⟩
  obtain ⟨d,hd,rd⟩ := subtuple W Z B.val R₁ δ _ _ _ _ _ _ _ hb inj hx.2.1 mw
  obtain ⟨d',hd',rd'⟩ := subtuple W Z B.val L₁ δ _ _ _ _ _ _ _ low inj hx.2.1 mz
  have ed : d' = d := setExt H (fun c => Set.ext_iff.mp (hd'.trans hd.symm) c)
  subst d'
  refine ⟨m,p,z,w,b,d,s,inj,gp,mz,mw,gz,gw,low,hb,hd,rd',rd,?_⟩
  intro τ ht kt td
  have zt := low.2.2.2.1
  have zt' : Internal.Tuple W L₃ m z := by
    refine ⟨hm,zt.2.1,?_⟩
    intro i hi
    obtain ⟨a,ga,ha⟩ := zt.2.2 i hi
    exact ⟨a,ga,inVMono H ol₃ up ha⟩
  obtain ⟨e,he⟩ := types W Z B.val L₃ δ m z τ ol₃ ht (transOrd ol₃ td dl)
    (ordinalInV H ol₃ dl) zt'
  exact ⟨e,he,kt,inj,R₁,L₃,gap,x,z,left,right,rd,he,mz⟩
set_option maxHeartbeats 800000 in
theorem topsOfDefinition (φ : TupleForm 3) (B : {A // Hierarchy W A})
    (defn : ∀ η, IsOrdinal W.r η → ∀ l d,
      Core.satisfies W.r φ ![η,l,d] ↔ l = (B.val η).lower ∧ d = (B.val η).elastic)
    (ob : IsOrdinal W.r β) (db : W.r δ β) : Tops W B δ β := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨l,hl,bl⟩ := largerDomain H ob
  obtain ⟨K,C⟩ := closedLevel H hl
  obtain ⟨P,hP⟩ := (powerSetSemantics W.r).mp (H _ ((memZF _).mpr (by simp))) K
  obtain ⟨t,ot,bound⟩ := boundedProfiles Z φ K δ β P
  obtain ⟨u,ou,tu,bu⟩ := common H (asOrd.mp ot) (asOrd.mp ob)
  obtain ⟨v,hv,uv⟩ := largerDomain H (asOrd.mpr ou)
  obtain ⟨R,hR,vr⟩ := largerDomain H hv.1
  obtain ⟨R₁,or₁,sr,rr⟩ := nextOrd H hR.1
  have br := transOrd hR.1 (transOrd hv.1 bu uv) vr
  obtain ⟨a,ha⟩ := entrySet Z K δ R R₁ (B.val R₁).lower (B.val R₁).elastic
  have high : Profile φ W K δ β a R :=
    ⟨hR,br,R₁,_,_,sr,or₁,(defn _ or₁ _ _).mpr ⟨rfl,rfl⟩,ha⟩
  have ap := (hP a).mpr (fun c hc => ((ha c).mp hc).1)
  obtain ⟨L,lt',hL,bl',L₁,p,q,sl,ol₁,hpq,low⟩ := bound a ap ⟨R,high⟩
  obtain ⟨rfl,rfl⟩ := (defn _ ol₁ _ _).mp hpq
  have lv := transOrd hv.1 (transOrd (asOrd.mpr ou) lt' tu) uv
  have lr := transOrd hR.1 lv vr
  obtain ⟨L₂,ol₂,s₂,l₂⟩ := nextOrd H ol₁
  obtain ⟨L₃,ol₃,s₃,l₃⟩ := nextOrd H ol₂
  have l₃v := belowLimit H s₃ ol₃ hv (belowLimit H s₂ ol₂ hv (belowLimit H sl ol₁ hv lv))
  have ll₃ := transOrd ol₃ (transOrd ol₂ ((sl L).mpr (.inr rfl)) l₂) l₃
  refine ⟨L,R,v,L₁,L₂,L₃,R₁,hL,hR,bl',lr,hv,lv,vr,sl,s₂,s₃,sr,?_,?_⟩
  · refine internalTransfer Z B hl bl C ob db br rr or₁
      (transOrd ol₃ (transOrd hL.1 db bl') ll₃) ol₃ (transOrd ol₃ l₂ l₃) l₃v (transOrd or₁ vr rr) ?_
    exact fun c hc he => ((low c).mp ((ha c).mpr ⟨hc,he⟩)).2
  intro n y hy κ hk kd
  obtain ⟨b,hb⟩ := topType Z B.val or₁ br rr db ob y hy hk kd
  have small := codeSmall Z hl bl C ob db kd y hy hb
  have mema := (ha _).mpr ⟨small,(entryIff H B.val y).mpr hb⟩
  have hb' := (entryIff H B.val y).mp ((low _).mp mema).2
  obtain ⟨d,hd,rd⟩ := dropLast Z y hb
  obtain ⟨d',hd',rd'⟩ := dropLast Z y hb'
  have ed : d' = d := setExt H (fun c => Set.ext_iff.mp (hd'.trans hd.symm) c)
  subst d'
  refine ⟨b,d,hb',hb,hd,rd',rd,?_⟩
  intro τ ht kt td
  obtain ⟨e,he⟩ := topType Z B.val ol₃ bl' ll₃ db ob y hy ht td
  exact ⟨e,he,kt,injectionValid H (keep n),R₁,L₃,v,_,_,l₃v,transOrd or₁ vr rr,
    rd,he,oldMatch H y L⟩

omit Z in
theorem interchangeable : Expected.interchangeable.{u} := by
  obtain ⟨φ,hφ⟩ := D01_09c2.uniform.{u}
  refine ⟨φ,?_⟩
  intro M _ W Z
  obtain ⟨A,hA,defn⟩ := hφ W Z
  exact ⟨⟨A,hA⟩,defn,fun _ _ ob db => topsOfDefinition Z φ ⟨A,hA⟩ defn ob db⟩


end PC2D1.FND06.D01_09c5

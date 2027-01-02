import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TypeArchive
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c1

import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
open PC2D1.FND06.D01_09c2 PC2D1.FND06.TypeArchive
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
universe u
namespace PC2D1.FND06.D01_09c3
variable {M : Type u} [Nonempty M] {W : World M} {A : M → Stage M}
  {δ η κ β n x : M}

theorem tupleCode (F : modelsZF W.r) {m : ℕ} {v : Fin m → M}
    (h : ∀ i, inV W (v i) η) :
    Internal.Tuple W η (W.num m) (vectorCode W m v) := by
  refine ⟨numNat F m,vectorVec F v,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := numIndex hi
  exact ⟨_,vectorGet F v k,h k⟩

def Moves (W : World M) (A : M → Stage M) (δ η κ n x : M) :=
  ∀ l, Domain W l → W.r κ l → W.r l δ →
    ∃ e : Over W, inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r l e.B.support ∧
      Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ b, Internal.Realizes W A η δ n x κ b ∧
        Internal.Stretch W e l n κ b (Internal.completeType W A η n l δ x)

theorem finish (Z : SetTheory.models W.r Core.ZFC) (ha : Hierarchy W A)
    (id : Inacc W δ) (o : IsOrdinal W.r η) (de : W.r δ η)
    {m : ℕ} {v : Fin m → M} (h : ∀ i, inV W (v i) η)
    (ik : Inacc W κ) (kd : W.r κ δ)
    (move : Moves W A δ η κ (W.num m) (vectorCode W m v)) :
    ∃ s b, Internal.Succ W η s ∧ Realizes W A s δ v ⟨κ,b⟩ ∧
      Elastic W (⟨κ,b⟩ : Fields M m) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have oe := (ordinalRealize W.r (fun _ => η) ()).2.1.mp o
  obtain ⟨s,os,hs⟩ := HierarchyProof.successorOrd F oe
  have so := (ordinalRealize W.r (fun _ => s) ()).2.1.mpr os
  have es := (hs η).mpr (.inr rfl)
  have tk := (inaccDomain F ik (numNat F m)).1
  obtain ⟨b,hb⟩ := types W Z A s δ _ _ κ so tk
    (os.1 η es κ (oe.1 δ de κ kd)) (ordinalInV F so (os.1 η es δ de))
    (tupleCode F (fun i => inVMono F so es (h i)))
  refine ⟨s,b,hs,hb,(elasticTest W Z A ha s δ so ⟨κ,b⟩ v hb).mpr ?_⟩
  exact ⟨id,ik,kd,η,hs,ordinalInV F o de,tupleCode F h,move⟩

theorem strongAbove (Z : SetTheory.models W.r Core.ZFC)
    (wd : Woodin.IsWoodin W.r δ) {H} (sub : setIncl W.r H δ)
    (ne : ∃ i, W.r i H) (bd : ∀ i, W.r i H → W.r β i) :
    ∃ k, W.r β k ∧ Inacc W k ∧ Woodin.StrongBelow W.r δ H k := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨k,s⟩ := wd.2.2 H sub
  obtain ⟨a,ia,ad,_⟩ := (WoodinSize.size W.r Z δ wd).2 i (sub i hi)
  obtain ⟨m,⟨z,hz,zk⟩,_⟩ := WoodinSize.testPoint Z s i a hi ia ad
  exact ⟨k,(ordMember wd.1.1 s.2.2.1).1 z zk β (bd z hz),
    Measure.stronglyInaccessible W.r Z k m,s⟩


/-- Each translated code has the same truth value for every larger domain.
This pointwise version also controls false formulas. -/
theorem renamedMem (F : modelsZF W.r) {l c d b}
    (r : Internal.Realizes W A η δ n x κ b) (lt : W.r l κ)
    (h : Internal.rename W n l none (some l) c d) :
    inV W d κ ∧ (W.r d b ↔ Internal.truth W (A η) η n l δ x c) := by
  have o := r.1.1
  have lh := ordinalInV F o lt
  let R := Internal.free W n l none (some l)
  have ren : Renaming W.r (Internal.free W n l none none) R
      (Internal.free W n κ none none) := by
    refine ⟨dFree F _ _ _ _,dFree F _ _ _ _,dFree F _ _ _ _,?_,?_⟩
    · rintro a b (⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨y,hy,rfl,_⟩)
      · exact ⟨_,.inl ⟨i,hi,rfl,i,rfl,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨y,hy,rfl,rfl⟩))⟩
    · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨y,hy,rfl,rfl⟩)
      · change j = i at hj
        subst j
        constructor <;> exact .inl ⟨i,hi,rfl,i,rfl,rfl⟩
      · constructor <;> exact .inr (.inl ⟨rfl,rfl⟩)
      · exact ⟨.inr (.inr (.inl ⟨rfl,rfl⟩)),.inr (.inr (.inr ⟨l,lh,rfl,rfl⟩))⟩
      · exact ⟨.inr (.inr (.inr ⟨y,hy,rfl,rfl⟩)),.inr (.inr (.inr ⟨y,inVMono F o lt hy,rfl,rfl⟩))⟩
  have agree : Agree R (Internal.value W n l δ x) (Internal.value W n κ δ x) := by
    rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨y,hy,rfl,rfl⟩) z
    · change j = i at hj
      subst j
      simp [Internal.value,pairEq,numEq]
    · simp [Internal.value,pairEq,numEq]
    · simp [Internal.value,pairEq,numEq,Option.elim]
      grind
    · have hy' := inVMono F o lt hy
      simp [Internal.value,pairEq,numEq]
      grind
  have al : Aligned W (W.num 0) (W.num 0) := deriveAtom fun _ => .inl ⟨rfl,rfl⟩
  have legal : Internal.legal W n κ d := (renValid F ren c _ d h).2
  obtain ⟨K,C⟩ := closedLevel F r.1
  refine ⟨(C.level d).mpr (legalBound F C r.2.2.2.1.1 legal),?_⟩
  rw [r.mem_iff, and_iff_right legal]
  exact (evalAgree F ren.mid (dValue F n l δ x) (dValue F n κ δ x)
    (valueUnique F n l δ x) (valueUnique F n κ δ x) agree (A η) r.2.2.1.1
    c _ _ al d h (W.num 1)).symm


def Relevant (W : World M) (n γ d : M) :=
  ∃ l c, W.r l γ ∧ Internal.rename W n l none (some l) c d

theorem stable (F : modelsZF W.r) {γ b t d}
    (r : Internal.Realizes W A η δ n x γ b)
    (s : Internal.Realizes W A η δ n x κ t) (lt : W.r γ κ)
    (h : Relevant W n γ d) : W.r d b ↔ W.r d t := by
  obtain ⟨l,c,lg,hc⟩ := h
  have lk := ((ordinalRealize W.r (fun _ => κ) ()).2.1.mp s.1.1).1 γ lt l lg
  exact (renamedMem F r lg hc).2.trans (renamedMem F s lk hc).2.symm

theorem project (F : modelsZF W.r) {γ b t l}
    (r : Internal.Realizes W A η δ n x γ b)
    (hl : Domain W l) (lg : W.r l γ) (lk : W.r l κ)
    (agree : ∀ d, inV W d γ → Relevant W n γ d → (W.r d b ↔ W.r d t)) :
    Internal.completeType W A η n l δ x = Internal.pr W l n κ t := by
  have ne : l ≠ κ := fun e => irreflSet F κ (e ▸ lk)
  ext c
  simp only [Internal.pr,Internal.completeType,Set.mem_ofPred_eq,ne,lk,hl,false_and,false_or,true_and]
  rw [domainTranslation F (A η) δ n x r.2.2.1.1 r.1.1 lg c]
  refine exists_congr fun d => and_congr_right fun hd => ?_
  exact r.mem_iff.symm.trans (agree d (renamedMem F r lg hd).1 ⟨l,c,lg,hd⟩)

open JointFoundations.FND02.Reflection
theorem dRelevant (Z : SetTheory.models W.r Core.ZFC) {α : Type} (n γ d : α) :
    D W.r (fun s => Relevant W (s n) (s γ) (s d)) := by
  unfold Relevant
  apply D.ex
  apply D.ex
  apply D.and
  · exact D.mem _ _ _
  obtain ⟨p,hp⟩ := Uniform.rename.{u} (0 : Fin 5) 1 2 3 4
  exact ⟨Fin 5,inferInstance,p,fun i => .inl (![some (some n),some none,some none,none,some (some d)] i),
    fun s => hp W Z _⟩


/-- Two margins of the membership matrix record truth and relevance.
The corner marks the row even when no formula is selected. -/
def Cell (W : World M) (γ n e b i k : M) :=
  (i = γ ∧ k = γ) ∨
  (W.r i γ ∧ W.r k γ ∧ Edge W e i k) ∨
  (W.r i γ ∧ k = γ ∧ ∃ d, graphValue W.r e i d ∧ W.r d b) ∨
  (i = γ ∧ W.r k γ ∧ ∃ d, graphValue W.r e k d ∧ Relevant W n γ d)

def Mark (W : World M) (p G β δ z : M) :=
  ∃ γ n e b i k, W.r β γ ∧ W.r γ δ ∧ Inacc W γ ∧
    graphValue W.r G γ (W.pair n (W.pair e b)) ∧ Cell W γ n e b i k ∧ Triple W p γ i k z

theorem marks (Z : SetTheory.models W.r Core.ZFC) {p G}
    (T : Table W p δ) (od : isOrdSet W.r δ)
    (rows : Rows W A η δ n x β G) (wd : Woodin.IsWoodin W.r δ) (bd : W.r β δ) :
    ∃ H, setIncl W.r H δ ∧ (∃ z, W.r z H) ∧ (∀ z, W.r z H → W.r β z) ∧
      ∀ z, W.r z H ↔ Mark W p G β δ z := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have cell {α : Type} (a m e b i k : α) :
      D W.r (fun s => Cell W (s a) (s m) (s e) (s b) (s i) (s k)) := by
    unfold Cell Edge
    repeat' first
      | refine dRelevant Z _ _ _ | refine graphD _ _ _ _
      | refine deq _ _ _ | refine D.mem _ _ _ | apply dor | apply D.ex | apply D.and
  have dm (a t z : Fin 3) : D W.r (fun s => Mark W p G (s a) (s t) (s z)) := by
    unfold Mark Triple
    repeat' first
      | refine cell _ _ _ _ _ _ | refine dInacc (W := W) _
      | refine dRow F _ _ _ _ _ | refine dIndex F _ _ _ _ | refine D.mem _ _ _
      | apply D.ex | apply D.and
  obtain ⟨H,h⟩ := cutSet F δ (P := Mark W p G β δ) ((dm 0 1 2).sub ![.inr β,.inr δ,.inl ()])
  have eq (z) : W.r z H ↔ Mark W p G β δ z := by
    rw [h]
    apply and_iff_right_of_imp
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,v⟩
    obtain ⟨C,r⟩ := T
    obtain ⟨i,j,rfl⟩ := (r _ _ _).mp v
    exact (C.pair ⟨_,i⟩ ⟨_,j⟩).property
  refine ⟨H,fun z hz => ((h z).mp hz).1,?_,?_,eq⟩
  · obtain ⟨a,ba,ad,ma⟩ := (WoodinSize.size _ Z δ wd).2 β bd
    have ia : Inacc W a := Measure.stronglyInaccessible _ Z a ma
    obtain ⟨d,hd,_,row⟩ := rows
    obtain ⟨e,b,v,_⟩ := row a ((hd a).mpr ⟨ba,ad,ia⟩)
    obtain ⟨z,u⟩ := T.triple ad ad ad
    exact ⟨z,(eq z).mpr ⟨a,n,e,b,a,a,ba,ad,ia,v,.inl ⟨rfl,rfl⟩,u⟩⟩
  intro z hz
  obtain ⟨a,_,_,_,_,_,ba,_,_,_,_,_,_,t⟩ := (eq z).mp hz
  rcases (T.dominate F _ _ _ t).1 with az|az
  · exact (ordMember od ((h z).mp hz).1).1 a az β ba
  · exact az ▸ ba

def Read (W : World M) (p H γ e t : M) :=
  graphOn W.r e γ ∧
  Collapse.equation W.r (fun i => W.r i γ) (Bit W p H γ) (graphValue W.r e) ∧
  ∀ i, W.r i γ → Bit W p H γ γ i → ∀ d, graphValue W.r e i d →
    (Bit W p H γ i γ ↔ W.r d t)

def Law (W : World M) (p H κ t : M) :=
  ∀ γ, W.r γ κ → Bit W p H γ γ γ → ∃ e, Read W p H γ e t

open Uniform in
theorem uLaw {α : Type} (p H κ t : α) :
    U.{u} (fun W s => Law W (s p) (s H) (s κ) (s t)) := by
  unfold Law Read Collapse.equation
  repeat' first
      | refine uniformBit _ _ _ _ _ | refine Uniform.mem _ _
      | refine Uniform.gv _ _ _ | refine Uniform.graph _ _
      | apply U.all | apply U.ex | apply U.imp | apply U.iff | apply U.and


variable {p G H γ e b : M}

structure Matrix (W : World M) (p H γ n e b : M) : Prop where
  mark : Bit W p H γ γ γ
  graph : graphOn W.r e γ
  collapse : Collapse.equation W.r (fun i => W.r i γ) (Bit W p H γ) (graphValue W.r e)
  truth : ∀ i, W.r i γ → ∀ d, graphValue W.r e i d → (Bit W p H γ i γ ↔ W.r d b)
  relevant : ∀ i, W.r i γ → ∀ d, graphValue W.r e i d → (Bit W p H γ γ i ↔ Relevant W n γ d)

theorem matrix (F : modelsZF W.r) (T : Table W p δ) (od : isOrdSet W.r δ)
    (h : ∀ z, W.r z H ↔ Mark W p G β δ z) {a} (hg : graphOn W.r G a)
    (bg : W.r β γ) (gd : W.r γ δ) (ig : Inacc W γ)
    (row : graphValue W.r G γ (W.pair n (W.pair e b))) (en : EnumV W γ e)
    (dom : Domain W γ) : Matrix W p H γ n e b := by
  have read {i k} (hi : W.r i δ) (hk : W.r k δ) : Bit W p H γ i k ↔ Cell W γ n e b i k := by
    constructor
    · rintro ⟨z,t,hz⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,v,u,s⟩ := (h z).mp hz
      obtain ⟨rfl,rfl,rfl⟩ := T.tripleInj t s
      have eq := (hg.1.2 γ ((hg.1.1 γ).mpr ⟨_,row⟩)).unique row v
      obtain ⟨rfl,eq'⟩ := W.pair_injective eq
      obtain ⟨rfl,rfl⟩ := W.pair_injective eq'
      exact u
    · intro u
      obtain ⟨z,t⟩ := T.triple gd hi hk
      exact ⟨z,t,(h z).mpr ⟨γ,n,e,b,i,k,bg,gd,ig,row,u,t⟩⟩
  have sub := od.1 γ gd
  have ne {i} (hi : W.r i γ) : i ≠ γ := fun eq => irreflSet F γ (eq ▸ hi)
  have edge {i k} (hi : W.r i γ) (hk : W.r k γ) : Bit W p H γ i k ↔ Edge W e i k := by
    rw [read (sub i hi) (sub k hk)]
    simp [Cell,ne hi,ne hk,hi,hk]
  refine ⟨(read gd gd).mpr (.inl ⟨rfl,rfl⟩),en.1,?_,?_,?_⟩
  · intro i y ev z
    have hi := (en.1.1.1 i).mpr ⟨y,ev⟩
    constructor
    · intro zy
      obtain ⟨K,L⟩ := closedLevel F dom
      have yz := (L.level y).mp ((en.2.1 y).mpr ⟨i,ev⟩)
      obtain ⟨k,v⟩ := (en.2.1 z).mp ((L.level z).mpr (L.trans y yz z zy))
      have hk := (en.1.1.1 k).mpr ⟨z,v⟩
      exact ⟨k,hk,(edge hk hi).mpr ⟨z,y,v,ev,zy⟩,v⟩
    · rintro ⟨k,hk,bit,v⟩
      obtain ⟨a,c,va,vc,ac⟩ := (edge hk hi).mp bit
      exact (en.1.1.2 k hk).unique va v ▸ (en.1.1.2 i hi).unique vc ev ▸ ac
  all_goals
    intro i hi d v
    first | rw [read (sub _ hi) gd] | rw [read gd (sub _ hi)]
    simp [Cell,ne hi,hi,irreflSet F]
    exact ⟨by rintro ⟨y,hy,u⟩; exact (en.1.1.2 i hi).unique hy v ▸ u,fun u => ⟨d,v,u⟩⟩


theorem groundLaw (F : modelsZF W.r) (T : Table W p δ) (od : isOrdSet W.r δ)
    (h : ∀ z, W.r z H ↔ Mark W p G β δ z) (rows : Rows W A η δ n x β G)
    {K t} (kd : W.r κ δ)
    (cl : ClosedAt W p κ) (cut : ∀ z, W.r z K ↔ W.r z H ∧ W.r z κ)
    (rt : Internal.Realizes W A η δ n x κ t) : Law W p K κ t := by
  intro g gk m
  have sub := (ordMember od kd).1 g gk
  have bits {i j} (hi : W.r i κ) (hj : W.r j κ) : Bit W p K g i j ↔ Bit W p H g i j := by
    constructor
    · rintro ⟨z,v,hz⟩
      exact ⟨z,v,((cut z).mp hz).1⟩
    · rintro ⟨z,⟨w,u,v⟩,hz⟩
      exact ⟨z,⟨w,u,v⟩,(cut z).mpr ⟨hz,(cl _ _ _ v).mpr ⟨gk,(cl _ _ _ u).mpr ⟨hi,hj⟩⟩⟩⟩
  obtain ⟨z,v,hz⟩ := (bits gk gk).mp m
  obtain ⟨_,_,_,_,_,_,bg,gd,ig,_,_,u⟩ := (h z).mp hz
  obtain ⟨rfl,_,_⟩ := T.tripleInj v u
  obtain ⟨a,ha,hg,row⟩ := rows
  obtain ⟨e,b,y,en,r,_⟩ := row _ ((ha _).mpr ⟨bg,gd,ig⟩)
  have mat := matrix F T od h hg bg gd ig y en r.1
  refine ⟨e,en.1,?_,?_⟩
  · intro i d ev w
    have hi := sub i ((en.1.1.1 i).mpr ⟨_,ev⟩)
    rw [mat.collapse i d ev]
    exact exists_congr fun j => and_congr_right fun hj =>
      and_congr_left' (bits (sub j hj) hi).symm
  intro i hi bit d ev
  have rel := (mat.relevant i hi d ev).mp ((bits gk (sub i hi)).mp bit)
  exact (bits (sub i hi) gk).trans ((mat.truth i hi d ev).trans (stable F r rt gk rel))

theorem readUp {N : Type u} [Nonempty N] {U : World N} {j : N ↪ M}
    (J : Inclusion U W j) {q K g f t : N} (hr : Read U q K g f t)
    (bits : ∀ i k, (U.r i g ∨ i = g) → (U.r k g ∨ k = g) →
      (Bit U q K g i k ↔ Bit W p H (j g) (j i) (j k))) :
    Read W p H (j g) (j f) (j t) := by
  obtain ⟨gr,col,tr⟩ := hr
  refine ⟨J.graph gr,?_,?_⟩
  · intro a y ev z
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp (((J.graph gr).1.1 a).mpr ⟨y,ev⟩)
    obtain ⟨x,rfl⟩ := J.valuePreimage ev
    have h := col i x ((J.gv _ _ _).mp ev)
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := (J.members _ _).mp hz
      obtain ⟨k,hk,u,v⟩ := (h w).mp hw
      exact ⟨j k,(J.mem _ _).mpr hk,(bits _ _ (.inl hk) (.inl hi)).mp u,(J.gv _ _ _).mpr v⟩
    · rintro ⟨k,hk,u,v⟩
      obtain ⟨s,hs,rfl⟩ := (J.members _ _).mp hk
      obtain ⟨w,rfl⟩ := J.valuePreimage v
      exact (J.mem _ _).mpr ((h w).mpr ⟨s,hs,(bits _ _ (.inl hs) (.inl hi)).mpr u,(J.gv _ _ _).mp v⟩)
  intro i hi m d ev
  obtain ⟨k,hk,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨w,rfl⟩ := J.valuePreimage ev
  exact (bits k g (.inl hk) (.inr rfl)).symm.trans
    ((tr k hk ((bits g k (.inr rfl) (.inl hk)).mpr m) w ((J.gv _ _ _).mp ev)).trans (J.mem _ _).symm)

theorem compareRead (F : modelsZF W.r) {f t}
    (mat : Matrix W p H γ n e b) (en : EnumV W γ e) (r : Read W p H γ f t) :
    ∀ d, inV W d γ → Relevant W n γ d → (W.r d b ↔ W.r d t) := by
  obtain rfl := collapseUnique F mat.graph r.1 mat.collapse r.2.1
  intro d hd rel
  obtain ⟨i,v⟩ := (en.2.1 d).mp hd
  have hi := (en.1.1.1 i).mpr ⟨d,v⟩
  exact (mat.truth i hi d v).symm.trans (r.2.2 i hi ((mat.relevant i hi d v).mpr rel) d v)


open Uniform in
theorem uTable {α : Type} (p δ : α) :
    U.{u} (fun W s => Table W (s p) (s δ)) := by
  have d : U.{u} (fun W s => ∀ a b z, Index W (s p) a b z → W.r a (s δ) ∧ W.r b (s δ)) := by
    repeat' first
      | refine uniformIndex _ _ _ _
      | refine Uniform.mem _ _
      | apply U.all | apply U.imp | apply U.and
  apply ((uChart p δ).and d).congr
  intro V _ U _ s
  constructor
  · rintro ⟨chart,dom⟩
    obtain ⟨C,h⟩ := Raw.chartExists chart
    refine ⟨C,fun a b z => ?_⟩
    constructor
    · intro v
      obtain ⟨i,k⟩ := dom _ _ _ v
      exact ⟨i,k,(h ⟨a,i⟩ ⟨b,k⟩ z).mp ⟨_,rfl,v⟩⟩
    · rintro ⟨i,k,v⟩
      simpa [Raw.Code,Index] using (h ⟨a,i⟩ ⟨b,k⟩ z).mpr v
  intro T
  refine ⟨T.chart,?_⟩
  obtain ⟨C,h⟩ := T
  intro a b z v
  obtain ⟨i,k,_⟩ := (h _ _ _).mp v
  exact ⟨i,k⟩

theorem worldOf {r : M → M → Prop} (F : modelsZF r) : ∃ U : World M, U.r = r := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists r F
  obtain ⟨z,hz,h⟩ := ho.1.1
  let next (i : Below r o) : Below r o :=
    ⟨(ho.1.2 _ i.property).choose,(ho.1.2 _ i.property).choose_spec.1⟩
  let ns : ℕ → Below r o := Nat.rec ⟨z,hz⟩ (fun _ i => next i)
  exact ⟨⟨r,fun a b => (pairExists r F a b).exists.choose,fun i => (ns i).val,
    fun a b => (pairExists r F a b).exists.choose_spec,h,
    fun i => (ho.1.2 _ (ns i).property).choose_spec.2⟩,rfl⟩

open FirstOrder.Language in
theorem target {N : Set M} {j : M → N} (Z : SetTheory.models W.r Core.ZFC)
    (C : Core.classEmbedding W.r N j) [Nonempty N] :
    SetTheory.models (fun a b : N => W.r a.val b.val) Core.ZFC := by
  intro σ h
  let p : TupleForm 0 := Formula.relabel Empty.elim σ
  have t := C.2.2 p default
  simp only [Core.satisfies,p,Formula.realize_relabel] at t
  have q := Z σ h
  unfold Core.satisfies at q ⊢
  rw [Subsingleton.elim ((j ∘ (default : Fin 0 → M)) ∘ Empty.elim) default,
    Subsingleton.elim ((default : Fin 0 → M) ∘ Empty.elim) default] at t
  exact t.mp q

theorem liftLaw {N : Set M} {j : M → N} [Nonempty N] {U : World N}
    (Z : SetTheory.models W.r Core.ZFC) (Y : SetTheory.models U.r Core.ZFC)
    (C : Core.classEmbedding W.r N j) (ur : U.r = fun a b => W.r a.val b.val)
    {t} (T : Table W p δ) (law : Law W p H κ t) :
    Table U (j p) (j δ) ∧ Law U (j p) (j H) (j κ) (j t) := by
  obtain ⟨φ,h⟩ := (uTable.{u} (0 : Fin 5) 1).and (uLaw 0 2 3 4)
  let s := ![p,δ,H,κ,t]
  apply (h U Y (j ∘ s)).mp
  rw [ur]
  exact (C.2.2 φ s).mp ((h W Z s).mpr ⟨T,law⟩)


theorem transfer {N : Set M} {j : M → N} {K t θ}
    (Z : SetTheory.models W.r Core.ZFC) (C : Core.classEmbedding W.r N j)
    (kd : W.r κ δ) (T : Table W p δ) (law : Law W p K κ t)
    (it : Inacc W θ) (inc : setIncl W.r θ δ)
    (le : θ = (j κ).val ∨ W.r θ (j κ).val)
    (trace : ∀ i, W.r i θ → (W.r i (j K).val ↔ W.r i H))
    (gt : W.r γ θ) (m : Bit W p H γ γ γ) :
    ∃ f, Read W p H γ f (j t).val := by
  let : Nonempty N := ⟨j κ⟩
  have Z' := target Z C
  obtain ⟨U,ur⟩ := worldOf (r := fun a b : N => W.r a.val b.val)
    (fun _ h => Z' _ (.inr h))
  have Y : SetTheory.models U.r Core.ZFC := ur.symm ▸ Z'
  obtain ⟨Q,L⟩ := liftLaw Z Y C ur T law
  let v : N ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
  have J : Inclusion U W v := by
    refine ⟨fun _ h => Y _ (.inr h),fun _ h => Z _ (.inr h),?_⟩
    intro a z
    rw [ur]
    exact ⟨fun h => ⟨⟨z,C.1 h a.property⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩; exact h⟩
  have jk : U.r (j κ) (j δ) := (J.mem _ _).mp ((classMap_mem (C.2.2 (Core.mem (0 : Fin 2) 1)) _ _).mp kd)
  obtain ⟨D,_⟩ := id Q
  have od := (ordinalRealize U.r (fun _ => j δ) ()).2.1.mp D.ord
  have ok := ordMember od jk
  have tn : θ ∈ N := le.elim (fun h => h.symm ▸ (j κ).property) (fun h => C.1 h (j κ).property)
  let a : N := ⟨θ,tn⟩
  have la : a = j κ ∨ U.r a (j κ) := le.imp (fun h => Subtype.ext h) (J.mem _ _).mp
  have ad : U.r a (j δ) := la.elim (fun h => h.symm ▸ jk) (od.1 _ jk _)
  have oa := ordMember od ad
  have sub := od.1 a ad
  have cmp {i k : N} (hi : U.r i a) (hk : U.r k a) (z : N) := J.compare (Q.localIndex oa sub) (T.localIndex (θ := v a) (cardinalOfInacc it).1.1 inc) hi hk z
  have cl : ClosedAt U (j p) a := by
    intro i k z h
    constructor
    · intro hz
      obtain ⟨l,r⟩ := Q.dominate J.ground z i k h
      exact ⟨l.elim (oa.1 z hz _) (fun e => e.symm ▸ hz),r.elim (oa.1 z hz _) (fun e => e.symm ▸ hz)⟩
    · rintro ⟨hi,hk⟩
      exact (J.mem _ _).mp ((T.closed Z it inc _ _ _ ((cmp hi hk z).mp h)).mpr
        ⟨(J.mem _ _).mpr hi,(J.mem _ _).mpr hk⟩)
  let g : N := ⟨γ,C.1 gt tn⟩
  have ga : U.r g a := (J.mem _ _).mp gt
  have gk : U.r g (j κ) := la.elim (fun h => h ▸ ga) (fun h => ok.1 a h g ga)
  have below (i) (h : U.r i g ∨ i = g) := h.elim (oa.1 g ga i) (fun e => e.symm ▸ ga)
  have bits (i k) (hi : U.r i g ∨ i = g) (hk : U.r k g ∨ k = g) :
      Bit U (j p) (j K) g i k ↔ Bit W p H (v g) (v i) (v k) :=
    Inclusion.bit Q T sub cl (fun _ _ z x y => cmp x y z)
      (fun z hz => (J.mem _ _).symm.trans (trace _ ((J.mem _ _).mpr hz))) ga (below i hi) (below k hk)
  obtain ⟨f,hf⟩ := L g gk ((bits g g (.inr rfl) (.inr rfl)).mpr m)
  exact ⟨_,readUp J hf bits⟩


section Images
open ExtenderTruth ExtenderTruth.Codes D01_09c1
variable {E : Over W} {N : Set M} {j : M → N}
    {ρ : ExtenderTruth.Rep E.B → Ordinal.{0}} {c : Ult E.E.toShort ρ ≃ N}

omit [Nonempty M] in
theorem baseOf (E : Over W) : UniverseBase E.B :=
  ⟨E.ground.trans E.ambient.symm,E.cut,E.id⟩

theorem seed (f g : Fn E.B) (i k : E.B.Lg) :
    seedMem W E f.val i g.val k ↔ atom E.E.toShort E.B.s (f,i) (g,k) := by
  have ev (a b : E.B.K) :
      (∃ x y, graphValue W.r f.val a.val x ∧ graphValue W.r g.val b.val y ∧ W.r x y) ↔
        E.B.s (value f a) (value g b) := by
    simp only [← E.ambient,valReal (baseOf E), (baseOf E).rel]
    exact ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  constructor
  · rintro ⟨X,h,u⟩
    exact ⟨fun t => PreExtender.tuple E.B.large.pair 1 t ∈ E.E.image X,
      ⟨X,fun t => ((h (t 0) (t 1)).trans (ev _ _)).symm,fun _ => Iff.rfl⟩,u⟩
  rintro ⟨D,⟨X,h,v⟩,u⟩
  exact ⟨X,fun a b => (h ![a,b]).symm.trans (ev a b).symm,(v _).mp u⟩

theorem rangeRep {a : M} (f : Fn E.B) :
    TypeRecords.Rep W E.B.κ a f.val ↔ ∀ i, W.r (value f i) a := by
  unfold TypeRecords.Rep
  rw [← E.ambient]
  constructor
  · intro h i
    exact h.2 _ _ ((valReal (baseOf E) f i _).mpr rfl)
  intro h
  have g := (fnReal (baseOf E) _).mpr f.property
  refine ⟨g,?_⟩
  intro i y v
  let k : E.B.K := ⟨i,(g.1.1 _).mpr ⟨y,v⟩⟩
  exact (valReal (baseOf E) f k y).mp v ▸ h k

def Equation (W : World M) (E : Over W) (a C : M) :=
  ∀ f, TypeRecords.Rep W E.B.κ a f → ∀ i : E.B.Lg,
    (∃! b, graphValue W.r C (W.pair f i.val) b) ∧
    ∀ b, graphValue W.r C (W.pair f i.val) b → ∀ z, W.r z b ↔
      ∃ g, TypeRecords.Rep W E.B.κ a g ∧ ∃ k : E.B.Lg, seedMem W E g k f i ∧
        graphValue W.r C (W.pair g k.val) z

theorem mapsRep (F : modelsZF W.r) (a κ : M) :
    ∃ L, ∀ f, W.r f L ↔ TypeRecords.Rep W κ a f := by
  obtain ⟨L,h⟩ := (existsMaps _ F κ a).exists
  refine ⟨L,fun f => (h f).trans ?_⟩
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    rintro i y ⟨p,hp,k⟩
    obtain ⟨u,_,v,hv,l⟩ := hg p hp
    obtain ⟨_,rfl⟩ := (pairEquality _ F _ _ _ _ _ _ k l).mp rfl
    exact hv
  rintro ⟨g,hg⟩
  refine ⟨g,?_⟩
  intro p hp
  obtain ⟨i,hi,y,k⟩ := g.2 p hp
  exact ⟨i,hi,y,hg _ _ ⟨p,hp,k⟩,k⟩


theorem eqUnique (F : modelsZF W.r) {a C D : M}
    (u : Equation W E a C) (v : Equation W E a D) :
    ∀ b f, TypeRecords.Rep W E.B.κ a f → ∀ i : E.B.Lg,
      graphValue W.r C (W.pair f i.val) b → graphValue W.r D (W.pair f i.val) b := by
  obtain ⟨L,hL⟩ := mapsRep F a E.B.κ
  let P := fun b => ∀ f, W.r f L → ∀ i, W.r i E.B.support →
    graphValue W.r C (W.pair f i) b → graphValue W.r D (W.pair f i) b
  have dp : Reflection.D W.r (fun s : Unit → M => P (s ())) := by
    have d {α : Type} (g : M) (x y z : α) :
        Reflection.D W.r (fun s => graphValue W.r g (W.pair (s x) (s y)) (s z)) := by
      have h : Reflection.D W.r (fun s : α → M =>
          ∃ p, p = W.pair (s x) (s y) ∧ graphValue W.r g p (s z)) := by
        apply Reflection.D.ex
        exact (dpair F _ _ _).and (dgraph _ _ _)
      exact h.cong fun _ => by simp
    unfold P
    repeat' first
      | refine d _ _ _ _
      | refine memC _ _ _
      | apply Reflection.D.all | apply Reflection.D.imp
  have all (b) : P b := by
    refine setInduction F dp ?_ b
    intro y ih f hf i hi vc
    let k : E.B.Lg := ⟨i,by simpa only [E.ambient]⟩
    have s := u f ((hL _).mp hf) k
    have t := v f ((hL _).mp hf) k
    obtain ⟨z,vz⟩ := t.1.exists
    suffices y = z by rwa [this]
    apply setExt F
    intro w
    constructor
    · intro wy
      obtain ⟨g,hg,l,edge,vg⟩ := (s.2 y vc w).mp wy
      exact (t.2 z vz w).mpr ⟨g,hg,l,edge,ih w wy g ((hL _).mpr hg) _ (by simpa only [E.ambient] using l.property) vg⟩
    intro wz
    obtain ⟨g,hg,l,edge,vg⟩ := (t.2 z vz w).mp wz
    obtain ⟨r,vr⟩ := (u g hg l).1.exists
    have ry := (s.2 y vc r).mpr ⟨g,hg,l,edge,vr⟩
    exact (v g hg l).1.unique (ih r ry g ((hL _).mpr hg) _ (by simpa only [E.ambient] using l.property) vr) vg ▸ ry
  exact fun b f hf i => all b f ((hL _).mpr hf) i.val (by simpa only [E.ambient] using i.property)

theorem collapseGraph (F : modelsZF W.r) (real : Realization E.E.toShort ρ N j c)
    (a : M) :
    ∃ C, ∀ f : Fn E.B, TypeRecords.Rep W E.B.κ a f.val → ∀ i : E.B.Lg, ∀ y,
      graphValue W.r C (W.pair f.val i.val) y ↔ y = (c (name E.E.toShort ρ (f,i))).val := by
  obtain ⟨L,hL⟩ := mapsRep F a E.B.κ
  obtain ⟨P,hP⟩ := (existsProduct _ F L E.B.support).exists
  have domain : ∀ p, E.B.r p P → ∃ x : ExtenderTruth.Rep E.B, pairCode x p := by
    intro p hp
    rw [E.ambient] at hp
    obtain ⟨f,hf,i,hi,h⟩ := (hP _).mp hp
    have gf := ((hL _).mp hf).1
    rw [← E.ambient] at gf hi h
    exact ⟨(⟨f,(fnReal (baseOf E) _).mp gf⟩,⟨i,hi⟩),h⟩
  obtain ⟨C,g,v⟩ := real.coded P domain
  refine ⟨C,?_⟩
  intro f hf i y
  have hi : W.r i.val E.B.support := by simpa only [E.ambient] using i.property
  have hp := (hP _).mpr ⟨_,(hL _).mpr hf,i.val,hi,W.pairs f.val i.val⟩
  have k := W.pairs f.val i.val
  rw [← E.ambient] at hp k ⊢
  have val := (v _ _).mpr ⟨hp,(f,i),k,rfl⟩
  exact ⟨fun h => (g.1.2 _ hp).unique h val,fun h => h.symm ▸ val⟩


theorem imageIff (Z : SetTheory.models W.r Core.ZFC)
    (real : Realization E.E.toShort ρ N j c) (x y : M) :
    Image W E x y ↔ y = (j x).val := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ZB : SetTheory.models E.B.r Core.ZFC := E.ambient.symm ▸ Z
  obtain ⟨laws,_,I,_,S⟩ := ((D01_09a1.onUniverse (baseOf E) ZB E.E).1 ρ).1
  obtain ⟨f,hf⟩ := ExtenderTruth.constant
    (fragment (baseOf E) (fun _ h => ZB _ (.inr h)) (ZB _ (.inl rfl))) x
  have ev (g : Fn E.B) (i : E.B.K) (z) : graphValue W.r g.val i.val z ↔ value g i = z := by
    simpa only [E.ambient] using valReal (baseOf E) g i z
  have fn {a g} (hg : TypeRecords.Rep W E.B.κ a g) : graphOn E.B.s g E.B.cut := by
    rw [E.ground,E.cut]
    exact hg.1
  have make (a) (ha : W.r x a) (tr : Core.transSet W.r a) :
      ∃ C, Equation W E a C ∧ ∀ g : Fn E.B, TypeRecords.Rep W E.B.κ a g.val →
        ∀ i : E.B.Lg, graphValue W.r C (W.pair g.val i.val) (c (name E.E.toShort ρ (g,i))).val := by
    obtain ⟨C,vc⟩ := collapseGraph F real a
    refine ⟨C,?_,fun g hg i => (vc g hg i _).mpr rfl⟩
    intro g hg i
    let u : Fn E.B := ⟨g,fn hg⟩
    have q := vc u hg i
    refine ⟨⟨_,(q _).mpr rfl,fun z => (q z).mp⟩,?_⟩
    intro b vb z
    obtain rfl := (q b).mp vb
    rw [← E.ambient]
    constructor
    · intro hz
      obtain ⟨w,hw⟩ := c.surjective ⟨z,real.emb.1 hz (c _).property⟩
      have m := (real.iso w (name E.E.toShort ρ (u,i))).mpr (by rw [hw]; exact hz)
      obtain ⟨v,k,rfl,bound⟩ := S.bounded u i w m x
      have hv : TypeRecords.Rep W E.B.κ a v.val := by
        apply (rangeRep (E := E) v).mpr
        intro l
        rcases bound l with h|⟨s,h⟩
        · rwa [h]
        · apply tr _ ((rangeRep (E := E) u).mp hg s)
          simpa only [E.ground] using h
      refine ⟨v.val,hv,k,(seed (E := E) v u k i).mpr ((laws.member _ _).mp m),?_⟩
      simpa only [E.ambient] using (vc v hv k z).mpr (congrArg Subtype.val hw.symm)
    · rintro ⟨v,hv,k,hk,hz⟩
      let w : Fn E.B := ⟨v,fn hv⟩
      have eq := (vc w hv k z).mp (by simpa only [E.ambient] using hz)
      rw [eq]
      exact (real.iso _ _).mp ((laws.member _ _).mpr ((seed (E := E) w u k i).mp hk))
  constructor
  · rintro ⟨a,D,ha,tr,eq,g,hg,cn,i,vy⟩
    obtain ⟨C,hC,h⟩ := make a ha tr
    let u : Fn E.B := ⟨g,fn hg⟩
    have co (k : E.B.K) := (ev u k x).mp (cn _ (by simpa only [E.ambient] using k.property))
    have t := (hC g hg i).1.unique (eqUnique F eq hC y g hg i vy) (h u hg i)
    rwa [real.const x u co i] at t
  rintro rfl
  obtain ⟨_,a,_,_,tr,ha,_⟩ := singletonClosure W.r F x
  obtain ⟨C,hC,h⟩ := make a ha tr
  have r : TypeRecords.Rep W E.B.κ a f.val :=
    (rangeRep (E := E) f).mpr fun i => by rwa [hf]
  let i : E.B.Lg := ⟨E.B.κ,E.B.lt⟩
  refine ⟨a,C,ha,tr,hC,f.val,r,fun z hz => ?_,i,?_⟩
  · let k : E.B.K := ⟨z,by simpa only [E.ambient] using hz⟩
    exact (ev f k x).mpr (hf k)
  · rw [← real.const x f hf i]
    exact h f r i


theorem present (Z : SetTheory.models W.r Core.ZFC)
    (real : Realization E.E.toShort ρ N j c) (z : M) :
    (∃ x y, Image W E x y ∧ W.r z y) ↔ z ∈ N := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  constructor
  · rintro ⟨x,y,h,m⟩
    rw [(imageIff Z real x y).mp h] at m
    exact real.emb.1 (by simpa only [E.ambient] using m) (j x).property
  intro hz
  obtain ⟨⟨_,⟨g,k⟩,rfl⟩,eq⟩ := c.surjective ⟨z,hz⟩
  obtain ⟨a,ha⟩ := (existsRange W.r F g.val).exists
  have ZB : SetTheory.models E.B.r Core.ZFC := E.ambient.symm ▸ Z
  have fr := fragment (baseOf E) (fun _ h => ZB _ (.inr h)) (ZB _ (.inl rfl))
  obtain ⟨f,hf⟩ := ExtenderTruth.constant fr a
  have m : edge E.E.toShort ρ (name E.E.toShort ρ (g,k)) (name E.E.toShort ρ (f,k)) := by
    rw [member fr,memIff fr]
    apply (bigTrue _).mono
    intro w _
    change E.B.s (value g (w k)) (value f (w k))
    rw [hf]
    have h := (valReal (baseOf E) g (w k) _).mpr rfl
    have v := (ha _).mpr ⟨_,by simpa only [E.ambient] using h⟩
    simpa only [E.ground] using v
  have t := (real.iso _ _).mp m
  change c (name E.E.toShort ρ (g,k)) = _ at eq
  rw [eq,real.const a _ hf] at t
  exact ⟨a,_,(imageIff Z real _ _).mpr rfl,by simpa only [E.ambient] using t⟩

theorem strength (Z : SetTheory.models W.r Core.ZFC)
    (real : Realization E.E.toShort ρ N j c)
    (all : ∀ ξ, W.r ξ E.B.support → ∀ X, setIncl W.r X ξ → X ∈ N)
    (miss : ∃ X, setIncl W.r X E.B.support ∧ X ∉ N) :
    ExactStrength W E E.B.support := by
  obtain ⟨X,hX,out⟩ := miss
  have o : IsOrdinal W.r E.B.support := by simpa only [E.ambient] using E.B.large.ord
  exact ⟨o,fun a h z s => (present Z real z).mpr (all a h z s),X,hX,
    fun h => out ((present Z real X).mp h)⟩

end Images


section Moving
open ExtenderTruth D01_09c1

theorem small (Z : SetTheory.models W.r Core.ZFC) (id : Inacc W δ)
    (E : Over W) (lt : W.r E.B.support δ) : inV W E.E.graph δ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨D,hD⟩ := (V.2.2.1 δ (cardinalOfInacc id).1.1).exists
  apply (inVIff F V hD _).mpr
  have facts := stageFacts Z id V (drel (W := W) r) hD
  have hs := facts.incl _ lt
  have cl := facts.closed
  rw [← E.ambient] at F hs cl ⊢
  exact graphSmall F cl hs E.E

/-- Keep the coded collapse when applying the factor theorem, so the
same embedding witnesses the internal image and the archive trace. -/
theorem codedMove (Z : SetTheory.models W.r Core.ZFC)
    (s : Woodin.StrongBelow W.r δ H κ) {θ}
    (kt : W.r κ θ) (td : W.r θ δ) (it : Inacc W θ) :
    ∃ E : Over W, E.B.κ = κ ∧ E.B.support = θ ∧ ExactStrength W E θ ∧
      ∃ (N : Set M) (j : M → N), Core.classEmbedding W.r N j ∧
        (∀ x, Image W E x (j x).val) ∧ (θ = (j κ).val ∨ W.r θ (j κ).val) ∧
        ∃ K, (∀ i, W.r i K ↔ W.r i H ∧ W.r i κ) ∧
          ∀ i, W.r i θ → (W.r i (j K).val ↔ W.r i H) := by
  obtain ⟨B,br,U,bk,F,w⟩ := s.2.2.2 θ td
  have zb : SetTheory.models B.r Core.ZFC := br.symm ▸ Z
  obtain ⟨P,h,_,hf⟩ := realizes.{u,0} U zb F (fun _ => 0)
  have ob : isOrdSet B.r θ := by rw [br]; exact ordMember s.1.1 td
  obtain ⟨le,⟨D,cut,test⟩,powers⟩ := witnessData U zb F ob w hf
  obtain ⟨A,ab,ua,ak,at'⟩ := enlarge U zb F hf.emb (by rw [br,bk]; exact kt) le
    (by rw [br]; exact it)
  have ar := ab.trans br
  have eqk := ak.trans bk
  have za : SetTheory.models A.r Core.ZFC := ar.symm ▸ Z
  have z : modelsZF A.r := fun _ h => za _ (.inr h)
  have emb : Core.classEmbedding A.r P h := ab.symm ▸ hf.emb
  have crit : Core.criticalPoint A.r P h A.κ := by rw [ab,ak]; exact hf.crit
  have high : A.support = (h A.κ).val ∨ A.r A.support (h A.κ).val := by
    rw [ab,ak,at']; exact le
  obtain ⟨G,tr,_,facts⟩ := Factor.factor.{u,0} ua za P h emb crit high
  let E : Over W := ⟨A,ar,ua.rel.trans ar,ua.cut,ua.coord,G⟩
  let rank : ExtenderTruth.Rep A → Ordinal.{0} := fun _ => 0
  obtain ⟨N,j,c,real⟩ := realizes ua za G rank
  obtain ⟨tj,lj⟩ := traceAt ua za G real
  rw [ar,at',eqk] at lj
  rw [br,bk] at cut
  rw [br] at test
  refine ⟨E,eqk,at',?_,N,j,ar ▸ real.emb,fun x => (imageIff (E := E) Z real x _).mpr rfl,
    lj,D,cut,?_⟩
  · have ia : Core.satisfies A.r (Core.stronglyInaccessible ()) (fun _ => A.support) := by
      rw [ar,at']; exact it
    have ps : ∀ ξ, A.r ξ A.support → ∀ X, setIncl A.r X ξ → X ∈ P := by
      rw [ab,at']; exact powers
    obtain ⟨R,T,hh,dr⟩ := Codes.hierarchyExists z
    have os := (ordinalRealize A.r (fun _ => A.support) ()).2.1.mp A.large.ord
    obtain ⟨L,hL⟩ := (hh.2.2.1 _ os).exists
    obtain ⟨K,hK⟩ := (hh.2.2.1 _ ((ordinalRealize A.r (fun _ => A.κ) ()).2.1.mp A.small.ord)).exists
    obtain ⟨_,_,_,_,fact⟩ := facts rank
    obtain ⟨_,_,allSub,X,sx,miss⟩ := fact.agreement ia R T hh dr K L hK hL
      (recover za emb high ia ps R T hh dr L hL)
    have sub : ∀ ξ, A.r ξ A.support → ∀ Y, setIncl A.r Y ξ → Y ∈ N :=
      fun ξ hξ Y sy => (presentIff z real fact.seeds
        (fun x hx => os.1 ξ hξ x (sy x hx))).mp (allSub ξ hξ Y sy)
    have out : ∃ Y, setIncl A.r Y A.support ∧ Y ∉ N :=
      ⟨X,sx,fun hx => miss ((presentIff z real fact.seeds sx).mpr hx)⟩
    rw [ar] at sub out
    rw [← at']
    exact strength (E := E) Z real sub out
  obtain ⟨X,hx⟩ := D01_09a1.inputOf ua (a := D)
    (by rw [ar,eqk]; exact fun x m => ((cut x).mp m).2)
  intro i hi
  let b : A.Lg := ⟨i,by rw [ar,at']; exact hi⟩
  have same : A.r i (j D).val ↔ A.r i (h D).val := (tj X D hx b).symm.trans (tr X D hx b)
  rw [ar] at same
  exact same.trans (test i hi)
end Moving


theorem movesAbove (Z : SetTheory.models W.r Core.ZFC) (ha : Hierarchy W A)
    (wd : Woodin.IsWoodin W.r δ) (o : IsOrdinal W.r η) (de : W.r δ η)
    (tuple : Internal.Tuple W η n x) (bd : W.r β δ) :
    ∃ k, W.r β k ∧ W.r k δ ∧ Inacc W k ∧ Moves W A δ η k n x := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have od := wd.1.1
  have oe := (ordinalRealize W.r (fun _ => η) ()).2.1.mp o
  obtain ⟨p,G,_,T,rows,_⟩ := archive W Z A ha δ η n x β wd o de tuple bd
  obtain ⟨H,sub,ne,above,marksH⟩ := marks Z T od rows wd bd
  obtain ⟨k,bk,ik,s⟩ := strongAbove Z wd sub ne above
  have kd := s.2.2.1
  have dom := (inaccDomain F ik tuple.1).1
  obtain ⟨t,rt⟩ := types W Z A η δ n x k o dom (oe.1 δ de k kd) (ordinalInV F o de) tuple
  refine ⟨k,bk,kd,ik,?_⟩
  intro l hl kl ld
  obtain ⟨id,cof⟩ := WoodinSize.size W.r Z δ wd
  obtain ⟨g,lg,gd,mg⟩ := cof l ld
  obtain ⟨θ,gt,td,mt⟩ := cof g gd
  have ig : Inacc W g := Measure.stronglyInaccessible _ Z g mg
  have it : Inacc W θ := Measure.stronglyInaccessible _ Z θ mt
  have og := ordMember od gd
  have ot := ordMember od td
  have kg := og.1 l lg k kl
  have lt := ot.1 g gt l lg
  obtain ⟨E,ek,et,str,N,j,C,img,le,K,cut,trace⟩ := codedMove Z s (ot.1 g gt k kg) td it
  have law := groundLaw F T od marksH rows kd (T.closed Z ik (od.1 k kd)) cut rt
  have bg := og.1 k kg β bk
  obtain ⟨a,ha',hg,row⟩ := rows
  obtain ⟨e,b,v,en,r,_⟩ := row g ((ha' g).mpr ⟨bg,gd,ig⟩)
  have mat := matrix F T od marksH hg bg gd ig v en r.1
  obtain ⟨f,read⟩ := transfer Z C kd T law it (od.1 θ td) le trace gt mat.mark
  have oj : isOrdSet W.r (j k).val := by
    rw [← E.ambient] at C F od kd ⊢
    exact D01_09c1.imageOrd (B := E.B) F C (ordMember od kd)
  have lj : W.r l (j k).val := le.elim (fun h => h ▸ lt) (fun h => oj.1 θ h l lt)
  refine ⟨E,small Z id E (et.symm ▸ td),ek,et.symm ▸ lt,et.symm ▸ it,et.symm ▸ str,t,rt,
    ek.symm,kl,hl,_,_,img k,img t,.inl lj,?_⟩
  exact project F r hl lg lj (compareRead F mat en read)

theorem unbounded : Expected.unbounded.{u} := by
  intro V _ U Z B hB δ η wd o de n x hx β bd
  have F : modelsZF U.r := fun _ h => Z _ (.inr h)
  obtain ⟨k,bk,kd,ik,m⟩ := movesAbove Z hB wd o de (tupleCode F hx) bd
  exact ⟨k,bk,kd,ik,finish Z hB (WoodinSize.size U.r Z δ wd).1 o de hx ik kd m⟩

end PC2D1.FND06.D01_09c3


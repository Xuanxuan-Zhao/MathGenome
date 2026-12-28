import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HierarchyAbsoluteness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CanonicalOrder
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Canonical Core.Omega Core.Truth Codes Codes.Grid
open private indBy cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

namespace Core.Canonical
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {o m n r s t u : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))

def agreeForm (i t u : α) : Form α :=
  ball i (univ ((eval (u2 t) v1 v0).iff (eval (u2 u) v1 v0)))

def lexForm (r n t u : α) : Form α :=
  bex n (agreeForm v0 (u1 t) (u1 u) ⊓ exist (exist
    (eval (u3 t) v2 v1 ⊓ eval (u3 u) v2 v0 ⊓ eval (u3 r) v1 v0)))

theorem agreeSpec (v : α → M) (i t u : α) :
    satisfies E (agreeForm i t u) v ↔ AgreeBelow E (v i) (v t) (v u) := by
  simp only [agreeForm,ball,sat_all,sat_imp,memClause,sat_iff,sat_eval,Option.elim,AgreeBelow]

theorem lexSpec (v : α → M) (r n t u : α) :
    satisfies E (lexForm r n t u) v ↔ Lex E (v r) (v n) (v t) (v u) := by
  simp only [lexForm,sat_bex,sat_inf,agreeSpec,sat_ex,sat_eval,Option.elim,Lex,and_assoc]

theorem firstDifference (H : modelsZF E) (ht : graphOn E t n) (hu : graphOn E u n)
    (ne : t ≠ u) (tr : Core.transSet E n) :
    ∃ i, E i n ∧ AgreeBelow E i t u ∧ ¬ (∀ x, graphValue E t i x ↔ graphValue E u i x)
    := by
  ·
    let test : Form (Option (Fin 2)) :=
      (univ ((eval (u2 0) v1 v0).iff (eval (u2 1) v1 v0))).not
    obtain ⟨d,hd⟩ := cut H n (fun i => ¬ ∀ x, graphValue E t i x ↔ graphValue E u i x)
      test ![t,u] (by intro i; simp only [test,sat_not,sat_all,sat_iff,sat_eval,Option.elim]; rfl)
    have nd : ∃ i, E i d := by
      by_contra k
      apply ne
      apply graphExt H ht hu
      intro i x
      by_cases hi : E i n
      · exact of_not_not (fun h => k ⟨i,(hd i).mpr ⟨hi,h⟩⟩) x
      · exact iff_of_false (fun h => hi ((ht.1.1 i).mpr ⟨x,h⟩))
          (fun h => hi ((hu.1.1 i).mpr ⟨x,h⟩))
    obtain ⟨i,hi,l⟩ := minimalMember H d nd
    obtain ⟨hin,hn⟩ := (hd i).mp hi
    exact ⟨i,hin,fun j hj => of_not_not fun e =>
      l j ((hd j).mpr ⟨tr i hin j hj,e⟩) hj,hn⟩

private def HasMin (E : M → M → Prop) (s r i : M) :=
  ∃ t, E t s ∧ ∀ u, E u s → ¬ Lex E r i u t

private theorem minStep (H : modelsZF E) (W : Well E m (graphValue E r))
    (hs : ∀ t, E t s → finiteSeq E m n t) {i j : M}
    (hi : E i n) (tr : Core.transSet E i) (hj : nextSet E i j)
    (prev : HasMin E s r i) : HasMin E s r j := by
  obtain ⟨t,ht,low⟩ := prev
  let p : Form (Option (Fin 3)) :=
    bex (some 0) (agreeForm (u2 1) v0 (u2 2) ⊓ eval v0 (u2 1) v1)
  obtain ⟨d,hd⟩ := cut H m
    (fun x => ∃ u, E u s ∧ AgreeBelow E i u t ∧ graphValue E u i x)
    p ![s,i,t] (by intro x; simp only [p,sat_bex,sat_inf,agreeSpec,sat_eval,Option.elim]; rfl)
  obtain ⟨x,hx⟩ := ((hs t ht).1.1.1 i).mp hi
  have hx' : E x d := (hd x).mpr ⟨(hs t ht).2 _ _ hx,t,ht,fun _ _ _ => Iff.rfl,hx⟩
  obtain ⟨y,hy,ly⟩ := W.1 d (fun z hz => ((hd z).mp hz).1) ⟨x,hx'⟩
  obtain ⟨_,u,hu,ag,uy⟩ := (hd y).mp hy
  refine ⟨u,hu,?_⟩
  rintro v hv ⟨k,hk,av,a,b,va,ub,ab⟩
  rcases (hj k).mp hk with ki|rfl
  · exact low v hv ⟨k,ki,fun l hl z => (av l hl z).trans (ag l (tr k ki l hl) z),
      a,b,va,(ag k ki b).mp ub,ab⟩
  · have e := ((hs u hu).1.1.2 _ hi).unique ub uy
    subst b
    exact ly a ((hd a).mpr ⟨(hs v hv).2 _ _ va,v,hv,
      fun l hl z => (av l hl z).trans (ag l hl z),va⟩) ab

private theorem lexMin (H : modelsZF E) (ho : leastInductive E o)
    (W : Well E m (graphValue E r)) (hn : E n o)
    (hs : ∀ t, E t s → finiteSeq E m n t) (ne : ∃ t, E t s) : HasMin E s r n := by
  let p : Form (Option (Fin 3)) :=
    (mem v0 (some 0) ⊔ eq v0 (some 0)).imp
      (bex (some 1) (ball (u2 1) (lexForm (u3 2) v2 v0 v1).not))
  have h := omegaOrder E H o ho
  suffices ∀ i, E i o → (E i n ∨ i = n) → HasMin E s r i from this n hn (.inr rfl)
  apply indBy H ho (fun i => (E i n ∨ i = n) → HasMin E s r i) p ![n,s,r]
  · intro i
    simp only [p,sat_imp,sat_or,memClause,sat_eq,sat_bex,ball,sat_all,sat_not,lexSpec,Option.elim]
    rfl
  · intro z hz _
    obtain ⟨t,ht⟩ := ne
    exact ⟨t,ht,fun _ _ k => by obtain ⟨i,hi,_⟩ := k; exact hz i hi⟩
  · intro i j hi hj ih le
    have ij := (hj i).mpr (.inr rfl)
    have l : E i n := le.elim (fun jn => (h.2 n hn).1 j jn i ij) (fun e => e ▸ ij)
    exact minStep H W hs l (h.2 i hi).1 hj (ih (.inl l))

end Core.Canonical

theorem tupleWellOrder : Specs.JointFoundations.FND02.tupleWellOrder_type.{w} := by
  intro M _ E H o ho m r W n hn d hd
  have h := omegaOrder E H o ho
  have tr := (h.2 n hn).1
  refine ⟨fun s hs => lexMin H ho W hn (fun t ht => (hd t).mp (hs t ht)),?_,?_,?_⟩
  · rintro t ht ⟨i,hi,_,x,y,hx,hy,xy⟩
    have f := (hd t).mp ht
    obtain rfl := (f.1.1.2 i hi).unique hx hy
    exact W.2.1 x (f.2 _ _ hx) xy
  · intro t ht u hu
    by_cases e : t = u
    · exact .inl e
    have f := (hd t).mp ht
    have g := (hd u).mp hu
    obtain ⟨i,hi,a,b⟩ := firstDifference H f.1 g.1 e tr
    obtain ⟨x,hx,ux⟩ := f.1.1.2 i hi
    obtain ⟨y,hy,uy⟩ := g.1.1.2 i hi
    rcases W.2.2.1 x (f.2 _ _ hx) y (g.2 _ _ hy) with rfl|l|l
    · exact (b fun z => ⟨fun hz => (ux z hz).symm ▸ hy,fun hz => (uy z hz).symm ▸ hx⟩).elim
    · exact .inr (.inl ⟨i,hi,a,x,y,hx,hy,l⟩)
    · exact .inr (.inr ⟨i,hi,fun j hj z => (a j hj z).symm,y,x,hy,hx,l⟩)
  · rintro t ht u hu v hv ⟨i,hi,a,x,y,hx,hy,xy⟩ ⟨j,hj,b,z,w,hz,hw,zw⟩
    have io := h.1 n hn i hi
    have jo := h.1 n hn j hj
    rcases (h.2 j jo).2.2.2.1 i io with l|rfl|l
    · exact ⟨i,hi,fun k hk q => (a k hk q).trans (b k ((h.2 j jo).1 i l k hk) q),
        x,y,hx,(b i l y).mp hy,xy⟩
    · have g := (hd u).mp hu
      obtain rfl := (g.1.1.2 _ hi).unique hy hz
      exact ⟨_,hi,fun k hk q => (a k hk q).trans (b k hk q),x,w,hx,hw,
        W.2.2.2 x (((hd t).mp ht).2 _ _ hx) y (g.2 _ _ hy) w (((hd v).mp hv).2 _ _ hw) xy zw⟩
    · exact ⟨j,hj,fun k hk q => (a k ((h.2 i io).1 j l k hk) q).trans (b k hk q),
        z,w,(a j l z).mpr hz,hw,zw⟩

end JointFoundations.FND02

open FirstOrder.Language
namespace JointFoundations.FND02.Core.Canonical
open Omega Truth Codes Codes.Grid Constructible Absolute
open private cut voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Edges SliceFor Section Collected SyntaxOK syntaxSpec edgesSpec exactSpec
  padSpec satSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {o m n r s t u a x y : M} {D : Machine E o} {P : Programs} {b : Bool}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))

private theorem app4 (v : α → M) (p : Form (Fin 4)) (a b c d : α) :
    satisfies E (Formula.relabel ![a,b,c,d] p) v ↔ satisfies E p ![v a,v b,v c,v d] := by
  let _ := interpret E
  simp only [satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem app9 (v : α → M) (p : Form (Fin 9)) (a b c d e f g h i : α) :
    satisfies E (Formula.relabel ![a,b,c,d,e,f,g,h,i] p) v ↔
    satisfies E p ![v a,v b,v c,v d,v e,v f,v g,v h,v i] := by
  let _ := interpret E
  simp only [satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

def presentForm (P : Programs) (b : Bool) (a m x c k t : α) : Form α :=
  exist (exist (exist (exist (
    omegaForm v3 ⊓ (empty v2 ⊓ (membershipEdges (u4 m) v1 ⊓
    ((if b then slice (u4 a) (u4 m) v0 else eq v0 (u4 m)) ⊓
    (Formula.relabel ![v3,v2,u4 k,u4 c] (sectionSyntax P b 0 1 2 3) ⊓
    (seqForm (u4 m) (u4 k) (u4 t) ⊓
      Formula.relabel ![v3,v2,u4 m,v1,v0,u4 k,u4 c,u4 t,u4 x]
        (sectionAt P b 0 1 2 3 4 5 6 7 8))))))))))

theorem presentSpec (P : Programs) (b : Bool) (v : α → M) (a m x c k t : α) :
    satisfies E (presentForm P b a m x c k t) v ↔
    Presents E P b (v a) (v m) (v x) ⟨v c,v k,v t⟩ := by
  cases b <;> simp only [presentForm,sat_ex,sat_inf,omegaReal,sat_empty,edgesSpec,
    slice,exactSpec,memClause,sat_eq,app4,seqSpec,app9,Option.elim,Presents,Edges,
    Bool.false_eq_true,ite_false,ite_true]

theorem bounds (C : Context D P) {p : Presentation M} (h : Presents E P b a m x p) :
    E p.code o ∧ E p.arity o ∧ finiteSeq E m p.arity p.tuple := by
  obtain ⟨w,z,e,l,hw,_,_,_,f,g,_⟩ := h
  obtain rfl : w = o := extSet C.H fun i => ⟨hw.2 _ C.ho.1 i,C.ho.2 _ hw.1 i⟩
  simp only [sectionSyntax,sat_inf,memClause] at f
  exact ⟨f.1.1.2,f.1.1.1,g⟩

private theorem sectionMeaning (C : Context D P) (b : Bool) (m e s k c t x : M) :
    satisfies E (sectionAt P b 0 1 2 3 4 5 6 7 8) ![o,D.ops.zero.val,m,e,s,k,c,t,x] ↔
    ∀ y, E y x ↔ E y m ∧ Pick E P b o D.ops.zero.val m e s k c t y := by
  simp only [sectionAt,exactSpec,sat_inf,sat_ex,memClause,padSpec C,satSpec C,Option.elim,Pick]
  rfl

private theorem sliceUnique (H : modelsZF E) (h : SliceFor E b a m s)
    (g : SliceFor E b a m r) : s = r := by
  cases b
  · exact Eq.trans h (Eq.symm g)
  · exact extSet H fun i => (h i).trans (g i).symm

theorem presentsUnique (C : Context D P) {p : Presentation M}
    (h : Presents E P b a m x p) (g : Presents E P b a m y p) : x = y := by
  obtain ⟨w,z,e,s,hw,hz,he,hs,_,_,hx⟩ := h
  obtain ⟨v,l,f,r,hv,hl,hf,hr,_,_,hy⟩ := g
  obtain rfl : w = o := extSet C.H fun i => ⟨hw.2 _ C.ho.1 i,C.ho.2 _ hw.1 i⟩
  obtain rfl : v = w := extSet C.H fun i => ⟨hv.2 _ hw.1 i,hw.2 _ hv.1 i⟩
  obtain rfl := voidEq C.H hz hl
  obtain rfl : e = f := extSet C.H fun i => (he i).trans (hf i).symm
  obtain rfl := sliceUnique (b := b) (a := a) (m := m) C.H hs hr
  rw [voidEq C.H hz C.Lw.empty] at hx hy
  rw [sectionMeaning C] at hx hy
  exact extSet C.H fun i => (hx i).trans (hy i).symm

theorem hasPresentation (C : Context D P) (h : Constructible.operation E P b a m n)
    (ne : ¬ voidSet E m) (hx : E x n) : ∃ p, Presents E P b a m x p := by
  obtain ⟨_,s,hs,e,he,g⟩ := ((opNormal C b a m n).mp h).resolve_left (fun k => ne k.1)
  obtain ⟨k,c,syn,t,ht,q⟩ := (g x).mp hx
  refine ⟨⟨c.val,k.val,t⟩,o,D.ops.zero.val,e,s,C.ho,C.Lw.empty,he,hs,?_,ht,
    (sectionMeaning C b m e s k.val c.val t x).mpr q⟩
  exact (syntaxSpec C b ![o,D.ops.zero.val,k.val,c.val] 0 1 2 3 k c rfl rfl rfl rfl).mpr syn


def Used (E : M → M → Prop) (P : Programs) (b : Bool) (a m s c k t : M) :=
  ∃ x, E x s ∧ Presents E P b a m x ⟨c,k,t⟩

def usedForm (P : Programs) (b : Bool) (a m s c k t : α) :=
  bex s (presentForm P b (u1 a) (u1 m) v0 (u1 c) (u1 k) (u1 t))

theorem usedSpec (P : Programs) (b : Bool) (v : α → M) (a m s c k t : α) :
    satisfies E (usedForm P b a m s c k t) v ↔
    Used E P b (v a) (v m) (v s) (v c) (v k) (v t) := by
  simp only [usedForm,sat_bex,presentSpec,Option.elim,Used]

theorem leastUsed (C : Context D P) (W : Well E m (graphValue E r))
    (ne : ∃ x, E x s ∧ ∃ p, Presents E P b a m x p) :
    ∃ x, E x s ∧ ∃ p, Presents E P b a m x p ∧
      ∀ y, E y s → ∀ q, Presents E P b a m y q → ¬ Earlier E r q p := by
  obtain ⟨x,hx,p,hp⟩ := ne
  let f : Form (Option (Fin 3)) :=
    exist (exist (usedForm P b (u3 0) (u3 1) (u3 2) v2 v1 v0))
  obtain ⟨d,hd⟩ := cut C.H o (fun c => ∃ k t, Used E P b a m s c k t)
    f ![a,m,s] (by intro i; simp only [f,sat_ex,usedSpec,Option.elim]; rfl)
  have h : E p.code d := (hd _).mpr ⟨(bounds C hp).1,p.arity,p.tuple,x,hx,hp⟩
  obtain ⟨c,hc,lc⟩ := minimalMember C.H d ⟨_,h⟩
  obtain ⟨_,k,t,y,hy,hq⟩ := (hd c).mp hc
  let g : Form (Option (Fin 4)) :=
    exist (usedForm P b (u2 0) (u2 1) (u2 2) (u2 3) v1 v0)
  obtain ⟨e,he⟩ := cut C.H o (fun i => ∃ t, Used E P b a m s c i t)
    g ![a,m,s,c] (by intro i; simp only [g,sat_ex,usedSpec,Option.elim]; rfl)
  have h' : E k e := (he _).mpr ⟨(bounds C hq).2.1,t,y,hy,hq⟩
  obtain ⟨i,hi,li⟩ := minimalMember C.H e ⟨_,h'⟩
  obtain ⟨io,u,z,hz,hu⟩ := (he i).mp hi
  obtain ⟨l,hl,_⟩ := ((finiteSequences E C.H o C.ho m).2 i io).1
  have V := tupleWellOrder E C.H o C.ho m r W i io l hl
  let j : Form (Option (Fin 5)) :=
    usedForm P b (some 0) (some 1) (some 2) (some 3) (some 4) none
  obtain ⟨w,hw⟩ := cut C.H l (Used E P b a m s c i) j ![a,m,s,c,i]
    (fun _ => usedSpec P b _ _ _ _ _ _ _)
  have hw' : E u w := (hw _).mpr ⟨(hl _).mpr (bounds C hu).2.2,z,hz,hu⟩
  obtain ⟨v,hv,lv⟩ := V.1 w (fun t ht => ((hw t).mp ht).1) ⟨u,hw'⟩
  obtain ⟨_,x',hx',hv'⟩ := (hw v).mp hv
  refine ⟨x',hx',_,hv',?_⟩
  rintro y' hy' ⟨c',i',v'⟩ hq'
  obtain ⟨co,io',ft⟩ := bounds C hq'
  change E c' c ∨ c' = c ∧ (E i' i ∨ i' = i ∧ Lex E r i' v' v) → False
  rintro (lt|⟨rfl,lt|⟨rfl,lt⟩⟩)
  · exact lc _ ((hd _).mpr ⟨co,i',v',y',hy',hq'⟩) lt
  · exact li _ ((he _).mpr ⟨io',v',y',hy',hq'⟩) lt
  · exact lv _ ((hw _).mpr ⟨(hl _).mpr ft,y',hy',hq'⟩) lt

private def Valid (E : M → M → Prop) (o m : M) (p : Presentation M) :=
  E p.code o ∧ E p.arity o ∧ finiteSeq E m p.arity p.tuple

private theorem tupleOrder (C : Context D P) (W : Well E m (graphValue E r)) (hn : E n o) :
    ∃ d, (∀ t, E t d ↔ finiteSeq E m n t) ∧ Well E d (Lex E r n) := by
  obtain ⟨d,h,_⟩ := ((finiteSequences E C.H o C.ho m).2 n hn).1
  exact ⟨d,h,tupleWellOrder E C.H o C.ho m r W n hn d h⟩

private theorem earlierTri (C : Context D P) (W : Well E m (graphValue E r))
    {p q : Presentation M} (hp : Valid E o m p) (hq : Valid E o m q) :
    p = q ∨ Earlier E r p q ∨ Earlier E r q p := by
  obtain ⟨c,i,t⟩ := p
  obtain ⟨d,j,u⟩ := q
  change E c o ∧ E i o ∧ finiteSeq E m i t at hp
  change E d o ∧ E j o ∧ finiteSeq E m j u at hq
  have h := omegaOrder E C.H o C.ho
  rcases (h.2 d hq.1).2.2.2.1 c hp.1 with l|rfl|l
  · exact .inr (.inl (.inl l))
  · rcases (h.2 j hq.2.1).2.2.2.1 i hp.2.1 with l|rfl|l
    · exact .inr (.inl (.inr ⟨rfl,.inl l⟩))
    · obtain ⟨w,hw,V⟩ := tupleOrder C W hp.2.1
      rcases V.2.2.1 t ((hw _).mpr hp.2.2) u ((hw _).mpr hq.2.2) with rfl|l|l
      · exact .inl rfl
      · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,l⟩⟩))
      · exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,l⟩⟩))
    · exact .inr (.inr (.inr ⟨rfl,.inl l⟩))
  · exact .inr (.inr (.inl l))

theorem leastUnique (C : Context D P) (W : Well E m (graphValue E r))
    {p q : Presentation M} (hp : Least E P b a m r x p) (hq : Least E P b a m r x q) :
    p = q := by
  rcases earlierTri C W (bounds C hp.1) (bounds C hq.1) with e|l|l
  · exact e
  · exact (hq.2 _ hp.1 l).elim
  · exact (hp.2 _ hq.1 l).elim

theorem leastExists (C : Context D P) (W : Well E m (graphValue E r))
    (h : Constructible.operation E P b a m n) (ne : ¬ voidSet E m) (hx : E x n) :
    ∃! p, Least E P b a m r x p := by
  obtain ⟨s,hs⟩ := (pairingSemantics E).mp (C.H _ (by simp [memZF])) x x
  have xs : E x s := (hs x).mpr (.inl rfl)
  obtain ⟨y,hy,p,hp,l⟩ := leastUsed C W ⟨x,xs,hasPresentation C h ne hx⟩
  have e := ((hs y).mp hy).elim id id
  subst y
  have k : Least E P b a m r x p := ⟨hp,l x xs⟩
  exact ⟨p,k,fun _ hq => leastUnique C W hq k⟩


private theorem earlierTrans (C : Context D P) (W : Well E m (graphValue E r))
    {p q v : Presentation M} (hp : Valid E o m p) (hq : Valid E o m q) (hv : Valid E o m v)
    (l : Earlier E r p q) (k : Earlier E r q v) : Earlier E r p v := by
  have h := omegaOrder E C.H o C.ho
  rcases l with l|⟨e,l⟩
  · exact .inl (k.elim (fun j => (h.2 _ hv.1).1 _ j _ l) (fun j => j.1 ▸ l))
  rcases k with k|⟨f,k⟩
  · exact .inl (e.symm ▸ k)
  refine .inr ⟨e.trans f,?_⟩
  rcases l with l|⟨i,l⟩
  · exact .inl (k.elim (fun j => (h.2 _ hv.2.1).1 _ j _ l) (fun j => j.1 ▸ l))
  rcases k with k|⟨j,k⟩
  · exact .inl (i.symm ▸ k)
  obtain ⟨d,hd,L⟩ := tupleOrder C W hp.2.1
  rw [← i] at k
  exact .inr ⟨i.trans j,L.2.2.2 _ ((hd _).mpr hp.2.2) _ ((hd _).mpr (i.symm ▸ hq.2.2))
    _ ((hd _).mpr ((i.trans j).symm ▸ hv.2.2)) l k⟩

def NewLt (E : M → M → Prop) (P : Programs) (b : Bool) (a m r x y : M) :=
  ¬ voidSet E m ∧ ∃ p q, Least E P b a m r x p ∧ Least E P b a m r y q ∧ Earlier E r p q

theorem newIff (C : Context D P) (W : Well E m (graphValue E r)) (ne : ¬ voidSet E m)
    {p q : Presentation M} (hp : Least E P b a m r x p) (hq : Least E P b a m r y q) :
    NewLt E P b a m r x y ↔ Earlier E r p q := by
  refine ⟨?_,fun h => ⟨ne,p,q,hp,hq,h⟩⟩
  rintro ⟨_,i,j,hi,hj,h⟩
  rw [leastUnique C W hi hp,leastUnique C W hj hq] at h
  exact h

theorem newWell (C : Context D P) (W : Well E m (graphValue E r))
    (h : Constructible.operation E P b a m n) : Well E n (NewLt E P b a m r) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs ne
    obtain ⟨x,hx⟩ := ne
    by_cases v : voidSet E m
    · exact ⟨x,hx,fun _ _ l => l.1 v⟩
    obtain ⟨y,hy,p,hp,l⟩ := leastUsed C W ⟨x,hx,hasPresentation C h v (hs x hx)⟩
    refine ⟨y,hy,?_⟩
    rintro z hz ⟨_,q,t,hq,ht,k⟩
    rw [leastUnique C W ht ⟨hp,l _ hy⟩] at k
    exact l z hz q hq.1 k
  · rintro x _ ⟨_,p,q,hp,hq,l⟩
    exact hq.2 p hp.1 l
  · intro x hx y hy
    by_cases v : voidSet E m
    · have e := ((opNormal C b a m n).mp h).resolve_right (fun j => j.1 v)
      exact .inl (((e.2 x).mp hx).trans ((e.2 y).mp hy).symm)
    obtain ⟨p,hp,_⟩ := leastExists C W h v hx
    obtain ⟨q,hq,_⟩ := leastExists C W h v hy
    rw [newIff C W v hp hq,newIff C W v hq hp]
    rcases earlierTri C W (bounds C hp.1) (bounds C hq.1) with rfl|l
    · exact .inl (presentsUnique C hp.1 hq.1)
    · exact .inr l
  · rintro x _ y _ z _ ⟨ne,p,q,hp,hq,l⟩ ⟨_,t,v,ht,hv,k⟩
    rw [leastUnique C W ht hq] at k
    exact ⟨ne,p,v,hp,hv,earlierTrans C W (bounds C hp.1) (bounds C hq.1) (bounds C hv.1) l k⟩

def Append (E : M → M → Prop) (P : Programs) (b : Bool) (a m r x y : M) :=
  (E x m ∧ (¬ E y m ∨ graphValue E r x y)) ∨
  (¬ E x m ∧ ¬ E y m ∧ NewLt E P b a m r x y)

theorem appendWell (C : Context D P) (W : Well E m (graphValue E r))
    (h : Constructible.operation E P b a m n) :
    Well E n (Append E P b a m r) := by
  have N := newWell C W h
  unfold Well Append
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs ne
    obtain ⟨d,hd⟩ := cut C.H s (fun x => E x m) (k := 1) (mem none (some 0)) ![m]
      (fun _ => Iff.rfl)
    by_cases nd : ∃ x, E x d
    · obtain ⟨x,hx,l⟩ := W.1 d (fun t ht => ((hd t).mp ht).2) nd
      obtain ⟨xs,xm⟩ := (hd x).mp hx
      exact ⟨x,xs,fun y hy k => k.elim
        (fun j => l y ((hd y).mpr ⟨hy,j.1⟩) (j.2.resolve_left (not_not.mpr xm)))
        (fun j => j.2.1 xm)⟩
    obtain ⟨x,hx,l⟩ := N.1 s hs ne
    exact ⟨x,hx,fun y hy k => k.elim (fun j => nd ⟨y,(hd y).mpr ⟨hy,j.1⟩⟩)
      (fun j => l y hy j.2.2)⟩
  · intro x hx
    exact fun k => k.elim (fun j => j.2.elim (fun g => g j.1) (W.2.1 x j.1))
      (fun j => N.2.1 x hx j.2.2)
  · intro x hx y hy
    by_cases l : E x m <;> by_cases k : E y m <;> simp only [l,k,not_true_eq_false,
      not_false_eq_true,true_and,false_and,false_or,or_false,or_true,true_or]
    · exact W.2.2.1 _ l _ k
    · exact N.2.2.1 _ hx _ hy
  · intro x hx y hy z hz
    by_cases l : E x m <;> by_cases k : E y m <;> by_cases j : E z m <;>
      simp only [l,k,j,not_true_eq_false,not_false_eq_true,true_and,false_and,false_or,
        or_false,true_or,imp_true_iff,false_implies]
    · exact W.2.2.2 _ l _ k _ j
    · exact N.2.2.2 _ hx _ hy _ hz


def earlierForm (r c k t d i u : α) :=
  mem c d ⊔ (eq c d ⊓ (mem k i ⊔ (eq k i ⊓ lexForm r k t u)))

theorem earlierSpec (v : α → M) (r c k t d i u : α) :
    satisfies E (earlierForm r c k t d i u) v ↔
      Earlier E (v r) ⟨v c,v k,v t⟩ ⟨v d,v i,v u⟩ := by
  simp only [earlierForm,sat_or,sat_inf,memClause,sat_eq,lexSpec,Earlier]

def leastForm (P : Programs) (b : Bool) (a m r x c k t : α) :=
  presentForm P b a m x c k t ⊓ univ (univ (univ
    ((presentForm P b (u3 a) (u3 m) (u3 x) v2 v1 v0).imp
      (earlierForm (u3 r) v2 v1 v0 (u3 c) (u3 k) (u3 t)).not)))

theorem leastSpec (P : Programs) (b : Bool) (v : α → M) (a m r x c k t : α) :
    satisfies E (leastForm P b a m r x c k t) v ↔
    Least E P b (v a) (v m) (v r) (v x) ⟨v c,v k,v t⟩ := by
  simp only [leastForm,sat_inf,presentSpec,sat_all,sat_imp,sat_not,earlierSpec,Option.elim,Least]
  exact and_congr_right' ⟨fun h q => h q.code q.arity q.tuple,fun h _ _ _ => h _⟩

local notation "u6" x:max => some (some (some (some (some (some (x))))))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

def newForm (P : Programs) (b : Bool) (a m r x y : α) :=
  (empty m).not ⊓ exist (exist (exist (exist (exist (exist (
    leastForm P b (u6 a) (u6 m) (u6 r) (u6 x) v5 v4 v3 ⊓
    (leastForm P b (u6 a) (u6 m) (u6 r) (u6 y) v2 v1 v0 ⊓
      earlierForm (u6 r) v5 v4 v3 v2 v1 v0)))))))

theorem newSpec (P : Programs) (b : Bool) (v : α → M) (a m r x y : α) :
    satisfies E (newForm P b a m r x y) v ↔ NewLt E P b (v a) (v m) (v r) (v x) (v y) := by
  simp only [newForm,sat_inf,sat_ex,sat_not,sat_empty,leastSpec,earlierSpec,Option.elim,NewLt]
  apply and_congr_right'
  constructor
  · rintro ⟨c,k,t,d,i,u,h⟩
    exact ⟨_,_,h⟩
  · rintro ⟨⟨c,k,t⟩,⟨d,i,u⟩,h⟩
    exact ⟨c,k,t,d,i,u,h⟩

def appendForm (P : Programs) (b : Bool) (a m r x y : α) :=
  (mem x m ⊓ ((mem y m).not ⊔ eval r x y)) ⊔
  ((mem x m).not ⊓ ((mem y m).not ⊓ newForm P b a m r x y))

theorem appendSpec (P : Programs) (b : Bool) (v : α → M) (a m r x y : α) :
    satisfies E (appendForm P b a m r x y) v ↔ Append E P b (v a) (v m) (v r) (v x) (v y) := by
  simp only [appendForm,sat_or,sat_inf,sat_not,memClause,sat_eval,newSpec,Append]

def Encode (E : M → M → Prop) (m : M) (R : M → M → Prop) (r : M) :=
  ∀ w, E w r ↔ ∃ x, E x m ∧ ∃ y, E y m ∧ kuratowski E x y w ∧ R x y

def On (E : M → M → Prop) (m r : M) :=
  ∀ w, E w r → ∃ x, E x m ∧ ∃ y, E y m ∧ kuratowski E x y w

omit [Nonempty M] in
theorem Encode.onSet {R} (h : Encode E m R r) : On E m r := by
  intro w hw
  obtain ⟨x,hx,y,hy,k,_⟩ := (h w).mp hw
  exact ⟨x,hx,y,hy,k⟩

theorem Encode.eval (H : modelsZF E) {R} (h : Encode E m R r) (hx : E x m) (hy : E y m) :
    graphValue E r x y ↔ R x y := by
  constructor
  · rintro ⟨w,hw,k⟩
    obtain ⟨i,hi,j,hj,l,v⟩ := (h w).mp hw
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
    exact v
  · intro v
    obtain ⟨w,k,_⟩ := pairExists E H x y
    exact ⟨w,(h w).mpr ⟨x,hx,y,hy,k,v⟩,k⟩

theorem On.ends (H : modelsZF E) (h : On E m r) (l : graphValue E r x y) : E x m ∧ E y m := by
  obtain ⟨w,hw,k⟩ := l
  obtain ⟨i,hi,j,hj,v⟩ := h w hw
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k v).mp rfl
  exact ⟨hi,hj⟩

def entry (P : Programs) (b : Bool) (a m r n w : α) :=
  bex n (bex (u1 n) (pair v1 v0 (u2 w) ⊓ appendForm P b (u2 a) (u2 m) (u2 r) v1 v0))

theorem encodeExists (H : modelsZF E) (P : Programs) (b : Bool) (a m r n : M) :
    ∃! s, Encode E n (Append E P b a m r) s := by
  obtain ⟨z,hz,_⟩ := existsProduct E H n n
  let f : Form (Option (Fin 4)) := entry P b (some 0) (some 1) (some 2) (some 3) none
  obtain ⟨s,hs,_⟩ := exactSubset E H f ![a,m,r,n] z
  have h : Encode E n (Append E P b a m r) s := by
    intro w
    rw [hs]
    simp only [f,entry,sat_bex,sat_inf,sat_pair,appendSpec,Option.elim]
    refine ⟨And.right,fun l => ⟨?_,l⟩⟩
    obtain ⟨x,hx,y,hy,k,_⟩ := l
    exact (hz w).mpr ⟨x,hx,y,hy,k⟩
  exact ⟨s,h,fun t ht => extSet H fun i => (ht i).trans (h i).symm⟩

omit [Nonempty M] in
theorem Well.congr {R T} (h : Well E m R)
    (e : ∀ x, E x m → ∀ y, E y m → (T x y ↔ R x y)) : Well E m T := by
  refine ⟨?_,fun x hx l => h.2.1 x hx ((e _ hx _ hx).mp l),?_,?_⟩
  · intro s hs ne
    obtain ⟨x,hx,l⟩ := h.1 s hs ne
    exact ⟨x,hx,fun y hy k => l y hy ((e _ (hs _ hy) _ (hs _ hx)).mp k)⟩
  · intro x hx y hy
    rw [e _ hx _ hy,e _ hy _ hx]
    exact h.2.2.1 x hx y hy
  · intro x hx y hy z hz
    rw [e _ hx _ hy,e _ hy _ hz,e _ hx _ hz]
    exact h.2.2.2 x hx y hy z hz

theorem successorFacts (C : Context D P) (W : Well E m (graphValue E r))
    (h : Constructible.operation E P b a m n) (i : setIncl E m n)
    (k : Encode E n (Append E P b a m r) s) :
    On E n s ∧ Well E n (graphValue E s) ∧ Initial E m r n s := by
  refine ⟨k.onSet,(appendWell C W h).congr (fun _ hx _ hy => k.eval C.H hx hy),i,?_,?_⟩
  · intro x hx y hy
    rw [k.eval C.H (i _ hx) (i _ hy)]
    simp [Append,hx,hy]
  · intro x hx y hy v
    exact (k.eval C.H (i _ hx) hy).mpr (.inl ⟨hx,.inl v⟩)


open Recursion OrdinalRec ClassRec
open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private nextIn nextOrd nextEx levelReal stepReal supSpec UnionBelow from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

def succRule (P : Programs) (b : Bool) : Rule 1 :=
  let a := u3 (0 : Fin 1)
  exist (stage P none (param b (u1 a)) v3 v0 ⊓
    exist (step P (param b (u2 a)) v1 v0 ⊓
      exactSet (entry P b (u3 a) v2 v4 v1 v0) v2))

def limRule : Rule 1 := ordinalSupBelow (graphRel v1) v2 v0

private theorem succReal (C : Context D P) (b : Bool) (a i r s : M) :
    ruleValue E (succRule P b) ![a] i r s ↔
    ∃ m, level E P false b a i m ∧ ∃ n, Constructible.operation E P b a m n ∧
      Encode E n (Append E P b a m r) s := by
  simp only [ruleValue,succRule,sat_ex,sat_inf,show (none : Option _) =
    param false (some (u3 (0 : Fin 1))) from rfl,stepReal C,exactSpec,entry,sat_bex,
    sat_pair,appendSpec,Option.elim,Encode]
  refine exists_congr fun m => and_congr_left' ?_
  exact levelReal C _ false b _ _ _

private theorem limReal (a i g s : M) :
    ruleValue E limRule ![a] i g s ↔ UnionBelow E (graphValue E g) i s :=
  supSpec (fun l : Option (Option (Option (Fin 1))) =>
    l.elim s (fun j => j.elim g (fun k => k.elim i ![a]))) v1 v2 v0

private theorem succTotal (C : Context D P) (b : Bool) (a i : M) (hi : isOrdSet E i) (r : M) :
    ∃! s, ruleValue E (succRule P b) ![a] i r s := by
  simp only [succReal C]
  obtain ⟨m,hm,um⟩ := (hierarchyLaws C false b a).1 i hi
  obtain ⟨n,hn,un⟩ := operationExists C b a m
  obtain ⟨s,hs,us⟩ := encodeExists C.H P b a m r n
  refine ⟨s,⟨m,hm,n,hn,hs⟩,?_⟩
  rintro t ⟨k,hk,l,hl,h⟩
  obtain rfl := um k hk
  obtain rfl := un l hl
  exact us _ h

private theorem limTotal (H : modelsZF E) (a i : M) (_ : isOrdSet E i) (_ : limitAt E i)
    (g : M) (hg : graphOn E g i) : ∃! s, ruleValue E limRule ![a] i g s := by
  simp only [limReal]
  obtain ⟨r,hr,_⟩ := existsRange E H g
  obtain ⟨s,hs⟩ := unionSet H r
  have h : UnionBelow E (graphValue E g) i s := by
    intro w
    rw [hs]
    constructor
    · rintro ⟨x,hx,hw⟩
      obtain ⟨j,hj⟩ := (hr _).mp hx
      exact ⟨j,(hg.1.1 j).mpr ⟨x,hj⟩,x,hj,hw⟩
    · rintro ⟨j,_,x,hj,hw⟩
      exact ⟨x,(hr _).mpr ⟨j,hj⟩,hw⟩
  exact ⟨s,h,fun t ht => extSet H fun w => (ht w).trans (h w).symm⟩

def atForm (b : Bool) (q : Form (Fin 3)) (a i r : α) :=
  Formula.relabel ![if b then a else i,i,r] q

theorem atSpec (b : Bool) (q : Form (Fin 3)) (v : α → M) (a i r : α) :
    satisfies E (atForm b q a i r) v ↔ At E b (v a) q (v i) (v r) := by
  let _ := interpret E
  simp only [satisfies,atForm,Formula.realize_relabel,At]
  apply iff_of_eq
  congr 1
  funext j
  cases b <;> fin_cases j <;> rfl

def wrap (b : Bool) (t : Rel 2) : Form (Fin 3) :=
  exist (empty none ⊓ Formula.relabel
    (fun i => i.elim (some 2) (fun j => j.elim (some 1)
      (Fin.cons none ![if b then some 0 else none]))) t)

private theorem wrapReal (C : Context D P) (b : Bool) (a : M) (t : Rel 2) (i r : M) :
    At E b a (wrap b t) i r ↔
      instanceRel E t (Fin.cons D.ops.zero.val ![if b then a else D.ops.zero.val]) i r := by
  have hz (z) : voidSet E z ↔ z = D.ops.zero.val :=
    ⟨fun h => voidEq C.H h C.Lw.empty,by rintro rfl; exact C.Lw.empty⟩
  simp only [At,wrap,sat_ex,sat_inf,sat_empty,Option.elim,hz,exists_eq_left]
  let _ := interpret E
  simp only [instanceRel,satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  rcases j with _|(_|j)
  · rfl
  · rfl
  · cases b <;> fin_cases j <;> rfl

structure Orders (E : M → M → Prop) (P : Programs) (b : Bool) (a : M) (q : Form (Fin 3)) : Prop where
  unique : ∀ i, isOrdSet E i → ∃! r, At E b a q i r
  ord : ∀ {i r}, At E b a q i r → isOrdSet E i
  zero : ∀ {i r}, At E b a q i r → voidSet E i → voidSet E r
  succ : ∀ {i j m n r s}, At E b a q i r → At E b a q j s → nextSet E i j →
    level E P false b a i m → level E P false b a j n → Encode E n (Append E P b a m r) s
  lim : ∀ {i r}, At E b a q i r → limitAt E i → UnionBelow E (At E b a q) i r


private theorem levelArg (C : Context D P) (b : Bool) (a z i m : M) :
    level E P false b (if b then a else z) i m ↔ level E P false b a i m := by
  cases b
  · exact (levelReal C ![z,a,i,m] false false 0 2 3).symm.trans
      (levelReal C ![z,a,i,m] false false 1 2 3)
  · exact Iff.rfl

private theorem appendArg (b : Bool) (a z m r : M) :
    Append E P b (if b then a else z) m r = Append E P b a m r := by
  cases b
  · funext x y; simp only [Append,NewLt,Least,Presents,Bool.false_eq_true,ite_false]
  · rfl

theorem ordersExist (P : Programs) (b : Bool) :
    ∃ q, ∀ {X : Type w} [Nonempty X] {R : X → X → Prop} {w : X} {B : Machine R w},
      Context B P → ∀ a, Orders R P b a q := by
  obtain ⟨p,hp⟩ := ordinalCaseRule.{w} (succRule P b) limRule
  obtain ⟨t,ht⟩ := transfiniteRecursion.{w} p
  refine ⟨wrap b t,?_⟩
  intro X _ R w B C a
  let z := B.ops.zero.val
  let d := if b then a else z
  let v : Fin 2 → X := Fin.cons z ![d]
  obtain ⟨rule,tot⟩ := hp R C.H ![d] z
  obtain ⟨sol,_⟩ := ht R C.H v (tot (succTotal C b d) (limTotal C.H d))
  have h (i r) : At R b a (wrap b t) i r ↔ instanceRel R t v i r := wrapReal C b a t i r
  have law {i r} (hr : At R b a (wrap b t) i r) :
      ∃ g, (∀ j, R j i → ∀ s, graphValue R g j s ↔ At R b a (wrap b t) j s) ∧
        byCasesRule R ![d] (succRule P b) limRule z i g r := by
    have l := (h _ _).mp hr
    obtain ⟨u,g,_,hg,y,hy,k⟩ := sol.2 i (sol.1 _ _ l)
    obtain rfl := u.unique hy l
    exact ⟨g,fun j hj s => (hg j hj s).trans (h j s).symm,(rule _ _ _).mp k⟩
  constructor
  · intro i hi
    simp only [h]
    exact (sol.2 i hi).1
  · exact fun hr => sol.1 _ _ ((h _ _).mp hr)
  · intro i r hr hi
    obtain ⟨_,_,l,_⟩ := law hr
    rw [l hi]
    exact C.Lw.empty
  · intro i j m n r s hr hs ij hm hn
    obtain ⟨g,hg,_,l,_⟩ := law hs
    obtain ⟨m',hm',n',hn',k⟩ := (succReal C b d i r s).mp
      (l i ij r ((hg _ (nextIn ij) _).mpr hr))
    have F := hierarchyLaws C false b a
    obtain rfl := (F.1 i (F.2.1 i m hm).1).unique hm ((levelArg C b a z i m').mp hm')
    have e : n = n' := (operationExists C b a m).unique
      (((F.2.1 j n hn).2.2.2.1 i m (nextIn ij) hm).2.2 ij)
      (by
        cases b
        · exact (stepReal C false ![z,a,m,n'] 1 2 3).mp
            ((stepReal C false ![z,a,m,n'] 0 2 3).mpr hn')
        · exact hn')
    subst n'
    unfold d at k
    rwa [appendArg] at k
  · intro i r hr li w'
    obtain ⟨g,hg,_,_,l⟩ := law hr
    rw [(limReal d i g r).mp (l li) w']
    exact exists_congr fun j => and_congr_right fun hj =>
      exists_congr fun s => and_congr_left' (hg j hj s)


variable {i j k l : M} {q : Form (Fin 3)}
local notation "F" => level E P false b a
local notation "G" => At E b a q

def Good (E : M → M → Prop) (P : Programs) (b : Bool) (a : M) (q : Form (Fin 3)) (i : M) :=
  ∀ m r, level E P false b a i m → At E b a q i r →
    On E m r ∧ Well E m (graphValue E r) ∧
    ∀ j, E j i → ∀ n s, level E P false b a j n → At E b a q j s → Initial E n s m r

def wellForm (m r : α) :=
  univ ((subset v0 (u1 m) ⊓ bex v0 (eq v0 v0)).imp
    (bex v0 (ball v1 (eval (u3 r) v0 v1).not))) ⊓
  (ball m (eval (u1 r) v0 v0).not ⊓
  (ball m (ball (u1 m) (eq v1 v0 ⊔ (eval (u2 r) v1 v0 ⊔ eval (u2 r) v0 v1))) ⊓
   ball m (ball (u1 m) (ball (u2 m)
     ((eval (u3 r) v2 v1).imp ((eval (u3 r) v1 v0).imp (eval (u3 r) v2 v0)))))))

theorem wellSpec (v : α → M) (m r : α) :
    satisfies E (wellForm m r) v ↔ Well E (v m) (graphValue E (v r)) := by
  simp only [wellForm,subset,ball,sat_all,sat_imp,sat_inf,sat_or,sat_eq,sat_bex,
    sat_not,sat_eval,memClause,Option.elim,Well,setIncl,eq_self,and_true,and_imp]

def initForm (m r n s : α) :=
  subset m n ⊓
  (ball m (ball (u1 m) ((eval (u2 r) v1 v0).iff (eval (u2 s) v1 v0))) ⊓
   ball m (ball (u1 n) ((mem v0 (u2 m)).not.imp (eval (u2 s) v1 v0))))

theorem initSpec (v : α → M) (m r n s : α) :
    satisfies E (initForm m r n s) v ↔ Initial E (v m) (v r) (v n) (v s) := by
  simp only [initForm,subset,ball,sat_all,sat_imp,sat_inf,sat_iff,sat_not,sat_eval,
    memClause,Option.elim,Initial,setIncl]

theorem onSpec (v : α → M) (m r : α) :
    satisfies E (relationOn m r) v ↔ On E (v m) (v r) := by
  simp only [relationOn,ball,sat_all,sat_imp,sat_bex,sat_pair,memClause,Option.elim,On]

def levelForm (P : Programs) (b : Bool) (a i m : α) :=
  stage P (param false a) (param b a) i m

theorem levelFormSpec (C : Context D P) (b : Bool) (v : α → M) (a i m : α) :
    satisfies E (levelForm P b a i m) v ↔ level E P false b (v a) (v i) (v m) :=
  levelReal C v false b a i m

def goodForm (P : Programs) (b : Bool) (q : Form (Fin 3)) : Form (Option (Fin 1)) :=
  let a := u3 (0 : Fin 1)
  univ (univ ((levelForm P b a v2 v1).imp ((atForm b q a v2 v0).imp (
    relationOn v1 v0 ⊓ (wellForm v1 v0 ⊓
    ball v2 (univ (univ ((levelForm P b (u3 a) v2 v1).imp
      ((atForm b q (u3 a) v2 v0).imp (initForm v1 v0 v4 v3))))))))))

theorem goodSpec (C : Context D P) (b : Bool) (a : M) (q : Form (Fin 3)) (i : M) :
    i ∈ classSet E ⟨1,goodForm P b q,![a]⟩ ↔ Good E P b a q i := by
  change satisfies E (goodForm P b q) (fun j => j.elim i ![a]) ↔ _
  simp only [goodForm,sat_all,sat_imp,sat_inf,ball,memClause,levelFormSpec C,atSpec,
    onSpec,wellSpec,initSpec,Option.elim,Good]
  rfl

omit [Nonempty M] in
theorem Initial.trans (h : Initial E m r n s) (g : Initial E n s t u) :
    Initial E m r t u := by
  refine ⟨fun x hx => g.1 _ (h.1 _ hx),fun x hx y hy =>
    (h.2.1 x hx y hy).trans (g.2.1 x (h.1 _ hx) y (h.1 _ hy)),?_⟩
  intro x hx y hy l
  by_cases e : E y n
  · exact (g.2.1 x (h.1 _ hx) y e).mp (h.2.2 x hx y e l)
  · exact g.2.2 x (h.1 _ hx) y hy e

theorem Initial.down (H : modelsZF E) (h : Initial E m r n s)
    (O : On E n s) (W : Well E n (graphValue E s)) (hy : E y m)
    (l : graphValue E s x y) : graphValue E r x y := by
  have hx := (O.ends H l).1
  by_cases k : E x m
  · exact (h.2.1 _ k _ hy).mpr l
  · exact (W.2.1 x hx (W.2.2.2 x hx y (h.1 _ hy) x hx l (h.2.2 y hy x hx k))).elim

theorem compareDown (C : Context D P) (O : Orders E P b a q)
    (hi : Good E P b a q i) (hj : Good E P b a q j)
    (hm : F i m) (hr : G i r) (hn : F j n) (hs : G j s)
    (hy : E y m) (l : graphValue E s x y) : graphValue E r x y := by
  obtain ⟨A,B,L⟩ := hi m r hm hr
  obtain ⟨U,V,K⟩ := hj n s hn hs
  rcases (ordinalComparison E C.H i j (O.ord hr) (O.ord hs)).1 with e|rfl|e
  · exact (K i e m r hm hr).down C.H U V hy l
  · rwa [show r = s from (O.unique i (O.ord hr)).unique hr hs]
  · obtain ⟨hx,h⟩ := U.ends C.H l
    exact ((L j e n s hn hs).2.1 x hx y h).mp l


private theorem goodLimit (C : Context D P) (O : Orders E P b a q)
    (ih : ∀ j, E j i → Good E P b a q j) (li : limitAt E i) :
    Good E P b a q i := by
  intro m r hm hr
  have L := hierarchyLaws C false b a
  have l := L.2.1 i m hm
  have levels := l.2.2.2.2.1 li
  have rel := O.lim hr li
  have up {j s x y} (hj : E j i) (hs : G j s) (h : graphValue E s x y) :
      graphValue E r x y := by
    obtain ⟨w,hw,k⟩ := h
    exact ⟨w,(rel w).mpr ⟨j,hj,s,hs,hw⟩,k⟩
  have down {j n s x y} (hj : E j i) (hn : F j n) (hs : G j s) (hy : E y n)
      (h : graphValue E r x y) : graphValue E s x y := by
    obtain ⟨w,hw,k⟩ := h
    obtain ⟨t,ht,u,hu,hwu⟩ := (rel w).mp hw
    obtain ⟨v,hv,_⟩ := L.1 t (O.ord hu)
    exact compareDown C O (ih j hj) (ih t ht) hn hs hv hu hy ⟨w,hwu,k⟩
  have cross {j n s x y} (hj : E j i) (hn : F j n) (hs : G j s) (hx : E x n)
      (hy : E y m) (yn : ¬ E y n) : graphValue E r x y := by
    obtain ⟨k,hk,u,hu,yu⟩ := (levels y).mp hy
    obtain ⟨t,ht,_⟩ := O.unique k (ordMember l.1 hk)
    rcases (ordinalComparison E C.H j k (O.ord hs) (O.ord ht)).1 with lt|rfl|lt
    · exact up hk ht (((ih k hk u t hu ht).2.2 j lt n s hn hs).2.2 x hx y yu yn)
    · exact (yn (((L.1 j (O.ord hs)).unique hu hn) ▸ yu)).elim
    · exact (yn (((ih j hj n s hn hs).2.2 k lt u t hu ht).1 y yu)).elim
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro w hw
    obtain ⟨j,hj,s,hs,k⟩ := (rel w).mp hw
    obtain ⟨n,hn,_⟩ := L.1 j (O.ord hs)
    obtain ⟨x,hx,y,hy,h⟩ := (ih j hj n s hn hs).1 w k
    have subm := (l.2.2.2.1 j n hj hn).1
    exact ⟨x,subm _ hx,y,subm _ hy,h⟩
  · rintro d hd ⟨x,hx⟩
    obtain ⟨j,hj,n,hn,xn⟩ := (levels x).mp (hd _ hx)
    obtain ⟨s,hs,_⟩ := O.unique j (ordMember l.1 hj)
    obtain ⟨onN,W,_⟩ := ih j hj n s hn hs
    obtain ⟨e,he⟩ := cut C.H n (fun y => E y d) (k := 1) (mem none (some 0)) ![d]
      (fun _ => Iff.rfl)
    obtain ⟨y,hy,k⟩ := W.1 e (fun _ h => ((he _).mp h).1) ⟨x,(he x).mpr ⟨xn,hx⟩⟩
    obtain ⟨yn,yd⟩ := (he y).mp hy
    refine ⟨y,yd,fun z hz g => ?_⟩
    have p := down hj hn hs yn g
    exact k z ((he z).mpr ⟨(onN.ends C.H p).1,hz⟩) p
  · intro x hx g
    obtain ⟨j,hj,n,hn,xn⟩ := (levels x).mp hx
    obtain ⟨s,hs,_⟩ := O.unique j (ordMember l.1 hj)
    exact (ih j hj n s hn hs).2.1.2.1 _ xn (down hj hn hs xn g)
  · intro x hx y hy
    obtain ⟨j,hj,n,hn,xn⟩ := (levels x).mp hx
    obtain ⟨s,hs,_⟩ := O.unique j (ordMember l.1 hj)
    by_cases yn : E y n
    · exact ((ih j hj n s hn hs).2.1.2.2.1 x xn y yn).imp id
        (Or.imp (up hj hs) (up hj hs))
    · exact .inr (.inl (cross hj hn hs xn hy yn))
  · intro x _ y _ z hz xy yz
    obtain ⟨j,hj,n,hn,zn⟩ := (levels z).mp hz
    obtain ⟨s,hs,_⟩ := O.unique j (ordMember l.1 hj)
    obtain ⟨onN,W,_⟩ := ih j hj n s hn hs
    have p := down hj hn hs zn yz
    have yn := (onN.ends C.H p).1
    have g := down hj hn hs yn xy
    exact up hj hs (W.2.2.2 _ (onN.ends C.H g).1 _ yn _ zn g p)
  · intro j hj n s hn hs
    exact ⟨(l.2.2.2.1 j n hj hn).1,fun _ _ _ hy => ⟨up hj hs,down hj hn hs hy⟩,
      fun _ hx _ => cross hj hn hs hx⟩

theorem allGood (C : Context D P) (O : Orders E P b a q) (i : M) (hi : isOrdSet E i) :
    Good E P b a q i := by
  apply (goodSpec C b a q i).mp
  refine transfiniteInduction E C.H _ ?_ i hi
  intro j hj ih
  apply (goodSpec C b a q j).mpr
  have g (k) (hk : E k j) := (goodSpec C b a q k).mp (ih k hk)
  have L := hierarchyLaws C false b a
  by_cases z : voidSet E j
  · intro m r hm hr
    have em : voidSet E m := (L.2.1 j m hm).2.2.1 z
    exact ⟨fun w hw => (O.zero hr z w hw).elim,
      ⟨fun _ hs ⟨x,hx⟩ => (em x (hs x hx)).elim,fun x h => (em x h).elim,
       fun x h => (em x h).elim,fun x h => (em x h).elim⟩,fun k h => (z k h).elim⟩
  by_cases e : ∃ k, nextSet E k j
  · obtain ⟨k,hk⟩ := e
    have l := nextIn hk
    obtain ⟨m,hm,_⟩ := L.1 k (ordMember hj l)
    obtain ⟨r,hr,_⟩ := O.unique k (ordMember hj l)
    obtain ⟨_,W,I⟩ := g k l m r hm hr
    intro n s hn hs
    obtain ⟨subm,_,op⟩ := (L.2.1 j n hn).2.2.2.1 k m l hm
    obtain ⟨onN,V,J⟩ := successorFacts C W (op hk) subm (O.succ hr hs hk hm hn)
    refine ⟨onN,V,?_⟩
    intro t ht u v hu hv
    rcases (hk t).mp ht with lt|rfl
    · exact (I t lt u v hu hv).trans J
    · obtain rfl := (L.1 _ (O.ord hr)).unique hm hu
      obtain rfl := (O.unique _ (O.ord hr)).unique hr hv
      exact J
  · exact goodLimit C O g ⟨z,e⟩


def classOrder (b : Bool) (q : Form (Fin 3)) : Form (Fin 3) :=
  exist (exist (atForm b q (u2 0) v1 v0 ⊓ eval v0 (u2 1) (u2 2)))

theorem classReal (b : Bool) (a : M) (q : Form (Fin 3)) (x y : M) :
    At E b a (classOrder b q) x y ↔ ∃ i r, At E b a q i r ∧ graphValue E r x y := by
  unfold At
  cases b <;> simp only [classOrder,sat_ex,sat_inf,atSpec,sat_eval,Option.elim,At,
    Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem orderLaws (C : Context D P) (O : Orders E P b a q) : Laws E P b a q (classOrder b q) := by
  have L := hierarchyLaws C false b a
  have good {i r} (hr : G i r) := allGood C O i (O.ord hr)
  have restrict {i m r y} (hm : F i m) (hr : G i r) (hy : E y m) (x) :
      At E b a (classOrder b q) x y ↔ graphValue E r x y := by
    rw [classReal]
    refine ⟨?_,fun l => ⟨i,r,hr,l⟩⟩
    rintro ⟨j,s,hs,l⟩
    obtain ⟨n,hn,_⟩ := L.1 j (O.ord hs)
    exact compareDown C O (good hr) (good hs) hm hr hn hs hy l
  refine ⟨O.unique,?_,classReal b a q,fun _ _ _ hm hr _ => restrict hm hr,?_⟩
  · intro i r hr
    refine ⟨O.ord hr,?_⟩
    intro m hm
    obtain ⟨onM,W,I⟩ := good hr m r hm hr
    refine ⟨onM,W,?_,O.lim hr⟩
    intro j n s ji hn hs
    refine ⟨I j ji n s hn hs,?_⟩
    intro nxt ne
    have V := (good hs n s hn hs).2.1
    have op := ((L.2.1 i m hm).2.2.2.1 j n ji hn).2.2 nxt
    refine ⟨fun _ hx _ => leastExists C V op ne hx,?_⟩
    intro x y p t hx xn hy yn hp ht
    rw [(O.succ hs hr nxt hn hm).eval C.H hx hy]
    simp only [Append,xn,yn,false_and,false_or,not_false_eq_true,true_and]
    exact newIff C V ne hp ht
  · intro y
    by_cases h : ∃ i m, F i m ∧ E y m
    · obtain ⟨i,m,hm,hy⟩ := h
      obtain ⟨r,hr,_⟩ := O.unique i (L.2.1 i m hm).1
      obtain ⟨d,hd⟩ := cut C.H m (fun x => graphValue E r x y) (k := 2)
        (eval (some 0) none (some 1)) ![r,y] (fun _ => sat_eval _ _ _ _)
      refine ⟨d,fun x => (hd x).trans ?_⟩
      rw [restrict hm hr hy x]
      exact ⟨And.right,fun l => ⟨((good hr m r hm hr).1.ends C.H l).1,l⟩⟩
    refine ⟨D.ops.zero.val,fun x => iff_of_false (C.Lw.empty x) ?_⟩
    rw [classReal]
    rintro ⟨i,r,hr,l⟩
    obtain ⟨m,hm,_⟩ := L.1 i (O.ord hr)
    exact h ⟨i,m,hm,((good hr m r hm hr).1.ends C.H l).2⟩


section Transfer
open private edgesEx sliceEx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

private theorem presentData (C : Context D P) {e : M} (he : Edges E m e)
    (hs : SliceFor E b a m s) (k c : Num E o) (t x : M) :
    Presents E P b a m x ⟨c.val,k.val,t⟩ ↔
      SyntaxOK D b k c ∧ finiteSeq E m k.val t ∧
        ∀ y, E y x ↔ E y m ∧ Pick E P b o D.ops.zero.val m e s k.val c.val t y := by
  have syn := syntaxSpec C b ![o,D.ops.zero.val,k.val,c.val] 0 1 2 3 k c rfl rfl rfl rfl
  constructor
  · rintro ⟨w,z,f,r,hw,hz,hf,hr,h,ht,g⟩
    have ew : w = o := extSet C.H fun i => ⟨hw.2 _ C.ho.1 i,C.ho.2 _ hw.1 i⟩
    have ef : f = e := extSet C.H fun i => (hf i).trans (he i).symm
    have er := sliceUnique (a := a) (m := m) (b := b) C.H hr hs
    subst w f r
    rw [voidEq C.H hz C.Lw.empty] at h g
    exact ⟨syn.mp h,ht,(sectionMeaning C b m e s k.val c.val t x).mp g⟩
  · rintro ⟨h,ht,g⟩
    exact ⟨o,D.ops.zero.val,e,s,C.ho,C.Lw.empty,he,hs,syn.mpr h,ht,
      (sectionMeaning C b m e s k.val c.val t x).mpr g⟩

variable {S : Set M} [Nonempty S]
local notation "R" => sub E S

def liftPres (p : Presentation S) : Presentation M := ⟨p.code.val,p.arity.val,p.tuple.val⟩

omit [Nonempty M] [Nonempty S] in
theorem lexIff (d : Down E S) (r n t u : S) :
    Lex R r n t u ↔ Lex E r.val n.val t.val u.val := by
  have ag (i : S) : AgreeBelow R i t u ↔ AgreeBelow E i.val t.val u.val := by
    constructor
    · intro h j hj x
      let k : S := ⟨j,d _ _ hj i.property⟩
      by_cases hx : x ∈ S
      · let v : S := ⟨x,hx⟩
        exact (valueIff d t k v).symm.trans ((h k hj v).trans (valueIff d u k v))
      · exact iff_of_false (fun g => hx (valueMem d g).2) (fun g => hx (valueMem d g).2)
    · intro h j hj x
      exact (valueIff d t j x).trans ((h j.val hj x.val).trans (valueIff d u j x).symm)
  constructor
  · rintro ⟨i,hi,h,x,y,hx,hy,k⟩
    exact ⟨i.val,hi,(ag i).mp h,x.val,y.val,(valueIff d _ _ _).mp hx,
      (valueIff d _ _ _).mp hy,(valueIff d _ _ _).mp k⟩
  · rintro ⟨i,hi,h,x,y,hx,hy,k⟩
    exact ⟨⟨i,d _ _ hi n.property⟩,hi,(ag _).mpr h,⟨x,(valueMem d hx).2⟩,⟨y,(valueMem d hy).2⟩,
      (valueIff d _ _ _).mpr hx,(valueIff d _ _ _).mpr hy,(valueIff d _ _ _).mpr k⟩

omit [Nonempty M] [Nonempty S] in
theorem earlierIff (d : Down E S) (r : S) (p q : Presentation S) :
    Earlier R r p q ↔ Earlier E r.val (liftPres p) (liftPres q) := by
  simp only [Earlier,liftPres,Subtype.val_inj,lexIff d,sub]

variable {w : S} {B : Machine E w.val} {I : Machine (sub E S) w}
  (d : Down E S) (C : Context B P) (J : Context I P)
  (A : Syntax E S P B I) (pw : Powers E S w)
  {a' m' x' r' : S}

omit [Nonempty M] in
private theorem tableAux (J : Context I P) : Tables I P := by
  intro b m e a h
  obtain ⟨u,t,l⟩ := internalTruth R J.H w J.ho I P J.Lw J.R b m e a h
  exact ⟨u,t,fun c hc q hq => (l c hc).2 q hq |>.1⟩

include d C J A pw in
private theorem presentIff (ne : ¬ voidSet E m'.val)
    (sl : b = true → ∀ x, E x m'.val → (E x a ↔ E x a'.val))
    (k c : Num R w) (t x : S) :
    Presents R P b a' m' x ⟨c.val,k.val,t⟩ ↔
    Presents E P b a m'.val x.val ⟨c.val.val,k.val.val,t.val⟩ := by
  obtain ⟨e,he,_⟩ := edgesEx J.H m'
  obtain ⟨s,hs,_⟩ := sliceEx J.H b a' m'
  have pair := J.H pairingAx (by simp [memZF])
  have ed := edgesUp d C pair he
  have ss : SliceFor E b a m'.val s.val := by
    have u := sliceUp d hs
    cases b
    · exact u
    · intro y
      exact (u y).trans (and_congr_right fun hy => (sl rfl y hy).symm)
  have ok : StructureOK E b m'.val e.val s.val := by
    refine ⟨ne,?_,?_⟩
    · intro z hz
      obtain ⟨u,hu,v,hv,_,p⟩ := (ed z).mp hz
      exact ⟨u,hu,v,hv,p⟩
    · rintro rfl y hy
      exact ((ss y).mp hy).1
  have pads := padSupplyReal.mp (padZF J.H) w J.ho _ J.Lw.empty
  refine (presentData J he hs k c t x).trans (Iff.trans ?_
    (presentData C ed ss (liftNum E S k) (liftNum E S c) t.val x.val).symm)
  refine and_congr (sectionSyntaxIff d C A b k c) ?_
  rw [← finiteIff d m' k.val t]
  refine and_congr_right fun ht => ?_
  constructor
  · exact sectionExact d C A pair pw (tableAux J) pads ok k c ht
  · intro h y
    exact (h y.val).trans (and_congr_right fun hy =>
      (pickIff d C A pair pw (tableAux J) pads ok k c ht (x := y) hy).symm)


include d C J A pw in
theorem leastUp (ne : ¬ voidSet E m'.val)
    (sl : b = true → ∀ x, E x m'.val → (E x a ↔ E x a'.val))
    {p : Presentation S} (h : Least R P b a' m' r' x' p) :
    Least E P b a m'.val r'.val x'.val (liftPres p) := by
  obtain ⟨hc,hk,_⟩ := bounds J h.1
  refine ⟨(presentIff d C J A pw ne sl ⟨p.arity,hk⟩ ⟨p.code,hc⟩ p.tuple x').mp h.1,?_⟩
  intro q hq lt
  obtain ⟨co,ko,ht⟩ := bounds C hq
  let c : Num R w := ⟨⟨q.code,d _ _ co w.property⟩,co⟩
  let k : Num R w := ⟨⟨q.arity,d _ _ ko w.property⟩,ko⟩
  obtain ⟨v,_,hv⟩ := pw m' k.val k.property
  let t : S := ⟨q.tuple,d _ _ ((hv q.tuple).mpr ht) v.property⟩
  exact h.2 ⟨c.val,k.val,t⟩ ((presentIff d C J A pw ne sl k c t x').mpr hq)
    ((earlierIff d _ _ _).mpr lt)

include d C J A pw in
private theorem appendIff {n' : S}
    (sl : b = true → ∀ x, E x m'.val → (E x a ↔ E x a'.val))
    (op : Constructible.operation R P b a' m' n')
    (W : Well R m' (graphValue R r')) (V : Well E m'.val (graphValue E r'.val))
    (x y : S) (hx : R x n') (hy : R y n') :
    Append R P b a' m' r' x y ↔ Append E P b a m'.val r'.val x.val y.val := by
  unfold Append
  rw [valueIff d]
  refine or_congr Iff.rfl (and_congr_right' (and_congr_right' ?_))
  by_cases ne : voidSet E m'.val
  · exact iff_of_false (fun h => h.1 (fun u => ne u.val)) (fun h => h.1 ne)
  have ni : ¬ voidSet R m' := fun h => ne (voidUp d h)
  obtain ⟨p,hp,_⟩ := leastExists J W op ni hx
  obtain ⟨q,hq,_⟩ := leastExists J W op ni hy
  exact (newIff J W ni hp hq).trans ((earlierIff d _ _ _).trans
    (newIff C V ne (leastUp d C J A pw ne sl hp) (leastUp d C J A pw ne sl hq)).symm)

include d C J A pw in
theorem encodeUp {n' s' : S}
    (sl : b = true → ∀ x, E x m'.val → (E x a ↔ E x a'.val))
    (op : Constructible.operation R P b a' m' n')
    (W : Well R m' (graphValue R r')) (V : Well E m'.val (graphValue E r'.val))
    (h : Encode R n' (Append R P b a' m' r') s') :
    Encode E n'.val (Append E P b a m'.val r'.val) s'.val := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,k,l⟩ := (h ⟨z,d _ _ hz s'.property⟩).mp hz
    exact ⟨x.val,hx,y.val,hy,pairUp d k,(appendIff d C J A pw sl op W V x y hx hy).mp l⟩
  · rintro ⟨x,hx,y,hy,k,l⟩
    let u : S := ⟨x,d _ _ hx n'.property⟩
    let v : S := ⟨y,d _ _ hy n'.property⟩
    obtain ⟨p,hp⟩ := pairInside d (J.H _ (by simp [memZF])) u v
    rw [(pairEquality E C.H _ _ _ _ _ _ k hp).mpr ⟨rfl,rfl⟩]
    exact (h p).mpr ⟨u,hx,v,hy,pairDown d hp,(appendIff d C J A pw sl op W V u v hx hy).mpr l⟩


-- Compare a definable ambient sequence with an internal set graph. This
-- applies Foundation to a separated set, even for externally ill-founded E.
private theorem compareSegment (H : modelsZF E) (b : Bool) (a : M) (q : Form (Fin 3))
    (u g : M) (tr : Core.transSet E u)
    (step : ∀ j, E j u →
      (∀ k, E k j → ∀ r, graphValue E g k r → At E b a q k r) →
      ∀ r, graphValue E g j r → At E b a q j r) :
    ∀ j, E j u → ∀ r, graphValue E g j r → At E b a q j r := by
  let f : Form (Option (Fin 2)) :=
    exist (eval (u2 0) v1 v0 ⊓ (atForm b q (u2 1) v1 v0).not)
  obtain ⟨bad,hb⟩ := cut H u (fun j => ∃ r, graphValue E g j r ∧ ¬ At E b a q j r)
    f ![g,a] (by intro j; simp only [f,sat_ex,sat_inf,sat_eval,sat_not,atSpec,Option.elim]; rfl)
  intro j hj r hr
  by_contra k
  obtain ⟨i,hi,l⟩ := minimalMember H bad ⟨j,(hb j).mpr ⟨hj,r,hr,k⟩⟩
  obtain ⟨iu,s,hs,ns⟩ := (hb i).mp hi
  exact ns (step i iu (fun t ht y hy => of_not_not fun n =>
    l t ((hb t).mpr ⟨tr i iu t ht,y,hy,n⟩) ht) s hs)

private theorem orderGraph (H : modelsZF E) (O : Orders E P b a q) (hi : isOrdSet E i) :
    ∃ g, ∀ j r, graphValue E g j r ↔ E j i ∧ At E b a q j r := by
  let f : Rel 1 := atForm b q (u2 0) v1 v0
  have spec (j r) : instanceRel E f ![a] j r ↔ At E b a q j r :=
    atSpec b q (fun l : Option (Option (Fin 1)) => l.elim r (fun k => k.elim j ![a])) _ _ _
  obtain ⟨g,⟨_,hg⟩,_⟩ := exactGraph E H f ![a] i (by
    intro j hj
    simp only [spec]
    exact O.unique j (ordMember hi hj))
  exact ⟨g,fun j r => (hg j r).trans (and_congr_right' (spec j r))⟩

omit [Nonempty M] [Nonempty S] in
private theorem limitUp (d : Down E S) {j : S} (h : limitAt R j) : limitAt E j.val := by
  refine ⟨fun z => h.1 (fun x => z x.val),?_⟩
  rintro ⟨k,hk⟩
  let t : S := ⟨k,d _ _ (nextIn hk) j.property⟩
  exact h.2 ⟨t,fun x => (hk x.val).trans (or_congr Iff.rfl (show x.val = t.val ↔ x = t from Subtype.val_inj))⟩

include d C J A pw in
theorem absolute (O : Orders E P b a q) (U : Orders R P b a' q) (i : S) :
    AbsoluteThrough E P b a q S a' i := by
  intro same
  obtain ⟨m,hm,_,_⟩ := same i (.inr rfl)
  have L := hierarchyLaws J false b a'
  have oi := (L.2.1 i m hm).1
  obtain ⟨u,hu⟩ := nextEx J.H i
  have ou := nextOrd J.H oi hu
  obtain ⟨g,hg⟩ := orderGraph J.H U ou
  have tr : Core.transSet E u.val := ((ordIff C.H d u).mp ou).1
  have lift (j : S) (hj : R j u) (s : S) (hs : At R b a' q j s) :
      graphValue E g.val j.val s.val := (valueIff d _ _ _).mp ((hg j s).mpr ⟨hj,hs⟩)
  suffices ag : ∀ j, E j u.val → ∀ r, graphValue E g.val j r → G j r by
    intro j hj
    have ju := (hu j).mpr hj
    obtain ⟨s,hs,_⟩ := U.unique j (ordMember ou ju)
    exact ⟨s,hs,ag j.val ju _ (lift j ju s hs)⟩
  apply compareSegment C.H b a q u.val g.val tr
  intro t ht ih z hz
  let j : S := ⟨t,d _ _ ht u.property⟩
  let s : S := ⟨z,(valueMem d hz).2⟩
  have ju : R j u := ht
  have hs := ((hg j s).mp ((valueIff d g j s).mpr hz)).2
  obtain ⟨n,hn,nn,_⟩ := same j ((hu j).mp ju)
  obtain ⟨r,hr,_⟩ := O.unique j.val ((hierarchyLaws C false b a).2.1 _ _ nn).1
  have prev {k v : S} (kj : R k j) (hv : At R b a' q k v) : G k.val v.val :=
    ih k.val kj _ (lift k (ou.1 j ju k kj) v hv)
  suffices e : s.val = r by
    change G j.val s.val
    rwa [e]
  by_cases zero : voidSet R j
  · exact voidEq C.H (voidUp d (U.zero hs zero)) (O.zero hr (voidUp d zero))
  by_cases suc : ∃ k, nextSet R k j
  · obtain ⟨k,hk⟩ := suc
    have kj := nextIn hk
    obtain ⟨l,hl,ll,sl⟩ := same k ((hu k).mp (ou.1 _ ju _ kj))
    obtain ⟨v,hv,_⟩ := U.unique k (ordMember (U.ord hs) kj)
    have av := prev kj hv
    have op := ((L.2.1 j n hn).2.2.2.1 k l kj hl).2.2 hk
    have W := (allGood J U k (U.ord hv) l v hl hv).2.1
    have V := (allGood C O _ (O.ord av) _ _ ll av).2.1
    have left := encodeUp d C J A pw sl op W V (U.succ hv hs hk hl hn)
    have right := O.succ av hr (nextUp d hk) ll nn
    exact extSet C.H fun p => (left p).trans (right p).symm
  · have lim : limitAt R j := ⟨zero,suc⟩
    have left := U.lim hs lim
    have right := O.lim hr (limitUp d lim)
    apply extSet C.H
    intro p
    rw [right p]
    constructor
    · intro hp
      obtain ⟨k,kj,v,hv,l⟩ := (left ⟨p,d _ _ hp s.property⟩).mp hp
      exact ⟨k.val,kj,v.val,prev kj hv,l⟩
    · rintro ⟨k,kj,v,hv,l⟩
      let y : S := ⟨k,d _ _ kj j.property⟩
      obtain ⟨w',hw,_⟩ := U.unique y (ordMember (U.ord hs) kj)
      have e := (O.unique _ (O.ord hv)).unique hv (prev kj hw)
      subst v
      exact (left ⟨p,d _ _ l w'.property⟩).mpr ⟨y,kj,w',hw,l⟩

end Transfer
end JointFoundations.FND02.Core.Canonical

namespace JointFoundations.FND02
open Core Core.Absolute Core.Canonical Core.Truth Core.Omega

theorem canonicalOrder : Specs.JointFoundations.FND02.canonicalOrder_type.{w} := by
  obtain ⟨P,T,hT,h⟩ := hierarchyAbsoluteness.{w}
  refine ⟨P,fun E H => (h E H).1,?_⟩
  intro b
  obtain ⟨q,hq⟩ := ordersExist.{w} P b
  refine ⟨q,classOrder b q,?_⟩
  intro M _ E H a
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,_⟩ := (h E H).1 o ho
  have C : Context D P := ⟨H,ho,l,r⟩
  refine ⟨orderLaws C (hq C a),?_⟩
  intro S _ d K a' i
  obtain ⟨w,hi,hw,pw,⟨B,lw,rep,_,I,A,_⟩,_⟩ :=
    (h E H).2 S d (fun σ hs => K σ (hT hs))
  have Bc : Context B P := ⟨H,hw,lw,rep⟩
  have J : Context I P := ⟨K,hi,A.1,A.2.1⟩
  exact absolute d Bc J A pw (hq Bc a) (hq J a') i

end JointFoundations.FND02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FiniteConstraints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FinitePrime
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Lattice

open FirstOrder.Language
universe w
namespace JointFoundations.FND07
open Core JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open private closed total upper lower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
open private indBy cut realEval realGraph restrOn extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {B b a m j o n e S U x y z f k : M}

private def Listed (E : M → M → Prop) (o S : M) :=
  ∃ k e, E k o ∧ finiteSeq E S k e ∧ ∀ x, E x S → ∃ i, E i k ∧ graphValue E e i x

private def Hits (E : M → M → Prop) (g z : M) := ∃ i, graphValue E g i z

private def ListIn (E : M → M → Prop) (o S g : M) :=
  ∃ k, E k o ∧ graphOn E g k ∧ ∀ i z, graphValue E g i z → E z S

omit [Nonempty M] in
private theorem blank (ho : leastInductive E o) (S : M) :
    ∃ g, ListIn E o S g ∧ ∀ z, ¬ Hits E g z := by
  obtain ⟨g,hg,h⟩ := ho.1.1
  have no (i z) : ¬ graphValue E g i z := fun ⟨p,hp,_⟩ => h p hp
  exact ⟨g,⟨g,hg,⟨⟨fun i => ⟨fun t => (h i t).elim,fun ⟨z,v⟩ => (no i z v).elim⟩,
    fun i t => (h i t).elim⟩,fun p t => (h p t).elim⟩,fun i z v => (no i z v).elim⟩,
    fun z ⟨i,v⟩ => no i z v⟩

private theorem push (H : modelsZF E) (ho : leastInductive E o)
    (g : M) (hg : ListIn E o S g) (hz : E z S) :
    ∃ d, ListIn E o S d ∧ (∀ t, Hits E g t → Hits E d t) ∧ Hits E d z := by
  obtain ⟨k,hk,G,r⟩ := hg
  obtain ⟨l,hl,step⟩ := ho.1.2 k hk
  obtain ⟨d,app,D⟩ := extendGraph H G step z
  obtain ⟨p,hp,_⟩ := FND02.pairExists E H k z
  refine ⟨d,⟨l,hl,D,?_⟩,?_,k,p,(app p).mpr (.inr hp),hp⟩
  · rintro i t ⟨q,hq,v⟩
    rcases (app q).mp hq with u|u
    · exact r i t ⟨q,u,v⟩
    · exact ((FND02.pairEquality E H i t k z q q v u).mp rfl).2.symm ▸ hz
  · rintro t ⟨i,q,hq,v⟩
    exact ⟨i,q,(app q).mpr (.inl hq),v⟩

omit [Nonempty M] in
private theorem listedOf (g : M) (h : ListIn E o S g)
    (p : ∀ z, E z S → Hits E g z) : Listed E o S := by
  obtain ⟨k,hk,G,r⟩ := h
  refine ⟨k,g,hk,⟨G,r⟩,?_⟩
  intro z hz
  obtain ⟨i,v⟩ := p z hz
  exact ⟨i,(G.1.1 i).mpr ⟨z,v⟩,v⟩

private def NF (E : M → M → Prop) (m j x u v z : M) :=
  ∃ t, boolBinaryValue E m x v t ∧ boolBinaryValue E j u t z

private def binF {α : Type} (f x y z : α) : FND02.Form α :=
  exist (pair (some x) (some y) none ⊓ eval (some f) none (some z))

private theorem realBin {α : Type} (f x y z : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (binF f x y z) s ↔
      boolBinaryValue E (s f) (s x) (s y) (s z) := by
  let _ := interpret E
  have rp {β : Type} (x y p : β) (v : β → M) :
      Formula.Realize (pair x y p) v ↔ kuratowski E (v x) (v y) (v p) :=
    (FND02.graphFormulas E v x y p).1
  simp only [binF, FND02.existClause, Formula.realize_inf, rp, realEval,
    Option.elim, boolBinaryValue]

local notation "L1" x:max => some x
local notation "L2" x:max => some (some x)
local notation "L3" x:max => some (some (some x))
local notation "L4" x:max => some (some (some (some x)))

private def nfF {α : Type} (m j x u v z : α) : FND02.Form α :=
  exist (binF (L1 m) (L1 x) (L1 v) none ⊓ binF (L1 j) (L1 u) none (L1 z))

private theorem realNF {α : Type} (m j x u v z : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (nfF m j x u v z) s ↔
      NF E (s m) (s j) (s x) (s u) (s v) (s z) := by
  let _ := interpret E
  simp only [nfF, FND02.existClause, Formula.realize_inf, realBin, Option.elim, NF]

private def listF {α : Type} (o S g : α) : FND02.Form α :=
  bex o (functionGraph (L1 g) none ⊓ univ (univ
    ((eval (L3 g) (some none) none).imp (mem none (L3 S)))))

private def hitsF {α : Type} (g z : α) : FND02.Form α :=
  exist (eval (L1 g) none (L1 z))

private theorem realList {α : Type} (o S g : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (listF o S g) s ↔
      ListIn E (s o) (s S) (s g) := by
  let _ := interpret E
  simp only [listF, bex, FND02.existClause, FND02.univClause, Formula.realize_inf,
    Formula.realize_imp, realGraph, realEval, memReal, Option.elim, ListIn]

private theorem realHits {α : Type} (g z : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (hitsF g z) s ↔ Hits E (s g) (s z) := by
  let _ := interpret E
  simp only [hitsF, FND02.existClause, realEval, Option.elim, Hits]

-- Traverse an internal list, accumulating a list covering each fibre.
private theorem accumulate (H : modelsZF E) (ho : leastInductive E o)
    (ls : Listed E o S) (A g m j x u : M) (start : ListIn E o A g)
    (Rel : M → M → M → M → M → M → Prop)
    (F : {α : Type} → α → α → α → α → α → α → FND02.Form α)
    (real : ∀ {α : Type} (a b c d v z : α) (s : α → M),
      @Formula.Realize FND02.L M (interpret E) α (F a b c d v z) s ↔
        Rel (s a) (s b) (s c) (s d) (s v) (s z))
    (step : ∀ v, E v S → ∀ d, ListIn E o A d →
      ∃ h, ListIn E o A h ∧ (∀ z, Hits E d z → Hits E h z) ∧ ∀ z, Rel m j x u v z → Hits E h z) :
    ∃ h, ListIn E o A h ∧ (∀ z, Hits E g z → Hits E h z) ∧
      ∀ v, E v S → ∀ z, Rel m j x u v z → Hits E h z := by
  obtain ⟨n,e,hn,seq,sur⟩ := ls
  let P := fun k => ∃ h, ListIn E o A h ∧ (∀ z, Hits E g z → Hits E h z) ∧
    ∀ i, E i k → ∀ v, graphValue E e i v → ∀ z, Rel m j x u v z → Hits E h z
  let env : Fin 8 → M := fun i => if i = 0 then o else if i = 1 then A else
    if i = 2 then g else if i = 3 then e else if i = 4 then m else
    if i = 5 then j else if i = 6 then x else u
  have allP : ∀ k, E k o → P k := by
    refine indBy H ho P (exist (listF (L2 0) (L2 1) none ⊓
      (univ ((hitsF (L3 2) none).imp (hitsF (some none) none)) ⊓
      ball (some none) (univ ((eval (L4 3) (some none) none).imp
        (univ ((F (L4 (some 4)) (L4 (some 5)) (L4 (some 6)) (L4 (some 7))
          (some none) none).imp (hitsF (L3 none) none)))))))) env ?_ ?_ ?_
    · intro k
      let _ := interpret E
      simp only [satisfies, ball, FND02.existClause, FND02.univClause,
        Formula.realize_inf, Formula.realize_imp, realList, realHits, realEval, real,
        memReal, Option.elim]
      rfl
    · exact fun k hk => ⟨g,start,fun _ => id,fun i hi => (hk i hi).elim⟩
    · rintro k l _ hkl ⟨d,hd,old,cover⟩
      by_cases hk : E k n
      · obtain ⟨v,hv,uniq⟩ := seq.1.1.2 k hk
        obtain ⟨h,hh,keep,row⟩ := step v (seq.2 k v hv) d hd
        refine ⟨h,hh,fun z t => keep z (old z t),?_⟩
        intro i hi w hw z r
        rcases (hkl i).mp hi with t|rfl
        · exact keep z (cover i t w hw z r)
        · exact row z (uniq w hw ▸ r)
      · refine ⟨d,hd,old,?_⟩
        intro i hi w hw
        rcases (hkl i).mp hi with t|rfl
        · exact cover i t w hw
        · exact (hk ((seq.1.1.1 i).mpr ⟨w,hw⟩)).elim
  obtain ⟨h,hh,keep,c⟩ := allP n hn
  refine ⟨h,hh,keep,?_⟩
  intro v hv
  obtain ⟨i,hi,vi⟩ := sur v hv
  exact c i hi v vi

private theorem uniqueOp (H : modelsZF E) (op : boolBinaryOp E B f)
    {w : M} (h : boolBinaryValue E f x y z) (k : boolBinaryValue E f x y w) : z = w := by
  obtain ⟨D,_,G,_⟩ := op
  obtain ⟨p,hp,v⟩ := h
  obtain ⟨q,hq,u⟩ := k
  have eq := (FND02.pairExists E H x y).unique hp hq
  subst q
  exact (G.1.2 p ((G.1.1 p).mpr ⟨z,v⟩)).unique v u

private theorem normalList (H : modelsZF E) (ho : leastInductive E o)
    (D : boolBoundedLattice E B b a m j) (hx : E x B)
    (sub : boolSubset E S B) (ls : Listed E o S)
    (hU : ∀ z, E z U ↔ ∃ u, E u S ∧ ∃ v, E v S ∧ NF E m j x u v z) :
    Listed E o U := by
  obtain ⟨g,hg,_⟩ := blank ho U
  let row := fun (m j x S u z : M) => ∃ v, E v S ∧ NF E m j x u v z
  have step (u) (hu : E u S) (d) (hd : ListIn E o U d) :
      ∃ h, ListIn E o U h ∧ (∀ z, Hits E d z → Hits E h z) ∧
        ∀ z, row m j x S u z → Hits E h z := by
    have single (v) (hv : E v S) (c) (hc : ListIn E o U c) :
        ∃ h, ListIn E o U h ∧ (∀ z, Hits E c z → Hits E h z) ∧
          ∀ z, NF E m j x u v z → Hits E h z := by
      obtain ⟨t,ht,p⟩ := total H D.2.2.1 hx (sub v hv)
      obtain ⟨z,_,q⟩ := total H D.2.2.2.1 (sub u hu) ht
      obtain ⟨h,hh,keep,hit⟩ := push H ho c hc ((hU z).mpr ⟨u,hu,v,hv,t,p,q⟩)
      refine ⟨h,hh,keep,?_⟩
      rintro w ⟨t',p',q'⟩
      have eq := uniqueOp H D.2.2.1 p p'
      subst t'
      exact uniqueOp H D.2.2.2.1 q q' ▸ hit
    obtain ⟨h,hh,keep,allv⟩ := accumulate H ho ls U d m j x u hd (NF E) nfF
      (fun a b c d v z s => realNF a b c d v z s) single
    exact ⟨h,hh,keep,fun z ⟨v,hv,p⟩ => allv v hv z p⟩
  have result := accumulate H ho ls U g m j x S hg row
    (fun m j x S u z => bex S (nfF (L1 m) (L1 j) (L1 x) (L1 u) none (L1 z)))
    (by
      intro α m j x S u z s
      let _ := interpret E
      simp only [bex, FND02.existClause, Formula.realize_inf, memReal, realNF, Option.elim,row]) step
  obtain ⟨h,hh,_,allRows⟩ := result
  apply listedOf h hh
  intro z hz
  obtain ⟨u,hu,p⟩ := (hU z).mp hz
  exact allRows u hu z p

private def SubLat (E : M → M → Prop) (B b a m j S : M) :=
  boolSubset E S B ∧ E b S ∧ E a S ∧
  (∀ x y z, E x S → E y S → boolBinaryValue E m x y z → E z S) ∧
  (∀ x y z, E x S → E y S → boolBinaryValue E j x y z → E z S)

-- With one new generator, group all meet terms according to whether
-- they use x. The two coefficients belong to the previous lattice.
private theorem normalClosed {A : Type w} [DistribLattice A] (P Q : A → Prop)
    (x : A) (infP : ∀ u v, P u → P v → P (u ⊓ v))
    (supP : ∀ u v, P u → P v → P (u ⊔ v))
    (spec : ∀ z, Q z ↔ ∃ u v, P u ∧ P v ∧ z = u ⊔ x ⊓ v) :
    ∀ z w, Q z → Q w → Q (z ⊓ w) ∧ Q (z ⊔ w) := by
  intro z w hz hw
  obtain ⟨u,v,hu,hv,rfl⟩ := (spec z).mp hz
  obtain ⟨c,d,hc,hd,rfl⟩ := (spec w).mp hw
  constructor
  · refine (spec _).mpr ⟨u ⊓ c,(u ⊔ v) ⊓ (c ⊔ d),infP _ _ hu hc,
      infP _ _ (supP _ _ hu hv) (supP _ _ hc hd),?_⟩
    rw [sup_inf_left u x v, sup_inf_left c x d, inf_inf_inf_comm,
      ← sup_inf_right, sup_inf_left (u ⊓ c) x ((u ⊔ v) ⊓ (c ⊔ d))]
    have h : u ⊓ c ≤ (u ⊔ v) ⊓ (c ⊔ d) := inf_le_inf le_sup_left le_sup_left
    rw [sup_eq_right.mpr h]
  · refine (spec _).mpr ⟨u ⊔ c,v ⊔ d,supP _ _ hu hc,supP _ _ hv hd,?_⟩
    rw [sup_sup_sup_comm, inf_sup_left]

private theorem asLattice (H : modelsZF E) (L : boolDistribLattice E B b a m j) :
    ∃ _ : DistribLattice {t // E t B}, (∀ u v : {t // E t B}, u ≤ v ↔ boolLE E m u.val v.val) ∧
      ∀ u v : {t // E t B},
      boolBinaryValue E m u.val v.val (u ⊓ v).val ∧
      boolBinaryValue E j u.val v.val (u ⊔ v).val := by
  let A := {t // E t B}
  have D := L.1
  have ops (f) (op : boolBinaryOp E B f) :
      ∃ g : A → A → A, ∀ u v : A, boolBinaryValue E f u.val v.val (g u v).val := by
    have p (u v : A) : ∃ z : A, boolBinaryValue E f u.val v.val z.val := by
      obtain ⟨z,hz,q⟩ := total H op u.property v.property
      exact ⟨⟨z,hz⟩,q⟩
    exact ⟨fun u v => (p u v).choose,fun u v => (p u v).choose_spec⟩
  obtain ⟨i,hi⟩ := ops m D.2.2.1
  obtain ⟨s,hs⟩ := ops j D.2.2.2.1
  let order : PartialOrder A := {
    le := fun x y => boolLE E m x.val y.val
    le_refl := fun x => (D.2.2.2.2.1 _ x.property).1
    le_trans := fun x y z => D.2.2.2.2.2.2.1 _ _ _ x.property y.property z.property
    le_antisymm := fun x y h k => Subtype.ext (D.2.2.2.2.2.1 _ _ x.property y.property h k) }
  let lat : Lattice A := {
    order with
    inf := i
    sup := s
    inf_le_left := fun x y => (lower D x.property y.property (hi x y)).1
    inf_le_right := fun x y => (lower D x.property y.property (hi x y)).2
    le_sup_left := fun x y => (upper D x.property y.property (hs x y)).1
    le_sup_right := fun x y => (upper D x.property y.property (hs x y)).2
    le_inf := fun x y z h k =>
      (D.2.2.2.2.2.2.2.1 _ _ _ y.property z.property (hi y z) _ x.property).mpr ⟨h,k⟩
    sup_le := fun x y z h k =>
      (D.2.2.2.2.2.2.2.2 _ _ _ x.property y.property (hs x y) _ z.property).mpr ⟨h,k⟩ }
  have dist (x y z : A) : i (s x y) (s x z) = s x (i y z) :=
    Subtype.ext (uniqueOp H D.2.2.1 (hi _ _)
      (L.2.2 _ _ _ x.property y.property z.property _ _ _ _
        (hi y z) (hs x y) (hs x z) (hs x (i y z))))
  exact ⟨{ lat with le_sup_inf := fun x y z => le_of_eq (dist x y z) },
    fun _ _ => Iff.rfl,fun u v => ⟨hi u v,hs u v⟩⟩

private theorem adjoinInput (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (ho : leastInductive E o) (sl : SubLat E B b a m j S) (ls : Listed E o S)
    (hx : E x B) :
    ∃ U, SubLat E B b a m j U ∧ Listed E o U ∧ boolSubset E S U ∧ E x U ∧
      ∀ W, SubLat E B b a m j W → boolSubset E S W → E x W → boolSubset E U W := by
  let env : Fin 4 → M := fun i => if i = 0 then S else if i = 1 then m else
    if i = 2 then j else x
  obtain ⟨U,cutU⟩ := cut H B (fun z => ∃ u, E u S ∧ ∃ v, E v S ∧ NF E m j x u v z)
    (bex (some 0) (bex (L2 0) (nfF (L3 1) (L3 2) (L3 3) (some none) none (L2 none)))) env
    (by
      intro z
      let _ := interpret E
      simp only [satisfies, bex, FND02.existClause, Formula.realize_inf, memReal, realNF, Option.elim]
      rfl)
  have D := L.1
  have sub : boolSubset E U B := fun z hz => ((cutU z).mp hz).1
  have spec (z) : E z U ↔ ∃ u, E u S ∧ ∃ v, E v S ∧ NF E m j x u v z := by
    refine ⟨fun hz => ((cutU z).mp hz).2,fun p => (cutU z).mpr ⟨?_,p⟩⟩
    obtain ⟨u,hu,v,hv,t,i,s⟩ := p
    exact closed D.2.2.2.1 (sl.1 u hu) (closed D.2.2.1 hx (sl.1 v hv) i) s
  obtain ⟨lat,ord,op⟩ := asLattice H L
  let A := {t // E t B}
  let X : A := ⟨x,hx⟩
  let P := fun u : A => E u.val S
  let Q := fun u : A => E u.val U
  have form (z : A) : Q z ↔ ∃ u v : A, P u ∧ P v ∧ z = u ⊔ X ⊓ v := by
    change E z.val U ↔ _
    rw [spec]
    constructor
    · rintro ⟨u,hu,v,hv,t,i,s⟩
      let V : A := ⟨v,sl.1 v hv⟩
      let C : A := ⟨u,sl.1 u hu⟩
      have eq := uniqueOp H D.2.2.1 i (op X V).1
      subst t
      exact ⟨C,V,hu,hv,Subtype.ext (uniqueOp H D.2.2.2.1 s (op C (X ⊓ V)).2)⟩
    · rintro ⟨u,v,hu,hv,rfl⟩
      exact ⟨_,hu,_,hv,_,(op X v).1,(op u (X ⊓ v)).2⟩
  have cl := normalClosed P Q X
    (fun u v hu hv => sl.2.2.2.1 _ _ _ hu hv (op u v).1)
    (fun u v hu hv => sl.2.2.2.2 _ _ _ hu hv (op u v).2) form
  have inc : boolSubset E S U := by
    intro z hz
    let Z : A := ⟨z,sl.1 z hz⟩
    exact (form Z).mpr ⟨Z,Z,hz,hz,(sup_eq_left.mpr inf_le_right).symm⟩
  have gen : E x U := by
    let bot : A := ⟨b,D.1⟩
    let top : A := ⟨a,D.2.1⟩
    have lo : bot ≤ X := (ord bot X).mpr (D.2.2.2.2.1 x hx).2.1
    have hi : X ≤ top := (ord X top).mpr (D.2.2.2.2.1 x hx).2.2
    exact (form X).mpr ⟨bot,top,sl.2.1,sl.2.2.1,by rw [inf_eq_left.mpr hi,sup_eq_right.mpr lo]⟩
  refine ⟨U,⟨sub,inc _ sl.2.1,inc _ sl.2.2.1,?_,?_⟩,
    normalList H ho D hx sl.1 ls spec,inc,gen,?_⟩
  · intro u v z hu hv h
    let c : A := ⟨u,sub u hu⟩
    let d : A := ⟨v,sub v hv⟩
    rw [uniqueOp H D.2.2.1 h (op c d).1]
    exact (cl c d hu hv).1
  · intro u v z hu hv h
    let c : A := ⟨u,sub u hu⟩
    let d : A := ⟨v,sub v hv⟩
    rw [uniqueOp H D.2.2.2.1 h (op c d).2]
    exact (cl c d hu hv).2
  · intro W hw sw xw z hz
    obtain ⟨u,hu,v,hv,t,i,s⟩ := (spec z).mp hz
    exact hw.2.2.2.2 _ _ _ (sw _ hu) (hw.2.2.2.1 _ _ _ xw (sw _ hv) i) s

private theorem initial (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (ho : leastInductive E o) :
    ∃ S, SubLat E B b a m j S ∧ Listed E o S ∧
      ∀ W, SubLat E B b a m j W → boolSubset E S W := by
  obtain ⟨S,hS⟩ := two H b a
  have hb := (hS b).mpr (.inl rfl)
  have ha := (hS a).mpr (.inr rfl)
  obtain ⟨g,hg,_⟩ := blank ho S
  obtain ⟨d,hd,_,hit⟩ := push H ho g hg hb
  obtain ⟨e,he,keep,hit'⟩ := push H ho d hd ha
  have D := L.1
  have sub : boolSubset E S B := by
    intro t ht
    rcases (hS t).mp ht with rfl|rfl
    · exact D.1
    · exact D.2.1
  have anti := D.2.2.2.2.2.1
  have bd := D.2.2.2.2.1
  refine ⟨S,⟨sub,hb,ha,?_,?_⟩,listedOf e he ?_,?_⟩
  · intro u v z hu hv h
    have ub := sub u hu
    have vb := sub v hv
    have zb := closed D.2.2.1 ub vb h
    obtain ⟨zu,zv⟩ := lower D ub vb h
    rcases (hS u).mp hu with eq|eq
    · exact (hS z).mpr (.inl (anti z b zb D.1 (eq ▸ zu) (bd z zb).2.1))
    · have vu : boolLE E m v u := eq.symm ▸ (bd v vb).2.2
      have vz := (D.2.2.2.2.2.2.2.1 _ _ _ ub vb h v vb).mpr ⟨vu,(bd v vb).1⟩
      exact (anti z v zb vb zv vz).symm ▸ hv
  · intro u v z hu hv h
    have ub := sub u hu
    have vb := sub v hv
    have zb := closed D.2.2.2.1 ub vb h
    obtain ⟨uz,vz⟩ := upper D ub vb h
    rcases (hS u).mp hu with eq|eq
    · have uv : boolLE E m u v := eq.symm ▸ (bd v vb).2.1
      have zv := (D.2.2.2.2.2.2.2.2 _ _ _ ub vb h v vb).mpr ⟨uv,(bd v vb).1⟩
      exact (anti z v zb vb zv vz).symm ▸ hv
    · exact (hS z).mpr (.inr (anti z a zb D.2.1 (bd z zb).2.2 (eq ▸ uz)))
  · intro z hz
    rcases (hS z).mp hz with rfl|rfl
    · exact keep _ hit
    · exact hit'
  · intro W hw t ht
    rcases (hS t).mp ht with rfl|rfl
    · exact hw.2.1
    · exact hw.2.2.1

private def closedF {α : Type} (S f : α) : FND02.Form α :=
  univ (univ (univ ((mem (L2 none) (L3 S)).imp ((mem (some none) (L3 S)).imp
    ((binF (L3 f) (L2 none) (some none) none).imp (mem none (L3 S)))))))

private def spanF {α : Type} (B b a m j k X Y S : α) : FND02.Form α :=
  ball S (mem none (some B)) ⊓ (mem b S ⊓ (mem a S ⊓ (closedF S m ⊓ (closedF S j ⊓
    ball k (univ (((eval (L2 X) (some none) none) ⊔
      (eval (L2 Y) (some none) none)).imp (mem none (L2 S))))))))

private theorem realSpan {α : Type} (B b a m j k X Y S : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (spanF B b a m j k X Y S) s ↔
      spansInputs E (s B) (s b) (s a) (s m) (s j) (s k) (s X) (s Y) (s S) := by
  let _ := interpret E
  simp only [spanF, closedF, ball, FND02.univClause, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, memReal, realBin, realEval, Option.elim,
    spansInputs, boolSubset]

private def listedF {α : Type} (o S : α) : FND02.Form α :=
  exist (listF (some o) (some S) none ⊓ ball (some S) (hitsF (some none) none))

private theorem realListed {α : Type} (o S : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (listedF o S) s ↔ Listed E (s o) (s S) := by
  let _ := interpret E
  simp only [listedF, FND02.existClause, Formula.realize_inf, ball, FND02.univClause,
    Formula.realize_imp, realList, realHits, memReal, Option.elim]
  constructor
  · rintro ⟨g,h,p⟩
    exact listedOf g h p
  · rintro ⟨k,e,hk,⟨G,r⟩,sur⟩
    refine ⟨e,⟨k,hk,G,r⟩,?_⟩
    intro z hz
    obtain ⟨i,_,v⟩ := sur z hz
    exact ⟨i,v⟩

private theorem generated (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (ho : leastInductive E o) (hn : E n o) {X Y : M}
    (sx : finiteSeq E B n X) (sy : finiteSeq E B n Y) :
    ∃ S, spansInputs E B b a m j n X Y S ∧
      (∀ U, spansInputs E B b a m j n X Y U → boolSubset E S U) ∧ Listed E o S := by
  let P := fun k => ∃ S, spansInputs E B b a m j k X Y S ∧
    (∀ U, spansInputs E B b a m j k X Y U → boolSubset E S U) ∧ Listed E o S
  let env : Fin 8 → M := fun i => if i = 0 then B else if i = 1 then b else
    if i = 2 then a else if i = 3 then m else if i = 4 then j else
    if i = 5 then X else if i = 6 then Y else o
  have forget {k S} (h : spansInputs E B b a m j k X Y S) : SubLat E B b a m j S :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have allP : ∀ k, E k o → P k := by
    refine indBy H ho P (exist
      (spanF (L2 0) (L2 1) (L2 2) (L2 3) (L2 4) (some none) (L2 5) (L2 6) none ⊓
       (univ ((spanF (L3 0) (L3 1) (L3 2) (L3 3) (L3 4) (L2 none) (L3 5) (L3 6) none).imp
          (ball (some none) (mem none (some none)))) ⊓ listedF (L2 7) none))) env ?_ ?_ ?_
    · intro k
      let _ := interpret E
      simp only [satisfies, ball, FND02.existClause, FND02.univClause, Formula.realize_inf,
        Formula.realize_imp, realSpan, realListed, memReal, Option.elim]
      rfl
    · intro z hz
      obtain ⟨S,h,l,p⟩ := initial H L ho
      exact ⟨S,⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,fun i hi => (hz i hi).elim⟩,
        fun W hw => p W (forget hw),l⟩
    · rintro k t _ st ⟨S,hs,least,ls⟩
      have prev (W) (hw : spansInputs E B b a m j t X Y W) : boolSubset E S W :=
        least W ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,
          fun i hi => hw.2.2.2.2.2 i ((st i).mpr (.inl hi))⟩
      by_cases hk : E k n
      · obtain ⟨x,vx,ux⟩ := sx.1.1.2 k hk
        obtain ⟨y,vy,uy⟩ := sy.1.1.2 k hk
        obtain ⟨U,hu,lu,su,xu,pu⟩ := adjoinInput H L ho (forget hs) ls (sx.2 k x vx)
        obtain ⟨V,hv,lv,uv,yv,pv⟩ := adjoinInput H L ho hu lu (sy.2 k y vy)
        refine ⟨V,⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2,?_⟩,?_,lv⟩
        · intro i hi z v
          rcases (st i).mp hi with old|eq
          · exact uv z (su z (hs.2.2.2.2.2 i old z v))
          subst i
          rcases v with v|v
          · rw [ux z v]
            exact uv x xu
          · rw [uy z v]
            exact yv
        · intro W hw
          have row := hw.2.2.2.2.2 k ((st k).mpr (.inr rfl))
          exact pv W (forget hw) (pu W (forget hw) (prev W hw) (row x (.inl vx))) (row y (.inr vy))
      · refine ⟨S,⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩,prev,ls⟩
        intro i hi z v
        rcases (st i).mp hi with old|eq
        · exact hs.2.2.2.2.2 i old z v
        subst i
        exact (hk (v.elim (fun p => (sx.1.1.1 k).mpr ⟨z,p⟩)
          (fun p => (sy.1.1.1 k).mpr ⟨z,p⟩))).elim
  exact allP n hn

private def Agrees (E : M → M → Prop) (S f g : M) :=
  ∀ x y z, E x S → E y S → (boolBinaryValue E g x y z ↔ boolBinaryValue E f x y z)

private theorem restrictOp (H : modelsZF E) (sub : boolSubset E S B)
    (op : boolBinaryOp E B f)
    (cl : ∀ x y z, E x S → E y S → boolBinaryValue E f x y z → E z S) :
    ∃ g, boolBinaryOp E S g ∧ Agrees E S f g := by
  obtain ⟨D,d,G,_⟩ := op
  obtain ⟨P,p,_⟩ := FND02.existsProduct E H S S
  obtain ⟨g,r,_⟩ := FND02.existsRestriction E H f P
  have inc : incl E P D := by
    intro t ht
    obtain ⟨x,hx,y,hy,q⟩ := (p t).mp ht
    exact (d t).mpr ⟨x,sub x hx,y,sub y hy,q⟩
  have val (t z) (ht : E t P) : graphValue E g t z ↔ graphValue E f t z := by
    constructor
    · rintro ⟨u,hu,q⟩
      exact ⟨u,((r u).mp hu).1,q⟩
    · rintro ⟨u,hu,q⟩
      exact ⟨u,(r u).mpr ⟨hu,t,ht,z,q⟩,q⟩
  refine ⟨g,⟨P,p,restrOn H G inc r,?_⟩,?_⟩
  · intro t z ht v
    obtain ⟨x,hx,y,hy,q⟩ := (p t).mp ht
    exact cl x y z hx hy ⟨t,q,(val t z ht).mp v⟩
  · intro x y z hx hy
    constructor
    · rintro ⟨t,q,v⟩
      exact ⟨t,q,(val t z ((p t).mpr ⟨x,hx,y,hy,q⟩)).mp v⟩
    · rintro ⟨t,q,v⟩
      exact ⟨t,q,(val t z ((p t).mpr ⟨x,hx,y,hy,q⟩)).mpr v⟩

omit [Nonempty M] in
private theorem distSub {f g f' g' : M} (sub : boolSubset E S B)
    (d : boolDistributes E B f g) (af : Agrees E S f f') (ag : Agrees E S g g')
    (of' : boolBinaryOp E S f') (og' : boolBinaryOp E S g') :
    boolDistributes E S f' g' := by
  intro x y z hx hy hz u v t r gu fv ft fr
  exact (ag v t r (closed of' hx hy fv) (closed of' hx hz ft)).mpr
    (d x y z (sub x hx) (sub y hy) (sub z hz) u v t r
      ((ag y z u hy hz).mp gu) ((af x y v hx hy).mp fv)
      ((af x z t hx hz).mp ft) ((af x u r hx (closed og' hy hz gu)).mp fr))

omit [Nonempty M] in
private theorem latticeSub {i s : M} (L : boolDistribLattice E B b a m j)
    (sl : SubLat E B b a m j S) (oi : boolBinaryOp E S i) (os : boolBinaryOp E S s)
    (mi : Agrees E S m i) (js : Agrees E S j s) : boolDistribLattice E S b a i s := by
  have sub := sl.1
  have le (x y) (hx : E x S) (hy : E y S) : boolLE E i x y ↔ boolLE E m x y :=
    mi x y x hx hy
  obtain ⟨_,_,_,_,bd,anti,tr,glb,lub⟩ := L.1
  refine ⟨⟨sl.2.1,sl.2.2.1,oi,os,?_,?_,?_,?_,?_⟩,
    distSub sub L.2.1 mi js oi os,distSub sub L.2.2 js mi os oi⟩
  · intro x hx
    rw [le x x hx hx,le b x sl.2.1 hx,le x a hx sl.2.2.1]
    exact bd x (sub x hx)
  · intro x y hx hy
    rw [le x y hx hy,le y x hy hx]
    exact anti x y (sub x hx) (sub y hy)
  · intro x y z hx hy hz
    rw [le x y hx hy,le y z hy hz,le x z hx hz]
    exact tr x y z (sub x hx) (sub y hy) (sub z hz)
  · intro x y z hx hy v t ht
    rw [le t z ht (closed oi hx hy v),le t x ht hx,le t y ht hy]
    exact glb x y z (sub x hx) (sub y hy) ((mi x y z hx hy).mp v) t (sub t ht)
  · intro x y z hx hy v t ht
    rw [le z t (closed os hx hy v) ht,le x t hx ht,le y t hy ht]
    exact lub x y z (sub x hx) (sub y hy) ((js x y z hx hy).mp v) t (sub t ht)

private theorem extendZero (H : modelsZF E) (sub : boolSubset E S B)
    (G : graphOn E f S) (l : M) :
    ∃ g, graphOn E g B ∧
      (∀ x u, E x S → (graphValue E g x u ↔ graphValue E f x u)) ∧
      ∀ x, E x B → ¬ E x S → graphValue E g x l := by
  let env : Fin 3 → M := fun i => if i = 0 then S else if i = 1 then f else l
  let p : FND02.Form (Option (Option (Fin 3))) :=
    eval (L2 1) (some none) none ⊔ ((mem (some none) (L2 0)).not ⊓
      JointFoundations.FND02.Core.eq none (L2 2))
  have real (x y) : instanceRel E p env x y ↔ graphValue E f x y ∨ (¬ E x S ∧ y = l) := by
    let _ := interpret E
    simp only [instanceRel, satisfies, p, Formula.realize_sup, Formula.realize_inf,
      Formula.realize_not, memReal, realEval, Option.elim]
    rfl
  have uniq (x) (_ : E x B) : ∃! y, instanceRel E p env x y := by
    by_cases hx : E x S
    · obtain ⟨y,v,u⟩ := G.1.2 x hx
      refine ⟨y,(real x y).mpr (.inl v),?_⟩
      intro z hz
      exact u z (((real x z).mp hz).resolve_right (fun h => h.1 hx))
    · refine ⟨l,(real x l).mpr (.inr ⟨hx,rfl⟩),?_⟩
      intro z hz
      exact (((real x z).mp hz).resolve_left (fun v => hx ((G.1.1 x).mpr ⟨z,v⟩))).2
  obtain ⟨g,⟨gg,v⟩,_⟩ := FND02.exactGraph E H p env B uniq
  refine ⟨g,gg,?_,fun x hx h => (v x l).mpr ⟨hx,(real x l).mpr (.inr ⟨h,rfl⟩)⟩⟩
  intro x u hx
  rw [v,real]
  exact ⟨fun t => t.2.resolve_right (fun q => q.1 hx),fun t => ⟨sub x hx,.inl t⟩⟩

theorem finiteConstraints : Specs.JointFoundations.FND07.finiteConstraints_type.{w} := by
  intro M _ E H B b a m j L I F ideal filter dis T l h r s C o n X Y ho hn sx sy
  obtain ⟨S,spanS,least,ls⟩ := generated H L ho hn sx sy
  refine ⟨S,spanS,least,ls,?_⟩
  obtain ⟨sub,hb,ha,cm,cj,_⟩ := spanS
  obtain ⟨i,oi,mi⟩ := restrictOp H sub L.1.2.2.1 cm
  obtain ⟨q,oq,jq⟩ := restrictOp H sub L.1.2.2.2.1 cj
  have D := latticeSub L ⟨sub,hb,ha,cm,cj⟩ oi oq mi jq
  have inter (A : M) : ∃ W, ∀ x, E x W ↔ E x S ∧ E x A :=
    cut H S (fun x => E x A) (mem none (some 0)) (fun _ : Fin 1 => A) (fun _ => Iff.rfl)
  obtain ⟨J,hJ⟩ := inter I
  obtain ⟨G,hG⟩ := inter F
  have idJ : boolIdeal E S b i q J := by
    refine ⟨fun x hx => ((hJ x).mp hx).1,(hJ b).mpr ⟨hb,ideal.2.1⟩,?_,?_⟩
    · intro x y hx hy v
      obtain ⟨ys,yi⟩ := (hJ y).mp hy
      exact (hJ x).mpr ⟨hx,ideal.2.2.1 x y (sub x hx) yi ((mi x y x hx ys).mp v)⟩
    · intro x y z hx hy v
      obtain ⟨xs,xi⟩ := (hJ x).mp hx
      obtain ⟨ys,yi⟩ := (hJ y).mp hy
      exact (hJ z).mpr ⟨closed oq xs ys v,ideal.2.2.2 x y z xi yi ((jq x y z xs ys).mp v)⟩
  have fiG : boolFilter E S a i G := by
    refine ⟨fun x hx => ((hG x).mp hx).1,(hG a).mpr ⟨ha,filter.2.1⟩,?_,?_⟩
    · intro x y hx hy v
      obtain ⟨xs,xf⟩ := (hG x).mp hx
      exact (hG y).mpr ⟨hy,filter.2.2.1 x y xf (sub y hy) ((mi x y x xs hy).mp v)⟩
    · intro x y z hx hy v
      obtain ⟨xs,xf⟩ := (hG x).mp hx
      obtain ⟨ys,yf⟩ := (hG y).mp hy
      exact (hG z).mpr ⟨closed oi xs ys v,filter.2.2.2 x y z xf yf ((mi x y z xs ys).mp v)⟩
  obtain ⟨k,e,hk,seq,sur⟩ := ls
  obtain ⟨f,map,low,high⟩ := finitePrime E H S b a i q D ⟨o,k,e,ho,hk,seq,sur⟩ J G idJ fiG
    (fun x hx hy => dis x ((hJ x).mp hx).2 ((hG x).mp hy).2) T l h r s C
  obtain ⟨gf,ran,bot,top,infMap,supMap⟩ := map
  obtain ⟨g,gg,val,out⟩ := extendZero H sub gf l
  have preserve (op op' t) (opS : boolBinaryOp E S op') (agree : Agrees E S op op')
      (p : preservesBinary E S op' t f) : preservesBinary E S op t g := by
    intro x y z u v w hx hy eq xu yv zw
    have eq' := (agree x y z hx hy).mpr eq
    exact p x y z u v w hx hy eq' ((val x u hx).mp xu) ((val y v hy).mp yv)
      ((val z w (closed opS hx hy eq')).mp zw)
  refine ⟨g,gg,?_,(val b l hb).mpr bot,(val a h ha).mpr top,
    preserve m i r oi mi infMap,preserve j q s oq jq supMap,
    fun x hx xi => (val x l hx).mpr (low x ((hJ x).mpr ⟨hx,xi⟩)),
    fun x hx xf => (val x h hx).mpr (high x ((hG x).mpr ⟨hx,xf⟩)),out⟩
  intro x u hx v
  by_cases xs : E x S
  · exact ran x u xs ((val x u xs).mp v)
  · rw [(gg.1.2 x hx).unique v (out x hx xs)]
    exact C.2.1.1

end JointFoundations.FND07

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddComparison
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOneStep
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalOddComparison
open TypeRecords LiftData InternalIteration InternalEvaluation InternalOddRound
open D01_09c2 TypeArchive D01_09c4
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
set_option maxHeartbeats 1400000
variable {M N : Type u} [Nonempty M] [Nonempty N] {W : World M} {U : World N}
  {j : N ↪ M} {e : Over U}

section
variable (J : Inclusion U W j)
include J

theorem pre {g a b} (v : graphValue W.r (j g) a b) :
    ∃ x y, j x = a ∧ j y = b ∧ graphValue U.r g x y := by
  obtain ⟨z,h,k⟩ := v
  obtain ⟨w,hw,rfl⟩ := (J.members _ _).mp h
  obtain ⟨x,y,rfl,rfl,rfl⟩ := InternalRecordTests.unpair J
    ((pairExists W.r J.outer _ _).unique k (W.pairs _ _))
  exact ⟨_,_,rfl,rfl,_,hw,U.pairs _ _⟩

theorem code {p x y : N} {z} :
    Pair W.r (j p) (j x) (j y) z ↔ ∃ w, Raw.Code U p x y w ∧ j w = z := by
  constructor
  · rintro ⟨t,k,h⟩
    obtain ⟨w,rfl⟩ := J.valuePreimage h
    rw [(pairExists W.r J.outer _ _).unique k (W.pairs _ _),← J.pair,J.gv] at h
    exact ⟨_,⟨_,rfl,h⟩,rfl⟩
  rintro ⟨w,⟨_,rfl,h⟩,rfl⟩
  exact ⟨_,W.pairs _ _,by rw [← J.pair,J.gv]; exact h⟩

theorem codingUp {p k} (h : Raw.Chart U p k) : Coding W.r (j p) (j k) := by
  obtain ⟨o,t,bd,s,inj,lt⟩ := h
  refine ⟨D01_09e1.ord ((InternalRecordTests.ordinal J _).mp o),?_,?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hb
    obtain ⟨z,hz,un⟩ := t _ _ hx hy
    refine ⟨_,(code J).mpr ⟨_,hz,rfl⟩,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := (code J).mp hw
    exact congrArg j (un v hv)
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := (J.members _ _).mp hz
    obtain ⟨x,y,hx,hy,r⟩ := s _ hv
    exact ⟨_,_,(J.mem _ _).mpr hx,(J.mem _ _).mpr hy,(code J).mpr ⟨_,r,rfl⟩⟩
  · intro a b z ha hb v
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hb
    obtain ⟨w,r,rfl⟩ := (code J).mp v
    exact (J.mem _ _).mpr (bd _ _ _ hx hy r)
  intro a b z c d w ha hb hc hd v u
  obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp ha
  obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hb
  obtain ⟨l,hl,rfl⟩ := (J.members _ _).mp hc
  obtain ⟨m,hm,rfl⟩ := (J.members _ _).mp hd
  obtain ⟨i,r,rfl⟩ := (code J).mp v
  obtain ⟨q,f,rfl⟩ := (code J).mp u
  simp only [J.mem,J.before,EmbeddingLike.apply_eq_iff_eq]
  refine ⟨⟨?_,?_⟩,lt _ _ _ _ _ _ hx hy hl hm r f⟩
  · rintro rfl
    exact inj _ _ _ _ _ hx hy hl hm r f
  rintro ⟨rfl,rfl⟩
  exact (t _ _ hx hy).unique r f

theorem bi (p a x y) :
    (∃ z, Pair W.r (j p) (j x) (j y) z ∧ W.r z (j a)) ↔ Raw.Bi U p a x y := by
  simp only [code J, Raw.Bi]
  constructor
  · rintro ⟨_,⟨w,h,rfl⟩,u⟩
    exact ⟨w,h,(J.mem _ _).mp u⟩
  rintro ⟨w,h,u⟩
  exact ⟨_,⟨_,h,rfl⟩,(J.mem _ _).mpr u⟩

theorem atomUp {p k} (h : Raw.Chart U p k) (g f i v b) :
    Atom W.r (j p) (j k) (j g) W.r (j f) (j i) (j v) (j b) ↔
    Raw.Seed U k g p f i v b := by
  have bin (a) : Binary W.r (j p) (j k) (j a)
      (fun s t => ∃ x y, graphValue W.r (j f) s x ∧ graphValue W.r (j v) t y ∧ W.r x y) ↔
      ∀ s, U.r s k → ∀ t, U.r t k → (Raw.Bi U p a s t ↔
        ∃ x y, graphValue U.r f s x ∧ graphValue U.r v t y ∧ U.r x y) := by
    have val (s t) : (∃ x y, graphValue W.r (j f) (j s) x ∧ graphValue W.r (j v) (j t) y ∧ W.r x y) ↔
        ∃ x y, graphValue U.r f s x ∧ graphValue U.r v t y ∧ U.r x y := by
      constructor
      · rintro ⟨x,y,r,q,u⟩
        obtain ⟨_,rfl⟩ := J.valuePreimage r
        obtain ⟨_,rfl⟩ := J.valuePreimage q
        exact ⟨_,_,(J.gv _ _ _).mp r,(J.gv _ _ _).mp q,(J.mem _ _).mp u⟩
      rintro ⟨x,y,r,q,u⟩
      exact ⟨_,_,(J.gv _ _ _).mpr r,(J.gv _ _ _).mpr q,(J.mem _ _).mpr u⟩
    have eqv (s t z) (hs : U.r s k) (ht : U.r t k) (r : Pair W.r (j p) (j s) (j t) z) :
        W.r z (j a) ↔ Raw.Bi U p a s t := by
      rw [← bi J]
      exact ⟨fun l => ⟨_,r,l⟩,by
        rintro ⟨w,q,u⟩
        rwa [((codingUp J h).2.1 _ _ ((J.mem _ _).mpr hs) ((J.mem _ _).mpr ht)).unique r q]⟩
    constructor
    · intro u s hs t ht
      obtain ⟨z,r⟩ := ((codingUp J h).2.1 _ _ ((J.mem _ _).mpr hs) ((J.mem _ _).mpr ht)).exists
      rw [← eqv s t z hs ht r,← val]
      exact u _ _ _ ((J.mem _ _).mpr hs) ((J.mem _ _).mpr ht) r
    intro u x y z hx hy r
    obtain ⟨s,hs,rfl⟩ := (J.members _ _).mp hx
    obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hy
    exact (eqv s t z hs ht r).trans ((u _ hs _ ht).trans (val s t).symm)
  constructor
  · rintro ⟨x,y,z,r,q,u,w⟩
    obtain ⟨a,d,rfl,rfl,t⟩ := pre J r
    exact ⟨a,d,t,(bin a).mp w,(bi J _ _ _ _).mp ⟨_,q,u⟩⟩
  rintro ⟨a,d,t,w,r⟩
  obtain ⟨z,q,u⟩ := (bi J _ _ _ _).mpr r
  exact ⟨_,_,_,(J.gv _ _ _).mpr t,q,u,(bin a).mpr w⟩
end

section
open ExtenderTruth.Codes
variable (J : Inclusion U W j)
include J

theorem repUp {k V f} : TypeRecords.Rep U k V f ↔ Into W.r (j f) (j k) (j V) := by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨J.graph h,?_⟩
    intro a b r
    obtain ⟨x,y,rfl,rfl,v⟩ := pre J r
    exact (J.mem _ _).mpr (t _ _ v)
  intro h
  have d : DomainCopy.Diagram U.r W.r (fun x y => j x = y) := by
    constructor
    · rintro a _ b _ rfl rfl
      exact j.injective.eq_iff.symm
    · rintro a _ b _ rfl rfl
      exact (J.mem _ _).symm
    · exact fun _ a _ => ⟨_,rfl⟩
    · rintro a _ rfl b hb
      obtain ⟨x,_,hx⟩ := (J.members _ _).mp hb
      exact ⟨_,hx⟩
  exact ⟨d.rev.graph (x := j k) (y := k) (f := j f) (g := f) rfl rfl h.1,
    fun _ _ v => (J.mem _ _).mp (h.2 _ _ ((J.gv _ _ _).mpr v))⟩

/-- Internal induction on supplier collapse values. The iteration table
restricts the name relation to the set of keys read from C. -/
theorem agreeCollapse {k V r C : N} {ω t o a : M} (ao : W.r a o)
    (tab : InternalEvaluation.Table W.r ω t o)
    (total : ∀ f, TypeRecords.Rep U k V f → ∀ i, U.r i r →
      ∃ z, QuotientName W.r ω t a (j f) (j i) z)
    (step : ∀ y, (∀ w, U.r w y → ∀ f, TypeRecords.Rep U k V f → ∀ i, U.r i r →
        graphValue U.r C (U.pair f i) w → ∀ z, QuotientName W.r ω t a (j f) (j i) z → j w = z) →
      ∀ f, TypeRecords.Rep U k V f → ∀ i, U.r i r →
        graphValue U.r C (U.pair f i) y → ∀ z, QuotientName W.r ω t a (j f) (j i) z → j y = z) :
    ∀ y f, TypeRecords.Rep U k V f → ∀ i, U.r i r →
      graphValue U.r C (U.pair f i) y → ∀ z, QuotientName W.r ω t a (j f) (j i) z → j y = z := by
  obtain ⟨_,K,L,cK,aK,nK⟩ := InternalRecordTests.box J.outer (j C) a (W.num 1)
  obtain ⟨d,F,gF,hF⟩ := tab K
  let key := fun p => W.pair (W.num 1) (W.pair a p)
  have put {p y z f i} (v : graphValue W.r (j C) p y) (eq : p = W.pair f i)
      (n : QuotientName W.r ω t a f i z) : graphValue W.r F (key p) z := by
    have pk := (InternalRecordTests.parts L (L.trans _ cK _ ((readGraphValue J.outer _ _ _).mp v))).1
    subst p
    exact (hF _ _).mpr ⟨L.pair nK (L.pair aK pk),_,_,_,_,W.zero,W.succ 0,W.succ 1,
      .inr (.inl ⟨W.pairs _ _,_,_,_,_,ao,W.pairs _ _,W.pairs _ _,n⟩)⟩
  let P := fun y => ∀ f i p z, Into W.r f (j k) (j V) → W.r i (j r) →
    p = W.pair f i → graphValue W.r (j C) p y → graphValue W.r F (key p) z → y = z
  have defKey {α : Type} (p z : α) : D W.r (fun s => graphValue W.r F (key (s p)) (s z)) := by
    have h : D W.r (fun s : Fin 4 → M => ∃ x y, x = W.pair (s 0) (s 1) ∧
        y = W.pair (s 2) x ∧ graphValue W.r F y (s 3)) := by
      repeat' first | apply dpair J.outer | apply graphC | apply D.and | apply D.ex
    apply (h.sub ![.inr a,.inl p,.inr (W.num 1),.inl z]).cong
    intro s
    simp [key]
  have dp : D W.r (fun s : Unit → M => P (s ())) := by
    unfold P Into
    repeat' first | apply defKey | apply fnD | apply memC | apply graphD | apply graphC |
      apply dpair J.outer | apply deq | apply D.and | apply D.all | apply D.imp
  have read {w} (h : P (j w)) (f) (hf : TypeRecords.Rep U k V f) (i) (hi : U.r i r)
      (v : graphValue U.r C (U.pair f i) w) z (n : QuotientName W.r ω t a (j f) (j i) z) :
      j w = z := by
    have cv := (J.gv _ _ _).mpr v
    exact h _ _ _ _ ((repUp J).mp hf) ((J.mem _ _).mpr hi) (J.pair _ _) cv (put cv (J.pair _ _) n)
  suffices ∀ y, P y from fun w => read (this _)
  apply setInduction J.outer dp
  intro y ih f i p z hf hi eq cv vz
  obtain ⟨q,w,rfl,rfl,v⟩ := pre J cv
  obtain ⟨b,s,rfl,rfl,rfl⟩ := InternalRecordTests.unpair J eq
  have rep := (repUp J).mpr hf
  have si := (J.mem _ _).mp hi
  obtain ⟨u,n⟩ := total b rep s si
  have vu := put cv (J.pair _ _) n
  rw [(gF.1.2 _ ((gF.1.1 _).mpr ⟨_,vz⟩)).unique vz vu]
  exact step w (fun x hx => read (ih _ ((J.mem _ _).mpr hx))) b rep s si v u n
end

section
open D01_09e1
theorem sameRank {S P : Set M} {r x} (F : modelsZF W.r)
    (ag : InternalStages.AgreeBelow W.r S P r) (v : inV W x r) : S x ↔ P x := by
  obtain ⟨p,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 _ (D01_09e1.ord v.1)).exists
  obtain ⟨z,hz⟩ := (V.1.1 x).exists
  exact ag _ V.1 (fun i j => drel p i j) x z hz (((V.2.2.2.1 r K hK).2.2.2.2.2 x z hz).mp
    ((inVIff F V hK x).mp v))

/-- Intersect the supplier cover with the powerset of its V_k.
The cut and all functions into it have rank below the next limit. -/
theorem smallCut (J : Inclusion U W j) {k x A : N} {r : M}
    (hk : TypeRecords.Domain U k) (hr : TypeRecords.Domain W r) (kr : W.r (j k) r)
    (small : ∀ z, U.r z x → inV U z k) (xa : U.r x A) (tr : transSet U.r A) :
    ∃ V, U.r x V ∧ transSet U.r V ∧ setIncl U.r V A ∧ inV W (j V) r ∧
      ∀ f, Into W.r f (j k) (j V) → inV W f r := by
  obtain ⟨K,L⟩ := closedLevel J.ground hk
  obtain ⟨B,hB⟩ := power J.ground K
  obtain ⟨V,hV⟩ := cutSet J.ground A (P := fun t => U.r t B) (dparam () B)
  have sub (y) (h : U.r y V) := (hB y).mp ((hV y).mp h).2
  have F := J.outer
  obtain ⟨a,ka,ar⟩ := hr.2.2 _ kr
  obtain ⟨b,ab,br⟩ := hr.2.2 _ ar
  obtain ⟨c,bc,cr⟩ := hr.2.2 _ br
  have o {i} (h : W.r i r) : PreExtender.IsOrdinal W.r i :=
    (ordinalRealize W.r (fun _ => i) ()).2.1.mpr (ordMember (D01_09e1.ord hr.1) h)
  have low (y) (h : W.r y (j V)) : inV W y a := by
    obtain ⟨u,hu,rfl⟩ := (J.members _ _).mp h
    apply buildV F (o ar) ka
    intro t ht
    obtain ⟨v,hv,rfl⟩ := (J.members _ _).mp ht
    exact (InternalRecordTests.rank J _ _).mp ((L.level _).mpr (sub u hu v hv))
  refine ⟨V,(hV _).mpr ⟨xa,(hB _).mpr fun t ht => (L.level _).mp (small t ht)⟩,?_,
    fun t ht => ((hV t).mp ht).1,buildV F hr.1 ar low,?_⟩
  · intro t ht y hy
    exact (hV _).mpr ⟨tr _ ((hV _).mp ht).1 _ hy,(hB _).mpr (L.trans _ (sub t ht _ hy))⟩
  intro f hf
  apply buildV F hr.1 cr
  intro t ht
  obtain ⟨i,hi,y,s,hs,u,hu,p⟩ := hf.1.2 t ht
  have li := ordinalInV F (o ar) ((D01_09e1.ord (o ar)).1 _ ka _ hi)
  have ly := low y (hf.2 _ _ ⟨t,ht,s,hs,u,hu,p⟩)
  apply buildV F (o cr) bc
  intro w hw
  apply buildV F (o br) ab
  intro z hz
  rcases (p _).mp hw with rfl|rfl
  · rcases (hs _).mp hz with rfl|rfl <;> exact li
  rcases (hu _).mp hz with rfl|rfl
  · exact li
  exact ly
end

open DomainCopy
open ExtenderTruth (Fn Fragment value name edge ultrapower)
variable {ω t a o b : M}

theorem supplierPred (F : modelsZF U.r) (fr : Fragment e.B)
    {x y : N} (im : Image U e x y) :
    ∃ A C, Cover U e A C x ∧
    ∃ f, TypeRecords.Rep U e.B.κ A f ∧ (∀ i, U.r i e.B.κ → graphValue U.r f i x) ∧
      graphValue U.r C (U.pair f e.B.κ) y ∧
      ∀ V, transSet U.r V → setIncl U.r V A →
      ∀ g, TypeRecords.Rep U e.B.κ V g → ∀ i : e.B.Lg, ∀ z,
        graphValue U.r C (U.pair g i.val) z → ∀ w, U.r w z →
        ∃ h, TypeRecords.Rep U e.B.κ V h ∧ ∃ l : e.B.Lg, seedMem U e h l g i ∧
          graphValue U.r C (U.pair h l.val) w := by
  let σ := fun _ : ExtenderTruth.Rep e.B => (0 : Ordinal.{0})
  obtain ⟨d,k,hd,hk,_⟩ := (ultrapower fr e.E.toShort σ).embedding
  obtain ⟨A,C,cv,diag,f,i,hf,eq,hy⟩ := imageDiagram F fr σ d k hd hk im
  -- Read a constant function on the same cover via its named class.
  have rd : TypeRecords.Rep U e.B.κ A (d x).val :=
    (repWithin (e := e) _ _).mpr fun u => by rw [hd,e.ground]; exact cv.1
  let i₀ : e.B.Lg := ⟨e.B.κ,e.B.lt⟩
  obtain ⟨v,hv⟩ := ((cv.2.2 _ rd i₀).1).exists
  have ev : v = y := (diag.eq (show links e σ A C (k x) v from
    ⟨_,i₀,(repWithin (e := e) _ _).mp rd,hk x i₀,hv⟩) ⟨f,i,hf,eq,hy⟩).mp rfl
  refine ⟨A,C,cv,_,rd,?_,ev ▸ hv,?_⟩
  · intro l hl
    let u : e.B.K := ⟨l,by rwa [e.ambient]⟩
    have h := ExtenderTruth.readVal (d x) u
    unfold ExtenderTruth.ground at h
    rw [e.id,hd] at h
    rw [← e.ground]
    exact h
  intro V tr sub g hg i z hz w wz
  let G : Fn e.B := ⟨g,by rw [e.ground,e.cut]; exact hg.1⟩
  have ga : TypeRecords.Rep U e.B.κ A g := ⟨hg.1,fun s t h => sub _ (hg.2 s t h)⟩
  have lz : links e σ A C (name e.E.toShort σ (G,i)) z :=
    ⟨G,i,(repWithin (e := e) G _).mp ga,rfl,hz⟩
  obtain ⟨q,lq⟩ := diag.right lz w wz
  obtain ⟨H,l,rfl,hH⟩ := boundedName fr σ d hd ((diag.mem lq lz).mpr wz) (V := V) (by
    intro s t h
    have m := (repWithin (e := e) G V).mp hg s
    rw [e.ground] at m h ⊢
    exact tr _ m _ h)
  have hr := (repWithin (e := e) H V).mpr hH
  have ha : TypeRecords.Rep U e.B.κ A H.val := ⟨hr.1,fun s t h => sub _ (hr.2 s t h)⟩
  obtain ⟨u,hu⟩ := (cv.2.2 _ ha l).1.exists
  have uw := (diag.eq (show links e σ A C (name e.E.toShort σ (H,l)) u from
    ⟨H,l,(repWithin (e := e) H _).mp ha,rfl,hu⟩) lq).mp rfl
  exact ⟨_,hr,l,(seedEdge fr σ H G l i).mpr ((diag.mem lq lz).mpr wz),uw ▸ hu⟩

/-- Every predecessor in the actual target has a representative with
range in the same transitive set, by restriction inside the parent. -/
theorem parentPred {k r g V f i z w : M} (ao : W.r a o)
    (s : InternalStages.Success W.r ω t a o b k r g)
    (v : InternalIteration.Domain W.r ω t b V) (tr : transSet W.r V)
    (hf : Into W.r f k V) (nz : QuotientName W.r ω t a f i z) (wz : W.r w z) :
    ∃ h l, Into W.r h k V ∧ QuotientName W.r ω t a h l w := by
  obtain ⟨ns,np,nt,A,_,_,cut,sup,_,_,names,_⟩ := s.presentation
  have ev := s.realizes.extended.1
  have tp := ev.trans b s.realizes.extended.2.1.2.2.1
  have tt := ev.trans o (.inr rfl)
  have D : Diagram A.B.s W.r (fun x y => x.val = y) := by
    rw [A.parent]
    constructor
    · rintro x _ y _ rfl rfl
      exact Subtype.val_injective.eq_iff.symm
    · rintro x _ y _ rfl rfl
      exact Iff.rfl
    · exact fun _ x _ => ⟨_,rfl⟩
    · rintro x _ rfl y h
      exact ⟨⟨_,tp _ x.property _ h⟩,rfl⟩
  let V' : (stage W.r _ np).X := ⟨V,v⟩
  obtain ⟨pf,_,hi⟩ := s.realizes.legalNames _ _ _ nz
  let f' : (stage W.r _ np).X := ⟨f,pf⟩
  let F : Fn A.B := ⟨f',D.rev.graph (f := f) (g := f') (x := k) (y := A.B.cut)
    rfl cut hf.1⟩
  let I : A.B.Lg := ⟨⟨i,ev.trans a (.inl ao) _ (sup ▸ A.B.support.property) _ hi⟩,
    by rw [A.supply]; change W.r i A.B.support.val; rwa [sup]⟩
  have eq := ev.functional a ao _ _ _ _ nz (names F I)
  rw [eq] at wz
  let w' : (stage W.r _ nt).X := ⟨w,tt _ (A.repr (name A.F A.rank (F,I))).property _ wz⟩
  let q := A.repr.symm w'
  have pred : edge A.F A.rank q (name A.F A.rank (F,I)) := by
    apply (A.iso (Core.mem (0 : Fin 2) 1) ![q,name A.F A.rank (F,I)]).mpr
    change W.r (A.repr q).val (A.repr (name A.F A.rank (F,I))).val
    rw [show A.repr q = w' from A.repr.apply_symm_apply _]
    exact wz
  obtain ⟨H,l,qe,wh⟩ := boundedName A.fragment A.rank A.const A.constant pred (V := V') (by
    intro u x h
    obtain ⟨d,y,_,ey,gv⟩ := D.val (show F.val.val = f from rfl) (ExtenderTruth.readVal F u)
    change (value F u).val = y at ey
    rw [A.parent] at h ⊢
    exact tr _ (ey.symm ▸ hf.2 _ _ gv) _ h)
  refine ⟨H.val.val,l.val.val,⟨D.graph (f := H.val) (g := H.val.val) (x := A.B.cut)
    (y := k) rfl cut H.property,?_⟩,?_⟩
  · intro m y gv
    obtain ⟨x,u,hx,hu,h⟩ := D.rev.val (show H.val.val = H.val.val from rfl) gv
    have mx := (H.property.1.1 x).mpr ⟨u,h⟩
    let d := A.B.identify.symm ⟨x,mx⟩
    have de : ExtenderTruth.ground d = x := congrArg Subtype.val (A.B.identify.apply_symm_apply _)
    have read := ExtenderTruth.readVal H d
    rw [de] at read
    have m' := wh d
    rw [(H.property.1.2 _ mx).unique read h,A.parent] at m'
    change u.val = y at hu
    rw [← hu]
    exact m'
  have ew : A.repr (name A.F A.rank (H,l)) = w' := by
    rw [← qe]
    exact A.repr.apply_symm_apply _
  have n := names H l
  rw [ew] at n
  exact n

/-- On fields whose elements lie below the critical rank the changed
edge agrees literally with the supplier's internal image. -/
theorem compareImage (J : Inclusion U W j) (fr : Fragment e.B)
    (ao : W.r a o) (tab : InternalEvaluation.Table W.r ω t o)
    (s : InternalStages.Success W.r ω t a o b (j e.B.κ) (j e.B.support) (j e.E.graph))
    (stageA : ∀ z, InternalIteration.Domain W.r ω t a z ↔ ∃ y, j y = z)
    {r} (hr : TypeRecords.Domain W r) (kr : W.r (j e.B.κ) r)
    (ag : InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r ω t a)
      (InternalIteration.Domain W.r ω t b) r)
    (hk : TypeRecords.Domain U e.B.κ) {x y : N} (small : ∀ z, U.r z x → inV U z e.B.κ)
    (im : Image U e x y) {z} (m : Map W.r ω t b o (j x) z) : j y = z := by
  obtain ⟨A,C,cv,d,rd,cd,root,pred⟩ := supplierPred J.ground fr im
  obtain ⟨V,xv,tr,sub,vr,bound⟩ := smallCut J hk hr kr small cv.1 cv.2.1
  have share {u} (h : inV W u r) :
      (∃ l, j l = u) ↔ InternalIteration.Domain W.r ω t b u :=
    (stageA u).symm.trans (sameRank J.outer ag h)
  have total (f) (h : TypeRecords.Rep U e.B.κ V f) i (hi : U.r i e.B.support) :
      ∃ u, QuotientName W.r ω t a (j f) (j i) u := by
    have v := (repUp J).mp h
    exact (s.realizes.names _ _ ⟨(share (bound _ v)).mp ⟨_,rfl⟩,v.1,(J.mem _ _).mpr hi⟩).exists
  have gr : Raw.Ground U e.B := ⟨e.ambient,e.ground,e.cut,e.id⟩
  obtain ⟨p,link,_,_,ck,cr,_⟩ := Raw.chartLink J.ground gr
  have act := (Raw.graphActs J.ground gr e.E.codes).2
  have rel {f h : N} {i l : e.B.Lg} {u w}
      (hu : QuotientName W.r ω t a (j f) (j i.val) u)
      (hw : QuotientName W.r ω t a (j h) (j l.val) w) :
      W.r w u ↔ seedMem U e h l f i :=
    ((s.realizes.tests _ (codingUp J ck) (codingUp J cr) _ _ _ _ _ _ hw hu).2.trans
      (atomUp J ck _ _ _ _ _)).trans (Raw.seed_iff link act _ _ _ _)
  have lg (i : e.B.Lg) : U.r i.val e.B.support := by rw [← e.ambient]; exact i.property
  have cmp := agreeCollapse (C := C) J ao tab total (by
    intro u ih f hf i hi hcu v hv
    let I : e.B.Lg := ⟨i,by rwa [e.ambient]⟩
    apply setExt J.outer
    intro w
    constructor
    · intro wu
      obtain ⟨q,qu,rfl⟩ := (J.members _ _).mp wu
      obtain ⟨h,hh,l,seed,hcq⟩ := pred V tr sub f hf I u hcu q qu
      obtain ⟨w',hw⟩ := total h hh _ (lg l)
      rw [ih q qu _ hh _ (lg l) hcq _ hw]
      exact (rel (i := I) (l := l) hv hw).mpr seed
    intro wv
    obtain ⟨h,l,hh,hw⟩ := parentPred ao s ((share vr).mp ⟨_,rfl⟩)
      ((InternalRecordTests.tr J _).mp tr) ((repUp J).mp hf) hv wv
    obtain ⟨H,rfl⟩ := (share (bound _ hh)).mpr (s.realizes.legalNames _ _ _ hw).1
    obtain ⟨L,hL,rfl⟩ := (J.members _ _).mp (s.realizes.legalNames _ _ _ hw).2.2
    let L' : e.B.Lg := ⟨L,by rwa [e.ambient]⟩
    have seed := (rel (i := I) (l := L') hv hw).mp wv
    have rep := (repUp J).mpr hh
    have extend {g} (h : TypeRecords.Rep U e.B.κ V g) : TypeRecords.Rep U e.B.κ A g :=
      ⟨h.1,fun m n l => sub _ (h.2 m n l)⟩
    obtain ⟨q,hcq⟩ := (cv.2.2 _ (extend rep) L').1.exists
    have qu := (cv.2.2 _ (extend hf) I).2 u hcu q |>.mpr ⟨_,extend rep,L',seed,hcq⟩
    exact (J.members _ _).mpr ⟨_,qu,ih q qu _ rep _ hL hcq _ hw⟩)
  have dv : TypeRecords.Rep U e.B.κ V d := by
    refine ⟨rd.1,?_⟩
    intro i v h
    have hi := (rd.1.1.1 _).mpr ⟨_,h⟩
    rwa [(rd.1.1.2 i hi).unique h (cd i hi)]
  obtain ⟨u,hu⟩ := total d dv _ (lg ⟨_,e.B.lt⟩)
  have mu : Map W.r ω t b o (j x) u := by
    refine (s.realizes.constants _ _).mpr ⟨_,J.graph rd.1,?_,hu⟩
    intro i hi
    obtain ⟨v,hv,rfl⟩ := (J.members _ _).mp hi
    exact (J.gv _ _ _).mpr (cd _ hv)
  have ext := s.realizes.extended
  exact (cmp y d dv _ (lg ⟨_,e.B.lt⟩) root _ hu).trans
    ((ext.1.total b o (.inr rfl) ext.2.1 _ (((ext.2.2 _ _).mp m).1)).unique mu m)

/-- The direct comparison on set-coded restrictions proves equality of
both field images, so the external Changed diagram is not needed. -/
theorem members : Expected.members.{u} := by
  intro M _ W P A _ c a _ _ _ U F G mem D A' hyp _ _ l m p τ d κ y K B lab e
    old _ _ _ crit _ _ _ _ ik ib low labels _ t o b next _ stable _ _ stages _ active
    r hr lt ag x z mx mz
  let j : Carrier W P c a ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
  have J : Inclusion U W j := ⟨F,G,mem⟩
  have ao := (next a).mpr (.inr rfl)
  have s := stages.active _ _ _ _ _ _ ao next active
  have sa : ∀ v, InternalIteration.Domain W.r P.ω t a v ↔ ∃ u, j u = v := by
    intro v
    rw [← (stable.1 a (.inr rfl)).1]
    exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩
  have Z := D01_09e1.zfc hyp
  have fr : Fragment e.B := (ExtenderTruth.classUltrapower.{u,0} (ub e)
    (by rw [e.ambient]; exact Z) e.E.toShort e.E.graph e.E.codes).1
  have hτ := old.1.2.1
  have sc : InternalStages.Success W.r P.ω t a o b (j e.B.κ) (j e.B.support) (j e.E.graph) := by
    rw [crit]
    exact s
  have cmp {u v : Carrier W P c a} {w : M} (small : ∀ q, U.r q u → inV U q e.B.κ)
      (im : Image U e u v) (mp : Map W.r P.ω t b o (j u) w) : j v = w :=
    compareImage J fr ao stages.table sc sa hr (by rw [crit]; exact lt) ag
      (by rw [crit]; exact hτ) small im mp
  have kx : j K = x := cmp (by rw [crit]; exact fun _ h => ordinalInV F hτ.1 h) ik mx
  have bz : j B = z := cmp (by rw [crit]; exact (ranks U Z _ _ _ old.1).1) ib mz
  obtain ⟨kk,_,v,hv,ht⟩ := low
  obtain rfl := (InternalRecordTests.uniqueLabels F old.1.1).unique hv labels
  rw [← kx,← bz]
  exact ⟨(J.mem _ _).mpr kk,(J.mem _ _).mpr ht⟩

end PC2D1.FND06.InternalOddComparison

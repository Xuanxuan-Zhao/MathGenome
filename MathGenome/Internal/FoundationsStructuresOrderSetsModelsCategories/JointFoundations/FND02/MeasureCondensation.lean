import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureCondensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CollapseMeasure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder
import Batteries.Tactic.OpenPrivate

/-!
Condensation for the hierarchy with a normal measure predicate.

The induction uses a definable counterexample set in the ambient model.
The collapse and the original rank segment are related by a formula-preserving
map. Only local closure properties of those two sets are used. In particular
the finite sequences and computation traces below use the model’s own ω.
-/

universe w
namespace JointFoundations.FND02.Core.Condensation
open Omega Truth Collapse Constructible Canonical OrdinalRec Codes Absolute
open private extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private presentData from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {Y f o U m r n s x y a b i j F G θ : M} {P : Programs} {D : Machine E o}
  {q : Form (Fin 3)}

theorem sectionMember (C : Context D P) (op : Constructible.operation E P true U m n)
    (ne : ¬ voidSet E m) (x : M) :
    E x n ↔ ∃ p, Presents E P true U m x p := by
  refine ⟨fun h => hasPresentation C op ne h,?_⟩
  rintro ⟨⟨c,k,t⟩,h⟩
  obtain ⟨_,s,hs,e,he,g⟩ := ((opNormal C true U m n).mp op).resolve_left (fun z => ne z.1)
  obtain ⟨hc,hk,_⟩ := bounds C h
  obtain ⟨syn,ht,hx⟩ := (presentData C he hs ⟨k,hk⟩ ⟨c,hc⟩ t x).mp h
  exact (g x).mpr ⟨⟨k,hk⟩,⟨c,hc⟩,syn,t,ht,hx⟩

/-- Closure properties used in the induction, separated from satisfaction. -/
structure Hull (E : M → M → Prop) (Y f : M) : Prop where
  graph : graphOn E f Y
  image : equation E (fun t => E t Y) E (graphValue E f)
  mem : ∀ {x y a b}, graphValue E f x a → graphValue E f y b → (E x y ↔ E a b)
  nonempty : ∀ {x a}, graphValue E f x a → ¬ voidSet E x → ¬ voidSet E a
  predecessor : ∀ {i j}, E i Y → nextSet E j i → E j Y
  lim : ∀ {i j}, graphValue E f i j → isOrdSet E i → limitAt E i → limitAt E j
  ord : ∀ {i j}, graphValue E f i j → isOrdSet E i → isOrdSet E j
  closed : ∀ {F i x}, E F Y → E i Y → graphValue E F i x →
    (∀ z, graphValue E F i z → z = x) → E x Y
  earlier : ∀ {F i x}, E F Y → E i Y → E x Y →
    (∃ t, E t i ∧ ∃ v, graphValue E F t v ∧ E x v) →
    ∃ t, E t Y ∧ E t i ∧ ∃ v, graphValue E F t v ∧ E x v
  eval : ∀ {r s x y a b}, graphValue E f r s → graphValue E f x a → graphValue E f y b →
    (graphValue E r x y ↔ graphValue E s a b)
  onImage : ∀ {m n r s}, graphValue E f m n → graphValue E f r s → On E m r → On E n s
  compare : ∀ {r s p t u v}, graphValue E f r s → Maps E f p t → Maps E f u v →
    (Earlier E r p u ↔ Earlier E s t v)

variable (h : Hull E Y f)
include h
omit [Nonempty M] in
theorem Hull.dom (fx : graphValue E f x a) : E x Y :=
  (h.graph.1.1 x).mpr ⟨a,fx⟩

theorem Hull.unique (fx : graphValue E f x a) (gx : graphValue E f x b) : a = b :=
  (h.graph.1.2 x (h.dom fx)).unique fx gx

omit [Nonempty M] in
theorem Hull.zero (fx : graphValue E f x a) (z : voidSet E x) : voidSet E a := by
  intro t ht
  obtain ⟨u,_,hu,_⟩ := (h.image x a fx t).mp ht
  exact z u hu

theorem Hull.next (fx : graphValue E f x a) (fy : graphValue E f y b)
    (g : nextSet E x y) : nextSet E a b := by
  intro t
  rw [h.image y b fy t,h.image x a fx t]
  constructor
  · rintro ⟨u,hu,uy,fu⟩
    rcases (g u).mp uy with ux|rfl
    · exact Or.inl ⟨u,hu,ux,fu⟩
    · exact Or.inr (h.unique fu fx)
  · rintro (⟨u,hu,ux,fu⟩|rfl)
    · exact ⟨u,hu,(g u).mpr (.inl ux),fu⟩
    · exact ⟨x,h.dom fx,(g x).mpr (.inr rfl),fx⟩

theorem Hull.step (C : Context D P) (fm : graphValue E f m n)
    (op : Constructible.operation E P true U m x)
    (op' : Constructible.operation E P true U n a)
    (tr : ¬ voidSet E m → Transfer E P U Y f m r n s)
    (fx : graphValue E f x b) : b = a := by
  apply extSet C.H
  intro t
  rw [h.image x b fx t]
  by_cases z : voidSet E m
  · have g := ((opNormal C true U m x).mp op).resolve_right (fun l => l.1 z)
    have k := ((opNormal C true U n a).mp op').resolve_right (fun l => l.1 (h.zero fm z))
    rw [k.2 t]
    constructor
    · rintro ⟨u,_,hu,fu⟩
      rw [(g.2 u).mp hu] at fu
      exact h.unique fu fm
    · rintro rfl
      exact ⟨m,h.dom fm,(g.2 m).mpr rfl,fm⟩
  rw [sectionMember C op' (h.nonempty fm z)]
  constructor
  · rintro ⟨u,hu,hx,fu⟩
    obtain ⟨p,v,fp,hp⟩ := (tr z).1 u hu (hasPresentation C op z hx)
    exact ⟨v,(((tr z).2.1 p v fp).1 u t fu).1.mp hp.1⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,p,fu,_,hp⟩ := (tr z).2.2 t v hv
    exact ⟨u,h.dom fu,(sectionMember C op z u).mpr ⟨p,hp⟩,fu⟩

omit h in
theorem equalOrders (H : modelsZF E) (hr : On E m r) (hs : On E m s)
    (g : ∀ x, E x m → ∀ y, E y m → (graphValue E r x y ↔ graphValue E s x y)) :
    r = s := by
  have side {r s} (hr : On E m r)
      (g : ∀ x, E x m → ∀ y, E y m → graphValue E r x y → graphValue E s x y) :
      setIncl E r s := by
    intro w hw
    obtain ⟨x,hx,y,hy,k⟩ := hr w hw
    obtain ⟨v,hv,l⟩ := g x hx y hy ⟨w,hw,k⟩
    exact ((pairExists E H x y).unique l k) ▸ hv
  exact extSet H fun w => ⟨side hr (fun x hx y hy => (g x hx y hy).mp) w,
    side hs (fun x hx y hy => (g x hx y hy).mpr) w⟩

theorem Hull.orderStep (C : Context D P) (fm : graphValue E f m n)
    (fr : graphValue E f r s) (fx : graphValue E f x a) (fy : graphValue E f y b)
    {d : M} (op : Constructible.operation E P true U m x)
    (W : Well E m (graphValue E r)) (V : Well E n (graphValue E s))
    (orig : Encode E x (Append E P true U m r) y)
    (dest : Encode E a (Append E P true U n s) d)
    (tr : ¬ voidSet E m → Transfer E P U Y f m r n s) : b = d := by
  apply equalOrders C.H (h.onImage fx fy orig.onSet) dest.onSet
  intro u hu v hv
  obtain ⟨i,hi,ix,fi⟩ := (h.image x a fx u).mp hu
  obtain ⟨j,hj,jx,fj⟩ := (h.image x a fx v).mp hv
  rw [← h.eval fy fi fj,orig.eval C.H ix jx,dest.eval C.H hu hv]
  unfold Canonical.Append
  rw [h.mem fi fm,h.mem fj fm,h.eval fr fi fj]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  by_cases z : voidSet E m
  · exact iff_of_false (fun l => l.1 z) (fun l => l.1 (h.zero fm z))
  obtain ⟨p,t,fp,hp⟩ := (tr z).1 i hi (hasPresentation C op z ix)
  obtain ⟨u',v',fu,hu'⟩ := (tr z).1 j hj (hasPresentation C op z jx)
  have ht := (((tr z).2.1 p t fp).1 i u fi).2.mp hp
  have hv' := (((tr z).2.1 u' v' fu).1 j v fj).2.mp hu'
  rw [newIff C W z hp hu',newIff C V (h.nonempty fm z) ht hv']
  exact h.compare fr fp fu

theorem Hull.unionImage {G' : M → M → Prop} (H : modelsZF E) (hF : E F Y) (fi : graphValue E f i j)
    (fx : graphValue E f x a)
    (src : ∀ t, E t x ↔ ∃ k, E k i ∧ ∃ v, graphValue E F k v ∧ E t v)
    (dest : ∀ t, E t b ↔ ∃ k, E k j ∧ ∃ v, G' k v ∧ E t v)
    (prev : ∀ k, E k Y → E k i → ∀ l, graphValue E f k l →
      ∃ v w, graphValue E F k v ∧ graphValue E f v w ∧ G' l w ∧
      (∀ u, graphValue E F k u → u = v) ∧ ∀ u, G' l u → u = w) : a = b := by
  apply extSet H
  intro t
  rw [h.image x a fx t,dest t]
  constructor
  · rintro ⟨u,uy,ux,fu⟩
    obtain ⟨k,ky,ki,v,hv,uv⟩ := h.earlier hF (h.dom fi) uy ((src u).mp ux)
    obtain ⟨l,fl,_⟩ := h.graph.1.2 k ky
    obtain ⟨v',w,_,fw,hw,uniq,_⟩ := prev k ky ki l fl
    rw [uniq v hv] at uv
    exact ⟨l,(h.mem fl fi).mp ki,w,hw,(h.mem fu fw).mp uv⟩
  · rintro ⟨l,lj,w,hw,tw⟩
    obtain ⟨k,ky,ki,fl⟩ := (h.image i j fi l).mp lj
    obtain ⟨v,w',hv,fw,_,_,uniq⟩ := prev k ky ki l fl
    rw [uniq w hw] at tw
    obtain ⟨u,uy,uv,fu⟩ := (h.image v w' fw t).mp tw
    exact ⟨u,uy,(src u).mpr ⟨k,ki,v,hv,uv⟩,fu⟩

omit h
open Codes.Grid
def Correct (E : M → M → Prop) (P : Programs) (q : Form (Fin 3)) (f U F G i : M) :=
  ∀ j, graphValue E f i j → ∃ m r n s, graphValue E F i m ∧ graphValue E G i r ∧
    graphValue E f m n ∧ graphValue E f r s ∧ level E P false true U j n ∧ At E true U q j s

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u5" x:max => some (some (some (some (some (x)))))

def correctForm {α : Type} (P : Programs) (q : Form (Fin 3)) (f U F G i : α) : Form α :=
  univ ((eval (some f) (some i) v0).imp (exist (exist (exist (exist
    (eval (u5 F) (u5 i) v3 ⊓ (eval (u5 G) (u5 i) v2 ⊓
    (eval (u5 f) v3 v1 ⊓ (eval (u5 f) v2 v0 ⊓
    (levForm P false true (u5 U) v4 v1 ⊓ atForm true q (u5 U) v4 v0))))))))))

theorem correctReal {α : Type} (v : α → M) (f U F G i : α) :
    satisfies E (correctForm P q f U F G i) v ↔ Correct E P q (v f) (v U) (v F) (v G) (v i) := by
  simp only [correctForm,sat_all,sat_imp,sat_ex,sat_inf,sat_eval,levReal,Canonical.atSpec,Option.elim,Correct]

theorem correctInduction (H : modelsZF E) {d : M} (td : Core.transSet E d)
    (step : ∀ i, E i d → (∀ k, E k i → Correct E P q f U F G k) →
      Correct E P q f U F G i) : ∀ i, E i d → Correct E P q f U F G i := by
  obtain ⟨a,ha⟩ := cut H d (fun i => ¬ Correct E P q f U F G i)
    (correctForm P q (some (0 : Fin 4)) (some 1) (some 2) (some 3) none).not
    ![f,U,F,G] (by intro t; unfold JointFoundations.FND02.satisfies; rw [sat_not,correctReal]; rfl)
  intro i hi
  by_contra bad
  obtain ⟨j,hj,minimal⟩ := minimalMember H a ⟨i,(ha i).mpr ⟨hi,bad⟩⟩
  obtain ⟨jd,hj'⟩ := (ha j).mp hj
  apply hj' (step j jd ?_)
  intro k kj
  by_contra hk
  exact minimal k ((ha k).mpr ⟨td j jd k kj,hk⟩) kj

open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def LocalTransfer (E : M → M → Prop) (P : Programs) (U Y f : M) :=
  ∀ {m r n s}, graphValue E f m n → graphValue E f r s → Well E m (graphValue E r) →
    ¬ voidSet E m → Restricted E P U Y m ∧ Transfer E P U Y f m r n s

include h
theorem Hull.inductStages (C : Context D P) (O : Orders E P true U q)
    (localTr : LocalTransfer E P U Y f) (ordθ : isOrdSet E θ)
    (seq : Sequences E P q U θ F G) (fy : E F Y) (gy : E G Y) :
    Result E P q U θ Y f := by
  obtain ⟨d,nd,gF,gG,seq⟩ := seq
  have od (i) (hi : E i d) : isOrdSet E i := by
    rcases (nd i).mp hi with a|rfl
    · exact ordMember ordθ a
    · exact ordθ
  have td : Core.transSet E d := by
    intro i hi t ti
    apply (nd t).mpr
    rcases (nd i).mp hi with a|rfl
    · exact .inl (ordθ.1 i a t ti)
    · exact .inl ti
  have L := hierarchyLaws C false true U
  have main : ∀ i, E i d → Correct E P q f U F G i := by
    apply correctInduction C.H td
    intro i hi ih j fi
    have oi := od i hi
    have oj := h.ord fi oi
    obtain ⟨m,hm,um⟩ := gF.1.2 i hi
    obtain ⟨r,hr,ur⟩ := gG.1.2 i hi
    obtain ⟨n,fm,_⟩ := h.graph.1.2 m (h.closed fy (h.dom fi) hm um)
    obtain ⟨s,fr,_⟩ := h.graph.1.2 r (h.closed gy (h.dom fi) hr ur)
    obtain ⟨a,ha,_⟩ := L.1 j oj
    obtain ⟨b,hb,_⟩ := O.unique j oj
    refine ⟨m,r,n,s,hm,hr,fm,fr,?_⟩
    have ml := ((seq i hi).1 m).mp hm
    have ro := ((seq i hi).2 r).mp hr
    have done (en : n = a) (es : s = b) :
        level E P false true U j n ∧ At E true U q j s := by rw [en,es]; exact ⟨ha,hb⟩
    by_cases z : voidSet E i
    · have zm : voidSet E m := (L.2.1 i m ml).2.2.1 z
      have za : voidSet E a := (L.2.1 j a ha).2.2.1 (h.zero fi z)
      exact done (voidEq C.H (h.zero fm zm) za)
        (voidEq C.H (h.zero fr (O.zero ro z)) (O.zero hb (h.zero fi z)))
    by_cases succ : ∃ k, nextSet E k i
    · obtain ⟨k,nk⟩ := succ
      have ki := (nk k).mpr (.inr rfl)
      obtain ⟨l,fk,_⟩ := h.graph.1.2 k (h.predecessor (h.dom fi) nk)
      obtain ⟨u,v,w,t,hu,hv,fu,fv,hw,ht⟩ := ih k ki l fk
      have kl := seq k (td i hi k ki)
      have ul := (kl.1 u).mp hu
      have vo := (kl.2 v).mp hv
      have nl := h.next fk fi nk
      have op := ((L.2.1 i m ml).2.2.2.1 k u ki ul).2.2 nk
      have op' := ((L.2.1 j a ha).2.2.2.1 l w ((h.mem fk fi).mp ki) hw).2.2 nl
      have W := (allGood C O k (O.ord vo) u v ul vo).2.1
      have V := (allGood C O l (O.ord ht) w t hw ht).2.1
      have tr := fun ne => (localTr fu fv W ne).2
      have en := h.step C fu op op' tr fm
      subst n
      exact done rfl (h.orderStep C fu fv fm fr op W V (O.succ vo ro nk ul ml)
        (O.succ ht hb nl hw ha) tr)
    have li : limitAt E i := ⟨z,succ⟩
    have lj := h.lim fi oi li
    apply done
    · apply h.unionImage (G' := level E P false true U) C.H fy fi fm _
        ((L.2.1 j a ha).2.2.2.2.1 lj)
      · intro k _ ki l fk
        obtain ⟨u,_,w,_,hu,_,fu,_,hw,_⟩ := ih k ki l fk
        exact ⟨u,w,hu,fu,hw,fun _ g => (gF.1.2 k (td i hi k ki)).unique g hu,
          fun _ g => (L.1 l (L.2.1 l w hw).1).unique g hw⟩
      · intro t
        rw [(L.2.1 i m ml).2.2.2.2.1 li t]
        exact exists_congr fun k => and_congr_right fun ki => exists_congr fun u =>
          and_congr_left' (((seq k (td i hi k ki)).1 u).symm)
    · apply h.unionImage (G' := At E true U q) C.H gy fi fr _ (O.lim hb lj)
      · intro k _ ki l fk
        obtain ⟨_,v,_,t,_,hv,_,fv,_,ht⟩ := ih k ki l fk
        exact ⟨v,t,hv,fv,ht,fun _ g => (gG.1.2 k (td i hi k ki)).unique g hv,
          fun _ g => (O.unique l (O.ord ht)).unique g ht⟩
      · intro t
        rw [O.lim ro li t]
        exact exists_congr fun k => and_congr_right fun ki => exists_congr fun u =>
          and_congr_left' (((seq k (td i hi k ki)).2 u).symm)
  intro i iy hi m r ml ro
  have id' := (nd i).mpr hi
  obtain ⟨j,fi,_⟩ := h.graph.1.2 i iy
  obtain ⟨u,v,n,s,hu,hv,fu,fv,hn,hs⟩ := main i id' j fi
  have eu := (gF.1.2 i id').unique hu (((seq i id').1 m).mpr ml)
  have ev := (gG.1.2 i id').unique hv (((seq i id').2 r).mpr ro)
  subst u v
  exact ⟨j,n,s,fi,fu,fv,hn,hs,localTr fu fv (allGood C O i (O.ord ro) m r ml ro).2.1⟩

omit h
variable {A B e R k : M}
abbrev carrier (E : M → M → Prop) (A : M) := {x : M | E x A}
abbrev RelIn (E : M → M → Prop) (A : M) := sub E (carrier E A)

def Elementary (E : M → M → Prop) (A B f : M) [Nonempty (carrier E A)] [Nonempty (carrier E B)] :=
  ∀ {k : ℕ} (p : TupleForm k) (v : Fin k → carrier E A) (u : Fin k → carrier E B),
    (∀ i, graphValue E f (v i).val (u i).val) →
      (satisfies (RelIn E A) p v ↔ satisfies (RelIn E B) p u)

theorem collapseElementary (C : Context D P)
    [Nonempty (carrier E A)] [Nonempty (carrier E B)]
    (ey : ∀ x y, E x Y → E y Y → (graphValue E e x y ↔ E x y))
    (ea : ∀ x y, E x A → E y A → (graphValue E R x y ↔ E x y))
    (el : satisfies E (inclusion P false 0 1 2 3 4 5) ![Y,e,Y,A,R,A])
    (iso : setIso E Y e B f) : Elementary E A B f := by
  classical
  obtain ⟨h,ag⟩ := (elementaryTruth E C.H o C.ho D P C.Lw C.R false Y e Y A R A).mp el
  obtain ⟨_,dom,tot,ran,inj,rel⟩ := iso.2
  let img : carrier E Y → carrier E B := fun x =>
    ⟨(tot x.val x.property).choose,(ran _).mpr ⟨x.val,(tot x.val x.property).choose_spec.1⟩⟩
  have map (x : carrier E Y) : graphValue E f x.val (img x).val :=
    (tot x.val x.property).choose_spec.1
  have bij : Function.Bijective img := by
    constructor
    · intro x y g
      exact Subtype.ext (inj _ _ _ (map x) (g.symm ▸ map y : graphValue E f y.val (img x).val))
    · intro b
      obtain ⟨x,fx⟩ := (ran _).mp b.property
      let t : carrier E Y := ⟨x,dom _ _ fx⟩
      exact ⟨t,Subtype.ext ((tot x t.property).unique (map t) fx)⟩
  let _ := interpret (RelIn E Y)
  let _ := interpret (RelIn E B)
  let g : L.Equiv (carrier E Y) (carrier E B) :=
    { Equiv.ofBijective img bij with
      map_fun' := fun z => nomatch z
      map_rel' := by
        intro n r w
        obtain ⟨rfl⟩ := r
        exact (rel _ _ _ _ (map (w 0)) (map (w 1))).symm.trans
          (ey _ _ (w 0).property (w 1).property) }
  intro l p v u vu
  let w : Fin l → carrier E Y := fun i => ⟨(v i).val,dom _ _ (vu i)⟩
  have eq : g ∘ w = u := by
    funext i
    exact Subtype.ext ((tot _ (w i).property).unique (map (w i)) (vu i))
  obtain ⟨a,ha,hv⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R Y e h.1 l p w).1
  have hu : finiteSeq E A o a := ⟨ha.1,fun i z hz => h.2.2.1 z (ha.2 i z hz)⟩
  have agree := (finiteAgreement C h).mpr ag (D.ops.num (code (tree Fin.val p)))
    ((C.Lw.accept_num false 0 _).mpr
      ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 Fin.val p⟩)) a ha
  have left := standardSat E C.H o C.ho D P C.Lw C.R Y e h.1
    (RelIn E Y) (fun i j => ey _ _ i.property j.property) p Fin.val w a ha hv
  have right := standardSat E C.H o C.ho D P C.Lw C.R A R h.2.1
    (RelIn E A) (fun i j => ea _ _ i.property j.property) p Fin.val v a hu hv
  rw [← eq]
  exact right.symm.trans (agree.symm.trans (left.trans
    (FirstOrder.Language.StrongHomClass.realize_formula g p (v := w)).symm))

open private ordSpec limSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private limitUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
structure Bridge (E : M → M → Prop) (Y A B f : M)
    [Nonempty (carrier E A)] [Nonempty (carrier E B)] : Prop where
  da : Down E (carrier E A)
  db : Down E (carrier E B)
  inc : setIncl E Y A
  gf : graphOn E f Y
  ran : ∀ b, E b B ↔ ∃ x, graphValue E f x b
  el : Elementary E A B f

variable (g : Bridge E Y A B f)
def Bridge.left (fx : graphValue E f x a) : carrier E A :=
  ⟨x,g.inc x ((g.gf.1.1 x).mpr ⟨a,fx⟩)⟩
def Bridge.right (fx : graphValue E f x a) : carrier E B :=
  ⟨a,(g.ran a).mpr ⟨x,fx⟩⟩

include g
omit [Nonempty M] in
theorem Bridge.pull {l : ℕ} (p : Form (Option (Fin l)))
    (v : Fin l → carrier E A) (u : Fin l → carrier E B)
    (vu : ∀ j, graphValue E f (v j).val (u j).val)
    (ex : ∃ t, satisfies (RelIn E A) p (fun j => j.elim t v)) :
    ∃ t : carrier E A, E t.val Y ∧ satisfies (RelIn E A) p (fun j => j.elim t v) := by
  have b := (g.el (exist p) v u vu).mp ((sat_ex ..).mpr ex)
  obtain ⟨t,ht⟩ := (sat_ex ..).mp b
  obtain ⟨x,fx⟩ := (g.ran t.val).mp t.property
  let a := g.left fx
  refine ⟨a,(g.gf.1.1 x).mpr ⟨_,fx⟩,?_⟩
  let w : Fin (l+1) → Option (Fin l) := Fin.cases none some
  let z : Option (Fin l) → Fin (l+1) := fun i => i.elim 0 Fin.succ
  have zw : ∀ i, w (z i) = i := by rintro (_|i) <;> simp [z,w]
  have el := g.el (FirstOrder.Language.Formula.relabel z p)
    (fun i => (w i).elim a v) (fun i => (w i).elim t u)
    (fun i => by cases w i with
                 | none => exact fx
                 | some j => exact vu j)
  let _ := interpret (RelIn E A)
  let _ := interpret (RelIn E B)
  simp only [satisfies,FirstOrder.Language.Formula.realize_relabel,Function.comp_def,zw] at el
  exact el.mpr ht

omit [Nonempty M] in
theorem Bridge.eval (fr : graphValue E f r s) (fx : graphValue E f x a)
    (fy : graphValue E f y b) : graphValue E r x y ↔ graphValue E s a b := by
  have e := g.el (Core.eval (0 : Fin 3) 1 2) ![g.left fr,g.left fx,g.left fy]
    ![g.right fr,g.right fx,g.right fy] (by intro i; fin_cases i; exact fr; exact fx; exact fy)
  rw [sat_eval,sat_eval] at e
  exact (valueIff g.da (g.left fr) (g.left fx) (g.left fy)).symm.trans
    (e.trans (valueIff g.db (g.right fr) (g.right fx) (g.right fy)))

theorem Bridge.ord (H : modelsZF E) (fi : graphValue E f i j) (oi : isOrdSet E i) :
    isOrdSet E j := by
  have e := g.el (ordinal (0 : Fin 1)) (fun _ => g.left fi) (fun _ => g.right fi) (fun _ => fi)
  rw [ordSpec,ordSpec] at e
  exact (ordIff H g.db (g.right fi)).mp (e.mp ((ordIff H g.da (g.left fi)).mpr oi))

theorem Bridge.lim (H : modelsZF E) (fi : graphValue E f i j) (oi : isOrdSet E i)
    (li : limitAt E i) : limitAt E j := by
  have e := g.el (nonzeroLimit (0 : Fin 1)) (fun _ => g.left fi) (fun _ => g.right fi) (fun _ => fi)
  rw [limSpec,limSpec] at e
  apply limitUp g.db (j := g.right fi)
  apply And.right (a := isOrdSet (RelIn E B) (g.right fi))
  exact e.mp ⟨(ordIff H g.da (g.left fi)).mpr oi,fun z => li.1 (voidUp g.da z),
    fun ⟨t,h⟩ => li.2 ⟨t.val,nextUp g.da h⟩⟩

omit [Nonempty M] in
theorem Bridge.nonempty (fi : graphValue E f i j) (ne : ¬ voidSet E i) : ¬ voidSet E j := by
  have e := g.el (empty (0 : Fin 1)) (fun _ => g.left fi) (fun _ => g.right fi) (fun _ => fi)
  rw [sat_empty,sat_empty] at e
  exact fun z => ne (voidUp g.da (z := g.left fi) (e.mpr (fun t => z t.val)))

omit [Nonempty M] in
theorem Bridge.onImage (fm : graphValue E f m n) (fr : graphValue E f r s)
    (onM : On E m r) : On E n s := by
  have e := g.el (relationOn (0 : Fin 2) 1) ![g.left fm,g.left fr]
    ![g.right fm,g.right fr] (by intro i; fin_cases i; exact fm; exact fr)
  rw [onSpec,onSpec] at e
  have h : On (RelIn E A) (g.left fm) (g.left fr) := by
    intro w hw
    obtain ⟨x,hx,y,hy,k⟩ := onM w.val hw
    exact ⟨⟨x,g.da _ _ hx (g.left fm).property⟩,hx,⟨y,g.da _ _ hy (g.left fm).property⟩,hy,
      pairDown g.da k⟩
  intro w hw
  obtain ⟨x,hx,y,hy,k⟩ := e.mp h ⟨w,g.db _ _ hw (g.right fr).property⟩ hw
  exact ⟨x.val,hx,y.val,hy,pairUp g.db k⟩

omit [Nonempty M] in
theorem Bridge.compare (fr : graphValue E f r s) {p t u v : Presentation M}
    (fp : Maps E f p t) (fu : Maps E f u v) : Earlier E r p u ↔ Earlier E s t v := by
  obtain ⟨fc,fk,ft⟩ := fp
  obtain ⟨fd,fi,fv⟩ := fu
  have e := g.el (earlierForm (0 : Fin 7) 1 2 3 4 5 6)
    ![g.left fr,g.left fc,g.left fk,g.left ft,g.left fd,g.left fi,g.left fv]
    ![g.right fr,g.right fc,g.right fk,g.right ft,g.right fd,g.right fi,g.right fv]
    (by intro l; fin_cases l; exact fr; exact fc; exact fk; exact ft; exact fd; exact fi; exact fv)
  rw [earlierSpec,earlierSpec] at e
  exact (earlierIff g.da (g.left fr) ⟨g.left fc,g.left fk,g.left ft⟩
    ⟨g.left fd,g.left fi,g.left fv⟩).symm.trans (e.trans
      (earlierIff g.db (g.right fr) ⟨g.right fc,g.right fk,g.right ft⟩
        ⟨g.right fd,g.right fi,g.right fv⟩))

theorem Bridge.predecessor (H : modelsZF E) (iy : E i Y) (nxt : nextSet E j i) : E j Y := by
  obtain ⟨b,fi,_⟩ := g.gf.1.2 i iy
  let t : carrier E A := ⟨j,g.da _ _ ((nxt j).mpr (.inr rfl)) (g.inc i iy)⟩
  obtain ⟨w,wy,hw⟩ := g.pull (Core.successor none (some (0 : Fin 1)))
    (fun _ => g.left fi) (fun _ => g.right fi) (fun _ => fi)
    ⟨t,(Compiler.sat_succ ..).mpr fun x =>
      (nxt x.val).trans (or_congr Iff.rfl (show x.val = t.val ↔ x = t from Subtype.val_inj))⟩
  have n : nextSet E w.val i := nextUp g.da (i := w) (j := g.left fi)
    ((Compiler.sat_succ ..).mp hw)
  have h := (n j).mp ((nxt j).mpr (.inr rfl))
  rcases h with h|h
  · rcases (nxt w.val).mp ((n w.val).mpr (.inr rfl)) with h'|h'
    · obtain ⟨p,hp⟩ := two H j w.val
      obtain ⟨x,hx,hm⟩ := minimalMember H p ⟨j,(hp j).mpr (.inl rfl)⟩
      rcases (hp x).mp hx with rfl|rfl
      · exact (hm _ ((hp _).mpr (.inr rfl)) h').elim
      · exact (hm _ ((hp _).mpr (.inl rfl)) h).elim
    · exact h' ▸ wy
  · exact h.symm ▸ wy

theorem Bridge.closed (fy : E F Y) (iy : E i Y) (hx : graphValue E F i x)
    (uniq : ∀ z, graphValue E F i z → z = x) : E x Y := by
  obtain ⟨b,fi,_⟩ := g.gf.1.2 i iy
  obtain ⟨a,ff,_⟩ := g.gf.1.2 F fy
  let t : carrier E A := ⟨x,(valueMem g.da (f := g.left ff) hx).2⟩
  obtain ⟨w,wy,hw⟩ := g.pull (Core.eval (some (0 : Fin 2)) (some 1) none)
    ![g.left ff,g.left fi] ![g.right ff,g.right fi] (by intro l; fin_cases l; exact ff; exact fi)
    ⟨t,(sat_eval ..).mpr ((valueIff g.da (g.left ff) (g.left fi) t).mpr hx)⟩
  have h := uniq w.val ((valueIff g.da (g.left ff) (g.left fi) w).mp ((sat_eval ..).mp hw))
  exact h ▸ wy

theorem Bridge.earlier (fy : E F Y) (iy : E i Y) (xy : E x Y)
    (ex : ∃ t, E t i ∧ ∃ v, graphValue E F t v ∧ E x v) :
    ∃ t, E t Y ∧ E t i ∧ ∃ v, graphValue E F t v ∧ E x v := by
  obtain ⟨b,fi,_⟩ := g.gf.1.2 i iy
  obtain ⟨a,ff,_⟩ := g.gf.1.2 F fy
  obtain ⟨c,fx,_⟩ := g.gf.1.2 x xy
  obtain ⟨t,ti,v,hv,xv⟩ := ex
  let t' : carrier E A := ⟨t,g.da _ _ ti (g.inc i iy)⟩
  let v' : carrier E A := ⟨v,(valueMem g.da (f := g.left ff) hv).2⟩
  obtain ⟨w,wy,hw⟩ := g.pull (mem none (some (1 : Fin 3)) ⊓ exist
    (Core.eval (some (some 0)) (some none) none ⊓ mem (some (some 2)) none))
    ![g.left ff,g.left fi,g.left fx] ![g.right ff,g.right fi,g.right fx]
    (by intro l; fin_cases l; exact ff; exact fi; exact fx)
    ⟨t',by
      simp only [sat_inf,memClause,sat_ex,sat_eval,Option.elim]
      exact ⟨ti,v',(valueIff g.da (g.left ff) t' v').mpr hv,xv⟩⟩
  simp only [sat_inf,memClause,sat_ex,sat_eval,Option.elim] at hw
  obtain ⟨wi,u,hu,xu⟩ := hw
  exact ⟨w.val,wy,wi,u.val,(valueIff g.da (g.left ff) w u).mp hu,xu⟩

theorem Bridge.hull (H : modelsZF E)
    (eqn : equation E (fun x => E x Y) E (graphValue E f))
    (mem : ∀ {x y a b}, graphValue E f x a → graphValue E f y b → (E x y ↔ E a b)) :
    Hull E Y f :=
  ⟨g.gf,eqn,mem,g.nonempty,g.predecessor H,g.lim H,g.ord H,g.closed,g.earlier,
    g.eval,g.onImage,fun fr fp fu => g.compare fr fp fu⟩
end

open private Edges edgesEx edgesSpec SliceFor sliceEx Pad exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private app4 from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder

namespace Normalized
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
variable {α : Type}

def dataForm (P : Programs) (u m w z e a r : α) :=
  omegaForm w ⊓ (empty z ⊓ (membershipEdges m e ⊓
    (slice u m a ⊓ FirstOrder.Language.Formula.relabel ![w,z,m,e,a,r] (fullForm P true 0 1 2 3 4 5))))

def Data (E : M → M → Prop) (P : Programs) (u m w z e a r : M) :=
  leastInductive E w ∧ voidSet E z ∧ Edges E m e ∧ SliceFor E true u m a ∧
    satisfies E (fullForm P true 0 1 2 3 4 5) ![w,z,m,e,a,r]

theorem dataReal (v : α → M) (u m w z e a r : α) :
    satisfies E (dataForm P u m w z e a r) v ↔
      Data E P (v u) (v m) (v w) (v z) (v e) (v a) (v r) := by
  -- fullForm will be applied with a fixed six-slot layout.
  unfold dataForm
  simp only [sat_inf,omegaReal,sat_empty,edgesSpec,slice,exactSpec,memClause,Option.elim,
    Data,SliceFor,ite_true]
  let _ := interpret E
  simp only [satisfies,FirstOrder.Language.Formula.realize_relabel]
  rw [show v ∘ ![w,z,m,e,a,r] = ![v w,v z,v m,v e,v a,v r] by funext j; fin_cases j <;> rfl]

def hits (w z m r k c t x : α) :=
  exist (padForm (u1 w) (u1 z) (u1 m) (u1 k) (u1 t) (u1 x) v0 ⊓
    holds (u1 r) (u1 c) v0 (u1 z))

def Hit (E : M → M → Prop) (w z m r k c t x : M) :=
  ∃ s, Pad E w z m k t x s ∧ Holds E r c s z

theorem hitsReal (v : α → M) (w z m r k c t x : α) :
    satisfies E (hits w z m r k c t x) v ↔ Hit E (v w) (v z) (v m) (v r) (v k) (v c) (v t) (v x) := by
  simp only [hits,sat_ex,sat_inf,padReal,satHolds,Option.elim,Hit]

def presentation (E : M → M → Prop) (P : Programs) (u m x : M) (p : Presentation M) :=
  ∃ w z e a r, Data E P u m w z e a r ∧
    satisfies E (sectionSyntax P true 0 1 2 3) ![w,z,p.arity,p.code] ∧
    finiteSeq E m p.arity p.tuple ∧
    ∀ y, E y x ↔ E y m ∧ Hit E w z m r p.arity p.code p.tuple y

def present (P : Programs) (u m x c k t : α) :=
  exist (exist (exist (exist (exist (
    dataForm P (u5 u) (u5 m) v4 v3 v2 v1 v0 ⊓
    (FirstOrder.Language.Formula.relabel ![v4,v3,u5 k,u5 c] (sectionSyntax P true 0 1 2 3) ⊓
    (seqForm (u5 m) (u5 k) (u5 t) ⊓ exactSet (mem v0 (u1 (u5 m)) ⊓
      hits (u1 v4) (u1 v3) (u1 (u5 m)) v1 (u1 (u5 k)) (u1 (u5 c)) (u1 (u5 t)) v0)
        (u5 x))))))))

theorem presentReal (v : α → M) (u m x c k t : α) :
    satisfies E (present P u m x c k t) v ↔
    presentation E P (v u) (v m) (v x) ⟨v c,v k,v t⟩ := by
  simp only [present,sat_ex,sat_inf,dataReal,app4,seqSpec,exactSpec,memClause,hitsReal,
    Option.elim,presentation]

def least (E : M → M → Prop) (P : Programs) (u m r x : M) (p : Presentation M) :=
  presentation E P u m x p ∧ ∀ q, presentation E P u m x q → ¬ Earlier E r q p

def minimal (P : Programs) (u m r x c k t : α) :=
  present P u m x c k t ⊓ univ (univ (univ
    ((present P (u3 u) (u3 m) (u3 x) v2 v1 v0).imp
      (earlierForm (u3 r) v2 v1 v0 (u3 c) (u3 k) (u3 t)).not)))

theorem minimalReal (v : α → M) (u m r x c k t : α) :
    satisfies E (minimal P u m r x c k t) v ↔
    least E P (v u) (v m) (v r) (v x) ⟨v c,v k,v t⟩ := by
  simp only [minimal,sat_inf,presentReal,sat_all,sat_imp,sat_not,earlierSpec,Option.elim,least]
  exact and_congr_right' ⟨fun h q => h q.code q.arity q.tuple,fun h _ _ _ => h _⟩
end Normalized

/-- Absoluteness of the presentation predicate and closure under its inputs and outputs.
The predicate parameter may be replaced by a slice. -/
structure Adequate (E : M → M → Prop) (P : Programs) (A U : M)
    [Nonempty (carrier E A)] (u : carrier E A) : Prop where
  down : Down E (carrier E A)
  real : ∀ (m x : carrier E A) (p : Presentation (carrier E A)), ¬ voidSet E m.val →
    (Normalized.presentation (RelIn E A) P u m x p ↔ Presents E P true U m.val x.val (liftPres p))
  inputs : ∀ (m : carrier E A) (x : M) p, Presents E P true U m.val x p →
    E p.code A ∧ E p.arity A ∧ E p.tuple A
  output : ∀ (m : carrier E A) (x : M) p, ¬ voidSet E m.val →
    Presents E P true U m.val x (liftPres (S := carrier E A) p) → E x A

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  {u : carrier E A} {v : carrier E B}

theorem Adequate.least (d : Adequate E P A U u) (m r x : carrier E A)
    (p : Presentation (carrier E A)) (ne : ¬ voidSet E m.val) :
    Normalized.least (RelIn E A) P u m r x p ↔ Least E P true U m.val r.val x.val (liftPres p) := by
  refine and_congr (d.real m x p ne) ⟨?_,?_⟩
  · intro h t ht lt
    obtain ⟨hc,hk,ht'⟩ := d.inputs m x.val t ht
    let q : Presentation (carrier E A) := ⟨⟨_,hc⟩,⟨_,hk⟩,⟨_,ht'⟩⟩
    exact h q ((d.real m x q ne).mpr ht) ((earlierIff d.down r q p).mpr lt)
  · exact fun h q hq l => h _ ((d.real m x q ne).mp hq) ((earlierIff d.down r q p).mp l)

variable (g : Bridge E Y A B f) (da : Adequate E P A U u) (db : Adequate E P B U v)
  (uv : graphValue E f u.val v.val)
include g da db uv

theorem Bridge.preserves (fm : graphValue E f m n) (fr : graphValue E f r s)
    (ne : ¬ voidSet E m) {p t : Presentation M} (fp : Maps E f p t)
    (fx : graphValue E f x y) :
    (Presents E P true U m x p ↔ Presents E P true U n y t) ∧
    (Least E P true U m r x p ↔ Least E P true U n s y t) := by
  obtain ⟨fc,fk,ft⟩ := fp
  let a : Presentation (carrier E A) := ⟨g.left fc,g.left fk,g.left ft⟩
  let b : Presentation (carrier E B) := ⟨g.right fc,g.right fk,g.right ft⟩
  have ne' := g.nonempty fm ne
  constructor
  · have e := g.el (Normalized.present P (0 : Fin 6) 1 2 3 4 5)
      ![u,g.left fm,g.left fx,g.left fc,g.left fk,g.left ft]
      ![v,g.right fm,g.right fx,g.right fc,g.right fk,g.right ft]
      (by intro l; fin_cases l; exact uv; exact fm; exact fx; exact fc; exact fk; exact ft)
    rw [Normalized.presentReal,Normalized.presentReal] at e
    exact (da.real (g.left fm) (g.left fx) a ne).symm.trans
      (e.trans (db.real (g.right fm) (g.right fx) b ne'))
  · have e := g.el (Normalized.minimal P (0 : Fin 7) 1 2 3 4 5 6)
      ![u,g.left fm,g.left fr,g.left fx,g.left fc,g.left fk,g.left ft]
      ![v,g.right fm,g.right fr,g.right fx,g.right fc,g.right fk,g.right ft]
      (by intro l; fin_cases l; exact uv; exact fm; exact fr; exact fx; exact fc; exact fk; exact ft)
    rw [Normalized.minimalReal,Normalized.minimalReal] at e
    exact (da.least (g.left fm) (g.left fr) (g.left fx) a ne).symm.trans
      (e.trans (db.least (g.right fm) (g.right fr) (g.right fx) b ne'))

theorem Bridge.transfer (C : Context D P) (fm : graphValue E f m n) (fr : graphValue E f r s)
    (W : Well E m (graphValue E r)) (ne : ¬ voidSet E m) : Transfer E P U Y f m r n s := by
  have ne' := g.nonempty fm ne
  have pre (x : M) (hx : E x B) : ∃ y, graphValue E f y x := (g.ran x).mp hx
  refine ⟨?_,fun p t fp => ⟨fun x y fx => g.preserves da db uv fm fr ne fp fx,?_⟩,?_⟩
  · intro x xy pres
    obtain ⟨y,fx,_⟩ := g.gf.1.2 x xy
    obtain ⟨l,hl,_⟩ := operationExists C true U m
    obtain ⟨p,hp,_⟩ := leastExists C W hl ne ((sectionMember C hl ne x).mpr pres)
    obtain ⟨hc,hk,ht⟩ := da.inputs (g.left fm) x p hp.1
    let a : Presentation (carrier E A) := ⟨⟨_,hc⟩,⟨_,hk⟩,⟨_,ht⟩⟩
    have e := g.el (exist (exist (exist (Normalized.minimal P
        (some (some (some (0 : Fin 4)))) (some (some (some 1))) (some (some (some 2)))
        (some (some (some 3))) v2 v1 v0))))
      ![u,g.left fm,g.left fr,g.left fx] ![v,g.right fm,g.right fr,g.right fx]
      (by intro l; fin_cases l; exact uv; exact fm; exact fr; exact fx)
    simp only [sat_ex,Normalized.minimalReal,Option.elim] at e
    obtain ⟨c,k,t,lt⟩ := e.mp ⟨a.code,a.arity,a.tuple,
      (da.least (g.left fm) (g.left fr) (g.left fx) a ne).mpr hp⟩
    have l' := (db.least (g.right fm) (g.right fr) (g.right fx) ⟨c,k,t⟩ ne').mp lt
    obtain ⟨c',fc⟩ := pre c.val c.property
    obtain ⟨k',fk⟩ := pre k.val k.property
    obtain ⟨t',ft⟩ := pre t.val t.property
    have fp : Maps E f ⟨c',k',t'⟩ (liftPres ⟨c,k,t⟩) := ⟨fc,fk,ft⟩
    exact ⟨_,_,fp,(g.preserves da db uv fm fr ne fp fx).2.mpr l'⟩
  · intro x hx
    obtain ⟨fc,fk,ft⟩ := fp
    let a : Presentation (carrier E A) := ⟨g.left fc,g.left fk,g.left ft⟩
    let x' : carrier E A := ⟨x,da.output (g.left fm) x a ne hx⟩
    obtain ⟨w,wy,hw⟩ := g.pull (Normalized.present P (some (0 : Fin 5)) (some 1) none
      (some 2) (some 3) (some 4))
      ![u,g.left fm,g.left fc,g.left fk,g.left ft] ![v,g.right fm,g.right fc,g.right fk,g.right ft]
      (by intro l; fin_cases l; exact uv; exact fm; exact fc; exact fk; exact ft)
      ⟨x', (Normalized.presentReal ..).mpr ((da.real (g.left fm) x' a ne).mpr hx)⟩
    have h := (da.real (g.left fm) w a ne).mp ((Normalized.presentReal ..).mp hw)
    exact (presentsUnique C h hx) ▸ wy
  · intro y t ht
    obtain ⟨hc,hk,hu⟩ := db.inputs (g.right fm) y t ht
    let b : Presentation (carrier E B) := ⟨⟨_,hc⟩,⟨_,hk⟩,⟨_,hu⟩⟩
    obtain ⟨x,fx⟩ := pre y (db.output (g.right fm) y b ne' ht)
    obtain ⟨c,fc⟩ := pre _ hc
    obtain ⟨k,fk⟩ := pre _ hk
    obtain ⟨z,fz⟩ := pre _ hu
    have fp : Maps E f ⟨c,k,z⟩ t := ⟨fc,fk,fz⟩
    exact ⟨x,_,fx,fp,(g.preserves da db uv fm fr ne fp fx).1.mpr ht⟩
end

/-- The local absoluteness statements are independent of the stage sequences. -/
def RankCase (E : M → M → Prop) (k Θ A : M) :=
  uncountableInitialOrdinal E k ∧ E k Θ ∧
  satisfies E (regularCardinal ()) (fun _ => Θ) ∧ ∃ R V, hierarchy E R V ∧ V Θ A

def AdequacyClaim (E : M → M → Prop) (P : Programs) :=
  ∀ {k Θ A B Y f U u : M} [Nonempty (carrier E A)] [Nonempty (carrier E B)],
    RankCase E k Θ A → ∀ g : Bridge E Y A B f, graphValue E f k k →
    ∀ (fu : graphValue E f U u), (∀ x, E x u ↔ E x U ∧ E x B) →
    Adequate E P A U (g.left fu) ∧ Adequate E P B U (g.right fu)

def RestrictionClaim (E : M → M → Prop) (P : Programs) :=
  ∀ {k Θ A B Y f U u : M} [Nonempty (carrier E A)] [Nonempty (carrier E B)],
    RankCase E k Θ A → Bridge E Y A B f → graphValue E f k k →
    graphValue E f U u → (∀ x, E x u ↔ E x U ∧ E x B) →
    ∀ m, E m Y → ¬ voidSet E m → Restricted E P U Y m

theorem assertionOf (C : Context D P) (O : ∀ U, Orders E P true U q)
    (ac : satisfies E choiceAx default)
    (adequate : AdequacyClaim E P) (restrict : RestrictionClaim E P) :
    Assertion E P q := by
  intro k U θ Θ A Y e a F G normal ord _ kt reg rank seq ky uy _ fy gy ey ea el large
  have rc : RankCase E k Θ A := ⟨normal.1,kt,reg,rank⟩
  obtain ⟨R,V,hV,va⟩ := rank
  have tr := (hV.2.2.2.1 Θ A va).1
  obtain ⟨_,_,B,f,iso,eqn,fk,⟨u,fu,hu⟩,_⟩ :=
    collapseMeasure E C.H ac o C.ho D P C.Lw C.R k U Y e A a normal tr ky uy ey ea el large
  have inc := ((elementaryTruth E C.H o C.ho D P C.Lw C.R false Y e Y A a A).mp el).1.2.2.1
  obtain ⟨trans,dom,_,ran,_,rel⟩ := iso.2
  let _ : Nonempty (carrier E A) := ⟨⟨k,inc k ky⟩⟩
  let _ : Nonempty (carrier E B) := ⟨⟨k,(ran k).mpr ⟨k,fk⟩⟩⟩
  have g : Bridge E Y A B f := ⟨fun x y xy hy => tr y hy x xy,fun x y xy hy => trans y hy x xy,
    inc,iso.1,ran,collapseElementary C ey ea el iso⟩
  have eq' : equation E (fun t => E t Y) E (graphValue E f) := by
    intro x b fx y
    rw [eqn x b fx y]
    exact exists_congr fun t => and_congr_right fun ht =>
      and_congr_left' (ey t x ht (dom x b fx))
  have h := g.hull C.H eq' (fun {x y a b} fx fy =>
    (ey x y (dom x a fx) (dom y b fy)).symm.trans (rel x y a b fx fy))
  obtain ⟨da,db⟩ := adequate rc g fk fu hu
  refine ⟨B,f,iso,eqn,h.inductStages C (O U) ?_ ord seq fy gy⟩
  intro m r n s fm fr W ne
  exact ⟨restrict rc g fk fu hu m (h.dom fm) ne,g.transfer da db fu C fm fr W ne⟩

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

structure ClosedRank (E : M → M → Prop) (A : M) : Prop where
  down : Down E (carrier E A)
  bound : ∀ x y, E x A → E y A → ∃ v, E v A ∧ Core.transSet E v ∧ E x v ∧ E y v
  powers : ∀ x, E x A → ∃ p, E p A ∧ ∀ t, E t p ↔ setIncl E t x

variable {Θ : M}
theorem RankCase.closed (H : modelsZF E) (rc : RankCase E k Θ A) : ClosedRank E A := by
  obtain ⟨hk,kt,reg,R,V,hV,va⟩ := rc
  have init := ((cofinalRealize E (fun _ => Θ) () ()).2.2.mp reg).1
  have it := (sizeRealize E (fun _ => Θ) () ()).2.2.1.mp ((sat_inf ..).mp init).1
  have ot := it.1
  obtain ⟨w,hw,wk⟩ := hk.2
  have wo : leastInductive E w := (omegaReal (fun _ => w) ()).mp hw
  have lt := infiniteInitialLimit E H Θ w it wo (ot.1 w (ot.1 k kt w wk))
  have lim := (hV.2.2.2.1 Θ A va).2.2.2.1 lt
  have up {i v} (hi : E i Θ) (hv : V i v) :
      ∃ j u, E j Θ ∧ V j u ∧ ∀ t, E t u ↔ setIncl E t v := by
    obtain ⟨j,oj,nj⟩ := successorOrd H (ordMember ot hi)
    have ji : E j Θ := (ordinalSegments E H Θ j ot).1.mpr
      ⟨fun t ht => ((nj t).mp ht).elim (ot.1 i hi t) (fun e => e.symm ▸ hi),
        fun e => lt.2 ⟨i,e ▸ nj⟩,fun x hx y _ => oj.1 x hx y⟩
    obtain ⟨u,hu,_⟩ := hV.2.2.1 j oj
    exact ⟨j,u,ji,hu,(hV.2.2.2.1 i v hv).2.2.1 j u hu nj⟩
  have inside {i v} (hi : E i Θ) (hv : V i v) : E v A := by
    obtain ⟨j,u,hj,hu,g⟩ := up hi hv
    exact (lim v).mpr ⟨j,hj,u,hu,(g v).mpr fun _ => id⟩
  refine ⟨fun x y xy ya => (hV.2.2.2.1 Θ A va).1 y ya x xy,?_,?_⟩
  · intro x y hx hy
    obtain ⟨i,hi,v,hv,xv⟩ := (lim x).mp hx
    obtain ⟨j,hj,u,hu,yu⟩ := (lim y).mp hy
    rcases ot.2.2.2.1 i hi j hj with rfl|l|l
    · have e := (hV.2.2.1 i (ordMember ot hi)).unique hv hu
      exact ⟨u,inside hj hu,(hV.2.2.2.1 _ _ hu).1,e ▸ xv,yu⟩
    · exact ⟨u,inside hj hu,(hV.2.2.2.1 _ _ hu).1,(hV.2.2.2.1 i v hv).2.2.2.2.1 j u hu l x xv,yu⟩
    · exact ⟨v,inside hi hv,(hV.2.2.2.1 _ _ hv).1,xv,(hV.2.2.2.1 j u hu).2.2.2.2.1 i v hv l y yu⟩
  · intro x hx
    obtain ⟨i,hi,v,hv,xv⟩ := (lim x).mp hx
    obtain ⟨j,u,hj,hu,g⟩ := up hi hv
    obtain ⟨l,t,hl,ht,p⟩ := up hj hu
    obtain ⟨b,hb⟩ := power H x
    refine ⟨b,(lim b).mpr ⟨l,hl,t,ht,(p b).mpr ?_⟩,hb⟩
    intro y hy
    exact (g y).mpr fun z hz => (hV.2.2.2.1 i v hv).1 x xv z ((hb y).mp hy z hz)

variable (d : ClosedRank E A)
include d
omit [Nonempty M] in
theorem ClosedRank.subset (hx : E x A) (sub : setIncl E y x) : E y A := by
  obtain ⟨p,hp,g⟩ := d.powers x hx
  exact d.down y p ((g y).mpr sub) hp

theorem ClosedRank.pair (hx : E x A) (hy : E y A) (hz : twoSet E x y a) : E a A := by
  obtain ⟨v,hv,_,xv,yv⟩ := d.bound x y hx hy
  apply d.subset hv
  intro t ht
  rcases (hz t).mp ht with rfl|rfl
  · exact xv
  · exact yv

theorem ClosedRank.product (hx : E x A) (hy : E y A)
    (hz : isProduct E x y a) : E a A := by
  obtain ⟨r,hr,tr,xr,yr⟩ := d.bound x y hx hy
  have ix := tr x xr
  have jy := tr y yr
  obtain ⟨t,ht,b⟩ := d.powers r hr
  obtain ⟨s,hs,c⟩ := d.powers t ht
  apply d.subset hs
  intro z h
  obtain ⟨i,hi,j,hj,m,hm,n,hn,hz⟩ := (hz z).mp h
  apply (c z).mpr
  intro a ha
  apply (b a).mpr
  intro e he
  rcases (hz a).mp ha with rfl|rfl
  · rcases (hm e).mp he with rfl|rfl <;> exact ix _ hi
  · rcases (hn e).mp he with rfl|rfl
    · exact ix _ hi
    · exact jy _ hj

theorem ClosedRank.seqSpace (H : modelsZF E) (ho : E o A) (hm : E m A) :
    ∃ p, E p A ∧ ∀ i, setIncl E i o → ∀ t, finiteSeq E m i t → E t p := by
  obtain ⟨v,hv,_⟩ := existsProduct E H o m
  obtain ⟨p,hp,g⟩ := d.powers v (d.product ho hm hv)
  refine ⟨p,hp,fun i sub t h => (g t).mpr ?_⟩
  intro z hz
  obtain ⟨x,hx,y,k⟩ := h.1.2 z hz
  exact (hv z).mpr ⟨x,sub x hx,y,h.2 x y ⟨z,hz,k⟩,k⟩

theorem ClosedRank.sequence (H : modelsZF E) (ho : E o A) (hm : E m A)
    (ht : finiteSeq E m o x) : E x A := by
  obtain ⟨p,hp,g⟩ := d.seqSpace H ho hm
  exact d.down _ _ (g o (fun _ => id) x ht) hp

theorem ClosedRank.truthTable (H : modelsZF E) (ho : leastInductive E o)
    (oa : E o A) (ma : E m A) {b : Bool} (hr : Graph D b m e a r) : E r A := by
  obtain ⟨p,hp,g⟩ := d.seqSpace H oa ma
  obtain ⟨v,hv,_⟩ := existsProduct E H p p
  obtain ⟨w,hw,_⟩ := existsProduct E H o v
  apply d.subset (d.product oa (d.product hp hp hv) hw)
  intro t ht
  obtain ⟨n,c,_,_,s,h,⟨z,k,l⟩,hs,hh,_⟩ := (hr t).mp ht
  exact (hw t).mpr ⟨c.val,c.property,z,(hv z).mpr ⟨s,g o (fun _ => id) s hs,h,
    g n.val ((omegaOrder E H o ho).1 n.val n.property) h hh,k⟩,l⟩

theorem ClosedRank.pairing [Nonempty (carrier E A)] (H : modelsZF E) :
    satisfies (RelIn E A) pairingAx default := by
  apply (pairingSemantics _).mpr
  intro x y
  obtain ⟨a,ha⟩ := two H x.val y.val
  exact ⟨⟨a,d.pair x.property y.property ha⟩,fun t =>
    (ha t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩

omit d [Nonempty M] in
theorem omegaDown {S : Set M} (down : Down E S) {w : S} (hw : leastInductive E w.val) :
    leastInductive (sub E S) w := by
  obtain ⟨z,hz,ez⟩ := hw.1.1
  refine ⟨⟨⟨⟨z,down _ _ hz w.property⟩,hz,fun x => ez x.val⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,nj⟩ := hw.1.2 i.val hi
    exact ⟨⟨j,down _ _ hj w.property⟩,hj,fun t =>
      (nj t.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩
  · rintro b ⟨⟨t,ht,et⟩,step⟩ x hx
    apply hw.2 b.val _ x.val hx
    refine ⟨⟨t.val,ht,voidUp down et⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,nj⟩ := step ⟨i,down _ _ hi b.property⟩ hi
    exact ⟨j.val,hj,nextUp down nj⟩

theorem ClosedRank.basic [Nonempty (carrier E A)] (H : modelsZF E)
    (ho : leastInductive E o) (oa : E o A) : satisfies (RelIn E A) basics default := by
  let w : carrier E A := ⟨o,oa⟩
  have tr := (omegaOrder E H o ho).1
  refine basicsSpec.mpr ⟨w,⟨omegaDown d.down ho,?_⟩,?_⟩
  · intro n hn
    rcases ((omegaOrder E H o ho).2 n.val hn).2.2.1 with z|⟨i,hi,ni⟩
    · exact .inl fun t => z t.val
    · let j : carrier E A := ⟨i,d.down _ _ hi oa⟩
      exact .inr ⟨j,hi,fun x => (ni x.val).trans (or_congr Iff.rfl
        (show x.val = j.val ↔ x = j from Subtype.val_inj))⟩
  intro m
  obtain ⟨p,hp,g⟩ := d.seqSpace H oa m.property
  obtain ⟨⟨b,hb,_⟩,l⟩ := finiteSequences E H o ho m.val
  have ba : E b A := d.subset hp (fun t ht => by
    obtain ⟨i,hi,h⟩ := (hb t).mp ht
    exact g i (tr i hi) t h)
  constructor
  · refine ⟨⟨b,ba⟩,fun t => ?_⟩
    change E t.val b ↔ _
    rw [hb]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,d.down _ _ hi oa⟩,hi,(finiteIff d.down _ _ _).mpr h⟩,
      fun ⟨i,hi,h⟩ => ⟨i.val,hi,(finiteIff d.down _ _ _).mp h⟩⟩
  intro i hi
  obtain ⟨⟨t,ht,_⟩,append⟩ := l i.val hi
  have ta := d.subset hp (fun z hz => g i.val (tr _ hi) z ((ht z).mp hz))
  refine ⟨⟨⟨t,ta⟩,fun z => (ht z.val).trans (finiteIff d.down m i z).symm⟩,?_⟩
  intro f hf y hy
  obtain ⟨j,hj,nj⟩ := ho.1.2 i.val hi
  obtain ⟨a,⟨ha,sa⟩,_⟩ := (append f.val ((finiteIff d.down _ _ _).mp hf)).2.2 y.val hy j nj
  refine ⟨⟨a,d.down _ _ (g j (tr _ hj) a sa) hp⟩,fun z =>
    (ha z.val).trans (or_congr Iff.rfl ?_)⟩
  exact ⟨fun h => pairDown d.down h,fun h => pairUp d.down h⟩

omit d

open private indBy nextEq closeNext closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  (g : Bridge E Y A B f) (H : modelsZF E)
include g H

theorem Bridge.omegaMembers (ho : leastInductive E o) (oa : E o A) : setIncl E o Y := by
  apply indBy H ho (fun i => E i Y) (mem none (some (0 : Fin 1))) (fun _ => Y) (fun _ => Iff.rfl)
  · intro z hz
    let t : carrier E A := ⟨z,g.da _ _ (closeZero H ho.1 hz) oa⟩
    obtain ⟨u,hu,h⟩ := g.pull (empty (none : Option (Fin 0))) Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) ⟨t,(sat_empty ..).mpr fun x => hz x.val⟩
    exact (voidEq H (voidUp g.da (z := u) ((sat_empty ..).mp h)) hz) ▸ hu
  · intro i j hi hj iy
    obtain ⟨l,fi,_⟩ := g.gf.1.2 i iy
    let t : carrier E A := ⟨j,g.da _ _ (closeNext H ho.1 hi hj) oa⟩
    obtain ⟨u,hu,h⟩ := g.pull (Core.successor (some (0 : Fin 1)) none)
      (fun _ => g.left fi) (fun _ => g.right fi) (fun _ => fi)
      ⟨t,(Compiler.sat_succ ..).mpr fun x => (hj x.val).trans (or_congr Iff.rfl
        (show x.val = (g.left fi).val ↔ x = g.left fi from Subtype.val_inj))⟩
    have h' := nextUp g.da (i := g.left fi) (j := u) ((Compiler.sat_succ ..).mp h)
    exact (nextEq H h' hj) ▸ hu

omit g H in
theorem appendReal {α : Type} (v : α → M) (x i y z : α) :
    satisfies E (Truth.appendForm x i y z) v ↔ appended E (v x) (v i) (v y) (v z) := by
  simp only [Truth.appendForm,sat_all,sat_iff,sat_or,memClause,sat_pair,Option.elim,appended]

theorem Bridge.append (d : ClosedRank E A) (xy : E x Y) (iy : E i Y) (yy : E y Y)
    (ha : E a A) (ap : appended E x i y a) : E a Y := by
  obtain ⟨_,fx,_⟩ := g.gf.1.2 x xy
  obtain ⟨_,fi,_⟩ := g.gf.1.2 i iy
  obtain ⟨_,fy,_⟩ := g.gf.1.2 y yy
  let t : carrier E A := ⟨a,ha⟩
  obtain ⟨u,hu,h⟩ := g.pull (Truth.appendForm (some (0 : Fin 3)) (some 1) (some 2) none)
    ![g.left fx,g.left fi,g.left fy] ![g.right fx,g.right fi,g.right fy]
    (by intro j; fin_cases j; exact fx; exact fi; exact fy)
    ⟨t,(appendReal ..).mpr fun z => (ap z.val).trans (or_congr Iff.rfl
      ⟨fun k => pairDown g.da k,fun k => pairUp g.da k⟩)⟩
  have au := appendUp H g.da (d.pairing H) (f := g.left fx) (i := g.left fi)
    (y := g.left fy) (g := u) ((appendReal ..).mp h)
  have e : u.val = a := extSet H fun z => (au z).trans (ap z).symm
  exact e ▸ hu

theorem Bridge.tuples (d : ClosedRank E A) (ho : leastInductive E o) (oa : E o A)
    (ma : E m A) (sub : setIncl E n m) (ny : setIncl E n Y) :
    ∀ i, E i o → ∀ t, finiteSeq E n i t → E t Y := by
  have oy := g.omegaMembers H ho oa
  apply indBy H ho (fun i => ∀ t, finiteSeq E n i t → E t Y)
    (univ ((seqForm (some (some (0 : Fin 2))) v1 v0).imp (mem v0 (some (some 1)))))
    ![n,Y] (by intro i; unfold JointFoundations.FND02.satisfies
               simp only [sat_all,sat_imp,seqSpec,memClause,Option.elim]; rfl)
  · intro z hz t ht
    have tz : voidSet E t := by
      intro w hw
      obtain ⟨i,hi,_⟩ := ht.1.2 w hw
      exact hz _ hi
    exact oy t (closeZero H ho.1 tz)
  · intro i j hi nj ih t ht
    obtain ⟨p,y,hp,hy,ap⟩ := splitLast H ho hi nj ht
    exact g.append H d (ih p hp) (oy i hi) (ny y hy)
      (d.sequence H (g.da _ _ (closeNext H ho.1 hi nj) oa) ma
        ⟨ht.1,fun k v h => sub _ (ht.2 k v h)⟩) ap

/-- Reflect the universal step of the truth recursion with the truth table as a parameter. -/
theorem Bridge.universal (d : ClosedRank E A) (my : E m Y) (ry : E r Y)
    (cy : E x Y) (sy : E s Y) (hy : E a Y) (iy : E i Y)
    (test : ∀ t, E t m → E t Y → ∃ w, appended E a i t w ∧ Holds E r x s w) :
    ∀ t, E t m → ∃ w, appended E a i t w ∧ Holds E r x s w := by
  obtain ⟨_,fm,_⟩ := g.gf.1.2 m my
  obtain ⟨_,fr,_⟩ := g.gf.1.2 r ry
  obtain ⟨_,fc,_⟩ := g.gf.1.2 x cy
  obtain ⟨_,fs,_⟩ := g.gf.1.2 s sy
  obtain ⟨_,fh,_⟩ := g.gf.1.2 a hy
  obtain ⟨_,fi,_⟩ := g.gf.1.2 i iy
  intro t ht
  by_contra no
  let v : carrier E A := ⟨t,g.da _ _ ht (g.inc _ my)⟩
  obtain ⟨u,uy,hu⟩ := g.pull (mem none (some (0 : Fin 6)) ⊓
    (exist (Truth.appendForm (some (some 4)) (some (some 5)) v1 v0 ⊓
      holds (some (some 1)) (some (some 2)) (some (some 3)) v0)).not)
    ![g.left fm,g.left fr,g.left fc,g.left fs,g.left fh,g.left fi]
    ![g.right fm,g.right fr,g.right fc,g.right fs,g.right fh,g.right fi]
    (by intro j; fin_cases j; exact fm; exact fr; exact fc; exact fs; exact fh; exact fi)
    ⟨v,by
      simp only [sat_inf,memClause,sat_not,sat_ex,appendReal,satHolds,Option.elim]
      refine ⟨ht,?_⟩
      rintro ⟨w,ap,h⟩
      exact no ⟨w.val,appendUp H g.da (d.pairing H) (f := g.left fh) (i := g.left fi)
        (y := v) (g := w) ap,(holdsIff g.da (g.left fr) (g.left fc) (g.left fs) w).mp h⟩⟩
  simp only [sat_inf,memClause,sat_not,sat_ex,appendReal,satHolds,Option.elim] at hu
  obtain ⟨w,ap,h⟩ := test u.val hu.1 uy
  obtain ⟨l,hl,z,hz,kl⟩ := h
  have wa := (components g.da (components g.da (g.da _ _ hl (g.inc _ ry)) kl).2 hz).2
  let w' : carrier E A := ⟨w,wa⟩
  exact hu.2 ⟨w',fun q => (ap q.val).trans (or_congr Iff.rfl
    ⟨fun k => pairDown g.da k,fun k => pairUp g.da k⟩),
    (holdsIff g.da (g.left fr) (g.left fc) (g.left fs) w').mpr ⟨l,hl,z,hz,kl⟩⟩
end

section
variable {l t u v : M}
local notation "N" => Num E o

theorem numInduction (C : Context D P) (R : N → Prop) {k : ℕ}
    (p : Form (Option (Fin k))) (v : Fin k → M)
    (spec : ∀ n : N, satisfies E p (fun i => i.elim n.val v) ↔ R n)
    (step : ∀ n : N, (∀ i : N, E i.val n.val → R i) → R n) :
    ∀ n, R n := by
  obtain ⟨b,hb,_⟩ := exactSubset E C.H p.not v o
  have bad (n : N) : E n.val b ↔ ¬ R n :=
    (hb _).trans ((and_iff_right n.property).trans (not_congr (spec n)))
  intro n
  by_contra hn
  obtain ⟨x,hx,hmin⟩ := minimalMember C.H b ⟨n.val,(bad n).mpr hn⟩
  let j : N := ⟨x,((hb x).mp hx).1⟩
  exact (bad j).mp hx (step j fun i hi => Classical.byContradiction fun no =>
    hmin i.val ((bad i).mpr no) hi)

theorem nodeSmaller (C : Context D P) (z x y : N) :
    E x.val (D.ops.mkNode z x y).val ∧ E y.val (D.ops.mkNode z x y).val := by
  have ne : ¬ voidSet E (D.ops.mkNode z x y).val := fun h => h _ ((base C).self _)
  have k := (arith C.Lw).smaller C.H C.ho (D.ops.mkNode z x y) ne
  simpa only [arith,Ops.xArg,Ops.yArg,Ops.mkNode,C.Lw.predSucc,C.Lw.snd,C.Lw.fst] using k

omit [Nonempty M] in
theorem readMember {h : M} {z : N} (hs : finiteSeq E l o s) (i : N)
    (hh : finiteSeq E l i.val h) (read : readVar D s h z x) : E x l := by
  rcases read with ⟨j,⟨_,k⟩|⟨_,k⟩⟩
  · exact hs.2 _ _ k
  · exact hh.2 _ _ k

theorem appSeq (C : Context D P) {h w : M} {i : N} (hh : finiteSeq E l i.val h)
    (hx : E x l) (hw : appended E h i.val x w) :
    finiteSeq E l (D.ops.succ i).val w := by
  obtain ⟨a,⟨ha,sa⟩,_⟩ := (((finiteSequences E C.H o C.ho l).2 _ i.property).2 h hh).2.2
    x hx _ (C.Lw.next i)
  have eq : a = w := extSet C.H fun z => (ha z).trans (hw z).symm
  exact eq ▸ sa

variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  (g : Bridge E Y A B f) (C : Context D P) (d : ClosedRank E A)
  (oa : E o A) (my : E m Y) (ry : E r Y)
  (hl : ∀ x, E x l ↔ E x Y ∧ E x m)
  (sub : Sub E true l u v m e a) (hr : Graph D true m e a r) (ht : Graph D true l u v t)
  (sy : E s Y) (hs : finiteSeq E l o s)

include g C d oa my ry hl sub hr ht sy hs
theorem Bridge.rows :
    ∀ c : N, ∀ i : N, ∀ h, finiteSeq E l i.val h →
      (Holds E t c.val s h ↔ Holds E r c.val s h) := by
  let goal (c : N) := ∀ i : N, ∀ h, finiteSeq E l i.val h →
      (Holds E t c.val s h ↔ Holds E r c.val s h)
  let p : Form (Option (Fin 5)) := ball (some 0) (univ
    ((seqForm (some (some (some 1))) v1 v0).imp
      ((holds (some (some (some 2))) v2 (some (some (some 4))) v0).iff
        (holds (some (some (some 3))) v2 (some (some (some 4))) v0))))
  have spec (c : N) : satisfies E p (fun i => i.elim c.val ![o,l,t,r,s]) ↔ goal c := by
    simp only [p,ball,sat_all,sat_imp,sat_iff,memClause,satHolds,seqSpec,Option.elim]
    exact ⟨fun h i => h i.val i.property,fun h i hi => h ⟨i,hi⟩⟩
  have up {i h} (a : finiteSeq E l i h) : finiteSeq E m i h :=
    ⟨a.1,fun j y hy => sub.2.2.1 y (a.2 j y hy)⟩
  have oy := g.omegaMembers C.H C.ho oa
  have tup := g.tuples C.H d C.ho oa (g.inc _ my) sub.2.2.1 (fun x hx => ((hl x).mp hx).1)
  apply numInduction C goal p _ spec
  intro c ih i h hh
  rw [readRows C (F := fun _ => True) ht,readRows C (F := fun _ => True) hr,
    and_iff_right trivial,and_iff_right trivial,and_iff_right hs,and_iff_right (up hs)]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  have uniq (u : N) (gu : graphOn E h u.val) : u = i :=
    Subtype.ext (((((finiteSequences E C.H o C.ho l).2 _ i.property).2 h hh).1 _ gu))
  by_cases ji : j = i
  case neg => exact iff_of_false (fun h => ji (uniq j h.1.1)) (fun h => ji (uniq j h.1.1))
  subst j
  rw [and_iff_right hh,and_iff_right (up hh)]
  unfold Truth.Step
  refine exists_congr fun z => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun eq => ?_
  subst c
  have lt := nodeSmaller C z x y
  unfold Branch
  apply or_congr
  · refine exists_congr fun b => exists_congr fun w => and_congr_right fun hb =>
      and_congr_right fun hw => ?_
    have k := (sub.2.2.2 b (readMember hs i hh hb)).2 w (readMember hs i hh hw)
    rw [k]
  apply or_congr
  · refine and_congr_right' (exists_congr fun b => ?_)
    exact and_congr_left fun h => (sub.2.2.2 b (readMember hs i hh h)).1 rfl
  apply or_congr
  · exact and_congr_right' (imp_congr (ih x lt.1 i h hh) (ih y lt.2 i h hh))
  apply and_congr_right'
  constructor
  · intro all
    apply g.universal C.H d my ry (oy _ x.property) sy (tup _ i.property h hh) (oy _ i.property)
    intro b bm by'
    have bl := (hl b).mpr ⟨by',bm⟩
    obtain ⟨w,hw,q⟩ := all b bl
    exact ⟨w,hw,(ih x lt.1 _ w (appSeq C hh bl hw)).mp q⟩
  · intro all b bl
    obtain ⟨w,hw,q⟩ := all b (sub.2.2.1 b bl)
    exact ⟨w,hw,(ih x lt.1 _ w (appSeq C hh bl hw)).mpr q⟩
end



theorem edgeValue (H : modelsZF E) (he : Edges E m e) (hx : E x m) (hy : E y m) :
    graphValue E e x y ↔ E x y := by
  constructor
  · rintro ⟨w,hw,k⟩
    obtain ⟨i,_,j,_,ij,h⟩ := (he w).mp hw
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k h).mp rfl
    exact ij
  · intro xy
    obtain ⟨w,k,_⟩ := pairExists E H x y
    exact ⟨w,(he w).mpr ⟨x,hx,y,hy,xy,k⟩,k⟩

omit [Nonempty M] in
theorem edgeOK (he : Edges E m e) (ha : SliceFor E true U m a) (ne : ¬ voidSet E m) :
    StructureOK E true m e a := by
  refine ⟨ne,?_,fun _ x hx => ((ha x).mp hx).1⟩
  intro w hw
  obtain ⟨i,hi,j,hj,_,k⟩ := (he w).mp hw
  exact ⟨i,hi,j,hj,k⟩

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  (g : Bridge E Y A B f) (C : Context D P) (d : ClosedRank E A)
  (oa : E o A) (my : E m Y)

include g C oa
theorem Bridge.omega : E o Y := by
  let w : carrier E A := ⟨o,oa⟩
  have ho : leastInductive (RelIn E A) w := omegaDown g.da C.ho
  obtain ⟨t,ty,h⟩ := g.pull (omegaForm (none : Option (Fin 0))) Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) ⟨w,(omegaReal ..).mpr ho⟩
  have ht : leastInductive (RelIn E A) t := (omegaReal ..).mp h
  have eq : t.val = o := extSet C.H fun x =>
    ⟨fun hx => ht.2 w ho.1 ⟨x,g.da _ _ hx t.property⟩ hx,
     fun hx => ho.2 t ht.1 ⟨x,g.da _ _ hx oa⟩ hx⟩
  exact eq ▸ ty

include d my
theorem Bridge.extendTuple (ne : ¬ voidSet E m) (n : Num E o)
    (hq : finiteSeq E m n.val x) (xy : E x Y) :
    ∃ s, E s Y ∧ finiteSeq E m o s ∧ isRestriction E s n.val x := by
  obtain ⟨a,ha,ar⟩ := padTuple C ne n x hq
  obtain ⟨_,fo,_⟩ := g.gf.1.2 o (g.omega C oa)
  obtain ⟨_,fm,_⟩ := g.gf.1.2 m my
  obtain ⟨_,fn,_⟩ := g.gf.1.2 n.val (g.omegaMembers C.H C.ho oa _ n.property)
  obtain ⟨_,fx,_⟩ := g.gf.1.2 x xy
  let t : carrier E A := ⟨a,d.sequence C.H oa (g.inc m my) ha⟩
  have res : isRestriction (RelIn E A) t (g.left fn) (g.left fx) := by
    intro z
    refine (ar z.val).trans (and_congr_right' ⟨?_,?_⟩)
    · rintro ⟨i,hi,y,k⟩
      obtain ⟨ia,ya⟩ := components g.da z.property k
      exact ⟨⟨i,ia⟩,hi,⟨y,ya⟩,pairDown g.da k⟩
    · rintro ⟨i,hi,y,k⟩
      exact ⟨i.val,hi,y.val,pairUp g.da k⟩
  obtain ⟨s,sy,h⟩ := g.pull (seqForm (some (0 : Fin 4)) (some 1) none ⊓
    restriction none (some 2) (some 3))
    ![g.left fm,g.left fo,g.left fn,g.left fx] ![g.right fm,g.right fo,g.right fn,g.right fx]
    (by intro i; fin_cases i; exact fm; exact fo; exact fn; exact fx)
    ⟨t,by
      rw [sat_inf,seqSpec,restrReal]
      exact ⟨(finiteIff g.da (g.left fm) (g.left fo) t).mpr ha,res⟩⟩
  rw [sat_inf,seqSpec,restrReal] at h
  exact ⟨s.val,sy,(finiteIff g.da (g.left fm) (g.left fo) s).mp h.1,
    restrictionUp g.da (s := s) (i := g.left fn) (q := g.left fx) h.2⟩

theorem Bridge.restricted (ne : ¬ voidSet E m) (he : Edges E m e) (ha : SliceFor E true U m a)
    (hr : Graph D true m e a r) (ry : E r Y) : Restricted E P U Y m := by
  obtain ⟨l,hl'⟩ := cut C.H m (fun t => E t Y) (mem none (some (0 : Fin 1)))
    (fun _ => Y) (fun _ => Iff.rfl)
  have hl (x) : E x l ↔ E x Y ∧ E x m := (hl' x).trans and_comm
  have nl : ¬ voidSet E l := by
    obtain ⟨x,hx⟩ := not_forall.mp ne
    have xm := Classical.not_not.mp hx
    obtain ⟨_,fm,_⟩ := g.gf.1.2 m my
    obtain ⟨w,wy,hw⟩ := g.pull (mem none (some (0 : Fin 1)))
      (fun _ => g.left fm) (fun _ => g.right fm) (fun _ => fm)
      ⟨⟨x,g.da _ _ xm (g.inc m my)⟩,xm⟩
    exact fun z => z w.val ((hl _).mpr ⟨wy,hw⟩)
  obtain ⟨u,hu,_⟩ := edgesEx C.H l
  obtain ⟨v,hv,_⟩ := sliceEx C.H true U l
  have inc : setIncl E l m := fun x hx => ((hl x).mp hx).2
  have small := edgeOK hu hv nl
  have big := edgeOK he ha ne
  have sub : Sub E true l u v m e a := by
    refine ⟨small,big,inc,fun x hx => ⟨fun _ => ?_,fun y hy =>
      (edgeValue C.H hu hx hy).trans (edgeValue C.H he (inc x hx) (inc y hy)).symm⟩⟩
    exact (hv x).trans ((and_iff_right hx).trans
      ((ha x).trans (and_iff_right (inc x hx))).symm)
  refine ⟨l,u,v,e,a,hl,fun _ _ => edgeValue C.H hu,hv,fun _ _ => edgeValue C.H he,ha,
    (elementaryTruth E C.H o C.ho D P C.Lw C.R true l u v m e a).mpr ⟨sub,?_⟩⟩
  obtain ⟨t,ht,_⟩ := graphExists C true l u v
  intro c _ q hq
  have qy := g.tuples C.H d C.ho oa (g.inc _ my) inc (fun x hx => ((hl x).mp hx).1)
    _ (width D c).property q hq
  obtain ⟨s,sy,hs,hres⟩ := g.extendTuple d C oa my ne (width D c)
    (x := q) ⟨hq.1,fun j y hy => inc _ (hq.2 j y hy)⟩ qy
  have sl : finiteSeq E l o s := by
    refine ⟨hs.1,fun j y hy => (hl y).mpr ⟨?_,hs.2 j y hy⟩⟩
    have jo := (hs.1.1.1 j).mpr ⟨y,hy⟩
    exact g.closed sy (g.omegaMembers C.H C.ho oa j jo) hy
      (fun z hz => (hs.1.1.2 j jo).unique hz hy)
  rw [tupleSpec C small c sl hres,tupleSpec C big c hs hres,trueSpec C small ht,trueSpec C big hr]
  apply g.rows d C oa my ry hl sub hr ht sy sl c D.ops.zero
  refine ⟨⟨⟨fun i => iff_of_false (C.Lw.empty i) ?_,fun i hi => (C.Lw.empty i hi).elim⟩,
    fun w hw => (C.Lw.empty w hw).elim⟩,?_⟩
  · exact fun ⟨_,w,hw,_⟩ => C.Lw.empty w hw
  · exact fun _ _ ⟨w,hw,_⟩ => (C.Lw.empty w hw).elim
end

namespace Computations
open Compiler
variable {α : Type}

-- Use the recursive grid directly so that verification only quantifies over
-- the given grid, its entries, and the shared natural numbers.
def viaGrid (w c i j : α) := exist (empty v0 ⊓ exist
  (gridRec (some (some w)) v1 v0 ⊓ coords v0 (some (some c)) (some (some i)) (some (some j))))

def pairs : Programs
  | .left => exist (viaGrid (some 0) (some 3) (some 4) none)
  | .right => exist (viaGrid (some 0) (some 3) none (some 4))
  | _ => viaGrid 0 4 1 2

theorem viaGridReal (v : α → M) (w c i j : α) :
    satisfies E (viaGrid w c i j) v ↔
      ∃ z, voidSet E z ∧ ∃ f, GridRec E (v w) z f ∧ Coords E f (v c) (v i) (v j) := by
  simp only [viaGrid,sat_ex,sat_inf,sat_empty,gridRecReal,coords_spec,Option.elim,Coords]

structure Environment (D : Machine E o) : Prop where
  law : D.Laws
  ext : ∀ x y, (∀ t, E t x ↔ E t y) → x = y
  pred : ∀ x, E x o → voidSet E x ∨ ∃ i, E i o ∧ nextSet E i x
  pair : PairForms (arith law) pairs

section
variable (env : Environment D) {ρ : Fin 5 → M}
  (om : ρ 0 = o) (z : ρ 1 = D.ops.zero.val)
  {p q : Expr} {a b : Num E o}
local notation "O" => ops pairs
local notation "V" => Value E ρ
local notation "N" => Num E o

include z in
theorem zero : V (O).zero D.ops.zero.val := by
  intro α s v h y
  exact (sat_eq s y (v 1)).trans (congrArg (s y = ·) ((congrFun h 1).trans z) |>.to_iff)

include env
theorem succ (hp : V p a.val) : V ((O).succ p) (D.ops.succ a).val := by
  intro α s v h y
  simp only [ops,let_spec hp _ s v h,sat_succ,Option.elim]
  exact ⟨fun k => env.ext _ _ fun t => (k t).trans (env.law.next a t).symm,
    fun e => e.symm ▸ env.law.next a⟩

include om z
theorem projections (hp : V p a.val) :
    V ((O).left p) (D.ops.left a).val ∧ V ((O).right p) (D.ops.right a).val := by
  constructor <;> intro α s v h y <;>
    simp only [ops,let_spec hp _ s v h,call_clause,Option.elim,Function.comp_apply,
      show ∀ k, s (v k) = ρ k from fun k => congrFun h k,om,z]
  · exact (env.pair D.ops.zero D.ops.zero a _).2.1
  · exact (env.pair D.ops.zero D.ops.zero a _).2.2

theorem pairing (hp : V p a.val) (hq : V q b.val) :
    V ((O).pair p q) (D.ops.pair a b).val := by
  intro α s v h y
  simp only [ops,binary_spec hp hq _ s v h,call_clause,Function.comp_apply,Option.elim,
    show ∀ k, s (v k) = ρ k from fun k => congrFun h k,om,z]
  exact (env.pair a b D.ops.zero _).1

theorem predecessor (hp : V p a.val) : V ((O).pred p) (D.ops.pred a).val := by
  intro α s v h y
  simp only [ops,let_spec hp _ s v h,sat_or,sat_inf,sat_eq,sat_succ,memClause,
    Function.comp_apply,Option.elim,show ∀ k, s (v k) = ρ k from fun k => congrFun h k,om,z]
  have pred {x} (hx : E x o) (nx : nextSet E x a.val) : (D.ops.pred a).val = x := by
    have e : a = D.ops.succ ⟨x,hx⟩ := Subtype.ext (env.ext _ _ fun t =>
      (nx t).trans (env.law.next ⟨x,hx⟩ t).symm)
    rw [e,env.law.predSucc]
  constructor
  · rintro (⟨e,k⟩|⟨l,n⟩)
    · rw [show a = D.ops.zero from Subtype.ext e,env.law.predZero]
      exact k
    · exact (pred l n).symm
  · intro e
    rw [e]
    rcases env.pred a.val a.property with h|⟨x,hx,nx⟩
    · rw [show a = D.ops.zero from Subtype.ext (env.ext _ _ fun t =>
        iff_of_false (h t) (env.law.empty t)),env.law.predZero]
      exact .inl ⟨rfl,rfl⟩
    · rw [pred hx nx]
      exact .inr ⟨hx,nx⟩

omit om z in
theorem selection {r t : Expr} {u w : N} (hp : V p a.val) (hq : V q b.val)
    (hr : V r u.val) (ht : V t w.val) : V ((O).sel p q r t) (D.ops.sel a b u w).val :=
  valueSel (B := arith env.law) (Q := pairs) hp hq hr ht

theorem variableEval (m : Test) {r : Expr} {t : N} (hp : V p a.val)
    (hq : V q b.val) (hr : V r t.val) :
    V ((O).variableStep m p q r) (D.ops.variableStep m a b t).val := by
  obtain ⟨hl,hr'⟩ := projections env om z hr
  cases m <;> simp only [Ops.variableStep]
  all_goals with_reducible repeat' first
    | assumption
    | exact zero z
    | apply selection env
    | apply pairing env om z
    | apply succ env

theorem branchEval (m : Test) {r s t u v : Expr} {c d e f g : N}
    (hp : V p a.val) (hq : V q b.val) (hr : V r c.val) (hs : V s d.val)
    (ht : V t e.val) (hu : V u f.val) (hv : V v g.val) :
    V ((O).branch m p q r s t u v) (D.ops.branch m a b c d e f g).val := by
  have hs' := variableEval env om z m hp hq hs
  have ht' := variableEval env om z m hp hq ht
  have num (k : ℕ) : V ((O).num k) (D.ops.num k).val := by
    induction k with
    | zero => exact zero z
    | succ k ih => exact succ env ih
  have max' {p q : Expr} {i j : N} (h : V p i.val) (k : V q j.val) :
      V ((O).max p q) (D.ops.max i j).val := valueMax (B := arith env.law) (Q := pairs) h k
  cases m <;> simp only [Ops.branch,Ops.mkNode]
  all_goals with_reducible repeat' first
    | assumption
    | exact zero z
    | apply num
    | apply selection env
    | apply max'
    | apply pairing env om z
    | apply succ env
    | apply predecessor env om z

end

local notation "N" => Num E o
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))

-- Test the recursion by checking its full graph at every input, using
-- the initial restriction for the two recursive reads.
def runGraph (m : Test) (w z i j f : α) :=
  functionGraph f w ⊓ (eval f z z ⊓ ball w ((empty v0).not.imp
    (exist (restriction (u2 f) v1 v0 ⊓ (functionGraph v0 v1 ⊓
      exist (eval (u3 f) v2 v0 ⊓
        applyReplacement (transition pairs m) v1 v0 ![u3 w,u3 z,u3 i,u3 j]))))))

def checkedPrograms : Programs
  | .test m => exist (empty v0 ⊓ exist (runGraph m (u2 0) v1 (u2 1) (u2 2) v0 ⊓
      eval v0 (u2 3) (u2 4)))
  | s => pairs s

def Run (E : M → M → Prop) (m : Test) (w z i j f : M) :=
  graphOn E f w ∧ graphValue E f z z ∧
    ∀ c, E c w → ¬ voidSet E c → ∃ r, isRestriction E f c r ∧ graphOn E r c ∧
      ∃ y, graphValue E f c y ∧ instanceRel E (transition pairs m) ![w,z,i,j] r y

open private graphSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
theorem runReal (m : Test) (v : α → M) (w z i j f : α) :
    satisfies E (runGraph m w z i j f) v ↔ Run E m (v w) (v z) (v i) (v j) (v f) := by
  have app {β : Type} (s : β → M) (x y a b c d : β) :
      satisfies E (applyReplacement (transition pairs m) x y ![a,b,c,d]) s ↔
        instanceRel E (transition pairs m) ![s a,s b,s c,s d] (s x) (s y) := by
    rw [sat_apply,show s ∘ ![a,b,c,d] = ![s a,s b,s c,s d] by funext n; fin_cases n <;> rfl]
  simp only [runGraph,sat_inf,graphSpec,sat_eval,ball,sat_all,sat_imp,memClause,sat_not,
    sat_empty,sat_ex,restrReal,app,Option.elim,Run]

theorem checkedReal (m : Test) (w i j c y : M) :
    satisfies E (checkedPrograms (.test m)) ![w,i,j,c,y] ↔
    ∃ z, voidSet E z ∧ ∃ f, Run E m w z i j f ∧ graphValue E f c y := by
  simp only [checkedPrograms,sat_ex,sat_inf,sat_empty,runReal,sat_eval,Option.elim]
  rfl

theorem transitionEval (env : Environment D) (m : Test) (i j c u v : N) (r y : M)
    (gr : graphOn E r c.val)
    (hx : graphValue E r (D.ops.xArg c).val u.val)
    (hy : graphValue E r (D.ops.yArg c).val v.val) :
    instanceRel E (transition pairs m) ![o,D.ops.zero.val,i.val,j.val] r y ↔
      y = (D.ops.step m i j c u v).val := by
  let ρ := ![o,D.ops.zero.val,i.val,j.val,r]
  have argval (k : Fin 5) : Value E ρ (arg k) (ρ k) := by
    intro α s v h y
    exact (sat_eq ..).trans (by rw [← h]; rfl)
  have idx : Value E ρ index c.val := by
    intro α s v h y
    have eq : s (v 4) = r := congrFun h 4
    simp only [index,domain,sat_all,sat_iff,memClause,sat_ex,sat_eval,Option.elim,eq]
    exact ⟨fun h => env.ext _ _ fun t => (h t).trans (gr.1.1 t).symm,
      fun e => e.symm ▸ gr.1.1⟩
  have om : ρ 0 = o := rfl
  have z : ρ 1 = D.ops.zero.val := rfl
  obtain ⟨tag,rest⟩ := projections env om z (predecessor env om z idx)
  obtain ⟨x',y'⟩ := projections env om z rest
  have ai : Value E ρ (arg 2) i.val := argval 2
  have aj : Value E ρ (arg 3) j.val := argval 3
  have gg : graphOn E (ρ 4) c.val := gr
  have br := branchEval env om z m ai aj tag x' y' (valueRead gg x' hx) (valueRead gg y' hy)
  have ev : Value E ρ (update pairs m) (D.ops.step m i j c u v).val :=
    selection env idx (zero z) (zero z) br
  let s (l : Option (Option (Fin 4))) := l.elim y (fun z => z.elim r ![o,D.ops.zero.val,i.val,j.val])
  let args : Fin 5 → Option (Option (Fin 4)) := ![u2 0,u2 1,u2 2,u2 3,v1]
  have h : s ∘ args = ρ := by funext k; fin_cases k <;> rfl
  refine (sat_inf s _ _).trans (Iff.trans (and_congr Iff.rfl (ev _ s args h none)) ?_)
  change E y o ∧ y = (D.ops.step m i j c u v).val ↔ _
  exact and_iff_right_of_imp (fun e => e.symm ▸ (D.ops.step m i j c u v).property)

structure Checks (D : Machine E o) : Prop extends Environment D where
  smaller : ∀ c : N, ¬ voidSet E c.val → E (D.ops.xArg c).val c.val ∧ E (D.ops.yArg c).val c.val
  graphs : ∀ m i j, ∃ f, graphOn E f o ∧ ∀ c : N, graphValue E f c.val (D.compute m i j c).val
  restrict : ∀ f, graphOn E f o → ∀ c : N, ∃ r, isRestriction E f c.val r ∧ graphOn E r c.val
  induction : ∀ m i j f, (∀ c : N, (∀ t : N, E t.val c.val →
    graphValue E f t.val (D.compute m i j t).val) → graphValue E f c.val (D.compute m i j c).val) →
    ∀ c : N, graphValue E f c.val (D.compute m i j c).val

theorem Checks.rep (h : Checks D) : D.represents checkedPrograms := by
  intro op i j c y
  cases op with
  | pair => exact (h.pair i j c y).1
  | left => exact (h.pair i j c y).2.1
  | right => exact (h.pair i j c y).2.2
  | test m =>
    rw [checkedReal]
    let z := D.ops.zero
    have zeroVal : D.compute m i j z = z := by
      rw [h.law.recursion,Ops.step,(h.law.select _ _ _ _).1 rfl]
    have update (n : N) (ne : ¬ voidSet E n.val) (f r : M) (hr : isRestriction E f n.val r)
        (gr : graphOn E r n.val) (ih : ∀ t : N, E t.val n.val →
          graphValue E f t.val (D.compute m i j t).val) (v : M) :
        instanceRel E (transition pairs m) ![o,z.val,i.val,j.val] r v ↔
          v = (D.compute m i j n).val := by
      obtain ⟨hx,hy⟩ := h.smaller n ne
      have read (t : N) (ht : E t.val n.val) := (restrictRead (n := n) (i := t) hr ht _).mp (ih t ht)
      rw [transitionEval h.toEnvironment m i j n _ _ r v gr (read _ hx) (read _ hy),
        ← h.law.recursion]
    constructor
    · rintro ⟨w,hw,f,run,hf⟩
      have eq : w = z.val := h.ext _ _ fun t => iff_of_false (hw t) (h.law.empty t)
      subst w
      apply (run.1.1.2 _ c.property).unique hf
      refine h.induction m i j f ?_ c
      intro n ih
      by_cases ne : voidSet E n.val
      · have e : n = z := Subtype.ext (h.ext _ _ fun t => iff_of_false (ne t) (h.law.empty t))
        rw [e,zeroVal]
        exact run.2.1
      obtain ⟨r,hr,gr,v,hv,step⟩ := run.2.2 _ n.property ne
      rwa [← (update n ne f r hr gr ih v).mp step]
    · intro eq
      obtain ⟨f,gf,ev⟩ := h.graphs m i j
      refine ⟨_,h.law.empty,f,⟨gf,?_,?_⟩,eq.symm ▸ ev c⟩
      · have k := ev z
        rwa [zeroVal] at k
      intro x hx ne
      let n : N := ⟨x,hx⟩
      obtain ⟨r,hr,gr⟩ := h.restrict f gf n
      exact ⟨r,hr,gr,_,ev n,(update n ne f r hr gr (fun t _ => ev t) _).mpr rfl⟩

theorem gridEq (C : Context D canonical) (f z : M) (hz : voidSet E z) (hf : GridRec E o z f)
    (x y i : M) : Coords E f i x y ↔ satisfies E (pairingForms .pair) ![o,x,y,i,i] := by
  obtain ⟨B⟩ := baseExists C.H C.ho
  obtain ⟨U⟩ := enumerate B
  rw [voidEq C.H hz B.hz] at hf
  rw [(links U x y i i).1.1]
  exact exists_congr fun t => and_congr_left' (gridSame U hf i t)

def GridCode (E : M → M → Prop) (o c i j : M) :=
  ∃ z, voidSet E z ∧ ∃ f, GridRec E o z f ∧ Coords E f c i j

theorem pairFormsOf (law : D.Laws)
    (p : ∀ (i j : N) y, GridCode E o y i.val j.val ↔ y = (D.ops.pair i j).val)
    (l : ∀ (c : N) y, (∃ t, GridCode E o c.val y t) ↔ y = (D.ops.left c).val)
    (r : ∀ (c : N) y, (∃ t, GridCode E o c.val t y) ↔ y = (D.ops.right c).val) :
    PairForms (arith law) pairs := by
  intro i j c y
  simp only [pairs,viaGridReal,sat_ex,Option.elim]
  exact ⟨p i j y,l c y,r c y⟩

theorem ambientGrid (C : Context D canonical) (c i j : M) :
    GridCode E o c i j ↔ satisfies E (pairingForms .pair) ![o,i,j,c,c] := by
  obtain ⟨z,hz,f,hf,_⟩ := gridSupplyReal.mp (gridZF C.H) o C.ho
  exact ⟨fun ⟨w,hw,g,hg,k⟩ => (gridEq C g w hw hg i j c).mp k,
    fun h => ⟨z,hz,f,hf,(gridEq C f z hz hf i j c).mpr h⟩⟩

theorem ambientPair (C : Context D canonical) : PairForms (arith C.Lw) pairs := by
  obtain ⟨z,hz,f,hf,L⟩ := gridSupplyReal.mp (gridZF C.H) o C.ho
  have eq (c x y) : GridCode E o c x y ↔ Coords E f c x y :=
    (ambientGrid C c x y).trans (L x y c c).1.1
  apply pairFormsOf
  · intro i j y
    exact (eq y _ _).trans (((L _ _ i.val y).1.1).symm.trans (C.R .pair i j i y))
  · intro c y
    exact (exists_congr fun t => eq c.val y t).trans
      ((L c.val c.val c.val y).1.2.symm.trans (C.R .left c c c y))
  · intro c y
    exact (exists_congr fun t => eq c.val t y).trans
      ((L c.val c.val c.val y).2.symm.trans (C.R .right c c c y))

open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
theorem ambientChecks (C : Context D canonical) : Checks D := by
  refine ⟨⟨C.Lw,fun _ _ => extSet C.H,fun x hx =>
    ((omegaOrder E C.H o C.ho).2 x hx).2.2.1,ambientPair C⟩,
    (arith C.Lw).smaller C.H C.ho,?_,?_,?_⟩
  · intro m i j
    obtain ⟨f,hf⟩ := traceExists C m i j
    exact ⟨f,hf.1.1.1,fun c => (hf.1.2 _ c.property _).mpr
      ((C.R (.test m) i j c _).mpr rfl)⟩
  · intro f gf c
    obtain ⟨r,hr,_⟩ := existsRestriction E C.H f c.val
    exact ⟨r,hr,restrOn C.H gf ((omegaOrder E C.H o C.ho).1 _ c.property) hr⟩
  · intro m i j f
    let p : Form (Option (Fin 4)) := exist (eval (u2 0) v1 v0 ⊓
      call canonical (.test m) (u2 1) (u2 2) (u2 3) v1 v0)
    refine numInduction C (fun n => graphValue E f n.val (D.compute m i j n).val) p ![f,o,i.val,j.val] ?_
    intro n
    simp only [p,sat_ex,sat_inf,sat_eval,call_clause,Option.elim]
    change (∃ y, graphValue E f n.val y ∧
      satisfies E (canonical (.test m)) ![o,i.val,j.val,n.val,y]) ↔ _
    simp only [C.R (.test m) i j n,exists_eq_right]
    rfl

section
variable [Nonempty (carrier E A)] {w : carrier E A} {D' : Machine E w.val}
  (C : Context D' canonical)
local notation "R" => RelIn E A
local notation "I" => Absolute.pull (o := w) d.down D'
local notation "J" => Num R w
local notation "up" => liftNum E (carrier E A)

include d C
omit [Nonempty (carrier E A)] in
theorem gridInRank : ∃ z f : carrier E A, voidSet R z ∧ GridRec R w z f ∧
    GridLinks E w.val f.val := by
  obtain ⟨z,hz,f,hf,L⟩ := gridSupplyReal.mp (gridZF C.H) w.val C.ho
  obtain ⟨p,hp,_⟩ := existsProduct E C.H w.val w.val
  have pa := d.product w.property w.property hp
  have fs : finiteSeq E p w.val f := by
    refine ⟨hf.1.1,?_⟩
    intro i t ht
    let c : Num E w.val := ⟨i,(hf.1.1.1.1 i).mpr ⟨t,ht⟩⟩
    let x := D'.ops.left c
    let y := D'.ops.right c
    have eq : i = (D'.ops.pair x y).val := congrArg Subtype.val (C.Lw.rebuild c).symm
    obtain ⟨l,hl,k⟩ := (L x.val y.val i i).1.1.mp ((C.R .pair x y c i).mpr eq)
    exact (hp t).mpr ⟨_,x.property,_,y.property,(hf.1.1.1.2 i c.property).unique hl ht ▸ k⟩
  let F : carrier E A := ⟨f,d.sequence C.H w.property pa fs⟩
  let Z : carrier E A := ⟨z,d.down _ _ (closeZero C.H C.ho.1 hz) w.property⟩
  let num (i) (hi : E i w.val) : carrier E A := ⟨i,d.down _ _ hi w.property⟩
  have nx (x y : carrier E A) (h : nextSet E x.val y.val) : nextSet R x y :=
    fun t => (h t.val).trans (or_congr Iff.rfl Subtype.val_inj)
  refine ⟨Z,F,fun t => hz t.val,⟨⟨(graphIff d.down F w).mpr hf.1.1,
    (coordsIff d.down F Z Z Z).mpr hf.1.2⟩,?_⟩,L⟩
  intro n hn
  obtain ⟨j,hj,nj,x,hx,y,hy,k,t,gt,a,na,b,nb,move⟩ := hf.2 _ hn
  let X := num x hx
  let Y := num y hy
  let a' := num a (closeNext C.H C.ho.1 hx na)
  let b' := num b (closeNext C.H C.ho.1 hy nb)
  let T : carrier E A := ⟨t,(valueMem d.down (f := F) gt).2⟩
  refine ⟨num j hj,hj,nx _ _ nj,X,hx,Y,hy,(coordsIff d.down F n X Y).mpr k,
    T,(valueIff d.down F _ T).mpr gt,a',nx _ _ na,b',nx _ _ nb,?_⟩
  exact move.imp (fun k => k.imp (fun l => l.imp
    (fun h => ⟨Subtype.ext h.1,pairDown d.down h.2⟩)
    (fun h => ⟨Subtype.ext h.1,pairDown d.down h.2⟩))
    (fun h => ⟨h.1,pairDown d.down h.2⟩)) (fun h => ⟨h.1,pairDown d.down h.2⟩)

theorem rankPair : PairForms (arith (pullLaws (o := w) d.down D' C.Lw)) pairs := by
  obtain ⟨z,f,hz,hf,L⟩ := gridInRank d C
  have eq (c x y : carrier E A) : GridCode R w c x y ↔ Coords E f.val c.val x.val y.val := by
    constructor
    · rintro ⟨a,ha,b,hb,k⟩
      exact (L _ _ _ _).1.1.mp ((gridEq C b.val a.val (voidUp d.down ha)
        (gridUp d.down hb) _ _ _).mp ((coordsIff d.down b c x y).mp k))
    · exact fun h => ⟨z,hz,f,hf,(coordsIff d.down f c x y).mpr h⟩
  have both {i : carrier E A} {x y : M} (k : Coords E f.val i.val x y) :
      x ∈ carrier E A ∧ y ∈ carrier E A := by
    obtain ⟨p,hp,l⟩ := k
    exact components d.down (valueMem d.down (f := f) hp).2 l
  apply pairFormsOf
  · intro i j y
    exact (eq y _ _).trans (((L _ _ i.val.val y.val).1.1).symm.trans
      ((C.R .pair (up i) (up j) (up i) y.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  · intro c y
    refine Iff.trans ?_ (((L c.val.val c.val.val c.val.val y.val).1.2).symm.trans
      ((C.R .left (up c) (up c) (up c) y.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
    exact ⟨fun ⟨t,h⟩ => ⟨t.val,(eq _ _ _).mp h⟩,fun ⟨t,h⟩ =>
      ⟨⟨t,(both (i := c.val) h).2⟩,(eq _ _ _).mpr h⟩⟩
  · intro c y
    refine Iff.trans ?_ (((L c.val.val c.val.val c.val.val y.val).2).symm.trans
      ((C.R .right (up c) (up c) (up c) y.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
    exact ⟨fun ⟨t,h⟩ => ⟨t.val,(eq _ _ _).mp h⟩,fun ⟨t,h⟩ =>
      ⟨⟨t,(both (i := c.val) h).1⟩,(eq _ _ _).mpr h⟩⟩

theorem rankChecks : Checks I := by
  have h := ambientChecks C
  refine ⟨⟨pullLaws d.down D' C.Lw,?_,?_,rankPair d C⟩,?_,?_,?_,?_⟩
  · intro x y g
    exact Subtype.ext (extSet C.H fun t =>
      ⟨fun ht => (g ⟨t,d.down _ _ ht x.property⟩).mp ht,
       fun ht => (g ⟨t,d.down _ _ ht y.property⟩).mpr ht⟩)
  · intro x hx
    rcases h.pred x.val hx with hz|⟨i,hi,nx⟩
    · exact .inl fun t => hz t.val
    · let j : carrier E A := ⟨i,d.down _ _ hi w.property⟩
      exact .inr ⟨j,hi,fun t => (nx t.val).trans (or_congr Iff.rfl
        (show t.val = j.val ↔ t = j from Subtype.val_inj))⟩
  · intro c ne
    exact h.smaller (up c) (fun k => ne (fun x => k x.val))
  · intro m i j
    obtain ⟨f,gf,v⟩ := h.graphs m (up i) (up j)
    have fs : finiteSeq E w.val w.val f := by
      refine ⟨gf,?_⟩
      intro x y hy
      have hx := (gf.1.1 x).mpr ⟨y,hy⟩
      rw [(gf.1.2 _ hx).unique hy (v ⟨x,hx⟩)]
      exact (D'.compute m (up i) (up j) ⟨x,hx⟩).property
    let F : carrier E A := ⟨f,d.sequence C.H w.property w.property fs⟩
    exact ⟨F,(graphIff d.down F w).mpr gf,fun c =>
      (valueIff d.down F _ _).mpr (v (up c))⟩
  · intro f gf c
    obtain ⟨r,hr,gr⟩ := h.restrict f.val ((graphIff d.down _ _).mp gf) (up c)
    let r' : carrier E A := ⟨r,d.subset f.property (fun z hz => ((hr z).mp hz).1)⟩
    refine ⟨r',?_,(graphIff d.down _ _).mpr gr⟩
    intro z
    refine (hr z.val).trans (and_congr_right' ⟨?_,?_⟩)
    · rintro ⟨x,hx,y,k⟩
      obtain ⟨xa,ya⟩ := components d.down z.property k
      exact ⟨⟨x,xa⟩,hx,⟨y,ya⟩,pairDown d.down k⟩
    · rintro ⟨x,hx,y,k⟩
      exact ⟨x.val,hx,y.val,pairUp d.down k⟩
  · intro m i j f step c
    apply (valueIff d.down _ _ _).mpr
    refine h.induction m (up i) (up j) f.val ?_ (up c)
    intro n ih
    obtain ⟨t,rfl⟩ := numOnto d.down n
    exact (valueIff d.down _ _ _).mp (step t fun a ha =>
      (valueIff d.down _ _ _).mpr (ih (up a) ha))

end
end Computations
open Computations

include d in
theorem ClosedRank.separate [Nonempty (carrier E A)] (H : modelsZF E) {l : ℕ}
    (p : Form (Option (Fin l))) : satisfies (RelIn E A) (separation p) default := by
  apply (separationSemantics _ _).mpr
  intro a v
  let w : Fin (l+1) → M := Fin.cons A (Subtype.val ∘ v)
  let dom : Form (Option (Option (Fin (l+1)))) := mem none (some (some 0))
  let q := translate dom (Option.map Fin.succ) p
  obtain ⟨b,hb,_⟩ := exactSubset E H q w a.val
  have ba := d.subset a.property (fun t ht => ((hb t).mp ht).1)
  refine ⟨⟨b,ba⟩,fun t => (hb t.val).trans (and_congr_right' ?_)⟩
  exact (interpretation E (carrier E A) dom (Option.map Fin.succ) p (fun i => i.elim t v)
    (fun i => i.elim t.val w) (by rintro (_|j) <;> simp [w]) (fun _ => Iff.rfl)).symm

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  (g : Bridge E Y A B f)
include g
omit [Nonempty M] in
theorem Bridge.sent (p : L.Sentence) :
    satisfies (RelIn E A) p default ↔ satisfies (RelIn E B) p default := by
  have e := g.el (FirstOrder.Language.Formula.relabel (Empty.elim : Empty → Fin 0) p)
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  let _ := interpret (RelIn E A)
  let _ := interpret (RelIn E B)
  simp only [satisfies,FirstOrder.Language.Formula.realize_relabel] at e
  rw [Subsingleton.elim (Fin.elim0 ∘ Empty.elim : Empty → carrier E A) default,
    Subsingleton.elim (Fin.elim0 ∘ Empty.elim : Empty → carrier E B) default] at e
  exact e

theorem Bridge.fixed (H : modelsZF E) (ho : leastInductive E o) (oa : E o A) :
    ∀ i, E i o → graphValue E f i i := by
  have oy := g.omegaMembers H ho oa
  apply indBy H ho (fun i => graphValue E f i i)
    (Core.eval (some (0 : Fin 1)) none none) (fun _ => f) (fun _ => sat_eval ..)
  · intro z hz
    obtain ⟨t,ft,_⟩ := g.gf.1.2 z (oy _ (closeZero H ho.1 hz))
    have e := g.el (empty (0 : Fin 1)) (fun _ => g.left ft) (fun _ => g.right ft) (fun _ => ft)
    rw [sat_empty,sat_empty] at e
    have eq := voidEq H (voidUp g.db (z := g.right ft) (e.mp (fun x => hz x.val))) hz
    exact (show t = z from eq) ▸ ft
  · intro i j hi hj fi
    obtain ⟨t,ft,_⟩ := g.gf.1.2 j (oy _ (closeNext H ho.1 hi hj))
    have e := g.el (Core.successor (0 : Fin 2) 1) ![g.left fi,g.left ft] ![g.right fi,g.right ft]
      (by intro l; fin_cases l; exact fi; exact ft)
    rw [Compiler.sat_succ,Compiler.sat_succ] at e
    have n : nextSet E i t := nextUp g.db (i := g.right fi) (j := g.right ft)
      (e.mp fun x => (hj x.val).trans (or_congr Iff.rfl
        (show x.val = (g.left fi).val ↔ x = g.left fi from Subtype.val_inj)))
    exact (nextEq H n hj) ▸ ft
end

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)]
  {w : carrier E A} {z : carrier E B} {D' : Machine E w.val}
  (g : Bridge E Y A B f) (C : Context D' canonical)
include g C
theorem Bridge.collapseRep (dw : Down E (carrier E A))
    (rep : (Absolute.pull (o := w) dw D').represents P) (fw : graphValue E f w.val z.val)
    (ez : z.val = w.val) (D2 : Machine E z.val) (eq : HEq D2 D') :
    (Absolute.pull (o := z) g.db D2).represents P := by
  cases w with | mk w wa =>
  cases z with | mk z zb =>
  change z = w at ez
  subst z
  have e : D2 = D' := eq_of_heq eq
  subst D2
  let a : carrier E A := ⟨w,wa⟩
  let b : carrier E B := ⟨w,zb⟩
  let la := lower a dw
  let lb := lower b g.db
  have fix := g.fixed C.H C.ho wa
  intro op i j c y
  let i' := liftNum E (carrier E B) i
  let j' := liftNum E (carrier E B) j
  let c' := liftNum E (carrier E B) c
  obtain ⟨x,fx⟩ := (g.ran _).mp y.property
  have el := g.el (P op) ![a,(la i').val,(la j').val,(la c').val,g.left fx]
    ![b,i.val,j.val,c.val,y] (by
      intro l; fin_cases l
      · exact fw
      · exact fix _ i'.property
      · exact fix _ j'.property
      · exact fix _ c'.property
      · exact fx)
  rw [rep op (la i') (la j') (la c')] at el
  refine el.symm.trans ?_
  let t := D'.exec op i' j' c'
  have ft := fix _ t.property
  have e := g.el (Core.eq (0 : Fin 2) 1) ![g.left fx,(la t).val] ![y,(lb t).val]
    (by intro l; fin_cases l; exact fx; exact ft)
  rw [sat_eq,sat_eq] at e
  cases op <;> exact e
end

namespace Normalized

def hitCut : Form (Option (Fin 7)) :=
  hits (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none

def Supplies (R : M → M → Prop) (P : Programs) :=
  ∀ u m, ∃ w z e a r, Data R P u m w z e a r

def supplySentence (P : Programs) : L.Sentence :=
  univ (univ (exist (exist (exist (exist (exist
    (dataForm P (u5 v1) (u5 v0) v4 v3 v2 v1 v0)))))))

theorem supplyIff :
    satisfies E (supplySentence P) default ↔ Supplies E P := by
  simp only [supplySentence,sat_all,sat_ex,dataReal,Option.elim,Supplies]

structure Resources (E : M → M → Prop) (P : Programs) (S : Set M) [Nonempty S]
    (w : S) (D : Machine E w.val) (I : Machine (sub E S) w) : Prop where
  ctx : Context D P
  down : Down E S
  syn : Syntax E S P D I
  omega : leastInductive (sub E S) w
  pairing : satisfies (sub E S) pairingAx default
  powers : Powers E S w
  pads : Padding (sub E S) w I.ops.zero.val
  sep : satisfies (sub E S) (separation hitCut) default

section
variable {S : Set M} [Nonempty S] {w : S} {D' : Machine E w.val}
  {I : Machine (sub E S) w} (res : Resources E P S w D' I)
  {m' e' a' r' t' x' u' : S}
local notation "J" => Num (sub E S) w
local notation "liftN" => liftNum E S
include res

theorem Resources.normal {v z : S} (data : Data (sub E S) P u' m' v z e' a' r') :
    v = w ∧ z = I.ops.zero.val := by
  have W := weakInside res.ctx.H res.down res.syn
  exact ⟨W.ext _ _ fun t => ⟨data.1.2 _ res.omega.1 t,res.omega.2 _ data.1.1 t⟩,
    W.ext _ _ fun t => iff_of_false (data.2.1 t) (res.syn.1.empty t)⟩

theorem Resources.external (data : Data (sub E S) P u' m' w I.ops.zero.val e' a' r')
    (sl : ∀ x, E x m'.val → (E x U ↔ E x u'.val)) :
    Edges E m'.val e'.val ∧ SliceFor E true U m'.val a'.val ∧ Graph I true m' e' a' r' := by
  have h := sliceUp res.down data.2.2.2.1
  refine ⟨edgesUp res.down res.ctx res.pairing data.2.2.1,?_,?_⟩
  · exact fun x => (h x).trans (and_congr_right fun hx => (sl _ hx).symm)
  · exact (fullReal (weakInside res.ctx.H res.down res.syn) true
      ![w,I.ops.zero.val,m',e',a',r'] 0 1 2 3 4 5 rfl rfl).mp data.2.2.2.2

theorem Resources.hitIff (ok : StructureOK E true m'.val e'.val a'.val)
    (hr : Graph I true m' e' a' r') (k c : J)
    (ht : finiteSeq (sub E S) m' k.val t') (hx : E x'.val m'.val) :
    Hit (sub E S) w I.ops.zero.val m' r' k.val c.val t' x' ↔
      Pick E P true w.val D'.ops.zero.val m'.val e'.val a'.val k.val.val c.val.val t'.val x'.val := by
  obtain ⟨r,g,_⟩ := graphExists res.ctx true m'.val e'.val a'.val
  have tr (s : S) (hs : Pad (sub E S) w I.ops.zero.val m' k.val t' x' s) :
      Holds (sub E S) r' c.val s I.ops.zero.val ↔
      TrueAt E P true m'.val e'.val a'.val c.val.val s.val := by
    rw [holdsIff res.down,trueSpec res.ctx ok g]
    have z : I.ops.zero.val.val = D'.ops.zero.val :=
      congrArg Subtype.val (zeroLift res.down res.ctx res.syn)
    rw [z]
    exact compareGraph res.down res.ctx res.syn res.pairing res.powers hr g
      (padUp res.down res.ctx res.syn hs).1.1 (liftN c) _
  constructor
  · rintro ⟨s,p,h⟩
    exact ⟨s.val,padUp res.down res.ctx res.syn p,(tr s p).mp h⟩
  · rintro ⟨s,p,h⟩
    obtain ⟨t,q⟩ := res.pads m' k.val k.property t' ht x' hx
    have l := padUp res.down res.ctx res.syn q
    exact ⟨t,q,(tr t q).mpr ((truthCongr res.ctx ok p.1.1 l.1.1
      (padAgree res.ctx ((finiteIff res.down _ _ _).mp ht) p l (liftN c))).mp h)⟩

theorem Resources.exact (ok : StructureOK E true m'.val e'.val a'.val)
    (hr : Graph I true m' e' a' r') (k c : J)
    (ht : finiteSeq (sub E S) m' k.val t') :
    (∀ y : S, E y.val x'.val ↔ E y.val m'.val ∧ Hit (sub E S) w I.ops.zero.val m' r' k.val c.val t' y) ↔
    (∀ y, E y x'.val ↔ E y m'.val ∧
      Pick E P true w.val D'.ops.zero.val m'.val e'.val a'.val k.val.val c.val.val t'.val y) := by
  have eq (y : S) := and_congr_right (a := E y.val m'.val) fun hy =>
    res.hitIff ok hr k c ht (x' := y) hy
  constructor
  · intro h y
    constructor
    · intro hy
      let t : S := ⟨y,res.down _ _ hy x'.property⟩
      exact (eq t).mp ((h t).mp hy)
    · intro hy
      let t : S := ⟨y,res.down _ _ hy.1 m'.property⟩
      exact (h t).mpr ((eq t).mpr hy)
  · exact fun h y => (h y.val).trans (eq y).symm

theorem Resources.equivalence (sup : Supplies (sub E S) P)
    (sl : ∀ x, E x m'.val → (E x U ↔ E x u'.val))
    (ne : ¬ voidSet E m'.val) (p : Presentation S) :
    presentation (sub E S) P u' m' x' p ↔
    Presents E P true U m'.val x'.val (liftPres p) := by
  have W := weakInside res.ctx.H res.down res.syn
  constructor
  · rintro ⟨v,z,e,a,r,h,syn,ht,hx⟩
    obtain ⟨ev,ez⟩ := res.normal h
    subst v z
    obtain ⟨he,ha,hr⟩ := res.external h sl
    have bounds := syn
    simp only [sectionSyntax,sat_inf,memClause] at bounds
    let k : J := ⟨p.arity,bounds.1.1.1⟩
    let c : J := ⟨p.code,bounds.1.1.2⟩
    have valid := (syntaxWeak W true ![w,I.ops.zero.val,p.arity,p.code] 0 1 2 3
      k c rfl rfl rfl rfl).mp syn
    exact (presentData res.ctx he ha (liftN k) (liftN c) p.tuple.val x'.val).mpr
      ⟨(sectionSyntaxIff res.down res.ctx res.syn true k c).mp valid,
        (finiteIff res.down _ _ _).mp ht,(res.exact (edgeOK he ha ne) hr k c ht).mp hx⟩
  · intro h
    obtain ⟨v,z,e,a,r,data⟩ := sup u' m'
    obtain ⟨ev,ez⟩ := res.normal data
    subst v z
    obtain ⟨he,ha,hr⟩ := res.external data sl
    obtain ⟨hc,hk,_⟩ := bounds res.ctx h
    let k : J := ⟨p.arity,hk⟩
    let c : J := ⟨p.code,hc⟩
    obtain ⟨syn,ht,hx⟩ := (presentData res.ctx he ha (liftN k) (liftN c) p.tuple.val x'.val).mp h
    have ht' := (finiteIff res.down m' k.val p.tuple).mpr ht
    exact ⟨_,_,e,a,r,data,(syntaxWeak W true ![w,I.ops.zero.val,p.arity,p.code] 0 1 2 3
      k c rfl rfl rfl rfl).mpr ((sectionSyntaxIff res.down res.ctx res.syn true k c).mpr syn),
      ht',(res.exact (edgeOK he ha ne) hr k c ht').mpr hx⟩
end

section
variable [Nonempty (carrier E A)] {w : carrier E A} {D' : Machine E w.val}
  {I : Machine (RelIn E A) w} (res : Resources E P (carrier E A) w D' I)

include res
theorem Resources.adequate (sup : Supplies (RelIn E A) P)
    (u : carrier E A) (sl : ∀ x, E x A → (E x U ↔ E x u.val)) :
    Adequate E P A U u := by
  have slice (m : carrier E A) (x) (hx : E x m.val) := sl x (res.down x _ hx m.property)
  refine ⟨res.down,fun m x p ne => res.equivalence sup (slice m) ne p,?_,?_⟩
  · intro m x p h
    obtain ⟨hc,hk,ht⟩ := bounds res.ctx h
    have ka := res.down _ _ hk w.property
    obtain ⟨b,_,hb⟩ := res.powers m ⟨_,ka⟩ hk
    exact ⟨res.down _ _ hc w.property,ka,res.down _ _ ((hb _).mpr ht) b.property⟩
  · intro m x p ne h
    obtain ⟨v,z,e,a,r,data⟩ := sup u m
    obtain ⟨ev,ez⟩ := res.normal data
    subst v z
    obtain ⟨he,ha,hr⟩ := res.external data (slice m)
    obtain ⟨hc,hk,_⟩ := bounds res.ctx h
    let k : Num (RelIn E A) w := ⟨p.arity,hk⟩
    let c : Num (RelIn E A) w := ⟨p.code,hc⟩
    obtain ⟨_,ht,hx⟩ := (presentData res.ctx he ha (liftNum E _ k) (liftNum E _ c)
      p.tuple.val x).mp h
    have ht' := (finiteIff res.down m k.val p.tuple).mpr ht
    let v := ![w,I.ops.zero.val,m,r,p.arity,p.code,p.tuple]
    obtain ⟨y,hy⟩ := (separationSemantics _ hitCut).mp res.sep m v
    have eq : y.val = x := by
      apply extSet res.ctx.H
      intro z
      apply Iff.trans _ (hx z).symm
      apply (res.exact (x' := y) (edgeOK he ha ne) hr k c ht').mp _ z
      intro t
      exact (hy t).trans (and_congr_right' (hitsReal
        (fun i : Option (Fin 7) => i.elim t v) (some 0) (some 1) (some 2) (some 3)
        (some 4) (some 5) (some 6) none))
    exact eq ▸ y.property
end

def BaseFacts (E : M → M → Prop) (P : Programs) :=
  satisfies E pairingAx default ∧ satisfies E basics default ∧
  satisfies E padSupply default ∧ satisfies E (separation hitCut) default ∧ hasCuts E P

theorem resourcesOf {S : Set M} [Nonempty S] {w : S} {D' : Machine E w.val}
    (C : Context D' P) (down : Down E S) (facts : BaseFacts (sub E S) P)
    (rep : (Absolute.pull (o := w) down D').represents P) :
    Resources E P S w D' (Absolute.pull down D') := by
  obtain ⟨pair,h,pad,sep,cuts⟩ := facts
  have law := pullLaws (o := w) down D' C.Lw
  have W : Weak (Absolute.pull (o := w) down D') P := by
    refine ⟨?_,law,rep⟩
    intro x y h
    exact Subtype.ext (extSet C.H fun t =>
      ⟨fun ht => (h ⟨t,down _ _ ht x.property⟩).mp ht,
       fun ht => (h ⟨t,down _ _ ht y.property⟩).mpr ht⟩)
  have ho := omegaDown down C.ho
  refine ⟨C,down,⟨law,rep,codesWeak W cuts,pullExec down D',pullAccept down D',
    pullSection down D'⟩,ho,pair,?_,padSupplyReal.mp pad w ho _ law.empty,sep⟩
  obtain ⟨v,⟨hv,_⟩,stock⟩ := basicsSpec.mp h
  have e : v = w := W.ext _ _ fun t => ⟨hv.2 _ ho.1 t,ho.2 _ hv.1 t⟩
  subst v
  intro m n hn
  obtain ⟨p,hp⟩ := ((stock m).2 n hn).1
  refine ⟨p,hp,fun q => ⟨?_,?_⟩⟩
  · intro hq
    let t : S := ⟨q,down _ _ hq p.property⟩
    exact (finiteIff down m n t).mp ((hp t).mp hq)
  · intro hq
    let t : S := ⟨q,allTuples C.H down pair C.ho (stock m) n.val hn q hq⟩
    exact (hp t).mpr ((finiteIff down m n t).mpr hq)

section
variable [Nonempty (carrier E A)] {w : carrier E A} {D' : Machine E w.val}
  (C : Context D' P)
include d C
theorem rankFacts : BaseFacts (RelIn E A) P := by
  refine ⟨d.pairing C.H,d.basic C.H C.ho w.property,?_,d.separate C.H _,
    fun _ => ⟨d.separate C.H _,d.separate C.H _⟩⟩
  apply padSupplyReal.mpr
  intro v hv z hz m k hk t ht x hx
  have ow := omegaDown d.down C.ho
  have ev : v.val = w.val := extSet C.H fun i =>
    ⟨fun hi => hv.2 w ow.1 ⟨i,d.down _ _ hi v.property⟩ hi,
     fun hi => ow.2 v hv.1 ⟨i,d.down _ _ hi w.property⟩ hi⟩
  have e : v = w := Subtype.ext ev
  subst v
  have ez := voidEq C.H (voidUp d.down hz) C.Lw.empty
  obtain ⟨s,hs⟩ := padExists C ⟨k.val,hk⟩ ((finiteIff d.down m k t).mp ht) (x := x.val) hx
  let s' : carrier E A := ⟨s,d.sequence C.H w.property m.property hs.1.1⟩
  refine ⟨s',⟨(finiteIff d.down m w s').mpr hs.1.1,(valueIff d.down s' z x).mpr ?_⟩,?_⟩
  · rw [ez]
    exact hs.1.2
  intro i hi
  obtain ⟨j,hj,nj,p⟩ := hs.2 _ hi
  let j' : carrier E A := ⟨j,d.down _ _ hj w.property⟩
  refine ⟨j',hj,fun y => (nj y.val).trans (or_congr Iff.rfl Subtype.val_inj),?_⟩
  rcases p with ⟨ik,y,hy,ty,sy⟩|⟨ik,sx⟩
  · let y' : carrier E A := ⟨y,d.down _ _ hy m.property⟩
    exact .inl ⟨ik,y',hy,(valueIff d.down t i y').mpr ty,(valueIff d.down s' j' y').mpr sy⟩
  · exact .inr ⟨ik,(valueIff d.down s' j' x).mpr sx⟩
end

section
variable [Nonempty (carrier E A)] {w : carrier E A} {D' : Machine E w.val}
  {I : Machine (RelIn E A) w} (res : Resources E P (carrier E A) w D' I)
include d res
theorem graphInRank (m e a r : carrier E A) :
    Graph I true m e a r ↔ Graph D' true m.val e.val a.val r.val := by
  have row (k) : Rows D' true m.val e.val a.val (fun _ => True) r.val k ↔
      ∃ t : carrier E A, t.val = k ∧ Rows I true m e a (fun _ => True) r t := by
    constructor
    · rintro ⟨n,c,hc,_,s,h,⟨z,hz,hk⟩,hs,hh,st⟩
      obtain ⟨i,rfl⟩ := numOnto d.down n
      obtain ⟨j,rfl⟩ := numOnto d.down c
      let s' : carrier E A := ⟨s,d.sequence res.ctx.H w.property m.property hs⟩
      let h' : carrier E A := ⟨h,d.sequence res.ctx.H i.val.property m.property hh⟩
      obtain ⟨v,hv⟩ := pairInside d.down res.pairing s' h'
      obtain ⟨t,ht⟩ := pairInside d.down res.pairing j.val v
      have ez : z = v.val := (pairExists E res.ctx.H s h).unique hz hv
      subst z
      exact ⟨t,(pairExists E res.ctx.H _ _).unique ht hk,i,j,(res.syn.2.2.2.2.1 true i j).mpr hc,
        trivial,s',h',⟨v,pairDown d.down hv,pairDown d.down ht⟩,
        (finiteIff d.down m w s').mpr hs,(finiteIff d.down m i.val h').mpr hh,
        (stepIff d.down res.ctx res.syn res.pairing m e a r s' h' i j).mpr st⟩
    · rintro ⟨t,rfl,n,c,hc,_,s,h,⟨z,hz,hk⟩,hs,hh,st⟩
      exact ⟨_,_,(res.syn.2.2.2.2.1 true n c).mp hc,trivial,s.val,h.val,
        ⟨z.val,pairUp d.down hz,pairUp d.down hk⟩,(finiteIff d.down m w s).mp hs,
        (finiteIff d.down m n.val h).mp hh,(stepIff d.down res.ctx res.syn res.pairing
          m e a r s h n c).mp st⟩
  constructor
  · intro g k
    rw [row]
    exact ⟨fun h => ⟨⟨k,d.down _ _ h r.property⟩,rfl,(g _).mp h⟩,
      fun ⟨t,e,h⟩ => e ▸ (g t).mpr h⟩
  · intro g k
    change E k.val r.val ↔ _
    rw [g,row]
    exact ⟨fun ⟨t,e,h⟩ => (show t = k from Subtype.ext e) ▸ h,
      fun h => ⟨k,rfl,h⟩⟩

theorem rankSupplies : Supplies (RelIn E A) P := by
  intro u m
  obtain ⟨e,he,_⟩ := edgesEx res.ctx.H m.val
  obtain ⟨a,ha,_⟩ := sliceEx res.ctx.H true u.val m.val
  obtain ⟨r,hr,_⟩ := graphExists res.ctx true m.val e a
  obtain ⟨p,hp,_⟩ := existsProduct E res.ctx.H m.val m.val
  have ea : E e A := by
    apply d.subset (d.product m.property m.property hp)
    intro z hz
    obtain ⟨x,hx,y,hy,_,k⟩ := (he z).mp hz
    exact (hp z).mpr ⟨x,hx,y,hy,k⟩
  let e' : carrier E A := ⟨e,ea⟩
  let a' : carrier E A := ⟨a,d.subset m.property (fun x hx => ((ha x).mp hx).1)⟩
  let r' : carrier E A := ⟨r,d.truthTable res.ctx.H res.ctx.ho w.property m.property hr⟩
  refine ⟨w,I.ops.zero.val,e',a',r',res.omega,res.syn.1.empty,?_,fun x => ha x.val,?_⟩
  · intro z
    refine (he z.val).trans ⟨?_,?_⟩
    · rintro ⟨x,hx,y,hy,l,k⟩
      exact ⟨⟨x,d.down _ _ hx m.property⟩,hx,⟨y,d.down _ _ hy m.property⟩,hy,l,pairDown d.down k⟩
    · rintro ⟨x,hx,y,hy,l,k⟩
      exact ⟨x.val,hx,y.val,hy,l,pairUp d.down k⟩
  · exact (fullReal (weakInside res.ctx.H d.down res.syn) true
      ![w,I.ops.zero.val,m,e',a',r'] 0 1 2 3 4 5 rfl rfl).mpr
        ((graphInRank d res m e' a' r').mpr hr)

theorem rankRestricted [Nonempty (carrier E B)] (g : Bridge E Y A B f)
    (uy : E U Y) (my : E m Y) (ne : ¬ voidSet E m) : Restricted E P U Y m := by
  obtain ⟨_,fu,_⟩ := g.gf.1.2 _ uy
  obtain ⟨_,fm,_⟩ := g.gf.1.2 _ my
  obtain ⟨v,z,e,a,r,h⟩ := rankSupplies d res (g.left fu) (g.left fm)
  let p := exist (exist (exist (exist (dataForm P (u5 (0 : Fin 2)) (u5 1) v3 v2 v1 v0 v4))))
  obtain ⟨t,ty,ht⟩ := g.pull p ![g.left fu,g.left fm] ![g.right fu,g.right fm]
    (by intro i; fin_cases i; exact fu; exact fm)
    ⟨r,by simp only [p,sat_ex,dataReal,Option.elim]; exact ⟨v,z,e,a,h⟩⟩
  simp only [p,sat_ex,dataReal,Option.elim] at ht
  obtain ⟨v',z',e',a',h'⟩ := ht
  obtain ⟨ev,ez⟩ := res.normal h'
  subst v' z'
  obtain ⟨he,ha,hr⟩ := res.external (U := U) h' (fun _ _ => Iff.rfl)
  exact g.restricted d res.ctx w.property my ne he ha
    ((graphInRank d res (g.left fm) e' a' t).mp hr) ty
end

section
variable [Nonempty (carrier E A)] [Nonempty (carrier E B)] (g : Bridge E Y A B f)
include g
theorem sendFacts (facts : BaseFacts (RelIn E A) P) : BaseFacts (RelIn E B) P :=
  ⟨(g.sent _).mp facts.1,(g.sent _).mp facts.2.1,(g.sent _).mp facts.2.2.1,
    (g.sent _).mp facts.2.2.2.1,fun b =>
    ⟨(g.sent _).mp (facts.2.2.2.2 b).1,(g.sent _).mp (facts.2.2.2.2 b).2⟩⟩

theorem fixedOmega (C : Context D P) (oa : E o A) (ob : E o B) :
    graphValue E f o o := by
  obtain ⟨x,fx,_⟩ := g.gf.1.2 o (g.omega C oa)
  let w : carrier E B := ⟨o,ob⟩
  have h := g.el (omegaForm (0 : Fin 1)) (fun _ => g.left fx) (fun _ => g.right fx) (fun _ => fx)
  rw [omegaReal,omegaReal] at h
  have hx : leastInductive (RelIn E B) (g.right fx) :=
    h.mp (omegaDown g.da (w := g.left fx) C.ho)
  have hw := omegaDown g.db (w := w) C.ho
  have e : x = o := extSet C.H fun t =>
    ⟨fun ht => hx.2 w hw.1 ⟨t,g.db _ _ ht (g.right fx).property⟩ ht,
     fun ht => hw.2 (g.right fx) hx.1 ⟨t,g.db _ _ ht ob⟩ ht⟩
  exact e ▸ fx

theorem omegaInside (C : Context D canonical) (hk : uncountableInitialOrdinal E k)
    (fk : graphValue E f k k) : E o A ∧ E o B := by
  obtain ⟨t,ht,tk⟩ := hk.2
  have ho : leastInductive E t := (omegaReal (fun _ => t) ()).mp ht
  have eq : t = o := extSet C.H fun x => ⟨ho.2 _ C.ho.1 x,C.ho.2 _ ho.1 x⟩
  subst t
  exact ⟨g.da _ _ tk (g.left fk).property,g.db _ _ tk (g.right fk).property⟩
end

theorem checkedContext (C : Context D canonical) : Context D checkedPrograms :=
  ⟨C.H,C.ho,C.Lw,(ambientChecks C).rep⟩

theorem adequacy (C : Context D canonical) : AdequacyClaim E checkedPrograms := by
  intro k Θ A B Y f U u _ _ rc g fk fu hu
  have d := rc.closed C.H
  obtain ⟨oa,ob⟩ := omegaInside g C rc.1 fk
  let w : carrier E A := ⟨o,oa⟩
  let z : carrier E B := ⟨o,ob⟩
  have facts := rankFacts d (w := w) (D' := D) (checkedContext C)
  have rep := (rankChecks d (w := w) (D' := D) C).rep
  have res := resourcesOf (w := w) (D' := D) (checkedContext C) d.down facts rep
  have rt := g.collapseRep (w := w) (z := z) (D' := D) C d.down rep (fixedOmega g C oa ob)
    rfl D HEq.rfl
  have res' := resourcesOf (w := z) (D' := D) (checkedContext C) g.db (sendFacts g facts) rt
  have sup := rankSupplies d res
  have sup' : Supplies (RelIn E B) checkedPrograms :=
    supplyIff.mp ((g.sent _).mp (supplyIff.mpr sup))
  exact ⟨res.adequate sup (g.left fu) (fun _ _ => Iff.rfl),
    res'.adequate sup' (g.right fu) (fun x hx => ((hu x).trans (and_iff_left hx)).symm)⟩

theorem restriction (C : Context D canonical) : RestrictionClaim E checkedPrograms := by
  intro k Θ A B Y f U u _ _ rc g fk fu _ m my ne
  have d := rc.closed C.H
  obtain ⟨oa,_⟩ := omegaInside g C rc.1 fk
  let w : carrier E A := ⟨o,oa⟩
  have facts := rankFacts d (w := w) (D' := D) (checkedContext C)
  have rep := (rankChecks d (w := w) (D' := D) C).rep
  have res := resourcesOf (w := w) (D' := D) (checkedContext C) d.down facts rep
  exact rankRestricted d res g ((g.gf.1.1 _).mpr ⟨u,fu⟩) my ne

end Normalized
end JointFoundations.FND02.Core.Condensation

namespace JointFoundations.FND02
open Core Core.Absolute Core.Canonical Core.Condensation Core.Condensation.Computations
open Core.Condensation.Normalized Core.Truth

theorem measureCondensation : Specs.JointFoundations.FND02.measureCondensation_type.{w} := by
  obtain ⟨q,hq⟩ := ordersExist.{w} checkedPrograms true
  refine ⟨checkedPrograms,q,classOrder true q,?_⟩
  intro M _ E H
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,l,r⟩
  have K := checkedContext C
  refine ⟨?_,fun U => orderLaws K (hq K U),fun ac =>
    assertionOf K (hq K) ac (adequacy C) (Normalized.restriction C)⟩
  intro w hw
  obtain ⟨I,li,ri,cs⟩ := canonicalWorks H hw
  exact ⟨I,li,(checkedContext (D := I) ⟨H,hw,li,ri⟩).R,cs⟩

end JointFoundations.FND02

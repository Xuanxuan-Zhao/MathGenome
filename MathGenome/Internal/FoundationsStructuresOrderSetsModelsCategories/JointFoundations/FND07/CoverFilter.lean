import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CoverFilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 hiding boolBinaryValue boolBinaryOp boolLE boolSubset isBooleanAlgebra properBoolFilter properPowerFilter powerUltrafilter booleanPrimeIdealPrinciple powerFilterExtension
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open private extSet memReal two unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy extendGraph restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphReal evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
open private compExists flipComp dualExists dualSub dualFinite dualCover dualFamily from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP

universe w
namespace JointFoundations.FND07
open Topology.Syntax
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {X A B C D : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

theorem finiteEmpty (H : modelsZF E) :
    ∃ z, voidSet E z ∧ isFinite E z := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,hz,k⟩ := ho.1.1
  have no (a b : M) : ¬ graphValue E z a b := fun ⟨p,h,_⟩ => k p h
  exact ⟨z,k,o,ho,z,hz,z,⟨⟨fun x => ⟨fun h => (k x h).elim,
    fun ⟨y,h⟩ => (no x y h).elim⟩,fun x h => (k x h).elim⟩,
    fun x h => (k x h).elim⟩,fun x => ⟨fun h => (k x h).elim,
    fun ⟨y,h⟩ => (no y x h).elim⟩⟩

theorem finiteInsert (H : modelsZF E) (ha : isFinite E A) (b : M) :
    ∃ C, isFinite E C ∧ ∀ x, E x C ↔ E x A ∨ x = b := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := ha
  obtain ⟨s,hs,l⟩ := ho.1.2 n hn
  obtain ⟨g,app,hg⟩ := extendGraph H hf l b
  obtain ⟨C,hc,_⟩ := existsRange E H g
  refine ⟨C,⟨o,ho,s,hs,g,hg,hc⟩,?_⟩
  intro x
  rw [hc x,hr x]
  constructor
  · rintro ⟨i,p,hp,k⟩
    rcases (app p).mp hp with h|h
    · exact .inl ⟨i,p,h,k⟩
    · exact .inr (((pairEquality E H i x n b p p k h).mp rfl).2)
  · rintro (⟨i,p,hp,k⟩|rfl)
    · exact ⟨i,p,(app p).mpr (.inl hp),k⟩
    · obtain ⟨p,hp,_⟩ := pairExists E H n x
      exact ⟨n,p,(app p).mpr (.inr hp),hp⟩

theorem finiteUnion (H : modelsZF E) (ha : isFinite E A) (hb : isFinite E B) :
    ∃ C, isFinite E C ∧ ∀ x, E x C ↔ E x A ∨ E x B := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := hb
  let P := fun d => ∀ g, graphOn E g d → ∃ c, isFinite E c ∧
    ∀ x, E x c ↔ E x A ∨ ∃ i, graphValue E g i x
  let p : Form (Option (Fin 1)) := Core.univ ((Core.functionGraph v0 v1).imp
    (Core.exist (isFiniteF v0 ⊓ Core.exactSet
      (Core.mem v0 (some (some (some (some 0)))) ⊔ Core.rangeEntry v2 v0) v0)))
  have sem (d : M) : Core.satisfies E p (fun i => i.elim d (fun _ => A)) ↔ P d := by
    let _ := Core.interpret E
    simp only [Core.satisfies,p,Core.exactSet,Core.rangeEntry,univClause,existClause,
      Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,
      graphReal,evalReal,memReal,isFiniteSemantics,Option.elim]
    rfl
  suffices h : ∀ d, E d o → P d by
    obtain ⟨c,hc,k⟩ := h n hn f hf
    exact ⟨c,hc,fun x => (k x).trans (or_congr_right (hr x).symm)⟩
  apply indBy H ho P p (fun _ => A) sem
  · intro z hz g hg
    exact ⟨A,ha,fun x => ⟨Or.inl,fun h => h.elim id
      (fun ⟨i,k⟩ => (hz i ((hg.1.1 i).mpr ⟨x,k⟩)).elim)⟩⟩
  · intro d s _ hs ih g hg
    obtain ⟨r,hr,_⟩ := existsRestriction E H g d
    have gr := restrOn H hg (fun i h => (hs i).mpr (.inl h) : incl E d s) hr
    obtain ⟨c,hc,k⟩ := ih r gr
    have hd := (hs d).mpr (.inr rfl)
    obtain ⟨b,hb,ub⟩ := hg.1.2 d hd
    obtain ⟨u,hu,l⟩ := finiteInsert H hc b
    refine ⟨u,hu,?_⟩
    intro x
    rw [l,k]
    constructor
    · rintro ((h|⟨i,q,hq,t⟩)|rfl)
      · exact .inl h
      · exact .inr ⟨i,q,((hr q).mp hq).1,t⟩
      · exact .inr ⟨d,hb⟩
    · rintro (h|⟨i,hi⟩)
      · exact .inl (.inl h)
      rcases (hs i).mp ((hg.1.1 i).mpr ⟨x,hi⟩) with h|rfl
      · obtain ⟨q,hq,t⟩ := hi
        exact .inl (.inr ⟨i,q,(hr q).mpr ⟨hq,i,h,x,t⟩,t⟩)
      · exact .inr (ub x hi)


private theorem interSet (H : modelsZF E) (a b : M) : ∃ c, intersection E a b c :=
  cut H a (fun t => E t b) (Core.mem none (some (0 : Fin 1))) (fun _ => b)
    (fun _ => Iff.rfl)

private def joinSet (E : M → M → Prop) (a b c : M) :=
  ∀ t, E t c ↔ E t a ∨ E t b

private theorem joinExists (H : modelsZF E) (a b : M) : ∃ c, joinSet E a b c := by
  obtain ⟨p,hp⟩ := two H a b
  obtain ⟨c,hc⟩ := unionSet H p
  refine ⟨c,fun t => (hc t).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,k⟩
    rcases (hp u).mp hu with rfl|rfl
    · exact .inl k
    · exact .inr k
  · exact fun h => h.elim (fun k => ⟨a,(hp a).mpr (.inl rfl),k⟩)
      (fun k => ⟨b,(hp b).mpr (.inr rfl),k⟩)

private theorem pairReal {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.pair x y z) s ↔
      kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1

private def opSpec (E : M → M → Prop) (B m : M) (R : M → M → M → Prop) :=
  ∀ x y z, E x B → E y B → (boolBinaryValue E m x y z ↔ R x y z)

private theorem makeOp (H : modelsZF E) (B : M) (R : M → M → M → Prop)
    (p : Form (Option (Option (Fin 0))))
    (sem : ∀ a b, instanceRel E p Fin.elim0 a b ↔
      ∃ x y, kuratowski E x y a ∧ R x y b)
    (total : ∀ x y, E x B → E y B → ∃! z, R x y z)
    (closed : ∀ x y z, E x B → E y B → R x y z → E z B) :
    ∃ m, boolBinaryOp E B m ∧ opSpec E B m R := by
  obtain ⟨D,hd,_⟩ := existsProduct E H B B
  have key (x y a b : M) (k : kuratowski E x y a) :
      instanceRel E p Fin.elim0 a b ↔ R x y b := by
    rw [sem]
    refine ⟨?_,fun h => ⟨x,y,k,h⟩⟩
    rintro ⟨u,v,l,h⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u v a a k l).mp rfl
    exact h
  obtain ⟨m,⟨hm,ev⟩,_⟩ := exactGraph E H p Fin.elim0 D (by
    intro a ha
    obtain ⟨x,hx,y,hy,k⟩ := (hd a).mp ha
    simp only [key x y a _ k]
    exact total x y hx hy)
  refine ⟨m,⟨D,hd,hm,?_⟩,?_⟩
  · intro a b ha h
    obtain ⟨x,hx,y,hy,k⟩ := (hd a).mp ha
    exact closed x y b hx hy ((key x y a b k).mp ((ev a b).mp h).2)
  · intro x y b hx hy
    constructor
    · rintro ⟨a,k,h⟩
      exact (key x y a b k).mp ((ev a b).mp h).2
    · intro h
      obtain ⟨a,k,_⟩ := pairExists E H x y
      exact ⟨a,k,(ev a b).mpr ⟨(hd a).mpr ⟨x,hx,y,hy,k⟩,(key x y a b k).mpr h⟩⟩

private theorem powerOps (H : modelsZF E) (hB : ∀ t, E t B ↔ incl E t X) :
    ∃ m j n, boolBinaryOp E B m ∧ opSpec E B m (intersection E) ∧
      boolBinaryOp E B j ∧ opSpec E B j (joinSet E) ∧ graphOn E n B ∧
      ∀ x y, graphValue E n x y → complement E X x y := by
  obtain ⟨m,hm,sm⟩ := makeOp H B (intersection E)
    (Core.exist (Core.exist (Core.pair v1 v0 v3 ⊓ intersectionF v1 v0 v2)))
    (by
      let _ := Core.interpret E
      intros
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,pairReal,
        intersectionSemantics,Option.elim])
    (by
      intro x y _ _
      obtain ⟨z,h⟩ := interSet H x y
      exact ⟨z,h,fun _ k => extSet H fun t => (k t).trans (h t).symm⟩)
    (fun x _ z hx _ k => (hB z).mpr fun t ht => (hB x).mp hx t ((k t).mp ht).1)
  obtain ⟨j,hj,sj⟩ := makeOp H B (joinSet E)
    (Core.exist (Core.exist (Core.pair v1 v0 v3 ⊓ Core.exactSet
      (Core.mem v0 v2 ⊔ Core.mem v0 v1) v2)))
    (by
      let _ := Core.interpret E
      intros
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,pairReal,
        Core.exactSet,univClause,Formula.realize_iff,Formula.realize_sup,memReal,Option.elim]
      rfl)
    (by
      intro x y _ _
      obtain ⟨z,h⟩ := joinExists H x y
      exact ⟨z,h,fun _ k => extSet H fun t => (k t).trans (h t).symm⟩)
    (fun x y z hx hy k => (hB z).mpr fun t ht =>
      ((k t).mp ht).elim ((hB x).mp hx t) ((hB y).mp hy t))
  let p := complementF (some (some (0 : Fin 1))) v1 v0
  let v : Fin 1 → M := fun _ => X
  have sem (a b : M) : instanceRel E p v a b ↔ complement E X a b :=
    complementSemantics E (fun i : Option (Option (Fin 1)) => i.elim b (fun l => l.elim a v))
      (some (some (0 : Fin 1))) v1 v0
  obtain ⟨n,⟨hn,ev⟩,_⟩ := exactGraph E H p v B (by
    intro a _
    simp only [sem]
    exact compExists H X a)
  exact ⟨m,j,n,hm,sm,hj,sj,hn,fun x y h => (sem x y).mp ((ev x y).mp h).2⟩


open private closedOp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrimeExtension

omit [Nonempty M] in
private theorem meetOrder {m x y : M} (sm : opSpec E B m (intersection E))
    (hx : E x B) (hy : E y B) : boolLE E m x y ↔ incl E x y :=
  (sm x y x hx hy).trans ⟨fun k t h => ((k t).mp h).2,
    fun k t => ⟨fun h => ⟨h,k t h⟩,And.left⟩⟩

private theorem powerAlgebra (H : modelsZF E) (hB : ∀ t, E t B ↔ incl E t X)
    {z : M} (hz : voidSet E z) :
    ∃ m j n, isBooleanAlgebra E B z X m j n ∧ opSpec E B m (intersection E) := by
  obtain ⟨m,j,n,hm,sm,hj,sj,hn,sn⟩ := powerOps H hB
  have bot : E z B := (hB z).mpr fun t h => (hz t h).elim
  have top : E X B := (hB X).mpr fun _ h => h
  refine ⟨m,j,n,⟨⟨⟨bot,top,hm,hj,?_,?_,?_,?_,?_⟩,?_,?_⟩,hn,?_⟩,sm⟩
  · intro x hx
    exact ⟨(meetOrder sm hx hx).mpr fun _ h => h,
      (meetOrder sm bot hx).mpr fun t h => (hz t h).elim,
      (meetOrder sm hx top).mpr ((hB x).mp hx)⟩
  · intro x y hx hy h k
    exact extSet H fun t => ⟨(meetOrder sm hx hy).mp h t,(meetOrder sm hy hx).mp k t⟩
  · intro x y u hx hy hu h k
    exact (meetOrder sm hx hu).mpr fun t ht =>
      (meetOrder sm hy hu).mp k t ((meetOrder sm hx hy).mp h t ht)
  · intro x y a hx hy h t ht
    rw [meetOrder sm ht (closedOp hm hx hy h),meetOrder sm ht hx,meetOrder sm ht hy]
    have k := (sm x y a hx hy).mp h
    exact ⟨fun l => ⟨fun i hi => ((k i).mp (l i hi)).1,fun i hi => ((k i).mp (l i hi)).2⟩,
      fun ⟨l,r⟩ i hi => (k i).mpr ⟨l i hi,r i hi⟩⟩
  · intro x y a hx hy h t ht
    rw [meetOrder sm (closedOp hj hx hy h) ht,meetOrder sm hx ht,meetOrder sm hy ht]
    have k := (sj x y a hx hy).mp h
    exact ⟨fun l => ⟨fun i hi => l i ((k i).mpr (.inl hi)),fun i hi => l i ((k i).mpr (.inr hi))⟩,
      fun ⟨l,r⟩ i hi => ((k i).mp hi).elim (l i) (r i)⟩
  · intro x y a hx hy ha u v t r hu hv ht hr
    apply (sj v t r (closedOp hm hx hy hv) (closedOp hm hx ha ht)).mpr
    intro i
    rw [(sm x u r hx (closedOp hj hy ha hu)).mp hr i,(sj y a u hy ha).mp hu i,
      (sm x y v hx hy).mp hv i,(sm x a t hx ha).mp ht i,and_or_left]
  · intro x y a hx hy ha u v t r hu hv ht hr
    apply (sm v t r (closedOp hj hx hy hv) (closedOp hj hx ha ht)).mpr
    intro i
    rw [(sj x u r hx (closedOp hm hy ha hu)).mp hr i,(sm y a u hy ha).mp hu i,
      (sj x y v hx hy).mp hv i,(sj x a t hx ha).mp ht i,or_and_left]
  · intro x y hx h
    have k := sn x y h
    have hy := (hB y).mpr fun i hi => ((k i).mp hi).1
    refine ⟨hy,(sm x y z hx hy).mpr ?_,(sj x y X hx hy).mpr ?_⟩
    · exact fun i => iff_of_false (hz i) (fun l => ((k i).mp l.2).2 l.1)
    · intro i
      exact ⟨fun hi => (Classical.em (E i x)).imp_right fun l => (k i).mpr ⟨hi,l⟩,
        fun l => l.elim ((hB x).mp hx i) ((hB y).mp hy i)⟩

private theorem properIff (H : modelsZF E) (hB : ∀ t, E t B ↔ incl E t X)
    {z m : M} (hz : voidSet E z) (sm : opSpec E B m (intersection E)) (F : M) :
    properPowerFilter E X F ↔ properBoolFilter E B z X m F := by
  constructor
  · rintro ⟨⟨sub,top,up,meet⟩,ne⟩
    have s : boolSubset E F B := fun x hx => (hB x).mpr (sub x hx)
    refine ⟨⟨s,top,?_,?_⟩,?_⟩
    · intro x y hx hy l
      exact up x y hx ((hB y).mp hy) ((meetOrder sm (s x hx) hy).mp l)
    · intro x y a hx hy l
      obtain ⟨b,hb,k⟩ := meet x y hx hy
      rwa [show a = b from extSet H fun t =>
        ((sm x y a (s x hx) (s y hy)).mp l t).trans (k t).symm]
    · intro h
      obtain ⟨t,k⟩ := ne z h
      exact hz t k
  · rintro ⟨⟨s,top,up,meet⟩,ne⟩
    refine ⟨⟨fun x hx => (hB x).mp (s x hx),top,?_,?_⟩,?_⟩
    · intro x y hx hy l
      have k := (hB y).mpr hy
      exact up x y hx k ((meetOrder sm (s x hx) k).mpr l)
    · intro x y hx hy
      obtain ⟨a,k⟩ := interSet H x y
      exact ⟨a,meet x y a hx hy ((sm x y a (s x hx) (s y hy)).mpr k),k⟩
    · intro a ha
      by_contra h
      exact ne ((show a = z from extSet H fun i =>
        iff_of_false (fun l => h ⟨i,l⟩) (hz i)) ▸ ha)

theorem powerExtensionOfBPI (H : modelsZF E) (bp : booleanPrimeIdealPrinciple E) :
    powerFilterExtension E := by
  intro X F hf
  obtain ⟨B,hB⟩ := power H X
  obtain ⟨z,hz,_⟩ := finiteEmpty H
  obtain ⟨m,j,n,alg,sm⟩ := powerAlgebra H hB hz
  have iffF := properIff H hB hz sm
  obtain ⟨U,⟨hu,maxU⟩,sub⟩ := (bpiEquivalences E H).2.1.mp bp B z X m j n alg F
    ((iffF F).mp hf)
  exact ⟨U,⟨(iffF U).mpr hu,fun G hg => maxU G ((iffF G).mp hg)⟩,sub⟩


private theorem basicMeet (H : modelsZF E) (ha : basicIntersection E X D A)
    (hb : basicIntersection E X D B) (hc : intersection E A B C) :
    basicIntersection E X D C := by
  obtain ⟨S,hs,fs,ks⟩ := ha
  obtain ⟨T,ht,ft,kt⟩ := hb
  obtain ⟨R,fr,kr⟩ := finiteUnion H fs ft
  refine ⟨R,fun a h => ((kr a).mp h).elim (hs a) (ht a),fr,?_⟩
  intro x
  rw [hc x,ks x,kt x]
  exact ⟨fun ⟨l,r⟩ => ⟨l.1,fun a h => ((kr a).mp h).elim (l.2 a) (r.2 a)⟩,
    fun h => ⟨⟨h.1,fun a l => h.2 a ((kr a).mpr (.inl l))⟩,
      ⟨h.1,fun a r => h.2 a ((kr a).mpr (.inr r))⟩⟩⟩

theorem filterOfFIP (H : modelsZF E) (hd : finiteIntersectionProperty E X D) :
    ∃ F, (∀ A, E A F ↔ incl E A X ∧ ∃ V, basicIntersection E X D V ∧ incl E V A) ∧
      properPowerFilter E X F ∧ incl E D F := by
  obtain ⟨P,hp⟩ := power H X
  let p : Form (Option (Fin 2)) :=
    Core.exist (basicIntersectionF (some (some 0)) (some (some 1)) v0 ⊓ Core.subset v0 v1)
  let v : Fin 2 → M := fun i => if i = 0 then X else D
  obtain ⟨F,hf⟩ := cut H P (fun A => ∃ V, basicIntersection E X D V ∧ incl E V A) p v (by
    let _ := Core.interpret E
    intro a
    simp only [Core.satisfies,p,existClause,Formula.realize_inf,basicIntersectionSemantics,
      Core.subset,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim]
    rfl)
  simp only [hp] at hf
  obtain ⟨z,hz,fz⟩ := finiteEmpty H
  refine ⟨F,hf,⟨⟨fun a ha => ((hf a).mp ha).1,?_,?_,?_⟩,?_⟩,?_⟩
  · exact (hf X).mpr ⟨fun _ h => h,X,⟨z,fun a h => (hz a h).elim,fz,
      fun x => ⟨fun h => ⟨h,fun a l => (hz a l).elim⟩,And.left⟩⟩,fun _ h => h⟩
  · intro a b ha hb l
    obtain ⟨_,V,k,s⟩ := (hf a).mp ha
    exact (hf b).mpr ⟨hb,V,k,fun x h => l x (s x h)⟩
  · intro a b ha hb
    obtain ⟨sa,V,kv,sv⟩ := (hf a).mp ha
    obtain ⟨_,W,kw,sw⟩ := (hf b).mp hb
    obtain ⟨c,hc⟩ := interSet H a b
    obtain ⟨u,hu⟩ := interSet H V W
    refine ⟨c,(hf c).mpr ⟨fun t h => sa t ((hc t).mp h).1,u,basicMeet H kv kw hu,?_⟩,hc⟩
    exact fun t h => (hc t).mpr ⟨sv t ((hu t).mp h).1,sw t ((hu t).mp h).2⟩
  · intro a ha
    obtain ⟨_,V,⟨S,hs,fs,k⟩,sv⟩ := (hf a).mp ha
    obtain ⟨x,hx⟩ := hd.2 S hs fs
    exact ⟨x,sv x ((k x).mpr hx)⟩
  · intro a ha
    obtain ⟨S,fs,k⟩ := finiteInsert H fz a
    have one (b : M) (h : E b S) : b = a :=
      ((k b).mp h).resolve_left (hz b)
    refine (hf a).mpr ⟨hd.1 a ha,a,⟨S,fun b h => (one b h).symm ▸ ha,fs,?_⟩,fun _ h => h⟩
    intro x
    exact ⟨fun h => ⟨hd.1 a ha x h,fun b l => (one b l).symm ▸ h⟩,
      fun h => h.2 a ((k a).mpr (.inr rfl))⟩

theorem coverFilter : Specs.JointFoundations.FND07.coverFilter_type.{w} := by
  intro M _ E H bp X T C ht hc _ hn
  obtain ⟨D,hd⟩ := dualExists H X C
  have fam : familyOn E X C := fun a ha => ht.1 a (hc a ha)
  have closed : ∀ b, E b D → isClosed E X T b := by
    intro b hb
    obtain ⟨a,ha,k⟩ := (hd b).mp hb
    exact ⟨fun x hx => ((k x).mp hx).1,a,hc a ha,flipComp (fam a ha) k⟩
  have fip : finiteIntersectionProperty E X D := by
    refine ⟨fun b hb => (closed b hb).1,?_⟩
    intro S hs fs
    by_contra k
    obtain ⟨P,hp⟩ := dualExists H X S
    exact hn ⟨P,dualSub H fam hd hs hp,dualFinite H hp fs,(dualCover H hp).mpr k⟩
  obtain ⟨F,hf,proper,sub⟩ := filterOfFIP H fip
  obtain ⟨U,hu,ext⟩ := powerExtensionOfBPI H bp X F proper
  exact ⟨D,F,U,hd,closed,fip,hf,proper,sub,hu,ext,fun a ha => ext a (sub a ha)⟩

end JointFoundations.FND07

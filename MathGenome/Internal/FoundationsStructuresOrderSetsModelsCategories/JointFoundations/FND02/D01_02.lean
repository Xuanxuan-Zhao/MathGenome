import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SplittingPreparation
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private memReal eqReal extSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private clubR Clubs.both from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections

namespace Splitting
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k s t a f g i j b c d x y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private theorem dominates (H : modelsZF E) (oa : isOrdSet E a)
    (seq : increasingCofinal E a a f) (v : graphValue E f i x) : ¬ E x i := by
  obtain ⟨u,hu⟩ := cut H a (fun j => ∃ y, graphValue E f j y ∧ E y j)
    (exist (Core.eval (↑₂ (0 : Fin 1)) v1 v0 ⊓ Core.mem v0 v1)) ![f] (by
      intro j
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,memReal,Option.elim]
      rfl)
  intro xi
  obtain ⟨j,hj,mn⟩ := oa.2.1 u (fun j h => ((hu j).mp h).1)
    ⟨i,(hu i).mpr ⟨(seq.1.1.1 i).mpr ⟨x,v⟩,x,v,xi⟩⟩
  obtain ⟨ja,y,w,yj⟩ := (hu j).mp hj
  have ya := oa.1 j ja y yj
  obtain ⟨z,r⟩ := (seq.1.1.1 y).mp ya
  exact mn y ((hu y).mpr ⟨ya,z,r,seq.2.2 y j z y yj r w⟩) yj

/-- Below an earlier member r of t, coordinates less than r reach at least
every x below r. Their values need not themselves be below r yet. -/
private def Row (E : M → M → Prop) (t a f : M) :=
  (∃ d, graphOn E f d) ∧
  (∃ c, isRange E f c ∧ isClub E a c ∧ ∀ x, E x c → ¬ E x t) ∧
  ∀ r, E r t → E r a → ∀ x, E x r → ∃ i, E i r ∧
    ∃ y, graphValue E f i y ∧ (E x y ∨ x = y)

private def rowF (t a f : α) : Form α :=
  exist (Core.functionGraph (some f) v0) ⊓
  exist (univ ((Core.mem v0 v1).iff (Core.rangeEntry (↑₂ f) v0)) ⊓
    Core.club (some a) v0 ⊓ Core.ball v0 (Core.mem v0 (↑₂ t)).not) ⊓
  Core.ball t ((Core.mem v0 (some a)).imp (Core.ball v0 (Core.bex v1
    (exist (Core.eval (↑₄ f) v1 v0 ⊓ (Core.mem v2 v0 ⊔ Core.eq v2 v0))))))

private theorem rows (C : Clubs.Context E k) (st : isStationary E k t)
    (cases' : (∃ m, E m k ∧ ∀ a, E a t → E m a ∧ isCofinality E a m ∧
      avoidingEnumeration E t a m) ∨
      ∀ a, E a t → regularUncountable E a ∧ avoidingEnumeration E t a a) :
    ∃ g, graphOn E g t ∧ ∀ a f, graphValue E g a f → Row E t a f := by
  obtain ⟨p,hp,_⟩ := existsProduct E C.zf k k
  obtain ⟨A,hA⟩ := power C.zf p
  have spec (a f) : instanceRel E (rowF (↑₂ (0 : Fin 1)) v1 v0) ![t] a f ↔ Row E t a f := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,rowF,Core.ball,Core.bex,Core.rangeEntry,
      existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,
      Formula.realize_imp,Formula.realize_not,memReal,eqReal,realGraph,realEval,clubR,
      Option.elim,Row,isRange,and_assoc]
    rfl
  have ex (a) (ha : E a t) : ∃ f, E f A ∧ Row E t a f := by
    have ak := st.1 a ha
    have aux (d f c) (sub : setIncl E d k) (gf : graphOn E f d)
        (rc : isRange E f c) (hc : isClub E a c) : E f A := by
      apply (hA f).mpr
      intro z hz
      obtain ⟨i,hi,y,w⟩ := gf.2 z hz
      exact (hp z).mpr ⟨i,sub i hi,y,C.ord.1 a ak y
        (hc.2.1 y ((rc y).mpr ⟨i,z,hz,w⟩)),w⟩
    rcases cases' with ⟨m,mk,h⟩|h
    · obtain ⟨_,_,f,c,q,rc,hc,miss,_⟩ := h a ha
      refine ⟨f,aux m f c (C.ord.1 m mk) q.1 rc hc,⟨m,q.1⟩,⟨c,rc,hc,miss⟩,?_⟩
      intro r rt ra x xr
      obtain ⟨y,_,yc,xy⟩ := hc.2.2.2 x (hc.1.1.1 r ra x xr)
      obtain ⟨i,v⟩ := (rc y).mp yc
      exact ⟨i,(ordMember hc.1.1 ra).1 m (h r rt).1 i
        ((q.1.1.1 i).mpr ⟨y,v⟩),y,v,xy⟩
    · obtain ⟨_,f,c,q,rc,hc,miss,_⟩ := h a ha
      refine ⟨f,aux a f c (C.ord.1 a ak) q.1 rc hc,⟨a,q.1⟩,⟨c,rc,hc,miss⟩,?_⟩
      intro r _ ra x xr
      have xa := hc.1.1.1 r ra x xr
      obtain ⟨y,v⟩ := (q.1.1.1 x).mp xa
      refine ⟨x,xr,y,v,?_⟩
      rcases hc.1.1.2.2.2.1 x xa y (hc.2.1 y ((rc y).mpr ⟨x,v⟩)) with e|e|e
      · exact .inr e
      · exact .inl e
      · exact (dominates C.zf hc.1.1 q v e).elim
  obtain ⟨g,gg,hg⟩ := Clubs.choose C.zf C.ac t A _ _ _ spec ex
  exact ⟨g,gg,fun a f v => (hg a f v).2⟩


private def Val (E : M → M → Prop) (g i a y : M) :=
  ∃ f, graphValue E g a f ∧ graphValue E f i y

private def valF (g i a y : α) : Form α :=
  exist (Core.eval (some g) (some a) v0 ⊓ Core.eval v0 (some i) (some y))

private theorem valR (g i a y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (valF g i a y) s ↔
      Val E (s g) (s i) (s a) (s y) := by
  let _ := interpret E
  simp only [valF,Val,existClause,Formula.realize_inf,realEval,Option.elim]

private def Avoid (E : M → M → Prop) (k g i b c : M) :=
  isClub E k c ∧ ∀ a, E a c → ∀ y, Val E g i a y → ¬ E b y

private def avoidF (k g i b c : α) : Form α :=
  Core.club k c ⊓ Core.ball c (univ ((valF (↑₂ g) (↑₂ i) v1 v0).imp
    (Core.mem (↑₂ b) v0).not))

private theorem avoidR (k g i b c : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (avoidF k g i b c) s ↔
      Avoid E (s k) (s g) (s i) (s b) (s c) := by
  let _ := interpret E
  simp only [avoidF,Avoid,Core.ball,univClause,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_not,clubR,valR,memReal,Option.elim]

private theorem abovePoint (C : Clubs.Context E k) (st : isStationary E k t)
    (hk : E b k) : ∃ a, E a t ∧ E b a := by
  obtain ⟨u,hu⟩ := cut C.zf k (E b) (Core.mem (some (0 : Fin 1)) v0)
    ![b] (fun _ => memReal _ _ _ _)
  have cu : isClub E k u := by
    refine ⟨C.lim,fun a h => ((hu a).mp h).1,?_,?_⟩
    · intro a ak la ma
      by_contra no
      apply la.2.1
      intro x xa
      obtain ⟨y,ya,yu,_⟩ := ma x xa
      exact no ((hu a).mpr ⟨ak,la.1.1 y ya b ((hu y).mp yu).2⟩)
    intro x hx
    obtain ⟨y,hy,by',xy⟩ := Clubs.both C.lim hk hx
    exact ⟨y,hy,(hu y).mpr ⟨hy,by'⟩,.inl xy⟩
  obtain ⟨a,au,at'⟩ := st.2.2 u cu
  exact ⟨a,at',((hu a).mp au).2⟩


private theorem coordinate (C : Clubs.Context E k) (st : isStationary E k t)
    (gg : graphOn E g t) (hg : ∀ a f, graphValue E g a f → Row E t a f) :
    ∃ i, E i k ∧ ∀ b, E b k → ¬ ∃ c, Avoid E k g i b c := by
  by_contra no
  have ex (i) (hi : E i k) : ∃ b, E b k ∧ ∃ c, Avoid E k g i b c := by
    by_contra h
    exact no ⟨i,hi,fun b hb v => h ⟨b,hb,v⟩⟩
  obtain ⟨B,gB,hB⟩ := Clubs.choose C.zf C.ac k k
    (fun i b => ∃ c, Avoid E k g i b c)
    (exist (avoidF (↑₃ 0) (↑₃ 1) v2 v1 v0)) ![k,g] (by
      intro i b
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,existClause,avoidR,Option.elim]
      rfl) ex
  obtain ⟨A,hA⟩ := power C.zf k
  obtain ⟨D,gD,hD⟩ := Clubs.choose C.zf C.ac k A
    (fun i c => ∃ b, graphValue E B i b ∧ Avoid E k g i b c)
    (exist (Core.eval (↑₃ 2) v2 v0 ⊓ avoidF (↑₃ 0) (↑₃ 1) v2 v0 v1)) ![k,g,B] (by
      intro i c
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,avoidR,
        Option.elim]
      rfl) (by
      intro i hi
      obtain ⟨b,v⟩ := (gB.1.1 i).mp hi
      obtain ⟨c,hc⟩ := (hB i b v).2
      exact ⟨c,(hA c).mpr hc.1.2.1,b,v,hc⟩)
  obtain ⟨u,hu,cu⟩ := Clubs.closure C gB (fun i b w => (hB i b w).1)
  obtain ⟨r,ru,rt⟩ := st.2.2 u cu
  obtain ⟨rk,lr,closed⟩ := (hu r).mp ru
  obtain ⟨v,hv,cv⟩ := Clubs.diagonal C gD (by
    intro i c w
    obtain ⟨_,_,hc⟩ := (hD i c w).2
    exact hc.1)
  obtain ⟨z,hz,sz⟩ := Clubs.stationaryIntersection C st cv
  obtain ⟨a,az,ra⟩ := abovePoint C sz rk
  obtain ⟨ha,av⟩ := (hz a).mp az
  obtain ⟨f,w⟩ := (gg.1.1 a).mp ha
  obtain ⟨_,⟨c,rc,hc,miss⟩,reach⟩ := hg a f w
  refine miss r (hc.2.2.1 r ra lr ?_) rt
  intro x xr
  obtain ⟨i,ir,y,q,xy⟩ := reach r rt ra x xr
  obtain ⟨d,u',ad⟩ := ((hv.2.2 a).mp av).2 i (hc.1.1.1 r ra i ir)
  obtain ⟨b,p,_,avoid⟩ := (hD i d u').2
  have br := closed i b ir p
  have yc := (rc y).mpr ⟨i,q⟩
  refine ⟨y,?_,yc,xy⟩
  rcases hc.1.1.2.2.2.1 b (hc.1.1.1 r ra b br) y (hc.2.1 y yc) with e|e|e
  · exact e ▸ br
  · exact (avoid a ad y ⟨f,w,q⟩ e).elim
  · exact lr.1.1 b br y e


omit [Nonempty M] in
private theorem uniqueVal (gg : graphOn E g t)
    (hg : ∀ a f, graphValue E g a f → Row E t a f)
    (v : Val E g i a x) (w : Val E g i a y) : x = y := by
  obtain ⟨f,hf,p⟩ := v
  obtain ⟨l,hl,q⟩ := w
  obtain rfl := (gg.1.2 a ((gg.1.1 a).mpr ⟨f,hf⟩)).unique hf hl
  obtain ⟨d,gd⟩ := (hg a f hf).1
  exact (gd.1.2 i ((gd.1.1 i).mpr ⟨x,p⟩)).unique p q

private def Good (E : M → M → Prop) (k g i j : M) :=
  ∀ c, isClub E k c → ∃ a, E a c ∧ Val E g i a j

private theorem fiberAbove (C : Clubs.Context E k) (st : isStationary E k t)
    (gg : graphOn E g t) (hg : ∀ a f, graphValue E g a f → Row E t a f)
    (no : ¬ ∃ c, Avoid E k g i b c) :
    ∃ j, E j k ∧ E b j ∧ Good E k g i j := by
  obtain ⟨u,hu⟩ := cut C.zf t (fun a => ∃ y, Val E g i a y ∧ E b y)
    (exist (valF (↑₂ 0) (↑₂ 1) v1 v0 ⊓ Core.mem (↑₂ 2) v0)) ![g,i,b] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,valR,memReal,Option.elim]
      rfl)
  have su : isStationary E k u := by
    refine ⟨fun a h => st.1 a ((hu a).mp h).1,C.lim,fun c hc => ?_⟩
    by_contra miss
    refine no ⟨c,hc,fun a ha y v h => miss ⟨a,ha,(hu a).mpr ⟨?_,y,v,h⟩⟩⟩
    obtain ⟨f,hf,_⟩ := v
    exact (gg.1.1 a).mpr ⟨f,hf⟩
  let p : Form (Option (Option (Fin 2))) := valF (↑₂ 0) (↑₂ 1) v1 v0
  have spec (a y) : instanceRel E p ![g,i] a y ↔ Val E g i a y := valR _ _ _ _ _
  obtain ⟨f,⟨gf,hf⟩,_⟩ := exactGraph E C.zf p ![g,i] u (by
    intro a ha
    obtain ⟨y,v,_⟩ := ((hu a).mp ha).2
    exact ⟨y,(spec a y).mpr v,fun z w => uniqueVal gg hg ((spec a z).mp w) v⟩)
  have down (a y) (v : graphValue E f a y) : E y a := by
    obtain ⟨l,w,q⟩ := (spec a y).mp ((hf a y).mp v).2
    obtain ⟨c,rc,hc,_⟩ := (hg a l w).2.1
    exact hc.2.1 y ((rc y).mpr ⟨i,q⟩)
  obtain ⟨j,z,jk,hz,sz⟩ := pressingDown E C.zf C.ac k C.reg u f su gf
    (fun a y v => C.ord.1 a (su.1 a ((hf a y).mp v).1) y (down a y v))
    (fun a y v _ => down a y v)
  have val (a) (h : E a z) := (spec a j).mp ((hf a j).mp ((hz a).mp h).2).2
  refine ⟨j,jk,?_,fun c hc => ?_⟩
  · obtain ⟨o,_,ok⟩ := C.reg.2.2
    obtain ⟨a,az,_⟩ := abovePoint C sz ok
    obtain ⟨y,v,h⟩ := ((hu a).mp ((hz a).mp az).1).2
    exact uniqueVal gg hg v (val a az) ▸ h
  · obtain ⟨a,ha,az⟩ := sz.2.2 c hc
    exact ⟨a,ha,val a az⟩

private theorem indices (C : Clubs.Context E k) (st : isStationary E k t)
    (gg : graphOn E g t) (hg : ∀ a f, graphValue E g a f → Row E t a f)
    (co : ∀ b, E b k → ¬ ∃ c, Avoid E k g i b c) :
    ∃ J, sameSize E J k ∧ ∀ j, E j J → Good E k g i j := by
  obtain ⟨J,hJ⟩ := cut C.zf k (Good E k g i)
    (univ ((Core.club (↑₂ 0) v0).imp
      (Core.bex v0 (valF (↑₃ 1) (↑₃ 2) v0 v2)))) ![k,g,i] (by
      intro j
      let _ := interpret E
      simp only [Core.satisfies,univClause,Formula.realize_imp,clubR,Core.bex,
        existClause,Formula.realize_inf,valR,Option.elim,Good]
      rfl)
  have sub : setIncl E J k := fun j h => ((hJ j).mp h).1
  have cof : isCofinalIn E k J := by
    refine ⟨C.ord,sub,fun b hb => ?_⟩
    obtain ⟨j,jk,bj,h⟩ := fiberAbove C st gg hg (co b hb)
    exact ⟨j,(hJ j).mpr ⟨jk,h⟩,.inl bj⟩
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E C.zf C.ac J
  have cmp := cardinalComparison E C.zf J k l k hl (selfCard C.zf C.reg.1)
  refine ⟨J,cmp.2.mpr ?_,fun j h => ((hJ j).mp h).2⟩
  exact (cmp.1.mp (inclusionInjection C.zf sub)).resolve_left
    (fun lk => C.reg.2.1.2 l lk ⟨J,cof,hl⟩)


private def Label (E : M → M → Prop) (g i h x n : M) :=
  ∃ j, Val E g i x j ∧ graphValue E h j n

private def labelF (g i h x n : α) : Form α :=
  exist (valF (some g) (some i) (some x) v0 ⊓ Core.eval (some h) v0 (some n))

private theorem labelR (g i h x n : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (labelF g i h x n) s ↔
      Label E (s g) (s i) (s h) (s x) (s n) := by
  let _ := interpret E
  simp only [labelF,Label,existClause,Formula.realize_inf,valR,realEval,Option.elim]

private def Assigned (E : M → M → Prop) (g i h o x n : M) :=
  Label E g i h x n ∨ (n = o ∧ ¬ ∃ m, Label E g i h x m)

private def assignF (g i h o x n : α) : Form α :=
  labelF g i h x n ⊔ (Core.eq n o ⊓
    (exist (labelF (some g) (some i) (some h) (some x) v0)).not)

private theorem assignR (g i h o x n : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (assignF g i h o x n) s ↔
      Assigned E (s g) (s i) (s h) (s o) (s x) (s n) := by
  let _ := interpret E
  simp only [assignF,Assigned,Formula.realize_sup,Formula.realize_inf,Formula.realize_not,
    existClause,labelR,eqReal,Option.elim]

private theorem pieces (H : modelsZF E) (k s g i h o : M) :
    ∃ p, graphOn E p k ∧ ∀ n u, graphValue E p n u →
      ∀ x, E x u ↔ E x s ∧ Assigned E g i h o x n := by
  let q : Form (Option (Option (Fin 5))) :=
    univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓
      assignF (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) v0 v2))
  let v := ![s,g,i,h,o]
  have spec (n u) : instanceRel E q v n u ↔
      ∀ x, E x u ↔ E x s ∧ Assigned E g i h o x n := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,q,v,univClause,Formula.realize_iff,
      Formula.realize_inf,memReal,assignR,Option.elim]
    rfl
  obtain ⟨p,⟨gp,hp⟩,_⟩ := exactGraph E H q v k (by
    intro n _
    obtain ⟨u,hu⟩ := cut H s (fun x => Assigned E g i h o x n)
      (assignF (some 0) (some 1) (some 2) (some 3) v0 (some 4)) ![g,i,h,o,n]
      (fun _ => assignR _ _ _ _ _ _ _)
    exact ⟨u,(spec n u).mpr hu,fun w hw =>
      extSet H (fun x => ((spec n w).mp hw x).trans (hu x).symm)⟩)
  exact ⟨p,gp,fun n u w => (spec n u).mp ((hp n u).mp w).2⟩

end Splitting
open Splitting

theorem stationarySplitting : Specs.JointFoundations.FND02.stationarySplitting_type.{w} := by
  intro M _ E H ac k reg s hs
  have C : Clubs.Context E k := ⟨H,ac,reg⟩
  obtain ⟨t,ts,st,_,cases'⟩ := splittingPreparation E H ac k reg s hs
  obtain ⟨g,gg,hg⟩ := rows C st cases'
  obtain ⟨i,_,co⟩ := coordinate C st gg hg
  obtain ⟨J,⟨h,gh,rh,_⟩,good⟩ := indices C st gg hg co
  obtain ⟨o,_,ok⟩ := reg.2.2
  obtain ⟨p,gp,hp⟩ := pieces H k s g i h o
  refine ⟨p,gp,?_,?_,?_⟩
  · intro n u v
    have sub : setIncl E u s := fun x hx => ((hp n u v x).mp hx).1
    refine ⟨sub,fun x hx => hs.1 x (sub x hx),C.lim,fun c hc => ?_⟩
    obtain ⟨j,w⟩ := (rh n).mp ((gp.1.1 n).mpr ⟨u,v⟩)
    obtain ⟨a,ha,q⟩ := good j ((gh.1.1 j).mpr ⟨n,w⟩) c hc
    refine ⟨a,ha,(hp n u v a).mpr ⟨ts a ?_,.inl ⟨j,q,w⟩⟩⟩
    obtain ⟨f,hf,_⟩ := q
    exact (gg.1.1 a).mpr ⟨f,hf⟩
  · intro n m u v x w z xu xv
    have hn := ((hp n u w x).mp xu).2
    have hm := ((hp m v z x).mp xv).2
    rcases hn with l|⟨e,no⟩ <;> rcases hm with r|⟨d,none'⟩
    · obtain ⟨j,q,b⟩ := l
      obtain ⟨j',q',b'⟩ := r
      obtain rfl := uniqueVal gg hg q q'
      exact (gh.1.2 j ((gh.1.1 j).mpr ⟨n,b⟩)).unique b b'
    · exact (none' ⟨n,l⟩).elim
    · exact (no ⟨m,r⟩).elim
    · exact e.trans d.symm
  · intro x xs
    have ex : ∃ n, E n k ∧ Assigned E g i h o x n := by
      by_cases l : ∃ n, Label E g i h x n
      · obtain ⟨n,j,q,b⟩ := l
        exact ⟨n,(rh n).mpr ⟨j,b⟩,.inl ⟨j,q,b⟩⟩
      · exact ⟨o,ok,.inr ⟨rfl,l⟩⟩
    obtain ⟨n,nk,q⟩ := ex
    obtain ⟨u,v⟩ := (gp.1.1 n).mp nk
    exact ⟨n,u,nk,v,(hp n u v x).mpr ⟨xs,q⟩⟩

end JointFoundations.FND02

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.UniformReplies
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousTuples
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 hiding univ exist functionGraph
open JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees Recode
open HomogeneousTuples.Increasing
open private satAll satEx satImp satIff satAnd satOr satNot satMem satEq satEmpty satSucc satGraph satVal satPair satRestr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private cut indBy nextEq voidEq valSub seqIff restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private Increasing.tup Increasing.rt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousTuples
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w a t b k p q D V n m s f g r x y R B A T S : M}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace UniformReplies
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
variable {α : Type}
private def Same (E : M → M → Prop) (f g : M) :=
  ∀ z, (∃ i, graphValue E f i z) ↔ ∃ j, graphValue E g j z

private def sameF (f g : α) : Form α :=
  univ ((exist (Core.eval (↑₂ f) v0 v1)).iff (exist (Core.eval (↑₂ g) v0 v1)))

private theorem satSame (ρ : α → M) (f g : α) :
    Core.satisfies E (sameF f g) ρ ↔ Same E (ρ f) (ρ g) := by
  simp only [Same,sameF,satAll,satIff,satEx,satVal,Option.elim]

private theorem satTuple (ρ : α → M) (n k f : α) :
    Core.satisfies E (Increasing.tup n k f) ρ ↔ tuple E (ρ n) (ρ k) (ρ f) :=
  Increasing.rt n k f ρ

private def CanSort (E : M → M → Prop) (k n : M) :=
  ∀ f, seqOn E k n f → oneOne E f → ∃ g, tuple E n k g ∧ Same E f g

-- Remove the least entry by moving the final entry to its old index.
private theorem remove (H : modelsZF E) (sn : nextSet E n m)
    (hf : seqOn E k m f) (inj : oneOne E f) {j d : M} (hj : graphValue E f j d) :
    ∃ g, seqOn E k n g ∧ oneOne E g ∧
      ∀ z, (∃ i, graphValue E g i z) ↔ (∃ i, graphValue E f i z) ∧ z ≠ d := by
  let P (i z : M) := (i = j ∧ graphValue E f n z) ∨ (i ≠ j ∧ graphValue E f i z)
  let φ : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eval (↑₂ 1) (↑₂ 2) v0) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eval (↑₂ 1) v1 v0)
  have real (i z) : instanceRel E φ ![j,f,n] i z ↔ P i z := by
    simp only [instanceRel,φ,P,satOr,satAnd,satEq,satVal,satNot,Option.elim,Ne]
    rfl
  have total (i) (hi : E i n) : ∃! z, P i z := by
    by_cases e : i = j
    · simp only [P,e,true_and,ne_eq,not_true_eq_false,false_and,or_false]
      exact hf.1.1.2 n ((sn n).mpr (.inr rfl))
    · simp only [P,e,false_and,ne_eq,not_false_eq_true,true_and,false_or]
      exact hf.1.1.2 i ((sn i).mpr (.inl hi))
  obtain ⟨g,hg,val⟩ := graphOfFormula H n P φ _ real total
  have back (i z) (h : graphValue E g i z) :
      (∃ i, graphValue E f i z) ∧ z ≠ d := by
    obtain ⟨hi,h⟩ := (val _ _).mp h
    rcases h with ⟨rfl,h⟩|⟨ne,h⟩
    · refine ⟨⟨_,h⟩,?_⟩
      rintro rfl
      exact noSelf H n ((inj _ _ _ ⟨hj,h⟩) ▸ hi)
    · exact ⟨⟨_,h⟩,fun e => ne (inj _ _ _ ⟨e ▸ h,hj⟩)⟩
  refine ⟨g,⟨hg,?_⟩,?_,fun z => ⟨?_,?_⟩⟩
  · intro i z h
    obtain ⟨u,hu⟩ := (back i z h).1
    exact hf.2 _ _ hu
  · rintro i l z ⟨h,h'⟩
    obtain ⟨hi,h⟩ := (val _ _).mp h
    obtain ⟨hl,h'⟩ := (val _ _).mp h'
    rcases h with ⟨e,h⟩|⟨_,h⟩ <;> rcases h' with ⟨e',h'⟩|⟨_,h'⟩
    · exact e.trans e'.symm
    · exact (noSelf H n ((inj _ _ _ ⟨h',h⟩) ▸ hl)).elim
    · exact (noSelf H n ((inj _ _ _ ⟨h,h'⟩) ▸ hi)).elim
    · exact inj _ _ _ ⟨h,h'⟩
  · rintro ⟨i,h⟩
    exact back i z h
  · rintro ⟨⟨i,h⟩,ne⟩
    have e : i ≠ j := fun eq => ne (single hf.1 (eq ▸ h) hj)
    rcases (sn i).mp ((hf.1.1.1 i).mpr ⟨z,h⟩) with hi|rfl
    · exact ⟨i,(val i z).mpr ⟨hi,.inr ⟨e,h⟩⟩⟩
    · exact ⟨j,(val j z).mpr ⟨((sn j).mp ((hf.1.1.1 j).mpr ⟨d,hj⟩)).resolve_right
        (Ne.symm e),.inl ⟨rfl,h⟩⟩⟩

private theorem sortStep (H : modelsZF E) (hw : leastInductive E w) (ok : isOrdSet E k)
    (hn : E n w) (sn : nextSet E n m) (ih : CanSort E k n) : CanSort E k m := by
  intro f hf inj
  obtain ⟨L,hl,_⟩ := existsRange E H f
  obtain ⟨z,hz⟩ := (hf.1.1.1 n).mp ((sn n).mpr (.inr rfl))
  obtain ⟨d,hd,minD⟩ := minimalMember H L ⟨z,(hl z).mpr ⟨n,hz⟩⟩
  obtain ⟨j,hj⟩ := (hl d).mp hd
  obtain ⟨g,hg,ig,rangeG⟩ := remove H sn hf inj hj
  obtain ⟨u,hu,su⟩ := ih g hg ig
  have C : Opening.Context E w k d := ⟨H,hw,hf.2 _ _ hj⟩
  have bound : Opening.Bound E w n m := .inl ⟨hn,sn⟩
  obtain ⟨v,hv,sh⟩ := Opening.push C bound (x := u) ⟨hu.1,hu.2.1⟩
  have split (i l) (h : graphValue E v i l) :
      (voidSet E i ∧ l = d) ∨ ∃ a, E a n ∧ nextSet E a i ∧ graphValue E u a l := by
    rcases Opening.casesIndex C bound ((hv.1.1.1 i).mpr ⟨l,h⟩) with e|⟨a,ha,sa⟩
    · obtain ⟨b,hb,vb⟩ := sh.1
      rw [voidEq H hb e] at vb
      exact .inl ⟨e,single hv.1 h vb⟩
    obtain ⟨c,hc⟩ := (hu.1.1.1 a).mp ha
    obtain ⟨b,_,sb,vb⟩ := sh.2 a c hc
    rw [nextEq H sb sa] at vb
    exact .inr ⟨a,ha,sa,(single hv.1 h vb).symm ▸ hc⟩
  have back (i l) (h : graphValue E u i l) :=
    (rangeG l).mp ((su l).mpr ⟨i,h⟩)
  refine ⟨v,⟨hv.1,hv.2,?_⟩,?_⟩
  · intro i j x y ij vx vy
    rcases split j y vy with ⟨e,_⟩|⟨b,hb,sb,ub⟩
    · exact (e _ ij).elim
    rcases split i x vx with ⟨_,ex⟩|⟨a,ha,sa,ua⟩
    · subst x
      obtain ⟨hy,ne⟩ := back _ _ ub
      exact ((ordinalComparison E H d y (ordMember ok C.move)
        (ordMember ok (hu.2.1 _ _ ub))).1).resolve_right
          (fun h => h.elim (Ne.symm ne) (minD y ((hl y).mpr hy)))
    exact hu.2.2 _ _ _ _ ((Opening.succLT C (Opening.index C bound ha)
      (Opening.index C bound hb) sa sb).mp ij) ua ub
  · intro l
    constructor
    · intro h
      by_cases e : l = d
      · subst l
        obtain ⟨i,_,hi⟩ := sh.1
        exact ⟨i,hi⟩
      obtain ⟨i,hi⟩ := (su l).mp ((rangeG l).mpr ⟨h,e⟩)
      obtain ⟨b,_,_,vb⟩ := sh.2 _ _ hi
      exact ⟨b,vb⟩
    · rintro ⟨i,hi⟩
      rcases split _ _ hi with ⟨_,rfl⟩|⟨a,_,_,ua⟩
      · exact ⟨_,hj⟩
      exact (back _ _ ua).1

private theorem sortAll (H : modelsZF E) (hw : leastInductive E w) (ok : isOrdSet E k) :
    ∀ n, E n w → CanSort E k n := by
  let φ : Form (Option (Fin 1)) := univ ((InternalPlays.seqOn (↑₂ 0) v1 v0).imp
    ((InternalPlays.oneOne v0).imp (exist (Increasing.tup v2 (↑₃ 0) v0 ⊓ sameF v1 v0))))
  refine indBy H hw (CanSort E k) φ (fun _ => k) ?_ ?_ (fun _ _ => sortStep H hw ok)
  · intro n
    simp only [φ,CanSort,satAll,satImp,InternalPlays.seqOnReal,InternalPlays.oneOneReal,
      satEx,satAnd,satTuple,satSame,Option.elim]
  · intro z hz f hf _
    exact ⟨f,⟨hf.1,hf.2,fun i j _ y _ _ h =>
      (hz j ((hf.1.1.1 j).mpr ⟨y,h⟩)).elim⟩,fun _ => Iff.rfl⟩

private theorem noRise (H : modelsZF E) (hf : Embeds E n R k f)
    (hg : Embeds E n R k g) (same : Same E f g)
    {i c d : M} (fi : graphValue E f i c) (gi : graphValue E g i d) : ¬ E c d := by
  intro cd
  let P (z : M) := ∃ j l, graphValue E f j z ∧ graphValue E g j l ∧ E z l
  let φ : Form (Option (Fin 2)) :=
    exist (exist (Core.eval (↑₃ 0) v1 v2 ⊓ (Core.eval (↑₃ 1) v1 v0 ⊓ Core.mem v2 v0)))
  obtain ⟨L,hL⟩ := cut H k P φ ![f,g] (by
    intro z
    simp only [φ,P,satEx,satAnd,satVal,satMem,Option.elim]
    rfl)
  obtain ⟨z,hz,minZ⟩ := minimalMember H L
    ⟨c,(hL c).mpr ⟨hf.1.2 _ _ fi,i,d,fi,gi,cd⟩⟩
  obtain ⟨_,j,l,fj,gj,zl⟩ := (hL z).mp hz
  obtain ⟨a,ga⟩ := (same z).mp ⟨j,fj⟩
  obtain ⟨b,fa⟩ := (hf.1.1.1.1 a).mp ((hg.1.1.1.1 a).mpr ⟨_,ga⟩)
  have bz := (hf.2 _ _ _ _ fa fj).mp ((hg.2 _ _ _ _ ga gj).mpr zl)
  exact minZ b ((hL b).mpr ⟨hf.1.2 _ _ fa,a,z,fa,ga,bz⟩) bz

private theorem rigid (H : modelsZF E) (ok : isOrdSet E k) (hf : Embeds E n R k f)
    (hg : Embeds E n R k g) (same : Same E f g) : f = g := by
  apply graphSame H hf.1.1 hg.1.1
  intro i c fi
  obtain ⟨d,gi⟩ := (hg.1.1.1.1 i).mp ((hf.1.1.1.1 i).mpr ⟨_,fi⟩)
  rcases (ordinalComparison E H c d (ordMember ok (hf.1.2 _ _ fi))
    (ordMember ok (hg.1.2 _ _ gi))).1 with h|h|h
  · exact (noRise H hf hg same fi gi h).elim
  · rwa [h]
  exact (noRise H hg hf (fun z => (same z).symm) gi fi h).elim

private theorem liftEq (H : modelsZF E) (hs : graphOn E s n)
    {r' : M} (hr : Lift E w p n s f r) (hr' : Lift E w p n s f r') : r = r' := by
  apply graphSame H hr.1 hr'.1
  intro i z hi
  obtain ⟨z',hi'⟩ := (hr'.1.1.1 i).mp ((hr.1.1.1 i).mpr ⟨_,hi⟩)
  obtain ⟨x,y,hx,kz,hp,hn⟩ := hr.2 _ _ hi
  obtain ⟨x',y',hx',kz',hp',hn'⟩ := hr'.2 _ _ hi'
  have eq : y = y' := by
    by_cases h : E i p
    · obtain ⟨m,_,sm,rm⟩ := hp h
      obtain ⟨m',_,sm',rm'⟩ := hp' h
      rw [nextEq H sm' sm] at rm'
      exact (existsRestriction E H f m).unique rm rm'
    exact voidEq H (hn h) (hn' h)
  rwa [(pairEquality E H _ _ _ _ _ _ kz kz').mpr ⟨single hs hx hx',eq⟩]

private theorem injEmbed (H : modelsZF E) (hw : leastInductive E w)
    (pres : Presentation E w a t b p D V) (hn : E n w)
    (hx : E x D) (rx : graphValue E V x R) (hf : Embeds E n R B f) : oneOne E f := by
  obtain ⟨e,F,U,_,_,ass⟩ := pres.2.1
  obtain ⟨T,ht⟩ := (ass.1.1.1 x).mp hx
  have cmp := (ass.2.2.1 x hx T R ht rx).2.2.2.1.2.2.2.1
  rintro i j z ⟨hi,hj⟩
  have sub := (omegaOrder E H w hw).1 n hn
  by_contra ne
  rcases cmp i (sub i ((hf.1.1.1.1 i).mpr ⟨_,hi⟩))
    j (sub j ((hf.1.1.1.1 j).mpr ⟨_,hj⟩)) ne with l|l
  · exact noSelf H z ((hf.2 _ _ _ _ hi hj).mp l)
  exact noSelf H z ((hf.2 _ _ _ _ hj hi).mp l)

private def ProjectsTo (E : M → M → Prop) (p u c : M) :=
  ∃ m, graphOn E u m ∧ graphOn E c m ∧
    ∀ i z, graphValue E u i z → ∃ x y, graphValue E c i x ∧ kuratowski E x y z ∧
      (¬ E i p → voidSet E y)

private def Visit (E : M → M → Prop) (w k p D V S n s h r : M) :=
  E r S ∧ ∃ x R f, E x D ∧ isRestriction E x n s ∧ graphValue E V x R ∧
    Embeds E n R k f ∧ Same E f h ∧ Lift E w p n s f r

private def Reply (E : M → M → Prop) (w k p q D V S n s h c : M) :=
  E n q ∧ ∃ r u, Visit E w k p D V S n s h r ∧
    E u S ∧ child E w n r u ∧ ProjectsTo E p u c

private theorem visitEq (H : modelsZF E) (ok : isOrdSet E k)
    (pres : Presentation E w a t b p D V) (hs : word E w a n s)
    {h r' : M} (v : Visit E w k p D V S n s h r)
    (v' : Visit E w k p D V S n s h r') : r = r' := by
  obtain ⟨_,x,R,f,_,sx,rx,hf,sf,lf⟩ := v
  obtain ⟨_,y,L,g,_,sy,ry,hg,sg,lg⟩ := v'
  obtain ⟨e,F,U,_,_,ass⟩ := pres.2.1
  have agree : Agree E x y n := fun i hi z =>
    ⟨fun h => valSub (subRestr sy) (atRestr sx hi h),
     fun h => valSub (subRestr sx) (atRestr sy hi h)⟩
  have fg : f = g := by
    apply rigid H ok hf _ (fun z => (sf z).trans (sg z).symm)
    refine ⟨hg.1,fun i j c d hi hj => ?_⟩
    exact (ass.2.2.2 x y R L rx ry n hs.1 agree i
      ((hg.1.1.1.1 i).mpr ⟨_,hi⟩) j ((hg.1.1.1.1 j).mpr ⟨_,hj⟩)).trans
        (hg.2 i j c d hi hj)
  subst g
  exact liftEq H hs.2.1 lf lg

private theorem replyEq (H : modelsZF E) (ok : isOrdSet E k)
    (pres : Presentation E w a t b p D V) (hs : word E w a n s)
    (st : strategy E w A T q S) {h c d : M}
    (rc : Reply E w k p q D V S n s h c)
    (rd : Reply E w k p q D V S n s h d) : c = d := by
  obtain ⟨nq,r,u,vr,us,cu,m,gu,gc,pc⟩ := rc
  obtain ⟨_,r',v,vr',vs,cv,l,gv,gd,pd⟩ := rd
  have eq := visitEq H ok pres hs vr vr'
  subst r'
  obtain ⟨_,_,_,_,_,_,_,_,_,lr⟩ := vr'
  have hu := st.2 r n ⟨vr.1,(st.1.2.1.atLength H vr.1 lr.1).1,nq⟩ u v ⟨us,vs,cu,cv⟩
  subst v
  have e := domEq H gu gv
  subst l
  apply graphSame H gc gd
  intro i x hx
  obtain ⟨z,hz⟩ := (gu.1.1 i).mp ((gc.1.1 i).mpr ⟨_,hx⟩)
  obtain ⟨x',y',hx',pz,_⟩ := pc _ _ hz
  obtain ⟨b,l,hb,qz,_⟩ := pd _ _ hz
  rwa [single gc hx hx',((pairEquality E H _ _ _ _ _ _ pz qz).mp rfl).1]

private theorem projected (dec : Decorated E w a t k p A T)
    (st : strategy E w A T q S) {u : M} (us : E u S) :
    ∃ c, E c t ∧ ProjectsTo E p u c := by
  obtain ⟨m,c,hc,gc,gu,proj⟩ := (dec.2 u).mp (st.1.2.2.1 u us)
  refine ⟨c,hc,m,gu,gc.2.1,fun i z h => ?_⟩
  obtain ⟨x,y,hx,hz,_,e⟩ := proj i z h
  exact ⟨x,y,hx,hz,e⟩

private theorem sameMove (H : modelsZF E) (np : ¬ E n p)
    {c u v z z' : M} (pu : ProjectsTo E p u c) (pv : ProjectsTo E p v c)
    (hu : graphValue E u n z) (hv : graphValue E v n z') : z = z' := by
  obtain ⟨_,_,gc,pc⟩ := pu
  obtain ⟨x,y,hx,hz,hy⟩ := pc _ _ hu
  obtain ⟨_,_,_,pd⟩ := pv
  obtain ⟨l,d,hl,hz',hd⟩ := pd _ _ hv
  exact (pairEquality E H _ _ _ _ _ _ hz hz').mpr
    ⟨single gc hx hl,voidEq H (hy np) (hd np)⟩

private def Good (E : M → M → Prop) (w t k p q D V S n s h c : M) :=
  E c t ∧ ∀ d, E d t → Reply E w k p q D V S n s h d → d = c

private def Table (E : M → M → Prop) (w t k p q D V S s F : M) :=
  ∃ n L, graphOn E s n ∧ graphOn E F L ∧ ∀ h, seqOn E k n h →
    E h L ∧ ∀ c, graphValue E F h c → Good E w t k p q D V S n s h c

section Syntax
variable (ρ : α → M)

private def embedsF (n R k f : α) : Form α :=
  InternalPlays.seqOn k n f ⊓
    (univ (univ (univ (univ ((Core.eval (↑₄ f) v3 v1).imp ((Core.eval (↑₄ f) v2 v0).imp ((Core.eval (↑₄ R) v3 v2).iff (Core.mem v1 v0))))))))

private theorem satEmbeds (n R k f : α) :
    Core.satisfies E (embedsF n R k f) ρ ↔
      Embeds E (ρ n) (ρ R) (ρ k) (ρ f) := by
  simp only [embedsF,Embeds,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim]
  rfl

private def liftF (w p n s f r : α) : Form α :=
  functionGraph r n ⊓
    (univ (univ ((Core.eval (↑₂ r) v1 v0).imp (exist (exist (Core.eval (↑₄ s) v3 v1 ⊓
    (Core.pair v1 v0 v2 ⊓
    ((Core.mem v3 (↑₄ p)).imp (exist (Core.mem v0 (↑₅ w) ⊓
    (Core.successor (some v3) v0 ⊓
    (Core.restriction (↑₅ f) v0 v1)))) ⊓
    (((Core.mem v3 (↑₄ p)).not).imp (Core.empty v0))))))))))

private theorem satLift (w p n s f r : α) :
    Core.satisfies E (liftF w p n s f r) ρ ↔
      Lift E (ρ w) (ρ p) (ρ n) (ρ s) (ρ f) (ρ r) := by
  simp only [liftF,Lift,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim]

private def projectsToF (p u c : α) : Form α :=
  exist (functionGraph (some u) v0 ⊓
    (functionGraph (some c) v0 ⊓
    (univ (univ ((Core.eval (↑₃ u) v1 v0).imp (exist (exist (Core.eval (↑₅ c) v3 v1 ⊓
    (Core.pair v1 v0 v2 ⊓
    (((Core.mem v3 (↑₅ p)).not).imp (Core.empty v0)))))))))))

private theorem satProjectsTo (p u c : α) :
    Core.satisfies E (projectsToF p u c) ρ ↔
      ProjectsTo E (ρ p) (ρ u) (ρ c) := by
  simp only [projectsToF,ProjectsTo,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim]

private def visitF (w k p D V S n s h r : α) : Form α :=
  Core.mem r S ⊓
    (exist (exist (exist (Core.mem v2 (↑₃ D) ⊓
    (Core.restriction v2 (↑₃ n) (↑₃ s) ⊓
    (Core.eval (↑₃ V) v2 v1 ⊓
    (embedsF (↑₃ n) v1 (↑₃ k) v0 ⊓
    (sameF v0 (↑₃ h) ⊓
    (liftF (↑₃ w) (↑₃ p) (↑₃ n) (↑₃ s) v0 (↑₃ r))))))))))

private theorem satVisit (w k p D V S n s h r : α) :
    Core.satisfies E (visitF w k p D V S n s h r) ρ ↔
      Visit E (ρ w) (ρ k) (ρ p) (ρ D) (ρ V) (ρ S) (ρ n) (ρ s) (ρ h) (ρ r) := by
  simp only [visitF,Visit,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim,satEmbeds,satLift]

private def replyF (w k p q D V S n s h c : α) : Form α :=
  Core.mem n q ⊓
    (exist (exist (visitF (↑₂ w) (↑₂ k) (↑₂ p) (↑₂ D) (↑₂ V) (↑₂ S) (↑₂ n) (↑₂ s) (↑₂ h) v1 ⊓
    (Core.mem v0 (↑₂ S) ⊓
    (InternalPlays.child (↑₂ w) (↑₂ n) v1 v0 ⊓
    (projectsToF (↑₂ p) v0 (↑₂ c)))))))

private theorem satReply (w k p q D V S n s h c : α) :
    Core.satisfies E (replyF w k p q D V S n s h c) ρ ↔
      Reply E (ρ w) (ρ k) (ρ p) (ρ q) (ρ D) (ρ V) (ρ S) (ρ n) (ρ s) (ρ h) (ρ c) := by
  simp only [replyF,Reply,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim,satProjectsTo,satVisit]

private def goodF (w t k p q D V S n s h c : α) : Form α :=
  Core.mem c t ⊓
    (univ ((Core.mem v0 (some t)).imp ((replyF (some w) (some k) (some p) (some q) (some D) (some V) (some S) (some n) (some s) (some h) v0).imp (Core.eq v0 (some c)))))

private theorem satGood (w t k p q D V S n s h c : α) :
    Core.satisfies E (goodF w t k p q D V S n s h c) ρ ↔
      Good E (ρ w) (ρ t) (ρ k) (ρ p) (ρ q) (ρ D) (ρ V) (ρ S) (ρ n) (ρ s) (ρ h) (ρ c) := by
  simp only [goodF,Good,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim,satReply]

private def tableF (w t k p q D V S s F : α) : Form α :=
  exist (exist (functionGraph (↑₂ s) v1 ⊓
    (functionGraph (↑₂ F) v0 ⊓
    (univ ((InternalPlays.seqOn (↑₃ k) v2 v0).imp (Core.mem v0 v1 ⊓
    (univ ((Core.eval (↑₄ F) v1 v0).imp (goodF (↑₄ w) (↑₄ t) (↑₄ k) (↑₄ p) (↑₄ q) (↑₄ D) (↑₄ V) (↑₄ S) v3 (↑₄ s) v1 v0)))))))))

private theorem satTable (w t k p q D V S s F : α) :
    Core.satisfies E (tableF w t k p q D V S s F) ρ ↔
      Table E (ρ w) (ρ t) (ρ k) (ρ p) (ρ q) (ρ D) (ρ V) (ρ S) (ρ s) (ρ F) := by
  simp only [tableF,Table,satAll,satEx,satAnd,satImp,satIff,satNot,satVal,satGraph,
    satRestr,satPair,satSucc,satEmpty,satMem,satEq,InternalPlays.seqOnReal,
    InternalPlays.childReal,satSame,Option.elim,satGood]
end Syntax

private theorem makeTable (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ok : isOrdSet E k) (tree : treeCode E w a t)
    (pres : Presentation E w a t b p D V) (st : strategy E w A T q S)
    (hs : word E w a n s) : ∃ F, Table E w t k p q D V S s F := by
  obtain ⟨L,hL,_⟩ := existsMaps E H n k
  let φ : Form (Option (Option (Fin 10))) :=
    goodF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) (↑₂ 6) (↑₂ 7) (↑₂ 8) (↑₂ 9) v1 v0 ⊓
    (Core.empty v0 ⊔ replyF (↑₂ 0) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) (↑₂ 6) (↑₂ 7) (↑₂ 8) (↑₂ 9) v1 v0)
  let params := ![w,t,k,p,q,D,V,S,n,s]
  have real (h c) : instanceRel E φ params h c ↔
      Good E w t k p q D V S n s h c ∧ (voidSet E c ∨ Reply E w k p q D V S n s h c) := by
    simp only [instanceRel,φ,satAnd,satOr,satGood,satEmpty,satReply,Option.elim]
    rfl
  have total (h) (_ : E h L) : ∃ c, instanceRel E φ params h c := by
    by_cases e : ∃ c, E c t ∧ Reply E w k p q D V S n s h c
    · obtain ⟨c,hc,rc⟩ := e
      exact ⟨c,(real h c).mpr ⟨⟨hc,fun _ _ rd => replyEq H ok pres hs st rd rc⟩,.inr rc⟩⟩
    obtain ⟨c,hc,empty⟩ := tree.1
    exact ⟨c,(real h c).mpr ⟨⟨hc,fun d hd rd => (e ⟨d,hd,rd⟩).elim⟩,.inl empty⟩⟩
  obtain ⟨F,gF,val⟩ := Los.chooseGraph H ac φ params total
  refine ⟨F,n,L,hs.2.1,gF,fun h hh => ?_⟩
  have hl := (hL h).mpr ((seqIff H k n h).mp hh)
  exact ⟨hl,fun c v => ((real h c).mp (val h hl c v)).1⟩

private theorem tables (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ok : isOrdSet E k) (tree : treeCode E w a t)
    (pres : Presentation E w a t b p D V) (st : strategy E w A T q S) :
    ∃ G, graphOn E G t ∧ ∀ s, E s t → ∀ F, graphValue E G s F → Table E w t k p q D V S s F := by
  let φ : Form (Option (Option (Fin 8))) :=
    tableF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) (↑₂ 6) (↑₂ 7) v1 v0
  let params := ![w,t,k,p,q,D,V,S]
  have real (s F) : instanceRel E φ params s F ↔ Table E w t k p q D V S s F := by
    simp only [instanceRel,φ,satTable,Option.elim]
    rfl
  have total (s) (hs : E s t) : ∃ F, instanceRel E φ params s F := by
    obtain ⟨n,hn,_⟩ := tree.2 s hs
    obtain ⟨F,hF⟩ := makeTable H ac ok tree pres st hn
    exact ⟨F,(real s F).mpr hF⟩
  obtain ⟨G,gG,val⟩ := Los.chooseGraph H ac φ params total
  exact ⟨G,gG,fun s hs F v => (real s F).mp (val s hs F v)⟩

private theorem tableColor {F : M} (H : modelsZF E) (gs : graphOn E s n)
    (tab : Table E w t k p q D V S s F) : coloring E n k t F := by
  obtain ⟨m,L,gm,gF,ht⟩ := tab
  have e := domEq H gs gm
  subst m
  intro h hh
  obtain ⟨hl,hc⟩ := ht h ⟨hh.1,hh.2.1⟩
  obtain ⟨c,v,un⟩ := gF.1.2 h hl
  exact ⟨c,⟨(hc c v).1,v⟩,fun d hd => un d hd.2⟩

private theorem testReply {F c : M} (H : modelsZF E) (gs : graphOn E s n)
    (tab : Table E w t k p q D V S s F) (sub : incl E B k)
    (sort : CanSort E k n) (hf : Embeds E n R B f) (inj : oneOne E f)
    (hc : E c t) (rep : ∀ h, Same E f h → Reply E w k p q D V S n s h c) :
    ∃ h, tuple E n B h ∧ graphValue E F h c := by
  obtain ⟨m,L,gm,gF,ht⟩ := tab
  have e := domEq H gs gm
  subst m
  obtain ⟨h,hh,same⟩ := sort f ⟨hf.1.1,fun i z v => sub _ (hf.1.2 i z v)⟩ inj
  obtain ⟨hl,good⟩ := ht h ⟨hh.1,hh.2.1⟩
  obtain ⟨d,vd⟩ := (gF.1.1 h).mp hl
  refine ⟨h,⟨hh.1,?_,hh.2.2⟩,?_⟩
  · intro i z v
    obtain ⟨j,vj⟩ := (same z).mpr ⟨i,v⟩
    exact hf.1.2 j z vj
  rwa [(good d vd).2 c hc (rep h same)]

end UniformReplies
open UniformReplies

theorem uniform : Expected.uniform.{u} := by
  intro M _ E Z k w a t b p q D V _ G _ _ op pres A T S U small mu dec st
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  have ok : isOrdSet E k :=
    (show isInitial E k from (realInitial () (fun _ => k)).mp mu.1.1).1
  have hw : leastInductive E w := G.1
  have tree := G.2.1
  obtain ⟨F,gF,tabs⟩ := tables H ac ok tree pres st
  let ar : Form (Option (Option (Fin 1))) := functionGraph (some none) none
  obtain ⟨N,gN,len⟩ := graphOfFormula H t (fun s n => graphOn E s n) ar (fun _ => t)
    (by intro s n; simp only [instanceRel,ar,satGraph,Option.elim]) (by
      intro s hs
      obtain ⟨n,hn,_⟩ := tree.2 s hs
      exact ⟨n,hn.2.1,fun m hm => domEq H hm hn.2.1⟩)
  let pal : Form (Option (Option (Fin 1))) := Core.eq none (some (some 0))
  obtain ⟨C,gC,col⟩ := graphOfFormula H t (fun _ d => d = t) pal (fun _ => t)
    (by intro s d; simp only [instanceRel,pal,satEq,Option.elim])
    (fun _ _ => ⟨t,rfl,fun _ e => e⟩)
  obtain ⟨B,hB,hom⟩ := HomogeneousTuples.Increasing.simultaneous E Z k U mu w hw t small
    N C F gN gC gF (by
      intro s hs n d f hn hd vf
      have gs := ((len s n).mp hn).2
      have eq := ((col s d).mp hd).2
      subst d
      exact ⟨(tree.atLength H hs gs).1.1,small,tableColor H gs (tabs s hs f vf)⟩)
  have sub : incl E B k := mu.2.1.1.1.1.1.1 B hB
  refine ⟨B,hB,?_⟩
  intro n s x R f g r r' hs ws nq hx sx rx hf hg lf lg rs rs' u v z z' us vs cu cv vu vv
  obtain ⟨L,hL⟩ := (gF.1.1 s).mp hs
  have tab := tabs s hs L hL
  have const := hom s hs n t L ((len s n).mpr ⟨hs,ws.2.1⟩)
    ((col s t).mpr ⟨hs,rfl⟩) hL
  obtain ⟨c,hc,pc⟩ := projected dec st us
  obtain ⟨d,hd,pd⟩ := projected dec st vs
  have sort := sortAll H hw ok n ws.1
  obtain ⟨i,hi,vi⟩ := testReply H ws.2.1 tab sub sort hf
    (injEmbed H hw pres ws.1 hx rx hf) hc (fun _ same =>
      ⟨nq,r,u,⟨rs,x,R,f,hx,sx,rx,⟨⟨hf.1.1,fun j l h => sub _ (hf.1.2 j l h)⟩,hf.2⟩,
        same,lf⟩,us,cu,pc⟩)
  obtain ⟨j,hj,vj⟩ := testReply H ws.2.1 tab sub sort hg
    (injEmbed H hw pres ws.1 hx rx hg) hd (fun _ same =>
      ⟨nq,r',v,⟨rs',x,R,g,hx,sx,rx,⟨⟨hg.1.1,fun j l h => sub _ (hg.1.2 j l h)⟩,hg.2⟩,
        same,lg⟩,vs,cv,pd⟩)
  have eq := const i j c d hi hj hc vi hd vj
  subst d
  exact sameMove H (fun np => (op n ws.1).mp np nq) pc pd vu vv

end PC2D1.FND06.Erasure

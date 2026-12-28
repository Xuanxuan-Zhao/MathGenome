import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LevelSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Constructible Codes Codes.Grid Arithmetic
open private Arithmetic.chooseInj Arithmetic.embF Arithmetic.realEmb Arithmetic.Emb from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Constructible.stepClause Constructible.levelReal Constructible.exactSpec
  Constructible.padSpec Constructible.satSpec Constructible.Pad from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

namespace LevelCount
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o k a m i d : M}
  {D : Machine E o} {P : Programs} {b : Bool} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

private theorem omegaInitial (H : modelsZF E) (ho : leastInductive E o) : isInitial E o := by
  have h := omegaOrder E H o ho
  refine ⟨(ordinalRealize E (fun _ : Fin 1 => o) 0).2.1.mp
    ((ordinalBoundedTest E H _ 0).mpr
      ((ordinalRealize E (fun _ : Fin 1 => o) 0).2.2.mpr ⟨h.1,fun x hx => (h.2 x hx).1⟩)),?_⟩
  intro t ht e
  obtain ⟨s,hs,ns⟩ := ho.1.2 t ht
  obtain ⟨p,hp,_⟩ := existsProduct E H s s
  apply finiteSquare H ho hs hp
  exact injectionTrans H (sizeInjections H e).1 (tag H t fun x y hx hy =>
    (hp y).mpr ⟨t,(ns t).mpr (.inr rfl),x,(ns x).mpr (.inl hx),hy⟩)

private theorem productBound (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    {x y p : M} (hp : isProduct E x y p) (ix : injectsInto E x k)
    (iy : injectsInto E y k) : injectsInto E p k := by
  obtain ⟨q,hq,cq⟩ := infiniteSquare E H ac k o hk ho sub
  obtain ⟨f,hf,rf,jf⟩ := ix
  obtain ⟨g,hg,rg,jg⟩ := iy
  let R := fun t z => ∃ u v l r, kuratowski E u v t ∧ graphValue E f u l ∧
    graphValue E g v r ∧ kuratowski E l r z
  let F : Form (Option (Option (Fin 2))) := exist (exist (exist (exist
    (Core.pair v3 v2 v5 ⊓ Core.eval (u6 0) v3 v1 ⊓
      Core.eval (u6 1) v2 v0 ⊓ Core.pair v1 v0 v4))))
  have spec (t z) : instanceRel E F ![f,g] t z ↔ R t z := by
    simp only [instanceRel,F,sat_ex,sat_inf,sat_pair,sat_eval,Option.elim,R,and_assoc]
    rfl
  refine injectionTrans H (Arithmetic.chooseInj H ac p q R F _ spec ?_ ?_) (sizeInjections H cq.2.1).1
  · intro t ht
    obtain ⟨u,hu,v,hv,h⟩ := (hp t).mp ht
    obtain ⟨l,hl,_⟩ := hf.1.2 u hu
    obtain ⟨r,hr,_⟩ := hg.1.2 v hv
    obtain ⟨z,hz,_⟩ := pairExists E H l r
    exact ⟨z,(hq z).mpr ⟨l,rf u l hl,r,rg v r hr,hz⟩,u,v,l,r,h,hl,hr,hz⟩
  · rintro t w z _ _ ⟨u,v,l,r,h,hl,hr,hz⟩ ⟨u',v',l',r',h',hl',hr',hz'⟩
    obtain ⟨rfl,rfl⟩ := coords H hz hz'
    exact peq H h (jf u' u l hl' hl ▸ jg v' v r hr' hr ▸ h')

variable (C : Context D P)
include C

private theorem readSection (v : α → M) (w z l f j n c t y : α) :
    Core.satisfies E (sectionAt P b w z l f j n c t y) v ↔
      ∀ x, E x (v y) ↔ E x (v l) ∧ ∃ s,
        Constructible.Pad E (v w) (v z) (v l) (v n) (v t) x s ∧
        TrueAt E P b (v l) (v f) (v j) (v c) s := by
  simp only [sectionAt,Constructible.exactSpec,sat_inf,memClause,sat_ex,Constructible.padSpec C,Constructible.satSpec C,Option.elim]

private theorem successorBound (ac : Core.satisfies E choiceAx default)
    (hk : isInitial E k) (sub : setIncl E o k)
    (im : injectsInto E m k) (h : Constructible.operation E P b a m d) :
    injectsInto E d k := by
  have H := C.H
  rcases (Constructible.stepClause C b ![a,m,d] 0 1 2).mp h with ⟨_,single⟩ | ⟨_,r,_,e,_,sections⟩
  · change ∀ x, E x d ↔ x = m at single
    obtain ⟨z,hz,_⟩ := C.ho.1.1
    exact Arithmetic.chooseInj H ac d k (fun _ y => y = z) (Core.eq v0 (some (some (0 : Fin 1))))
      (fun _ => z) (fun _ _ => Iff.rfl) (fun _ _ => ⟨z,sub z hz,rfl⟩)
      (fun x y _ hx hy _ _ => ((single x).mp hx).trans ((single y).mp hy).symm)
  obtain ⟨s,hs,is',_⟩ := (finitePowers E H ac k o hk C.ho sub m im).2
  obtain ⟨p,hp,_⟩ := existsProduct E H o o
  obtain ⟨q,hq,_⟩ := existsProduct E H p s
  have io := inclusionInjection H sub
  have iq := productBound H ac hk C.ho sub hq (productBound H ac hk C.ho sub hp io io) is'
  let z := D.ops.zero.val
  let R := fun y u => ∃ n c t w, kuratowski E n c w ∧ kuratowski E w t u ∧
    ∀ x, E x y ↔ E x m ∧ ∃ g, Constructible.Pad E o z m n t x g ∧ TrueAt E P b m e r c g
  let F : Form (Option (Option (Fin 5))) := exist (exist (exist (exist
    (Core.pair v3 v2 v0 ⊓ Core.pair v0 v1 v4 ⊓
      sectionAt P b (u6 0) (u6 1) (u6 2) (u6 3) (u6 4) v3 v2 v1 v5))))
  have spec (y u) : instanceRel E F ![o,z,m,e,r] y u ↔ R y u := by
    simp only [instanceRel,F,sat_ex,sat_inf,sat_pair,readSection C,Option.elim,R,and_assoc]
    rfl
  refine injectionTrans H (Arithmetic.chooseInj H ac d q R F _ spec ?_ ?_) iq
  · intro y hy
    obtain ⟨n,c,_,t,ht,hy'⟩ := (sections y).mp hy
    obtain ⟨w,hw,_⟩ := pairExists E H n.val c.val
    obtain ⟨u,hu,_⟩ := pairExists E H w t
    exact ⟨u,(hq u).mpr ⟨w,(hp w).mpr ⟨_,n.property,_,c.property,hw⟩,
      t,(hs t).mpr ⟨_,n.property,ht⟩,hu⟩,_,_,_,_,hw,hu,hy'⟩
  · rintro y y' u _ _ ⟨n,c,t,w,hw,hu,l⟩ ⟨n',c',t',w',hw',hu',l'⟩
    obtain ⟨rfl,rfl⟩ := coords H hu hu'
    obtain ⟨rfl,rfl⟩ := coords H hw hw'
    exact extSet H fun x => (l x).trans (l' x).symm

private def embeds (x y : α) : Form α := exist (Arithmetic.embF (some x) (some y) v0)

omit C in
private theorem embedsSpec (v : α → M) (x y : α) :
    Core.satisfies E (embeds x y) v ↔ injectsInto E (v x) (v y) := by
  rw [embeds,sat_ex]
  exact exists_congr fun g => Arithmetic.realEmb _ _ _ _

private def boundForm (P : Programs) (b : Bool) : Form (Option (Fin 2)) :=
  (embeds v0 (some 1)).imp (univ
    ((stage P none (param b (some (some 0))) v1 v0).imp (embeds v0 (some (some 1)))))

private theorem boundSpec (b : Bool) (a k i : M) :
    i ∈ classSet E ⟨2,boundForm P b,![a,k]⟩ ↔
    (injectsInto E i k → ∀ m, level E P false b a i m → injectsInto E m k) := by
  change Core.satisfies E (boundForm P b) (fun j => j.elim i ![a,k]) ↔ _
  unfold boundForm
  rw [sat_imp,embedsSpec,sat_all]
  apply imp_congr_right
  intro _
  refine forall_congr' fun m => ?_
  rw [sat_imp,embedsSpec]
  exact imp_congr (Constructible.levelReal C (fun l : Option (Option (Fin 2)) => l.elim m (fun t => t.elim i ![a,k])) false b (some (some 0)) v1 v0) Iff.rfl

private theorem upperBound (ac : Core.satisfies E choiceAx default)
    (hk : isInitial E k) (sub : setIncl E o k)
    (hi : isOrdSet E i) (ii : injectsInto E i k)
    (hm : level E P false b a i m) : injectsInto E m k := by
  have H := C.H
  have laws := hierarchyLaws C false b a
  let c : ClassCode M := ⟨2,boundForm P b,![a,k]⟩
  suffices ∀ x, isOrdSet E x → (∀ j, E j x → j ∈ classSet E c) → x ∈ classSet E c from
    (boundSpec C b a k i).mp (transfiniteInduction E H c this i hi) ii m hm
  intro x ox ih
  apply (boundSpec C b a k x).mpr
  intro ix y hy
  obtain ⟨_,_,zero,succ,lim,_⟩ := laws.2.1 x y hy
  have prev (j) (hj : E j x) := (boundSpec C b a k j).mp (ih j hj)
    (injectionTrans H (inclusionInjection H (ox.1 j hj)) ix)
  by_cases hx : voidSet E x
  · have empty : voidSet E y := zero hx
    exact inclusionInjection H fun t ht => (empty t ht).elim
  by_cases hs : ∃ j, nextSet E j x
  · obtain ⟨j,hj⟩ := hs
    have jx := (hj j).mpr (.inr rfl)
    obtain ⟨n,hn,_⟩ := laws.1 j (ordMember ox jx)
    exact successorBound C ac hk sub (prev j jx n hn) ((succ j n jx hn).2.2 hj)
  let F : Form (Option (Option (Fin 1))) :=
    stage P none (param b (some (some 0))) v1 v0
  have spec (j n) : instanceRel E F ![a] j n ↔ level E P false b a j n :=
    Constructible.levelReal C (fun l : Option (Option (Fin 1)) => l.elim n (fun t => t.elim j ![a])) false b
      (some (some 0)) v1 v0
  have fn (j) (hj : E j x) : ∃! n, instanceRel E F ![a] j n := by
    simp only [spec]
    exact laws.1 j (ordMember ox hj)
  obtain ⟨f,⟨hf,eqf⟩,_⟩ := exactGraph E H F ![a] x fn
  have eqv (j n) : graphValue E f j n ↔ E j x ∧ level E P false b a j n :=
    (eqf j n).trans (and_congr_right' (spec j n))
  obtain ⟨u,hu,iu⟩ := boundedUnion E H ac k o hk C.ho sub x f hf ix (by
    intro j n h
    obtain ⟨hj,hn⟩ := (eqv j n).mp h
    exact prev j hj n hn)
  have yu : setIncl E y u := by
    intro t ht
    obtain ⟨j,hj,n,hn,ht'⟩ := (lim ⟨hx,hs⟩ t).mp ht
    exact (hu t).mpr ⟨j,n,(eqv j n).mpr ⟨hj,hn⟩,ht'⟩
  exact injectionTrans H (inclusionInjection H yu) iu

end LevelCount
open LevelCount

theorem levelSizes : Specs.JointFoundations.FND02.levelSizes_type.{w} := by
  intro M _ E H ac o ho D P law rep b a i hi
  have C : Context D P := ⟨H,ho,law,rep⟩
  have laws := hierarchyLaws C false b a
  obtain ⟨m,hm,_⟩ := laws.1 i hi
  have io := omegaInitial H ho
  refine ⟨m,hm,fun h => upperBound C ac io (fun _ => id) hi
    (inclusionInjection H (io.1.1 i h)) hm,?_⟩
  intro oi
  obtain ⟨k,⟨ck,hk⟩,_⟩ := cardinalExists E H ac i
  obtain ⟨ik,ki⟩ := sizeInjections H ck.2.1
  have ok : setIncl E o k := by
    have cmp := ordinalComparison E H o k io.1 hk.1
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (io.2 k h (cantorBernstein E H o k
        (injectionTrans H (inclusionInjection H oi) ik)
        (inclusionInjection H (io.1.1 k h)))).elim
  have heightEq := (laws.2.1 i m hm).2.2.2.2.2 rfl
  exact cantorBernstein E H m i (injectionTrans H (upperBound C ac hk ok hi ik hm) ki)
    (inclusionInjection H fun x hx => ((heightEq x).mp hx).1)

end JointFoundations.FND02

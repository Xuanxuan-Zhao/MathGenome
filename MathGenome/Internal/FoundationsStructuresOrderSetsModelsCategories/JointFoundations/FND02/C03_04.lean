import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Konig
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private memReal eqReal graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Arithmetic.uniform Arithmetic.chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private selfCard higher cfNonempty from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private Konig.graph Konig.spikeExists Konig.spikeReal Konig.spikeF Konig.spike Konig.uniqueVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Konig

namespace Exponent
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k o μ s l a b f g i y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₅" x:max => some (some (some (some (some x))))

private theorem intoMaps (_H : modelsZF E) (hs : isMaps E a b s)
    (hf : graphOn E f a) (h : ∀ x y, graphValue E f x y → E y b) : E f s := by
  refine (hs f).mpr ⟨hf,?_⟩
  intro z hz
  obtain ⟨x,hx,y,r⟩ := hf.2 z hz
  exact ⟨x,hx,y,h x y ⟨z,hz,r⟩,r⟩

private theorem value (H : modelsZF E) (hs : isMaps E a b s)
    (hf : E f s) (v : graphValue E f i y) : E y b := by
  obtain ⟨z,hz,r⟩ := v
  obtain ⟨x,_,t,ht,w⟩ := ((hs f).mp hf).2 z hz
  exact (Arithmetic.coords H w r).2 ▸ ht

private theorem ext (H : modelsZF E) (hf : graphOn E f a) (hg : graphOn E g a)
    (h : ∀ x y z, graphValue E f x y → graphValue E g x z → y = z) : f = g := by
  apply graphExt H hf hg
  intro x y
  constructor
  · intro v
    obtain ⟨z,w,_⟩ := hg.1.2 x ((hf.1.1 x).mpr ⟨y,v⟩)
    exact (h x y z v w).symm ▸ w
  · intro w
    obtain ⟨z,v,_⟩ := hf.1.2 x ((hg.1.1 x).mpr ⟨y,w⟩)
    exact (h x z y v w) ▸ v

-- No enumeration by k can cover all functions from μ to k.
private theorem diagonal (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    (cf : isCofinality E k μ) (hs : isMaps E μ k s) : ¬ sameSize E k s := by
  rintro ⟨F,hF,rF,_⟩
  have lim := infiniteInitialLimit E H k o hk ho sub
  obtain ⟨d,hd,⟨r,hr,co⟩,_⟩ :=
    (((cofinalSequences E H ac k hk.1).2 μ cf).2.2.2.1 lim).2.2
  let R := fun i y => ¬ ∃ a x g, graphValue E d i a ∧ E x a ∧
    graphValue E F x g ∧ graphValue E g i y
  let p : Form (Option (Option (Fin 2))) := (exist (exist (exist
    (Core.eval (↑₅ 0) v4 v2 ⊓ (mem v1 v2 ⊓
      (Core.eval (↑₅ 1) v1 v0 ⊓ Core.eval v0 v4 v3)))))).not
  have spec (i y) : instanceRel E p ![d,F] i y ↔ R i y := by
    let _ := interpret E
    simp only [p,instanceRel,Core.satisfies,Formula.realize_not,existClause,
      Formula.realize_inf,realEval,memReal,Option.elim]
    rfl
  have ex (i) (hi : E i μ) : ∃ y, E y k ∧ R i y := by
    obtain ⟨a,ha,_⟩ := hd.1.2 i hi
    have ak := co.2.1 a ((hr a).mpr ⟨i,ha⟩)
    by_contra bad
    let T := fun y x => ∃ g, graphValue E F x g ∧ graphValue E g i y
    let q : Form (Option (Option (Fin 2))) := exist
      (Core.eval (↑₃ 0) v1 v0 ⊓ Core.eval v0 (↑₃ 1) v2)
    have sq (y x) : instanceRel E q ![F,i] y x ↔ T y x := by
      let _ := interpret E
      simp only [q,instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl
    apply hk.2 a ak
    refine cantorBernstein E H k a (Arithmetic.chooseInj H ac k a T q ![F,i] sq ?_ ?_)
      (inclusionInjection H (hk.1.1 a ak))
    · intro y hy
      have hit : ¬ R i y := fun h => bad ⟨y,hy,h⟩
      obtain ⟨b,x,g,hb,hx,v,w⟩ := Classical.byContradiction hit
      have e := Konig.uniqueVal hd hb ha
      subst b
      exact ⟨x,hx,g,v,w⟩
    · rintro y z x _ _ ⟨g,v,w⟩ ⟨t,l,m⟩
      have e := Konig.uniqueVal hF l v
      subst t
      exact Konig.uniqueVal ((hs g).mp ((rF g).mpr ⟨x,v⟩)).1 w m
  obtain ⟨g,hg,h⟩ := Arithmetic.uniform H ac μ k R p ![d,F] spec ex
  obtain ⟨x,v⟩ := (rF g).mp (intoMaps H hs hg fun i y u => (h i y u).1)
  have xk := (hF.1.1 x).mpr ⟨g,v⟩
  obtain ⟨b,bk,xb⟩ := higher hk.1 lim xk
  obtain ⟨a,ar,le⟩ := co.2.2 b bk
  obtain ⟨i,ha⟩ := (hr a).mp ar
  obtain ⟨y,w,_⟩ := hg.1.2 i ((hd.1.1 i).mpr ⟨a,ha⟩)
  refine (h i y w).2 ⟨a,x,g,ha,?_,v,w⟩
  rcases le with u|rfl
  · exact (ordinalSegments E H k a hk.1).2 (co.2.1 a ar) |>.1 b u x xb
  · exact xb

theorem growth (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    (cf : isCofinality E k μ) (hs : isMaps E μ k s) (cl : isCardOf E s l) : E k l := by
  have ck := selfCard H hk
  have ne := diagonal H ac hk ho sub cf hs
  rcases (ordinalComparison E H k l hk.1 cl.1).1 with h|h|h
  · exact h
  · exact (ne ((cardinalComparison E H k s k l ck cl).2.mpr h)).elim
  · have sk := (cardinalComparison E H s k l k cl ck).1.mpr (.inl h)
    -- A constant function realizes each element of k.
    have nk := cfNonempty cf (infiniteInitialLimit E H k o hk ho sub).1
    let R := fun x g => ∀ j, E j μ → graphValue E g j x
    let p : Form (Option (Option (Fin 1))) := Core.ball (↑₂ 0) (Core.eval v1 v0 v2)
    -- Include functionality in the relation used for choice.
    let T := fun x g => graphOn E g μ ∧ R x g
    have st (x g) : instanceRel E (functionGraph v0 (↑₂ 0) ⊓ p) ![μ] x g ↔ T x g := by
      let _ := interpret E
      simp only [p,T,R,instanceRel,Core.satisfies,Core.ball,univClause,Formula.realize_imp,
        Formula.realize_inf,realGraph,realEval,memReal,Option.elim]
      rfl
    apply False.elim
    apply ne
    refine cantorBernstein E H k s (Arithmetic.chooseInj H ac k s T _ ![μ] st ?_ ?_) sk
    · intro x hx
      obtain ⟨g,⟨hg,r⟩,_⟩ := Konig.graph H μ (fun _ y => y = x)
        (Core.eq v0 (↑₂ 0)) ![x] (by intro i y; let _ := interpret E; exact eqReal _ _ _) (fun _ _ => ⟨x,rfl,fun _ e => e⟩)
      exact ⟨g,intoMaps H hs hg (fun j y v => ((r j y).mp v).2.symm ▸ hx),
        hg,fun j hj => (r j x).mpr ⟨hj,rfl⟩⟩
    · rintro x y g _ _ ⟨hg,r⟩ ⟨_,t⟩
      by_contra bad
      exact nk fun j hj => bad (Konig.uniqueVal hg (r j hj) (t j hj))

open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

private theorem binaryLower {z u t : M} (H : modelsZF E) (hz : voidSet E z)
    (hu : nextSet E z u) (ht : nextSet E u t) (hs : isMaps E k t s) :
    injectsInto E k s := by
  let _ := interpret E
  obtain ⟨A,⟨ha,r⟩,_⟩ := Konig.graph H k (fun _ y => y = z)
    (Core.eq v0 (↑₂ 0)) ![z] (fun _ _ => eqReal _ _ _) (fun _ _ => ⟨z,rfl,fun _ e => e⟩)
  have zu := (hu z).mpr (.inr rfl)
  refine (buildInjection H k s (fun i => Konig.spike E k A i u)
    (Konig.spikeF (↑₂ 0) (↑₂ 1) v1 (↑₂ 2) v0) ![k,A,u]
    (fun _ _ => Konig.spikeReal _ _ _ _ _ _) (fun i _ => Konig.spikeExists H ha i u)
    ?_ ?_).1
  · intro i g _ h
    apply intoMaps H hs h.1
    intro j y v
    apply (ht y).mpr
    rcases ((h.2 j y).mp v).2 with e|e
    · exact .inr e.2
    · exact .inl (((r j y).mp e.2).2.symm ▸ zu)
  · intro i j g hi _ h l
    have v := (h.2 i u).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩
    rcases ((l.2 i u).mp v).2 with e|e
    · exact e.1
    · exact (hz z (((r i u).mp e.2).2 ▸ zu)).elim

local notation "↑₄" x:max => some (some (some (some x)))

-- Read a bit of the uncurried function. D codes pairs and B numbers binary functions.
private def bit (E : M → M → Prop) (D B f j y : M) :=
  ∃ i x q a b, kuratowski E i x q ∧ graphValue E D q j ∧ graphValue E f i a ∧
    graphValue E B b a ∧ graphValue E b x y

private def bitF (D B f j y : α) : Form α :=
  exist (exist (exist (exist (exist
    (Core.pair v4 v3 v2 ⊓ (Core.eval (↑₅ D) v2 (↑₅ j) ⊓
      (Core.eval (↑₅ f) v4 v1 ⊓ (Core.eval (↑₅ B) v0 v1 ⊓ Core.eval v0 v3 (↑₅ y)))))))))

private theorem bitReal (D B f j y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (bitF D B f j y) s ↔
      bit E (s D) (s B) (s f) (s j) (s y) := by
  let _ := interpret E
  simp only [bitF,bit,existClause,Formula.realize_inf,Hartogs.rp,realEval,Option.elim]

theorem flatten {p c t d : M} (H : modelsZF E)
    (hp : isMaps E k t p) (cp : isCardOf E p c) (hs : isMaps E μ c s)
    (hd : isProduct E μ k d) (cd : isCardOf E d k) : injectsInto E s p := by
  obtain ⟨D,hD,rD,jD⟩ := cd.2.1
  obtain ⟨B,hB,rB,jB⟩ := cp.2.1
  let R := fun f g => graphOn E g k ∧
    ∀ j y, graphValue E g j y ↔ E j k ∧ bit E D B f j y
  let F : Form (Option (Option (Fin 3))) := functionGraph v0 (↑₂ 0) ⊓
    univ (univ ((Core.eval v2 v1 v0).iff
      (mem v1 (↑₄ 0) ⊓ bitF (↑₄ 1) (↑₄ 2) v3 v1 v0)))
  have spec (f g) : instanceRel E F ![k,D,B] f g ↔ R f g := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,univClause,
      Formula.realize_iff,realGraph,realEval,memReal,bitReal,Option.elim]
    rfl
  refine (buildInjection H s p R F ![k,D,B] spec ?_ ?_ ?_).1
  · intro f hf
    apply Konig.graph H k (bit E D B f) (bitF (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0) ![D,B,f]
    · intro j y
      exact bitReal _ _ _ _ _ _
    intro j hj
    obtain ⟨q,v⟩ := (rD j).mp hj
    obtain ⟨i,hi,x,hx,u⟩ := (hd q).mp ((hD.1.1 q).mpr ⟨j,v⟩)
    have gf := ((hs f).mp hf).1
    obtain ⟨a,w,_⟩ := gf.1.2 i hi
    obtain ⟨b,l⟩ := (rB a).mp (value H hs hf w)
    have gb := ((hp b).mp ((hB.1.1 b).mpr ⟨a,l⟩)).1
    obtain ⟨y,m,_⟩ := gb.1.2 x hx
    refine ⟨y,⟨i,x,q,a,b,u,v,w,l,m⟩,?_⟩
    rintro z ⟨i',x',q',a',b',u',v',w',l',m'⟩
    have eq := jD q' q j v' v
    subst q'
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H u u'
    have ea := Konig.uniqueVal gf w' w
    subst a'
    have eb := jB b' b a l' l
    subst b'
    exact Konig.uniqueVal gb m' m
  · intro f g _ h
    apply intoMaps H hp h.1
    intro j y v
    obtain ⟨_,_,_,a,b,_,_,_,l,m⟩ := ((h.2 j y).mp v).2
    exact value H hp ((hB.1.1 b).mpr ⟨a,l⟩) m
  · intro f g h hf hg r u
    have gf := ((hs f).mp hf).1
    apply ext H gf ((hs g).mp hg).1
    intro i a a' v w
    have hi := (gf.1.1 i).mpr ⟨a,v⟩
    obtain ⟨b,l⟩ := (rB a).mp (value H hs hf v)
    obtain ⟨b',l'⟩ := (rB a').mp (value H hs hg w)
    have gb := ((hp b).mp ((hB.1.1 b).mpr ⟨a,l⟩)).1
    have gb' := ((hp b').mp ((hB.1.1 b').mpr ⟨a',l'⟩)).1
    have e : b = b' := by
      apply ext H gb gb'
      intro x y z m n
      obtain ⟨q,pq,_⟩ := pairExists E H i x
      have qd := (hd q).mpr ⟨i,hi,x,(gb.1.1 x).mpr ⟨y,m⟩,pq⟩
      obtain ⟨j,tj,_⟩ := hD.1.2 q qd
      have jk := (rD j).mpr ⟨q,tj⟩
      exact Konig.uniqueVal r.1
        ((r.2 j y).mpr ⟨jk,i,x,q,a,b,pq,tj,v,l,m⟩)
        ((u.2 j z).mpr ⟨jk,i,x,q,a',b',pq,tj,w,l',n⟩)
    subst b'
    exact Konig.uniqueVal hB l l'

end Exponent

theorem konigConsequences : Specs.JointFoundations.FND02.konigConsequences_type.{w} := by
  refine ⟨konig,?_⟩
  intro M _ E H ac k o hk ho sub
  constructor
  · obtain ⟨μ,cf,_⟩ := (cofinalSequences E H ac k hk.1).1
    obtain ⟨s,hs,_⟩ := existsMaps E H μ k
    obtain ⟨l,⟨cl,_⟩,_⟩ := cardinalExists E H ac s
    exact ⟨μ,s,l,cf,hs,cl,Exponent.growth H ac hk ho sub cf hs cl⟩
  obtain ⟨z,zo,hz⟩ := ho.1.1
  obtain ⟨u,uo,hu⟩ := ho.1.2 z zo
  obtain ⟨t,_,ht⟩ := ho.1.2 u uo
  obtain ⟨p,hp,_⟩ := existsMaps E H k t
  obtain ⟨c,⟨cp,hc⟩,_⟩ := cardinalExists E H ac p
  have kc := (cardinalComparison E H k p k c (selfCard H hk) cp).1.mp
    (Exponent.binaryLower H hz hu ht hp)
  have incl := (ordinalComparison E H k c hk.1 hc.1).2.2.2.1.mpr kc
  have oc : setIncl E o c := fun x hx => incl x (sub x hx)
  obtain ⟨ν,cf,_⟩ := (cofinalSequences E H ac c hc.1).1
  refine ⟨z,u,t,p,c,ν,hz,hu,ht,hp,cp,cf,?_⟩
  have hn := ((cofinalSequences E H ac c hc.1).2 ν cf).1
  have cmp := ordinalComparison E H ν k hn.1 hk.1
  by_contra bad
  have nk : setIncl E ν k := cmp.2.2.2.1.mpr (by
    rcases cmp.1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (bad h).elim)
  obtain ⟨d,hd,_,h⟩ := (infiniteArithmetic E H ac k o ν hk ho sub hn nk).2
  have cd := h (cfNonempty cf (infiniteInitialLimit E H c o hc ho oc).1)
  obtain ⟨s,hs,_⟩ := existsMaps E H ν c
  obtain ⟨l,⟨cl,_⟩,_⟩ := cardinalExists E H ac s
  have lt := Exponent.growth H ac hc ho oc cf hs cl
  have le := (cardinalComparison E H s p l c cl cp).1.mp (Exponent.flatten H hp cp hs hd cd)
  have asymm := (ordinalComparison E H c l hc.1 cl.1).2.1 lt
  exact le.elim asymm.2 (fun e => asymm.1 e.symm)

end JointFoundations.FND02

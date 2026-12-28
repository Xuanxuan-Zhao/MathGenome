import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosedHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HereditarySize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Hull Core.Closed Core.Hereditary Codes Codes.Grid
open private extSet power two unionSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private byInj powerBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private Arithmetic.chooseInj Arithmetic.seqLower Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
namespace ClosedProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {k o a b p f s i x y t h e : M} {D : Machine E o} {P : Programs}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))

def seqF (a i f : α) :=
  functionGraph f i ⊓ univ (univ ((Core.eval (u2 f) v1 v0).imp (mem v0 (u2 a))))

lemma seqLaw (v : α → M) (a i f : α) :
    satisfies E (seqF a i f) v ↔ finiteSeq E (v a) (v i) (v f) := by
  simp only [seqF,sat_inf,graphLaw,sat_all,sat_imp,sat_eval,memClause,Option.elim,finiteSeq]

def shortF (k a f : α) := Core.bex k (seqF (some a) v0 (some f))

lemma shortLaw (v : α → M) (k a f : α) :
    satisfies E (shortF k a f) v ↔ Short E (v k) (v a) (v f) := by
  simp only [shortF,Core.bex,sat_ex,sat_inf,memClause,seqLaw,Option.elim,Short]

omit [Nonempty M] in
lemma pairSub {z : M} (hx : E x a) (hy : E y a) (q : twoSet E x y z) : incl E z a := by
  intro t ht
  rcases (q t).mp ht with rfl|rfl
  · exact hx
  · exact hy

omit [Nonempty M] in
lemma triple {c d : M} (pa : ∀ t, E t b ↔ incl E t a)
    (pb : ∀ t, E t c ↔ incl E t b) (pc : ∀ t, E t d ↔ incl E t c)
    (ia : incl E i a) (hf : finiteSeq E a i f) : E f d := by
  apply (pc f).mpr
  intro z hz
  obtain ⟨j,hj,y,q⟩ := hf.1.2 z hz
  have hy := hf.2 j y ⟨z,hz,q⟩
  obtain ⟨u,hu,v,hv,hw⟩ := q
  exact (pb z).mpr (pairSub ((pa u).mpr (pairSub (ia j hj) (ia j hj) hu))
    ((pa v).mpr (pairSub (ia j hj) hy hv)) hw)

lemma seqSet (H : modelsZF E) (ok : isOrdSet E k) (a : M) :
    ∃ s, ∀ f, E f s ↔ Short E k a f := by
  obtain ⟨p,hp,_⟩ := existsProduct E H k a
  obtain ⟨d,hd⟩ := power H p
  obtain ⟨s,hs⟩ := cut H d (Short E k a) (shortF (some 0) (some 1) v0)
    ![k,a] (fun _ => shortLaw ..)
  refine ⟨s,fun f => (hs f).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  obtain ⟨i,hi,hf⟩ := u
  apply (hd f).mpr
  intro z hz
  obtain ⟨j,hj,y,q⟩ := hf.1.2 z hz
  exact (hp z).mpr ⟨j,ok.1 _ hi j hj,y,hf.2 j y ⟨z,hz,q⟩,q⟩

omit [Nonempty M] in
lemma maxIn (ok : isOrdSet E k) (ha : E a k) (hb : E b k) :
    ∃ c, E c k ∧ incl E a c ∧ incl E b c := by
  rcases ok.2.2.2.1 _ ha _ hb with rfl|l|l
  · exact ⟨_,ha,fun _ => id,fun _ => id⟩
  · exact ⟨_,hb,(ordMember ok hb).1 _ l,fun _ => id⟩
  · exact ⟨_,ha,fun _ => id,(ordMember ok ha).1 _ l⟩

lemma smallInj (H : modelsZF E) (ok : isOrdSet E k) (sa : small E k a) :
    injectsInto E a k := by
  obtain ⟨l,cl,hl⟩ := sa
  exact injectionTrans H (sizeInjections H cl.2.1).1 (inclusionInjection H (ok.1 _ hl))

end ClosedProof
open ClosedProof

/-- Bound the domain and range together. Three power sets of that bound contain
    every resulting Kuratowski graph. -/
theorem shortPower : Specs.JointFoundations.FND02.shortPower_type.{w} := by
  intro M _ E H ac α v i h
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at h
  obtain ⟨inf,reg⟩ := (cofinalRealize E v i i).2.2.mp h.1.1
  obtain ⟨hk,o,ho,sub⟩ := (sizeRealize E v i i).2.2.2.mp inf
  let k := v i
  obtain ⟨s,hs⟩ := seqSet H hk.1 k
  refine ⟨s,hs,Arithmetic.squeezeCard H hk ?_ ?_⟩
  · let R := fun b f => ∃ j, incl E j b ∧ finiteSeq E b j f
    let F : Form (Option (Option (Fin 0))) :=
      exist (Core.subset none (some (some none)) ⊓ seqF (some (some none)) none (some none))
    have sp (b f) : instanceRel E F default b f ↔ R b f := by
      simp only [F,instanceRel,sat_ex,sat_inf,Core.subset,Core.ball,sat_all,sat_imp,
        memClause,seqLaw,Option.elim,R,incl]
    have sm (b) (hb : E b k) : Small E k (R b) := by
      obtain ⟨p,hp⟩ := power H b
      obtain ⟨q,hq⟩ := power H p
      obtain ⟨r,hr⟩ := power H q
      have sb := byInj H ac hk.1 hb (a := b) (inclusionInjection H fun _ => id)
      have pb := powerBound H ac (v := v) (i := i) h.2 sb hp
      have qb := powerBound H ac (v := v) (i := i) h.2 pb hq
      have rb := powerBound H ac (v := v) (i := i) h.2 qb hr
      exact ⟨r,smallInj H hk.1 rb,fun _ ⟨_,j,hf⟩ => triple hp hq hr j hf⟩
    obtain ⟨u,hu,lu⟩ := smallEx (o := o) (k := k) ⟨H,ho,ac,hk,sub⟩ s
      (i := k) (inclusionInjection H fun _ => id) R F default sp sm
    refine injectionTrans H (inclusionInjection H ?_) hu
    intro f hf
    obtain ⟨j,hj,g⟩ := (hs f).mp hf
    obtain ⟨b,hb,l⟩ := shortSequenceBound E H ac k o hk ho sub reg j f hj g.1 g.2
    obtain ⟨c,hc,jc,bc⟩ := maxIn hk.1 hj hb
    exact lu f ⟨hf,c,hc,j,jc,liftSeq bc ⟨g.1,l⟩⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    obtain ⟨t,ht,nt⟩ := ho.1.2 z hz
    exact Arithmetic.seqLower H ac (n := t) (fun w => w z ((nt z).mpr (.inr rfl)))
      (fun f hf => (hs f).mpr ⟨t,sub t ht,hf⟩)

namespace ClosedProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {k o a b p f s i x y t h e g T : M} {D : Machine E o} {P : Programs}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))

def Comp (E : M → M → Prop) (g f s : M) :=
  ∀ j z, graphValue E s j z ↔ ∃ y, graphValue E f j y ∧ graphValue E g y z

def compF (g f s : α) := univ (univ ((Core.eval (u2 s) v1 v0).iff
  (exist (Core.eval (u3 f) v2 v0 ⊓ Core.eval (u3 g) v0 v1))))

lemma compLaw (v : α → M) (g f s : α) :
    satisfies E (compF g f s) v ↔ Comp E (v g) (v f) (v s) := by
  simp only [compF,sat_all,sat_iff,sat_eval,sat_ex,sat_inf,Option.elim,Comp]

lemma compose (H : modelsZF E) (hf : finiteSeq E a i f) (hg : finiteSeq E b a g) :
    ∃ s, finiteSeq E b i s ∧ Comp E g f s := by
  let F : Form (Option (Option (Fin 2))) :=
    exist (Core.eval (u3 0) v2 v0 ⊓ Core.eval (u3 1) v0 v1)
  have law (j z) : instanceRel E F ![f,g] j z ↔
      ∃ y, graphValue E f j y ∧ graphValue E g y z := by
    simp only [F,instanceRel,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  have fn (j) (hj : E j i) : ∃! z, instanceRel E F ![f,g] j z := by
    simp only [law]
    obtain ⟨y,hy,uy⟩ := hf.1.1.2 _ hj
    obtain ⟨z,hz,uz⟩ := hg.1.1.2 _ (hf.2 _ _ hy)
    exact ⟨z,⟨y,hy,hz⟩,fun _ ⟨w,hw,r⟩ => uz _ (uy w hw ▸ r)⟩
  obtain ⟨s,⟨gs,ls⟩,_⟩ := exactGraph E H F ![f,g] i fn
  have c : Comp E g f s := by
    intro j z
    rw [ls,law]
    exact ⟨And.right,fun r => ⟨by obtain ⟨y,u,_⟩ := r; exact (hf.1.1.1 j).mpr ⟨y,u⟩,r⟩⟩
  refine ⟨s,⟨gs,?_⟩,c⟩
  intro j z hz
  obtain ⟨_,_,r⟩ := (c j z).mp hz
  exact hg.2 _ _ r

lemma shortBound (H : modelsZF E) (ac : satisfies E choiceAx default) (ok : isOrdSet E k)
    (hs : ∀ f, E f s ↔ Short E k k f) (bs : injectsInto E s k)
    (ia : injectsInto E a k) :
    ∃ t, (∀ f, E f t ↔ Short E k a f) ∧ injectsInto E t k := by
  obtain ⟨g,hg,rg,jg⟩ := ia
  obtain ⟨t,ht⟩ := seqSet H ok a
  refine ⟨t,ht,injectionTrans H (Arithmetic.chooseInj H ac t s (Comp E g)
    (compF (u2 (0 : Fin 1)) v1 v0) (fun _ => g) (fun _ _ => compLaw ..) ?_ ?_) bs⟩
  · intro f h
    obtain ⟨i,hi,hf⟩ := (ht f).mp h
    obtain ⟨r,hr,c⟩ := compose H hf (show finiteSeq E k a g from ⟨hg,rg⟩)
    exact ⟨r,(hs r).mpr ⟨i,hi,hr⟩,c⟩
  · intro f q r hf hq cf cq
    obtain ⟨i,_,u⟩ := (ht f).mp hf
    obtain ⟨j,_,w⟩ := (ht q).mp hq
    have aux {f q} {l} (u : finiteSeq E a l f) (cf : Comp E g f r) (cq : Comp E g q r)
        (z) (hz : E z f) : E z q := by
      obtain ⟨n,_,y,p⟩ := u.1.2 z hz
      have v : graphValue E f n y := ⟨z,hz,p⟩
      obtain ⟨m,hm⟩ := (hg.1.1 y).mp (u.2 _ _ v)
      obtain ⟨x,vx,hx⟩ := (cq n m).mp ((cf n m).mpr ⟨y,v,hm⟩)
      obtain rfl := jg x y m hx hm
      obtain ⟨d,hd,pd⟩ := vx
      exact Arithmetic.peq H pd p ▸ hd
    exact extSet H fun z => ⟨aux u cf cq z,aux w cq cf z⟩

variable (A : HProof.Data E k o)
include A in
lemma merge (ia : injectsInto E a k) (ib : injectsInto E b k)
    (ha : incl E a h) (hb : incl E b h) :
    ∃ d, injectsInto E d k ∧ incl E d h ∧ incl E a d ∧ incl E b d := by
  obtain ⟨p,hp⟩ := two A.z a b
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E A.z (Core.eq v1 v0 : ClassRec.Rel 0) Fin.elim0 p
    (fun x _ => ⟨x,rfl,fun y hy => Eq.symm (show x = y from hy)⟩)
  change ∀ x y, graphValue E f x y ↔ E x p ∧ x = y at v
  have cases' (j t) (r : graphValue E f j t) : t = a ∨ t = b := by
    obtain ⟨hj,rfl⟩ := (v j t).mp r
    exact (hp j).mp hj
  obtain ⟨d,hd,id'⟩ := boundedUnion E A.z A.ac k o A.hk A.ho (A.hk.1.1 _ A.lt) p f hf
    (smallInj A.z A.hk.1 (HProof.pairSmall A hp)) (fun j t r => by
      rcases cases' j t r with rfl|rfl
      · exact ia
      · exact ib)
  refine ⟨d,id',?_,fun x hx => (hd x).mpr ⟨a,a,(v a a).mpr ⟨(hp a).mpr (.inl rfl),rfl⟩,hx⟩,
    fun x hx => (hd x).mpr ⟨b,b,(v b b).mpr ⟨(hp b).mpr (.inr rfl),rfl⟩,hx⟩⟩
  intro x hx
  obtain ⟨j,t,r,w⟩ := (hd x).mp hx
  rcases cases' j t r with rfl|rfl
  · exact ha x w
  · exact hb x w

lemma family (C : Context D P) (k p h e : M) :
    ∃ T, ∀ a, E a T ↔ incl E p a ∧ injectsInto E a k ∧ Elementary D P a h e := by
  obtain ⟨d,hd⟩ := power C.H h
  let F : Form (Option (Fin 4)) := Core.subset (some 0) v0 ⊓
    (injectionF v0 (some 1) ⊓ exist (Formula.relabel
      ![v1,v0,v1,u2 2,u2 3,u2 2] (Truth.inclusion P false (0 : Fin 6) 1 2 3 4 5)))
  let R := fun a => incl E p a ∧ injectsInto E a k ∧ Elementary D P a h e
  have sp (a) : satisfies E F (fun j => j.elim a ![p,k,h,e]) ↔ R a := by
    simp only [F,sat_inf,Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,
      injectionSpec,sat_ex,R,incl,elementaryIffInclusion C]
    apply and_congr_right' (and_congr_right' (exists_congr fun f => ?_))
    let _ := interpret E
    rw [Core.satisfies,Formula.realize_relabel]
    apply iff_of_eq
    unfold Core.satisfies
    congr 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨T,hT⟩ := cut C.H d R F ![p,k,h,e] sp
  refine ⟨T,fun a => (hT a).trans ⟨And.right,fun r => ⟨(hd a).mpr ?_,r⟩⟩⟩
  obtain ⟨_,sub,_⟩ := r.2.2
  exact sub.2.2.1

variable {G : M}
-- Close under one additional operation G on Hθ. Its values on a stage
-- are bounded by the union of a family of singletons indexed by that stage.
def Extends (E : M → M → Prop) (k G g a : M) :=
  ∀ j b, graphValue E g j b → incl E b a ∧ (∀ x y, E x b → graphValue E G x y → E y a) ∧ ∀ f, Short E k b f → E f a

def extendsF (k G g a : α) := univ (univ ((Core.eval (u2 g) v1 v0).imp
  (Core.subset v0 (u2 a) ⊓ (univ (univ ((mem v1 (u2 v0)).imp ((Core.eval (u4 G) v1 v0).imp (mem v0 (u4 a))))) ⊓ univ ((shortF (u3 k) v1 v0).imp (mem v0 (u3 a)))))))

lemma extendsLaw (v : α → M) (k G g a : α) :
    satisfies E (extendsF k G g a) v ↔ Extends E (v k) (v G) (v g) (v a) := by
  simp only [extendsF,sat_all,sat_imp,sat_eval,sat_inf,Core.subset,Core.ball,memClause,
    shortLaw,Option.elim,Extends,incl]

open private Enumeration.fromChoice Enumeration.selector from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open Recursion OrdinalRec

-- Parameters are the family of elementary stages, k, a selector and a default stage.
-- The default makes recursion total on arbitrary histories. On the actual chain
-- the size bound and the Skolem hull theorem always give a genuine extension.
def step : Rule 5 := exist (
  univ ((mem v0 v1).iff (mem v0 (u2 (u3 0)) ⊓ extendsF (u2 (u3 1)) (u2 (u3 2)) v3 v0)) ⊓
  ((exist (mem v0 v1) ⊓ Core.eval (u4 3) v0 v1) ⊔
    ((exist (mem v0 v1)).not ⊓ Core.eq v1 (u4 4))))

def PickStep (E : M → M → Prop) (T k G c p g y : M) :=
  ∃ d, (∀ a, E a d ↔ E a T ∧ Extends E k G g a) ∧
    (((∃ a, E a d) ∧ graphValue E c d y) ∨ (¬ (∃ a, E a d) ∧ y = p))

lemma stepLaw (T k G c p i g y : M) :
    ruleValue E step ![T,k,G,c,p] i g y ↔ PickStep E T k G c p g y := by
  simp only [step,ruleValue,sat_ex,sat_inf,sat_all,sat_iff,memClause,extendsLaw,
    sat_or,sat_eval,sat_not,sat_eq,Option.elim,PickStep]
  rfl

lemma iterate (G : M) (H : modelsZF E) (ac : satisfies E choiceAx default) (ok : isOrdSet E k)
    (hp : E p T) :
    ∃ f, graphOn E f k ∧ (∀ j a, graphValue E f j a → E a T) ∧
      ∀ j a, graphValue E f j a → ∃ g, graphOn E g j ∧ isRestriction E f j g ∧
        ((∃ b, E b T ∧ Extends E k G g b) → Extends E k G g a) := by
  obtain ⟨c,sel⟩ := Enumeration.fromChoice H T ac
  let v := ![T,k,G,c,p]
  have total' : total E step v := by
    intro i _ g _
    simp only [v,stepLaw]
    obtain ⟨d,hd⟩ := cut H T (Extends E k G g) (extendsF (some 0) (some 1) (some 2) v0)
      ![k,G,g] (fun _ => extendsLaw ..)
    have law (y) : PickStep E T k G c p g y ↔
        (((∃ a, E a d) ∧ graphValue E c d y) ∨ (¬ (∃ a, E a d) ∧ y = p)) := by
      refine ⟨?_,fun r => ⟨d,hd,r⟩⟩
      rintro ⟨b,hb,r⟩
      exact (show b = d from extSet H fun x => (hb x).trans (hd x).symm) ▸ r
    simp only [law]
    by_cases n : ∃ a, E a d
    · simpa only [n,true_and,not_true_eq_false,false_and,or_false] using
        (sel d (fun x hx => ((hd x).mp hx).1) n).1
    · simp [n]
  obtain ⟨q,r⟩ := transfiniteRecursion step
  obtain ⟨f,hf,_⟩ := (r E H v total').2.1 k ok
  have aux (j a) (ha : graphValue E f j a) :
      E a T ∧ ∃ g, graphOn E g j ∧ isRestriction E f j g ∧
        ((∃ b, E b T ∧ Extends E k G g b) → Extends E k G g a) := by
    have hj := (hf.1.1.1 j).mpr ⟨a,ha⟩
    obtain ⟨g,hg,y,hy,l⟩ := hf.2 j hj
    obtain rfl := (hf.1.1.2 _ hj).unique ha hy
    obtain ⟨d,hd,⟨ne,m⟩|⟨ne,rfl⟩⟩ := (stepLaw ..).mp l
    · have u := (hd _).mp ((sel d (fun x hx => ((hd x).mp hx).1) ne).2 _ m)
      exact ⟨u.1,g,restrOn H hf.1 (ok.1 _ hj) hg,hg,fun _ => u.2⟩
    · exact ⟨hp,g,restrOn H hf.1 (ok.1 _ hj) hg,hg,
        fun ⟨b,w⟩ => (ne ⟨b,(hd b).mpr w⟩).elim⟩
  exact ⟨f,hf.1,fun j a r => (aux j a r).1,fun j a r => (aux j a r).2⟩

open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

include A
lemma chain (hgG : finiteSeq E h h G) (C : Context D P) (hm : StructureOK E false h e h)
    (ip : injectsInto E p k) (ph : incl E p h) (ch : ClosedUnder E k h)
    (hs : ∀ f, E f s ↔ Short E k k f) (bs : injectsInto E s k) :
    ∃ f, graphOn E f k ∧ (∀ j a, graphValue E f j a →
      incl E p a ∧ injectsInto E a k ∧ Elementary D P a h e) ∧
      ∀ j a, graphValue E f j a →
        (∀ i b, E i j → graphValue E f i b →
          incl E b a ∧ (∀ x y, E x b → graphValue E G x y → E y a) ∧ ∀ g, Short E k b g → E g a) := by
  have le := A.hk.1.1 _ A.lt
  have hull := skolemHull E A.z A.ac o A.ho D P C.Lw C.R h e hm k A.hk le
  obtain ⟨T,hT⟩ := family C k p h e
  obtain ⟨d,hd⟩ := hull p ph ip
  obtain ⟨f,hf,st,step'⟩ := iterate G A.z A.ac A.hk.1 ((hT d).mpr hd)
  have law (j a) (r : graphValue E f j a) := (hT a).mp (st j a r)
  refine ⟨f,hf,law,?_⟩
  intro j a r
  obtain ⟨g,hg,rg,l⟩ := step' j a r
  have hj := (hf.1.1 j).mpr ⟨a,r⟩
  have sub (i b) (v : graphValue E g i b) : graphValue E f i b := by
    obtain ⟨z,hz,q⟩ := v
    exact ⟨z,((rg z).mp hz).1,q⟩
  obtain ⟨u,hu,iu⟩ := boundedUnion E A.z A.ac k o A.hk A.ho le j g hg
    (inclusionInjection A.z (A.hk.1.1 _ hj)) (fun i b v => (law i b (sub i b v)).2.1)
  have uh : incl E u h := by
    intro x hx
    obtain ⟨i,b,v,w⟩ := (hu x).mp hx
    obtain ⟨_,z,_⟩ := (law i b (sub i b v)).2.2
    exact z.2.2.1 _ w
  obtain ⟨t,ht,it⟩ := shortBound A.z A.ac A.hk.1 hs bs iu
  have th : incl E t h := by
    intro z hz
    obtain ⟨i,hi,w⟩ := (ht z).mp hz
    exact ch z ⟨i,hi,liftSeq uh w⟩
  obtain ⟨m,im,mh,um,tm⟩ := merge A iu it uh th
  obtain ⟨n,inn,nh,pn,mn⟩ := merge A ip im ph mh
  let Q : ClassRec.Rel 1 := exist (Core.eval (u3 0) v2 v0 ⊓ Core.unordered v0 v0 v1)
  have sp (x z) : instanceRel E Q ![G] x z ↔ ∃ y, graphValue E G x y ∧ twoSet E y y z := by
    simp only [Q,instanceRel,sat_ex,sat_inf,sat_eval,Core.unordered,sat_all,sat_iff,
      memClause,sat_or,sat_eq,Option.elim,twoSet]
    rfl
  have tot (x) (hx : E x u) : ∃! z, instanceRel E Q ![G] x z := by
    simp only [sp]
    obtain ⟨y,hy,l⟩ := hgG.1.1.2 x (uh _ hx)
    obtain ⟨z,hz⟩ := two A.z y y
    refine ⟨z,⟨y,hy,hz⟩,?_⟩
    rintro w ⟨v,hv,hw⟩
    obtain rfl := l v hv
    exact extSet A.z fun i => (hw i).trans (hz i).symm
  obtain ⟨F,⟨hF,vF⟩,_⟩ := exactGraph E A.z Q ![G] u tot
  simp only [sp] at vF
  obtain ⟨d,hd,id'⟩ := boundedUnion E A.z A.ac k o A.hk A.ho le u F hF iu (by
    intro x z hz
    obtain ⟨_,y,_,q⟩ := (vF x z).mp hz
    exact smallInj A.z A.hk.1 (HProof.pairSmall A q))
  have dh : incl E d h := by
    intro y hy
    obtain ⟨x,z,v,w⟩ := (hd y).mp hy
    obtain ⟨_,t,q,l⟩ := (vF x z).mp v
    exact (((l y).mp w).elim id id).symm ▸ hgG.2 _ _ q
  obtain ⟨N,iN,Nh,nN,dN⟩ := merge A inn id' nh dh
  obtain ⟨b,Nb,ib,eb⟩ := hull N Nh iN
  have nb : incl E n b := fun x hx => Nb _ (nN _ hx)
  have ex : Extends E k G g b := by
    intro i c v
    have cu : incl E c u := fun x hx => (hu x).mpr ⟨i,c,v,hx⟩
    refine ⟨fun x hx => nb x (mn x (um x (cu x hx))),?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,vz⟩ := (hF.1.1 x).mp (cu _ hx)
      obtain ⟨_,w,q,l⟩ := (vF x z).mp vz
      obtain rfl := (hgG.1.1.2 x (uh _ (cu _ hx))).unique hy q
      exact Nb _ (dN _ ((hd y).mpr ⟨x,z,vz,(l y).mpr (.inl rfl)⟩))
    rintro z ⟨d,hd,w⟩
    exact nb z (mn z (tm z ((ht z).mpr ⟨d,hd,liftSeq cu w⟩)))
  have q := l ⟨b,(hT b).mpr ⟨fun x hx => nb x (pn x hx),ib,eb⟩,ex⟩
  rintro i c hi ⟨z,hz,w⟩
  exact q i c ⟨z,(rg z).mpr ⟨hz,i,hi,c,w⟩,w⟩

/-- Choose stage indices internally, then use regularity to bound their range. -/
lemma unionClosed (hf : graphOn E f k)
    (inc : ∀ j a, graphValue E f j a → ∀ i b, E i j → graphValue E f i b →
          incl E b a ∧ (∀ x y, E x b → graphValue E G x y → E y a) ∧ ∀ g, Short E k b g → E g a)
    (hu : ∀ x, E x h ↔ ∃ j a, graphValue E f j a ∧ E x a) : ClosedUnder E k h := by
  rintro g ⟨i,hi,hg⟩
  let R := fun n j => ∃ x b, graphValue E g n x ∧ graphValue E f j b ∧ E x b
  let F : ClassRec.Rel 2 := exist (exist (Core.eval (u4 0) v3 v1 ⊓
    (Core.eval (u4 1) v2 v0 ⊓ mem v1 v0)))
  have law (n j) : instanceRel E F ![g,f] n j ↔ R n j := by
    simp only [F,instanceRel,sat_ex,sat_inf,sat_eval,memClause,Option.elim,R]
    rfl
  have ex (n) (hn : E n i) : ∃ j, E j k ∧ R n j := by
    obtain ⟨x,hx⟩ := (hg.1.1.1 n).mp hn
    obtain ⟨j,b,v,w⟩ := (hu x).mp (hg.2 _ _ hx)
    exact ⟨j,(hf.1.1 j).mpr ⟨b,v⟩,x,b,hx,v,w⟩
  obtain ⟨r,hr,lr⟩ := Arithmetic.uniform A.z A.ac i k R F ![g,f] law ex
  have le := A.hk.1.1 _ A.lt
  obtain ⟨d,hd,bd⟩ := shortSequenceBound E A.z A.ac k o A.hk A.ho le A.reg i r hi hr
    (fun n j v => (lr n j v).1)
  obtain ⟨t,ht,dt⟩ := higher A.hk.1 (infiniteInitialLimit E A.z k o A.hk A.ho le) hd
  obtain ⟨a,va⟩ := (hf.1.1 t).mp ht
  obtain ⟨b,vb⟩ := (hf.1.1 d).mp hd
  refine (hu g).mpr ⟨t,a,va,(inc t a va d b dt vb).2.2 g ⟨i,hi,hg.1,?_⟩⟩
  intro n y vy
  have hn := (hg.1.1.1 n).mpr ⟨y,vy⟩
  obtain ⟨j,vj⟩ := (hr.1.1 n).mp hn
  obtain ⟨x,c,vx,vc,w⟩ := (lr n j vj).2
  obtain rfl := (hg.1.1.2 n hn).unique vy vx
  exact (inc d b vb j c (bd n j vj) vc).1 _ w

lemma build (hgG : finiteSeq E h h G) (C : Context D P) (hm : StructureOK E false h e h)
    (ip : injectsInto E p k) (ph : incl E p h) (ch : ClosedUnder E k h)
    (hs : ∀ f, E f s ↔ Short E k k f) (bs : injectsInto E s k) :
    ∃ X, incl E p X ∧ injectsInto E X k ∧ Elementary D P X h e ∧ ClosedUnder E k X ∧
      ∀ x y, E x X → graphValue E G x y → E y X := by
  obtain ⟨f,hf,st,inc⟩ := chain A hgG C hm ip ph ch hs bs
  have le := A.hk.1.1 _ A.lt
  obtain ⟨X,hX,ix⟩ := boundedUnion E A.z A.ac k o A.hk A.ho le k f hf
    (inclusionInjection A.z fun _ => id) (fun j a r => (st j a r).2.1)
  obtain ⟨a,ha⟩ := (hf.1.1 o).mp A.lt
  obtain ⟨F,hF,_⟩ := existsRange E A.z f
  refine ⟨X,fun x w => (hX x).mpr ⟨o,a,ha,(st o a ha).1 x w⟩,ix,?_,unionClosed A hf inc hX,?_⟩
  case refine_2 =>
    intro x y hx hy
    obtain ⟨j,b,v,w⟩ := (hX x).mp hx
    obtain ⟨t,ht,jt⟩ := higher A.hk.1 (infiniteInitialLimit E A.z k o A.hk A.ho le)
      ((hf.1.1 j).mpr ⟨b,v⟩)
    obtain ⟨d,vd⟩ := (hf.1.1 t).mp ht
    exact (hX y).mpr ⟨t,d,vd,(inc _ _ vd _ _ jt v).2.1 x y w hy⟩
  apply elementaryUnion E A.z o A.ho D P C.Lw C.R h e hm F
    (fun n => n a ((hF a).mpr ⟨o,ha⟩))
  · intro b hb
    obtain ⟨j,r⟩ := (hF b).mp hb
    exact (st j b r).2.2
  · intro b c hb hc
    obtain ⟨i,u⟩ := (hF b).mp hb
    obtain ⟨j,v⟩ := (hF c).mp hc
    have hi := (hf.1.1 i).mpr ⟨b,u⟩
    have hj := (hf.1.1 j).mpr ⟨c,v⟩
    rcases A.hk.1.2.2.2.1 _ hi _ hj with rfl|l|l
    · obtain rfl := (hf.1.2 _ hi).unique u v
      exact ⟨_,hb,fun _ => id,fun _ => id⟩
    · exact ⟨_,hc,(inc _ _ v _ _ l u).1,fun _ => id⟩
    · exact ⟨_,hb,fun _ => id,(inc _ _ u _ _ l v).1⟩
  · intro x
    rw [hX]
    constructor
    · rintro ⟨j,b,v,w⟩
      exact ⟨b,(hF b).mpr ⟨j,v⟩,w⟩
    · rintro ⟨b,hb,w⟩
      obtain ⟨j,v⟩ := (hF b).mp hb
      exact ⟨j,b,v,w⟩
omit A

abbrev Part (E : M → M → Prop) (a : M) := {x // E x a}
abbrev ed (E : M → M → Prop) (a : M) (x y : Part E a) := E x.val y.val
def edge (E : M → M → Prop) (h e : M) :=
  ∀ x y, E x h → E y h → (graphValue E e x y ↔ E x y)
variable {X B c r : M}
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

lemma agree (C : Context D P) (el : Elementary D P X h e) (ee : edge E h e)
    {n} (p : Form α) (j : α → Fin n) (v : Fin n → Part E X)
    (w : Fin n → Part E h) (vw : ∀ l, (v l).val = (w l).val) :
    truth (ed E X) p (v ∘ j) ↔ truth (ed E h) p (w ∘ j) := by
  obtain ⟨f,sub,_,ma⟩ := el
  obtain ⟨s,hs,vs⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R X f sub.1 n ⊥ v).1
  have ef (x y : Part E X) : graphValue E f x.val y.val ↔ ed E X x y :=
    ((sub.2.2.2 _ x.property).2 _ y.property).trans
      (ee _ _ (sub.2.2.1 _ x.property) (sub.2.2.1 _ y.property))
  let l := Fin.val ∘ j
  have sx := standardSat E C.H o C.ho D P C.Lw C.R X f sub.1 (ed E X) ef p l
    (v ∘ j) s hs (fun i => vs (j i))
  have sh := standardSat E C.H o C.ho D P C.Lw C.R h e sub.2.1 (ed E h)
    (fun x y => ee _ _ x.property y.property) p l (w ∘ j) s (liftSeq sub.2.2.1 hs)
    (fun i => by simpa only [Function.comp_apply,← vw,l] using vs (j i))
  obtain ⟨r,hr,_⟩ := graphExists C false X f X
  obtain ⟨u,hu,_⟩ := graphExists C false h e h
  rw [← sx,← sh,trueSpec C sub.1 hr,trueSpec C sub.2.1 hu]
  apply ma r u hr hu (D.ops.num 0) _ _ s _ hs (Core.Truth.emptySeq C X)
  exact ((standardCodes E C.H o C.ho D C.Lw).2.1 false 0 _).mpr
    ((treeAgreement.2.2 ..).mpr ⟨_,rfl,formulaAgreement.1 l p⟩)

def collectAx {n} (p : ClassRec.Rel n) : L.Sentence :=
  closeInput ((Core.ball v0 (exist (applyReplacement p v1 v0 (fun i => u3 i)))).imp
    (exist (Core.ball v1 (Core.bex v1 (applyReplacement p v1 v0 (fun i => u4 i))))))

lemma collectLaw {n} (p : ClassRec.Rel n) :
    satisfies E (collectAx p) default ↔
    ∀ a (v : Fin n → M), (∀ x, E x a → ∃ y, instanceRel E p v x y) →
    ∃ b, ∀ x, E x a → ∃ y, E y b ∧ instanceRel E p v x y := by
  rw [collectAx,closeInputSemantics]
  simp only [Core.ball,Core.bex,sat_imp,sat_all,sat_ex,sat_inf,sat_apply,memClause,Option.elim]
  rfl

lemma transfer {N : Type w} [Nonempty N] {R : N → N → Prop}
    (u : ∀ p : L.Sentence, satisfies E p default → satisfies R p default)
    (m : modelsMinus E) : modelsMinus R := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := m
  refine ⟨u _ a,u _ b,u _ c,u _ d,u _ e,u _ f,u _ g,fun p => u _ (h p),
    fun p => u _ (i p),?_⟩
  intro n p v t
  exact (collectLaw p).mp (u _ ((collectLaw p).mpr (fun a v => j p v a))) t v

lemma elemMinus [Nonempty (Part E X)] [Nonempty (Part E h)]
    (C : Context D P) (el : Elementary D P X h e) (ee : edge E h e)
    (mh : modelsMinus (ed E h)) : modelsMinus (ed E X) := by
  apply transfer _ mh
  intro p hp
  have u := agree C el ee p (n := 0) Empty.elim Fin.elim0 Fin.elim0 (fun i => i.elim0)
  rw [show (Fin.elim0 : Fin 0 → Part E X) ∘ (Empty.elim : Empty → Fin 0) = default
    from Subsingleton.elim _ _,show (Fin.elim0 : Fin 0 → Part E h) ∘
      (Empty.elim : Empty → Fin 0) = default from Subsingleton.elim _ _] at u
  exact u.mpr hp

omit [Nonempty M] in
lemma isoMinus [Nonempty (Part E X)] [Nonempty (Part E B)]
    (iso : Collapse.setIso E X r B c)
    (er : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (mx : modelsMinus (ed E X)) : modelsMinus (ed E B) := by
  obtain ⟨_,_,dom,tot,ran,inj,rel⟩ := iso
  have ex (x : Part E X) : ∃ y : Part E B, graphValue E c x.val y.val := by
    obtain ⟨y,hy,_⟩ := tot _ x.property
    exact ⟨⟨y,(ran y).mpr ⟨_,hy⟩⟩,hy⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro x y l
      exact Subtype.ext (inj _ _ _ (hf x) (l.symm ▸ hf y : graphValue E c y.val (f x).val))
    · intro y
      obtain ⟨x,hx⟩ := (ran _).mp y.property
      have hX := dom _ _ hx
      exact ⟨⟨x,hX⟩,Subtype.ext ((tot _ hX).unique (hf ⟨x,hX⟩) hx)⟩
  let _ := interpret (ed E X)
  let _ := interpret (ed E B)
  let F : Part E X ≃[L] Part E B := {
    toEquiv := _root_.Equiv.ofBijective f bij
    map_fun' := fun u => nomatch u
    map_rel' := by
      intro n q v
      let x := v (Fin.cast q.down.symm 0)
      let y := v (Fin.cast q.down.symm 1)
      exact (rel _ _ _ _ (hf x) (hf y)).symm.trans ((er _ _).trans
        (and_iff_right x.property |>.trans (and_iff_right y.property))) }
  exact transfer (fun p => (StrongHomClass.realize_sentence F p).mp) mx

lemma twoLaw (v : α → M) (a b c : α) :
    truth E (Core.unordered a b c) v ↔ twoSet E (v a) (v b) (v c) := by
  change satisfies E _ _ ↔ _
  simp only [Core.unordered,sat_all,sat_iff,memClause,sat_or,sat_eq,Option.elim,twoSet]

def Pairs (E : M → M → Prop) (X : M) :=
  ∀ x y a, E x X → E y X → twoSet E x y a → E a X

lemma pairClosed [Nonempty (Part E X)] [Nonempty (Part E h)]
    (C : Context D P) (el : Elementary D P X h e) (ee : edge E h e)
    (th : Core.transSet E h) (mx : modelsMinus (ed E X)) : Pairs E X := by
  intro x y a hx hy ha
  let x' : Part E X := ⟨x,hx⟩
  let y' : Part E X := ⟨y,hy⟩
  obtain ⟨z,hz⟩ := (pairingSemantics _).mp mx.2.2.1 x' y'
  have sub : incl E X h := by obtain ⟨_,l,_⟩ := el; exact l.2.2.1
  let up : Part E X → Part E h := fun t => ⟨t.val,sub _ t.property⟩
  let v := ![x',y',z]
  have q := agree C el ee (Core.unordered (0 : Fin 3) 1 2) id v (up ∘ v) (fun _ => rfl)
  rw [twoLaw,twoLaw] at q
  have p : twoSet (ed E h) (up x') (up y') (up z) := q.mp hz
  have w : twoSet E x y z.val := by
    intro t
    constructor
    · intro ht
      exact ((p ⟨t,th _ (up z).property _ ht⟩).mp ht).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (p (up x')).mpr (.inl rfl)
      · exact (p (up y')).mpr (.inr rfl)
  exact (show z.val = a from extSet C.H fun t => (w t).trans (ha t).symm) ▸ z.property

def Eqn (E : M → M → Prop) (X c : M) :=
  ∀ x z, graphValue E c x z → ∀ b, E b z ↔ ∃ t, E t X ∧ E t x ∧ graphValue E c t b

lemma fixed (H : modelsZF E) (hc : graphOn E c X) (eqn : Eqn E X c)
    (ta : Core.transSet E a) (ax : incl E a X) : ∀ x, E x a → graphValue E c x x := by
  obtain ⟨d,hd⟩ := cut H a (fun t => ¬ graphValue E c t t)
    (Core.eval (some (0 : Fin 1)) v0 v0).not (fun _ => c)
    (fun t => (sat_not ..).trans (not_congr (sat_eval ..)))
  intro x hx
  by_contra bad
  obtain ⟨y,hy,miny⟩ := (foundationSemantics E).mp
    (H _ ((memZF _).mpr (by simp))) d ⟨x,(hd x).mpr ⟨hx,bad⟩⟩
  obtain ⟨ya,ny⟩ := (hd y).mp hy
  have ih (t) (ht : E t y) : graphValue E c t t :=
    Classical.byContradiction fun u => miny t ht ((hd t).mpr ⟨ta _ ya _ ht,u⟩)
  obtain ⟨z,hz⟩ := (hc.1.1 y).mp (ax _ ya)
  have zy : z = y := by
    apply extSet H
    intro b
    rw [eqn _ _ hz]
    constructor
    · rintro ⟨t,tx,ty,tb⟩
      exact (hc.1.2 _ tx).unique (ih _ ty) tb ▸ ty
    · exact fun u => ⟨b,ax _ (ta _ ya _ u),u,ih _ u⟩
  exact ny (zy ▸ hz)

omit [Nonempty M] in
lemma mapTwo (hc : graphOn E c X) (eqn : Eqn E X c) {u v z : M}
    (hu : graphValue E c x u) (hv : graphValue E c y v)
    (hz : graphValue E c a z) (p : twoSet E x y a) : twoSet E u v z := by
  intro t
  rw [eqn _ _ hz]
  constructor
  · rintro ⟨w,wx,wa,wt⟩
    rcases (p w).mp wa with rfl|rfl
    · exact .inl ((hc.1.2 _ wx).unique wt hu)
    · exact .inr ((hc.1.2 _ wx).unique wt hv)
  · rintro (rfl|rfl)
    · exact ⟨x,(hc.1.1 x).mpr ⟨_,hu⟩,(p x).mpr (.inl rfl),hu⟩
    · exact ⟨y,(hc.1.1 y).mpr ⟨_,hv⟩,(p y).mpr (.inr rfl),hv⟩

omit [Nonempty M] in
lemma mapPair (hc : graphOn E c X) (eqn : Eqn E X c) (px : Pairs E X) {u v : M}
    (hu : graphValue E c x u) (hv : graphValue E c y v)
    (p : kuratowski E x y a) : ∃ z, graphValue E c a z ∧ kuratowski E u v z := by
  obtain ⟨d,hd,l,hl,q⟩ := p
  have hx := (hc.1.1 x).mpr ⟨_,hu⟩
  have hy := (hc.1.1 y).mpr ⟨_,hv⟩
  have dx := px _ _ _ hx hx hd
  have lx := px _ _ _ hx hy hl
  obtain ⟨m,hm⟩ := (hc.1.1 d).mp dx
  obtain ⟨n,hn⟩ := (hc.1.1 l).mp lx
  obtain ⟨z,hz⟩ := (hc.1.1 a).mp (px _ _ _ dx lx q)
  exact ⟨z,hz,m,mapTwo hc eqn hu hu hm hd,n,mapTwo hc eqn hu hv hn hl,
    mapTwo hc eqn hm hn hz q⟩

/-- Lift each entry along the collapse. The lifted graph belongs to X, and its
    collapse equals the original graph because indices are fixed and pairs are preserved. -/
lemma collapseClosed (H : modelsZF E) (ac : satisfies E choiceAx default)
    (iso : Collapse.setIso E X r B c) (eqn : Eqn E X c)
    (px : Pairs E X) (ok : isOrdSet E k) (fix : ∀ x, E x k → graphValue E c x x)
    (cl : ClosedUnder E k X) : ClosedUnder E k B := by
  rintro f ⟨i,hi,hf⟩
  let R := fun n x => ∃ y, graphValue E f n y ∧ graphValue E c x y
  let F : ClassRec.Rel 2 := exist (Core.eval (u3 0) v2 v0 ⊓ Core.eval (u3 1) v1 v0)
  have law (n x) : instanceRel E F ![f,c] n x ↔ R n x := by
    simp only [F,instanceRel,sat_ex,sat_inf,sat_eval,Option.elim,R]
    rfl
  have ran := iso.2.2.2.2.1
  have ex (n) (hn : E n i) : ∃ x, E x X ∧ R n x := by
    obtain ⟨y,hy⟩ := (hf.1.1.1 n).mp hn
    obtain ⟨x,hx⟩ := (ran y).mp (hf.2 _ _ hy)
    exact ⟨x,iso.2.2.1 _ _ hx,y,hy,hx⟩
  obtain ⟨g,hg,vg⟩ := Arithmetic.uniform H ac i X R F ![f,c] law ex
  have gx := cl g ⟨i,hi,hg,fun n x v => (vg n x v).1⟩
  obtain ⟨z,hz⟩ := (iso.1.1.1 g).mp gx
  have zf : z = f := by
    apply extSet H
    intro d
    rw [eqn g z hz]
    constructor
    · rintro ⟨p,hp,u,v⟩
      obtain ⟨n,hn,x,q⟩ := hg.2 _ u
      obtain ⟨y,w,m⟩ := (vg n x ⟨p,u,q⟩).2
      obtain ⟨l,hl,r⟩ := mapPair iso.1 eqn px (fix _ (ok.1 _ hi _ hn)) m q
      obtain rfl := (iso.1.1.2 _ hp).unique v hl
      obtain ⟨t,ht,w'⟩ := w
      exact Arithmetic.peq H w' r ▸ ht
    · intro hd
      obtain ⟨n,hn,y,q⟩ := hf.1.2 _ hd
      obtain ⟨x,p,hp,u⟩ := (hg.1.1 n).mp hn
      obtain ⟨y',w,m⟩ := (vg n x ⟨p,hp,u⟩).2
      obtain rfl := (hf.1.1.2 _ hn).unique (show graphValue E f n y from ⟨d,hd,q⟩) w
      obtain ⟨l,hl,r⟩ := mapPair iso.1 eqn px (fix _ (ok.1 _ hi _ hn)) m u
      exact ⟨p,iso.2.2.1 _ _ hl,hp,Arithmetic.peq H r q ▸ hl⟩
  exact zf ▸ (ran z).mpr ⟨g,hz⟩

lemma collapse (H : modelsZF E) [Nonempty (Part E X)]
    (mx : modelsMinus (ed E X)) (el : Elementary D P X h e) (ee : edge E h e) :
    ∃ r B c, (∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y) ∧
      Collapse.setIso E X r B c ∧ Eqn E X c := by
  obtain ⟨r,sub,_⟩ := el
  have er (x y) : graphValue E r x y ↔ E x X ∧ E y X ∧ E x y := by
    have u (hx : E x X) (hy : E y X) := ((sub.2.2.2 x hx).2 y hy).trans
      (ee x y (sub.2.2.1 _ hx) (sub.2.2.1 _ hy))
    constructor
    · rintro ⟨z,hz,p⟩
      obtain ⟨a,ha,b,hb,q⟩ := sub.1.2.1 z hz
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords H p q
      exact ⟨ha,hb,(u ha hb).mp ⟨z,hz,p⟩⟩
    · exact fun ⟨hx,hy,l⟩ => (u hx hy).mpr l
  have wf : minimalProperty E X r := by
    intro a _ ne
    obtain ⟨x,hx,l⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) a ne
    exact ⟨x,hx,fun y hy v => l y ((er _ _).mp v).2.2 hy⟩
  have ext : Collapse.extensional (fun x => E x X) (graphValue E r) := by
    intro x hx y hy l
    apply congrArg Subtype.val ((extensionalitySemantics _).mp mx.1 ⟨x,hx⟩ ⟨y,hy⟩ ?_)
    intro t
    simpa only [er,t.property,hx,hy,true_and] using l t.val t.property
  obtain ⟨B,c,iso,eqn,_⟩ := mostowski E H X r wf ext
  refine ⟨r,B,c,er,iso,?_⟩
  intro x z v b
  rw [eqn _ _ v]
  simp only [er,iso.2.2.1 _ _ v,true_and,and_self_left, and_assoc]

local notation "N" => Num E o
local notation "S" => D.ops.succ
local notation "Z" => D.ops.zero
variable {u l m d z : M}

omit [Nonempty M] in
lemma liftRead (cs : Comp E c s t) (ch : Comp E c h g) (i : N) (y : M) :
    readVar D t g i y ↔ ∃ x, readVar D s h i x ∧ graphValue E c x y := by
  constructor
  · rintro ⟨j,⟨q,v⟩|⟨q,v⟩⟩
    · obtain ⟨x,p,w⟩ := (cs _ _).mp v
      exact ⟨x,⟨j,.inl ⟨q,p⟩⟩,w⟩
    · obtain ⟨x,p,w⟩ := (ch _ _).mp v
      exact ⟨x,⟨j,.inr ⟨q,p⟩⟩,w⟩
  · rintro ⟨x,⟨j,⟨q,v⟩|⟨q,v⟩⟩,w⟩
    · exact ⟨j,.inl ⟨q,(cs _ _).mpr ⟨x,v,w⟩⟩⟩
    · exact ⟨j,.inr ⟨q,(ch _ _).mpr ⟨x,v,w⟩⟩⟩

lemma appVal (H : modelsZF E) (p : appended E h i x a) (j y : M) :
    graphValue E a j y ↔ graphValue E h j y ∨ j = i ∧ y = x := by
  constructor
  · rintro ⟨v,hv,q⟩
    rcases (p v).mp hv with w|w
    · exact .inl ⟨v,w,q⟩
    · exact .inr (Arithmetic.coords H q w)
  · rintro (⟨v,hv,q⟩|⟨rfl,rfl⟩)
    · exact ⟨v,(p v).mpr (.inl hv),q⟩
    obtain ⟨v,hv,_⟩ := pairExists E H j y
    exact ⟨v,(p v).mpr (.inr hv),hv⟩

lemma appComp (H : modelsZF E) (iso : Collapse.setIso E X r B c)
    (ch : Comp E c h g) (xy : graphValue E c x y)
    (p : appended E h i x a) (q : appended E g i y b) : Comp E c a b := by
  intro j z
  rw [appVal H q,ch]
  simp only [appVal H p]
  constructor
  · rintro (⟨v,hv,w⟩|⟨rfl,rfl⟩)
    · exact ⟨v,.inl hv,w⟩
    · exact ⟨x,.inr ⟨rfl,rfl⟩,xy⟩
  · rintro ⟨v,hv|⟨rfl,rfl⟩,w⟩
    · exact .inl ⟨v,hv,w⟩
    · exact .inr ⟨rfl,(iso.1.1.2 _ (iso.2.2.1 _ _ xy)).unique w xy⟩

-- The induction predicate is internal. Both the full assignments and the
-- bound stacks are related by composition with the collapse graph.
def BelowIso (D : Machine E o) (X B c l u s t : M) (d : N) :=
  ∀ p : N, E (depth D p).val d.val → ∀ n : N, ∀ h g,
    finiteSeq E X n.val h → finiteSeq E B n.val g → Comp E c h g →
    (Holds E l p.val s h ↔ Holds E u p.val t g)

def isoForm (P : Programs) (w z X B c l u s t d : α) :=
  Core.ball w ((exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ mem v0 (u2 d))).imp
    (Core.ball (some w) (univ (univ ((mapEntry (u2 v0) (u4 X) v1).imp
      ((mapEntry (u2 v0) (u4 B) v0).imp ((compF (u4 c) v1 v0).imp
        ((holds (u4 l) v3 (u4 s) v1).iff (holds (u4 u) v3 (u4 t) v0)))))))))

variable (C : Context D P)
include C
lemma isoLaw (v : α → M) (w z X B c l u s t d : α) (i : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hd : v d = i.val) :
    satisfies E (isoForm P w z X B c l u s t d) v ↔
      BelowIso D (v X) (v B) (v c) (v l) (v u) (v s) (v t) i := by
  have R := C.R
  unfold Machine.represents at R
  simp only [isoForm,Core.ball,sat_all,sat_imp,sat_iff,sat_inf,sat_ex,memClause,
    satMap C,compLaw,satHolds,test,show @operation = @call from rfl,call_clause,Option.elim,
    hw,hz,hd,subAll (E := E) (o := o),R,Machine.exec,exists_eq_left,BelowIso,depth]

lemma isoStep (iso : Collapse.setIso E X r B c)
    (edgeMap : ∀ v w a b, graphValue E c v a → graphValue E c w b →
      (graphValue E f v w ↔ graphValue E e a b))
    (hl : Graph D false X f X l) (hu : Graph D false B e B u)
    (hs : finiteSeq E X o s) (ht : finiteSeq E B o t) (cs : Comp E c s t)
    {n p : N} (hh : finiteSeq E X n.val h) (hg : finiteSeq E B n.val g)
    (ch : Comp E c h g) (ih : BelowIso D X B c l u s t (depth D p)) :
    Holds E l p.val s h ↔ Holds E u p.val t g := by
  by_cases hc : D.accepts false n p
  · rw [holdsStep C hl hc hs hh,holdsStep C hu hc ht hg]
    unfold Truth.Step
    refine exists_congr fun tag => exists_congr fun x => exists_congr fun y =>
      and_congr_right fun q => ?_
    subst p
    have rd (i : N) (F G : M → Prop)
        (eq : ∀ v w, graphValue E c v w → (F v ↔ G w)) :
        (∃ v, readVar D s h i v ∧ F v) ↔ ∃ w, readVar D t g i w ∧ G w := by
      simp only [liftRead cs ch]
      constructor
      · rintro ⟨v,hv,z⟩
        obtain ⟨w,hw⟩ := (iso.1.1.1 v).mp (readIn hs hh hv)
        exact ⟨w,⟨v,hv,hw⟩,(eq v w hw).mp z⟩
      · rintro ⟨w,⟨v,hv,hw⟩,z⟩
        exact ⟨v,hv,(eq v w hw).mpr z⟩
    unfold Branch
    refine or_congr ?_ (or_congr (and_congr_right' ?_)
      (or_congr (and_congr_right fun ht' => ?_) (and_congr_right fun ht' => ?_)))
    · simp only [exists_and_left]
      refine rd x _ _ fun v a va => rd y _ _ fun w b wb =>
        or_congr (and_congr_right' ?_) (and_congr_right' (edgeMap _ _ _ _ va wb))
      exact ⟨by rintro rfl; exact (iso.1.1.2 _ (iso.2.2.1 _ _ va)).unique va wb,
        by rintro rfl; exact iso.2.2.2.2.2.1 _ _ _ va wb⟩
    · rw [show (∃ v, E v X ∧ readVar D s h x v) ↔ (∃ v, readVar D s h x v ∧ E v X) from exists_congr fun _ => and_comm,
          show (∃ v, E v B ∧ readVar D t g x v) ↔ (∃ v, readVar D t g x v ∧ E v B) from exists_congr fun _ => and_comm]
      exact rd x _ _ fun v w vw => iff_of_true (iso.2.2.1 _ _ vw)
        ((iso.2.2.2.2.1 w).mpr ⟨v,vw⟩)
    · subst tag
      rw [(node3 C x y).1] at ih
      have lt (i j : N) : E i.val (S (D.ops.max i j)).val ∧ E j.val (S (D.ops.max i j)).val := by
        by_cases v : E i.val j.val
        · rw [(C.Lw.maximum i j).1 v]
          exact ⟨((base C).ltS _ _).mpr (.inl v),(base C).self _⟩
        rw [(C.Lw.maximum i j).2 v]
        exact ⟨(base C).self _,((base C).ltS _ _).mpr (leCases C v)⟩
      have z := lt (depth D x) (depth D y)
      exact imp_congr (ih x z.1 n h g hh hg ch) (ih y z.2 n h g hh hg ch)
    · subst tag
      rw [(node4 C x y).1] at ih
      have step (v w) (vw : graphValue E c v w) :
          (∃ a, appended E h n.val v a ∧ Holds E l x.val s a) ↔
          ∃ b, appended E g n.val w b ∧ Holds E u x.val t b := by
        have vx := iso.2.2.1 _ _ vw
        have wb := (iso.2.2.2.2.1 w).mpr ⟨v,vw⟩
        obtain ⟨a,⟨pa,ha⟩,_⟩ := (((finiteSequences E C.H o C.ho X).2 _ n.property).2 h hh).2.2 v vx _ (C.Lw.next n)
        obtain ⟨b,⟨pb,hb⟩,_⟩ := (((finiteSequences E C.H o C.ho B).2 _ n.property).2 g hg).2.2 w wb _ (C.Lw.next n)
        have eq := ih x ((base C).self _) (S n) a b ha hb (appComp C.H iso ch vw pa pb)
        constructor
        · rintro ⟨j,pj,hj⟩
          obtain rfl : j = a := extSet C.H fun z => (pj z).trans (pa z).symm
          exact ⟨b,pb,eq.mp hj⟩
        · rintro ⟨j,pj,hj⟩
          obtain rfl : j = b := extSet C.H fun z => (pj z).trans (pb z).symm
          exact ⟨a,pa,eq.mpr hj⟩
      constructor
      · intro all w hw
        obtain ⟨v,vw⟩ := (iso.2.2.2.2.1 _).mp hw
        exact (step v w vw).mp (all v (iso.2.2.1 _ _ vw))
      · intro all v hv
        obtain ⟨w,vw⟩ := (iso.1.1.1 _).mp hv
        exact (step v w vw).mpr (all w ((iso.2.2.2.2.1 _).mpr ⟨v,vw⟩))
  exact iff_of_false (mt (validOf C hl hh) hc) (mt (validOf C hu hg) hc)

lemma mappedTruth (iso : Collapse.setIso E X r B c)
    (er : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (el : Elementary D P X m d) (em : edge E m d)
    (hb : StructureOK E false B e B) (eb : edge E B e)
    (hs : finiteSeq E X o s) (ht : finiteSeq E B o t) (cs : Comp E c s t)
    (p : N) (hp : D.accepts false Z p) :
    TrueAt E P false m d m p.val s ↔ TrueAt E P false B e B p.val t := by
  obtain ⟨f,sub,_,ma⟩ := el
  obtain ⟨l,hl,_⟩ := graphExists C false X f X
  obtain ⟨u,hu,_⟩ := graphExists C false B e B
  obtain ⟨v,hv,_⟩ := graphExists C false m d m
  have edgeMap (x y a b) (xa : graphValue E c x a) (yb : graphValue E c y b) :
      graphValue E f x y ↔ graphValue E e a b := by
    have hx := iso.2.2.1 _ _ xa
    have hy := iso.2.2.1 _ _ yb
    have ran := iso.2.2.2.2.1
    rw [(sub.2.2.2 x hx).2 y hy,em _ _ (sub.2.2.1 _ hx) (sub.2.2.1 _ hy),
      eb _ _ ((ran a).mpr ⟨_,xa⟩) ((ran b).mpr ⟨_,yb⟩),← iso.2.2.2.2.2.2 _ _ _ _ xa yb,er]
    simp only [hx,hy,true_and]
  have ind : ∀ i, BelowIso D X B c l u s t i := by
    refine indN (base C) (BelowIso D X B c l u s t)
      (isoForm P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5)
        (some 6) (some 7) (some 8) none)
      ![o,D.ops.zero.val,X,B,c,l,u,s,t] (fun i => isoLaw C _ _ _ _ _ _ _ _ _ _ _ i rfl rfl rfl)
      (fun _ w => (C.Lw.empty _ w).elim) ?_
    intro i ih x hx n h g hh hg ch
    apply isoStep C iso edgeMap hl hu hs ht cs hh hg ch
    intro y hy
    rcases ((base C).ltS _ _).mp hx with k|k
    · exact ih y (transLT C hy k)
    · rw [show depth D x = i from k] at hy
      exact ih y hy
  rw [trueSpec C sub.2.1 hv,trueSpec C hb hu]
  refine (ma l v hl hv Z p hp s _ hs (Core.Truth.emptySeq C X)).symm.trans ?_
  apply ind (S (depth D p)) p ((base C).self _) Z _ _ (Core.Truth.emptySeq C X) (Core.Truth.emptySeq C B)
  intro i y
  have no (x) : ¬ graphValue E D.ops.zero.val i x := fun ⟨j,hj,_⟩ => C.Lw.empty _ hj
  exact iff_of_false (no y) (fun ⟨x,hx,_⟩ => no x hx)

omit C

omit [Nonempty M] in
lemma updateComp {j : M} (cs : Comp E c s t) (iso : Collapse.setIso E X r B c)
    (xa : graphValue E c x a) (yb : graphValue E c y b)
    (p : updated E o s i j x y l) (q : updated E o t i j a b u) : Comp E c l u := by
  intro n v
  simp only [q.2,p.2,change]
  by_cases ni : n = i
  · simp only [ni,ne_eq,not_true_eq_false,false_and,true_and,or_false]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨x,⟨h,rfl⟩,xa⟩
    · rintro ⟨z,⟨h,rfl⟩,hz⟩
      exact ⟨h,(iso.1.1.2 _ (iso.2.2.1 _ _ xa)).unique hz xa⟩
  by_cases nj : n = j
  · have ji : j ≠ i := nj ▸ ni
    simp only [ji,nj,ne_eq,not_true_eq_false,not_false_eq_true,false_and,true_and,or_false,false_or]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨y,⟨h,rfl⟩,yb⟩
    · rintro ⟨z,⟨h,rfl⟩,hz⟩
      exact ⟨h,(iso.1.1.2 _ (iso.2.2.1 _ _ yb)).unique hz yb⟩
  simp only [ni,nj,ne_eq,not_false_eq_true,false_and,true_and,false_or,cs n v,and_assoc,exists_and_left]

lemma matrixAt {j : M} (H : modelsZF E) (p : updated E o s i j x y l) :
    matrix E P o m d z s i j x y ↔ TrueAt E P false m d m z l := by
  refine ⟨?_,fun w => ⟨l,p,w⟩⟩
  rintro ⟨u,q,w⟩
  exact (graphExt H q.1 p.1 fun n v => (q.2 n v).trans (p.2 n v).symm) ▸ w

lemma mapMatrix (A : HProof.Data E k o) (C : Context D P)
    (iso : Collapse.setIso E X r B c)
    (er : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (el : Elementary D P X m d) (em : edge E m d)
    (hb : StructureOK E false B e B) (eb : edge E B e)
    (hs : finiteSeq E X o s) (ht : finiteSeq E B o t) (cs : Comp E c s t)
    (p : N) (hp : D.accepts false Z p) (i j : M)
    (xa : graphValue E c x a) (yb : graphValue E c y b) :
    matrix E P o m d p.val s i j x y ↔ matrix E P o B e p.val t i j a b := by
  have ran := iso.2.2.2.2.1
  obtain ⟨l,pl,hl⟩ := HProof.updateExists A hs i j (iso.2.2.1 _ _ xa) (iso.2.2.1 _ _ yb)
  obtain ⟨u,pu,hu⟩ := HProof.updateExists A ht i j ((ran a).mpr ⟨_,xa⟩) ((ran b).mpr ⟨_,yb⟩)
  rw [matrixAt A.z pl,matrixAt A.z pu]
  exact mappedTruth C iso er el em hb eb hl hu (updateComp cs iso xa yb pl pu) p hp

lemma preSeq (A : HProof.Data E k o) (iso : Collapse.setIso E X r B c)
    (ht : finiteSeq E B o t) : ∃ s, finiteSeq E X o s ∧ Comp E c s t := by
  let R := fun n x => ∃ y, graphValue E t n y ∧ graphValue E c x y
  let F : ClassRec.Rel 2 := exist (Core.eval (u3 0) v2 v0 ⊓ Core.eval (u3 1) v1 v0)
  have law (n x) : instanceRel E F ![t,c] n x ↔ R n x := by
    simp only [F,instanceRel,sat_ex,sat_inf,sat_eval,Option.elim,R]
    rfl
  have ex (n) (hn : E n o) : ∃ x, E x X ∧ R n x := by
    obtain ⟨y,hy⟩ := (ht.1.1.1 n).mp hn
    obtain ⟨x,hx⟩ := (iso.2.2.2.2.1 y).mp (ht.2 _ _ hy)
    exact ⟨x,iso.2.2.1 _ _ hx,y,hy,hx⟩
  obtain ⟨s,hg,vg⟩ := Arithmetic.uniform A.z A.ac o X R F ![t,c] law ex
  refine ⟨s,⟨hg,fun n x v => (vg n x v).1⟩,fun n y => ⟨?_,?_⟩⟩
  · intro hy
    have hn := (ht.1.1.1 n).mpr ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (hg.1.1 n).mp hn
    obtain ⟨z,hz,q⟩ := (vg _ _ hx).2
    exact ⟨x,hx,(ht.1.1.2 _ hn).unique hz hy ▸ q⟩
  · rintro ⟨x,hx,q⟩
    obtain ⟨z,hz,w⟩ := (vg _ _ hx).2
    exact (iso.1.1.2 _ (vg _ _ hx).1).unique w q ▸ hz

-- A partial choice function for a matrix on the given argument set.
def Picks (E : M → M → Prop) (h a f : M) (R : M → M → Prop) :=
  (∀ x, (∃ y, graphValue E f x y) ↔ E x a ∧ ∃ y, E y h ∧ R x y) ∧
  (∀ x y, graphValue E f x y → R x y) ∧
  (∃ d, E d h ∧ ∀ x, E x d ↔ ∃ y, graphValue E f x y) ∧
  ∃ b, E b h ∧ ∀ y, E y b ↔ ∃ x, graphValue E f x y

open HProof (matrixForm matrixReal)
def picksF (P : Programs) (o h e p s i j a f : α) :=
  (univ ((exist (Core.eval (u2 f) v1 v0)).iff
    (mem v0 (some a) ⊓ Core.bex (some h)
      (matrixForm P (u2 o) (u2 h) (u2 e) (u2 p) (u2 s) (u2 i) (u2 j) v1 v0)))) ⊓
  (univ (univ ((Core.eval (u2 f) v1 v0).imp
    (matrixForm P (u2 o) (u2 h) (u2 e) (u2 p) (u2 s) (u2 i) (u2 j) v1 v0))) ⊓
  (Core.bex h (univ ((mem v0 v1).iff (exist (Core.eval (u3 f) v1 v0)))) ⊓
   Core.bex h (univ ((mem v0 v1).iff (exist (Core.eval (u3 f) v0 v1))))))

lemma picksLaw (v : α → M) (o h e p s i j a f : α) :
    satisfies E (picksF P o h e p s i j a f) v ↔
    Picks E (v h) (v a) (v f) (matrix E P (v o) (v h) (v e) (v p) (v s) (v i) (v j)) := by
  simp only [picksF,sat_inf,sat_all,sat_iff,sat_ex,sat_eval,memClause,sat_bex,
    matrixReal,sat_imp,Option.elim,Picks]

variable (U : HProof.Data E m o) (lh : ∀ x, E x h ↔ HProof.good E m x)
include U lh
lemma picksExist (P : Programs) (e p s i j a : M) (ha : E a h) :
    ∃ f, E f h ∧ Picks E h a f (matrix E P o h e p s i j) := by
  let R := matrix E P o h e p s i j
  let Q : ClassRec.Rel 7 := matrixForm P (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 v0
  let w := ![o,h,e,p,s,i,j]
  have sp (x y) : instanceRel E Q w x y ↔ R x y :=
    matrixReal P (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 v0
      (fun l : Option (Option (Fin 7)) => l.elim y (fun k => k.elim x w))
  obtain ⟨d,hd⟩ := cut U.z a (fun x => ∃ y, E y h ∧ R x y)
    (Core.bex (some 1) Q) w (by
      intro x
      refine (sat_bex (E := E) (fun i => i.elim x w) (some 1) Q).trans ?_
      exact exists_congr fun y => and_congr_right' (sp x y))
  have dh := HProof.close U lh
    (HProof.sub U (fun x hx => ((hd x).mp hx).1) (HProof.sm U lh ha))
    (fun x hx => HProof.tr U lh _ ha _ ((hd x).mp hx).1)
  obtain ⟨f,hf,vf⟩ := Arithmetic.uniform U.z U.ac d h R Q w sp (fun x hx => ((hd x).mp hx).2)
  have fh := HProof.close U lh (HProof.graphSmall U hf (HProof.sm U lh dh)) (by
    intro z hz
    obtain ⟨x,hx,y,q⟩ := hf.2 z hz
    exact HProof.kp U lh (HProof.tr U lh _ dh _ hx) (vf x y ⟨z,hz,q⟩).1 q)
  obtain ⟨b,hb,_⟩ := existsRange E U.z f
  have bh := HProof.close U lh (HProof.rangeSmall U hf (HProof.sm U lh dh) hb) (by
    intro y hy
    obtain ⟨x,hx⟩ := (hb y).mp hy
    exact (vf _ _ hx).1)
  exact ⟨f,fh,fun x => (hf.1.1 x).symm.trans (hd x),fun x y q => (vf x y q).2,
    ⟨d,dh,hf.1.1⟩,b,bh,hb⟩

omit U lh
-- A request is the nested key (formula, assignment, (i,j,argument set)).
-- The operation chooses a partial witness graph on all arguments admitting
-- witnesses, so no upward absoluteness of totality is needed.
def Serve (E : M → M → Prop) (P : Programs) (o h e z f : M) :=
  ∀ p s q i j a, Key E p s q z → Key E i j a q → E a h →
    Picks E h a f (matrix E P o h e p s i j)

local notation "u6" x:max => u3 (u3 x)
local notation "v4" => some v3
local notation "v5" => some v4

def serveF (P : Programs) (o h e z f : α) :=
  univ (univ (univ (univ (univ (univ
    ((key v5 v4 v3 (u6 z)).imp ((key v2 v1 v0 v3).imp ((mem v0 (u6 h)).imp
      (picksF P (u6 o) (u6 h) (u6 e) v5 v4 v2 v1 v0 (u6 f))))))))))

include U lh in
lemma server (C : Context D P) (e : M) :
    ∃ G, finiteSeq E h h G ∧ ∀ z f, graphValue E G z f → Serve E P o h e z f := by
  let F : ClassRec.Rel 3 := serveF P (u2 0) (u2 1) (u2 2) v1 v0
  have sp (z f) : instanceRel E F ![o,h,e] z f ↔ Serve E P o h e z f := by
    simp only [F,instanceRel,serveF,sat_all,sat_imp,satKey,memClause,picksLaw,Option.elim,Serve]
    rfl
  have ex (z) (hz : E z h) : ∃ f, E f h ∧ Serve E P o h e z f := by
    by_cases req : ∃ p s q i j a, Key E p s q z ∧ Key E i j a q ∧ E a h
    · obtain ⟨p,s,q,i,j,a,hz,hq,ha⟩ := req
      obtain ⟨f,hf,l⟩ := picksExist U lh P e p s i j a ha
      refine ⟨f,hf,?_⟩
      intro p' s' q' i' j' a' hz' hq' _
      obtain ⟨rfl,rfl,rfl⟩ := keyInj C hz hz'
      obtain ⟨rfl,rfl,rfl⟩ := keyInj C hq hq'
      exact l
    exact ⟨z,hz,fun p s q i j a v w u => (req ⟨p,s,q,i,j,a,v,w,u⟩).elim⟩
  obtain ⟨G,g,v⟩ := Arithmetic.uniform U.z U.ac h h _ F ![o,h,e] sp ex
  exact ⟨G,⟨g,fun z f r => (v _ _ r).1⟩,fun z f r => (v _ _ r).2⟩

omit [Nonempty M] in
lemma keyClosed (px : Pairs E X) (hx : E x X) (hy : E y X) (ha : E a X)
    (q : Key E x y a z) : E z X := by
  have kp {x y z} (hx : E x X) (hy : E y X) (p : kuratowski E x y z) : E z X := by
    obtain ⟨u,hu,v,hv,w⟩ := p
    exact px _ _ _ (px _ _ _ hx hx hu) (px _ _ _ hx hy hv) w
  obtain ⟨u,hu,hz⟩ := q
  exact kp hx (kp hy ha hu) hz

-- Elementarity for the two projections of the selected graph.
def Projections (E : M → M → Prop) (f : M) :=
  (∃ d, ∀ x, E x d ↔ ∃ y, graphValue E f x y) ∧
  ∃ b, ∀ y, E y b ↔ ∃ x, graphValue E f x y

def projF (f : α) :=
  (exist (univ ((mem v0 v1).iff (exist (Core.eval (u3 f) v1 v0))))) ⊓
  (exist (univ ((mem v0 v1).iff (exist (Core.eval (u3 f) v0 v1)))))

lemma projLaw (v : α → M) (f : α) :
    truth E (projF f) v ↔ Projections E (v f) := by
  change satisfies E _ _ ↔ _
  simp only [projF,sat_inf,sat_all,sat_ex,sat_iff,memClause,sat_eval,Option.elim,Projections]

lemma evalLaw (v : α → M) (f x y : α) :
    truth E (Core.eval f x y) v ↔ graphValue E (v f) (v x) (v y) := sat_eval ..

lemma domLaw (v : α → M) (f x : α) :
    truth E (exist (Core.eval (some f) (some x) v0)) v ↔ ∃ y, graphValue E (v f) (v x) y := by
  change satisfies E _ _ ↔ _
  simp only [sat_ex,sat_eval,Option.elim]

def Restricted (E : M → M → Prop) (X a : M) (R : M → M → Prop) :=
  (∃ d, E d X ∧ ∀ x, E x X → (E x d ↔ E x a ∧ ∃ y, E y X ∧ R x y)) ∧
  ∃ b, E b X ∧
    (∀ x, E x X → E x a → (∃ y, E y X ∧ R x y) → ∃ y, E y X ∧ E y b ∧ R x y) ∧
    ∀ y, E y X → E y b → ∃ x, E x X ∧ E x a ∧ R x y

include U lh in
lemma restrictPicks [Nonempty (Part E X)] [Nonempty (Part E h)]
    (C : Context D P) (el : Elementary D P X h e) (ee : edge E h e)
    (fx : E f X) {R : M → M → Prop} (pick : Picks E h a f R) : Restricted E X a R := by
  have sub : incl E X h := by obtain ⟨_,l,_⟩ := el; exact l.2.2.1
  let up : Part E X → Part E h := fun t => ⟨t.val,sub _ t.property⟩
  let F : Part E X := ⟨f,fx⟩
  have val (x y : Part E X) : graphValue (ed E X) F x y ↔ graphValue E f x.val y.val := by
    let v := ![F,x,y]
    have q := agree C el ee (Core.eval (0 : Fin 3) 1 2) id v (up ∘ v) (fun _ => rfl)
    rw [evalLaw,evalLaw] at q
    exact q.trans (HProof.valueIff U lh (up F) (up x) (up y))
  have dom (x : Part E X) : (∃ y, graphValue (ed E X) F x y) ↔
      E x.val a ∧ ∃ y, E y X ∧ R x.val y := by
    constructor
    · rintro ⟨y,v⟩
      have w := (val x y).mp v
      exact ⟨((pick.1 _).mp ⟨_,w⟩).1,y.val,y.property,pick.2.1 _ _ w⟩
    · rintro ⟨xa,y,hy,r⟩
      obtain ⟨z,hz⟩ := (pick.1 _).mpr ⟨xa,y,sub _ hy,r⟩
      let v := ![F,x]
      have q := agree C el ee (exist (Core.eval (some (0 : Fin 2)) (some 1) v0))
        id v (up ∘ v) (fun _ => rfl)
      rw [domLaw,domLaw] at q
      let w : Part E h := ⟨z,(HProof.values U lh (sub f fx) hz).2⟩
      exact q.mpr ⟨w,(HProof.valueIff U lh (up F) (up x) w).mpr hz⟩
  have pr : Projections (ed E h) (up F) := by
    obtain ⟨⟨d,dh,hd⟩,b,bh,hb⟩ := pick.2.2
    constructor
    · refine ⟨⟨d,dh⟩,fun x => (hd x.val).trans ⟨?_,?_⟩⟩
      · rintro ⟨y,hy⟩
        let w : Part E h := ⟨y,(HProof.values U lh (sub f fx) hy).2⟩
        exact ⟨w,(HProof.valueIff U lh (up F) x w).mpr hy⟩
      · rintro ⟨y,hy⟩
        exact ⟨_,(HProof.valueIff U lh (up F) x y).mp hy⟩
    · refine ⟨⟨b,bh⟩,fun y => (hb y.val).trans ⟨?_,?_⟩⟩
      · rintro ⟨x,hx⟩
        let w : Part E h := ⟨x,(HProof.values U lh (sub f fx) hx).1⟩
        exact ⟨w,(HProof.valueIff U lh (up F) w y).mpr hx⟩
      · rintro ⟨x,hx⟩
        exact ⟨_,(HProof.valueIff U lh (up F) x y).mp hx⟩
  have q := agree C el ee (projF (0 : Fin 1)) id ![F] (up ∘ ![F]) (fun _ => rfl)
  rw [projLaw,projLaw] at q
  obtain ⟨⟨d,hd⟩,b,hb⟩ := q.mpr pr
  refine ⟨⟨d.val,d.property,fun x hx => (hd ⟨x,hx⟩).trans (dom _)⟩,b.val,b.property,?_,?_⟩
  · intro x hx xa ex
    obtain ⟨y,v⟩ := (dom ⟨x,hx⟩).mpr ⟨xa,ex⟩
    exact ⟨y.val,y.property,(hb y).mpr ⟨_,v⟩,pick.2.1 _ _ ((val _ _).mp v)⟩
  · intro y hy yb
    obtain ⟨x,v⟩ := (hb ⟨y,hy⟩).mp yb
    exact ⟨x.val,x.property,((dom x).mp ⟨_,v⟩).1,pick.2.1 _ _ ((val _ _).mp v)⟩

omit [Nonempty M] in
lemma restrictedIso (iso : Collapse.setIso E X r B c)
    (er : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (aa : graphValue E c a b) {R T : M → M → Prop}
    (rel : ∀ x y z w, graphValue E c x z → graphValue E c y w → (R x y ↔ T z w))
    (v : Restricted E X a R) : Restricted E B b T := by
  obtain ⟨⟨d,dx,hd⟩,f,fx,hf,rf⟩ := v
  have ran := iso.2.2.2.2.1
  have dom := iso.2.2.1
  have val (x z) (xz : graphValue E c x z) := (ran z).mpr ⟨x,xz⟩
  have memEq (x y z w) (xz : graphValue E c x z) (yw : graphValue E c y w) :
      E x y ↔ E z w := by
    rw [← iso.2.2.2.2.2.2 _ _ _ _ xz yw,er]
    simp only [dom _ _ xz,dom _ _ yw,true_and]
  have ex (x z) (xz : graphValue E c x z) :
      (∃ y, E y X ∧ R x y) ↔ ∃ w, E w B ∧ T z w := by
    constructor
    · rintro ⟨y,hy,t⟩
      obtain ⟨w,yw⟩ := (iso.1.1.1 y).mp hy
      exact ⟨w,val _ _ yw,(rel _ _ _ _ xz yw).mp t⟩
    · rintro ⟨w,hw,t⟩
      obtain ⟨y,yw⟩ := (ran w).mp hw
      exact ⟨y,dom _ _ yw,(rel _ _ _ _ xz yw).mpr t⟩
  obtain ⟨l,dl⟩ := (iso.1.1.1 d).mp dx
  obtain ⟨g,fg⟩ := (iso.1.1.1 f).mp fx
  refine ⟨⟨l,val _ _ dl,?_⟩,g,val _ _ fg,?_,?_⟩
  · intro z hz
    obtain ⟨x,xz⟩ := (ran z).mp hz
    rw [← memEq _ _ _ _ xz dl,hd x (dom _ _ xz),memEq _ _ _ _ xz aa,ex _ _ xz]
  · intro z hz zb t
    obtain ⟨x,xz⟩ := (ran z).mp hz
    obtain ⟨y,hy,yf,q⟩ := hf x (dom _ _ xz) ((memEq _ _ _ _ xz aa).mpr zb) ((ex _ _ xz).mpr t)
    obtain ⟨w,yw⟩ := (iso.1.1.1 y).mp hy
    exact ⟨w,val _ _ yw,(memEq _ _ _ _ yw fg).mp yf,(rel _ _ _ _ xz yw).mp q⟩
  · intro w hw wg
    obtain ⟨y,yw⟩ := (ran w).mp hw
    obtain ⟨x,hx,xa,q⟩ := rf y (dom _ _ yw) ((memEq _ _ _ _ yw fg).mpr wg)
    obtain ⟨z,xz⟩ := (iso.1.1.1 x).mp hx
    exact ⟨z,val _ _ xz,(memEq _ _ _ _ xz aa).mp xa,(rel _ _ _ _ xz yw).mp q⟩

lemma sameSlot (p : matrix E P o B e z t i i x y) :
    matrix E P o B e z t i i x x := by
  obtain ⟨f,⟨hf,v⟩,q⟩ := p
  refine ⟨f,⟨hf,fun n w => (v n w).trans ?_⟩,q⟩
  by_cases l : n = i <;> simp [change,l]

include A U lh in
lemma schemesCollapse [Nonempty (Part E X)] [Nonempty (Part E h)]
    (C : Context D P) (el : Elementary D P X h e) (ee : edge E h e)
    (px : Pairs E X) (cl : ClosedUnder E k X) (kx : incl E k X)
    (iso : Collapse.setIso E X r B c)
    (er : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (kb : E k B) (hg : finiteSeq E h h G)
    (serve : ∀ z f, graphValue E G z f → Serve E P o h e z f)
    (cg : ∀ x y, E x X → graphValue E G x y → E y X) :
    Schemes E D P B := by
  obtain ⟨d,hb,eb,_⟩ := setSatGuard E A.z o A.ho D P C.Lw C.R B (fun n => n k kb)
  refine ⟨d,hb,eb,?_⟩
  intro p hp t ht i j
  refine ⟨fun x y => HProof.updateExists A ht i.val j.val,?_⟩
  intro b bb
  obtain ⟨a,ab⟩ := (iso.2.2.2.2.1 b).mp bb
  obtain ⟨s,hs,cs⟩ := preSeq A iso ht
  have sx := cl s ⟨o,A.lt,hs⟩
  have nx (v : N) := kx v.val (A.hk.1.1 _ A.lt _ v.property)
  have sub : incl E X h := by obtain ⟨_,l,_⟩ := el; exact l.2.2.1
  have get (j : N) : Restricted E B b (matrix E P o B d p.val t i.val j.val) := by
    obtain ⟨q,hq⟩ := makeKey C i.val j.val a
    obtain ⟨z,hz⟩ := makeKey C p.val s q
    have ax := iso.2.2.1 _ _ ab
    have zx := keyClosed px (nx p) sx (keyClosed px (nx i) (nx j) ax hq) hz
    obtain ⟨f,v⟩ := (hg.1.1.1 z).mp (sub _ zx)
    have pick := serve z f v _ _ _ _ _ _ hz hq (sub _ ax)
    exact restrictedIso iso er ab
      (fun x y z w xz yw => mapMatrix A C iso er el ee hb eb hs ht cs p hp i.val j.val xz yw)
      (restrictPicks U lh C el ee (cg _ _ zx v) pick)
  have tr := iso.2.1
  constructor
  · obtain ⟨l,lb,hl⟩ := (get i).1
    refine ⟨l,lb,fun x => ⟨?_,?_⟩⟩
    · intro xl
      obtain ⟨xb,y,_,q⟩ := (hl x (tr _ lb _ xl)).mp xl
      exact ⟨xb,sameSlot q⟩
    · rintro ⟨xb,q⟩
      have hx := tr _ bb _ xb
      exact (hl x hx).mpr ⟨xb,x,hx,q⟩
  obtain ⟨l,lb,hf,rf⟩ := (get j).2
  constructor
  · intro tot
    refine ⟨l,lb,fun x xb => ?_⟩
    obtain ⟨y,_,yl,q⟩ := hf x (tr _ bb _ xb) xb (tot x xb)
    exact ⟨y,yl,q⟩
  · intro tot
    refine ⟨l,lb,fun y => ⟨?_,?_⟩⟩
    · intro yl
      have hy := tr _ lb _ yl
      obtain ⟨x,_,xb,q⟩ := rf y hy yl
      exact ⟨hy,x,xb,q⟩
    · rintro ⟨hy,x,xb,q⟩
      obtain ⟨w,hw,wl,rw'⟩ := hf x (tr _ bb _ xb) xb (tot x xb).exists
      exact (tot x xb).unique ⟨hw,rw'⟩ ⟨hy,q⟩ ▸ wl

include A U lh in
lemma atLevel (C : Context D P) {K : M} (tk : Core.transSet E K) (ik : injectsInto E K k)
    (ip : injectsInto E p k) (ph : incl E p h) (kh : E k h) (Kh : incl E K h)
    (th : Core.transSet E h) (ch : ClosedUnder E k h)
    (mh : ∀ hn : Nonempty (Part E h), @modelsMinus (Part E h) (ed E h) hn)
    (hs : ∀ f, E f s ↔ Short E k k f) (bs : injectsInto E s k) :
    CodedResult E D P k K p h := by
  obtain ⟨e,he,ee,_⟩ := setSatGuard E A.z o A.ho D P C.Lw C.R h (fun n => n k kh)
  obtain ⟨z,hz⟩ := two A.z k k
  have zh := pairSub kh kh hz
  obtain ⟨a,ia,ah,pa,Ka⟩ := merge A ip ik ph Kh
  obtain ⟨b,ib,bh,ab,kb⟩ := merge A ia (b := k) (inclusionInjection A.z fun _ => id)
    ah (th _ kh)
  obtain ⟨d,id',dh,bd,zd⟩ := merge A ib
    (smallInj A.z A.hk.1 (HProof.pairSmall A hz)) bh zh
  obtain ⟨G,hg,serve⟩ := server U lh C e
  obtain ⟨X,dx,ix,el,cl,cg⟩ := build A hg C he id' dh ch hs bs
  have kx := dx k (zd k ((hz k).mpr (.inl rfl)))
  have kX : incl E k X := fun x w => dx x (bd x (kb x w))
  have KX : incl E K X := fun x w => dx x (bd x (ab x (Ka x w)))
  have pX : incl E p X := fun x w => dx x (bd x (ab x (pa x w)))
  have cx := Arithmetic.squeezeCard A.z A.hk ix (inclusionInjection A.z kX)
  let _ : Nonempty (Part E X) := ⟨⟨k,kx⟩⟩
  let _ : Nonempty (Part E h) := ⟨⟨k,kh⟩⟩
  have mx := elemMinus C el ee (mh inferInstance)
  obtain ⟨r,B,c,er,iso,eqn⟩ := collapse A.z mx el ee
  have fx := fixed A.z iso.1 eqn A.hk.1.1 kX
  have fK := fixed A.z iso.1 eqn tk KX
  have ran := iso.2.2.2.2.1
  have fixk : graphValue E c k k := by
    obtain ⟨y,hy⟩ := (iso.1.1.1 k).mp kx
    have yk : y = k := by
      apply extSet A.z
      intro x
      rw [eqn _ _ hy]
      constructor
      · rintro ⟨t,tx,ht,v⟩
        exact (iso.1.1.2 _ tx).unique (fx t ht) v ▸ ht
      · exact fun w => ⟨x,kX x w,w,fx x w⟩
    exact yk ▸ hy
  have kB : incl E k B := fun x hx => (ran x).mpr ⟨x,fx x hx⟩
  have xb : sameSize E X B := ⟨c,iso.1,ran,iso.2.2.2.2.2.1⟩
  have cb := Arithmetic.squeezeCard A.z A.hk
    (injectionTrans A.z (sizeInjections A.z xb).2 ix) (inclusionInjection A.z kB)
  exact ⟨e,X,r,B,c,he,ee,el,cx,pX,KX,kx,kX,cl,er,iso,cb,fixk,fx,fK,
    collapseClosed A.z A.ac iso eqn (pairClosed C el ee th mx) A.hk.1 fx cl,
    (ran k).mpr ⟨k,fixk⟩,kB,fun x hx => (ran x).mpr ⟨x,fK x hx⟩,
    schemesCollapse A U lh C el ee (pairClosed C el ee th mx) cl kX iso er
      ((ran k).mpr ⟨k,fixk⟩) hg serve cg,
    fun _ => isoMinus iso er mx⟩

lemma levelClosed (U : HProof.Data E t o) (lh : ∀ x, E x h ↔ HProof.good E t x)
    (kt : E k t) : ClosedUnder E k h := by
  rintro f ⟨i,hi,hf⟩
  have it := U.hk.1.1 _ kt _ hi
  have si := byInj U.z U.ac U.hk.1 it (a := i) (inclusionInjection U.z fun _ => id)
  apply HProof.close U lh (HProof.graphSmall U hf.1 si)
  intro z hz
  obtain ⟨j,hj,x,q⟩ := hf.1.2 z hz
  have xh := hf.2 j x ⟨z,hz,q⟩
  have ih := (lh i).mpr (HProof.covered U (ordMember U.hk.1 it).1 (fun _ => id) si)
  have jh := HProof.tr U lh _ ih _ hj
  obtain ⟨u,hu,v,hv,w⟩ := q
  exact HProof.pairIn U lh (HProof.pairIn U lh jh jh hu) (HProof.pairIn U lh jh xh hv) w

lemma above (H : modelsZF E) (ac : satisfies E choiceAx default)
    (oa : isOrdSet E a) (ob : isOrdSet E b) :
    ∃ t, E a t ∧ E b t ∧ isInitial E t ∧ isCofinality E t t := by
  rcases (ordinalComparison E H a b oa ob).1 with l|rfl|l
  · obtain ⟨t,ht,it,_,rt⟩ := regularAbove E H ac b ob
    exact ⟨t,it.1.1 _ ht _ l,ht,it,rt⟩
  · obtain ⟨t,ht,it,_,rt⟩ := regularAbove E H ac a oa
    exact ⟨t,ht,ht,it,rt⟩
  · obtain ⟨t,ht,it,_,rt⟩ := regularAbove E H ac a oa
    exact ⟨t,ht,it.1.1 _ ht _ l,it,rt⟩

end ClosedProof

theorem closedHullCoded : Specs.JointFoundations.FND02.closedHullCoded_type.{w} := by
  intro M _ E H ac α v i h o ho D P L R n q u r hh K hK p ip
  have C : Context D P := ⟨H,ho,L,R⟩
  have tk := (hh.2.2.2.1 _ _ hK).1
  have ck := ((rankSizes E H ac v i h q u r hh).2 K hK).2
  obtain ⟨s,hs,cs⟩ := shortPower E H ac v i h
  let k := v i
  simp only [Core.stronglyInaccessible,Core.uncountableRegular,sat_inf,Core.bex,sat_ex,
    memClause,Option.elim] at h
  obtain ⟨inf,reg⟩ := (cofinalRealize E v i i).2.2.mp h.1.1
  obtain ⟨hk,_⟩ := (sizeRealize E v i i).2.2.2.mp inf
  obtain ⟨w,hw,ww⟩ := h.1.2
  have wo : w = o := (omegaSpec C (fun j : Option α => j.elim w v) none).mp ww
  have ok : E o k := wo ▸ hw
  have A : HProof.Data E k o := ⟨H,ac,hk,ho,ok,reg⟩
  obtain ⟨d,hd,_⟩ := closureExists E H p
  obtain ⟨l,⟨cl,_⟩,_⟩ := cardinalExists E H ac d
  obtain ⟨b,kb,lb,ib,_⟩ := above H ac hk.1 cl.1
  refine ⟨b,ib.1,kb,fun a oa => above H ac oa ib.1,?_⟩
  intro t bt it rt
  have kt := it.1.1 _ bt _ kb
  have U : HProof.Data E t o := ⟨H,ac,it,ho,it.1.1 _ kt _ ok,rt⟩
  obtain ⟨m,lm⟩ := HProof.level U
  have ph := (lm p).mpr ⟨d,hd,l,cl,it.1.1 _ bt _ lb⟩
  have sk := byInj H ac it.1 kt (a := k) (inclusionInjection H fun _ => id)
  have kh := (lm k).mpr (HProof.covered U hk.1.1 (fun _ => id) sk)
  have Kh := (lm K).mpr (HProof.covered U tk (fun _ => id) ⟨k,ck,kt⟩)
  have tr := HProof.tr U lm
  refine ⟨m,fun s j z e => HProof.levelReal U lm s j z e,?_⟩
  exact atLevel A U lm C tk (sizeInjections H ck.2.1).1 ip (tr _ ph) kh (tr _ Kh) tr
    (levelClosed U lm kt) (fun _ => HProof.model U lm (tr _ kh _ ok)) hs
    (sizeInjections H cs.2.1).1

theorem closedHull : Specs.JointFoundations.FND02.closedHull_type.{w} := by
  intro M _ E H ac α v i h o ho D P L R n q u r hh K hK p ip
  obtain ⟨b,ob,kb,above,levels⟩ := closedHullCoded E H ac v i h o ho D P L R q u r hh K hK p ip
  refine ⟨b,ob,kb,above,?_⟩
  intro t bt it rt
  obtain ⟨m,lm,e,X,r',B,c,he,ee,el,cx,pX,KX,kx,kX,cl,er,iso,cb,fixk,fx,fK,
    bc,kb',kB,KB,_,mb⟩ := levels t bt it rt
  exact ⟨m,lm,e,X,r',B,c,he,ee,el,cx,pX,KX,kx,kX,cl,er,iso,cb,fixk,fx,fK,
    bc,kb',kB,KB,mb⟩

end JointFoundations.FND02

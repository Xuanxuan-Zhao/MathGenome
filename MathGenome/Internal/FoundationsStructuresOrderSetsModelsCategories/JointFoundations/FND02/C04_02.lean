import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ChoicePrinciples
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realGraph realEval voidEq nextEq closeNext restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o X R a : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

private theorem realPair {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.pair x y z) s ↔
    kuratowski E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).1

private def SerialOn (E : M → M → Prop) (X R : M) :=
  (∀ z, E z R → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y z) ∧
  ∀ x, E x X → ∃ y, E y X ∧ graphValue E R x y

private def Path (E : M → M → Prop) (o X R a : M) :=
  ∃ f, graphOn E f o ∧ (∃ z, E z o ∧ voidSet E z ∧ graphValue E f z a) ∧
    ∀ n, E n o → ∃ m, E m o ∧ nextSet E n m ∧
      ∃ x, E x X ∧ ∃ y, E y X ∧ graphValue E f n x ∧ graphValue E f m y ∧ graphValue E R x y

private theorem dcReal :
    satisfies E Core.dependentChoiceAx default ↔
    ∀ o, leastInductive E o → ∀ X R, ((∃ x, E x X) ∧ SerialOn E X R) →
      ∀ a, E a X → Path E o X R a := by
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.dependentChoiceAx, Choice.leastInductive, Choice.inductiveSet,
    Choice.serial, Core.relationOn, Choice.pathFrom, Choice.steps, Core.subset, Core.ball, Core.bex,
    Core.empty, Core.successor, univClause, existClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_sup, Formula.realize_iff, realGraph, realEval, realPair,
    memReal, eqReal, Option.elim, not_forall, Classical.not_not, leastInductive, inductiveSet,
    incl, SerialOn, Path, voidSet, nextSet, and_assoc]

private theorem ccReal :
    satisfies E Core.countableChoiceAx default ↔
    ∀ o, leastInductive E o → ∀ A,
      (graphOn E A o ∧ ∀ i, E i o → ∀ y, graphValue E A i y → ∃ x, E x y) →
      ∃ f, graphOn E f o ∧ ∀ i, E i o → ∀ y, graphValue E A i y →
        ∃ x, E x y ∧ graphValue E f i x := by
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.countableChoiceAx, Choice.leastInductive, Choice.inductiveSet,
    Choice.choiceAt, Core.subset, Core.ball, Core.bex, Core.empty, Core.successor, univClause,
    existClause, Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, realGraph, realEval, memReal, eqReal, Option.elim, not_forall,
    Classical.not_not, leastInductive, inductiveSet, incl, voidSet, nextSet]

private theorem graphOf (H : modelsZF E) (d : M) (P : M → M → Prop)
    {k : ℕ} (p : Form (Option (Option (Fin k)))) (v : Fin k → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ P x y)
    (tot : ∀ x, E x d → ∃! y, P x y) :
    ∃ f, graphOn E f d ∧ ∀ x y, graphValue E f x y ↔ E x d ∧ P x y := by
  obtain ⟨f,h,_⟩ := exactGraph E H p v d (by simp only [spec]; exact tot)
  simp only [spec] at h
  exact ⟨f,h⟩

private theorem selectNext (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (h : SerialOn E X R) :
    ∃ g, graphOn E g X ∧ ∀ x y, graphValue E g x y → E y X ∧ graphValue E R x y := by
  let P := fun x b => ∀ y, E y b ↔ E y X ∧ graphValue E R x y
  let p : Form (Option (Option (Fin 2))) :=
    univ ((mem v0 v1).iff (mem v0 (some (some (some 0))) ⊓
      eval (some (some (some 1))) v2 v0))
  let v : Fin 2 → M := fun j => if j = 0 then X else R
  have spec (x b : M) : instanceRel E p v x b ↔ P x b := by
    let _ := Core.interpret E
    simp only [instanceRel,p,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal, realEval, Option.elim]
    exact Iff.rfl
  have total (x : M) (_ : E x X) : ∃! b, P x b := by
    obtain ⟨b,hb⟩ := cut H X (fun y => graphValue E R x y) (k := 2)
      (eval (some 0) (some 1) v0) (fun j => if j = 0 then R else x)
      (fun y => by
        let _ := Core.interpret E
        simp only [Core.satisfies, realEval]
        exact Iff.rfl)
    exact ⟨b,hb,fun c hc => extSet H fun y => (hc y).trans (hb y).symm⟩
  obtain ⟨A,hA,e⟩ := graphOf H X P p v spec total
  obtain ⟨g,hg,k⟩ := (choiceSemantics E).mp ac X A ⟨hA,by
    intro x hx b hb
    obtain ⟨y,hy⟩ := h.2 x hx
    exact ⟨y,(((e x b).mp hb).2 y).mpr hy⟩⟩
  refine ⟨g,hg,?_⟩
  intro x y hy
  have hx := (hg.1.1 x).mpr ⟨y,hy⟩
  obtain ⟨b,hb⟩ := (hA.1.1 x).mp hx
  obtain ⟨t,ht,gt⟩ := k x hx b hb
  rw [(hg.1.2 x hx).unique hy gt]
  exact (((e x b).mp hb).2 t).mp ht

-- Read the last entry of a nonempty history. The fallback makes the
-- functional total even for histories taking values outside X.
private def transition : Form (Option (Option (Fin 3))) :=
  exist (domain v2 v0 ⊓ exist (successor v0 v1 ⊓ exist
    (eval v4 v1 v0 ⊓ (eval (some (some (some (some (some 0))))) v0 v3 ⊔
      ((mem v0 (some (some (some (some (some 1)))))).not ⊓
        Core.eq v3 (some (some (some (some (some 2))))))))))

private def params (g X a : M) (j : Fin 3) := if j = 0 then g else if j = 1 then X else a

private theorem transitionReal {g r i y : M} (hr : graphOn E r i) (H : modelsZF E) :
    instanceRel E transition (params g X a) r y ↔
    ∃ j, nextSet E j i ∧ ∃ x, graphValue E r j x ∧
      (graphValue E g x y ∨ (¬ E x X ∧ y = a)) := by
  let _ := Core.interpret E
  simp only [instanceRel,Core.satisfies,transition,Core.domain,Core.successor,existClause,
    univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,Formula.realize_not,
    memReal,eqReal,realEval,Option.elim]
  constructor
  · rintro ⟨d,hd,k⟩
    have e : d = i := extSet H fun t => (hd t).trans (hr.1.1 t).symm
    subst d
    exact k
  · exact fun k => ⟨i,hr.1.1,k⟩

private theorem predEq (H : modelsZF E) (ho : leastInductive E o) {n j i : M}
    (hn : E n o) (h : nextSet E n i) (k : nextSet E j i) : j = n := by
  have facts := (omegaOrder E H o ho).2 n hn
  rcases (h j).mp ((k j).mpr (.inr rfl)) with u | u
  · rcases (k n).mp ((h n).mpr (.inr rfl)) with v | v
    · exact (facts.2.1 (facts.1 j u n v)).elim
    · exact v.symm
  · exact u

theorem acImpliesDC : Specs.JointFoundations.FND02.acImpliesDC_type.{w} := by
  intro M _ E H ac
  apply dcReal.mpr
  rintro o ho X R ⟨_,h⟩ a ha
  obtain ⟨g,hg,good⟩ := selectNext H ac h
  have ord := omegaOrder E H o ho
  have total (i : M) (hi : E i o) (ne : ¬ voidSet E i) (r : M) (hr : graphOn E r i) :
      ∃! y, instanceRel E transition (params g X a) r y := by
    obtain ⟨n,hn,ns⟩ := ((ord.2 i hi).2.2.1).resolve_left ne
    have ni := (ns n).mpr (.inr rfl)
    obtain ⟨x,hx,ux⟩ := hr.1.2 n ni
    have unique : ∃! y, graphValue E g x y ∨ (¬ E x X ∧ y = a) := by
      by_cases u : E x X
      · simpa only [u,not_true_eq_false,false_and,or_false] using hg.1.2 x u
      · refine ⟨a,.inr ⟨u,rfl⟩,?_⟩
        rintro y (v|v)
        · exact (u ((hg.1.1 x).mpr ⟨y,v⟩)).elim
        · exact v.2
    obtain ⟨y,hy,uy⟩ := unique
    refine ⟨y,(transitionReal hr H).mpr ⟨n,ns,x,hx,hy⟩,?_⟩
    intro z hz
    obtain ⟨j,k,b,hb,t⟩ := (transitionReal hr H).mp hz
    obtain rfl := predEq H ho hn ns k
    obtain rfl := ux b hb
    exact uy z t
  obtain ⟨f,hf,_⟩ := (omegaRecursion E H o ho transition (params g X a) a total).2.1
  have inside (i : M) (hi : E i o) : ∃ x, E x X ∧ graphValue E f i x := by
    obtain ⟨x,hx,r,hr,k⟩ := hf.2 i hi
    refine ⟨x,?_,hx⟩
    rcases k with ⟨_,rfl⟩ | ⟨_,k⟩
    · exact ha
    obtain ⟨_,_,_,_,u|⟨_,u⟩⟩ := (transitionReal (restrOn H hf.1 (ord.1 i hi) hr) H).mp k
    · exact (good _ _ u).1
    · rwa [u]
  refine ⟨f,hf.1,?_,?_⟩
  · obtain ⟨z,hz,vz⟩ := ho.1.1
    obtain ⟨y,hy,r,_,k⟩ := hf.2 z hz
    rw [(k.resolve_right fun u => u.1 vz).2] at hy
    exact ⟨z,hz,vz,hy⟩
  intro n hn
  obtain ⟨m,hm,s⟩ := ho.1.2 n hn
  obtain ⟨x,hx,fx⟩ := inside n hn
  obtain ⟨y,fy,r,hr,k⟩ := hf.2 m hm
  have nm := (s n).mpr (.inr rfl)
  have t := (k.resolve_left fun u => u.1 n nm).2
  obtain ⟨j,hj,b,hb,l⟩ := (transitionReal (restrOn H hf.1 (ord.1 m hm) hr) H).mp t
  rw [predEq H ho hn s hj] at hb
  obtain ⟨z,hz,p⟩ := hb
  have fb : graphValue E f n b := ⟨z,((hr z).mp hz).1,p⟩
  rw [(hf.1.1.2 n hn).unique fb fx] at l
  obtain ⟨hy,xy⟩ := good x y (l.resolve_right fun u => u.1 hx)
  exact ⟨m,hm,s,x,hx,y,hy,fx,fy,xy⟩

private theorem relationOf (H : modelsZF E) (d b : M) (P : M → M → Prop)
    {k : ℕ} (p : Form (Option (Option (Fin k)))) (v : Fin k → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ P x y) :
    ∃ R, (∀ z, E z R → ∃ x, E x d ∧ ∃ y, E y b ∧ kuratowski E x y z) ∧
      ∀ x y, graphValue E R x y ↔ E x d ∧ E y b ∧ P x y := by
  obtain ⟨D,hD,_⟩ := existsProduct E H d b
  let q : Form (Option (Fin k)) :=
    exist (exist (pair v1 v0 v2 ⊓ Core.applyReplacement p v1 v0
      (fun j => some (some (some j)))))
  have qs (z : M) : satisfies E q (fun i => i.elim z v) ↔
      ∃ x y, kuratowski E x y z ∧ P x y := by
    let _ := Core.interpret E
    simp only [q,Core.satisfies,existClause,Formula.realize_inf,realPair,Option.elim,
      Core.applyReplacement, Formula.realize_relabel]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    apply and_congr_right'
    refine Iff.trans ?_ (spec x y)
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    rcases j with (_|_|j) <;> rfl
  obtain ⟨R,hR⟩ := cut H D _ q v qs
  refine ⟨R,fun z hz => (hD z).mp ((hR z).mp hz).1,?_⟩
  intro x y
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨hd,u,t,hq,ht⟩ := (hR z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hq).mp rfl
    obtain ⟨c,hc,e,he,hr⟩ := (hD z).mp hd
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hr).mp rfl
    exact ⟨hc,he,ht⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨z,hz,_⟩ := pairExists E H x y
    exact ⟨z,(hR z).mpr ⟨(hD z).mpr ⟨x,hx,y,hy,hz⟩,x,y,hz,h⟩,hz⟩

private def FirstCoord (E : M → M → Prop) (p i : M) := ∃ y, kuratowski E i y p
private def firstF {α : Type} (p i : α) := exist (pair (some i) v0 (some p))
private def Advance (E : M → M → Prop) (p q : M) :=
  ∃ i j, FirstCoord E p i ∧ FirstCoord E q j ∧ nextSet E i j

private theorem advanceRelation (H : modelsZF E) (X : M) :
    ∃ R, (∀ z, E z R → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y z) ∧
      ∀ x y, graphValue E R x y ↔ E x X ∧ E y X ∧ Advance E x y := by
  apply relationOf H X X _ (k := 0)
    (exist (exist (firstF v3 v1 ⊓ (firstF v2 v0 ⊓ successor v1 v0)))) Fin.elim0
  intro x y
  let _ := Core.interpret E
  simp only [instanceRel,Core.satisfies,firstF,Core.successor,existClause,univClause,
    Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,realPair,memReal,eqReal,
    Option.elim,Advance,FirstCoord,nextSet]

private theorem coordUnique (H : modelsZF E) {p i j : M}
    (h : FirstCoord E p i) (k : FirstCoord E p j) : i = j := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ((pairEquality E H _ _ _ _ _ _ hx hy).mp rfl).1

private theorem indexedPath (H : modelsZF E) (ho : leastInductive E o)
    (adv : ∀ x y, graphValue E R x y → Advance E x y)
    (path : Path E o X R a) {z : M} (vz : voidSet E z) (start : FirstCoord E a z) :
    ∃ f, graphOn E f o ∧ ∀ n, E n o →
      ∃ p, graphValue E f n p ∧ E p X ∧ FirstCoord E p n := by
  obtain ⟨f,hf,⟨u,_,vu,fu⟩,step⟩ := path
  rw [voidEq H vu vz] at fu
  have spec (n : M) : satisfies E
      (exist (eval (some (some 0)) v1 v0 ⊓ firstF v0 v1) : Form (Option (Fin 1)))
      (fun i => i.elim n (fun _ => f)) ↔ ∃ p, graphValue E f n p ∧ FirstCoord E p n := by
    let _ := Core.interpret E
    simp only [Core.satisfies,firstF,existClause,Formula.realize_inf,realEval,realPair,
      Option.elim,FirstCoord]
  have idx : ∀ n, E n o → ∃ p, graphValue E f n p ∧ FirstCoord E p n := by
    refine indBy H ho _ _ _ spec ?_ ?_
    · intro t vt
      rw [voidEq H vt vz]
      exact ⟨a,fu,start⟩
    rintro n m hn s ⟨p,fp,hp⟩
    obtain ⟨l,_,sl,x,_,y,_,fx,fy,xy⟩ := step n hn
    rw [nextEq H s sl]
    rw [(hf.1.2 n hn).unique fx fp] at xy
    obtain ⟨i,j,hi,hj,k⟩ := adv _ _ xy
    rw [coordUnique H hi hp] at k
    rw [← nextEq H sl k] at hj
    exact ⟨y,fy,hj⟩
  refine ⟨f,hf,?_⟩
  intro n hn
  obtain ⟨p,fp,hp⟩ := idx n hn
  obtain ⟨_,_,_,x,hx,_,_,fx,_⟩ := step n hn
  rw [(hf.1.2 n hn).unique fx fp] at hx
  exact ⟨p,fp,hx,hp⟩

-- Each state is a pair (n,y) with y in A(n). The transition increments
-- the index and allows every valid choice at the next index.
theorem dcImpliesCountableChoice :
    Specs.JointFoundations.FND02.dcImpliesCountableChoice_type.{w} := by
  intro M _ E H dc
  apply ccReal.mpr
  rintro o ho A ⟨hA,nonempty⟩
  obtain ⟨B,hB,_⟩ := existsRange E H A
  obtain ⟨U,hU⟩ := unionSet H B
  let P := fun i y => ∃ b, graphValue E A i b ∧ E y b
  have ps (i y : M) : instanceRel E
      (exist (eval (some (some (some 0))) v2 v0 ⊓ mem v1 v0) :
        Form (Option (Option (Fin 1)))) (fun _ => A) i y ↔ P i y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,memReal,
      Option.elim,P]
  obtain ⟨X,hX,val⟩ := relationOf H o U P _ _ ps
  have state (n : M) (hn : E n o) : ∃ p, E p X ∧ FirstCoord E p n := by
    obtain ⟨b,hb⟩ := (hA.1.1 n).mp hn
    obtain ⟨y,hy⟩ := nonempty n hn b hb
    have yu := (hU y).mpr ⟨b,(hB b).mpr ⟨n,hb⟩,hy⟩
    obtain ⟨p,hp,k⟩ := (val n y).mpr ⟨hn,yu,b,hb,hy⟩
    exact ⟨p,hp,y,k⟩
  obtain ⟨R,hR,rv⟩ := advanceRelation H X
  have serial : SerialOn E X R := by
    refine ⟨hR,?_⟩
    intro p hp
    obtain ⟨i,hi,y,_,k⟩ := hX p hp
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    obtain ⟨q,hq,l⟩ := state j hj
    exact ⟨q,hq,(rv p q).mpr ⟨hp,hq,i,j,⟨y,k⟩,l,s⟩⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨a,ha,start⟩ := state z hz
  have path := dcReal.mp dc o ho X R ⟨⟨a,ha⟩,serial⟩ a ha
  obtain ⟨f,hf,idx⟩ := indexedPath H ho (fun x y h => ((rv x y).mp h).2.2) path vz start
  let Q := fun i y => ∃ p, graphValue E f i p ∧ kuratowski E i y p
  have qs (i y : M) : instanceRel E
      (exist (eval (some (some (some 0))) v2 v0 ⊓ pair v2 v1 v0) :
        Form (Option (Option (Fin 1)))) (fun _ => f) i y ↔ Q i y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,realPair,
      Option.elim,Q]
  have total (i : M) (hi : E i o) : ∃! y, Q i y := by
    obtain ⟨p,fp,_,y,k⟩ := idx i hi
    refine ⟨y,⟨p,fp,k⟩,?_⟩
    rintro t ⟨q,fq,l⟩
    exact ((pairEquality E H _ _ _ _ _ _ l k).mp ((hf.1.2 i hi).unique fq fp)).2
  obtain ⟨g,hg,gv⟩ := graphOf H o Q _ _ qs total
  refine ⟨g,hg,?_⟩
  intro i hi b hb
  obtain ⟨p,fp,hp,y,k⟩ := idx i hi
  obtain ⟨c,hc,hy⟩ := ((val i y).mp ⟨p,hp,k⟩).2.2
  rw [(hA.1.2 i hi).unique hc hb] at hy
  exact ⟨y,hy,(gv i y).mpr ⟨hi,p,fp,k⟩⟩

end JointFoundations.FND02

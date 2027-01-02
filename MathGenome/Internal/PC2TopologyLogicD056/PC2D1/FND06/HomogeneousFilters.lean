import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HomogeneousFilters
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02
namespace PC2D1.FND06.HomogeneousFilters
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega Homogeneity
open private extSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph restrOn restrOfSub voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private ultra make indexImage mapEval subsetImage from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Seed
universe u
variable {A : Type u} [Nonempty A] {E : A → A → Prop}
variable {ω X γ T η e f : A} {M : A → Set A} {j : A → A → A → A}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s4" x:max => some (some (some (some x)))

private theorem pairReal {α : Type} (x y z : α) (s : α → A) :
    @Formula.Realize L A (Core.interpret E) α (Core.pair x y z) s ↔
    kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1

local macro "decode" : tactic => `(tactic|
  simp only [Core.instanceRel, Core.satisfies, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    memReal, eqReal, realEval, realGraph, pairReal, Option.elim, Function.comp_apply])

private theorem fromUniv {S : Set A} {g : A → A} (h : embedding E Set.univ S g) :
    ∃ J : A → S, (∀ x, (J x).val = g x) ∧ ∀ {n} (p : TupleForm n), Core.elementaryInstance E S J p := by
  obtain ⟨hg,h⟩ := h
  refine ⟨fun x => ⟨g x,hg x trivial⟩,fun _ => rfl,?_⟩
  intro n p v
  let U := (Set.univ : Set A)
  let _ := Core.interpret E
  let _ := Core.interpret (fun x y : U => E x.val y.val)
  let i : L.Equiv A U := {
    toEquiv := (Equiv.Set.univ A).symm
    map_fun' := by intro n r; exact nomatch r
    map_rel' := by intros; rfl }
  exact (StrongHomClass.realize_formula i p (v := v)).symm.trans (h p (fun k => ⟨v k,trivial⟩))

open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

private theorem fixedComplete (H : modelsZF E) {S : Set A} {J : A → S}
    (h : Core.classEmbedding E S J) (o : isOrdSet E η)
    (fix : ∀ i, E i η → (J i).val = i) {I a U : A} (ha : E a (J I).val)
    (hu : ∀ B, E B U ↔ Core.boolSubset E B I ∧ E a (J B).val) :
    Core.kappaComplete E η I U := by
  intro D sub small
  obtain ⟨m,hm,card⟩ := small
  have c : isCardOf E D m :=
    (sizeRealize E (fun b : Bool => if b then m else D) false true).2.1.mp card
  obtain ⟨g,hg,ran,inj⟩ := c.2.1
  have indexes : ∀ d, E d D → ∃ i, E i m ∧ ∀ b, Core.graphValue E g b i → b = d := by
    intro d hd
    obtain ⟨i,hi⟩ := (hg.1.1 d).mp hd
    exact ⟨i,(ran i).mpr ⟨d,hi⟩,fun b hb => inj b d i hb hi⟩
  obtain ⟨B,hB⟩ := cut H I (fun x => ∀ d, E d D → E x d) (k := 1)
    (Core.ball (s1 0) (Core.mem v1 v0)) (fun _ => D) (by intro; decode)
  have image := h.2.2 (Core.univ ((Core.mem v0 (s1 (0 : Fin 3))).iff
    (Core.mem v0 (s1 1) ⊓ Core.ball (s1 2) (Core.mem v1 v0)))) ![B,I,D]
  simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iff, memReal, Option.elim, Function.comp_apply] at image
  let z : S := ⟨a,h.1 ha (J I).property⟩
  refine ⟨B,(hu B).mpr ⟨fun x hx => ((hB x).mp hx).1,
    (image.mp hB z).mpr ⟨ha,?_⟩⟩,hB⟩
  intro x hx
  obtain ⟨i,hi,unique⟩ := indexImage h D m g indexes x hx
  rw [fix m hm] at hi
  have eq : J i.val = i := Subtype.ext (fix _ (o.1 _ hm _ hi))
  obtain ⟨d,hd⟩ := (ran i.val).mp hi
  have ed := mapEval h g d i.val hd
  rw [eq] at ed
  rw [← unique (J d) ed]
  exact ((hu d).mp (sub d ((hg.1.1 d).mpr ⟨_,hd⟩))).2

private def lookup {α : Type} (G e s x y : α) : Form α :=
  Core.exist (Core.exist (Core.pair (s2 e) (s2 s) v1 ⊓
    (Core.pair v1 (s2 x) v0 ⊓ Core.eval (s2 G) v0 (s2 y))))

private theorem lookupReal {α : Type} (G e s x y : α) (v : α → A) :
    @Formula.Realize L A (Core.interpret E) α (lookup G e s x y) v ↔
    ∃ st k, kuratowski E (v e) (v s) st ∧ kuratowski E st (v x) k ∧
      Core.graphValue E (v G) k (v y) := by
  unfold lookup
  decode

private def reads (E : A → A → Prop) (G e s x y : A) :=
  ∃ st k, kuratowski E e s st ∧ kuratowski E st x k ∧ Core.graphValue E G k y

private theorem table (H : modelsZF E) (R : restrictions E ω X M j) (he : voidSet E e)
    (we : word E ω X e) (me : M e = Set.univ) (b : A) :
    ∃ G, ∀ s, word E ω X s → ∀ x, E x b → ∀ y, reads E G e s x y ↔ y = j e s x := by
  obtain ⟨G,hG⟩ := R b
  refine ⟨G,?_⟩
  intro s hs x hx y
  constructor
  · rintro ⟨st,k,p,q,r,hr,t⟩
    obtain ⟨u,v,a,l,m,_,_,_,_,_,p',q',t'⟩ := (hG r).mp hr
    obtain ⟨rfl,ey⟩ := (pairEquality E H _ _ _ _ _ _ t t').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ q q').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ p p').mp rfl
    exact ey
  · rintro rfl
    obtain ⟨st,p,_⟩ := pairExists E H e s
    obtain ⟨k,q,_⟩ := pairExists E H st x
    obtain ⟨r,t,_⟩ := pairExists E H k (j e s x)
    exact ⟨st,k,p,q,r,(hG r).mpr ⟨e,s,x,st,k,we,hs,fun z hz => (he z hz).elim,
      hx,by rw [me]; trivial,p,q,t⟩,t⟩

private theorem rootMap (H : modelsZF E) (R : restrictions E ω X M j) (he : voidSet E e)
    (we : word E ω X e) (me : M e = Set.univ) {s : A} (hs : word E ω X s)
    (tr : Core.transitiveClass E (M s)) (emb : embedding E (M e) (M s) (j e s)) :
    ∃ J : A → M s, (∀ x, (J x).val = j e s x) ∧ Core.classEmbedding E (M s) J := by
  rw [me] at emb
  obtain ⟨J,eq,el⟩ := fromUniv emb
  refine ⟨J,eq,fun {_ _} => tr _ _,?_,el⟩
  intro b
  obtain ⟨G,hG⟩ := table H R he we me b
  let p := lookup (s2 (0 : Fin 3)) (s2 1) (s2 2) v1 v0
  have r (x : A) (hx : E x b) (y : A) :
      Core.instanceRel E p ![G,e,s] x y ↔ y = j e s x := by
    simp only [Core.instanceRel,Core.satisfies,p,lookupReal,Option.elim]
    exact hG s hs x hx y
  obtain ⟨g,⟨hg,ev⟩,_⟩ := exactGraph E H p ![G,e,s] b (by
    intro x hx
    exact ⟨_,(r x hx _).mpr rfl,fun y hy => (r x hx y).mp hy⟩)
  refine ⟨g,?_,?_⟩
  · decode
    exact hg
  · intro x hx
    decode
    exact (ev x _).mpr ⟨hx,(r x hx _).mpr (eq x)⟩

private theorem emptyWord (H : modelsZF E) (ho : leastInductive E ω) (he : voidSet E e) :
    word E ω X e := by
  obtain ⟨z,hz,h⟩ := ho.1.1
  obtain rfl := voidEq H h he
  have no (x y : A) : ¬ Core.graphValue E z x y := fun ⟨p,hp,_⟩ => h p hp
  exact ⟨z,hz,⟨⟨fun x => ⟨fun hx => (h x hx).elim,fun ⟨y,hy⟩ => (no x y hy).elim⟩,
    fun x hx => (h x hx).elim⟩,fun x hx => (h x hx).elim⟩,fun x y hy => (no x y hy).elim⟩

private def large (E : A → A → Prop) (γ n a : A) (J : A → A) (U : A) :=
  ∀ B, E B U ↔ (∀ t, E t B → finiteSeq E γ n t) ∧ E a (J B)

private def familyFormula {α : Type} (G e f W s U : α) : Form α :=
  Core.exist (Core.exist (Core.functionGraph (s2 s) v1 ⊓ (Core.eval (s2 f) (s2 s) v0 ⊓
    Core.univ ((Core.mem v0 (s3 U)).iff
      ((Core.mem v0 (s3 W) ⊓ Core.ball v0 (Core.functionGraph v0 v3)) ⊓
       Core.exist (lookup (s4 G) (s4 e) (s4 s) v1 v0 ⊓ Core.mem v2 v0))))))

private theorem assemble (H : modelsZF E) (ho : leastInductive E ω)
    (R : restrictions E ω X M j) (he : voidSet E e) (me : M e = Set.univ)
    {D : A} (hd : ∀ s, E s D ↔ word E ω X s) (hf : Core.graphOn E f D)
    (ex : ∀ n, E n ω → ∀ s, finiteSeq E X n s → ∀ a, Core.graphValue E f s a →
      ∃ U, large E γ n a (j e s) U) :
    ∃ μ, Core.graphOn E μ D ∧ ∀ n, E n ω → ∀ s, finiteSeq E X n s → ∀ a U,
      Core.graphValue E f s a → Core.graphValue E μ s U → large E γ n a (j e s) U := by
  obtain ⟨Lw,hw,_⟩ := (finiteSequences E H ω ho γ).1
  obtain ⟨W,hW⟩ := power H Lw
  obtain ⟨G,hG⟩ := table H R he (emptyWord H ho he) me W
  let p := familyFormula (s2 (0 : Fin 4)) (s2 1) (s2 2) (s2 3) v1 v0
  let v := ![G,e,f,W]
  have spec (s U : A) : Core.instanceRel E p v s U ↔
      ∃ n a, Core.graphOn E s n ∧ Core.graphValue E f s a ∧
       ∀ B, E B U ↔ (E B W ∧ ∀ t, E t B → Core.graphOn E t n) ∧
        ∃ y, reads E G e s B y ∧ E a y := by
    simp only [Core.instanceRel,Core.satisfies,p,familyFormula,Core.ball,univClause,
      existClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,
      realGraph,realEval,memReal,lookupReal,Option.elim]
    rfl
  have iffU (n : A) (hn : E n ω) (s : A) (hs : finiteSeq E X n s) (a : A)
      (ha : Core.graphValue E f s a) (U : A) :
      Core.instanceRel E p v s U ↔ large E γ n a (j e s) U := by
    have ws : word E ω X s := ⟨n,hn,hs⟩
    have eq (B : A) : ((E B W ∧ ∀ t, E t B → Core.graphOn E t n) ∧
        ∃ y, reads E G e s B y ∧ E a y) ↔
        (∀ t, E t B → finiteSeq E γ n t) ∧ E a (j e s B) := by
      constructor
      · rintro ⟨⟨hb,g⟩,y,r,hy⟩
        rw [(hG s ws B hb y).mp r] at hy
        refine ⟨fun t ht => ⟨g t ht,?_⟩,hy⟩
        obtain ⟨_,_,h⟩ := (hw t).mp ((hW B).mp hb t ht)
        exact h.2
      · rintro ⟨hb,h⟩
        have b := (hW B).mpr fun t ht => (hw t).mpr ⟨n,hn,hb t ht⟩
        exact ⟨⟨b,fun t ht => (hb t ht).1⟩,_,(hG s ws B b _).mpr rfl,h⟩
    rw [spec]
    constructor
    · rintro ⟨m,b,gm,gb,h⟩
      obtain rfl := ((finiteSequences E H ω ho X).2 n hn).2 s hs |>.1 m gm
      obtain rfl := (hf.1.2 s ((hd s).mpr ws)).unique gb ha
      exact fun B => (h B).trans (eq B)
    · exact fun h => ⟨n,a,hs.1,ha,fun B => (h B).trans (eq B).symm⟩
  obtain ⟨μ,⟨g,h⟩,_⟩ := exactGraph E H p v D (by
    intro s hs
    obtain ⟨n,hn,w⟩ := (hd s).mp hs
    obtain ⟨a,ha,_⟩ := hf.1.2 s hs
    obtain ⟨U,u⟩ := ex n hn s w a ha
    have eq := iffU n hn s w a ha
    exact ⟨U,(eq U).mpr u,fun V hv => extSet H fun B =>
      ((eq V).mp hv B).trans (u B).symm⟩)
  exact ⟨μ,g,fun n hn s hs a U ha hu => (iffU n hn s hs a ha U).mp ((h s U).mp hu).2⟩

private theorem cutUnique (H : modelsZF E) {v n k r t : A} (g : Core.graphOn E v n)
    (hr : Homogeneity.cut E v k r) (ht : Homogeneity.cut E v k t) : r = t :=
  (existsRestriction E H v k).unique (restrOfSub H g hr.1 hr.2) (restrOfSub H g ht.1 ht.2)

private theorem transfer {S : Set A} {J : A → S} (h : Core.classEmbedding E S J)
    {P Q B C a b : A} (ha : E a (J P).val) (hb : E b (J Q).val)
    (ab : setIncl E a b)
    (rule : ∀ t, E t P → ∀ v, E v Q → setIncl E t v → (E t B ↔ E v C)) :
    E a (J B).val ↔ E b (J C).val := by
  have tr := h.2.2 (Core.ball (0 : Fin 4) (Core.ball (s1 1)
    ((Core.ball v1 (Core.mem v0 v1)).imp
      ((Core.mem v1 (s2 2)).iff (Core.mem v0 (s2 3)))))) ![P,Q,B,C]
  simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,Formula.realize_iff,
    memReal,Option.elim,Function.comp_apply] at tr
  exact tr.mp rule ⟨a,h.1 ha (J P).property⟩ ha ⟨b,h.1 hb (J Q).property⟩ hb
    (fun z => ab z.val)

omit [Nonempty A] in
private theorem memMap {S R : Set A} {g : A → A} (h : embedding E S R g)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) : E a b ↔ E (g a) (g b) :=
  h.choose_spec (Core.mem (0 : Fin 2) 1) ![⟨a,ha⟩,⟨b,hb⟩]

private theorem project (H : modelsZF E) {S R : Set A} {J : A → S}
    (h : Core.classEmbedding E S J) {i g : A → A} (emb : embedding E R S g)
    (mi : ∀ x, i x ∈ R) (comm : ∀ x, g (i x) = (J x).val)
    {P Q n k U V a b : A} (hp : ∀ t, E t P ↔ finiteSeq E γ k t)
    (hq : ∀ v, E v Q ↔ finiteSeq E γ n v)
    (ma : a ∈ R) (ha : E a (i P)) (hb : E b (J Q).val)
    (ab : setIncl E (g a) b) (u : large E γ k a i U)
    (w : large E γ n b (fun z => (J z).val) V) : pushes E γ k n U V := by
  intro B hB
  have eq (x : A) : E a (i x) ↔ E (g a) (J x).val := by
    rw [memMap emb ma (mi x),comm]
  have lift (C : A) (hc : ∀ v, E v C ↔ finiteSeq E γ n v ∧
      ∃ t, Homogeneity.cut E v k t ∧ E t B) : E B U ↔ E C V := by
    rw [u B,w C,and_iff_right hB,and_iff_right (show ∀ v, E v C → finiteSeq E γ n v
      from fun v hv => ((hc v).mp hv).1),eq]
    apply transfer h ((eq P).mp ha) hb ab
    intro t ht v hv sub
    have l : Homogeneity.cut E v k t := ⟨((hp t).mp ht).1,sub⟩
    have fv := (hq v).mp hv
    refine ⟨fun htB => (hc v).mpr ⟨fv,t,l,htB⟩,?_⟩
    intro hvc
    obtain ⟨r,hr,hb'⟩ := ((hc v).mp hvc).2
    exact cutUnique H fv.1 hr l ▸ hb'
  constructor
  · intro hbu
    obtain ⟨C,hc⟩ := cut H Q (fun v => ∃ t, E t B ∧ setIncl E t v)
      (Core.bex (s1 (0 : Fin 1)) (Core.ball v0 (Core.mem v0 v2))) (fun _ => B)
      (by intro; decode; rfl)
    have spec (v : A) : E v C ↔ finiteSeq E γ n v ∧ ∃ t, Homogeneity.cut E v k t ∧ E t B := by
      rw [hc,hq]
      exact and_congr_right' ⟨fun ⟨t,ht,l⟩ => ⟨t,⟨(hB t ht).1,l⟩,ht⟩,
        fun ⟨t,l,ht⟩ => ⟨t,ht,l.2⟩⟩
    exact ⟨C,(lift C spec).mp hbu,spec⟩
  · rintro ⟨C,hc,spec⟩
    exact (lift C spec).mpr hc

private structure System (E : A → A → Prop) (ω X γ T η : A) (M : A → Set A)
    (j : A → A → A → A) (f e : A) : Prop where
  H : modelsZF E
  ac : Core.satisfies E Core.choiceAx default
  ho : leastInductive E ω
  ord : isOrdSet E η
  small : E ω η
  tab : restrictions E ω X M j
  dom : ∃ D, (∀ s, E s D ↔ word E ω X s) ∧ Core.graphOn E f D
  he : voidSet E e
  me : M e = Set.univ
  stage : ∀ n, E n ω → ∀ s, finiteSeq E X n s →
    Core.transitiveClass E (M s) ∧ (∀ a ∈ M s, j s s a = a) ∧
    ∃ a B, Core.graphValue E f s a ∧ a ∈ M s ∧ sectionAt E γ T n s B ∧ E a (j e s B) ∧
      ∀ t, word E ω X t → setIncl E s t →
        embedding E (M s) (M t) (j s t) ∧
        (∀ α, E α η → α ∈ M s ∧ j s t α = α) ∧
        (∀ b, Core.graphValue E f t b → Homogeneity.cut E b n (j s t a)) ∧
        ∀ r, word E ω X r → setIncl E t r → ∀ y ∈ M s, j t r (j s t y) = j s r y

variable (c : System E ω X γ T η M j f e)
include c
private theorem roots {s : A} (ws : word E ω X s) :
    (∃ J : A → M s, (∀ x, (J x).val = j e s x) ∧ Core.classEmbedding E (M s) J) ∧
    (∀ i, E i η → j e s i = i) ∧
    ∀ t, word E ω X t → setIncl E s t → ∀ y, j s t (j e s y) = j e t y := by
  have we : word E ω X e := emptyWord c.H c.ho c.he
  obtain ⟨k,hk,w⟩ := we
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := c.stage k hk e w
  obtain ⟨h,fix,_,comm⟩ := r s ws (fun z hz => (c.he z hz).elim)
  obtain ⟨n,hn,v⟩ := ws
  exact ⟨rootMap c.H c.tab c.he ⟨k,hk,w⟩ c.me ⟨n,hn,v⟩ (c.stage n hn s v).1 h,
    fun i hi => (fix i hi).2,fun t ht l y => comm t ht l y (by rw [c.me]; trivial)⟩

private theorem stageAt {n s a : A} (hn : E n ω) (hs : finiteSeq E X n s)
    (ha : Core.graphValue E f s a) :
    a ∈ M s ∧ (∃ B, sectionAt E γ T n s B ∧ E a (j e s B)) ∧
    ∀ t, word E ω X t → setIncl E s t →
      embedding E (M s) (M t) (j s t) ∧
      ∀ b, Core.graphValue E f t b → Homogeneity.cut E b n (j s t a) := by
  obtain ⟨D,d,g⟩ := c.dom
  obtain ⟨_,_,b,B,hb,mb,hB,r,l⟩ := c.stage n hn s hs
  obtain rfl := (g.1.2 s ((d s).mpr ⟨n,hn,hs⟩)).unique hb ha
  exact ⟨mb,⟨B,hB,r⟩,fun t ht st => ⟨(l t ht st).1,(l t ht st).2.2.1⟩⟩

private theorem seedIn {n s a P : A} (hn : E n ω) (hs : finiteSeq E X n s)
    (ha : Core.graphValue E f s a) (p : ∀ t, E t P ↔ finiteSeq E γ n t) : E a (j e s P) := by
  obtain ⟨J,eq,h⟩ := (roots c ⟨n,hn,hs⟩).1
  obtain ⟨ma,⟨B,b,r⟩,_⟩ := stageAt c hn hs ha
  rw [← eq] at r ⊢
  exact subsetImage h B P (fun t ht => (p t).mpr ((b t).mp ht).1) ⟨a,ma⟩ r

omit c in
omit [Nonempty A] in
private theorem seedRule {n s a P U : A} (p : ∀ t, E t P ↔ finiteSeq E γ n t) :
    large E γ n a (j e s) U ↔ ∀ B, E B U ↔ Core.boolSubset E B P ∧ E a (j e s B) := by
  unfold large Core.boolSubset
  simp only [p]

private theorem buildFilters :
    ∃ μ, filterData E ω X γ T η μ ∧ ∀ n, E n ω → ∀ s, finiteSeq E X n s →
      ∀ a U, Core.graphValue E f s a → Core.graphValue E μ s U → large E γ n a (j e s) U := by
  obtain ⟨D,d,g⟩ := c.dom
  obtain ⟨μ,m,r⟩ := assemble (γ := γ) c.H c.ho c.tab c.he c.me d g (by
    intro n hn s hs a ha
    obtain ⟨P,p,_⟩ := ((finiteSequences E c.H ω c.ho γ).2 n hn).1
    obtain ⟨J,eq,h⟩ := (roots c ⟨n,hn,hs⟩).1
    obtain ⟨U,u⟩ := make c.H h P a
    simp only [eq] at u
    exact ⟨U,(seedRule p).mpr u⟩)
  refine ⟨μ,⟨⟨D,d,m⟩,?_⟩,r⟩
  intro n hn s hs U hu
  have ws : word E ω X s := ⟨n,hn,hs⟩
  obtain ⟨a,ha,_⟩ := g.1.2 s ((d s).mpr ws)
  obtain ⟨P,p,_⟩ := ((finiteSequences E c.H ω c.ho γ).2 n hn).1
  obtain ⟨⟨J,eq,h⟩,fix,_⟩ := roots c ws
  have l := r n hn s hs a U ha hu
  have aP := seedIn c hn hs ha p
  have z : E a (J P).val := by rw [eq]; exact aP
  have u : ∀ B, E B U ↔ Core.boolSubset E B P ∧ E a (J B).val := by
    simp only [eq]; exact (seedRule p).mp l
  obtain ⟨_,⟨B,b,hb⟩,_⟩ := stageAt c hn hs ha
  refine ⟨⟨P,p,ultra c.H h z u,fixedComplete c.H h c.ord (fun i hi => (eq i).trans (fix i hi)) z u⟩,
    ⟨B,b,(l B).mpr ⟨fun t ht => ((b t).mp ht).1,hb⟩⟩,?_⟩
  intro k hk t ht V hv
  have ko := (omegaOrder E c.H ω c.ho).1 n hn k hk
  have ft : finiteSeq E X k t := ⟨ht.1,fun i y ⟨w,hw,pw⟩ => hs.2 i y ⟨w,ht.2 w hw,pw⟩⟩
  have wt : word E ω X t := ⟨k,ko,ft⟩
  obtain ⟨b',hb',_⟩ := g.1.2 t ((d t).mpr wt)
  obtain ⟨Q,q,_⟩ := ((finiteSequences E c.H ω c.ho γ).2 k ko).1
  obtain ⟨mb,_,step⟩ := stageAt c ko ft hb'
  obtain ⟨emb,coh⟩ := step s ws ht.2
  obtain ⟨⟨I,ei,_⟩,_,comm⟩ := roots c wt
  apply project c.H h emb (fun x => ei x ▸ (I x).property)
    (fun x => (comm s ws ht.2 x).trans (eq x).symm) q p mb (seedIn c ko ft hb' q) z
    (coh a ha).2 (r k ko t ft b' V hb' hv)
  unfold large
  simp only [eq]
  exact l

omit c
open private relationOf graphOf dcReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private indBy noLoop closeNext valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open JointFoundations.FND02.Core.Recursion

private theorem rankByRange (H : modelsZF E) {D R : A} (h : minimalProperty E D R) :
    ∃ F, Core.graphOn E F D ∧ ∀ t, E t D → ∀ v, E v D → Core.graphValue E R v t →
      ∀ a b, Core.graphValue E F t a → Core.graphValue E F v b → E b a := by
  let p : Rule 0 := Core.univ ((Core.mem v0 v1).iff (Core.exist (Core.eval v3 v0 v1)))
  have spec (x g y : A) : ruleValue E p Fin.elim0 x g y ↔ Core.isRange E g y := by
    unfold ruleValue p
    decode
    rfl
  have tot : totalRule E p Fin.elim0 D R := by
    intro x _ d _ g _
    simp only [spec]
    exact existsRange E H g
  obtain ⟨F,⟨_,gf,sol⟩,_⟩ := (setRecursion E H p Fin.elim0 D R h tot).2
  refine ⟨F,gf,?_⟩
  intro t ht v hv edge a b ha hb
  obtain ⟨d,hd,g,hg,y,hy,r⟩ := sol t ht
  obtain rfl := (gf.1.2 t ht).unique hy ha
  obtain ⟨z,hz,pz⟩ := hb
  exact ((spec t g y).mp r b).mpr ⟨v,z,(hg z).mpr ⟨hz,v,(hd v).mpr ⟨hv,edge⟩,b,pz⟩,pz⟩

private def longer (E : A → A → Prop) (v t : A) :=
  setIncl E t v ∧ ∃ k n, Core.graphOn E t k ∧ Core.graphOn E v n ∧ E k n

private def meets (E : A → A → Prop) (Z n t : A) :=
  ∃ B, Core.graphValue E Z n B ∧ E t B

private def good (E : A → A → Prop) (Z n t : A) :=
  Core.graphOn E t n ∧ meets E Z n t ∧
    ∀ i, E i n → ∃ r, meets E Z i r ∧ setIncl E r t

private def meetF {α : Type} (Z n t : α) : Form α :=
  Core.exist (Core.eval (s1 Z) (s1 n) v0 ⊓ Core.mem (s1 t) v0)
private def goodF {α : Type} (Z n t : α) : Form α :=
  Core.functionGraph t n ⊓ (meetF Z n t ⊓ Core.ball n (Core.exist
    (meetF (s2 Z) v1 v0 ⊓ Core.ball v0 (Core.mem v0 (s3 t)))))

private theorem goodReal {α : Type} (Z n t : α) (v : α → A) :
    @Formula.Realize L A (Core.interpret E) α (goodF Z n t) v ↔ good E (v Z) (v n) (v t) := by
  unfold goodF meetF
  decode
  rfl

private theorem domainEq (H : modelsZF E) {t k n : A} (g : Core.graphOn E t k)
    (h : Core.graphOn E t n) : k = n :=
  extSet H fun i => (g.1.1 i).trans (h.1.1 i).symm

private theorem chain {D F : A} (H : modelsZF E) (ho : leastInductive E ω)
    (len : ∀ t, E t D → ∃ n, E n ω ∧ finiteSeq E γ n t)
    (g : Core.graphOn E F ω)
    (step : ∀ i, E i ω → ∃ k, E k ω ∧ nextSet E i k ∧
      ∃ t v, E t D ∧ E v D ∧ Core.graphValue E F i t ∧ Core.graphValue E F k v ∧ longer E v t) :
    ∀ i, E i ω → ∀ t, Core.graphValue E F i t →
      (∀ n, Core.graphOn E t n → incl E i n) ∧
      ∀ l, E l i → ∀ r, Core.graphValue E F l r → setIncl E r t := by
  refine indBy H ho _ (k := 1)
    (Core.univ ((Core.eval (s2 0) v1 v0).imp
      (Core.univ ((Core.functionGraph v1 v0).imp (Core.ball v2 (Core.mem v0 v1))) ⊓
       Core.ball v1 (Core.univ ((Core.eval (s4 0) v1 v0).imp
         (Core.ball v0 (Core.mem v0 v3))))))) (fun _ => F) ?_ ?_ ?_
  · intro; decode; rfl
  · intro z hz t _
    exact ⟨fun _ _ l hl => (hz l hl).elim,fun l hl => (hz l hl).elim⟩
  · intro i k hi ik ih v hv
    obtain ⟨m,hm,im,t,w,_,hw,ht,hf,tw,a,b,ta,wb,ab⟩ := step i hi
    obtain rfl := extSet H (fun z => (im z).trans (ik z).symm)
    obtain rfl := (g.1.2 m hm).unique hf hv
    obtain ⟨n,hn,fw⟩ := len w hw
    obtain rfl := domainEq H fw.1 wb
    obtain ⟨le,sub⟩ := ih t ht
    constructor
    · intro d hd
      obtain rfl := domainEq H fw.1 hd
      intro l hl
      rcases (im l).mp hl with h|rfl
      · exact ((omegaOrder E H ω ho).2 n hn).1 a ab l (le a ta l h)
      · rcases ((omegaOrder E H ω ho).2 n hn).2.2.2.1 l hi with h|h|h
        · exact h
        · subst l; exact (noLoop H a (le a ta a ab)).elim
        · exact (noLoop H n (((omegaOrder E H ω ho).2 n hn).1 a ab n (le a ta n h))).elim
    · intro l hl r hr
      rcases (im l).mp hl with h|rfl
      · exact fun z hz => tw z (sub l h r hr z hz)
      · obtain rfl := (g.1.2 l hi).unique ht hr
        exact tw

private def realized (E : A → A → Prop) (ω γ Z : A) :=
  ∃ z, finiteSeq E γ ω z ∧ ∀ i, E i ω → ∃ B t, Core.graphValue E Z i B ∧
    Homogeneity.cut E z i t ∧ E t B

private theorem branchOfChain {D F Z : A} (H : modelsZF E) (ho : leastInductive E ω)
    (valid : ∀ i, E i ω → ∀ t, meets E Z i t → finiteSeq E γ i t)
    (nodes : ∀ t, E t D → ∃ n, E n ω ∧ good E Z n t)
    (g : Core.graphOn E F ω)
    (step : ∀ i, E i ω → ∃ k, E k ω ∧ nextSet E i k ∧
      ∃ t v, E t D ∧ E v D ∧ Core.graphValue E F i t ∧ Core.graphValue E F k v ∧ longer E v t) :
    realized E ω γ Z := by
  have len (t : A) (ht : E t D) : ∃ n, E n ω ∧ finiteSeq E γ n t := by
    obtain ⟨n,hn,h⟩ := nodes t ht
    exact ⟨n,hn,valid n hn t h.2.1⟩
  have ch := chain H ho len g step
  obtain ⟨B,hB,_⟩ := existsRange E H F
  obtain ⟨z,hz⟩ := unionSet H B
  have sub {i t : A} (h : Core.graphValue E F i t) : incl E t z :=
    fun p hp => (hz p).mpr ⟨t,(hB t).mpr ⟨i,h⟩,hp⟩
  have atB {t : A} (ht : E t B) : E t D := by
    obtain ⟨i,hi⟩ := (hB t).mp ht
    have io := (g.1.1 i).mpr ⟨_,hi⟩
    obtain ⟨_,_,_,r,_,hr,_,ir,_⟩ := step i io
    exact (g.1.2 i io).unique ir hi ▸ hr
  have hit (i : A) (hi : E i ω) : ∃ t, meets E Z i t ∧ incl E t z := by
    obtain ⟨k,hk,ik,_,v,_,hv,_,kv,_⟩ := step i hi
    obtain ⟨n,_,goodv⟩ := nodes v hv
    have inn := (ch k hk v kv).1 n goodv.1 i ((ik i).mpr (.inr rfl))
    obtain ⟨t,ht,l⟩ := goodv.2.2 i inn
    exact ⟨t,ht,fun p hp => sub kv p (l p hp)⟩
  have total (i : A) (hi : E i ω) : ∃ y, Core.graphValue E z i y := by
    obtain ⟨k,_,ik,_,v,_,hv,_,kv,_⟩ := step i hi
    obtain ⟨n,_,fv⟩ := len v hv
    have hk := (g.1.1 k).mpr ⟨_,kv⟩
    obtain ⟨y,hy⟩ := (fv.1.1.1 i).mp ((ch k hk v kv).1 n fv.1 i ((ik i).mpr (.inr rfl)))
    exact ⟨y,valSub (sub kv) hy⟩
  have loc {i y : A} (h : Core.graphValue E z i y) : ∃ t, E t B ∧ Core.graphValue E t i y := by
    obtain ⟨p,hp,q⟩ := h
    obtain ⟨t,ht,pt⟩ := (hz p).mp hp
    exact ⟨t,ht,p,pt,q⟩
  have oo := omegaOrder E H ω ho
  have agree {i y w t : A} (ht : E t B) (hy : Core.graphValue E t i y)
      (hw : Core.graphValue E t i w) : y = w := by
    obtain ⟨_,_,ft⟩ := len t (atB ht)
    exact (ft.1.1.2 i ((ft.1.1.1 i).mpr ⟨_,hy⟩)).unique hy hw
  refine ⟨z,⟨⟨⟨fun i => ⟨total i,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht,h⟩ := loc hy
    obtain ⟨n,hn,ft⟩ := len t (atB ht)
    exact oo.1 n hn i ((ft.1.1.1 i).mpr ⟨_,h⟩)
  · intro i hi
    obtain ⟨y,hy⟩ := total i hi
    refine ⟨y,hy,?_⟩
    intro w hw
    obtain ⟨t,ht,tw⟩ := loc hw
    obtain ⟨r,hr,ry⟩ := loc hy
    obtain ⟨k,kt⟩ := (hB t).mp ht
    obtain ⟨l,lr⟩ := (hB r).mp hr
    have ko := (g.1.1 k).mpr ⟨_,kt⟩
    have lo := (g.1.1 l).mpr ⟨_,lr⟩
    rcases (oo.2 l lo).2.2.2.1 k ko with h|rfl|h
    · exact agree hr (valSub ((ch l lo r lr).2 k h t kt) tw) ry
    · obtain rfl := (g.1.2 k ko).unique kt lr
      exact agree ht tw ry
    · exact agree ht tw (valSub ((ch k ko t kt).2 l h r lr) ry)
  · intro p hp
    obtain ⟨t,ht,pt⟩ := (hz p).mp hp
    obtain ⟨n,hn,ft⟩ := len t (atB ht)
    obtain ⟨i,hi,r⟩ := ft.1.2 p pt
    exact ⟨i,oo.1 n hn i hi,r⟩
  · intro i y hy
    obtain ⟨t,ht,h⟩ := loc hy
    obtain ⟨_,_,ft⟩ := len t (atB ht)
    exact ft.2 i y h
  · intro i hi
    obtain ⟨t,ht,l⟩ := hit i hi
    obtain ⟨B',h,h'⟩ := ht
    exact ⟨B',t,h,⟨(valid i hi t ⟨_,h,h'⟩).1,l⟩,h'⟩

private def ranking (E : A → A → Prop) (ω Z D F : A) :=
  Core.graphOn E F D ∧
  (∀ n, E n ω → ∀ t, good E Z n t → E t D) ∧
  ∀ t, E t D → ∀ v, E v D → longer E v t →
    ∀ a b, Core.graphValue E F t a → Core.graphValue E F v b → E b a

private theorem noBranchRank {Z : A} (H : modelsZF E) (ho : leastInductive E ω)
    (ac : Core.satisfies E Core.choiceAx default)
    (valid : ∀ i, E i ω → ∀ t, meets E Z i t → finiteSeq E γ i t)
    (bad : ¬ realized E ω γ Z) : ∃ D F, ranking E ω Z D F := by
  obtain ⟨W,w,_⟩ := (finiteSequences E H ω ho γ).1
  obtain ⟨D,d⟩ := cut H W (fun t => ∃ n, E n ω ∧ good E Z n t)
    (Core.bex (s1 (0 : Fin 2)) (goodF (s2 1) v0 v1)) ![ω,Z] (by
      intro; simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,
        goodReal,memReal,Option.elim]; rfl)
  obtain ⟨R,_,r⟩ := relationOf H D D (longer E) (k := 0)
    (Core.ball v0 (Core.mem v0 v2) ⊓ Core.exist (Core.exist
      (Core.functionGraph v2 v1 ⊓ (Core.functionGraph v3 v0 ⊓ Core.mem v1 v0)))) Fin.elim0
    (by intro x y; decode; rfl)
  have wf : minimalProperty E D R := by
    intro b sb ne
    by_contra noneMin
    obtain ⟨S,hs,s⟩ := relationOf H b b (fun t v => Core.graphValue E R v t) (k := 1)
      (Core.eval (s2 0) v0 v1) (fun _ => R) (by intro _ _; decode)
    have serial (t : A) (ht : E t b) : ∃ v, E v b ∧ Core.graphValue E S t v := by
      by_contra no
      exact noneMin ⟨t,ht,fun v hv edge => no ⟨v,hv,(s t v).mpr ⟨ht,hv,edge⟩⟩⟩
    obtain ⟨t,ht⟩ := ne
    obtain ⟨F,g,_,step⟩ := (dcReal.mp (acImpliesDC E H ac)) ω ho b S
      ⟨⟨t,ht⟩,hs,serial⟩ t ht
    apply bad
    apply branchOfChain (D := D) H ho valid (fun v hv => ((d v).mp hv).2) g
    intro i hi
    obtain ⟨k,hk,ik,x,hx,y,hy,fx,fy,xy⟩ := step i hi
    exact ⟨k,hk,ik,x,y,sb x hx,sb y hy,fx,fy,((r y x).mp ((s x y).mp xy).2.2).2.2⟩
  obtain ⟨F,g,h⟩ := rankByRange H wf
  exact ⟨D,F,g,fun n hn t ht => (d t).mpr ⟨(w t).mpr ⟨n,hn,valid n hn t ht.2.1⟩,n,hn,ht⟩,
    fun t ht v hv l => h t ht v hv ((r v t).mpr ⟨hv,ht,l⟩)⟩

private def longerF {α : Type} (v t : α) : Form α :=
  Core.ball t (Core.mem v0 (s1 v)) ⊓ Core.exist (Core.exist
    (Core.functionGraph (s2 t) v1 ⊓ (Core.functionGraph (s2 v) v0 ⊓ Core.mem v1 v0)))

private theorem longerReal {α : Type} (v t : α) (s : α → A) :
    @Formula.Realize L A (Core.interpret E) α (longerF v t) s ↔ longer E (s v) (s t) := by
  unfold longerF
  decode
  rfl

section
variable {S : Set A} {J : A → S} (h : Core.classEmbedding E S J)
include h
private theorem pushGraph {F D : A} (g : Core.graphOn E F D) :
    Core.graphOn E (J F).val (J D).val := by
  let _ : Nonempty S := Nonempty.map J inferInstance
  have tr := h.2.2 (Core.functionGraph (0 : Fin 2) 1) ![F,D]
  simp only [Core.satisfies,realGraph,Function.comp_apply] at tr
  exact (Absolute.graphIff (E := E) (S := S) (fun _ _ hz => h.1 hz) (J F) (J D)).mp (tr.mp g)

private theorem pushGood {Z n D : A} (rule : ∀ t, good E Z n t → E t D)
    (fix : (J n).val = n) {a : A} (ma : a ∈ S) (g : good E (J Z).val n a) :
    E a (J D).val := by
  let _ : Nonempty S := Nonempty.map J inferInstance
  have down : Absolute.Down E S := fun _ _ hz => h.1 hz
  have tr := h.2.2 (Core.univ ((goodF (s1 (0 : Fin 3)) (s1 1) v0).imp
    (Core.mem v0 (s1 2)))) ![Z,n,D]
  simp only [Core.satisfies,univClause,Formula.realize_imp,goodReal,memReal,
    Option.elim,Function.comp_apply] at tr
  have lift (i t : S) (m : meets E (J Z).val i.val t.val) :
      meets (Absolute.sub E S) (J Z) i t := by
    obtain ⟨B,ev,ht⟩ := m
    let b : S := ⟨B,(Absolute.valueMem down (f := J Z) ev).2⟩
    exact ⟨b,(Absolute.valueIff down (J Z) i b).mpr ev,ht⟩
  rw [← fix] at g
  let t : S := ⟨a,ma⟩
  refine tr.mp rule t ⟨(Absolute.graphIff down t (J n)).mpr g.1,lift (J n) t g.2.1,?_⟩
  intro i hi
  obtain ⟨r,⟨B,ev,hr⟩,sub⟩ := g.2.2 i.val hi
  let u : S := ⟨r,down r B hr (Absolute.valueMem down (f := J Z) ev).2⟩
  exact ⟨u,lift i u ⟨B,ev,hr⟩,fun z => sub z.val⟩

private theorem pushRank {Z D F t v k n a b : A} (rank : ranking E ω Z D F)
    (ht : E t (J D).val) (hv : E v (J D).val)
    (gt : Core.graphOn E t k) (gv : Core.graphOn E v n) (kn : E k n)
    (fk : (J k).val = k) (fn' : (J n).val = n) (sub : setIncl E t v)
    (ha : Core.graphValue E (J F).val t a) (hb : Core.graphValue E (J F).val v b) : E b a := by
  let _ : Nonempty S := Nonempty.map J inferInstance
  have down : Absolute.Down E S := fun _ _ hz => h.1 hz
  let x : S := ⟨t,h.1 ht (J D).property⟩
  let y : S := ⟨v,h.1 hv (J D).property⟩
  let r : S := ⟨a,(Absolute.valueMem down (f := J F) ha).2⟩
  let s : S := ⟨b,(Absolute.valueMem down (f := J F) hb).2⟩
  have tr := h.2.2 (Core.ball (0 : Fin 2) (Core.ball (s1 0) ((longerF v0 v1).imp
    (Core.univ (Core.univ ((Core.eval (s4 1) v3 v1).imp
      ((Core.eval (s4 1) v2 v0).imp (Core.mem v0 v1)))))))) ![D,F]
  simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,longerReal,memReal,
    realEval,Option.elim,Function.comp_apply] at tr
  have l : longer (Absolute.sub E S) y x := by
    refine ⟨fun z => sub z.val,J k,J n,(Absolute.graphIff down x (J k)).mpr ?_,
      (Absolute.graphIff down y (J n)).mpr ?_,?_⟩
    · rw [fk]; exact gt
    · rw [fn']; exact gv
    · change E (J k).val (J n).val
      rwa [fk,fn']
  exact tr.mp rank.2.2 x ht y hv l r s ((Absolute.valueIff down (J F) x r).mpr ha)
    ((Absolute.valueIff down (J F) y s).mpr hb)
end

omit [Nonempty A] in
private theorem moveValue {S R : Set A} {g : A → A} (tr : Core.transitiveClass E S)
    (tr' : Core.transitiveClass E R) (h : embedding E S R g)
    {F t a : A} (mF : F ∈ S) (mt : t ∈ S) (ma : a ∈ S) (ev : Core.graphValue E F t a) :
    Core.graphValue E (g F) (g t) (g a) := by
  let _ : Nonempty S := ⟨⟨F,mF⟩⟩
  let _ : Nonempty R := ⟨⟨g F,h.choose _ mF⟩⟩
  let v : Fin 3 → S := ![⟨F,mF⟩,⟨t,mt⟩,⟨a,ma⟩]
  have he := h.choose_spec (Core.eval (0 : Fin 3) 1 2) v
  simp only [Core.inside,Core.truth,realEval] at he
  exact (Absolute.valueIff (E := E) (S := R) tr' ⟨_,h.choose _ mF⟩ ⟨_,h.choose _ mt⟩
    ⟨_,h.choose _ ma⟩).mp (he.mp ((Absolute.valueIff (E := E) (S := S) tr
      (v 0) (v 1) (v 2)).mpr ev))

variable {x Z D F : A}
omit [Nonempty A] in
private theorem prefixSeq (hx : finiteSeq E X ω x) {n s : A} (hs : Homogeneity.cut E x n s) :
    finiteSeq E X n s :=
  ⟨hs.1,fun i y ev => hx.2 i y (valSub hs.2 ev)⟩

private theorem nested (H : modelsZF E) (hx : finiteSeq E X ω x)
    {k n s t : A} (hs : Homogeneity.cut E x k s) (ht : Homogeneity.cut E x n t)
    (kn : incl E k n) : setIncl E s t := by
  intro z hz
  obtain ⟨i,hi,y,p⟩ := hs.1.2 z hz
  exact (restrOfSub H hx.1 ht.1 ht.2 z).mpr ⟨hs.2 z hz,i,kn i hi,y,p⟩

private def demands (E : A → A → Prop) (ω x Z f e : A) (j : A → A → A → A) :=
  ∀ n, E n ω → ∀ s, Homogeneity.cut E x n s → ∀ a, Core.graphValue E f s a →
    ∃ B, Core.graphValue E Z n B ∧ E a (j e s B)

include c
private theorem atLevel (hx : finiteSeq E X ω x) {n : A} (hn : E n ω) :
    ∃ s a, Homogeneity.cut E x n s ∧ Core.graphValue E f s a := by
  obtain ⟨s,h,_⟩ := existsRestriction E c.H x n
  have hs : Homogeneity.cut E x n s :=
    ⟨restrOn c.H hx.1 ((omegaOrder E c.H ω c.ho).1 n hn) h,fun z hz => ((h z).mp hz).1⟩
  obtain ⟨_,_,a,_,ha,_⟩ := c.stage n hn s (prefixSeq hx hs)
  exact ⟨s,a,hs,ha⟩

private theorem seedGood (hx : finiteSeq E X ω x) (dem : demands E ω x Z f e j)
    {n s a : A} (hn : E n ω) (hs : Homogeneity.cut E x n s) (ha : Core.graphValue E f s a) :
    good E (j e s Z) n a := by
  have fs := prefixSeq hx hs
  have ws : word E ω X s := ⟨n,hn,fs⟩
  obtain ⟨⟨J,eq,h⟩,fix,_⟩ := roots c ws
  have val (i : A) (hi : E i ω) (B : A) (ev : Core.graphValue E Z i B) :
      Core.graphValue E (j e s Z) i (j e s B) := by
    have ev' := (Absolute.valueIff (E := E) (S := M s) (c.stage n hn s fs).1
      (J Z) (J i) (J B)).mp (mapEval h Z i B ev)
    rwa [eq,eq,eq,fix i (c.ord.1 ω c.small i hi)] at ev'
  obtain ⟨ma,_,step⟩ := stageAt c hn fs ha
  obtain ⟨B,ev,hb⟩ := dem n hn s hs a ha
  have g := ((step s ws (fun _ => id)).2 a ha).1
  rw [(c.stage n hn s fs).2.1 a ma] at g
  refine ⟨g,⟨_,val n hn B ev,hb⟩,?_⟩
  intro i hi
  have oo := omegaOrder E c.H ω c.ho
  have io := oo.1 n hn i hi
  obtain ⟨t,b,ht,hb'⟩ := atLevel c hx io
  have ft := prefixSeq hx ht
  have ts := nested c.H hx ht hs ((oo.2 n hn).1 i hi)
  obtain ⟨mb,_,l⟩ := stageAt c io ft hb'
  obtain ⟨emb,coh⟩ := l s ws ts
  obtain ⟨C,hC,bc⟩ := dem i io t ht b hb'
  obtain ⟨⟨I,ei,_⟩,_,comm⟩ := roots c ⟨i,io,ft⟩
  have mc : j e t C ∈ M t := ei C ▸ (I C).property
  have mem := (memMap emb mb mc).mp bc
  rw [comm s ws ts C] at mem
  exact ⟨_,⟨_,val i io C hC,mem⟩,(coh a ha).2⟩

private theorem seedRank (hx : finiteSeq E X ω x) (dem : demands E ω x Z f e j)
    (rank : ranking E ω Z D F) {n s a : A} (hn : E n ω)
    (hs : Homogeneity.cut E x n s) (ha : Core.graphValue E f s a) :
    E a (j e s D) ∧ ∃! r, Core.graphValue E (j e s F) a r := by
  have fs := prefixSeq hx hs
  obtain ⟨⟨J,eq,h⟩,fix,_⟩ := roots c ⟨n,hn,fs⟩
  have g := seedGood c hx dem hn hs ha
  rw [← eq] at g
  have mem := pushGood h (rank.2.1 n hn) ((eq n).trans (fix n (c.ord.1 ω c.small n hn)))
    (stageAt c hn fs ha).1 g
  rw [← eq,← eq]
  exact ⟨mem,(pushGraph h rank.1).1.2 a mem⟩

omit c
private def tag (E : A → A → Prop) (x f G e F i p : A) :=
  ∃ s a y r, Homogeneity.cut E x i s ∧ Core.graphValue E f s a ∧ reads E G e s F y ∧
    Core.graphValue E y a r ∧ kuratowski E s r p

private def tagF {α : Type} (x f G e F i p : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    ((Core.functionGraph v3 (s4 i) ⊓ Core.ball v3 (Core.mem v0 (s1 (s4 x)))) ⊓
      (Core.eval (s4 f) v3 v2 ⊓ (lookup (s4 G) (s4 e) v3 (s4 F) v1 ⊓
        (Core.eval v1 v2 v0 ⊓ Core.pair v3 v0 (s4 p))))))))

include c
private theorem tags (hx : finiteSeq E X ω x) (dem : demands E ω x Z f e j)
    (rank : ranking E ω Z D F) :
    ∃ d, Core.graphOn E d ω ∧ ∀ n, E n ω →
      ∃ s a r p, Homogeneity.cut E x n s ∧ Core.graphValue E f s a ∧
        Core.graphValue E (j e s F) a r ∧ kuratowski E s r p ∧ Core.graphValue E d n p := by
  obtain ⟨b,hb⟩ := two c.H F F
  obtain ⟨G,read⟩ := table c.H c.tab c.he (emptyWord c.H c.ho c.he) c.me b
  have lookupF {n s : A} (hn : E n ω) (hs : Homogeneity.cut E x n s) :=
    read s ⟨n,hn,prefixSeq hx hs⟩ F ((hb F).mpr (.inl rfl))
  have tot (i : A) (hi : E i ω) : ∃! p, tag E x f G e F i p := by
    obtain ⟨s,a,hs,ha⟩ := atLevel c hx hi
    obtain ⟨r,hr,u⟩ := (seedRank c hx dem rank hi hs ha).2
    obtain ⟨p,hp,v⟩ := pairExists E c.H s r
    refine ⟨p,⟨s,a,_,r,hs,ha,(lookupF hi hs _).mpr rfl,hr,hp⟩,?_⟩
    rintro q ⟨t,a',y,r',ht,ha',hy,hr',hq⟩
    obtain rfl := cutUnique c.H hx.1 hs ht
    obtain ⟨W,_,g⟩ := c.dom
    obtain rfl := (g.1.2 s ((g.1.1 s).mpr ⟨a,ha⟩)).unique ha ha'
    rw [(lookupF hi hs y).mp hy] at hr'
    rw [u _ hr'] at hq
    exact v q hq
  obtain ⟨d,g,h⟩ := graphOf c.H ω (tag E x f G e F)
    (tagF (s2 (0 : Fin 5)) (s2 1) (s2 2) (s2 3) (s2 4) v1 v0) ![x,f,G,e,F]
    (by
      intro i p
      simp only [Core.instanceRel,Core.satisfies,tagF,Core.ball,univClause,existClause,
        Formula.realize_imp,Formula.realize_inf,memReal,realGraph,realEval,lookupReal,pairReal,
        Option.elim]
      rfl) tot
  refine ⟨d,g,?_⟩
  intro n hn
  obtain ⟨p,hp⟩ := (g.1.1 n).mp hn
  obtain ⟨s,a,y,r,hs,ha,hy,hr,q⟩ := ((h n p).mp hp).2
  rw [(lookupF hn hs y).mp hy] at hr
  exact ⟨s,a,r,p,hs,ha,hr,q,hp⟩

private theorem rankDescent (hx : finiteSeq E X ω x) (dem : demands E ω x Z f e j)
    (rank : ranking E ω Z D F) : ¬ limitWF E ω x M j := by
  intro wf
  obtain ⟨d,g,tagged⟩ := tags c hx dem rank
  apply wf
  refine ⟨d,g,?_⟩
  intro i hi
  obtain ⟨k,hk,ik⟩ := c.ho.1.2 i hi
  obtain ⟨s,a,r,p,hs,ha,hr,hp,dp⟩ := tagged i hi
  obtain ⟨t,b,u,q,ht,hb,hu,hq,dq⟩ := tagged k hk
  have fs := prefixSeq hx hs
  have ft := prefixSeq hx ht
  have ws : word E ω X s := ⟨i,hi,fs⟩
  have wt : word E ω X t := ⟨k,hk,ft⟩
  have st := nested c.H hx hs ht (fun l hl => (ik l).mpr (.inl hl))
  obtain ⟨ma,_,l⟩ := stageAt c hi fs ha
  obtain ⟨emb,coh⟩ := l t wt st
  obtain ⟨⟨I,ei,_⟩,_,comm⟩ := roots c ws
  obtain ⟨⟨J,ej,h⟩,fix,_⟩ := roots c wt
  have tr := (c.stage i hi s fs).1
  have tr' := (c.stage k hk t ft).1
  have mI (y : A) : j e s y ∈ M s := ei y ▸ (I y).property
  have mJ (y : A) : j e t y ∈ M t := ej y ▸ (J y).property
  have mr : r ∈ M s := (Absolute.valueMem (E := E) (S := M s) tr
    (f := ⟨_,mI F⟩) hr).2
  have mu : u ∈ M t := (Absolute.valueMem (E := E) (S := M t) tr'
    (f := ⟨_,mJ F⟩) hu).2
  refine ⟨k,q,p,ik,dq,dp,t,s,t,u,r,hq,hp,mu,mr,⟨k,hk,ht⟩,⟨i,hi,hs⟩,⟨k,hk,ht⟩,
    fun _ => id,st,?_⟩
  rw [(c.stage k hk t ft).2.1 u mu]
  have ev := moveValue tr tr' emb (mI F) ma mr hr
  have ad := (memMap emb ma (mI D)).mp (seedRank c hx dem rank hi hs ha).1
  have bd := (seedRank c hx dem rank hk ht hb).1
  rw [comm t wt st,← ej] at ev ad
  rw [← ej] at hu bd
  have fixed (n : A) (hn : E n ω) := (ej n).trans (fix n (c.ord.1 ω c.small n hn))
  exact pushRank h rank ad bd (coh b hb).1 (seedGood c hx dem hk ht hb).1
    ((ik i).mpr (.inr rfl)) (fixed i hi) (fixed k hk) (coh b hb).2 ev hu

private theorem allDemands {μ : A}
    (rule : ∀ n, E n ω → ∀ s, finiteSeq E X n s → ∀ a U, Core.graphValue E f s a →
      Core.graphValue E μ s U → large E γ n a (j e s) U)
    (hx : finiteSeq E X ω x) (wf : limitWF E ω x M j) : simultaneous E ω γ μ x := by
  intro Z g h
  have dem : demands E ω x Z f e j := by
    intro i hi s hs a ha
    obtain ⟨t,U,B,ht,hu,hB,b⟩ := h i hi
    obtain rfl := cutUnique c.H hx.1 hs ht
    exact ⟨B,hB,((rule i hi s (prefixSeq hx hs) a U ha hu B).mp b).2⟩
  have valid (i : A) (hi : E i ω) (t : A) (ht : meets E Z i t) : finiteSeq E γ i t := by
    obtain ⟨B,hB,b⟩ := ht
    obtain ⟨s,U,C,hs,hu,hC,hc⟩ := h i hi
    obtain rfl := (g.1.2 i hi).unique hB hC
    have fs := prefixSeq hx hs
    obtain ⟨_,_,a,_,ha,_⟩ := c.stage i hi s fs
    exact ((rule i hi s fs a U ha hu B).mp hc).1 t b
  change realized E ω γ Z
  by_contra bad
  obtain ⟨D,F,rank⟩ := noBranchRank c.H c.ho c.ac valid bad
  exact rankDescent c hx dem rank wf

omit c
theorem fromModels : Expected.fromModels.{u} := by
  intro A _ E ω X γ T η M j f par data
  obtain ⟨z,ho,_,_,_,_,card,w,hw,hη⟩ := par
  obtain ⟨tab,dom,e,he,me,st⟩ := data
  have H : modelsZF E := fun σ h => z σ ((memZFC σ).mpr (.inr h))
  have ow : leastInductive E w := (realOmegaSet (E := E) () (fun _ => w)).mp hw
  have eq := extSet H (fun t => Iff.intro (ho.2 w ow.1 t) (ow.2 ω ho.1 t))
  have ord : isOrdSet E η := ((sizeRealize E (fun _ => η) () ()).2.2.1.mp card).1
  have c : System E ω X γ T η M j f e :=
    ⟨H,z _ ((memZFC _).mpr (.inl rfl)),ho,ord,eq.symm ▸ hη,tab,dom,he,me,by
      intro n hn s hs
      obtain ⟨m,l⟩ := st n hn s hs
      exact ⟨m.2.1,l⟩⟩
  obtain ⟨μ,h,r⟩ := buildFilters c
  refine ⟨μ,h,?_,fun _ hx wf => allDemands c r hx wf⟩
  intro e' he'
  obtain rfl := voidEq H he he'
  exact r

end PC2D1.FND06.HomogeneousFilters

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet two memReal eqReal unionSet power graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval realGraph realRestr restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private minimalMember noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private buildInjection realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

namespace Arithmetic
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b c d k o p q x y z f : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

theorem coords (H : modelsZF E) (u : kuratowski E a b p) (v : kuratowski E c d p) :
    a = c ∧ b = d := (pairEquality E H _ _ _ _ _ _ u v).mp rfl

theorem peq (H : modelsZF E) (u : kuratowski E a b p) (v : kuratowski E a b q) :
    p = q := (pairExists E H a b).unique u v

theorem squeezeCard (H : modelsZF E) (hk : isInitial E k)
    (u : injectsInto E a k) (v : injectsInto E k a) : isCardOf E a k :=
  ⟨hk.1,cantorBernstein E H a k u v,fun t ht s =>
    hk.2 t ht (sizeTrans H (cantorBernstein E H k a v u) s)⟩

theorem tag (H : modelsZF E) (t : M) (h : ∀ x y, E x a → kuratowski E t x y → E y b) :
    injectsInto E a b := by
  exact (buildInjection H a b (kuratowski E t)
    (Core.pair (↑₂ (0 : Fin 1)) v1 v0) (fun _ => t)
    (fun _ _ => Hartogs.rp _ _ _ _) (fun x _ => pairExists E H t x) h
    (fun _ _ _ _ _ u v => (coords H u v).2)).1

theorem squareMap (H : modelsZF E) (hp : isProduct E a a p) (hq : isProduct E b b q)
    (i : injectsInto E a b) : injectsInto E p q := by
  obtain ⟨f,hf,r,j⟩ := i
  let R := fun x y => ∃ s t u v, kuratowski E s t x ∧ graphValue E f s u ∧
    graphValue E f t v ∧ kuratowski E u v y
  let F : Form (Option (Option (Fin 1))) := exist (exist (exist (exist
    (Core.pair v3 v2 v5 ⊓ (Core.eval (↑₆ 0) v3 v1 ⊓
      (Core.eval (↑₆ 0) v2 v0 ⊓ Core.pair v1 v0 v4))))))
  have spec (x y) : instanceRel E F (fun _ => f) x y ↔ R x y := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      Hartogs.rp,realEval,Option.elim,R]
  refine (buildInjection H p q R F _ spec ?_ ?_ ?_).1
  · intro x hx
    obtain ⟨s,hs,t,ht,e⟩ := (hp x).mp hx
    obtain ⟨u,hu,ju⟩ := hf.1.2 s hs
    obtain ⟨v,hv,jv⟩ := hf.1.2 t ht
    obtain ⟨y,hy,iy⟩ := pairExists E H u v
    refine ⟨y,⟨s,t,u,v,e,hu,hv,hy⟩,?_⟩
    rintro w ⟨s',t',u',v',e',h,g,l⟩
    obtain ⟨rfl,rfl⟩ := coords H e e'
    exact iy w (ju u' h ▸ jv v' g ▸ l)
  · rintro x y _ ⟨s,t,u,v,_,h,g,l⟩
    exact (hq y).mpr ⟨u,r s u h,v,r t v g,l⟩
  · rintro x y z _ _ ⟨s,t,u,v,e,h,g,l⟩ ⟨s',t',u',v',e',h',g',l'⟩
    obtain ⟨rfl,rfl⟩ := coords H l l'
    exact peq H e (j s' s u h' h ▸ j t' t v g' g ▸ e')

private theorem finiteBound (H : modelsZF E) (ho : leastInductive E o)
    (R : M → M → Prop) {n : ℕ} (F : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (hs : ∀ x i, instanceRel E F v x i ↔ R x i)
    (h : ∀ x, ∃ b, E b o ∧ ∀ i, R x i → E i b) :
    ∀ t, E t o → ∃ b, E b o ∧ ∀ x, E x t → ∀ i, R x i → E i b := by
  let r : Option (Option (Fin n)) → Option (Option (Option (Option (Fin (n+1))))) :=
    fun i => i.elim v0 (fun j => j.elim v1 (fun l => ↑₄ l.succ))
  let G : Form (Option (Fin (n+1))) :=
    bex (some 0) (ball v1 (univ ((Formula.relabel r F).imp (Core.mem v0 v2))))
  have hr (t b x i : M) : @Formula.Realize L M (interpret E) _ F
      ((fun j => j.elim i (fun l => l.elim x (fun m => m.elim b
        (fun u => u.elim t (Fin.cons o v))))) ∘ r) ↔ R x i := by
    rw [← hs]
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    cases j with
    | none => rfl
    | some j => cases j <;> simp [r,Option.elim]
  refine indBy H ho _ G (Fin.cons o v) ?_ ?_ ?_
  · intro t
    let _ := interpret E
    simp only [G,Core.satisfies,Core.bex,Core.ball,existClause,univClause,
      Formula.realize_inf,Formula.realize_imp,Formula.realize_relabel,memReal]
    exact exists_congr fun b => and_congr_right' (forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun i => imp_congr (hr t b x i) Iff.rfl)
  · intro z hz
    obtain ⟨u,hu,_⟩ := ho.1.1
    exact ⟨u,hu,fun x hx => (hz x hx).elim⟩
  · rintro t s _ ns ⟨b,hb,l⟩
    obtain ⟨c,hc,m⟩ := h t
    obtain ⟨d,hd,bd,cd⟩ : ∃ d, E d o ∧ incl E b d ∧ incl E c d := by
      have w := (omegaOrder E H o ho).2
      rcases (w b hb).2.2.2.1 c hc with e|e|e
      · exact ⟨b,hb,fun _ i => i,(w b hb).1 c e⟩
      · subst c; exact ⟨b,hb,fun _ i => i,fun _ i => i⟩
      · exact ⟨c,hc,(w c hc).1 b e,fun _ i => i⟩
    refine ⟨d,hd,?_⟩
    intro x hx i hi
    rcases (ns x).mp hx with e|rfl
    · exact bd i (l x e i hi)
    · exact cd i (m i hi)

theorem finiteSquare (H : modelsZF E) (ho : leastInductive E o) (ha : E a o)
    (hp : isProduct E a a p) : ¬ injectsInto E o p := by
  rintro ⟨f,hf,r,j⟩
  let R := fun x y i => ∃ t, graphValue E f i t ∧ kuratowski E x y t
  let F : Form (Option (Option (Fin 2))) :=
    exist (Core.eval (↑₃ 0) v1 v0 ⊓ Core.pair (↑₃ 1) v2 v0)
  have row (x) : ∃ b, E b o ∧ ∀ y, E y a → ∀ i, R x y i → E i b := by
    refine finiteBound H ho (R x) F (fun l => if l = 0 then f else x) ?_ ?_ a ha
    · intro y i
      let _ := interpret E
      simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,
        Hartogs.rp,Option.elim,R]
      rfl
    · intro y
      by_cases h : ∃ i, R x y i
      · obtain ⟨i,t,hi,e⟩ := h
        obtain ⟨s,hs,ns⟩ := ho.1.2 i ((hf.1.1 i).mpr ⟨t,hi⟩)
        refine ⟨s,hs,?_⟩
        rintro l ⟨u,hl,g⟩
        exact (ns l).mpr (.inr (j l i t (peq H g e ▸ hl) hi))
      · exact ⟨a,ha,fun i hi => (h ⟨i,hi⟩).elim⟩
  let G : Form (Option (Option (Fin 2))) :=
    bex (↑₂ 1) (exist (Core.eval (↑₄ 0) v2 v0 ⊓ Core.pair v3 v1 v0))
  have spec (x i) : instanceRel E G (fun l => if l = 0 then f else a) x i ↔
      ∃ y, E y a ∧ R x y i := by
    let _ := interpret E
    simp only [G,instanceRel,Core.satisfies,Core.bex,existClause,Formula.realize_inf,
      memReal,realEval,Hartogs.rp,Option.elim,R]
    rfl
  obtain ⟨b,hb,l⟩ := finiteBound H ho _ G _ spec (by
    intro x
    obtain ⟨b,hb,m⟩ := row x
    exact ⟨b,hb,by rintro i ⟨y,hy,h⟩; exact m y hy i h⟩) a ha
  obtain ⟨t,ht,_⟩ := hf.1.2 b hb
  obtain ⟨x,hx,y,hy,e⟩ := (hp t).mp (r b t ht)
  exact noSelf H b (l x hx b ⟨y,hy,t,ht,e⟩)

private def topF (x t : α) : Form α :=
  exist ((Core.pair v0 (some t) (some x) ⊓ (Core.mem v0 (some t) ⊔ Core.eq v0 (some t))) ⊔
    (Core.pair (some t) v0 (some x) ⊓ Core.mem v0 (some t)))

private def TopAt (E : M → M → Prop) (x t : M) :=
  ∃ u, (kuratowski E u t x ∧ (E u t ∨ u = t)) ∨ (kuratowski E t u x ∧ E u t)

private theorem rt (x t : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (topF x t) s ↔ TopAt E (s x) (s t) := by
  let _ := interpret E
  simp only [topF,TopAt,existClause,Formula.realize_sup,Formula.realize_inf,
    Hartogs.rp,memReal,eqReal,Option.elim]

private theorem maxima (H : modelsZF E) (ok : isOrdSet E k) (hp : isProduct E k k p) :
    ∃ m : M → M, ∀ x, E x p → E (m x) k ∧ TopAt E x (m x) ∧
      ∀ t, TopAt E x t → t = m x := by
  classical
  have ex (x) (hx : E x p) : ∃ t, E t k ∧ TopAt E x t := by
    obtain ⟨a,ha,b,hb,e⟩ := (hp x).mp hx
    rcases ok.2.2.2.1 a ha b hb with h|h|h
    · exact ⟨b,hb,a,.inl ⟨e,.inr h⟩⟩
    · exact ⟨b,hb,a,.inl ⟨e,.inl h⟩⟩
    · exact ⟨a,ha,b,.inr ⟨e,h⟩⟩
  choose! m hm using ex
  refine ⟨m,fun x hx => ⟨(hm x hx).1,(hm x hx).2,?_⟩⟩
  have bad {a b} (h : E a b) (g : E b a ∨ b = a) : False := by
    rcases g with g|rfl
    · obtain ⟨s,hs⟩ := two H a b
      obtain ⟨w,hw,l⟩ := minimalMember H s ⟨a,(hs a).mpr (.inl rfl)⟩
      rcases (hs w).mp hw with rfl|rfl
      · exact l b ((hs b).mpr (.inr rfl)) g
      · exact l a ((hs a).mpr (.inl rfl)) h
    · exact noSelf H _ h
  rintro t ⟨u,⟨e,h⟩|⟨e,h⟩⟩ <;>
    obtain ⟨v,⟨g,l⟩|⟨g,l⟩⟩ := (hm x hx).2
  · exact (coords H e g).2
  · obtain ⟨rfl,rfl⟩ := coords H e g
    exact (bad l h).elim
  · obtain ⟨rfl,rfl⟩ := coords H e g
    exact (bad h l).elim
  · exact (coords H e g).1

private theorem ordered (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (hp : isProduct E k k p) :
    ∃ r, wellOrdersSet E p r ∧ ∀ x, E x p → ∃ t, E t k ∧
      ∀ y, E y p → graphValue E r y x → ∀ b, E b k → E t b →
        ∃ u, E u b ∧ ∃ v, E v b ∧ kuratowski E u v y := by
  obtain ⟨m,hm⟩ := maxima H ok hp
  obtain ⟨s,_,wf,irr,tot,tr⟩ := Enumeration.wellIff.mp (choiceWellOrdering E H ac) p
  obtain ⟨q,hq,_⟩ := existsProduct E H p p
  let R := fun x y => E (m x) (m y) ∨ (m x = m y ∧ graphValue E s x y)
  let T := fun x y => ∃ a b, TopAt E x a ∧ TopAt E y b ∧
    (E a b ∨ (a = b ∧ graphValue E s x y))
  have ti (x y) (hx : E x p) (hy : E y p) : T x y ↔ R x y := by
    constructor
    · rintro ⟨a,b,u,v,h⟩
      unfold R
      exact (hm x hx).2.2 a u ▸ (hm y hy).2.2 b v ▸ h
    · exact fun h => ⟨_,_,(hm x hx).2.1,(hm y hy).2.1,h⟩
  let F : Form (Option (Fin 1)) := exist (exist (Core.pair v1 v0 v2 ⊓
    exist (exist (topF v3 v1 ⊓ (topF v2 v0 ⊓ (Core.mem v1 v0 ⊔
      (Core.eq v1 v0 ⊓ Core.eval (↑₅ 0) v3 v2)))))))
  obtain ⟨r,hr⟩ := cut H q (fun z => ∃ x y, kuratowski E x y z ∧ T x y) F
    (fun _ => s) (by
      intro z
      let _ := interpret E
      simp only [F,T,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_sup,
        Hartogs.rp,rt,memReal,eqReal,realEval,Option.elim])
  have rel (x) (hx : E x p) (y) (hy : E y p) : graphValue E r x y ↔ R x y := by
    rw [← ti x y hx hy]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨_,a,b,g,l⟩ := (hr z).mp hz
      obtain ⟨rfl,rfl⟩ := coords H e g
      exact l
    · intro h
      obtain ⟨z,e,_⟩ := pairExists E H x y
      exact ⟨z,(hr z).mpr ⟨(hq z).mpr ⟨x,hx,y,hy,e⟩,x,y,e,h⟩,e⟩
  refine ⟨r,⟨fun z hz => (hq z).mp ((hr z).mp hz).1,?_,?_,?_,?_⟩,?_⟩
  · rintro b hb ⟨x,hx⟩
    obtain ⟨d,hd⟩ := cut H k (fun t => ∃ y, E y b ∧ TopAt E y t)
      (bex (some (0 : Fin 1)) (topF v0 v1)) (fun _ => b) (by
        intro t
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,rt,Option.elim])
    have md (y) (hy : E y b) := (hd (m y)).mpr
      ⟨(hm y (hb y hy)).1,y,hy,(hm y (hb y hy)).2.1⟩
    obtain ⟨t,ht,l⟩ := minimalMember H d ⟨_,md x hx⟩
    obtain ⟨_,u,hu,g⟩ := (hd t).mp ht
    obtain ⟨a,ha⟩ := cut H b (fun y => TopAt E y t)
      (topF v0 (some (0 : Fin 1))) (fun _ => t) (fun _ => rt _ _ _)
    obtain ⟨v,hv,n⟩ := wf a (fun y hy => hb y ((ha y).mp hy).1) ⟨u,(ha u).mpr ⟨hu,g⟩⟩
    obtain ⟨vb,vt⟩ := (ha v).mp hv
    have e := (hm v (hb v vb)).2.2 t vt
    refine ⟨v,vb,?_⟩
    intro y hy h
    rcases (rel y (hb y hy) v (hb v vb)).mp h with lt|⟨eq,le⟩
    · exact l _ (md y hy) (e.symm ▸ lt)
    · exact n y ((ha y).mpr ⟨hy,(eq.trans e.symm) ▸ (hm y (hb y hy)).2.1⟩) le
  · intro x hx h
    exact ((rel x hx x hx).mp h).elim (noSelf H _) (fun t => irr x hx t.2)
  · intro x hx y hy
    rw [rel x hx y hy,rel y hy x hx]
    rcases ok.2.2.2.1 _ (hm x hx).1 _ (hm y hy).1 with h|h|h
    · rcases tot x hx y hy with e|e|e
      · exact .inl e
      · exact .inr (.inl (.inr ⟨h,e⟩))
      · exact .inr (.inr (.inr ⟨h.symm,e⟩))
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
  · intro x hx y hy z hz
    rw [rel x hx y hy,rel y hy z hz,rel x hx z hz]
    rintro (u|⟨u,i⟩) (v|⟨v,j⟩)
    · exact .inl (ok.2.2.2.2 _ (hm x hx).1 _ (hm y hy).1 _ (hm z hz).1 ⟨u,v⟩)
    · exact .inl (v ▸ u)
    · exact .inl (u.symm ▸ v)
    · exact .inr ⟨u.trans v,tr x hx y hy z hz i j⟩
  · intro x hx
    refine ⟨m x,(hm x hx).1,?_⟩
    intro y hy h b hb lt
    have mb : E (m y) b := ((rel y hy x hx).mp h).elim
      (fun e => (ordinalSegments E H k b ok).2 hb |>.1 _ lt _ e)
      (fun e => e.1.symm ▸ lt)
    have sub := ((ordinalSegments E H k b ok).2 hb).1 _ mb
    obtain ⟨u,⟨e,g⟩|⟨e,g⟩⟩ := (hm y hy).2.1
    · exact ⟨u,g.elim (sub u) (fun l => l.symm ▸ mb),_,mb,e⟩
    · exact ⟨_,mb,u,sub u g,e⟩

private theorem upper (H : modelsZF E) (hk : isInitial E k) (ho : leastInductive E o)
    (sub : setIncl E o k) (hx : E x k) : ∃ b, E b k ∧ E x b := by
  by_contra h
  apply (infiniteInitialLimit E H k o hk ho sub).2
  refine ⟨x,fun y => ⟨?_,fun u => u.elim (hk.1.1 x hx y) (fun e => e.symm ▸ hx)⟩⟩
  intro hy
  rcases hk.1.2.2.2.1 y hy x hx with e|e|e
  · exact .inr e
  · exact .inl e
  · exact (h ⟨y,hy,e⟩).elim

private def Good (E : M → M → Prop) (k : M) :=
  ∃ p, isProduct E k k p ∧ sameSize E p k

private theorem squareStep (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    (ih : ∀ t, E t k → isInitial E t → setIncl E o t → Good E t) : Good E k := by
  obtain ⟨p,hp,_⟩ := existsProduct E H k k
  obtain ⟨r,⟨_,wf,irr,tot,tr⟩,bound⟩ := ordered H ac hk.1 hp
  obtain ⟨d,f,od,⟨hf,_,dom,fn,ran,j,iso⟩,_⟩ :=
    ordinalOrderType E H p r wf irr tot tr
  obtain ⟨z,hz,_⟩ := ho.1.1
  refine ⟨p,hp,cantorBernstein E H p k ⟨f,hf,?_,j⟩
    (tag H z fun x y hx e => (hp y).mpr ⟨z,sub z hz,x,hx,e⟩)⟩
  intro x t ht
  have td := (ran t).mpr ⟨x,ht⟩
  have ot := (ordinalSegments E H d t od).2 td
  by_contra h
  have kt : setIncl E k t := by
    apply (ordinalComparison E H k t hk.1 ot).2.2.2.1.mpr
    rcases (ordinalComparison E H k t hk.1 ot).1 with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (h e).elim
  obtain ⟨u,hu,l⟩ := bound x (dom x t ht)
  obtain ⟨b,hb,ub⟩ := upper H hk ho sub hu
  obtain ⟨q,hq,_⟩ := existsProduct E H b b
  have inj : injectsInto E k q := by
    refine (buildInjection H k q (fun i y => graphValue E f y i)
      (Core.eval (↑₂ (0 : Fin 1)) v0 v1) (fun _ => f) (fun _ _ => realEval _ _ _ _)
      ?_ ?_ ?_).1
    · intro i hi
      obtain ⟨y,hy⟩ := (ran i).mp (od.1 t td i (kt i hi))
      exact ⟨y,hy,fun w hw => j w y i hw hy⟩
    · exact fun i y hi hy => (hq y).mpr (l y (dom y i hy)
        ((iso y x i t hy ht).mpr (kt i hi)) b hb ub)
    · exact fun i l y _ _ g e => (fn y (dom y i g)).unique g e
  obtain ⟨m,⟨cm,im⟩,_⟩ := cardinalExists E H ac b
  obtain ⟨s,hs,_⟩ := existsProduct E H m m
  have js := injectionTrans H inj (squareMap H hq hs (sizeInjections H cm.2.1).1)
  have mk : E m k := by
    rcases (ordinalComparison E H m k im.1 hk.1).1 with e|e|e
    · exact e
    · subst m
      exact (hk.2 b hb (cantorBernstein E H k b (sizeInjections H cm.2.1).2
        (sizeInjections H cm.2.1).1)).elim
    · exact (hk.2 b hb (cantorBernstein E H k b
        (injectionTrans H (inclusionInjection H (im.1.1 k e)) (sizeInjections H cm.2.1).2)
        (inclusionInjection H (hk.1.1 b hb)))).elim
  have om : setIncl E o m := by
    intro i hi
    rcases hk.1.2.2.2.1 i (sub i hi) m mk with e|e|e
    · subst i
      exact (finiteSquare H ho hi hs (injectionTrans H (inclusionInjection H sub) js)).elim
    · exact e
    · exact (finiteSquare H ho ((omegaOrder E H o ho).1 i hi m e) hs
        (injectionTrans H (inclusionInjection H sub) js)).elim
  obtain ⟨s',hs',g⟩ := ih m mk im om
  have eq := (existsProduct E H m m).unique hs' hs
  subst s'
  exact hk.2 m mk (cantorBernstein E H k m (injectionTrans H js (sizeInjections H g).1)
    (inclusionInjection H (hk.1.1 m mk)))

private theorem squareAll (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k) : Good E k := by
  let B := fun t => isInitial E t ∧ setIncl E o t ∧ ¬ Good E t
  let F : Form (Option (Fin 1)) := Core.initialOrdinal v0 ⊓
    (Core.subset (some 0) v0 ⊓
      (exist (Core.cartesianProduct v1 v1 v0 ⊓ Core.equipotent v0 v1)).not)
  obtain ⟨d,hd⟩ := cut H k B F (fun _ => o) (by
    intro t
    let _ := interpret E
    simp only [F,B,Core.satisfies,Core.initialOrdinal,Core.subset,Core.cartesianProduct,
      Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,Formula.realize_not,
      Formula.realize_imp,Formula.realize_iff,Hartogs.ro,memReal,realSize,Hartogs.rp,
      Option.elim,isInitial,setIncl,Good,isProduct])
  by_cases ne : ∃ t, E t d
  · obtain ⟨t,ht,l⟩ := minimalMember H d ne
    obtain ⟨tk,it,ot,bad⟩ := (hd t).mp ht
    apply False.elim
    apply bad
    apply squareStep H ac it ho ot
    intro i hi ii oi
    by_contra h
    exact l i ((hd i).mpr ⟨hk.1.1 t tk i hi,ii,oi,h⟩) hi
  apply squareStep H ac hk ho sub
  intro t ht it ot
  by_contra h
  exact ne ⟨t,(hd t).mpr ⟨ht,it,ot,h⟩⟩

end Arithmetic
open Arithmetic
theorem infiniteSquare : Specs.JointFoundations.FND02.infiniteSquare_type.{w} := by
  intro M _ E H ac k o hk ho sub
  obtain ⟨p,hp,g⟩ := Arithmetic.squareAll H ac hk ho sub
  exact ⟨p,hp,squeezeCard H hk (sizeInjections H g).1 (sizeInjections H g).2⟩
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

theorem infiniteArithmetic : Specs.JointFoundations.FND02.infiniteArithmetic_type.{w} := by
  intro M _ E H ac k o l hk ho sub hl lk
  obtain ⟨p,hp,cp⟩ := infiniteSquare E H ac k o hk ho sub
  have bound {s} (h : setIncl E s p) :=
    injectionTrans H (inclusionInjection H h) (sizeInjections H cp.2.1).1
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨u,hu,one⟩ := ho.1.2 z hz
  constructor
  · let R := fun t => (∃ x, E x l ∧ kuratowski E z x t) ∨ (∃ x, E x k ∧ kuratowski E u x t)
    let F : Form (Option (Fin 4)) := bex (some 0) (Core.pair (↑₂ 1) v0 v1) ⊔
      bex (some 2) (Core.pair (↑₂ 3) v0 v1)
    obtain ⟨s,hs⟩ := cut H p R F
      (fun i => if i = 0 then l else if i = 1 then z else if i = 2 then k else u) (by
        intro t
        let _ := interpret E
        simp only [F,R,Core.satisfies,Core.bex,existClause,Formula.realize_inf,
          Formula.realize_sup,memReal,Hartogs.rp,Option.elim]
        rfl)
    have e (t) : E t s ↔ R t := by
      rw [hs]
      refine ⟨And.right,fun h => ⟨(hp t).mpr ?_,h⟩⟩
      rcases h with ⟨x,hx,g⟩|⟨x,hx,g⟩
      · exact ⟨z,sub z hz,x,lk x hx,g⟩
      · exact ⟨u,sub u hu,x,hx,g⟩
    exact ⟨z,u,s,zero,one,e,squeezeCard H hk (bound fun t ht => ((hs t).mp ht).1)
      (tag H u fun x y hx g => (e y).mpr (.inr ⟨x,hx,g⟩))⟩
  · obtain ⟨q,hq,_⟩ := existsProduct E H l k
    refine ⟨q,hq,?_,?_⟩
    · intro h
      have v : voidSet E q := by
        intro t ht
        obtain ⟨x,hx,_⟩ := (hq t).mp ht
        exact h x hx
      exact squeezeCard H hl (inclusionInjection H fun t ht => (v t ht).elim)
        (inclusionInjection H fun t ht => (h t ht).elim)
    · intro ne
      obtain ⟨t,ht⟩ := Classical.not_forall.mp ne
      refine squeezeCard H hk (bound ?_) (tag H t fun x y hx g =>
        (hq y).mpr ⟨t,Classical.byContradiction ht,x,hx,g⟩)
      intro w hw
      obtain ⟨x,hx,y,hy,e⟩ := (hq w).mp hw
      exact (hp w).mpr ⟨x,lk x hx,y,hy,e⟩

namespace Arithmetic
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b c d k o p q x y z f : M}

private theorem uniform (H : modelsZF E) (ac : satisfies E choiceAx default)
    (a b : M) (R : M → M → Prop) {n : ℕ} (F : Form (Option (Option (Fin n))))
    (v : Fin n → M) (hs : ∀ x y, instanceRel E F v x y ↔ R x y)
    (ex : ∀ x, E x a → ∃ y, E y b ∧ R x y) :
    ∃ f, graphOn E f a ∧ ∀ x y, graphValue E f x y → E y b ∧ R x y := by
  obtain ⟨p,hp,_⟩ := existsProduct E H a b
  let r : Option (Option (Fin n)) → Option (Option (Option (Fin n))) :=
    fun i => i.elim v0 (fun j => j.elim v1 (fun l => ↑₃ l))
  let G : Form (Option (Fin n)) := exist (exist
    (Core.pair v1 v0 v2 ⊓ Formula.relabel r F))
  obtain ⟨d,hd⟩ := cut H p (fun t => ∃ x y, kuratowski E x y t ∧ R x y) G v (by
    intro t
    let _ := interpret E
    simp only [G,Core.satisfies,existClause,Formula.realize_inf,Hartogs.rp,
      Formula.realize_relabel]
    refine exists_congr fun x => exists_congr fun y => and_congr_right' ?_
    rw [← hs]
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|l) <;> rfl)
  have rel (x y) : graphValue E d x y ↔ E x a ∧ E y b ∧ R x y := by
    constructor
    · rintro ⟨t,ht,e⟩
      obtain ⟨ht',u,w,g,h⟩ := (hd t).mp ht
      obtain ⟨i,hi,j,hj,l⟩ := (hp t).mp ht'
      obtain ⟨rfl,rfl⟩ := coords H e g
      obtain ⟨rfl,rfl⟩ := coords H e l
      exact ⟨hi,hj,h⟩
    · rintro ⟨hx,hy,h⟩
      obtain ⟨t,e,_⟩ := pairExists E H x y
      exact ⟨t,(hd t).mpr ⟨(hp t).mpr ⟨x,hx,y,hy,e⟩,x,y,e,h⟩,e⟩
  obtain ⟨s,_,wf,_,tot,_⟩ := Enumeration.wellIff.mp (choiceWellOrdering E H ac) b
  let T := fun x y => graphValue E d x y ∧ ∀ z, graphValue E d x z → ¬ graphValue E s z y
  let Lf : Form (Option (Option (Fin 2))) := Core.eval (↑₂ 0) v1 v0 ⊓
    univ ((Core.eval (↑₃ 0) v2 v0).imp (Core.eval (↑₃ 1) v0 v1).not)
  let w : Fin 2 → M := fun i => if i = 0 then d else s
  have spec (x y) : instanceRel E Lf w x y ↔ T x y := by
    let _ := interpret E
    simp only [instanceRel,Lf,Core.satisfies,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_not,realEval,Option.elim,T]
    rfl
  have fn (x) (hx : E x a) : ∃! y, instanceRel E Lf w x y := by
    simp only [spec]
    obtain ⟨c,hc⟩ := cut H b (graphValue E d x)
      (Core.eval (some (0 : Fin 2)) (some 1) v0) (fun i => if i = 0 then d else x)
      (fun _ => realEval _ _ _ _)
    obtain ⟨y,hy,g⟩ := ex x hx
    obtain ⟨u,hu,l⟩ := wf c (fun z hz => ((hc z).mp hz).1)
      ⟨y,(hc y).mpr ⟨hy,(rel x y).mpr ⟨hx,hy,g⟩⟩⟩
    obtain ⟨ub,h⟩ := (hc u).mp hu
    have low (z) (hz : graphValue E d x z) := l z ((hc z).mpr ⟨((rel x z).mp hz).2.1,hz⟩)
    refine ⟨u,⟨h,low⟩,?_⟩
    rintro z ⟨hz,m⟩
    exact (tot z ((rel x z).mp hz).2.1 u ub).resolve_right
      (fun e => e.elim (low z hz) (m u h))
  obtain ⟨g,⟨hg,e⟩,_⟩ := exactGraph E H Lf w a fn
  exact ⟨g,hg,fun x y h => ((rel x y).mp ((spec x y).mp ((e x y).mp h).2).1).2⟩

private def Emb (E : M → M → Prop) (a b g : M) :=
  graphOn E g a ∧ (∀ x y, graphValue E g x y → E y b) ∧
    ∀ x y z, graphValue E g x z → graphValue E g y z → x = y

private def embF (a b g : α) : Form α :=
  functionGraph g a ⊓
    (univ (univ ((Core.eval (↑₂ g) v1 v0).imp (Core.mem v0 (↑₂ b)))) ⊓
    univ (univ (univ ((Core.eval (↑₃ g) v2 v0).imp
      ((Core.eval (↑₃ g) v1 v0).imp (Core.eq v2 v1))))))

private theorem realEmb (a b g : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (embF a b g) s ↔ Emb E (s a) (s b) (s g) := by
  let _ := interpret E
  simp only [embF,Emb,univClause,Formula.realize_inf,Formula.realize_imp,
    realGraph,realEval,eqReal,memReal,Option.elim]

private theorem chooseInj (H : modelsZF E) (ac : satisfies E choiceAx default)
    (a b : M) (R : M → M → Prop) {n : ℕ} (F : Form (Option (Option (Fin n))))
    (v : Fin n → M) (hs : ∀ x y, instanceRel E F v x y ↔ R x y)
    (ex : ∀ x, E x a → ∃ y, E y b ∧ R x y)
    (j : ∀ x y z, E x a → E y a → R x z → R y z → x = y) : injectsInto E a b := by
  obtain ⟨f,hf,l⟩ := uniform H ac a b R F v hs ex
  exact ⟨f,hf,fun x y h => (l x y h).1,
    fun x y z u t => j x y z ((hf.1.1 x).mpr ⟨z,u⟩) ((hf.1.1 y).mpr ⟨z,t⟩) (l x z u).2 (l y z t).2⟩

private theorem chooseEmb (H : modelsZF E) (ac : satisfies E choiceAx default)
    {i u : M} (hf : graphOn E f i)
    (hu : ∀ x, E x u ↔ ∃ j a, graphValue E f j a ∧ E x a)
    (h : ∀ j a, graphValue E f j a → injectsInto E a k) :
    ∃ g, graphOn E g i ∧ ∀ j t, graphValue E g j t → ∃ a, graphValue E f j a ∧ Emb E a k t := by
  obtain ⟨p,hp,_⟩ := existsProduct E H u k
  obtain ⟨b,hb⟩ := power H p
  let R := fun j t => ∃ a, graphValue E f j a ∧ Emb E a k t
  let F : Form (Option (Option (Fin 2))) := exist
    (Core.eval (↑₃ 0) v2 v0 ⊓ embF v0 (↑₃ 1) v1)
  let v : Fin 2 → M := fun l => if l = 0 then f else k
  have spec (j t) : instanceRel E F v j t ↔ R j t := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      realEval,realEmb,Option.elim,R]
    rfl
  have ex (j) (hj : E j i) : ∃ t, E t b ∧ R j t := by
    obtain ⟨a,ha,_⟩ := hf.1.2 j hj
    obtain ⟨t,ht,r,l⟩ := h j a ha
    refine ⟨t,(hb t).mpr ?_,a,ha,ht,r,l⟩
    intro z hz
    obtain ⟨x,hx,y,e⟩ := ht.2 z hz
    exact (hp z).mpr ⟨x,(hu x).mpr ⟨j,a,ha,hx⟩,y,r x y ⟨z,hz,e⟩,e⟩
  obtain ⟨g,hg,l⟩ := uniform H ac i b R F v spec ex
  exact ⟨g,hg,fun j t e => (l j t e).2⟩

end Arithmetic

theorem boundedUnion : Specs.JointFoundations.FND02.boundedUnion_type.{w} := by
  intro M _ E H ac k o hk ho sub i f hf hi h
  obtain ⟨d,hd,_⟩ := existsRange E H f
  obtain ⟨u,hu⟩ := unionSet H d
  have eq (x) : E x u ↔ ∃ j a, graphValue E f j a ∧ E x a := by
    rw [hu]
    constructor
    · rintro ⟨a,ha,hx⟩
      obtain ⟨j,e⟩ := (hd a).mp ha
      exact ⟨j,a,e,hx⟩
    · rintro ⟨j,a,e,hx⟩
      exact ⟨a,(hd a).mpr ⟨j,e⟩,hx⟩
  obtain ⟨g,hg,l⟩ := Arithmetic.chooseEmb H ac hf eq h
  obtain ⟨m,hm,rm,jm⟩ := hi
  obtain ⟨p,hp,cp⟩ := infiniteSquare E H ac k o hk ho sub
  let R := fun x z => ∃ j t b c, graphValue E m j b ∧ graphValue E g j t ∧
    graphValue E t x c ∧ kuratowski E b c z
  let F : Form (Option (Option (Fin 2))) := exist (exist (exist (exist
    (Core.eval (↑₆ 0) v3 v1 ⊓ (Core.eval (↑₆ 1) v3 v2 ⊓
      (Core.eval v2 v5 v0 ⊓ Core.pair v1 v0 v4))))))
  let v : Fin 2 → M := fun w => if w = 0 then m else g
  have spec (x z) : instanceRel E F v x z ↔ R x z := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      realEval,Hartogs.rp,Option.elim,R]
    rfl
  refine ⟨u,eq,injectionTrans H (Arithmetic.chooseInj H ac u p R F v spec ?_ ?_)
    (sizeInjections H cp.2.1).1⟩
  · intro x hx
    obtain ⟨j,a,e,xa⟩ := (eq x).mp hx
    have hj := (hf.1.1 j).mpr ⟨a,e⟩
    obtain ⟨b,hb,_⟩ := hm.1.2 j hj
    obtain ⟨t,ht,_⟩ := hg.1.2 j hj
    obtain ⟨a',e',ht',rt,_⟩ := l j t ht
    have ea := (hf.1.2 j hj).unique e' e
    subst a'
    obtain ⟨c,hc,_⟩ := ht'.1.2 x xa
    obtain ⟨z,hz,_⟩ := pairExists E H b c
    exact ⟨z,(hp z).mpr ⟨b,rm j b hb,c,rt x c hc,hz⟩,j,t,b,c,hb,ht,hc,hz⟩
  · rintro x y z _ _ ⟨j,t,b,c,hb,ht,hc,hz⟩ ⟨j',t',b',c',hb',ht',hc',hz'⟩
    obtain ⟨rfl,rfl⟩ := coords H hz hz'
    have ej := jm j' j b hb' hb
    subst j'
    have et := (hg.1.2 j ((hg.1.1 j).mpr ⟨t,ht⟩)).unique ht' ht
    subst t'
    obtain ⟨_,_,_,_,jt⟩ := l j t ht
    exact jt x y c hc hc'

namespace Arithmetic
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a k o p q n s : M}

private def SeqSet (E : M → M → Prop) (a n p : M) :=
  ∀ f, E f p ↔ finiteSeq E a n f

private def seqSetF (a n p : α) : Form α :=
  univ ((Core.mem v0 (some p)).iff (functionGraph v0 (some n) ⊓
    univ (univ ((Core.eval v2 v1 v0).imp (Core.mem v0 (↑₃ a))))))

private theorem realSeqSet (a n p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (seqSetF a n p) s ↔ SeqSet E (s a) (s n) (s p) := by
  let _ := interpret E
  simp only [seqSetF,SeqSet,finiteSeq,univClause,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,realGraph,realEval,memReal,Option.elim]

private theorem seqExt (H : modelsZF E) {f g r y : M}
    (ns : nextSet E n s) (hf : graphOn E f s) (hg : graphOn E g s)
    (rf : isRestriction E f n r) (rg : isRestriction E g n r)
    (u : graphValue E f n y) (v : graphValue E g n y) : f = g := by
  have aux {f g : M} (hf : graphOn E f s) (rf : isRestriction E f n r)
      (rg : isRestriction E g n r) (u : graphValue E f n y) (v : graphValue E g n y)
      (i t) (h : graphValue E f i t) : graphValue E g i t := by
    have hi := (hf.1.1 i).mpr ⟨t,h⟩
    rcases (ns i).mp hi with e|rfl
    · obtain ⟨z,hz,l⟩ := h
      exact ⟨z,((rg z).mp ((rf z).mpr ⟨hz,i,e,t,l⟩)).1,l⟩
    · exact (hf.1.2 _ hi).unique u h ▸ v
  exact graphExt H hf hg fun i t => ⟨aux hf rf rg u v i t,aux hg rg rf v u i t⟩

private theorem seqStep (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    (ia : injectsInto E a k) (ns : nextSet E n s) (hp : SeqSet E a n p)
    (ip : injectsInto E p k) (hq : SeqSet E a s q) : injectsInto E q k := by
  obtain ⟨b,hb,cb⟩ := infiniteSquare E H ac k o hk ho sub
  obtain ⟨f,hf,rf,jf⟩ := ip
  obtain ⟨g,hg,rg,jg⟩ := ia
  let R := fun x z => ∃ r y i j, isRestriction E x n r ∧ graphValue E x n y ∧
    graphValue E f r i ∧ graphValue E g y j ∧ kuratowski E i j z
  let F : Form (Option (Option (Fin 3))) := exist (exist (exist (exist
    (Core.restriction v5 (↑₆ 0) v3 ⊓ (Core.eval v5 (↑₆ 0) v2 ⊓
      (Core.eval (↑₆ 1) v3 v1 ⊓ (Core.eval (↑₆ 2) v2 v0 ⊓ Core.pair v1 v0 v4)))))))
  let v : Fin 3 → M := fun i => if i = 0 then n else if i = 1 then f else g
  have spec (x z) : instanceRel E F v x z ↔ R x z := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      realEval,Hartogs.rp,realRestr,Option.elim,R]
    rfl
  refine injectionTrans H (chooseInj H ac q b R F v spec ?_ ?_) (sizeInjections H cb.2.1).1
  · intro x hx
    obtain ⟨gx,rx⟩ := (hq x).mp hx
    obtain ⟨y,hy,_⟩ := gx.1.2 n ((ns n).mpr (.inr rfl))
    obtain ⟨r,hr,_⟩ := existsRestriction E H x n
    have rp : E r p := (hp r).mpr
      ⟨restrOn H gx (fun t ht => (ns t).mpr (.inl ht)) hr,
        fun i t h => rx i t (valSub (fun z hz => ((hr z).mp hz).1) h)⟩
    obtain ⟨i,hi,_⟩ := hf.1.2 r rp
    obtain ⟨j,hj,_⟩ := hg.1.2 y (rx n y hy)
    obtain ⟨z,hz,_⟩ := pairExists E H i j
    exact ⟨z,(hb z).mpr ⟨i,rf r i hi,j,rg y j hj,hz⟩,r,y,i,j,hr,hy,hi,hj,hz⟩
  · rintro x w z hx hw ⟨r,y,i,j,hr,hy,hi,hj,hz⟩ ⟨r',y',i',j',hr',hy',hi',hj',hz'⟩
    obtain ⟨rfl,rfl⟩ := coords H hz hz'
    have er := jf r' r i hi' hi
    have ey := jg y' y j hj' hj
    subst r'
    subst y'
    exact seqExt H ns ((hq x).mp hx).1 ((hq w).mp hw).1 hr hr' hy hy'

private theorem seqBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : leastInductive E o) (sub : setIncl E o k)
    (ia : injectsInto E a k) :
    ∀ n, E n o → ∃ p, SeqSet E a n p ∧ injectsInto E p k := by
  let F : Form (Option (Fin 2)) := exist
    (seqSetF (↑₂ 0) v1 v0 ⊓ exist (embF v1 (↑₃ 1) v0))
  refine indBy H ho _ F (fun i => if i = 0 then a else k) ?_ ?_ ?_
  · intro n
    let _ := interpret E
    simp only [F,Core.satisfies,existClause,Formula.realize_inf,realSeqSet,realEmb,
      Option.elim]
    rfl
  · intro z hz
    have zo : E z o := by
      obtain ⟨u,hu,vu⟩ := ho.1.1
      have e : z = u := extSet H fun t => iff_of_false (hz t) (vu t)
      exact e.symm ▸ hu
    obtain ⟨p,hp,_⟩ := ((finiteSequences E H o ho a).2 z zo).1
    refine ⟨p,hp,(buildInjection H p k (fun _ y => y = z)
      (Core.eq v0 (↑₂ (0 : Fin 1))) (fun _ => z) (fun _ _ => Iff.rfl)
      (fun _ _ => ⟨z,rfl,fun _ e => e⟩) (fun _ _ _ e => e.symm ▸ sub z zo) ?_).1⟩
    intro f g _ hf hg _ _
    have vf (x) (h : E x p) : voidSet E x := by
      intro t ht
      obtain ⟨i,hi,_⟩ := ((hp x).mp h).1.2 t ht
      exact hz i hi
    exact extSet H fun t => iff_of_false (vf f hf t) (vf g hg t)
  · rintro n s hn ns ⟨p,hp,ip⟩
    obtain ⟨t,ht,nt⟩ := ho.1.2 n hn
    have st : s = t := extSet H fun i => (ns i).trans (nt i).symm
    obtain ⟨q,hq,_⟩ := ((finiteSequences E H o ho a).2 s (st.symm ▸ ht)).1
    exact ⟨q,hq,seqStep H ac hk ho sub ia ns hp ip hq⟩

private theorem seqLower (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ne : ¬ voidSet E n) (hp : ∀ f, finiteSeq E a n f → E f p) :
    injectsInto E a p := by
  obtain ⟨i,h⟩ := Classical.not_forall.mp ne
  have hi : E i n := Classical.byContradiction h
  let R := fun x f => graphOn E f n ∧ graphValue E f i x
  let F : Form (Option (Option (Fin 2))) :=
    functionGraph v0 (↑₂ 0) ⊓ Core.eval v0 (↑₂ 1) v1
  let v : Fin 2 → M := fun j => if j = 0 then n else i
  have spec (x f) : instanceRel E F v x f ↔ R x f := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,realGraph,
      realEval,Option.elim,R]
    rfl
  refine chooseInj H ac a p R F v spec ?_ ?_
  · intro x hx
    let G : Form (Option (Option (Fin 1))) := Core.eq v0 (↑₂ 0)
    have fn (j) (_ : E j n) : ∃! y, instanceRel E G (fun _ => x) j y := by
      change ∃! y, y = x
      exact ⟨x,rfl,fun _ e => e⟩
    obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H G (fun _ => x) n fn
    change ∀ j y, graphValue E f j y ↔ E j n ∧ y = x at e
    exact ⟨f,hp f ⟨hf,fun j y t => ((e j y).mp t).2.symm ▸ hx⟩,
      hf,(e i x).mpr ⟨hi,rfl⟩⟩
  · exact fun _ _ _ _ _ u t => (u.1.1.2 i hi).unique u.2 t.2

private theorem seqFamily (H : modelsZF E) (ho : leastInductive E o) (a : M) :
    ∃ f, graphOn E f o ∧ ∀ n p, graphValue E f n p ↔ E n o ∧ SeqSet E a n p := by
  let F : Form (Option (Option (Fin 1))) := seqSetF (↑₂ 0) v1 v0
  have spec (n p) : instanceRel E F (fun _ => a) n p ↔ SeqSet E a n p :=
    realSeqSet _ _ _ _
  have fn (n) (hn : E n o) : ∃! p, instanceRel E F (fun _ => a) n p := by
    simp only [spec]
    exact ((finiteSequences E H o ho a).2 n hn).1
  obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H F (fun _ => a) o fn
  exact ⟨f,hf,fun n p => (e n p).trans (and_congr_right' (spec n p))⟩

end Arithmetic

theorem finitePowers : Specs.JointFoundations.FND02.finitePowers_type.{w} := by
  intro M _ E H ac k o hk ho sub a ia
  have bound := Arithmetic.seqBound H ac hk ho sub ia
  constructor
  · intro n hn
    obtain ⟨p,hp,ip⟩ := bound n hn
    exact ⟨p,hp,ip,fun e ne => squeezeCard H hk ip
      (injectionTrans H (sizeInjections H e).2
        (Arithmetic.seqLower H ac ne (fun f => (hp f).mpr)))⟩
  obtain ⟨f,hf,e⟩ := Arithmetic.seqFamily H ho a
  have small (n p) (h : graphValue E f n p) : injectsInto E p k := by
    obtain ⟨hn,hp⟩ := (e n p).mp h
    obtain ⟨q,hq,iq⟩ := bound n hn
    have eq : p = q := extSet H fun x => (hp x).trans (hq x).symm
    exact eq.symm ▸ iq
  obtain ⟨s,hs,is⟩ := boundedUnion E H ac k o hk ho sub o f hf (inclusionInjection H sub) small
  have allSeq (x) : E x s ↔ ∃ n, E n o ∧ finiteSeq E a n x := by
    rw [hs]
    constructor
    · rintro ⟨n,p,g,hx⟩
      obtain ⟨hn,hp⟩ := (e n p).mp g
      exact ⟨n,hn,(hp x).mp hx⟩
    · rintro ⟨n,hn,hx⟩
      obtain ⟨p,g,_⟩ := hf.1.2 n hn
      exact ⟨n,p,g,(((e n p).mp g).2 x).mpr hx⟩
  refine ⟨s,allSeq,is,?_⟩
  intro same
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨u,hu,ns⟩ := ho.1.2 z hz
  have ne : ¬ voidSet E u := fun h => h z ((ns z).mpr (.inr rfl))
  exact squeezeCard H hk is (injectionTrans H (sizeInjections H same).2
    (Arithmetic.seqLower H ac ne fun x hx => (allSeq x).mpr ⟨u,hu,hx⟩))

end JointFoundations.FND02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Sizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet two memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.inverse Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem realSize (a b : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.equipotent a b) s ↔ sameSize E (s a) (s b) := by
  let _ := interpret E
  simp only [Core.equipotent,Core.bijectionOn,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,memReal,eqReal,realGraph,
    realEval,Option.elim,and_assoc,sameSize]
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  have dom {x y} (h : graphValue E f x y) := (hf.1.1 x).mpr ⟨y,h⟩
  constructor
  · rintro ⟨r,j⟩
    refine ⟨fun z => (r z).trans (exists_congr fun x =>
      ⟨And.right,fun h => ⟨dom h,h⟩⟩),?_⟩
    exact fun x y z h k => j z ((r z).mpr ⟨x,dom h,h⟩) x (dom h) y (dom k) ⟨h,k⟩
  · rintro ⟨r,j⟩
    exact ⟨fun z => (r z).trans (exists_congr fun x =>
      ⟨fun h => ⟨dom h,h⟩,And.right⟩),fun z _ x _ y _ h => j x y z h.1 h.2⟩

theorem sizeRealize : Specs.JointFoundations.FND02.sizeRealize_type.{w} := by
  intro M _ E α s a k
  let _ := interpret E
  simp only [Core.satisfies,Core.cardinalOf,Core.infiniteCardinal,Core.initialOrdinal,
    Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,Core.subset,
    univClause,existClause,Formula.realize_inf,Formula.realize_not,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,realSize,Hartogs.ro,Option.elim,
    isCardOf,isInitial,Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,Omega.nextSet,
    Omega.incl,setIncl,and_assoc,iff_self,and_self]

private theorem buildInjection (H : modelsZF E) (a b : M) (R : M → M → Prop)
    {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ R x y)
    (fn : ∀ x, E x a → ∃! y, R x y)
    (into : ∀ x y, E x a → R x y → E y b)
    (inj : ∀ x y z, E x a → E y a → R x z → R y z → x = y) :
    injectsInto E a b ∧ ((∀ y, E y b → ∃ x, E x a ∧ R x y) → sameSize E a b) := by
  have single (x) (hx : E x a) : ∃! y, instanceRel E p v x y := by
    simp only [spec]
    exact fn x hx
  obtain ⟨f,⟨hf,h⟩,_⟩ := exactGraph E H p v a single
  simp only [spec] at h
  have r (x y) (k : graphValue E f x y) := into x y ((h x y).mp k).1 ((h x y).mp k).2
  have j (x y z) (u : graphValue E f x z) (t : graphValue E f y z) :=
    inj x y z ((h x z).mp u).1 ((h y z).mp t).1 ((h x z).mp u).2 ((h y z).mp t).2
  refine ⟨⟨f,hf,r,j⟩,fun sur => ⟨f,hf,fun y => ⟨?_,?_⟩,j⟩⟩
  · intro hy
    obtain ⟨x,hx⟩ := sur y hy
    exact ⟨x,(h x y).mpr hx⟩
  · rintro ⟨x,hx⟩
    exact r x y hx

-- Intersect the pre-fixed sets of X ↦ a \ g[b \ f[X]].
private def stepSize (E : M → M → Prop) (f g d x : M) :=
  ∀ y, graphValue E g y x → ∃ t, E t d ∧ graphValue E f t y

private def stepFormula (f g d x : α) : Form α :=
  univ ((Core.eval (some g) v0 (some x)).imp
    (bex (some d) (Core.eval (↑₂ f) v0 v1)))

private theorem realStep (f g d x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (stepFormula f g d x) s ↔
      stepSize E (s f) (s g) (s d) (s x) := by
  let _ := interpret E
  simp only [stepFormula,stepSize,Core.bex,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,realEval,memReal,Option.elim]

private theorem fixedSize (H : modelsZF E) (a f g : M) :
    ∃ d, ∀ x, E x d ↔ E x a ∧ stepSize E f g d x := by
  let _ := interpret E
  let v : Fin 3 → M := fun i => if i = 0 then f else if i = 1 then g else a
  let closed := fun c => ∀ x, E x a → stepSize E f g c x → E x c
  obtain ⟨d,hd⟩ := cut H a (fun x => ∀ c, closed c → E x c)
    (univ ((ball (↑₂ 2) ((stepFormula (↑₃ 0) (↑₃ 1) v1 v0).imp
      (Core.mem v0 v1))).imp (Core.mem v1 v0))) v (by
      intro x
      simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,realStep,memReal,
        Option.elim,closed]
      rfl)
  have mono {c b x} (sub : setIncl E c b) (h : stepSize E f g c x) : stepSize E f g b x := by
    intro y hy
    obtain ⟨t,ht,k⟩ := h y hy
    exact ⟨t,sub t ht,k⟩
  have cd : closed d := fun x hx h => (hd x).mpr ⟨hx,fun c hc =>
    hc x hx (mono (fun t ht => ((hd t).mp ht).2 c hc) h)⟩
  let u : Fin 3 → M := fun i => if i = 0 then f else if i = 1 then g else d
  obtain ⟨b,hb⟩ := cut H a (stepSize E f g d)
    (stepFormula (some 0) (some 1) (some 2) v0) u (fun x => realStep _ _ _ _ _)
  have sub : setIncl E b d := fun x hx => cd x ((hb x).mp hx).1 ((hb x).mp hx).2
  have cb : closed b := fun x hx h => (hb x).mpr ⟨hx,mono sub h⟩
  exact ⟨d,fun x => ⟨fun h => (hb x).mp (((hd x).mp h).2 b cb),
    fun h => cd x h.1 h.2⟩⟩

theorem cantorBernstein : Specs.JointFoundations.FND02.cantorBernstein_type.{w} := by
  rintro M _ E H a b ⟨f,hf,rf,jf⟩ ⟨g,hg,rg,jg⟩
  obtain ⟨d,hd⟩ := fixedSize H a f g
  have fw {x y z} (hx : E x d) (u : graphValue E f x y) (t : graphValue E g y z) :
      E z d := (hd z).mpr ⟨rg y z t,fun w hw => ⟨x,hx,(jg y w z t hw) ▸ u⟩⟩
  let R := fun x y => (E x d ∧ graphValue E f x y) ∨ (¬ E x d ∧ graphValue E g y x)
  let v : Fin 3 → M := fun i => if i = 0 then f else if i = 1 then g else d
  let p : Form (Option (Option (Fin 3))) :=
    (Core.mem v1 (↑₂ 2) ⊓ Core.eval (↑₂ 0) v1 v0) ⊔
    ((Core.mem v1 (↑₂ 2)).not ⊓ Core.eval (↑₂ 1) v0 v1)
  have hs (x y) : instanceRel E p v x y ↔ R x y := by
    let _ := interpret E
    simp only [p,instanceRel,Core.satisfies,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,realEval,Option.elim,R]
    rfl
  have fn (x) (hx : E x a) : ∃! y, R x y := by
    by_cases h : E x d
    · simpa [R,h] using hf.1.2 x hx
    · have ex : ∃ y, graphValue E g y x := by
        by_contra bad
        exact h ((hd x).mpr ⟨hx,fun y hy => (bad ⟨y,hy⟩).elim⟩)
      obtain ⟨y,hy⟩ := ex
      simp only [R,h,false_and,not_false_eq_true,true_and,false_or]
      exact ⟨y,hy,fun z hz => jg z y x hz hy⟩
  have into (x y) (_ : E x a) (h : R x y) : E y b :=
    h.elim (fun u => rf x y u.2) (fun u => (hg.1.1 y).mpr ⟨x,u.2⟩)
  have inj (x y z) (_ : E x a) (_ : E y a) (u : R x z) (t : R y z) : x = y := by
    rcases u with ⟨h,i⟩ | ⟨h,i⟩ <;> rcases t with ⟨k,l⟩ | ⟨k,l⟩
    · exact jf x y z i l
    · exact (k (fw h i l)).elim
    · exact (h (fw k l i)).elim
    · exact (hg.1.2 z ((hg.1.1 z).mpr ⟨x,i⟩)).unique i l
  apply (buildInjection H a b R p v hs fn into inj).2
  intro y hy
  obtain ⟨x,hx,_⟩ := hg.1.2 y hy
  by_cases h : E x d
  · obtain ⟨t,ht,u⟩ := ((hd x).mp h).2 y hx
    exact ⟨t,((hd t).mp ht).1,.inl ⟨ht,u⟩⟩
  · exact ⟨x,rg y x hx,.inr ⟨h,hx⟩⟩

variable {a b c : M}

theorem inclusionInjection (H : modelsZF E) (h : setIncl E a b) : injectsInto E a b := by
  let p : Form (Option (Option (Fin 1))) := Core.eq v0 v1
  exact (buildInjection H a b (fun x y => y = x) p (fun _ => a)
    (fun _ _ => Iff.rfl) (fun x _ => ⟨x,rfl,fun _ e => e⟩)
    (fun x _ hx e => e.symm ▸ h x hx) (fun _ _ _ _ _ u t => u.symm.trans t)).1

theorem injectionTrans (H : modelsZF E) (u : injectsInto E a b) (t : injectsInto E b c) :
    injectsInto E a c := by
  obtain ⟨f,hf,rf,jf⟩ := u
  obtain ⟨g,hg,rg,jg⟩ := t
  let p : Form (Option (Option (Fin 2))) :=
    exist (Core.eval (↑₃ 0) v2 v0 ⊓ Core.eval (↑₃ 1) v0 v1)
  let v : Fin 2 → M := fun i => if i = 0 then f else g
  let R := fun x z => ∃ y, graphValue E f x y ∧ graphValue E g y z
  have hs (x z) : instanceRel E p v x z ↔ R x z := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,Option.elim,R]
    rfl
  have fn (x) (hx : E x a) : ∃! z, R x z := by
    obtain ⟨y,hy,uy⟩ := hf.1.2 x hx
    obtain ⟨z,hz,uz⟩ := hg.1.2 y (rf x y hy)
    refine ⟨z,⟨y,hy,hz⟩,?_⟩
    rintro w ⟨i,hi,hw⟩
    exact uz w (uy i hi ▸ hw)
  refine (buildInjection H a c R p v hs fn ?_ ?_).1
  · rintro x z _ ⟨i,_,k⟩
    exact rg i z k
  · rintro x y z _ _ ⟨i,h,k⟩ ⟨l,m,n⟩
    exact jf x y i h ((jg l i z n k) ▸ m)

theorem sizeInjections (H : modelsZF E) (s : sameSize E a b) :
    injectsInto E a b ∧ injectsInto E b a := by
  obtain ⟨f,hf,r,j⟩ := s
  obtain ⟨g,hg,i⟩ := Hartogs.inverse H r j
  refine ⟨⟨f,hf,fun x y h => (r y).mpr ⟨x,h⟩,j⟩,
    g,hg,fun x y h => (hf.1.1 y).mpr ⟨x,(i x y).mp h⟩,?_⟩
  intro x y z u t
  have h := (i x z).mp u
  exact (hf.1.2 z ((hf.1.1 z).mpr ⟨x,h⟩)).unique h ((i y z).mp t)

theorem sizeTrans (H : modelsZF E) (s : sameSize E a b) (t : sameSize E b c) :
    sameSize E a c := by
  obtain ⟨i,j⟩ := sizeInjections H s
  obtain ⟨k,l⟩ := sizeInjections H t
  exact cantorBernstein E H a c (injectionTrans H i k) (injectionTrans H l j)

theorem cardInitial (H : modelsZF E) (h : isCardOf E a b) : isInitial E b :=
  ⟨h.1,fun t ht e => h.2.2 t ht (sizeTrans H h.2.1 e)⟩

private theorem cardLe (H : modelsZF E) {k l : M} (u : isCardOf E a k) (t : isCardOf E b l) :
    injectsInto E a b ↔ E k l ∨ k = l := by
  obtain ⟨i,j⟩ := sizeInjections H u.2.1
  obtain ⟨m,n⟩ := sizeInjections H t.2.1
  have cmp := ordinalComparison E H k l u.1 t.1
  constructor
  · intro h
    rcases cmp.1 with e | e | e
    · exact .inl e
    · exact .inr e
    · exact ((cardInitial H u).2 l e (cantorBernstein E H k l
        (injectionTrans H j (injectionTrans H h m))
        (inclusionInjection H (u.1.1 l e)))).elim
  · exact fun h => injectionTrans H i (injectionTrans H
      (inclusionInjection H (cmp.2.2.2.1.mpr h)) n)

theorem cardinalComparison : Specs.JointFoundations.FND02.cardinalComparison_type.{w} := by
  intro M _ E H a b k l u t
  refine ⟨cardLe H u t,?_⟩
  constructor
  · intro h
    obtain ⟨i,j⟩ := sizeInjections H h
    rcases (cardLe H u t).mp i with e | e
    · rcases (cardLe H t u).mp j with f | f
      · exact ((ordinalComparison E H k l u.1 t.1).2.1 e).2 f |>.elim
      · exact f.symm
    · exact e
  · intro e
    exact cantorBernstein E H a b ((cardLe H u t).mpr (.inr e))
      ((cardLe H t u).mpr (.inr e.symm))

theorem cardinalExists : Specs.JointFoundations.FND02.cardinalExists_type.{w} := by
  intro M _ E H ac a
  obtain ⟨r,_,wf,irr,total,tr⟩ := Enumeration.wellIff.mp (choiceWellOrdering E H ac) a
  obtain ⟨b,f,ob,⟨g,_,_,_,ran,j,_⟩,_⟩ := ordinalOrderType E H a r wf irr total tr
  have s : sameSize E a b := ⟨f,g,ran,j⟩
  obtain ⟨d,hd⟩ := cut H b (sameSize E a) (Core.equipotent (some (0 : Fin 1)) v0)
    (fun _ => a) (fun _ => realSize _ _ _)
  have ex : ∃ k, isCardOf E a k := by
    by_cases ne : ∃ x, E x d
    · obtain ⟨k,hk,m⟩ := ob.2.1 d (fun x hx => ((hd x).mp hx).1) ne
      obtain ⟨lt,e⟩ := (hd k).mp hk
      exact ⟨k,(ordinalSegments E H b k ob).2 lt,e,fun t ht u =>
        m t ((hd t).mpr ⟨ob.1 k lt t ht,u⟩) ht⟩
    · exact ⟨b,ob,s,fun t ht u => ne ⟨t,(hd t).mpr ⟨ht,u⟩⟩⟩
  obtain ⟨k,hk⟩ := ex
  refine ⟨k,⟨hk,cardInitial H hk⟩,?_⟩
  rintro l ⟨hl,_⟩
  exact (cardinalComparison E H a a l k hl hk).2.mp
    ((cardinalComparison E H a a k k hk hk).2.mpr rfl)

theorem cantorPower : Specs.JointFoundations.FND02.cantorPower_type.{w} := by
  intro M _ E H a p hp
  have i : injectsInto E a p := by
    let q : Form (Option (Option (Fin 1))) := Core.unordered v1 v1 v0
    have hs (x y) : instanceRel E q (fun _ => a) x y ↔ twoSet E x x y := by
      let _ := interpret E
      simp only [q,instanceRel,Core.satisfies,Core.unordered,univClause,Formula.realize_iff,
        Formula.realize_sup,memReal,eqReal,Option.elim,twoSet]
    refine (buildInjection H a p (fun x y => twoSet E x x y) q (fun _ => a) hs ?_ ?_ ?_).1
    · intro x _
      obtain ⟨y,h⟩ := two H x x
      exact ⟨y,h,fun t ht => extSet H fun z => (ht z).trans (h z).symm⟩
    · intro x y hx h
      apply (hp y).mpr
      intro t ht
      exact (Or.elim ((h t).mp ht) id id : t = x).symm ▸ hx
    · intro x y z _ _ u t
      exact Or.elim ((t x).mp ((u x).mpr (.inl rfl))) id id
  have bad : ¬ ∃ f, graphOn E f a ∧ isRange E f p := by
    rintro ⟨f,hf,r⟩
    obtain ⟨d,hd⟩ := cut H a (fun x => ∃ y, graphValue E f x y ∧ ¬ E x y)
      (exist (Core.eval (↑₂ (0 : Fin 1)) v1 v0 ⊓ (Core.mem v1 v0).not)) (fun _ => f) (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,
          realEval,memReal,Option.elim])
    obtain ⟨x,hx⟩ := (r d).mp ((hp d).mpr fun t ht => ((hd t).mp ht).1)
    have xa := (hf.1.1 x).mpr ⟨d,hx⟩
    have n : ¬ E x d := by
      intro h
      obtain ⟨_,y,k,l⟩ := (hd x).mp h
      exact l ((hf.1.2 x xa).unique hx k ▸ h)
    exact n ((hd x).mpr ⟨xa,d,hx,n⟩)
  refine ⟨i,?_,bad⟩
  intro j
  obtain ⟨f,h,r,_⟩ := cantorBernstein E H a p i j
  exact bad ⟨f,h,r⟩

theorem infiniteInitialLimit : Specs.JointFoundations.FND02.infiniteInitialLimit_type.{w} := by
  intro M _ E H k o hk ho sub
  obtain ⟨z,hz,zero⟩ := ho.1.1
  refine ⟨fun h => h z (sub z hz),?_⟩
  rintro ⟨b,hb⟩
  have bk := (hb b).mpr (.inr rfl)
  have bo : ¬ E b o := by
    intro h
    obtain ⟨s,hs,ns⟩ := ho.1.2 b h
    exact noSelf H k ((nextEq H ns hb) ▸ sub s hs)
  have ob : setIncl E o b := by
    intro x hx
    rcases (hb x).mp (sub x hx) with lt | rfl
    · exact lt
    · exact (bo hx).elim
  let R := fun x y => (x = b ∧ y = z) ∨ (E x o ∧ Omega.nextSet E x y) ∨
    (x ≠ b ∧ ¬ E x o ∧ y = x)
  let v : Fin 3 → M := fun i => if i = 0 then b else if i = 1 then z else o
  let p : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
    ((Core.mem v1 (↑₂ 2) ⊓ Core.successor v1 v0) ⊔
      ((Core.eq v1 (↑₂ 0)).not ⊓ ((Core.mem v1 (↑₂ 2)).not ⊓ Core.eq v0 v1)))
  have hs (x y) : instanceRel E p v x y ↔ R x y := by
    let _ := interpret E
    simp only [p,instanceRel,Core.satisfies,Core.successor,univClause,Formula.realize_iff,
      Formula.realize_sup,Formula.realize_inf,Formula.realize_not,memReal,eqReal,Option.elim,
      R,Omega.nextSet,ne_eq]
    rfl
  have fn (x) (_ : E x k) : ∃! y, R x y := by
    by_cases e : x = b
    · subst x
      simp [R,bo]
    by_cases h : E x o
    · obtain ⟨s,_,ns⟩ := ho.1.2 x h
      simpa [R,e,h] using (show ∃! y, Omega.nextSet E x y from
        ⟨s,ns,fun _ t => nextEq H t ns⟩)
    · simp [R,e,h]
  have close {x y} (h : E x o) (t : Omega.nextSet E x y) : E y o := by
    obtain ⟨s,u,w⟩ := ho.1.2 x h
    exact nextEq H w t ▸ u
  have into (x y) (hx : E x k) (u : R x y) : E y b := by
    rcases u with ⟨_,rfl⟩ | ⟨h,t⟩ | ⟨e,_,rfl⟩
    · exact ob _ hz
    · exact ob y (close h t)
    · exact ((hb _).mp hx).resolve_right e
  have inj (x y t) (hx : E x k) (hy : E y k) (u : R x t) (w : R y t) : x = y := by
    rcases u with ⟨e,rfl⟩ | ⟨h,n⟩ | ⟨_,h,rfl⟩
    · rcases w with ⟨l,_⟩ | ⟨_,m⟩ | ⟨_,l,r⟩
      · exact e.trans l.symm
      · exact (zero y ((m y).mpr (.inr rfl))).elim
      · exact (l (r ▸ hz)).elim
    · rcases w with ⟨_,rfl⟩ | ⟨_,m⟩ | ⟨_,l,rfl⟩
      · exact (zero x ((n x).mpr (.inr rfl))).elim
      · rcases (m x).mp ((n x).mpr (.inr rfl)) with xy | e
        · rcases (n y).mp ((m y).mpr (.inr rfl)) with yx | e
          · exact (noSelf H x (hk.1.2.2.2.2 x hx y hy x hx ⟨xy,yx⟩)).elim
          · exact e.symm
        · exact e
      · exact (l (close h n)).elim
    · rcases w with ⟨_,r⟩ | ⟨l,m⟩ | ⟨_,_,r⟩
      · exact (h (r.symm ▸ hz)).elim
      · exact (h (close l m)).elim
      · exact r
  exact hk.2 b bk (cantorBernstein E H k b (buildInjection H k b R p v hs fn into inj).1
    (inclusionInjection H (hk.1.1 b bk)))

end JointFoundations.FND02

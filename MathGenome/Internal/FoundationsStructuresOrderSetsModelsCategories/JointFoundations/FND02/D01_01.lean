import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private buildInjection realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private PartialChoice.maximal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
open private Arithmetic.embF Arithmetic.Emb Arithmetic.realEmb from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

namespace Delta
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {A B D o a b r n i x : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private def injF (a b : α) : Form α := exist (Arithmetic.embF (some a) (some b) v0)

private theorem ri (a b : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (injF a b) s ↔ injectsInto E (s a) (s b) := by
  let _ := interpret E
  simp only [injF,existClause,Arithmetic.realEmb,Arithmetic.Emb,Option.elim,injectsInto]

private theorem add (H : modelsZF E) (a x : M) :
    ∃ b, ∀ t, E t b ↔ E t a ∨ t = x := by
  obtain ⟨s,hs⟩ := two H x x
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨b,hb⟩ := unionSet H p
  refine ⟨b,fun t => (hb t).trans ?_⟩
  unfold twoSet at hp hs
  simp only [hp,or_and_right,exists_or,exists_eq_left,hs,or_self]

private theorem small (H : modelsZF E) (ho : leastInductive E o)
    (h : ∀ a b, E a A → E b A → a = b) : injectsInto E A o := by
  obtain ⟨z,hz,_⟩ := ho.1.1
  exact (buildInjection H A o (fun _ y => y = z) (n := 1)
    (Core.eq v0 (↑₂ 0)) (fun _ => z) (fun _ _ => Iff.rfl)
    (fun _ _ => ⟨z,rfl,fun _ e => e⟩) (fun _ _ _ e => e.symm ▸ hz)
    (fun a b _ ha hb _ _ => h a b ha hb)).1

private theorem finiteSub (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (h : setIncl E r a) (hn : E n o) (e : sameSize E a n) :
    ∃ m, E m o ∧ sameSize E r m := by
  obtain ⟨k,⟨ck,_⟩,_⟩ := cardinalExists E H ac a
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac r
  have tr := omegaOrder E H o ho
  have on' : isOrdSet E n := ordOfTransitiveMembers H (tr.2 n hn).1
    (fun x hx => (tr.2 x (tr.1 n hn x hx)).1)
  have hk : E k o := by
    rcases (ordinalComparison E H k n ck.1 on').1 with u|u|u
    · exact tr.1 n hn k u
    · exact u.symm ▸ hn
    · exact (ck.2.2 n u e).elim
  refine ⟨m,?_,cm.2.1⟩
  rcases (cardinalComparison E H r a m k cm ck).1.mp (inclusionInjection H h) with u|u
  · exact tr.1 k hk m u
  · exact u.symm ▸ hk

private theorem cover (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hi : injectsInto E i o)
    (R : M → M → Prop) {k : ℕ} (F : Form (Option (Option (Fin k)))) (v : Fin k → M)
    (hs : ∀ x y, instanceRel E F v x y ↔ R x y)
    (fn : ∀ x, E x i → ∃! y, R x y)
    (ct : ∀ x y, E x i → R x y → injectsInto E y o)
    (all : ∀ a, E a A → ∃ x, E x i ∧ ∀ y, R x y → E a y) : injectsInto E A o := by
  obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H F v i (by simp only [hs]; exact fn)
  simp only [hs] at e
  obtain ⟨u,hu,c⟩ := boundedUnion E H ac o o (omegaInitial H ac ho) ho (fun _ h => h)
    i f hf hi (fun x y h => (e x y).mp h |>.elim (ct x y))
  refine injectionTrans H (inclusionInjection H ?_) c
  intro a ha
  obtain ⟨x,hx,l⟩ := all a ha
  obtain ⟨y,hy,_⟩ := fn x hx
  exact (hu a).mpr ⟨x,y,(e x y).mpr ⟨hx,hy⟩,l y hy⟩


private theorem slice (H : modelsZF E) (A : M) (P : M → Prop)
    {k : ℕ} (F : Form (Option (Fin k))) (v : Fin k → M)
    (hs : ∀ x, satisfies E F (fun j => j.elim x v) ↔ P x) :
    ∃! B, ∀ x, E x B ↔ E x A ∧ P x := by
  obtain ⟨B,h⟩ := cut H A P F v hs
  exact ⟨B,h,fun C g => extSet H fun x => (g x).trans (h x).symm⟩

private def Good (E : M → M → Prop) (A o n : M) :=
  ∃ B r, setIncl E B A ∧ ¬ injectsInto E B o ∧
    ∀ a, E a B → setIncl E r a ∧
      ∃ d, (∀ t, E t d ↔ E t a ∧ ¬ E t r) ∧ injectsInto E d n

private def goodF (A o n : α) : Form α :=
  exist (exist (Core.subset v1 (↑₂ A) ⊓ ((injF v1 (↑₂ o)).not ⊓
    Core.ball v1 (Core.subset v1 v0 ⊓ exist
      (univ ((Core.mem v0 v1).iff (Core.mem v0 v2 ⊓ (Core.mem v0 v3).not)) ⊓
        injF v0 (↑₄ n))))))

private theorem rg (A o n : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (goodF A o n) s ↔ Good E (s A) (s o) (s n) := by
  let _ := interpret E
  simp only [goodF,Core.subset,Core.ball,univClause,existClause,Formula.realize_inf,
    Formula.realize_not,Formula.realize_imp,Formula.realize_iff,ri,memReal,Option.elim,
    Good,setIncl]

private theorem start (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (unc : ¬ injectsInto E A o)
    (fin : ∀ a, E a A → ∃ n, E n o ∧ sameSize E a n) :
    ∃ n, E n o ∧ Good E A o n := by
  let R := fun n B => ∀ a, E a B ↔ E a A ∧ sameSize E a n
  have fn (n) : ∃! B, R n B := by
    exact slice H A (fun a => sameSize E a n) (k := 1)
      (equipotent v0 (some 0)) (fun _ => n) (fun _ => realSize _ _ _)
  by_cases q : ∀ n B, E n o → R n B → injectsInto E B o
  · exfalso
    apply unc
    refine cover H ac ho (inclusionInjection H (a := o) fun _ h => h) R (k := 1)
      (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ equipotent v0 v2)))
      (fun _ => A) ?_ (fun n _ => fn n) q ?_
    · intro n B
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
        memReal,realSize,Option.elim,R]
    · intro a ha
      obtain ⟨n,hn,e⟩ := fin a ha
      exact ⟨n,hn,fun B h => (h a).mpr ⟨ha,e⟩⟩
  push Not at q
  obtain ⟨n,B,hn,hB,u⟩ := q
  obtain ⟨z,_,hz⟩ := ho.1.1
  refine ⟨n,hn,B,z,fun a ha => ((hB a).mp ha).1,u,?_⟩
  intro a ha
  exact ⟨fun x hx => (hz x hx).elim,a,fun t => ⟨fun h => ⟨h,hz t⟩,And.left⟩,
    (sizeInjections H ((hB a).mp ha).2).1⟩



-- Redirect the last value of the injection to the position freed by x.
private theorem shrink (H : modelsZF E) {d c : M} (succ : nextSet E i n)
    (hd : injectsInto E d n) (hx : E x d) (sub : setIncl E c d) (out : ¬ E x c) :
    injectsInto E c i := by
  obtain ⟨f,hf,ran,j⟩ := hd
  obtain ⟨t,ht,_⟩ := hf.1.2 x hx
  let R := fun a b => (graphValue E f a i ∧ b = t) ∨ (graphValue E f a b ∧ b ≠ i)
  let F : Form (Option (Option (Fin 3))) :=
    (Core.eval (↑₂ 0) v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 2)) ⊔
    (Core.eval (↑₂ 0) v1 v0 ⊓ (Core.eq v0 (↑₂ 1)).not)
  let v : Fin 3 → M := fun k => if k = 0 then f else if k = 1 then i else t
  have hs (a b) : instanceRel E F v a b ↔ R a b := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,realEval,eqReal,Option.elim,R,ne_eq]
    rfl
  have ne (a) (ha : E a c) : ¬ graphValue E f a t :=
    fun h => out (j a x t h ht ▸ ha)
  refine (buildInjection H c i R F v hs ?_ ?_ ?_).1
  · intro a ha
    obtain ⟨y,hy,u⟩ := hf.1.2 a (sub a ha)
    by_cases e : y = i
    · subst y
      refine ⟨t,.inl ⟨hy,rfl⟩,?_⟩
      rintro b (⟨_,rfl⟩|⟨h,l⟩)
      · rfl
      · exact (l (u b h)).elim
    · refine ⟨y,.inr ⟨hy,e⟩,?_⟩
      rintro b (⟨h,_⟩|⟨h,_⟩)
      · exact (e (u i h).symm).elim
      · exact u b h
  · rintro a b ha (⟨h,rfl⟩|⟨h,l⟩)
    · exact ((succ b).mp (ran x b ht)).resolve_right (fun e => ne a ha (e.symm ▸ h))
    · exact ((succ b).mp (ran a b h)).resolve_right l
  · rintro a b z ha hb (⟨h,e⟩|⟨h,_⟩) (⟨g,e'⟩|⟨g,l⟩)
    · exact j a b i h g
    · exact (ne b hb (e ▸ g)).elim
    · exact (ne a ha (e' ▸ h)).elim
    · exact j a b z h g


private def Apart (E : M → M → Prop) (r D : M) :=
  ∀ a, E a D → ∀ b, E b D → ∀ x, E x a → E x b → a = b ∨ E x r

private theorem pack (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (B r : M) :
    ∃ D, setIncl E D B ∧ Apart E r D ∧
      ∀ a, E a B → ¬ E a D → ∃ b, E b D ∧ ∃ x, E x a ∧ E x b ∧ ¬ E x r := by
  obtain ⟨p,hp⟩ := power H B
  let F : Form (Option (Fin 1)) := Core.ball v0 (Core.ball v1 (Core.ball v1
    ((Core.mem v0 v1).imp (Core.eq v2 v1 ⊔ Core.mem v0 (↑₄ 0)))))
  obtain ⟨P,hP⟩ := cut H p (Apart E r) F (fun _ => r) (by
    intro d
    let _ := interpret E
    simp only [F,Core.satisfies,Core.ball,univClause,Formula.realize_imp,Formula.realize_sup,
      memReal,eqReal,Option.elim,Apart])
  simp only [hp] at hP
  obtain ⟨z,_,hz⟩ := ho.1.1
  obtain ⟨D,hD,maxi⟩ := PartialChoice.maximal H ((choiceEquivalences E H).2.2.mpr ac) P
    ⟨z,(hP z).mpr ⟨fun a h => (hz a h).elim,fun a h => (hz a h).elim⟩⟩ (by
      intro C sub chain
      obtain ⟨u,hu⟩ := unionSet H C
      refine ⟨u,(hP u).mpr ⟨?_,?_⟩,fun d hd a ha => (hu a).mpr ⟨d,hd,ha⟩⟩
      · intro a ha
        obtain ⟨d,hd,h⟩ := (hu a).mp ha
        exact ((hP d).mp (sub d hd)).1 a h
      · intro a ha b hb
        obtain ⟨d,hd,h⟩ := (hu a).mp ha
        obtain ⟨e,he,g⟩ := (hu b).mp hb
        rcases chain d hd e he with l|l
        · exact ((hP e).mp (sub e he)).2 a (l a h) b g
        · exact ((hP d).mp (sub d hd)).2 a h b (l b g))
  obtain ⟨sub,ap⟩ := (hP D).mp hD
  refine ⟨D,sub,ap,?_⟩
  intro a ha out
  by_contra bad
  have ok (b) (hb : E b D) (x) (h : E x a) (g : E x b) : E x r :=
    Classical.byContradiction fun l => bad ⟨b,hb,x,h,g,l⟩
  obtain ⟨d,hd⟩ := add H D a
  have eq := maxi d ((hP d).mpr ⟨by
    intro b hb
    rcases (hd b).mp hb with h|h
    · exact sub b h
    · exact h.symm ▸ ha,by
    intro b hb c hc x h g
    rcases (hd b).mp hb with u|u <;> rcases (hd c).mp hc with v|v
    · exact ap b u c v x h g
    · exact .inr (ok b u x (v ▸ g) h)
    · exact .inr (ok c v x (u ▸ h) g)
    · exact .inl (u.trans v.symm)⟩) (fun b hb => (hd b).mpr (.inl hb))
  exact out (eq.symm ▸ (hd a).mpr (.inr rfl))

private theorem both (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hb : injectsInto E B o) (hd : injectsInto E D o)
    (h : ∀ a, E a A → E a B ∨ E a D) : injectsInto E A o := by
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨s,hs,l⟩ := ho.1.2 z hz
  have ne : s ≠ z := fun e => noSelf H s (by
    have := (l z).mpr (.inr rfl)
    subst s
    exact this)
  let R := fun x y => (x = z ∧ y = B) ∨ (x ≠ z ∧ y = D)
  let F : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2))
  refine cover H ac ho (inclusionInjection H (a := o) fun _ h => h) R F
    (fun k => if k = 0 then z else if k = 1 then B else D) ?_ ?_ ?_ ?_
  · intro x y
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,eqReal,Option.elim,R,ne_eq]
    rfl
  · intro x _
    by_cases e : x = z
    · exact ⟨B,.inl ⟨e,rfl⟩,fun y g => (g.resolve_right fun l => l.1 e).2⟩
    · exact ⟨D,.inr ⟨e,rfl⟩,fun y g => (g.resolve_left fun l => e l.1).2⟩
  · rintro x y _ (⟨_,e⟩|⟨_,e⟩)
    · exact e.symm ▸ hb
    · exact e.symm ▸ hd
  · intro a ha
    rcases h a ha with g|g
    · exact ⟨z,hz,fun y t => (t.resolve_right fun l => l.1 rfl).2.symm ▸ g⟩
    · exact ⟨s,hs,fun y t => (t.resolve_left fun l => ne l.1).2.symm ▸ g⟩


private def Star (E : M → M → Prop) (B r x y : M) :=
  ∀ a, E a y ↔ E a B ∧ E x a ∧ ¬ E x r

private theorem largePack (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (unc : ¬ injectsInto E B o)
    (ct : ∀ a, E a B → injectsInto E a o)
    (rare : ∀ x y, Star E B r x y → injectsInto E y o) :
    ∃ D, setIncl E D B ∧ ¬ injectsInto E D o ∧ Apart E r D := by
  obtain ⟨D,sub,ap,hit⟩ := pack H ac ho B r
  refine ⟨D,sub,?_,ap⟩
  intro cd
  obtain ⟨U,hU⟩ := unionSet H D
  have cu : injectsInto E U o := by
    refine cover H ac ho cd (fun x y => y = x) (k := 1) (Core.eq v0 v1)
      (fun _ => D) (fun _ _ => Iff.rfl) (fun x _ => ⟨x,rfl,fun _ e => e⟩)
      (fun x y hx e => e.symm ▸ ct x (sub x hx)) ?_
    intro a ha
    obtain ⟨b,hb,h⟩ := (hU a).mp ha
    exact ⟨b,hb,fun _ e => e.symm ▸ h⟩
  obtain ⟨C,hC⟩ := cut H B (fun a => ¬ E a D) (k := 1)
    (Core.mem v0 (some 0)).not (fun _ => D) (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim])
  apply unc
  refine both H ac ho cd (D := C) ?_ (fun a ha =>
    (Classical.em (E a D)).imp_right fun h => (hC a).mpr ⟨ha,h⟩)
  let F : Form (Option (Option (Fin 2))) := univ
    ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓
      (Core.mem v2 v0 ⊓ (Core.mem v2 (↑₃ 1)).not)))
  refine cover H ac ho cu (Star E B r) F (fun k => if k = 0 then B else r)
    ?_ ?_ (fun x y _ => rare x y) ?_
  · intro x y
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,univClause,Formula.realize_iff,
      Formula.realize_inf,Formula.realize_not,memReal,Option.elim,Star]
    rfl
  · intro x _
    refine slice H B (fun a => E x a ∧ ¬ E x r) (k := 2)
      (Core.mem (some 0) v0 ⊓ (Core.mem (some 0) (some 1)).not)
      (fun k => if k = 0 then x else r) ?_
    intro a
    let _ := interpret E
    simp only [Core.satisfies,Formula.realize_inf,Formula.realize_not,memReal,Option.elim]
    rfl
  · intro a ha
    obtain ⟨h,g⟩ := (hC a).mp ha
    obtain ⟨b,hb,x,u,v,l⟩ := hit a h g
    exact ⟨x,(hU x).mpr ⟨b,hb,v⟩,fun y t => (t a).mpr ⟨h,u,l⟩⟩

private theorem decrease (H : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) (sub : setIncl E B A)
    (bound : ∀ a, E a B → setIncl E r a ∧
      ∃ d, (∀ t, E t d ↔ E t a ∧ ¬ E t r) ∧ injectsInto E d n)
    {y : M} (star : Star E B r x y) (unc : ¬ injectsInto E y o) :
    ∃ i, E i o ∧ E i n ∧ Good E A o i := by
  rcases (omegaOrder E H o ho).2 n hn |>.2.2.1 with z|⟨i,hi,s⟩
  · exfalso
    apply unc
    apply small H ho
    intro a _ ha _
    obtain ⟨h,u,v⟩ := (star a).mp ha
    obtain ⟨_,d,hd,f,hf,g,_⟩ := bound a h
    obtain ⟨w,hw,_⟩ := hf.1.2 x ((hd x).mpr ⟨u,v⟩)
    exact (z w (g x w hw)).elim
  obtain ⟨q,hq⟩ := add H r x
  refine ⟨i,hi,(s i).mpr (.inr rfl),y,q,fun a ha => sub a ((star a).mp ha).1,unc,?_⟩
  intro a ha
  obtain ⟨h,u,v⟩ := (star a).mp ha
  obtain ⟨l,d,hd,j⟩ := bound a h
  obtain ⟨c,hc⟩ := cut H a (fun t => ¬ E t q) (k := 1)
    (Core.mem v0 (some 0)).not (fun _ => q) (by
      intro t
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim])
  refine ⟨?_,c,hc,shrink H s j ((hd x).mpr ⟨u,v⟩) ?_ ?_⟩
  · intro t ht
    exact ((hq t).mp ht).elim (l t) (fun e => e.symm ▸ u)
  · intro t ht
    obtain ⟨m,g⟩ := (hc t).mp ht
    exact (hd t).mpr ⟨m,fun e => g ((hq t).mpr (.inl e))⟩
  · exact fun e => ((hc x).mp e).2 ((hq x).mpr (.inr rfl))


end Delta

open Delta in
theorem uncountableDeltaSystem : Specs.JointFoundations.FND02.uncountableDeltaSystem_type.{w} := by
  intro M _ E H ac o ho A unc fin
  -- Minimize the bound inside the model, by Separation and Foundation.
  obtain ⟨S,hS⟩ := cut H o (Good E A o) (k := 2)
    (goodF (some 0) (some 1) none) (fun k => if k = 0 then A else o)
    (fun _ => rg _ _ _ _)
  obtain ⟨m,hm,g⟩ := start H ac ho unc fin
  obtain ⟨n,hn,minimal⟩ := minimalMember H S ⟨m,(hS m).mpr ⟨hm,g⟩⟩
  obtain ⟨no,B,r,sub,u,bound⟩ := (hS n).mp hn
  have rare (x y) (h : Star E B r x y) : injectsInto E y o := by
    by_contra l
    obtain ⟨i,hi,lt,t⟩ := decrease H ho no sub bound h l
    exact minimal i ((hS i).mpr ⟨hi,t⟩) lt
  have ct (a) (ha : E a B) : injectsInto E a o := by
    obtain ⟨k,hk,e⟩ := fin a (sub a ha)
    exact injectionTrans H (sizeInjections H e).1 (inclusionInjection H
      ((omegaOrder E H o ho).1 k hk))
  obtain ⟨D,inc,ud,ap⟩ := largePack H ac ho u ct rare
  refine ⟨D,r,fun a ha => sub a (inc a ha),ud,?_,?_⟩
  · have ex : ∃ a, E a B := by
      by_contra h
      exact u (small H ho fun a _ ha _ => (h ⟨a,ha⟩).elim)
    obtain ⟨a,ha⟩ := ex
    obtain ⟨k,hk,e⟩ := fin a (sub a ha)
    exact finiteSub H ac ho (bound a ha).1 hk e
  · intro a b ha hb ne x
    exact ⟨fun h => ⟨(bound a (inc a ha)).1 x h,(bound b (inc b hb)).1 x h⟩,
      fun h => (ap a ha b hb x h.1 h.2).resolve_left ne⟩

end JointFoundations.FND02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TypeRecords

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
universe u v
namespace PC2D1.FND06.D01_09c2
variable {M : Type u} {W : World M}

theorem setExt [Nonempty M] (H : modelsZF W.r) {a b : M}
    (h : ∀ t, W.r t a ↔ W.r t b) : a = b :=
  (extensionalitySemantics W.r).mp (H _ ((memZF _).mpr (.inl rfl))) a b h

theorem absolute : Expected.absolute.{u,v} := by
  intro M N _ W U Z j hj n m p w a
  have H : modelsZF U.r := fun _ h => Z _ (.inr h)
  have mem (x y) : W.r x y ↔ U.r (j x) (j y) := by
    rw [hj]
    simp
  have two {x y t} (h : twoSet W.r x y t) : twoSet U.r (j x) (j y) (j t) := by
    intro z
    rw [hj]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ((h i).mp hi).imp (congrArg j) (congrArg j)
    · rintro (rfl|rfl)
      · exact ⟨_,(h _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(h _).mpr (.inr rfl),rfl⟩
  have pair (x y) : j (W.pair x y) = U.pair (j x) (j y) := by
    obtain ⟨s,hs,t,ht,h⟩ := W.pairs x y
    exact (pairExists U.r H _ _).unique ⟨_,two hs,_,two ht,two h⟩ (U.pairs _ _)
  have num (k) : j (W.num k) = U.num k := by
    induction k with
    | zero =>
      apply setExt H
      intro z
      rw [hj]
      simp [W.zero,U.zero]
    | succ k ih =>
      apply setExt H
      intro z
      rw [hj,U.succ,← ih,hj]
      simp only [W.succ, or_and_right, exists_or, exists_eq_left, eq_comm (a := z)]
  have vec (k) (x : Fin k → M) :
      j (vectorCode W k x) = vectorCode U k (fun i => j (x i)) := by
    induction k with
    | zero => exact num 0
    | succ k ih => rw [vectorCode,vectorCode,pair,ih]
  simp only [Elastic,Lower,code,pack,Function.comp_def,nameCode,mem,pair,num,vec,and_self]

/-- Locality of the two recursive calls, including the predecessor at a successor. -/
theorem localClauses {A B : M → Stage M} {η : M}
    (eq : ∀ ν, W.r ν η → A ν = B ν) (i j p c δ x κ : M) :
    (Internal.LowerClause W A η i j p c δ x ↔ Internal.LowerClause W B η i j p c δ x) ∧
    (Internal.ElasticClause W A η δ κ i x ↔ Internal.ElasticClause W B η δ κ i x) := by
  have ct (ν : M) (h : W.r ν η) (n k t : M) :
      Internal.completeType W A ν n k δ t = Internal.completeType W B ν n k δ t := by
    unfold Internal.completeType
    rw [eq ν h]
  have go {F G : M → Stage M} (e : ∀ ν, W.r ν η → ∀ n k t,
      Internal.completeType W F ν n k δ t = Internal.completeType W G ν n k δ t) :
      (Internal.LowerClause W F η i j p c δ x → Internal.LowerClause W G η i j p c δ x) ∧
      (Internal.ElasticClause W F η δ κ i x → Internal.ElasticClause W G η δ κ i x) := by
    constructor
    · rintro ⟨hi,hx,ν,τ,b,z,hν,hc,hr,hm⟩
      refine ⟨hi,hx,ν,τ,b,z,hν,hc,?_,hm⟩
      unfold Internal.Realizes
      rw [← e ν hν]
      exact hr
    · rintro ⟨hd,hk,hlt,ζ,hs,hδ,ht,f⟩
      have hz := (hs ζ).mpr (.inr rfl)
      refine ⟨hd,hk,hlt,ζ,hs,hδ,ht,?_⟩
      intro l hl hkl hld
      obtain ⟨E,a,b,d,g,h,t,r,s⟩ := f l hl hkl hld
      refine ⟨E,a,b,d,g,h,t,?_,?_⟩
      · unfold Internal.Realizes
        rw [← e ζ hz]
        exact r
      · rw [← e ζ hz]
        exact s
  have l := go ct
  have r := go (fun ν h n k t => (ct ν h n k t).symm)
  exact ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩

theorem irreflSet [Nonempty M] (H : modelsZF W.r) (a) : ¬ W.r a a := by
  obtain ⟨s,hs,_,_,_⟩ := W.pairs a a
  obtain ⟨x,hx,hm⟩ := (foundationSemantics W.r).mp
    (H _ ((memZF _).mpr (by simp))) s ⟨a,(hs a).mpr (.inl rfl)⟩
  have e := or_self_iff.mp ((hs x).mp hx)
  subst x
  exact fun h => hm a h hx

theorem pair_ne_zero (W : World M) (a b) : W.pair a b ≠ W.num 0 := by
  obtain ⟨s,_,_,_,h⟩ := W.pairs a b
  intro e
  exact W.zero s (e ▸ (h s).mpr (.inl rfl))

theorem succPred [Nonempty M] (H : modelsZF W.r) {j : M} {k : ℕ}
    (h : Internal.Succ W j (W.num (k+1))) : j = W.num k := by
  rcases (W.succ k j).mp ((h j).mpr (.inr rfl)) with a|a
  · rcases (h (W.num k)).mp ((W.succ k _).mpr (.inr rfl)) with b|b
    · have trans (i : ℕ) : ∀ x, W.r x (W.num i) → ∀ y, W.r y x → W.r y (W.num i) := by
        induction i with
        | zero => exact fun x hx => (W.zero x hx).elim
        | succ i ih =>
          intro x hx y hy
          apply (W.succ i y).mpr
          rcases (W.succ i x).mp hx with e|e
          · exact .inl (ih x e y hy)
          · exact .inl (e ▸ hy)
      exact (irreflSet H _ (trans k _ a _ b)).elim
    · exact b.symm
  · exact a

open TypeRecords.Internal in
theorem vecRead [Nonempty M] (H : modelsZF W.r) {n : ℕ} {t : M}
    (h : Vec W (W.num n) t) : ∃ x, t = vectorCode W n x := by
  induction n generalizing t with
  | zero =>
    obtain ⟨g,hg,step⟩ := h
    rcases step _ _ _ hg with ⟨_,e⟩ | ⟨j,a,b,s,_⟩
    · exact ⟨Fin.elim0,e⟩
    · exact (W.zero j ((s j).mpr (.inr rfl))).elim
  | succ n ih =>
    obtain ⟨g,hg,step⟩ := h
    rcases step _ _ _ hg with ⟨e,_⟩ | ⟨j,a,b,s,rfl,hb⟩
    · cases W.num_injective e
    have e := succPred H s
    subst j
    obtain ⟨x,rfl⟩ := ih (t := b) ⟨g,hb,step⟩
    exact ⟨Fin.cons a x,by simp [vectorCode]⟩

theorem getRead [Nonempty M] (H : modelsZF W.r) {n : ℕ} (x : Fin n → M)
    (i : Fin n) {y} (h : Internal.Get W (vectorCode W n x) (W.num i.val) y) :
    y = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨g,hg,step⟩ := h
    obtain ⟨a,b,e,hb⟩ := step _ _ _ hg
    rw [vectorCode] at e
    obtain ⟨rfl,rfl⟩ := W.pair_injective e
    rcases hb with ⟨e,rfl⟩ | ⟨j,s,hj⟩
    · rw [show i = 0 from Fin.ext (W.num_injective e)]
    · cases i using Fin.cases with
      | zero => exact (W.zero j ((s j).mpr (.inr rfl))).elim
      | succ i =>
        have e := succPred H (k := i.val) s
        subst j
        exact ih (fun a => x a.succ) i ⟨g,hj,step⟩

theorem numMem (W : World M) {i n : ℕ} (h : i < n) : W.r (W.num i) (W.num n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    exact (W.succ n _).mpr ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp ih (congrArg W.num))

theorem pairEq {a b c d} : W.pair a b = W.pair c d ↔ a = c ∧ b = d :=
  ⟨W.pair_injective,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem numEq {a b} : W.num a = W.num b ↔ a = b := W.num_injective.eq_iff

theorem evalFree {n κ δ x v y}
    (h : Internal.term W true (Internal.value W n κ δ x) (W.num 0) v y) :
    Internal.value W n κ δ x v y := by
  obtain ⟨g,hg,step⟩ := h
  rcases step _ _ _ hg with ⟨_,a⟩|⟨a,b,e,_⟩
  · exact a
  · exact (pair_ne_zero W a b e.symm).elim

theorem readLower {S : Stage M} {η n m p κ δ x w t}
    (h : Internal.truth W S η n κ δ x
      (W.pair (W.num 4) (W.pair n (W.pair m (W.pair p
        (W.pair (W.pair (W.num 3) w) (W.pair (W.pair (W.num 1) (W.num 0)) t))))))) :
    ∃ u, Internal.args W (Internal.term W true (Internal.value W n κ δ x) (W.num 0)) n t u ∧
      Internal.L W S n m p w δ u := by
  obtain ⟨g,hg,step⟩ := h
  rcases step _ _ _ hg with ⟨b,hb,sign⟩|⟨_,_,_,_,e,_⟩|⟨_,e,_⟩
  · have holds : Internal.holds W S b := sign.elim And.right
      (fun h => by cases W.num_injective h.1)
    rcases hb with ⟨e,_⟩|⟨k,v,r,y,z,hk,e,_⟩|⟨i,j,q,v,r,s,y,z,u,_,e,hy,hz,hu,rfl⟩|
      ⟨i,v,r,s,y,z,u,_,e,_⟩
    · exact (pair_ne_zero W _ _ e).elim
    · have ek := (W.pair_injective e).1
      rcases hk with rfl|rfl|rfl <;> cases W.num_injective ek
    · simp only [pairEq] at e
      obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
      have a := evalFree hy
      have d := evalFree hz
      simp [Internal.value,pairEq,numEq] at a d
      obtain ⟨_,rfl⟩ := a
      subst z
      refine ⟨u,hu,?_⟩
      simp [Internal.holds,pairEq,numEq] at holds
      exact holds
    · cases W.num_injective (W.pair_injective e).1
  · cases W.num_injective (W.pair_injective e).1
  · cases W.num_injective (W.pair_injective e).1

theorem readArgs [Nonempty M] (H : modelsZF W.r) {n : ℕ} {κ δ u} {x : Fin n → M}
    (h : Internal.args W
      (Internal.term W true (Internal.value W (W.num n) κ δ (vectorCode W n x)) (W.num 0))
      (W.num n) (vectorCode W n (fun i => W.pair (W.num 0) (W.num i.val))) u) :
    u = vectorCode W n x := by
  obtain ⟨z,rfl⟩ := vecRead H h.2.1
  suffices z = x by rw [this]
  funext i
  obtain ⟨v,y,hv,hy,he⟩ := h.2.2 _ (numMem W i.isLt)
  have a := getRead H _ i hv
  have b := getRead H _ i hy
  subst v y
  have e := evalFree he
  simp [Internal.value,pairEq,numEq] at e
  exact getRead H x i e.2

theorem realizeBelow {A : M → Stage M} (ha : Hierarchy W A)
    {η δ n m p τ d x} (ho : IsOrdinal W.r η)
    (h : Internal.L W (A η) n m p (Internal.pack W m τ d) δ x) :
    ∃ ν z, W.r ν η ∧ Internal.Realizes W A ν δ m z τ d ∧ Internal.Match W n p x z := by
  obtain ⟨_,_,_,_,_,ν,k,b,z,hν,e,r,t⟩ := ( (ha η ho).1 _ _ _ _ _ _).mp h
  simp only [Internal.pack,pairEq] at e
  obtain ⟨rfl,_,rfl⟩ := e
  exact ⟨ν,z,hν,r,t⟩

theorem lower : Expected.lower.{u} := by
  intro M _ W Z A ha η δ ho n m p w a x r h
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ht := ((r.lower_iff p w).mp h).2.2
  simp only [displayedTruth,code,nameCode,Function.comp_def] at ht
  obtain ⟨u,hu,hL⟩ := readLower ht
  rw [readArgs H hu] at hL
  obtain ⟨ν,z,hν,hr,hm⟩ := realizeBelow ha ho (m := W.num m) (τ := w.dom) (d := w.body) hL
  obtain ⟨t,rfl⟩ := vecRead H hr.2.2.2.1.2.1
  refine ⟨ν,t,hν,hr,?_⟩
  intro i
  obtain ⟨j,y,hj,hy,ht⟩ := hm _ (numMem W i.isLt)
  have e := getRead H _ i hj
  subst j
  exact (getRead H t (p i) ht).symm.trans (getRead H x i hy)

section
variable [Nonempty M] (H : modelsZF W.r)
include H

theorem ordinalInV {x η} (ho : IsOrdinal W.r η) (hx : W.r x η) : inV W x η := by
  have o : isOrdSet W.r η := (ordinalRealize W.r (fun _ => η) ()).2.1.mp ho
  obtain ⟨f,⟨hf,hv⟩,_⟩ := exactGraph W.r H (n := 0)
    (Core.eq none (some none)) Fin.elim0 η (fun i _ => ⟨i,rfl,fun _ h => h⟩)
  change ∀ i j, graphValue W.r f i j ↔ W.r i η ∧ j = i at hv
  refine ⟨ho,η,f,hx,hf,o.1,?_,x,(hv _ _).mpr ⟨hx,rfl⟩,hx⟩
  intro y b hy
  obtain ⟨h,rfl⟩ := (hv _ _).mp hy
  have oy := ordMember o h
  refine ⟨(ordinalRealize W.r (fun _ => b) ()).2.1.mpr oy,?_⟩
  intro t
  constructor
  · exact fun ht => ⟨t,t,ht,(hv _ _).mpr ⟨o.1 _ h _ ht,rfl⟩,.inr rfl⟩
  · rintro ⟨i,z,hi,hz,he⟩
    obtain ⟨_,rfl⟩ := (hv _ _).mp hz
    exact he.elim (oy.1 _ hi _) (fun e => e.symm ▸ hi)

theorem adjoin (g a : M) : ∃ d, ∀ z, W.r z d ↔ z = a ∨ W.r z g := by
  obtain ⟨s,hs,_,_,_⟩ := W.pairs a a
  obtain ⟨_,_,t,ht,_⟩ := W.pairs s g
  obtain ⟨d,hd⟩ := (unionSemantics W.r).mp (H _ ((memZF _).mpr (by simp))) t
  refine ⟨d,fun z => ?_⟩
  rw [hd]
  constructor
  · rintro ⟨u,hu,hz⟩
    rcases (ht u).mp hu with rfl|rfl
    · exact .inl (or_self_iff.mp ((hs z).mp hz))
    · exact .inr hz
  · rintro (rfl|h)
    · exact ⟨_,(ht _).mpr (.inl rfl),(hs _).mpr (.inl rfl)⟩
    · exact ⟨_,(ht _).mpr (.inr rfl),h⟩

theorem extendDerivation {F : (M → M → M → Prop) → M → M → M → Prop}
    (mono : ∀ J K : M → M → M → Prop, (∀ i j k, J i j k → K i j k) →
      ∀ i j k, F J i j k → F K i j k)
    {a b c : M}
    (g : M) (hg : ∀ i j k, W.r (W.pair i (W.pair j k)) g →
      F (fun x y z => W.r (W.pair x (W.pair y z)) g) i j k)
    (base : F (fun x y z => W.r (W.pair x (W.pair y z)) g) a b c) :
    Internal.derive W F a b c := by
  obtain ⟨d,hd⟩ := adjoin H g (W.pair a (W.pair b c))
  refine ⟨d,(hd _).mpr (.inl rfl),?_⟩
  intro i j k e
  apply mono (fun x y z => W.r (W.pair x (W.pair y z)) g) _ (fun x y z t => (hd _).mpr (.inr t))
  rcases (hd _).mp e with eq|old
  · simp only [pairEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact base
  · exact hg _ _ _ old

omit [Nonempty M] H in
theorem deriveAtom {F : (M → M → M → Prop) → M → M → M → Prop} {a b c}
    (h : ∀ J, F J a b c) : Internal.derive W F a b c := by
  obtain ⟨s,hs,_,_,_⟩ := W.pairs (W.pair a (W.pair b c)) (W.num 0)
  refine ⟨s,(hs _).mpr (.inl rfl),?_⟩
  intro i j k e
  have eq := or_self_iff.mp ((hs _).mp e)
  simp only [pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact h _

theorem vectorVec {n} (x : Fin n → M) : Internal.Vec W (W.num n) (vectorCode W n x) := by
  induction n with
  | zero => exact deriveAtom (fun _ => .inl ⟨rfl,rfl⟩)
  | succ n ih =>
    obtain ⟨g,hg,hs⟩ := ih (fun i => x i.succ)
    refine extendDerivation H ?_ g hs (.inr ⟨W.num n,x 0,_,W.succ n,rfl,hg⟩)
    rintro J K e i j k (a | ⟨l,u,v,h,r,t⟩)
    · exact .inl a
    · exact .inr ⟨l,u,v,h,r,e _ _ _ t⟩

theorem vectorGet {n} (x : Fin n → M) (i : Fin n) :
    Internal.Get W (vectorCode W n x) (W.num i.val) (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact deriveAtom (fun _ => ⟨x 0,_,rfl,.inl ⟨rfl,rfl⟩⟩)
    | succ i =>
      obtain ⟨g,hg,hs⟩ := ih (fun j => x j.succ) i
      refine extendDerivation H ?_ g hs ⟨x 0,_,rfl,.inr ⟨W.num i.val,W.succ _,hg⟩⟩
      rintro J K e a b c ⟨x,y,h,t|⟨l,r,u⟩⟩
      · exact ⟨x,y,h,.inl t⟩
      · exact ⟨x,y,h,.inr ⟨l,r,e _ _ _ u⟩⟩

theorem vectorArgs {n} (x y : Fin n → M) {R : M → M → Prop} (h : ∀ i, R (x i) (y i)) :
    Internal.args W R (W.num n) (vectorCode W n x) (vectorCode W n y) := by
  refine ⟨vectorVec H x,vectorVec H y,?_⟩
  intro i hi
  have enum (k) (hk : W.r i (W.num k)) : ∃ j : Fin k, W.num j.val = i := by
    induction k with
    | zero => exact (W.zero _ hk).elim
    | succ k ih =>
      rcases (W.succ k i).mp hk with h'|e
      · obtain ⟨j,hj⟩ := ih h'
        exact ⟨j.castSucc,hj⟩
      · exact ⟨Fin.last k,e.symm⟩
  obtain ⟨j,rfl⟩ := enum n hi
  exact ⟨_,_,vectorGet H x j,vectorGet H y j,h j⟩
end

theorem readElastic {S : Stage M} {η n κ δ x t}
    (h : Internal.truth W S η n κ δ x
      (W.pair (W.num 5) (W.pair n (W.pair (W.pair (W.num 1) (W.num 0))
        (W.pair (W.pair (W.num 2) (W.num 0)) t))))) :
    ∃ u, Internal.args W (Internal.term W true (Internal.value W n κ δ x) (W.num 0)) n t u ∧
      Internal.D W S n δ κ u := by
  obtain ⟨g,hg,step⟩ := h
  rcases step _ _ _ hg with ⟨b,hb,sign⟩|⟨_,_,_,_,e,_⟩|⟨_,e,_⟩
  · have holds : Internal.holds W S b := sign.elim And.right
      (fun h => by cases W.num_injective h.1)
    rcases hb with ⟨e,_⟩|⟨k,v,r,y,z,hk,e,_⟩|⟨i,j,q,v,r,s,y,z,u,_,e,_⟩|
      ⟨i,v,r,s,y,z,u,_,e,hy,hz,hu,rfl⟩
    · exact (pair_ne_zero W _ _ e).elim
    · have ek := (W.pair_injective e).1
      rcases hk with rfl|rfl|rfl <;> cases W.num_injective ek
    · cases W.num_injective (W.pair_injective e).1
    · simp only [pairEq] at e
      obtain ⟨_,rfl,rfl,rfl,rfl⟩ := e
      have a := evalFree hy
      have d := evalFree hz
      simp [Internal.value,pairEq,numEq] at a d
      subst y z
      refine ⟨u,hu,?_⟩
      simp [Internal.holds,pairEq,numEq] at holds
      exact holds
  · cases W.num_injective (W.pair_injective e).1
  · cases W.num_injective (W.pair_injective e).1

theorem baseTerm {eval : Bool} {R : M → M → Prop} {v y} (h : R v y) :
    Internal.term W eval R (W.num 0) v y :=
  deriveAtom (fun _ => .inl ⟨rfl,h⟩)

theorem elasticTest : Expected.elasticTest.{u} := by
  intro M _ W Z A ha η δ ho n a x r
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  rw [r.elastic_iff]
  simp only [displayedLegal,displayedTruth,code,nameCode,Function.comp_def]
  have law := (ha η ho).2 (W.num n) δ a.dom (vectorCode W n x)
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,hu,hd⟩ := readElastic h
    rw [readArgs H hu] at hd
    exact (law.mp hd).2.2.2
  intro h
  have hd := law.mpr ⟨r.2.2.1,ordinalInV H ho r.2.1,r.2.2.2.1,h⟩
  have hn := r.2.2.2.1.1
  let v := fun i : Fin n => W.pair (W.num 0) (W.num i.val)
  constructor
  · unfold Internal.legal Internal.rename
    refine deriveAtom ?_
    intro J
    refine .inl (.inr (.inr (.inr ⟨_,_,_,_,_,_,_,hn,rfl,?_,?_,?_,rfl⟩)))
    · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
    · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · exact vectorArgs H v v fun i => baseTerm
        (.inl ⟨_,numMem W i.isLt,rfl,_,rfl,rfl⟩)
  · unfold Internal.truth
    dsimp only
    refine deriveAtom ?_
    intro J
    refine .inl ⟨W.pair (W.num 5) (W.pair (W.num n)
      (W.pair δ (W.pair a.dom (vectorCode W n x)))),?_,.inl ⟨rfl,.inr (.inr ⟨_,rfl,hd⟩)⟩⟩
    refine .inr (.inr (.inr ⟨_,_,_,_,_,_,_,hn,rfl,?_,?_,?_,rfl⟩))
    · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
    · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · exact vectorArgs H v x fun i => baseTerm
        (.inl ⟨_,numMem W i.isLt,rfl,vectorGet H x i⟩)

section Definability
open JointFoundations.FND02.Reflection
variable [Nonempty M] {α : Type} (H : modelsZF W.r)
include H

theorem setInduction {P : M → Prop} (hd : D W.r (fun s : Unit → M => P (s ())))
    (step : ∀ a, (∀ x, W.r x a → P x) → P a) (a : M) : P a := by
  obtain ⟨_,b,_,_,tr,ha,minimal⟩ := singletonClosure W.r H a
  obtain ⟨n,p,v,hp⟩ := one (P := fun x => ¬P x) hd.neg
  obtain ⟨c,hc,_⟩ := exactSubset W.r H p v b
  simp_rw [hp] at hc
  by_contra h
  obtain ⟨i,hi,least⟩ := minimal c (fun t ht => ((hc t).mp ht).1) ⟨a,(hc a).mpr ⟨ha,h⟩⟩
  obtain ⟨ib,ih⟩ := (hc i).mp hi
  apply ih
  apply step
  intro x hx
  by_contra bad
  exact least x ((hc x).mpr ⟨tr _ ib _ hx,bad⟩) hx

theorem dpair (a b c : α) : D W.r (fun s => s c = W.pair (s a) (s b)) := by
  refine ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl a,.inl b,.inl c],fun s => ?_⟩
  refine (graphFormulas W.r ![s a,s b,s c] 0 1 2).1.trans ?_
  exact ⟨fun h => (pairExists W.r H _ _).unique h (W.pairs _ _),fun e => e.symm ▸ W.pairs _ _⟩

omit H in
theorem deq (E : M → M → Prop) (a b : α) : D E (fun s => s a = s b) :=
  ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl a,.inl b],fun _ => Iff.rfl⟩

omit H in
theorem dzero (W : World M) (a : α) : D W.r (fun s => s a = W.num 0) :=
  ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl a,.inr (W.num 0)],fun _ => Iff.rfl⟩

omit H in
theorem dor {E : M → M → Prop} {P Q : (α → M) → Prop}
    (p : D E P) (q : D E Q) : D E (fun s => P s ∨ Q s) :=
  (p.neg.and q.neg).neg.cong fun _ => by tauto

omit H in
theorem diff {E : M → M → Prop} {P Q : (α → M) → Prop}
    (p : D E P) (q : D E Q) : D E (fun s => P s ↔ Q s) :=
  ((p.imp q).and (q.imp p)).cong fun _ => iff_iff_implies_and_implies.symm

theorem dj (g i j k : α) : D W.r (fun s =>
    W.r (W.pair (s i) (W.pair (s j) (s k))) (s g)) := by
  have d : D W.r (fun s : α → M => ∃ y, y = W.pair (s j) (s k) ∧
      ∃ z, z = W.pair (s i) y ∧ W.r z (s g)) := by
    apply D.ex
    apply D.and
    · exact dpair H (some j) (some k) none
    apply D.ex
    exact (dpair H (some (some i)) (some none) none).and (D.mem _ none (some (some g)))
  exact d.cong fun _ => by simp

theorem djZero (g i j : α) : D W.r (fun s =>
    W.r (W.pair (s i) (W.pair (s j) (W.num 0))) (s g)) :=
  (dj H (some g) (some i) (some j) none).sub
    (fun a => a.elim (.inr (W.num 0)) Sum.inl)

local macro "codeLogic" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dj $h _ _ _ _
    | refine djZero $h _ _ _
    | refine dpair $h _ _ _
    | refine dzero _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem dGet (t i x : α) : D W.r (fun s => Internal.Get W (s t) (s i) (s x)) := by
  unfold Internal.Get Internal.derive Internal.Succ
  dsimp only
  codeLogic H

theorem dVec (n t : α) : D W.r (fun s => Internal.Vec W (s n) (s t)) := by
  unfold Internal.Vec Internal.derive Internal.Succ
  dsimp only
  codeLogic H

theorem uniquePred {i j s} (hs : Internal.Succ W i s) (hj : Internal.Succ W j s) : i = j := by
    rcases (hj i).mp ((hs i).mpr (.inr rfl)) with h|h
    · rcases (hs j).mp ((hj j).mpr (.inr rfl)) with r|r
      · obtain ⟨_,_,p,hp,_⟩ := W.pairs i j
        obtain ⟨q,hq,minimal⟩ := (foundationSemantics W.r).mp
          (H _ ((memZF _).mpr (by simp))) p ⟨i,(hp i).mpr (.inl rfl)⟩
        rcases (hp _).mp hq with rfl|rfl
        · exact (minimal _ r ((hp _).mpr (.inr rfl))).elim
        · exact (minimal _ h ((hp _).mpr (.inl rfl))).elim
      · exact r.symm
    · exact h

theorem getUnique {i t y z} (hy : Internal.Get W t i y) (hz : Internal.Get W t i z) :
    y = z := by
  suffices ∀ k a b c, Internal.Get W a k b → Internal.Get W a k c → b = c from
    this i t y z hy hz
  refine setInduction H ?_ ?_
  · repeat' first | refine dGet H _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro k ih a b c hb hc
  obtain ⟨g,hg,sg⟩ := hb
  obtain ⟨f,hf,sf⟩ := hc
  obtain ⟨x,u,rfl,h⟩ := sg _ _ _ hg
  obtain ⟨v,w,e,r⟩ := sf _ _ _ hf
  obtain ⟨rfl,rfl⟩ := W.pair_injective e
  rcases h with ⟨rfl,rfl⟩|⟨j,hj,hb⟩ <;> rcases r with ⟨ek,rfl⟩|⟨l,hl,hc⟩
  · rfl
  · exact (W.zero _ ((hl l).mpr (.inr rfl))).elim
  · subst k; exact (W.zero _ ((hj j).mpr (.inr rfl))).elim
  · have e := uniquePred H hj hl
    subst l
    exact ih j ((hj j).mpr (.inr rfl)) _ _ _ ⟨g,hb,sg⟩ ⟨f,hc,sf⟩

theorem natFacts {n} (hn : Internal.NatCode W n) :
    ∃ o, Omega.leastInductive W.r o ∧ W.r n o := by
  obtain ⟨o,ho,h⟩ := hn
  exact ⟨o,(UP.omegaReal _).mp ho,h⟩

theorem getTail {a t s i y} (hs : Internal.Succ W i s)
    (h : Internal.Get W (W.pair a t) s y) : Internal.Get W t i y := by
  obtain ⟨g,hg,step⟩ := h
  obtain ⟨u,v,e,hv⟩ := step _ _ _ hg
  obtain ⟨rfl,rfl⟩ := W.pair_injective e
  rcases hv with ⟨rfl,_⟩|⟨j,hj,h⟩
  · exact (W.zero _ ((hs i).mpr (.inr rfl))).elim
  have eq := uniquePred H hs hj
  subst j
  exact ⟨g,h,step⟩

omit H in
theorem dparam (a : α) (o : M) : D W.r (fun s => W.r (s a) o) :=
  (D.mem W.r true false).sub (fun i => if i then .inl a else .inr o)

theorem vecExt {n x y} (hn : Internal.NatCode W n)
    (hx : Internal.Vec W n x) (hy : Internal.Vec W n y)
    (same : ∀ i, W.r i n → ∃ z, Internal.Get W x i z ∧ Internal.Get W y i z) : x = y := by
  obtain ⟨o,ho,hno⟩ := natFacts H hn
  have facts := omegaOrder W.r H o ho
  suffices ∀ k, W.r k o → ∀ a b, Internal.Vec W k a → Internal.Vec W k b →
      (∀ i, W.r i k → ∃ z, Internal.Get W a i z ∧ Internal.Get W b i z) → a = b from
    this n hno x y hx hy same
  refine setInduction H ?_ ?_
  · apply D.imp
    · exact dparam () o
    repeat' first | refine dGet H _ _ _ | refine dVec H _ _ | refine deq _ _ _
                  | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk a b ha hb eq
  obtain ⟨g,hg,sg⟩ := ha
  obtain ⟨f,hf,sf⟩ := hb
  rcases sg _ _ _ hg with ⟨rfl,rfl⟩|⟨j,u,t,hj,rfl,ht⟩
  · rcases sf _ _ _ hf with ⟨_,rfl⟩|⟨l,_,_,hl,_⟩
    · rfl
    · exact (W.zero _ ((hl l).mpr (.inr rfl))).elim
  rcases sf _ _ _ hf with ⟨rfl,_⟩|⟨l,v,r,hl,rfl,hr⟩
  · exact (W.zero _ ((hj j).mpr (.inr rfl))).elim
  have e := uniquePred H hj hl
  subst l
  have jk := (hj j).mpr (.inr rfl)
  have jo := facts.1 _ hk _ jk
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have ze : z = W.num 0 := setExt H (fun i => iff_of_false (empty i) (W.zero i))
  subst z
  have zk : W.r (W.num 0) k := by
    rcases (facts.2 j jo).2.2.2.1 _ hz with e|e|e
    · exact (hj _).mpr (.inl e)
    · exact (hj _).mpr (.inr e)
    · exact (W.zero _ e).elim
  obtain ⟨w,hw,hw'⟩ := eq _ zk
  have head (d a) : Internal.Get W (W.pair d a) (W.num 0) d :=
    deriveAtom (fun _ => ⟨d,a,rfl,.inl ⟨rfl,rfl⟩⟩)
  have uv := (getUnique H (head _ _) hw).trans (getUnique H hw' (head _ _))
  rw [uv]
  apply congrArg (W.pair v)
  refine ih j jk jo t r ⟨g,ht,sg⟩ ⟨f,hr,sf⟩ ?_
  intro i hi
  obtain ⟨s,_,hs,gap⟩ := (facts.2 i (facts.1 _ jo _ hi)).2.2.2.2
  have sk := (hj s).mpr (((gap j jo).mp hi).symm)
  obtain ⟨d,h₁,h₂⟩ := eq _ sk
  exact ⟨d,getTail H hs h₁,getTail H hs h₂⟩
end Definability

theorem lowerInternal : Expected.lowerInternal.{u} := by
  intro M _ W Z A ha η δ ho n m p τ d κ b x r h
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨_,_,t,lab,mem⟩ := h
  obtain ⟨u,args,hL⟩ := readLower (r.mem_iff.mp mem).2
  have e : u = x := by
    refine vecExt H r.2.2.2.1.1 args.2.1 r.2.2.2.1.2.1 ?_
    intro i hi
    obtain ⟨v,y,hv,hy,ev⟩ := args.2.2 i hi
    have eq := getUnique H hv (lab.2 i hi)
    subst v
    have val := evalFree ev
    simp [Internal.value,pairEq,numEq] at val
    exact ⟨y,hy,val.2⟩
  subst u
  exact realizeBelow ha ho hL

theorem numIndex {n : ℕ} {i} (hi : W.r i (W.num n)) : ∃ k : Fin n, W.num k.val = i := by
  induction n with
  | zero => exact (W.zero _ hi).elim
  | succ n ih =>
    rcases (W.succ n i).mp hi with h|e
    · obtain ⟨k,rfl⟩ := ih h
      exact ⟨k.castSucc,rfl⟩
    · exact ⟨Fin.last n,e.symm⟩

theorem numNat [Nonempty M] (H : modelsZF W.r) (n : ℕ) : Internal.NatCode W (W.num n) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists W.r H
  refine ⟨o,(UP.omegaReal _).mpr ho,?_⟩
  induction n with
  | zero =>
    obtain ⟨z,hz,empty⟩ := ho.1.1
    rwa [← setExt H (a := z) (b := W.num 0) (fun i => iff_of_false (empty i) (W.zero i))]
  | succ n ih =>
    obtain ⟨s,hs,e⟩ := ho.1.2 _ ih
    rwa [← setExt H (a := s) (b := W.num (n+1)) (fun i => (e i).trans (W.succ n i).symm)]

theorem injectionValid [Nonempty M] (H : modelsZF W.r) {n m : ℕ} (p : Fin n ↪ Fin m) :
    Internal.Inj W (W.num n) (W.num m) (injectionCode W p) := by
  let x := fun i => W.num (p i).val
  refine ⟨numNat H n,numNat H m,vectorVec H x,?_,?_⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := numIndex hi
    exact ⟨_,vectorGet H x k,numMem W (p k).isLt⟩
  · intro i j y hi hj h g
    obtain ⟨k,rfl⟩ := numIndex hi
    obtain ⟨l,rfl⟩ := numIndex hj
    have e : p k = p l := Fin.ext (W.num_injective ((getRead H x k h).symm.trans (getRead H x l g)))
    rw [p.injective e]

theorem subtupleSpecialization (h : Expected.subtuple.{u}) : Expected.restrictSlots.{u} := by
  intro M _ W Z A η δ n m p a z r
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  refine h W Z A η δ _ _ _ _ _ _ _ r (injectionValid H p) (vectorVec H (z ∘ p)) ?_
  intro i hi
  obtain ⟨k,rfl⟩ := numIndex hi
  exact ⟨_,_,vectorGet H (fun i => W.num (p i).val) k,vectorGet H (z ∘ p) k,vectorGet H z (p k)⟩

section Rank
open JointFoundations.FND02.Reflection
variable [Nonempty M] {α : Type} (H : modelsZF W.r)
include H

omit H in
theorem drel (r : BinaryForm (Fin 0)) (x y : α) :
    D W.r (fun s => instanceRel W.r r Fin.elim0 (s x) (s y)) := by
  refine ⟨_,inferInstance,r,fun i => .inl (i.elim y (fun j => j.elim x Fin.elim0)),?_⟩
  intro s
  unfold instanceRel
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  · exact Fin.elim0 i

omit H in
theorem dgraph (f : M) (i j : α) :
    D W.r (fun s => graphValue W.r f (s i) (s j)) :=
  (graphD W.r none (some i) (some j)).sub (fun a => a.elim (.inr f) Sum.inl)

theorem inVIff {r q : BinaryForm (Fin 0)}
    (V : Core.hierarchy W.r (instanceRel W.r r Fin.elim0) (instanceRel W.r q Fin.elim0))
    {κ K} (hK : instanceRel W.r q Fin.elim0 κ K) (x) :
    inV W x κ ↔ W.r x K := by
  have rank := V.1
  have eq := (V.2.2.2.1 κ K hK).2.2.2.2.2
  constructor
  · rintro ⟨_,a,f,hx,hf,tr,step,b,hb,hlt⟩
    have agree : ∀ y z, graphValue W.r f y z → instanceRel W.r r Fin.elim0 y z := by
      refine setInduction H ?_ ?_
      · apply D.all
        exact (dgraph f (some ()) none).imp (drel r (some ()) none)
      intro y ih z hz
      obtain ⟨w,hw⟩ := (rank.1 y).exists
      suffices z = w by rwa [this]
      have ya := (hf.1.1 y).mpr ⟨z,hz⟩
      apply setExt H
      intro t
      rw [(step y z hz).2,(rank.2 y w hw).2.1]
      constructor
      · rintro ⟨i,u,hi,hu,ht⟩
        exact ⟨i,hi,u,ih i hi u hu,ht⟩
      · rintro ⟨i,hi,u,hu,ht⟩
        obtain ⟨v,hv⟩ := (hf.1.1 i).mp (tr y ya i hi)
        have e := (rank.1 i).unique hu (ih i hi v hv)
        subst u
        exact ⟨i,v,hi,hv,ht⟩
    exact (eq x b (agree x b hb)).mpr hlt
  intro hx
  obtain ⟨_,a,_,_,tr,ha,_⟩ := singletonClosure W.r H x
  obtain ⟨f,⟨hf,fg⟩,_⟩ := exactGraph W.r H r Fin.elim0 a (fun y _ => rank.1 y)
  obtain ⟨b,hb⟩ := (rank.1 x).exists
  have op := V.2.1 κ K hK
  refine ⟨(ordinalRealize W.r (fun _ => κ) ()).2.1.mpr op,a,f,ha,hf,tr,?_,
    b,(fg x b).mpr ⟨ha,hb⟩,(eq x b hb).mp hx⟩
  intro y z hz
  obtain ⟨ya,rz⟩ := (fg y z).mp hz
  obtain ⟨oz,h,_⟩ := rank.2 y z rz
  refine ⟨(ordinalRealize W.r (fun _ => z) ()).2.1.mpr oz,?_⟩
  intro t
  rw [h]
  constructor
  · rintro ⟨i,hi,u,hu,ht⟩
    exact ⟨i,u,hi,(fg i u).mpr ⟨tr _ ya _ hi,hu⟩,ht⟩
  · rintro ⟨i,u,hi,hu,ht⟩
    exact ⟨i,hi,u,((fg i u).mp hu).2,ht⟩

structure ClosedLevel (W : World M) (κ K : M) : Prop where
  level : ∀ x, inV W x κ ↔ W.r x K
  trans : Core.transSet W.r K
  nat : ∀ {n}, Internal.NatCode W n → W.r n K
  pair : ∀ {a b}, W.r a K → W.r b K → W.r (W.pair a b) K

theorem closedLevel {κ} (h : Domain W κ) : ∃ K, ClosedLevel W κ K := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  have O := (ordinalRealize W.r (fun _ => κ) ()).2.1.mp h.1
  obtain ⟨K,hK⟩ := (V.2.2.1 κ O).exists
  have lvl := inVIff H V hK
  have R := V.1
  have eq := (V.2.2.2.1 κ K hK).2.2.2.2.2
  have two {a b c} (hc : twoSet W.r a b c) (ha : W.r a K) (hb : W.r b K) : W.r c K := by
    obtain ⟨i,hi⟩ := (R.1 a).exists
    obtain ⟨j,hj⟩ := (R.1 b).exists
    obtain ⟨l,hl⟩ := (R.1 c).exists
    have ik := (eq _ _ hi).mp ha
    have jk := (eq _ _ hj).mp hb
    have bound : ∃ d, W.r d κ ∧ W.r i d ∧ W.r j d := by
      rcases (ordinalComparison W.r H i j (ordMember O ik) (ordMember O jk)).1 with e|e|e
      · obtain ⟨d,hd,hk⟩ := h.2.2 j jk
        exact ⟨d,hk,(ordMember O hk).1 j hd i e,hd⟩
      · obtain ⟨d,hd,hk⟩ := h.2.2 i ik
        exact ⟨d,hk,hd,e ▸ hd⟩
      · obtain ⟨d,hd,hk⟩ := h.2.2 i ik
        exact ⟨d,hk,hd,(ordMember O hk).1 i hd j e⟩
    obtain ⟨d,hk,id',jd⟩ := bound
    have od := ordMember O hk
    have sub : setIncl W.r l d := by
      apply ((R.2 c l hl).2.2.2 d od).mpr
      intro t ht z hz
      rcases (hc _).mp ht with rfl|rfl
      · rwa [(R.1 _).unique hz hi]
      · rwa [(R.1 _).unique hz hj]
    apply (eq _ _ hl).mpr
    rcases (ordinalComparison W.r H l d (R.2 _ _ hl).1 od).2.2.2.1.mp sub with lt|e
    · exact O.1 _ hk _ lt
    · rwa [e]
  refine ⟨K,lvl,(V.2.2.2.1 _ _ hK).1,?_,?_⟩
  · intro n hn
    obtain ⟨o,ho,hno⟩ := natFacts H hn
    obtain ⟨w,hw,wk⟩ := h.2.1
    exact (lvl n).mp (ordinalInV H h.1 (O.1 _ wk _ (ho.2 _ ((UP.omegaReal _).mp hw).1 _ hno)))
  · intro a b ha hb
    obtain ⟨s,hs,t,ht,e⟩ := W.pairs a b
    exact two e (two hs ha ha) (two ht ha hb)

theorem vecBound {κ K n t} (C : ClosedLevel W κ K) (hn : Internal.NatCode W n)
    (ht : Internal.Vec W n t)
    (all : ∀ i, W.r i n → ∃ y, Internal.Get W t i y ∧ W.r y K) : W.r t K := by
  obtain ⟨o,ho,hno⟩ := natFacts H hn
  have facts := omegaOrder W.r H o ho
  suffices ∀ k, W.r k o → ∀ a, Internal.Vec W k a →
      (∀ i, W.r i k → ∃ y, Internal.Get W a i y ∧ W.r y K) → W.r a K from
    this n hno t ht all
  refine setInduction H ?_ ?_
  · repeat' first | refine dGet H _ _ _ | refine dVec H _ _ | refine dparam _ _
                  | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk a ha vals
  obtain ⟨g,hg,sg⟩ := ha
  rcases sg _ _ _ hg with ⟨_,rfl⟩|⟨j,u,b,hj,rfl,hb⟩
  · exact C.nat (numNat H 0)
  have jk := (hj j).mpr (.inr rfl)
  have jo := facts.1 _ hk _ jk
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have ze : z = W.num 0 := setExt H (fun i => iff_of_false (empty i) (W.zero i))
  subst z
  have zk : W.r (W.num 0) k := by
    rcases (facts.2 j jo).2.2.2.1 _ hz with e|e|e
    · exact (hj _).mpr (.inl e)
    · exact (hj _).mpr (.inr e)
    · exact (W.zero _ e).elim
  obtain ⟨w,hw,hK⟩ := vals _ zk
  have head : Internal.Get W (W.pair u b) (W.num 0) u :=
    deriveAtom (fun _ => ⟨u,b,rfl,.inl ⟨rfl,rfl⟩⟩)
  refine C.pair ((getUnique H hw head) ▸ hK) (ih j jk jo b ⟨g,hb,sg⟩ ?_)
  intro i hi
  obtain ⟨s,_,hs,gap⟩ := (facts.2 i (facts.1 _ jo _ hi)).2.2.2.2
  have sk := (hj s).mpr (((gap j jo).mp hi).symm)
  obtain ⟨d,h₁,h₂⟩ := vals _ sk
  exact ⟨d,getTail H hs h₁,h₂⟩

/-- Induction on the middle coordinate of an internal table. The recursive
arguments are components of a pair or of its right-hand pair. -/
theorem tableBound (g K : M)
    (step : ∀ x, (∀ a b, x = W.pair a b →
      (∀ i j, W.r (W.pair i (W.pair b j)) g → W.r b K) ∧
        ∀ c d, b = W.pair c d →
          (∀ i j, W.r (W.pair i (W.pair c j)) g → W.r c K) ∧
          (∀ i j, W.r (W.pair i (W.pair d j)) g → W.r d K)) →
      ∀ i j, W.r (W.pair i (W.pair x j)) g → W.r x K)
    (x i j : M) (e : W.r (W.pair i (W.pair x j)) g) : W.r x K := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have R := (hier W.r H Fin.elim0).1
  let rank := instanceRel W.r r (Fin.elim0 : Fin 0 → M)
  have lt {a b u v} (h : W.r a b) (ha : rank a u) (hb : rank b v) : W.r u v :=
    ((R.2 b v hb).2.1 u).mpr ⟨a,h,u,ha,.inr rfl⟩
  have pairLt {a b u v} (ha : rank (W.pair a b) v) (hb : rank a u ∨ rank b u) :
      W.r u v := by
    obtain ⟨_,_,t,ht,p⟩ := W.pairs a b
    obtain ⟨w,hw⟩ := (R.1 t).exists
    apply (R.2 _ _ ha).1.1 w (lt ((p _).mpr (.inr rfl)) hw ha) u
    exact hb.elim (fun h => lt ((ht _).mpr (.inl rfl)) h hw)
      (fun h => lt ((ht _).mpr (.inr rfl)) h hw)
  obtain ⟨v,hv⟩ := (R.1 x).exists
  suffices ∀ u y, rank y u → ∀ a b, W.r (W.pair a (W.pair y b)) g → W.r y K from
    this v x hv i j e
  refine setInduction H ?_ ?_
  · have tab {α : Type} (a b c : α) : D W.r (fun s => W.r (W.pair (s a) (W.pair (s b) (s c))) g) :=
      (dj H none (some a) (some b) (some c)).sub (fun i => i.elim (.inr g) Sum.inl)
    repeat' first | refine drel r _ _ | refine tab _ _ _ | refine dparam _ _
                  | apply D.all | apply D.imp
  intro u ih y hy
  apply step
  rintro a b rfl
  obtain ⟨w,hw⟩ := (R.1 b).exists
  have wu := pairLt hy (.inr hw)
  refine ⟨ih _ wu _ hw,?_⟩
  rintro c d rfl
  obtain ⟨l,hl⟩ := (R.1 c).exists
  obtain ⟨m,hm⟩ := (R.1 d).exists
  have tr := (R.2 _ _ hy).1.1 w wu
  exact ⟨ih l (tr l (pairLt hw (.inl hl))) c hl,ih m (tr m (pairLt hw (.inr hm))) d hm⟩

theorem termBound {κ K n s v y} (C : ClosedLevel W κ K) (hn : Internal.NatCode W n)
    (h : Internal.term W false (Internal.free W n κ none none) s v y) : W.r v K := by
  obtain ⟨g,hg,step⟩ := h
  refine tableBound H g K ?_ v s y hg
  intro x ih a b he
  have num (k) := C.nat (numNat H k)
  rcases step _ _ _ he with ⟨_,f⟩|⟨u,t,_,br⟩
  · rcases f with ⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨z,hz,rfl,_⟩
    · exact C.pair (num 0) (C.trans _ (C.nat hn) _ hi)
    · exact C.pair (num 1) (num 0)
    · exact C.pair (num 2) (num 0)
    · exact C.pair (num 3) ((C.level z).mp hz)
  · rcases br with ⟨rfl,_⟩|⟨i,j,rfl,hij,_⟩
    · exact num 0
    · exact C.pair (num 1) ((ih _ _ rfl).1 t j hij)

theorem atomBound {κ K n s c b} (C : ClosedLevel W κ K) (hn : Internal.NatCode W n)
    (h : Internal.atom W (Internal.term W false (Internal.free W n κ none none) s) c b) :
    W.r c K := by
  have num (k) := C.nat (numNat H k)
  have args {i t u} (hi : Internal.NatCode W i)
      (a : Internal.args W (Internal.term W false (Internal.free W n κ none none) s) i t u) :
      W.r t K := by
    refine vecBound H C hi a.1 ?_
    intro k hk
    obtain ⟨v,y,hv,_,hy⟩ := a.2.2 k hk
    exact ⟨v,hv,termBound H C hn hy⟩
  rcases h with ⟨rfl,_⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,_⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,_⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,_⟩
  · exact num 0
  · refine C.pair ?_ (C.pair (termBound H C hn hv) (termBound H C hn hw))
    rcases tag with rfl|rfl|rfl <;> apply num
  · have small : W.r p K := by
      refine vecBound H C hp.1 hp.2.2.1 ?_
      intro k hk
      obtain ⟨l,hl,lt⟩ := hp.2.2.2.1 k hk
      exact ⟨l,hl,C.trans _ (C.nat hp.2.1) _ lt⟩
    exact C.pair (num 4) (C.pair (C.nat hp.1) (C.pair (C.nat hp.2.1)
      (C.pair small (C.pair (termBound H C hn hv)
        (C.pair (termBound H C hn hw) (args hp.1 hx))))))
  · exact C.pair (num 5) (C.pair (C.nat hi) (C.pair (termBound H C hn hv)
      (C.pair (termBound H C hn hw) (args hi hx))))

theorem legalBound {κ K n c} (C : ClosedLevel W κ K) (hn : Internal.NatCode W n)
    (h : Internal.legal W n κ c) : W.r c K := by
  obtain ⟨g,hg,step⟩ := h
  refine tableBound H g K ?_ c _ _ hg
  intro x ih s b he
  rcases step _ _ _ he with a|⟨i,j,u,v,rfl,_,hu,hv⟩|⟨i,j,rfl,_,hij⟩
  · exact atomBound H C hn a
  · obtain ⟨p,q⟩ := (ih _ _ rfl).2 _ _ rfl
    exact C.pair (C.nat (numNat H 6)) (C.pair (p _ _ hu) (q _ _ hv))
  · exact C.pair (C.nat (numNat H 7)) ((ih _ _ rfl).1 _ _ hij)
end Rank

theorem ranks : Expected.ranks.{u} := by
  intro M _ W Z n κ b recd
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨K,C⟩ := closedLevel H recd.2.1
  have bound (c) (hc : W.r c b) := (C.level c).mpr (legalBound H C recd.1 (recd.2.2 c hc))
  refine ⟨bound,?_⟩
  intro l hl hkl
  obtain ⟨L,D⟩ := closedLevel H hl
  apply (D.level _).mpr
  refine D.pair ((D.level _).mp (ordinalInV H hl.1 hkl)) (D.pair (D.nat recd.1) ?_)
  apply (D.level _).mp
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  have ol := (ordinalRealize W.r (fun _ => l) ()).2.1.mp hl.1
  have ok := ordMember ol hkl
  obtain ⟨U,hu⟩ := (V.2.2.1 κ ok).exists
  obtain ⟨T,ht⟩ := (V.2.2.1 l ol).exists
  obtain ⟨z,hz⟩ := (V.1.1 b).exists
  have incl : setIncl W.r z κ := by
    apply ((V.1.2 b z hz).2.2.2 κ ok).mpr
    intro c hc t h
    exact ((V.2.2.2.1 _ _ hu).2.2.2.2.2 c t h).mp ((inVIff H V hu c).mp (bound c hc))
  apply (inVIff H V ht _).mpr
  apply ((V.2.2.2.1 _ _ ht).2.2.2.2.2 b z hz).mpr
  rcases (ordinalComparison W.r H z κ (V.1.2 _ _ hz).1 ok).2.2.2.1.mp incl with lt|e
  · exact ol.1 _ hkl _ lt
  · rwa [e]

section Syntax
open JointFoundations.FND02.Reflection
variable [Nonempty M] {α : Type} (H : modelsZF W.r)

def DefTerm (W : World M) (f : (α → M) → M) :=
  ∀ {β : Type} (r : α → β) (z : β), D W.r (fun s => s z = f (s ∘ r))

theorem tvar (i : α) : DefTerm W (fun s => s i) :=
  fun r z => deq _ z (r i)

theorem tconst (c : M) : DefTerm (α := α) W (fun _ => c) :=
  fun _ z => (deq W.r true false).sub (fun i => if i then .inl z else .inr c)

include H in
theorem tpair {f g : (α → M) → M} (p : DefTerm W f) (q : DefTerm W g) :
    DefTerm W (fun s => W.pair (f s) (g s)) := by
  intro β r z
  have d : D W.r (fun s : β → M => ∃ x, x = f (s ∘ r) ∧
      ∃ y, y = g (s ∘ r) ∧ s z = W.pair x y) := by
    apply D.ex
    apply D.and
    · exact p (some ∘ r) none
    apply D.ex
    exact (q (some ∘ some ∘ r) none).and (dpair H (some none) none (some (some z)))
  exact d.cong fun _ => by simp

theorem teq {f : (α → M) → M} (i : α) (h : DefTerm W f) :
    D W.r (fun s => s i = f s) := h id i

theorem tmem {f : (α → M) → M} (i : α) (h : DefTerm W f) :
    D W.r (fun s => W.r (f s) (s i)) := by
  have d : D W.r (fun s => ∃ x, x = f s ∧ W.r x (s i)) := by
    apply D.ex
    exact (h some none).and (D.mem _ none (some i))
  exact d.cong fun _ => by simp

include H

theorem dInV (x k : α) : D W.r (fun s => inV W (s x) (s k)) := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  have d : D W.r (fun s => ∃ a, instanceRel W.r q Fin.elim0 (s k) a ∧ W.r (s x) a) := by
    apply D.ex
    exact (drel q (some k) none).and (D.mem _ (some x) none)
  apply d.cong
  intro s
  constructor
  · rintro ⟨a,ha,hx⟩
    exact (inVIff H V ha _).mpr hx
  · intro hx
    obtain ⟨a,ha⟩ := (V.2.2.1 _ ((ordinalRealize W.r (fun _ => s k) ()).2.1.mp hx.1)).exists
    exact ⟨a,ha,(inVIff H V ha _).mp hx⟩

omit H in
theorem dNat (W : World M) (i : α) : D W.r (fun s => Internal.NatCode W (s i)) := by
  unfold Internal.NatCode
  apply D.ex
  apply D.and
  · exact ⟨Unit,inferInstance,Core.Choice.leastInductive (),fun _ => .inl none,fun _ => Iff.rfl⟩
  · exact D.mem _ (some i) none

local macro "setLogic" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem dInj (n m p : α) : D W.r (fun s => Internal.Inj W (s n) (s m) (s p)) := by
  unfold Internal.Inj
  setLogic H

theorem dFreeTerm (n κ t v y : α) : D W.r (fun s =>
    Internal.term W false (Internal.free W (s n) (s κ) none none) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  simp only [Option.elim, Bool.false_eq_true, ite_false]
  setLogic H

theorem dValTerm (n κ δ x t v y : α) : D W.r (fun s =>
    Internal.term W true (Internal.value W (s n) (s κ) (s δ) (s x)) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.value
  simp only [ite_true]
  setLogic H

local macro "atomLogic" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine dInj $h _ _ _
    | refine dFreeTerm $h _ _ _ _ _
    | refine dValTerm $h _ _ _ _ _ _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

set_option maxHeartbeats 1500000 in
theorem dFreeAtom (n κ t c b : α) : D W.r (fun s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s κ) none none) (s t))
      (s c) (s b)) := by
  unfold Internal.atom Internal.args
  atomLogic H

set_option maxHeartbeats 1500000 in
theorem dValAtom (n κ δ x t c b : α) : D W.r (fun s =>
    Internal.atom W (Internal.term W true (Internal.value W (s n) (s κ) (s δ) (s x)) (s t))
      (s c) (s b)) := by
  unfold Internal.atom Internal.args
  atomLogic H

theorem dHolds (A : Stage M) (c : α) : D W.r (fun s => Internal.holds W A (s c)) := by
  unfold Internal.holds
  setLogic H

local macro "formulaLogic" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine dFreeAtom $h _ _ _ _ _
    | refine dValAtom $h _ _ _ _ _ _ _
    | refine dHolds $h _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

set_option maxHeartbeats 600000 in
theorem dLegal (n κ c : α) : D W.r (fun s => Internal.legal W (s n) (s κ) (s c)) := by
  unfold Internal.legal Internal.rename Internal.derive
  dsimp only
  formulaLogic H

set_option maxHeartbeats 1500000 in
theorem dTruth (A : Stage M) (η n κ δ x c : α) :
    D W.r (fun s => Internal.truth W A (s η) (s n) (s κ) (s δ) (s x) (s c)) := by
  unfold Internal.truth Internal.derive
  dsimp only
  formulaLogic H
end Syntax

open JointFoundations.FND02.Reflection in
theorem types : Expected.types.{u} := by
  intro M _ W Z A η δ n x κ _ hk lt hd ht
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨K,C⟩ := closedLevel H hk
  let env : Fin 6 → Unit ⊕ M := ![.inr η,.inr n,.inr κ,.inr δ,.inr x,.inl ()]
  have d := ((dLegal H (1 : Fin 6) 2 5).and (dTruth H (A η) 0 1 2 3 4 5)).sub env
  obtain ⟨i,p,v,hp⟩ := one (P := fun c => c ∈ Internal.completeType W A η n κ δ x) d
  obtain ⟨b,hb,_⟩ := exactSubset W.r H p v K
  refine ⟨b,hk,lt,hd,ht,?_⟩
  ext c
  change W.r c b ↔ _
  rw [hb,hp]
  exact and_iff_right_of_imp fun h => legalBound H C ht.1 h.1

/-- The two changes of free names can share a substitution lemma. A smaller
domain reinterprets its symbol as a parameter, while a slot injection
changes the positions in the tuple. The two changes are independent. -/
def Translation (W : World M) (S : Stage M) (η δ n x l m z κ : M)
    (p k : Option M) : Prop :=
  ∀ c, (Internal.legal W n l c ∧ Internal.truth W S η n l δ x c) ↔
    ∃ d, Internal.rename W n l p k c d ∧
      Internal.legal W m κ d ∧ Internal.truth W S η m κ δ z d

theorem tupleOfMatch [Nonempty M] (H : modelsZF W.r) {η n m p x z}
    (ht : Internal.Tuple W η m z) (hp : Internal.Inj W n m p)
    (hx : Internal.Vec W n x) (h : Internal.Match W n p x z) :
    Internal.Tuple W η n x := by
  refine ⟨hp.1,hx,?_⟩
  intro i hi
  obtain ⟨j,y,hj,hy,hz⟩ := h i hi
  obtain ⟨k,hk,km⟩ := hp.2.2.2.1 i hi
  have e := getUnique H hj hk
  subst k
  obtain ⟨v,hv,hη⟩ := ht.2.2 j km
  exact ⟨y,hy,(getUnique H hv hz) ▸ hη⟩

theorem translateBody {A : M → Stage M} {η δ n x l m z κ d b}
    (r : Internal.Realizes W A η δ m z κ b)
    (s : Internal.Realizes W A η δ n x l d) {p k}
    (h : Translation W (A η) η δ n x l m z κ p k) (c) :
    W.r c d ↔ ∃ u, Internal.rename W n l p k c u ∧ W.r u b := by
  rw [s.mem_iff,h c]
  exact exists_congr fun u => and_congr_right fun _ => r.mem_iff.symm

theorem slotsOfTranslation [Nonempty M] (Z : SetTheory.models W.r Core.ZFC)
    {A : M → Stage M} {η δ n m p x z κ b} (r : Internal.Realizes W A η δ m z κ b)
    (hp : Internal.Inj W n m p) (hx : Internal.Vec W n x) (h : Internal.Match W n p x z)
    (tr : Translation W (A η) η δ n x κ m z κ (some p) none) :
    ∃ d, {c | W.r c d} = Internal.slots W n m p κ b ∧
      Internal.Realizes W A η δ n x κ d := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have t := tupleOfMatch H r.2.2.2.1 hp hx h
  obtain ⟨d,s⟩ := types W Z A η δ n x κ r.2.2.1.1 r.1 r.2.1 r.2.2.1 t
  refine ⟨d,?_,s⟩
  ext c
  exact (translateBody r s tr c).trans (and_iff_right hp).symm

theorem projectOfTranslation [Nonempty M] (Z : SetTheory.models W.r Core.ZFC)
    {A : M → Stage M} {η δ n x κ b l} (r : Internal.Realizes W A η δ n x κ b)
    (hl : Domain W l) (le : W.r l κ ∨ l = κ)
    (tr : W.r l κ → Translation W (A η) η δ n x l n x κ none (some l)) :
    ∃ d, {c | W.r c d} = Internal.pr W l n κ b ∧
      Internal.Realizes W A η δ n x l d := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  rcases le with lt|rfl
  · have ne : l ≠ κ := fun e => irreflSet H κ (e ▸ lt)
    have ord := (ordinalRealize W.r (fun _ => η) ()).2.1.mp r.2.2.1.1
    obtain ⟨d,s⟩ := types W Z A η δ n x l r.2.2.1.1 hl (ord.1 _ r.2.1 _ lt)
      r.2.2.1 r.2.2.2.1
    refine ⟨d,?_,s⟩
    ext c
    simp only [Internal.pr,Set.mem_setOf_eq,ne,lt,hl,false_and,false_or,true_and]
    exact translateBody r s (tr lt) c
  · refine ⟨b,?_,r⟩
    ext c
    simp [Internal.pr,hl,irreflSet H]


section Construction
open FirstOrder.Language JointFoundations.FND02.Core.Recursion

/-- A single step only sees a graph on η. Non-pair histories may be
handled by a default value. Correctness is required on all pair histories. -/
def StepFormula (p : Rule 0) : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    OrdinalRec.total W.r p Fin.elim0 ∧
    ∀ η, IsOrdinal W.r η → ∀ g, graphOn W.r g η →
      ∀ y, ruleValue W.r p Fin.elim0 η g y →
      ∃ S : Stage M, W.pair S.lower S.elastic = y ∧
        ∀ A : M → Stage M,
          (∀ ν, W.r ν η → graphValue W.r g ν (W.pair (A ν).lower (A ν).elastic)) →
          (∀ i j f c δ x, Internal.L W S i j f c δ x ↔
            inV W c η ∧ inV W δ η ∧ Internal.Tuple W η i x ∧
              Internal.LowerClause W A η i j f c δ x) ∧
          (∀ i δ κ x, Internal.D W S i δ κ x ↔
            inV W δ η ∧ inV W κ η ∧ Internal.Tuple W η i x ∧ Internal.ElasticClause W A η δ κ i x)

def stageGraph (q : BinaryForm (Fin 0)) : TupleForm 3 :=
  Core.exist (Core.pair (some 1) (some 2) none ⊓
    Formula.relabel (fun i => i.elim none (fun j => j.elim (some 0) Fin.elim0)) q)

theorem stageGraphReal [Nonempty M] (H : modelsZF W.r) (q : BinaryForm (Fin 0))
    (η l d : M) :
    Core.satisfies W.r (stageGraph q) ![η,l,d] ↔
      instanceRel W.r q Fin.elim0 η (W.pair l d) := by
  let _ := Core.interpret W.r
  refine (existClause _ _).trans ?_
  have aux (y : M) :
      Core.satisfies W.r (Core.pair (some 1) (some 2) none ⊓
        Formula.relabel (fun i => i.elim none (fun j => j.elim (some 0) Fin.elim0)) q)
        (fun i => i.elim y ![η,l,d]) ↔ kuratowski W.r l d y ∧ instanceRel W.r q Fin.elim0 η y := by
    refine Formula.realize_inf.trans (and_congr
      (graphFormulas W.r (fun i : Option (Fin 3) => i.elim y ![η,l,d]) (some 1) (some 2) none).1
      (Formula.realize_relabel.trans ?_))
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · exact Fin.elim0 i
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hp,h⟩ := (aux y).mp hy
    rwa [← (pairExists W.r H _ _).unique hp (W.pairs l d)]
  · exact fun h => ⟨_,(aux _).mpr ⟨W.pairs l d,h⟩⟩

theorem uniformOfRule {p : Rule 0} (hp : StepFormula.{u} p) : Expected.uniform.{u} := by
  classical
  obtain ⟨q,hq⟩ := transfiniteRecursion.{u} p
  refine ⟨stageGraph q,?_⟩
  intro M _ W Z
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨total,step⟩ := hp W Z
  have ord := (hq W.r H Fin.elim0 total).1
  have atOrd (η) (ho : IsOrdinal W.r η) :=
    ord.2 η ((ordinalRealize W.r (fun _ => η) ()).2.1.mp ho)
  have ex (η) (ho : IsOrdinal W.r η) :
      ∃ S : Stage M, instanceRel W.r q Fin.elim0 η (W.pair S.lower S.elastic) := by
    obtain ⟨g,hg,_,y,hy,r⟩ := (atOrd η ho).2
    obtain ⟨S,rfl,_⟩ := step η ho g hg y r
    exact ⟨S,hy⟩
  let A := fun η => if h : IsOrdinal W.r η then (ex η h).choose else (⟨η,η⟩ : Stage M)
  have image (η) (ho : IsOrdinal W.r η) :
      instanceRel W.r q Fin.elim0 η (W.pair (A η).lower (A η).elastic) := by
    simp only [A,dif_pos ho]
    exact (ex η ho).choose_spec
  refine ⟨A,?_,?_⟩
  · intro η ho
    obtain ⟨g,hg,agree,y,hy,r⟩ := (atOrd η ho).2
    obtain ⟨S,rfl,law⟩ := step η ho g hg y r
    have eq := W.pair_injective ((atOrd η ho).1.unique (image η ho) hy)
    have e : A η = S := by
      have t : A η = ⟨(A η).lower,(A η).elastic⟩ := rfl
      exact t.trans (congrArg₂ Stage.mk eq.1 eq.2)
    rw [e]
    apply law
    intro ν hν
    apply (agree ν hν _).mpr
    exact image ν ((ordinalRealize W.r (fun _ => ν) ()).2.1.mpr
      (ordMember ((ordinalRealize W.r (fun _ => η) ()).2.1.mp ho) hν))
  · intro η ho l d
    rw [stageGraphReal H]
    constructor
    · exact fun h => W.pair_injective ((atOrd η ho).1.unique h (image η ho))
    · rintro ⟨rfl,rfl⟩
      exact image η ho
end Construction
end PC2D1.FND06.D01_09c2

namespace PC2D1.FND06.D01_09c2
open JointFoundations.FND02.Reflection
variable {M : Type u} {W : World M} [Nonempty M] {α : Type} (H : modelsZF W.r)
include H
local macro "deriveLogic0" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem pairInduction {P : M → Prop} (dP : ∀ {β : Type} (x : β), D W.r (fun s => P (s x)))
    (step : ∀ x, (∀ a b, x = W.pair a b → P b ∧ ∀ c d, b = W.pair c d → P c ∧ P d) → P x)
    (x : M) : P x := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have R := (hier W.r H Fin.elim0).1
  let rank := instanceRel W.r r (Fin.elim0 : Fin 0 → M)
  have lt {a b u v} (h : W.r a b) (ha : rank a u) (hb : rank b v) : W.r u v :=
    ((R.2 b v hb).2.1 u).mpr ⟨a,h,u,ha,.inr rfl⟩
  have pairLt {a b u v} (ha : rank (W.pair a b) v) (hb : rank a u ∨ rank b u) :
      W.r u v := by
    obtain ⟨_,_,t,ht,p⟩ := W.pairs a b
    obtain ⟨w,hw⟩ := (R.1 t).exists
    apply (R.2 _ _ ha).1.1 w (lt ((p _).mpr (.inr rfl)) hw ha) u
    exact hb.elim (fun h => lt ((ht _).mpr (.inl rfl)) h hw)
      (fun h => lt ((ht _).mpr (.inr rfl)) h hw)
  obtain ⟨v,hv⟩ := (R.1 x).exists
  suffices ∀ u y, rank y u → P y from this v x hv
  refine setInduction H ?_ ?_
  · apply D.all
    exact (drel r none (some ())).imp (dP none)
  intro u ih y hy
  apply step
  rintro a b rfl
  obtain ⟨w,hw⟩ := (R.1 b).exists
  have wu := pairLt hy (.inr hw)
  refine ⟨ih _ wu _ hw,?_⟩
  rintro c d rfl
  obtain ⟨l,hl⟩ := (R.1 c).exists
  obtain ⟨m,hm⟩ := (R.1 d).exists
  have tr := (R.2 _ _ hy).1.1 w wu
  exact ⟨ih l (tr l (pairLt hw (.inl hl))) c hl,ih m (tr m (pairLt hw (.inr hm))) d hm⟩


theorem vecCons {n m x} (s : Internal.Succ W n m) (a) (hx : Internal.Vec W n x) :
    Internal.Vec W m (W.pair a x) := by
  obtain ⟨g,hg,hs⟩ := hx
  refine extendDerivation H ?_ g hs (.inr ⟨n,a,x,s,rfl,hg⟩)
  rintro J K e i j k (h | ⟨l,u,v,h,r,t⟩)
  · exact .inl h
  · exact .inr ⟨l,u,v,h,r,e _ _ _ t⟩

theorem getCons {n m x y} (s : Internal.Succ W n m) (a) (hx : Internal.Get W x n y) :
    Internal.Get W (W.pair a x) m y := by
  obtain ⟨g,hg,hs⟩ := hx
  refine extendDerivation H ?_ g hs ⟨a,x,rfl,.inr ⟨n,s,hg⟩⟩
  rintro J K e i j k ⟨p,q,h,t|⟨l,r,u⟩⟩
  · exact ⟨p,q,h,.inl t⟩
  · exact ⟨p,q,h,.inr ⟨l,r,e _ _ _ u⟩⟩

theorem argsBuild {R : M → M → Prop} (dr : Def₂ W.r R)
    {n t} (hn : Internal.NatCode W n) (ht : Internal.Vec W n t)
    (total : ∀ i, W.r i n → ∃ v y, Internal.Get W t i v ∧ R v y) :
    ∃ u, Internal.args W R n t u := by
  obtain ⟨o,ho,hno⟩ := natFacts H hn
  have facts := omegaOrder W.r H o ho
  suffices ∀ k, W.r k o → ∀ a, Internal.Vec W k a →
      (∀ i, W.r i k → ∃ v y, Internal.Get W a i v ∧ R v y) →
      ∃ u, Internal.args W R k a u from this n hno t ht total
  refine setInduction H ?_ ?_
  · unfold Internal.args
    repeat' first | refine dGet H _ _ _ | refine dVec H _ _ | refine dparam _ _
                  | refine D.mem _ _ _ | refine dr _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk a ha vals
  have src := ha
  obtain ⟨g,hg,sg⟩ := ha
  rcases sg _ _ _ hg with ⟨rfl,rfl⟩|⟨j,u,b,hj,rfl,hb⟩
  · exact ⟨_,src,src,fun i h => (W.zero i h).elim⟩
  have jk := (hj j).mpr (.inr rfl)
  have jo := facts.1 _ hk _ jk
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have ze : z = W.num 0 := setExt H (fun i => iff_of_false (empty i) (W.zero i))
  subst z
  have zk : W.r (W.num 0) k := by
    rcases (facts.2 j jo).2.2.2.1 _ hz with e|e|e
    · exact (hj _).mpr (.inl e)
    · exact (hj _).mpr (.inr e)
    · exact (W.zero _ e).elim
  obtain ⟨w,y,hw,hy⟩ := vals _ zk
  have head : Internal.Get W (W.pair u b) (W.num 0) u :=
    deriveAtom (fun _ => ⟨u,b,rfl,.inl ⟨rfl,rfl⟩⟩)
  have wu := getUnique H hw head
  subst w
  have tail : ∀ i, W.r i j → ∃ v y, Internal.Get W b i v ∧ R v y := by
    intro i hi
    obtain ⟨s,_,hs,gap⟩ := (facts.2 i (facts.1 _ jo _ hi)).2.2.2.2
    obtain ⟨v,d,h₁,h₂⟩ := vals _ ((hj s).mpr (((gap j jo).mp hi).symm))
    exact ⟨v,d,getTail H hs h₁,h₂⟩
  obtain ⟨d,_,hd,h⟩ := ih j jk jo b ⟨g,hb,sg⟩ tail
  refine ⟨_,src,vecCons H hj y hd,?_⟩
  intro i hi
  rcases (facts.2 i (facts.1 _ hk _ hi)).2.2.1 with e|⟨l,lo,hl⟩
  · have eq : i = W.num 0 := setExt H (fun a => iff_of_false (e a) (W.zero a))
    subst i
    exact ⟨u,y,head,deriveAtom (fun _ => ⟨y,d,rfl,.inl ⟨rfl,rfl⟩⟩),hy⟩
  · have lj : W.r l j := by
      have ll := (facts.2 k hk).1 i hi l ((hl l).mpr (.inr rfl))
      rcases (hj l).mp ll with e|e
      · exact e
      · subst l
        have eq := setExt H (fun a => (hl a).trans (hj a).symm)
        exact (irreflSet H _ (eq ▸ hi : W.r k k)).elim
    obtain ⟨v,w,hv,hw,r⟩ := h l lj
    exact ⟨v,w,getCons H hl u hv,getCons H hl y hw,r⟩


variable {R L U P Q : M → M → Prop}

structure Renaming (E : M → M → Prop) (L R U : M → M → Prop) : Prop where
  left : Def₂ E L
  mid : Def₂ E R
  right : Def₂ E U
  total : ∀ a b, L a b → ∃ d, R a d
  valid : ∀ a b, R a b → L a a ∧ U b b

theorem dTerm (ev : Bool) (d : Def₂ W.r R) (s v y : α) :
    D W.r (fun f => Internal.term W ev R (f s) (f v) (f y)) := by
  unfold Internal.term Internal.derive
  cases ev <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> deriveLogic0 H
  all_goals exact d _ _

theorem termStep {ev : Bool} {s v y} (h : Internal.term W ev R s v y) :
    (s = W.num 0 ∧ R v y) ∨ ∃ a b, s = W.pair a b ∧
      ((v = W.num 0 ∧ y = (if ev then a else W.num 0)) ∨
        ∃ i j, v = W.pair (W.num 1) i ∧ Internal.term W ev R b i j ∧
          y = (if ev then j else W.pair (W.num 1) j)) := by
  obtain ⟨g,hg,step⟩ := h
  rcases step _ _ _ hg with t|⟨a,b,e,t|⟨i,j,r,u,f⟩⟩
  · exact .inl t
  · exact .inr ⟨a,b,e,.inl t⟩
  · exact .inr ⟨a,b,e,.inr ⟨i,j,r,⟨g,u,step⟩,f⟩⟩

theorem termPush {ev : Bool} {s v y} (a) (h : Internal.term W ev R s v y) :
    Internal.term W ev R (W.pair a s) (W.pair (W.num 1) v)
      (if ev then y else W.pair (W.num 1) y) := by
  obtain ⟨g,hg,hs⟩ := h
  refine extendDerivation H ?_ g hs (.inr ⟨a,s,rfl,.inr ⟨v,y,rfl,hg,rfl⟩⟩)
  rintro J K e i j k (t|⟨p,q,r,t|⟨l,u,f,b,c⟩⟩)
  · exact .inl t
  · exact .inr ⟨p,q,r,.inl t⟩
  · exact .inr ⟨p,q,r,.inr ⟨l,u,f,e _ _ _ b,c⟩⟩

theorem termRenaming (h : Renaming W.r L R U) (s : M) :
    Renaming W.r (Internal.term W false L s) (Internal.term W false R s)
      (Internal.term W false U s) := by
  have defn {B} (d : Def₂ W.r B) (t : M) : Def₂ W.r (Internal.term W false B t) :=
    fun a b => (dTerm H false d none (some a) (some b)).sub
      (fun i => i.elim (.inr t) Sum.inl)
  refine ⟨defn h.left s,defn h.mid s,defn h.right s,?_,?_⟩
  · suffices ∀ v t y, Internal.term W false L t v y → ∃ w, Internal.term W false R t v w from
      fun v y => this v s y
    refine pairInduction H ?_ ?_
    · intro β i
      repeat' first | refine dTerm H false h.left _ _ _ | refine dTerm H false h.mid _ _ _
                    | apply D.all | apply D.imp | apply D.ex
    intro v ih t y hy
    rcases termStep H hy with ⟨rfl,e⟩|⟨a,b,rfl,⟨rfl,_⟩|⟨i,j,rfl,hi,_⟩⟩
    · obtain ⟨w,hw⟩ := h.total _ _ e
      exact ⟨w,baseTerm hw⟩
    · exact ⟨W.num 0,deriveAtom (fun _ => .inr ⟨a,b,rfl,.inl ⟨rfl,rfl⟩⟩)⟩
    · obtain ⟨w,hw⟩ := (ih _ _ rfl).1 b j hi
      exact ⟨_,termPush H a hw⟩
  · suffices ∀ v t y, Internal.term W false R t v y →
        Internal.term W false L t v v ∧ Internal.term W false U t y y from fun v y => this v s y
    refine pairInduction H ?_ ?_
    · intro β i
      repeat' first | refine dTerm H false h.left _ _ _ | refine dTerm H false h.mid _ _ _
                    | refine dTerm H false h.right _ _ _ | apply D.all | apply D.imp | apply D.and
    intro v ih t y hy
    rcases termStep H hy with ⟨rfl,e⟩|⟨a,b,rfl,⟨rfl,rfl⟩|⟨i,j,rfl,hi,rfl⟩⟩
    · exact ⟨baseTerm (h.valid _ _ e).1,baseTerm (h.valid _ _ e).2⟩
    · constructor <;> exact deriveAtom (fun _ => .inr ⟨a,b,rfl,.inl ⟨rfl,rfl⟩⟩)
    · obtain ⟨l,r⟩ := (ih _ _ rfl).1 b j hi
      exact ⟨termPush H a l,termPush H a r⟩


theorem argsValid (h : Renaming W.r L R U) {n t u} (a : Internal.args W R n t u) :
    Internal.args W L n t t ∧ Internal.args W U n u u := by
  constructor
  · refine ⟨a.1,a.1,?_⟩
    intro i hi
    obtain ⟨v,y,hv,_,r⟩ := a.2.2 i hi
    exact ⟨v,v,hv,hv,(h.valid _ _ r).1⟩
  · refine ⟨a.2.1,a.2.1,?_⟩
    intro i hi
    obtain ⟨v,y,_,hy,r⟩ := a.2.2 i hi
    exact ⟨y,y,hy,hy,(h.valid _ _ r).2⟩

theorem argsTotal (h : Renaming W.r L R U) {n t u} (hn : Internal.NatCode W n)
    (a : Internal.args W L n t u) : ∃ v, Internal.args W R n t v := by
  refine argsBuild H h.mid hn a.1 ?_
  intro i hi
  obtain ⟨v,y,hv,_,r⟩ := a.2.2 i hi
  obtain ⟨w,hw⟩ := h.total v y r
  exact ⟨v,w,hv,hw⟩

theorem atomValid (h : Renaming W.r L R U) {c b} (a : Internal.atom W R c b) :
    Internal.atom W L c c ∧ Internal.atom W U b b := by
  rcases a with ⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩
  · exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr (.inl ⟨_,_,_,_,_,tag,rfl,(h.valid _ _ hv).1,(h.valid _ _ hw).1,rfl⟩),
      .inr (.inl ⟨_,_,_,_,_,tag,rfl,(h.valid _ _ hv).2,(h.valid _ _ hw).2,rfl⟩)⟩
  · obtain ⟨l,r⟩ := argsValid H h hx
    exact ⟨.inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,hp,rfl,(h.valid _ _ hv).1,(h.valid _ _ hw).1,l,rfl⟩)),
      .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,hp,rfl,(h.valid _ _ hv).2,(h.valid _ _ hw).2,r,rfl⟩))⟩
  · obtain ⟨l,r⟩ := argsValid H h hx
    exact ⟨.inr (.inr (.inr ⟨_,_,_,_,_,_,_,hi,rfl,(h.valid _ _ hv).1,(h.valid _ _ hw).1,l,rfl⟩)),
      .inr (.inr (.inr ⟨_,_,_,_,_,_,_,hi,rfl,(h.valid _ _ hv).2,(h.valid _ _ hw).2,r,rfl⟩))⟩

theorem atomTotal (h : Renaming W.r L R U) {c b} (a : Internal.atom W L c b) :
    ∃ d, Internal.atom W R c d := by
  rcases a with ⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩
  · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
  all_goals
    obtain ⟨d,hd⟩ := h.total _ _ hv
    obtain ⟨e,he⟩ := h.total _ _ hw
  · exact ⟨_,.inr (.inl ⟨_,_,_,_,_,tag,rfl,hd,he,rfl⟩)⟩
  · obtain ⟨a,ha⟩ := argsTotal H h hp.1 hx
    exact ⟨_,.inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,hp,rfl,hd,he,ha,rfl⟩))⟩
  · obtain ⟨a,ha⟩ := argsTotal H h hi hx
    exact ⟨_,.inr (.inr (.inr ⟨_,_,_,_,_,_,_,hi,rfl,hd,he,ha,rfl⟩))⟩

def RenStep (W : World M) (R : M → M → Prop) (J : M → M → M → Prop) (s f g : M) :=
    Internal.atom W (Internal.term W false R s) f g ∨
    (∃ a d a' d', f = W.pair (W.num 6) (W.pair a d) ∧
      g = W.pair (W.num 6) (W.pair a' d') ∧ J s a a' ∧ J s d d') ∨
    (∃ a a', f = W.pair (W.num 7) a ∧ g = W.pair (W.num 7) a' ∧
      J (W.pair (W.num 0) s) a a')

abbrev Ren (W : World M) (R : M → M → Prop) := Internal.derive W (RenStep W R)

local macro "solve0" h:ident d:ident e:term : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine dTerm $h $e $d _ _ _
    | refine dInj $h _ _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem dAtomTerm (ev : Bool) (d : Def₂ W.r R) (s a b : α) :
    D W.r (fun f => Internal.atom W (Internal.term W ev R (f s)) (f a) (f b)) := by
  unfold Internal.atom Internal.args
  solve0 H d ev


local macro "solve1" h:ident d:ident e:term : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine dAtomTerm $h $e $d _ _ _
    | refine dInj $h _ _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem dRen (d : Def₂ W.r R) (s a b : α) :
    D W.r (fun f => Ren W R (f s) (f a) (f b)) := by
  unfold Ren Internal.derive RenStep
  dsimp only
  solve1 H d false



def tab (W : World M) (g i j k : M) := W.r (W.pair i (W.pair j k)) g

theorem unionPair (g f : M) : ∃ a, ∀ z, W.r z a ↔ W.r z g ∨ W.r z f := by
  obtain ⟨_,_,p,hp,_⟩ := W.pairs g f
  obtain ⟨d,hd⟩ := (unionSemantics W.r).mp (H _ ((memZF _).mpr (by simp))) p
  refine ⟨d,fun z => ?_⟩
  rw [hd]
  constructor
  · rintro ⟨u,hu,hz⟩
    rcases (hp u).mp hu with rfl|rfl
    · exact .inl hz
    · exact .inr hz
  · exact Or.rec (fun a => ⟨_,(hp _).mpr (.inl rfl),a⟩) (fun a => ⟨_,(hp _).mpr (.inr rfl),a⟩)

omit H [Nonempty M] in
theorem renMono (R : M → M → Prop) (J K : M → M → M → Prop)
    (h : ∀ i j k, J i j k → K i j k) : ∀ i j k, RenStep W R J i j k → RenStep W R K i j k := by
  rintro i j k (a|⟨a,b,c,d,e,f,l,r⟩|⟨a,b,e,f,t⟩)
  · exact .inl a
  · exact .inr (.inl ⟨a,b,c,d,e,f,h _ _ _ l,h _ _ _ r⟩)
  · exact .inr (.inr ⟨a,b,e,f,h _ _ _ t⟩)

theorem renEq {s a b} : Ren W R s a b ↔ RenStep W R (Ren W R) s a b := by
  constructor
  · rintro ⟨g,hg,sg⟩
    exact renMono R (tab W g) _ (fun _ _ _ t => ⟨g,t,sg⟩) _ _ _ (sg _ _ _ hg)
  rintro (e|⟨i,j,k,l,rfl,rfl,⟨g,hg,sg⟩,⟨f,hf,sf⟩⟩|⟨i,j,rfl,rfl,⟨g,hg,sg⟩⟩)
  · exact deriveAtom (fun _ => .inl e)
  · obtain ⟨u,hu⟩ := unionPair H g f
    refine extendDerivation H (renMono R) u ?_ (.inr (.inl
      ⟨i,j,k,l,rfl,rfl,(hu _).mpr (.inl hg),(hu _).mpr (.inr hf)⟩))
    intro i j k h
    rcases (hu _).mp h with m|m
    · exact renMono R (tab W g) _ (fun _ _ _ t => (hu _).mpr (.inl t)) _ _ _ (sg _ _ _ m)
    · exact renMono R (tab W f) _ (fun _ _ _ t => (hu _).mpr (.inr t)) _ _ _ (sf _ _ _ m)
  · exact extendDerivation H (renMono R) g sg (.inr (.inr ⟨i,j,rfl,rfl,hg⟩))

theorem renTotal (h : Renaming W.r L R U) :
    ∀ v t y, Ren W L t v y → ∃ w, Ren W R t v w := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dRen H h.left _ _ _ | refine dRen H h.mid _ _ _
                  | apply D.all | apply D.imp | apply D.ex
  intro v ih t y hy
  rcases (renEq H).mp hy with a|⟨i,j,k,l,rfl,rfl,u,w⟩|⟨i,j,rfl,rfl,u⟩
  · obtain ⟨d,hd⟩ := atomTotal H (termRenaming H h t) a
    exact ⟨d,(renEq H).mpr (.inl hd)⟩
  · obtain ⟨p,q⟩ := (ih _ _ rfl).2 _ _ rfl
    obtain ⟨a,ha⟩ := p _ _ u
    obtain ⟨b,hb⟩ := q _ _ w
    exact ⟨_,(renEq H).mpr (.inr (.inl ⟨i,j,a,b,rfl,rfl,ha,hb⟩))⟩
  · obtain ⟨a,ha⟩ := (ih _ _ rfl).1 _ _ u
    exact ⟨_,(renEq H).mpr (.inr (.inr ⟨i,a,rfl,rfl,ha⟩))⟩

theorem renValid (h : Renaming W.r L R U) :
    ∀ v t y, Ren W R t v y → Ren W L t v v ∧ Ren W U t y y := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dRen H h.left _ _ _ | refine dRen H h.mid _ _ _
                  | refine dRen H h.right _ _ _ | apply D.all | apply D.imp | apply D.and
  intro v ih t y hy
  rw [renEq H,renEq H]
  rcases (renEq H).mp hy with a|⟨i,j,k,l,rfl,rfl,u,w⟩|⟨i,j,rfl,rfl,u⟩
  · have hv := atomValid H (termRenaming H h t) a
    exact ⟨.inl hv.1,.inl hv.2⟩
  · obtain ⟨p,q⟩ := (ih _ _ rfl).2 _ _ rfl
    obtain ⟨a,ha⟩ := p _ _ u
    obtain ⟨b,hb⟩ := q _ _ w
    exact ⟨.inr (.inl ⟨i,j,i,j,rfl,rfl,a,b⟩),.inr (.inl ⟨k,l,k,l,rfl,rfl,ha,hb⟩)⟩
  · obtain ⟨a,ha⟩ := (ih _ _ rfl).1 _ _ u
    exact ⟨.inr (.inr ⟨i,i,rfl,rfl,a⟩),.inr (.inr ⟨j,j,rfl,rfl,ha⟩)⟩


end PC2D1.FND06.D01_09c2

namespace PC2D1.FND06.D01_09c2
open JointFoundations.FND02.Reflection
variable {M : Type u} {W : World M} [Nonempty M] {α : Type} (H : modelsZF W.r)
include H

variable {R P Q : M → M → Prop}

def Functional (P : M → M → Prop) := ∀ a b c, P a b → P a c → b = c

theorem termUnique (d : Def₂ W.r P) (f : Functional P) :
    ∀ v s a b, Internal.term W true P s v a → Internal.term W true P s v b → a = b := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dTerm H true d _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro v ih s a b ha hb
  rcases termStep H ha with ⟨rfl,h⟩|⟨c,t,rfl,h⟩
  · exact f _ _ _ h (by
      rcases termStep H hb with ⟨_,r⟩|⟨x,y,e,_⟩
      · exact r
      · exact (pair_ne_zero W x y e.symm).elim)
  rcases termStep H hb with ⟨e,_⟩|⟨x,y,e,r⟩
  · exact (pair_ne_zero W _ _ e).elim
  obtain ⟨rfl,rfl⟩ := W.pair_injective e
  rcases h with ⟨rfl,rfl⟩|⟨i,j,rfl,hj,rfl⟩
  · rcases r with ⟨_,rfl⟩|⟨k,l,e,_⟩
    · rfl
    · exact (pair_ne_zero W _ _ e.symm).elim
  · rcases r with ⟨e,_⟩|⟨k,l,e,hl,rfl⟩
    · exact (pair_ne_zero W _ _ e).elim
    obtain rfl := (W.pair_injective e).2
    exact (ih _ _ rfl).1 _ _ _ hj hl

theorem argsUnique (f : Functional P) {n} (hn : Internal.NatCode W n) :
    Functional (Internal.args W P n) := by
  intro t x y a b
  refine vecExt H hn a.2.1 b.2.1 ?_
  intro i hi
  obtain ⟨v,d,hv,hd,r⟩ := a.2.2 i hi
  obtain ⟨w,e,hw,he,s⟩ := b.2.2 i hi
  obtain rfl := getUnique H hv hw
  obtain rfl := f _ _ _ r s
  exact ⟨_,hd,he⟩

omit H [Nonempty M] in
theorem zero_ne_pair (W : World M) (x y : M) : W.num 0 ≠ W.pair x y :=
  (pair_ne_zero W _ _).symm


theorem atomUnique (f : Functional P) : Functional (Internal.atom W P) := by
  intro a b c h g
  rcases h with ⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩
  · simp [Internal.atom,pairEq,numEq,pair_ne_zero,zero_ne_pair] at g
    exact g.symm
  · rcases tag with rfl|rfl|rfl <;> simp [Internal.atom,pairEq,numEq,pair_ne_zero,zero_ne_pair] at g
    all_goals
      obtain ⟨a,ha,b,hb,rfl⟩ := g
      rw [f _ _ _ hv ha,f _ _ _ hw hb]
  · simp [Internal.atom,pairEq,numEq,pair_ne_zero,zero_ne_pair] at g
    obtain ⟨_,a,ha,b,hb,d,hd,rfl⟩ := g
    rw [f _ _ _ hv ha,f _ _ _ hw hb,argsUnique H f hp.1 _ _ _ hx hd]
  · simp [Internal.atom,pairEq,numEq,pair_ne_zero,zero_ne_pair] at g
    obtain ⟨_,a,ha,b,hb,d,hd,rfl⟩ := g
    rw [f _ _ _ hv ha,f _ _ _ hw hb,argsUnique H f hi _ _ _ hx hd]


def Agree (R P Q : M → M → Prop) :=
  ∀ v w, R v w → ∀ y, P v y ↔ Q w y

theorem argsAgree (h : Agree R P Q) (n) :
    Agree (Internal.args W R n) (Internal.args W P n) (Internal.args W Q n) := by
  intro v w r y
  constructor
  · intro t
    refine ⟨r.2.1,t.2.1,?_⟩
    intro i hi
    obtain ⟨a,b,ha,hb,e⟩ := r.2.2 i hi
    obtain ⟨d,x,hd,hx,hp⟩ := t.2.2 i hi
    obtain rfl := getUnique H ha hd
    exact ⟨_,_,hb,hx,(h _ _ e _).mp hp⟩
  · intro t
    refine ⟨r.1,t.2.1,?_⟩
    intro i hi
    obtain ⟨a,b,ha,hb,e⟩ := r.2.2 i hi
    obtain ⟨d,x,hd,hx,hp⟩ := t.2.2 i hi
    obtain rfl := getUnique H hb hd
    exact ⟨_,_,ha,hx,(h _ _ e _).mpr hp⟩

theorem atomAgree (h : Agree R P Q) :
    Agree (Internal.atom W R) (Internal.atom W P) (Internal.atom W Q) := by
  intro a b r c
  rcases r with ⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩
  · simp [Internal.atom,zero_ne_pair]
  · rcases tag with rfl|rfl|rfl <;>
      simp [Internal.atom,pairEq,numEq,pair_ne_zero,h _ _ hv,h _ _ hw]
  · simp [Internal.atom,pairEq,numEq,pair_ne_zero,h _ _ hv,h _ _ hw,argsAgree H h i _ _ hx]
  · simp [Internal.atom,pairEq,numEq,pair_ne_zero,h _ _ hv,h _ _ hw,argsAgree H h i _ _ hx]

def Aligned (W : World M) (t s : M) :=
  Internal.derive W (fun J i j _ => (i = W.num 0 ∧ j = W.num 0) ∨
    ∃ x a b, i = W.pair (W.num 0) a ∧ j = W.pair x b ∧ J a b (W.num 0)) t s (W.num 0)

theorem alignPush {t s} (a) (h : Aligned W t s) :
    Aligned W (W.pair (W.num 0) t) (W.pair a s) := by
  obtain ⟨g,hg,hs⟩ := h
  refine extendDerivation H ?_ g hs (.inr ⟨a,t,s,rfl,rfl,hg⟩)
  rintro J K e i j k (r|⟨x,y,z,u,v,b⟩)
  · exact .inl r
  · exact .inr ⟨x,y,z,u,v,e _ _ _ b⟩

local macro "deriveLogic1" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

theorem dAligned (t s : α) : D W.r (fun f => Aligned W (f t) (f s)) := by
  unfold Aligned Internal.derive
  dsimp only
  deriveLogic1 H

theorem termSkip {s v a y} :
    Internal.term W true P (W.pair a s) (W.pair (W.num 1) v) y ↔
      Internal.term W true P s v y := by
  constructor
  · intro t
    rcases termStep H t with ⟨e,_⟩|⟨x,u,e,⟨h,_⟩|⟨i,j,r,b,rfl⟩⟩
    · exact (pair_ne_zero W _ _ e).elim
    · exact (pair_ne_zero W _ _ h).elim
    obtain ⟨rfl,rfl⟩ := W.pair_injective e
    obtain rfl := (W.pair_injective r).2
    exact b
  · exact fun t => termPush H _ t

theorem termHead {s a y} :
    Internal.term W true P (W.pair a s) (W.num 0) y ↔ y = a := by
  constructor
  · intro t
    rcases termStep H t with ⟨e,_⟩|⟨x,u,e,⟨_,h⟩|⟨i,j,r,_⟩⟩
    · exact (pair_ne_zero W _ _ e).elim
    · exact h.trans (W.pair_injective e).1.symm
    · exact (zero_ne_pair W _ _ r).elim
  · rintro rfl
    exact deriveAtom (fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩)

theorem termEmpty {v y} :
    Internal.term W true P (W.num 0) v y ↔ P v y := by
  refine ⟨?_,baseTerm⟩
  intro h
  rcases termStep H h with ⟨_,r⟩|⟨a,b,e,_⟩
  · exact r
  · exact (zero_ne_pair W _ _ e).elim

theorem termAgree (dr : Def₂ W.r R) (dp : Def₂ W.r P) (dq : Def₂ W.r Q)
    (h : Agree R P Q) {t s} (e : Aligned W t s) :
    Agree (Internal.term W false R t) (Internal.term W true P s) (Internal.term W true Q s) := by
  suffices ∀ v t s, Aligned W t s → ∀ w, Internal.term W false R t v w →
      ∀ y, Internal.term W true P s v y ↔ Internal.term W true Q s w y from
    fun v => this v t s e
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dTerm H false dr _ _ _ | refine dTerm H true dp _ _ _
                  | refine dTerm H true dq _ _ _ | refine dAligned H _ _ | apply D.all
                  | apply diff | apply D.imp
  intro v ih t s he w r y
  obtain ⟨g,hg,step⟩ := he
  rcases step _ _ _ hg with ⟨rfl,rfl⟩|⟨x,a,b,rfl,rfl,k⟩
  · rw [termEmpty H,termEmpty H]
    rcases termStep H r with ⟨_,z⟩|⟨u,l,e,_⟩
    · exact h _ _ z _
    · exact (zero_ne_pair W _ _ e).elim
  rcases termStep H r with ⟨e,_⟩|⟨u,l,eq,⟨rfl,rfl⟩|⟨i,j,rfl,hj,rfl⟩⟩
  · exact (pair_ne_zero W _ _ e).elim
  · simp only [Bool.false_eq_true,ite_false,termHead H]
  · have el := (W.pair_injective eq).2
    subst l
    simp only [Bool.false_eq_true,ite_false,termSkip H]
    exact (ih _ _ rfl).1 a b ⟨g,k,step⟩ j hj y


def Sign (W : World M) (z : M) (p : Prop) : Prop :=
  (z = W.num 1 ∧ p) ∨ (z = W.num 0 ∧ ¬p)

def EvalStep (W : World M) (P : M → M → Prop) (A : Stage M) (η : M)
    (J : M → M → M → Prop) (s f z : M) : Prop :=
    (∃ b, Internal.atom W (Internal.term W true P s) f b ∧ Sign W z (Internal.holds W A b)) ∨
    (∃ a d i j, f = W.pair (W.num 6) (W.pair a d) ∧ J s a i ∧ J s d j ∧
      Sign W z (i = W.num 1 → j = W.num 1)) ∨
    (∃ a, f = W.pair (W.num 7) a ∧
      (∀ y, inV W y η → ∃ i, J (W.pair y s) a i) ∧
      Sign W z (∀ y, inV W y η → J (W.pair y s) a (W.num 1)))

abbrev Eval (W : World M) (P : M → M → Prop) (A : Stage M) (η : M) :=
  Internal.derive W (EvalStep W P A η)

def Good (W : World M) (P : M → M → Prop) (A : Stage M) (η g : M) :=
  ∀ i j k, tab W g i j k → EvalStep W P A η (tab W g) i j k

variable {A : Stage M} {η : M}

omit H [Nonempty M] in
theorem signUnique {p q : Prop} {a b} (e : p ↔ q)
    (h : Sign W a p) (g : Sign W b q) : a = b := by
  unfold Sign at *
  rw [e] at h
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases g with ⟨rfl,g⟩|⟨rfl,g⟩ <;> tauto

omit H [Nonempty M] in
theorem noImpAtom {a b y} : ¬ Internal.atom W P (W.pair (W.num 6) (W.pair a b)) y := by
  simp [Internal.atom,pairEq,numEq,pair_ne_zero]

omit H [Nonempty M] in
theorem noAllAtom {a y} : ¬ Internal.atom W P (W.pair (W.num 7) a) y := by
  simp [Internal.atom,pairEq,numEq,pair_ne_zero]

omit H [Nonempty M] in
theorem stepAtAtom {s x b z} {J : M → M → M → Prop}
    (h : Internal.atom W R x b) (e : EvalStep W P A η J s x z) :
    ∃ c, Internal.atom W (Internal.term W true P s) x c ∧ Sign W z (Internal.holds W A c) := by
  rcases e with a|⟨_,_,_,_,rfl,_⟩|⟨_,rfl,_⟩
  · exact a
  · exact (noImpAtom h).elim
  · exact (noAllAtom h).elim

omit H [Nonempty M] in
theorem stepAtImp {s a b z} {J : M → M → M → Prop} :
    EvalStep W P A η J s (W.pair (W.num 6) (W.pair a b)) z ↔
    ∃ i j, J s a i ∧ J s b j ∧ Sign W z (i = W.num 1 → j = W.num 1) := by
  constructor
  · rintro (⟨_,e,_⟩|⟨x,y,i,j,e,h⟩|⟨_,e,_⟩)
    · exact (noImpAtom e).elim
    · obtain ⟨rfl,rfl⟩ := W.pair_injective (W.pair_injective e).2
      exact ⟨i,j,h⟩
    · cases W.num_injective (W.pair_injective e).1
  · rintro ⟨i,j,h⟩
    exact .inr (.inl ⟨a,b,i,j,rfl,h⟩)

omit H [Nonempty M] in
theorem stepAtAll {s a z} {J : M → M → M → Prop} :
    EvalStep W P A η J s (W.pair (W.num 7) a) z ↔
      (∀ y, inV W y η → ∃ i, J (W.pair y s) a i) ∧
      Sign W z (∀ y, inV W y η → J (W.pair y s) a (W.num 1)) := by
  constructor
  · rintro (⟨_,e,_⟩|⟨_,_,_,_,e,_⟩|⟨_,e,h⟩)
    · exact (noAllAtom e).elim
    · cases W.num_injective (W.pair_injective e).1
    · obtain rfl := (W.pair_injective e).2
      exact h
  · exact fun h => .inr (.inr ⟨a,rfl,h⟩)

def Consistent (J K : M → M → M → Prop) (x : M) :=
  ∀ s i j, J s x i → K s x j → i = j

theorem stepUnique (d : Def₂ W.r P) (f : Functional P)
    {J K : M → M → M → Prop} {x}
    (ih : ∀ a b, x = W.pair a b → Consistent J K b ∧
      ∀ c e, b = W.pair c e → Consistent J K c ∧ Consistent J K e) :
    Consistent (EvalStep W P A η J) (EvalStep W P A η K) x := by
  intro s i j h g
  rcases h with ⟨b,r,hi⟩|⟨a,b,l,m,rfl,hl,hm,hi⟩|⟨a,rfl,ex,hi⟩
  · obtain ⟨c,t,hj⟩ := stepAtAtom r g
    obtain rfl := atomUnique H (fun v => termUnique H d f v s) _ _ _ r t
    exact signUnique Iff.rfl hi hj
  · obtain ⟨l',m',hl',hm',hj⟩ := stepAtImp.mp g
    obtain ⟨p,q⟩ := (ih _ _ rfl).2 _ _ rfl
    obtain rfl := p _ _ _ hl hl'
    obtain rfl := q _ _ _ hm hm'
    exact signUnique Iff.rfl hi hj
  · obtain ⟨ey,hj⟩ := stepAtAll.mp g
    have agree := (ih _ _ rfl).1
    refine signUnique ?_ hi hj
    constructor
    · intro all y hy
      obtain ⟨k,hk⟩ := ey y hy
      rwa [agree _ _ _ (all y hy) hk]
    · intro all y hy
      obtain ⟨k,hk⟩ := ex y hy
      rwa [← agree _ _ _ hk (all y hy)]


theorem dTab (g : M) (a b c : α) :
    D W.r (fun s => tab W g (s a) (s b) (s c)) :=
  (dj H none (some a) (some b) (some c)).sub (fun i => i.elim (.inr g) Sum.inl)

theorem evalUnique (d : Def₂ W.r P) (f : Functional P) (x) :
    Consistent (Eval W P A η) (Eval W P A η) x := by
  rintro t i j ⟨g,hg,sg⟩ ⟨k,hk,sk⟩
  suffices ∀ y, Consistent (tab W g) (tab W k) y from this x t i j hg hk
  refine pairInduction H ?_ ?_
  · intro β a
    unfold Consistent
    repeat' first | refine dTab H _ _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro y ih s a b ha hb
  exact stepUnique H d f ih s a b (sg _ _ _ ha) (sk _ _ _ hb)

omit H [Nonempty M] in
theorem stepExpand {J K : M → M → M → Prop}
    (le : ∀ s a i, J s a i → K s a i) (con : ∀ a, Consistent J K a)
    {s x i} (h : EvalStep W P A η J s x i) : EvalStep W P A η K s x i := by
  rcases h with e|⟨a,b,l,m,rfl,hl,hm,hi⟩|⟨a,rfl,ex,hi⟩
  · exact .inl e
  · exact stepAtImp.mpr ⟨l,m,le _ _ _ hl,le _ _ _ hm,hi⟩
  · refine stepAtAll.mpr ⟨fun y hy => (ex y hy).imp fun _ => le _ _ _,?_⟩
    have eq : (∀ y, inV W y η → J (W.pair y s) a (W.num 1)) ↔
        ∀ y, inV W y η → K (W.pair y s) a (W.num 1) := by
      refine ⟨fun h y hy => le _ _ _ (h y hy),?_⟩
      intro h y hy
      obtain ⟨j,hj⟩ := ex y hy
      rwa [← con _ _ _ _ hj (h y hy)]
    rwa [← eq]

theorem evalOut (d : Def₂ W.r P) (f : Functional P)
    {s a i} (h : Eval W P A η s a i) : EvalStep W P A η (Eval W P A η) s a i := by
  obtain ⟨g,hg,sg⟩ := h
  have sub : ∀ x y z, tab W g x y z → Eval W P A η x y z :=
    fun _ _ _ h => ⟨g,h,sg⟩
  exact stepExpand sub (fun y x z w h => evalUnique H d f y x z w (sub _ _ _ h)) (sg _ _ _ hg)

theorem evalAdjoin (d : Def₂ W.r P) (f : Functional P) {s a i g}
    (hg : Good W P A η g) (h : EvalStep W P A η (tab W g) s a i) :
    Eval W P A η s a i := by
  obtain ⟨u,hu⟩ := adjoin H g (W.pair s (W.pair a i))
  have sub : ∀ x y z, tab W g x y z → Eval W P A η x y z :=
    fun _ _ _ t => ⟨g,t,hg⟩
  have inc : ∀ x y z, tab W g x y z → tab W u x y z :=
    fun _ _ _ t => (hu _).mpr (.inr t)
  have new := stepExpand sub
    (fun y x z w t => evalUnique H d f y x z w (sub _ _ _ t)) h
  have con (y) : Consistent (tab W g) (tab W u) y := by
    intro x z w t r
    rcases (hu _).mp r with e|e
    · simp only [pairEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      apply stepUnique H d f _ _ _ _ (evalOut H d f (sub _ _ _ t)) new
      exact fun _ _ _ => ⟨evalUnique H d f _,fun _ _ _ => ⟨evalUnique H d f _,evalUnique H d f _⟩⟩
    · exact evalUnique H d f _ _ _ _ (sub _ _ _ t) (sub _ _ _ e)
  refine ⟨u,(hu _).mpr (.inl rfl),?_⟩
  intro x y z t
  apply stepExpand inc con
  rcases (hu _).mp t with e|e
  · simp only [pairEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact h
  · exact hg x y z e

theorem goodUnion (d : Def₂ W.r P) (f : Functional P) {u}
    {B : M → Prop} (hu : ∀ z, W.r z u ↔ ∃ g, B g ∧ W.r z g)
    (valid : ∀ g, B g → Good W P A η g) : Good W P A η u := by
  intro x y z t
  obtain ⟨g,b,hg⟩ := (hu _).mp t
  apply stepExpand (J := tab W g) (K := tab W u)
    (fun _ _ _ h => (hu _).mpr ⟨g,b,h⟩) _ (valid g b _ _ _ hg)
  intro a s i j hi hj
  obtain ⟨k,bk,hk⟩ := (hu _).mp hj
  exact evalUnique H d f (A := A) (η := η) a s i j ⟨g,hi,valid g b⟩ ⟨k,hk,valid k bk⟩


end PC2D1.FND06.D01_09c2

namespace PC2D1.FND06.D01_09c2
open JointFoundations.FND02.Reflection
variable {M : Type u} {W : World M} [Nonempty M] {α : Type} (H : modelsZF W.r)
include H

variable {R P Q : M → M → Prop}
variable {A : Stage M} {η : M}

theorem dFixedV (η : M) (i : α) : D W.r (fun s => inV W (s i) η) :=
  (dInV H (some i) none).sub (fun j => j.elim (.inr η) Sum.inl)
local macro "solveTable" h:ident d:ident e:term : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine dHolds $h _ _
    | refine dFixedV $h _ _
    | refine dAtomTerm $h $e $d _ _ _
    | refine dInj $h _ _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

set_option maxHeartbeats 600000 in
theorem dGood (d : Def₂ W.r P) (A : Stage M) (η : M) (g : α) :
    D W.r (fun s => Good W P A η (s g)) := by
  unfold Good EvalStep Sign tab
  solveTable H d true

theorem dEval (d : Def₂ W.r P) (A : Stage M) (η : M) (s a i : α) :
    D W.r (fun v => Eval W P A η (v s) (v a) (v i)) := by
  change D W.r (fun v => ∃ g, tab W g (v s) (v a) (v i) ∧ Good W P A η g)
  apply D.ex
  exact (dj H none (some s) (some a) (some i)).and (dGood H d A η none)

theorem collectEval (d : Def₂ W.r P) (f : Functional P) (o : IsOrdinal W.r η)
    {s a} (ex : ∀ y, inV W y η → ∃ i, Eval W P A η (W.pair y s) a i) :
    ∃ g, Good W P A η g ∧ ∀ y, inV W y η → ∃ i, tab W g (W.pair y s) a i := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  obtain ⟨T,hT⟩ := (V.2.2.1 η ((ordinalRealize W.r (fun _ => η) ()).2.1.mp o)).exists
  let rel := fun y g => Good W P A η g ∧ ∃ i, tab W g (W.pair y s) a i
  have defRel : D W.r (fun t : Bool → M => rel (t true) (t false)) := by
    apply D.and
    · exact dGood H d A η false
    apply D.ex
    unfold tab
    refine tmem _ ?_
    repeat' first | refine tvar _ | refine tconst _ | apply tpair H
  obtain ⟨k,p,v,hp⟩ := D.binary (R := rel) defRel
  have tot (y) (hy : W.r y T) : ∃ g, instanceRel W.r p v y g := by
    obtain ⟨i,g,hi,hg⟩ := ex y ((inVIff H V hT y).mpr hy)
    exact ⟨g,(hp _ _).mpr ⟨hg,i,hi⟩⟩
  obtain ⟨b,hb⟩ := collectionScheme W.r H p v T tot
  obtain ⟨l,p',v',hp'⟩ := one (P := Good W P A η) (dGood H d A η ())
  obtain ⟨c,hc,_⟩ := exactSubset W.r H p' v' b
  simp_rw [hp'] at hc
  obtain ⟨u,hu⟩ := (unionSemantics W.r).mp (H _ ((memZF _).mpr (by simp))) c
  refine ⟨u,goodUnion H d f hu (fun g h => ((hc g).mp h).2),?_⟩
  intro y hy
  obtain ⟨g,hg,he⟩ := hb y ((inVIff H V hT y).mp hy)
  obtain ⟨h,i,hi⟩ := (hp _ _).mp he
  exact ⟨i,(hu _).mpr ⟨g,(hc _).mpr ⟨hg,h⟩,hi⟩⟩

theorem evalEq (d : Def₂ W.r P) (f : Functional P) (o : IsOrdinal W.r η)
    {s a i} : Eval W P A η s a i ↔ EvalStep W P A η (Eval W P A η) s a i := by
  refine ⟨evalOut H d f,?_⟩
  rintro (e|⟨a,b,l,m,rfl,⟨g,hg,sg⟩,⟨k,hk,sk⟩,hi⟩|⟨a,rfl,ex,hi⟩)
  · exact deriveAtom (fun _ => .inl e)
  · obtain ⟨u,hu⟩ := unionPair H g k
    have gu : Good W P A η u := by
      apply goodUnion H d f (B := fun t => t = g ∨ t = k)
      · intro z
        rw [hu]
        constructor
        · rintro (h|h)
          · exact ⟨g,.inl rfl,h⟩
          · exact ⟨k,.inr rfl,h⟩
        · rintro ⟨t,rfl|rfl,h⟩
          · exact .inl h
          · exact .inr h
      · rintro t (rfl|rfl)
        · exact sg
        · exact sk
    exact evalAdjoin H d f gu (stepAtImp.mpr ⟨l,m,(hu _).mpr (.inl hg),(hu _).mpr (.inr hk),hi⟩)
  · obtain ⟨g,good,hg⟩ := collectEval H d f o ex
    refine evalAdjoin H d f good (stepAtAll.mpr ⟨hg,?_⟩)
    have e : (∀ y, inV W y η → tab W g (W.pair y s) a (W.num 1)) ↔
        ∀ y, inV W y η → Eval W P A η (W.pair y s) a (W.num 1) := by
      refine ⟨fun h y hy => ⟨g,h _ hy,good⟩,?_⟩
      intro h y hy
      obtain ⟨j,hj⟩ := hg y hy
      rwa [← evalUnique H d f _ _ j _ ⟨g,hj,good⟩ (h y hy)]
    rwa [e]


omit H [Nonempty M] in
theorem atomSwap {a b} (h : Internal.atom W R a b) :
    Internal.atom W (fun v w => R w v) b a := by
  have swap {i t u} (h : Internal.args W R i t u) :
      Internal.args W (fun v w => R w v) i u t := by
    refine ⟨h.2.1,h.1,?_⟩
    intro j hj
    obtain ⟨v,w,hv,hw,r⟩ := h.2.2 j hj
    exact ⟨w,v,hw,hv,r⟩
  rcases h with ⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨_,_,_,_,_,tag,rfl,hv,hw,rfl⟩)
  · exact .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,hp,rfl,hv,hw,swap hx,rfl⟩))
  · exact .inr (.inr (.inr ⟨_,_,_,_,_,_,_,hi,rfl,hv,hw,swap hx,rfl⟩))

theorem evalAgree (dr : Def₂ W.r R) (dp : Def₂ W.r P) (dq : Def₂ W.r Q)
    (fp : Functional P) (fq : Functional Q) (agree : Agree R P Q)
    (A : Stage M) (o : IsOrdinal W.r η) :
    ∀ x t s, Aligned W t s → ∀ y, Ren W R t x y →
      ∀ i, Eval W P A η s x i ↔ Eval W Q A η s y i := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dRen H dr _ _ _ | refine dEval H dp A η _ _ _ | refine dEval H dq A η _ _ _
                  | refine dAligned H _ _ | apply D.all | apply diff | apply D.imp
  intro x ih t s e y r i
  rw [evalEq H dp fp o, evalEq H dq fq o]
  rcases (renEq H).mp r with a|⟨p,q,u,v,rfl,rfl,hp,hq⟩|⟨p,u,rfl,rfl,hp⟩
  · have eq := atomAgree H (termAgree H dr dp dq agree e) _ _ a
    constructor
    · intro l
      obtain ⟨b,hb,k⟩ := stepAtAtom a l
      exact .inl ⟨b,(eq b).mp hb,k⟩
    · intro l
      obtain ⟨b,hb,k⟩ := stepAtAtom (atomSwap a) l
      exact .inl ⟨b,(eq b).mpr hb,k⟩
  · obtain ⟨l,m⟩ := (ih _ _ rfl).2 _ _ rfl
    simp only [stepAtImp,l t s e u hp,m t s e v hq]
  · have eq (z i) := (ih _ _ rfl).1 _ _ (alignPush H z e) u hp i
    simp only [stepAtAll,eq]

local macro "deriveLogic2" h:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])
theorem dValue (n k δ x : M) : Def₂ W.r (Internal.value W n k δ x) := by
  have code (n k δ x a b : Fin 6) : D W.r (fun s =>
      Internal.value W (s n) (s k) (s δ) (s x) (s a) (s b)) := by
    unfold Internal.value
    deriveLogic2 H
  intro β a b
  exact (code 0 1 2 3 4 5).sub ![.inr n,.inr k,.inr δ,.inr x,.inl a,.inl b]

theorem valueUnique (n k δ x : M) : Functional (Internal.value W n k δ x) := by
  intro a b c h g
  rcases h with ⟨i,hi,rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,rfl⟩ <;>
    simp [Internal.value,pairEq,numEq] at g
  · exact getUnique H hb g.2
  · exact g.symm
  · exact g.symm
  · aesop


end PC2D1.FND06.D01_09c2

namespace PC2D1.FND06.D01_09c2
open JointFoundations.FND02.Reflection
variable {M : Type u} {W : World M} [Nonempty M] {α : Type} (H : modelsZF W.r)
include H
local macro "freeLogic" h:ident g:ident : tactic =>
  `(tactic| repeat' first
    | refine dGet $h _ _ _
    | refine dVec $h _ _
    | refine dInV $h _ _
    | refine dNat _ _
    | refine deq _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine teq _ ?_
    | refine tmem _ ?_
    | refine tvar _
    | refine tconst _
    | apply tpair $h
    | refine $g _ _ _
    | refine dFixedV $h _ _
    | apply D.ex
    | apply D.all
    | apply D.and
    | apply dor
    | apply diff
    | apply D.neg
    | apply D.imp
    | dsimp only [Function.comp_apply])

set_option maxHeartbeats 700000 in
theorem dFree (n κ : M) (p l : Option M) : Def₂ W.r (Internal.free W n κ p l) := by
  intro β v w
  have get (t : M) : Def₂ W.r (Internal.Get W t) :=
    fun i j => (dGet H none (some i) (some j)).sub (fun k => k.elim (.inr t) Sum.inl)
  cases p <;> cases l <;> unfold Internal.free <;> dsimp only [Option.elim] <;>
    freeLogic H get

theorem translate {η δ n x l m z κ} (S : Stage M) {p k : Option M}
    (o : IsOrdinal W.r η)
    (h : Renaming W.r (Internal.free W n l none none) (Internal.free W n l p k)
      (Internal.free W m κ none none))
    (e : Agree (Internal.free W n l p k) (Internal.value W n l δ x)
      (Internal.value W m κ δ z)) : Translation W S η δ n x l m z κ p k := by
  have aligned : Aligned W (W.num 0) (W.num 0) := deriveAtom fun _ => .inl ⟨rfl,rfl⟩
  have eq := evalAgree H h.mid (dValue H n l δ x) (dValue H m κ δ z)
    (valueUnique H n l δ x) (valueUnique H m κ δ z) e S o
  intro c
  constructor
  · rintro ⟨legal,t⟩
    obtain ⟨d,hd⟩ := renTotal H h c _ c legal
    exact ⟨d,hd,(renValid H h c _ _ hd).2,(eq c _ _ aligned d hd (W.num 1)).mp t⟩
  · rintro ⟨d,hd,_,t⟩
    exact ⟨(renValid H h c _ d hd).1,(eq c _ _ aligned d hd (W.num 1)).mpr t⟩

theorem slotTranslation {η n m p x z κ} (S : Stage M) (δ : M)
    (o : IsOrdinal W.r η) (hp : Internal.Inj W n m p) (h : Internal.Match W n p x z) :
    Translation W S η δ n x κ m z κ (some p) none := by
  have slot {i j} (hi : W.r i n) (hj : Internal.Get W p i j) : W.r j m := by
    obtain ⟨k,hk,km⟩ := hp.2.2.2.1 i hi
    rwa [getUnique H hj hk]
  apply translate H S o
  · refine ⟨dFree H _ _ _ _,dFree H _ _ _ _,dFree H _ _ _ _,?_,?_⟩
    · rintro a b (⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,hu,rfl,_⟩)
      · obtain ⟨j,hj,_⟩ := hp.2.2.2.1 i hi
        exact ⟨_,.inl ⟨_,hi,rfl,j,hj,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))⟩
    · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
      · exact ⟨.inl ⟨_,hi,rfl,_,rfl,rfl⟩,.inl ⟨_,slot hi hj,rfl,_,rfl,rfl⟩⟩
      · constructor <;> exact .inr (.inl ⟨rfl,rfl⟩)
      · constructor <;> exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · constructor <;> exact .inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))
  · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩) y
    · obtain ⟨k,v,hk,hv,hz⟩ := h i hi
      have eq := getUnique H (i := i) (t := p) (y := j) hj hk
      subst k
      simp [Internal.value,pairEq,numEq,hi,slot hi hj]
      exact ⟨fun r => (getUnique H hv r) ▸ hz, fun r => (getUnique H hz r) ▸ hv⟩
    all_goals simp [Internal.value,pairEq,numEq]

theorem inVMono {l κ x} (o : IsOrdinal W.r κ) (lt : W.r l κ) (h : inV W x l) : inV W x κ := by
  obtain ⟨_,a,g,hx,hg,tr,r,b,hb,hlt⟩ := h
  exact ⟨o,a,g,hx,hg,tr,r,b,hb,((ordinalRealize W.r (fun _ => κ) ()).2.1.mp o).1 _ lt _ hlt⟩

theorem domainTranslation {η l κ} (S : Stage M) (δ n x : M) (o : IsOrdinal W.r η)
    (ok : IsOrdinal W.r κ) (lt : W.r l κ) : Translation W S η δ n x l n x κ none (some l) := by
  have lk := ordinalInV H ok lt
  apply translate H S o
  · refine ⟨dFree H _ _ _ _,dFree H _ _ _ _,dFree H _ _ _ _,?_,?_⟩
    · rintro a b (⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,hu,rfl,_⟩)
      · exact ⟨_,.inl ⟨_,hi,rfl,i,rfl,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))⟩
    · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
      · change j = i at hj
        subst j
        constructor <;> exact .inl ⟨_,hi,rfl,_,rfl,rfl⟩
      · constructor <;> exact .inr (.inl ⟨rfl,rfl⟩)
      · exact ⟨.inr (.inr (.inl ⟨rfl,rfl⟩)),.inr (.inr (.inr ⟨_,lk,rfl,rfl⟩))⟩
      · exact ⟨.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩)),
          .inr (.inr (.inr ⟨_,inVMono H ok lt hu,rfl,rfl⟩))⟩
  · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩) y
    · change j = i at hj
      subst j
      simp [Internal.value,pairEq,numEq]
    · simp [Internal.value,pairEq,numEq]
    · simp [Internal.value,pairEq,numEq,Option.elim]
      grind
    · have hk := inVMono H ok lt hu
      simp [Internal.value,pairEq,numEq]
      grind

omit H in
theorem subtuple : Expected.subtuple.{u} := by
  intro B _ U Z A η δ n m p x z κ b r hp hx h
  have hz : modelsZF U.r := fun _ t => Z _ (.inr t)
  exact slotsOfTranslation Z r hp hx h (slotTranslation hz _ _ r.2.2.1.1 hp h)

omit H in
theorem restrictSlots : Expected.restrictSlots.{u} := subtupleSpecialization subtuple

omit H in
theorem projection : Expected.projection.{u} := by
  intro B _ U Z A η δ n x κ b l r hl le
  have hz : modelsZF U.r := fun _ t => Z _ (.inr t)
  exact projectOfTranslation Z r hl le (domainTranslation hz _ _ _ _ r.2.2.1.1 r.1.1)


end PC2D1.FND06.D01_09c2

section
open PC2D1.FND06.PreExtender
namespace PC2D1.FND06.D01_09c2.FiniteLaws
variable {M : Type u} {N : Type v} {B : Base M N} {E : B.Action}

def One (E : B.Action) (A : B.K → Prop) (D : B.Lg → Prop) : Prop :=
  ∃ X : B.Input, (∀ x, A x ↔ x ∈ X.val) ∧ ∀ x, D x ↔ x ∈ E X

def Two (E : B.Action) (A : B.K → B.K → Prop) (D : B.Lg → B.Lg → Prop) : Prop :=
  ∃ X : B.Input, (∀ x y, A x y ↔ B.small.pair x y ∈ X.val) ∧
    ∀ x y, D x y ↔ B.large.pair x y ∈ E X

def Three (E : B.Action) (A : B.K → B.K → B.K → Prop) (D : B.Lg → B.Lg → B.Lg → Prop) : Prop :=
  ∃ X : B.Input, (∀ x y z, A x y z ↔ B.small.pair (B.small.pair x y) z ∈ X.val) ∧
    ∀ x y z, D x y z ↔ B.large.pair (B.large.pair x y) z ∈ E X

/-- Finite presentation of preservation using sets of codes for at most three variables. -/
structure Laws (E : B.Action) : Prop where
  top : One E (fun _ => True) (fun _ => True)
  fixed : ∀ a : B.K, One E (fun x => B.r x.val a.val) (fun x => B.r x.val a.val)
  mem : ∀ X : B.Input, ∀ a, B.lift a ∈ E X ↔ a ∈ X.val
  neg : ∀ {A D}, One E A D → One E (fun x => ¬ A x) (fun x => ¬ D x)
  inter : ∀ {A D C F}, One E A D → One E C F → One E (fun x => A x ∧ C x) (fun x => D x ∧ F x)
  eq : Two E Eq Eq
  ord : Two E (fun x y => B.r x.val y.val) (fun x y => B.r x.val y.val)
  weaken : ∀ {A D}, One E A D → Two E (fun x _ => A x) (fun x _ => D x)
  diag : ∀ {A D}, Two E A D → One E (fun x => A x x) (fun x => D x x)
  left : ∀ {A D}, Two E A D → Three E (fun x _ z => A x z) (fun x _ z => D x z)
  right : ∀ {A D}, Two E A D → Three E (fun _ y z => A y z) (fun _ y z => D y z)
  rotate : ∀ {A D}, Three E A D → Three E (fun x y z => A y z x) (fun x y z => D y z x)
  exchange : ∀ {A D}, Three E A D → Three E (fun x y z => A x z y) (fun x y z => D x z y)
  contract : ∀ {A D}, Three E A D → Two E (fun x y => A x x y) (fun x y => D x x y)
  bounded : ∀ {A D}, Two E A D →
    Two E (fun x y => ∃ z, B.r z.val y.val ∧ A x z) (fun x y => ∃ z, B.r z.val y.val ∧ D x z)
  swap : ∀ {A D}, Two E A D → Two E (fun x y => A y x) (fun x y => D y x)

theorem oneMaps {A D} : One E A D ↔ B.Maps E 1 (fun t => A (t 0)) (fun t => D (t 0)) := by
  constructor
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun t => h _,fun t => g _⟩
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun x => h ![x],fun x => g ![x]⟩

theorem twoMaps {A D} : Two E A D ↔
    B.Maps E 2 (fun t => A (t 0) (t 1)) (fun t => D (t 0) (t 1)) := by
  constructor
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun t => h _ _,fun t => g _ _⟩
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun x y => h ![x,y],fun x y => g ![x,y]⟩

theorem threeMaps {A D} : Three E A D ↔
    B.Maps E 3 (fun t => A (t 0) (t 1) (t 2)) (fun t => D (t 0) (t 1) (t 2)) := by
  constructor
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun t => h _ _ _,fun t => g _ _ _⟩
  · rintro ⟨X,h,g⟩
    exact ⟨X,fun x y z => h ![x,y,z],fun x y z => g ![x,y,z]⟩

theorem necessary (h : Preserves B E) : Laws E where
  top := oneMaps.mpr (h.top 1)
  fixed a := oneMaps.mpr (h.fixed a)
  mem := h.membership
  neg a := oneMaps.mpr (h.neg (oneMaps.mp a))
  inter a b := oneMaps.mpr (h.inter (oneMaps.mp a) (oneMaps.mp b))
  eq := twoMaps.mpr h.equality
  ord := twoMaps.mpr h.order
  weaken a := twoMaps.mpr (h.subst (oneMaps.mp a) ![0])
  diag a := oneMaps.mpr (h.subst (twoMaps.mp a) ![0,0])
  left a := threeMaps.mpr (h.subst (twoMaps.mp a) ![0,2])
  right a := threeMaps.mpr (h.subst (twoMaps.mp a) ![1,2])
  rotate a := threeMaps.mpr (h.subst (threeMaps.mp a) ![1,2,0])
  exchange a := threeMaps.mpr (h.subst (threeMaps.mp a) ![0,2,1])
  contract a := twoMaps.mpr (h.subst (threeMaps.mp a) ![0,0,1])
  swap a := twoMaps.mpr (h.subst (twoMaps.mp a) ![1,0])
  bounded a := by
    have g := h.bounded (h.subst (twoMaps.mp a) (m := 3) ![0,2]) (1 : Fin 2)
    apply twoMaps.mpr
    exact g


noncomputable section

def split {r : M → M → Prop} {a : M} (C : Coding r a) (z : Below r a) :
    Below r a × Below r a := ((C.onto z).choose, (C.onto z).choose_spec.choose)

theorem split_spec {r : M → M → Prop} {a : M} (C : Coding r a) (x : Below r a) :
    C.pair (split C x).1 (split C x).2 = x := (C.onto x).choose_spec.choose_spec

@[simp] theorem split_pair {r : M → M → Prop} {a : M} (C : Coding r a) (x y : Below r a) :
    split C (C.pair x y) = (x,y) := by
  obtain ⟨l,r⟩ := C.inj _ _ _ _ (split_spec C (C.pair x y))
  exact Prod.ext l r

theorem unpack {A D} :
    Two E A D ↔ Three E (fun x y => A (B.small.pair x y)) (fun x y => D (B.large.pair x y)) := by
  constructor
  · rintro ⟨X,a,b⟩
    exact ⟨X,fun _ _ => a _,fun _ _ => b _⟩
  · rintro ⟨X,a,b⟩
    refine ⟨X,?_,?_⟩
    · intro x
      obtain ⟨i,j,rfl⟩ := B.small.onto x
      exact a i j
    · intro x
      obtain ⟨i,j,rfl⟩ := B.large.onto x
      exact b i j

def Pull (E : B.Action) (f : B.K → B.K) (g : B.Lg → B.Lg) :=
  ∀ {A D}, Two E A D → Two E (fun x y => A (f x) y) (fun x y => D (g x) y)

theorem pullLeft (h : Laws E) :
    Pull E (fun x => (split B.small x).1) (fun x => (split B.large x).1) := by
  intro A D a
  apply unpack.mpr
  simpa using h.left a

theorem pullRight (h : Laws E) :
    Pull E (fun x => (split B.small x).2) (fun x => (split B.large x).2) := by
  intro A D a
  apply unpack.mpr
  simpa using h.right a

variable {f f' : B.K → B.K} {g g' : B.Lg → B.Lg}

theorem pullLast (h : Laws E) (p : Pull E f g) {A D} (a : Three E A D) :
    Three E (fun x y z => A x y (f z)) (fun x y z => D x y (g z)) := by
  let C := fun x => A (split B.small x).1 (split B.small x).2
  let F := fun x => D (split B.large x).1 (split B.large x).2
  have b : Two E C F := by
    apply unpack.mpr
    simpa [C,F] using a
  simpa [C,F] using unpack.mp (h.swap (p (h.swap b)))

theorem pullPair (h : Laws E) (p : Pull E f g) (q : Pull E f' g') :
    Pull E (fun x => B.small.pair (f x) (f' x)) (fun x => B.large.pair (g x) (g' x)) := by
  intro A D a
  have b := h.rotate (pullLast h p (h.rotate (h.rotate (unpack.mp a))))
  exact h.contract (h.exchange (pullLast h q (h.exchange b)))

theorem pullOne (h : Laws E) (p : Pull E f g) {A D} (a : One E A D) :
    One E (fun x => A (f x)) (fun x => D (g x)) :=
  h.diag (p (h.weaken a))


def decode {r : M → M → Prop} {a : M} (C : Coding r a) :
    (n : ℕ) → Below r a → Fin (n+1) → Below r a
  | 0, x => fun _ => x
  | n+1,x => Fin.snoc (α := fun _ => Below r a)
      (decode C n (split C x).1) (split C x).2

@[simp] theorem decode_tuple {r : M → M → Prop} {a : M} (C : Coding r a)
    (n : ℕ) (t : Fin (n+1) → Below r a) : decode C n (PC2D1.FND06.PreExtender.tuple C.pair n t) = t := by
  induction n with
  | zero =>
    funext i
    rw [show i = 0 from Fin.ext (by omega)]
    rfl
  | succ n ih =>
    rw [PC2D1.FND06.PreExtender.tuple,decode,split_pair]
    simp [ih]
    funext i
    cases i using Fin.lastCases <;> simp

@[simp] theorem tuple_decode {r : M → M → Prop} {a : M} (C : Coding r a)
    (n : ℕ) (x : Below r a) : PC2D1.FND06.PreExtender.tuple C.pair n (decode C n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [PC2D1.FND06.PreExtender.tuple,decode]
    simp [ih,split_spec]

theorem pullSlot (h : Laws E) (n : ℕ) (i : Fin (n+1)) :
    Pull E (fun x => decode B.small n x i) (fun x => decode B.large n x i) := by
  induction n with
  | zero => exact fun a => a
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp only [decode,Fin.snoc_last]; exact pullRight h
    | cast i =>
      simp only [decode,Fin.snoc_castSucc]
      intro A D a
      exact pullLeft h (ih i a)

theorem pullTuple (h : Laws E) (n m : ℕ) (l : Fin (n+1) → Fin (m+1)) :
    Pull E (fun x => PC2D1.FND06.PreExtender.tuple B.small.pair n (decode B.small m x ∘ l))
      (fun x => PC2D1.FND06.PreExtender.tuple B.large.pair n (decode B.large m x ∘ l)) := by
  induction n with
  | zero => exact pullSlot h m (l 0)
  | succ n ih => exact pullPair h (ih (fun i => l i.castSucc)) (pullSlot h m (l (Fin.last _)))

theorem mapsOne {n} {A D} :
    B.Maps E (n+1) A D ↔
    One E (fun x => A (decode B.small n x)) (fun x => D (decode B.large n x)) := by
  constructor
  · rintro ⟨X,a,d⟩
    exact ⟨X,fun x => by simpa using a (decode B.small n x),
      fun x => by simpa using d (decode B.large n x)⟩
  · rintro ⟨X,a,d⟩
    exact ⟨X,fun t => by simpa using a (PC2D1.FND06.PreExtender.tuple B.small.pair n t),
      fun t => by simpa using d (PC2D1.FND06.PreExtender.tuple B.large.pair n t)⟩

theorem substAll (h : Laws E) {n m} {A D} (a : B.Maps E n A D) (l : Fin n → Fin m) :
    B.Maps E m (fun t => A (t ∘ l)) (fun t => D (t ∘ l)) := by
  cases n with
  | zero =>
    have e : ∀ {X : Type u} (t : Fin m → X), t ∘ l = Fin.elim0 := by
      intro X t
      funext i
      exact Fin.elim0 i
    change A Fin.elim0 ↔ D Fin.elim0 at a
    simp only [e]
    by_cases ha : A Fin.elim0
    · have hd := a.mp ha
      cases m with
      | zero => exact a
      | succ m =>
        apply mapsOne.mpr
        simpa [ha,hd] using h.top
    · have hd := mt a.mpr ha
      cases m with
      | zero => exact a
      | succ m =>
        apply mapsOne.mpr
        simpa [ha,hd] using h.neg h.top
  | succ n =>
    cases m with
    | zero => exact Fin.elim0 (l 0)
    | succ m =>
      obtain ⟨X,ax,dx⟩ := a
      apply mapsOne.mpr
      have t : One E (fun x => x ∈ X.val) (fun x => x ∈ E X) :=
        ⟨X,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
      simp only [ax,dx]
      exact pullOne h (pullTuple h n m l) t


theorem boundedAll (h : Laws E) {n} {A D} (a : B.Maps E (n+1) A D) (i : Fin n) :
    B.Maps E n (project (fun x y => B.r x.val y.val) i A)
      (project (fun x y => B.r x.val y.val) i D) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨X,hx,dx⟩ := a
    have t : Two E (fun x y => B.small.pair x y ∈ X.val)
        (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have e := h.diag (pullSlot h n i (h.swap (h.bounded t)))
    apply mapsOne.mpr
    change One E (fun x => ∃ z : B.K, B.r z.val (decode B.small n x i).val ∧
      A (Fin.snoc (α := fun _ => B.K) (decode B.small n x) z))
      (fun x => ∃ z : B.Lg, B.r z.val (decode B.large n x i).val ∧
      D (Fin.snoc (α := fun _ => B.Lg) (decode B.large n x) z))
    simp only [hx,dx,PC2D1.FND06.PreExtender.tuple,Fin.snoc_last,Fin.snoc_castSucc,tuple_decode]
    exact e

theorem sufficient (h : Laws E) : Preserves B E where
  top n := by
    cases n with
    | zero => exact Iff.rfl
    | succ n => exact mapsOne.mpr h.top
  fixed a := oneMaps.mp (h.fixed a)
  membership := h.mem
  neg := by
    intro n A D a
    cases n with
    | zero => exact not_congr a
    | succ n => exact mapsOne.mpr (h.neg (mapsOne.mp a))
  inter := by
    intro n A D C F a b
    cases n with
    | zero => exact and_congr a b
    | succ n => exact mapsOne.mpr (h.inter (mapsOne.mp a) (mapsOne.mp b))
  subst := fun a i => substAll h a i
  equality := twoMaps.mp h.eq
  order := twoMaps.mp h.ord
  coding := by
    intro n
    obtain ⟨X,hx,dx⟩ := h.eq
    exact ⟨X,fun t => hx _ _,fun t => dx _ _⟩
  bounded := fun a i => boundedAll h a i

theorem preserves_iff : Preserves B E ↔ Laws E := ⟨necessary,sufficient⟩
end
end PC2D1.FND06.D01_09c2.FiniteLaws
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2
namespace Uniform

variable {α β : Type}

abbrev Family (α : Type) := ∀ {M : Type u}, World M → (α → M) → Prop

def U (R : Family.{u} α) : Prop :=
  ∃ p : Form α, ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ s, Core.satisfies W.r p s ↔ R W s

variable {P Q : Family.{u} α}

theorem U.congr (h : U P) (e : ∀ {M : Type u} [Nonempty M] (W : World M),
    SetTheory.models W.r Core.ZFC → ∀ s, P W s ↔ Q W s) : U Q := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun W Z s => (hp W Z s).trans (e W Z s)⟩

theorem U.sub (h : U P) (f : α → β) : U (fun W s => P W (s ∘ f)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Formula.relabel f p,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel.trans (hp W Z _)

theorem U.and (a : U P) (b : U Q) : U (fun W s => P W s ∧ Q W s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p ⊓ q,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_inf.trans (and_congr (hp W Z s) (hq W Z s))

theorem U.neg (a : U P) : U (fun W s => ¬ P W s) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p.not,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_not.trans (not_congr (hp W Z s))

theorem U.imp (a : U P) (b : U Q) : U (fun W s => P W s → Q W s) :=
  (a.and b.neg).neg.congr fun _ _ _ => by simp

theorem U.or (a : U P) (b : U Q) : U (fun W s => P W s ∨ Q W s) :=
  (a.neg.and b.neg).neg.congr fun _ _ _ => by tauto

theorem U.iff (a : U P) (b : U Q) : U (fun W s => P W s ↔ Q W s) :=
  ((a.imp b).and (b.imp a)).congr fun _ _ _ => iff_iff_implies_and_implies.symm

variable {R : ∀ {M : Type u}, World M → (α → M) → M → Prop}

theorem U.all (h : U (fun W (s : Option α → _) => R W (s ∘ some) (s none))) :
    U (fun W s => ∀ x, R W s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.univ p,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact (univClause _ _).trans (forall_congr' fun x => hp W Z (fun i => i.elim x s))

theorem U.ex (h : U (fun W (s : Option α → _) => R W (s ∘ some) (s none))) :
    U (fun W s => ∃ x, R W s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.exist p,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact (existClause _ _).trans (exists_congr fun x => hp W Z (fun i => i.elim x s))

theorem mem (a b : α) : U.{u} (fun W s => W.r (s a) (s b)) :=
  ⟨Core.mem a b,fun _ _ _ => Iff.rfl⟩

theorem eq (a b : α) : U.{u} (fun _ s => s a = s b) :=
  ⟨Core.eq a b,fun _ _ _ => Iff.rfl⟩

theorem gv (g i j : α) : U.{u} (fun W s => graphValue W.r (s g) (s i) (s j)) :=
  ⟨Core.eval g i j,fun W _ s => (graphFormulas W.r s g i j).2.1⟩

theorem graph (g i : α) : U.{u} (fun W s => graphOn W.r (s g) (s i)) :=
  ⟨Core.functionGraph g i,fun W _ s => (graphFormulas W.r s g i i).2.2.1⟩

theorem ord (a : α) : U.{u} (fun W s => IsOrdinal W.r (s a)) := by
  refine ⟨Formula.relabel (fun _ => a) (Core.ordinal ()),?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel

theorem pair (a b c : α) : U.{u} (fun W s => s c = W.pair (s a) (s b)) := by
  refine ⟨Core.pair a b c,?_⟩
  intro M _ W Z s
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  exact (graphFormulas W.r s a b c).1.trans
    ⟨fun e => (pairExists W.r H _ _).unique e (W.pairs _ _),fun e => e.symm ▸ W.pairs _ _⟩

local macro "ulogic" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine ord _
    | refine gv _ _ _
    | refine graph _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem level (a b : α) : U.{u} (fun W s => inV W (s a) (s b)) := by
  unfold inV
  ulogic


def T (f : ∀ {M : Type u}, World M → (α → M) → M) : Prop :=
  ∀ {β : Type} (r : α → β) (z : β), U (fun W s => s z = f W (s ∘ r))

theorem var (i : α) : T.{u} (fun _ s => s i) := fun r z => eq z (r i)

theorem numeral (k : ℕ) : T.{u} (α := α) (fun W _ => W.num k) := by
  suffices ∀ i, ∀ {β : Type} (z : β), U.{u} (fun W s => s z = W.num i) from fun {_} _ z => this k z
  intro i
  induction i with
  | zero =>
    intro β z
    have t : U.{u} (fun W s => ∀ y, ¬ W.r y (s z)) := by ulogic
    apply t.congr
    intro M _ W Z s
    have H : modelsZF W.r := fun _ h => Z _ (.inr h)
    constructor
    · exact fun h => setExt H fun y => iff_of_false (h y) (W.zero y)
    · intro e
      rw [e]
      exact W.zero
  | succ i ih =>
    intro β z
    have t : U.{u} (fun W s => ∃ x, x = W.num i ∧ ∀ y, W.r y (s z) ↔ W.r y x ∨ y = x) := by
      apply U.ex
      apply U.and
      · exact ih none
      ulogic
    apply t.congr
    intro M _ W Z s
    have H : modelsZF W.r := fun _ h => Z _ (.inr h)
    constructor
    · rintro ⟨_,rfl,e⟩
      exact setExt H fun y => (e y).trans (W.succ i y).symm
    · intro e
      rw [e]
      exact ⟨_,rfl,W.succ i⟩

variable {f g : ∀ {M : Type u}, World M → (α → M) → M}

theorem tpair (p : T f) (q : T g) : T (fun W s => W.pair (f W s) (g W s)) := by
  intro β r z
  have t : U (fun W s => ∃ x, x = f W (s ∘ r) ∧
      ∃ y, y = g W (s ∘ r) ∧ s z = W.pair x y) := by
    apply U.ex
    apply U.and
    · exact p (some ∘ r) none
    apply U.ex
    exact (q (some ∘ some ∘ r) none).and (pair (some none) none (some (some z)))
  exact t.congr fun _ _ _ => by simp

theorem teq (p : T f) (q : T g) : U (fun W s => f W s = g W s) := by
  have t : U (fun W s => ∃ x, x = f W s ∧ x = g W s) := by
    apply U.ex
    exact (p some none).and (q some none)
  exact t.congr fun _ _ _ => by simp

theorem tmem (p : T f) (q : T g) : U (fun W s => W.r (f W s) (g W s)) := by
  have t : U (fun W s => ∃ x, x = f W s ∧ ∃ y, y = g W s ∧ W.r x y) := by
    apply U.ex
    apply U.and
    · exact p some none
    apply U.ex
    exact (q (some ∘ some) none).and (mem (some none) none)
  exact t.congr fun _ _ _ => by simp

theorem natural (i : α) : U.{u} (fun W s => Internal.NatCode W (s i)) := by
  refine U.ex (R := fun {_} W s o => (letI : Nonempty _ := ⟨o⟩
    Core.satisfies W.r (Core.Choice.leastInductive ()) (fun _ => o)) ∧ W.r (s i) o) ?_
  apply U.and
  · refine ⟨Formula.relabel (fun _ => none) (Core.Choice.leastInductive ()),?_⟩
    intro M _ W Z s
    let _ := Core.interpret W.r
    exact Formula.realize_relabel
  · exact mem (some i) none

theorem inaccessible (i : α) : U.{u} (fun W s => Inacc W (s i)) := by
  refine ⟨Formula.relabel (fun _ => i) (Core.stronglyInaccessible ()),?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel

theorem domain (i : α) : U.{u} (fun W s => Domain W (s i)) := by
  unfold Domain
  apply U.and
  · exact ord i
  apply U.and
  · apply U.ex
    apply U.and
    · refine ⟨Formula.relabel (fun _ => none) (Core.Choice.leastInductive ()),?_⟩
      intro M _ W Z s
      let _ := Core.interpret W.r
      exact Formula.realize_relabel
    · exact mem none (some i)
  ulogic

local macro "ucode" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem vec (i j : α) : U.{u} (fun W s => Internal.Vec W (s i) (s j)) := by
  unfold Internal.Vec Internal.derive Internal.Succ
  dsimp only
  ucode
theorem get (i j k : α) : U.{u} (fun W s => Internal.Get W (s i) (s j) (s k)) := by
  unfold Internal.Get Internal.derive Internal.Succ
  dsimp only
  ucode

end Uniform
end PC2D1.FND06.D01_09c2
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2
namespace Uniform

variable {α β : Type}

local macro "ulist" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)


theorem inj (n m p : α) : U.{u} (fun W s => Internal.Inj W (s n) (s m) (s p)) := by
  unfold Internal.Inj
  ulist

theorem tupleOK (η n x : α) : U.{u} (fun W s => Internal.Tuple W (s η) (s n) (s x)) := by
  unfold Internal.Tuple
  ulist

theorem matching (n p x z : α) : U.{u} (fun W s => Internal.Match W (s n) (s p) (s x) (s z)) := by
  unfold Internal.Match
  ulist

theorem holds (l d b : α) : U.{u} (fun W s => Internal.holds W ⟨s l,s d⟩ (s b)) := by
  unfold Internal.holds
  ulist

theorem plainTerm (n k t v y : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) none none) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  dsimp only [Option.elim, Bool.false_eq_true, ite_false, ite_true]
  ulist

theorem domainTerm (n k l t v y : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) none (some (s l))) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  dsimp only [Option.elim, Bool.false_eq_true, ite_false, ite_true]
  ulist

theorem valueTerm (n k δ x t v y : α) : U.{u} (fun W s =>
    Internal.term W true (Internal.value W (s n) (s k) (s δ) (s x)) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.value
  dsimp only [Option.elim, Bool.false_eq_true, ite_false, ite_true]
  ulist

local macro "uatom" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | refine inj _ _ _
    | refine plainTerm _ _ _ _ _
    | refine domainTerm _ _ _ _ _ _
    | refine valueTerm _ _ _ _ _ _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 1000000 in
theorem plainAtom (n k t a b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) none none) (s t)) (s a) (s b)) := by
  unfold Internal.atom Internal.args
  uatom

set_option maxHeartbeats 1000000 in
theorem domainAtom (n k l t a b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) none (some (s l))) (s t)) (s a) (s b)) := by
  unfold Internal.atom Internal.args
  uatom

set_option maxHeartbeats 1000000 in
theorem valueAtom (n k δ x t a b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W true (Internal.value W (s n) (s k) (s δ) (s x)) (s t)) (s a) (s b)) := by
  unfold Internal.atom Internal.args
  uatom

local macro "uform" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | refine holds _ _ _
    | refine plainAtom _ _ _ _ _
    | refine domainAtom _ _ _ _ _ _
    | refine valueAtom _ _ _ _ _ _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)


theorem legal (n k c : α) : U.{u} (fun W s => Internal.legal W (s n) (s k) (s c)) := by
  unfold Internal.legal Internal.rename Internal.derive
  dsimp only
  uform

theorem rename (n k l a b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) none (some (s l)) (s a) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  uform

set_option maxHeartbeats 800000 in
theorem truth (l d η n k δ x c : α) : U.{u} (fun W s =>
    Internal.truth W ⟨s l,s d⟩ (s η) (s n) (s k) (s δ) (s x) (s c)) := by
  unfold Internal.truth Internal.derive
  dsimp only
  uform
end Uniform
end PC2D1.FND06.D01_09c2
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2
namespace Uniform

variable {α β : Type}

variable {M : Type u} {W : World M}

def Move (W : World M) (δ κ l b k t : M) : Prop :=
  ∃ e : Over W, inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r l e.B.support ∧
    Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
    Image W e κ k ∧ Image W e b t

def MovesDef : Prop :=
  ∀ {α : Type} (δ κ l b k t : α), U.{u} (fun W s => Move W (s δ) (s κ) (s l) (s b) (s k) (s t))

def At (W : World M) (g ν L D : M) :=
  ∃ y, graphValue W.r g ν y ∧ y = W.pair L D

def Real (W : World M) (L D η δ n x κ b : M) :=
  Domain W κ ∧ W.r κ η ∧ inV W δ η ∧ Internal.Tuple W η n x ∧
    ∀ c, W.r c b ↔ Internal.legal W n κ c ∧ Internal.truth W ⟨L,D⟩ η n κ δ x c

def LowerAt (W : World M) (η g n m p c δ x : M) :=
  inV W c η ∧ inV W δ η ∧ Internal.Tuple W η n x ∧ Internal.Inj W n m p ∧
  ∃ ν τ b z L D, W.r ν η ∧ At W g ν L D ∧ Internal.pack W m τ b = c ∧
    Real W L D ν δ m z τ b ∧ Internal.Match W n p x z

def ImageAgrees (W : World M) (L D ζ δ n x l k t : M) :=
  ∀ c, (Internal.legal W n l c ∧ Internal.truth W ⟨L,D⟩ ζ n l δ x c) ↔
    Domain W l ∧ ((l = k ∧ W.r c t) ∨
      (W.r l k ∧ ∃ d, Internal.rename W n l none (some l) c d ∧ W.r d t))

def ElasticAt (W : World M) (η g n δ κ x : M) :=
  inV W δ η ∧ inV W κ η ∧ Internal.Tuple W η n x ∧
  Inacc W δ ∧ Inacc W κ ∧ W.r κ δ ∧
  ∃ ζ L D, Internal.Succ W ζ η ∧ At W g ζ L D ∧ inV W δ ζ ∧ Internal.Tuple W ζ n x ∧
    ∀ l, Domain W l → W.r κ l → W.r l δ →
      ∃ b k t, Move W δ κ l b k t ∧ Real W L D ζ δ n x κ b ∧
        (W.r l k ∨ l = k) ∧ ImageAgrees W L D ζ δ n x l k t

def RowL (W : World M) (η g r : M) :=
  ∃ n m p c δ x, r = W.pair n (W.pair m (W.pair p (W.pair c (W.pair δ x)))) ∧
    LowerAt W η g n m p c δ x

def RowD (W : World M) (η g r : M) :=
  ∃ n δ κ x, r = W.pair n (W.pair δ (W.pair κ x)) ∧ ElasticAt W η g n δ κ x

def Output (W : World M) (η g y : M) :=
  ∃ L D, y = W.pair L D ∧ (∀ r, W.r r L ↔ RowL W η g r) ∧ (∀ r, W.r r D ↔ RowD W η g r)

theorem real_iff {A : M → Stage M} {η δ n x κ b L D} (e : A η = ⟨L,D⟩) :
    Real W L D η δ n x κ b ↔ Internal.Realizes W A η δ n x κ b := by
  unfold Real Internal.Realizes Internal.completeType
  rw [e, Set.ext_iff]
  rfl

theorem readAt [Nonempty M] {g η : M} {A : M → Stage M} (hg : graphOn W.r g η)
    (ag : ∀ ν, W.r ν η → graphValue W.r g ν (W.pair (A ν).lower (A ν).elastic))
    {ν L D} (lt : W.r ν η) (h : At W g ν L D) : A ν = ⟨L,D⟩ := by
  obtain ⟨_,hy,rfl⟩ := h
  obtain ⟨a,b⟩ := W.pair_injective ((hg.1.2 _ lt).unique (ag ν lt) hy)
  exact congrArg₂ Stage.mk a b

theorem lowerAt_iff [Nonempty M] {g η : M} {A : M → Stage M} (hg : graphOn W.r g η)
    (ag : ∀ ν, W.r ν η → graphValue W.r g ν (W.pair (A ν).lower (A ν).elastic))
    (n m p c δ x : M) :
    LowerAt W η g n m p c δ x ↔ inV W c η ∧ inV W δ η ∧ Internal.Tuple W η n x ∧
      Internal.LowerClause W A η n m p c δ x := by
  constructor
  · rintro ⟨hc,hd,hx,hp,ν,τ,b,z,L,D,hν,atν,e,r,t⟩
    exact ⟨hc,hd,hx,hp,hx.2.1,ν,τ,b,z,hν,e,(real_iff (readAt hg ag hν atν)).mp r,t⟩
  · rintro ⟨hc,hd,hx,hp,_,ν,τ,b,z,hν,e,r,t⟩
    exact ⟨hc,hd,hx,hp,ν,τ,b,z,_,_,hν,⟨_,ag ν hν,rfl⟩,e,
      (real_iff (A := A) (L := (A ν).lower) (D := (A ν).elastic) rfl).mpr r,t⟩

theorem elasticAt_iff [Nonempty M] {g η : M} {A : M → Stage M} (hg : graphOn W.r g η)
    (ag : ∀ ν, W.r ν η → graphValue W.r g ν (W.pair (A ν).lower (A ν).elastic))
    (n δ κ x : M) :
    ElasticAt W η g n δ κ x ↔ inV W δ η ∧ inV W κ η ∧ Internal.Tuple W η n x ∧
      Internal.ElasticClause W A η δ κ n x := by
  constructor
  · rintro ⟨a,b,c,d,e,f,ζ,L,D,hs,atζ,hδ,hx,q⟩
    have eq := readAt hg ag ((hs ζ).mpr (.inr rfl)) atζ
    refine ⟨a,b,c,d,e,f,ζ,hs,hδ,hx,?_⟩
    intro l hl hkl hld
    obtain ⟨u,k,t,⟨E,i,j,r,v,w,ik,it⟩,hr,le,agree⟩ := q l hl hkl hld
    refine ⟨E,i,j,r,v,w,u,(real_iff eq).mp hr,j.symm,hkl,hl,k,t,ik,it,le,?_⟩
    unfold Internal.completeType
    rw [eq]
    exact Set.ext agree
  · rintro ⟨a,b,c,d,e,f,ζ,hs,hδ,hx,q⟩
    refine ⟨a,b,c,d,e,f,ζ,_,_,hs,⟨_,ag ζ ((hs ζ).mpr (.inr rfl)),rfl⟩,hδ,hx,?_⟩
    intro l hl hkl hld
    obtain ⟨E,i,j,r,v,w,u,hr,_,_,_,k,t,ik,it,le,agree⟩ := q l hl hkl hld
    exact ⟨u,k,t,⟨E,i,j,r,v,w,ik,it⟩,
      (real_iff (A := A) (η := ζ) (L := (A ζ).lower) (D := (A ζ).elastic) rfl).mpr hr,
      le,Set.ext_iff.mp agree⟩

local macro "ustage" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | refine inj _ _ _
    | refine matching _ _ _ _
    | refine tupleOK _ _ _
    | refine legal _ _ _
    | refine truth _ _ _ _ _ _ _ _
    | refine rename _ _ _ _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem uAt (g ν L D : α) : U.{u} (fun W s =>
    At W (s g) (s ν) (s L) (s D)) := by
  unfold At
  ustage

theorem uReal (L D η δ n x κ b : α) : U.{u} (fun W s =>
    Real W (s L) (s D) (s η) (s δ) (s n) (s x) (s κ) (s b)) := by
  unfold Real
  ustage

theorem uImageAgrees (L D ζ δ n x l k t : α) : U.{u} (fun W s =>
    ImageAgrees W (s L) (s D) (s ζ) (s δ) (s n) (s x) (s l) (s k) (s t)) := by
  unfold ImageAgrees
  ustage

local macro "uentry" h:ident : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | refine inj _ _ _
    | refine matching _ _ _ _
    | refine tupleOK _ _ _
    | refine legal _ _ _
    | refine truth _ _ _ _ _ _ _ _
    | refine rename _ _ _ _ _
    | refine uAt _ _ _ _
    | refine uReal _ _ _ _ _ _ _ _
    | refine uImageAgrees _ _ _ _ _ _ _ _ _
    | refine $h _ _ _ _ _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)


set_option maxHeartbeats 800000 in
theorem uRowD (h : MovesDef.{u}) (η g r : α) :
    U.{u} (fun W s => RowD W (s η) (s g) (s r)) := by
  unfold RowD ElasticAt Internal.Succ
  uentry h

set_option maxHeartbeats 800000 in
theorem uRowL (h : MovesDef.{u}) (η g r : α) :
    U.{u} (fun W s => RowL W (s η) (s g) (s r)) := by
  unfold RowL LowerAt Internal.pack
  uentry h

theorem uOutput (h : MovesDef.{u}) (η g y : α) :
    U.{u} (fun W s => Output W (s η) (s g) (s y)) := by
  unfold Output
  repeat' first | refine uRowL h _ _ _ | refine uRowD h _ _ _ | refine pair _ _ _ | refine mem _ _
                | apply U.ex | apply U.and | apply U.all | apply U.iff


open JointFoundations.FND02.Reflection
variable [Nonempty M]

theorem largerDomain (H : modelsZF W.r) {η} (o : IsOrdinal W.r η) :
    ∃ l, Domain W l ∧ W.r η l := by
  obtain ⟨ω,⟨ho,_⟩,_⟩ := omegaExists W.r H
  have k := omegaOrder W.r H ω ho
  have ow := ordOfTransitiveMembers H k.1 (fun a ha => (k.2 a ha).1)
  have oe := (ordinalRealize W.r (fun _ => η) ()).2.1.mp o
  obtain ⟨a,oa,ea,wa⟩ := common H oe ow
  have bound : Bound W.r (fun x y => isOrdSet W.r x → W.r x y) := by
    refine ⟨fun i j => (D.ord _ i).imp (D.mem _ i j),?_,?_⟩
    · intro x
      by_cases h : isOrdSet W.r x
      · obtain ⟨b,ob,hb⟩ := bigger H h
        exact ⟨b,ob,fun _ => hb⟩
      · exact ⟨a,oa,fun e => (h e).elim⟩
    · exact fun x y z _ oz yz xy ox => oz.1 _ yz _ (xy ox)
  obtain ⟨s,as,os,step⟩ := iterateBound H bound oa
  obtain ⟨_,l,sup,ol,_,_⟩ := ordinalFamily W.r H s os
  have up (b) (h : W.r b s) : W.r b l := by
    obtain ⟨d,ds,t⟩ := step b h
    exact (sup b).mpr ⟨d,ds,t (os _ h)⟩
  refine ⟨l,⟨(ordinalRealize W.r (fun _ => l) ()).2.1.mpr ol,
    ⟨ω,(UP.omegaReal _).mpr ho,ol.1 _ (up _ as) _ wa⟩,?_⟩,ol.1 _ (up _ as) _ ea⟩
  intro x hx
  obtain ⟨b,hb,xb⟩ := (sup x).mp hx
  exact ⟨b,xb,up _ hb⟩

theorem rowSet (Z : SetTheory.models W.r Core.ZFC) (η g K : M)
    {R : ∀ {M : Type u}, World M → M → M → M → Prop}
    (d : U (fun W (s : Fin 3 → _) => R W (s 0) (s 1) (s 2)))
    (sm : ∀ t, R W η g t → W.r t K) : ∃ a, ∀ t, W.r t a ↔ R W η g t := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨p,hp⟩ := d
  have hd : D W.r (fun s : Unit → M => R W η g (s ())) := by
    refine ⟨Fin 3,inferInstance,p,![.inr η,.inr g,.inl ()],fun s => ?_⟩
    exact hp W Z _
  obtain ⟨n,q,v,hq⟩ := one (P := R W η g) hd
  obtain ⟨a,ha,_⟩ := exactSubset W.r H q v K
  refine ⟨a,fun t => ?_⟩
  rw [ha,hq,and_iff_right_of_imp (sm t)]

theorem outputUnique (Z : SetTheory.models W.r Core.ZFC) (move : MovesDef.{u})
    (η g) (o : IsOrdinal W.r η) : ∃! y, Output W η g y := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨l,hl,lt⟩ := largerDomain H o
  obtain ⟨K,C⟩ := closedLevel H hl
  have sm {x} (h : inV W x η) : W.r x K := (C.level x).mp (inVMono H hl.1 lt h)
  have tup {n x} (t : Internal.Tuple W η n x) : W.r x K := by
    refine vecBound H C t.1 t.2.1 ?_
    intro i hi
    obtain ⟨y,v,u⟩ := t.2.2 i hi
    exact ⟨y,v,sm u⟩
  have sl (t) (h : RowL W η g t) : W.r t K := by
    obtain ⟨n,m,p,c,δ,x,rfl,hc,hd,hx,hp,_⟩ := h
    have kp : W.r p K := by
      refine vecBound H C hp.1 hp.2.2.1 ?_
      intro i hi
      obtain ⟨j,get,jm⟩ := hp.2.2.2.1 i hi
      exact ⟨j,get,C.trans _ (C.nat hp.2.1) _ jm⟩
    exact C.pair (C.nat hp.1) (C.pair (C.nat hp.2.1)
      (C.pair kp (C.pair (sm hc) (C.pair (sm hd) (tup hx)))))
  have sd (t) (h : RowD W η g t) : W.r t K := by
    obtain ⟨n,δ,κ,x,rfl,hd,hk,hx,_⟩ := h
    exact C.pair (C.nat hx.1) (C.pair (sm hd) (C.pair (sm hk) (tup hx)))
  obtain ⟨a,ha⟩ := rowSet Z η g K (R := @RowL) (uRowL move 0 1 2) sl
  obtain ⟨b,hb⟩ := rowSet Z η g K (R := @RowD) (uRowD move 0 1 2) sd
  refine ⟨_,⟨a,b,rfl,ha,hb⟩,?_⟩
  rintro y ⟨c,d,rfl,hc,hd⟩
  exact congrArg₂ W.pair (setExt H fun t => (hc t).trans (ha t).symm)
    (setExt H fun t => (hd t).trans (hb t).symm)

theorem fromMoves (move : MovesDef.{u}) : Expected.uniform.{u} := by
  obtain ⟨p,hp⟩ := uOutput move (α := Option (Option (Option (Fin 0)))) (some (some none)) (some none) none
  apply uniformOfRule (p := p)
  intro M _ W Z
  have spec (η g y : M) : Core.Recursion.ruleValue W.r p Fin.elim0 η g y ↔ Output W η g y :=
    hp W Z (fun i => i.elim y (fun j => j.elim g (fun k => k.elim η Fin.elim0)))
  constructor
  · intro η ho g _
    simp_rw [spec]
    exact outputUnique Z move η g ((ordinalRealize W.r (fun _ => η) ()).2.1.mpr ho)
  · intro η _ g hg y hy
    obtain ⟨L,D,rfl,hl,hd⟩ := (spec η g y).mp hy
    refine ⟨⟨L,D⟩,rfl,?_⟩
    intro A ag
    constructor
    · intro n m p c δ x
      rw [← lowerAt_iff hg ag]
      unfold Internal.L
      rw [hl]
      constructor
      · rintro ⟨_,_,_,_,_,_,e,h⟩
        simp only [pairEq] at e
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
        exact h
      · exact fun h => ⟨n,m,p,c,δ,x,rfl,h⟩
    · intro n δ κ x
      rw [← elasticAt_iff hg ag]
      unfold Internal.D
      rw [hd]
      constructor
      · rintro ⟨_,_,_,_,e,h⟩
        simp only [pairEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact h
      · exact fun h => ⟨n,δ,κ,x,rfl,h⟩

end Uniform
end PC2D1.FND06.D01_09c2
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2.Raw
open FiniteLaws
variable {M : Type u} {W : World M} {κ ρ p g : M} {B : Base M M} {E : B.Action}

def Code (W : World M) (p x y z : M) := ∃ a, a = W.pair x y ∧ graphValue W.r p a z

def Chart (W : World M) (p κ : M) :=
  IsOrdinal W.r κ ∧
  (∀ a b, W.r a κ → W.r b κ → ∃! z, Code W p a b z) ∧
  (∀ a b z, W.r a κ → W.r b κ → Code W p a b z → W.r z κ) ∧
  (∀ z, W.r z κ → ∃ a b, W.r a κ ∧ W.r b κ ∧ Code W p a b z) ∧
  (∀ a b c d z, W.r a κ → W.r b κ → W.r c κ → W.r d κ →
    Code W p a b z → Code W p c d z → a = c ∧ b = d) ∧
  (∀ a b c d z w, W.r a κ → W.r b κ → W.r c κ → W.r d κ →
    Code W p a b z → Code W p c d w → (W.r z w ↔ PairBefore W.r a b c d))

def Charts (W : World M) (κ ρ p : M) :=
  W.r κ ρ ∧ (∀ i, W.r i κ → W.r i ρ) ∧ Chart W p κ ∧ Chart W p ρ ∧
    ∀ a z, graphValue W.r p a z →
      ∃ x y, W.r x ρ ∧ W.r y ρ ∧ a = W.pair x y

def Reads (W : World M) {r : M → M → Prop} {a : M} (p : M) (C : Coding r a) :=
  ∀ x y z, Code W p x.val y.val z ↔ (C.pair x y).val = z

structure Ground (W : World M) (B : Base M M) : Prop where
  ambient : B.r = W.r
  ground : B.s = W.r
  cut : B.cut = B.κ
  id : ∀ x, (B.identify x).val = x.val

structure Link (W : World M) (B : Base M M) (p : M) extends Ground W B : Prop where
  small : Reads W p B.small
  large : Reads W p B.large

theorem chartOf {r : M → M → Prop} {C : Coding r κ} (e : r = W.r)
    (h : Reads W p C) : Chart W p κ := by
  subst r
  refine ⟨C.ord,?_,?_,?_,?_,?_⟩
  · intro a b ha hb
    let x : Below W.r κ := ⟨a,ha⟩
    let y : Below W.r κ := ⟨b,hb⟩
    exact ⟨_,(h x y _).mpr rfl,fun z hz => ((h x y z).mp hz).symm⟩
  · intro a b z ha hb hz
    rw [← (h ⟨a,ha⟩ ⟨b,hb⟩ z).mp hz]
    exact (C.pair ⟨a,ha⟩ ⟨b,hb⟩).property
  · intro z hz
    obtain ⟨a,b,e⟩ := C.onto ⟨z,hz⟩
    exact ⟨a.val,b.val,a.property,b.property,(h a b z).mpr (congrArg Subtype.val e)⟩
  · intro a b c d z ha hb hc hd i j
    have eq := C.inj ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
      (Subtype.ext (((h _ _ z).mp i).trans ((h _ _ z).mp j).symm))
    exact ⟨congrArg Subtype.val eq.1,congrArg Subtype.val eq.2⟩
  · intro a b c d z w ha hb hc hd i j
    rw [← (h ⟨a,ha⟩ ⟨b,hb⟩ _).mp i,← (h ⟨c,hc⟩ ⟨d,hd⟩ _).mp j]
    exact C.order _ _ _ _

theorem chartExists (h : Chart W p κ) : ∃ C : Coding W.r κ, Reads W p C := by
  obtain ⟨ord,tot,cl,on,inj,lt⟩ := h
  let P := fun x y : Below W.r κ => tot _ _ x.property y.property
  let f := fun x y : Below W.r κ => (P x y).exists.choose
  have r (x y : Below W.r κ) : Code W p x.val y.val (f x y) := (P x y).exists.choose_spec
  let pair := fun x y => (⟨f x y,cl _ _ _ x.property y.property (r x y)⟩ : Below W.r κ)
  refine ⟨⟨ord,pair,?_,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨a,b,ha,hb,hz⟩ := on _ z.property
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext ((P _ _).unique (r _ _) hz)⟩
  · intro x y b c e
    have eq : f x y = f b c := congrArg Subtype.val e
    have u := inj _ _ _ _ _ x.property y.property b.property c.property
      (r x y) (eq.symm ▸ r b c : Code W p b.val c.val (f x y))
    exact ⟨Subtype.ext u.1,Subtype.ext u.2⟩
  · exact fun x y b c => lt _ _ _ _ _ _ x.property y.property b.property c.property (r x y) (r b c)
  · intro x y z
    change Code W p x.val y.val z ↔ f x y = z
    exact ⟨fun a => (P x y).unique (r x y) a,fun e => e ▸ r x y⟩

theorem chartLink [Nonempty M] (H : modelsZF W.r) (h : Ground W B) :
    ∃ p, Link W B p ∧ Charts W B.κ B.support p := by
  obtain ⟨p,orig⟩ := B.ambientCode
  have hp (a z) : graphValue W.r p a z ↔ ∃ x y : B.Lg, kuratowski W.r x.val y.val a ∧ (B.large.pair x y).val = z := by
    refine Iff.trans ?_ ((orig a z).trans ?_)
    · rw [h.ambient]
    · exact exists_congr fun x => exists_congr fun y => and_congr_left fun _ => iff_of_eq (congrArg (fun r => kuratowski r x.val y.val a) h.ambient)
  have large : Reads W p B.large := by
    intro x y z
    constructor
    · rintro ⟨_,rfl,e⟩
      obtain ⟨i,j,k,t⟩ := (hp _ _).mp e
      have eq := (pairEquality W.r H _ _ _ _ _ _ k (W.pairs x.val y.val)).mp rfl
      have ix : i = x := Subtype.ext eq.1
      have jy : j = y := Subtype.ext eq.2
      rwa [ix,jy] at t
    · exact fun e => ⟨_,rfl,(hp _ _).mpr ⟨x,y,W.pairs _ _,e⟩⟩
  have small : Reads W p B.small := by
    intro x y z
    rw [B.restrictPair]
    exact large (B.lift x) (B.lift y) z
  have inc : ∀ a, W.r a B.κ → W.r a B.support := by rw [← h.ambient]; exact B.incl
  refine ⟨p,⟨h,small,large⟩,h.ambient ▸ B.lt,inc,chartOf h.ambient small,chartOf h.ambient large,?_⟩
  intro a z e
  obtain ⟨x,y,k,_⟩ := (hp _ _).mp e
  exact ⟨x.val,y.val,h.ambient ▸ x.property,h.ambient ▸ y.property,
    (pairExists W.r H _ _).unique k (W.pairs _ _)⟩

theorem chartsBase [Nonempty M] (H : modelsZF W.r) (h : Charts W κ ρ p) :
    ∃ B : Base M M, B.κ = κ ∧ B.support = ρ ∧ Link W B p := by
  obtain ⟨lt,inc,hs,hl,good⟩ := h
  obtain ⟨s,rs⟩ := chartExists hs
  obtain ⟨l,rl⟩ := chartExists hl
  have code : l.coded := by
    refine ⟨p,?_⟩
    intro a z
    constructor
    · intro e
      obtain ⟨x,y,hx,hy,rfl⟩ := good _ _ e
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,W.pairs _ _,(rl _ _ z).mp ⟨_,rfl,e⟩⟩
    · rintro ⟨x,y,k,t⟩
      obtain ⟨b,eq,e⟩ := (rl _ _ z).mpr t
      rwa [((pairExists W.r H _ _).unique k (W.pairs _ _)).trans eq.symm]
  have rp (x y : Below W.r κ) : (s.pair x y).val =
      (l.pair ⟨x.val,inc _ x.property⟩ ⟨y.val,inc _ y.property⟩).val :=
    (rs x y _).mp ((rl ⟨x.val,inc _ x.property⟩ ⟨y.val,inc _ y.property⟩ _).mpr rfl)
  let B : Base M M := ⟨W.r,W.r,κ,ρ,κ,lt,s,l,code,s,inc,Equiv.refl _,fun _ _ => Iff.rfl,
    fun _ _ => rfl,rp⟩
  exact ⟨B,rfl,rfl,⟨⟨rfl,rfl,rfl,fun _ => rfl⟩,rs,rl⟩⟩


def Sub (W : World M) (x y : M) := ∀ i, W.r i x → W.r i y

def ActionGraph (W : World M) (κ ρ g : M) :=
  (∀ a, Sub W a κ → ∃! d, graphValue W.r g a d) ∧
  (∀ a d, graphValue W.r g a d → Sub W a κ ∧ Sub W d ρ) ∧
  ∀ z, W.r z g → ∃ a d, z = W.pair a d

structure Acts (W : World M) (E : B.Action) (g : M) : Prop where
  inputs : ∀ X : B.Input, ∃ a d, graphValue W.r g a d ∧
    (∀ x : B.K, W.r x.val a ↔ x ∈ X.val) ∧ (∀ x : B.Lg, W.r x.val d ↔ x ∈ E X)
  entries : ∀ a d, graphValue W.r g a d → ∃ X : B.Input,
    (∀ x : B.K, W.r x.val a ↔ x ∈ X.val) ∧ (∀ x : B.Lg, W.r x.val d ↔ x ∈ E X)

theorem Ground.names (h : Ground W B) {k a} {X : Set (Below B.r k)} :
    Names a X ↔ Sub W a k ∧ ∀ x : Below B.r k, W.r x.val a ↔ x ∈ X := by
  have e (x y) : B.r x y ↔ W.r x y := by rw [h.ambient]
  simp only [Names,Sub,e]

theorem Ground.hasInput (h : Ground W B) {a} (ha : Sub W a B.κ) :
    ∃ X : B.Input, Names a X.val := by
  have he (x y) : B.s x y ↔ W.r x y := by rw [h.ground]
  let X : Set B.K := {x | W.r x.val a}
  have r : B.represented X := by
    refine ⟨a,?_,?_⟩
    · simpa only [he,h.cut] using (show ∀ x, B.s x a → B.s x B.cut by simp only [he,h.cut]; exact ha)
    · intro x
      rw [he,h.id]
      rfl
  exact ⟨⟨X,r⟩,h.names.mpr ⟨ha,fun _ => Iff.rfl⟩⟩

theorem Ground.inName (h : Ground W B) (X : B.Input) : ∃ a, Names a X.val := by
  obtain ⟨a,sa,r⟩ := X.property
  rw [h.ground,h.cut] at sa
  refine ⟨a,h.names.mpr ⟨sa,?_⟩⟩
  intro x
  rw [r,h.id]
  exact iff_of_eq (congrArg (fun s => s x.val a) h.ground.symm)

theorem namesUnique [Nonempty M] (H : modelsZF W.r) (h : Ground W B)
    {k a b} {X : Set (Below B.r k)} (ha : Names a X) (hb : Names b X) : a = b := by
  obtain ⟨sa,ea⟩ := h.names.mp ha
  obtain ⟨sb,eb⟩ := h.names.mp hb
  apply setExt H
  intro i
  have e (t : W.r i k) : W.r i a ↔ W.r i b := by
    have t' : B.r i k := by rw [h.ambient]; exact t
    exact (ea ⟨i,t'⟩).trans (eb ⟨i,t'⟩).symm
  exact ⟨fun t => (e (sa i t)).mp t,fun t => (e (sb i t)).mpr t⟩

theorem inputUnique {a} {X Y : B.Input} (ha : Names a X.val) (hb : Names a Y.val) : X = Y :=
  Subtype.ext (Set.ext fun x => (ha.2 x).symm.trans (hb.2 x))

theorem graphActs [Nonempty M] (H : modelsZF W.r) (h : Ground W B)
    {S : Short B} (c : Graph S g) : ActionGraph W B.κ B.support g ∧ Acts W S.image g := by
  have read (a d) (e : graphValue W.r g a d) : ∃ X : B.Input, Names a X.val ∧ Names d (S.image X) := by
    rw [← h.ambient] at e
    obtain ⟨z,hz,k⟩ := e
    obtain ⟨X,b,f,hb,hf,l⟩ := c.2 _ hz
    have Z : modelsZF B.r := by rw [h.ambient]; exact H
    obtain ⟨rfl,rfl⟩ := (pairEquality B.r Z _ _ _ _ _ _ k l).mp rfl
    exact ⟨X,hb,hf⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨X,hx⟩ := h.hasInput ha
    obtain ⟨b,d,hb,hd,e⟩ := c.1 X
    obtain rfl := namesUnique H h hx hb
    rw [h.ambient] at e
    refine ⟨d,e,?_⟩
    intro f ef
    obtain ⟨Y,hy,hf⟩ := read _ _ ef
    obtain rfl := inputUnique hx hy
    exact namesUnique H h hf hd
  · intro a d e
    obtain ⟨X,ha,hd⟩ := read _ _ e
    exact ⟨(h.names.mp ha).1,(h.names.mp hd).1⟩
  · intro z hz
    rw [← h.ambient] at hz
    obtain ⟨_,a,d,_,_,e⟩ := c.2 _ hz
    rw [h.ambient] at e
    exact ⟨a,d,(pairExists _ H _ _).unique e (W.pairs _ _)⟩
  · intro X
    obtain ⟨a,d,ha,hd,e⟩ := c.1 X
    rw [h.ambient] at e
    exact ⟨a,d,e,(h.names.mp ha).2,(h.names.mp hd).2⟩
  · intro a d e
    obtain ⟨X,ha,hd⟩ := read _ _ e
    exact ⟨X,(h.names.mp ha).2,(h.names.mp hd).2⟩

theorem createAction [Nonempty M] (H : modelsZF W.r) (h : Ground W B)
    (c : ActionGraph W B.κ B.support g) : ∃ E : B.Action, Acts W E g := by
  have tot (X : B.Input) : ∃ a, Names a X.val ∧ ∃ d, graphValue W.r g a d := by
    obtain ⟨a,ha⟩ := h.inName X
    exact ⟨a,ha,(c.1 a (h.names.mp ha).1).exists⟩
  choose a ha d hd using tot
  let E : B.Action := fun X => {x | W.r x.val (d X)}
  refine ⟨E,⟨fun X => ⟨a X,d X,hd X,(h.names.mp (ha X)).2,fun _ => Iff.rfl⟩,?_⟩⟩
  intro b f e
  have sb := (c.2.1 _ _ e).1
  obtain ⟨X,hx⟩ := h.hasInput sb
  have ab := namesUnique H h (ha X) hx
  have eq := (c.1 _ sb).unique e (ab ▸ hd X : graphValue W.r g b (d X))
  subst f
  exact ⟨X,(h.names.mp hx).2,fun _ => Iff.rfl⟩

theorem actsGraph (h : Ground W B) (c : ActionGraph W B.κ B.support g)
    (s : Acts W E g) (laws : Preserves B E) : Graph (⟨E,laws⟩ : Short B) g := by
  constructor
  · intro X
    obtain ⟨a,d,e,ha,hd⟩ := s.inputs X
    obtain ⟨sa,sd⟩ := c.2.1 _ _ e
    exact ⟨a,d,h.names.mpr ⟨sa,ha⟩,h.names.mpr ⟨sd,hd⟩,by rw [h.ambient]; exact e⟩
  · intro z hz
    rw [h.ambient] at hz
    obtain ⟨a,d,rfl⟩ := c.2.2 _ hz
    have e : graphValue W.r g a d := ⟨_,hz,W.pairs _ _⟩
    obtain ⟨sa,sd⟩ := c.2.1 _ _ e
    obtain ⟨X,ha,hd⟩ := s.entries _ _ e
    exact ⟨X,a,d,h.names.mpr ⟨sa,ha⟩,h.names.mpr ⟨sd,hd⟩,by rw [h.ambient]; exact W.pairs _ _⟩

end PC2D1.FND06.D01_09c2.Raw
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2.Raw
open FiniteLaws
variable {M : Type u} {W : World M} {κ ρ p g : M} {B : Base M M} {E : B.Action}

def Bi (W : World M) (p a x y : M) := ∃ z, Code W p x y z ∧ W.r z a
def Tri (W : World M) (p a x y z : M) := ∃ t, Code W p x y t ∧ Bi W p a t z

theorem Ground.all {k} (h : Ground W B) {P : M → Prop} :
    (∀ x, W.r x k → P x) ↔ ∀ x : Below B.r k, P x.val := by
  have e (x) : W.r x k ↔ B.r x k := by rw [h.ambient]
  exact ⟨fun a x => a _ ((e _).mpr x.property),fun a x t => a ⟨x,(e _).mp t⟩⟩

theorem Ground.ex {k} (h : Ground W B) {P : M → Prop} :
    (∃ x, W.r x k ∧ P x) ↔ ∃ x : Below B.r k, P x.val := by
  have e (x) : W.r x k ↔ B.r x k := by rw [h.ambient]
  constructor
  · rintro ⟨x,t,r⟩
    exact ⟨⟨x,(e x).mp t⟩,r⟩
  · rintro ⟨x,r⟩
    exact ⟨x.val,(e _).mpr x.property,r⟩

theorem bi {r : M → M → Prop} {k} {C : Coding r k} (e : Reads W p C) (a)
    (x y : Below r k) : Bi W p a x.val y.val ↔ W.r (C.pair x y).val a := by
  unfold Bi
  simp only [e x y, exists_eq_left']

theorem tri {r : M → M → Prop} {k} {C : Coding r k} (e : Reads W p C) (a)
    (x y z : Below r k) : Tri W p a x.val y.val z.val ↔ W.r (C.pair (C.pair x y) z).val a := by
  unfold Tri
  simp only [e x y, exists_eq_left',bi e]

def R1 (W : World M) (κ ρ g : M) (A D : M → Prop) :=
  ∃ a d, graphValue W.r g a d ∧ (∀ x, W.r x κ → (A x ↔ W.r x a)) ∧
    (∀ x, W.r x ρ → (D x ↔ W.r x d))

def R2 (W : World M) (κ ρ g p : M) (A D : M → M → Prop) :=
  ∃ a d, graphValue W.r g a d ∧ (∀ x, W.r x κ → ∀ y, W.r y κ → (A x y ↔ Bi W p a x y)) ∧
    (∀ x, W.r x ρ → ∀ y, W.r y ρ → (D x y ↔ Bi W p d x y))

def R3 (W : World M) (κ ρ g p : M) (A D : M → M → M → Prop) :=
  ∃ a d, graphValue W.r g a d ∧
    (∀ x, W.r x κ → ∀ y, W.r y κ → ∀ z, W.r z κ → (A x y z ↔ Tri W p a x y z)) ∧
    (∀ x, W.r x ρ → ∀ y, W.r y ρ → ∀ z, W.r z ρ → (D x y z ↔ Tri W p d x y z))

variable (h : Link W B p) (act : Acts W E g)
include h act
theorem r1 (A D) : R1 W B.κ B.support g A D ↔
    One E (fun x => A x.val) (fun x => D x.val) := by
  unfold R1
  simp only [h.toGround.all]
  constructor
  · rintro ⟨a,d,e,ha,hd⟩
    obtain ⟨X,hx,hy⟩ := act.entries _ _ e
    exact ⟨X,fun x => (ha x).trans (hx _),fun x => (hd x).trans (hy _)⟩
  · rintro ⟨X,hx,hy⟩
    obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
    exact ⟨a,d,e,fun x => (hx x).trans (ha _).symm,fun x => (hy x).trans (hd _).symm⟩

theorem r2 (A D) : R2 W B.κ B.support g p A D ↔
    Two E (fun x y => A x.val y.val) (fun x y => D x.val y.val) := by
  unfold R2
  simp only [h.toGround.all,bi h.small,bi h.large]
  constructor
  · rintro ⟨a,d,e,ha,hd⟩
    obtain ⟨X,hx,hy⟩ := act.entries _ _ e
    exact ⟨X,fun x y => (ha x y).trans (hx _),fun x y => (hd x y).trans (hy _)⟩
  · rintro ⟨X,hx,hy⟩
    obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
    exact ⟨a,d,e,fun x y => (hx x y).trans (ha _).symm,fun x y => (hy x y).trans (hd _).symm⟩

theorem r3 (A D) : R3 W B.κ B.support g p A D ↔
    Three E (fun x y z => A x.val y.val z.val) (fun x y z => D x.val y.val z.val) := by
  unfold R3
  simp only [h.toGround.all,tri h.small,tri h.large]
  constructor
  · rintro ⟨a,d,e,ha,hd⟩
    obtain ⟨X,hx,hy⟩ := act.entries _ _ e
    exact ⟨X,fun x y z => (ha x y z).trans (hx _),fun x y z => (hd x y z).trans (hy _)⟩
  · rintro ⟨X,hx,hy⟩
    obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
    exact ⟨a,d,e,fun x y z => (hx x y z).trans (ha _).symm,fun x y z => (hy x y z).trans (hd _).symm⟩

omit h act
def Tests (W : World M) (κ ρ g p : M) :=
  R1 W κ ρ g (fun _ => True) (fun _ => True) ∧
  (∀ i, W.r i κ → R1 W κ ρ g (fun x => W.r x i) (fun x => W.r x i)) ∧
  (∀ a d, graphValue W.r g a d → ∀ i, W.r i κ → (W.r i d ↔ W.r i a)) ∧
  (∀ a d, graphValue W.r g a d → R1 W κ ρ g (fun x => ¬ W.r x a) (fun x => ¬ W.r x d)) ∧
  (∀ a d b e, graphValue W.r g a d → graphValue W.r g b e →
    R1 W κ ρ g (fun x => W.r x a ∧ W.r x b) (fun x => W.r x d ∧ W.r x e)) ∧
  R2 W κ ρ g p Eq Eq ∧ R2 W κ ρ g p W.r W.r ∧
  (∀ a d, graphValue W.r g a d → R2 W κ ρ g p (fun x _ => W.r x a) (fun x _ => W.r x d)) ∧
  (∀ a d, graphValue W.r g a d → R1 W κ ρ g (fun x => Bi W p a x x) (fun x => Bi W p d x x)) ∧
  (∀ a d, graphValue W.r g a d → R3 W κ ρ g p (fun x _ z => Bi W p a x z) (fun x _ z => Bi W p d x z)) ∧
  (∀ a d, graphValue W.r g a d → R3 W κ ρ g p (fun _ y z => Bi W p a y z) (fun _ y z => Bi W p d y z)) ∧
  (∀ a d, graphValue W.r g a d → R3 W κ ρ g p (fun x y z => Tri W p a y z x) (fun x y z => Tri W p d y z x)) ∧
  (∀ a d, graphValue W.r g a d → R3 W κ ρ g p (fun x y z => Tri W p a x z y) (fun x y z => Tri W p d x z y)) ∧
  (∀ a d, graphValue W.r g a d → R2 W κ ρ g p (fun x y => Tri W p a x x y) (fun x y => Tri W p d x x y)) ∧
  (∀ a d, graphValue W.r g a d → R2 W κ ρ g p (fun x y => ∃ z, W.r z κ ∧ (W.r z y ∧ Bi W p a x z)) (fun x y => ∃ z, W.r z ρ ∧ (W.r z y ∧ Bi W p d x z))) ∧
  (∀ a d, graphValue W.r g a d → R2 W κ ρ g p (fun x y => Bi W p a y x) (fun x y => Bi W p d y x))

include h act
theorem tests_iff : Tests W B.κ B.support g p ↔ Laws E := by
  have rel (x y) : W.r x y ↔ B.r x y := by rw [h.ambient]
  unfold Tests
  simp only [r1 h act,r2 h act,r3 h act,h.toGround.all,h.toGround.ex,bi h.small,bi h.large,
    tri h.small,tri h.large,Subtype.val_inj]
  constructor
  · rintro ⟨top,fix,mem,neg,inter,eq,ord,weaken,diag,left,right,rotate,exchange,contract,bounded,swap⟩
    refine ⟨top,?_,?_,?_,?_,?_,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simpa only [rel] using fix
    · intro X i
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      exact (hd (B.lift i)).symm.trans ((mem _ _ e i).trans (ha i))
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using neg a d e
    · rintro A D C F ⟨X,hx,hy⟩ ⟨Y,hu,hv⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      obtain ⟨b,f,k,hb,hf⟩ := act.inputs Y
      simpa only [hx,hy,hu,hv,ha,hd,hb,hf] using inter a d b f e k
    · change Two E (fun x y => x = y) (fun x y => x = y)
      simpa only [Eq,Subtype.val_inj] using eq
    · simpa only [rel] using ord
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using weaken a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using diag a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using left a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using right a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using rotate a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using exchange a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using contract a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd,rel] using bounded a d e
    · rintro A D ⟨X,hx,hy⟩
      obtain ⟨a,d,e,ha,hd⟩ := act.inputs X
      simpa only [hx,hy,ha,hd] using swap a d e
  · intro l
    refine ⟨l.top,?_,?_,?_,?_,?_,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · intro i
      simp only [rel]
      exact l.fixed i
    · intro a d e i
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      exact (hd (B.lift i)).trans ((l.mem X i).trans (ha i).symm)
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      exact l.neg (A := fun x => W.r x.val a) (D := fun x => W.r x.val d) ⟨X,ha,hd⟩
    · intro a d b f e k
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      obtain ⟨Y,hb,hf⟩ := act.entries b f k
      exact l.inter (A := fun x => W.r x.val a) (D := fun x => W.r x.val d)
        (C := fun x => W.r x.val b) (F := fun x => W.r x.val f) ⟨X,ha,hd⟩ ⟨Y,hb,hf⟩
    · exact l.eq
    · simp only [rel]
      exact l.ord
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : One E (fun x => x ∈ X.val) (fun x => x ∈ E X) := ⟨X,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.weaken w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Two E (fun x y => B.small.pair x y ∈ X.val) (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.diag w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Two E (fun x y => B.small.pair x y ∈ X.val) (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.left w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Two E (fun x y => B.small.pair x y ∈ X.val) (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.right w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Three E (fun x y z => B.small.pair (B.small.pair x y) z ∈ X.val) (fun x y z => B.large.pair (B.large.pair x y) z ∈ E X) := ⟨X,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.rotate w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Three E (fun x y z => B.small.pair (B.small.pair x y) z ∈ X.val) (fun x y z => B.large.pair (B.large.pair x y) z ∈ E X) := ⟨X,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.exchange w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Three E (fun x y z => B.small.pair (B.small.pair x y) z ∈ X.val) (fun x y z => B.large.pair (B.large.pair x y) z ∈ E X) := ⟨X,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.contract w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Two E (fun x y => B.small.pair x y ∈ X.val) (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
      simp only [ha,hd,rel]
      exact l.bounded w
    · intro a d e
      obtain ⟨X,ha,hd⟩ := act.entries a d e
      have w : Two E (fun x y => B.small.pair x y ∈ X.val) (fun x y => B.large.pair x y ∈ E X) := ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
      simp only [ha,hd]
      exact l.swap w
end PC2D1.FND06.D01_09c2.Raw
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2.Raw
open FiniteLaws
variable {M : Type u} {W : World M} {κ ρ p g : M} {B : Base M M} {E : B.Action}


def Path (W : World M) (p k w : M) (test : M → M → Prop) :=
  ∃ b c, graphOn W.r b w ∧ graphOn W.r c w ∧
    ∀ i, W.r i w → ∃ x, W.r x k ∧ ∃ y, W.r y k ∧
      graphValue W.r b i x ∧ graphValue W.r c i y ∧ test i y ∧
      ((∀ j, ¬ W.r j i) → x = y) ∧
      ∀ j, (∀ z, W.r z i ↔ W.r z j ∨ z = j) →
        ∃ t, W.r t k ∧ graphValue W.r c j t ∧ Code W p t x y

def OmegaSet (W : World M) (w : M) :=
  letI : Nonempty M := ⟨w⟩
  Core.satisfies W.r (Core.Choice.leastInductive ()) (fun _ => w)

def Complete (W : World M) (κ ρ g p : M) :=
  ∃ w, OmegaSet W w ∧
    ∀ A, graphOn W.r A w →
      (∀ i, W.r i w → ∃ a, graphValue W.r A i a ∧ Sub W a κ) →
      Path W p ρ w (fun i y => ∃ a, graphValue W.r A i a ∧
        ∃ d, graphValue W.r g a d ∧ W.r y d) →
      Path W p κ w (fun i y => ∃ a, graphValue W.r A i a ∧ W.r y a)

theorem path_iff (h : Ground W B) {k} {C : Coding B.r k} (r : Reads W p C)
    (w) (test : M → M → Prop) :
    Path W p k w test ↔ Branch C w (fun i y => test i y.val) := by
  unfold Path Branch
  have ex (P : M → Prop) : (∃ x, W.r x k ∧ P x) ↔ ∃ x : Below B.r k, P x.val := h.ex
  have rg (a b) : graphOn B.r a b = graphOn W.r a b := by rw [h.ambient]
  have rv (a b c) : graphValue B.r a b c = graphValue W.r a b c := by rw [h.ambient]
  have re (a b) : B.r a b = W.r a b := by rw [h.ambient]
  unfold Reads at r
  simp only [ex,rg,rv,re,r,Subtype.val_inj]
  simp only [eq_comm]

theorem complete_iff [Nonempty M] (H : modelsZF W.r) (h : Link W B p)
    {S : Short B} (c : Graph S g) :
    Complete W B.κ B.support g p ↔ InternalComplete S := by
  have sub (a) : Sub W a B.κ ↔ ∃ X : B.Input, Names a X.val :=
    ⟨h.toGround.hasInput,fun ⟨_,e⟩ => (h.toGround.names.mp e).1⟩
  have point (a) (y : B.Lg) : (∃ d, graphValue W.r g a d ∧ W.r y.val d) ↔
      ∃ X : B.Input, Names a X.val ∧ y ∈ S.image X := by
    constructor
    · rintro ⟨d,e,t⟩
      obtain ⟨cg,act⟩ := graphActs H h.toGround c
      obtain ⟨X,ha,hd⟩ := act.entries _ _ e
      exact ⟨X,h.toGround.names.mpr ⟨(cg.2.1 _ _ e).1,ha⟩,(hd y).mp t⟩
    · rintro ⟨X,ha,t⟩
      obtain ⟨b,d,hb,hd,e⟩ := c.1 X
      obtain rfl := namesUnique H h.toGround ha hb
      rw [h.ambient] at e
      exact ⟨d,e,((h.toGround.names.mp hd).2 y).mpr t⟩
  have rg (a b) : graphOn B.r a b = graphOn W.r a b := by rw [h.ambient]
  have rv (a b d) : graphValue B.r a b d = graphValue W.r a b d := by rw [h.ambient]
  have re (a b) : B.r a b = W.r a b := by rw [h.ambient]
  have om (w : M) : Core.satisfies B.r (Core.Choice.leastInductive ()) (fun _ => w) ↔
      OmegaSet W w := by rw [h.ambient]; rfl
  unfold Complete InternalComplete
  simp only [path_iff h.toGround h.large,path_iff h.toGround h.small,point,sub,rg,rv,re,om]

def Seed (W : World M) (κ g p f i v j : M) :=
  ∃ a d, graphValue W.r g a d ∧
    (∀ b, W.r b κ → ∀ c, W.r c κ → (Bi W p a b c ↔
      ∃ x y, graphValue W.r f b x ∧ graphValue W.r v c y ∧ W.r x y)) ∧
    Bi W p d i j

def ReadPair (W : World M) (C f i b : M) :=
  ∃ a, a = W.pair f i ∧ graphValue W.r C a b

def Img (W : World M) (κ ρ g p x y : M) :=
  ∃ a C, W.r x a ∧ (∀ t, W.r t a → ∀ z, W.r z t → W.r z a) ∧
    (∀ f, TypeRecords.Rep W κ a f → ∀ i, W.r i ρ →
      (∃! b, ReadPair W C f i b) ∧
      ∀ b, ReadPair W C f i b → ∀ z, W.r z b ↔
        ∃ v, TypeRecords.Rep W κ a v ∧ ∃ j, W.r j ρ ∧ Seed W κ g p v j f i ∧
          ReadPair W C v j z) ∧
    ∃ f, TypeRecords.Rep W κ a f ∧ (∀ t, W.r t κ → graphValue W.r f t x) ∧
      ∃ i, W.r i ρ ∧ ReadPair W C f i y

def Strength (W : World M) (κ ρ g p : M) :=
  IsOrdinal W.r ρ ∧ (∀ α, W.r α ρ → ∀ z, Sub W z α →
    ∃ x y, Img W κ ρ g p x y ∧ W.r z y) ∧
    ∃ z, Sub W z ρ ∧ ¬ ∃ x y, Img W κ ρ g p x y ∧ W.r z y

variable {e : Over W}

theorem seed_iff (h : Link W e.B p) (act : Acts W e.E.image g)
    (f) (i : e.B.Lg) (v) (j : e.B.Lg) :
    Seed W e.B.κ g p f i.val v j.val ↔ seedMem W e f i v j := by
  have all (P : M → Prop) : (∀ x, W.r x e.B.κ → P x) ↔ ∀ x : e.B.K, P x.val := h.toGround.all
  unfold Seed seedMem
  simp only [all,bi h.small,bi h.large]
  constructor
  · rintro ⟨a,d,r,k,t⟩
    obtain ⟨X,ha,hd⟩ := act.entries _ _ r
    exact ⟨X,fun x y => (ha _).symm.trans (k x y),(hd _).mp t⟩
  · rintro ⟨X,k,t⟩
    obtain ⟨a,d,r,ha,hd⟩ := act.inputs X
    exact ⟨a,d,r,fun x y => (ha _).trans (k x y),(hd _).mpr t⟩

theorem img_iff (h : Link W e.B p) (act : Acts W e.E.image g) (x y) :
    Img W e.B.κ e.B.support g p x y ↔ Image W e x y := by
  have all (P : M → Prop) : (∀ x, W.r x e.B.support → P x) ↔ ∀ x : e.B.Lg, P x.val := h.toGround.all
  have ex (P : M → Prop) : (∃ x, W.r x e.B.support ∧ P x) ↔ ∃ x : e.B.Lg, P x.val := h.toGround.ex
  unfold Img Image
  simp only [all,ex,seed_iff (e := e) h act,ReadPair,exists_eq_left]

theorem strength_iff (h : Link W e.B p) (act : Acts W e.E.image g) :
    Strength W e.B.κ e.B.support g p ↔ ExactStrength W e e.B.support := by
  unfold Strength ExactStrength
  simp only [img_iff (e := e) h act,Sub]

def Moving (W : World M) (δ κ l b k t : M) :=
  ∃ ρ p g, Charts W κ ρ p ∧ ActionGraph W κ ρ g ∧ Tests W κ ρ g p ∧ Complete W κ ρ g p ∧
    inV W g δ ∧ W.r l ρ ∧ Inacc W ρ ∧ Strength W κ ρ g p ∧
    Img W κ ρ g p κ k ∧ Img W κ ρ g p b t

theorem moving_iff [Nonempty M] (H : modelsZF W.r) (δ κ l b k t : M) :
    Moving W δ κ l b k t ↔ Uniform.Move W δ κ l b k t := by
  constructor
  · rintro ⟨ρ,p,g,charts,ag,tests,complete,small,lt,inc,str,ik,it⟩
    obtain ⟨B,rfl,rfl,h⟩ := chartsBase H charts
    obtain ⟨E,act⟩ := createAction H h.toGround ag
    have laws := sufficient ((tests_iff h act).mp tests)
    let S : Short B := ⟨E,laws⟩
    have c : Graph S g := actsGraph h.toGround ag act laws
    let F : Extender B := ⟨S,g,c,(complete_iff H h c).mp complete⟩
    let e : Over W := ⟨B,h.ambient,h.ground,h.cut,h.id,F⟩
    exact ⟨e,small,rfl,lt,inc,(strength_iff (e:=e) h act).mp str,
      (img_iff (e:=e) h act _ _).mp ik,(img_iff (e:=e) h act _ _).mp it⟩
  · rintro ⟨e,small,rfl,lt,inc,str,ik,it⟩
    have gr : Ground W e.B := ⟨e.ambient,e.ground,e.cut,e.id⟩
    obtain ⟨p,h,charts⟩ := chartLink H gr
    obtain ⟨ag,act⟩ := graphActs H gr e.E.codes
    exact ⟨_,p,e.E.graph,charts,ag,(tests_iff h act).mpr (necessary e.E.laws),
      (complete_iff H h e.E.codes).mpr e.E.complete,small,lt,inc,
      (strength_iff (e:=e) h act).mpr str,(img_iff (e:=e) h act _ _).mpr ik,
      (img_iff (e:=e) h act _ _).mpr it⟩
end PC2D1.FND06.D01_09c2.Raw
end

section
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
namespace PC2D1.FND06.D01_09c2
namespace Uniform

variable {α β : Type}


open Raw
variable {R : ∀ {M : Type u}, World M → (α → M) → M → Prop}

theorem U.unique (h : U (fun W (s : Option α → _) => R W (s ∘ some) (s none))) :
    U (fun W s => ∃! x, R W s x) := by
  change U (fun W s => ∃ x, R W s x ∧ ∀ y, R W s y → y = x)
  apply U.ex
  apply U.and
  · exact h
  apply U.all
  apply U.imp
  · exact h.sub (fun i => i.elim none (some ∘ some))
  exact eq none (some none)

theorem uTrue : U.{u} (α := α) (fun _ _ => True) := by
  refine ⟨⊤,?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact iff_true_intro (fun h => h)

theorem uOmegaSet (i : α) : U.{u} (fun W s => OmegaSet W (s i)) := by
  refine ⟨Formula.relabel (fun _ => i) (Core.Choice.leastInductive ()),?_⟩
  intro M _ W Z s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel

local macro "uraw0" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uCode (p x y z : α) : U.{u} (fun W s => Raw.Code W (s p) (s x) (s y) (s z)) := by
  unfold Raw.Code
  uraw0

set_option maxHeartbeats 5000000 in
theorem uSub (x y : α) : U.{u} (fun W s => Raw.Sub W (s x) (s y)) := by
  unfold Raw.Sub
  uraw0

set_option maxHeartbeats 5000000 in
theorem uReadPair (C f i b : α) : U.{u} (fun W s => Raw.ReadPair W (s C) (s f) (s i) (s b)) := by
  unfold Raw.ReadPair
  uraw0

local macro "uraw1" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine uCode _ _ _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uChart (p κ : α) : U.{u} (fun W s => Raw.Chart W (s p) (s κ)) := by
  unfold Raw.Chart PairBefore Maximum
  uraw1

set_option maxHeartbeats 5000000 in
theorem uBi (p a x y : α) : U.{u} (fun W s => Raw.Bi W (s p) (s a) (s x) (s y)) := by
  unfold Raw.Bi
  uraw1

local macro "uraw2" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine uChart _ _
    | refine uSub _ _
    | refine uCode _ _ _ _
    | refine uBi _ _ _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uCharts (κ ρ p : α) : U.{u} (fun W s => Raw.Charts W (s κ) (s ρ) (s p)) := by
  unfold Raw.Charts
  uraw2

set_option maxHeartbeats 5000000 in
theorem uActionGraph (κ ρ g : α) : U.{u} (fun W s => Raw.ActionGraph W (s κ) (s ρ) (s g)) := by
  unfold Raw.ActionGraph
  uraw2

set_option maxHeartbeats 5000000 in
theorem uTri (p a x y z : α) : U.{u} (fun W s => Raw.Tri W (s p) (s a) (s x) (s y) (s z)) := by
  unfold Raw.Tri
  uraw2

set_option maxHeartbeats 5000000 in
theorem uSeed (κ g p f i v j : α) : U.{u} (fun W s => Raw.Seed W (s κ) (s g) (s p) (s f) (s i) (s v) (s j)) := by
  unfold Raw.Seed
  uraw2

set_option maxHeartbeats 5000000 in
theorem uComplete (κ ρ g p : α) : U.{u} (fun W s => Raw.Complete W (s κ) (s ρ) (s g) (s p)) := by
  unfold Raw.Complete Path
  uraw2

local macro "uraw3" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine uBi _ _ _ _
    | refine uTri _ _ _ _ _
    | refine uSeed _ _ _ _ _ _ _
    | refine uReadPair _ _ _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uTests (κ ρ g p : α) : U.{u} (fun W s => Raw.Tests W (s κ) (s ρ) (s g) (s p)) := by
  unfold Raw.Tests R1 R2 R3
  uraw3

set_option maxHeartbeats 5000000 in
theorem uImg (κ ρ g p x y : α) : U.{u} (fun W s => Raw.Img W (s κ) (s ρ) (s g) (s p) (s x) (s y)) := by
  unfold Raw.Img TypeRecords.Rep
  uraw3

local macro "uraw4" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine uImg _ _ _ _ _ _
    | refine uSub _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uStrength (κ ρ g p : α) : U.{u} (fun W s => Raw.Strength W (s κ) (s ρ) (s g) (s p)) := by
  unfold Raw.Strength
  uraw4

local macro "uraw5" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine gv _ _ _
    | refine uCharts _ _ _
    | refine uActionGraph _ _ _
    | refine uTests _ _ _ _
    | refine uComplete _ _ _ _
    | refine uStrength _ _ _ _
    | refine uImg _ _ _ _ _ _
    | refine graph _ _
    | refine pair _ _ _
    | refine ord _
    | refine uOmegaSet _
    | refine inaccessible _
    | refine level _ _
    | refine uTrue
    | apply U.all
    | apply U.unique
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

set_option maxHeartbeats 5000000 in
theorem uMoving (δ κ l b k t : α) : U.{u} (fun W s => Raw.Moving W (s δ) (s κ) (s l) (s b) (s k) (s t)) := by
  unfold Raw.Moving
  uraw5


theorem movesDef : MovesDef.{u} := by
  intro α δ κ l b k t
  apply (uMoving δ κ l b k t).congr
  intro M _ W Z s
  exact Raw.moving_iff (W:=W) (fun _ h => Z _ (.inr h)) _ _ _ _ _ _

end Uniform

theorem uniform : Expected.uniform.{u} := Uniform.fromMoves Uniform.movesDef

end PC2D1.FND06.D01_09c2
end

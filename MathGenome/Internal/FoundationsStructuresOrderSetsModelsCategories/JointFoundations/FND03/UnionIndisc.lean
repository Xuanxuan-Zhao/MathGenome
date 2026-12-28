import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SimpleLaws
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Lex

open FirstOrder FirstOrder.Language Cardinal Order Set Filter
universe u t z
namespace JointFoundations.FND03
open BF Witness Relative Kim Simple
namespace Copies
set_option linter.unusedSectionVars false
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B : Set M} {α : Type t} {β : Type z} {s : ℕ → β → M}

lemma countSize (inf : ℵ₀ ≤ μ) (hb : lift.{u} (#β) ≤ lift.{z} μ) :
    lift.{u} (#(ℕ × β)) ≤ lift.{z} μ := by
  rw [mk_prod,lift_mul]
  simp only [mk_nat,lift_aleph0,lift_lift]
  exact mul_le_of_le (by simpa using lift_le.{z}.mpr inf) (by simpa using lift_le.{z}.mpr inf) hb

lemma countSmall (hm : IsAmbient T M κ) (hb : Below κ β) : Below κ (ℕ × β) := by
  unfold Below at *
  rw [mk_prod,lift_mul]
  simp only [mk_nat,lift_aleph0,lift_lift]
  have h : ℵ₀ < lift.{z} κ := by simpa using lift_lt.{_,z}.mpr hm.2.2.1
  exact mul_lt_of_lt h.le h hb

lemma shift (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (h : IsIndiscernibleOver L A s) (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ e : M ≃[L] M, (∀ m ∈ A, e m = m) ∧ ∀ i j, e (s i j) = s (f i) j := by
  let r (i : ULift.{u} ℕ) := s i.down
  obtain ⟨e,fix,he⟩ := move hm ha (prodSmall hm (I := ULift.{u} ℕ)
    (by simpa using hm.2.2.1) hb)
    (whole (s := fun i : ULift.{u} ℕ => s (f i.down)) (r := r) ⟨0⟩
      (fun n x hx => h n (ULift.down ∘ x) (f ∘ ULift.down ∘ x)
        (fun _ _ g => hx g) (fun _ _ g => hf (hx g))))
  exact ⟨e,fix,fun i j => congrFun he (⟨i⟩,j)⟩

lemma invFix {e : M ≃[L] M} {x : M} (h : e x = x) : e.symm x = x :=
  e.injective ((e.apply_symm_apply _).trans h.symm)

/-- Each finite prefix of J followed by the entire fixed tail can be moved onto s. -/
def Precedes (L : Language.{u,u}) {M : Type u} [L.Structure M] (A : Set M)
    (J s : ℕ → β → M) :=
  ∀ k : ℕ, ∃ e : M ≃[L] M, (∀ m ∈ A, e m = m) ∧
    (∀ i < k, ∀ j, e (J i j) = s i j) ∧ ∀ i j, e (s i j) = s (k+i) j

lemma gap (k d : ℕ) : StrictMono (fun i => if i < k then i else d+i) := by
  intro a b ab
  dsimp only
  split_ifs <;> omega

/-- Pull the first d entries back by the d-step shift. Over the whole tail, each fixed prefix has constant type once d is large enough. -/
lemma prepend (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (h : IsIndiscernibleOver L A s) : ∃ J, Precedes L A J s := by
  let B := A ∪ range (Function.uncurry s)
  have sm := enlarge hm ha (countSmall hm hb) (Function.uncurry s)
  choose e fix he using fun k : ℕ => shift hm ha hb h (k+·) (by intro i j ij; dsimp; omega)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let x (d : ℕ) (p : ℕ × β) := (e d).symm (s p.1 p.2)
  obtain ⟨y,hy⟩ := limit hm sm (countSmall hm hb) U x
  refine ⟨Function.curry y,fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    exact ⟨e 0,fix 0,fun i hi => by omega,he 0⟩
  let f : ℕ × β → ℕ × β := fun p => (if p.1 < k then p.1 else 0,p.2)
  have eq : (namedTheory L B).typeOf (y ∘ f) = (namedTheory L B).typeOf (x k ∘ f) := by
    apply over.mpr
    intro φ
    let p := Sum.map (id : B → B) f
    have cp (a : ℕ × β → M) : Sum.elim Subtype.val a ∘ p =
        Sum.elim Subtype.val (a ∘ f) := by funext i; cases i <;> rfl
    have g := hy (φ.relabel p)
    rw [Formula.realize_relabel,cp] at g
    refine g.trans (Iff.trans ?_ (eventually_const (f := (U : Filter ℕ))))
    apply eventually_congr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop k] with d hd
    rw [Formula.realize_relabel,cp]
    obtain ⟨a,fa,ha'⟩ := shift hm ha hb h _ (gap k (d-k))
    let b := (e d).symm.comp (a.comp (e k))
    have fb : ∀ m ∈ B, b m = m := by
      rintro m (hm'|⟨⟨i,j⟩,rfl⟩)
      · change (e d).symm (a (e k m)) = m
        rw [fix k m hm',fa m hm',invFix (fix d m hm')]
      · change (e d).symm (a (e k (s i j))) = s i j
        rw [he,ha',ite_eq_right (by omega),show d-k+(k+i) = d+i by omega,← he,
          FirstOrder.Language.Equiv.symm_apply_apply]
    apply Iff.symm
    apply over.mp (byAuto b fb (x := x k ∘ f) (y := x d ∘ f) ?_) φ
    funext q
    change (e d).symm (a (e k ((e k).symm (s (f q).1 (f q).2)))) = _
    rw [FirstOrder.Language.Equiv.apply_symm_apply,ha',ite_eq_left (by simp [f]; split <;> omega)]
    rfl
  obtain ⟨a,fa,ea⟩ := move hm sm (countSmall hm hb) eq
  refine ⟨(e k).comp a,fun m g => (congrArg (e k) (fa m (Or.inl g))).trans (fix k m g),?_,?_⟩
  · intro i hi j
    have b := congrFun ea (i,j)
    simp only [Function.comp_apply,f,ite_eq_left hi,x] at b
    exact (congrArg (e k) b).trans ((e k).apply_symm_apply _)
  · intro i j
    exact (congrArg (e k) (fa _ (Or.inr ⟨(i,j),rfl⟩))).trans (he k i j)


abbrev past (s : ℕ → β → M) (i : ℕ) := ⋃ j < i, range (s j)
abbrev allEntries (s : ℕ → β → M) := range (Function.uncurry s)

lemma bound {J : ℕ → β → M} {n : ℕ} {p : Fin n → M}
    (h : ∀ j, p j ∈ A ∪ allEntries J) : ∃ k, ∀ j, p j ∈ A ∪ past J k := by
  have ex (j : Fin n) : ∃ k : ℕ, p j ∈ A ∪ past J k := by
    rcases h j with hj|⟨⟨i,l⟩,he⟩
    · exact ⟨0,Or.inl hj⟩
    · exact ⟨i+1,Or.inr (mem_iUnion₂.mpr ⟨i,by omega,l,he⟩)⟩
  choose k hk using ex
  obtain ⟨d,hd⟩ := Finite.bddAbove_range k
  refine ⟨d,fun j => ?_⟩
  have le := hd (mem_range_self j)
  exact union_subset_union_right A (iUnion₂_mono' fun i hi =>
    ⟨i,lt_of_lt_of_le hi le,Subset.refl _⟩) (hk j)

lemma finiteBase {J : ℕ → β → M} {a b : α → M}
    (h : ∀ k, ∃ e : M ≃[L] M, (∀ m ∈ A ∪ past J k, e m = m) ∧ ⇑e ∘ a = b) :
    (namedTheory L (A ∪ allEntries J)).typeOf a =
      (namedTheory L (A ∪ allEntries J)).typeOf b := by
  let B := A ∪ allEntries J
  let R := range fun j : B ⊕ α => (Sum.elim Subtype.val a j,Sum.elim Subtype.val b j)
  have g : Good L R := by
    intro n x y xy φ
    choose p hp using xy
    have ex (j : Fin n) : ∃ k, ∀ e : M ≃[L] M, (∀ m ∈ A ∪ past J k, e m = m) →
        ⇑e ∘ a = b → e (x j) = y j := by
      have hj := hp j
      change (Sum.elim Subtype.val a (p j),Sum.elim Subtype.val b (p j)) = _ at hj
      cases he : p j with
      | inl m =>
        obtain ⟨k,hk⟩ := bound (p := fun _ : Fin 1 => m.val) (fun _ => m.property)
        refine ⟨k,fun e fe _ => ?_⟩
        rw [he] at hj
        rw [← (Prod.mk.inj hj).1,← (Prod.mk.inj hj).2]
        exact fe _ (hk 0)
      | inr l =>
        refine ⟨0,fun e _ ee => ?_⟩
        rw [he] at hj
        rw [← (Prod.mk.inj hj).1,← (Prod.mk.inj hj).2]
        exact congrFun ee l
    choose k hk using ex
    obtain ⟨d,hd⟩ := Finite.bddAbove_range k
    obtain ⟨e,fe,ee⟩ := h d
    have eq : ⇑e ∘ x = y := by
      funext j
      apply hk j e _ ee
      rintro m (hm|hm)
      · exact fe m (Or.inl hm)
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hm
      exact fe m (Or.inr (mem_iUnion₂.mpr ⟨i,hi.trans_le (hd (mem_range_self j)),hi'⟩))
    rw [← eq,StrongHomClass.realize_formula]
  exact over.mpr (g.all _ _ (fun j => ⟨j,rfl⟩))

lemma extendIndex {n : ℕ} {x : Fin n → ℕ} (hx : StrictMono x) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i : Fin n, f i = x i := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range x
  refine ⟨fun i => if hi : i < n then x ⟨i,hi⟩ else d+i,?_,by simp⟩
  intro i j ij
  dsimp only
  split_ifs with hi hj hj
  · exact hx ij
  · have := hd (mem_range_self (f := x) ⟨i,hi⟩)
    omega
  · omega
  · omega

lemma tailIndisc (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (h : IsIndiscernibleOver L A s) {J} (hj : Precedes L A J s) :
    IsIndiscernibleOver L (A ∪ allEntries J) s := by
  have step (n : ℕ) (x : Fin n → ℕ) (hx : StrictMono x) :
      (namedTheory L (A ∪ allEntries J)).typeOf (subtuple s (Fin.val : Fin n → ℕ)) =
      (namedTheory L (A ∪ allEntries J)).typeOf (subtuple s x) := by
    obtain ⟨f,hf,fx⟩ := extendIndex hx
    apply finiteBase
    intro k
    obtain ⟨e,fe,pe,te⟩ := hj k
    let g (i : ℕ) := if i < k then i else k+f (i-k)
    have hg : StrictMono g := by
      intro i j ij
      unfold g
      split_ifs <;> try omega
      exact Nat.add_lt_add_left (hf (by omega)) _
    obtain ⟨a,fa,ea⟩ := shift hm ha hb h g hg
    refine ⟨e.symm.comp (a.comp e),?_,?_⟩
    · rintro m (hm'|hm')
      · change e.symm (a (e m)) = m
        rw [fe m hm',fa m hm',invFix (fe m hm')]
      obtain ⟨i,hi,j,rfl⟩ := mem_iUnion₂.mp hm'
      change e.symm (a (e (J i j))) = _
      rw [pe i hi,ea,show g i = i by simp [g,hi],← pe i hi,e.symm_apply_apply]
    · funext ⟨i,j⟩
      change e.symm (a (e (s i.val j))) = s (x i) j
      rw [te,ea,show g (k+i.val) = k+x i by simp [g,fx],← te,e.symm_apply_apply]
  exact fun n x y hx hy => (step n x hx).symm.trans (step n y hy)


/-- Move all predecessors into J while fixing the later entry and the finitely many named parameters. The resulting realization lies in the base and works on any dividing sequence. -/
lemma previousND (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (h : IsIndiscernibleOver L A s) {J} (hj : Precedes L A J s)
    (sm : #(↥(A ∪ allEntries J)) < κ) (i : ℕ) :
    ¬ TypeDividesOver L κ (A ∪ allEntries J)
      ((namedTheory L ((A ∪ allEntries J) ∪ range (s i))).typeOf
        (Subtype.val : past s i → M)) := by
  rintro ⟨n,φ,p,hp,I,o,inf,hi,r,l,_,hr,ir,q,_,bad⟩
  let b := fun j => (p j).val
  obtain ⟨k,hk⟩ := bound (A := A ∪ range (s i)) (J := J) (p := b) (fun j => by
    rw [union_right_comm]; exact (p j).property)
  obtain ⟨e,fe,pe,te⟩ := hj k
  obtain ⟨d,fd,pd,td⟩ := hj (k+i)
  obtain ⟨a,fa,ea⟩ := shift hm ha hb h _ (gap (k+i) i)
  let g := d.symm.comp (a.comp e)
  have gb (j) : g (b j) = b j := by
    change d.symm (a (e (b j))) = _
    rcases hk j with (m|m)|m
    · rw [fe _ m,fa _ m,invFix (fd _ m)]
    · obtain ⟨z,hz⟩ := m
      rw [← hz,te,ea,ite_eq_right (by omega),show i+(k+i) = k+i+i by omega,← td,d.symm_apply_apply]
    · obtain ⟨l,hl,z,hz⟩ := mem_iUnion₂.mp m
      rw [← hz,pe l hl,ea,ite_eq_left (by omega),← pd l (by omega),d.symm_apply_apply]
  let x := ⇑g ∘ (Subtype.val : past s i → M)
  have gx (j : past s i) : x j ∈ A ∪ allEntries J := by
    obtain ⟨l,hl,z,hz⟩ := mem_iUnion₂.mp j.property
    refine Or.inr ⟨(k+l,z),?_⟩
    change J (k+l) z = d.symm (a (e j.val))
    rw [← hz,te,ea,ite_eq_left (by omega),← pd (k+l) (by omega),d.symm_apply_apply]
  have hφ : φ.Realize (Sum.elim x b) :=
    mapInstance g (fun _ => rfl) gb φ ((Relative.mem φ p).mp hp)
  let f := Infinite.natEmbedding I
  apply bad (f ∘ Fin.val) (f.injective.comp Fin.val_injective)
  refine ⟨x,fun j => ?_⟩
  obtain ⟨u,fu,eu⟩ := move hm sm (small hm _) (single ir l ((f ∘ Fin.val) j))
  rw [hr] at eu
  exact mapInstance u (fun z => fu _ (gx z)) (congrFun eu) φ hφ

lemma pastSub (s : ℕ → β → M) (i : ℕ) : past s i ⊆ allEntries s := by
  intro x hx
  obtain ⟨l,_,z,rfl⟩ := mem_iUnion₂.mp hx
  exact ⟨(l,z),rfl⟩

variable (hm : IsAmbient T M κ) (simple : SimpleTheory T) (ht : tau L ≤ μ) (hk : μ < κ)
    (hs : succ (tau L) < κ) (hl : extractionLength (2 ^ μ) ≤ κ)
include hm simple ht hk hs hl

lemma tailMorley (ha : #A ≤ μ) (hb : lift.{u} (#β) ≤ lift.{z} μ)
    (h : IsIndiscernibleOver L A s) :
    ∃ B : Set M, A ⊆ B ∧ #B ≤ μ ∧ IsMorleySequence L κ B s := by
  have inf := (le_max_right _ _).trans ht
  have sm : Below κ β := hb.trans_lt (lift_lt.mpr hk)
  obtain ⟨J,hj⟩ := prepend hm (ha.trans_lt hk) sm h
  let B := A ∪ allEntries J
  have mb : #B ≤ μ := (mk_union_le _ _).trans
    (add_le_of_le inf ha (rangeCard_le _ (countSize inf hb)))
  refine ⟨B,subset_union_left,mb,tailIndisc hm (ha.trans_lt hk) sm h hj,fun i => ?_⟩
  have nd := previousND hm (ha.trans_lt hk) sm h hj (mb.trans_lt hk) i
  have ip : SetsIndependentOver L κ B (past s i) (range (s i)) :=
    independent_iff_nonforking.mpr (mt (typeForks_iff_divides hm simple ht hk hs hl mb _).mp nd)
  exact nondividing_of_independent (independent_range.mpr
    (independent_symm hm simple ht hk hs hl mb
      ((mk_le_mk_of_subset (pastSub s i)).trans (rangeCard_le _ (countSize inf hb)))
      (rangeCard_le _ hb) ip))


omit hm simple ht hk hs hl in
/-- Read a finite list of equal-length blocks in lexicographic order. -/
lemma blocksIndisc (h : IsIndiscernibleOver L A s) (k : ℕ) :
    IsIndiscernibleOver L A (fun i (p : Fin k × β) => s (i*k+p.1.val) p.2) := by
  intro n x y hx hy
  let D := Fin n ×ₗ Fin k
  let e := monoEquivOfFin D rfl
  let f (z : Fin n → ℕ) (p : D) := z (ofLex p).1 * k + (ofLex p).2.val
  have mf (z : Fin n → ℕ) (hz : StrictMono z) : StrictMono (f z) := by
    intro a b ab
    unfold f
    rcases Prod.Lex.lt_iff.mp ab with lt|⟨eq,lt⟩
    · have le := Nat.mul_le_mul_right k (hz lt)
      rw [Nat.succ_mul] at le
      omega
    · rw [eq]
      exact Nat.add_lt_add_left lt _
  have g := over.mp (h _ (f x ∘ e) (f y ∘ e) ((mf x hx).comp e.strictMono)
    ((mf y hy).comp e.strictMono))
  let p := Sum.map (id : A → A) (fun j : Fin n × (Fin k × β) =>
    (e.symm (toLex (j.1,j.2.1)),j.2.2))
  have eq (z : Fin n → ℕ) :
      Sum.elim (Subtype.val : A → M) (subtuple s (f z ∘ e)) ∘ p =
      Sum.elim Subtype.val (subtuple (fun i (q : Fin k × β) => s (i*k+q.1.val) q.2) z) := by
    funext i
    cases i <;> simp [p,subtuple,f]
  apply over.mpr
  have gg := g.comp p
  rwa [eq,eq] at gg

abbrev segment (s : ℕ → β → M) (i k : ℕ) := ⋃ j < k, range (s (i+j))

/-- Concatenate successive entries over the parameters preceding the segment. -/
lemma segmentIndep (ha : #A ≤ μ) (hb : lift.{u} (#β) ≤ lift.{z} μ)
    (h : IsMorleySequence L κ A s) (i k : ℕ) :
    SetsIndependentOver L κ A (segment s i k) (past s i) := by
  have inf := (le_max_right _ _).trans ht
  have total : #(allEntries s) ≤ μ := rangeCard_le _ (countSize inf hb)
  have prev := (mk_le_mk_of_subset (pastSub s i)).trans total
  have sm := ((mk_union_le A (past s i)).trans (add_le_of_le inf ha prev)).trans_lt hk
  induction k with
  | zero =>
    have nd := monoND (h.2 i) (Subset.refl _) (Subset.refl _)
    have ind := (independent_iff_nonforking (B := past s i)).mpr
      (mt (typeForks_iff_divides hm simple ht hk hs hl ha _).mp nd)
    have empty (j : segment s i 0) : False := by
      obtain ⟨l,hl,_⟩ := mem_iUnion₂.mp j.property
      omega
    have eq : (Subtype.val : segment s i 0 → M) =
        s i ∘ (fun j => (empty j).elim) := funext fun j => (empty j).elim
    unfold SetsIndependentOver
    rw [eq]
    exact independent_mono ind (Subset.refl _) _
  | succ k ih =>
    let D := segment s i k
    have sub : D ⊆ allEntries s := by
      intro x hx
      obtain ⟨l,_,z,rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨(i+l,z),rfl⟩
    let a := (Subtype.val : D → M)
    let b := s (i+k)
    have nd := concatNondividing hm A (A ∪ past s i) subset_union_left sm
      (lift_lt.mpr (((mk_le_mk_of_subset sub).trans total).trans_lt hk))
      (hb.trans_lt (lift_lt.mpr hk)) a b (nondividing_of_independent ih) (by
        apply monoND (h.2 (i+k)) subset_union_left
        rintro x ((hx|hx)|⟨j,rfl⟩)
        · exact Or.inl hx
        · obtain ⟨l,hl,g⟩ := mem_iUnion₂.mp hx
          exact Or.inr (mem_iUnion₂.mpr ⟨l,by omega,g⟩)
        · obtain ⟨l,hl,g⟩ := mem_iUnion₂.mp j.property
          exact Or.inr (mem_iUnion₂.mpr ⟨i+l,by omega,g⟩))
    have ind := (independent_iff_nonforking (B := past s i)).mpr
      (mt (typeForks_iff_divides hm simple ht hk hs hl ha _).mp nd)
    have cov (j : segment s i (k+1)) : j.val ∈ range (Sum.elim a b) := by
      obtain ⟨l,hl,z,hz⟩ := mem_iUnion₂.mp j.property
      by_cases he : l = k
      · subst l
        exact ⟨.inr z,hz⟩
      exact ⟨.inl ⟨j.val,mem_iUnion₂.mpr ⟨l,by omega,z,hz⟩⟩,rfl⟩
    choose p hp using cov
    have g := independent_mono ind (Subset.refl _) p
    rw [show Sum.elim a b ∘ p = Subtype.val from funext hp] at g
    exact g


omit hm simple ht hk hs hl in
lemma segSub (s : ℕ → β → M) (i k : ℕ) : segment s i k ⊆ allEntries s := by
  intro x hx
  obtain ⟨l,_,z,rfl⟩ := mem_iUnion₂.mp hx
  exact ⟨(i+l,z),rfl⟩

omit simple ht hk hs hl in
lemma shiftedIndisc (ha : #A < κ) (hb : Below κ β)
    (h : IsIndiscernibleOver L A s) (k : ℕ) {n : ℕ} {p : Fin n → M}
    (hp : ∀ j, p j ∈ A ∪ past s k) (e : ℕ → M ≃[L] M)
    (fe : ∀ i m, m ∈ A → e i m = m) (te : ∀ i l j, e i (s l j) = s (i*k+l) j) :
    IsIndiscernibleOver L A (fun i => ⇑(e i) ∘ p) := by
  let r (i : ULift.{u} ℕ) (q : Fin k × β) := s (i.down*k+q.1.val) q.2
  have ir : IsIndiscernibleOver L A r := fun m x y hx hy =>
    blocksIndisc h k m (ULift.down ∘ x) (ULift.down ∘ y)
      (fun _ _ g => hx g) (fun _ _ g => hy g)
  have sm : Below κ (Fin k × β) := by
    unfold Below at *
    rw [mk_prod,lift_mul]
    simp only [lift_lift,mk_fin,lift_natCast]
    have hh : ℵ₀ < lift.{z} κ := by simpa using lift_lt.{_,z}.mpr hm.2.2.1
    exact mul_lt_of_lt hh.le (natCast_lt_aleph0.trans hh) hb
  have ex (j : Fin n) : ∃ q : A ⊕ (Fin k × β),
      ∀ i : ℕ, Sum.elim Subtype.val (r ⟨i⟩) q = e i (p j) := by
    rcases hp j with m|m
    · exact ⟨.inl ⟨_,m⟩,fun i => (fe i _ m).symm⟩
    obtain ⟨l,hl,z,hz⟩ := mem_iUnion₂.mp m
    exact ⟨.inr (⟨l,hl⟩,z),fun i => by rw [← hz]; exact (te i l z).symm⟩
  choose q hq using ex
  have eq : (fun i => ⇑(e i) ∘ p) = fun i : ℕ => Sum.elim Subtype.val (r ⟨i⟩) ∘ q :=
    funext fun i => funext fun j => (hq j i).symm
  rw [eq]
  intro m x y hx hy
  exact project hm ha sm ir q m (ULift.up ∘ x) (ULift.up ∘ y)
    (fun _ _ g => hx g) (fun _ _ g => hy g)

/-- A forking formula would divide. Its shifted parameters form a Morley sequence, while the same witness realizes the formula on every block. -/
lemma independentOfIndisc (ha : #A ≤ μ) (hb : lift.{u} (#β) ≤ lift.{z} μ)
    (h : IsMorleySequence L κ A s) {x : α → M} (hx : Below κ α)
    (ir : IsIndiscernibleOver L (A ∪ range x) s) :
    IndependentOver L κ A x (allEntries s) := by
  intro m j hf
  obtain ⟨n,φ,p,hp,real,fork⟩ := forks_typeOf_iff.mp hf
  have div := (forks_iff_divides hm simple ht hk hs hl ha φ p).mp fork
  obtain ⟨k,hk'⟩ := bound hp
  have sm : Below κ β := hb.trans_lt (lift_lt.mpr hk)
  choose e fe te using fun i : ℕ => shift hm (enlarge hm (ha.trans_lt hk) hx x) sm ir
    (i*k+·) (by intro l r lr; exact Nat.add_lt_add_left lr _)
  let d (i : ℕ) := ⇑(e i) ∘ p
  have fd (i : ℕ) (l : Fin n) : d i l ∈ A ∪ segment s (i*k) k := by
    change e i (p l) ∈ _
    rcases hk' l with g|g
    · rw [fe i _ (Or.inl g)]
      exact Or.inl g
    obtain ⟨r,hr,z,hz⟩ := mem_iUnion₂.mp g
    rw [← hz,te]
    exact Or.inr (mem_iUnion₂.mpr ⟨r,hr,mem_range_self z⟩)
  have h0 : d 0 = p := by
    funext l
    change e 0 (p l) = _
    rcases hk' l with g|g
    · exact fe 0 _ (Or.inl g)
    obtain ⟨r,_,z,hz⟩ := mem_iUnion₂.mp g
    rw [← hz,te,zero_mul,zero_add]
  have st : Strong L κ A d := by
    refine ⟨shiftedIndisc hm (ha.trans_lt hk) sm h.1 k hk' e
      (fun i m g => fe i m (Or.inl g)) te,fun i => ?_⟩
    have total : #(allEntries s) ≤ μ :=
      rangeCard_le _ (countSize ((le_max_right _ _).trans ht) hb)
    have ip := parameters hm simple ht hk hs hl ha
      ((mk_le_mk_of_subset (segSub s (i*k) k)).trans total)
      ((mk_le_mk_of_subset (pastSub s (i*k))).trans total)
      (segmentIndep hm simple ht hk hs hl ha hb h (i*k) k) (d i) (fd i)
    apply independent_iff_nonforking.mpr
    rw [typeForks_iff_divides hm simple ht hk hs hl ha]
    apply monoND (nondividing_of_independent ip) (Subset.refl _)
    rintro a (g|g)
    · exact Or.inl g
    obtain ⟨l,lt,z,rfl⟩ := mem_iUnion₂.mp g
    rcases fd l z with g|g
    · exact Or.inl g
    obtain ⟨r,hr,q⟩ := mem_iUnion₂.mp g
    have le := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at le
    exact Or.inr (mem_iUnion₂.mpr ⟨l*k+r,by omega,q⟩)
  obtain ⟨q,_,bad⟩ := kimLemma hm hs simple A (ha.trans_lt hk) φ d st.morley (by rwa [h0])
  exact bad Fin.val Fin.val_injective ⟨x ∘ j,fun l => mapInstance (e l.val)
    (fun z => fe l.val _ (Or.inr (mem_range_self (j z)))) (fun _ => rfl) φ real⟩


omit simple ht hk hs hl in
/-- Use relative indiscernibility and move the replacement sequence back, carrying the witness with it. -/
lemma adjust (hb : #B < κ) (hx : Below κ α) (hy : Below κ β)
    (h : IsIndiscernibleOver L B s) {a : α → M}
    (ia : IndependentOver L κ B a (range (s 0))) :
    ∃ x : α → M, (namedTheory L (B ∪ range (s 0))).typeOf x =
      (namedTheory L (B ∪ range (s 0))).typeOf a ∧
      IsIndiscernibleOver L (B ∪ range x) s := by
  let t (i : ULift.{u} ℕ) := s i.down
  have hi : #(ULift.{u} ℕ) < κ := by simpa using hm.2.2.1
  have it : IsIndiscernibleOver L B t := fun n x y gx gy =>
    h n (ULift.down ∘ x) (ULift.down ∘ y) (fun _ _ g => gx g) (fun _ _ g => gy g)
  obtain ⟨r,_,eq,ir⟩ := replaceSeq hm hb hx hy (nondividing_of_independent ia)
    hi t ⟨0⟩ (fun i => Nat.zero_le i.down) rfl it
  obtain ⟨e,fe,he⟩ := move hm (enlarge hm hb hy (s 0)) (prodSmall hm hi hy) eq
  refine ⟨⇑e ∘ a,(byAuto e fe rfl).symm,?_⟩
  have sub : ∀ m ∈ B ∪ range (⇑e ∘ a), e.symm m ∈ B ∪ range a := by
    rintro m (g|⟨j,rfl⟩)
    · rw [invFix (fe m (Or.inl g))]
      exact Or.inl g
    · exact Or.inr ⟨j,(e.symm_apply_apply _).symm⟩
  have g := imageIndisc ir e sub
  rw [show (fun i => ⇑e ∘ r i) = t from funext fun i => funext fun j => congrFun he (i,j)] at g
  exact fun n x y gx gy => g n (ULift.up ∘ x) (ULift.up ∘ y)
    (fun _ _ l => gx l) (fun _ _ l => gy l)

/-- Complete over the enlarged base and first entry while avoiding forking over A. The adjusted witness retains this completion and is independent from the tail over B. -/
lemma assemble (ab : A ⊆ B) (mb : #B ≤ μ)
    (hx : lift.{u} (#α) ≤ lift.{t} μ) (hy : lift.{u} (#β) ≤ lift.{z} μ)
    (h : IsMorleySequence L κ B s)
    (p : Set (L[[↥(A ∪ range (s 0))]].Formula α))
    (avoid : ∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) :
    ∃ x : α → M, IndependentOver L κ A x (range (Function.uncurry s)) ∧
      ∀ i : ℕ, ∀ e : M ≃[L] M, (∀ m ∈ A, e m = m) → ⇑e ∘ s 0 = s i →
        ∀ φ ∈ p, φ.Realize (⇑e.symm ∘ x) := by
  have sx : Below κ α := hx.trans_lt (lift_lt.mpr hk)
  have sy : Below κ β := hy.trans_lt (lift_lt.mpr hk)
  have sb := mb.trans_lt hk
  have sub : A ∪ range (s 0) ⊆ B ∪ range (s 0) := union_subset_union_left _ ab
  obtain ⟨q,hq,nd⟩ := complete_nonforking sub p avoid
  obtain ⟨a,rfl⟩ := IsSaturated.realizeSmallTuple hm.2.2.2.1
    (enlarge hm sb sy (s 0)) sx q
  have ia : IndependentOver L κ A a (B ∪ range (s 0)) := by
    apply independent_iff_nonforking.mpr
    rwa [union_eq_self_of_subset_left (ab.trans subset_union_left)]
  have ib : IndependentOver L κ B a (range (s 0)) :=
    independent_mono (independent_base ia ab (subset_union_left.trans subset_union_right))
      subset_union_right id
  obtain ⟨x,eq,ir⟩ := adjust hm sb sx sy h.1 ib
  have ix : IndependentOver L κ A x (B ∪ range (s 0)) := by
    apply independent_iff_nonforking.mpr
    rwa [union_eq_self_of_subset_left (ab.trans subset_union_left),eq]
  have it := independentOfIndisc hm simple ht hk hs hl mb hy h sx ir
  have inf := (le_max_right _ _).trans ht
  have size : #(↥(B ∪ allEntries s)) ≤ μ :=
    (mk_union_le _ _).trans (add_le_of_le inf mb (rangeCard_le _ (countSize inf hy)))
  have total := independent_trans hm simple ht hk hs hl ab subset_union_left mb size hx x
    (independent_mono ix subset_union_left id) (by
      apply independent_iff_nonforking.mpr
      rw [union_eq_self_of_subset_left subset_union_left]
      exact independent_iff_nonforking.mp it)
  refine ⟨x,independent_mono total subset_union_right id,?_⟩
  intro i e fe he φ hp
  obtain ⟨d,fd,hd⟩ := move hm (enlarge hm sb sx x) sy (single ir 0 i)
  have fix : ∀ m ∈ A ∪ range (s 0), (e.symm.comp d) m = m := by
    rintro m (g|⟨j,rfl⟩)
    · change e.symm (d m) = _
      rw [fd m (Or.inl (ab g)),invFix (fe m g)]
    · change e.symm (d (s 0 j)) = _
      rw [show d (s 0 j) = e (s 0 j) from congrFun (hd.trans he.symm) j,e.symm_apply_apply]
  have ex : ⇑(e.symm.comp d) ∘ x = ⇑e.symm ∘ x :=
    funext fun j => congrArg e.symm (fd _ (Or.inr (mem_range_self j)))
  have g := hq φ hp
  rw [← eq,restrict_typeOf,byAuto _ fix ex,Theory.CompleteType.formula_mem_typeOf] at g
  exact g
end Copies


/-- A common independent realization for the copies along a Morley sequence. -/
theorem unionMorley :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (s : ℕ → β → M), IsMorleySequence L κ A s →
    ∀ (p : Set (L[[↥(A ∪ range (s 0))]].Formula α)),
    (∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) →
    ∃ x : α → M, IndependentOver L κ A x (range (Function.uncurry s)) ∧
      ∀ i : ℕ, ∀ e : M ≃[L] M, (∀ m ∈ A, e m = m) → ⇑e ∘ s 0 = s i →
        ∀ φ ∈ p, φ.Realize (⇑e.symm ∘ x) := by
  intro L T M _ _ κ μ hm simple ht hk hs hl A ha α β hx hy s h p avoid
  exact Copies.assemble hm simple ht hk hs hl (Subset.refl A) ha hx hy h p avoid

/-- A common independent realization for the copies along any indiscernible sequence. -/
theorem unionIndisc :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (s : ℕ → β → M), IsIndiscernibleOver L A s →
    ∀ (p : Set (L[[↥(A ∪ range (s 0))]].Formula α)),
    (∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) →
    ∃ x : α → M, IndependentOver L κ A x (range (Function.uncurry s)) ∧
      ∀ i : ℕ, ∀ e : M ≃[L] M, (∀ m ∈ A, e m = m) → ⇑e ∘ s 0 = s i →
        ∀ φ ∈ p, φ.Realize (⇑e.symm ∘ x) := by
  intro L T M _ _ κ μ hm simple ht hk hs hl A ha α β hx hy s h p avoid
  obtain ⟨B,ab,mb,hb⟩ := Copies.tailMorley hm simple ht hk hs hl ha hy h
  exact Copies.assemble hm simple ht hk hs hl ab mb hx hy hb p avoid

end JointFoundations.FND03

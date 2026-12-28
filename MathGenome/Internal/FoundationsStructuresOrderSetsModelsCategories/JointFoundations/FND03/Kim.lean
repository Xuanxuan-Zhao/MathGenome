import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeIndisc
import Mathlib.SetTheory.Cardinal.Regular
open FirstOrder FirstOrder.Language Cardinal Set Filter Order
universe u v w t z
namespace JointFoundations.FND03
open BF Witness Relative
namespace Kim
variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B : Set M} {α : Type t} {β : Type z} {m n : ℕ}

set_option linter.unusedSectionVars false
lemma small (hm : IsAmbient T M κ) (γ : Type*) [Finite γ] : Below κ γ := by
  unfold Below
  exact (by simp : lift.{w} (#γ) < ℵ₀).trans (by simpa using hm.2.2.1)

lemma imageDiv {p : Fin n → M} {φ : L.Formula (α ⊕ Fin n)}
    (h : DividesOver L κ A φ p) (e : M ≃[L] M)
    (sub : ∀ x ∈ B, e.symm x ∈ A) : DividesOver L κ B φ (⇑e ∘ p) := by
  obtain ⟨I,o,inf,hi,s,i,h0,rfl,hs,k,hk,bad⟩ := h
  refine ⟨I,o,inf,hi,_,i,h0,rfl,imageIndisc hs e sub,k,hk,?_⟩
  rintro j hj ⟨a,ha⟩
  exact bad j hj ⟨⇑e.symm ∘ a,fun r => mapInstance e.symm (fun _ => rfl)
    (fun _ => e.symm_apply_apply _) φ (ha r)⟩

lemma monoND {C D : Set M} {a : α → M}
    (h : ¬ TypeDividesOver L κ A ((namedTheory L B).typeOf a))
    (ac : A ⊆ C) (db : D ⊆ B) :
    ¬ TypeDividesOver L κ C ((namedTheory L D).typeOf a) := by
  rintro ⟨k,φ,p,hp,div⟩
  let q := Set.inclusion db ∘ p
  exact h ⟨k,φ,q,(Relative.mem φ q).mpr ((Relative.mem φ p).mp hp),
    imageDiv div (FirstOrder.Language.Equiv.refl L M) (fun _ hx => ac hx)⟩

-- Concatenate the entries from 1 through k+1, retaining their exact range.
lemma block (hm : IsAmbient T M κ) (ha : #A < κ) {s : ℕ → Fin n → M}
    (hs : IsMorleySequence L κ A s) (k : ℕ) :
    ∃ (γ : Type) (_ : Finite γ) (a : γ → M),
      (∀ i : ℕ, 0 < i → i ≤ k+1 → range (s i) ⊆ range a) ∧
      (∀ x ∈ range a, ∃ i : ℕ, 0 < i ∧ i ≤ k+1 ∧ x ∈ range (s i)) ∧
      ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range (s 0))).typeOf a) := by
  induction k with
  | zero =>
    refine ⟨Fin n,inferInstance,s 1,fun i hi le => by rw [show i = 1 by omega],fun _ h => ⟨1,by decide,by decide,h⟩,?_⟩
    apply monoND (hs.2 1) (Subset.refl _)
    exact union_subset_union_right _ (subset_iUnion₂_of_subset 0 (by decide) (Subset.refl _))
  | succ k ih =>
    obtain ⟨γ,fin,a,cov,back,nd⟩ := ih
    let d := s (k+2)
    refine ⟨γ ⊕ Fin n,inferInstance,Sum.elim a d,?_,?_,?_⟩
    · intro i hi le x hx
      by_cases h : i = k+2
      · subst i
        obtain ⟨j,rfl⟩ := hx
        exact ⟨.inr j,rfl⟩
      obtain ⟨j,rfl⟩ := cov i hi (by omega) hx
      exact ⟨.inl j,rfl⟩
    · rintro _ ⟨j,rfl⟩
      cases j with
      | inl j =>
        obtain ⟨i,h,h',g⟩ := back _ (mem_range_self j)
        exact ⟨i,h,by omega,g⟩
      | inr j => exact ⟨k+2,by omega,by omega,mem_range_self j⟩
    · apply concatNondividing hm A _ subset_union_left (enlarge hm ha (small hm _) _)
        (small hm _) (small hm _) a d nd
      apply monoND (hs.2 (k+2)) subset_union_left
      rintro x ((hx|hx)|hx)
      · exact Or.inl hx
      · exact Or.inr (mem_iUnion₂.mpr ⟨0,by omega,hx⟩)
      · obtain ⟨i,_,le,g⟩ := back _ hx
        exact Or.inr (mem_iUnion₂.mpr ⟨i,by omega,g⟩)

-- Only finitely many tuple coordinates occur in a dividing formula.
lemma finiteND {a : α → M}
    (h : ∀ d : Finset α, ∃ (γ : Type) (b : γ → M),
      (∀ j ∈ d, a j ∈ range b) ∧
      ¬ TypeDividesOver L κ A ((namedTheory L B).typeOf b)) :
    ¬ TypeDividesOver L κ A ((namedTheory L B).typeOf a) := by
  classical
  rintro ⟨k,φ,p,hp,I,o,inf,hi,s,i,h0,he,hs,l,hl,bad⟩
  let d := φ.freeVarFinset.toLeft
  obtain ⟨γ,b,cov,nd⟩ := h d
  choose f hf using cov
  let g : φ.freeVarFinset → γ ⊕ Fin k
    | ⟨.inl j,hj⟩ => .inl (f j (by simpa [d] using hj))
    | ⟨.inr j,_⟩ => .inr j
  let ψ : L.Formula (γ ⊕ Fin k) := φ.restrictFreeVar g
  have eq (x : γ → M) (q : Fin k → M) :
      ψ.Realize (Sum.elim x q) ↔ φ.Realize (Sum.elim
        (fun j => if hj : j ∈ d then x (f j hj) else a j) q) := by
    apply BoundedFormula.realize_restrictFreeVar
    rintro ⟨j,hj⟩
    cases j <;> simp [g,d,hj]
  apply nd
  refine ⟨k,ψ,p,(Relative.mem ψ p).mpr ?_,I,o,inf,hi,s,i,h0,he,hs,l,hl,?_⟩
  · rw [eq,show (fun j => if hj : j ∈ d then b (f j hj) else a j) = a from by
      funext j; split <;> [apply hf;rfl] ]
    exact (Relative.mem φ p).mp hp
  · rintro j hj ⟨x,hx⟩
    exact bad j hj ⟨_,fun r => (eq x _).mp (hx r)⟩

-- Take an ultralimit of finite ordered samples together with their common witnesses.
lemma stretch {I : Type w} [LinearOrder I] (hm : IsAmbient T M κ)
    (ha : #A < κ) (hi : #I < κ) {s : ℕ → Fin n → M}
    (hs : IsIndiscernibleOver L A s) (φ : L.Formula (Fin m ⊕ Fin n))
    (sat : ∀ k : ℕ, 0 < k → ∃ j : Fin k → ℕ, Function.Injective j ∧
      ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))) :
    ∃ (r : I → Fin n → M) (a : Fin m → M),
      (∀ i, φ.Realize (Sum.elim a (r i))) ∧
      ∀ k (x : Fin k → I), StrictMono x →
        ∃ e : M ≃[L] M, (∀ t ∈ A, e t = t) ∧ ∀ j, ⇑e ∘ r (x j) = s j.val := by
  classical
  have step (d : Finset I) : ∃ (f : I → ℕ) (a : Fin m → M),
      StrictMonoOn f d ∧ ∀ i ∈ d, φ.Realize (Sum.elim a (s (f i))) := by
    obtain ⟨j,hj,a,h⟩ := sat (d.card+1) (by omega)
    let b := Finset.univ.image j
    have hb : b.card = d.card+1 := by
      simp [b,Finset.card_image_of_injective _ hj]
    let g := (d.orderIsoOfFin rfl).symm
    let f (i : I) := if hi : i ∈ d then b.orderEmbOfFin hb (g ⟨i,hi⟩).castSucc else 0
    refine ⟨f,a,?_,?_⟩
    · intro i hi l hl il
      simp only [f,show i ∈ d from hi,show l ∈ d from hl]
      exact (b.orderEmbOfFin hb).strictMono (Fin.castSucc_lt_castSucc_iff.mpr
        (g.strictMono (show (⟨i,hi⟩ : d) < ⟨l,hl⟩ from il)))
    · intro i hi
      have gi : f i ∈ b := by simp only [f,hi]; apply Finset.orderEmbOfFin_mem
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp gi
      rw [← hl]
      exact h l
  choose f a mono sat' using step
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let z (d : Finset I) := Sum.elim (a d) (Function.uncurry (s ∘ f d))
  obtain ⟨y,hy⟩ := limit hm ha (sumSmall hm (small hm _) (prodSmall hm hi (small hm _))) U z
  let r (i : I) (j : Fin n) := y (.inr (i,j))
  refine ⟨r,y ∘ Sum.inl,?_,?_⟩
  · intro i
    let p : Fin m ⊕ Fin n → A ⊕ (Fin m ⊕ I × Fin n) :=
      Sum.inr ∘ Sum.map id (Prod.mk i)
    have eq (v : Fin m ⊕ I × Fin n → M) :
        Sum.elim Subtype.val v ∘ p = Sum.elim (v ∘ Sum.inl) (fun j => v (.inr (i,j))) := by
      funext j
      cases j <;> rfl
    have g := hy (φ.relabel p)
    simp only [Formula.realize_relabel,eq] at g
    apply g.mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with d hd
    exact sat' d i (hd (Finset.mem_singleton_self i))
  · intro k x hx
    have h : (namedTheory L A).typeOf (subtuple r x) =
        (namedTheory L A).typeOf (subtuple s (Fin.val : Fin k → ℕ)) := by
      apply over.mpr
      intro ψ
      let p := Sum.map (id : A → A)
        (fun j : Fin k × Fin n => (Sum.inr (x j.1,j.2) : Fin m ⊕ I × Fin n))
      have eq (v : Fin m ⊕ I × Fin n → M) : Sum.elim Subtype.val v ∘ p =
          Sum.elim Subtype.val (fun j => v (.inr (x j.1,j.2))) := by
        funext j
        cases j <;> rfl
      have g := hy (ψ.relabel p)
      simp only [Formula.realize_relabel,eq] at g
      refine g.trans (Iff.trans (eventually_congr ?_) eventually_const)
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with d hd
      have hxd (j) : x j ∈ d := hd (Finset.mem_image_of_mem x (Finset.mem_univ j))
      have hmono : StrictMono (f d ∘ x) := fun i j h => mono d (hxd i) (hxd j) (hx h)
      exact over.mp (hs k _ _ hmono Fin.val_strictMono) ψ
    obtain ⟨e,fix,he⟩ := move hm ha (small hm _) h
    exact ⟨e,fix,fun j => funext fun l => congrFun he (j,l)⟩


lemma pullND {b c : Fin n → M} {a : α → M} (e : M ≃[L] M)
    (fix : ∀ t ∈ A, e t = t) (eq : ⇑e ∘ b = c)
    (nd : ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range c)).typeOf a)) :
    ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf (⇑e.symm ∘ a)) := by
  rintro ⟨k,φ,p,hp,div⟩
  have sub (x : ↥(A ∪ range b)) : e x.val ∈ A ∪ range c := by
    rcases x with ⟨x,h|⟨j,rfl⟩⟩
    · exact Or.inl (show e x ∈ A by rwa [fix x h])
    · exact Or.inr ⟨j,(congrFun eq j).symm⟩
  let q : Fin k → ↥(A ∪ range c) := fun j => ⟨_,sub (p j)⟩
  apply nd
  refine ⟨k,φ,q,(Relative.mem φ q).mpr ?_,imageDiv div e ?_⟩
  · exact mapInstance e (fun j => e.apply_symm_apply _) (fun j => rfl) φ
      ((Relative.mem φ p).mp hp)
  · intro x hx
    rwa [show e.symm x = x from e.injective ((e.apply_symm_apply x).trans (fix _ hx).symm)]

variable {I : Type w} [LinearOrder I] {s : ℕ → Fin n → M} {r : I → Fin n → M}

-- Move each finite selection, preceded by i, to an initial segment of s.
lemma tailND (hm : IsAmbient T M κ) (ha : #A < κ) (hs : IsMorleySequence L κ A s)
    (hr : ∀ k (x : Fin k → I), StrictMono x →
        ∃ e : M ≃[L] M, (∀ t ∈ A, e t = t) ∧ ∀ j, ⇑e ∘ r (x j) = s j.val)
    (i : I) :
    ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range (r i))).typeOf
      (fun j : (Ioi i) × Fin n => r j.1.val j.2)) := by
  classical
  apply finiteND
  intro d
  let b := d.image Prod.fst
  let y := b.orderEmbOfFin rfl
  let x : Fin (b.card+1) → I := Fin.cons i (fun j => (y j).val)
  have hx : StrictMono x := by
    intro j l h
    cases l using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ h)
    | succ l =>
      cases j using Fin.cases with
      | zero => simpa [x] using (show i < (y l).val from (y l).property)
      | succ j =>
        simp only [x,Fin.cons_succ]
        exact y.strictMono (Fin.succ_lt_succ_iff.mp h)
  obtain ⟨e,fix,he⟩ := hr _ x hx
  obtain ⟨γ,fin,a,cov,_,nd⟩ := block hm ha hs b.card
  refine ⟨γ,⇑e.symm ∘ a,?_,pullND e fix (by simpa [x] using he 0) nd⟩
  rintro ⟨j,l⟩ hj
  obtain ⟨u,hu⟩ : j ∈ range y := by
    unfold y
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem Prod.fst hj
  have eq : ⇑e ∘ r j.val = s u.succ.val := by simpa [x,hu] using he u.succ
  obtain ⟨v,hv⟩ := cov u.succ.val (by simp) (by omega) (mem_range_self l)
  refine ⟨v,?_⟩
  change e.symm (a v) = r j.val l
  rw [hv,← eq,Function.comp_apply,e.symm_apply_apply]

lemma before {c : Cardinal.{w}} (hc : Cardinal.IsRegular c) {J : Type w} (hj : #J < c)
    (f : J → c.ord.ToTypeᵒᵈ) : ∃ i, ∀ j, i < f j := by
  let g := (Ordinal.ToType.mk (o := c.ord)).symm
  let a (j : J) := (g (OrderDual.ofDual (f j))).val
  have h := Ordinal.iSup_add_one_lt_of_lt_cof (f := a)
    (show #J < c.ord.cof by rwa [hc.cof_ord]) (fun j => (g _).property)
  refine ⟨OrderDual.toDual (g.symm ⟨_,h⟩),fun j => ?_⟩
  change OrderDual.ofDual (f j) < g.symm _
  rw [← g.lt_iff_lt,g.apply_symm_apply]
  exact Ordinal.lt_iSup_add_one a j


end Kim
open Kim

theorem kimLemma {L : Language.{u,v}} {T : L.Theory} {M : Type (max u v)}
    [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}}
    (hm : IsAmbient T M κ) (hk : succ (tau L) < κ) (simple : SimpleTheory T)
    (A : Set M) (ha : #A < κ) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (s : ℕ → Fin n → M)
    (hs : IsMorleySequence L κ A s) (div : DividesOver L κ A φ (s 0)) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → ℕ, Function.Injective j →
      ¬ ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (s (j r))) := by
  classical
  by_contra! sat
  let c := succ (tau L)
  let I := c.ord.ToTypeᵒᵈ
  have hi : #I < κ := (mk_ord_toType c).trans_lt hk
  obtain ⟨r,a,real,hr⟩ := stretch hm ha hi hs.1 φ sat
  let B := A ∪ range (Function.uncurry r)
  have hb : #B < κ := enlarge hm ha (prodSmall hm hi (small hm _)) _
  obtain ⟨C,sub,hc,nd⟩ := simple M κ hm B hb m ((namedTheory L B).typeOf a)
  let J := C \ A
  have hj : #J < c := ((mk_le_mk_of_subset (sdiff_subset : J ⊆ C)).trans hc).trans_lt
    (lt_succ _)
  have rep (x : J) : ∃ p : I × Fin n, r p.1 p.2 = x.val :=
    (sub x.property.1).resolve_left x.property.2
  choose p hp using rep
  obtain ⟨i,lt⟩ := before (isRegular_succ (show ℵ₀ ≤ tau L from le_max_right _ _)) hj
    (fun j => (p j).1)
  let b := fun j : (Ioi i) × Fin n => r j.1.val j.2
  have cb : C ⊆ A ∪ range b := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    let j : J := ⟨x,hx,h⟩
    exact Or.inr ⟨(⟨_,lt j⟩,(p j).2),hp j⟩
  have ht : #(↥(Ioi i)) < κ := (mk_subtype_le _).trans_lt hi
  obtain ⟨e,fix,he⟩ := hr 1 _ (one i)
  have di : DividesOver L κ A φ (r i) := by
    have g := imageDiv (B := A) div e.symm (fun x hx => show e x ∈ A by rwa [fix _ hx])
    have eq : ⇑e.symm ∘ s 0 = r i := by
      rw [← show ⇑e ∘ r i = s 0 from he 0]
      funext j
      exact e.symm_apply_apply _
    rwa [eq] at g
  have persisted := dividesOver_union hm A ha (prodSmall hm ht (small hm _)) b φ
    (r i) di (tailND hm ha hs hr i)
  let q : Fin n → B := fun j => ⟨r i j,Or.inr ⟨(i,j),rfl⟩⟩
  exact monoND nd cb (Subset.refl B) ⟨n,φ,q,(Relative.mem φ q).mpr (real i),persisted⟩

end JointFoundations.FND03


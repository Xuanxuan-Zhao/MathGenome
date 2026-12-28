import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankTransport

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z i t w'
namespace JointFoundations.FND03
open BF
namespace RankTransport
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
  {R S : Set (M × N)} {n : ℕ} {X : Set (Fin n → M)} {Y : Set (Fin n → N)}
set_option linter.unusedSectionVars false

/-- Membership agrees on tuples in every elementary extension of the graph. -/
def Match (L : Language.{u,v}) [L.Structure M] [L.Structure N] (R : Set (M × N))
    (X : Set (Fin n → M)) (Y : Set (Fin n → N)) : Prop :=
  ∀ ⦃S : Set (M × N)⦄, Good L S → R ⊆ S →
    ∀ a b, (∀ j, (a j,b j) ∈ S) → (a ∈ X ↔ b ∈ Y)

lemma Match.flip (h : Match L R X Y) : Match L (Prod.swap ⁻¹' R) Y X := by
  intro S g s b a hab
  exact (h g.flip (fun p hp => s (show p.swap ∈ Prod.swap ⁻¹' R from hp)) a b hab).symm

lemma small (hk : ℵ₀ ≤ κ) (hr : R.Finite) : Below κ R := by
  let := hr.to_subtype
  unfold Below
  exact lt_of_lt_of_le (by simp)
    (lift_le.{max w z}.mpr hk)

lemma formulaMatch {A : Type i} (φ : L.Formula (A ⊕ Fin n))
    (a : A → M) (b : A → N) (hab : ∀ j, (a j,b j) ∈ R) :
    Match L R {x | φ.Realize (Sum.elim a x)} {y | φ.Realize (Sum.elim b y)} := by
  intro S g s x y h
  exact g.all (Sum.elim a x) (Sum.elim b y)
    (by rintro (j|j); exact s (hab j); exact h j) φ

lemma step (sat : IsSaturated L N κ) (g : Good L R) (f : R.Finite)
    (d : (univ : Set M).Definable L X) :
    ∃ S : Set (M × N), Good L S ∧ S.Finite ∧ R ⊆ S ∧
      ∃ Y : Set (Fin n → N), (univ : Set N).Definable L Y ∧ Match L S X Y := by
  classical
  obtain ⟨A,_,dA⟩ := definable_iff_finitely_definable.mp d
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp dA
  let e := Fintype.equivFin A
  obtain ⟨T,c,gt,rt,hc⟩ := g.many sat (fun j => (e.symm j).val) (small sat.1 f)
  let b : A → N := c ∘ e
  let P := range fun j : A => (j.val,b j)
  have sub : R ∪ P ⊆ T := by
    refine union_subset rt ?_
    rintro _ ⟨j,rfl⟩
    simpa [b] using hc (e j)
  refine ⟨R ∪ P, fun {_} x y h => gt x y (fun j => sub (h j)),
    f.union (finite_range _), subset_union_left,
    {y | φ.Realize (Sum.elim b y)}, ?_, formulaMatch φ Subtype.val b
      (fun j => Or.inr (mem_range_self j))⟩
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel (Sum.map (fun j => (⟨b j,mem_univ _⟩ : (univ : Set N))) id), ?_⟩
  ext y
  simp only [mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  apply congrArg φ.Realize
  funext j
  cases j <;> rfl

lemma witnesses (sat : IsSaturated L N κ) (g : Good L R) (f : R.Finite)
    (D : ℕ → Set (Fin n → M)) (d : ∀ j, (univ : Set M).Definable L (D j)) :
    ∃ (S : ℕ → Set (M × N)) (E : ℕ → Set (Fin n → N)), Monotone S ∧
      ∀ j, Good L (S j) ∧ (S j).Finite ∧ R ⊆ S j ∧
        (univ : Set N).Definable L (E j) ∧ Match L (S j) (D j) (E j) := by
  let G := {T : Set (M × N) // Good L T ∧ T.Finite}
  have next : ∀ j (T : G), ∃ U : G, T.val ⊆ U.val ∧
      ∃ E : Set (Fin n → N), (univ : Set N).Definable L E ∧ Match L U.val (D j) E := by
    intro j T
    obtain ⟨U,gu,fu,s,h⟩ := step sat T.property.1 T.property.2 (d j)
    exact ⟨⟨U,gu,fu⟩,s,h⟩
  choose F hF using next
  let T : ℕ → G := Nat.rec ⟨R,g,f⟩ F
  have mono : Monotone (fun j => (T j).val) :=
    monotone_nat_of_le_succ fun j => (hF j (T j)).1
  choose E hE using fun j => (hF j (T j)).2
  exact ⟨fun j => (T (j+1)).val,E,fun _ _ h => mono (Nat.succ_le_succ h),
    fun j => ⟨(T (j+1)).property.1,(T (j+1)).property.2,mono (Nat.zero_le (j+1)),hE j⟩⟩

lemma finiteFlip (f : R.Finite) : (Prod.swap ⁻¹' R).Finite :=
  f.preimage (Function.Injective.injOn (fun _ _ h => by simpa using congrArg Prod.swap h))

lemma backTuple (sat : IsSaturated L M κ) (g : Good L R) (f : R.Finite)
    (b : Fin n → N) : ∃ (S : Set (M × N)) (a : Fin n → M),
      Good L S ∧ R ⊆ S ∧ ∀ j, (a j,b j) ∈ S := by
  obtain ⟨T,a,h,s,p⟩ := g.flip.many sat b (small sat.1 (finiteFlip f))
  exact ⟨_,a,h.flip,fun q hq => s (show q.swap ∈ Prod.swap ⁻¹' R from hq),p⟩

lemma transfer {μ : Cardinal.{w'}} (sm : IsSaturated L M μ) (sn : IsSaturated L N κ)
    (α : Ordinal.{i}) (g : Good L R) (f : R.Finite) (h : Match L R X Y) :
    rankGEOver L univ X α → rankGEOver L univ Y α := by
  induction α using Ordinal.limitRecOn generalizing R X Y with
  | zero =>
    simp only [rankGEOver, Ordinal.limitRecOn_zero]
    rintro ⟨a,ha⟩
    obtain ⟨T,b,gt,s,p⟩ := g.many sn a (small sn.1 f)
    exact ⟨b,(h gt s a b p).mp ha⟩
  | add_one α ih =>
    simp only [rankGEOver, Ordinal.limitRecOn_add_one]
    rintro ⟨D,d,p⟩
    obtain ⟨S,E,mono,r⟩ := witnesses sn g f D (fun j => (d j).2.1)
    refine ⟨E, ?_, ?_⟩
    · intro j
      obtain ⟨gj,fj,sj,dj,hj⟩ := r j
      refine ⟨?_,dj,ih gj fj hj (d j).2.2⟩
      intro b hb
      obtain ⟨T,a,gt,s,q⟩ := backTuple sm gj fj b
      exact (h gt (sj.trans s) a b q).mp ((d j).1 ((hj gt s a b q).mpr hb))
    · intro j k hjk
      apply Set.disjoint_left.mpr
      intro b bj bk
      obtain ⟨gm,fm,_⟩ := r (max j k)
      obtain ⟨T,a,gt,s,q⟩ := backTuple sm gm fm b
      exact Set.disjoint_left.mp (p hjk)
        (((r j).2.2.2.2 gt ((mono (le_max_left j k)).trans s) a b q).mpr bj)
        (((r k).2.2.2.2 gt ((mono (le_max_right j k)).trans s) a b q).mpr bk)
  | limit α ha ih =>
    unfold rankGEOver
    rw [Ordinal.limitRecOn_limit _ _ _ _ ha, Ordinal.limitRecOn_limit _ _ _ _ ha]
    exact fun H β hb => ih β hb g f h (H β hb)

lemma traceMatch (e : M ↪ₑ[L] N) (d : (range e).Definable L Y) :
    ∃ R : Set (M × N), Good L R ∧ R.Finite ∧
      Match L R ((fun x : Fin n → M => e ∘ x) ⁻¹' Y) Y := by
  obtain ⟨A,s,dA⟩ := definable_iff_finitely_definable.mp d
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp dA
  have ex : ∀ j : A, ∃ m : M, e m = j.val := fun j => s j.property
  choose a ha using ex
  let R := range fun j : A => (a j,j.val)
  have g : Good L R := by
    intro m x y p ψ
    have eq : y = e ∘ x := by
      funext j
      have t : ∀ q ∈ R, q.2 = e q.1 := by
        rintro _ ⟨k,rfl⟩
        exact (ha k).symm
      exact t _ (p j)
    rw [eq]
    exact (e.map_formula ψ x).symm
  refine ⟨R,g,finite_range _,?_⟩
  have eq : (fun x : Fin n → M => e ∘ x) ⁻¹' {v | φ.Realize (Sum.elim Subtype.val v)} =
      {x | φ.Realize (Sum.elim a x)} := by
    ext x
    change φ.Realize (Sum.elim Subtype.val (e ∘ x)) ↔ φ.Realize (Sum.elim a x)
    rw [← e.map_formula φ (Sum.elim a x)]
    apply iff_of_eq
    apply congrArg φ.Realize
    funext j
    cases j with
    | inl k => exact (ha k).symm
    | inr k => rfl
  rw [eq]
  exact formulaMatch φ a Subtype.val (fun j => mem_range_self j)

end RankTransport
open RankTransport

theorem rankGEOver_trace {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
    (sm : IsSaturated L M (ℵ₀ : Cardinal.{0})) (sn : IsSaturated L N κ)
    (e : M ↪ₑ[L] N) {n : ℕ} (X : Set (Fin n → N)) (d : (range e).Definable L X)
    (α : Ordinal.{i}) : rankGEOver L univ X α ↔
      rankGEOver L univ ((fun x : Fin n → M => e ∘ x) ⁻¹' X) α := by
  obtain ⟨R,g,f,h⟩ := traceMatch e d
  exact ⟨transfer sn sm α g.flip (finiteFlip f) h.flip, transfer sm sn α g f h⟩

end JointFoundations.FND03

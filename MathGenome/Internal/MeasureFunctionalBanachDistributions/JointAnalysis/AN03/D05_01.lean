import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_01

open Filter
namespace JointAnalysis.Loeb
universe u v

noncomputable def freeUltrafilter : {V : Ultrafilter ℕ // IsFree V} :=
  ⟨hyperfilter ℕ, hyperfilter_le_cofinite⟩

theorem freeExists : ∃ V : Ultrafilter ℕ, IsFree V := by
  exact ⟨freeUltrafilter.val, freeUltrafilter.property⟩

theorem finiteSmall : ∀ (V : Ultrafilter ℕ), IsFree V →
  ∀ A : Set ℕ, A.Finite → A ∉ V := by
  intro V h A hA
  exact Ultrafilter.compl_mem_iff_notMem.mp (h hA.compl_mem_cofinite)

theorem finiteIntersection : ∀ (V : Ultrafilter ℕ) (ι : Type u) [Finite ι]
  (p : ι → ℕ → Prop), (∀ j, Large V (p j)) → Large V (fun i => ∀ j, p j i) := by
  intro V ι _ p h
  exact (eventually_all (l := (V : Filter ℕ)) (p := p)).2 h

theorem mkEq : ∀ (V : Ultrafilter ℕ) (X : Type u) (x y : ℕ → X),
  starMk V x = starMk V y ↔ Large V (fun i => x i = y i) := by
  intro V X x y
  exact Germ.coe_eq

theorem representative : ∀ (V : Ultrafilter ℕ) (X : Type u) (x : Star V X),
  ∃ y : ℕ → X, starMk V y = x := by
  intro V X x
  exact Germ.inductionOn x (fun y => ⟨y, rfl⟩)

theorem diagonal : ∀ (V : Ultrafilter ℕ) (X : Type u),
  Function.Injective (standard V (S := X)) ∧
    ∀ x : X, standard V x = starMk V (fun _ => x) := by
  intro V X
  exact ⟨fun _ _ h => Germ.const_inj.mp h, fun _ => rfl⟩

theorem membership : ∀ (V : Ultrafilter ℕ) (X : Type u) (x : ℕ → X) (A : ℕ → Set X),
  starMk V x ∈ realize (starMk V A) ↔ Large V (fun i => x i ∈ A i) := by
  intros
  exact Iff.rfl

theorem familyMembership : ∀ (V : Ultrafilter ℕ) (X : Type u)
  (A : ℕ → Set X) (F : ℕ → Set (Set X)),
  starMk V A ∈ realize (starMk V F : InternalFamily V X) ↔ Large V (fun i => A i ∈ F i) := by
  intro V X A F
  exact membership V (Set X) A F

theorem application : ∀ (V : Ultrafilter ℕ) (X : Type u) (Y : Type v)
  (f : ℕ → X → Y) (x : ℕ → X), evalFun (starMk V f) (starMk V x) =
    starMk V (fun i => f i (x i)) := by
  intros
  rfl

theorem relation : ∀ (V : Ultrafilter ℕ) (X : Type u) (Y : Type v)
  (r : ℕ → X → Y → Prop) (x : ℕ → X) (y : ℕ → Y),
  evalRel (starMk V r) (starMk V x) (starMk V y) ↔ Large V (fun i => r i (x i) (y i)) := by
  intros
  exact Iff.rfl

theorem inclusion : ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X] (A B : ℕ → Set X),
  realize (starMk V A) ⊆ realize (starMk V B) ↔ Large V (fun i => A i ⊆ B i) := by
  classical
  intro V X _ A B
  change _ ↔ ∀ᶠ i in (V : Filter ℕ), A i ⊆ B i
  constructor
  · intro h
    by_contra bad
    have fail : ∀ᶠ i in (V : Filter ℕ), ¬ A i ⊆ B i :=
      Ultrafilter.eventually_not.mpr bad
    have pick : ∀ i, ∃ x : X, (¬ A i ⊆ B i) → x ∈ A i ∧ x ∉ B i := by
      intro i
      by_cases hi : A i ⊆ B i
      · exact ⟨Classical.arbitrary X, fun hn => (hn hi).elim⟩
      obtain ⟨x, hx⟩ := Set.not_subset.mp hi
      exact ⟨x, fun _ => hx⟩
    choose x hx using pick
    have ha : starMk V x ∈ realize (starMk V A) :=
      fail.mono fun i hi => (hx i hi).1
    have hb : ∀ᶠ i in (V : Filter ℕ), x i ∈ B i := h ha
    obtain ⟨i, hi, hi'⟩ := (fail.and hb).exists
    exact (hx i hi).2 hi'
  · intro h z
    obtain ⟨x, rfl⟩ := representative V X z
    change (∀ᶠ i in (V : Filter ℕ), x i ∈ A i) → ∀ᶠ i in (V : Filter ℕ), x i ∈ B i
    exact fun hx => (h.and hx).mono fun _ hi => hi.1 hi.2

theorem setEquality : ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X] (A B : ℕ → Set X),
  realize (starMk V A) = realize (starMk V B) ↔ Large V (fun i => A i = B i) := by
  intro V X _ A B
  constructor
  · intro h
    have ab : ∀ᶠ i in (V : Filter ℕ), A i ⊆ B i := (inclusion V X A B).mp h.subset
    have ba : ∀ᶠ i in (V : Filter ℕ), B i ⊆ A i := (inclusion V X B A).mp h.symm.subset
    exact (ab.and ba).mono fun _ hi => Set.Subset.antisymm hi.1 hi.2
  · intro h
    exact congrArg realize ((mkEq V (Set X) A B).mpr h)

theorem codeInjective : ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X],
  Function.Injective (realize (U := V) (S := X)) := by
  intro V X _ a b
  obtain ⟨A, rfl⟩ := representative V (Set X) a
  obtain ⟨B, rfl⟩ := representative V (Set X) b
  exact fun h => (mkEq V (Set X) A B).mpr ((setEquality V X A B).mp h)

theorem arithmetic : ∀ (V : Ultrafilter ℕ) (X : Type u) [Add X] [Mul X] [Sub X]
  [Div X] [Preorder X] (x y : ℕ → X),
  starMk V x + starMk V y = starMk V (fun i => x i + y i) ∧
  starMk V x * starMk V y = starMk V (fun i => x i * y i) ∧
  starMk V x - starMk V y = starMk V (fun i => x i - y i) ∧
  starMk V x / starMk V y = starMk V (fun i => x i / y i) ∧
  (starMk V x ≤ starMk V y ↔ Large V (fun i => x i ≤ y i)) ∧
  (starMk V x < starMk V y ↔ Large V (fun i => x i < y i)) := by
  intro V X _ _ _ _ _ x y
  exact ⟨rfl, rfl, rfl, rfl, Iff.rfl, Germ.coe_lt⟩

end JointAnalysis.Loeb

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FiniteDioph

namespace PC2D1.FND05

variable {α β : Type}

private theorem support {f : (α ⊕ β → ℕ) → ℤ} (h : IsPoly f) :
    ∃ s : Finset β, ∀ (x : α → ℕ) (y z : β → ℕ), (∀ i ∈ s, y i = z i) →
      f (Sum.elim x y) = f (Sum.elim x z) := by
  classical
  induction h with
  | proj i =>
    cases i with
    | inl i => exact ⟨∅, fun _ _ _ _ => rfl⟩
    | inr i => exact ⟨{i}, fun _ _ _ e => congrArg Int.ofNat (e i (by simp))⟩
  | const n => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | sub _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun x y z e => ?_⟩
    have a := hs x y z fun i hi => e i (Finset.mem_union_left _ hi)
    have b := ht x y z fun i hi => e i (Finset.mem_union_right _ hi)
    simp only [a, b]

private theorem compileExpr {f : (α → ℕ) → ℤ} (h : IsPoly f)
    (r : α → Option β) :
    ∃ p : ZExpr β, ∀ x : β → ℕ, p.eval (fun i => Int.ofNat (x i)) =
      f (fun i => Option.elim' 0 x (r i)) := by
  induction h with
  | proj i =>
    cases e : r i with
    | none => exact ⟨.const 0, fun x => by simp [e, ZExpr.eval, Option.elim']⟩
    | some j => exact ⟨.var j, fun x => by simp [e, ZExpr.eval, Option.elim']⟩
  | const n => exact ⟨.const n, fun _ => rfl⟩
  | sub _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨.sub p q, fun x => congrArg₂ (· - ·) (hp x) (hq x)⟩
  | mul _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨.mul p q, fun x => congrArg₂ (· * ·) (hp x) (hq x)⟩

private theorem polyEval (p : ZExpr α) :
    IsPoly (fun x : α → ℕ => p.eval fun i => Int.ofNat (x i)) := by
  induction p with
  | var i => exact IsPoly.proj i
  | const z => exact IsPoly.const z
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

variable [Finite α]

theorem finiteDioph_iff {S : Set (α → ℕ)} : FiniteDioph S ↔ Dioph S := by
  classical
  constructor
  · rintro ⟨m, p, hp⟩
    exact ⟨Fin m, ⟨_, polyEval p⟩, hp⟩
  rintro ⟨β, ⟨f, hf⟩, he⟩
  obtain ⟨s, hs⟩ := support hf
  let e := Fintype.equivFin ↥s
  let r : α ⊕ β → Option (α ⊕ Fin (Fintype.card ↥s)) :=
    Sum.elim (fun i => some (.inl i))
      (fun i => if h : i ∈ s then some (.inr (e ⟨i,h⟩)) else none)
  obtain ⟨p, hp⟩ := compileExpr hf r
  refine ⟨_, p, fun x => (he x).trans ?_⟩
  let extend := fun (y : Fin (Fintype.card ↥s) → ℕ) (i : β) =>
    if h : i ∈ s then y (e ⟨i,h⟩) else 0
  have eval (y : Fin (Fintype.card ↥s) → ℕ) :
      p.eval (fun i => Int.ofNat (Sum.elim x y i)) = f (Sum.elim x (extend y)) := by
    rw [hp (Sum.elim x y)]
    apply congrArg f
    funext i
    cases i with
    | inl => rfl
    | inr i => by_cases h : i ∈ s <;> simp [r, extend, h, Option.elim']
  constructor
  · rintro ⟨z, hz⟩
    let y := fun j => z (e.symm j).val
    refine ⟨y, (eval y).trans ((hs x (extend y) z ?_).trans hz)⟩
    intro i hi
    simp [extend, hi, y]
  · rintro ⟨y, hy⟩
    exact ⟨extend y, (eval y).symm.trans hy⟩

theorem finiteGraph_iff {f : (α → ℕ) → ℕ} : FiniteGraph f ↔ Dioph.DiophFn f :=
  finiteDioph_iff

theorem finiteInter {α ι : Type} [Finite α] [Finite ι] (S : ι → Set (α → ℕ))
    (h : ∀ i, FiniteDioph (S i)) : FiniteDioph {x | ∀ i, x ∈ S i} := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : Dioph {x | ∀ i ∈ s, x ∈ S i} := by
    induction s using Finset.induction_on with
    | empty => exact Dioph.of_no_dummies _ 0 fun x => by simp
    | @insert i s _ ih =>
      exact ((finiteDioph_iff.mp (h i)).inter ih).ext fun x => by simp
  exact finiteDioph_iff.mpr ((aux Finset.univ).ext fun x => by simp)

theorem finiteUnion {α ι : Type} [Finite α] [Finite ι] (S : ι → Set (α → ℕ))
    (h : ∀ i, FiniteDioph (S i)) : FiniteDioph {x | ∃ i, x ∈ S i} := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : Dioph {x | ∃ i ∈ s, x ∈ S i} := by
    induction s using Finset.induction_on with
    | empty => exact Dioph.of_no_dummies _ 1 fun x => by simp
    | @insert i s _ ih =>
      exact ((finiteDioph_iff.mp (h i)).union ih).ext fun x => by simp
  exact finiteDioph_iff.mpr ((aux Finset.univ).ext fun x => by simp)


theorem eliminate {α β : Type} [Finite α] [Finite β] {S : Set (α ⊕ β → ℕ)} (h : FiniteDioph S) :
    FiniteDioph {x | ∃ y, Sum.elim x y ∈ S} :=
  finiteDioph_iff.mpr (Dioph.ex_dioph (finiteDioph_iff.mp h))

theorem substitute {α β : Type} [Finite α] [Finite β] {S : Set (β → ℕ)} (f : β → (α → ℕ) → ℕ)
    (h : FiniteDioph S) (hf : ∀ i, FiniteGraph (f i)) :
    FiniteDioph {x | (fun i => f i x) ∈ S} := by
  let G := fun i : β => {v : α ⊕ β → ℕ | f i (v ∘ Sum.inl) = v (.inr i)}
  have hg (i : β) : FiniteDioph (G i) :=
    finiteDioph_iff.mpr (Dioph.reindex_dioph (α ⊕ β)
      (Option.elim' (.inr i) Sum.inl) (finiteGraph_iff.mp (hf i)))
  have d := (finiteDioph_iff.mp (finiteInter G hg)).inter
    (Dioph.reindex_dioph (α ⊕ β) Sum.inr (finiteDioph_iff.mp h))
  apply finiteDioph_iff.mpr
  apply (Dioph.ex_dioph d).ext
  intro x
  change (∃ y : β → ℕ, (∀ i, f i x = y i) ∧ y ∈ S) ↔ (fun i => f i x) ∈ S
  constructor
  · rintro ⟨y, e, hy⟩
    exact (show (fun i => f i x) = y from funext e).symm ▸ hy
  · exact fun hx => ⟨_, fun _ => rfl, hx⟩

variable {f g : (α → ℕ) → ℕ}

theorem comparisons (hf : FiniteGraph f) (hg : FiniteGraph g) :
    FiniteDioph {x | f x ≤ g x} ∧ FiniteDioph {x | f x < g x} := by
  have a := finiteGraph_iff.mp hf
  have b := finiteGraph_iff.mp hg
  exact ⟨finiteDioph_iff.mpr (Dioph.le_dioph a b),
    finiteDioph_iff.mpr (Dioph.lt_dioph a b)⟩

theorem divMod (hf : FiniteGraph f) (hg : FiniteGraph g) :
    FiniteGraph (fun x => f x / g x) ∧ FiniteGraph (fun x => f x % g x) := by
  have a := finiteGraph_iff.mp hf
  have b := finiteGraph_iff.mp hg
  exact ⟨finiteGraph_iff.mpr (Dioph.div_dioph a b),
    finiteGraph_iff.mpr (Dioph.mod_dioph a b)⟩

theorem powerGraph (i j : α) : FiniteGraph (fun x => x i ^ x j) :=
  finiteGraph_iff.mpr (Dioph.pow_dioph (Dioph.proj_dioph i) (Dioph.proj_dioph j))

theorem zeroPowerZero : (0 : ℕ) ^ (0 : ℕ) = 1 := pow_zero _

end PC2D1.FND05

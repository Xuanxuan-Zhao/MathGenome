import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ColumnConstraints
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_10

namespace PC2D1.FND05.ColumnConstraints
open Register Dioph

variable {α : Type} [Finite α] {f g h : (α → ℕ) → ℕ}

private theorem band (a : DiophFn f) (b : DiophFn g) :
    DiophFn (fun x => f x &&& g x) :=
  finiteGraph_iff.mp (bitAndGraph (finiteGraph_iff.mpr a) (finiteGraph_iff.mpr b))

private theorem incl (a : DiophFn f) (b : DiophFn g) :
    Dioph {x | BitIncluded (f x) (g x)} :=
  finiteDioph_iff.mp (bitIncludedDioph (finiteGraph_iff.mpr a) (finiteGraph_iff.mpr b))

private theorem every {ι : Type} [Finite ι] {P : ι → (α → ℕ) → Prop}
    (a : ∀ i, Dioph {x | P i x}) : Dioph {x | ∀ i, P i x} :=
  finiteDioph_iff.mp (finiteInter P fun i => finiteDioph_iff.mpr (a i))

private theorem anyOf {ι : Type} [Finite ι] {P : ι → (α → ℕ) → Prop}
    (a : ∀ i, Dioph {x | P i x}) : Dioph {x | ∃ i, P i x} :=
  finiteDioph_iff.mp (finiteUnion P fun i => finiteDioph_iff.mpr (a i))

private theorem total {ι : Type} [Fintype ι] {F : ι → (α → ℕ) → ℕ}
    (a : ∀ i, DiophFn (F i)) : DiophFn (fun x => ∑ i, F i x) := by
  classical
  suffices ∀ s : Finset ι, DiophFn (fun x => ∑ i ∈ s, F i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [Function.const_def] using (const_dioph (α := α) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_dioph (a i) ih

private theorem checkEffect (a : Effect) (s : DiophFn f) (u : DiophFn g) (v : DiophFn h) :
    Dioph {x | test a (f x) (g x) (h x)} := by
  cases a with
  | keep => exact eq_dioph u v
  | add => exact eq_dioph v (add_dioph u s)
  | sub => exact eq_dioph u (add_dioph v s)
  | zero => exact (eq_dioph u (const_dioph 0)).inter (eq_dioph v (const_dioph 0))

theorem polynomial (p : Program) (R : Finset ℕ) (entry : ℕ) (_ : Covers p R) :
    FiniteDioph {x | constraints p R entry x} := by
  have c := @const_dioph (Coord p R)
  have pr := @proj_dioph (Coord p R)
  have b := pr (.inl 0)
  have t := pr (.inl 1)
  have P := pr (.inl 2)
  have I (r : ↥R) := pr (.inr (.inl r))
  have F (r : ↥R) := pr (.inr (.inr (.inl r)))
  have X (r : ↥R) := pr (.inr (.inr (.inr (.inl r))))
  have S (e : Edge p) := pr (.inr (.inr (.inr (.inr e))))
  have B := pow_dioph (c 2) b
  have T := pow_dioph B t
  have U := div_dioph (sub_dioph T (c 1)) (sub_dioph B (c 1))
  have M := mul_dioph (sub_dioph (div_dioph B (c 2)) (c 1)) (add_dioph U T)
  have W (e : Edge p) := mul_dioph (sub_dioph B (c 1)) (S e)
  apply finiteDioph_iff.mpr
  exact (le_dioph (c 2) b).inter <|
    (lt_dioph (c (2 * p.length)) B).inter <|
    (incl P M).inter <|
    (eq_dioph (mod_dioph P B) (c (label p entry))).inter <|
    (anyOf fun i : {i : Fin p.length // p[i.val]? = some .halt} =>
      eq_dioph (div_dioph P T) (c i.val.val)).inter <|
    (every fun r : ↥R => (incl (X r) M).inter <|
      (eq_dioph (mod_dioph (X r) B) (I r)).inter (eq_dioph (div_dioph (X r) T) (F r))).inter <|
    (every fun e : Edge p => incl (S e) U).inter <|
    (every fun d : {d : Edge p × Edge p // d.1 ≠ d.2} =>
      eq_dioph (band (S d.val.1) (S d.val.2)) (c 0)).inter <|
    (eq_dioph (total S) U).inter <|
    every fun e : Edge p =>
      (eq_dioph (band (mod_dioph P T) (W e)) (mul_dioph (c (src e)) (S e))).inter <|
      (eq_dioph (band (div_dioph P B) (W e)) (mul_dioph (c (dst e)) (S e))).inter <|
      every fun r : ↥R => checkEffect (effect e r.val) (S e)
        (band (mod_dioph (X r) T) (W e)) (band (div_dioph (X r) B) (W e))

end PC2D1.FND05.ColumnConstraints

import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open scoped BigOperators LocalUniformity.BchPolynomialSpec
open LocalUniformity.WordSpec LocalUniformity.BchSpec
open LieAlgebrasAndRepresentations

namespace LocalUniformity.Word

noncomputable section

universe u v
variable {N : NilpotentLieGroup.{u,v}} {k : ℕ}

noncomputable def taylorWord_conditional.{a,b} : WordSpec.taylorWordType.{a,b} :=
  @WordSpec.taylorWord.{a,b}

private def monomial (d : ℕ) (x : N.Algebra) : ℝ → N.Algebra := fun t => t ^ d • x

private def generators (L : LieFiltration N k) (j : ℕ) : Set (ℝ → N.Algebra) :=
  {f | ∃ d : ℕ, ∃ x ∈ L.layer (d + j), f = monomial d x}

private def space (L : LieFiltration N k) (j : ℕ) : Submodule ℝ (ℝ → N.Algebra) :=
  Submodule.span ℝ (generators L j)

private theorem monomial_mem (L : LieFiltration N k) {d j : ℕ} {x : N.Algebra}
    (hx : x ∈ L.layer (d + j)) : monomial d x ∈ space L j :=
  Submodule.subset_span ⟨d, x, hx, rfl⟩

private theorem space_mono (L : LieFiltration N k) {i j : ℕ} (h : i ≤ j) :
    space L j ≤ space L i := by
  apply Submodule.span_mono
  rintro f ⟨d, x, hx, rfl⟩
  exact ⟨d, x, L.decreasing (Nat.add_le_add_left h d) hx, rfl⟩

private theorem space_bracket (L : LieFiltration N k) {i j : ℕ} {X Y : ℝ → N.Algebra}
    (hX : X ∈ space L i) (hY : Y ∈ space L j) :
    (fun t => ⁅X t, Y t⁆) ∈ space L (i + j) := by
  refine Submodule.span_induction₂
    (p := fun X Y _ _ => (fun t => ⁅X t, Y t⁆) ∈ space L (i + j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hX hY
  · rintro _ _ ⟨d, x, hx, rfl⟩ ⟨e, y, hy, rfl⟩
    have he : (fun t => ⁅monomial d x t, monomial e y t⁆) =
        monomial (d + e) ⁅x,y⁆ := by
      funext t
      simp only [monomial, lie_smul, smul_lie, pow_add, mul_smul]
      exact smul_comm _ _ _
    rw [he]
    apply monomial_mem
    rw [show d + e + (i + j) = d + i + (e + j) by omega]
    exact L.bracket_mem _ _ hx hy
  · intro Y _
    simp only [Pi.zero_apply, zero_lie]
    change (0 : ℝ → N.Algebra) ∈ _
    exact (space L (i + j)).zero_mem
  · intro X _
    simp only [Pi.zero_apply, lie_zero]
    change (0 : ℝ → N.Algebra) ∈ _
    exact (space L (i + j)).zero_mem
  · intro X Y Z _ _ _ hx hy
    simp only [Pi.add_apply, add_lie]
    change ((fun t => ⁅X t, Z t⁆) + (fun t => ⁅Y t, Z t⁆)) ∈ _
    exact (space L (i + j)).add_mem hx hy
  · intro X Y Z _ _ _ hy hz
    simp only [Pi.add_apply, lie_add]
    change ((fun t => ⁅X t, Y t⁆) + (fun t => ⁅X t, Z t⁆)) ∈ _
    exact (space L (i + j)).add_mem hy hz
  · intro a X Y _ _ h
    simp only [Pi.smul_apply, smul_lie]
    change (a • (fun t => ⁅X t, Y t⁆)) ∈ _
    exact (space L (i + j)).smul_mem a h
  · intro a X Y _ _ h
    simp only [Pi.smul_apply, lie_smul]
    change (a • (fun t => ⁅X t, Y t⁆)) ∈ _
    exact (space L (i + j)).smul_mem a h

private theorem mem_space_iff (L : LieFiltration N k) (j : ℕ) (X : ℝ → N.Algebra) :
    X ∈ space L j ↔ ∃ c : Fin (k + 1) → N.Algebra,
      (∀ d : Fin (k + 1), c d ∈ L.layer ((d : ℕ) + j)) ∧
      ∀ t, X t = ∑ d : Fin (k + 1), t ^ (d : ℕ) • c d := by
  classical
  constructor
  · intro h
    change X ∈ Submodule.span ℝ (generators L j) at h
    induction h using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨d,x,hx,rfl⟩ := hX
      by_cases hd : d < k + 1
      · let a : Fin (k + 1) := ⟨d, hd⟩
        refine ⟨fun e => if e = a then x else 0, ?_, ?_⟩
        · intro e
          by_cases h : e = a
          · subst e
            simpa [a] using hx
          · simp [h]
        · intro t
          simp [monomial, Finset.sum_ite_eq', a, smul_ite]
      · rw [L.trivial _ (by omega), LieSubalgebra.mem_bot] at hx
        subst x
        exact ⟨fun _ => 0, fun _ => LieSubalgebra.zero_mem _, by simp [monomial]⟩
    | zero => exact ⟨fun _ => 0, fun _ => LieSubalgebra.zero_mem _, by simp⟩
    | add X Y _ _ hX hY =>
      obtain ⟨c,hc,hX⟩ := hX
      obtain ⟨e,he,hY⟩ := hY
      exact ⟨fun d => c d + e d, fun d => (L.layer _).add_mem (hc d) (he d),
        by simp [hX, hY, smul_add, Finset.sum_add_distrib]⟩
    | smul a X _ hX =>
      obtain ⟨c,hc,hX⟩ := hX
      refine ⟨fun d => a • c d, fun d => (L.layer _).smul_mem a (hc d), fun t => ?_⟩
      simp only [Pi.smul_apply, hX, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ => smul_comm a (t ^ (d : ℕ)) (c d)
  · rintro ⟨c,hc,hX⟩
    have he : X = ∑ d : Fin (k + 1), monomial (d : ℕ) (c d) := by
      ext t
      simpa [monomial] using hX t
    rw [he]
    exact Submodule.sum_mem _ fun d _ => monomial_mem L (hc d)

private theorem shifted_iff {F : FilteredLieGroup N k} {L : LieFiltration N k}
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) (g : ℝ → N.G) :
    Shifted F j g ↔ ∃ X ∈ space L j, ∀ t, g t = N.exp (X t) := by
  constructor
  · rintro ⟨c,hc,hg⟩
    refine ⟨fun t => ∑ d : Fin (k + 1), t ^ (d : ℕ) • c d,
      (mem_space_iff L j _).2 ⟨c, ?_, fun _ => rfl⟩, hg⟩
    intro d
    change c d ∈ (L.layer _ : Set N.Algebra)
    rw [hL]
    exact hc d
  · rintro ⟨X,hX,hg⟩
    obtain ⟨c,hc,he⟩ := (mem_space_iff L j X).1 hX
    exact ⟨c, fun d => by rw [← hL]; exact hc d, fun t => by rw [hg, he]⟩

private theorem adapted_iff (F : FilteredLieGroup N k) (g : ℝ → N.G) :
    F.IsAdapted g ↔ Shifted F 0 g := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.coefficient, by simpa using p.mem_layer, fun _ => rfl⟩
  · rintro ⟨c,hc,hg⟩
    exact ⟨⟨c, by simpa using hc⟩, (funext hg).symm⟩

private theorem lowerCentral_trivial (L : LieFiltration N k) :
    N.lowerCentral (k + 1) = ⊥ := by
  let I (j : ℕ) : LieIdeal ℝ N.Algebra :=
    { (L.layer j).toSubmodule with
      lie_mem := fun {x y} hy => by
        have hx : x ∈ L.layer 0 := L.layer_zero.symm ▸ LieSubalgebra.mem_top x
        simpa using L.bracket_mem 0 j hx hy }
  have h (j : ℕ) : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra j ≤ I (j + 1) := by
    induction j with
    | zero =>
      intro x _
      change x ∈ L.layer (0 + 1)
      rw [Nat.zero_add, L.layer_one]
      exact LieSubalgebra.mem_top x
    | succ j ih =>
      rw [LieModule.lowerCentralSeries_succ]
      apply (LieSubmodule.lie_le_iff _ _ _).mpr
      intro x _ y hy
      change ⁅x,y⁆ ∈ L.layer (j + 1 + 1)
      have hx : x ∈ L.layer 1 := L.layer_one.symm ▸ LieSubalgebra.mem_top x
      simpa [Nat.add_comm 1 (j + 1)] using L.bracket_mem 1 (j + 1) hx (ih hy)
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : x ∈ L.layer (k + 1) := h k (by simpa [NilpotentLieGroup.lowerCentral] using hx)
  rw [L.trivial _ (by omega), LieSubalgebra.mem_bot] at hx'
  simp [hx']

private theorem exp_zero (hp : integerPowerStatement.{u,v}) (N : NilpotentLieGroup.{u,v}) :
    N.exp 0 = 1 := by
  simpa [NilpotentLieGroup.realPower] using hp N 1 0

private theorem exp_neg (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) (x : N.Algebra) :
    N.exp (-x) = (N.exp x)⁻¹ := by
  simpa [NilpotentLieGroup.realPower, (hd N).1 x] using hp N (N.exp x) (-1)

private theorem affine_monomial_mem (L : LieFiltration N k) (a b : ℝ)
    {d j : ℕ} {x : N.Algebra} (hx : x ∈ L.layer (d + j)) :
    (fun t => monomial d x (a * t + b)) ∈ space L j := by
  let f (e : ℕ) : ℝ → N.Algebra :=
    monomial e ((a ^ e * b ^ (d - e) * (d.choose e : ℝ)) • x)
  have he : (fun t => monomial d x (a * t + b)) = ∑ e ∈ Finset.range (d + 1), f e := by
    ext t
    simp only [monomial, Finset.sum_apply, f]
    rw [add_pow, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_smul, mul_pow]
    congr 1
    ring
  rw [he]
  apply Submodule.sum_mem
  intro e he
  have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  exact monomial_mem L ((L.layer _).smul_mem _ (L.decreasing (Nat.add_le_add_right hed j) hx))

private theorem affine_space (L : LieFiltration N k) (a b : ℝ)
    {j : ℕ} {X : ℝ → N.Algebra} (h : X ∈ space L j) :
    (fun t => X (a * t + b)) ∈ space L j := by
  change X ∈ Submodule.span ℝ (generators L j) at h
  induction h using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨d,x,hx,rfl⟩ := hX
    exact affine_monomial_mem L a b hx
  | zero =>
    change (0 : ℝ → N.Algebra) ∈ _
    exact (space L j).zero_mem
  | add X Y _ _ hX hY =>
    change ((fun t => X (a * t + b)) + (fun t => Y (a * t + b))) ∈ _
    exact (space L j).add_mem hX hY
  | smul c X _ hX =>
    change (c • (fun t => X (a * t + b))) ∈ _
    exact (space L j).smul_mem c hX

private theorem translate_sub_monomial (L : LieFiltration N k) (b : ℝ)
    {d j : ℕ} {x : N.Algebra} (hx : x ∈ L.layer (d + j)) :
    (fun t => monomial d x (t + b) - monomial d x t) ∈ space L (j + 1) := by
  let f (e : ℕ) : ℝ → N.Algebra := monomial e ((b ^ (d - e) * (d.choose e : ℝ)) • x)
  have he : (fun t => monomial d x (t + b) - monomial d x t) = ∑ e ∈ Finset.range d, f e := by
    ext t
    simp only [monomial, Finset.sum_apply, f]
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, mul_one, add_smul, add_sub_cancel_right, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, mul_assoc]
  rw [he]
  apply Submodule.sum_mem
  intro e he
  have hed := Finset.mem_range.mp he
  exact monomial_mem L ((L.layer _).smul_mem _ (L.decreasing (by omega) hx))

private theorem translate_sub_space (L : LieFiltration N k) (b : ℝ)
    {j : ℕ} {X : ℝ → N.Algebra} (h : X ∈ space L j) :
    (fun t => X (t + b) - X t) ∈ space L (j + 1) := by
  change X ∈ Submodule.span ℝ (generators L j) at h
  induction h using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨d,x,hx,rfl⟩ := hX
    exact translate_sub_monomial L b hx
  | zero =>
    have he : (fun t : ℝ => (0 : N.Algebra) - 0) = (0 : ℝ → N.Algebra) := by ext; simp
    change (fun t : ℝ => (0 : N.Algebra) - 0) ∈ _
    rw [he]
    exact (space L (j + 1)).zero_mem
  | add X Y _ _ hX hY =>
    have he : (fun t => (X + Y) (t + b) - (X + Y) t) =
        (fun t => X (t + b) - X t) + (fun t => Y (t + b) - Y t) := by
      ext t
      simp only [Pi.add_apply]
      abel
    rw [he]
    exact (space L (j + 1)).add_mem hX hY
  | smul c X _ hX =>
    have he : (fun t => (c • X) (t + b) - (c • X) t) =
        c • (fun t => X (t + b) - X t) := by ext; simp [smul_sub]
    rw [he]
    exact (space L (j + 1)).smul_mem c hX

theorem affine_conditional (hl : logarithmFiltrationStatement.{u,v}) : affineStatement.{u,v} := by
  intro N k F a b g hg
  obtain ⟨L,hL⟩ := hl N k F
  let he := shifted_iff (fun i => (hL i).1) 0
  obtain ⟨X,hX,hg⟩ := (he g).1 ((adapted_iff F g).1 hg)
  apply (adapted_iff F _).2
  exact (he _).2 ⟨_, affine_space L a b hX, fun t => hg (a * t + b)⟩

private theorem law_application (hlaw : coordinateLawStatement.{u,v})
    (hd : diffeomorphismStatement.{u,v}) (L : LieFiltration N k) (x y : N.Algebra) :
    N.exp (BchPolynomialSpec.lawValue k x y) = N.exp x * N.exp y := by
  have h := hlaw N k (lowerCentral_trivial L) (N.exp x) (N.exp y)
  rw [(hd N).1 x, (hd N).1 y] at h
  rw [← h, (hd N).2.1]

private theorem bracket_congr_space (L : LieFiltration N k) {j : ℕ}
    {X Y X' Y' : ℝ → N.Algebra}
    (hX : X' ∈ space L 0) (hY : Y ∈ space L 0)
    (hx : X - X' ∈ space L j) (hy : Y - Y' ∈ space L j) :
    ((fun t => ⁅X t,Y t⁆) - (fun t => ⁅X' t,Y' t⁆)) ∈ space L j := by
  have he : ((fun t => ⁅X t,Y t⁆) - (fun t => ⁅X' t,Y' t⁆)) =
      (fun t => ⁅(X - X') t,Y t⁆) + (fun t => ⁅X' t,(Y - Y') t⁆) := by
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, sub_lie, lie_sub]
    abel
  rw [he]
  exact (space L j).add_mem (by simpa using space_bracket L hx hY)
    (by simpa using space_bracket L hX hy)

private theorem law_congr_space (L : LieFiltration N k) {j : ℕ}
    {X Y X' Y' : ℝ → N.Algebra}
    (hX : X ∈ space L 0) (hY : Y ∈ space L 0)
    (hX' : X' ∈ space L 0) (hY' : Y' ∈ space L 0)
    (hx : X - X' ∈ space L j) (hy : Y - Y' ∈ space L j) :
    let law (X Y : ℝ → N.Algebra) := fun t => BchPolynomialSpec.lawValue k (X t) (Y t)
    law X Y ∈ space L 0 ∧ law X' Y' ∈ space L 0 ∧ law X Y - law X' Y' ∈ space L j := by
  let P := NilpotentBCH.truncatedPolynomial ℚ k
  let E (A B : ℝ → N.Algebra) (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :=
    fun t => w.eval (k := ℚ) (NilpotentBCH.inputMap (A t) (B t))
  have hword (w) : E X Y w ∈ space L 0 ∧ E X' Y' w ∈ space L 0 ∧
      E X Y w - E X' Y' w ∈ space L j := by
    induction w with
    | letter a =>
      change ((a 0 : ℚ) : ℝ) • X + ((a 1 : ℚ) : ℝ) • Y ∈ space L 0 ∧
        ((a 0 : ℚ) : ℝ) • X' + ((a 1 : ℚ) : ℝ) • Y' ∈ space L 0 ∧
        (((a 0 : ℚ) : ℝ) • X + ((a 1 : ℚ) : ℝ) • Y) -
          (((a 0 : ℚ) : ℝ) • X' + ((a 1 : ℚ) : ℝ) • Y') ∈ space L j
      refine ⟨(space L 0).add_mem ((space L 0).smul_mem _ hX) ((space L 0).smul_mem _ hY),
        (space L 0).add_mem ((space L 0).smul_mem _ hX') ((space L 0).smul_mem _ hY'), ?_⟩
      rw [show ∀ (a b c d : ℝ → N.Algebra), (a + b) - (c + d) = (a - c) + (b - d) by
        intros; abel, ← smul_sub, ← smul_sub]
      exact (space L j).add_mem ((space L j).smul_mem _ hx) ((space L j).smul_mem _ hy)
    | bracket p q hp hq =>
      let A := E X Y p
      let B := E X Y q
      let C := E X' Y' p
      let D := E X' Y' q
      change (fun t => ⁅A t,B t⁆) ∈ space L 0 ∧ (fun t => ⁅C t,D t⁆) ∈ space L 0 ∧
        ((fun t => ⁅A t,B t⁆) - (fun t => ⁅C t,D t⁆)) ∈ space L j
      exact ⟨space_bracket L (i := 0) (j := 0) (X := A) (Y := B) hp.1 hq.1,
        space_bracket L (i := 0) (j := 0) (X := C) (Y := D) hp.2.1 hq.2.1,
        bracket_congr_space L (X := A) (Y := B) (X' := C) (Y' := D)
          hp.2.1 hq.1 hp.2.2 hq.2.2⟩
  let PE (A B : ℝ → N.Algebra) (p : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :=
    fun t => p.eval (k := ℚ) (NilpotentBCH.inputMap (A t) (B t))
  change PE X Y P ∈ space L 0 ∧ PE X' Y' P ∈ space L 0 ∧ PE X Y P - PE X' Y' P ∈ space L j
  generalize P = p
  induction p with
  | nil =>
    change (0 : ℝ → N.Algebra) ∈ _ ∧ (0 : ℝ → N.Algebra) ∈ _ ∧
      (0 : ℝ → N.Algebra) - 0 ∈ _
    exact ⟨(space L 0).zero_mem, (space L 0).zero_mem, by simp⟩
  | cons a p ih =>
    change (a.1 : ℝ) • E X Y a.2 + PE X Y p ∈ _ ∧
      (a.1 : ℝ) • E X' Y' a.2 + PE X' Y' p ∈ _ ∧
      ((a.1 : ℝ) • E X Y a.2 + PE X Y p) -
        ((a.1 : ℝ) • E X' Y' a.2 + PE X' Y' p) ∈ _
    obtain ⟨ha,ha',he⟩ := hword a.2
    refine ⟨(space L 0).add_mem ((space L 0).smul_mem _ ha) ih.1,
      (space L 0).add_mem ((space L 0).smul_mem _ ha') ih.2.1, ?_⟩
    rw [show ∀ (a b c d : ℝ → N.Algebra), (a + b) - (c + d) = (a - c) + (b - d) by
      intros; abel, ← smul_sub]
    exact (space L j).add_mem ((space L j).smul_mem _ he) ih.2.2

theorem adaptedGroup_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : adaptedGroupStatement.{u,v} := by
  intro N k F
  obtain ⟨L,hL⟩ := hl N k F
  have he (g) := (adapted_iff F g).trans (shifted_iff (fun i => (hL i).1) 0 g)
  refine ⟨(he _).2 ⟨0, (space L 0).zero_mem, fun _ => (exp_zero hp N).symm⟩, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨X,hX,gX⟩ := (he g).1 hg
    obtain ⟨Y,hY,hY'⟩ := (he h).1 hh
    refine (he _).2 ⟨_, (law_congr_space L (j := 0) hX hY hX hY
      (by simp) (by simp)).1, ?_⟩
    intro t
    change g t * h t = _
    rw [gX, hY', law_application hc hd L]
  · intro g hg
    obtain ⟨X,hX,gX⟩ := (he g).1 hg
    refine (he _).2 ⟨-X, (space L 0).neg_mem hX, fun t => ?_⟩
    change (g t)⁻¹ = N.exp (-X t)
    rw [gX, exp_neg hd hp]

theorem difference_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : differenceStatement.{u,v} := by
  intro N k F j h g hg
  obtain ⟨L,hL⟩ := hl N k F
  obtain ⟨X,hX,gX⟩ := (shifted_iff (fun i => (hL i).1) j g).1 hg
  let Y := fun t => X (t + h)
  have h0 := space_mono L (Nat.zero_le j) hX
  have hY : Y ∈ space L 0 := by simpa [Y] using affine_space L 1 h h0
  have hdiff : Y - X ∈ space L (j + 1) := translate_sub_space L h hX
  have hlaw := (law_congr_space L hY ((space L 0).neg_mem h0) h0
    ((space L 0).neg_mem h0) hdiff (by simp)).2.2
  have hz (t : ℝ) : BchPolynomialSpec.lawValue k (X t) (-X t) = 0 := by
    apply (hd N).1.injective
    rw [law_application hc hd L, exp_neg hd hp, mul_inv_cancel, exp_zero hp]
  have hz' : (fun t => BchPolynomialSpec.lawValue k (X t) (-X t)) = 0 := funext hz
  change ((fun t => BchPolynomialSpec.lawValue k (Y t) (-X t)) -
    (fun t => BchPolynomialSpec.lawValue k (X t) (-X t))) ∈ _ at hlaw
  rw [hz', sub_zero] at hlaw
  apply (shifted_iff (fun i => (hL i).1) (j + 1) _).2
  refine ⟨_, hlaw, fun t => ?_⟩
  simp only [WordSpec.difference, Y, gX, law_application hc hd L, exp_neg hd hp]

private theorem shifted_values {F : FilteredLieGroup N k} {j : ℕ} {g : ℝ → N.G}
    (hl : logarithmFiltrationStatement.{u,v}) (hg : Shifted F j g) (t : ℝ) :
    g t ∈ F.layer j := by
  obtain ⟨L,hL⟩ := hl N k F
  obtain ⟨c,hc,hg⟩ := hg
  rw [hg]
  change (∑ d : Fin (k + 1), t ^ (d : ℕ) • c d) ∈ F.lieLayer j
  rw [← (hL j).1]
  apply Submodule.sum_mem (L.layer j).toSubmodule
  intro d _
  have hd := hc d
  rw [← (hL _).1] at hd
  exact (L.layer j).smul_mem _ (L.decreasing (Nat.le_add_left j (d : ℕ)) hd)

private theorem differences_map {A G H : Type*} [Add A] [Group G] [Group H]
    (f : G →* H) (hs : List A) (g : A → G) (t : A) :
    f (WordSpec.differences hs g t) = WordSpec.differences hs (fun x => f (g x)) t := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih => simp [WordSpec.differences, WordSpec.difference, ih]

private theorem differences_cast {G : Type*} [Group G]
    (hs : List ℤ) (g : ℝ → G) (n : ℤ) :
    WordSpec.differences hs (fun m : ℤ => g m) n =
      WordSpec.differences (hs.map (fun h : ℤ => (h : ℝ))) g n := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih => simp [WordSpec.differences, WordSpec.difference, ih, Int.cast_add]

theorem integerDifferences_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : integerDifferencesStatement.{u,v} := by
  intro N k F g hg hs n
  rw [differences_cast]
  have hshift (xs : List ℝ) : Shifted F xs.length (WordSpec.differences xs g) := by
    induction xs with
    | nil => exact (adapted_iff F _).1 hg
    | cons h xs ih => exact difference_conditional hl hc hd hp N k F _ h _ ih
  simpa only [List.length_map] using shifted_values hl (hshift (hs.map (fun z : ℤ => (z : ℝ)))) (n : ℝ)

open NewtonGridSpec in
private theorem log_has_degree (hd : diffeomorphismStatement.{u,v})
    {F : FilteredLieGroup N k} {g : ℝ → N.G} (hg : F.IsAdapted g) :
    HasDegreeAtMost k (fun t => N.log (g t)) := by
  obtain ⟨p,rfl⟩ := hg
  classical
  let c (m : ℕ) := if hm : m < k + 1 then p.coefficient ⟨m,hm⟩ else 0
  refine ⟨c, fun t => ?_⟩
  show N.log (N.exp (∑ d : Fin (k + 1), t ^ (d : ℕ) • p.coefficient d)) = _
  rw [(hd N).1]
  unfold evalCoefficients
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun d _ => by simp only [c, dite_eq_left d.isLt]

open NewtonGridSpec in
theorem gridLayer_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hd : diffeomorphismStatement.{u,v}) : gridLayerStatement.{u,v} := by
  intro N k F r hr i g hg
  refine ⟨fun h t => ?_, fun h n => h _⟩
  obtain ⟨L,hL⟩ := hl N k F
  let Λ := (L.layer i).toSubmodule.toAddSubgroup
  obtain ⟨c,hc,hi⟩ := LocalUniformity.NewtonGrids.newtonExpansion Λ k r
    (fun t => N.log (g t)) hr.ne' (log_has_degree hd hg)
  have hcoeff : ∀ j ≤ k, c j ∈ Λ := hi.mp fun n => by
    change N.log (g (r * (n : ℝ))) ∈ (L.layer i : Set N.Algebra)
    rw [(hL i).1]
    change N.exp (N.log (g (r * (n : ℝ)))) ∈ F.layer i
    rw [(hd N).2.1]
    exact h n
  have hm : N.log (g t) ∈ (L.layer i : Set N.Algebra) := by
    rw [hc]
    apply Submodule.sum_mem (L.layer i).toSubmodule
    intro j hj
    exact (L.layer i).smul_mem _ (hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [(hL i).1] at hm
  change N.exp (N.log (g t)) ∈ F.layer i at hm
  rwa [(hd N).2.1] at hm

open NewtonGridSpec in
private theorem adapted_eq_of_samples (hd : diffeomorphismStatement.{u,v})
    {F : FilteredLieGroup N k} {g h : ℝ → N.G} (hg : F.IsAdapted g) (hh : F.IsAdapted h)
    (r : ℝ) (hr : 0 < r) (hEq : ∀ n : ℕ, n ≤ k → g (r * (n : ℝ)) = h (r * (n : ℝ))) : g = h := by
  let P := fun t => N.log (g t) - N.log (h t)
  have hP : HasDegreeAtMost k P := by
    obtain ⟨c,hc⟩ := log_has_degree hd hg
    obtain ⟨d,hd'⟩ := log_has_degree hd hh
    refine ⟨fun j => c j - d j, fun t => ?_⟩
    simp [P,hc,hd',evalCoefficients,smul_sub,Finset.sum_sub_distrib]
  let Λ : AddSubgroup N.Algebra := ⊥
  have hgrid := (LocalUniformity.NewtonGrids.firstSamples Λ k r P hr hP).2
    (fun j hj => by simp [Λ,P,hEq j hj])
  obtain ⟨c,hc,he⟩ := LocalUniformity.NewtonGrids.newtonExpansion Λ k r P hr.ne' hP
  have hz (j : ℕ) (hj : j ≤ k) : c j = 0 := (he.1 hgrid j hj)
  funext t
  apply (hd N).2.1.injective
  apply sub_eq_zero.mp
  change P t = 0
  rw [hc]
  exact Finset.sum_eq_zero fun j hj => by rw [hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_zero]

private def factor (r : ℝ) (j : ℕ) (c : N.G) (t : ℝ) : N.G :=
  N.realPower c (Ring.choose (t / r) j)

private theorem factor_adapted (hl : logarithmFiltrationStatement.{u,v})
    (hd : diffeomorphismStatement.{u,v}) {F : FilteredLieGroup N k}
    (r : ℝ) {j : ℕ} {c : N.G} (hc : c ∈ F.layer j) :
    F.IsAdapted (factor (N := N) r j c) := by
  obtain ⟨L,hL⟩ := hl N k F
  have hc' : N.log c ∈ L.layer j := by
    change N.log c ∈ (L.layer j : Set N.Algebra)
    rw [(hL j).1]
    change N.exp (N.log c) ∈ F.layer j
    rw [(hd N).2.1]
    exact hc
  let f (d : ℕ) :=
    monomial (N := N) d (((j.factorial : ℝ)⁻¹ * (descPochhammer ℝ j).coeff d *
      (r⁻¹) ^ d) • N.log c)
  have hf : (fun t => Ring.choose (t / r) j • N.log c) =
      ∑ d ∈ Finset.range (j + 1), f d := by
    ext t
    simp only [Finset.sum_apply, f, monomial]
    have hmap : (descPochhammer ℤ j).map (Int.castRingHom ℝ) =
        descPochhammer ℝ j := descPochhammer_map _ _
    have hr : (RingHom.smulOneHom : ℤ →+* ℝ) = Int.castRingHom ℝ := RingHom.ext_int _ _
    rw [Ring.choose_eq_smul, ← Polynomial.eval₂_smulOneHom_eq_smeval, hr, ← Polynomial.eval_map, hmap,
      Polynomial.eval_eq_sum_range, descPochhammer_natDegree, smul_eq_mul,
      Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro d _
    rw [smul_smul, div_eq_mul_inv, mul_pow]
    congr 1
    ring
  apply (adapted_iff F _).2
  apply (shifted_iff (fun i => (hL i).1) 0 _).2
  refine ⟨_, ?_, fun _ => rfl⟩
  rw [hf]
  apply Submodule.sum_mem
  intro d hd'
  have hle : d + 0 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
  exact monomial_mem L ((L.layer _).smul_mem _ (L.decreasing hle hc'))

private def wordPrefix (r : ℝ) (c : ℕ → N.G) (m : ℕ) (t : ℝ) : N.G :=
  ((List.range m).map fun j => factor (N := N) r j (c j) t).prod

private theorem prefix_succ (r : ℝ) (c : ℕ → N.G) (m : ℕ) (t : ℝ) :
    wordPrefix (N := N) r c (m + 1) t = wordPrefix (N := N) r c m t * factor (N := N) r m (c m) t := by
  simp [wordPrefix, List.range_succ]

private theorem prefix_congr (r : ℝ) (c e : ℕ → N.G) {m : ℕ}
    (h : ∀ j < m, c j = e j) (t : ℝ) :
    wordPrefix (N := N) r c m t = wordPrefix (N := N) r e m t := by
  unfold wordPrefix
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [h a (List.mem_range.mp ha)]

private theorem prefix_adapted (hl : logarithmFiltrationStatement.{u,v})
    (hw : adaptedGroupStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (F : FilteredLieGroup N k) (r : ℝ) (c : ℕ → N.G) (m : ℕ)
    (hc : ∀ j < m, c j ∈ F.layer j) : F.IsAdapted (wordPrefix (N := N) r c m) := by
  induction m with
  | zero => exact (hw N k F).1
  | succ m ih =>
    have hfun : wordPrefix (N := N) r c (m + 1) =
        wordPrefix (N := N) r c m * factor (N := N) r m (c m) := funext (prefix_succ r c m)
    rw [hfun]
    exact (hw N k F).2.1 _ _ (ih fun j hj => hc j (by omega))
      (factor_adapted hl hd r (hc m (by omega)))

private theorem factor_grid_int (hp : integerPowerStatement.{u,v}) {r : ℝ} (hr : r ≠ 0)
    (c : N.G) (j : ℕ) (n : ℤ) :
    factor (N := N) r j c (r * (n : ℝ)) = c ^ (Ring.choose n j) := by
  unfold factor
  rw [mul_div_cancel_left₀ _ hr]
  have he : ((Ring.choose n j : ℤ) : ℝ) = Ring.choose (n : ℝ) j :=
    Ring.map_choose (Int.castRingHom ℝ) n j
  rw [← he]
  exact hp N c _

private theorem factor_nat_grid (hp : integerPowerStatement.{u,v}) {r : ℝ} (hr : r ≠ 0)
    (c : N.G) (j n : ℕ) :
    factor (N := N) r j c (r * (n : ℝ)) = c ^ n.choose j := by
  unfold factor
  rw [mul_div_cancel_left₀ _ hr, Ring.choose_natCast]
  simpa only [Int.cast_natCast, zpow_natCast] using hp N c (n.choose j : ℤ)

private theorem prefix_grid_trim (hp : integerPowerStatement.{u,v}) {r : ℝ} (hr : r ≠ 0)
    (c : ℕ → N.G) {m n : ℕ} (h : n < m) :
    wordPrefix (N := N) r c m (r * n) =
      wordPrefix (N := N) r c n (r * n) * c n := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [prefix_succ, factor_nat_grid hp hr]
    by_cases he : n = m
    · subst n
      simp
    · rw [ih (by omega), Nat.choose_eq_zero_of_lt (by omega), pow_zero, mul_one]

private theorem prefix_grid_mem (hp : integerPowerStatement.{u,v}) {r : ℝ} (hr : r ≠ 0)
    (Γ : Subgroup N.G) (c : ℕ → N.G) (m : ℕ) (hc : ∀ j < m, c j ∈ Γ) (n : ℤ) :
    wordPrefix (N := N) r c m (r * n) ∈ Γ := by
  induction m with
  | zero => exact Γ.one_mem
  | succ m ih =>
    rw [prefix_succ, factor_grid_int hp hr]
    exact Γ.mul_mem (ih fun j hj => hc j (by omega)) (Γ.zpow_mem (hc m (by omega)) _)

private theorem coeff_mem_of_prefix (hp : integerPowerStatement.{u,v}) {r : ℝ} (hr : r ≠ 0)
    (Γ : Subgroup N.G) (c : ℕ → N.G) (m : ℕ)
    (h : ∀ n : ℕ, n < m → wordPrefix (N := N) r c m (r * n) ∈ Γ) :
    ∀ j < m, c j ∈ Γ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hs := h j hj
    rw [prefix_grid_trim hp hr c hj] at hs
    have hq := prefix_grid_mem hp hr Γ c j (fun n hn => ih n hn (by omega)) (j : ℤ)
    rw [Int.cast_natCast] at hq
    simpa only [inv_mul_cancel_left] using Γ.mul_mem (Γ.inv_mem hq) hs

private def extendCoefficients (c : Fin (k + 1) → N.G) (j : ℕ) : N.G :=
  if h : j < k + 1 then c ⟨j,h⟩ else 1

private theorem taylor_eq_prefix (r : ℝ) (c : Fin (k + 1) → N.G) (t : ℝ) :
    WordSpec.taylorWord (N := N) r c t = wordPrefix (N := N) r (extendCoefficients c) (k + 1) t := by
  unfold WordSpec.taylorWord wordPrefix
  congr 1
  rw [List.ofFn_eq_pmap]
  rw [← List.pmap_eq_map (H := fun a => List.mem_range.mp)]
  apply List.pmap_congr_left
  intro a ha h₁ h₂
  simp only [extendCoefficients, dite_eq_left (List.mem_range.mp ha), factor]

private theorem taylor_adapted (hl : logarithmFiltrationStatement.{u,v})
    (hw : adaptedGroupStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    {F : FilteredLieGroup N k} (r : ℝ) (c : TaylorCoefficients F) :
    F.IsAdapted (WordSpec.taylorWord r c.coefficient) := by
  rw [funext (taylor_eq_prefix r c.coefficient)]
  apply prefix_adapted hl hw hd
  intro j hj
  simpa only [extendCoefficients, dite_eq_left hj] using c.mem_layer ⟨j,hj⟩

theorem grid_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : gridStatement.{u,v} := by
  intro N k F r hr Γ c
  have hword := funext (taylor_eq_prefix r c.coefficient)
  constructor
  · intro hg j
    have h := coeff_mem_of_prefix hp hr.ne' Γ (extendCoefficients c.coefficient) (k + 1)
      (fun n hn => by
        have hs := hg.2 (n : ℤ)
        simpa only [Int.cast_natCast, hword] using hs) j j.isLt
    simpa only [extendCoefficients, dite_eq_left j.isLt] using h
  · intro hg
    refine ⟨taylor_adapted hl (adaptedGroup_conditional hl hc hd hp) hd r c, ?_⟩
    intro n
    rw [hword]
    exact prefix_grid_mem hp hr.ne' Γ _ _ (fun j hj => by
      simpa only [extendCoefficients, dite_eq_left hj] using hg ⟨j,hj⟩) n

theorem sampledCoefficients_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : sampledCoefficientsStatement.{u,v} := by
  intro N k F r hr Γ i c hg hi j
  exact ⟨(grid_conditional hl hc hd hp N k F r hr Γ c).1 hg j,
    (grid_conditional hl hc hd hp N k F r hr (F.layer i) c).1 ⟨hg.1, fun _ => hi _⟩ j,
    c.mem_layer j⟩

private theorem unit_differences_succ {G : Type*} [Group G] (j : ℕ) (g : ℤ → G) :
    WordSpec.differences (List.replicate (j + 1) (1 : ℤ)) g =
      WordSpec.differences (List.replicate j (1 : ℤ)) (WordSpec.difference 1 g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (WordSpec.difference 1) ih

private theorem integer_recurrence {G : Type*} [Group G] (j : ℕ) (g f : ℤ → G)
    (hd : WordSpec.differences (List.replicate j (1 : ℤ)) g =
      WordSpec.differences (List.replicate j (1 : ℤ)) f)
    (hs : ∀ n : ℕ, n < j → g n = f n) : g = f := by
  induction j generalizing g f with
  | zero => exact hd
  | succ j ih =>
    rw [unit_differences_succ, unit_differences_succ] at hd
    have he := ih _ _ hd fun n hn => by
      simp only [WordSpec.difference, ← Int.natCast_succ]
      rw [hs (n + 1) (by omega), hs n (by omega)]
    have hstep (n : ℤ) :
        g (n + 1) * (g n)⁻¹ = f (n + 1) * (f n)⁻¹ := congrFun he n
    funext n
    induction n using Int.induction_on with
    | zero => exact hs 0 (by omega)
    | succ n ih =>
      have h := hstep n
      rw [ih] at h
      exact mul_right_cancel h
    | pred n ih =>
      have h := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      exact inv_injective (mul_left_cancel h)

private theorem layer_normal (F : FilteredLieGroup N k) (j : ℕ) : (F.layer j).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  apply Subgroup.le_normalizer_iff_commutator_le_right.mpr
  simpa [F.layer_zero] using F.commutator_le 0 j

private theorem recurrence_mod (F : FilteredLieGroup N k) (j : ℕ) (g f : ℤ → N.G)
    (hg : ∀ n, WordSpec.differences (List.replicate j (1 : ℤ)) g n ∈ F.layer j)
    (hf : ∀ n, WordSpec.differences (List.replicate j (1 : ℤ)) f n ∈ F.layer j)
    (hs : ∀ n : ℕ, n < j → g n = f n) (n : ℤ) : (f n)⁻¹ * g n ∈ F.layer j := by
  let : (F.layer j).Normal := layer_normal F j
  let π := QuotientGroup.mk' (F.layer j)
  have he := integer_recurrence j (fun n => π (g n)) (fun n => π (f n)) (by
    funext n
    rw [← differences_map, ← differences_map]
    exact ((QuotientGroup.eq_one_iff (N := F.layer j) _).mpr (hg n)).trans
      ((QuotientGroup.eq_one_iff (N := F.layer j) _).mpr (hf n)).symm)
    (fun m hm => congrArg π (hs m hm))
  apply (QuotientGroup.eq_one_iff (N := F.layer j) _).mp
  change π ((f n)⁻¹ * g n) = 1
  rw [map_mul, map_inv, congrFun he n, inv_mul_cancel]

private theorem scaled_samples_differences (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) {F : FilteredLieGroup N k} (r : ℝ)
    {g : ℝ → N.G} (hg : F.IsAdapted g) (j : ℕ) (n : ℤ) :
    WordSpec.differences (List.replicate j (1 : ℤ)) (fun m : ℤ => g (r * (m : ℝ))) n ∈ F.layer j := by
  have ha := affine_conditional hl N k F r 0 g hg
  have hs := integerDifferences_conditional hl hc hd hp N k F _ ha (List.replicate j (1 : ℤ)) n
  simpa only [add_zero, List.length_replicate] using hs

private theorem interpolate_prefix (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) (F : FilteredLieGroup N k) (r : ℝ) (hr : 0 < r)
    (g : ℤ → N.G)
    (hg : ∀ j n, WordSpec.differences (List.replicate j (1 : ℤ)) g n ∈ F.layer j)
    (m : ℕ) : ∃ c : ℕ → N.G, (∀ j < m, c j ∈ F.layer j) ∧
      ∀ n : ℕ, n < m → wordPrefix (N := N) r c m (r * n) = g n := by
  classical
  induction m with
  | zero => exact ⟨fun _ => 1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, hcl, hs⟩ := ih
    let q := wordPrefix (N := N) r c m
    have hq : F.IsAdapted q :=
      prefix_adapted hl (adaptedGroup_conditional hl hc hd hp) hd F r c m hcl
    let a := (q (r * (m : ℝ)))⁻¹ * g (m : ℤ)
    have ha : a ∈ F.layer m := by
      apply recurrence_mod F m g (fun n : ℤ => q (r * (n : ℝ))) (hg m)
        (scaled_samples_differences hl hc hd hp r hq m) _ (m : ℤ)
      intro n hn
      simpa only [Int.cast_natCast] using (hs n hn).symm
    let e := Function.update c m a
    have hpref (t : ℝ) : wordPrefix (N := N) r e m t = q t :=
      prefix_congr r e c (fun j hj => Function.update_of_ne (show j ≠ m by omega) a c) t
    refine ⟨e, ?_, ?_⟩
    · intro j hj
      by_cases he : j = m
      · subst j
        simpa only [e, Function.update_self] using ha
      · simpa only [e, Function.update_of_ne he] using hcl j (by omega)
    · intro n hn
      rw [prefix_succ, hpref, factor_nat_grid hp hr.ne']
      by_cases he : n = m
      · subst n
        simp [e, a]
      · rw [Nat.choose_eq_zero_of_lt (by omega), pow_zero, mul_one]
        exact hs n (by omega)

private theorem taylorCoefficients_ext {F : FilteredLieGroup N k}
    {c e : TaylorCoefficients F} (h : ∀ j, c.coefficient j = e.coefficient j) : c = e := by
  cases c with
  | mk c hc =>
    cases e with
    | mk e he =>
      obtain rfl : c = e := funext h
      rfl

private theorem taylor_unique (hp : integerPowerStatement.{u,v}) {F : FilteredLieGroup N k}
    (r : ℝ) (hr : 0 < r) (c e : TaylorCoefficients F)
    (h : WordSpec.taylorWord r c.coefficient = WordSpec.taylorWord r e.coefficient) : c = e := by
  apply taylorCoefficients_ext
  have he (j : ℕ) (hj : j < k + 1) :
      extendCoefficients c.coefficient j = extendCoefficients e.coefficient j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hpoint := congrFun h (r * (j : ℝ))
      rw [taylor_eq_prefix, taylor_eq_prefix, prefix_grid_trim hp hr.ne' _ hj,
        prefix_grid_trim hp hr.ne' _ hj] at hpoint
      rw [prefix_congr r _ (extendCoefficients e.coefficient) (fun n hn => ih n hn (by omega))] at hpoint
      exact mul_left_cancel hpoint
  intro j
  simpa only [extendCoefficients, dite_eq_left j.isLt] using he j j.isLt

private theorem exists_sample_word (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) (F : FilteredLieGroup N k) (r : ℝ) (hr : 0 < r)
    (g : ℤ → N.G)
    (hg : ∀ j n, WordSpec.differences (List.replicate j (1 : ℤ)) g n ∈ F.layer j) :
    ∃ c : TaylorCoefficients F, ∀ n : ℤ, WordSpec.taylorWord r c.coefficient (r * (n : ℝ)) = g n := by
  obtain ⟨c,hc',hs⟩ := interpolate_prefix hl hc hd hp F r hr g hg (k + 1)
  let C : TaylorCoefficients F :=
    ⟨fun j => c j, fun j => hc' j j.isLt⟩
  let q := WordSpec.taylorWord r C.coefficient
  have hq := taylor_adapted hl (adaptedGroup_conditional hl hc hd hp) hd r C
  have hmatch (n : ℕ) (hn : n < k + 1) : q (r * (n : ℝ)) = g n := by
    change WordSpec.taylorWord r C.coefficient _ = _
    rw [taylor_eq_prefix, prefix_congr r _ c (fun j hj => by
      simp only [extendCoefficients, dite_eq_left hj, C])]
    exact hs n hn
  refine ⟨C, fun n => ?_⟩
  have hm := recurrence_mod F (k + 1) g (fun n : ℤ => q (r * (n : ℝ))) (hg _)
    (scaled_samples_differences hl hc hd hp r hq _) (fun m hm => by
      simpa only [Int.cast_natCast] using (hmatch m hm).symm) n
  rw [F.trivial _ (by omega), Subgroup.mem_bot] at hm
  have he := congrArg (fun a => q (r * (n : ℝ)) * a) hm
  simpa only [mul_inv_cancel_left, mul_one] using he.symm

theorem integerExtension_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : integerExtensionStatement.{u,v} := by
  intro N k F g
  constructor
  · intro hg
    obtain ⟨c,hc'⟩ := exists_sample_word hl hc hd hp F 1 zero_lt_one g hg
    have ha := taylor_adapted hl (adaptedGroup_conditional hl hc hd hp) hd 1 c
    have hs (n : ℤ) : WordSpec.taylorWord 1 c.coefficient n = g n := by
      simpa only [one_mul] using hc' n
    refine ⟨_, ⟨ha,hs⟩, fun p hp' => adapted_eq_of_samples hd hp'.1 ha 1 zero_lt_one ?_⟩
    intro n _
    simpa only [one_mul, Int.cast_natCast] using (hp'.2 (n : ℤ)).trans (hs (n : ℤ)).symm
  · rintro ⟨p,⟨hp',he⟩,_⟩ j n
    have hp'' := integerDifferences_conditional hl hc hd hp N k F p hp'
      (List.replicate j (1 : ℤ)) n
    simpa only [List.length_replicate, funext he] using hp''

theorem taylor_conditional (hl : logarithmFiltrationStatement.{u,v})
    (hc : coordinateLawStatement.{u,v}) (hd : diffeomorphismStatement.{u,v})
    (hp : integerPowerStatement.{u,v}) : taylorStatement.{u,v} := by
  intro N k F r hr g hg
  obtain ⟨c,hc'⟩ := exists_sample_word hl hc hd hp F r hr (fun n => g (r * (n : ℝ)))
    (scaled_samples_differences hl hc hd hp r hg)
  have hq := taylor_adapted hl (adaptedGroup_conditional hl hc hd hp) hd r c
  have he : WordSpec.taylorWord r c.coefficient = g :=
    adapted_eq_of_samples hd hq hg r hr fun n _ => by
      simpa only [Int.cast_natCast] using hc' (n : ℤ)
  exact ⟨c, he, fun e he' => taylor_unique hp r hr e c (he'.trans he.symm)⟩

end

end LocalUniformity.Word

universe v8_closure_68507f4fe7c1664e_u0 v8_closure_68507f4fe7c1664e_u1
theorem _root_.«LocalUniformity».«Word».«adaptedGroup» : _root_.«LocalUniformity».«WordSpec».«adaptedGroupStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«adaptedGroup_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«affine» : _root_.«LocalUniformity».«WordSpec».«affineStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«affine_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«difference» : _root_.«LocalUniformity».«WordSpec».«differenceStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«difference_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«grid» : _root_.«LocalUniformity».«WordSpec».«gridStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«grid_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«gridLayer» : _root_.«LocalUniformity».«WordSpec».«gridLayerStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«gridLayer_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«integerDifferences» : _root_.«LocalUniformity».«WordSpec».«integerDifferencesStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«integerDifferences_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«integerExtension» : _root_.«LocalUniformity».«WordSpec».«integerExtensionStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«integerExtension_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«sampledCoefficients» : _root_.«LocalUniformity».«WordSpec».«sampledCoefficientsStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«sampledCoefficients_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
theorem _root_.«LocalUniformity».«Word».«taylor» : _root_.«LocalUniformity».«WordSpec».«taylorStatement».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«taylor_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1})
noncomputable def _root_.«LocalUniformity».«Word».«taylorWord» : _root_.«LocalUniformity».«WordSpec».«taylorWordType».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1} :=
  @_root_.«LocalUniformity».«Word».«taylorWord_conditional».{v8_closure_68507f4fe7c1664e_u0, v8_closure_68507f4fe7c1664e_u1}

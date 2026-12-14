import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace LocalUniformity.FiniteModels

open FiniteModelsSpec
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

universe u v

private theorem modelClass {k e : ℕ} (A : Model.{u,v} k e) :
    A.group.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨L, _⟩ := Bch.logarithmFiltration A.group k A.space.toFilteredLieGroup
  exact lowerCentral_eq_bot L

private theorem layerStart_spec {k e : ℕ} (A : Model.{u,v} k e) (i : ℕ) :
    A.layerStart i ≤ e ∧ A.space.lieLayer i =
      (basisTail (fun j => A.basis.basis j) (A.layerStart i) : Set A.group.Algebra) :=
  Nat.find_spec (A.basis.adapted_tail i)

set_option maxHeartbeats 1200000 in
theorem identification : identificationStatement.{u,v} := by
  intro k e A B h
  let a := A.basis.basis
  let b := B.basis.basis
  let L := a.equiv b (Equiv.refl (Fin e))
  have hBasis (i : Fin e) : L (a i) = b i := a.equiv_apply i b _
  have hBracket (i j : Fin e) : L ⁅a i, a j⁆ = ⁅b i, b j⁆ := by
    calc
      L ⁅a i, a j⁆ = ∑ l, a.repr ⁅a i, a j⁆ l • b l := by
        conv_lhs => rw [← a.sum_repr ⁅a i, a j⁆, map_sum]
        simp only [map_smul, hBasis]
      _ = ∑ l, b.repr ⁅b i, b j⁆ l • b l := by
        exact Finset.sum_congr rfl (fun l _ => congrArg (fun r : ℝ => r • b l) (h.1 i j l))
      _ = _ := b.sum_repr _
  let f : A.group.Algebra ≃ₗ⁅ℝ⁆ B.group.Algebra :=
    { L with
      map_lie' := by
        intro x y
        change L ⁅x, y⁆ = ⁅L x, L y⁆
        conv_lhs => rw [← a.sum_repr x, ← a.sum_repr y]
        conv_rhs => rw [← a.sum_repr x, ← a.sum_repr y]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hBracket, hBasis] }
  have hf (i : Fin e) : f (a i) = b i := hBasis i
  have hLie (i : ℕ) (x : A.group.Algebra) :
      f x ∈ B.space.lieLayer i ↔ x ∈ A.space.lieLayer i := by
    by_cases hi : i ≤ k
    · have heq := h.2 (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k+1))
      change A.layerStart i = B.layerStart i at heq
      rw [(layerStart_spec A i).2, (layerStart_spec B i).2, ← heq]
      let S : Set (Fin e) := {j | A.layerStart i ≤ j.val}
      change f x ∈ Submodule.span ℝ (b '' S) ↔ x ∈ Submodule.span ℝ (a '' S)
      have hSp : (Submodule.span ℝ (a '' S)).map f.toLinearEquiv.toLinearMap =
          Submodule.span ℝ (b '' S) := by
        rw [Submodule.map_span, Set.image_image]
        congr 1
        exact congrArg (fun g : Fin e → B.group.Algebra => g '' S) (funext hf)
      rw [← hSp, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ => f.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    · change B.group.exp (f x) ∈ B.space.layer i ↔ A.group.exp x ∈ A.space.layer i
      rw [A.space.trivial i (by omega), B.space.trivial i (by omega)]
      have exp_one (N : NilpotentLieGroup.{u,v}) (y : N.Algebra) : N.exp y = 1 ↔ y = 0 := by
        have h0 : N.exp 0 = 1 := by
          simpa [NilpotentLieGroup.realPower] using Bch.integerPower N 1 (0 : ℤ)
        rw [← h0]
        exact (Bch.diffeomorphism N).1.injective.eq_iff
      simp only [Subgroup.mem_bot, exp_one, map_eq_zero_iff f f.injective]
  let go (x : A.group.G) := B.group.exp (f (A.group.log x))
  let back (y : B.group.G) := A.group.exp (f.symm (B.group.log y))
  have al := (Bch.diffeomorphism A.group).1
  have ar := (Bch.diffeomorphism A.group).2.1
  have bl := (Bch.diffeomorphism B.group).1
  have br := (Bch.diffeomorphism B.group).2.1
  let g : A.group.G ≃* B.group.G :=
    { toFun := go
      invFun := back
      left_inv := fun x => by simp only [go, back, bl _, f.symm_apply_apply, ar _]
      right_inv := fun y => by simp only [go, back, al _, f.apply_symm_apply, br _]
      map_mul' := by
        intro x y
        unfold go
        rw [Bch.coordinateLaw A.group k (modelClass A)]
        refine (congrArg B.group.exp (BchPolynomial.naturality k k
            (by simpa [NilpotentLieGroup.lowerCentral] using modelClass A)
            (by simpa [NilpotentLieGroup.lowerCentral] using modelClass B)
            f.toLieHom (A.group.log x) (A.group.log y))).trans ?_
        exact BchPolynomial.exponential B.group k (modelClass B) _ _ }
  have hexp (x : A.group.Algebra) : g (A.group.exp x) = B.group.exp (f x) := by
    change go (A.group.exp x) = _
    exact congrArg (fun z => B.group.exp (f z)) (al x)
  have hOrdered (x : Fin e → ℝ) :
      g (orderedExponential (fun i => a i) x) = orderedExponential (fun i => b i) x := by
    unfold orderedExponential
    rw [map_list_prod, List.map_ofFn]
    change (List.ofFn (fun i => g (A.group.exp (x i • a i)))).prod = _
    simp only [hexp, map_smul, hf]
  have hLattice : A.space.lattice.map g.toMonoidHom = B.space.lattice := by
    ext y
    change (∃ x ∈ A.space.lattice, g x = y) ↔ y ∈ B.space.lattice
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x ∈ (A.space.lattice : Set A.group.G) at hx
      rw [← A.basis.integral] at hx
      obtain ⟨z, rfl⟩ := hx
      change g _ ∈ (B.space.lattice : Set B.group.G)
      rw [← B.basis.integral, hOrdered]
      exact ⟨z, rfl⟩
    · intro hy
      change y ∈ (B.space.lattice : Set B.group.G) at hy
      rw [← B.basis.integral] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨orderedExponential (fun i => a i) (fun i => (z i : ℝ)), ?_, hOrdered _⟩
      change _ ∈ (A.space.lattice : Set A.group.G)
      rw [← A.basis.integral]
      exact ⟨z, rfl⟩
  have hLayers (i : ℕ) : (A.space.layer i).map g.toMonoidHom = B.space.layer i := by
    have hh (x : A.group.G) : g x ∈ B.space.layer i ↔ x ∈ A.space.layer i := by
      have hh := hLie i (A.group.log x)
      change B.group.exp (f (A.group.log x)) ∈ B.space.layer i ↔
        A.group.exp (A.group.log x) ∈ A.space.layer i at hh
      rw [ar] at hh
      exact hh
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    change (∃ z ∈ A.space.layer i, g z = g x) ↔ g x ∈ B.space.layer i
    exact ⟨fun ⟨z, hz, hz'⟩ => (hh x).mpr (g.injective hz' ▸ hz),
      fun hx => ⟨x, (hh x).mp hx, rfl⟩⟩
  have hChart (x : A.group.G) : B.basis.orderedChart (g x) = A.basis.orderedChart x := by
    apply B.basis.orderedChart.symm.injective
    rw [Equiv.symm_apply_apply]
    change g x = orderedExponential (fun i => b i) (A.basis.orderedChart x)
    exact (congrArg g (A.basis.orderedChart.symm_apply_apply x).symm).trans (hOrdered _)
  have hStep (x y : A.group.G) : B.basis.stepCost (g x) (g y) = A.basis.stepCost x y := by
    simp only [AdaptedIntegralBasis.stepCost, ← map_inv, ← map_mul, hChart]
  have hCost (l : List A.group.G) (x y : A.group.G) :
      B.basis.chainCost (g x) (l.map g) (g y) = A.basis.chainCost x l y := by
    induction l generalizing x with
    | nil => exact hStep x y
    | cons z l ih => simp only [List.map_cons, AdaptedIntegralBasis.chainCost, hStep, ih]
  have hChain (x y : A.group.G) :
      B.basis.chainDistance (g x) (g y) = A.basis.chainDistance x y := by
    change sInf (Set.range fun l => B.basis.chainCost (g x) l (g y)) =
      sInf (Set.range fun l => A.basis.chainCost x l y)
    congr 1
    ext r
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨l.map g.symm, ?_⟩
      change A.basis.chainCost x (l.map g.symm) y = B.basis.chainCost (g x) l (g y)
      rw [← hCost, List.map_map]
      simp
    · rintro ⟨l, rfl⟩
      exact ⟨l.map g, hCost l x y⟩
  have hRel (x y : A.group.G) :
      QuotientGroup.leftRel A.space.lattice x y ↔
        QuotientGroup.leftRel B.space.lattice (g x) (g y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, ← hLattice]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨z, hz, he⟩ => g.injective he ▸ hz⟩
  let q : A.space.Quotient ≃ B.space.Quotient := Quotient.congr g.toEquiv hRel
  have hq (x : A.group.G) : q (QuotientGroup.mk x) = QuotientGroup.mk (g x) := rfl
  have hDist (x y : A.space.Quotient) :
      B.basis.quotientDistance (q x) (q y) = A.basis.quotientDistance x y := by
    unfold AdaptedIntegralBasis.quotientDistance
    congr 1
    ext r
    constructor
    · rintro ⟨a', b', ha, hb, hr⟩
      obtain ⟨a', rfl⟩ := g.surjective a'
      obtain ⟨b', rfl⟩ := g.surjective b'
      exact ⟨a', b', q.injective ((hq a').trans ha), q.injective ((hq b').trans hb),
        hr.trans (hChain a' b')⟩
    · rintro ⟨a', b', ha, hb, hr⟩
      exact ⟨g a', g b', (hq a').symm.trans (congrArg q ha),
        (hq b').symm.trans (congrArg q hb), hr.trans (hChain a' b').symm⟩
  let p : A.space.AdaptedPolynomial ≃ B.space.AdaptedPolynomial :=
    { toFun := fun p => ⟨fun i => f (p.coefficient i), fun i => (hLie i _).mpr (p.mem_layer i)⟩
      invFun := fun p => ⟨fun i => f.symm (p.coefficient i), fun i => (hLie i _).mp (by simp [p.mem_layer i])⟩
      left_inv := by
        rintro ⟨c, hc⟩
        simp only [f.symm_apply_apply]
      right_inv := by
        rintro ⟨c, hc⟩
        simp only [f.apply_symm_apply] }
  have hp (r : A.space.AdaptedPolynomial) (t : ℝ) :
      FilteredLieGroup.AdaptedPolynomial.eval (p r) t =
        g (FilteredLieGroup.AdaptedPolynomial.eval r t) := by
    simp only [FilteredLieGroup.AdaptedPolynomial.eval, hexp, map_sum, map_smul]
    rfl
  exact ⟨⟨f, g, hf, hexp, hOrdered, hLattice, hLayers, hChain, q, hq, hDist, p, hp,
    fun F r => funext (fun n => by simp only [AtomSpec.nilsequence, hp, Function.comp_apply, hq])⟩⟩


private abbrev Entry (M : ℕ) := Fin (2 * M + 1) × Fin (M + 1)

private def entryCode {M : ℕ} (q : ℚ) (hq : rationalHeight q ≤ M) : Entry M :=
  let hn : q.num.natAbs ≤ M := (le_max_left _ _).trans hq
  let hd : q.den ≤ M := (le_max_right _ _).trans hq
  (⟨(q.num + (M : ℤ)).toNat, by omega⟩, ⟨q.den, by omega⟩)

private theorem entryCode_inj {M : ℕ} {q r : ℚ} {hq : rationalHeight q ≤ M}
    {hr : rationalHeight r ≤ M} (h : entryCode q hq = entryCode r hr) : q = r := by
  have hnq : q.num.natAbs ≤ M := (le_max_left _ _).trans hq
  have hnr : r.num.natAbs ≤ M := (le_max_left _ _).trans hr
  have hn := congrArg (fun c : Entry M => c.1.val) h
  change (q.num + (M : ℤ)).toNat = (r.num + (M : ℤ)).toNat at hn
  have he : q.num = r.num := by omega
  have hd : q.den = r.den := congrArg (fun c : Entry M => c.2.val) h
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ = _ := by rw [he, hd, Rat.num_div_den]

set_option linter.checkUnivs false in
private abbrev BoundedModel (k d M : ℕ) :=
  { A : Σ e, Model.{u,v} k e // A.1 ≤ d ∧ A.2.HasComplexity M }

private abbrev Code (k d M : ℕ) :=
  (Fin (d + 1) × (Fin (k + 1) → Fin (d + 1))) ×
    (Fin d → Fin d → Fin d → Entry M)

private def chosenEntry {k e M : ℕ} (A : Model.{u,v} k e) (hA : A.HasComplexity M)
    (i j l : Fin e) : Entry M :=
  entryCode (hA i j l).choose (by exact_mod_cast (hA i j l).choose_spec.2)

private theorem chosenEntry_eq {k e M : ℕ} {A B : Model.{u,v} k e}
    {hA : A.HasComplexity M} {hB : B.HasComplexity M} {i j l : Fin e}
    (h : chosenEntry A hA i j l = chosenEntry B hB i j l) :
    A.basis.basis.repr ⁅A.basis.basis i, A.basis.basis j⁆ l =
      B.basis.basis.repr ⁅B.basis.basis i, B.basis.basis j⁆ l := by
  rw [← (hA i j l).choose_spec.1, ← (hB i j l).choose_spec.1, entryCode_inj h]

private def code {k d M : ℕ} (X : BoundedModel.{u,v} k d M) : Code k d M :=
  ((⟨X.val.1, by have := X.property.1; omega⟩,
    fun i => ⟨X.val.2.layerStart i, by
      have := (layerStart_spec X.val.2 i).1
      have := X.property.1
      omega⟩),
    fun i j l =>
      if h : i.val < X.val.1 ∧ j.val < X.val.1 ∧ l.val < X.val.1 then
        chosenEntry X.val.2 X.property.2 ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨l, h.2.2⟩
      else (0, 0))

private theorem code_eq {k d M : ℕ} {X Y : BoundedModel.{u,v} k d M}
    (h : code X = code Y) :
    ∃ he : X.val.1 = Y.val.1, SameData (he ▸ X.val.2) Y.val.2 := by
  obtain ⟨⟨e, A⟩, he, hA⟩ := X
  obtain ⟨⟨e', B⟩, he', hB⟩ := Y
  have heq : e = e' := congrArg (fun c : Code k d M => c.1.1.val) h
  subst e'
  refine ⟨rfl, ⟨?_, ?_⟩⟩
  · intro i j l
    let I : Fin d := ⟨i, i.isLt.trans_le he⟩
    let J : Fin d := ⟨j, j.isLt.trans_le he⟩
    let K : Fin d := ⟨l, l.isLt.trans_le he⟩
    have hh := congrArg (fun c : Code k d M => c.2 I J K) h
    change (if p : I.val < e ∧ J.val < e ∧ K.val < e then _ else _) =
      (if p : I.val < e ∧ J.val < e ∧ K.val < e then _ else _) at hh
    rw [dite_eq_left ⟨i.isLt, j.isLt, l.isLt⟩, dite_eq_left ⟨i.isLt, j.isLt, l.isLt⟩] at hh
    exact chosenEntry_eq hh
  · intro i
    exact congrArg (fun c : Code k d M => (c.1.2 i).val) h

/-- Choose a realized representative of each code. This construction also
works when the family of admissible models is empty. -/
private theorem representatives {k d M : ℕ} :
    ∃ (n : ℕ) (L : Fin n → Σ e, Model.{u,v} k e),
      Represents (d := d) (M := M) L ∧
      n ≤ (d + 1) ^ (k + 2) * ((2 * M + 1) * (M + 1)) ^ (d * d * d) := by
  classical
  let R := Set.range (@code.{u,v} k d M)
  let n := Fintype.card R
  let E := Fintype.equivFin R
  let rep (r : R) : BoundedModel.{u,v} k d M := r.property.choose
  have hrep (r : R) : code (rep r) = r.val := r.property.choose_spec
  refine ⟨n, fun j => (rep (E.symm j)).val, ⟨fun j => (rep (E.symm j)).property, ?_⟩, ?_⟩
  · intro e he A hA
    let a : BoundedModel.{u,v} k d M := ⟨⟨e, A⟩, he, hA⟩
    let r : R := ⟨code a, a, rfl⟩
    obtain ⟨j, hj⟩ := E.symm.surjective r
    refine ⟨j, code_eq (Y := a) ?_⟩
    exact (hrep _).trans (congrArg Subtype.val hj)
  · have hc := Fintype.card_le_of_injective (fun r : R => r.val) Subtype.val_injective
    refine hc.trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
      show k + 2 = k + 1 + 1 by omega, pow_succ (d + 1) (k + 1), Nat.mul_comm]

private theorem representatives_power {k d M : ℕ} (hM : 2 ≤ M) :
    ∃ (n : ℕ) (L : Fin n → Σ e, Model.{u,v} k e),
      Represents (d := d) (M := M) L ∧
      n ≤ (2 * M) ^ (d * (k + 2) + 3 * (d * d * d)) := by
  obtain ⟨n, L, hL, hn⟩ := @representatives.{u,v} k d M
  refine ⟨n, L, hL, hn.trans ?_⟩
  have hd : d + 1 ≤ (2 * M) ^ d := Nat.lt_pow_self (by omega : 1 < 2 * M)
  have hm : (2 * M + 1) * (M + 1) ≤ (2 * M) ^ 3 := by
    have haux : 2 * M + 1 ≤ (2 * M) ^ 2 := by nlinarith
    calc
      _ ≤ (2 * M) ^ 2 * (2 * M) := Nat.mul_le_mul haux (by omega)
      _ = _ := by ring
  calc
    _ ≤ ((2 * M) ^ d) ^ (k + 2) * ((2 * M) ^ 3) ^ (d * d * d) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]

theorem complexityFloor : complexityFloorStatement.{u,v} := by
  intro k e A M hM
  constructor <;> intro h i j l
  · obtain ⟨q, hq, hheight⟩ := h i j l
    have hn : rationalHeight q ≤ ⌊M⌋₊ := by exact_mod_cast hheight
    exact ⟨q, hq, (Nat.le_floor_iff hM).mp hn⟩
  · obtain ⟨q, hq, hheight⟩ := h i j l
    have hn := (Nat.le_floor_iff hM).mpr hheight
    exact ⟨q, hq, by exact_mod_cast hn⟩

theorem modelCountFixedDimension : modelCountFixedDimensionStatement.{u,v} := by
  intro k d
  refine ⟨d * (k + 2) + 3 * (d * d * d), ?_⟩
  intro M hM
  have h0 : 0 ≤ M := by linarith
  have hm : 2 ≤ ⌊M⌋₊ := (Nat.le_floor_iff h0).mpr (by exact_mod_cast hM)
  obtain ⟨n, L, hL, hn⟩ := @representatives_power.{u,v} k d ⌊M⌋₊ hm
  refine ⟨n, L, hL, ?_⟩
  have hc : (n : ℝ) ≤ (2 * (⌊M⌋₊ : ℕ)) ^ (d * (k + 2) + 3 * (d * d * d)) := by
    exact_mod_cast hn
  exact hc.trans (by gcongr; exact Nat.floor_le h0)

private theorem log_two_mul_ge_one {M : ℝ} (hM : 2 ≤ M) :
    1 ≤ Real.log (2 * M) := by
  have hh := Real.log_le_log (show 0 < (2 : ℝ) * 2 by norm_num)
    (show (2 : ℝ) * 2 ≤ 2 * M by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hh
  linarith [Real.log_two_gt_d9]

theorem modelCount : modelCountStatement.{u,v} := by
  intro k
  refine ⟨4 + (k + 5), ?_⟩
  intro d M hM
  have h0 : 0 ≤ M := by linarith
  have hm : 2 ≤ ⌊M⌋₊ := (Nat.le_floor_iff h0).mpr (by exact_mod_cast hM)
  obtain ⟨n, L, hL, hn⟩ := @representatives_power.{u,v} k d ⌊M⌋₊ hm
  refine ⟨n, L, hL, ?_⟩
  let t := 1 + (d : ℝ) + Real.log (2 * (M : ℝ))
  have hlo := log_two_mul_ge_one hM
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd : (d : ℝ) ≤ t := by dsimp [t]; linarith
  have hlog : Real.log (2 * (M : ℝ)) ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hk : (k : ℝ) + 5 ≤ t ^ (k + 5) := by
    have hn : k + 5 ≤ 2 ^ (k + 5) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hs : (k : ℝ) + 5 ≤ (2 : ℝ) ^ (k + 5) := by exact_mod_cast hn
    exact hs.trans (by gcongr)
  have hpow : t ≤ t ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have hcube : (d : ℝ) * (d : ℝ) * d ≤ t ^ 3 := by
    rw [pow_succ, pow_two]
    gcongr
  have hcoef : (d : ℝ) * ((k : ℝ) + 2) + 3 * ((d : ℝ) * (d : ℝ) * d) ≤
      t ^ 3 * ((k : ℝ) + 5) := by
    calc
      _ ≤ t ^ 3 * ((k : ℝ) + 2) + 3 * t ^ 3 := by gcongr; exact hd.trans hpow
      _ = _ := by ring
  have hf : (n : ℝ) ≤ (2 * (⌊M⌋₊ : ℕ)) ^ (d * (k + 2) + 3 * (d * d * d)) := by
    exact_mod_cast hn
  have hn' : (n : ℝ) ≤ (2 * M) ^ (d * (k + 2) + 3 * (d * d * d)) :=
    hf.trans (by gcongr; exact Nat.floor_le h0)
  refine hn'.trans ?_
  rw [← Real.exp_log (show 0 < 2 * M by linarith), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  calc
    _ ≤ (t ^ 3 * ((k : ℝ) + 5)) * t := by gcongr
    _ ≤ (t ^ 3 * t ^ (k + 5)) * t := by gcongr
    _ = t ^ (4 + (k + 5)) := by rw [← pow_add, ← pow_succ]; congr 1; omega
    _ = _ := by simp [t]


open private basis_respectsFiltration chainDistance_le_stepCost quotientDistance_le
  quotientDistance_nonneg exp_neg_eq_inv orderedChart_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem boundedMap_lipschitz {ι : Type} [Fintype ι] {e R D C : ℕ}
    {f : (ι → ℝ) → Fin e → ℝ} (hf : ChartSpec.BoundedMap e R D C f) :
    ∀ x y, ‖x‖ ≤ (R : ℝ) → ‖y‖ ≤ (R : ℝ) →
      ‖f x - f y‖ ≤ (GridsSpec.budget e R C : ℝ) * ‖x - y‖ := by
  classical
  obtain ⟨_, _, _, _, _, h⟩ := hf
  intro x y hx hy
  let S := Metric.closedBall (0 : ι → ℝ) (R : ℝ)
  have H (z : ι → ℝ) (hz : z ∈ S) :
      ∃ L, HasFDerivAt f L z ∧ ‖L‖ ≤ (GridsSpec.budget e R C : ℝ) :=
    (h z (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz)).2
  choose L hL hn using H
  let J (z : ι → ℝ) : (ι → ℝ) →L[ℝ] (Fin e → ℝ) :=
    if hz : z ∈ S then L z hz else 0
  have hJ : ∀ z ∈ S, HasFDerivWithinAt f (J z) S z := by
    intro z hz
    simpa only [J, dite_eq_left hz] using (hL z hz).hasFDerivWithinAt (s := S)
  have hJn : ∀ z ∈ S, ‖J z‖ ≤ (GridsSpec.budget e R C : ℝ) := by
    intro z hz
    simpa only [J, dite_eq_left hz] using hn z hz
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hJ hJn (convex_closedBall ..)
    (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hy)
    (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx)

private theorem budget_nonzero (e R C : ℕ) (hR : 1 ≤ R) :
    1 ≤ GridsSpec.budget e R C := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  exact Nat.one_le_pow _ _ (by positivity)

private theorem rationalBasis_mono {N : NilpotentLieGroup.{u,v}} {e R S : ℕ}
    {b : Module.Basis (Fin e) ℝ N.Algebra} (hb : ChartSpec.RationalBasis b R) (h : R ≤ S) :
    ChartSpec.RationalBasis b S := fun i j l =>
  let ⟨q, hq, hn⟩ := hb i j l
  ⟨q, hq, hn.trans (by exact_mod_cast h)⟩

private theorem pow_add_bound {t : ℝ} (ht : 2 ≤ t) (a b : ℕ) :
    t ^ a + t ^ b ≤ t ^ (a + b + 1) := by
  have h1 : 1 ≤ t := by linarith
  calc
    _ ≤ t ^ (a + b) + t ^ (a + b) := add_le_add
      (pow_le_pow_right₀ h1 (by omega)) (pow_le_pow_right₀ h1 (by omega))
    _ = 2 * t ^ (a + b) := by ring
    _ ≤ _ := by rw [pow_succ, mul_comm (2 : ℝ)]; gcongr

private theorem mul_exp_bound {t x y : ℝ} {a b : ℕ} (ht : 2 ≤ t)
    (hx : x ≤ Real.exp (t ^ a)) (hy : y ≤ Real.exp (t ^ b)) (hy0 : 0 ≤ y) :
    x * y ≤ Real.exp (t ^ (a + b + 1)) := by
  calc
    _ ≤ Real.exp (t ^ a) * Real.exp (t ^ b) :=
      mul_le_mul hx hy hy0 (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (pow_add_bound ht a b)

private theorem add_exp_bound {t x y : ℝ} {a b : ℕ} (ht : 2 ≤ t)
    (hx : x ≤ Real.exp (t ^ a)) (hy : y ≤ Real.exp (t ^ b)) :
    x + y ≤ Real.exp (t ^ (a + b + 1)) := by
  have h1 : 1 ≤ t := by linarith
  have hex (c : ℕ) : 2 ≤ Real.exp (t ^ c) :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (one_le_pow₀ h1))
  calc
    _ ≤ Real.exp (t ^ a) + Real.exp (t ^ b) := add_le_add hx hy
    _ ≤ Real.exp (t ^ a) * Real.exp (t ^ b) := by
      nlinarith [hex a, hex b, mul_nonneg (sub_nonneg.mpr (hex a)) (sub_nonneg.mpr (hex b))]
    _ ≤ _ := mul_exp_bound ht le_rfl le_rfl (Real.exp_pos _).le

private theorem orderedBox_lipschitz :
    ∀ k, ∃ C : ℕ, ∀ (e M : ℕ) (A : Model.{u,v} k e) (t : ℝ),
      2 ≤ t → (e : ℝ) ≤ t → (M : ℝ) ≤ Real.exp t →
      2 ≤ M → A.HasComplexity M →
      ∃ K : ℝ, 1 ≤ K ∧ K ≤ Real.exp (t ^ C) ∧
        ∀ x y : Fin e → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
          A.basis.quotientDistance
            (QuotientGroup.mk (orderedExponential (fun i => A.basis.basis i) x))
            (QuotientGroup.mk (orderedExponential (fun i => A.basis.basis i) y))
          ≤ K * ‖x - y‖ := by
  intro k
  obtain ⟨_, C, hChart⟩ := Chart.coordinateChanges.{u,v} k k
  obtain ⟨_, D, hMul⟩ := Chart.multiplication.{u,v} k
  obtain ⟨a, ha⟩ := Grids.budget.2.2 C 1 1
  obtain ⟨b, hb⟩ := Grids.budget.2.2 D 1 (a + 2)
  obtain ⟨c, hc⟩ := Grids.budget.2.2 C 1 (a + 2 + b + 1)
  refine ⟨a + b + 1 + c + 1, ?_⟩
  intro e M A t ht he hMt hM hA
  let N := A.group
  let B := A.basis
  let V := B.basis
  let E := orderedExponential (fun i => V i)
  let P := fun x => ChartSpec.logCoords V (E x)
  have hn := modelClass A
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hflag := basis_respectsFiltration B
  obtain ⟨_, _, _, hP, _, _, _⟩ := hChart N e M A.space.toFilteredLieGroup V hn hM1 hA hflag
  let H₁ := GridsSpec.budget e M C
  let R := M + H₁
  have hR : M ≤ R := Nat.le_add_right ..
  have hR1 := hM1.trans hR
  have hRbound : (R : ℝ) ≤ Real.exp (t ^ (a + 2)) := by
    push_cast [R]
    rw [show a + 2 = 1 + a + 1 by omega]
    exact add_exp_bound ht (by simpa using hMt) (ha t e M ht hM1 (by simpa using he) (by simpa using hMt))
  have hVR := rationalBasis_mono hA hR
  obtain ⟨hU, _⟩ := hMul N e R V hn hR1 hVR
  let H₂ := GridsSpec.budget e R D
  let S := R + H₂
  have hS : R ≤ S := Nat.le_add_right ..
  have hS1 := hR1.trans hS
  have hSbound : (S : ℝ) ≤ Real.exp (t ^ (a + 2 + b + 1)) := by
    push_cast [S]
    exact add_exp_bound ht hRbound (hb t e R ht hR1 (by simpa using he) hRbound)
  obtain ⟨O, hOP, _, _, hO, _, _⟩ :=
    hChart N e S A.space.toFilteredLieGroup V hn hS1 (rationalBasis_mono hVR hS) hflag
  let H₃ := GridsSpec.budget e S C
  let K : ℝ := (H₁ : ℝ) * H₂ * H₃
  have h1 : 1 ≤ (H₁ : ℝ) := by exact_mod_cast budget_nonzero e M C hM1
  have h2 : 1 ≤ (H₂ : ℝ) := by exact_mod_cast budget_nonzero e R D hR1
  have h3 : 1 ≤ (H₃ : ℝ) := by exact_mod_cast budget_nonzero e S C hS1
  refine ⟨K, by dsimp [K]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3,
    ?_, ?_⟩
  · exact mul_exp_bound ht
      (mul_exp_bound ht (ha t e M ht hM1 (by simpa using he) (by simpa using hMt))
        (hb t e R ht hR1 (by simpa using he) hRbound) (by positivity))
      (hc t e S ht hS1 (by simpa using he) hSbound) (by positivity)
  intro x y hx hy
  have hPsize (z : Fin e → ℝ) (hz : ‖z‖ ≤ 1) : ‖P z‖ ≤ (H₁ : ℝ) := by
    obtain ⟨_, _, _, _, _, h⟩ := hP
    exact (h z (hz.trans hM1r)).1
  let w (z z' : Fin e → ℝ) (i : Fin 2 × Fin e) :=
    if i.1 = 0 then P z i.2 else - P z' i.2
  let U (w : Fin 2 × Fin e → ℝ) :=
    ChartSpec.logCoords V
      (N.exp (ChartSpec.fromCoords V (fun i => w (0, i))) *
        N.exp (ChartSpec.fromCoords V (fun i => w (1, i))))
  have hWsize (z z' : Fin e → ℝ) (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
      ‖w z z'‖ ≤ (R : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have hr : (H₁ : ℝ) ≤ R := by exact_mod_cast Nat.le_add_left H₁ M
    by_cases hi : i.1 = 0
    · simpa [w, hi] using ((norm_le_pi_norm (P z) i.2).trans (hPsize z hz)).trans hr
    · simpa [w, hi] using ((norm_le_pi_norm (P z') i.2).trans (hPsize z' hz')).trans hr
  have hWdiff : ‖w x y - w y y‖ ≤ ‖P x - P y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    by_cases hi : i.1 = 0
    · simpa [w, hi] using norm_le_pi_norm (P x - P y) i.2
    · simp [w, hi]
  have hUeq (z z' : Fin e → ℝ) :
      U (w z z') = ChartSpec.logCoords V (E z * (E z')⁻¹) := by
    have hpos (q : Fin e → ℝ) : ChartSpec.fromCoords V (P q) = N.log (E q) :=
      V.sum_repr _
    have hneg : ChartSpec.fromCoords V (fun i => -P z' i) = - N.log (E z') := by
      rw [← hpos z']
      simp only [ChartSpec.fromCoords, neg_smul, Finset.sum_neg_distrib]
    have hh := (Bch.diffeomorphism N).2.1
    have w₀ : (fun i => w z z' (0, i)) = P z := by funext i; rfl
    have w₁ : (fun i => w z z' (1, i)) = fun i => -P z' i := by funext i; rfl
    dsimp only [U]
    rw [w₀, w₁, hpos, hneg, exp_neg_eq_inv, hh _, hh _]
  have hUsize (z z' : Fin e → ℝ) (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
      ‖U (w z z')‖ ≤ (S : ℝ) := by
    obtain ⟨_, _, _, _, _, h⟩ := hU
    exact ((h (w z z') (hWsize z z' hz hz')).1).trans
      (by exact_mod_cast Nat.le_add_left H₂ R)
  have hOrder (g : N.G) : O (ChartSpec.logCoords V g) = B.orderedChart g := by
    have h := hOP (B.orderedChart g)
    change O (ChartSpec.logCoords V (B.orderedChart.symm (B.orderedChart g))) = _ at h
    rwa [B.orderedChart.symm_apply_apply] at h
  calc
    _ ≤ B.chainDistance (E x) (E y) := quotientDistance_le B _ _
    _ ≤ B.stepCost (E x) (E y) := chainDistance_le_stepCost B _ _
    _ ≤ ‖O (U (w x y)) - O (U (w y y))‖ := by
      rw [hUeq, hUeq, mul_inv_cancel, hOrder, hOrder]
      rw [orderedChart_one B, sub_zero]
      exact min_le_left ..
    _ ≤ (H₃ : ℝ) * ‖U (w x y) - U (w y y)‖ :=
      boundedMap_lipschitz hO _ _ (hUsize x y hx hy) (hUsize y y hy hy)
    _ ≤ (H₃ : ℝ) * (H₂ * ‖w x y - w y y‖) := by
      gcongr
      exact boundedMap_lipschitz hU _ _ (hWsize x y hx hy) (hWsize y y hy hy)
    _ ≤ (H₃ : ℝ) * (H₂ * ‖P x - P y‖) := by gcongr
    _ ≤ (H₃ : ℝ) * (H₂ * (H₁ * ‖x - y‖)) := by
      gcongr
      exact boundedMap_lipschitz hP _ _ (hx.trans hM1r) (hy.trans hM1r)
    _ = K * ‖x - y‖ := by dsimp [K]; ring


private theorem observable_lipschitz {k e : ℕ} {M : ℝ} {A : Model.{u,v} k e}
    {F : A.space.Quotient → ℂ} (hF : Observable A M F) :
    ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * A.basis.quotientDistance x y := by
  intro x y
  obtain ⟨c, hc, h⟩ := hF.2.1
  let S := { C : ℝ | 0 ≤ C ∧ ∀ z w, ‖F z - F w‖ ≤ C * A.basis.quotientDistance z w }
  have hSne : S.Nonempty := ⟨c, hc, h⟩
  have hsup : 0 ≤ ⨆ z, ‖F z‖ :=
    (norm_nonneg (F x)).trans (le_ciSup (f := fun z => ‖F z‖)
      ⟨1, fun _ ⟨z, hz⟩ => hz ▸ hF.1 z⟩ x)
  have hinf : sInf S ≤ (M : ℝ) := by
    have hh := hF.2.2
    change (⨆ z, ‖F z‖) + sInf S ≤ (M : ℝ) at hh
    linarith
  rcases (quotientDistance_nonneg A.basis x y).eq_or_lt with heq | hd
  · simpa [← heq] using h x y
  · apply (div_le_iff₀ hd).mp
    exact (le_csInf hSne (fun C hC => (div_le_iff₀ hd).mpr (hC.2 x y))).trans hinf

private def meshIndex (q : ℕ) {x : ℝ} (hx : x ≤ 1) : Fin (q + 1) :=
  ⟨⌊(q : ℝ) * x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    simpa using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg q)))⟩

private theorem meshIndex_near {q : ℕ} (hq : 0 < q) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |x - ((meshIndex q h1).val : ℝ) / q| ≤ 1 / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  change |x - (⌊(q : ℝ) * x⌋₊ : ℝ) / q| ≤ 1 / (q : ℝ)
  have hle := Nat.floor_le (show 0 ≤ (q : ℝ) * x by positivity)
  have hlt := Nat.lt_floor_add_one ((q : ℝ) * x)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hqr).mpr (by linarith)))]
  apply (le_div_iff₀ hqr).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqr.ne']
  linarith

private def valueIndex (r : ℕ) {x : ℝ} (h : x ≤ 1) : Fin (2 * r + 1) :=
  ⟨⌊(r : ℝ) * (x + 1)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr h)]))⟩

private theorem valueIndex_diff {r : ℕ} (hr : 0 < r) {x y : ℝ}
    (hx : -1 ≤ x) (hy : -1 ≤ y) {hx' : x ≤ 1} {hy' : y ≤ 1}
    (h : valueIndex r hx' = valueIndex r hy') :
    |x - y| ≤ 1 / (r : ℝ) := by
  have hEq := congrArg Fin.val h
  change ⌊(r : ℝ) * (x + 1)⌋₊ = ⌊(r : ℝ) * (y + 1)⌋₊ at hEq
  have hx0 : 0 ≤ x + 1 := by linarith
  have hy0 : 0 ≤ y + 1 := by linarith
  have h1 := Nat.floor_le (show 0 ≤ (r : ℝ) * (x + 1) by positivity)
  have h2 := Nat.lt_floor_add_one ((r : ℝ) * (x + 1))
  have h3 := Nat.floor_le (show 0 ≤ (r : ℝ) * (y + 1) by positivity)
  have h4 := Nat.lt_floor_add_one ((r : ℝ) * (y + 1))
  rw [hEq] at h1 h2
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply (le_div_iff₀ hr').mpr
  rw [← abs_of_nonneg hr'.le, ← abs_mul, abs_le]
  constructor <;> linarith

private theorem observableNet_card {k e : ℕ} (A : Model.{u,v} k e)
    {M ζ K : ℝ} (hζ : 0 < ζ) (hK : 1 ≤ K) (hM : 2 ≤ M)
    (hChart : ∀ x y : Fin e → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      A.basis.quotientDistance
        (QuotientGroup.mk (orderedExponential (fun i => A.basis.basis i) x))
        (QuotientGroup.mk (orderedExponential (fun i => A.basis.basis i) y))
      ≤ K * ‖x - y‖) :
    let q := ⌈4 * (M : ℝ) * K / ζ⌉₊
    let r := ⌈4 / ζ⌉₊
    ∃ (n : ℕ) (L : Fin n → A.space.Quotient → ℂ),
      (∀ j, Observable A M (L j)) ∧
      (∀ F, Observable A M F → ∃ j : Fin n, ∀ x, ‖F x - L j x‖ ≤ ζ) ∧
      n ≤ ((2 * r + 1) * (2 * r + 1)) ^ ((q + 1) ^ e) := by
  classical
  intro q r
  let E := orderedExponential (fun i => A.basis.basis i)
  let P : (Fin e → ℝ) → A.space.Quotient := fun x => QuotientGroup.mk (E x)
  have hq : 0 < q := Nat.ceil_pos.mpr (show 0 < 4 * (M : ℝ) * K / ζ by positivity)
  have hr : 0 < r := Nat.ceil_pos.mpr (show 0 < 4 / ζ by positivity)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  let Grid := Fin e → Fin (q + 1)
  let sample (g : Grid) (i : Fin e) : ℝ := (g i).val / (q : ℝ)
  have hsample (g : Grid) : ‖sample g‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [sample]; positivity)]
    apply (div_le_iff₀ hqr).mpr
    have hi : (g i).val ≤ q := Nat.le_of_lt_succ (g i).isLt
    simpa using (show ((g i).val : ℝ) ≤ (q : ℝ) by exact_mod_cast hi)
  have hCover (y : A.space.Quotient) :
      ∃ g : Grid, A.basis.quotientDistance y (P (sample g)) ≤ K * (1 / (q : ℝ)) := by
    obtain ⟨z, ⟨hz, hzy⟩, _⟩ := HaarBox.uniqueRepresentatives A.basis y
    obtain ⟨x, hx, rfl⟩ := hz
    have hi (i : Fin e) : x i ∈ Set.Ico (0 : ℝ) 1 := hx i (Set.mem_univ i)
    let g : Grid := fun i => meshIndex q (hi i).2.le
    have hnorm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hi i).1]
      exact (hi i).2.le
    refine ⟨g, ?_⟩
    rw [← hzy]
    refine (hChart x (sample g) hnorm (hsample g)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sample, g] using
        meshIndex_near hq (hi i).1 (hi i).2.le
  let Ob := {F : A.space.Quotient → ℂ // Observable A M F}
  let Codes := Grid → Fin (2 * r + 1) × Fin (2 * r + 1)
  let label (F : Ob) (g : Grid) : Fin (2 * r + 1) × Fin (2 * r + 1) :=
    let z := F.val (P (sample g))
    let hRe := (abs_le.mp ((Complex.abs_re_le_norm z).trans (F.property.1 _))).2
    let hIm := (abs_le.mp ((Complex.abs_im_le_norm z).trans (F.property.1 _))).2
    (valueIndex r hRe, valueIndex r hIm)
  have hsampleDiff {F G : Ob} (heq : label F = label G) (g : Grid) :
      ‖F.val (P (sample g)) - G.val (P (sample g))‖ ≤ 2 / (r : ℝ) := by
    let f := F.val (P (sample g))
    let b := G.val (P (sample g))
    have hf := F.property.1 (P (sample g))
    have hb := G.property.1 (P (sample g))
    have fre := abs_le.mp ((Complex.abs_re_le_norm f).trans hf)
    have bre := abs_le.mp ((Complex.abs_re_le_norm b).trans hb)
    have fim := abs_le.mp ((Complex.abs_im_le_norm f).trans hf)
    have bim := abs_le.mp ((Complex.abs_im_le_norm b).trans hb)
    have hre : |f.re - b.re| ≤ 1 / (r : ℝ) :=
      valueIndex_diff hr fre.1 bre.1 (hx' := fre.2) (hy' := bre.2)
        (congrArg (fun c => (c g).1) heq)
    have him : |f.im - b.im| ≤ 1 / (r : ℝ) :=
      valueIndex_diff hr fim.1 bim.1 (hx' := fim.2) (hy' := bim.2)
        (congrArg (fun c => (c g).2) heq)
    calc
      ‖f - b‖ ≤ |f.re - b.re| + |f.im - b.im| := by
        simpa only [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (f - b)
      _ ≤ _ := (add_le_add hre him).trans_eq (by ring)
  have hNear {F G : Ob} (heq : label F = label G) (y : A.space.Quotient) :
      ‖F.val y - G.val y‖ ≤ ζ := by
    obtain ⟨g, hg⟩ := hCover y
    let z := P (sample g)
    have hF := (observable_lipschitz F.property y z).trans (mul_le_mul_of_nonneg_left hg hM0)
    have hG := (observable_lipschitz G.property y z).trans (mul_le_mul_of_nonneg_left hg hM0)
    have hq_bound : (M : ℝ) * (K * (1 / (q : ℝ))) ≤ ζ / 4 := by
      have hc := Nat.le_ceil (4 * (M : ℝ) * K / ζ)
      have ha := (div_le_iff₀ hζ).mp hc
      have hh : (M : ℝ) * K / (q : ℝ) ≤ ζ / 4 := (div_le_iff₀ hqr).mpr (by linarith)
      convert hh using 1
      ring
    have hr_bound : 2 / (r : ℝ) ≤ ζ / 2 := by
      have hc := Nat.le_ceil (4 / ζ)
      have ha := (div_le_iff₀ hζ).mp hc
      exact (div_le_iff₀ hrr).mpr (by linarith)
    calc
      ‖F.val y - G.val y‖ ≤ ‖F.val y - F.val z‖ +
          (‖F.val z - G.val z‖ + ‖G.val y - G.val z‖) := by
        simpa only [dist_eq_norm] using
          (dist_triangle (F.val y) (F.val z) (G.val y)).trans
            (add_le_add (le_refl _) (dist_triangle_right (F.val z) (G.val y) (G.val z)))
      _ ≤ ζ := by linarith [hF.trans hq_bound, hG.trans hq_bound, (hsampleDiff heq g).trans hr_bound]
  let R := Set.range label
  let n := Fintype.card R
  let eqv := Fintype.equivFin R
  let rep (x : R) : Ob := x.property.choose
  have hrep (x : R) : label (rep x) = x.val := x.property.choose_spec
  refine ⟨n, fun j => (rep (eqv.symm j)).val, fun j => (rep (eqv.symm j)).property, ?_, ?_⟩
  · intro F hF
    let f : Ob := ⟨F, hF⟩
    let x : R := ⟨label f, f, rfl⟩
    obtain ⟨j, hj⟩ := eqv.symm.surjective x
    exact ⟨j, hNear (F := f) ((hrep _).trans (congrArg Subtype.val hj)).symm⟩
  · simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Grid, Codes] using
      (Fintype.card_le_of_injective (fun x : R => (x.val : Codes)) Subtype.val_injective)

theorem observableNet : observableNetStatement.{u,v} := by
  intro k
  obtain ⟨C, hK⟩ := orderedBox_lipschitz.{u,v} k
  refine ⟨(C + 6 + 1) + 7 + 1, ?_⟩
  intro d M hM e he A hA ζ hζ hζ1
  let U := 2 * (M : ℝ) / ζ
  let t := 1 + (d : ℝ) + Real.log U
  have hM0 : 0 ≤ M := by linarith
  have hM' : 2 ≤ ⌊M⌋₊ := (Nat.le_floor_iff hM0).mpr (by exact_mod_cast hM)
  have hU0 : 0 < U := by dsimp [U]; positivity
  have hU : 2 * (M : ℝ) ≤ U := by
    apply (le_div_iff₀ hζ).mpr
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) (sub_nonneg.mpr hζ1)]
  have hlog : 1 ≤ Real.log U :=
    (log_two_mul_ge_one hM).trans (Real.log_le_log (by positivity) hU)
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have hdt : (d : ℝ) ≤ t := by dsimp [t]; linarith
  have het : (e : ℝ) ≤ t := (by exact_mod_cast he : (e : ℝ) ≤ d).trans hdt
  have htExp : U ≤ Real.exp t := by
    rw [← Real.exp_log hU0]
    exact Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  have hMt : (M : ℝ) ≤ Real.exp t := (by linarith : (M : ℝ) ≤ U).trans htExp
  obtain ⟨K, hK1, hKbound, hChart⟩ :=
    hK e ⌊M⌋₊ A t ht het ((Nat.floor_le hM0).trans hMt) hM' hA
  let q := ⌈4 * (M : ℝ) * K / ζ⌉₊
  let r := ⌈4 / ζ⌉₊
  obtain ⟨n, L, hL, hNear, hn⟩ := observableNet_card A hζ hK1 hM hChart
  change n ≤ ((2 * r + 1) * (2 * r + 1)) ^ ((q + 1) ^ e) at hn
  refine ⟨n, L, hL, hNear, ?_⟩
  have hexp3 : 3 ≤ Real.exp (t ^ 1) := by
    rw [pow_one]
    linarith [Real.add_one_le_exp t]
  have hexp2 : 2 ≤ Real.exp (t ^ 1) := by linarith
  have hUt : U ≤ Real.exp (t ^ 1) := by simpa using htExp
  have h2U : 2 * U ≤ Real.exp (t ^ 3) := mul_exp_bound ht hexp2 hUt hU0.le
  have hq : ((q + 1 : ℕ) : ℝ) ≤ Real.exp (t ^ (C + 6)) := by
    have hq' := (Nat.ceil_lt_add_one (show 0 ≤ 4 * (M : ℝ) * K / ζ by positivity)).le
    have hq'' : ((q + 1 : ℕ) : ℝ) ≤ (2 * U) * K + 2 := by
      push_cast
      change (q : ℝ) ≤ _ at hq'
      rw [show 2 * U * K = 4 * (M : ℝ) * K / ζ by dsimp [U]; ring]
      linarith
    have hh := mul_exp_bound ht h2U hKbound (show 0 ≤ K by linarith)
    have hsum := add_exp_bound ht hh hexp2
    exact hq''.trans (by convert hsum using 3; omega)
  have hr : ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (t ^ 5) := by
    have hr' := (Nat.ceil_lt_add_one (show 0 ≤ 4 / ζ by positivity)).le
    have hr'' : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * U + 3 := by
      push_cast
      change (r : ℝ) ≤ _ at hr'
      have aux : 8 / ζ ≤ 2 * U := by
        dsimp [U]
        rw [← mul_div_assoc]
        gcongr
        linarith
      have aux' : 2 * (4 / ζ) ≤ 2 * U := by
        convert aux using 1
        ring
      linarith only [hr', aux']
    exact hr''.trans (add_exp_bound ht h2U hexp3)
  have hGrid : (((q + 1) ^ e : ℕ) : ℝ) ≤ Real.exp (t ^ (C + 6 + 1)) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hq e).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ t * t ^ (C + 6) := by gcongr
      _ = _ := (pow_succ' t (C + 6)).symm
  have hVal : 2 * Real.log ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (t ^ 7) := by
    have hpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    have hlog' := Real.log_le_sub_one_of_pos hpos
    exact (show 2 * Real.log ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * ((2 * r + 1 : ℕ) : ℝ)
      by linarith).trans (mul_exp_bound ht hexp2 hr hpos.le)
  by_cases hn0 : n = 0
  · simp [hn0, (Real.exp_pos _).le]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hh := Real.log_le_log hnpos (show (n : ℝ) ≤
      ((((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ))) ^ ((q + 1) ^ e) by exact_mod_cast hn)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hh
  rw [← two_mul] at hh
  change Real.log (n : ℝ) ≤ Real.exp (t ^ ((C + 6 + 1) + 7 + 1))
  exact hh.trans (mul_exp_bound (t := t) (a := C + 6 + 1) (b := 7) ht hGrid hVal
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)))


/-- The consecutive basis vectors spanning a layer give its actual dimension. -/
theorem layerDimension {k e : ℕ} (A : Model.{u,v} k e) (i : ℕ) :
    Module.finrank ℝ (basisTail (fun j => A.basis.basis j) (A.layerStart i)) =
      e - A.layerStart i := by
  let j := A.layerStart i
  have hj : j ≤ e := (layerStart_spec A i).1
  let idx (l : Fin (e - j)) : Fin e := ⟨j + l.val, by have := l.isLt; omega⟩
  have hinj : Function.Injective idx := by
    intro x y h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change j + x.val = j + y.val at hv
    omega
  have hr : Set.range (fun l => A.basis.basis (idx l)) =
      A.basis.basis '' {l : Fin e | j ≤ l.val} := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨idx l, Nat.le_add_right .., rfl⟩
    · rintro ⟨l, hl, rfl⟩
      change j ≤ l.val at hl
      let l' : Fin (e - j) := ⟨l.val - j, by have := l.isLt; omega⟩
      have hidx : idx l' = l := Fin.ext (by change j + (l.val - j) = l.val; omega)
      exact ⟨l', congrArg A.basis.basis hidx⟩
  have hlin := A.basis.basis.linearIndependent.comp idx hinj
  change Module.finrank ℝ (Submodule.span ℝ (A.basis.basis '' {l : Fin e | j ≤ l.val})) =
    e - j
  rw [← hr]
  exact (finrank_span_eq_card hlin).trans (Fintype.card_fin _)

/-- Equality of the layer dimensions can be used directly to identify models. -/
theorem identificationOfDimensions {k e : ℕ} (A B : Model.{u,v} k e)
    (hbracket : ∀ i j l : Fin e,
      A.basis.basis.repr ⁅A.basis.basis i, A.basis.basis j⁆ l =
        B.basis.basis.repr ⁅B.basis.basis i, B.basis.basis j⁆ l)
    (hdim : ∀ i : Fin (k + 1),
      Module.finrank ℝ (basisTail (fun j => A.basis.basis j) (A.layerStart i)) =
        Module.finrank ℝ (basisTail (fun j => B.basis.basis j) (B.layerStart i))) :
    Nonempty (Identification A B) :=
  identification A B ⟨hbracket, fun i => by
    have hh := hdim i
    rw [layerDimension A, layerDimension B] at hh
    have ha := (layerStart_spec A i).1
    have hb := (layerStart_spec B i).1
    omega⟩

end LocalUniformity.FiniteModels

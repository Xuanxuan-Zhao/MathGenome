import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMinimal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMinimalPairCoordinates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMinimalShiftIsotropy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvMinimal

open InvMinimalSpec InvPairSpec InvPolySpec InvSizeSpec InvVerticalSpec
open InvMinimalPairCoordinatesSpec
open InvHitsSpec (InBox)
open InvMinimalShiftIsotropy (unitIndex unitIndex_degree exists_unitIndex_of_degree_one
  monomial_unitIndex sum_linear_indices linearMonomialCoefficient controlledKernelApproximation)
open scoped BigOperators Matrix

universe u v

open private idealProjection from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open private law_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial
open private nested_mem_layer controlled_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
open private q_square_le mem_box coefficients_ext from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
open private matrixExponent controlled_section q_le small_mono matrix_height_mul realMap_mul
  small_map q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private height_abs height_mono power_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private monomial_zero_away from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel
open private rj_mono rj_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMinimalShiftIsotropy
open private firstCoordinates firstCoordinates_kernel from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMinimalPairCoordinates

/-- Conjugation in two-step exponential coordinates. -/
private theorem twoStep_conj {E : Type u} [LieRing E] [LieAlgebra ℝ E]
    (h : ∀ (a b c : E), ⁅⁅a, b⁆, c⁆ = 0) (a x : E) :
    BchPolynomialSpec.lawValue 2 (BchPolynomialSpec.lawValue 2 (-a) x) a =
      x - ⁅a, x⁆ := by
  have hz : ⁅⁅a, x⁆, a⁆ = 0 := h a x a
  have ha : ⁅x, a⁆ = -⁅a, x⁆ := (lie_skew x a).symm
  simp only [law_two, neg_lie, add_lie, smul_lie, hz, lie_self, neg_zero,
    smul_zero, zero_add, add_zero, ha]
  module

theorem offDiagonal : offDiagonalStatement.{u,v} := by
  intro N s J a γ gh gn gnh hs hJ hgh hadd
  let I := offDiagonalIdeal N J
  let p := idealProjection I
  change p (N.log (a⁻¹ * gnh * γ⁻¹) - N.log gn) =
    p (N.log gnh - N.log gh - N.log gn) +
      ⁅(2 : ℝ)⁻¹ • p (N.log gh) - p (N.log a), p (N.log gn)⁆
  have hp : Function.Surjective p := Quot.mk_surjective
  have kill (x y : N.Algebra) (hy : y ∈ J) : p ⁅x, y⁆ = 0 := by
    change (LieSubmodule.Quotient.mk' I) ⁅x, y⁆ = 0
    exact (LieSubmodule.Quotient.mk_eq_zero I).mpr
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy)
  have bracket_mem (x y : N.Algebra) : ⁅x, y⁆ ∈ J := by
    apply hJ
    change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have triple (a b c : N.Algebra ⧸ I) : ⁅⁅a, b⁆, c⁆ = 0 := by
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    obtain ⟨z, rfl⟩ := hp c
    rw [← LieHom.map_lie, ← LieHom.map_lie, ← lie_skew (⁅x, y⁆) z, map_neg, kill _ _ (bracket_mem x y),
      neg_zero]
  have hc : LieModule.lowerCentralSeries ℝ (N.Algebra ⧸ I) (N.Algebra ⧸ I) 2 = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq 2 hp, LieIdeal.map_eq_bot_iff]
    change ⁅(⊤ : LieIdeal ℝ N.Algebra), N.lowerCentral 2⁆ ≤ p.ker
    intro x hx
    apply LieHom.mem_ker.mpr
    change LieSubmodule.Quotient.mk' I x = 0
    exact (LieSubmodule.Quotient.mk_eq_zero I).mpr (LieSubmodule.mono_lie le_rfl hJ hx)
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let z (g : N.G) := p (N.log g)
  have hmul (g h : N.G) : z (g * h) = BchPolynomialSpec.lawValue 2 (z g) (z h) := by
    unfold z
    rw [Bch.coordinateLaw N s hs]
    exact BchPolynomial.naturality s 2 hs' hc p _ _
  have hinv (g : N.G) : z g⁻¹ = -z g := by
    have h := Bch.integerPower N g (-1)
    simp only [NilpotentLieGroup.realPower, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, zpow_neg, zpow_one] at h
    unfold z
    rw [← h, (Bch.diffeomorphism N).1, map_neg]
  have hfactor : a⁻¹ * gnh * γ⁻¹ = a⁻¹ * (gnh * gh⁻¹) * a := by
    rw [hgh, mul_inv_rev]
    group
  have hcomm (g : N.G) : ⁅z g, z gnh - (z gh + z gn)⁆ = 0 := by
    suffices ⁅z g, p (N.log gnh - (N.log gh + N.log gn))⁆ = 0 by
      simpa only [z, map_sub, map_add] using this
    exact (LieHom.map_lie p (N.log g) _).symm.trans (kill _ _ hadd)
  have hcomm' (g : N.G) : ⁅z g, z gnh⁆ = ⁅z g, z gh⁆ + ⁅z g, z gn⁆ := by
    have h := hcomm g
    rwa [lie_sub, lie_add, sub_eq_zero] at h
  have hdiff : z (gnh * gh⁻¹) =
      z gnh - z gh + (2 : ℝ)⁻¹ • ⁅z gh, z gn⁆ := by
    rw [hmul, hinv, law_two, lie_neg, ← lie_skew (z gnh) (z gh), hcomm', lie_self,
      zero_add, neg_neg, sub_eq_add_neg]
  have hconj : z (a⁻¹ * gnh * γ⁻¹) = z (gnh * gh⁻¹) - ⁅z a, z (gnh * gh⁻¹)⁆ := by
    rw [hfactor, hmul, hmul, hinv, twoStep_conj triple]
  simp only [map_sub]
  change z (a⁻¹ * gnh * γ⁻¹) - z gn =
    z gnh - z gh - z gn + ⁅(2 : ℝ)⁻¹ • z gh - z a, z gn⁆
  rw [hconj, hdiff, lie_add, lie_sub, hcomm', lie_smul,
    ← lie_skew (z a) (⁅z gh, z gn⁆), triple, neg_zero, smul_zero, add_zero,
    sub_lie, smul_lie]
  abel


private def nested {E : Type*} [LieRing E] :
    (n : ℕ) → (Fin (n + 1) → E) → E
  | 0, X => X 0
  | n + 1, X => ⁅nested n (fun i => X i.castSucc), X (Fin.last (n + 1))⁆

private theorem nested_agrees (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (X : Fin (n + 1) → N.Algebra) :
    nested n X = (leftNestedBracket N (n + 1) X : N.Algebra) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⁅nested n _, _⁆ = ⁅(leftNestedBracket N (n + 1) _ : N.Algebra), _⁆
    rw [ih]

private theorem nested_map {E F : Type*} [LieRing E] [LieRing F]
    [LieAlgebra ℝ E] [LieAlgebra ℝ F] (f : E →ₗ⁅ℝ⁆ F)
    (n : ℕ) (X : Fin (n + 1) → E) :
    f (nested n X) = nested n (f ∘ X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nested, LieHom.map_lie, ih, Function.comp_def]

private theorem nested_sub_mem {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    (D : Submodule ℝ E) (n : ℕ) (W : Submodule ℝ E)
    (hbad : ∀ (X : Fin (n + 1) → E) j, X j ∈ D → nested n X ∈ W)
    (X Y : Fin (n + 1) → E) (h : ∀ j, X j - Y j ∈ D) :
    nested n X - nested n Y ∈ W := by
  induction n generalizing W with
  | zero => exact hbad (fun _ => X 0 - Y 0) 0 (h 0)
  | succ n ih =>
    let a := X (Fin.last (n + 1))
    let b := Y (Fin.last (n + 1))
    let f : E →ₗ[ℝ] E := -LieAlgebra.ad ℝ E a
    have hf (x : E) : f x = ⁅x, a⁆ := by
      change -⁅a, x⁆ = ⁅x, a⁆
      exact lie_skew x a
    have hrec := ih (W.comap f) (fun Z j hj => by
      change f (nested n Z) ∈ W
      rw [hf]
      simpa only [nested, Fin.snoc_castSucc, Fin.snoc_last] using
        hbad (Fin.snoc Z a) j.castSucc (by simpa only [Fin.snoc_castSucc] using hj))
      (fun i => X i.castSucc) (fun i => Y i.castSucc) (fun i => h i.castSucc)
    change f (nested n _ - nested n _) ∈ W at hrec
    rw [hf, sub_lie] at hrec
    have hlast := hbad (Fin.snoc (fun i => Y i.castSucc) (a - b)) (Fin.last _)
      (by simpa only [Fin.snoc_last] using h (Fin.last _))
    simp only [nested, Fin.snoc_castSucc, Fin.snoc_last, lie_sub] at hlast
    simp only [nested]
    convert W.add_mem hrec hlast using 1
    dsimp only [a, b]
    abel

private theorem lower_two_le_layer_two {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (D : BchSpec.LieFiltration N k) :
    (N.lowerCentral 2).toSubmodule ≤ (D.layer 2).toSubmodule := by
  change (LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1).toSubmodule ≤ _
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
  apply Submodule.span_le.mpr
  rintro _ ⟨x, -, y, -, rfl⟩
  exact D.bracket_mem 1 1 (by rw [D.layer_one]; trivial) (by rw [D.layer_one]; trivial)

private theorem weight_annihilates {N : NilpotentLieGroup.{u,v}} {k n : ℕ}
    (M : FilteredNilmanifold N k) (η : (N.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ)
    (hw : topCharacterWeight M (n + 1) η = n + 1)
    (X : Fin (n + 1) → N.Algebra) (j : Fin (n + 1))
    (hX : X j ∈ M.lieLayer 2) :
    η (leftNestedBracket N (n + 1) X) = 0 := by
  classical
  by_contra h
  let i : Fin (n + 1) → ℕ := fun l => 1 + if l = j then 1 else 0
  have hsum : ∑ l, i l = n + 2 := by simp [i, Finset.sum_add_distrib]
  let S := {w : ℕ | ∃ (a : Fin (n + 1) → ℕ) (Y : Fin (n + 1) → N.Algebra),
    (∀ l, 0 < a l ∧ Y l ∈ M.lieLayer (a l)) ∧
      w = ∑ l, a l ∧ η (leftNestedBracket N (n + 1) Y) ≠ 0}
  have hmem : n + 2 ∈ S := by
    refine ⟨i, X, fun l => ⟨by simp [i], ?_⟩, hsum.symm, h⟩
    by_cases hl : l = j
    · simpa [i, hl] using hX
    · simp [i, hl, FilteredLieGroup.lieLayer, M.toFilteredLieGroup.layer_one]
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hb : BddAbove S := by
    refine ⟨k, ?_⟩
    rintro _ ⟨a, Y, ha, rfl, hne⟩
    by_contra! hgt
    have hm := nested_mem_layer L n Y a (fun l => by
      change Y l ∈ (L.layer (a l) : Set N.Algebra)
      rw [(hL _).1]
      exact (ha l).2)
    rw [L.trivial _ hgt, LieSubalgebra.mem_bot] at hm
    apply hne
    rw [show leftNestedBracket N (n + 1) Y = 0 from Subtype.ext hm, map_zero]
  have hle := le_csSup hb hmem
  change n + 2 ≤ topCharacterWeight M (n + 1) η at hle
  omega

private theorem weight_congruence {N : NilpotentLieGroup.{u,v}} {k n : ℕ}
    (M : FilteredNilmanifold N k) (η : (N.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ)
    (hw : topCharacterWeight M (n + 1) η = n + 1)
    (X Y : Fin (n + 1) → N.Algebra)
    (h : ∀ j, X j - Y j ∈ M.lieLayer 2) :
    η (leftNestedBracket N (n + 1) X) = η (leftNestedBracket N (n + 1) Y) := by
  obtain ⟨D, hD⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let W := η.ker.map (N.lowerCentral (n + 1)).toSubmodule.subtype
  have hb (Z : Fin (n + 1) → N.Algebra) (j : Fin (n + 1))
      (hj : Z j ∈ (D.layer 2).toSubmodule) : nested n Z ∈ W :=
    ⟨leftNestedBracket N (n + 1) Z,
      weight_annihilates M η hw Z j (by
        change Z j ∈ M.toFilteredLieGroup.lieLayer 2
        rw [← (hD 2).1]
        exact hj), (nested_agrees N n Z).symm⟩
  have hd := nested_sub_mem (D.layer 2).toSubmodule n W hb X Y
    (fun j => by
      change X j - Y j ∈ (D.layer 2 : Set N.Algebra)
      rw [(hD 2).1]
      exact h j)
  obtain ⟨z, hz, hz'⟩ := hd
  have he : z = leftNestedBracket N (n + 1) X - leftNestedBracket N (n + 1) Y := by
    apply Subtype.ext
    change _ = (leftNestedBracket N (n + 1) X : N.Algebra) -
      (leftNestedBracket N (n + 1) Y : N.Algebra)
    simpa only [Submodule.subtype_apply, nested_agrees] using hz'
  change η z = 0 at hz
  rwa [he, map_sub, sub_eq_zero] at hz


private theorem nested_collapse {E : Type*} [LieRing E] (n : ℕ)
    (X : Fin (n + 2) → E) :
    nested n (Fin.cons ⁅X 0, X (0 : Fin (n + 1)).succ⁆
      (fun j => X j.succ.succ)) = nested (n + 1) X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nested, nested]
    congr 1
    · have hc : (fun j : Fin (n + 1) =>
          @Fin.cons (n + 1) (fun _ => E) ⁅X 0, X (0 : Fin (n + 2)).succ⁆
            (fun j : Fin (n + 1) => X j.succ.succ) j.castSucc) =
          @Fin.cons n (fun _ => E) ⁅X 0, X (0 : Fin (n + 1)).succ.castSucc⁆
            (fun j : Fin n => X j.succ.succ.castSucc) := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · rfl
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
          rfl
      rw [hc]
      exact ih (fun i => X i.castSucc)

private theorem nested_zero_head {E : Type*} [LieRing E] (n : ℕ)
    (X : Fin (n + 1) → E) (h : X 0 = 0) : nested n X = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [nested, ih (fun i => X i.castSucc) h, zero_lie]

theorem pairedClass : pairedClassStatement.{u,v} := by
  intro k s N R M S q η hs hS hq hker hη hw
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
  clear hs
  let C := (N.lowerCentral (n + 2)).toSubmodule
  have hfirst (x : N.Algebra) : x ∈ M.lieLayer 1 := by
    change N.exp x ∈ M.layer 1
    rw [M.layer_one]
    exact Subgroup.mem_top _
  obtain ⟨D, hD⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hz : (0 : N.Algebra) ∈ M.lieLayer 2 := by
    change (0 : N.Algebra) ∈ M.toFilteredLieGroup.lieLayer 2
    rw [← (hD 2).1]
    exact (D.layer 2).zero_mem
  have h2 (x : N.Algebra) (hx : x ∈ N.lowerCentral 2) : x ∈ M.lieLayer 2 := by
    change x ∈ M.toFilteredLieGroup.lieLayer 2
    rw [← (hD 2).1]
    exact lower_two_le_layer_two D hx
  have hC (x : C) : x.val ∈ M.lieLayer 2 := by
    apply h2
    exact LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (show 2 - 1 ≤ n + 2 - 1 by omega) x.property
  let f₁ : S →ₗ⁅ℝ⁆ N.Algebra := (LieHom.fst ℝ N.Algebra N.Algebra).comp S.incl
  let f₂ : S →ₗ⁅ℝ⁆ N.Algebra := (LieHom.snd ℝ N.Algebra N.Algebra).comp S.incl
  have hpair (z : N.Algebra × N.Algebra) (hz : z.1 - z.2 ∈ M.lieLayer 2) : z ∈ S := by
    change z ∈ (S : Set _)
    rw [hS]
    exact ⟨hfirst _, hz⟩
  let off : C →ₗ[ℝ] S :=
    { toFun := fun z => ⟨(z.val, 0), hpair _ (by simpa only [sub_zero] using hC z)⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (zero_add 0).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  let diag (x : N.Algebra) : S :=
    ⟨(x, x), hpair _ (by simpa only [sub_self] using hz)⟩
  have hzero : R.lowerCentral (n + 2) = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
      ← Bracket.span R (n + 2) (by omega), Submodule.span_eq_bot]
    rintro _ ⟨X, rfl⟩
    choose Z hZ using fun j => hq (X j)
    have hZ' : q ∘ Z = X := funext hZ
    change (leftNestedBracket R (n + 2) X : R.Algebra) = 0
    rw [← nested_agrees R, ← hZ', ← nested_map]
    apply (hker _).mpr
    let Z₁ := leftNestedBracket N (n + 2) (f₁ ∘ Z)
    let Z₂ := leftNestedBracket N (n + 2) (f₂ ∘ Z)
    have hval (j : Fin (n + 2)) : (Z j).val.1 - (Z j).val.2 ∈ M.lieLayer 2 := by
      have hm : (Z j).val ∈ (S : Set _) := (Z j).property
      rw [hS] at hm
      exact hm.2
    refine ⟨Z₁, Z₂, Prod.ext ?_ ?_, ?_⟩
    · change f₁ (nested (n + 1) Z) = Z₁.val
      rw [nested_map, nested_agrees]
    · change f₂ (nested (n + 1) Z) = Z₂.val
      rw [nested_map, nested_agrees]
    · rw [map_sub, sub_eq_zero]
      exact weight_congruence M η hw _ _ hval
  have hlast (z : C) : q (off z) ∈ R.lowerCentral (n + 1) := by
    let f := q.toLinearMap.comp off
    let W := (R.lowerCentral (n + 1)).toSubmodule
    let I := (W.comap f).map C.subtype
    suffices hle : C ≤ I by
      obtain ⟨x, hx, he⟩ := hle z.property
      have he' : x = z := Subtype.ext he
      exact he' ▸ hx
    change (N.lowerCentral (n + 2)).toSubmodule ≤ I
    rw [← Bracket.span N (n + 2) (by omega)]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    let Z := leftNestedBracket N (n + 2) X
    refine ⟨Z, ?_, rfl⟩
    have hcomm : ⁅X 0, X (0 : Fin (n + 1)).succ⁆ ∈ N.lowerCentral 2 := by
      change ⁅_, _⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    let a : S := ⟨(⁅X 0, X (0 : Fin (n + 1)).succ⁆, 0), hpair _ (by rw [Prod.snd, Prod.fst, sub_zero]; exact h2 _ hcomm)⟩
    let Y : Fin (n + 1) → S := Fin.cons a (fun j => diag (X j.succ.succ))
    have he : nested n Y = off Z := by
      apply Subtype.ext
      apply Prod.ext
      · change f₁ (nested n Y) = Z.val
        rw [nested_map]
        have hY : f₁ ∘ Y = Fin.cons ⁅X 0, X (0 : Fin (n + 1)).succ⁆
            (fun j => X j.succ.succ) := by
          funext j
          exact Fin.cases rfl (fun _ => rfl) j
        rw [hY, nested_collapse, nested_agrees]
      · change f₂ (nested n Y) = 0
        rw [nested_map]
        exact nested_zero_head n _ rfl
    change q (off Z) ∈ W
    rw [← he, nested_map, nested_agrees]
    exact (leftNestedBracket R (n + 1) (q ∘ Y)).property
  rw [show n + 2 - 1 = n + 1 by omega]
  refine ⟨hzero, ?_, ?_⟩
  · intro he
    apply hη
    ext Z
    have hm := hlast Z
    rw [he, LieSubmodule.mem_bot] at hm
    obtain ⟨a, b, hab, h⟩ := (hker (off Z)).mp hm
    have ha : a = Z := Subtype.ext (congrArg Prod.fst hab).symm
    have hb : b = 0 := Subtype.ext (congrArg Prod.snd hab).symm
    simpa only [ha, hb, sub_zero, LinearMap.zero_apply] using h
  · intro z hz₁ hz₂
    let Z₁ : C := ⟨z.val.1, hz₁⟩
    let Z₂ : C := ⟨z.val.2, hz₂⟩
    have hdiag : q (diag Z₂.val) = 0 :=
      (hker _).mpr ⟨Z₂, Z₂, rfl, by rw [sub_self, map_zero]⟩
    have he : z = off (Z₁ - Z₂) + diag Z₂.val := by
      apply Subtype.ext
      apply Prod.ext
      · change z.val.1 = z.val.1 - z.val.2 + z.val.2
        abel
      · change z.val.2 = 0 + z.val.2
        abel
    rw [he, map_add, hdiag, add_zero]
    exact hlast (Z₁ - Z₂)


/-- Lift the first commutator to the off-diagonal and discard all higher-layer
corrections in the remaining lifts. The arity of the shorter bracket is one
when the original algebra has class two. -/
theorem annihilatesBracket {N R : NilpotentLieGroup.{u,v}} {k n : ℕ}
    (M : FilteredNilmanifold N k) (S : LieSubalgebra ℝ (N.Algebra × N.Algebra))
    (q : S →ₗ⁅ℝ⁆ R.Algebra)
    (η : (N.lowerCentral (n + 2)).toSubmodule →ₗ[ℝ] ℝ)
    (ζ : (R.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ)
    (hw : topCharacterWeight M (n + 2) η = n + 2)
    (hext : ∀ (z : S) (a b : (N.lowerCentral (n + 2)).toSubmodule)
      (hz : q z ∈ R.lowerCentral (n + 1)), z.val = (a.val, b.val) →
      ζ ⟨q z, hz⟩ = η (a - b))
    (X : Fin (n + 2) → N.Algebra) (Y : Fin (n + 1) → S)
    (hhead : (Y 0).val = (⁅X 0, X (0 : Fin (n + 1)).succ⁆, 0))
    (htail : ∀ j : Fin n, (Y j.succ).val.1 - X j.succ.succ ∈ M.lieLayer 2)
    (h : ζ (leftNestedBracket R (n + 1) (q ∘ Y)) = 0) :
    η (leftNestedBracket N (n + 2) X) = 0 := by
  let f₁ := (LieHom.fst ℝ N.Algebra N.Algebra).comp S.incl
  let f₂ := (LieHom.snd ℝ N.Algebra N.Algebra).comp S.incl
  let x₁ := X (0 : Fin (n + 1)).succ
  let X' : Fin (n + 2) → N.Algebra :=
    @Fin.cons (n + 1) (fun _ => N.Algebra) (X 0)
      (Fin.cons x₁ (fun j : Fin n => (Y j.succ).val.1))
  have hY₁ : f₁ ∘ Y = @Fin.cons n (fun _ => N.Algebra) ⁅X' 0, X' (0 : Fin (n + 1)).succ⁆
      (fun j => X' j.succ.succ) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change (Y 0).val.1 = ⁅X 0, x₁⁆
      rw [hhead]
    · rfl
  have hval : (nested n Y).val = ((leftNestedBracket N (n + 2) X').val, 0) := by
    apply Prod.ext
    · change f₁ (nested n Y) = _
      rw [nested_map, hY₁, nested_collapse, nested_agrees]
    · change f₂ (nested n Y) = 0
      rw [nested_map]
      exact nested_zero_head n _ (by change (Y 0).val.2 = 0; rw [hhead])
  have hproj : q (nested n Y) = (leftNestedBracket R (n + 1) (q ∘ Y)).val := by
    rw [nested_map, nested_agrees]
  have hη := hext (nested n Y) (leftNestedBracket N (n + 2) X') 0
    (by rw [hproj]; exact (leftNestedBracket R (n + 1) (q ∘ Y)).property) hval
  have he : (⟨q (nested n Y), by rw [hproj]; exact
      (leftNestedBracket R (n + 1) (q ∘ Y)).property⟩ :
      (R.lowerCentral (n + 1)).toSubmodule) =
        leftNestedBracket R (n + 1) (q ∘ Y) := Subtype.ext hproj
  rw [he, h, sub_zero] at hη
  have hzero : (0 : N.Algebra) ∈ M.lieLayer 2 := by
    change N.exp 0 ∈ M.layer 2
    rw [(ExpDerivative.exponential N).1.1]
    exact Subgroup.one_mem _
  have hcorr : ∀ j, X' j - X j ∈ M.lieLayer 2 := by
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => htail i) j) j
    · change X 0 - X 0 ∈ M.lieLayer 2
      simpa only [sub_self] using hzero
    · change x₁ - x₁ ∈ M.lieLayer 2
      simpa only [sub_self] using hzero
  rw [← weight_congruence M η hw X' X hcorr]
  exact hη.symm

/-- Height in a controlled rational basis of a subspace bounds the functional
in the ambient coordinates, using a rational section of the basis matrix. -/
private theorem frequencyBounds (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (k d e : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (T : Submodule ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ T) (η : T →ₗ[ℝ] ℝ),
      2 ≤ A → CentralBasisBounds B b A C → FrequencyHeight b (Q A C) η →
      ControlledFrequency B A D η := by
  classical
  let E := (C + 3) * 4
  let D := E + 2
  refine ⟨D, ?_⟩
  intro A N k d e M B T b η hA hb hη
  have he : e ≤ d := by
    simpa only [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using Submodule.finrank_le T
  obtain ⟨hd, _, hb'⟩ := hb
  have he' : ControlledCount A C e := (Nat.cast_le.mpr he).trans hd
  choose U hU hUb using hb'
  let Z : Matrix (Fin d) (Fin e) ℚ := fun j i => U i j
  obtain ⟨S, hS, hs⟩ := controlled_section hA
    (by simpa only [Fintype.card_fin] using he' : ControlledCount A C (Fintype.card (Fin e)))
    Z (fun j i => hUb i j)
  have hrep (t : T) : RatNSpec.realMap Z (b.equivFun t) = B.basis.equivFun t.val := by
    funext j
    change (∑ i, (U i j : ℝ) * b.equivFun t i) = B.basis.repr t.val j
    have hexp := congrArg (fun z : T => B.basis.repr z.val j) (b.sum_equivFun t)
    change (B.basis.coord j ∘ₗ T.subtype) (∑ i, b.equivFun t i • b i) = _ at hexp
    simpa only [← hU, mul_comm,
      map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Module.Basis.coord_apply,
      Submodule.subtype_apply] using hexp
  have hi : Function.Injective (RatNSpec.realMap Z) := by
    intro x y h
    obtain ⟨z, rfl⟩ := b.equivFun.surjective x
    obtain ⟨w, rfl⟩ := b.equivFun.surjective y
    rw [hrep, hrep] at h
    exact congrArg b.equivFun (Subtype.ext (B.basis.equivFun.injective h))
  have hcoord (t : T) : b.equivFun t = RatNSpec.realMap S (B.basis.equivFun t.val) := by
    have h := hi (hs (b.equivFun t))
    rw [hrep] at h
    exact h.symm
  have hpow (d : ℕ) : power A d ≤ Q A d :=
    power_le_Q hA d
  have hCE : C ≤ E := by dsimp [E]; omega
  have hmono := InvSize.boundsMonotone A C E hA hCE
  intro z
  let x := B.basis.equivFun z.val
  have hcoord' (i : Fin e) : |b.repr z i| ≤ (d : ℝ) * Q A E * ‖x‖ := by
    change |b.equivFun z i| ≤ _
    rw [hcoord]
    change |∑ j, (S i j : ℝ) * x j| ≤ _
    calc
      _ ≤ ∑ j, |(S i j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, Q A E * ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (height_abs ⟨S i j, rfl, hS i j⟩)
          (norm_le_pi_norm x j) (abs_nonneg _) (Real.exp_nonneg _)
      _ = _ := by simp [mul_assoc]
  have hsum : η z = ∑ i, b.repr z i * η (b i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg η (b.sum_repr z).symm
  rw [hsum]
  calc
    _ ≤ ∑ i, |b.repr z i * η (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin e, ((d : ℝ) * Q A E * ‖x‖) * Q A E := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hcoord' i) ((height_abs (hη i)).trans hmono.2)
        (abs_nonneg _) (by unfold Q; positivity)
    _ = ((e : ℝ) * d * Q A E * Q A E) * ‖x‖ := by simp; ring
    _ ≤ Q A D * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hdq : (d : ℝ) ≤ Q A E := (hd.trans hmono.1).trans (hpow E)
      have heq : (e : ℝ) ≤ Q A E := (Nat.cast_le.mpr he).trans hdq
      have hprod : ((e : ℝ) * d) ≤ Q A (E + 1) := by
        calc
          _ ≤ Q A E * Q A E := mul_le_mul heq hdq (by positivity) (Real.exp_nonneg _)
          _ ≤ Q A (E + 1) := by rw [← pow_two]; exact q_square_le A E hA
      have hQ : Q A E * Q A E ≤ Q A (E + 1) := by
        rw [← pow_two]
        exact q_square_le A E hA
      calc
        _ = ((e : ℝ) * d) * (Q A E * Q A E) := by ring
        _ ≤ Q A (E + 1) * Q A (E + 1) :=
          mul_le_mul hprod hQ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
        _ ≤ Q A D := by rw [← pow_two]; exact q_square_le A (E + 1) hA

/-- Selection of a full central frequency with preservation of the original
frequency on every common central direction. -/
theorem retainCentralComponent (s k C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (T U : Submodule ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ T)
      (ξ : U →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ) (m : ℕ) (x : Fin m → M.Quotient),
      2 ≤ A → N.lowerCentral (s + 1) = ⊥ → IsRationalCentralSpace M T →
      CentralBasisBounds B b A C →
      HasVerticalFrequency M ξ F → ControlledObservable B A C F →
      LargeMean A C (weightedMean x (fun _ => 1) F) →
      ∃ (η : T →ₗ[ℝ] ℝ) (G : M.Quotient → ℂ),
        HasVerticalFrequency M η G ∧ ControlledFrequency B A D η ∧
        ControlledObservable B A C G ∧ LargeMean A D (weightedMean x (fun _ => 1) G) ∧
        ∀ (a : T) (c : U), a.val = c.val → η a = ξ c := by
  obtain ⟨E, hret⟩ := InvVertical.retention.{u,v} s k C C C
  let K := max C E
  obtain ⟨L, hbd⟩ := frequencyBounds.{u,v} K
  let D := max E L
  refine ⟨D, ?_⟩
  intro A N d e M B T U b ξ F m x hA hs hT hb hξ hF hmean
  have hmono {a b : ℕ} (hab : a ≤ b) := InvSize.boundsMonotone A a b hA hab
  obtain ⟨n, η, G, hG, hsel⟩ := hret A N d e M B T b F hA hs hT hb hF
  obtain ⟨i, hi⟩ := hsel m x (fun _ => 1)
    (fun _ => by rw [norm_one]; exact Real.one_le_exp (pow_nonneg (by linarith) _)) hmean
  have hnonzero : ∃ z, G i z ≠ 0 := by
    by_contra! hf
    have hh : weightedMean x (fun _ => 1) (G i) = 0 := by simp [weightedMean, hf]
    rw [LargeMean, hh, norm_zero] at hi
    exact (not_le_of_gt (one_div_pos.mpr (Real.exp_pos _))) hi
  have hc := (hG.2.2.1 i)
  refine ⟨η i, G i, hc.1, ?_, hc.2.2, ?_, (hG.2.2.2 U ξ hξ i).2 hnonzero⟩
  · have hCK := hmono (le_max_left C E)
    have hEK := hmono (le_max_right C E)
    have hf := hbd A N k d e M B T b (η i) hA
      ⟨hb.1.trans hCK.1, fun i j l => height_mono (hb.2.1 i j l) hCK.2,
        fun i j => height_mono (hb.2.2 i j) hCK.2⟩
      (fun j => height_mono (hc.2.1 j) hEK.2)
    intro z
    exact (hf z).trans (mul_le_mul_of_nonneg_right (hmono (le_max_right E L)).2 (norm_nonneg _))
  · exact (one_div_le_one_div_of_le (Real.exp_pos _) (hmono (le_max_left E L)).2).trans hi

/-- The last lower-central term has a controlled rational basis in the original
lattice coordinates and exponentiates to a rational central subgroup. -/
theorem lastTermBasis (s k C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → 0 < s → N.lowerCentral (s + 1) = ⊥ →
      ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      IsRationalCentralSpace M (N.lowerCentral s).toSubmodule ∧
      ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (N.lowerCentral s).toSubmodule),
        CentralBasisBounds B a A D := by
  classical
  obtain ⟨K, hb⟩ := Bracket.layerBases.{u,v} k C
  obtain ⟨E, hgrids⟩ := Grids.subgroupGrids.{u,v} s k
  let D := max C K
  refine ⟨D, ?_⟩
  intro A N d M B hA hs hclass hd hB
  let T := N.lowerCentral s
  have hT (u : T) (x : N.Algebra) : ⁅u.val, x⁆ = 0 := by
    have hp : ⁅x, u.val⁆ ∈ N.lowerCentral (s + 1) := by
      have hs' : s + 1 - 1 = (s - 1) + 1 := by omega
      change ⁅x, u.val⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (s + 1 - 1)
      rw [hs', LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) u.property
    rw [hclass, LieSubmodule.mem_bot] at hp
    rw [← lie_skew u.val x, hp, neg_zero]
  obtain ⟨e, U, _, _, hU, hli, hsp⟩ := (hb B A hA hd hB).2.1 s
  let f : Fin e → (Fin d → ℝ) := fun i j => U j i
  let a₀ (i : Fin e) : T.toSubmodule :=
    ⟨B.basis.equivFun.symm (f i), by
      have hm : f i ∈ T.toSubmodule.map B.basis.equivFun.toLinearMap :=
        hsp ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨x, hx, he⟩ := hm
      rwa [show B.basis.equivFun.symm (f i) = x by
        apply B.basis.equivFun.injective
        exact (B.basis.equivFun.apply_symm_apply _).trans he.symm]⟩
  let j := B.basis.equivFun.toLinearMap.comp T.toSubmodule.subtype
  have hf : j ∘ a₀ = f := funext (fun i => B.basis.equivFun.apply_symm_apply _)
  have hli₀ : LinearIndependent ℝ a₀ := LinearIndependent.of_comp j (hf.symm ▸ hli)
  have hsp₀ : ⊤ ≤ Submodule.span ℝ (Set.range a₀) := by
    intro x _
    have hx : j x ∈ Submodule.span ℝ (Set.range f) := by
      rw [hsp]
      exact ⟨x.val, x.property, rfl⟩
    rw [← hf, Set.range_comp, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have heq : y = x := Subtype.ext (B.basis.equivFun.injective hyx)
    exact heq ▸ hy
  let a := Module.Basis.mk hli₀ hsp₀
  have hQa {a b : ℕ} (hab : a ≤ b) := (InvSize.boundsMonotone A a b hA hab).2
  have ha (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A D) := by
    refine ⟨U j i, ?_, (hU j i).trans (hQa (le_max_right _ _))⟩
    rw [Module.Basis.mk_apply]
    exact (congrFun (congrFun hf i) j).symm
  let cap := ⌈Q A D⌉₊
  have hcap : 1 ≤ cap :=
    Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (Real.exp_pos _))
  have hB' (i j l : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr ⁅B.basis i, B.basis j⁆ l) (cap : ℝ) :=
    height_mono (hB i j l) ((hQa (le_max_left _ _)).trans (Nat.le_ceil _))
  obtain ⟨H, hH, hrat, _⟩ := hgrids N d cap M B T.toLieSubalgebra e a hclass hcap
    hB' (fun i j => height_mono (ha i j) (Nat.le_ceil _))
  refine ⟨⟨hT, H, hrat, ?_⟩, ⟨e, a, hd.trans (InvSize.boundsMonotone A C D hA
    (le_max_left _ _)).1, (fun i j l => height_mono (hB i j l) (hQa (le_max_left _ _))), ha⟩⟩
  rw [hH]
  exact ((Bch.diffeomorphism N).1.injective.preimage_image _).symm


private theorem translatedHorizontalCoefficients {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {F : FilteredLieGroup N k} (p p' : AdaptedPolynomial F r) (b : Point r)
    (P : N.Algebra →ₗ[ℝ] (Fin d → ℝ))
    (hp' : ∀ x, p'.eval x = p.eval (x + realPoint b)) :
    (fun β => P (p'.coefficient β)) = translatedCoefficients b
      (fun β => P (p.coefficient β)) := by
  funext β i
  refine congrFun (coefficients_ext (fun j => P (p'.coefficient j) i)
    (fun j => translatedCoefficients b (fun j => P (p.coefficient j)) j i) ?_) β
  intro x
  have he : N.exp (p'.logPolynomial x) = N.exp (p.logPolynomial (x + realPoint b)) := hp' x
  have h := congrArg (fun z : N.Algebra => P z i) ((Bch.diffeomorphism N).1.injective he)
  simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  have ht := congrFun (InvPairModel.translated_eval b
    (fun β => P (p.coefficient β)) x) i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht.symm

/-- Apply the smaller-class horizontal hypothesis on a retained cube and undo
the cube translation on all positive-degree coefficients. -/
theorem horizontalOnTranslatedCube (k r s : ℕ) (ih : HorizontalAtClass.{u,v} k r s)
    (C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n m : ℕ) (N : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (b : Module.Basis (Fin e) ℝ (N.lowerCentral s).toSubmodule)
      (U : Submodule ℝ N.Algebra) (ξ : U →ₗ[ℝ] ℝ)
      (p : AdaptedPolynomial M.toFilteredLieGroup r) (F : M.Quotient → ℂ)
      (a : Point r),
      2 ≤ A → LongEnough A L n → 0 < m → m ≤ n →
      (n : ℝ) / Q A C ≤ (m : ℝ) → (∀ i, |(a i : ℝ)| ≤ n) →
      N.lowerCentral (s + 1) = ⊥ → N.lowerCentral s ≠ ⊥ →
      IsRationalCentralSpace M (N.lowerCentral s).toSubmodule →
      CentralBasisBounds B b A C → HasVerticalFrequency M ξ F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube a m) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      ∃ ζ : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ,
        HorizontalConclusion B A D n s p ζ ∧
        ∀ (z : (N.lowerCentral s).toSubmodule) (w : U), z.val = w.val → ζ z = ξ w := by
  classical
  obtain ⟨K, hret⟩ := retainCentralComponent.{u,v} s k C
  let E := max C K
  obtain ⟨I, J, hi⟩ := ih E
  let Z := max C I
  obtain ⟨H, ht⟩ := InvPair.transfer k r Z
  let D := max Z H
  let L := max C J + 1
  refine ⟨D, L, ?_⟩
  intro A n m N d e M B b U ξ p F a hA hn hm hmn hscale ha hs hclass hRat hb hξ hF hmean
  have hmono {x y : ℕ} (hxy : x ≤ y) := InvSize.boundsMonotone A x y hA hxy
  have hnmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hml : LongEnough A J m := by
    refine ⟨hm, ?_⟩
    have hlog := Real.log_le_log (div_pos (Nat.cast_pos.mpr hn.1) (Real.exp_pos _)) hscale
    rw [Real.log_div (Nat.cast_pos.mpr hn.1).ne' (Real.exp_pos _).ne'] at hlog
    simp only [Real.log_exp] at hlog
    have hP : power A C + power A J ≤ power A L := by
      calc
        _ ≤ power A (max C J) + power A (max C J) :=
          add_le_add (hmono (le_max_left _ _)).1 (hmono (le_max_right _ _)).1
        _ ≤ _ := by
          simp only [power, L, pow_succ]
          nlinarith [pow_nonneg (by linarith : 0 ≤ A) (max C J)]
    exact by linarith [hn.2]
  let S := cube a m
  let enum := (Finset.equivFin S).symm
  let sample (i : Fin S.card) : M.Quotient :=
    QuotientGroup.mk (p.eval (realPoint (enum i).val))
  have hsample (G : M.Quotient → ℂ) :
      weightedMean sample (fun _ => 1) G =
        mean S (fun x => G (QuotientGroup.mk (p.eval (realPoint x)))) := by
    unfold weightedMean mean
    simp only [one_mul]
    congr 1
    exact (Equiv.sum_comp enum (fun x : S => G (QuotientGroup.mk (p.eval (realPoint x.val))))).trans
      (by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach S (fun x => G (QuotientGroup.mk (p.eval (realPoint x)))))
  obtain ⟨ζ, G, hζ, hζC, hG, hGmean, hagree⟩ := hret A N d e M B
    (N.lowerCentral s).toSubmodule U b ξ F S.card sample hA hs hRat hb hξ hF
    (by rw [hsample]; exact hmean)
  obtain ⟨p', hp'⟩ := Bracket.translation (show IsAdapted M.toFilteredLieGroup p.eval from ⟨p, rfl⟩) a
  have htranslate (x : Fin r → ℝ) : p'.eval x = p.eval (x + realPoint a) := congrFun hp' x
  have hG' : LargeMean A E
      (mean (cube 0 m) (fun x => G (QuotientGroup.mk (p'.eval (realPoint x))))) := by
    refine (one_div_le_one_div_of_le (Real.exp_pos _) (hmono (le_max_right _ _)).2).trans ?_
    rw [hsample, InvPair.mean_cube_translate] at hGmean
    have hpt (x : Point r) : realPoint (x + a) = realPoint x + realPoint a := by
      funext i
      exact Int.cast_add _ _
    simpa only [htranslate, hpt, LargeMean, precision, Q] using hGmean
  obtain ⟨W, l, c, hc, hW, hcoe, hkill⟩ := hi A m N d M B hA hml
    (hb.1.trans (hmono (le_max_left _ _)).1) hs hclass
    (fun i j t => height_mono (hb.2.1 i j t) (hmono (le_max_left _ _)).2)
    p' ζ G (fun z => (hζC z).trans
      (mul_le_mul_of_nonneg_right (hmono (le_max_right _ _)).2 (norm_nonneg _))) hζ
    ⟨fun z => (hG.1 z).trans (hmono (le_max_left _ _)).2, fun x y => (hG.2 x y).trans
      (mul_le_mul_of_nonneg_right (hmono (le_max_left _ _)).2
        (quotientDistance_nonneg _ _ _))⟩ hG'
  have hrmono {a b d : ℕ} (hab : a ≤ b)
      {z : Fin d → ℝ} {W : Submodule ℝ (Fin d → ℝ)} {m j : ℕ}
      (h : RjInQuotient A a m j W z) : RjInQuotient A b m j W z := by
    obtain ⟨t, T, ⟨hd, ht, hT, hs, hk⟩, hn, hj, q, a', e, hp, hq, he⟩ := h
    have hh := hmono hab
    exact ⟨t, T, ⟨hd.trans hh.1, ht.trans hh.1, fun i j => (hT i j).trans hh.2, hs, hk⟩,
      hn, hj, q, a', e, hp, hq.trans hh.2,
      fun i => ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hh.2 (by positivity))⟩⟩
  let P := c.toLinearMap.comp (horizontalProjection N)
  have hcoeff := translatedHorizontalCoefficients p p' a P htranslate
  have hcoeff' (β : MultiIndex r k) (hβ : 0 < totalDegree β.val) :
      RjInQuotient A Z m (totalDegree β.val) (W.map c.toLinearMap)
        (translatedCoefficients a (fun β => P (p.coefficient β)) β) := by
    rw [← hcoeff]
    exact hrmono (le_max_right _ _) (hcoe β hβ)
  have hout := ht A n m l hA hm hmn
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (hmono (le_max_left _ _)).2
      ).trans hscale) a (W.map c.toLinearMap) (fun β => P (p.coefficient β)) ha hcoeff'
  refine ⟨ζ, ?_, hagree⟩
  refine ⟨W, l, c, ?_, ?_, fun β hβ => hrmono (le_max_right _ _) (hout β hβ), hkill⟩
  · have hID := (le_max_right C I).trans (le_max_left Z H)
    exact ⟨hc.1.trans (hmono hID).1, hc.2.1.trans (hmono hID).1,
      fun i j => height_mono (hc.2.2 i j) (hmono hID).2⟩
  · obtain ⟨t, T, hd, ht, hT, hli, hsp⟩ := hW
    have hID := (le_max_right C I).trans (le_max_left Z H)
    exact ⟨t, T, hd.trans (hmono hID).1, ht.trans (hmono hID).1,
      fun i j => (hT i j).trans (hmono hID).2, hli, hsp⟩



private theorem horizontalConclusion_mono {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {p : AdaptedPolynomial M.toFilteredLieGroup r} {A : ℝ} {C D n s : ℕ}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (h : HorizontalConclusion B A C n s p η) : HorizontalConclusion B A D n s p η := by
  have hm := InvSize.boundsMonotone A C D hA hCD
  obtain ⟨W, d', c, hc, hW, hp, hη⟩ := h
  refine ⟨W, d', c, ⟨hc.1.trans hm.1, hc.2.1.trans hm.1,
    fun i j => height_mono (hc.2.2 i j) hm.2⟩, ?_, ?_, hη⟩
  · obtain ⟨e, T, hd', he, hh, hi, hsp⟩ := hW
    exact ⟨e, T, hd'.trans hm.1, he.trans hm.1, fun i j => (hh i j).trans hm.2, hi, hsp⟩
  · intro β hβ
    obtain ⟨t, T, ⟨hd', ht, hb, hs, hk⟩, hn, hj, q, a, e, hq, hqb, he⟩ := hp β hβ
    exact ⟨t, T, ⟨hd'.trans hm.1, ht.trans hm.1, fun i j => (hb i j).trans hm.2, hs, hk⟩,
      hn, hj, q, a, e, hq, hqb.trans hm.2,
      fun i => ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hm.2 (by positivity))⟩⟩

private theorem normalizedHasPairedHorizontalData (k r s : ℕ) (hrpos : 0 < r) (hs : 2 ≤ s)
    (ih : HorizontalAtClass.{u,v} k r (s - 1)) (C : ℕ) :
    ∃ D L : ℕ, C ≤ D ∧
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
        p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
        η ≠ 0 → topCharacterWeight M s η = s →
        ControlledFrequency B A C η → HasVerticalFrequency M η F →
        ControlledObservable B A C F →
        LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
        Nonempty (PairedHorizontalData B p A D n s η) := by
  classical
  obtain ⟨D₁, L₁, hselect⟩ := InvPair.selection r C
  obtain ⟨D₂, hgeom⟩ := InvPair.geometry.{u,v} k r C
  obtain ⟨D₃, hbasis⟩ := lastTermBasis.{u,v} (s - 1) k D₂
  let G := max D₂ (max D₁ D₃)
  obtain ⟨D₄, L₂, hcubes⟩ := horizontalOnTranslatedCube k r (s - 1) ih G
  let D := max C (max G D₄)
  let L := max L₁ L₂
  refine ⟨D, L, le_max_left _ _, ?_⟩
  intro A n N d M B hA hn hd hclass hB p η F hp hpC hη hw hηC hηF hF hmean
  have hmono {a b : ℕ} (hab : a ≤ b) := InvSize.boundsMonotone A a b hA hab
  obtain ⟨H, m, hshift, hdense, hmp, hm, hselect'⟩ :=
    hselect A n hA ⟨hn.1, ((hmono (le_max_left L₁ L₂)).1).trans hn.2⟩
      (fun x => F (QuotientGroup.mk (p.eval (realPoint x)))) (fun x _ => hF.1 _) hmean
  obtain ⟨S, U, P, R, X, Y, e, t, BX, BY, f, l, q, L, T, ξ,
    hS, _, _, _, _, hLsurj, _, _, he, ht, hBX, hBY, hl, hL, hfexp, hqexp,
    hker, _, _, _, _, hT, hξ, _, hgeom'⟩ :=
      hgeom A N d s M B hA hd hs hclass hB p η F hp hpC hη hηC hηF hF
  let Qmap := L.comp l.symm.toLieHom
  have hqs : Function.Surjective Qmap := hLsurj.comp l.symm.surjective
  have hqk (z : S) : Qmap z = 0 ↔ z.val ∈ centralKernel N s η := by
    simpa [Qmap] using hker (l.symm z)
  obtain ⟨hr, hr', hTop⟩ := pairedClass k s N R M S Qmap η hs hS hqs hqk hη hw
  have hcl : R.lowerCentral (s - 1 + 1) = ⊥ := by
    rwa [show s - 1 + 1 = s by omega]
  obtain ⟨hRat, e', b, hb⟩ := hbasis A R t Y BY hA (by omega) hcl ht hBY
  have hD₂G : D₂ ≤ G := le_max_left _ _
  have hD₁G : D₁ ≤ G := (le_max_left D₁ D₃).trans (le_max_right _ _)
  have hD₃G : D₃ ≤ G := (le_max_right D₁ D₃).trans (le_max_right _ _)
  have hGD : G ≤ D := (le_max_left G D₄).trans (le_max_right C _)
  have hD₂D : D₂ ≤ D := hD₂G.trans hGD
  have hD₁D : D₁ ≤ D := hD₁G.trans hGD
  have hD₄D : D₄ ≤ D := (le_max_right G D₄).trans (le_max_right C _)
  have hGB : CentralBasisBounds BY b A G :=
    ⟨hb.1.trans (hmono hD₃G).1, fun i j l => height_mono (hb.2.1 i j l) (hmono hD₃G).2,
      fun i j => height_mono (hb.2.2 i j) (hmono hD₃G).2⟩
  have shiftData (h : Point r) (hh : h ∈ H) :
      ∃ (a γ : N.G) (g : AdaptedPolynomial X.toFilteredLieGroup r)
        (p' : AdaptedPolynomial Y.toFilteredLieGroup r)
        (ζ : (R.lowerCentral (s - 1)).toSubmodule →ₗ[ℝ] ℝ),
        p.eval (realPoint h) = a * γ ∧
        (∀ j (hj : j ≤ d), M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra) →
          ∀ i, firstLayerCoords B hj (N.log a) i =
            Int.fract (firstLayerCoords B hj (linearPartAt p h) i)) ∧
        (∀ x, let uv := pairTrajectory p h a γ x
          (l (g.logPolynomial x)).val = (N.log uv.1, N.log uv.2) ∧
          L (g.logPolynomial x) = p'.logPolynomial x) ∧
        HorizontalConclusion BY A D n (s - 1) p' ζ ∧
        (∀ (z : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule)
          (hz : L z ∈ R.lowerCentral (s - 1)),
          (l z).val = (Z₁.val, Z₂.val) → ζ ⟨L z, hz⟩ = η (Z₁ - Z₂)) := by
    obtain ⟨_, a₀, ha₀, hpos, hlarge⟩ := hselect' h hh
    obtain ⟨a, γ, g, Fh, _, hγ, hpₐ, _, hfract, _, hg, ⟨p', hp'⟩, hξFh, hFh, hFtest⟩ := hgeom' h
    have heval (x : Fin r → ℝ) : p'.eval x = q (g.eval x) := congrFun hp' x
    have habs (i : Fin r) : |(a₀ i : ℝ)| ≤ n := by
      rw [abs_of_nonneg (by exact_mod_cast (hpos i).1)]
      exact_mod_cast (hpos i).2
    have hmle : m ≤ n := by
      let i : Fin r := ⟨0, hrpos⟩
      have hi := InvPair.overlap_side_ge_cube hmp ha₀ i
      have hlo : 1 ≤ max 1 (1 - h i) := le_max_left _ _
      have hhi : min (n : ℤ) (n - h i) ≤ (n : ℤ) := min_le_left _ _
      omega
    have hmean' : LargeMean A G
        (mean (cube a₀ m) (fun x => Fh (QuotientGroup.mk (p'.eval (realPoint x))))) := by
      refine (one_div_le_one_div_of_le (Real.exp_pos _) (hmono hD₁G).2).trans ?_
      simp only [heval]
      rw [InvPair.mean_pair_eq_correlation p F h a γ hγ f q g Fh hg hFtest]
      exact hlarge
    obtain ⟨ζ, hHor, hAgree⟩ := hcubes A n m R t e' Y BY b T ξ p' Fh a₀ hA
      ⟨hn.1, ((hmono (le_max_right L₁ L₂)).1).trans hn.2⟩ hmp hmle
      ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (hmono hD₁G).2).trans hm)
      habs hcl hr' hRat hGB hξFh
      ⟨fun x => (hFh.1 x).trans (hmono hD₂G).2, fun x y => (hFh.2 x y).trans
        (mul_le_mul_of_nonneg_right (hmono hD₂G).2 (quotientDistance_nonneg BY _ _))⟩ hmean'
    refine ⟨a, γ, g, p', ζ, hpₐ, hfract, ?_, ?_, ?_⟩
    · intro x
      have h₁ := hg x
      rw [AdaptedPolynomial.eval, hfexp] at h₁
      have h₂ := heval x
      rw [AdaptedPolynomial.eval, AdaptedPolynomial.eval, hqexp] at h₂
      refine ⟨?_, ((Bch.diffeomorphism R).1.injective h₂).symm⟩
      apply Prod.ext
      · have he := congrArg (fun z : N.G × N.G => N.log z.1) h₁
        change N.log (N.exp (l (g.logPolynomial x)).val.1) = _ at he
        rwa [(Bch.diffeomorphism N).1] at he
      · have he := congrArg (fun z : N.G × N.G => N.log z.2) h₁
        change N.log (N.exp (l (g.logPolynomial x)).val.2) = _ at he
        rwa [(Bch.diffeomorphism N).1] at he
    · exact horizontalConclusion_mono hA hD₄D hHor
    · intro z z₁ z₂ hz he
      have hmem : L z ∈ T := by
        change L z ∈ (T : Set R.Algebra)
        rw [hT]
        exact ⟨z, by rw [he]; exact z₁.property, by rw [he]; exact z₂.property, rfl⟩
      exact (hAgree ⟨L z, hz⟩ ⟨L z, hmem⟩ rfl).trans (hξ z z₁ z₂ hmem he)
  choose a γ g p' ζ hfactor hfract htraj hhor hfreq using fun h : H => shiftData h h.property
  exact ⟨⟨S, P, R, X, Y, e, t, BX, BY, l, L, H, hS, he.trans (hmono hD₂D).1,
    ht.trans (hmono hD₂D).1, (fun i j t => height_mono (hBX i j t) (hmono hD₂D).2),
    (fun i j t => height_mono (hBY i j t) (hmono hD₂D).2),
    (fun i j => ⟨height_mono (hl i j).1 (hmono hD₂D).2,
      height_mono (hl i j).2 (hmono hD₂D).2⟩),
    (fun i j => height_mono (hL j i) (hmono hD₂D).2), hLsurj, hker, hr, hr',
    hshift, (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (hmono hD₁D).2).trans
      hdense, a, γ, g, p', ζ, hfactor, hfract, htraj, hhor, hfreq⟩⟩


private theorem zeroVariableHorizontal (k C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n s : ℕ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → 0 < s → ControlledCount A C d → N.lowerCentral (s + 1) = ⊥ →
      B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup 0)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ), HorizontalConclusion B A D n s p η := by
  obtain ⟨D, hD⟩ := Bracket.layerBases.{u,v} k C
  refine ⟨D, ?_⟩
  intro A n s N d M B hA hs hd hclass hB p η
  obtain ⟨m, c, hc, _⟩ := (hD B A hA hd hB).2.2
  refine ⟨⊥, m, c, hc, ?_, ?_, ?_⟩
  · rw [Submodule.map_bot]
    exact controlled_bot hc.2.1
  · intro β hβ
    simp [totalDegree] at hβ
  · intro X hX
    have he := Bracket.horizontalBracket N s hs hclass X (fun _ => 0)
      (fun j => by simpa only [map_zero, Submodule.mem_bot] using hX j)
    rw [he]
    obtain ⟨l, rfl⟩ : ∃ l, s = l + 1 := ⟨s - 1, by omega⟩
    have hz : leftNestedBracket N (l + 1) (fun _ => 0) = 0 :=
      Subtype.ext ((nested_agrees N l _).symm.trans (nested_zero_head l _ rfl))
    rw [hz, map_zero]

private theorem controlledSubspace_mono {A : ℝ} {C D d : ℕ} {W : Submodule ℝ (Fin d → ℝ)}
    (hA : 2 ≤ A) (h : C ≤ D) (hW : ControlledSubspace A C W) : ControlledSubspace A D W := by
  obtain ⟨e, U, hd, he, hh, hli, hs⟩ := hW
  have hm := InvSize.boundsMonotone A C D hA h
  exact ⟨e, U, hd.trans hm.1, he.trans hm.1, fun i j => (hh i j).trans hm.2, hli, hs⟩

/-- Simultaneous approximation by a controlled intersection. The existential
output subspace is fixed independently of the vector and its order. -/
private theorem approximateIntersection (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N d : ℕ), 2 ≤ A → 0 < N →
      ∀ (W U : Submodule ℝ (Fin d → ℝ)),
        ControlledSubspace A C W → ControlledSubspace A C U →
        ControlledSubspace A D (W ⊓ U) ∧
        ∀ (j : ℕ) (z : Fin d → ℝ), 0 < j →
          (∃ a ∈ W, Rj A C N j (z - a)) →
          (∃ b ∈ U, Rj A C N j (z - b)) →
          ∃ x ∈ W ⊓ U, Rj A D N j (z - x) := by
  let E := max 1 C
  obtain ⟨D, hD⟩ := RatN.intersection E
  refine ⟨D, ?_⟩
  intro A N d hA hN W U hW hU
  have hCE : C ≤ E := le_max_right _ _
  obtain ⟨m, B, hd, hm, hB, hLI, hspan⟩ := controlledSubspace_mono hA hCE hW
  let sub (i : Fin 2) : Submodule ℝ (Fin d → ℝ) := Fin.cases W (fun _ => U) i
  have hs : (⨅ i, sub i) = W ⊓ U := by
    apply le_antisymm
    · exact le_inf (iInf_le sub 0) (iInf_le sub 1)
    · apply le_iInf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact inf_le_left
      · exact inf_le_right
  have htwo : ControlledCount A E 2 :=
    hA.trans (by simpa [power] using (InvSize.boundsMonotone A 1 E hA (le_max_left _ _)).1)
  have hi (j : ℕ) (z : Fin d → ℝ) (hj : 0 < j)
      (hz : ∀ i, ∃ w ∈ sub i, RatNSpec.Small true A E N j (z - w)) :=
    hD A N j d 2 hA hN hj hd htwo sub z true (fun i => Fin.cases
        (controlledSubspace_mono hA hCE hW) (fun _ => controlledSubspace_mono hA hCE hU) i) hz
  have hz : RatNSpec.Small true A E N 1 (0 : Fin d → ℝ) := by
    refine ⟨hN, by decide, 1, 0, 0, by decide, ?_, (fun h => by cases h), ?_⟩
    · simp only [Nat.cast_one]
      exact q_one_le hA E
    · intro i
      simp [show 0 ≤ Q A E / (N : ℝ) by unfold Q; positivity]
  refine ⟨hs ▸ (hi 1 0 (by decide) (fun i => ⟨0, (sub i).zero_mem, by simpa using hz⟩)).1, ?_⟩
  intro j z hj ha hb
  obtain ⟨x, hx, hnear⟩ := (hi j z hj (fun i => Fin.cases
    (by obtain ⟨a, ha, h⟩ := ha; exact ⟨a, ha, (RatN.smallRj A E N j _).mpr (rj_mono hA hCE h)⟩)
    (fun _ => by obtain ⟨b, hb, h⟩ := hb; exact ⟨b, hb, (RatN.smallRj A E N j _).mpr (rj_mono hA hCE h)⟩)
    i)).2
  exact ⟨x, hs ▸ hx, (RatN.smallRj A D N j _).mp hnear⟩

/-- Controlled preimages preserve the order of a coefficient correction. -/
private theorem approximatePreimage (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N d e : ℕ), 2 ≤ A → 0 < N →
      ControlledCount A C d →
      ∀ (V : Submodule ℝ (Fin e → ℝ)) (T : Matrix (Fin e) (Fin d) ℚ),
        ControlledSubspace A C V →
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
        ControlledSubspace A D (V.comap (RatNSpec.realMap T)) ∧
        ∀ (j : ℕ) (z : Fin d → ℝ), 0 < j →
          (∃ a ∈ V, Rj A C N j (RatNSpec.realMap T z - a)) →
          ∃ x ∈ V.comap (RatNSpec.realMap T), Rj A D N j (z - x) := by
  obtain ⟨K, hK⟩ := RatN.quotient C
  let E := max C K
  let F := max (matrixExponent E) ((E + 3) * 4)
  obtain ⟨D, hD⟩ := controlledKernelApproximation F
  refine ⟨D, ?_⟩
  intro A N d e hA hN hd V T hV hT
  obtain ⟨m, U, hU⟩ := (hK A e V hA hV).1
  have hCE : C ≤ E := le_max_left _ _
  have hKE : K ≤ E := le_max_right _ _
  have hEF : E ≤ F := (show E ≤ (E + 3) * 4 by omega).trans (le_max_right _ _)
  have hm {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  have he : ControlledCount A E e := hU.1.trans (hm hKE)
  have hm' : ControlledCount A E m := hU.2.1.trans (hm hKE)
  have hUb (i : Fin m) (j : Fin e) : (rationalHeight (U i j) : ℝ) ≤ Q A E :=
    (hU.2.2.1 i j).trans (q_le hA hKE)
  have hprod (i : Fin m) (j : Fin d) : (rationalHeight ((U * T) i j) : ℝ) ≤ Q A F :=
    (matrix_height_mul hA (by simpa only [Fintype.card_fin] using he)
      U T hUb (fun i j => (hT i j).trans (q_le hA hCE)) i j).trans
      (q_le hA (le_max_right _ _))
  have hUker : LinearMap.ker (RatNSpec.realMap U) = V := hU.2.2.2.2
  have hker : LinearMap.ker (RatNSpec.realMap (U * T)) = V.comap (RatNSpec.realMap T) := by
    ext z
    rw [LinearMap.mem_ker, realMap_mul, Submodule.mem_comap, ← hUker, LinearMap.mem_ker]
  have hb (j : ℕ) := hD A N j d (Fin m) hA (hd.trans (hm (hCE.trans hEF)))
    (by simpa only [Fintype.card_fin] using (show ControlledCount A F m from hm'.trans (hm hEF)))
    (U * T) hprod
  refine ⟨hker ▸ (hb 1).1, ?_⟩
  intro j z hj hz
  have hsmall : RatNSpec.Small true A E N j (fun i => RatNSpec.realMap T z i -
      (Classical.choose hz) i) := (RatN.smallRj A E N j _).mpr (rj_mono hA hCE (Classical.choose_spec hz).2)
  have hr : RatNSpec.realMap U (RatNSpec.realMap T z - Classical.choose hz) =
      RatNSpec.realMap (U * T) z := by
    have ha : RatNSpec.realMap U (Classical.choose hz) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hUker]
      exact (Classical.choose_spec hz).1
    rw [map_sub, ha, sub_zero, realMap_mul]
  have hh := small_map hA (by simpa only [Fintype.card_fin] using hm')
    (by simpa only [Fintype.card_fin] using he) U _ hUb hsmall
  change RatNSpec.Small true A (matrixExponent E) N j
    (RatNSpec.realMap U (RatNSpec.realMap T z - Classical.choose hz)) at hh
  rw [hr] at hh
  obtain ⟨x, hx, hnear⟩ := (hb j).2 z (small_mono (q_le hA (le_max_left _ _)) hh)
  exact ⟨x, hker ▸ hx, hnear⟩


/-- Assemble the final horizontal space from the projection of the common
paired kernel and the inverse image of the isotropic space. The two kinds
of lifts express its exact commutator condition. -/
private theorem assembleHorizontalConclusion (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N₀ n k r d l e : ℕ)
      (N R : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis M d) (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (q : S →ₗ⁅ℝ⁆ R.Algebra)
      (η : (N.lowerCentral (n + 2)).toSubmodule →ₗ[ℝ] ℝ)
      (ζ : (R.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin l → ℝ))
      (J : Matrix (Fin e) (Fin l) ℚ)
      (P : Submodule ℝ S) (W₀ : Submodule ℝ (Fin l → ℝ))
      (W₁ : Submodule ℝ (Fin e → ℝ)),
      2 ≤ A → 0 < N₀ →
      ControlledHorizontalCoordinates B A C c →
      ControlledSubspace A C W₀ → ControlledSubspace A C W₁ →
      (∀ i j, (rationalHeight (J i j) : ℝ) ≤ Q A C) →
      topCharacterWeight M (n + 2) η = n + 2 →
      (∀ (z : S) (a b : (N.lowerCentral (n + 2)).toSubmodule)
        (hz : q z ∈ R.lowerCentral (n + 1)), z.val = (a.val, b.val) →
        ζ ⟨q z, hz⟩ = η (a - b)) →
      (∀ Y : Fin (n + 1) → S, (∀ i, Y i ∈ P) →
        ζ (leftNestedBracket R (n + 1) (q ∘ Y)) = 0) →
      (∀ x, c (horizontalProjection N x) ∈ W₀ →
        ∃ z : S, z ∈ P ∧ z.val.1 - x ∈ M.lieLayer 2) →
      (∀ x y, RatNSpec.realMap J (c (horizontalProjection N x)) ∈ W₁ →
        RatNSpec.realMap J (c (horizontalProjection N y)) ∈ W₁ →
        ∃ z : S, z ∈ P ∧ z.val = (⁅x, y⁆, 0)) →
      (∀ β, 0 < totalDegree β.val →
        let x := c (horizontalProjection N (p.coefficient β))
        (∃ w ∈ W₀, Rj A C N₀ (totalDegree β.val) (x - w)) ∧
        (∃ w ∈ W₁, Rj A C N₀ (totalDegree β.val) (RatNSpec.realMap J x - w))) →
      HorizontalConclusion B A D N₀ (n + 2) p η := by
  classical
  obtain ⟨K, hK⟩ := approximatePreimage C
  let E := max C K
  obtain ⟨F, hF⟩ := approximateIntersection E
  obtain ⟨G, hG⟩ := RatN.quotientMembership F
  let D := max E (max F G)
  refine ⟨D, ?_⟩
  intro A N₀ n k r d l e N R M B p S q η ζ c J P W₀ W₁
    hA hN hc hW₀ hW₁ hJ hw hext hkill htail hhead hcoeff
  have hCE : C ≤ E := le_max_left _ _
  have hKE : K ≤ E := le_max_right _ _
  have hED : E ≤ D := le_max_left _ _
  have hFD : F ≤ D := (le_max_left F G).trans (le_max_right E _)
  have hGD : G ≤ D := (le_max_right F G).trans (le_max_right E _)
  have hCD := hCE.trans hED
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  let U := W₁.comap (RatNSpec.realMap J)
  obtain ⟨hU, hpre⟩ := hK A N₀ l e hA hN hc.2.1 W₁ J hW₁ hJ
  obtain ⟨hW, hinter⟩ := hF A N₀ l hA hN W₀ U
    (controlledSubspace_mono hA hCE hW₀) (controlledSubspace_mono hA hKE hU)
  let W := (W₀ ⊓ U).comap c.toLinearMap
  have hWmap : W.map c.toLinearMap = W₀ ⊓ U :=
    Submodule.map_comap_eq_of_surjective c.surjective _
  refine ⟨W, l, c, ?_, ?_, ?_, ?_⟩
  · exact ⟨hc.1.trans (hpow hCD), hc.2.1.trans (hpow hCD),
      fun i j => height_mono (hc.2.2 i j) (q_le hA hCD)⟩
  · rw [hWmap]
    exact controlledSubspace_mono hA hFD hW
  · intro β hβ
    rw [hWmap]
    obtain ⟨hc₀, hc₁⟩ := hcoeff β hβ
    obtain ⟨x, hx, hxe⟩ := hc₀
    obtain ⟨y, hy, hye⟩ := hpre (totalDegree β.val)
      (c (horizontalProjection N (p.coefficient β))) hβ hc₁
    have hclose := hinter (totalDegree β.val) (c (horizontalProjection N (p.coefficient β))) hβ
      ⟨x, hx, rj_mono hA hCE hxe⟩ ⟨y, hy, rj_mono hA hKE hye⟩
    obtain ⟨m, T, ⟨hl, hm, hT, hs, hk⟩, hR⟩ :=
      (hG A N₀ (totalDegree β.val) l hA (W₀ ⊓ U)
        (c (horizontalProjection N (p.coefficient β)))).2 hW hclose
    exact ⟨m, T, ⟨hl.trans (hpow hGD), hm.trans (hpow hGD),
      fun i j => (hT i j).trans (q_le hA hGD), hs, hk⟩, rj_mono hA hGD hR⟩
  · intro X hX
    have hx (i : Fin (n + 2)) : c (horizontalProjection N (X i)) ∈ W₀ ⊓ U := hX i
    obtain ⟨z, hz, hz'⟩ := hhead (X 0) (X (0 : Fin (n + 1)).succ)
      (hx 0).2 (hx (0 : Fin (n + 1)).succ).2
    choose y hy hy' using fun j : Fin n => htail (X j.succ.succ) (hx j.succ.succ).1
    let Y : Fin (n + 1) → S := Fin.cons z y
    have hY (i : Fin (n + 1)) : Y i ∈ P := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hz
      · simpa only [Y, Fin.cons_succ] using hy j
    apply annihilatesBracket M S q η ζ hw hext X Y hz'
      (fun j => by simpa only [Y, Fin.cons_succ] using hy' j)
    exact hkill Y hY

/-- In any linear quotient which kills the second layer, the normalized
trajectory consists exactly of its degree-one monomials. -/
private theorem projectedLinearTrajectory {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (hk : 1 ≤ k) (f : N.Algebra →ₗ[ℝ] E)
    (hkill : ∀ x ∈ M.lieLayer 2, f x = 0) (hzero : p.eval 0 = 1) (x : Fin r → ℝ) :
    f (p.logPolynomial x) = ∑ i, x i • f (p.coefficient (unitIndex hk i)) := by
  classical
  have hconst : p.logPolynomial 0 = 0 := by
    apply (Bch.diffeomorphism N).1.injective
    exact hzero.trans ((ExpDerivative.exponential N).1.1).symm
  have hsubtract : f (p.logPolynomial x) = f (p.logPolynomial x - p.logPolynomial 0) := by
    rw [hconst, sub_zero]
  rw [hsubtract]
  simp only [AdaptedPolynomial.logPolynomial, ← Finset.sum_sub_distrib, map_sum]
  have hpiece (β : MultiIndex r k) :
      f (monomial β.val x • p.coefficient β - monomial β.val 0 • p.coefficient β) =
        if totalDegree β.val = 1 then monomial β.val x • f (p.coefficient β) else 0 := by
    by_cases hβ : totalDegree β.val = 1
    · have hm : monomial β.val 0 = 0 := monomial_zero_away (by omega)
      simp [hβ, hm]
    · rw [ite_eq_right hβ]
      by_cases hz : totalDegree β.val = 0
      · have h0 : ∀ j, β.val j = 0 := by
          intro j
          have hle := Finset.single_le_sum (f := β.val) (fun j _ => Nat.zero_le (β.val j))
            (Finset.mem_univ j)
          change β.val j ≤ totalDegree β.val at hle
          omega
        simp [monomial, h0]
      · have hdeg : 2 ≤ totalDegree β.val := by omega
        have hg : p.coefficient β ∈ M.lieLayer 2 :=
          M.decreasing hdeg (p.mem_layer β)
        simp [hkill _ hg]
  simp_rw [hpiece]
  rw [sum_linear_indices hk]
  simp only [monomial_unitIndex]

/-- Apply a horizontal off-diagonal equation to the paired trajectory, using
any linear splitting of the first layer. -/
private theorem scalarPairLogFormula {N : NilpotentLieGroup.{u,v}} {k r s : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (hk : 1 ≤ k) (hs : N.lowerCentral (s + 1) = ⊥)
    (J : LieIdeal ℝ N.Algebra) (hJ : (J : Set N.Algebra) = M.lieLayer 2)
    (hJ₂ : N.lowerCentral 2 ≤ J)
    (e : N.Algebra →ₗ[ℝ] N.Algebra) (he : ∀ x, x - e x ∈ J) (hkill : ∀ x ∈ J, e x = 0)
    (b : N.Algebra →ₗ[ℝ] ℝ) (hb : (offDiagonalIdeal N J).toSubmodule ≤ b.ker)
    (hp : p.eval 0 = 1) (h : Point r) (a γ : N.G) (ha : p.eval (realPoint h) = a * γ)
    (x : Fin r → ℝ) :
    let y := p.logPolynomial
    let uv := pairTrajectory p h a γ x
    b (N.log uv.1 - N.log uv.2) =
      b (y (x + realPoint h) - y (realPoint h) - y x) +
        b ⁅(2 : ℝ)⁻¹ • e (y (realPoint h)) - e (N.log a), e (y x)⁆ := by
  let gh := p.eval (realPoint h)
  let gn := p.eval x
  let gnh := p.eval (x + realPoint h)
  have hlog (x : Fin r → ℝ) : N.log (p.eval x) = p.logPolynomial x :=
    (Bch.diffeomorphism N).1 _
  have he' (x : Fin r → ℝ) := projectedLinearTrajectory p hk e
    (fun y hy => hkill y (by change y ∈ (J : Set N.Algebra); rwa [hJ])) hp x
  have hadd : N.log gnh - (N.log gh + N.log gn) ∈ J := by
    let z := N.log gnh - (N.log gh + N.log gn)
    have hz : e z = 0 := by
      simp only [z, gnh, gh, gn, hlog, map_sub, map_add, he', Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    simpa only [hz, sub_zero] using he z
  let I := offDiagonalIdeal N J
  let P := idealProjection I
  let bq := I.toSubmodule.liftQ b hb
  have bqP (z : N.Algebra) : bq (P z) = b z := rfl
  have hPE (z : N.Algebra) (t : N.Algebra) : ⁅P z, P t⁆ = ⁅P (e z), P (e t)⁆ := by
    have hx (u v : N.Algebra) (hv : v ∈ J) : P ⁅u, v⁆ = 0 := by
      change LieSubmodule.Quotient.mk' I ⁅u, v⁆ = 0
      exact (LieSubmodule.Quotient.mk_eq_zero I).mpr
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hv)
    have h₁ : ⁅P z, P t⁆ - ⁅P (e z), P t⁆ = 0 := by
      rw [← sub_lie, ← map_sub, ← LieHom.map_lie, ← lie_skew (z - e z) t, map_neg, hx _ _ (he _), neg_zero]
    have h₂ : ⁅P (e z), P t⁆ - ⁅P (e z), P (e t)⁆ = 0 := by
      rw [← lie_sub, ← map_sub, ← LieHom.map_lie, hx _ _ (he _)]
    exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂)
  have hid := offDiagonal N s J a γ gh gn gnh hs hJ₂ ha hadd
  change P (N.log (a⁻¹ * gnh * γ⁻¹) - N.log gn) =
    P (N.log gnh - N.log gh - N.log gn) +
      ⁅(2 : ℝ)⁻¹ • P (N.log gh) - P (N.log a), P (N.log gn)⁆ at hid
  have hbr : ⁅(2 : ℝ)⁻¹ • P (N.log gh) - P (N.log a), P (N.log gn)⁆ =
      P ⁅(2 : ℝ)⁻¹ • e (N.log gh) - e (N.log a), e (N.log gn)⁆ := by
    calc
      _ = ⁅P ((2 : ℝ)⁻¹ • N.log gh - N.log a), P (N.log gn)⁆ := by rw [map_sub, map_smul]
      _ = ⁅P (e ((2 : ℝ)⁻¹ • N.log gh - N.log a)), P (e (N.log gn))⁆ := hPE _ _
      _ = _ := by rw [map_sub, map_smul, LieHom.map_lie]
  rw [hbr] at hid
  have hh := congrArg bq hid
  change b (N.log (a⁻¹ * gnh * γ⁻¹) - N.log gn) =
    b (p.logPolynomial (x + realPoint h) - p.logPolynomial (realPoint h) - p.logPolynomial x) +
      b ⁅(2 : ℝ)⁻¹ • e (p.logPolynomial (realPoint h)) - e (N.log a), e (p.logPolynomial x)⁆
  simpa only [map_add, bqP, gh, gn, gnh, hlog] using hh

private def zeroIndex (r k : ℕ) : MultiIndex r k :=
  ⟨0, by simp [totalDegree]⟩

private theorem zeroIndex_degree (r k : ℕ) : totalDegree (zeroIndex r k).val = 0 := by
  simp [zeroIndex, totalDegree]

/-- Coefficients of the scalar paired equation after the logarithmic
off-diagonal identity. Its nonlinear correction contributes only to the
degree-one coefficients. -/
private theorem scalarPairCoefficientFormula {N : NilpotentLieGroup.{u,v}} {k r s : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (hk : 1 ≤ k) (hs : N.lowerCentral (s + 1) = ⊥)
    (J : LieIdeal ℝ N.Algebra) (hJ : (J : Set N.Algebra) = M.lieLayer 2)
    (hJ₂ : N.lowerCentral 2 ≤ J)
    (e : N.Algebra →ₗ[ℝ] N.Algebra) (he : ∀ x, x - e x ∈ J) (hkill : ∀ x ∈ J, e x = 0)
    (a b : N.Algebra →ₗ[ℝ] ℝ) (hb : (offDiagonalIdeal N J).toSubmodule ≤ b.ker)
    (hp : p.eval 0 = 1) (h : Point r) (ah γ : N.G) (ha : p.eval (realPoint h) = ah * γ)
    (c : MultiIndex r k → ℝ)
    (hc : ∀ x, let uv := pairTrajectory p h ah γ x
      (∑ β, monomial β.val x * c β) = a (N.log uv.2) + b (N.log uv.1 - N.log uv.2)) :
    ∀ β, 0 < totalDegree β.val →
      let y := fun α => b (p.coefficient α)
      let z := (2 : ℝ)⁻¹ • e (p.logPolynomial (realPoint h)) - e (N.log ah)
      c β = a (p.coefficient β) + translatedCoefficients h y β - y β +
        linearMonomialCoefficient hk (fun i => b ⁅z, e (p.coefficient (unitIndex hk i))⁆) β := by
  classical
  let y := fun α : MultiIndex r k => b (p.coefficient α)
  let z := (2 : ℝ)⁻¹ • e (p.logPolynomial (realPoint h)) - e (N.log ah)
  let u (i : Fin r) := b ⁅z, e (p.coefficient (unitIndex hk i))⁆
  let f (β : MultiIndex r k) := a (p.coefficient β) + translatedCoefficients h y β - y β +
    (∑ i, if unitIndex hk i = β then u i else 0) -
    (if β = zeroIndex r k then b (p.logPolynomial (realPoint h)) else 0)
  have heq : c = f := by
    apply coefficients_ext
    intro x
    have hlog : N.log (p.eval x) = p.logPolynomial x := (Bch.diffeomorphism N).1 _
    have hpr := projectedLinearTrajectory p hk e (fun x hx => by
      apply hkill x
      change x ∈ (J : Set N.Algebra)
      rwa [hJ]) hp x
    have hbr : b ⁅z, e (p.logPolynomial x)⁆ = ∑ i, x i * u i := by
      rw [hpr, lie_sum, map_sum]
      simp [u, lie_smul, map_smul, smul_eq_mul]
    have hformula := scalarPairLogFormula p hk hs J hJ hJ₂ e he hkill b hb hp h ah γ ha x
    have hcx := hc x
    dsimp only at hformula hcx
    rw [hcx, hformula]
    change a (N.log (p.eval x)) +
      (b (p.logPolynomial (x + realPoint h) - p.logPolynomial (realPoint h) - p.logPolynomial x) +
        b ⁅z, e (p.logPolynomial x)⁆) = _
    rw [hlog, hbr]
    have hshift := InvPairModel.translated_eval h y x
    simp only [smul_eq_mul] at hshift
    have hu : (∑ β : MultiIndex r k, monomial β.val x *
        (∑ i, if unitIndex hk i = β then u i else 0)) = ∑ i, x i * u i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite, monomial_unitIndex]
    have hconst : (∑ β : MultiIndex r k, monomial β.val x *
        (if β = zeroIndex r k then b (p.logPolynomial (realPoint h)) else 0)) =
          b (p.logPolynomial (realPoint h)) := by
      rw [Finset.sum_eq_single (zeroIndex r k)]
      · rw [ite_eq_left rfl]
        simp [zeroIndex, monomial]
      · intro β _ hβ
        simp [hβ]
      · simp
    simp only [f, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hu, hconst, hshift, map_sub]
    rw [show b (p.logPolynomial (x + realPoint h)) = ∑ j, monomial j.val (x + realPoint h) * y j by
      simp [AdaptedPolynomial.logPolynomial, map_sum, map_smul, y, smul_eq_mul]]
    have hy : b (p.logPolynomial x) = ∑ j, monomial j.val x * y j := by
      simp [AdaptedPolynomial.logPolynomial, map_sum, map_smul, y, smul_eq_mul]
    rw [hy]
    have ha : a (p.logPolynomial x) = ∑ j, monomial j.val x * a (p.coefficient j) := by
      simp [AdaptedPolynomial.logPolynomial, map_sum, map_smul, smul_eq_mul]
    rw [ha]
    abel
  intro β hβ
  have hb₀ : β ≠ zeroIndex r k := by
    intro he
    rw [he, zeroIndex_degree] at hβ
    omega
  rw [heq]
  simp [f, y, z, u, hb₀, linearMonomialCoefficient,
    InvMinimalShiftIsotropySpec.linearMonomialCoefficient]


/-- The linear part recorded by the pair construction uses the same unit
multi-indices as the arithmetic descent. -/
private theorem projectedLinearPartAt {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (hk : 1 ≤ k)
    (f : N.Algebra →ₗ[ℝ] E) (h : Point r) :
    f (linearPartAt p h) = ∑ i, (h i : ℝ) • f (p.coefficient (unitIndex hk i)) := by
  classical
  unfold linearPartAt
  rw [map_sum]
  calc
    _ = ∑ β : MultiIndex r k, if totalDegree β.val = 1 then
        monomial β.val (realPoint h) • f (p.coefficient β) else 0 := by
      apply Finset.sum_congr rfl
      intro β _
      split <;> simp
    _ = _ := by rw [sum_linear_indices hk]; simp [monomial_unitIndex, realPoint]

/-- A row killing [g,g₂] evaluates the bracket on the first-layer lifts. -/
private theorem bracketOfFirstLayer {N : NilpotentLieGroup.{u,v}}
    (J : LieIdeal ℝ N.Algebra) (b : N.Algebra →ₗ[ℝ] ℝ)
    (hb : (offDiagonalIdeal N J).toSubmodule ≤ b.ker)
    (e : N.Algebra →ₗ[ℝ] N.Algebra) (he : ∀ x, x - e x ∈ J)
    (x y : N.Algebra) :
    b ⁅x, y⁆ = b ⁅e x, e y⁆ := by
  have h (z t : N.Algebra) (ht : t ∈ J) : b ⁅z, t⁆ = 0 :=
    LinearMap.mem_ker.mp (hb (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z) ht))
  have h₁ : b ⁅x, y⁆ = b ⁅e x, y⁆ := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← sub_lie, ← lie_skew (x - e x) y, map_neg, h _ _ (he x), neg_zero]
  have h₂ : b ⁅e x, y⁆ = b ⁅e x, e y⁆ := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← lie_sub, h _ _ (he y)]
  exact h₁.trans h₂

/-- Specialize the scalar shift equations to the actual geometric pair and
combine the resulting isotropic space with its horizontal projection. -/
private theorem pairedCoefficientDescent (k r t C : ℕ) (hk : 1 ≤ k) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (t + 2 + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral (t + 2)).toSubmodule →ₗ[ℝ] ℝ),
        p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
        topCharacterWeight M (t + 2) η = t + 2 →
        PairedHorizontalData B p A C n (t + 2) η →
        HorizontalConclusion B A D n (t + 2) p η := by
  classical
  obtain ⟨E, hcoordinates⟩ := InvMinimalPairCoordinates.pairedCoordinates.{u,v} k r C
  let K := max C E
  obtain ⟨F, L, hisotropy⟩ := InvMinimalShiftIsotropy.shiftIsotropy k r K hk
  let Z := max E F
  obtain ⟨D, hassemble⟩ := assembleHorizontalConclusion.{u,v} Z
  refine ⟨D, L, ?_⟩
  intro A n N d M B hA hn hd hclass hB p η hp hpC hw data
  obtain ⟨coords⟩ := hcoordinates B p A n (t + 2) η hA hn.1 (by omega) hd hB data
  have hCK : C ≤ K := le_max_left _ _
  have hEK : E ≤ K := le_max_right _ _
  have hEZ : E ≤ Z := le_max_left _ _
  have hFZ : F ≤ Z := le_max_right _ _
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  let first := firstCoordinates B coords.hj
  let e := coords.firstLift.comp first
  have hfirstZero (x : N.Algebra) (hx : x ∈ M.lieLayer 2) : first x = 0 :=
    (firstCoordinates_kernel B coords.hj coords.tail_eq x).mp hx
  have he (x : N.Algebra) : x - e x ∈ coords.J := coords.lift_split x
  have hezero (x : N.Algebra) (hx : x ∈ coords.J) : e x = 0 := by
    have hx' : x ∈ M.lieLayer 2 := by
      change x ∈ (coords.J : Set N.Algebra) at hx
      rwa [← coords.layer_eq]
    change coords.firstLift (first x) = 0
    rw [hfirstZero x hx', map_zero]
  let v (i : Fin r) := first (p.coefficient (unitIndex hk i))
  let aRow (i : Fin coords.m) : N.Algebra →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ((RatNSpec.realMap coords.aMatrix).comp
      (coords.c.toLinearMap.comp (horizontalProjection N)))
  let bRow (i : Fin coords.m) : N.Algebra →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ((RatNSpec.realMap coords.bMatrix).comp B.basis.equivFun.toLinearMap)
  have hbRow (i : Fin coords.m) : (offDiagonalIdeal N coords.J).toSubmodule ≤ (bRow i).ker := by
    intro x hx
    have hz := LinearMap.mem_ker.mp (coords.b_kills hx)
    exact LinearMap.mem_ker.mpr (congrFun hz i)
  let form (i : Fin coords.m) : (Fin coords.j → ℝ) →ₗ[ℝ] (Fin coords.j → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => bRow i ⁅coords.firstLift x, coords.firstLift y⁆)
      (fun x y z => by simp only [map_add, add_lie])
      (fun a x y => by simp only [map_smul, smul_lie])
      (fun x y z => by simp only [map_add, lie_add])
      (fun a x y => by simp only [map_smul, lie_smul])
  have hform (i : Fin coords.m) (x y : Fin coords.j → ℝ) :
      form i x y = bRow i ⁅coords.firstLift x, coords.firstLift y⁆ := rfl
  have hv (i : Fin r) (j : Fin coords.j) : |v i j| ≤ Q A K := by
    change |B.basis.repr (p.coefficient (unitIndex hk i)) (Fin.castLE coords.hj j)| ≤ _
    exact ((norm_le_pi_norm (B.basis.equivFun (p.coefficient (unitIndex hk i)))
      (Fin.castLE coords.hj j)).trans (hpC _)).trans (q_le hA hCK)
  have hbox (h : Point r) (hh : h ∈ coords.H') : InBox n h :=
    mem_box.mp (data.bounded_shifts (coords.subset hh))
  have hnear (i : Fin coords.m) (β : MultiIndex r k) (hβ : 0 < totalDegree β.val)
      (h : Point r) (hh : h ∈ coords.H') :
      let vh : Fin coords.j → ℝ := ∑ j, (h j : ℝ) • v j
      let correction := linearMonomialCoefficient hk
        (fun j => form i ((1 / 2 : ℝ) • vh - (fun z => Int.fract (vh z))) (v j)) β
      Rj A K n (totalDegree β.val) (fun _ : Fin 1 =>
        aRow i (p.coefficient β) + translatedCoefficients h (fun α => bRow i (p.coefficient α)) β -
          bRow i (p.coefficient β) + correction) := by
    let sh : data.H := ⟨h, coords.subset hh⟩
    let pt : data.P.Algebra →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp ((RatNSpec.realMap coords.T).comp data.BX.basis.equivFun.toLinearMap)
    let c (α : MultiIndex r k) := pt ((data.g sh).coefficient α)
    have hc (x : Fin r → ℝ) :
        let uv := pairTrajectory p h (data.a sh) (data.γ sh) x
        (∑ α, monomial α.val x * c α) =
          aRow i (N.log uv.2) + bRow i (N.log uv.1 - N.log uv.2) := by
      let uv := pairTrajectory p h (data.a sh) (data.γ sh) x
      have hlog : (data.l ((data.g sh).logPolynomial x)).val = (N.log uv.1, N.log uv.2) :=
        (data.trajectory sh x).1
      have heq := congrFun (coords.row_split ((data.g sh).logPolynomial x)) i
      rw [hlog] at heq
      change pt ((data.g sh).logPolynomial x) =
        aRow i (N.log uv.2) + bRow i (N.log uv.1 - N.log uv.2) at heq
      simpa only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, smul_eq_mul, c] using heq
    have hcoef := scalarPairCoefficientFormula p hk hclass coords.J coords.layer_eq
      coords.derived_le e he hezero (aRow i) (bRow i) (hbRow i) hp h (data.a sh) (data.γ sh)
      (data.factorization sh) c hc β hβ
    let vh : Fin coords.j → ℝ := ∑ j, (h j : ℝ) • v j
    have hpoly : first (p.logPolynomial (realPoint h)) = vh :=
      projectedLinearTrajectory p hk first hfirstZero hp (realPoint h)
    have hpart : first (linearPartAt p h) = vh := projectedLinearPartAt p hk first h
    have haf : first (N.log (data.a sh)) = fun z => Int.fract (vh z) := by
      funext z
      have hfrac := data.fractional sh coords.j coords.hj coords.tail_eq z
      change first (N.log (data.a sh)) z = Int.fract (first (linearPartAt p h) z) at hfrac
      rwa [hpart] at hfrac
    have hleft : (2 : ℝ)⁻¹ • e (p.logPolynomial (realPoint h)) - e (N.log (data.a sh)) =
        coords.firstLift ((1 / 2 : ℝ) • vh - (fun z => Int.fract (vh z))) := by
      change (2 : ℝ)⁻¹ • coords.firstLift (first (p.logPolynomial (realPoint h))) -
        coords.firstLift (first (N.log (data.a sh))) = _
      rw [hpoly, haf, map_sub, map_smul, one_div]
    have hcoef' : c β = aRow i (p.coefficient β) +
        translatedCoefficients h (fun α => bRow i (p.coefficient α)) β - bRow i (p.coefficient β) +
        linearMonomialCoefficient hk
          (fun j => form i ((1 / 2 : ℝ) • vh - (fun z => Int.fract (vh z))) (v j)) β := by
      dsimp only at hcoef
      rw [hleft] at hcoef
      exact hcoef
    dsimp only
    rw [← hcoef']
    obtain ⟨hN, hj, q, a, err, hq, hqb, herror⟩ := coords.residual sh hh β hβ
    apply rj_mono hA hEK
    exact ⟨hN, hj, q, (fun _ => a i), (fun _ => err i), hq, hqb, fun _ => herror i⟩
  obtain ⟨_, W₁, hW₁, hvW, hiso⟩ := hisotropy A n coords.j coords.m hA hn
    (coords.dim_first.trans (hpow hEK)) (coords.dim_rows.trans (hpow hEK))
    v form (fun i β => aRow i (p.coefficient β)) (fun i β => bRow i (p.coefficient β)) coords.H'
    hv (fun i j w => height_mono (coords.bracket_height i j w) (q_le hA hEK))
    hbox ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA hEK)).trans coords.dense)
    hnear
  let q := data.L.comp data.l.symm.toLieHom
  let P := LinearMap.ker
    (((RatNSpec.realMap coords.T).comp data.BX.basis.equivFun.toLinearMap).comp
      data.l.symm.toLinearEquiv.toLinearMap)
  have hmem (z : data.S) :
      z ∈ P ↔ RatNSpec.realMap coords.T (data.BX.basis.equivFun (data.l.symm z)) = 0 := Iff.rfl
  have hext (z : data.S) (a b : (N.lowerCentral (t + 2)).toSubmodule)
      (hz : q z ∈ data.R.lowerCentral (t + 1)) (he : z.val = (a.val, b.val)) :
      data.ζ coords.representative ⟨q z, hz⟩ = η (a - b) := by
    apply data.frequency coords.representative (data.l.symm z) a b hz
    rwa [data.l.apply_symm_apply]
  have hkill (Y : Fin (t + 1) → data.S) (hY : ∀ i, Y i ∈ P) :
      data.ζ coords.representative (leftNestedBracket data.R (t + 1) (q ∘ Y)) = 0 :=
    coords.kills_shorter (data.l.symm ∘ Y) (fun i => (hmem (Y i)).mp (hY i))
  have htail (x : N.Algebra) (hx : coords.c (horizontalProjection N x) ∈ coords.W₀) :
      ∃ z : data.S, z ∈ P ∧ z.val.1 - x ∈ M.lieLayer 2 := by
    obtain ⟨z, hz, _, hz'⟩ := coords.lift_exact x hx
    refine ⟨data.l z, (hmem _).mpr (by rwa [data.l.symm_apply_apply]), ?_⟩
    change (data.l z).val.1 - x ∈ (coords.J : Set N.Algebra) at hz'
    simpa only [coords.layer_eq] using hz'
  have hhead (x y : N.Algebra)
      (hx : RatNSpec.realMap coords.firstMatrix (coords.c (horizontalProjection N x)) ∈ W₁)
      (hy : RatNSpec.realMap coords.firstMatrix (coords.c (horizontalProjection N y)) ∈ W₁) :
      ∃ z : data.S, z ∈ P ∧ z.val = (⁅x, y⁆, 0) := by
    have hx' : first x ∈ W₁ := by
      change firstLayerCoords B coords.hj x ∈ W₁
      rwa [← coords.first_eq]
    have hy' : first y ∈ W₁ := by
      change firstLayerCoords B coords.hj y ∈ W₁
      rwa [← coords.first_eq]
    have hz : RatNSpec.realMap coords.bMatrix (B.basis.equivFun ⁅x, y⁆) = 0 := by
      funext i
      change bRow i ⁅x, y⁆ = 0
      rw [bracketOfFirstLayer coords.J (bRow i) (hbRow i) e he]
      exact hiso i (first x) (first y) hx' hy'
    obtain ⟨z, hz, hz'⟩ := coords.off_bracket x y hz
    exact ⟨data.l z, (hmem _).mpr (by rwa [data.l.symm_apply_apply]), hz'⟩
  apply hassemble A n t k r d coords.l coords.j N data.R M B p data.S q η
    (data.ζ coords.representative) coords.c coords.firstMatrix P coords.W₀ W₁ hA hn.1
    ⟨coords.horizontal_height.1.trans (hpow hEZ), coords.horizontal_height.2.1.trans (hpow hEZ),
      fun i j => height_mono (coords.horizontal_height.2.2 i j) (q_le hA hEZ)⟩
    (controlledSubspace_mono hA hEZ coords.W₀_controlled) (controlledSubspace_mono hA hFZ hW₁)
    (fun i j => (coords.first_height i j).trans (q_le hA hEZ)) hw hext hkill htail hhead
  intro β hβ
  constructor
  · obtain ⟨w, hw, hnear⟩ := coords.coefficient_near β hβ
    exact ⟨w, hw, rj_mono hA hEZ hnear⟩
  · rw [coords.first_eq]
    by_cases hdegree : totalDegree β.val = 1
    · obtain ⟨i, rfl⟩ := exists_unitIndex_of_degree_one hk β hdegree
      rw [unitIndex_degree]
      obtain ⟨w, hw, hnear⟩ := hvW i
      exact ⟨w, hw, rj_mono hA hFZ hnear⟩
    · have hhigh : 2 ≤ totalDegree β.val := by omega
      have hzero := hfirstZero (p.coefficient β) (M.decreasing hhigh (p.mem_layer β))
      change ∃ w ∈ W₁, Rj A Z n (totalDegree β.val) (first (p.coefficient β) - w)
      rw [hzero]
      exact ⟨0, W₁.zero_mem, by simpa only [sub_zero] using rj_zero (C := Z) hA hn.1 hβ⟩

theorem minimalWeight : minimalWeightStatement.{u,v} := by
  intro k r s hs ih C
  by_cases hr : r = 0
  · subst r
    obtain ⟨D, hzero⟩ := zeroVariableHorizontal.{u,v} k C
    refine ⟨D, 0, ?_⟩
    intro A n N d M B hA _ hd hs' hB p η _ _ _ _ _ _ _ _ _
    exact hzero A n s N d M B hA (by omega) hd hs' hB p η
  · by_cases hk : 1 ≤ k
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
      obtain ⟨E, L₁, hCE, hpaired⟩ := normalizedHasPairedHorizontalData k r (t + 2)
        (Nat.pos_of_ne_zero hr) hs (ih (t + 1) (by omega) (by omega)) C
      obtain ⟨D, L₂, hdescent⟩ := pairedCoefficientDescent.{u,v} k r t E hk
      refine ⟨D, max L₁ L₂, ?_⟩
      intro A n N d M B hA hn hd hclass hB p η F hp hpC hη hw hηC hηF hF hmean
      have hlong {L : ℕ} (h : L ≤ max L₁ L₂) : LongEnough A L n :=
        ⟨hn.1, (InvSize.boundsMonotone A L _ hA h).1.trans hn.2⟩
      obtain ⟨data⟩ := hpaired A n N d M B hA (hlong (le_max_left _ _)) hd hclass hB p η F
        hp hpC hη hw hηC hηF hF hmean
      have hmono := InvSize.boundsMonotone A C E hA hCE
      exact hdescent A n N d M B hA (hlong (le_max_right _ _)) (hd.trans hmono.1) hclass
        (fun i j l => height_mono (hB i j l) hmono.2) p η hp (fun β => (hpC β).trans hmono.2) hw data
    · refine ⟨0, 0, ?_⟩
      intro A n N d M B hA hn hd hclass hB p η F hp hpC hη hw hηC hηF hF hmean
      have hweight := (Bracket.weight M (by omega) hclass η hη).2
      omega

end LocalUniformity.InvMinimal

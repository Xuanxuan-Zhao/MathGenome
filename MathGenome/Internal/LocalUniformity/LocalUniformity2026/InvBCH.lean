import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvBCH
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentBCH
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial
open scoped Manifold ContDiff LocalUniformity.BchPolynomialSpec

namespace LocalUniformity.InvBCH

open BchPolynomialSpec InvBCHSpec
open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [RealLieBracket E]

private def bracketCLM : E →L[ℝ] E →L[ℝ] E :=
  (LinearMap.mk₂ ℝ (fun x y : E => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul).toContinuousBilinearMap

@[simp] private theorem bracketCLM_apply (x y : E) : bracketCLM x y = ⁅x, y⁆ := rfl

private theorem smooth_word (w : Word (FormalBCH.Two ℚ)) :
    ContDiff ℝ ∞ (fun p : E × E => w.eval (k := ℚ) (inputMap p.1 p.2)) := by
  induction w with
  | letter a =>
    change ContDiff ℝ ∞ (fun p : E × E => (a 0 : ℝ) • p.1 + (a 1 : ℝ) • p.2)
    exact (contDiff_fst.const_smul _).add (contDiff_snd.const_smul _)
  | bracket a b ha hb =>
    simpa only [Word.eval, Function.comp_apply, bracketCLM_apply] using
      (bracketCLM.contDiff.comp ha).clm_apply hb

private theorem smooth_polynomial (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
    ContDiff ℝ ∞ (fun p : E × E => P.eval (inputMap p.1 p.2)) := by
  induction P with
  | nil => exact contDiff_const
  | cons a P ih =>
    change ContDiff ℝ ∞ (fun p : E × E =>
      (a.1 : ℝ) • a.2.eval (k := ℚ) (inputMap p.1 p.2) + NilpotentBCH.Polynomial.eval (inputMap p.1 p.2) P)
    exact ((smooth_word a.2).const_smul _).add ih

theorem smooth_conditional : InvBCHSpec.smoothStatement.{u} := by
  intro E _ _ _ _ s
  exact smooth_polynomial (polynomialValue s)

private abbrev coordinateGroup {E : Type u} [LieRing E] [LieAlgebra ℝ E]
    (h : BchPolynomialSpec.groupStatement.{u}) (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) : Group E :=
  letI : Mul E := ⟨lawValue s⟩
  letI : One E := ⟨0⟩
  letI : Inv E := ⟨Neg.neg⟩
  Group.ofLeftAxioms (h s hs).1 (fun x => ((h s hs).2.1 x).1)
    (fun x => ((h s hs).2.2 x).1)

private theorem coordinateLieGroup (h : BchPolynomialSpec.groupStatement.{u}) (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) :
    letI := coordinateGroup h s hs
    LieGroup (𝓘(ℝ, E)) ∞ E := by
  let := coordinateGroup h s hs
  change @LieGroup ℝ _ E _ E _ _ (𝓘(ℝ, E)) ∞ E (coordinateGroup h s hs) _ _
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.mpr (smooth_conditional (E := E) s)
  · exact contMDiff_iff_contDiff.mpr (contDiff_id.neg : ContDiff ℝ ∞ (fun x : E => -x))

theorem group_conditional (h : BchPolynomialSpec.groupStatement.{u}) :
    InvBCHSpec.groupStatement.{u} := by
  intro E _ _ _ _ s hs
  exact ⟨coordinateGroup h s hs, coordinateLieGroup h s hs, fun _ _ => rfl, rfl, fun _ => rfl⟩

theorem naturality_conditional (h : BchPolynomialSpec.naturalityStatement.{u,v}) :
    InvBCHSpec.naturalityStatement.{u,v} := by
  intro E F _ _ _ _ _ _ _ _ s t hs ht f
  exact ⟨f.toLinearMap.toContinuousLinearMap.contDiff, h s t hs ht f⟩

section Commuting

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

private theorem eval_commuting (x y : L) (h : ⁅x, y⁆ = 0)
    (w : Word (FormalBCH.Two ℚ)) :
    match w with
    | .letter _ => True
    | .bracket _ _ => w.eval (k := ℚ) (inputMap x y) = 0 := by
  induction w with
  | letter => trivial
  | bracket a b ha hb =>
    cases a with
    | bracket a₁ a₂ =>
      change ⁅_, _⁆ = 0
      rw [show (Word.bracket a₁ a₂).eval (k := ℚ) (inputMap x y) = 0 from ha, zero_lie]
    | letter a =>
      cases b with
      | bracket b₁ b₂ =>
        change ⁅_, _⁆ = 0
        rw [show (Word.bracket b₁ b₂).eval (k := ℚ) (inputMap x y) = 0 from hb, lie_zero]
      | letter b =>
        have h' : ⁅y, x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
        change ⁅a 0 • x + a 1 • y, b 0 • x + b 1 • y⁆ = 0
        simp [h, h']

private theorem eval_append (f : FormalBCH.Two ℚ → L)
    (P Q : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
    (P ++ Q : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)).eval f = P.eval f + Q.eval f := by
  simp [NilpotentBCH.Polynomial.eval]

private theorem eval_coefficient_commuting (x y : L) (h : ⁅x, y⁆ = 0)
    (n : ℕ) (hn : 1 < n) :
    (coefficientPolynomial ℚ n).eval (inputMap x y) = 0 := by
  unfold NilpotentBCH.Polynomial.eval
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨⟨q, w⟩, hw, rfl⟩ := List.mem_map.mp hv
  have hwlen := (coefficient_spec ℚ n).1 (q, w) hw
  cases w with
  | letter a =>
    change 1 = n at hwlen
    omega
  | bracket a b =>
    rw [show (Word.bracket a b).eval (k := ℚ) (inputMap x y) = 0 from
      eval_commuting x y h (.bracket a b), smul_zero]

private theorem law_commuting (first : BchPolynomialSpec.firstTermsStatement.{u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ L L s = ⊥)
    (x y : L) (h : ⁅x, y⁆ = 0) : lawValue s x y = x + y := by
  cases s with
  | zero =>
    have hz (z : L) : z = 0 := by
      have hm : z ∈ LieModule.lowerCentralSeries ℝ L L 0 := by simp
      rwa [hs, LieSubmodule.mem_bot] at hm
    exact (hz _).trans (hz _).symm
  | succ s =>
    change (truncatedPolynomial ℚ (s + 1)).eval (inputMap x y) = x + y
    clear hs
    induction s with
    | zero =>
      change ((coefficientPolynomial ℚ 0 ++ (coefficientPolynomial ℚ 1 ++ [])) :
        NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)).eval (inputMap x y) = x + y
      simp only [List.append_nil, eval_append, (first x y).1, (first x y).2.1, zero_add]
    | succ s ih =>
      unfold truncatedPolynomial
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, eval_append,
        eval_coefficient_commuting x y h _ (by omega), add_zero]
      exact ih

end Commuting

omit [FiniteDimensional ℝ E] in
/-- Each group lower-central term lives inside the corresponding Lie ideal. -/
private theorem coordinateNilpotent (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) :
    letI := coordinateGroup groupLaw s hs
    Group.IsNilpotent E := by
  let := coordinateGroup groupLaw s hs
  let C := LieModule.lowerCentralSeries ℝ E E
  have lower (n : ℕ) : ∀ x ∈ (⊤ : Subgroup E).lowerCentralSeries n, x ∈ C n := by
    induction n with
    | zero => exact fun x _ => by simp [C]
    | succ n ih =>
      let I := C (n + 1)
      let q : E →ₗ⁅ℝ⁆ E ⧸ I :=
        { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }
      have hq : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' I
      have ht : LieModule.lowerCentralSeries ℝ (E ⧸ I) (E ⧸ I) s = ⊥ := by
        rw [← LieIdeal.lowerCentralSeries_map_eq s hq, hs, LieIdeal.map_eq_bot_iff]
        exact bot_le
      let := coordinateGroup groupLaw s ht
      let Q : E →* E ⧸ I :=
        { toFun := q
          map_one' := q.map_zero
          map_mul' := natural s s hs ht q }
      have hker (x : E) : x ∈ Q.ker ↔ x ∈ I :=
        LieSubmodule.Quotient.mk_eq_zero' (N := I)
      intro x hx
      apply (hker x).mp
      apply ((Subgroup.closure_le (K := Q.ker)).mpr ?_) ((Subgroup.mem_lowerCentralSeries_succ_iff _ n x).mp hx)
      rintro _ ⟨a, ha, b, _, rfl⟩
      change Q _ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      have hz : ⁅q b, q a⁆ = 0 := by
        rw [← q.map_lie]
        apply (LieSubmodule.Quotient.mk_eq_zero' (N := I)).mpr
        change ⁅b, a⁆ ∈ LieModule.lowerCentralSeries ℝ E E (n + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) (ih a ha)
      have hz' : ⁅q a, q b⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
      change lawValue s (q a) (q b) = lawValue s (q b) (q a)
      rw [law_commuting first s ht _ _ hz', law_commuting first s ht _ _ hz, add_comm]
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨s, eq_bot_iff.mpr ?_⟩
  intro x hx
  have hm := lower s x hx
  change x ∈ LieModule.lowerCentralSeries ℝ E E s at hm
  rw [hs, LieSubmodule.mem_bot] at hm
  exact Subgroup.mem_bot.mpr hm

omit [FiniteDimensional ℝ E] in
private theorem word_scale (w : Word (FormalBCH.Two ℚ)) (r : ℝ) (x y : E) :
    w.eval (k := ℚ) (inputMap (r • x) (r • y)) =
      r ^ w.length • w.eval (k := ℚ) (inputMap x y) := by
  induction w with
  | letter a =>
    change (a 0 : ℝ) • (r • x) + (a 1 : ℝ) • (r • y) =
      r ^ 1 • ((a 0 : ℝ) • x + (a 1 : ℝ) • y)
    simp [smul_add, smul_smul, mul_comm r]
  | bracket a b ha hb =>
    simp [Word.eval, Word.length, ha, hb, smul_lie, lie_smul, smul_smul, pow_add, mul_comm (r ^ b.length)]

omit [FiniteDimensional ℝ E] in
private theorem eval_scale (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
    (n : ℕ) (hP : P.Homogeneous n) (r : ℝ) (x y : E) :
    P.eval (inputMap (r • x) (r • y)) = r ^ n • P.eval (inputMap x y) := by
  induction P with
  | nil => exact (smul_zero _).symm
  | cons a P ih =>
    change (a.1 : ℝ) • a.2.eval (k := ℚ) (inputMap (r • x) (r • y)) +
      NilpotentBCH.Polynomial.eval (inputMap (r • x) (r • y)) P =
      r ^ n • ((a.1 : ℝ) • a.2.eval (k := ℚ) (inputMap x y) +
        NilpotentBCH.Polynomial.eval (inputMap x y) P)
    rw [word_scale, hP a List.mem_cons_self, ih (fun b hb => hP b (List.mem_cons_of_mem _ hb)),
      smul_add, smul_smul, smul_smul, mul_comm (a.1 : ℝ)]

/-- Derivative of the endpoint law in the second input, at the identity. -/
private def velocity (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) (x y : E) : E :=
  deriv (fun z : ℝ => P.eval (inputMap x (z • y))) 0

private theorem hasDerivAt_velocity (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
    (x y : E) :
    HasDerivAt (fun z : ℝ => P.eval (inputMap x (z • y))) (velocity P x y) 0 := by
  apply DifferentiableAt.hasDerivAt
  have h : ContDiff ℝ ∞ (fun z : ℝ => (x, z • y)) :=
    contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  exact ((smooth_polynomial P).comp h).differentiable (by simp) 0

private theorem velocity_append (P Q : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
    (x y : E) :
    velocity (P ++ Q) x y = velocity P x y + velocity Q x y := by
  exact ((hasDerivAt_velocity P x y).add (hasDerivAt_velocity Q x y)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => eval_append _ P Q) |>.deriv

/-- Scaling the base point multiplies this derivative by a power of degree n − 1. -/
private theorem high_velocity (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
    (n : ℕ) (hn : 2 < n) (hP : P.Homogeneous n) (x y : E) :
    HasDerivAt (fun t : ℝ => velocity P (t • x) y) 0 0 := by
  have hscale (t : ℝ) : velocity P (t • x) y = t ^ (n - 1) • velocity P x y := by
    by_cases ht : t = 0
    · subst t
      have hval (z : ℝ) : P.eval (inputMap (0 : E) (z • y)) =
          z ^ n • P.eval (inputMap (0 : E) y) := by
        simpa only [smul_zero] using eval_scale P n hP z 0 y
      have hd := (((hasDerivAt_id (0 : ℝ)).pow n).smul_const
        (P.eval (inputMap (0 : E) y))).congr_of_eventuallyEq (Filter.Eventually.of_forall hval)
      have hn1 : n - 1 ≠ 0 := by omega
      simp [velocity, hd.deriv, hn1]
    · have hval (z : ℝ) : P.eval (inputMap (t • x) (z • y)) =
          t ^ n • P.eval (inputMap x ((z * t⁻¹) • y)) := by
        rw [← eval_scale P n hP, smul_smul]
        congr 2
        field_simp
      have hg : HasDerivAt (fun z : ℝ => z * t⁻¹) t⁻¹ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const t⁻¹
      have hd := ((hasDerivAt_velocity P x y).scomp_of_eq 0 hg (by simp)).const_smul (t ^ n)
      have he := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)
      rw [velocity, he.deriv, smul_smul, show n = n - 1 + 1 by omega, pow_succ]
      rw [Nat.add_sub_cancel]
      simp [ht]
  have h := ((hasDerivAt_id (0 : ℝ)).pow (n - 1)).smul_const (velocity P x y)
  have hn' : n - 1 - 1 ≠ 0 := by omega
  simpa [hscale, hn'] using h

private theorem velocity_quadratic (first : BchPolynomialSpec.firstTermsStatement.{u})
    (s : ℕ) (x y : E) :
    HasDerivAt (fun t : ℝ => velocity (polynomialValue (s + 2)) (t • x) y)
      ((2 : ℝ)⁻¹ • ⁅x, y⁆) 0 := by
  induction s with
  | zero =>
    have he (a b : E) : (polynomialValue 2).eval (inputMap a b) =
        a + b + (2 : ℝ)⁻¹ • ⁅a, b⁆ := by
      have h := first a b
      dsimp at h
      change ((coefficientPolynomial ℚ 0 ++ (coefficientPolynomial ℚ 1 ++
        (coefficientPolynomial ℚ 2 ++ []))) :
        NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)).eval (inputMap a b) = _
      simp only [List.append_nil, eval_append, h.1, h.2.1, h.2.2, zero_add]
    have hv (t : ℝ) : velocity (polynomialValue 2) (t • x) y =
        y + t • ((2 : ℝ)⁻¹ • ⁅x, y⁆) := by
      have hd : HasDerivAt (fun z : ℝ => (t • x) + z • (y + t • ((2 : ℝ)⁻¹ • ⁅x, y⁆)))
          (y + t • ((2 : ℝ)⁻¹ • ⁅x, y⁆)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (y + t • ((2 : ℝ)⁻¹ • ⁅x, y⁆))).const_add (t • x)
      apply (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).deriv
      simp only [he, smul_lie, lie_smul, smul_add, add_assoc, smul_smul]
      rw [show (2 : ℝ)⁻¹ * (z * t) = z * (t * (2 : ℝ)⁻¹) by ring]
    simpa only [hv, Nat.zero_add, id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ)⁻¹ • ⁅x, y⁆)).const_add y)
  | succ s ih =>
    have he : polynomialValue (s + 1 + 2) =
        polynomialValue (s + 2) ++ coefficientPolynomial ℚ (s + 1 + 2) := by
      unfold polynomialValue truncatedPolynomial
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [he]
    have hh := high_velocity (coefficientPolynomial ℚ (s + 1 + 2)) _
      (by omega) (coefficient_spec ℚ _).1 x y
    exact ((ih.add hh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => velocity_append _ _ (t • x) y)).congr_deriv (add_zero _)

private theorem velocity_eq_fderiv (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
    (x y : E) :
    velocity P x y = fderiv ℝ (fun z : E => P.eval (inputMap x z)) 0 y := by
  have h : ContDiff ℝ ∞ (fun z : E => (x, z)) := contDiff_const.prodMk contDiff_id
  have hd := ((smooth_polynomial P).comp h).differentiable (by simp) (0 : E)
  have hline : HasDerivAt (fun z : ℝ => z • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv

private theorem smooth_velocity (s : ℕ) (y : E) :
    ContDiff ℝ ∞ (fun x : E => velocity (polynomialValue s) x y) := by
  let p := fun z : E × E => lawValue s z.1 z.2
  have hp : ContDiff ℝ ∞ p := smooth_conditional (E := E) s
  have hj : ContDiff ℝ ∞ (fun x : E => (x, (0 : E))) := contDiff_id.prodMk contDiff_const
  have he (x : E) :
      velocity (polynomialValue s) x y = fderiv ℝ p (x, 0) (0, y) := by
    rw [velocity_eq_fderiv]
    have hd : HasFDerivAt (fun z : E => (x, z))
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) 0 :=
      (hasFDerivAt_const x (0 : E)).prodMk (hasFDerivAt_id _)
    have h := ((hp.differentiable (by simp) (x, 0)).hasFDerivAt.comp 0 hd).fderiv
    exact congrArg (fun D : E →L[ℝ] E => D y) h
  simpa only [he, Function.comp_apply] using
    ((contDiff_infty_iff_fderiv.mp hp).2.comp hj).clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E => ((0 : E), y)))

private theorem fderiv_velocity (first : BchPolynomialSpec.firstTermsStatement.{u})
    (s : ℕ) (x y : E) :
    fderiv ℝ (fun a : E => velocity (polynomialValue (s + 2)) a y) 0 x =
      (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
  have h := (smooth_velocity (s + 2) y).differentiable (by simp) (0 : E)
  have hl : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique
    (velocity_quadratic first s x y)

private def coordinateModel (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) :
    NilpotentLieGroup.{u,u} where
  Model := E
  G := E
  group := coordinateGroup groupLaw s hs
  lieGroup := coordinateLieGroup groupLaw s hs
  nilpotent := coordinateNilpotent groupLaw first natural s hs

private theorem coordinate_field (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) (x y : E) :
    let N := coordinateModel groupLaw first natural s hs
    (mulInvariantVectorField (I := 𝓘(ℝ, N.Model)) (G := N.G)
      (show N.Algebra from y) x : E) = velocity (polynomialValue s) x y := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => lawValue s x z) 0 y = _
  rw [mfderiv_eq_fderiv, velocity_eq_fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def coordinateAlgebra (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ E E (s + 2) = ⊥) :
    E ≃ₗ⁅ℝ⁆ (coordinateModel groupLaw first natural (s + 2) hs).Algebra where
  toFun := fun x => x
  invFun := fun x => x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_lie' := by
    intro x y
    let := coordinateGroup groupLaw (s + 2) hs
    let V (w : E) (p : E) : E :=
      mulInvariantVectorField (G := E) (I := 𝓘(ℝ, E)) w p
    change (⁅x, y⁆ : E) = (VectorField.mlieBracket 𝓘(ℝ, E) (V x) (V y) (0 : E) : E)
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    have hfield (w : E) : V w = fun p => velocity (polynomialValue (s + 2)) p w :=
      funext fun p => coordinate_field groupLaw first natural _ hs p w
    rw [hfield, hfield]
    have hz (w : E) : velocity (polynomialValue (s + 2)) 0 w = w := by
      have he (t : ℝ) : lawValue (s + 2) 0 (t • w) = t • w :=
        ((groupLaw (s + 2) hs).2.1 _).1
      have hd : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)).deriv
    simp only [hz, fderiv_velocity first]
    have hxy : ⁅y, x⁆ = -⁅x, y⁆ := neg_eq_iff_eq_neg.mp (lie_skew x y)
    rw [hxy, smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num

open scoped Topology in
omit [FiniteDimensional ℝ E] in
private theorem integralCurve_unique {V : E → E} (hV : ContDiff ℝ 1 V)
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) (h₀ : f 0 = g 0) : f = g := by
  let A : Set ℝ := {t | f t = g t}
  have hcF : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hcG : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hA : IsClopen A := by
    refine ⟨isClosed_eq hcF hcG, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    have he : f t = g t := ht
    obtain ⟨K, U, hU, hLip⟩ := hV.contDiffAt (x := f t) |>.exists_lipschitzOnWith
    have hUF : ∀ᶠ z in 𝓝 t, f z ∈ U := (hf t).continuousAt hU
    have hUG : ∀ᶠ z in 𝓝 t, g z ∈ U := (hg t).continuousAt (he ▸ hU)
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => U)
      (Filter.Eventually.of_forall fun _ => hLip)
      (hUF.mono fun z hz => ⟨hf z, hz⟩) (hUG.mono fun z hz => ⟨hg z, hz⟩) he
  have hAll := hA.eq_univ ⟨0, h₀⟩
  exact funext fun t => show t ∈ A from hAll.symm ▸ Set.mem_univ t

set_option backward.isDefEq.respectTransparency false in
private theorem coordinate_exp (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u})
    (s : ℕ) (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥) (x : E) :
    let N := coordinateModel groupLaw first natural s hs
    N.exp (show N.Algebra from x) = (show N.G from x) := by
  let N := coordinateModel groupLaw first natural s hs
  change N.exp (show N.Algebra from x) = (show N.G from x)
  have hline (w : E) (t : ℝ) : velocity (polynomialValue s) (t • w) w = w := by
    have h (z : ℝ) : lawValue s (t • w) (z • w) = t • w + z • w :=
      law_commuting first _ hs _ _ (by simp [smul_lie, lie_smul])
    have hd : HasDerivAt (fun z : ℝ => t • w + z • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (t • w)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall h)).deriv
  have hId : N.IsExponential (fun a => a) := by
    refine ⟨rfl, fun w => ⟨?_, ?_⟩⟩
    · exact contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    · intro t
      let wE : E := w
      have hField := coordinate_field groupLaw first natural s hs (t • wE) wE
      have hv : (mulInvariantVectorField (I := 𝓘(ℝ, N.Model)) (G := N.G)
          w ((fun a : N.Algebra => (show N.G from a)) (t • w)) : E) = wE :=
        hField.trans (hline wE t)
      have hDer : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun z : ℝ => z • wE) t
          ((NormedSpace.fromTangentSpace t).symm 1) = wE := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun z : ℝ => z • wE) t 1 = wE
        rw [fderiv_apply_one_eq_deriv]
        exact (by simpa using (hasDerivAt_id t).smul_const wE :
          HasDerivAt (fun z : ℝ => z • wE) wE t).deriv
      exact hDer.trans hv.symm
  have hExp : N.IsExponential N.exp := Classical.epsilon_spec ⟨_, hId⟩
  let f : ℝ → E := fun t => N.exp (t • (show N.Algebra from x))
  have hdF (t : ℝ) : HasDerivAt f (velocity (polynomialValue s) (f t) x) t := by
    have hcd : ContDiff ℝ 1 f := contMDiff_iff_contDiff.mp (hExp.2 x).1
    have hd := (hcd.differentiable_one t).hasDerivAt
    have hh := (hExp.2 x).2 t
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t ((NormedSpace.fromTangentSpace t).symm 1) =
      mulInvariantVectorField (I := 𝓘(ℝ, N.Model)) (G := N.G) (show N.Algebra from x) (f t) at hh
    rw [coordinate_field groupLaw first natural s hs, mfderiv_eq_fderiv] at hh
    change deriv f t = _ at hh
    exact hd.congr_deriv hh
  have hdG (t : ℝ) : HasDerivAt (fun z : ℝ => z • x)
      (velocity (polynomialValue s) (t • x) x) t := by
    rw [hline]
    simpa using (hasDerivAt_id t).smul_const x
  have hInit : f 0 = (0 : ℝ) • x := by
    change N.exp ((0 : ℝ) • (show N.Algebra from x)) = _
    rw [zero_smul, hExp.1]
    rfl
  have hf := integralCurve_unique ((smooth_velocity s x).of_le (by simp)) hdF hdG hInit
  have he := congrFun hf 1
  change N.exp ((1 : ℝ) • (show N.Algebra from x)) = (1 : ℝ) • x at he
  simpa only [one_smul] using he

theorem realization_conditional (groupLaw : BchPolynomialSpec.groupStatement.{u})
    (first : BchPolynomialSpec.firstTermsStatement.{u})
    (natural : BchPolynomialSpec.naturalityStatement.{u,u}) :
    InvBCHSpec.realizationStatement.{u} := by
  intro E _ _ _ _ s hs
  have hs' : LieModule.lowerCentralSeries ℝ E E (s + 2) = ⊥ :=
    eq_bot_iff.mpr (hs ▸ LieModule.antitone_lowerCentralSeries ℝ E E (by omega))
  let N := coordinateModel groupLaw first natural (s + 2) hs'
  let a := coordinateAlgebra groupLaw first natural s hs'
  refine ⟨N, Equiv.refl E, a, contMDiff_id, contMDiff_id, ?_, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x y
    exact natural s (s + 2) hs hs' (LieHom.id : E →ₗ⁅ℝ⁆ E) x y
  · intro x
    change @mfderiv ℝ _ E _ _ E _ 𝓘(ℝ, E) E _ (chartedSpaceSelf E)
      E _ _ E _ 𝓘(ℝ, E) E _ (chartedSpaceSelf E) id 0 x = x
    rw [mfderiv_eq_fderiv, fderiv_id]
    rfl
  · exact coordinate_exp groupLaw first natural (s + 2) hs'
  · intro g
    change Function.invFun N.exp g = (show N.Algebra from g)
    have h : N.exp = fun x => (show N.G from x) :=
      funext (coordinate_exp groupLaw first natural (s + 2) hs')
    rw [h]
    exact Function.leftInverse_invFun (fun _ _ h => h) g

end

end LocalUniformity.InvBCH

universe v8_closure_8ecff4385449407e_u0 v8_closure_8ecff4385449407e_u1
theorem _root_.«LocalUniformity».«InvBCH».«group» : _root_.«LocalUniformity».«InvBCHSpec».«groupStatement».{v8_closure_8ecff4385449407e_u0} :=
  @_root_.«LocalUniformity».«InvBCH».«group_conditional».{v8_closure_8ecff4385449407e_u0} (@_root_.«LocalUniformity».«BchPolynomial».«group».{v8_closure_8ecff4385449407e_u0})
theorem _root_.«LocalUniformity».«InvBCH».«naturality» : _root_.«LocalUniformity».«InvBCHSpec».«naturalityStatement».{v8_closure_8ecff4385449407e_u0, v8_closure_8ecff4385449407e_u1} :=
  @_root_.«LocalUniformity».«InvBCH».«naturality_conditional».{v8_closure_8ecff4385449407e_u0, v8_closure_8ecff4385449407e_u1} (@_root_.«LocalUniformity».«BchPolynomial».«naturality».{v8_closure_8ecff4385449407e_u0, v8_closure_8ecff4385449407e_u1})
theorem _root_.«LocalUniformity».«InvBCH».«realization» : _root_.«LocalUniformity».«InvBCHSpec».«realizationStatement».{v8_closure_8ecff4385449407e_u0} :=
  @_root_.«LocalUniformity».«InvBCH».«realization_conditional».{v8_closure_8ecff4385449407e_u0} (@_root_.«LocalUniformity».«BchPolynomial».«group».{v8_closure_8ecff4385449407e_u0}) (@_root_.«LocalUniformity».«BchPolynomial».«firstTerms».{v8_closure_8ecff4385449407e_u0}) (@_root_.«LocalUniformity».«BchPolynomial».«naturality».{v8_closure_8ecff4385449407e_u0, v8_closure_8ecff4385449407e_u0})
theorem _root_.«LocalUniformity».«InvBCH».«smooth» : _root_.«LocalUniformity».«InvBCHSpec».«smoothStatement».{v8_closure_8ecff4385449407e_u0} :=
  @_root_.«LocalUniformity».«InvBCH».«smooth_conditional».{v8_closure_8ecff4385449407e_u0}

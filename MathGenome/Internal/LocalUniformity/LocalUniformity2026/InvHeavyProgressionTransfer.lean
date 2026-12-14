import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHeavyProgressionTransfer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators Matrix

namespace LocalUniformity.InvHeavyProgressionTransfer

open InvSizeSpec InvPolySpec InvOutsideSpec RatNSpec InvHeavyProgressionTransferSpec

noncomputable section

universe u v

variable {N P : NilpotentLieGroup.{u,v}}

open private horizontal_bch bch_adapted horizontal_matrix expand_monomial Rj_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
open private RatN.controlled_section RatN.realMap_mul RatN.matrix_height_mul RatN.count_le
  RatN.q_le RatN.q_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private controlled_span controlled_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

private def horizontalMap (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) :
    HorizontalSpace P →ₗ[ℝ] HorizontalSpace N :=
  (P.lowerCentral 2).toSubmodule.liftQ ((horizontalProjection N).comp J.toLinearMap) (by
    intro x hx
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr (lowerCentralMap J 2 ⟨x, hx⟩).property)

private theorem horizontalMap_apply (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (x : P.Algebra) :
    horizontalMap J (horizontalProjection P x) = horizontalProjection N (J x) := rfl

private theorem nestedBracket_map (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (s : ℕ) (X : Fin s → P.Algebra) :
    lowerCentralMap J s (leftNestedBracket P s X) =
      leftNestedBracket N s (fun j => J (X j)) := by
  apply Subtype.ext
  change J (leftNestedBracket P s X : P.Algebra) = _
  cases s with
  | zero => simp [leftNestedBracket]
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change J ⁅(leftNestedBracket P (n + 1) (fun j => X j.castSucc) : P.Algebra),
        X (Fin.last (n + 1))⁆ = _
      rw [J.map_lie, ih]
      rfl

private theorem projected_bracket (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (s : ℕ) (hs : 0 < s) (hcut : N.lowerCentral (s + 1) = ⊥)
    (W : Submodule ℝ (HorizontalSpace P)) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (h : ∀ X : Fin s → P.Algebra, (∀ j, horizontalProjection P (X j) ∈ W) →
      (η.comp (lowerCentralMap J s)) (leftNestedBracket P s X) = 0)
    (X : Fin s → N.Algebra) (hX : ∀ j, horizontalProjection N (X j) ∈ W.map (horizontalMap J)) :
    η (leftNestedBracket N s X) = 0 := by
  choose z hz heq using hX
  have hsur : Function.Surjective (horizontalProjection P) := Submodule.mkQ_surjective _
  choose Y hY using fun j => hsur (z j)
  rw [Bracket.horizontalBracket N s hs hcut X (fun j => J (Y j))
    (fun j => by rw [← horizontalMap_apply, hY, heq]), ← nestedBracket_map]
  exact h Y (fun j => hY j ▸ hz j)

private theorem coefficients_eq {r k d : ℕ} (a b : MultiIndex r k → Fin d → ℝ)
    (h : ∀ x : Fin r → ℝ, (∑ β, monomial β.val x • a β) = ∑ β, monomial β.val x • b β) :
    a = b := by
  classical
  let idx (β : MultiIndex r k) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm β.val
  have hinj : Function.Injective idx := fun _ _ he => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he)
  funext β i
  let pol (f : MultiIndex r k → Fin d → ℝ) : MvPolynomial (Fin r) ℝ :=
    ∑ α, MvPolynomial.monomial (idx α) (f α i)
  have eval_pol (f : MultiIndex r k → Fin d → ℝ) (x : Fin r → ℝ) :
      MvPolynomial.eval x (pol f) = (∑ α, monomial α.val x • f α) i := by
    simp only [pol, map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, monomial]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
    rfl
  have hp : pol a = pol b := MvPolynomial.funext fun x => by
    rw [eval_pol, eval_pol, h x]
  have coeff_pol (f : MultiIndex r k → Fin d → ℝ) :
      (pol f).coeff (idx β) = f β i := by
    simp [pol, MvPolynomial.coeff_monomial, hinj.eq_iff]
  simpa only [coeff_pol] using congrArg (fun p : MvPolynomial (Fin r) ℝ => p.coeff (idx β)) hp

private theorem logPolynomial_map {k r : ℕ} {F : FilteredLieGroup N k}
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (L : N.Algebra →ₗ[ℝ] V) (p : AdaptedPolynomial F r) (x : Fin r → ℝ) :
    L (p.logPolynomial x) = ∑ β, monomial β.val x • L (p.coefficient β) := by
  simp [AdaptedPolynomial.logPolynomial, map_sum]

private theorem product_coefficients {k r d : ℕ} {F : FilteredLieGroup N k}
    (L : HorizontalSpace N →ₗ[ℝ] (Fin d → ℝ)) (hk : 0 < k)
    (p a b : AdaptedPolynomial F r) (h : ∀ x, p.eval x = a.eval x * b.eval x)
    (β : MultiIndex r k) :
    L (horizontalProjection N (p.coefficient β)) =
      L (horizontalProjection N (a.coefficient β)) + L (horizontalProjection N (b.coefficient β)) := by
  obtain ⟨p', hcoeff, heval⟩ := bch_adapted a b
  have heq : ∀ x, p.logPolynomial x = p'.logPolynomial x := fun x =>
    (Bch.diffeomorphism N).1.injective ((h x).trans (heval x).symm)
  have hh := coefficients_eq
    (fun β => L (horizontalProjection N (p.coefficient β)))
    (fun β => L (horizontalProjection N (p'.coefficient β))) (fun x => by
      simpa only [logPolynomial_map (L.comp (horizontalProjection N)),
        LinearMap.comp_apply] using congrArg (L.comp (horizontalProjection N)) (heq x))
  rw [congrFun hh β, hcoeff, horizontal_bch _ _ _ _ hk, map_add]

private theorem reverse_coefficients {k r d : ℕ} {F : FilteredLieGroup N k}
    {G : FilteredLieGroup P k}
    (L : N.Algebra →ₗ[ℝ] (Fin d → ℝ)) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (u : AdaptedPolynomial F r) (v : AdaptedPolynomial G r)
    (q : ℕ) (offset : Fin r → ℤ) (hq : 0 < q)
    (h : ∀ x, J (v.logPolynomial x) =
      u.logPolynomial (fun i => (q : ℝ) * x i + (offset i : ℝ))) :
    (fun β => L (u.coefficient β)) =
      reverseCoefficient q offset 0 (fun β => L (J (v.coefficient β))) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply coefficients_eq
  intro x
  rw [← logPolynomial_map L]
  have hinv : (fun i => (q : ℝ) * reversePoint q offset 0 x i + (offset i : ℝ)) = x := by
    funext i
    simp only [reversePoint, Pi.zero_apply, Int.cast_zero, add_zero]
    field_simp
    <;> ring
  have hpoint := h (reversePoint q offset 0 x)
  rw [hinv] at hpoint
  rw [← hpoint]
  change (L.comp J.toLinearMap) (v.logPolynomial (reversePoint q offset 0 x)) = _
  simp only [logPolynomial_map, LinearMap.comp_apply, reverseCoefficient, Finset.smul_sum,
    smul_smul, expand_monomial q offset 0 hq, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm, map_sum, map_smul]
  rfl

private theorem embedding_matrix {k d e C : ℕ} {A : ℝ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hJ : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis j)) i) (Q A C)) :
    ∃ T : Matrix (Fin d) (Fin e) ℚ,
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) ∧
      ∀ x, realMap T (E.basis.equivFun x) = B.basis.equivFun (J x) := by
  choose T hT hb using hJ
  refine ⟨T, hb, ?_⟩
  intro x
  funext i
  obtain ⟨y, rfl⟩ := E.basis.equivFun.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  simp only [realMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    E.basis.equivFun_symm_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (T i j : ℝ) * y j = y j * B.basis.repr (J (E.basis j)) i
  rw [hT, mul_comm]

private theorem matrix_image {d e C : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (he : ControlledCount A C e)
    (T : Matrix (Fin d) (Fin e) ℚ)
    (hT : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C)
    (W : Submodule ℝ (Fin e → ℝ)) (hW : ControlledSubspace A C W) :
    ControlledSubspace A ((C + 3) * 4) (W.map (realMap T)) := by
  obtain ⟨l, B, _, _, hB, _, hspan⟩ := hW
  have hb := RatN.matrix_height_mul hA (by simpa using he) T B hT hB
  rw [← hspan, Submodule.map_span, ← Set.range_comp]
  have hcol (j : Fin l) : (fun i => ((T * B) i j : ℝ)) =
      realMap T (fun i => (B i j : ℝ)) := by
    ext i
    simp [realMap, Matrix.mul_apply, Matrix.mulVec, dotProduct]

  have hrange : Set.range ((realMap T) ∘ (fun (j : Fin l) i => (B i j : ℝ))) =
      Set.range (fun (j : Fin l) i => ((T * B) i j : ℝ)) := by
    congr 1
    exact funext fun j => (hcol j).symm
  rw [hrange]
  exact controlled_span (RatN.count_le hA (by omega) hd) (fun j i => (T * B) i j)
    (fun j i => hb i j)

private theorem Rj_add {d C n j : ℕ} {A : ℝ} (hA : 2 ≤ A) (x y : Fin d → ℝ)
    (hx : Rj A C n j x) (hy : Rj A C n j y) : Rj A (C + 1) n j (x + y) := by
  obtain ⟨hn, hj, a, X, ex, ha, haQ, hex⟩ := hx
  obtain ⟨_, _, b, Y, ey, hb, hbQ, hey⟩ := hy
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨hn, hj, a * b, fun i => X i * (b : ℤ) + Y i * (a : ℤ), ex + ey,
    Nat.mul_pos ha hb, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul haQ hbQ (by positivity) (Real.exp_nonneg _)).trans (RatN.q_mul hA C)
  · intro i
    simp only [Pi.add_apply, (hex i).1, (hey i).1, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul]
    constructor
    · field_simp
      ring
    · have hQQ : 2 * Q A C ≤ Q A (C + 1) := by
        have h2 : 2 ≤ Q A C := by
          have hp : 1 ≤ power A C := one_le_pow₀ (by linarith)
          have := Real.add_one_le_exp (power A C)
          unfold Q
          linarith
        exact (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans (RatN.q_mul hA C)
      calc
        _ ≤ |ex i| + |ey i| := abs_add_le _ _
        _ ≤ Q A C / (n : ℝ) ^ j + Q A C / (n : ℝ) ^ j := add_le_add (hex i).2 (hey i).2
        _ ≤ _ := by rw [← add_div, ← two_mul]; gcongr

set_option maxHeartbeats 1600000 in
theorem transfer : transferStatement.{u,v} := by
  classical
  intro k r s C
  obtain ⟨K, hK⟩ := Bracket.layerBases k C
  obtain ⟨R, hR⟩ := InvOutside.errorReverse k r C
  obtain ⟨R', hR'⟩ := RatN.quotientMembership R
  let U := max C K
  let V := (U + 3) * 4
  let H := (V + 3) * 4
  let I := (H + 3) * 4
  let T := max I R'
  obtain ⟨L, hL⟩ := RatN.matrix T
  let Z := max T L
  let S := Z + 1
  obtain ⟨D, hD⟩ := RatN.quotientMembership S
  let D' := max D S
  have hCU : C ≤ U := le_max_left _ _
  have hKU : K ≤ U := le_max_right _ _
  have hUV : U ≤ V := by dsimp [V]; omega
  have hVH : V ≤ H := by dsimp [H]; omega
  have hHI : H ≤ I := by dsimp [I]; omega
  have hHT : H ≤ T := hHI.trans (le_max_left _ _)
  have hIS : I ≤ S := (le_max_left I R').trans
    ((le_max_left T L).trans (Nat.le_succ Z))
  have hKS : K ≤ S := by
    exact hKU.trans (hUV.trans (hVH.trans (hHT.trans ((le_max_left T L).trans (Nat.le_succ Z)))))
  refine ⟨D', ?_⟩
  intro N P M Y d e n m B E A J p ε u γ v η q b hA hs hcut _ hd he hB _ hJ hε hγ hp
    hq hqC hnm hb hv hh
  obtain ⟨Wa, l, a, ha, hWa, hvcoeff, hbr⟩ := hh
  obtain ⟨t, c, hc, _⟩ := (hK B A hA hd hB).2.2
  obtain ⟨F, hF, hFeq⟩ := horizontal_matrix B c hc
  obtain ⟨G, hG, hGeq⟩ := horizontal_matrix E a ha
  obtain ⟨J₀, hJ₀, hJ₀eq⟩ := embedding_matrix B E J hJ
  have hGeval (x : P.Algebra) :
      realMap G (E.basis.equivFun x) = a (horizontalProjection P x) := by
    rw [hGeq]
    simp
  have hFeval (x : N.Algebra) :
      realMap F (B.basis.equivFun x) = c (horizontalProjection N x) := by
    rw [hFeq]
    simp
  have ha_surj : Function.Surjective (horizontalProjection P) := Submodule.mkQ_surjective _
  have hGsurj : Function.Surjective (realMap G) := by
    intro x
    obtain ⟨y, hy⟩ := ha_surj (a.symm x)
    exact ⟨E.basis.equivFun y, by rw [hGeval, hy, LinearEquiv.apply_symm_apply]⟩
  -- A rational section of the middle projection gives the matrix on abelianizations.
  obtain ⟨G', hG', hGG'⟩ := RatN.controlled_section hA
    (by simpa using RatN.count_le hA hCU he) G
    (fun i j => (hG i j).trans (RatN.q_le hA hCU))
  have hsec (x : Fin l → ℝ) : realMap G (realMap G' x) = x := by
    obtain ⟨y, rfl⟩ := hGsurj x
    exact hGG' y
  let f := horizontalMap J
  let W := Wa.map f
  let Wa' := Wa.map a.toLinearMap
  let W' := W.map c.toLinearMap
  let J₁ := F * J₀
  let J₂ := J₁ * G'
  have hJ₁ := RatN.matrix_height_mul hA (by simpa using RatN.count_le hA hCU hd)
    F J₀ (fun i j => (hF i j).trans (RatN.q_le hA hKU))
    (fun i j => (hJ₀ i j).trans (RatN.q_le hA hCU))
  have hJ₂ : ∀ i j, (rationalHeight (J₂ i j) : ℝ) ≤ Q A H :=
    RatN.matrix_height_mul hA (by simpa using RatN.count_le hA (hCU.trans hUV) he)
      J₁ G' hJ₁ hG'
  have hJ₂eval (x : HorizontalSpace P) : realMap J₂ (a x) = c (f x) := by
    let y := E.basis.equivFun.symm (realMap G' (a x))
    have hy : E.basis.equivFun y = realMap G' (a x) := E.basis.equivFun.apply_symm_apply _
    have hxy : horizontalProjection P y = x := a.injective (by rw [← hGeval, hy, hsec])
    rw [show J₂ = (F * J₀) * G' from rfl, RatN.realMap_mul, ← hy,
      RatN.realMap_mul, hJ₀eq, hFeval, ← horizontalMap_apply, hxy]
  have hWmap : Wa'.map (realMap J₂) = W' := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, hJ₂eval y |>.symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨a y, ⟨y, hy, rfl⟩, hJ₂eval y⟩
  have hW' : ControlledSubspace A I W' := by
    rw [← hWmap]
    apply matrix_image hA (RatN.count_le hA (hKU.trans (hUV.trans hVH)) hc.2.1)
      (RatN.count_le hA (hCU.trans (hUV.trans hVH)) ha.2.1) J₂ hJ₂ Wa'
    exact controlled_mono hA (hCU.trans (hUV.trans hVH)) hWa
  have hn := hε.1
  have hm : 0 < m := by
    have hp : 0 < (n : ℝ) / Q A C := div_pos (by exact_mod_cast hn) (Real.exp_pos _)
    exact_mod_cast hp.trans_le hnm
  let offset : Fin r → ℤ := fun i => b i - q
  -- Reverse the affine substitution before mapping the coefficient errors.
  have hrev := hR A n m l q offset 0 (fun _ => Wa')
    (fun β => a (horizontalProjection P (v.coefficient β))) hA hn hm hq hqC hnm
    (fun i => by simpa [offset, abs_sub_comm] using hb i)
    (fun _ _ _ => le_rfl) (fun _ _ _ => hWa) hvcoeff
  have heq := reverse_coefficients (c.toLinearMap.comp (horizontalProjection N)) J u v q offset hq
    (fun x => by simpa [offset, sub_eq_add_neg, add_assoc] using hv x)
  have hmid (β : MultiIndex r k) :
      c (horizontalProjection N (u.coefficient β)) =
        realMap J₂ (reverseCoefficient q offset 0
          (fun α => a (horizontalProjection P (v.coefficient α))) β) := by
    have hb' := congrFun heq β
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hb'
    rw [hb']
    simp only [reverseCoefficient, map_sum, map_smul, hJ₂eval, f, horizontalMap_apply]
  -- The two outside factors give one small vector in the ambient logarithmic basis.
  have hout (β : MultiIndex r k) (hβ : 0 < totalDegree β.val) :
      Rj A C n (totalDegree β.val)
        (B.basis.equivFun (ε.coefficient β) + B.basis.equivFun (γ.coefficient β)) := by
    obtain ⟨a₀, ha₀, ha₀C, hr⟩ := hγ
    choose z hz using hr β
    have hpos : (a₀ : ℝ) ≠ 0 := by exact_mod_cast ha₀.ne'
    refine ⟨hn, hβ, a₀, z, B.basis.equivFun (ε.coefficient β), ha₀, ha₀C, fun i => ⟨?_, hε.2 β i⟩⟩
    have hzi : B.basis.equivFun (γ.coefficient β) i = (z i : ℝ) / (a₀ : ℝ) := by
      apply (eq_div_iff hpos).mpr
      rw [mul_comm]
      exact hz i
    rw [Pi.add_apply, hzi, add_comm]
  have mapSmall {d e C₀ : ℕ} (hn₀ : ControlledCount A C₀ d) (hm₀ : ControlledCount A C₀ e)
      (h₀ : C₀ ≤ T) (F : Matrix (Fin d) (Fin e) ℚ)
      (hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A C₀)
      (j : ℕ) (x : Fin e → ℝ) (hx : Rj A T n j x) :
      Rj A Z n j (realMap F x) := by
    apply Rj_mono hA (le_max_right T L)
    apply (RatN.smallRj A L n j _).mp
    exact hL A n j (Fin d) (Fin e) hA
      (by simpa using RatN.count_le hA h₀ hn₀) (by simpa using RatN.count_le hA h₀ hm₀)
      F x true (fun i j => (hF i j).trans (RatN.q_le hA h₀))
      ((RatN.smallRj A T n j _).mpr hx)
  have hSD' : S ≤ D' := le_max_right _ _
  have hDD' : D ≤ D' := le_max_left _ _
  refine ⟨W, t, c, ?_, controlled_mono hA (hIS.trans hSD') hW', ?_,
    projected_bracket J s hs hcut Wa η hbr⟩
  · exact ⟨RatN.count_le hA (hKS.trans hSD') hc.1, RatN.count_le hA (hKS.trans hSD') hc.2.1,
      fun i j => by
        obtain ⟨a, ha, hb⟩ := hc.2.2 i j
        exact ⟨a, ha, hb.trans (RatN.q_le hA (hKS.trans hSD'))⟩⟩
  · intro β hβ
    let j := totalDegree β.val
    let x := reverseCoefficient q offset 0 (fun α => a (horizontalProjection P (v.coefficient α))) β
    obtain ⟨w, hw, herr⟩ := (hR' A n j l hA Wa' x).1 (hrev β hβ)
    have herr' := mapSmall
      (RatN.count_le hA (hKU.trans (hUV.trans hVH)) hc.2.1)
      (RatN.count_le hA (hCU.trans (hUV.trans hVH)) ha.2.1)
      hHT J₂ hJ₂ j (x - w) (Rj_mono hA (le_max_right I R') herr)
    have hKZ : K ≤ T := hKU.trans (hUV.trans (hVH.trans hHT))
    have hout' := mapSmall hc.2.1 hc.1 hKZ F hF j _
      (Rj_mono hA (hCU.trans (hUV.trans (hVH.trans hHT))) (hout β hβ))
    have hk : 0 < k := hβ.trans_le β.property
    obtain ⟨p₀, _, heval⟩ := bch_adapted ε u
    have hp₀ (z : Fin r → ℝ) : p.eval z = p₀.eval z * γ.eval z := by rw [hp, heval]
    have hsum := product_coefficients c.toLinearMap hk p p₀ γ hp₀ β
    rw [product_coefficients c.toLinearMap hk p₀ ε u heval β] at hsum
    have hfinal : Rj A S n j (c (horizontalProjection N (p.coefficient β)) - realMap J₂ w) := by
      have heq' : c (horizontalProjection N (p.coefficient β)) - realMap J₂ w =
          realMap J₂ (x - w) +
            realMap F (B.basis.equivFun (ε.coefficient β) + B.basis.equivFun (γ.coefficient β)) := by
        simp only [map_sub, map_add, hFeval]
        rw [← hmid β]
        simp only [LinearEquiv.coe_coe] at hsum
        rw [hsum]
        abel
      rw [heq']
      exact Rj_add hA _ _ herr' hout'
    have hresult := (hD A n j t hA W' _).2
      (controlled_mono hA hIS hW')
      ⟨realMap J₂ w, hWmap ▸ Submodule.mem_map_of_mem hw, hfinal⟩
    obtain ⟨a₁, Q₁, ⟨hi, hl, hQ₁, hsur, hker⟩, hs₁⟩ := hresult
    exact ⟨a₁, Q₁, ⟨RatN.count_le hA hDD' hi, RatN.count_le hA hDD' hl,
      fun i j => (hQ₁ i j).trans (RatN.q_le hA hDD'), hsur, hker⟩,
      Rj_mono hA hDD' hs₁⟩

end

end LocalUniformity.InvHeavyProgressionTransfer

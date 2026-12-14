import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongestBrackets
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHeavy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvNormalize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DenseRecurrence
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvHeavy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMinimal
open scoped BigOperators Matrix

namespace LocalUniformity.LongestBrackets

open InvSizeSpec InvPolySpec InvPairSpec InvHeavySpec InvMinimalSpec RatNSpec
open private q_mul controlled_kernel clear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

universe u v

private theorem q_le {A : ℝ} {C D : ℕ} (hA : 2 ≤ A) (h : C ≤ D) :
    Q A C ≤ Q A D :=
  (InvSize.boundsMonotone A C D hA h).2

private theorem count_le {A : ℝ} {C D n : ℕ} (hA : 2 ≤ A) (h : C ≤ D)
    (hn : ControlledCount A C n) : ControlledCount A D n :=
  hn.trans (InvSize.boundsMonotone A C D hA h).1

private theorem long_of_le {A : ℝ} {L L' n : ℕ} (hA : 2 ≤ A) (h : L ≤ L')
    (hn : LongEnough A L' n) : LongEnough A L n :=
  ⟨hn.1, (InvSize.boundsMonotone A L L' hA h).1.trans hn.2⟩

private theorem rj_weaken {A : ℝ} {C D n j m : ℕ} {z : Fin m → ℝ}
    (hA : 2 ≤ A) (hCD : C ≤ D) (hz : Rj A C n j z) : Rj A D n j z := by
  obtain ⟨hn, hj, q, a, e, hq, hqC, he⟩ := hz
  have h := q_le hA hCD
  exact ⟨hn, hj, q, a, e, hq, hqC.trans h, fun i =>
    ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right h (by positivity))⟩⟩

private theorem rj_sub_exact {A : ℝ} {C n j m q : ℕ} {z t : Fin m → ℝ}
    (hA : 2 ≤ A) (hz : Rj A C n j z)
    (hq : 0 < q) (hqC : (q : ℝ) ≤ Q A C)
    (ht : ∀ i, ∃ b : ℤ, (q : ℝ) * t i = b) : Rj A (C + 1) n j (z - t) := by
  classical
  choose b hb using ht
  obtain ⟨hn, hj, p, a, e, hp, hpC, he⟩ := hz
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨hn, hj, p * q, fun i => a i * (q : ℤ) - b i * (p : ℤ), e,
    Nat.mul_pos hp hq, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hpC hqC (by positivity) (Real.exp_nonneg _)).trans (q_mul hA C)
  · intro i
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        (he i).1]
      rw [show t i = (b i : ℝ) / q from (eq_div_iff hq').mpr (by rw [mul_comm, hb])]
      field_simp
      ring
    · exact (he i).2.trans (div_le_div_of_nonneg_right
        (q_le hA (Nat.le_succ C)) (by positivity))

private theorem quotientMap_weaken {A : ℝ} {C D m l : ℕ}
    {W : Submodule ℝ (Fin m → ℝ)} {T : Matrix (Fin l) (Fin m) ℚ}
    (hA : 2 ≤ A) (hCD : C ≤ D) (hT : IsQuotientCoordinateMap A C W T) :
    IsQuotientCoordinateMap A D W T :=
  ⟨count_le hA hCD hT.1, count_le hA hCD hT.2.1,
    fun i t => (hT.2.2.1 i t).trans (q_le hA hCD), hT.2.2.2⟩

private theorem conclusion_transfer
    {N : NilpotentLieGroup.{u,v}} {k r d s C n : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} (hA : 2 ≤ A)
    {p p' : AdaptedPolynomial M.toFilteredLieGroup r}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (hden : ∀ (m : ℕ) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
      ControlledHorizontalCoordinates B A C c →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A ((C + C + 3) * 4) ∧
        ∀ (β : MultiIndex r k), 0 < totalDegree β.val → ∀ i, ∃ b : ℤ,
          (q : ℝ) * c (horizontalProjection N (p'.coefficient β - p.coefficient β)) i = b) :
    HorizontalConclusion B A C n s p' η → HorizontalConclusion B A (((C + C + 3) * 4) + 2) n s p η := by
  classical
  let E := (C + C + 3) * 4 + 1
  have hCE : C ≤ E := by dsimp [E]; omega
  have hCF : C ≤ E + 1 := hCE.trans (Nat.le_succ _)
  rintro ⟨W, m, c, hc, hW, hp, hbr⟩
  obtain ⟨q, hq, hqC, hqexact⟩ := hden m c hc
  refine ⟨W, m, c, ⟨count_le hA hCF hc.1, count_le hA hCF hc.2.1,
    fun i j => ?_⟩, ?_, ?_, hbr⟩
  · obtain ⟨a, ha, hab⟩ := hc.2.2 i j
    exact ⟨a, ha, hab.trans (q_le hA hCF)⟩
  · obtain ⟨l, S, hd, hl, hS, hli, hspan⟩ := hW
    exact ⟨l, S, count_le hA hCF hd, count_le hA hCF hl,
      fun i t => (hS i t).trans (q_le hA hCF), hli, hspan⟩
  · intro β hβ
    obtain ⟨l, T, hT, hz⟩ := hp β hβ
    refine ⟨l, T, quotientMap_weaken hA hCF hT, ?_⟩
    let L := realMap T
    have hcard : ControlledCount A (C + C) (Fintype.card (Fin l × Fin m)) := by
      change (Fintype.card (Fin l × Fin m) : ℝ) ≤ A ^ (C + C)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, pow_add]
      exact mul_le_mul hT.2.1 hT.1 (by positivity) (by positivity)
    obtain ⟨P, a, hP, hPC, ha⟩ := clear hA hcard
      (fun i : Fin l × Fin m => T i.1 i.2)
      (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans
        ((hT.2.2.1 i.1 i.2).trans (q_le hA (by omega))))
    let x := c (horizontalProjection N (p'.coefficient β - p.coefficient β))
    choose b hb using hqexact β hβ
    have hPx : ∀ i, ((P * q : ℕ) : ℝ) * L x i = (↑(∑ j, a (i,j) * b j) : ℝ) := by
      intro i
      simp only [L, realMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Nat.cast_mul, Matrix.map_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun y : ℚ => (y : ℝ)) (ha (i,j))
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h
      change ((P : ℝ) * q) * ((T i j : ℝ) * x j) = _
      rw [h]
      have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
      calc
        _ = (a (i,j) : ℝ) * ((q : ℝ) * x j) := by field_simp
        _ = _ := by rw [hb]
    have hPq : ((P * q : ℕ) : ℝ) ≤ Q A E := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hPC hqC
        (by positivity) (Real.exp_nonneg _)).trans (q_mul hA _)
    change Rj A _ n _ (L (c (horizontalProjection N (p.coefficient β))))
    have heq : L (c (horizontalProjection N (p.coefficient β))) =
        L (c (horizontalProjection N (p'.coefficient β))) - L x := by
      simp [x, map_sub]
    rw [heq]
    exact rj_sub_exact hA (rj_weaken hA hCE hz) (Nat.mul_pos hP hq) hPq
      (fun i => ⟨_, hPx i⟩)

private theorem zeroFrequency (k r s C : ℕ) :
    ∃ D : ℕ,
      ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
        (p : AdaptedPolynomial M.toFilteredLieGroup r),
        2 ≤ A → 0 < n → ControlledCount A C d →
        B.structureConstantsHeightAtMost (Q A C) →
        HorizontalConclusion B A D n s p 0 := by
  obtain ⟨E, hE⟩ := Bracket.layerBases.{u,v} k C
  refine ⟨(E+3)*7, ?_⟩
  intro A n d N M B p hA hn hd hB
  obtain ⟨_, _, m, c, hc, _⟩ := hE B A hA hd hB
  have hED : E ≤ (E+3)*7 := by omega
  let T : Matrix (Fin 0) (Fin m) ℚ := 0
  let W : Submodule ℝ (HorizontalSpace N) := ⊤
  have hmap : W.map c.toLinearMap = ⊤ :=
    by rw [Submodule.map_top, LinearMap.range_eq_top.mpr c.surjective]
  have hker : LinearMap.ker (realMap T) = ⊤ := by
    ext x
    simp [LinearMap.mem_ker, Subsingleton.elim (realMap T x) 0]
  have h0 : ControlledCount A E (Fintype.card (Fin 0)) := by
    simp [ControlledCount, power, show 0 ≤ A by linarith]
  refine ⟨W, m, c, ⟨count_le hA hED hc.1, count_le hA hED hc.2.1, fun i j => ?_⟩,
    ?_, ?_, by simp⟩
  · obtain ⟨a, ha, hab⟩ := hc.2.2 i j
    exact ⟨a, ha, hab.trans (q_le hA hED)⟩
  · rw [hmap, ← hker]
    exact controlled_kernel hA h0 hc.2.1 T (fun i => Fin.elim0 i)
  · intro β hβ
    refine ⟨0, T, ⟨count_le hA hED hc.2.1, count_le hA hED (by simpa using h0),
      (fun i => Fin.elim0 i), (fun y => ⟨0, Subsingleton.elim _ _⟩), hker.trans hmap.symm⟩,
      hn, hβ, 1, 0, 0, by decide, ?_, fun i => Fin.elim0 i⟩
    exact_mod_cast (Real.one_le_exp (show 0 ≤ power A ((E+3)*7) by unfold power; positivity))


open private integer_single_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem height_integer (b : ℤ) (Q₀ : ℝ) (h₁ : 1 ≤ Q₀)
    (hb : |(b : ℝ)| ≤ Q₀) : (InvSizeSpec.rationalHeight (b : ℚ) : ℝ) ≤ Q₀ := by
  simpa [InvSizeSpec.rationalHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_max,
    Nat.cast_natAbs, Int.cast_abs, max_le_iff] using And.intro hb h₁

set_option maxHeartbeats 1200000 in
private theorem abelian (k r w : ℕ) : HorizontalAt.{u,v} k r 1 w := by
  classical
  intro C
  obtain ⟨E, L, hrec⟩ := DenseRecurrence.exponentialSum_on_initial_box r k (C + 1)
  let D := max E ((C + 3) * 7)
  refine ⟨D, L, ?_⟩
  intro A n d N M B p η F hA hn hd hs hB hnz _ hfreq hvert hobs hlarge
  let σ : N.Algebra →ₗ[ℝ] (N.lowerCentral 1).toSubmodule :=
    LinearMap.codRestrict _ (LinearMap.id : N.Algebra →ₗ[ℝ] N.Algebra) (fun X => by
      change X ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 0
      simp)
  let f := η.comp σ
  have hfne : f ≠ 0 := by
    intro hf
    apply hnz
    ext z
    have hz := LinearMap.congr_fun hf z.val
    have he : σ z.val = z := Subtype.ext rfl
    change η (σ z.val) = 0 at hz
    rwa [he] at hz
  have hQ : 1 ≤ Q A C := Real.one_le_exp (by unfold power; positivity)
  have hQp : 0 < Q A C := Real.exp_pos _
  have hQ1 : 1 ≤ Q A D := Real.one_le_exp (by unfold power; positivity)
  let c : HorizontalSpace N ≃ₗ[ℝ] (Fin d → ℝ) :=
    ((N.lowerCentral 2).toSubmodule.quotEquivOfEqBot (by rw [show N.lowerCentral 2 = ⊥ from hs]; rfl)).trans
      B.basis.equivFun
  have hc (X : N.Algebra) : c (horizontalProjection N X) = B.basis.equivFun X :=
    congrArg B.basis.equivFun (Submodule.quotEquivOfEqBot_apply_mk _ _ X)
  have hχ (g : N.G) : F (QuotientGroup.mk g) =
      additivePhase (f (N.log g)) * F (QuotientGroup.mk 1) := by
    have h := hvert.2.2 (σ (N.log g)) (QuotientGroup.mk 1)
    change F (QuotientGroup.mk (N.exp (N.log g) * 1)) = _ at h
    simpa only [mul_one, (Bch.diffeomorphism N).2.1 g, f, LinearMap.comp_apply] using h
  have hfB (j : Fin d) : ∃ b : ℤ, f (B.basis j) = b := by
    apply hvert.2.1 (σ (B.basis j))
    change N.exp (B.basis j) ∈ M.lattice
    simpa using integer_single_exp B Bch.integerPower j 1
  choose b hb using hfB
  let T : Matrix (Fin 1) (Fin d) ℚ := fun _ j => b j
  let t := realMap T
  have ht (X : N.Algebra) (i : Fin 1) : t (B.basis.equivFun X) i = f X := by
    have hx := congrArg f (B.basis.sum_repr X)
    rw [map_sum] at hx
    rw [← hx]
    simp only [t, realMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_smul,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change ((b j : ℚ) : ℝ) * B.basis.repr X j = B.basis.repr X j * f (B.basis j)
    rw [Rat.cast_intCast, hb, mul_comm]
  have hT (i : Fin 1) (j : Fin d) : (InvSizeSpec.rationalHeight (T i j) : ℝ) ≤ Q A C := by
    apply height_integer (b j) _ hQ
    rw [← hb]
    have hnorm : ‖B.basis.equivFun (B.basis j)‖ ≤ (1 : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      simp only [Module.Basis.equivFun_apply, B.basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    have hh : |f (B.basis j)| ≤ Q A C * ‖B.basis.equivFun (B.basis j)‖ :=
      hfreq (σ (B.basis j))
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_left hnorm hQp.le)
  let W := (LinearMap.ker t).comap c.toLinearMap
  have hW : W.map c.toLinearMap = LinearMap.ker t :=
    Submodule.map_comap_eq_of_surjective c.surjective _
  have hOne : ControlledCount A C 1 := by
    simpa [ControlledCount, power] using (one_le_pow₀ (by linarith : (1 : ℝ) ≤ A) (n := C))
  have hsurj : Function.Surjective t := by
    obtain ⟨X, hX⟩ : ∃ X, f X ≠ 0 := by
      by_contra! h
      exact hfne (LinearMap.ext h)
    intro y
    refine ⟨(y 0 / f X) • B.basis.equivFun X, ?_⟩
    ext i
    rw [map_smul]
    change (y 0 / f X) * t (B.basis.equivFun X) i = y i
    rw [ht, Fin.fin_one_eq_zero i, div_mul_cancel₀ _ hX]
  let a : InvHitsSpec.Exponent r k → ℝ := fun β =>
    if h : totalDegree (fun i => (β i).val) ≤ k then
      f (p.coefficient ⟨_, h⟩) else 0
  let embed : MultiIndex r k ↪ InvHitsSpec.Exponent r k :=
    ⟨fun β i => ⟨β.val i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := β.val) (fun j _ => Nat.zero_le (β.val j))
        (Finset.mem_univ i)).trans β.property)⟩,
      fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))⟩
  have haembed (β : MultiIndex r k) : a (embed β) = f (p.coefficient β) := by
    change (if h : totalDegree β.val ≤ k then f (p.coefficient ⟨β.val, h⟩) else 0) = _
    rw [dite_eq_left β.property]
    exact congrArg (fun γ : MultiIndex r k => f (p.coefficient γ)) (Subtype.ext rfl)
  have heval (x : Point r) : f (p.logPolynomial (realPoint x)) = InvHitsSpec.evaluate a x := by
    simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, smul_eq_mul, InvHitsSpec.evaluate]
    calc
      _ = ∑ β ∈ Finset.univ.map embed, a β * ∏ i, (x i : ℝ) ^ (β i).val := by
        refine (Finset.sum_congr rfl (fun β _ => ?_)).trans
          (Finset.sum_map Finset.univ embed
            (fun β => a β * ∏ i, (x i : ℝ) ^ (β i).val)).symm
        rw [haembed]
        exact mul_comm _ _
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
        intro β _ hnmem
        have h : ¬ totalDegree (fun i => (β i).val) ≤ k := by
          intro h
          apply hnmem
          exact Finset.mem_map.mpr ⟨⟨_, h⟩, Finset.mem_univ _,
            funext fun i => Fin.ext rfl⟩
        simp [a, h])
  have hmean : mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x)))) =
      F (QuotientGroup.mk 1) *
        finiteAverage (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (n : ℤ)))
          (fun x => additivePhase (InvHitsSpec.evaluate a x)) := by
    have hsample (x : Point r) : F (QuotientGroup.mk (p.eval (realPoint x))) =
        additivePhase (InvHitsSpec.evaluate a x) * F (QuotientGroup.mk 1) := by
      rw [hχ (p.eval (realPoint x)), AdaptedPolynomial.eval, (Bch.diffeomorphism N).1, heval]
    simp only [hsample]
    simp only [mean, finiteAverage, Finset.expect_eq_sum_div_card, cube, box,
      Pi.zero_apply, zero_add, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have havg : precision A (C + 1) ≤
      ‖finiteAverage (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (n : ℤ)))
          (fun x => additivePhase (InvHitsSpec.evaluate a x))‖ := by
    rw [LargeMean, hmean, norm_mul] at hlarge
    have h := hlarge.trans (mul_le_mul_of_nonneg_right (hobs.1 (QuotientGroup.mk 1)) (norm_nonneg _))
    have h' : 1 / Q A (C + 1) ≤ (1 / Q A C) / Q A C := by
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos hQp hQp) (q_mul hA C)
    exact h'.trans ((div_le_iff₀ hQp).mpr (by rw [mul_comm]; exact h))
  have hCD : C ≤ D := by dsimp [D]; omega
  refine ⟨W, d, c, ⟨count_le hA hCD hd, count_le hA hCD hd, fun i j => ?_⟩,
    ?_, ?_, ?_⟩
  · have hj : c (horizontalProjection N (B.basis j)) i =
        if j = i then (1 : ℝ) else 0 := by
      simp only [hc, Module.Basis.equivFun_apply, B.basis.repr_self, Finsupp.single_apply]
    by_cases hji : j = i
    · refine ⟨1, by rw [hj, ite_eq_left hji, Rat.cast_one], ?_⟩
      rw [show LocalUniformity.rationalHeight 1 = 1 by decide, Nat.cast_one]
      exact hQ1
    · refine ⟨0, by rw [hj, ite_eq_right hji, Rat.cast_zero], ?_⟩
      rw [show LocalUniformity.rationalHeight 0 = 1 by decide, Nat.cast_one]
      exact hQ1
  · rw [hW]
    have h := controlled_kernel hA (by simpa using hOne) hd T hT
    obtain ⟨l, S, hdc, hlc, hSc, hli, hspan⟩ := h
    have hle : (C+3)*7 ≤ D := le_max_right _ _
    exact ⟨l, S, count_le hA hle hdc, count_le hA hle hlc,
      fun i j => (hSc i j).trans (q_le hA hle), hli, hspan⟩
  · intro β hβ
    refine ⟨1, T, ⟨count_le hA hCD hd, count_le hA hCD hOne,
      fun i j => (hT i j).trans (q_le hA hCD), hsurj, hW.symm⟩, ?_⟩
    change Rj A D n (totalDegree β.val) (t (c (horizontalProjection N (p.coefficient β))))
    rw [show t (c (horizontalProjection N (p.coefficient β))) =
        (fun _ : Fin 1 => a (embed β)) by
      funext i
      rw [hc, ht, haembed]]
    exact rj_weaken hA (le_max_left _ _) (hrec A n hA hn a havg (embed β) hβ)
  · intro X hX
    have hz := hX 0
    change c (horizontalProjection N (X 0)) ∈ LinearMap.ker t at hz
    have hv := congrFun (LinearMap.mem_ker.mp hz) 0
    rw [hc, ht] at hv
    have he : leftNestedBracket N 1 X = σ (X 0) := Subtype.ext (Bracket.oneEntry N X)
    rw [he]
    exact hv


open private q_to_budget reduce_coefficients horizontal_denominator integralCoords
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvNormalize

private def NormalizedAt (k r s w : ℕ) : Prop :=
  ∀ C : ℕ, ∃ D L : ℕ,
    ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
      η ≠ 0 → topCharacterWeight M s η = w →
      ControlledFrequency B A C η → HasVerticalFrequency M η F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      HorizontalConclusion B A D n s p η

private theorem undo_normalization {k r s w : ℕ} (h : NormalizedAt.{u,v} k r s w) :
    HorizontalAt.{u,v} k r s w := by
  intro C
  obtain ⟨I, hinit⟩ := InvNormalize.initialReduction.{u,v} s k r C
  obtain ⟨b, hgrids⟩ := Grids.ambientGrids.{u,v} s k
  obtain ⟨G, hg⟩ := q_to_budget (C+1) b
  let U := max (C+1) (max I G)
  obtain ⟨D, L, hstep⟩ := h U
  refine ⟨(D + D + 3) * 4 + 2, L, ?_⟩
  intro A n d N M B p η F hA hn hd hs hB hη hw hf hV hF hm
  let H := ⌊Q A C⌋₊
  have hH : 1 ≤ H := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp (by unfold power; positivity)
  have hHA : (H : ℝ) ≤ Q A C := Nat.floor_le (Real.exp_nonneg _)
  have hHB : ChartSpec.RationalBasis B.basis H := by
    intro i j l
    obtain ⟨a, ha, hheight⟩ := hB i j l
    exact ⟨a, ha, Nat.cast_le.mpr (Nat.le_floor hheight)⟩
  obtain ⟨p₀, a, ⟨_, _, _, h₀, hbounded, hvalues, hVert⟩, hhorizontal⟩ :=
    hinit B A H hA hd hH hHA hHB hs p F hF
  obtain ⟨P, O, hP, _, hgrid, _⟩ := hgrids N d H M B hs hH hHB
  obtain ⟨p', v, h'₀, hv, hvInt, hCoeff, hRat⟩ := reduce_coefficients hs B hgrid p₀ h₀
  let F' : M.Quotient → ℂ := fun x => F (a • x)
  have hsame (x : Point r) : F' (QuotientGroup.mk (p'.eval (realPoint x))) =
      F (QuotientGroup.mk (p.eval (realPoint x))) := by
    rw [hv]
    exact (congrArg F' (QuotientGroup.mk_mul_of_mem _ (hvInt x))).trans (hvalues x)
  have hCU : C ≤ U := by dsimp [U]; omega
  have hIU : I ≤ U := by dsimp [U]; omega
  have hGU : G ≤ U := by dsimp [U]; omega
  have hPU : (P : ℝ) ≤ Q A U :=
    (Nat.cast_le.mpr hP).trans ((hg A d H hA (count_le hA (Nat.le_succ C) hd)
      hH (hHA.trans (q_le hA (Nat.le_succ C)))).trans (q_le hA hGU))
  have hcoeff (β : MultiIndex r k) : ‖B.basis.equivFun (p'.coefficient β)‖ ≤ Q A U := by
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro j
    exact (hCoeff β j).trans hPU
  have hF' : ControlledObservable B A U F' := by
    refine ⟨fun x => (hbounded.1 x).trans (q_le hA hIU), fun x y => ?_⟩
    have hdist : 0 ≤ B.quotientDistance x y := by
      obtain ⟨m, _, hmet⟩ := (ChainMetric.quotientMetric N k d M B).1
      rw [← hmet x y]
      exact @dist_nonneg _ m.toPseudoMetricSpace x y
    exact (hbounded.2 x y).trans (mul_le_mul_of_nonneg_right (q_le hA hIU) hdist)
  have hm' : LargeMean A U (mean (cube 0 n)
      (fun x => F' (QuotientGroup.mk (p'.eval (realPoint x))))) := by
    rw [show (fun x => F' (QuotientGroup.mk (p'.eval (realPoint x)))) =
      (fun x => F (QuotientGroup.mk (p.eval (realPoint x)))) from funext hsame]
    exact (one_div_le_one_div_of_le (Real.exp_pos _) (q_le hA hCU)).trans hm
  have hp' := hstep A n d N M B p' η F' hA hn (count_le hA hCU hd) hs
    (fun i j l => by
      obtain ⟨a, ha, ht⟩ := hB i j l
      exact ⟨a, ha, ht.trans (q_le hA hCU)⟩) h'₀ hcoeff hη hw
    (fun z => (hf z).trans (mul_le_mul_of_nonneg_right (q_le hA hCU) (norm_nonneg _)))
    (hVert _ _ hV) hF' hm'
  apply conclusion_transfer hA ?_ hp'
  intro m c hc
  obtain ⟨q, hq, hqD, hqint⟩ := horizontal_denominator B hA c hc
  refine ⟨q, hq, hqD, ?_⟩
  intro β hβ j
  obtain ⟨z, hz⟩ := hRat β
  rw [map_sub, ← hhorizontal β hβ, ← map_sub, hz]
  exact hqint z j

private theorem conclusion_weaken {N : NilpotentLieGroup.{u,v}} {k r s d n C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} (hA : 2 ≤ A) (hCD : C ≤ D)
    {p : AdaptedPolynomial M.toFilteredLieGroup r}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (h : HorizontalConclusion B A C n s p η) : HorizontalConclusion B A D n s p η := by
  obtain ⟨W, m, c, hc, ⟨l, S, hd, hl, hS, hli, hspan⟩, hp, hbr⟩ := h
  refine ⟨W, m, c, ⟨count_le hA hCD hc.1, count_le hA hCD hc.2.1, ?_⟩,
    ⟨l, S, count_le hA hCD hd, count_le hA hCD hl,
      fun i j => (hS i j).trans (q_le hA hCD), hli, hspan⟩, ?_, hbr⟩
  · intro i j
    obtain ⟨a, ha, hab⟩ := hc.2.2 i j
    exact ⟨a, ha, hab.trans (q_le hA hCD)⟩
  · intro β hβ
    obtain ⟨l, T, hT, hz⟩ := hp β hβ
    exact ⟨l, T, quotientMap_weaken hA hCD hT, rj_weaken hA hCD hz⟩

private theorem class_from_weights {k r s : ℕ} (hs : 0 < s)
    (h : ∀ w, s ≤ w → w ≤ k → HorizontalAt.{u,v} k r s w) :
    HorizontalAtClass.{u,v} k r s := by
  classical
  intro C
  obtain ⟨D₀, h₀⟩ := zeroFrequency.{u,v} k r s C
  let E (w : ℕ) := if hw : s ≤ w ∧ w ≤ k then
    let ex := h w hw.1 hw.2 C
    (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let D (w : ℕ) := (E w).1
  let L (w : ℕ) := (E w).2
  let S := Finset.range (k + 1)
  refine ⟨max D₀ (S.sup D), S.sup L, ?_⟩
  intro A n N d M B hA hn hd hs' hExact hB p η F hη hV hF hm
  by_cases hz : η = 0
  · subst η
    exact conclusion_weaken hA (le_max_left _ _) (h₀ A n d N M B p hA hn.1 hd hB)
  · obtain ⟨hw₁, hw₂⟩ := Bracket.weight M hs hs' η hz
    let w := topCharacterWeight M s η
    have hwS : w ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hw₂)
    have hdmax : D w ≤ max D₀ (S.sup D) :=
      (Finset.le_sup (f := D) hwS).trans (le_max_right _ _)
    have hin : LongEnough A (L w) n := long_of_le hA (Finset.le_sup (f := L) hwS) hn
    have hw : s ≤ w ∧ w ≤ k := ⟨hw₁, hw₂⟩
    have hDw : D w = (h w hw.1 hw.2 C).choose := by simp [D, E, hw]
    have hLw : L w = (h w hw.1 hw.2 C).choose_spec.choose := by simp [L, E, hw]
    rw [hLw] at hin
    apply conclusion_weaken hA hdmax
    rw [hDw]
    exact (h w hw.1 hw.2 C).choose_spec.choose_spec A n d N M B p η F hA hin hd hs' hB
      hz rfl hη hV hF hm

private theorem weight_from_class {k r s w : ℕ} (h : HorizontalAtClass.{u,v} k r s) :
    HorizontalAt.{u,v} k r s w := by
  intro C
  obtain ⟨D, L, hDL⟩ := h C
  refine ⟨D, L, ?_⟩
  intro A n d N M B p η F hA hn hd hs hB hne _ hη hV hF hm
  have hclass : N.lowerCentral s ≠ ⊥ := by
    intro hh
    apply hne
    ext z
    have hz : z = 0 := Subtype.ext (by simpa [hh] using z.property)
    rw [hz, map_zero, LinearMap.zero_apply]
  exact hDL A n N d M B hA hn hd hs hclass hB p η F hη hV hF hm

theorem horizontal_conditional (heavy : heavyStatement.{u,v})
    (minimal : minimalWeightStatement.{u,v}) :
    LongestBracketsSpec.horizontalStatement.{u,v} := by
  intro k r s hs
  induction s using Nat.strong_induction_on with
  | h s ih =>
    apply class_from_weights hs
    intro w hsw hwk
    by_cases h₁ : s = 1
    · subst s
      exact abelian.{u,v} k r w
    · have h₂ : 2 ≤ s := by omega
      induction w using Nat.strong_induction_on with
      | h w iw =>
        apply undo_normalization
        by_cases he : w = s
        · subst w
          intro C
          obtain ⟨D, L, hDL⟩ := minimal k r s h₂ (fun t ht hts => ih t hts ht) C
          exact ⟨D, L, fun A n d N M B p η F ha hn hd hs' hb h0 hc hz hw hη hv hf hm =>
            hDL A n N d M B ha hn hd hs' hb p η F h0 hc hz hw hη hv hf hm⟩
        · exact heavy k r s w (by omega) (by omega) hwk
            (fun t z ht htz hzk hlt => hlt.elim
              (fun hts => weight_from_class (ih t hts ht))
              (fun ⟨hts, hzw⟩ => by subst t; exact iw z hzw htz hzk))

end LocalUniformity.LongestBrackets

universe v8_closure_c1b4a14cddb93e4d_u0 v8_closure_c1b4a14cddb93e4d_u1
theorem _root_.«LocalUniformity».«LongestBrackets».«horizontal» : _root_.«LocalUniformity».«LongestBracketsSpec».«horizontalStatement».{v8_closure_c1b4a14cddb93e4d_u0, v8_closure_c1b4a14cddb93e4d_u1} :=
  @_root_.«LocalUniformity».«LongestBrackets».«horizontal_conditional».{v8_closure_c1b4a14cddb93e4d_u0, v8_closure_c1b4a14cddb93e4d_u1} (@_root_.«LocalUniformity».«InvHeavy».«heavy».{v8_closure_c1b4a14cddb93e4d_u0, v8_closure_c1b4a14cddb93e4d_u1}) (@_root_.«LocalUniformity».«InvMinimal».«minimalWeight».{v8_closure_c1b4a14cddb93e4d_u0, v8_closure_c1b4a14cddb93e4d_u1})

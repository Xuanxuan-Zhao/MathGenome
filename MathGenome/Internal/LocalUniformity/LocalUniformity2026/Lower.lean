import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lower
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Manifold

namespace LocalUniformity.Lower

open LowerSpec InvSizeSpec GridsSpec
open private coordinate_polynomial_integral budget_at_ceiling q_mono q_pow_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private conjugation_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private fromCoords_repr exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze

noncomputable section

universe u v

/-- The adjoint matrices of all elements in one logarithmic denominator
grid themselves share one denominator. The numerators need no bound. -/
private theorem commonAdjointDenominator
    (s C : ℕ) :
    ∃ C' : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (b : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ) (D : ℕ),
      N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → ControlledCount A C d →
      ChartSpec.RationalBasis b ⌈Q A C⌉₊ → 0 < D → (D : ℝ) ≤ Q A C →
      ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ Q A C' ∧
        ∀ a : N.G, ChartSpec.logCoords b a ∈ DenominatorGrid d D →
          ∀ i j, ∃ z : ℤ, (T : ℝ) * b.repr (ExpDerivative.adjoint N a (b i)) j = z := by
  classical
  obtain ⟨P, c, hAdj⟩ := Chart.adjoint.{u,v} s
  let c' := max C ((C + 4) * (3 * c + 1))
  refine ⟨c' + (P + 1), ?_⟩
  intro N d b A D hs hA hd hb hD hDQ
  obtain ⟨hH, hbnd⟩ := budget_at_ceiling A hA d C hd
  obtain ⟨p, hp, _, ⟨T, hT, hTBound, hcoeff⟩, hEval, _⟩ :=
    hAdj N d ⌈Q A C⌉₊ b hs hH hb
  have hTD : ((T * D ^ P : ℕ) : ℝ) ≤ Q A c' ^ (P + 1) := by
    push_cast
    rw [pow_succ']
    apply mul_le_mul
    · exact ((Nat.cast_le.mpr hTBound).trans (hbnd c)).trans
        (q_mono A hA (le_max_right _ _))
    · exact pow_le_pow_left₀ (by positivity)
        (hDQ.trans (q_mono A hA (le_max_left _ _))) _
    · positivity
    · exact (Real.exp_pos _).le
  refine ⟨T * D ^ P, Nat.mul_pos hT (pow_pos hD _),
    hTD.trans (q_pow_le A hA c' _), ?_⟩
  intro a ha i j
  let x (l : Fin 2 × Fin d) :=
    if l.1 = 0 then ChartSpec.logCoords b a l.2 else b.repr (b i) l.2
  have hx (l : Fin 2 × Fin d) : ∃ z : ℤ, (D : ℝ) * x l = z := by
    by_cases h : l.1 = 0
    · simpa only [x, h, ite_true] using ha l.2
    · by_cases hi : i = l.2
      · exact ⟨D, by simp [x, h, Module.Basis.repr_self, Finsupp.single_apply, hi]⟩
      · exact ⟨0, by simp [x, h, Module.Basis.repr_self, Finsupp.single_apply, hi]⟩
  choose nums hnums using hx
  have hDx : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx' : (fun l => (nums l : ℝ) / (D : ℝ)) = x := by
    funext l
    exact (div_eq_iff hDx).mpr (by rw [← hnums, mul_comm])
  have hx₀ : ChartSpec.fromCoords b (fun i => x (0, i)) = N.log a :=
    fromCoords_repr b _
  have hx₁ : ChartSpec.fromCoords b (fun j => x (1, j)) = b i := by
    simpa only [x, one_ne_zero, ite_false] using fromCoords_repr b (b i)
  have he := hEval x j
  dsimp only at he
  rw [hx₀, hx₁, (Bch.diffeomorphism N).2.1] at he
  change b.repr (ExpDerivative.adjoint N a (b i)) j = _ at he
  choose c hc using hcoeff j
  obtain ⟨f, hf, _⟩ :=
    coordinate_polynomial_integral (p j) T D P hT hD (hp j) c hc
  exact ⟨f nums, by
    simpa only [hx', ← he, Nat.cast_mul, Nat.cast_pow] using hf nums⟩

theorem commonGrid : commonGridStatement.{u,v} := by
  classical
  intro s k C
  obtain ⟨cA, hAdj⟩ := commonAdjointDenominator.{u,v} s C
  obtain ⟨cG, hGrid⟩ := InvGrid.divisibility.{u,v,u,v} s k C
  obtain ⟨cL, hLattice⟩ := Grids.ambientGrids.{u,v} s k
  let c := max cA (max cG ((C + 4) * (3 * cL + 1)))
  refine ⟨c + 3, ?_⟩
  intro N d M B A D hs hA hd hb hD hDQ
  let K := ⌈Q A C⌉₊
  have hbK : ChartSpec.RationalBasis B.basis K := fun i j l => by
    obtain ⟨q, hq, h⟩ := hb i j l
    exact ⟨q, hq, h.trans (Nat.le_ceil _)⟩
  obtain ⟨hK, hbnd⟩ := budget_at_ceiling A hA d C hd
  obtain ⟨inner, outer, hiBound, _, hInner, _⟩ :=
    hLattice N d K M B hs hK hbK
  obtain ⟨T, hT, hTBound, hAdj⟩ := hAdj N d B.basis A D hs hA hd hbK hD hDQ
  obtain ⟨q₀, hq₀, hq₀Bound, hex⟩ :=
    hGrid A hA N d 0 B.basis Fin.elim0 hs hd (by simpa [ControlledCount, power] using pow_nonneg (by linarith : 0 ≤ A) C) hb
      (fun i => Fin.elim0 i)
  let q := q₀ * inner * T
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hq₀ hInner.2.1) hT
  obtain ⟨Λ, hΛ, _⟩ := hex q hq (dvd_mul_of_dvd_left (dvd_mul_right q₀ inner) _)
  have hQc : 0 ≤ Q A c := (Real.exp_pos _).le
  have hqBound : (q : ℝ) ≤ Q A c ^ 3 := by
    have h₁ : (q₀ : ℝ) ≤ Q A c := hq₀Bound.trans (q_mono A hA
      ((le_max_left cG _).trans (le_max_right cA _)))
    have h₂ : (inner : ℝ) ≤ Q A c :=
      ((Nat.cast_le.mpr hiBound).trans (hbnd cL)).trans
        (q_mono A hA ((le_max_right cG _).trans (le_max_right cA _)))
    have h₃ : (T : ℝ) ≤ Q A c := hTBound.trans (q_mono A hA (le_max_left cA _))
    dsimp [q]
    push_cast
    calc
      _ ≤ Q A c * Q A c * Q A c := by gcongr
      _ = _ := by ring
  refine ⟨q, Λ, hq, hqBound.trans (q_pow_le A hA c 3), hΛ, ?_⟩
  intro a ha z hz
  have hn : ChartSpec.logCoords B.basis a⁻¹ = -ChartSpec.logCoords B.basis a := by
    have h := (Bch.diffeomorphism N).1 (-N.log a)
    rw [exp_neg, (Bch.diffeomorphism N).2.1] at h
    ext j
    simp [ChartSpec.logCoords, h]
  have had : ChartSpec.logCoords B.basis a⁻¹ ∈ DenominatorGrid d D := by
    rw [hn]
    intro j
    obtain ⟨x, hx⟩ := ha j
    exact ⟨-x, by simp [Pi.neg_apply, mul_neg, hx]⟩
  choose V hV using hAdj a⁻¹ had
  obtain ⟨x, ⟨w, rfl⟩, rfl⟩ := hΛ ▸ (show z ∈ (Λ : Set N.G) from hz)
  rw [expCoords]
  rw [show a⁻¹ * N.exp (B.basis.equivFun.symm (fun i => (q : ℝ) * (w i : ℝ))) * a =
      N.exp (ExpDerivative.adjoint N a⁻¹
        (B.basis.equivFun.symm (fun i => (q : ℝ) * (w i : ℝ)))) by
    simpa only [inv_inv] using conjugation_exp a⁻¹ (B.basis.equivFun.symm _) ]
  let w' (j : Fin d) := ∑ i, (q₀ : ℤ) * w i * V i j
  have hsum : B.basis.equivFun.symm (fun i => (q : ℝ) * (w i : ℝ)) =
      ∑ i, ((q : ℝ) * (w i : ℝ)) • B.basis i :=
    B.basis.equivFun_symm_apply _
  have heq : ExpDerivative.adjoint N a⁻¹
        (B.basis.equivFun.symm (fun i => (q : ℝ) * (w i : ℝ))) =
      ChartSpec.fromCoords B.basis (fun j => (inner : ℝ) * (w' j : ℝ)) := by
    apply B.basis.equivFun.injective
    funext j
    have hform (x : Fin d → ℝ) : ChartSpec.fromCoords B.basis x = B.basis.equivFun.symm x := by
      rw [ChartSpec.fromCoords, B.basis.equivFun_symm_apply]
    rw [hform, LinearEquiv.apply_symm_apply, hsum]
    change B.basis.coord j (ExpDerivative.adjoint N a⁻¹ (∑ i, ((q : ℝ) * (w i : ℝ)) • B.basis i)) =
      (inner : ℝ) * (w' j : ℝ)
    simp only [map_sum, map_smul, smul_eq_mul, w', Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((q : ℝ) * (w i : ℝ)) * B.basis.repr (ExpDerivative.adjoint N a⁻¹ (B.basis i)) j =
      (inner : ℝ) * ((q₀ : ℝ) * (w i : ℝ) * (V i j : ℝ))
    rw [← hV i j]
    dsimp [q]
    push_cast
    ring
  rw [heq]
  exact hInner.2.2.1 w'

open InvPolySpec
open private absorb from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside

private def translateWeight {r : ℕ} (b : Fin r → ℝ) (α β : Fin r → ℕ) : ℝ :=
  ∏ i, (Nat.choose (α i) (β i) : ℝ) * (b i) ^ (α i - β i)

private theorem translateWeight_zero {r : ℕ} (b : Fin r → ℝ) {α β : Fin r → ℕ}
    (h : ¬ ∀ i, β i ≤ α i) : translateWeight b α β = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold translateWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt hi]

private theorem expandTranslatedMonomial {r k : ℕ} (b : Fin r → ℝ)
    (α : MultiIndex r k) (x : Fin r → ℝ) :
    monomial α.val (x + b) =
      ∑ β : MultiIndex r k, translateWeight b α.val β.val * monomial β.val x := by
  classical
  let a : Fin r → ℝ := fun _ => 1
  let R : Fin r → ℝ := fun i => max 1 |b i|
  have hex := (Substitute.product_binomial r α.val a b x R
    (fun _ => le_max_left _ _) (fun i => by simp [a, R])
    (fun _ => le_max_right _ _)).1
  let box := Fintype.piFinset (fun i => Finset.range (α.val i + 1))
  let indices := Finset.univ.filter (fun β : MultiIndex r k => ∀ i, β.val i ≤ α.val i)
  have hbox (β : Fin r → ℕ) : β ∈ box ↔ ∀ i, β i ≤ α.val i := by
    simp [box, Fintype.mem_piFinset]
  calc
    _ = ∑ β ∈ box, translateWeight b α.val β * monomial β x := by
      simpa [a, box, monomial, translateWeight, SubstituteSpec.binomialCoefficient,
        Finset.prod_mul_distrib, mul_assoc] using hex
    _ = ∑ β ∈ indices, translateWeight b α.val β.val * monomial β.val x := by
      apply Finset.sum_bij (fun β h => ⟨β,
        (Finset.sum_le_sum (fun i _ => ((hbox β).mp h) i)).trans α.property⟩)
      · intro β h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbox β).mp h⟩
      · intro β _ γ _ h
        exact congrArg Subtype.val h
      · intro β h
        have hβ : ∀ i, β.val i ≤ α.val i := by simpa [indices] using h
        exact ⟨β.val, (hbox _).mpr hβ, Subtype.ext rfl⟩
      · intro β _
        rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro β _ hβ
      have hn : ¬ ∀ i, β.val i ≤ α.val i := by simpa [indices] using hβ
      rw [translateWeight_zero b hn, zero_mul]

private theorem translatePolynomial {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r) (b : Fin r → ℝ) :
    ∃ p' : AdaptedPolynomial M.toFilteredLieGroup r,
      (∀ β, p'.coefficient β = ∑ α, translateWeight b α.val β.val • p.coefficient α) ∧
      ∀ x, p'.eval x = p.eval (x + b) := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let p' : AdaptedPolynomial M.toFilteredLieGroup r :=
    ⟨fun β => ∑ α, translateWeight b α.val β.val • p.coefficient α, fun β => by
      rw [← (hL _).1]
      apply Submodule.sum_mem (L.layer (totalDegree β.val)).toSubmodule
      intro α _
      by_cases h : ∀ i, β.val i ≤ α.val i
      · apply Submodule.smul_mem (L.layer (totalDegree β.val)).toSubmodule
        apply L.decreasing (show totalDegree β.val ≤ totalDegree α.val from
          Finset.sum_le_sum (fun i _ => h i))
        change p.coefficient α ∈ (L.layer (totalDegree α.val) : Set N.Algebra)
        rw [(hL _).1]
        exact p.mem_layer α
      · rw [translateWeight_zero b h, zero_smul]
        exact (L.layer _).zero_mem⟩
  refine ⟨p', fun _ => rfl, fun x => ?_⟩
  apply congrArg N.exp
  simp only [AdaptedPolynomial.logPolynomial, p', Finset.smul_sum, smul_smul,
    expandTranslatedMonomial b, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Recenter smooth coefficients from a subbox of arbitrary real side and corner. -/
private theorem recenterSmooth (k r C R : ℕ) :
    ∃ D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d n : ℕ} {m : ℝ}
      {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (A : ℝ)
      (origin : InvFreezeSpec.ZPoint r) (offset : Fin r → ℝ)
      (ε : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → 0 < n → (n : ℝ) / Q A C ≤ m →
      (∀ i, |offset i| ≤ (R : ℝ) * n) →
      SmoothOnSubbox B A C m (InvFreezeSpec.toReal origin + offset) ε →
      ∃ p : AdaptedPolynomial M.toFilteredLieGroup r,
        SmoothAtScale B A D n p ∧
        ∀ x, p.eval x = ε.eval (x + InvFreezeSpec.toReal origin) := by
  let c := max C R
  obtain ⟨D, hD⟩ := absorb ((Fintype.card (MultiIndex r k) : ℝ) * 2 ^ k) c (2*k+1)
  refine ⟨D, ?_⟩
  intro N d n m M B A origin offset ε hA hn hm hoff hε
  obtain ⟨p, hmp, hp, he⟩ := hε
  obtain ⟨p', hcoeff, heval⟩ := translatePolynomial p (-offset)
  have hC : Q A C ≤ Q A c := q_mono A hA (le_max_left _ _)
  have hQ : 1 ≤ Q A c := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hQp : 0 < Q A c := Real.exp_pos _
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hRc : (R : ℝ) ≤ Q A c := by
    have hR : (R : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
    exact hR.trans ((pow_le_pow_left₀ (by norm_num) hA R).trans
      ((pow_le_pow_right₀ (by linarith) (le_max_right C R)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))
  have hnmc : (n : ℝ) ≤ m * Q A c :=
    (div_le_iff₀ hQp).mp ((div_le_div_of_nonneg_left hnp.le (Real.exp_pos _) hC).trans hm)
  refine ⟨p', ⟨hn, ?_⟩, fun x => ?_⟩
  · intro β j
    rw [hcoeff, map_sum]
    simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hTerm (α : MultiIndex r k) :
        |translateWeight (-offset) α.val β.val * B.basis.repr (p.coefficient α) j| ≤
          ((2 : ℝ) ^ k * Q A c ^ (2*k+1)) / (n : ℝ) ^ totalDegree β.val := by
      by_cases hab : ∀ i, β.val i ≤ α.val i
      · let a := totalDegree α.val
        let b := totalDegree β.val
        have hba : b ≤ a := Finset.sum_le_sum (fun i _ => hab i)
        have hak : a ≤ k := α.property
        have hW : |translateWeight (-offset) α.val β.val| ≤
            (2 : ℝ) ^ a * (Q A c * (n : ℝ)) ^ (a - b) := by
          unfold translateWeight
          rw [Finset.abs_prod]
          simp only [abs_mul, abs_pow, Pi.neg_apply, abs_neg]
          calc
            _ ≤ ∏ i : Fin r, (2 : ℝ) ^ α.val i *
                (Q A c * (n : ℝ)) ^ (α.val i - β.val i) := by
              apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
              intro i _
              apply mul_le_mul _ _ (by positivity) (by positivity)
              · rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast Nat.choose_le_two_pow (α.val i) (β.val i)
              · exact pow_le_pow_left₀ (abs_nonneg _)
                  ((hoff i).trans (mul_le_mul_of_nonneg_right hRc hnp.le)) _
            _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
              simp only [a, b, totalDegree]
              rw [Finset.sum_tsub_distrib]
              exact fun i _ => hab i
        let u := B.basis.repr (p.coefficient α) j
        have hu : |u| ≤ Q A c ^ (a + 1) / (n : ℝ) ^ a := by
          have hm' := pow_le_pow_left₀ hnp.le hnmc a
          rw [mul_pow] at hm'
          have hu' : |u| * m ^ a ≤ Q A c :=
            (le_div_iff₀ (pow_pos hmp a)).mp ((hp α j).trans
              (div_le_div_of_nonneg_right hC (by positivity)))
          apply (le_div_iff₀ (pow_pos hnp a)).mpr
          calc
            _ ≤ |u| * (m ^ a * Q A c ^ a) := mul_le_mul_of_nonneg_left hm' (abs_nonneg _)
            _ = |u| * m ^ a * Q A c ^ a := by ring
            _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hu' (by positivity)
        rw [abs_mul]
        calc
          _ ≤ ((2 : ℝ) ^ a * (Q A c * (n : ℝ)) ^ (a - b)) *
              (Q A c ^ (a + 1) / (n : ℝ) ^ a) :=
            mul_le_mul hW hu (abs_nonneg _) (by positivity)
          _ = ((2 : ℝ) ^ a * Q A c ^ ((a - b) + (a + 1))) / (n : ℝ) ^ b := by
            rw [mul_pow, pow_add (Q A c), show (n : ℝ) ^ a = (n : ℝ) ^ (a-b) * (n : ℝ) ^ b by
              rw [← pow_add, Nat.sub_add_cancel hba]]
            field_simp
            rw [pow_add (Q A c), pow_succ (Q A c) a]
            exact mul_assoc _ _ _
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hak)
              (pow_le_pow_right₀ hQ (by omega)) (by positivity) (by positivity)
      · rw [translateWeight_zero _ hab, zero_mul, abs_zero]
        positivity
    calc
      _ ≤ ∑ _ : MultiIndex r k, ((2 : ℝ) ^ k * Q A c ^ (2*k+1)) /
          (n : ℝ) ^ totalDegree β.val := Finset.sum_le_sum (fun α _ => hTerm α)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_div_assoc, ← mul_assoc]
        exact div_le_div_of_nonneg_right (hD A hA) (by positivity)
  · rw [heval, he]
    congr 1
    abel

open private exp_central_commute from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze

/-- Each residue patch descends through both the middle lattice and the
connected top layer that acts trivially on the observable. -/
private theorem descendPatch
    {N : NilpotentLieGroup.{u,v}} {s k : ℕ} {M : FilteredNilmanifold N k}
    {P R : Type*} [Group P] [Group R]
    {T : Submodule ℝ N.Algebra} {η : T →ₗ[ℝ] ℝ}
    (F : M.Quotient → ℂ) (hs : N.lowerCentral (s + 1) = ⊥)
    (hF : InvPolySpec.HasVerticalFrequency M η F)
    (f : P →* N.G) (π : P →* R) (hπ : Function.Surjective π)
    (Λ : Subgroup P) (Γ : Subgroup R) (hΓ : Γ = Λ.map π) (a ε : N.G)
    (hΛ : ∀ ℓ ∈ Λ, a⁻¹ * f ℓ * a ∈ M.lattice)
    (hker : ∀ b ∈ π.ker, ∃ Z : T, f b = N.exp (Z : N.Algebra) ∧ η Z = 0) :
    ∃ F' : R ⧸ Γ → ℂ, ∀ x,
      F' (QuotientGroup.mk (π x)) = F (QuotientGroup.mk (ε * f x * a)) := by
  classical
  subst Γ
  let G (x : P) := F (QuotientGroup.mk (ε * f x * a))
  have hGΛ (x ℓ : P) (hℓ : ℓ ∈ Λ) : G (x * ℓ) = G x := by
    unfold G
    apply congrArg F
    symm
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc] using hΛ ℓ hℓ
  have hGker (x b : P) (hb : b ∈ π.ker) : G (x * b) = G x := by
    obtain ⟨Z, hZ, hη⟩ := hker b hb
    change F (QuotientGroup.mk (ε * f (x * b) * a)) = F (QuotientGroup.mk (ε * f x * a))
    rw [map_mul, hZ, ← mul_assoc]
    rw [(exp_central_commute hs (Z : N.Algebra) (hF.1 Z) (ε * f x)).eq]
    rw [mul_assoc]
    have h := hF.2.2 Z (QuotientGroup.mk (ε * f x * a))
    rw [hη] at h
    simpa [MulAction.Quotient.smul_mk, smul_eq_mul, additivePhase] using h
  have hG (x y : P)
      (hxy : (QuotientGroup.mk (π x) : R ⧸ Λ.map π) = QuotientGroup.mk (π y)) :
      G x = G y := by
    obtain ⟨ℓ, hℓ, hπℓ⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp hxy)
    let b := x⁻¹ * y * ℓ⁻¹
    have hb : b ∈ π.ker := by
      change π (x⁻¹ * y * ℓ⁻¹) = 1
      rw [map_mul, map_mul, map_inv, map_inv, ← hπℓ, mul_inv_cancel]
    have hy : y = (x * b) * ℓ := by simp [b, mul_assoc]
    calc
      G x = G (x * b) := (hGker x b hb).symm
      _ = G ((x * b) * ℓ) := (hGΛ (x * b) ℓ hℓ).symm
      _ = G y := congrArg G hy.symm
  have hlift : Function.Surjective (fun x : P =>
      (QuotientGroup.mk (π x) : R ⧸ Λ.map π)) :=
    QuotientGroup.mk_surjective.comp hπ
  refine ⟨fun y => G (Classical.choose (hlift y)), ?_⟩
  intro x
  exact hG _ _ (Classical.choose_spec (hlift (QuotientGroup.mk (π x))))

open private extend_bounded_real from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

private theorem metricComplexExtension {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (F : S → ℂ) (b L : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hF : ∀ x, ‖F x‖ ≤ b)
    (hLip : ∀ x y : S, dist (F x) (F y) ≤ L * dist x.1 y.1) :
    ∃ G : X → ℂ, (∀ x : S, G x = F x) ∧ (∀ x, ‖G x‖ ≤ 2*b) ∧
      ∀ x y, dist (G x) (G y) ≤ (2*L) * dist x y := by
  let K : NNReal := ⟨L, hL⟩
  obtain ⟨R, hR, hbR, hRLip⟩ := extend_bounded_real (fun x => (F x).re) (K := K)
    (fun x => (Complex.abs_re_le_norm _).trans (hF x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_re]
      change |(F x - F y).re| ≤ L * dist x.1 y.1
      exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y)) hb
  obtain ⟨I, hI, hbI, hILip⟩ := extend_bounded_real (fun x => (F x).im) (K := K)
    (fun x => (Complex.abs_im_le_norm _).trans (hF x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_im]
      change |(F x - F y).im| ≤ L * dist x.1 y.1
      exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y)) hb
  use fun x => (R x : ℂ) + (I x : ℂ) * Complex.I
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · change (R x : ℂ) + (I x : ℂ) * Complex.I = F x
    rw [hR x, hI x, Complex.re_add_im]
  · calc
      _ ≤ ‖(R x : ℂ)‖ + ‖(I x : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 2 * b := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact (add_le_add (hbR x) (hbI x)).trans_eq (two_mul b).symm
  · rw [dist_eq_norm, show (R x : ℂ) + (I x : ℂ) * Complex.I -
        ((R y : ℂ) + (I y : ℂ) * Complex.I) = ((R x - R y : ℝ) : ℂ) +
          ((I x - I y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    have h1 := hRLip.dist_le_mul x y
    have h2 := hILip.dist_le_mul x y
    rw [dist_eq_norm] at h1 h2
    calc
      _ ≤ ‖((R x - R y : ℝ) : ℂ)‖ + ‖((I x - I y : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul, add_mul]
        exact add_le_add h1 h2


private theorem circle_dist_of_small_difference {x y : ℝ} (h : |x - y| ≤ 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h)

private theorem circle_residue_gap {q : ℕ} (hq : 0 < q)
    (a b : Fin q) (hab : a ≠ b) :
    1 / (q : ℝ) ≤ dist ((((a.val : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) ((((b.val : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let x : ℝ := (a.val : ℝ) / q
  let y : ℝ := (b.val : ℝ) / q
  have hax : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simp only [zero_add, Set.mem_Ico, x]
    exact ⟨by positivity, (div_lt_one hq').mpr (by exact_mod_cast a.isLt)⟩
  have hby : y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simp only [zero_add, Set.mem_Ico, y]
    exact ⟨by positivity, (div_lt_one hq').mpr (by exact_mod_cast b.isLt)⟩
  have hne : (x : UnitAddCircle) ≠ (y : UnitAddCircle) := by
    intro hc
    have hxy := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hax hby).mp hc
    apply hab
    apply Fin.ext
    dsimp [x, y] at hxy
    have h := congrArg (fun t : ℝ => t * (q : ℝ)) hxy
    change (a.val : ℝ) / (q : ℝ) * (q : ℝ) = (b.val : ℝ) / (q : ℝ) * (q : ℝ) at h
    simp only [div_mul_cancel₀ _ hq'.ne'] at h
    exact_mod_cast h
  let z : ℤ := (a.val : ℤ) - (b.val : ℤ) - round (x - y) * q
  have hz : |(z : ℝ)| / q = |x - y - round (x - y)| := by
    nth_rw 1 [← abs_of_pos hq']
    rw [← abs_div]
    congr 1
    dsimp [z, x, y]
    push_cast
    field_simp
  change 1 / (q : ℝ) ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← hz]
  have hz₀ : z ≠ 0 := by
    intro hz₀
    have hh : dist (x : UnitAddCircle) (y : UnitAddCircle) = 0 := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← hz, hz₀]
      simp
    exact hne (dist_eq_zero.mp hh)
  apply div_le_div_of_nonneg_right _ hq'.le
  rw [← Int.cast_abs]
  have h : (0 : ℤ) < |z| := abs_pos.mpr hz₀
  exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)



private theorem dist_box_torus {r : ℕ} (x y : Fin r → ℝ)
    (hx : ‖x‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1 / 4) :
    dist (fun i => (x i : UnitAddCircle)) (fun i => (y i : UnitAddCircle)) = dist x y := by
  have he (i : Fin r) :
      dist (x i : UnitAddCircle) (y i : UnitAddCircle) = dist (x i) (y i) := by
    rw [Real.dist_eq]
    apply circle_dist_of_small_difference
    calc
      |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add
        ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)
      _ = 1 / 2 := by norm_num
  apply le_antisymm
  · exact (dist_pi_le_iff (by positivity)).mpr (fun i => (he i).le.trans (dist_le_pi_dist x y i))
  · exact (dist_pi_le_iff (by positivity)).mpr
      (fun i => (he i).ge.trans (dist_le_pi_dist (fun j => (x j : UnitAddCircle)) (fun j => (y j : UnitAddCircle)) i))

private noncomputable def residueTorus {r q : ℕ} (a : Fin r → Fin q) : Fin r → UnitAddCircle :=
  fun i => (((a i).val : ℝ) / (q : ℝ) : ℝ)

private theorem dist_residue_torus {r q : ℕ} (hq : 0 < q)
    (a b : Fin r → Fin q) (hab : a ≠ b) :
    1 / (q : ℝ) ≤ dist (residueTorus a) (residueTorus b) := by
  classical
  have h : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i, hi⟩ := h
  exact (circle_residue_gap hq (a i) (b i) hi).trans
    (dist_le_pi_dist (residueTorus a) (residueTorus b) i)

private theorem gluing_on_torus_grid {r q : ℕ} {X : Type*} [PseudoMetricSpace X] (hq : 0 < q)
    (L b : ℝ) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (F : (Fin r → Fin q) → {x : Fin r → ℝ // ‖x‖ ≤ 1 / 4} → X → ℂ)
    (hF : ∀ a x y, ‖F a x y‖ ≤ b)
    (hLip : ∀ a x x' y y', dist (F a x y) (F a x' y') ≤ L * (dist x.1 x'.1 + dist y y')) :
    let K := max (2 * L) (2 * b * (q : ℝ))
    ∃ G : ((Fin r → UnitAddCircle) × X) × (Fin r → UnitAddCircle) → ℂ,
      (∀ a x y, G ((fun i => (x.1 i : UnitAddCircle), y), residueTorus a) = F a x y) ∧
      (∀ z, ‖G z‖ ≤ 2 * b) ∧ ∀ z w, dist (G z) (G w) ≤ (2 * K) * dist z w := by
  classical
  dsimp only
  let T := ((Fin r → UnitAddCircle) × X) × (Fin r → UnitAddCircle)
  let V := (Fin r → Fin q) × {x : Fin r → ℝ // ‖x‖ ≤ 1 / 4} × X
  let f (a : V) : ℂ := F a.1 a.2.1 a.2.2
  let e (a : V) : T := ((fun i => (a.2.1.1 i : UnitAddCircle), a.2.2), residueTorus a.1)
  let K := max (2 * L) (2 * b * (q : ℝ))
  have hK : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hdist (a a' : V) : dist (f a) (f a') ≤ K * dist (e a) (e a') := by
    have hp : dist (e a) (e a') =
        max (max (dist a.2.1.1 a'.2.1.1) (dist a.2.2 a'.2.2))
          (dist (residueTorus a.1) (residueTorus a'.1)) := by
      change max (max (dist (fun i => (a.2.1.1 i : UnitAddCircle))
        (fun i => (a'.2.1.1 i : UnitAddCircle))) (dist a.2.2 a'.2.2))
        (dist (residueTorus a.1) (residueTorus a'.1)) = _
      rw [dist_box_torus _ _ a.2.1.2 a'.2.1.2]
    by_cases heq : a.1 = a'.1
    · have hx : dist a.2.1.1 a'.2.1.1 ≤ dist (e a) (e a') :=
        hp ▸ (le_max_left _ _).trans (le_max_left _ _)
      have hy : dist a.2.2 a'.2.2 ≤ dist (e a) (e a') :=
        hp ▸ (le_max_right _ _).trans (le_max_left _ _)
      have hh : dist (f a) (f a') ≤ L * (dist a.2.1.1 a'.2.1.1 + dist a.2.2 a'.2.2) := by
        simpa only [f, heq] using hLip a'.1 a.2.1 a'.2.1 a.2.2 a'.2.2
      calc
        _ ≤ _ := hh
        _ ≤ L * (dist (e a) (e a') + dist (e a) (e a')) :=
          mul_le_mul_of_nonneg_left (add_le_add hx hy) hL
        _ = (2 * L) * dist (e a) (e a') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · have hd : 1 / (q : ℝ) ≤ dist (e a) (e a') :=
        (dist_residue_torus hq _ _ heq).trans (hp ▸ le_max_right _ _)
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hfb : dist (f a) (f a') ≤ 2 * b := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hF _ _ _) (hF _ _ _)).trans_eq (two_mul b).symm)
      calc
        _ ≤ 2 * b := hfb
        _ = (2 * b * (q : ℝ)) * (1 / (q : ℝ)) := by field_simp
        _ ≤ (2 * b * (q : ℝ)) * dist (e a) (e a') := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  let S := Set.range e
  let g (a : S) := f (Classical.choose a.2)
  have hg (a : V) : g ⟨e a, ⟨a, rfl⟩⟩ = f a := by
    let z : S := ⟨e a, ⟨a, rfl⟩⟩
    have hh := hdist (Classical.choose z.2) a
    rw [Classical.choose_spec z.2] at hh
    have hzero : dist (↑z : T) (e a) = 0 := dist_self _
    rw [hzero, mul_zero] at hh
    exact dist_le_zero.mp hh
  have hgb (z : S) : ‖g z‖ ≤ b := hF _ _ _
  have hgl (z w : S) : dist (g z) (g w) ≤ K * dist z.1 w.1 := by
    have hh := hdist (Classical.choose z.2) (Classical.choose w.2)
    rwa [Classical.choose_spec z.2, Classical.choose_spec w.2] at hh
  obtain ⟨G, hG, hGb, hGl⟩ := metricComplexExtension g b K hb hK hgb hgl
  exact ⟨G, fun a x y => (hG ⟨e (a, x, y), ⟨_, rfl⟩⟩).trans (hg (a, x, y)), hGb, hGl⟩


/-- An exponential grid that is already a subgroup can be given integral
coordinates without changing any of the ambient filtration layers. -/
private theorem adaptCommonGrid (s k : ℕ) :
    ∃ c : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d K q : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (Λ : Subgroup N.G), N.lowerCentral (s + 1) = ⊥ →
    1 ≤ K → ChartSpec.RationalBasis B.basis K →
    0 < q → q ≤ K → (Λ : Set N.G) = expCoords B.basis '' Grid d q →
    ∃ (M' : FilteredNilmanifold N k) (B' : AdaptedIntegralBasis M' d),
      M'.lattice = Λ ∧ (∀ i, M'.layer i = M.layer i) ∧
      BoundedChange B.basis B'.basis (budget d K c) ∧
      ChartSpec.RationalBasis B'.basis (budget d K c) := by
  obtain ⟨c, hAdapt⟩ := Grids.adaptedBasisFromGrids.{u,v} s k
  refine ⟨c, ?_⟩
  intro N d K q M B Λ hs hK hB hq hqK hΛ
  have hgrid : HasLogarithmicGrids B.basis Λ 1 q := by
    refine ⟨by decide, hq, ?_, ?_⟩
    · intro z
      change N.exp (∑ i, ((q : ℝ) * (z i : ℝ)) • B.basis i) ∈ (Λ : Set N.G)
      rw [← B.basis.equivFun_symm_apply, hΛ]
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · intro x hx
      have hx' : x ∈ expCoords B.basis '' Grid d q :=
        hΛ ▸ (show x ∈ (Λ : Set N.G) from hx)
      obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hx'
      refine ⟨fun i => (q : ℤ) * z i, fun i => ?_⟩
      simp only [ChartSpec.logCoords, expCoords, Nat.cast_one, div_one, Int.cast_mul,
        Int.cast_natCast]
      rw [(Bch.diffeomorphism N).1]
      change B.basis.equivFun (B.basis.equivFun.symm _) i = _
      rw [LinearEquiv.apply_symm_apply]
  obtain ⟨M', B', hM', hL', _, hChange, hB'⟩ :=
    hAdapt N d K M.toFilteredLieGroup Λ B.basis hs hK hB
      (GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B) q 1 hqK hK hgrid
  exact ⟨M', B', hM', hL', hChange, hB'⟩

open InvPolySpec


private theorem scalar_monomials_unique {r k : ℕ} (a : MultiIndex r k → ℝ)
    (ha : ∀ x, ∑ β : MultiIndex r k, monomial β.val x * a β = 0) :
    ∀ β, a β = 0 := by
  classical
  let α (β : MultiIndex r k) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm β.val
  have hi : Function.Injective α := Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
  let p : MvPolynomial (Fin r) ℝ := ∑ β, MvPolynomial.monomial (α β) (a β)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hval (β : MultiIndex r k) :
        MvPolynomial.eval x (MvPolynomial.monomial (α β) (a β)) =
          monomial β.val x * a β := by
      rw [MvPolynomial.eval_monomial, mul_comm]
      congr 1
      rw [monomial]
      trans ∏ i : Fin r, x i ^ (α β i)
      · exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi' => by
          simp [Finsupp.notMem_support_iff.mp hi'])
      · rfl
    simpa only [p, map_sum, hval] using ha x
  intro β
  have hc := congrArg (fun p : MvPolynomial (Fin r) ℝ => p.coeff (α β)) hp
  change p.coeff (α β) = (0 : ℝ) at hc
  simpa only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    hi.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hc

private theorem coefficients_mem {N : NilpotentLieGroup} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (S : Submodule ℝ N.Algebra) (hp : ∀ x, p.logPolynomial x ∈ S) :
    ∀ β, p.coefficient β ∈ S := by
  classical
  let B := Module.Free.chooseBasis ℝ (N.Algebra ⧸ S)
  intro β
  have hβ : S.mkQ (p.coefficient β) = 0 := by
    apply B.repr.injective
    ext j
    let L := (B.coord j).comp S.mkQ
    have hpoly (x : Fin r → ℝ) : ∑ β : MultiIndex r k, monomial β.val x * L (p.coefficient β) = 0 := by
      have hx : S.mkQ (p.logPolynomial x) = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr (hp x)
      have hLx : L (p.logPolynomial x) = 0 := by simp [L, hx]
      simpa [AdaptedPolynomial.logPolynomial, map_sum, map_smul] using hLx
    change L (p.coefficient β) = B.repr (0 : N.Algebra ⧸ S) j
    rw [map_zero, Finsupp.zero_apply]
    exact scalar_monomials_unique _ hpoly β
  exact (Submodule.Quotient.mk_eq_zero S).mp hβ


open private budget_one_bounds controlled_linear_combination height_mono_real
  budget_mono_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private budget_base budget_comp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup

/-- The intersection of the common grid with the middle group, in intrinsic
integral coordinates. The embedding preserves each layer and has controlled height. -/
private theorem realizeCommonMiddle (s k : ℕ) :
    ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d K q : ℕ}
      {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
      (Λ H : Subgroup N.G), N.lowerCentral (s + 1) = ⊥ →
      1 ≤ K → ChartSpec.RationalBasis B.basis K → B.subgroupHeightAtMost H K →
      0 < q → q ≤ K → (Λ : Set N.G) = expCoords B.basis '' Grid d q →
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k) (e : ℕ)
        (E : AdaptedIntegralBasis Y e) (f : P.G ≃* H)
        (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra),
        e ≤ d ∧ P.lowerCentral (s + 1) = ⊥ ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) ∧
        Y.lattice.map f.toMonoidHom = Λ.subgroupOf H ∧
        Function.Injective J ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (J z)) ∧
        ChartSpec.RationalBasis E.basis (budget d K C) ∧
        ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) (budget d K C) := by
  classical
  obtain ⟨c, hAdapt⟩ := adaptCommonGrid.{u,v} s k
  obtain ⟨c', hSub⟩ := Grids.subgroupGrids.{u,v} s k
  refine ⟨c + 2 + c' + 1 + 2 + 2, ?_⟩
  intro N d K q M B Λ H hs hK hB hH hq hqK hΛ
  obtain ⟨M', B', hM', hL', hChange, hB'⟩ := hAdapt B Λ hs hK hB hq hqK hΛ
  obtain ⟨hConn, V, e, b, hV, hb⟩ := hH
  have hHclosed : IsClosed (H : Set N.G) := by
    have h : (H : Set N.G) = N.log ⁻¹' (V : Set N.Algebra) := by
      ext x
      change x ∈ H ↔ N.log x ∈ (V : Set N.Algebra)
      rw [hV]
      change x ∈ H ↔ N.exp (N.log x) ∈ H
      rw [(Bch.diffeomorphism N).2.1]
    rw [h]
    exact V.closed_of_finiteDimensional.preimage (Bch.diffeomorphism N).2.2.2.continuous
  obtain ⟨S, hS, hHS⟩ := Bch.subgroup N H hHclosed hConn.1
  have hVS : V = S.toSubmodule := SetLike.coe_injective (hV.trans hS.symm)
  let a := b.map (LinearEquiv.ofEq V S.toSubmodule hVS)
  have ha (i : Fin e) : (a i : N.Algebra) = (b i : N.Algebra) := rfl
  let K₀ := budget d K c
  let K₁ := budget d K₀ 1
  have hKK₀ : K ≤ K₀ := budget_base hK
  have hK₀ : 1 ≤ K₀ := hK.trans hKK₀
  have hK₀K₁ : K₀ ≤ K₁ := budget_base hK₀
  have hK₁ : 1 ≤ K₁ := hK₀.trans hK₀K₁
  have hb' (i j) : RationalEntryHeightAtMost (B'.basis.repr (a i : N.Algebra) j) K₁ := by
    have hx (t : Fin d) :
        RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) t) K₀ := by
      rw [ha]
      exact height_mono_real (Nat.cast_le.mpr hKK₀) (hb i t)
    have hh := controlled_linear_combination B'.basis hK₀ hK₀ B.basis
      LinearMap.id (a i : N.Algebra) hx hChange.2 j
    exact height_mono_real (Nat.cast_le.mpr (by
      simpa only [pow_two] using budget_one_bounds (d := d) (m := d) hK₀ le_rfl)) hh
  obtain ⟨U, hU, _, _, _, P, Y, f, l, bP, _, _, hsP, hExp, hlat, hlay, hc, hcontrolled⟩ :=
    hSub N d K₁ M' B' S e a hs hK₁
      (fun i j t => height_mono_real (Nat.cast_le.mpr hK₀K₁) (hB' i j t)) hb'
  have hUH : U = H := SetLike.coe_injective (hU.trans hHS)
  subst U
  let J := S.incl.comp l.toLieHom
  obtain ⟨_, _, _, E, hEchange, hE⟩ := hcontrolled
  have hed : e ≤ d := by
    have h := Submodule.finrank_le S.toSubmodule
    change Module.finrank ℝ S.toSubmodule ≤ Module.finrank ℝ N.Algebra at h
    simpa [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis] using h
  let K₂ := budget d K₁ c'
  let K₃ := budget d K₂ 1
  let K₄ := budget d K₃ 1
  have hK₁K₂ : K₁ ≤ K₂ := budget_base hK₁
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁K₂
  have hK₂K₃ : K₂ ≤ K₃ := budget_base hK₂
  have hK₃ : 1 ≤ K₃ := hK₂.trans hK₂K₃
  have hK₃K₄ : K₃ ≤ K₄ := budget_base hK₃
  have hbudget (k : ℕ) (h : 1 ≤ k) (a b : ℕ) :
      budget d (budget d k a) b ≤ budget d k (a + b + 1) := budget_comp h
  have hK₄' : K₄ ≤ budget d K (c + 2 + c' + 1 + 2 + 2) := by
    have h₁ : K₁ ≤ budget d K (c + 2) := hbudget K hK c 1
    have h₂ : K₂ ≤ budget d K (c + 2 + c' + 1) :=
      (budget_mono_height (C := c') h₁).trans (hbudget K hK (c + 2) c')
    have h₃ : K₃ ≤ budget d K (c + 2 + c' + 1 + 2) :=
      (budget_mono_height (C := 1) h₂).trans (hbudget K hK (c + 2 + c' + 1) 1)
    exact (budget_mono_height (C := 1) h₃).trans (hbudget K hK (c + 2 + c' + 1 + 2) 1)
  have hJb (i j) : RationalEntryHeightAtMost (B.basis.repr (J (bP i)) j) K₃ := by
    have hx (t : Fin e) :
        RationalEntryHeightAtMost (a.repr (l (bP i)) t) K₂ := by
      exact hc.1 i t
    have hl (t : Fin e) (p : Fin d) :
        RationalEntryHeightAtMost (B.basis.repr (S.toSubmodule.subtype (a t)) p) K₂ := by
      change RationalEntryHeightAtMost (B.basis.repr (a t : N.Algebra) p) K₂
      rw [ha]
      exact height_mono_real (Nat.cast_le.mpr (hKK₀.trans (hK₀K₁.trans hK₁K₂))) (hb t p)
    have hh := controlled_linear_combination B.basis hK₂ hK₂ a S.toSubmodule.subtype
      (l (bP i)) hx hl j
    exact height_mono_real (Nat.cast_le.mpr (by
      simpa only [pow_two] using budget_one_bounds hK₂ hed)) hh
  refine ⟨P, Y, e, E, f, J, hed, hsP, ?_, hM' ▸ hlat,
    Subtype.val_injective.comp l.injective, hExp, ?_, ?_⟩
  · intro i
    rw [hlay i, hL' i]
  · intro i j t
    exact height_mono_real (Nat.cast_le.mpr (hK₂K₃.trans (hK₃K₄.trans hK₄'))) (hE i j t)
  · intro i j
    have hx (t : Fin e) : RationalEntryHeightAtMost (bP.repr (E.basis i) t) K₃ :=
      height_mono_real (Nat.cast_le.mpr hK₂K₃) (hEchange.1 i t)
    have hh := controlled_linear_combination B.basis hK₃ hK₃ bP J.toLinearMap (E.basis i) hx hJb j
    exact height_mono_real (Nat.cast_le.mpr (le_trans (by
      simpa only [pow_two] using budget_one_bounds hK₃ hed) hK₄')) hh

/-- Keep the same filtration and lattice once the last layer is trivial. -/
private def shortenFiltration {P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (Y : FilteredNilmanifold P k) (hk : 0 < k) (hY : Y.layer k = ⊥) :
    FilteredNilmanifold P (k - 1) where
  lattice := Y.lattice
  isLattice := Y.isLattice
  layer := Y.layer
  layer_zero := Y.layer_zero
  layer_one := Y.layer_one
  decreasing := Y.decreasing
  trivial := fun i hi => by
    obtain rfl | h := eq_or_lt_of_le (show k ≤ i by omega)
    · exact hY
    · exact Y.trivial i h
  commutator_le := Y.commutator_le
  closed := Y.closed
  connected := Y.connected
  rational := Y.rational

/-- The last logarithmic layer has a basis consisting of ambient integral
basis vectors. -/
private theorem topLayerIdeal {P : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {Y : FilteredNilmanifold P k} (E : AdaptedIntegralBasis Y e) :
    ∃ (I : LieIdeal ℝ P.Algebra) (t : ℕ) (a : Module.Basis (Fin t) ℝ I),
      (I : Set P.Algebra) = Y.lieLayer k ∧
      ∀ i j, RationalEntryHeightAtMost (E.basis.repr (a i : P.Algebra) j) 1 := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration P k Y.toFilteredLieGroup
  let I : LieIdeal ℝ P.Algebra :=
    { (L.layer k).toSubmodule with
      lie_mem := by
        intro x y hy
        have h := L.bracket_mem 0 k (x := x) (y := y)
          (by rw [L.layer_zero]; trivial) hy
        change ⁅x, y⁆ ∈ L.layer k
        simpa only [zero_add] using h }
  have hI : (I : Set P.Algebra) = Y.lieLayer k := (hL k).1
  obtain ⟨j, _, hj⟩ := E.adapted_tail k
  let U := {i : Fin e // j ≤ (i : ℕ)}
  let f : U → P.Algebra := fun i => E.basis i.val
  have hf : LinearIndependent ℝ f := E.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hSpan : Submodule.span ℝ (Set.range f) = I.toSubmodule := by
    apply SetLike.coe_injective
    change (Submodule.span ℝ (Set.range f) : Set P.Algebra) = (I : Set P.Algebra)
    rw [hI, hj]
    have hr : Set.range f = (fun i => E.basis i) '' {i : Fin e | j ≤ (i : ℕ)} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [hr]
    rfl
  let eqv := Fintype.equivFin U
  let a := ((Module.Basis.span hf).map (LinearEquiv.ofEq _ _ hSpan)).reindex eqv
  refine ⟨I, Fintype.card U, a, hI, fun i l => ?_⟩
  have ha : (a i : P.Algebra) = E.basis (eqv.symm i).val := by
    simp [a, f]
  rw [ha, Module.Basis.repr_self, Finsupp.single_apply]
  split
  · exact ⟨1, by norm_num, by norm_num [LocalUniformity.rationalHeight]⟩
  · exact ⟨0, by norm_num, by norm_num [LocalUniformity.rationalHeight]⟩

/-- Quotient the middle group by the last layer, with the actual image
lattice and projected filtration. The right section is bounded in integral
coordinates so it can be used to estimate the descended observable. -/
private theorem quotientTop (s k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {P : NilpotentLieGroup.{u,v}} {e K : ℕ}
      {Y : FilteredNilmanifold P k} (E : AdaptedIntegralBasis Y e),
      P.lowerCentral (s + 1) = ⊥ → 1 ≤ K → ChartSpec.RationalBasis E.basis K →
      ∃ (R : NilpotentLieGroup.{u,v}) (Z : FilteredNilmanifold R (k - 1)) (t : ℕ)
        (B : AdaptedIntegralBasis Z t) (π : P.G →* R.G)
        (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) (J : R.Algebra →ₗ[ℝ] P.Algebra),
        t ≤ e ∧ R.lowerCentral (s + 1) = ⊥ ∧
        Function.Surjective π ∧ Z.lattice = Y.lattice.map π ∧
        π.ker = Y.layer k ∧
        (∀ i, Z.layer i = (Y.layer i).map π) ∧
        (∀ x, π (P.exp x) = R.exp (L x)) ∧
        Function.RightInverse J L ∧
        ChartSpec.RationalBasis B.basis (budget e K C) ∧
        ∀ i j, RationalEntryHeightAtMost (E.basis.repr (J (B.basis i)) j) (budget e K C) := by
  classical
  obtain ⟨c, hQuot⟩ := Grids.quotientGrids.{u,v} s k
  refine ⟨c + 2, ?_⟩
  intro P e K Y E hs hK hE
  obtain ⟨I, t₀, a, hI, ha⟩ := topLayerIdeal E
  obtain ⟨U, hUnormal, hU, _, _, R, Z, f, L, J, t, b, ht, _, _, hsR,
    _, hJ, hExp, _, hLat, hLayers, _, hJcoords, hBdata⟩ :=
    hQuot P e K Y E I t₀ a hs hK hE
      (fun i j => height_mono_real (by exact_mod_cast hK) (ha i j))
  let π : P.G →* R.G := f.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  have hπ : ∀ x, f (π x) = QuotientGroup.mk x := fun x => f.apply_symm_apply _
  have hπsurj : Function.Surjective π := f.symm.surjective.comp QuotientGroup.mk_surjective
  have hKer : π.ker = Y.layer k := by
    ext x
    change π x = 1 ↔ x ∈ Y.layer k
    have hx : π x = 1 ↔ x ∈ U := by
      rw [← f.injective.eq_iff, hπ, map_one]
      exact QuotientGroup.eq_one_iff x
    rw [hx]
    change x ∈ (U : Set P.G) ↔ x ∈ Y.layer k
    rw [hU, hI]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨P.log x, by change P.exp (P.log x) ∈ Y.layer k
                         rwa [(Bch.diffeomorphism P).2.1], (Bch.diffeomorphism P).2.1 x⟩
  have hcomp : f.toMonoidHom.comp π = QuotientGroup.mk' U := MonoidHom.ext hπ
  have hLayer (i : ℕ) : Z.layer i = (Y.layer i).map π := by
    rw [← Subgroup.map_injective (f := f.toMonoidHom) f.injective |>.eq_iff]
    rw [hLayers i, Subgroup.map_map, hcomp]
  have hZlat : Z.lattice = Y.lattice.map π := by
    rw [← Subgroup.map_injective (f := f.toMonoidHom) f.injective |>.eq_iff]
    rw [hLat, Subgroup.map_map, hcomp]
  have hTop : Z.layer k = ⊥ := by
    rw [hLayer, ← hKer]
    apply eq_bot_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Subgroup.mem_bot.mpr hy
  let Z' := shortenFiltration Z hk hTop
  obtain ⟨_, _, _, B, hbB, hB⟩ := hBdata
  let B' : AdaptedIntegralBasis Z' t :=
    ⟨B.basis, B.ideal_tail, B.adapted_tail, B.bijective, B.integral⟩
  let W := budget e K c
  have hW : 1 ≤ W := hK.trans (budget_base hK)
  have hbudget : budget e W 1 ≤ budget e K (c + 2) := budget_comp hK
  refine ⟨R, Z', t, B', π, L, J, ht, hsR, hπsurj, hZlat, hKer, hLayer,
    fun x => f.injective ((hπ _).trans (hExp x).symm), hJ, ?_, ?_⟩
  · intro i j p
    exact height_mono_real (Nat.cast_le.mpr ((budget_base hW).trans hbudget)) (hB i j p)
  · intro i j
    have hh := controlled_linear_combination E.basis hW hW b J (B.basis i)
      (hbB.1 i) hJcoords j
    exact height_mono_real (Nat.cast_le.mpr (le_trans (by
      simpa only [pow_two] using budget_one_bounds hW ht) hbudget)) hh

/-- Lift an adapted trajectory valued in the middle subgroup to its
intrinsic model with the intersection filtration. -/
private theorem liftMiddleTrajectory
    {N P : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (H : Subgroup N.G) (f : P.G ≃* H) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hExp : ∀ x, (f (P.exp x) : N.G) = N.exp (J x))
    (hLayers : ∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H)
    (w : AdaptedPolynomial M.toFilteredLieGroup r) (hw : ∀ x, w.eval x ∈ H) :
    ∃ p : AdaptedPolynomial Y.toFilteredLieGroup r,
      ∀ x, (f (p.eval x) : N.G) = w.eval x := by
  classical
  have hlog (x : Fin r → ℝ) : w.logPolynomial x ∈ LinearMap.range J.toLinearMap := by
    obtain ⟨y, hy⟩ := f.surjective ⟨w.eval x, hw x⟩
    refine ⟨P.log y, ?_⟩
    apply (Bch.diffeomorphism N).1.injective
    change N.exp (J (P.log y)) = N.exp (w.logPolynomial x)
    rw [← hExp, (Bch.diffeomorphism P).2.1, hy]
    rfl
  have h := coefficients_mem w (LinearMap.range J.toLinearMap) hlog
  choose X hX using h
  let p : AdaptedPolynomial Y.toFilteredLieGroup r :=
    ⟨X, fun β => by
      change P.exp (X β) ∈ Y.layer (totalDegree β.val)
      have hmem : f (P.exp (X β)) ∈
          (M.layer (totalDegree β.val)).subgroupOf H := by
        change (f (P.exp (X β)) : N.G) ∈ M.layer (totalDegree β.val)
        rw [hExp, show J (X β) = w.coefficient β from hX β]
        exact w.mem_layer β
      rw [← hLayers] at hmem
      exact (Subgroup.mem_map_iff_mem f.injective).mp hmem⟩
  refine ⟨p, fun x => ?_⟩
  change (f (P.exp (p.logPolynomial x)) : N.G) = N.exp (w.logPolynomial x)
  rw [hExp]
  congr 1
  simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, p]
  exact Finset.sum_congr rfl (fun β _ => congrArg (monomial β.val x • ·) (hX β))

/-- Apply the logarithmic quotient map to all coefficients. The top
coefficients are killed exactly, so the output is adapted at degree k-1. -/
private theorem projectMiddleTrajectory
    {P R : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {Y : FilteredNilmanifold P k} {Z : FilteredNilmanifold R (k - 1)}
    (hk : 0 < k) (π : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hKer : π.ker = Y.layer k)
    (hLayers : ∀ i, Z.layer i = (Y.layer i).map π)
    (hExp : ∀ x, π (P.exp x) = R.exp (L x))
    (w : AdaptedPolynomial Y.toFilteredLieGroup r) :
    ∃ p : AdaptedPolynomial Z.toFilteredLieGroup r,
      ∀ x, p.eval x = π (w.eval x) := by
  classical
  let up (β : MultiIndex r (k - 1)) : MultiIndex r k := ⟨β.val, β.property.trans (by omega)⟩
  let p : AdaptedPolynomial Z.toFilteredLieGroup r :=
    ⟨fun β => L (w.coefficient (up β)), fun β => by
      change R.exp (L (w.coefficient (up β))) ∈ Z.layer (totalDegree β.val)
      rw [← hExp, hLayers]
      exact ⟨P.exp (w.coefficient (up β)), w.mem_layer (up β), rfl⟩⟩
  refine ⟨p, fun x => ?_⟩
  change R.exp (p.logPolynomial x) = π (P.exp (w.logPolynomial x))
  rw [hExp]
  congr 1
  simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, p]
  let f (β : MultiIndex r k) := monomial β.val x • L (w.coefficient β)
  change ∑ β : MultiIndex r (k - 1), f (up β) = ∑ β : MultiIndex r k, f β
  let S := Finset.univ.filter (fun β : MultiIndex r k => totalDegree β.val ≤ k - 1)
  have hS : ∑ β ∈ S, f β = ∑ β : MultiIndex r k, f β := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro β _ hβ
    have htop : totalDegree β.val = k := by
      have hle := β.property
      have hn : ¬ totalDegree β.val ≤ k - 1 := by simpa [S] using hβ
      omega
    have hp : P.exp (w.coefficient β) ∈ π.ker := by
      rw [hKer]
      have hm := w.mem_layer β
      change P.exp (w.coefficient β) ∈ (Y.toFilteredLieGroup.layer k : Set P.G)
      simpa only [FilteredLieGroup.lieLayer, Set.mem_preimage, htop] using hm
    have hz : R.exp (L (w.coefficient β)) = 1 := (hExp _).symm.trans hp
    have hz' : L (w.coefficient β) = 0 := by
      apply (Bch.diffeomorphism R).1.injective
      rw [hz, (ExpDerivative.exponential R).1.1]
    simp [f, hz']
  rw [← hS]
  apply Finset.sum_bij (fun β _ => up β)
  · intro β _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.property⟩
  · intro β _ β' _ heq
    exact Subtype.ext (congrArg (fun t : MultiIndex r k => t.val) heq)
  · intro β hβ
    have hle : totalDegree β.val ≤ k - 1 := by simpa [S] using hβ
    exact ⟨⟨β.val, hle⟩, Finset.mem_univ _, rfl⟩
  · intro β _
    rfl

open private height_entry_abs_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private quotientDistance_le chainDistance_le_stepCost chainDistance_comm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- A bounded exponential section transfers a uniform ambient Lipschitz
bound through the central quotient. -/
private theorem patchLipschitz (s k : ℕ) :
    ∃ c₁ c₂ : ℕ, ∀ {N P R : NilpotentLieGroup.{u,v}} {d t K : ℕ}
      {M : FilteredNilmanifold N k} {Z : FilteredNilmanifold R (k - 1)}
      (B : AdaptedIntegralBasis M d) (D : AdaptedIntegralBasis Z t)
      (π : P.G →* R.G) (f : P.G →* N.G) (U : R.Algebra →ₗ[ℝ] P.Algebra)
      (V : R.Algebra →ₗ[ℝ] N.Algebra) (ε a : N.G)
      (F : M.Quotient → ℂ) (F' : Z.Quotient → ℂ),
      N.lowerCentral (s + 1) = ⊥ → Function.Surjective π →
      1 ≤ K → ChartSpec.RationalBasis B.basis K →
      ‖ChartSpec.logCoords B.basis ε‖ ≤ K →
      (∀ i j, |B.basis.repr (V (D.basis i)) j| ≤ K) →
      (∀ z, π (P.exp (U z)) = R.exp z) →
      (∀ z, f (P.exp (U z)) = N.exp (V z)) →
      (∀ x, F' (QuotientGroup.mk (π x)) = F (QuotientGroup.mk (ε * f x * a))) →
      (∀ x y, ‖F x - F y‖ ≤ (K : ℝ) * B.quotientDistance x y) →
      ∀ z w, ‖F' z - F' w‖ ≤
        ((t : ℝ) * ((K : ℝ) ^ 2 * ChainMetricSpec.budget d K c₁ * ChainMetricSpec.budget d K c₂)) *
          D.quotientDistance z w := by
  classical
  obtain ⟨c₁, hTranslate⟩ := ChainMetric.translationComparison.{u,v} s k
  obtain ⟨c₂, hStep⟩ := ChainMetric.singleStep.{u,v} s k
  refine ⟨c₁, c₂, ?_⟩
  intro N P R d t K M Z B D π f U V ε a F F' hs hπ hK hB hε hV hπexp hfexp hF' hF
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let C := (K : ℝ) ^ 2 * ChainMetricSpec.budget d K c₁ * ChainMetricSpec.budget d K c₂
  have hC : 0 ≤ C := by
    dsimp [C, ChainMetricSpec.budget]
    positivity
  apply InvMulti.observableLipschitzFromRadial D F' (1 / (K : ℝ)) C (by positivity) hC
  intro i τ hτ z
  obtain ⟨y, rfl⟩ := hπ z
  let X := τ • D.basis i
  let g := N.exp (V X)
  have hg : ‖ChartSpec.logCoords B.basis g‖ ≤ (K : ℝ) * |τ| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change |B.basis.repr (N.log (N.exp (V X))) j| ≤ (K : ℝ) * |τ|
    rw [(Bch.diffeomorphism N).1]
    change |B.basis.coord j (V (τ • D.basis i))| ≤ (K : ℝ) * |τ|
    rw [map_smul, map_smul, smul_eq_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hV i j) (abs_nonneg _)
  have hg' : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 :=
    hg.trans ((mul_le_mul_of_nonneg_left hτ hKpos.le).trans_eq (by field_simp))
  rw [← hπexp X, ← map_mul, hF', hF', map_mul, hfexp]
  let v := f y * a
  have hd : B.quotientDistance (QuotientGroup.mk (ε * g * v))
      (QuotientGroup.mk (ε * v)) ≤
        ChainMetricSpec.budget d K c₁ * (ChainMetricSpec.budget d K c₂ * ((K : ℝ) * |τ|)) := by
    have htrans := (hTranslate N d K M B hs hK hB ε hε).1 (g * v) v
    have hright := (ChainMetric.groupMetric.{u,v} N k d M B).1 g 1 v
    rw [one_mul, chainDistance_comm B g 1] at hright
    calc
      _ ≤ B.chainDistance (ε * g * v) (ε * v) := quotientDistance_le B _ _
      _ ≤ ChainMetricSpec.budget d K c₁ * B.chainDistance (g * v) v := by
        simpa only [mul_assoc] using htrans.1
      _ = ChainMetricSpec.budget d K c₁ * B.chainDistance 1 g := by rw [hright]
      _ ≤ ChainMetricSpec.budget d K c₁ * (ChainMetricSpec.budget d K c₂ * ((K : ℝ) * |τ|)) := by
        have hstep := (chainDistance_le_stepCost B 1 g).trans (hStep N d K M B hs hK hB g hg')
        have hc₁ : 0 ≤ ChainMetricSpec.budget d K c₁ := by
          dsimp [ChainMetricSpec.budget]
          positivity
        have hc₂ : 0 ≤ ChainMetricSpec.budget d K c₂ := by
          dsimp [ChainMetricSpec.budget]
          positivity
        exact mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left hg hc₂)) hc₁
  calc
    _ ≤ (K : ℝ) * B.quotientDistance (QuotientGroup.mk (ε * g * v))
        (QuotientGroup.mk (ε * v)) := by
      simpa only [g, v, mul_assoc] using hF (QuotientGroup.mk (ε * g * v)) (QuotientGroup.mk (ε * v))
    _ ≤ (K : ℝ) * (ChainMetricSpec.budget d K c₁ *
        (ChainMetricSpec.budget d K c₂ * ((K : ℝ) * |τ|))) :=
      mul_le_mul_of_nonneg_left hd hKpos.le
    _ = _ := by dsimp [C]; ring

/-- The grid point for an integer residue agrees on the torus with the
unreduced value divided by the period, including for negative integers. -/
private theorem finEquiv_eq_cast {q : ℕ} [NeZero q] (a : Fin q) :
    ZMod.finEquiv q a = (a.val : ZMod q) := by
  cases q with
  | zero => exact Fin.elim0 a
  | succ n =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt a.isLt]
    rfl

private theorem residueTorus_int {r q : ℕ} (hq : 0 < q) (z : Fin r → ℤ) :
    let : NeZero q := ⟨hq.ne'⟩
    residueTorus (fun i => (ZMod.finEquiv q).symm (z i : ZMod q)) =
      fun i => (((z i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  let : NeZero q := ⟨hq.ne'⟩
  funext i
  let a := (ZMod.finEquiv q).symm (z i : ZMod q)
  have hcast : (a.val : ZMod q) = (z i : ZMod q) := by
    rw [← finEquiv_eq_cast]
    exact (ZMod.finEquiv q).apply_symm_apply _
  have hdiv : (q : ℤ) ∣ z i - (a.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa only [Int.cast_natCast] using hcast
  obtain ⟨t, ht⟩ := hdiv
  have ht' : ((z i : ℝ) - (a.val : ℝ)) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEq : (z i : ℝ) / (q : ℝ) = (a.val : ℝ) / (q : ℝ) + (t : ℝ) := by
    apply (div_eq_iff hq').mpr
    rw [add_mul, div_mul_cancel₀ _ hq']
    linarith [ht']
  change ((((a.val : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) =
    (((z i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  rw [hEq, QuotientAddGroup.mk_add]
  have hz : ((t : ℝ) : UnitAddCircle) = 0 := by
    rw [show (t : ℝ) = t • (1 : ℝ) by simp [zsmul_eq_mul]]
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  rw [hz, add_zero]

open private norm_le_lipschitzNorm q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private quotientPseudoMetric from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private budget_mono_dim budget_mono_depth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup

private theorem scaleFactor_le_Q (A : ℝ) (hA : 2 ≤ A) (R : ℕ) :
    ((4 * R + 4 : ℕ) : ℝ) ≤ Q A (R + 4) := by
  have hR : (R + 1 : ℕ) ≤ 2 ^ (R + 1) := (Nat.lt_two_pow_self).le
  have h : 4 * R + 4 ≤ 2 ^ (R + 4) := by
    calc
      _ = 4 * (R + 1) := by omega
      _ ≤ 4 * 2 ^ (R + 1) := Nat.mul_le_mul_left _ hR
      _ ≤ 2 ^ (R + 1) * 2 ^ 3 := by
        rw [mul_comm 4]
        exact Nat.mul_le_mul_left _ (show 4 ≤ 2 ^ 3 by decide)
      _ = _ := by rw [← pow_add, show R + 1 + 3 = R + 4 by omega]
  have h₁ : ((4 * R + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R + 4) := by exact_mod_cast h
  exact h₁.trans ((pow_le_pow_left₀ (by norm_num) hA _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

set_option maxHeartbeats 1000000 in
/-- Reduction to a controlled lower-degree middle trajectory and two torus
directions with a bounded Lipschitz observable on their product. -/
private theorem reductionToTori (s k r C R : ℕ) (hk : 2 ≤ k) :
    ∃ C' : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ) (m : ℝ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
      (origin : InvFreezeSpec.ZPoint r) (offset : Fin r → ℝ)
      (H : Subgroup N.G) (g ε w γ : AdaptedPolynomial M.toFilteredLieGroup r)
      (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → 0 < n →
      ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      B.subgroupHeightAtMost H (Q A C) →
      (T : Set N.Algebra) = M.lieLayer k → HasVerticalFrequency M η F →
      (∀ Z : T, N.exp (Z : N.Algebra) ∈ H → η Z = 0) →
      B.LipschitzObservable F → B.lipschitzNorm F ≤ Q A C →
      (∀ x, g.eval x = ε.eval x * w.eval x * γ.eval x) →
      (∀ x, w.eval x ∈ H) → RationalPolynomial B A C γ →
      (n : ℝ) / Q A C ≤ m →
      (∀ i, |offset i| ≤ (R : ℝ) * n) →
      SmoothOnSubbox B A C m (InvFreezeSpec.toReal origin + offset) ε →
      ∃ (P : NilpotentLieGroup.{u,v}) (e q : ℕ) (Y : FilteredNilmanifold P (k - 1))
        (E : AdaptedIntegralBasis Y e) (p : AdaptedPolynomial Y.toFilteredLieGroup r),
        letI := quotientPseudoMetric E
        ∃ G : ((Fin r → UnitAddCircle) × Y.Quotient) × (Fin r → UnitAddCircle) → ℂ,
          P.lowerCentral (s + 1) = ⊥ ∧ ControlledCount A C' e ∧
          E.structureConstantsHeightAtMost (Q A C') ∧
          0 < q ∧ (q : ℝ) ≤ Q A C' ∧
          (∀ x, ‖G x‖ ≤ Q A C') ∧ (∀ x y, dist (G x) (G y) ≤ Q A C' * dist x y) ∧
          ∀ z : InvFreezeSpec.ZPoint r, (∀ i, |(z i : ℝ)| ≤ (R : ℝ) * n) →
            F (QuotientGroup.mk (g.eval (InvFreezeSpec.toReal (origin + z)))) =
              G (((fun i => ((((z i : ℝ) / (((4 * R + 4 : ℕ) * n : ℕ) : ℝ)) : ℝ) : UnitAddCircle)),
                  QuotientGroup.mk (p.eval (InvFreezeSpec.toReal z))),
                fun i => ((((origin i + z i : ℤ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) := by
  classical
  obtain ⟨cp, hPeriod⟩ := InvFreeze.period.{u,v} s k r C
  let cP := max C cp
  obtain ⟨cg, hCommon⟩ := commonGrid.{u,v} s k cP
  let cG := max cP cg
  obtain ⟨cm, hMiddle⟩ := realizeCommonMiddle.{u,v} s k
  obtain ⟨cq, hQuot⟩ := quotientTop.{u,v} s k (by omega)
  let cJ := (cG + 4) * (3 * (cm + cq + 3) + 1)
  let cR := max C (R + 4) + 2
  obtain ⟨cs, hRec⟩ := recenterSmooth.{u,v} k r cR R
  let cS := max C cs
  obtain ⟨cv, hVar⟩ := InvFreeze.smoothVariation.{u,v} s k r cS
  obtain ⟨cl, ht, hPatchLip⟩ := patchLipschitz.{u,v} s k
  obtain ⟨cf, hFund⟩ := Grids.fundamentalBox.{u,v} s k
  let cL := max cJ (max cv cG)
  let cH := max (cL + 2) ((cL + 4) * (3 * max cl ht + 1))
  let cOut := cH + 12
  refine ⟨cOut, ?_⟩
  intro N d n m M B A origin offset H g ε w γ T η F hs hA hn hd hB hH hT hVF hKill
    hFL hFnorm hg hw hγ hm hoff hε
  have hCount {c : ℕ} (h : C ≤ c) : ControlledCount A c d :=
    hd.trans (pow_le_pow_right₀ (by linarith) h)
  have hBQ {c : ℕ} (h : C ≤ c) : B.structureConstantsHeightAtMost (Q A c) :=
    fun i j t => height_mono_real (q_mono A hA h) (hB i j t)
  have hQpos (c : ℕ) : 0 < Q A c := Real.exp_pos _
  obtain ⟨q, a, hq, hqp, hPeriod, ⟨D, hD, hDp, hDen⟩, hSize⟩ :=
    hPeriod N d M B A γ hs hA hd hB hγ
  have hcP : C ≤ cP := le_max_left _ _
  have hcG : C ≤ cG := hcP.trans (le_max_left _ _)
  obtain ⟨step, Λ, hstep, hstepA, hΛ, hΛsub⟩ :=
    hCommon N d M B A D hs hA (hCount hcP) (hBQ hcP) hD
      (hDp.trans (q_mono A hA (le_max_right _ _)))
  let K := ⌈Q A cG⌉₊
  have ⟨hK, hBudget⟩ := budget_at_ceiling A hA d cG (hCount hcG)
  have hKQ : Q A C ≤ (K : ℝ) := (q_mono A hA hcG).trans (Nat.le_ceil _)
  have hBK : ChartSpec.RationalBasis B.basis K :=
    fun i j t => height_mono_real hKQ (hB i j t)
  have hHK : B.subgroupHeightAtMost H K := by
    obtain ⟨hh, W, g, b, hW, hBW⟩ := hH
    exact ⟨hh, W, g, b, hW, fun i j => height_mono_real hKQ (hBW i j)⟩
  have hStepK : step ≤ K := by
    exact_mod_cast hstepA.trans ((q_mono A hA (le_max_right _ _)).trans (Nat.le_ceil _))
  obtain ⟨P, Y, e, E, f, L, he, hsP, hLayers, hLat, hL, hExp, hE, hLcoords⟩ :=
    hMiddle B Λ H hs hK hBK hHK hstep hStepK hΛ
  let K₁ := budget d K cm
  have hK₁ : 1 ≤ K₁ := hK.trans (budget_base hK)
  obtain ⟨P', Y', e', E', π, l, J, he', hsP', hπ, hLat', hKer, hLayers', hExp', hJ, hE', hJcoords⟩ :=
    hQuot E hsP hK₁ hE
  let K₂ := budget e K₁ cq
  have hK₁K₂ : K₁ ≤ K₂ := budget_base hK₁
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁K₂
  have hBudget₂ : K₂ ≤ budget d K (cm + cq + 1) :=
    (budget_mono_dim hK₁ he).trans (budget_comp hK)
  have hBudget₃ : budget d K₂ 1 ≤ budget d K (cm + cq + 3) :=
    (budget_mono_height hBudget₂).trans (budget_comp hK)
  have hK₂Q : (K₂ : ℝ) ≤ Q A cJ :=
    (Nat.cast_le.mpr ((budget_base hK₂).trans hBudget₃)).trans (hBudget _)
  have hSection (i j) :
      RationalEntryHeightAtMost (B.basis.repr (L (J (E'.basis i))) j) (Q A cJ) := by
    have h := controlled_linear_combination B.basis hK₂ hK₂ E.basis L.toLinearMap
      (J (E'.basis i)) (hJcoords i)
      (fun i j => height_mono_real (Nat.cast_le.mpr hK₁K₂) (hLcoords i j)) j
    exact height_mono_real ((Nat.cast_le.mpr (le_trans (by
      simpa only [pow_two] using budget_one_bounds hK₂ he) hBudget₃)).trans (hBudget _)) h
  obtain ⟨p, hp⟩ := liftMiddleTrajectory H f L hExp hLayers w hw
  obtain ⟨p', hp'⟩ := projectMiddleTrajectory (by omega) π l hKer hLayers' hExp' p
  obtain ⟨pp, _, hpp⟩ := InvOutside.reverseAdapted P' (k - 1) r Y'.toFilteredLieGroup
    p' 1 0 origin (by decide)
  have hpp' (z : Fin r → ℝ) : pp.eval z = p'.eval (InvFreezeSpec.toReal origin + z) := by
    rw [hpp]
    congr 1
    funext i
    simp [InvOutsideSpec.reversePoint, InvFreezeSpec.toReal, add_comm]
  let U := (4 * R + 4) * n
  have hU : 0 < U := Nat.mul_pos (by omega) hn
  have hUn : n ≤ U := Nat.le_mul_of_pos_left _ (by omega)
  have hcR : C ≤ cR := by dsimp [cR]; omega
  have hUrel : (U : ℝ) / Q A cR ≤ (n : ℝ) / Q A C := by
    have hR := (scaleFactor_le_Q A hA R).trans (q_mono A hA (le_max_right C (R + 4)))
    have hQC := q_mono A hA (le_max_left C (R + 4))
    have hMul : ((4 * R + 4 : ℕ) : ℝ) * Q A C ≤ Q A cR :=
      (mul_le_mul hR hQC (hQpos _).le (hQpos _).le).trans
        (by simpa only [pow_two] using q_pow_le A hA (max C (R + 4)) 2)
    apply (div_le_div_iff₀ (hQpos _) (hQpos _)).mpr
    change ((↑((4 * R + 4) * n) : ℝ) * Q A C ≤ (n : ℝ) * Q A cR)
    push_cast
    rw [mul_right_comm, mul_comm (n : ℝ)]
    push_cast at hMul
    exact mul_le_mul_of_nonneg_right hMul (Nat.cast_nonneg _)
  have hε' : SmoothOnSubbox B A cR m (InvFreezeSpec.toReal origin + offset) ε := by
    obtain ⟨e, hm, he, hh⟩ := hε
    refine ⟨e, hm, ?_, hh⟩
    intro β j
    exact (he β j).trans (div_le_div_of_nonneg_right (q_mono A hA hcR) (by positivity))
  obtain ⟨e, hES, hεeval⟩ := hRec B A origin offset ε hA hU (hUrel.trans hm)
    (fun i => (hoff i).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hUn) (Nat.cast_nonneg _))) hε'
  have hSmooth : SmoothAtScale B A cS U e :=
    ⟨hES.1, fun β j => (hES.2 β j).trans
      (div_le_div_of_nonneg_right (q_mono A hA (le_max_right _ _)) (by positivity))⟩
  let X := {x : Fin r → ℝ // ‖x‖ ≤ 1 / 4}
  let atScale (x : X) : Fin r → ℝ := (U : ℝ) • x.val
  have hAtScale (x : X) : ‖atScale x‖ ≤ (U : ℝ) := by
    dsimp [atScale]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (x.property.trans (by norm_num))
  let α (a₀ : Fin r → Fin q) := a (fun i => ((a₀ i).val : ZMod q))
  let ι : P.G →* N.G := H.subtype.comp f.toMonoidHom
  have hlat (a₀ : Fin r → Fin q) (z : P.G) (hz : z ∈ Y.lattice) :
      (α a₀)⁻¹ * ι z * α a₀ ∈ M.lattice := by
    have hh : f z ∈ Y.lattice.map f.toMonoidHom := ⟨z, hz, rfl⟩
    rw [hLat] at hh
    exact hΛsub (α a₀) (hDen _) _ hh
  have hker (z : P.G) (hz : z ∈ π.ker) : ∃ t : T, ι z = N.exp (t : N.Algebra) ∧ η t = 0 := by
    rw [hKer] at hz
    have hz' : f z ∈ (Y.layer k).map f.toMonoidHom := ⟨z, hz, rfl⟩
    rw [hLayers] at hz'
    have hExpz : ι z = N.exp (L (P.log z)) := by
      rw [← hExp, (Bch.diffeomorphism P).2.1]
      rfl
    have hTz : L (P.log z) ∈ T := by
      change L (P.log z) ∈ (T : Set N.Algebra)
      rw [hT]
      change N.exp (L (P.log z)) ∈ M.layer k
      exact hExpz ▸ hz'
    refine ⟨⟨L (P.log z), hTz⟩, hExpz, hKill _ ?_⟩
    rw [← hExpz]
    exact (f z).property
  have hPatches (a₀ : Fin r → Fin q) (x : X) :
      ∃ F' : Y'.Quotient → ℂ, ∀ z,
        F' (QuotientGroup.mk (π z)) =
          F (QuotientGroup.mk (e.eval (atScale x) * ι z * α a₀)) := by
    exact descendPatch F hs hVF ι π hπ Y.lattice Y'.lattice hLat' (α a₀)
      (e.eval (atScale x)) (hlat a₀) hker
  choose patches hPatches using hPatches
  let : PseudoMetricSpace Y'.Quotient := quotientPseudoMetric E'
  obtain ⟨hSup, hLip⟩ := norm_le_lipschitzNorm B F hFL _ (hFund N d K M B hs hK hBK).2.2
  have hFsup z : ‖F z‖ ≤ Q A C := (hSup z).trans hFnorm
  have hFLip x y : ‖F x - F y‖ ≤ Q A C * B.quotientDistance x y :=
    (hLip x y).trans (mul_le_mul_of_nonneg_right hFnorm (quotientDistance_nonneg B x y))
  have hsup' a₀ x z : ‖patches a₀ x z‖ ≤ Q A C := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨z, rfl⟩ := hπ z
    rw [hPatches]
    exact hFsup _
  have hVar' a₀ x x' (z : Y'.Quotient) :
      dist (patches a₀ x z) (patches a₀ x' z) ≤
        (Q A C * Q A cv) * dist x.1 x'.1 := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨z, rfl⟩ := hπ z
    rw [hPatches, hPatches, dist_eq_norm]
    have hv := (hVar N d U M B A e hs hA (hCount (le_max_left _ _))
      (hBQ (le_max_left _ _)) hSmooth (atScale x) (atScale x') (hAtScale x) (hAtScale x')).2
      (ι z * α a₀)
    have hEq : ‖atScale x - atScale x'‖ / (U : ℝ) = dist x.1 x'.1 := by
      dsimp [atScale]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hU.ne'), dist_eq_norm]
    rw [hEq] at hv
    calc
      _ ≤ Q A C * B.quotientDistance
        (QuotientGroup.mk (e.eval (atScale x) * (ι z * α a₀)))
        (QuotientGroup.mk (e.eval (atScale x') * (ι z * α a₀))) := by
          simpa only [mul_assoc] using hFLip
            (QuotientGroup.mk (e.eval (atScale x) * (ι z * α a₀)))
            (QuotientGroup.mk (e.eval (atScale x') * (ι z * α a₀)))
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hv (hQpos _).le
  let K' := ⌈Q A cL⌉₊
  have hcL : C ≤ cL := hcG.trans ((le_max_right cv cG).trans (le_max_right cJ _))
  have hK' : 1 ≤ K' := (budget_at_ceiling A hA d cL (hCount hcL)).1
  have hK'Q : Q A C ≤ (K' : ℝ) := (q_mono A hA hcL).trans (Nat.le_ceil _)
  let Kpatch := (e' : ℝ) * ((K' : ℝ) ^ 2 *
    ChainMetricSpec.budget d K' cl * ChainMetricSpec.budget d K' ht)
  have hPatch' a₀ x y z : dist (patches a₀ x y) (patches a₀ x z) ≤
      Kpatch * dist y z := by
    rw [dist_eq_norm]
    exact hPatchLip B E' π ι J (L.toLinearMap.comp J) (e.eval (atScale x))
      (α a₀) F (patches a₀ x) hs hπ hK'
      (fun i j t => height_mono_real hK'Q (hB i j t))
      ((hVar N d U M B A e hs hA (hCount (le_max_left _ _))
          (hBQ (le_max_left _ _)) hSmooth (atScale x) (atScale x) (hAtScale x) (hAtScale x)).1.trans
        ((q_mono A hA ((le_max_left cv cG).trans (le_max_right cJ _))).trans (Nat.le_ceil _)))
      (fun i j => height_entry_abs_le
        (height_mono_real ((q_mono A hA (le_max_left _ _)).trans (Nat.le_ceil _)) (hSection i j)))
      (fun z => by rw [hExp', hJ z])
      (fun z => hExp (J z)) (hPatches a₀ x)
      (fun x y => (hFLip x y).trans (mul_le_mul_of_nonneg_right hK'Q
        (quotientDistance_nonneg B x y))) y z
  have hMaxQ {c : ℕ} (h : c ≤ cH) : Q A c ≤ Q A cH := q_mono A hA h
  have hqH : (q : ℝ) ≤ Q A cH :=
    hqp.trans (hMaxQ (by dsimp [cP, cG, cH, cL]; omega))
  have hCH : Q A C ≤ Q A cH := hMaxQ (hcL.trans (by dsimp [cH]; omega))
  have hKv : Q A cv ≤ Q A cH := hMaxQ (by dsimp [cH, cL]; omega)
  have hKH : (K' : ℝ) ≤ Q A cH := by
    have h : (K' : ℝ) ≤ 2 * Q A cL := by
      have h := Nat.ceil_lt_add_one (hQpos cL).le
      linarith [q_one_le A hA cL]
    have htwo : (2 : ℝ) ≤ Q A cL := by
      have hp : 1 ≤ A ^ cL := one_le_pow₀ (by linarith)
      exact (show (2 : ℝ) ≤ A ^ cL + 1 by linarith).trans (Real.add_one_le_exp _)
    have hSq : Q A cL * Q A cL ≤ Q A (cL + 2) := by
      simpa only [pow_two] using q_pow_le A hA cL 2
    exact h.trans ((mul_le_mul_of_nonneg_right htwo (hQpos _).le).trans
      (hSq.trans (hMaxQ (le_max_left _ _))))
  have hBudgetH (c : ℕ) (hc : c ≤ max cl ht) : ChainMetricSpec.budget d K' c ≤ Q A cH := by
    have hb := (budget_at_ceiling A hA d cL (hCount hcL)).2 c
    exact hb.trans (hMaxQ (le_trans (by gcongr) (le_max_right _ _)))
  have he'Q : (e' : ℝ) ≤ Q A cH :=
    ((Nat.cast_le.mpr (he'.trans he)).trans hd).trans
      ((le_add_of_nonneg_right zero_le_one |>.trans (Real.add_one_le_exp _)).trans hCH)
  let L' := (Q A cH) ^ 5
  have hL' : 0 ≤ L' := pow_nonneg (hQpos _).le _
  have hPatchQ : Kpatch ≤ L' := by
    have hQ : 0 ≤ Q A cH := (hQpos _).le
    dsimp [Kpatch, L']
    calc
      _ ≤ Q A cH * (Q A cH ^ 2 * Q A cH * Q A cH) := by
        have hc₁ : 0 ≤ ChainMetricSpec.budget d K' cl := by unfold ChainMetricSpec.budget; positivity
        have hc₂ : 0 ≤ ChainMetricSpec.budget d K' ht := by unfold ChainMetricSpec.budget; positivity
        refine mul_le_mul he'Q ?_ (by positivity) hQ
        refine mul_le_mul ?_ (hBudgetH ht (le_max_right _ _)) hc₂ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hKH _)
          (hBudgetH cl (le_max_left _ _)) hc₁ (by positivity)
      _ = _ := by ring
  have hVarQ : Q A C * Q A cv ≤ L' := by
    apply (mul_le_mul hCH hKv (hQpos _).le (hQpos _).le).trans
    simpa only [pow_two] using pow_le_pow_right₀ (q_one_le A hA _) (show 2 ≤ 5 by decide)
  obtain ⟨G, hG, hGsup, hGLip⟩ := gluing_on_torus_grid hq L' (Q A C) hL' (hQpos _).le
    patches hsup' (fun a₀ x x' y y' => by
      calc
        _ ≤ dist (patches a₀ x y) (patches a₀ x' y) +
            dist (patches a₀ x' y) (patches a₀ x' y') := dist_triangle _ _ _
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add
            ((hVar' a₀ x x' y).trans (mul_le_mul_of_nonneg_right hVarQ dist_nonneg))
            ((hPatch' a₀ x' y y').trans (mul_le_mul_of_nonneg_right hPatchQ dist_nonneg)))
  have hSizeOut : Q A cH ^ 8 ≤ Q A cOut :=
    (q_pow_le A hA cH 8).trans (q_mono A hA (by dsimp [cOut]; omega))
  have hOut' (j : ℕ) (hj : j ≤ 8) : Q A cH ^ j ≤ Q A cOut :=
    (pow_le_pow_right₀ (q_one_le A hA _) hj).trans hSizeOut
  have hOut : Q A cH ≤ Q A cOut := by simpa using hOut' 1 (by decide)
  have htwo : 2 ≤ Q A cH := by
    have hp : 1 ≤ A ^ cH := one_le_pow₀ (by linarith)
    exact (show (2 : ℝ) ≤ A ^ cH + 1 by linarith).trans (Real.add_one_le_exp _)
  refine ⟨P', e', q, Y', E', pp, G, hsP',
    (Nat.cast_le.mpr (he'.trans he)).trans (hCount (hcL.trans (by dsimp [cH, cOut]; omega))),
    (fun i j t => height_mono_real (hK₂Q.trans ((hMaxQ (by dsimp [cH, cL]; omega)).trans hOut))
      (hE' i j t)),
    hq, hqH.trans hOut, ?_, ?_, ?_⟩
  · intro x
    exact (hGsup x).trans ((mul_le_mul htwo hCH (hQpos _).le (hQpos _).le).trans
      (by simpa only [pow_two] using hOut' 2 (by decide)))
  · intro x y
    apply (hGLip x y).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply le_trans _ (hOut' 7 (by decide))
    change 2 * max (2 * (Q A cH) ^ 5) (2 * Q A C * (q : ℝ)) ≤ _
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    apply max_le
    · calc
        _ ≤ Q A cH * (Q A cH * Q A cH ^ 5) :=
          mul_le_mul htwo (mul_le_mul_of_nonneg_right htwo hL') (by positivity) (hQpos _).le
        _ = _ := by ring
    · calc
        _ ≤ Q A cH * (Q A cH * Q A cH * Q A cH) :=
          mul_le_mul htwo (mul_le_mul (mul_le_mul htwo hCH (hQpos _).le (hQpos _).le)
            hqH (Nat.cast_nonneg _) (by positivity))
            (mul_nonneg (mul_nonneg (by norm_num) (hQpos _).le) (Nat.cast_nonneg _)) (hQpos _).le
        _ = (Q A cH) ^ 4 := by ring
        _ ≤ _ := pow_le_pow_right₀ (q_one_le A hA _) (by decide)
  · intro z hz
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
    let x : X := ⟨fun i => (z i : ℝ) / (U : ℝ), by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hUpos, div_le_iff₀ hUpos]
      apply (hz i).trans
      dsimp [U]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hscale : atScale x = InvFreezeSpec.toReal z := by
      funext i
      change (U : ℝ) * ((z i : ℝ) / (U : ℝ)) = (z i : ℝ)
      field_simp
    let : NeZero q := ⟨hq.ne'⟩
    let b (i : Fin r) := (ZMod.finEquiv q).symm ((origin + z) i : ZMod q)
    have hα : α b = a (InvFreezeSpec.residue q (origin + z)) := by
      apply congrArg a
      funext i
      rw [← finEquiv_eq_cast]
      exact (ZMod.finEquiv q).apply_symm_apply _
    have hres : residueTorus b = (fun i =>
        ((((origin i + z i : ℤ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) := by
      convert residueTorus_int hq (origin + z) using 1
    rw [← hres]
    change F (QuotientGroup.mk (g.eval (InvFreezeSpec.toReal (origin + z)))) =
      G ((fun i => (x.val i : UnitAddCircle), QuotientGroup.mk (pp.eval (InvFreezeSpec.toReal z))),
        residueTorus b)
    have hi (x : Fin r → ℝ) : ι (p.eval x) = w.eval x := hp x
    rw [hG, hpp', hp', hPatches, hscale, hεeval, hi, hα]
    have hre : InvFreezeSpec.toReal (origin + z) =
        InvFreezeSpec.toReal origin + InvFreezeSpec.toReal z := by
      funext i
      simp [InvFreezeSpec.toReal]
    rw [← hre, add_comm (InvFreezeSpec.toReal z), ← hre, hg]
    have hr := hPeriod (origin + z)
    have hh := congrArg (fun t : M.Quotient =>
      (ε.eval (InvFreezeSpec.toReal (origin + z)) * w.eval (InvFreezeSpec.toReal (origin + z))) • t) hr
    exact congrArg F (by simpa only [MulAction.Quotient.smul_mk, smul_eq_mul] using hh)

open private mk_lipschitzNorm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

/-- The abelian algebra used for the smooth and residue tori. -/
private abbrev TorusAlgebra (m : ℕ) := Fin m → ℝ

private instance (m : ℕ) : InvBCHSpec.RealLieBracket (TorusAlgebra m) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add _).symm
  lie_add _ _ _ := (zero_add _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add _).symm
  lie_smul _ _ _ := (smul_zero _).symm

private theorem unit_coordinate_height {n : ℕ} {A : ℝ} (hA : 1 ≤ A)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Module.Basis (Fin n) ℝ E)
    (i j : Fin n) : RationalEntryHeightAtMost (b.repr (b i) j) A := by
  classical
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split
  · exact ⟨1, by norm_num, by simpa [LocalUniformity.rationalHeight] using hA⟩
  · exact ⟨0, by norm_num, by simpa [LocalUniformity.rationalHeight] using hA⟩

/-- A subspace spanned by a subset of a rational reference basis has an
independent family of coordinate vectors of height at most one. -/
private theorem rationalSpanOfBasisSubset {n : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Module.Basis (Fin n) ℝ E)
    (S : Set (Fin n)) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (m : ℕ) (a : Fin m → E), LinearIndependent ℝ a ∧
      Submodule.span ℝ (Set.range a) = Submodule.span ℝ (b '' S) ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) A := by
  classical
  let e := (Fintype.equivFin S).symm
  let a (i : Fin (Fintype.card S)) := b (e i).val
  refine ⟨_, a, b.linearIndependent.comp _ (Subtype.val_injective.comp e.injective), ?_,
    fun i j => unit_coordinate_height hA b (e i).val j⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(e i).val, (e i).property, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    exact ⟨i, congrArg (fun t : S => b t.val) hi⟩

set_option maxHeartbeats 600000 in
/-- Realize the product with an abelian vector space in BCH coordinates.
The output lattice projects into the middle lattice and has integer
coordinates in the abelian factor. -/
private theorem augmentWithTorus (s k m C : ℕ) (hk : 0 < k) :
    ∃ C' : ℕ, ∀ (R : NilpotentLieGroup.{u,v}) (d : ℕ)
      (Z : FilteredNilmanifold R k) (B : AdaptedIntegralBasis Z d) (A : ℝ),
      2 ≤ A → R.lowerCentral (s + 1) = ⊥ →
      ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      ∃ (P : NilpotentLieGroup.{u,u}) (Y : FilteredNilmanifold P k)
        (D : AdaptedIntegralBasis Y (m + d))
        (a : (TorusAlgebra m × R.Algebra) ≃ₗ[ℝ] P.Algebra)
        (pr : P.G →* R.G) (tor : P.G →* Multiplicative (TorusAlgebra m)),
        ControlledCount A C' (m + d) ∧
        D.structureConstantsHeightAtMost (Q A C') ∧
        (∀ i x, a x ∈ Y.lieLayer i ↔ x.2 ∈ Z.lieLayer i ∧ (1 < i → x.1 = 0)) ∧
        (∀ x, pr (P.exp (a x)) = R.exp x.2) ∧
        (∀ x, tor (P.exp (a x)) = Multiplicative.ofAdd x.1) ∧
        (∀ g ∈ Y.lattice, pr g ∈ Z.lattice) ∧
        (∀ g ∈ Y.lattice, ∀ i : Fin m, ∃ z : ℤ, (tor g).toAdd i = z) ∧
        (∀ i j, |(a.symm (D.basis i)).1 j| ≤ Q A C') ∧
        ∀ i j, |B.basis.repr (a.symm (D.basis i)).2 j| ≤ Q A C' := by
  classical
  let c := max C m + 1
  obtain ⟨c', hGrid⟩ := InvGrid.latticeOfLieAlgebra.{u,u,v} (s + 1) k c
  refine ⟨max c c', ?_⟩
  intro R d Z B A hA hs hd hb
  let V := TorusAlgebra m
  let E := V × R.Algebra
  let : NormedAddCommGroup R.Algebra := R.modelNorm
  let : NormedSpace ℝ R.Algebra := R.modelScalar
  let : NormedAddCommGroup E := by dsimp [E, V]; infer_instance
  let : NormedSpace ℝ E := by dsimp [E, V]; infer_instance
  let : InvBCHSpec.RealLieBracket E :=
    { bracket := fun x y => (0, ⁅x.2, y.2⁆)
      add_lie := fun x y z => Prod.ext (Eq.symm (zero_add (0 : V))) (add_lie x.2 y.2 z.2)
      lie_add := fun x y z => Prod.ext (Eq.symm (zero_add (0 : V))) (lie_add x.2 y.2 z.2)
      lie_self := fun x => Prod.ext rfl (lie_self x.2)
      leibniz_lie := fun x y z => Prod.ext (Eq.symm (zero_add (0 : V))) (leibniz_lie x.2 y.2 z.2)
      lie_smul := fun t x y => Prod.ext (Eq.symm (smul_zero t : t • (0 : V) = 0)) (lie_smul t x.2 y.2) }
  have hbr (x y : E) : ⁅x, y⁆ = (0, ⁅x.2, y.2⁆) := rfl
  let f : E →ₗ⁅ℝ⁆ R.Algebra :=
    { LinearMap.snd ℝ V R.Algebra with map_lie' := fun {_ _} => rfl }
  let j : E →ₗ⁅ℝ⁆ V :=
    { LinearMap.fst ℝ V R.Algebra with map_lie' := fun {_ _} => rfl }
  let std : Module.Basis (Fin m) ℝ V := Pi.basisFun ℝ (Fin m)
  let eqv : Fin m ⊕ Fin d ≃ Fin (m + d) := finSumFinEquiv
  let b : Module.Basis (Fin (m + d)) ℝ E := (std.prod B.basis).reindex eqv
  let finE : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hbL (i : Fin m) : b (eqv (Sum.inl i)) = (std i, 0) := by
    change (std.prod B.basis).reindex eqv (eqv (Sum.inl i)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply]
    rfl
  have hbR (i : Fin d) : b (eqv (Sum.inr i)) = (0, B.basis i) := by
    change (std.prod B.basis).reindex eqv (eqv (Sum.inr i)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply]
    rfl
  have hrepL (x : E) (i : Fin m) : b.repr x (eqv (Sum.inl i)) = x.1 i := by
    change ((std.prod B.basis).reindex eqv).repr x (eqv (Sum.inl i)) = _
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl]
    exact Pi.basisFun_repr ℝ (Fin m) x.1 i
  have hrepR (x : E) (i : Fin d) : b.repr x (eqv (Sum.inr i)) = B.basis.repr x.2 i := by
    change ((std.prod B.basis).reindex eqv).repr x (eqv (Sum.inr i)) = _
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr]
  have hsR : LieModule.lowerCentralSeries ℝ R.Algebra R.Algebra (s + 1) = ⊥ := by
    apply eq_bot_iff.mpr
    have h := LieModule.antitone_lowerCentralSeries ℝ R.Algebra R.Algebra (show s ≤ s + 1 by omega)
    exact h.trans (le_of_eq (by simpa [NilpotentLieGroup.lowerCentral] using hs))
  have hsV : LieModule.lowerCentralSeries ℝ V V 1 = ⊥ :=
    (LieModule.trivial_iff_lower_central_eq_bot (R := ℝ) (L := V) (M := V)).mp ⟨fun _ _ => rfl⟩
  have hsE : LieModule.lowerCentralSeries ℝ E E (s + 1) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h₁ : x.1 ∈ LieModule.lowerCentralSeries ℝ V V (s + 1) := by
      rw [← LieIdeal.lowerCentralSeries_map_eq (f := j) _ (fun z => ⟨(z, 0), rfl⟩)]
      exact LieIdeal.mem_map (f := j) hx
    have h₂ : x.2 ∈ LieModule.lowerCentralSeries ℝ R.Algebra R.Algebra (s + 1) := by
      rw [← LieIdeal.lowerCentralSeries_map_eq (f := f) _ (fun z => ⟨(0, z), rfl⟩)]
      exact LieIdeal.mem_map (f := f) hx
    rw [hsR] at h₂
    have hv := LieModule.antitone_lowerCentralSeries ℝ V V (show 1 ≤ s + 1 by omega) h₁
    rw [hsV] at hv
    have hv' : x.1 = 0 := (LieSubmodule.mem_bot _).mp hv
    have h₂' : x.2 = 0 := (LieSubmodule.mem_bot _).mp h₂
    exact (LieSubmodule.mem_bot _).mpr (Prod.ext hv' h₂')
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration R k Z.toFilteredLieGroup
  let S (i : ℕ) := (L.layer i).comap f ⊓
    ((if 1 < i then ⊥ else ⊤) : LieSubalgebra ℝ V).comap j
  have hS (i : ℕ) (x : E) : x ∈ S i ↔ x.2 ∈ L.layer i ∧ (1 < i → x.1 = 0) := by
    change (x.2 ∈ L.layer i ∧ x.1 ∈ ((if 1 < i then ⊥ else ⊤) : LieSubalgebra ℝ V)) ↔ _
    by_cases hi : 1 < i <;> simp [hi]
  have hS₀ : S 0 = ⊤ := by ext x; simp [hS, L.layer_zero, LieSubalgebra.mem_top]
  have hS₁ : S 1 = ⊤ := by ext x; simp [hS, L.layer_one, LieSubalgebra.mem_top]
  have hSdec : Antitone S := fun i j hij x hx => (hS i x).mpr
    ⟨L.decreasing hij ((hS j x).mp hx).1, fun hi => ((hS j x).mp hx).2 (hi.trans_le hij)⟩
  have hSTriv (i : ℕ) (hi : k < i) : S i = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨h₂, h₁⟩ := (hS i x).mp hx
    rw [L.trivial i hi] at h₂
    exact (LieSubalgebra.mem_bot _).mpr
      (Prod.ext (h₁ (by omega)) ((LieSubalgebra.mem_bot _).mp h₂))
  have hSbr (i j : ℕ) ⦃x y : E⦄ (hx : x ∈ S i) (hy : y ∈ S j) : ⁅x,y⁆ ∈ S (i+j) :=
    (hS _ _).mpr ⟨L.bracket_mem i j ((hS i x).mp hx).1 ((hS j y).mp hy).1, fun _ => rfl⟩
  have hcC : C ≤ c := by dsimp [c]; omega
  have hd' : ControlledCount A c d := hd.trans (pow_le_pow_right₀ (by linarith) hcC)
  have hCount : ControlledCount A c (m + d) := by
    change ((m + d : ℕ) : ℝ) ≤ A ^ c
    push_cast
    have hm : (m : ℝ) ≤ A ^ m :=
      (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le : (m : ℝ) ≤ (2 : ℝ)^m).trans
        (pow_le_pow_left₀ (by norm_num) hA _)
    rw [show c = max C m + 1 from rfl, pow_succ]
    calc
      _ ≤ A ^ max C m + A ^ max C m := add_le_add
        (hm.trans (pow_le_pow_right₀ (by linarith) (le_max_right _ _)))
        (hd.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _)))
      _ ≤ _ := by nlinarith [pow_nonneg (by linarith : 0 ≤ A) (max C m)]
  have hb' : B.structureConstantsHeightAtMost (Q A c) :=
    fun i j l => height_mono_real (q_mono A hA hcC) (hb i j l)
  have hBbr : ∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A c) := by
    intro i j l
    obtain ⟨i, rfl⟩ := eqv.surjective i
    obtain ⟨j, rfl⟩ := eqv.surjective j
    obtain ⟨l, rfl⟩ := eqv.surjective l
    have hz : RationalEntryHeightAtMost 0 (Q A c) :=
      ⟨0, by norm_num, by simpa [LocalUniformity.rationalHeight] using q_one_le A hA c⟩
    cases i <;> cases j <;> cases l <;>
      simp only [hbL, hbR, hbr, hrepL, hrepR, zero_lie, lie_zero, map_zero, Finsupp.zero_apply] <;>
      first | exact hz | exact hb' _ _ _
  have hSrat (i : ℕ) (_ : i ≤ k) :
      ∃ (n : ℕ) (a : Fin n → E),
        LinearIndependent ℝ a ∧ Submodule.span ℝ (Set.range a) = (S i).toSubmodule ∧
        ∀ j l, RationalEntryHeightAtMost (b.repr (a j) l) (Q A c) := by
    by_cases hi : i ≤ 1
    · have hh : S i = ⊤ := by interval_cases i <;> assumption
      exact ⟨m + d, b, b.linearIndependent, by rw [hh, LieSubalgebra.top_toSubmodule, b.span_eq],
        fun j l => unit_coordinate_height (q_one_le A hA c) b j l⟩
    · obtain ⟨t, _, htail⟩ := B.adapted_tail i
      let I : Set (Fin d) := {j | t ≤ (j : ℕ)}
      let K : Set (Fin (m + d)) := (fun j : Fin d => eqv (Sum.inr j)) '' I
      obtain ⟨n, a, ha, hspan, hcoords⟩ :=
        rationalSpanOfBasisSubset b K (Q A c) (q_one_le A hA c)
      refine ⟨n, a, ha, hspan.trans ?_, hcoords⟩
      let l : R.Algebra →ₗ[ℝ] E := LinearMap.inr ℝ V R.Algebra
      have himg : b '' K = l '' (B.basis '' I) := by
        rw [Set.image_image, Set.image_image]
        apply Set.image_congr
        intro j _
        exact hbR j
      rw [himg, ← Submodule.map_span]
      ext x
      change (∃ y ∈ Submodule.span ℝ (B.basis '' I), l y = x) ↔ x ∈ S i
      rw [hS]
      have he (y : R.Algebra) :
          y ∈ Submodule.span ℝ (B.basis '' I) ↔ y ∈ L.layer i := by
        change y ∈ (basisTail (fun j => B.basis j) t : Set R.Algebra) ↔ y ∈ L.layer i
        rw [← htail]
        exact Iff.of_eq (congrArg (fun s : Set R.Algebra => y ∈ s) (hL i).1.symm)
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(he y).mp hy, fun _ => rfl⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨x.2, (he _).mpr hx, Prod.ext (hx' (by omega)).symm rfl⟩
  have hmZ (i j₀) : RationalEntryHeightAtMost (B.basis.repr (f (b i)) j₀) (Q A c) := by
    obtain ⟨i, rfl⟩ := eqv.surjective i
    cases i with
    | inl i =>
      change RationalEntryHeightAtMost (B.basis.repr ((b (eqv (Sum.inl i))).2) j₀) _
      rw [hbL]
      exact ⟨0, by simp, by simpa [LocalUniformity.rationalHeight] using q_one_le A hA c⟩
    | inr i =>
      change RationalEntryHeightAtMost (B.basis.repr ((b (eqv (Sum.inr i))).2) j₀) _
      rw [hbR]
      exact unit_coordinate_height (q_one_le A hA c) B.basis i j₀
  have hsR' : R.lowerCentral (s + 1 + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hsR
  obtain ⟨P, φ, a, q, Y, D, hMul, hExp, hq, _, hGridY, hLayer, hD,
    ha₁, _, hTarget⟩ :=
    @hGrid A hA E _ _ finE _ _ _ b S (fun _ : Fin 1 => R) (fun _ => d) (fun _ => Z) (fun _ => B)
      (fun _ => f) hsE hS₀ hS₁ hSdec hSTriv hSbr hCount
      (by simpa [ControlledCount, power] using one_le_pow₀ (by linarith : 1 ≤ A) (n := c))
      hBbr hSrat (fun _ => ⟨hsR', hd', hb', hmZ⟩)
  have hφ₀ : φ 0 = 1 := by
    have hz : a (0 : E) = 0 := a.toLinearEquiv.map_zero
    rw [← hExp, hz, (ExpDerivative.exponential P).1.1]
  have hlawR := BchPolynomial.naturality (s + 1) (s + 1) hsE hsR f
  have hLawV := BchPolynomial.naturality (s + 1) 1 hsE hsV j
  have hφmul (x y : P.G) :
      φ.symm (x * y) = BchPolynomialSpec.lawValue (s + 1) (φ.symm x) (φ.symm y) := by
    apply φ.injective
    rw [Equiv.apply_symm_apply]
    exact ((hMul (φ.symm x) (φ.symm y)).trans
      (congrArg₂ (· * ·) (φ.apply_symm_apply x) (φ.apply_symm_apply y))).symm
  let pr : P.G →* R.G :=
    { toFun := fun z => R.exp (f (φ.symm z))
      map_one' := by rw [← hφ₀, Equiv.symm_apply_apply, map_zero, (ExpDerivative.exponential R).1.1]
      map_mul' := fun x y => by rw [hφmul, hlawR, BchPolynomial.exponential R (s + 1) hsR'] }
  let tor : P.G →* Multiplicative V :=
    { toFun := fun z => Multiplicative.ofAdd (j (φ.symm z))
      map_one' := by rw [← hφ₀, Equiv.symm_apply_apply, map_zero]; rfl
      map_mul' := fun x y => by rw [hφmul, hLawV, law_one]; rfl }
  refine ⟨P, Y, D, a.toLinearEquiv, pr, tor,
    hCount.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _)),
    (fun i j l => height_mono_real (q_mono A hA (le_max_right _ _)) (hD i j l)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    refine (hLayer i x).trans ((hS i x).trans ?_)
    change (x.2 ∈ (L.layer i : Set R.Algebra) ∧ _) ↔ _
    rw [(hL i).1]
  · intro x
    change R.exp (f (φ.symm (P.exp (a x)))) = R.exp x.2
    rw [hExp, Equiv.symm_apply_apply]
    rfl
  · intro x
    change Multiplicative.ofAdd (j (φ.symm (P.exp (a x)))) = Multiplicative.ofAdd x.1
    rw [hExp, Equiv.symm_apply_apply]
    rfl
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hGridY ▸ (show z ∈ (Y.lattice : Set P.G) from hz)
    change R.exp (f (φ.symm (φ (b.equivFun.symm y)))) ∈ Z.lattice
    rw [Equiv.symm_apply_apply]
    exact hTarget 0 y hy
  · intro z hz i
    obtain ⟨y, ⟨w, rfl⟩, rfl⟩ := hGridY ▸ (show z ∈ (Y.lattice : Set P.G) from hz)
    refine ⟨(q : ℤ) * w (eqv (Sum.inl i)), ?_⟩
    change (j (φ.symm (φ (b.equivFun.symm (fun j => (q : ℝ) * (w j : ℝ)))))) i = _
    rw [Equiv.symm_apply_apply]
    change (b.equivFun.symm (fun j => (q : ℝ) * (w j : ℝ))).1 i = _
    have hh := congrFun (b.equivFun.apply_symm_apply (fun j => (q : ℝ) * (w j : ℝ))) (eqv (Sum.inl i))
    change b.repr (b.equivFun.symm _) (eqv (Sum.inl i)) = _ at hh
    rw [hrepL] at hh
    simpa using hh
  · intro i j₀
    have h := height_entry_abs_le (ha₁ i (eqv (Sum.inl j₀)))
    calc
      _ = |b.repr (a.symm (D.basis i)) (eqv (Sum.inl j₀))| :=
        congrArg abs (hrepL (a.symm (D.basis i)) j₀).symm
      _ ≤ _ := h.trans (q_mono A hA (le_max_right _ _))
  · intro i j₀
    have h := height_entry_abs_le (ha₁ i (eqv (Sum.inr j₀)))
    calc
      _ = |b.repr (a.symm (D.basis i)) (eqv (Sum.inr j₀))| :=
        congrArg abs (hrepR (a.symm (D.basis i)) j₀).symm
      _ ≤ _ := h.trans (q_mono A hA (le_max_right _ _))

private theorem attachAffineTrajectory
    {R : NilpotentLieGroup.{u,v}} {P : NilpotentLieGroup.{w,x}} {k r : ℕ}
    {Z : FilteredNilmanifold R k} {Y : FilteredNilmanifold P k}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hk : 0 < k) (a : (V × R.Algebra) ≃ₗ[ℝ] P.Algebra)
    (hLayer : ∀ i z, a z ∈ Y.lieLayer i ↔ z.2 ∈ Z.lieLayer i ∧ (1 < i → z.1 = 0))
    (p : AdaptedPolynomial Z.toFilteredLieGroup r) (v : V) (B : (Fin r → ℝ) →ₗ[ℝ] V) :
    ∃ p' : AdaptedPolynomial Y.toFilteredLieGroup r,
      ∀ x, p'.eval x = P.exp (a (v + B x, p.logPolynomial x)) := by
  classical
  let β₀ : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
  let β₁ (i : Fin r) : MultiIndex r k := ⟨Pi.single i 1, by
    have h : totalDegree (Pi.single i (1 : ℕ)) = 1 := by
      rw [totalDegree, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [h]
    omega⟩
  have hβ₁ (i : Fin r) : totalDegree (β₁ i).val = 1 := by
    rw [totalDegree, Finset.sum_eq_single i]
    · simp [β₁]
    · intro j _ hj
      simp [β₁, Pi.single_eq_of_ne hj]
    · simp
  have hβ₀ : totalDegree β₀.val = 0 := by simp [β₀, totalDegree]
  let t (β : MultiIndex r k) : V :=
    (if β = β₀ then v else 0) + ∑ i : Fin r, if β = β₁ i then B (Pi.single i 1) else 0
  let p' : AdaptedPolynomial Y.toFilteredLieGroup r :=
    ⟨fun β => a (t β, p.coefficient β), fun β => (hLayer _ _).mpr
      ⟨p.mem_layer β, fun h => by
        have hn₀ : β ≠ β₀ := fun he => by rw [he, hβ₀] at h; omega
        have hn₁ (i : Fin r) : β ≠ β₁ i := fun he => by rw [he, hβ₁] at h; omega
        simp [t, hn₀, hn₁]⟩⟩
  refine ⟨p', fun x => ?_⟩
  have hm₀ : monomial β₀.val x = 1 := by simp [monomial, β₀]
  have hm₁ (i : Fin r) : monomial (β₁ i).val x = x i := by
    rw [monomial, Finset.prod_eq_single i]
    · simp [β₁]
    · intro j _ hj
      simp [β₁, Pi.single_eq_of_ne hj]
    · simp
  have hsum : (∑ β : MultiIndex r k, monomial β.val x • t β) = v + B x := by
    simp only [t, smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single β₀]
      · simp [hm₀]
      · intro β _ hβ
        simp [hβ]
      · simp
    · simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      have he (i : Fin r) :
          (∑ β : MultiIndex r k, monomial β.val x •
            (if β = β₁ i then B (Pi.single i 1) else 0)) = x i • B (Pi.single i 1) := by
        rw [Finset.sum_eq_single (β₁ i)]
        · simp [hm₁]
        · intro β _ hβ
          simp [hβ]
        · simp
      simp_rw [he, ← map_smul, ← map_sum]
      congr 1
      funext j
      simp [Pi.single_apply]
  change P.exp (p'.logPolynomial x) = _
  congr 1
  rw [AdaptedPolynomial.logPolynomial]
  simp only [p', ← map_smul, ← map_sum]
  apply congrArg a
  apply Prod.ext
  · simpa only [Prod.fst_sum, Prod.smul_fst] using hsum
  · simp [AdaptedPolynomial.logPolynomial, Prod.snd_sum]

/-- A torus coordinate is unchanged when an integer is added to its lift. -/
private theorem int_unitCircle (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  rw [show (z : ℝ) = z • (1 : ℝ) by simp [zsmul_eq_mul]]
  rw [AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

set_option maxHeartbeats 600000 in
/-- Pull a product observable back to one filtered nilmanifold. It is
enough for the lattice to project to periods of each factor. -/
private theorem transferTorusObservable (s k r : ℕ) :
    ∃ c : ℕ, ∀ {R : NilpotentLieGroup.{u,v}} {P : NilpotentLieGroup.{u,u}} {d e K : ℕ}
      {Z : FilteredNilmanifold R k} {Y : FilteredNilmanifold P k}
      (B : AdaptedIntegralBasis Z d) (D : AdaptedIntegralBasis Y e)
      (a : ((Fin (r + r) → ℝ) × R.Algebra) ≃ₗ[ℝ] P.Algebra)
      (pr : P.G →* R.G) (tor : P.G →* Multiplicative (Fin (r + r) → ℝ)),
      letI := quotientPseudoMetric B
      ∀ G : ((Fin r → UnitAddCircle) × Z.Quotient) × (Fin r → UnitAddCircle) → ℂ,
      R.lowerCentral (s + 1) = ⊥ → 1 ≤ K →
      ChartSpec.RationalBasis B.basis K →
      (∀ g ∈ Y.lattice, pr g ∈ Z.lattice) →
      (∀ g ∈ Y.lattice, ∀ i, ∃ z : ℤ, (tor g).toAdd i = z) →
      (∀ x, pr (P.exp (a x)) = R.exp x.2) →
      (∀ x, tor (P.exp (a x)) = Multiplicative.ofAdd x.1) →
      (∀ i j, |(a.symm (D.basis i)).1 j| ≤ (K : ℝ)) →
      (∀ i j, |B.basis.repr (a.symm (D.basis i)).2 j| ≤ (K : ℝ)) →
      (∀ x, ‖G x‖ ≤ (K : ℝ)) →
      (∀ x y, dist (G x) (G y) ≤ (K : ℝ) * dist x y) →
      ∃ F' : Y.Quotient → ℂ,
        (∀ x : P.G, F' (QuotientGroup.mk x) =
          G (((fun i => ((tor x).toAdd (Fin.castAdd r i) : UnitAddCircle)),
                QuotientGroup.mk (pr x)),
            fun i => ((tor x).toAdd (Fin.natAdd r i) : UnitAddCircle))) ∧
        D.LipschitzObservable F' ∧
        D.lipschitzNorm F' ≤ (K : ℝ) + (e : ℝ) * ((K : ℝ) ^ 2 * ChainMetricSpec.budget d K c) := by
  classical
  obtain ⟨c, hStep⟩ := ChainMetric.singleStep.{u,v} s k
  refine ⟨c, ?_⟩
  intro R P d e K Z Y B D a pr tor G hs hK hBK hprlat htorlat hprexp htorexp htor hpr hGsup hGLip
  let : PseudoMetricSpace Z.Quotient := quotientPseudoMetric B
  let g (x : P.G) : ((Fin r → UnitAddCircle) × Z.Quotient) × (Fin r → UnitAddCircle) :=
    ((fun i => ((tor x).toAdd (Fin.castAdd r i) : UnitAddCircle), QuotientGroup.mk (pr x)),
      fun i => ((tor x).toAdd (Fin.natAdd r i) : UnitAddCircle))
  have hinv (x z : P.G) (hz : z ∈ Y.lattice) : g (x * z) = g x := by
    have ht (i : Fin (r + r)) : ((tor (x * z)).toAdd i : UnitAddCircle) =
        ((tor x).toAdd i : UnitAddCircle) := by
      obtain ⟨t, ht⟩ := htorlat z hz i
      rw [map_mul]
      change ((((tor x).toAdd i + (tor z).toAdd i) : ℝ) : UnitAddCircle) = _
      rw [QuotientAddGroup.mk_add, ht, int_unitCircle, add_zero]
    refine Prod.ext (Prod.ext (funext fun i => ht _) ?_) (funext fun i => ht _)
    change (QuotientGroup.mk (pr (x * z)) : Z.Quotient) = QuotientGroup.mk (pr x)
    symm
    apply QuotientGroup.eq.mpr
    simpa only [map_mul, ← mul_assoc, inv_mul_cancel, one_mul] using hprlat z hz
  let F' : Y.Quotient → ℂ := Quotient.lift (fun x => G (g x)) (fun x y hxy => by
    have hz := QuotientGroup.eq.mp (Quotient.sound hxy)
    have h := hinv x (x⁻¹ * y) hz
    rw [mul_inv_cancel_left] at h
    exact congrArg G h.symm)
  have hF' (x : P.G) : F' (QuotientGroup.mk x) = G (g x) := rfl
  have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let H := ChainMetricSpec.budget d K c
  have hH : 1 ≤ H := by
    unfold H ChainMetricSpec.budget
    exact_mod_cast (show 1 ≤ budget d K c from hK.trans (budget_base hK))
  refine ⟨F', hF', ?_⟩
  apply mk_lipschitzNorm_le D F' (K : ℝ) (e * ((K : ℝ)^2 * H))
  · positivity
  · intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact hGsup (g x)
  · apply InvMulti.observableLipschitzFromRadial D F' (1 / (2 * (K : ℝ)))
      ((K : ℝ)^2 * H) (by positivity) (by positivity)
    intro i t ht x
    let w := a.symm (D.basis i)
    let y := P.exp (t • D.basis i)
    have hyt : tor y = Multiplicative.ofAdd (t • w.1) := by
      change tor (P.exp (t • D.basis i)) = _
      have h := htorexp (t • w)
      rw [map_smul, a.apply_symm_apply] at h
      exact h
    have hyp : pr y = R.exp (t • w.2) := by
      change pr (P.exp (t • D.basis i)) = _
      have h := hprexp (t • w)
      rw [map_smul, a.apply_symm_apply] at h
      exact h
    have hsml : (K : ℝ) * |t| ≤ 1 / 2 := by
      apply (mul_le_mul_of_nonneg_left ht hKp.le).trans_eq
      field_simp
    have htc (j : Fin (r + r)) :
        dist ((tor (y * x)).toAdd j : UnitAddCircle) ((tor x).toAdd j : UnitAddCircle) ≤
          (K : ℝ) * |t| := by
      rw [map_mul, hyt]
      change dist ((t * w.1 j + (tor x).toAdd j : ℝ) : UnitAddCircle)
        ((tor x).toAdd j : UnitAddCircle) ≤ _
      rw [circle_dist_of_small_difference]
      · rw [add_sub_cancel_right, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (htor i j) (abs_nonneg _)
      · rw [add_sub_cancel_right, abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_right (htor i j) (abs_nonneg _)).trans hsml
    have hpc : B.quotientDistance (QuotientGroup.mk (pr (y * x)))
        (QuotientGroup.mk (pr x)) ≤ H * ((K : ℝ) * |t|) := by
      let u := R.exp (t • w.2)
      have hu : ‖ChartSpec.logCoords B.basis u‖ ≤ (K : ℝ) * |t| := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro j
        change |B.basis.repr (R.log (R.exp (t • w.2))) j| ≤ _
        rw [(Bch.diffeomorphism R).1]
        change |B.basis.coord j (t • w.2)| ≤ _
        rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpr i j) (abs_nonneg _)
      have hstep := (chainDistance_le_stepCost B 1 u).trans
        (hStep R d K Z B hs hK hBK u (hu.trans (hsml.trans (by norm_num))))
      rw [map_mul, hyp]
      refine (quotientDistance_le B _ _).trans ?_
      change B.chainDistance (u * pr x) (pr x) ≤ _
      have hh := (ChainMetric.groupMetric.{u,v} R k d Z B).1 u 1 (pr x)
      rw [one_mul, chainDistance_comm B u 1] at hh
      rw [hh]
      exact hstep.trans (mul_le_mul_of_nonneg_left hu (by linarith))
    have hd : dist (g (y * x)) (g x) ≤ H * ((K : ℝ) * |t|) := by
      change max (max (dist (g (y * x)).1.1 (g x).1.1)
        (B.quotientDistance (QuotientGroup.mk (pr (y * x))) (QuotientGroup.mk (pr x))))
        (dist (g (y * x)).2 (g x).2) ≤ _
      apply max_le
      · apply max_le _ hpc
        apply (dist_pi_le_iff (by positivity)).mpr
        exact fun j => (htc _).trans (le_mul_of_one_le_left (by positivity) hH)
      · apply (dist_pi_le_iff (by positivity)).mpr
        exact fun j => (htc _).trans (le_mul_of_one_le_left (by positivity) hH)
    rw [hF', hF', ← dist_eq_norm]
    change dist (G (g (y * x))) (G (g x)) ≤ ((K : ℝ)^2 * H) * |t|
    exact (hGLip (g (y * x)) (g x)).trans
      ((mul_le_mul_of_nonneg_left hd hKp.le).trans_eq (by ring))

set_option maxHeartbeats 900000 in
/-- An exact lower-degree test on each translated integer box. -/
theorem lower : lowerStatement.{u,v} := by
  classical
  intro s k r C R hk
  obtain ⟨c₀, hReduce⟩ := reductionToTori.{u,v} s k r C R hk
  obtain ⟨c₁, hAugment⟩ := augmentWithTorus.{u,v} s (k - 1) (r + r) c₀ (by omega)
  obtain ⟨c₂, hTransfer⟩ := transferTorusObservable.{u,v} s (k - 1) r
  let c := max c₀ c₁
  let c' := max (c + 2) ((c + 4) * (3 * c₂ + 1))
  refine ⟨c' + 6, ?_⟩
  intro N d n m M B A origin offset H g ε w γ T η F hs hA hn hd hB hH hT hV hKill
    hF hNorm hg hw hγ hm hOffset hSmooth
  obtain ⟨P, e, q, Z, E, p, G, hsP, he, hE, hq, hqSize, hGsup, hGLip, hEval⟩ :=
    hReduce N d n m M B A origin offset H g ε w γ T η F hs hA hn hd hB hH hT hV hKill
      hF hNorm hg hw hγ hm hOffset hSmooth
  obtain ⟨S, Y, D, a, pr, tor, he', hD, haLayer, hprExp, htorExp, hprLat, htorLat,
    htorCoord, hprCoord⟩ := hAugment P e Z E A hA hsP he hE
  let : PseudoMetricSpace Z.Quotient := quotientPseudoMetric E
  let K := ⌈Q A c⌉₊
  have hQ₀ : Q A c₀ ≤ (K : ℝ) := (q_mono A hA (le_max_left _ _)).trans (Nat.le_ceil _)
  have hQ₁ : Q A c₁ ≤ (K : ℝ) := (q_mono A hA (le_max_right _ _)).trans (Nat.le_ceil _)
  have hCount : ControlledCount A c e := he.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  obtain ⟨hK, hBudget⟩ := budget_at_ceiling A hA e c hCount
  have hKpos : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  obtain ⟨F', hF', hLip, hLipNorm⟩ := hTransfer E D a pr tor G hsP hK
    (fun i j l => height_mono_real hQ₀ (hE i j l)) hprLat htorLat hprExp htorExp
    (fun i j => (htorCoord i j).trans hQ₁) (fun i j => (hprCoord i j).trans hQ₁)
    (fun x => (hGsup x).trans hQ₀)
    (fun x y => (hGLip x y).trans (mul_le_mul_of_nonneg_right hQ₀ dist_nonneg))
  let U := (4 * R + 4) * n
  let v : TorusAlgebra (r + r) := Fin.append 0 (fun i => (origin i : ℝ) / (q : ℝ))
  let L : (Fin r → ℝ) →ₗ[ℝ] TorusAlgebra (r + r) :=
    { toFun := fun x => Fin.append (fun i => x i / (U : ℝ)) (fun i => x i / (q : ℝ))
      map_add' := fun x y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp only [Pi.add_apply, Fin.append_left, Fin.append_right, add_div]
      map_smul' := fun t x => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp only [Pi.smul_apply, RingHom.id_apply, Fin.append_left, Fin.append_right, smul_eq_mul, mul_div_assoc] }
  obtain ⟨p', hp'⟩ := attachAffineTrajectory (by omega) a haLayer p v L
  have hC : c ≤ c' := by dsimp [c']; omega
  have hQc : Q A c ≤ Q A c' := q_mono A hA hC
  have hQpos : 0 ≤ Q A c' := (Real.exp_pos _).le
  have hKQ : (K : ℝ) ≤ Q A c' := by
    have h : (K : ℝ) ≤ 2 * Q A c := by
      have h := Nat.ceil_lt_add_one (le_trans zero_le_one (q_one_le A hA c))
      linarith [q_one_le A hA c]
    have htwo : (2 : ℝ) ≤ Q A c := by
      exact (show (2 : ℝ) ≤ A ^ c + 1 by
        linarith [one_le_pow₀ (show (1 : ℝ) ≤ A by linarith) (n := c)]).trans
          (Real.add_one_le_exp _)
    have hSq : Q A c * Q A c ≤ Q A (c + 2) := by
      simpa only [pow_two] using q_pow_le A hA c 2
    exact h.trans ((mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans
      (hSq.trans (q_mono A hA (le_max_left _ _))))
  have heQ : ((r + r + e : ℕ) : ℝ) ≤ Q A c' :=
    he'.trans ((le_add_of_nonneg_right zero_le_one |>.trans (Real.add_one_le_exp _)).trans
      ((q_mono A hA (le_max_right _ _)).trans hQc))
  have hBQ : ChainMetricSpec.budget e K c₂ ≤ Q A c' :=
    (hBudget c₂).trans (q_mono A hA (le_max_right _ _))
  have hLipSize : (K : ℝ) + ((r + r + e : ℕ) : ℝ) *
      ((K : ℝ)^2 * ChainMetricSpec.budget e K c₂) ≤ Q A (c' + 6) := by
    have hprod : ((r + r + e : ℕ) : ℝ) *
        ((K : ℝ)^2 * ChainMetricSpec.budget e K c₂) ≤ (Q A c') ^ 4 := by
      calc
        _ ≤ Q A c' * (Q A c' ^ 2 * Q A c') := by
          exact mul_le_mul heQ (mul_le_mul (pow_le_pow_left₀ hKpos hKQ _)
            hBQ (by unfold ChainMetricSpec.budget; positivity) (by positivity)) (by
              unfold ChainMetricSpec.budget
              positivity) hQpos
        _ = _ := by ring
    have htwo : (2 : ℝ) ≤ Q A c' := by
      have hh : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
      exact (show (2 : ℝ) ≤ A ^ c' + 1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Q A c' + Q A c' ^ 4 := add_le_add hKQ hprod
      _ ≤ Q A c' ^ 4 + Q A c' ^ 4 := by
        have h : Q A c' ≤ Q A c' ^ 4 := by
          simpa only [pow_one] using pow_le_pow_right₀ (q_one_le A hA c') (show 1 ≤ 4 by decide)
        exact add_le_add h le_rfl
      _ = 2 * Q A c' ^ 4 := by ring
      _ ≤ Q A c' * Q A c' ^ 4 := mul_le_mul_of_nonneg_right htwo (pow_nonneg hQpos _)
      _ = Q A c' ^ 5 := by ring
      _ ≤ _ := (q_pow_le A hA c' 5).trans (q_mono A hA (by omega))
  have hc₁ : c₁ ≤ c' + 6 := (le_max_right c₀ c₁).trans (hC.trans (by omega))
  refine ⟨S, (r + r) + e, Y, D, p', F', he'.trans (pow_le_pow_right₀ (by linarith) hc₁),
    fun i j l => height_mono_real (q_mono A hA hc₁) (hD i j l), hLip, hLipNorm.trans hLipSize, ?_⟩
  intro z hz
  rw [hF', hp', hprExp, htorExp]
  rw [hEval z hz]
  apply congrArg G
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change ((((z i : ℝ) / (U : ℝ)) : ℝ) : UnitAddCircle) =
        ((Fin.append 0 (fun i => (origin i : ℝ) / (q : ℝ)) (Fin.castAdd r i) +
          Fin.append (fun i => (z i : ℝ) / (U : ℝ)) (fun i => (z i : ℝ) / (q : ℝ))
            (Fin.castAdd r i) : ℝ) : UnitAddCircle)
      simp only [Fin.append_left, Pi.zero_apply, zero_add]
    · rfl
  · funext i
    change (((((origin i + z i : ℤ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) =
      ((Fin.append 0 (fun i => (origin i : ℝ) / (q : ℝ)) (Fin.natAdd r i) +
        Fin.append (fun i => (z i : ℝ) / (U : ℝ)) (fun i => (z i : ℝ) / (q : ℝ))
          (Fin.natAdd r i) : ℝ) : UnitAddCircle)
    rw [Fin.append_right, Fin.append_right, Int.cast_add, add_div]

end

end LocalUniformity.Lower

import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalPullback
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalProduct
import Mathlib.Algebra.Polynomial.Roots
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.VerticalPullback

open scoped BigOperators Matrix Polynomial
open VerticalModelsSpec VerticalProductSpec VerticalPullbackSpec

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

section QuotientLift
variable {H R : NilpotentLieGroup.{u,v}} {k : ℕ}
  {Y : FilteredLieGroup H k} {Z : FilteredLieGroup R k}

/-- A layer-preserving linear section acts coefficientwise. The resulting
polynomial projects on the entire real line, including outside the samples. -/
private theorem lift_adapted (π : H.G →* R.G) (J : R.Algebra →ₗ[ℝ] H.Algebra)
    (hπ : ∀ x, π (H.exp (J x)) = R.exp x)
    (hJ : ∀ i x, x ∈ Z.lieLayer i → J x ∈ Y.lieLayer i)
    (g : ℝ → R.G) (hg : Z.IsAdapted g) :
    ∃ f : ℝ → H.G, Y.IsAdapted f ∧ (∀ t, π (f t) = g t) ∧
      ∀ t, H.log (f t) = J (R.log (g t)) := by
  obtain ⟨p, rfl⟩ := hg
  let q : Y.AdaptedPolynomial :=
    ⟨fun i => J (p.coefficient i), fun i => hJ i _ (p.mem_layer i)⟩
  have h (t : ℝ) : ∑ i : Fin (k + 1), t ^ (i : ℕ) • q.coefficient i =
      J (∑ i : Fin (k + 1), t ^ (i : ℕ) • p.coefficient i) := by
    simp [q, map_sum, map_smul]
  refine ⟨q.eval, ⟨q, rfl⟩, ?_, ?_⟩
  · intro t
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    rw [h, hπ]
  · intro t
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    rw [(Bch.diffeomorphism H).1, (Bch.diffeomorphism R).1, h]

/-- A uniform bound on the coordinate operator of the section controls the
coefficients in the same normalized variable and on the same interval. -/
private theorem lift_smooth {Y : FilteredNilmanifold H k} {Z : FilteredNilmanifold R k}
    {e f : ℕ} (B : AdaptedIntegralBasis Y e) (D : AdaptedIntegralBasis Z f)
    (π : H.G →* R.G) (J : R.Algebra →ₗ[ℝ] H.Algebra) (C : ℝ)
    (hπ : ∀ x, π (H.exp (J x)) = R.exp x)
    (hJ : ∀ i x, x ∈ Z.lieLayer i → J x ∈ Y.lieLayer i)
    (hnorm : ∀ x, ‖B.basis.equivFun (J x)‖ ≤ C * ‖D.basis.equivFun x‖)
    (hC : 0 ≤ C) {g : ℝ → R.G} {I : ShortInterval} {M : ℝ} (hg : D.smoothOn g I M) :
    ∃ f : ℝ → H.G, (∀ t, π (f t) = g t) ∧ B.smoothOn f I (C * M) := by
  obtain ⟨f, hf, hpr, hlog⟩ := lift_adapted (Y := Y.toFilteredLieGroup)
    (Z := Z.toFilteredLieGroup) π J hπ hJ g hg.1
  obtain ⟨_, hI, c, hc, hgc⟩ := hg
  refine ⟨f, hpr, hf, hI, fun i => J (c i), ?_, ?_⟩
  · intro i
    exact (hnorm (c i)).trans (mul_le_mul_of_nonneg_left (hc i) hC)
  · intro t
    rw [hlog, hgc, map_sum]
    simp only [map_smul]

/-- A single common denominator for the section multiplies the denominator
of the input polynomial. The numerators need no height restriction. -/
private theorem lift_rational {Y : FilteredNilmanifold H k} {Z : FilteredNilmanifold R k}
    {e f : ℕ} (B : AdaptedIntegralBasis Y e) (D : AdaptedIntegralBasis Z f)
    (π : H.G →* R.G) (J : R.Algebra →ₗ[ℝ] H.Algebra) (q : ℕ) (hq : 0 < q)
    (hπ : ∀ x, π (H.exp (J x)) = R.exp x)
    (hJ : ∀ i x, x ∈ Z.lieLayer i → J x ∈ Y.lieLayer i)
    (hentries : ∀ i j, ∃ n : ℤ, (q : ℝ) * B.basis.repr (J (D.basis i)) j = n)
    {g : ℝ → R.G} {M : ℝ} (hg : D.denominatorAtMost g M) :
    ∃ f : ℝ → H.G, (∀ t, π (f t) = g t) ∧ B.denominatorAtMost f ((q : ℝ) * M) := by
  obtain ⟨g₀, hf, hpr, hlog⟩ := lift_adapted (Y := Y.toFilteredLieGroup)
    (Z := Z.toFilteredLieGroup) π J hπ hJ g hg.1
  obtain ⟨_, r, hr, hrM, c, hc, hgc⟩ := hg
  refine ⟨g₀, hpr, hf, q * r, Nat.mul_pos hq hr, ?_, fun i => J (c i), ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hrM (Nat.cast_nonneg q)
  · classical
    intro i j
    choose m hm using hc i
    choose n hn using fun l : Fin f => hentries l j
    refine ⟨∑ l : Fin f, m l * n l, ?_⟩
    have hx : B.basis.repr (J (c i)) j =
        ∑ l : Fin f, D.basis.repr (c i) l * B.basis.repr (J (D.basis l)) j := by
      conv_lhs => rw [← D.basis.sum_repr (c i)]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hx, Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Int.cast_mul, ← hm l, ← hn l]
    ring
  · intro t
    rw [hlog, hgc, map_sum]
    simp only [map_smul]

end QuotientLift

private theorem coordinates_matrix {A C : Type u} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup C] [Module ℝ C] {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ A) (b : Module.Basis (Fin e) ℝ C)
    (L : A →ₗ[ℝ] C) (M : ℕ)
    (h : ∀ i j, RationalEntryHeightAtMost (b.repr (L (a i)) j) M) :
    ∃ P : Matrix (Fin e) (Fin d) ℚ, RationalOpsSpec.MatrixBounded M P ∧
      ∀ x, b.equivFun (L x) = P.map (Rat.castHom ℝ) *ᵥ a.equivFun x := by
  classical
  choose p hp hpM using h
  refine ⟨fun j i => p i j, fun j i => by exact_mod_cast hpM i j, ?_⟩
  intro x
  ext j
  change b.repr (L x) j = ∑ i, (p i j : ℝ) * a.repr x i
  conv_lhs => rw [← a.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hp,
    mul_comm]

private theorem section_bounds {H R : NilpotentLieGroup.{u,v}} {k d e M : ℕ}
    {Y : FilteredNilmanifold H k} {Z : FilteredNilmanifold R k}
    (D : AdaptedIntegralBasis Y d) (B : AdaptedIntegralBasis Z e)
    (J : R.Algebra →ₗ[ℝ] H.Algebra) (hM : 1 ≤ M)
    (h : ∀ i j, RationalEntryHeightAtMost (D.basis.repr (J (B.basis i)) j) M) :
    (∀ x, ‖D.basis.equivFun (J x)‖ ≤ (e : ℝ) * M * ‖B.basis.equivFun x‖) ∧
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ (d * e) ∧
      ∀ i j, ∃ n : ℤ, (q : ℝ) * D.basis.repr (J (B.basis i)) j = n := by
  obtain ⟨P, hP, hact⟩ := coordinates_matrix B.basis D.basis J M h
  refine ⟨fun x => ?_, ?_⟩
  · rw [hact]
    simpa using RationalOps.realSize P M hP (B.basis.equivFun x)
  · classical
    let a (ij : Fin d × Fin e) := P ij.1 ij.2
    have hden (ij : Fin d × Fin e) : (a ij).den ≤ M :=
      (le_max_right (a ij).num.natAbs (a ij).den).trans (hP ij.1 ij.2)
    obtain ⟨q, hqB, hq, hc⟩ := RationalOps.commonDenominator a M hM hden
    refine ⟨q, hq, by simpa using hqB, fun i j => ?_⟩
    obtain ⟨n, hn⟩ := hc (j, i)
    refine ⟨n, ?_⟩
    have hentry := congrFun (hact (B.basis i)) j
    change _ = ∑ s, (P j s : ℝ) * B.basis.repr (B.basis i) s at hentry
    simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hentry
    rw [show D.basis.repr (J (B.basis i)) j = _ from hentry]
    change P j i = _ at hn
    rw [hn]
    push_cast
    field_simp

private theorem exp_zero (N : NilpotentLieGroup.{u,v}) : N.exp 0 = 1 := by
  have h := Bch.integerPower N (1 : N.G) 0
  simpa [NilpotentLieGroup.realPower] using h

private theorem project_adapted {P N : NilpotentLieGroup.{u,v}} {m k : ℕ}
    {W : FilteredLieGroup P m} {Y : FilteredLieGroup N k}
    (hk : k ≤ m) (π : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (he : ∀ x, π (P.exp x) = N.exp (L x))
    (hL : ∀ i x, x ∈ W.lieLayer i → L x ∈ Y.lieLayer i)
    {g : ℝ → P.G} (hg : W.IsAdapted g) :
    Y.IsAdapted (fun t => π (g t)) := by
  obtain ⟨p, rfl⟩ := hg
  let j : Fin (k + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_succ hk)
  let q : Y.AdaptedPolynomial :=
    ⟨fun i => L (p.coefficient (j i)), fun i => hL i _ (p.mem_layer (j i))⟩
  refine ⟨q, funext fun t => ?_⟩
  simp only [FilteredLieGroup.AdaptedPolynomial.eval, he, map_sum, map_smul]
  congr 1
  let c (i : ℕ) := if h : i < m + 1 then t ^ i • L (p.coefficient ⟨i,h⟩) else 0
  have hm (i : Fin (m + 1)) : c i = t ^ i.val • L (p.coefficient i) := by simp only [c, dite_eq_left i.isLt, Fin.eta]
  have hl (i : Fin (k + 1)) : c i = t ^ i.val • q.coefficient i := by
    simp only [c, q, j, dite_eq_left (show i.val < m + 1 by omega)]
    rfl
  simp_rw [← hm, ← hl, Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro i hi hni
  have him := Finset.mem_range.mp hi
  have hik : k < i := by simpa using hni
  have hzero := hL i _ (p.mem_layer ⟨i,him⟩)
  change N.exp (L (p.coefficient ⟨i,him⟩)) ∈ Y.layer i at hzero
  rw [Y.trivial i hik, Subgroup.mem_bot] at hzero
  have hz := (Bch.diffeomorphism N).1.injective (hzero.trans (exp_zero N).symm)
  simp [c, hz]

/-- A change of origin and nonzero scale cannot introduce coefficients above
the degree of the adapted polynomial. -/
private theorem truncate_log {N : NilpotentLieGroup.{u,v}} {k m d : ℕ}
    {Y : FilteredLieGroup N k} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hk : k ≤ m) {g : ℝ → N.G} (hg : Y.IsAdapted g)
    (a r : ℝ) (hr : r ≠ 0) (c : Fin (m + 1) → N.Algebra)
    (hc : ∀ t, N.log (g t) = ∑ i : Fin (m + 1), ((t - a) / r) ^ (i : ℕ) • c i) :
    ∀ t, N.log (g t) = ∑ i : Fin (k + 1), ((t - a) / r) ^ (i : ℕ) •
      c (Fin.castLE (Nat.succ_le_succ hk) i) := by
  classical
  obtain ⟨p, rfl⟩ := hg
  have hzero (i : Fin (m + 1)) (hi : k < i.val) : c i = 0 := by
    apply b.ext_elem
    intro j
    let P : ℝ[X] := ∑ s : Fin (m + 1), Polynomial.monomial s.val (b.repr (c s) j)
    let A : ℝ[X] := Polynomial.C a + Polynomial.C r * Polynomial.X
    let T : ℝ[X] := ∑ s : Fin (k + 1), Polynomial.C (b.repr (p.coefficient s) j) * A ^ s.val
    have hEq : P = T := by
      apply Polynomial.funext
      intro t
      have ht : (a + r * t - a) / r = t := by field_simp; ring
      have he := congrArg (fun z => b.repr z j) (hc (a + r * t))
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, ht] at he
      change b.repr (N.log (p.eval (a + r * t))) j = _ at he
      have hp := (Bch.diffeomorphism N).1
        (∑ i : Fin (k + 1), (a + r * t) ^ (i : ℕ) • p.coefficient i)
      change N.log (p.eval (a + r * t)) = _ at hp
      rw [hp] at he
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at he
      simp only [P, T, A, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      simpa only [mul_comm] using he.symm
    have hA : A.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le ..).trans (by simp)))
    have hT : T.natDegree ≤ k := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro s _
      calc
        _ ≤ (Polynomial.C (b.repr (p.coefficient s) j)).natDegree + (A ^ s.val).natDegree :=
          Polynomial.natDegree_mul_le ..
        _ ≤ s.val := by
          simp only [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left s.val hA)
        _ ≤ k := by omega
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (hT.trans_lt hi)
    rw [← hEq] at hz
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using hz
  intro t
  rw [hc]
  let z (i : ℕ) := if h : i < m + 1 then ((t - a) / r) ^ i • c ⟨i,h⟩ else 0
  have hm (i : Fin (m + 1)) : z i = ((t - a) / r) ^ i.val • c i := by simp only [z, dite_eq_left i.isLt, Fin.eta]
  have hl (i : Fin (k + 1)) : z i = ((t - a) / r) ^ i.val •
      c (Fin.castLE (Nat.succ_le_succ hk) i) := by
    simp only [z, dite_eq_left (show i.val < m + 1 by omega)]
    rfl
  simp_rw [← hm, ← hl, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro i hi hni
  have him := Finset.mem_range.mp hi
  have hik : k < i := by simpa using hni
  simp [z, hzero ⟨i,him⟩ hik]

private theorem log_projection {P N : NilpotentLieGroup.{u,v}}
    (π : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (he : ∀ x, π (P.exp x) = N.exp (L x)) (x : P.G) :
    N.log (π x) = L (P.log x) := by
  have h := he (P.log x)
  rw [(Bch.diffeomorphism P).2.1] at h
  rw [h, (Bch.diffeomorphism N).1]

private theorem project_bounds {P N : NilpotentLieGroup.{u,v}} {m k d e : ℕ}
    {W : FilteredNilmanifold P m} {Y : FilteredNilmanifold N k}
    (V : AdaptedIntegralBasis W d) (B : AdaptedIntegralBasis Y e)
    (hk : k ≤ m) (π : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (he : ∀ x, π (P.exp x) = N.exp (L x))
    (hL : ∀ i x, x ∈ W.lieLayer i → L x ∈ Y.lieLayer i)
    (j : Fin e → Fin d) (hj : ∀ x i, B.basis.repr (L x) i = V.basis.repr x (j i)) :
    (∀ {g I M}, V.smoothOn g I M → B.smoothOn (fun t => π (g t)) I M) ∧
    (∀ {g M}, V.denominatorAtMost g M → B.denominatorAtMost (fun t => π (g t)) M) := by
  let ι : Fin (k + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_succ hk)
  have eqLog (g : ℝ → P.G) (c : Fin (m + 1) → P.Algebra) (a r : ℝ)
      (hg : ∀ t, P.log (g t) = ∑ i : Fin (m + 1), ((t - a) / r) ^ (i : ℕ) • c i) (t : ℝ) :
      N.log (π (g t)) = ∑ i : Fin (m + 1), ((t - a) / r) ^ (i : ℕ) • L (c i) := by
    rw [log_projection π L he, hg, map_sum]
    simp only [map_smul]
  refine ⟨?_, ?_⟩
  · rintro g I M ⟨hg, hI, c, hc, heq⟩
    have had := project_adapted hk π L he hL hg
    refine ⟨had, hI, fun i => L (c (ι i)), ?_, ?_⟩
    · intro i
      simpa only [hj] using (pi_norm_le_iff_of_nonneg
        ((norm_nonneg _).trans (hc (ι i)))).2
          (fun j' => (norm_le_pi_norm (fun s => V.basis.repr (c (ι i)) s) (j j')).trans (hc (ι i)))
    · exact truncate_log B.basis hk had I.v I.length hI.ne' (L ∘ c) (eqLog g c _ _ heq)
  · rintro g M ⟨hg, q, hq, hM, c, hc, heq⟩
    have had := project_adapted hk π L he hL hg
    refine ⟨had, q, hq, hM, fun i => L (c (ι i)), ?_, ?_⟩
    · intro i s
      rw [hj]
      exact hc (ι i) (j s)
    · have hp : ∀ t, P.log (g t) = ∑ i : Fin (m + 1), ((t - 0) / 1) ^ (i : ℕ) • c i := by
        simpa using heq
      simpa using truncate_log B.basis hk had 0 1 one_ne_zero (L ∘ c) (eqLog g c _ _ hp)

private theorem middle_adapted {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {Y : FilteredLieGroup N k} {g ε ρ : ℝ → N.G}
    (hg : Y.IsAdapted g) (hε : Y.IsAdapted ε) (hρ : Y.IsAdapted ρ) :
    Y.IsAdapted (fun t => (ε t)⁻¹ * g t * (ρ t)⁻¹) := by
  obtain ⟨_, hmul, hinv⟩ := Word.adaptedGroup N k Y
  exact hmul _ _ (hmul _ _ (hinv _ hε) hg) (hinv _ hρ)

/-- The line exclusion in the projected factorization gives the omitted
element in the image of the tower subgroup. -/
theorem omitted_central_element {H G : NilpotentLieGroup.{u,v}} {k d M : ℕ}
    {Y : FilteredNilmanifold H k} {B : AdaptedIntegralBasis Y d}
    {U V : Subgroup H.G} (Q : QuotientModel B U V M)
    (L : Submodule ℝ Q.R.Algebra) (z : L) (hz : (z : Q.R.Algebra) ≠ 0)
    (hU : (z : Q.R.Algebra) ∈ Q.centralSpace) (S : Subgroup (Q.R.G × G.G))
    (hS : ∀ x : L, (Q.R.exp (x : Q.R.Algebra), 1) ∈ S → Q.R.exp (x : Q.R.Algebra) = 1) :
    ∃ x ∈ U.map Q.proj, x ≠ 1 ∧ (x, 1) ∉ S := by
  have hmem : (z : Q.R.Algebra) ∈ (Q.centralSpace : Set Q.R.Algebra) := hU
  rw [Q.centralSpace_eq] at hmem
  have hne : Q.R.exp (z : Q.R.Algebra) ≠ 1 := by
    intro he
    exact hz ((Bch.diffeomorphism Q.R).1.injective (he.trans (exp_zero Q.R).symm))
  exact ⟨_, hmem, hne, fun h => hne (hS z h)⟩

theorem factorization : VerticalPullbackSpec.factorizationStatement.{u,v} := by
  classical
  intro H G k l d e m M Y X D B K U V Q hk hl F σ hσ hM hUK S x hx hx1 hxS
    f g ε w ρ I Ms Mr hε hρ hw hfac π T
  let fst : (Q.R.G × G.G) →* Q.R.G := MonoidHom.fst _ _
  let snd : (Q.R.G × G.G) →* G.G := MonoidHom.snd _ _
  let L₁ := LinearMap.fst ℝ Q.R.Algebra G.Algebra
  let L₂ := LinearMap.snd ℝ Q.R.Algebra G.Algebra
  have he₁ (z) : fst ((productGroup Q.R G).exp z) = Q.R.exp (L₁ z) :=
    congrArg Prod.fst (VerticalProduct.exponential Q.R G z)
  have he₂ (z) : snd ((productGroup Q.R G).exp z) = G.exp (L₂ z) :=
    congrArg Prod.snd (VerticalProduct.exponential Q.R G z)
  have hl₁ i z (hz : z ∈ (productSpace Q.Z X hk hl).lieLayer i) :
      L₁ z ∈ Q.Z.lieLayer i := by
    change Q.R.exp (L₁ z) ∈ Q.Z.layer i
    rw [← he₁]
    exact hz.1
  have hl₂ i z (hz : z ∈ (productSpace Q.Z X hk hl).lieLayer i) :
      L₂ z ∈ X.lieLayer i := by
    change G.exp (L₂ z) ∈ X.layer i
    rw [← he₂]
    exact hz.2
  obtain ⟨hs₁, hr₁⟩ := project_bounds F Q.basis hk fst L₁ he₁ hl₁
    (σ.symm ∘ Sum.inl) (fun z i => (hσ z (.inl i)).symm)
  obtain ⟨hs₂, hr₂⟩ := project_bounds F B hl snd L₂ he₂ hl₂
    (σ.symm ∘ Sum.inr) (fun z i => (hσ z (.inr i)).symm)
  obtain ⟨hC, q, hq, hqM, hqEntries⟩ := section_bounds D Q.basis Q.sectionLie hM Q.section_height
  have he (z) : Q.proj (H.exp (Q.sectionLie z)) = Q.R.exp z := by
    rw [Q.proj_exp, Q.rightInverse]
  obtain ⟨ε₁, hε₁q, hε₁⟩ := lift_smooth D Q.basis Q.proj Q.sectionLie
    ((Q.dim : ℝ) * M) he Q.section_layer hC (by positivity) (hs₁ hε)
  obtain ⟨ρ₁, hρ₁q, hρ₁⟩ := lift_rational D Q.basis Q.proj Q.sectionLie q hq
    he Q.section_layer hqEntries (hr₁ hρ)
  have hε₁' : D.smoothOn ε₁ I ((d : ℝ) * M * Ms) := by
    obtain ⟨ha, hI, c, hc, hh⟩ := hε₁
    refine ⟨ha, hI, c, fun i => (hc i).trans ?_, hh⟩
    have hMs : 0 ≤ Ms := by
      obtain ⟨_, _, _, hh, _⟩ := hε
      exact (norm_nonneg _).trans (hh 0)
    gcongr
    exact_mod_cast Q.dim_le
  have hρ₁' : D.denominatorAtMost ρ₁ (((M ^ (d * d) : ℕ) : ℝ) * Mr) := by
    obtain ⟨ha, n, hn, hnM, c, hc, hh⟩ := hρ₁
    have hMr : 0 ≤ Mr := by
      obtain ⟨_, n', hn', h, _⟩ := hρ
      exact (Nat.cast_nonneg n').trans h
    have hq' := hqM.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left d Q.dim_le))
    refine ⟨ha, n, hn, hnM.trans (mul_le_mul_of_nonneg_right ?_ hMr), c, hc, hh⟩
    exact_mod_cast hq'
  let ε₂ : ℝ → G.G := fun t => (ε t).2
  let ρ₂ : ℝ → G.G := fun t => (ρ t).2
  let u₁ (t : ℝ) := (ε₁ t)⁻¹ * FilteredLieGroup.AdaptedPolynomial.eval f t * (ρ₁ t)⁻¹
  let u₂ (t : ℝ) := (ε₂ t)⁻¹ * FilteredLieGroup.AdaptedPolynomial.eval g t * (ρ₂ t)⁻¹
  have hlo : ¬ K.prod (⊥ : Subgroup G.G) ≤ T := by
    obtain ⟨y, hy, hyx⟩ := hx
    intro h
    have hh := h (show (y, (1 : G.G)) ∈ K.prod (⊥ : Subgroup G.G) from
      ⟨hUK hy, Subgroup.one_mem _⟩)
    exact hxS (by simpa [T, π, Subgroup.mem_comap, hyx] using hh)
  refine ⟨hlo, ε₁, u₁, ρ₁, ε₂, u₂, ρ₂, hε₁', hs₂ hε, hρ₁', hr₂ hρ,
    middle_adapted ⟨f, rfl⟩ hε₁'.1 hρ₁'.1,
    middle_adapted ⟨g, rfl⟩ (hs₂ hε).1 (hr₂ hρ).1, ?_, ?_⟩
  · intro t
    have hpε : π (ε₁ t, ε₂ t) = ε t := Prod.ext (hε₁q t) rfl
    have hpρ : π (ρ₁ t, ρ₂ t) = ρ t := Prod.ext (hρ₁q t) rfl
    change π ((ε₁ t, ε₂ t)⁻¹ *
      (FilteredLieGroup.AdaptedPolynomial.eval f t, FilteredLieGroup.AdaptedPolynomial.eval g t) *
      (ρ₁ t, ρ₂ t)⁻¹) ∈ S
    rw [map_mul, map_mul, map_inv, map_inv, hpε, hpρ]
    change (ε t)⁻¹ * (Q.proj (FilteredLieGroup.AdaptedPolynomial.eval f t),
      FilteredLieGroup.AdaptedPolynomial.eval g t) * (ρ t)⁻¹ ∈ S
    simpa [hfac t, mul_assoc] using hw t
  · intro t
    apply Prod.ext <;> dsimp [u₁, u₂] <;> group

theorem count : countStatement.{u,v} := by
  classical
  intro H G d e b c M hM
  let β : Module.Basis (Fin (d + e)) ℝ (H.Algebra × G.Algebra) :=
    (b.prod c).reindex finSumFinEquiv
  let L := {S : Subgroup (H.G × G.G) // ProductSubgroupHeight b c S M}
  have hBasis (S : L) : ∃ (W : Submodule ℝ (H.Algebra × G.Algebra)) (r : ℕ)
      (a : Module.Basis (Fin r) ℝ W), r ≤ d + e ∧
      (W : Set (H.Algebra × G.Algebra)) =
        (fun z : H.Algebra × G.Algebra => (H.exp z.1, G.exp z.2)) ⁻¹' (S.val : Set _) ∧
      ∀ j i, RationalEntryHeightAtMost (β.repr (a j : H.Algebra × G.Algebra) i) M := by
    obtain ⟨W, r, a, hW, h₁, h₂⟩ := S.property
    have hli := a.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    refine ⟨W, r, a, ?_, hW, fun j i => ?_⟩
    · simpa [Module.finrank_eq_card_basis β] using hli.fintype_card_le_finrank
    · obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := d) (n := e)).surjective i
      cases i with
      | inl i => simpa [β] using h₁ j i
      | inr i => simpa [β] using h₂ j i
  choose W r a hr hW ha using hBasis
  let z (S : L) (j : Fin (d + e)) : H.Algebra × G.Algebra :=
    if h : j.val < r S then (a S ⟨j.val, h⟩ : H.Algebra × G.Algebra) else 0
  have hz (S : L) : Submodule.span ℝ (Set.range (z S)) = W S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases h : j.val < r S
      · simp [z, h]
      · simp [z, h]
    · intro v hv
      have hEq := congrArg Subtype.val ((a S).sum_repr ⟨v, hv⟩)
      change (W S).subtype (∑ j, (a S).repr ⟨v,hv⟩ j • a S j) = v at hEq
      rw [← hEq, map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨Fin.castLE (hr S) j, by simp [z, j.isLt]⟩
  have hentry (S : L) (ij : Fin (d + e) × Fin (d + e)) :
      RationalEntryHeightAtMost (β.repr (z S ij.1) ij.2) M := by
    by_cases h : ij.1.val < r S
    · simpa [z, h] using ha S ⟨ij.1.val, h⟩ ij.2
    · refine ⟨0, by simp [z, h], ?_⟩
      simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  choose q hq hqM using hentry
  let E : L ↪ {f : Fin (d + e) × Fin (d + e) → ℚ // RationalOpsSpec.Bounded M f} :=
    ⟨fun S => ⟨q S, fun i => by exact_mod_cast hqM S i⟩, by
      intro S T h
      have hqEq : q S = q T := congrArg Subtype.val h
      have hzEq : z S = z T := by
        funext j
        apply β.ext_elem
        intro i
        rw [← hq S (j,i), ← hq T (j,i), hqEq]
      have hWEq : W S = W T := (hz S).symm.trans ((congrArg
        (fun x => Submodule.span ℝ (Set.range x)) hzEq).trans (hz T))
      apply Subtype.ext
      ext ⟨s,t⟩
      have hh := Set.ext_iff.mp (((hW S).symm.trans (congrArg
        (fun w : Submodule ℝ (H.Algebra × G.Algebra) => (w : Set (H.Algebra × G.Algebra))) hWEq)).trans (hW T))
        (H.log s,G.log t)
      change ((H.exp (H.log s), G.exp (G.log t)) ∈ S.val ↔
        (H.exp (H.log s), G.exp (G.log t)) ∈ T.val) at hh
      rw [(Bch.diffeomorphism H).2.1, (Bch.diffeomorphism G).2.1] at hh
      exact hh⟩
  obtain ⟨J⟩ := RationalOps.count (ι := Fin (d + e) × Fin (d + e)) M
  exact ⟨E.trans J⟩

/-- At least the average number of labels can be retained with one subgroup. -/
theorem retain_subgroup {H G : NilpotentLieGroup.{u,v}} {d e M : ℕ} {ι : Type*}
    (b : Module.Basis (Fin d) ℝ H.Algebra) (c : Module.Basis (Fin e) ℝ G.Algebra)
    (hM : 1 ≤ M) (s : Finset ι) (hs : s.Nonempty)
    (U : ι → Subgroup (H.G × G.G))
    (hU : ∀ i, ProductSubgroupHeight b c (U i) M) :
    ∃ (S : Subgroup (H.G × G.G)) (t : Finset ι), t ⊆ s ∧
      (s.card : ℝ) / (((2 * M + 1) * M : ℕ) : ℝ) ^ ((d + e) * (d + e)) ≤ t.card ∧
      ∀ i ∈ t, U i = S := by
  classical
  obtain ⟨J⟩ := count b c M hM
  let f (i : ι) := J ⟨U i, hU i⟩
  let n := (((2 * M + 1) * M) ^ ((d + e) * (d + e)) : ℕ)
  have hn : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by unfold n; positivity)
  have hcard : (s.image f).card ≤ n := by
    exact (Finset.card_le_univ _).trans_eq (by simp [n])
  have hsum : (s.image f).card • ((s.card : ℝ) / n) ≤ ∑ _i ∈ s, (1 : ℝ) := by
    rw [nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (n : ℝ) * ((s.card : ℝ) / n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp
  obtain ⟨y, hy, hycard⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := f) (w := fun _ => (1 : ℝ)) (fun i hi => Finset.mem_image_of_mem f hi) (hs.image f) hsum
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨U j, s.filter (fun i => f i = f j), Finset.filter_subset _ _, ?_, ?_⟩
  · simpa [n, Nat.cast_pow] using hycard
  · intro i hi
    exact congrArg Subtype.val (J.injective (Finset.mem_filter.mp hi).2)

/-- The padded matrix count is within the fixed-depth height budget. -/
theorem subgroupCount_le_budget (n M : ℕ) (hM : 1 ≤ M) :
    ((2 * M + 1) * M) ^ (n * n) ≤ GridsSpec.budget (n * n) M 1 := by
  let H := GridsSpec.budget (n * n) M 0
  have h : M ≤ H := by simp [H, RationalOpsSpec.iteratedBudget, le_mul_of_one_le_left]
  have hb := (RationalOps.iteratedGrowth (n*n) M 0 (n*n) hM le_rfl).1
  exact (Nat.pow_le_pow_left (by gcongr) _).trans hb.2.2.2.2.2.2

theorem subgroupCount_exponential (a b : ℕ) :
    ∃ c : ℕ, ∀ (τ : ℝ) (n M : ℕ), 2 ≤ τ → 1 ≤ M →
      (n : ℝ) ≤ τ ^ a → (M : ℝ) ≤ Real.exp (τ ^ b) →
      ((((2 * M + 1) * M) ^ (n * n) : ℕ) : ℝ) ≤ Real.exp (τ ^ c) := by
  obtain ⟨c, hc⟩ := Grids.budget.2.2 1 (a+a) b
  refine ⟨c, fun τ n M hτ hM hn hMb => ?_⟩
  have hn' : ((n*n : ℕ) : ℝ) ≤ τ ^ (a+a) := by
    rw [Nat.cast_mul, pow_add]
    exact mul_le_mul hn hn (Nat.cast_nonneg _) (by positivity)
  exact (by exact_mod_cast subgroupCount_le_budget n M hM :
    ((((2 * M + 1) * M) ^ (n * n) : ℕ) : ℝ) ≤ GridsSpec.budget (n*n) M 1).trans
      (hc τ (n*n) M hτ hM hn' hMb)

/-- Pointwise subgroup membership forces every adapted logarithmic coefficient
to lie in the corresponding induced layer. -/
theorem coefficients_mem_inducedLayer {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {Y : FilteredLieGroup N k} (S : Subgroup N.G) (W : Submodule ℝ N.Algebra)
    (hW : (W : Set N.Algebra) = N.exp ⁻¹' (S : Set N.G))
    (p : Y.AdaptedPolynomial) (hp : ∀ t, p.eval t ∈ S)
    (i : Fin (k+1)) : N.exp (p.coefficient i) ∈ S ⊓ Y.layer i := by
  classical
  refine ⟨?_, p.mem_layer i⟩
  change p.coefficient i ∈ N.exp ⁻¹' (S : Set N.G)
  rw [← hW]
  change p.coefficient i ∈ W
  have hzero (t : ℝ) :
      (∑ j : Fin (k+1), t ^ (j : ℕ) • W.mkQ (p.coefficient j)) = 0 := by
    have ht := hp t
    change (∑ j : Fin (k+1), t ^ (j : ℕ) • p.coefficient j) ∈ N.exp ⁻¹' (S : Set N.G) at ht
    rw [← hW] at ht
    have he : W.mkQ (∑ j : Fin (k+1), t ^ (j : ℕ) • p.coefficient j) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).2 ht
    simpa only [map_sum, map_smul] using he
  have hq : W.mkQ (p.coefficient i) = 0 := by
    let b := Module.Free.chooseBasis ℝ (N.Algebra ⧸ W)
    apply b.ext_elem
    intro s
    let P : ℝ[X] := ∑ j : Fin (k+1),
      Polynomial.monomial j.val (b.repr (W.mkQ (p.coefficient j)) s)
    have hP : P = 0 := by
      apply Polynomial.funext
      intro t
      have he := congrArg (fun z => b.repr z s) (hzero t)
      simp only [map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, smul_eq_mul] at he
      simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_zero,
        mul_comm] using he
    have hh := congrArg (fun f : ℝ[X] => f.coeff i.val) hP
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using hh
  exact (Submodule.Quotient.mk_eq_zero W).1 hq

private theorem matrix_kernel_projection {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (M D : ℕ) (hM : 1 ≤ M)
    (hi : Fintype.card ι ≤ D) (hk : Fintype.card κ ≤ D)
    (hA : RationalOpsSpec.MatrixBounded M A) :
    ∃ P : Matrix κ κ ℚ, RationalOpsSpec.MatrixBounded (GridsSpec.budget D M 2) P ∧
      LinearMap.range (P.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin := by
  classical
  open RationalOpsSpec in
  let H₀ := GridsSpec.budget D M 0
  open RationalOpsSpec in
  let H₁ := GridsSpec.budget D M 1
  have hM₀ : M ≤ H₀ := by
    simp [H₀, RationalOpsSpec.iteratedBudget, le_mul_of_one_le_left]
  have h₀ := (RationalOps.iteratedGrowth D M 0 (Fintype.card κ) hM hk).1
  have h₁ := (RationalOps.iteratedGrowth D M 1 (Fintype.card ι) hM hi).1
  obtain ⟨J, hJ, hAJA, _⟩ := RationalOps.section A H₀ (hM.trans hM₀)
    (fun i j => (hA i j).trans hM₀)
  have hAB : RationalOpsSpec.MatrixBounded H₁ A :=
    fun i j => ((hA i j).trans hM₀).trans h₀.1
  have hJB : RationalOpsSpec.MatrixBounded H₁ J := fun i j => (hJ i j).trans h₀.2.2.2.2.1
  let P : Matrix κ κ ℚ := 1 - J * A
  refine ⟨P, ?_, ?_⟩
  · have hJA := RationalOps.matrixProduct J A H₁ H₁
      ((hM.trans hM₀).trans h₀.1) ((hM.trans hM₀).trans h₀.1) hJB hAB
    intro i j
    have hi : RationalOpsSpec.height ((1 : Matrix κ κ ℚ) i j) = 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h, RationalOpsSpec.height]
    have h := (RationalOps.arithmetic ((1 : Matrix κ κ ℚ) i j) ((J*A) i j)).2.2.1
    rw [hi, one_mul] at h
    exact h.trans ((Nat.mul_le_mul_left 2 (hJA i j)).trans h₁.2.2.2.2.2.1)
  · let A' := A.map (Rat.castHom ℝ)
    let J' := J.map (Rat.castHom ℝ)
    let P' := P.map (Rat.castHom ℝ)
    have hP : P' = 1 - J' * A' := by
      change (1 - J * A).map (Rat.castHom ℝ) = _
      rw [Matrix.map_sub, Matrix.map_mul]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
      intro a b
      exact map_sub (Rat.castHom ℝ) a b
    have hAJA' : A' * J' * A' = A' := by
      have he := congrArg (fun B : Matrix ι κ ℚ => B.map (Rat.castHom ℝ)) hAJA
      simpa only [Matrix.map_mul] using he
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change A' *ᵥ (P' *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        hAJA', sub_self, Matrix.zero_mulVec]
    · intro hx
      change A' *ᵥ x = 0 at hx
      refine ⟨x, ?_⟩
      change P' *ᵥ x = x
      rw [hP, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_zero, sub_zero]

private theorem double_budget_le (n M : ℕ) (hM : 1 ≤ M) :
    GridsSpec.budget (2 * n) M 2 ≤ GridsSpec.budget n M 5 := by
  have hn : 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hbase : (2 * n + 2) * M ≤ ((n + 2) * M) ^ 2 := by
    calc
      _ ≤ (n + 2) ^ 2 * M := Nat.mul_le_mul_right _ hn
      _ ≤ (n + 2) ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  calc
    _ ≤ (((n + 2) * M) ^ 2) ^ ((2 * n + 2) ^ (3 * 2)) :=
      Nat.pow_le_pow_left hbase _
    _ = ((n + 2) * M) ^ (2 * (2 * n + 2) ^ 6) := by rw [← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by positivity)
      calc
        2 * (2 * n + 2) ^ 6 ≤ 2 * ((n + 2) ^ 2) ^ 6 := by gcongr
        _ ≤ (n + 2) ^ (3 * 5) := by
          rw [← pow_mul]
          change 2 * (n + 2) ^ 12 ≤ (n + 2) ^ 15
          rw [show 15 = 3 + 12 by decide, pow_add]
          gcongr
          calc
            2 ≤ n + 2 := by omega
            _ = (n+2)^1 := (pow_one _).symm
            _ ≤ (n+2)^3 := Nat.pow_le_pow_right (by positivity) (by decide)

private theorem preimage_layer_basis {N P : NilpotentLieGroup.{u,v}}
    {d e r M : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (c : Module.Basis (Fin e) ℝ P.Algebra) (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (W : Submodule ℝ P.Algebra) (a : Module.Basis (Fin r) ℝ W) (s : ℕ)
    (hM : 1 ≤ M) (he : e ≤ d) (hr : r ≤ d)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (c.repr (a i : P.Algebra) j) M) :
    let Z := W.comap L ⊓ basisTail (fun j => b j) s
    ∃ (j : ℕ) (w : Module.Basis (Fin j) ℝ Z),
      ∀ i l, RationalEntryHeightAtMost (b.repr (w i : N.Algebra) l) (GridsSpec.budget d M 5) := by
  classical
  let Z := W.comap L ⊓ basisTail (fun j => b j) s
  let inc : W →ₗ[ℝ] P.Algebra := W.subtype
  obtain ⟨A, hA, hAx⟩ := coordinates_matrix b c L M hL
  obtain ⟨C, hC, hCx⟩ := coordinates_matrix a c inc M ha
  let E : Matrix (Fin d) (Fin d) ℚ := Matrix.diagonal (fun i => if i.val < s then 1 else 0)
  let G : Matrix (Fin e ⊕ Fin d) (Fin d ⊕ Fin r) ℚ := Matrix.fromBlocks A (-C) E 0
  have hG : RationalOpsSpec.MatrixBounded M G := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hA i j
    · have h := (RationalOps.arithmetic 0 (C i j)).2.2.1
      have hn : RationalOpsSpec.height (-(C i j)) = RationalOpsSpec.height (C i j) := by
        simp [RationalOpsSpec.height]
      simpa [G, hn] using hC i j
    · by_cases hij : i = j <;> by_cases hs : j.val < s <;>
        simpa [G, E, Matrix.diagonal_apply, hij, hs, RationalOpsSpec.height] using hM
    · simpa [G, RationalOpsSpec.height] using hM
  obtain ⟨K, hK, hker⟩ := matrix_kernel_projection G M (2*d) hM
    (by simp; omega) (by simp; omega) hG
  let G' := G.map (Rat.castHom ℝ)
  let K' := K.map (Rat.castHom ℝ)
  let E' := E.map (Rat.castHom ℝ)
  have hG' : G' = Matrix.fromBlocks (A.map (Rat.castHom ℝ)) (-(C.map (Rat.castHom ℝ))) E' 0 := by
    ext (i | i) (j | j) <;> simp [G', G, E']
  have hE (x : Fin d → ℝ) (i : Fin d) : (E' *ᵥ x) i = if i.val < s then x i else 0 := by
    by_cases hi : i.val < s
    · simp [E', E, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite, ite_mul, hi]
    · simp [E', E, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite, hi]
  let fst : (Fin d ⊕ Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x => x ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by change _ = c • (x ∘ Sum.inl); rfl }
  let xOf := b.equivFun.symm.toLinearMap.comp fst
  have hxOf (x : Fin d ⊕ Fin r → ℝ) : b.equivFun (xOf x) = x ∘ Sum.inl :=
    b.equivFun.apply_symm_apply _
  have hcomp (x : Fin d ⊕ Fin r → ℝ) :
      G' *ᵥ x = 0 ↔
        L (xOf x) = (a.equivFun.symm (x ∘ Sum.inr) : P.Algebra) ∧
        xOf x ∈ basisTail (fun j => b j) s := by
    rw [hG', Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      Matrix.neg_mulVec, GridsInducedCoordinates.mem_tail_iff]
    have hx₁ := hAx (xOf x)
    rw [hxOf] at hx₁
    have hx₂ := hCx (a.equivFun.symm (x ∘ Sum.inr))
    rw [LinearEquiv.apply_symm_apply] at hx₂
    change c.equivFun ((a.equivFun.symm (x ∘ Sum.inr) : W) : P.Algebra) = _ at hx₂
    rw [← hx₁, ← hx₂]
    constructor
    · intro hh
      refine ⟨c.equivFun.injective (sub_eq_zero.mp (funext fun i => congrFun hh (.inl i))), ?_⟩
      intro i hi
      have h := congrFun hh (.inr i)
      change (E' *ᵥ (x ∘ Sum.inl)) i = 0 at h
      rw [hE, ite_eq_left hi] at h
      exact (congrFun (hxOf x) i).trans h
    · rintro ⟨hh, hz⟩
      funext i
      cases i with
      | inl i => simp [hh]
      | inr i =>
        change (E' *ᵥ (x ∘ Sum.inl)) i = 0
        by_cases hi : i.val < s
        · exact (hE _ _).trans ((ite_eq_left hi).trans ((congrFun (hxOf x) i).symm.trans (hz i hi)))
        · rw [hE, ite_eq_right hi]
  have hRange : LinearMap.range (xOf.comp K'.mulVecLin) = Z := by
    rw [LinearMap.range_comp, hker]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hh := (hcomp x).1 (LinearMap.mem_ker.mp hx)
      refine ⟨?_, hh.2⟩
      change L (xOf x) ∈ W
      rw [hh.1]
      exact (a.equivFun.symm (x ∘ Sum.inr)).property
    · rintro ⟨hv, ht⟩
      let x : Fin d ⊕ Fin r → ℝ := Sum.elim (b.equivFun v) (a.equivFun ⟨L v, hv⟩)
      have heq : xOf x = v := b.equivFun.injective ((hxOf x).trans rfl)
      refine ⟨x, LinearMap.mem_ker.mpr ((hcomp x).2 ⟨?_, heq.symm ▸ ht⟩), heq⟩
      rw [heq]
      exact (congrArg Subtype.val (a.equivFun.symm_apply_apply ⟨L v, hv⟩)).symm
  let v (j : Fin d ⊕ Fin r) : N.Algebra := xOf (K'.col j)
  have hv : Submodule.span ℝ (Set.range v) = Z := by
    rw [← hRange, LinearMap.range_comp, Matrix.range_mulVecLin, Submodule.map_span]
    exact congrArg (Submodule.span ℝ) (Set.range_comp (⇑xOf) K'.col)
  obtain ⟨ι, inj, hinj, hspan, hind⟩ := exists_linearIndependent' ℝ v
  let : Finite ι := Finite.of_injective inj hinj
  let : Fintype ι := Fintype.ofFinite ι
  let eq := Fintype.equivFin ι
  let w := ((Module.Basis.span hind).map (LinearEquiv.ofEq _ _ (hspan.trans hv))).reindex eq
  refine ⟨Fintype.card ι, w, fun i l => ?_⟩
  have hw : (w i : N.Algebra) = v (inj (eq.symm i)) := by simp [w, Module.Basis.span_apply]
  refine ⟨K (.inl l) (inj (eq.symm i)), ?_, ?_⟩
  · rw [hw]
    exact (congrFun (hxOf (K'.col (inj (eq.symm i)))) l).symm
  · exact_mod_cast (hK (.inl l) (inj (eq.symm i))).trans (double_budget_le d M hM)

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

private theorem rational_of_exponential_preimage {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (X : FilteredNilmanifold N k) (F₀ : AdaptedIntegralBasis X d)
    (Tᵢ : Subgroup N.G) (Z : Submodule ℝ N.Algebra) (r₀ : ℕ) (w : Module.Basis (Fin r₀) ℝ Z)
    (M M' : ℕ) (hM : 1 ≤ M) (hF₀ : ChartSpec.RationalBasis F₀.basis M) (hMM' : M ≤ M')
    (hZ : (Z : Set N.Algebra) = N.exp ⁻¹' (Tᵢ : Set N.G))
    (hw : ∀ a b, RationalEntryHeightAtMost (F₀.basis.repr (w a : N.Algebra) b) M') :
    IsRationalSubgroup X.lattice Tᵢ := by
  have hlaws := Bch.diffeomorphism N
  have hclosed : IsClosed (Tᵢ : Set N.G) := by
    convert Z.closed_of_finiteDimensional.preimage hlaws.2.2.2.continuous using 1
    ext z
    change z ∈ Tᵢ ↔ N.log z ∈ (Z : Set N.Algebra)
    rw [hZ]
    change z ∈ Tᵢ ↔ N.exp (N.log z) ∈ Tᵢ
    rw [hlaws.2.1]
  have hconnected : IsConnected (Tᵢ : Set N.G) := by
    have heq : N.exp '' (Z : Set N.Algebra) = (Tᵢ : Set N.G) := by
      rw [hZ, Set.image_preimage_eq _ hlaws.2.1.surjective]
    rw [← heq]
    exact (Z.convex.isConnected ⟨0,Z.zero_mem⟩).image _ hlaws.2.2.1.continuous.continuousOn
  obtain ⟨J, hJ, hJexp⟩ := Bch.subgroup N Tᵢ hclosed hconnected
  have hEq : Z = J.toSubmodule := SetLike.coe_injective (hZ.trans hJ.symm)
  let w' := w.map (LinearEquiv.ofEq _ _ hEq)
  have hw' (a b) : RationalEntryHeightAtMost (F₀.basis.repr (w' a : N.Algebra) b)
      M' := hw a b
  obtain ⟨LF, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hN := lowerCentral_trivial LF
  obtain ⟨_, hGrid⟩ := Grids.subgroupGrids.{u,v} k k
  have hM' : 1 ≤ M' := hM.trans hMM'
  have hF' : ChartSpec.RationalBasis F₀.basis M' := by
    intro a b c
    obtain ⟨q, hq, hqM⟩ := hF₀ a b c
    exact ⟨q, hq, hqM.trans (by exact_mod_cast hMM')⟩
  obtain ⟨T', hT', hRat, _⟩ := hGrid N d M' X F₀ J r₀ w' hN hM' hF' hw'
  have hEq' : T' = Tᵢ := SetLike.coe_injective (hT'.trans hJexp)
  exact hEq' ▸ hRat

set_option maxHeartbeats 1000000 in
theorem geometry : geometryStatement.{u,v} := by
  classical
  intro k l
  refine ⟨5, ?_⟩
  intro H G d e m₀ M₀ Y X D B U V Q hk₀ hl₀ F σ hσ M hM hle hD hB S hS T i Tᵢ
  let m := max k l
  let hk : k ≤ m := Nat.le_max_left k l
  let hl : l ≤ m := Nat.le_max_right k l
  let N := productGroup H G
  let P := productGroup Q.R G
  let W₀ := productSpace Y X hk hl
  let A : FiniteModelsSpec.Model.{u,v} k d := ⟨H,Y,D⟩
  let C : FiniteModelsSpec.Model.{u,v} l e := ⟨G,X,B⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨F₀, σ₀, hF₀, hσ₀, _⟩ := VerticalProduct.basis A C hk hl M hMr hD hB
  change AdaptedIntegralBasis W₀ (d + e) at F₀
  change ChartSpec.RationalBasis F₀.basis M at hF₀
  obtain ⟨_, W, r, a, hW, ha⟩ := hS
  obtain ⟨s, _, hs⟩ := F₀.adapted_tail i
  have hr : r ≤ d + e := by
    have hli := a.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have he : r ≤ Q.dim + e := by
      simpa [Module.finrank_eq_card_basis F.basis] using hli.fintype_card_le_finrank
    exact he.trans (Nat.add_le_add_right Q.dim_le e)
  let L : N.Algebra →ₗ[ℝ] P.Algebra := Q.projLie.toLinearMap.prodMap LinearMap.id
  have hEx (z : N.Algebra) : P.exp (L z) =
      (Q.proj.prodMap (MonoidHom.id G.G)) (N.exp z) := by
    change (productGroup Q.R G).exp (L z) =
      (Q.proj.prodMap (MonoidHom.id G.G)) ((productGroup H G).exp z)
    rw [VerticalProduct.exponential, VerticalProduct.exponential]
    exact Prod.ext (Q.proj_exp z.1).symm rfl
  have coords₀ (z : N.Algebra) (i : Fin d ⊕ Fin e) :
      F₀.basis.repr z (σ₀.symm i) =
        Sum.elim (fun j => D.basis.repr z.1 j) (fun j => B.basis.repr z.2 j) i := hσ₀ z i
  have hF₀₁ (j : Fin d) : F₀.basis (σ₀.symm (.inl j)) = ((D.basis j, 0) : N.Algebra) := by
    apply F₀.basis.ext_elem
    intro t
    obtain ⟨t, rfl⟩ := σ₀.symm.surjective t
    rw [coords₀ (D.basis j, 0), Module.Basis.repr_self, Finsupp.single_apply]
    cases t <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hF₀₂ (j : Fin e) : F₀.basis (σ₀.symm (.inr j)) = ((0, B.basis j) : N.Algebra) := by
    apply F₀.basis.ext_elem
    intro t
    obtain ⟨t, rfl⟩ := σ₀.symm.surjective t
    rw [coords₀ (0, B.basis j), Module.Basis.repr_self, Finsupp.single_apply]
    cases t <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hL (j t) : RationalEntryHeightAtMost (F.basis.repr (L (F₀.basis j)) t) M := by
    obtain ⟨j, rfl⟩ := σ₀.symm.surjective j
    obtain ⟨t, rfl⟩ := σ.symm.surjective t
    have hz : RationalEntryHeightAtMost (0 : ℝ) M :=
      ⟨0, by norm_num, by simpa [rationalHeight] using hMr⟩
    have ho : RationalEntryHeightAtMost (1 : ℝ) M :=
      ⟨1, by norm_num, by simpa [rationalHeight] using hMr⟩
    rw [hσ]
    cases j with
    | inl j =>
      rw [hF₀₁]
      cases t with
      | inl t =>
        obtain ⟨a, ha, hab⟩ := Q.proj_height j t
        exact ⟨a, ha, hab.trans (by exact_mod_cast hle)⟩
      | inr t =>
        change RationalEntryHeightAtMost (B.basis.repr 0 t) M
        simpa using hz
    | inr j =>
      rw [hF₀₂]
      cases t with
      | inl t =>
        change RationalEntryHeightAtMost (Q.basis.basis.repr (Q.projLie 0) t) M
        simpa using hz
      | inr t =>
        change RationalEntryHeightAtMost (B.basis.repr (B.basis j) t) M
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs <;> assumption
  let Z := W.comap L ⊓ basisTail (fun j => F₀.basis j) s
  obtain ⟨r₀, w, hw⟩ := preimage_layer_basis F₀.basis F.basis L W a s hM
    (Nat.add_le_add_right Q.dim_le e) hr hL ha
  have hZ : (Z : Set N.Algebra) = N.exp ⁻¹' (Tᵢ : Set N.G) := by
    ext z
    change (L z ∈ W ∧ z ∈ basisTail (fun j => F₀.basis j) s) ↔ _
    change (L z ∈ (W : Set P.Algebra) ∧ z ∈ (basisTail (fun j => F₀.basis j) s : Set N.Algebra)) ↔ _
    rw [hW, ← hs]
    change (P.exp (L z) ∈ S ∧ N.exp z ∈ (Y.layer i).prod (X.layer i)) ↔ _
    rw [hEx]
    rfl
  refine ⟨?_, Z, r₀, w, ?_, ?_, ?_⟩
  · exact rational_of_exponential_preimage W₀ F₀ Tᵢ Z r₀ w M
      (GridsSpec.budget (d+e) M 5) hM hF₀ (by
        unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
        calc
          M ≤ (d + e + 2) * M := by simpa using Nat.mul_le_mul_right M (show 1 ≤ d+e+2 by omega)
          _ ≤ _ := by
            calc
              _ = ((d + e + 2) * M) ^ 1 := (pow_one _).symm
              _ ≤ _ := Nat.pow_le_pow_right (by positivity) (Nat.succ_le_iff.mpr (by positivity))) hZ hw
  · change (Z : Set N.Algebra) = _
    have heq : N.exp = fun z : N.Algebra => (H.exp z.1, G.exp z.2) :=
      funext (VerticalProduct.exponential H G)
    exact hZ.trans (congrArg (fun f : N.Algebra → N.G => f ⁻¹' (Tᵢ : Set N.G)) heq)
  · intro j a
    have h := hw j (σ₀.symm (.inl a))
    rw [coords₀] at h
    exact h
  · intro j a
    have h := hw j (σ₀.symm (.inr a))
    rw [coords₀] at h
    exact h

open private adapted_product from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalProduct

/-- The two component trajectories form a polynomial adapted to the actual
induced filtration of the middle subgroup. -/
theorem adapted_induced_product {H G : NilpotentLieGroup.{u,v}} {k l m d e : ℕ}
    {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
    (hk : k ≤ m) (hl : l ≤ m)
    (b : Module.Basis (Fin d) ℝ H.Algebra) (c : Module.Basis (Fin e) ℝ G.Algebra)
    (S : Subgroup (H.G × G.G)) {M : ℝ} (hS : ProductSubgroupHeight b c S M)
    {f : ℝ → H.G} {g : ℝ → G.G} (hf : Y.IsAdapted f) (hg : X.IsAdapted g)
    (hmem : ∀ t, (f t, g t) ∈ S) :
    ∃ p : (productSpace Y X hk hl).AdaptedPolynomial,
      (∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval p t = (f t, g t)) ∧
      ∀ i : Fin (m + 1), ((productGroup H G).exp (p.coefficient i)) ∈ S ⊓ (Y.layer i).prod (X.layer i) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b', rfl⟩ := hg
  obtain ⟨p, hp⟩ := adapted_product hk hl a b'
  have he (t : ℝ) : FilteredLieGroup.AdaptedPolynomial.eval p t =
      (FilteredLieGroup.AdaptedPolynomial.eval a t, FilteredLieGroup.AdaptedPolynomial.eval b' t) :=
    congrFun hp t
  obtain ⟨W, _, _, hW, _, _⟩ := hS
  let N := productGroup H G
  let W' : Submodule ℝ N.Algebra := W
  have hW' : (W' : Set N.Algebra) = N.exp ⁻¹' (S : Set N.G) := by
    refine hW.trans ?_
    exact congrArg (fun f : N.Algebra → N.G => f ⁻¹' (S : Set N.G))
      (funext (VerticalProduct.exponential H G)).symm
  refine ⟨p, he, fun i => ?_⟩
  exact coefficients_mem_inducedLayer S W' hW' p (fun t => (he t).symm ▸ hmem t) i

end

end LocalUniformity.VerticalPullback

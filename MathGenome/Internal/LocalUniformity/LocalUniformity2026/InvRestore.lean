import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRestore
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupGeometry
import Mathlib.LinearAlgebra.Basis.Prod
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvRestore

open InvRestoreSpec InvPolySpec InvSizeSpec
open scoped BigOperators

noncomputable section

universe u v

variable {N P : NilpotentLieGroup.{u,v}} {k r d m n C : ℕ} {A : ℝ}
  {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}

open private zeroIndex degree_zero_iff eval_at_zero initialized_iff bch_adapted
  negateAdapted eval_negateAdapted Q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
open private exp_zero exp_neg lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private matrixExponent map_parts clear q_mul budget_le heightCap cap_pos cap_le matrix_height_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private conjugation_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem qMono (hA : 2 ≤ A) {D : ℕ} (h : C ≤ D) : Q A C ≤ Q A D :=
  (InvSize.boundsMonotone A C D hA h).2

private theorem heightMono {x s t : ℝ} (h : s ≤ t) :
    RationalEntryHeightAtMost x s → RationalEntryHeightAtMost x t :=
  fun ⟨q, hq, h'⟩ => ⟨q, hq, h'.trans h⟩

private theorem logExp (x : N.Algebra) : N.log (N.exp x) = x :=
  (Bch.diffeomorphism N).1 x

private theorem expLog (x : N.G) : N.exp (N.log x) = x :=
  (Bch.diffeomorphism N).2.1 x

private theorem cutoff (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) :
    N.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨F, _⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  exact lowerCentral_trivial F

private theorem rationalBasis (B : AdaptedIntegralBasis M d)
    (h : B.structureConstantsHeightAtMost (Q A C)) :
    ChartSpec.RationalBasis B.basis (heightCap A C) := by
  intro i j l
  obtain ⟨q, hq, hh⟩ := h i j l
  exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor hh)⟩

/-- A basis of the logarithms of a subgroup is also a basis of a Lie
subalgebra when the subgroup is rational. -/
private theorem subgroupBasis (B : AdaptedIntegralBasis M d) (H : Subgroup N.G)
    (h : B.subgroupHeightAtMost H (Q A C)) :
    ∃ (U : LieSubalgebra ℝ N.Algebra) (l : ℕ)
      (a : Module.Basis (Fin l) ℝ U),
      (U : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C) := by
  obtain ⟨U, hU, _⟩ := Bch.subgroup N H
    (HaarSubgroupGeometry.rationalSubgroup_isClosed M H h.1) h.1.1
  obtain ⟨V, l, a, hV, ha⟩ := h.2
  have hVU : V = U.toSubmodule := SetLike.coe_injective (hV.trans hU.symm)
  exact ⟨U, l, a.map (LinearEquiv.ofEq _ _ hVU), hU, ha⟩

private theorem subgroupHeight (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A)
    (hB : B.structureConstantsHeightAtMost (Q A C)) (H : Subgroup N.G)
    (U : LieSubalgebra ℝ N.Algebra) (l : ℕ) (a : Module.Basis (Fin l) ℝ U)
    (hU : (U : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G))
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C)) :
    B.subgroupHeightAtMost H (Q A C) := by
  obtain ⟨_, hs⟩ := Grids.subgroupGrids.{u,v} k k
  obtain ⟨H₀, h₀, hRat, _⟩ := hs N d _ M B U l a (cutoff N M)
    (cap_pos hA C) (rationalBasis B hB)
    (fun i j => by
      obtain ⟨q, hq, h⟩ := ha i j
      exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor h)⟩)
  have hEq : H₀ = H := by
    ext x
    change x ∈ (H₀ : Set N.G) ↔ x ∈ (H : Set N.G)
    rw [h₀, hU]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨N.log x, by simpa only [Set.mem_preimage, expLog] using hx, expLog x⟩
  exact ⟨hEq ▸ hRat, U.toSubmodule, l, a, hU, ha⟩

private theorem coordinateMatrix (B : Module.Basis (Fin d) ℝ N.Algebra)
    (B' : Module.Basis (Fin m) ℝ P.Algebra) (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hS : ∀ i j, RationalEntryHeightAtMost (B.repr (S (B' i)) j) (Q A C)) :
    ∃ T : Matrix (Fin d) (Fin m) ℚ,
      (∀ j i, (InvSizeSpec.rationalHeight (T j i) : ℝ) ≤ Q A C) ∧
      ∀ z, RatNSpec.realMap T (B'.equivFun z) = B.equivFun (S z) := by
  choose t ht hh using hS
  refine ⟨fun j i => t i j, fun j i => hh i j, fun z => ?_⟩
  funext j
  change (∑ i, (t i j : ℝ) * B'.equivFun z i) = B.equivFun (S z) j
  conv_rhs => rw [← B'.sum_equivFun z]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [ht, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, mul_comm]

private theorem heightOfLinearMap (B : Module.Basis (Fin d) ℝ N.Algebra)
    (B' : Module.Basis (Fin m) ℝ P.Algebra) (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hA : 2 ≤ A) (hm : ControlledCount A C m)
    (hS : ∀ i j, RationalEntryHeightAtMost (B.repr (S (B' i)) j) (Q A C))
    (z : P.Algebra)
    (hz : ∀ i, RationalEntryHeightAtMost (B'.repr z i) (Q A C)) :
    ∀ j, RationalEntryHeightAtMost (B.repr (S z) j) (Q A ((C + 3) * 4)) := by
  obtain ⟨T, hT, hmap⟩ := coordinateMatrix B B' S hS
  choose f hf hh using hz
  let X : Matrix (Fin m) (Fin 1) ℚ := fun i _ => f i
  intro j
  refine ⟨(T * X) j 0, ?_, matrix_height_mul hA (by simpa using hm) T X hT
    (fun i _ => hh i) j 0⟩
  have h := congrFun (hmap z) j
  change (∑ i, (T j i : ℝ) * B'.equivFun z i) = _ at h
  rw [← Module.Basis.equivFun_apply, ← h, Matrix.mul_apply, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul, show X i 0 = f i from rfl,
    hf, Module.Basis.equivFun_apply]

private def liftPolynomial (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hS : ∀ i z, z ∈ Y.lieLayer i → S z ∈ M.lieLayer i)
    (p : AdaptedPolynomial Y.toFilteredLieGroup r) :
    AdaptedPolynomial M.toFilteredLieGroup r :=
  ⟨fun β => S (p.coefficient β), fun β => hS _ _ (p.mem_layer β)⟩

private theorem liftPolynomial_eval (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hS : ∀ i z, z ∈ Y.lieLayer i → S z ∈ M.lieLayer i)
    (p : AdaptedPolynomial Y.toFilteredLieGroup r) (x : Fin r → ℝ) :
    (liftPolynomial S hS p).eval x = N.exp (S (p.logPolynomial x)) := by
  simp only [AdaptedPolynomial.eval, AdaptedPolynomial.logPolynomial, liftPolynomial,
    map_sum, map_smul]

private theorem liftBounds (B : AdaptedIntegralBasis M d) (B' : AdaptedIntegralBasis Y m)
    (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hS : ∀ i z, z ∈ Y.lieLayer i → S z ∈ M.lieLayer i)
    (hA : 2 ≤ A) (hd : ControlledCount A C d) (hm : ControlledCount A C m)
    (h : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (S (B'.basis i)) j) (Q A C))
    (p : AdaptedPolynomial Y.toFilteredLieGroup r) :
    (SmoothAtScale B' A C n p → SmoothAtScale B A (matrixExponent C) n
      (liftPolynomial S hS p)) ∧
    (RationalPolynomial B' A C p → RationalPolynomial B A (matrixExponent C)
      (liftPolynomial S hS p)) := by
  obtain ⟨T, hT, hmap⟩ := coordinateMatrix B.basis B'.basis S h
  have hd' : ControlledCount A C (Fintype.card (Fin d)) := by simpa using hd
  have hm' : ControlledCount A C (Fintype.card (Fin m)) := by simpa using hm
  constructor
  · intro ⟨hn, hp⟩
    refine ⟨hn, fun β j => ?_⟩
    obtain ⟨_, _, _, _, _, _, herr⟩ := map_parts hA hd' hm' T hT 1 (fun _ => 0)
      (B'.basis.equivFun (p.coefficient β)) Nat.one_pos (by simpa using Q_one_le hA C)
      (N := n) (j := totalDegree β.val) (hp β)
    rw [hmap] at herr
    simpa only [Module.Basis.equivFun_apply, liftPolynomial] using herr j
  · rintro ⟨q, hq, hqC, hp⟩
    choose a ha using hp
    -- Fix the common matrix denominator before applying it to any coefficient.
    have hcard : ControlledCount A (C + C) (Fintype.card (Fin d × Fin m)) := by
      change (Fintype.card (Fin d × Fin m) : ℝ) ≤ A ^ (C + C)
      rw [Fintype.card_prod, Nat.cast_mul, pow_add]
      exact mul_le_mul hd' hm' (by positivity) (by positivity)
    obtain ⟨D, t, hD, hDC, ht⟩ := clear hA hcard (fun z : Fin d × Fin m => T z.1 z.2)
      (fun z => (Nat.cast_le.mpr (le_max_right _ _)).trans
        ((hT z.1 z.2).trans (qMono hA (by omega))))
    refine ⟨D * q, Nat.mul_pos hD hq, ?_, fun β j => ?_⟩
    · push_cast
      unfold matrixExponent
      exact (mul_le_mul hDC (hqC.trans (qMono hA (by omega))) (by positivity)
        (Real.exp_nonneg _)).trans (q_mul hA _)
    · refine ⟨∑ i, t (j,i) * a β i, ?_⟩
      have he := congrFun (hmap (p.coefficient β)) j
      change (∑ i, (T j i : ℝ) * B'.basis.repr (p.coefficient β) i) = _ at he
      change ((D * q : ℕ) : ℝ) * B.basis.equivFun (S (p.coefficient β)) j = _
      rw [← he, Finset.mul_sum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrArg (fun x : ℚ => (x : ℝ)) (ht (j,i))
      push_cast at hi ⊢
      rw [hi]
      have hD' : (D : ℝ) ≠ 0 := by positivity
      calc
        (↑D * ↑q : ℝ) * (↑(t (j,i)) / ↑D * B'.basis.repr (p.coefficient β) i) =
            (t (j,i) : ℝ) * ((q : ℝ) * B'.basis.repr (p.coefficient β) i) := by field_simp
        _ = _ := by rw [ha]

/-- Split the logarithmic preimage as the kernel and the section of the middle algebra. -/
private def preimageEquiv (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
    (S : P.Algebra →ₗ[ℝ] N.Algebra) (hS : Function.RightInverse S L)
    (V : LieSubalgebra ℝ P.Algebra) :
    (L.toLinearMap.ker × V) ≃ₗ[ℝ] V.comap L where
  toFun z := ⟨(z.1 : N.Algebra) + S z.2, by
    change L ((z.1 : N.Algebra) + S z.2) ∈ V
    rw [map_add, show L z.1 = 0 from z.1.property, zero_add, hS]
    exact z.2.property⟩
  invFun z := (⟨(z : N.Algebra) - S (L z), by
    change L ((z : N.Algebra) - S (L z)) = 0
    rw [map_sub, hS, sub_self]⟩, ⟨L z, z.property⟩)
  left_inv z := by
    have hz : L ((z.1 : N.Algebra) + S z.2) = z.2 := by
      rw [map_add, show L z.1 = 0 from z.1.property, zero_add, hS]
    apply Prod.ext
    · apply Subtype.ext
      change (z.1 : N.Algebra) + S z.2 - S (L ((z.1 : N.Algebra) + S z.2)) = z.1
      rw [hz, add_sub_cancel_right]
    · exact Subtype.ext hz
  right_inv z := Subtype.ext (sub_add_cancel _ _)
  map_add' z w := Subtype.ext (by
    change ((z.1 : N.Algebra) + (w.1 : N.Algebra)) + S ((z.2 : P.Algebra) + (w.2 : P.Algebra)) =
      ((z.1 : N.Algebra) + S z.2) + ((w.1 : N.Algebra) + S w.2)
    rw [map_add]
    abel)
  map_smul' c z := Subtype.ext (by
    change c • (z.1 : N.Algebra) + S (c • (z.2 : P.Algebra)) =
      c • ((z.1 : N.Algebra) + S z.2)
    rw [map_smul, smul_add])

private theorem preimageHeight (B : AdaptedIntegralBasis M d)
    (B' : AdaptedIntegralBasis Y m) (hA : 2 ≤ A) (hm : ControlledCount A C m)
    (hB : B.structureConstantsHeightAtMost (Q A C)) (π : N.G →* P.G)
    (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) (S : P.Algebra →ₗ[ℝ] N.Algebra)
    (hπ : ∀ z, π (N.exp z) = P.exp (L z)) (hS : Function.RightInverse S L)
    (hSc : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (S (B'.basis i)) j) (Q A C))
    {e : ℕ} (a : Module.Basis (Fin e) ℝ L.toLinearMap.ker)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C))
    (H : Subgroup P.G) (hH : B'.subgroupHeightAtMost H (Q A C)) :
    B.subgroupHeightAtMost (H.comap π) (Q A ((C + 3) * 4)) := by
  obtain ⟨V, l, b, hV, hb⟩ := subgroupBasis B' H hH
  let U := V.comap L
  let E := preimageEquiv L S hS V
  let t : Module.Basis (Fin e ⊕ Fin l) ℝ U := (a.prod b).map E
  have ht : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (t i : N.Algebra) j)
      (Q A ((C + 3) * 4)) := by
    intro i j
    rcases i with i | i
    · simpa [t, E, preimageEquiv] using heightMono (qMono hA (show C ≤ (C + 3) * 4 by omega)) (ha i j)
    · simpa [t, E, preimageEquiv] using heightOfLinearMap B.basis B'.basis S hA hm hSc
        (b i : P.Algebra) (hb i) j
  let f := Fintype.equivFin (Fin e ⊕ Fin l)
  refine subgroupHeight B hA ?_ (H.comap π) U _ (t.reindex f) ?_ ?_
  · intro i j l
    exact heightMono (qMono hA (by omega)) (hB i j l)
  · ext z
    change L z ∈ (V : Set P.Algebra) ↔ π (N.exp z) ∈ H
    rw [hV, hπ]
    rfl
  · intro i j
    simpa using ht (f.symm i) j

private theorem smoothMono (B : AdaptedIntegralBasis M d) {D : ℕ}
    (hA : 2 ≤ A) (hCD : C ≤ D) {p : AdaptedPolynomial M.toFilteredLieGroup r}
    (h : SmoothAtScale B A C n p) : SmoothAtScale B A D n p :=
  ⟨h.1, fun i j => (h.2 i j).trans (div_le_div_of_nonneg_right (qMono hA hCD) (by positivity))⟩

private theorem rationalMono (B : AdaptedIntegralBasis M d) {D : ℕ}
    (hA : 2 ≤ A) (hCD : C ≤ D) {p : AdaptedPolynomial M.toFilteredLieGroup r}
    (h : RationalPolynomial B A C p) : RationalPolynomial B A D p :=
  match h with
  | ⟨q, hq, hqC, hp⟩ => ⟨q, hq, hqC.trans (qMono hA hCD), hp⟩

theorem liftCentralQuotient : quotientLiftStatement.{u,v} := by
  intro k r C
  let D := matrixExponent C
  refine ⟨D, ?_⟩
  intro N P M Y d m n B B' A π L S e a T T' ξ ξ' g hA hd hm hB _ hπ hSL hS hSc ha
    hT hξ H' ε' p' γ' hH hε hγ hg hp hfreq hinit
  have hm' : ControlledCount A C m := (Nat.cast_le.mpr hm).trans hd
  let ε := liftPolynomial S hS ε'
  let γ := liftPolynomial S hS γ'
  have hmap (p : AdaptedPolynomial Y.toFilteredLieGroup r) (x : Fin r → ℝ) :
      π ((liftPolynomial S hS p).eval x) = p.eval x := by
    rw [liftPolynomial_eval, hπ, hSL]
    rfl
  obtain ⟨w, _, hw⟩ := bch_adapted (negateAdapted ε) g
  obtain ⟨p, _, hu⟩ := bch_adapted w (negateAdapted γ)
  have hres x : p.eval x = (ε.eval x)⁻¹ * g.eval x * (γ.eval x)⁻¹ := by
    rw [hu, hw, eval_negateAdapted, eval_negateAdapted]
  have hD : (C + 3) * 4 ≤ D := by dsimp [D, matrixExponent]; omega
  have hpre := preimageHeight B B' hA hm' hB π L S hπ hSL hSc a ha H' hH
  refine ⟨ε, p, γ, ⟨hpre.1, ?_⟩, (liftBounds B B' S hS hA hd hm' hSc ε').1 hε,
    (liftBounds (n := n) B B' S hS hA hd hm' hSc γ').2 hγ, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨V, l, b, hV, hb⟩ := hpre.2
    exact ⟨V, l, b, hV, fun i j => heightMono (qMono hA hD) (hb i j)⟩
  · intro x
    rw [hres]
    group
  · intro x
    change π (p.eval x) ∈ H'
    rw [hres, map_mul, map_mul, map_inv, map_inv, hg]
    change ((π ((liftPolynomial S hS ε').eval x))⁻¹ * _ *
      (π ((liftPolynomial S hS γ').eval x))⁻¹) ∈ H'
    rw [hmap, hmap]
    simpa [mul_assoc] using hp x
  · intro Z hZ
    let Z' : T' := ⟨L (Z : N.Algebra), hT Z⟩
    have hh : P.exp (Z' : P.Algebra) ∈ H' := by
      change π (N.exp (Z : N.Algebra)) ∈ H' at hZ
      rwa [hπ] at hZ
    exact (hξ Z Z' rfl).trans (hfreq Z' hh)
  · intro hg₀
    obtain ⟨hε₀, _, hγ₀⟩ := hinit hg₀
    have hzero (p : AdaptedPolynomial Y.toFilteredLieGroup r) (h : p.eval 0 = 1) :
        (liftPolynomial S hS p).eval 0 = 1 := by
      apply (initialized_iff _).mpr
      change S (p.coefficient (zeroIndex r k)) = 0
      rw [(initialized_iff p).mp h, map_zero]
    have h₁ : ε.eval 0 = 1 := hzero ε' hε₀
    have h₂ : γ.eval 0 = 1 := hzero γ' hγ₀
    exact ⟨h₁, by simp only [hres, h₁, h₂, hg₀, inv_one, mul_one], h₂⟩

private def LogSize (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ) (g : N.G) : Prop :=
  ∀ j, |B.basis.repr (N.log g) j| ≤ Q A C

private def LogDen (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ) (g : N.G) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C ∧
    ∀ j, ∃ z : ℤ, (q : ℝ) * B.basis.repr (N.log g) j = (z : ℝ)

private theorem sizeMono (B : AdaptedIntegralBasis M d) {D : ℕ} {g : N.G}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : LogSize B A C g) : LogSize B A D g :=
  fun j => (h j).trans (qMono hA hCD)

private theorem denMono (B : AdaptedIntegralBasis M d) {D : ℕ} {g : N.G}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : LogDen B A C g) : LogDen B A D g :=
  match h with
  | ⟨q, hq, hqC, hp⟩ => ⟨q, hq, hqC.trans (qMono hA hCD), hp⟩

private theorem sizeZero (B : AdaptedIntegralBasis M d) {p : AdaptedPolynomial M.toFilteredLieGroup r}
    (h : SmoothAtScale B A C n p) : LogSize B A C (p.eval 0) := by
  intro j
  rw [eval_at_zero, logExp]
  simpa [zeroIndex, totalDegree] using h.2 (zeroIndex r k) j

private theorem denZero (B : AdaptedIntegralBasis M d) {p : AdaptedPolynomial M.toFilteredLieGroup r}
    (h : RationalPolynomial B A C p) : LogDen B A C (p.eval 0) := by
  obtain ⟨q, hq, hqC, hp⟩ := h
  exact ⟨q, hq, hqC, fun j => by simpa only [eval_at_zero, logExp] using hp (zeroIndex r k) j⟩

private def constant (F : FilteredLieGroup N k) (r : ℕ) (g : N.G) :
    AdaptedPolynomial F r := by
  classical
  refine ⟨fun β => if β = zeroIndex r k then N.log g else 0, ?_⟩
  intro β
  split_ifs with h
  · rw [(degree_zero_iff β).mpr h]
    change N.exp (N.log g) ∈ F.layer 0
    simp [F.layer_zero]
  · change N.exp 0 ∈ F.layer _
    rw [exp_zero Bch.integerPower]
    exact (F.layer _).one_mem

private theorem constant_eval (F : FilteredLieGroup N k) (g : N.G) (x : Fin r → ℝ) :
    (constant F r g).eval x = g := by
  classical
  unfold AdaptedPolynomial.eval AdaptedPolynomial.logPolynomial
  rw [Finset.sum_eq_single (zeroIndex r k)]
  · simp only [constant]
    rw [show monomial (zeroIndex r k).val x = 1 by simp [monomial, zeroIndex],
      one_smul, ite_true, expLog]
  · intro β _ hβ
    simp [constant, hβ]
  · simp

private theorem constant_smooth (B : AdaptedIntegralBasis M d) (hn : 0 < n) (g : N.G)
    (h : LogSize B A C g) : SmoothAtScale B A C n (constant M.toFilteredLieGroup r g) := by
  refine ⟨hn, fun β j => ?_⟩
  by_cases hβ : β = zeroIndex r k
  · subst β
    simp only [constant]
    simpa [zeroIndex, totalDegree] using h j
  · simp [constant, hβ, le_of_lt (show 0 < Q A C / (n : ℝ)^totalDegree β.val by
      unfold Q; positivity)]

private theorem constant_rational (B : AdaptedIntegralBasis M d) (g : N.G)
    (h : LogDen B A C g) : RationalPolynomial B A C (constant M.toFilteredLieGroup r g) := by
  obtain ⟨q, hq, hqC, hp⟩ := h
  refine ⟨q, hq, hqC, fun β j => ?_⟩
  by_cases hβ : β = zeroIndex r k
  · simpa [constant, hβ] using hp j
  · exact ⟨0, by simp [constant, hβ]⟩

private theorem logInv (g : N.G) : N.log g⁻¹ = -N.log g := by
  rw [← logExp (-N.log g), exp_neg Bch.diffeomorphism Bch.integerPower, expLog]

private theorem sizeInv (B : AdaptedIntegralBasis M d) {g : N.G}
    (h : LogSize B A C g) : LogSize B A C g⁻¹ := by
  intro j
  simpa only [logInv, map_neg, Finsupp.neg_apply, abs_neg] using h j

private theorem denInv (B : AdaptedIntegralBasis M d) {g : N.G}
    (h : LogDen B A C g) : LogDen B A C g⁻¹ := by
  obtain ⟨q, hq, hqC, hp⟩ := h
  refine ⟨q, hq, hqC, fun j => ?_⟩
  obtain ⟨z, hz⟩ := hp j
  exact ⟨-z, by rw [logInv, map_neg, Finsupp.neg_apply, mul_neg, hz, Int.cast_neg]⟩

private theorem sizeOfHeight (B : AdaptedIntegralBasis M d) (g : N.G)
    (h : ∀ j, RationalEntryHeightAtMost (B.basis.repr (N.log g) j) (Q A C)) :
    LogSize B A C g := by
  intro j
  obtain ⟨q, hq, h'⟩ := h j
  rw [← hq, ← Real.norm_eq_abs]
  exact (rational_norm_le_height q).trans h'

private theorem denOfHeight (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (g : N.G)
    (h : ∀ j, RationalEntryHeightAtMost (B.basis.repr (N.log g) j) (Q A C)) :
    LogDen B A ((C + 3) * 4) g := by
  choose q hq hh using h
  obtain ⟨D, z, hD, hDC, hz⟩ := clear hA (by simpa using hd : ControlledCount A C (Fintype.card (Fin d)))
    q (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hh i))
  refine ⟨D, hD, hDC, fun j => ⟨z j, ?_⟩⟩
  have he := congrArg (fun x : ℚ => (x : ℝ)) (hz j)
  push_cast at he
  rw [← hq j, he, ← mul_div_assoc, mul_comm (D : ℝ), mul_div_cancel_right₀ _ (by positivity)]

open private height_divInt_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

private theorem heightOfSizeDen (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A) {g : N.G}
    (hs : LogSize B A C g) (hq : LogDen B A C g) :
    ∀ j, RationalEntryHeightAtMost (B.basis.repr (N.log g) j) (Q A (C + 1)) := by
  obtain ⟨q, hq, hqC, h⟩ := hq
  intro j
  obtain ⟨z, hz⟩ := h j
  have hq' : (q : ℝ) ≠ 0 := by positivity
  refine ⟨Rat.divInt z (q : ℤ), ?_, ?_⟩
  · rw [Rat.cast_divInt, Int.cast_natCast]
    exact (div_eq_iff hq').mpr (by rw [mul_comm]; exact hz.symm)
  · refine (Nat.cast_le.mpr (height_divInt_le (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne'))).trans ?_
    rw [Nat.cast_max, Int.natAbs_natCast]
    apply max_le
    · rw [show (z.natAbs : ℝ) = |(z : ℝ)| by rw [Nat.cast_natAbs, Int.cast_abs],
        ← hz, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul hqC (hs j) (abs_nonneg _) (Real.exp_nonneg _)).trans (q_mul hA C)
    · exact hqC.trans (qMono hA (Nat.le_succ C))

private theorem boundedPointProducts (k C : ℕ) : ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) {d : ℕ}
      (B : AdaptedIntegralBasis M d) {A : ℝ},
      2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      ∀ g h : N.G,
        (LogSize B A C g → LogSize B A C h → LogSize B A D (g * h)) ∧
        (LogDen B A C g → LogDen B A C h → LogDen B A D (g * h)) := by
  obtain ⟨D, hD⟩ := InvOutside.products.{u,v} k 0 C
  refine ⟨D, fun N M d B A hA hd hB g h => ?_⟩
  have hp := hD N M d 1 B A (constant M.toFilteredLieGroup 0 g)
    (constant M.toFilteredLieGroup 0 h) hA hd hB
  constructor
  · intro hg hh
    obtain ⟨p, hp, hs⟩ := hp.1 (constant_smooth B Nat.one_pos g hg)
      (constant_smooth B Nat.one_pos h hh)
    have he := hp 0
    simp only [constant_eval] at he
    exact he ▸ sizeZero B hs
  · intro hg hh
    obtain ⟨p, hp, hs⟩ := hp.2 (constant_rational B g hg) (constant_rational B h hh)
    have he := hp 0
    simp only [constant_eval] at he
    exact he ▸ denZero B hs

private theorem latticeReduction (k C : ℕ) : ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) {d : ℕ}
      (B : AdaptedIntegralBasis M d) {A : ℝ} (J : Subgroup N.G),
      2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      B.subgroupHeightAtMost J (Q A C) →
      ∀ g ∈ J, ∃ a γ : N.G, a ∈ J ∧ γ ∈ J ⊓ M.lattice ∧ g = a * γ ∧
        LogSize B A D a ∧ LogDen B A D γ := by
  obtain ⟨G, hG⟩ := GridsSubgroup.subgroupGrids.{u,v} k k
  obtain ⟨G', hG'⟩ := Grids.ambientGrids.{u,v} k k
  let E := max C (max ((C + 3) * (3 * G + 1)) ((C + 3) * (3 * G' + 1)))
  let F := (E + 3) * 4
  let D := max E (matrixExponent F)
  refine ⟨D, ?_⟩
  intro N M d B A J hA hd hB hJ g hg
  have hCE : C ≤ E := le_max_left _ _
  have hEF : E ≤ F := by dsimp [F]; omega
  let R := heightCap A C
  have hR : 1 ≤ R := cap_pos hA C
  have hb := rationalBasis B hB
  obtain ⟨U, l, a, hU, ha⟩ := subgroupBasis B J hJ
  obtain ⟨J₀, hJ₀, _, _, _, P, Y, f, L, b, _, _, _, _, hl,
    hfexp, hlat, _, _, _, hinc, _, _, _, _, _, B', _, hchange, _, hbox⟩ :=
    hG N d R M B U l a (cutoff N M) hR hb (fun i j => by
      obtain ⟨q, hq, hh⟩ := ha i j
      exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor hh)⟩)
  have hJE : J₀ = J := by
    ext x
    change x ∈ (J₀ : Set N.G) ↔ x ∈ (J : Set N.G)
    rw [hJ₀, hU]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨N.log x, by simpa only [Set.mem_preimage, expLog] using hx, expLog x⟩
  subst J₀
  let incl := U.toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap
  have hGbound : (GridsSpec.budget d R G : ℝ) ≤ Q A E :=
    (budget_le hA hd hR (cap_le A C) G).trans (qMono hA (by dsimp [E]; omega))
  have hlE : ControlledCount A E l :=
    (Nat.cast_le.mpr hl).trans (hd.trans (InvSize.boundsMonotone A C E hA hCE).1)
  have hcoords i j : RationalEntryHeightAtMost
      (B.basis.repr (incl (B'.basis i)) j) (Q A F) :=
    heightOfLinearMap B.basis b incl hA hlE
      (fun i j => heightMono hGbound (hinc i j)) (B'.basis i)
      (fun j => heightMono hGbound (hchange.1 i j)) j
  let y := f.symm ⟨g, hg⟩
  obtain ⟨t, ht, htq⟩ := hbox.1.2.2 (show (QuotientGroup.mk y : Y.Quotient) ∈ Set.univ from trivial)
  let z := orderedExponential (fun j => B'.basis j) t
  have hzy : z⁻¹ * y ∈ Y.lattice := QuotientGroup.eq.mp htq
  let a₀ : N.G := f z
  let γ : N.G := f (z⁻¹ * y)
  have hγJ : γ ∈ J := (f _).property
  have hγlat : γ ∈ M.lattice := by
    have hm : f (z⁻¹ * y) ∈ Y.lattice.map f.toMonoidHom := ⟨_, hzy, rfl⟩
    rw [hlat] at hm
    exact hm
  have hga : g = a₀ * γ := by
    change g = (f z : N.G) * (f (z⁻¹ * y) : N.G)
    rw [← Subgroup.coe_mul, ← map_mul, mul_inv_cancel_left, show f y = ⟨g, hg⟩ from f.apply_symm_apply _]
  have hloga : N.log a₀ = incl (P.log z) := by
    have hh : (f z : N.G) = N.exp (incl (P.log z)) := by
      have he := hfexp (P.log z)
      rw [expLog] at he
      exact he
    rw [show a₀ = (f z : N.G) from rfl, hh, logExp]
  have hsz := hbox.2 t ht
  obtain ⟨T, hT, hmap⟩ := coordinateMatrix B.basis B'.basis incl hcoords
  have hdF : ControlledCount A F d := hd.trans (InvSize.boundsMonotone A C F hA (hCE.trans hEF)).1
  have hlF : ControlledCount A F l := hlE.trans (InvSize.boundsMonotone A E F hA hEF).1
  obtain ⟨_, _, _, _, _, _, hs⟩ := map_parts hA
    (by simpa using hdF : ControlledCount A F (Fintype.card (Fin d)))
    (by simpa using hlF : ControlledCount A F (Fintype.card (Fin l)))
    T hT 1 (fun _ => 0) (B'.basis.equivFun (P.log z)) Nat.one_pos
    (by simpa using Q_one_le hA F) (N := 1) (j := 0) (fun j => by
      simp only [pow_zero, div_one]
      have hh : |B'.basis.equivFun (P.log z) j| ≤ ‖ChartSpec.logCoords B'.basis z‖ := by
        simpa only [ChartSpec.logCoords, Module.Basis.equivFun_apply, Real.norm_eq_abs]
          using norm_le_pi_norm (ChartSpec.logCoords B'.basis z) j
      exact (hh.trans hsz).trans (hGbound.trans (qMono hA hEF)))
  have hsa : LogSize B A (matrixExponent F) a₀ := by
    intro j
    rw [hloga]
    rw [hmap] at hs
    simpa only [Module.Basis.equivFun_apply, pow_zero, div_one] using hs j
  obtain ⟨_, q, _, hq, hGrid, hGrid'⟩ := hG' N d R M B (cutoff N M) hR hb
  refine ⟨a₀, γ, (f z).property, ⟨hγJ, hγlat⟩, hga, sizeMono B hA (le_max_right _ _) hsa, ?_⟩
  exact ⟨q, hGrid.1, (Nat.cast_le.mpr hq).trans
    ((budget_le hA hd hR (cap_le A C) G').trans (qMono hA (by dsimp [D,E]; omega))),
    hGrid' γ hγlat⟩

private def adjointEquiv (b : N.G) : N.Algebra ≃ₗ[ℝ] N.Algebra where
  __ := (ExpDerivative.adjoint N b).toLinearMap
  invFun := ExpDerivative.adjoint N b⁻¹
  left_inv z := by
    change ExpDerivative.adjoint N b⁻¹ (ExpDerivative.adjoint N b z) = z
    rw [← ContinuousLinearMap.comp_apply, ← ExpDerivative.adjoint_mul, inv_mul_cancel,
      ExpDerivative.adjoint_one]
    rfl
  right_inv z := by
    change ExpDerivative.adjoint N b (ExpDerivative.adjoint N b⁻¹ z) = z
    rw [← ContinuousLinearMap.comp_apply, ← ExpDerivative.adjoint_mul, mul_inv_cancel,
      ExpDerivative.adjoint_one]
    rfl

private theorem centralConjugation (M : FilteredNilmanifold N k) (b : N.G)
    (Z : N.Algebra) (hZ : ∀ X : N.Algebra, ⁅Z, X⁆ = 0) :
    b * N.exp Z * b⁻¹ = N.exp Z := by
  have hcut : N.lowerCentral (k + 1 + 1) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← cutoff N M]
    exact LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra (by omega)
  have had : (LieAlgebra.ad ℝ N.Algebra (N.log b)) Z = 0 := by
    change ⁅N.log b, Z⁆ = 0
    rw [← lie_skew, hZ, neg_zero]
  rw [conjugation_exp]
  congr 1
  have hf := ExpDerivative.adjointExponential N (k + 1) hcut (N.log b) Z
  change ExpDerivative.adjoint N (N.exp (N.log b)) Z = _ at hf
  rw [expLog] at hf
  rw [hf, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ, Module.End.mul_apply, had, map_zero, smul_zero]
  · simp

private theorem conjugateHeight (k C : ℕ) : ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) {d : ℕ}
      (B : AdaptedIntegralBasis M d) {A : ℝ} (J : Subgroup N.G) (b : N.G),
      2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      B.subgroupHeightAtMost J (Q A C) → LogSize B A C b → LogDen B A C b →
      B.subgroupHeightAtMost (J.comap (MulAut.conj b).toMonoidHom) (Q A D) := by
  let E := (C + 3) * 4
  obtain ⟨F₀, hF⟩ := boundedPointProducts.{u,v} k E
  let F := max E F₀
  obtain ⟨G₀, hG⟩ := boundedPointProducts.{u,v} k F
  let G := max F G₀
  let D := G + 1
  refine ⟨D, ?_⟩
  intro N M d B A J b hA hd hB hJ hbs hbd
  have hCE : C ≤ E := by dsimp [E]; omega
  have hEF : E ≤ F := le_max_left _ _
  have hFG : F ≤ G := le_max_left _ _
  have hCD : C ≤ D := hCE.trans (hEF.trans (hFG.trans (Nat.le_succ _)))
  have count_mono {T : ℕ} (h : C ≤ T) : ControlledCount A T d :=
    hd.trans (InvSize.boundsMonotone A C T hA h).1
  have basis_mono {T : ℕ} (h : C ≤ T) : B.structureConstantsHeightAtMost (Q A T) :=
    fun i j l => heightMono (qMono hA h) (hB i j l)
  have mulF := hF N M B hA (count_mono hCE) (basis_mono hCE)
  have mulG := hG N M B hA (count_mono (hCE.trans hEF)) (basis_mono (hCE.trans hEF))
  obtain ⟨U, l, a, hU, ha⟩ := subgroupBasis B J hJ
  let H := J.comap (MulAut.conj b).toMonoidHom
  have heq (x : N.G) : x ∈ H ↔ b * x * b⁻¹ ∈ J := Iff.rfl
  have hclosed : IsClosed (H : Set N.G) :=
    (HaarSubgroupGeometry.rationalSubgroup_isClosed M J hJ.1).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hconn : IsConnected (H : Set N.G) := by
    have himage : (H : Set N.G) = (fun x => b⁻¹ * x * b) '' (J : Set N.G) := by
      ext x
      constructor
      · intro hx
        exact ⟨b * x * b⁻¹, (heq x).mp hx, by group⟩
      · rintro ⟨y, hy, rfl⟩
        change b * (b⁻¹ * y * b) * b⁻¹ ∈ J
        rw [show b * (b⁻¹ * y * b) * b⁻¹ = y by group]
        exact hy
    rw [himage]
    exact hJ.1.1.image _ (((continuous_const.mul continuous_id).mul continuous_const).continuousOn)
  obtain ⟨V, hV, _⟩ := Bch.subgroup N H hclosed hconn
  let I := adjointEquiv (N := N) b⁻¹
  have hIE (x : N.Algebra) : N.exp (I x) = b⁻¹ * N.exp x * b := by
    change N.exp (ExpDerivative.adjoint N b⁻¹ x) = _
    rw [← conjugation_exp, inv_inv]
  have hUV : U.toSubmodule.map I.toLinearMap = V.toSubmodule := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change I x ∈ (V : Set N.Algebra)
      rw [hV, Set.mem_preimage, hIE]
      change b * (b⁻¹ * N.exp x * b) * b⁻¹ ∈ J
      rw [show b * (b⁻¹ * N.exp x * b) * b⁻¹ = N.exp x by group]
      change x ∈ (U : Set N.Algebra) at hx
      rwa [hU] at hx
    · intro hz
      refine ⟨I.symm z, ?_, I.apply_symm_apply z⟩
      change I.symm z ∈ (U : Set N.Algebra)
      change z ∈ (V : Set N.Algebra) at hz
      rw [hU, Set.mem_preimage]
      rw [hV, Set.mem_preimage] at hz
      change b * N.exp z * b⁻¹ ∈ J at hz
      have hk := hIE (I.symm z)
      rw [I.apply_symm_apply] at hk
      rw [hk, show b * (b⁻¹ * N.exp (I.symm z) * b) * b⁻¹ = N.exp (I.symm z) by group] at hz
      exact hz
  let a' : Module.Basis (Fin l) ℝ V :=
    a.map ((I.submoduleMap U.toSubmodule).trans (LinearEquiv.ofEq _ _ hUV))
  refine subgroupHeight B hA (basis_mono hCD) H V l a' hV (fun i j => ?_)
  change RationalEntryHeightAtMost (B.basis.repr (I (a i : N.Algebra)) j) (Q A D)
  let x := N.exp (a i : N.Algebra)
  have hx (j : Fin d) : RationalEntryHeightAtMost (B.basis.repr (N.log x) j) (Q A C) := by
    simpa only [x, logExp] using ha i j
  have hxs := sizeMono B hA hCE (sizeOfHeight B x hx)
  have hxd := denOfHeight B hA hd x hx
  have hbs := sizeMono B hA hCE hbs
  have hbd := denMono B hA hCE hbd
  have s₁ := sizeMono B hA (le_max_right E F₀) ((mulF b⁻¹ x).1 (sizeInv B hbs) hxs)
  have d₁ := denMono B hA (le_max_right E F₀) ((mulF b⁻¹ x).2 (denInv B hbd) hxd)
  have s₂ := sizeMono B hA (le_max_right F G₀) ((mulG (b⁻¹ * x) b).1 s₁
    (sizeMono B hA hEF hbs))
  have d₂ := denMono B hA (le_max_right F G₀) ((mulG (b⁻¹ * x) b).2 d₁
    (denMono B hA hEF hbd))
  rw [← logExp (I (a i : N.Algebra)), hIE]
  exact heightOfSizeDen B hA s₂ d₂ j

theorem restoreInitial : restoreInitialStatement.{u,v} := by
  intro k r C
  obtain ⟨E₀, hbox⟩ := latticeReduction.{u,v} k C
  let E := max C E₀
  obtain ⟨F₀, hmul⟩ := boundedPointProducts.{u,v} k E
  let F := max E F₀
  obtain ⟨G, hconj⟩ := conjugateHeight.{u,v} k F
  obtain ⟨P, hprod⟩ := InvOutside.products.{u,v} k r C
  let D := max (F + 1) (max G P)
  refine ⟨D, ?_⟩
  intro N M d n B A J u e₀ v r₁ hA hd hB hJ he hr hu hfac hv
  have hCE : C ≤ E := le_max_left _ _
  have hEF : E ≤ F := le_max_left _ _
  have hCF : C ≤ F := hCE.trans hEF
  have hFD : F ≤ D := (Nat.le_succ F).trans (le_max_left _ _)
  have count_mono {T : ℕ} (h : C ≤ T) : ControlledCount A T d :=
    hd.trans (InvSize.boundsMonotone A C T hA h).1
  have basis_mono {T : ℕ} (h : C ≤ T) : B.structureConstantsHeightAtMost (Q A T) :=
    fun i j l => heightMono (qMono hA h) (hB i j l)
  obtain ⟨a, γ₀, haJ, hγJ, hγ, has, hγd⟩ := hbox N M B J hA hd hB hJ _ (hv 0)
  let b := γ₀ * r₁.eval 0
  have hb' : b = (e₀.eval 0 * a)⁻¹ := by
    have h := (hfac 0).symm.trans hu
    rw [hγ] at h
    apply eq_inv_of_mul_eq_one_right
    simpa [b, mul_assoc] using h
  have hm := hmul N M B hA (count_mono hCE) (basis_mono hCE)
  -- Use the bounded factors for size and the outer lattice grid for the denominator.
  have hbs : LogSize B A F b := by
    rw [hb']
    exact sizeInv B (sizeMono B hA (le_max_right E F₀) ((hm (e₀.eval 0) a).1
      (sizeMono B hA hCE (sizeZero B he)) (sizeMono B hA (le_max_right _ _) has)))
  have hbd : LogDen B A F b :=
    denMono B hA (le_max_right E F₀) ((hm γ₀ (r₁.eval 0)).2
      (denMono B hA (le_max_right _ _) hγd) (denMono B hA hCE (denZero B hr)))
  let H := J.comap (MulAut.conj b).toMonoidHom
  have hJF : B.subgroupHeightAtMost J (Q A F) := by
    obtain ⟨hRat, V, l, a, hV, ha⟩ := hJ
    exact ⟨hRat, V, l, a, hV, fun i j => heightMono (qMono hA hCF) (ha i j)⟩
  have hH := hconj N M B J b hA (count_mono hCF) (basis_mono hCF) hJF hbs hbd
  -- The two outside corrections simplify to inverses of the original initial values.
  obtain ⟨e, heval, hes⟩ := (hprod N M d n B A e₀
    (constant M.toFilteredLieGroup r (e₀.eval 0)⁻¹) hA hd hB).1 he
    (constant_smooth B he.1 _ (sizeInv B (sizeZero B he)))
  obtain ⟨γ, hγeval, hγr⟩ := (hprod N M d n B A
    (constant M.toFilteredLieGroup r (r₁.eval 0)⁻¹) r₁ hA hd hB).2
    (constant_rational B _ (denInv B (denZero B hr))) hr
  let ca := constant M.toFilteredLieGroup r (b⁻¹ * a⁻¹)
  let cb := constant M.toFilteredLieGroup r (γ₀⁻¹ * b)
  obtain ⟨w, _, hw⟩ := bch_adapted ca v
  obtain ⟨p, _, hp⟩ := bch_adapted w cb
  have hleft : a * b = (e₀.eval 0)⁻¹ := by rw [hb']; group
  have hright : b⁻¹ * γ₀ = (r₁.eval 0)⁻¹ := by dsimp [b]; group
  have he' x : e.eval x = e₀.eval x * a * b := by
    rw [heval, constant_eval, ← hleft, mul_assoc]
  have hp' x : p.eval x = b⁻¹ * a⁻¹ * v.eval x * γ₀⁻¹ * b := by
    rw [hp, hw]
    simp only [ca, cb, constant_eval, mul_assoc]
  have hγ' x : γ.eval x = b⁻¹ * γ₀ * r₁.eval x := by
    rw [hγeval, constant_eval, hright]
  have hGD : G ≤ D := (le_max_left G P).trans (le_max_right _ _)
  have hPD : P ≤ D := (le_max_right G P).trans (le_max_right _ _)
  refine ⟨a, γ₀, b, e, p, γ, haJ, hγJ, hγ,
    sizeMono B hA ((le_max_right C E₀).trans (hEF.trans hFD)) has, rfl, hb',
    fun j => heightMono (qMono hA (le_max_left _ _)) (heightOfSizeDen B hA hbs hbd j),
    ⟨hH.1, ?_⟩, ?_, smoothMono B hA hPD hes, rationalMono B hA hPD hγr,
    fun x => ⟨he' x, hp' x, hγ' x⟩, ?_, ?_, ?_⟩
  · obtain ⟨V, l, a, hV, ha⟩ := hH.2
    exact ⟨V, l, a, hV, fun i j => heightMono (qMono hA hGD) (ha i j)⟩
  · intro Z hZ
    change b * N.exp Z * b⁻¹ ∈ J ↔ N.exp Z ∈ J
    rw [centralConjugation M b Z hZ]
  · intro x
    rw [hfac, he', hp', hγ']
    group
  · intro x
    change b * p.eval x * b⁻¹ ∈ J
    rw [hp', show b * (b⁻¹ * a⁻¹ * v.eval x * γ₀⁻¹ * b) * b⁻¹ =
      a⁻¹ * v.eval x * γ₀⁻¹ by group]
    exact J.mul_mem (J.mul_mem (J.inv_mem haJ) (hv x)) (J.inv_mem hγJ.1)
  · refine ⟨?_, ?_, ?_⟩
    · rw [he', mul_assoc, hleft, mul_inv_cancel]
    · rw [hp', hγ]
      group
    · rw [hγ', hright, inv_mul_cancel]

end

end LocalUniformity.InvRestore

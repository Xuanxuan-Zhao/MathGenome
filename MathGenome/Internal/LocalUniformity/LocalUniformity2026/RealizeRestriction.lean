import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealizeRestriction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quad
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sim
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ErrS
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelAlgebra
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

universe u v

namespace LocalUniformity.RealizeRestriction

noncomputable section

open InvCommonModelSpec InvRankDataSpec InvSizeSpec InvMultidegreeDataSpec

open private Q_mono Q_pow_le one_le_Q two_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private card_segment observable_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel

open InvRectangleSpec QuadSpec
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private def zeroPolynomial {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) : M.AdaptedPolynomial where
  coefficient := fun _ => 0
  mem_layer i := by
    change G.exp 0 ∈ M.layer i
    rw [(ExpDerivative.exponential G).1.1]
    exact (M.layer i).one_mem

private def integerCastEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩

private theorem map_initialSegment (N : ℕ) :
    (initialSegment N).map integerCastEmbedding = interval N := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
    have hh := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by change (1 : ℤ) ≤ (n : ℤ); exact_mod_cast hh.1,
      by change (n : ℤ) ≤ (N : ℤ); exact_mod_cast hh.2⟩
  · intro hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
    have he := Int.toNat_of_nonneg (show 0 ≤ x by omega)
    refine Finset.mem_map.mpr ⟨x.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, he⟩
    · omega
    · omega

private theorem truncate_bounded {N : ℕ} {f : IntegerSequence}
    (hf : OneBoundedOnSegment N f) : OneBoundedOnIntegers (truncateToSegment N f) := by
  intro x
  by_cases hx : 1 ≤ x ∧ x ≤ (N : ℤ)
  · rw [truncateToSegment, ite_eq_left hx]
    have he : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
    rw [← he]
    exact hf _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simp [truncateToSegment, hx]

private theorem correlation_eq_mean (N : ℕ) (f : IntegerSequence) (B : ℤ → IntegerSequence)
    (h : ℕ) :
    correlation N (truncateToSegment N f) B h =
      finiteAverage (initialSegment N) (fun n => derivative N f h n * B h n) := by
  rw [correlation, ← map_initialSegment, Finset.sum_map, finiteAverage, Finset.expect, card_segment]
  rw [NNRat.smul_def, div_eq_inv_mul, NNRat.cast_inv, NNRat.cast_natCast]
  rfl

private theorem fourShiftProperty_on_integers {A : ℝ} {C t : ℕ} {H : Finset ℕ}
    {φ : ShiftTest.{u,v} t} (hφ : HasFourShiftProperty A C H φ) :
    ∀ q ∈ additiveQuadruples (H.map integerCastEmbedding), ∀ x : ℤ,
      IsControlledNilsequence.{u,v} A C (t - 1) (fun n =>
        φ.eval (shift q 0) n * φ.eval (shift q 1) (n + x) *
          conjugate (φ.eval (shift q 2) n * φ.eval (shift q 3) (n + x))) := by
  rintro ⟨a,b,c,d⟩ hq x
  obtain ⟨hm, hadd⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha, hb, hc, hd⟩ := by simpa only [Finset.mem_product] using hm
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hd
  have he : i + j = k + l := by
    change (i : ℤ) + (j : ℤ) = (k : ℤ) + (l : ℤ) at hadd
    exact_mod_cast hadd
  exact hφ i hi j hj k hk l hl he x

set_option maxHeartbeats 1000000 in
/-- Fields of the common correlation give the integer-window inputs of the
quadruple argument using zero extension at the endpoints. -/
private theorem commonQuadrupleInputs {t l C N : ℕ} {A : ℝ}
    {f : IntegerSequence} {H : Finset ℕ} {φ : ShiftTest.{u,v} t} {M : CommonModel.{u,v} t l}
    (h : CommonCorrelationOn A C N f H φ M) :
    ∃ (g : ℕ → M.manifold.AdaptedPolynomial) (F : ℕ → M.manifold.Quotient → ℂ),
      let K := H.map integerCastEmbedding
      let g' := fun k : ℤ => g k.toNat
      let F' := fun k : ℤ => F k.toNat
      (∀ h ∈ H, ControlledObservable M.basis A C (F h) ∧
        (g h).eval M.manifold 0 = 1 ∧
        (∀ i j, |M.basis.basis.repr ((g h).coefficient i) j| ≤ Q A C) ∧
        InvPolySpec.HasVerticalFrequency M.manifold M.frequency (F h) ∧
        Correlates A C N f φ h (M.sequence (g h) (F h))) ∧
      K ⊆ interval N ∧ Dense A C K.card N ∧
      (∀ k ∈ K, (g' k).eval M.manifold 0 = 1 ∧
        (∀ i, ‖M.basis.basis.equivFun ((g' k).coefficient i)‖ ≤ Q A C) ∧
        InvPolySpec.HasVerticalFrequency M.manifold M.frequency (F' k) ∧
        InvPairSpec.ControlledObservable M.basis A C (F' k)) ∧
      (∀ k ∈ K, LargeMean A C (correlation N (truncateToSegment N f) (fun k n =>
        φ.eval k n * F' k (QuotientGroup.mk ((g' k).eval M.manifold (n : ℝ)))) k)) := by
  classical
  obtain ⟨ht, hf, hH, hd, hφ, hfour, hM, hdata⟩ := h
  let g (k : ℕ) := if hk : k ∈ H then (hdata k hk).choose else zeroPolynomial M.manifold
  let F (k : ℕ) := if hk : k ∈ H then (hdata k hk).choose_spec.choose else fun _ => 0
  have hgf (k : ℕ) (hk : k ∈ H) := (hdata k hk).choose_spec.choose_spec
  refine ⟨g, F, ?_, ?_, by simpa using hd, ?_, ?_⟩
  · intro k hk
    simpa only [g, F, dite_eq_left hk] using hgf k hk
  · rw [← map_initialSegment]
    exact Finset.map_subset_map.mpr hH
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    change (g i).eval M.manifold 0 = 1 ∧
      (∀ j, ‖M.basis.basis.equivFun ((g i).coefficient j)‖ ≤ Q A C) ∧
      InvPolySpec.HasVerticalFrequency M.manifold M.frequency (F i) ∧
      InvPairSpec.ControlledObservable M.basis A C (F i)
    obtain ⟨hO, h₀, hcoeff, hfreq, _⟩ := hgf i hi
    refine ⟨by simpa [g, hi] using h₀, ?_, by simpa [F, hi] using hfreq, ?_⟩
    · intro j
      apply (pi_norm_le_iff_of_nonneg (show 0 ≤ Q A C from (Real.exp_pos _).le)).mpr
      intro k
      simpa [g, hi, Real.norm_eq_abs] using hcoeff j k
    · simpa [F, hi, InvPairSpec.ControlledObservable, InvVerticalSpec.ObservableBounds] using
        observable_bounds hO
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    change LargeMean A C (correlation N (truncateToSegment N f) _ (i : ℤ))
    rw [correlation_eq_mean]
    have hh := (hgf i hi).2.2.2.2
    unfold Correlates at hh
    convert hh using 1
    congr 1
    funext n
    change derivative N f i n * (φ.eval i n * F i (QuotientGroup.mk ((g i).eval M.manifold n))) =
      derivative N f i n * φ.eval i n * _
    rw [← mul_assoc]
    simp only [g, F, hi, dite_eq_left, CommonModel.sequence, Nilsequence.eval, Int.cast_natCast]
    rfl


/-- Apply the four-shift calculation to one family of normalized trajectories. -/
theorem quadruplesOfCommon (t l C : ℕ) :
    ∃ D length : ℕ, ∀ A N, 2 ≤ A → LongEnough A length N → 0 < l →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t) (M : CommonModel.{u,v} t l),
      CommonCorrelationOn A C N f H φ M → M.frequency ≠ 0 →
      ∃ (g : ℕ → M.manifold.AdaptedPolynomial) (F : ℕ → M.manifold.Quotient → ℂ)
        (m : Fin (t + 1) → ℕ)
        (c : ∀ i : Fin (t + 1), CoefficientSpace M.manifold i ≃ₗ[ℝ] (Fin (m i) → ℝ))
        (J : ∀ i : Fin (t + 1), Submodule ℝ (Fin 4 → CoefficientSpace M.manifold i))
        (S : Finset ShiftQuadruple),
        (∀ h ∈ H, ControlledObservable M.basis A C (F h) ∧
          (g h).eval M.manifold 0 = 1 ∧
          (∀ i j, |M.basis.basis.repr ((g h).coefficient i) j| ≤ Q A C) ∧
          InvPolySpec.HasVerticalFrequency M.manifold M.frequency (F h) ∧
          Correlates A C N f φ h (M.sequence (g h) (F h))) ∧
        S ⊆ additiveQuadruples (H.map integerCastEmbedding) ∧
        (N : ℝ)^3 / Q A D ≤ (S.card : ℝ) ∧
        (∀ (i : Fin (t + 1)), 0 < i.val →
          ControlledCount A D (m i) ∧
          (∃ T : Matrix (Fin (m i)) (Fin M.dimension) ℚ,
            (∀ j k, (InvSizeSpec.rationalHeight (T j k) : ℝ) ≤ Q A D) ∧
            ∀ X : lieLayerSpace M.manifold i,
              c i (coefficientProjection M.manifold i X) =
                RatNSpec.realMap T (M.basis.basis.equivFun (X : M.group.Algebra))) ∧
          ControlledSubspace A D ((J i).map (quadrupleCoordinates (c i))) ∧
          ∀ q ∈ S, RjInQuotient A D N i
            ((J i).map (quadrupleCoordinates (c i)))
            (quadrupleCoordinates (c i) (fun j =>
              projectedCoefficient (g (shift q j).toNat) i))) ∧
        ∀ (w : Fin l → Fin (t + 1)), (∀ j, 0 < (w j).val) →
          (∑ j, (w j).val) = t →
          ∀ (X : ∀ j, Fin 4 → lieLayerSpace M.manifold (w j))
            (Z : Fin 4 → lastBracketSpace M.manifold l),
            (∀ j, (fun b => coefficientProjection M.manifold (w j) (X j b)) ∈ J (w j)) →
            (∀ b, (Z b : M.group.Algebra) =
              (InvPolySpec.leftNestedBracket M.group l (fun j => (X j b : M.group.Algebra)) :
                M.group.Algebra)) →
            signedFrequency M.frequency Z = 0 := by
  obtain ⟨D, L, hquad⟩ := Quad.quadruple.{u,v} t l C
  refine ⟨D, L, ?_⟩
  intro A N hA hN hl f H φ M hM hη
  obtain ⟨g, F, hModels, hK, hd, hData, hMean⟩ := commonQuadrupleInputs hM
  obtain ⟨ht, hf, hH, hDense, hφ, hfour, ⟨hrank, _, hb, hfreq⟩, _⟩ := hM
  obtain ⟨m, c, J, S, hs, hcard, hco, hNull⟩ :=
    hquad A N hA hN ht hl M.group M.manifold M.dimension M.centralDimension M.basis
      M.centralBasis M.frequency (truncateToSegment N f) (H.map integerCastEmbedding) φ
      (fun k => g k.toNat) (fun k => F k.toNat) hrank hb hfreq hη (truncate_bounded hf)
      (fun k hk => by
        apply ite_eq_right
        simpa only [interval, Finset.mem_Icc] using hk)
      hK hd hφ (fourShiftProperty_on_integers hfour) hData hMean
  exact ⟨g, F, m, c, J, S, hModels, hs, hcard, hco, hNull⟩

private def naturalQuadruple (q : ShiftQuadruple) : Fin 4 → ℕ :=
  fun j => (shift q j).toNat

private theorem integerShift_of_naturalQuadruple {H : Finset ℕ}
    {q : ShiftQuadruple} (hq : q ∈ additiveQuadruples (H.map integerCastEmbedding)) :
    (∀ j, naturalQuadruple q j ∈ H ∧ ((naturalQuadruple q j : ℕ) : ℤ) = shift q j) ∧
      naturalQuadruple q 0 + naturalQuadruple q 1 =
        naturalQuadruple q 2 + naturalQuadruple q 3 := by
  obtain ⟨hmem, hadd⟩ := Finset.mem_filter.mp hq
  have hparts : ∀ j, shift q j ∈ H.map integerCastEmbedding := by
    intro j
    rcases q with ⟨a, b, c, d⟩
    simp only [Finset.mem_product] at hmem
    fin_cases j
    · exact hmem.1
    · exact hmem.2.1
    · exact hmem.2.2.1
    · exact hmem.2.2.2
  have hbridge (j : Fin 4) : naturalQuadruple q j ∈ H ∧
      ((naturalQuadruple q j : ℕ) : ℤ) = shift q j := by
    obtain ⟨n, hn, he⟩ := Finset.mem_map.mp (hparts j)
    have he' : (n : ℤ) = shift q j := he
    simp [naturalQuadruple, ← he', hn]
  refine ⟨hbridge, ?_⟩
  have hadd' : shift q 0 + shift q 1 = shift q 2 + shift q 3 := hadd
  have hEq : ((naturalQuadruple q 0 : ℕ) : ℤ) + ((naturalQuadruple q 1 : ℕ) : ℤ) =
      ((naturalQuadruple q 2 : ℕ) : ℤ) + ((naturalQuadruple q 3 : ℕ) : ℤ) := by
    simpa only [(hbridge _).2] using hadd'
  exact_mod_cast hEq

private theorem naturalQuadruple_injOn {H : Finset ℕ} {S : Finset ShiftQuadruple}
    (hS : S ⊆ additiveQuadruples (H.map integerCastEmbedding)) :
    Set.InjOn naturalQuadruple S := by
  intro q hq q' hq' he
  have hEq (j : Fin 4) : shift q j = shift q' j :=
    ((integerShift_of_naturalQuadruple (hS hq)).1 j).2.symm.trans
      ((congrArg (fun y : Fin 4 → ℕ => (y j : ℤ)) he).trans
        ((integerShift_of_naturalQuadruple (hS hq')).1 j).2)
  rcases q with ⟨a,b,c,d⟩
  rcases q' with ⟨a',b',c',d'⟩
  exact Prod.ext (hEq 0) (Prod.ext (hEq 1) (Prod.ext (hEq 2) (hEq 3)))

private theorem copyCoordinates_eq_quadrupleCoordinates {V : Type*} [AddCommGroup V]
    [Module ℝ V] {d : ℕ} (c : V ≃ₗ[ℝ] (Fin d → ℝ)) :
    (SimSpec.copyCoordinates c).toLinearMap = quadrupleCoordinates c := rfl


section LieWords
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E] {ι : Type*}

private def leftList (x : ι → E) (ys : List ι) : E :=
  match ys with
  | [] => 0
  | j :: js => js.foldl (fun a k => ⁅a, x k⁆) (x j)

omit [LieAlgebra ℝ E] in
private theorem leftList_append_single (x : ι → E) {ys : List ι} (h : ys ≠ []) (j : ι) :
    leftList x (ys ++ [j]) = ⁅leftList x ys, x j⁆ := by
  cases ys with
  | nil => contradiction
  | cons a as => simp [leftList, List.foldl_append]

private def leftSpan (x : ι → E) (ys : List ι) : Submodule ℝ E :=
  Submodule.span ℝ {z | ∃ zs, zs.Perm ys ∧ leftList x zs = z}

private theorem leftSpan_perm (x : ι → E) {ys zs : List ι} (h : ys.Perm zs) :
    leftSpan x ys = leftSpan x zs := by
  unfold leftSpan
  congr 1
  ext z
  exact ⟨fun ⟨xs, hx, he⟩ => ⟨xs, hx.trans h, he⟩,
    fun ⟨xs, hx, he⟩ => ⟨xs, hx.trans h.symm, he⟩⟩

private theorem lie_letter_mem (x : ι → E) {ys : List ι} {z : E}
    (hz : z ∈ leftSpan x ys) (j : ι) : ⁅z, x j⁆ ∈ leftSpan x (ys ++ [j]) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨zs, hp, rfl⟩ := hz
    by_cases h : zs = []
    · subst zs
      simp [leftList]
    · exact Submodule.subset_span ⟨zs ++ [j], hp.append_right _,
        leftList_append_single x h j⟩
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_lie]; exact Submodule.smul_mem _ _ ha

private theorem lie_leftList_mem (x : ι → E) (a b : List ι) :
    ⁅leftList x a, leftList x b⁆ ∈ leftSpan x (a ++ b) := by
  induction b using List.reverseRecOn generalizing a with
  | nil => simp [leftList]
  | append_singleton b j ih =>
    by_cases hb : b = []
    · subst b
      exact lie_letter_mem x (Submodule.subset_span ⟨a, List.Perm.refl _, rfl⟩) j
    by_cases ha : a = []
    · subst a
      simp [leftList]
    rw [leftList_append_single x hb j,
      show ⁅leftList x a, ⁅leftList x b, x j⁆⁆ =
        ⁅⁅leftList x a, leftList x b⁆, x j⁆ - ⁅⁅leftList x a, x j⁆, leftList x b⁆ by
        rw [leibniz_lie, sub_eq_add_neg, lie_skew (leftList x b) ⁅leftList x a, x j⁆]]
    apply Submodule.sub_mem
    · simpa only [List.append_assoc] using lie_letter_mem x (ih a) j
    · rw [← leftList_append_single x ha j]
      have hswap : ((a ++ [j]) ++ b).Perm (a ++ (b ++ [j])) := by
        rw [List.append_assoc]
        exact (List.perm_append_comm : ([j] ++ b).Perm (b ++ [j])).append_left a
      rw [← leftSpan_perm x hswap]
      exact ih (a ++ [j])

private theorem lie_mem_leftSpan (x : ι → E) {a b : List ι} {z w : E}
    (hz : z ∈ leftSpan x a) (hw : w ∈ leftSpan x b) : ⁅z, w⁆ ∈ leftSpan x (a ++ b) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a', ha, rfl⟩ := hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b', hb, rfl⟩ := hw
      rw [← leftSpan_perm x (ha.append hb)]
      exact lie_leftList_mem x a' b'
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [lie_add]; exact Submodule.add_mem _ hu hv
    | smul _ _ _ hv => rw [lie_smul]; exact Submodule.smul_mem _ _ hv
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [add_lie]; exact Submodule.add_mem _ hu hv
  | smul _ _ _ hv => rw [smul_lie]; exact Submodule.smul_mem _ _ hv

private theorem word_mem_leftSpan {l : ℕ} (x : Fin l → E) (w : Word (Fin l)) :
    w.eval (k := ℝ) x ∈ leftSpan x (InvPetalSpec.slots w) := by
  induction w with
  | letter j => exact Submodule.subset_span ⟨[j], List.Perm.refl _, rfl⟩
  | bracket a b ha hb => exact lie_mem_leftSpan x ha hb

end LieWords

section LieWordApplications
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)
local instance {E : Type*} [LieRing E] {r : ℕ} : LieRing (Fin r → E) where
  bracket x y j := ⁅x j, y j⁆
  add_lie x y z := funext fun j => add_lie (x j) (y j) (z j)
  lie_add x y z := funext fun j => lie_add (x j) (y j) (z j)
  lie_self x := funext fun j => lie_self (x j)
  leibniz_lie x y z := funext fun j => leibniz_lie (x j) (y j) (z j)

local instance {E : Type*} [LieRing E] [LieAlgebra ℝ E] {r : ℕ} :
    LieAlgebra ℝ (Fin r → E) where
  lie_smul c x y := funext fun j => lie_smul c (x j) (y j)

private theorem leftList_project {ι : Type*} {E : Type*} [LieRing E] [LieAlgebra ℝ E] {r : ℕ}
    (x : ι → Fin r → E) (a : List ι) (j : Fin r) :
    leftList x a j = leftList (fun i => x i j) a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    by_cases h : a = []
    · subst a
      rfl
    rw [leftList_append_single x h, leftList_append_single (fun i => x i j) h]
    change ⁅leftList x a j, x i j⁆ = _
    rw [ih]

private theorem leftList_ofFn {G : NilpotentLieGroup.{u,v}} {ι : Type*}
    (x : ι → G.Algebra) {n : ℕ} (j : Fin n → ι) :
    leftList x (List.ofFn j) = (InvPolySpec.leftNestedBracket G n (x ∘ j) : G.Algebra) := by
  induction n with
  | zero => simp [leftList, InvPolySpec.leftNestedBracket]
  | succ n ih =>
    cases n with
    | zero => simp [List.ofFn_succ, leftList, InvPolySpec.leftNestedBracket]
    | succ n =>
      rw [List.ofFn_succ_last, leftList_append_single x (by simp)]
      rw [ih]
      rfl

open InvRankDataSpec.Filtration InvPetalSpec QuadSpec
open scoped BigOperators

/-- Signed cancellation on left-normed brackets implies cancellation with
any bracketing of the same weighted inputs. The list permutation keeps
the weight and each of the four projected slot constraints. -/
private theorem signedNull_of_left {G : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (F : FilteredLieGroup G t)
    (J : ∀ i, Submodule ℝ (Fin 4 → CoefficientSpace F i))
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (hl : 0 < l)
    (hleft : ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
      ∀ (X : ∀ j, Fin 4 → lieLayerSpace F (w j)) (Z : Fin 4 → lastBracketSpace F l),
        (∀ j, (fun b => coefficientProjection F (w j) (X j b)) ∈ J (w j)) →
        (∀ b, (Z b : G.Algebra) =
          (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
        signedFrequency η Z = 0) :
    SignedNull F J η := by
  intro w hw ht b hb X hX hx
  let x : Fin l → Fin 4 → G.Algebra := fun j k => X k j
  let p (z : Fin 4 → G.Algebra) :=
    ∃ Z : Fin 4 → lastBracketSpace F l, (∀ k, (Z k : G.Algebra) = z k) ∧
      signedFrequency η Z = 0
  have he (k : Fin 4) :
      (b.eval (k := ℝ) x) k = b.eval (k := ℝ) (fun j => (X k j : G.Algebra)) := by
    clear hb hx
    induction b with
    | letter i => rfl
    | bracket a b ha hb =>
      change ⁅a.eval (k := ℝ) x k, b.eval (k := ℝ) x k⁆ = _
      rw [ha, hb]
      rfl
  have hspan := word_mem_leftSpan x b
  rw [leftSpan_perm x hb] at hspan
  have hp : ∀ z ∈ leftSpan x (List.finRange l), p z := by
    clear hspan he hx hb b
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨zs, hz, rfl⟩ := hz
      have hlen : zs.length = l := by simpa using hz.length_eq
      let σ : Fin l → Fin l := fun j => zs.get (j.cast hlen.symm)
      have hσ : List.ofFn σ = zs := by
        exact (List.ofFn_congr hlen zs.get).symm.trans (List.ofFn_get _)
      have hwt : (∑ j, w (σ j)) = t := by
        have h := (hz.map w).sum_eq
        rw [← hσ, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_def] at h
        exact h.trans ht
      let Y (j : Fin l) (k : Fin 4) : lieLayerSpace F (w (σ j)) := X k (σ j)
      let Z (k : Fin 4) : lastBracketSpace F l :=
        ⟨InvPolySpec.leftNestedBracket G l (fun j => (Y j k : G.Algebra)),
          Submodule.subset_span ⟨hl, w ∘ σ, (fun j => (Y j k : G.Algebra)),
            fun j => ⟨hw (σ j), (Y j k).property⟩, hwt, rfl⟩⟩
      refine ⟨Z, ?_, hleft (w ∘ σ) (fun j => hw (σ j)) hwt Y Z (fun j => hX (σ j)) (fun _ => rfl)⟩
      intro k
      rw [leftList_project, ← hσ, leftList_ofFn]
      rfl
    | zero => exact ⟨0, fun _ => rfl, by simp [signedFrequency]⟩
    | add a b _ _ ha hb =>
      obtain ⟨X, hX, hηX⟩ := ha
      obtain ⟨Y, hY, hηY⟩ := hb
      refine ⟨X + Y, fun k => by simp [hX k, hY k], ?_⟩
      simp only [signedFrequency, Pi.add_apply, map_add] at hηX hηY ⊢
      linarith
    | smul c z _ hz =>
      obtain ⟨Z, hZ, hηZ⟩ := hz
      refine ⟨c • Z, fun k => by simp [hZ k], ?_⟩
      have h := congrArg (fun x : ℝ => c * x) hηZ
      simp only [signedFrequency, Pi.smul_apply, map_smul, smul_eq_mul] at h ⊢
      linear_combination h
  obtain ⟨Z, hZ, hη⟩ := hp _ hspan
  have hEq (k : Fin 4) : lastEval F w b (X k) (hx k) = Z k :=
    Subtype.ext ((hZ k).trans (he k)).symm
  simpa only [signedFrequency, hEq] using hη

private noncomputable def extendDirectionSpaces {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {F : FilteredLieGroup G t}
    (J : ∀ i : Fin (t + 1), Submodule ℝ (Fin 4 → CoefficientSpace F i)) (i : ℕ) :
    Submodule ℝ (Fin 4 → CoefficientSpace F i) :=
  if hi : i < t + 1 then J ⟨i, hi⟩ else ⊥

private theorem signedNull_of_fin_weights {G : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (F : FilteredLieGroup G t)
    (J : ∀ i : Fin (t + 1), Submodule ℝ (Fin 4 → CoefficientSpace F i))
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (hl : 0 < l)
    (hleft : ∀ (w : Fin l → Fin (t + 1)), (∀ j, 0 < (w j).val) → (∑ j, (w j).val) = t →
      ∀ (X : ∀ j, Fin 4 → lieLayerSpace F (w j)) (Z : Fin 4 → lastBracketSpace F l),
        (∀ j, (fun b => coefficientProjection F (w j) (X j b)) ∈ J (w j)) →
        (∀ b, (Z b : G.Algebra) =
          (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
        signedFrequency η Z = 0) :
    SignedNull F (extendDirectionSpaces J) η := by
  apply signedNull_of_left F _ η hl
  intro w hw ht X Z hX hZ
  have hle (j : Fin l) : w j < t + 1 := by
    have h := Finset.single_le_sum (f := w) (fun k _ => Nat.zero_le (w k)) (Finset.mem_univ j)
    omega
  exact hleft (fun j => ⟨w j, hle j⟩) hw ht X Z
    (fun j => by simpa only [extendDirectionSpaces, dite_eq_left (hle j)] using hX j) hZ



end LieWordApplications
open private height_abs power_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

private theorem realMap_bound {A : ℝ} {C m d : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (T : Matrix (Fin m) (Fin d) ℚ)
    (hT : ∀ i j, (InvSizeSpec.rationalHeight (T i j) : ℝ) ≤ Q A C)
    (x : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ j, |x j| ≤ r) :
    ∀ i, |RatNSpec.realMap T x i| ≤ Q A (C + 1) * r := by
  intro i
  have hdQ : (d : ℝ) ≤ Q A C := hd.trans (power_le_Q hA C)
  have hcoeff (j : Fin d) : |(T i j : ℝ)| ≤ Q A C :=
    height_abs ⟨T i j, rfl, hT i j⟩
  change |∑ j, (T i j : ℝ) * x j| ≤ _
  calc
    _ ≤ ∑ j, |(T i j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, Q A C * r := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hcoeff j) (hx j) (abs_nonneg _) (Real.exp_pos _).le
    _ = (d : ℝ) * Q A C * r := by simp [mul_assoc]
    _ ≤ Q A C ^ 2 * r := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdQ (Real.exp_pos _).le) hr
    _ ≤ _ := mul_le_mul_of_nonneg_right (Q_pow_le hA C 1 2 (by decide)) hr

open private controlled_section from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

/-- Restrict the columns of the quotient matrix to the adapted tail before
taking a section. The resulting lift takes values in the layer and its
coordinates have uniform rational height. -/
private theorem sectionOnCoordinateTail {A : ℝ} {C d m : ℕ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (T : Matrix (Fin m) (Fin d) ℚ) (hT : ∀ i j, (InvSizeSpec.rationalHeight (T i j) : ℝ) ≤ Q A C)
    (n : ℕ) (hSurj : ∀ y : Fin m → ℝ, ∃ x : Fin d → ℝ,
      (∀ j, j.val < n → x j = 0) ∧ RatNSpec.realMap T x = y) :
    ∃ S : Matrix (Fin d) (Fin m) ℚ,
      (∀ i j, (InvSizeSpec.rationalHeight (S i j) : ℝ) ≤ Q A ((C + 3) * 4)) ∧
      (∀ y j, j.val < n → RatNSpec.realMap S y j = 0) ∧
      (∀ y, RatNSpec.realMap T (RatNSpec.realMap S y) = y) := by
  classical
  let U : Matrix (Fin m) (Fin d) ℚ := fun i j => if j.val < n then 0 else T i j
  have hU (i : Fin m) (j : Fin d) : (InvSizeSpec.rationalHeight (U i j) : ℝ) ≤ Q A C := by
    by_cases hj : j.val < n
    · simpa [U, hj, InvSizeSpec.rationalHeight] using one_le_Q hA C
    · simpa [U, hj] using hT i j
  have hrestrict (x : Fin d → ℝ) :
      RatNSpec.realMap U x = RatNSpec.realMap T (fun j => if j.val < n then 0 else x j) := by
    funext i
    change ∑ j, (U i j : ℝ) * x j = ∑ j, (T i j : ℝ) * (if j.val < n then 0 else x j)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val < n <;> simp [U, h]
  have hsurjU : Function.Surjective (RatNSpec.realMap U) := by
    intro y
    obtain ⟨x, hx, hEq⟩ := hSurj y
    refine ⟨x, ?_⟩
    rw [hrestrict, ← hEq]
    apply congrArg (RatNSpec.realMap T)
    funext j
    by_cases h : j.val < n <;> simp [h, hx]
  obtain ⟨S, hS, hTS⟩ := controlled_section hA (by simpa using hd) U hU
  let R : Matrix (Fin d) (Fin m) ℚ := fun j i => if j.val < n then 0 else S j i
  have hR (y : Fin m → ℝ) (j : Fin d) :
      RatNSpec.realMap R y j = if j.val < n then 0 else RatNSpec.realMap S y j := by
    change ∑ i, (R j i : ℝ) * y i =
      if j.val < n then 0 else ∑ i, (S j i : ℝ) * y i
    by_cases h : j.val < n <;> simp [R, h]
  refine ⟨R, ?_, fun y j hj => by rw [hR, ite_eq_left hj], ?_⟩
  · intro j i
    by_cases h : j.val < n
    · simpa [R, h, InvSizeSpec.rationalHeight] using one_le_Q hA ((C + 3) * 4)
    · simpa [R, h] using hS j i
  · intro y
    obtain ⟨x, rfl⟩ := hsurjU y
    have hEq (v : Fin m → ℝ) : RatNSpec.realMap T (RatNSpec.realMap R v) =
        RatNSpec.realMap U (RatNSpec.realMap S v) := by
      rw [hrestrict]
      exact congrArg (RatNSpec.realMap T) (funext (hR v))
    exact (hEq _).trans (hTS x)

/-- A rational section of the coefficient quotient in an adapted basis. -/
theorem rationalCoefficientSection {G : NilpotentLieGroup.{u,v}} {t d m i C : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) {A : ℝ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (e : InvRankDataSpec.CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ))
    (T : Matrix (Fin m) (Fin d) ℚ) (hT : ∀ a b, (InvSizeSpec.rationalHeight (T a b) : ℝ) ≤ Q A C)
    (hcoord : ∀ X : InvRankDataSpec.lieLayerSpace M i,
      e (InvRankDataSpec.coefficientProjection M i X) =
        RatNSpec.realMap T (B.basis.equivFun (X : G.Algebra)))
    (n : ℕ)
    (htail : ∀ x : Fin d → ℝ,
      B.basis.equivFun.symm x ∈ InvRankDataSpec.lieLayerSpace M i ↔
        ∀ j, j.val < n → x j = 0) :
    ∃ (s : InvRankDataSpec.CoefficientSpace M i →ₗ[ℝ] InvRankDataSpec.lieLayerSpace M i)
      (S : Matrix (Fin d) (Fin m) ℚ),
      Function.RightInverse s (InvRankDataSpec.coefficientProjection M i) ∧
      (∀ a b, (InvSizeSpec.rationalHeight (S a b) : ℝ) ≤ Q A ((C + 3) * 4)) ∧
      ∀ z, B.basis.equivFun (s z : G.Algebra) = RatNSpec.realMap S (e z) := by
  have hSurj : ∀ y : Fin m → ℝ, ∃ x : Fin d → ℝ,
      (∀ j, j.val < n → x j = 0) ∧ RatNSpec.realMap T x = y := by
    intro y
    obtain ⟨X, hX⟩ := (InvRankDataSpec.coefficientKernel M i).mkQ_surjective (e.symm y)
    refine ⟨B.basis.equivFun (X : G.Algebra), (htail _).mp ?_, ?_⟩
    · rw [LinearEquiv.symm_apply_apply]
      exact X.property
    · rw [← hcoord]
      change e ((InvRankDataSpec.coefficientKernel M i).mkQ X) = y
      rw [hX, LinearEquiv.apply_symm_apply]
  obtain ⟨S, hS, hzero, hright⟩ := sectionOnCoordinateTail hA hd T hT n hSurj
  let lin := B.basis.equivFun.symm.toLinearMap.comp ((RatNSpec.realMap S).comp e.toLinearMap)
  let s := lin.codRestrict (InvRankDataSpec.lieLayerSpace M i) (fun z => (htail _).mpr (hzero (e z)))
  have hs (z) : B.basis.equivFun (s z : G.Algebra) = RatNSpec.realMap S (e z) :=
    B.basis.equivFun.apply_symm_apply _
  refine ⟨s, S, fun z => e.injective ?_, hS, hs⟩
  rw [hcoord, hs, hright]


open RealizeRestrictionSpec
open private longEnough_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sim
open private dense_mono shift_mono four_mono large_mono subspace_mono count_mono
  model_height_mono controlled_lipschitzNorm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel
open private quotient_error_mono controlled_image coordinate_layer_support
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quad

private theorem quadruple_card {H : Finset ℕ} {S : Finset ShiftQuadruple}
    (hS : S ⊆ additiveQuadruples (H.map integerCastEmbedding)) :
    (S.image naturalQuadruple).card = S.card := by
  classical
  exact Finset.card_image_of_injOn (naturalQuadruple_injOn hS)

private theorem coefficient_bound {t l C D : ℕ} {A : ℝ}
    (hA : 2 ≤ A) (M : CommonModel.{u,v} t l)
    (hd : ControlledCount A C M.dimension)
    {i : Fin (t + 1)} {d : ℕ}
    (c : CoefficientSpace M.manifold i ≃ₗ[ℝ] (Fin d → ℝ))
    (T : Matrix (Fin d) (Fin M.dimension) ℚ)
    (hT : ∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A D)
    (hc : ∀ X : lieLayerSpace M.manifold i, c (coefficientProjection M.manifold i X) =
      RatNSpec.realMap T (M.basis.basis.equivFun (X : M.group.Algebra)))
    (g : M.manifold.AdaptedPolynomial)
    (hg : ∀ j, |M.basis.basis.repr (g.coefficient i) j| ≤ Q A C) :
    ∀ j, |c (projectedCoefficient g i) j| ≤ Q A (max C D + 3) := by
  let E := max C D
  have hE := Q_mono hA (le_max_left C D)
  rw [show projectedCoefficient g i =
    coefficientProjection M.manifold i ⟨g.coefficient i, Submodule.subset_span (g.mem_layer i)⟩ from rfl, hc]
  intro j
  refine (realMap_bound (C := E) hA (count_mono hA (le_max_left C D) hd) T
    (fun a b => (hT a b).trans (Q_mono hA (le_max_right C D))) _
    (Q A E) (Real.exp_pos _).le (fun k => (hg k).trans hE) j).trans ?_
  calc
    _ ≤ Q A (E + 1) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul le_rfl (Q_mono hA (Nat.le_succ E))
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Q A (E + 3) := Q_pow_le hA (E + 1) 2 2 (by decide)

private theorem direction_extension {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {F : FilteredLieGroup G t}
    (J : ∀ i : Fin (t + 1), Submodule ℝ (Fin 4 → InvRankDataSpec.Filtration.CoefficientSpace F i))
    (i : Fin t) :
    extendDirectionSpaces J (i.val + 1) = J i.succ := by
  unfold extendDirectionSpaces
  exact dite_eq_left i.succ.isLt

open private supportedSpace from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quad
open private clear matrix_height_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private directions_in_coordinates realCoordinates
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sim
open private filtration_nilpotent layer_bracket layer_one layer_antitone
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private conjugationLieEquiv rational_basis_at_ceiling budget_at_ceiling
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private conjBasis conjModel conjBasis_height adjustedObservable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ErrS
open private ceil_Q_pos height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private bounds_observable lipschitz_of_norm_le observable_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel

private theorem coefficient_sections {G : NilpotentLieGroup.{u,v}} {t d C : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) {A : ℝ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (m : Fin t → ℕ) (e : ∀ i : Fin t, CoefficientSpace M i.succ ≃ₗ[ℝ] (Fin (m i) → ℝ))
    (hT : ∀ i, ∃ T : Matrix (Fin (m i)) (Fin d) ℚ,
      (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A C) ∧
      ∀ X : lieLayerSpace M i.succ,
        e i (coefficientProjection M i.succ X) =
          RatNSpec.realMap T (B.basis.equivFun (X : G.Algebra))) :
    ∃ (S : ErrSSpec.CoefficientLifts M.toFilteredLieGroup)
      (T : ∀ i : Fin t, Matrix (Fin d) (Fin (m i)) ℚ),
      (∀ i j k, (rationalHeight (T i j k) : ℝ) ≤ Q A ((C + 3) * 4)) ∧
      ∀ i z, B.basis.equivFun (S.lift i z : G.Algebra) = RatNSpec.realMap (T i) (e i z) := by
  have h (i : Fin t) :
      ∃ (s : CoefficientSpace M i.succ →ₗ[ℝ] lieLayerSpace M i.succ)
        (T : Matrix (Fin d) (Fin (m i)) ℚ),
        Function.RightInverse s (coefficientProjection M i.succ) ∧
        (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A ((C + 3) * 4)) ∧
        ∀ z, B.basis.equivFun (s z : G.Algebra) = RatNSpec.realMap T (e i z) := by
    obtain ⟨T, hT, hc⟩ := hT i
    obtain ⟨n, _, hn⟩ := coordinate_layer_support M B i.succ
      (InvRankAlgebra.layer G t M.toFilteredLieGroup i.succ)
    apply rationalCoefficientSection B hA hd (e i) T hT hc n
    intro z
    have he : B.basis.equivFun.symm z ∈ lieLayerSpace M i.succ ↔
        z ∈ (lieLayerSpace M i.succ).map B.basis.equivFun.toLinearMap := by
      constructor
      · exact fun hz => ⟨_, hz, B.basis.equivFun.apply_symm_apply _⟩
      · rintro ⟨v, hv, he⟩
        change B.basis.equivFun v = z at he
        rw [← he, LinearEquiv.symm_apply_apply]
        exact hv
    rw [he, hn]
    change (∀ j : Fin d, ¬ n ≤ (j : ℕ) → z j = 0) ↔ _
    simp only [not_le]
  choose s T hs hT hcoord using h
  refine ⟨⟨s, ?_, hs⟩, T, hT, hcoord⟩
  intro i z
  rw [← InvRankAlgebra.layer G t M.toFilteredLieGroup i.succ]
  exact (s i z).property

private theorem fixed_lift_bounds {G : NilpotentLieGroup.{u,v}} {t d C : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) {A : ℝ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d) (ht : ControlledCount A C t)
    (m : Fin t → ℕ) (hm : ∀ i, ControlledCount A C (m i))
    (e : ∀ i : Fin t, CoefficientSpace M i.succ ≃ₗ[ℝ] (Fin (m i) → ℝ))
    (S : ErrSSpec.CoefficientLifts M.toFilteredLieGroup)
    (T : ∀ i : Fin t, Matrix (Fin d) (Fin (m i)) ℚ)
    (hT : ∀ i j k, (rationalHeight (T i j k) : ℝ) ≤ Q A C)
    (hS : ∀ i z, B.basis.equivFun (S.lift i z : G.Algebra) = RatNSpec.realMap (T i) (e i z))
    (r : ∀ i : Fin t, Fin (m i) → ℚ)
    (hr : ∀ i j, (rationalHeight (r i j) : ℝ) ≤ Q A C) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A ((((C + 3) * 4) + 3) * 4 + C) ∧
      ∀ (i : Fin t) (j : Fin d), ∃ a : ℤ,
        (b : ℝ) * B.basis.repr (S.lift i ((e i).symm fun j => (r i j : ℝ)) : G.Algebra) j =
          (a : ℝ) ∧
        |B.basis.repr (S.lift i ((e i).symm fun j => (r i j : ℝ)) : G.Algebra) j| ≤
          Q A ((((C + 3) * 4) + 3) * 4 + C) := by
  let E := (C + 3) * 4
  let R : Fin t × Fin d → ℚ := fun ij => ∑ k, T ij.1 ij.2 k * r ij.1 k
  have hR (i : Fin t) (j : Fin d) : (rationalHeight (R (i,j)) : ℝ) ≤ Q A E := by
    let U : Matrix (Fin (m i)) (Fin 1) ℚ := fun k _ => r i k
    exact matrix_height_mul hA (by simpa using hm i) (T i) U (hT i) (fun k _ => hr i k) j 0
  have hCard : ControlledCount A E (Fintype.card (Fin t × Fin d)) := by
    change (Fintype.card (Fin t × Fin d) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ A ^ C * A ^ C := mul_le_mul ht hd (by positivity) (by positivity)
      _ = A ^ (C + C) := (pow_add A C C).symm
      _ ≤ A ^ E := pow_le_pow_right₀ (by linarith) (by dsimp [E]; omega)
  obtain ⟨b, z, hb, hbQ, hz⟩ := clear hA hCard R
    (fun ⟨i,j⟩ => (Nat.cast_le.mpr (le_max_right _ _)).trans (hR i j))
  have hcoord (i : Fin t) (j : Fin d) :
      B.basis.repr (S.lift i ((e i).symm fun j => (r i j : ℝ)) : G.Algebra) j = (R (i,j) : ℝ) := by
    change B.basis.equivFun (S.lift i ((e i).symm fun j => (r i j : ℝ)) : G.Algebra) j = _
    refine (congrFun (hS i ((e i).symm fun k => (r i k : ℝ))) j).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    simp [R, RatNSpec.realMap, Matrix.mulVec, dotProduct]
  refine ⟨b, hb, hbQ.trans (Q_mono hA (Nat.le_add_right _ _)), fun i j => ⟨z (i,j), ?_, ?_⟩⟩
  · rw [hcoord]
    have he : (R (i,j) : ℝ) = (z (i,j) : ℝ) / (b : ℝ) := by exact_mod_cast hz (i,j)
    rw [he, mul_comm, div_mul_cancel₀ _ (show (b : ℝ) ≠ 0 by positivity)]
  · rw [hcoord]
    exact (height_abs ⟨_, rfl, hR i j⟩).trans (Q_mono hA (by dsimp [E]; omega))

private theorem adjoint_series {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (Y : FilteredLieGroup G t) (a : G.G) (z : G.Algebra) :
    conjugationLieEquiv a z =
      ∑ j ∈ Finset.range (t + 1),
        (1 / (j.factorial : ℝ)) • ((LieAlgebra.ad ℝ G.Algebra (G.log a)) ^ j) z := by
  have hs := filtration_nilpotent Y
  have hs' : G.lowerCentral (t + 1 + 1) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← hs]
    exact LieModule.antitone_lowerCentralSeries ℝ G.Algebra G.Algebra (by omega)
  have h := Bch.adjoint G (t + 1) hs' (G.log a) z
  change ExpDerivative.adjoint G (G.exp (G.log a)) z = _ at h
  change ExpDerivative.adjoint G a z = _
  simpa only [(Bch.diffeomorphism G).2.1 a] using h

private theorem adjoint_difference {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (Y : FilteredLieGroup G t) (a : G.G) (i : ℕ) (z : InvRankDataSpec.Filtration.lieLayerSpace Y i) :
    conjugationLieEquiv a (z : G.Algebra) - (z : G.Algebra) ∈ InvRankDataSpec.Filtration.lieLayerSpace Y (i + 1) := by
  have hlog : G.log a ∈ InvRankDataSpec.Filtration.lieLayerSpace Y 1 := by rw [layer_one]; trivial
  let D := LieAlgebra.ad ℝ G.Algebra (G.log a)
  have hp (j : ℕ) : (D ^ j) (z : G.Algebra) ∈ InvRankDataSpec.Filtration.lieLayerSpace Y (j + i) := by
    induction j with
    | zero => simpa [Module.End.one_apply] using z.property
    | succ j hj =>
      rw [pow_succ', Module.End.mul_apply, show j + 1 + i = 1 + (j + i) by omega]
      exact layer_bracket hlog hj
  rw [adjoint_series Y a, Finset.sum_range_succ']
  have hzero : (1 / ((0 : ℕ).factorial : ℝ)) • (D ^ 0) (z : G.Algebra) = z := by simp
  change (∑ j ∈ Finset.range t, (1 / ((j + 1).factorial : ℝ)) • (D ^ (j + 1)) (z : G.Algebra)) +
    (1 / ((0 : ℕ).factorial : ℝ)) • (D ^ 0) (z : G.Algebra) - z ∈ _
  rw [hzero, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ((layer_antitone Y (show i + 1 ≤ j + 1 + i by omega)) (hp (j + 1)))

private def adjointOnLayer {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (Y : FilteredLieGroup G t) (a : G.G) (i : ℕ) : InvRankDataSpec.Filtration.lieLayerSpace Y i →ₗ[ℝ] InvRankDataSpec.Filtration.lieLayerSpace Y i :=
  ((conjugationLieEquiv a).toLinearEquiv.toLinearMap.comp (InvRankDataSpec.Filtration.lieLayerSpace Y i).subtype).codRestrict
    (InvRankDataSpec.Filtration.lieLayerSpace Y i) fun z => by
      change conjugationLieEquiv a (z : G.Algebra) ∈ InvRankDataSpec.Filtration.lieLayerSpace Y i
      have hd := (layer_antitone Y (Nat.le_succ i)) (adjoint_difference Y a i z)
      simpa only [sub_add_cancel] using (InvRankDataSpec.Filtration.lieLayerSpace Y i).add_mem hd z.property

private theorem projection_adjoint {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (Y : FilteredLieGroup G t) (a : G.G) (i : ℕ) (z : InvRankDataSpec.Filtration.lieLayerSpace Y i) :
    InvRankDataSpec.Filtration.coefficientProjection Y i (adjointOnLayer Y a i z) = InvRankDataSpec.Filtration.coefficientProjection Y i z := by
  rw [← sub_eq_zero, ← map_sub]
  change (InvRankDataSpec.Filtration.coefficientKernel Y i).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (le_sup_left : InvRankDataSpec.Filtration.lieLayerSpace Y (i + 1) ≤ _) (adjoint_difference Y a i z)

private theorem conjBasis_coords {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) (a : G.G) (z : G.Algebra) :
    (conjBasis B a).basis.equivFun (conjugationLieEquiv a z) = B.basis.equivFun z := by
  ext j
  change B.basis.repr ((conjugationLieEquiv a).toLinearEquiv.symm
    ((conjugationLieEquiv a).toLinearEquiv z)) j = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem adjoint_central {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (Y : FilteredLieGroup G t) (a : G.G) (z : G.Algebra)
    (h : ∀ x : G.Algebra, ⁅z, x⁆ = 0) :
    conjugationLieEquiv a z = z := by
  have hz : LieAlgebra.ad ℝ G.Algebra (G.log a) z = 0 := by
    change ⁅G.log a, z⁆ = 0
    rw [← lie_skew (G.log a) z, h, neg_zero]
  rw [adjoint_series Y a, Finset.sum_range_succ']
  simp [pow_succ, Module.End.mul_apply, hz]

private theorem projectedCoefficient_zero {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (w : M.AdaptedPolynomial) (h : w.eval M 0 = 1) :
    projectedCoefficient w 0 = 0 := by
  have hsum : (∑ i : Fin (t + 1), (0 : ℝ) ^ (i : ℕ) • w.coefficient i) = w.coefficient 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
      simp [zero_pow hv]
    · simp
  change G.exp (∑ i : Fin (t + 1), (0 : ℝ) ^ (i : ℕ) • w.coefficient i) = 1 at h
  rw [hsum, ← (ExpDerivative.exponential G).1.1] at h
  have hz := (Bch.diffeomorphism G).1.injective h
  let Y := M.toFilteredLieGroup
  let z : InvRankDataSpec.Filtration.lieLayerSpace Y (0 : Fin (t + 1)) :=
    ⟨w.coefficient 0, Submodule.subset_span (w.mem_layer 0)⟩
  change InvRankDataSpec.Filtration.coefficientProjection Y (0 : Fin (t + 1)) z = 0
  have he : z = 0 := Subtype.ext hz
  rw [he, map_zero]

private theorem controlled_directions (C : ℕ) :
    ∃ D : ℕ, ∀ {V : Type v} [AddCommGroup V] [Module ℝ V] {d : ℕ}
      {A : ℝ} (hA : 2 ≤ A) (hd : ControlledCount A C d)
      (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (J : Submodule ℝ (Fin 4 → V)),
      ControlledSubspace A C (J.map (SimSpec.copyCoordinates e).toLinearMap) →
      ControlledSubspace A D ((InvPetalSpec.firstImage J).map e.toLinearMap) ∧
        ControlledSubspace A D ((InvPetalSpec.petalSpace J).map e.toLinearMap) := by
  obtain ⟨D, hSplit⟩ := Sim.controlled_splitting C
  refine ⟨max D ((C + 3) * 4), ?_⟩
  intro V _ _ d A hA hd e J hJ
  let K := J.map (InvPetal.copyCoordinates e).toLinearMap
  have he : K.map (realCoordinates d).toLinearMap =
      J.map (SimSpec.copyCoordinates e).toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  obtain ⟨hW, hP, _⟩ := directions_in_coordinates e J
  rw [hW, hP]
  have hP₁ := (hSplit A d K hA (he.symm ▸ hJ)).1
  refine ⟨?_, subspace_mono hA (le_max_left ..) hP₁⟩
  let T : Matrix (Fin d) (Fin (4 * d)) ℚ :=
    fun i j => if j = finProdFinEquiv (0,i) then 1 else 0
  have hT (i j) : (rationalHeight (T i j) : ℝ) ≤ Q A C := by
    by_cases h : j = finProdFinEquiv (0,i) <;>
      simpa [T, h, rationalHeight] using one_le_Q hA C
  have hMap : (K.map (realCoordinates d).toLinearMap).map (RatNSpec.realMap T) =
      InvPetalSpec.firstImage K := by
    change _ = K.map (LinearMap.proj 0)
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    funext i
    change (∑ j, (T i j : ℝ) * (realCoordinates d x j)) = x 0 i
    rw [Finset.sum_eq_single (finProdFinEquiv (0,i))]
    · simp only [T, if_pos rfl, Rat.cast_one, one_mul]
      change x (finProdFinEquiv.symm (finProdFinEquiv (0,i))).1
        (finProdFinEquiv.symm (finProdFinEquiv (0,i))).2 = _
      rw [Equiv.symm_apply_apply]
    · intro j _ hj
      simp [T, hj]
    · simp
  rw [← hMap, he]
  exact subspace_mono hA (le_max_right ..) (controlled_image hA hd T hT _ hJ)

private theorem conjugated_observable_bounds (t E : ℕ) :
    ∃ D : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {d : ℕ}
      {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d)
      {A : ℝ} (hA : 2 ≤ A) (hd : ControlledCount A E d)
      (hB : B.structureConstantsHeightAtMost (Q A E))
      (a b : G.G) (ha : ‖ChartSpec.logCoords B.basis a‖ ≤ Q A E)
      (hb : ‖ChartSpec.logCoords B.basis b‖ ≤ Q A E)
      (F : M.Quotient → ℂ) (hF : ControlledObservable B A E F)
      {T : Submodule ℝ G.Algebra} (η : T →ₗ[ℝ] ℝ) (hη : InvPolySpec.HasVerticalFrequency M η F)
      (F' : (conjModel M a).Quotient → ℂ)
      (hF' : ∀ y : G.G, F' (QuotientGroup.mk y) = F (QuotientGroup.mk (b * y * a))),
      ControlledObservable (conjBasis B a) A D F' := by
  obtain ⟨Ct, hTrans⟩ := ChainMetric.translationComparison.{u,v} t t
  let E₁ := (E + 4) * (3 * Ct + 1)
  let V := max (E + 1) E₁
  refine ⟨V + 5, ?_⟩
  intro G d M B A hA hd hB a b ha hb F hF T η hη F' hF'
  obtain ⟨hCeil, hBudget⟩ := budget_at_ceiling A hA d E hd
  have hTran (g : G.G) (hg : g = a ∨ g = b) (x y : M.Quotient) :
      B.quotientDistance (g • x) (g • y) ≤ Q A E₁ * B.quotientDistance x y := by
    have hlog : ‖ChartSpec.logCoords B.basis g‖ ≤ (⌈Q A E⌉₊ : ℝ) := by
      rcases hg with rfl | rfl
      · exact ha.trans (Nat.le_ceil _)
      · exact hb.trans (Nat.le_ceil _)
    exact ((hTrans G d _ M B (filtration_nilpotent M.toFilteredLieGroup) hCeil
      (rational_basis_at_ceiling B A E E hA le_rfl hB) g hlog).2 x y).1.trans
      (mul_le_mul_of_nonneg_right (hBudget Ct) (quotientDistance_nonneg B x y))
  obtain ⟨hAbs, hLip⟩ := observable_bounds hF
  obtain ⟨F₀, hF₀, _, hL, hLnorm⟩ := adjustedObservable B a b F η hη
    (Q A E) (Q A E) (Q A E₁) (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
    hAbs hLip hTran
  have he : F' = F₀ := by
    funext y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact (hF' y).trans (hF₀ y).symm
  subst F'
  have hAbs₀ (x : (conjModel M a).Quotient) : ‖F₀ x‖ ≤ Q A E := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hF₀]
    exact hAbs _
  have hEV : Q A E ≤ Q A V := Q_mono hA (by dsimp [V]; omega)
  have hTV : Q A E₁ ≤ Q A V := Q_mono hA (le_max_right ..)
  have hOne := one_le_Q hA V
  have hTwo : 2 ≤ Q A V := two_le_Q hA (by dsimp [V]; omega)
  have hnorm : (conjBasis B a).lipschitzNorm F₀ ≤ Q A (V + 4) := by
    refine hLnorm.trans ?_
    calc
      _ ≤ Q A V + Q A V * Q A V ^ 2 :=
        add_le_add hEV (mul_le_mul hEV (pow_le_pow_left₀ (Real.exp_pos _).le hTV _)
          (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)
      _ ≤ Q A V ^ 4 := by
        have h₁ : Q A V ≤ Q A V ^ 3 := le_self_pow₀ hOne (by decide)
        have h₂ : 2 * Q A V ^ 3 ≤ Q A V * Q A V ^ 3 :=
          mul_le_mul_of_nonneg_right hTwo (pow_nonneg (Real.exp_pos _).le 3)
        nlinarith only [h₁, h₂]
      _ ≤ _ := Q_pow_le hA V 4 4 (by decide)
  apply bounds_observable hA (C := V + 4)
  exact ⟨fun x => (hAbs₀ x).trans (Q_mono hA (by dsimp [V]; omega)),
    lipschitz_of_norm_le hL hAbs₀ hnorm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem restriction : restrictionStatement.{u,v} := by
  classical
  intro t l C hl hlt
  have hl₀ : 0 < l := hl
  have ht : 0 < t := lt_of_lt_of_le hl₀ hlt
  obtain ⟨Dq, Lq, hQuad⟩ := quadruplesOfCommon.{u,v} t l C
  let Cin := max C Dq + 3
  obtain ⟨Cs, hSim⟩ := Sim.simultaneousRestriction.{u,v} t Cin ht
  obtain ⟨Cdir, hDir⟩ := controlled_directions.{u} Cin
  let E₀ := max (max Cin Cs) Cdir
  let E := max (max E₀ ((Cin + 3) * 4)) t
  let Ein := (((E + 3) * 4) + 3) * 4 + E
  obtain ⟨Ce, hErr⟩ := ErrS.removeErrors.{u,v} t l Ein
  let Eadj := max E Ce
  obtain ⟨Co, hObsBounds⟩ := conjugated_observable_bounds.{u,v} t Eadj
  let Dout := max ((E + 3) * 4) (max Eadj Co)
  refine ⟨Dout, max Lq Cs, ?_⟩
  intro A N hA hN f H φ M hCommon hη
  obtain ⟨g, F, d, e, J, S, hModel, hS, hCard, hData, hNull⟩ :=
    hQuad A N hA (longEnough_mono hA (le_max_left _ _) hN) hl₀ f H φ M hCommon hη
  obtain ⟨_, hf, hH, hDense, hφ, hFour, ⟨hRank, hCentralCount, hCentral, hFreq⟩, _⟩ := hCommon
  let Y := M.manifold.toFilteredLieGroup
  let d₁ (i : Fin t) := d i.succ
  let e₁ (i : Fin t) : InvRankDataSpec.Filtration.CoefficientSpace Y (i.val + 1) ≃ₗ[ℝ]
      (Fin (d₁ i) → ℝ) := e i.succ
  let J₁ := extendDirectionSpaces (F := Y) J
  let x (i : Fin t) (h : ℕ) : InvRankDataSpec.Filtration.CoefficientSpace Y (i.val + 1) :=
    projectedCoefficient (g h) i.succ
  let S₁ := S.image naturalQuadruple
  have hDCin : Dq ≤ Cin := by dsimp [Cin]; omega
  have hJ₁ (i : Fin t) : J₁ (i.val + 1) = J i.succ := direction_extension J i
  have hSigned := signedNull_of_fin_weights Y J M.frequency hl₀ hNull
  have hSub (i : Fin t) : ControlledSubspace A Cin
      ((J₁ (i.val + 1)).map (SimSpec.copyCoordinates (e₁ i)).toLinearMap) := by
    rw [hJ₁, copyCoordinates_eq_quadrupleCoordinates]
    exact subspace_mono hA hDCin (hData i.succ (Nat.succ_pos _)).2.2.1
  have hBound (i : Fin t) (h : ℕ) (hh : h ∈ H) :
      ∀ j, |e₁ i (x i h) j| ≤ Q A Cin := by
    obtain ⟨T, hT, hc⟩ := (hData i.succ (Nat.succ_pos _)).2.1
    exact coefficient_bound hA M hCentral.1 (e i.succ) T hT hc (g h) ((hModel h hh).2.2.1 _)
  have hCard₁ : (N : ℝ)^3 / Q A Cin ≤ (S₁.card : ℝ) := by
    dsimp [S₁]
    rw [quadruple_card hS]
    exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (Q_mono hA hDCin)).trans hCard
  have hTuple (b : Fin 4 → ℕ) (hb : b ∈ S₁) :
      (∀ c, b c ∈ H) ∧ b 0 + b 1 = b 2 + b 3 ∧
      ∀ i : Fin t, RjInQuotient A Cin N (i.val + 1)
        ((J₁ (i.val + 1)).map (SimSpec.copyCoordinates (e₁ i)).toLinearMap)
        (SimSpec.copyCoordinates (e₁ i) (fun j => x i (b j))) := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hh, he⟩ := integerShift_of_naturalQuadruple (hS hq)
    refine ⟨fun j => (hh j).1, he, fun i => ?_⟩
    rw [hJ₁]
    change RjInQuotient A Cin N (i.val + 1)
      ((J i.succ).map (SimSpec.copyCoordinates (e i.succ)).toLinearMap)
      ((SimSpec.copyCoordinates (e i.succ)).toLinearMap
        (fun j => projectedCoefficient (g (shift q j).toNat) i.succ))
    rw [copyCoordinates_eq_quadrupleCoordinates]
    exact quotient_error_mono hA hDCin ((hData i.succ (Nat.succ_pos _)).2.2.2 q hq)
  obtain ⟨K, L, U, r, m, β, lo, hi, c, a, err, petal, hKH, hKD, hm, hSplit, hWin, hRepr, hAdd⟩ :=
    hSim A N hA (longEnough_mono hA (le_max_right _ _) hN) M.group Y l hl₀ hRank
      d₁ e₁ J₁ M.frequency hSigned H S₁ x hH hSub hBound hCard₁ hTuple
  have hDqE : Dq ≤ E := by dsimp [E, E₀, Cin]; omega
  have hCE : C ≤ E := by dsimp [E, E₀, Cin]; omega
  have hCsE : Cs ≤ E := by dsimp [E, E₀]; omega
  have hCsec : ((Cin + 3) * 4) ≤ E := by dsimp [E, E₀]; omega
  have hMd : ControlledCount A E M.dimension := count_mono hA hCE hCentral.1
  have htCount : ControlledCount A E t := by
    unfold ControlledCount power
    have h : (t : ℝ) ≤ (2 : ℝ)^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    exact h.trans ((pow_le_pow_left₀ (by norm_num) hA t).trans
      (pow_le_pow_right₀ (by linarith) (by dsimp [E, E₀]; omega)))
  have hd₁ (i : Fin t) : ControlledCount A E (d₁ i) :=
    count_mono hA hDqE (hData i.succ (Nat.succ_pos _)).1
  have hdCin (i : Fin t) : ControlledCount A Cin (d₁ i) :=
    count_mono hA hDCin (hData i.succ (Nat.succ_pos _)).1
  have hQuotient (i : Fin t) : ∃ T : Matrix (Fin (d₁ i)) (Fin M.dimension) ℚ,
      (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A Cin) ∧
      ∀ X : lieLayerSpace M.manifold i.succ,
        e₁ i (coefficientProjection M.manifold i.succ X) =
          RatNSpec.realMap T (M.basis.basis.equivFun (X : M.group.Algebra)) := by
    obtain ⟨T, hT, hc⟩ := (hData i.succ (Nat.succ_pos _)).2.1
    exact ⟨T, fun j k => (hT j k).trans (Q_mono hA hDCin), hc⟩
  obtain ⟨s, T, hT, hs⟩ := coefficient_sections M.basis hA
    (count_mono hA (by dsimp [Cin]; omega : C ≤ Cin) hCentral.1) d₁ e₁ hQuotient
  have hTE (i j k) := (hT i j k).trans (Q_mono hA hCsec)
  let r₁ (i : Fin t) := (e₁ i).symm (fun j => (r i j : ℝ))
  let z (h : ℕ) (i : Fin t) :=
    c i + (∑ j, Int.fract (β j * (h : ℝ)) • a i j) + petal i h
  have hDen := fixed_lift_bounds M.basis hA hMd htCount d₁ hd₁ e₁ s T hTE hs r
    (fun i j => ((hSplit i).2.2.2.2.2.2.1 j).trans (Q_mono hA hCsE))
  have hEEin : E ≤ Ein := by dsimp [Ein]; omega
  have hCsEin : Cs ≤ Ein := hCsE.trans hEEin
  have hCEin : C ≤ Ein := hCE.trans hEEin
  have hInput (h : ℕ) (hh : h ∈ K) :
      (g h).eval M.manifold 0 = 1 ∧
      (∀ i : Fin t, InvRankDataSpec.Filtration.projectedCoefficient (g h) i.succ =
        r₁ i + err i h + z h i) ∧
      (∀ (i : Fin t) (j : Fin M.dimension),
        |M.basis.basis.repr (s.lift i (err i h) : M.group.Algebra) j| ≤
          Q A Ein / (N : ℝ) ^ (i.succ : ℕ)) ∧
      M.basis.LipschitzObservable (F h) ∧ M.basis.lipschitzNorm (F h) ≤ Q A Ein ∧
      InvPolySpec.HasVerticalFrequency M.manifold M.frequency (F h) ∧
      LargeMean A Ein (finiteAverage (initialSegment N) fun n =>
        derivative N f h n * φ.eval h n * F h (QuotientGroup.mk ((g h).eval M.manifold n))) := by
    obtain ⟨hO, hZero, _, hVertical, hMean⟩ := hModel h (hKH hh)
    obtain ⟨hLip, hLipNorm⟩ := controlled_lipschitzNorm hO
    have hM : LargeMean A C (finiteAverage (initialSegment N) fun n =>
        derivative N f h n * φ.eval h n * F h (QuotientGroup.mk ((g h).eval M.manifold n))) := hMean
    refine ⟨hZero, ?_, ?_, hLip, hLipNorm.trans (Q_mono hA hCEin), hVertical,
      large_mono hA hCEin hM⟩
    · intro i
      change x i h = r₁ i + err i h + z h i
      rw [(hRepr h hh).2 i |>.2.2]
      simp only [z, r₁, add_assoc]
    · intro i j
      change |M.basis.basis.equivFun (s.lift i (err i h) : M.group.Algebra) j| ≤ _
      rw [hs]
      have hErr (k : Fin (d₁ i)) : |e₁ i (err i h) k| ≤ Q A E / (N : ℝ) ^ (i.succ : ℕ) :=
        (((hRepr h hh).2 i).1 k).trans
          (div_le_div_of_nonneg_right (Q_mono hA hCsE) (by positivity))
      refine (realMap_bound hA (hd₁ i) (T i) (hTE i) _ _ (by unfold Q; positivity) hErr j).trans ?_
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ Q A (E + 1) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul le_rfl (Q_mono hA (Nat.le_succ E))
            (Real.exp_pos _).le (Real.exp_pos _).le
        _ ≤ Q A (E + 3) := Q_pow_le hA (E + 1) 2 2 (by decide)
        _ ≤ Q A Ein := Q_mono hA (by dsimp [Ein]; omega)
  obtain ⟨K', q, j, k, a₀, r₀, τ, hLat, hRat, B', w, F', hKK, hKD', hq, hqB, hj, hk,
    _, _, _, hr₀, _, _, hOutput⟩ :=
    hErr M.group M.manifold M.dimension N M.basis A f K φ g F M.frequency s r₁ (fun h i => err i h) z ht hl₀ hA hf
      (hKH.trans hH) (dense_mono hA hCsEin hKD) (shift_mono hA hCEin hφ)
      (four_mono hA hCEin hKH hFour) hRank (count_mono hA hEEin hMd)
      (model_height_mono hCentral.2.1 (Q_mono hA hCEin)) hDen hInput
  let B₁ := conjBasis M.basis r₀
  let X := conjModel M.manifold r₀
  have hSubsets := hKK.trans hKH
  have hCommonE : C ≤ Eadj := hCE.trans (le_max_left ..)
  have hCeE : Ce ≤ Eadj := le_max_right ..
  have hED : E ≤ Dout := by dsimp [Dout, Eadj]; omega
  have hCEout : C ≤ Dout := hCE.trans hED
  have hCeOut : Ce ≤ Dout := by dsimp [Dout, Eadj]; omega
  have hEobs : Co ≤ Dout := by dsimp [Dout]; omega
  have hRankCentral (Z : lastBracketSpace M.manifold l) (x : M.group.Algebra) :
      ⁅(Z : M.group.Algebra), x⁆ = 0 :=
    (InvRankAlgebra.lastSpaces M.group t Y).2.2 l hl₀ |>.2.2 _ Z.property x
  have hCentralCoords (i : Fin M.centralDimension) (j : Fin M.dimension) :
      B₁.basis.repr (M.centralBasis i : M.group.Algebra) j =
        M.basis.basis.repr (M.centralBasis i : M.group.Algebra) j := by
    have h := congrFun (conjBasis_coords M.basis r₀ (M.centralBasis i : M.group.Algebra)) j
    rw [adjoint_central Y r₀ _ (hRankCentral (M.centralBasis i))] at h
    exact h
  have hsZero :
      ∃ s₀ : CoefficientSpace M.manifold 0 →ₗ[ℝ] lieLayerSpace M.manifold 0,
        Function.RightInverse s₀ (coefficientProjection M.manifold 0) := by
    obtain ⟨s₀, hs₀⟩ := (coefficientProjection M.manifold 0).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (coefficientKernel M.manifold 0).mkQ_surjective)
    exact ⟨s₀, DFunLike.congr_fun hs₀⟩
  obtain ⟨s₀, hs₀⟩ := hsZero
  let lift₁ : ∀ i : Fin (t + 1), CoefficientSpace M.manifold i →ₗ[ℝ] lieLayerSpace M.manifold i :=
    Fin.cases s₀ (fun i => (adjointOnLayer Y r₀ (i.val + 1)).comp (s.lift i))
  have hLift (i : Fin t) (v : CoefficientSpace M.manifold i.succ) :
      B₁.basis.equivFun (lift₁ i.succ v : M.group.Algebra) = RatNSpec.realMap (T i) (e₁ i v) := by
    change B₁.basis.equivFun (conjugationLieEquiv r₀ (s.lift i v : M.group.Algebra)) = _
    exact (conjBasis_coords M.basis r₀ _).trans (hs i v)
  let lifts : InvTagsSpec.CoefficientLifts B₁ A Dout := {
    lift := lift₁
    rightInverse := by
      intro i
      refine Fin.cases hs₀ (fun j v => ?_) i
      change coefficientProjection M.manifold j.succ
        (adjointOnLayer Y r₀ (j.val + 1) (s.lift j v)) = v
      exact (projection_adjoint Y r₀ (j.val + 1) (s.lift j v)).trans (s.rightInverse j v)
    rational := by
      intro i hi
      refine Fin.cases (fun h => (Nat.lt_irrefl 0 h).elim) (fun j _ => ?_) i hi
      let b := Module.Basis.ofEquivFun (e₁ j)
      refine ⟨d₁ j, b, count_mono hA hED (hd₁ j), fun k p => ?_⟩
      change RationalEntryHeightAtMost (B₁.basis.equivFun (lift₁ j.succ (b k) : M.group.Algebra) p) _
      rw [congrFun (hLift j (b k)) p,
        show e₁ j (b k) = Pi.single k 1 by simp [b, Module.Basis.coe_ofEquivFun]]
      have heq : RatNSpec.realMap (T j) (Pi.single k 1) p = (T j p k : ℝ) := by
        change (Matrix.mulVec ((T j).map fun q : ℚ => (q : ℝ)) (Pi.single k 1)) p = _
        rw [Matrix.mulVec_single_one]
        rfl
      rw [heq]
      exact ⟨_, rfl, (hTE j p k).trans (Q_mono hA hED)⟩ }
  let W₁ := fun i => InvPetalSpec.firstImage (J₁ i)
  let P₁ := fun i => InvPetalSpec.petalSpace (J₁ i)
  let L₁ : ∀ i, Submodule ℝ (InvRankDataSpec.Filtration.CoefficientSpace Y i) :=
    fun
    | 0 => ⊥
    | i+1 => if hi : i < t then L ⟨i,hi⟩ else ⊥
  have hL₁ (i : Fin t) : L₁ (i.val + 1) = L i := dite_eq_left i.isLt
  have hLD₁ (i : ℕ) : L₁ i ≤ InvPetalSpec.doubleSpace (J₁ i) := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      by_cases hi : i < t
      · let b : Fin t := ⟨i, hi⟩
        change L₁ (b.val + 1) ≤ _
        rw [hL₁]
        exact le_sup_left.trans_eq (hSplit b).2.1
      · simp only [L₁, dite_eq_right hi, bot_le]
  have hLW (i : ℕ) : L₁ i ≤ W₁ i := (hLD₁ i).trans (InvPetal.doubleSpace_le_firstImage _)
  have hPW (i : ℕ) : P₁ i ≤ W₁ i :=
    (InvPetal.petalSpace_le_doubleSpace _).trans (InvPetal.doubleSpace_le_firstImage _)
  have hSpaces (i : Fin t) := hDir hA (hdCin i) (e₁ i) (J₁ (i.val + 1)) (hSub i)
  have hLiftSpace (i : Fin t) (V : Submodule ℝ (CoefficientSpace M.manifold i.succ))
      (hV : ControlledSubspace A E (V.map (e₁ i).toLinearMap)) :
      InvTagModelSpec.ControlledLiftedSpace lifts i.succ V := by
    unfold InvTagModelSpec.ControlledLiftedSpace
    rw [show B₁.basis.equivFun.toLinearMap.comp
        ((InvRankDataSpec.Filtration.lieLayerSpace X.toFilteredLieGroup i.succ).subtype.comp
          (lifts.lift i.succ)) =
        (RatNSpec.realMap (T i)).comp (e₁ i).toLinearMap from LinearMap.ext (hLift i)]
    rw [Submodule.map_comp]
    exact subspace_mono hA (by dsimp [Dout]; omega) (controlled_image hA hMd (T i) (hTE i) _ hV)
  have hObs (h : ℕ) (hh : h ∈ K') :
      ControlledObservable B₁ A Dout (F' h) := by
    have hData := hOutput h hh
    have hF' : ∀ y : M.group.G, F' h (QuotientGroup.mk y) =
      F h (QuotientGroup.mk ((ErrSSpec.liftedPolynomial s (fun i => err i h)).eval τ * y * r₀)) := hData.2.2.2.2.1
    exact observable_mono hA hEobs
      (hObsBounds M.basis hA (count_mono hA (le_max_left E Ce) hMd)
        (model_height_mono hCentral.2.1 (Q_mono hA hCommonE))
        r₀ ((ErrSSpec.liftedPolynomial s (fun i => err i h)).eval τ)
        (hr₀.trans (Q_mono hA hCeE)) (hData.2.2.2.1.trans (Q_mono hA hCeE))
        (F h) (observable_mono hA hCommonE (hModel h (hSubsets hh)).1)
        M.frequency (hModel h (hSubsets hh)).2.2.2.1 (F' h) hF')
  have hNonempty := hKD'.2.2
  have hNonempty' : K'.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (show 0 < (N : ℝ) / Q A Ce from
      div_pos (Nat.cast_pos.mpr hKD'.1) (Real.exp_pos _)) hNonempty)
  obtain ⟨h₀, hh₀⟩ := hNonempty'
  have hFVert (h : ℕ) (hh : h ∈ K') : InvPolySpec.HasVerticalFrequency X M.frequency (F' h) :=
    (hOutput h hh).2.2.2.2.2.1
  let c₁ : ∀ i : Fin (t + 1), CoefficientSpace M.manifold i := Fin.cases 0 c
  let a₁ : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.manifold i := Fin.cases (fun _ => 0) a
  let p₁ : ∀ i : Fin (t + 1), ℕ → CoefficientSpace M.manifold i := Fin.cases (fun _ => 0) petal
  refine ⟨K', ⟨{
    representative := r₀
    lattice := hLat
    rational := hRat
    basis := B₁
    modelBounds := ?_
    rank := hRank
    frequencyIntegral := (hFVert h₀ hh₀).2.1
    centralBounds := ⟨count_mono hA hCEout hCentralCount, ?_, hRankCentral⟩
    frequencyHeight := fun i => height_mono (hFreq i) (Q_mono hA hCEout)
    subset := hSubsets
    density := dense_mono hA hCeOut hKD'
    fixedTest := shift_mono hA hCEout hφ
    fourShift := four_mono hA hCEout hSubsets hFour
    period := q
    index₁ := j
    index₂ := k
    periodPositive := hq
    periodBound := hqB.trans (Q_mono hA hCeOut)
    index₁Bound := hj.trans (Q_mono hA hCeOut)
    index₂Bound := hk.trans (Q_mono hA hCeOut)
    trajectory := w
    observable := F'
    lifts := lifts
    W := W₁
    L := L₁
    P := P₁
    linear_le := hLW
    petal_le := hPW
    petalCondition := InvTagModelAlgebra.petalCondition_of_signedNull Y M.frequency J₁ L₁ hl₀ hRank hSigned hLD₁
    spaceBounds := ?_
    count := m
    countBound := count_mono hA (hCsE.trans hED) hm
    β := β
    lo := lo
    hi := hi
    window := hWin
    constant := c₁
    amplitude := a₁
    petal := p₁
    constant_mem := ?_
    amplitude_mem := ?_
    petal_mem := ?_
    fractional_mem := fun h hh => (hRepr h (hKK hh)).1
    fractional_add := fun b hb => hAdd b (fun i => hKK (hb i))
    normalized := fun h hh => (hOutput h hh).2.1
    coefficient_eq := ?_
    observableBounds := hObs
    vertical := hFVert
    mean := fun h hh => large_mono hA hCeOut (hOutput h hh).2.2.2.2.2.2.2.2
  }⟩⟩
  · have hQceil : (⌈Q A C⌉₊ : ℝ) ≤ Q A Dout := by
      have hpos : 0 ≤ Q A C := (Real.exp_pos _).le
      have hOne := one_le_Q hA (C + 1)
      have hTwo : 2 ≤ Q A (C + 1) := two_le_Q hA (by omega)
      calc
        _ ≤ Q A C + 1 := (Nat.ceil_lt_add_one hpos).le
        _ ≤ Q A (C + 1) + Q A (C + 1) :=
          add_le_add (Q_mono hA (Nat.le_succ C)) hOne
        _ ≤ Q A (C + 1) ^ 2 := by
          rw [pow_two, ← two_mul]
          exact mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
        _ ≤ Q A (C + 2) := Q_pow_le hA (C + 1) 1 2 (by decide)
        _ ≤ Q A Dout := Q_mono hA (by dsimp [Dout, E, E₀, Cin]; omega)
    exact ⟨count_mono hA hED hMd, _, ceil_Q_pos C, hQceil,
      conjBasis_height M.basis r₀ (model_height_mono hCentral.2.1 (Nat.le_ceil _))⟩
  · intro i j
    rw [hCentralCoords]
    exact height_mono (hCentral.2.2 i j) (Q_mono hA hCEout)
  · intro i hi
    refine Fin.cases (fun h => (Nat.lt_irrefl 0 h).elim) (fun j _ => ?_) i hi
    refine ⟨hLiftSpace j _ (subspace_mono hA (by dsimp [E, E₀]; omega) (hSpaces j).1), ?_,
      hLiftSpace j _ (subspace_mono hA (by dsimp [E, E₀]; omega) (hSpaces j).2)⟩
    apply hLiftSpace
    change ControlledSubspace A E ((L₁ (j.val + 1)).map (e₁ j).toLinearMap)
    rw [hL₁]
    exact subspace_mono hA hCsE (hSplit j).2.2.2.2.1
  · intro i
    refine Fin.cases (Submodule.zero_mem _) (fun j => ?_) i
    exact (hSplit j).2.2.2.2.2.2.2.1
  · intro i
    refine Fin.cases (fun _ => Submodule.zero_mem _) (fun j k => ?_) i
    change a j k ∈ L₁ (j.val + 1)
    rw [hL₁]
    exact (hSplit j).2.2.2.2.2.2.2.2 k
  · intro h hh i
    refine Fin.cases (Submodule.zero_mem _) (fun j => ?_) i
    exact ((hRepr h (hKK hh)).2 j).2.1
  · intro h hh i
    refine Fin.cases ?_ (fun j => (hOutput h hh).2.2.1 j) i
    simpa [c₁, a₁, p₁] using projectedCoefficient_zero M.manifold (w h) (hOutput h hh).2.1

end
end LocalUniformity.RealizeRestriction

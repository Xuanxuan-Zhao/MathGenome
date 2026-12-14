import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CentralFactorization
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongestBrackets
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRestore
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvNormalize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairObservable

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongestBrackets
namespace LocalUniformity.CentralFactorization

open InvPolySpec InvPairSpec InvSizeSpec InvOutsideSpec
open scoped BigOperators

noncomputable section

universe u v

variable {N P : NilpotentLieGroup.{u,v}} {k r d e n C : ℕ} {A : ℝ}
  {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}

open private bracket_series nested_succ from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
open private Q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside

private theorem topTerm_central {s : ℕ} (hs : 0 < s)
    (hcut : N.lowerCentral (s + 1) = ⊥)
    (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra) : ⁅z.val, x⁆ = 0 := by
  have h := bracket_series (N := N) (n := s - 1) (x := x) z.property
  have he : s - 1 + 1 = s + 1 - 1 := by omega
  rw [he] at h
  change ⁅x, z.val⁆ ∈ N.lowerCentral (s + 1) at h
  rw [hcut] at h
  rw [← lie_skew _ x, (LieSubmodule.mem_bot _).mp h, neg_zero]

private theorem nested_map (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (s : ℕ)
    (X : Fin s → P.Algebra) :
    J (leftNestedBracket P s X : P.Algebra) =
      (leftNestedBracket N s (fun i => J (X i)) : N.Algebra) := by
  induction s with
  | zero => simp [leftNestedBracket]
  | succ s ih =>
    cases s with
    | zero => rfl
    | succ s =>
      rw [nested_succ, nested_succ, LieHom.map_lie, ih]

/-- The longest brackets of the smaller model lie in the kernel once its
horizontal image lies in the space produced by the horizontal lemma. -/
theorem topTerm_image_in_kernel {s : ℕ} (hs : 0 < s)
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (W : Submodule ℝ (HorizontalSpace N))
    (hW : ∀ x, horizontalProjection N (J x) ∈ W)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hη : ∀ X : Fin s → N.Algebra, (∀ i, horizontalProjection N (X i) ∈ W) →
      η (leftNestedBracket N s X) = 0) :
    ∀ z : (P.lowerCentral s).toSubmodule,
      ∃ y : (N.lowerCentral s).toSubmodule, J z.val = y.val ∧ η y = 0 := by
  have hSpan := Bracket.span P s hs
  let K := (LinearMap.ker η).map (N.lowerCentral s).toSubmodule.subtype
  have h : (P.lowerCentral s).toSubmodule ≤ K.comap J.toLinearMap := by
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    change J (leftNestedBracket P s X : P.Algebra) ∈ K
    rw [nested_map]
    exact ⟨_, hη _ (fun i => hW (X i)), rfl⟩
  intro z
  obtain ⟨y, hy, he⟩ := h z.property
  exact ⟨y, he.symm, hy⟩

private def zeroPolynomial : AdaptedPolynomial M.toFilteredLieGroup r :=
  ⟨fun _ => 0, fun _ => by
    change N.exp 0 ∈ M.layer _
    rw [(ExpDerivative.exponential N).1.1]
    exact Subgroup.one_mem _⟩

private theorem zeroPolynomial_eval (x : Fin r → ℝ) :
    (zeroPolynomial : AdaptedPolynomial M.toFilteredLieGroup r).eval x = 1 := by
  simp [zeroPolynomial, AdaptedPolynomial.eval, AdaptedPolynomial.logPolynomial,
    (ExpDerivative.exponential N).1.1]

private theorem wholeGroupHeight (B : AdaptedIntegralBasis M d) {Q₀ : ℝ} (hQ : 1 ≤ Q₀) :
    B.subgroupHeightAtMost ⊤ Q₀ := by
  refine ⟨?_, ⊤, d, B.basis.map (Submodule.topEquiv.symm), ?_, ?_⟩
  · rw [← M.layer_one]
    exact ⟨M.connected 1, M.rational 1⟩
  · ext x
    simp
  · intro i j
    change RationalEntryHeightAtMost (B.basis.repr (B.basis i) j) Q₀
    rw [Module.Basis.repr_self_apply]
    split
    · exact ⟨1, by norm_num, by simpa [rationalHeight] using hQ⟩
    · exact ⟨0, by norm_num, by simpa [rationalHeight] using hQ⟩

/-- For a zero character the ambient group itself is the middle group. -/
theorem zero_frequency (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A) (hn : 0 < n)
    (g : AdaptedPolynomial M.toFilteredLieGroup r) (T : Submodule ℝ N.Algebra) :
    CentralFactorization B A C n g.eval (0 : T →ₗ[ℝ] ℝ) := by
  let p : AdaptedPolynomial M.toFilteredLieGroup r := zeroPolynomial
  have hp (x : Fin r → ℝ) : p.eval x = 1 := zeroPolynomial_eval x
  have hQ : 1 ≤ Q A C := Q_one_le hA C
  refine ⟨⊤, p, g, p, ?_, ⟨hn, ?_⟩, ⟨1, by omega, by simpa using hQ, ?_⟩,
    fun x => by simp [hp], fun _ => Subgroup.mem_top _, fun _ _ => rfl,
    fun h => ⟨hp 0, h, hp 0⟩⟩
  · exact wholeGroupHeight B hQ
  · intro β j
    simp only [p, zeroPolynomial, map_zero, Finsupp.zero_apply, abs_zero]
    exact div_nonneg (by positivity : 0 ≤ Q A C) (by positivity)
  · intro β j
    exact ⟨0, by simp [p, zeroPolynomial]⟩

/-- Apply the conditional horizontal lemma and lift its coefficient errors at
the original filtration levels, for a trajectory that starts at the identity. -/
theorem split_at_top_frequency_conditional.{a, b}
    (horizontal : LongestBracketsSpec.horizontalStatement.{a,b}) :
    ∀ k r s C : ℕ, 0 < s → ∃ D L : ℕ,
      ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{a,b}) (d : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
        2 ≤ A → LongEnough A L n → ControlledCount A C d →
        N.lowerCentral (s + 1) = ⊥ → N.lowerCentral s ≠ ⊥ →
        B.structureConstantsHeightAtMost (Q A C) →
        ∀ (g : AdaptedPolynomial M.toFilteredLieGroup r)
          (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
          g.eval 0 = 1 → ControlledFrequency B A C η → HasVerticalFrequency M η F →
          ControlledObservable B A C F →
          LargeMean A C (mean (cube 0 n)
            (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
          ∃ W : Submodule ℝ (HorizontalSpace N),
            SplitConclusion B A D n (fun _ => W) g ∧
            ∀ X : Fin s → N.Algebra, (∀ i, horizontalProjection N (X i) ∈ W) →
              η (leftNestedBracket N s X) = 0 := by
  intro k r s C hs
  obtain ⟨E, L, hH⟩ := horizontal k r s hs C
  obtain ⟨D, hS⟩ := InvOutside.splitConstant.{a,b} k r (max C E)
  refine ⟨D, L, ?_⟩
  intro A n N d M B hA hn hd hcut hexact hB g η F hzero hη hF hLip havg
  obtain ⟨W, m, c, hc, hW, herr, hbr⟩ :=
    hH A n N d M B hA hn hd hcut hexact hB g η F hη hF hLip havg
  have hC := InvSize.boundsMonotone A C (max C E) hA (le_max_left _ _)
  have hE := InvSize.boundsMonotone A E (max C E) hA (le_max_right _ _)
  have hB' : B.structureConstantsHeightAtMost (Q A (max C E)) := by
    intro i j t
    obtain ⟨q, hq, h⟩ := hB i j t
    exact ⟨q, hq, h.trans hC.2⟩
  have hc' : ControlledHorizontalCoordinates B A (max C E) c := by
    refine ⟨hc.1.trans hE.1, hc.2.1.trans hE.1, ?_⟩
    intro i j
    obtain ⟨q, hq, h⟩ := hc.2.2 i j
    exact ⟨q, hq, h.trans hE.2⟩
  have hW' : ControlledSubspace A (max C E) (W.map c.toLinearMap) := by
    obtain ⟨t, b, hd', ht, hb, hi, hspan⟩ := hW
    exact ⟨t, b, hd'.trans hE.1, ht.trans hE.1, fun i j => (hb i j).trans hE.2, hi, hspan⟩
  refine ⟨W, hS N M d m n B A c W g hA hn.1 hB' hc' hW' hzero ?_, hbr⟩
  intro β hβ
  obtain ⟨l, t, ht, hsmall⟩ := herr β hβ
  refine ⟨l, t, ?_, ?_⟩
  · exact ⟨ht.1.trans hE.1, ht.2.1.trans hE.1,
      fun i j => (ht.2.2.1 i j).trans hE.2, ht.2.2.2⟩
  · obtain ⟨hn', hj, q, a, e, hq, hq', he⟩ := hsmall
    exact ⟨hn', hj, q, a, e, hq, hq'.trans hE.2, fun i =>
      ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hE.2 (by positivity))⟩⟩

/-- Map the logarithmic coefficients along a filtration-preserving Lie map
that intertwines the exponential maps. -/
def mapPolynomial (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (hL : ∀ i z, z ∈ M.lieLayer i → L z ∈ Y.lieLayer i)
    (g : AdaptedPolynomial M.toFilteredLieGroup r) :
    AdaptedPolynomial Y.toFilteredLieGroup r :=
  ⟨fun β => L (g.coefficient β), fun β => hL _ _ (g.mem_layer β)⟩

@[simp]
theorem mapPolynomial_eval (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (hL : ∀ i z, z ∈ M.lieLayer i → L z ∈ Y.lieLayer i)
    (q : N.G →* P.G) (hq : ∀ z, q (N.exp z) = P.exp (L z))
    (g : AdaptedPolynomial M.toFilteredLieGroup r) (x : Fin r → ℝ) :
    (mapPolynomial L hL g).eval x = q (g.eval x) := by
  simp only [mapPolynomial, AdaptedPolynomial.eval, AdaptedPolynomial.logPolynomial,
    hq, map_sum, map_smul]

/-- A realized quotient with the image lattice lets every invariant test
descend to a function on the quotient nilmanifold. -/
theorem descendObservable (q : N.G →* P.G) (hq : Function.Surjective q)
    (hLat : M.lattice.map q = Y.lattice) (F : M.Quotient → ℂ)
    (hF : ∀ a : N.G, q a = 1 → ∀ x : N.G,
      F (QuotientGroup.mk (a * x)) = F (QuotientGroup.mk x)) :
    ∃ F' : Y.Quotient → ℂ, ∀ x : N.G,
      F' (QuotientGroup.mk (q x)) = F (QuotientGroup.mk x) := by
  let f : M.Quotient → Y.Quotient := Quotient.lift
    (fun x : N.G => QuotientGroup.mk (q x)) (by
      intro x y h
      have hxy := QuotientGroup.eq.mp (Quotient.sound h :
        (QuotientGroup.mk x : M.Quotient) = QuotientGroup.mk y)
      apply QuotientGroup.eq.mpr
      rw [← map_inv, ← map_mul, ← hLat]
      exact ⟨x⁻¹ * y, hxy, rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨QuotientGroup.mk x, rfl⟩
  let F' (y : Y.Quotient) := F (hf y).choose
  refine ⟨F', fun x => ?_⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (hf (QuotientGroup.mk (q x))).choose
  have he : (QuotientGroup.mk (q x) : Y.Quotient) = QuotientGroup.mk (q w) := by
    have h := (hf (QuotientGroup.mk (q x))).choose_spec
    rw [← hw] at h
    exact h.symm
  have hm := QuotientGroup.eq.mp he
  rw [← hLat, ← map_inv, ← map_mul] at hm
  obtain ⟨γ, hγ, hqγ⟩ := hm
  let a := w * (x * γ)⁻¹
  have hqprod : q (x * γ) = q w := by
    rw [map_mul, hqγ, map_mul, map_inv, mul_inv_cancel_left]
  have hqa : q a = 1 := by
    rw [show a = w * (x * γ)⁻¹ from rfl, map_mul, map_inv, hqprod, mul_inv_cancel]
  have haw : a * (x * γ) = w := by dsimp [a]; group
  change F (hf (QuotientGroup.mk (q x))).choose = _
  rw [← hw, ← haw, hF a hqa, QuotientGroup.mk_mul_of_mem _ hγ]

/-- A surjective Lie map carries the last-term spans onto the target last term. -/
theorem quotient_topTerm {s : ℕ} (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
    (hL : Function.Surjective L) :
    (N.lowerCentral s).map L = P.lowerCentral s :=
  LieIdeal.lowerCentralSeries_map_eq (s - 1) hL

/-- Quotienting by the entire last term makes the class strictly smaller. -/
theorem quotient_class_drop {s : ℕ} (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
    (hL : Function.Surjective L)
    (hker : ∀ z ∈ N.lowerCentral s, L z = 0) :
    P.lowerCentral s = ⊥ := by
  rw [← quotient_topTerm L hL]
  refine le_antisymm ?_ bot_le
  intro z hz
  obtain ⟨w, rfl⟩ := LieIdeal.mem_map_of_surjective hL hz
  exact (LieSubmodule.mem_bot _).mpr (hker w.val w.property)

open InvVerticalSpec

private theorem weightedMean_finset {r : ℕ} {Z : Type*}
    (S : Finset (Point r)) (x : Point r → Z) (f : Z → ℂ) :
    weightedMean (fun i => x ((S.equivFin.symm i : S) : Point r)) (fun _ => 1) f =
      mean S (fun i => f (x i)) := by
  simp only [weightedMean, mean, one_mul]
  rw [S.equivFin.symm.sum_comp (fun j : S => f (x j.val))]
  exact congrArg (fun z : ℂ => z / (S.card : ℂ)) (Finset.sum_coe_sort S (fun j => f (x j)))

/-- Extract a surviving top character and retain agreement with the prescribed
character on the common Lie directions. -/
theorem retain_top_frequency :
    ∀ s k C : ℕ, ∃ D : ℕ,
      ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d e r : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
        (b : Module.Basis (Fin e) ℝ (N.lowerCentral s).toSubmodule)
        (F : M.Quotient → ℂ) (S : Finset (Point r)) (x : Point r → M.Quotient),
        2 ≤ A → N.lowerCentral (s + 1) = ⊥ →
        IsRationalCentralSpace M (N.lowerCentral s).toSubmodule →
        CentralBasisBounds B b A C → ControlledObservable B A C F →
        LargeMean A C (mean S (fun i => F (x i))) →
        ∃ (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (G : M.Quotient → ℂ),
          HasVerticalFrequency M η G ∧ FrequencyHeight b (Q A D) η ∧
          ControlledObservable B A C G ∧ LargeMean A D (mean S (fun i => G (x i))) ∧
          ∀ (T : Submodule ℝ N.Algebra) (ξ : T →ₗ[ℝ] ℝ), HasVerticalFrequency M ξ F →
            HasVerticalFrequency M ξ G ∧
            ∀ (z : (N.lowerCentral s).toSubmodule) (w : T), z.val = w.val → η z = ξ w := by
  intro s k C
  obtain ⟨D, hD⟩ := InvVertical.retention.{u,v} s k C C C
  refine ⟨D, ?_⟩
  intro A N d e r M B b F S x hA hcut hT hB hF havg
  obtain ⟨m, η, G, hExp, hmode⟩ := hD A N d e M B _ b F hA hcut hT hB hF
  obtain ⟨i, hi⟩ := hmode S.card (fun j => x (S.equivFin.symm j : S)) (fun _ => 1)
    (fun _ => by simpa using Q_one_le hA C) ((weightedMean_finset S x F).symm ▸ havg)
  have hlarge : LargeMean A D (mean S (fun j => G i (x j))) :=
    weightedMean_finset S x (G i) ▸ hi
  have hne : ∃ y, G i y ≠ 0 := by
    by_contra! hzero
    have hz : mean S (fun j => G i (x j)) = 0 := by simp [mean, hzero]
    change precision A D ≤ ‖mean S (fun j => G i (x j))‖ at hlarge
    rw [hz, norm_zero] at hlarge
    exact (not_le_of_gt (one_div_pos.mpr (Real.exp_pos _))) hlarge
  exact ⟨η i, G i, (hExp.2.2.1 i).1, (hExp.2.2.1 i).2.1, (hExp.2.2.1 i).2.2,
    hlarge, fun T ξ hξ => ⟨(hExp.2.2.2 T ξ hξ i).1, (hExp.2.2.2 T ξ hξ i).2 hne⟩⟩

/-- Lift the middle coefficients into the restricted model when its Lie map
realizes the same filtration on the middle Lie algebra. -/
theorem restrict_polynomial (J : P.Algebra →ₗ[ℝ] N.Algebra) (f : P.G →* N.G)
    (hExp : ∀ z : P.Algebra, f (P.exp z) = N.exp (J z))
    (g : AdaptedPolynomial M.toFilteredLieGroup r)
    (h : ∀ β, ∃ z ∈ Y.lieLayer (totalDegree β.val), J z = g.coefficient β) :
    ∃ p : AdaptedPolynomial Y.toFilteredLieGroup r, ∀ x, f (p.eval x) = g.eval x := by
  classical
  choose z hl hJ using h
  let p : AdaptedPolynomial Y.toFilteredLieGroup r := ⟨z, hl⟩
  refine ⟨p, fun x => ?_⟩
  simp [p, AdaptedPolynomial.eval, AdaptedPolynomial.logPolynomial, hExp, map_sum, map_smul, hJ]

private theorem monomial_scale (β : Fin r → ℕ) (a : ℝ) (x : Fin r → ℝ) :
    monomial β (fun i => a * x i) = a ^ totalDegree β * monomial β x := by
  simp only [monomial, mul_pow, Finset.prod_mul_distrib, totalDegree, Finset.prod_pow_eq_pow_sum]

/-- A common affine substitution preserves ordinary total-degree adaptation.
The sample with index one goes to the first point of the progression. -/
theorem progression_adapted (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (q : ℕ) (a : Point r) :
    ∃ p' : AdaptedPolynomial M.toFilteredLieGroup r,
      ∀ x, p'.eval x = p.eval (fun i => (a i : ℝ) + (q : ℝ) * (x i - 1)) := by
  obtain ⟨p₀, hp₀⟩ := Bracket.translation (F := M.toFilteredLieGroup) ⟨p, rfl⟩
    (fun i => a i - (q : ℤ))
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let p' : AdaptedPolynomial M.toFilteredLieGroup r :=
    ⟨fun β => ((q : ℝ) ^ totalDegree β.val) • p₀.coefficient β, fun β => by
      rw [← (hL _).1]
      apply (L.layer _).toSubmodule.smul_mem
      change p₀.coefficient β ∈ (L.layer (totalDegree β.val) : Set N.Algebra)
      rw [(hL _).1]
      exact p₀.mem_layer β⟩
  refine ⟨p', fun x => ?_⟩
  have he : p'.eval x = p₀.eval (fun i => (q : ℝ) * x i) := by
    simp only [p', AdaptedPolynomial.eval, AdaptedPolynomial.logPolynomial, monomial_scale,
      mul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro β _
    rw [← mul_smul, ← mul_smul, mul_comm]
  rw [he, congrFun hp₀]
  congr 1
  ext i
  simp only [Int.cast_sub, Int.cast_natCast]
  ring

open private controlled_section q_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private height_abs power_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

/-- Heights of a basis and of a functional in that basis control its
evaluation in ambient coordinates, even when the subspace is proper. -/
theorem frequency_bound_in_ambient (B : AdaptedIntegralBasis M d)
    {T : Submodule ℝ N.Algebra} (b : Module.Basis (Fin e) ℝ T)
    (η : T →ₗ[ℝ] ℝ) (hA : 2 ≤ A)
    (hd : ControlledCount A C d)
    (hb : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i : N.Algebra) j) (Q A C))
    (hη : FrequencyHeight b (Q A C) η) :
    ControlledFrequency B A ((C + 3) * 4 + 2) η := by
  classical
  have hed : e ≤ d := by
    have h := Submodule.finrank_le T
    rwa [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin, Fintype.card_fin] at h
  have he : ControlledCount A C (Fintype.card (Fin e)) := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hed).trans hd
  choose c hc hh using hb
  let U : Matrix (Fin d) (Fin e) ℚ := fun j i => c i j
  have hU (x : Fin e → ℝ) :
      RatNSpec.realMap U x = B.basis.equivFun ((b.equivFun.symm x : T) : N.Algebra) := by
    ext j
    change (∑ i, (c i j : ℝ) * x i) = B.basis.repr ((b.equivFun.symm x : T) : N.Algebra) j
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, hc, mul_comm]
  have hUinj : Function.Injective (RatNSpec.realMap U) := by
    intro x y h
    rw [hU, hU] at h
    exact b.equivFun.symm.injective (Subtype.ext (B.basis.equivFun.injective h))
  obtain ⟨V, hV, hVleft⟩ := controlled_section hA he U (fun j i => hh i j)
  have hcoord (z : T) : RatNSpec.realMap V (B.basis.equivFun z.val) = b.equivFun z := by
    have heq := hUinj (hVleft (b.equivFun z))
    simpa only [hU, LinearEquiv.symm_apply_apply] using heq
  let D := (C + 3) * 4
  have hmono := (InvSize.boundsMonotone A C D hA (by dsimp [D]; omega)).2
  have hpos : 0 ≤ Q A D := Real.exp_nonneg _
  have hdQ : (d : ℝ) ≤ Q A D := (hd.trans (power_le_Q hA C)).trans hmono
  have heQ : (e : ℝ) ≤ Q A D := (Nat.cast_le.mpr hed).trans hdQ
  have hbound (z : T) (i : Fin e) :
      |b.equivFun z i| ≤ ((d : ℝ) * Q A D) * ‖B.basis.equivFun z.val‖ := by
    rw [← hcoord z]
    change |∑ j, (V i j : ℝ) * B.basis.equivFun z.val j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, Q A D * ‖B.basis.equivFun z.val‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul (height_abs ⟨V i j, rfl, hV i j⟩)
        · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (B.basis.equivFun z.val) j
        · positivity
        · exact hpos
      _ = _ := by simp [mul_assoc]
  intro z
  have hz : η z = ∑ i, b.equivFun z i * η (b i) := by
    have hh := congrArg (fun z => η z) (b.sum_equivFun z)
    simpa only [map_sum, map_smul, smul_eq_mul] using hh.symm
  rw [hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin e, ((Q A D * Q A D) * ‖B.basis.equivFun z.val‖) * Q A D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have h₁ := (hbound z i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdQ hpos) (norm_nonneg _))
      have h₂ := (height_abs (hη i)).trans hmono
      exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    _ ≤ Q A (D + 2) * ‖B.basis.equivFun z.val‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right heQ (by positivity)).trans ?_
      have hpow : (Q A D * Q A D) * (Q A D * Q A D) ≤ Q A (D + 2) :=
        (mul_le_mul (q_mul hA D) (q_mul hA D) (mul_nonneg hpos hpos) (Real.exp_nonneg _)).trans
          (q_mul hA (D + 1))
      convert mul_le_mul_of_nonneg_right hpow (norm_nonneg (B.basis.equivFun z.val)) using 1
      ring

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private cutoff rationalBasis subgroupHeight smoothMono rationalMono
  constant constant_smooth constant_rational constant_eval from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRestore
open private heightCap cap_pos cap_le budget_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

/-- The same inductive assertion can be used for a prescribed class bound, and
with a specified start condition during induction. -/
private def FactorizationAtClass.{a,b} (s k r : ℕ) (initialized : Bool) : Prop :=
  ∀ C : ℕ, ∃ D L : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{a,b}) (d e : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T)
      (ξ : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
      (g : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → LongEnough A L n → N.lowerCentral (s + 1) = ⊥ →
      (initialized = true → g.eval 0 = 1) →
      IsRationalCentralSpace M T → CentralBasisBounds B a A C →
      FrequencyHeight a (Q A C) ξ →
      HasVerticalFrequency M ξ F → ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n)
        (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
      CentralFactorization B A D n g.eval ξ

private theorem controlledObservable_mono {B : AdaptedIntegralBasis M d}
    {F : M.Quotient → ℂ} {D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (h : ControlledObservable B A C F) : ControlledObservable B A D F := by
  have hQ := (InvSize.boundsMonotone A C D hA hCD).2
  exact ⟨fun z => (h.1 z).trans hQ, fun x y =>
    (h.2 x y).trans (mul_le_mul_of_nonneg_right hQ (quotientDistance_nonneg B x y))⟩

private theorem largeMean_mono {z : ℂ} {D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (h : LargeMean A C z) : LargeMean A D z :=
  (one_div_le_one_div_of_le (Real.exp_pos _)
    (InvSize.boundsMonotone A C D hA hCD).2).trans h

private theorem height_mono_cf {x S T : ℝ} (hST : S ≤ T) :
    RationalEntryHeightAtMost x S → RationalEntryHeightAtMost x T :=
  fun ⟨q, hq, hh⟩ => ⟨q, hq, hh.trans hST⟩

private theorem subgroupHeight_mono {B : AdaptedIntegralBasis M d} {H : Subgroup N.G}
    {S T : ℝ} (hST : S ≤ T) (h : B.subgroupHeightAtMost H S) : B.subgroupHeightAtMost H T := by
  obtain ⟨hr, V, l, b, hV, hb⟩ := h
  exact ⟨hr, V, l, b, hV, fun i j => height_mono_cf hST (hb i j)⟩

private theorem remove_initialization {s k r : ℕ}
    (hInd : FactorizationAtClass.{u,v} s k r true) :
    FactorizationAtClass.{u,v} s k r false := by
  intro C
  obtain ⟨E, hNorm⟩ := InvNormalize.initialReduction.{u,v} s k r C
  obtain ⟨G₀, hLat⟩ := Grids.ambientGrids.{u,v} s k
  let G := (C + 3) * (3 * G₀ + 1)
  let C' := max C E
  obtain ⟨D, L, hD⟩ := hInd C'
  let C'' := max C (max E (max G D))
  obtain ⟨D', hProd⟩ := InvOutside.products.{u,v} k r C''
  refine ⟨max D D', L, ?_⟩
  intro A n N d e M B T b ξ F g hA hn hs _ hT hB hξ hVert hF hMean
  have qle {i j : ℕ} (h : i ≤ j) : Q A i ≤ Q A j :=
    (InvSize.boundsMonotone A i j hA h).2
  have hc : C ≤ C' := le_max_left _ _
  have hC' : Q A C ≤ Q A C' := qle hc
  have hmB : CentralBasisBounds B b A C' :=
    ⟨hB.1.trans (InvSize.boundsMonotone A C C' hA hc).1,
      fun i j t => height_mono_cf hC' (hB.2.1 i j t),
      fun i j => height_mono_cf hC' (hB.2.2 i j)⟩
  have hmξ : FrequencyHeight b (Q A C') ξ := fun i => height_mono_cf hC' (hξ i)
  have hDmax : D ≤ max D D' := le_max_left _ _
  by_cases hzero : g.eval 0 = 1
  · obtain ⟨H, ε, p, γ, hH, hε, hγ, heq, hp, hf, h0⟩ :=
      hD A n N d e M B T b ξ F g hA hn hs (fun _ => hzero) hT hmB hmξ hVert
        (controlledObservable_mono hA hc hF) (largeMean_mono hA hc hMean)
    exact ⟨H, ε, p, γ, subgroupHeight_mono (qle hDmax) hH,
      smoothMono B hA hDmax hε, rationalMono B hA hDmax hγ, heq, hp, hf, h0⟩
  obtain ⟨p₀, a, ha, _⟩ :=
    hNorm B A (heightCap A C) hA hB.1 (cap_pos hA C) (cap_le A C) (rationalBasis B hB.2.1)
      hs g F hF
  obtain ⟨haSize, _, ⟨γ₀, hγ₀⟩, hp₀, hFa, hsample, hvert⟩ := ha
  let Fa : M.Quotient → ℂ := fun x => F (a • x)
  have hmean : mean (cube 0 n) (fun x => Fa (QuotientGroup.mk (p₀.eval (realPoint x)))) =
      mean (cube 0 n) (fun x => F (QuotientGroup.mk (g.eval (realPoint x)))) := by
    unfold mean Fa
    congr 1
    exact Finset.sum_congr rfl (fun x _ => hsample x)
  obtain ⟨H, ε, p, γ, hH, hε, hγ, heq, hp, hf, _⟩ :=
    hD A n N d e M B T b ξ Fa p₀ hA hn hs (fun _ => hp₀) hT hmB hmξ (hvert T ξ hVert)
      (controlledObservable_mono hA (le_max_right _ _) hFa)
      (hmean.symm ▸ largeMean_mono hA hc hMean)
  have hc'' : C ≤ C'' := le_max_left _ _
  have he'' : E ≤ C'' := by dsimp [C'']; omega
  have hg'' : G ≤ C'' := by dsimp [C'']; omega
  have hd'' : D ≤ C'' := by dsimp [C'']; omega
  have hCount := hB.1.trans (InvSize.boundsMonotone A C C'' hA hc'').1
  have hB'' : B.structureConstantsHeightAtMost (Q A C'') :=
    fun i j t => height_mono_cf (qle hc'') (hB.2.1 i j t)
  have hSize : ∀ j, |B.basis.repr (N.log a) j| ≤ Q A E := by
    intro j
    simpa only [ChartSpec.logCoords, Module.Basis.equivFun_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (ChartSpec.logCoords B.basis a) j).trans haSize
  obtain ⟨inner, outer, _, houter, hGrid, hDen⟩ :=
    hLat N d (heightCap A C) M B hs (cap_pos hA C) (rationalBasis B hB.2.1)
  have hDen₀ : ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C'' ∧
      ∀ j, ∃ z : ℤ, (q : ℝ) * B.basis.repr (N.log γ₀) j = (z : ℝ) :=
    ⟨outer, hGrid.1, (Nat.cast_le.mpr houter).trans
      ((budget_le hA hB.1 (cap_pos hA C) (cap_le A C) G₀).trans (qle hg'')),
      hDen γ₀ γ₀.property⟩
  obtain ⟨ε₁, hε₁, hεbound⟩ := (hProd N M d n B A _ ε hA hCount hB'').1
    (smoothMono B hA he'' (constant_smooth B hn.1 a hSize)) (smoothMono B hA hd'' hε)
  obtain ⟨γ₁, hγ₁, hγbound⟩ := (hProd N M d n B A γ _ hA hCount hB'').2
    (rationalMono B hA hd'' hγ) (constant_rational B γ₀ hDen₀)
  refine ⟨H, ε₁, p, γ₁, subgroupHeight_mono (qle hDmax) hH,
    smoothMono B hA (le_max_right _ _) hεbound,
    rationalMono B hA (le_max_right _ _) hγbound, ?_, hp, hf, fun h => (hzero h).elim⟩
  intro x
  rw [hγ₀ x, heq x, hε₁, hγ₁, constant_eval, constant_eval]
  group

private theorem length_mono {A : ℝ} {C D n : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (h : LongEnough A D n) : LongEnough A C n :=
  ⟨h.1, ((InvSize.boundsMonotone A C D hA hCD).1).trans h.2⟩

/-- Losing a controlled factor of the side length preserves the logarithmic
length condition after increasing the input exponent by a fixed amount. -/
theorem length_after_restriction {A : ℝ} {C L n m : ℕ} (hA : 2 ≤ A)
    (hn : LongEnough A (max C L + 1) n) (hm : 0 < m)
    (hscale : (n : ℝ) / Q A C ≤ (m : ℝ)) : LongEnough A L m := by
  have hlog : Real.log (n : ℝ) - power A C ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (div_pos (Nat.cast_pos.mpr hn.1) (Real.exp_pos _) : 0 < (n : ℝ) / Q A C) hscale
    simpa [Real.log_div (Nat.cast_ne_zero.mpr hn.1.ne') (Real.exp_ne_zero _), Q] using h
  have hadd : power A L + power A C ≤ power A (max C L + 1) := by
    have hc := (InvSize.boundsMonotone A C (max C L) hA (le_max_left _ _)).1
    have hl := (InvSize.boundsMonotone A L (max C L) hA (le_max_right _ _)).1
    unfold power at *
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A ^ max C L by positivity)]
  exact ⟨hm, by linarith [hn.2]⟩

private theorem mem_cube_iff {r n : ℕ} {x : Point r} :
    x ∈ cube 0 n ↔ ∀ i, 1 ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [cube, box, Fintype.mem_piFinset]

private def boxEquiv (r n : ℕ) : (Fin r → Fin n) ≃ (cube (0 : Point r) n : Finset (Point r)) where
  toFun x := ⟨InvFreezeSpec.boxPoint x, mem_cube_iff.mpr (fun i => by
    have hi : ((x i : ℕ) : ℤ) < n := by exact_mod_cast (x i).isLt
    simp only [InvFreezeSpec.boxPoint]
    omega)⟩
  invFun x i := ⟨(x.val i - 1).toNat, by
    have hi := mem_cube_iff.mp x.property i
    omega⟩
  left_inv x := by
    ext i
    simp [InvFreezeSpec.boxPoint]
  right_inv x := by
    apply Subtype.ext
    funext i
    have hi := mem_cube_iff.mp x.property i
    change (((x.val i - 1).toNat : ℕ) : ℤ) + 1 = x.val i
    omega

/-- The two existing sample representations enumerate exactly the same
integer cube, including the single point when the number of variables is zero. -/
theorem boxAverage_eq_mean {r n : ℕ} (f : Point r → ℂ) :
    InvFreezeSpec.boxAverage (r := r) n (fun i => f (InvFreezeSpec.boxPoint i)) =
      mean (cube 0 n) f := by
  classical
  let E := boxEquiv r n
  have hcard := Fintype.card_congr E
  simp only [Fintype.card_coe] at hcard
  unfold InvFreezeSpec.boxAverage finiteAverage mean
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard]
  congr 1
  exact (E.sum_comp (fun j => f j.val)).trans (Finset.sum_coe_sort _ f)

private theorem trivial_class (h : N.lowerCentral 1 = ⊥)
    {T : Submodule ℝ N.Algebra} (η : T →ₗ[ℝ] ℝ) : η = 0 := by
  ext z
  have hz : z.val ∈ N.lowerCentral 1 := by simp [NilpotentLieGroup.lowerCentral]
  rw [h] at hz
  have hzero : z = 0 := Subtype.ext ((LieSubmodule.mem_bot _).mp hz)
  simp [hzero]

private theorem class_zero (k r : ℕ) : FactorizationAtClass.{u,v} 0 k r false := by
  intro C
  refine ⟨C, 0, ?_⟩
  intro A n N d e M B T b η F g hA hn hs _ _ _ _ _ _ _
  rw [trivial_class hs η]
  exact zero_frequency B hA hn.1 g T

open private integral_of_equivariance from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private heightOfLinearMap from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRestore

/-- The image character uses a basis selected from the images of the original
basis. Consequently its frequencies keep their original height bound. -/
theorem image_character
    (L : N.Algebra →ₗ[ℝ] P.Algebra)
    {T : Submodule ℝ N.Algebra} (a : Module.Basis (Fin e) ℝ T) (ξ : T →ₗ[ℝ] ℝ)
    (hker : ∀ z : T, L z.val = 0 → ξ z = 0) :
    ∃ (m : ℕ) (a' : Module.Basis (Fin m) ℝ (T.map L)) (j : Fin m → Fin e)
      (ξ' : (T.map L) →ₗ[ℝ] ℝ),
      (∀ i, (a' i : P.Algebra) = L (a (j i) : N.Algebra)) ∧
      (∀ z : T, ξ' ⟨L z.val, Submodule.mem_map_of_mem z.property⟩ = ξ z) := by
  classical
  let l : T →ₗ[ℝ] (T.map L) := L.restrict (fun _ hz => Submodule.mem_map_of_mem hz)
  have hl : Function.Surjective l := by
    intro z
    obtain ⟨x, hx, he⟩ := z.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  obtain ⟨κ, j, hj, hspan, hli⟩ := exists_linearIndependent' ℝ (fun i => l (a i))
  let : Finite κ := Finite.of_injective j hj
  let : Fintype κ := Fintype.ofFinite κ
  let f := Fintype.equivFin κ
  have hspan' : Submodule.span ℝ (Set.range ((fun i => l (a i)) ∘ j)) = ⊤ := by
    rw [hspan]
    change Submodule.span ℝ (Set.range (l ∘ a)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hl]
  let ab := Module.Basis.mk hli hspan'.ge
  let a' := ab.reindex f
  let J : (T.map L) →ₗ[ℝ] T := ab.constr ℝ (fun i => a (j i))
  have hJ : l.comp J = LinearMap.id := by
    apply ab.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply, show J (ab i) = a (j i) from
      Module.Basis.constr_basis ab ℝ _ i, Module.Basis.mk_apply]
    rfl
  refine ⟨Fintype.card κ, a', j ∘ f.symm, ξ.comp J, ?_, ?_⟩
  · intro i
    rw [show a' i = ab (f.symm i) by simp [a'], Module.Basis.mk_apply]
    rfl
  · intro z
    have hz : l (J (l z) - z) = 0 := by
      have hh := LinearMap.congr_fun hJ (l z)
      change l (J (l z)) = l z at hh
      rw [map_sub, hh, sub_self]
    have hz' : ξ (J (l z) - z) = 0 := hker _ (congrArg Subtype.val hz)
    change ξ (J (l z)) = ξ z
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz')

/-- Vertical equivariance and integrality pass to the image of a surviving
central space when the original test is the pullback of a nonzero test. -/
theorem descended_frequency {s : ℕ} (hcut : P.lowerCentral (s + 1) = ⊥)
    (q : N.G →* P.G) (hq : Function.Surjective q)
    (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) (hL : Function.Surjective L)
    (hExp : ∀ z, q (N.exp z) = P.exp (L z))
    {T : Submodule ℝ N.Algebra} (ξ : T →ₗ[ℝ] ℝ)
    (ξ' : T.map L.toLinearMap →ₗ[ℝ] ℝ)
    (hξ' : ∀ z : T, ξ' ⟨L z.val, Submodule.mem_map_of_mem z.property⟩ = ξ z)
    (F : M.Quotient → ℂ) (F' : Y.Quotient → ℂ)
    (hF : HasVerticalFrequency M ξ F)
    (hEq : ∀ x : N.G, F' (QuotientGroup.mk (q x)) = F (QuotientGroup.mk x))
    (hne : ∃ y, F' y ≠ 0) :
    HasVerticalFrequency Y ξ' F' := by
  have hCentral (z : T.map L.toLinearMap) (x : P.Algebra) : ⁅z.val, x⁆ = 0 := by
    obtain ⟨w, hw, he⟩ := z.property
    obtain ⟨v, rfl⟩ := hL x
    rw [← he]
    change ⁅L w, L v⁆ = 0
    rw [← LieHom.map_lie, hF.1 ⟨w, hw⟩ v, map_zero]
  have hVert (z : T.map L.toLinearMap) (y : Y.Quotient) :
      F' (P.exp z.val • y) = additivePhase (ξ' z) * F' y := by
    obtain ⟨w, hw, he⟩ := z.property
    let z₀ : T := ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hq x
    have hz : z = ⟨L z₀.val, Submodule.mem_map_of_mem z₀.property⟩ :=
      Subtype.ext he.symm
    rw [hz, hξ' z₀]
    change F' (QuotientGroup.mk (P.exp (L z₀.val) * q x)) = _
    rw [← hExp, ← map_mul, hEq, hEq]
    exact hF.2.2 z₀ (QuotientGroup.mk x)
  exact ⟨hCentral, integral_of_equivariance hcut hCentral hVert hne, hVert⟩

open private radialBound norm_basisCoords_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairObservable
open private quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- Controlled logarithmic sections give the required estimate for the
observable descended to the quotient with the image lattice. -/
theorem controlled_quotient_observable :
    ∀ s k C : ℕ, ∃ D : ℕ,
      ∀ (A : ℝ) (N P : NilpotentLieGroup.{u,v}) (d e : ℕ)
        (M : FilteredNilmanifold N k) (Y : FilteredNilmanifold P k)
        (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
        (q : N.G →* P.G) (S : P.Algebra →ₗ[ℝ] N.Algebra),
        2 ≤ A → ControlledCount A C d → e ≤ d →
        N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
        Function.Surjective q → (∀ z, q (N.exp (S z)) = P.exp z) →
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (S (E.basis i)) j) (Q A C)) →
        ∀ (F : M.Quotient → ℂ) (F' : Y.Quotient → ℂ),
          ControlledObservable B A C F →
          (∀ x : N.G, F' (QuotientGroup.mk (q x)) = F (QuotientGroup.mk x)) →
          ControlledObservable E A D F' := by
  intro s k C
  obtain ⟨c, hStep⟩ := ChainMetric.singleStep.{u,v} s k
  let D₀ := max C ((C + 3) * (3 * c + 1))
  refine ⟨D₀ + 2, ?_⟩
  intro A N P d e M Y B E q S hA hd he hcut hB hq hExp hS F F' hF hF'
  have hQ := (InvSize.boundsMonotone A C D₀ hA (le_max_left _ _)).2
  have hQ₀ : 0 ≤ Q A D₀ := Real.exp_nonneg _
  have hs : ∀ g : N.G, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.stepCost 1 g ≤ Q A D₀ * ‖ChartSpec.logCoords B.basis g‖ := by
    intro g hg
    refine (hStep N d (heightCap A C) M B hcut (cap_pos hA C) (rationalBasis B hB) g hg).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((budget_le hA hd (cap_pos hA C) (cap_le A C) c).trans
        (InvSize.boundsMonotone A _ D₀ hA (le_max_right _ _)).2)
      (norm_nonneg _)
  have hRad (i : Fin e) (t : ℝ) :
      B.chainDistance 1 (N.exp (t • S (E.basis i))) ≤ (Q A D₀ * Q A D₀) * |t| :=
    radialBound B _ (Real.exp_pos _) hQ₀
      (norm_basisCoords_le B.basis _ hQ₀ (fun j => height_mono_cf hQ (hS i j))) hs t
  have hdist (x y : N.G) :
      ‖F' (QuotientGroup.mk (q x)) - F' (QuotientGroup.mk (q y))‖ ≤
        Q A C * B.chainDistance x y := by
    rw [hF', hF']
    exact (hF.2 _ _).trans (mul_le_mul_of_nonneg_left (quotientDistance_le B x y) (Real.exp_nonneg _))
  have hE : (e : ℝ) ≤ Q A D₀ :=
    (Nat.cast_le.mpr he).trans ((hd.trans (power_le_Q hA C)).trans hQ)
  have hCoeff : Q A C * ((e : ℝ) * (Q A D₀ * Q A D₀)) ≤ Q A (D₀ + 2) := by
    calc
      _ ≤ Q A D₀ * (Q A D₀ * (Q A D₀ * Q A D₀)) := by
        gcongr
      _ = (Q A D₀ * Q A D₀) * (Q A D₀ * Q A D₀) := by ring
      _ ≤ Q A (D₀ + 1) * Q A (D₀ + 1) :=
        mul_le_mul (q_mul hA D₀) (q_mul hA D₀) (mul_nonneg hQ₀ hQ₀) (Real.exp_nonneg _)
      _ ≤ _ := q_mul hA (D₀ + 1)
  constructor
  · intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hq y
    rw [hF']
    exact (hF.1 x).trans ((InvSize.boundsMonotone A C (D₀ + 2) hA (by dsimp [D₀]; omega)).2)
  · intro x y
    have h := InvPairObservable.quotientLipschitz_of_radialSection B E q S hq hExp
      _ _ (mul_nonneg hQ₀ hQ₀) (Real.exp_pos _) hRad F' hdist x y
    exact h.trans (mul_le_mul_of_nonneg_right hCoeff (quotientDistance_nonneg E x y))

/-- A central subspace with a bounded rational basis is the logarithm of a
rational subgroup of the same nilmanifold. -/
theorem rationalCentralSpace_of_basis (B : AdaptedIntegralBasis M d)
    {T : Submodule ℝ N.Algebra} (a : Module.Basis (Fin e) ℝ T)
    (hA : 2 ≤ A) (hB : CentralBasisBounds B a A C)
    (hCentral : ∀ (z : T) (x : N.Algebra), ⁅z.val, x⁆ = 0) :
    IsRationalCentralSpace M T := by
  let S : LieSubalgebra ℝ N.Algebra :=
    ⟨T, fun {x y} hx _ => by
      change ⁅x, y⁆ ∈ T
      have hh := hCentral ⟨x, hx⟩ y
      change ⁅x, y⁆ = 0 at hh
      rw [hh]
      exact T.zero_mem⟩
  obtain ⟨c, hSub⟩ := Grids.subgroupGrids.{u,v} k k
  obtain ⟨H, hH, hRat, _⟩ := hSub N d (heightCap A C) M B S e a
    (cutoff N M) (cap_pos hA C) (rationalBasis B hB.2.1)
    (fun i j => by
      obtain ⟨q, hq, hh⟩ := hB.2.2 i j
      exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor hh)⟩)
  refine ⟨hCentral, H, hRat, ?_⟩
  ext z
  change z ∈ T ↔ N.exp z ∈ (H : Set N.G)
  rw [hH]
  exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, he⟩ =>
    (Bch.diffeomorphism N).1.injective he ▸ hw⟩

private theorem quotient_at_top {s k r : ℕ}
    (ih : FactorizationAtClass.{u,v} s k r false) :
    ∀ C : ℕ, ∃ D L : ℕ,
      ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d e t : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
        (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T)
        (b : Module.Basis (Fin t) ℝ (N.lowerCentral (s + 1)).toSubmodule)
        (ξ : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
        (g : AdaptedPolynomial M.toFilteredLieGroup r),
        2 ≤ A → LongEnough A L n → N.lowerCentral (s + 2) = ⊥ →
        CentralBasisBounds B a A C → CentralBasisBounds B b A C →
        FrequencyHeight a (Q A C) ξ →
        HasVerticalFrequency M ξ F → ControlledObservable B A C F →
        LargeMean A C (mean (cube 0 n)
          (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
        (∀ z : T, z.val ∈ N.lowerCentral (s + 1) → ξ z = 0) →
        (∀ z : (N.lowerCentral (s + 1)).toSubmodule, ∀ x : N.G,
          F (QuotientGroup.mk (N.exp z.val * x)) = F (QuotientGroup.mk x)) →
        CentralFactorization B A D n g.eval ξ := by
  intro C
  obtain ⟨c, hGeom⟩ := Grids.quotientGrids.{u,v} (s + 1) k
  let E := max C ((C + 3) * (3 * c + 1))
  let G := (E + 3) * 4
  obtain ⟨D₀, hF₀⟩ := controlled_quotient_observable.{u,v} (s + 1) k G
  let G' := (G + 3) * 4
  let H₀ := max G' D₀
  obtain ⟨D₁, L, hInd⟩ := ih H₀
  let H₁ := max H₀ D₁
  obtain ⟨D, hLift⟩ := InvRestore.liftCentralQuotient.{u,v} k r H₁
  refine ⟨D, L, ?_⟩
  intro A n N d e t M B T a b ξ F g hA hn hcut ha hb hξ hvert hF hAvg hξker hFker
  have qle {i j : ℕ} (h : i ≤ j) : Q A i ≤ Q A j :=
    (InvSize.boundsMonotone A i j hA h).2
  have cle {i j m : ℕ} (h : i ≤ j) (hd : ControlledCount A i m) :
      ControlledCount A j m := hd.trans (InvSize.boundsMonotone A i j hA h).1
  have hcE : C ≤ E := le_max_left _ _
  have heG : E ≤ G := by dsimp [G]; omega
  have hcG := hcE.trans heG
  have hgG' : G ≤ G' := by dsimp [G']; omega
  have hg'₀ : G' ≤ H₀ := le_max_left _ _
  have hg₀ := hgG'.trans hg'₀
  have h₀₁ : H₀ ≤ H₁ := le_max_left _ _
  have hD₁ : D₁ ≤ H₁ := le_max_right _ _
  let I := N.lowerCentral (s + 1)
  obtain ⟨U, _, hU, _, _, P, Y, f, L, S, m, bQ, hm, _, _, _, hKer, hSL, hf,
    hS, hLat, hLayer, hL, hSmat, _, _, _, E', hChange, hStruct⟩ :=
    hGeom N d (heightCap A C) M B I t b hcut (cap_pos hA C) (rationalBasis B ha.2.1)
      (fun i j => by
        obtain ⟨q, hq, hh⟩ := hb.2.2 i j
        exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor hh)⟩)
  let q : N.G →* P.G := f.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  have hq : Function.Surjective q :=
    f.symm.surjective.comp QuotientGroup.mk_surjective
  have hqexp (z : N.Algebra) : q (N.exp z) = P.exp (L z) :=
    f.injective (by simpa [q] using (hf z).symm)
  have hProjection (K : Subgroup P.G) (J : Subgroup N.G)
      (h : K.map f.toMonoidHom = J.map (QuotientGroup.mk' U)) : J.map q = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hx : (QuotientGroup.mk' U) y ∈ K.map f.toMonoidHom := h.symm ▸
        (show (QuotientGroup.mk' U) y ∈ J.map (QuotientGroup.mk' U) from ⟨y, hy, rfl⟩)
      obtain ⟨z, hz, he⟩ := hx
      have hh : z = q y := f.injective (by simpa [q] using he)
      exact hh ▸ hz
    · intro hx
      have he : f x ∈ J.map (QuotientGroup.mk' U) :=
        h ▸ (show f x ∈ K.map f.toMonoidHom from ⟨x, hx, rfl⟩)
      obtain ⟨z, hz, he⟩ := he
      exact ⟨z, hz, f.injective (by simpa [q] using he)⟩
  have hqLat := hProjection _ _ hLat
  have hqLayer (i : ℕ) := hProjection _ _ (hLayer i)
  have hLlayer (i : ℕ) (z : N.Algebra) (hz : z ∈ M.lieLayer i) : L z ∈ Y.lieLayer i := by
    change P.exp (L z) ∈ Y.layer i
    rw [← hqexp, ← hqLayer]
    exact ⟨N.exp z, hz, rfl⟩
  have hqker (z : N.G) (hz : q z = 1) : z ∈ N.exp '' (I : Set N.Algebra) := by
    rw [← hU]
    have hg : QuotientGroup.mk' U z = 1 := by
      have hh := congrArg (fun x => f x) hz
      simpa [q] using hh
    exact (QuotientGroup.eq_one_iff z).mp hg
  obtain ⟨F', hEq⟩ := descendObservable q hq hqLat F (fun x hx y => by
    obtain ⟨z, hz, rfl⟩ := hqker x hx
    exact hFker ⟨z, hz⟩ y)
  let p : AdaptedPolynomial Y.toFilteredLieGroup r := mapPolynomial L.toLinearMap hLlayer g
  have hAvg' : mean (cube 0 n) (fun x => F' (QuotientGroup.mk (p.eval (realPoint x)))) =
      mean (cube 0 n) (fun x => F (QuotientGroup.mk (g.eval (realPoint x)))) := by
    simp only [p, mapPolynomial_eval _ _ q hqexp, hEq]
  have hF'ne : ∃ y, F' y ≠ 0 := by
    by_contra! hz
    have he : mean (cube 0 n) (fun x => F' (QuotientGroup.mk (p.eval (realPoint x)))) = 0 :=
      by simp [mean, hz]
    rw [← hAvg', he] at hAvg
    exact (not_le_of_gt (show 0 < precision A C from one_div_pos.mpr (Real.exp_pos _)))
      (by simpa [LargeMean] using hAvg)
  have hKernel (z : N.Algebra) : L z = 0 ↔ z ∈ I := by
    change z ∈ L.toLinearMap.ker ↔ _
    rw [hKer]
    rfl
  have hPk : P.lowerCentral (s + 1) = ⊥ :=
    quotient_class_drop L hSL.surjective (fun z hz => (hKernel z).mpr hz)
  obtain ⟨l, a', j, ξ', ha', hξ'⟩ := image_character L.toLinearMap a ξ
    (fun z hz => hξker z ((hKernel z.val).mp hz))
  have hVert' := descended_frequency hPk q hq L hSL.surjective hqexp ξ ξ' hξ' F F' hvert hEq hF'ne
  have hBudget : (GridsSpec.budget d (heightCap A C) c : ℝ) ≤ Q A E :=
    (budget_le hA ha.1 (cap_pos hA C) (cap_le A C) c).trans (qle (le_max_right _ _))
  have hdm : ControlledCount A E m := cle hcE ((Nat.cast_le.mpr hm).trans ha.1)
  have hChange₀ (i j : Fin m) := height_mono_cf hBudget (hChange.1 i j)
  have hChange₁ (i j : Fin m) := height_mono_cf hBudget (hChange.2 i j)
  have hL₀ (i j) := height_mono_cf hBudget (hL i j)
  have hS₀ (i j) := height_mono_cf hBudget (hSmat i j)
  have hLmat (i : Fin d) (j : Fin m) :
      RationalEntryHeightAtMost (E'.basis.repr (L (B.basis i)) j) (Q A G) :=
    heightOfLinearMap E'.basis bQ (LinearMap.id) hA hdm hChange₁ _ (hL₀ i) j
  have hSMat (i : Fin m) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (S (E'.basis i)) j) (Q A G) :=
    heightOfLinearMap B.basis bQ S hA hdm hS₀ _ (hChange₀ i) j
  have hLmat' (i : Fin d) (j : Fin m) := hLmat i j
  have hAbasis (i : Fin l) (j' : Fin m) :
      RationalEntryHeightAtMost (E'.basis.repr (a' i : P.Algebra) j') (Q A G') := by
    rw [ha']
    exact heightOfLinearMap E'.basis B.basis L.toLinearMap hA (cle hcG ha.1)
      hLmat' _ (fun j' => height_mono_cf (qle hcG) (ha.2.2 (j i) j')) j'
  have hStruct₀ : E'.structureConstantsHeightAtMost (Q A H₀) := by
    intro i j t
    obtain ⟨a, he, hh⟩ := hStruct i j t
    exact ⟨a, he, hh.trans (hBudget.trans (qle (heG.trans hg₀)))⟩
  have hCentralBounds : CentralBasisBounds E' a' A H₀ :=
    ⟨cle (heG.trans hg₀) hdm, hStruct₀,
      fun i j => height_mono_cf (qle hg'₀) (hAbasis i j)⟩
  have hRational := rationalCentralSpace_of_basis E' a' hA hCentralBounds hVert'.1
  have hFH := hF₀ A N P d m M Y B E' q S hA (cle hcG ha.1) hm hcut
    (fun i j t => height_mono_cf (qle hcG) (ha.2.1 i j t))
    hq (fun z => by rw [hqexp, hSL]) hSMat F F' (controlledObservable_mono hA hcG hF) hEq
  have hHeight' : FrequencyHeight a' (Q A H₀) ξ' := by
    intro i
    have hh := hξ' (a (j i))
    change ξ' _ = _ at hh
    have hi : a' i = ⟨L (a (j i) : N.Algebra), Submodule.mem_map_of_mem (a (j i)).property⟩ :=
      Subtype.ext (ha' i)
    have hval : ξ' (a' i) = ξ (a (j i)) := (congrArg ξ' hi).trans hh
    exact hval.symm ▸ height_mono_cf (qle (hcG.trans hg₀)) (hξ (j i))
  obtain ⟨H', ε', p', γ', hH', hε', hγ', heq', hp', hf', hzero'⟩ :=
    hInd A n P m l Y E' _ a' ξ' F' p hA hn hPk (fun h => by cases h)
      hRational hCentralBounds hHeight' hVert'
      (controlledObservable_mono hA (le_max_right _ _) hFH)
      (hAvg'.symm ▸ largeMean_mono hA (hcG.trans hg₀) hAvg)
  let bKer : Module.Basis (Fin t) ℝ L.toLinearMap.ker :=
    b.map (LinearEquiv.ofEq _ _ hKer.symm)
  have hbc (i j) : RationalEntryHeightAtMost (B.basis.repr (bKer i : N.Algebra) j) (Q A H₁) :=
    height_mono_cf (qle (hcG.trans (hg₀.trans h₀₁))) (hb.2.2 i j)
  obtain ⟨ε, p₁, γ, hH, hε, hγ, _, heq, hp, hf, hzero⟩ :=
    hLift N P M Y d m n B E' A q L S t bKer T _ ξ ξ' g hA
      (cle (hcG.trans (hg₀.trans h₀₁)) ha.1) hm
      (fun i j t => height_mono_cf (qle (hcG.trans (hg₀.trans h₀₁))) (ha.2.1 i j t))
      (fun z hz x => topTerm_central (by omega : 0 < s + 1) hcut ⟨z, (hKernel z).mp hz⟩ x)
      hqexp hSL hS (fun i j => height_mono_cf (qle (hg₀.trans h₀₁)) (hSMat i j))
      hbc (fun z => Submodule.mem_map_of_mem z.property)
      (fun z z' hz => (hξ' z).symm.trans (congrArg ξ' (Subtype.ext hz)))
      H' ε' p' γ' (subgroupHeight_mono (qle hD₁) hH') (smoothMono E' hA hD₁ hε')
      (rationalMono E' hA hD₁ hγ')
      (fun x => (mapPolynomial_eval L.toLinearMap hLlayer q hqexp g x).symm.trans (heq' x))
      hp' hf' (fun hz => hzero' (by rw [show p.eval 0 = q (g.eval 0) from
        mapPolynomial_eval L.toLinearMap hLlayer q hqexp g 0, hz, map_one]))
  exact ⟨H'.comap q, ε, p₁, γ, hH, hε, hγ, heq, hp, hf, hzero⟩

open private subgroupBasis liftBounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRestore
open private matrixExponent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem embed_factorization (B : AdaptedIntegralBasis M d)
    (E : AdaptedIntegralBasis Y e) (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (he : e ≤ d) (hB : B.structureConstantsHeightAtMost (Q A C))
    (f : P.G →* N.G) (hf : Function.Injective f)
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (hJ : Function.Injective J)
    (hExp : ∀ z, f (P.exp z) = N.exp (J z))
    (hLay : ∀ i z, z ∈ Y.lieLayer i → J z ∈ M.lieLayer i)
    (hCoord : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) (Q A C))
    {T : Submodule ℝ N.Algebra} (ξ : T →ₗ[ℝ] ℝ)
    (p : AdaptedPolynomial Y.toFilteredLieGroup r)
    (hFac : CentralFactorization E A C n p.eval
      (ξ.comp (J.toLinearMap.restrict (p := T.comap J.toLinearMap) (q := T) (fun _ h => h)))) :
    CentralFactorization B A (matrixExponent C) n (fun x => f (p.eval x)) ξ := by
  obtain ⟨H, ε, u, γ, hH, hε, hγ, hEq, hu, hξ, h0⟩ := hFac
  obtain ⟨U, l, a, hU, ha⟩ := subgroupBasis E H hH
  let V := U.map J
  let eqV : U ≃ₗ[ℝ] V := U.toSubmodule.equivMapOfInjective J.toLinearMap hJ
  let a' := a.map eqV
  have hCount : ControlledCount A C e := (Nat.cast_le.mpr he).trans hd
  have hCE : C ≤ matrixExponent C := by unfold matrixExponent; omega
  have hGE : (C + 3) * 4 ≤ matrixExponent C := by unfold matrixExponent; omega
  have hV : (V : Set N.Algebra) = N.exp ⁻¹' (H.map f : Set N.G) := by
    ext z
    change (∃ v ∈ U, J v = z) ↔ N.exp z ∈ H.map f
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨P.exp v, ?_, hExp v⟩
      change v ∈ P.exp ⁻¹' (H : Set P.G)
      rw [← hU]
      exact hv
    · rintro ⟨x, hx, he⟩
      have h1 : P.exp (P.log x) = x := (Bch.diffeomorphism P).2.1 x
      refine ⟨P.log x, ?_, (Bch.diffeomorphism N).1.injective ?_⟩
      · change P.log x ∈ (U : Set P.Algebra)
        rw [hU]
        change P.exp (P.log x) ∈ H
        rwa [h1]
      · rw [← hExp, h1, he]
  have hHeight : B.subgroupHeightAtMost (H.map f) (Q A (matrixExponent C)) :=
    subgroupHeight B hA
      (fun i j t => height_mono_cf (InvSize.boundsMonotone A C _ hA hCE).2 (hB i j t))
      _ V l a' hV (fun i j => by
        have h := heightOfLinearMap B.basis E.basis J.toLinearMap hA hCount hCoord
          (a i : P.Algebra) (ha i) j
        exact height_mono_cf (InvSize.boundsMonotone A _ _ hA hGE).2 h)
  let lift := mapPolynomial J.toLinearMap hLay (r := r)
  have hEval (q : AdaptedPolynomial Y.toFilteredLieGroup r) (x : Fin r → ℝ) :
      (lift q).eval x = f (q.eval x) := mapPolynomial_eval J.toLinearMap hLay f hExp q x
  refine ⟨H.map f, lift ε, lift u, lift γ, hHeight,
    (liftBounds B E J.toLinearMap hLay hA hd hCount hCoord ε).1 hε,
    (liftBounds (n := n) B E J.toLinearMap hLay hA hd hCount hCoord γ).2 hγ, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hEval, ← map_mul, ← hEq]
  · intro x
    rw [hEval]
    exact ⟨u.eval x, hu x, rfl⟩
  · intro z hz
    obtain ⟨x, hx, he⟩ := hz
    have hJx : J (P.log x) = z.val := (Bch.diffeomorphism N).1.injective (by
      rw [← hExp, (Bch.diffeomorphism P).2.1 x, he])
    let Z : T.comap J.toLinearMap := ⟨P.log x, by
      change J (P.log x) ∈ T
      rw [hJx]
      exact z.property⟩
    have hZX : P.exp Z.val ∈ H := by
      change P.exp (P.log x) ∈ H
      rwa [(Bch.diffeomorphism P).2.1]
    have hh := hξ Z hZX
    change ξ (⟨J (P.log x), _⟩ : T) = 0 at hh
    exact (congrArg ξ (Subtype.ext hJx.symm)).trans hh
  · intro hz
    have hp0 : p.eval 0 = 1 := hf (hz.trans (map_one f).symm)
    obtain ⟨he, hu, hg⟩ := h0 hp0
    simp [hEval, he, hu, hg]

open private controlledBasis from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairCentralQuotient
open private norm_le_lipschitzNorm mk_lipschitzNorm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze

private theorem central_basis :
    ∀ k C : ℕ, ∃ D : ℕ,
      ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d s : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
        2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
        ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (N.lowerCentral s).toSubmodule),
          CentralBasisBounds B a A D := by
  intro k C
  obtain ⟨D, hBases⟩ := Bracket.layerBases.{u,v} k C
  refine ⟨max C D, ?_⟩
  intro A N d s M B hA hd hB
  obtain ⟨e, a, _, ha⟩ := controlledBasis B.basis ((hBases B A hA hd hB).2.1 s)
  have hC := InvSize.boundsMonotone A C (max C D) hA (le_max_left _ _)
  have hD := InvSize.boundsMonotone A D (max C D) hA (le_max_right _ _)
  exact ⟨e, a, hd.trans hC.1, fun i j k => height_mono_cf hC.2 (hB i j k),
    fun i j => height_mono_cf hD.2 (ha i j)⟩

set_option maxHeartbeats 900000 in
private theorem middle_factor_recurse {s k r : ℕ}
    (ih : FactorizationAtClass.{u,v} s k r false) :
    ∀ C : ℕ, ∃ D L : ℕ,
      ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d e t : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
        (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T)
        (b : Module.Basis (Fin t) ℝ (N.lowerCentral (s + 1)).toSubmodule)
        (ξ : T →ₗ[ℝ] ℝ) (η : (N.lowerCentral (s + 1)).toSubmodule →ₗ[ℝ] ℝ)
        (F : M.Quotient → ℂ) (g : AdaptedPolynomial M.toFilteredLieGroup r)
        (W : Submodule ℝ (HorizontalSpace N)),
        2 ≤ A → LongEnough A L n → N.lowerCentral (s + 2) = ⊥ →
        CentralBasisBounds B a A C → CentralBasisBounds B b A C →
        FrequencyHeight a (Q A C) ξ → FrequencyHeight b (Q A C) η →
        HasVerticalFrequency M ξ F → HasVerticalFrequency M η F →
        ControlledObservable B A C F →
        LargeMean A C (mean (cube 0 n)
          (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
        (∀ z : (N.lowerCentral (s + 1)).toSubmodule, ∀ w : T, z.val = w.val → η z = ξ w) →
        SplitConclusion B A C n (fun _ => W) g →
        (∀ X : Fin (s + 1) → N.Algebra, (∀ i, horizontalProjection N (X i) ∈ W) →
          η (leftNestedBracket N (s + 1) X) = 0) →
        CentralFactorization B A D n g.eval ξ := by
  intro C
  obtain ⟨L₀, hFreeze⟩ := InvFreeze.freeze.{u,v} (s + 1) k r (C + 1)
  let E₀ := max (C + 1) L₀
  obtain ⟨E₁, hRestrict⟩ := InvFreeze.restrictedTest.{u,v} (s + 1) k E₀
  obtain ⟨b₀, hBox⟩ := Grids.fundamentalBox.{u,v} (s + 1) k
  let E₂ := max E₀ E₁
  obtain ⟨E₃, hBases⟩ := central_basis.{u,v} k E₂
  let E₄ := max E₂ E₃
  obtain ⟨E₅, L₁, hQuotient⟩ := quotient_at_top ih E₄
  let E₆ := max E₄ E₅
  obtain ⟨E₇, hSmooth⟩ := InvOutside.smoothReverse.{u,v} k r E₆
  obtain ⟨E₈, hRat⟩ := InvOutside.rationalReverseControlled.{u,v} k r E₆
  let E₉ := max E₆ (max E₇ E₈)
  obtain ⟨E₁₀, hRestore⟩ := InvRestore.restoreInitial.{u,v} k r E₉
  let E₁₁ := max E₉ E₁₀
  let E₁₂ := max E₁₁ (matrixExponent E₁₁)
  obtain ⟨D, hProduct⟩ := InvOutside.products.{u,v} k r E₁₂
  refine ⟨max D E₁₂, max L₀ (max L₀ L₁ + 1), ?_⟩
  intro A n N d e t M B T a b ξ η F g W hA hn hCut ha hb hξ hη hVert hTopF hF hAvg
    hCompat hSplit hBracket
  have qle {i j : ℕ} (h : i ≤ j) : Q A i ≤ Q A j := (InvSize.boundsMonotone A i j hA h).2
  have cle {i j m : ℕ} (h : i ≤ j) (hd : ControlledCount A i m) :
      ControlledCount A j m := hd.trans (InvSize.boundsMonotone A i j hA h).1
  have hc₀ : C ≤ E₀ := (Nat.le_succ _).trans (le_max_left _ _)
  have hc₆ : C ≤ E₆ := by dsimp [E₆, E₄, E₂, E₀]; omega
  have hL₆ : L₀ ≤ E₆ := by dsimp [E₆, E₄, E₂, E₀]; omega
  have h₁₂ : E₁ ≤ E₂ := le_max_right _ _
  have h₂₄ : E₂ ≤ E₄ := le_max_left _ _
  have h₆₉ : E₆ ≤ E₉ := le_max_left _ _
  have h₉₁₁ : E₉ ≤ E₁₁ := le_max_left _ _
  have h₁₁₁₂ : E₁₁ ≤ E₁₂ := le_max_left _ _
  have hc₁₁ := hc₆.trans (h₆₉.trans h₉₁₁)
  have hc₁₂ := hc₁₁.trans h₁₁₁₂
  have hFNorm : B.LipschitzObservable F ∧ B.lipschitzNorm F ≤ Q A (C + 1) := by
    obtain ⟨hL, hN⟩ := mk_lipschitzNorm_le B F _ _ (Real.exp_nonneg _) hF.1 hF.2
    refine ⟨hL, hN.trans ?_⟩
    unfold Q
    rw [← two_mul]
    have hq : 2 ≤ Q A C := by
      have hPow : 1 ≤ A ^ C := one_le_pow₀ (by linarith : 1 ≤ A)
      unfold Q power
      linarith [Real.add_one_le_exp (A ^ C)]
    exact (mul_le_mul_of_nonneg_right hq (Real.exp_nonneg _)).trans (q_mul hA C)
  obtain ⟨ε, p, γ, L, H, hL, h01, hAnti, _, _, hH, hHeight, hε, hγ, hEq,
    hCoeff, hp, h0ε, h0p, h0γ⟩ := hSplit
  have havgFreeze : LargeMean A (C + 1) (InvFreezeSpec.boxAverage (r := r) n
      (fun i => let x := InvFreezeSpec.toReal (InvFreezeSpec.boxPoint i)
                F (QuotientGroup.mk (ε.eval x * p.eval x * γ.eval x)))) := by
    simp only [← hEq]
    rw [boxAverage_eq_mean (fun x => F (QuotientGroup.mk (g.eval (InvFreezeSpec.toReal x))))]
    exact largeMean_mono hA (Nat.le_succ _) hAvg
  obtain ⟨q, m, a₀, offset, hRep, hm, hSide, hInside, hε₀, hAvg₀⟩ := hFreeze N d n M B A H ε p γ F
    hCut hA (cle (Nat.le_succ _) ha.1)
    (fun i j t => height_mono_cf (qle (Nat.le_succ _)) (ha.2.1 i j t))
    (subgroupHeight_mono (qle (Nat.le_succ _)) hHeight) hp
    (smoothMono B hA (Nat.le_succ _) hε) (rationalMono B hA (Nat.le_succ _) hγ)
    hFNorm.1 hFNorm.2 (length_mono hA (le_max_left _ _) hn) havgFreeze
  let c₀ := a₀ (InvFreezeSpec.residue q offset)
  obtain ⟨qDen, hqDen, hqDenBound, hDen⟩ := hRep.2.2.2.1
  obtain ⟨P, Y, d', E, f, J, F₀, hd', hCut', _, _, hJ, hExp, _, hLay,
    hE, hJE, hF₀L, hF₀N, hF₀, hFreq⟩ := hRestrict N d M B A H
    (ε.eval (InvFreezeSpec.toReal offset)) c₀ F hCut hA (cle hc₀ ha.1)
    (fun i j t => height_mono_cf (qle hc₀) (ha.2.1 i j t))
    (subgroupHeight_mono (qle hc₀) hHeight)
    (hε₀.trans (qle (le_max_right _ _)))
    ((hRep.2.2.2.2 _).trans (qle (le_max_right _ _)))
    ⟨qDen, hqDen, hqDenBound.trans (qle (le_max_right _ _)), hDen _⟩
    hFNorm.1 (hFNorm.2.trans (qle (le_max_left _ _)))
  let f₀ : P.G →* N.G := H.subtype.comp f.toMonoidHom
  have hf₀ : Function.Injective f₀ := Subtype.val_injective.comp f.injective
  have hExp₀ (z : P.Algebra) : f₀ (P.exp z) = N.exp (J z) := hExp z
  have hLay₀ (i : ℕ) (z : P.Algebra) (hz : z ∈ Y.lieLayer i) : J z ∈ M.lieLayer i := by
    have hz' : f (P.exp z) ∈ (M.layer i).subgroupOf H :=
      hLay i ▸ (show f (P.exp z) ∈ (Y.layer i).map f.toMonoidHom from ⟨P.exp z, hz, rfl⟩)
    change f₀ (P.exp z) ∈ M.layer i at hz'
    rw [hExp₀] at hz'
    exact hz'
  have hMid (z : N.Algebra) (hz : N.exp z ∈ H) : horizontalProjection N z ∈ W := by
    have hh : N.exp z ∈ N.exp '' (L 1 : Set N.Algebra) := hH ▸ hz
    obtain ⟨w, hw, he⟩ := hh
    have he' := (Bch.diffeomorphism N).1.injective he
    rw [he', hL] at hw
    exact hw.2
  have hHoriz (z : P.Algebra) : horizontalProjection N (J z) ∈ W := by
    apply hMid
    rw [← hExp₀]
    exact (f (P.exp z)).property
  have hCoeff' (β : MultiIndex r k) :
      ∃ z ∈ Y.lieLayer (totalDegree β.val), J z = p.coefficient β := by
    have hc : p.coefficient β ∈ L 1 := by
      by_cases h : 0 < totalDegree β.val
      · exact hAnti h (hCoeff β)
      · have hh : totalDegree β.val = 0 := by omega
        simpa only [hh, h01] using hCoeff β
    have hMem : N.exp (p.coefficient β) ∈ H := by
      change N.exp (p.coefficient β) ∈ (H : Set N.G)
      rw [hH]
      exact ⟨_, hc, rfl⟩
    let v : H := ⟨N.exp (p.coefficient β), hMem⟩
    have hv : v ∈ (Y.layer (totalDegree β.val)).map f.toMonoidHom := by
      rw [hLay]
      exact p.mem_layer β
    obtain ⟨y, hy, hfy⟩ := hv
    refine ⟨P.log y, ?_, (Bch.diffeomorphism N).1.injective ?_⟩
    · change P.exp (P.log y) ∈ Y.layer _
      rwa [(Bch.diffeomorphism P).2.1]
    · rw [← hExp₀, (Bch.diffeomorphism P).2.1]
      exact congrArg Subtype.val hfy
  obtain ⟨p₁, hp₁⟩ := restrict_polynomial J.toLinearMap f₀ hExp₀ p hCoeff'
  have hp₁0 : p₁.eval 0 = 1 := hf₀ ((hp₁ 0).trans (h0p.trans (map_one f₀).symm))
  obtain ⟨p₂, hp₂⟩ := progression_adapted p₁ q offset
  have hp₂avg : LargeMean A L₀ (mean (cube 0 m)
      (fun x => F₀ (QuotientGroup.mk (p₂.eval (realPoint x))))) := by
    rw [← boxAverage_eq_mean (fun x => F₀ (QuotientGroup.mk (p₂.eval (realPoint x))))]
    convert hAvg₀ using 2
    funext i
    rw [hF₀]
    congr 3
    rw [show (f (p₂.eval (realPoint (InvFreezeSpec.boxPoint i))) : N.G) =
      f₀ (p₂.eval (realPoint (InvFreezeSpec.boxPoint i))) from rfl, hp₂, hp₁]
    apply congrArg (fun x => ε.eval (InvFreezeSpec.toReal offset) * p.eval x)
    funext j
    simp only [realPoint, InvFreezeSpec.boxPoint, InvFreezeSpec.toReal, InvFreezeSpec.progressionPoint,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    ring
  let T' := T.comap J.toLinearMap
  let U' := (N.lowerCentral (s + 1)).toSubmodule.comap J.toLinearMap
  let ξ' : T' →ₗ[ℝ] ℝ :=
    ξ.comp (J.toLinearMap.restrict (p := T') (q := T) (fun _ h => h))
  let η' : U' →ₗ[ℝ] ℝ := η.comp
    (J.toLinearMap.restrict (p := U') (q := (N.lowerCentral (s + 1)).toSubmodule) (fun _ h => h))
  have qξ (i) := (height_abs (hξ i)).trans (qle hc₀)
  have qη (i) := (height_abs (hη i)).trans (qle hc₀)
  obtain ⟨hξ', e', a', ha', ha'ξ, _⟩ := hFreq T ξ hVert
    ⟨e, a, fun i j => height_mono_cf (qle hc₀) (ha.2.2 i j), qξ⟩
  obtain ⟨hη', _⟩ := hFreq _ η hTopF
    ⟨t, b, fun i j => height_mono_cf (qle hc₀) (hb.2.2 i j), qη⟩
  have hBrackets (z : (P.lowerCentral (s + 1)).toSubmodule) :
      ∃ w : (N.lowerCentral (s + 1)).toSubmodule, J z.val = w.val ∧ η w = 0 :=
    topTerm_image_in_kernel (by omega) J W hHoriz η hBracket z
  have hKill (z : T') (hz : z.val ∈ P.lowerCentral (s + 1)) : ξ' z = 0 := by
    obtain ⟨w, hw, hz'⟩ := hBrackets ⟨z.val, hz⟩
    exact (hCompat w ⟨J z.val, z.property⟩ hw.symm).symm.trans hz'
  have hInvariant (z : (P.lowerCentral (s + 1)).toSubmodule) (x : P.G) :
      F₀ (QuotientGroup.mk (P.exp z.val * x)) = F₀ (QuotientGroup.mk x) := by
    obtain ⟨w, hw, hz⟩ := hBrackets z
    let z' : U' := ⟨z.val, show J z.val ∈ N.lowerCentral (s + 1) from hw.symm ▸ w.property⟩
    have hZero : η' z' = 0 := (congrArg η (Subtype.ext hw)).trans hz
    have heq := hη'.2.2 z' (QuotientGroup.mk x)
    change F₀ (QuotientGroup.mk (P.exp z.val * x)) =
      additivePhase (η' z') * F₀ (QuotientGroup.mk x) at heq
    simpa [hZero, additivePhase] using heq
  have hd₂ : ControlledCount A E₂ d' := cle (le_max_left _ _)
    ((Nat.cast_le.mpr hd').trans (cle hc₀ ha.1))
  have hE₂ : E.structureConstantsHeightAtMost (Q A E₂) :=
    fun i j t => height_mono_cf (qle h₁₂) (hE i j t)
  obtain ⟨t', b', hb'⟩ := hBases A P d' (s + 1) Y E hA hd₂ hE₂
  have ha'B : CentralBasisBounds E a' A E₄ := ⟨cle h₂₄ hd₂,
    fun i j t => height_mono_cf (qle h₂₄) (hE₂ i j t),
    fun i j => height_mono_cf (qle (h₁₂.trans h₂₄)) (ha' i j)⟩
  have hb'B : CentralBasisBounds E b' A E₄ :=
    ⟨cle (le_max_right _ _) hb'.1,
      fun i j t => height_mono_cf (qle (le_max_right _ _)) (hb'.2.1 i j t),
      fun i j => height_mono_cf (qle (le_max_right _ _)) (hb'.2.2 i j)⟩
  have hξ'B : FrequencyHeight a' (Q A E₄) ξ' := by
    intro i
    obtain ⟨z, hz, hb⟩ := ha'ξ i
    refine ⟨z, hz.symm, ?_⟩
    have ha₁ : 1 ≤ Q A E₁ := Q_one_le hA E₁
    exact (show (rationalHeight (z : ℚ) : ℝ) ≤ Q A E₁ by
      simpa [rationalHeight] using ⟨hb, ha₁⟩).trans (qle (h₁₂.trans h₂₄))
  obtain ⟨_, _, hBound⟩ :=
    hBox P d' (heightCap A E₂) Y E hCut' (cap_pos hA E₂) (rationalBasis E hE₂)
  have hF₀₂ : ControlledObservable E A E₂ F₀ := by
    obtain ⟨hSup, hLip⟩ := norm_le_lipschitzNorm E F₀ hF₀L _ hBound
    have hL := hF₀N.trans (qle h₁₂)
    exact ⟨fun x => (hSup x).trans hL, fun x y =>
      (hLip x y).trans (mul_le_mul_of_nonneg_right hL (quotientDistance_nonneg E x y))⟩
  have hLength : LongEnough A L₁ m :=
    length_after_restriction hA (length_mono hA (le_max_right _ _) hn) hm hSide
  obtain ⟨J', e₀, v, r₁, hJ', he₀, hv, hr₁eq, hvJ, hVKill, _⟩ :=
    hQuotient A m P d' e' t' Y E T' a' b' ξ' F₀ p₂ hA hLength hCut' ha'B hb'B
      hξ'B hξ' (controlledObservable_mono hA h₂₄ hF₀₂)
      (largeMean_mono hA (by dsimp [E₄, E₂, E₀]; omega) hp₂avg) hKill hInvariant
  let originAdj : Point r := fun i => offset i - (q : ℤ)
  have hq : 0 < q := hRep.1
  have hqBound := hRep.2.1.trans (qle hL₆)
  have hSide' := le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Real.exp_pos _) (qle hL₆)) hSide
  have hOff (i : Fin r) : |((0 : Point r) i : ℝ) - (originAdj i : ℝ)| ≤ Q A E₆ * n := by
    have hi := hInside (fun _ => ⟨0, hm⟩) i
    have hi₁ : (1 : ℝ) ≤ offset i := by
      exact_mod_cast (show (1 : ℤ) ≤ offset i from by simpa [InvFreezeSpec.progressionPoint] using hi.1)
    have hi₂ : (offset i : ℝ) ≤ n := by
      exact_mod_cast (show offset i ≤ (n : ℤ) from by simpa [InvFreezeSpec.progressionPoint] using hi.2)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    simp only [Pi.zero_apply, Int.cast_zero, originAdj, Int.cast_sub, Int.cast_natCast, zero_sub, abs_neg]
    exact abs_le.mpr ⟨by nlinarith [Q_one_le hA E₆], by nlinarith [Q_one_le hA E₆]⟩
  obtain ⟨e₁, he₁, he₁B⟩ := hSmooth P Y d' n m E A e₀ q originAdj 0 hA hn.1 hq hqBound
    hSide' hOff (smoothMono E hA (le_max_right _ _) he₀)
  obtain ⟨r₂, hr₂, hr₂B⟩ := hRat P Y d' E A r₁ q originAdj 0 hA hq hqBound
    (rationalMono E hA (le_max_right _ _) hv)
  obtain ⟨v₂, _, hv₂⟩ := InvOutside.reverseAdapted P k r Y.toFilteredLieGroup v q originAdj 0 hq
  have hReverse (x : Fin r → ℝ) : p₂.eval (reversePoint q originAdj 0 x) = p₁.eval x := by
    rw [hp₂]
    congr 1
    funext i
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simp only [reversePoint, Pi.zero_apply, Int.cast_zero, add_zero, originAdj,
      Int.cast_sub, Int.cast_natCast]
    field_simp
    ring
  have hRestEq (x : Fin r → ℝ) : p₁.eval x = e₁.eval x * v₂.eval x * r₂.eval x := by
    rw [he₁, hv₂, hr₂, ← hr₁eq, hReverse]
  have h₇₉ : E₇ ≤ E₉ := by dsimp [E₉]; omega
  have h₈₉ : E₈ ≤ E₉ := by dsimp [E₉]; omega
  obtain ⟨_, _, b₁, e₂, v₃, r₃, _, _, _, _, _, _, _,
    hH₂, hSame, he₂, hr₃, _, heq₂, hv₃, he₂0, hv₃0, hr₃0⟩ :=
    hRestore P Y d' n E A J' p₁ e₁ v₂ r₂ hA (cle (h₂₄.trans ((le_max_left _ _).trans h₆₉)) hd₂)
      (fun i j t => height_mono_cf (qle (h₂₄.trans ((le_max_left _ _).trans h₆₉))) (hE₂ i j t))
      (subgroupHeight_mono (qle ((le_max_right _ _).trans h₆₉)) hJ')
      (smoothMono E hA h₇₉ he₁B) (rationalMono E hA h₈₉ hr₂B)
      hp₁0 hRestEq (fun x => hv₂ x ▸ hvJ _)
  let H₂ := J'.comap (MulAut.conj b₁).toMonoidHom
  have hFactor : CentralFactorization E A E₁₁ n p₁.eval ξ' :=
    ⟨H₂, e₂, v₃, r₃, subgroupHeight_mono (qle (le_max_right _ _)) hH₂,
      smoothMono E hA (le_max_right _ _) he₂, rationalMono E hA (le_max_right _ _) hr₃,
      heq₂, hv₃, fun z hz => hVKill z ((hSame z.val (hξ'.1 z)).mp hz),
      fun _ => ⟨he₂0, hv₃0, hr₃0⟩⟩
  obtain ⟨H₃, e₃, v₄, r₄, hH₃, he₃, hr₄, heq₃, hv₄, hKill₃, hzero₃⟩ :=
    embed_factorization B E hA (cle hc₁₁ ha.1) hd'
      (fun i j t => height_mono_cf (qle hc₁₁) (ha.2.1 i j t)) f₀ hf₀ J hJ hExp₀ hLay₀
      (fun i j => height_mono_cf (qle (h₁₂.trans (h₂₄.trans ((le_max_left _ _).trans
        (h₆₉.trans h₉₁₁))))) (hJE i j)) ξ p₁ hFactor
  have hCount := cle hc₁₂ ha.1
  have hB₁₂ : B.structureConstantsHeightAtMost (Q A E₁₂) :=
    fun i j t => height_mono_cf (qle hc₁₂) (ha.2.1 i j t)
  have h₁₂' : matrixExponent E₁₁ ≤ E₁₂ := le_max_right _ _
  obtain ⟨e₄, he₄, he₄B⟩ := (hProduct N M d n B A ε e₃ hA hCount hB₁₂).1
    (smoothMono B hA hc₁₂ hε) (smoothMono B hA h₁₂' he₃)
  obtain ⟨r₅, hr₅, hr₅B⟩ := (hProduct N M d n B A r₄ γ hA hCount hB₁₂).2
    (rationalMono B hA h₁₂' hr₄) (rationalMono B hA hc₁₂ hγ)
  refine ⟨H₃, e₄, v₄, r₅, subgroupHeight_mono (qle (h₁₂'.trans (le_max_right _ _))) hH₃,
    smoothMono B hA (le_max_left _ _) he₄B, rationalMono B hA (le_max_left _ _) hr₅B,
    ?_, hv₄, hKill₃, ?_⟩
  · intro x
    have heq₃' : f₀ (p₁.eval x) = e₃.eval x * v₄.eval x * r₄.eval x := heq₃ x
    rw [hEq x, ← hp₁ x, heq₃', he₄ x, hr₅ x]
    simp [mul_assoc]
  · intro _
    obtain ⟨h₁, h₂, h₃⟩ := hzero₃ ((hp₁ 0).trans h0p)
    exact ⟨by rw [he₄, h₁, h0ε, one_mul], h₂, by rw [hr₅, h₃, h0γ, one_mul]⟩

private theorem centralBounds_mono {B : AdaptedIntegralBasis M d}
    {T : Submodule ℝ N.Algebra} {a : Module.Basis (Fin e) ℝ T}
    {D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D) (h : CentralBasisBounds B a A C) :
    CentralBasisBounds B a A D := by
  have hQ := InvSize.boundsMonotone A C D hA hCD
  exact ⟨h.1.trans hQ.1, fun i j k => height_mono_cf hQ.2 (h.2.1 i j k),
    fun i j => height_mono_cf hQ.2 (h.2.2 i j)⟩

private theorem splitConclusion_mono {B : AdaptedIntegralBasis M d}
    {g : AdaptedPolynomial M.toFilteredLieGroup r} {W : ℕ → Submodule ℝ (HorizontalSpace N)}
    {D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D) (h : SplitConclusion B A C n W g) :
    SplitConclusion B A D n W g := by
  obtain ⟨ε, p, γ, L, H, hL, h01, hAnti, hTriv, hBr, hH, hHeight, hε, hγ, hEq, hCoeff,
    hp, h0ε, h0p, h0γ⟩ := h
  exact ⟨ε, p, γ, L, H, hL, h01, hAnti, hTriv, hBr, hH,
    subgroupHeight_mono (InvSize.boundsMonotone A C D hA hCD).2 hHeight,
    smoothMono B hA hCD hε, rationalMono B hA hCD hγ, hEq, hCoeff, hp, h0ε, h0p, h0γ⟩

private theorem conclusion_mono {B : AdaptedIntegralBasis M d}
    {g : (Fin r → ℝ) → N.G} {T : Submodule ℝ N.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    {D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D) (h : CentralFactorization B A C n g ξ) :
    CentralFactorization B A D n g ξ := by
  obtain ⟨H, ε, p, γ, hH, hε, hγ, heq, hp, hf, h0⟩ := h
  exact ⟨H, ε, p, γ, subgroupHeight_mono (InvSize.boundsMonotone A C D hA hCD).2 hH,
    smoothMono B hA hCD hε, rationalMono B hA hCD hγ, heq, hp, hf, h0⟩

private theorem induction_step {s k r : ℕ}
    (horizontal : LongestBracketsSpec.horizontalStatement.{u,v})
    (ih : FactorizationAtClass.{u,v} s k r false) :
    FactorizationAtClass.{u,v} (s + 1) k r true := by
  intro C
  obtain ⟨D₀, L₀, hInd⟩ := ih C
  obtain ⟨E, hBasis⟩ := central_basis.{u,v} k C
  let C₀ := max C E
  obtain ⟨G, hRetain⟩ := retain_top_frequency.{u,v} (s + 1) k C₀
  let C₁ := max C₀ G
  let C₂ := (C₁ + 3) * 4 + 2
  obtain ⟨B₀, L₁, hSplit⟩ := split_at_top_frequency_conditional horizontal k r (s + 1) C₂ (by omega)
  let C₃ := max C₂ B₀
  obtain ⟨D₁, L₂, hStep⟩ := middle_factor_recurse ih C₃
  refine ⟨max D₀ D₁, max L₀ (max L₁ L₂), ?_⟩
  intro A n N d e M B T a ξ F g hA hn hCut hInit hT hB hξ hVert hF hAvg
  by_cases hex : N.lowerCentral (s + 1) = ⊥
  · exact conclusion_mono hA (le_max_left _ _)
      (hInd A n N d e M B T a ξ F g hA (length_mono hA (le_max_left _ _) hn)
        hex (fun h => by cases h) hT hB hξ hVert hF hAvg)
  have qle {i j : ℕ} (h : i ≤ j) : Q A i ≤ Q A j := (InvSize.boundsMonotone A i j hA h).2
  have hc₀ : C ≤ C₀ := le_max_left _ _
  have h₀₁ : C₀ ≤ C₁ := le_max_left _ _
  have hg₁ : G ≤ C₁ := le_max_right _ _
  have h₁₂ : C₁ ≤ C₂ := by dsimp [C₂]; omega
  have h₂₃ : C₂ ≤ C₃ := le_max_left _ _
  have hc₃ := hc₀.trans (h₀₁.trans (h₁₂.trans h₂₃))
  obtain ⟨t, b, hb⟩ := hBasis A N d (s + 1) M B hA hB.1 hB.2.1
  have hb₀ := centralBounds_mono hA (le_max_right _ _ : E ≤ C₀) hb
  have hTop := rationalCentralSpace_of_basis B b hA hb₀ (topTerm_central (by omega) hCut)
  obtain ⟨η, G₀, hη, hηH, hG, hAvgG, hComp⟩ :=
    hRetain A N d t r M B b F (cube 0 n) (fun x => QuotientGroup.mk (g.eval (realPoint x)))
      hA hCut hTop hb₀ (controlledObservable_mono hA hc₀ hF) (largeMean_mono hA hc₀ hAvg)
  have hKB := centralBounds_mono hA h₀₁ hb₀
  have hηH₁ : FrequencyHeight b (Q A C₁) η := fun i => height_mono_cf (qle hg₁) (hηH i)
  have hηControl := frequency_bound_in_ambient B b η hA hKB.1 hKB.2.2 hηH₁
  have hB₂ := centralBounds_mono hA h₁₂ hKB
  obtain ⟨W, hspl, hBr⟩ := hSplit A n N d M B hA
    (length_mono hA ((le_max_left L₁ L₂).trans (le_max_right _ _)) hn)
    hB₂.1 hCut hex hB₂.2.1 g η G₀ (hInit rfl) hηControl hη
    (controlledObservable_mono hA (h₀₁.trans h₁₂) hG) (largeMean_mono hA (hg₁.trans h₁₂) hAvgG)
  have hComp' := hComp T ξ hVert
  exact conclusion_mono hA (le_max_right _ _)
    (hStep A n N d e t M B T a b ξ η G₀ g W hA
      (length_mono hA ((le_max_right L₁ L₂).trans (le_max_right _ _)) hn) hCut
      (centralBounds_mono hA hc₃ hB) (centralBounds_mono hA h₂₃ hB₂)
      (fun i => height_mono_cf (qle hc₃) (hξ i))
      (fun i => height_mono_cf (qle (hg₁.trans (h₁₂.trans h₂₃))) (hηH i))
      hComp'.1 hη (controlledObservable_mono hA (h₀₁.trans (h₁₂.trans h₂₃)) hG)
      (largeMean_mono hA (hg₁.trans (h₁₂.trans h₂₃)) hAvgG) hComp'.2
      (splitConclusion_mono hA (le_max_right _ _) hspl) hBr)

/-- Central factorization using the horizontal conclusion as the single
external premise. The recursion is bounded by the filtration degree. -/
theorem factorization_conditional.{a,b}
    (horizontal : LongestBracketsSpec.horizontalStatement.{a,b}) :
    CentralFactorizationSpec.factorizationStatement.{a,b} := by
  intro k r
  have h : ∀ s : ℕ, FactorizationAtClass.{a,b} s k r false := by
    intro s
    induction s with
    | zero => exact class_zero k r
    | succ s ih => exact remove_initialization (induction_step horizontal ih)
  intro C
  obtain ⟨D, L, hD⟩ := h k C
  refine ⟨D, L, ?_⟩
  intro A n N d e M B T a₀ ξ F g hA hn hT hB hξ hVert hF hAvg
  exact hD A n N d e M B T a₀ ξ F g hA hn (cutoff N M)
    (fun h => by cases h) hT hB hξ hVert hF hAvg

end

end LocalUniformity.CentralFactorization

universe v8_closure_aa4e216895240af6_u0 v8_closure_aa4e216895240af6_u1
theorem _root_.«LocalUniformity».«CentralFactorization».«factorization» : _root_.«LocalUniformity».«CentralFactorizationSpec».«factorizationStatement».{v8_closure_aa4e216895240af6_u0, v8_closure_aa4e216895240af6_u1} :=
  @_root_.«LocalUniformity».«CentralFactorization».«factorization_conditional».{v8_closure_aa4e216895240af6_u0, v8_closure_aa4e216895240af6_u1} (@_root_.«LocalUniformity».«LongestBrackets».«horizontal».{v8_closure_aa4e216895240af6_u0, v8_closure_aa4e216895240af6_u1})

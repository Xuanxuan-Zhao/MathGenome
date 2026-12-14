import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ErrS
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositiveApproximation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Combinatorics.Pigeonhole

open scoped BigOperators

namespace LocalUniformity.ErrS

noncomputable section

universe u v

open ErrSSpec InvRankDataSpec.Filtration InvSizeSpec

variable {G : NilpotentLieGroup.{u,v}} {t : ℕ}

open private exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze

private def negPolynomial {F : FilteredLieGroup G t} (p : F.AdaptedPolynomial) :
    F.AdaptedPolynomial where
  coefficient i := -p.coefficient i
  mem_layer i := by
    rw [← InvRankAlgebra.layer G t F i]
    exact (lieLayerSpace F i).neg_mem (Submodule.subset_span (p.mem_layer i))

private theorem negPolynomial_eval {F : FilteredLieGroup G t} (p : F.AdaptedPolynomial)
    (n : ℝ) : (negPolynomial p).eval n = (p.eval n)⁻¹ := by
  simp only [FilteredLieGroup.AdaptedPolynomial.eval, negPolynomial, smul_neg,
    Finset.sum_neg_distrib, exp_neg]

private theorem negPolynomial_projected {F : FilteredLieGroup G t} (p : F.AdaptedPolynomial)
    (i : Fin (t + 1)) : projectedCoefficient (negPolynomial p) i = -projectedCoefficient p i := by
  unfold projectedCoefficient
  rw [← map_neg]
  congr 1

private theorem liftedPolynomial_zero {F : FilteredLieGroup G t} (S : CoefficientLifts F)
    (a : ∀ i : Fin t, CoefficientSpace F i.succ) : (liftedPolynomial S a).eval 0 = 1 := by
  unfold FilteredLieGroup.AdaptedPolynomial.eval
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, liftedPolynomial, Fin.cases_zero, smul_zero, Fin.val_succ,
    zero_pow (Nat.succ_ne_zero _), zero_smul, Finset.sum_const_zero, add_zero]
  exact (ExpDerivative.exponential G).1.1

private theorem liftedPolynomial_projected {F : FilteredLieGroup G t} (S : CoefficientLifts F)
    (a : ∀ i : Fin t, CoefficientSpace F i.succ) (i : Fin t) :
    projectedCoefficient (liftedPolynomial S a) i.succ = a i :=
  S.rightInverse i (a i)

theorem removeCoefficients : removeCoefficientsStatement.{u,v} := by
  intro G t F S g r e z hg hcoeff
  let ε := liftedPolynomial S e
  let γ := liftedPolynomial S r
  obtain ⟨p, hp, hpCoeff⟩ := InvRankAlgebra.coefficientProduct G t F (negPolynomial ε) g
  obtain ⟨w, hw, hwCoeff⟩ := InvRankAlgebra.coefficientProduct G t F p (negPolynomial γ)
  have heval (n : ℝ) : w.eval n = (ε.eval n)⁻¹ * g.eval n * (γ.eval n)⁻¹ := by
    rw [hw, hp, negPolynomial_eval, negPolynomial_eval]
  refine ⟨w, heval, ?_, ?_⟩
  · rw [heval, hg, liftedPolynomial_zero S e, liftedPolynomial_zero S r]
    simp
  · intro i
    rw [hwCoeff, hpCoeff, negPolynomial_projected, negPolynomial_projected,
      liftedPolynomial_projected, liftedPolynomial_projected, hcoeff]
    abel

private theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem linearModeFour : linearModeFourStatement := by
  intro N q j k n x
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj', norm_mul]
  simp [linearMode, norm_additivePhase]

/-- The mode can be inserted in the existing scalar test without changing
any four-shift function. The equality holds at every integer base point. -/
theorem fourShift_mul_linearMode (N q : ℕ) (j k n x : ℤ) (a b c d : ℂ) :
    (a * linearMode N q j k n) * (b * linearMode N q j k (n+x)) *
      conjugate ((c * linearMode N q j k n) * (d * linearMode N q j k (n+x))) =
        a * b * conjugate (c * d) := by
  let u := linearMode N q j k n
  let v := linearMode N q j k (n+x)
  have hm : u * v * (starRingEnd ℂ) (u * v) = 1 := linearModeFour N q j k n x
  change (a*u) * (b*v) * (starRingEnd ℂ) ((c*u) * (d*v)) =
    a * b * (starRingEnd ℂ) (c*d)
  calc
    _ = (a * b * (starRingEnd ℂ) (c*d)) * (u*v*(starRingEnd ℂ) (u*v)) := by
      simp only [map_mul]
      ring
    _ = _ := by rw [hm, mul_one]

open InvPolySpec InvFreezeSpec

private def oneIndex (t : ℕ) : MultiIndex 1 t ≃ Fin (t+1) where
  toFun β := ⟨β.val 0, by
    have h := β.property
    rw [totalDegree, Fin.sum_univ_one] at h
    omega⟩
  invFun j := ⟨fun _ => j.val, by simpa [totalDegree] using Nat.le_of_lt_succ j.isLt⟩
  left_inv β := Subtype.ext (funext fun i => by rw [Fin.eq_zero i])
  right_inv j := Fin.ext rfl

private theorem oneIndex_degree (β : MultiIndex 1 t) :
    totalDegree β.val = ((oneIndex t β : Fin (t+1)) : ℕ) := by
  rw [totalDegree, Fin.sum_univ_one]
  rfl

private def boxPolynomial {F : FilteredLieGroup G t} (p : F.AdaptedPolynomial) :
    InvPolySpec.AdaptedPolynomial F 1 where
  coefficient β := p.coefficient (oneIndex t β)
  mem_layer β := by
    rw [oneIndex_degree]
    exact p.mem_layer _

private theorem boxPolynomial_eval {F : FilteredLieGroup G t} (p : F.AdaptedPolynomial)
    (x : Fin 1 → ℝ) : (boxPolynomial p).eval x = p.eval (x 0) := by
  unfold InvPolySpec.AdaptedPolynomial.eval InvPolySpec.AdaptedPolynomial.logPolynomial
    FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  refine Fintype.sum_equiv (oneIndex t) _ _ (fun β => ?_)
  rw [monomial, Fin.prod_univ_one]
  rfl

private theorem liftedPolynomial_smooth {M : FilteredNilmanifold G t} {d N C : ℕ}
    (B : AdaptedIntegralBasis M d) {A : ℝ} (hN : 0 < N)
    (S : CoefficientLifts M.toFilteredLieGroup)
    (e : ∀ i : Fin t, CoefficientSpace M.toFilteredLieGroup i.succ)
    (he : ∀ (i : Fin t) (j : Fin d),
      |B.basis.repr (S.lift i (e i) : G.Algebra) j| ≤ Q A C / (N : ℝ) ^ (i.succ : ℕ)) :
    SmoothAtScale B A C N (boxPolynomial (liftedPolynomial S e)) := by
  refine ⟨hN, fun β j => ?_⟩
  rw [oneIndex_degree]
  change |B.basis.repr ((liftedPolynomial S e).coefficient (oneIndex t β)) j| ≤ _
  refine Fin.cases ?_ (fun i => ?_) (oneIndex t β)
  · simpa [liftedPolynomial, Q] using (Real.exp_pos (power A C)).le
  · simpa only [liftedPolynomial, Fin.cases_succ] using he _ j

private theorem liftedPolynomial_rational {M : FilteredNilmanifold G t} {d C : ℕ}
    (B : AdaptedIntegralBasis M d) {A : ℝ} (S : CoefficientLifts M.toFilteredLieGroup)
    (r : ∀ i : Fin t, CoefficientSpace M.toFilteredLieGroup i.succ)
    (hr : ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A C ∧ ∀ (i : Fin t) (j : Fin d), ∃ a : ℤ,
      (b : ℝ) * B.basis.repr (S.lift i (r i) : G.Algebra) j = (a : ℝ)) :
    RationalPolynomial B A C (boxPolynomial (liftedPolynomial S r)) := by
  obtain ⟨b, hb, hbQ, hr⟩ := hr
  refine ⟨b, hb, hbQ, fun β j => ?_⟩
  change ∃ a : ℤ, (b : ℝ) * B.basis.repr ((liftedPolynomial S r).coefficient
    (oneIndex t β)) j = (a : ℝ)
  refine Fin.cases ?_ (fun i => ?_) (oneIndex t β)
  · exact ⟨0, by simp [liftedPolynomial]⟩
  · simpa only [liftedPolynomial, Fin.cases_succ] using hr _ j

private theorem periodicLift (t C : ℕ) : ∃ D : ℕ,
    ∀ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G t) (d : ℕ)
    (B : AdaptedIntegralBasis M d) (A : ℝ) (S : CoefficientLifts M.toFilteredLieGroup)
    (r : ∀ i : Fin t, CoefficientSpace M.toFilteredLieGroup i.succ)
    (_hA : 2 ≤ A) (_hd : ControlledCount A C d) (_hB : B.structureConstantsHeightAtMost (Q A C))
    (_hs : G.lowerCentral (t + 1) = ⊥)
    (_hr : ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A C ∧ ∀ (i : Fin t) (j : Fin d), ∃ a : ℤ,
      (b : ℝ) * B.basis.repr (S.lift i (r i) : G.Algebra) j = (a : ℝ)),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A D ∧
      ∃ a : ZMod q → G.G,
        (∀ n : ℤ, (QuotientGroup.mk ((liftedPolynomial S r).eval n) : M.Quotient) =
          QuotientGroup.mk (a (n : ZMod q))) ∧
        (∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A D ∧
          ∀ z, ChartSpec.logCoords B.basis (a z) ∈ GridsSpec.DenominatorGrid d b) ∧
        ∀ z, ‖ChartSpec.logCoords B.basis (a z)‖ ≤ Q A D := by
  obtain ⟨D, hD⟩ := InvFreeze.period t t 1 C
  refine ⟨D, ?_⟩
  intro G M d B A S r hA hd hB hs hr
  obtain ⟨q, a, hq, hqBound, hrep, hgrid, hnorm⟩ := hD G d M B A _ hs hA hd hB
    (liftedPolynomial_rational B S r hr)
  refine ⟨q, hq, hqBound, fun z => a (fun _ => z), ?_, ?_, fun z => hnorm _⟩
  · intro n
    have h := hrep (fun _ => n)
    change (QuotientGroup.mk ((boxPolynomial (liftedPolynomial S r)).eval (fun _ => (n : ℝ))) :
      M.Quotient) = QuotientGroup.mk (a (fun _ => (n : ZMod q))) at h
    rwa [boxPolynomial_eval] at h
  · obtain ⟨b, hb, hbQ, hbGrid⟩ := hgrid
    exact ⟨b, hb, hbQ, fun z => hbGrid _⟩

open private lattice_of_equiv lattice_in_mapped_layer from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup
open private conjugation_preserves_layer conjugationLieEquiv pullback_observable
  exp_central_commute mk_lipschitzNorm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private conjugation_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private filtration_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem continuous_conj (a : G.G) : Continuous (MulAut.conj a) :=
  (continuous_const.mul continuous_id).mul continuous_const

private theorem continuous_conj_symm (a : G.G) : Continuous (MulAut.conj a).symm := by
  apply (continuous_conj a⁻¹).congr
  intro x
  apply (MulAut.conj a).injective
  simp [MulAut.conj_apply, mul_assoc]

private theorem conj_lattice (M : FilteredNilmanifold G t) (a : G.G) :
    IsLattice (M.lattice.map (MulAut.conj a).toMonoidHom) :=
  lattice_of_equiv (MulAut.conj a) (continuous_conj a) (continuous_conj_symm a) _ _ rfl M.isLattice

private theorem conj_rational (M : FilteredNilmanifold G t) (a : G.G) (i : ℕ) :
    IsLattice ((M.lattice.map (MulAut.conj a).toMonoidHom).subgroupOf (M.layer i)) := by
  apply lattice_in_mapped_layer (MulAut.conj a) (continuous_conj a) (continuous_conj_symm a)
    M.lattice (M.layer i) _ _ rfl _ (M.rational i)
  ext y
  obtain ⟨z, rfl⟩ := (MulAut.conj a).surjective y
  exact (Subgroup.mem_map_iff_mem (MulAut.conj a).injective).trans
    (conjugation_preserves_layer M a z i).symm

private def conjModel (M : FilteredNilmanifold G t) (a : G.G) : FilteredNilmanifold G t :=
  replaceLattice M _ (conj_lattice M a) (conj_rational M a)

private theorem orderedExponential_conj {d : ℕ} (a : G.G) (Y : Fin d → G.Algebra)
    (z : Fin d → ℝ) :
    orderedExponential (fun i => conjugationLieEquiv a (Y i)) z =
      MulAut.conj a (orderedExponential Y z) := by
  unfold orderedExponential
  rw [map_list_prod]
  congr 1
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change G.exp (z i • (conjugationLieEquiv a).toLinearEquiv (Y i)) = _
  rw [← (conjugationLieEquiv a).toLinearEquiv.map_smul]
  exact (conjugation_exp a _).symm

private theorem basisTail_conj {d : ℕ} (a : G.G) (Y : Fin d → G.Algebra) (i : ℕ) :
    basisTail (fun l => conjugationLieEquiv a (Y l)) i =
      (basisTail Y i).map (conjugationLieEquiv a).toLinearEquiv.toLinearMap := by
  rw [basisTail, basisTail, Submodule.map_span, Set.image_image]
  rfl

private def conjBasis {M : FilteredNilmanifold G t} {d : ℕ} (B : AdaptedIntegralBasis M d)
    (a : G.G) : AdaptedIntegralBasis (conjModel M a) d where
  basis := B.basis.map (conjugationLieEquiv a).toLinearEquiv
  ideal_tail := by
    intro j X Z hZ
    change Z ∈ basisTail (fun i => conjugationLieEquiv a (B.basis i)) j at hZ
    change ⁅X,Z⁆ ∈ basisTail (fun i => conjugationLieEquiv a (B.basis i)) j
    rw [basisTail_conj] at hZ ⊢
    obtain ⟨W, hW, rfl⟩ := hZ
    let I := conjugationLieEquiv a
    change ∃ V ∈ basisTail (fun l => B.basis l) j, I V = ⁅X, I W⁆
    refine ⟨⁅I.symm X, W⁆, B.ideal_tail j _ _ hW, ?_⟩
    rw [I.map_lie, I.apply_symm_apply]
  adapted_tail := by
    intro i
    obtain ⟨j, hj, h⟩ := B.adapted_tail i
    refine ⟨j,hj,?_⟩
    change M.lieLayer i = (basisTail (fun j => conjugationLieEquiv a (B.basis j)) j : Set G.Algebra)
    rw [basisTail_conj]
    ext X
    obtain ⟨Y,rfl⟩ := (conjugationLieEquiv a).surjective X
    constructor
    · intro hY
      refine ⟨Y, ?_, rfl⟩
      change Y ∈ (basisTail (fun j => B.basis j) j : Set G.Algebra)
      rw [← h]
      change G.exp Y ∈ M.layer i
      change G.exp (ExpDerivative.adjoint G a Y) ∈ M.layer i at hY
      rw [← conjugation_exp a Y] at hY
      exact (conjugation_preserves_layer M a _ _).mp hY
    · rintro ⟨Z, hZ, hZY⟩
      have hz : Z = Y := (conjugationLieEquiv a).injective hZY
      subst Z
      change Y ∈ (basisTail (fun j => B.basis j) j : Set G.Algebra) at hZ
      rw [← h] at hZ
      change G.exp (ExpDerivative.adjoint G a Y) ∈ M.layer i
      rw [← conjugation_exp a Y]
      exact (conjugation_preserves_layer M a _ _).mpr hZ
  bijective := by
    change Function.Bijective (orderedExponential (fun i => conjugationLieEquiv a (B.basis i)))
    convert (MulAut.conj a).bijective.comp B.bijective using 1
    funext z
    exact orderedExponential_conj a _ z
  integral := by
    change Set.range (fun z : Fin d → ℤ =>
      orderedExponential (fun i => conjugationLieEquiv a (B.basis i)) (fun l => (z l : ℝ))) =
      ((M.lattice.map (MulAut.conj a).toMonoidHom : Subgroup G.G) : Set G.G)
    simp_rw [orderedExponential_conj]
    rw [Set.range_comp', B.integral]
    rfl

private theorem conjBasis_height {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a : G.G) {K : ℝ}
    (hB : B.structureConstantsHeightAtMost K) :
    (conjBasis B a).structureConstantsHeightAtMost K := by
  intro i j l
  change RationalEntryHeightAtMost
    ((B.basis.map (conjugationLieEquiv a).toLinearEquiv).repr
      ⁅conjugationLieEquiv a (B.basis i), conjugationLieEquiv a (B.basis j)⁆ l) K
  rw [← (conjugationLieEquiv a).map_lie, Module.Basis.map_repr]
  change RationalEntryHeightAtMost
    (B.basis.repr ((conjugationLieEquiv a).symm (conjugationLieEquiv a ⁅B.basis i,B.basis j⁆)) l) K
  simpa only [LieEquiv.symm_apply_apply] using hB i j l

private theorem conjBasis_chart {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a x : G.G) :
    (conjBasis B a).orderedChart (MulAut.conj a x) = B.orderedChart x := by
  apply (conjBasis B a).orderedChart.symm.injective
  rw [Equiv.symm_apply_apply]
  change MulAut.conj a x =
    orderedExponential (fun l => conjugationLieEquiv a (B.basis l)) (B.orderedChart x)
  rw [orderedExponential_conj]
  exact congrArg (MulAut.conj a) (B.orderedChart.symm_apply_apply x).symm

private theorem conjBasis_step {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a x y : G.G) :
    (conjBasis B a).stepCost (MulAut.conj a x) (MulAut.conj a y) = B.stepCost x y := by
  unfold AdaptedIntegralBasis.stepCost
  simp only [← map_inv, ← map_mul, conjBasis_chart]

private theorem conjBasis_chain {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a x y : G.G) (l : List G.G) :
    (conjBasis B a).chainCost (MulAut.conj a x) (l.map (MulAut.conj a)) (MulAut.conj a y) =
      B.chainCost x l y := by
  induction l generalizing x with
  | nil => exact conjBasis_step B a x y
  | cons z l ih =>
    simp only [List.map_cons, AdaptedIntegralBasis.chainCost, conjBasis_step, ih]

private theorem conjBasis_dist {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a x y : G.G) :
    (conjBasis B a).chainDistance (MulAut.conj a x) (MulAut.conj a y) = B.chainDistance x y := by
  unfold AdaptedIntegralBasis.chainDistance
  rw [← (List.map_surjective_iff.mpr (MulAut.conj a).surjective).iInf_comp]
  simp only [conjBasis_chain]

private theorem conjBasis_quotientDist {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a x y : G.G) :
    (conjBasis B a).quotientDistance (QuotientGroup.mk (MulAut.conj a x))
      (QuotientGroup.mk (MulAut.conj a y)) =
        B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  unfold AdaptedIntegralBasis.quotientDistance
  congr 1
  ext r
  have hmk (p q : G.G) :
      (QuotientGroup.mk (MulAut.conj a p) : (conjModel M a).Quotient) =
        QuotientGroup.mk (MulAut.conj a q) ↔
        (QuotientGroup.mk p : M.Quotient) = QuotientGroup.mk q := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_iff_mem (MulAut.conj a).injective
  constructor
  · rintro ⟨z, w, hz, hw, hr⟩
    obtain ⟨z,rfl⟩ := (MulAut.conj a).surjective z
    obtain ⟨w,rfl⟩ := (MulAut.conj a).surjective w
    exact ⟨z,w,(hmk _ _).mp hz,(hmk _ _).mp hw,hr.trans (conjBasis_dist B a z w)⟩
  · rintro ⟨z,w,hz,hw,rfl⟩
    exact ⟨_,_,(hmk _ _).mpr hz,(hmk _ _).mpr hw,(conjBasis_dist B a z w).symm⟩

private theorem adjustedObservable {M : FilteredNilmanifold G t} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a b : G.G) (F : M.Quotient → ℂ)
    {T : Submodule ℝ G.Algebra} (η : T →ₗ[ℝ] ℝ) (hη : HasVerticalFrequency M η F)
    (U V J : ℝ) (_hU : 0 ≤ U) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (habs : ∀ x, ‖F x‖ ≤ U)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ V * B.quotientDistance x y)
    (hTrans : ∀ c : G.G, c = a ∨ c = b → ∀ x y : M.Quotient,
      B.quotientDistance (c • x) (c • y) ≤ J * B.quotientDistance x y) :
    ∃ F₀ : (conjModel M a).Quotient → ℂ,
      (∀ y : G.G, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (b * y * a))) ∧
      HasVerticalFrequency (conjModel M a) η F₀ ∧
      (conjBasis B a).LipschitzObservable F₀ ∧
      (conjBasis B a).lipschitzNorm F₀ ≤ U + V * J ^ 2 := by
  classical
  let M' := conjModel M a
  have hlat (y : G.G) (hy : y ∈ M'.lattice) : a⁻¹ * y * a ∈ M.lattice := by
    obtain ⟨z,hz,rfl⟩ := hy
    simpa [MulAut.conj_apply, mul_assoc] using hz
  obtain ⟨F₀,hF₀⟩ := pullback_observable (Y := M') (MonoidHom.id G.G) b a F hlat
  change ∀ y : G.G, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (b * y * a)) at hF₀
  have hc (Z : T) (y : G.G) : Commute y (G.exp (Z : G.Algebra)) :=
    exp_central_commute (filtration_nilpotent M.toFilteredLieGroup) _ (hη.1 Z) y
  refine ⟨F₀, hF₀, ⟨hη.1, ?_, ?_⟩, ?_⟩
  · intro Z hz
    have h := hlat _ hz
    rw [mul_assoc, ← (hc Z a).eq, inv_mul_cancel_left] at h
    exact hη.2.1 Z h
  · intro Z x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulAction.Quotient.smul_mk, hF₀, hF₀]
    have he := hη.2.2 Z (QuotientGroup.mk (b * y * a))
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at he
    have hb : b * (G.exp (Z : G.Algebra) * y) * a =
        G.exp (Z : G.Algebra) * (b * y * a) := by
      rw [← mul_assoc b, (hc Z b).eq]
      simp only [mul_assoc]
    rw [smul_eq_mul, hb]
    exact he
  · apply mk_lipschitzNorm_le (conjBasis B a) F₀ U (V * J ^ 2) (by positivity)
    · intro x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
      rw [hF₀]
      exact habs _
    · intro x y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨x,rfl⟩ := (MulAut.conj a).surjective x
      obtain ⟨y,rfl⟩ := (MulAut.conj a).surjective y
      rw [conjBasis_quotientDist, hF₀, hF₀]
      simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
      have h a' (ha' : a' = a ∨ a' = b) (x y : G.G) :
          B.quotientDistance (QuotientGroup.mk (a' * x)) (QuotientGroup.mk (a' * y)) ≤
            J * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := by
        simpa only [MulAction.Quotient.smul_mk, smul_eq_mul] using
          hTrans a' ha' (QuotientGroup.mk x) (QuotientGroup.mk y)
      calc
        _ ≤ V * B.quotientDistance (QuotientGroup.mk (b * (a * x)))
              (QuotientGroup.mk (b * (a * y))) := hLip _ _
        _ ≤ V * (J * B.quotientDistance (QuotientGroup.mk (a * x))
              (QuotientGroup.mk (a * y))) := mul_le_mul_of_nonneg_left (h b (by simp) _ _) hV
        _ ≤ V * (J * (J * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h a (by simp) _ _) hJ) hV
        _ = _ := by ring


open PositiveApproximationSpec AN06.Fourier.TorusSpec
open scoped NNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def clampUnit (x : ℝ) := min 1 (max 0 x)

private theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x :=
  le_min zero_le_one (le_max_left _ _)

private theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 := min_le_left _ _

private theorem clampUnit_mono : Monotone clampUnit :=
  fun _ _ h => min_le_min_left _ (max_le_max_left _ h)

private theorem clampUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 := by
  simp [clampUnit, max_eq_left hx]

private theorem clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 := by
  exact min_eq_left (hx.trans (le_max_right _ _))

private theorem clampUnit_lip : LipschitzWith 1 clampUnit := by
  unfold clampUnit
  exact (LipschitzWith.id.const_max (0 : ℝ)).const_min 1

private def timeWeight (m j : ℕ) (u : ℝ) : ℝ :=
  clampUnit ((m : ℝ) * u + 1 - j) - clampUnit ((m : ℝ) * u + 1 - (j + 1 : ℕ))

private theorem timeWeight_nonneg (m j : ℕ) (u : ℝ) : 0 ≤ timeWeight m j u := by
  apply sub_nonneg.mpr (clampUnit_mono _)
  push_cast
  linarith

private theorem timeWeight_le_one (m j : ℕ) (u : ℝ) : timeWeight m j u ≤ 1 :=
  sub_le_self _ (clampUnit_nonneg _) |>.trans (clampUnit_le_one _)

private theorem timeWeight_support {m j : ℕ} {u : ℝ} (h : 0 < timeWeight m j u) :
    |(m : ℝ) * u - j| < 1 := by
  rw [abs_lt]
  unfold timeWeight at h
  push_cast at h
  constructor
  · by_contra! h'
    rw [clampUnit_of_nonpos (by linarith : (m : ℝ) * u + 1 - j ≤ 0)] at h
    linarith [clampUnit_nonneg ((m : ℝ) * u + 1 - ((j : ℝ) + 1))]
  · by_contra! h'
    rw [clampUnit_of_one_le (by linarith : 1 ≤ (m : ℝ) * u + 1 - ((j : ℝ) + 1))] at h
    linarith [clampUnit_le_one ((m : ℝ) * u + 1 - j)]

private theorem sum_timeWeight (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ j : Fin (m + 1), timeWeight m j u = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => timeWeight m j u) (m + 1)]
  let R := fun j : ℕ => clampUnit ((m : ℝ) * u + 1 - j)
  have htel (l : ℕ) : ∑ j ∈ Finset.range l, timeWeight m j u = R 0 - R l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      change R 0 - R l + (R l - R (l+1)) = R 0 - R (l+1)
      ring
  rw [htel]
  have h0 : R 0 = 1 := clampUnit_of_one_le (by simp only [Nat.cast_zero, sub_zero]; linarith [mul_nonneg (Nat.cast_nonneg m) hu])
  have h1 : R (m+1) = 0 := clampUnit_of_nonpos (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  simp [h0,h1]

private def samplePoint (N q : ℕ) (n : ℕ) : UnitTorus 2 :=
  ![(((n : ℝ) / (4 * (N : ℝ)) : ℝ) : AddCircle (1 : ℝ)), (((n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))]

private def scaledTime (x : UnitTorus 2) : ℝ := min 1 (4 * ‖x 0‖)

private theorem scaledTime_sample {N q n : ℕ} (hN : 0 < N) (hn : n ≤ N) :
    scaledTime (samplePoint N q n) = (n : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hdiv : (n : ℝ) / (4 * N) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn0 : 0 ≤ (n : ℝ) / (4 * N) := by positivity
  change min 1 (4 * ‖(((n : ℝ) / (4 * (N : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖) = _
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr (by
    rw [abs_of_nonneg hn0, abs_one]
    exact hdiv), abs_of_nonneg hn0]
  have h : 4 * ((n : ℝ) / (4 * N)) = (n : ℝ) / N := by
    field_simp
  rw [h, min_eq_right ((div_le_iff₀ hN').mpr (by simpa using hn'))]

private def residueWeight (q : ℕ) (a : ZMod q) (x : UnitTorus 2) : ℝ :=
  max 0 (1 - (q : ℝ) * dist (x 1) (((a.val : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))

private theorem residueWeight_nonneg (q : ℕ) (a : ZMod q) (x : UnitTorus 2) :
    0 ≤ residueWeight q a x := le_max_left _ _

private theorem residueWeight_le_one (q : ℕ) (a : ZMod q) (x : UnitTorus 2) :
    residueWeight q a x ≤ 1 := max_le zero_le_one (by
      nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
        (dist_nonneg (x := x 1) (y := (((a.val : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))))])

private theorem residueWeight_sample {N q n : ℕ} (hq : 0 < q) (a : ZMod q) :
    residueWeight q a (samplePoint N q n) = if (n : ZMod q) = a then 1 else 0 := by
  letI : NeZero q := ⟨hq.ne'⟩
  let b : ℤ := (n : ℤ) - (a.val : ℤ)
  let r : ℝ := (b : ℝ) / q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hdist : dist (((n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (((a.val : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      ‖(r : AddCircle (1 : ℝ))‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    congr 2
    simp only [r, b, Int.cast_sub, Int.cast_natCast, sub_div]
  change max 0 (1 - (q : ℝ) * dist (((n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (((a.val : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) = _
  rw [hdist, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have he : (q : ℝ) * |r - round r| = |((b - (q : ℤ) * round r : ℤ) : ℝ)| := by
    rw [← abs_of_pos hq', ← abs_mul]
    apply congrArg abs
    push_cast
    dsimp [r]
    field_simp
  rw [he]
  have hz : ((b : ZMod q) = 0) ↔ (n : ZMod q) = a := by
    simp [b, sub_eq_zero]
  by_cases hzero : (n : ZMod q) = a
  · rw [ite_eq_left hzero]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp (hz.mpr hzero)
    have hr : r = (c : ℝ) := by
      dsimp [r]
      rw [hc, Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [hr, round_intCast, ← hc, sub_self]
    norm_num
  · rw [ite_eq_right hzero]
    apply max_eq_left
    have hnz : b - (q : ℤ) * round r ≠ 0 := by
      intro hh
      exact hzero (hz.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mpr
        ⟨round r, sub_eq_zero.mp hh⟩))
    have hpos := Int.one_le_abs hnz
    have : (1 : ℝ) ≤ |((b - (q : ℤ) * round r : ℤ) : ℝ)| := by exact_mod_cast hpos
    linarith

private theorem lipschitz_scale_real {X : Type*} [PseudoMetricSpace X] {L : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith L f) (c : ℝ≥0) :
    LipschitzWith (c * L) (fun x => (c : ℝ) * f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le_mul x y) c.coe_nonneg

private theorem scaledTime_lip : LipschitzWith 4 scaledTime := by
  have he : LipschitzWith 1 (fun x : UnitTorus 2 => ‖x 0‖) := by
    simpa only [one_mul, Function.comp_def, Function.eval] using (lipschitzWith_one_norm.comp
      (LipschitzWith.eval (α := fun _ : Fin 2 => AddCircle (1 : ℝ)) 0))
  unfold scaledTime
  simpa only [mul_one, NNReal.coe_ofNat] using (lipschitz_scale_real he 4).const_min 1

private theorem timeWeight_lip (m j : ℕ) :
    LipschitzWith (8 * (m : ℝ≥0)) (fun x => timeWeight m j (scaledTime x)) := by
  have h (k : ℕ) : LipschitzWith ((m : ℝ≥0) * 4) (fun x =>
      clampUnit ((m : ℝ) * scaledTime x + 1 - k)) := by
    have hr := (((lipschitz_scale_real scaledTime_lip (m : ℝ≥0)).add
      (LipschitzWith.const (1 : ℝ))).sub (LipschitzWith.const (k : ℝ)))
    simpa only [add_zero, one_mul, Function.comp_def, NNReal.coe_natCast]
      using clampUnit_lip.comp hr
  unfold timeWeight
  convert (h j).sub (h (j+1)) using 1
  ring

private theorem residueWeight_lip (q : ℕ) (a : ZMod q) :
    LipschitzWith (q : ℝ≥0) (residueWeight q a) := by
  let c : AddCircle (1 : ℝ) := (((a.val : ℝ) / q : ℝ) : AddCircle (1 : ℝ))
  have h : LipschitzWith 1 (fun x : UnitTorus 2 => dist (x 1) c) := by
    simpa only [one_mul, Function.comp_def, Function.eval] using ((LipschitzWith.dist_left c).comp
      (LipschitzWith.eval (α := fun _ : Fin 2 => AddCircle (1 : ℝ)) 1))
  unfold residueWeight
  simpa only [zero_add, mul_one, NNReal.coe_natCast] using
    ((LipschitzWith.const (1 : ℝ)).sub (lipschitz_scale_real h (q : ℝ≥0))).const_max 0

private def window (m q j : ℕ) (a : ZMod q) (x : UnitTorus 2) : ℂ :=
  (timeWeight m j (scaledTime x) * residueWeight q a x : ℝ)

private theorem window_norm (m q j : ℕ) (a : ZMod q) (x : UnitTorus 2) :
    ‖window m q j a x‖ ≤ 1 := by
  rw [window, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    exact mul_nonneg (timeWeight_nonneg ..) (residueWeight_nonneg ..))]
  exact (mul_le_of_le_one_left (residueWeight_nonneg ..) (timeWeight_le_one ..)).trans
    (residueWeight_le_one ..)

private theorem window_lip (m q j : ℕ) (a : ZMod q) :
    LipschitzWith (8 * (m : ℝ≥0) + q) (window m q j a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let f := fun x => timeWeight m j (scaledTime x)
  let g := residueWeight q a
  have hf (x : UnitTorus 2) : |f x| ≤ 1 :=
    (abs_of_nonneg (timeWeight_nonneg ..)).trans_le (timeWeight_le_one ..)
  have hg (x : UnitTorus 2) : |g x| ≤ 1 :=
    (abs_of_nonneg (residueWeight_nonneg ..)).trans_le (residueWeight_le_one ..)
  have h₁ := (timeWeight_lip m j).dist_le_mul x y
  have h₂ := (residueWeight_lip q a).dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h₁ h₂
  change dist ((f x * g x : ℝ) : ℂ) ((f y * g y : ℝ) : ℂ) ≤ _
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq,
    show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |f x - f y| * 1 + 1 * |g x - g y| := by gcongr; exacts [hg x, hf y]
    _ ≤ _ := by
      rw [mul_one, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast, add_mul]
      exact add_le_add h₁ h₂

private theorem mode_norm (k : Frequency 2) (x : UnitTorus 2) : ‖mode 1 2 k x‖ = 1 := by
  change ‖∏ j, fourier (k j) (x j)‖ = 1
  rw [norm_prod]
  simp only [fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private theorem mode_sample (N q n : ℕ) (k : Frequency 2) :
    mode 1 2 k (samplePoint N q n) = linearMode N q (k 0) (k 1) n := by
  rw [show samplePoint N q n = fun j => (![(n : ℝ) / (4 * N), (n : ℝ) / q] j : AddCircle (1 : ℝ)) by
    funext j
    fin_cases j <;> rfl]
  change AN06.Fourier.mode 1 2 k _ = _
  rw [AN06.Fourier.mode_formula]
  unfold linearMode additivePhase
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_one, div_one]
  congr 1
  ring

private def windowCoeff (m q j : ℕ) (a : ZMod q) (K : ℕ) (k : Frequency 2) : ℂ :=
  (∏ i, (weight K (k i) : ℂ)) * coefficient 1 2 (window m q j a) k

private theorem windowCoeff_norm (m q j : ℕ) (a : ZMod q) (K : ℕ) (k : Frequency 2) :
    ‖windowCoeff m q j a K k‖ ≤ 1 := by
  have hw (i : Fin 2) : ‖(weight K (k i) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hc : ‖coefficient 1 2 (window m q j a) k‖ ≤ 1 := by
    unfold coefficient
    have hh := MeasureTheory.norm_integral_le_of_norm_le_const (μ := haar 1 2)
      (Filter.Eventually.of_forall fun x => (show ‖window m q j a x * mode 1 2 (-k) x‖ ≤ 1 by
        rw [norm_mul, mode_norm, mul_one]
        exact window_norm ..))
    simpa using hh
  rw [windowCoeff, norm_mul, norm_prod]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hw i))).trans hc

private theorem rate_bound (K : ℕ) : rate K ≤ 4 / Real.sqrt (K+1 : ℝ) := by
  let z : ℝ := (K : ℝ) + 1
  have hz : 0 < z := by positivity
  have hz' : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hlog : Real.log (2 * z) ≤ 4 * Real.sqrt z := by
    rw [Real.log_mul (by norm_num) hz.ne']
    have hlog' := Real.log_sqrt hz.le
    -- Use the elementary logarithm bound on the square root.
    nlinarith [Real.log_le_sub_one_of_pos hz', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      Real.sqrt_nonneg z, hlog']
  change Real.log (2*z) / z ≤ _
  apply (div_le_iff₀ hz).mpr
  conv_rhs => rw [← Real.sq_sqrt hz.le]
  rw [show 4 / Real.sqrt z * Real.sqrt z ^ 2 = 4 * Real.sqrt z by field_simp]
  exact hlog

private theorem windowapprox {c : ℝ} (hc : ∀ (d K : ℕ) (f : UnitTorus d → ℂ) (L : ℝ≥0),
    LipschitzWith L f → ∀ x, ‖mean d K f x - f x‖ ≤ c * (d : ℝ) * (L : ℝ) * rate K)
    (m q j K : ℕ) (a : ZMod q) (x : UnitTorus 2) :
    ‖(∑ k ∈ frequencyBox 2 K, windowCoeff m q j a K k * mode 1 2 k x) - window m q j a x‖
      ≤ c * 2 * (8 * m + q) * rate K := by
  have hlip := window_lip m q j a
  unfold windowCoeff
  rw [← PositiveApproximation.polynomial 2 K _ (hlip.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x]
  simpa only [Nat.cast_ofNat, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    using hc 2 K _ _ hlip x

private theorem average_norm_le {I : Type*} (s : Finset I) (f : I → ℂ) {B : ℝ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖finiteAverage s f‖ ≤ B := by
  calc
    _ ≤ s.expect (fun i => ‖f i‖) := RCLike.norm_expect_le (K := ℂ)
    _ ≤ s.expect (fun _ => B) := Finset.expect_le_expect hf
    _ = _ := Finset.expect_const hs _

private theorem average_separation {I J : Type*} (s : Finset I) (t : Finset J)
    (f : I → J → ℂ) (c : J → ℂ) :
    finiteAverage s (fun i => ∑ j ∈ t, c j * f i j) =
      ∑ j ∈ t, c j * finiteAverage s (fun i => f i j) := by
  rw [finiteAverage, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteAverage, Finset.mul_expect]

private theorem select_component {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (c z : I → ℂ) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) {δ : ℝ}
    (h : δ ≤ ‖∑ i ∈ s, c i * z i‖) :
    ∃ i ∈ s, δ / (s.card : ℝ) ≤ ‖z i‖ := by
  by_contra! hn
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hlt : (∑ i ∈ s, ‖c i * z i‖) < ∑ _i ∈ s, δ / (s.card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hc i hi))).trans_lt (hn i hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at hlt
  exact (not_lt_of_ge h) ((norm_sum_le _ _).trans_lt hlt)

private theorem common_component {I J : Type*} (s : Finset I) (t : Finset J) (ht : t.Nonempty)
    (P : I → J → Prop) (hP : ∀ i ∈ s, ∃ j ∈ t, P i j) :
    ∃ j ∈ t, ∃ s' ⊆ s, s.card ≤ t.card * s'.card ∧ ∀ i ∈ s', P i j := by
  classical
  let f (i : I) := if hi : i ∈ s then (hP i hi).choose else ht.choose
  have hf (i : I) (hi : i ∈ s) : f i ∈ t ∧ P i (f i) := by
    rw [show f i = (hP i hi).choose from dite_eq_left hi]
    exact (hP i hi).choose_spec
  by_contra! hn
  have heq := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := s) (t := t) (fun i hi => (hf i hi).1)
  have hlt (j : J) (hj : j ∈ t) : t.card * (s.filter (fun i => f i = j)).card < s.card := by
    by_contra! hj'
    obtain ⟨i, hi, hbad⟩ := hn j hj (s.filter fun i => f i = j) (Finset.filter_subset _ _) hj'
    rw [Finset.mem_filter] at hi
    exact hbad (hi.2 ▸ (hf i hi.1).2)
  have hall : (∑ j ∈ t, t.card * (s.filter fun i => f i = j).card) < ∑ _j ∈ t, s.card :=
    Finset.sum_lt_sum_of_nonempty ht hlt
  rw [← Finset.mul_sum, ← heq, Finset.sum_const, nsmul_eq_mul] at hall
  exact (lt_irrefl _) hall

private theorem card_frequencyBox (K : ℕ) : (frequencyBox 2 K).card = (2 * K + 1) ^ 2 := by
  unfold frequencyBox
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private theorem frequencyBox_bound {K : ℕ} {k : Frequency 2} (hk : k ∈ frequencyBox 2 K)
    (i : Fin 2) : |(k i : ℝ)| ≤ K := by
  have hi := (Fintype.mem_piFinset.mp hk) i
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  exact abs_le.mpr ⟨by exact_mod_cast hi₁, by exact_mod_cast hi₂⟩

private theorem window_sum_freeze {N q m : ℕ} [NeZero q] (hN : 0 < N) (hq : 0 < q) (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (Y : ℝ → ZMod q → ℕ → ℂ)
    (hY : ∀ n ∈ initialSegment N, ∀ x ∈ Set.Icc (0 : ℝ) N, ∀ a,
      ‖Y x a n - Y n a n‖ ≤ L * (|(n : ℝ) - x| / N))
    (n : ℕ) (hn : n ∈ initialSegment N) :
    ‖(∑ i : Fin (m+1) × ZMod q, window m q i.1 i.2 (samplePoint N q n) *
      Y ((i.1.val : ℝ) / m * N) i.2 n) - Y n (n : ZMod q) n‖ ≤ L / m := by
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  let u := (n : ℝ) / N
  let τ (j : Fin (m+1)) := (j.val : ℝ) / m * N
  have hτ (j : Fin (m+1)) : τ j ∈ Set.Icc (0 : ℝ) N := by
    constructor
    · dsimp [τ]; positivity
    · have hj : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      exact mul_le_of_le_one_left hN'.le ((div_le_one hm').mpr hj)
  have hsum : ∑ j : Fin (m+1), timeWeight m j u = 1 :=
    sum_timeWeight m (by dsimp [u]; positivity) ((div_le_one hN').mpr hn')
  have hreindex : (∑ i : Fin (m+1) × ZMod q, window m q i.1 i.2 (samplePoint N q n) *
      Y (τ i.1) i.2 n) = ∑ j : Fin (m+1),
        (timeWeight m j u : ℂ) * Y (τ j) (n : ZMod q) n := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (n : ZMod q)]
    · simp [window, scaledTime_sample hN (Finset.mem_Icc.mp hn).2, residueWeight_sample hq, u]
    · intro a _ ha
      simp [window, residueWeight_sample hq, Ne.symm ha]
    · simp
  rw [hreindex]
  have hs' : (∑ j : Fin (m+1), (timeWeight m j u : ℂ)) = 1 := by exact_mod_cast hsum
  have hcalc : (∑ j : Fin (m+1), (timeWeight m j u : ℂ) * Y (τ j) (n : ZMod q) n) -
      Y n (n : ZMod q) n = ∑ j : Fin (m+1), (timeWeight m j u : ℂ) *
        (Y (τ j) (n : ZMod q) n - Y n (n : ZMod q) n) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs', one_mul]
  rw [hcalc]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ j : Fin (m+1), timeWeight m j u * (L / m))
    (Finset.sum_le_sum fun j _ => ?_) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (timeWeight_nonneg ..)]
    by_cases hzero : timeWeight m j u = 0
    · simp [hzero]
    · have hbound : |(n : ℝ) - τ j| / N ≤ 1 / (m : ℝ) := by
        have hj := (timeWeight_support ((timeWeight_nonneg m j u).lt_of_ne (Ne.symm hzero))).le
        have he : (m : ℝ) * ((n : ℝ) - τ j) / N = (m : ℝ) * u - j := by
          dsimp [τ, u]
          field_simp
        rw [← he, abs_div, abs_mul, abs_of_pos hm', abs_of_pos hN', mul_div_assoc] at hj
        exact (le_div_iff₀ hm').mpr (by rwa [mul_comm])
      exact mul_le_mul_of_nonneg_left ((hY n hn _ (hτ j) _).trans (by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hbound hL))
        (timeWeight_nonneg ..)
  · rw [← Finset.sum_mul, hsum, one_mul]

private theorem find_frozen_mode {N q m K : ℕ} (hN : 0 < N) (hq : 0 < q) (hm : 0 < m)
    (H : Finset ℕ) (P : ℕ → ℕ → ℂ) (Y : ℕ → ℝ → ZMod q → ℕ → ℂ)
    {U V L δ E : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hP : ∀ h ∈ H, ∀ n ∈ initialSegment N, ‖P h n‖ ≤ U)
    (hY : ∀ h ∈ H, ∀ x ∈ Set.Icc (0 : ℝ) N, ∀ a, ∀ n ∈ initialSegment N, ‖Y h x a n‖ ≤ V)
    (hvariation : ∀ h ∈ H, ∀ n ∈ initialSegment N, ∀ x ∈ Set.Icc (0 : ℝ) N, ∀ a,
      ‖Y h x a n - Y h n a n‖ ≤ L * (|(n : ℝ) - x| / N))
    (hlarge : ∀ h ∈ H, δ ≤ ‖finiteAverage (initialSegment N) (fun n =>
      P h n * Y h n (n : ZMod q) n)‖)
    (hApprox : ∀ (j : Fin (m+1)) (a : ZMod q) (x : UnitTorus 2),
      ‖(∑ k ∈ frequencyBox 2 K, windowCoeff m q j a K k * mode 1 2 k x) - window m q j a x‖ ≤ E)
    (hError : U * (L / m) + ((m : ℝ)+1) * q * (U * V * E) ≤ δ / 2) :
    ∃ (H' : Finset ℕ) (a : ZMod q) (τ : ℝ) (j k : ℤ),
      H' ⊆ H ∧ τ ∈ Set.Icc (0 : ℝ) N ∧ |(j : ℝ)| ≤ K ∧ |(k : ℝ)| ≤ K ∧
      H.card ≤ ((m+1) * q * (2*K+1)^2) * H'.card ∧
      ∀ h ∈ H', δ / (2 * ((m : ℝ)+1) * q * (2*K+1)^2) ≤
        ‖finiteAverage (initialSegment N) (fun n =>
          P h n * linearMode N q j k n * Y h τ a n)‖ := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let I := Fin (m+1) × ZMod q
  let modes := frequencyBox 2 K
  let J := I × {k // k ∈ modes}
  let τ (j : Fin (m+1)) := (j.val : ℝ) / m * N
  let aSeg := initialSegment N
  let labels : Finset J := Finset.univ
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hτ (j : Fin (m+1)) : τ j ∈ Set.Icc (0 : ℝ) N := by
    constructor
    · dsimp [τ]; positivity
    · have hj : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hm').mpr hj)
  have hlcard : labels.card = (m+1)*q*(2*K+1)^2 := by
    simp [labels, J, I, modes, ZMod.card, card_frequencyBox]
  have hIcard : (Fintype.card I : ℝ) = ((m : ℝ)+1) * q := by simp [I, ZMod.card]
  have hLabels : labels.Nonempty := by
    apply Finset.card_pos.mp
    rw [hlcard]
    positivity
  have hSeg : aSeg.Nonempty := ⟨1, by simpa [aSeg, initialSegment] using (Nat.succ_le_of_lt hN)⟩
  let CO (i : J) := windowCoeff m q i.1.1 i.1.2 K i.2.val
  let Z (h : ℕ) (n : ℕ) (i : J) :=
    P h n * linearMode N q (i.2.val 0) (i.2.val 1) n * Y h (τ i.1.1) i.1.2 n
  let goal (h : ℕ) (i : J) :=
    δ / (2 * (labels.card : ℝ)) ≤ ‖finiteAverage aSeg (fun n => Z h n i)‖
  have hexists (h : ℕ) (hh : h ∈ H) : ∃ i ∈ labels, goal h i := by
    let f n := P h n * Y h n (n : ZMod q) n
    let g n := P h n * (∑ i : I, window m q i.1 i.2 (samplePoint N q n) *
      Y h (τ i.1) i.2 n)
    let b n := ∑ i ∈ labels, CO i * Z h n i
    have hfg (n : ℕ) (hn : n ∈ aSeg) : ‖g n - f n‖ ≤ U * (L / m) := by
      dsimp [g, f]
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hP h hh n hn)
        (window_sum_freeze hN hq hm hL (Y h) (hvariation h hh) n hn) (norm_nonneg _) hU
    have hbg (n : ℕ) (hn : n ∈ aSeg) :
        ‖b n - g n‖ ≤ ((m : ℝ)+1) * q * (U * V * E) := by
      have heq : b n - g n = ∑ i : I,
          P h n * ((∑ k ∈ modes, windowCoeff m q i.1 i.2 K k * mode 1 2 k (samplePoint N q n)) -
            window m q i.1 i.2 (samplePoint N q n)) * Y h (τ i.1) i.2 n := by
        unfold b g labels
        rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold CO Z
        rw [mul_sub, sub_mul, mul_assoc (P h n)]
        congr 1
        · rw [← mul_assoc (P h n), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_attach modes]
          apply Finset.sum_congr rfl
          intro k _
          rw [mode_sample]
          ring
        · ring
      rw [heq]
      refine (norm_sum_le _ _).trans (le_trans
        (b := ∑ _i : I, U * V * E)
        (Finset.sum_le_sum fun i _ => ?_) ?_)
      · rw [norm_mul, norm_mul]
        have happ := hApprox i.1 i.2 (samplePoint N q n)
        have hE := (norm_nonneg _).trans happ
        calc
          _ ≤ (U * E) * V :=
            mul_le_mul (mul_le_mul (hP h hh n hn) happ (norm_nonneg _) hU)
              (hY h hh (τ i.1) (hτ _) i.2 n hn) (norm_nonneg _) (mul_nonneg hU hE)
          _ = _ := by ring
      · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hIcard]
    have hclose : ‖finiteAverage aSeg b - finiteAverage aSeg f‖ ≤ δ / 2 := by
      change ‖aSeg.expect b - aSeg.expect f‖ ≤ _
      rw [← Finset.expect_sub_distrib]
      apply (average_norm_le aSeg (fun n => b n - f n) hSeg
        (B := U * (L / m) + ((m : ℝ)+1) * q * (U * V * E)) (fun n hn => ?_)).trans hError
      rw [show b n - f n = (b n - g n) + (g n - f n) by abel]
      exact (norm_add_le _ _).trans (by linarith [hbg n hn, hfg n hn])
    have hbig : δ / 2 ≤ ‖finiteAverage aSeg b‖ := by
      have hc := norm_sub_norm_le (finiteAverage aSeg f) (finiteAverage aSeg b)
      rw [norm_sub_rev] at hc
      linarith [hlarge h hh]
    rw [show finiteAverage aSeg b = ∑ i ∈ labels,
      CO i * finiteAverage aSeg (fun n => Z h n i) from average_separation _ _ _ _] at hbig
    obtain ⟨i, hi, hlow⟩ := select_component labels hLabels CO _ (fun i _ => windowCoeff_norm ..) hbig
    refine ⟨i, hi, ?_⟩
    unfold goal
    convert hlow using 1
    ring
  obtain ⟨i, _, H', hH', hHcard, hgoal⟩ := common_component H labels hLabels goal hexists
  refine ⟨H', i.1.2, τ i.1.1, i.2.val 0, i.2.val 1, hH', hτ _,
    frequencyBox_bound i.2.property _, frequencyBox_bound i.2.property _, ?_, ?_⟩
  · rwa [hlcard] at hHcard
  · intro h hh
    have hh' := hgoal h hh
    unfold goal at hh'
    rw [hlcard] at hh'
    simpa [Z, aSeg, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hh'

private theorem controlled_frozen_mode :
    ∃ B : ℕ, ∀ {N q : ℕ} (_hN : 0 < N) (_hq : 0 < q) (H : Finset ℕ)
      (P : ℕ → ℕ → ℂ) (Y : ℕ → ℝ → ZMod q → ℕ → ℂ) (R : ℝ),
      2 ≤ R → (q : ℝ) ≤ R →
      (∀ h ∈ H, ∀ n ∈ initialSegment N, ‖P h n‖ ≤ R) →
      (∀ h ∈ H, ∀ x ∈ Set.Icc (0 : ℝ) N, ∀ a, ∀ n ∈ initialSegment N, ‖Y h x a n‖ ≤ R) →
      (∀ h ∈ H, ∀ n ∈ initialSegment N, ∀ x ∈ Set.Icc (0 : ℝ) N, ∀ a,
        ‖Y h x a n - Y h n a n‖ ≤ R * (|(n : ℝ) - x| / N)) →
      (∀ h ∈ H, 1 / R ≤ ‖finiteAverage (initialSegment N) (fun n =>
        P h n * Y h n (n : ZMod q) n)‖) →
      ∃ (H' : Finset ℕ) (a : ZMod q) (τ : ℝ) (j k : ℤ),
        H' ⊆ H ∧ τ ∈ Set.Icc (0 : ℝ) N ∧ |(j : ℝ)| ≤ R ^ B ∧ |(k : ℝ)| ≤ R ^ B ∧
        (H.card : ℝ) ≤ R ^ B * (H'.card : ℝ) ∧
        ∀ h ∈ H', 1 / R ^ B ≤ ‖finiteAverage (initialSegment N) (fun n =>
          P h n * linearMode N q j k n * Y h τ a n)‖ := by
  obtain ⟨c, hc, hApprox⟩ := PositiveApproximation.approximation
  let b := ⌈c⌉₊
  let a := 2 * (b + 27) + 1
  let p := 8 + 2 * (a+2)
  refine ⟨p + 2, ?_⟩
  intro N q hN hq H P Y R hR hqR hP hY hvar hlarge
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hpow (n : ℕ) : (2 : ℝ)^n ≤ R^n := pow_le_pow_left₀ (by norm_num) hR _
  have hpow1 (n : ℕ) : 1 ≤ R^n := one_le_pow₀ hR1
  have hcR : c ≤ R ^ b := (Nat.le_ceil c).trans
    ((by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le : (b : ℝ) ≤ 2 ^ b).trans (hpow b))
  let m := ⌈4 * R^3⌉₊
  let K := ⌈R^(2 * (b+27))⌉₊
  have hmlo : 4 * R^3 ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := (by positivity : 0 < 4 * R^3).trans_le hmlo
    exact_mod_cast this
  have hmhi : (m : ℝ) + 1 ≤ R^7 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * R^3)).le
    change (m : ℝ) ≤ 4 * R^3 + 1 at h
    calc
      (m : ℝ) + 1 ≤ 6 * R^3 := by nlinarith [hpow1 3]
      _ ≤ R^4 * R^3 := by gcongr; exact (by norm_num : (6:ℝ) ≤ 2^4).trans (hpow 4)
      _ = R^7 := by ring
  have hKlo : R^(2 * (b+27)) ≤ (K : ℝ) + 1 :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hKhi : (K : ℝ) ≤ R^a := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ R^(2 * (b+27)))).le
    change (K : ℝ) ≤ R^(2 * (b+27)) + 1 at h
    calc
      (K : ℝ) ≤ 2 * R^(2 * (b+27)) := by nlinarith [hpow1 (2 * (b+27))]
      _ ≤ R * R^(2 * (b+27)) := by gcongr
      _ = R^a := by simp only [a, pow_succ]; ring
  have hLip : 8 * (m : ℝ) + q ≤ R^11 := by
    have hlow : R ≤ R^7 := by
      simpa only [pow_one] using pow_le_pow_right₀ hR1 (by decide : 1 ≤ 7)
    calc
      _ ≤ 9 * R^7 := by linarith
      _ ≤ R^4 * R^7 := by gcongr; exact (by norm_num : (9:ℝ) ≤ 2^4).trans (hpow 4)
      _ = R^11 := by ring
  have hsqrt : R^(b+27) ≤ Real.sqrt (K+1 : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    simpa only [← pow_mul, mul_comm 2] using hKlo
  have hrate : rate K ≤ 4 / R^(b+27) :=
    (rate_bound K).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt)
  have happ (j : Fin (m+1)) (r : ZMod q) (x : UnitTorus 2) :
      ‖(∑ k ∈ frequencyBox 2 K, windowCoeff m q j r K k * mode 1 2 k x) -
        window m q j r x‖ ≤ 1 / R^13 := by
    have hrate0 : 0 ≤ rate K := by
      apply div_nonneg (Real.log_nonneg _) (by positivity)
      have : (1:ℝ) ≤ (K:ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg K)
      linarith
    calc
      _ ≤ c * 2 * (8*m+q) * rate K := windowapprox hApprox m q j K r x
      _ ≤ R^b * 2 * R^11 * (4 / R^(b+27)) := by
        gcongr
      _ = 8 / R^16 := by
        rw [pow_add]
        have hp : R^27 = R^11 * R^16 := by ring
        rw [hp]
        field_simp
        ring
      _ ≤ 1 / R^13 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [show R^16 = R^3 * R^13 by ring]
        have h8 : (8 : ℝ) ≤ R^3 := by simpa only [show (2:ℝ)^3 = 8 by norm_num] using hpow 3
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 (show 0 ≤ R^13 by positivity)
  have hwin : ((m : ℝ)+1) * q ≤ R^8 := by
    calc
      _ ≤ R^7 * R := mul_le_mul hmhi hqR (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have herror : R * (R / (m : ℝ)) + ((m : ℝ)+1) * q * (R * R * (1/R^13)) ≤ (1/R)/2 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm0
    have h₁ : R * (R / (m : ℝ)) ≤ 1 / (4 * R) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hm' (by positivity)).mpr
      convert hmlo using 1 <;> ring
    have h₂ : ((m : ℝ)+1) * q * (R * R * (1/R^13)) ≤ 1 / (4 * R) := by
      calc
        _ ≤ R^8 * (R * R * (1/R^13)) := mul_le_mul_of_nonneg_right hwin (by positivity)
        _ = 1 / R^3 := by field_simp
        _ ≤ 1 / (4*R) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right (hpow 2) hR0.le]
    calc
      _ ≤ 1/(4*R) + 1/(4*R) := add_le_add h₁ h₂
      _ = (1/R)/2 := by ring
  obtain ⟨H', r, τ, j, k, hH', hτ, hj, hk, hcard, hmean⟩ :=
    find_frozen_mode hN hq hm0 H P Y hR0.le hR0.le hR0.le hP hY hvar hlarge happ herror
  have hmodecount : 2 * (K : ℝ) + 1 ≤ R^(a+2) := by
    calc
      _ ≤ 4 * R^a := by linarith [hpow1 a]
      _ ≤ R^2 * R^a := by gcongr; exact (by norm_num : (4:ℝ) ≤ 2^2).trans (hpow 2)
      _ = _ := by rw [pow_add]; ring
  have hcnt : ((m : ℝ)+1) * q * (2*(K : ℝ)+1)^2 ≤ R^p := by
    unfold p
    rw [pow_add, show 2 * (a+2) = (a+2)*2 by omega, pow_mul]
    gcongr
  have hp : a ≤ p+2 := by dsimp [p]; omega
  refine ⟨H',r,τ,j,k,hH',hτ,hj.trans (hKhi.trans (pow_le_pow_right₀ hR1 hp)),
    hk.trans (hKhi.trans (pow_le_pow_right₀ hR1 hp)), ?_, ?_⟩
  · have hh : (H.card : ℝ) ≤ (((m : ℝ)+1) * q * (2*(K : ℝ)+1)^2) * H'.card := by
      exact_mod_cast hcard
    exact hh.trans (mul_le_mul_of_nonneg_right (hcnt.trans (pow_le_pow_right₀ hR1 (by omega))) (Nat.cast_nonneg _))
  · intro h hh
    apply le_trans ?_ (hmean h hh)
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      _ = R * 2 * (((m : ℝ)+1) * q * (2*(K : ℝ)+1)^2) := by ring
      _ ≤ R^2 * R^p := mul_le_mul (by nlinarith) hcnt (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring

open private q_one_le q_mono q_pow_le budget_at_ceiling rational_basis_at_ceiling
  norm_le_lipschitzNorm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem truncate_norm {N : ℕ} {f : IntegerSequence}
    (hf : InvRankDataSpec.OneBoundedOnSegment N f) (n : ℤ) :
    ‖InvRankDataSpec.truncateToSegment N f n‖ ≤ 1 := by
  unfold InvRankDataSpec.truncateToSegment
  split
  · rename_i hn
    have hz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hm : n.toNat ∈ initialSegment N := by
      rw [initialSegment, Finset.mem_Icc]
      omega
    simpa only [hz] using hf n.toNat hm
  · simp

private theorem derivative_norm {N : ℕ} {f : IntegerSequence}
    (hf : InvRankDataSpec.OneBoundedOnSegment N f) (h n : ℤ) :
    ‖InvRankDataSpec.derivative N f h n‖ ≤ 1 := by
  rw [InvRankDataSpec.derivative, norm_mul, conjugate, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (truncate_norm hf _)).trans (truncate_norm hf _)

theorem removeErrors : removeErrorsStatement.{u,v} := by
  intro t l C
  obtain ⟨Cp, hPeriod⟩ := periodicLift.{u,v} t C
  obtain ⟨Cs, hSmooth⟩ := InvFreeze.smoothVariation.{u,v} t t 1 C
  obtain ⟨Cb, hBox⟩ := Grids.fundamentalBox.{u,v} t t
  obtain ⟨Ct, hTranslate⟩ := ChainMetric.translationComparison.{u,v} t t
  obtain ⟨E, hMode⟩ := controlled_frozen_mode
  let B₀ := max C (max Cp Cs)
  let T := B₀ + 2
  let Ct' := (T+4)*(3*Ct+1)
  let V := max T Ct'
  let D := max (T + E + 2) (V + 4)
  refine ⟨D, ?_⟩
  intro G M d N B A f H φ g F η S r e z ht hl hA hf hH hDense hφ hFour hRank hd hB hr hh
  have hN := hDense.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let ε (h : ℕ) := liftedPolynomial S (e h)
  let γ := liftedPolynomial S r
  have hs := filtration_nilpotent M.toFilteredLieGroup
  obtain ⟨b,hb,hbQ,hbDen⟩ := hr
  obtain ⟨q,hq,hqQ,a,hrep,⟨q₀,hq₀,hq₀Q,hq₀Grid⟩,ha⟩ :=
    hPeriod G M d B A S r hA hd hB hs ⟨b,hb,hbQ,fun i j => by
      obtain ⟨v,hv,_⟩ := hbDen i j
      exact ⟨v,hv⟩⟩
  have hexact (h : ℕ) (hh' : h ∈ H) := removeCoefficients G t M.toFilteredLieGroup S (g h)
    r (e h) (z h) (hh h hh').1 (hh h hh').2.1
  classical
  let w (h : ℕ) : M.AdaptedPolynomial := if hm : h ∈ H then (hexact h hm).choose else g h
  have hw (h : ℕ) (hm : h ∈ H) :
      (∀ n : ℝ, (w h).eval M n = ((ε h).eval n)⁻¹ * (g h).eval M n * (γ.eval n)⁻¹) ∧
      (w h).eval M 0 = 1 ∧ ∀ i : Fin t, projectedCoefficient (w h) i.succ = z h i := by
    rw [show w h = (hexact h hm).choose from dite_eq_left hm]
    exact (hexact h hm).choose_spec
  have hfact (h : ℕ) (hm : h ∈ H) (n : ℝ) :
      (g h).eval M n = (ε h).eval n * (w h).eval M n * γ.eval n := by
    rw [(hw h hm).1]
    simp [mul_assoc]
  let R := Q A T
  have hCT : C ≤ T := by dsimp [T, B₀]; omega
  have hCP : Cp ≤ T := by dsimp [T, B₀]; omega
  have hCS : Cs ≤ T := by dsimp [T, B₀]; omega
  have hDT : T ≤ D := by dsimp [D]; omega
  have hPowers : Q A C * Q A Cs ≤ R := by
    calc
      _ ≤ Q A B₀ ^ 2 := by
        rw [pow_two]
        exact mul_le_mul (q_mono A hA (le_max_left _ _))
          (q_mono A hA ((le_max_right Cp Cs).trans (le_max_right _ _))) (by unfold Q; positivity)
          (by unfold Q; positivity)
      _ ≤ R := q_pow_le A hA B₀ 2
  have hR2 : 2 ≤ R := by
    have hp : 1 ≤ power A T := one_le_pow₀ (by linarith)
    have he := Real.add_one_le_exp (power A T)
    unfold R Q
    linarith
  let height := ⌈Q A T⌉₊
  have hdT : ControlledCount A T d := hd.trans (pow_le_pow_right₀ (by linarith : 1 ≤ A) hCT)
  have hheight : 1 ≤ height := (budget_at_ceiling A hA d T hdT).1
  have hBasis : ChartSpec.RationalBasis B.basis height :=
    rational_basis_at_ceiling B A C T hA hCT hB
  have hdiam := (hBox G d height M B hs hheight hBasis).2.2
  have hFbounds (h : ℕ) (hm : h ∈ H) :
      (∀ x, ‖F h x‖ ≤ Q A C) ∧
      ∀ x y, ‖F h x - F h y‖ ≤ Q A C * B.quotientDistance x y := by
    have hdata := (hh h hm).2.2.2
    have h := norm_le_lipschitzNorm B (F h) hdata.1 _ hdiam
    exact ⟨fun x => (h.1 x).trans hdata.2.1, fun x y => (h.2 x y).trans
      (mul_le_mul_of_nonneg_right hdata.2.1 (quotientDistance_nonneg B x y))⟩
  have hSmooth' (h : ℕ) (hm : h ∈ H) (x y : ℝ)
      (hx : x ∈ Set.Icc (0 : ℝ) N) (hy : y ∈ Set.Icc (0 : ℝ) N) :
      ‖ChartSpec.logCoords B.basis ((ε h).eval x)‖ ≤ Q A Cs ∧
      ∀ p : G.G, B.quotientDistance (QuotientGroup.mk ((ε h).eval x * p))
        (QuotientGroup.mk ((ε h).eval y * p)) ≤ Q A Cs * (|y-x| / N) := by
    have hBnd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) N) : ‖(fun _ : Fin 1 => x)‖ ≤ (N : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have hnorm : ‖(fun _ : Fin 1 => x) - (fun _ => y)‖ = |y-x| := by
      rw [← abs_sub_comm]
      exact (pi_norm_const (ι := Fin 1) (x-y)).trans (Real.norm_eq_abs _)
    simpa only [boxPolynomial_eval, hnorm] using hSmooth G d N M B A (boxPolynomial (ε h))
      hs hA hd hB (liftedPolynomial_smooth B hN S (e h) (hh h hm).2.2.1)
      (fun _ => x) (fun _ => y) (hBnd x hx) (hBnd y hy)
  let P (h n : ℕ) := InvRankDataSpec.derivative N f h n * φ.eval h n
  let Y (h : ℕ) (τ : ℝ) (a₀ : ZMod q) (n : ℕ) :=
    F h (QuotientGroup.mk ((ε h).eval τ * (w h).eval M n * a a₀))
  have hP (h : ℕ) (_hm : h ∈ H) (n : ℕ) (_hn : n ∈ initialSegment N) : ‖P h n‖ ≤ R := by
    obtain ⟨Sφ,Lφ,hSφ,hLφ,hSumφ,hNormφ,_⟩ := hφ.1.2
    have hbφ : ‖φ.eval h n‖ ≤ Q A C := (hNormφ _).trans (by linarith)
    dsimp only [P]
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (derivative_norm hf h n)).trans hbφ).trans
      (q_mono A hA hCT)
  have hY (h : ℕ) (hm : h ∈ H) (τ : ℝ) (_hτ : τ ∈ Set.Icc (0 : ℝ) N)
      (a₀ : ZMod q) (n : ℕ) (_hn : n ∈ initialSegment N) : ‖Y h τ a₀ n‖ ≤ R :=
    ((hFbounds h hm).1 _).trans (q_mono A hA hCT)
  have hvar (h : ℕ) (hm : h ∈ H) (n : ℕ) (hn : n ∈ initialSegment N) (τ : ℝ)
      (hτ : τ ∈ Set.Icc (0 : ℝ) N) (a₀ : ZMod q) :
      ‖Y h τ a₀ n - Y h n a₀ n‖ ≤ R * (|(n : ℝ) - τ| / N) := by
    have hn' : (n : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨by positivity, by
      exact_mod_cast (Finset.mem_Icc.mp hn).2⟩
    let p := (w h).eval M n * a a₀
    change ‖F h (QuotientGroup.mk ((ε h).eval τ * (w h).eval M n * a a₀)) -
      F h (QuotientGroup.mk ((ε h).eval n * (w h).eval M n * a a₀))‖ ≤ _
    simp only [mul_assoc]
    calc
      _ ≤ Q A C * B.quotientDistance (QuotientGroup.mk ((ε h).eval τ * p))
          (QuotientGroup.mk ((ε h).eval n * p)) := (hFbounds h hm).2 _ _
      _ ≤ Q A C * (Q A Cs * (|(n : ℝ) - τ| / N)) :=
        mul_le_mul_of_nonneg_left ((hSmooth' h hm τ n hτ hn').2 p) (by unfold Q; positivity)
      _ ≤ R * (|(n : ℝ) - τ| / N) := by rw [← mul_assoc]; gcongr
  have hreps (n : ℕ) : (QuotientGroup.mk (γ.eval n) : M.Quotient) =
      QuotientGroup.mk (a (n : ZMod q)) := by simpa using hrep (n : ℤ)
  have hlarge (h : ℕ) (hm : h ∈ H) :
      1 / R ≤ ‖finiteAverage (initialSegment N) fun n => P h n * Y h n (n : ZMod q) n‖ := by
    have htest (n : ℕ) : P h n * Y h n (n : ZMod q) n =
        P h n * F h (QuotientGroup.mk ((g h).eval M n)) := by
      unfold Y
      rw [hfact h hm]
      have heq := congrArg (fun x : M.Quotient => ((ε h).eval n * (w h).eval M n) • x) (hreps n).symm
      rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul] at heq
      rw [heq]
    simp_rw [htest]
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (q_mono A hA hCT)).trans
      (hh h hm).2.2.2.2.2.2
  obtain ⟨H', a₀, τ, j, k, hH', hτ, hj, hk, hcard, hmean⟩ :=
    hMode hN hq H P Y R hR2 (hqQ.trans (q_mono A hA hCP)) hP hY hvar hlarge
  let r₀ := a a₀
  let M' := conjModel M r₀
  let B' := conjBasis B r₀
  have hε (h : ℕ) (hm : h ∈ H') :
      ‖ChartSpec.logCoords B.basis ((ε h).eval τ)‖ ≤ Q A Cs :=
    (hSmooth' h (hH' hm) τ τ hτ hτ).1
  have hQtrans : ChainMetricSpec.budget d height Ct ≤ Q A Ct' :=
    (budget_at_ceiling A hA d T hdT).2 Ct
  have hTran (h : ℕ) (hm : h ∈ H') (c : G.G) (hc : c = r₀ ∨ c = (ε h).eval τ)
      (x y : M.Quotient) :
      B.quotientDistance (c • x) (c • y) ≤ Q A Ct' * B.quotientDistance x y := by
    have hclog : ‖ChartSpec.logCoords B.basis c‖ ≤ (height : ℝ) := by
      apply le_trans ?_ (Nat.le_ceil (Q A T))
      rcases hc with rfl | rfl
      · exact (ha _).trans (q_mono A hA hCP)
      · exact (hε h hm).trans (q_mono A hA hCS)
    exact ((hTranslate G d height M B hs hheight hBasis c hclog).2 x y).1.trans
      (mul_le_mul_of_nonneg_right hQtrans (quotientDistance_nonneg B x y))
  have hObs (h : ℕ) (hm : h ∈ H') := adjustedObservable B r₀ ((ε h).eval τ) (F h) η
    (hh h (hH' hm)).2.2.2.2.2.1 (Q A C) (Q A C) (Q A Ct')
      (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
      (hFbounds h (hH' hm)).1 (hFbounds h (hH' hm)).2 (hTran h hm)
  let F' (h : ℕ) : M'.Quotient → ℂ := if hm : h ∈ H' then (hObs h hm).choose else fun _ => 0
  have hRpow : R^E ≤ Q A (T+E) := q_pow_le A hA T E
  have hden : Q A C * R^E ≤ Q A D := by
    have hu := q_mono A hA (show C ≤ T+E by omega)
    calc
      _ ≤ Q A (T+E)^2 := by
        rw [pow_two]
        exact mul_le_mul hu hRpow (by positivity) (Real.exp_pos _).le
      _ ≤ _ := (q_pow_le A hA (T+E) 2).trans (q_mono A hA (le_max_left ..))
  have hRpos : 0 < R^E := by positivity
  have hDense' : Dense A D H'.card N := by
    refine ⟨hN, (Finset.card_le_card hH').trans hDense.2.1, ?_⟩
    calc
      (N : ℝ) / Q A D ≤ N / (Q A C * R^E) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (mul_pos (Real.exp_pos _) hRpos) hden
      _ = (N / Q A C) / R^E := by rw [div_div]
      _ ≤ (H.card : ℝ) / R^E := div_le_div_of_nonneg_right hDense.2.2 hRpos.le
      _ ≤ _ := (div_le_iff₀ hRpos).mpr (by simpa only [mul_comm] using hcard)
  have hNormObs : Q A C + Q A C * Q A Ct' ^ 2 ≤ Q A D := by
    have hC : Q A C ≤ Q A V := q_mono A hA (hCT.trans (le_max_left ..))
    have hCt : Q A Ct' ≤ Q A V := q_mono A hA (le_max_right ..)
    have hv : 1 ≤ Q A V := q_one_le A hA V
    have hv4 : 2 * Q A V ^ 3 ≤ Q A V ^ 4 := by
      rw [pow_succ]
      have htQ : 2 ≤ Q A V := hR2.trans (q_mono A hA (le_max_left ..))
      nlinarith [mul_le_mul_of_nonneg_left htQ (pow_nonneg (by linarith) 3)]
    calc
      _ ≤ Q A V + Q A V * Q A V ^ 2 := by
        have h0 : 0 ≤ Q A Ct' := (Real.exp_pos _).le
        gcongr
      _ ≤ 2 * Q A V ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hv (n := 2)) (by linarith : 0 ≤ Q A V)]
      _ ≤ _ := hv4.trans ((q_pow_le A hA V 4).trans (q_mono A hA (le_max_right ..)))
  refine ⟨H', q, j, k, a₀, r₀, τ, conj_lattice M r₀, conj_rational M r₀, B', w, F',
    hH', hDense', hq, hqQ.trans (q_mono A hA (hCP.trans hDT)), ?_, ?_, hτ.1, hτ.2,
    conjBasis_height B r₀ (fun i j k => by
      obtain ⟨a,ha,hh⟩ := hB i j k
      exact ⟨a,ha,hh.trans (q_mono A hA (hCT.trans hDT))⟩),
    (ha _).trans (q_mono A hA (hCP.trans hDT)),
    ⟨q₀,hq₀,hq₀Q.trans (q_mono A hA (hCP.trans hDT)), hq₀Grid _⟩, ?_, ?_⟩
  · exact hj.trans (hRpow.trans (q_mono A hA (by dsimp [D]; omega)))
  · exact hk.trans (hRpow.trans (q_mono A hA (by dsimp [D]; omega)))
  · intro n hn
    exact (hreps n).trans (by rw [hn])
  · intro h hm
    have hob := (hObs h hm).choose_spec
    have hf' : F' h = (hObs h hm).choose := dite_eq_left hm
    refine ⟨(hw h (hH' hm)).1, (hw h (hH' hm)).2.1, (hw h (hH' hm)).2.2,
      (hε h hm).trans (q_mono A hA (hCS.trans hDT)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf']; exact hob.1
    · rw [hf']; exact hob.2.1
    · rw [hf']; exact hob.2.2.1
    · rw [hf']; exact hob.2.2.2.trans hNormObs
    · unfold LargeMean precision
      apply (div_le_div_of_nonneg_left (by norm_num) hRpos
        (hRpow.trans (q_mono A hA (by dsimp [D]; omega)))).trans
      change 1 / R^E ≤ ‖finiteAverage (initialSegment N) (fun n =>
        P h n * linearMode N q j k n * F' h (QuotientGroup.mk ((w h).eval M n) : M'.Quotient))‖
      rw [hf']
      have heval (n : ℕ) :
          (hObs h hm).choose (QuotientGroup.mk ((w h).eval M n) : M'.Quotient) = Y h τ a₀ n :=
        hob.1 _
      simp_rw [heval]
      exact hmean h hm

end

end LocalUniformity.ErrS

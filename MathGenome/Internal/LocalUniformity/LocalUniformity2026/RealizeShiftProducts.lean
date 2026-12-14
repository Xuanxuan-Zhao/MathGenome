import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealizeShiftProducts
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Mathlib.Analysis.Real.Pi.Bounds
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.RealizeShiftProducts

noncomputable section

open InvSizeSpec InvRankDataSpec InvMultidegreeDataSpec RealizeShiftProductsSpec
open CircleModelSpec

universe u v a b

open private productGroup productManifold exp_product bracket_product productBasis productShuffle
  BasisShuffle.order BasisShuffle.left BasisShuffle.right
  combinedBasis_repr_left combinedBasis_repr_right
  product_height quotientDistance_le_of_chart orderedChart_product_norm
  exp_realLine liftPeriodic phase_periodic phase_norm phase_bound circle_lift_bound phase_add
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem count_add {A : ℝ} {C d e : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (he : ControlledCount A C e) :
    ControlledCount A (C + 1) (d + e) := by
  change (↑(d + e) : ℝ) ≤ A ^ (C + 1)
  rw [Nat.cast_add, pow_succ]
  calc
    (d : ℝ) + e ≤ A ^ C + A ^ C := add_le_add hd he
    _ = A ^ C * 2 := by ring
    _ ≤ A ^ C * A := mul_le_mul_of_nonneg_left hA (by positivity)

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C :=
  Real.one_le_exp (pow_nonneg (by linarith) _)

private theorem Q_succ {A : ℝ} {C : ℕ} (hA : 2 ≤ A) : Q A C ^ 2 ≤ Q A (C + 1) := by
  rw [Q, Q, pow_two, ← Real.exp_add, Real.exp_le_exp, power, power, pow_succ]
  calc
    A ^ C + A ^ C = A ^ C * 2 := by ring
    _ ≤ A ^ C * A := mul_le_mul_of_nonneg_left hA (by positivity)

private theorem height_mono {x R S : ℝ} (h : RationalEntryHeightAtMost x R) (hRS : R ≤ S) :
    RationalEntryHeightAtMost x S := by
  obtain ⟨q, hq, hR⟩ := h
  exact ⟨q, hq, hR.trans hRS⟩

private theorem height_zero {R : ℝ} (hR : 1 ≤ R) : RationalEntryHeightAtMost 0 R :=
  ⟨0, by simp, by simpa [rationalHeight] using hR⟩

private theorem subspace_has_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (B : Module.Basis (Fin d) ℝ V) (W : Submodule ℝ V) {A : ℝ} {C : ℕ}
    (hW : ControlledSubspace A C (W.map B.equivFun.toLinearMap)) :
    ∃ m : ℕ, ∃ Y : Module.Basis (Fin m) ℝ W, ControlledCount A C m ∧
      ∀ j i, RationalEntryHeightAtMost (B.repr (Y j : V) i) (Q A C) := by
  obtain ⟨m, T, _, hm, hT, hi, hspan⟩ := hW
  let E := Submodule.equivMapOfInjective B.equivFun.toLinearMap B.equivFun.injective W
  let Y := ((Module.Basis.span hi).map (LinearEquiv.ofEq _ _ hspan)).map E.symm
  refine ⟨m, Y, hm, fun j i => ⟨T i j, ?_, hT i j⟩⟩
  change (T i j : ℝ) = ((E (Y j) : W.map B.equivFun.toLinearMap) : Fin d → ℝ) i
  simp [Y, Module.Basis.span_apply]

private theorem controlledSubspace_of_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d m : ℕ} (B : Module.Basis (Fin d) ℝ V) {W : Submodule ℝ V}
    (Y : Module.Basis (Fin m) ℝ W) {A : ℝ} {C : ℕ}
    (hd : ControlledCount A C d) (hm : ControlledCount A C m)
    (hY : ∀ j i, RationalEntryHeightAtMost (B.repr (Y j : V) i) (Q A C)) :
    ControlledSubspace A C (W.map B.equivFun.toLinearMap) := by
  classical
  choose q hq hheight using hY
  let E := Submodule.equivMapOfInjective B.equivFun.toLinearMap B.equivFun.injective W
  let Z := Y.map E
  have he : (fun j i => (q j i : ℝ)) = fun j => (Z j : Fin d → ℝ) := by
    funext j i
    exact hq j i
  refine ⟨m, fun i j => q j i, hd, hm, fun i j => hheight j i, ?_, ?_⟩
  · change LinearIndependent ℝ (fun j i => (q j i : ℝ))
    rw [he]
    exact Z.linearIndependent.map' (W.map B.equivFun.toLinearMap).subtype
      (Submodule.ker_subtype (W.map B.equivFun.toLinearMap))
  · change Submodule.span ℝ (Set.range (fun j i => (q j i : ℝ))) = _
    rw [he]
    change Submodule.span ℝ (Set.range ((W.map B.equivFun.toLinearMap).subtype ∘ Z)) = _
    rw [Set.range_comp, ← Submodule.map_span, Z.span_eq, Submodule.map_top,
      Submodule.range_subtype]

private def productFiltration {r : ℕ} {D : DegreeSet r}
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    (L : Filtration G D) (K : Filtration H D) : Filtration (productGroup G H) D where
  layer α := (L.layer α).prod (K.layer α)
  layer_zero := by rw [L.layer_zero, K.layer_zero]; exact Submodule.prod_top
  decreasing := fun _ _ h _ hx => ⟨L.decreasing h hx.1, K.decreasing h hx.2⟩
  trivial := by
    intro α h
    rw [L.trivial α h, K.trivial α h]
    exact Submodule.prod_bot
  bracket_mem := by
    intro α β X Y hx hy
    change ⁅X, Y⁆ ∈ (L.layer (α+β)).prod (K.layer (α+β))
    rw [bracket_product]
    exact ⟨L.bracket_mem hx.1 hy.1, K.bracket_mem hx.2 hy.2⟩

private def productTrajectory {r : ℕ} {D : DegreeSet r}
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {L : Filtration G D} {K : Filtration H D} (p : Trajectory L) (q : Trajectory K) :
    Trajectory (productFiltration L K) :=
  ⟨fun α => (p.coefficient α, q.coefficient α), fun α => ⟨p.mem_layer α, q.mem_layer α⟩⟩

private theorem productTrajectory_eval {r : ℕ} {D : DegreeSet r}
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {L : Filtration G D} {K : Filtration H D} (p : Trajectory L) (q : Trajectory K)
    (x : Fin r → ℝ) : (productTrajectory p q).eval x = (p.eval x, q.eval x) := by
  simp only [Trajectory.eval, exp_product, Trajectory.logPolynomial, productTrajectory]
  congr 1 <;> congr 1
  · exact map_sum (LinearMap.fst ℝ G.Algebra H.Algebra) _ _
  · exact map_sum (LinearMap.snd ℝ G.Algebra H.Algebra) _ _

private def leftProjection {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : Submodule ℝ V) (T : Submodule ℝ W) :
    S.prod T →ₗ[ℝ] S where
  toFun z := ⟨z.val.1, z.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rightProjection {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : Submodule ℝ V) (T : Submodule ℝ W) :
    S.prod T →ₗ[ℝ] T where
  toFun z := ⟨z.val.2, z.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def layerBasis {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ V} {T : Submodule ℝ W} {m n : ℕ}
    (Y : Module.Basis (Fin m) ℝ S) (Z : Module.Basis (Fin n) ℝ T) :
    Module.Basis (Fin (m+n)) ℝ (S.prod T) :=
  (((Y.prod Z).map (Submodule.prodEquiv S T).symm)).reindex finSumFinEquiv

private theorem layerBasis_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ V} {T : Submodule ℝ W} {m n : ℕ}
    (Y : Module.Basis (Fin m) ℝ S) (Z : Module.Basis (Fin n) ℝ T) (j : Fin m ⊕ Fin n) :
    ((layerBasis Y Z (finSumFinEquiv j) : S.prod T) : V × W) =
      Sum.elim (fun i => (((Y i : S) : V), 0)) (fun i => (0, ((Z i : T) : W))) j := by
  cases j <;> simp [layerBasis, Module.Basis.prod_apply]
private theorem controlledObservable_product {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    {G₁ : NilpotentLieGroup.{u,v}} {G₂ : NilpotentLieGroup.{a,b}}
    {G : NilpotentLieGroup.{max u a,max v b}} {k₁ k₂ k d₁ d₂ d : ℕ}
    {M₁ : FilteredNilmanifold G₁ k₁} {M₂ : FilteredNilmanifold G₂ k₂}
    {M : FilteredNilmanifold G k}
    {B₁ : AdaptedIntegralBasis M₁ d₁} {B₂ : AdaptedIntegralBasis M₂ d₂}
    (B : AdaptedIntegralBasis M d) (π₁ : M.Quotient → M₁.Quotient)
    (π₂ : M.Quotient → M₂.Quotient)
    (hπ : ∀ x y, B₁.quotientDistance (π₁ x) (π₁ y) ≤ B.quotientDistance x y ∧
      B₂.quotientDistance (π₂ x) (π₂ y) ≤ B.quotientDistance x y)
    {F₁ : M₁.Quotient → ℂ} {F₂ : M₂.Quotient → ℂ}
    (h₁ : ControlledObservable B₁ A C F₁) (h₂ : ControlledObservable B₂ A C F₂) :
    ControlledObservable B A (C + 1) (fun x => F₁ (π₁ x) * F₂ (π₂ x)) := by
  obtain ⟨s₁, l₁, hs₁, hl₁, hq₁, hsup₁, hlip₁⟩ := h₁
  obtain ⟨s₂, l₂, hs₂, hl₂, hq₂, hsup₂, hlip₂⟩ := h₂
  refine ⟨s₁ * s₂, s₁ * l₂ + l₁ * s₂, mul_nonneg hs₁ hs₂,
    add_nonneg (mul_nonneg hs₁ hl₂) (mul_nonneg hl₁ hs₂), ?_, ?_, ?_⟩
  · calc
      s₁ * s₂ + (s₁ * l₂ + l₁ * s₂) ≤ (s₁ + l₁) * (s₂ + l₂) := by
        nlinarith only [mul_nonneg hl₁ hl₂]
      _ ≤ Q A C ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hq₁ hq₂ (add_nonneg hs₂ hl₂) (Real.exp_pos _).le
      _ ≤ Q A (C + 1) := Q_succ hA
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hsup₁ _) (hsup₂ _) (norm_nonneg _) hs₁
  · intro x y
    let a₁ := F₁ (π₁ x)
    let a₂ := F₁ (π₁ y)
    let b₁ := F₂ (π₂ x)
    let b₂ := F₂ (π₂ y)
    change ‖a₁ * b₁ - a₂ * b₂‖ ≤ _
    have ha : ‖a₁ - a₂‖ ≤ l₁ * B.quotientDistance x y :=
      (hlip₁ (π₁ x) (π₁ y)).trans (mul_le_mul_of_nonneg_left (hπ x y).1 hl₁)
    have hb : ‖b₁ - b₂‖ ≤ l₂ * B.quotientDistance x y :=
      (hlip₂ (π₂ x) (π₂ y)).trans (mul_le_mul_of_nonneg_left (hπ x y).2 hl₂)
    have hdist := quotientDistance_nonneg B x y
    rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ s₁ * (l₂ * B.quotientDistance x y) + (l₁ * B.quotientDistance x y) * s₂ :=
        add_le_add (mul_le_mul (hsup₁ _) hb (norm_nonneg _) hs₁)
          (mul_le_mul ha (hsup₂ _) (norm_nonneg _) (mul_nonneg hl₁ hdist))
      _ = _ := by ring


private theorem productBasis_repr
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {k l d e : ℕ} {M : FilteredNilmanifold G k} {N : FilteredNilmanifold H l}
    (B : AdaptedIntegralBasis M d) (D : AdaptedIntegralBasis N e)
    (X : (productGroup G H).Algebra) (i : Fin d ⊕ Fin e) :
    (productBasis G H B D).basis.repr X ((BasisShuffle.order (productShuffle G H B D)).symm i) =
      Sum.elim (B.basis.repr X.1) (D.basis.repr X.2) i := by
  cases i with
  | inl i => exact combinedBasis_repr_left G H B D (productShuffle G H B D) X i
  | inr i => exact combinedBasis_repr_right G H B D (productShuffle G H B D) X i

private theorem layerBasis_height
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {k l d e m n : ℕ} {M : FilteredNilmanifold G k} {N : FilteredNilmanifold H l}
    (B : AdaptedIntegralBasis M d) (D : AdaptedIntegralBasis N e)
    {S : Submodule ℝ G.Algebra} {T : Submodule ℝ H.Algebra}
    (Y : Module.Basis (Fin m) ℝ S) (Z : Module.Basis (Fin n) ℝ T)
    {R : ℝ} (hR : 1 ≤ R)
    (hY : ∀ j i, RationalEntryHeightAtMost (B.basis.repr (Y j : G.Algebra) i) R)
    (hZ : ∀ j i, RationalEntryHeightAtMost (D.basis.repr (Z j : H.Algebra) i) R) :
    ∀ j i, RationalEntryHeightAtMost
      ((productBasis G H B D).basis.repr
        (layerBasis Y Z j).val i) R := by
  intro j i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  obtain ⟨i, rfl⟩ := (BasisShuffle.order (productShuffle G H B D)).symm.surjective i
  erw [productBasis_repr B D, layerBasis_apply Y Z]
  cases j <;> cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, map_zero,
    Finsupp.zero_apply]
  · exact hY _ _
  · exact height_zero hR
  · exact height_zero hR
  · exact hZ _ _

private def productFrequency
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {S : Submodule ℝ G.Algebra} {T : Submodule ℝ H.Algebra}
    (η : S →ₗ[ℝ] ℝ) (ξ : T →ₗ[ℝ] ℝ) : S.prod T →ₗ[ℝ] ℝ :=
  η.comp (leftProjection S T) + ξ.comp (rightProjection S T)

private theorem productFrequency_apply
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {S : Submodule ℝ G.Algebra} {T : Submodule ℝ H.Algebra}
    (η : S →ₗ[ℝ] ℝ) (ξ : T →ₗ[ℝ] ℝ) (Z : S.prod T) :
    productFrequency (G := G) (H := H) η ξ Z =
      η ⟨Z.val.1, Z.property.1⟩ + ξ ⟨Z.val.2, Z.property.2⟩ := rfl

private theorem productFrequency_height
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{a,b}}
    {S : Submodule ℝ G.Algebra} {T : Submodule ℝ H.Algebra} {m n : ℕ}
    (η : S →ₗ[ℝ] ℝ) (ξ : T →ₗ[ℝ] ℝ)
    (Y : Module.Basis (Fin m) ℝ S) (Z : Module.Basis (Fin n) ℝ T) {R : ℝ}
    (hY : ∀ j, RationalEntryHeightAtMost (η (Y j)) R)
    (hZ : ∀ j, RationalEntryHeightAtMost (ξ (Z j)) R) :
    ∀ j, RationalEntryHeightAtMost (productFrequency (G := G) (H := H) η ξ (layerBasis Y Z j)) R := by
  intro j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have hv := layerBasis_apply Y Z j
  rw [productFrequency_apply]
  cases j with
  | inl i =>
    have h₁ : leftProjection S T (layerBasis Y Z (finSumFinEquiv (.inl i))) = Y i :=
      Subtype.ext (congrArg Prod.fst hv)
    have h₂ : rightProjection S T (layerBasis Y Z (finSumFinEquiv (.inl i))) = 0 :=
      Subtype.ext (congrArg Prod.snd hv)
    change RationalEntryHeightAtMost (η (leftProjection S T _) + ξ (rightProjection S T _)) R
    rw [h₁, h₂, map_zero, add_zero]
    exact hY i
  | inr i =>
    have h₁ : leftProjection S T (layerBasis Y Z (finSumFinEquiv (.inr i))) = 0 :=
      Subtype.ext (congrArg Prod.fst hv)
    have h₂ : rightProjection S T (layerBasis Y Z (finSumFinEquiv (.inr i))) = Z i :=
      Subtype.ext (congrArg Prod.snd hv)
    change RationalEntryHeightAtMost (η (leftProjection S T _) + ξ (rightProjection S T _)) R
    rw [h₁, h₂, map_zero, zero_add]
    exact hZ i

set_option maxHeartbeats 800000 in
theorem shiftTestProduct : shiftTestProductStatement.{u,v,a,b} := by
  intro t C
  refine ⟨C+1, ?_⟩
  intro A hA φ ψ hφ hψ
  let G := φ.group
  let H := ψ.group
  let P := productGroup G H
  let M := productManifold G H φ.manifold ψ.manifold
  let B := productBasis G H φ.basis ψ.basis
  let S := productShuffle G H φ.basis ψ.basis
  let e := QuotientGroup.prodEquiv φ.manifold.lattice ψ.manifold.lattice
  let π₁ (x : M.Quotient) := (e x).1
  let π₂ (x : M.Quotient) := (e x).2
  have hπ₁ (x : P.G) : π₁ (QuotientGroup.mk x) = QuotientGroup.mk x.1 := rfl
  have hπ₂ (x : P.G) : π₂ (QuotientGroup.mk x) = QuotientGroup.mk x.2 := rfl
  have hdist (x y : M.Quotient) :
      φ.basis.quotientDistance (π₁ x) (π₁ y) ≤ B.quotientDistance x y ∧
      ψ.basis.quotientDistance (π₂ x) (π₂ y) ≤ B.quotientDistance x y :=
    ⟨quotientDistance_le_of_chart B φ.basis (MonoidHom.fst _ _) π₁ hπ₁
      (fun z => (orderedChart_product_norm G H φ.basis ψ.basis z).1) x y,
    quotientDistance_le_of_chart B ψ.basis (MonoidHom.snd _ _) π₂ hπ₂
      (fun z => (orderedChart_product_norm G H φ.basis ψ.basis z).2) x y⟩
  let L := productFiltration φ.filtration ψ.filtration
  let F : M.Quotient → ℂ := fun x => φ.test.observable (π₁ x) * ψ.test.observable (π₂ x)
  let η : L.layer (shiftDegree t) →ₗ[ℝ] ℝ :=
    productFrequency (G := G) (H := H) φ.frequency ψ.frequency
  let ω : ShiftTest.{max u a,max v b} t :=
    ⟨P, _, M, _, B, L, ⟨productTrajectory φ.test.trajectory ψ.test.trajectory, F⟩, η⟩
  have hQ := (InvSize.boundsMonotone A C (C+1) hA (Nat.le_succ _)).2
  obtain ⟨⟨⟨hd, hb, hL⟩, ho⟩, hv, m, Y, hm, hY, hη⟩ := hφ
  obtain ⟨⟨⟨he, hc, hK⟩, hp⟩, hw, n, Z, hn, hZ, hξ⟩ := hψ
  have hdim := count_add hA hd he
  refine ⟨ω, ⟨⟨⟨hdim, ?_, ?_⟩, controlledObservable_product hA B π₁ π₂ hdist ho hp⟩,
    ?_, ?_⟩, ?_, ?_⟩
  · intro i j k
    exact height_mono (product_height G H φ.basis ψ.basis (Q A C) (one_le_Q hA C) hb hc i j k) hQ
  · intro α hα
    obtain ⟨m', Y', hm', hY'⟩ := subspace_has_basis φ.basis.basis _ (hL α hα)
    obtain ⟨n', Z', hn', hZ'⟩ := subspace_has_basis ψ.basis.basis _ (hK α hα)
    exact controlledSubspace_of_basis B.basis (layerBasis Y' Z') hdim (count_add hA hm' hn')
      (fun j i => height_mono (layerBasis_height φ.basis ψ.basis Y' Z'
        (one_le_Q hA C) hY' hZ' j i) hQ)
  · change InvPolySpec.HasVerticalFrequency M η F
    refine ⟨?_, ?_, ?_⟩
    · intro X U
      change ⁅(X : P.Algebra), U⁆ = 0
      rw [bracket_product]
      exact Prod.ext (hv.1 ⟨X.val.1, X.property.1⟩ U.1) (hw.1 ⟨X.val.2, X.property.2⟩ U.2)
    · intro X hX
      rw [exp_product] at hX
      obtain ⟨i, hi⟩ := hv.2.1 ⟨X.val.1, X.property.1⟩ hX.1
      obtain ⟨j, hj⟩ := hw.2.1 ⟨X.val.2, X.property.2⟩ hX.2
      refine ⟨i+j, ?_⟩
      change φ.frequency ⟨X.val.1, X.property.1⟩ + ψ.frequency ⟨X.val.2, X.property.2⟩ = _
      exact (congrArg₂ (· + ·) hi hj).trans (Int.cast_add i j).symm
    · intro X x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      change F (QuotientGroup.mk (P.exp (X : P.Algebra) * x)) = _
      rw [exp_product]
      change φ.test.observable (G.exp X.val.1 • QuotientGroup.mk x.1) *
        ψ.test.observable (H.exp X.val.2 • QuotientGroup.mk x.2) = _
      rw [hv.2.2 ⟨X.val.1, X.property.1⟩, hw.2.2 ⟨X.val.2, X.property.2⟩]
      change _ = additivePhase (φ.frequency ⟨X.val.1, X.property.1⟩ +
        ψ.frequency ⟨X.val.2, X.property.2⟩) *
        (φ.test.observable (QuotientGroup.mk x.1) * ψ.test.observable (QuotientGroup.mk x.2))
      rw [phase_add]
      ring
  · exact ⟨m+n, layerBasis Y Z, count_add hA hm hn,
      fun j i => height_mono (layerBasis_height φ.basis ψ.basis Y Z
        (one_le_Q hA C) hY hZ j i) hQ,
      fun j => height_mono (productFrequency_height φ.frequency ψ.frequency Y Z hη hξ j) hQ⟩
  · refine ⟨rfl, MulEquiv.refl _, LinearEquiv.refl ℝ _, (BasisShuffle.order S), π₁, π₂,
      continuous_id, continuous_id, exp_product G H, fun _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, (BasisShuffle.left S), (BasisShuffle.right S),
      ?_, hπ₁, hπ₂, hdist, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro i
      change ((φ.basis.basis.prod ψ.basis.basis).reindex (BasisShuffle.order S).symm) i = _
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.prod_apply]
      cases (BasisShuffle.order S) i <;> rfl
    · intro X Y Z h
      have h₁ : leftProjection _ _ X = Y := Subtype.ext (congrArg Prod.fst h)
      have h₂ : rightProjection _ _ X = Z := Subtype.ext (congrArg Prod.snd h)
      change φ.frequency (leftProjection _ _ X) + ψ.frequency (rightProjection _ _ X) = _
      exact congrArg₂ (· + ·) (congrArg φ.frequency h₁) (congrArg ψ.frequency h₂)
  · intro h n
    change F (QuotientGroup.mk ((productTrajectory φ.test.trajectory ψ.test.trajectory).eval
      ![(h : ℝ), (n : ℝ)])) = _
    exact congrArg (fun z : P.G => F (QuotientGroup.mk z))
      (productTrajectory_eval φ.test.trajectory ψ.test.trajectory _)

private theorem circle_bracket (S : StandardCircle 1) (X Y : realLine.Algebra) :
    ⁅X, Y⁆ = 0 := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration realLine 1 S.manifold.toFilteredLieGroup
  have hX : X ∈ L.layer 1 := by rw [L.layer_one]; exact LieSubalgebra.mem_top _
  have hY : Y ∈ L.layer 1 := by rw [L.layer_one]; exact LieSubalgebra.mem_top _
  have h := L.bracket_mem 1 1 hX hY
  rw [L.trivial 2 (by decide)] at h
  exact (LieSubalgebra.mem_bot _).mp h

private def baseIndex : Fin 2 → ℕ := ![0, 1]

private def circleFiltration {t : ℕ} (ht : 1 ≤ t) (S : StandardCircle 1) :
    Filtration realLine (tupleDegreeSet (shiftDegree t)) where
  layer α := if α ≤ baseIndex then ⊤ else ⊥
  layer_zero := ite_eq_left (fun _ => Nat.zero_le _)
  decreasing := by
    intro α β hab
    change (if β ≤ baseIndex then ⊤ else ⊥ : Submodule ℝ realLine.Algebra) ≤
      (if α ≤ baseIndex then ⊤ else ⊥)
    by_cases h : β ≤ baseIndex
    · rw [ite_eq_left h, ite_eq_left (hab.trans h)]
    · rw [ite_eq_right h]
      exact bot_le
  trivial := by
    intro α h
    refine ite_eq_right (fun hα => h (hα.trans ?_))
    intro i
    fin_cases i <;> simp [baseIndex, shiftDegree, ht]
  bracket_mem := by
    intro α β X Y hX hY
    rw [circle_bracket S]
    exact Submodule.zero_mem _

private def circleTrajectory {t : ℕ} (ht : 1 ≤ t) (S : StandardCircle 1)
    (s : ℝ) : Trajectory (circleFiltration ht S) where
  coefficient α := if α.val = baseIndex then s else 0
  mem_layer := by
    intro α
    by_cases h : α.val = baseIndex
    · simp only [circleFiltration, h, ite_eq_left le_rfl, Submodule.mem_top]
    · simp [h]

private theorem circleTrajectory_eval {t : ℕ} (ht : 1 ≤ t) (S : StandardCircle 1)
    (s : ℝ) (x : Fin 2 → ℝ) :
    (circleTrajectory ht S s).eval x = s * x 1 := by
  classical
  let β : InvPolySpec.MultiIndex 2 (tupleDegreeSet (shiftDegree t)).bound :=
    ⟨baseIndex, by simp [tupleDegreeSet, InvPolySpec.totalDegree, Fin.sum_univ_two,
      baseIndex, shiftDegree]⟩
  rw [Trajectory.eval, exp_realLine, Trajectory.logPolynomial,
    Finset.sum_eq_single β]
  · simp [circleTrajectory, β, InvPolySpec.monomial, Fin.prod_univ_two, baseIndex]
    change x 1 * s = s * x 1
    exact mul_comm _ _
  · intro α _ hα
    have h : α.val ≠ baseIndex := fun he => hα (Subtype.ext he)
    simp [circleTrajectory, h]
  · simp

private theorem coordinateSpace_top {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C 1) : ControlledSubspace A C (⊤ : Submodule ℝ (Fin 1 → ℝ)) := by
  have h : (fun (_ : Fin 1) (_ : Fin 1) => ((1 : ℚ) : ℝ)) = Pi.basisFun ℝ (Fin 1) := by
    funext i j
    simp [Pi.basisFun_apply, Subsingleton.elim i j]
  refine ⟨1, fun _ _ => 1, hd, hd, ?_, ?_, ?_⟩
  · intro i j
    simpa [InvSizeSpec.rationalHeight] using one_le_Q hA C
  · rw [h]
    exact (Pi.basisFun ℝ (Fin 1)).linearIndependent
  · rw [h]
    exact (Pi.basisFun ℝ (Fin 1)).span_eq

set_option maxHeartbeats 600000 in
theorem linearPhaseShiftTest : linearPhaseShiftTestStatement := by
  obtain ⟨S, hS⟩ := CircleModel.circle 1 le_rfl
  refine ⟨3, S, ?_⟩
  intro t ht s
  let L := circleFiltration ht S
  let p := circleTrajectory ht S s
  let F := liftPeriodic S additivePhase phase_periodic
  let φ : ShiftTest.{0,0} t := ⟨realLine, 1, S.manifold, 1, S.basis, L, ⟨p, F⟩, 0⟩
  have htop : L.layer (shiftDegree t) = ⊥ := by
    change (if shiftDegree t ≤ baseIndex then ⊤ else ⊥ : Submodule ℝ realLine.Algebra) = ⊥
    apply ite_eq_right
    intro h
    have h₀ := h (0 : Fin 2)
    simp [shiftDegree, baseIndex] at h₀
  have hz (Z : L.layer (shiftDegree t)) : (Z : realLine.Algebra) = 0 := by
    exact (Submodule.mem_bot ℝ).mp (htop.le Z.property)
  have hev (h n : ℤ) : φ.eval h n = additivePhase (s * (n : ℝ)) := by
    change F (QuotientGroup.mk (p.eval ![(h : ℝ), (n : ℝ)])) = _
    rw [circleTrajectory_eval]
    rfl
  refine ⟨φ, rfl, rfl, ?_, hev, ?_, HEq.rfl, HEq.rfl⟩
  · intro A hA
    have hA' : 0 ≤ A := by linarith
    have hd : ControlledCount A 3 1 := by
      simpa [ControlledCount, power] using (one_le_pow₀ (by linarith : 1 ≤ A) (n := 3))
    have hzero : ControlledCount A 3 0 := by
      simpa [ControlledCount, power] using pow_nonneg hA' 3
    have hsum : 1 + 2 * Real.pi ≤ Q A 3 := by
      have h₁ : (2 : ℝ)^3 ≤ A^3 := pow_le_pow_left₀ (by norm_num) hA _
      have h₂ := Real.add_one_le_exp (A^3)
      change _ ≤ Real.exp (A ^ 3)
      norm_num at h₁
      linarith [Real.pi_lt_four]
    refine ⟨⟨⟨hd, (fun i j k => height_mono (hS i j k) (one_le_Q hA 3)), ?_⟩, ?_⟩,
      ?_, ?_⟩
    · intro α _
      change ControlledSubspace A 3 ((L.layer α).map S.basis.basis.equivFun.toLinearMap)
      change ControlledSubspace A 3 ((if α ≤ baseIndex then ⊤ else ⊥ :
        Submodule ℝ realLine.Algebra).map S.basis.basis.equivFun.toLinearMap)
      split
      · rw [Submodule.map_top, LinearMap.range_eq_top.mpr S.basis.basis.equivFun.surjective]
        exact coordinateSpace_top hA hd
      · rw [Submodule.map_bot]
        exact ⟨0, fun _ j => Fin.elim0 j, hd, hzero, fun _ j => Fin.elim0 j,
          linearIndependent_empty_type, by simp⟩
    · refine ⟨1, 2*Real.pi, by norm_num, by positivity, hsum, ?_,
        circle_lift_bound S additivePhase phase_periodic (2 * Real.pi) (by positivity) phase_bound⟩
      intro x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact (phase_norm x).le
    · change InvPolySpec.HasVerticalFrequency S.manifold (0 : L.layer (shiftDegree t) →ₗ[ℝ] ℝ) F
      refine ⟨fun Z X => by rw [hz, zero_lie], fun Z _ => ⟨0, by simp⟩, ?_⟩
      intro Z x
      rw [hz, exp_realLine]
      change F ((1 : realLine.G) • x) = additivePhase (0 : ℝ) * F x
      simp [additivePhase]
    · have : Subsingleton (L.layer (shiftDegree t)) := by rw [htop]; infer_instance
      exact ⟨0, Module.Basis.empty _, hzero, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j⟩
  · intro h₁ h₂ h₃ h₄ n x
    simp only [hev]
    change _ * (starRingEnd ℂ) _ = _
    rw [Complex.mul_conj', norm_mul]
    simp [phase_norm]

end

end LocalUniformity.RealizeShiftProducts

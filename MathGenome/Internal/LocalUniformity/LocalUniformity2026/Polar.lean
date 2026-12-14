import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Polar
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarScalarReduction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolarControlledQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolarTaggedLayers
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolarScalarReduction
open scoped BigOperators

namespace LocalUniformity.Polar

open PolarSpec InvPolySpec InvMultidegreeDataSpec InvSizeSpec GradedSpec InvPolarizeSpec
open InvPolarizeGridsSpec PolarControlledQuotientSpec PolarScalarReductionSpec

noncomputable section

universe u v

open private count_weaken one_le_Q restrictedRawBracket restrictedRawBracket_coe rational_zero
  vanishes_of_filtration from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private filtration_mono componentBases_mono controlledObservable_mono
  controlledVectorObservable_mono gridBasisBounds_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarize
open private gridBasis_eq_packed from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeGrids
open private ProductLayer gridOrdinaryLayer_bracket gridOrdinaryLayer_trivial productLayer_antitone
  productLayer_one productLayer_trivial productLayer_bracket productIndex productCoordinates_apply
  rationalErrorBases errorGenerator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolarTaggedLayers
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private phase_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit

private theorem commonDegreeIn_mono {I : Type*} {t k r C D : ℕ} {A : ℝ}
    {f : I → (Fin r → ℝ) → ℂ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hf : CommonDegreeIn t k A C f) : CommonDegreeIn t k A D f := by
  obtain ⟨P, d, Y, B, L, p, F, hL, hobs, hEq⟩ := hf
  exact ⟨P, d, Y, B, L, p, F, filtration_mono B L hA hCD hL,
    fun j => controlledObservable_mono (q_le_q hA hCD) (hobs j), hEq⟩

private theorem commonDegree_of_fixedIndex {I : Type*} {t k r C : ℕ} {A : ℝ}
    {f : I → (Fin r → ℝ) → ℂ} (hf : CommonDegreeIn t k A C f) :
    CommonDegree t A C f := by
  obtain ⟨P, d, Y, B, L, p, F, hL, hobs, hEq⟩ := hf
  exact ⟨P, k, d, Y, B, L, p, F, hL, hobs, hEq⟩

private theorem expansion_mono {N : NilpotentLieGroup.{u,v}} {t k r n C c D E : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
    {P : PolarizedTests φ η A C} (hA : 2 ≤ A) (hDE : D ≤ E)
    (h : Expansion P r n c D) : Expansion P r n c E := by
  intro f F hf hF hv ht
  obtain ⟨hcount, residual, ⟨G, k', d, Y, B, L', p, Obs, hL', hObs, hVals⟩, hEq⟩ :=
    h f F hf hF hv ht
  exact ⟨hcount.trans (q_le_q hA hDE), residual,
    ⟨G, k', d, Y, B, L', p, Obs, filtration_mono B L' hA hDE hL',
      fun j => controlledObservable_mono (q_le_q hA hDE) (hObs j), hVals⟩, hEq⟩

private theorem conjugate_involutive (z : ℂ) : conjugate (conjugate z) = z := by
  simp [conjugate]

private theorem withConj_neg (b : Bool) (z : ℂ) :
    withConj (!b) z = conjugate (withConj b z) := by
  cases b <;> simp [withConj, conjugate_involutive]

private theorem eval_conjugated {N : NilpotentLieGroup.{u,v}} {t k r : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (f : Factor t r) (j : Fin (P.coordCount f.kind)) (x : Fin r → ℝ) :
    P.eval f.conjugated j x = conjugate (P.eval f j x) := by
  obtain ⟨kind, b, F⟩ := f
  cases kind <;> exact withConj_neg b _

private theorem tensor_conjugated {t r : ℕ} (f : Factor t r) :
    f.conjugated.tensor = -f.tensor := by
  obtain ⟨kind, b, F⟩ := f
  cases kind <;> cases b <;> simp [Factor.tensor, Factor.conjugated, Factor.sign, Factor.slopes]

private theorem phase_sum {I : Type*} [Fintype I] (u : I → ℝ) :
    (∏ i, additivePhase (u i)) = additivePhase (∑ i, u i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [additivePhase]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, phase_add, ih]

private theorem phase_conjugate (a : ℝ) :
    conjugate (additivePhase a) = additivePhase (-a) := by
  unfold conjugate additivePhase
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem prod_withConj_invariant {I : Type*} [Fintype I]
    (b : I → Bool) (u : I → ℝ) (f g : I → ℂ)
    (h : ∀ i, g i = additivePhase (u i) * f i)
    (hzero : (∑ i, if b i then -(u i) else u i) = 0) :
    (∏ i, withConj (b i) (g i)) = ∏ i, withConj (b i) (f i) := by
  classical
  have hsign (i : I) : withConj (b i) (g i) =
      additivePhase (if b i then -(u i) else u i) * withConj (b i) (f i) := by
    rw [h]
    cases b i with
    | false => rfl
    | true =>
      change conjugate (additivePhase (u i) * f i) =
        additivePhase (-(u i)) * conjugate (f i)
      have hm (a b : ℂ) : conjugate (a * b) = conjugate a * conjugate b := by
        simp [conjugate]
      rw [hm, phase_conjugate]
  simp_rw [hsign, Finset.prod_mul_distrib, phase_sum, hzero]
  simp [additivePhase]

private theorem norm_withConj_vector {m : ℕ} (b : Bool) (z : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (fun j => withConj b (z j)) : EuclideanSpace ℂ (Fin m))‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> simp [withConj, conjugate]

private theorem unit_coords {N : NilpotentLieGroup.{u,v}} {t k r : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (f : Factor t r) (hf : f.kind ≠ .scalar) (x : Fin r → ℝ) :
    ‖(WithLp.toLp 2 (fun j => P.eval f j x) : EuclideanSpace ℂ (Fin (P.coordCount f.kind)))‖ = 1 := by
  obtain ⟨kind, b, F⟩ := f
  cases kind with
  | scalar => exact (hf rfl).elim
  | polarized =>
    exact (norm_withConj_vector b _).trans (P.unit_χ _)
  | rescaled =>
    exact (norm_withConj_vector b _).trans (P.unit_χ₀ _)

private theorem coordCount_bound {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (kind : Kind) (h : kind ≠ .scalar) :
    (P.coordCount kind : ℝ) ≤ Q A C := by
  cases kind with
  | scalar => exact (h rfl).elim
  | polarized => exact P.controlled_χ.1
  | rescaled => exact P.controlled_χ₀.1

/-- Append the conjugate unit factors before applying cancellation. -/
private theorem expansion_of_cancellation (r n C : ℕ) :
    ∃ J : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C) {slopeBound outputBound : ℕ},
      2 ≤ A → CancellationIn P (t + 1) r (n + 1) slopeBound outputBound →
      Expansion P r n slopeBound (max J outputBound) := by
  classical
  obtain ⟨J, hJ⟩ := InvUnit.repeatedInsertion.{0} n C
  refine ⟨J, ?_⟩
  intro N t k L M φ η A P slopeBound outputBound hA hCancel f F hf hF hv hEq
  let G : Fin (n + 1) → Factor t r := Fin.cons f (fun i => (F i).conjugated)
  have hG : ∀ i, (G i).Bounded A slopeBound := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf
    · exact hF i
  have hT : productTensor G = 0 := by
    unfold productTensor
    rw [Fin.sum_univ_succ]
    change f.tensor + ∑ i, (F i).conjugated.tensor = 0
    simp only [tensor_conjugated, Finset.sum_neg_distrib]
    change f.tensor + (-productTensor F) = 0
    rw [hEq, add_neg_cancel]
  obtain ⟨P', d', Y, B, L', p, Obs, hL', hObs, hObsEval⟩ := hCancel G hG hT
  let D (ja : Fin (P.coordCount f.kind) × (∀ i, Fin (P.coordCount (F i).kind))) (x : Fin r → ℝ) :=
    P.eval f ja.1 x * ∏ i, conjugate (P.eval (F i) (ja.2 i) x)
  let coord (ja : Fin (P.coordCount f.kind) × (∀ i, Fin (P.coordCount (F i).kind))) :
      ∀ i, Fin (P.coordCount (G i).kind) :=
    Fin.cons ja.1 ja.2
  have hD : CommonDegreeIn t (t + 1) A outputBound D := by
    refine ⟨P', d', Y, B, L', p, Obs ∘ coord, hL', fun ja => hObs _, ?_⟩
    intro ja x
    rw [Function.comp_apply, ← hObsEval]
    change D ja x = ∏ i, P.eval (G i) (coord ja i) x
    rw [Fin.prod_univ_succ]
    change D ja x = P.eval f ja.1 x * ∏ i, P.eval (F i).conjugated (ja.2 i) x
    simp only [eval_conjugated, D]
  let Θ (i : Fin n) (x : Fin r → ℝ) : EuclideanSpace ℂ (Fin (P.coordCount (F i).kind)) :=
    WithLp.toLp 2 (fun j => P.eval (F i) j x)
  have hinsert (j : Fin (P.coordCount f.kind)) :=
    hJ A hA (Fin r → ℝ) (fun i => P.coordCount (F i).kind) (P.eval f j) Θ
      (fun i => coordCount_bound P (F i).kind (hv i)) (fun i => unit_coords P (F i) (hv i))
  have hcount :=
    (hJ A hA (Fin r → ℝ) (fun i => P.coordCount (F i).kind) 0 Θ
      (fun i => coordCount_bound P (F i).kind (hv i)) (fun i => unit_coords P (F i) (hv i))).1
  have hQ := (InvSize.boundsMonotone A J (max J outputBound) hA (le_max_left _ _)).2
  refine ⟨hcount.trans hQ, D, commonDegree_of_fixedIndex (commonDegreeIn_mono hA (le_max_right _ _) hD), ?_⟩
  intro j x
  rw [(hinsert j).2 x]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

section VectorFactors

variable {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

private def vectorCoordinate (P : PolarizedTests φ η A C) (f : Factor t r) :
    Fin (P.coordCount f.kind) → P.grid.space.Quotient → ℂ :=
  match f with
  | ⟨.scalar, _, _⟩ => fun _ _ => 0
  | ⟨.polarized, _, _⟩ => fun j y => P.χ y j
  | ⟨.rescaled, _, _⟩ => fun j y => P.χ₀ y j

private theorem vectorCoordinate_eval (P : PolarizedTests φ η A C) (f : Factor t r)
    (hf : f.kind ≠ .scalar) (j : Fin (P.coordCount f.kind)) (x : Fin r → ℝ) :
    P.eval f j x = withConj f.conj
      (vectorCoordinate P f j (QuotientGroup.mk (P.trajectory.eval (f.taggedInput x)))) := by
  obtain ⟨kind, b, F⟩ := f
  cases kind with
  | scalar => exact (hf rfl).elim
  | polarized => rfl
  | rescaled => rfl

private theorem vectorCoordinate_translate (P : PolarizedTests φ η A C) (f : Factor t r)
    (hf : f.kind ≠ .scalar) (j : Fin (P.coordCount f.kind)) (z : P.top)
    (x : P.grid.group.G) :
    vectorCoordinate P f j (QuotientGroup.mk (P.grid.group.exp z.val * x)) =
      additivePhase (factorFrequency P f.kind z) * vectorCoordinate P f j (QuotientGroup.mk x) := by
  obtain ⟨kind, b, F⟩ := f
  cases kind with
  | scalar => exact (hf rfl).elim
  | polarized => exact P.freq_χ.2.2 z (QuotientGroup.mk x) j
  | rescaled => exact P.freq_χ₀.2.2 z (QuotientGroup.mk x) j

private theorem controlled_vectorCoordinate (P : PolarizedTests φ η A C) (f : Factor t r)
    (hf : f.kind ≠ .scalar) (j : Fin (P.coordCount f.kind)) :
    ControlledObservable P.grid.basis A C (fun x => withConj f.conj (vectorCoordinate P f j x)) := by
  have coord {m : ℕ} {χ : P.grid.space.Quotient → EuclideanSpace ℂ (Fin m)}
      (h : ControlledVectorObservable P.grid.basis A C χ) (i : Fin m) (b : Bool) :
      ControlledObservable P.grid.basis A C (fun x => withConj b (χ x i)) := by
    obtain ⟨s, l, hs, hl, hsum, hnorm, hlip⟩ := h.2
    refine ⟨s, l, hs, hl, hsum, fun x => ?_, fun x y => ?_⟩
    · have hcoord := (PiLp.norm_apply_le (χ x) i).trans (hnorm x)
      cases b <;> simpa [withConj, conjugate] using hcoord
    · have hcoord := (PiLp.norm_apply_le (χ x - χ y) i).trans (hlip x y)
      cases b <;> simpa [withConj, conjugate, ← map_sub] using hcoord
  obtain ⟨kind, b, F⟩ := f
  cases kind with
  | scalar => exact (hf rfl).elim
  | polarized => exact coord P.controlled_χ j b
  | rescaled => exact coord P.controlled_χ₀ j b

private theorem vectorProduct_invariant (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (hF : ∀ j, (F j).kind ≠ .scalar)
    (i : ∀ j, Fin (P.coordCount (F j).kind))
    (z : Submodule.pi Set.univ (fun _ : Fin n => P.top)) (hz : productFrequency P F z = 0)
    (x : Fin n → P.grid.group.G) :
    (∏ j, withConj (F j).conj (vectorCoordinate P (F j) (i j)
      (QuotientGroup.mk (P.grid.group.exp (z.val j) * x j)))) =
    ∏ j, withConj (F j).conj (vectorCoordinate P (F j) (i j) (QuotientGroup.mk (x j))) := by
  let ξ (j : Fin n) := factorFrequency P (F j).kind ⟨z.val j, z.property j (Set.mem_univ j)⟩
  refine prod_withConj_invariant (fun j => (F j).conj) ξ _ _
    (fun j => vectorCoordinate_translate P (F j) (hF j) (i j)
      ⟨z.val j, z.property j (Set.mem_univ j)⟩ (x j)) ?_
  change (∑ j, (F j).sign • ξ j) = 0 at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro j _
  cases h : (F j).conj <;> simp [Factor.sign, h]

end VectorFactors

open scoped PolarSpec

private theorem rational_one {H : ℝ} (hH : 1 ≤ H) : RationalEntryHeightAtMost 1 H :=
  ⟨1, by simp, by simpa [LocalUniformity.rationalHeight] using hH⟩

private theorem rationalBasis_of_controlledSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d C : ℕ} {A : ℝ} (b : Module.Basis (Fin d) ℝ E) (W : Submodule ℝ E)
    (h : ControlledSubspace A C (W.map b.equivFun.toLinearMap)) :
    HasRationalBasis b W (Q A C) := by
  obtain ⟨m, R, _, _, hheight, hlin, hspan⟩ := h
  let a (j : Fin m) := b.equivFun.symm (fun l => (R l j : ℝ))
  have ha (j : Fin m) : a j ∈ W := by
    have hj : b.equivFun (a j) ∈ W.map b.equivFun.toLinearMap := by
      rw [← hspan, show b.equivFun (a j) = (fun l => (R l j : ℝ)) from
        b.equivFun.apply_symm_apply _]
      exact Submodule.subset_span (Set.mem_range_self j)
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hj
  have hlin' : LinearIndependent ℝ a :=
    hlin.map' _ (LinearMap.ker_eq_bot.mpr b.equivFun.symm.injective)
  have hspan' : Submodule.span ℝ (Set.range a) = W := by
    apply (Submodule.map_injective_of_injective b.equivFun.injective)
    rw [Submodule.map_span, ← Set.range_comp', ← hspan]
    congr 2
    funext j
    exact b.equivFun.apply_symm_apply _
  let a' (j : Fin m) : W := ⟨a j, ha j⟩
  have hlin'' : LinearIndependent ℝ a' := LinearIndependent.of_comp W.subtype hlin'
  have hspan'' : Submodule.span ℝ (Set.range a') = ⊤ := by
    apply (Submodule.map_injective_of_injective W.subtype_injective)
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top, Submodule.range_subtype]
    exact hspan'
  refine ⟨m, Module.Basis.mk hlin'' hspan''.ge, fun j l => ?_⟩
  rw [Module.Basis.mk_apply]
  change RationalEntryHeightAtMost (b.equivFun (a j) l) (Q A C)
  exact ⟨R l j, (congrFun (b.equivFun.apply_symm_apply (fun v => (R v j : ℝ))) l).symm,
    hheight l j⟩

section ProductCoordinates

variable {N : NilpotentLieGroup.{u,v}} {t k n : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

private abbrev ProductAlgebra (P : PolarizedTests φ η A C) (n : ℕ) :=
  Fin n → P.grid.group.Algebra

private abbrev PackedIndex (P : PolarizedTests φ η A C) :=
  GridIndex P.bases (squareFree t : Set _)

private def productBasis (P : PolarizedTests φ η A C) (n : ℕ) :
    Module.Basis (Fin (n * Fintype.card (PackedIndex P))) ℝ (ProductAlgebra P n) :=
  Module.Basis.ofEquivFun (productCoordinates P n)

private theorem productBasis_repr (P : PolarizedTests φ η A C) (x : ProductAlgebra P n)
    (i : Σ _ : Fin n, PackedIndex P) :
    (productBasis P n).repr x (productIndex P n i) = (gridBasis P.grid).repr (x i.1) i.2 := by
  rw [productBasis, Module.Basis.ofEquivFun_repr_apply]
  exact productCoordinates_apply P x i.1 i.2

private theorem productBasis_apply (P : PolarizedTests φ η A C)
    (i : Σ _ : Fin n, PackedIndex P) (j : Fin n) :
    productBasis P n (productIndex P n i) j =
      if j = i.1 then gridBasis P.grid i.2 else 0 := by
  classical
  apply (gridBasis P.grid).equivFun.injective
  funext l
  rw [Module.Basis.equivFun_apply, ← productBasis_repr P _ ⟨j,l⟩, Module.Basis.repr_self_apply]
  obtain ⟨a, i⟩ := i
  by_cases hj : j = a
  · subst a
    have he : productIndex P n ⟨j,i⟩ = productIndex P n ⟨j,l⟩ ↔ i = l := by simp
    simp [he]
  · have hi : productIndex P n ⟨a,i⟩ ≠ productIndex P n ⟨j,l⟩ :=
      fun h => hj (congrArg Sigma.fst ((productIndex P n).injective h)).symm
    simp [hj, hi]

private theorem gridOrdinaryLayer_mem (P : PolarizedTests φ η A C) (i : ℕ)
    (z : P.grid.group.Algebra) : z ∈ gridOrdinaryLayer P.grid i ↔ z ∈ P.grid.space.lieLayer i := by
  change (P.grid.coordinates.symm z).val ∈ ordinaryTail _ i ↔ _
  simpa using (P.grid.ordinary_coordinates i (P.grid.coordinates.symm z)).symm

private theorem gridOrdinaryLayer_antitone (P : PolarizedTests φ η A C) :
    Antitone (gridOrdinaryLayer P.grid) := by
  intro i j hij z hz
  rw [gridOrdinaryLayer_mem] at hz ⊢
  exact P.grid.space.decreasing hij hz

private def gridLayers (P : PolarizedTests φ η A C) (i : ℕ) :
    LieSubalgebra ℝ P.grid.group.Algebra where
  toSubmodule := gridOrdinaryLayer P.grid i
  lie_mem' hx hy :=
    gridOrdinaryLayer_antitone P (Nat.le_add_right i i) (gridOrdinaryLayer_bracket P.grid hx hy)

private theorem gridLayers_top (P : PolarizedTests φ η A C) (i : ℕ)
    (hi : i ≤ 1) : gridLayers P i = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ gridOrdinaryLayer P.grid i
  rw [gridOrdinaryLayer_mem]
  change P.grid.group.exp x ∈ P.grid.space.layer i
  rw [show P.grid.space.layer i = ⊤ from by
    apply top_unique
    rw [← P.grid.space.layer_one]
    exact P.grid.space.decreasing hi]
  exact Subgroup.mem_top _

private theorem gridLayers_bot (P : PolarizedTests φ η A C) (i : ℕ)
    (hi : t + 1 < i) : gridLayers P i = ⊥ :=
  LieSubalgebra.toSubmodule_injective (gridOrdinaryLayer_trivial P.grid hi)

private theorem grid_lowerCentral (P : PolarizedTests φ η A C) :
    P.grid.group.lowerCentral (t + 2) = ⊥ :=
  lowerCentral_eq_bot
    { layer := gridLayers P
      layer_zero := gridLayers_top P 0 (Nat.zero_le _)
      layer_one := gridLayers_top P 1 le_rfl
      decreasing := fun _ _ hij _ hx => gridOrdinaryLayer_antitone P hij hx
      trivial := gridLayers_bot P
      bracket_mem := by
        intro i j x y hx hy
        exact gridOrdinaryLayer_bracket P.grid hx hy }

private def productLayers (P : PolarizedTests φ η A C) (n : ℕ) (i : ℕ) :
    LieSubalgebra ℝ (ProductAlgebra P n) where
  toSubmodule := ProductLayer P n i
  lie_mem' hx hy := productLayer_antitone P (Nat.le_add_right i i)
    (productLayer_bracket P _ _ _ _ hx hy)

private theorem productLayers_antitone (P : PolarizedTests φ η A C) :
    Antitone (productLayers P n) :=
  fun _ _ hij => productLayer_antitone P hij

private theorem productLayers_top (P : PolarizedTests φ η A C) (i : ℕ)
    (hi : i ≤ 1) : productLayers P n i = ⊤ := by
  apply LieSubalgebra.toSubmodule_injective
  change ProductLayer P n i = ⊤
  have h := productLayer_antitone (n := n) P hi
  rw [productLayer_one P] at h
  exact top_unique h

private theorem productLayers_bot (P : PolarizedTests φ η A C) (i : ℕ)
    (hi : t + 1 < i) : productLayers P n i = ⊥ :=
  LieSubalgebra.toSubmodule_injective (productLayer_trivial P hi)

private theorem productLayers_bracket (P : PolarizedTests φ η A C)
    (i j : ℕ) (x y : ProductAlgebra P n) (hx : x ∈ productLayers P n i)
    (hy : y ∈ productLayers P n j) : ⁅x,y⁆ ∈ productLayers P n (i+j) :=
  productLayer_bracket P i j x y hx hy

private def productProjection (P : PolarizedTests φ η A C) (j : Fin n) :
    ProductAlgebra P n →ₗ⁅ℝ⁆ P.grid.group.Algebra :=
  { LinearMap.proj j with map_lie' := rfl }

private theorem productLayers_rational (P : PolarizedTests φ η A C) {H : ℝ}
    (hH : 1 ≤ H) (i : ℕ) :
    HasRationalBasis (productBasis P n) (productLayers P n i).toSubmodule H := by
  obtain ⟨m, b, hb⟩ := rationalErrorBases P n
  have step (d : ℕ) :
      HasRationalBasis (productBasis P n) (productLayers P n (d + 1)).toSubmodule H := by
    refine ⟨m d, b d, ?_⟩
    intro a l
    obtain ⟨⟨j, p⟩, rfl⟩ := (productIndex P n).surjective l
    change RationalEntryHeightAtMost ((productBasis P n).repr (errorGenerator P n b ⟨d, a⟩)
      (productIndex P n ⟨j, p⟩)) H
    rw [productBasis_repr]
    rcases hb d a j p with h | h
    · rw [h]
      exact rational_zero hH
    · rw [h]
      exact rational_one hH
  cases i with
  | zero =>
    rw [productLayers_top P 0 (Nat.zero_le _), ← productLayers_top P 1 le_rfl]
    exact step 0
  | succ i => exact step i

set_option maxHeartbeats 1200000 in
private theorem gridBasis_bracket_height (P : PolarizedTests φ η A C)
    {d : ℕ} (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A)
    (hB : IsControlledBasis P.bases B A C) (i j l : PackedIndex P) :
    RationalEntryHeightAtMost
      ((gridBasis P.grid).repr ⁅gridBasis P.grid i, gridBasis P.grid j⁆ l) (Q A C) := by
  rw [gridBasis_eq_packed]
  let b := Graded.packedBasis P.bases (squareFree t : Set _)
  have hb : ⁅P.grid.coordinates (b i), P.grid.coordinates (b j)⁆ =
      P.grid.coordinates (restrictedRawBracket (L := slotFiltration L) (squareFree t : Set _) (b i) (b j)) := by
    apply P.grid.coordinates.symm.injective
    rw [P.grid.coordinates.symm_apply_apply]
    apply Subtype.ext
    rw [P.grid.bracket_coordinates, restrictedRawBracket_coe]
  rw [Module.Basis.map_apply, Module.Basis.map_apply, hb, Module.Basis.map_repr]
  simpa [b] using Graded.packed_bracket_height B P.bases hA hB (squareFree t : Set _) i j l

private theorem productBasis_bracket_height (P : PolarizedTests φ η A C)
    {d : ℕ} (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A)
    (hB : IsControlledBasis P.bases B A C) (i j l : Fin (n * Fintype.card (PackedIndex P))) :
    RationalEntryHeightAtMost ((productBasis P n).repr ⁅productBasis P n i, productBasis P n j⁆ l)
      (Q A C) := by
  obtain ⟨i, rfl⟩ := (productIndex P n).surjective i
  obtain ⟨j, rfl⟩ := (productIndex P n).surjective j
  obtain ⟨l, rfl⟩ := (productIndex P n).surjective l
  rw [productBasis_repr]
  change RationalEntryHeightAtMost ((gridBasis P.grid).repr
    ⁅productBasis P n (productIndex P n i) l.1, productBasis P n (productIndex P n j) l.1⁆ l.2) _
  rw [productBasis_apply, productBasis_apply]
  have hone : 1 ≤ Q A C := one_le_Q hA C
  by_cases hi : l.1 = i.1
  · rw [ite_eq_left hi]
    by_cases hj : l.1 = j.1
    · rw [ite_eq_left hj]
      exact gridBasis_bracket_height P B hA hB i.2 j.2 l.2
    · rw [ite_eq_right hj, lie_zero, map_zero, Finsupp.zero_apply]
      exact rational_zero hone
  · rw [ite_eq_right hi, zero_lie, map_zero, Finsupp.zero_apply]
    exact rational_zero hone

end ProductCoordinates

set_option maxHeartbeats 3000000 in
private theorem vectorCancellation_of_quotient
    (t r n C c : ℕ) : ∃ D : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C) (B : AdaptedIntegralBasis M d) (b : ComponentBases L),
      1 ≤ t → 2 ≤ A → ControlledCount A C d → IsControlledBasis b B A C →
      IsControlledBasis P.bases B A C → PackedProjectionHeights P.grid (Q A C) →
      VectorCancellationIn P (t + 1) r n c D := by
  obtain ⟨E, htagged⟩ := PolarTaggedLayers.taggedLayers.{u,v} t r n C c
  let H := max C E
  have hCH : C ≤ H := le_max_left _ _
  have hEH : E ≤ H := le_max_right _ _
  obtain ⟨D, hquotient⟩ := PolarControlledQuotient.productQuotient.{0} (t + 1) (t + 1) (t + 1) t r n H
  refine ⟨D, ?_⟩
  intro N k d L M φ η A P B b ht hA hd hb hbs hPacked F hF hvector hT
  obtain ⟨_, _, _, W, coeff, _, _, h0, hanti, _, hbr, hW, hcoeff, heval,
    hcentral, htop, hfreq⟩ := htagged A P B b F ht hA hd hb hbs hF hT
  let I : LieIdeal ℝ (ProductAlgebra P n) :=
    { toSubmodule := W (t+1)
      lie_mem := by
        intro x y hy
        change ⁅x,y⁆ ∈ W (t+1)
        rw [← lie_skew x y]
        exact (W (t+1)).neg_mem (by
          rw [hcentral y hy x]
          exact (W (t+1)).zero_mem) }
  have hI : ∀ z ∈ I, ∀ x : ProductAlgebra P n, ⁅z,x⁆ = 0 := hcentral
  have hWtop (i : ℕ) (hi : t < i) : W i ≤ I.toSubmodule := hanti (by omega : t + 1 ≤ i)
  have hAq : 1 ≤ Q A H := one_le_Q hA H
  obtain ⟨hpowCH, hqCH⟩ := InvSize.boundsMonotone A C H hA hCH
  obtain ⟨hpowEH, hqEH⟩ := InvSize.boundsMonotone A E H hA hEH
  let B' := productBasis P n
  have hdim : ControlledCount A H (n * Fintype.card (PackedIndex P)) := by
    obtain ⟨_, _, hd, _, _, _, _⟩ := hW 0
    exact hd.trans hpowEH
  have hrationalW (i : ℕ) : HasRationalBasis B' (W i) (Q A H) := by
    have hcoords : B'.equivFun = productCoordinates P n := Module.Basis.equivFun_ofEquivFun _
    obtain ⟨m, a, ha, hm, hheight, hlin, hspan⟩ := hW i
    apply rationalBasis_of_controlledSubspace
    rw [hcoords]
    exact ⟨m, a, ha.trans hpowEH, hm.trans hpowEH, fun j l => (hheight j l).trans hqEH, hlin, hspan⟩
  have hconst i j l : RationalEntryHeightAtMost (B'.repr ⁅B' i,B' j⁆ l) (Q A H) :=
    height_mono (productBasis_bracket_height P B hA hbs i j l) hqCH
  have hP := P.controlled_filtration
  have hprojection (j : Fin n) (i : Fin (n * Fintype.card (PackedIndex P))) (l : Fin P.grid.dim) :
      RationalEntryHeightAtMost (P.grid.basis.basis.repr (productProjection P j (B' i)) l) (Q A H) := by
    obtain ⟨⟨k,v⟩, rfl⟩ := (productIndex P n).surjective i
    change RationalEntryHeightAtMost (P.grid.basis.basis.repr
      (productBasis P n (productIndex P n ⟨k,v⟩) j) l) (Q A H)
    rw [productBasis_apply]
    split_ifs
    · exact height_mono (hPacked _ _) hqCH
    · rw [map_zero, Finsupp.zero_apply]
      exact rational_zero hAq
  have hnilProduct : @LowerCentralVanishes (ProductAlgebra P n) inferInstance inferInstance
      (pointwiseRealLieBracket P.grid.group n) (t + 1) := by
    apply vanishes_of_filtration (pointwiseRealLieBracket P.grid.group n) (t + 1)
      (fun i => (productLayers P n (i + 1)).toSubmodule)
    · exact fun i j hij => productLayers_antitone P (Nat.succ_le_succ hij)
    · change (productLayers P n 1).toSubmodule = ⊤
      rw [productLayers_top P 1 le_rfl]
      rfl
    · rw [productLayers_bot P (t + 1 + 1) (Nat.lt_succ_self _)]
      rfl
    · intro i x y hy
      change ⁅x,y⁆ ∈ productLayers P n (i + 1 + 1)
      rw [Nat.add_comm (i + 1) 1]
      exact productLayers_bracket P 1 (i + 1) x y
        (by rw [productLayers_top P 1 le_rfl]; exact LieSubalgebra.mem_top _) hy
  have hS (i : ℕ) :
      HasRationalBasis B' (productLayers P n i).toSubmodule (Q A H) :=
    productLayers_rational P hAq i
  let hFinite : FiniteDimensional ℝ (ProductAlgebra P n) := Module.Finite.of_basis B'
  obtain ⟨Y', Z', a, _, _, Z, m, B₀, f, π, _, _, L', p', _, hF', _, _, _, _, _, _,
    _, _, _, hπ, hf, _, _, hp', descend⟩ :=
    @hquotient A hA (ProductAlgebra P n) inferInstance inferInstance hFinite
      (pointwiseRealLieBracket P.grid.group n) _ B' (productLayers P n)
      (fun _ => P.grid.group) (fun _ => P.grid.dim)
      (fun _ => P.grid.space) (fun _ => P.grid.basis) (productProjection P) W I coeff hnilProduct
      (productLayers_top P 0 (by omega)) (productLayers_top P 1 le_rfl) (productLayers_antitone P)
      (productLayers_bot P) (productLayers_bracket P) hdim hconst (fun i _ => hS i)
      (fun j => ⟨grid_lowerCentral P, hP.1.trans hpowCH, fun i j l => height_mono (hP.2.1 i j l) hqCH,
        hprojection j⟩) h0 hanti hbr (fun i _ => hrationalW i) (hrationalW (t+1)) hI hWtop hcoeff
  let Obs (i : ∀ j, Fin (P.coordCount (F j).kind)) (j : Fin n)
      (x : P.grid.space.Quotient) := withConj (F j).conj (vectorCoordinate P (F j) (i j) x)
  obtain ⟨F', hObs, hDescend⟩ := descend Obs
    (fun i j => controlledObservable_mono hqCH (controlled_vectorCoordinate P (F j) (hvector j) (i j)))
    (fun i z x => vectorProduct_invariant P F hvector i
      ⟨z.val, htop z.property⟩ (hfreq ⟨z.val, z.property⟩) x)
  refine ⟨Z', m, Z, B₀, L', p', F', hF', hObs, ?_⟩
  intro j x
  let w : ProductAlgebra P n := ∑ β, monomial β.val x • coeff β
  let g := Y'.exp (a w)
  have hπg : π g = p'.eval x := (hπ w).trans (congrArg Z'.exp (hp' x).symm)
  rw [← hπg, hDescend]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [vectorCoordinate_eval P (F i) (hvector i), hf i w]
  have hw : w i = P.trajectory.logPolynomial ((F i).taggedInput x) := by
    simpa only [w, Finset.sum_apply, Pi.smul_apply] using heval i x
  change _ = withConj (F i).conj (vectorCoordinate P (F i) (j i)
    (QuotientGroup.mk (P.grid.group.exp (w i))))
  rw [hw, Trajectory.eval]

private theorem mixedCancellation_of_quotient
    (scalar : scalarReductionStatement.{u,v}) (t r n C c : ℕ) : ∃ D : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C) (B : AdaptedIntegralBasis M d) (b : ComponentBases L),
      1 ≤ t → 2 ≤ A → ControlledCount A C d → IsControlledBasis b B A C →
      IsControlledBasis P.bases B A C → PackedProjectionHeights P.grid (Q A C) →
      DiagonalErrorIn P → CancellationIn P (t + 1) r n c D := by
  obtain ⟨D, vector⟩ := vectorCancellation_of_quotient.{u,v} t r n C c
  obtain ⟨E, liftScalar⟩ := scalar t r n C c D
  refine ⟨E, ?_⟩
  intro N k d L M φ η A P B b ht hA hd hb hbs hPacked hDiag
  exact liftScalar P hA hDiag (vector P B b ht hA hd hb hbs hPacked)

set_option maxHeartbeats 3000000 in
/-- The two vectors and their common grid are chosen once for all the allowed affine products. -/
theorem polarization_conditional.{a,b}
    (scalar : scalarReductionStatement.{a,b}) : PolarSpec.polarizationStatement.{a,b} := by
  classical
  intro t k nilStep c variableBound factorBound slopes
  obtain ⟨C₀, hmodel⟩ := InvPolarize.polarizationWithGridBounds.{a,b} t k c nilStep
  let C := max c C₀
  choose D hD using fun r n : ℕ => mixedCancellation_of_quotient scalar t r n C slopes
  choose J hJ using fun r n : ℕ => expansion_of_cancellation.{a,b} r n C
  let budget (p : Fin (variableBound + 1) × Fin (factorBound + 1)) :=
    max (D p.1 p.2) (max (J p.1 p.2) (D p.1 (p.2.val + 1)))
  let E := Finset.univ.sup budget
  refine ⟨C, E, ?_⟩
  intro N d e M B L A φ btop η ht hA hn hφ htop hfreq hη
  obtain ⟨left, right, p, bs, qs, grid, bg, _, _, R, _, _, _, LP, p', m, m₀, χ, χ₀,
    T, η₁, η₀, LR, q, error, hGrid, hPacked, hRight, _, hp₀, hNormalize, _, _, _, _,
    hbs, hbg, _, _, _, _, hLayers, hLog, hTop, hFreqValues, hLP, hχ, hχ₀,
    hUnitχ, hUnitχ₀, hFreqχ, hFreqχ₀, hLR, hError, _, _, hErrorEval⟩ :=
    hmodel M B L A φ btop η ht hA hn hφ htop hfreq hη
  have hC₀ : C₀ ≤ C := le_max_right _ _
  have hQ := q_le_q hA hC₀
  have hDiag : CommonDegreeIn t (t + 1) A C
      (fun j x => φ.eval x * conjugate (χ (QuotientGroup.mk (p'.eval (diagonal (t := t) x))) j)) :=
    ⟨R.group, R.dim, R.space, R.basis, LR, q, error, filtration_mono _ _ hA hC₀ hLR,
      fun j => controlledObservable_mono hQ (hError j), fun j x => (hErrorEval j x).symm⟩
  let P : PolarizedTests φ η A C :=
    { left := left
      right := right
      normalized := p
      right_mem := hRight
      normalized_at_zero := hp₀
      normalize := hNormalize
      bases := bs
      q := qs
      grid := grid
      filtration := LP
      layers := hLayers
      trajectory := p'
      tagged_log := hLog
      m := m
      m₀ := m₀
      χ := χ
      χ₀ := χ₀
      top := T
      η₁ := η₁
      η₀ := η₀
      top_eq := hTop
      frequency_values := hFreqValues
      controlled_filtration := filtration_mono _ _ hA hC₀ hLP
      controlled_χ := controlledVectorObservable_mono hQ hχ
      controlled_χ₀ := controlledVectorObservable_mono hQ hχ₀
      unit_χ := hUnitχ
      unit_χ₀ := hUnitχ₀
      freq_χ := hFreqχ
      freq_χ₀ := hFreqχ₀
      diagonal_error := commonDegree_of_fixedIndex hDiag }
  have hProjection : PackedProjectionHeights P.grid (Q A C) :=
    fun i j => height_mono (hPacked i j) hQ
  have hComparison := q_le_q hA (Nat.succ_le_succ hC₀)
  refine ⟨P, gridBasisBounds_mono hComparison hGrid, hProjection, ?_⟩
  have hcancel r n := hD r n P B bg ht hA (count_weaken hA (le_max_left c C₀) hφ.1.1)
    (componentBases_mono hA hC₀ hbg) (componentBases_mono hA hC₀ hbs) hProjection hDiag
  intro r hr n hn
  let pIdx : Fin (variableBound + 1) × Fin (factorBound + 1) :=
    (⟨r, Nat.lt_succ_of_le hr⟩, ⟨n, Nat.lt_succ_of_le hn⟩)
  have hBudget : max (D r n) (max (J r n) (D r (n + 1))) ≤ E :=
    Finset.le_sup (f := budget) (Finset.mem_univ pIdx)
  refine ⟨?_, expansion_mono hA ((le_max_right _ _).trans hBudget)
    (hJ r n P hA (hcancel r (n + 1)))⟩
  intro F hF hT
  exact commonDegreeIn_mono hA ((le_max_left _ _).trans hBudget) (hcancel r n F hF hT)

end

end LocalUniformity.Polar

universe v8_closure_8db9c7e0f1a7f69f_u0 v8_closure_8db9c7e0f1a7f69f_u1
theorem _root_.«LocalUniformity».«Polar».«polarization» : _root_.«LocalUniformity».«PolarSpec».«polarizationStatement».{v8_closure_8db9c7e0f1a7f69f_u0, v8_closure_8db9c7e0f1a7f69f_u1} :=
  @_root_.«LocalUniformity».«Polar».«polarization_conditional».{v8_closure_8db9c7e0f1a7f69f_u0, v8_closure_8db9c7e0f1a7f69f_u1} (@_root_.«LocalUniformity».«PolarScalarReduction».«scalarReduction».{v8_closure_8db9c7e0f1a7f69f_u0, v8_closure_8db9c7e0f1a7f69f_u1})

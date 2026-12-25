import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CircleImage
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Mobius

namespace JointGeometry.Mobius

open Projective
open MobiusSpec (Plane Coordinates representative representative_ne_zero coordinateDet)

noncomputable abbrev complexPoint := MobiusSpec.complexPoint
noncomputable abbrev fractionalLinear := MobiusSpec.fractionalLinear
abbrev extendedConjugation := MobiusSpec.extendedConjugation
noncomputable abbrev complexCrossRatio := MobiusSpec.complexCrossRatio

private def swapCoordinates : Coordinates ≃ₗ[ℂ] Coordinates :=
  { toFun := fun v i => v i.rev
    invFun := fun v i => v i.rev
    left_inv := fun v => funext fun i => congrArg v (Fin.rev_rev i)
    right_inv := fun v => funext fun i => congrArg v (Fin.rev_rev i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem swapCoordinates_apply (v : Coordinates) (i : Fin 2) :
    swapCoordinates v i = v i.rev := rfl

private theorem coordinateSwap (z : Plane) :
    projectivity swapCoordinates (linePoint z) = complexPoint z := by
  cases z <;> rw [show complexPoint _ = Projectivization.mk ℂ _ (representative_ne_zero _) from rfl]
  · rw [linePoint_none, projectivity_mk]
    congr 1
    ext i
    fin_cases i <;> rfl
  · rw [linePoint_some, projectivity_mk]
    congr 1
    ext i
    fin_cases i <;> rfl

theorem complexPoint_coordinateSwap : MobiusSpec.ComplexPointCoordinateSwap :=
  ⟨swapCoordinates, swapCoordinates_apply, coordinateSwap⟩

theorem complexPoint_bijective : Function.Bijective complexPoint := by
  have h : complexPoint = projectivity swapCoordinates ∘ linePoint := funext fun z =>
    (coordinateSwap z).symm
  rw [h]
  exact (projectivity_bijective _).comp linePoint_bijective

private noncomputable def matrixMap (a b c d : ℂ) : Coordinates →ₗ[ℂ] Coordinates where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private noncomputable def matrixEquiv (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    Coordinates ≃ₗ[ℂ] Coordinates :=
  { matrixMap a b c d with
    invFun := matrixMap (d / (a * d - b * c)) (-b / (a * d - b * c))
      (-c / (a * d - b * c)) (a / (a * d - b * c))
    left_inv := fun v => by
      ext i
      fin_cases i <;> dsimp [matrixMap] <;>
        generalize hδ : a * d - b * c = δ at h ⊢ <;>
        field_simp [h] <;> rw [← hδ] <;> ring
    right_inv := fun v => by
      ext i
      fin_cases i <;> dsimp [matrixMap] <;>
        generalize hδ : a * d - b * c = δ at h ⊢ <;>
        field_simp [h] <;> rw [← hδ] <;> ring }

private theorem matrixAction (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z : Plane) :
    complexPoint (fractionalLinear a b c d z) =
      projectivity (matrixEquiv a b c d h) (complexPoint z) := by
  let e := matrixEquiv a b c d h
  let v := e (representative z)
  have hv : v ≠ 0 := e.map_ne_zero_iff.mpr (representative_ne_zero z)
  have hcoord : complexPoint (fractionalLinear a b c d z) =
      complexPoint (if v 1 = 0 then none else some (v 0 / v 1)) := by
    cases z <;> simp [MobiusSpec.fractionalLinear, v, e, matrixEquiv, matrixMap, representative]
  rw [hcoord]
  change complexPoint _ = projectivity e (Projectivization.mk ℂ _ (representative_ne_zero z))
  rw [projectivity_mk]
  change complexPoint _ = Projectivization.mk ℂ v hv
  change Projectivization.mk ℂ _ (representative_ne_zero _) = _
  rw [Projectivization.mk_eq_mk_iff']
  by_cases hy : v 1 = 0
  · have hx : v 0 ≠ 0 := fun hx => hv (funext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
    refine ⟨(v 0)⁻¹, ?_⟩
    simp only [ite_eq_left hy, representative]
    ext i
    fin_cases i <;> simp [hx, hy]
  · refine ⟨(v 1)⁻¹, ?_⟩
    simp only [ite_eq_right hy, representative]
    ext i
    fin_cases i <;> simp [hy, div_eq_mul_inv, mul_comm]

theorem fractionalLinear_projectivity : MobiusSpec.FractionalLinearProjectivity := by
  intro a b c d h
  exact ⟨matrixEquiv a b c d h, fun _ => rfl, matrixAction a b c d h⟩

theorem fractionalLinear_bijective : MobiusSpec.FractionalLinearBijective := by
  intro a b c d h
  have he : fractionalLinear a b c d =
      (Equiv.ofBijective complexPoint complexPoint_bijective).symm ∘
        projectivity (matrixEquiv a b c d h) ∘ complexPoint := by
    funext z
    change _ = (Equiv.ofBijective complexPoint complexPoint_bijective).symm
      (projectivity (matrixEquiv a b c d h) (complexPoint z))
    rw [← matrixAction]
    exact (Equiv.symm_apply_apply (Equiv.ofBijective complexPoint complexPoint_bijective) _).symm
  change Function.Bijective (fractionalLinear a b c d)
  rw [he]
  exact (Equiv.bijective _).comp ((projectivity_bijective _).comp complexPoint_bijective)

private theorem coordinate_finrank : Module.finrank ℂ Coordinates = 2 := by simp [Coordinates]

theorem complexCrossRatio_determinant : MobiusSpec.ComplexCrossRatioDeterminant := by
  intro q hq
  have h := crossRatio_determinant (Pi.basisFun ℂ (Fin 2)) (representative ∘ q)
    (fun i => representative_ne_zero (q i)) (complexPoint_bijective.injective.comp hq)
  refine ⟨h.1, h.2.1, ?_⟩
  let v := representative ∘ q
  change complexCrossRatio q = some (coordinateDet (v 0) (v 2) *
    coordinateDet (v 1) (v 3) / (coordinateDet (v 0) (v 3) * coordinateDet (v 1) (v 2)))
  rw [mul_comm (coordinateDet (v 0) (v 2))]
  exact h.2.2

theorem fractionalLinear_crossRatio : MobiusSpec.FractionalLinearCrossRatio := by
  intro a b c d h q hq
  have hp := complexPoint_bijective.injective.comp (hq.comp (Fin.castSucc_injective 3))
  have hinv := crossRatio_invariant coordinate_finrank coordinate_finrank
    (complexPoint ∘ q ∘ Fin.castSucc) hp (matrixEquiv a b c d h)
      (complexPoint (q (Fin.last 3)))
  have hfun : complexPoint ∘ (fractionalLinear a b c d ∘ q) ∘ Fin.castSucc =
      projectivity (matrixEquiv a b c d h) ∘ (complexPoint ∘ q ∘ Fin.castSucc) :=
    funext fun i => matrixAction a b c d h (q (Fin.castSucc i))
  rw [← hfun, ← matrixAction] at hinv
  exact hinv

private theorem conjugation_involutive : Function.Involutive extendedConjugation := by
  intro z
  cases z <;> simp [MobiusSpec.extendedConjugation]

private theorem representative_conj (z : Plane) (i : Fin 2) :
    representative (extendedConjugation z) i = starRingEnd ℂ (representative z i) := by
  cases z <;> fin_cases i <;> simp [representative, MobiusSpec.extendedConjugation]

private theorem coordinateDet_conj (z w : Plane) :
    coordinateDet (representative (extendedConjugation z))
        (representative (extendedConjugation w)) =
      starRingEnd ℂ (coordinateDet (representative z) (representative w)) := by
  simp [coordinateDet, representative_conj]

theorem extendedConjugation_crossRatio : MobiusSpec.ExtendedConjugationCrossRatio := by
  intro q hq
  rw [(complexCrossRatio_determinant _ (conjugation_involutive.injective.comp hq)).2.2,
    (complexCrossRatio_determinant q hq).2.2]
  simp only [Function.comp_apply, coordinateDet_conj]
  simp only [MobiusSpec.extendedConjugation, Option.map_some, map_div₀, map_mul]


open GEO03

private theorem some_mem_completedLine_iff {p u z : ℂ} (hu : u ≠ 0) :
    some z ∈ completedLine p u hu ↔ ∃ r : ℝ, r • u + p = z := by
  rw [some_mem_completedLine, line, mem_translatedFlat, Submodule.mem_span_singleton]
  simp only [vsub_eq_sub, eq_sub_iff_add_eq]

private theorem affine_image_circle (L : ℂ ≃ₗ[ℝ] ℂ) (t : ℂ) {s : ℝ}
    (hs : 0 < s) (hL : ∀ z, ‖L z‖ = s * ‖z‖) (C : Set Plane)
    (hC : IsGeneralizedCircle C) :
    IsGeneralizedCircle (Option.map (fun z => L z + t) '' C) := by
  let f : ℂ → ℂ := fun z => L z + t
  have hsurj : Function.Surjective (Option.map f) := by
    intro z
    cases z with
    | none => exact ⟨none, rfl⟩
    | some z =>
      refine ⟨some (L.symm (z - t)), ?_⟩
      simp [f]
  have himage (C D : Set Plane) (hmem : ∀ z, z ∈ C ↔ Option.map f z ∈ D) :
      Option.map f '' C = D := by
    ext z
    obtain ⟨w, rfl⟩ := hsurj z
    constructor
    · rintro ⟨y, hy, heq⟩
      rw [← heq]
      exact (hmem y).mp hy
    · intro hz
      exact ⟨w, (hmem w).mpr hz, rfl⟩
  rcases hC with ⟨p, r, hr, rfl⟩ | ⟨p, u, hu, rfl⟩
  · refine Or.inl ⟨f p, s * r, mul_pos hs hr, himage _ _ ?_⟩
    intro z
    cases z with
    | none => simp [none_notMem_finiteCircle]
    | some z =>
      change some z ∈ finiteCircle p r hr ↔ some (f z) ∈ finiteCircle (f p) _ _
      rw [some_mem_finiteCircle, some_mem_finiteCircle]
      simp only [dist_eq_norm]
      have heq : f z - f p = L (z - p) := by simp [f]
      rw [heq, hL, mul_right_inj' hs.ne']
  · have hLu : L u ≠ 0 := L.map_ne_zero_iff.mpr hu
    refine Or.inr ⟨f p, L u, hLu, himage _ _ ?_⟩
    intro z
    cases z with
    | none => simp [none_mem_completedLine]
    | some z =>
      change some z ∈ completedLine p u hu ↔ some (f z) ∈ completedLine (f p) (L u) hLu
      rw [some_mem_completedLine_iff, some_mem_completedLine_iff]
      have heq (r : ℝ) : r • L u + f p = f z ↔ r • u + p = z := by
        simp only [f, ← add_assoc, add_left_inj, ← L.map_smul, ← L.map_add, L.injective.eq_iff]
      exact exists_congr (fun r => (heq r).symm)

theorem extendedConjugation_circle : MobiusSpec.ExtendedConjugationCircle := by
  intro C hC
  change IsGeneralizedCircle (Option.map (fun z => starRingEnd ℂ z) '' C)
  simpa only [Complex.conjLIE_apply, LinearIsometryEquiv.coe_toLinearEquiv, add_zero] using
    affine_image_circle Complex.conjLIE.toLinearEquiv 0 zero_lt_one
      (fun z => by simp) C hC

private theorem similarity_circle {k : ℂ} (hk : k ≠ 0) (t : ℂ) (C : Set Plane)
    (hC : IsGeneralizedCircle C) :
    IsGeneralizedCircle (Option.map (fun z => k * z + t) '' C) := by
  let L : ℂ ≃ₗ[ℝ] ℂ := (Units.mk0 k hk).mulLeftLinearEquiv ℝ ℂ
  exact affine_image_circle L t (norm_pos_iff.mpr hk) (fun z => norm_mul k z) C hC

private noncomputable def reciprocal : Plane → Plane
  | none => some 0
  | some z => if z = 0 then none else some z⁻¹

private theorem reciprocal_eq :
    reciprocal = extendedConjugation ∘ extendedInversion (0 : ℂ) 1 zero_lt_one := by
  funext z
  cases z with
  | none => simp [reciprocal, MobiusSpec.extendedConjugation, extendedInversion_none]
  | some z =>
    by_cases hz : z = 0
    · subst z
      simp [reciprocal, MobiusSpec.extendedConjugation, extendedInversion_center]
    · rw [Function.comp_apply, extendedInversion_some_of_ne zero_lt_one hz,
        EuclideanGeometry.inversion_def]
      simp only [reciprocal, ite_eq_right hz, dist_zero_right, vsub_eq_sub, sub_zero,
        vadd_eq_add, add_zero, MobiusSpec.extendedConjugation, Option.map_some,
        one_div, inv_pow, Complex.real_smul, map_mul, Complex.conj_ofReal, Option.some.injEq]
      rw [RCLike.inv_def]
      exact mul_comm _ _

private theorem reciprocal_circle (C : Set Plane) (hC : IsGeneralizedCircle C) :
    IsGeneralizedCircle (reciprocal '' C) := by
  let : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  rw [reciprocal_eq, Set.image_comp]
  exact extendedConjugation_circle _
    (extendedInversion_image_isGeneralizedCircle (0 : ℂ) 1 zero_lt_one C hC)

theorem fractionalLinear_circle : MobiusSpec.FractionalLinearCircle := by
  intro a b c d h C hC
  change IsGeneralizedCircle (fractionalLinear a b c d '' C)
  by_cases hc : c = 0
  · subst c
    have had : a * d ≠ 0 := by simpa using h
    have heq : fractionalLinear a b 0 d = Option.map (fun z => (a / d) * z + b / d) := by
      funext z
      cases z with
      | none => simp [MobiusSpec.fractionalLinear]
      | some z =>
        simp only [MobiusSpec.fractionalLinear, zero_mul, zero_add, ite_eq_right (right_ne_zero_of_mul had),
          Option.map_some, Option.some.injEq]
        ring
    rw [heq]
    exact similarity_circle (div_ne_zero (left_ne_zero_of_mul had) (right_ne_zero_of_mul had))
      _ C hC
  · have hk : (b * c - a * d) / c ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp h).symm) hc
    have heq : fractionalLinear a b c d =
        Option.map (fun w => ((b * c - a * d) / c) * w + a / c) ∘
          reciprocal ∘ Option.map (fun z => c * z + d) := by
      funext z
      cases z with
      | none => simp [MobiusSpec.fractionalLinear, reciprocal, hc]
      | some z =>
        by_cases hz : c * z + d = 0
        · simp [MobiusSpec.fractionalLinear, reciprocal, hz]
        · simp only [MobiusSpec.fractionalLinear, Function.comp_apply, Option.map_some,
            reciprocal, ite_eq_right hz, Option.some.injEq]
          generalize hw : c * z + d = w at hz ⊢
          field_simp [hc, hz]
          rw [← hw]
          ring
    rw [heq, Set.image_comp, Set.image_comp]
    exact similarity_circle hk _ _ (reciprocal_circle _ (similarity_circle hc d C hC))


private theorem linearEquiv_matrix (e : Coordinates ≃ₗ[ℂ] Coordinates) :
    ∃ a b c d : ℂ, ∃ h : a * d - b * c ≠ 0, e = matrixEquiv a b c d h := by
  let x : Coordinates := e ![1, 0]
  let y : Coordinates := e ![0, 1]
  let a := x 0
  let b := y 0
  let c := x 1
  let d := y 1
  have he (v : Coordinates) : e v = matrixMap a b c d v := by
    have hv : v = v 0 • (![1, 0] : Coordinates) + v 1 • (![0, 1] : Coordinates) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    ext i
    fin_cases i <;> simp [matrixMap, a, b, c, d, x, y, mul_comm]
  have h : a * d - b * c ≠ 0 := by
    intro hdet
    have hv : (![b, -a] : Coordinates) = 0 := by
      apply e.injective
      rw [map_zero, he]
      ext i
      fin_cases i
      · simp [matrixMap]
        ring
      · simpa [matrixMap, sub_eq_add_neg, mul_comm, add_comm] using neg_eq_zero.mpr hdet
    have ha : a = 0 := by simpa using congrFun hv (1 : Fin 2)
    have hb : b = 0 := by simpa using congrFun hv (0 : Fin 2)
    obtain ⟨v, hv'⟩ := e.surjective ![1, 0]
    have hzero := congrFun ((he v).symm.trans hv') (0 : Fin 2)
    simp [matrixMap, ha, hb] at hzero
  exact ⟨a, b, c, d, h, LinearEquiv.ext he⟩

/-- An invertible fractional transformation carries a set to a generalized
circle exactly when the original set is a generalized circle. -/
theorem fractionalLinear_circle_iff (a b c d : ℂ) (h : a * d - b * c ≠ 0)
    (C : Set Plane) :
    IsGeneralizedCircle (fractionalLinear a b c d '' C) ↔ IsGeneralizedCircle C := by
  refine ⟨fun hC => ?_, fractionalLinear_circle a b c d h C⟩
  let e := matrixEquiv a b c d h
  obtain ⟨a', b', c', d', h', hinv⟩ := linearEquiv_matrix e.symm
  have hleft : Function.LeftInverse (fractionalLinear a' b' c' d') (fractionalLinear a b c d) := by
    intro z
    apply complexPoint_bijective.injective
    rw [matrixAction a' b' c' d' h', ← hinv, matrixAction a b c d h]
    change projectivity e.symm (projectivity e (complexPoint z)) = complexPoint z
    generalize complexPoint z = p
    induction p using Projectivization.ind with
    | h v hv => simp
  have himage : fractionalLinear a' b' c' d' '' (fractionalLinear a b c d '' C) = C :=
    hleft.image_image C
  rw [← himage]
  exact fractionalLinear_circle a' b' c' d' h' _ hC

theorem exists_fractionalLinear_normalizes : MobiusSpec.FractionalLinearNormalizes := by
  intro p hp
  have hnorm := normalizeLineTriple_spec coordinate_finrank (complexPoint ∘ p)
    (complexPoint_bijective.injective.comp hp)
  obtain ⟨⟨e, he⟩, hcoords⟩ := hnorm
  change projectivity e = normalizeLineTriple (complexPoint ∘ p) at he
  rw [← he] at hcoords
  let g := e.trans swapCoordinates
  have hg (z : Projectivization ℂ Coordinates) :
      projectivity g z = projectivity swapCoordinates (projectivity e z) := by
    induction z using Projectivization.ind with
    | h v hv => simp [g, LinearEquiv.trans_apply]
  obtain ⟨a, b, c, d, h, hmatrix⟩ := linearEquiv_matrix g
  refine ⟨a, b, c, d, h, fun i => complexPoint_bijective.injective ?_⟩
  change complexPoint (fractionalLinear a b c d (p i)) = _
  rw [matrixAction a b c d h, ← hmatrix, hg]
  have hi : projectivity e (complexPoint (p i)) = lineTripleTarget i := hcoords i
  rw [hi]
  fin_cases i
  · exact coordinateSwap none
  · exact coordinateSwap (some 0)
  · exact coordinateSwap (some 1)

end JointGeometry.Mobius

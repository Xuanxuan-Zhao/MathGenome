import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedFaces
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedCoefficients
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_04
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.MvPolynomial.Funext
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory MvPolynomial
universe u
namespace A056.Geometry
open private projected projected_sum projected_slice projected_poly weighted_poly from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyVolumeInduction
open private sum_identities full_dir from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
open private slice_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_04
open private full mixed_coeff from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarization

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}

private lemma full_cons (m : ℕ) : (full m).cons 1 = full (m+1) := by
  have h (k : ℕ) (i : Fin k) : full k i = 1 := by
    simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply]
  ext i
  cases i using Fin.cases <;> simp [h]

private lemma derivative_eval (P : Fin m → ConvexBody V) (L : ConvexBody V)
    (p : MvPolynomial (Fin (m+1)) ℝ)
    (he : ∀ r : Fin (m+1) → ℝ, (∀ i, 0 ≤ r i) →
      volume.real ((∑ i, r i • (Fin.cons L P : Fin (m+1) → ConvexBody V) i :
        ConvexBody V) : Set V) = eval r p)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    HasDerivWithinAt (fun s : ℝ =>
      volume.real (((∑ i, t i • P i) + s • L : ConvexBody V) : Set V))
      (eval t ((MvPolynomial.finSuccEquiv ℝ m p).coeff 1)) (Set.Ici 0) 0 := by
  have h := ((MvPolynomial.finSuccEquiv ℝ m p).map (eval t)).hasDerivAt 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Polynomial.coeff_map, Nat.zero_add, Nat.cast_zero, zero_add, mul_one] at h
  apply h.hasDerivWithinAt.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
  intro s hs
  rw [← eval_eq_eval_mv_eval']
  have hst : ∀ i : Fin (m+1), 0 ≤ (Fin.cons s t : Fin (m+1) → ℝ) i := by
    intro i
    cases i using Fin.cases with
    | zero => exact hs
    | succ j => exact (ht j).le
  rw [← he _ hst, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_comm]

private lemma derivative_faces [Nonempty (Fin m)] (P : Fin m → ConvexBody V)
    (hp : ∀ i, IsPolytope (P i : Set V))
    (hi : (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty)
    (L : ConvexBody V) (hl : IsPolytope (L : Set V))
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    HasDerivWithinAt (fun s : ℝ =>
      volume.real (((∑ i, t i • P i) + s • L : ConvexBody V) : Set V))
      (∑ᶠ w : facetNormals (∑ i, P i), bodySupport L w *
        volume.real ((∑ i, t i • projected (P i) (w : V) :
          ConvexBody (ℝ ∙ (w : V))ᗮ) : Set (ℝ ∙ (w : V))ᗮ)) (Set.Ici 0) 0 := by
  classical
  let K := ∑ i, t i • P i
  have d := (sum_identities Finset.univ P (fun _ => 1) (fun _ => one_pos) 0).2.2
  simp only [one_smul] at d
  have hd : affineDirection (K : Set V) = ⊤ :=
    (sum_identities Finset.univ P t ht 0).2.2.trans (d.symm.trans (full_dir hi))
  have hk := K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (K.nonempty.mono (subset_affineSpan ℝ (K : Set V)))).mp hd)
  have h := (C04_04.minkowski K L (weighted_poly P hp t) hl hk).2
  let a (S : Set V) := ∑ᶠ w : S, bodySupport L w *
    volume.real (projected K (w : V) : Set (ℝ ∙ (w : V))ᗮ)
  have eq : (∑ᶠ w : facetNormals K, bodySupport L w *
      volume.real (translatedFace K w w.property.1)) = a (facetNormals K) := by
    unfold a
    congr 1
    funext w
    rw [projected_slice K _ w.property.1, slice_eq K _ w.property.1]
  rw [eq, show facetNormals K = facetNormals (∑ i, P i) from
    (weighted_sum_facets P hp hi t ht).2.1] at h
  unfold a K at h
  simp_rw [projected_sum P _ t ht] at h
  exact h

theorem mixedVolume_faces : GMixedFacesSpec.mixedVolume_faces.{u} := by
  classical
  intro V _ _ _ _ _ m _hd hm P hp hi
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S := facetNormals (∑ i, P i)
  letI : Fintype S := (weighted_sum_facets P hp hi (fun _ => 1) (fun _ => one_pos)).2.2.fintype
  let F (w : S) (i : Fin m) := projected (P i) (w : V)
  have hf (w : S) (i : Fin m) : IsPolytope (F w i : Set (ℝ ∙ (w : V))ᗮ) :=
    projected_poly _ (hp i) _
  refine ⟨F, fun w i => (projected_slice _ _ w.property.1).trans
    (slice_eq _ _ w.property.1), hf, ?_⟩
  intro L hl
  obtain ⟨p,hp',ep⟩ := polytope_volume_polynomial
    (Fin.cons L P : Fin (m+1) → ConvexBody V) (by
      intro i
      cases i using Fin.cases with
      | zero => exact hl
      | succ j => exact hp j)
  choose q hq eq using fun w : S => polytope_volume_polynomial (F w) (hf w)
  have e : (MvPolynomial.finSuccEquiv ℝ m p).coeff 1 =
      ∑ w : S, C (bodySupport L w) * q w := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)
    intro t ht
    have ht' (i : Fin m) : 0 < t i := ht i (Set.mem_univ i)
    have a := derivative_eval P L p ep t ht'
    have b := derivative_faces P hp hi L hl t ht'
    rw [← a.derivWithin (uniqueDiffWithinAt_Ici 0),
      b.derivWithin (uniqueDiffWithinAt_Ici 0), finsum_eq_sum_of_fintype, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [map_mul, eval_C, ← eq w t (fun i => (ht' i).le)]
  have ec := congrArg (fun r : MvPolynomial (Fin m) ℝ => r.coeff (full m)) e
  rw [finSuccEquiv_coeff_coeff, full_cons, coeff_sum] at ec
  rw [finsum_eq_sum_of_fintype, mixed_coeff _ p hp' ep, ec, Nat.factorial_succ,
    Nat.cast_mul, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [coeff_C_mul, mixed_coeff _ (q w) (hq w) (eq w)]
  have hm' : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end A056.Geometry

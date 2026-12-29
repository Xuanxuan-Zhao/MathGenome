import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEhrhartSpan
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeFlag
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull

open scoped Pointwise
open A056.GLattice Module Submodule MeasureTheory
namespace A056.Geometry
variable {n d : ℕ}

private lemma grid_eq :
    (integerGrid : Set (E n)) = lattice (LinearEquiv.refl ℝ (E n)) := by
  rw [lattice_eq_image]
  exact (Set.image_id _).symm

private lemma frame {u : Fin d → E n} (hi : LinearIndependent ℝ u) :
    ∃ (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d),
      embed e (lattice B) = span ℤ (Set.range u) := by
  let V := span ℝ (Set.range u)
  let a := Basis.span hi
  have h : finrank ℝ V = d := by rw [finrank_eq_card_basis a, Fintype.card_fin]
  let t : V ≃ₗᵢ[ℝ] E d := ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr
  let e := V.subtypeₗᵢ.comp t.symm.toLinearIsometry
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let B := (b.equiv a (Equiv.refl _)).trans t.toLinearEquiv
  refine ⟨e, B, ?_⟩
  rw [embed, lattice, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  change (t.symm (t ((b.equiv a (Equiv.refl _)) (b i))) : V).val = u i
  rw [t.symm_apply_apply, Basis.equiv_apply]
  simp [a]

private lemma adaptedFrame (V : Submodule ℝ (E n)) (hd : finrank ℝ V = d)
    (hr : span ℝ (integerGrid ∩ (V : Set (E n))) = V) :
    ∃ (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d),
      LinearMap.range e.toLinearMap = V ∧
      (embed e (lattice B) : Set (E n)) = integerGrid ∩ (V : Set (E n)) := by
  let I := LinearEquiv.refl ℝ (E n)
  obtain ⟨b, -, hb⟩ := rational_flag_basis I {V}
    (by simp) (by simpa only [Set.mem_singleton_iff, forall_eq, ← grid_eq] using
      (show span ℝ ((lattice I : Set (E n)) ∩ V) = V by rw [grid_eq] at hr; exact hr))
  have hs := (hb V rfl).2
  have hdn : d ≤ n := by
    rw [← hd]
    simpa [E] using V.finrank_le
  let j : Fin d → Fin n := Fin.castLE hdn
  have hj : Set.range (b ∘ j) = b '' {i | i.val < finrank ℝ V} := by
    rw [hd]
    ext i
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨j x,x.isLt,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  obtain ⟨e,B,h⟩ := frame (b.linearIndependent.comp j (Fin.castLE_injective _))
  rw [hj, hs] at h
  have he : (embed e (lattice B) : Set (E n)) = integerGrid ∩ (V : Set (E n)) := by
    rw [h, grid_eq]; rfl
  exact ⟨e,B, by rw [← embed_span e B, he, hr], he⟩

section
variable (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d) (v : E n)

private noncomputable def chart : E d →ᵃ[ℝ] E n :=
  (AffineEquiv.constVAdd ℝ (E n) v).toAffineMap.comp
    (e.toLinearMap.comp B.toLinearMap).toAffineMap

private lemma chart_apply (x : E d) : chart e B v x = v + e (B x) := rfl

private lemma chart_inj : Function.Injective (chart e B v) :=
  fun _ _ h => B.injective (e.injective (add_left_cancel h))

private lemma chart_grid (hv : v ∈ integerGrid)
    (h : (embed e (lattice B) : Set (E n)) = integerGrid ∩
      (LinearMap.range e.toLinearMap : Set (E n))) (x : E d) :
    chart e B v x ∈ integerGrid ↔ x ∈ integerGrid := by
  have hx : e (B x) ∈ integerGrid ↔ x ∈ integerGrid := by
    have hm : e (B x) ∈ LinearMap.range e.toLinearMap := ⟨B x,rfl⟩
    have hi : e (B x) ∈ integerGrid ↔ e (B x) ∈ integerGrid ∩ (LinearMap.range e.toLinearMap : Set (E n)) := (and_iff_left hm).symm
    rw [hi, ← h]
    change e (B x) ∈ e '' (lattice B : Set (E d)) ↔ _
    rw [lattice_eq_image, Set.image_image]
    constructor
    · rintro ⟨y,hy,he⟩
      exact B.injective (e.injective he) ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  rw [chart_apply, ← hx, grid_eq]
  rw [grid_eq] at hv
  exact add_mem_cancel_left hv

private lemma chart_interior (P : Set (E d)) :
    intrinsicInterior ℝ (chart e B v '' P) = chart e B v '' intrinsicInterior ℝ P := by
  let f := (AffineIsometryEquiv.constVAdd ℝ (E n) v).toAffineIsometry.comp e.toAffineIsometry
  change intrinsicInterior ℝ ((f ∘ B.toAffineEquiv) '' P) =
    (f ∘ B.toAffineEquiv) '' intrinsicInterior ℝ P
  rw [Set.image_comp, Set.image_comp, f.intrinsicInterior_image,
    AffineEquiv.intrinsicInterior_image]

private lemma chart_volume (P : Set (E d)) :
    euclideanVolume d P =
      spanVolume e ((fun x => x - v) '' (chart e B v '' P)) / covolume B := by
  have hs : (fun x => x - v) '' (chart e B v '' P) = e '' (B '' P) := by
    rw [Set.image_image, Set.image_image]
    simp only [chart_apply, add_sub_cancel_left]
  rw [hs, spanVolume, Set.preimage_image_eq _ e.injective, covolume_eq_det]
  change _ = euclideanVolume d (B.toLinearMap '' P) / _
  have hn : B.toLinearMap.det ≠ 0 := by rw [← LinearEquiv.coe_det]; exact B.det.ne_zero
  rw [Measure.addHaar_image_linearMap, div_eq_mul_inv, mul_comm _ (euclideanVolume d P),
    mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hn))
      ENNReal.ofReal_ne_top, mul_one]
end

private lemma counts {Q : Set (E n)} {P : Set (E d)}
    (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d) (v : E n)
    (hv : v ∈ integerGrid)
    (h : (embed e (lattice B) : Set (E n)) = integerGrid ∩
      (LinearMap.range e.toLinearMap : Set (E n)))
    (hq : Q = chart e B v '' P) (k : ℕ) :
    ((k : ℝ) • Q ∩ integerGrid).ncard = ((k : ℝ) • P ∩ integerGrid).ncard ∧
    (intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard =
      (intrinsicInterior ℝ ((k : ℝ) • P) ∩ integerGrid).ncard := by
  have hk : (k : ℝ) • v ∈ integerGrid := by
    rw [grid_eq] at hv ⊢
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hv _
  let f := chart e B ((k : ℝ) • v)
  have hc (S : Set (E d)) : (f '' S ∩ integerGrid).ncard = (S ∩ integerGrid).ncard := by
    have hs : f '' S ∩ integerGrid = f '' (S ∩ integerGrid) := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,⟨hx,(chart_grid e B _ hk h x).mp hy⟩,rfl⟩
      · rintro ⟨x,⟨hx,hg⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(chart_grid e B _ hk h x).mpr hg⟩
    rw [hs, Set.ncard_image_of_injective _ (chart_inj e B _)]
  have he : (k : ℝ) • Q = f '' ((k : ℝ) • P) := by
    rw [hq, ← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    simp only [f, chart_apply, smul_add, map_smul]
  rw [he]
  exact ⟨hc _, by unfold f; rw [chart_interior]; exact hc _⟩

private lemma full_span {Q : Set (E n)} {P : Set (E d)}
    (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d) (v : E n)
    (hr : LinearMap.range e.toLinearMap = affineDirection Q)
    (hq : Q = chart e B v '' P) (hp : P.Nonempty) : affineSpan ℝ P = ⊤ := by
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hp.mono (subset_affineSpan ℝ P))).mp
  let L := e.toLinearMap.comp B.toLinearMap
  apply Submodule.map_injective_of_injective (f := L) (e.injective.comp B.injective)
  rw [Submodule.map_top]
  have hl : LinearMap.range L = LinearMap.range e.toLinearMap := by
    unfold L
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [hl, hr, hq, affineDirection, ← AffineSubspace.map_span, AffineSubspace.map_direction]
  rfl

private lemma point_case {P : Set (E 0)} (hp : P.Nonempty) :
    euclideanVolume 0 P = 1 ∧ ∀ k : ℕ,
    ((k : ℝ) • P ∩ integerGrid).ncard = 1 ∧
    (intrinsicInterior ℝ ((k : ℝ) • P) ∩ integerGrid).ncard = 1 := by
  obtain ⟨x,hx⟩ := hp
  have h0 : (0 : E 0) ∈ P := Subsingleton.elim x 0 ▸ hx
  have he : P = {0} := Set.Subset.antisymm (fun y _ => Subsingleton.elim y 0)
    (Set.singleton_subset_iff.mpr h0)
  have hg : (0 : E 0) ∈ integerGrid := by rw [grid_eq]; exact zero_mem _
  refine ⟨by rw [euclideanVolume_zero, Measure.dirac_apply_of_mem h0], fun k => ?_⟩
  rw [he, Set.smul_set_singleton, smul_zero, intrinsicInterior_singleton,
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hg)]
  simp

theorem ehrhartSpan :
  ∀ {n d : ℕ} {Q : Set (E n)}, IsPolytope Q → Q.Nonempty →
    affineDim Q = d → Q.extremePoints ℝ ⊆ integerGrid →
    ∃ (v : E n) (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d) (P : Set (E d)),
      v ∈ Q.extremePoints ℝ ∧
      LinearMap.range e.toLinearMap = affineDirection Q ∧
      (embed e (lattice B) : Set (E n)) = integerGrid ∩ (affineDirection Q : Set (E n)) ∧
      Q = (fun x => e (B x) + v) '' P ∧
      IsPolytope P ∧ P.Nonempty ∧ affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ ⊆ integerGrid ∧
      (∀ k : ℕ, ((k : ℝ) • Q ∩ integerGrid).ncard = ((k : ℝ) • P ∩ integerGrid).ncard) ∧
      (∀ k : ℕ, 0 < k →
        (intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard =
        (intrinsicInterior ℝ ((k : ℝ) • P) ∩ integerGrid).ncard) ∧
      euclideanVolume d P = spanVolume e ((fun x => x - v) '' Q) / covolume B ∧
      (d = 0 → euclideanVolume d P = 1 ∧
        ∀ k : ℕ, ((k : ℝ) • Q ∩ integerGrid).ncard = 1 ∧
          (intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard = 1) := by
  intro n d Q hp hn hd hz
  have hq := polytope_eq_convexHull_vertices hp hn
  obtain ⟨v,hv⟩ : (Q.extremePoints ℝ).Nonempty :=
    convexHull_nonempty_iff.mp (hq ▸ hn : (convexHull ℝ (Q.extremePoints ℝ)).Nonempty)
  have diff {x} (hx : x ∈ Q.extremePoints ℝ) : x - v ∈ affineDirection Q :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hx.1)
      (subset_affineSpan ℝ Q hv.1)
  have rat : span ℝ (integerGrid ∩ (affineDirection Q : Set (E n))) = affineDirection Q := by
    refine le_antisymm (span_le.mpr Set.inter_subset_right) ?_
    have ha : affineSpan ℝ Q = affineSpan ℝ (Q.extremePoints ℝ) :=
      (congrArg (affineSpan ℝ) hq).trans (affineSpan_convexHull _)
    conv_lhs => unfold affineDirection; rw [ha, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ hv]
    apply span_mono
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,diff hx⟩
    rw [grid_eq] at hz ⊢
    exact sub_mem (hz hx) (hz hv)
  obtain ⟨e,B,hr,hl⟩ := adaptedFrame _ hd rat
  have hg := hl
  rw [← hr] at hg
  let f := chart e B v
  let S := f ⁻¹' Q.extremePoints ℝ
  let P := convexHull ℝ S
  have hs : f '' S = Q.extremePoints ℝ := by
    apply Set.image_preimage_eq_of_subset
    intro x hx
    obtain ⟨y,hy⟩ := (show x - v ∈ LinearMap.range e.toLinearMap by rw [hr]; exact diff hx)
    refine ⟨B.symm y, ?_⟩
    change v + e (B (B.symm y)) = x
    rw [B.apply_symm_apply, show e y = x - v from hy, add_sub_cancel]
  have eq : Q = f '' P := by rw [show P = convexHull ℝ S from rfl, f.image_convexHull, hs, ← hq]
  have hne : P.Nonempty := Set.image_nonempty.mp (eq ▸ hn)
  have hc := counts e B v (hz hv) hg eq
  refine ⟨v,e,B,P,hv,hr,hl,?_,?_,hne,full_span e B v hr eq hne,?_,
    fun k => (hc k).1, fun k _ => (hc k).2,?_,?_⟩
  · simpa only [f, show ⇑(chart e B v) = fun x => e (B x) + v from
      funext fun x => add_comm v (e (B x))] using eq
  · exact isPolytope_convexHull ((finite_vertices hp.1).preimage (chart_inj e B v).injOn)
  · intro x hx
    have hxS : x ∈ S := extremePoints_convexHull_subset (A := S) hx
    exact (chart_grid e B v (hz hv) hg x).mp (hz hxS)
  · rw [eq]
    exact chart_volume e B v P
  · intro h
    clear hd
    subst d
    obtain ⟨hm,hs'⟩ := point_case hne
    exact ⟨hm, fun k => ⟨(hc k).1.trans (hs' k).1, (hc k).2.trans (hs' k).2⟩⟩

end A056.Geometry

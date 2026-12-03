import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.RealizedHornDeformation
import Batteries.Tactic.OpenPrivate

/-! Barycentric deformation of a standard simplex onto its horn. -/

noncomputable section

open CategoryTheory Convexity Opposite Set Topology
open scoped BigOperators Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.Topology

open private realizationChart realizationChart_naturality standardSimplex_chart
  exists_support_face support_eq_range_of_positive from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem realizedHorn_coordinates : RealizedHornSpec.realizedHornCoordinates.{u} := by
  intro n i
  let A := SSet.horn.{u} (n + 1) i
  change range (SimplexCategory.toTopHomeo ⦋n + 1⦌ ∘ realization.map A.ι) = _
  ext t
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨m⟩, a, ⟨s⟩, rfl⟩ := exists_simplexMap_eq (A : SSet) y
    obtain ⟨j, hji, hj⟩ := (SSet.mem_horn_iff_notMem_range a.val i).mp a.property
    change ∃ j : Fin (n + 2), j ≠ i ∧
      (SimplexCategory.toTopHomeo ⦋n + 1⦌
        (realization.map A.ι (realizationChart a s))).weights j = 0
    rw [realizationChart_naturality]
    change ∃ j : Fin (n + 2), j ≠ i ∧
      (SimplexCategory.toTopHomeo ⦋n + 1⦌ (realizationChart a.val s)).weights j = 0
    rw [standardSimplex_chart, StdSimplex.weights_map]
    exact ⟨j, hji, Finsupp.mapDomain_of_notMem_range s.weights j hj⟩
  · rintro ⟨j, hji, hj⟩
    obtain ⟨⟨m⟩, b, _, s, hs, rfl⟩ := exists_support_face t
    let a : (Δ[n + 1] : SSet.{u}) _⦋m⦌ := SSet.stdSimplex.objEquiv.symm b
    have hj' : j ∉ (↑(s.map b).weights.support : Set (Fin (n + 2))) :=
      Finsupp.notMem_support_iff.mpr hj
    rw [support_eq_range_of_positive b hs] at hj'
    have ha : a ∈ A.obj _ := by
      apply (SSet.mem_horn_iff_notMem_range a i).mpr
      exact ⟨j, hji, hj'⟩
    refine ⟨realizationChart (X := (A : SSet)) ⟨a, ha⟩ s, ?_⟩
    change SimplexCategory.toTopHomeo ⦋n + 1⦌
      (realization.map A.ι (realizationChart _ s)) = _
    rw [realizationChart_naturality]
    change SimplexCategory.toTopHomeo ⦋n + 1⦌ (realizationChart a s) = _
    rw [standardSimplex_chart, show SSet.stdSimplex.objEquiv a = b from
      Equiv.apply_symm_apply _ _]

private abbrev HornSimplex (n : ℕ) := StdSimplex ℝ (Fin (n + 2))

private theorem eraseVertex_nonempty {n : ℕ} (i : Fin (n + 2)) :
    (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩

private def leastHornWeight {n : ℕ} (i : Fin (n + 2)) (x : HornSimplex n) : ℝ :=
  (Finset.univ.erase i).inf' (eraseVertex_nonempty i) (fun j ↦ x.weights j)

private theorem leastHornWeight_nonneg {n : ℕ} (i : Fin (n + 2)) (x : HornSimplex n) :
    0 ≤ leastHornWeight i x :=
  Finset.le_inf' _ _ fun j _ ↦ x.nonneg j

private theorem leastHornWeight_le {n : ℕ} {i j : Fin (n + 2)} (hj : j ≠ i)
    (x : HornSimplex n) : leastHornWeight i x ≤ x.weights j :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

private theorem leastHornWeight_eq_weight {n : ℕ} (i : Fin (n + 2)) (x : HornSimplex n) :
    ∃ j : Fin (n + 2), j ≠ i ∧ leastHornWeight i x = x.weights j := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (eraseVertex_nonempty i) (fun j ↦ x.weights j)
  exact ⟨j, (Finset.mem_erase.mp hj).1, he⟩

private theorem continuous_leastHornWeight {n : ℕ} (i : Fin (n + 2)) :
    Continuous (leastHornWeight i) :=
  Continuous.finset_inf'_apply (eraseVertex_nonempty i) fun j _ ↦
    StdSimplex.continuous_weights_apply ℝ j

/-- Subtract the same portion of the minimum from each of the other coordinates
and add the total removed mass to the distinguished vertex. -/
private def slidingWeight {n : ℕ} (i : Fin (n + 2)) (p : I × HornSimplex n)
    (j : Fin (n + 2)) : ℝ :=
  let d := (p.1 : ℝ) * leastHornWeight i p.2
  if j = i then p.2.weights j + (Finset.univ.erase i).card * d else p.2.weights j - d

private def hornSlide {n : ℕ} (i : Fin (n + 2)) (p : I × HornSimplex n) : HornSimplex n where
  weights := Finsupp.equivFunOnFinite.symm (slidingWeight i p)
  nonneg j := by
    change 0 ≤ slidingWeight i p j
    have hmin := leastHornWeight_nonneg i p.2
    have hd : 0 ≤ (p.1 : ℝ) * leastHornWeight i p.2 := mul_nonneg p.1.2.1 hmin
    by_cases hj : j = i
    · simp only [slidingWeight, ite_eq_left hj]
      exact add_nonneg (p.2.nonneg j) (mul_nonneg (Nat.cast_nonneg _) hd)
    · simp only [slidingWeight, ite_eq_right hj]
      exact sub_nonneg.mpr <|
        (mul_le_of_le_one_left hmin p.1.2.2).trans (leastHornWeight_le hj p.2)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ j, slidingWeight i p j = 1
    rw [← Finset.sum_erase_add Finset.univ (slidingWeight i p) (Finset.mem_univ i)]
    let d := (p.1 : ℝ) * leastHornWeight i p.2
    have hsum :
        ∑ j ∈ Finset.univ.erase i, slidingWeight i p j =
          ∑ j ∈ Finset.univ.erase i, (p.2.weights j - d) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [slidingWeight, ite_eq_right (Finset.mem_erase.mp hj).1, d]
    have hi : slidingWeight i p i = p.2.weights i + (Finset.univ.erase i).card * d := by
      simp [slidingWeight, d]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hi,
      sub_add_add_cancel, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact p.2.total_of_fintype

private theorem hornSlide_weights {n : ℕ} (i : Fin (n + 2)) (p : I × HornSimplex n)
    (j : Fin (n + 2)) : (hornSlide i p).weights j = slidingWeight i p j := rfl

private theorem continuous_hornSlide {n : ℕ} (i : Fin (n + 2)) :
    Continuous (hornSlide i) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff.mpr
  apply continuous_pi
  intro j
  have hx : Continuous (fun p : I × HornSimplex n ↦ p.2.weights j) :=
    (StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd
  have hd : Continuous (fun p : I × HornSimplex n ↦ (p.1 : ℝ) * leastHornWeight i p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_leastHornWeight i).comp continuous_snd)
  by_cases hj : j = i
  · change Continuous (fun p ↦ (hornSlide i p).weights j)
    simp only [hornSlide_weights, slidingWeight, ite_eq_left hj]
    exact hx.add (continuous_const.mul hd)
  · change Continuous (fun p ↦ (hornSlide i p).weights j)
    simp only [hornSlide_weights, slidingWeight, ite_eq_right hj]
    exact hx.sub hd

private theorem hornSlide_fixed {n : ℕ} (i : Fin (n + 2)) (p : I × HornSimplex n)
    (h : (p.1 : ℝ) = 0 ∨ leastHornWeight i p.2 = 0) : hornSlide i p = p.2 := by
  have hd : (p.1 : ℝ) * leastHornWeight i p.2 = 0 := mul_eq_zero.mpr h
  apply StdSimplex.ext
  ext j
  rw [hornSlide_weights]
  simp [slidingWeight, hd]

private theorem hornSlide_endpoint {n : ℕ} (i : Fin (n + 2)) (x : HornSimplex n) :
    ∃ j : Fin (n + 2), j ≠ i ∧ (hornSlide i (1, x)).weights j = 0 := by
  obtain ⟨j, hj, he⟩ := leastHornWeight_eq_weight i x
  exact ⟨j, hj, by simp [hornSlide_weights, slidingWeight, hj, he]⟩

/-- The inclusion of a realized horn is a strong deformation retract inclusion. -/
theorem realizedHorn_deformationRetraction :
    RealizedHornSpec.realizedHornDeformationRetraction.{u} := by
  intro n i
  let A := SSet.horn.{u} (n + 1) i
  let X := realization.obj (Δ[n + 1] : SSet.{u})
  let f : C(realization.obj (A : SSet), X) := (realization.map A.ι).hom
  change ∃ r : C(X, realization.obj (A : SSet)), r.comp f = ContinuousMap.id _ ∧
    (ContinuousMap.id _).HomotopicRel (f.comp r) (range f)
  let e : X ≃ₜ HornSimplex n := SimplexCategory.toTopHomeo ⦋n + 1⦌
  have hRange : range (e ∘ f) = {x | ∃ j : Fin (n + 2), j ≠ i ∧ x.weights j = 0} :=
    realizedHorn_coordinates n i
  let slide : C(I × X, X) :=
    ⟨fun p ↦ e.symm (hornSlide i (p.1, e p.2)),
      e.symm.continuous.comp ((continuous_hornSlide i).comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩
  have hEnd (x : X) : slide (1, x) ∈ range f := by
    have hx : e (slide (1, x)) ∈ range (e ∘ f) := by
      rw [hRange]
      change e (e.symm (hornSlide i (1, e x))) ∈ _
      rw [e.apply_symm_apply]
      exact hornSlide_endpoint i (e x)
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, e.injective hy⟩
  have hFix (t : I) (x : X) (hx : x ∈ range f) : slide (t, x) = x := by
    have he : e x ∈ range (e ∘ f) := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, rfl⟩
    rw [hRange] at he
    obtain ⟨j, hji, hj⟩ := he
    have hm : leastHornWeight i (e x) = 0 :=
      le_antisymm ((leastHornWeight_le hji (e x)).trans_eq hj)
        (leastHornWeight_nonneg i (e x))
    change e.symm (hornSlide i (t, e x)) = x
    rw [hornSlide_fixed i (t, e x) (Or.inr hm), e.symm_apply_apply]
  have hf : IsEmbedding f := (realizationSubcomplexClosedEmbedding A).isEmbedding
  let r : C(X, realization.obj (A : SSet)) :=
    ⟨fun x ↦ hf.toHomeomorph.symm ⟨slide (1, x), hEnd x⟩,
      hf.toHomeomorph.symm.continuous.comp
        ((slide.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hEnd)⟩
  have hr (x : X) : f (r x) = slide (1, x) := by
    exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨slide (1, x), hEnd x⟩)
  refine ⟨r, ?_, ⟨?_⟩⟩
  · ext x
    exact hf.injective ((hr (f x)).trans (hFix 1 (f x) ⟨x, rfl⟩))
  · refine
      { toContinuousMap := slide
        map_zero_left := ?_
        map_one_left := fun x ↦ (hr x).symm
        prop' := hFix }
    intro x
    change e.symm (hornSlide i (0, e x)) = x
    rw [hornSlide_fixed i (0, e x) (Or.inl rfl), e.symm_apply_apply]

end KTheoryFoundations.Topology

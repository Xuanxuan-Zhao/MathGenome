import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SimplicialEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section
open CategoryTheory CategoryTheory.Limits P202.Cellular
open scoped BigOperators

namespace JointGeometry.GEO13
namespace FiniteSimplicialComplex

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)

/-- Forget the ambient coordinates on each simplex, keeping its vertex labels. -/
private def abstractComplex (K : FiniteSimplicialComplex ℝ n) :
    P202.Cellular.AbstractSimplicialComplex V where
  simplices := K.faces
  nonempty := fun _ => K.toSimplicialComplex.nonempty_of_mem_faces
  face := K.toSimplicialComplex.down_closed

private def barycenter (w : Convexity.StdSimplex ℝ V) : V :=
  w.weights.sum fun v r => r • v

private theorem barycenter_mem (w : Convexity.StdSimplex ℝ V) {s : Finset V}
    (hs : w.weights.support ⊆ s) :
    barycenter w ∈ convexHull ℝ (s : Set V) := by
  refine Finset.mem_convexHull'.2 ⟨w.weights, fun v _ => w.weights_nonneg v, ?_, ?_⟩
  · exact (Finset.sum_subset hs (fun v _ hv => Finsupp.notMem_support_iff.mp hv)).symm.trans
      w.total
  · exact (Finset.sum_subset hs
      (fun v _ hv => by simpa only [Finsupp.notMem_support_iff.mp hv] using zero_smul ℝ v)).symm

private theorem exists_barycenter {s : Finset V} {x : V}
    (hx : x ∈ convexHull ℝ (s : Set V)) :
    ∃ w : Convexity.StdSimplex ℝ V, w.weights.support ⊆ s ∧ barycenter w = x := by
  classical
  obtain ⟨a, ha, hsum, hx⟩ := Finset.mem_convexHull'.1 hx
  let f := Finsupp.indicator s (fun v _ => a v)
  have hf : f.support ⊆ s := Finsupp.support_indicator_subset _ _
  have heq (v : V) (hv : v ∈ s) : f v = a v := Finsupp.indicator_of_mem hv _
  refine ⟨⟨f, fun v => ?_, ?_⟩, hf, ?_⟩
  · by_cases hv : v ∈ s
    · simpa only [Finsupp.coe_zero, Pi.zero_apply, heq v hv] using ha v hv
    · simp [f, Finsupp.indicator_of_notMem hv]
  · exact (Finset.sum_subset hf (fun v _ hv => Finsupp.notMem_support_iff.mp hv)).trans
      ((Finset.sum_congr rfl heq).trans hsum)
  · exact (Finset.sum_subset hf
      (fun v _ hv => by simpa only [Finsupp.notMem_support_iff.mp hv] using zero_smul ℝ v)).trans
      ((Finset.sum_congr rfl (fun v hv => by rw [heq v hv])).trans hx)

private theorem weights_eq_of_barycenter_eq {s : Finset V}
    (hi : AffineIndependent ℝ ((↑) : s → V)) {w z : Convexity.StdSimplex ℝ V}
    (hw : w.weights.support ⊆ s) (hz : z.weights.support ⊆ s)
    (he : barycenter w = barycenter z) : w = z := by
  classical
  have total (p : Convexity.StdSimplex ℝ V) (hp : p.weights.support ⊆ s) :
      ∑ v ∈ s, p.weights v = 1 :=
    (Finset.sum_subset hp (fun v _ hv => Finsupp.notMem_support_iff.mp hv)).symm.trans p.total
  have bary (p : Convexity.StdSimplex ℝ V) (hp : p.weights.support ⊆ s) :
      ∑ v ∈ s, p.weights v • v = barycenter p :=
    (Finset.sum_subset hp
      (fun v _ hv => by simpa only [Finsupp.notMem_support_iff.mp hv] using zero_smul ℝ v)).symm
  apply Convexity.StdSimplex.ext
  ext v
  by_cases hv : v ∈ s
  · exact hi.eq_of_sum_eq_sum_subtype ((total w hw).trans (total z hz).symm)
      ((bary w hw).trans (he.trans (bary z hz).symm)) v hv
  · rw [Finsupp.notMem_support_iff.mp (fun h => hv (hw h)),
      Finsupp.notMem_support_iff.mp (fun h => hv (hz h))]

private def realize (K : FiniteSimplicialComplex ℝ n) :
    (abstractComplex K).Realization → K.realization :=
  fun w => ⟨barycenter w.1, K.toSimplicialComplex.convexHull_subset_space w.2
    (barycenter_mem w.1 (Finset.Subset.refl _))⟩

private theorem realize_bijective (K : FiniteSimplicialComplex ℝ n) :
    Function.Bijective (realize K) := by
  classical
  constructor
  · intro w z he
    have he' : barycenter w.1 = barycenter z.1 := congrArg Subtype.val he
    have hmem : barycenter w.1 ∈ convexHull ℝ
        ((w.1.weights.support ∩ z.1.weights.support : Finset V) : Set V) :=
      by
        rw [Finset.coe_inter]
        exact K.toSimplicialComplex.inter_subset_convexHull w.2 z.2
          ⟨barycenter_mem _ (Finset.Subset.refl _),
            he'.symm ▸ barycenter_mem z.1 (Finset.Subset.refl _)⟩
    obtain ⟨p, hp, heₚ⟩ := exists_barycenter hmem
    exact Subtype.ext
      ((weights_eq_of_barycenter_eq (K.toSimplicialComplex.indep w.2)
        (Finset.Subset.refl _) (hp.trans Finset.inter_subset_left) heₚ.symm).trans
        (weights_eq_of_barycenter_eq (K.toSimplicialComplex.indep z.2)
          (hp.trans Finset.inter_subset_right) (Finset.Subset.refl _) (heₚ.trans he')))
  · intro x
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.2
    obtain ⟨w, hw, he⟩ := exists_barycenter hx
    exact ⟨⟨w, K.toSimplicialComplex.down_closed hs hw w.support_weights_nonempty⟩,
      Subtype.ext he⟩

private theorem realize_continuous (K : FiniteSimplicialComplex ℝ n) :
    Continuous (realize K) := by
  classical
  let L := abstractComplex K
  change @Continuous _ _ (P202.Cellular.AbstractSimplicialComplex.realizationTopology L) _ (realize K)
  rw [P202.Cellular.AbstractSimplicialComplex.realizationTopology, continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  apply Continuous.subtype_mk
  have eval (t : L.GeometricSimplex s) :
      barycenter (L.simplexChart s t).1 = ∑ v : s.1, t.weights v • (v : V) := by
    change (t.map (Subtype.val : s.1 → V)).weights.sum _ = _
    rw [Convexity.StdSimplex.weights_map]
    calc
      _ = t.weights.sum (fun v r => r • (v : V)) :=
        Finsupp.sum_mapDomain_index (h := fun v (r : ℝ) => r • v)
          (fun v => zero_smul ℝ v) (fun v a b => add_smul a b v)
      _ = _ := Finsupp.sum_fintype _ _ (fun v => zero_smul ℝ (v : V))
  change Continuous (fun t : L.GeometricSimplex s => barycenter (L.simplexChart s t).1)
  simp only [eval]
  exact continuous_finsetSum _ (fun v _ =>
    (Convexity.StdSimplex.continuous_weights_apply ℝ v).smul
      continuous_const)

private def realizationHomeomorph (K : FiniteSimplicialComplex ℝ n) :
    (abstractComplex K).Realization ≃ₜ K.realization := by
  letI := P202.SimplicialComparison.finiteSimplicialRealization_compact
    (abstractComplex K) K.finite_faces
  exact (Equiv.ofBijective _ (realize_bijective K)).toHomeomorphOfContinuousClosed
    (realize_continuous K) (realize_continuous K).isClosedMap


universe u t

private theorem shortComplex_rank (F : Type u) [Field F]
    (S : ShortComplex (ModuleCat.{t} F)) [FiniteDimensional F S.X₂] :
    Module.finrank F S.X₂ = Module.finrank F S.homology +
      Module.finrank F S.g.hom.range + Module.finrank F S.f.hom.range := by
  have h₁ := S.g.hom.finrank_range_add_finrank_ker
  have h₂ := S.moduleCatToCycles.range.finrank_quotient_add_finrank
  have h₃ := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank F S.homology =
    Module.finrank F (S.g.hom.ker ⧸ S.moduleCatToCycles.range) at h₃
  have hr : Module.finrank F S.moduleCatToCycles.range = Module.finrank F S.f.hom.range := by
    let i := S.g.hom.ker.subtype.comp S.moduleCatToCycles.range.subtype
    have hi : i.range = S.f.hom.range := by
      ext x
      constructor
      · rintro ⟨⟨y, ⟨z, rfl⟩⟩, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨S.moduleCatToCycles y, ⟨y, rfl⟩⟩, rfl⟩
    rw [← hi]
    exact (LinearEquiv.ofInjective i
      (Subtype.val_injective.comp Subtype.val_injective)).finrank_eq
  omega

private theorem alternating_rank_sum (c h r : ℕ → ℤ) (N : ℕ)
    (hrank : ∀ j, c j = h j + r j + r (j + 1)) :
    (∑ j ∈ Finset.range N, (-1 : ℤ)^j * c j) =
      (∑ j ∈ Finset.range N, (-1 : ℤ)^j * h j) + r 0 - (-1 : ℤ)^N * r N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hrank N, pow_succ]
    ring

private theorem chainEuler (F : Type u) [Field F]
    (C : ChainComplex (ModuleCat.{t} F) ℕ) (N : ℕ)
    (hfinite : ∀ j, FiniteDimensional F (C.X j)) (hz : IsZero (C.X N)) :
    (∑ j ∈ Finset.range N, (-1 : ℤ)^j * (Module.finrank F (C.X j) : ℤ)) =
      ∑ j ∈ Finset.range N, (-1 : ℤ)^j * (Module.finrank F (C.homology j) : ℤ) := by
  let r (j : ℕ) : ℤ := Module.finrank F (C.d j (j - 1)).hom.range
  have hr0 : r 0 = 0 := by
    simp [r]
  have hrN : r N = 0 := by
    have hd : C.d N (N - 1) = 0 := hz.eq_of_src _ _
    simp [r, hd]
  have hrank (j : ℕ) : (Module.finrank F (C.X j) : ℤ) =
      (Module.finrank F (C.homology j) : ℤ) + r j + r (j+1) := by
    let S := C.sc' (j + 1) j (j - 1)
    let : FiniteDimensional F S.X₂ := hfinite j
    have hp : (ComplexShape.down ℕ).prev j = j + 1 := by simp
    have hn : (ComplexShape.down ℕ).next j = j - 1 := by cases j <;> simp
    have he := (C.homologyIsoSc' (j + 1) j (j - 1) hp hn).toLinearEquiv.finrank_eq
    have hr := shortComplex_rank F S
    change Module.finrank F (C.X j) = Module.finrank F S.homology +
      Module.finrank F (C.d j (j - 1)).hom.range +
      Module.finrank F (C.d (j + 1) j).hom.range at hr
    rw [← he] at hr
    unfold r
    rw [Nat.add_sub_cancel]
    exact_mod_cast hr
  simpa [hr0, hrN] using alternating_rank_sum _ _ r N hrank

private theorem finiteDimensional_homology (F : Type u) [Field F]
    (C : ChainComplex (ModuleCat.{t} F) ℕ) (j : ℕ)
    [FiniteDimensional F (C.X j)] : FiniteDimensional F (C.homology j) := by
  let S := C.sc j
  let : FiniteDimensional F S.X₂ := ‹FiniteDimensional F (C.X j)›
  let : FiniteDimensional F S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (FiniteDimensional F (S.g.hom.ker ⧸ S.moduleCatToCycles.range))
  exact FiniteDimensional.of_injective S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
    S.moduleCatHomologyIso.toLinearEquiv.injective

open P202Specs.OrientedSimplicialAlgebra
open HomologicalComplex

private def faceFinset (K : FiniteSimplicialComplex ℝ n) (j : ℕ) : Finset (Finset V) :=
  K.finite_faces.toFinset.filter (fun s => s.card = j + 1)

private def simplexFaceEquiv (K : FiniteSimplicialComplex ℝ n) (j : ℕ) :
    Simplex (abstractComplex K) j ≃ ↥(faceFinset K j) :=
  (simplexEquiv (abstractComplex K) j).trans (Equiv.subtypeEquivRight (by
    intro s
    simp [faceFinset, abstractComplex]))

private theorem simplicialChain_finrank (F : Type u) [Field F]
    (K : FiniteSimplicialComplex ℝ n) (j : ℕ) :
    Module.finrank F ((complex F F (K := abstractComplex K)).X j) = (faceFinset K j).card := by
  let : Fintype (Simplex (abstractComplex K) j) :=
    Fintype.ofEquiv _ (simplexFaceEquiv K j).symm
  change Module.finrank F (Chains (abstractComplex K) F j) = _
  rw [Module.finrank_eq_card_basis (increasingBasis F (K := abstractComplex K) j),
    Fintype.card_congr (simplexFaceEquiv K j), Fintype.card_coe]

private theorem simplicialChain_finite (F : Type u) [Field F]
    (K : FiniteSimplicialComplex ℝ n) (j : ℕ) :
    FiniteDimensional F ((complex F F (K := abstractComplex K)).X j) := by
  let : Fintype (Simplex (abstractComplex K) j) :=
    Fintype.ofEquiv _ (simplexFaceEquiv K j).symm
  change FiniteDimensional F (Simplex (abstractComplex K) j →₀ F)
  infer_instance

private def cutoff (K : FiniteSimplicialComplex ℝ n) : ℕ :=
  K.finite_faces.toFinset.sup Finset.card

private theorem simplex_dim_lt_cutoff (K : FiniteSimplicialComplex ℝ n)
    {s : Finset V} (hs : s ∈ K.finite_faces.toFinset) : s.card - 1 < cutoff K := by
  have hc : s.card ≤ cutoff K := Finset.le_sup (f := Finset.card) hs
  have hp := (K.toSimplicialComplex.nonempty_of_mem_faces
    (K.finite_faces.mem_toFinset.mp hs)).card_pos
  omega

private theorem simplicialChain_isZero (F : Type u) [Field F]
    (K : FiniteSimplicialComplex ℝ n) (j : ℕ) (hj : cutoff K ≤ j) :
    IsZero ((complex F F (K := abstractComplex K)).X j) := by
  have he : faceFinset K j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hface, hcard⟩ := Finset.mem_filter.mp hs
    have := simplex_dim_lt_cutoff K hface
    omega
  let := simplicialChain_finite F K j
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hr := simplicialChain_finrank F K j
  rw [he, Finset.card_empty] at hr
  have h := (finrank_zero_iff_forall_zero.mp hr)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

private theorem sum_face_counts (K : FiniteSimplicialComplex ℝ n) :
    (∑ j ∈ Finset.range (cutoff K), (-1 : ℤ)^j * ((faceFinset K j).card : ℤ)) =
      ∑ s ∈ K.finite_faces.toFinset, (-1 : ℤ)^(s.card - 1) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun s : Finset V => s.card - 1)
    (t := Finset.range (cutoff K))
    (fun s hs => Finset.mem_range.mpr (simplex_dim_lt_cutoff K hs))
    (fun j => (-1 : ℤ)^j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : (K.finite_faces.toFinset.filter (fun s => s.card - 1 = j)) = faceFinset K j := by
    ext s
    simp only [faceFinset, Finset.mem_filter]
    refine and_congr_right fun hs => ?_
    have hp := (K.toSimplicialComplex.nonempty_of_mem_faces
      (K.finite_faces.mem_toFinset.mp hs)).card_pos
    omega
  simp [hf, mul_comm]

/-- Ordinary singular homology of the realization has finite type, and its
Euler number counts each simplex with the sign of its dimension. -/
theorem ordinaryEuler_eq_faceSum (F : Type u) [Field F] {m : ℕ}
    (K : FiniteSimplicialComplex ℝ m) :
    ∃ h : Homology.FiniteType F (fun j : ℕ => Homology.H F (TopCat.of K.realization) (j : ℤ)),
      Homology.ordinaryEuler F (TopCat.of K.realization) h =
        ∑ s ∈ K.finite_faces.toFinset, (-1 : ℤ)^(s.card - 1) := by
  classical
  let L := abstractComplex K
  let C := complex F F (K := L)
  let X := TopCat.of L.Realization
  let Y := TopCat.of K.realization
  obtain ⟨comparison, habs, _⟩ := P202.SimplicialComparison.simplicialComparison
    F F L (P202Specs.RelativeParametrizations.Simplicial.Subcomplex.empty L)
  have identify (j : ℕ) : C.homology j ≅ Homology.H F Y (j : ℤ) := by
    letI := habs j
    have ha : (P202Specs.SingularChains.degreeEmbedding 0).f j = (j : ℤ) := by
      change 0 + (j : ℤ) = (j : ℤ)
      simp
    let extIso : Homology.H F X (j : ℤ) ≅
        (P202Specs.SingularChains.complex F F X).homology j :=
      (P202Specs.SingularChains.complex F F X).extendHomologyIso _ ha
    exact asIso (homologyMap comparison.absolute j) ≪≫ extIso.symm ≪≫
      (Homology.homologyFunctor F (j : ℤ)).mapIso (TopCat.isoOfHomeo (realizationHomeomorph K))
  have hzero (j : ℕ) (hj : cutoff K ≤ j) : IsZero (Homology.H F Y (j : ℤ)) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ (C.sc j)
      (simplicialChain_isZero F K j hj)).of_iso (identify j).symm
  have hf : Homology.FiniteType F (fun j : ℕ => Homology.H F Y (j : ℤ)) := by
    refine ⟨fun j => ?_, cutoff K, hzero⟩
    let : FiniteDimensional F (C.X j) := simplicialChain_finite F K j
    let := finiteDimensional_homology F C j
    exact FiniteDimensional.of_injective (identify j).toLinearEquiv.symm.toLinearMap
      (identify j).toLinearEquiv.symm.injective
  refine ⟨hf, ?_⟩
  change Homology.eulerNumber F (fun j : ℕ => Homology.H F Y (j : ℤ)) hf = _
  refine (Homology.eulerNumber_eq_sum F _ hf (cutoff K) hzero).trans ?_
  calc
    _ = ∑ j ∈ Finset.range (cutoff K), (-1 : ℤ)^j * (Module.finrank F (C.homology j) : ℤ) :=
      Finset.sum_congr rfl (fun j _ => by rw [← (identify j).toLinearEquiv.finrank_eq])
    _ = ∑ j ∈ Finset.range (cutoff K), (-1 : ℤ)^j * (Module.finrank F (C.X j) : ℤ) :=
      (chainEuler F C (cutoff K) (simplicialChain_finite F K)
        (simplicialChain_isZero F K _ le_rfl)).symm
    _ = ∑ j ∈ Finset.range (cutoff K), (-1 : ℤ)^j * ((faceFinset K j).card : ℤ) :=
      Finset.sum_congr rfl (fun j _ =>
        congrArg (fun d : ℕ => (-1 : ℤ)^j * (d : ℤ)) (simplicialChain_finrank F K j))
    _ = _ := sum_face_counts K

end FiniteSimplicialComplex
end JointGeometry.GEO13

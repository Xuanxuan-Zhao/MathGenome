import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.SectionChanges
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.PrincipalCriterion

open Set MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.PrincipalCriterion
open Specs.GeoEleven.PrincipalShear (BaseCoordinates PairModel)
open Specs.GeoEleven.SectionChanges

private theorem contMDiff_opensInclusion
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {V W : Opens M} (h : V ≤ W) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun b : V => (⟨b.val, h b.property⟩ : W)) :=
  (ContMDiff.subtypeVal_comp_iff W _).mp contMDiff_subtype_val

theorem principalSectionTransitions : principalSectionTransitionsType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    π hπ ι U s hs
  obtain ⟨c, hslice, hm, _, e, _, hdiv, hunique, heval, _⟩ := principalBundleShear π hπ
  let S : Set (P × P) := {z | π z.1 = π z.2}
  let : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
  let : ChartedSpace (PairModel EP EB) S := c
  have : IsManifold 𝓘(ℝ, EP × EP) ∞ (P × P) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod P P
  have : IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S := hm
  let pair (i j : ι) (b : ↥(U i ⊓ U j)) : S :=
    ⟨(s i ⟨b.val, b.property.1⟩, s j ⟨b.val, b.property.2⟩),
      (hs i).2 ⟨b.val, b.property.1⟩ |>.trans ((hs j).2 ⟨b.val, b.property.2⟩).symm⟩
  let g (i j : ι) (b : ↥(U i ⊓ U j)) : H := (e.symm (pair i j b)).2
  have hpair (i j : ι) :
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, PairModel EP EB) ∞ (pair i j) := by
    intro b
    apply embeddedSliceFactor (B := BaseCoordinates EB) hslice (pair i j) b
    rw [modelWithCornersSelf_prod]
    exact (((hs i).1.comp (contMDiff_opensInclusion inf_le_left)).prodMk
      ((hs j).1.comp (contMDiff_opensInclusion inf_le_right))).contMDiffAt
  have hg (i j : ι) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (g i j) :=
    hdiv.comp (hpair i j)
  have htransition (i j : ι) (b : B) (hi : b ∈ U i) (hj : b ∈ U j) (a : H) :
      op a • s i ⟨b, hi⟩ = s j ⟨b, hj⟩ ↔ a = g i j ⟨b, hi, hj⟩ := by
    let z := pair i j ⟨b, hi, hj⟩
    exact ⟨fun ha => (hunique z).unique ha (heval z), fun ha => ha ▸ heval z⟩
  refine ⟨g, hg, htransition, ?_, ?_, ?_⟩
  · intro i b hi
    exact ((htransition i i b hi hi 1).mp (by simp)).symm
  · intro i j k b hi hj hk
    apply (htransition i k b hi hk _).mp
    rw [← op_smul_op_smul, (htransition i j b hi hj _).mpr rfl]
    exact (htransition j k b hj hk _).mpr rfl
  · intro h hh
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨hπ.2.2.1.comp ((hs i).1.prodMk (hh i)),
        fun b => (hπ.2.2.2.1 _ _).trans ((hs i).2 b)⟩
    · intro i j
      exact ((((hh i).comp (contMDiff_opensInclusion inf_le_left)).inv.mul (hg i j)).mul
        ((hh j).comp (contMDiff_opensInclusion inf_le_right)))
    · intro i j b hi hj a
      let x := s i ⟨b, hi⟩
      let l := h i ⟨b, hi⟩
      let r := h j ⟨b, hj⟩
      let t := g i j ⟨b, hi, hj⟩
      have ht : op t • x = s j ⟨b, hj⟩ := (htransition i j b hi hj t).mpr rfl
      have hfree (v w : H) (heq : op v • x = op w • x) : v = w := by
        let z : S := ⟨(x, op w • x), (hπ.2.2.2.1 x w).symm⟩
        exact (hunique z).unique heq rfl
      change op a • (op l • x) = op r • s j ⟨b, hj⟩ ↔ a = l⁻¹ * t * r
      rw [← ht, op_smul_op_smul, op_smul_op_smul]
      constructor
      · intro heq
        rw [mul_assoc, eq_inv_mul_iff_mul_eq]
        exact hfree _ _ heq
      · rintro rfl
        simp [mul_assoc]

theorem principalBundleSection_iff_trivial : principalBundleSection_iff_trivialType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, hslice, hm, _, e, he, _⟩ := principalBundleShear π hπ
    let S : Set (P × P) := {z | π z.1 = π z.2}
    let : ChartedSpace (PairModel EP EB) S := c
    have : IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S := hm
    let U : Opens B := ⊤
    let sU : U → P := s ∘ Subtype.val
    have hsU : SmoothLocalBundleSectionValue (EB := EB) (EP := EP) π U sU :=
      ⟨hs.1.comp contMDiff_subtype_val, fun b => hs.2 b.val⟩
    obtain ⟨d, hd, _, _⟩ := principalBundleChartOfSection π hπ.1 hπ.2.1 hπ.2.2.1
      hπ.2.2.2.1 hslice e he U sU hsU
    have hsource : d.chart.source = univ := by simp [d.source_eq, hd, U]
    have htarget : d.chart.target = univ := by simp [d.target_eq, hd, U]
    let f : P ≃ₜ (B × H) := d.chart.toHomeomorphOfSourceEqUnivTargetEqUniv hsource htarget
    let D : P ≃ₘ⟮𝓘(ℝ, EP), 𝓘(ℝ, EB).prod 𝓘(ℝ, EH)⟯ (B × H) :=
      { toEquiv := f.toEquiv
        contMDiff_toFun := by
          change ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞ d.chart
          rw [← contMDiffOn_univ, ← hsource]
          exact d.smooth_toFun
        contMDiff_invFun := by
          change ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) 𝓘(ℝ, EP) ∞ d.chart.symm
          rw [← contMDiffOn_univ, ← htarget]
          exact d.smooth_invFun }
    exact ⟨D, fun p => d.over_base p (hsource ▸ mem_univ p),
      fun p h => d.equivariant p (hsource ▸ mem_univ p) h⟩
  · rintro ⟨e, hbase, _⟩
    refine ⟨fun b => e.symm (b, 1), e.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const), ?_⟩
    intro b
    rw [← hbase, e.apply_symm_apply]

end GeoEleven

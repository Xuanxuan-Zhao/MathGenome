import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01

open scoped TensorProduct Topology
namespace JointAnalysis.AN07.D03_03
open TensorTopologySpec TensorTopology TensorEstimates D03_01Spec

theorem lift_bound {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]
    (b : E →ₗ[𝕜] F →ₗ[𝕜] G) (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (r : Seminorm 𝕜 G) (h : ∀ x y, r (b x y) ≤ p x * q y) (u : E ⊗[𝕜] F) :
    r (TensorProduct.lift b u) ≤ projectiveValue p q u := by
  refine le_csInf (costBounds p q u).1 ?_
  rintro _ ⟨n,x,y,rfl,rfl⟩
  rw [map_sum]
  refine (Finset.le_sum_of_subadditive r (map_zero r).le (map_add_le_add r) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [TensorProduct.lift.tmul]
  exact h _ _

theorem continuous_tmul {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous (Y := Space true 𝕜 E F) (fun z : E × F => (z.1 ⊗ₜ[𝕜] z.2 : Space true 𝕜 E F)) := by
  erw [continuous_iff_continuousAt]
  intro z
  apply ((withFamily true 𝕜 E F).tendsto_nhds _ _).mpr
  intro i ε hε
  let p := i.1.val
  let q := i.2.val
  have hp : Continuous p := i.1.property
  have hq : Continuous q := i.2.property
  let m := fun w : E × F => p (w.1 - z.1) * q w.2 + p z.1 * q (w.2 - z.2)
  have hm : Continuous m := by unfold m; fun_prop
  have hz : m z < ε := by simpa [m] using hε
  filter_upwards [hm.continuousAt (Iio_mem_nhds hz)] with w hw
  apply lt_of_le_of_lt _ (show m w < ε from hw)
  let S := family true 𝕜 E F i
  have ht (x : E) (y : F) : S (x ⊗ₜ[𝕜] y) ≤ p x * q y := by
    erw [family_apply]
    exact projective_le_cost p q (single_cost p q x y)
  have he : w.1 ⊗ₜ[𝕜] w.2 - z.1 ⊗ₜ[𝕜] z.2 =
      (w.1 - z.1) ⊗ₜ[𝕜] w.2 + z.1 ⊗ₜ[𝕜] (w.2 - z.2) := by
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  change S (w.1 ⊗ₜ[𝕜] w.2 - z.1 ⊗ₜ[𝕜] z.2) ≤ _
  rw [he]
  exact (map_add_le_add S _ _).trans (add_le_add (ht _ _) (ht _ _))

theorem universal : D03_03Spec.Universal := by
  intro 𝕜 E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF hG b
  let L : Space true 𝕜 E F →ₗ[𝕜] G := TensorProduct.lift b
  constructor
  · intro hb
    obtain ⟨hg, _⟩ := C02_01.converse 𝕜 G hG
    apply (C02_02.linearMapCriterion (withFamily true 𝕜 E F) hg L).mpr
    intro j
    obtain ⟨p,q,hp,hq,h⟩ := (BilinearBound.criterion hE hF hG b).mp hb j.val j.property
    refine ⟨{(⟨p,hp⟩,⟨q,hq⟩)}, 1, one_pos, fun u => ?_⟩
    rw [Finset.sup_singleton, one_mul, family_apply]
    exact lift_bound b p q j.val h u
  · intro h
    let := hE.1.1
    let := hF.1.1
    exact (h.comp (continuous_tmul (𝕜 := 𝕜) (E := E) (F := F))).congr
      (fun z => TensorProduct.lift.tmul (f' := b) z.1 z.2)

theorem normFormula : D03_03Spec.NormFormula := by
  intro 𝕜 E F _ _ _ _ _ u
  let p := normSeminorm 𝕜 E
  let q := normSeminorm 𝕜 F
  obtain ⟨S,hS,hW⟩ := TensorTopology.normTopology true 𝕜 E F
  let := hW.isTopologicalAddGroup
  have hs (v : E ⊗[𝕜] F) : S v = projectiveValue p q v := hS v
  obtain ⟨f,hfu,hf⟩ := C04_01.normingTest 𝕜 (Space true 𝕜 E F) S
    (hW.continuous_seminorm ()) u
  let L : E ⊗[𝕜] F →ₗ[𝕜] 𝕜 := f.toLinearMap
  symm
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(TensorProduct.mk 𝕜 E F).compr₂ L, ?_, ?_⟩
    · intro x y
      exact (hf (x ⊗ₜ[𝕜] y)).trans ((hs _).le.trans
        (projective_le_cost p q (single_cost p q x y)))
    · change ‖TensorProduct.lift ((TensorProduct.mk 𝕜 E F).compr₂ L) u‖ = _
      rw [TensorProduct.lift_mk_compr₂]
      change ‖f u‖ = _
      erw [hfu, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg S u), hs]
  · rintro _ ⟨b,hb,rfl⟩
    exact lift_bound b p q (normSeminorm 𝕜 𝕜) hb u

end JointAnalysis.AN07.D03_03

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Koszul
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.NullHomotopy
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.RedundantGenerators
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedFormalization AdvCommAlg.Koszul
open scoped TensorProduct
open private koszulCochain_d_apply from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.KoszulCochainResolution
universe u
namespace GeoVolumeTwo.Koszul

theorem model : Specs.model.{u} := by
  intro A _ a
  refine ⟨koszulCochain_d_apply a, ?_, ?_, fun p _ x y =>
    contraction_leibniz (listForm a) p x.val y.val x.property⟩
  · intro x
    have h := congrArg (fun f => f ((koszulCochainTermIso a 0).inv x))
      (koszulCochainAugmentation_f_zero a)
    simp only [CategoryTheory.comp_apply, ModuleCat.hom_inv_apply (koszulCochainTermIso a 0) x] at h
    exact h
  · intro p q x y
    simp only [product, ModuleCat.hom_inv_apply (koszulCochainTermIso a p) x,
      ModuleCat.hom_inv_apply (koszulCochainTermIso a q) y,
      ModuleCat.hom_inv_apply (koszulCochainTermIso a (p+q))]

theorem basis : Specs.basis.{u} := by
  intro A _ a b e he
  have h : listIdeal a = listIdeal b := by
    rw [← listForm_range, ← listForm_range, ← he, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top]
  refine ⟨differential_naturality _ _ _ he, h, ?_⟩
  intro x
  have h0 := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality e.toLinearMap) x
  unfold eps
  rw [show exteriorPower.zeroEquiv A _ (exteriorPower.map 0 e.toLinearMap x) =
    exteriorPower.zeroEquiv A _ x from h0]
  rfl

theorem regular : Specs.regular.{u} := by
  intro A _ a ha
  exact koszulCochain_finiteFree_resolution a ha

theorem unit : Specs.unit.{u} := by
  intro A _ a ha i
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    apply ((listComplex a).extend_exactAt_iff ComplexShape.embeddingDownNat hn).mpr
    rw [exactAt_iff_isZero_homology]
    obtain ⟨h⟩ := unitIdeal_contractible A a ha
    have hz := h.homologyMap_eq n
    rw [homologyMap_id, homologyMap_zero] at hz
    exact ((IsZero.iff_id_eq_zero _).mpr hz).of_iso
      ((homologyFunctor _ _ n).mapIso (coefficientRingIso a)).symm
  · exact (listComplex a).extend_exactAt ComplexShape.embeddingDownNat i (not_exists.mp hi)

theorem empty : Specs.empty.{u} := by
  intro A _
  cases subsingleton_or_nontrivial A with
  | inr h => exact regular [] (RingTheory.Sequence.IsRegular.nil A A)
  | inl h =>
    have z (M : ModuleCat.{u} A) : IsZero M :=
      ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton A M)
    refine ⟨?_, fun i => (z _).epi _, ?_, fun i _ => z _⟩
    · rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact (z _).isIso (z _) _
    · intro i
      let M := (koszulCochain ([] : List A)).X i
      have : Subsingleton M := Module.subsingleton A M
      refine ⟨Module.Free.of_subsingleton A M, ⟨?_⟩⟩
      rw [Subsingleton.elim (⊤ : Submodule A M) ⊥]
      exact Submodule.fg_bot

theorem scalar : Specs.scalar.{u} := by
  intro A _ B _ _ a b
  refine ⟨listScalarTermEquiv_differential B a, ?_⟩
  have hl : listIdeal a ≤ Ideal.comap (algebraMap A B) (listIdeal b) := by
    apply Ideal.span_le.mpr
    intro r hr
    exact Ideal.subset_span (List.mem_map_of_mem (f := algebraMap A B) hr)
  let f := Ideal.Quotient.lift (listIdeal a)
    ((Ideal.Quotient.mk (listIdeal b)).comp (algebraMap A B))
    (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hr))
  refine ⟨f, fun r => rfl, ?_⟩
  intro s x
  let v : Fin 0 → Fin a.length → A := Fin.elim0
  let r := exteriorPower.zeroEquiv A _ x
  have hx : x = r • exteriorPower.ιMulti A 0 v := by
    apply (exteriorPower.zeroEquiv A _).injective
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  change eps b _ = s • Ideal.Quotient.mk (listIdeal b) (algebraMap A B r)
  conv_lhs => rw [hx, ← TensorProduct.smul_tmul]
  change Ideal.Quotient.mk (listIdeal b) (exteriorPower.zeroEquiv B _
    (exteriorPower.map 0 (listScalarCoordinates B a).toLinearMap
      (exteriorPowerScalarEquiv B 0 ((r • s) ⊗ₜ[A] exteriorPower.ιMulti A 0 v)))) = _
  rw [exteriorPowerScalarEquiv_ιMulti, map_smul, exteriorPower.map_apply_ιMulti,
    map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one,
    Algebra.smul_def, mul_comm, map_mul]
  rfl

end GeoVolumeTwo.Koszul

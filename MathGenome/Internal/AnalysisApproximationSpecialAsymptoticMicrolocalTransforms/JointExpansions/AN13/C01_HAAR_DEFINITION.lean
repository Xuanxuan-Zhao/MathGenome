import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR_DEFINITION
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ))

abbrev Haar (d : ℕ) : Prop := IsHaar V d

theorem haar_iff_zeroBound [FiniteDimensional ℝ V] {d : ℕ}
    (_hd : 1 ≤ d) (_hK : ↑d ≤ (Set.univ : Set K).encard)
    (hdim : Module.finrank ℝ V = d) :
    Haar V d ↔ ∀ v : V, v ≠ 0 → {x : K | v.val x = 0}.encard < ↑d := by
  constructor
  · intro h v hv
    apply lt_of_not_ge
    intro hmany
    obtain ⟨x, hz, hx⟩ := (Set.le_encard_iff_exists_fin_injective _ d).mp hmany
    apply hv
    apply (h x hx).1
    rw [map_zero]
    exact funext hz
  · intro h x hx
    have hinj : Function.Injective (nodeEval V x) := by
      rw [← LinearMap.ker_eq_bot]
      apply eq_bot_iff.mpr
      intro v hv
      change v = 0
      by_contra hne
      apply (h v hne).not_ge
      refine (Set.le_encard_iff_exists_fin_injective _ d).mpr ⟨x, ?_, hx⟩
      exact fun i => congrFun (LinearMap.mem_ker.mp hv) i
    have heq : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) := by
      rw [hdim, Module.finrank_pi, Fintype.card_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

theorem linearIndependent_pointEval {d : ℕ}
    (hK : ↑d ≤ (Set.univ : Set K).encard) (h : Haar V d)
    {s : ℕ} (hs : s ≤ d) (x : Fin s → K) (hx : Function.Injective x) :
    LinearIndependent ℝ (fun i => pointEval V (x i)) := by
  classical
  have hsize : (Set.range x).encard ≤ ↑d := by
    rw [hx.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hs
  obtain ⟨t, hxt, _, ht⟩ :=
    Set.exists_superset_subset_encard_eq (Set.subset_univ _) hsize hK
  let := (Set.finite_of_encard_eq_coe ht).fintype
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq
    (ENat.natCast_inj.mp ((Set.coe_fintypeCard t).trans ht))
  let y : Fin d → K := Subtype.val ∘ e.symm
  have hy : Function.Injective y := Subtype.val_injective.comp e.symm.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨v, hv⟩ := (h y hy).2 (fun k => if y k = x i then 1 else 0)
  have hvx (j : Fin s) : pointEval V (x j) v = if j = i then 1 else 0 := by
    let z : t := ⟨x j, hxt (Set.mem_range_self j)⟩
    have he : y (e z) = x j := by simp [y, z]
    have hvj : pointEval V (y (e z)) v = if y (e z) = x i then 1 else 0 :=
      congrFun hv (e z)
    simpa only [he, hx.eq_iff] using hvj
  have hz := DFunLike.congr_fun ha v
  simp [LinearMap.sum_apply, hvx] at hz
  exact hz

end JointExpansions.AN13

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransverseIsolation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.LinearAlgebra.Projection

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

private noncomputable def expProduct (A B : Submodule ℝ E) (p : A × B) : G :=
  Exponential.exp (p.1 : E) * Exponential.exp (p.2 : E)

private theorem expProduct_zero (A B : Submodule ℝ E) :
    expProduct (G := G) A B 0 = 1 := by
  change Exponential.exp (G := G) (0 : TangentSpace I (1 : G)) *
    Exponential.exp (G := G) (0 : TangentSpace I (1 : G)) = 1
  rw [Exponential.exp_zero, mul_one]

private theorem expProduct_smooth (A B : Submodule ℝ E) :
    ContMDiff 𝓘(ℝ, A × B) I ∞ (expProduct (G := G) A B) := by
  let l := A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B)
  let r := B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)
  exact (Exponential.contMDiff_exp.comp l.contDiff.contMDiff).mul
    (Exponential.contMDiff_exp.comp r.contDiff.contMDiff)

set_option maxHeartbeats 400000 in
private theorem expProduct_derivative (A B : Submodule ℝ E) (v : A × B) :
    (show E from mfderiv 𝓘(ℝ, A × B) I (expProduct (G := G) A B) 0 v) =
      (v.1 : E) + (v.2 : E) := by
  let J := 𝓘(ℝ, A × B)
  let l := A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B)
  let r := B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)
  let expG : E → G := fun x => Exponential.exp x
  have he := (Exponential.contMDiff_exp (G := G)).mdifferentiableAt (x := (0 : E)) (by simp)
  have hl := l.hasFDerivAt (x := (0 : A × B))
  have hr := r.hasFDerivAt (x := (0 : A × B))
  have hl0 : l 0 = 0 := l.map_zero
  have hr0 : r 0 = 0 := r.map_zero
  have hd (s : A × B →L[ℝ] E) :
      (show E from mfderiv J I (expG ∘ s) 0 v) = s v := by
    have h := mfderiv_comp_apply_of_eq (0 : A × B) he
      (s.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) s.map_zero v
    rw [s.hasFDerivAt.hasMFDerivAt.mfderiv, ExpLocal.mfderiv_exp_zero] at h
    exact h
  let q : A × B → G × G := fun p => (expG (l p), expG (r p))
  let m : G × G → G := fun p => p.1 * p.2
  have hq0 : q 0 = (1, 1) := by
    change (expG (l 0), expG (r 0)) = _
    rw [hl0, hr0]
    exact Prod.ext (Exponential.exp_zero (E := E) (G := G)) Exponential.exp_zero
  have hdl : MDifferentiableAt J I (expG ∘ l) 0 :=
    he.comp_of_eq _ hl.hasMFDerivAt.mdifferentiableAt hl0
  have hdr : MDifferentiableAt J I (expG ∘ r) 0 :=
    he.comp_of_eq _ hr.hasMFDerivAt.mdifferentiableAt hr0
  have h := mfderiv_comp_apply_of_eq (0 : A × B)
    ((contMDiff_mul I ∞).mdifferentiableAt (x := ((1 : G), (1 : G))) (by simp))
    (hdl.prodMk hdr) hq0 v
  change (show E from mfderiv J I (expProduct (G := G) A B) 0 v) =
    (show E from mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I m (1, 1)
      (mfderiv J (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (fun p => ((expG ∘ l) p, (expG ∘ r) p)) 0 v)) at h
  rw [mfderiv_prodMk hdl hdr] at h
  change (show E from mfderiv J I (expProduct (G := G) A B) 0 v) =
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I m (1, 1)
      (mfderiv J I (expG ∘ l) 0 v, mfderiv J I (expG ∘ r) 0 v) at h
  exact h.trans ((mfderiv_mul_one_apply (E := E) (G := G)
    (mfderiv J I (expG ∘ l) 0 v) (mfderiv J I (expG ∘ r) 0 v)).trans
    (congrArg₂ (fun a b : E => a + b) (hd l) (hd r)))

private theorem exists_identity_slice (H : Subgroup G) (hH : IsClosed (H : Set G))
    (A B : Submodule ℝ E) (hA : (A : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue H)
    (hAB : IsCompl A B) :
    ∃ a : PartialDiffeomorph I 𝓘(ℝ, A × B) G (A × B) ∞,
      (1 : G) ∈ a.source ∧ IsSliceChart (H : Set G) a := by
  have hbij : Bijective (mfderiv 𝓘(ℝ, A × B) I (expProduct (G := G) A B) 0) := by
    change Bijective (fun v : A × B =>
      (show E from mfderiv 𝓘(ℝ, A × B) I (expProduct (G := G) A B) 0 v))
    simp only [expProduct_derivative]
    exact (A.prodEquivOfIsCompl B hAB).bijective
  obtain ⟨⟨d, hd0, hd⟩, _⟩ := localInverse (expProduct_smooth A B) hbij
  obtain ⟨r, hr, hiso⟩ :=
    TransverseIsolation.exists_exp_mem_iff_eq_zero H hH A B hA hAB
  let W : Set (A × B) := {p | ‖(p.2 : E)‖ < r}
  have hW : IsOpen W := isOpen_lt (B.subtypeL.continuous.comp continuous_snd).norm continuous_const
  let e := d.toOpenPartialHomeomorph.restrOpen W hW
  have hs : e.source ⊆ d.source := inter_subset_left
  have ht : e.target ⊆ d.target := inter_subset_left
  let j : PartialDiffeomorph 𝓘(ℝ, A × B) I (A × B) G ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := d.contMDiffOn.mono hs
      contMDiffOn_invFun := d.symm.contMDiffOn.mono ht }
  have hjEq : EqOn (expProduct A B) j j.source := fun _ hx => hd (hs hx)
  have hj0 : (0 : A × B) ∈ j.source :=
    ⟨hd0, by simpa [W] using hr⟩
  have hj1 : j 0 = 1 := (hjEq hj0).symm.trans (expProduct_zero A B)
  refine ⟨j.symm, hj1 ▸ j.map_source hj0, ?_⟩
  intro y hy
  have hp : j.symm y ∈ j.source := e.map_target hy
  have hval : expProduct A B (j.symm y) = y :=
    (hjEq hp).trans (e.right_inv hy)
  let p := j.symm y
  have hx : Exponential.exp (G := G) (p.1 : E) ∈ H := by
    have hdir : (p.1 : E) ∈ Specs.GeoEleven.ClosedDirections.directionsValue H := by
      rw [← hA]
      exact p.1.prop
    have h := hdir 1
    change Exponential.exp (G := G) ((1 : ℝ) • (show GroupLieAlgebra I G from p.1.val)) ∈ H at h
    rwa [one_smul] at h
  have hpW : ‖(p.2 : E)‖ < r := hp.2
  have hyiff := hiso (p.2 : E) p.2.prop hpW
  conv_lhs => rw [← hval]
  change (Exponential.exp (G := G) (p.1 : E) * Exponential.exp (p.2 : E) ∈ H) ↔ p.2 = 0
  rw [H.mul_mem_cancel_left hx, hyiff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem translated_slice (H : Subgroup G) {A B : Submodule ℝ E}
    (a : PartialDiffeomorph I 𝓘(ℝ, A × B) G (A × B) ∞)
    (ha : IsSliceChart (H : Set G) a) (h1 : (1 : G) ∈ a.source) (x : H) :
    ∃ b : PartialDiffeomorph I 𝓘(ℝ, A × B) G (A × B) ∞,
      x.val ∈ b.source ∧ IsSliceChart (H : Set G) b := by
  obtain ⟨t, ht⟩ := leftTranslation_isDiffeomorph (E := E) (x.val)⁻¹
  let b := t.toPartialDiffeomorph.trans a
  have hty (y : G) : t y = x.val⁻¹ * y := congrFun ht y
  refine ⟨b, ⟨mem_univ _, ?_⟩, ?_⟩
  · change t x.val ∈ a.source
    rw [hty, inv_mul_cancel]
    exact h1
  · intro y hy
    change y ∈ H ↔ (a (t y)).2 = 0
    rw [← ha (t y) hy.2, hty]
    exact (H.mul_mem_cancel_left (H.inv_mem x.prop)).symm

private theorem subgroupDifferential_range (H : Subgroup G) (A B : Submodule ℝ E)
    [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
    (hs : IsSliceAtlas (E := E) B (H : Set G) (inferInstance : ChartedSpace A H))
    (hA : (A : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue H)
    (hi : ContMDiff 𝓘(ℝ, A) I ∞ (H.subtype : H → G)) :
    range (groupHomDifferential (E := A) (F := E) H.subtype) =
      Specs.GeoEleven.ClosedDirections.directionsValue H := by
  let J := 𝓘(ℝ, A)
  let : SecondCountableTopology H := by
    change SecondCountableTopology (↥(H : Set G))
    infer_instance
  let D := groupHomDifferential (E := A) (F := E) H.subtype
  apply Subset.antisymm
  · rintro _ ⟨v, rfl⟩ t
    change Exponential.exp (t • D v) ∈ H
    rw [← D.map_smul]
    have h := Exponential.map_exp H.subtype hi (t • v)
    exact (congrArg (fun z : G => z ∈ H) h).mp
      (Exponential.exp (G := H) (t • v)).prop
  · -- Lift the ambient exponential on the directions and differentiate at zero.
    intro v hv
    have hvA : (show E from v) ∈ (A : Set E) := by
      rw [hA]
      exact hv
    let x : A := ⟨v, hvA⟩
    let expG : E → G := fun z => Exponential.exp z
    let f : A → G := expG ∘ A.subtypeL
    have hfmem (y : A) : f y ∈ H := by
      have hy : (y : E) ∈ Specs.GeoEleven.ClosedDirections.directionsValue H :=
        hA ▸ y.prop
      have h := hy 1
      change Exponential.exp (G := G) ((1 : ℝ) • (show GroupLieAlgebra I G from y.val)) ∈ H at h
      rwa [one_smul] at h
    let g : A → H := fun y => ⟨f y, hfmem y⟩
    have hf : ContMDiff J I ∞ f :=
      Exponential.contMDiff_exp.comp A.subtypeL.contDiff.contMDiff
    have hg : ContMDiff J J ∞ g := embeddedSubgroup_factor H hs f hfmem hf
    have hg0 : g 0 = 1 := by
      apply Subtype.ext
      change expG (A.subtypeL 0) = 1
      rw [map_zero]
      exact Exponential.exp_zero
    have hfd : (show E from mfderiv J I f 0 x) = (x : E) := by
      have h := mfderiv_comp_apply_of_eq (0 : A)
        ((Exponential.contMDiff_exp (G := G)).mdifferentiableAt (x := (0 : E)) (by simp))
        A.subtypeL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt A.subtypeL.map_zero x
      rw [A.subtypeL.hasFDerivAt.hasMFDerivAt.mfderiv, ExpLocal.mfderiv_exp_zero] at h
      exact h
    have hchain := mfderiv_comp_apply_of_eq (0 : A)
      (hi.mdifferentiableAt (x := (1 : H)) (by simp)) (hg.mdifferentiableAt (by simp)) hg0 x
    refine ⟨mfderiv J J g 0 x, ?_⟩
    exact (groupHomDifferential_apply (E := A) (F := E) H.subtype
      (mfderiv J J g 0 x)).trans (hchain.symm.trans hfd)

/-- The closed subgroup theorem for finite-dimensional real Lie groups. -/
theorem closedSubgroup : Specs.GeoEleven.ClosedSubgroup.closedSubgroupType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, _⟩ := ClosedDirections.exists_closedLieSubalgebra (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  obtain ⟨B, hAB⟩ := A.exists_isCompl
  obtain ⟨a, ha1, ha⟩ := exists_identity_slice H hH A B hL hAB
  obtain ⟨c, hs, hm, hi⟩ := embeddedSliceAtlas (E := E) (A := A) (B := B)
    (H : Set G) (translated_slice H a ha ha1)
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := hm
  let : LieGroup 𝓘(ℝ, A) ∞ H := embeddedSubgroup_lieGroup H hs
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  refine ⟨L, hL, c, inferInstance, inferInstance, hi, ?_, ?_, ?_⟩
  · obtain ⟨K, e, he⟩ := embeddedSubgroup_lieAlgebra H hs
    have hRange := subgroupDifferential_range H A B hs hL hi.1.1
    have hKRange : (K : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
        range (groupHomDifferential (E := A) (F := E) H.subtype) := by
      ext v
      constructor
      · intro hv
        obtain ⟨w, hw⟩ := e.surjective ⟨v, hv⟩
        exact ⟨w, (he w).symm.trans (congrArg Subtype.val hw)⟩
      · rintro ⟨w, rfl⟩
        exact (he w) ▸ (e w).prop
    have hK := hKRange.trans (hRange.trans hL.symm)
    exact ⟨e.trans (LieEquiv.ofEq K L hK), he⟩
  · exact embeddedSubgroup_factor H hs
  · exact embeddedSliceUnique (B := B) hs

end GeoEleven

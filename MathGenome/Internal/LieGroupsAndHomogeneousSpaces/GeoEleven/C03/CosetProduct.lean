import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CosetProduct

open Function Set Topology
open scoped ContDiff Manifold

namespace GeoEleven

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

omit [FiniteDimensional ℝ E] in
/-- Injective smooth local charts glue on an open domain. -/
private theorem exists_partialDiffeomorph_of_injOn
    {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J' : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace K M] [ChartedSpace E N]
    {f : M → N} {s : Set M} [Nonempty M]
    (hs : IsOpen s) (hi : InjOn f s)
    (hl : IsLocalDiffeomorphOn J' I ∞ f s) :
    ∃ d : PartialDiffeomorph J' I M N ∞,
      d.source = s ∧ d.target = f '' s ∧ EqOn f d s := by
  let p := hi.toPartialEquiv f s
  have hlocal (x : M) (hx : x ∈ s) :
      ∃ d : PartialDiffeomorph J' I M N ∞,
        ∃ V : Set N, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' s ∧ V ⊆ d.target ∧
          EqOn p.symm d.symm V := by
    obtain ⟨d, hxd, hd⟩ := hl ⟨x, hx⟩
    let V := f '' (s ∩ d.source)
    have heq : V = d '' (s ∩ d.source) :=
      (hd.mono inter_subset_right).image_eq
    refine ⟨d, V, ?_, ⟨x, ⟨hx, hxd⟩, rfl⟩, image_mono inter_subset_left, ?_, ?_⟩
    · rw [heq]
      exact d.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hs.inter d.open_source) inter_subset_right
    · rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      rw [hd hz]
      exact d.map_source hz
    · rintro _ ⟨z, ⟨hzs, hzd⟩, rfl⟩
      change p.symm (p z) = d.symm (f z)
      rw [p.left_inv hzs, hd hzd]
      exact (d.left_inv hzd).symm
  refine ⟨{ toPartialEquiv := p
            open_source := hs
            open_target := ?_
            contMDiffOn_toFun := hl.contMDiffOn
            contMDiffOn_invFun := ?_ }, rfl, rfl, fun _ _ => rfl⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, V, hV, hxV, hVs, _, _⟩ := hlocal x hx
    exact Filter.mem_of_superset (hV.mem_nhds hxV) hVs
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, V, hV, hxV, _, hVd, hEq⟩ := hlocal x hx
    exact (((d.symm.contMDiffOn.mono hVd).congr hEq).contMDiffAt
      (hV.mem_nhds hxV)).contMDiffWithinAt

section Product

variable {H : Subgroup G} {A B : Submodule ℝ E} [ChartedSpace A H]
  [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]

local notation "J" => (ModelWithCorners.prod 𝓘(ℝ, B) 𝓘(ℝ, A))

private noncomputable def cosetMul (B : Submodule ℝ E) (p : B × H) : G :=
  Exponential.exp (p.1 : E) * (p.2 : G)

omit [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H] in
private theorem cosetMul_smooth
    (hi : ContMDiff 𝓘(ℝ, A) I ∞ (H.subtype : H → G)) :
    ContMDiff J I ∞ (cosetMul (H := H) B) :=
  ((Exponential.contMDiff_exp.comp B.subtypeL.contDiff.contMDiff).comp contMDiff_fst).mul
    (hi.comp contMDiff_snd)

set_option maxHeartbeats 500000 in
omit [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H] in
private theorem cosetMul_derivative
    (hi : ContMDiff 𝓘(ℝ, A) I ∞ (H.subtype : H → G))
    (e : A ≃ₗ[ℝ] A) (he : ∀ v : A, (e v : E) = groupHomDifferential H.subtype v)
    (v : B × A) :
    (show E from mfderiv J I (cosetMul (H := H) B) (0, 1) v) = (v.1 : E) + (e v.2 : E) := by
  let x : B × H := (0, 1)
  let u : TangentSpace J x := v
  let expG : E → G := fun z => Exponential.exp z
  let j : B × H → E := B.subtypeL ∘ Prod.fst
  let q : B × H → G × G := fun p => ((expG ∘ j) p, (H.subtype ∘ Prod.snd) p)
  have hq : q x = (1, 1) := Prod.ext Exponential.exp_zero rfl
  have hj : MDifferentiableAt J I j x :=
    B.subtypeL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp _ mdifferentiableAt_fst
  have hxj : j x = 0 := rfl
  have hExp : MDifferentiableAt I I expG 0 :=
    Exponential.contMDiff_exp.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt J I (expG ∘ j) x := hExp.comp_of_eq _ hj hxj
  have hi1 := hi.mdifferentiableAt (x := (1 : H)) (by simp)
  have hr : MDifferentiableAt J I (H.subtype ∘ Prod.snd) x :=
    hi1.comp_of_eq x (mdifferentiableAt_snd (x := x)) rfl
  have hleft : (show E from mfderiv J I (expG ∘ j) x v) = (v.1 : E) := by
    have h := mfderiv_comp_apply_of_eq x hExp hj hxj u
    rw [ExpLocal.mfderiv_exp_zero] at h
    have h' := mfderiv_comp_apply_of_eq x
      (B.subtypeL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) mdifferentiableAt_fst
      (rfl : x.1 = (0 : B)) u
    rw [B.subtypeL.hasFDerivAt.hasMFDerivAt.mfderiv, mfderiv_fst] at h'
    exact h.trans h'
  have hright : (show E from mfderiv J I (H.subtype ∘ Prod.snd) x v) = (e v.2 : E) := by
    have h := mfderiv_comp_apply_of_eq x hi1 mdifferentiableAt_snd (rfl : x.2 = 1) u
    rw [mfderiv_snd] at h
    refine h.trans ((groupHomDifferential_apply H.subtype v.2).symm.trans (he v.2).symm)
  have h := mfderiv_comp_apply_of_eq x
    ((contMDiff_mul I ∞).mdifferentiableAt (x := ((1 : G), (1 : G))) (by simp))
    (hl.prodMk hr) hq u
  rw [mfderiv_prodMk hl hr] at h
  exact h.trans ((mfderiv_mul_one_apply (E := E) (G := G) _ _).trans
    (congrArg₂ (fun a b : E => a + b) hleft hright))

set_option maxHeartbeats 600000 in
private theorem cosetProduct
    (hi : ContMDiff 𝓘(ℝ, A) I ∞ (H.subtype : H → G))
    (e : A ≃ₗ[ℝ] A) (he : ∀ v : A, (e v : E) = groupHomDifferential H.subtype v)
    (hAB : IsCompl A B) : Specs.GeoEleven.CosetProduct.ProductProperty H A B := by
  let f : B × H → G := cosetMul B
  let expB : B → G := fun v => Exponential.exp (v : E)
  have hExp : Continuous expB :=
    (Exponential.contMDiff_exp.comp B.subtypeL.contDiff.contMDiff).continuous
  have hf : ContMDiff J I ∞ f := cosetMul_smooth hi
  have hbij : Bijective (mfderiv J I f (0, 1)) := by
    change Bijective (fun v : B × A => (show E from mfderiv J I (cosetMul B) (0, 1) v))
    simp only [cosetMul_derivative hi e he]
    exact ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ B) e).trans
      (B.prodEquivOfIsCompl A hAB.symm)).bijective
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  have hm : IsManifold J ∞ (B × H) :=
    IsManifold.prod («I» := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, A)) B H
  let : ChartedSpace (B × A) (B × H) := prodChartedSpace B B A H
  let : IsManifold 𝓘(ℝ, B × A) ∞ (B × H) := by
    rw [modelWithCornersSelf_prod]
    exact hm
  have hloc0 : IsLocalDiffeomorphAt J I ∞ f (0, 1) := by
    rw [← modelWithCornersSelf_prod] at hf hbij ⊢
    exact (localInverse hf hbij).choose
  obtain ⟨d, hd0, hd⟩ := hloc0
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.mp (d.open_source.mem_nhds hd0)
  -- The subgroup topology lets the small-factor condition be tested in the ambient group.
  have hV' : V ∈ Filter.comap (Subtype.val : H → G) (𝓝 (1 : G)) := by
    rwa [← nhds_subtype_eq_comap]
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV'
  let diff : B × B → G := fun p => (expB p.1)⁻¹ * expB p.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hdiff : Continuous diff :=
    (hExp.comp continuous_fst).inv.mul (hExp.comp continuous_snd)
  have hdiff0 : diff (0, 0) = 1 := by
    change (expB 0)⁻¹ * expB 0 = 1
    exact inv_mul_cancel _
  have hW' : diff ⁻¹' W ∈ 𝓝 ((0 : B), (0 : B)) :=
    hdiff.continuousAt.preimage_mem_nhds (hdiff0 ▸ hW)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.mp hW'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (Filter.inter_mem hU₁ hU₂))
  let D := Metric.ball (0 : B) r
  let S := D ×ˢ (univ : Set H)
  have hbase (v : B) (hv : v ∈ D) : (v, (1 : H)) ∈ d.source :=
    hUV ⟨(hball hv).1, mem_of_mem_nhds hV⟩
  have hdiffV {v w : B} (hv : v ∈ D) (hw : w ∈ D) (h : diff (v, w) ∈ H) :
      (⟨diff (v, w), h⟩ : H) ∈ V :=
    hWV (hU₁₂ ⟨(hball hv).2.1, (hball hw).2.2⟩)
  have hinj : InjOn f S := by
    rintro ⟨v, h⟩ hv ⟨w, k⟩ hw hEq
    change expB v * h.val = expB w * k.val at hEq
    have hk : diff (v, w) = (h * k⁻¹ : H).val := by
      change (expB v)⁻¹ * expB w = h.val * k.val⁻¹
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact hEq.symm
    let a : H := ⟨diff (v, w), by
      rw [hk]
      exact (h * k⁻¹).prop⟩
    have hpa : (v, a) ∈ d.source := hUV ⟨(hball hv.1).1, hdiffV hv.1 hw.1 a.prop⟩
    have hpw := hbase w hw.1
    have hmatch : f (v, a) = f (w, 1) := by
      change expB v * ((expB v)⁻¹ * expB w) = expB w * 1
      simp [← mul_assoc]
    have hvw : v = w := congrArg Prod.fst
      (d.injOn hpa hpw ((hd hpa).symm.trans (hmatch.trans (hd hpw))))
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hEq))
  -- Translate the chart at (v, 1) on both sides to obtain the chart at (v, h).
  have hloc : IsLocalDiffeomorphOn J I ∞ f S := by
    rintro ⟨⟨v, h⟩, hv⟩
    obtain ⟨a, ha⟩ := rightTranslation_isDiffeomorph (E := A) h⁻¹
    obtain ⟨b, hb⟩ := rightTranslation_isDiffeomorph (E := E) h.val
    let a' : Diffeomorph J J (B × H) (B × H) ∞ :=
      (Diffeomorph.refl 𝓘(ℝ, B) B ∞).prodCongr a
    have ha' (p : B × H) : a' p = (p.1, p.2 * h⁻¹) :=
      Prod.ext rfl (congrFun ha p.2)
    let t := (a'.toPartialDiffeomorph.trans d).trans b.toPartialDiffeomorph
    refine ⟨t, ?_, ?_⟩
    · have hp : a' (v, h) ∈ d.source := by
        rw [ha', mul_inv_cancel]
        exact hbase v hv.1
      exact ⟨⟨mem_univ _, hp⟩, mem_univ _⟩
    · intro p hp
      have hpd : a' p ∈ d.source := hp.1.2
      change f p = b (d (a' p))
      rw [← hd hpd, congrFun hb, ha']
      change expB p.1 * p.2.val = (expB p.1 * (p.2.val * h.val⁻¹)) * h.val
      simp [mul_assoc]
  obtain ⟨d', hs, ht, heq⟩ := exists_partialDiffeomorph_of_injOn
    (Metric.isOpen_ball.prod isOpen_univ) hinj hloc
  refine ⟨r, hr, d', hs, ?_, ?_⟩
  · rw [ht]
    ext g
    constructor
    · rintro ⟨⟨v, h⟩, hv, rfl⟩
      exact ⟨v, hv.1, h, rfl⟩
    · rintro ⟨v, hv, h, rfl⟩
      exact ⟨(v, h), ⟨hv, mem_univ _⟩, rfl⟩
  · rw [hs]
    exact heq

end Product

/-- The product chart of a closed subgroup with any complementary slice. -/
theorem exists_cosetProduct.{u, v} : Specs.GeoEleven.CosetProduct.exists_cosetProductType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, c, m, l, hi, ⟨e, he⟩, _, _⟩ := closedSubgroup.{u, v, 0, 0, 0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := m
  let : LieGroup 𝓘(ℝ, A) ∞ H := l
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  let e' : A ≃ₗ[ℝ] A := e.toLinearEquiv
  refine ⟨A, hL, c, m, l, hi, ⟨e', he⟩, ?_⟩
  intro B hAB
  exact cosetProduct hi.1.1 e' he hAB

end GeoEleven

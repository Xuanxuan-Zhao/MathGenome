import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitTypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CompactSubconjugacy

open Function Set Topology
open scoped ContDiff Manifold Pointwise

namespace GeoEleven

open Specs.GeoEleven.CompactSubconjugacy

abbrev CompactOrbitType : CompactOrbitTypeType := @CompactOrbitTypeValue

/-- A clopen self-embedding induces an injection on components. If there are
finitely many components, its image therefore contains each of them. -/
private theorem surjective_of_clopen_range {X : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] {f : X → X} (hf : IsEmbedding f)
    (hclopen : IsClopen (range f)) : Surjective f := by
  have hcomponent (x : X) : connectedComponent (f x) ⊆ range f :=
    hclopen.connectedComponent_subset (mem_range_self x)
  have hinj : Injective hf.continuous.connectedComponentsMap := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk] at hab
    have hxy : f x ∈ connectedComponent (f y) := ConnectedComponents.coe_eq_coe'.mp hab
    have hp : IsPreconnected (f ⁻¹' connectedComponent (f y)) := by
      apply hf.isInducing.isPreconnected_image.mp
      rw [image_preimage_eq_of_subset (hcomponent y)]
      exact isPreconnected_connectedComponent
    exact ConnectedComponents.coe_eq_coe'.mpr
      (hp.subset_connectedComponent (show f y ∈ connectedComponent (f y) from
        mem_connectedComponent) hxy)
  intro y
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (ConnectedComponents.mk y)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  rw [Continuous.connectedComponentsMap_mk] at ha
  exact hcomponent x (ConnectedComponents.coe_eq_coe'.mp ha.symm)

theorem eq_of_le_of_stabilizerConjugate : eq_of_le_of_stabilizerConjugateType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H K hH hHK hconj
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨g, hg⟩ := hconj
  let c : G ≃ₜ G := (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)
  have hc (x : G) : c x = MulAut.conj g⁻¹ x := by
    change g⁻¹ * x * g = _
    simp only [MulAut.conj_apply, inv_inv]
  have hmem (x : G) : c x ∈ H ↔ x ∈ K := by
    rw [hc, ← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    rw [map_inv]
    rfl
  have hK : IsCompact (K : Set G) := by
    rw [← hg]
    change IsCompact ((MulAut.conj g : G → G) '' (H : Set G))
    apply hH.image
    change Continuous (fun x : G => g * x * g⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, charts, m, lie, hi, hdiff, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) K hK.isClosed
  let A : Submodule ℝ E := L.toSubmodule
  have hA : (A : Set E) = ClosedDirections.directions (E := E) K := hL
  let : ChartedSpace A K := charts
  let : IsManifold 𝓘(ℝ, A) ∞ K := m
  let : LieGroup 𝓘(ℝ, A) ∞ K := lie
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology ↥(K : Set G))
  let d : E →L[ℝ] E := adjointLinear (E := E) g⁻¹
  have hd (x : E) (hx : x ∈ A) : d x ∈ ClosedDirections.directions (E := E) H := by
    have hxK : x ∈ ClosedDirections.directions (E := E) K := hA ▸ hx
    intro t
    change Exponential.exp (E := E) (t • d x) ∈ H
    let φ : G →* G := (MulAut.conj g⁻¹).toMonoidHom
    have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    let X : GroupLieAlgebra 𝓘(ℝ, E) G := t • x
    have hdX : groupHomDifferential (E := E) (F := E) φ X =
        (show GroupLieAlgebra 𝓘(ℝ, E) G from d (t • x)) :=
      (groupHomDifferential_apply φ X).trans (by rfl)
    have hexp : c (Exponential.exp (E := E) X) = Exponential.exp (E := E) (t • d x) :=
      (hc _).trans ((Exponential.map_exp (E := E) (F := E) φ hφ X).trans
        (congrArg (Exponential.exp (E := E) (G := G)) (hdX.trans (d.map_smul t x))))
    exact (congrArg (fun y : G => y ∈ H) hexp).mp ((hmem _).mpr (hxK t))
  -- Inverse conjugation induces an injective endomorphism of the directions of K.
  let D : A →ₗ[ℝ] A := d.toLinearMap.restrict fun x hx => by
    change d x ∈ (A : Set E)
    rw [hA]
    exact fun t => hHK (hd x hx t)
  have hd_inj : Injective d := by
    let u := adjoint (E := E) g⁻¹
    have hleft (x : E) : (↑u⁻¹ : E →L[ℝ] E) (d x) = x := by
      have h := DFunLike.congr_fun u.inv_mul x
      exact h
    exact (show LeftInverse (↑u⁻¹ : E →L[ℝ] E) d from hleft).injective
  have hDsurj : Surjective D := LinearMap.surjective_of_injective
    (fun _ _ h => Subtype.ext (hd_inj (congrArg Subtype.val h)))
  have hdir (x : A) : (x : E) ∈ ClosedDirections.directions (E := E) H := by
    obtain ⟨y, hy⟩ := hDsurj x
    have hy' : d y = (x : E) := congrArg Subtype.val hy
    rw [← hy']
    exact hd y y.prop
  -- A local exponential chart on K gives a relative neighborhood inside H.
  have he (x : A) : (Exponential.exp (E := A) (G := K) x : G) ∈ H := by
    obtain ⟨e, he⟩ := hdiff
    have h := Exponential.map_exp (E := A) (F := E) K.subtype hi.1.1 x
    rw [← he x] at h
    have hx := hdir (e x) 1
    change Exponential.exp (E := E) ((1 : ℝ) •
      ((e x : L) : GroupLieAlgebra 𝓘(ℝ, E) G)) ∈ H at hx
    rw [one_smul] at hx
    change K.subtype (Exponential.exp (E := A) (G := K) x) ∈ H
    rw [h]
    exact hx
  obtain ⟨logChart, _, hone, _, _, hinv, _⟩ := ExpLocal.exists_localLog (E := A) (G := K)
  let J := H.subgroupOf K
  have hJ : IsOpen (J : Set K) := by
    apply J.isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset (logChart.open_target.mem_nhds hone) ?_
    intro x hx
    have h := he (logChart.symm x)
    rw [show Exponential.exp (E := A) (G := K) (logChart.symm x) = x from hinv hx] at h
    exact h
  let f : K → K := fun x => ⟨c x, hHK ((hmem x).mpr x.prop)⟩
  have hf : IsEmbedding f :=
    (c.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _
  have hrange : range f = (J : Set K) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hmem x).mpr x.prop
    · intro hy
      change (y : G) ∈ H at hy
      have hx : c.symm y ∈ K := (hmem _).mp (by simpa only [c.apply_symm_apply] using hy)
      exact ⟨⟨c.symm y, hx⟩, Subtype.ext (c.apply_symm_apply y)⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace A K
  have hfclopen : IsClopen (range f) := by
    rw [hrange]
    exact ⟨J.isClosed_of_isOpen hJ, hJ⟩
  have hsurj := surjective_of_clopen_range hf hfclopen
  apply le_antisymm hHK
  intro y hy
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hxy : c (x : G) = y := congrArg Subtype.val hx
  rw [← hxy]
  exact (hmem x).mpr x.prop

theorem compactOrbitTypeSubconjugate_isPartialOrder :
    compactOrbitTypeSubconjugate_isPartialOrderType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  change IsPartialOrder (CompactOrbitType G) (fun a b => orbitTypeSubconjugate a.val b.val)
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro a
    obtain ⟨H, _, h⟩ := a.prop
    exact ⟨H, H, h, h, 1, by rw [map_one, one_smul]⟩
  · intro a b c hab hbc
    obtain ⟨H, _, ha⟩ := a.prop
    obtain ⟨K, _, hb⟩ := b.prop
    obtain ⟨L, _, hc⟩ := c.prop
    rw [← ha, ← hb] at hab
    rw [← hb, ← hc] at hbc
    obtain ⟨g, hg⟩ := (orbitTypeSubconjugate_iff H K).mp hab
    obtain ⟨k, hk⟩ := (orbitTypeSubconjugate_iff K L).mp hbc
    refine ⟨H, L, ha, hc, k * g, ?_⟩
    rw [map_mul, mul_smul]
    exact (Subgroup.map_mono hg).trans hk
  · intro a b hab hba
    obtain ⟨H, hH, ha⟩ := a.prop
    obtain ⟨K, _, hb⟩ := b.prop
    rw [← ha, ← hb] at hab hba
    obtain ⟨g, hg⟩ := (orbitTypeSubconjugate_iff H K).mp hab
    obtain ⟨k, hk⟩ := (orbitTypeSubconjugate_iff K H).mp hba
    have hle : MulAut.conj (k * g) • H ≤ H := by
      rw [map_mul, mul_smul]
      exact (Subgroup.map_mono hg).trans hk
    have hconj : stabilizerConjugate H (MulAut.conj (k * g) • H) := ⟨k * g, rfl⟩
    have hcompact : IsCompact (↑(MulAut.conj (k * g) • H) : Set G) := by
      let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      change IsCompact ((MulAut.conj (k * g) : G → G) '' (H : Set G))
      apply hH.image
      change Continuous (fun x : G => (k * g) * x * (k * g)⁻¹)
      exact (continuous_const.mul continuous_id).mul continuous_const
    have heq := eq_of_le_of_stabilizerConjugate (E := E) hcompact hle
      ((orbitTypeOfSubgroup_eq_iff _ _).mp
        ((orbitTypeOfSubgroup_eq_iff _ _).mpr hconj).symm)
    have hKg : K ≤ MulAut.conj g • H := by
      apply Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj k) |>.mp
      rwa [← mul_smul, ← map_mul, heq]
    exact Subtype.ext (ha.symm.trans (((orbitTypeOfSubgroup_eq_iff H K).mpr
      ⟨g, le_antisymm hg hKg⟩).trans hb))

end GeoEleven

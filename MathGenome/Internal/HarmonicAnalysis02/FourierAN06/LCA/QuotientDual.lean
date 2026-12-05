import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.QuotientDual

open Set Topology

namespace FourierAN06.LCA

noncomputable section

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The subgroup of characters that are trivial on `H`. -/
def annihilator (H : Subgroup G) : Subgroup (PontryaginDual G) :=
  QuotientDualSpec.annihilator H

@[simp] theorem mem_annihilator {H : Subgroup G} {χ : PontryaginDual G} :
    χ ∈ annihilator H ↔ ∀ x ∈ H, χ x = 1 :=
  Iff.rfl

/-- The canonical continuous homomorphism to the quotient group. -/
def quotientProjection (H : Subgroup G) : G →ₜ* (G ⧸ H) :=
  QuotientDualSpec.quotientProjection H

@[simp] theorem quotientProjection_apply (H : Subgroup G) (x : G) :
    quotientProjection H x = QuotientGroup.mk x :=
  rfl

/-- The annihilator is closed in the compact-open topology. -/
theorem annihilator_closed [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (_hH : IsClosed (H : Set G)) :
    IsClosed (annihilator H : Set (PontryaginDual G)) := by
  have heq : (annihilator H : Set (PontryaginDual G)) =
      ⋂ x : H, {χ : PontryaginDual G | χ (x : G) = 1} := by
    ext χ
    change (∀ x ∈ H, χ x = 1) ↔ χ ∈ ⋂ x : H, {ψ : PontryaginDual G | ψ (x : G) = 1}
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [heq]
  exact isClosed_iInter fun x => isClosed_eq
    (show Continuous (fun χ : G →ₜ* Circle => χ (x : G)) from continuous_eval_const (x : G))
    continuous_const

variable [IsTopologicalGroup G]

theorem quotient_properties [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    T2Space (G ⧸ H) ∧ LocallyCompactSpace (G ⧸ H) ∧
      Continuous (quotientProjection H) ∧ IsOpenMap (quotientProjection H) :=
  ⟨inferInstance, inferInstance, (quotientProjection H).continuous,
    QuotientGroup.isOpenMap_coe⟩

/-- A compact set of cosets is the image of a compact set of representatives. -/
theorem quotient_compact_lift [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (K : Set (G ⧸ H)) (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧ quotientProjection H '' L = K := by
  classical
  have hp : IsOpenQuotientMap (quotientProjection H) := QuotientGroup.isOpenQuotientMap_mk
  choose representative hrep using hp.surjective
  choose C hC hCn using fun q => exists_compact_mem_nhds (representative q)
  have himage (q : G ⧸ H) : quotientProjection H '' C q ∈ 𝓝 q := by
    simpa only [hrep q] using hp.isOpenMap.image_mem_nhds (hCn q)
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover (fun q => quotientProjection H '' C q)
    (fun q _ => himage q)
  let L : Set G := ⋃ q ∈ s, C q
  have hL : IsCompact L := s.isCompact_biUnion fun q _ => hC q
  have hKL : K ⊆ quotientProjection H '' L := by
    simpa only [L, image_iUnion] using hs
  refine ⟨L ∩ (quotientProjection H) ⁻¹' K,
    hL.inter_right (hK.isClosed.preimage hp.continuous), ?_⟩
  rw [image_inter_preimage, inter_eq_right.mpr hKL]

/-- The quotient character obtained by descending a character trivial on `H`. -/
def descendCharacter {H : Subgroup G} (χ : annihilator H) : PontryaginDual (G ⧸ H) :=
  let ψ : G →ₜ* Circle := χ.val
  let φ := QuotientGroup.lift H ψ.toMonoidHom (mem_annihilator.mp χ.property)
  { toMonoidHom := φ
    continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ψ.continuous }

@[simp] theorem descendCharacter_mk {H : Subgroup G} (χ : annihilator H) (x : G) :
    descendCharacter χ (QuotientGroup.mk x) = (χ : PontryaginDual G) x :=
  rfl

/-- Pullback along the quotient projection, with codomain restricted to the annihilator. -/
def quotientDualPullback (H : Subgroup G) : PontryaginDual (G ⧸ H) →ₜ* annihilator H := by
  let f := PontryaginDual.map (quotientProjection H)
  have h (χ : PontryaginDual (G ⧸ H)) : f χ ∈ annihilator H := by
    intro x hx
    change PontryaginDual.map (quotientProjection H) χ x = 1
    rw [PontryaginDual.map_apply, quotientProjection_apply, (QuotientGroup.eq_one_iff x).mpr hx,
      map_one]
  exact ⟨f.toMonoidHom.codRestrict (annihilator H) h, f.continuous.subtype_mk h⟩

private theorem continuous_descendCharacter [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Continuous (descendCharacter (H := H)) := by
  apply (ContinuousMonoidHom.isInducing_toContinuousMap (G ⧸ H) Circle).continuous_iff.mpr
  apply ContinuousMap.continuous_compactOpen.mpr
  intro K hK U hU
  obtain ⟨L, hL, rfl⟩ := quotient_compact_lift H hH K hK
  change IsOpen {χ : annihilator H |
    MapsTo (descendCharacter χ) (quotientProjection H '' L) U}
  simp only [mapsTo_image_iff]
  exact ((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
    continuous_subtype_val).isOpen_preimage _ (ContinuousMap.isOpen_setOfPred_mapsTo hL hU)

/-- The continuous group isomorphism from the quotient dual onto the annihilator. -/
def quotientDualEquiv [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    PontryaginDual (G ⧸ H) ≃ₜ* annihilator H where
  toFun := quotientDualPullback H
  invFun := descendCharacter
  left_inv χ := by
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  right_inv χ := Subtype.ext (PontryaginDual.ext fun _ => rfl)
  map_mul' := map_mul (quotientDualPullback H)
  continuous_toFun := (quotientDualPullback H).continuous
  continuous_invFun := continuous_descendCharacter H hH

@[simp] theorem quotientDualEquiv_apply [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (χ : PontryaginDual (G ⧸ H)) :
    (quotientDualEquiv H hH χ : PontryaginDual G) =
      PontryaginDual.map (quotientProjection H) χ :=
  rfl

theorem quotient_duality [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ e : PontryaginDual (G ⧸ H) ≃ₜ* annihilator H,
      ∀ χ, (e χ : PontryaginDual G) = PontryaginDual.map (quotientProjection H) χ :=
  ⟨quotientDualEquiv H hH, quotientDualEquiv_apply H hH⟩

end

end FourierAN06.LCA

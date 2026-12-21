import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.InjectiveDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI

open Function Set
open scoped ContDiff Manifold Pointwise

namespace GeoEleven.D02.LeviImage

open Specs.GeoEleven TangentLie LieGroups

private theorem image_intersection {U G S : Type*} [Group U] [Group G] [Group S]
    (π : U →* G) (p : U →* S) (i : S →* U) (hi : RightInverse i p) :
    p.ker.map π ⊓ (π.comp i).range = (π.ker.map p).map (π.comp i) := by
  ext g
  constructor
  · rintro ⟨⟨r, hr, e⟩, ⟨s, rfl⟩⟩
    change p r = 1 at hr
    change π r = π (i s) at e
    refine ⟨s, ⟨r⁻¹ * i s, ?_, by simp [hr, hi s]⟩, rfl⟩
    change π (r⁻¹ * i s) = 1
    simp [e]
  · rintro ⟨s, ⟨γ, hγ, rfl⟩, rfl⟩
    change π γ = 1 at hγ
    refine ⟨⟨i (p γ) * γ⁻¹, ?_, ?_⟩, ⟨p γ, rfl⟩⟩
    · change p (i (p γ) * γ⁻¹) = 1
      simp [hi (p γ)]
    · change π (i (p γ) * γ⁻¹) = π (i (p γ))
      simp [hγ]

set_option maxHeartbeats 1000000 in
theorem leviImage : Specs.GeoEleven.D02.LeviImage.leviImageType := by
  intro E U G F S _ _ _
    _ _ _ _ _ _ _
    _ _ _ _ _ _ _
    _ _ _
    _ _ _ _ _ _ _ _
    I J π p i L D m hcover hπ hdisc hcentral hsplit hemb hD hm f K Q q RG SG Δ
  let := tangentLieRingValue (E := E) (G := U)
  let := tangentLieAlgebraValue (E := E) (G := U)
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  let := tangentLieRingValue (E := F) (G := S)
  let := tangentLieAlgebraValue (E := F) (G := S)
  have hi : ContMDiff J I ∞ i := hemb.1.1
  have hΔ : Δ ≤ Subgroup.center S := by
    rintro s ⟨u, hu, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro t
    simpa only [map_mul, hsplit t] using
      congrArg p (Subgroup.mem_center_iff.mp (hcentral hu) (i t))
  have hK : K ≤ Subgroup.center S := by
    intro s hs
    exact hΔ ⟨i s, hs, hsplit s⟩
  have hKd : IsDiscrete (K : Set S) := by
    have hΓd : IsDiscrete (π.ker : Set U) := isDiscrete_iff_discreteTopology.mpr hdisc
    exact hΓd.preimage hi.continuous.continuousOn hemb.2.injective
  have hprod : (RG : Set G) * (SG : Set G) = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨u, rfl⟩ := hcover.1.2.1 g
    refine ⟨π (u * (i (p u))⁻¹), ⟨_, ?_, rfl⟩, f (p u), ⟨p u, rfl⟩, ?_⟩
    · change p (u * (i (p u))⁻¹) = 1
      simp [hsplit (p u)]
    · change π (u * (i (p u))⁻¹) * π (i (p u)) = π u
      rw [← map_mul, inv_mul_cancel_right]
  have hinter : RG ⊓ SG = Δ.map f := image_intersection π p i hsplit
  refine ⟨hprod, hinter, ?_⟩
  obtain ⟨_, tQ, scQ, B, cQ, mQ, lQ, hq, _, hsurj, hqloc, d, hd⟩ :=
    discreteCentralQuotient (E := F) K hK hKd
  let := tQ
  let := scQ
  let := cQ
  let := mQ
  let := lQ
  let M := 𝓘(ℝ, B)
  let := tangentLieRingValue (E := B) (G := Q)
  let := tangentLieAlgebraValue (E := B) (G := Q)
  let : ConnectedSpace Q := hsurj.connectedSpace hq.continuous
  let j₀ : Q →* G := QuotientGroup.kerLift f
  have hj₀ : j₀.comp q = f := MonoidHom.ext (QuotientGroup.kerLift_mk f)
  have hjq : (j₀ : Q → G) ∘ (q : S → Q) = f := congrArg DFunLike.coe hj₀
  have hf : ContMDiff J I ∞ f := hπ.contMDiff.comp hi
  have hj : ContMDiff M I ∞ j₀ :=
    (surjectiveSubmersion_contMDiff_iff
      (p := (q : S → Q)) ⟨hq, fun x => (hqloc.isInvertible_mfderiv (by simp) x).surjective⟩
      hsurj (j₀ : Q → G)).2 (hjq.symm ▸ hf)
  have hjinj : Injective j₀ := QuotientGroup.kerLift_injective f
  let j : ImmersedSubgroup.Inclusion B Q E G :=
    ⟨j₀, hjinj, hj, InjectiveDifferential.injective_mfderiv_of_injective j₀ hj hjinj⟩
  have hrange : j₀.range = SG := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := hsurj x
      exact ⟨s, (congrFun hjq s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨q s, congrFun hjq s⟩
  have hz : (RG ⊓ SG).comap j₀ ≤ Subgroup.center Q := by
    intro x hx
    change j₀ x ∈ RG ⊓ SG at hx
    rw [hinter] at hx
    obtain ⟨s, hs, h⟩ := hx
    have hx' : q s = x := hjinj ((congrFun hjq s).trans h)
    rw [← hx', Subgroup.mem_center_iff]
    intro y
    obtain ⟨t, rfl⟩ := hsurj y
    exact (map_mul q t s).symm.trans
      ((congrArg q (Subgroup.mem_center_iff.mp (hΔ hs) t)).trans (map_mul q s t))
  have hdf (v : GroupLieAlgebra J S) :
      groupHomDifferentialValue (E := F) (F := E) f v = (m v : GroupLieAlgebra I G) := by
    rw [show groupHomDifferentialValue (E := F) (F := E) f =
      (groupHomDifferentialValue (E := E) (F := E) π).comp
        (groupHomDifferentialValue (E := F) (F := E) i) from
      groupHomDifferential_comp i π hi hπ.contMDiff]
    exact (hD _).symm.trans (hm v)
  have hdj (v : GroupLieAlgebra J S) :
      groupHomDifferentialValue (E := B) (F := E) j₀ (d v) = (m v : GroupLieAlgebra I G) := by
    rw [hd]
    have hcomp := groupHomDifferential_comp q j₀ hq hj
    rw [hj₀] at hcomp
    exact (DFunLike.congr_fun hcomp v).symm.trans (hdf v)
  have halg : ImmersedSubgroup.algebraImageValue j = L.toSubmodule := by
    ext w
    change (∃ v : GroupLieAlgebra M Q, groupHomDifferentialValue j₀ v = w) ↔ w ∈ L
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨s, rfl⟩ := d.surjective v
      exact (hdj s).symm ▸ (m s).property
    · intro hw
      obtain ⟨s, hs⟩ := m.surjective ⟨w, hw⟩
      exact ⟨d s, (hdj s).trans (congrArg Subtype.val hs)⟩
  refine ⟨tQ, scQ, inferInstance, B, cQ, mQ, lQ, hqloc, j, hj₀, hrange, hz, halg, ?_⟩
  intro A H _ _ _ _ _ _ _ _ _ _ _ k hk
  exact GeoEleven.LieI.connectedImmersedSubgroup_unique j k (halg.trans hk.symm)

end GeoEleven.D02.LeviImage

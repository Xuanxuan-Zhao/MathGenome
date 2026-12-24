import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Lag
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs

open Filter

noncomputable section

namespace YeChenII

@[inherit_doc LagSpec.affineLagChart]
abbrev affineLagChart : LagSpec.affineLagChart_type := LagSpec.affineLagChart

@[inherit_doc LagSpec.affineLagIterate]
abbrev affineLagIterate : LagSpec.affineLagIterate_type := @LagSpec.affineLagIterate

@[inherit_doc LagSpec.affineLagReturn]
abbrev affineLagReturn : LagSpec.affineLagReturn_type := @LagSpec.affineLagReturn

@[inherit_doc LagSpec.AffineLagHypotheses]
abbrev AffineLagHypotheses : LagSpec.AffineLagHypotheses_type := @LagSpec.AffineLagHypotheses

@[inherit_doc LagSpec.IsProperTime]
abbrev IsProperTime : LagSpec.IsProperTime_type := LagSpec.IsProperTime

@[inherit_doc LagSpec.ProperTimeJoins]
abbrev ProperTimeJoins : LagSpec.ProperTimeJoins_type := @LagSpec.ProperTimeJoins

@[inherit_doc LagSpec.NoProperJoinsOnDisks]
abbrev NoProperJoinsOnDisks : LagSpec.NoProperJoinsOnDisks_type := @LagSpec.NoProperJoinsOnDisks

@[inherit_doc LagSpec.NearDiagonalSeparation]
abbrev NearDiagonalSeparation : LagSpec.NearDiagonalSeparation_type := @LagSpec.NearDiagonalSeparation

@[simp] theorem affineLagChart_finite : LagSpec.affineLagChart_finite_type := by
  intro y s hs u
  rfl

@[simp] theorem affineLagChart_infty : LagSpec.affineLagChart_infty_type := by
  intro y s hs
  rfl

theorem properTimeJoins_affine_iff : LagSpec.properTimeJoins_affine_iff_type := by
  intro d f y s hs p i u v
  let A := affineLagChart y s hs
  change (IsProperTime p i ∧ u ∈ Set.univ ∧ v ∈ Set.univ ∧
      RatdefsSpec.ratIterate f i (A (DiskSpec.sphereFinite u)) = A (DiskSpec.sphereFinite v)) ↔
    (IsProperTime p i ∧
      A.symm (RatdefsSpec.ratIterate f i (A (DiskSpec.sphereFinite u))) = DiskSpec.sphereFinite v)
  simp only [Set.mem_univ, true_and, Equiv.symm_apply_eq]

theorem nearDiagonalSeparation_affine_iff : LagSpec.nearDiagonalSeparation_affine_iff_type := by
  intro ι d l f y s hs p
  constructor
  · intro h K hK
    obtain ⟨δ, hδ, h⟩ := h K hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h] with n hn
    intro i u hu hi
    change (affineLagIterate f (affineLagChart (y n) (s n) (hs n)) i
      (DiskSpec.sphereFinite u)).elim True (fun v => δ ≤ ‖v - u‖)
    cases hv : affineLagIterate f (affineLagChart (y n) (s n) (hs n)) i
        (DiskSpec.sphereFinite u) using OnePoint.rec with
    | infty => exact True.intro
    | coe v =>
      exact hn i u v hu
        ((properTimeJoins_affine_iff f (y n) (s n) (hs n) (p n) i u v).2 ⟨hi, hv⟩)
  · intro h K hK
    obtain ⟨δ, hδ, h⟩ := h K hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h] with n hn
    intro i u v hu hJoin
    obtain ⟨hi, hv⟩ := (properTimeJoins_affine_iff f (y n) (s n) (hs n) (p n) i u v).1 hJoin
    have hsep := hn i u hu hi
    rw [hv] at hsep
    exact hsep

end YeChenII

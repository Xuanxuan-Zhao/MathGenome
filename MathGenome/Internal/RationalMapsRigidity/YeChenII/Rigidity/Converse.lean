import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Converse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDescend
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFourier
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set

namespace YeChenII

open FieldSpec (BoundedSphereCoefficients)
open private aeEq_of_preimage bounded_ae from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDescend
open private flatArea_projection_null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar

theorem flexiblePresentation_juliaFields : ConverseSpec.flexiblePresentation_juliaFields_type := by
  intro d hd f p
  have hJ := flexibleLattes_juliaSet_eq_univ (f := f) ⟨p⟩
  have hF : DynSpec.fatouSet f = ∅ := by
    have h : (DynSpec.fatouSet f)ᶜ = univ := hJ
    simpa only [compl_compl, compl_univ] using congrArg (fun U : Set S => Uᶜ) h
  let : DiscreteTopology p.lattice.carrier.toAddSubgroup := p.lattice.discrete
  let : BorelSpace (FlatTorus p.lattice) := QuotientAddGroup.borelSpace
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis p.lattice
  obtain ⟨pull, desc, hpull, hplane, hconst, hinvariant, hcomm⟩ := flatBeltramiDescent p b hb
  let ν := flatArea p.lattice b hb
  let H := p.projection ∘ flatProjection p.lattice
  have hdescPlane (c : ℂ) :
      planeSphereBeltramiPull H (desc c) =ᵐ[planeArea] fun _ => c := by
    have hq : QuasiMeasurePreserving (flatProjection p.lattice) planeArea ν := by
      refine ⟨(flatProjection_covering p.lattice).continuous.measurable, ?_⟩
      refine Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_
      rw [Measure.map_apply (flatProjection_covering p.lattice).continuous.measurable hA]
      exact (flatArea_projection_null_iff p.lattice b hb A hA).mp hnull
    exact (hplane (desc c)).symm.trans (hq.ae (hconst c))
  have hdescMem (c : ℂ) : desc c ∈ juliaFieldSubspace hd f := by
    apply (mem_juliaFieldSubspace hd f (desc c)).mpr
    refine ⟨?_, hinvariant c, ?_⟩
    · simpa only [Measure.restrict_univ] using bounded_ae (desc c)
    · change ∀ᵐ x ∂DiskSpec.sphericalArea.restrict (DynSpec.fatouSet f), desc c x = 0
      simp [hF]
  let D := desc.codRestrict (juliaFieldSubspace hd f) hdescMem
  have hD : Function.Bijective D := by
    constructor
    · intro c c' h
      have hcc : desc c = desc c' := congrArg Subtype.val h
      have hEq := hdescPlane c
      rw [hcc] at hEq
      have : (ae planeArea).NeBot := (inferInstance : (ae (volume : Measure ℂ)).NeBot)
      obtain ⟨_, hz⟩ := (hEq.symm.trans (hdescPlane c')).exists
      exact hz
    · intro v
      have hv := (mem_juliaFieldSubspace hd f v.val).mp v.property
      obtain ⟨w, hw, hwAffine⟩ := hcomm v.val
      have hwv : w = v.val := Lp.ext (hw.trans hv.2.1)
      rw [hwv] at hwAffine
      have hm := p.m_ge_two
      have hnat : 2 ≤ p.m.toNat := by omega
      have hmCast : (p.m.toNat : ℤ) = p.m := Int.toNat_of_nonneg (by omega)
      have hAffine : ClTorsionSpec.flatAffine p.lattice p.m.toNat p.beta =
          fun u : FlatTorus p.lattice => p.m • u + p.beta := by
        funext u
        simpa only [ClTorsionSpec.flatAffine, natCast_zsmul] using
          congrArg (fun n : ℤ => n • u + p.beta) hmCast
      obtain ⟨c, hc⟩ := flatAffine_ae_constant p.lattice b hb p.m.toNat hnat
        p.beta p.beta_two_torsion (pull v.val) (Lp.memLp (pull v.val))
        (by rw [hAffine]; exact hwAffine)
      refine ⟨c, Subtype.ext ?_⟩
      exact hpull (Lp.ext ((hconst c).trans hc.symm))
  let e := LinearEquiv.ofBijective D hD
  refine ⟨hJ, e, fun c v => ⟨?_, ?_⟩⟩
  · intro hv
    change desc c = v
    apply hpull
    apply Lp.ext
    apply aeEq_of_preimage (g := flatProjection p.lattice)
      (pull (desc c)).val.measurable (pull v).val.measurable
      (fun A hA => (flatArea_projection_null_iff p.lattice b hb A hA).mpr)
    exact (hplane (desc c)).trans ((hdescPlane c).trans (hv.symm.trans (hplane v).symm))
  · intro hv
    change desc c = v at hv
    rw [← hv]
    exact hdescPlane c

theorem flexibleLattes_juliaField_finrank : ConverseSpec.flexibleLattes_juliaField_finrank_type := by
  intro d hd f hf
  obtain ⟨p⟩ := hf
  obtain ⟨_, e, _⟩ := flexiblePresentation_juliaFields hd p
  rw [← e.finrank_eq, Module.finrank_self]

end YeChenII

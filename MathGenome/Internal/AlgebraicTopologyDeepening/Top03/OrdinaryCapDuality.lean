import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CapCochain
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrdinaryCapDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality

/-! Comparison of ordinary cap by a fundamental cycle with compact-support duality. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Top03Specs.CapCochain (ChainsOf CochainsOf)
open Top03.CapCochain (capCochainMap capHomologyMap capHomologyMap_represents regradedHomologyIso)
open P202Specs.PoincareDuality (forgetSupport)

namespace Top03.OrdinaryCapDuality

universe u

theorem capCochainMap_quasiIso :
    Top03Specs.OrdinaryCapDuality.capCochainMap_quasiIso_type.{u} := by
  intro n M _ A o hcompact z hz
  let X := TopCat.of M
  let d := P202.CompactSupport.dualityData ℤ
  obtain ⟨hforget, μ, hμ, hrep⟩ :=
    P202.PoincareDuality.compactIdentification ℤ d n M A o hcompact
  have hfund := (P202.CompactOrientation.ordinaryFundamentalClass ℤ n M A o hcompact).2
  have hzμ : (ChainsOf X).homologyπ (n : ℤ) z = μ := hfund.unique hz hμ
  have hdual := P202.PoincareDuality.duality ℤ d n M A o
  change QuasiIso (capCochainMap X (n : ℤ) z)
  rw [quasiIso_iff]
  intro p
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases p with
  | negSucc k =>
    have hp : (Int.negSucc k : ℤ) < 0 := Int.negSucc_lt_zero k
    have hsource : IsZero ((CochainsOf X).homology (Int.negSucc k)) :=
      ((P202.CohomologyPairs.negative ℤ ℤ).1 X _ hp).2
    have htarget :=
      P202.PoincareDuality.aboveDimension ℤ n M A o ((n : ℤ) - Int.negSucc k) (by omega)
    exact hsource.isIso
      (htarget.of_iso (regradedHomologyIso (n : ℤ) (ChainsOf X) (Int.negSucc k))) _
  | ofNat k =>
    let e := LinearEquiv.ofBijective (forgetSupport ℤ M (k : ℤ)) (hforget (k : ℤ))
    have hcompare (x : (CochainsOf X).homology (k : ℤ)) :
        capHomologyMap X (n : ℤ) z (k : ℤ) x = d.D n M A o (k : ℤ) (e.symm x) := by
      obtain ⟨a, rfl⟩ :=
        (ModuleCat.epi_iff_surjective ((CochainsOf X).homologyπ (k : ℤ))).1 inferInstance x
      obtain ⟨b, hb, hcap⟩ := capHomologyMap_represents X (n : ℤ) z k a
      obtain ⟨w, hw, hclass⟩ := hrep k a z hzμ
      have hbw : b = w :=
        (ModuleCat.mono_iff_injective ((ChainsOf X).iCycles ((n : ℤ) - (k : ℤ)))).1
          inferInstance (hb.trans hw.symm)
      rw [hbw] at hcap
      exact hcap.trans hclass.symm
    have hbij : Function.Bijective (capHomologyMap X (n : ℤ) z (k : ℤ)) := by
      rw [funext hcompare]
      exact (hdual (k : ℤ)).comp e.symm.bijective
    rw [← isIso_comp_right_iff _ (regradedHomologyIso (n : ℤ) (ChainsOf X) (k : ℤ)).hom]
    exact (ConcreteCategory.isIso_iff_bijective (capHomologyMap X (n : ℤ) z (k : ℤ))).2 hbij

end Top03.OrdinaryCapDuality

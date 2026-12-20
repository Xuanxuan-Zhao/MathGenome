import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoIVP
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AffineGeodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

set_option autoImplicit false

namespace Geo0702.Causal.PseudoIVP

open Specs.Geo0702.Causal.PseudoIVP
open Specs.Geo0702.Causal.Conventions (IsCausal)
open P202.GeodesicData (Phase)

universe u

theorem levi_civita : LeviCivitaType.{u} := by
  intro n M inst S g
  obtain ⟨C, hC, hUnique⟩ := PseudoConnection.exists_unique g.toPseudoMetric
  refine ⟨C, (PseudoConnection.compatibility _ _).mp hC, ?_⟩
  intro D hD
  exact hUnique D ((PseudoConnection.compatibility _ _).mpr hD)

theorem koszul_formula : KoszulType.{u} := by
  intro n M inst S g C hC
  exact PseudoConnection.koszul_formula g.toPseudoMetric C hC

theorem parallel_transport_preserves_metric : ParallelTransportType.{u} := by
  intro n M inst S g C hC a b γ s t x y
  exact Geo0702.parallelTransportAt_pairing C g.toPseudoMetric.form g.toPseudoMetric.smooth
    ((PseudoConnection.compatibility _ _).mp hC).2 γ s t x y

theorem maximal_geodesic_flow : MaximalGeodesicFlowType.{u} := by
  intro n M inst S g C hC
  obtain ⟨F, hF, hOpen, hSmooth⟩ := AffineGeodesics.maximal_flow S C
  exact ⟨F, hF, hOpen, hSmooth, fun w J r hr =>
    AffineGeodesics.maximal_unique C w (F.interval w) J (F.curve w) r (hF w) hr⟩

theorem geodesic_constant_pairing : ConstantVelocityPairingType.{u} := by
  intro n M inst S g C hC
  exact PairingAlongMaps.constant_pairing g.toPseudoMetric C hC

theorem geodesic_time_direction : TimeDirectionType.{u} := by
  intro n M inst S g o C hC I q hq hNonconstant s hs hqNonpos
  have hVelocity : (q s).2 ≠ 0 := by
    intro hZero
    have hConstant := AffineGeodesics.zero_velocity C I q hq s hs hZero
    apply hNonconstant
    refine ⟨(q s).1, ?_⟩
    intro t ht
    have hPosition := congrArg (fun z : Phase S => z.1) (hConstant ht)
    exact hPosition
  have hCausal : IsCausal g.toPseudoMetric (q s).2 := by
    rcases lt_or_eq_of_le hqNonpos with hneg | hzero
    · exact Or.inl ⟨hVelocity, hneg⟩
    · exact Or.inr ⟨hVelocity, hzero⟩
  exact AffineGeodesics.causal_direction o C hC I q hq s hs hCausal

end Geo0702.Causal.PseudoIVP

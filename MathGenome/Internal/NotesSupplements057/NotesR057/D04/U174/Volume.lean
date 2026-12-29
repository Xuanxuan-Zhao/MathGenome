import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U174.Volume
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Geometry
import MathGenome.Internal.MultivariableAnalysis.D04.C12.GaussDivergenceTheorem

/-! R057-D04-174 and R057-D04-176. Mixed pieces in ambient dimension d+1. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C12.RegularDomainRiemannManifoldBridge.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open NotesR057.D04.U173
open D04.Gauss

namespace NotesR057.D04.U174

private lemma standard_orientation {d : ℕ} {O K M : Set (E (d+1))}
    (p : MixedPiece d (d+1) O) (o : PositiveManifoldOrientation 1 (d+1) M)
    (R : PieceRepresentation K M o O) (hM : M = p.regular)
    (hr : p.Represents o R) (hp : StandardPiece p) : IsAmbientOrientation o := by
  cases p with
  | inl a =>
    obtain ⟨_, _, _, hm, c, hs, hf, hsign, _⟩ := hr
    apply ambientOrientation_of_positive_chart o c
    · intro x
      obtain ⟨u, hu, he⟩ := show x.val ∈ cellExtension a '' interior (cube (d+1)) from
        hm ▸ x.property
      exact ⟨⟨u, hs.symm ▸ hu⟩, (congrFun hf u).trans he⟩
    · exact fun u => hsign u u.property
    · intro u
      rw [cell_chart_differential a c hs hf u]
      exact hp u (interior_subset (hs ▸ u.property))
  | inr m =>
    change M = m.carrier at hM
    subst M
    have ho : o = m.orientation := eq_of_heq hr.1
    rw [ho]
    exact hp

theorem mixed_ambient_orientation : mixed_ambient_orientationType := by
  intro d O ι _ p D e hD hp i
  exact standard_orientation (p (e i)) _ (D.representation i)
    (hD.2.2 i).2.1 (hD.2.2 i).2.2.1 (hp (e i))

theorem mixed_volume : mixed_volumeType := by
  intro d O hO ι _ p ha hp hover
  obtain ⟨D, e, hD, _, hint⟩ := mixed_geometry le_rfl hO p ha hover
  have hpos := mixed_ambient_orientation hD hp
  refine ⟨D, e, hD, hpos, ?_⟩
  intro f hf
  obtain ⟨hJ, hi, heq⟩ := geometric_volume_riemann D hpos f hO hf
  obtain ⟨hex, hsum, _⟩ := hint _ (scalar_volume_C0 hO f hf)
  obtain ⟨hi', he⟩ := D04.GeometricPatches.region_domain_congr hD.1 f
  exact ⟨hD.1 ▸ hJ, hi'.mp hi, he.symm.trans heq.symm, hex, hsum⟩

end NotesR057.D04.U174

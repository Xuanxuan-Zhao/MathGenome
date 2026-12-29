import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U177.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Directed
import MathGenome.Internal.MultivariableAnalysis.D04.C12.ClassicalSurfaceStokes

import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U177.Arcs
/-! R057-D04-177. Apply the work form to the common mixed chain. -/
noncomputable section
open Set
open scoped RealInnerProductSpace Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C06.DarbouxIntegral.Model (carrier intervalBox scalarPoint)
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C09.PathsLength.Model
open Specs.D04.C09.LineIntegrals.Model
open Specs.D04.C10.AreaIntegral.Model (fluxIntegral)
open Specs.D04.C10.SurfaceAssembly.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U177.Main
open D04.ClassicalSurfaceStokes

namespace NotesR057.D04.U177.Main

private lemma bulk {O : Set (E 3)} (F : E 3 → E 3) (hO : IsOpen O) (hF : CrOn 1 O F)
    (p : Piece 1 O) (N : NormalData p.body) (v : ℝ) (hv : HasBulkIntegral p (alpha F) v) :
    curlFlux F p.body N = v := by
  rcases p with ⟨c | M, k, face, induced⟩
  · exact (cell_flux_geometric c (curl F) (curl_continuousOn O hO F hF)).symm.trans
      ((cell_curl_value c F hO hF).symm.trans hv.2)
  · change HasPositiveIntegral M.orientation
      (tangentRestriction 1 2 M.carrier (exteriorDerivative (alpha F))) v at hv
    rw [tangent_curl_bridge O F hO M.subset_domain hF] at hv
    change {n : UnitNormalField M.carrier // NormalCompatible n M.orientation} at N
    exact flux_value_of_integral N.val M.orientation N.property M.compact _
      (((curl_continuousOn O hO F hF).mono M.subset_domain).domRestrict) v hv

private lemma continuous_work {O : Set (E 3)} (F : E 3 → E 3)
    (hO : IsOpen O) (hF : CrOn 1 O F) : IsCrForm (some 0) O (alpha F) :=
  D04.Dictionary.alpha_isCr 0 O F hO ((D04.crOn_iff_contDiffOn 1 O F hO).mp hF).continuousOn

private lemma density {O : Set (E 3)} (F : E 3 → E 3) (p : WeightedPatch 1 O) :
    (fun u : p.patch.region => weightedCoefficient p.patch p.weight (alpha F) u) =
      workDensity F p := by
  funext u
  exact congrArg (p.weight (p.patch.map u) * ·) (patch_work_coefficient p.patch F u)

theorem directed_conditional : directedType := by
  intro O m r P N a outer hm F hO hF
  obtain ⟨I, hI, hs⟩ := Directed.directed P a outer hm (alpha F)
    (D04.Dictionary.alpha_isCr 1 O F hO hF)
  refine ⟨?_, Eq.trans ?_ hs, ?_⟩
  · intro i
    rw [← density]
    exact Refine.integrable _ (continuous_work F hO hF) _
  · apply Finset.sum_congr rfl
    intro j _
    rw [bulk F hO hF (P j) (N j) (I j) (hI j)]
  · simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single]
    apply Finset.sum_congr rfl
    intro i _
    rw [← density]
    rfl

theorem geometric_conditional
    (geom : Specs.NotesR057.D04.U173.Main.geometric_stokesType) : geometricType := by
  intro O m P hO p hr hs
  obtain ⟨D, e, hd, _, _, h⟩ := geom hO P hr hs
  refine ⟨D, ⟨e, hd⟩, ?_⟩
  intro N r outer hm F hF
  obtain ⟨I, hI, he, ho⟩ := h outer hm (alpha F) (D04.Dictionary.alpha_isCr 1 O F hO hF)
  refine ⟨Eq.trans ?_ he, ho⟩
  exact Finset.sum_congr rfl fun j _ => bulk F hO hF (P j) (N j) (I j) (hI j).1

theorem paths_conditional (arcs : Specs.NotesR057.D04.U177.Arcs.refinedType) :
    pathsType := by
  intro O m r P N a outer hm F hO hF q s t γ d w z L hw hl hz href
  choose h he using fun j => arcs F hO hF (d j) (w j) (hw j) (L j) (z j)
    (hl j) (hz j) (.reindex (L j) (L j) (Equiv.refl _) (fun _ => rfl))
  refine ⟨h, ((directed_conditional P N a outer hm F hO hF).2.1.trans
    (Refine.invariant _ (continuous_work F hO hF) href).symm).trans ?_⟩
  simp only [chain, Fintype.sum_sigma, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [chain, map_sum] using he j

theorem tangent_conditional : tangentType := boundary_tangent_cross

end NotesR057.D04.U177.Main

theorem _root_.«NotesR057».«D04».«U177».«Main».«directed» : _root_.«Specs».«NotesR057».«D04».«U177».«Main».«directedType» :=
  @_root_.«NotesR057».«D04».«U177».«Main».«directed_conditional»
theorem _root_.«NotesR057».«D04».«U177».«Main».«geometric» : _root_.«Specs».«NotesR057».«D04».«U177».«Main».«geometricType» :=
  @_root_.«NotesR057».«D04».«U177».«Main».«geometric_conditional» (@_root_.«NotesR057».«D04».«U173».«Main».«geometric_stokes»)
theorem _root_.«NotesR057».«D04».«U177».«Main».«paths» : _root_.«Specs».«NotesR057».«D04».«U177».«Main».«pathsType» :=
  @_root_.«NotesR057».«D04».«U177».«Main».«paths_conditional» (@_root_.«NotesR057».«D04».«U177».«Arcs».«refined»)
theorem _root_.«NotesR057».«D04».«U177».«Main».«tangent» : _root_.«Specs».«NotesR057».«D04».«U177».«Main».«tangentType» :=
  @_root_.«NotesR057».«D04».«U177».«Main».«tangent_conditional»

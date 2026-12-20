import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Conventions
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoConnection
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoLeviCivita
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Geo0702.Causal.PseudoConnection

open Specs.Geo0702.Causal.PseudoConnection
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.GeodesicData P202.TorsionMetricData
open P202.LeviCivitaData (coordinateVector christoffel)
open P202.Geometry
open P202.Geometry.LeviCivita
  (coordinate_expansion coordinate_bracket_zero trivializationFrame_section
    trivializationFrame_coordinates scalarDerivative_of_germ)
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Geo0701.PseudoKoszul.Specs (koszulRHS)
open Filter
open scoped Matrix Topology

universe u

noncomputable section

def metricMatrix : MetricMatrixType.{u} := @Specs.Geo0702.Causal.PseudoConnection.metricMatrix

theorem bundleMetric : BundleMetricType.{u} := by
  intro n M inst S g index
  constructor
  · rintro ⟨hle, hdiag⟩
    let hfixed : Geo0702.FixedSignaturePseudoMetric (S₀ := S) index :=
      ⟨g, hle, fun p => ⟨hle, hdiag p⟩⟩
    exact ⟨Geo0702.IndefiniteMetric.ofPseudoMetric hfixed, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h.index_le_rank, fun p => (h.index p).2⟩

theorem compatibility : CompatibilityType.{u} := by
  intro n M inst S g C
  change IsLeviCivita g C ↔ P202.LeviCivitaData.IsTorsionFree C ∧
    Geo0702.IsMetricCompatible C g.form
  rfl

theorem exists_unique : ExistsUniqueType.{u} := Geo0701.PseudoLeviCivita.exists_unique

theorem koszul_formula : KoszulType.{u} := Geo0701.PseudoLeviCivita.koszul_formula

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem metricMatrix_det_ne_zero : MetricMatrixDetType.{u} := by
  intro n M inst S g c p
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame (tangentBundle S) c
  have hm : Specs.Geo0702.Causal.PseudoConnection.metricMatrix g c p.val =
      LinearMap.BilinForm.toMatrix (b.basis p) (g.form p.val) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, b.basis_eq, b.basis_eq]
    exact congrArg₂ (fun x y => g.form p.val x y) (trivializationFrame_section c i p)
      (trivializationFrame_section c j p) |>.symm
  rw [hm]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.basis p)).mp
    (g.nondegenerate p.val)

set_option maxHeartbeats 800000 in
private theorem coordinates_from_pairing (g : PseudoMetric S) (c : TangentIndex S)
    (p : (tangentBundle S).baseSet c) (v : TangentSpace S p.val) (k : Fin n) :
    ((tangentBundle S).fiberCoordinates c p.val p.property v) k =
      ∑ l : Fin n, (metricMatrix g c p.val)⁻¹ k l *
        g.form p.val v (coordinateVector c l p.val) := by
  let x := (tangentBundle S).fiberCoordinates c p.val p.property v
  let A := metricMatrix g c p.val
  have hmul : A *ᵥ x = fun l => g.form p.val v (coordinateVector c l p.val) := by
    funext l
    have h := congrArg (g.form p.val (coordinateVector c l p.val))
      (coordinate_expansion c p.val p.property v)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ j, A l j * x j) = _
    calc
      _ = ∑ j, x j * g.form p.val (coordinateVector c l p.val) (coordinateVector c j p.val) := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = g.form p.val (coordinateVector c l p.val) v := h
      _ = _ := g.symmetric p.val _ _
  have h := congrArg (fun y => A⁻¹ *ᵥ y) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
    (isUnit_iff_ne_zero.mpr (metricMatrix_det_ne_zero g c p)), Matrix.one_mulVec] at h
  exact congrFun h k

set_option maxHeartbeats 1600000 in
theorem christoffel_formula : ChristoffelType.{u} := by
  intro n M inst S g C hC c p k i j
  let B := tangentBundle S
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B c
  have hopen : IsOpen (B.baseSet c) :=
    B.trivialization_baseSet c ▸ (B.trivialization c).open_baseSet
  obtain ⟨e, he⟩ := ConnectionForms.local_frame_representative B b p
  have hcoord (r : Fin n) : ∀ᶠ q in 𝓝 p.val, (e r).val q = coordinateVector c r q := by
    filter_upwards [he r, hopen.mem_nhds p.property] with q hq hqc
    rw [hq, SmoothManifolds.SectionExtension.totalSection_of_mem _ q hqc]
    exact trivializationFrame_section c r ⟨q, hqc⟩
  have hat (r : Fin n) : (e r).val p.val = coordinateVector c r p.val :=
    (hcoord r).self_of_nhds
  have hbr (r s : Fin n) : (bracket (e r) (e s)).val p.val = 0 :=
    coordinate_bracket_zero c p.val p.property r s (e r) (e s) (hcoord r) (hcoord s)
  have hd (r s : Fin n) (v : TangentSpace S p.val) :
      scalarDerivative S (fun q => g.form q ((e r).val q) ((e s).val q)) p.val v =
        scalarDerivative S (fun q => metricMatrix g c q r s) p.val v := by
    let F : GlobalSmooth S := ⟨_, Geo0701.PseudoDuality.pairing_smooth g (e r) (e s)⟩
    apply scalarDerivative_of_germ _ F
    filter_upwards [hcoord r, hcoord s] with q hr hs
    change g.form q ((e r).val q) ((e s).val q) =
      g.form q (coordinateVector c r q) (coordinateVector c s q)
    rw [hr, hs]
  let v := (C.cov (e i) (e j)).val p.val
  have hlower (l : Fin n) :
      2 * g.form p.val v (coordinateVector c l p.val) =
        scalarDerivative S (fun q => metricMatrix g c q j l) p.val (coordinateVector c i p.val) +
        scalarDerivative S (fun q => metricMatrix g c q i l) p.val (coordinateVector c j p.val) -
        scalarDerivative S (fun q => metricMatrix g c q i j) p.val (coordinateVector c l p.val) := by
    have h := koszul_formula g C hC (e i) (e j) (e l) p.val
    unfold koszulRHS at h
    have hsymm : (fun q => g.form q ((e l).val q) ((e i).val q)) =
        fun q => g.form q ((e i).val q) ((e l).val q) :=
      funext fun q => g.symmetric q _ _
    rw [hsymm, hd j l, hd i l, hd i j, hbr j l, hbr l i, hbr i j, hat i, hat j, hat l] at h
    simpa only [v, map_zero, sub_zero, add_zero] using h
  have hder : pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j)) p.val =
      pointDerivative C (e j).val p.val :=
    (ConnectionForms.pointDerivative_congr B C (e j).val _ p.val
      ⟨e j, Eventually.of_forall (fun _ => rfl)⟩ (he j)).symm
  have hgamma : christoffel C c p k i j = (B.fiberCoordinates c p.val p.property v) k := by
    change (b.basis p).equivFun
        (pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j))
          p.val (coordinateVector c i p.val)) k = _
    rw [hder, ← hat i, ConnectionForms.pointDerivative_global B C (e j) p.val (e i)]
    exact congrFun (trivializationFrame_coordinates c p v) k
  change christoffel C c p k i j = (1 / 2 : ℝ) * ∑ l : Fin n,
    (metricMatrix g c p.val)⁻¹ k l *
      (scalarDerivative S (fun q => metricMatrix g c q j l) p.val (coordinateVector c i p.val) +
       scalarDerivative S (fun q => metricMatrix g c q i l) p.val (coordinateVector c j p.val) -
       scalarDerivative S (fun q => metricMatrix g c q i j) p.val (coordinateVector c l p.val))
  rw [hgamma, coordinates_from_pairing g c p v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← hlower l]
  ring

theorem geodesic_equation : GeodesicEquationType.{u} := by
  intro n M inst S C I q hq t ht c hp
  exact P202.Geometry.GeodesicIVP.coordinate_equation S C I q hq t ht c hp

theorem spray_exists : SprayType.{u} := Geo0701.C0105.spray_exists

end

end Geo0702.Causal.PseudoConnection

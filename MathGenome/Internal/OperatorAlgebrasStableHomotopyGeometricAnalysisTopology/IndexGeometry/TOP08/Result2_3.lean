import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

noncomputable section
namespace IndexGeometry.TOP08.Framed

abbrev Datum : Surgery.DatumType := @Surgery.Datum
abbrev core : Surgery.coreType := @Surgery.core
abbrev corePlane : Surgery.corePlaneType := @Surgery.corePlane
abbrev Normal : Surgery.NormalType := @Surgery.Normal
abbrev diskDerivative : Surgery.diskDerivativeType := @Surgery.diskDerivative
abbrev exterior : Surgery.exteriorType := @Surgery.exterior
abbrev Outgoing : Surgery.OutgoingType := @Surgery.Outgoing
abbrev Trace : Surgery.TraceType := @Surgery.Trace
abbrev keep : Surgery.keepType := @Surgery.keep
abbrev insertFace : Surgery.insertFaceType := @Surgery.insertFace
abbrev cylinder : Surgery.cylinderType := @Surgery.cylinder
abbrev block : Surgery.blockType := @Surgery.block
abbrev incoming : Surgery.incomingType := @Surgery.incoming
abbrev outgoingMap : Surgery.outgoingMapType := @Surgery.outgoingMap
abbrev coreDisk : Surgery.coreDiskType := @Surgery.coreDisk
abbrev cocoreDisk : Surgery.cocoreDiskType := @Surgery.cocoreDisk
abbrev beltSphere : Surgery.beltSphereType := @Surgery.beltSphere
abbrev Germs : Surgery.GermsType := @Surgery.Germs
abbrev tracePlots : Surgery.tracePlotsType := @Surgery.tracePlots
abbrev outgoingPlots : Surgery.outgoingPlotsType := @Surgery.outgoingPlots
abbrev Presentation : Surgery.PresentationType := @Surgery.Presentation

/-- The first summand of the derivative is tangent to the core.
Quotienting out this summand leaves precisely the disk coordinates. -/
theorem normalFrame : Surgery.normalFrameType := by
  intro M p q A x
  let e := Surgery.splitting A x
  constructor
  · intro v w h
    change Submodule.Quotient.mk (p := corePlane A x) (e (0,v)) =
      Submodule.Quotient.mk (e (0,w)) at h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq (corePlane A x)).mp h
    change e (u,0) = e (0,v) - e (0,w) at hu
    rw [← map_sub] at hu
    have hh : (0 : JointTopology.HandleData.V (q+1)) = v - w := congrArg Prod.snd (e.injective hu)
    exact sub_eq_zero.mp hh.symm
  · intro z
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (corePlane A x) z
    obtain ⟨⟨u,v⟩, rfl⟩ := e.surjective y
    refine ⟨v, ?_⟩
    change Submodule.Quotient.mk (p := corePlane A x) (e (0,v)) =
      Submodule.Quotient.mk (e (u,v))
    apply (Submodule.Quotient.eq (corePlane A x)).mpr
    refine ⟨-u, ?_⟩
    change e (-u,0) = e (0,v) - e (u,v)
    rw [← map_sub]
    simp

open scoped Manifold Topology
open JointTopology.HandleData
variable {M : Geometry.Space} {p q : ℕ} (A : Datum M p q) (x : Surgery.S p)

/-- Compare the horizontal part used in the normal quotient with
the intrinsic derivative of the restricted map. -/
theorem coreDerivative (v : V p) :
    mfderiv 𝓘(ℝ, V p) M.model (core A) x v = Surgery.splitting A x (v,0) := by
  let f := Surgery.extend (M := M) A.a
  have h : Surgery.cut p q ∈ 𝓝 (x, (0 : V (q+1))) := by
    have hc : Continuous (fun z : Surgery.S p × V (q+1) => ‖z.2‖) := continuous_snd.norm
    have ho : IsOpen {z : Surgery.S p × V (q+1) | ‖z.2‖ < 1} := isOpen_lt hc continuous_const
    exact Filter.mem_of_superset (ho.mem_nhds (by simp))
      (fun z hz => show ‖z.2‖ ≤ 1 from le_of_lt hz)
  have hd : MDifferentiableAt (Surgery.model p q) M.model f (x,0) :=
    (A.smooth.contMDiffAt h).mdifferentiableAt (by simp)
  have hcore : core A = f ∘ (fun y : Surgery.S p => (y,(0 : V (q+1)))) := by
    funext y
    simp [f, Surgery.extend, core, Surgery.core, Surgery.center]
  change mfderiv 𝓘(ℝ, V p) M.model (core A) x v =
    mfderivWithin (Surgery.model p q) M.model f (Surgery.cut p q) (x,0) (v,0)
  rw [mfderivWithin_of_mem_nhds h, hcore]
  have hi : MDifferentiableAt 𝓘(ℝ, V p) (Surgery.model p q)
      (fun y : Surgery.S p => (y,(0 : V (q+1)))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  rw [mfderiv_comp x hd hi, mfderiv_prod_left]
  rfl

def normalEquiv : V (q+1) ≃ₗ[ℝ] Normal A x :=
  LinearEquiv.ofBijective (diskDerivative A x) (normalFrame A x)

end IndexGeometry.TOP08.Framed

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.RelativeExcision.Specs
open KTheoryFoundations.TopologyModelSpec (PiSucc piSuccMap fiberBasepoint IsWeakEquivalence)
open KTheoryFoundations.FiberGroups
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05
open Spaces SpaceBridge FreudenthalSpec
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private kified forgetKification forgetKification_weakEquivalence from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
open private homotopyEquivalence_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

namespace Freudenthal
variable {X Y : BasedSpace.{u}}

theorem forgetWeak (X : BasedSpace.{u}) : IsWeakEquivalence (forgetKification X).hom :=
  (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr (forgetKification_weakEquivalence X)

theorem fiberConnected (j : Maps X Y) (c : ℕ) (hx : PathConnectedSpace X)
    (inj : ∀ n, n+1 ≤ c → Function.Injective (piSuccMap n (pointedMap j)))
    (sur : ∀ n, n ≤ c → Function.Surjective (piSuccMap n (pointedMap j))) :
    ConnectedThrough (fiber j) c := by
  let f := pointedMap j
  constructor
  · apply pathConnectedSpace_iff_zerothHomotopy.mpr
    refine ⟨⟨ZerothHomotopy.mk (fiber j).point⟩, ⟨fun a b => ?_⟩⟩
    have hz (z : ZerothHomotopy (fiber j)) : z = ZerothHomotopy.mk (fiber j).point := by
      obtain ⟨w,rfl⟩ := (exactBoundaryComponents f z).mp
        ((pathConnectedSpace_iff_zerothHomotopy.mp hx).2.elim _ _)
      exact (exactPiOneBoundary f w).mpr (sur 0 (Nat.zero_le c) w)
    exact (hz a).trans (hz b).symm
  · rintro (_|n) hn h
    · omega
    obtain ⟨h₁,h₂,h₃⟩ := exactHomotopyGroups f n
    have hz (z : PiSucc n (fiberBasepoint f)) : z = 1 := by
      obtain ⟨w,rfl⟩ := (h₂ z).mp (inj n h
        (((h₃ _).mpr ⟨z,rfl⟩).trans (map_one _).symm))
      exact (h₁ w).mpr (sur (n+1) h w)
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem pullPath {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (hf : IsWeakEquivalence f) (a : A) (hb : PathConnectedSpace B) :
    PathConnectedSpace A := by
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  exact ⟨⟨ZerothHomotopy.mk a⟩, ⟨fun _ _ => hf.1.injective
    ((pathConnectedSpace_iff_zerothHomotopy.mp hb).2.elim _ _)⟩⟩

theorem allPoints {c : ℕ} (h : ConnectedThrough X c) (n : ℕ) (hn : n+1 ≤ c)
    (x : X) : Subsingleton (PiSucc n x) := by
  letI := h.1
  obtain ⟨d⟩ := PathConnectedSpace.joined x X.point
  obtain ⟨e,_⟩ := P202.Topology.higherBasepointTransport n X x X.point d
  refine ⟨fun a b => MulOpposite.op_injective (e.injective (MulOpposite.unop_injective ?_))⟩
  exact (h.2 (n+1) (by omega) hn).elim _ _

theorem everyFiber (j : Maps X Y) (c : ℕ) (hy : PathConnectedSpace Y)
    (hf : ConnectedThrough (fiber j) c) : connectedMap (c+1) j := by
  intro y
  obtain ⟨d⟩ := PathConnectedSpace.joined y Y.point
  let e := KTheoryFoundations.CoherentDiagramRestriction.transportFiberEquiv (f := j.hom) d
  let A := based (KTheoryFoundations.TopologyModelSpec.HomotopyFiber j.hom y)
    (e.invFun (fiber j).point)
  have he := homotopyEquivalence_isWeakEquivalence e
  have ha : PathConnectedSpace A := pullPath e.toFun he A.point hf.1
  have hk := forgetWeak A
  change connected (((c+1 : ℕ) : ℤ)-1) (kified A).space
  refine ⟨fun _ => ⟨(kified A).point⟩, fun _ =>
    pullPath (forgetKification A).hom hk (kified A).point ha, ?_⟩
  rintro (_|n) hn h x
  · omega
  have hi := (hk.2 n x).injective
  have hj := (he.2 n ((forgetKification A) x)).injective
  exact ⟨fun a b => hi (hj ((allPoints hf n (by omega) _).elim _ _))⟩

theorem loopConnected (Y : BasedSpace.{u}) [SimplyConnectedSpace Y] :
    PathConnectedSpace (omegaSpace Y) := by
  apply pullPath (forgetKification (loops Y)).hom (forgetWeak _) (omegaSpace Y).point
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  have hs : Subsingleton (PiSucc 0 Y.point) :=
    (KTheoryFoundations.TopologyModelSpec.piOneIso Y.point).injective.subsingleton
  exact ⟨⟨ZerothHomotopy.mk (loops Y).point⟩,
    (loopComponentEquiv Y.point).symm.injective.subsingleton⟩

def unitMap (X : BasedSpace.{u}) (hx : IsCGWH X) : Maps X (omegaSpace (suspension X)) := by
  letI := hx.1
  let f := adjoint (BasedMap.id (suspension X))
  have h := @intoK.{u,u,u} X (loops (suspension X)) _ _ hx.1 f.hom f.hom.continuous
  exact ⟨⟨fun x => f x, h⟩, f.point_eq⟩

def comparison (Y : BasedSpace.{u}) (n : ℕ) :
    pi (n+1) (omegaSpace Y) ≃ pi (n+2) Y :=
  (Equiv.ofBijective _ ((forgetWeak (loops Y)).2 n (omegaSpace Y).point)).trans
    (JointGeometry.CWReplacement.loopPiEquiv Y (n+1))

theorem unit_eq (hx : IsCGWH X) (n : ℕ) (a : pi (n+1) X) :
    comparison (suspension X) n (piSuccMap n (pointedMap (unitMap X hx)) a) =
      suspendPositive X n a := by
  refine Quotient.inductionOn a fun g => ?_
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

theorem rangeAndLoops (C : basedCells X) (c : ℕ) (h : ConnectedThrough X c) :
    ((∀ n : ℕ, n+1 ≤ 2*c → Function.Bijective (suspendPositive X n)) ∧
     (∀ n : ℕ, n+1 = 2*c+1 → Function.Surjective (suspendPositive X n))) ∧
    PathConnectedSpace (omegaSpace (suspension X)) := by
  obtain ⟨D,⟨p,hp⟩,_⟩ := cwComparison X C
  let Z := BasedCW.mk X C.val.hausdorff D p
  have hz : Z.toBasedSpace = X := hp
  have ht : ConnectedThrough Z.toBasedSpace c := hz.symm ▸ h
  have hr := JointGeometry.RelativeExcision.suspensionRange Z c ht
  have hs := JointGeometry.RelativeExcision.SuspensionPairs.suspension_simplyConnected Z ht.1
  rw [hz] at hr hs
  exact ⟨hr, loopConnected _⟩

end Freudenthal
open Freudenthal

theorem freudenthal : FreudenthalSpec.statement.{u} := by
  intro X hx hC c hc
  have h : ConnectedThrough X c :=
    ⟨hc.2.1 (by omega), fun n hn hnc => hc.2.2 n hn (by omega) X.point⟩
  obtain ⟨⟨bij,onto⟩,hl⟩ := rangeAndLoops hC.some c h
  constructor
  · intro n
    obtain ⟨s,hs⟩ := suspensionHom X n
    have he : ⇑s = suspendPositive X n := by
      funext a
      exact Quotient.inductionOn a hs
    exact ⟨s,hs,he.symm ▸ bij n,he.symm ▸ onto n⟩
  · refine ⟨unitMap X hx, fun _ _ => rfl, hl, everyFiber _ _ hl (fiberConnected _ _ h.1 ?_ ?_)⟩
    · intro n hn a b hab
      apply (bij n hn).injective
      rw [← unit_eq hx, ← unit_eq hx, hab]
    · intro n hn b
      have hs : Function.Surjective (suspendPositive X n) := by
        by_cases he : n+1 ≤ 2*c
        · exact (bij n he).surjective
        · exact onto n (by omega)
      obtain ⟨a,ha⟩ := hs (comparison (suspension X) n b)
      exact ⟨a,(comparison (suspension X) n).injective ((unit_eq hx n a).trans ha)⟩

end IndexGeometry.TOP05

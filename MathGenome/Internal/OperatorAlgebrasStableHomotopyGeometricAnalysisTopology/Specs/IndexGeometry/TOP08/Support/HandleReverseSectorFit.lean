import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseForwardChart

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology Surgery.TraceCharts SmoothManifolds.CornerData
open scoped unitInterval
open Classical

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}


def sectorSide (Q : Plots X) (f : ShellDomain k q → X)
    (K H : Set (ShellDomain k q)) : Prop :=
  ∀ p : H, p.val ∈ K →
    matchesAt (ambient (fun u : H => u.val.val)) Q (f ∘ Subtype.val) p

structure SectorChart (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (P : Parameters C E j D B) where
  Y : ShellDomain k q ≃ₜ E.block j
  K : Set (ShellDomain k q)
  compact : IsCompact K
  wall : K ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1}
  smooth : ∀ z, z ∉ K → matchesAt (shellPlots k q) (tests A) (Subtype.val ∘ Y) z
  inner : sectorSide (tests A) (Subtype.val ∘ Y) K {z | ‖z.val.1‖ ≤ 1/2}
  outer : sectorSide (tests A) (Subtype.val ∘ Y) K {z | 1/2 ≤ ‖z.val.1‖}
  foot : ∀ (x : HandleData.Sphere k) (u : Disk q) (z : ShellDomain k q),
    z.val = (x.val,u.val) → (Y z).val = T.cyl (T.foot j (x,u),0)
  free : ∀ (y : HandleData.Sphere q) (v : Disk k) (z : ShellDomain k q),
    z.val = ((1/2:ℝ) • v.val,y.val) → (Y z).val = T.disk j (SurgeryData.free (P.w (y,v)))
  width : ℝ
  pos : 0 < width
  small : width < D.radius
  band : ∀ (r : Rim k q) (s t : I) (z : ShellDomain k q),
    z.val = ((1-t.val/2) • r.1.val,(1+s.val) • r.2.val) →
    t = 0 ∨ t = 1 ∨ 1-s.val < width →
    (Y z).val = T.cyl (E.band j (P.a (r,s)),t)
  base : ∀ (r : Rim k q) (s : Both (2*D.radius)) (h : I) (z : ShellDomain k q),
    |s.val| < width → h.val < width →
    z.val = ((1-h.val) • r.1.val,(1-s.val) • r.2.val) →
    (Y z).val = C.start.map (lowPoint C ((D.incoming j).map (r.1,r.2,s)),h)

def sector_fitSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c), SmoothSided p →
    ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → 0 < d+1-i.val →
      ∀ (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement),
        (∀ j, E.footprint j ⊆ C.tube j) →
        (∀ j, Original.NormalizedPlane C E j) →
        ∀ (j : Fin (c i.val)) (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius),
          D.Aligned B → range (D.incoming j).map ⊆ interior (E.footprint j) →
          ∀ P : Parameters C E j D B, Nonempty (SectorChart C E j D B P)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles

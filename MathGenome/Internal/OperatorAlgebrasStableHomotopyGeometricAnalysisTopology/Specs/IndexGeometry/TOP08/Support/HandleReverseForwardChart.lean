import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseProfiles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseSweep

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology Surgery.TraceCharts SmoothManifolds.CornerData
open scoped unitInterval
open Classical

abbrev ShellDomain (k q : ℕ) :=
  {p : V k × V q // ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2 ∧ (‖p.2‖ ≤ 1 ∨ 1/2 ≤ ‖p.1‖)}

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

def flatRadius (p : ShellDomain k q) : ℝ × ℝ :=
  let u := 2*‖p.val.1‖-1
  let v := 1-‖p.val.2‖
  (u-v,u+v+Real.sqrt (u^2+v^2))

def shellPlots (k q : ℕ) : Plots (ShellDomain k q) := fun s f x =>
  ContinuousAt f x ∧
    if (‖(f x).val.1‖,‖(f x).val.2‖) = ((1:ℝ)/2,1) then
      Good x (fun y => ‖(f y).val.1‖⁻¹ • (f y).val.1) ∧
      Good x (fun y => ‖(f y).val.2‖⁻¹ • (f y).val.2) ∧
      Good x (flatRadius ∘ f)
    else ambient Subtype.val s f x

def lowPoint (C : AttachmentCharts T) (n : T.N.X) : C.start.base :=
  ⟨T.cyl (n,0), by rw [C.bottom.1]; exact ⟨n,rfl⟩⟩

structure ForwardChart (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (P : Parameters C E j D B) where
  Y : ShellDomain k q ≃ₜ E.block j
  smooth : ∀ z, matchesAt (shellPlots k q) (tests A) (Subtype.val ∘ Y) z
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

def forward_chartSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c), SmoothSided p →
    ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → 0 < d+1-i.val →
      ∀ (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement),
        (∀ j, E.footprint j ⊆ C.tube j) →
        (∀ j, Original.NormalizedPlane C E j) →
        ∀ (j : Fin (c i.val)) (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius),
          D.Aligned B → range (D.incoming j).map ⊆ interior (E.footprint j) →
          ∀ P : Parameters C E j D B, Nonempty (ForwardChart C E j D B P)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles

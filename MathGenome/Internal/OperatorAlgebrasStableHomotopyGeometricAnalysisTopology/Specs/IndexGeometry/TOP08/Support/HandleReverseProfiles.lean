import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimIsotopy

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology Surgery.TraceCharts
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

def scale (t : I) (x : HandleData.Sphere k) : Disk k :=
  ⟨t.val • x.val, by rw [norm_smul, x.property, mul_one, Real.norm_of_nonneg t.property.1]
                     exact t.property.2⟩

def collar (p : Ann q k) : Wall q k := (p.1.1, scale (unitInterval.symm p.2) p.1.2)

def expand (t : I) (p : Wall q k) : Handle q k := (scale t p.1,p.2)

structure Parameters (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius) where
  bandIso : RimIsotopy k q
  a : Ann k q ≃ₜ Ann k q
  a_eq : a = bandIso.h 1
  a_zero : ∀ z, a (z,0) = (z,0)
  a_far : ∀ p, 1/2 ≤ p.2.val → a p = p
  a_smooth : ∀ p, matchesAt (ambient annCoord) (ambient annCoord) a p
  wallIso : RimIsotopy q k
  support : ∀ t p, 1/2 ≤ p.2.val → wallIso.h t p = p
  w : Wall q k ≃ₜ Wall q k
  w_eq : ∀ p, w (collar p) = collar (wallIso.h 1 p)
  w_rim : ∀ z, w (rim z) = rim z
  w_center : ∀ p, ‖p.2.val‖ ≤ 1/2 → w p = p
  w_smooth : ∀ p, matchesAt (wallPlots q k) (wallPlots q k) w p
  dsk : Handle q k ≃ₜ Handle q k
  dsk_fixed : ∀ p, ‖p.2.val‖ = 1 → dsk p = p
  dsk_wall : ∀ t : I, 1/3 ≤ t.val → ∀ p, dsk (expand t p) = expand t (w p)
  dsk_smooth : ∀ p, matchesAt (handlePlots q k) (handlePlots q k) dsk p
  cutoff : I → I
  cutoff_zero : ∀ t, t.val ≤ 1/6 → cutoff t = 0
  cutoff_one : ∀ t, 1/3 ≤ t.val → cutoff t = 1
  dsk_eq : ∀ t p, dsk (expand t (collar p)) = expand t (collar (wallIso.h (cutoff t) p))
  width : ℝ
  pos : 0 < width
  small : width < D.radius
  lower : ∀ (z : Rim k q) (s : I), s.val < width →
    ∀ u : Both (2*D.radius), u.val = -s.val →
      E.band j (a (z,s)) = (D.incoming j).map (z.1,z.2,u)
  upper : ∀ (z : Rim q k) (s : I), s.val < width →
    ∀ u : Both D.radius, u.val = s.val →
      C.H.insert j (w (collar (z,s))) = B.map (z.1,z.2,u)

def parametersSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m},
    0 < k → 0 < q → ∀ (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius),
    D.Aligned B → range (D.incoming j).map ⊆ interior (E.footprint j) →
    (∀ l, E.footprint l ⊆ C.tube l) → Nonempty (Parameters C E j D B)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchJoin

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval

variable {d k q n : ℕ} {W : Body.{0} (d+1)}
  (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n)

structure LocalBlock (i : Fin n) (U : Set T.N.X) where
  m : ℕ
  S : Trace (patches W.smooth.smoothStructure.val) ∅ k q m
  J : AttachmentCharts S
  j : Fin m
  disk : S.disk j = T.disk i
  e : ↥(J.tube j) ≃ₜ ↥U
  plots : ∀ x, matchesAt (fun s f t => charts S.N.smooth s (Subtype.val ∘ f) t)
    (fun s f t => charts T.N.smooth s (Subtype.val ∘ f) t) e x
  foot : ∀ w, (e ⟨S.foot j w, (J.room j).2 (mem_range_self w)⟩).val = T.foot i w
  cyl : ∀ x t, T.cyl ((e x).val,t) = S.cyl (x.val,t)

structure LocalRounding where
  dim : k + q = d+1
  level : Trace.smoothLevel (A := patches W.smooth.smoothStructure.val) (S := ∅) T.high
  tube : Fin n → Set T.N.X
  room : ∀ i, IsOpen (tube i) ∧ range (T.foot i) ⊆ tube i
  apart : Pairwise fun i j => Disjoint (closure (tube i)) (closure (tube j))
  inside : ∀ i, Disjoint (closure (tube i)) (boundary T.N.smooth)
  block : ∀ i, LocalBlock T i (tube i)
  start : ProductRegion W.X
  finish : ProductRegion W.X
  bottom : IsEnd (patches W.smooth.smoothStructure.val) ∅ T.low T.region start
  top : IsEnd (patches W.smooth.smoothStructure.val) ∅ T.high T.region finish
  exterior : ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
    ∀ x ∉ ⋃ i, tube i, ∀ t : I,
      (∃ y : ↥start.base, y.val = T.cyl (x,0) ∧
        ∀ u : I, u.val = a*t.val → start.map (y,t) = T.cyl (x,u)) ∧
      (∃ y : ↥finish.base, y.val = T.cyl (x,1) ∧
        ∀ u : I, u.val = 1-a*t.val → finish.map (y,t) = T.cyl (x,u))

def roundedSpec : Prop :=
  ∀ {d k q n : ℕ} {W : Body.{0} (d+1)}
    {T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n}
    (P : LocalRounding T), ∃ H : AttachmentCharts T, H.tube = P.tube

end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel

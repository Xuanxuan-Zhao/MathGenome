import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexRadical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Specs.Geo0702.Index.EndpointDerivative

open Set
open scoped ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.GeodesicData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.NodalReduction Specs.Geo0702.Index.ShortJacobi
  Specs.Geo0702.Index.ParallelReduction

universe u

/-- The left end of the final piece, including the case of no interior nodes. -/
def lastFixed {a r : ℝ} (P : Partition a r) : ℝ :=
  P.node (Fin.last P.interiorNodes).castSucc

/-- Keep all nodes except the final endpoint in their original positions. -/
def moveRight {a r t : ℝ} (P : Partition a r) (ht : lastFixed P < t) : Partition a t where
  interiorNodes := P.interiorNodes
  node := Fin.lastCases t (fun j => P.node j.castSucc)
  strictMono := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j' => ?_) j hij
    · intro hi
      refine Fin.lastCases ?_ (fun i' => ?_) i hi
      · simp
      · intro _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact lt_of_le_of_lt
          (P.strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i'))) ht
    · intro hj'
      refine Fin.lastCases ?_ (fun i' => ?_) i hj'
      · intro h
        exact ((Fin.le_last j'.castSucc).not_gt h).elim
      · intro h
        simpa only [Fin.lastCases_castSucc] using P.strictMono h
  first := by
    rw [show (0 : Fin (P.interiorNodes + 2)) = (0 : Fin (P.interiorNodes + 1)).castSucc from rfl,
      Fin.lastCases_castSucc]
    exact P.first
  last := Fin.lastCases_last ..

/-- A smooth family in fixed nodal coordinates across any positive endpoint,
including an extension that yields the left derivative at the original end. -/
def MovingEndpoint : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
      (hq : IsGeodesicOn S C I.carrier q) {b : ℝ}, 0 < b → Icc 0 b ⊆ I.carrier →
    ∀ r ∈ Ioc 0 b,
      ∃ (h : ℝ) (P : Partition 0 r) (O : Set ℝ) (F : Frame g C I q),
        0 < h ∧ IsOpen O ∧ r ∈ O ∧
        ∃ (hleft : ∀ t ∈ O, lastFixed P < t)
          (htpos : ∀ t ∈ O, 0 < t) (hsub : ∀ t ∈ O, Icc 0 t ⊆ I.carrier),
        let X := Fin P.interiorNodes → Euclidean n
        let γ := fun t (ht : t ∈ O) => restrictSegmentValue C I q hq (htpos t ht) (hsub t ht)
        let P' := fun t (ht : t ∈ O) => moveRight P (hleft t ht)
        ∃ (j : ∀ t (ht : t ∈ O), X ≃ₗ[ℝ] brokenJacobi (γ t ht) (P' t ht) R)
          (Q : ℝ → LinearMap.BilinForm ℝ X) (U : ℝ → ℝ → X → Euclidean n),
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × X => U z.1 z.2.1 z.2.2)
            (I.carrier ×ˢ O ×ˢ univ) ∧
          (∀ x y, ContDiffOn ℝ ∞ (fun t => Q t x y) O) ∧
          (∀ t (ht : t ∈ O),
            (∀ i : Fin (P.interiorNodes + 1),
              (P' t ht).node i.succ - (P' t ht).node i.castSucc ≤ h ∧
              PositiveFixedIndex g R (pieceSegment (γ t ht) (P' t ht) i)) ∧
            (Q t).IsSymm ∧
            ∀ x y,
              (∀ i : Fin P.interiorNodes,
                (j t ht x).val.val.val (interiorTime (P' t ht) i) =
                  F.atTime ((P' t ht).node i.succ.castSucc) (x i)) ∧
              (∀ s : Icc (lastFixed P) t,
                (j t ht x).val.val.val ⟨s, ⟨(nodeTime P
                  (Fin.last P.interiorNodes).castSucc).property.1.trans s.property.1,
                  s.property.2⟩⟩ = F.atTime s (U s t x)) ∧
              Q t x y = fixedIndexForm g R (γ t ht) ⊤ le_top (j t ht x).val (j t ht y).val ∧
              HasDerivAt (fun v => U (lastFixed P) v x) 0 t ∧
              HasDerivAt (fun v => U t v x) (-deriv (fun s => U s t x) t) t ∧
              HasDerivAt (fun v => Q v x x)
                (-dot (deriv (fun s => U s t x) t) (deriv (fun s => U s t x) t)) t) ∧
          (∀ x ∈ (Q r).ker, x ≠ 0 → deriv (fun v => Q v x x) r < 0) ∧
          (r = b → ∀ x, HasDerivWithinAt (fun v => Q v x x)
            (-dot (deriv (fun s => U s b x) b) (deriv (fun s => U s b x) b)) (Iic b) b)

end Specs.Geo0702.Index.EndpointDerivative

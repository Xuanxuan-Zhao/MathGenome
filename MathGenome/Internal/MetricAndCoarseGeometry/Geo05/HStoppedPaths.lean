import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HStoppedPaths

/-! Stopped arclength paths from a fixed origin, and their finite and infinite strata. -/

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X] {o x : X}

abbrev StoppedPath (o : X) := StoppedPathSpec.StoppedPath o

namespace StoppedPath

open StoppedPathSpec (Time zeroTime clip clip_top clip_zero clip_finite clip_nonneg
  clip_ofReal segmentTime)

abbrev topology (o : X) : TopologicalSpace (StoppedPath o) := StoppedPathSpec.stoppedPathTopology o
abbrev length (p : StoppedPath o) := StoppedPathSpec.length p
abbrev curve (p : StoppedPath o) := StoppedPathSpec.curve p
abbrev Finite (o : X) := StoppedPathSpec.Finite o
abbrev Infinite (o : X) := StoppedPathSpec.Infinite o
abbrev endTime (p : Finite o) := StoppedPathSpec.endTime p
abbrev endpoint (p : Finite o) := StoppedPathSpec.endpoint p
abbrev ofSegment (p : UnitSegment o x) : Finite o := StoppedPathSpec.ofSegment p
abbrev toSegment (p : Finite o) : UnitSegment o (endpoint p) := StoppedPathSpec.toSegment p
abbrev ofRay (r : GeodesicRay o) : Infinite o := StoppedPathSpec.ofRay r
abbrev toRay (p : Infinite o) : GeodesicRay o := StoppedPathSpec.toRay p

theorem source (p : StoppedPath o) : p.curve zeroTime = o := p.property.1

theorem dist_eq (p : StoppedPath o) (s t : Time) :
    dist (p.curve s) (p.curve t) = |clip p.length s - clip p.length t| :=
  p.property.2 s t

theorem dist_endpoint (p : Finite o) : dist o (endpoint p) = (length p.val).toReal :=
  StoppedPathSpec.dist_endpoint p

theorem dist_origin (p : StoppedPath o) (t : Time) :
    dist o (p.curve t) = clip p.length t := by
  calc
    dist o (p.curve t) = dist (p.curve zeroTime) (p.curve t) :=
      congrArg (fun y => dist y (p.curve t)) p.source.symm
    _ = |clip p.length zeroTime - clip p.length t| := p.dist_eq _ _
    _ = clip p.length t := by
      rw [clip_zero, zero_sub, abs_neg, abs_of_nonneg (clip_nonneg _ _)]

theorem apply_clip (p : StoppedPath o) (t : Time) :
    p.curve t = p.curve ⟨clip p.length t, clip_nonneg _ _⟩ := by
  apply dist_eq_zero.mp
  rw [p.dist_eq]
  by_cases h : p.length = ⊤
  · rw [h]
    nth_rw 2 [clip_top]
    rw [sub_self, abs_zero]
  · have hclip : clip p.length t ≤ p.length.toReal := by
      rw [clip_finite h]
      exact min_le_right _ _
    nth_rw 2 [clip_finite h]
    change |clip p.length t - min (clip p.length t) p.length.toReal| = 0
    rw [min_eq_left hclip, sub_self, abs_zero]

theorem apply_eq_endpoint_of_le (p : Finite o) (t : Time)
    (h : (length p.val).toReal ≤ t.val) : curve p.val t = endpoint p := by
  rw [apply_clip p.val t]
  exact congrArg (fun s : Time => curve p.val s)
    (Subtype.ext ((clip_finite p.property t).trans (min_eq_right h)))

theorem endpoint_ofSegment (p : UnitSegment o x) : endpoint (ofSegment p) = x := by
  change p.val (segmentTime o x
    ⟨(ENNReal.ofReal (dist o x)).toReal, ENNReal.toReal_nonneg⟩) = x
  convert p.property.2.2 using 1
  apply congrArg p.val
  apply Subtype.ext
  simp [segmentTime, SegmentSpec.arcEnd, ENNReal.toReal_ofReal dist_nonneg]

private theorem unitSegment_heq {y : X} (p : UnitSegment o x) (q : UnitSegment o y)
    (h : x = y)
    (heval : ∀ (s : SegmentSpec.ArcInterval o x) (t : SegmentSpec.ArcInterval o y),
      s.val = t.val → p.val s = q.val t) : HEq p q := by
  subst y
  apply heq_of_eq
  apply Subtype.ext
  funext t
  exact heval t t rfl

/-- Each finite stopped path is determined by its unit segment and endpoint. -/
def finiteEquiv (o : X) : (Σ x : X, UnitSegment o x) ≃ Finite o where
  toFun p := ofSegment p.2
  invFun p := ⟨endpoint p, toSegment p⟩
  left_inv := by
    rintro ⟨x, p⟩
    apply Sigma.ext (endpoint_ofSegment p)
    apply unitSegment_heq _ _ (endpoint_ofSegment p)
    intro s t h
    change p.val (segmentTime o x ⟨s.val, s.property.1⟩) = p.val t
    apply congrArg p.val
    exact Subtype.ext (by
      change min s.val (dist o x) = t.val
      rw [h, min_eq_left t.property.2])
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change ENNReal.ofReal (dist o (endpoint p)) = length p.val
      rw [dist_endpoint, ENNReal.ofReal_toReal p.property]
    · apply ContinuousMap.ext
      intro t
      change curve p.val ⟨min t.val (dist o (endpoint p)), _⟩ = curve p.val t
      refine (congrArg (fun s : Time => curve p.val s) (Subtype.ext ?_)).trans
        (apply_clip p.val t).symm
      change min t.val (dist o (endpoint p)) = clip (length p.val) t
      rw [dist_endpoint, clip_finite p.property]

/-- The infinite stratum consists of the arclength rays. -/
def rayEquiv (o : X) : GeodesicRay o ≃ Infinite o where
  toFun := ofRay
  invFun := toRay
  left_inv r := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm (ContinuousMap.ext fun _ => rfl)

theorem finiteSegmentEquivalence (o : X) :
    ∃ e : (Σ x : X, UnitSegment o x) ≃ Finite o,
      (∀ p, e p = ofSegment p.2) ∧
      ∀ p, e.symm p = ⟨endpoint p, toSegment p⟩ :=
  ⟨finiteEquiv o, fun _ => rfl, fun _ => rfl⟩

theorem rayEquivalence (o : X) :
    ∃ e : GeodesicRay o ≃ Infinite o,
      (∀ r, e r = ofRay r) ∧ ∀ p, e.symm p = toRay p :=
  ⟨rayEquiv o, fun _ => rfl, fun _ => rfl⟩

end StoppedPath
end

end Geo05

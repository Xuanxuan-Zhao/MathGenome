import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Slice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CompactSubconjugacy
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SliceSphere

open SmoothActions OrbitTypes NormalSlice SliceLocal CosetPrincipal

section LinearAction

variable {H X : Type*} [Group H] [AddCommGroup X] [Module ℝ X]

/-- The subspace fixed pointwise by the entire group. -/
def fixedSpace (ρ : H →* (X ≃ₗ[ℝ] X)) : Submodule ℝ X where
  carrier := {v | ∀ h, ρ h v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' hu hv h := by simp [hu h, hv h]
  smul_mem' a _ hv h := by simp [hv h]

/-- Restrict a linear action to an invariant subset. -/
abbrev restrictedAction (ρ : H →* (X ≃ₗ[ℝ] X)) (D : Set X)
    (hD : ∀ h, MapsTo (ρ h) D D) : MulAction H D where
  smul h x := ⟨ρ h x, hD h x.property⟩
  one_smul x := Subtype.ext (show ρ 1 x.val = x.val by simp)
  mul_smul h k x := Subtype.ext (show ρ (h * k) x.val = ρ h (ρ k x.val) by simp)

end LinearAction

section Radial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev OpenBall (X : Type*) [NormedAddCommGroup X] (r : ℝ) :=
  Metric.ball (0 : X) r

abbrev UnitSphere (X : Type*) [NormedAddCommGroup X] :=
  Metric.sphere (0 : X) 1

abbrev PuncturedBall (X : Type*) [NormedAddCommGroup X] (r : ℝ) :=
  {w : X | 0 < ‖w‖ ∧ ‖w‖ < r}

abbrev PositiveRadius (r : ℝ) := Ioo (0 : ℝ) r
abbrev Radius (r : ℝ) := Ico (0 : ℝ) r

/-- Identify points with the same radius and collapse the entire zero fiber. -/
def radialSetoid (r : ℝ) (Y : Type*) : Setoid (Radius r × Y) where
  r p q := p.1 = q.1 ∧ (p.1.val = 0 ∨ p.2 = q.2)
  iseqv := by
    constructor
    · intro p
      exact ⟨rfl, Or.inr rfl⟩
    · rintro p q ⟨e, h | h⟩
      · exact ⟨e.symm, Or.inl (by rw [← e]; exact h)⟩
      · exact ⟨e.symm, Or.inr h.symm⟩
    · rintro p q t ⟨e, h | h⟩ ⟨e', h' | h'⟩
      · exact ⟨e.trans e', Or.inl h⟩
      · exact ⟨e.trans e', Or.inl h⟩
      · exact ⟨e.trans e', Or.inl (by rw [e]; exact h')⟩
      · exact ⟨e.trans e', Or.inr (h.trans h')⟩

abbrev RadialCone (r : ℝ) (Y : Type*) := Quotient (radialSetoid r Y)

def radialPoint (r : ℝ) {Y : Type*} (t : Radius r) (s : Y) : RadialCone r Y :=
  Quotient.mk _ (t, s)

def radialBallPoint {r : ℝ} (t : Radius r) (u : UnitSphere X) : OpenBall X r :=
  ⟨t.val • u.val, by
    have hu : ‖u.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
    simpa [Metric.mem_ball, dist_zero_right, norm_smul, hu, abs_of_nonneg t.property.1] using
      t.property.2⟩

def polarBallPoint {r : ℝ} (t : PositiveRadius r) (u : UnitSphere X) : PuncturedBall X r :=
  ⟨t.val • u.val, by
    have hu : ‖u.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
    simp [norm_smul, hu, abs_of_pos t.property.1, t.property.1, t.property.2]⟩

variable {H : Type*} [Group H]

/-- The polar and cone homeomorphisms for an invariant ball, with their maps on
representatives and compatibility on the positive radii. -/
def radialQuotients (ρ : H →* (X ≃ₗ[ℝ] X)) (hi : ∀ h v, ‖ρ h v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r) : Prop :=
  letI := restrictedAction ρ (Metric.sphere (0 : X) 1) (by
    intro h v; simp [Metric.mem_sphere, dist_zero_right, hi])
  letI := restrictedAction ρ (Metric.ball (0 : X) r) (by
    intro h v; simp [Metric.mem_ball, dist_zero_right, hi])
  letI := restrictedAction ρ {w : X | 0 < ‖w‖ ∧ ‖w‖ < r} (by
    intro h v; simp [hi])
  let Y := LeftOrbitSpaceValue H (UnitSphere X)
  let Q := LeftOrbitSpaceValue H (OpenBall X r)
  ∃ (p : PositiveRadius r × Y ≃ₜ LeftOrbitSpaceValue H (PuncturedBall X r))
    (c : RadialCone r Y ≃ₜ Q),
    (∀ t u, p (t, leftOrbitProjectionValue (G := H) u) =
      leftOrbitProjectionValue (G := H) (polarBallPoint t u)) ∧
    (∀ t u, c (radialPoint r t (leftOrbitProjectionValue (G := H) u)) =
      leftOrbitProjectionValue (G := H) (radialBallPoint t u)) ∧
    ∃ j : PositiveRadius r × Y → Q,
      IsOpenEmbedding j ∧
      range j = {q | q ≠ leftOrbitProjectionValue (G := H)
        (⟨0, by simpa using hr⟩ : OpenBall X r)} ∧
      ∀ t y, j (t, y) = c (radialPoint r ⟨t.val, t.property.1.le, t.property.2⟩ y)

def radialQuotientsType : Prop :=
  ∀ {H X : Type*} [Group H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X]
    (ρ : H →* (X ≃ₗ[ℝ] X)) (hi : ∀ h v, ‖ρ h v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r), radialQuotients ρ hi r hr

end Radial

universe f

/-- The local quotient of a proper action in orthogonal slice coordinates. The
orthogonal realization is linearly identified with the normal quotient, and the
representatives in the quotient chart come from that same slice. -/
def exists_sliceSphereType : Prop :=
  ∀ {E G : Type*} {F : Type f} {M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ x : M,
    let H := leftStabilizerValue (G := G) x
    let T := orbitTangent (E := E) (G := G) x
    let V := F ⧸ T
    letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
    letI := rightMulAction H
    ∃ (A : Submodule ℝ E) (cH : ChartedSpace A H),
      letI := cH
      LieGroup 𝓘(ℝ, A) ∞ H ∧ CompactSpace H ∧
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (Subtype.val : H → G) ∧
      ∃ (X : Type f) (ng : NormedAddCommGroup X),
        letI := ng
        ∃ (ns : InnerProductSpace ℝ X),
          letI := ns
          FiniteDimensional ℝ X ∧
          ∃ (L : X ≃L[ℝ] V) (ρ : H →* (V ≃ₗ[ℝ] V))
            (σ : H →* (X ≃ₗ[ℝ] X)) (b : LinearMap.BilinForm ℝ V),
            (∀ h u, ρ h (T.mkQ u) = T.mkQ (stabilizerDifferential x h u)) ∧
            (∀ h z, L (σ h z) = ρ h (L z)) ∧
            (∀ z z', b (L z) (L z') = inner ℝ z z') ∧
            ∃ (hi : ∀ h v w, b (ρ h v) (ρ h w) = b v w),
              let P := fixedSpace σ
              let W := Pᗮ
              ∃ (τ : H →* (W ≃ₗ[ℝ] W)) (hτ : ∀ h w, ‖τ h w‖ = ‖w‖),
                (∀ h (w : W), (τ h w : X) = σ h w) ∧
                ∃ (a : (P × W) ≃L[ℝ] X),
                  (∀ p, a p = (p.1 : X) + (p.2 : X)) ∧
                  ∃ (R δ r : ℝ) (_hr : 0 < r) (hδR : δ ≤ R)
                    (hB : IsOpen (normalBall b R)) (hD : IsOpen (normalBall b δ))
                    (K : Submodule ℝ E),
                    let B : Opens V := ⟨normalBall b R, hB⟩
                    letI : MulAction H B := ballAction ρ b R hi
                    let Q := AssociatedBundle.Total H G B
                    let D : Opens V := ⟨normalBall b δ, hD⟩
                    letI : MulAction H D := ballAction ρ b δ hi
                    let i : D → B := fun v => ⟨v.val, lt_of_lt_of_le v.property hδR⟩
                    ∃ (cQ : ChartedSpace (K × V) Q) (o : D) (s : V → M),
                      letI := cQ
                      (o.val = 0) ∧ s 0 = x ∧
                      Slice.sliceOnBall (E := E) (F := F) (K := K) x H D o s
                        (fun p => AssociatedBundle.mk (H := H) p.1 (i p.2)) ∧
                      (∀ (u : OpenBall P r) (w : OpenBall W r),
                        L ((u.val : X) + (w.val : X)) ∈ D) ∧
                      letI := restrictedAction τ (Metric.ball (0 : W) r) (by
                        intro h w; simp [Metric.mem_ball, dist_zero_right, hτ])
                      letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by
                        intro h w; simp [Metric.mem_sphere, dist_zero_right, hτ])
                      ∃ (e : OpenBall P r × LeftOrbitSpaceValue H (OpenBall W r) →
                          LeftOrbitSpaceValue G M),
                        IsOpenEmbedding e ∧
                        (∀ u w, e (u, leftOrbitProjectionValue (G := H) w) =
                          leftOrbitProjectionValue (G := G) (s (L ((u.val : X) + (w.val : X))))) ∧
                        (leftOrbitProjectionValue (G := G) x ∈ range e) ∧
                        (∀ (u : OpenBall P r) (w : OpenBall W r),
                          leftStabilizerValue (G := G) (s (L ((u.val : X) + (w.val : X)))) =
                            (leftStabilizerValue (G := H) w).map H.subtype) ∧
                        (∀ (u : OpenBall P r) (w : OpenBall W r), w.val = 0 →
                          leftStabilizerValue (G := G) (s (L ((u.val : X) + (w.val : X)))) = H) ∧
                        (∀ (w : OpenBall W r), w.val ≠ 0 →
                          let J := (leftStabilizerValue (G := H) w).map H.subtype
                          subgroupSubconjugateValue J H ∧ ¬ stabilizerConjugateValue J H) ∧
                        (W = ⊥ →
                          ∃ d : OpenBall P r ≃ₜ range e,
                            ∀ u, (d u).val = leftOrbitProjectionValue (G := G) (s (L (u.val : X)))) ∧
                        (W ≠ ⊥ →
                          radialQuotients τ hτ r _hr ∧ CompactSpace (UnitSphere W) ∧
                          CompactSpace (LeftOrbitSpaceValue H (UnitSphere W)) ∧
                          ∃ n : ℕ, ∃ hn : Fact (Module.finrank ℝ W = n + 1),
                            letI := hn
                            n < Module.finrank ℝ F ∧
                            IsManifold (𝓡 n) ∞ (UnitSphere W) ∧
                            SmoothLeftActionValue (E := A) (G := H)
                              (M := UnitSphere W) (𝓡 n) ∧
                            ProperLeftActionValue H (UnitSphere W) ∧
                            (∀ (t : PositiveRadius r) (u : UnitSphere W),
                              leftStabilizerValue (G := H)
                                (radialBallPoint ⟨t.val, t.property.1.le, t.property.2⟩ u) =
                              leftStabilizerValue (G := H) u))

  end Specs.GeoEleven.SliceSphere

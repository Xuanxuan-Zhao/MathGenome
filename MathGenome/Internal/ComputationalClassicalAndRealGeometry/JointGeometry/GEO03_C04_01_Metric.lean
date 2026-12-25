import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_01_Metric
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JointGeometry.CoordinateMetric

abbrev hasPositiveSquareRoots : Spec.squareRootHypothesisType := Spec.squareRootHypothesis
abbrev dot : Spec.dotType := Spec.dot
abbrev squaredLength : Spec.squaredLengthType := Spec.squaredLength
abbrev segmentCongruence : Spec.segmentCongruenceType := Spec.segmentCongruence
noncomputable abbrev nonnegativeRoot : Spec.rootType := Spec.root
noncomputable abbrev length : Spec.lengthType := Spec.length
noncomputable abbrev normalizedDot : Spec.angleType := Spec.normalizedDot

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem nonnegativeRoot_spec : Spec.rootCorrect := by
  intro F _ _ _ hF x hx
  classical
  have h : ∃ y : F, 0 ≤ y ∧ y ^ 2 = x := by
    rcases hx.eq_or_lt with hzero | hpos
    · exact ⟨0, le_rfl, by simp [← hzero]⟩
    · obtain ⟨y, hy⟩ := hF x hpos
      exact ⟨|y|, abs_nonneg y, by simpa [sq_abs] using hy⟩
  simpa only [Spec.root, dite_eq_left h] using Classical.choose_spec h

private theorem squaredLength_nonneg (v : Plane F) : 0 ≤ squaredLength v :=
  add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)

private theorem squaredLength_pos {v : Plane F} (hv : v ≠ 0) : 0 < squaredLength v := by
  have hcoord : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext h.1 h.2)
  rcases hcoord with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg v.2)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg v.1) (sq_pos_of_ne_zero h)

private theorem length_spec (hF : hasPositiveSquareRoots F) (v : Plane F) :
    0 ≤ length v ∧ length v ^ 2 = squaredLength v :=
  nonnegativeRoot_spec hF _ (squaredLength_nonneg v)

private theorem length_pos (hF : hasPositiveSquareRoots F) {v : Plane F} (hv : v ≠ 0) :
    0 < length v := by
  obtain ⟨hn, hs⟩ := length_spec hF v
  refine lt_of_le_of_ne hn (fun hz => ?_)
  rw [← hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact (squaredLength_pos hv).ne' hs.symm

private theorem lineParam_injective (P : Plane F) {v : Plane F} (hv : v ≠ 0) :
    Function.Injective (fun t : F => P + t • v) :=
  fun _ _ h => smul_left_injective F hv (add_left_cancel h)

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem squaredLength_smul (s : F) (v : Plane F) :
    squaredLength (s • v) = s ^ 2 * squaredLength v := by
  change (s * v.1) ^ 2 + (s * v.2) ^ 2 = s ^ 2 * (v.1 ^ 2 + v.2 ^ 2)
  ring

/-- A prescribed positive length determines exactly one point on a ray. -/
theorem segment_transport : Spec.segmentTransport := by
  intro F _ _ _ hF A v r hv hr
  change hasPositiveSquareRoots F at hF
  have hn := length_pos hF hv
  have hparam (s : F) (hs : 0 ≤ s) :
      squaredLength ((A + s • v) - A) = r ^ 2 ↔ s = r / length v := by
    rw [add_sub_cancel_left, squaredLength_smul, ← (length_spec hF v).2, ← mul_pow,
      sq_eq_sq₀ (mul_nonneg hs hn.le) hr.le, eq_div_iff hn.ne']
  refine ⟨A + (r / length v) • v, ⟨⟨_, div_nonneg hr.le hn.le, rfl⟩, ?_⟩, ?_⟩
  · exact (hparam _ (div_nonneg hr.le hn.le)).2 rfl
  · rintro X ⟨⟨s, hs, rfl⟩, hlength⟩
    rw [(hparam s hs).1 hlength]

section LinearAlgebra

variable {K : Type*} [Field K]

/-- Recentring a parametrized affine line at any of its points preserves the line. -/
theorem affineLine_eq_of_mem {A P v : Plane K} (h : P ∈ affineLine A v) :
    affineLine A v = affineLine P v := by
  obtain ⟨s, rfl⟩ := h
  ext X
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t - s, by rw [add_assoc, ← add_smul, add_comm s (t - s), sub_add_cancel]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨s + t, by rw [add_smul, add_assoc]⟩

private def det (u v : Plane K) : K := u.1 * v.2 - u.2 * v.1

private theorem det_ne_zero {A B C : Plane K} (h : Nondegenerate A B C) :
    det (B - A) (C - A) ≠ 0 := by
  intro hd
  let u := B - A
  let v := C - A
  change u.1 * v.2 - u.2 * v.1 = 0 at hd
  have hcross := sub_eq_zero.mp hd
  have hu : u ≠ 0 := fun hz => h.1 (sub_eq_zero.mp hz).symm
  suffices ∃ t : K, v = t • u by
    obtain ⟨t, ht⟩ := this
    apply h.2
    refine ⟨t, ?_⟩
    change C = A + t • u
    rw [← ht, add_comm]
    exact (sub_add_cancel C A).symm
  by_cases h₁ : u.1 = 0
  · have h₂ : u.2 ≠ 0 := fun hz => hu (Prod.ext h₁ hz)
    refine ⟨v.2 / u.2, Prod.ext ?_ (div_mul_cancel₀ _ h₂).symm⟩
    change v.1 = v.2 / u.2 * u.1
    rw [h₁, mul_zero]
    rw [h₁, zero_mul] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left h₂
  · refine ⟨v.1 / u.1, Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
    change v.2 = v.1 / u.1 * u.2
    rw [div_mul_eq_mul_div, eq_div_iff h₁]
    simpa only [mul_comm] using hcross

/-- Coordinates in the ordered basis made up of two side vectors. -/
private def basisEquiv (u v : Plane K) (h : det u v ≠ 0) : Plane K ≃ₗ[K] Plane K where
  toFun x := x.1 • u + x.2 • v
  invFun x := (det x v / det u v, det u x / det u v)
  left_inv x := by
    apply Prod.ext
    · change ((x.1 * u.1 + x.2 * v.1) * v.2 -
          (x.1 * u.2 + x.2 * v.2) * v.1) / det u v = x.1
      rw [div_eq_iff h, det]
      ring
    · change (u.1 * (x.1 * u.2 + x.2 * v.2) -
          u.2 * (x.1 * u.1 + x.2 * v.1)) / det u v = x.2
      rw [div_eq_iff h, det]
      ring
  right_inv x := by
    apply Prod.ext
    · change det x v / det u v * u.1 + det u x / det u v * v.1 = x.1
      field_simp [h]
      unfold det
      ring
    · change det x v / det u v * u.2 + det u x / det u v * v.2 = x.2
      field_simp [h]
      unfold det
      ring
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [RingHom.id_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

private theorem basisEquiv_dot (u v : Plane K) (h : det u v ≠ 0) (x y : Plane K) :
    dot (basisEquiv u v h x) (basisEquiv u v h y) =
      x.1 * y.1 * dot u u + (x.1 * y.2 + x.2 * y.1) * dot u v + x.2 * y.2 * dot v v := by
  change dot (x.1 • u + x.2 • v) (y.1 • u + y.2 • v) = _
  simp only [dot, Spec.dot, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem basisEquiv_e₁ (u v : Plane K) (h : det u v ≠ 0) :
    basisEquiv u v h (1, 0) = u := by
  change (1 : K) • u + (0 : K) • v = u
  simp

private theorem basisEquiv_e₂ (u v : Plane K) (h : det u v ≠ 0) :
    basisEquiv u v h (0, 1) = v := by
  change (0 : K) • u + (1 : K) • v = v
  simp

end LinearAlgebra

/-- Equal adjacent lengths and equal normalized dot products give a congruence
by a translation and a dot-product-preserving linear equivalence. -/
theorem sas : Spec.sas := by
  intro F _ _ _ hF A B C A' B' C' hABC hABC' hAB hAC hangle
  let u := B - A
  let v := C - A
  let u' := B' - A'
  let v' := C' - A'
  have h : det u v ≠ 0 := det_ne_zero hABC
  have h' : det u' v' ≠ 0 := det_ne_zero hABC'
  have hu : u ≠ 0 := by
    intro he
    exact h (by simp [he, det])
  have hv : v ≠ 0 := by
    intro he
    exact h (by simp [he, det])
  change squaredLength u = squaredLength u' at hAB
  change squaredLength v = squaredLength v' at hAC
  have hdot₁ : dot u u = dot u' u' := by simpa only [Spec.squaredLength, Spec.dot, pow_two] using hAB
  have hdot₂ : dot v v = dot v' v' := by simpa only [Spec.squaredLength, Spec.dot, pow_two] using hAC
  have hdot : dot u v = dot u' v' := by
    change dot u v / (length u * length v) = dot u' v' / (length u' * length v') at hangle
    have hlen : length u = length u' := congrArg nonnegativeRoot hAB
    have hlen' : length v = length v' := congrArg nonnegativeRoot hAC
    rw [← hlen, ← hlen'] at hangle
    exact (div_left_inj' (mul_pos (length_pos hF hu) (length_pos hF hv)).ne').mp hangle
  let f := basisEquiv u v h
  let g := basisEquiv u' v' h'
  let e := f.symm.trans g
  refine ⟨e, ?_, by simp, ?_, ?_⟩
  · intro x y
    change dot (g (f.symm x)) (g (f.symm y)) = dot x y
    calc
      _ = dot (f (f.symm x)) (f (f.symm y)) := by
        rw [basisEquiv_dot _ _ h', basisEquiv_dot _ _ h, hdot, hdot₁, hdot₂]
      _ = _ := by rw [f.apply_symm_apply, f.apply_symm_apply]
  · change A' + e u = B'
    have he : e u = u' := by
      change g (f.symm u) = u'
      rw [← basisEquiv_e₁ u v h, f.symm_apply_apply]
      exact basisEquiv_e₁ u' v' h'
    rw [he]
    rw [add_comm, sub_add_cancel]
  · change A' + e v = C'
    have he : e v = v' := by
      change g (f.symm v) = v'
      rw [← basisEquiv_e₂ u v h, f.symm_apply_apply]
      exact basisEquiv_e₂ u' v' h'
    rw [he]
    rw [add_comm, sub_add_cancel]

/-- A line through a point strictly inside a circle is a secant with two
distinct points of intersection. -/
theorem line_circle : Spec.lineCircle := by
  intro F _ _ _ hF C r P v _hr hv hP
  let a := squaredLength v
  let b := dot (P - C) v
  let c := squaredLength (P - C) - r ^ 2
  have ha : 0 < a := squaredLength_pos hv
  have hc : c < 0 := sub_neg.mpr hP
  let d := b ^ 2 - a * c
  have hd : 0 < d := sub_pos.mpr ((mul_neg_of_pos_of_neg ha hc).trans_le (sq_nonneg b))
  let s := nonnegativeRoot d
  obtain ⟨hs, hsSq⟩ := nonnegativeRoot_spec hF d hd.le
  change 0 ≤ s at hs
  change s ^ 2 = d at hsSq
  have hsPos : 0 < s := by
    refine lt_of_le_of_ne hs fun hz => ?_
    rw [← hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsSq
    exact hd.ne' hsSq.symm
  let t₁ := (s - b) / a
  let t₂ := (-s - b) / a
  have ht : t₁ ≠ t₂ := by
    intro he
    have hdiff := congrArg (fun t : F => t * a) he
    change (s - b) / a * a = (-s - b) / a * a at hdiff
    rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne'] at hdiff
    linarith
  have hpoly (t : F) :
      squaredLength ((P + t • v) - C) - r ^ 2 = a * t ^ 2 + 2 * b * t + c := by
    dsimp only [a, b, c, squaredLength, dot, Spec.squaredLength, Spec.dot, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hroots (t : F) :
      squaredLength ((P + t • v) - C) = r ^ 2 ↔ t = t₁ ∨ t = t₂ := by
    have hcomplete : (a * t + b) ^ 2 - d = a * (a * t ^ 2 + 2 * b * t + c) := by
      dsimp [d]
      ring
    rw [← sub_eq_zero, hpoly, ← (mul_eq_zero.trans (or_iff_right ha.ne') :
      a * (a * t ^ 2 + 2 * b * t + c) = 0 ↔ a * t ^ 2 + 2 * b * t + c = 0),
      ← hcomplete, sub_eq_zero, ← hsSq, sq_eq_sq_iff_eq_or_eq_neg]
    change (a * t + b = s ∨ a * t + b = -s) ↔
      t = (s - b) / a ∨ t = (-s - b) / a
    rw [eq_div_iff ha.ne', eq_div_iff ha.ne', ← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq,
      mul_comm a t]
  refine ⟨P + t₁ • v, P + t₂ • v, (lineParam_injective P hv).ne ht, ?_⟩
  intro Z
  constructor
  · rintro ⟨⟨t, rfl⟩, hz⟩
    rcases (hroots t).mp hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨t₁, rfl⟩, (hroots t₁).mpr (Or.inl rfl)⟩
    · exact ⟨⟨t₂, rfl⟩, (hroots t₂).mpr (Or.inr rfl)⟩

/-- The secant conclusion for a line with any choice of base point. -/
theorem line_circle_of_mem (hF : hasPositiveSquareRoots F) {A v P C : Plane F} {r : F}
    (hr : 0 < r) (hv : v ≠ 0) (hP : P ∈ affineLine A v) (hinside : squaredLength (P - C) < r ^ 2) :
    ∃ X Y : Plane F, X ≠ Y ∧ ∀ Z : Plane F,
      (Z ∈ affineLine A v ∧ squaredLength (Z - C) = r ^ 2) ↔ Z = X ∨ Z = Y := by
  rw [affineLine_eq_of_mem hP]
  exact line_circle hF C r P v hr hv hinside

end JointGeometry.CoordinateMetric

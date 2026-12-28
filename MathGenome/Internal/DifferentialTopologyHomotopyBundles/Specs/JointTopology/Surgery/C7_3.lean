import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHemisphere

noncomputable section
namespace JointTopology.Twisted
open HandleData SHemisphere Set Topology
open scoped ContDiff
variable {n : ℕ}

def direction (x : V n) (hx : x ≠ 0) : Sphere n :=
  ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

open Classical in
def cone (h : Sphere n → Sphere n) (x : V n) : V n :=
  if hx : x = 0 then 0 else ‖x‖ • (h (direction x hx)).val

/-- Smoothness tested solely on the embedded unit sphere. Values of
the representative outside the sphere are immaterial. -/
def regular (h : Sphere n → Sphere n) : Prop :=
  ∃ f : V n → V n, (∀ u : Sphere n, f u.val = (h u).val) ∧
    ContDiffOn ℝ ∞ f {x | ‖x‖ = 1}

def diffeo (h : Equiv.Perm (Sphere n)) : Prop := regular h ∧ regular h.symm

/-- Time outside the closed interval is ignored. Only forward joint
smoothness is required. -/
def isotopic (h : Equiv.Perm (Sphere n)) : Prop :=
  ∃ (A : V n ≃ₗᵢ[ℝ] V n) (H : ℝ → Equiv.Perm (Sphere n)),
    (∀ u, (H 0 u).val = A u.val) ∧ H 1 = h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, diffeo (H t)) ∧
    ∃ f : ℝ × V n → V n, (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Sphere n, f (t,u.val) = (H t u).val) ∧
      ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ {x | ‖x‖ = 1})

/-- The underlying quotient is realized on Round. Use the first open
disk itself as coordinates at its center. Elsewhere use the ordinary
round structure. The punctured first patch checks both transitions on
the overlap. The seam uses the second boundary as parameter. -/
def spheresType : Prop := ∀ n : ℕ, 2 ≤ n → ∀ h : Equiv.Perm (Sphere n), diffeo h →
  ∃ (i j : Disk n → Round n) (F G : V n → V n × ℝ) (C : V n × ℝ → V n × ℝ),
    IsQuotientMap (Sum.elim i j) ∧ IsEmbedding i ∧ IsEmbedding j ∧
    (∀ x y, i x = j y ↔ ∃ u : Sphere n, edge u = x ∧ edge (h u) = y) ∧
    (∀ x, (i x).val = F x.val ∧ (j x).val = G x.val) ∧
    IsOpen (i '' {x | ‖x.val‖ < 1}) ∧
    smoothPatch {x | ‖x‖ < 1 ∧ x ≠ 0} F ∧ smoothPatch {x | ‖x‖ < 1} G ∧
    (∀ (u : Sphere n) (t : ℝ) (_ht : |t| < 1/4) (ht' : |t| < 1),
      C ((h u).val, t) = (if t ≤ 0 then i (radial u t ht') else j (radial (h u) t ht')).val) ∧
    smoothPatch {p : V n × ℝ | ‖p.1‖ = 1 ∧ |p.2| < 1/4} C ∧
    (isotopic h → smoothPatch {x | ‖x‖ < 1} F)
end JointTopology.Twisted

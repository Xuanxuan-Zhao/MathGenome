import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandDisk

noncomputable section
namespace JointTopology.Bands.Fitting
open HandleData SmoothManifolds Set
universe u

def c : ℝ := 3/5
def σ (b : Prop) [Decidable b] (ξ : ℝ) : ℝ := if b then 1 else ξ

theorem sign_sq (x : Sphere 1) : (x.val 0)^2 = 1 := by
  have h : ‖x.val‖^2 = 1 := by rw [x.property, one_pow]
  simpa [EuclideanSpace.real_norm_sq_eq] using h

theorem σ_sq (b : Prop) [Decidable b] (x : Sphere 1) : σ b (x.val 0)^2 = 1 := by
  unfold σ
  split
  · norm_num
  · exact sign_sq x

def point (b : Prop) [Decidable b] (z : Wall 1 1) : V 2 :=
  !₂[z.1.val 0 * Real.sqrt (1-c^2*(z.2.val 0)^2), σ b (z.1.val 0) * c * z.2.val 0]

theorem point_norm (b : Prop) [Decidable b] (z : Wall 1 1) : ‖point b z‖ = 1 := by
  have ht : (z.2.val 0)^2 ≤ 1 := by
    have h : ‖z.2.val‖^2 ≤ 1 := by nlinarith [z.2.property,norm_nonneg z.2.val]
    simpa [EuclideanSpace.real_norm_sq_eq] using h
  have h : ‖point b z‖^2 = (point b z 0)^2 + (point b z 1)^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change ‖point b z‖^2 = (z.1.val 0 * Real.sqrt (1-c^2*(z.2.val 0)^2))^2 +
    (σ b (z.1.val 0) * c * z.2.val 0)^2 at h
  rw [mul_pow, mul_pow, mul_pow, sign_sq, σ_sq, Real.sq_sqrt (by unfold c; linarith)] at h
  nlinarith [norm_nonneg (point b z)]

def standard (b : Prop) [Decidable b] (z : Wall 1 1) : Disk 2 :=
  ⟨point b z,(point_norm b z).le⟩

def X (u v : ℝ) := Real.sqrt (1-c^2+v-u)
def Z (η v : ℝ) := η * Real.sqrt (c^2-v)

def diskVec (b : Prop) [Decidable b] (r : Rim 1 1) (u v : ℝ) : V 2 :=
  !₂[r.1.val 0 * X u v, σ b (r.1.val 0) * Z (r.2.val 0) v]

def bandVec (r : Rim 1 1) (u v : ℝ) : V 1 × V 1 :=
  let z := Z (r.2.val 0) v
  (!₂[r.1.val 0 * (2-X u v)/(2-Real.sqrt (1-z^2))], !₂[z/c])

variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

def Param (W : Body.{u} 2) (d : Disk 2 ≃ₜ W.X) : Prop :=
  (∀ p, matchesAt (ambient Subtype.val) (charts W.smooth) d p) ∧
  ∀ p, d p ∈ boundary W.smooth ↔ ‖p.val‖ = 1

structure Fitted (A : Attachment W Y a) (b : Prop) [Decidable b] (ρ : ℝ)
    (d : Disk 2 ≃ₜ W.X) (k : Handle 1 1 ≃ₜ Handle 1 1) : Prop where
  disk : Param W d
  band : ∀ p, matchesAt (handlePlots 1 1) (handlePlots 1 1) k p
  walls : k '' range wall = range wall
  free : k '' freeFace 1 1 = freeFace 1 1
  meet : ∀ z z', d (standard b z) = a z' ↔ k (wall z) = wall z'
  left : ∀ (r : Rim 1 1) (p : leftHalf A.rounding.radius), p.val ∈ square ρ →
    (d.symm (A.rounding.left (r,p))).val = diskVec b r p.val.1 p.val.2
  right : ∀ (r : Rim 1 1) (p : quadrant A.rounding.radius), p.val ∈ square ρ →
    let q := k.symm (A.rounding.right (r,p))
    (q.1.val,q.2.val) = bandVec r p.val.1 p.val.2

def fitCornersType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a)
    (b : Prop) [Decidable b] (d : Disk 2 ≃ₜ W.X), Param W d →
    (∀ z, d (standard b z) = a z) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min A.rounding.radius (1/100) ∧
      ∃ d' k, Fitted A b ρ d' k

end JointTopology.Bands.Fitting

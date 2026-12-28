import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare

noncomputable section
namespace JointTopology.Bands.Seams
open HandleData Fitting Topology Set
universe u
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

structure CoreMaps (A : Attachment W Y a) (i : W.X → Y.X)
    (j : Handle 1 1 → Y.X) : Prop where
  left : IsEmbedding i
  right : IsEmbedding j
  meet : ∀ x p, i x = j p ↔ ∃ z, a z = x ∧ wall z = p
  cover : range i ∪ range j =
    (A.rounding.chart '' {p | p.2.val.1 < 0 ∧ p.2.val.2 < 0})ᶜ
  diskCoord : ∀ p : Rim 1 1 × leftHalf A.rounding.radius, ∃ q : A.rounding.domain,
    q.val = p.2.val ∧ i (A.rounding.left p) = A.rounding.chart (p.1,q)
  bandCoord : ∀ p : Rim 1 1 × quadrant A.rounding.radius, ∃ q : A.rounding.domain,
    q.val = p.2.val ∧ j (A.rounding.right p) = A.rounding.chart (p.1,q)
  disk_plots : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) i x
  band_plots : ∀ p, matchesAt (handlePlots 1 1) (charts Y.smooth) j p

def L (z : ℝ) := Real.sqrt (1-z^2)

def window : Set Plane := {p | |p.2| < c ∧ 0 < p.1 ∧ p.1 < 3/2}

def CrossingAt (i : W.X → Y.X) (j : Handle 1 1 → Y.X)
    (d : Disk 2 ≃ₜ W.X) (k : Handle 1 1 ≃ₜ Handle 1 1)
    (b : Prop) [Decidable b] (ξ : Sphere 1) (z : ℝ) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ (L z,z) ∈ U ∧ U ⊆ window ∧
    ∃ f : U → Y.X, openProduct (ambient Subtype.val) (charts Y.smooth) f ∧
      (∀ p : U, p.val.1 ≤ L p.val.2 →
        ∃ x : Disk 2, x.val = !₂[ξ.val 0 * p.val.1, σ b (ξ.val 0) * p.val.2] ∧
          f p = i (d x)) ∧
      (∀ p : U, L p.val.2 ≤ p.val.1 →
        ∃ x : Handle 1 1, x.1.val = !₂[ξ.val 0 * (2-p.val.1)/(2-L p.val.2)] ∧
          x.2.val = !₂[p.val.2/c] ∧ f p = j (k x))

def Crossing (i : W.X → Y.X) (j : Handle 1 1 → Y.X)
    (d : Disk 2 ≃ₜ W.X) (k : Handle 1 1 ≃ₜ Handle 1 1)
    (b : Prop) [Decidable b] : Prop :=
  ∀ (ξ : Sphere 1) (z : ℝ), |z| < c → CrossingAt (W := W) (Y := Y) i j d k b ξ z

def fitSeamsType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a)
    (b : Prop) [Decidable b] (ρ : ℝ), 0 < ρ → ρ < min A.rounding.radius (1/100) →
    ∀ (d : Disk 2 ≃ₜ W.X) (k : Handle 1 1 ≃ₜ Handle 1 1), Fitted A b ρ d k →
    ∀ (e : ℝ) (φ : RoundCompare.Profile e), 0 < e → e < ρ/100 →
    A.rounding.graph = -φ.f →
    ∀ (i : W.X → Y.X) (j : Handle 1 1 → Y.X), CoreMaps A i j →
    ∃ d' k', Fitted A b (ρ/2) d' k' ∧ Crossing (W := W) (Y := Y) i j d' k' b

end JointTopology.Bands.Seams

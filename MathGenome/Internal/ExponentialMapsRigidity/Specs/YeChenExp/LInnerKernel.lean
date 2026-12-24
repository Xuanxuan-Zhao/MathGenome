import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturns

open Set Filter D12Complex
open scoped Topology

namespace Specs.YeChenExp.LInnerKernel

open CAnnulus CAnnulusDef CReturnDef CNesting Limits LReturns Scales Geometry

/-- Rescale a plane set by the positive length scale at the same index. -/
def rescaledDisk (r : ℕ → ℝ) (D : ℕ → Set ℂ) (n : ℕ) : Set ℂ :=
  (fun z : ℂ => (r n : ℂ) * z) ⁻¹' D n

def inwardStrip (I : Set ℝ) (x σ : ℝ) : Set ℂ :=
  {z ∈ returnStrip I | 0 < σ * (z.re - x)}

/-- A domain is seen from the mark if each of its compact subsets is
eventually inside the varying disks. -/
def diskKernel (l : Filter ℕ) (D : ℕ → Set ℂ) (w : ℂ) : Set ℂ :=
  ⋃₀ {G | IsDomain G ∧ w ∈ G ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ G → ∀ᶠ n in l, K ⊆ D n}

/-- The zero-iterate part of the embedded annulus conclusions, for the same
branches on enlarging the compact interval around the fixed section. -/
def IsSectionAnnulus (U : FreeUltrafilter) {H : ℕ → ℝ}
    (Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ) (chart : ℕ → ℂ → ℂ)
    (f : ℂ → ℂ) (p q : ℕ → ℕ) (a b : ℝ) (I : Set ℝ) (x σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  ∀ α γ, IsAnnulusInterval I α γ → x ∈ Ioo α γ →
    (∀ᶠ n in freeFilter U, AnnulusNestingOn (Φ n) id α γ σ) ∧
    ∀ s t : ℝ, α < s → s ≤ t → t < γ →
      ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U,
        ∀ j : ℤ, AnnulusChartOn (Φ n) id
          (annulusIterateChart f (chart n) (p n) (q n) j)
          (annulusBaseHeight (p n) (q n) a b j) α γ σ x s t R ε

/-- For a prescribed section, one choice of return branches and inward sign
provides the zero-iterate annulus conclusions on every fixed compact interval
containing the section. -/
def section_annulus_type : Prop :=
  ∀ {U : FreeUltrafilter} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ℕ → ℂ → ℂ} {p q : ℕ → ℕ} {a b x : ℝ},
    ReturnData U.1 f I chart p q a b → x ∈ I →
    ∃ (V W : ℕ → Set ℂ) (σ : ℝ),
      IsSectionAnnulus U
        (fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b)
        chart f p q a b I x σ

def inner_disk_kernel_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {d p q : ℕ → ℕ}
    {I : Set ℝ} {P : ℂ → ℂ} {a b x σ : ℝ} {v : ℂ} {V W : ℕ → Set ℂ},
    let A := returnComponent c U r d v
    let chart := fun n Z => (r n : ℂ) * P Z
    let Φ := fun n => annulusPhi (Exp.f c) (chart n) (V n) (W n) (p n) (q n) a b
    let D := rescaledDisk r (fun n => annulusInnerDisk (Φ n) x)
    let G := P '' inwardStrip I x σ
    c ≠ 0 → IsScale U r → PositiveTime U d →
    v ∈ identityConvergenceSet c U r d →
    IsBiholomorphism (returnStrip I) A P →
    ReturnData U.1 (Exp.f c) I chart p q a b →
    x ∈ I → IsSectionAnnulus U Φ chart (Exp.f c) p q a b I x σ →
    (∀ᶠ n in freeFilter U, (0 : ℂ) ∉ closure (D n)) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ G → ∀ᶠ n in freeFilter U, K ⊆ D n) ∧
    ∀ w ∈ G, diskKernel (freeFilter U) D w = G

def inner_disk_riemann_limit_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {d p q : ℕ → ℕ}
    {I : Set ℝ} {P : ℂ → ℂ} {a b x σ : ℝ} {v : ℂ} {V W : ℕ → Set ℂ},
    let A := returnComponent c U r d v
    let chart := fun n Z => (r n : ℂ) * P Z
    let Φ := fun n => annulusPhi (Exp.f c) (chart n) (V n) (W n) (p n) (q n) a b
    let D := rescaledDisk r (fun n => annulusInnerDisk (Φ n) x)
    let G := P '' inwardStrip I x σ
    c ≠ 0 → IsScale U r → PositiveTime U d →
    v ∈ identityConvergenceSet c U r d →
    IsBiholomorphism (returnStrip I) A P →
    ReturnData U.1 (Exp.f c) I chart p q a b →
    x ∈ I → IsSectionAnnulus U Φ chart (Exp.f c) p q a b I x σ →
    ∀ w ∈ G,
      let R := normalizedRiemannPair G w
      let Rn := fun n => normalizedRiemannPair (D n) w
      IsNormalizedRiemannPair G w R.1 R.2 ∧
      (∀ᶠ n in freeFilter U, IsNormalizedRiemannPair (D n) w (Rn n).1 (Rn n).2) ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => Base.unitDisk) Base.unitDisk
        (fun n => (Rn n).1) R.1 ∧
      HolomorphicConvergesOn (freeFilter U) D G (fun n => (Rn n).2) R.2 ∧
      ∀ {u v : ℂ} {un vn : ℕ → ℂ}, u ∈ G → v ∈ G →
        Tendsto un (freeFilter U) (𝓝 u) → Tendsto vn (freeFilter U) (𝓝 v) →
        Tendsto (fun n => hyperbolicDistance (D n) (un n) (vn n)) (freeFilter U)
          (𝓝 (hyperbolicDistance G u v))

end Specs.YeChenExp.LInnerKernel

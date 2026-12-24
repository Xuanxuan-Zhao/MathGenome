import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L241
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus

/-! Proposition 24.2, the inward direction at the scale of consecutive records. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.L242

open CReturnDef CAnnulusDef CNesting CAnnulus LRecordChart

/-- The uniterated embedded annulus in the record chart, with its central seam. -/
def RecordAnnulusOn {ι : Type} (l : Ultrafilter ι) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b A B σ : ℝ) (U V : ι → Set ℂ) : Prop :=
  let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  (∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id A B σ ∧
    ∀ x ∈ Icc A B, Φ i x (↑(0 : ℝ)) = chart i (x : ℂ)) ∧
  ∀ x ∈ Ioo A B, ∀ u v : ℝ, A < u → u ≤ v → v < B →
    ∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j : ℤ,
      AnnulusChartOn (Φ i) id (annulusIterateChart f (chart i) (p i) (q i) j)
        (annulusBaseHeight (p i) (q i) a b j) A B σ x u v R η

/-- The sign test applies to the same annulus in either order of the returns.
The modulus lower bound concerns the forward orbit of the center, uniformly
up to the common total time. -/
def recordAnnulusOrientation_type : Prop :=
  ∀ {ι : Type} (l : Ultrafilter ι) (c : ℂ) (α ε : ℝ)
    (r s : ι → ℝ) (w ξ : ι → ℂ) (p q : ι → ℕ) (a b A B σ : ℝ)
    (U V : ι → Set ℂ),
    c ≠ 0 → 0 < α → (ε = 1 ∨ ε = -1) →
    A < -1 → 1 < B → (σ = 1 ∨ σ = -1) →
    Tendsto s l.toFilter (𝓝 0) →
    (∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ i = (ε : ℂ) * (w i / (α : ℂ))) →
    (∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ t ≤ returnTime (p i) (q i),
      r i * (α - δ * s i) ≤ ‖(Exp.f c)^[t] ((r i : ℂ) * w i)‖) →
    let chart := fun i => recordChart (r i) (s i) (w i) (ξ i)
    ReturnData l (Exp.f c) univ chart p q a b →
    RecordAnnulusOn l (Exp.f c) chart p q a b A B σ U V →
    σ = ε

/-- Embedded annuli in every fixed interval containing the two test sections.
On the central seam the side with increasing modulus is inside the section
at zero, and the side with decreasing modulus is outside its closure. -/
def RecordInwardAnnuli {ι : Type} (l : Ultrafilter ι) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b ε : ℝ) : Prop :=
  ∀ A B : ℝ, A < -1 → 1 < B → ∃ U V : ι → Set ℂ,
    let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    RecordAnnulusOn l f chart p q a b A B ε U V ∧
    (∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (annulusInnerDisk (Φ i) 0) ∧
      ∀ x ∈ Icc A B,
        (0 < ε * x → chart i (x : ℂ) ∈ annulusInnerDisk (Φ i) 0) ∧
        (ε * x < 0 → chart i (x : ℂ) ∉ closure (annulusInnerDisk (Φ i) 0)))

/-- At consecutive records the original orientation is constant eventually.
If it is negative, reflect the record coordinate and exchange the two
return times and their lengths. The limiting data keep the same total time,
including when its limiting displacement is zero. The hypotheses allow the
centers and the row displacements to vary as in the finite covers of §25. -/
def recordInwardDirection_type : Prop :=
  ∀ {ι : Type} (l : Ultrafilter ι) (c : ℂ) (α β : ℝ)
    (r s : ι → ℝ) (w ξ : ι → ℂ) (βrow : ι → ℝ) (p T : ι → ℕ) (yT : ι → ℂ),
    c ≠ 0 → (∀ n z, Exp.PeriodicPoint c n z → Exp.Repelling c n z) →
    RecordChartHypotheses l.toFilter c α β r s w ξ βrow p T yT →
    let q := fun i => T i - p i
    let chart := fun i => recordChart (r i) (s i) (w i) (ξ i)
    let ξ' := fun i => w i / (α : ℂ)
    let chart' := fun i => recordChart (r i) (s i) (w i) (ξ' i)
    let M := fun (t : ι → ℕ) i => recordChartIterate c (r i) (s i) (w i) (ξ' i) (t i)
    ∃ (ε a b : ℝ) (p' q' : ι → ℕ),
      ((ε = 1 ∧ p' = p ∧ q' = q ∧ a = 1 ∧ b = 1 + β) ∨
       (ε = -1 ∧ p' = q ∧ q' = p ∧ a = 1 + β ∧ b = 1)) ∧
      (∀ᶠ i in l.toFilter, ξ i = (ε : ℂ) * ξ' i ∧ returnTime (p' i) (q' i) = T i) ∧
      RecordInwardAnnuli l (Exp.f c) chart p q 1 (1 + β) ε ∧
      ReturnData l (Exp.f c) univ chart' p' q' a b ∧
      RecordInwardAnnuli l (Exp.f c) chart' p' q' a b 1 ∧
      TendstoLocallyUniformly (M p') (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter ∧
      TendstoLocallyUniformly (M q') (fun Z => Z - (b : ℂ) * Complex.I) l.toFilter ∧
      TendstoLocallyUniformly (M T) (fun Z => Z + ((a - b : ℝ) : ℂ) * Complex.I) l.toFilter

end Specs.YeChenExp.L242

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

noncomputable section
open Filter Topology
namespace Specs.JointExpansions.AN13.C05_KOROVKIN
open Specs.JointExpansions.AN13.Periodic

universe u

def finiteKorovkin : Prop :=
  ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] {d : ℕ}
    (φ : Fin d → C(K, ℝ)) (hinj : Function.Injective (fun x : K => fun i => φ i x))
    (L : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hc : ∀ i, Tendsto (fun n => L n (φ i)) atTop (𝓝 (φ i)))
    (hq : Tendsto (fun n => L n (∑ i, φ i ^ 2)) atTop (𝓝 (∑ i, φ i ^ 2))),
    ∀ f : C(K, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f)

def intervalKorovkin : Prop :=
  ∀ (a b : ℝ)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₗ[ℝ] C(Set.Icc a b, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hx : Tendsto (fun n => L n (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))) atTop (𝓝 (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))))
    (hs : Tendsto (fun n => L n ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)) ^ 2)) atTop (𝓝 ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)) ^ 2))),
    ∀ f : C(Set.Icc a b, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f)

def circleKorovkin : Prop :=
  ∀ 
    (L : ℕ → C(Periodic.Circle, ℝ) →ₗ[ℝ] C(Periodic.Circle, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hc : Tendsto (fun n => L n (cosMode 1)) atTop (𝓝 (cosMode 1)))
    (hs : Tendsto (fun n => L n (sinMode 1)) atTop (𝓝 (sinMode 1))),
    ∀ f : C(Periodic.Circle, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f)

end Specs.JointExpansions.AN13.C05_KOROVKIN

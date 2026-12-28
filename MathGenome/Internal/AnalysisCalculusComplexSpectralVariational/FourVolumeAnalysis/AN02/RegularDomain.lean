import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.RegularDomain
import MathGenome.Internal.MultivariableAnalysis.D04.C12.RegularDomainRiemannManifoldBridge

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C12.ClassicalRegularDomains.Model
open Topology

namespace FourVolumeAnalysis.AN02.RegularDomain

def RegularOnClosure {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℕ∞ω) (D : Set (E n)) (f : closure D → Y) : Prop :=
  ∃ (U : Set (E n)) (g : E n → Y), IsOpen U ∧ closure D ⊆ U ∧
    ContDiffOn ℝ r g U ∧ ∀ x : closure D, g x = f x

theorem shrinkDefining {n : ℕ} {D U : Set (E n)} {ρ : E n → ℝ} {p : E n}
    (hu : IsOpen U) (hp : p ∈ U) (hr : ContDiffOn ℝ 1 ρ U)
    (hneg : ∀ x ∈ U, x ∈ D ↔ ρ x < 0)
    (hz : ∀ x ∈ U, x ∈ frontier D ↔ ρ x = 0)
    (hne : fderiv ℝ ρ p ≠ 0) : ∃ V ⊆ U, p ∈ V ∧ IsDefiningFunction D V ρ := by
  have hc := (hr.continuousOn_fderiv_of_isOpen hu le_rfl).continuousAt (hu.mem_nhds hp)
  have hn : {x | fderiv ℝ ρ x ≠ 0} ∈ 𝓝 p := hc.eventually_ne hne
  obtain ⟨V, hv, hvo, hpv⟩ := mem_nhds_iff.mp (Filter.inter_mem (hu.mem_nhds hp) hn)
  have hs : V ⊆ U := fun _ hx => (hv hx).1
  exact ⟨V, hs, hpv, hvo, hr.mono hs, fun x hx => hneg x (hs hx),
    fun x hx => hz x (hs hx), fun _ hx _ => (hv hx).2⟩

theorem classical_iff {d : ℕ} (D : Set (E (d+1))) : IsClassicalRegularDomain D ↔
    Bornology.IsBounded D ∧ IsOpen D ∧
    ∀ p ∈ frontier D, ∃ (U : Set (E (d+1))) (ρ : E (d+1) → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 ρ U ∧
      (∀ x ∈ U, x ∈ D ↔ ρ x < 0) ∧
      (∀ x ∈ U, x ∈ frontier D ↔ ρ x = 0) ∧ fderiv ℝ ρ p ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.bounded, h.isOpen, ?_⟩
    intro p hp
    obtain ⟨U, ρ, hu, hr⟩ := h.defining p hp
    exact ⟨U, ρ, hr.isOpen, hu, hr.regular, hr.negative, hr.zero_level,
      hr.nonzero p hu ((hr.zero_level p hu).mp hp)⟩
  · rintro ⟨hb, ho, h⟩
    refine ⟨Nat.succ_pos _, hb, ho, ?_⟩
    intro p hp
    obtain ⟨U, ρ, hu, hpu, hr, hn, hz, hne⟩ := h p hp
    obtain ⟨V, _, hpv, hv⟩ := shrinkDefining hu hpu hr hn hz hne
    exact ⟨V, ρ, hpv, hv⟩

theorem regularDomainInterface :
    Specs.D04.C12.RegularDomainRiemannManifoldBridge.regular_domain_interfaceType :=
  D04.RegularDomainBridge.regular_domain_interface

end FourVolumeAnalysis.AN02.RegularDomain

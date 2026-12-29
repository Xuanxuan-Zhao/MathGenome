import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PlaneComparison

open Filter Topology
open scoped Classical
namespace FourVolumes.AN05.Specs

def pshCombination : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsOpen D →
    ∀ {ι : Type} (s : Finset ι) (c : ι → ℝ) (u : ι → Cn n → EReal),
    (∀ i ∈ s, 0 ≤ c i) →
    (∀ i ∈ s, 0 < c i → IsPlurisubharmonicOn D (u i)) →
    IsPlurisubharmonicOn D (fun z => ∑ i ∈ s, (c i : EReal) * u i z)

def pshMaximum : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → Cn n → EReal), (∀ i ∈ s, IsPlurisubharmonicOn D (u i)) →
    IsPlurisubharmonicOn D (fun z => s.sup' hs (fun i => u i z))

def pshDecreasing : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} (u : ℕ → Cn n → EReal),
    (∀ i, IsPlurisubharmonicOn D (u i)) → (∀ z ∈ D, Antitone fun i => u i z) →
    IsPlurisubharmonicOn D (fun z => ⨅ i, u i z)

def pshGlue : Prop :=
  ∀ {n : ℕ} {D G : Set (Cn n)} {u v : Cn n → EReal},
    IsPlurisubharmonicOn D u → IsPlurisubharmonicOn G v → G ⊆ D →
    (∀ x ∈ D ∩ frontier G, limsup v (𝓝[G] x) ≤ u x) →
    IsPlurisubharmonicOn D (fun z => if z ∈ G then max (u z) (v z) else u z)

end FourVolumes.AN05.Specs

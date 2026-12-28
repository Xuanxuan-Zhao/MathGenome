import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames

noncomputable section
open Bundle
open scoped Bundle
namespace JointTopology.Bundles.Frames
universe u
variable (𝕜 : Type) [RCLike 𝕜] (n : ℕ)

abbrev Region (P : ℝ → Prop) := {v : Std 𝕜 n // P (RCLike.re (pairing v v))}

def Acts {G A : Type} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    (f : G → A → A) : Prop :=
  Continuous (Function.uncurry f) ∧ (∀ a, f 1 a = a) ∧ ∀ g h a, f (g*h) a = f g (f h a)

def Actions : Prop :=
  Acts (fun (g : GeneralLinear 𝕜 n) (a : Line 𝕜 (Std 𝕜 n)) => mapLine g a) ∧
  Acts (fun (g : GeneralLinear 𝕜 n) (a : FullFlag 𝕜 (Std 𝕜 n) n) => mapFlag g a) ∧
  ∀ P : ℝ → Prop, Acts (fun (g : isometryGroup 𝕜 n) (a : Region 𝕜 n P) =>
    (⟨g.val a.val, by rw [g.property]; exact a.property⟩ : Region 𝕜 n P))

variable {𝕜} {X : Type u} [TopologicalSpace X] (V : JointTopology.VBundle 𝕜 X)
  (e : Chart V) [MemTrivializationAtlas e]

def LinearCharts : Prop :=
  (∃ H : {a : Projective V // a.base ∈ e.baseSet} ≃ₜ
      e.baseSet × Line 𝕜 (Std 𝕜 V.rank),
    ∀ a, H a = (⟨a.val.base,a.property⟩, lineCoordinates V e a.val a.property)) ∧
  (∃ H : {a : Flag V // a.base ∈ e.baseSet} ≃ₜ
      e.baseSet × FullFlag 𝕜 (Std 𝕜 V.rank) V.rank,
    ∀ a, H a = (⟨a.val.base,a.property⟩, flagCoordinates V e a.val a.property))

def MetricCharts (m : V.Metric) : Prop :=
  ∃ b : ∀ x : e.baseSet, Std 𝕜 V.rank ≃ₗ[𝕜] V.E x.val,
    (∀ x v w, m.inner x.val (b x v) (b x w) = pairing v w) ∧
    Continuous (fun x => (⟨x.val,b x⟩ : Frame V)) ∧
    ∀ P : ℝ → Prop, ∃ H : (e.baseSet × Region 𝕜 V.rank P) ≃ₜ
      {a : {a : V.Total // P (normSq V m a)} // a.val.1 ∈ e.baseSet},
      ∀ a, (H a).val.val = (⟨a.1.val, b a.1 a.2.val⟩ : V.Total)

def ActionsStatement : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), Actions K r

def LinearChartsStatement : Prop :=
  ∀ {K : Type} [RCLike K] {B : Type u} [TopologicalSpace B]
    (W : JointTopology.VBundle K B) (d : Chart W) [MemTrivializationAtlas d],
    LinearCharts W d

def MetricChartsStatement : Prop :=
  ∀ {K : Type} [RCLike K] {B : Type u} [TopologicalSpace B]
    (W : JointTopology.VBundle K B) (d : Chart W) [MemTrivializationAtlas d]
    (h : W.Metric), MetricCharts W d h

end JointTopology.Bundles.Frames

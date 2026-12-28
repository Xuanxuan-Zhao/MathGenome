import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_02
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

open ExpandedFA.Unbounded Filter Topology
namespace FourVolumeAnalysis.AN09

private theorem compareNorms (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b ∧
    a + b ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, by nlinarith [mul_nonneg ha hb]⟩
  · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - b)])

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem closable_iff_sequence (A : Operator 𝕜 X Y) :
    A.IsClosable ↔ ∀ (x : ℕ → A.domain) (y : Y),
      Tendsto (fun n => (x n : X)) atTop (𝓝 0) →
      Tendsto (fun n => A (x n)) atTop (𝓝 y) → y = 0 := by
  constructor
  · intro h x y hx hy
    apply A.closure.graph_fst_eq_zero_snd (x := 0) _ rfl
    rw [← h.graph_closure_eq_closure_graph]
    exact mem_closure_iff_seq_limit.mpr
      ⟨_, fun n => A.mem_graph (x n), hx.prodMk_nhds hy⟩
  · intro h
    refine ⟨A.graph.topologicalClosure.toLinearPMap, (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
    rintro ⟨u, y⟩ hp (hu : u = 0)
    subst u
    obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp
      (show (0, y) ∈ closure (A.graph : Set (X × Y)) from hp)
    choose x he using fun n => A.mem_graph_iff'.mp (hz n)
    have e : (fun n => ((x n : X), A (x n))) = z := funext he
    rw [← e] at ht
    exact h x y (continuous_fst.continuousAt.tendsto.comp ht) (continuous_snd.continuousAt.tendsto.comp ht)

private theorem restrictedImage (A : Operator 𝕜 X Y) (D : Submodule 𝕜 X) :
    (fun p : graphL2 A => p.val.ofLp) '' {p | p.val.fst ∈ D} =
      ((A.domRestrict D).graph : Set (X × Y)) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hy⟩ := A.mem_graph_iff.mp (show p.val.ofLp ∈ A.graph from p.property)
    have hd : (x : X) ∈ D := hx.symm ▸ (show p.val.ofLp.1 ∈ D from hp)
    exact (A.domRestrict D).mem_graph_iff.mpr ⟨⟨x, hd, x.property⟩, hx, hy⟩
  · intro hz
    obtain ⟨x, rfl⟩ := (A.domRestrict D).mem_graph_iff'.mp hz
    exact ⟨graphPoint A ⟨x, x.property.2⟩, x.property.1, rfl⟩

theorem graphTests : GraphSpec.graphTests := by
  intro 𝕜 X Y _ _ _ _ _ _ _ A
  let f : graphL2 A → X × Y := fun p => p.val.ofLp
  have hf : IsUniformEmbedding f :=
    (WithLp.uniformEquivProd 2 X Y).isUniformEmbedding.comp isUniformEmbedding_subtype_val
  have hr : Set.range f = (A.graph : Set (X × Y)) := by
    ext z
    exact ⟨by rintro ⟨p, rfl⟩; exact p.property,
      fun hz => ⟨⟨WithLp.toLp 2 z, hz⟩, rfl⟩⟩
  refine ⟨?_, ?_, ?_, hf.isEmbedding, hr, ?_, closable_iff_sequence A, ?_, ?_⟩
  · constructor
    · intro x y he
      exact Subtype.ext (congrArg (fun p => (f p).1) he)
    · intro p
      obtain ⟨x, hx⟩ := A.mem_graph_iff'.mp (show f p ∈ A.graph from p.property)
      exact ⟨x, hf.injective hx⟩
  · intro x y
    rw [dist_eq_norm]
    exact WithLp.prod_norm_eq_of_L2 ((graphPoint A x - graphPoint A y : graphL2 A).val)
  · intro x
    dsimp only
    rw [graphNormLaw A, GraphDomain.norm_eq]
    exact compareNorms _ _ (norm_nonneg _) (norm_nonneg _)
  · rw [completeSpace_iff_isComplete_range hf.isUniformInducing, hr]
    exact ⟨fun hc => IsClosed.isComplete hc, fun hc => hc.isClosed⟩
  · intro h
    refine ⟨⟨h.closure_isClosed, A.le_closure⟩, ?_⟩
    rintro B ⟨hb, hab⟩
    apply LinearPMap.le_of_le_graph
    rw [← h.graph_closure_eq_closure_graph]
    exact closure_minimal (LinearPMap.le_graph_of_le hab) hb
  · intro ha D hd
    have hl : A.domRestrict D ≤ A := LinearPMap.domRestrict_le
    have hc := ha.isClosable.leIsClosable hl
    have he : GraphSpec.IsCore A D ↔ (A.domRestrict D).graph.topologicalClosure = A.graph := by
      unfold GraphSpec.IsCore
      rw [and_iff_right ha, and_iff_right hd, hf.isEmbedding.isInducing.dense_iff]
      have hi : f '' {p : graphL2 A | p.val.fst ∈ D} =
          ((A.domRestrict D).graph : Set (X × Y)) := restrictedImage A D
      rw [hi]
      constructor
      · intro h
        refine le_antisymm ?_ ?_
        · exact closure_minimal (LinearPMap.le_graph_of_le hl) ha
        intro z hz
        have hz' : z ∈ Set.range f := by rw [hr]; exact hz
        obtain ⟨p, rfl⟩ := hz'
        exact h p
      · intro h p
        change f p ∈ (A.domRestrict D).graph.topologicalClosure
        rw [h]
        exact p.property
    refine ⟨hc, he, he.trans ?_⟩
    rw [hc.graph_closure_eq_closure_graph]
    exact ⟨LinearPMap.eq_of_eq_graph, congrArg LinearPMap.graph⟩

end FourVolumeAnalysis.AN09

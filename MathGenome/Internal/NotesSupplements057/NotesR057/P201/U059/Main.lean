import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.BoundedEmbedding
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Distribution

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Graph
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Inverse
/-! R057-P2-01-059. Assembly of the compact inverse on complex L². -/
open MeasureTheory P201
namespace NotesR057.P201.U059
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem empty_spaces_conditional : Specs.NotesR057.P201.U059.empty_spaces := by
  intro m Ω he
  have hz : P201Specs.domainMeasure Ω = 0 := by
    change volume.restrict (Ω : Set (Space (m+1))) = 0
    rw [he, Measure.restrict_empty]
  have hH (f : Hℂ Ω) : f = 0 := by
    apply MeasureTheory.Lp.ext
    rw [Filter.EventuallyEq, ae_iff]
    have hzSet (s : Set (Space (m+1))) : P201Specs.domainMeasure Ω s = 0 := by rw [hz]; simp
    exact hzSet _
  have hb : Bornology.IsBounded (Ω : Set (Space (m+1))) := by
    rw [he]
    exact Bornology.isBounded_empty
  refine ⟨hH, fun u => (boundedEmbedding m Ω hb).1 ?_⟩
  exact (hH (Jℂ Ω u)).trans (hH (Jℂ Ω 0)).symm

theorem compact_dirichlet_inverse_conditional
    (form : Specs.NotesR057.P201.U059.exists_coefficientFormC)
    (graph : Specs.NotesR057.P201.U059.graph_variational)
    (components : Specs.NotesR057.P201.U059.variational_components)
    (inv : Specs.NotesR057.P201.U059.inverse) :
    Specs.NotesR057.P201.U059.compact_dirichlet_inverse := by
  intro m Ω hΩ A hA κ hk hell hs
  obtain ⟨hi, hd, hc⟩ := boundedEmbedding m Ω (Dirichlet.lipschitz_isBounded Ω hΩ)
  obtain ⟨a, ha⟩ := form Ω A hA
  obtain ⟨T, hT, hR, hg, hinj, hdense, hadj, hpos, _, hcompact, _, hself,
    hdom, hdL, hpL⟩ := inv Ω hΩ A hA κ hk hell hs a ha
  have hv := graph Ω A a ha
  refine ⟨hi, hd, hc, a, ha, T, hT, hR, ?_, hv, fun x f => (hg x f).trans eq_comm,
    hdom, hdL, hself, hpL, hcompact, hadj, hpos, hinj, hdense, ?_,
    fun x => (hg _ _).mp ((L Ω a).mem_graph x)⟩
  · intro x f
    exact (hv x f).trans (exists_congr fun u => and_congr_right fun _ =>
      (components Ω A hA u f).trans (distribution_iff_solves Ω A hA u f).symm)
  · intro f
    obtain ⟨u, hu, huf⟩ := (L Ω a).mem_graph_iff.mp ((hg _ f).mpr rfl)
    dsimp only at hu huf
    refine ⟨by rw [← hu]; exact u.property, ?_⟩
    exact (congrArg (L Ω a) (Subtype.ext hu.symm)).trans huf

end NotesR057.P201.U059

theorem _root_.«NotesR057».«P201».«U059».«compact_dirichlet_inverse» : _root_.«Specs».«NotesR057».«P201».«U059».«compact_dirichlet_inverse» :=
  @_root_.«NotesR057».«P201».«U059».«compact_dirichlet_inverse_conditional» (@_root_.«NotesR057».«P201».«U059».«exists_coefficientFormC») (@_root_.«NotesR057».«P201».«U059».«graph_variational») (@_root_.«NotesR057».«P201».«U059».«variational_components») (@_root_.«NotesR057».«P201».«U059».«inverse»)
theorem _root_.«NotesR057».«P201».«U059».«empty_spaces» : _root_.«Specs».«NotesR057».«P201».«U059».«empty_spaces» :=
  @_root_.«NotesR057».«P201».«U059».«empty_spaces_conditional»

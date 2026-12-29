import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Clock

open Set D13Unified Filter
open scoped Topology
namespace FourVolumes.EQ02.Process
universe u

theorem process_with_clock : withClock.{u} := by
  intro E _ _ _ F s ξ hu hs
  let I := (F.maximalInterval s ξ).carrier
  let x := F.solutionCurve s ξ
  let A := fun (_ : ℝ) (q : ℝ × E) => ((1 : ℝ), F.eval q.1 q.2)
  let D := (univ : Set ℝ) ×ˢ F.domain
  let z := fun h => (s + h, x (s + h))
  let U := {q : (ℝ × E) × ℝ | q.1 ∈ F.domain}
  let f := fun t y (_ : ℝ) => F.eval t y
  obtain ⟨mx, bx, _, _, _, largest, _⟩ := Canonical.canonical F s ξ hu hs
  have lift := Clock.augment_ivp (U := U) (f := f) (p := 0) (s := s) (ξ := ξ)
    (I := I) (x := x) ⟨mx.1, bx⟩
  have hz : ClassicalIVP D A (Clock.elapsed s I) z 0 (s, ξ) := by
    obtain ⟨⟨hi, hg, hc, hv, hd⟩, h0, he⟩ := lift
    refine ⟨⟨hi, fun h hh => ⟨mem_univ _, (hg h hh).2⟩, hc.fst, hv.fst, ?_⟩,
      h0, congrArg Prod.fst he⟩
    exact fun h hh => (ContinuousLinearMap.fst ℝ (ℝ × E) ℝ).hasFDerivAt.comp_hasDerivWithinAt h (hd h hh)
  have all : ∀ J w, ClassicalIVP D A J w 0 (s, ξ) →
      ExtendsCurve J w (Clock.elapsed s I) z := by
    intro J w hw
    let W := fun h => (w h, (0 : ℝ))
    have hw' : ClassicalIVP (univ ×ˢ U) (Clock.autonomous f) J W 0 ((s, ξ), 0) := by
      obtain ⟨⟨hi, hg, hc, hv, hd⟩, h0, he⟩ := hw
      exact ⟨⟨hi, fun h hh => ⟨mem_univ _, (hg h hh).2⟩, hc.prodMk continuousOn_const,
        hv.prodMk continuousOn_const, fun h hh =>
          (hd h hh).prodMk (hasDerivWithinAt_const h J (0 : ℝ))⟩, h0, by simp [W, he]⟩
    have ext := largest _ _ (Clock.recover_ivp hw')
    have mem : ∀ h ∈ J, s + h ∈ Clock.absolute s J := by simp [Clock.absolute]
    refine ⟨fun h hh => ext.1 (mem h hh), ?_⟩
    intro h hh
    exact Prod.ext (Clock.coordinates hw' hh).1.symm
      (by simpa [Clock.recover, W, x, z] using ext.2 (mem h hh))
  refine ⟨⟨hz.1, ?_⟩, hz.2, ?_, ?_⟩
  · intro J w hw ext
    exact (all J w ⟨hw, ext.1 hz.2.1, (ext.2 hz.2.1).trans hz.2.2⟩).1
  · intro J w mw bw
    have e := all J w ⟨mw.1, bw⟩
    have sub := mw.2 _ _ hz.1 e
    exact ⟨Subset.antisymm sub e.1, fun _ h => e.2 (sub h)⟩
  · intro r hr
    obtain ⟨_, _, _, _, _, _, unique, _⟩ :=
      Canonical.canonical F r (x r) hu (mx.1.2.1 r hr)
    obtain ⟨eq, val⟩ := unique I x mx ⟨hr, rfl⟩
    exact ⟨eq, fun t ht => val (eq.symm ▸ ht : t ∈ (F.maximalInterval r (x r)).carrier)⟩

theorem ordered_composition : ordered.{u} := by
  intro E _ _ _ F hu s ξ hs
  constructor
  · obtain ⟨a, _, x, hx, h0, he⟩ := peano_local (f := F.eval)
      (mem_interior_iff_mem_nhds.mpr (F.isOpen_domain.mem_nhds hs)) F.continuousOn_eval
    obtain ⟨J, y, my, ext, _⟩ := hx.exists_maximal_extension F.isOpen_domain F.continuousOn_eval
    exact ⟨J, y, my, ext.1 h0, (ext.2 h0).trans he⟩
  intro I x hx r hr t ht _ hrt J y my by0
  rcases hrt.eq_or_lt with rfl | lt
  · exact by0
  have sub := hx.1.1.1.out hr ht
  have piece := hx.1.restrict
    ⟨ordConnected_Icc, ⟨_, left_mem_Icc.mpr lt.le, _, right_mem_Icc.mpr lt.le, lt.ne⟩⟩ sub
  have agree : EqOn y x (J ∩ Icc r t) := by
    intro b hb
    have sj := my.1.1.1.out by0.1 hb.1
    have si : Icc r b ⊆ I := (Icc_subset_Icc le_rfl hb.2.2).trans sub
    have closed : IsClosed ({a | y a = x a} ∩ Icc r b) := by
      rw [inter_comm]
      exact ((my.1.2.2.1.mono sj).prodMk (hx.1.2.2.1.mono si)).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_eq continuous_fst continuous_snd)
    refine closed.Icc_subset_of_forall_mem_nhdsWithin by0.2 ?_ (right_mem_Icc.mpr hb.2.1)
    intro a ha
    have m : a ∈ Icc r b := ⟨ha.2.1, ha.2.2.le⟩
    have near : (J ∩ I) ∩ Ici a ∈ 𝓝[>] a := by
      apply mem_of_superset (Icc_mem_nhdsGT ha.2.2)
      intro c hc
      have mc : c ∈ Icc r b := ⟨ha.2.1.trans hc.1, hc.2⟩
      exact ⟨⟨sj mc, si mc⟩, hc.1⟩
    exact nhdsWithin_le_of_mem near (hu J y I x my.1 hx.1 a ⟨sj m, si m⟩ ha.1)
  obtain ⟨w, hw, ey, _⟩ := my.1.glue piece ⟨r, by0.1, left_mem_Icc.mpr lt.le⟩ agree
  have mt := my.2 _ w hw ⟨subset_union_left, ey⟩ (Or.inr (right_mem_Icc.mpr lt.le))
  exact ⟨mt, agree ⟨mt, right_mem_Icc.mpr lt.le⟩⟩

end FourVolumes.EQ02.Process

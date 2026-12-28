import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Splitting
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CoordinateDegree
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws

noncomputable section
namespace FourVolumeAnalysis.AN17
open D04 (E)
open Brouwer Set Metric Splitting
universe u

private theorem boundaryId_hits {n : ℕ} {U : Set (E n)} {F : E n → E n} {y : E n}
    (hf : Brouwer.admissible F U y) (hy : y ∈ U) (fixes : ∀ x ∈ frontier U, F x = x) :
    ∃ x ∈ U, F x = y := by
  let H : ℝ × E n → E n := fun p => p.2 + p.1 • (F p.2 - p.2)
  have hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) :=
    continuous_snd.continuousOn.add (continuous_fst.continuousOn.smul
      ((hf.2.2.1.comp continuous_snd.continuousOn (fun _ h => h.2)).sub
        continuous_snd.continuousOn))
  have hav (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      y ∉ (fun x => H (t,x)) '' frontier U := by
    rintro ⟨x,hx,he⟩
    apply hf.2.2.2
    exact ⟨x,hx,by simpa [H, fixes x hx] using he⟩
  have hd := degree_homotopy H (fun _ => y) hf.1 hf.2.1 hc continuousOn_const hav
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  have h0 : (fun x => H (0,x)) = id := by funext x; simp [H]
  have h1 : (fun x => H (1,x)) = F := by funext x; simp [H]
  rw [h0, h1, degree_id hf.1 hf.2.1 hy] at hd
  exact degree_exists hf (by rw [← hd]; exact one_ne_zero)

private theorem finite_boundaryId_hits {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R)
    (F : V → V) (hc : ContinuousOn F (closedBall 0 R))
    (fixes : ∀ x ∈ sphere 0 R, F x = x) : ∃ x ∈ ball (0 : V) R, F x = 0 := by
  let S : V ≃L[ℝ] E (Module.finrank ℝ V) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have h0 : (0 : V) ∈ ball 0 R := mem_ball_self hR
  have hn : (0 : V) ∉ F '' frontier (ball 0 R) := by
    rw [frontier_ball _ hR.ne']
    rintro ⟨x,hx,he⟩
    rw [fixes x hx] at he
    exact hR.ne (by simpa [mem_sphere, he] using hx)
  have ha := admissible_coordinates S isOpen_ball isBounded_ball
    (by rw [closure_ball _ hR.ne']; exact hc) hn
  have hfix : ∀ z ∈ frontier (S '' ball 0 R), (S ∘ F ∘ S.symm) z = z := by
    have he : S '' frontier (ball 0 R) = frontier (S '' ball 0 R) :=
      S.toHomeomorph.image_frontier _
    rw [← he, frontier_ball _ hR.ne']
    rintro _ ⟨x,hx,rfl⟩
    simp [fixes x hx]
  obtain ⟨_,⟨x,hx,rfl⟩,hz⟩ := boundaryId_hits ha (mem_image_of_mem S h0) hfix
  exact ⟨x,hx,by simpa using S.injective hz⟩

theorem saddle_intersection {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y] (h : Y.IsTopCompl Z)
    {R : ℝ} (hR : 0 < R) (γ : Splitting.admissible Y (D Y R)) :
    ∃ q : D Y R, γ.val q ∈ Z := by
  classical
  let P := Y.projectionOntoL Z h
  let F : Y → Y := fun x => if hx : x ∈ D Y R then P (γ.val ⟨x,hx⟩) else x
  have hf (x : Y) (hx : x ∈ D Y R) : F x = P (γ.val ⟨x,hx⟩) := dite_eq_left hx
  have hc : ContinuousOn F (D Y R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (D Y R).domRestrict F = P ∘ γ.val := funext fun x => hf x x.property
    rw [he]
    exact P.continuous.comp γ.val.continuous
  have fixes (x : Y) (hx : x ∈ sphere 0 R) : F x = x := by
    have hd : x ∈ D Y R := sphere_subset_closedBall hx
    have hb : x ∈ frontier (D Y R) := by rwa [D, frontier_closedBall _ hR.ne']
    rw [hf x hd, γ.property ⟨⟨x,hd⟩,hb⟩]
    exact Submodule.projectionOntoL_apply_left h x
  obtain ⟨x,hx,hz⟩ := finite_boundaryId_hits hR F hc fixes
  have hd : x ∈ D Y R := ball_subset_closedBall hx
  rw [hf x hd] at hz
  exact ⟨⟨x,hd⟩,(Submodule.projectionOntoL_apply_eq_zero_iff h).mp hz⟩

theorem finiteDimensionalSaddle : Expected.finiteDimensionalSaddle.{u} := by
  intro X _ _ _ Y Z _ h hdim R hR J hJ B g c gap
  have : Nontrivial Y := Module.finrank_pos_iff.mp hdim
  have : ProperSpace Y := FiniteDimensional.proper_real Y
  have : CompactSpace (D Y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb : B.Nonempty := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Y))).mpr hR.le
    refine ⟨⟨x,sphere_subset_closedBall hx⟩, ?_⟩
    change x ∈ frontier (D Y R)
    rwa [D, frontier_closedBall _ hR.ne']
  have : Nonempty (D Y R) := ⟨hb.choose⟩
  have hc : IsClosed B := isClosed_frontier.preimage continuous_subtype_val
  have ha : Nonempty (FixedBoundary B g) :=
    ⟨⟨⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩,
      fun _ => rfl⟩⟩
  obtain ⟨a,haGap,haZ⟩ := gap
  have hz : IsGLB (Set.range fun z : Z => J z) (⨅ z : Z, J z) := by
    refine isGLB_csInf (range_nonempty _) ⟨a, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact haZ z
  have hl : (⨅ z : Z, J z) ≤ c := by
    apply (minimaxLevel_isGLB hJ.continuous hb ha).2
    rintro _ ⟨γ,rfl⟩
    obtain ⟨q,hq⟩ := saddle_intersection Y Z h hR γ
    exact le_trans (hz.1 ⟨⟨γ.val q,hq⟩,rfl⟩)
      ((maxEnergy_isGreatest hJ.continuous γ).2 ⟨q,rfl⟩)
  have hlow : a ≤ ⨅ z : Z, J z := le_ciInf haZ
  exact ⟨hz,hl,(fixedBoundaryMinimax hJ hb hc ha
    (haGap.trans_le (hlow.trans hl))).2⟩

end FourVolumeAnalysis.AN17

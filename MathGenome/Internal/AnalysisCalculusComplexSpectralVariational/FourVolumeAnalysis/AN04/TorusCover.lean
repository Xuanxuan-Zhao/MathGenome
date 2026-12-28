import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.TorusSurface
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.LocalQuotientsArithmetic

open D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open D12Complex.LocalQuotientsArithmetic P202Specs.Topology Set Metric
namespace FourVolumeAnalysis.AN04.TorusCover

theorem sheets : Specs.FourVolumeAnalysis.AN04.TorusCover.sheets := by
  intro a b d hd z r _ hr p U
  have shift (x l : ℂ) : x ∈ ball (z + l) r ↔ x - l ∈ ball z r := by
    simp only [mem_ball, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm x z l]
  have pe (x l : ℂ) (hl : l ∈ lattice a b) : p (x - l) = p x := by
    simpa using (periodic_projection a b (x - l) l hl).symm
  have target (l : ℂ) (hl : l ∈ lattice a b) : p '' ball (z + l) r = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - l, (shift x l).mp hx, pe x l hl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + l, (shift _ _).mpr (by simpa), periodic_projection a b x l hl⟩
  let s : (lattice a b) → CoveringSheet p U := fun l =>
    ⟨diskProjection (z + l.val) hd hr, rfl, target l.val l.property⟩
  have disj : (lattice a b : Set ℂ).Pairwise
      (fun l m => Disjoint (ball (z + l) r) (ball (z + m) r)) := by
    intro l hl m hm hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := projection_injOn_ball hd z hr ((shift x l).mp hx) ((shift x m).mp hy)
      ((pe x l hl).trans (pe x m hm).symm)
    exact hne (sub_right_injective h)
  have union : (⋃ l ∈ lattice a b, ball (z + l) r) = p ⁻¹' U := by
    ext x
    simp only [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨l, hl, hx⟩
      rw [← target l hl]
      exact mem_image_of_mem _ hx
    · rintro ⟨y, hy, he⟩
      exact ⟨x - y, (projection_eq_iff x y).mp he.symm,
        (shift _ _).mpr (by simpa)⟩
  refine ⟨⟨(quotient_topology a b).1.isOpenMap _ isOpen_ball, range s, ?_, ?_⟩,
    fun l hl => ⟨s ⟨l, hl⟩, rfl⟩, disj, union⟩
  · rintro _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ hne
    exact disj l.property m.property (fun h => hne (congrArg s (Subtype.ext h)))
  · rw [← union, biUnion_range]
    exact iUnion_subtype (lattice a b : Set ℂ) (fun l => ball (z + l) r)

private theorem positive_cover (a b : ℂ) (ha : a ≠ 0) (hb : 0 < (b / a).im) :
    ∃ d : ℝ, Separation a b d ∧ ∃ S : RiemannSurface (Torus a b),
      S.atlas = quotientAtlas a b d ∧ CompactSpace (Torus a b) ∧
      HolomorphicCovering plane S (projection a b) := by
  obtain ⟨d, hd, _, S, hS, hc⟩ := compact_surface a b ha hb
  obtain ⟨r, hr, hr'⟩ := exists_between (div_pos hd.1 (by norm_num : (0 : ℝ) < 3))
  have surj := (quotient_topology a b).1.surjective
  refine ⟨d, hd, S, hS, hc, ⟨surj, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨_, mem_image_of_mem _ (mem_ball_self hr), (sheets a b d hd x r hr hr').1⟩
  · intro x
    obtain ⟨e, he, ht, hs, hpair⟩ := locally_biholomorphic a b ha hb d hd x r hr hr'
    have hs' (w : ℂ) (hw : w ∈ ball x r) : projection a b w ∈ e.val.source :=
      hs.symm ▸ mem_image_of_mem _ hw
    refine ⟨⟨OpenPartialHomeomorph.refl ℂ, univ_nonempty, isOpen_univ, isPreconnected_univ⟩,
      rfl, e, hS.symm ▸ he, mem_univ x, hs' x (mem_ball_self hr),
      ball x r, ball x r, id, mem_ball_self hr, ?_, ht.ge, hpair⟩
    exact fun w hw => ⟨mem_univ w, hs' w hw⟩

theorem surface_cover : Specs.FourVolumeAnalysis.AN04.TorusCover.surface_cover := by
  intro a b h
  obtain ⟨c, _, ha, hc, he⟩ := PositivePeriods.orient a b h
  -- Transport the whole construction along equality of the period submodules.
  exact (PositivePeriods.quotient_iff a b c he (fun L p =>
    ∃ d : ℝ, (0 < d ∧ ∀ l ∈ L, l ≠ 0 → d ≤ ‖l‖) ∧
    ∃ S : RiemannSurface (ℂ ⧸ L.toAddSubgroup),
      S.atlas = {e | ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ r < d / 3 ∧
        e.val.target = ball z r ∧ EqOn e.val.symm p (ball z r)} ∧
      CompactSpace (ℂ ⧸ L.toAddSubgroup) ∧ HolomorphicCovering plane S p)).mp
    (positive_cover a c ha hc)

theorem correspondence : Specs.FourVolumeAnalysis.AN04.TorusCover.correspondence := by
  intro a b d hd S hS
  obtain ⟨r, hr, hr'⟩ := exists_between (div_pos hd.1 (by norm_num : (0 : ℝ) < 3))
  have iffF (F : Torus a b → RiemannSphere) : ScalarMeromorphic S F ↔
      Periodic a b (F ∘ projection a b) ∧ ScalarMeromorphicOn univ (F ∘ projection a b) := by
    constructor
    · intro hF
      refine ⟨fun z l hl => congrArg F (periodic_projection a b z l hl), ?_⟩
      -- Use a chart centered at each lift, with the prescribed value at the center.
      have localF (z : ℂ) : ScalarMeromorphicOn (ball z r) (F ∘ projection a b) := by
        let e := diskChart z hd hr hr'
        have he : e ∈ S.atlas := by
          rw [hS]
          exact ⟨z, r, hr, hr', rfl, fun _ _ => rfl⟩
        exact hF e he
      have germ (z : ℂ) := (scalar_iff_filled _ _).mp (localF z)
      exact (scalar_iff_filled _ _).mpr ⟨isOpen_univ,
        fun z _ => (germ z).2.1 z (mem_ball_self hr),
        fun z _ => (germ z).2.2 (mem_ball_self hr)⟩
    · rintro ⟨_, hm⟩ e he
      rw [hS] at he
      obtain ⟨_, hmer, hfill⟩ := (scalar_iff_filled _ _).mp hm
      apply scalar_congr _ (descent_in_chart (F := F) rfl he).symm
      exact (scalar_iff_filled _ _).mpr ⟨e.val.open_target,
        fun z _ => hmer z (mem_univ z), hfill.mono (subset_univ _)⟩
  refine ⟨iffF, ?_⟩
  intro f hp hm
  obtain ⟨F, hF, hu⟩ := descent a b RiemannSphere f hp
  exact ⟨F, ⟨(iffF F).mpr (by rw [hF]; exact ⟨hp, hm⟩), hF⟩, fun G hG => hu G hG.2⟩

end FourVolumeAnalysis.AN04.TorusCover

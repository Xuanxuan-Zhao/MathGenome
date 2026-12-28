import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LSAdd
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CoordinateDegree
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LSChoice
noncomputable section
open Set
namespace FourVolumeAnalysis.AN17
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {ι : Type} [Fintype ι]

private theorem add_slice (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (S : X → E) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : ContinuousOn S (closure U)) (V : ι → Set X)
    (hv : ∀ i, IsOpen (V i)) (hsub : ∀ i, V i ⊆ U)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hfix : ∀ x ∈ closure U, x = (S x : X) → x ∈ ⋃ i, V i) :
    Brouwer.finiteDegree (fun x : E => x - S x) (Subtype.val ⁻¹' U) 0 =
    ∑ i, Brouwer.finiteDegree (fun x : E => x - S x) (Subtype.val ⁻¹' V i) 0 := by
  let F := fun x : E => x - S x
  let W : Set E := Subtype.val ⁻¹' U
  let A : ι → Set E := fun i => Subtype.val ⁻¹' V i
  have hw : IsOpen W := ho.preimage continuous_subtype_val
  have bw : Bornology.IsBounded W :=
    isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb
  have hm : MapsTo (Subtype.val : E → X) (closure W) (closure U) :=
    (show MapsTo (Subtype.val : E → X) W U from fun _ h => h).closure continuous_subtype_val
  have cf : ContinuousOn F (closure W) :=
    continuousOn_id.sub (hs.comp continuous_subtype_val.continuousOn hm)
  have hz (x : E) (hx : x ∈ closure W) (he : F x = 0) : ∃ i, x ∈ A i :=
    show ∃ i, x.val ∈ V i from mem_iUnion.mp (hfix x (hm hx) (congrArg Subtype.val (sub_eq_zero.mp he)))
  have hy : (0 : E) ∉ F '' frontier W := by
    rintro ⟨x,hx,he⟩
    rw [hw.frontier_eq] at hx
    obtain ⟨i,hi⟩ := hz x hx.1 he
    exact hx.2 (hsub i hi)
  let L : E ≃L[ℝ] D04.E (Module.finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have ha := Brouwer.admissible_coordinates L hw bw cf hy
  refine (Brouwer.degree_additive ha (fun i => L '' A i)
    (fun i => L.toHomeomorph.isOpenMap _ ((hv i).preimage continuous_subtype_val))
    (fun i => image_mono (preimage_mono (hsub i))) ?_ ?_).2
  · intro i j hij
    exact disjoint_image_of_injective L.injective ((hd hij).preimage _)
  · intro z hz' he
    rw [← show L '' closure W = closure (L '' W) from L.toHomeomorph.image_closure W] at hz'
    obtain ⟨x,hx,rfl⟩ := hz'
    obtain ⟨i,hi⟩ := hz x hx (by simpa using L.injective he)
    exact mem_iUnion.mpr ⟨i, x, hi, rfl⟩


private theorem common_approx {T : ↥(closure U) → X} (hT : CompactMap T)
    (B : Set X) (hB : IsOpen B) (hc : ∀ x : ↥(closure U), x.val = T x → x.val ∈ B) :
    ∃ (E : Submodule ℝ X) (_ : FiniteDimensional ℝ E) (S : X → E),
      ContinuousOn S (closure U) ∧
      (∀ x ∈ closure U, x = (S x : X) → x ∈ B) ∧
      ∀ (W : Set X) (hw : W ⊆ U), Disjoint (frontier W) B →
        Specs.FourVolumeAnalysis.AN17.LSApprox W
          (fun x => T ⟨x.val, closure_mono hw x.property⟩) E S := by
  classical
  let A : Set ↥(closure U) := Subtype.val ⁻¹' Bᶜ
  have hA : IsClosed A := hB.isClosed_compl.preimage continuous_subtype_val
  have hg := compactMap_gap_pos hT hA (fun x hx he => hx (hc x he))
  obtain ⟨d,hd,hdg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have bound (x : ↥(closure U)) (hx : x.val ∉ B) : (d : ℝ) ≤ ‖x.val - T x‖ := by
    have hh := hdg.le.trans (iInf_le (fun p : A => ‖p.val.val - T p.val‖ₑ) ⟨x,hx⟩)
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hh
  obtain ⟨_,E,P,_,hE,_,he,hp',hr,err⟩ := compactMap_approximation hT (d / 4 : ℝ) (by linarith)
  let Q : ↥(closure U) → E := fun x => ⟨P x, he (hr (mem_range_self x))⟩
  let S : X → E := fun x => if h : x ∈ closure U then Q ⟨x,h⟩ else 0
  have eq (x : ↥(closure U)) : S x = Q x := dite_eq_left x.property
  have cs : ContinuousOn S (closure U) := by
    rw [continuousOn_iff_continuous_domRestrict, show (closure U).domRestrict S = Q from funext eq]
    exact hp'.subtype_mk _
  have e (x : ↥(closure U)) : ‖(S x : X) - T x‖ ≤ (d : ℝ) / 4 / 2 := by
    rw [eq]
    exact err x
  refine ⟨E,hE,S,cs,?_,?_⟩
  · intro x hx heq
    by_contra hn
    have h := e ⟨x,hx⟩
    dsimp only at h
    rw [← heq] at h
    exact (not_lt_of_ge (bound ⟨x,hx⟩ hn)) (h.trans_lt (by linarith))
  · intro W hw hdj
    exact ⟨cs.mono (closure_mono hw), (d : ℝ) / 4 / 2, d, by linarith, by linarith,
      fun x => e ⟨x.val, closure_mono hw x.property⟩,
      fun x hx => bound ⟨x.val, closure_mono hw x.property⟩ (disjoint_left.mp hdj hx)⟩

theorem lsDegree_additive :
    Specs.FourVolumeAnalysis.AN17.lsDegree_additive.{u} := by
  unfold Specs.FourVolumeAnalysis.AN17.lsDegree_additive
  intro X _ _ _ U T ho hb ht _ ι _ V hv hs hd hc
  obtain ⟨E,hE,S,cs,hfix,ha⟩ := common_approx (U := U) (T := T) ht _ (isOpen_iUnion hv) hc
  have hu : Disjoint (frontier U) (⋃ i, V i) := by
    rw [ho.frontier_eq]
    exact disjoint_left.mpr fun _ hx hy => hx.2 (iUnion_subset hs hy)
  have hi (i : ι) : Disjoint (frontier (V i)) (⋃ j, V j) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    by_cases hij : i = j
    · subst j
      rw [(hv i).frontier_eq] at hx
      exact hx.2 hj
    have hcl := (hv j).isClosed_compl.closure_subset_iff.mpr
      (show V i ⊆ (V j)ᶜ from fun _ h => disjoint_left.mp (hd hij) h)
    exact hcl (frontier_subset_closure hx) hj
  have he := lsDegree_eq (T := T) E S ho hb (ha U (Subset.refl _) hu)
  refine he.trans ((add_slice E S ho hb cs V hv hs hd hfix).trans ?_)
  exact Finset.sum_congr rfl fun i _ =>
    (lsDegree_eq E S (hv i) (hb.subset (hs i)) (ha (V i) (hs i) (hi i))).symm

theorem lsDegree_zero_of_no_fixed :
    Specs.FourVolumeAnalysis.AN17.lsDegree_zero_of_no_fixed.{u} := by
  unfold Specs.FourVolumeAnalysis.AN17.lsDegree_zero_of_no_fixed
  intro X _ _ _ U T ho hb ht hfr hn
  have add : Specs.FourVolumeAnalysis.AN17.lsDegree_additive.{u} := lsDegree_additive
  unfold Specs.FourVolumeAnalysis.AN17.lsDegree_additive at add
  have h := add (U := U) (T := T) ho hb ht hfr (fun _ : Empty => ∅)
    (fun _ => isOpen_empty) (fun _ => empty_subset _) (fun i => nomatch i)
    (by
      intro x he
      by_cases hx : x.val ∈ U
      · exact (hn x hx he).elim
      · exact (hfr x (by rw [ho.frontier_eq]; exact ⟨x.property,hx⟩) he).elim)
  simpa using h

theorem lsDegree_exists_fixed :
    Specs.FourVolumeAnalysis.AN17.lsDegree_exists_fixed.{u} := by
  unfold Specs.FourVolumeAnalysis.AN17.lsDegree_exists_fixed
  intro X _ _ _ U T ho hb ht hfr hn
  have hz : Specs.FourVolumeAnalysis.AN17.lsDegree_zero_of_no_fixed.{u} := lsDegree_zero_of_no_fixed
  unfold Specs.FourVolumeAnalysis.AN17.lsDegree_zero_of_no_fixed at hz
  by_contra he
  exact hn (hz (U := U) (T := T) ho hb ht hfr fun x hx e => he ⟨x,hx,e⟩)

end FourVolumeAnalysis.AN17

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LSChoice
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CoordinateDegree
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_06

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_07
noncomputable section
open Set
namespace FourVolumeAnalysis.AN17
open Brouwer
open Specs.FourVolumeAnalysis.AN17 (LSApprox LSInteger lsDegreeValue)
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {T : ↥(closure U) → X}

def lsDegree_conditional : Specs.FourVolumeAnalysis.AN17.lsDegreeType.{u} :=
  @lsDegreeValue.{u}

theorem lsApprox_exists_conditional :
    Specs.FourVolumeAnalysis.AN17.lsApprox_exists.{u} := by
  classical
  intro X _ _ U T hc hn
  let A : Set ↥(closure U) := Subtype.val ⁻¹' frontier U
  have ha : IsClosed A := isClosed_frontier.preimage continuous_subtype_val
  obtain ⟨d, hd, hlt⟩ := exists_between (compactMap_gap_pos (T := T) hc ha hn)
  have hp : 0 < d.toReal := ENNReal.toReal_pos hd.ne' (hlt.trans_le le_top).ne
  obtain ⟨s,E,P,_,hf,_,hs,hP,hr,he⟩ :=
    compactMap_approximation (T := T) hc (d.toReal / 4) (by positivity)
  let Q : ↥(closure U) → E := fun x => ⟨P x, hs (hr (mem_range_self x))⟩
  let S : X → E := fun x => if h : x ∈ closure U then Q ⟨x,h⟩ else 0
  have eq : (closure U).domRestrict S = Q := by
    funext x
    simp [Set.domRestrict,S,x.property]
  refine ⟨E,hf,S,continuousOn_iff_continuous_domRestrict.mpr ?_,
    d.toReal / 4 / 2,d.toReal,by positivity,by linarith,?_,?_⟩
  · rw [eq]
    exact hP.subtype_mk _
  · intro x
    change ‖(((closure U).domRestrict S x : E) : X) - T x‖ ≤ _
    rw [eq]
    exact he x
  · intro x hx
    have hl := hlt.le.trans (iInf_le (fun y : A => ‖y.val.val - T y.val‖ₑ) ⟨x,hx⟩)
    rw [← ofReal_norm] at hl
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

private theorem selected (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (S : X → E) (h : LSApprox U T E S) : LSInteger U T (lsDegreeValue U T) :=
  Classical.epsilon_spec (show ∃ k, LSInteger U T k from ⟨_, E, inferInstance, S, h, rfl⟩)

theorem lsDegree_empty_conditional :
    Specs.FourVolumeAnalysis.AN17.lsDegree_empty.{u} := by
  intro X _ _ T
  have h : LSApprox ∅ T ⊥ (fun _ => 0) := by
    refine ⟨continuousOn_const,0,1,le_rfl,by norm_num,?_,?_⟩
    · intro x
      simpa using x.property
    · simp
  obtain ⟨E,hE,S,_,eq⟩ := selected _ _ h
  rw [← eq]
  simp [Specs.FourVolumeAnalysis.AN17.Brouwer.finiteDegreeValue,
    Specs.FourVolumeAnalysis.AN17.Brouwer.degreeValue]

theorem lsDegree_subsingleton_conditional :
    Specs.FourVolumeAnalysis.AN17.lsDegree_subsingleton.{u} := by
  intro X _ _ _ U T hu
  have e : U = univ := eq_univ_of_forall fun x => by
    obtain ⟨y,hy⟩ := hu
    rwa [Subsingleton.elim x y]
  have h : LSApprox U T ⊥ (fun _ => 0) := by
    refine ⟨continuousOn_const,0,1,le_rfl,by norm_num,?_,?_⟩
    · intro x
      simp [Subsingleton.elim (T x) 0]
    · simp [e]
  obtain ⟨E,hE,S,_,eq⟩ := selected _ _ h
  rw [← eq]
  have hh : (Subtype.val ⁻¹' U : Set E).Nonempty := ⟨0, by simp [e]⟩
  simp [Specs.FourVolumeAnalysis.AN17.Brouwer.finiteDegreeValue,
    Specs.FourVolumeAnalysis.AN17.Brouwer.degreeValue,hh, Module.finrank_zero_of_subsingleton]

/-- Transport the coordinate homotopy law to a finite-dimensional normed space. -/
theorem finiteDegree_homotopy_zero [FiniteDimensional ℝ X]
    (H : ℝ × X → X) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t,x) ≠ 0) :
    finiteDegree (fun x => H (0,x)) U 0 = finiteDegree (fun x => H (1,x)) U 0 := by
  let C : X ≃L[ℝ] D04.E (Module.finrank ℝ X) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let K := fun p : ℝ × D04.E (Module.finrank ℝ X) => C (H (p.1, C.symm p.2))
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      admissible (fun x => K (t,x)) (C '' U) (C 0) := by
    apply admissible_coordinates C (F := fun x => H (t,x)) ho hb
    · exact hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
    · rintro ⟨x,hx,he⟩
      exact hn t ht x hx he
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ closure (C '' U)) := by
    apply C.continuous.comp_continuousOn
    apply hc.comp (continuous_fst.prodMk (C.symm.continuous.comp continuous_snd)).continuousOn
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    refine ⟨ht,?_⟩
    change y ∈ closure (C '' U) at hy
    have hcl : C '' closure U = closure (C '' U) := C.toHomeomorph.image_closure U
    rw [← hcl] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change C.symm (C x) ∈ closure U
    simpa using hx
  exact degree_homotopy K (fun _ => C 0) (ha 0 h0).1 (ha 0 h0).2.1 hK
    continuousOn_const (fun t ht => (ha t ht).2.2.2) 0 h0 1 ⟨zero_le_one,le_rfl⟩

private theorem approx_ball {E : Submodule ℝ X} {S : X → E}
    (hs : LSApprox U T E S) (x : ↥(closure U)) (hx : x.val ∈ frontier U) :
    (S x : X) ∈ Metric.ball (T x) ‖x.val - T x‖ := by
  obtain ⟨_,r,d,hr,hd,he,hb⟩ := hs
  rw [Metric.mem_ball, dist_eq_norm]
  linarith [he x,hb x hx]

private theorem approx_ne {E : Submodule ℝ X} {S : X → E}
    (hs : LSApprox U T E S) (x : X) (hx : x ∈ frontier U) : x ≠ (S x : X) := by
  have hm := approx_ball hs ⟨x, frontier_subset_closure hx⟩ hx
  intro eq
  rw [Metric.mem_ball, dist_eq_norm] at hm
  exact (ne_of_lt hm) (congrArg (fun z => ‖z - T ⟨x,frontier_subset_closure hx⟩‖) eq.symm)

private theorem approx_inclusion {E G : Submodule ℝ X} [FiniteDimensional ℝ E]
    (h : E ≤ G) {S : X → E} (hs : LSApprox U T E S) :
    LSApprox U T G (fun x => Submodule.inclusion h (S x)) :=
  ⟨(Submodule.inclusion h).continuous_of_finiteDimensional.comp_continuousOn hs.1, hs.2⟩

private theorem compare_same (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (G : Submodule ℝ X) [FiniteDimensional ℝ G] {S R : X → G}
    (hs : LSApprox U T G S) (hr : LSApprox U T G R) :
    finiteDegree (fun x : G => x - S x) (Subtype.val ⁻¹' U) 0 =
    finiteDegree (fun x : G => x - R x) (Subtype.val ⁻¹' U) 0 := by
  let V : Set G := Subtype.val ⁻¹' U
  have hv : IsOpen V := ho.preimage continuous_subtype_val
  have hbd : Bornology.IsBounded V := isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb
  have hm : MapsTo (Subtype.val : G → X) (closure V) (closure U) :=
    (show MapsTo (Subtype.val : G → X) V U from fun _ h => h).closure continuous_subtype_val
  let H := fun p : ℝ × G => p.2 - ((1 - p.1) • S p.2 + p.1 • R p.2)
  have hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure V) := by
    have hval : ContinuousOn (fun p : ℝ × G => (p.2 : X)) (Icc (0 : ℝ) 1 ×ˢ closure V) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    have hmap : MapsTo (fun p : ℝ × G => (p.2 : X)) (Icc (0 : ℝ) 1 ×ˢ closure V)
        (closure U) := fun _ h => hm h.2
    exact continuous_snd.continuousOn.sub
      (((continuous_const.sub continuous_fst).continuousOn.smul (hs.1.comp hval hmap)).add
        (continuous_fst.continuousOn.smul (hr.1.comp hval hmap)))
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : G) (hx : x ∈ frontier V) :
      H (t,x) ≠ 0 := by
    let y : ↥(closure U) := ⟨x, hm (frontier_subset_closure hx)⟩
    have hy : y.val ∈ frontier U := by
      rw [ho.frontier_eq]
      rw [hv.frontier_eq] at hx
      exact ⟨y.property,hx.2⟩
    have ha := convex_ball (T y) ‖y.val - T y‖ (approx_ball hs y hy) (approx_ball hr y hy)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    intro he
    have eq : (x : X) = (1 - t) • (S x : X) + t • (R x : X) :=
      congrArg (Subtype.val : G → X) (sub_eq_zero.mp he)
    rw [Metric.mem_ball, dist_eq_norm] at ha
    exact (ne_of_lt ha) (congrArg (fun z => ‖z - T y‖) eq.symm)
  simpa [H] using finiteDegree_homotopy_zero H hv hbd hc hn

theorem lsDegree_eq_conditional
    (stabilize : Specs.FourVolumeAnalysis.AN17.Brouwer.finiteDegree_stabilization.{u}) :
    Specs.FourVolumeAnalysis.AN17.lsDegree_eq.{u} := by
  intro X _ _ _ U T E _ S ho hb hs
  obtain ⟨F,hF,R,hr,eq⟩ := selected E S hs
  let G := F ⊔ E
  let : FiniteDimensional ℝ G := Submodule.finiteDimensional_sup F E
  have i : F ≤ G := le_sup_left
  have j : E ≤ G := le_sup_right
  rw [← eq]
  exact (stabilize F G i R ho hb hr.1 (approx_ne hr)).trans
    ((compare_same ho hb G (approx_inclusion i hr) (approx_inclusion j hs)).trans
      (stabilize E G j S ho hb hs.1 (approx_ne hs)).symm)

end FourVolumeAnalysis.AN17

universe v8_closure_2f0a4fc57decab88_u0
theorem _root_.«FourVolumeAnalysis».«AN17».«lsApprox_exists» : _root_.«Specs».«FourVolumeAnalysis».«AN17».«lsApprox_exists».{v8_closure_2f0a4fc57decab88_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«lsApprox_exists_conditional».{v8_closure_2f0a4fc57decab88_u0}
noncomputable def _root_.«FourVolumeAnalysis».«AN17».«lsDegree» : _root_.«Specs».«FourVolumeAnalysis».«AN17».«lsDegreeType».{v8_closure_2f0a4fc57decab88_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«lsDegree_conditional».{v8_closure_2f0a4fc57decab88_u0}
theorem _root_.«FourVolumeAnalysis».«AN17».«lsDegree_empty» : _root_.«Specs».«FourVolumeAnalysis».«AN17».«lsDegree_empty».{v8_closure_2f0a4fc57decab88_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«lsDegree_empty_conditional».{v8_closure_2f0a4fc57decab88_u0}
theorem _root_.«FourVolumeAnalysis».«AN17».«lsDegree_eq» : _root_.«Specs».«FourVolumeAnalysis».«AN17».«lsDegree_eq».{v8_closure_2f0a4fc57decab88_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«lsDegree_eq_conditional».{v8_closure_2f0a4fc57decab88_u0} (@_root_.«FourVolumeAnalysis».«AN17».«Brouwer».«finiteDegree_stabilization».{v8_closure_2f0a4fc57decab88_u0})
theorem _root_.«FourVolumeAnalysis».«AN17».«lsDegree_subsingleton» : _root_.«Specs».«FourVolumeAnalysis».«AN17».«lsDegree_subsingleton».{v8_closure_2f0a4fc57decab88_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«lsDegree_subsingleton_conditional».{v8_closure_2f0a4fc57decab88_u0}

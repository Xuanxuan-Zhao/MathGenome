import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DIntervalBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DIntervalOrientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

noncomputable section
namespace JointTopology.IntervalBoundary
open SmoothManifolds DetData OrientationData BoundaryOrientations Filter Topology
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open IntervalOrientation
open scoped Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {W : Type u} [TopologicalSpace W] {P : JointTopology.Manifold 1 .halfSpace W}
local notation "Ch" => ModelChart 1 ModelKind.halfSpace W
local notation "B" => JointTopology.boundary P

lemma faceCoord (c : Ch) (hc : c ∈ P.smoothStructure.val)
    (p : B) (hp : p.val ∈ c.source) : coord c p.val = 0 :=
  (intrinsicBoundary_iff_chart P c hc p.val hp).mp p.property

lemma weight (z : SmoothOrientation P) (U : JointTopology.Manifold 0 .euclidean B)
    (d : SmoothOrientation U) (hd : IsBoundaryOrientation z d)
    (s : SignedCharts P) (hs : RepresentsSignedCharts z.val s)
    (c : Ch) (hc : c ∈ P.smoothStructure.val) (p : B) (hp : p.val ∈ c.source)
    (a : ℤ) (ha : a = 1 ∨ a = -1)
    (h : IsPositive (d.val p)
      ((exteriorPower.zeroEquiv ℝ (TangentData.TangentSpace U p)).symm (a : ℝ))) :
    -coeff (s.sign c hc ⟨p.val,hp⟩) = a := by
  obtain ⟨t,ht,_⟩ := (DetOrientation.signed_charts U d.val).mp d.property
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists U
  obtain ⟨b,hb,hf⟩ := hd.1.2 c hc ⟨⟨p,hp⟩⟩
  have hpb : p ∈ b.source := by rw [hf.1]; exact hp
  have e := zero_boundary_positivity_from_sign boundary_chart_sign P U hd.1 z d hd.2
    s t hs ht H c hc b hb hf p hpb hp
  rcases ha with rfl|rfl
  · norm_num at h
    simp [coeff,e.1.mp h]
  · norm_num at h
    simp [coeff,e.2.mp h]

lemma coord_inj (c : Ch) {x y : W} (hx : x ∈ c.source) (hy : y ∈ c.source)
    (h : coord c x = coord c y) : x = y := by
  apply c.injOn hx hy
  apply Subtype.ext
  funext i
  exact Subsingleton.elim (0 : Fin 1) i ▸ h

def test (c : Ch) (x y : W) : ℤ :=
  if y ∈ c.source ∧ coord c y < coord c x then 1 else 0

lemma test_const (c : Ch) (x : W) (hx : x ∈ c.source)
    (hclosed : IsClosed {y | y ∈ c.source ∧ coord c y ≤ coord c x}) :
    IsLocallyConstant (fun t : (localPair W x).subspace => test c x t.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro t
  have ht : ContinuousAt (fun u : (localPair W x).subspace => u.val) t :=
    continuous_subtype_val.continuousAt
  by_cases h : t.val ∈ c.source ∧ coord c t.val < coord c x
  · filter_upwards [ht.preimage_mem_nhds (c.open_source.mem_nhds h.1),
      ((contCoord c _ h.1).comp ht).eventually (gt_mem_nhds h.2)] with u hu hv
    exact (ite_eq_left (And.intro hu hv)).trans (ite_eq_left h).symm
  · have hn : t.val ∉ {y | y ∈ c.source ∧ coord c y ≤ coord c x} := by
      rintro ⟨hy,hle⟩
      exact h ⟨hy,hle.lt_of_ne fun e => t.property (coord_inj c hy hx e)⟩
    filter_upwards [ht.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hn)] with u hu
    unfold test
    rw [ite_eq_right h,ite_eq_right (fun a => hu ⟨a.1,a.2.le⟩)]

lemma segmentAt [T2Space W] (c : Ch) (hc : c ∈ P.smoothStructure.val)
    (p : B) (hp : p.val ∈ c.source) {V : Set W} (hv : V ∈ 𝓝 p.val) :
    ∃ (x : Interior B) (γ : C(unitInterval,W)), x.val ∈ c.source ∧ x.val ∈ V ∧
      (∀ t, γ t ∈ c.source) ∧ γ 0 = p.val ∧ 0 < coord c x.val ∧
      coord c x.val < coord c (γ 1) ∧
      IsClosed {y | y ∈ c.source ∧ coord c y ≤ coord c x.val} := by
  let j : ℝ → ModelSpace 1 .halfSpace := fun t =>
    ⟨fun _ => max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩
  have hj : Continuous j := (continuous_pi fun _ => continuous_id.max continuous_const).subtype_mk _
  have ej : j 0 = c p.val := by
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    exact (max_self _).trans (faceCoord c hc p hp).symm
  have hm : j 0 ∈ c.target := ej.symm ▸ c.map_source hp
  let g := c.symm ∘ j
  have he : g 0 = p.val := by simp [g,ej,c.left_inv hp]
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), j t ∈ c.target ∧ g t ∈ V :=
    inter_mem (hj.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hm))
      (((c.symm.continuousAt hm).comp hj.continuousAt).preimage_mem_nhds
        (show V ∈ 𝓝 (g 0) by rwa [he]))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  rw [Real.closedBall_eq_Icc,zero_add] at hs
  have ht {t : ℝ} (h : t ∈ Set.Icc 0 r) : j t ∈ c.target ∧ g t ∈ V :=
    hs ⟨(sub_le_self _ hr.le).trans h.1,h.2⟩
  have hsrc {t : ℝ} (h : t ∈ Set.Icc 0 r) : g t ∈ c.source := c.symm.map_source (ht h).1
  have eq {t : ℝ} (h : t ∈ Set.Icc 0 r) : coord c (g t) = t := by
    unfold coord g
    rw [Function.comp_apply,c.right_inv (ht h).1]
    exact max_eq_left h.1
  have cont {t : ℝ} (h : t ∈ Set.Icc 0 r) : ContinuousAt g t :=
    (c.symm.continuousAt (ht h).1).comp hj.continuousAt
  have mid : r/2 ∈ Set.Icc 0 r := ⟨(half_pos hr).le,(half_lt_self hr).le⟩
  have hpos : 0 < coord c (g (r/2)) := (eq mid).symm ▸ half_pos hr
  have hi : g (r/2) ∉ B := fun h => hpos.ne' (faceCoord c hc ⟨_,h⟩ (hsrc mid))
  let l := Path.segment 0 r
  have hl (t : unitInterval) : l t ∈ Set.Icc 0 r := by
    rw [← segment_eq_Icc hr.le,← Path.range_segment]
    exact ⟨t,rfl⟩
  have hcont : Continuous (g ∘ l) := continuous_iff_continuousAt.mpr
    fun t => (cont (hl t)).comp l.continuous.continuousAt
  refine ⟨⟨_,hi⟩,⟨_,hcont⟩,hsrc mid,(ht mid).2,fun t => hsrc (hl t),?_,hpos,?_,?_⟩
  · exact (congrArg g l.source).trans he
  · change coord c (g (r/2)) < coord c (g (l 1))
    rw [eq mid,eq (hl 1),l.target]
    exact half_lt_self hr
  · have sub : Set.Icc 0 (r/2) ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right mid.2
    have ec : {y | y ∈ c.source ∧ coord c y ≤ coord c (g (r/2))} =
        g '' Set.Icc 0 (r/2) := by
      rw [eq mid]
      ext y
      constructor
      · rintro ⟨hy,hle⟩
        have hy' : coord c y ∈ Set.Icc 0 (r/2) := ⟨(c y).property,hle⟩
        exact ⟨_,hy',coord_inj c (hsrc (sub hy')) hy (eq (sub hy'))⟩
      · rintro ⟨t,h,rfl⟩
        exact ⟨hsrc (sub h),(eq (sub h)).le.trans h.2⟩
    rw [ec]
    exact (isCompact_Icc.image_of_continuousOn
      (show ContinuousOn g (Set.Icc 0 (r/2)) from fun _ h =>
        (cont (sub h)).continuousWithinAt)).isClosed

theorem detection : detectionType.{u} := by
  intro W _ P z U d w hd hw A
  let : T2Space W := P.topologicalManifold.hausdorff
  obtain ⟨s,hs,o,ho⟩ := IntervalOrientation.orientation W P z A
  refine ⟨o,?_⟩
  intro p
  obtain ⟨c,hc,hp⟩ := P.smoothStructure.property.1.1 p.val
  let b := s.sign c hc ⟨p.val,hp⟩
  obtain ⟨V,hV,hsub⟩ := (mem_nhds_subtype c.source ⟨p.val,hp⟩
    {t | s.sign c hc t = b}).mp ((s.locallyConstant c hc).eventually_eq ⟨p.val,hp⟩)
  obtain ⟨x,γ,hx,hv,hγ,e,hpos,hr,hcl⟩ := segmentAt c hc p hp hV
  have es : s.sign c hc ⟨x.val,hx⟩ = b := hsub (a := ⟨x.val,hx⟩) hv
  have hl : coord c (γ 0) < coord c x.val := by rw [e,faceCoord c hc p hp]; exact hpos
  have rep := ho c hc x hx γ hγ hl hr
  rw [es] at rep
  have h1 : test c x.val p.val = 1 := ite_eq_left ⟨hp,by rwa [faceCoord c hc p hp]⟩
  refine ⟨x,test c x.val,_,test_const c x.val hx hcl,h1,?_,rep,?_⟩
  · intro q hn
    apply ite_eq_right
    intro h
    exact hn (Subtype.ext (coord_inj c h.1 hp
      ((faceCoord c hc q h.1).trans (faceCoord c hc p hp).symm)))
  · have h0 : test c x.val (γ 1) = 0 := ite_eq_right fun h => hr.not_gt h.2
    change IntervalOrientation.value (TopCat.of W) (test c x.val)
      (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of W) 0
        (Finsupp.single (edge γ) (coeff b))) = w p
    rw [value_edge]
    simp [edge,e,h0,h1]
    exact weight z U d hd s hs c hc p hp _ (hw p).1 (hw p).2

end JointTopology.IntervalBoundary

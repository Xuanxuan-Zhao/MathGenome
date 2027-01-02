import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandFit
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthPathFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthPathCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthBall
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestMarkedBirth

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
open SideMorse.Simultaneous.Avoidance
universe u
variable {d k r j : ℕ} {C : Region.{u} d} {H : Height C}
  {W : Window H k (r+1)} {F : Sheet C (r+2) k} {a b c : ℝ}

/-- The flow cylinder below the cut is open on the strict time interval.
It is usable even when the original cut is an end. -/
theorem flowTube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (reg : regular C H.h a b)
    {φ : E → level H.h b} (op : openProduct (ambient id) (plotsOn C _) φ) :
    let j := fun x : E × Ioo a b => H.flow.move (φ x.1).val x.2.val
    openProduct (pair (ambient id) (ambient Subtype.val)) (charts C.W.smooth) j ∧
      (∀ x, H.h (j x) = x.2.val) ∧ ∀ x, H.flow.move (j x) b = (φ x.1).val := by
  intro j
  have mb := right_mem_Icc.mpr ab.le
  obtain ⟨tr,prod⟩ := H.flow.travel a b ha hb reg
  obtain ⟨emb,cover,mat⟩ := prod b mb
  let J := fun x : level H.h b × Icc a b => H.flow.move x.1.val x.2.val
  let i : Ioo a b → Icc a b := Set.inclusion Ioo_subset_Icc_self
  have oi : IsOpenEmbedding i := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  let f := Prod.map φ i
  have of' : IsOpenEmbedding f := op.1.prodMap oi
  have mem (x : E) : (φ x).val ∈ slab H.h a b := by
    change H.h (φ x).val ∈ Icc a b
    rw [show H.h (φ x).val = b from (φ x).property]
    exact mb
  have ht (x : E × Ioo a b) : H.h (j x) = x.2.val :=
    (tr _ (mem _) _ (i x.2).property).1
  refine ⟨⟨⟨emb.comp of'.isEmbedding,?_⟩,?_⟩,ht,?_⟩
  · obtain ⟨U,oU,hU⟩ := emb.isInducing.image_eq_isOpen_inter_range of'.isOpen_range
    change J '' range f = U ∩ range J at hU
    have eq : range j = U ∩ H.h ⁻¹' Ioo a b := by
      change range (J ∘ f) = _
      rw [range_comp,hU,show range J = slab H.h a b from cover]
      apply Set.Subset.antisymm
      · intro y hy
        have m : y ∈ J '' range f := by
          rw [hU,show range J = slab H.h a b from cover]
          exact hy
        obtain ⟨_,⟨x,rfl⟩,rfl⟩ := m
        exact ⟨hy.1,show H.h (j x) ∈ Ioo a b by rw [ht]; exact x.2.property⟩
      exact fun y hy => ⟨hy.1,Ioo_subset_Icc_self hy.2⟩
    rw [eq]
    exact oU.inter (isOpen_Ioo.preimage (Exchange.heightContinuous H))
  · intro z n s g y _
    exact (and_congr (op.2 _ n s (Prod.fst ∘ g) y rfl) Iff.rfl).trans
      (mat _ n s (f ∘ g) y rfl)
  intro x
  refine ((tr _ (mem _) _ (i x.2).property).2 b mb).trans ?_
  exact (congrArg (H.flow.move (φ x.1).val)
    (show H.h (φ x.1).val = b from (φ x.1).property).symm).trans (H.flow.stay _)
open SideMorse.Trace.Reheight

/-- Globalize the local critical point checks for a compact modification in
a regular open band. The new flow may differ from the old flow. The original
pieces outside the band can be retained using SameLevels. -/
theorem replaceBand (H : Height C) (ha : 0 < a) (hb : b < 1)
    (reg : regular C H.h a b) (K : Set C.W.X) (compact : IsCompact K)
    (old : MapsTo H.h K (Ioo a b)) (f : C.W.X → ℝ)
    (new : MapsTo f K (Ioo a b)) (off : EqOn f H.h Kᶜ)
    (smooth : IsSmoothReal C.W.smooth f)
    (nd : ∀ x ∈ K, IsCritical C.W.smooth f x → IsNondegenerateCritical C.W.smooth f x)
    (fin : (K ∩ {x | IsCritical C.W.smooth f x}).Finite)
    (inj : InjOn f (K ∩ {x | IsCritical C.W.smooth f x})) :
    ∃ J : Height C, J.h = f ∧ SameLevels H J 0 a ∧ SameLevels H J b 1 := by
  let := C.W.smooth.topologicalManifold.hausdorff
  have germ {x} (hx : x ∉ K) : f =ᶠ[𝓝 x] H.h :=
    (compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => off hy
  have sm : IsMorse C.W.smooth f := by
    refine ⟨smooth,fun x hc => ?_⟩
    by_cases h : x ∈ K
    · exact nd x h hc
    obtain ⟨i,G,A,hh,ns⟩ := H.morse.2 x (critCongr (germ h) hc)
    exact ⟨i,G,A,hessCongr (germ h).symm hh,ns⟩
  have finite : {x | IsCritical C.W.smooth f x}.Finite := by
    apply (fin.union H.finite).subset
    intro x hx
    by_cases h : x ∈ K
    · exact .inl ⟨h,hx⟩
    exact .inr (critCongr (germ h) hx)
  have interior : ∀ x, IsCritical C.W.smooth f x → x ∉ boundary C.W.smooth := by
    intro x hx
    by_cases h : x ∈ K
    · rw [← C.ends,← H.bottom,← H.top]
      obtain ⟨l,r⟩ := old h
      exact fun m => m.elim (fun e => (ha.trans l).ne' e) (fun e => (r.trans hb).ne e)
    exact H.interior x (critCongr (germ h) hx)
  have avoid {x} (hx : x ∉ K) (hc : IsCritical C.W.smooth f x) : f x ∉ Ioo a b := by
    rw [off hx]
    exact fun m => reg x (Ioo_subset_Icc_self m) (critCongr (germ hx) hc)
  have distinct : InjOn f {x | IsCritical C.W.smooth f x} := by
    intro x hx y hy e
    by_cases u : x ∈ K
    · by_cases v : y ∈ K
      · exact inj ⟨u,hx⟩ ⟨v,hy⟩ e
      exact (avoid v hy (e ▸ new u)).elim
    by_cases v : y ∈ K
    · exact (avoid u hx (e.symm ▸ new v)).elim
    exact H.distinct (critCongr (germ u) hx) (critCongr (germ v) hy)
      ((off u).symm.trans (e.trans (off v)))
  have bounds (x) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases h : x ∈ K
    · exact ⟨(ha.trans (new h).1).le,((new h).2.trans hb).le⟩
    rw [off h]
    exact H.bounds x
  have levels (t : ℝ) (ht : t ∉ Ioo a b) :
      level f t = level H.h t ∧ ∀ x ∈ level H.h t, f =ᶠ[𝓝 x] H.h := by
    have outside {x} (e : H.h x = t) : x ∉ K := fun h => ht (e ▸ old h)
    refine ⟨?_,fun _ e => germ (outside e)⟩
    ext x
    change f x = t ↔ H.h x = t
    exact ⟨fun e => (off (show x ∉ K from fun h => ht (e ▸ new h))).symm.trans e,
      fun e => (off (outside e)).trans e⟩
  obtain ⟨w,esc⟩ := C.escape K compact
  obtain ⟨r,hr,small⟩ := exists_between
    (lt_min (lt_min ha (sub_pos.mpr hb)) (lt_min w.property.1 H.width.property.1))
  obtain ⟨⟨ra,rb⟩,rw,rh⟩ := (and_congr lt_min_iff lt_min_iff).mp (lt_min_iff.mp small)
  have r1 := rh.trans H.width.property.2
  have mk : ∃ J : Height C, J.h = f := by
    apply regularFlow C f ⟨r,hr,r1⟩ sm finite interior distinct bounds
      ((levels 0 (fun m => ha.not_gt m.1)).1.trans H.bottom)
      ((levels 1 (fun m => hb.not_gt m.2)).1.trans H.top)
    · intro z hz
      have e := ((H.ends ⟨_,z.2.property.1,(lt_trans hz r1).le⟩
        (lt_trans hz rh)).1 z.1 z.2 rfl).1
      exact (off (show C.left.j z ∉ K from fun m =>
        (lt_trans hz ra).not_gt (e ▸ (old m).1))).trans e
    · intro z hz
      have e := ((H.ends ⟨_,z.2.property.1,(lt_trans hz r1).le⟩
        (lt_trans hz rh)).2 z.1 z.2 rfl).1
      have h : b < 1-z.2.val := by linarith [show z.2.val < r from hz]
      exact (off (show C.right.j z ∉ K from fun m => h.not_gt (e ▸ (old m).2))).trans e
    intro z hz
    have m := esc z (lt_trans hz rw)
    obtain ⟨e,n,_⟩ := H.side z.1 (lt_trans hz rh) z.2
    exact ⟨(off m).trans e,fun hc => n (critCongr (germ m) hc)⟩
  obtain ⟨J,rfl⟩ := mk
  exact ⟨J,rfl,fun t ht => levels t (fun m => ht.2.not_gt m.1),
    fun t ht => levels t (fun m => ht.1.not_gt m.2)⟩

open scoped ContDiff
open Surgery.CrossingProof
open private charts_congr from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCancelScalar
open private JointTopology.TraceMorse.invPlot JointTopology.TraceMorse.fromPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage

/-- Extend a Euclidean replacement for the time coordinate by the old
height, using compact support in the strict flow cylinder. -/
theorem patchTime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Height C) (j : E × Ioo a b → C.W.X)
    (op : openProduct (pair (ambient id) (ambient Subtype.val)) (charts C.W.smooth) j)
    (time : ∀ x, H.h (j x) = x.2.val)
    (K : Set (E × Ioo a b)) (cp : IsCompact K)
    (G : E × ℝ → ℝ) (sg : ContDiff ℝ ∞ G)
    (off : ∀ x : E × Ioo a b, x ∉ K → G (x.1,x.2.val) = x.2.val) :
    ∃ f : C.W.X → ℝ, IsSmoothReal C.W.smooth f ∧ EqOn f H.h (j '' K)ᶜ ∧
      ∀ x, f (j x) = G (x.1,x.2.val) := by
  classical
  let := C.W.smooth.topologicalManifold.hausdorff
  let f (x : C.W.X) := if h : x ∈ range j then
    G (h.choose.1,h.choose.2.val) else H.h x
  have onChart (x) : f (j x) = G (x.1,x.2.val) := by
    have m : j x ∈ range j := mem_range_self _
    rw [show f (j x) = _ from dif_pos m,op.1.injective m.choose_spec]
  have same : EqOn f H.h (j '' K)ᶜ := by
    intro x hx
    by_cases h : x ∈ range j
    · obtain ⟨z,rfl⟩ := h
      rw [onChart,time]
      exact off z (fun m => hx ⟨z,m,rfl⟩)
    exact dif_neg h
  refine ⟨f,?_,same,onChart⟩
  intro x
  by_cases hx : x ∈ range j
  · let l (y : C.W.X) := if h : y ∈ range j then h.choose else hx.choose
    have inv : j ∘ l =ᶠ[𝓝 x] id := by
      filter_upwards [op.1.isOpen_range.mem_nhds hx] with y hy
      simp only [Function.comp_apply,l,dif_pos hy,id_eq]
      exact hy.choose_spec
    have cl : ContinuousAt l x := op.1.isInducing.continuousAt_iff.mpr
      (continuousAt_id.congr inv.symm)
    have eq : (fun y => G ((l y).1,(l y).2.val)) =ᶠ[𝓝 x] f :=
      inv.mono fun y hy => (onChart (l y)).symm.trans (congrArg f hy)
    refine ⟨continuousAt_pi.mpr fun _ =>
      (sg.continuous.continuousAt.comp (cl.fst.prodMk_nhds
        (continuousAt_subtype_val.comp cl.snd))).congr eq,?_⟩
    intro i hi m
    have plot := JointTopology.TraceMorse.invPlot (S := C.W.smooth) hi m
    have ct : Tendsto i.symm (𝓝 (i x)) (𝓝 x) := by
      simpa only [i.left_inv m] using plot.1.tendsto
    have pl := (op.2 _ _ _ (l ∘ i.symm) (i x) rfl).mpr
      (charts_congr plot (inv.symm.comp_tendsto ct))
    have h₁ : Germ (i x) (fun y => (l (i.symm y)).1) := pl.1
    have h₂ : Germ (i x) (fun y => (l (i.symm y)).2.val) := pl.2
    obtain ⟨U,o,u,g,d,e⟩ := JointTopology.TraceMorse.fromPlot (f := f) m
      (((h₁.pair h₂).map G sg).replace (eq.comp_tendsto ct))
    exact ⟨U,o,u,fun y _ => g y,contDiffOn_pi.mpr fun _ => d,
      e.mono fun _ he => funext fun _ => he⟩
  have eq : H.h =ᶠ[𝓝 x] f :=
    ((cp.image op.1.continuous).isClosed.isOpen_compl.eventually_mem
      (show x ∉ j '' K from fun h => hx (image_subset_range _ _ h))).mono
      fun _ hy => (same hy).symm
  refine ⟨continuousAt_pi.mpr fun _ =>
    (Exchange.heightContinuous H).continuousAt.congr eq,?_⟩
  intro i hi m
  obtain ⟨U,o,u,g,d,e⟩ := (H.morse.1 x).2 i hi m
  exact ⟨U,o,u,g,d,e.trans (eq.mono fun _ he => funext fun _ => he)⟩

namespace Cubic
open JointTopology.Birth SmoothManifolds
open private JointTopology.TraceMorse.classify from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem invertible (j : OpenPartialHomeomorph E G)
    (hj : ContDiffOn ℝ ∞ j j.source) (hi : ContDiffOn ℝ ∞ j.symm j.target)
    {x} (hx : x ∈ j.source) : Function.Bijective (fderiv ℝ j x) := by
  have a := ((hj.contDiffAt (j.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have b := ((hi.contDiffAt (j.open_target.mem_nhds (j.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  have l := ((b.comp x a).congr_of_eventuallyEq
    ((j.open_source.eventually_mem hx).mono fun y hy => (j.left_inv hy).symm :
      id =ᶠ[𝓝 x] j.symm ∘ j)).unique (hasFDerivAt_id x)
  have a' : HasFDerivAt j (fderiv ℝ j x) (j.symm (j x)) := by rw [j.left_inv hx]; exact a
  have r := ((a'.comp (j x) b).congr_of_eventuallyEq
    ((j.open_target.eventually_mem (j.map_source hx)).mono fun y hy => (j.right_inv hy).symm :
      id =ᶠ[𝓝 (j x)] j ∘ j.symm)).unique (hasFDerivAt_id (j x))
  exact ⟨Function.LeftInverse.injective (g := fderiv ℝ j.symm (j x))
    (fun v => DFunLike.congr_fun l v),
    Function.RightInverse.surjective (g := fderiv ℝ j.symm (j x))
      (fun v => DFunLike.congr_fun r v)⟩

theorem pullHessian {j : E → G} {g : G → ℝ} {x : E}
    (sj : ContDiffAt ℝ ∞ j x) (sg : ContDiffAt ℝ ∞ g (j x))
    (zero : fderiv ℝ g (j x) = 0) (v w : E) :
    fderiv ℝ (fderiv ℝ (g ∘ j)) x v w =
      fderiv ℝ (fderiv ℝ g) (j x) (fderiv ℝ j x v) (fderiv ℝ j x w) := by
  have dj := (sj.differentiableAt (by simp)).hasFDerivAt
  have D := (((sg.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp _ dj).clm_comp
      ((sj.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ (g ∘ j) =ᶠ[𝓝 x] fun y =>
      (fderiv ℝ g (j y)).comp (fderiv ℝ j y) := by
    filter_upwards [(sj.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      sj.continuousAt.eventually ((sg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y a b
    exact fderiv_comp y (b.differentiableAt (by simp)) (a.differentiableAt (by simp))
  rw [h.fderiv_eq]
  erw [D.fderiv]
  simp [zero]

theorem pullRegular {n : ℕ} {j : ModelData.Euclidean d → Space k r} {g : Space k r → ℝ} {x : ModelData.Euclidean d}
    (sj : ContDiffAt ℝ ∞ j x) (sg : ContDiffAt ℝ ∞ g (j x))
    (bij : Function.Bijective (fderiv ℝ j x)) (zero : fderiv ℝ g (j x) = 0)
    (hr : RegularHessian g (j x) n) :
    IsNonsingular (chartHessian (g ∘ j) x) ∧ negativeIndex (chartHessian (g ∘ j) x) = n := by
  let e := LinearEquiv.ofBijective (fderiv ℝ j x).toLinearMap bij
  have eq (v w) : chartHessian (g ∘ j) x v w =
      fderiv ℝ (fderiv ℝ g) (j x) (e v) (e w) := pullHessian sj sg zero v w
  constructor
  · intro v hv
    apply e.injective
    rw [map_zero]
    apply hr.1
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [← eq,hv]
  apply le_antisymm
  · obtain ⟨U,dim,neg⟩ := (Morse.negativeIndex_isGreatest (chartHessian (g ∘ j) x)).1
    apply hr.2.2
    refine ⟨U.map e.toLinearMap,(e.finrank_map_eq U).trans dim,?_⟩
    rintro _ ⟨v,hv,rfl⟩ ne
    exact (eq v v) ▸ neg v hv (fun h => ne (by rw [h,map_zero]))
  obtain ⟨U,dim,neg⟩ := hr.2.1
  apply (Morse.negativeIndex_isGreatest _).2
  refine ⟨U.map e.symm.toLinearMap,(e.symm.finrank_map_eq U).trans dim,?_⟩
  rintro _ ⟨v,hv,rfl⟩ ne
  change chartHessian _ _ (e.symm v) (e.symm v) < 0
  rw [eq,e.apply_symm_apply]
  exact neg v hv (fun h => ne (by rw [h,map_zero]))

theorem boxTest {e : OpenPartialHomeomorph C.W.X (Space k r)}
    (box : Box C.W.smooth e) {x} (hx : x ∈ e.source) (g : C.W.X → ℝ)
    (smooth : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target) :
    (IsCritical C.W.smooth g x ↔ fderiv ℝ (g ∘ e.symm) (e x) = 0) ∧
    ∀ n, fderiv ℝ (g ∘ e.symm) (e x) = 0 → RegularHessian (g ∘ e.symm) (e x) n →
      IsNondegenerateCritical C.W.smooth g x ∧ HasIndex C.W.smooth g x n := by
  obtain ⟨i,hi,j,sj,si,eq⟩ := box
  obtain ⟨m,_,u,h⟩ := eq x hx
  let G := g ∘ e.symm
  have mg : j (i x).val ∈ e.target := h ▸ e.map_source hx
  have sjx := sj.contDiffAt (j.open_source.mem_nhds u)
  have sg : ContDiffAt ℝ ∞ G (j (i x).val) := smooth.contDiffAt (e.open_target.mem_nhds mg)
  have ext : IsChartExtension C.W.smooth g x i (G ∘ j) := by
    refine ⟨hi,m,j.source ∩ j ⁻¹' e.target,
      sj.continuousOn.isOpen_inter_preimage j.open_source e.open_target,⟨u,mg⟩,
      smooth.comp (sj.mono inter_subset_left) (fun _ h => h.2),?_⟩
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change g (e.symm (j (i y).val)) = g y
    rw [← (eq y hy).2.2.2,e.left_inv hy]
  have bij := invertible j sj si u
  have cl := JointTopology.TraceMorse.classify ext
  have test : IsCritical C.W.smooth g x ↔ fderiv ℝ G (j (i x).val) = 0 := by
    rw [cl.1,fderiv_comp _ (sg.differentiableAt (by simp)) (sjx.differentiableAt (by simp))]
    constructor
    · intro hz
      apply ContinuousLinearMap.ext; intro v
      obtain ⟨w,rfl⟩ := bij.2 v
      exact DFunLike.congr_fun hz w
    intro hz
    rw [hz]
    rfl
  rw [h]
  refine ⟨test,fun n z hr => ?_⟩
  obtain ⟨nd,idx⟩ := pullRegular sjx sg bij z hr
  exact ⟨cl.2.1.mpr ⟨test.mpr z,nd⟩,(cl.2.2 n).mpr ⟨test.mpr z,idx⟩⟩

theorem values {χ : Space k r → ℝ} {ε R s : ℝ} (pos : 0 < ε*s) (fit : Real.sqrt (ε*s) < R)
    (one : ∀ z, ‖z‖ < R → χ z = 1) :
    family χ ε s (Birth.axis (Real.sqrt (ε*s))) < 0 ∧
    0 < family χ ε s (Birth.axis (-Real.sqrt (ε*s))) := by
  have h := Real.sqrt_pos.2 pos
  have z {t : ℝ} (ht : |t| < R) :
      family χ ε s (Birth.axis t) = t^3/3 - ε*s*t := by
    have inside : ‖Birth.axis (k := k) (l := r) t‖ < R := by
      simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs] using ht
    rw [family,perturb,one _ inside]
    simp [Birth.axis,base,quadraticModel,squareSum]
    <;> ring
  rw [z (by rwa [abs_of_pos h]),z (by rwa [abs_neg,abs_of_pos h])]
  have ht : Real.sqrt (ε*s) ^ 3 = ε*s * Real.sqrt (ε*s) := by rw [pow_succ,Real.sq_sqrt pos.le]
  constructor <;> nlinarith [mul_pos pos h]

theorem smallParameter {ε R h m : ℝ} (hr : 0 < R) (hx : h ∈ Ioo a b) :
    ∃ s ∈ Ioc (0:ℝ) 1, 4 * Real.sqrt (ε*s) < R ∧ Real.sqrt (ε*s) < 1/10 ∧
      a < h - 2 * (m * (2 * Real.sqrt (ε*s)^3 / 3)) ∧
      h + 2 * (m * (2 * Real.sqrt (ε*s)^3 / 3)) < b := by
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), s < 1 ∧ 4 * Real.sqrt (ε*s) < R ∧
      Real.sqrt (ε*s) < 1/10 ∧ a < h - 2 * (m * (2 * Real.sqrt (ε*s)^3 / 3)) ∧
      h + 2 * (m * (2 * Real.sqrt (ε*s)^3 / 3)) < b := by
    have h1 : Continuous (fun s : ℝ => Real.sqrt (ε*s)) := by fun_prop
    have h2 : Continuous (fun s : ℝ => 2 * (m * (2 * Real.sqrt (ε*s)^3 / 3))) := by fun_prop
    refine ((isOpen_lt continuous_id continuous_const).eventually_mem zero_lt_one).and ?_
    refine ((isOpen_lt (continuous_const.mul h1) continuous_const).eventually_mem ?_).and ?_
    · simpa using hr
    refine ((isOpen_lt h1 continuous_const).eventually_mem ?_).and ?_
    · norm_num
    exact ((isOpen_lt continuous_const (continuous_const.sub h2)).eventually_mem
      (by simpa using hx.1)).and ((isOpen_lt (continuous_const.add h2) continuous_const).eventually_mem
      (by simpa using hx.2))
  have ev' : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨s,hs,u,v⟩ := (ev'.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,⟨hs,u.le⟩,v⟩

/-- Keep the coordinates of the birth, including the old height, for
constructing compatible walls on both sides of the middle level. -/
structure Patch (H J : Height C) (i : ℕ) (U : Set C.W.X) (lo hi : C.W.X) where
  e : OpenPartialHomeomorph C.W.X (Space i (d+1-i-1))
  box : Box C.W.smooth e
  inside : e.source ⊆ U
  center : ℝ
  scale : ℝ
  pos : 0 < scale
  root : ℝ
  positive : 0 < root
  radius : ℝ
  fit : root < radius
  ball : ∀ z, ‖z‖ < radius → z ∈ e.target
  bottom : lo = e.symm (Birth.axis root)
  top : hi = e.symm (Birth.axis (-root))
  room : 4 * root < radius
  wide : 2 * root < radius
  small : root < 1/10
  initial : ℝ
  initialPos : 0 < initial
  old : ∀ z ∈ e.target, H.h (e.symm z) = center +
    scale * (base z + initial * z.2.2)
  form : ∀ z, ‖z‖ < radius → J.h (e.symm z) = center +
    scale * (base z - root^2 * z.2.2)

/-- The critical points of the modified height are actual ambient Morse
points. The lower one has index i and the upper one index i+1. -/
structure TwoPoints (H : Height C) (a b : ℝ) (i : ℕ) (U : Set C.W.X) where
  J : Height C
  before : SameLevels H J 0 a
  after : SameLevels H J b 1
  fixed : EqOn J.h H.h Uᶜ
  lo : C.W.X
  hi : C.W.X
  first : a < J.h lo
  ordered : J.h lo < J.h hi
  last : J.h hi < b
  low : HasIndex C.W.smooth J.h lo i
  high : HasIndex C.W.smooth J.h hi (i+1)
  patch : Patch H J i U lo hi
  leftGap : a < patch.center - 2 * (patch.scale * (2 * patch.root^3 / 3))
  rightGap : patch.center + 2 * (patch.scale * (2 * patch.root^3 / 3)) < b
  only : ∀ x ∈ slab J.h a b, IsCritical C.W.smooth J.h x → x = lo ∨ x = hi

theorem createAt (H : Height C) (ha : 0 < a) (hb : b < 1) (reg : regular C H.h a b)
    (x : C.W.X) (hx : H.h x ∈ Ioo a b) (U : Set C.W.X) (hu : U ∈ 𝓝 x)
    (i : ℕ) (hi : i < d+1) : ∃ D : TwoPoints H a b i U, D.patch.e.symm 0 = x := by
  have interior : x ∉ boundary C.W.smooth := by
    rw [← C.ends,← H.bottom,← H.top]
    exact fun h => h.elim (fun e => (ha.trans hx.1).ne' e) (fun e => (hx.2.trans hb).ne e)
  let V := U ∩ H.h ⁻¹' Ioo a b
  have hv : V ∈ 𝓝 x := inter_mem hu ((Exchange.heightContinuous H).continuousAt
    |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx))
  obtain ⟨g,χ,R,δ,M,ε,ρ,scale,e,model,he,_,_,hs,_,box,ex,ex0,sub,supp,initial,_,laws,_⟩ :=
    Birth.insertion C.W.smooth H.h x H.morse.1 interior (reg x (Ioo_subset_Icc_self hx))
      V hv i hi a b hx
  obtain ⟨s,st,wide,small,lg,rg⟩ := smallParameter (ε := ε) (m := scale) model.2.2.2.1 hx
  have t : s ∈ Icc (-1:ℝ) 1 := ⟨(neg_one_lt_zero.trans st.1).le,st.2⟩
  have ep := mul_pos he.1 st.1
  obtain ⟨sm,formula,off,inside,der,positive⟩ := laws s t
  obtain ⟨mh,ml,hh,hl,_⟩ := positive st.1
  obtain ⟨_,cp,_,_,_,_,one,_,general⟩ := model
  obtain ⟨sf,_,_,fit,_⟩ := general ε he s t
  have smooth : ContDiffOn ℝ ∞ (g s ∘ e.symm) e.target := by
    apply (contDiff_const.add (contDiff_const.mul sf)).contDiffOn.congr
      (f := fun z => H.h x + scale * family χ ε s z)
    intro z hz
    exact (formula _ (e.map_target hz)).trans (by rw [e.right_inv hz])
  let L := Birth.axis (k := i) (l := d+1-i-1) (Real.sqrt (ε*s))
  let B := Birth.axis (k := i) (l := d+1-i-1) (-Real.sqrt (ε*s))
  have lm : L ∈ e.target := ml
  have bm : B ∈ e.target := mh
  have low := (boxTest box (e.map_target lm) (g s) smooth).2 i
  have high := (boxTest box (e.map_target bm) (g s) smooth).2 (i+1)
  rw [e.right_inv lm] at low
  rw [e.right_inv bm] at high
  have hl' := low ((der _ lm).mpr ⟨st.1.le,.inr rfl⟩) hl
  have hh' := high ((der _ bm).mpr ⟨st.1.le,.inl rfl⟩) hh
  have only (y) (hy : y ∈ e.source) (crit : IsCritical C.W.smooth (g s) y) :
      y = e.symm L ∨ y = e.symm B := by
    have h := (der _ (e.map_source hy)).mp ((boxTest box hy (g s) smooth).1.mp crit)
    exact h.2.symm.imp (fun m => (e.left_inv hy).symm.trans (congrArg e.symm m))
      (fun m => (e.left_inv hy).symm.trans (congrArg e.symm m))
  let K := e.symm '' tsupport χ
  have compact : IsCompact K := IsCompact.image_of_continuousOn cp (e.symm.continuousOn.mono supp)
  have source : K ⊆ e.source := image_subset_iff.mpr fun _ h => e.map_target (supp h)
  have lmK : e.symm L ∈ K := by
    refine mem_image_of_mem _ (subset_tsupport _ ?_)
    have h : ‖L‖ < R := by
      simp [L,Birth.axis,Prod.norm_def,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr ep),
        fit]
    exact (one L h).trans_ne one_ne_zero
  have bmK : e.symm B ∈ K := by
    refine mem_image_of_mem _ (subset_tsupport _ ?_)
    have h : ‖B‖ < R := by
      simp [B,Birth.axis,Prod.norm_def,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr ep),
        fit]
    exact (one B h).trans_ne one_ne_zero
  have order : g s (e.symm L) < g s (e.symm B) := by
    rw [formula _ (source lmK),formula _ (source bmK),e.right_inv lm,e.right_inv bm]
    have v := values ep fit one
    exact add_lt_add_right (mul_lt_mul_of_pos_left (v.1.trans v.2) hs) _
  have old : MapsTo H.h K (Ioo a b) := fun _ m => (sub (source m)).2
  obtain ⟨J,hJ,before,after⟩ := replaceBand H ha hb reg K compact old (g s)
    (fun _ m => inside _ m) (fun _ m => off _ m) sm
    (fun y m cy => by
      rcases only y (source m) cy with rfl|rfl
      · exact hl'.1
      exact hh'.1)
    ((Set.finite_singleton (e.symm B) |>.insert (e.symm L)).subset
      (fun y hy => only y (source hy.1) hy.2))
    (by
      intro y hy z hz eq
      rcases only y (source hy.1) hy.2 with rfl|rfl <;>
        rcases only z (source hz.1) hz.2 with rfl|rfl
      · rfl
      · exact (order.ne eq).elim
      · exact (order.ne' eq).elim
      · rfl)
  have ball (z) (hz : ‖z‖ < R) : z ∈ e.target :=
    supp (subset_tsupport _ ((one z hz).trans_ne one_ne_zero))
  let patch : Patch H J i U (e.symm L) (e.symm B) := by
    refine ⟨e,box,fun _ m => (sub m).1,H.h x,scale,hs,Real.sqrt (ε*s),
      Real.sqrt_pos.mpr ep,R,fit,ball,rfl,rfl,wide,by linarith [Real.sqrt_pos.mpr ep],small,ε,he.1,?_,?_⟩
    · intro z hz
      have old := (laws (-1) (by constructor <;> norm_num)).2.1 _ (e.map_target hz)
      rw [initial,e.right_inv hz] at old
      rw [old]
      simp [family,perturb]
    intro z hz
    rw [hJ,formula _ (e.map_target (ball z hz)),e.right_inv (ball z hz),
      Real.sq_sqrt ep.le,family,perturb,one z hz]
    ring
  refine ⟨⟨J,before,after,?_,e.symm L,e.symm B,?_,?_,?_,?_,?_,patch,lg,rg,?_⟩,?_⟩
  all_goals try exact (show e.symm 0 = x by rw [← ex0,e.left_inv ex])
  · rw [hJ]
    exact fun y hy => off y (fun m => hy (sub (source m)).1)
  · rw [hJ]; exact (inside _ lmK).1
  · rw [hJ]; exact order
  · rw [hJ]; exact (inside _ bmK).2
  · rw [hJ]; exact hl'.2
  · rw [hJ]; exact hh'.2
  rw [hJ]
  intro y hy cy
  by_cases m : y ∈ K
  · exact only y (source m) cy
  let := C.W.smooth.topologicalManifold.hausdorff
  have germ : g s =ᶠ[𝓝 y] H.h :=
    (compact.isClosed.isOpen_compl.eventually_mem m).mono fun _ h => off _ h
  exact (reg y (show H.h y ∈ Icc a b by rw [← off _ m]; exact hy) (critCongr germ cy)).elim


theorem create (H : Height C) (ha : 0 < a) (hb : b < 1) (reg : regular C H.h a b)
    (x : C.W.X) (hx : H.h x ∈ Ioo a b) (U : Set C.W.X) (hu : U ∈ 𝓝 x)
    (i : ℕ) (hi : i < d+1) : Nonempty (TwoPoints H a b i U) := by
  obtain ⟨D,_⟩ := createAt H ha hb reg x hx U hu i hi
  exact ⟨D⟩

variable {K J : Height C} {l u : ℝ}

theorem trans (h : SameLevels H K a b) (j : SameLevels K J a b) :
    SameLevels H J a b := by
  intro t ht
  obtain ⟨e,p⟩ := h t ht
  obtain ⟨f,q⟩ := j t ht
  exact ⟨f.trans e,fun x hx => (q x (by rw [e]; exact hx)).trans (p x hx)⟩

theorem oldRegular (h : SameLevels H K a b) (reg : regular C H.h a b) :
    regular C K.h a b := by
  intro x hx hc
  rw [h.slabs] at hx
  exact reg _ hx (critCongr ((h _ hx).2 x rfl) hc)

/-- The endpoints of the original regular slab need not be interior. -/
theorem createInSlabAt (H : Height C) (ha : 0 ≤ a) (hb : b ≤ 1) (reg : regular C H.h a b)
    (x : C.W.X) (hx : H.h x ∈ Ioo a b) (U : Set C.W.X) (hu : U ∈ 𝓝 x)
    (i : ℕ) (hi : i < d+1) : ∃ D : TwoPoints H a b i U, D.patch.e.symm 0 = x := by
  obtain ⟨l,al,lx⟩ := exists_between hx.1
  obtain ⟨u,xu,ub⟩ := exists_between hx.2
  obtain ⟨D,ec⟩ := createAt H (ha.trans_lt al) (ub.trans_le hb)
    (fun y hy => reg y (Icc_subset_Icc al.le ub.le hy)) x ⟨lx,xu⟩ U hu i hi
  refine ⟨⟨D.J,D.before.restrict le_rfl al.le,D.after.restrict ub.le le_rfl,
    D.fixed,D.lo,D.hi,al.trans D.first,D.ordered,D.last.trans ub,D.low,D.high,D.patch,
    al.trans D.leftGap,D.rightGap.trans ub,?_⟩,ec⟩
  intro y hy cy
  rcases le_total (D.J.h y) l with e|e
  · exact (oldRegular (D.before.restrict ha le_rfl)
      (fun z hz => reg z ⟨hz.1,hz.2.trans (lx.trans hx.2).le⟩) y ⟨hy.1,e⟩ cy).elim
  rcases le_total (D.J.h y) u with m|m
  · exact D.only y ⟨e,m⟩ cy
  exact (oldRegular (D.after.restrict le_rfl hb)
    (fun z hz => reg z ⟨(hx.1.trans xu).le.trans hz.1,hz.2⟩) y ⟨m,hy.2⟩ cy).elim

theorem createInSlab (H : Height C) (ha : 0 ≤ a) (hb : b ≤ 1) (reg : regular C H.h a b)
    (x : C.W.X) (hx : H.h x ∈ Ioo a b) (U : Set C.W.X) (hu : U ∈ 𝓝 x)
    (i : ℕ) (hi : i < d+1) : Nonempty (TwoPoints H a b i U) := by
  obtain ⟨D,_⟩ := createInSlabAt H ha hb reg x hx U hu i hi
  exact ⟨D⟩

open SideMorse.Trace

theorem fromIndex {x} (idx : HasIndex C.W.smooth H.h x k) :
    IsCritical C.W.smooth H.h x := by
  obtain ⟨i,g,_,e,_⟩ := idx
  exact ⟨i,g,e.1⟩

/-- Expand a specified marked quadratic piece. Retain the stretch itself,
so the formulas for the images of the walls remain accessible. -/
theorem expandPiece {x} (ha : 0 ≤ a) (hb : b ≤ 1)
    (al : a < l) (ub : u < b) (lx : l < H.h x) (xu : H.h x < u)
    (crit : IsCritical C.W.smooth H.h x)
    (only : ∀ y ∈ slab H.h a b, IsCritical C.W.smooth H.h y → y = x) :
    ∃ K : Height C, Nonempty (Stretch H K l u a b) ∧
      SameLevels H K 0 a ∧ SameLevels H K b 1 := by
  obtain ⟨V⟩ := depth H
  obtain ⟨J⟩ := clock ha al lx xu ub hb
  let D : Data H x a l u b := ⟨ha,hb,al,lx,xu,ub,crit,only,J,V⟩
  obtain ⟨K,e⟩ := D.height
  have same (t) (h : t ≤ a ∨ b ≤ t) :
      level K.h t = level H.h t ∧ ∀ y ∈ level H.h t, K.h =ᶠ[𝓝 y] H.h := by
    rw [e]
    exact ⟨J.levels V h,fun y hy => J.germ V (by rw [show H.h y = t from hy]; exact h)⟩
  exact ⟨K,⟨D.stretch K e⟩,fun _ ht => same _ (.inl ht.2),fun _ ht => same _ (.inr ht.1)⟩

theorem pieceOfIndex {x} (ha : 0 ≤ a) (hb : b ≤ 1) (ax : a < H.h x) (xb : H.h x < b)
    (dim : k+j = d+1) (idx : HasIndex C.W.smooth H.h x k)
    (only : ∀ y ∈ slab H.h a b, IsCritical C.W.smooth H.h y → y = x) :
    ∃ K : Height C, Nonempty (Piece K a b k j) ∧ SameLevels H K 0 a ∧ SameLevels H K b 1 := by
  obtain ⟨i,q,small⟩ := Radial.smallPiece (fromIndex idx) ax xb only
  obtain ⟨t,⟨P⟩,pt,al,ub,_⟩ := (small.and (Radial.tiny ax xb one_pos)).exists
  have pos : 0 < t^2 := by positivity
  obtain ⟨K,⟨S⟩,left,right⟩ := expandPiece ha hb al ub (sub_lt_self _ pos)
    (lt_add_of_pos_right _ pos) (fromIndex idx) only
  have eq : i = k := by
    obtain ⟨z,hz,iz,_⟩ := P.critical
    have mem := Stretch.innerMem P z
    have e := only _ (Icc_subset_Icc al.le ub.le mem) (fromIndex iz)
    rw [e] at iz
    obtain ⟨v,f,_,⟨hf,rfl⟩,rfl⟩ := idx
    obtain ⟨w,g,_,⟨hg,rfl⟩,rfl⟩ := iz
    exact (Hessian.change _ _ _ w v g f hf hg.1).2.2.1
  subst i
  have qj := Nat.add_left_cancel (P.dim.trans dim.symm)
  subst q
  exact ⟨K,⟨S.piece P⟩,left,right⟩

theorem pieces {U : Set C.W.X} (D : TwoPoints H a b k U)
    (ha : 0 ≤ a) (hb : b ≤ 1) (dim : k+(j+1) = d+1)
    (t : ℝ) (lt : D.J.h D.lo < t) (th : t < D.J.h D.hi) :
    ∃ K : Height C, Nonempty (Piece K a t k (j+1)) ∧ Nonempty (Piece K t b (k+1) j) ∧
      SameLevels H K 0 a ∧ SameLevels H K b 1 := by
  have at' := D.first.trans lt
  have tb := th.trans D.last
  have upper (y) (hy : y ∈ slab D.J.h t b) (cy : IsCritical C.W.smooth D.J.h y) :
      y = D.hi := by
    rcases D.only y ⟨at'.le.trans hy.1,hy.2⟩ cy with rfl|e
    · exact (lt.not_ge hy.1).elim
    exact e
  obtain ⟨M,⟨Q⟩,low,high⟩ := pieceOfIndex (ha.trans at'.le) hb th D.last
    (show k+1+j = d+1 by omega) D.high upper
  have below := low.restrict ha le_rfl
  have g := (below _ ⟨D.first.le,lt.le⟩).2 D.lo rfl
  have lower (y) (hy : y ∈ slab M.h a t) (cy : IsCritical C.W.smooth M.h y) :
      y = D.lo := by
    rw [below.slabs] at hy
    rcases D.only y ⟨hy.1,hy.2.trans tb.le⟩ (critCongr ((below _ hy).2 y rfl) cy) with e|rfl
    · exact e
    exact (th.not_ge hy.2).elim
  obtain ⟨K,⟨P⟩,before,after⟩ := pieceOfIndex ha (tb.le.trans hb)
    (D.first.trans_eq g.eq_of_nhds.symm) (g.eq_of_nhds.trans_lt lt) dim
    (idxCongr g.symm D.low) lower
  obtain ⟨Q',_⟩ := Q.retain (after.restrict le_rfl hb)
  exact ⟨K,⟨P⟩,⟨Q'⟩,trans D.before (trans (low.restrict le_rfl at'.le) before),
    trans D.after (trans high (after.restrict tb.le le_rfl))⟩

/-- The signed square root of the difference from the lower critical
value. The upper coordinate is obtained by replacing t with -t. -/
def normal (s t : ℝ) := (t-s)*Real.sqrt ((t+2*s)/3)

theorem normalSmooth {s t : ℝ} (hs : 0 < s) (ht : -s < t) :
    ContDiffAt ℝ ∞ (normal s) t ∧ 0 < deriv (normal s) t := by
  have h : 0 < (t+2*s)/3 := by linarith
  have hp := Real.sqrt_pos.mpr h
  constructor
  · exact (contDiffAt_id.sub contDiffAt_const).mul
      (((contDiffAt_id.add contDiffAt_const).div_const _).sqrt h.ne')
  have der := ((hasDerivAt_id' t).sub_const s).mul
    ((((hasDerivAt_id' t).add_const (2*s)).div_const 3).sqrt h.ne')
  change 0 < deriv (fun y => (y-s)*Real.sqrt ((y+2*s)/3)) t
  erw [der.deriv]
  have eq := Real.sq_sqrt h.le
  field_simp
  nlinarith

theorem normalSquare {s t : ℝ} (hs : 0 < s) (ht : -s < t) :
    normal s t ^ 2 = t^3/3-s^2*t+2*s^3/3 := by
  rw [normal,mul_pow,Real.sq_sqrt (show 0 ≤ (t+2*s)/3 by linarith)]
  ring

namespace Patch
variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

theorem lowValue : J.h lo = A.center - A.scale * (2*A.root^3/3) := by
  have h : ‖Birth.axis (k := k) (l := d+1-k-1) A.root‖ < A.radius := by
    simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs,abs_of_pos A.positive,A.positive.trans A.fit] using A.fit
  refine (congrArg J.h A.bottom).trans ((A.form _ h).trans ?_)
  simp [base,quadraticModel,squareSum,Birth.axis]
  <;> ring

theorem highValue : J.h hi = A.center + A.scale * (2*A.root^3/3) := by
  have h : ‖Birth.axis (k := k) (l := d+1-k-1) (-A.root)‖ < A.radius := by
    simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs,abs_of_pos A.positive,A.positive.trans A.fit] using A.fit
  refine (congrArg J.h A.top).trans ((A.form _ h).trans ?_)
  simp [base,quadraticModel,squareSum,Birth.axis,A.pos.ne']
  <;> ring

theorem lowerForm (z : Space k (d+1-k-1)) (hz : ‖z‖ < A.radius) (ht : -A.root < z.2.2) :
    J.h (A.e.symm z) = J.h lo + A.scale *
      (quadraticModel z.1 z.2.1 + normal A.root z.2.2 ^ 2) := by
  rw [A.form _ hz,A.lowValue,normalSquare A.positive ht,base]
  ring

theorem upperForm (z : Space k (d+1-k-1)) (hz : ‖z‖ < A.radius) (ht : z.2.2 < A.root) :
    J.h (A.e.symm z) = J.h hi + A.scale *
      (quadraticModel z.1 z.2.1 - normal A.root (-z.2.2) ^ 2) := by
  rw [A.form _ hz,A.highValue,normalSquare A.positive (neg_lt_neg ht),base]
  ring

theorem linkAxis {t : ℝ} (ht : t ∈ Icc (-A.root) A.root) :
    J.h (A.e.symm (Birth.axis t)) = A.center ↔ t = 0 := by
  have h : ‖Birth.axis (k := k) (l := d+1-k-1) t‖ < A.radius := by
    simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs] using
      (abs_le.mpr ht).trans_lt A.fit
  rw [A.form _ h]
  have lt : t^2/3 < A.root^2 := by
    nlinarith [sq_pos_of_pos A.positive,mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_nonneg.mpr ht.1)]
  have eq : base (Birth.axis (k := k) (l := d+1-k-1) t) -
      A.root^2 * (Birth.axis (k := k) (l := d+1-k-1) t).2.2 = t * (t^2/3-A.root^2) := by
    simp [base,quadraticModel,squareSum,Birth.axis]
    <;> ring
  rw [eq]
  simp [A.pos.ne',sub_ne_zero.mpr lt.ne]

end Patch
namespace Coordinates
open SmoothManifolds.ModelData

abbrev eu (k : ℕ) : ModelData.Euclidean k ≃L[ℝ] V k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm

def join (k : ℕ) : (ModelData.Euclidean k × ℝ) ≃L[ℝ] V (k+1) :=
  ((LinearEquiv.prodComm ℝ (ModelData.Euclidean k) ℝ).trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin (k+1) => ℝ))).toContinuousLinearEquiv.trans (eu _)

theorem normEu (v : ModelData.Euclidean k) : ‖eu k v‖^2 = squareSum v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [eu,squareSum]

theorem normJoin (v : ModelData.Euclidean k) (t : ℝ) : ‖join k (v,t)‖^2 = squareSum v + t^2 := by
  change ‖eu (k+1) (Fin.cons t v)‖^2 = _
  rw [normEu]
  simp [squareSum,Fin.sum_univ_succ,add_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dilation {s : ℝ} (hs : 0 < s) : E ≃L[ℝ] E where
  toFun v := s • v
  invFun v := s⁻¹ • v
  left_inv _ := inv_smul_smul₀ hs.ne' _
  right_inv _ := smul_inv_smul₀ hs.ne' _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def lower (k r : ℕ) {s : ℝ} (hs : 0 < s) : Space k r ≃L[ℝ] (V k × V (r+1)) :=
  ((eu k).prodCongr (join r)).trans (dilation hs)

def upper (k r : ℕ) {s : ℝ} (hs : 0 < s) : Space k r ≃L[ℝ] (V (k+1) × V r) :=
  let perm : Space k r ≃L[ℝ] ((ModelData.Euclidean k × ℝ) × ModelData.Euclidean r) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ _ _)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
  perm.trans (((join k).prodCongr (eu r)).trans (dilation hs))

theorem normalChart {s : ℝ} (hs : 0 < s) :
    ∃ f : OpenPartialHomeomorph ℝ ℝ, f.source = Ioi (-s) ∧ (⇑f) = normal s ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target := by
  have sm : ContDiffOn ℝ ∞ (normal s) (Ioi (-s)) :=
    fun _ h => (normalSmooth hs h).1.contDiffWithinAt
  have mon := strictMonoOn_of_deriv_pos (convex_Ioi (-s)) sm.continuousOn
    (fun _ h => (normalSmooth hs (interior_subset h)).2)
  let e := mon.injOn.toPartialEquiv _ _
  have op : IsOpenMap (e.source.domRestrict e) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    change ↥(Ioi (-s)) at x
    change 𝓝 (normal s x.val) ≤ map (normal s ∘ (Subtype.val : Ioi (-s) → ℝ)) (𝓝 x)
    rw [← Filter.map_map,isOpen_Ioi.isOpenEmbedding_subtypeVal.map_nhds_eq]
    obtain ⟨h,l⟩ := normalSmooth hs x.property
    exact ((h.hasStrictDerivAt (by simp)).map_nhds_eq l.ne').ge
  let f := OpenPartialHomeomorph.ofContinuousOpenRestrict e sm.continuousOn op isOpen_Ioi
  refine ⟨f,rfl,rfl,sm,fun y hy => ?_⟩
  have h : ContDiffAt ℝ ∞ f (f.symm y) := (normalSmooth hs (f.map_target hy)).1
  exact (f.contDiffAt_symm_deriv (normalSmooth hs (f.map_target hy)).2.ne' hy
    (h.differentiableAt (by simp)).hasDerivAt h).contDiffWithinAt

end Coordinates

namespace Patch
open Coordinates
variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

theorem makeModel {i j : ℕ} {p : C.W.X} {v : ℝ}
    (hp : p = A.e.symm (Birth.axis v)) (hv : |v| < A.radius)
    (f : OpenPartialHomeomorph ℝ ℝ) (hf : ContDiffOn ℝ ∞ f f.source)
    (hg : ContDiffOn ℝ ∞ f.symm f.target) (mv : v ∈ f.source) (zv : f v = 0)
    (L : Space k (d+1-k-1) ≃L[ℝ] (V i × V j))
    (form : ∀ z : Space k (d+1-k-1), ‖z‖ < A.radius → z.2.2 ∈ f.source →
      J.h (A.e.symm z) = J.h p - ‖(L (z.1,z.2.1,f z.2.2)).1‖^2 +
        ‖(L (z.1,z.2.1,f z.2.2)).2‖^2) :
    ∃ M : HandleBlock.LocalModel C.W.smooth J.h p i j,
      (∀ x, M.e x = L ((A.e x).1,(A.e x).2.1,f (A.e x).2.2)) ∧
      ∀ x, x ∈ M.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ (A.e x).2.2 ∈ f.source := by
  let Z := Space k (d+1-k-1)
  let F : OpenPartialHomeomorph Z Z := (OpenPartialHomeomorph.refl _).prod
    ((OpenPartialHomeomorph.refl _).prod f)
  let G := (F.restrOpen (Metric.ball 0 A.radius) Metric.isOpen_ball).transHomeomorph
    L.toHomeomorph
  let B := A.e.trans G
  have src (x) : x ∈ B.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧
      (A.e x).2.2 ∈ f.source := by
    change (_ ∧ ((_ ∧ _ ∧ _) ∧ A.e x ∈ Metric.ball 0 A.radius)) ↔ _
    simp [Metric.mem_ball,and_comm]
  have sg : ContDiffOn ℝ ∞ G G.source := by
    refine L.contDiff.comp_contDiffOn (f := F) ?_
    exact contDiffOn_fst.prodMk ((contDiff_snd.fst.contDiffOn).prodMk
      (hf.comp contDiff_snd.snd.contDiffOn fun _ h => h.1.2.2))
  have si : ContDiffOn ℝ ∞ G.symm G.target := by
    have inv : ContDiffOn ℝ ∞ F.symm F.target :=
      contDiffOn_fst.prodMk ((contDiff_snd.fst.contDiffOn).prodMk
        (hg.comp contDiff_snd.snd.contDiffOn fun _ h => h.2.2))
    exact inv.comp L.symm.contDiff.contDiffOn (fun _ h => h.1)
  have m : ‖Birth.axis (k := k) (l := d+1-k-1) v‖ < A.radius := by
    simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs] using hv
  have mm := A.ball _ m
  have ep : A.e p = Birth.axis v := by rw [hp,A.e.right_inv mm]
  have center : p ∈ B.source := (src _).mpr ⟨hp.symm ▸ A.e.map_target mm,by rw [ep]; exact m,
    by rw [ep]; exact mv⟩
  have zero : B p = 0 := by
    change L ((A.e p).1,(A.e p).2.1,f (A.e p).2.2) = _
    rw [ep]
    change L (0,0,f v) = _
    rw [zv]; exact map_zero L
  refine ⟨⟨B,center,zero,?_,?_⟩,fun _ => rfl,src⟩
  · intro x hx
    obtain ⟨e,h,t⟩ := (src x).mp hx
    exact (congrArg J.h (A.e.left_inv e)).symm.trans (form _ h t)
  obtain ⟨c,hc,j,sj,ij,eq⟩ := A.box
  refine ⟨c,hc,fun x hx => (eq x hx.1).1,j.source ∩ j ⁻¹' G.source,
    G ∘ j,j.symm ∘ G.symm,sj.continuousOn.isOpen_inter_preimage j.open_source G.open_source,
    sg.comp (sj.mono inter_subset_left) (fun _ h => h.2),?_,?_,?_⟩
  · refine ij.comp (si.mono inter_subset_left) ?_
    intro w hw
    have ht : G.symm w ∈ A.e.target := hw.2
    obtain ⟨_,_,ms,es⟩ := eq _ (A.e.map_target ht)
    rw [← A.e.right_inv ht,es]
    exact j.map_source ms
  · intro x hx
    obtain ⟨_,_,ms,es⟩ := eq x hx.1
    exact ⟨⟨ms,show j _ ∈ G.source by rw [← es]; exact hx.2⟩,congrArg G es.symm⟩
  intro w hw
  have ht : G.symm w ∈ A.e.target := hw.2
  obtain ⟨_,_,ms,es⟩ := eq _ (A.e.map_target ht)
  change j.symm (G.symm w) = (c (A.e.symm (G.symm w))).val
  rw [A.e.right_inv ht] at es
  exact (congrArg j.symm es).trans (j.left_inv ms)


theorem lowerModel :
    ∃ M : HandleBlock.LocalModel C.W.smooth J.h lo k (d+1-k-1+1),
      (∀ x, M.e x = lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (A.e x).2.2)) ∧
      ∀ x, x ∈ M.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ -A.root < (A.e x).2.2 := by
  obtain ⟨f,src,ef,hf,hg⟩ := normalChart A.positive
  have mv : A.root ∈ f.source := by rw [src]; exact neg_lt_self A.positive
  have zv : f A.root = 0 := by simp [ef,normal]
  let L := lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
  have fml : ∀ z : Space k (d+1-k-1), ‖z‖ < A.radius → z.2.2 ∈ f.source →
      J.h (A.e.symm z) = J.h lo - ‖(L (z.1,z.2.1,f z.2.2)).1‖^2 +
        ‖(L (z.1,z.2.1,f z.2.2)).2‖^2 := by
    intro z hz ht
    rw [src] at ht
    change _ = J.h lo - ‖Real.sqrt A.scale • eu k z.1‖^2 +
      ‖Real.sqrt A.scale • Coordinates.join _ (z.2.1,f z.2.2)‖^2
    rw [A.lowerForm z hz ht,ef,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr A.pos),mul_pow,mul_pow,Real.sq_sqrt A.pos.le,normEu,normJoin]
    unfold quadraticModel
    ring
  obtain ⟨M,eq,ms⟩ := A.makeModel A.bottom ((abs_of_pos A.positive).trans_lt A.fit)
    f hf hg mv zv L fml
  rw [ef] at eq
  rw [src] at ms
  exact ⟨M,eq,ms⟩

theorem upperModel :
    ∃ M : HandleBlock.LocalModel C.W.smooth J.h hi (k+1) (d+1-k-1),
      (∀ x, M.e x = upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (-(A.e x).2.2))) ∧
      ∀ x, x ∈ M.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ (A.e x).2.2 < A.root := by
  obtain ⟨g,gs,eg,sg,ig⟩ := normalChart A.positive
  let f := (Homeomorph.neg ℝ).transOpenPartialHomeomorph g
  have src (t : ℝ) : t ∈ f.source ↔ t < A.root := by
    change -t ∈ g.source ↔ _
    rw [gs,mem_Ioi,neg_lt_neg_iff]
  have ef (t) : f t = normal A.root (-t) := congrFun eg _
  have hf : ContDiffOn ℝ ∞ f f.source :=
    sg.comp contDiff_id.neg.contDiffOn fun _ h => h
  have hg : ContDiffOn ℝ ∞ f.symm f.target := ig.neg
  have mv := (src _).mpr (neg_lt_self A.positive)
  have zv : f (-A.root) = 0 := by simp [ef,normal]
  let L := upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
  have fml : ∀ z : Space k (d+1-k-1), ‖z‖ < A.radius → z.2.2 ∈ f.source →
      J.h (A.e.symm z) = J.h hi - ‖(L (z.1,z.2.1,f z.2.2)).1‖^2 +
        ‖(L (z.1,z.2.1,f z.2.2)).2‖^2 := by
    intro z hz ht
    change _ = J.h hi - ‖Real.sqrt A.scale • Coordinates.join _ (z.1,f z.2.2)‖^2 +
      ‖Real.sqrt A.scale • eu _ z.2.1‖^2
    rw [A.upperForm z hz ((src _).mp ht),ef,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr A.pos),mul_pow,mul_pow,Real.sq_sqrt A.pos.le,normEu,normJoin]
    unfold quadraticModel
    ring
  obtain ⟨M,eq,ms⟩ := A.makeModel A.top (by rw [abs_neg,abs_of_pos A.positive]; exact A.fit)
    f hf hg mv zv L fml
  simp only [ef] at eq
  simp only [src] at ms
  exact ⟨M,eq,ms⟩


/-- The zero negative coordinates of the lower model and zero positive
coordinates of the upper model cut out just one point at the middle level. -/
theorem intersection (x : C.W.X) (hx : x ∈ A.e.source)
    (hl : -A.root < (A.e x).2.2) (hu : (A.e x).2.2 < A.root) :
    (J.h x = A.center ∧
      (lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (A.e x).2.2)).1 = 0 ∧
      (upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (-(A.e x).2.2))).2 = 0) ↔
        x = A.e.symm (Birth.axis 0) := by
  change (J.h x = A.center ∧ Real.sqrt A.scale • eu k (A.e x).1 = 0 ∧
    Real.sqrt A.scale • eu _ (A.e x).2.1 = 0) ↔ _
  simp only [smul_eq_zero, (Real.sqrt_pos.mpr A.pos).ne',false_or,
    EmbeddingLike.map_eq_zero_iff]
  constructor
  · rintro ⟨h,hx₁,hx₂⟩
    have ex : A.e x = Birth.axis (A.e x).2.2 := Prod.ext hx₁ (Prod.ext hx₂ rfl)
    have ex' := (A.e.left_inv hx).symm.trans (congrArg A.e.symm ex)
    have hz := (A.linkAxis ⟨hl.le,hu.le⟩).mp ((congrArg J.h ex').symm.trans h)
    exact ex'.trans (by rw [hz])
  intro h
  have m := A.ball (Birth.axis 0) (by simpa [Birth.axis] using A.positive.trans A.fit)
  rw [h,A.e.right_inv m]
  exact ⟨(A.linkAxis ⟨(neg_neg_of_pos A.positive).le,A.positive.le⟩).mpr rfl,rfl,rfl⟩


end Patch
namespace Coordinates

def splitAxis (k : ℕ) : V (k+1) ≃L[ℝ] (V k × ℝ) :=
  (join k).symm.trans ((eu k).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

theorem splitNorm (v : V (k+1)) :
    ‖(splitAxis k v).1‖^2 + (splitAxis k v).2^2 = ‖v‖^2 := by
  obtain ⟨⟨w,t⟩,rfl⟩ := (join k).surjective v
  rw [normJoin]
  simp [splitAxis]
  exact normEu w

def south (v : V k) : V (k+1) :=
  (splitAxis k).symm (v,-Real.sqrt (1-‖v‖^2))

theorem hemisphere (k : ℕ) :
    ∃ e : Crossing.Coordinates k, Crossing.Chart e ∧
      (∀ v, e v = (splitAxis k v.val).1) ∧
      ∀ u, ‖u‖ < 1 → (e.symm u).val = south u := by
  let D : Set (V k) := {v | ‖v‖ < 1}
  let U : Set (HandleData.Sphere (k+1)) := {v | (splitAxis k v.val).2 < 0}
  have op : IsOpen D := isOpen_lt continuous_norm continuous_const
  have ou : IsOpen U := isOpen_lt
    ((splitAxis k).continuous.comp continuous_subtype_val).snd continuous_const
  have z : (0 : V k) ∈ D := by simp [D]
  have pos (v : V k) (h : v ∈ D) : 0 < 1-‖v‖^2 := by
    change ‖v‖ < 1 at h
    nlinarith [norm_nonneg v]
  have sm : ContDiffOn ℝ ∞ (south (k := k)) D := by
    refine (splitAxis k).symm.contDiff.comp_contDiffOn (f := fun v => (v,-Real.sqrt (1-‖v‖^2))) ?_
    exact contDiffOn_id.prodMk (((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt
      fun v h => (pos v h).ne').neg)
  have unit (v : V k) (hv : v ∈ D) : ‖south v‖ = 1 := by
    have a := splitNorm (south v)
    simp only [south,ContinuousLinearEquiv.apply_symm_apply,neg_sq,
      Real.sq_sqrt (pos v hv).le] at a
    unfold south
    nlinarith [norm_nonneg ((splitAxis k).symm (v,-Real.sqrt (1-‖v‖^2)))]
  let g : V k → HandleData.Sphere (k+1) := fun v =>
    if h : v ∈ D then ⟨south v, unit v h⟩ else ⟨south 0,unit _ z⟩
  have eg (v) (h : v ∈ D) : (g v).val = south v := by simp [g,h]
  let f : HandleData.Sphere (k+1) → V k := fun v => (splitAxis k v.val).1
  have maps (v) (h : v ∈ U) : f v ∈ D := by
    change (splitAxis k v.val).2 < 0 at h
    change ‖(splitAxis k v.val).1‖ < 1
    have a := splitNorm v.val
    rw [v.property] at a
    nlinarith [sq_pos_of_neg h]
  have back (v) (h : v ∈ U) : south (f v) = v.val := by
    change (splitAxis k v.val).2 < 0 at h
    apply (splitAxis k).injective
    rw [south,ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    have a := splitNorm v.val
    rw [v.property] at a
    change -Real.sqrt (1-‖(splitAxis k v.val).1‖^2) = _
    rw [show 1-‖(splitAxis k v.val).1‖^2 = (splitAxis k v.val).2^2 by linarith,
      Real.sqrt_sq_eq_abs,abs_of_neg h,neg_neg]
  let e : Crossing.Coordinates k := {
    toFun := f
    invFun := g
    source := U
    target := D
    map_source' := maps
    map_target' := by
      intro v hv
      change (splitAxis k (g v).val).2 < 0
      rw [eg v hv,south,ContinuousLinearEquiv.apply_symm_apply]
      exact neg_neg_of_pos (Real.sqrt_pos.mpr (pos v hv))
    left_inv' := fun v hv => Subtype.ext ((eg _ (maps v hv)).trans (back v hv))
    right_inv' := by
      intro v hv
      unfold f
      rw [eg v hv,south,ContinuousLinearEquiv.apply_symm_apply]
    open_source := ou
    open_target := op
    continuousOn_toFun := ((splitAxis k).continuous.comp continuous_subtype_val).fst.continuousOn
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact sm.continuousOn.congr eg }
  refine ⟨e,⟨z,?_⟩,fun _ => rfl,eg⟩
  intro m s p x hp hx
  constructor
  · exact fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
      (splitAxis k).contDiff.fst.contDiffOn
  intro h
  obtain ⟨V,o,mv,l,sl,el⟩ := Surgery.Radial.ambient_comp h op (maps _ hx) sm
  refine ⟨V,o,mv,l,sl,el.trans ?_⟩
  filter_upwards [hp.eventually (ou.eventually_mem hx)] with y hy
  exact back _ hy


open QuadraticData
variable {q : ℕ} {p : C.W.X} {t : ℝ}

/-- A point of the upper level in the Morse chart is in the free face
when its negative coordinate lies in the corresponding disk. -/
theorem atFree (P : Piece H a b k q)
    (M : HandleBlock.LocalModel C.W.smooth H.h p k q)
    (ht : 0 < t) (hb : b = H.h p + t^2)
    (face : ∀ w, P.free w ∈ M.e.source ∧ M.e (P.free w) = t • (bottom P.size w).swap)
    {x : C.W.X} (hx : x ∈ M.e.source) (h : H.h x = b) (z : HandleData.Disk k)
    (hz : (M.e x).1 = t • (radius (-1) P.size • z.val)) :
    ∃ v, P.free (v,z) = x := by
  let y := radius (-1) P.size • z.val
  have eq : ‖(M.e x).2‖^2 = (t * Real.sqrt (1+‖y‖^2))^2 := by
    have e := M.form x hx
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos ht,h] at e
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold y
    linarith [hb]
  let r := t * Real.sqrt (1+‖y‖^2)
  have pos : 0 < r := by unfold r; positivity
  have norm : ‖(M.e x).2‖ = r := by
    change _ = r^2 at eq
    nlinarith [norm_nonneg (M.e x).2]
  let v : HandleData.Sphere q := ⟨r⁻¹ • (M.e x).2,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),norm,inv_mul_cancel₀ pos.ne']⟩
  refine ⟨v,M.e.injOn (face _).1 hx ?_⟩
  rw [(face _).2]
  refine Prod.ext hz.symm ?_
  change t • (Real.sqrt (1+‖y‖^2) • (r⁻¹ • (M.e x).2)) = _
  rw [smul_smul]
  exact smul_inv_smul₀ pos.ne' _

theorem onceOfModels (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q)
    (M : HandleBlock.LocalModel C.W.smooth H.h p k (q+1))
    (ht : 0 < t) (hb : b = H.h p + t^2)
    (face : ∀ w, P.free w ∈ M.e.source ∧ M.e (P.free w) = t • (bottom P.size w).swap)
    (overlap : ∀ w : HandleData.Sphere (k+1),
      (M.e (Q.foot (w,Crossing.disk 0))).1 = t • (splitAxis k w.val).1)
    (pole : ∀ w : HandleData.Sphere (k+1), (splitAxis k w.val).1 = 0 →
      (Q.foot (w,Crossing.disk 0) ∈ M.e.source ↔ w.val = south 0)) : Once P Q := by
  obtain ⟨e,he,ef,es⟩ := hemisphere k
  let j := fun w : HandleData.Sphere (k+1) => Q.foot (w,Crossing.disk 0)
  have mid (w) : H.h (j w) = b := Q.left.2.1 (mem_range_self _)
  have ez : (e.symm 0).val = south 0 := es _ (by simp)
  have se : (splitAxis k (e.symm 0).val).1 = 0 := by rw [← ef,e.right_inv he.1]
  have mp : j (e.symm 0) ∈ M.e.source := (pole _ se).mpr ez
  refine ⟨e,he,?_,?_⟩
  · intro w
    constructor
    · rintro ⟨v,eq⟩
      obtain ⟨h,h'⟩ := face (v,Crossing.disk 0)
      rw [eq] at h h'
      have s := (overlap w).symm.trans (congrArg Prod.fst h')
      change t • (splitAxis k w.val).1 = t • (radius (-1) P.size • (Crossing.disk (0 : V k)).val) at s
      simp only [disk_zero,smul_zero,smul_eq_zero,ht.ne',false_or] at s
      exact Subtype.ext (((pole _ s).mp h).trans ez.symm)
    rintro rfl
    apply atFree P M ht hb face mp (mid _)
    dsimp only [j]
    simp only [overlap,se,disk_zero,smul_zero]
  have hr := Quadratic.radius_pos (-1) P.pos
  let X := dilation (E := V k) (inv_pos.mpr hr)
  refine ⟨X,?_,by rw [X.hasFDerivAt.fderiv]; exact X.surjective⟩
  have cont : ContinuousAt (j ∘ e.symm) 0 :=
    (Q.left.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.comp
      (e.symm.continuousAt he.1)
  have small : ∀ᶠ u in 𝓝 (0 : V k), (Crossing.disk (X u)).val = X u := by
    refine (X.continuous.continuousAt (x := 0)).eventually (p := fun z => (Crossing.disk z).val = z) ?_
    rw [map_zero]
    exact disk_near
  filter_upwards [cont.eventually (M.e.open_source.eventually_mem mp),
    e.open_target.eventually_mem he.1,small] with u hu htu hdu
  obtain ⟨v,hv⟩ := atFree P M ht hb face hu (mid _) (Crossing.disk (X u)) (by
    change (M.e (Q.foot (e.symm u,Crossing.disk 0))).1 = _
    rw [overlap,← ef,e.right_inv htu,hdu]
    exact congrArg (t • ·) (smul_inv_smul₀ hr.ne' u).symm)
  exact ⟨(v,Crossing.disk (X u)),hv,hdu.symm⟩


end Coordinates

namespace Patch
open Coordinates
variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

def width : ℝ := Real.sqrt A.scale * (-normal A.root 0)

theorem widthPos : 0 < A.width := by
  apply mul_pos (Real.sqrt_pos.mpr A.pos)
  have h := A.positive
  unfold normal
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by linarith)))

theorem widthSq : A.width^2 = A.scale * (2*A.root^3/3) := by
  rw [width,mul_pow,Real.sq_sqrt A.pos.le,neg_sq,
    normalSquare A.positive (neg_neg_of_pos A.positive)]
  ring

/-- The two quadratic models have a common middle level at the scale
`width`. Only the first free face and the second attaching core need to
retain their chart formulas. -/
theorem matchedModels :
    ∃ (M : HandleBlock.LocalModel C.W.smooth J.h lo k (d+1-k-1+1))
      (N : HandleBlock.LocalModel C.W.smooth J.h hi (k+1) (d+1-k-1)),
      (∀ x, M.e x = lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (A.e x).2.2)) ∧
      (∀ x, x ∈ M.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ -A.root < (A.e x).2.2) ∧
      (∀ x, N.e x = upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (-(A.e x).2.2))) ∧
      (∀ x, x ∈ N.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ (A.e x).2.2 < A.root) ∧
      ∀ {a c} (P : Piece J a A.center k (d+1-k-1+1))
        (Q : Piece J A.center c (k+1) (d+1-k-1)),
        (∀ w, P.free w ∈ M.e.source ∧ M.e (P.free w) = A.width • (QuadraticData.bottom P.size w).swap) →
        (∀ w, Q.foot (w,Crossing.disk 0) ∈ N.e.source ∧
          N.e (Q.foot (w,Crossing.disk 0)) = A.width • (w.val,0)) → Once P Q := by
  obtain ⟨M,em,sm⟩ := A.lowerModel
  obtain ⟨N,en,sn⟩ := A.upperModel
  refine ⟨M,N,em,sm,en,sn,?_⟩
  intro a c P Q face core
  have proj (x) : (M.e x).1 = (splitAxis k (N.e x).1).1 := by
    rw [em,en]
    change Real.sqrt A.scale • eu k (A.e x).1 =
      (splitAxis k (Real.sqrt A.scale • Coordinates.join k
        ((A.e x).1,normal A.root (-(A.e x).2.2)))).1
    rw [map_smul]
    simp [splitAxis]
  have overlap (w) : (M.e (Q.foot (w,Crossing.disk 0))).1 = A.width • (splitAxis k w.val).1 := by
    rw [proj,(core w).2,Prod.smul_fst,map_smul,Prod.smul_fst]
  refine onceOfModels P Q M A.widthPos (by rw [A.lowValue,A.widthSq]; ring) face overlap ?_
  intro w wh
  let m := A.e.symm (Birth.axis 0)
  have mb := A.ball (Birth.axis 0) (by simpa [Birth.axis] using A.positive.trans A.fit)
  have me : A.e m = Birth.axis 0 := A.e.right_inv mb
  have mm : m ∈ M.e.source := by
    rw [sm,me]
    exact ⟨A.e.map_target mb,by simpa [Birth.axis] using A.positive.trans A.fit,
      neg_neg_of_pos A.positive⟩
  have mn : m ∈ N.e.source := by
    rw [sn,me]
    exact ⟨A.e.map_target mb,by simpa [Birth.axis] using A.positive.trans A.fit,A.positive⟩
  have nm : N.e m = A.width • (south (0 : V k),0) := by
    rw [en,me]
    change (Real.sqrt A.scale • Coordinates.join k (0,normal A.root (-0)),
      Real.sqrt A.scale • eu (d+1-k-1) 0) = _
    apply Prod.ext
    · apply (splitAxis k).injective
      simp [south,map_smul,splitAxis,width]
    · simp
  obtain ⟨nw,ew⟩ := core w
  constructor
  · intro mw
    have hs := (sn _).mp nw
    have ix := (A.intersection _ hs.1 ((sm _).mp mw).2.2 hs.2.2).mp
    rw [← em,← en] at ix
    have eq := ix ⟨Q.left.2.1 (mem_range_self _),by rw [overlap,wh,smul_zero],
      by rw [ew,Prod.smul_snd,smul_zero]⟩
    change Q.foot _ = m at eq
    rw [eq,nm] at ew
    exact (dilation (E := V (k+1)) A.widthPos).injective (congrArg Prod.fst ew.symm)
  intro eq
  have ex := N.e.injOn nw mn (ew.trans (by rw [nm,eq]))
  exact ex.symm ▸ mm

end Patch

namespace Coordinates
open QuadraticData
variable {q : ℕ} {s : ℝ}

theorem radii {z : Plane k q} {b : ℝ} (hb : b ≤ 1/16) (hz : z ∈ block k q b) :
    ‖z.1‖^2 ≤ 5/4 ∧ ‖z.2‖^2 ≤ 5/4 := by
  obtain ⟨⟨l,u⟩,h⟩ := hz
  unfold QuadraticData.f at l u
  unfold QuadraticData.r at h
  have a : ‖z.1‖^2 ≤ 1/4 ∨ ‖z.2‖^2 ≤ 1/4 := by
    by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e.1) (sub_pos.mpr e.2)]
  rcases a with m|m <;> constructor <;> linarith

theorem normalRange (hs : 0 < s) {y : ℝ} (hy : y^2 ≤ 5/6 * s^3) :
    ∃ t, -s < t ∧ |t| ≤ 2*s ∧ normal s t = y := by
  have hl := normalSquare hs (show -s < -s/2 by linarith)
  have hr := normalSquare hs (show -s < 2*s by linarith)
  have sl : normal s (-s/2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have sr : 0 ≤ normal s (2*s) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h : y ∈ Icc (normal s (-s/2)) (normal s (2*s)) := by
    constructor
    · by_contra! he
      nlinarith [pow_pos hs 3]
    · by_contra! he
      nlinarith [pow_pos hs 3]
  have cont : ContinuousOn (normal s) (Icc (-s/2) (2*s)) :=
    fun t ht => (normalSmooth hs (by linarith [ht.1])).1.continuousAt.continuousWithinAt
  obtain ⟨t,⟨l,u⟩,e⟩ := intermediate_value_Icc (by linarith) cont h
  exact ⟨t,by linarith,abs_le.mpr ⟨by linarith,u⟩,e⟩

theorem scaledBound (hs : 0 < s) {v : V k} (hv : ‖v‖^2 ≤ 5/4) :
    ‖(-normal s 0) • v‖^2 ≤ 5/6 * s^3 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,normalSquare hs (neg_neg_of_pos hs)]
  nlinarith [mul_le_mul_of_nonneg_left hv (pow_pos hs 3).le]

theorem supBound (hs : 0 < s) (sm : s < 1/10) {v : ModelData.Euclidean k}
    (hv : squareSum v ≤ 5/6 * s^3) : ‖v‖ ≤ 2*s := by
  have h : ‖eu k v‖ ≤ 2*s := by
    rw [← normEu] at hv
    nlinarith [mul_lt_mul_of_pos_right sm (sq_pos_of_pos hs),norm_nonneg (eu k v)]
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*s)).mpr
    fun i => ((eu k v).norm_apply_le i).trans h

theorem preimage (hs : 0 < s) (sm : s < 1/10) {u : V k} {v : V (q+1)}
    (hu : ‖u‖^2 ≤ 5/4) (hv : ‖v‖^2 ≤ 5/4) :
    ∃ (x : ModelData.Euclidean k) (y : ModelData.Euclidean q) (t : ℝ),
      ‖x‖ ≤ 2*s ∧ ‖y‖ ≤ 2*s ∧ |t| ≤ 2*s ∧ -s < t ∧
      eu k x = (-normal s 0) • u ∧ join q (y,normal s t) = (-normal s 0) • v := by
  obtain ⟨x,ex⟩ := (eu k).surjective ((-normal s 0) • u)
  obtain ⟨⟨y,w⟩,ey⟩ := (join q).surjective ((-normal s 0) • v)
  have hx := scaledBound hs hu
  have hy := scaledBound hs hv
  rw [← ex,normEu] at hx
  rw [← ey,normJoin] at hy
  obtain ⟨t,l,m,e⟩ := normalRange hs (show w^2 ≤ 5/6*s^3 by
    linarith [show 0 ≤ squareSum y by rw [← normEu]; positivity])
  exact ⟨x,y,t,supBound hs sm hx,supBound hs sm (by linarith [sq_nonneg w]),m,l,ex,by rwa [e]⟩
end Coordinates

namespace Patch
open Coordinates QuadraticData
variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

theorem matchedBlocks :
    ∃ (M : HandleBlock.LocalModel C.W.smooth J.h lo k (d+1-k-1+1))
      (N : HandleBlock.LocalModel C.W.smooth J.h hi (k+1) (d+1-k-1)),
      (∀ x, M.e x = lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (A.e x).2.2)) ∧
      (∀ x, x ∈ M.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ -A.root < (A.e x).2.2) ∧
      (∀ x, N.e x = upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e x).1,(A.e x).2.1,normal A.root (-(A.e x).2.2))) ∧
      (∀ x, x ∈ N.e.source ↔ x ∈ A.e.source ∧ ‖A.e x‖ < A.radius ∧ (A.e x).2.2 < A.root) ∧
      (∀ {s : ℝ}, s ≤ 1/16 → ∀ z ∈ block k (d+1-k-1+1) s, A.width • z ∈ M.e.target) ∧
      (∀ {s : ℝ}, s ≤ 1/16 → ∀ z ∈ block (k+1) (d+1-k-1) s, A.width • z ∈ N.e.target) ∧
      ∀ {a c} (P : Piece J a A.center k (d+1-k-1+1))
        (Q : Piece J A.center c (k+1) (d+1-k-1)),
        (∀ w, P.free w ∈ M.e.source ∧ M.e (P.free w) = A.width • (QuadraticData.bottom P.size w).swap) →
        (∀ w, Q.foot (w,Crossing.disk 0) ∈ N.e.source ∧
          N.e (Q.foot (w,Crossing.disk 0)) = A.width • (w.val,0)) → Once P Q := by
  obtain ⟨M,N,em,sm,en,sn,h⟩ := A.matchedModels
  refine ⟨M,N,em,sm,en,sn,?_,?_,h⟩
  · intro s hs z hz
    obtain ⟨u,v⟩ := radii hs hz
    obtain ⟨x,y,t,hx,hy,ht,l,ex,ey⟩ := Coordinates.preimage A.positive A.small u v
    let p : Space k (d+1-k-1) := (x,y,t)
    have hp : ‖p‖ < A.radius := by
      simp only [p,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
      exact ⟨hx.trans_lt A.wide,hy.trans_lt A.wide,ht.trans_lt A.wide⟩
    have ep := A.e.right_inv (A.ball _ hp)
    have m : A.e.symm p ∈ M.e.source := by
      rw [sm,ep]
      exact ⟨A.e.map_target (A.ball _ hp),hp,l⟩
    have eq : M.e (A.e.symm p) = A.width • z := by
      rw [em,ep]
      change Real.sqrt A.scale • (eu k x,Coordinates.join _ (y,normal A.root t)) = _
      rw [ex,ey,width,mul_smul]
      rfl
    exact eq ▸ M.e.map_source m
  intro s hs z hz
  obtain ⟨u,v⟩ := radii hs hz
  obtain ⟨y,x,t,hy,hx,ht,l,ey,ex⟩ := Coordinates.preimage A.positive A.small v u
  let p : Space k (d+1-k-1) := (x,y,-t)
  have hp : ‖p‖ < A.radius := by
    simp only [p,Prod.norm_def,Real.norm_eq_abs,abs_neg,max_lt_iff]
    exact ⟨hx.trans_lt A.wide,hy.trans_lt A.wide,ht.trans_lt A.wide⟩
  have ep := A.e.right_inv (A.ball _ hp)
  have m : A.e.symm p ∈ N.e.source := by
    rw [sn,ep]
    exact ⟨A.e.map_target (A.ball _ hp),hp,neg_lt.mp l⟩
  have eq : N.e (A.e.symm p) = A.width • z := by
    rw [en,ep]
    change Real.sqrt A.scale • (Coordinates.join k (x,normal A.root (- -t)),eu _ y) = _
    rw [neg_neg,ex,ey,width,mul_smul]
    rfl
  exact eq ▸ N.e.map_source m


/-- Arbitrarily thin quadratic blocks at a fixed height scale. Each pair
of pieces extending the indicated faces has a single transverse crossing. -/
theorem matchedCores (hd : k < d+1) (idx : HasIndex C.W.smooth J.h lo k)
    (idy : HasIndex C.W.smooth J.h hi (k+1)) :
    ∃ (M : HandleBlock.LocalModel C.W.smooth J.h lo k (d+1-k-1+1))
      (N : HandleBlock.LocalModel C.W.smooth J.h hi (k+1) (d+1-k-1)),
      (∀ {s : ℝ}, s ≤ 1/16 → ∀ z ∈ block k (d+1-k-1+1) s, A.width • z ∈ M.e.target) ∧
      (∀ {s : ℝ}, s ≤ 1/16 → ∀ z ∈ block (k+1) (d+1-k-1) s, A.width • z ∈ N.e.target) ∧
      ∀ {s r : ℝ}, 0 < s → s ≤ 1/16 → 0 < r → r ≤ 1/16 →
      ∃ (L : Trace.Core J (J.h lo - A.width^2) (J.h lo + A.width^2) k (d+1-k-1+1) s)
        (R : Trace.Core J (J.h hi - A.width^2) (J.h hi + A.width^2) (k+1) (d+1-k-1) r),
        L.inner = Trace.scaled M A.width ∧ R.inner = Trace.scaled N A.width ∧
        ∀ {a c} (P : Piece J a A.center k (d+1-k-1+1))
          (Q : Piece J A.center c (k+1) (d+1-k-1)),
          P.size = s → P.free = L.free → Q.foot = R.foot → Once P Q := by
  obtain ⟨M,N,_,_,_,_,fm,fn,h⟩ := A.matchedBlocks
  refine ⟨M,N,fm,fn,?_⟩
  intro s r ps hs pr hr
  obtain ⟨L,el⟩ := Trace.scaledCore M (by omega) idx ps A.widthPos (fm hs)
  obtain ⟨R,er⟩ := Trace.scaledCore N (by omega) idy pr A.widthPos (fn hr)
  refine ⟨L,R,el,er,?_⟩
  intro a c P Q sz eP eQ
  apply h
  · intro w
    rw [eP,sz,Trace.Core.free,Function.comp_apply,el,Trace.scaled]
    have m := fm hs _ (Quadratic.high L.pos w).property
    exact ⟨M.e.map_target m,M.e.right_inv m⟩
  intro w
  rw [eQ,Trace.Core.foot,Function.comp_apply,er,Trace.scaled]
  have m := fn hr _ (Quadratic.low R.pos (w,Crossing.disk 0)).property
  refine ⟨N.e.map_target m,(N.e.right_inv m).trans ?_⟩
  simp [Quadratic.low,QuadraticData.bottom,disk_zero]

end Patch

open QuadraticData

theorem centeredPiece {x : C.W.X} {t s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (idx : HasIndex C.W.smooth H.h x k) (dim : k+j = d+1)
    (M : HandleBlock.LocalModel C.W.smooth H.h x k j)
    (ht : 0 < t) (hs : 0 < s) (al : a < l) (ub : u < b)
    (el : H.h x - t^2 = l) (eu : H.h x + t^2 = u)
    (only : ∀ y ∈ slab H.h a b, IsCritical C.W.smooth H.h y → y = x)
    (fit : ∀ z ∈ block k j s, t • z ∈ M.e.target) :
    ∃ P : Piece H l u k j, P.size = s ∧
      (∀ z, P.inner z = M.e.symm (t • z.val)) ∧
      (∀ w, P.foot w = M.e.symm (t • QuadraticData.bottom s w)) ∧
      (∀ w, P.free w = M.e.symm (t • (QuadraticData.bottom s w).swap)) := by
  subst l u
  obtain ⟨A,aA,Al⟩ := exists_between al
  obtain ⟨B,uB,Bb⟩ := exists_between ub
  exact BirthCylinder.fixedScale H x dim idx M t s A B ht hs
    (ha.trans_lt aA) Al (by nlinarith) uB (Bb.trans_le hb)
    (fun y hy => only y (Icc_subset_Icc aA.le Bb.le hy)) fit

namespace TwoPoints
open Coordinates
variable {U : Set C.W.X} (D : TwoPoints H a b k U)

theorem gaps :
    a < D.J.h D.lo - D.patch.width^2 ∧
    D.J.h D.lo + D.patch.width^2 = D.patch.center ∧
    D.J.h D.hi - D.patch.width^2 = D.patch.center ∧
    D.J.h D.hi + D.patch.width^2 < b := by
  rw [D.patch.lowValue,D.patch.highValue,D.patch.widthSq]
  exact ⟨by linarith [D.leftGap],by ring,by ring,by linarith [D.rightGap]⟩

theorem marked (ha : 0 ≤ a) (hb : b ≤ 1) (hd : k < d+1)
    {s r : ℝ} (hs : 0 < s) (ls : s ≤ 1/16) (hr : 0 < r) (lr : r ≤ 1/16) :
    let A := D.patch
    let q := d+1-k-1
    ∃ (P : Piece D.J (D.J.h D.lo - A.width^2) A.center k (q+1))
      (Q : Piece D.J A.center (D.J.h D.hi + A.width^2) (k+1) q),
      P.size = s ∧ Q.size = r ∧ Once P Q ∧
      (∀ w, P.foot w ∈ A.e.source ∧ ‖A.e (P.foot w)‖ < A.radius ∧
        -A.root < (A.e (P.foot w)).2.2 ∧
        lower k q (Real.sqrt_pos.mpr A.pos)
          ((A.e (P.foot w)).1,(A.e (P.foot w)).2.1,normal A.root (A.e (P.foot w)).2.2) =
          A.width • QuadraticData.bottom s w) ∧
      (∀ w, Q.foot w ∈ A.e.source ∧ ‖A.e (Q.foot w)‖ < A.radius ∧
        (A.e (Q.foot w)).2.2 < A.root ∧
        upper k q (Real.sqrt_pos.mpr A.pos)
          ((A.e (Q.foot w)).1,(A.e (Q.foot w)).2.1,normal A.root (-(A.e (Q.foot w)).2.2)) =
          A.width • QuadraticData.bottom r w) := by
  dsimp only
  obtain ⟨M,N,em,sm,en,sn,fm,fn,cross⟩ := D.patch.matchedBlocks
  obtain ⟨al,el,eu,ub⟩ := D.gaps
  have pos := sq_pos_of_pos D.patch.widthPos
  have lo : D.J.h D.lo < D.patch.center := by linarith
  have hi : D.patch.center < D.J.h D.hi := by linarith
  obtain ⟨v,cv,vh⟩ := exists_between hi
  obtain ⟨w,lw,wc⟩ := exists_between lo
  obtain ⟨P,ep,_,fp,gp⟩ := centeredPiece ha ((vh.trans D.last).le.trans hb)
    D.low (by omega : k + (d+1-k-1+1) = d+1) M D.patch.widthPos hs al cv rfl el
    (fun y hy cy => (D.only y ⟨hy.1,hy.2.trans (vh.trans D.last).le⟩ cy).resolve_right
      (by rintro rfl; exact vh.not_ge hy.2)) (fm ls)
  obtain ⟨Q,eq,_,fq,_⟩ := centeredPiece (ha.trans (D.first.trans lw).le) hb
    D.high (by omega : k+1 + (d+1-k-1) = d+1) N D.patch.widthPos hr wc ub eu rfl
    (fun y hy cy => (D.only y ⟨(D.first.trans lw).le.trans hy.1,hy.2⟩ cy).resolve_left
      (by rintro rfl; exact lw.not_ge hy.1)) (fn lr)
  have right (z) : Q.foot z ∈ N.e.source ∧
      N.e (Q.foot z) = D.patch.width • QuadraticData.bottom r z := by
    rw [fq]
    have h := fn lr _ (Quadratic.low hr z).property
    exact ⟨N.e.map_target h,N.e.right_inv h⟩
  refine ⟨P,Q,ep,eq,cross P Q ?_ ?_,?_,?_⟩
  · intro z
    rw [gp,ep]
    have h := fm ls _ (Quadratic.high hs z).property
    exact ⟨M.e.map_target h,M.e.right_inv h⟩
  · intro z
    obtain ⟨h,e⟩ := right (z,Crossing.disk 0)
    exact ⟨h,by simpa [QuadraticData.bottom,disk_zero] using e⟩
  · intro z
    have h := fm ls _ (Quadratic.low hs z).property
    have m : P.foot z ∈ M.e.source := by rw [fp]; exact M.e.map_target h
    obtain ⟨h₁,h₂,h₃⟩ := (sm _).mp m
    refine ⟨h₁,h₂,h₃,?_⟩
    rw [← em,fp]
    exact M.e.right_inv h
  · intro z
    obtain ⟨m,e⟩ := right z
    obtain ⟨h₁,h₂,h₃⟩ := (sn _).mp m
    exact ⟨h₁,h₂,h₃,(en _).symm.trans e⟩

end TwoPoints

theorem patchJoined {U : Set C.W.X} {lo hi : C.W.X}
    (A : Patch H J k U lo hi) {x} (hx : x ∈ A.e.source) (small : ‖A.e x‖ < A.radius) :
    JoinedIn U x (A.e.symm 0) := by
  have pos := A.positive.trans A.fit
  have sub : Metric.ball 0 A.radius ⊆ A.e.target := by
    intro z hz
    exact A.ball z (by simpa [Metric.mem_ball] using hz)
  have h := (Metric.isPathConnected_ball (x := (0 : Space k (d+1-k-1))) pos).joinedIn
    (A.e x) (by simpa [Metric.mem_ball] using small) 0 (Metric.mem_ball_self pos)
  have m := h.map (A.e.symm.continuousOn.mono sub)
  rw [A.e.left_inv hx] at m
  exact m.mono (image_subset_iff.mpr fun _ e => A.inside (A.e.map_target (sub e)))

theorem projectJoined (ha : 0 ≤ a) (hb : b ≤ 1) (reg : regular C H.h a b)
    (z y : level H.h a) (v : ℝ) (hv : v ∈ Icc a b)
    (path : JoinedIn (slab H.h a b) y.val (H.flow.move z.val v)) :
    Joined y z := by
  have ma := left_mem_Icc.mpr (hv.1.trans hv.2)
  obtain ⟨emb,cover,_⟩ := (H.flow.travel a b ha hb reg).2 a ma
  let j := fun p : level H.h a × Icc a b => H.flow.move p.1.val p.2.val
  have h : JoinedIn (j '' univ) (j (y,⟨a,ma⟩)) (j (z,⟨v,hv⟩)) := by
    have ey : j (y,⟨a,ma⟩) = y.val :=
      (congrArg (H.flow.move y.val) (show H.h y.val = a from y.property).symm).trans
        (H.flow.stay _)
    rw [ey,image_univ,show range j = slab H.h a b from cover]
    exact path
  exact ((emb.isInducing.joinedIn_image (mem_univ _) (mem_univ _)).mp h).joined.map
    continuous_fst

theorem atPoint (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (reg : regular C H.h a b)
    (z : level H.h a) (hd : k < d+1) :
    ∃ D : TwoPoints H a b k (slab H.h a b), ∃ v ∈ Ioo a b,
      D.patch.e.symm 0 = H.flow.move z.val v := by
  obtain ⟨v,av,vb⟩ := exists_between ab
  have mz : z.val ∈ slab H.h a b := by
    change H.h z.val ∈ Icc a b
    rw [show H.h z.val = a from z.property]
    exact left_mem_Icc.mpr ab.le
  have h := ((H.flow.travel a b ha hb reg).1 _ mz v ⟨av.le,vb.le⟩).1
  have m : H.h (H.flow.move z.val v) ∈ Ioo a b := by rw [h]; exact ⟨av,vb⟩
  have nh := (Exchange.heightContinuous H).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds m)
  obtain ⟨D,e⟩ := createInSlabAt H ha hb reg _ m (slab H.h a b)
    (mem_of_superset nh (preimage_mono Ioo_subset_Icc_self)) k hd
  exact ⟨D,v,⟨av,vb⟩,e⟩


theorem corePath (P : Piece J a c (k+1) (r+1)) (w : HandleData.Sphere (k+1))
    (x : C.W.X) (hx : x ∈ slab J.h a c) (cx : IsCritical C.W.smooth J.h x) :
    JoinedIn (slab J.h a c) x (P.foot (w,Crossing.disk 0)) := by
  obtain ⟨z,hz,_,only⟩ := P.critical
  obtain ⟨y,hy,ey⟩ := P.low (w,Crossing.disk 0)
  have m : JoinedIn (block (k+1) (r+1) P.size) z.val y.val := by
    rw [hz,hy]
    simp only [QuadraticData.bottom,disk_zero,smul_zero,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,Real.sqrt_one,one_smul]
    apply JoinedIn.ofLine (f := fun t : ℝ => (t • w.val,(0 : V (r+1))))
      (by fun_prop) (by simp) (by simp)
    rintro _ ⟨t,ht,rfl⟩
    have p : 0 ≤ t := ht.1
    have q : t ≤ 1 := ht.2
    refine ⟨⟨?_,?_⟩,?_⟩ <;> simp only [f,QuadraticData.r,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg p,w.property,norm_zero] <;> nlinarith [P.pos]
  have n := (joinedIn_iff_joined z.property y.property).mp m
  rw [(only x hx).mp cx,← ey]
  have h : JoinedIn (Set.univ : Set (↥(block (k+1) (r+1) P.size))) z y :=
    joinedIn_univ.mpr n
  apply (h.map P.emb.continuous.continuousOn).mono
  rintro _ ⟨p,_,rfl⟩
  exact Stretch.innerMem P p

theorem component (ha : 0 ≤ a) (hb : b ≤ 1) (reg : regular C H.h a b)
    (z : level H.h a) {v : ℝ} (hv : v ∈ Ioo a b)
    (D : TwoPoints H a b (k+1) (slab H.h a b))
    (e : D.patch.e.symm 0 = H.flow.move z.val v)
    (before : SameLevels H J 0 a) (after : SameLevels H J b 1)
    (P : Piece J a c (k+1) (r+1)) (cb : c ≤ b)
    (hx : D.lo ∈ slab J.h a c) (cx : IsCritical C.W.smooth J.h D.lo)
    (std : Standard J a P.foot) :
    ∃ (ψ : V (k+1) × V r → level J.h a) (L : V (r+1) ≃L[ℝ] (ℝ × V r)),
      openProduct (ambient id) (plotsOn C _) ψ ∧
      (∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
        P.foot (x,Crossing.disk v) = (ψ ((1-(L v).1) • x.val,(L v).2)).val) ∧
      ∃ z' : level J.h a, z'.val = z.val ∧ Joined (ψ 0) z' := by
  obtain ⟨ψ,L,op,germ⟩ := std
  obtain ⟨E,_⟩ := Coordinates.hemisphere k
  let w := E.symm 0
  have foot : P.foot (w,Crossing.disk 0) = (ψ (w.val,0)).val := by
    simpa using germ.self_of_nhds w
  have sub : slab J.h a c ⊆ slab H.h a b := by
    intro y hy
    constructor
    · by_contra! bad
      have eq := (before _ ⟨(H.bounds y).1,bad.le⟩).2 y rfl
      exact bad.not_ge (eq.eq_of_nhds ▸ hy.1)
    · by_contra! bad
      have eq := (after _ ⟨bad.le,(H.bounds y).2⟩).2 y rfl
      exact bad.not_ge (eq.eq_of_nhds ▸ hy.2.trans cb)
  have hp := (corePath P w D.lo hx cx).symm.mono sub
  rw [foot] at hp
  have ha' : ‖Birth.axis (k := k+1) (l := d+1-(k+1)-1) D.patch.root‖ < D.patch.radius := by
    simpa [Birth.axis,Prod.norm_def,Real.norm_eq_abs,abs_of_pos D.patch.positive,
      D.patch.positive.trans D.patch.fit] using D.patch.fit
  have m := D.patch.ball _ ha'
  have path := patchJoined D.patch (D.patch.e.map_target m)
    (by rw [D.patch.e.right_inv m]; exact ha')
  rw [← D.patch.bottom,e] at path
  have same := (before a ⟨ha,le_rfl⟩).1
  let y : level H.h a := ⟨(ψ (w.val,0)).val,by rw [← same]; exact (ψ (w.val,0)).property⟩
  have j := projectJoined ha hb reg z y v (Ioo_subset_Icc_self hv) (hp.trans path)
  let i := Homeomorph.setCongr same.symm
  refine ⟨ψ,L,op,germ,i z,rfl,?_⟩
  have p := (PathConnectedSpace.joined (0 : V (k+1) × V r) (w.val,0)).map op.1.continuous
  exact p.trans (j.map i.continuous)


namespace Padding
open private Rising Rising.congr bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

/-- The affine map may fix either endpoint. Only its value at the critical
point has to lie strictly between the destination cuts. -/
theorem localizedClock (ha : 0 ≤ a) (hb : b ≤ 1) (al : a ≤ l)
    (lc : l < c) (cu : c < u) (ub : u ≤ b) : Nonempty (Clock a l c u b) := by
  have lu := lc.trans cu
  have ab := al.trans_lt (lu.trans_le ub)
  let f := affine l u a b
  have rise (x) : Rising f x := by
    have hd : HasDerivAt f ((b-a)*(1/(u-l))) x :=
      ((((hasDerivAt_id' x).sub_const l).div_const (u-l)).const_mul (b-a)).const_add a
    refine ⟨(show ContDiff ℝ ∞ f by unfold f affine; fun_prop).contDiffAt,?_⟩
    rw [hd.deriv]
    positivity
  have mono : StrictMono f := Data.increasing lu ab
  have left : a < f c := by simpa [f,affine] using mono lc
  have right : f c < b := by simpa [f,affine,(sub_pos.mpr lu).ne'] using mono cu
  have ident (x : ℝ) : Rising id x := ⟨contDiffAt_id,by simp⟩
  obtain ⟨h,L,R,T⟩ := bridge (f := id) (g := f) (al.trans_lt lc) left
    (Eventually.of_forall ident) (Eventually.of_forall rise)
  have rh (x) : Rising h x := by
    rcases le_total x a with e|e
    · exact Rising.congr (ident x) (L x e)
    rcases le_total x c with i|i
    · exact T x ⟨e,i⟩
    exact Rising.congr (rise x) (R x i)
  obtain ⟨g,M,N,S⟩ := bridge (f := h) (g := id) (cu.trans_le ub)
    ((R c le_rfl).eq_of_nhds.trans_lt right) (Eventually.of_forall rh) (Eventually.of_forall ident)
  have rg (x) : Rising g x := by
    rcases le_total x c with e|e
    · exact Rising.congr (rh x) (M x e)
    rcases le_total x b with i|i
    · exact S x ⟨e,i⟩
    exact Rising.congr (ident x) (N x i)
  have cg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun x => (rg x).1
  let w : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let F : ℝ × ℝ → ℝ := fun p => (1-w p.1)*p.2 + w p.1*g p.2
  have off (x : ℝ) (hx : x ≤ a ∨ b ≤ x) : ∀ᶠ y in 𝓝 x, ∀ v, F (v,y) = y := by
    have he : g =ᶠ[𝓝 x] id := hx.elim
      (fun e => (M x (e.trans (al.trans_lt lc).le)).trans (L x e)) (N x)
    filter_upwards [he] with y hy v
    simp only [F,hy,id_eq]
    ring
  refine ⟨⟨F,⟨?_,?_,?_⟩,off,?_⟩⟩
  · have cw : ContDiff ℝ ∞ (⇑w) := w.contDiff
    unfold F
    fun_prop
  · intro x y
    have der := ((hasDerivAt_id' y).const_mul (1-w x)).add
      (((cg.differentiable (by simp) y).hasDerivAt).const_mul (w x))
    change 0 < deriv ((fun t : ℝ => (1-w x)*t) + fun t => w x*g t) y
    rw [der.deriv]
    have hp : 0 < deriv g y := (rg y).2
    rcases (show 0 ≤ w x from w.nonneg).eq_or_lt with e|e
    · rw [← e]; norm_num
    nlinarith [mul_pos e hp,show w x ≤ 1 from w.le_one]
  · intro x y hxy
    rcases hxy with h|h
    · have hx : w x = 0 := w.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact h)
      simp [F,hx]
    exact (off y (by rcases le_abs.mp h with e|e <;> [right;left] <;> linarith)).self_of_nhds x
  · filter_upwards [(M c le_rfl).trans (R c le_rfl)] with y hy
    simp [F,show w 0 = 1 from w.eventuallyEq_one.eq_of_nhds,hy,f]

/-- Restrict an expansion on a longer regular buffer at the same affine slope. -/
theorem restrictStretch {A B L U : ℝ} (S : Stretch H K L U A B)
    (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (lu : l < u)
    (Aa : A ≤ a) (bB : b ≤ B) (Ll : L ≤ l) (uU : u ≤ U)
    (eq : affine L U A B = affine l u a b) :
    ∃ T : Stretch H K l u a b, T.F = S.F := by
  have sub : slab H.h l u ⊆ slab H.h L U := preimage_mono (Icc_subset_Icc Ll uU)
  have big : slab K.h a b ⊆ slab K.h A B := preimage_mono (Icc_subset_Icc Aa bB)
  have tm (x) (hx : x ∈ slab H.h l u) := (S.time x (sub hx)).trans (congrFun eq _)
  have back : MapsTo S.G (slab K.h a b) (slab H.h l u) := by
    intro x hx
    have he := S.time _ (S.toSmall (big hx))
    rw [S.fg (big hx),eq] at he
    change H.h (S.G x) ∈ Icc l u
    rw [← affine_inv lu ab (H.h (S.G x)),← he]
    exact affine_mem ab lu hx
  refine ⟨⟨lu,⟨ha,ab,hb⟩,S.F,S.G,?_,back,fun _ h => S.fg (big h),
    fun _ h => S.gf (sub h),S.cf.mono sub,S.cg.mono big,
    fun g x m => S.plot g x (fun y => sub (m y)),tm,
    fun x h => S.critical x (sub h),fun x h => S.index x (sub h),?_⟩,rfl⟩
  · intro x hx
    change K.h (S.F x) ∈ Icc a b
    rw [tm x hx]
    exact affine_mem lu ab hx
  obtain ⟨w,hw⟩ := S.side
  exact ⟨w,fun p hp i j hi hj => hw p hp i j (Icc_subset_Icc Ll uU hi) (by rw [eq]; exact hj)⟩


theorem buffer {A B : ℝ} (Aa : A ≤ a) (al : a ≤ l) (lu : l < u)
    (ub : u ≤ b) (bB : b ≤ B) (Al : A < l) (uB : u < B) (gap : u-l < b-a) :
    ∃ L U, A < L ∧ L ≤ l ∧ u ≤ U ∧ U < B ∧ affine L U A B = affine l u a b := by
  let s := (u-l)/(b-a)
  have ab := (sub_pos.mpr lu).trans gap
  have ps : 0 < s := div_pos (sub_pos.mpr lu) ab
  have ls : s < 1 := (div_lt_one ab).mpr gap
  have hs : s * (b-a) = u-l := div_mul_cancel₀ _ ab.ne'
  let L := l - s*(a-A)
  let U := u + s*(B-b)
  have Ll : L ≤ l := sub_le_self _ (mul_nonneg ps.le (sub_nonneg.mpr Aa))
  have uU : u ≤ U := le_add_of_nonneg_right (mul_nonneg ps.le (sub_nonneg.mpr bB))
  refine ⟨L,U,?_,Ll,uU,?_,?_⟩
  · unfold L
    rcases Aa.eq_or_lt with e|e
    · rw [e,sub_self,mul_zero,sub_zero]; exact e ▸ Al
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr ls)]
  · unfold U
    rcases bB.eq_or_lt with e|e
    · rw [e,sub_self,mul_zero,add_zero]; exact uB
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr ls)]
  funext x
  have eq : U-L = s*(B-A) := by unfold L U; linarith
  have AB := Al.trans (lu.trans uB)
  unfold affine
  rw [eq,← hs]
  unfold L
  field_simp [ps.ne',ab.ne',(sub_pos.mpr AB).ne']
  <;> ring

theorem expand {A B : ℝ} {p : C.W.X} (hA : 0 ≤ A) (hB : B ≤ 1)
    (Aa : A ≤ a) (al : a ≤ l) (lc : l < H.h p) (cu : H.h p < u)
    (ub : u ≤ b) (bB : b ≤ B) (Al : A < l) (uB : u < B) (gap : u-l < b-a)
    (crit : IsCritical C.W.smooth H.h p)
    (only : ∀ y ∈ slab H.h A B, IsCritical C.W.smooth H.h y → y = p) :
    ∃ (K : Height C) (T : Stretch H K l u a b),
      SameLevels H K 0 a ∧ SameLevels H K b 1 ∧
      (∀ x, H.h x = l → T.F x = H.flow.move x a) ∧
      (∀ x, H.h x = u → T.F x = H.flow.move x b) ∧
      (∀ x, IsCritical C.W.smooth K.h x ↔ IsCritical C.W.smooth H.h x) := by
  have ha := hA.trans Aa
  have hb := bB.trans hB
  have lu := lc.trans cu
  have ab := al.trans_lt (lu.trans_le ub)
  obtain ⟨L,U,hL,Ll,uU,hU,eq⟩ := buffer Aa al lu ub bB Al uB gap
  obtain ⟨J⟩ := localizedClock ha hb al lc cu ub
  obtain ⟨V⟩ := depth H
  let J' : Clock A L (H.h p) U B :=
    ⟨J.F,J.vert,fun x h => J.fixed x (h.imp (·.trans Aa) (bB.trans ·)),by rw [eq]; exact J.middle⟩
  let D : Data H p A L U B :=
    ⟨hA,hB,hL,Ll.trans_lt lc,cu.trans_le uU,hU,crit,only,J',V⟩
  obtain ⟨K,e⟩ := D.height
  obtain ⟨T,hT⟩ := restrictStretch (D.stretch K e) ha ab hb lu Aa bB Ll uU eq
  have same (t) (h : t ≤ a ∨ b ≤ t) :
      level K.h t = level H.h t ∧ ∀ y ∈ level H.h t, K.h =ᶠ[𝓝 y] H.h := by
    rw [e]
    exact ⟨J.levels V h,fun y hy => J.germ V (by rw [show H.h y = t from hy]; exact h)⟩
  have ends (x) (v : ℝ) (hv : v ≤ a ∨ b ≤ v) (he : affine l u a b (H.h x) = v) :
      T.F x = H.flow.move x v := by
    have t : D.up x = v := by
      apply (D.J.strict (D.V.v x)).injective
      dsimp only
      rw [D.upEq,eq,he]
      exact ((J.fixed v hv).self_of_nhds _).symm
    rw [hT]
    exact congrArg (H.flow.move x) t
  refine ⟨K,T,fun _ ht => same _ (.inl ht.2),fun _ ht => same _ (.inr ht.1),
    fun x hx => ends x a (.inl le_rfl) (by simp [hx,affine]),
    fun x hx => ends x b (.inr le_rfl) (by simp [hx,affine,(sub_pos.mpr lu).ne']),?_⟩
  rw [e]
  exact D.crit

variable (S : Stretch H K l u a b)
include S

theorem topFace (P : Piece H l u k j) : (S.piece P).free = S.F ∘ P.free := by
  funext w
  obtain ⟨z,hz,h⟩ := P.high w
  have eq : Quadratic.high P.pos w = z := Subtype.ext hz.symm
  exact congrArg S.F ((congrArg P.inner eq).trans h)

theorem pushGraph (P : Piece H l u k j) {x y} (h : P.graph x y) :
    (S.piece P).graph (S.F x) (S.F y) := by
  obtain ⟨nx,ny,z,hx,ht,hy⟩ := h
  subst x y
  have left := Stretch.baseMem P z.1
  have right := Stretch.outerMem P z
  refine ⟨?_,?_,(S.change P).symm z,?_,?_,?_⟩
  · rintro ⟨p,e⟩
    change (S.expanded P).foot p = _ at e
    rw [S.footEq] at e
    obtain ⟨v,_,ev⟩ := P.low p
    exact nx ⟨p,S.gf.injOn (ev ▸ Stretch.innerMem P v) left e⟩
  · rw [topFace]
    rintro ⟨p,e⟩
    obtain ⟨v,_,ev⟩ := P.high p
    exact ny ⟨p,S.gf.injOn (ev ▸ Stretch.innerMem P v) right e⟩
  · rfl
  · change affine l u a b z.2.val = b
    simp [ht,affine,(sub_pos.mpr S.small).ne']
  change S.F (P.outer (S.change P ((S.change P).symm z))) = _
  rw [Homeomorph.apply_symm_apply]

theorem bottomChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → level H.h l} (op : openProduct (ambient id) (plotsOn C _) φ) :
    ∃ ψ : E → level K.h a, openProduct (ambient id) (plotsOn C _) ψ ∧
      ∀ x, (ψ x).val = S.F (φ x).val := by
  have low (x : level H.h l) : x.val ∈ slab H.h l u :=
    ⟨(show H.h x.val = l from x.property).ge,
      (show H.h x.val = l from x.property).le.trans S.small.le⟩
  have high (x : level K.h a) : x.val ∈ slab K.h a b :=
    ⟨(show K.h x.val = a from x.property).ge,
      (show K.h x.val = a from x.property).le.trans S.large.2.1.le⟩
  let e : level H.h l ≃ₜ level K.h a := {
    toFun := fun x => ⟨S.F x.val,by
      change K.h _ = a
      rw [S.time _ (low x),show H.h x.val = l from x.property]
      simp [affine]⟩
    invFun := fun x => ⟨S.G x.val,by
      have h := S.time _ (S.toSmall (high x))
      rw [S.fg (high x),show K.h x.val = a from x.property] at h
      change H.h _ = l
      rw [← affine_inv S.small S.large.2.1 (H.h _),← h]
      simp [affine]⟩
    left_inv := fun x => Subtype.ext (S.gf (low x))
    right_inv := fun x => Subtype.ext (S.fg (high x))
    continuous_toFun := by apply Continuous.subtype_mk; exact S.cf.comp_continuous continuous_subtype_val low
    continuous_invFun := by apply Continuous.subtype_mk; exact S.cg.comp_continuous continuous_subtype_val high }
  refine ⟨e ∘ φ,⟨e.isOpenEmbedding.comp op.1,?_⟩,fun _ => rfl⟩
  intro z n U f x hx
  exact (op.2 z n U f x hx).trans
    (S.plot (Subtype.val ∘ φ ∘ f) x (fun t => low (φ (f t)))).symm
end Padding

structure Extension (P : Piece H l c k (r+1)) (Q : Piece H c u (k+1) r)
    (a b : ℝ) where
  J : Height C
  first : Piece J a c k (r+1)
  second : Piece J c b (k+1) r
  before : SameLevels H J 0 a
  after : SameLevels H J b 1
  crit : ∀ x, IsCritical C.W.smooth J.h x ↔ IsCritical C.W.smooth H.h x
  free : first.free = P.free
  foot : second.foot = Q.foot
  F : C.W.X → C.W.X
  bottom : first.foot = F ∘ P.foot
  graph : ∀ x y, P.graph x y → first.graph (F x) y
  chart : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → level H.h l}, openProduct (ambient id) (plotsOn C _) φ →
    ∃ ψ : E → level J.h a, openProduct (ambient id) (plotsOn C _) ψ ∧
      ∀ x, (ψ x).val = F (φ x).val

theorem extendPair {U : Set C.W.X} (D : TwoPoints H a b k U)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (al : a < l) (ll : l < D.J.h D.lo) (lc : D.J.h D.lo < c)
    (ch : c < D.J.h D.hi) (hu : D.J.h D.hi < u) (ub : u < b)
    (P : Piece D.J l c k (r+1)) (Q : Piece D.J c u (k+1) r) :
    ∃ T : Extension P Q a b, D.lo ∈ slab T.J.h a c := by
  have ac := D.first.trans lc
  have cb := ch.trans D.last
  obtain ⟨A,loA,Ac⟩ := exists_between lc
  have aA := D.first.trans loA
  have high (y) (hy : y ∈ slab D.J.h A b) (cy : IsCritical C.W.smooth D.J.h y) :
      y = D.hi :=
    (D.only y ⟨aA.le.trans hy.1,hy.2⟩ cy).resolve_left
      (by rintro rfl; exact loA.not_ge hy.1)
  obtain ⟨K,S,early,late,bot,_,ck⟩ := Padding.expand (ha.trans aA.le) hb Ac.le
    le_rfl ch hu ub.le le_rfl Ac ub (by linarith) (fromIndex D.high) high
  have fixS (x) (hx : D.J.h x = c) : S.F x = x := by
    rw [bot x hx,← hx]
    exact D.J.flow.stay _
  have same := early.restrict (ha.trans al.le) le_rfl
  obtain ⟨R,rf,rg,rp⟩ := P.retain same
  have loweq := ((early _ ⟨ha.trans D.first.le,lc.le⟩).2 D.lo rfl).eq_of_nhds
  have highK : c < K.h D.hi := by
    by_contra! e
    have h : D.hi ∈ level D.J.h (K.h D.hi) := by
      rw [← (early _ ⟨(K.bounds _).1,e⟩).1]
      rfl
    exact ch.not_ge ((show D.J.h D.hi = K.h D.hi from h).le.trans e)
  obtain ⟨B,cB,Bh⟩ := exists_between highK
  have low (y) (hy : y ∈ slab K.h a B) (cy : IsCritical C.W.smooth K.h y) :
      y = D.lo := by
    have m : y ∈ slab D.J.h a b := by
      constructor
      · by_contra! e
        have ey := ((early _ ⟨(D.J.bounds y).1,e.le.trans ac.le⟩).2 y rfl).eq_of_nhds
        exact e.not_ge (ey ▸ hy.1)
      · by_contra! e
        have ey := ((late _ ⟨e.le,(D.J.bounds y).2⟩).2 y rfl).eq_of_nhds
        have bh : K.h D.hi ≤ b := by
          by_contra! g
          have hh : D.hi ∈ level D.J.h (K.h D.hi) := by
            rw [← (late _ ⟨g.le,(K.bounds _).2⟩).1]
            rfl
          exact g.not_ge ((show D.J.h D.hi = K.h D.hi from hh).ge.trans D.last.le)
        exact e.not_ge (ey ▸ hy.2.trans (Bh.le.trans bh))
    exact (D.only y m ((ck y).mp cy)).resolve_right (by rintro rfl; exact Bh.not_ge hy.2)
  obtain ⟨J,T,left,right,_,top,cj⟩ := Padding.expand ha (Bh.le.trans (K.bounds _).2)
    le_rfl al.le (ll.trans_eq loweq.symm) (loweq.trans_lt lc)
    le_rfl cB.le al cB (by linarith) ((ck _).mpr (fromIndex D.low)) low
  have fixT (x) (hx : K.h x = c) : T.F x = x := by
    rw [top x hx,← hx]
    exact K.flow.stay _
  obtain ⟨Q',qf,_⟩ := (S.piece Q).retain (right.restrict le_rfl hb)
  refine ⟨⟨J,T.piece R,Q',trans (early.restrict le_rfl ac.le) left,
    trans late (right.restrict cb.le le_rfl),fun x => (cj x).trans (ck x),?_,?_,T.F,?_,?_,?_⟩,?_⟩
  · rw [Padding.topFace,← rg]
    exact funext fun w => fixT _ (R.right.2.1 (mem_range_self w))
  · rw [qf]
    exact funext fun w => (S.footEq Q w).trans (fixS _ (Q.left.2.1 (mem_range_self w)))
  · rw [← rf]
    exact funext (T.footEq R)
  · intro x y h
    rw [← rp] at h
    have m : K.h y = c := by
      obtain ⟨_,_,z,_,ht,rfl⟩ := h
      exact (R.height z).trans ht
    exact (fixT y m) ▸ Padding.pushGraph T R h
  · intro E _ _ φ op
    have e := (same l ⟨le_rfl,P.interval.2.1.le⟩).1
    let i := Homeomorph.setCongr e.symm
    have oi : openProduct (ambient id) (plotsOn C _) (i ∘ φ) :=
      ⟨i.isOpenEmbedding.comp op.1,fun z n V f x hx => op.2 z n V f x hx⟩
    exact Padding.bottomChart T oi

  · change J.h D.lo ∈ Icc a c
    constructor
    · by_contra! e
      have m : D.lo ∈ level K.h (J.h D.lo) := by
        rw [← (left _ ⟨(J.bounds _).1,e.le⟩).1]
        rfl
      exact e.not_ge ((D.first.le.trans loweq.ge).trans (show K.h D.lo = J.h D.lo from m).le)
    · by_contra! e
      have m : D.lo ∈ level K.h (J.h D.lo) := by
        rw [← (right _ ⟨e.le,(J.bounds _).2⟩).1]
        rfl
      exact e.not_ge ((show K.h D.lo = J.h D.lo from m).ge.trans (loweq.le.trans lc.le))

def LocalLink (P : Piece H l c k (r+1)) (Q : Piece H c u (k+1) r) : Prop :=
  ∃ χ : V d → level H.h l, openProduct (ambient id) (plotsOn C _) χ ∧
    range P.foot ⊆ range (Subtype.val ∘ χ) ∧
    ∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (χ x).val (Q.foot p)

namespace Extension
variable {P : Piece H l c (k+1) (r+1)} {Q : Piece H c u (k+2) r}
    (D : Extension P Q a b)
include D

theorem standard (h : Standard H l P.foot) : Standard D.J a D.first.foot := by
  obtain ⟨φ,L,op,eq⟩ := h
  obtain ⟨ψ,op',e⟩ := D.chart op
  refine ⟨ψ,L,op',?_⟩
  filter_upwards [eq] with v hv w
  rw [D.bottom,Function.comp_apply,hv,e]

theorem once (h : Once P Q) : Once D.first D.second := by
  unfold Once
  rw [D.free,D.foot]
  exact h

theorem link (h : LocalLink P Q) : LocalLink D.first D.second := by
  obtain ⟨χ,op,inside,lnk⟩ := h
  obtain ⟨ψ,op',e⟩ := D.chart op
  refine ⟨ψ,op',?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨x,hx⟩ := inside (mem_range_self p)
    exact ⟨x,(e x).trans ((congrArg D.F hx).trans (congrFun D.bottom p).symm)⟩
  intro p
  rw [D.free,D.foot]
  rcases lnk p with h|⟨x,hx⟩
  · exact Or.inl h
  exact Or.inr ⟨x,by rw [e]; exact D.graph _ _ hx⟩

end Extension

/-- The remaining local geometry is posed on the two symmetric cubic bands,
before either one is stretched. -/
def localGeometry : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d} {H : Height C} {a b : ℝ},
    6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 → k+1+r = d →
    0 ≤ a → b ≤ 1 → regular C H.h a b →
    ∀ D : TwoPoints H a b (k+1) (slab H.h a b),
    ∃ (P : Piece D.J (D.J.h D.lo - D.patch.width^2) D.patch.center (k+1) (r+1))
      (Q : Piece D.J D.patch.center (D.J.h D.hi + D.patch.width^2) (k+2) r),
      Once P Q ∧ LocalLink P Q ∧ Standard D.J (D.J.h D.lo - D.patch.width^2) P.foot

theorem ofGeometry (h : localGeometry.{u}) : BirthBall.linkedType.{u} := by
  intro d k r C H a b dim hk kd kr ha ab hb reg z
  obtain ⟨D,v,hv,e⟩ := atPoint ha ab hb reg z (by omega : k+1 < d+1)
  obtain ⟨P,Q,cross,ball,std⟩ := h dim hk kd kr ha hb reg D
  obtain ⟨al,lc,ch,ub⟩ := D.gaps
  have pos := sq_pos_of_pos D.patch.widthPos
  obtain ⟨T,m⟩ := extendPair D ha hb al (sub_lt_self _ pos)
    ((lt_add_of_pos_right _ pos).trans_eq lc) (ch.symm.trans_lt (sub_lt_self _ pos))
    (lt_add_of_pos_right _ pos) ub P Q
  have before := trans D.before T.before
  have after := trans D.after T.after
  refine ⟨T.J,_,T.first,T.second,before,after,T.once cross,T.link ball,?_⟩

  exact component ha hb reg z hv D e before after T.first T.second.interval.2.1.le m
    ((T.crit _).mpr (fromIndex D.low)) (T.standard std)


/-- A boundary carried outside the open region by the first exterior keeps the entire
second attaching wall on the chosen side. No transversality assumption
on the second wall at the seam is needed. -/
theorem linkOfBarrier (P : Piece H l c k (r+1)) (Q : Piece H c u (k+1) r)
    (U : Set C.W.X) (φ : V d → level H.h l)
    (op : openProduct (ambient id) (plotsOn C _) φ)
    (low : U ∩ level H.h l ⊆ range (Subtype.val ∘ φ))
    (foot : range P.foot ⊆ U) (high : range Q.foot ⊆ U) (_openU : IsOpen U)
    (barrier : ∀ (x : Exchange.Base P) (t : Icc l c),
      P.outer (x,t) ∈ frontier U → Exchange.finish P x ∉ U) :
    LocalLink P Q := by
  refine ⟨φ,op,fun y hy => low ⟨foot hy,P.left.2.1 hy⟩,?_⟩
  intro p
  by_cases m : Q.foot p ∈ range P.free
  · exact Or.inl m
  obtain ⟨x,hx,ex⟩ := Exchange.liftTop P (Q.left.2.1 (mem_range_self p)) m
  let γ := fun t : Icc l c => P.outer (x,t)
  have cg : Continuous γ := P.exterior.1.continuous.comp
    (continuous_const.prodMk continuous_id)
  have top : Exchange.finish P x ∈ U := ex.symm ▸ high (mem_range_self p)
  letI : PreconnectedSpace (Icc l c) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have all : γ ⁻¹' U = univ := by
    by_contra bad
    obtain ⟨t,ht⟩ := nonempty_frontier_iff.mpr
      (show (γ ⁻¹' U).Nonempty ∧ γ ⁻¹' U ≠ univ from ⟨⟨Exchange.last P,top⟩,bad⟩)
    have hit := barrier x t (cg.frontier_preimage_subset U ht)
    exact hit top
  have base : x.val ∈ U := by
    let t : Icc l c := ⟨l,le_rfl,P.interval.2.1.le⟩
    rw [← P.start (x,t) rfl]
    exact show t ∈ γ ⁻¹' U by rw [all]; exact mem_univ _
  obtain ⟨v,hv⟩ := low ⟨base,x.property.1⟩
  exact Or.inr ⟨v,by
    rw [show (φ v).val = x.val from hv]
    exact ⟨hx,m,(x,Exchange.last P),rfl,rfl,ex⟩⟩

/-- Unconditional extension with exact parametrized single crossing,
including both endpoint germs. -/
theorem crossed (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (reg : regular C H.h a b)
    (z : level H.h a) (dim : k+1+r = d) :
    ∃ (J : Height C) (t : ℝ) (P : Piece J a t (k+1) (r+1)) (Q : Piece J t b (k+2) r),
      SameLevels H J 0 a ∧ SameLevels H J b 1 ∧ Once P Q ∧
      (Standard J a P.foot →
        ∃ (ψ : V (k+1) × V r → level J.h a) (L : V (r+1) ≃L[ℝ] (ℝ × V r)),
          openProduct (ambient id) (plotsOn C _) ψ ∧
          (∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
            P.foot (x,Crossing.disk v) = (ψ ((1-(L v).1) • x.val,(L v).2)).val) ∧
          ∃ z' : level J.h a, z'.val = z.val ∧ Joined (ψ 0) z') := by
  have hd : k+1 < d+1 := by omega
  obtain ⟨D,v,hv,e⟩ := atPoint ha ab hb reg z hd
  have eq : r = d+1-(k+1)-1 := by omega
  subst r
  obtain ⟨P,Q,_,_,cross,_,_⟩ := D.marked ha hb hd
    (by norm_num : (0:ℝ) < 1/16) le_rfl (by norm_num : (0:ℝ) < 1/16) le_rfl
  obtain ⟨al,lc,ch,ub⟩ := D.gaps
  have pos := sq_pos_of_pos D.patch.widthPos
  obtain ⟨T,m⟩ := extendPair D ha hb al (sub_lt_self _ pos)
    ((lt_add_of_pos_right _ pos).trans_eq lc) (ch.symm.trans_lt (sub_lt_self _ pos))
    (lt_add_of_pos_right _ pos) ub P Q
  have before := trans D.before T.before
  have after := trans D.after T.after
  exact ⟨T.J,_,T.first,T.second,before,after,T.once cross,
    component ha hb reg z hv D e before after T.first T.second.interval.2.1.le m
      ((T.crit _).mpr (fromIndex D.low))⟩


namespace Spanning

/-- On the lower cut put z=t/root and n=‖y‖²/root³. The squared
negative radius divided by root³ is D. Multiplying the negative vector
by (z+4)^5 straightens the fold of the spanning disk. -/
def D (n z : ℝ) := z^3/3 - z + 4/3 + n
def radial (n z : ℝ) := (z+4)^10 * D n z

variable {n z w R : ℝ}

theorem lowerBound (hn : 0 ≤ n) (hz : -2 ≤ z) : 2/3 ≤ D n z := by
  unfold D
  nlinarith [mul_nonneg (sq_nonneg (z-1)) (by linarith : 0 ≤ z+2)]

theorem feasible (hn : 0 ≤ n) (hz : 0 ≤ D n z) (le : z ≤ w) :
    0 ≤ D n w := by
  rcases le_total (-2) w with h|h
  · linarith [lowerBound hn h]
  have m : 0 ≤ (w-z)*(w^2+w*z+z^2-3) := by
    apply mul_nonneg (sub_nonneg.mpr le)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show w ≤ 0 by linarith) (show z ≤ 0 by linarith)]
  unfold D at *
  linarith

theorem slope (hn : 0 ≤ n) (hz : -3 < z) (h : 0 ≤ D n z) :
    0 < deriv (radial n) z := by
  have d : HasDerivAt (D n) (z^2-1) z := by
    convert (((((hasDerivAt_id' z).pow 3).div_const 3).sub (hasDerivAt_id' z)).add_const
      (4/3)).add_const n using 1
    <;> norm_num <;> ring
    funext t; unfold D; ring
  have p := (((hasDerivAt_id' z).add_const 4).pow 10).mul d
  have e : deriv (radial n) z = (z+4)^9 * (10*D n z + (z+4)*(z^2-1)) := by
    rw [show deriv (radial n) z = _ from p.deriv]
    norm_num
    <;> ring
  rw [e]
  have pos : 0 < z+4 := by linarith
  apply mul_pos (by positivity)
  rcases lt_or_ge z (-2) with l|l
  · have g : 0 < z^2-1 := by nlinarith
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos pos g)
  have b := lowerBound hn l
  rcases le_total z 1 with v|v
  · nlinarith [mul_nonneg pos.le (sq_nonneg z)]
  exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg pos.le (by nlinarith))

theorem unique (hn : 0 ≤ n) (hz : -3 < z) (hw : -3 < w)
    (h : 0 ≤ R) (ez : radial n z = R) (ew : radial n w = R) : z = w := by
  have monotone (x y : ℝ) (hx : -3 < x) (xy : x < y) (ex : radial n x = R) :
      radial n x < radial n y := by
    have pos : 0 < x+4 := by linarith
    have m : 0 ≤ D n x := nonneg_of_mul_nonneg_right (h.trans ex.ge) (by positivity : 0 < (x+4)^10)
    have sm : StrictMonoOn (radial n) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · unfold radial D
        fun_prop
      intro t ht
      have l := (show t ∈ Icc x y from interior_subset ht).1
      exact slope hn (hx.trans_le l) (feasible hn m l)
    exact sm (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy
  rcases lt_trichotomy z w with a|a|a
  · exact ((monotone z w hz a ez).ne (ez.trans ew.symm)).elim
  · exact a
  exact ((monotone w z hw a ew).ne (ew.trans ez.symm)).elim

theorem solve (hn : n ∈ Icc (0:ℝ) 1) (hr : R ∈ Ico 0 (2*6^10 : ℝ)) :
    ∃ z ∈ Ioo (-3:ℝ) 2, radial n z = R := by
  have ct : Continuous (radial n) := by unfold radial D; fun_prop
  apply intermediate_value_Ioo (by norm_num : (-3:ℝ) ≤ 2) ct.continuousOn
  constructor <;> unfold radial D <;> linarith [hn.1,hn.2,hr.1,hr.2]

open Classical in
def root (n R : ℝ) : ℝ :=
  if e : ∃ z ∈ Ioo (-3:ℝ) 2, radial n z = R then e.choose else 0

theorem spec (hn : n ∈ Icc (0:ℝ) 1) (hr : R ∈ Ico 0 (2*6^10 : ℝ)) :
    root n R ∈ Ioo (-3:ℝ) 2 ∧ radial n (root n R) = R := by
  rw [root,dif_pos (solve hn hr)]
  exact (solve hn hr).choose_spec

theorem smoothRoot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N B : E → ℝ} {x : E} (sn : ContDiffAt ℝ ∞ N x) (sb : ContDiffAt ℝ ∞ B x)
    (bounds : ∀ᶠ y in 𝓝 x, N y ∈ Icc (0:ℝ) 1 ∧ B y ∈ Ico 0 (2*6^10 : ℝ)) :
    ContDiffAt ℝ ∞ (fun y => root (N y) (B y)) x := by
  let z := root (N x) (B x)
  obtain ⟨hn,hb⟩ := bounds.self_of_nhds
  obtain ⟨hz,he⟩ := spec hn hb
  have p : 0 < z+4 := by have h : -3 < z := hz.1; linarith
  have h : 0 ≤ D (N x) z := nonneg_of_mul_nonneg_right (hb.1.trans he.ge)
    (by positivity : 0 < (z+4)^10)
  let F := fun q : E × ℝ => radial (N q.1) q.2 - B q.1
  have sm : ContDiffAt ℝ ∞ F (x,z) := by
    have a := sn.comp (x,z) contDiffAt_fst
    have b := sb.comp (x,z) contDiffAt_fst
    unfold F radial D
    unfold Function.comp at a b
    fun_prop
  have d : 0 < deriv (fun y => F (x,y)) z := by
    change 0 < deriv (fun y => radial (N x) y - B x) z
    rw [deriv_sub_const]
    exact slope hn.1 hz.1 h
  have ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have inv : ((fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    let m := deriv (fun y => F (x,y)) z
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 m d.ne'),ContinuousLinearMap.ext_ring ?_⟩
    change m * 1 = fderiv ℝ F (x,z) (0,1)
    rw [mul_one]
    exact ((sm.differentiableAt ne).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z x).prodMk (hasDerivAt_id' _))).deriv
  have g := sm.contDiffAt_implicitFunction ne inv
  have gt : -3 < sm.implicitFunction ne inv x := by
    rw [sm.implicitFunction_apply_self]; exact hz.1
  apply g.congr_of_eventuallyEq
  filter_upwards [bounds,sm.eventually_apply_implicitFunction ne inv,
    g.continuousAt.eventually (Ioi_mem_nhds gt)] with y hy ey ly
  have eq : F (x,z) = 0 := sub_eq_zero.mpr he
  exact unique hy.1.1 (spec hy.1 hy.2).1.1 ly hy.2.1 (spec hy.1 hy.2).2
    (sub_eq_zero.mp (ey.trans eq))


open Coordinates
variable {q : ℕ} {s : ℝ}

def domain (k q : ℕ) (s : ℝ) : Set (V k × V q) :=
  {p | ‖p.2‖^2 / s^3 < 1 ∧ ‖p.1‖^2 / s^3 < 2*6^10}

theorem opened (k q : ℕ) (s : ℝ) : IsOpen (domain k q s) :=
  (isOpen_lt (show Continuous (fun p : V k × V q => ‖p.2‖^2 / s^3) by fun_prop) (continuous_const (y := (1:ℝ)))).inter
    (isOpen_lt (show Continuous (fun p : V k × V q => ‖p.1‖^2 / s^3) by fun_prop) (continuous_const (y := (2*6^10:ℝ))))

def heightRatio (s : ℝ) (p : V k × V q) :=
  root (‖p.2‖^2 / s^3) (‖p.1‖^2 / s^3)

def lift (s : ℝ) (p : V k × V q) : Space k q :=
  let z := heightRatio s p
  ((eu k).symm (((z+4)^5)⁻¹ • p.1),(eu q).symm p.2,s*z)

def project (s : ℝ) (v : Space k q) : V k × V q :=
  (((v.2.2/s + 4)^5) • eu k v.1,eu q v.2.1)

theorem smoothProject (s : ℝ) : ContDiff ℝ ∞ (project (k := k) (q := q) s) := by
  unfold project
  fun_prop

theorem ratio (hs : 0 < s) {p : V k × V q} (hp : p ∈ domain k q s) :
    heightRatio s p ∈ Ioo (-3:ℝ) 2 ∧
    radial (‖p.2‖^2 / s^3) (heightRatio s p) = ‖p.1‖^2 / s^3 :=
  spec ⟨by positivity,hp.1.le⟩ ⟨by positivity,hp.2⟩

theorem smoothLift (hs : 0 < s) :
    ContDiffOn ℝ ∞ (lift (k := k) (q := q) s) (domain k q s) := by
  intro p hp
  have h : ContDiffAt ℝ ∞ (heightRatio (k := k) (q := q) s) p := by
    apply smoothRoot
    · exact ((contDiff_snd.norm_sq ℝ).div_const _).contDiffAt
    · exact ((contDiff_fst.norm_sq ℝ).div_const _).contDiffAt
    filter_upwards [(opened k q s).eventually_mem hp] with y hy
    exact ⟨⟨by positivity,hy.1.le⟩,by positivity,hy.2⟩
  have ne : (heightRatio s p+4)^5 ≠ 0 :=
    pow_ne_zero _ (by linarith [(ratio hs hp).1.1])
  apply ContDiffAt.contDiffWithinAt
  exact ((eu k).symm.contDiff.contDiffAt.comp p
    ((((h.add contDiffAt_const).pow 5).inv ne).smul contDiffAt_fst)).prodMk
    (((eu q).symm.contDiff.contDiffAt.comp p contDiffAt_snd).prodMk (contDiffAt_const.mul h))

theorem projectLift (hs : 0 < s) {p : V k × V q} (hp : p ∈ domain k q s) :
    project s (lift s p) = p := by
  have ne : (heightRatio s p+4)^5 ≠ 0 :=
    pow_ne_zero _ (by linarith [(ratio hs hp).1.1])
  simp [lift,project,mul_div_cancel_left₀ _ hs.ne',smul_inv_smul₀ ne]

def equation (s : ℝ) (v : Space k q) :=
  base v - s^2*v.2.2 = -(4*s^3/3)

theorem equation_iff (hs : 0 < s) (v : Space k q) :
    equation s v ↔ D (squareSum v.2.1 / s^3) (v.2.2/s) = squareSum v.1 / s^3 := by
  unfold equation base quadraticModel D
  field_simp [hs.ne']
  <;> constructor <;> intro h <;> linarith

theorem radial_eq (hs : 0 < s) (v : Space k q) :
    radial (‖(project s v).2‖^2 / s^3) (v.2.2/s) =
      ((v.2.2/s + 4)^5)^2 * D (squareSum v.2.1 / s^3) (v.2.2/s) ∧
    ‖(project s v).1‖^2 / s^3 = ((v.2.2/s + 4)^5)^2 * (squareSum v.1 / s^3) := by
  simp only [project,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,normEu,radial]
  constructor <;> ring

theorem liftEq (hs : 0 < s) {p : V k × V q} (hp : p ∈ domain k q s) :
    equation s (lift s p) := by
  have rt : (lift s p).2.2 / s = heightRatio s p := mul_div_cancel_left₀ _ hs.ne'
  have pos : 0 < (lift s p).2.2 / s + 4 := by rw [rt]; linarith [(ratio hs hp).1.1]
  obtain ⟨a,b⟩ := radial_eq hs (lift s p)
  rw [equation_iff hs]
  apply mul_left_cancel₀ (by positivity : (((lift s p).2.2/s + 4)^5)^2 ≠ 0)
  rw [← a,← b,projectLift hs hp,rt]
  exact (ratio hs hp).2

theorem liftProject (hs : 0 < s) {v : Space k q}
    (hv : equation s v) (h : -3 < v.2.2/s) (m : project s v ∈ domain k q s) :
    lift s (project s v) = v := by
  obtain ⟨a,b⟩ := radial_eq hs v
  rw [(equation_iff hs v).mp hv] at a
  obtain ⟨hr,er⟩ := ratio hs m
  have e := unique (by positivity : 0 ≤ ‖(project s v).2‖^2 / s^3)
    hr.1 h (by positivity) er (a.trans b.symm)
  have ne : (v.2.2/s+4)^5 ≠ 0 := pow_ne_zero _ (by linarith)
  unfold lift
  simp only [e]
  simp only [project,inv_smul_smul₀ ne,ContinuousLinearEquiv.symm_apply_apply,
    mul_div_cancel₀ _ hs.ne',show s * (v.2.2 / s) = v.2.2 by field_simp,Prod.mk.eta]


theorem liftBound (hs : 0 < s) (sm : s < 1/10) {p : V k × V q}
    (hp : p ∈ domain k q s) : ‖lift s p‖ ≤ 4*s := by
  let v := lift s p
  have z : v.2.2 / s ∈ Ioo (-3:ℝ) 2 := by
    rw [show v.2.2 / s = heightRatio s p from mul_div_cancel_left₀ _ hs.ne']
    exact (ratio hs hp).1
  have n : squareSum v.2.1 / s^3 < 1 := by
    rw [← normEu]
    change ‖(project s v).2‖^2 / s^3 < 1
    rw [show project s v = p from projectLift hs hp]
    exact hp.1
  have e : D (squareSum v.2.1 / s^3) (v.2.2/s) = squareSum v.1 / s^3 :=
    (equation_iff hs _).mp (liftEq hs hp)
  have b : squareSum v.1 / s^3 ≤ 8 := by
    rw [← e]
    unfold D
    linarith [z.1,pow_le_pow_left₀ (show 0 ≤ (2:ℝ) - v.2.2/s by linarith [z.2])
      (show 2-v.2.2/s ≤ 5 by linarith [z.1]) 1,
      (show (v.2.2/s)^3 ≤ 2^3 from (Odd.strictMono_pow (by decide : Odd 3)).monotone z.2.le)]
  have bound {i} (x : ModelData.Euclidean i) (h : squareSum x / s^3 ≤ 8) : ‖x‖ ≤ 4*s := by
    have g := (div_le_iff₀ (by positivity : 0 < s^3)).mp h
    rw [← normEu] at g
    have t : ‖eu i x‖ ≤ 4*s := by nlinarith [mul_lt_mul_of_pos_right sm (sq_pos_of_pos hs)]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*s)).mpr
      fun j => ((eu i x).norm_apply_le j).trans t
  change ‖v‖ ≤ 4*s
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (bound v.1 b) (max_le (bound v.2.1 (by linarith))
    (abs_le.mpr (by constructor <;> linarith [(lt_div_iff₀ hs).mp z.1,(div_lt_iff₀ hs).mp z.2])))


open SmoothHandle.Gluing
variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

theorem inTarget {p : V k × V (d+1-k-1)} (hp : p ∈ domain k (d+1-k-1) A.root) :
    lift A.root p ∈ A.e.target :=
  A.ball _ ((liftBound A.positive A.small hp).trans_lt A.room)

def cut := J.h lo - A.width^2

theorem onCut {v : Space k (d+1-k-1)} (h : ‖v‖ < A.radius) :
    J.h (A.e.symm v) = cut A ↔ equation A.root v := by
  rw [A.form v h,cut,A.lowValue,A.widthSq,equation]
  have e : A.center - A.scale * (2*A.root^3/3) - A.scale * (2*A.root^3/3) =
      A.center + A.scale * (-(4*A.root^3/3)) := by ring
  rw [e,add_right_inj,mul_right_inj' A.pos.ne']

def chart (p : domain k (d+1-k-1) A.root) : level J.h (cut A) :=
  ⟨A.e.symm (lift A.root p.val),(onCut A ((liftBound A.positive A.small p.property).trans_lt
    A.room)).mpr (liftEq A.positive p.property)⟩

theorem read (p) : A.e (chart A p).val = lift A.root p.val :=
  A.e.right_inv (inTarget A p.property)

theorem continuous : Continuous (chart A) := by
  apply Continuous.subtype_mk
  exact A.e.symm.continuousOn.comp_continuous
    ((smoothLift A.positive).continuousOn.comp_continuous continuous_subtype_val
      (fun p => p.property)) (fun p => inTarget A p.property)

theorem readBack (x : level J.h (cut A)) (hx : x.val ∈ A.e.source)
    (h : ‖A.e x.val‖ < A.radius) (t : -3 < (A.e x.val).2.2/A.root)
    (m : project A.root (A.e x.val) ∈ domain k (d+1-k-1) A.root) :
    chart A ⟨_,m⟩ = x := by
  have e := (onCut A h).mp (by rw [A.e.left_inv hx]; exact x.property)
  apply Subtype.ext
  change A.e.symm (lift _ _) = x.val
  rw [liftProject A.positive e t m,A.e.left_inv hx]

theorem openEmbedding : IsOpenEmbedding (chart A) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous A) ?_ ?_
  · intro p q e
    have h := congrArg (fun x : level J.h (cut A) => project A.root (A.e x.val)) e
    rw [read,read,projectLift A.positive p.property,projectLift A.positive q.property] at h
    exact Subtype.ext h
  intro S hs
  let V := {v : Space k (d+1-k-1) | ‖v‖ < A.radius ∧ -3 < v.2.2/A.root ∧
    project A.root v ∈ Subtype.val '' S}
  have op : IsOpen V := by
    have h₁ : IsOpen {v : Space k (d+1-k-1) | ‖v‖ < A.radius} :=
      isOpen_lt continuous_norm continuous_const
    have h₂ : IsOpen {v : Space k (d+1-k-1) | -3 < v.2.2/A.root} :=
      isOpen_lt continuous_const (by fun_prop)
    exact h₁.inter (h₂.inter (((opened _ _ _).isOpenMap_subtype_val S hs).preimage
      (smoothProject A.root).continuous))
  have eq : chart A '' S = Subtype.val ⁻¹' (A.e.source ∩ A.e ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨A.e.map_target (inTarget A p.property),?_⟩
      change A.e (chart A p).val ∈ V
      rw [read]
      refine ⟨(liftBound A.positive A.small p.property).trans_lt A.room,?_,
        p,hp,(projectLift A.positive p.property).symm⟩
      change -3 < A.root * heightRatio A.root p.val / A.root
      rw [mul_div_cancel_left₀ _ A.positive.ne']
      exact (ratio A.positive p.property).1.1
    rintro ⟨hx,h,t,p,hp,ep⟩
    have m : project A.root (A.e x.val) ∈ domain k (d+1-k-1) A.root :=
      (show p.val = project A.root (A.e x.val) from ep) ▸ p.property
    exact ⟨p,hp,(congrArg (chart A) (Subtype.ext ep)).trans (readBack A x hx h t m)⟩
  rw [eq]
  exact (A.e.continuousOn.isOpen_inter_preimage A.e.open_source op).preimage continuous_subtype_val

theorem product :
    openProduct (ambient Subtype.val) (plotsOn C _) (chart A) := by
  obtain ⟨c,hc,j,sj,ij,eq⟩ := A.box
  refine ⟨openEmbedding A,?_⟩
  intro z n S f x _
  let g := Subtype.val ∘ chart A ∘ f
  have src (y) : g y ∈ A.e.source := A.e.map_target (inTarget A (f y).property)
  have co (y) := eq _ (src y)
  constructor
  · intro h
    have ct : ContinuousAt g x := continuousAt_subtype_val.comp
      ((continuous A).continuousAt.comp (Quadratic.ambientContinuous IsEmbedding.subtypeVal h))
    have hg : ambient A.e S g x := transfer h (opened _ _ _) (f x).property
      (smoothLift A.positive) (Eventually.of_forall fun y => (read A (f y)).symm)
    have hcg : ambient (fun w => (c w).val) S g x := by
      apply transfer hg j.open_target (show A.e (g x) ∈ j.target by
        rw [(co x).2.2.2]; exact j.map_source (co x).2.2.1) ij
      exact Eventually.of_forall fun y =>
        (congrArg j.symm (co y).2.2.2).trans (j.left_inv (co y).2.2.1)
    refine ⟨ct,fun i hi m => ?_⟩
    obtain ⟨V,hV,hxV,G,hG,eG⟩ := chartContDiffAt_of_compatible
      (C.W.smooth.smoothStructure.property.1.2 c hc i hi) (co x).1 m
    exact transfer hcg hV hxV hG (eG.comp_tendsto ct)
  intro h
  have hg : ambient A.e S g x := transfer (h.2 c hc (co x).1)
    j.open_source (co x).2.2.1 sj (Eventually.of_forall fun y => (co y).2.2.2.symm)
  apply transfer hg isOpen_univ (mem_univ _) (smoothProject A.root).contDiffOn
  filter_upwards with y
  change project A.root (A.e (chart A (f y)).val) = (f y).val
  rw [read,projectLift A.positive (f y).property]


def unitScale : ℝ := -normal A.root 0

theorem scalePos : 0 < unitScale A :=
  pos_of_mul_pos_right A.widthPos (Real.sqrt_nonneg _)

theorem scaleSq : (unitScale A)^2 = 2*A.root^3/3 := by
  rw [unitScale,neg_sq,normalSquare A.positive (neg_neg_of_pos A.positive)]
  ring

def flat (x : HandleData.Disk k) : domain k (d+1-k-1) A.root := by
  refine ⟨((5:ℝ)^5 • (unitScale A • x.val),0),?_,?_⟩
  · simp
  · change ‖((5:ℝ)^5) • (unitScale A • x.val)‖^2 / A.root^3 < _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scalePos A),
      abs_of_pos (by norm_num : (0:ℝ) < 5^5),mul_pow,mul_pow,scaleSq,
      div_lt_iff₀ (pow_pos A.positive 3)]
    have h : ‖x.val‖^2 ≤ 1 := by nlinarith [x.property,norm_nonneg x.val]
    have g := A.positive
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ A.root^3 by positivity),pow_pos g 3]

theorem boundary {x : HandleData.Sphere k} {y : level J.h (cut A)}
    (hy : y.val ∈ A.e.source) (small : ‖A.e y.val‖ < A.radius)
    (lt : -A.root < (A.e y.val).2.2)
    (model : lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
        ((A.e y.val).1,(A.e y.val).2.1,normal A.root (A.e y.val).2.2) =
      A.width • (x.val,0)) :
    chart A (flat A ⟨x.val,x.property.le⟩) = y := by
  let v := A.e y.val
  have e : (eu k v.1,Coordinates.join _ (v.2.1,normal A.root v.2.2)) =
      unitScale A • (x.val,(0 : V (d+1-k-1+1))) := by
    apply smul_right_injective _ (Real.sqrt_pos.mpr A.pos).ne'
    dsimp only
    rw [smul_smul]
    exact model
  have ex : eu k v.1 = unitScale A • x.val := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change Coordinates.join _ (v.2.1,normal A.root v.2.2) = unitScale A • 0 at ey
  rw [smul_zero,← map_zero (Coordinates.join (d+1-k-1))] at ey
  have m := (Coordinates.join _).injective ey
  have val : v.2.2 = A.root := by
    have hh : normal A.root v.2.2 = 0 := congrArg Prod.snd m
    have l : -A.root < v.2.2 := lt
    have p := A.positive
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (Real.sqrt_pos.mpr (by linarith : 0 < (v.2.2+2*A.root)/3)).ne')
  have vy : v.2.1 = 0 := congrArg Prod.fst m
  have proj : project A.root v = (flat A ⟨x.val,x.property.le⟩).val := by
    unfold project
    rw [val,div_self A.positive.ne',vy,map_zero,ex]
    norm_num [flat]
  have mem := (flat A ⟨x.val,x.property.le⟩).property
  rw [← proj] at mem
  have t : -3 < v.2.2/A.root := by rw [val,div_self A.positive.ne']; norm_num
  exact (congrArg (chart A) (Subtype.ext proj.symm)).trans (readBack A y hy small t mem)

set_option maxHeartbeats 700000 in
/-- The crossing pieces can be taken with a flat spanning disk for the
first attaching core in a single chart of the lower level. -/
theorem diskPair (B : TwoPoints H a b k U) (ha : 0 ≤ a) (hb : b ≤ 1) (hd : k < d+1)
    {s r : ℝ} (hs : 0 < s) (ls : s ≤ 1/16) (hr : 0 < r) (lr : r ≤ 1/16) :
    let A := B.patch
    let q := d+1-k-1
    ∃ (P : Piece B.J (cut A) A.center k (q+1))
      (Q : Piece B.J A.center (B.J.h B.hi + A.width^2) (k+1) q),
      P.size = s ∧ Q.size = r ∧ Once P Q ∧
      openProduct (ambient Subtype.val) (plotsOn C _) (chart A) ∧
      ∀ x : HandleData.Sphere k,
        (chart A (flat A ⟨x.val,x.property.le⟩)).val = P.foot (x,Crossing.disk 0) := by
  obtain ⟨P,Q,sp,sq,cross,coord,_⟩ := B.marked ha hb hd hs ls hr lr
  dsimp only
  refine ⟨P,Q,sp,sq,cross,product B.patch,?_⟩
  intro x
  obtain ⟨m,h,t,e⟩ := coord (x,Crossing.disk 0)
  let y : level B.J.h (cut B.patch) := ⟨P.foot (x,Crossing.disk 0),P.left.2.1 (mem_range_self _)⟩
  apply congrArg Subtype.val (show chart B.patch (flat B.patch ⟨x.val,x.property.le⟩) = y from ?_)
  apply boundary B.patch (x := x) (y := y) m h t
  simpa [QuadraticData.bottom,disk_zero] using e

end Spanning
end Cubic
end IndexGeometry.TOP08.TestMarkedBirth

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic
open JointTopology HandleData Set Filter Topology
open scoped ContDiff

namespace Framing
open JointTopology.Bands.Fitting
open private Rising Rising.congr bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

variable {i j : ℕ} {R r : ℝ}

/-- Interpolate between the identity and a rational tail that approaches R. -/
theorem capLine (hr : 0 < r) (hR : r < R) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiffOn ℝ ∞ g (Iio R) ∧
      StrictMono f ∧ (∀ x ≤ r, f x = x) ∧
      (∀ x, f x < R) ∧ Function.LeftInverse g f ∧ ∀ x < R, f (g x) = x := by
  let b := r+1
  let h := fun t : ℝ => R - (R-r)/(1+t)
  have rh (t : ℝ) (ht : 0 < t) : Rising h t := by
    have p : 0 < 1+t := by linarith
    have d := ((hasDerivAt_const t (R-r)).div ((hasDerivAt_id' t).const_add 1) p.ne').const_sub R
    refine ⟨contDiffAt_const.sub (contDiffAt_const.div
      (contDiffAt_const.add contDiffAt_id) p.ne'),?_⟩
    unfold h
    rw [show deriv (fun t => R - (R-r)/(1+t)) t = _ from d.deriv]
    have := sub_pos.mpr hR
    simp only [zero_mul,zero_sub,neg_div,neg_neg,mul_one]
    positivity
  have rise (x : ℝ) : Rising id x := ⟨contDiffAt_id,by simp⟩
  have bp : 0 < b := by unfold b; linarith
  have gap : r < h b := by
    unfold h
    rw [lt_sub_comm,div_lt_iff₀ (by linarith : 0 < 1+b)]
    nlinarith
  obtain ⟨f,L,U,D⟩ := bridge (f := id) (g := h) (show r < b by unfold b; linarith)
    gap (Eventually.of_forall rise) ((isOpen_Ioi.eventually_mem bp).mono rh)
  have rf (x) : Rising f x := by
    rcases le_total x r with e|e
    · exact Rising.congr (rise x) (L _ e)
    rcases le_total x b with a|a
    · exact D x ⟨e,a⟩
    exact Rising.congr (rh _ (bp.trans_le a)) (U _ a)
  have sf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => (rf x).1
  have inc : StrictMono f := strictMono_of_deriv_pos fun x => (rf x).2
  have small (x : ℝ) : f x < R := by
    let t := max b x
    apply (inc.monotone (le_max_right b x)).trans_lt
    rw [(U t (le_max_left _ _)).eq_of_nhds]
    have p := bp.trans_le (le_max_left b x)
    exact sub_lt_self _ (div_pos (sub_pos.mpr hR) (by linarith))
  have onto (x) (hx : x < R) : ∃ y, f y = x := by
    rcases le_total x r with l|l
    · exact ⟨_,(L _ l).eq_of_nhds⟩
    let t := max b ((R-r)/(R-x))
    have bt : b ≤ t := le_max_left _ _
    have hp : 0 < R-x := sub_pos.mpr hx
    have big : x ≤ f t := by
      rw [(U _ bt).eq_of_nhds]
      unfold h
      rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 1+t)]
      have := (div_le_iff₀ hp).mp (show (R-r)/(R-x) ≤ t from le_max_right _ _)
      nlinarith
    obtain ⟨y,_,e⟩ := intermediate_value_Icc (show r ≤ t by unfold b at bt; linarith)
      sf.continuous.continuousOn (show x ∈ Icc (f r) (f t) from
        ⟨(L r le_rfl).eq_of_nhds.le.trans l,big⟩)
    exact ⟨y,e⟩
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun inc.injective
  refine ⟨f,g,sf,?_,inc,fun x h => (L x h).eq_of_nhds,small,gf,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := onto _ hy
    have dt := sf.contDiffAt (x := x)
    have dx := dt.hasStrictDerivAt (by simp)
    let e := (inc.injective.injOn (s := univ)).toPartialEquiv _ _
    have op : IsOpenMap (e.source.domRestrict e) :=
      (isOpenMap_of_hasStrictDerivAt (f := f)
        (fun x => sf.contDiffAt.hasStrictDerivAt (by simp)) (fun x => (rf x).2.ne')).comp
        isOpen_univ.isOpenMap_subtype_val
    let j := OpenPartialHomeomorph.ofContinuousOpenRestrict e sf.continuous.continuousOn op isOpen_univ
    have h : f x ∈ j.target := j.map_source (mem_univ x)
    have eq : j.symm =ᶠ[𝓝 (f x)] g := by
      filter_upwards [j.open_target.mem_nhds h] with z hz
      exact (gf _).symm.trans (congrArg g (show f (j.symm z) = z from j.right_inv hz))
    have cd : ContDiffAt ℝ ∞ j (j.symm (f x)) := sf.contDiffAt
    exact ((j.contDiffAt_symm_deriv (show deriv j (j.symm (f x)) ≠ 0 from (rf _).2.ne') h
      (cd.differentiableAt (by simp)).hasDerivAt cd).congr_of_eventuallyEq eq.symm).contDiffWithinAt
  intro x hx
  obtain ⟨y,rfl⟩ := onto x hx
  rw [gf y]

def rad (f : ℝ → ℝ) (x : V i) : V i := (f ‖x‖ / ‖x‖) • x

theorem unchanged {f : ℝ → ℝ} {x : V i} (e : f ‖x‖ = ‖x‖) : rad f x = x := by
  by_cases h : x = 0
  · simp [rad,h]
  rw [rad,e,div_self (norm_ne_zero_iff.mpr h),one_smul]

theorem normRad {f : ℝ → ℝ} {x : V i} (z : f 0 = 0) (h : 0 ≤ f ‖x‖) :
    ‖rad f x‖ = f ‖x‖ := by
  by_cases e : x = 0
  · simp [rad,e,z]
  rw [rad,norm_smul,Real.norm_of_nonneg (div_nonneg h (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr e)]

theorem undo {f g : ℝ → ℝ} {x : V i} (z : f 0 = 0)
    (h : x ≠ 0 → 0 < f ‖x‖) (e : g (f ‖x‖) = ‖x‖) :
    rad g (rad f x) = x := by
  by_cases hx : x = 0
  · simp [rad,hx]
  rw [rad,normRad z (h hx).le,e,rad,smul_smul]
  field_simp [(h hx).ne',norm_ne_zero_iff.mpr hx]
  <;> simp

theorem smoothRad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {v : E → V i} {f : E → ℝ → ℝ} (hv : ContDiffAt ℝ ∞ v x)
    (zero : v x = 0 → ∀ᶠ y in 𝓝 x, f y ‖v y‖ = ‖v y‖)
    (away : v x ≠ 0 → ContDiffAt ℝ ∞ (fun y => f y ‖v y‖) x) :
    ContDiffAt ℝ ∞ (fun y => rad (f y) (v y)) x := by
  by_cases h : v x = 0
  · exact hv.congr_of_eventuallyEq ((zero h).mono fun _ e => unchanged e)
  exact ((away h).div (hv.norm ℝ h) (norm_ne_zero_iff.mpr h)).smul hv

def ball (i : ℕ) (R : ℝ) := {x : V i | ‖x‖ < R}

theorem cap (i : ℕ) (hr : 0 < r) (hR : r < R) :
    ∃ F G : V i → V i, ContDiff ℝ ∞ F ∧ ContDiffOn ℝ ∞ G (ball i R) ∧
      (∀ x, ‖x‖ ≤ r → F x = x) ∧ (∀ x, F x ∈ ball i R) ∧
      Function.LeftInverse G F ∧ ∀ x ∈ ball i R, F (G x) = x := by
  obtain ⟨f,g,cf,cg,inc,fixf,small,left,right⟩ := capLine hr hR
  have fz := fixf 0 hr.le
  have fixg (x) (h : x ≤ r) : g x = x := (congrArg g (fixf x h)).symm.trans (left x)
  have pos (x : V i) (hx : x ≠ 0) := fz.symm.trans_lt (inc (norm_pos_iff.mpr hx))
  refine ⟨rad f,rad g,?_,?_,fun x hx => unchanged (fixf _ hx),?_,
    fun x => undo fz (pos x) (left _),?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    apply smoothRad (f := fun _ => f) (v := id) contDiffAt_id
    · intro e
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x‖ < r by change x = 0 at e; simpa [e] using hr))] with y hy
      exact fixf _ hy.le
    exact fun h => cf.contDiffAt.comp x (contDiffAt_id.norm ℝ h)
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply smoothRad (f := fun _ => g) (v := id) contDiffAt_id
    · intro e
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x‖ < r by change x = 0 at e; simpa [e] using hr))] with y hy
      exact fixg _ hy.le
    exact fun h => (cg.contDiffAt (Iio_mem_nhds (show ‖x‖ < R from hx))).comp x
      (contDiffAt_id.norm ℝ h)
  · intro x
    change ‖rad f x‖ < R
    rw [normRad fz (fz.ge.trans (inc.monotone (norm_nonneg x)))]
    exact small _
  intro x hx
  refine undo (fixg 0 hr.le) (fun h => inc.lt_iff_lt.mp ?_) (right _ hx)
  rw [fz,right _ hx]
  exact norm_pos_iff.mpr h

def warp (F : ℝ × ℝ → ℝ) (p : V i × V j) : V i × V j :=
  (rad (fun t => 1 + F (‖p.2‖^2,t-1)) p.1,p.2)

theorem warpSmooth {F : ℝ × ℝ → ℝ} (sf : ContDiff ℝ ∞ F)
    (small : ∀ n t, (1:ℝ)/2 ≤ |t| → F (n,t) = t) :
    ContDiff ℝ ∞ (warp (i := i) (j := j) F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  refine ContDiffAt.prodMk (smoothRad (v := Prod.fst)
    (f := fun q : V i × V j => fun t => 1+F (‖q.2‖^2,t-1)) contDiffAt_fst ?_ ?_) contDiffAt_snd
  · intro e
    filter_upwards [(continuous_fst.norm.continuousAt (x := p)).eventually
      (gt_mem_nhds (show ‖p.1‖ < (1:ℝ)/2 by rw [e]; norm_num))] with y hy
    rw [small _ _ (by exact le_trans (by linarith : (1:ℝ)/2 ≤ -(‖y.1‖-1)) (neg_le_abs _))]
    ring
  intro h
  exact contDiffAt_const.add (sf.contDiffAt.comp p
    ((contDiffAt_snd.norm_sq ℝ).prodMk ((contDiffAt_fst.norm ℝ h).sub contDiffAt_const)))

theorem warpLeft {F G : ℝ × ℝ → ℝ}
    (sm : ∀ n, StrictMono (fun t => F (n,t))) (fz : ∀ n, F (n,-1) = -1)
    (gf : ∀ n t, G (n,F (n,t)) = t) :
    Function.LeftInverse (warp (i := i) (j := j) G) (warp F) := by
  intro p
  refine Prod.ext (undo (f := fun t => 1 + F (‖p.2‖^2,t-1))
    (g := fun t => 1 + G (‖p.2‖^2,t-1)) ?_ ?_ ?_) rfl
  · rw [zero_sub,fz]; ring
  · intro e
    have h : F (‖p.2‖^2,-1) < F (‖p.2‖^2,‖p.1‖-1) :=
      sm _ (by linarith [norm_pos_iff.mpr e] : (-1:ℝ) < ‖p.1‖-1)
    rw [fz] at h
    linarith
  rw [add_sub_cancel_left,gf]
  ring

theorem realize (i j : ℕ) {f : ℝ × ℝ → ℝ} (hz : f (0,0) = 1)
    (hf : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ ∞ f p)
    (hp : 0 < deriv (fun t => f (0,t)) 0) :
    ∃ e : (V i × V j) ≃ₜ (V i × V j), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ x : HandleData.Sphere i, ∀ y : V j, ‖y‖^2 = p.1 →
        e ((1+p.2) • x.val,y) = (f p • x.val,y) := by
  let h := fun p => f p - 1
  have sh : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ ∞ h p :=
    hf.mono fun p hp => hp.sub contDiffAt_const
  have d : 0 < deriv (fun t => h (0,t)) 0 := by unfold h; rwa [deriv_sub_const]
  have l : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun y => h (0,y)) t ∧
      0 < deriv (fun y => h (0,y)) t := by
    have r := regular_near (f := h) (p := (0,0)) sh d
    filter_upwards [(show ContinuousAt (fun t : ℝ => ((0:ℝ),t)) 0 from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually r] with t ht
    exact ⟨ht.1.comp t (contDiffAt_const.prodMk contDiffAt_id),ht.2⟩
  obtain ⟨g,cg,dg,eq,eg⟩ := extendLine (f := fun t => h (0,t)) (by norm_num : (0:ℝ) < 1/2) (sub_eq_zero.mpr hz) l
  obtain ⟨F,vert,ef,_⟩ := extendVertical (by norm_num : (0:ℝ) < 1/2) cg dg eg sh eq.symm
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have back (n t) : vert.back (n,F (n,t)) = t := (vert.slice n).symm_apply_apply t
  have fore (n t) : F (n,vert.back (n,t)) = t := vert.undo (n,t)
  have mf (n) : StrictMono (fun t => F (n,t)) := strictMono_of_deriv_pos (vert.pos n)
  have mb (n) : StrictMono (fun t => vert.back (n,t)) := by
    intro a b ab
    exact (mf n).lt_iff_lt.mp (by dsimp only; rw [fore,fore]; exact ab)
  have fb (n t) (ht : (1:ℝ)/2 ≤ |t|) : vert.back (n,t) = t :=
    (congrArg (fun v => vert.back (n,v)) (vert.fixed n t (.inr ht))).symm.trans (back n t)
  have wf := warpSmooth (i := i) (j := j) vert.smooth (fun n t h => vert.fixed n t (.inr h))
  have wb := warpSmooth (i := i) (j := j) vert.back_smooth fb
  let e : (V i × V j) ≃ₜ (V i × V j) :=
    ⟨⟨warp F,warp vert.back,warpLeft mf (fun n => vert.fixed _ _ (.inr (by norm_num))) back,
      warpLeft mb (fun n => fb _ _ (by norm_num)) fore⟩,wf.continuous,wb.continuous⟩
  refine ⟨e,wf,wb,?_⟩
  have pos : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), 0 < 1+p.2 :=
    (isOpen_lt continuous_const (continuous_const.add continuous_snd)).eventually_mem
      (by norm_num : (0:ℝ) < 1+(0:ℝ))
  filter_upwards [ef,pos] with p ep pp x y hy
  change warp F _ = _
  unfold warp
  simp only [rad,norm_smul,Real.norm_of_nonneg pp.le,x.property,mul_one,hy,add_sub_cancel_left,
    Prod.mk.eta,ep,h,smul_smul,div_mul_cancel₀ _ pp.ne']
  ring_nf
end Framing
end IndexGeometry.TOP08.TestMarkedBirth.Cubic

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
open Surgery.CrossingProof SmoothManifolds
open scoped ContDiff
universe u
variable {d k r j : ℕ} {C : Region.{u} d} {H J : Height C}
namespace Framing
open Spanning
variable {s a : ℝ}

theorem inBall {b : ℝ} (hs : 0 < s) (hb : 0 < b) (x : V k) :
    x ∈ ball k (Real.sqrt (b*s^3)) ↔ ‖x‖^2 / s^3 < b := by
  rw [div_lt_iff₀ (by positivity : 0 < s^3)]
  exact Real.lt_sqrt (norm_nonneg x)

theorem cover (k j : ℕ) (hs : 0 < s) (ha : 0 < a) (small : a^2 < 2*6^10*s^3) :
    ∃ e : (V k × V j) ≃ₜ domain k j s, ContDiff ℝ ∞ (Subtype.val ∘ e) ∧
      (∃ G : V k × V j → V k × V j, ContDiffOn ℝ ∞ G (domain k j s) ∧
        ∀ x, G (e x).val = x) ∧
      ∀ᶠ p in 𝓝 ((a,0) : ℝ × V j), ∀ x : HandleData.Sphere k,
        (e (p.1 • x.val,p.2)).val = (p.1 • x.val,p.2) := by
  let R := Real.sqrt (2*6^10*s^3)
  let T := Real.sqrt (1*s^3)
  have lt : a < R := (Real.lt_sqrt ha.le).mpr small
  obtain ⟨b,ab,bR⟩ := exists_between lt
  have pt : 0 < T := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c,hc,ct⟩ := exists_between pt
  obtain ⟨f,g,cf,cg,fixf,mf,gf,fg⟩ := cap k (ha.trans ab) bR
  obtain ⟨u,v,cu,cv,fixu,mu,vu,uv⟩ := cap j hc ct
  have m (p : V k × V j) :
      p ∈ domain k j s ↔ p.1 ∈ ball k R ∧ p.2 ∈ ball j T := by
    rw [inBall hs (by norm_num : (0:ℝ)<2*6^10) _,inBall hs one_pos _]
    exact and_comm
  let F := Prod.map f u
  let G := Prod.map g v
  have sm : ContDiff ℝ ∞ F := (cf.comp contDiff_fst).prodMk (cu.comp contDiff_snd)
  have sg : ContDiffOn ℝ ∞ G (domain k j s) :=
    (cg.comp contDiffOn_fst fun p hp => ((m p).mp hp).1).prodMk
      (cv.comp contDiffOn_snd fun p hp => ((m p).mp hp).2)
  have left (x) : G (F x) = x := Prod.ext (gf _) (vu _)
  let e : (V k × V j) ≃ₜ domain k j s := {
    toFun := fun x => ⟨F x,(m _).mpr ⟨mf _,mu _⟩⟩
    invFun := fun y => G y.val
    left_inv := left
    right_inv := fun y => Subtype.ext (Prod.ext (fg _ ((m _).mp y.property).1)
      (uv _ ((m _).mp y.property).2))
    continuous_toFun := by apply Continuous.subtype_mk; exact sm.continuous
    continuous_invFun := sg.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property) }
  refine ⟨e,sm,⟨G,sg,left⟩,?_⟩
  have o : ∀ᶠ p in 𝓝 ((a,0) : ℝ × V j), ‖p.1‖ < b ∧ ‖p.2‖ < c :=
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)).eventually_mem
        (show ‖a‖ < b ∧ ‖(0 : V j)‖ < c by simpa [Real.norm_of_nonneg ha.le] using And.intro ab hc)
  filter_upwards [o] with p hp x
  exact Prod.ext (fixf _ (by rw [norm_smul,x.property,mul_one]; exact hp.1.le))
    (fixu _ hp.2.le)

theorem rechart {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : ℝ}
    {φ : F → level H.h b} (h : openProduct (ambient id) (plotsOn C _) φ)
    (e : E ≃ₜ F) (ce : ContDiff ℝ ∞ e) (ci : ContDiff ℝ ∞ e.symm) :
    openProduct (ambient id) (plotsOn C _) (φ ∘ e) := by
  refine ⟨h.1.comp e.isOpenEmbedding,?_⟩
  intro z n S f x hx
  refine Iff.trans ?_ (h.2 _ n S (e ∘ f) x rfl)
  constructor
  · exact fun hg => Germ.map hg e ce
  intro hg
  exact (Germ.map hg e.symm ci).replace
    (Eventually.of_forall fun y => e.symm_apply_apply _)

variable {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

def coreRadius := (5:ℝ)^5 * unitScale A

theorem corePos : 0 < coreRadius A := mul_pos (by norm_num) (scalePos A)

theorem full :
    ∃ φ : V k × V (d+1-k-1) → level J.h (cut A),
      openProduct (ambient id) (plotsOn C _) φ ∧ range φ = range (Spanning.chart A) ∧
      ∀ᶠ p in 𝓝 ((coreRadius A,0) : ℝ × V (d+1-k-1)), ∀ x : HandleData.Sphere k,
        ∃ m : (p.1 • x.val,p.2) ∈ domain k (d+1-k-1) A.root,
          φ (p.1 • x.val,p.2) = Spanning.chart A ⟨_,m⟩ := by
  have small : (coreRadius A)^2 < 2*6^10*A.root^3 := by
    rw [coreRadius,mul_pow,scaleSq]
    linarith [pow_pos A.positive 3]
  obtain ⟨e,sm,⟨G,sg,le⟩,fix⟩ := cover k (d+1-k-1) A.positive (corePos A) small
  have h := Spanning.product A
  refine ⟨Spanning.chart A ∘ e,⟨h.1.comp e.isOpenEmbedding,?_⟩,?_,?_⟩
  · intro z n S f x hx
    refine Iff.trans ?_ (h.2 _ n S (e ∘ f) x rfl)
    constructor
    · exact fun hg => Germ.map hg _ sm
    intro hg
    have g : Germ x (Subtype.val ∘ e ∘ f) := hg
    exact (g.onMap (opened _ _ _) (e (f x)).property sg).replace
      (Eventually.of_forall fun y => le (f y))
  · rw [range_comp,e.surjective.range_eq,image_univ]
  filter_upwards [fix] with p hp x
  have m : (p.1 • x.val,p.2) ∈ domain k (d+1-k-1) A.root := by
    rw [← hp x]; exact (e _).property
  exact ⟨m,congrArg (Spanning.chart A) (Subtype.ext (hp x))⟩

open Coordinates

theorem inverseNormal (hs : 0 < s) :
    ∃ g : ℝ → ℝ, g 0 = s ∧ (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x) ∧
      0 < deriv g 0 ∧ ∀ x, -s < x → g (normal s x) = x := by
  obtain ⟨f,hf,ef,_,si⟩ := normalChart hs
  have m : s ∈ f.source := by rw [hf]; exact show -s < s by linarith
  have z : f s = 0 := by rw [ef]; simp [normal]
  have h : (0:ℝ) ∈ f.target := z ▸ f.map_source m
  have e : f.symm 0 = s := by rw [← z,f.left_inv m]
  have p : 0 < deriv f (f.symm 0) := by
    rw [e,ef]
    exact (normalSmooth hs (by linarith : -s < s)).2
  have a : ContDiffAt ℝ ∞ f (f.symm 0) := by
    rw [e,ef]
    exact (normalSmooth hs (by linarith : -s < s)).1
  refine ⟨f.symm,e,?_,?_,?_⟩
  · exact (f.open_target.eventually_mem h).mono fun _ hx =>
      si.contDiffAt (f.open_target.mem_nhds hx)
  · rw [(f.hasDerivAt_symm h p.ne' (a.differentiableAt (by simp)).hasDerivAt).deriv]
    exact inv_pos.mpr p
  intro x hx
  rw [← ef]
  exact f.left_inv (by rw [hf]; exact hx)

def factor (g : ℝ → ℝ) (p : ℝ × ℝ) :=
  ((g p.2 / A.root + 4)/5)^5 * Real.sqrt (1 + (p.1+p.2^2)/(unitScale A)^2)

theorem factorData {g : ℝ → ℝ} (z : g 0 = A.root)
    (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x) (p : 0 < deriv g 0) :
    factor A g (0,0) = 1 ∧
    (∀ᶠ x in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ ∞ (factor A g) x) ∧
    0 < deriv (fun y => factor A g (0,y)) 0 := by
  refine ⟨by norm_num [factor,z,A.positive.ne'],?_,?_⟩
  · let b (x : ℝ × ℝ) := 1 + (x.1+x.2^2)/(unitScale A)^2
    have cb : ContDiff ℝ ∞ b := by unfold b; fun_prop
    filter_upwards [(continuous_snd.continuousAt (x := ((0,0) : ℝ × ℝ))).eventually sm,
      cb.continuous.continuousAt.eventually (eventually_ne_nhds
        (by simp [b] : b (0,0) ≠ 0))] with x hx h
    exact (((((hx.comp x contDiffAt_snd).div_const A.root).add contDiffAt_const).div_const
      (5:ℝ)).pow 5).mul (cb.contDiffAt.sqrt h)
  have d := (sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have t := ((((d.div_const A.root).add_const 4).div_const 5).pow 5)
  have b := (((((hasDerivAt_id' (0:ℝ)).pow 2).const_add 0).div_const
    ((unitScale A)^2)).const_add 1).sqrt (by norm_num)
  change 0 < deriv (fun y => ((g y / A.root + 4)/5)^5 *
    Real.sqrt (1 + (0+y^2)/(unitScale A)^2)) 0
  refine lt_of_lt_of_eq ?_ (t.mul b).deriv.symm
  norm_num [z,div_self A.positive.ne']
  <;> have := A.positive
  <;> positivity

def linear (j : ℕ) (hs : 0 < s) : V (j+1) ≃L[ℝ] (ℝ × V j) :=
  (dilation (mul_pos (scalePos A) (Quadratic.radius_pos (-1) hs))).trans
    ((splitAxis j).trans ((ContinuousLinearEquiv.prodComm ℝ (V j) ℝ).trans
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _))))

def WallFormula (T : Wall k (d+1-k-1+1) → C.W.X) (s : ℝ) :=
  ∀ w, T w ∈ A.e.source ∧ ‖A.e (T w)‖ < A.radius ∧
    -A.root < (A.e (T w)).2.2 ∧
    lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
      ((A.e (T w)).1,(A.e (T w)).2.1,normal A.root (A.e (T w)).2.2) =
      A.width • QuadraticData.bottom s w

theorem projectFoot {T : Wall k (d+1-k-1+1) → C.W.X} (hs : 0 < s)
    (model : WallFormula A T s) {g : ℝ → ℝ}
    (inv : ∀ x, -A.root < x → g (normal A.root x) = x)
    (v : V (d+1-k-1+1)) (hv : (Crossing.disk v).val = v) (x : HandleData.Sphere k) :
    let p := linear A _ hs v
    project A.root (A.e (T (x,Crossing.disk v))) =
      ((coreRadius A * factor A g (‖p.2‖^2,-p.1)) • x.val,p.2) := by
  let w := (x,Crossing.disk v)
  let z := A.e (T w)
  let y := QuadraticData.radius (-1) s • v
  let p := linear A _ hs v
  have e : (eu k z.1,Coordinates.join _ (z.2.1,normal A.root z.2.2)) =
      unitScale A • (Real.sqrt (1+‖y‖^2) • x.val,y) := by
    apply smul_right_injective _ (Real.sqrt_pos.mpr A.pos).ne'
    dsimp only
    rw [smul_smul]
    have e := (model w).2.2.2
    unfold QuadraticData.bottom at e
    dsimp only [w] at e
    rw [hv] at e
    exact e
  have ex : eu k z.1 = unitScale A • (Real.sqrt (1+‖y‖^2) • x.val) := congrArg Prod.fst e
  have ey : Coordinates.join _ (z.2.1,normal A.root z.2.2) = unitScale A • y := congrArg Prod.snd e
  have ep : (p.2,-p.1) = splitAxis _ (unitScale A • y) := by
    unfold y
    rw [smul_smul]
    change (_, - -_) = _
    rw [neg_neg]
    rfl
  have ep' := ep
  rw [← ey,splitAxis] at ep'
  simp only [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.prodCongr_apply,ContinuousLinearEquiv.refl_apply] at ep'
  have v₁ : -p.1 = normal A.root z.2.2 := congrArg Prod.snd ep'
  have v₂ : p.2 = eu _ z.2.1 := congrArg Prod.fst ep'
  have sq : (‖p.2‖^2 + (-p.1)^2)/(unitScale A)^2 = ‖y‖^2 := by
    have s := splitNorm (unitScale A • y)
    rw [← ep,norm_smul,Real.norm_of_nonneg (scalePos A).le,mul_pow] at s
    rw [s,mul_div_cancel_left₀ _ (pow_ne_zero 2 (scalePos A).ne')]
  change project A.root z = ((coreRadius A * factor A g (‖p.2‖^2,-p.1)) • x.val,p.2)
  unfold factor project
  rw [sq,v₁,inv _ (model w).2.2.1,ex,← v₂,smul_smul,smul_smul,coreRadius]
  congr 2
  ring

theorem fit {g : ℝ → ℝ} (z : g 0 = A.root)
    (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x) (p : 0 < deriv g 0) :
    ∃ ψ : V k × V (d+1-k-1) → level J.h (cut A),
      openProduct (ambient id) (plotsOn C _) ψ ∧
      ∀ᶠ v in 𝓝 ((0,0) : ℝ × V (d+1-k-1)), ∀ x : HandleData.Sphere k,
        ∃ m : ((coreRadius A * factor A g (‖v.2‖^2,v.1)) • x.val,v.2) ∈
          domain k (d+1-k-1) A.root,
          ψ ((1+v.1) • x.val,v.2) = Spanning.chart A ⟨_,m⟩ := by
  obtain ⟨zero,cd,dp⟩ := factorData A z sm p
  obtain ⟨e,se,si,act⟩ := realize k (d+1-k-1) zero cd dp
  obtain ⟨φ,op,_,ef⟩ := full A
  let L := (dilation (E := V k) (corePos A)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (V (d+1-k-1)))
  have t := rechart op L.toHomeomorph L.contDiff L.symm.contDiff
  refine ⟨(φ ∘ L) ∘ e,rechart t e se si,?_⟩
  let b := fun v : ℝ × V (d+1-k-1) => (‖v.2‖^2,v.1)
  have cb : Continuous b := by unfold b; fun_prop
  have tb : Tendsto b (𝓝 ((0,0) : ℝ × V (d+1-k-1))) (𝓝 (0,0)) := by
    simpa [b] using (cb.continuousAt (x := ((0,0) : ℝ × V (d+1-k-1)))).tendsto
  let c := fun v : ℝ × V (d+1-k-1) => (coreRadius A * factor A g (b v),v.2)
  have tc : Tendsto c (𝓝 ((0,0) : ℝ × V (d+1-k-1))) (𝓝 (coreRadius A,0)) := by
    have h : Tendsto (factor A g ∘ b) (𝓝 ((0,0) : ℝ × V (d+1-k-1))) (𝓝 1) := by
      rw [← zero]
      exact cd.self_of_nhds.continuousAt.tendsto.comp tb
    simpa only [mul_one,c,Function.comp_def] using
      ((tendsto_const_nhds (x := coreRadius A)).mul h).prodMk_nhds
        (continuous_snd.continuousAt (x := ((0,0) : ℝ × V (d+1-k-1)))).tendsto
  filter_upwards [tb.eventually act,tc.eventually ef] with v hv hf x
  obtain ⟨m,eq⟩ := hf x
  refine ⟨m,?_⟩
  change φ (L (e ((1+v.1) • x.val,v.2))) = _
  rw [hv x v.2 rfl]
  change φ (coreRadius A • (factor A g (b v) • x.val),v.2) = _
  rw [smul_smul]
  exact eq

theorem framed {T : Wall k (d+1-k-1+1) → C.W.X} (hs : 0 < s)
    (model : WallFormula A T s) (low : range T ⊆ level J.h (cut A)) :
    let q := d+1-k-1
    ∃ (ψ : V k × V q → level J.h (cut A)) (L : V (q+1) ≃L[ℝ] (ℝ × V q)),
      openProduct (ambient id) (plotsOn C _) ψ ∧
      ∀ᶠ v in 𝓝 (0 : V (q+1)), ∀ x : HandleData.Sphere k,
        T (x,Crossing.disk v) = (ψ ((1-(L v).1) • x.val,(L v).2)).val := by
  dsimp only
  obtain ⟨g,hz,sm,p,inv⟩ := inverseNormal A.positive
  obtain ⟨ψ,op,e⟩ := fit A hz sm p
  let L := linear A (d+1-k-1) hs
  let N := fun v => (-(L v).1,(L v).2)
  have cn : Continuous N := by unfold N; fun_prop
  have tn : Tendsto N (𝓝 0) (𝓝 (0,0)) := by simpa [N] using (cn.continuousAt (x := 0)).tendsto
  refine ⟨ψ,L,op,?_⟩
  filter_upwards [tn.eventually e,disk_near] with v hv hd x
  obtain ⟨m,em⟩ := hv x
  let w := (x,Crossing.disk v)
  let y : level J.h (cut A) := ⟨T w,low (mem_range_self w)⟩
  have eq := projectFoot A hs model inv v hd x
  obtain ⟨src,h,t,_⟩ := model w
  have lt : -3 < (A.e y.val).2.2/A.root := by
    apply (lt_div_iff₀ A.positive).mpr
    change -3 * A.root < (A.e (T w)).2.2
    linarith [A.positive]
  have e₁ : project A.root (A.e y.val) ∈ domain k (d+1-k-1) A.root := eq.symm ▸ m
  have step := readBack A y src h lt e₁
  rw [sub_eq_add_neg]
  exact congrArg Subtype.val (step.symm.trans ((congrArg (Spanning.chart A)
    (Subtype.ext eq)).trans em.symm))

theorem wholeChart (dim : k+(d+1-k-1) = d) :
    ∃ χ : V d → level J.h (cut A), openProduct (ambient id) (plotsOn C _) χ ∧
      range χ = range (Spanning.chart A) := by
  obtain ⟨φ,op,ran,_⟩ := full A
  have e : Module.finrank ℝ (V d) = Module.finrank ℝ (V k × V (d+1-k-1)) := by
    simp [Module.finrank_prod,dim]
  let L := (LinearEquiv.ofFinrankEq _ _ e).toContinuousLinearEquiv
  exact ⟨_,rechart op L.toHomeomorph L.contDiff L.symm.contDiff,
    by rw [range_comp,L.toHomeomorph.surjective.range_eq,image_univ,ran]⟩

theorem standardPair {b : ℝ} (B : TwoPoints H a b (k+1) U) (ha : 0 ≤ a) (hb : b ≤ 1)
    (dim : k+1+r = d) {s t : ℝ} (hs : 0 < s) (ls : s ≤ 1/16) (ht : 0 < t) (lt : t ≤ 1/16) :
    ∃ (P : Piece B.J (cut B.patch) B.patch.center (k+1) (r+1))
      (Q : Piece B.J B.patch.center (B.J.h B.hi+B.patch.width^2) (k+2) r),
      Once P Q ∧ Standard B.J (cut B.patch) P.foot := by
  have eq : r = d+1-(k+1)-1 := by omega
  subst r
  obtain ⟨P,Q,_,_,cross,model,_⟩ := B.marked ha hb (by omega) hs ls ht lt
  exact ⟨P,Q,cross,framed B.patch hs model P.left.2.1⟩
end Framing
end IndexGeometry.TOP08.TestMarkedBirth.Cubic
noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic
open JointTopology HandleData Set Filter Topology
open scoped ContDiff

namespace Shell
open Spanning

variable {n z w R : ℝ}

/-- The same projection works on the boundary of the cylinder at every
height, even though the projection has folds in the interior. -/
def Good (n R : ℝ) : Prop :=
  n ∈ Ioo (-3:ℝ) (5/3) ∧ R ∈ Ico 0 (2*6^10 : ℝ) ∧
  (-9/25 < n ∨ 7/10*6^10 < R)

theorem branch (g : Good n R) (hz : -3 < z) (ez : radial n z = R) :
    -9/25 < n ∨ 1 < z := by
  rcases g.2.2 with h|h
  · exact .inl h
  right
  by_contra! le
  have p : 0 < z+4 := by linarith
  have b : D n z ≤ 11/3 := by
    unfold D
    nlinarith [mul_nonneg (sq_nonneg (z+1)) (show 0 ≤ 2-z by linarith),g.1.2]
  have i := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (z+4)^10)
  unfold radial at ez
  linarith [pow_le_pow_left₀ p.le (show z+4 ≤ 5 by linarith) 10]

theorem feasible' (hn : -9/25 < n ∨ 1 < z) (hz : 0 ≤ D n z) (le : z ≤ w) :
    0 ≤ D n w := by
  rcases hn with h|h
  · rcases le_total (-2) w with l|l
    · unfold D
      nlinarith [mul_nonneg (sq_nonneg (w-1)) (show 0 ≤ w+2 by linarith)]
    have m : 0 ≤ (w-z)*(w^2+w*z+z^2-3) := by
      apply mul_nonneg (sub_nonneg.mpr le)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show w ≤ 0 by linarith) (show z ≤ 0 by linarith)]
    unfold D at *
    linarith
  have m : 0 ≤ (w-z)*(w^2+w*z+z^2-3) := by
    apply mul_nonneg (sub_nonneg.mpr le)
    nlinarith [mul_nonneg (show 0 ≤ w-1 by linarith) (show 0 ≤ z-1 by linarith)]
  unfold D at *
  linarith

theorem slope (hn : -9/25 < n ∨ 1 < z) (hz : -3 < z) (h : 0 ≤ D n z) :
    0 < deriv (radial n) z := by
  have d : HasDerivAt (D n) (z^2-1) z := by
    convert (((((hasDerivAt_id' z).pow 3).div_const 3).sub (hasDerivAt_id' z)).add_const
      (4/3)).add_const n using 1
    <;> norm_num <;> ring
    funext t; unfold D; ring
  have p := (((hasDerivAt_id' z).add_const 4).pow 10).mul d
  have e : deriv (radial n) z = (z+4)^9 * (10*D n z + (z+4)*(z^2-1)) := by
    rw [show deriv (radial n) z = _ from p.deriv]
    norm_num
    <;> ring
  rw [e]
  have pos : 0 < z+4 := by linarith
  apply mul_pos (by positivity)

  rcases lt_or_ge z (-1) with l|l
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos pos (by nlinarith))
  rcases lt_or_ge 1 z with u|u
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos pos (by nlinarith))
  have hi := hn.resolve_right (not_lt.mpr u)
  unfold D
  rcases le_total z 0 with t|t
  · nlinarith [mul_nonneg (show 0 ≤ 1-z^2 by nlinarith) (neg_nonneg.mpr t)]
  nlinarith [mul_nonneg (sq_nonneg (z-2/3)) (show 0 ≤ z+4/3 by linarith),
    sq_nonneg (z-47/72)]

theorem unique (g : Good n R) (hz : -3 < z) (hw : -3 < w)
    (ez : radial n z = R) (ew : radial n w = R) : z = w := by
  have monotone (x y : ℝ) (hx : -3 < x) (xy : x < y) (ex : radial n x = R) :
      radial n x < radial n y := by
    have pos : 0 < x+4 := by linarith
    have m : 0 ≤ D n x := nonneg_of_mul_nonneg_right (g.2.1.1.trans ex.ge) (by positivity : 0 < (x+4)^10)
    have sm : StrictMonoOn (radial n) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · unfold radial D
        fun_prop
      intro t ht
      have l := (show t ∈ Icc x y from interior_subset ht).1
      have a := branch g hx ex
      exact slope (a.imp_right fun i => i.trans_le l) (hx.trans_le l) (feasible' a m l)
    exact sm (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy
  rcases lt_trichotomy z w with a|a|a
  · exact ((monotone z w hz a ez).ne (ez.trans ew.symm)).elim
  · exact a
  exact ((monotone w z hw a ew).ne (ew.trans ez.symm)).elim

theorem solve (g : Good n R) :
    ∃ z ∈ Ioo (-3:ℝ) 3, radial n z = R := by
  have ct : Continuous (radial n) := by unfold radial D; fun_prop
  apply intermediate_value_Ioo (by norm_num : (-3:ℝ) ≤ 3) ct.continuousOn
  constructor <;> unfold radial D <;> linarith [g.1.1,g.1.2,g.2.1.1,g.2.1.2]

open Classical in
def root (n R : ℝ) : ℝ :=
  if e : ∃ z ∈ Ioo (-3:ℝ) 3, radial n z = R then e.choose else 0

theorem spec (g : Good n R) :
    root n R ∈ Ioo (-3:ℝ) 3 ∧ radial n (root n R) = R := by
  rw [root,dif_pos (solve g)]
  exact (solve g).choose_spec

theorem smoothRoot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N B : E → ℝ} {x : E} (sn : ContDiffAt ℝ ∞ N x) (sb : ContDiffAt ℝ ∞ B x)
    (bounds : ∀ᶠ y in 𝓝 x, Good (N y) (B y)) :
    ContDiffAt ℝ ∞ (fun y => root (N y) (B y)) x := by
  let z := root (N x) (B x)
  have gb := bounds.self_of_nhds
  obtain ⟨hz,he⟩ := spec gb
  have p : 0 < z+4 := by have h : -3 < z := hz.1; linarith
  have h : 0 ≤ D (N x) z := nonneg_of_mul_nonneg_right (gb.2.1.1.trans he.ge)
    (by positivity : 0 < (z+4)^10)
  let F := fun q : E × ℝ => radial (N q.1) q.2 - B q.1
  have sm : ContDiffAt ℝ ∞ F (x,z) := by
    have a := sn.comp (x,z) contDiffAt_fst
    have b := sb.comp (x,z) contDiffAt_fst
    unfold F radial D
    unfold Function.comp at a b
    fun_prop
  have d : 0 < deriv (fun y => F (x,y)) z := by
    change 0 < deriv (fun y => radial (N x) y - B x) z
    rw [deriv_sub_const]
    exact slope (branch gb hz.1 he) hz.1 h
  have ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have inv : ((fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    let m := deriv (fun y => F (x,y)) z
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 m d.ne'),ContinuousLinearMap.ext_ring ?_⟩
    change m * 1 = fderiv ℝ F (x,z) (0,1)
    rw [mul_one]
    exact ((sm.differentiableAt ne).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z x).prodMk (hasDerivAt_id' _))).deriv
  have g := sm.contDiffAt_implicitFunction ne inv
  have gt : -3 < sm.implicitFunction ne inv x := by
    rw [sm.implicitFunction_apply_self]; exact hz.1
  apply g.congr_of_eventuallyEq
  filter_upwards [bounds,sm.eventually_apply_implicitFunction ne inv,
    g.continuousAt.eventually (Ioi_mem_nhds gt)] with y hy ey ly
  have eq : F (x,z) = 0 := sub_eq_zero.mpr he
  exact unique hy (spec hy).1.1 ly (spec hy).2
    (sub_eq_zero.mp (ey.trans eq))


open JointTopology.Birth SmoothManifolds Coordinates MorseData SideMorse
variable {k q : ℕ} {s t : ℝ} {p : V k × V q}

def band (s : ℝ) (p : V k × V q) : Prop :=
  ‖p.2‖^2 / s^3 < 1 ∧ ‖p.1‖^2 / s^3 < 2*6^10 ∧
  (98/100 < ‖p.2‖^2 / s^3 ∨ 7/10*6^10 < ‖p.1‖^2 / s^3)

def window (s : ℝ) (k q : ℕ) : Set ((V k × V q) × ℝ) :=
  {x | band s x.1 ∧ x.2 ∈ Ioo (-3/2:ℝ) (1/200)}

theorem isOpen_window : IsOpen (window s k q) := by
  have a : Continuous (fun x : (V k × V q) × ℝ => ‖x.1.2‖^2 / s^3) := by fun_prop
  have b : Continuous (fun x : (V k × V q) × ℝ => ‖x.1.1‖^2 / s^3) := by fun_prop
  exact ((isOpen_lt a continuous_const).inter ((isOpen_lt b continuous_const).inter
    ((isOpen_lt continuous_const a).union (isOpen_lt continuous_const b)))).inter
    (isOpen_Ioo.preimage continuous_snd)

def param (s : ℝ) (p : V k × V q) (t : ℝ) := ‖p.2‖^2 / s^3 - t - 4/3

theorem good (hs : 0 < s) (m : (p,t) ∈ window s k q) :
    Good (param s p t) (‖p.1‖^2 / s^3) := by
  obtain ⟨⟨b,r,a⟩,l,u⟩ := m
  unfold param
  have z : 0 ≤ ‖p.2‖^2 / s^3 := by positivity
  exact ⟨⟨by linarith,by linarith⟩,⟨by positivity,r⟩,a.imp_left (fun h => by linarith)⟩

def ratioAt (s : ℝ) (p : V k × V q) (t : ℝ) := root (param s p t) (‖p.1‖^2 / s^3)

def point (s : ℝ) (p : V k × V q) (t : ℝ) : Space k q :=
  let z := ratioAt s p t
  ((eu k).symm (((z+4)^5)⁻¹ • p.1),(eu q).symm p.2,s*z)

theorem smoothPoint (hs : 0 < s) :
    ContDiffOn ℝ ∞ (fun x => point s x.1 x.2) (window s k q) := by
  intro x hx
  have h : ContDiffAt ℝ ∞ (fun y : (V k × V q) × ℝ => ratioAt s y.1 y.2) x := by
    apply smoothRoot
    · exact ((((contDiff_snd.comp contDiff_fst).norm_sq ℝ).div_const _).sub
        contDiff_snd |>.sub contDiff_const).contDiffAt
    · exact (((contDiff_fst.comp contDiff_fst).norm_sq ℝ).div_const _).contDiffAt
    filter_upwards [isOpen_window.eventually_mem hx] with y hy
    exact good hs hy
  have ne : (ratioAt s x.1 x.2+4)^5 ≠ 0 :=
    pow_ne_zero _ (by unfold ratioAt; linarith [(spec (good hs (p := x.1) (t := x.2) hx)).1.1])
  apply ContDiffAt.contDiffWithinAt
  exact ((eu k).symm.contDiff.contDiffAt.comp x
    ((((h.add contDiffAt_const).pow 5).inv ne).smul (contDiffAt_fst.comp x contDiffAt_fst))).prodMk
    (((eu q).symm.contDiff.contDiffAt.comp x (contDiffAt_snd.comp x contDiffAt_fst)).prodMk
      (contDiffAt_const.mul h))

theorem projectPoint (hs : 0 < s) (hp : (p,t) ∈ window s k q) :
    project s (point s p t) = p := by
  have ne : (ratioAt s p t+4)^5 ≠ 0 :=
    pow_ne_zero _ (by unfold ratioAt; linarith [(spec (good hs hp)).1.1])
  simp [point,project,mul_div_cancel_left₀ _ hs.ne',smul_inv_smul₀ ne]

theorem equationAt (hs : 0 < s) (v : Space k q) :
    base v - s^2*v.2.2 = s^3*t ↔
    D (param s (project s v) t) (v.2.2/s) = squareSum v.1 / s^3 := by
  simp only [base,quadraticModel,D,param,project,normEu]
  field_simp [hs.ne']
  <;> constructor <;> intro h <;> linarith

theorem radialAt (hs : 0 < s) (v : Space k q) (hz : -3 < v.2.2/s) :
    base v - s^2*v.2.2 = s^3*t ↔
    radial (param s (project s v) t) (v.2.2/s) = ‖(project s v).1‖^2/s^3 := by
  have pos : 0 < v.2.2/s+4 := by linarith
  rw [equationAt hs,radial,(radial_eq hs v).2,← pow_mul]
  exact (mul_right_inj' (by positivity : (v.2.2/s+4)^10 ≠ 0)).symm

theorem position (hs : 0 < s) (m : (p,t) ∈ window s k q) :
    (point s p t).2.2/s ∈ Ioo (-3:ℝ) 3 ∧
    base (point s p t) - s^2*(point s p t).2.2 = s^3*t := by
  have rt : (point s p t).2.2/s = ratioAt s p t := mul_div_cancel_left₀ _ hs.ne'
  have h := spec (good hs m)
  have a : (point s p t).2.2/s ∈ Ioo (-3:ℝ) 3 := rt.symm ▸ h.1
  refine ⟨a,(radialAt hs _ a.1).mpr ?_⟩
  rw [projectPoint hs m,rt]
  exact h.2

theorem pointProject (hs : 0 < s) {v : Space k q}
    (hv : base v - s^2*v.2.2 = s^3*t) (h : -3 < v.2.2/s)
    (m : (project s v,t) ∈ window s k q) : point s (project s v) t = v := by
  obtain ⟨hr,er⟩ := spec (good hs m)
  have e : ratioAt s (project s v) t = v.2.2/s :=
    unique (good hs m) hr.1 h er ((radialAt hs _ h).mp hv)
  have ne : (v.2.2/s+4)^5 ≠ 0 := pow_ne_zero _ (by linarith)
  unfold point
  simp only [e]
  simp only [project,inv_smul_smul₀ ne,ContinuousLinearEquiv.symm_apply_apply,
    show s * (v.2.2 / s) = v.2.2 by field_simp,Prod.mk.eta]

theorem bounds (hs : 0 < s) (sm : s < 1/10) {v : Space k q}
    (e : base v - s^2*v.2.2 = s^3*t) (ht : t ∈ Icc (-3/2:ℝ) (1/200))
    (z : v.2.2/s ∈ Icc (-3:ℝ) 3) (n : ‖(project s v).2‖^2 / s^3 ≤ 1) :
    ‖v‖ ≤ 3*s := by
  have b : squareSum v.1 / s^3 ≤ 15 := by
    rw [← (equationAt hs v).mp e]
    unfold D param
    linarith [z.1,ht.1,(Odd.strictMono_pow (by decide : Odd 3)).monotone z.2]
  have bound {i} (x : ModelData.Euclidean i) (h : squareSum x / s^3 ≤ 15) : ‖x‖ ≤ 3*s := by
    have g := (div_le_iff₀ (by positivity : 0 < s^3)).mp h
    rw [← normEu] at g
    have a : ‖eu i x‖ ≤ 3*s := by nlinarith [mul_lt_mul_of_pos_right sm (sq_pos_of_pos hs)]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3*s)).mpr
      fun j => ((eu i x).norm_apply_le j).trans a
  simp only [project,normEu] at n
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (bound v.1 b) (max_le (bound v.2.1 (by linarith))
    (abs_le.mpr (by constructor <;> linarith [(le_div_iff₀ hs).mp z.1,(div_le_iff₀ hs).mp z.2])))

theorem pointBound (hs : 0 < s) (sm : s < 1/10) (m : (p,t) ∈ window s k q) :
    ‖point s p t‖ ≤ 3*s := by
  obtain ⟨a,b⟩ := position hs m
  apply bounds hs sm b (Ioo_subset_Icc_self m.2) (Ioo_subset_Icc_self a)
  rw [projectPoint hs m]
  exact m.1.1.le

def edge (s : ℝ) (p : V k × V q) : Prop :=
  ‖p.2‖^2 / s^3 ≤ 99/100 ∧ ‖p.1‖^2 / s^3 ≤ 6^10 ∧
  (‖p.2‖^2 / s^3 = 99/100 ∨ ‖p.1‖^2 / s^3 = 6^10)

theorem edge_band (hp : edge s p) : band s p := by
  obtain ⟨a,b,c⟩ := hp
  exact ⟨by linarith,by linarith,c.imp (fun h => by linarith) (fun h => by linarith)⟩

theorem strictZ (hs : 0 < s) {v : Space k q}
    (e : base v - s^2*v.2.2 = s^3*t) (ht : t ∈ Icc (-4/3:ℝ) 0)
    (z : v.2.2/s ∈ Icc (-3:ℝ) 3) (n : ‖(project s v).2‖^2 / s^3 ≤ 99/100)
    (r : ‖(project s v).1‖^2 / s^3 ≤ 6^10) :
    v.2.2/s ∈ Ioo (-3:ℝ) 3 := by
  have h := (equationAt hs v).mp e
  have b : 0 ≤ squareSum v.1 / s^3 := by rw [← normEu]; positivity
  have l : -3 < v.2.2/s := by
    refine z.1.lt_of_ne fun eq => ?_
    rw [← eq] at h
    unfold D param at h
    linarith [ht.1]
  refine ⟨l,z.2.lt_of_ne fun eq => ?_⟩
  have a := (radialAt hs v l).mp e
  rw [eq] at a
  unfold radial D param at a
  linarith [ht.2,show 0 ≤ ‖(project s v).2‖^2 / s^3 by positivity]

universe u
variable {d : ℕ} {C : Region.{u} d} {H J : Height C}
  {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

def time (a : ℝ) := (a-A.center)/(A.scale*A.root^3)

theorem time_mem {a : ℝ} (ha : a ∈ Icc (cut A) A.center) : time A a ∈ Icc (-4/3:ℝ) 0 := by
  have p := A.pos
  have r := A.positive
  have l := ha.1
  rw [cut,A.lowValue,A.widthSq] at l
  unfold time
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.2) (by positivity)⟩

theorem value {v : Space k (d+1-k-1)} (h : ‖v‖ < A.radius) {a : ℝ} :
    J.h (A.e.symm v) = a ↔ base v - A.root^2*v.2.2 = A.root^3*time A a := by
  rw [A.form v h,time]
  have p := A.pos
  have r := A.positive
  field_simp
  constructor <;> intro he <;> linarith

def path (p : V k × V (d+1-k-1)) (a : ℝ) := A.e.symm (point A.root p (time A a))

theorem path_spec {p : V k × V (d+1-k-1)} {a : ℝ}
    (m : (p,time A a) ∈ window A.root k (d+1-k-1)) :
    path A p a ∈ A.e.source ∧ J.h (path A p a) = a ∧
    A.e (path A p a) = point A.root p (time A a) ∧ project A.root (A.e (path A p a)) = p := by
  have h := (pointBound A.positive A.small m).trans_lt (show 3*A.root < A.radius by
    linarith [A.room,A.positive])
  have b := A.ball _ h
  have e : A.e (path A p a) = _ := A.e.right_inv b
  exact ⟨A.e.map_target b,(value A h).mpr (position A.positive m).2,e,
    by rw [e]; exact projectPoint A.positive m⟩

def inside (s : ℝ) (k q : ℕ) : Set (Space k q) :=
  {v | ‖v‖ < 4*s ∧ v.2.2/s ∈ Ioo (-3:ℝ) 3 ∧
    ‖(project s v).2‖^2 / s^3 < 99/100 ∧ ‖(project s v).1‖^2 / s^3 < 6^10}

def region := A.e.source ∩ A.e ⁻¹' inside A.root k (d+1-k-1)

theorem open_region : IsOpen (region A) := by
  apply A.e.continuousOn.isOpen_inter_preimage A.e.open_source
  have c := (smoothProject (k := k) (q := d+1-k-1) A.root).continuous
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_Ioo.preimage (continuous_snd.snd.div_const _)).inter
    ((isOpen_lt ((c.snd.norm.pow 2).div_const _) continuous_const).inter
    (isOpen_lt ((c.fst.norm.pow 2).div_const _) continuous_const)))

theorem low : region A ∩ level J.h (cut A) ⊆ range (Subtype.val ∘ chart A) := by
  rintro x ⟨⟨src,b,z,y,w⟩,hx⟩
  have h : project A.root (A.e x) ∈ domain k (d+1-k-1) A.root :=
    ⟨by linarith,by linarith⟩
  exact ⟨⟨_,h⟩,congrArg Subtype.val (readBack A ⟨x,hx⟩ src (b.trans A.room) z.1 h)⟩

theorem outside {p : V k × V (d+1-k-1)} (hp : edge A.root p)
    {a : ℝ} (ha : a ∈ Icc (cut A) A.center) : path A p a ∉ region A := by
  have h := time_mem A ha
  have m : (p,time A a) ∈ window A.root k (d+1-k-1) :=
    ⟨edge_band hp,by constructor <;> linarith [h.1,h.2]⟩
  rintro ⟨_,_,_,y,w⟩
  rw [(path_spec A m).2.2.2] at y w
  exact hp.2.2.elim y.ne w.ne

theorem closed_region {x : C.W.X} (hx : x ∈ closure (region A)) :
    x ∈ A.e.source ∧ ‖A.e x‖ ≤ 4*A.root ∧ (A.e x).2.2/A.root ∈ Icc (-3:ℝ) 3 ∧
    ‖(project A.root (A.e x)).2‖^2/A.root^3 ≤ 99/100 ∧
    ‖(project A.root (A.e x)).1‖^2/A.root^3 ≤ 6^10 := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let S := {v : Space k (d+1-k-1) | ‖v‖ ≤ 4*A.root ∧ v.2.2/A.root ∈ Icc (-3:ℝ) 3 ∧
    ‖(project A.root v).2‖^2/A.root^3 ≤ 99/100 ∧ ‖(project A.root v).1‖^2/A.root^3 ≤ 6^10}
  have cl : IsClosed S := by
    have c := (smoothProject (k := k) (q := d+1-k-1) A.root).continuous
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_Icc.preimage (continuous_snd.snd.div_const _)).inter
      ((isClosed_le ((c.snd.norm.pow 2).div_const _) continuous_const).inter
      (isClosed_le ((c.fst.norm.pow 2).div_const _) continuous_const)))
  have cp : IsCompact S := (isCompact_closedBall 0 (4*A.root)).of_isClosed_subset cl
    (fun v h => by rw [Metric.mem_closedBall,dist_zero_right]; exact h.1)
  have sub : S ⊆ A.e.target := fun v h => A.ball _ (h.1.trans_lt A.room)
  have incl : region A ⊆ A.e.symm '' S := by
    rintro y ⟨s,b,z,n,r⟩
    exact ⟨A.e y,⟨b.le,Ioo_subset_Icc_self z,n.le,r.le⟩,A.e.left_inv s⟩
  obtain ⟨v,hv,rfl⟩ := closure_minimal incl
    (cp.image_of_continuousOn (A.e.symm.continuousOn.mono sub)).isClosed hx
  rw [A.e.right_inv (sub hv)]
  exact ⟨A.e.map_target (sub hv),hv⟩

theorem frontier_path {x : C.W.X} (hx : x ∈ frontier (region A))
    (ha : J.h x ∈ Icc (cut A) A.center) :
    ∃ p, edge A.root p ∧ path A p (J.h x) = x := by
  obtain ⟨src,b,z,n,r⟩ := closed_region A hx.1
  have e := (value A (b.trans_lt A.room)).mp (show J.h (A.e.symm (A.e x)) = J.h x by
    rw [A.e.left_inv src])
  have h := time_mem A ha
  have a := strictZ A.positive e h z n r
  have y := bounds A.positive A.small e (by constructor <;> linarith [h.1,h.2]) z
    (by linarith)
  have m : edge A.root (project A.root (A.e x)) := by
    refine ⟨n,r,?_⟩
    by_contra! bad
    apply hx.2
    rw [(open_region A).interior_eq]
    exact ⟨src,by linarith [A.positive],a,n.lt_of_ne bad.1,r.lt_of_ne bad.2⟩
  refine ⟨_,m,?_⟩
  unfold path
  rw [pointProject A.positive e a.1 ⟨edge_band m,by constructor <;> linarith [h.1,h.2]⟩,
    A.e.left_inv src]

theorem normalBound (hs : 0 < s) (ht : -s < t) (h : normal s t ^ 2 ≤ 5/6 * s^3) :
    |t| ≤ 2*s := by
  obtain ⟨f,src,ef,_⟩ := normalChart hs
  obtain ⟨u,l,b,e⟩ := normalRange hs h
  have eq : u = t := f.injOn (by rw [src]; exact l) (by rw [src]; exact ht) (by rwa [ef])
  rwa [← eq]

theorem small_inside (hs : 0 < s) (sm : s < 1/10) {v : Space k q}
    (hx : squareSum v.1 ≤ 5/6*s^3) (hy : squareSum v.2.1 ≤ 5/6*s^3)
    (ht : |v.2.2| ≤ 2*s) : v ∈ inside s k q := by
  have z : v.2.2/s ∈ Icc (-2:ℝ) 2 :=
    ⟨(le_div_iff₀ hs).mpr (by linarith [(abs_le.mp ht).1]),(div_le_iff₀ hs).mpr (le_trans (le_abs_self _) ht)
      ⟩
  have g : 0 < s^3 := by positivity
  refine ⟨?_,⟨by linarith [z.1],by linarith [z.2]⟩,?_,?_⟩
  · simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    exact ⟨(supBound hs sm hx).trans_lt (by linarith),
      (supBound hs sm hy).trans_lt (by linarith),by linarith⟩
  · simp only [project,normEu]
    exact (div_lt_iff₀ g).mpr (by linarith)
  rw [(radial_eq hs v).2,← pow_mul]
  have a := (div_le_iff₀ g).mpr hx
  have b := pow_le_pow_left₀ (show 0 ≤ v.2.2/s+4 by linarith [z.1])
    (show v.2.2/s+4 ≤ 6 by linarith [z.2]) 10
  exact (mul_le_mul b a (by rw [← normEu]; positivity) (by norm_num)).trans_lt (by norm_num)

open QuadraticData

theorem lower_inside {x : C.W.X} (src : x ∈ A.e.source) (ht : -A.root < (A.e x).2.2)
    {z : Plane k (d+1-k-1+1)} {b : ℝ} (hb : b ≤ 1/16) (hz : z ∈ block _ _ b)
    (e : lower k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
      ((A.e x).1,(A.e x).2.1,normal A.root (A.e x).2.2) = A.width • z) :
    x ∈ region A := by
  have a : (eu k (A.e x).1,Coordinates.join _ ((A.e x).2.1,normal A.root (A.e x).2.2)) =
      (-normal A.root 0) • z := by
    apply smul_right_injective _ (Real.sqrt_pos.mpr A.pos).ne'
    dsimp only
    rw [smul_smul]
    exact e
  obtain ⟨u,v⟩ := radii hb hz
  have h := scaledBound A.positive u
  have g := scaledBound A.positive v
  rw [← (show eu k (A.e x).1 = (-normal A.root 0) • z.1 from congrArg Prod.fst a),normEu] at h
  rw [← (show Coordinates.join _ ((A.e x).2.1,normal A.root (A.e x).2.2) = (-normal A.root 0) • z.2
    from congrArg Prod.snd a),normJoin] at g
  exact ⟨src,small_inside A.positive A.small h (by linarith [sq_nonneg (normal A.root (A.e x).2.2)])
    (normalBound A.positive ht (by linarith [show 0 ≤ squareSum (A.e x).2.1 by rw [← normEu]; positivity]))⟩

theorem upper_inside {x : C.W.X} (src : x ∈ A.e.source) (ht : (A.e x).2.2 < A.root)
    {z : Plane (k+1) (d+1-k-1)} {b : ℝ} (hb : b ≤ 1/16) (hz : z ∈ block _ _ b)
    (e : upper k (d+1-k-1) (Real.sqrt_pos.mpr A.pos)
      ((A.e x).1,(A.e x).2.1,normal A.root (-(A.e x).2.2)) = A.width • z) :
    x ∈ region A := by
  have a : (Coordinates.join _ ((A.e x).1,normal A.root (-(A.e x).2.2)),eu _ (A.e x).2.1) =
      (-normal A.root 0) • z := by
    apply smul_right_injective _ (Real.sqrt_pos.mpr A.pos).ne'
    dsimp only
    rw [smul_smul]
    exact e
  obtain ⟨u,v⟩ := radii hb hz
  have h := scaledBound A.positive u
  have g := scaledBound A.positive v
  rw [← (show eu _ (A.e x).2.1 = (-normal A.root 0) • z.2 from congrArg Prod.snd a),normEu] at g
  rw [← (show Coordinates.join _ ((A.e x).1,normal A.root (-(A.e x).2.2)) = (-normal A.root 0) • z.1
    from congrArg Prod.fst a),normJoin] at h
  refine ⟨src,small_inside A.positive A.small (by linarith [sq_nonneg (normal A.root (-(A.e x).2.2))]) g ?_⟩
  rw [← abs_neg]
  exact normalBound A.positive (neg_lt_neg ht) (by linarith [show 0 ≤ squareSum (A.e x).1 by rw [← normEu]; positivity])

end Shell
end IndexGeometry.TOP08.TestMarkedBirth.Cubic
noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
open scoped ContDiff

namespace Shell
open Spanning Coordinates QuadraticData Surgery.CrossingProof
universe u
variable {d k : ℕ} {C : Region.{u} d} {H J : Height C}
  {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

def tracks {a b : ℝ} {i j : ℕ} (P : Piece J a b i j) : Prop :=
  ∀ p, edge A.root p → ∃ x : Exchange.Base P, ∀ t : Icc a b,
    P.outer (x,t) = path A p t.val

theorem link (dim : k+(d+1-k-1) = d) {b : ℝ}
    (P : Piece J (cut A) A.center k (d+1-k-1+1))
    (Q : Piece J A.center b (k+1) (d+1-k-1))
    (tr : tracks A P) (left : range P.foot ⊆ region A) (right : range Q.foot ⊆ region A) :
    LocalLink P Q := by
  obtain ⟨χ,op,ran⟩ := Framing.wholeChart A dim
  apply linkOfBarrier P Q (region A) χ op _ left right (open_region A)
  · intro x t hit
    obtain ⟨p,hp,e⟩ := frontier_path A hit (by rw [P.height]; exact t.property)
    rw [P.height] at e
    obtain ⟨y,hy⟩ := tr p hp
    have eq := congrArg Prod.fst (P.exterior.1.injective ((hy t).trans e))
    change y = x at eq
    subst x
    change P.outer (y,Exchange.last P) ∉ region A
    rw [hy]
    exact outside A hp (Exchange.last P).property
  rw [range_comp,ran,← range_comp]
  exact low A

/-- The exterior construction required on just the lower block. -/
def lowerCylinder : Prop :=
  ∀ {d k : ℕ} {C : Region.{u} d} {H J : Height C} {U : Set C.W.X} {lo hi : C.W.X}
    (A : Patch H J k U lo hi) {a b : ℝ},
    k < d+1 → 0 ≤ a → b ≤ 1 → a < cut A → A.center < b →
    HasIndex C.W.smooth J.h lo k →
    (∀ y ∈ slab J.h a b, IsCritical C.W.smooth J.h y → y = lo) →
    ∀ M : HandleBlock.LocalModel C.W.smooth J.h lo k (d+1-k-1+1),
    (∀ z ∈ block k (d+1-k-1+1) (1/16), A.width • z ∈ M.e.target) →
    (∀ z ∈ block k (d+1-k-1+1) (1/16), M.e.symm (A.width • z) ∈ region A) →
    ∃ P : Piece J (cut A) A.center k (d+1-k-1+1),
      tracks A P ∧
      (∀ w, P.foot w = M.e.symm (A.width • QuadraticData.bottom (1/16) w)) ∧
      (∀ w, P.free w = M.e.symm (A.width • (QuadraticData.bottom P.size w).swap)) ∧
      P.size = 1/16

theorem ofLowerCylinder (cyl : lowerCylinder.{u}) : BirthBall.linkedType.{u} := by
  apply ofGeometry
  intro d i r C H a b _ _ kd dim ha hb _ D
  have hd : i+1 < d+1 := by omega
  have eq : r = d+1-(i+1)-1 := by omega
  subst r
  obtain ⟨M,N,em,sm,en,sn,fm,fn,cross⟩ := D.patch.matchedBlocks
  obtain ⟨al,el,eu,ub⟩ := D.gaps
  have pos := sq_pos_of_pos D.patch.widthPos
  obtain ⟨v,cv,vh⟩ := exists_between (show D.patch.center < D.J.h D.hi by linarith)
  obtain ⟨w,lw,wc⟩ := exists_between (show D.J.h D.lo < D.patch.center by linarith)
  have small : 0 < (1/16:ℝ) := by norm_num
  have incl (z) (hz : z ∈ block _ _ (1/16)) :
      M.e.symm (D.patch.width • z) ∈ region D.patch := by
    have m := fm le_rfl z hz
    obtain ⟨src,_,t⟩ := (sm _).mp (M.e.map_target m)
    exact lower_inside D.patch src t le_rfl hz (by rw [← em,M.e.right_inv m])
  obtain ⟨P,tr,fp,gp,ep⟩ := cyl D.patch hd ha ((vh.trans D.last).le.trans hb) al cv
    D.low (fun y hy cy => (D.only y ⟨hy.1,hy.2.trans (vh.trans D.last).le⟩ cy).resolve_right
      (by rintro rfl; exact vh.not_ge hy.2)) M (fm le_rfl) incl
  obtain ⟨Q,_,_,fq,_⟩ := centeredPiece (ha.trans (D.first.trans lw).le) hb
    D.high (by omega : i+1+1 + (d+1-(i+1)-1) = d+1) N D.patch.widthPos small wc ub eu rfl
    (fun y hy cy => (D.only y ⟨(D.first.trans lw).le.trans hy.1,hy.2⟩ cy).resolve_left
      (by rintro rfl; exact lw.not_ge hy.1)) (fn le_rfl)
  have right (z) : Q.foot z ∈ N.e.source ∧
      N.e (Q.foot z) = D.patch.width • QuadraticData.bottom (1/16) z := by
    rw [fq]
    have h := fn le_rfl _ (Quadratic.low small z).property
    exact ⟨N.e.map_target h,N.e.right_inv h⟩
  refine ⟨P,Q,cross P Q ?_ ?_,link D.patch (by omega) P Q tr ?_ ?_,
    Framing.framed D.patch small ?_ P.left.2.1⟩
  · intro z
    rw [gp,ep]
    have h := fm le_rfl _ (Quadratic.high small z).property
    exact ⟨M.e.map_target h,M.e.right_inv h⟩
  · intro z
    obtain ⟨h,e⟩ := right (z,Crossing.disk 0)
    exact ⟨h,by simpa [QuadraticData.bottom,disk_zero] using e⟩
  · rintro _ ⟨z,rfl⟩
    rw [fp]
    exact incl _ (Quadratic.low small z).property
  · rintro _ ⟨z,rfl⟩
    obtain ⟨h,e⟩ := right z
    obtain ⟨src,_,t⟩ := (sn _).mp h
    exact upper_inside D.patch src t le_rfl (Quadratic.low small z).property ((en _).symm.trans e)
  · intro z
    rw [fp]
    have m := fm le_rfl _ (Quadratic.low small z).property
    obtain ⟨s,b,t⟩ := (sm _).mp (M.e.map_target m)
    exact ⟨s,b,t,(em _).symm.trans (M.e.right_inv m)⟩

end Shell
end IndexGeometry.TOP08.TestMarkedBirth.Cubic
noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic.Shell
open JointTopology HandleData MorseData SideMorse Set Filter Topology TestSphere SmoothManifolds
open Spanning SideMorse.Trace SideMorse.Transport SmoothHandle.Gluing HandleBlock
open scoped ContDiff
universe u
variable {d k : ℕ} {C : Region.{u} d} {H J : Height C}
  {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

def tube := (A.e.source ∩ A.e ⁻¹' {v | ‖v‖ < A.radius ∧ -3 < v.2.2/A.root}) ∩
  {x | (project A.root (A.e x), time A (J.h x)) ∈ window A.root k (d+1-k-1)}

theorem openTube : IsOpen (tube A) := by
  let T := {v : Birth.Space k (d+1-k-1) | ‖v‖ < A.radius ∧ -3 < v.2.2/A.root}
  have o : IsOpen T := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_snd.snd.div_const _))
  have a := A.e.continuousOn.isOpen_inter_preimage A.e.open_source o
  have c := (smoothProject (k := k) (q := d+1-k-1) A.root).continuous.comp_continuousOn
    (A.e.continuousOn.mono (inter_subset_left (t := A.e ⁻¹' T)))
  have b : Continuous (fun x => time A (J.h x)) := by
    have c : Continuous J.h := continuous_iff_continuousAt.mpr fun x =>
      (continuous_apply (0 : Fin 1)).continuousAt.comp (J.morse.1 x).1
    exact (c.sub continuous_const).div_const _
  exact (c.prodMk b.continuousOn).isOpen_inter_preimage a isOpen_window

def move (x : C.W.X) (t : ℝ) := path A (project A.root (A.e x)) (J.h x+t)

theorem move_zero {x} (h : x ∈ tube A) : move A x 0 = x := by
  obtain ⟨⟨src,b,l⟩,m⟩ := h
  have e := (value A b).mp (show J.h (A.e.symm (A.e x)) = J.h x by rw [A.e.left_inv src])
  unfold move path
  rw [add_zero,pointProject A.positive e l m,A.e.left_inv src]

theorem path_tube {p : V k × V (d+1-k-1)} {a : ℝ}
    (m : (p,time A a) ∈ window A.root k (d+1-k-1)) :
    path A p a ∈ tube A ∧ ∀ t, move A (path A p a) t = path A p (a+t) := by
  obtain ⟨src,h,e,pr⟩ := path_spec A m
  refine ⟨⟨⟨src,?_⟩,?_⟩,fun t => ?_⟩
  · rw [mem_preimage,e]
    exact ⟨(pointBound A.positive A.small m).trans_lt (by linarith [A.positive,A.room]),
      (position A.positive m).1.1⟩
  · simp only [mem_setOf_eq,pr,h]; exact m
  unfold move
  rw [pr,h]

theorem move_plot {n} {S : Set (ModelData.Euclidean n)} {g : S → C.W.X} {t : S → ℝ} {x : S}
    (hg : charts C.W.smooth S g x) (ht : ambient id S t x)
    (hx : g x ∈ tube A) (hz : t x = 0) :
    charts C.W.smooth S (fun y => move A (g y) (t y)) x := by
  obtain ⟨c,hc,j,sj,ij,eq⟩ := A.box
  have co := eq _ hx.1.1
  have ng := hg.1.eventually (A.e.open_source.eventually_mem hx.1.1)
  have he : ambient A.e S g x := by
    apply transfer (hg.2 c hc co.1) j.open_source co.2.2.1 sj
    filter_upwards [ng] with y hy
    exact (eq _ hy).2.2.2.symm
  let f := fun y => (project A.root (A.e (g y)),time A (J.h (g y)+t y))
  have hp : ambient id S (fun y => project A.root (A.e (g y))) x :=
    transfer he isOpen_univ (mem_univ _) (smoothProject A.root).contDiffOn EventuallyEq.rfl
  have ha : ambient id S (fun y => time A (J.h (g y)+t y)) x := by
    have hv : ambient id S (fun y => (J.h (g y),t y)) x :=
      by
        obtain ⟨U,u,xu,F,sF,eF⟩ := RegularSlab.scalarPlot J.morse.1 hg
        obtain ⟨V,v,xv,G,sG,eG⟩ := ht
        refine ⟨_,u.inter v,⟨xu,xv⟩,_,(sF.mono inter_subset_left).prodMk (sG.mono inter_subset_right),?_⟩
        filter_upwards [eF,eG] with y ey gy
        exact Prod.ext ey gy
    have cs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => time A (p.1+p.2)) := by unfold time; fun_prop
    exact transfer hv isOpen_univ (mem_univ _) cs.contDiffOn EventuallyEq.rfl
  have hf : ambient id S f x := (Quadratic.ambientPair _).mpr ⟨hp,ha⟩
  have m : f x ∈ window A.root k (d+1-k-1) := by
    unfold f; rw [hz,add_zero]; exact hx.2
  let b := fun y => point A.root (f y).1 (f y).2
  let out := fun y => move A (g y) (t y)
  have hb : ambient id S b x := transfer hf isOpen_window m (smoothPoint A.positive) EventuallyEq.rfl
  have tgt : b x ∈ A.e.target := A.ball _ ((pointBound A.positive A.small m).trans_lt
    (by linarith [A.room,A.positive]))
  have cb : ContinuousAt b x := ambientContinuous hb
  have ct : ContinuousAt out x := (A.e.symm.continuousAt tgt).comp cb
  have src : out x ∈ A.e.source := A.e.map_target tgt
  have hb' : ambient A.e S out x := by
    apply transfer hb isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    filter_upwards [cb.eventually (A.e.open_target.eventually_mem tgt)] with y hy
    exact (A.e.right_inv hy).symm
  have hcg : ambient (fun w => (c w).val) S out x := by
    apply transfer hb' j.open_target (show A.e (out x) ∈ j.target by
      rw [(eq _ src).2.2.2]; exact j.map_source (eq _ src).2.2.1) ij
    filter_upwards [ct.eventually (A.e.open_source.eventually_mem src)] with y hy
    exact (congrArg j.symm (eq _ hy).2.2.2).trans (j.left_inv (eq _ hy).2.2.1)
  refine ⟨ct,fun i hi mi => ?_⟩
  obtain ⟨V,hV,hxV,G,hG,eG⟩ := chartContDiffAt_of_compatible
    (C.W.smooth.smoothStructure.property.1.2 c hc i hi) (eq _ src).1 mi
  exact transfer hcg hV hxV hG (eG.comp_tendsto ct)

end IndexGeometry.TOP08.TestMarkedBirth.Cubic.Shell

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth.Cubic.Shell
open JointTopology HandleData MorseData SideMorse Set Filter Topology SmoothManifolds
open Spanning QuadraticData

universe u
variable {d k : ℕ} {C : Region.{u} d} {H J : Height C}
  {U : Set C.W.X} {lo hi : C.W.X} (A : Patch H J k U lo hi)

theorem compact_edge {q : ℕ} {s : ℝ} (hs : 0 < s) :
    IsCompact {p : V k × V q | edge s p} := by
  have cl : IsClosed {p : V k × V q | edge s p} := by
    have a : Continuous (fun p : V k × V q => ‖p.2‖^2 / s^3) := by fun_prop
    have b : Continuous (fun p : V k × V q => ‖p.1‖^2 / s^3) := by fun_prop
    exact (isClosed_le a continuous_const).inter ((isClosed_le b continuous_const).inter
      ((isClosed_eq a continuous_const).union (isClosed_eq b continuous_const)))
  apply (isCompact_closedBall 0 (Real.sqrt (6^10*s^3))).of_isClosed_subset cl
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  have h : 0 < s^3 := by positivity
  exact max_le (Real.le_sqrt_of_sq_le ((div_le_iff₀ h).mp hp.2.1))
    (Real.le_sqrt_of_sq_le ((div_le_iff₀ h).mp (hp.1.trans (by norm_num))))

theorem edge_window {p : V k × V (d+1-k-1)} (hp : edge A.root p)
    {v : ℝ} (hv : v ∈ Icc (cut A) A.center) :
    (p,time A v) ∈ window A.root k (d+1-k-1) := by
  have h := time_mem A hv
  exact ⟨edge_band hp,by constructor <;> linarith [h.1,h.2]⟩

/-- Lift the projected coordinates and the actual height jointly. This also
gives continuity at times slightly beyond each end of the closed slab. -/
theorem path_continuousAt {z : (V k × V (d+1-k-1)) × ℝ}
    (m : (z.1,time A z.2) ∈ window A.root k (d+1-k-1)) :
    ContinuousAt (fun y => path A y.1 y.2) z := by
  have c : Continuous (time A) := by unfold time; fun_prop
  have h := (smoothPoint A.positive).continuousOn.continuousAt (isOpen_window.mem_nhds m)
  have b := (pointBound A.positive A.small m).trans_lt (show 3*A.root < A.radius by
    linarith [A.room,A.positive])
  let r := fun y : (V k × V (d+1-k-1)) × ℝ => (y.1,time A y.2)
  have cr : Continuous r := continuous_fst.prodMk (c.comp continuous_snd)
  exact (A.e.symm.continuousAt (A.ball _ b)).comp
    (f := fun y => point A.root (r y).1 (r y).2) (h.comp (f := r) cr.continuousAt)

def paths : Set (ℝ → C.W.X) :=
  {f | ∃ p, edge A.root p ∧ path A p = f}

theorem compact_paths :
    IsCompact {x | ∃ f ∈ paths A, ∃ v ∈ Icc (cut A) A.center, f v = x} := by
  let E := {p : V k × V (d+1-k-1) | edge A.root p}
  let b := fun z : (V k × V (d+1-k-1)) × ℝ => path A z.1 z.2
  have eq : {x | ∃ f ∈ paths A, ∃ v ∈ Icc (cut A) A.center, f v = x} =
      b '' (E ×ˢ Icc (cut A) A.center) := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,v,hv,e⟩
      exact ⟨(p,v),⟨hp,hv⟩,e⟩
    · rintro ⟨⟨p,v⟩,⟨hp,hv⟩,e⟩
      exact ⟨_,⟨p,hp,rfl⟩,v,hv,e⟩
  rw [eq]
  apply ((compact_edge A.positive).prod isCompact_Icc).image_of_continuousOn
  exact fun z h => (path_continuousAt A (z := z) (edge_window A h.1 h.2)).continuousWithinAt

theorem path_motion (f) (hf : f ∈ paths A) (v) (hv : v ∈ Icc (cut A) A.center) :
    ∀ᶠ w in 𝓝 v, ContinuousAt f w ∧ f w ∈ tube A ∧ J.h (f w) = w ∧
      ∀ e, move A (f w) e = f (w+e) := by
  obtain ⟨p,hp,rfl⟩ := hf
  have c : Continuous (fun w => (p,time A w)) := by unfold time; fun_prop
  filter_upwards [c.continuousAt.eventually (isOpen_window.eventually_mem
    (edge_window A hp hv))] with w m
  obtain ⟨mem,eq⟩ := path_tube A m
  exact ⟨(path_continuousAt A (z := (p,w)) m).comp
    (continuous_const.prodMk continuous_id).continuousAt,mem,(path_spec A m).2.1,eq⟩

/-- Prescribe all frontier lifts in the exterior of the lower quadratic
block. The buffers can be chosen strictly inside the original slab. -/
theorem makeLowerCylinder : lowerCylinder.{u} := by
  intro d k C H J U lo hi A a b hd ha hb al ub idx only M fit inside
  have high : J.h lo + A.width^2 = A.center := by rw [A.lowValue,A.widthSq]; ring
  obtain ⟨l,al',ll⟩ := exists_between al
  obtain ⟨r,ur,rb⟩ := exists_between ub
  have dim : k + (d+1-k-1+1) = d+1 := by omega
  have small : 0 < (1/16 : ℝ) := by norm_num
  have only' : ∀ y ∈ slab J.h l r, IsCritical C.W.smooth J.h y → y = lo :=
    fun y hy => only y (Icc_subset_Icc al'.le rb.le hy)
  let u := J.h lo + A.width^2
  have lu : cut A < u := by
    unfold cut u
    linarith [sq_pos_of_pos A.widthPos]
  have upper : u < r := high.trans_lt ur
  let T : Set C.W.X := {x | ∃ f ∈ paths A, ∃ v ∈ Icc (cut A) u, f v = x}
  let Y : Set C.W.X := {x | ∃ z ∈ block k (d+1-k-1+1) (1/16), M.e.symm (A.width • z) = x}
  have eq : Icc (cut A) u = Icc (cut A) A.center := by rw [show u = A.center from high]
  have dis : Disjoint T Y := by
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨p,hp,rfl⟩,v,hv,rfl⟩ ⟨z,hz,e⟩
    exact outside A hp (eq ▸ hv) (e ▸ inside z hz)
  have heights : ∀ f ∈ paths A, ∀ v ∈ Icc (cut A) u, J.h (f v) = v := by
    rintro _ ⟨p,hp,rfl⟩ v hv
    exact (path_spec A (edge_window A hp (eq ▸ hv))).2.1
  have cp : IsCompact T := by unfold T; rw [eq]; exact compact_paths A
  obtain ⟨m,hm⟩ := BirthPathFlow.exists_prescribed J lo dim idx M A.width (1/16) l r
    A.widthPos small (ha.trans_lt al') ll lu upper (rb.trans_le hb) only' fit
    (paths A) dis heights cp (tube A) (move A) (openTube A) (fun _ => move_zero A)
    (fun _ _ _ => move_plot A) (fun f hf v hv => path_motion A f hf v (eq ▸ hv))
  obtain ⟨P,size,_,foot,free,tr⟩ := BirthPathCylinder.tracked J lo dim idx M A.width (1/16) l r
    A.widthPos small (ha.trans_lt al') ll lu upper (rb.trans_le hb) only' fit
    (paths A) dis heights m hm
  rw [← high]
  exact ⟨P,fun p hp => tr _ ⟨p,hp,rfl⟩,foot,fun w => by rw [size]; exact free w,size⟩

end IndexGeometry.TOP08.TestMarkedBirth.Cubic.Shell

namespace IndexGeometry.TOP08.BirthBall
open TestMarkedBirth.Cubic.Shell
universe u

theorem linked : linkedType.{u} := ofLowerCylinder makeLowerCylinder

end IndexGeometry.TOP08.BirthBall

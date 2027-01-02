import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleStrips
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WhitneyDisk

noncomputable section
open scoped Topology Manifold ContDiff
open Set Filter Module IndexGeometry.GEO12
namespace IndexGeometry.TOP08.MiddleStrips
open Whitney Geometry IntersectionSpec JointTopology.Homotopy.HCover.Spec
set_option maxHeartbeats 800000

abbrev seg := Icc (-1:ℝ) 1
def axis (p : ℕ) (t : ℝ) : Strip p := (t,0)
theorem interval_unique : UniqueDiffOn ℝ seg := uniqueDiffOn_Icc (by norm_num)

def Scale (a : ℝ → ℝ) := ContDiff ℝ ∞ a ∧ ∀ x, a x ∈ Icc (0:ℝ) 1

theorem scale_mem {x s : ℝ} (hx : x ∈ seg) (hs : s ∈ Icc (0:ℝ) 1) : s • x ∈ seg := by
  change -1 ≤ s*x ∧ s*x ≤ 1
  constructor <;> nlinarith [hs.1,hs.2,hx.1,hx.2]

/-- Restrict Whitney's radial induction to the top edge of the lens. -/
theorem interval_induction (Q : (ℝ → ℝ) → Prop) (h0 : Q (fun _ => 0))
    (he : ∀ {a b}, EqOn a b seg → Q a → Q b)
    (step : ∀ y ∈ seg, ∃ V ∈ 𝓝 y, ∀ a b, Scale a → Scale b →
      (∀ x ∈ seg, (a =ᶠ[𝓝 x] b) ∨ (a x • x ∈ V ∧ b x • x ∈ V)) → Q a → Q b) :
    Q (fun _ => 1) := by
  let j : ℝ → Plane := fun t => (t,0)
  have hj : ∀ t ∈ seg, j t ∈ lens := by
    intro t ht
    exact ⟨show t^2 - 1 ≤ 0 by nlinarith [ht.1,ht.2], le_rfl⟩
  have pull : ∀ a, RadialTime a → Scale (a ∘ j) := by
    intro a ha
    exact ⟨ha.1.comp (by unfold j; fun_prop),fun t => ha.2 _⟩
  apply radial_induction (fun a => Q (a ∘ j)) h0
  · exact fun {_ _} hab => he (fun {x} hx => hab (hj x hx))
  intro z hz
  have h : z.1^2 - 1 ≤ z.2 := hz.1
  have h' : z.2 ≤ 0 := hz.2
  obtain ⟨V,hv,hs⟩ := step z.1 (by constructor <;> nlinarith)
  refine ⟨Prod.fst ⁻¹' V, continuous_fst.continuousAt hv, fun a b ha hb hab =>
    hs _ _ (pull a ha) (pull b hb) ?_⟩
  intro t ht
  exact (hab _ (hj t ht)).imp (fun e => e.comp_tendsto
    (show Continuous j by unfold j; fun_prop).continuousAt) (fun e => e)

/- The following argument adapts the transverse chart method of Whitney.DiskChart
to curves. A family need only have independent vertical derivatives modulo
the arc tangent until the longitudinal parameter has reached its final value. -/
variable {M : Manifold} {p : ℕ} {D : ℝ → M}
structure ArcChart (D : ℝ → M) (p : ℕ) where
  e : OpenPartialHomeomorph (Strip p) M
  forward : ContMDiffOn 𝓘(ℝ,Strip p) M.model ∞ e e.source
  backward : ContMDiffOn M.model 𝓘(ℝ,Strip p) ∞ e.symm e.target

namespace ArcChart
variable (C : ArcChart D p)
def adapted (y : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 y, axis p u ∈ C.e.source ∧ (u ∈ seg → C.e (axis p u) = D u)

theorem target {y : ℝ} (h : C.adapted y) (hy : y ∈ seg) : D y ∈ C.e.target := by
  rw [← h.self_of_nhds.2 hy]
  exact C.e.map_source h.self_of_nhds.1

def transverse (H : Strip p → M) (x : ℝ) : Prop :=
  ∀ w : Block p, ∀ v : ℝ,
    fderiv ℝ (C.e.symm ∘ H) (axis p x) (0,w) = axis p v → w = 0

theorem horizontal {y : ℝ} {f : Strip p → Strip p}
    (hy : y ∈ seg) (hd : DifferentiableAt ℝ f (axis p y))
    (he : ∀ᶠ u in 𝓝[seg] y, f (axis p u) = axis p u) (v : ℝ) :
    fderiv ℝ f (axis p y) (axis p v) = axis p v := by
  let c := ContinuousLinearMap.inl ℝ ℝ (Block p)
  have h : f ∘ c =ᶠ[𝓝[seg] y] c := he
  have eq := h.fderivWithin_eq (𝕜 := ℝ) (h.eq_of_nhdsWithin hy)
  change DifferentiableAt ℝ f (c y) at hd
  rw [fderivWithin_eq_fderiv (interval_unique y hy) (hd.comp y c.differentiableAt),
    fderivWithin_eq_fderiv (interval_unique y hy) c.differentiableAt,
    fderiv_comp y hd c.differentiableAt,c.fderiv] at eq
  exact DFunLike.congr_fun eq v

theorem transfer {H : Strip p → M} {x y : ℝ} (hy : y ∈ seg)
    (he : H (axis p x) = D y)
    (hs : ContMDiffAt 𝓘(ℝ,Strip p) M.model ∞ H (axis p x))
    (hc : C.adapted y) (ht : C.transverse H x) (B : ArcChart D p)
    (hb : B.adapted y) : B.transverse H x := by
  let g := C.e.symm ∘ B.e
  let f := B.e.symm ∘ H
  have hm : H (axis p x) ∈ B.e.target := he.symm ▸ B.target hb hy
  have hf : DifferentiableAt ℝ f (axis p x) :=
    (contMDiffAt_iff_contDiffAt.mp ((B.backward.contMDiffAt
      (B.e.open_target.mem_nhds hm)).comp _ hs)).differentiableAt (by simp)
  have hfy : f (axis p x) = axis p y := by
    unfold f
    rw [Function.comp_apply,he,← hb.self_of_nhds.2 hy,B.e.left_inv hb.self_of_nhds.1]
  have hg : DifferentiableAt ℝ g (axis p y) := by
    have hcy : B.e (axis p y) ∈ C.e.target := by
      rw [hb.self_of_nhds.2 hy]; exact C.target hc hy
    exact (contMDiffAt_iff_contDiffAt.mp ((C.backward.contMDiffAt
      (C.e.open_target.mem_nhds hcy)).comp _ (B.forward.contMDiffAt
        (B.e.open_source.mem_nhds hb.self_of_nhds.1)))).differentiableAt (by simp)
  have hge : ∀ᶠ u in 𝓝[seg] y, g (axis p u) = axis p u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc,mem_nhdsWithin_of_mem_nhds hb,
      self_mem_nhdsWithin] with u hu hv hl
    exact (congrArg C.e.symm ((hv.2 hl).trans (hu.2 hl).symm)).trans (C.e.left_inv hu.1)
  have hgf : C.e.symm ∘ H =ᶠ[𝓝 (axis p x)] g ∘ f := by
    filter_upwards [hs.continuousAt (B.e.open_target.mem_nhds hm)] with z hz
    exact congrArg C.e.symm (B.e.right_inv hz).symm
  intro w v hw
  apply ht w v
  rw [hgf.fderiv_eq, fderiv_comp _ (show DifferentiableAt ℝ g (f (axis p x)) by rw [hfy]; exact hg) hf,
    ContinuousLinearMap.comp_apply,hfy]
  change fderiv ℝ f _ _ = _ at hw
  rw [hw,horizontal hy hg hge]

def Family (D : ℝ → M) (p : ℕ) (a : ℝ → ℝ) : Prop :=
  ∃ H : Strip p → M, ∀ x ∈ seg,
    (∀ᶠ z in 𝓝 (axis p x), ContMDiffAt 𝓘(ℝ,Strip p) M.model ∞ H z) ∧
    H (axis p x) = D (a x • x) ∧
    ∃ B : ArcChart D p, B.adapted (a x • x) ∧ B.transverse H x

theorem vertical {f g : Strip p → Strip p} {x : ℝ}
    (hf : DifferentiableAt ℝ f (axis p x))
    (hg : DifferentiableAt ℝ g (axis p x))
    (k : Strip p) (he : ∀ᶠ z in 𝓝 (axis p x), z.1 = x → f z = g z + k)
    (w : Block p) :
    fderiv ℝ f (axis p x) (0,w) = fderiv ℝ g (axis p x) (0,w) := by
  let j : Block p → Strip p := fun v => (x,v)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ (Block p)) 0 :=
    (hasFDerivAt_const x (0 : Block p)).prodMk (hasFDerivAt_id _)
  have heq : f ∘ j =ᶠ[𝓝 0] fun v => g (j v) + k := by
    filter_upwards [hj.continuousAt.eventually he] with v hv
    exact hv rfl
  have hd := (hf.hasFDerivAt.comp 0 hj).unique
    (((hg.hasFDerivAt.comp 0 hj).add_const k).congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun hd w

theorem start (hc : C.adapted 0) : Family D p (fun _ => 0) := by
  let j := ContinuousLinearMap.inr ℝ ℝ (Block p) |>.comp
    (ContinuousLinearMap.snd ℝ ℝ (Block p))
  refine ⟨C.e ∘ j, fun x hx => ?_⟩
  have hj : j (axis p x) = axis p 0 := rfl
  have hm := j.continuous.continuousAt (x := axis p x)
    (C.e.open_source.mem_nhds (hj.symm ▸ hc.self_of_nhds.1))
  refine ⟨?_,?_,C,by simpa using hc,?_⟩
  · filter_upwards [hm] with z hz
    exact (C.forward.contMDiffAt (C.e.open_source.mem_nhds hz)).comp _
      (contMDiffAt_iff_contDiffAt.mpr j.contDiff.contDiffAt)
  · rw [Function.comp_apply,hj,zero_smul]
    exact hc.self_of_nhds.2 (by norm_num [seg])
  · have h : C.e.symm ∘ C.e ∘ j =ᶠ[𝓝 (axis p x)] j := by
      filter_upwards [hm] with z hz
      exact C.e.left_inv hz
    intro w v hw
    rw [h.fderiv_eq,j.fderiv] at hw
    exact congrArg Prod.snd hw

theorem advance (a b : ℝ → ℝ) (ha : Scale a) (hb : Scale b)
    (h : ∀ x ∈ seg, (a =ᶠ[𝓝 x] b) ∨ (C.adapted (a x • x) ∧ C.adapted (b x • x))) :
    Family D p a → Family D p b := by
  classical
  rintro ⟨H,hH⟩
  let δ : Strip p → Strip p := fun z => axis p (b z.1 • z.1 - a z.1 • z.1)
  have hd : ContDiff ℝ ∞ δ := by
    have ha' := ha.1
    have hb' := hb.1
    unfold δ axis
    fun_prop
  let f := C.e.symm ∘ H
  let G := fun z : Strip p => if a z.1 = b z.1 then H z else C.e (f z + δ z)
  refine ⟨G,fun x hx => ?_⟩
  obtain ⟨hs,he,B,hB,hT⟩ := hH x hx
  rcases h x hx with hab|⟨hc,hc'⟩
  · have hh : G =ᶠ[𝓝 (axis p x)] H := by
      filter_upwards [(continuous_fst.continuousAt (x := axis p x)).eventually hab] with z hz
      exact ite_eq_left hz
    rw [← hab.self_of_nhds]
    refine ⟨?_,hh.self_of_nhds.trans he,B,hB,?_⟩
    · filter_upwards [hs,hh.eventuallyEq_nhds] with z hz hz'
      exact hz.congr_of_eventuallyEq hz'
    · unfold transverse
      rw [(hh.fun_comp B.e.symm).fderiv_eq]
      exact hT
  have hlt := scale_mem hx (ha.2 x)
  have ht := B.transfer hlt he hs.self_of_nhds hB hT C hc
  have hm : H (axis p x) ∈ C.e.target := by rw [he]; exact C.target hc hlt
  have hn := hs.self_of_nhds.continuousAt (C.e.open_target.mem_nhds hm)
  have hf : ∀ᶠ z in 𝓝 (axis p x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [hs,hn] with z hz hz'
    exact contMDiffAt_iff_contDiffAt.mp
      ((C.backward.contMDiffAt (C.e.open_target.mem_nhds hz')).comp _ hz)
  have heq : G =ᶠ[𝓝 (axis p x)] C.e ∘ (f + δ) := by
    filter_upwards [hn] with z hz
    unfold G
    split
    · rename_i hab
      have hδ : δ z = 0 := by simp [δ,hab,axis]
      rw [Function.comp_apply,Pi.add_apply,hδ,add_zero]
      exact (C.e.right_inv hz).symm
    · rfl
  have hv : (f + δ) (axis p x) = axis p (b x • x) := by
    rw [Pi.add_apply,show f (axis p x) = axis p (a x • x) by
      unfold f
      rw [Function.comp_apply,he,← hc.self_of_nhds.2 hlt,C.e.left_inv hc.self_of_nhds.1]]
    simp [δ,axis]
  have hl : (f + δ) (axis p x) ∈ C.e.source := hv.symm ▸ hc'.self_of_nhds.1
  have hfd := hf.self_of_nhds.add (hd.contDiffAt (x := axis p x))
  have hu := hfd.continuousAt (C.e.open_source.mem_nhds hl)
  refine ⟨?_,?_,C,hc',?_⟩
  · filter_upwards [hf,hu,heq.eventuallyEq_nhds] with z hz hz' hz''
    exact ((C.forward.contMDiffAt (C.e.open_source.mem_nhds hz')).comp (f := f + δ) z
      (show ContMDiffAt 𝓘(ℝ,Strip p) 𝓘(ℝ,Strip p) ∞ (f + δ) z from contMDiffAt_iff_contDiffAt.mpr (hz.add hd.contDiffAt))).congr_of_eventuallyEq hz''
  · rw [heq.self_of_nhds,Function.comp_apply,hv]
    exact hc'.self_of_nhds.2 (scale_mem hx (hb.2 x))
  · have hinv : C.e.symm ∘ G =ᶠ[𝓝 (axis p x)] f + δ := by
      filter_upwards [hu,heq] with z hz hz'
      rw [Function.comp_apply,hz']
      exact C.e.left_inv hz
    intro w v hw
    rw [hinv.fderiv_eq,vertical (f := f + δ) (g := f) (hfd.differentiableAt (by simp))
      (hf.self_of_nhds.differentiableAt (by simp)) (δ (axis p x)) (by
        filter_upwards with z hz
        simp [δ,hz,axis])] at hw
    exact ht w v hw

theorem local_of_transverse {H : Strip p → M} {x : ℝ} (hx : x ∈ seg)
    (hs : ∀ᶠ z in 𝓝 (axis p x), ContMDiffAt 𝓘(ℝ,Strip p) M.model ∞ H z)
    (he : ∀ y ∈ seg, H (axis p y) = D y)
    (hc : C.adapted x) (ht : C.transverse H x) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Strip p) M.model ∞ H (axis p x) := by
  let f := C.e.symm ∘ H
  have hm : H (axis p x) ∈ C.e.target := by rw [he x hx]; exact C.target hc hx
  have hn := hs.self_of_nhds.continuousAt (C.e.open_target.mem_nhds hm)
  have hf : ∀ᶠ z in 𝓝 (axis p x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [hs,hn] with z hz hz'
    exact contMDiffAt_iff_contDiffAt.mp
      ((C.backward.contMDiffAt (C.e.open_target.mem_nhds hz')).comp _ hz)
  have hd := hf.self_of_nhds.differentiableAt (by simp)
  have hfix : ∀ᶠ u in 𝓝[seg] x, f (axis p u) = axis p u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc,self_mem_nhdsWithin] with u hu hl
    unfold f
    rw [Function.comp_apply,he u hl,← hu.2 hl,C.e.left_inv hu.1]
  let L := fderiv ℝ f (axis p x)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ h
    change L (v,w) = 0 at h
    have hv : L (axis p v) = axis p v := horizontal hx hd hfix v
    rw [show (v,w) = axis p v + (0,w) by simp [axis],map_add,hv] at h
    have hw := ht w (-v) (by
      change L (0,w) = _
      rw [eq_neg_of_add_eq_zero_right h]
      simp [axis])
    subst w
    change axis p v + L 0 = 0 at h
    rw [map_zero,add_zero] at h
    exact h
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hloc := localDiffeomorph_of_equiv_derivative (i := i) hf hd.hasFDerivAt
  have hce : IsLocalDiffeomorphAt 𝓘(ℝ,Strip p) M.model ∞ C.e (f (axis p x)) :=
    ⟨⟨C.e.toPartialEquiv,C.e.open_source,C.e.open_target,C.forward,C.backward⟩,
      C.e.map_target hm,fun _ _ => rfl⟩
  obtain ⟨φ,hφ,hagree⟩ := hloc.comp M.model M hce
  obtain ⟨U,hu,ho,hxu⟩ := _root_.mem_nhds_iff.mp hn
  let ψ := φ.toOpenPartialHomeomorph.restrOpen U ho
  refine ⟨⟨ψ.toPartialEquiv,ψ.open_source,ψ.open_target,
    φ.contMDiffOn_toFun.mono (fun _ hz => hz.1),
    φ.contMDiffOn_invFun.mono (fun _ hz => hz.1)⟩,⟨hφ,hxu⟩,?_⟩
  intro z hz
  exact (C.e.right_inv (hu hz.2)).symm.trans (hagree hz.1)

end ArcChart

theorem complete_velocity (hd : M.dim = p + 1) {L : ℝ →L[ℝ] Ambient M}
    (hl : Function.Injective L) :
    ∃ i : Strip p ≃L[ℝ] Ambient M, ∀ v, i (axis p v) = L v := by
  let R := L.toLinearMap.range
  obtain ⟨S,hs⟩ := R.exists_isCompl
  have hr : finrank ℝ R = 1 := by
    rw [show R = L.toLinearMap.range from rfl,LinearMap.finrank_range_of_inj hl]
    simp
  have hf : finrank ℝ (Block p) = finrank ℝ S := by
    have h := Submodule.finrank_add_eq_of_isCompl hs
    rw [hr] at h
    rw [show finrank ℝ (Ambient M) = p+1 by simp [Ambient,SmoothManifolds.ModelData.Euclidean,hd]] at h
    simp [Block]
    omega
  let a := LinearEquiv.ofInjective L.toLinearMap hl
  let b := LinearEquiv.ofFinrankEq _ _ hf
  let i := (a.prodCongr b).trans (R.prodEquivOfIsCompl S hs)
  refine ⟨i.toContinuousLinearEquiv,fun v => ?_⟩
  change L v + (b 0 : S).val = L v
  simp

theorem coord_strip (hd : M.dim = p + 1) {x : ℝ} {g : ℝ → Ambient M}
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ f : Strip p → Ambient M,
      IsLocalDiffeomorphAt 𝓘(ℝ,Strip p) 𝓘(ℝ,Ambient M) ∞ f (axis p x) ∧
      ∀ y, f (axis p y) = g y := by
  obtain ⟨i,he⟩ := complete_velocity hd hi
  let v := (ContinuousLinearMap.inr ℝ ℝ (Block p)).comp (ContinuousLinearMap.snd ℝ ℝ (Block p))
  let j := i.toContinuousLinearMap.comp v
  refine ⟨fun z => g z.1 + j z,localDiffeomorph_between_spaces (i := i) ?_ ?_,fun y => ?_⟩
  · filter_upwards [(continuous_fst.continuousAt (x := axis p x)).eventually hg] with z hz
    exact (hz.comp z contDiffAt_fst).add j.contDiff.contDiffAt
  · have h := (((hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (axis p x) hasFDerivAt_fst)).add (j.hasFDerivAt (x := axis p x))
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext; intro z
    change i z = fderiv ℝ g x z.1 + i (0,z.2)
    rw [← he,← map_add]
    rcases z with ⟨a,b⟩; simp [axis]
  · simp [j,v,axis]

theorem local_chart (hd : M.dim = p + 1)
    (hD : ContMDiffOn 𝓘(ℝ,ℝ) M.model ∞ D (Ioo (-2) 2))
    {x : ℝ} (hx : x ∈ seg) (hi : D x ∈ M.model.interior M)
    (hr : Function.Injective (mfderiv 𝓘(ℝ,ℝ) M.model D x)) :
    ∃ C : ArcChart D p, C.adapted x := by
  obtain ⟨φ,hφ,_⟩ := ambient_chart hi
  have hc : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ φ (D x) :=
    ⟨φ,hφ,fun _ _ => rfl⟩
  have ho : Ioo (-2:ℝ) 2 ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds (by constructor <;> linarith [hx.1,hx.2])
  have hs := hD.contMDiffAt ho
  have hn := hs.continuousAt (φ.open_source.mem_nhds hφ)
  have hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (φ ∘ D) y := by
    filter_upwards [hn,ho] with y hy hy'
    exact contMDiffAt_iff_contDiffAt.mp
      ((φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hy)).comp y
        (hD.contMDiffAt (isOpen_Ioo.mem_nhds hy')))
  have hin : Function.Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Ambient M) (φ ∘ D) x) := by
    rw [mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (hc.mfderivToContinuousLinearEquiv (by simp)).injective.comp hr
  rw [mfderiv_eq_fderiv] at hin
  obtain ⟨f,hf,he⟩ := coord_strip hd hg hin
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ,Ambient M) M.model ∞ φ.symm (f (axis p x)) := by
    rw [he]
    exact ⟨φ.symm,φ.toPartialEquiv.map_source hφ,fun _ _ => rfl⟩
  obtain ⟨ψ,hψ,heψ⟩ := hf.comp M.model M hb
  refine ⟨⟨ψ.toOpenPartialHomeomorph,ψ.contMDiffOn_toFun,ψ.contMDiffOn_invFun⟩,?_⟩
  have hm := (show Continuous (axis p) by unfold axis; fun_prop).continuousAt
    (x := x) (ψ.open_source.mem_nhds hψ)
  filter_upwards [hm,hn] with y hy hy'
  refine ⟨hy,fun _ => ?_⟩
  change ψ (axis p y) = D y
  rw [← heψ hy,Function.comp_apply,he]
  exact φ.toPartialEquiv.left_inv hy'

theorem arc_extension (hl : ∀ x ∈ seg, ∃ C : ArcChart D p, C.adapted x) :
    ∃ H : Strip p → M, (∀ x ∈ seg, H (axis p x) = D x) ∧
    ∀ x ∈ seg, IsLocalDiffeomorphAt 𝓘(ℝ,Strip p) M.model ∞ H (axis p x) := by
  obtain ⟨B,hB⟩ := hl 0 (by norm_num [seg])
  have ht : ArcChart.Family D p (fun _ => 1) := by
    apply interval_induction _ (B.start hB)
    · rintro a b he ⟨H,hH⟩
      exact ⟨H,fun x hx => by rw [← he hx]; exact hH x hx⟩
    · intro x hx
      obtain ⟨C,hC⟩ := hl x hx
      exact ⟨{y | C.adapted y},eventually_eventually_nhds.mpr hC,C.advance⟩
  obtain ⟨H,hH⟩ := ht
  simp only [one_smul] at hH
  have he := fun x hx => (hH x hx).2.1
  refine ⟨H,he,fun x hx => ?_⟩
  obtain ⟨hs,_,C,hc,ht'⟩ := hH x hx
  exact C.local_of_transverse hx hs he hc ht'

/-- Compactness of the source makes the immersion an embedding on the closed
neighborhood containing the patch. -/
theorem compose_patch {P : Manifold} [CompactSpace P] {g : P → M}
    {V : Set P} {U : Set (Strip p)} {φ : Strip p → P}
    (hg : Immersion P M g) (hi : InjOn g (closure V))
    (ho : IsOpen U) (hφ : Patch P φ U) (hv : φ '' U ⊆ V) :
    Patch M (g ∘ φ) U := by
  have hs : ContMDiff P.model M.model ∞ g := hg.1
  refine ⟨hs.comp_contMDiffOn hφ.1,?_,?_⟩
  · let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    have he : Topology.IsEmbedding ((closure V).domRestrict g) :=
      ((hs.continuous.comp continuous_subtype_val).isClosedEmbedding
        (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
    let j : U → closure V := fun x => ⟨φ x,subset_closure (hv (mem_image_of_mem _ x.property))⟩
    have hj : Topology.IsEmbedding j :=
      Topology.IsEmbedding.of_comp_iff (g := (Subtype.val : closure V → P))
        Topology.IsEmbedding.subtypeVal |>.mp hφ.2.1
    exact he.comp hj
  · intro x hx
    have h := hφ.2.2 x hx
    rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx)] at h ⊢
    rw [mfderiv_comp x ((hs _).mdifferentiableAt (by simp))
      ((hφ.1.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact (hg.2 _).comp h

theorem sourceStrip : Specs.IndexGeometry.TOP08.MiddleStrips.sourceStrip := by
  intro P M hP hk _ b f _ hf γ hs hi hr N ho hn hin
  let : CompactSpace P := hP.1
  let p := P.dim - 1
  have hd : P.dim = p + 1 := by unfold p; omega
  have hfull : P.model.interior P = univ := by
    rw [← ModelWithCorners.compl_boundary,hP.2,compl_empty]
  obtain ⟨H,he,hl⟩ := arc_extension (D := γ) (p := p)
    (fun x hx => local_chart hd hs hx (by rw [hfull]; trivial) (hr x hx))
  have hc : IsCompact (γ '' seg) := isCompact_Icc.image_of_continuousOn
    (hs.continuousOn.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2]))
  obtain ⟨V,hvo,hv,hvn⟩ := normal_exists_closure_subset hc.isClosed ho hn
  let K := axis p '' seg
  have hk' : IsCompact K := isCompact_Icc.image (by unfold axis; fun_prop)
  have hki : InjOn H K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [he x hx,he y hy] at h
    exact congrArg _ (hi hx hy h)
  have hkn : ∀ z ∈ K, H ⁻¹' V ∈ 𝓝 z := by
    rintro _ ⟨x,hx,rfl⟩
    apply (hl x hx).contMDiffAt.continuousAt
    apply hvo.mem_nhds
    rw [he x hx]
    exact hv (mem_image_of_mem _ hx)
  obtain ⟨e,ee,ek,ev,ef,eb⟩ := chart_near_compact hk' hki hkn (by
    rintro _ ⟨x,hx,rfl⟩
    exact hl x hx)
  have ep : Patch P e e.source := by
    refine ⟨ef,e.isEmbedding_restrict,fun z hz => ?_⟩
    rw [mfderivWithin_of_mem_nhds (e.open_source.mem_nhds hz)]
    have hh : IsLocalDiffeomorphAt 𝓘(ℝ,Strip p) P.model ∞ e z :=
      ⟨⟨e.toPartialEquiv,e.open_source,e.open_target,ef,eb⟩,hz,fun _ _ => rfl⟩
    exact (hh.mfderivToContinuousLinearEquiv (by simp)).injective
  have hev : e '' e.source ⊆ V := by rw [ee]; exact image_subset_iff.mpr ev
  let A : Sheet M p := ⟨e.source,e.open_source,fun t ht => ek (mem_image_of_mem _ ht),
    baseMap f ∘ e,compose_patch hf (hin.mono hvn) e.open_source ep hev⟩
  refine ⟨A,e,ep,?_,fun _ _ => rfl,e.isOpen_image_of_subset_source e.open_source
    (Subset.rfl), (closure_mono hev).trans hvn⟩
  intro t ht
  rw [ee]
  exact he t ht

end IndexGeometry.TOP08.MiddleStrips

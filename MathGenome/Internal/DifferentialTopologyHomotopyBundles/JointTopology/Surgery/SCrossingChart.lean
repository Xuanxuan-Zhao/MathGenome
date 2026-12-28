import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCrossingChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace JointTopology.Surgery.CrossingProof
open Crossing HandleData SurgeryData Topology Filter Set Metric
open scoped ContDiff
set_option maxHeartbeats 800000
variable {k q : ℕ}

section Analysis
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Invert the first component keeping the second variable fixed. -/
theorem solve (P : E × F → E) (hP : NearSmooth P)
    (h0 : ∀ᶠ x in 𝓝 (0 : E), P (x,0) = x) :
    ∃ U : E × F → E, NearSmooth U ∧ U 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), U (x,0) = x) ∧
      (∀ᶠ p in 𝓝 (0 : E × F), P (U p,p.2) = p.1) := by
  obtain ⟨W,ho,hw,hP⟩ := hP
  have hd := ((hP.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hi := (hd.comp (0 : E) (hasFDerivAt_prodMk_left (0 : E) (0 : F))).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq h0)
  have inj : Function.Injective (fderiv ℝ (fun p : E × F => (P p,p.2)) 0) := by
    rw [(hd.prodMk hasFDerivAt_snd).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ h
    have hz : z = 0 := congrArg Prod.snd h
    subst z
    have hx : fderiv ℝ P 0 (x,0) = x := DFunLike.congr_fun hi x
    exact Prod.ext (hx.symm.trans (congrArg Prod.fst h)) rfl
  obtain ⟨j,hj,ej,hj'⟩ := Radial.smoothInverse ho (hP.prodMk contDiffOn_snd) hw inj
  have he (x : E) (h : P (x,0) = x) : j (x,0) = (x,0) := by rw [ej]; exact Prod.ext h rfl
  have h00 : j 0 = 0 := he 0 h0.self_of_nhds
  have ht : 0 ∈ j.target := h00 ▸ j.map_source hj
  refine ⟨fun p => (j.symm p).1,⟨_,j.open_target,ht,hj'.fst⟩,?_,?_,?_⟩
  · exact congrArg Prod.fst ((congrArg j.symm h00.symm).trans (j.left_inv hj))
  · have hc : ContinuousAt (fun x : E => (x,(0 : F))) 0 := by fun_prop
    filter_upwards [h0,hc.eventually (j.open_source.eventually_mem hj)] with x hx hs
    exact congrArg Prod.fst ((congrArg j.symm (he x hx).symm).trans (j.left_inv hs))
  · filter_upwards [j.open_target.eventually_mem ht] with p hp
    have h := j.right_inv hp
    rw [ej] at h
    have hs : (j.symm p).2 = p.2 := (congrArg Prod.snd h : (P (j.symm p),(j.symm p).2).2 = p.2)
    rw [← hs,Prod.mk.eta]
    exact congrArg Prod.fst h

omit [FiniteDimensional ℝ E] in
/-- Apply injectivity of the full differential to the vertical tangent of
the inverse graph. Its second projection is the original vertical vector. -/
theorem angular (P : E × F → E) (Y : E × F → F) (U : E × F → E)
    (h : NearSmooth (fun p => (P p,Y p)))
    (hinj : Function.Injective (fderiv ℝ (fun p => (P p,Y p)) 0))
    (hu : NearSmooth U) (hu0 : U 0 = 0)
    (he : ∀ᶠ p in 𝓝 (0 : E × F), P (U p,p.2) = p.1) :
    Function.Bijective (fderiv ℝ (fun z => Y (U (0,z),z)) 0) := by
  obtain ⟨W,ho,hw,h⟩ := h
  obtain ⟨V,hv,h0,hu⟩ := hu
  let g := fun z : F => (U (0,z),z)
  have hg : g 0 = 0 := Prod.ext hu0 rfl
  have hd : DifferentiableAt ℝ g 0 :=
    (((hu.contDiffAt (hv.mem_nhds h0)).differentiableAt (by simp)).comp (0 : F)
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : E) (0 : F)).differentiableAt)).prodMk differentiableAt_id
  have hc := ((h.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hh := (show HasFDerivAt (fun p => (P p,Y p))
      (fderiv ℝ (fun p => (P p,Y p)) 0) (g 0) by rw [hg]; exact hc).comp 0 hd.hasFDerivAt
  have eq : (fun z => P (g z)) =ᶠ[𝓝 0] (fun _ => (0 : E)) :=
    (show ContinuousAt (fun z : F => ((0 : E),z)) 0 by fun_prop).eventually he
  have hfst := hh.fst.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : E) (0 : F)).congr_of_eventuallyEq eq)
  have hsnd := hd.hasFDerivAt.snd.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : F))
  suffices hi : Function.Injective (fderiv ℝ (fun z => Y (U (0,z),z)) 0) from
    ⟨hi,(LinearMap.injective_iff_surjective (f := (fderiv ℝ (fun z => Y (U (0,z),z)) 0).toLinearMap)).mp hi⟩
  change Function.Injective (fderiv ℝ (fun z => (((fun p => (P p,Y p)) ∘ g) z).2) 0)
  rw [hh.snd.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have ez : fderiv ℝ g 0 z = 0 := by
    apply hinj
    rw [map_zero]
    exact Prod.ext (DFunLike.congr_fun hfst z) hz
  exact (show (fderiv ℝ g 0 z).2 = z from DFunLike.congr_fun hsnd z).symm.trans
    (congrArg Prod.snd ez)
end Analysis

theorem cutoff (U : V k × V q → V k) (hu : NearSmooth U)
    (h0 : ∀ᶠ x in 𝓝 (0 : V k), U (x,0) = x)
    {T : Set (V k)} (ht : T ∈ 𝓝 0) :
    ∃ (D : V k × V q → V k) (K : Set (V k)), ContDiff ℝ ∞ D ∧
      IsCompact K ∧ K ⊆ T ∧ (∀ x ∉ K, ∀ z, D (x,z) = 0) ∧
      (∀ x, D (x,0) = 0) ∧
      (∀ᶠ p in 𝓝 (0 : V k × V q), p.1 + D p = U p) := by
  obtain ⟨W,ho,hw,hu⟩ := hu
  obtain ⟨r,hr,hW⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hw)
  obtain ⟨s,hs,hS⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ht (show {x | U (x,0) = x} ∈ 𝓝 (0 : V k) from h0))
  let a := min r s
  have ha : 0 < a := lt_min hr hs
  let f : ContDiffBump (0 : V k) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let g : ContDiffBump (0 : V q) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let D := fun p : V k × V q => (f p.1 * g p.2) • (U p - p.1)
  have hf (x : V k) (h : x ∉ closedBall 0 a) : f x = 0 :=
    f.zero_of_le_dist (le_of_not_ge h)
  have hsub := (closedBall_subset_closedBall (x := (0 : V k)) (min_le_right r s)).trans hS
  refine ⟨D,closedBall 0 a,?_,isCompact_closedBall _ _,hsub.trans inter_subset_left,
    fun x hx z => by simp [D,hf x hx],?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases h : p.1 ∈ closedBall 0 a
    · by_cases hz : p.2 ∈ closedBall 0 r
      · have hp : p ∈ W := hW (by
          rw [mem_closedBall,Prod.dist_eq]
          exact max_le (le_trans h (min_le_left r s)) hz)
        exact (((f.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)).contDiffAt).smul
          ((hu.contDiffAt (ho.mem_nhds hp)).sub contDiffAt_fst)
      · apply (contDiffAt_const (c := (0 : V k))).congr_of_eventuallyEq
        filter_upwards [continuous_snd.continuousAt.eventually
          (isClosed_closedBall.isOpen_compl.eventually_mem hz)] with y hy
        simp [D,show g y.2 = 0 from g.zero_of_le_dist (le_of_not_ge hy)]
    · apply (contDiffAt_const (c := (0 : V k))).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually
        (isClosed_closedBall.isOpen_compl.eventually_mem h)] with y hy
      simp [D,hf y.1 hy]
  · intro x
    by_cases h : x ∈ closedBall 0 a
    · simp [D,show U (x,0) = x from (hsub h).2]
    · simp [D,hf x h]
  · filter_upwards [continuous_fst.continuousAt.eventually f.eventuallyEq_one,
      continuous_snd.continuousAt.eventually g.eventuallyEq_one] with p hp hq
    simp [D,show f p.1 = 1 from hp,show g p.2 = 1 from hq]

section Shift
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem small (D : E × F → E) (hd : ContDiff ℝ ∞ D)
    {K : Set (E)} (hk : IsCompact K) (hoff : ∀ x ∉ K, ∀ z, D (x,z) = 0)
    (h0 : ∀ x, D (x,0) = 0) :
    ∀ᶠ z in 𝓝 (0 : F), ∀ x, ‖fderiv ℝ (fun w => D (w,z)) x‖ < 1/2 := by
  let A := fun p : E × F => fderiv ℝ (fun w => D (w,p.2)) p.1
  have hc : Continuous A := by
    have he : A = fun p => (fderiv ℝ D p).comp (ContinuousLinearMap.inl ℝ (E) (F)) := by
      ext1 p
      exact (((hd.differentiable (by simp) p).hasFDerivAt).comp p.1
        (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
    rw [he]
    exact (hd.continuous_fderiv (by simp)).clm_comp_const _
  have ho : IsOpen {p | ‖A p‖ < 1/2} := isOpen_lt hc.norm continuous_const
  have hs : K ×ˢ {(0 : F)} ⊆ {p | ‖A p‖ < 1/2} := by
    rintro ⟨x,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    subst z
    change ‖fderiv ℝ (fun w => D (w,0)) x‖ < 1/2
    simp [h0]
  obtain ⟨S,T,_,ht,hS,hT,hst⟩ := generalized_tube_lemma hk isCompact_singleton ho hs
  filter_upwards [ht.mem_nhds (hT (mem_singleton _))] with z hz
  intro x
  by_cases hx : x ∈ K
  · have h : (x,z) ∈ {p | ‖A p‖ < 1/2} := hst (a := (x,z)) ⟨hS hx,hz⟩
    exact h
  · have he : (fun w => D (w,z)) =ᶠ[𝓝 x] (fun _ => (0 : E)) :=
      (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun w hw => hoff w hw z
    rw [he.fderiv_eq (𝕜 := ℝ)]
    simp

theorem shiftBijective [CompleteSpace E] (d : E → E) (hd : ContDiff ℝ ∞ d)
    (hb : ∀ x, ‖fderiv ℝ d x‖ < 1/2) :
    Function.Bijective (fun x => x + d x) := by
  let e := ContinuousLinearEquiv.refl ℝ (E)
  let c : NNReal := ⟨1/2,by norm_num⟩
  have ha : ApproximatesLinearOn (fun x => x + d x) (e : E →L[ℝ] E) univ c := by
    intro x _ y _
    change ‖x + d x - (y + d y) - (x - y)‖ ≤ (1/2 : ℝ) * ‖x - y‖
    rw [show x + d x - (y + d y) - (x - y) = d x - d y by abel]
    exact (convex_univ : Convex ℝ (univ : Set (E))).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd.differentiable (by simp) w) (fun w _ => (hb w).le) (mem_univ y) (mem_univ x)
  have hc : Subsingleton (E) ∨ c < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (E) with
    | inl h => exact Or.inl h
    | inr h =>
      right
      change c < ‖ContinuousLinearMap.id ℝ (E)‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      exact (show (1/2 : ℝ) < 1 by norm_num)
  exact (ApproximatesLinearOn.toHomeomorph _ ha hc).bijective

theorem shiftInj (D : E × F → E) (hd : ContDiff ℝ ∞ D)
    (x : E) (z : F) (hb : ‖fderiv ℝ (fun w => D (w,z)) x‖ < 1/2) :
    Function.Injective (fderiv ℝ (fun p : E × F => (p.1 + D p,p.2)) (x,z)) := by
  have h := (hd.differentiable (by simp) (x,z)).hasFDerivAt
  change Function.Injective (fderiv ℝ (fun p : E × F => (((Prod.fst : E × F → E) + D) p,p.2)) (x,z))
  rw [((hasFDerivAt_fst.add h).prodMk hasFDerivAt_snd).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,w⟩ hw
  have hw0 : w = 0 := congrArg Prod.snd hw
  subst w
  have hv : v + fderiv ℝ D (x,z) (v,0) = 0 := congrArg Prod.fst hw
  have he : fderiv ℝ (fun y => D (y,z)) x v = -v := by
    have he' : fderiv ℝ (fun y => D (y,z)) x =
        (fderiv ℝ D (x,z)).comp (ContinuousLinearMap.inl ℝ E F) :=
      (h.comp x (hasFDerivAt_prodMk_left x z)).fderiv
    rw [he']
    exact eq_neg_of_add_eq_zero_right hv
  have hle := (fderiv ℝ (fun y => D (y,z)) x).le_opNorm v
  rw [he,norm_neg] at hle
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg v])) rfl

end Shift

theorem uniformDisk {A : V k × V q → Prop} (h : ∀ᶠ p in 𝓝 (0 : V k × V q), A p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ x in 𝓝 (0 : V k), ∀ z : Disk q,
      ∀ t : unitInterval, A (x,(t.val*r) • z.val) := by
  obtain ⟨s,hs,hS⟩ := nhds_basis_closedBall.mem_iff.mp h
  let r := min s 1
  have hr : 0 < r := lt_min hs one_pos
  refine ⟨r,hr,min_le_right _ _,?_⟩
  filter_upwards [closedBall_mem_nhds (0 : V k) hs] with x hx
  intro z t
  apply hS
  rw [mem_closedBall,Prod.dist_eq]
  refine max_le hx ?_
  change dist ((t.val*r) • z.val) 0 ≤ s
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t.property.1 hr.le)]
  exact (mul_le_of_le_one_right (mul_nonneg t.property.1 hr.le) z.property).trans
    ((mul_le_of_le_one_left hr.le t.property.2).trans (min_le_left _ _))


open SmoothManifolds.ModelData
universe u
section Germ
variable {m : ℕ} {s : Set (Euclidean m)} {x : s}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def Germ (x : s) (f : s → E) := ambient id s f x
variable {f : s → E} {g : s → F}
lemma Germ.cont (h : Germ x f) : ContinuousAt f x := by
  obtain ⟨_,ho,hx,b,hb,he⟩ := h
  exact (((hb.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuousAt_subtype_val).congr he)
lemma Germ.replace {l : s → E} (h : Germ x f) (he : f =ᶠ[𝓝 x] l) : Germ x l := by
  obtain ⟨U,ho,hx,b,hb,e⟩ := h
  exact ⟨U,ho,hx,b,hb,e.trans he⟩
lemma Germ.pair (hf : Germ x f) (hg : Germ x g) : Germ x (fun t => (f t,g t)) := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := hf
  obtain ⟨W,hw,hy,c,hc,hh⟩ := hg
  exact ⟨U ∩ W,ho.inter hw,⟨hx,hy⟩,fun t => (b t,c t),
    (hb.mono inter_subset_left).prodMk (hc.mono inter_subset_right),
    (he.and hh).mono fun _ h => Prod.ext h.1 h.2⟩
lemma Germ.onMap (h : Germ x f) {l : E → F} {U : Set E} (ho : IsOpen U)
    (hx : f x ∈ U) (hl : ContDiffOn ℝ ∞ l U) : Germ x (l ∘ f) :=
  Radial.ambient_comp (i := id) (f := f) h ho hx hl
lemma Germ.map (h : Germ x f) (l : E → F) (hl : ContDiff ℝ ∞ l) : Germ x (l ∘ f) :=
  h.onMap isOpen_univ (mem_univ _) hl.contDiffOn
lemma Germ.fst {p : s → E × F} (h : Germ x p) : Germ x (fun t => (p t).1) :=
  h.map Prod.fst contDiff_fst
lemma Germ.snd {p : s → E × F} (h : Germ x p) : Germ x (fun t => (p t).2) :=
  h.map Prod.snd contDiff_snd

/-- Recover a smooth extension on an arbitrary subset at the origin by testing
the linear coordinates on that subset. -/
theorem fromTests [FiniteDimensional ℝ E] (A : Set E) (ha : (0 : E) ∈ A)
    (l : E → F) (h : ∀ n (S : Set (Euclidean n)) (p : S → E) (y : S),
      p y = 0 → (∀ t, p t ∈ A) → Germ y p → Germ y (l ∘ p)) :
    ∃ g : E → F, NearSmooth g ∧ ∀ᶠ w in 𝓝 (0 : E), w ∈ A → g w = l w := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] Euclidean n := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,n])
  let S := e.symm ⁻¹' A
  let x : S := ⟨0,by change e.symm 0 ∈ A; simpa⟩
  obtain ⟨U,ho,hx,g,hg,he⟩ := h n S (fun y => e.symm y.val) x (map_zero _) (fun y => y.property)
    ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,EventuallyEq.rfl⟩
  refine ⟨g ∘ e,⟨_,ho.preimage e.continuous,show e 0 ∈ U by rw [map_zero]; exact hx,
    hg.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)⟩,?_⟩
  rw [nhds_subtype_eq_comap] at he
  obtain ⟨T,ht,hT⟩ := mem_comap.mp he
  have he0 : e 0 = x.val := map_zero _
  filter_upwards [e.continuous.continuousAt.preimage_mem_nhds
    (show T ∈ 𝓝 (e 0) by rw [he0];exact ht)] with w hw
  intro hwa
  have h' : e w ∈ S := by change e.symm (e w) ∈ A; simpa
  have eq : g (e w) = l (e.symm (e w)) := hT (a := ⟨e w,h'⟩) hw
  simpa only [Function.comp_apply,e.symm_apply_apply] using eq
end Germ
variable {d : ℕ} {M : Closed.{u} d} {l r : ℕ}
abbrev SC (k : ℕ) := OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k)
def param (c : SC k) (p : V k × V q) : Wall (k+1) q := (c.symm p.1,disk p.2)
def readWall (c : SC k) (w : Wall (k+1) q) : V k × V q := (c w.1,w.2.val)
lemma disk_near : ∀ᶠ z in 𝓝 (0 : V q), (disk z).val = z := by
  filter_upwards [closedBall_mem_nhds (0 : V q) zero_lt_one] with z hz
  have h : ‖z‖ ≤ 1 := by simpa using hz
  simp [disk,h]
lemma disk_zero : (disk (0 : V q)).val = 0 := disk_near.self_of_nhds
lemma param_cont {c : SC k} (hc : Chart c) : ContinuousAt (@param k q c) 0 := by
  have h : ContinuousAt (@disk q) 0 :=
    IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr (show (@disk q · |>.val) =ᶠ[𝓝 0] id from disk_near).symm)
  exact ((c.symm.continuousAt hc.1).comp (f := (Prod.fst : V k × V q → V k)) (x := 0) continuousAt_fst).prodMk (h.comp (f := Prod.snd) (x := (0 : V k × V q)) continuousAt_snd)
lemma param_read {c : SC k} (hc : Chart c) :
    ∀ᶠ p in 𝓝 (0 : V k × V q), readWall c (param c p) = p := by
  filter_upwards [(continuous_fst.tendsto (0 : V k × V q)).eventually
    (c.open_target.eventually_mem hc.1),(continuous_snd.tendsto (0 : V k × V q)).eventually
      disk_near] with p hx hz
  exact Prod.ext (c.right_inv hx) hz

theorem coordinate {c : SC k} {b : SC l} (hc : Chart c) (hb : Chart b)
    {i : Wall (k+1) q → M.X} {j : Wall (l+1) r → M.X}
    (hi : ∀ p, matchesAt (wallPlots (k+1) q) (charts M.smooth) i p)
    (hj : ∀ p, matchesAt (wallPlots (l+1) r) (charts M.smooth) j p)
    (he : IsEmbedding j) (hzero : i (param c 0) = j (param b 0)) :
    ∃ g : V k × V q → V l × V r, NearSmooth g ∧ g 0 = 0 ∧
      ∀ᶠ w in 𝓝 (0 : V k × V q), ∀ t, i (param c w) = j t → g w = readWall b t := by
  let : Nonempty (Wall (l+1) r) := ⟨param b 0⟩
  let A := (i ∘ param c) ⁻¹' range j
  let f := Function.invFun j ∘ i ∘ param c
  have hA : (0 : V k × V q) ∈ A := ⟨param b 0,hzero.symm⟩
  have hf (w) (hw : w ∈ A) : j (f w) = i (param c w) := Function.invFun_eq hw
  have hf0 : f 0 = param b 0 := he.injective ((hf _ hA).trans hzero)
  have h : ∀ n (S : Set (Euclidean n)) (p : S → V k × V q) (y : S),
      p y = 0 → (∀ t, p t ∈ A) → Germ y p → Germ y ((readWall b ∘ f) ∘ p) := by
    intro n S p y hy hpa hp
    have hp0 : Tendsto p (𝓝 y) (𝓝 0) := by simpa only [hy] using hp.cont.tendsto
    have hcp : ContinuousAt (param c ∘ p) y := (show ContinuousAt (@param k q c) (p y) by rw [hy];exact param_cont hc).comp hp.cont
    have hcs : (param c (p y)).1 ∈ c.source := by rw [hy]; exact c.map_target hc.1
    have hu : Germ y (fun t => (param c (p t)).1.val) :=
      (hc.2 (fun t => (param c (p t)).1) y hcp.fst hcs).mpr
        (hp.fst.replace ((hp0.eventually (param_read hc)).mono fun _ ht => (congrArg Prod.fst ht).symm))
    have hz : Germ y (fun t => (param c (p t)).2.val) :=
      hp.snd.replace ((hp0.eventually (param_read hc)).mono fun _ ht => (congrArg Prod.snd ht).symm)
    have hch := (hi _ n S (param c ∘ p) y rfl).mp (hu.pair hz)
    have ee : i ∘ param c ∘ p = j ∘ f ∘ p := funext fun t => (hf _ (hpa t)).symm
    have hch' : charts M.smooth S (j ∘ f ∘ p) y := by
      rw [← ee];exact hch
    have hfp : ContinuousAt (f ∘ p) y := he.isInducing.continuousAt_iff.mpr hch'.1
    have hg : Germ y (fun t => ((f (p t)).1.val,(f (p t)).2.val)) :=
      (hj _ n S (f ∘ p) y rfl).mpr hch'
    have hbs : (f (p y)).1 ∈ b.source := by rw [hy,hf0];exact b.map_target hb.1
    have hx : Germ y (fun t => b (f (p t)).1) :=
      (hb.2 (fun t => (f (p t)).1) y hfp.fst hbs).mp hg.fst
    exact hx.pair hg.snd
  obtain ⟨g,hg,hg'⟩ := fromTests A hA (readWall b ∘ f) h
  refine ⟨g,hg,(hg'.self_of_nhds hA).trans ?_,?_⟩
  · rw [Function.comp_apply,hf0]
    exact (param_read hb).self_of_nhds
  filter_upwards [hg'] with w hw
  intro t ht
  have hm : w ∈ A := ⟨t,ht.symm⟩
  exact (hw hm).trans (congrArg (readWall b) (he.injective ((hf w hm).trans ht)))

variable {L : Closed.{u} d} {a : Framing L k (q+1)}
theorem patchOpen (B : Replacement a M) (b : SC q) :
    IsOpen (B.insert '' {w | w.1 ∈ b.source ∧ ‖w.2.val‖ < 1}) := by
  rw [← B.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  constructor
  · convert isOpen_empty using 1
    apply eq_empty_of_forall_notMem
    rintro x ⟨y,hy,h⟩
    obtain ⟨z,_,hz⟩ := (B.meet x y).mp h.symm
    rw [hz] at hy
    exact hy.2.ne z.1.property
  · change IsOpen (B.insert ⁻¹' B.insert '' _)
    rw [preimage_image_eq _ B.inserted.injective]
    exact (b.open_source.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)

theorem raw (B : Replacement a M) (F : Framing M (k+1) q)
    {c : SC k} {b : SC q} (hc : Chart c) (hb : Chart b)
    (hzero : F.a (param c 0) = B.insert (param b 0)) :
    ∃ g : V k × V q → V q × V k, NearSmooth g ∧ g 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : V k × V q), F.a (param c p) = B.insert (param b (g p))) ∧
      Function.Injective (fderiv ℝ g 0) := by
  obtain ⟨g,hg,hg0,hge⟩ := coordinate hc hb F.smooth B.insertSmooth B.inserted hzero
  obtain ⟨f,hf,hf0,hfe⟩ := coordinate hb hc B.insertSmooth F.smooth F.emb hzero.symm
  have hmem : F.a (param c 0) ∈ B.insert '' {w | w.1 ∈ b.source ∧ ‖w.2.val‖ < 1} :=
    ⟨param b 0,⟨b.map_target hb.1,by change ‖(disk (0 : V k)).val‖ < 1; simp [disk_zero]⟩,hzero.symm⟩
  have ht : ContinuousAt (F.a ∘ param c) 0 := F.emb.continuous.continuousAt.comp (param_cont hc)
  have eq : ∀ᶠ p in 𝓝 (0 : V k × V q), F.a (param c p) = B.insert (param b (g p)) := by
    filter_upwards [ht.eventually ((patchOpen B b).eventually_mem hmem),hge] with p hp he
    obtain ⟨t,hm,h⟩ := hp
    rw [he t h.symm]
    have hr : param b (readWall b t) = t := by
      refine Prod.ext (b.left_inv hm.1) (Subtype.ext ?_)
      change (disk t.2.val).val = t.2.val
      simp [disk,t.2.property]
    rw [hr]; exact h.symm
  refine ⟨g,hg,hg0,eq,?_⟩
  obtain ⟨W,ho,hw,hg⟩ := hg
  obtain ⟨S,hs,h0,hf⟩ := hf
  have hd := (hg.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
  have ht0 : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hd.continuousAt.tendsto
  have hi : (f ∘ g) =ᶠ[𝓝 0] id := by
    filter_upwards [ht0.eventually hfe,eq,param_read hc] with p hp he hr
    exact (hp _ he.symm).trans hr
  have hd' := (hf.contDiffAt (hs.mem_nhds (show g 0 ∈ S by rwa [hg0]))).differentiableAt (by simp)
  have h := (hd'.hasFDerivAt.comp 0 hd.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) 0).congr_of_eventuallyEq hi)
  exact Function.LeftInverse.injective (f := fderiv ℝ g 0) (g := fderiv ℝ f (g 0))
    (fun x => DFunLike.congr_fun h x)
def LocalForm (B : Replacement a M) (F : Framing M (k+1) q)
    (c : OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k))
    (b : OpenPartialHomeomorph (HandleData.Sphere (q+1)) (V q))
    (X : V k → V k) : Prop :=
  ∃ (e : OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k))
    (P : V k × V q → V k) (Y : V k × V q → V q),
    Chart e ∧ e.symm 0 = c.symm 0 ∧
    (∀ᶠ u in 𝓝 (0 : V k), e (c.symm u) = X u) ∧
    NearSmooth (fun p => (P p,Y p)) ∧ P 0 = 0 ∧ Y 0 = 0 ∧
    (∀ᶠ p in 𝓝 (0 : V k × V q),
      F.a (e.symm p.1,disk p.2) = B.insert (b.symm (Y p),disk (P p))) ∧
    (∀ᶠ x in 𝓝 (0 : V k), P (x,0) = x) ∧
    Function.Injective (fderiv ℝ (fun p => (P p,Y p)) 0)


theorem normalChart {c : SC k} (hc : Chart c) {X : V k → V k} (hx : X 0 = 0)
    (hs : NearSmooth X) (hi : Function.Injective (fderiv ℝ X 0)) :
    ∃ e : SC k, Chart e ∧ e.symm 0 = c.symm 0 ∧
      (∀ᶠ u in 𝓝 (0 : V k), e (c.symm u) = X u) ∧
      (∀ᶠ x in 𝓝 (0 : V k), e.symm x = c.symm (c (e.symm x)) ∧ X (c (e.symm x)) = x) := by
  obtain ⟨W,ho,hw,hs⟩ := hs
  obtain ⟨i,hi,ei,hsi⟩ := Radial.smoothInverse ho hs hw hi
  let j := i.restrOpen W ho
  have hj : 0 ∈ j.source := ⟨hi,hw⟩
  have ej : (j : V k → V k) = X := ei
  have hj0 : j 0 = 0 := by rw [ej,hx]
  have ht : 0 ∈ j.target := hj0 ▸ j.map_source hj
  have hj' : j.symm 0 = 0 := (congrArg j.symm hj0.symm).trans (j.left_inv hj)
  have hjt : 0 ∈ (c.trans j).target := ⟨ht,show j.symm 0 ∈ c.target by rw [hj'];exact hc.1⟩
  refine ⟨c.trans j,⟨hjt,?_⟩,congrArg c.symm hj',?_,?_⟩
  · intro m S f x hf hfx
    rw [hc.2 f x hf hfx.1]
    have hy : c (f x) ∈ j.source := hfx.2
    constructor
    · intro h
      have h' : ContDiffOn ℝ ∞ j W := by rw [ej];exact hs
      exact Germ.onMap (f := c ∘ f) h ho hy.2 h'
    · intro h
      have h' : ContDiffOn ℝ ∞ j.symm j.target := hsi.mono (fun _ h => h.1)
      apply (Germ.onMap (f := c.trans j ∘ f) h j.open_target (j.map_source hy) h').replace
      filter_upwards [hf.eventually ((c.trans j).open_source.eventually_mem hfx)] with y hy'
      exact j.left_inv hy'.2
  · filter_upwards [c.open_target.eventually_mem hc.1] with u hu
    rw [OpenPartialHomeomorph.trans_apply,c.right_inv hu,ej]
  · filter_upwards [(c.trans j).open_target.eventually_mem hjt] with x h
    have hm := (c.trans j).map_target h
    exact ⟨(c.left_inv hm.1).symm,by rw [← ej];exact (c.trans j).right_inv h⟩

theorem readCore (B : Replacement a M) (F : Framing M (k+1) q)
    {c : SC k} {b : SC q} {X : V k → V k} (hx : X 0 = 0) (hc : ContinuousAt X 0)
    (he : ∀ᶠ u in 𝓝 (0 : V k), ∃ y, F.a (c.symm u,disk 0) = B.insert (y,disk (X u)))
    {g : V k × V q → V q × V k} (hg : NearSmooth g) (hg0 : g 0 = 0)
    (hge : ∀ᶠ p in 𝓝 (0 : V k × V q), F.a (param c p) = B.insert (param b (g p))) :
    (fun u => (g (u,0)).2) =ᶠ[𝓝 0] X := by
  obtain ⟨W,ho,hw,hg⟩ := hg
  have ht : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [hx] using hc.tendsto
  have ht' : Tendsto (fun u : V k => (u,(0 : V q))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have ht'' : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using (hg.contDiffAt (ho.mem_nhds hw)).continuousAt.tendsto
  filter_upwards [he,ht.eventually disk_near,ht'.eventually hge,
    ((continuous_snd.tendsto (0 : V q × V k)).comp (ht''.comp ht')).eventually disk_near]
    with u hu hx' he' hd
  obtain ⟨y,hy⟩ := hu
  have h := B.inserted.injective (he'.symm.trans hy)
  exact hd.symm.trans ((congrArg (fun z => z.2.val) h).trans hx')

theorem localForm (B : Replacement a M) (F : Framing M (k+1) q)
    {c : SC k} {b : SC q} (hc : Chart c) (hb : Chart b)
    {X : V k → V k} (hx : X 0 = 0)
    (he : ∀ᶠ u in 𝓝 (0 : V k), ∃ y, F.a (c.symm u,disk 0) = B.insert (y,disk (X u)))
    (hz : F.a (param c 0) = B.insert (param b 0))
    (hd : ∃ A : V k ≃L[ℝ] V k, HasFDerivAt X (A : V k →L[ℝ] V k) 0) :
    LocalForm B F c b X := by
  obtain ⟨A,hA⟩ := hd
  obtain ⟨g,hg,hg0,hge,_⟩ := raw B F hc hb hz
  have heq := readCore B F hx hA.continuousAt he hg hg0 hge
  have hs : NearSmooth X := by
    obtain ⟨W,ho,hw,hg⟩ := hg
    let f := fun x : V k => (x,(0 : V q))
    have hf : ContDiff ℝ ∞ f := by unfold f;fun_prop
    obtain ⟨S,hS,hs,h0⟩ := _root_.mem_nhds_iff.mp heq
    refine ⟨S ∩ f ⁻¹' W,hs.inter (ho.preimage hf.continuous),⟨h0,hw⟩,?_⟩
    exact (hg.snd.comp hf.contDiffOn (fun _ h => h.2)).congr (fun _ h => (hS h.1).symm)
  obtain ⟨e,hec,he0,hex,he'⟩ := normalChart hc hx hs (by rw [hA.fderiv];exact A.injective)
  have hz' : F.a (param e 0) = B.insert (param b 0) := by
    change F.a (e.symm 0,disk 0) = _
    rw [he0];exact hz
  obtain ⟨j,hj,hj0,hje,hi⟩ := raw B F hec hb hz'
  have hte : Tendsto (c ∘ e.symm) (𝓝 0) (𝓝 0) := by
    have hcs : e.symm 0 ∈ c.source := by rw [he0];exact c.map_target hc.1
    have h := (c.continuousAt hcs).comp (e.symm.continuousAt hec.1)
    simpa only [Function.comp_apply,he0,c.right_inv hc.1] using h.tendsto
  have hcore : ∀ᶠ x in 𝓝 (0 : V k), ∃ y, F.a (e.symm x,disk 0) = B.insert (y,disk (id x)) := by
    filter_upwards [hte.eventually he,he'] with x h h'
    obtain ⟨y,hy⟩ := h
    exact ⟨y,by rw [h'.1];simpa only [Function.comp_apply,h'.2,id] using hy⟩
  have hjc := readCore B F rfl continuousAt_id hcore hj hj0 hje
  obtain ⟨W,ho,hw,hj⟩ := hj
  refine ⟨e,fun p => (j p).2,fun p => (j p).1,hec,he0,hex,
    ⟨W,ho,hw,hj.snd.prodMk hj.fst⟩,congrArg Prod.snd hj0,congrArg Prod.fst hj0,hje,hjc,?_⟩
  have h := ((hj.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  rw [(h.snd.prodMk h.fst).fderiv]
  exact fun _ _ hh => hi (Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh))

open AttachTransport
/-- The remaining geometric construction on the upper handle, separated from
the calculation of the displacement and the choice of radius. -/
def Realization (k q : ℕ) : Prop :=
  ∀ (e : OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k)), Chart e →
    ∀ (D : V k × V q → V k) (K : Set (V k)), ContDiff ℝ ∞ D →
    IsCompact K → K ⊆ e.target → (∀ x ∉ K, ∀ z, D (x,z) = 0) →
    (∀ x, D (x,0) = 0) → ∀ r : ℝ, 0 < r → r ≤ 1 →
    (∀ t : unitInterval, ∀ z : Disk q, ∀ x,
      ‖fderiv ℝ (fun w => D (w,(t.val*r) • z.val)) x‖ < 1/2) →
    ∃ R : unitInterval → Change (k+1) q, Extension R ∧
    ∀ t : unitInterval, ∀ z : Disk q,
      (∀ x ∈ e.target, x + D (x,(t.val*r) • z.val) ∈ e.target ∧
        ((R t).foot (e.symm x,z)).1 = e.symm (x + D (x,(t.val*r) • z.val))) ∧
      (∀ w ∉ e.source, (R t).foot (w,z) = (w,z))

section HandleExtension
set_option maxHeartbeats 500000
abbrev Sp (k : ℕ) := HandleData.Sphere (k+1)
structure Motion (k q : ℕ) where
  e : SC k
  chart : Chart e
  D : V k × V q → V k
  smooth : ContDiff ℝ ∞ D
  K : Set (V k)
  compact : IsCompact K
  sub : K ⊆ e.target
  off : ∀ x ∉ K, ∀ z, D (x,z) = 0
  fixed : ∀ x, D (x,0) = 0
  r : ℝ
  bound : ∀ t : unitInterval, ∀ z : Disk q, ∀ x,
      ‖fderiv ℝ (fun w => D (w,(t.val*r) • z.val)) x‖ < 1/2

namespace Motion
variable (m : Motion k q)
def scale (t : unitInterval) (z : Disk q) := (t.val*m.r) • z.val
def shift (t : unitInterval) (z : Disk q) (x : V k) := x + m.D (x,m.scale t z)
def act (t : unitInterval) (z : Disk q) (w : Sp k) : Sp k := by
  classical
  exact if w ∈ m.e.source then m.e.symm (m.shift t z (m.e w)) else w
variable (t : unitInterval) (z : Disk q)
lemma outside {w : Sp k} (hw : w ∉ m.e.source) : m.act t z w = w := by simp [act,hw]
lemma inside {w : Sp k} (hw : w ∈ m.e.source) :
    m.act t z w = m.e.symm (m.shift t z (m.e w)) := by simp [act,hw]
lemma shiftBij : Function.Bijective (m.shift t z) :=
  shiftBijective _ (m.smooth.comp (contDiff_id.prodMk contDiff_const)) (m.bound t z)
lemma shiftOff {x} (hx : x ∉ m.e.target) : m.shift t z x = x := by
  simp [shift,m.off x (mt (@m.sub x) hx)]
lemma shiftMem {x} : m.shift t z x ∈ m.e.target ↔ x ∈ m.e.target := by
  constructor
  · intro h
    by_contra hn
    rw [m.shiftOff t z hn] at h; exact hn h
  intro h
  by_contra hn
  have he : m.shift t z x = x := (m.shiftBij t z).1 (m.shiftOff t z hn)
  exact hn (he.symm ▸ h)
lemma actMem {w} : m.act t z w ∈ m.e.source ↔ w ∈ m.e.source := by
  by_cases h : w ∈ m.e.source
  · rw [m.inside t z h]
    exact iff_of_true (m.e.map_target ((m.shiftMem t z).mpr (m.e.map_source h))) h
  rw [m.outside t z h]
lemma coordAct {w} (hw : w ∈ m.e.source) :
    m.e (m.act t z w) = m.shift t z (m.e w) := by
  rw [m.inside t z hw,m.e.right_inv ((m.shiftMem t z).mpr (m.e.map_source hw))]
lemma actBij : Function.Bijective (m.act t z) := by
  constructor
  · intro w v h
    have iff' : w ∈ m.e.source ↔ v ∈ m.e.source := by rw [← m.actMem t z, h,m.actMem]
    by_cases hw : w ∈ m.e.source
    · apply m.e.injOn hw (iff'.mp hw)
      apply (m.shiftBij t z).1
      rw [← m.coordAct t z hw,← m.coordAct t z (iff'.mp hw),h]
    rwa [m.outside t z hw,m.outside t z (mt iff'.mpr hw)] at h
  intro w
  by_cases hw : w ∈ m.e.source
  · obtain ⟨x,hx⟩ := (m.shiftBij t z).2 (m.e w)
    have hm := (m.shiftMem t z).mp (show m.shift t z x ∈ m.e.target by rw [hx];exact m.e.map_source hw)
    exact ⟨m.e.symm x,by rw [m.inside t z (m.e.map_target hm),m.e.right_inv hm,hx,m.e.left_inv hw]⟩
  exact ⟨w,m.outside t z hw⟩
lemma actZero (w : Sp k) : m.act 0 z w = w := by
  by_cases hw : w ∈ m.e.source
  · rw [m.inside _ _ hw]
    simp [shift,scale,m.fixed,m.e.left_inv hw]
  exact m.outside _ _ hw
lemma actAway {w} (hw : w ∉ m.e.symm '' m.K) : m.act t z w = w := by
  by_cases h : w ∈ m.e.source
  · have hn : m.e w ∉ m.K := fun h' => hw ⟨_,h',m.e.left_inv h⟩
    rw [m.inside t z h]
    simp [shift,m.off _ hn,m.e.left_inv h]
  exact m.outside _ _ h

variable {A : Type} [TopologicalSpace A] {a : A} {T : A → unitInterval}
  {Z : A → Disk q} {W : A → Sp k}
lemma away (hw : ContinuousAt W a) (h : W a ∉ m.e.source) :
    (fun y => m.act (T y) (Z y) (W y)) =ᶠ[𝓝 a] W := by
  have hc := (m.compact.image_of_continuousOn (m.e.symm.continuousOn.mono m.sub)).isClosed
  have hn : W a ∉ m.e.symm '' m.K := by
    rintro ⟨x,hx,he⟩
    exact h (he ▸ m.e.map_target (m.sub hx))
  exact (hw.eventually (hc.isOpen_compl.eventually_mem hn)).mono fun _ hy => m.actAway _ _ hy
lemma actCont (ht : ContinuousAt T a) (hz : ContinuousAt Z a) (hw : ContinuousAt W a) :
    ContinuousAt (fun y => m.act (T y) (Z y) (W y)) a := by
  by_cases h : W a ∈ m.e.source
  · have he := (m.e.continuousAt h).comp hw
    have hp : ContinuousAt (fun y => m.scale (T y) (Z y)) a :=
      ((continuousAt_subtype_val.comp ht).mul continuousAt_const).smul
        (continuousAt_subtype_val.comp hz)
    have hc : ContinuousAt (fun y => m.shift (T y) (Z y) (m.e (W y))) a :=
      he.add (m.smooth.continuous.continuousAt.comp (he.prodMk hp))
    have hm := (m.shiftMem (T a) (Z a)).mpr (m.e.map_source h)
    apply ((m.e.symm.continuousAt hm).comp (f := fun y => m.shift (T y) (Z y) (m.e (W y))) hc).congr
    exact (hw.eventually (m.e.open_source.eventually_mem h)).mono fun _ hy => (m.inside _ _ hy).symm
  exact hw.congr (m.away hw h).symm

section Tests
variable {n : ℕ} {s : Set (Euclidean n)} {x : s}
  {u : s → unitInterval} {v : s → Disk q} {w : s → Sp k}

lemma shiftGerm {f : s → V k} {g : s → V q}
    (hf : ContinuousAt f x) (hg : Germ x g)
    (hb : ‖fderiv ℝ (fun a => m.D (a,g x)) (f x)‖ < 1/2) :
    Germ x f ↔ Germ x (fun y => f y + m.D (f y,g y)) := by
  let J := fun p : V k × V q => (p.1 + m.D p,p.2)
  have hj : ContDiff ℝ ∞ J := (contDiff_fst.add m.smooth).prodMk contDiff_snd
  let p := fun y => (f y,g y)
  constructor
  · intro h
    exact ((h.pair hg).map J hj).fst
  intro h
  obtain ⟨j,hx,ej,hs⟩ := Radial.smoothInverse isOpen_univ hj.contDiffOn (mem_univ (p x))
    (shiftInj m.D m.smooth _ _ hb)
  have h' : Germ x (j ∘ p) := by rw [ej];exact h.pair hg
  apply (h'.onMap j.open_target (j.map_source hx) hs).fst.replace
  have hp : ContinuousAt p x := hf.prodMk hg.cont
  filter_upwards [hp.eventually (j.open_source.eventually_mem hx)] with y hy
  exact congrArg Prod.fst (j.left_inv hy)

lemma actGerm (hu : Germ x (fun y => (u y).val)) (hv : Germ x (fun y => (v y).val))
    (hw : ContinuousAt w x) :
    Germ x (fun y => (w y).val) ↔ Germ x (fun y => (m.act (u y) (v y) (w y)).val) := by
  let a := fun y => m.act (u y) (v y) (w y)
  have ht : ContinuousAt u x := IsInducing.subtypeVal.continuousAt_iff.mpr hu.cont
  have hz : ContinuousAt v x := IsInducing.subtypeVal.continuousAt_iff.mpr hv.cont
  have ha : ContinuousAt a x := m.actCont ht hz hw
  by_cases h : w x ∈ m.e.source
  · have h1 : Germ x (fun y => (w y).val) ↔ Germ x (m.e ∘ w) := m.chart.2 w x hw h
    have h2 : Germ x (fun y => (a y).val) ↔ Germ x (m.e ∘ a) :=
      m.chart.2 a x ha ((m.actMem _ _).mpr h)
    have hg : Germ x (fun y => m.scale (u y) (v y)) :=
      (hu.pair hv).map (fun p => (p.1*m.r) • p.2) (by fun_prop)
    have h3 := m.shiftGerm ((m.e.continuousAt h).comp hw) hg (m.bound _ _ _)
    have eq : (m.e ∘ a) =ᶠ[𝓝 x] (fun y => m.shift (u y) (v y) (m.e (w y))) :=
      (hw.eventually (m.e.open_source.eventually_mem h)).mono fun _ hy => m.coordAct _ _ hy
    exact h1.trans (h3.trans ((Iff.intro (fun h => h.replace eq.symm)
      (fun h => h.replace eq)).trans h2.symm))
  have eq := (m.away (T := u) (Z := v) hw h).fun_comp Subtype.val
  exact ⟨fun h => h.replace eq.symm, fun h => h.replace eq⟩
end Tests

abbrev Ball (k : ℕ) := Disk (k+1)
def dir (p : Ball k) : Sp k := by
  classical
  exact if h : p.val ≠ 0 then ⟨Radial.normalizeV p.val, Radial.normalizeV_norm h⟩ else m.e.symm 0

lemma dir_eq {p : Ball k} (h : p.val ≠ 0) :
    (m.dir p).val = ‖p.val‖⁻¹ • p.val := by simp [dir,h,Radial.normalizeV]

def pack (p : Ball k) (w : Sp k) : Ball k :=
  ⟨‖p.val‖ • w.val, by simpa [norm_smul,w.property] using p.property⟩
lemma pack_norm (p : Ball k) (w : Sp k) : ‖(pack p w).val‖ = ‖p.val‖ := by
  simp [pack,norm_smul,w.property]
lemma pack_dir (p : Ball k) : pack p (m.dir p) = p := by
  apply Subtype.ext
  by_cases h : p.val = 0
  · simp [pack,h]
  exact (congrArg (‖p.val‖ • ·) (m.dir_eq h)).trans (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _)
lemma dir_pack {p : Ball k} (h : p.val ≠ 0) (w : Sp k) : m.dir (pack p w) = w := by
  have hn : (pack p w).val ≠ 0 := norm_ne_zero_iff.mp (by rw [pack_norm];exact norm_ne_zero_iff.mpr h)
  apply Subtype.ext
  rw [m.dir_eq hn,pack_norm]
  exact inv_smul_smul₀ (norm_ne_zero_iff.mpr h) _

def time (t : unitInterval) (p : Ball k) : unitInterval :=
  ⟨t.val * Real.smoothTransition (4*‖p.val‖ - 2),
    mul_nonneg t.property.1 (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right t.property.1 (Real.smoothTransition.le_one _)).trans t.property.2⟩

def spin (t : unitInterval) (z : Disk q) (p : Ball k) : Ball k :=
  pack p (m.act (time t p) z (m.dir p))
lemma spinNorm (p : Ball k) : ‖(m.spin t z p).val‖ = ‖p.val‖ := pack_norm _ _
lemma spinCore {p : Ball k} (h : ‖p.val‖ ≤ 1/2) : m.spin t z p = p := by
  have ht : time t p = 0 := Subtype.ext (by
    change t.val * Real.smoothTransition (4*‖p.val‖ - 2) = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero])
  rw [spin,ht,m.actZero,m.pack_dir]
lemma spinZero (p : Ball k) : m.spin 0 z p = p := by
  have ht : time 0 p = 0 := Subtype.ext (zero_mul _)
  rw [spin,ht,m.actZero,m.pack_dir]
lemma spinSphere (w : Sp k) :
    m.spin t z ⟨w.val,w.property.le⟩ = ⟨(m.act t z w).val,(m.act t z w).property.le⟩ := by
  let p : Ball k := ⟨w.val,w.property.le⟩
  have hp : ‖p.val‖ = 1 := w.property
  have hn : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hp];norm_num)
  have he : m.dir p = w := Subtype.ext (by rw [m.dir_eq hn,hp,inv_one,one_smul])
  have ht : time t p = t := Subtype.ext (by
    change t.val * Real.smoothTransition (4*‖p.val‖ - 2) = t.val
    rw [hp,Real.smoothTransition.one_of_one_le (by norm_num),mul_one])
  apply Subtype.ext
  change ‖p.val‖ • (m.act (time t p) z (m.dir p)).val = _
  rw [ht,he,hp,one_smul]

lemma spinBij : Function.Bijective (m.spin t z) := by
  constructor
  · intro p v he
    have hn : ‖p.val‖ = ‖v.val‖ := by rw [← m.spinNorm t z p,he,m.spinNorm]
    by_cases h : p.val = 0
    · exact Subtype.ext (h.trans (norm_eq_zero.mp (by rw [← hn,h,norm_zero])).symm)
    have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [← hn]; exact norm_ne_zero_iff.mpr h)
    have hh := congrArg m.dir he
    have ht : time t p = time t v := Subtype.ext (by simp [time,hn])
    rw [spin,spin,m.dir_pack h,m.dir_pack hv,ht] at hh
    have hd := (m.actBij _ _).1 hh
    have eq : pack p (m.dir p) = pack v (m.dir v) := Subtype.ext (by simp [pack,hn,hd])
    simpa only [m.pack_dir] using eq
  intro p
  by_cases h : p.val = 0
  · exact ⟨p,m.spinCore _ _ (by simp [h])⟩
  obtain ⟨w,hw⟩ := (m.actBij (time t p) z).2 (m.dir p)
  have ht : time t (pack p w) = time t p := Subtype.ext (by simp only [time,pack_norm])
  refine ⟨pack p w,?_⟩
  rw [spin,m.dir_pack h,ht,hw]
  exact (show pack (pack p w) (m.dir p) = pack p (m.dir p) from
    Subtype.ext (congrArg (· • (m.dir p).val) (pack_norm p w))).trans (m.pack_dir p)

variable {P : A → Ball k}
lemma dirCont (hp : ContinuousAt P a) (hn : (P a).val ≠ 0) :
    ContinuousAt (fun y => m.dir (P y)) a := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc := continuousAt_subtype_val.comp hp
  have hi := hc.norm.inv₀ (norm_ne_zero_iff.mpr hn)
  apply (hi.smul hc).congr
  filter_upwards [hc.eventually (isClosed_singleton.isOpen_compl.eventually_mem hn)] with y hy
  exact (m.dir_eq hy).symm

lemma spinCont (ht : ContinuousAt T a) (hz : ContinuousAt Z a) (hp : ContinuousAt P a) :
    ContinuousAt (fun y => m.spin (T y) (Z y) (P y)) a := by
  have hc : ContinuousAt (fun y => (P y).val) a := continuousAt_subtype_val.comp hp
  by_cases hn : (P a).val = 0
  · apply hp.congr
    have hh : ‖(P a).val‖ < 1/2 := by simp [hn]
    filter_upwards [hc.norm.eventually (gt_mem_nhds hh)] with y hy
    exact (m.spinCore _ _ hy.le).symm
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have htime : ContinuousAt (fun y => time (T y) (P y)) a := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (continuousAt_subtype_val.comp ht).mul
      (Real.smoothTransition.continuous.continuousAt.comp
        ((continuousAt_const.mul hc.norm).sub continuousAt_const))
  exact hc.norm.smul (continuousAt_subtype_val.comp (m.actCont htime hz (m.dirCont hp hn)))

section Tests
variable {n : ℕ} {s : Set (Euclidean n)} {x : s}
  {u : s → unitInterval} {v : s → Disk q} {p : s → Ball k}

lemma polar (hn : (p x).val ≠ 0) :
    Germ x (fun y => (p y).val) ↔
      Germ x (fun y => ‖(p y).val‖) ∧ Germ x (fun y => (m.dir (p y)).val) := by
  constructor
  · intro h
    have hr : Germ x (fun y => ‖(p y).val‖) :=
      h.onMap (isOpen_ne_fun continuous_id (continuous_const (y := 0))) hn
        (l := fun z => ‖z‖) (contDiffOn_id.norm ℝ fun _ hz => hz)
    have hi : Germ x (fun y => ‖(p y).val‖⁻¹) :=
      hr.onMap (isOpen_ne_fun continuous_id (continuous_const (y := 0))) (norm_ne_zero_iff.mpr hn)
        (l := fun z => z⁻¹) (contDiffOn_id.inv fun _ hz => hz)
    refine ⟨hr,((hi.pair h).map (fun z => z.1 • z.2) (by fun_prop)).replace ?_⟩
    filter_upwards [h.cont.eventually (isClosed_singleton.isOpen_compl.eventually_mem hn)] with y hy
    exact (m.dir_eq hy).symm
  rintro ⟨hr,hd⟩
  apply ((hr.pair hd).map (fun z => z.1 • z.2) (by fun_prop)).replace
  exact Eventually.of_forall fun y => congrArg Subtype.val (m.pack_dir (p y))

lemma spinGerm (hu : Germ x (fun y => (u y).val)) (hv : Germ x (fun y => (v y).val))
    (hp : ContinuousAt p x) :
    Germ x (fun y => (p y).val) ↔ Germ x (fun y => (m.spin (u y) (v y) (p y)).val) := by
  have hc : ContinuousAt (fun y => (p y).val) x := continuousAt_subtype_val.comp hp
  by_cases hn : (p x).val = 0
  · have hh : ‖(p x).val‖ < 1/2 := by simp [hn]
    have he : (fun y => (m.spin (u y) (v y) (p y)).val) =ᶠ[𝓝 x] (fun y => (p y).val) := by
      filter_upwards [hc.norm.eventually (gt_mem_nhds hh)] with y hy
      exact congrArg Subtype.val (m.spinCore _ _ hy.le)
    exact ⟨fun h => h.replace he.symm,fun h => h.replace he⟩
  have hn' : (m.spin (u x) (v x) (p x)).val ≠ 0 := norm_ne_zero_iff.mp
    (by rw [m.spinNorm];exact norm_ne_zero_iff.mpr hn)
  rw [m.polar hn,m.polar (p := fun y => m.spin (u y) (v y) (p y)) hn']
  simp only [m.spinNorm]
  apply and_congr_right
  intro hr
  have ht : Germ x (fun y => (time (u y) (p y)).val) :=
    (hu.pair hr).map (fun z => z.1 * Real.smoothTransition (4*z.2-2))
      (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)))
  have he : (fun y => (m.dir (m.spin (u y) (v y) (p y))).val) =ᶠ[𝓝 x]
      (fun y => (m.act (time (u y) (p y)) (v y) (m.dir (p y))).val) := by
    filter_upwards [hc.eventually (isClosed_singleton.isOpen_compl.eventually_mem hn)] with y hy
    exact congrArg Subtype.val (m.dir_pack hy _)
  exact (m.actGerm ht hv (m.dirCont hp hn)).trans
    ⟨fun h => h.replace he.symm,fun h => h.replace he⟩
end Tests

attribute [local instance] Radial.sphereCompact Radial.ballCompact
def fiberHomeo {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : Disk q → X → X) (hb : ∀ z, Function.Bijective (f z))
    (hc : Continuous (fun p : X × Disk q => f p.2 p.1)) : X × Disk q ≃ₜ X × Disk q := by
  let g := fun p : X × Disk q => (f p.2 p.1,p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ h
      have hw : z = w := congrArg Prod.snd h
      subst w
      exact Prod.ext ((hb z).1 (congrArg Prod.fst h)) rfl
    · rintro ⟨x,z⟩
      obtain ⟨y,hy⟩ := (hb z).2 x
      exact ⟨(y,z),Prod.ext hy rfl⟩
  let e := Equiv.ofBijective g hg
  have he : Continuous e := hc.prodMk continuous_snd
  exact he.homeoOfEquivCompactToT2

def foot : Wall (k+1) q ≃ₜ Wall (k+1) q :=
  fiberHomeo (m.act t) (m.actBij t) (continuous_iff_continuousAt.mpr fun _ =>
    m.actCont (T := fun _ => t) continuousAt_const continuousAt_snd continuousAt_fst)

def block : Handle (k+1) q ≃ₜ Handle (k+1) q :=
  fiberHomeo (m.spin t) (m.spinBij t) (continuous_iff_continuousAt.mpr fun _ =>
    m.spinCont (T := fun _ => t) continuousAt_const continuousAt_snd continuousAt_fst)

lemma constTime {n} {s : Set (Euclidean n)} (x : s) :
    Germ x (fun _ => t.val) :=
  ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,EventuallyEq.rfl⟩

lemma footSmooth (p : Wall (k+1) q) :
    matchesAt (wallPlots (k+1) q) (wallPlots (k+1) q) (m.foot t) p := by
  intro n s f x _
  change Germ x (fun y => ((f y).1.val,(f y).2.val)) ↔
    Germ x (fun y => ((m.act t (f y).2 (f y).1).val,(f y).2.val))
  constructor
  · intro h
    have hc : ContinuousAt (fun y => (f y).1) x := IsInducing.subtypeVal.continuousAt_iff.mpr h.fst.cont
    exact ((m.actGerm (u := fun _ => t) (v := fun y => (f y).2) (constTime t x)
      h.snd hc).mp h.fst).pair h.snd
  intro h
  have hc : ContinuousAt (m.foot t ∘ f) x :=
    (IsInducing.subtypeVal.continuousAt_iff.mpr h.fst.cont).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.snd.cont)
  have hf := ((m.foot t).comp_continuousAt_iff f x).mp hc
  exact ((m.actGerm (u := fun _ => t) (v := fun y => (f y).2) (constTime t x)
    h.snd hf.fst).mpr h.fst).pair h.snd

lemma blockSmooth (p : Handle (k+1) q) :
    matchesAt (handlePlots (k+1) q) (handlePlots (k+1) q) (m.block t) p := by
  intro n s f x _
  change Germ x (fun y => ((f y).1.val,(f y).2.val)) ↔
    Germ x (fun y => ((m.spin t (f y).2 (f y).1).val,(f y).2.val))
  constructor
  · intro h
    have hc : ContinuousAt (fun y => (f y).1) x := IsInducing.subtypeVal.continuousAt_iff.mpr h.fst.cont
    exact ((m.spinGerm (u := fun _ => t) (v := fun y => (f y).2) (constTime t x)
      h.snd hc).mp h.fst).pair h.snd
  intro h
  have hc : ContinuousAt (m.block t ∘ f) x :=
    (IsInducing.subtypeVal.continuousAt_iff.mpr h.fst.cont).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.snd.cont)
  have hf := ((m.block t).comp_continuousAt_iff f x).mp hc
  exact ((m.spinGerm (u := fun _ => t) (v := fun y => (f y).2) (constTime t x)
    h.snd hf.fst).mpr h.fst).pair h.snd

def changeAt : Change (k+1) q where
  block := m.block t
  foot := m.foot t
  blockSmooth := m.blockSmooth t
  footSmooth := m.footSmooth t
  onWall p := Prod.ext (m.spinSphere t p.2 p.1) rfl
  onFree _ := Iff.rfl

theorem extendsOver : Extension m.changeAt := by
  refine ⟨fun p => Prod.ext (m.spinZero _ _) rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ h => Prod.ext (m.spinCore _ _ h) rfl,?_⟩
  intro n s f x h
  have hg : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := h
  have hc : ContinuousAt (fun y => (f y).2.1) x :=
    IsInducing.subtypeVal.continuousAt_iff.mpr hg.snd.fst.cont
  exact ((m.spinGerm (u := fun y => (f y).1) (v := fun y => (f y).2.2) hg.fst
    hg.snd.snd hc).mp hg.snd.fst).pair hg.snd.snd

end Motion

theorem realize : Realization k q := by
  intro e he D K hd hk hs hoff h0 r _ _ hb
  let m : Motion k q := ⟨e,he,D,hd,K,hk,hs,hoff,h0,r,hb⟩
  refine ⟨m.changeAt,m.extendsOver,?_⟩
  intro t z
  refine ⟨?_,fun w hw => Prod.ext (m.outside t z hw) rfl⟩
  intro x hx
  refine ⟨(m.shiftMem t z).mpr hx,?_⟩
  change m.act t z (m.e.symm x) = m.e.symm (m.shift t z x)
  rw [m.inside t z (m.e.map_target hx),m.e.right_inv hx]
end HandleExtension

theorem assemble (B : Replacement a M) (F : Framing M (k+1) q)
    (c : OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k))
    (b : OpenPartialHomeomorph (HandleData.Sphere (q+1)) (V q))
    (X : V k → V k) (hl : LocalForm B F c b X) (hr : Realization k q) :
    ∃ (e : OpenPartialHomeomorph (HandleData.Sphere (k+1)) (V k))
      (P U : V k × V q → V k) (Y G : V k × V q → V q)
      (r : ℝ) (R : unitInterval → Change (k+1) q) (D : V k × V q → V k),
    Chart e ∧ e.symm 0 = c.symm 0 ∧
    (∀ᶠ u in 𝓝 (0 : V k), e (c.symm u) = X u) ∧
    NearSmooth P ∧ NearSmooth Y ∧ NearSmooth U ∧ NearSmooth G ∧
    P 0 = 0 ∧ Y 0 = 0 ∧ U 0 = 0 ∧ G 0 = 0 ∧
    (∀ᶠ p in 𝓝 (0 : V k × V q),
      F.a (e.symm p.1,disk p.2) = B.insert (b.symm (Y p),disk (P p)) ∧
      P (p.1,0) = p.1 ∧ P (U p,p.2) = p.1 ∧ G p = Y (U p,p.2)) ∧
    Function.Bijective (fderiv ℝ (fun z => G (0,z)) 0) ∧
    0 < r ∧ r ≤ 1 ∧ RadialPath F (fun _ => r) ∧ Extension R ∧
    ContDiff ℝ ∞ D ∧
    (∀ t : unitInterval, ∀ z : Disk q,
      (∀ x, ‖fderiv ℝ (fun w => D (w,(t.val*r) • z.val)) x‖ < 1) ∧
      (∀ x ∈ e.target, x + D (x,(t.val*r) • z.val) ∈ e.target ∧
        ((R t).foot (e.symm x,z)).1 = e.symm (x + D (x,(t.val*r) • z.val))) ∧
      (∀ w ∉ e.source, (R t).foot (w,z) = (w,z))) ∧
    (∀ᶠ x in 𝓝 (0 : V k), ∀ z : Disk q,
      (∀ t : unitInterval, x + D (x,(t.val*r) • z.val) = U (x,(t.val*r) • z.val)) ∧
      F.a (((R 1).foot (e.symm x,z)).1,disk (r • z.val)) =
        B.insert (b.symm (G (x,r • z.val)),disk x))
    := by
  obtain ⟨e,P,Y,he,he0,hex,h,hp0,hy0,heq,hp,hi⟩ := hl
  obtain ⟨W,ho,hw,ht⟩ := h
  have hP : NearSmooth P := ⟨W,ho,hw,ht.fst⟩
  have hY : NearSmooth Y := ⟨W,ho,hw,ht.snd⟩
  obtain ⟨U,hu,hu0,hu',huP⟩ := solve P hP hp
  have hg := angular P Y U ⟨W,ho,hw,ht⟩ hi hu hu0 huP
  let J := fun p : V k × V q => (U p,p.2)
  have hj0 : J 0 = 0 := Prod.ext hu0 rfl
  obtain ⟨Ω,hv,hv0,hU⟩ := hu
  have hj : ContDiffOn ℝ ∞ J Ω := hU.prodMk contDiffOn_snd
  have hc : ContinuousAt J 0 := (hj.contDiffAt (hv.mem_nhds hv0)).continuousAt
  have hG : NearSmooth (Y ∘ J) :=
    ⟨Ω ∩ J ⁻¹' W,hj.continuousOn.isOpen_inter_preimage hv ho,⟨hv0,show J 0 ∈ W by rwa [hj0]⟩,
      ht.snd.comp (hj.mono inter_subset_left) (fun _ h => h.2)⟩
  obtain ⟨D,K,hd,hk,hke,hoff,hd0,hdu⟩ :=
    cutoff U ⟨Ω,hv,hv0,hU⟩ hu' (e.open_target.mem_nhds he.1)
  have hsmall := small D hd hk hoff hd0
  have htend : Tendsto J (𝓝 0) (𝓝 0) := by simpa only [hj0] using hc.tendsto
  have hev := hdu.and (huP.and ((htend.eventually heq).and
    ((continuous_snd.tendsto (0 : V k × V q)).eventually hsmall)))
  obtain ⟨r,hr0,hr1,hx⟩ := uniformDisk hev
  have hb := fun (t : unitInterval) (z : Disk q) => (hx.self_of_nhds z t).2.2.2
  obtain ⟨R,hR,hfoot⟩ := hr e he D K hd hk hke hoff hd0 r hr0 hr1 hb
  refine ⟨e,P,U,Y,Y ∘ J,r,R,D,he,he0,hex,hP,hY,⟨Ω,hv,hv0,hU⟩,hG,hp0,hy0,hu0,
    (congrArg Y hj0).trans hy0,?_,hg,hr0,hr1,shrinkAttachment F r hr0 hr1,hR,hd,?_,?_⟩
  · filter_upwards [heq, (continuous_fst.tendsto (0 : V k × V q)).eventually hp,huP]
      with p h1 h2 h3
    exact ⟨h1,h2,h3,rfl⟩
  · exact fun t z => ⟨fun x => lt_trans (hb t z x) (by norm_num),hfoot t z⟩
  · filter_upwards [hx,e.open_target.mem_nhds he.1] with x hx' hxe
    intro z
    refine ⟨fun t => (hx' z t).1,?_⟩
    have h1 := (hfoot 1 z).1 x hxe
    have h2 := hx' z 1
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul] at h1 h2
    rw [h1.2,h2.1]
    have h3 : F.a (e.symm (U (x,r • z.val)),disk (r • z.val)) =
        B.insert (b.symm (Y (J (x,r • z.val))),disk (P (U (x,r • z.val),r • z.val))) :=
      h2.2.2.1
    rw [show P (U (x,r • z.val),r • z.val) = x from h2.2.1] at h3
    exact h3

end JointTopology.Surgery.CrossingProof

namespace JointTopology.Surgery
open CrossingProof
universe u

/-- Normalization of the upper framing at the transverse crossing
in the free face of the lower handle (TOP02 6-A1). -/
theorem crossingChart : Crossing.crossingType.{u} := by
  intro d k q L M a B F _ _ c b hc hb X hx he hz _ hd
  exact assemble B F c b X (localForm B F hc hb hx he hz hd) realize

end JointTopology.Surgery

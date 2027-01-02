import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideProductInterior
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Product
open JointTopology HandleData MorseData Set Topology SmoothManifolds Filter RegularSlab
  MaximalFlowData TangentBundleData VectorFieldData VectorFields Collars ModelData
universe u
namespace Interior
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {B : TangentBundleStructure S} {X : SmoothField B} {F : CurveFamily M}
    {a c : ℝ} {f : M → ℝ}

variable (H : IsMaximalFamily X F)
include H

lemma travel (speed : ∀ p t, t ∈ (F.interval p).carrier →
      HasDerivAt (fun r => f (F.curve p r)) 1 t)
    (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier) :
    f (F.curve p t) = f p + t := by
  have hd (s) (hs : s ∈ (F.interval p).carrier) :
      HasDerivAt (fun r => f (F.curve p r) - r) 0 s := by
    have h := (speed p s hs).sub (hasDerivAt_id' s)
    rw [sub_self] at h
    exact h
  have he := (F.interval p).ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := fun r => f (F.curve p r) - r)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen (F.interval p).isOpen hs, (hd s hs).hasFDerivAt.fderiv]
      simp) ht (H p).1
  simpa [(H p).2.1, sub_eq_iff_eq_add] using he

lemma reach (speed : ∀ p t, t ∈ (F.interval p).carrier →
      HasDerivAt (fun r => f (F.curve p r)) 1 t)
    (K : Set M) (hk : IsCompact K)
    (side : ∀ p ∈ slab f a c, p ∉ K → ∀ t ∈ Icc a c,
      t - f p ∈ (F.interval p).carrier)
    (p : M) (hp : p ∈ slab f a c) (t : ℝ) (ht : t ∈ Icc a c) :
    t - f p ∈ (F.interval p).carrier := by
  obtain ⟨δ,hd,hδ⟩ := (Flow.continuation X F H K hk).1
  let J := Icc (a - f p) (c - f p)
  let A := J ∩ (F.interval p).carrier
  have hcl : IsClosed A := by
    apply isClosed_of_closure_subset
    intro r hr
    have hj : r ∈ J := closure_minimal (show A ⊆ J from inter_subset_left) isClosed_Icc hr
    refine ⟨hj,?_⟩
    obtain ⟨s,hs,hst⟩ := ((mem_closure_iff_frequently.mp hr).and_eventually
      (Ioo_mem_nhds (show r - δ < r by linarith) (show r < r + δ by linarith))).exists
    by_cases h : F.curve p s ∈ K
    · obtain ⟨hr',hl⟩ := hδ p s hs.2 h
      exact (F.interval p).ordConnected.out hl hr'
        (show r ∈ Icc (s-δ) (s+δ) from ⟨by linarith [hst.2],by linarith [hst.1]⟩)
    have e := travel H speed p hs.2
    have hm := side (F.curve p s)
      (show f (F.curve p s) ∈ Icc a c from ⟨by linarith [hs.1.1],by linarith [hs.1.2]⟩)
      h (f p + r) ⟨by linarith [hj.1],by linarith [hj.2]⟩
    rw [(Flow.flow.2.2.1 S B X F H p s hs.2).1] at hm
    change s + (f p + r - f (F.curve p s)) ∈ (F.interval p).carrier at hm
    rwa [show s + (f p + r - f (F.curve p s)) = r by linarith] at hm
  have h0 : (0 : ℝ) ∈ A := ⟨⟨sub_nonpos.mpr hp.1,sub_nonneg.mpr hp.2⟩,(H p).1⟩
  have hj : t - f p ∈ J := ⟨sub_le_sub_right ht.1 _,sub_le_sub_right ht.2 _⟩
  by_contra hn
  obtain ⟨r,hr,hi,hnr⟩ := isPreconnected_Icc (α := ℝ)
    (a := a-f p) (b := c-f p) _ _ (F.interval p).isOpen hcl.isOpen_compl
    (fun r hr => or_iff_not_imp_left.mpr fun h h' => h h'.2)
    ⟨0,h0⟩ ⟨_,hj,fun h => hn h.2⟩
  exact hnr ⟨hr,hi⟩

lemma product (ac : a < c) (hf : IsSmoothReal S f)
    (speed : ∀ p t, t ∈ (F.interval p).carrier →
      HasDerivAt (fun r => f (F.curve p r)) 1 t)
    (all : ∀ p ∈ slab f a c, ∀ t ∈ Icc a c, t - f p ∈ (F.interval p).carrier) :
    ∃ P : (level f a × Icc a c) ≃ₜ slab f a c,
      (∀ w, f (P w).val = w.2.val) ∧
      (∀ w, (P w).val = F.curve w.1.val (w.2.val - a)) ∧
      ∀ w, matchesAt (pair (restricted S (level f a)) (ambient Subtype.val))
        (restricted S (slab f a c)) P w := by
  have fw' (w : level f a × Icc a c) : w.2.val - a ∈ (F.interval w.1.val).carrier := by
    have e : f w.1.val = a := w.1.property
    simpa only [e] using all w.1.val (show f w.1.val ∈ Icc a c by rw [e]; exact left_mem_Icc.mpr ac.le)
      w.2.val w.2.property
  have eq (w : level f a × Icc a c) : f (F.curve w.1.val (w.2.val-a)) = w.2.val := by
    rw [travel H speed _ (fw' w),show f w.1.val = a from w.1.property]; ring
  have back (p : slab f a c) := all p.val p.property a (left_mem_Icc.mpr ac.le)
  have rev (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
      F.curve (F.curve p t) (-t) = p := by
    rw [(Flow.flow.2.2.1 S B X F H p t ht).2 _ (by simpa using (H p).1),add_neg_cancel,(H p).2.1]
  have sm := (Flow.flow.2.1 S B X F H).2
  let P : (level f a × Icc a c) ≃ₜ slab f a c := {
    toFun w := ⟨_,show f (F.curve w.1.val (w.2.val-a)) ∈ Icc a c from (eq w).symm ▸ w.2.property⟩
    invFun p := (⟨F.curve p.val (a-f p.val),show f _ = a by rw [travel H speed _ (back p)]; ring⟩,
      ⟨f p.val,p.property⟩)
    left_inv w := by
      apply Prod.ext <;> apply Subtype.ext
      · dsimp only
        rw [eq w,← neg_sub w.2.val a,rev _ _ (fw' w)]
      · exact eq w
    right_inv p := by
      apply Subtype.ext
      dsimp only
      rw [← neg_sub a (f p.val),rev _ _ (back p)]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro w
      exact (sm _ (fw' w)).1.comp (f := fun z : level f a × Icc a c => (z.2.val-a,z.1.val))
        (by fun_prop)
    continuous_invFun := by
      have cf := (scalarContinuous hf).comp (continuous_subtype_val (p := fun x => x ∈ slab f a c))
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (cf.subtype_mk _)
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (sm _ (back p)).1.comp (f := fun z : slab f a c => (a-f z.val,z.val))
        ((continuous_const.sub cf).prodMk continuous_subtype_val).continuousAt }
  have height (w : level f a × Icc a c) : f (P w).val = w.2.val := eq w
  have fw (w : level f a × Icc a c) : (P w).val = F.curve w.1.val (w.2.val-a) := rfl
  have bw (w : level f a × Icc a c) :
      w.1.val = F.curve (P w).val (a - w.2.val) ∧
      FlowSmoothAt S F (a - w.2.val,(P w).val) := by
    have h := back (P w)
    rw [height] at h
    exact ⟨by rw [fw,← neg_sub w.2.val a,rev _ _ (fw' w)],sm _ h⟩
  refine ⟨P,height,fw,?_⟩
  intro w d s g x _
  constructor
  · rintro ⟨hg,ht⟩
    obtain ⟨U,hU,hu,G,hG,eg⟩ := ht
    change charts S s (fun y => (P (g y)).val) x
    simp_rw [fw]
    apply flowPlot (t := fun y => (g y).2.val - a) (g := fun y => (g y).1.val)
      _ hg (sm _ (fw' (g x)))
    exact ⟨U,hU,hu,fun z => G z - a,hG.sub contDiffOn_const,
      eg.mono fun _ eq => congrArg (· - a) eq⟩
  · intro hg
    change charts S s (fun y => (P (g y)).val) x at hg
    have ht : ambient id s (fun y => (g y).2.val) x := by
      have hh := scalarPlot hf hg
      simp only [Function.comp_def,height] at hh
      exact hh
    refine ⟨?_,ht⟩
    change charts S s (fun y => (g y).1.val) x
    have eq : (fun y => (g y).1.val) =
        (fun y => F.curve (P (g y)).val (a - (g y).2.val)) := funext fun y => (bw (g y)).1
    rw [eq]
    apply flowPlot (t := fun y => a - (g y).2.val) _ hg (bw (g x)).2
    obtain ⟨U,hU,hu,G,hG,eg⟩ := ht
    exact ⟨U,hU,hu,fun z => a - G z,contDiffOn_const.sub hG,
      eg.mono fun _ e => congrArg (a - ·) e⟩

open VectorFields Collars
omit H

local notation "E" => ModelData.Euclidean
local notation "infOrd" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

/-- A variation need only be smooth near time zero. -/
structure Variation (S : Manifold n .euclidean M) where
  A : M → ℝ → M
  zero : ∀ p, A p 0 = p
  plot : ∀ {k : ℕ} {s : Set (E k)} {x : s} {g : s → M} {t : s → ℝ},
    charts S s g x → ambient id s t x → t x = 0 → charts S s (fun y => A (g y) (t y)) x

variable (V : Variation S)
lemma variationSmooth (v : GlobalSmooth S) (p : M) :
    ContDiffAt ℝ infOrd (v.val ∘ V.A p) 0 ∧
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val
      (fun q => deriv (v.val ∘ V.A q) 0) p := by
  obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 p
  let L : E (n+1) ≃L[ℝ] E n × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean,Module.finrank_prod])
  let b := (e p).val
  let i := fun z : E (n+1) => (⟨z,mem_univ _⟩ : (univ : Set (E (n+1))))
  let x := i (L.symm (b,0))
  let g := fun y : (univ : Set (E (n+1))) => e.symm ⟨(L y.val).1,mem_univ _⟩
  let t := fun y : (univ : Set (E (n+1))) => (L y.val).2
  have ex : (⟨(L x.val).1,mem_univ _⟩ : ModelData.ModelSpace n .euclidean) = e p :=
    Subtype.ext (by simp [x,i,b])
  have gx : g x = p := by unfold g; rw [ex,e.left_inv hp]
  have cg : charts S _ g x := by
    apply (DGlue.testChart S he _ g x (gx.symm ▸ hp)).mpr
    have h := e.map_source hp
    rw [← ex] at h
    have ct : Continuous (fun y : (univ : Set (E (n+1))) =>
        (⟨(L y.val).1,mem_univ _⟩ : ModelData.ModelSpace n .euclidean)) :=
      ((L.continuous.comp continuous_subtype_val).fst).subtype_mk _
    refine ⟨(e.continuousAt_symm h).comp ct.continuousAt,univ,isOpen_univ,mem_univ _,
      fun z => (L z).1,L.contDiff.fst.contDiffOn,?_⟩
    filter_upwards [ct.continuousAt.eventually (e.open_target.mem_nhds h)] with y hy
    exact congrArg Subtype.val (e.right_inv hy).symm
  have ht : ambient id _ t x := ⟨univ,isOpen_univ,mem_univ _,fun z => (L z).2,
    L.contDiff.snd.contDiffOn,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨U,o,m,G,hG,eg⟩ := scalarPlot ((mem_globalSmoothAlgebra_iff S _).mp v.property)
    (V.plot cg ht (by simp [t,x,i]))
  let W := L.symm ⁻¹' U
  let R := G ∘ L.symm
  have hw : IsOpen W := o.preimage L.symm.continuous
  have hr : ContDiffOn ℝ infOrd R W := hG.comp L.symm.contDiff.contDiffOn (fun _ h => h)
  have near : ∀ᶠ q in 𝓝 p, (e q).val ∈ (fun z => (z,(0:ℝ))) ⁻¹' W ∧
      R ∘ (fun r => ((e q).val,r)) =ᶠ[𝓝 (0:ℝ)] v.val ∘ V.A q := by
    have cc : ContinuousAt (fun z : M × ℝ => ((e z.1).val,z.2)) (p,0) :=
      (continuousAt_subtype_val.comp ((e.continuousAt hp).comp continuousAt_fst)).prodMk_nhds
        continuousAt_snd
    have ci : Continuous i := continuous_id.subtype_mk _
    have h := ((ci.continuousAt.comp (L.symm.continuousAt.comp cc))).eventually eg
    rw [nhds_prod_eq] at h
    filter_upwards [h.curry, e.open_source.mem_nhds hp,
      (cc.comp (f := fun q => (q,0)) (by fun_prop)).eventually (hw.mem_nhds (show (b,0) ∈ W from m))]
      with q hq hs hu
    refine ⟨hu,?_⟩
    filter_upwards [hq] with r er
    change R ((e q).val,r) = v.val (V.A (g (i (L.symm ((e q).val,r)))) (t (i (L.symm ((e q).val,r))))) at er
    simpa [g,i,t,Function.comp_def,e.left_inv hs] using er
  have line (z : E n) : ContDiff ℝ infOrd (fun r : ℝ => (z,r)) := by fun_prop
  refine ⟨((hr.contDiffAt (hw.mem_nhds (show (b,0) ∈ W from m))).comp 0
    (line b).contDiffAt).congr_of_eventuallyEq near.self_of_nhds.2.symm,?_⟩
  apply scalarContDiffAt_of_chart S.smoothStructure.property.1 he hp
  let j := fun z : E n => (z,(0:ℝ))
  have cj : ContDiff ℝ infOrd j := by unfold j; fun_prop
  refine ⟨j ⁻¹' W,hw.preimage cj.continuous,m,fun z => fderiv ℝ R (j z) (0,1),
    ((hr.fderiv_of_isOpen hw (m := infOrd) (by simp)).comp cj.contDiffOn
      (show MapsTo j (j ⁻¹' W) W from fun _ h => h)).clm_apply contDiffOn_const,?_⟩
  filter_upwards [near] with q hq
  rw [← hq.2.deriv_eq]
  exact ((hr.contDiffAt (hw.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 ((hasDerivAt_const (0:ℝ) (e q).val).prodMk (hasDerivAt_id' 0)) |>.deriv.symm

lemma derivative (v : GlobalSmooth S) (p : M) :
    HasDerivAt (v.val ∘ V.A p) (deriv (v.val ∘ V.A p) 0) 0 :=
  ((variationSmooth V v p).1.differentiableAt (by simp)).hasDerivAt

def differentiation : RealDerivation S where
  toFun v := ⟨fun p => deriv (v.val ∘ V.A p) 0,
    (mem_globalSmoothAlgebra_iff S _).mpr (fun p => (variationSmooth V v p).2)⟩
  map_add' v w := by
    apply Subtype.ext
    funext p
    exact ((derivative V v p).add (derivative V w p)).deriv
  map_smul' c v := by
    apply Subtype.ext
    funext p
    exact ((derivative V v p).const_smul c).deriv
  map_one_eq_zero' := by
    apply Subtype.ext
    funext p
    exact deriv_const (0:ℝ) (1:ℝ)
  leibniz' v w := by
    apply Subtype.ext
    funext p
    change deriv ((v.val ∘ V.A p) * (w.val ∘ V.A p)) 0 =
      v.val p * deriv (w.val ∘ V.A p) 0 + w.val p * deriv (v.val ∘ V.A p) 0
    rw [((derivative V v p).mul (derivative V w p)).deriv,Function.comp_apply,
      Function.comp_apply,V.zero]
    ring

def blend (χ : GlobalSmooth S) (X : SmoothField B) : RealDerivation S :=
  differentiation V + (1 - χ) • derivationOfField S B X

lemma unit (χ u : GlobalSmooth S) (hu : ∀ p, action u p (X.val p) = 1)
    (hv : ∀ p, HasDerivAt (u.val ∘ V.A p) (χ.val p) 0) (p : M) :
    action u p ((fieldOfDerivation S B (blend V χ X)).val p) = 1 := by
  change (_ : TangentSpace S p).val (globalToGerm S p u) = 1
  rw [← fieldOfDerivation_represents S B (blend V χ X) p u _ rfl]
  change deriv (u.val ∘ V.A p) 0 + (1 - χ.val p) * action u p (X.val p) = 1
  rw [(hv p).deriv,hu]; ring

lemma integral (χ : GlobalSmooth S) (X : SmoothField B) {I : Set ℝ} (o : IsOpen I)
    (γ : ℝ → M) (cg : ContinuousOn γ I) (one : ∀ t ∈ I, χ.val (γ t) = 1)
    (shift : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, V.A (γ t) (s-t) = γ s) :
    IntegralCurveData.IsIntegralCurveOn (fieldOfDerivation S B (blend V χ X)) I γ := by
  refine ⟨cg,?_⟩
  intro t ht e he hm
  obtain ⟨U,hU,hu,_,g,hg,hc⟩ := coefficients_of_represents S B _ _
    (fieldOfDerivation_represents S B (blend V χ X)) e he _ hm
  have eq (i : Fin n) :
      ((g i).val ∘ V.A (γ t)) ∘ (fun s => s-t) =ᶠ[𝓝 t] fun s => (e (γ s)).val i := by
    filter_upwards [shift t ht,(cg.continuousAt (o.mem_nhds ht)).eventually (hU.mem_nhds hu)]
      with s hs h
    simp only [Function.comp_apply,hs]
    exact hg i h
  constructor
  · apply contDiffAt_pi.mpr
    intro i
    have h := (variationSmooth V (g i) (γ t)).1
    rw [← sub_self t] at h
    exact (h.comp t (f := fun s => s-t) (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq (eq i).symm
  · apply hasDerivAt_pi.mpr
    intro i
    rw [hc _ hu i]
    change HasDerivAt _ (deriv ((g i).val ∘ V.A (γ t)) 0 +
      (1 - χ.val (γ t)) * (derivationOfField S B X (g i)).val (γ t)) t
    rw [one _ ht, sub_self,zero_mul,add_zero]
    have h := derivative V (g i) (γ t)
    have d : HasDerivAt ((g i).val ∘ V.A (γ t)) (deriv ((g i).val ∘ V.A (γ t)) 0) (t-t) :=
      by rwa [sub_self]
    have dh := d.comp t (h := fun s => s-t) ((hasDerivAt_id' t).sub_const t)
    rw [mul_one] at dh
    exact dh.congr_of_eventuallyEq (eq i).symm


variable {d : ℕ} {C : Region.{u} d} {U : Set C.W.X}
  {R : Manifold (d+1) .euclidean U} {g : C.W.X → ℝ} {w : Radius}
abbrev strip (C : Region.{u} d) (w : Radius) :=
  C.side '' {q | q.1.2.val < w.val}

lemma stripOpen (C : Region.{u} d) (w : Radius) : IsOpen (strip C w) :=
  C.chart.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

def clamp := projIcc (0:ℝ) 1 zero_le_one

lemma clamp_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : (clamp t).val = t := by
  unfold clamp
  rw [projIcc_of_mem _ h]

def liftAt {Y : Type*} {T : Set Y} (p : T) (y : Y) : T := by
  classical
  exact if h : y ∈ T then ⟨y,h⟩ else p

lemma lift_eq {Y : Type*} {T : Set Y} (p : T) {y : Y} (h : y ∈ T) :
    (liftAt p y).val = y := by simp [liftAt,h]

def slide (χ : U → ℝ) (p : U) (r : ℝ) : U := by
  classical
  exact if h : p.val ∈ range C.side then
    liftAt p (C.side (h.choose.1,clamp (h.choose.2.val + r * χ p))) else p

lemma slide_eq (χ : U → ℝ) (p : U) (r : ℝ)
    (q : (C.S.X × Radius) × unitInterval) (h : C.side q = p.val)
    (hu : C.side (q.1, clamp (q.2.val + r * χ p)) ∈ U) :
    (slide (C := C) χ p r).val = C.side (q.1,clamp (q.2.val + r * χ p)) := by
  have hm : p.val ∈ range C.side := ⟨q,h⟩
  unfold slide
  rw [dite_eq_left hm,show hm.choose = q from C.chart.1.injective (hm.choose_spec.trans h.symm)]
  exact lift_eq p hu

lemma slide_fixed (χ : U → ℝ) (p : U) (r : ℝ) (h : r * χ p = 0) :
    slide (C := C) χ p r = p := by
  by_cases hm : p.val ∈ range C.side
  · obtain ⟨q,hq⟩ := hm
    have e : clamp (q.2.val + r * χ p) = q.2 :=
      Subtype.ext (by rw [h,add_zero,clamp_val q.2.property])
    apply Subtype.ext
    rw [slide_eq χ p r q hq,e]
    · exact hq
    · rw [e]; exact hq.symm ▸ p.property
  · simp [slide,hm]

def Tests (R : Manifold (d+1) .euclidean U) : Prop :=
  ∀ {k : ℕ} (s : Set (E k)) (b : s → U) (x : s),
    charts R s b x ↔ restricted C.W.smooth U s b x

lemma slidePlot (ho : IsOpen U) (tests : Tests (C := C) R)
    (χ : GlobalSmooth R)
    (hs : ∀ p ∈ ModelData.sectionSupport χ.val, ∃ q, C.side q = p.val ∧ q.2.val ∈ Ioo (0:ℝ) 1)
    {k : ℕ} {s : Set (E k)} {x : s} {b : s → U} {t : s → ℝ}
    (hb : charts R s b x) (ht : ambient id s t x) (hz : t x = 0) :
    charts R s (fun y => slide (C := C) χ.val (b y) (t y)) x := by
  classical
  by_cases h : b x ∈ ModelData.sectionSupport χ.val
  case neg =>
    apply (DGlue.chartsCongr R (g := b) ?_).mpr hb
    filter_upwards [hb.1.eventually (isClosed_closure.isOpen_compl.mem_nhds h)] with y hy
    have he : χ.val (b y) = 0 := by by_contra hn; exact hy (subset_closure hn)
    exact slide_fixed _ _ _ (by rw [he,mul_zero])
  obtain ⟨q,hq,hv⟩ := hs (b x) h
  let : Nonempty ((C.S.X × Radius) × unitInterval) := ⟨q⟩
  let j := Function.invFun C.side ∘ Subtype.val ∘ b
  have cb := (tests s b x).mp hb
  have eq : C.side ∘ j =ᶠ[𝓝 x] Subtype.val ∘ b := by
    filter_upwards [cb.1.eventually (C.chart.1.isOpen_range.mem_nhds (show (b x).val ∈ range C.side
      from ⟨q,hq⟩))] with y hy
    exact Function.invFun_eq hy
  have hj := (C.chart.2 (j x) k s j x rfl).mpr ((DGlue.chartsCongr _ eq).mpr cb)
  let r := fun y => (j y).2.val + t y * χ.val (b y)
  have hr : ambient id s r x := by
    obtain ⟨A,oA,mA,G,hG,eG⟩ := hj.2
    obtain ⟨B,oB,mB,T,hT,eT⟩ := ht
    obtain ⟨D,oD,mD,Z,hZ,eZ⟩ := scalarPlot ((mem_globalSmoothAlgebra_iff R _).mp χ.property) hb
    refine ⟨A ∩ (B ∩ D),oA.inter (oB.inter oD),⟨mA,mB,mD⟩,fun z => G z + T z * Z z,
      (hG.mono inter_subset_left).add ((hT.mono (fun _ h => h.2.1)).mul
        (hZ.mono (fun _ h => h.2.2))),?_⟩
    filter_upwards [eG,eT,eZ] with y hy ht' hz'
    exact congrArg₂ (· + ·) hy (congrArg₂ (· * ·) ht' hz')
  have ex : j x = q := C.chart.1.injective (eq.eq_of_nhds.trans hq.symm)
  have rx : r x = q.2.val := by simp [r,hz,ex]
  let z := fun y => ((j y).1,clamp (r y))
  have cz : charts C.W.smooth s (C.side ∘ z) x := by
    apply (C.chart.2 _ k s z x rfl).mp
    refine ⟨hj.1,?_⟩
    obtain ⟨A,oA,mA,G,hG,eG⟩ := hr
    have cr : ContinuousAt r x :=
      ((hG.continuousOn.continuousAt (oA.mem_nhds mA)).comp continuousAt_subtype_val).congr eG
    refine ⟨A,oA,mA,G,hG,?_⟩
    filter_upwards [eG,cr.eventually (isOpen_Ioo.mem_nhds (rx.symm ▸ hv : r x ∈ Ioo (0:ℝ) 1))]
      with y hy h'
    exact hy.trans (clamp_val (Ioo_subset_Icc_self h')).symm
  have zx : z x = q := Prod.ext (show (j x).1 = q.1 from congrArg Prod.fst ex) (Subtype.ext (by
    change (clamp (r x)).val = q.2.val
    rw [rx,clamp_val q.2.property]))
  apply (tests _ _ _).mpr
  apply (DGlue.chartsCongr _ (g := C.side ∘ z) ?_).mpr cz
  have um : (C.side ∘ z) x ∈ U := by rw [Function.comp_apply,zx,hq]; exact (b x).property
  filter_upwards [eq,cz.1.eventually (ho.mem_nhds um)] with y hy hu
  exact slide_eq _ _ _ (j y) hy hu

lemma margin {D : Set ℝ} (o : IsOpen D) (ac : a < c) (h : Icc a c ⊆ D) :
    ∃ l r, l < a ∧ c < r ∧ Ioo l r ⊆ D := by
  obtain ⟨l,u,ha,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (h (left_mem_Icc.mpr ac.le)))
  obtain ⟨v,r,hc,h''⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (h (right_mem_Icc.mpr ac.le)))
  refine ⟨l,r,ha.1,hc.2,?_⟩
  intro t ht
  rcases le_or_gt a t with ht'|ht'
  · rcases le_or_gt t c with hl|hl
    · exact h ⟨ht',hl⟩
    · exact h'' ⟨hc.1.trans hl,ht.2⟩
  · exact h' ⟨ht.1,ht'.trans ha.2⟩

lemma sideFlow (ho : IsOpen U) (ac : a < c)
    (χ : GlobalSmooth R) (V : Variation R) (eq : V.A = slide (C := C) χ.val)
    {B : TangentBundleStructure R} (X : SmoothField B) {F : CurveFamily U}
    (H : IsMaximalFamily (fieldOfDerivation R B (blend V χ X)) F)
    (p : C.S.X × Radius)
    (one : ∀ y : U, ∀ v : unitInterval, C.side (p,v) = y.val → χ.val y = 1)
    (inside : ∀ t ∈ Icc a c, t ∈ Ioo (0:ℝ) 1 ∧ C.side (p,clamp t) ∈ U)
    (y : U) (v : unitInterval) (ey : C.side (p,v) = y.val) (hv : v.val ∈ Icc a c) :
    ∀ t ∈ Icc a c, t - v.val ∈ (F.interval y).carrier ∧
      (F.curve y (t-v.val)).val = C.side (p,clamp t) := by
  let b := fun t => C.side (p,clamp t)
  have cb : Continuous b := C.chart.1.continuous.comp
    (continuous_const.prodMk (show Continuous clamp from continuous_projIcc))
  obtain ⟨l,r,hl,hr,sub⟩ := margin (isOpen_Ioo.inter (ho.preimage cb)) ac inside
  let J : D13Unified.OpenTimeInterval := {
    carrier := Ioo (l-v.val) (r-v.val)
    nonempty := ⟨0,sub_neg.mpr (hl.trans_le hv.1),sub_pos.mpr (hv.2.trans_lt hr)⟩
    ordConnected := ordConnected_Ioo
    isOpen := isOpen_Ioo }
  have h0 : 0 ∈ J.carrier := ⟨sub_neg.mpr (hl.trans_le hv.1),sub_pos.mpr (hv.2.trans_lt hr)⟩
  let γ := fun s => liftAt y (b (s+v.val))
  have inJ (s) (hs : s ∈ J.carrier) : s + v.val ∈ Ioo (0:ℝ) 1 ∧ b (s+v.val) ∈ U :=
    sub ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have val (s) (hs : s ∈ J.carrier) : (γ s).val = b (s+v.val) := lift_eq _ (inJ s hs).2
  have start : γ 0 = y := by
    apply Subtype.ext
    rw [val _ h0,zero_add]
    exact (congrArg (fun w => C.side (p,w)) (Subtype.ext (clamp_val v.property))).trans ey
  have cont : ContinuousOn γ J.carrier := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (cb.comp (continuous_id'.add continuous_const)).continuousAt.congr
      (show (fun s => b (s+v.val)) =ᶠ[𝓝 t] Subtype.val ∘ γ from
        (J.isOpen.eventually_mem ht).mono fun s hs => (val s hs).symm)
  have hχ (s) (hs : s ∈ J.carrier) : χ.val (γ s) = 1 := one _ _ (val _ hs).symm
  have sol := integral V χ X J.isOpen γ cont hχ (by
    intro t ht
    filter_upwards [J.isOpen.mem_nhds ht] with s hs
    apply Subtype.ext
    rw [eq,val s hs]
    have he : (clamp (t+v.val)).val + (s-t) * χ.val (γ t) = s+v.val := by
      rw [hχ _ ht,clamp_val (Ioo_subset_Icc_self (inJ t ht).1)]; ring
    have hu : b ((clamp (t+v.val)).val + (s-t) * χ.val (γ t)) ∈ U := he.symm ▸ (inJ s hs).2
    exact (slide_eq χ.val _ _ (p,clamp (t+v.val)) (val t ht).symm hu).trans (congrArg b he))
  obtain ⟨dom,agree⟩ := (H y).2.2.2 J γ h0 start sol
  intro t ht
  have h : t-v.val ∈ J.carrier :=
    ⟨sub_lt_sub_right (hl.trans_le ht.1) _,sub_lt_sub_right (ht.2.trans_lt hr) _⟩
  refine ⟨dom h,?_⟩
  rw [agree h,val _ h,sub_add_cancel]

def Prescribed (C : Region.{u} d) (g : C.W.X → ℝ) (w : Radius) : Prop :=
  ∀ p : C.S.X × Radius, p.2.val < w.val → ∀ v : unitInterval, g (C.side (p,v)) = v.val

lemma variationExists (ho : IsOpen U) (tests : Tests (C := C) R)
    (bounds : MapsTo g U (Ioo 0 1)) (side : Prescribed C g w) :
    ∃ (r : Radius) (χ : GlobalSmooth R) (V : Variation R),
      r.val ≤ w.val ∧ V.A = slide (C := C) χ.val ∧
      (∀ p : U, p.val ∈ strip C r → χ.val p = 1) ∧
      ∀ p : U, HasDerivAt ((g ∘ Subtype.val) ∘ V.A p) (χ.val p) 0 := by
  let _ := TopologicalManifold.locallyCompactSpace C.W.smooth.topologicalManifold
  obtain ⟨K,hK,hsub⟩ := exists_compact_superset (C.compact w)
  obtain ⟨r,hr⟩ := C.escape K hK
  let O : Set U := Subtype.val ⁻¹' strip C w
  let A : Set U := Subtype.val ⁻¹' (interior K)ᶜ
  have ao : A ⊆ O := fun _ h => by_contra fun hn => h (hsub hn)
  obtain ⟨b,hb,_,⟨_,_,m,e⟩,supp⟩ := exists_smooth_cutoff R A O
    (isOpen_interior.isClosed_compl.preimage continuous_subtype_val)
    ((stripOpen C w).preimage continuous_subtype_val) ao
  let χ : GlobalSmooth R := ⟨b,(mem_globalSmoothAlgebra_iff R _).mpr hb⟩
  have hs : ∀ p ∈ ModelData.sectionSupport χ.val, ∃ q, C.side q = p.val ∧
      q.2.val ∈ Ioo (0:ℝ) 1 := by
    intro p hp
    obtain ⟨q,hq,h⟩ := supp hp
    exact ⟨q,h,(show g p.val = q.2.val from h ▸ side q.1 hq q.2) ▸ bounds p.property⟩
  let V : Variation R := ⟨slide (C := C) χ.val,
    fun p => slide_fixed _ _ _ (zero_mul _),slidePlot ho tests χ hs⟩
  refine ⟨min r w,χ,V,min_le_right _ _,rfl,?_,?_⟩
  · rintro p ⟨q,hq,he⟩
    apply e
    apply m
    exact fun h => hr q (lt_of_lt_of_le hq (min_le_left _ _))
      (he.symm ▸ interior_subset h)
  intro p
  by_cases h : p.val ∈ strip C w
  · obtain ⟨q,hq,h⟩ := h
    have he : g p.val = q.2.val := h ▸ side q.1 hq q.2
    have hv : q.2.val ∈ Ioo (0:ℝ) 1 := he ▸ bounds p.property
    let t := fun s : ℝ => q.2.val + s * χ.val p
    have ct : Continuous t := by unfold t; fun_prop
    have tz : t 0 = q.2.val := by simp [t]
    let z := fun s => C.side (q.1,clamp (t s))
    have cz : Continuous z := C.chart.1.continuous.comp (continuous_const.prodMk
      ((show Continuous clamp from continuous_projIcc).comp ct))
    have zm : z 0 ∈ U := by
      have hc : clamp (t 0) = q.2 := Subtype.ext (by rw [tz,clamp_val q.2.property])
      unfold z
      rw [hc]; exact h.symm ▸ p.property
    have hd : HasDerivAt t (χ.val p) 0 := by
      have hd' := ((hasDerivAt_id' (0:ℝ)).mul_const (χ.val p)).const_add q.2.val
      rw [one_mul] at hd'
      exact hd'
    apply hd.congr_of_eventuallyEq
    filter_upwards [cz.continuousAt.eventually (ho.mem_nhds zm),
      ct.continuousAt.eventually (isOpen_Ioo.mem_nhds (show t 0 ∈ Ioo (0:ℝ) 1 from tz.symm ▸ hv))]
      with s hu hi
    change g (slide (C := C) χ.val p s).val = t s
    rw [slide_eq χ.val p s q h hu,side _ hq]
    exact clamp_val (Ioo_subset_Icc_self hi)
  · have hz : χ.val p = 0 := by
      by_contra hn
      exact h (supp (subset_closure hn))
    rw [hz]
    apply (hasDerivAt_const (0:ℝ) (g p.val)).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => congrArg (g ∘ Subtype.val)
      (slide_fixed χ.val p s (by rw [hz,mul_zero]))

lemma build (ha : 0 < a) (ac : a < c) (hc : c < 1)
    (hg : IsSmoothReal C.W.smooth g) (side : Prescribed C g w)
    (ho : IsOpen U) (sub : slab g a c ⊆ U) (bounds : MapsTo g U (Ioo 0 1))
    (tests : Tests (C := C) R) (smooth : IsSmoothReal R (g ∘ Subtype.val))
    (reg : ∀ p, ¬ IsCritical R (g ∘ Subtype.val) p) :
    ∃ j : level g a × Icc a c → C.W.X, InteriorSpec.Band C g (level g a) a c j := by
  obtain ⟨r,χ,V,le,eq,one,hv⟩ := variationExists ho tests bounds side
  let u : GlobalSmooth R := ⟨_,(mem_globalSmoothAlgebra_iff R _).mpr smooth⟩
  obtain ⟨B⟩ := TangentBundle.exists_bundle R
  obtain ⟨X,hX⟩ := unitField B u reg
  let Y := fieldOfDerivation R B (blend V χ X)
  obtain ⟨F,H⟩ := Flow.flow.1 R B Y
  have speed := speedOfUnit H u (unit V χ u hX hv)
  have ride (p : C.S.X × Radius) (hp : p.2.val < r.val) (y : U) (v : unitInterval)
      (ey : C.side (p,v) = y.val) (hv' : v.val ∈ Icc a c) :=
    sideFlow ho ac χ V eq X H p
      (fun z t h => one z ⟨(p,t),hp,h⟩)
      (by
        intro t ht
        have t01 : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le ht.1,ht.2.trans_lt hc⟩
        refine ⟨t01,sub ?_⟩
        change g (C.side (p,clamp t)) ∈ Icc a c
        rw [side _ (hp.trans_le le),clamp_val (Ioo_subset_Icc_self t01)]
        exact ht) y v ey hv'
  let K := (slab g a c) ∩ (strip C r)ᶜ
  have hk : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → C.W.X) by
      rw [Subtype.range_val]; exact fun _ h => sub h.1)]
    exact (C.compact r).inter_left (isClosed_Icc.preimage (scalarContinuous hg))
  have all := reach (a := a) (c := c) H speed _ hk (by
    intro y hy hn t ht
    have mem : y.val ∈ strip C r := by
      by_contra h
      exact hn ⟨hy,h⟩
    obtain ⟨⟨p,v⟩,hp,ey⟩ := mem
    have he : u.val y = v.val := by
      change g y.val = v.val
      rw [← ey,side p (lt_of_lt_of_le hp le)]
    change u.val y ∈ Icc a c at hy
    rw [he] at hy ⊢
    exact (ride p hp y v ey hy t ht).1)
  obtain ⟨P,height,fw,plots⟩ := product H ac smooth speed all
  have lo : level g a ⊆ U := by
    intro x hx
    apply sub
    change g x ∈ Icc a c
    rw [show g x = a from hx]
    exact left_mem_Icc.mpr ac.le
  let L := shrink U (level g a) lo
  let Q := (L.prodCongr (Homeomorph.refl (Icc a c))).trans
    (P.trans (shrink U (slab g a c) sub).symm)
  refine ⟨Subtype.val ∘ Q,IsEmbedding.subtypeVal.comp Q.isEmbedding,?_,?_,
    fun x t => height (L x,t),r,?_⟩
  · rw [Function.Surjective.range_comp Q.surjective,Subtype.range_val]
  · intro z k s b x _
    let j := fun y => (L (b y).1,(b y).2)
    have h := plots (j x) k s j x rfl
    simp only [pair,restricted] at h
    rw [tests,tests] at h
    exact h
  intro p hp
  let v₀ : unitInterval := ⟨a,ha.le,(ac.trans hc).le⟩
  let x : level g a := ⟨C.side (p,v₀),side p (hp.trans_le le) v₀⟩
  refine ⟨x,?_⟩
  intro t v e
  change (P (L x,t)).val.val = C.side (p,v)
  rw [fw]
  have hr := (ride p hp (L x).val v₀ rfl (left_mem_Icc.mpr ac.le) t.val t.property).2
  have ev : clamp t.val = v := Subtype.ext (by rw [e,clamp_val v.property])
  rw [ev] at hr
  exact hr

end Interior

theorem interiorBand : InteriorSpec.interiorType.{u} := by
  intro d C g a c ha ac hc hg reg dis side
  obtain ⟨w,hw⟩ := side
  let U := ({p | ¬ IsCritical C.W.smooth g p} ∩ (boundary C.W.smooth)ᶜ) ∩ g ⁻¹' Ioo 0 1
  have ho : IsOpen U := ((regularOpen hg).inter
    (isClosed_intrinsicBoundary C.W.smooth).isOpen_compl).inter
      (isOpen_Ioo.preimage (scalarContinuous hg))
  have sub : slab g a c ⊆ U := fun p hp =>
    ⟨⟨reg p hp,Set.disjoint_left.mp dis hp⟩,ha.trans_le hp.1,hp.2.trans_lt hc⟩
  obtain ⟨R,sm,hr,tests⟩ := regularDomain hg U ho
    (Set.disjoint_left.mpr fun _ hp h => hp.1.2 h) (fun _ h => h.1.1)
  exact Interior.build (C := C) (w := w) ha ac hc hg hw ho sub (fun _ h => h.2) tests sm hr

end IndexGeometry.TOP08.SideMorse.Product

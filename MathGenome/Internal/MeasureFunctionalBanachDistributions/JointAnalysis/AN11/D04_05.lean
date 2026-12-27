import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.OpenVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SectionGlue

noncomputable section
open TopologicalSpace Set P102.U4
open scoped ContDiff Distributions Matrix Classical
namespace JointAnalysis.AN11.ManifoldKernel
open ManifoldTestsSpec FrameChangeSpec SectionGlue ManifoldKernelSpec
open JointAnalysis.AN07 (splitCoords productOpen pullTest)
universe u
variable {A D : Atlas} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {B : Transitions A R} {C : Transitions D S} {a b : ℕ}

lemma external_bundle (hb : IsBundle B) (hc : IsBundle C) : IsBundle (external B C) := by
  refine ⟨?_,?_,?_⟩
  · intro i p h
    ext ⟨r,s⟩ ⟨t,u⟩
    simp [external,hb.1 _ _ h.1,hc.1 _ _ h.2,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro i j k p hi hj hk
    ext r s
    simp only [Matrix.mul_apply,external,Matrix.of_apply,Fintype.sum_prod_type]
    rw [← hb.2.1 _ _ _ _ hi.1 hj.1 hk.1, ← hc.2.1 _ _ _ _ hi.2 hj.2 hk.2]
    simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    ring
  · intro i j p hi hj r s
    exact ((hb.2.2 _ _ _ hi.1 hj.1 r.1 s.1).comp
      (A.chart i.1 p.1,D.chart i.2 p.2) contDiffAt_fst).mul
      ((hc.2.2 _ _ _ hi.2 hj.2 r.2 s.2).comp
      (A.chart i.1 p.1,D.chart i.2 p.2) contDiffAt_snd)

def target (A : Atlas) (i : A.I) : Opens A.X :=
  ⟨(A.chart i).target,(A.chart i).open_target⟩

variable (e : Space a ≃L[ℝ] A.X) (d : Space b ≃L[ℝ] D.X)

def region (A : Atlas) {a : ℕ} (e : Space a ≃L[ℝ] A.X) (i : A.I) : Opens (Space a) :=
  ⟨e ⁻¹' (A.chart i).target,(A.chart i).open_target.preimage e.continuous⟩

def injectLocal (hb : IsBundle B) (i : A.I) :
    Local (target A i) R →L[ℂ] tests B := by
  let L := insertTest (D := B) (j := i) (U := target A i) hb (Subset.refl _)
  let : ContinuousSMul ℝ (tests B) := ⟨by
    have h := (Complex.continuous_ofReal.comp
      (continuous_fst : Continuous (Prod.fst : ℝ × tests B → ℝ))).smul continuous_snd
    exact h.congr fun p => Complex.coe_smul p.1 p.2⟩
  refine ⟨L,(TestFunction.continuous_iff_continuous_comp L).2 fun K hk => ?_⟩
  have ht : (K : Set A.X) ⊆ (A.chart i).target := hk
  let C : Compacts A.M := ⟨(A.chart i).symm '' (K : Set A.X),
    K.isCompact.image_of_continuousOn ((A.chart i).continuousOn_symm.mono ht)⟩
  let u : 𝓓_{K}(A.X,R → ℂ) → step B C := fun f =>
    ⟨L (TestFunction.ofSupportedIn hk f),
     fun p hp => FrameChange.extend_support (fun x hx => f.zero_on_compl hx) hp⟩
  have h : Continuous u := FrameChange.continuous_step_of_joint fun j _ hx =>
    FrameChange.extend_joint hb ht (fun f x h => f.zero_on_compl h) (FrameChange.joint_fixed K) hx
  have hi : Continuous (step B C).subtype := by
    rw [continuous_iff_coinduced_le]
    exact le_sInf fun t ht => ht.1 C
  exact hi.comp h

def put (hb : IsBundle B) (i : A.I) (r : R) :
    TestSpace ℂ (region A e i) →L[ℂ] tests B :=
  (injectLocal hb i).comp ((TestFunction.postcompCLM
    (ContinuousLinearMap.single ℂ (fun _ : R => ℂ) r)).comp
    (pullTest ℂ e.symm fun x h => by
      change e (e.symm x) ∈ (A.chart i).target at h
      rw [e.apply_symm_apply] at h
      exact h))

lemma put_apply (hb : IsBundle B) (i : A.I) (r : R)
    (f : TestSpace ℂ (region A e i)) (j : A.I) (p : A.M) (t : R) :
    (put e hb i r f).val j p t =
      if p ∈ (A.chart j).source ∧ p ∈ (A.chart i).source then
        B i j p t r * f (e.symm (A.chart i p)) else 0 := by
  change FrameChange.extend B i (fun x => Pi.single r (f (e.symm x))) j p t = _
  unfold FrameChange.extend
  split
  · rw [Matrix.mulVec_single]; rfl
  · rfl

structure Weight (A : Atlas) (i : A.I) where
  w : A.M → ℝ
  sub : tsupport w ⊆ (A.chart i).source
  smooth : ∀ x ∈ (A.chart i).target, ContDiffAt ℝ ∞ (w ∘ (A.chart i).symm) x

def Active {A : Atlas} (w : ∀ i, Weight A i) (K : Compacts A.M) (s : Finset A.I) : Prop :=
  (∀ i, i ∉ s → ∀ p ∈ K, (w i).w p = 0) ∧
  ∀ p ∈ K, ∑ i ∈ s, (w i).w p = 1

lemma weights (A : Atlas) : ∃ w : ∀ i, Weight A i, ∀ K, ∃ s, Active w K s := by
  obtain ⟨w,hl,hw,hs,hd⟩ := SectionGlue.partition A (fun i => (A.chart i).source)
    (fun i => (A.chart i).open_source) A.cover
  refine ⟨fun i => ⟨w i,hw i,hd i i⟩,fun K => ?_⟩
  let t := hl.finite_nonempty_inter_compact K.isCompact
  refine ⟨t.toFinset,fun i hi p hp => by_contra fun hn =>
    hi (t.mem_toFinset.mpr ⟨p,hn,hp⟩),fun p hp => ?_⟩
  exact (finsum_eq_sum_of_support_subset (fun i => w i p)
    (s := t.toFinset) (fun i hi => t.mem_toFinset.mpr ⟨p,hi,hp⟩)).symm.trans (hs p)

def paired {i : A.I} {j : D.I} (w : Weight A i) (v : Weight D j) :
    Weight (productAtlas A D) (i,j) where
  w p := w.w p.1 * v.w p.2
  sub := by
    have h : tsupport (fun p : A.M × D.M => w.w p.1 * v.w p.2) ⊆
        tsupport w.w ×ˢ tsupport v.w :=
      closure_minimal (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        ((isClosed_tsupport _).prod (isClosed_tsupport _))
    exact fun p hp => ⟨w.sub (h hp).1,v.sub (h hp).2⟩
  smooth x hx := ((w.smooth _ hx.1).comp (x.1,x.2) contDiffAt_fst).mul
    ((v.smooth _ hx.2).comp (x.1,x.2) contDiffAt_snd)

omit [DecidableEq R] in
lemma cuts (B : Transitions A R) {i : A.I} (w : Weight A i) (r : R) :
    ∃ P : tests B →ₗ[ℂ] TestSpace ℂ (region A e i),
      (∀ f x, P f x = weight A i w.w (e x) • localColumn f.val i (e x) r) ∧
      ∀ K, Continuous (P ∘ (step B K).subtype) := by
  obtain ⟨P,hP,hc⟩ := makeCut (D := B) (j := i) (U := target A i) (Subset.refl _)
    (w := w.w) (fun p hp => ⟨w.sub hp,(A.chart i).map_source (w.sub hp)⟩) w.smooth
  let L : Local (target A i) R →L[ℂ] TestSpace ℂ (region A e i) :=
    (pullTest ℂ e (U := target A i) fun _ h => h).comp
      (TestFunction.postcompCLM (ContinuousLinearMap.proj (R := ℂ) r))
  exact ⟨L.toLinearMap.comp P,fun f x => congrFun (hP f (e x)) r,
    fun K => L.continuous.comp (hc K)⟩

def cut (B : Transitions A R) {i : A.I} (w : Weight A i) (r : R) :=
  (cuts e B w r).choose

omit [DecidableEq R] in
lemma cut_apply {i : A.I} (w : Weight A i) (r : R) (f : tests B) x :
    cut e B w r f x = weight A i w.w (e x) • localColumn f.val i (e x) r :=
  (cuts e B w r).choose_spec.1 f x

omit [DecidableEq R] in
lemma cut_zero {i : A.I} (w : Weight A i) (r : R) {K : Compacts A.M}
    (f : step B K) (hz : ∀ p ∈ K, w.w p = 0) : cut e B w r f.val = 0 := by
  apply TestFunction.ext
  intro x
  rw [cut_apply]
  change _ = (0 : ℂ)
  unfold weight localColumn
  by_cases h : (A.chart i).symm (e x) ∈ K
  · simp [indicator, hz _ h]
  · simp [f.property _ h i]

lemma recover (hb : IsBundle B) {w : ∀ i, Weight A i} {K : Compacts A.M}
    {s : Finset A.I} (hs : Active w K s) (f : step B K) :
    ∑ i ∈ s, ∑ r, put e hb i r (cut e B (w i) r f.val) = f.val := by
  apply Subtype.ext
  funext j p t
  let ev : tests B →ₗ[ℂ] ℂ := {
    toFun g := g.val j p t
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change ev _ = f.val.val j p t
  simp only [map_sum]
  have h (i : A.I) : ∑ r, ev (put e hb i r (cut e B (w i) r f.val)) =
      (w i).w p • f.val.val j p t := by
    change ∑ r, (put e hb i r _).val j p t = _
    by_cases hj : p ∈ (A.chart j).source
    · by_cases hi : p ∈ (A.chart i).source
      · simp only [put_apply,hj,hi,and_self,ite_true,cut_apply,e.apply_symm_apply,
          weight,indicator_of_mem ((A.chart i).map_source hi),localColumn,Function.comp_apply,
          (A.chart i).left_inv hi]
        rw [f.val.property.2.2.1 i j p hi hj]
        simp only [Matrix.mulVec,dotProduct,Finset.smul_sum, mul_smul_comm]
      · have hz : (w i).w p = 0 := image_eq_zero_of_notMem_tsupport fun h => hi ((w i).sub h)
        simp [put_apply,hi,hz]
    · simp [put_apply,hj,f.val.property.1 j p hj]
  simp_rw [h]
  by_cases hp : p ∈ K
  · rw [← Finset.sum_smul,hs.2 p hp,one_smul]
  · simp [f.property p hp j]

def both (e : Space a ≃L[ℝ] A.X) (d : Space b ≃L[ℝ] D.X) : Space (a+b) ≃L[ℝ] (productAtlas A D).X :=
  (splitCoords a b).trans (e.prodCongr d)

lemma put_pair (hb : IsBundle B) (hc : IsBundle C) (i : A.I) (j : D.I) (r : R) (s : S)
    (f : TestSpace ℂ (region A e i)) (g : TestSpace ℂ (region D d j))
    (h : TestSpace ℂ (productOpen (region A e i) (region D d j)))
    (hh : ∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) :
    Elementary (put e hb i r f) (put d hc j s g)
      (put (both e d) (external_bundle hb hc) (i,j) (r,s) h) := by
  intro k l x y t u
  refine (put_apply (both e d) (external_bundle hb hc) (i,j) (r,s) h (k,l) (x,y) (t,u)).trans ?_
  rw [put_apply,put_apply]
  split
  next ht =>
    rw [ite_eq_left ⟨ht.1.1,ht.2.1⟩,ite_eq_left ⟨ht.1.2,ht.2.2⟩]
    change (B i k x t r * C j l y u s) * h ((splitCoords a b).symm (e.symm (A.chart i x),d.symm (D.chart j y))) = _
    rw [hh,ContinuousLinearEquiv.apply_symm_apply]
    ring
  next ht =>
    change ¬ ((x ∈ (A.chart k).source ∧ y ∈ (D.chart l).source) ∧ (x ∈ (A.chart i).source ∧ y ∈ (D.chart j).source)) at ht
    split_ifs <;> first | ring1 | tauto

omit [DecidableEq R] [DecidableEq S] in
lemma cut_pair {i : A.I} {j : D.I} (w : Weight A i) (v : Weight D j)
    (r : R) (s : S) {f : tests B} {g : tests C} {h : tests (external B C)}
    (hh : Elementary f g h) (z : Space (a+b)) :
    cut (both e d) (external B C) (paired w v) (r,s) h z =
      cut e B w r f (splitCoords a b z).1 * cut d C v s g (splitCoords a b z).2 := by
  refine (cut_apply (both e d) (paired w v) (r,s) h z).trans ?_
  rw [cut_apply,cut_apply]
  let x := e (splitCoords a b z).1
  let y := d (splitCoords a b z).2
  have hw : weight (productAtlas A D) (i,j) (paired w v).w (both e d z) =
      weight A i w.w x * weight D j v.w y := by
    unfold weight
    by_cases hx : x ∈ (A.chart i).target
    · by_cases hy : y ∈ (D.chart j).target
      · rw [indicator_of_mem (show both e d z ∈ ((productAtlas A D).chart (i,j)).target from ⟨hx,hy⟩),indicator_of_mem hx,indicator_of_mem hy]; rfl
      · rw [indicator_of_notMem (show both e d z ∉ ((productAtlas A D).chart (i,j)).target from fun h => hy h.2),indicator_of_notMem hy,mul_zero]
    · rw [indicator_of_notMem (show both e d z ∉ ((productAtlas A D).chart (i,j)).target from fun h => hx h.1),indicator_of_notMem hx,zero_mul]
  rw [hw]
  change _ • h.val (i,j) ((A.chart i).symm x,(D.chart j).symm y) (r,s) = _
  rw [hh]
  simp only [Complex.real_smul,Complex.ofReal_mul,localColumn,Function.comp_apply,x,y]
  ring

omit [DecidableEq R] [DecidableEq S] in
lemma elementary_exists (f : tests B) (g : tests C) :
    ∃ h, Elementary f g h := by
  let h : Columns (productAtlas A D) (R × S) :=
    fun i p r => f.val i.1 p.1 r.1 * g.val i.2 p.2 r.2
  refine ⟨⟨h,?_,?_,?_,?_⟩,fun _ _ _ _ _ _ => rfl⟩
  · intro i p hp
    funext r
    by_cases hi : p.1 ∈ (A.chart i.1).source
    · simp [h,g.property.1 _ _ (show p.2 ∉ (D.chart i.2).source from fun hj => hp ⟨hi,hj⟩)]
    · simp [h,f.property.1 _ _ hi]
  · intro i x hx
    apply contDiffAt_pi.mpr
    intro r
    exact (((contDiffAt_pi.mp (f.property.2.1 i.1 x.1 hx.1)) r.1).comp
      (x.1,x.2) contDiffAt_fst).mul
      (((contDiffAt_pi.mp (g.property.2.1 i.2 x.2 hx.2)) r.2).comp (x.1,x.2) contDiffAt_snd)
  · intro i j p hi hj
    funext r
    simp only [h,f.property.2.2.1 i.1 j.1 p.1 hi.1 hj.1,
      g.property.2.2.1 i.2 j.2 p.2 hi.2 hj.2, Matrix.mulVec,dotProduct,external,Matrix.of_apply,
      Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · obtain ⟨K,hK⟩ := f.property.2.2.2
    obtain ⟨L,hL⟩ := g.property.2.2.2
    refine ⟨⟨_,K.isCompact.prod L.isCompact⟩,fun p hp i => ?_⟩
    funext r
    by_cases hx : p.1 ∈ K
    · simp [h,hL _ (show p.2 ∉ L from fun hy => hp ⟨hx,hy⟩)]
    · simp [h,hK _ hx]

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]

omit [DecidableEq R] [T2Space E] [CompleteSpace E] in
lemma sumCuts (w : ∀ i, Weight A i) (hw : ∀ K, ∃ s, Active w K s)
    (T : ∀ i, R → TestSpace ℂ (region A e i) →L[ℂ] E) :
    ∃ L : tests B →L[ℂ] E, ∀ (K : Compacts A.M) (s : Finset A.I), Active w K s →
      ∀ f : step B K, L f.val = ∑ i ∈ s, ∑ r, T i r (cut e B (w i) r f.val) := by
  let P (i : A.I) : tests B →ₗ[ℂ] E :=
    ∑ r, (T i r).toLinearMap.comp (cut e B (w i) r)
  have pe (i : A.I) (f : tests B) : P i f = ∑ r, T i r (cut e B (w i) r f) := by
    simp [P,LinearMap.sum_apply]
  have sub (K : Compacts A.M) (s : Finset A.I) (hs : Active w K s) (f : step B K) :
      Function.support (fun i => P i f.val) ⊆ (s : Set A.I) := by
    intro i hi
    by_contra hn
    apply hi
    change P i f.val = 0
    rw [pe]
    exact Finset.sum_eq_zero fun r _ => by rw [cut_zero e (w i) r f (hs.1 i hn),map_zero]
  have fin (f : tests B) : Function.HasFiniteSupport (fun i => P i f) := by
    obtain ⟨K,hK⟩ := f.property.2.2.2
    obtain ⟨s,hs⟩ := hw K
    exact s.finite_toSet.subset (sub K s hs ⟨f,hK⟩)
  let L : tests B →ₗ[ℂ] E := {
    toFun f := ∑ᶠ i, P i f
    map_add' f g := by simp only [map_add]; exact finsum_add_distrib (fin f) (fin g)
    map_smul' c f := by simp only [map_smul,RingHom.id_apply]; exact (smul_finsum' c (fin f)).symm }
  have eq (K : Compacts A.M) (s : Finset A.I) (hs : Active w K s) (f : step B K) :
      L f.val = ∑ i ∈ s, ∑ r, T i r (cut e B (w i) r f.val) := by
    exact (finsum_eq_sum_of_support_subset _ (sub K s hs f)).trans
      (Finset.sum_congr rfl fun i _ => pe i f.val)
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars _ _ _
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  refine ⟨⟨L,continuousTests L ?_⟩,eq⟩
  intro K
  obtain ⟨s,hs⟩ := hw K
  exact (continuous_finsetSum s fun i _ => continuous_finsetSum Finset.univ fun r _ =>
    (T i r).continuous.comp ((cuts e B (w i) r).choose_spec.2 K)).congr fun f => (eq K s hs f).symm

def pairs (w : ∀ i, Weight A i) (v : ∀ j, Weight D j) :
    ∀ k, Weight (productAtlas A D) k := fun k => paired (w k.1) (v k.2)

lemma active_prod {w : ∀ i, Weight A i} {v : ∀ j, Weight D j}
    {K : Compacts A.M} {L : Compacts D.M} {s : Finset A.I} {t : Finset D.I}
    (hs : Active w K s) (ht : Active v L t) (M : Compacts (productAtlas A D).M)
    (hm : ∀ p ∈ M, p.1 ∈ K ∧ p.2 ∈ L) : Active (pairs w v) M (s ×ˢ t) := by
  constructor
  · rintro ⟨i,j⟩ hij p hp
    change (w i).w p.1 * (v j).w p.2 = 0
    by_cases hi : i ∈ s
    · rw [ht.1 j (fun hj => hij (Finset.mem_product.mpr ⟨hi,hj⟩)) _ (hm p hp).2,mul_zero]
    · rw [hs.1 i hi _ (hm p hp).1,zero_mul]
  · intro p hp
    change ∑ k ∈ s ×ˢ t, (w k.1).w p.1 * (v k.2).w p.2 = 1
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum,ht.2 _ (hm p hp).2,mul_one,hs.2 _ (hm p hp).1]

lemma localKernel (hb : IsBundle B) (hc : IsBundle C)
    (F : tests B →ₗ[ℂ] tests C →ₗ[ℂ] E)
    (hf : ∀ g, Continuous fun f => F f g) (hg : ∀ f, Continuous (F f))
    (i : A.I) (j : D.I) (r : R) (s : S) :
    ∃! T : TestSpace ℂ (productOpen (region A e i) (region D d j)) →L[ℂ] E,
      ∀ (f : TestSpace ℂ (region A e i)) (g : TestSpace ℂ (region D d j)) (h : TestSpace ℂ (productOpen (region A e i) (region D d j))), (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
        T h = F (put e hb i r f) (put d hc j s g) := by
  let L := put e hb i r
  let N := put d hc j s
  exact OpenKernel.existence ((F.comp L.toLinearMap).compl₂ N.toLinearMap)
    (fun g => (hf (N g)).comp L.continuous) (fun f => (hg (L f)).comp N.continuous)

def coords (A : Atlas) : Space (Module.finrank ℝ A.X) ≃L[ℝ] A.X :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Space])

/- Use the product of the two partitions. On each compact only a finite rectangle
   of charts contributes. The cuts of an elementary section are elementary,
   so the local kernel identities sum to the prescribed bilinear form.
   Conversely any representing map agrees on every scalar component by
   Euclidean uniqueness, and reconstruction then gives global equality. -/
set_option maxHeartbeats 1600000 in
theorem kernel : Kernel := by
  intro A D R S _ _ _ _ B C hb hc E _ _ _ _ _ _ _ F hf hg
  refine ⟨fun f g => elementary_exists f g,?_⟩
  let e := coords A
  let d := coords D
  obtain ⟨w,hw⟩ := weights A
  obtain ⟨v,hv⟩ := weights D
  have hp (M : Compacts (productAtlas A D).M) : ∃ u, Active (pairs w v) M u := by
    let K : Compacts A.M := ⟨_,M.isCompact.image (continuous_fst (X := A.M) (Y := D.M))⟩
    let L : Compacts D.M := ⟨_,M.isCompact.image (continuous_snd (X := A.M) (Y := D.M))⟩
    obtain ⟨s,hs⟩ := hw K
    obtain ⟨t,ht⟩ := hv L
    exact ⟨_,active_prod hs ht M fun p h => ⟨⟨p,h,rfl⟩,⟨p,h,rfl⟩⟩⟩
  let loc := localKernel e d hb hc F hf hg
  let T : ∀ k : (productAtlas A D).I, R × S →
      TestSpace ℂ (region (productAtlas A D) (both e d) k) →L[ℂ] E :=
    fun k r => (loc k.1 k.2 r.1 r.2).choose
  obtain ⟨L,hL⟩ := sumCuts (B := external B C) (both e d) (pairs w v) hp T
  refine ⟨L,?_,?_⟩
  · intro f g h hh
    obtain ⟨K,hK⟩ := f.property.2.2.2
    obtain ⟨N,hN⟩ := g.property.2.2.2
    obtain ⟨s,hs⟩ := hw K
    obtain ⟨t,ht⟩ := hv N
    let M : Compacts (productAtlas A D).M := ⟨_,K.isCompact.prod N.isCompact⟩
    have hm : h ∈ step (external B C) M := by
      rintro ⟨x,y⟩ hn ⟨i,j⟩
      funext r
      rw [hh]
      by_cases hx : x ∈ K
      · simp [hN y (fun hy => hn ⟨hx,hy⟩)]
      · simp [hK x hx]
    refine (hL M _ (active_prod hs ht M fun _ h => h) ⟨h,hm⟩).trans ?_
    let X (i : A.I) (r : R) := put e hb i r (cut e B (w i) r f)
    let Y (j : D.I) (u : S) := put d hc j u (cut d C (v j) u g)
    have ex : ∑ i ∈ s, ∑ r, X i r = f := recover e hb hs ⟨f,hK⟩
    have ey : ∑ j ∈ t, ∑ u, Y j u = g := recover d hc ht ⟨g,hN⟩
    have eq (i : A.I) (j : D.I) (r : R) (u : S) :
        T (i,j) (r,u) (cut (both e d) (external B C) (pairs w v (i,j)) (r,u) h) =
          F (X i r) (Y j u) :=
      (loc i j r u).choose_spec.1 _ _ _ (cut_pair e d (w i) (v j) r u hh)
    refine Eq.trans ?_ (congrArg₂ (fun p q => F p q) ex ey)
    change (∑ k ∈ s ×ˢ t, ∑ r, T k r (cut (both e d) (external B C) (pairs w v k) r h)) = _
    rw [Finset.sum_product]
    simp only [Fintype.sum_prod_type,map_sum F,LinearMap.sum_apply]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun u _ => eq i j r u
  · intro U hu
    have agree (k : (productAtlas A D).I) (r : R × S) :
        U.comp (put (both e d) (external_bundle hb hc) k r) = T k r := by
      apply (loc k.1 k.2 r.1 r.2).unique _ (loc k.1 k.2 r.1 r.2).choose_spec.1
      intro f g h hh
      exact hu _ _ _ (put_pair e d hb hc k.1 k.2 r.1 r.2 f g h hh)
    apply ContinuousLinearMap.ext
    intro h
    obtain ⟨M,hm⟩ := h.property.2.2.2
    obtain ⟨s,hs⟩ := hp M
    refine Eq.trans ?_ (hL M s hs ⟨h,hm⟩).symm
    refine (congrArg U (recover (both e d) (external_bundle hb hc) hs ⟨h,hm⟩)).symm.trans ?_
    simp only [map_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
      DFunLike.congr_fun (agree k r) _

end JointAnalysis.AN11.ManifoldKernel

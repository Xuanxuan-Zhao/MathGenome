import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandTubes
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open scoped Manifold ContDiff Topology Function
open Set Filter JointTopology.HandleData
namespace IndexGeometry.TOP08.BandTubes
open Geometry Surgery BandArcSpec BandTubeSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {M : Space} {q r n : ℕ} {I J K : Type}

def line (q r : ℕ) (t : unitInterval) : Coord q r := (t.val,0,0)

lemma compactLine : IsCompact (range (line q r)) :=
  isCompact_range (by unfold line; fun_prop)

lemma smallBox {P : Coord q r → Prop}
    (h : ∀ t, ∀ᶠ z in 𝓝 (line q r t), P z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ box q r δ, P z := by
  have sub : range (line q r) ⊆ interior {z | P z} := by
    rintro _ ⟨t,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨b,hb,hs⟩ := compactLine.exists_thickening_subset_open isOpen_interior sub
  filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
  rintro ⟨s,p,w⟩ ⟨⟨hl,hu⟩,hp,hw⟩
  apply interior_subset (hs _)
  let t : unitInterval := ⟨max 0 (min 1 s), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  refine Metric.mem_thickening_iff.mpr ⟨line q r t,mem_range_self _,?_⟩
  simp only [line,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
  refine ⟨?_,lt_trans hp hδ.2,lt_trans hw hδ.2⟩
  dsimp [t] 
  rcases le_total 1 s with h'|h'
  · rw [min_eq_left h',max_eq_right zero_le_one]
    constructor <;> linarith [hδ.2]
  rw [min_eq_right h']
  rcases le_total 0 s with h''|h''
  · rw [max_eq_right h'']
    constructor <;> linarith
  rw [max_eq_left h'']
  constructor <;> linarith [hδ.2]

lemma smallBall {X : Type} [MetricSpace X] {P : X → Prop} {x : X}
    (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ Metric.ball x δ, P z := by
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
  exact fun _ hz => hs (Metric.ball_subset_ball hδ.2.le hz)

variable {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

structure ProductGerm (k : Fin n) (ε : ℤˣ) extends Ends H k ε where
  f : Coord q r → M
  axis : ∀ t, f (line q r t) = H.arc k t
  reg : ∀ t, ∀ᶠ z in 𝓝 (line q r t),
    ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ f z ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model f z)
  localInj : ∀ t, ∃ U ∈ 𝓝 (line q r t), InjOn f U
  start : ∀ᶠ z in 𝓝 (line q r 0),
    Radial (H.L (.inr (.inl (j k)))) (left.e z.2.1) (src.e z.2.2) (a*z.1) (f z)
  finish : ∀ᶠ z in 𝓝 (line q r 1),
    Radial (H.L (.inl (i k))) (right.e z.2.1) (dst.e z.2.2)
      ((H.d k).val + b*(1-z.1)) (f z)

variable {H} {k : Fin n} {ε : ℤˣ} (G : ProductGerm H k ε)
include G

lemma injectiveBox : ∀ᶠ δ in 𝓝[>] (0:ℝ), InjOn G.f (box q r δ) := by
  have hi : InjOn G.f (range (line q r)) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
    rw [G.axis,G.axis] at h
    have eq : (⟨k,s⟩ : Σ _ : Fin n, unitInterval) = ⟨k,t⟩ := H.joint h
    exact congrArg (line q r) (congrArg (fun p : Σ _ : Fin n, unitInterval => p.2) eq)
  obtain ⟨U,ho,hs,hu⟩ := hi.exists_isOpen_superset compactLine (by
    rintro _ ⟨t,rfl⟩
    exact (G.reg t).self_of_nhds.1.continuousAt) (by
    rintro _ ⟨t,rfl⟩
    exact G.localInj t)
  filter_upwards [smallBox (P := fun z => z ∈ U) (fun t => ho.mem_nhds (hs (mem_range_self t)))]
    with δ hδ using hu.mono (fun _ hz => hδ _ hz)

lemma diskNear : ∀ᶠ p in 𝓝 (0 : V q), p ∈ G.left.e.source ∧ p ∈ G.right.e.source ∧
    G.left.e p ∈ H.U k ∧ G.right.e p ≠ y (i k) ∧
    (G.right.e p).val = G.change (G.left.e p).val := by
  have l := G.left.e.continuousAt G.left.zero
  have d := G.right.e.continuousAt G.right.zero
  have h : G.left.e 0 ∈ H.U k := G.left.base.symm ▸ (H.patches k).2.1
  have h' : G.right.e 0 ≠ y (i k) := G.right.base.symm ▸ H.away k
  filter_upwards [G.left.e.open_source.mem_nhds G.left.zero,
    G.right.e.open_source.mem_nhds G.right.zero,
    l ((H.patches k).1.mem_nhds h),d.eventually_ne h',G.matchDisk] with p a b c d e
  exact ⟨a,b,c,d,e⟩

lemma angularNear : ∀ᶠ w in 𝓝 (0 : V r), w ∈ G.src.e.source ∧ w ∈ G.dst.e.source ∧
    ∀ l, G.dst.e w = H.z l → k = l := by
  have h : ∀ᶠ w in 𝓝 (0 : V r), ∀ l, G.dst.e w = H.z l → k = l := by
    apply eventually_all.mpr
    intro l
    by_cases e : k = l
    · exact Eventually.of_forall fun _ _ => e
    have ne : G.dst.e 0 ≠ H.z l := G.dst.base.symm ▸ H.distinct.ne e
    filter_upwards [(G.dst.e.continuousAt G.dst.zero).eventually_ne ne] with w hw
    exact fun h => (hw h).elim
  filter_upwards [G.src.e.open_source.mem_nhds G.src.zero,
    G.dst.e.open_source.mem_nhds G.dst.zero,h] with w a b d using ⟨a,b,d⟩

lemma matchesBox : ∀ᶠ δ in 𝓝[>] (0:ℝ), Matches H k ε G.toEnds G.f δ := by
  filter_upwards [smallBall (diskNear G), smallBall (angularNear G),
    smallBall G.start, smallBall G.finish] with δ d a l h
  refine ⟨d,a,?_⟩
  rintro ⟨s,p,w⟩ ⟨⟨hl,hu⟩,hp,hw⟩
  constructor
  · intro hs
    apply l
    simp only [Metric.mem_ball,line,Prod.dist_eq,max_lt_iff,Real.dist_eq,
      show (0 : unitInterval).val = 0 from rfl,sub_zero,abs_lt]
    exact ⟨⟨hl,hs⟩,hp,hw⟩
  · intro hs
    apply h
    simp only [Metric.mem_ball,line,Prod.dist_eq,max_lt_iff,Real.dist_eq,
      show (1 : unitInterval).val = 1 from rfl,abs_lt]
    change 1 - δ < s at hs
    change s < 1 + δ at hu
    exact ⟨⟨by linarith,by linarith⟩,hp,hw⟩

lemma avoidsNear (t : unitInterval) (D : Set M) (hd : IsClosed D)
    (h : H.arc k t ∉ D) : ∀ᶠ z in 𝓝 (line q r t), G.f z ∉ D :=
  (G.reg t).self_of_nhds.1.continuousAt (hd.isOpen_compl.mem_nhds (by
    rw [G.axis]; exact h))

lemma footprintNear (t : unitInterval) (h : I ⊕ J ⊕ K) :
    ∀ᶠ z in 𝓝 (line q r t), G.f z ∈ range (Sum.elim T (Sum.elim A F) h).a →
      h = .inr (.inl (j k)) ∧ z.1 ≤ 0 := by
  let L := H.L (.inr (.inl (j k)))
  by_cases hmem : H.arc k t ∈ range (Sum.elim T (Sum.elim A F) h).a
  · have ht : t = 0 := Classical.byContradiction fun hn => H.clear k t hn h hmem
    subst t
    rw [Path.source] at hmem
    have eq : h = .inr (.inl (j k)) := by
      by_contra hn
      exact Set.disjoint_left.mp (H.separated hn) (subset_closure ((H.L h).inside hmem))
        (subset_closure (L.inside (mem_range_self _)))
    subst h
    have ha : Continuous (fun z : Coord q r => G.a*z.1) := by fun_prop
    have lt : G.a * (line q r 0).1 < L.depth := by simpa [line] using L.pos
    filter_upwards [G.start,ha.continuousAt.eventually (gt_mem_nhds lt)] with z hz hlt
    intro hm
    refine ⟨rfl,le_of_not_gt fun hp => ?_⟩
    obtain ⟨s,hs,he⟩ := hz
    rw [he] at hm
    exact (L.strip _ s (hs.symm ▸ mul_pos G.apos hp) (hs.le.trans hlt.le)).2 hm
  have : CompactSpace (D r) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (r+1)) 1
  filter_upwards [avoidsNear G t _ (isCompact_range
    (Sum.elim T (Sum.elim A F) h).embedding.continuous).isClosed hmem] with z hz
  exact fun hm => (hz hm).elim

lemma capNear (t : unitInterval) (l : Fin n) :
    ∀ᶠ z in 𝓝 (line q r t),
      G.f z ∈ annulus (H.L (.inl (i l))) (H.z l) (H.d l).val →
      k = l ∧ 1 ≤ z.1 ∧ z.2.2 = 0 := by
  by_cases hmem : H.arc k t ∈ annulus (H.L (.inl (i l))) (H.z l) (H.d l).val
  · obtain ⟨rfl,rfl⟩ := H.caps k t l hmem
    have h0 : ContinuousAt (fun z : Coord q r => z.2.2) (line q r 1) := by fun_prop
    filter_upwards [G.finish,h0 (G.dst.e.open_source.mem_nhds G.dst.zero)] with z hz hw
    rintro ⟨u,s,hs,e⟩
    obtain ⟨s',he',e'⟩ := hz
    have eq := (H.L (.inl (i k))).germ.patch.1.injective (e'.symm.trans e)
    have es : s' = s := congrArg Prod.snd eq
    have ew : G.dst.e z.2.2 = H.z k := congrArg (fun p => p.1.2) eq
    refine ⟨rfl,?_,G.dst.e.injOn hw G.dst.zero (ew.trans G.dst.base.symm)⟩
    rw [es] at he'
    by_contra! hn
    linarith [hs.2,mul_pos G.bpos (sub_pos.mpr hn)]
  have hc := BandArcs.compactAnnulus (H.L (.inl (i l))) (H.z l) (H.d l).val
    ⟨(H.small l).1.le,(H.small l).2.le⟩
  filter_upwards [avoidsNear G t _ hc.isClosed hmem] with z hz
  exact fun hm => (hz hm).elim

lemma clearBox [Finite I] [Finite J] [Finite K] :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Clear H k G.f δ := by
  unfold Clear
  apply smallBox
  intro t
  exact (eventually_all.mpr (footprintNear G t)).and (eventually_all.mpr (capNear G t))

omit G in
theorem assemble [Finite I] [Finite J] [Finite K] [CompactSpace M]
    {sign : Fin n → ℤˣ} (g : ∀ a, ProductGerm H a (sign a)) :
    Nonempty (BandTubeSpec.System H sign) := by
  have hd : Pairwise (Disjoint on fun a => range (H.arc a)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have eq : (⟨a,s⟩ : Σ _ : Fin n, unitInterval) = ⟨b,t⟩ := H.joint ht.symm
    exact hab (congrArg Sigma.fst eq)
  obtain ⟨U,hu,du⟩ := BandArcs.neighborhoods (fun a => range (H.arc a))
    (fun a => isCompact_range (H.arc a).continuous) hd
  have into (a : Fin n) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ box q r δ, (g a).f z ∈ U a := by
    apply smallBox
    intro t
    apply (g a |>.reg t).self_of_nhds.1.continuousAt
    exact (hu a).1.mem_nhds (by rw [(g a).axis]; exact (hu a).2 (mem_range_self _))
  have all := (eventually_all.mpr into).and ((eventually_all.mpr fun a =>
    smallBox (g a).reg).and ((eventually_all.mpr fun a => injectiveBox (g a)).and
    ((eventually_all.mpr fun a => matchesBox (g a)).and
      (eventually_all.mpr fun a => clearBox (g a)))))
  obtain ⟨δ,hδ,hU,reg,inj,mat,cl⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num))).and all).exists
  refine ⟨⟨δ,hδ,fun a => (g a).toEnds,fun a => (g a).f,fun a => (g a).axis,
    fun a z hz => (reg a z hz).1.contMDiffWithinAt,fun a z hz => (reg a z hz).2,
    inj,?_,mat,cl⟩⟩
  intro a b h
  apply (du h).mono
  · rintro _ ⟨z,hz,rfl⟩
    exact subset_closure (hU a z hz)
  · rintro _ ⟨z,hz,rfl⟩
    exact subset_closure (hU b z hz)

omit G
open private stereographic'_neg from Mathlib.Geometry.Manifold.Instances.Sphere

abbrev Orth (q : ℕ) := V (q+1) ≃ₗᵢ[ℝ] V (q+1)

def Move (u v : S q) (s : ℝ) : Prop :=
  ∃ R : Orth q, R u.val = v.val ∧ LinearMap.det R.toLinearEquiv.toLinearMap = s

lemma Move.trans {u v w : S q} {s t : ℝ} (f : Move u v s) (g : Move v w t) :
    Move u w (t*s) := by
  obtain ⟨R,hR,eR⟩ := f
  obtain ⟨L,hL,eL⟩ := g
  refine ⟨R.trans L,by rw [LinearIsometryEquiv.trans_apply,hR,hL],?_⟩
  rw [LinearIsometryEquiv.toLinearEquiv_trans,LinearEquiv.coe_trans,LinearMap.det_comp,eR,eL]

open scoped InnerProductSpace in
lemma reflectMove (u v : S q) (h : u ≠ v) : Move u v (-1) := by
  have hv : u.val - v.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  refine ⟨(ℝ ∙ (u.val - v.val))ᗮ.reflection,Submodule.reflection_sub (by
    rw [mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property]),?_⟩
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

lemma evenMove [Infinite (S q)] (u v : S q) : Move u v 1 := by
  classical
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset ({u,v} : Finset (S q))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  simpa using (reflectMove u w (Ne.symm hw.1)).trans (reflectMove w v hw.2)

lemma signedMove [Infinite (S q)] (u v : S q) (s : ℤˣ) : Move u v (-(s.val : ℝ)) := by
  classical
  rcases Int.units_eq_one_or s with rfl|rfl
  · obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset ({v} : Finset (S q))
    simpa using (evenMove u w).trans (reflectMove w v (by simpa using hw))
  · simpa using evenMove u v

def centered (u : S q) : DiskChart q u := by
  let : Fact (Module.finrank ℝ (V (q+1)) = q+1) := ⟨by simp [V]⟩
  let e := chartAt (V q) u
  have h : e u = 0 := by
    exact stereographic'_neg u
  have hu : u ∈ e.source := mem_chart_source _ _
  exact ⟨e.symm,h ▸ e.map_source hu,by rw [← h,e.left_inv hu],
    contMDiffOn_chart_symm,contMDiffOn_chart⟩

def turn (R : Orth q) : S q ≃ₜ S q where
  toFun u := ⟨R u.val,mem_sphere_zero_iff_norm.mpr
    ((R.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩
  invFun u := ⟨R.symm u.val,mem_sphere_zero_iff_norm.mpr
    ((R.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩
  left_inv _ := Subtype.ext (R.symm_apply_apply _)
  right_inv _ := Subtype.ext (R.apply_symm_apply _)
  continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma turnSmooth (R : Orth q) : ContMDiff 𝓘(ℝ,V q) 𝓘(ℝ,V q) ∞ (turn R) := by
  let : Fact (Module.finrank ℝ (V (q+1)) = q+1) := ⟨by simp [V]⟩
  exact (R.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := q))).codRestrict_sphere
    (fun u => (turn R u).property)

def turned {u v : S q} (C : DiskChart q u) (R : Orth q) (h : R u.val = v.val) :
    DiskChart q v where
  e := C.e.trans (turn R).toOpenPartialHomeomorph
  zero := ⟨C.zero,trivial⟩
  base := by
    change turn R (C.e 0) = v
    rw [C.base]
    exact Subtype.ext h
  smooth := (turnSmooth R).comp_contMDiffOn (C.smooth.mono (fun _ h => h.1))
  inverse := C.inverse.comp (turnSmooth R.symm).contMDiffOn (fun _ h => h.2)

lemma chooseEnds (H : BandArcSpec.System c T A F i j x y γ) (hq : 1 ≤ q)
    (k : Fin n) (s : ℤˣ) :
    ∃ E : Ends H k s,
      (∀ᶠ t in 𝓝 (0 : unitInterval),
        Radial (H.L (.inr (.inl (j k)))) (H.u k) (H.w k) (E.a*t.val) (H.arc k t)) ∧
      ∀ᶠ t in 𝓝 (1 : unitInterval),
        Radial (H.L (.inl (i k))) (H.v k) (H.z k)
          ((H.d k).val + E.b*(1-t.val)) (H.arc k t) := by
  let := BandArcs.sphereInfinite hq
  obtain ⟨R,hR,det⟩ := signedMove (H.u k) (H.v k) s
  obtain ⟨a,ha,ea⟩ := H.start k
  obtain ⟨b,hb,eb⟩ := H.finish k
  exact ⟨⟨centered _,turned (centered _) R hR,centered _,centered _,R,det,
    Eventually.of_forall fun _ => rfl,a,b,ha,hb⟩,ea,eb⟩
section Frames
open Matrix SpecialLinearGroup
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
lemma diag_decomp {i j : ι} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    diag2n h a ha = SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h.symm (- a⁻¹) *
      SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h (-1) *
      SpecialLinearGroup.transvection h.symm 1 *
      SpecialLinearGroup.transvection h (-1) := by
  ext x y
  simp only [diag2n_coe, SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection_coe]
  have unfoldT (p q : ι) (c : ℝ) : 1 + single p q c = Matrix.transvection p q c := rfl
  simp only [unfoldT]
  by_cases hy : y = j
  · subst y
    simp only [↓mul_transvection_apply_same,↓mul_transvection_apply_of_ne,h,h.symm,ne_eq,not_false_eq_true]
    simp [h.symm,
      Matrix.transvection,diagonal_apply,Matrix.one_apply,Matrix.single_apply]
    split_ifs <;> grind
  by_cases hi : y = i
  · subst y
    simp only [↓mul_transvection_apply_same,↓mul_transvection_apply_of_ne,h,h.symm,ne_eq,not_false_eq_true]
    simp [h.symm,
      Matrix.transvection,diagonal_apply,Matrix.one_apply,Matrix.single_apply]
    split_ifs <;> grind
  simp only [↓mul_transvection_apply_of_ne,hy,hi,ne_eq,not_false_eq_true]
  simp [Matrix.transvection,diagonal_apply,
    Matrix.one_apply,Matrix.single_apply]
  grind
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Deforms (f : E →ₗ[ℝ] E) : Prop :=
  ∃ L : ℝ → E →ₗ[ℝ] E, L 0 = LinearMap.id ∧ L 1 = f ∧
    (∀ t, LinearMap.det (L t) = 1) ∧ ContDiff ℝ ∞ (fun z : ℝ × E => L z.1 z.2)

omit [FiniteDimensional ℝ E] in
lemma Deforms.comp {f g : E →ₗ[ℝ] E} (hf : Deforms f) (hg : Deforms g) :
    Deforms (f.comp g) := by
  obtain ⟨L,l0,l1,ld,ls⟩ := hf
  obtain ⟨R,r0,r1,rd,rs⟩ := hg
  exact ⟨fun t => (L t).comp (R t),by simp [l0,r0],by simp [l1,r1],
    fun t => by simp [LinearMap.det_comp,ld,rd],ls.comp (contDiff_fst.prodMk rs)⟩

lemma shear (b : Module.Basis ι ℝ E) (i j : ι) (h : i ≠ j) (a : ℝ) :
    Deforms (toLin b b (Matrix.transvection i j a)) := by
  let L := fun t : ℝ => Matrix.transvection i j (t*a)
  refine ⟨fun t => toLin b b (L t),by simp [L,Matrix.transvection],by simp [L],?_,?_⟩
  · intro t
    rw [← LinearMap.det_toMatrix b,LinearMap.toMatrix_toLin]
    exact det_transvection_of_ne i j h _
  let S := toLin b b (single i j a)
  have he (t : ℝ) : toLin b b (L t) = LinearMap.id + t • S := by
    unfold L Matrix.transvection S
    rw [← smul_eq_mul,← Matrix.smul_single,map_add,map_smul,toLin_one]
  simp only [he,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply]
  exact contDiff_snd.add (contDiff_fst.smul (S.toContinuousLinearMap.contDiff.comp contDiff_snd))

theorem specialPath [Nontrivial ι] (b : Module.Basis ι ℝ E)
    (f : E →ₗ[ℝ] E) (hf : LinearMap.det f = 1) : Deforms f := by
  let m : SpecialLinearGroup ι ℝ :=
    ⟨LinearMap.toMatrix b b f,by rw [LinearMap.det_toMatrix,hf]⟩
  suffices Deforms (toLin b b m.val) by simpa [m] using this
  apply diagonal_transvection_induction' (fun A : SpecialLinearGroup ι ℝ =>
    Deforms (toLin b b A.val))
  · intro i j h a ha
    rw [diag_decomp h a ha]
    simp only [SpecialLinearGroup.coe_mul,SpecialLinearGroup.transvection_coe,toLin_mul b b b]
    exact (((((shear b i j h a).comp (shear b j i h.symm _)).comp (shear b i j h _)).comp
      (shear b i j h _)).comp (shear b j i h.symm _)).comp (shear b i j h _)
  · exact fun i j h a => shear b i j h a
  · intro A B f g
    rw [SpecialLinearGroup.coe_mul,toLin_mul b b b]
    exact f.comp g

open JointTopology.HandleData

/-- One angular coordinate absorbs the entire determinant of a change of
normal frame. The disk coordinates are unaffected by this correction. -/
theorem compensate {r : ℕ} (hr : 1 ≤ r) (d : ℝ) (hd : d ≠ 0) :
    ∃ L : V r ≃ₗ[ℝ] V r, LinearMap.det L.toLinearMap = d := by
  let u : Fin r := ⟨0,hr⟩
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  let φ := b.toBasis.coord u
  let f := LinearMap.transvection φ ((d-1) • b u)
  have hf : LinearMap.det f = d := by
    simp [f,LinearMap.transvection.det,φ,b]
  have hu : IsUnit (LinearMap.det f) := hf.symm ▸ isUnit_iff_ne_zero.mpr hd
  exact ⟨LinearMap.equivOfIsUnitDet hu,by rw [LinearMap.coe_equivOfIsUnitDet,hf]⟩

theorem extendFrame {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (f : (V q × V r) ≃ₗ[ℝ] (V q × V r)) :
    ∃ L : V r ≃ₗ[ℝ] V r,
      Deforms (f.toLinearMap.comp (LinearMap.prodMap LinearMap.id L.toLinearMap)) := by
  have h : LinearMap.det f.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  obtain ⟨L,hL⟩ := compensate hr _ (inv_ne_zero h)
  let b := Module.finBasis ℝ (V q × V r)
  let : Nontrivial (Fin (Module.finrank ℝ (V q × V r))) := by
    rw [Module.finrank_prod]
    simp only [V,finrank_euclideanSpace_fin]
    exact Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨L,specialPath b _ ?_⟩
  rw [LinearMap.det_comp,LinearMap.det_prodMap,LinearMap.det_id,one_mul,hL,mul_inv_cancel₀ h]
end Frames
section Interpolation
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform in the cutoff, including cutoffs with large derivative. At a point
of the common axis the derivative of the cutoff multiplies zero. -/
lemma regularBlend {F G : E → Y} {p : E}
    (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p)
    (agree : fderiv ℝ F p = fderiv ℝ G p)
    (rank : (fderiv ℝ F p).IsInvertible) :
    ∀ᶠ x in 𝓝 p, F x = G x → ∀ χ : E → ℝ, ContDiffAt ℝ ∞ χ x →
      χ x ∈ Icc (0:ℝ) 1 → (fderiv ℝ (F + χ • (G - F)) x).IsInvertible := by
  let R : E × ℝ → E →L[ℝ] Y := fun z =>
    fderiv ℝ F z.1 + z.2 • (fderiv ℝ G z.1 - fderiv ℝ F z.1)
  have sub : ({p} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ interior {z | (R z).IsInvertible} := by
    rintro ⟨x,t⟩ ⟨(he : x = p),ht⟩
    subst x
    have hc : ContinuousAt R (p,t) :=
      ((hf.continuousAt_fderiv (by simp)).comp continuousAt_fst).add
        (continuousAt_snd.smul (((hg.continuousAt_fderiv (by simp)).comp continuousAt_fst).sub
          ((hf.continuousAt_fderiv (by simp)).comp continuousAt_fst)))
    have hr : (R (p,t)).IsInvertible := by simpa [R,← agree] using rank
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually hr.eventually_nhds)
  obtain ⟨U,V,ho,_,hp,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior sub
  filter_upwards [ho.mem_nhds (hp rfl),
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x hx hF hG
  intro eq χ hχ hχx
  have f := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have g := (hG.differentiableAt one_ne_zero).hasFDerivAt
  have hd := f.add ((hχ.differentiableAt (by simp)).hasFDerivAt.smul (g.sub f))
  rw [hd.fderiv]
  simp only [Pi.sub_apply,eq,sub_self,ContinuousLinearMap.smulRight_zero,add_zero]
  exact (interior_subset (s := {z | (R z).IsInvertible})) (hsub (show (x,χ x) ∈ U ×ˢ V from ⟨hx,hv hχx⟩))
end Interpolation
open JointTopology.HandleData BandTubeSpec Surgery
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def rechart {r : ℕ} {v : S r} (D : DiskChart r v) (L : V r ≃ₗ[ℝ] V r) : DiskChart r v where
  e := L.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph.trans D.e
  zero := ⟨trivial,show L 0 ∈ D.e.source by rw [map_zero]; exact D.zero⟩
  base := by change D.e (L 0) = v; rw [map_zero,D.base]
  smooth := D.smooth.comp L.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn (fun _ h => h.2)
  inverse := L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    (D.inverse.mono fun _ h => h.1)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))

def normalBlock := (LinearMap.snd ℝ ℝ E).comp
    (f.toLinearMap.comp (LinearMap.inr ℝ ℝ E))

lemma normalBijective (h : ∀ t, f (t,0) = (t,0)) : Function.Bijective (normalBlock f) := by
  suffices Function.Injective (normalBlock f) from
    ⟨this,LinearMap.injective_iff_surjective.mp this⟩
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have he : f (0,x) = f ((f (0,x)).1,0) := by rw [h]; exact Prod.ext rfl hx
  exact congrArg Prod.snd (f.injective he)

def shearBlock (t : ℝ) (L : E →ₗ[ℝ] E) : ℝ × E →ₗ[ℝ] ℝ × E :=
  ((LinearMap.fst ℝ ℝ E) + t • (((LinearMap.fst ℝ ℝ E).comp f.toLinearMap).comp
    ((LinearMap.inr ℝ ℝ E).comp (LinearMap.snd ℝ ℝ E)))).prod
    (L.comp (LinearMap.snd ℝ ℝ E))

omit [FiniteDimensional ℝ E] in
lemma shearApply (t : ℝ) (L : E →ₗ[ℝ] E) (z : ℝ × E) :
    shearBlock f t L z = (z.1 + t * (f (0,z.2)).1,L z.2) := rfl

lemma shearBijective (t : ℝ) (L : E →ₗ[ℝ] E) (h : LinearMap.det L = 1) :
    Function.Bijective (shearBlock f t L) := by
  have hu : IsUnit (LinearMap.det L) := by rw [h]; exact isUnit_one
  have hi : Function.Injective L := by
    rw [← LinearMap.coe_equivOfIsUnitDet hu]
    exact (LinearMap.equivOfIsUnitDet hu).injective
  suffices Function.Injective (shearBlock f t L) from
    ⟨this,LinearMap.injective_iff_surjective.mp this⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ eq
  have eq' : x = y := hi (congrArg Prod.snd eq)
  subst y
  exact Prod.ext (add_right_cancel (show a + t * (f (0,x)).1 = b + t * (f (0,x)).1 from
    congrArg Prod.fst eq)) rfl
end

theorem framePath {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (f : Coord q r ≃ₗ[ℝ] Coord q r) (h : ∀ t, f (t,0) = (t,0)) :
    ∃ (L : V r ≃ₗ[ℝ] V r) (P : ℝ → Coord q r →ₗ[ℝ] Coord q r),
      (∀ z, P 0 z = z) ∧ (∀ z, P 1 z = f (z.1,z.2.1,L z.2.2)) ∧
      (∀ t s, P t (s,0) = (s,0)) ∧ (∀ t, Function.Bijective (P t)) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Coord q r => P z.1 z.2) := by
  let N := LinearEquiv.ofBijective (normalBlock f) (normalBijective f h)
  obtain ⟨L,R,h0,h1,hd,hs⟩ := extendFrame hq hr N
  let g := ((LinearEquiv.refl ℝ ℝ).prodCongr ((LinearEquiv.refl ℝ (V q)).prodCongr L)).trans f
  have g0 : g (0,0) = 0 := map_zero g
  refine ⟨L,fun t => shearBlock g t (R t),?_,?_,?_,fun t => shearBijective g t _ (hd t),?_⟩
  · intro z
    simp [shearApply,h0]
  · rintro ⟨s,p,w⟩
    rw [shearApply,h1,one_mul]
    have eq : (s,p,L w) = (s,(0 : V q × V r)) + (0,p,L w) := by simp
    rw [eq,map_add,h]
    exact Prod.ext rfl (zero_add _).symm
  · intro t s
    simp [shearApply,g0]
  simp only [shearApply]
  have sm : ContDiff ℝ ∞ (fun z : ℝ × Coord q r => g (0,z.2.2)) :=
    g.toContinuousLinearEquiv.contDiff.comp (contDiff_const.prodMk contDiff_snd.snd)
  exact (contDiff_snd.fst.add (contDiff_fst.mul sm.fst)).prodMk
    (hs.comp (contDiff_fst.prodMk contDiff_snd.snd))

section Twist
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma axisDerivative (P : ℝ → E →ₗ[ℝ] E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × E => P z.1 z.2))
    (x : E) (fix : ∀ t, P t x = x)
    (χ : E → ℝ) (hc : ContDiff ℝ ∞ χ) :
    fderiv ℝ (fun z => P (χ z) z) x = (P (χ x)).toContinuousLinearMap := by
  let F : ℝ × E → E := fun z => P z.1 z.2
  let t := χ x
  let D := fderiv ℝ F (t,x)
  have hd : HasFDerivAt F D (t,x) := (hs.differentiable (by simp) _).hasFDerivAt
  have fst := hd.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) x t))
  have snd := hd.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x))
  have hfst : D.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) = 0 := by
    rw [← fst.fderiv]
    simp [Function.comp_def,F,fix]
  have hsnd : D.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) =
      (P t).toContinuousLinearMap :=
    snd.unique (P t).toContinuousLinearMap.hasFDerivAt
  have main := hd.comp (f := fun z => (χ z,z)) x (((hc.differentiable (by simp)) x).hasFDerivAt.prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x))
  refine main.fderiv.trans ?_
  ext v
  change D (fderiv ℝ χ x v,v) = (P t).toContinuousLinearMap v
  have eq : (fderiv ℝ χ x v,v) = (fderiv ℝ χ x v,(0:E)) + (0,v) := by simp
  rw [eq,map_add]
  have a : D (fderiv ℝ χ x v,0) = 0 := DFunLike.congr_fun hfst (fderiv ℝ χ x v)
  rw [a,zero_add]
  exact DFunLike.congr_fun hsnd v
end Twist

theorem straighten {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (f : Coord q r ≃ₗ[ℝ] Coord q r) (h : ∀ t, f (t,0) = (t,0))
    {a b : ℝ} (hab : a < b) :
    ∃ (L : V r ≃ₗ[ℝ] V r) (Ψ : Coord q r → Coord q r),
      ContDiff ℝ ∞ Ψ ∧ (∀ s, Ψ (s,0) = (s,0)) ∧
      (∀ s, Function.Bijective (fderiv ℝ Ψ (s,0))) ∧
      (∀ z, z.1 ≤ a → Ψ z = z) ∧ (∀ z, b ≤ z.1 → Ψ z = f (z.1,z.2.1,L z.2.2)) := by
  obtain ⟨L,P,h0,h1,fix,bij,sm⟩ := framePath hq hr f h
  let χ := fun z : Coord q r => Real.smoothTransition ((z.1-a)/(b-a))
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const _)
  refine ⟨L,fun z => P (χ z) z,sm.comp (hc.prodMk contDiff_id),fun s => fix _ s,?_,?_,?_⟩
  · intro s
    rw [axisDerivative P sm (s,0) (fun t => fix t s) χ hc]
    exact bij _
  · intro z hz
    have e : χ z = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hab.le))
    simp only [e,h0]
  · intro z hz
    have e : χ z = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
    simp only [e,h1]
section Matching
variable {q r : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev atTime (q r : ℕ) (s : ℝ) : Coord q r := (s,0)

def changeAngle (q : ℕ) (L : V r ≃ₗ[ℝ] V r) : Coord q r ≃L[ℝ] Coord q r :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr ((LinearEquiv.refl ℝ (V q)).prodCongr L)).toContinuousLinearEquiv

lemma matchAt {F G : Coord q r → Y} {p : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hf : ContDiffAt ℝ ∞ F (atTime q r p)) (hg : ContDiffAt ℝ ∞ G (atTime q r p))
    (rf : (fderiv ℝ F (atTime q r p)).IsInvertible)
    (rg : (fderiv ℝ G (atTime q r p)).IsInvertible)
    (axis : ∀ᶠ t in 𝓝 p, F (atTime q r t) = G (atTime q r t))
    {a : ℝ} (ha : a < p) :
    ∃ (L : V r ≃ₗ[ℝ] V r) (Ψ : Coord q r → Coord q r),
      ContDiff ℝ ∞ Ψ ∧ (∀ s, Ψ (s,0) = (s,0)) ∧
      (∀ s, Function.Bijective (fderiv ℝ Ψ (s,0))) ∧
      (∀ z, z.1 ≤ a → Ψ z = z) ∧
      fderiv ℝ (F ∘ Ψ) (atTime q r p) =
        fderiv ℝ (G ∘ changeAngle q L) (atTime q r p) := by
  obtain ⟨A,hA⟩ := rf
  obtain ⟨B,hB⟩ := rg
  let l := ContinuousLinearMap.inl ℝ ℝ (V q × V r)
  have hF : HasFDerivAt F A.toContinuousLinearMap (atTime q r p) :=
    hA.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt G B.toContinuousLinearMap (atTime q r p) :=
    hB.symm ▸ (hg.differentiableAt (by simp)).hasFDerivAt
  have he : A.toContinuousLinearMap.comp l = B.toContinuousLinearMap.comp l :=
    (hF.comp (f := l) p l.hasFDerivAt).unique
      ((hG.comp (f := l) p l.hasFDerivAt).congr_of_eventuallyEq axis)
  let R := B.trans A.symm
  have fix (s : ℝ) : R (s,0) = (s,0) := by
    have e : A (s,0) = B (s,0) := DFunLike.congr_fun he s
    exact (congrArg A.symm e.symm).trans (A.symm_apply_apply _)
  obtain ⟨b,hab,hbp⟩ := exists_between ha
  obtain ⟨L,Ψ,sm,ax,bij,left,right⟩ := straighten hq hr R.toLinearEquiv fix hab
  refine ⟨L,Ψ,sm,ax,bij,left,?_⟩
  let D := changeAngle q L
  have hl : Ψ =ᶠ[𝓝 (atTime q r p)] R ∘ D := by
    filter_upwards [continuousAt_fst (lt_mem_nhds hbp)] with z hz using right z hz.le
  have eq : F ∘ Ψ =ᶠ[𝓝 (atTime q r p)] F ∘ (R ∘ D) := hl.fun_comp F
  have hx : D (atTime q r p) = atTime q r p := by
    change (p,(0 : V q),L 0) = (p,0,0)
    rw [map_zero]
  have hg' : HasFDerivAt G B.toContinuousLinearMap (D (atTime q r p)) := hx.symm ▸ hG
  have hf' : HasFDerivAt F A.toContinuousLinearMap (R (D (atTime q r p))) := by
    rw [hx,fix]; exact hF
  rw [eq.fderiv_eq,(hf'.comp (f := R ∘ D) (atTime q r p) (R.hasFDerivAt.comp (f := D) (atTime q r p) D.hasFDerivAt)).fderiv,
    (hg'.comp (f := D) (atTime q r p) D.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  intro z
  exact A.apply_symm_apply (B (D z))
end Matching
section Axis
variable {M : Space} {q r : ℕ}

def Regular (M : Space) (f : Coord q r → M) (x : Coord q r) :=
  (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ f z) ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model f x)

lemma chartRank {f : Coord q r → M} {x : Coord q r}
    (h : Regular M f x) :
    (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (extChartAt M.model (f x) ∘ f) z) ∧
    (fderiv ℝ (extChartAt M.model (f x) ∘ f) x).IsInvertible := by
  have hx := h.1.self_of_nhds
  constructor
  · filter_upwards [h.1,hx.continuousAt (extChartAt_source_mem_nhds
      (I := M.model) (f x))] with z hz hc
    rw [extChartAt_source] at hc
    exact ((contMDiffAt_extChartAt' (I := M.model) hc).comp z hz).contDiffAt
  have r := h.2
  rw [mfderiv,ite_eq_left (hx.mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)] at r
  have rb : Function.Bijective (fderiv ℝ (extChartAt M.model (f x) ∘ f) x) := r
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr rb.1)
    (LinearMap.range_eq_top.mpr rb.2),rfl⟩

lemma nearRegular {f : Coord q r → M} {x : Coord q r}
    (h : Regular M f x) :
    (∃ U ∈ 𝓝 x, InjOn f U) ∧ ∀ᶠ z in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ f z ∧
      Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model f z) := by
  obtain ⟨hs,hr⟩ := chartRank h
  let c := extChartAt M.model (f x)
  obtain ⟨v,_,hl,_⟩ := Rounding.inverse_euclidean hs hr.bijective
  constructor
  · refine ⟨{z | v (c (f z)) = z},hl,?_⟩
    intro y hy z hz e
    exact hy.symm.trans ((congrArg (v ∘ c) e).trans hz)
  have he := (hs.self_of_nhds.continuousAt_fderiv (by simp)).eventually hr.eventually_nhds
  filter_upwards [he,hs,h.1,h.1.self_of_nhds.continuousAt
    (extChartAt_source_mem_nhds (I := M.model) (f x))] with z hz ds df hc
  refine ⟨df,?_⟩
  have bi : Function.Bijective
      (mfderiv 𝓘(ℝ,Coord q r) 𝓘(ℝ,Fin M.dim → ℝ) (c ∘ f) z) := by
    rw [mfderiv_eq_fderiv]
    exact hz.bijective
  obtain ⟨l,hl⟩ := isInvertible_mfderiv_extChartAt (I := M.model) hc
  have hc' : Function.Bijective (mfderiv M.model 𝓘(ℝ,Fin M.dim → ℝ) c (f z)) := by
    rw [← hl]
    exact l.bijective
  rw [extChartAt_source] at hc
  rw [mfderiv_comp z ((contMDiffAt_extChartAt' (I := M.model) (n := ∞) hc).mdifferentiableAt
      (by simp)) (df.mdifferentiableAt (by simp))] at bi
  refine ⟨fun a b e => bi.1 (congrArg (mfderiv M.model 𝓘(ℝ,Fin M.dim → ℝ) c (f z)) e),?_⟩
  intro a
  obtain ⟨b,hb⟩ := bi.2 (mfderiv M.model 𝓘(ℝ,Fin M.dim → ℝ) c (f z) a)
  exact ⟨b,hc'.1 hb⟩
end Axis
section Gluing

lemma regular_congr {f g : Coord q r → M} {z : Coord q r} (h : Regular M f z)
    (e : g =ᶠ[𝓝 z] f) : Regular M g z := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.1,e.eventuallyEq_nhds] with y hy ey using hy.congr_of_eventuallyEq ey
  · rw [e.mfderiv_eq]
    exact h.2

lemma regular_near {f : Coord q r → M} {z : Coord q r} (h : Regular M f z) :
    ∀ᶠ w in 𝓝 z, Regular M f w := by
  filter_upwards [h.1.eventually_nhds,(nearRegular h).2] with w hw hd using ⟨hw,hd.2⟩

lemma regular_pre {f : Coord q r → M} {z : Coord q r} (h : Regular M f z)
    {u : Coord q r → Coord q r} (hu : ContDiff ℝ ∞ u) (e : u z = z)
    (bi : Function.Bijective (fderiv ℝ u z)) : Regular M (f ∘ u) z := by
  have hr : Regular M f (u z) := e.symm ▸ h
  constructor
  · filter_upwards [hu.continuous.continuousAt.eventually hr.1] with x hx
    exact hx.comp x (hu.contMDiff x)
  · rw [mfderiv_comp z (hr.1.self_of_nhds.mdifferentiableAt (by simp))
      ((hu.contMDiff z).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact hr.2.comp bi

lemma target_open (cl : ClosedSpace M) (p : M) :
    (extChartAt M.model p).target ∈ 𝓝 (extChartAt M.model p p) := by
  have hi : M.model.IsInteriorPoint p := (M.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    (by change p ∉ M.model.boundary M; rw [cl.2]; simp)
  have ht := extChartAt_target_mem_nhdsWithin (I := M.model) p
  rwa [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint hi)] at ht

lemma fromChart (p : M) {f : Coord q r → Fin M.dim → ℝ} {x : Coord q r}
    (ht : (extChartAt M.model p).target ∈ 𝓝 (f x))
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (hb : (fderiv ℝ f x).IsInvertible) :
    Regular M ((extChartAt M.model p).symm ∘ f) x := by
  let c := extChartAt M.model p
  have inv := contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) p
  constructor
  · filter_upwards [hs, hs.self_of_nhds.continuousAt.eventually (eventually_mem_nhds_iff.mpr ht)]
      with z hz ht'
    exact (inv.contMDiffAt ht').comp z hz.contMDiffAt
  · have h := isInvertible_mfderivWithin_extChartAt_symm (I := M.model) (x := p)
      (mem_of_mem_nhds ht)
    have hr : range M.model ∈ 𝓝 (f x) :=
      mem_of_superset ht (extChartAt_target_subset_range p)
    rw [mfderivWithin_of_mem_nhds hr] at h
    rw [mfderiv_comp x ((inv.contMDiffAt ht).mdifferentiableAt (by simp))
      (hs.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact h.bijective.comp hb.bijective

def Good (M : Space) (α : ℝ → M) (f : Coord q r → M) (t : ℝ) :=
  f (atTime q r t) = α t ∧ Regular M f (atTime q r t)

variable {α : ℝ → M} {f g : Coord q r → M} {p : ℝ}

lemma Good.congr (h : Good M α f p) (e : g =ᶠ[𝓝 (atTime q r p)] f) : Good M α g p :=
  ⟨e.eq_of_nhds.trans h.1, regular_congr h.2 e⟩

lemma Good.pre (h : Good M α f p) {u : Coord q r → Coord q r}
    (hu : ContDiff ℝ ∞ u) (e : u (atTime q r p) = atTime q r p)
    (bi : Function.Bijective (fderiv ℝ u (atTime q r p))) : Good M α (f ∘ u) p :=
  ⟨(congrArg f e).trans h.1,regular_pre h.2 hu e bi⟩

lemma angleFix (L : V r ≃ₗ[ℝ] V r) (s : ℝ) :
    changeAngle q L (atTime q r s) = atTime q r s := by
  change (s,(0 : V q),L 0) = (s,0,0)
  rw [map_zero]

lemma Good.angle (h : Good M α f p) (L : V r ≃ₗ[ℝ] V r) :
    Good M α (f ∘ changeAngle q L) p :=
  h.pre (changeAngle q L).contDiff (angleFix L p)
    (by rw [(changeAngle q L).hasFDerivAt.fderiv]; exact (changeAngle q L).bijective)

abbrev Ch (M : Space) (α : ℝ → M) (p : ℝ) := extChartAt M.model (α p)

lemma Good.chart (h : Good M α f p) :
    (∀ᶠ z in 𝓝 (atTime q r p), ContDiffAt ℝ ∞ (Ch M α p ∘ f) z) ∧
    (fderiv ℝ (Ch M α p ∘ f) (atTime q r p)).IsInvertible := by
  have H := chartRank h.2
  rw [h.1] at H
  exact H

lemma timeCont : Continuous (atTime q r) := by unfold atTime; fun_prop

def blend (M : Space) (α : ℝ → M) (p : ℝ) (f g : Coord q r → M)
    (χ : Coord q r → ℝ) : Coord q r → M :=
  let c := Ch M α p
  c.symm ∘ ((c ∘ f) + χ • ((c ∘ g) - (c ∘ f)))

lemma blendNear (cl : ClosedSpace M)
    (h : ∀ᶠ t in 𝓝 p, Good M α f t ∧ Good M α g t)
    (eq : fderiv ℝ (Ch M α p ∘ f) (atTime q r p) =
          fderiv ℝ (Ch M α p ∘ g) (atTime q r p)) :
    ∀ᶠ t in 𝓝 p,
      (∀ᶠ z in 𝓝 (atTime q r t), f z ∈ (Ch M α p).source ∧ g z ∈ (Ch M α p).source) ∧
      ∀ χ : Coord q r → ℝ, ContDiff ℝ ∞ χ → (∀ z, χ z ∈ Icc (0:ℝ) 1) →
      Good M α (blend M α p f g χ) t := by
  let c := Ch M α p
  let x := atTime q r p
  have hf := h.self_of_nhds.1
  have hg := h.self_of_nhds.2
  obtain ⟨sf,rf⟩ := hf.chart
  obtain ⟨sg,_⟩ := hg.chart
  have reg := regularBlend sf.self_of_nhds sg.self_of_nhds eq rf
  have H : ∀ᶠ z in 𝓝 x, f z ∈ c.source ∧ g z ∈ c.source := by
    apply Eventually.and
    · exact hf.2.1.self_of_nhds.continuousAt (by rw [hf.1]; exact extChartAt_source_mem_nhds (I := M.model) (α p))
    · exact hg.2.1.self_of_nhds.continuousAt (by rw [hg.1]; exact extChartAt_source_mem_nhds (I := M.model) (α p))
  have T : ∀ᶠ z in 𝓝 x, c.target ∈ 𝓝 (c (f z)) :=
    sf.self_of_nhds.continuousAt.eventually (eventually_mem_nhds_iff.mpr
      (by simp only [Function.comp_apply,hf.1]; exact target_open cl _))
  have ct : ContinuousAt (atTime q r) p := timeCont.continuousAt
  filter_upwards [h,ct.eventually reg,ct.eventually H.eventually_nhds,
    ct.eventually T,ct.eventually sf.eventually_nhds,ct.eventually sg.eventually_nhds]
    with t ht hr hH hT fs gs
  refine ⟨hH,?_⟩
  intro χ sm b
  let w := atTime q r t
  let J := (c ∘ f) + χ • ((c ∘ g) - (c ∘ f))
  have e : (c ∘ f) w = (c ∘ g) w := congrArg c (ht.1.1.trans ht.2.1.symm)
  have je : J w = c (f w) := by
    change (c ∘ f) w + χ w • ((c ∘ g) w - (c ∘ f) w) = (c ∘ f) w
    rw [← e,sub_self,smul_zero,add_zero]
  refine ⟨?_, fromChart (α p) (f := J) (x := w) (by rw [je]; exact hT) ?_
    (hr e χ sm.contDiffAt (b w))⟩
  · change c.symm (J w) = _
    rw [je,c.left_inv hH.self_of_nhds.1,ht.1.1]
  · filter_upwards [fs,gs] with z hf' hg'
    exact hf'.add (sm.contDiffAt.smul (hg'.sub hf'))

def cutoff (q r : ℕ) (u v : ℝ) (z : Coord q r) :=
  Real.smoothTransition ((z.1-u)/(v-u))

lemma blendLeft {u v t : ℝ} (hu : t < u) (hv : u < v)
    (h : ∀ᶠ z in 𝓝 (atTime q r t), f z ∈ (Ch M α p).source) :
    blend M α p f g (cutoff q r u v) =ᶠ[𝓝 (atTime q r t)] f := by
  filter_upwards [h,continuousAt_fst (gt_mem_nhds hu)] with z hz ht
  have he : cutoff q r u v z = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hv.le))
  let c := Ch M α p
  change c.symm (c (f z) + cutoff q r u v z • (c (g z) - c (f z))) = f z
  rw [he,zero_smul,add_zero]
  exact (Ch M α p).left_inv hz

lemma blendRight {u v t : ℝ} (hu : u < v) (hv : v < t)
    (h : ∀ᶠ z in 𝓝 (atTime q r t), g z ∈ (Ch M α p).source) :
    blend M α p f g (cutoff q r u v) =ᶠ[𝓝 (atTime q r t)] g := by
  filter_upwards [h,continuousAt_fst (lt_mem_nhds hv)] with z hz ht
  have he : cutoff q r u v z = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hu)).mpr (by rw [one_mul]; exact sub_le_sub_right ht.le _))
  let c := Ch M α p
  change c.symm (c (f z) + cutoff q r u v z • (c (g z) - c (f z))) = g z
  rw [he,one_smul,add_comm,sub_add_cancel]
  exact (Ch M α p).left_inv hz

lemma joinMatched (cl : ClosedSpace M) {b : ℝ} (hp : p ∈ Ioo 0 b)
    (hf : ∀ t ∈ Icc 0 p, Good M α f t) (hg : ∀ t ∈ Icc p b, Good M α g t)
    (h : ∀ᶠ t in 𝓝 p, Good M α f t ∧ Good M α g t)
    (eq : fderiv ℝ (Ch M α p ∘ f) (atTime q r p) =
          fderiv ℝ (Ch M α p ∘ g) (atTime q r p)) :
    ∃ w : Coord q r → M, (∀ t ∈ Icc 0 b, Good M α w t) ∧
      w =ᶠ[𝓝 (atTime q r 0)] f ∧ w =ᶠ[𝓝 (atTime q r b)] g := by
  obtain ⟨l,r',⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((blendNear cl h eq).and (isOpen_Ioo.eventually_mem hp))
  obtain ⟨a,hla,hap⟩ := exists_between hl
  obtain ⟨d,hpd,hdr⟩ := exists_between hr
  obtain ⟨u,hau,hup⟩ := exists_between hap
  obtain ⟨v,hpv,hvd⟩ := exists_between hpd
  have huv := hup.trans hpv
  have had := hap.trans hpd
  let m := blend M α p f g (cutoff q r u v)
  let w := fun z : Coord q r => if z.1 < a then f z else if d < z.1 then g z else m z
  have left (t : ℝ) (ht : t < a) : w =ᶠ[𝓝 (atTime q r t)] f := by
    filter_upwards [continuousAt_fst (gt_mem_nhds ht)] with z hz using ite_eq_left hz
  have right (t : ℝ) (ht : d < t) : w =ᶠ[𝓝 (atTime q r t)] g := by
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with z hz
    exact (ite_eq_right (had.trans hz).not_gt).trans (ite_eq_left hz)
  refine ⟨w,?_,left _ (sub (show a ∈ Ioo l r' from ⟨hla,hap.trans hr⟩)).2.1,
    right _ (sub (show d ∈ Ioo l r' from ⟨hl.trans hpd,hdr⟩)).2.2⟩
  intro t ht
  rcases lt_or_ge t a with hta|hta
  · exact (hf t ⟨ht.1,(hta.trans hap).le⟩).congr (left t hta)
  rcases lt_or_ge d t with htd|htd
  · exact (hg t ⟨(hpd.trans htd).le,ht.2⟩).congr (right t htd)
  obtain ⟨hs,hm⟩ := (sub (show t ∈ Ioo l r' from
    ⟨hla.trans_le hta,htd.trans_lt hdr⟩)).1
  have good : Good M α m t := hm _ (Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const _))
    (fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  apply good.congr
  have e₁ : ∀ᶠ z in 𝓝 (atTime q r t), z.1 < a → m z = f z := by
    rcases hta.eq_or_lt with e|e
    · subst t
      exact (blendLeft hau huv (hs.mono fun _ h => h.1) (g := g)).mono fun _ h _ => h
    filter_upwards [continuousAt_fst (lt_mem_nhds e)] with z hz using fun h => (hz.not_gt h).elim
  have e₂ : ∀ᶠ z in 𝓝 (atTime q r t), d < z.1 → m z = g z := by
    rcases htd.eq_or_lt with e|e
    · subst t
      exact (blendRight huv hvd (hs.mono fun _ h => h.2) (f := f)).mono fun _ h _ => h
    filter_upwards [continuousAt_fst (gt_mem_nhds e)] with z hz using fun h => (hz.not_gt h).elim
  filter_upwards [e₁,e₂] with z h₁ h₂
  unfold w
  split_ifs with e e'
  · exact (h₁ e).symm
  · exact (h₂ e').symm
  · rfl

lemma joinCharts (cl : ClosedSpace M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {b : ℝ} (hp : p ∈ Ioo 0 b)
    (hf : ∀ t ∈ Icc 0 p, Good M α f t) (hg : ∀ t ∈ Icc p b, Good M α g t)
    (h : ∀ᶠ t in 𝓝 p, Good M α f t ∧ Good M α g t) :
    ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), (∀ t ∈ Icc 0 b, Good M α w t) ∧
      w =ᶠ[𝓝 (atTime q r 0)] f ∧ w =ᶠ[𝓝 (atTime q r b)] g ∘ changeAngle q L := by
  obtain ⟨a,ha,ha'⟩ := exists_between hp.1
  have hf' := h.self_of_nhds.1.chart
  have hg' := h.self_of_nhds.2.chart
  obtain ⟨L,U,sm,ax,bi,left,eq⟩ := matchAt hq hr hf'.1.self_of_nhds hg'.1.self_of_nhds
    hf'.2 hg'.2 (h.mono fun t ht => congrArg (Ch M α p) (ht.1.1.trans ht.2.1.symm)) ha'
  have pre (t : ℝ) (ht : Good M α f t) := ht.pre sm (ax t) (bi t)
  obtain ⟨w,hw,h0,h1⟩ := joinMatched (f := f ∘ U) (g := g ∘ changeAngle q L) cl hp
    (fun t ht => pre t (hf t ht)) (fun t ht => (hg t ht).angle L)
    (h.mono fun t ht => ⟨pre t ht.1,ht.2.angle L⟩) eq
  refine ⟨w,L,hw,h0.trans ?_,h1⟩
  filter_upwards [continuousAt_fst (gt_mem_nhds ha)] with z hz using congrArg f (left z hz.le)

/-- Extend the left chart as far as possible, then splice inside a final overlap. -/
theorem whole (cl : ClosedSpace M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Icc (0:ℝ) 1 → Good M α f t)
    (hg : ∀ᶠ t in 𝓝 (1:ℝ), t ∈ Icc (0:ℝ) 1 → Good M α g t)
    (mid : ∀ t ∈ Ioo (0:ℝ) 1, ∃ u : Coord q r → M, ∀ᶠ s in 𝓝 t, Good M α u s) :
    ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), (∀ t ∈ Icc 0 1, Good M α w t) ∧
      w =ᶠ[𝓝 (atTime q r 0)] f ∧ w =ᶠ[𝓝 (atTime q r 1)] g ∘ changeAngle q L := by
  let S : Set ℝ := {b | b ∈ Ioc (0:ℝ) 1 ∧ ∃ u : Coord q r → M,
    (∀ t ∈ Icc 0 b, Good M α u t) ∧ u =ᶠ[𝓝 (atTime q r 0)] f}
  have pos : ∃ a ∈ S, 0 < a := by
    obtain ⟨l,r',⟨hl,hr'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr' zero_lt_one)
    obtain ⟨ar,a1⟩ := lt_min_iff.mp ha'
    exact ⟨a,⟨⟨ha,a1.le⟩,f,fun t ht => sub
      (show t ∈ Ioo l r' from ⟨hl.trans_le ht.1,ht.2.trans_lt ar⟩)
        ⟨ht.1,ht.2.trans a1.le⟩,EventuallyEq.rfl⟩,ha⟩
  obtain ⟨a,ha,ha0⟩ := pos
  have sn : S.Nonempty := ⟨a,ha⟩
  have bd : 1 ∈ upperBounds S := fun _ h => h.1.2
  have sb : BddAbove S := ⟨1,bd⟩
  have lo := ha0.trans_le (le_csSup sb ha)
  have hi := csSup_le sn bd
  have extend (l b : ℝ) (hl : l < sSup S) (hb : sSup S ≤ b) (u : Coord q r → M)
      (hu : ∀ t ∈ Ioc l b, Good M α u t) :
      ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), (∀ t ∈ Icc 0 b, Good M α w t) ∧
        w =ᶠ[𝓝 (atTime q r 0)] f ∧ w =ᶠ[𝓝 (atTime q r b)] u ∘ changeAngle q L := by
    obtain ⟨d,hd,ld⟩ := exists_lt_of_lt_csSup sn hl
    have db := (le_csSup sb hd).trans hb
    obtain ⟨p,hp,pd⟩ := exists_between (max_lt ld hd.1.1)
    obtain ⟨lp,p0⟩ := max_lt_iff.mp hp
    have pb := pd.trans_le db
    obtain ⟨_,v,hv,ev⟩ := hd
    have near : ∀ᶠ t in 𝓝 p, Good M α v t ∧ Good M α u t := by
      filter_upwards [Ioo_mem_nhds p0 pd,Ioo_mem_nhds lp pb] with t ht ht'
      exact ⟨hv t ⟨ht.1.le,ht.2.le⟩,hu t ⟨ht'.1,ht'.2.le⟩⟩
    obtain ⟨w,L,hw,e,e'⟩ := joinCharts cl hq hr ⟨p0,pb⟩
      (fun t ht => hv t ⟨ht.1,ht.2.trans pd.le⟩)
      (fun t ht => hu t ⟨lp.trans_le ht.1,ht.2⟩) near
    exact ⟨w,L,hw,e.trans ev,e'⟩
  have top : sSup S = 1 := by
    refine hi.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨u,hu⟩ := mid _ ⟨lo,h⟩
    obtain ⟨l,r',⟨hl,hr'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr' h)
    obtain ⟨br,b1⟩ := lt_min_iff.mp hb'
    obtain ⟨w,_,hw,e,_⟩ := extend l b hl hb.le u
      (fun t ht => sub (show t ∈ Ioo l r' from ⟨ht.1,ht.2.trans_lt br⟩))
    exact hb.not_ge (le_csSup sb (show b ∈ S from ⟨⟨lo.trans hb,b1.le⟩,w,hw,e⟩))
  obtain ⟨l,r',⟨hl,hr'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg
  apply extend (max l 0) 1 (by rw [top]; exact max_lt hl zero_lt_one) hi g
  intro t ht
  obtain ⟨lt,zt⟩ := max_lt_iff.mp ht.1
  exact sub (show t ∈ Ioo l r' from ⟨lt,ht.2.trans_lt hr'⟩) ⟨zt.le,ht.2⟩
end Gluing
section Interior
lemma completeLine (dim : M.dim = q+(r+1))
    (d : ℝ →L[ℝ] (Fin M.dim → ℝ)) (hi : Function.Injective d) :
    ∃ A : Coord q r ≃L[ℝ] (Fin M.dim → ℝ), ∀ s, A (s,0) = d s := by
  let e : Coord q r ≃ₗ[ℝ] (Fin M.dim → ℝ) := LinearEquiv.ofFinrankEq _ _ (by
    simp [Coord,V,Module.finrank_prod,dim]; omega)
  let l := LinearMap.inl ℝ ℝ (V q × V r)
  let a := LinearEquiv.ofInjective l (fun s t h => congrArg Prod.fst h)
  let b := LinearEquiv.ofInjective (e.symm.toLinearMap.comp d.toLinearMap)
    (e.symm.injective.comp hi)
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨(g.trans e).toContinuousLinearEquiv,fun s => ?_⟩
  have h := hg (a s)
  rw [LinearEquiv.trans_apply,a.symm_apply_apply] at h
  change e.symm (d s) = g (s,0) at h
  change e (g (s,0)) = _
  rw [← h,e.apply_symm_apply]

abbrev clip : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

lemma clip_val (s : unitInterval) : clip s.val = s := projIcc_of_mem _ s.property

lemma thickLocal (cl : ClosedSpace M) (dim : M.dim = q+(r+1)) (α : ℝ → M)
    (p : ℝ) (hs : ∀ᶠ t in 𝓝 p, ContDiffAt ℝ ∞ (Ch M α p ∘ α) t)
    (hi : Function.Injective (fderiv ℝ (Ch M α p ∘ α) p))
    (hc : ContinuousAt α p) :
    ∃ u : Coord q r → M, ∀ᶠ s in 𝓝 p, Good M α u s := by
  let c := Ch M α p
  let F := c ∘ α
  let x := atTime q r p
  obtain ⟨A,hA⟩ := completeLine dim _ hi
  let π := ContinuousLinearMap.fst ℝ ℝ (V q × V r)
  let L := ContinuousLinearMap.inl ℝ ℝ (V q × V r)
  let u : Coord q r → Fin M.dim → ℝ := fun z => F z.1 + (A z - A (L z.1))
  have ax (s : ℝ) : u (atTime q r s) = c (α s) := by
    change F s + (A (s,0) - A (s,0)) = F s
    simp
  have sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z := by
    filter_upwards [continuousAt_fst.eventually hs] with z hz
    exact (hz.comp z contDiffAt_fst).add (A.contDiff.contDiffAt.sub
      ((A.contDiff.comp (L.contDiff.comp π.contDiff)).contDiffAt))
  have hd : HasFDerivAt u A.toContinuousLinearMap x := by
    have hF : HasFDerivAt F (fderiv ℝ F p) p :=
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h := (hF.comp (f := π) x π.hasFDerivAt).add
      ((A.hasFDerivAt (x := x)).sub (A.hasFDerivAt.comp (f := L ∘ π) x
        (L.hasFDerivAt.comp (f := π) x π.hasFDerivAt)))
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro z
    change A z = fderiv ℝ F p z.1 + (A z - A (z.1,0))
    rw [hA,add_comm,sub_add_cancel]
  have hreg := fromChart (α p) (f := u) (x := x)
    (by rw [show u x = c (α p) from ax p]; exact target_open cl _) sm ⟨A,hd.fderiv.symm⟩
  refine ⟨c.symm ∘ u,?_⟩
  filter_upwards [timeCont.continuousAt.eventually (regular_near hreg),
    hc (extChartAt_source_mem_nhds (I := M.model) (α p))] with t rt ht
  exact ⟨by rw [Function.comp_apply,ax,c.left_inv ht],rt⟩

open SmoothManifolds.TransverseHomotopyData
local instance : ChartedSpace Half unitInterval := chartsI

lemma intervalAffine (c : BandArcSpec.Interval) (t : unitInterval) :
    ∃ (e : ℝ → Fin 1 → ℝ), ContDiff ℝ ∞ e ∧
    (∀ s, Function.Injective (fderiv ℝ e s)) ∧
    ∀ s : unitInterval, extChartAt (segment c).model t s = e s.val := by
  let l : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  have inj : Function.Injective l := fun a b h => congrFun h 0
  have hc : chartAt Half t = intervalLeftChart ∨ chartAt Half t = intervalRightChart :=
    chart_mem_atlas Half t
  rcases hc with hc|hc
  · refine ⟨l,l.contDiff,fun s => by rw [l.hasFDerivAt.fderiv]; exact inj,fun s => ?_⟩
    change c.model (chartAt Half t s) = _
    rw [hc,c.inclusion]
    rfl
  · refine ⟨fun s => (1 : Fin 1 → ℝ) - l s,contDiff_const.sub l.contDiff,fun s => ?_,fun s => ?_⟩
    · change Function.Injective (fderiv ℝ ((fun _ : ℝ => (1 : Fin 1 → ℝ)) - ⇑l) s)
      rw [((hasFDerivAt_const (𝕜 := ℝ) (1 : Fin 1 → ℝ) s).sub l.hasFDerivAt).fderiv,zero_sub]
      exact fun _ _ h => inj (neg_injective h)
    change c.model (chartAt Half t s) = _
    rw [hc,c.inclusion]
    rfl

lemma interiorChart (cl : ClosedSpace M) (dim : M.dim = q+(r+1)) (c : BandArcSpec.Interval)
    (a : unitInterval → M) (ha : GEO12.Embedding (segment c) M a)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ u : Coord q r → M, ∀ᶠ s in 𝓝 p, Good M (a ∘ clip) u s := by
  let t : unitInterval := ⟨p,hp.1.le,hp.2.le⟩
  let I := (segment c).model
  let : IsManifold I ∞ unitInterval := c.regular
  let e := extChartAt I t
  let C := extChartAt M.model (a t)
  have hcp : clip p = t := clip_val t
  have ti : I.IsInteriorPoint t := by
    apply (I.isInteriorPoint_iff_not_isBoundaryPoint t).mpr
    intro h
    rcases BandArcs.segmentBoundary c h with e|e
    · exact hp.1.ne' (congrArg Subtype.val e)
    · exact hp.2.ne (congrArg Subtype.val (show t = 1 from e))
  have ht := extChartAt_target_mem_nhdsWithin (I := I) t
  rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint ti)] at ht
  let F := C ∘ a ∘ e.symm
  have he : ∀ᶠ z in 𝓝 (e t), ContMDiffAt 𝓘(ℝ,Fin 1 → ℝ) I ∞ e.symm z := by
    filter_upwards [eventually_mem_nhds_iff.mpr ht] with y hy
    exact (contMDiffOn_extChartAt_symm (I := I) t).contMDiffAt hy
  have hh := he.self_of_nhds.continuousAt.tendsto
  rw [e.left_inv (mem_extChartAt_source _)] at hh
  have sm : ∀ᶠ z in 𝓝 (e t), ContDiffAt ℝ ∞ F z := by
    filter_upwards [he,((ha.1.1 t).continuousAt.tendsto.comp hh)
      (extChartAt_source_mem_nhds (I := M.model) (a t))] with z hz hC
    rw [extChartAt_source] at hC
    exact ((contMDiffAt_extChartAt' (I := M.model) hC).comp z
      ((ha.1.1 _).comp z hz)).contDiffAt
  have inj := ha.1.2 t
  rw [mfderiv,ite_eq_left ((ha.1.1 t).mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint ti)] at inj
  have hi : Function.Injective (fderiv ℝ F (e t)) := inj
  obtain ⟨l,dl,il,el⟩ := intervalAffine c t
  have ep : e t = l p := el t
  rw [ep] at sm hi
  have hc : Continuous clip := continuous_projIcc
  have hc' : ContinuousAt clip p := hc.continuousAt
  have src : ∀ᶠ s in 𝓝 p, clip s ∈ e.source :=
    hc' (by rw [hcp]; exact extChartAt_source_mem_nhds (I := I) _)
  have eq : Ch M (a ∘ clip) p ∘ (a ∘ clip) =ᶠ[𝓝 p] F ∘ l := by
    filter_upwards [src,Ioo_mem_nhds hp.1 hp.2] with s hs h
    have ev : e (clip s) = l s := (el _).trans (congrArg l (by
      rw [show clip s = ⟨s,⟨h.1.le,h.2.le⟩⟩ from projIcc_of_mem _ _]))
    change extChartAt M.model (a (clip p)) (a (clip s)) = C (a (e.symm (l s)))
    rw [hcp,← ev,e.left_inv hs]
  apply thickLocal cl dim
  · filter_upwards [eq.eventuallyEq_nhds,dl.continuous.continuousAt.eventually sm]
      with s es ds using (ds.comp s dl.contDiffAt).congr_of_eventuallyEq es
  · rw [eq.fderiv_eq,fderiv_comp p (sm.self_of_nhds.differentiableAt (by simp))
      (dl.differentiable (by simp) p)]
    exact hi.comp (il p)
  exact (ha.2.continuous.comp hc).continuousAt
end Interior
section EndCharts
open SmoothManifolds.ModelData

section Plots
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : X → M} {i : X → E}
    (h : openProduct (ambient i) (charts M.presentation) j)
include h

lemma plotForward {F : Coord q r → X} {x : Coord q r}
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (i ∘ F) z) :
    ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ (j ∘ F) x := by
  let n := Module.finrank ℝ (Coord q r)
  let L : Euclidean n ≃L[ℝ] Coord q r := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,n])
  let s := (univ : Set (Euclidean n))
  let z : s := ⟨L.symm x,trivial⟩
  let φ : s → Coord q r := L ∘ Subtype.val
  let ψ : Coord q r → s := fun y => ⟨L.symm y,trivial⟩
  have hφ : φ ∘ ψ = id := funext fun _ => L.apply_symm_apply _
  have hψ : ContinuousAt ψ x := (L.symm.continuous.subtype_mk _).continuousAt
  have pp : Atlas.Plot φ z := ⟨univ,isOpen_univ,trivial,L,L.contDiff.contDiffOn,EventuallyEq.rfl⟩
  have hp : charts M.presentation s (j ∘ F ∘ φ) z := by
    apply (h.2 _ n s (F ∘ φ) z rfl).mp
    apply Rounding.plot_comp_near pp (H := i ∘ F)
    · change ∀ᶠ y in 𝓝 (L (L.symm x)), _
      rw [L.apply_symm_apply]; exact hs
    · exact EventuallyEq.rfl
  have eq : (j ∘ F ∘ φ) ∘ ψ = j ∘ F := by
    rw [Function.comp_assoc,Function.comp_assoc,hφ,Function.comp_id]
  have hc : ContinuousAt (j ∘ F) x := eq ▸ hp.1.comp (x := x) hψ
  refine contMDiffAt_iff_target.mpr ⟨hc,?_⟩
  have H := Atlas.plotChart (M := M) hp
  have hz : (j ∘ F ∘ φ) z = (j ∘ F) x := congrFun eq x
  rw [hz] at H
  obtain ⟨U,ho,hu,G,hG,eG⟩ := H
  have hd : ContDiffAt ℝ ∞ (G ∘ L.symm) x :=
    (hG.contDiffAt (ho.mem_nhds hu)).comp x L.symm.contDiff.contDiffAt
  apply ContDiffAt.contMDiffAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hψ.eventually eG] with y hy
  exact ((congrArg (extChartAt M.model ((j ∘ F) x)) (congrFun eq y)).symm.trans hy.symm)

lemma plotBack [Nonempty X] (x : X) :
    ContMDiffAt M.model 𝓘(ℝ,E) ∞ (i ∘ Function.invFun j) (j x) := by
  apply BandArcs.smoothVector
  intro d s g y hy hg
  let inv := Function.invFun j
  have he : j ∘ (inv ∘ g) =ᶠ[𝓝 y] g := by
    filter_upwards [hg.1.eventually (h.1.isOpen_range.eventually_mem
      (show g y ∈ range j from ⟨x,hy.symm⟩))] with t ht
    exact Function.invFun_eq ht
  apply (h.2 _ d s (inv ∘ g) y rfl).mpr
  apply Atlas.chartPlot (M := M) (hg.1.congr he.symm)
  rw [he.eq_of_nhds]
  exact (Atlas.plotChart (M := M) hg).comp isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (he.symm.fun_comp _)
end Plots

lemma sphereProjection {p : ℕ} {u : S p} (D : DiskChart p u) :
    ∃ g : V (p+1) → V p, ContDiffAt ℝ ∞ g u.val ∧
      ∀ᶠ z in 𝓝 (0 : V p), g (D.e z).val = z := by
  let a : V (p+1) → Rounding.ambientSpace p 0 := fun v => (v,0)
  let f := Rounding.normalizeFirst (q := 0) u ∘ a
  have hn : (a u.val).1 ≠ 0 := ne_zero_of_mem_unit_sphere u
  have sm : ContMDiffAt 𝓘(ℝ,V (p+1)) (model p 0) ∞ f u.val :=
    (Rounding.smooth_normalize u hn).comp _ ((contDiff_id.prodMk contDiff_const).contMDiff _)
  have eq (w : S p) : (f w.val).1 = w :=
    congrArg Prod.fst (Rounding.normalize_inc u (w,(0 : V 1)))
  refine ⟨fun v => D.e.symm (f v).1,?_,?_⟩
  · have h : (f u.val).1 ∈ D.e.target := by
      rw [eq]; simpa only [D.base] using D.e.map_source D.zero
    exact ((D.inverse.contMDiffAt (D.e.open_target.mem_nhds h)).comp (f := fun y => (f y).1) u.val sm.fst).contDiffAt
  filter_upwards [D.e.open_source.mem_nhds D.zero] with z hz
  rw [eq,D.e.left_inv hz]

lemma diskSmooth {p : ℕ} {u : S p} (D : DiskChart p u) {v : V p}
    (hv : v ∈ D.e.source) : ContDiffAt ℝ ∞ (fun z => (D.e z).val) v := by
  let : Fact (Module.finrank ℝ (V (p+1)) = p+1) := ⟨by simp [V]⟩
  exact ((contMDiff_coe_sphere (n := p) (D.e v)).comp v
    (D.smooth.contMDiffAt (D.e.open_source.mem_nhds hv))).contDiffAt

lemma regularOfInverse (dim : M.dim = q+(r+1)) {f : Coord q r → M} {x : Coord q r}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ f z)
    (g : M → Coord q r) (hg : ContMDiffAt M.model 𝓘(ℝ,Coord q r) ∞ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : Regular M f x := by
  have hin : Function.Injective (mfderiv 𝓘(ℝ,Coord q r) M.model f x) := by
    have e := he.mfderiv_eq (I := 𝓘(ℝ,Coord q r)) (I' := 𝓘(ℝ,Coord q r))
    rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
      (h.self_of_nhds.mdifferentiableAt (by simp)),mfderiv_id] at e
    intro a b hab
    have eq := congrArg (mfderiv M.model 𝓘(ℝ,Coord q r) g (f x)) hab
    exact (DFunLike.congr_fun e a).symm.trans (eq.trans (DFunLike.congr_fun e b))
  refine ⟨h,hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ,Coord q r) M.model f x).toLinearMap) ?_).mp hin⟩
  change Module.finrank ℝ (Coord q r) = Module.finrank ℝ (Fin M.dim → ℝ)
  simp [Coord,V,Module.finrank_prod,dim]; omega

lemma radialEnd {A : Datum M q r} (L : BandArcSpec.Collar A) {u : S q} {w : S r}
    (U : DiskChart q u) (W : DiskChart r w) (p : ℝ)
    (a b : ℝ → ℝ) (da : ContDiff ℝ ∞ a) (db : ContDiff ℝ ∞ b)
    (ba : Function.LeftInverse b a) (ha : a p ∈ Ioo (-L.germ.width) L.germ.width) :
    ∃ f : Coord q r → M, Regular M f (atTime q r p) ∧
      ∀ᶠ z in 𝓝 (atTime q r p), Radial L (U.e z.2.1) (W.e z.2.2) (a z.1) (f z) := by
  classical
  let x := atTime q r p
  let T := Ioo (-L.germ.width) L.germ.width
  let X := Rounding.Band q r L.germ.width
  let E := V (q+1) × V (r+1) × ℝ
  let i : X → E := Rounding.bandInc
  let j : X → M := L.germ.radial
  let : Nonempty X := ⟨((u,w),⟨a p,ha⟩)⟩
  have hj : openProduct (ambient i) (charts M.presentation) j := L.germ.patch
  let t : ℝ → T := fun s => if h : a s ∈ T then ⟨a s,h⟩ else ⟨a p,ha⟩
  let F : Coord q r → X := fun z => ((U.e z.2.1,W.e z.2.2),t z.1)
  have ht : ∀ᶠ z in 𝓝 x, (t z.1).val = a z.1 := by
    have hc : Continuous (fun z : Coord q r => a z.1) := da.continuous.comp continuous_fst
    filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds ha)] with z hz
    change a z.1 ∈ T at hz
    simp only [t,dite_eq_left hz]
  have hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (i ∘ F) z := by
    have c₁ : ContinuousAt (fun z : Coord q r => z.2.1) x := by fun_prop
    have c₂ : ContinuousAt (fun z : Coord q r => z.2.2) x := by fun_prop
    filter_upwards [c₁ (U.e.open_source.mem_nhds U.zero),
      c₂ (W.e.open_source.mem_nhds W.zero),ht.eventually_nhds] with z hz hw he
    have sf := (diskSmooth U hz).comp z contDiffAt_snd.fst
    have sg := (diskSmooth W hw).comp z contDiffAt_snd.snd
    have st : ContDiffAt ℝ ∞ (fun y : Coord q r => (t y.1).val) z :=
      (da.contDiffAt.comp z contDiffAt_fst).congr_of_eventuallyEq he
    exact sf.prodMk (sg.prodMk st)
  refine ⟨j ∘ F,?_,ht.mono fun z hz => ⟨t z.1,hz,rfl⟩⟩
  obtain ⟨P,hP,eP⟩ := sphereProjection U
  obtain ⟨Q,hQ,eQ⟩ := sphereProjection W
  let K : E → Coord q r := fun y => (b y.2.2,P y.1,Q y.2.1)
  have dk : ContDiffAt ℝ ∞ K (i (F x)) := by
    have eq : i (F x) = (u.val,w.val,(t p).val) := by
      change ((U.e 0).val,(W.e 0).val,(t p).val) = _
      rw [U.base,W.base]
    rw [eq]
    exact (db.contDiffAt.comp _ contDiffAt_snd.snd).prodMk
      ((hP.comp (u.val,w.val,(t p).val) contDiffAt_fst).prodMk (hQ.comp (u.val,w.val,(t p).val) contDiffAt_snd.fst))
  let inv := Function.invFun j
  have left : Function.LeftInverse inv j := Function.leftInverse_invFun hj.1.injective
  apply regularOfInverse A.dim _ (K ∘ i ∘ inv)
  · have di : ContMDiffAt M.model 𝓘(ℝ,E) ∞ (i ∘ inv) (j (F x)) := plotBack hj _
    have eq : (i ∘ inv) (j (F x)) = i (F x) := congrArg i (left _)
    exact (show ContDiffAt ℝ ∞ K ((i ∘ inv) (j (F x))) by rw [eq]; exact dk).contMDiffAt.comp
      (j (F x)) di
  · have c₁ : ContinuousAt (fun z : Coord q r => z.2.1) x := by fun_prop
    have c₂ : ContinuousAt (fun z : Coord q r => z.2.2) x := by fun_prop
    filter_upwards [c₁.eventually eP,c₂.eventually eQ,ht] with z ep eq ez
    change K (i (inv (j (F z)))) = z
    rw [left _]
    change (b (t z.1).val,P (U.e z.2.1).val,Q (W.e z.2.2).val) = z
    rw [ez,ba _,ep,eq]
  · exact hd.eventually_nhds.mono fun z hz => plotForward hj hz

lemma endGood {A : Datum M q r} (L : BandArcSpec.Collar A) {u : S q} {w : S r}
    (U : DiskChart q u) (W : DiskChart r w) (p : unitInterval)
    (a : ℝ → ℝ) (α : unitInterval → M) (f : Coord q r → M)
    (hα : ∀ᶠ t in 𝓝 p, Radial L u w (a t.val) (α t))
    (hr : Regular M f (line q r p))
    (hf : ∀ᶠ z in 𝓝 (line q r p), Radial L (U.e z.2.1) (W.e z.2.2) (a z.1) (f z)) :
    ∀ᶠ t in 𝓝 p.val, t ∈ Icc (0:ℝ) 1 → Good M (α ∘ clip) f t := by
  have ct : Tendsto clip (𝓝 p.val) (𝓝 p) := by
    simpa only [clip_val] using (show Continuous clip from continuous_projIcc).continuousAt
      (x := p.val) |>.tendsto
  have ca : ContinuousAt (atTime q r) p.val := timeCont.continuousAt
  filter_upwards [ct.eventually hα,ca.eventually (regular_near hr),ca.eventually hf]
    with t h₁ h₂ h₃
  intro ht
  refine ⟨?_,h₂⟩
  change Radial L (U.e 0) (W.e 0) (a t) (f (atTime q r t)) at h₃
  rw [U.base,W.base] at h₃
  obtain ⟨s,hs,eq⟩ := h₃
  obtain ⟨v,hv,ev⟩ := h₁
  have val : (clip t).val = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  rw [val] at hv
  have he : s = v := Subtype.ext (hs.trans hv.symm)
  rw [Function.comp_apply,eq,ev,he]

variable {n : ℕ} {I J K : Type} {c : BandArcSpec.Interval}
    {T : I → Datum M q r} {A : J → Datum M q r} {F : K → Datum M q r}
    {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
    {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}

theorem germExists (cl : ClosedSpace M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (H : BandArcSpec.System c T A F i j x y γ) (k : Fin n) (ε : ℤˣ) :
    Nonempty (ProductGerm H k ε) := by
  obtain ⟨E,h₀,h₁⟩ := chooseEnds H hq k ε
  let B := H.L (.inr (.inl (j k)))
  let C := H.L (.inl (i k))
  let a := fun t : ℝ => E.a*t
  let b := fun t : ℝ => (H.d k).val + E.b*(1-t)
  obtain ⟨f,rf,ef⟩ := radialEnd B E.left E.src 0 a (fun s => s/E.a)
    (by unfold a; fun_prop) (by fun_prop)
    (fun t => mul_div_cancel_left₀ _ E.apos.ne') (by
      simp only [a,mul_zero]; exact ⟨neg_lt_zero.mpr B.germ.small.1,B.germ.small.1⟩)
  obtain ⟨g,rg,eg⟩ := radialEnd C E.right E.dst 1 b (fun s => 1-(s-(H.d k).val)/E.b)
    (by unfold b; fun_prop) (by fun_prop) (by
      intro t
      dsimp [b]
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ E.bpos.ne',sub_sub_cancel]) (by
      simp only [b,sub_self,mul_zero,add_zero]; exact (H.d k).property)
  let α := (H.arc k : unitInterval → M)
  have hleft := endGood B E.left E.src 0 a α f h₀ rf ef
  have hright := endGood C E.right E.dst 1 b α g h₁ rg eg
  obtain ⟨w,L,hw,hl,ht⟩ := whole (α := α ∘ clip) cl hq hr hleft hright
    (interiorChart cl (A (j k)).dim c α (H.smooth k))
  have reg (t : unitInterval) : Regular M w (line q r t) := (hw _ t.property).2
  let E' : Ends H k ε := { E with dst := rechart E.dst L }
  refine ⟨⟨E',w,?_,fun t => (nearRegular (reg t)).2,fun t => (nearRegular (reg t)).1,?_,?_⟩⟩
  · intro t
    exact (hw _ t.property).1.trans (congrArg α (clip_val t))
  · filter_upwards [ef,hl] with z hz eq
    rw [eq]
    exact hz
  · have ct := (changeAngle q L).continuous.continuousAt (x := atTime q r 1) |>.tendsto
    rw [angleFix] at ct
    filter_upwards [ht,ct.eventually eg] with z eq hz
    rw [eq]
    exact hz

theorem result : BandTubeSpec.result := by
  intro c M q r cl _ _ hq hr I J K _ _ _ T A F family _ n i j x y γ ε H
  let : CompactSpace M := cl.1
  exact assemble (fun k => Classical.choice (germExists cl hq hr H k (ε k)))

end EndCharts
end IndexGeometry.TOP08.BandTubes

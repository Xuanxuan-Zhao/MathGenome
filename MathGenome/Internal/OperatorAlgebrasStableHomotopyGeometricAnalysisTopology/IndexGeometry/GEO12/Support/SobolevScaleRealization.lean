import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScaleRealization

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate ContDiff
namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} (hM : Closed M) (h : E.Metric)

def basisField (E : SmoothBundle M K) (a : M) (i : Fin E.rank) (x : M) :=
  (E.coord a x).symm (Pi.single i 1)

def gramAt (a x : M) : Matrix (Fin E.rank) (Fin E.rank) ℂ :=
  fun i j => scalarHom K (h.h x (basisField E a j x) (basisField E a i x))

theorem scalar_star (z : K) : scalarHom K (star z) = conj (scalarHom K z) := by
  change scalarHom K (conj z) = _
  apply Complex.ext <;> simp [scalarHom,complexify]

theorem metric_expand (a x : M) (u v : E.fiber x) :
    scalarHom K (h.h x u v) =
      ∑ i, scalarHom K (E.coord a x u i) * scalarHom K (h.h x (basisField E a i x) v) := by
  let e := E.coord a x
  let L : E.fiber x →ₗ[K] K := {
    toFun := fun z => h.h x z v
    map_add' := fun _ _ => h.add x _ _ _
    map_smul' := fun _ _ => h.linear x _ _ _ }
  have hu : ∑ i, e u i • basisField E a i x = u := by
    apply e.injective
    rw [map_sum]
    funext k
    simp [Finset.sum_apply,Pi.single_apply,basisField,e]
  change scalarHom K (L u) = _
  conv => lhs; rw [← hu]
  simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rfl

def cvec (E : SmoothBundle M K) (a x : M) (v : E.fiber x) :=
  fun i => scalarHom K (E.coord a x v i)

theorem gram_eval (a x : M) (u v : E.fiber x) :
    fiberPair (gramAt h a x) (cvec E a x u) (cvec E a x v) = scalarHom K (h.h x u v) := by
  rw [h.hermitian x v u,scalar_star,metric_expand h a,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,h.hermitian x u (basisField E a i x),scalar_star,starRingEnd_self_apply,
    metric_expand h a]
  congr 1
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem split_vec (E : SmoothBundle M K) (a x : M) (z : Fin E.rank → ℂ) :
    ∃ u v : E.fiber x, z = cvec E a x u + Complex.I • cvec E a x v ∧
      (v = 0 ∨ (RCLike.I : K) = 0) := by
  let e := E.coord a x
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hi|hi
  · refine ⟨e.symm (fun i => ((z i).re : K)),e.symm (fun i => ((z i).im : K)),?_,Or.inr hi⟩
    funext i
    simp only [cvec,e,LinearEquiv.apply_symm_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      scalar_real,mul_comm Complex.I,Complex.re_add_im]
  · refine ⟨e.symm (fun i => projectScalar K (z i)),0,?_,Or.inl rfl⟩
    have he : scalarHom K RCLike.I = Complex.I := by
      apply Complex.ext <;> simp [scalarHom,complexify,hi]
    funext i
    simp [cvec,e,projectScalar,scalar_real,he,Complex.re_add_im]

theorem pair_expand {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (u v w t : Fin r → ℂ) :
    fiberPair G (u + Complex.I • v) (w + Complex.I • t) =
      fiberPair G u w + Complex.I * fiberPair G v w -
      Complex.I * fiberPair G u t + fiberPair G v t := by
  simp only [fiberPair,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,Complex.conj_I,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination -conj (t i) * (G.mulVec v i) * Complex.I_sq

theorem metric_zero (x : M) (v : E.fiber x) : h.h x 0 v = 0 := by
  simpa using h.linear x 0 v v

theorem gram_positive (a x : M) (z : Fin E.rank → ℂ) (hz : z ≠ 0) :
    0 < (fiberPair (gramAt h a x) z z).re := by
  obtain ⟨u,v,rfl,hv⟩ := split_vec E a x z
  rw [pair_expand,gram_eval,gram_eval,gram_eval,gram_eval]
  have hi : (scalarHom K (h.h x v u)).im = 0 := by
    rcases hv with rfl|hi
    · rw [metric_zero,map_zero,Complex.zero_im]
    · change RCLike.im _ = _
      simpa [hi] using (RCLike.mul_im_I_ax (h.h x v u)).symm
  have hj : (scalarHom K (h.h x u v)).im = 0 := by
    rw [h.hermitian,scalar_star,Complex.conj_im,hi,neg_zero]
  simp only [Complex.add_re,Complex.sub_re,Complex.I_mul_re,hi,hj,neg_zero,add_zero,sub_zero]
  change 0 < RCLike.re (h.h x u u) + RCLike.re (h.h x v v)
  by_cases hu : u = 0
  · subst u
    rw [metric_zero,map_zero,zero_add]
    apply h.positive
    intro hv
    apply hz
    subst v
    ext
    simp [cvec]
  by_cases hv' : v = 0
  · subst v
    rw [metric_zero,map_zero,add_zero]
    exact h.positive _ _ hu
  exact add_pos (h.positive _ _ hu) (h.positive _ _ hv')

theorem gram_change (a b x : M) (z w : Fin E.rank → ℂ) :
    fiberPair (gramAt h b x) z w = fiberPair (gramAt h a x)
      ((matrixAt E a b x).mulVec z) ((matrixAt E a b x).mulVec w) := by
  obtain ⟨u,v,rfl,_⟩ := split_vec E b x z
  obtain ⟨p,q,rfl,_⟩ := split_vec E b x w
  have he (r : E.fiber x) : (matrixAt E a b x).mulVec (cvec E b x r) =
      cvec E a x r := matrixAt_apply E a b x r
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,he,pair_expand,gram_eval]

def atlasMetric : JointExpansions.AN19.HermitianMetric (frames E hM) where
  gram a t := gramAt h a ((bundleChart E hM a).symm t)
  smooth a i j := by
    have hs (l : Fin E.rank) : E.SectionOn (E.patch a) (basisField E a l) := by
      intro b k
      rw [inter_comm]
      exact E.transition b a _ k
    have hd := (h.smooth _ (E.opened a) _ _ (hs j) (hs i)).comp (invSmooth E hM a)
      (fun _ hy => ((bundleChart E hM a).map_target hy).2)
    exact smoothComplexify.comp_contDiffOn hd.contDiffOn
  hermitian a t _ i j := by
    unfold gramAt
    rw [h.hermitian,scalar_star]
  positive a t _ := gram_positive h a _
  glue a b t ht v w := by
    have he : (bundleChart E hM a).symm (transition (bundleAtlas E hM) a b t) =
        (bundleChart E hM b).symm t := (bundleChart E hM a).left_inv ht.2
    rw [he]
    exact gram_change h a b _ v w

lemma pair_integrable {n r : ℕ} {A : SmoothAtlas n} {B : FrameBundle A r}
    (G : JointExpansions.AN19.HermitianMetric B) (μ : JointExpansions.AN19.PositiveDensity A)
    {u v : BundleSection B} (hu : SmoothSection u) (hv : SmoothSection v)
    (a : A.Index) (χ : TestSpace (JointExpansions.AN19.patch A a)) :
    Integrable (fun y => χ y * fiberPair (G.gram a y) (chartValue u a y)
      (chartValue v a y) * (μ.weight a y : ℂ)) := by
  have hs : ContDiffOn ℝ ∞ (fun y => fiberPair (G.gram a y) (chartValue u a y)
      (chartValue v a y) * (μ.weight a y : ℂ)) (JointExpansions.AN19.patch A a : Set _) := by
    apply ContDiffOn.mul _ (Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth a))
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.mul (Complex.conjCLE.contDiff.comp_contDiffOn (chart_smooth hv a i))
    unfold Matrix.mulVec dotProduct
    exact ContDiffOn.sum fun j _ => (G.smooth a i j).mul (chart_smooth hu a j)
  apply (test_integrable hs χ).congr
  filter_upwards with y
  ring

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable (P : Partition E univ) (ν : DensityMeasure d)

theorem atlas_pair (u v : E.Section) :
    hermitianPairing (localization hM P) (atlasMetric hM h) (atlasDensity E hM d)
      (fieldSection hM u.val) (fieldSection hM v.val) =
      scalarHom K (l2Pair ν h univ u.val v.val) := by
  let F := fun j x => (P.cut j x : ℂ) * scalarHom K (h.h x (u.val x) (v.val x))
  let G := fun (j : Fin P.count) (y : Eucl M) =>
    localCut hM P j y * fiberPair ((atlasMetric hM h).gram (P.center j) y)
      (chartValue (fieldSection hM u.val) (P.center j) y)
      (chartValue (fieldSection hM v.val) (P.center j) y) *
      ((atlasDensity E hM d).weight (P.center j) y : ℂ)
  have hh (j : Fin P.count) : Integrable (F j) ν.μ ∧
      (∫ x, F j x ∂ν.μ) = ∫ y, G j y := by
    let a := P.center j
    let c := bundleChart E hM a
    have hz (x : M) (hx : x ∉ patch E a) : F j x = 0 := by
      have he : P.cut j x = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun h => P.subordinate j h) hx)
      simp [F,he]
    apply density_integral hM ν a _ _ _ _ _ (pair_integrable (atlasMetric hM h)
      (atlasDensity E hM d) (smooth_fieldSection hM u) (smooth_fieldSection hM v)
      a (localCut hM P j))
    · exact fun x hx => hz x (fun h => hx h.1)
    · intro y hy
      have hn : WithLp.toLp 2 y ∉ tsupport (localCut hM P j) :=
        fun h => hy ((localCut hM P j).tsupport_subset h).1.2
      simp only [image_eq_zero_of_notMem_tsupport hn,zero_mul]
    · intro x hx
      change _ = G j (c x)
      by_cases hp : x ∈ patch E a
      · have hs := (bundleSource E hM a x).mpr hp
        have hc (w : E.Section) : chartValue (fieldSection hM w.val) a (c x) =
            cvec E a x (w.val x) := by
          unfold chartValue
          rw [dite_eq_left (show c x ∈ JointExpansions.AN19.patch (bundleAtlas E hM) a from c.map_source hs)]
          change cvec E a (c.symm (c x)) (w.val _) = _
          rw [c.left_inv hs]
        have hl : localCut hM P j (c x) = (P.cut j x : ℂ) := localCut_apply hM P j x hp
        unfold G
        rw [hc,hc,hl]
        change _ = _ * fiberPair (gramAt h a (c.symm (c x))) _ _ * (rho d a (c.symm (c x)) : ℂ)
        rw [c.left_inv hs,gram_eval]
        exact mul_comm _ _
      · have hn : c x ∉ tsupport (localCut hM P j) := by
          intro ht
          have hm : (chart a).symm (chart a x) ∈ E.patch a :=
            ((localCut hM P j).tsupport_subset ht).2
          rw [(chart a).left_inv hx] at hm
          exact hp ⟨hx,hm⟩
        simp only [G,hz x hp,image_eq_zero_of_notMem_tsupport hn,mul_zero,zero_mul]
  change (∑ j, ∫ y, G j y) = _
  have he : (fun x => ∑ j, F j x) = fun x => scalarHom K (h.h x (u.val x) (v.val x)) := by
    funext x
    simp only [F,← Finset.sum_mul,← Complex.ofReal_sum,P.unity x (mem_univ x),
      Complex.ofReal_one,one_mul]
  have hi := integrable_finsetSum Finset.univ (fun j _ => (hh j).1)
  rw [he] at hi
  have hk := (scalarProjection K).integrable_comp hi
  have hk' : Integrable (fun x => h.h x (u.val x) (v.val x)) ν.μ := by
    apply hk.congr
    filter_upwards with x
    exact RCLike.re_add_im _
  rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => (hh j).2),
    ← integral_finsetSum _ (fun j _ => (hh j).1),he,l2Pair,Measure.restrict_univ]
  exact (complexifyCLM K).integral_comp_comm hk'

attribute [local instance] compactAtlas
open SobolevCore (factor)
variable {s : ℝ}

theorem regular_repr (u : Space d P s) (f : E.Section) (hu : Regular ν f.val u.val) :
    RepresentsSection (fieldSection hM f.val) (chartMember hM P s u).val := by
  obtain ⟨w,hw⟩ := smooth_inclusion s _ (smooth_fieldSection hM f)
  obtain ⟨z,rfl⟩ := chartMember_exists (d := d) hM P s w (represents_range hM P ν f.val _ hw)
  have he : u = z := Subtype.ext (regular_unique hu (represents_regular hM P ν f.val _ hw))
  rwa [he]

include hM in
theorem real_weighted (hi : (RCLike.I : K) = 0) (u : Distn E d)
    (j : Fin P.count) (i : Fin E.rank) (ξ : X M) :
    weighted P s u j i (-ξ) = conj (weighted P s u j i ξ) := by
  have hr (z : K) : conj (complexify z) = complexify z := by
    have hz : RCLike.im z = 0 := by simpa [hi] using (RCLike.mul_im_I_ax z).symm
    apply Complex.ext <;> simp [complexify,hz]
  have he (y : X M) : frequency (-ξ) y = -frequency ξ y := by simp [frequency]
  have hn (χ : M → ℝ) (f : X M → K) :
      liftTest E d (P.center j) i χ (fun y => -f y) =
        -liftTest E d (P.center j) i χ f := by
    funext x
    by_cases hx : x ∈ patch E (P.center j) <;> simp [liftTest,hx]
    ext v
    simp
  have ha (f : DualField E) : u.act (-f) = -u.act f := by
    have hn1 (g : DualField E) : (-1 : K) • g = -g := by ext x v; simp
    by_cases hf : Test E univ f
    · simpa only [hn1,neg_one_mul] using u.linear (-1) f hf
    · have hh : ¬ Test E univ (-f) := fun h => hf (by simpa only [hn1,neg_neg] using test_scale hM h (-1))
      rw [u.outside _ hf,u.outside _ hh,neg_zero]
  have hneg (z : K) : complexify (-z) = -complexify z := map_neg (scalarHom K) z
  simp only [weighted,transform,Pi.neg_apply,neg_sq,he,Real.cos_neg,Real.sin_neg,
    RCLike.ofReal_neg,hn,ha,hneg,map_mul,map_sub,Complex.conj_ofReal,hr,Complex.conj_I]
  ring

theorem reflected_inner {n : ℕ} {f g : JointExpansions.AN19.E n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ef : ∀ x, f (-x) = conj (f x)) (eg : ∀ x, g (-x) = conj (g x)) :
    conj (inner ℂ (hf.toLp f) (hg.toLp g)) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  have he : inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, g x * conj (f x) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl
  rw [he,← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self (fun x => g x * conj (f x)) volume)
  simp only [ef,eg,map_mul]

theorem real_coords (hi : (RCLike.I : K) = 0) (u v : Space d P s) :
    let c := fun z => coords (localization hM P) (chartMember hM P s z)
    conj (inner ℂ (c u) (c v)) = inner ℂ (c u) (c v) := by
  dsimp only
  rw [PiLp.inner_apply,map_sum]
  refine Finset.sum_congr rfl fun ⟨j,i⟩ _ => ?_
  let C := comparisonData hM P
  let f := fun z : Space d P s => sobolevWeight s
    (localizedFourier ((localActions hM z.val).val (C.L.idx (C.enum j)) i) (C.L.cut (C.enum j)))
  have he (z : Space d P s) (x) : f z (-x) = conj (f z x) := by
    unfold f
    erw [weighted_match C z.val _ (matched hM z.val P) j i s]
    exact real_weighted hM P hi z.val j i _
  let hf := fun z : Space d P s => (chartMember hM P s z).property (C.L.idx (C.enum j)) i
    (C.L.cut (C.enum j))
  change conj (inner ℂ (factor M.dim • (hf u).toLp (f u))
    (factor M.dim • (hf v).toLp (f v))) = inner ℂ (factor M.dim • (hf u).toLp (f u))
    (factor M.dim • (hf v).toLp (f v))
  have hh : conj (inner ℂ ((hf u).toLp (f u)) ((hf v).toLp (f v))) = inner ℂ ((hf u).toLp (f u)) ((hf v).toLp (f v)) := reflected_inner (hf u) (hf v) (he u) (he v)
  have aux {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (r : ℝ) (x y : V)
      (e : conj (inner ℂ x y) = inner ℂ x y) : conj (inner ℂ (r • x) (r • y)) = inner ℂ (r • x) (r • y) := by
    rw [← Complex.coe_smul r x,← Complex.coe_smul r y,inner_smul_left,inner_smul_right]
    simp only [map_mul,Complex.conj_ofReal,e]
  exact aux _ _ _ hh

open scoped _root_.Manifold
theorem projected_section (w : BundleSection (frames E hM)) (hw : SmoothSection w) (c : ℂ) :
    ∃ u : E.Section, ∀ a (y : ↥(JointExpansions.AN19.patch (bundleAtlas E hM) a)) i, E.coord a ((bundleChart E hM a).symm y)
      (u.val ((bundleChart E hM a).symm y)) i = projectScalar K (c * w.val a y i) := by
  let b := bundleChart E hM
  have hx (x : M) : x ∈ (b x).source := (bundleSource E hM x x).mpr
    ⟨mem_extChartAt_source x,E.covers x⟩
  let z := fun a x (ha : x ∈ (b a).source) => w.val a ⟨b a x,(b a).map_source ha⟩
  let u : Field E := fun x => (E.coord x x).symm (fun i => projectScalar K (c * z x x (hx x) i))
  have he (a x : M) (ha : x ∈ (b a).source) (i : Fin E.rank) :
      E.coord a x (u x) i = projectScalar K (c * z a x ha i) := by
    have hg : z a x ha = (matrixAt E a x x).mulVec (z x x (hx x)) := by
      have hg := w.glue a x ⟨_,(b x).map_source (hx x)⟩ ⟨_,(b a).map_source ha⟩
        (((b a).left_inv ha).trans ((b x).left_inv (hx x)).symm)
      change z a x ha = (matrixAt E a x ((b x).symm (b x x))).mulVec _ at hg
      rwa [(b x).left_inv (hx x)] at hg
    rw [hg]
    let A := LinearMap.toMatrix' (changeFrame E a x x)
    let v := fun i => projectScalar K (c * z x x (hx x) i)
    have hl : E.coord a x (u x) i = (A.mulVec v) i := by
      rw [show A = _ from rfl,LinearMap.toMatrix'_mulVec]
      rfl
    rw [hl]
    change _ = scalarProjection K (c * ((scalarHom K).mapMatrix A |>.mulVec (z x x (hx x))) i)
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = projectScalar K (c * (scalarHom K (A i j) * _))
    rw [mul_left_comm,project_mul]
  have hs : E.SectionOn univ u := by
    intro a i
    apply contMDiffOn_of_locally_contMDiffOn
    intro x hx'
    refine ⟨(b x).source,(b x).open_source,hx x,?_⟩
    let S := (univ ∩ E.patch a) ∩ (b x).source
    have hu (j : Fin E.rank) : ScalarOn M S (fun y => E.coord x y (u y) j) := by
      have hc := (chart_smooth hw x j).contMDiffOn.comp (chartSmooth E hM x)
        (fun _ h => (b x).map_source h)
      have hd := (scalarProjection K).contDiff.contMDiff.comp_contMDiffOn
        ((ContinuousLinearMap.lsmul ℝ ℂ c).contDiff.contMDiff.comp_contMDiffOn hc)
      apply (hd.mono (show S ⊆ (b x).source from inter_subset_right)).congr
      intro y hy
      rw [he x y hy.2]
      change _ = projectScalar K (c * chartValue w x (b x y) j)
      unfold chartValue
      rw [dite_eq_left (show b x y ∈ JointExpansions.AN19.patch (bundleAtlas E hM) x from (b x).map_source hy.2)]
    have ht (j : Fin E.rank) := (E.transition a x (Pi.single j 1) i).mono
      (show S ⊆ E.patch a ∩ E.patch x from fun _ hy => ⟨hy.1.2,hy.2.2⟩)
    have hm (j : Fin E.rank) := (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) from by fun_prop).contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space (ht j) (hu j))
    apply (contMDiffOn_finsetSum (t := Finset.univ) (fun j _ => hm j)).congr
    intro y _
    have hm := congrFun (LinearMap.toMatrix'_mulVec (changeFrame E a x y) (E.coord x y (u y))) i
    simp only [changeFrame,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at hm
    exact hm.symm
  refine ⟨⟨u,hs⟩,fun a y i => ?_⟩
  refine (he a _ ((b a).map_target y.property) i).trans ?_
  unfold z
  have e : (⟨b a ((b a).symm y),(b a).map_source ((b a).map_target y.property)⟩ : ↥(JointExpansions.AN19.patch (bundleAtlas E hM) a)) = y := Subtype.ext ((b a).right_inv y.property)
  rw [e]

lemma repr_sum {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A r}
    {u v w : ClosedSobolev B s} {f g p : BundleSection B}
    (hu : RepresentsSection f u.val) (hv : RepresentsSection g v.val)
    (hw : RepresentsSection p w.val) (c : ℂ)
    (he : ∀ a y i, p.val a y i = f.val a y i + c * g.val a y i) :
    w = combine u v 1 c := by
  apply Subtype.ext
  suffices w.val.val = (combine u v 1 c).val.val by
    generalize w.val = w' at *
    generalize (combine u v 1 c).val = z at *
    cases w'
    cases z
    congr
  funext a i
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨F,hF,iF,eF⟩ := hu a i φ
  obtain ⟨G,hG,iG,eG⟩ := hv a i φ
  obtain ⟨H,hH,_,eH⟩ := hw a i φ
  change w.val.val a i φ = 1 * u.val.val a i φ + c * v.val.val a i φ
  rw [one_mul,eF,eG,eH]
  unfold testPairing
  rw [← integral_const_mul,← integral_add iF (iG.const_mul c)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ JointExpansions.AN19.patch A a
  · rw [show H y = F y + c * G y by
          rw [hH ⟨y,hy⟩,hF ⟨y,hy⟩,hG ⟨y,hy⟩,he]]
    ring
  · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (φ.tsupport_subset h))
    simp [hz]

def mc (R : Model d P s) (x : R.V) :=
  coords (localization hM P) (chartMember hM P s (R.e.symm x))

def regSet (R : Model d P s) := {x : R.V | ∃ v : E.Section, Regular ν v.val (R.e.symm x).val}

include ν in
theorem smooth_split (R : Model d P s) (w : ClosedSobolev (frames E hM) s)
    (hw : SmoothMember w) :
    ∃ x ∈ regSet P ν R, ∃ y ∈ regSet P ν R, ∃ c : ℂ, (c = 0 ∨ (c = Complex.I ∧ (RCLike.I : K) = 0)) ∧
      coords (localization hM P) w = mc hM P R x + c • mc hM P R y := by
  obtain ⟨p,hp,hr⟩ := hw
  obtain ⟨f,hf⟩ := projected_section hM p hp 1
  obtain ⟨g,hg⟩ := projected_section hM p hp (-Complex.I)
  obtain ⟨u,hu,us⟩ := smooth_regular hM P ν f
  obtain ⟨v,hv,vs⟩ := smooth_regular hM P ν g
  let U : Space d P s := ⟨u,us s⟩
  let V : Space d P s := ⟨v,vs s⟩
  obtain ⟨c,hc,ec⟩ : ∃ c : ℂ, (c = 0 ∨ (c = Complex.I ∧ (RCLike.I : K) = 0)) ∧
      ∀ z : ℂ, z = scalarHom K (projectScalar K (1 * z)) +
        c * scalarHom K (projectScalar K (-Complex.I * z)) := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hi|hi
    · refine ⟨Complex.I,Or.inr ⟨rfl,hi⟩,fun z => ?_⟩
      simp [projectScalar,hi,scalar_real,mul_comm Complex.I,Complex.re_add_im]
    · have e : scalarHom K RCLike.I = Complex.I := by
        apply Complex.ext <;> simp [scalarHom,complexify,hi]
      exact ⟨0,Or.inl rfl,fun z => by simp [projectScalar,e,scalar_real,Complex.re_add_im]⟩
  refine ⟨R.e U,⟨f,by simpa only [Equiv.symm_apply_apply] using hu⟩,
    R.e V,⟨g,by simpa only [Equiv.symm_apply_apply] using hv⟩,c,hc,?_⟩
  have he := repr_sum (regular_repr hM P ν U f hu) (regular_repr hM P ν V g hv) hr c
  have eq : w = combine (chartMember hM P s U) (chartMember hM P s V) 1 c := by
    apply he
    intro a y i
    change _ = scalarHom K (E.coord a ((bundleChart E hM a).symm y) (f.val _) i) +
      c * scalarHom K (E.coord a ((bundleChart E hM a).symm y) (g.val _) i)
    rw [hf,hg,← ec]
  rw [eq,coords_combine,one_smul]
  simp only [mc,Equiv.symm_apply_apply]

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

variable (R : Model d P s)
theorem mc_norm (x : R.V) : ‖mc hM P R x‖ = factor M.dim * ‖x‖ := by
  have hh : ‖mc hM P R x‖ = factor M.dim * (hNorm P s (R.e.symm x).val).toReal :=
    match_norm (comparisonData hM P) (R.e.symm x) _ (matched hM _ P)
  rw [hh,R.norm,R.e.apply_symm_apply,ENNReal.toReal_ofReal (norm_nonneg _)]

theorem mc_comb (x y : R.V) (a b : K) :
    mc hM P R (a • x + b • y) = scalarHom K a • mc hM P R x + scalarHom K b • mc hM P R y := by
  obtain ⟨z,hz,ha⟩ := scaledCoords_comb hM P s (R.e.symm x) (R.e.symm y) a b
  have he : z = R.e.symm (a • x + b • y) := by
    apply Subtype.ext
    apply action_ext
    intro f
    rw [ha,R.add_act,R.smul_act,R.smul_act]
  rw [he] at hz
  unfold scaledCoords at hz
  rw [smul_comm (scalarHom K a),smul_comm (scalarHom K b),← smul_add] at hz
  exact smul_right_injective _ (inv_ne_zero (factor_pos M.dim).ne') hz

theorem mc_sub (x y : R.V) :
    mc hM P R (x-y) = mc hM P R x - mc hM P R y := by
  simpa [sub_eq_add_neg] using mc_comb hM P R x y 1 (-1)

theorem mc_dist (x y : R.V) :
    dist (mc hM P R x) (mc hM P R y) = factor M.dim * dist x y := by
  rw [dist_eq_norm,← mc_sub,mc_norm,dist_eq_norm]

theorem mc_closed : IsClosed (range (mc hM P R)) := by
  have he : range (mc hM P R) = (fun z => (factor M.dim)⁻¹ • z) ⁻¹'
      range (scaledCoords (d := d) hM P s) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨R.e.symm x,rfl⟩
    · rintro ⟨u,hu⟩
      refine ⟨R.e u,?_⟩
      unfold mc
      rw [Equiv.symm_apply_apply]
      exact smul_right_injective _ (inv_ne_zero (factor_pos M.dim).ne') hu
  rw [he]
  exact (scaledCoords_closed hM P s).preimage (continuous_id.const_smul ((factor M.dim)⁻¹))

lemma real_part_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x y : V)
    (c : ℂ) (hc : c = 0 ∨ c = Complex.I ∧ conj (inner ℂ x y) = inner ℂ x y) :
    ‖x‖ ≤ ‖x - c • y‖ := by
  rcases hc with rfl|⟨rfl,he⟩
  · simp
  have hi : (inner ℂ x y).im = 0 := by
    have ht := congrArg Complex.im he
    rw [Complex.conj_im] at ht
    linarith
  have hh := norm_sub_sq (𝕜 := ℂ) x (Complex.I • y)
  rw [inner_smul_right] at hh
  change _ = _ - 2 * (Complex.I * inner ℂ x y).re + _ at hh
  rw [Complex.I_mul_re,hi] at hh
  nlinarith [norm_nonneg (x - Complex.I • y),sq_nonneg ‖Complex.I • y‖]

theorem mc_approx (w : ClosedSobolev (frames E hM) s)
    (hr : (RCLike.I : K) = 0 → ∀ y ∈ regSet P ν R,
      conj (inner ℂ (coords (localization hM P) w) (mc hM P R y)) =
        inner ℂ (coords (localization hM P) w) (mc hM P R y))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ regSet P ν R, ‖coords (localization hM P) w - mc hM P R x‖ < ε := by
  obtain ⟨z,hz,hc⟩ := (ClosedDuality.density _ s (localization hM P)).2 w ε hε
  obtain ⟨x,hx,y,hy,c,he,eq⟩ := smooth_split hM P ν R z hz
  rw [eq,← sub_sub] at hc
  refine ⟨x,hx,lt_of_le_of_lt (real_part_le _ _ _ ?_) hc⟩
  rcases he with e|⟨e,hi⟩
  · exact Or.inl e
  refine Or.inr ⟨e,?_⟩
  rw [inner_sub_left,map_sub,hr hi y hy]
  exact congrArg (_ - ·) (real_coords hM P hi (R.e.symm x) (R.e.symm y))

include hM in
theorem model_dense : Dense (regSet P ν R) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,he⟩ := mc_approx hM P ν R (chartMember hM P s (R.e.symm x))
    (fun hi z _ => real_coords hM P hi _ _) _ (mul_pos (factor_pos M.dim) hε)
  change ‖mc hM P R x - mc hM P R y‖ < _ at he
  rw [← dist_eq_norm,mc_dist] at he
  exact ⟨y,hy,(mul_lt_mul_iff_right₀ (factor_pos M.dim)).mp he⟩

variable (S : Model d P (-s))

abbrev negChart (x : S.V) := chartMember hM P (-s) (S.e.symm x)

theorem mc_inj : Function.Injective (mc hM P R) := by
  intro x y e
  have he := mc_dist hM P R x y
  rw [e,dist_self] at he
  exact dist_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (factor_pos M.dim).ne')

theorem mc_inner (x y : R.V) : projectScalar K (inner ℂ (mc hM P R x) (mc hM P R y)) =
    ((factor M.dim : K) * (factor M.dim : K)) * inner K x y := by
  let V := Ambient (localization hM P) E.rank
  let : InnerProductSpace K V := ambientIP K V
  let T : R.V →ₗᵢ[K] V := {
    toFun := fun z => (factor M.dim)⁻¹ • mc hM P R z
    map_add' := by
      intro a b
      have he : mc hM P R (a+b) = mc hM P R a + mc hM P R b := by
        simpa using mc_comb hM P R a b 1 1
      rw [he,smul_add]
    map_smul' := by
      intro c a
      have he : mc hM P R (c • a) = scalarHom K c • mc hM P R a := by
        simpa using mc_comb hM P R a a c 0
      rw [he]
      exact smul_comm _ (scalarHom K c) _
    norm_map' := by
      intro a
      change ‖(factor M.dim)⁻¹ • mc hM P R a‖ = ‖a‖
      rw [norm_smul,mc_norm,Real.norm_of_nonneg (inv_nonneg.mpr (factor_pos _).le),
        inv_mul_cancel_left₀ (factor_pos _).ne'] }
  have he (z : R.V) : (factor M.dim : K) • T z = mc hM P R z := by
    change scalarHom K (factor M.dim : K) • ((factor M.dim)⁻¹ • mc hM P R z) = _
    rw [scalar_real,Complex.coe_smul]
    exact smul_inv_smul₀ (factor_pos M.dim).ne' _
  change inner K (mc hM P R x : V) (mc hM P R y : V) = _
  rw [← he,← he,inner_smul_left,inner_smul_right,T.inner_map_map,RCLike.conj_ofReal,mul_assoc]


section Descent
variable (T : (ClosedSobolev (frames E hM) (-s)) → (Ambient (localization hM P) E.rank)) (b : ℝ)
  (hb : 0 < b)
  (bound : ∀ u : (ClosedSobolev (frames E hM) (-s)), ‖T u‖ ≤ b * ‖coords (localization hM P) u‖ ∧ ‖coords (localization hM P) u‖ ≤ b * ‖T u‖)
  (lin : ∀ (u v w : (ClosedSobolev (frames E hM) (-s))) (a : ℂ), coords (localization hM P) w = coords (localization hM P) u + a • coords (localization hM P) v →
    T w = T u + a • T v)

include bound lin in
lemma dual_dist (u v : (ClosedSobolev (frames E hM) (-s))) : ‖T u - T v‖ ≤ b * ‖coords (localization hM P) u - coords (localization hM P) v‖ ∧
    ‖coords (localization hM P) u - coords (localization hM P) v‖ ≤ b * ‖T u - T v‖ := by
  let w := combine u v 1 (-1)
  have he : coords (localization hM P) w = coords (localization hM P) u + (-1 : ℂ) • coords (localization hM P) v := by
    rw [coords_combine,one_smul]
  have ht := lin _ _ _ _ he
  simpa only [he,ht,neg_smul,one_smul,sub_eq_add_neg] using bound w

variable (ran : range T = range (coords (B := (frames E hM)) (s := s) (localization hM P)))
  (pair : ∀ x ∈ regSet P ν S, ∀ y ∈ regSet P ν R, (RCLike.I : K) = 0 →
    conj (inner ℂ (T (negChart hM P S x)) (mc hM P R y)) =
      inner ℂ (T (negChart hM P S x)) (mc hM P R y))

include pair ran in
lemma dual_smooth (x : S.V) (hx : x ∈ regSet P ν S) :
    T (negChart hM P S x) ∈ range (mc hM P R) := by
  have ht : T (negChart hM P S x) ∈ range (coords (B := (frames E hM)) (s := s) (localization hM P)) := ran ▸ mem_range_self _
  obtain ⟨w,hw⟩ := ht
  rw [← hw,← (mc_closed hM P R).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,_,hy⟩ := mc_approx hM P ν R w (by
    intro hi y hy
    rw [hw]
    exact pair x hx y hy hi) ε hε
  exact ⟨_,mem_range_self y,by rwa [dist_eq_norm]⟩

include pair ran hb bound lin in
lemma dual_range : range (fun x => T (negChart hM P S x)) = range (mc hM P R) := by
  have hs := dual_smooth hM P ν R S T ran pair
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rw [← (mc_closed hM P R).closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,he⟩ := mc_approx hM P ν S (negChart hM P S x)
      (fun hi y _ => real_coords hM P hi _ _) _ (div_pos hε hb)
    refine ⟨_,hs y hy,?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (dual_dist hM P T b bound lin (negChart hM P S x)
      (negChart hM P S y)).1 ((lt_div_iff₀' hb).mp he)
  · rintro ⟨x,rfl⟩
    have ht : mc hM P R x ∈ range T := by rw [ran]; exact mem_range_self _
    obtain ⟨w,hw⟩ := ht
    have hm : coords (localization hM P) w ∈ range (mc hM P S) := by
      rw [← (mc_closed hM P S).closure_eq]
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨v,hv,he⟩ := (ClosedDuality.density (frames E hM) (-s) (localization hM P)).2 w _ (div_pos (div_pos hε hb) hb)
      obtain ⟨y,hy,z,hz,c,hc,eq⟩ := smooth_split hM P ν S v hv
      have ht := lin (negChart hM P S y) (negChart hM P S z) v c eq
      have hl : ‖T w - T (negChart hM P S y)‖ < ε / b := by
        have hlt := lt_of_le_of_lt (dual_dist hM P T b bound lin w v).1 ((lt_div_iff₀' hb).mp he)
        rw [ht,← sub_sub] at hlt
        refine lt_of_le_of_lt (real_part_le _ _ _ ?_) hlt
        rcases hc with e|⟨e,hi⟩
        · exact Or.inl e
        obtain ⟨p,hp⟩ := hs y hy
        obtain ⟨q,hq⟩ := hs z hz
        refine Or.inr ⟨e,?_⟩
        rw [hw,← hp,← hq,← mc_sub]
        exact real_coords hM P hi _ _
      refine ⟨mc hM P S y,mem_range_self _,?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (dual_dist hM P T b bound lin w (negChart hM P S y)).2
        ((lt_div_iff₀' hb).mp hl)
    obtain ⟨y,hy⟩ := hm
    have eq : negChart hM P S y = w := (ClosedDuality.complete (frames E hM) (-s) (localization hM P)).1 hy
    exact ⟨y,by dsimp only; rw [eq,hw]⟩
end Descent

theorem lift_equiv (F : S.V → Ambient (localization hM P) E.rank)
    (hf : Function.Injective F) (hr : range F = range (mc hM P R))
    (hl : ∀ x y (a : K), F (x + a • y) = F x + scalarHom K a • F y)
    (b : ℝ) (hb : ∀ x, ‖F x‖ ≤ b * ‖mc hM P S x‖) :
    ∃ D : S.V ≃L[K] R.V, ∀ x, mc hM P R (D x) = F x := by
  have hex (x : S.V) : ∃ y, mc hM P R y = F x := by
    change F x ∈ range (mc hM P R)
    rw [← hr]
    exact mem_range_self _
  choose f he using hex
  have hlin (x y : S.V) (a : K) : f (x + a • y) = f x + a • f y := by
    apply mc_inj hM P R
    have ht := mc_comb hM P R (f x) (f y) 1 a
    rw [one_smul,map_one,one_smul,he,he] at ht
    rw [he,ht,hl]
  have hz : f 0 = 0 := by simpa using hlin 0 0 1
  let l : S.V →ₗ[K] R.V := {
    toFun := f
    map_add' := fun x y => by simpa using hlin x y 1
    map_smul' := fun a x => by simpa only [hz,zero_add,RingHom.id_apply] using hlin 0 x a }
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      apply hf
      rw [← he,← he,e]
    · intro y
      have hy : mc hM P R y ∈ range F := by rw [hr]; exact mem_range_self _
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,mc_inj hM P R ((he x).trans hx)⟩
  have hn (x : S.V) : ‖l x‖ ≤ b * ‖x‖ := by
    change ‖f x‖ ≤ _
    apply (mul_le_mul_iff_right₀ (factor_pos M.dim)).mp
    rw [← mc_norm hM P R,he,mul_left_comm,← mc_norm hM P S]
    exact hb x
  exact ⟨(LinearEquiv.ofBijective l bij).toContinuousLinearEquivOfContinuous
    (l.mkContinuous b hn).continuous,he⟩

include hM in
theorem model_dual :
    ∃ D : S.V ≃L[K] R.V,
      ∀ (u : Space d P s) (v : Space d P (-s)) (f g : E.Section),
        Regular ν f.val u.val → Regular ν g.val v.val →
        inner K (D (S.e v)) (R.e u) = l2Pair ν h univ f.val g.val := by
  let L := localization hM P
  obtain ⟨D,⟨b,hb,hbound⟩,hlin,hpair⟩ :=
    ClosedDuality.duality (atlasMetric hM h) (atlasDensity E hM d) s L
  let T := fun w => (D w).val
  have bound (w) : ‖T w‖ ≤ b * ‖coords L w‖ ∧ ‖coords L w‖ ≤ b * ‖T w‖ := by
    rw [ClosedDuality.norm]
    exact hbound w
  have ran : range T = range (coords (B := frames E hM) (s := s) L) := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact (D w).property
    · intro hz
      exact ⟨D.symm ⟨z,hz⟩,by simp [T]⟩
  let F := fun x => T (negChart hM P S x)
  have hp (x : S.V) (y : R.V) (f g : E.Section)
      (hf : Regular ν f.val (R.e.symm y).val) (hg : Regular ν g.val (S.e.symm x).val) :
      inner ℂ (F x) (mc hM P R y) = scalarHom K (l2Pair ν h univ f.val g.val) :=
    (hpair _ _ _ _ (smooth_fieldSection hM f) (smooth_fieldSection hM g)
      (regular_repr hM P ν _ f hf) (regular_repr hM P ν _ g hg)).trans
      (atlas_pair hM h P ν f g)
  have hr : range F = range (mc hM P R) := by
    apply dual_range hM P ν R S T b hb bound hlin ran
    rintro x ⟨g,hg⟩ y ⟨f,hf⟩ hi
    change conj (inner ℂ (F x) (mc hM P R y)) = _
    rw [hp x y f g hf hg]
    have he (z : K) : conj (scalarHom K z) = scalarHom K z := by
      have hz : RCLike.im z = 0 := by simpa [hi] using (RCLike.mul_im_I_ax z).symm
      apply Complex.ext <;> simp [scalarHom,complexify,hz]
    exact he _
  have hfi : Function.Injective F := by
    intro x y e
    have eq : negChart hM P S x = negChart hM P S y := D.injective (Subtype.ext e)
    exact S.e.symm.injective (chartMember_injective hM P (-s) eq)
  have hl (x y : S.V) (a : K) : F (x + a • y) = F x + scalarHom K a • F y := by
    apply hlin
    have he := mc_comb hM P S x y 1 a
    rw [one_smul,map_one,one_smul] at he
    exact he
  obtain ⟨U,hU⟩ := lift_equiv hM P R S F hfi hr hl b (fun x => (bound (negChart hM P S x)).1)
  let c : K := (factor M.dim : K) * (factor M.dim : K)
  have hc : c ≠ 0 := by
    have he := RCLike.ofReal_ne_zero (K := K) |>.mpr (factor_pos M.dim).ne'
    exact mul_ne_zero he he
  let V := (LinearEquiv.smulOfNeZero K R.V c hc).toContinuousLinearEquivOfContinuous
    (continuous_const.smul continuous_id)
  refine ⟨U.trans V,?_⟩
  intro u v f g hu hv
  have he := hp (S.e v) (R.e u) f g (by rwa [Equiv.symm_apply_apply])
    (by rwa [Equiv.symm_apply_apply])
  rw [← hU] at he
  change inner K (c • U (S.e v)) (R.e u) = _
  rw [inner_smul_left,show conj c = c by simp [c],← mc_inner hM P R,he]
  exact RCLike.re_add_im _

theorem provedRealization : Specs.IndexGeometry.GEO12.SobolevScaleRealization.realization := by
  intro M hM K _ E d P
  obtain ⟨R,hr⟩ := compact_scale hM P d
  exact ⟨R,hr,fun ν s => ⟨model_dense hM P ν (R s),
    fun h => model_dual hM h P ν (R s) (R (-s))⟩⟩

end IndexGeometry.GEO12.Sobolev.Scale

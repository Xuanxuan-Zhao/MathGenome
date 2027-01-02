import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieCompletion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieCompletion
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy MultiJet
open RelativeCore hiding atCore
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

section
variable {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
open ContinuousLinearMap

/-- Smoothly choose a right inverse on the image along a closed family of
constant rank. The local formula inverts a square minor, and the equation
on the image is preserved by convex combinations. -/
lemma smoothInverse (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Set (U →L[ℝ] G)} (hk : IsClosed K)
    (rank : ∀ R ∈ K, ∃ D : H →ₗ[ℝ] G, Function.Injective D ∧
      LinearMap.range D = LinearMap.range R.toLinearMap) :
    ∃ J : (U →L[ℝ] G) → G →L[ℝ] U, ContDiff ℝ ∞ J ∧
      ∀ R ∈ K, ∀ v ∈ LinearMap.range R.toLinearMap, R (J R v) = v := by
  let T (R : U →L[ℝ] G) := {p : G →L[ℝ] U | R ∈ K →
    ∀ v ∈ LinearMap.range R.toLinearMap, R (p v) = v}
  have conv (R) : Convex ℝ (T R) := by
    intro p hp q hq a b _ _ h hr v hv
    simp only [add_apply,smul_apply,map_add,map_smul,hp hr v hv,hq hr v hv,← add_smul,h,one_smul]
  suffices ∀ R, ∃ W ∈ 𝓝 R, ∃ g : (U →L[ℝ] G) → G →L[ℝ] U,
      ContDiffOn ℝ ∞ g W ∧ ∀ y ∈ W, g y ∈ T y by
    obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
      𝓘(ℝ,U →L[ℝ] G) conv (fun R => by
        obtain ⟨W,hW,f,hf,h⟩ := this R
        exact ⟨W,hW,f,contMDiffOn_iff_contDiffOn.mpr hf,h⟩)
    exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩
  intro R
  by_cases hR : R ∈ K
  case neg => exact ⟨Kᶜ,hk.isOpen_compl.mem_nhds hR,fun _ => 0,contDiffOn_const,
    fun _ hy h => (hy h).elim⟩
  obtain ⟨D,di,de⟩ := rank R hR
  obtain ⟨l,hl⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr di)
  obtain ⟨b,hb⟩ := R.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr R.toLinearMap.surjective_rangeRestrict)
  let d := D.codRestrict (LinearMap.range R.toLinearMap) (fun z => de.le ⟨z,rfl⟩)
  let j := b.comp d
  have hj : R.toLinearMap.comp j = D := by
    apply LinearMap.ext
    intro z
    exact congrArg Subtype.val (DFunLike.congr_fun hb (d z))
  let L := l.toContinuousLinearMap
  let J := j.toContinuousLinearMap
  let C (Q : U →L[ℝ] G) := L.comp (Q.comp J)
  have dc : ContDiff ℝ ∞ C := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let W := {Q | Function.Injective (C Q)}
  have hw : W ∈ 𝓝 R := by
    apply (ContinuousLinearMap.isOpen_injective.preimage dc.continuous).mem_nhds
    change Function.Injective (C R)
    have e : C R = ContinuousLinearMap.id ℝ H := by
      ext z
      exact (congrArg l (DFunLike.congr_fun hj z)).trans (DFunLike.congr_fun hl z)
    rw [e]
    exact Function.injective_id
  have inv (Q) (h : Q ∈ W) : (C Q).IsInvertible := by
    exact ⟨(LinearEquiv.ofBijective (C Q).toLinearMap
      ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩).toContinuousLinearEquiv,rfl⟩
  refine ⟨W,hw,fun Q => J.comp ((C Q).inverse.comp L),?_,?_⟩
  · intro Q h
    exact (contDiffAt_const.clm_comp (((inv Q h).contDiffAt_map_inverse.comp Q
      dc.contDiffAt).clm_comp contDiffAt_const)).contDiffWithinAt
  intro Q h hQ v hv
  obtain ⟨B,bi,be⟩ := rank Q hQ
  have sur : Function.Surjective (l.comp B) := by
    intro z
    obtain ⟨e,he⟩ := inv Q h
    have hz : Q (J (e.symm z)) ∈ LinearMap.range B := by rw [be]; exact ⟨_,rfl⟩
    obtain ⟨w,hw⟩ := hz
    refine ⟨w, (congrArg l hw).trans ?_⟩
    change C Q (e.symm z) = z
    rw [← he]; exact e.apply_symm_apply z
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := l.comp B) rfl).mpr sur
  have ht : Q (J ((C Q).inverse (L v))) ∈ LinearMap.range B := by rw [be]; exact ⟨_,rfl⟩
  rw [← be] at hv
  obtain ⟨u,hu⟩ := ht
  obtain ⟨w,hw⟩ := hv
  refine hu.symm.trans ((congrArg B (inj ?_)).trans hw)
  change l (B u) = l (B w)
  rw [hu,hw]
  change C Q ((C Q).inverse (L v)) = L v
  obtain ⟨e,he⟩ := inv Q h
  rw [← he,inverse_equiv]
  exact e.apply_symm_apply _
end

section
variable {X U G : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma chooseSmooth (j : X → U) (cj : Continuous j) (ij : Function.Injective j)
    (T : X → Set G) (cv : ∀ x, Convex ℝ (T x))
    (loc : ∀ x, ∃ v, ∀ᶠ y in 𝓝 x, v ∈ T y) :
    ∃ f : U → G, ContDiff ℝ ∞ f ∧ ∀ x, f (j x) ∈ T x := by
  let e := (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph
  obtain ⟨f,hf,h⟩ := Completion.ambientSelection (isCompact_range cj).isClosed
    (fun y => T (e.symm y)) (fun y => cv _) (fun y => by
      obtain ⟨v,hv⟩ := loc (e.symm y)
      exact ⟨v,e.symm.continuous.continuousAt.eventually hv⟩)
  exact ⟨f,hf,fun x => by simpa only [e.symm_apply_apply] using! h (e x)⟩
end

variable {k m : ℕ}
abbrev Z (k : ℕ) := ℝ × N k
abbrev Cyl (k : ℕ) := Time × S k
def inc (p : Cyl k) : Z k := (p.1.val,p.2.val)
lemma cinc : Continuous (inc (k := k)) :=
  continuous_fst.subtype_val.prodMk continuous_snd.subtype_val
lemma iinc : Function.Injective (inc (k := k)) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def weight (d t : ℝ) := Real.smoothTransition ((d-t)/(d/2))

lemma blend {d : ℝ} (hd : 0 < d) (t : Z k → ℝ) (dt : ContDiff ℝ ∞ t)
    (A f : Z k → G) (T : Cyl k → Set G)
    (cv : ∀ x, Convex ℝ (T x)) (ha : ∀ x, t (inc x) ≤ d → A (inc x) ∈ T x)
    (hf : ∀ x, f (inc x) ∈ T x)
    (da : ∀ x : Cyl k, ContDiffAt ℝ ∞ A (inc x))
    (df : ∀ x : Cyl k, ContDiffAt ℝ ∞ f (inc x)) :
    ∃ g : Z k → G, (∀ x : Cyl k, ContDiffAt ℝ ∞ g (inc x)) ∧
      (∀ x, g (inc x) ∈ T x) ∧
      (∀ x, t (inc x) ≤ d/2 → g (inc x) = A (inc x)) ∧
      (∀ x, d ≤ t (inc x) → g (inc x) = f (inc x)) := by
  let w z := weight d (t z)
  have dw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub dt).div_const _)
  let g z := w z • A z + (1-w z) • f z
  have eq (x : Cyl k) (h : d ≤ t (inc x)) : g (inc x) = f (inc x) := by
    have hw : w (inc x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (by positivity))
    simp [g,hw]
  refine ⟨g,fun x => (dw.contDiffAt.smul (da x)).add
    ((contDiffAt_const.sub dw.contDiffAt).smul (df x)),?_,?_,eq⟩
  · intro x
    rcases le_total d (t (inc x)) with h|h
    · rw [eq x h]; exact hf x
    exact cv x (ha x h) (hf x) (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (by ring)
  intro x h
  have hw : w (inc x) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < d/2)).mpr (by linarith))
  simp [g,hw]

lemma relativeSelect {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/3)
    (A B : Z k → G) (T : Cyl k → Set G)
    (cv : ∀ x, Convex ℝ (T x)) (loc : ∀ x, ∃ v, ∀ᶠ y in 𝓝 x, v ∈ T y)
    (ha : ∀ x, x.1.val ≤ d → A (inc x) ∈ T x)
    (hb : ∀ x, 1-d ≤ x.1.val → B (inc x) ∈ T x)
    (da : ∀ x : Cyl k, ContDiffAt ℝ ∞ A (inc x))
    (db : ∀ x : Cyl k, ContDiffAt ℝ ∞ B (inc x)) :
    ∃ g : Z k → G, (∀ x : Cyl k, ContDiffAt ℝ ∞ g (inc x)) ∧
      (∀ x, g (inc x) ∈ T x) ∧
      (∀ x, x.1.val ≤ d/2 → g (inc x) = A (inc x)) ∧
      (∀ x, 1-d/2 ≤ x.1.val → g (inc x) = B (inc x)) := by
  obtain ⟨f,df,hf⟩ := chooseSmooth inc cinc iinc T cv loc
  obtain ⟨g,dg,hg,ga,_⟩ := blend hd Prod.fst contDiff_fst A f T cv ha hf da
    (fun _ => df.contDiffAt)
  obtain ⟨l,dl,hl,lb,lg⟩ := blend hd (fun z => 1-z.1) (contDiff_const.sub contDiff_fst)
    B g T cv (fun x h => hb x (by change 1-x.1.val ≤ d at h; linarith)) hg db dg
  exact ⟨l,dl,hl,fun x h => (lg x (by change d ≤ 1-x.1.val; linarith)).trans (ga x h),
    fun x h => lb x (by change 1-x.1.val ≤ d/2; linarith)⟩
end

section
variable {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
open ContinuousLinearMap

/- Adding the radial coordinate turns the constrained frame condition into
ordinary injectivity. A uniform perturbation radius then gives convex sets of
admissible parameters in which the exact end lifts can be interpolated. -/
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ G] in
lemma chooseColumns {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/3)
    (W : C(Cyl k,T k →L[ℝ] G))
    (full : ∀ (x : Cyl k) u v, inner ℝ x.2.val u = 0 → W x (u,v) = 0 → u = 0 ∧ v = 0)
    (R : Z k → U →L[ℝ] G) (dr : ∀ x : Cyl k, ContDiffAt ℝ ∞ R (inc x))
    (J : (U →L[ℝ] G) → G →L[ℝ] U) (dj : ContDiff ℝ ∞ J)
    (lift : ∀ x v, R (inc x) (J (R (inc x)) (W x (0,v))) = W x (0,v))
    (A B : Z k → N k →L[ℝ] G)
    (ha : ∀ x : Cyl k, x.1.val ≤ d → ∀ v, A (inc x) v = W x (0,v))
    (hb : ∀ x : Cyl k, 1-d ≤ x.1.val → ∀ v, B (inc x) v = W x (0,v))
    (da : ∀ x : Cyl k, ContDiffAt ℝ ∞ A (inc x))
    (db : ∀ x : Cyl k, ContDiffAt ℝ ∞ B (inc x)) :
    ∃ g : Z k → N k →L[ℝ] U, (∀ x : Cyl k, ContDiffAt ℝ ∞ g (inc x)) ∧
      (∀ (x : Cyl k) u v, inner ℝ x.2.val u = 0 →
        W x (u,0) + R (inc x) (g (inc x) v) = 0 → u = 0 ∧ v = 0) ∧
      ∀ x : Cyl k, x.1.val ≤ d/2 ∨ 1-d/2 ≤ x.1.val →
        ∀ v, R (inc x) (g (inc x) v) = W x (0,v) := by
  let L (x : Cyl k) : T k →L[ℝ] ℝ × G :=
    ((innerSL ℝ x.2.val).comp (fst ℝ (N k) (N k))).prod (W x)
  have cL : Continuous L := by
    apply continuous_clm_apply.mpr
    intro z
    exact (continuous_snd.subtype_val.inner continuous_const).prodMk
      (W.continuous.clm_apply continuous_const)
  have il (x) : Function.Injective (L x) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    exact Prod.ext_iff.mpr (full x u v (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨ε,hε,hth⟩ := (isCompact_range cL).exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective (range_subset_iff.mpr il)
  let test (x : Cyl k) : (N k →L[ℝ] U) →ₗ[ℝ] (T k →L[ℝ] ℝ × G) :=
    { toFun := fun p => (0 : T k →L[ℝ] ℝ).prod
        (((R (inc x)).comp p).comp (snd ℝ (N k) (N k)))
      map_add' := by intros; ext z <;> simp
      map_smul' := by intros; ext z <;> simp }
  let target (x : Cyl k) : T k →L[ℝ] ℝ × G := (0 : T k →L[ℝ] ℝ).prod
    ((W x).comp ((inr ℝ (N k) (N k)).comp (snd ℝ (N k) (N k))))
  let C x := test x ⁻¹' Metric.ball (target x) ε
  have cv (x) : Convex ℝ (C x) := (convex_ball _ _).linear_preimage (test x)
  let param (D : Z k → N k →L[ℝ] G) (z : Z k) := (J (R z)).comp (D z)
  have mem (x) (p : N k →L[ℝ] U) (h : ∀ v, R (inc x) (p v) = W x (0,v)) :
      p ∈ C x := by
    have e : test x p = target x := by
      apply ContinuousLinearMap.ext
      intro z
      exact Prod.ext rfl (h z.2)
    change dist (test x p) (target x) < ε
    rwa [e,dist_self]
  have loc (x) : ∃ p, ∀ᶠ y in 𝓝 x, p ∈ C y := by
    let p := (J (R (inc x))).comp ((W x).comp (inr ℝ (N k) (N k)))
    have cr : Continuous (fun y : Cyl k => R (inc y)) :=
      continuous_iff_continuousAt.mpr fun y => (dr y).continuousAt.comp cinc.continuousAt
    have ct : Continuous fun y => test y p := continuous_clm_apply.mpr fun z =>
      continuous_const.prodMk (cr.clm_apply continuous_const)
    have cb : Continuous target := continuous_clm_apply.mpr fun z =>
      continuous_const.prodMk (W.continuous.clm_apply continuous_const)
    exact ⟨p,(isOpen_lt (ct.dist cb) (continuous_const (y := ε))).eventually_mem (mem x p (lift x))⟩
  have left (x : Cyl k) (h : x.1.val ≤ d) (v) :
      R (inc x) (param A (inc x) v) = W x (0,v) := by
    simp only [param,comp_apply,ha x h,lift]
  have right (x : Cyl k) (h : 1-d ≤ x.1.val) (v) :
      R (inc x) (param B (inc x) v) = W x (0,v) := by
    simp only [param,comp_apply,hb x h,lift]
  obtain ⟨g,dg,hg,ga,gb⟩ := relativeSelect hd hs (param A) (param B) C cv loc
    (fun x h => mem _ _ (left x h)) (fun x h => mem _ _ (right x h))
    (fun x => (dj.contDiffAt.comp _ (dr x)).clm_comp (da x))
    (fun x => (dj.contDiffAt.comp _ (dr x)).clm_comp (db x))
  refine ⟨g,dg,?_,?_⟩
  · intro x u v hu hv
    let D := L x + (test x (g (inc x)) - target x)
    have inj : Function.Injective D := by
      apply hth
      refine Metric.mem_thickening_iff.mpr ⟨L x,mem_range_self x,?_⟩
      have hh : dist (test x (g (inc x))) (target x) < ε := hg x
      simpa only [D,dist_eq_norm_sub,add_sub_cancel_left] using hh
    have hz : D (u,v) = 0 := by
      apply Prod.ext
      · change inner ℝ x.2.val u + ((0 : ℝ) - 0) = 0
        simp [hu]
      change W x (u,v) + (R (inc x) (g (inc x) v) - W x (0,v)) = 0
      rw [show W x (u,v) = W x (u,0) + W x (0,v) by rw [← map_add]; simp]
      exact (by abel : _ = W x (u,0) + R (inc x) (g (inc x) v)).trans hv
    exact Prod.ext_iff.mp (inj (hz.trans (map_zero _).symm))
  intro x h
  rcases h with h|h
  · rw [ga x h]; exact left x (by linarith)
  · rw [gb x h]; exact right x (by linarith)
end

section
variable {M : Manifold} {n : ℕ} {e : M → V n}

lemma responseRange (a : Motion M) (he : Embedded M e) {y : M} (hy : a.Regular (0,y)) :
    LinearMap.range (derivative M e y) = LinearMap.range (response a e y).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact response_surj a he hy w
  rintro _ ⟨v,rfl⟩
  let f := fun u => a.move (u,y)
  have d : ContMDiffAt 𝓘(ℝ,a.V) M.model ∞ f 0 :=
    hy.1.comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  have eq := mfderiv_comp (0 : a.V) (he.1.mdifferentiable (by simp) _)
    (d.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  have h : response a e y v ∈ LinearMap.range (derivative M e (f 0)) :=
    ⟨_,(DFunLike.congr_fun eq v).symm⟩
  rwa [show f 0 = y from a.zero y] at h

def axisIn (k : ℕ) : Z k →L[ℝ] ℝ × T k :=
  (ContinuousLinearMap.fst ℝ ℝ (N k)).prod
    ((ContinuousLinearMap.snd ℝ ℝ (N k)).prod 0)

def baseOf (f : ℝ × T k → M) (z : Z k) := f (axisIn k z)

lemma responseSmooth (a : Motion M) (he : Embedded M e) {b : Z k → M} {x : Z k}
    (hb : ContMDiffAt 𝓘(ℝ,Z k) M.model ∞ b x) :
    ContDiffAt ℝ ∞ (fun z => response a e (b z)) x := by
  have ds : ContMDiffAt 𝓘(ℝ,Z k × a.V) (𝓘(ℝ,a.V).prod M.model) ∞
      (fun z => (z.2,b z.1)) (x,(0 : a.V)) :=
    contDiffAt_snd.contMDiffAt.prodMk (hb.comp (x,(0 : a.V)) contDiffAt_fst.contMDiffAt)
  have dg : ContDiffAt ℝ ∞ (Function.uncurry (fun z v => e (a.move (v,b z)))) (x,(0 : a.V)) :=
    ((he.1 _).comp (x,(0 : a.V)) (g := e)
      ((a.smooth (b x)).self_of_nhds.comp (x,(0 : a.V))
        (f := fun z : Z k × a.V => (z.2,b z.1)) ds)).contDiffAt
  exact ContDiffAt.fderiv (f := fun z v => e (a.move (v,b z))) (g := fun _ => 0)
    dg contDiffAt_const (by simp)

def extend (a : Motion M) (f : ℝ × T k → M) (g : Z k → N k →L[ℝ] a.V)
    (p : ℝ × T k) := a.move (g (p.1,p.2.1) p.2.2,baseOf f (p.1,p.2.1))

lemma extendZero (a : Motion M) (f : ℝ × T k → M) (g : Z k → N k →L[ℝ] a.V)
    (z : Z k) : extend a f g (axisIn k z) = f (axisIn k z) := by
  change a.move (g z 0,baseOf f z) = _
  rw [map_zero,a.zero]; rfl

lemma extendSmooth (a : Motion M) {f : ℝ × T k → M} {g : Z k → N k →L[ℝ] a.V}
    {z : Z k} (df : ContMDiffAt 𝓘(ℝ,ℝ × T k) M.model ∞ f (axisIn k z))
    (dg : ContDiffAt ℝ ∞ g z) :
    ContMDiffAt 𝓘(ℝ,ℝ × T k) M.model ∞ (extend a f g) (axisIn k z) := by
  let j (p : ℝ × T k) := (p.1,p.2.1)
  have dj : ContDiffAt ℝ ∞ j (axisIn k z) := contDiffAt_fst.prodMk contDiffAt_snd.fst
  have db : ContMDiffAt 𝓘(ℝ,Z k) M.model ∞ (baseOf f) z :=
    df.comp z (axisIn k).contDiff.contMDiff.contMDiffAt
  have dm : ContMDiffAt (𝓘(ℝ,a.V).prod M.model) M.model ∞ a.move (g z 0,baseOf f z) := by
    rw [map_zero]; exact (a.smooth _).self_of_nhds
  exact dm.comp (axisIn k z) (f := fun p => (g (j p) p.2.2,baseOf f (j p)))
    (((dg.comp _ dj).clm_apply contDiffAt_snd.snd).contMDiffAt.prodMk
      (db.comp (axisIn k z) (f := j) (g := baseOf f) dj.contMDiffAt))

/-- Compute each summand by restricting to a linear slice. The parameter
vanishes on the entire horizontal slice. -/
lemma extendDerivative (a : Motion M) (he : Embedded M e)
    {f : ℝ × T k → M} {g : Z k → N k →L[ℝ] a.V} {z : Z k}
    (df : ContMDiffAt 𝓘(ℝ,ℝ × T k) M.model ∞ f (axisIn k z))
    (dg : ContDiffAt ℝ ∞ g z) (u v : N k) :
    fderiv ℝ (e ∘ extend a f g) (axisIn k z) (0,u,v) =
      fderiv ℝ (e ∘ f) (axisIn k z) (0,u,0) + response a e (baseOf f z) (g z v) := by
  let L := e ∘ extend a f g
  have dl : DifferentiableAt ℝ L (axisIn k z) :=
    ((he.1 _).comp _ (extendSmooth a df dg)).contDiffAt.differentiableAt (by simp)
  have d := ((he.1 _).comp _ df).contDiffAt.differentiableAt (by simp)
  have hor := dl.hasFDerivAt.comp z (axisIn k).hasFDerivAt
  rw [show L ∘ axisIn k = (e ∘ f) ∘ axisIn k from
    funext fun x => congrArg e (extendZero a f g x)] at hor
  have hh : fderiv ℝ L (axisIn k z) (0,u,0) = fderiv ℝ (e ∘ f) (axisIn k z) (0,u,0) :=
    DFunLike.congr_fun (hor.unique (d.hasFDerivAt.comp z (axisIn k).hasFDerivAt)) (0,u)
  have dm : ContMDiffAt 𝓘(ℝ,a.V) M.model ∞ (fun v => a.move (v,baseOf f z)) 0 :=
    (a.smooth _).self_of_nhds.comp (0 : a.V) (contMDiffAt_id.prodMk contMDiffAt_const)
  have dd : HasFDerivAt (e ∘ fun v => a.move (v,baseOf f z))
      (response a e (baseOf f z)) (g z 0) := by
    rw [map_zero]
    exact (((he.1 _).comp _ dm).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have dv := dl.hasFDerivAt.comp (0 : N k)
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 (0 : N k)).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z.2 (0 : N k)).prodMk (hasFDerivAt_id _)))
  have hv : fderiv ℝ L (axisIn k z) (0,0,v) = response a e (baseOf f z) (g z v) :=
    DFunLike.congr_fun (dv.unique (dd.comp (0 : N k) (g z).hasFDerivAt)) v
  rw [← hh,← hv,← map_add]
  simp [L]
end

variable {X : TopCat.{0}} {ξ : Oriented X} {P : Representative (2*k+1) ξ}
  {x : P.M} {d : HMarkedDisk.Spec.Chart k}

def endColumn (A : ListData P x d m) (i : Fin m) (z : Z k) : N k →L[ℝ] V P.b.ambient :=
  (fderiv ℝ (P.b.emb ∘ (A.t i).ext) (z.2,0)).comp (ContinuousLinearMap.inr ℝ (N k) (N k))

lemma endSmooth (A : ListData P x d m) (i : Fin m) (p : Cyl k) :
    ContDiffAt ℝ ∞ (endColumn A i) (inc p) := by
  have h : ContDiffAt ℝ ∞ (P.b.emb ∘ (A.t i).ext) (pt p.2) :=
    ((P.b.regular.1 _).comp _ ((A.t i).regular (p.2,center _))).contDiffAt
  have j : ContDiffAt ℝ ∞ (fun z : Z k => (z.2,(0 : N k))) (inc p) :=
    contDiffAt_snd.prodMk contDiffAt_const
  exact ((h.fderiv_right (m := ∞) (by simp)).comp (inc p) (f := fun z : Z k => (z.2,(0 : N k))) j).clm_comp contDiffAt_const

lemma endEq (A : ListData P x d m) {W : FramesOver P m} {s : Time}
    (h : agrees A W s) (i : Fin m) (y : S k) (u v : N k) (hu : inner ℝ y.val u = 0) :
    fderiv ℝ (P.b.emb ∘ (A.t i).ext) (pt y) (u,v) = W i (s,y) (u,v) :=
  (ambientDeriv P.b.regular ((A.t i).regular (y,center _)) (u,v)).trans
    (h i y u v hu).symm

lemma oneBranch (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m)
    (hi : Immersed A B F) (hw : Formal A B F W)
    (matchD : ∀ i (s : Time) (y : S k) (u : N k), inner ℝ y.val u = 0 →
      W i (s,y) (u,0) = fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0))
    {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/3)
    (ha : ∀ s : Time, s.val ≤ r → agrees A W s)
    (hb : ∀ s : Time, 1-r ≤ s.val → agrees B W s)
    (i : Fin m) :
    ∃ L : ℝ × T k → P.M, ∀ (s : Time) (y : S k),
      L (s.val,pt y) = F i (s.val,pt y) ∧
      ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ L (s.val,pt y) ∧
      ∀ u v : N k, inner ℝ y.val u = 0 →
        (mfderiv 𝓘(ℝ,ℝ × T k) P.M.model L (s.val,pt y) (0,u,v) = 0 → u = 0 ∧ v = 0) ∧
        (s.val ≤ r/2 ∨ 1-r/2 ≤ s.val →
          fderiv ℝ (P.b.emb ∘ L) (s.val,pt y) (0,u,v) = W i (s,y) (u,v)) := by
  let b := baseOf (M := P.M) (F i)
  have df (p : Cyl k) : ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (F i) (axisIn k (inc p)) :=
    (hi.1 i p.1 p.2).1
  have db (p : Cyl k) : ContMDiffAt 𝓘(ℝ,Z k) P.M.model ∞ b (inc p) :=
    (df p).comp _ (axisIn k).contDiff.contMDiff.contMDiffAt
  have cb : Continuous (fun p : Cyl k => b (inc p)) :=
    continuous_iff_continuousAt.mpr fun p => (db p).continuousAt.comp cinc.continuousAt
  have inside (p : Cyl k) : b (inc p) ∈ P.M.model.interior P.M := (hi.1 i p.1 p.2).2.1
  obtain ⟨a,act⟩ := Motion.of_compact (M := P.M) (isCompact_range cb)
    (range_subset_iff.mpr inside)
  have reg (p : Cyl k) := (a.regular_near (inside p) (act _ (mem_range_self p))).self_of_nhds
  let R (z : Z k) := response a P.b.emb (b z)
  have dr (p : Cyl k) : ContDiffAt ℝ ∞ R (inc p) := responseSmooth a P.b.regular (db p)
  have cr : Continuous (fun p : Cyl k => R (inc p)) :=
    continuous_iff_continuousAt.mpr fun p => (dr p).continuousAt.comp cinc.continuousAt
  obtain ⟨J,dj,hj⟩ := smoothInverse (SmoothManifolds.ModelData.Euclidean P.M.dim)
    (isCompact_range cr).isClosed (by
      rintro _ ⟨p,rfl⟩
      exact ⟨derivative P.M P.b.emb (b (inc p)),P.b.regular.2.2 _,responseRange a P.b.regular (reg p)⟩)
  have lift (p : Cyl k) (v : N k) :
      R (inc p) (J (R (inc p)) (W i p (0,v))) = W i p (0,v) := by
    apply hj _ (mem_range_self p)
    have e : LinearMap.range (W i p).toLinearMap = LinearMap.range (R (inc p)).toLinearMap :=
      (hw.1 i p.1 p.2).2.2.trans (responseRange a P.b.regular (reg p))
    exact e.le ⟨_,rfl⟩
  obtain ⟨g,dg,inj,ends⟩ := chooseColumns hr hs (W i)
    (fun p => (hw.1 i p.1 p.2).2.1) R dr J dj lift (endColumn A i) (endColumn B i)
    (fun p h v => endEq A (ha p.1 h) i p.2 0 v (by simp))
    (fun p h v => endEq B (hb p.1 h) i p.2 0 v (by simp))
    (endSmooth A i) (endSmooth B i)
  let L := extend a (F i) g
  refine ⟨L,?_⟩
  intro s y
  let p : Cyl k := (s,y)
  have dl : ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ L (s.val,pt y) :=
    extendSmooth a (df p) (dg p)
  refine ⟨extendZero a (F i) g (inc p),dl,?_⟩
  intro u v hu
  have eq : fderiv ℝ (P.b.emb ∘ L) (s.val,pt y) (0,u,v) =
      W i p (u,0) + R (inc p) (g (inc p) v) :=
    (extendDerivative a P.b.regular (df p) (dg p) u v).trans
      (congrArg (· + R (inc p) (g (inc p) v)) (matchD i s y u hu).symm)
  constructor
  · intro hz
    apply inj p u v hu
    rw [← eq]
    have chain := mfderiv_comp (s.val,pt y) (P.b.regular.1.mdifferentiable (by simp) _)
      (dl.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at chain
    refine (DFunLike.congr_fun chain (0,u,v)).trans ?_
    exact (congrArg (derivative P.M P.b.emb (L (s.val,pt y))) hz).trans (map_zero _)
  intro h
  rw [eq,ends p h,← map_add]
  simp [p]

theorem completion : MovieCompletionSpec.completion := by
  intro X ξ k m _ P x d A B F W hi hw matchD
  obtain ⟨a,ha,ca,cb⟩ := hi.2
  obtain ⟨b,hb,wa,wb⟩ := hw.2
  let r := min (min a b) (1/3)
  have hr : 0 < r := lt_min (lt_min ha hb) (by norm_num)
  have ra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have rb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  choose L h using oneBranch A B F W hi hw matchD hr (min_le_right _ _)
    (fun s h => wa s (h.trans rb)) (fun s h => wb s (by linarith))
  refine ⟨L,r/2,by positivity,fun s p => (h p.1 s p.2).1,?_,?_,?_⟩
  · intro i s y
    refine ⟨(h i s y).2.1,?_,fun u v hu => ((h i s y).2.2 u v hu).1⟩
    rw [(h i s y).1]
    exact (hi.1 i s y).2.1
  · intro s hs i y
    exact ⟨(h i s y).1.trans (ca s (by linarith) i y),fun u v hu =>
      (((h i s y).2.2 u v hu).2 (Or.inl hs)).trans
        (endEq A (wa s (by linarith)) i y u v hu).symm⟩
  intro s hs i y
  exact ⟨(h i s y).1.trans (cb s (by linarith) i y),fun u v hu =>
    (((h i s y).2.2 u v hu).2 (Or.inr hs)).trans
      (endEq B (wb s (by linarith)) i y u v hu).symm⟩

end IndexGeometry.TOP08.MovieCompletion

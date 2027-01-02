import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDFirstOrder
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open SymbolRules
variable {M : Manifold} {E F : SmoothBundle M ℂ} {a x : M}

theorem eval_surjective : Specs.IndexGeometry.GEO12.ASD.eval_surjective := by
  intro M _ E x v
  obtain ⟨s,hs⟩ := extendScalarColumn E x v (fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const)
  exact ⟨s, by simpa using hs.self_of_nhds⟩

theorem elliptic_of_symbol : Specs.IndexGeometry.GEO12.ASD.elliptic_of_symbol := by
  intro M E F P h x ξ hn
  have hb := (F.coord x x).bijective.comp ((h x ξ hn).comp (E.coord x x).symm.bijective)
  simpa [Function.comp_def, DifferentialOperator.symbol] using! hb

private def Vanishes (J : E.sections →ₗ[ℂ] F.sections) :=
  ∀ (x : M) (f : M → ℝ), ContMDiff M.model 𝓘(ℝ) ∞ f → f x = 0 →
    ∀ s t : E.sections, (∀ y, t.val y = (f y : ℂ) • s.val y) →
    (s.val x = 0 ∨ ∀ v, Geometry.d f x v = 0) → (J t).val x = 0

variable {J : E.sections →ₗ[ℂ] F.sections}

private theorem local_eq (h : Vanishes J) {s t : E.sections}
    (he : ∀ᶠ y in 𝓝 x, s.val y = t.val y) : (J s).val x = (J t).val x := by
  obtain ⟨b,-,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp he
  have hz : (J (s-t)).val x = 0 := by
    refine h x (fun y => 1 - b y) (contMDiff_const.sub b.contMDiff) (by simp)
      (s-t) (s-t) ?_ (.inl ?_)
    · intro y
      by_cases hy : y ∈ tsupport b
      · simp [show s.val y = t.val y from hb hy]
      · have h0 : b y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
        simp [h0]
    · simp [he.self_of_nhds]
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

private theorem flat_real (h : Vanishes J) (ha : x ∈ chartDomain a)
    (s : E.sections) (g : M → ℝ)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ) ∞ g y)
    (hz : g x = 0)
    (hd : HasFDerivAt (g ∘ (extChartAt M.model a).symm) (0 : Model M →L[ℝ] ℝ)
      (extChartAt M.model a x)) :
    ∃ t : E.sections, (J t).val x = 0 ∧ ∀ᶠ y in 𝓝 x, t.val y = (g y : ℂ) • s.val y := by
  obtain ⟨b,-,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp hg
  let f := fun y => b y * g y
  have hf : ContMDiff M.model 𝓘(ℝ) ∞ f := by
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contMDiffAt.mul (hb hy)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z h0
      change b z = 0 at h0
      simp [f,h0]
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [f,hy]
  refine ⟨timesSection s f hf, h x f hf (he.self_of_nhds.trans hz) s _ (fun _ => rfl)
    (.inr ?_), ?_⟩
  · let e := extChartAt M.model a
    have eq : f =ᶠ[𝓝 x] (g ∘ e.symm) ∘ e := by
      filter_upwards [he,extChartAt_source_mem_nhds' ha] with y hy hm
      simp only [Function.comp_apply, e.left_inv hm, hy]
    intro v
    unfold Geometry.d
    rw [eq.mfderiv_eq, mfderiv_comp x hd.differentiableAt.mdifferentiableAt
      ((chartSmooth ha).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hd.fderiv]
    rfl
  · filter_upwards [he] with y hy
    change (f y : ℂ) • s.val y = _
    rw [hy]

private theorem flat_complex (h : Vanishes J) (ha : x ∈ chartDomain a)
    (s t : E.sections) (g : M → ℂ)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ g y)
    (hz : g x = 0)
    (hd : HasFDerivAt (g ∘ (extChartAt M.model a).symm) (0 : Model M →L[ℝ] ℂ)
      (extChartAt M.model a x))
    (ht : ∀ᶠ y in 𝓝 x, t.val y = g y • s.val y) : (J t).val x = 0 := by
  have aux (L : ℂ →L[ℝ] ℝ) := flat_real h ha s (L ∘ g)
    (hg.mono fun y hy => ContMDiffAt.clm_apply (contMDiffAt_const (c := L)) hy)
    (by simp [hz]) (by simpa using! L.hasFDerivAt.comp _ hd)
  obtain ⟨r,hr,er⟩ := aux Complex.reCLM
  obtain ⟨i,hi,ei⟩ := aux Complex.imCLM
  rw [local_eq h (t := r + Complex.I • i) (x := x) (s := t) (by
    filter_upwards [ht,er,ei] with y hy hry hiy
    change t.val y = r.val y + Complex.I • i.val y
    rw [hy,hry,hiy,smul_smul,← add_smul]
    simp [mul_comm Complex.I]), map_add,map_smul]
  simp [hr,hi]

private theorem expand_column (hM : Closed M) (h : Vanishes J) (ha : x ∈ chartDomain a)
    (s t : E.sections) (u : Fin M.dim → E.sections) (f : M → ℂ)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f y)
    (ht : ∀ᶠ y in 𝓝 x, t.val y = f y • s.val y)
    (hu : ∀ᶠ y in 𝓝 x, ∀ k, (u k).val y = (extChartAt M.model a y k : ℂ) • s.val y) :
    (J t).val x = f x • (J s).val x + ∑ k, part a k f x •
      ((J (u k)).val x - (extChartAt M.model a x k : ℂ) • (J s).val x) := by
  let e := extChartAt M.model a
  let D := fderiv ℝ (f ∘ e.symm) (e x)
  let g := fun y => f y - f x - D (e y - e x)
  have hg : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ g y := by
    filter_upwards [hf, extChartAt_source_mem_nhds' ha] with y hy hm
    exact (hy.sub contMDiffAt_const).sub (ContMDiffAt.clm_apply
      (contMDiffAt_const (c := D)) ((chartSmooth hm).sub contMDiffAt_const))
  have hd : HasFDerivAt (g ∘ e.symm) (0 : Model M →L[ℝ] ℂ) (e x) := by
    have d₁ : HasFDerivAt (f ∘ e.symm) D (e x) :=
      ((inChart hM ha hf.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
    have d₂ := (d₁.sub_const (f x)).sub (D.hasFDerivAt.sub_const (D (e x)))
    rw [sub_self] at d₂
    apply d₂.congr_of_eventuallyEq
    filter_upwards [chartTarget hM ha] with z hz
    simp only [Function.comp_apply,g,e.right_inv hz,map_sub,Pi.sub_apply]
  let r := t - f x • s - ∑ k, part a k f x • (u k - (e x k : ℂ) • s)
  have hr : (J r).val x = 0 := by
    refine flat_complex h ha s r g hg (by simp [g]) hd ?_
    filter_upwards [ht,hu] with y hy hyy
    have ed : D (e y - e x) = ∑ k, ((e y k : ℂ) - (e x k : ℂ)) * part a k f x := by
      have ev : e y - e x = ∑ k, (e y k - e x k) • (Pi.single k 1 : Model M) := by
        ext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [ev,map_sum]
      simp only [map_smul, Complex.real_smul, Complex.ofReal_sub]
      rfl
    simp only [r,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      sectionSum,hy,hyy,g,ed,sub_smul,Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← sub_smul,smul_smul,mul_comm]
  simp only [r,map_sub,map_smul,map_sum,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,sectionSum] at hr
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hr)).trans (add_comm _ _)

private def chartScalar (a : M) (k : Fin M.dim) (y : M) : ℂ :=
  extChartAt M.model a y k

private theorem chartScalar_smooth (ha : x ∈ chartDomain a) (k : Fin M.dim) :
    ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (chartScalar a k) x :=
  ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM))
    (ContMDiffAt.clm_apply (contMDiffAt_const (c :=
      (ContinuousLinearMap.proj k : Model M →L[ℝ] ℝ))) (chartSmooth ha))

private theorem local_frame (E : SmoothBundle M ℂ) (b : M) :
    ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ chartDomain b ∩ E.patch b ∧
    ∃ (v : Fin E.rank → E.sections) (u : Fin E.rank → Fin M.dim → E.sections)
      (t : Fin E.rank → E.sections → E.sections),
      (∀ y ∈ W, ∀ s : E.sections, (∑ j, t j s).val y = s.val y) ∧
      (∀ j s y, (t j s).val y = E.coord b y (s.val y) j • (v j).val y) ∧
      (∀ j y k, (u j k).val y = chartScalar b k y • (v j).val y) := by
  obtain ⟨c,-,hc⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) b).mem_iff.mp
    (inter_mem (extChartAt_source_mem_nhds (I := M.model) b) ((E.opened b).mem_nhds (E.covers b)))
  have hc' : tsupport c ⊆ E.patch b := fun _ hy => (hc hy).2
  obtain ⟨W,hw,ho,hb⟩ := mem_nhds_iff.mp
    (inter_mem (show {y | c y = 1} ∈ 𝓝 b from c.eventuallyEq_one)
      (inter_mem (extChartAt_source_mem_nhds (I := M.model) b) ((E.opened b).mem_nhds (E.covers b))))
  choose v _ hv using fun j => bumpSection (f := fun _ => 1) E b b j c hc'
    (fun _ _ => contMDiffAt_const)
  choose u _ hu using fun j k => bumpSection (f := chartScalar b k) E b b j c hc'
    (fun _ hy => chartScalar_smooth (hc hy).1 k)
  choose t _ ht using fun j (s : E.sections) =>
    bumpSection (f := fun y => E.coord b y (s.val y) j) E b b j c hc'
      (fun _ hy => coordSmooth s (hc' hy) j)
  refine ⟨W,ho,hb,fun _ hy => (hw hy).2,v,u,t,?_,?_,?_⟩
  · intro y hy s
    have h1 : c y = 1 := (hw hy).1
    apply (E.coord b y).injective
    rw [sectionSum]
    simp only [map_sum, ht, h1, Complex.ofReal_one, one_mul, map_smul,
      frameVector, LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  · intro j s y
    rw [ht,hv,mul_one,smul_smul,mul_comm]
  · intro j y k
    rw [hu,hv,mul_one,smul_smul,mul_comm]

private theorem presentation (hM : Closed M) (h : Vanishes J) :
    ∃ P : DifferentialOperator E F 1, P.act = J := by
  choose W ho hc hw v u t ht he hu using local_frame E
  refine operatorOfExpressions hM J W ho hc ?_
  intro a b i
  let U := operatorPatch E F a ∩ W b
  have op : IsOpen U := (patchOpen E F a).inter (ho b)
  have ha : U ⊆ chartDomain a ∩ E.patch a := fun _ hy => hy.1.1
  have hb : U ⊆ chartDomain b ∩ E.patch b := fun _ hy => hw b hy.2
  have coord (j : Fin E.rank) :
      Expr E a U 0 (fun s y => E.coord b y (s.val y) j) :=
    Expr.transition op (fun _ hy => (ha hy).2) (fun _ hy => (hb hy).2)
      (fun s : E.sections => s) (Expr.coordinates (fun _ hy => (ha hy).1)) j
  let C := fun (s : E.sections) (y : M) => F.coord a y ((J s).val y) i
  have sm (s : E.sections) (y : M) (hy : y ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (C s) y := coordSmooth (J s) hy.1.2 i
  have col (j : Fin E.rank) : Expr E a U 1 (fun s => C (t b j s)) := by
    let D := fun k y => C (u b j k) y - chartScalar b k y * C (v b j) y
    have dm (k : Fin M.dim) (y : M) (hy : y ∈ U) :
        ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (D k) y :=
      (sm _ y hy).sub (ContMDiffAt.clm_apply (ContMDiffAt.clm_apply
        (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ))
        (chartScalar_smooth (hb hy).1 k)) (sm _ y hy))
    refine (((coord j).mono (n := 1) (by decide) |>.mul (sm (v b j))).add
      (Expr.sum Finset.univ fun k _ =>
        ((coord j).diff hM op ha (fun _ hy => (hb hy).1) k).mul (dm k))).congr ?_
    intro s y hy
    have hf : ∀ᶠ z in 𝓝 y, ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
        (fun w => E.coord b w (s.val w) j) z :=
      (op.eventually_mem hy).mono fun _ hz => coordSmooth s (hb hz).2 j
    have eq := expand_column hM h (hb hy).1 (v b j) (t b j s) (u b j)
      _ hf (Eventually.of_forall (he b j s)) (Eventually.of_forall (hu b j))
    dsimp only [C,D,chartScalar]
    rw [eq]
    simp only [map_add,map_sum,map_smul,map_sub,Finset.sum_apply,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine (Expr.sum Finset.univ fun j _ => col j).congr ?_
  intro s y hy
  have eq := local_eq h (s := ∑ j, t b j s) (t := s)
    (((ho b).eventually_mem hy.2).mono fun _ hz => ht b _ hz s)
  dsimp only [C]
  rw [← eq,map_sum,sectionSum,map_sum,Finset.sum_apply]

private theorem centered_part (hM : Closed M) (x : M) (f : M → ℝ)
    (hf : ContMDiff M.model 𝓘(ℝ) ∞ f) (i : Fin M.dim) :
    Geometry.d f x (chartBasis x x i) = part x i f x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  let e := extChartAt M.model x
  have eid : e ∘ e.symm =ᶠ[𝓝 (e x)] id :=
    Eventually.mono (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from chartTarget hM hx) fun _ hz => e.right_inv hz
  have hr : range M.model ∈ 𝓝 (e x) :=
    mem_of_superset (chartTarget hM hx) (extChartAt_target_subset_range x)
  have md := (hf x).mdifferentiableAt (by simp)
  unfold Geometry.d
  rw [basisDerivative hM hx i, eid.fderiv_eq, fderiv_id, mfderiv, ite_eq_left md,
    fderivWithin_of_mem_nhds hr]
  rfl

private theorem complexify_id (z : ℂ) : complexify ℂ z = z :=
  Complex.re_add_im z

theorem firstOrder : Specs.IndexGeometry.GEO12.ASD.firstOrder := by
  intro M hM E F J h
  obtain ⟨P,hP⟩ := presentation hM (J := J) h
  refine ⟨P,hP,?_⟩
  intro x f hf hz s t ht ξ hξ
  have hx := patch_self E F x
  let e := extChartAt M.model x
  have he : e.symm (e x) = x := e.left_inv hx.1.1
  have tg : TestGerm E x x ξ 1 t (s.val x) := by
    let g := f ∘ e.symm
    have hg : ContDiffAt ℝ ∞ g (e x) := inChart hM hx.1.1 (hf x)
    refine ⟨Complex.ofRealCLM ∘ g, fun j => (fun y => E.coord x y (s.val y) j) ∘ e.symm,
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ hg,
      fun j => inChart hM hx.1.1 (coordSmooth s hx.1.2 j), ?_, ?_, ?_, ?_⟩
    · change Complex.ofRealCLM (f (e.symm (e x))) = 0
      rw [he,hz,map_zero]
    · intro j
      apply Eventually.of_forall
      intro y
      simp only [Function.comp_apply,ht,map_smul,Pi.smul_apply,smul_eq_mul,pow_one]
      rfl
    · intro i
      have hd := Complex.ofRealCLM.hasFDerivAt.comp (e x)
        (hg.differentiableAt (by simp)).hasFDerivAt
      rw [complexify_id, hd.fderiv, ← hξ, centered_part hM x f hf i]
      rfl
    · intro j
      exact congrArg (fun y => E.coord x y (s.val y) j) he
  have eq := testColumn P x x hx ξ t (s.val x) tg
  rw [centered, hP] at eq
  unfold SymbolRules.column at eq
  simp only [complexify_id, pow_one, Nat.factorial_one, Nat.cast_one, one_smul] at eq
  apply (F.coord x x).injective
  rw [map_smul]
  simpa [DifferentialOperator.symbol] using eq.symm

end IndexGeometry.GEO12.ASD

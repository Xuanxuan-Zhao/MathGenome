import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTubeData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedTube

noncomputable section
namespace IndexGeometry.TOP08.FramedBinary.Meridian
open scoped ContDiff Classical Topology
open Set Filter
set_option maxHeartbeats 1500000
namespace FramePath
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Reach (A : Matrix ι ι ℝ) : Prop :=
  ∃ B : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ fun s => B s i j) ∧
    (∀ s, (B s).det ≠ 0) ∧ B 0 = 1 ∧ B 1 = A

theorem Reach.mul {A C : Matrix ι ι ℝ} (a : Reach A) (c : Reach C) : Reach (A*C) := by
  obtain ⟨F,sf,df,hf,kf⟩ := a
  obtain ⟨G,sg,dg,hg,kg⟩ := c
  refine ⟨fun t => F t * G t,?_,fun t => by rw [det_mul]; exact mul_ne_zero (df t) (dg t),
    by simp [hf,hg],by simp [kf,kg]⟩
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (sf i k).mul (sg k j)

theorem shear {i j : ι} (h : i ≠ j) (c : ℝ) : Reach (transvection i j c) := by
  refine ⟨fun t => transvection i j (t*c),?_,fun t => by simp [h],by simp,by simp⟩
  intro a b
  simp only [transvection,Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> fun_prop

/-- A pair of reciprocal diagonal entries factors into six shears, even when both are negative. -/
theorem pair {i j : ι} (h : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    Reach (SpecialLinearGroup.diag2n h c hc).val := by
  have e : (SpecialLinearGroup.diag2n h c hc).val =
      1 * transvection i j c * transvection j i (-c⁻¹) * transvection i j c *
      transvection i j (-1) * transvection j i 1 * transvection i j (-1) := by
    ext a b
    rw [SpecialLinearGroup.diag2n_coe]
    by_cases bi : b = i
    · subst b
      simp only [mul_transvection_apply_of_ne _ _ _ _ h, mul_transvection_apply_same,
        mul_transvection_apply_of_ne _ _ _ _ h.symm]
      by_cases ai : a = i
      · subst a; simp [h]; field_simp; ring
      by_cases aj : a = j
      · subst a; simp [h.symm]; field_simp; ring
      simp [ai,aj]
    by_cases bj : b = j
    · subst b
      simp only [mul_transvection_apply_of_ne _ _ _ _ h, mul_transvection_apply_same,
        mul_transvection_apply_of_ne _ _ _ _ h.symm]
      by_cases ai : a = i
      · subst a; simp [h]; field_simp; ring
      by_cases aj : a = j
      · subst a; simp [h.symm]; field_simp; ring
      simp [ai,aj]
    simp only [mul_transvection_apply_of_ne _ _ _ _ bi,mul_transvection_apply_of_ne _ _ _ _ bj]
    by_cases ab : a = b
    · subst a; simp [bi,bj]
    simp [ab]
  rw [e,one_mul]
  repeat' first | apply Reach.mul | apply shear h | apply shear h.symm

theorem special [Nontrivial ι] (A : Matrix ι ι ℝ) (d : A.det = 1) : Reach A := by
  exact SpecialLinearGroup.diagonal_transvection_induction' (fun B => Reach B.val) ⟨A,d⟩
    (fun _ _ h _ hc => pair h _ hc) (fun _ _ h c => shear h c) (fun _ _ a b => a.mul b)

theorem positive [Nontrivial ι] (A : Matrix ι ι ℝ) (d : 0 < A.det) : Reach A := by
  let i : ι := Classical.arbitrary ι
  let D := fun a : ℝ => diagonal (fun j => if j = i then a else 1)
  have detD (a) : (D a).det = a := by simp [D,det_diagonal,Finset.prod_ite_eq']
  have D1 : D 1 = 1 := by simp [D]
  have sp := special (D A.det⁻¹ * A) (by rw [det_mul,detD,inv_mul_cancel₀ d.ne'])
  have dr : Reach (D A.det) := by
    refine ⟨fun t => D ((1-t)^2+t^2*A.det),?_,?_,by simpa using D1,by simp⟩
    · intro j k
      simp only [D,diagonal_apply]
      split_ifs <;> fun_prop
    · intro t
      rw [detD]
      by_cases ht : t = 0
      · simp [ht]
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ht) d)).ne'
  have eq : D A.det * D A.det⁻¹ = 1 := by
    rw [← D1]
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp [d.ne']
  simpa only [← Matrix.mul_assoc,eq,Matrix.one_mul] using dr.mul sp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem linear_path (dim : 1 < Module.finrank ℝ V)
    (D : V →L[ℝ] V) (pos : 0 < D.toLinearMap.det) :
    ∃ F : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ F ∧ (∀ t, Function.Injective (F t)) ∧
      F 0 = ContinuousLinearMap.id ℝ V ∧ F 1 = D := by
  let b := Module.finBasis ℝ V
  have : Nontrivial (Fin (Module.finrank ℝ V)) := Fin.nontrivial_iff_two_le.mpr dim
  obtain ⟨B,sm,det,h0,h1⟩ := positive (LinearMap.toMatrix b b D.toLinearMap)
    (by rw [LinearMap.det_toMatrix]; exact pos)
  let L := (Matrix.toLin b b).trans LinearMap.toContinuousLinearMap
  refine ⟨fun t => L (B t),?_,?_,by simp [h0,L]; rfl,by simp [h1,L]; rfl⟩
  · have e (t : ℝ) : L (B t) = ∑ i, ∑ j, B t i j • L (Matrix.single i j 1) := by
      conv => lhs; rw [matrix_eq_sum_single (B t)]
      simp only [map_sum,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    simp_rw [e]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (sm i j).smul contDiff_const
  · intro t
    change Function.Injective ((Matrix.toLin b b) (B t))
    rw [← LinearMap.ker_eq_bot]
    by_contra bad
    exact det t (by rw [← LinearMap.det_toLin b]; exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr bad)

def transverse (A : ℝ × V →L[ℝ] ℝ × V) : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ ℝ V).comp (A.comp (ContinuousLinearMap.inr ℝ ℝ V))

theorem transverse_det (A : ℝ × V →L[ℝ] ℝ × V) (fix : ∀ t : ℝ, A (t,0) = (t,0)) :
    (transverse A).toLinearMap.det = A.toLinearMap.det := by
  let u : Module.Dual ℝ (ℝ × V) := (LinearMap.fst ℝ ℝ V).comp
    (A.toLinearMap.comp ((LinearMap.inr ℝ ℝ V).comp (LinearMap.snd ℝ ℝ V)))
  have eq : A.toLinearMap = (LinearMap.prodMap LinearMap.id (transverse A).toLinearMap).comp
      (LinearMap.transvection u (1,0)) := by
    apply LinearMap.ext
    rintro ⟨t,v⟩
    have e : A (t,v) = (t,0) + A (0,v) := by rw [← fix,← map_add]; simp
    rw [LinearMap.comp_apply,LinearMap.transvection.apply]
    change A (t,v) = (t + (A (0,v)).1 * 1,transverse A (v + (A (0,v)).1 • (0:V)))
    rw [e,mul_one,smul_zero,add_zero]
    exact Prod.ext rfl (zero_add _)
  have uz : u (1,0) = 0 := by change (A (0,0)).1 = 0; rw [fix]
  rw [eq,LinearMap.det_comp,LinearMap.det_prodMap,LinearMap.transvection.det,uz]
  simp

/-- Deform the transverse block and the axial shear separately. The cutoff makes both ends stationary. -/
theorem fixed_path (dim : 1 < Module.finrank ℝ V) (A : ℝ × V →L[ℝ] ℝ × V)
    (fix : ∀ t : ℝ, A (t,0) = (t,0)) (pos : 0 < A.toLinearMap.det) :
    ∃ B : ℝ → ℝ × V →L[ℝ] ℝ × V, ContDiff ℝ ∞ B ∧
      (∀ s t : ℝ, B s (t,0) = (t,0)) ∧ (∀ s, Function.Injective (B s)) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), B s = ContinuousLinearMap.id ℝ _) ∧
      (∀ᶠ s in 𝓝 (1:ℝ), B s = A) := by
  obtain ⟨F,sf,inj,h0,h1⟩ := linear_path dim (transverse A) (by rw [transverse_det A fix]; exact pos)
  let P := ContinuousLinearMap.fst ℝ ℝ V
  let Q := ContinuousLinearMap.snd ℝ ℝ V
  let U := ContinuousLinearMap.inl ℝ ℝ V
  let W := ContinuousLinearMap.inr ℝ ℝ V
  let J := U.comp (P.comp (A.comp (W.comp Q)))
  let G := fun t : ℝ => U.comp P + t • J + W.comp ((F t).comp Q)
  have sg : ContDiff ℝ ∞ G := by unfold G; fun_prop
  have eg (s : ℝ) (z : ℝ × V) : G s z = (z.1 + s * (A (0,z.2)).1, F s z.2) := by
    simp [G,U,W,P,Q,J,Prod.mk_add_mk,Prod.smul_mk]
  have g0 : G 0 = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    simp [eg,h0]
  have g1 : G 1 = A := by
    apply ContinuousLinearMap.ext
    intro z
    have e : A z = (z.1,0) + A (0,z.2) := by rw [← fix,← map_add]; simp
    rw [eg,h1,one_mul]
    refine Eq.trans ?_ e.symm
    exact Prod.ext rfl (zero_add _).symm
  let σ := fun s : ℝ => Real.smoothTransition (3*s-1)
  have ss : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ fun s : ℝ => 3*s-1)
  refine ⟨G ∘ σ,sg.comp ss,?_,?_,?_,?_⟩
  · intro s t
    have ez : A (0,0) = (0,0) := fix 0
    simp [eg,ez]
  · intro s z w e
    simp only [Function.comp_apply,eg,Prod.mk.injEq] at e
    have eq := inj _ e.2
    exact Prod.ext (add_right_cancel (by rw [← e.1,eq] : z.1 + σ s * (A (0,w.2)).1 =
      w.1 + σ s * (A (0,w.2)).1)) eq
  · filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)] with t ht
    have e : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [Function.comp_apply,e,g0]
  · filter_upwards [lt_mem_nhds (by norm_num : (2:ℝ)/3 < 1)] with t ht
    have e : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [Function.comp_apply,e,g1]

end FramePath
end IndexGeometry.TOP08.FramedBinary.Meridian
end

noncomputable section
namespace IndexGeometry.TOP08.FramedBinary
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}
open Set Filter FramedBinarySpec FramedArcSpec
variable {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}

namespace Meridian
open Cuts
variable {a : Sheet S R b h} {x : P} {s n : ℝ}
  {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)} {M : Space}

structure EndChart (a : Sheet S R b h) (x : P) (s n : ℝ)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) where
  g : TubePoint P.dim → R.M
  pole : atEnd s (S.radial x) = (s,0)
  sm : ∀ᶠ z in 𝓝 (s,0), ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g z
  disk : ∀ᶠ y in 𝓝 x, g (atEnd s (S.radial y)) = baseMap a.lift y ∧ ∀ i,
        (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial y))
          (firstColumn n (J (Pi.single i 1))) : E R.M.dim) = a.N i y

theorem endpoint (a : Sheet S R b h) (s : ℝ) (hn : n^2 = 1) (hx : S.radial x 0 = n)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) : Nonempty (EndChart a x s n J) := by
  obtain ⟨g,sm,d⟩ := end_coordinates a s hn hx J
  exact ⟨⟨g,by simp [atEnd,tail_zero (S:=S) (x:=x) (hx ▸ hn : S.radial x 0 ^ 2 = 1)],sm,d⟩⟩

theorem EndChart.reg (A : EndChart a x s n J) :
    Function.Bijective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model A.g (s,0)) := by
  rw [← A.pole]
  exact end_regular a s n J A.g (by rw [A.pole]; exact A.sm.self_of_nhds) A.disk

theorem EndChart.germ (A : EndChart a x s n J) :
    Germ a x s (fun t => A.g (t,0)) := by
  let i : ℝ →L[ℝ] TubePoint P.dim := ContinuousLinearMap.inl ℝ _ _
  have si : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,TubePoint P.dim) ∞ i := i.contDiff.contMDiff
  refine ⟨by dsimp only; rw [← A.pole]; exact A.disk.self_of_nhds.1,?_,?_⟩
  · filter_upwards [i.continuous.continuousAt.eventually A.sm] with t ht using ht.comp t (si t)
  let q := fun y => atEnd s (S.radial y)
  have sq : ContMDiff P.model 𝓘(ℝ,TubePoint P.dim) ∞ q :=
    (show ContDiff ℝ ∞ (atEnd (k:=P.dim) s) by unfold atEnd; fun_prop).contMDiff.comp S.smooth
  have eq : baseMap a.lift =ᶠ[𝓝 x] A.g ∘ q := A.disk.mono fun _ h => h.1.symm
  have d := (A.sm.self_of_nhds.mdifferentiableAt (by simp))
  have ep : q x = (s,0) := A.pole
  have de := mfderiv_comp x (f:=q) (g:=A.g) (by rw [ep]; exact d)
    ((sq x).mdifferentiableAt (by simp))
  have di := mfderiv_comp s (f:=i) (g:=A.g) d ((si s).mdifferentiableAt (by simp))
  have pr : (fun z : TubePoint P.dim => z.1) ∘ q = fun _ => s := rfl
  let p : TubePoint P.dim →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  have dp := mfderiv_comp x (f:=q) (g:=p) ((p.contDiff.contMDiff (n:=∞) _).mdifferentiableAt (by simp))
    ((sq x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at di dp
  rw [show (⇑p ∘ q) = fun _ => s from pr,mfderiv_const] at dp
  rintro ⟨w,hw⟩
  have he := (DFunLike.congr_fun de w).symm.trans
    (((DFunLike.congr_fun eq.mfderiv_eq w).symm.trans hw).trans (DFunLike.congr_fun di 1))
  change (mfderiv _ _ A.g (q x) _ : E R.M.dim) = (mfderiv _ _ A.g (s,0) _ : E R.M.dim) at he
  rw [ep] at he
  have h1 := congrArg p (A.reg.1 he)
  have bad : (0:ℝ) = 1 := (DFunLike.congr_fun dp w).trans h1
  exact zero_ne_one bad

theorem regular_near {g : TubePoint k → M} {z : TubePoint k}
    (sm : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ g w)
    (inj : Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model g z)) :
    ∀ᶠ w in 𝓝 z, Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model g w) := by
  let e := extChartAt M.model (g z)
  have atZ := sm.self_of_nhds
  have src : ∀ᶠ w in 𝓝 z, g w ∈ e.source :=
    atZ.continuousAt.eventually ((isOpen_extChartAt_source _).eventually_mem
      (mem_extChartAt_source _))
  have c : ContDiffAt ℝ 1 (e ∘ g) z :=
    ((contMDiffAt_extChartAt' (I:=M.model) (n:=∞) (mem_chart_source _ (g z))).comp z
      atZ).contDiffAt.of_le (by simp)
  have ie : Function.Injective (fderiv ℝ (e ∘ g) z) := by
    have md := (atZ.mdifferentiableAt (by simp)).mfderiv_abuse
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      range_id,fderivWithin_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id] at md
    intro a b eq
    exact inj ((DFunLike.congr_fun md a).trans (eq.trans (DFunLike.congr_fun md b).symm))
  have ct := c.continuousAt_fderiv (by simp)
  filter_upwards [sm,src,ct.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem ie)]
    with w hw hs hi
  have de : ContMDiffAt M.model 𝓘(ℝ,E M.dim) ∞ e (g w) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hs)
  have d := mfderiv_comp w (de.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at d
  intro u v huv
  apply hi
  exact (DFunLike.congr_fun d u).trans ((congrArg (mfderiv M.model 𝓘(ℝ,E M.dim) e (g w))
    huv).trans (DFunLike.congr_fun d v).symm)

open private FramedArc.cov from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedArc in
theorem EndChart.contact [ConnectedSpace R.M] (A : EndChart a x s n J)
    {G : TubePoint P.dim → Total b} (cg : ContinuousAt G (s,0)) (start : G (s,0) = a.lift x)
    (eq : down ∘ G =ᶠ[𝓝 (s,0)] A.g) :
    ∀ᶠ y in 𝓝 x, Contact a s n J G y := by
  obtain ⟨e,hx,he⟩ := (FramedArc.cov b).isLocalHomeomorph (a.lift x)
  have cq : Tendsto (fun y => atEnd s (S.radial y)) (𝓝 x) (𝓝 (s,0)) := by
    rw [← A.pole]
    exact (continuous_const.prodMk ((tail_cont S).prodMk continuous_const)).continuousAt
  have ev := e.open_source.eventually_mem hx
  have t : Tendsto G (𝓝 (s,0)) (𝓝 (a.lift x)) := start ▸ cg
  filter_upwards [A.disk,cq.eventually eq.eventuallyEq_nhds,cq.eventually (t.eventually ev),
    a.lift.continuous.continuousAt.eventually ev] with y hy ey uy vy
  refine ⟨e.injOn uy vy ?_,?_⟩
  · rw [← he]
    exact ey.self_of_nhds.trans hy.1
  · intro i
    unfold pushColumn
    rw [ey.mfderiv_eq]
    exact hy.2 i

section Blend
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def blend (f g : V → W) (u : V → ℝ) (x : V) := f x + u x • (g x - f x)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem blend_eq {f g : V → W} {x : V} (e : f x = g x) (u : V → ℝ) :
    blend f g u x = f x := by simp [blend,e]

theorem blend_deriv {f g : V → W} {x : V} (e : f x = g x) (df : DifferentiableAt ℝ f x)
    (dg : DifferentiableAt ℝ g x) {u : V → ℝ} (du : DifferentiableAt ℝ u x) :
    fderiv ℝ (blend f g u) x = (1-u x) • fderiv ℝ f x + u x • fderiv ℝ g x := by
  change fderiv ℝ (f + u • (g - f)) x = _
  rw [fderiv_add df (du.smul (dg.sub df)),fderiv_smul du (dg.sub df),
    fderiv_sub dg df,Pi.sub_apply,e,sub_self,ContinuousLinearMap.smulRight_zero,add_zero,
    smul_sub,sub_smul,one_smul]
  abel

theorem blend_regular [FiniteDimensional ℝ V] {f g : V → W} {x : V} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) (same : fderiv ℝ f x = fderiv ℝ g x)
    (reg : Function.Injective (fderiv ℝ f x)) :
    ∀ᶠ y in 𝓝 x, f y = g y → ∀ u : V → ℝ, DifferentiableAt ℝ u y →
      u y ∈ Icc (0:ℝ) 1 → Function.Injective (fderiv ℝ (blend f g u) y) := by
  have op : IsOpen {L : V →L[ℝ] W | Function.Injective L} := ContinuousLinearMap.isOpen_injective
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp op (fderiv ℝ f x) reg
  have m := Metric.ball_mem_nhds (fderiv ℝ f x) hr
  have m' := m
  rw [same] at m'
  filter_upwards [(hf.continuousAt_fderiv one_ne_zero).eventually (eventually_mem_set.mpr m),
    (hg.continuousAt_fderiv one_ne_zero).eventually (eventually_mem_set.mpr m'),
    hf.eventually (by simp),hg.eventually (by simp)] with y fy gy sy ty
  intro e u du hu
  rw [blend_deriv e (sy.differentiableAt one_ne_zero) (ty.differentiableAt one_ne_zero) du]
  rw [← same] at gy
  exact h ((convex_ball (fderiv ℝ f x) r) fy gy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _))

end Blend

theorem lift_axis [ConnectedSpace R.M] {γ : ℝ → Total b} (ct : Continuous γ)
    {g : TubePoint k → R.M}
    (cg : ∀ᶠ z in 𝓝ˢ (line k), ContinuousAt g z ∧ g z ∈ R.M.model.interior R.M)
    (eq : ∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), g (t,0) = down (γ t)) :
    ∃ G : TubePoint k → Total b,
      (∀ᶠ z in 𝓝ˢ (line k), ContinuousAt G z ∧ G z ∈ interiorLift b ∧ down (G z) = g z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (t,0) = γ t := by
  rw [line,isCompact_Icc.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton] at cg
  obtain ⟨u,hu,v,hv,hg⟩ := mem_prod_iff.mp cg
  obtain ⟨U,oU,subU,hU⟩ := mem_nhdsSet_iff_exists.mp (inter_mem hu eq)
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp hv
  let D : Set (TubePoint k) := U ×ˢ Metric.ball 0 δ
  have od : IsOpen D := oU.prod Metric.isOpen_ball
  have ld : line k ⊆ D := prod_mono subU (singleton_subset_iff.mpr (Metric.mem_ball_self pos))
  let slide : unitInterval × D → TubePoint k := fun z => (z.2.val.1,z.1.val • z.2.val.2)
  have cs : Continuous slide := by unfold slide; fun_prop
  have good (z : unitInterval × D) : ContinuousAt g (slide z) ∧
      g (slide z) ∈ R.M.model.interior R.M := by
    apply hg
    refine ⟨(hU z.2.property.1).1,ball ?_⟩
    have hδ := z.2.property.2
    rw [Metric.mem_ball,dist_eq_norm]
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2)
      (by simpa [Metric.mem_ball] using hδ)
  let H : C(unitInterval × D,R.M) := ⟨g ∘ slide,continuous_iff_continuousAt.mpr
    fun z => (good z).1.comp cs.continuousAt⟩
  let f : C(D,Total b) := ⟨fun z => γ z.val.1,ct.comp (continuous_subtype_val.fst)⟩
  have e0 (z : D) : g (z.val.1,0) = down (f z) := (hU z.property.1).2
  obtain ⟨L,ins,proj,fix⟩ := FramedArc.deform f H
    (fun z => by simpa [H,slide] using e0 z) (fun z => (good (1,z)).2)
  let G := Function.extend (Subtype.val : D → TubePoint k) L (fun _ => γ 0)
  have onD (z : D) : G z.val = L z := Subtype.val_injective.extend_apply _ _ _
  have con : ContinuousOn G D := continuousOn_iff_continuous_domRestrict.mpr
    (show Continuous (D.domRestrict G) from by rw [show D.domRestrict G = L from funext onD]; exact L.continuous)
  refine ⟨G,?_,?_⟩
  · filter_upwards [od.mem_nhdsSet.mpr ld] with z hz
    refine ⟨con.continuousAt (od.mem_nhds hz),?_,?_⟩
    · rw [show G z = L ⟨z,hz⟩ from onD ⟨z,hz⟩]
      exact ins (mem_range_self _)
    · rw [show G z = L ⟨z,hz⟩ from onD ⟨z,hz⟩,proj]
      simp [H,slide]
  · intro t ht
    let z : D := ⟨(t,0),ld ⟨ht,rfl⟩⟩
    exact (onD z).trans (fix z (by
      intro u; simpa [H,slide,f,z] using e0 z))

theorem tube_from_base [ConnectedSpace R.M] [Finite ι] {c : ℝ}
    (hc : Clear l r o c) (hi : c < 1)
    {y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    (L : EndChart l x 0 1 J) (T : EndChart r y 1 (-1) J)
    {γ : ℝ → Total b} (ct : Continuous γ) (ins : range γ ⊆ interiorLift b)
    (start : γ 0 = l.lift x) (finish : γ 1 = r.lift y)
    (inj : InjOn (down ∘ γ) (Icc 0 1))
    (avoid : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i z, down (γ t) ≠ baseMap (family l r o i).lift z)
    {g : TubePoint P.dim → R.M}
    (sm : ∀ᶠ z in 𝓝ˢ (line P.dim), ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g z)
    (reg : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (t,0)))
    (eq : ∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), g (t,0) = down (γ t))
    (left : g =ᶠ[𝓝 (0,0)] L.g) (right : g =ᶠ[𝓝 (1,0)] T.g) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : Tube l r o ε, B.J = J := by
  have ax (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g (t,0) = down (γ t) :=
    subset_of_mem_nhdsSet eq ht
  have ne : ∀ᶠ z in 𝓝ˢ (line P.dim), g z ∈ R.M.model.interior R.M ∧
      Function.Injective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g z) := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change w = 0 at hw
    subst w
    have st := eventually_nhdsSet_iff_forall.mp sm (t,0) ⟨ht,rfl⟩
    have it : g (t,0) ∈ R.M.model.interior R.M := by
      rw [ax t ht]; exact ins (mem_range_self t)
    exact (st.self_of_nhds.continuousAt.eventually
      ((R.M.model.isOpen_interior (n:=∞) (by simp)).eventually_mem it)).and
        (regular_near st (reg t ht))
  obtain ⟨G,hG,eG⟩ := lift_axis ct ((sm.and ne).mono fun _ h =>
    ⟨h.1.continuousAt,h.2.1⟩) eq
  have ge : down ∘ G =ᶠ[𝓝ˢ (line P.dim)] g := hG.mono fun _ h => h.2.2
  have rg : ∀ᶠ z in 𝓝ˢ (line P.dim), RegularAt (R:=R) (P:=P) G z := by
    have ee : ∀ᶠ z in 𝓝ˢ (line P.dim), down ∘ G =ᶠ[𝓝 z] g := by
      rw [eventually_nhdsSet_iff_forall]
      exact fun z hz => (show down ∘ G =ᶠ[𝓝 z] g from
        eventually_nhdsSet_iff_forall.mp ge z hz).eventuallyEq_nhds
    filter_upwards [hG,sm,ne,ee] with z hz sz nz ez
    exact ⟨hz.1,hz.2.1,sz.congr_of_eventuallyEq ez,by rw [ez.mfderiv_eq]; exact nz.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have g0 : ((0,0) : TubePoint P.dim) ∈ line P.dim := ⟨h0,rfl⟩
  have g1 : ((1,0) : TubePoint P.dim) ∈ line P.dim := ⟨h1,rfl⟩
  have cl := L.contact (subset_of_mem_nhdsSet hG g0).1 ((eG 0 h0).trans start)
    (Filter.EventuallyEq.trans (eventually_nhdsSet_iff_forall.mp ge _ g0) left)
  have cr := T.contact (subset_of_mem_nhdsSet hG g1).1 ((eG 1 h1).trans finish)
    (Filter.EventuallyEq.trans (eventually_nhdsSet_iff_forall.mp ge _ g1) right)
  obtain ⟨ε,pos,B,_,bj⟩ := shrink hc hi hx hy rg (by
    intro t ht u hu e
    apply inj ht hu
    simpa only [Function.comp_apply,eG t ht,eG u hu] using e) (by
    intro t ht i z; rw [eG _ (Ioo_subset_Icc_self ht)]; exact avoid t ht i z) cl cr
  exact ⟨ε,pos,B,bj⟩


section LocalArc
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem completeVelocity (hd : 1 + Module.finrank ℝ V = Module.finrank ℝ W)
    (D : ℝ →L[ℝ] W) (hn : D 1 ≠ 0) :
    ∃ B : V →L[ℝ] W, Function.Injective (fun z : ℝ × V => D z.1 + B z.2) := by
  have inj : Function.Injective D := by
    intro u v h
    have hh : (u-v) • D 1 = 0 := by rw [← map_smul,smul_eq_mul,mul_one,map_sub,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hn)
  let U := LinearMap.range D.toLinearMap
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl U
  let e : V ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq _ _ (by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    have hu : Module.finrank ℝ U = 1 :=
      (LinearMap.finrank_range_of_inj (f:=D.toLinearMap) inj).trans (Module.finrank_self ℝ)
    omega)
  refine ⟨(Q.subtype.comp e.toLinearMap).toContinuousLinearMap,?_⟩
  intro z w eq
  have pair : ((⟨D z.1,⟨z.1,rfl⟩⟩,e z.2) : U × Q) = (⟨D w.1,⟨w.1,rfl⟩⟩,e w.2) :=
    (U.prodEquivOfIsCompl Q hQ).injective eq
  exact Prod.ext (inj (congrArg (fun p : U × Q => p.1.val) pair)) (e.injective (congrArg Prod.snd pair))

end LocalArc

theorem local_extension {t : ℝ} {f : ℝ → M}
    (hd : 1 + Module.finrank ℝ (E k × E (k-1)) = Module.finrank ℝ (E M.dim))
    (hi : f t ∈ M.model.interior M)
    (sm : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ f s)
    (hn : mfderiv 𝓘(ℝ,ℝ) M.model f t (1 : ℝ) ≠ 0) :
    ∃ g : TubePoint k → M, (∀ᶠ s in 𝓝 t, g (s,0) = f s) ∧
      (∀ᶠ z in 𝓝 (t,0), ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ g z) ∧
      Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model g (t,0)) := by
  let e := extChartAt M.model (f t)
  let u := e ∘ f
  have v : fderiv ℝ u t 1 ≠ 0 := by
    rw [show fderiv ℝ u t = _ from (FramedArc.chartVelocity sm.self_of_nhds).symm]
    exact hn
  obtain ⟨B,inj⟩ := completeVelocity hd (fderiv ℝ u t) v
  have src : ∀ᶠ s in 𝓝 t, f s ∈ e.source := sm.self_of_nhds.continuousAt.eventually
    ((isOpen_extChartAt_source (I:=M.model) (f t)).eventually_mem (mem_extChartAt_source (I:=M.model) (f t)))
  have su : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ u s := by
    filter_upwards [sm,src] with s hs he
    exact ((contMDiffAt_extChartAt' (I:=M.model) (n:=∞) (x:=f t) (x':=f s)
      (by simpa only [e,extChartAt_source] using he)).comp s hs).contDiffAt
  let F := fun z : TubePoint k => u z.1 + B z.2
  have sf : ∀ᶠ z in 𝓝 ((t,0) : TubePoint k), ContDiffAt ℝ ∞ F z := by
    filter_upwards [(continuous_fst.continuousAt (x:=((t,0) : TubePoint k))).eventually su]
      with z hz using (hz.comp z contDiffAt_fst).add (B.contDiff.contDiffAt.comp z contDiffAt_snd)
  have target : F (t,0) ∈ interior e.target := by
    simp only [F,map_zero,add_zero]
    exact M.model.isInteriorPoint_iff.mp hi
  have ok := sf.self_of_nhds.continuousAt.eventually (isOpen_interior.eventually_mem target)
  let g := e.symm ∘ F
  have sg : ∀ᶠ z in 𝓝 ((t,0) : TubePoint k), ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ g z := by
    filter_upwards [sf,ok] with z hz h
    exact ((contMDiffOn_extChartAt_symm (I:=M.model) (n:=∞) (f t) _ (interior_subset h)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp h)).comp z hz.contMDiffAt
  have axis : ∀ᶠ s in 𝓝 t, g (s,0) = f s := by
    filter_upwards [src] with s hs
    simpa [g,F,u] using e.left_inv hs
  refine ⟨g,axis,sg,?_⟩
  have eq : e ∘ g =ᶠ[𝓝 ((t,0) : TubePoint k)] F :=
    ok.mono fun _ h => e.right_inv (interior_subset h)
  have de : ContMDiffAt M.model 𝓘(ℝ,E M.dim) ∞ e (g (t,0)) := by
    rw [axis.self_of_nhds]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have d := mfderiv_comp (t,0) (de.mdifferentiableAt (by simp))
    (sg.self_of_nhds.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,eq.fderiv_eq] at d
  have du := (su.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have df := (du.comp ((t,0) : TubePoint k) (hasFDerivAt_fst)).add
    (B.hasFDerivAt.comp ((t,0) : TubePoint k) (hasFDerivAt_snd))
  rw [show fderiv ℝ F (t,0) = _ from df.fderiv] at d
  intro z w h
  apply inj
  exact (DFunLike.congr_fun d z).trans ((congrArg (mfderiv M.model 𝓘(ℝ,E M.dim) e (g (t,0)))
    h).trans (DFunLike.congr_fun d w).symm)

/-- Regular coordinates with prescribed axis on an open neighborhood. -/
def Along (f : ℝ → M) (g : TubePoint k → M) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, g (s,0) = f s) ∧
  (∀ᶠ z in 𝓝 (t,0), ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ g z) ∧
  Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model g (t,0))

theorem Along.eventually {f : ℝ → M} {g : TubePoint k → M} {t : ℝ}
    (a : Along f g t) : ∀ᶠ u in 𝓝 t, Along f g u := by
  have ct : Continuous (fun u : ℝ => ((u,0) : TubePoint k)) := by fun_prop
  filter_upwards [eventually_eventually_nhds.mpr a.1,
    ct.continuousAt.eventually (eventually_eventually_nhds.mpr a.2.1),
    ct.continuousAt.eventually (regular_near a.2.1 a.2.2)] with s e h r using ⟨e,h,r⟩

section Alignment
variable {f : ℝ → M} {g h : TubePoint k → M} {t : ℝ}

def axisIn (k : ℕ) : ℝ →L[ℝ] TubePoint k := ContinuousLinearMap.inl ℝ _ _

def jet (g : TubePoint k → M) (t : ℝ) : TubePoint k →L[ℝ] E M.dim :=
  mfderiv 𝓘(ℝ,TubePoint k) M.model g (t,0)

theorem Along.axial (a : Along f g t) :
    (jet g t).comp (axisIn k) = (mfderiv 𝓘(ℝ,ℝ) M.model f t : ℝ →L[ℝ] E M.dim) := by
  have e : g ∘ axisIn k =ᶠ[𝓝 t] f := a.1
  have d := mfderiv_comp t (g:=g) (f:=axisIn k)
    (a.2.1.self_of_nhds.mdifferentiableAt (by simp))
    (((axisIn k).contDiff.contMDiff (n:=∞) t).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at d
  exact d.symm.trans e.mfderiv_eq

theorem Along.align (a : Along f g t) (b : Along f h t)
    (hd : Module.finrank ℝ (TubePoint k) = Module.finrank ℝ (E M.dim)) :
    ∃ A : TubePoint k ≃L[ℝ] TubePoint k,
      (∀ s : ℝ, A (s,0) = (s,0)) ∧ jet (h ∘ A) t = jet g t ∧
      ∀ s, Along f h s → Along f (h ∘ A) s := by
  have bij (u : TubePoint k → M) (au : Along f u t) : Function.Bijective (jet u t) :=
    ⟨au.2.2,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (jet u t).toLinearMap) hd).mp au.2.2⟩
  let G := LinearEquiv.ofBijective (jet g t).toLinearMap (bij g a)
  let H := LinearEquiv.ofBijective (jet h t).toLinearMap (bij h b)
  let A := (G.trans H.symm).toContinuousLinearEquiv
  have matchD (z : TubePoint k) : jet h t (A z) = jet g t z := H.apply_symm_apply (G z)
  have fix (s : ℝ) : A (s,0) = (s,0) := by
    apply (bij h b).1
    rw [matchD]
    exact DFunLike.congr_fun (a.axial.trans b.axial.symm) s
  have calcD (s : ℝ) (hs : Along f h s) :
      jet (h ∘ A) s = (jet h s).comp A.toContinuousLinearMap := by
    have md : ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ h (A (s,0)) := by
      rw [fix]; exact hs.2.1.self_of_nhds
    have d := mfderiv_comp (s,0) (md.mdifferentiableAt (by simp))
      ((A.toContinuousLinearMap.contDiff.contMDiff (n:=∞) _).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,show fderiv ℝ A (s,0) = A.toContinuousLinearMap from A.toContinuousLinearMap.hasFDerivAt.fderiv] at d
    unfold jet
    exact d.trans (by change (mfderiv 𝓘(ℝ,TubePoint k) M.model h (A (s,0)) : TubePoint k →L[ℝ] E M.dim).comp A.toContinuousLinearMap = _
                      rw [fix])
  refine ⟨A,fix,(calcD t b).trans (ContinuousLinearMap.ext matchD),?_⟩
  intro s hs
  refine ⟨?_,?_,show Function.Injective (jet (h ∘ A) s) from ?_⟩
  · filter_upwards [hs.1] with u hu
    rw [Function.comp_apply,fix,hu]
  · have c : Tendsto A (𝓝 (s,0)) (𝓝 (s,0)) := by
      simpa only [fix] using (A.continuous.tendsto (s,0))
    filter_upwards [c.eventually hs.2.1] with z hz using
      hz.comp z (A.toContinuousLinearMap.contDiff.contMDiff z)
  · rw [calcD s hs]
    exact (show Function.Injective (jet h s) from hs.2.2).comp A.injective

end Alignment

section Glue
variable {f : ℝ → M} {g h : TubePoint k → M} {t : ℝ}

theorem Along.congr (a : Along f g t) (e : h =ᶠ[𝓝 (t,0)] g) : Along f h t := by
  refine ⟨?_,?_,by rw [e.mfderiv_eq]; exact a.2.2⟩
  · have ct : Continuous (fun u : ℝ => ((u,0) : TubePoint k)) := by fun_prop
    filter_upwards [a.1,ct.continuousAt.eventually e] with u hu eu using eu.trans hu
  · filter_upwards [a.2.1,e.eventuallyEq_nhds] with z hz ez using hz.congr_of_eventuallyEq ez

theorem chart_along (a : Along f g t) :
    ∀ᶠ z in 𝓝 ((t,0) : TubePoint k),
      g z ∈ (extChartAt M.model (f t)).source ∧
      ContDiffAt ℝ ∞ (extChartAt M.model (f t) ∘ g) z := by
  have src : g (t,0) ∈ (extChartAt M.model (f t)).source := by
    rw [a.1.self_of_nhds]; exact mem_extChartAt_source _
  filter_upwards [a.2.1,a.2.1.self_of_nhds.continuousAt.eventually
    ((isOpen_extChartAt_source _).eventually_mem src)] with z hz he
  exact ⟨he,((contMDiffAt_extChartAt' (I:=M.model) (n:=∞)
    (by simpa only [extChartAt_source] using he)).comp z hz).contDiffAt⟩

theorem chart_jet (a : Along f g t) :
    fderiv ℝ (extChartAt M.model (f t) ∘ g) (t,0) = jet g t := by
  have md := (a.2.1.self_of_nhds.mdifferentiableAt (by simp)).mfderiv_abuse
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
    range_id,fderivWithin_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id] at md
  rw [← a.1.self_of_nhds]
  exact md.symm

theorem chart_pull {u : ℝ} {F : TubePoint k → E M.dim}
    (s : ∀ᶠ z in 𝓝 (u,0), ContDiffAt ℝ ∞ F z)
    (r : Function.Injective (fderiv ℝ F (u,0)))
    (a : ∀ᶠ v in 𝓝 u, F (v,0) = extChartAt M.model (f t) (f v) ∧
      f v ∈ (extChartAt M.model (f t)).source)
    (i : F (u,0) ∈ interior (extChartAt M.model (f t)).target) :
    Along f ((extChartAt M.model (f t)).symm ∘ F) u := by
  let e := extChartAt M.model (f t)
  let G := e.symm ∘ F
  have ok := s.self_of_nhds.continuousAt.eventually (isOpen_interior.eventually_mem i)
  have sg : ∀ᶠ z in 𝓝 ((u,0) : TubePoint k), ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ G z := by
    filter_upwards [s,ok] with z hz h
    exact ((contMDiffOn_extChartAt_symm (I:=M.model) (n:=∞) (f t) _ (interior_subset h)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp h)).comp z hz.contMDiffAt
  have eq : e ∘ G =ᶠ[𝓝 ((u,0) : TubePoint k)] F :=
    ok.mono fun _ h => e.right_inv (interior_subset h)
  have axis : ∀ᶠ v in 𝓝 u, G (v,0) = f v := by
    filter_upwards [a] with v hv
    change e.symm (F (v,0)) = _
    rw [hv.1]; exact e.left_inv hv.2
  refine ⟨axis,sg,?_⟩
  have de : ContMDiffAt M.model 𝓘(ℝ,E M.dim) ∞ e (G (u,0)) := by
    rw [axis.self_of_nhds]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using a.self_of_nhds.2)
  have d := mfderiv_comp (u,0) (de.mdifferentiableAt (by simp))
    (sg.self_of_nhds.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,eq.fderiv_eq] at d
  intro z w h
  apply r
  exact (DFunLike.congr_fun d z).trans ((congrArg (mfderiv M.model 𝓘(ℝ,E M.dim) e (G (u,0)))
    h).trans (DFunLike.congr_fun d w).symm)

def mix (m : M) (g h : TubePoint k → M) (w : TubePoint k → ℝ) :=
  let e := extChartAt M.model m
  e.symm ∘ blend (e ∘ g) (e ∘ h) w

theorem mix_near (a : Along f g t) (b : Along f h t)
    (i : f t ∈ M.model.interior M) (j : jet g t = jet h t) :
    ∀ᶠ u in 𝓝 t, ∀ w : TubePoint k → ℝ, ContDiff ℝ ∞ w →
      w (u,0) ∈ Icc (0:ℝ) 1 → Along f (mix (f t) g h w) u := by
  let e := extChartAt M.model (f t)
  let G := e ∘ g
  let H := e ∘ h
  have sg := chart_along a
  have sh := chart_along b
  have inj : Function.Injective (fderiv ℝ G (t,0)) := by
    unfold G e; rw [chart_jet a]; exact a.2.2
  have reg := blend_regular (f:=G) (g:=H) (x:=(t,0))
    (sg.self_of_nhds.2.of_le (by simp)) (sh.self_of_nhds.2.of_le (by simp))
    ((chart_jet a).trans (j.trans (chart_jet b).symm)) inj
  have ti : G (t,0) ∈ interior e.target := by
    change e (g (t,0)) ∈ _
    rw [a.1.self_of_nhds]; exact M.model.isInteriorPoint_iff.mp i
  have ct : Continuous (fun u : ℝ => ((u,0) : TubePoint k)) := by fun_prop
  have ax : ∀ᶠ u in 𝓝 t, G (u,0) = H (u,0) ∧ G (u,0) = e (f u) ∧ f u ∈ e.source := by
    filter_upwards [a.1,b.1,ct.continuousAt.eventually sg] with u ha hb hs
    simp only [G,H,Function.comp_apply,ha,hb,true_and]
    rw [← ha]; exact hs.1
  filter_upwards [ct.continuousAt.eventually reg,ct.continuousAt.eventually
    (eventually_eventually_nhds.mpr (sg.and sh)),eventually_eventually_nhds.mpr ax,
    ct.continuousAt.eventually (sg.self_of_nhds.2.continuousAt.eventually
      (isOpen_interior.eventually_mem ti))] with u hr hs ha ht
  intro w hw hw'
  apply chart_pull (F:=blend G H w)
  · filter_upwards [hs] with z hz
    exact hz.1.2.add (hw.contDiffAt.smul (hz.2.2.sub hz.1.2))
  · exact hr ha.self_of_nhds.1 w (hw.differentiable (by simp) _) hw'
  · filter_upwards [ha] with v hv
    rw [blend_eq hv.1]; exact hv.2
  · rw [blend_eq ha.self_of_nhds.1]; exact ht

end Glue

section Splice
variable {f : ℝ → M} {g h : TubePoint k → M} {t : ℝ}

def switchWeight (a b : ℝ) (z : TubePoint k) :=
  Real.smoothTransition ((z.1-a)/(b-a))

theorem switchWeight_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (switchWeight (k:=k) a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun z : TubePoint k => (z.1-a)/(b-a)))

def splice (m : M) (g h : TubePoint k → M) (a b : ℝ) (z : TubePoint k) :=
  if z.1 < a then g z else if b < z.1 then h z else mix m g h (switchWeight a b) z

theorem splice_left (m : M) {a b u : ℝ} (hu : u < a) :
    splice m g h a b =ᶠ[𝓝 (u,0)] g := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hu)] with z hz
  exact ite_eq_left hz

theorem splice_right (m : M) {a b u : ℝ} (hab : a ≤ b) (hu : b < u) :
    splice m g h a b =ᶠ[𝓝 (u,0)] h := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hu)] with z hz
  exact (ite_eq_right (not_lt.mpr (hab.trans (le_of_lt hz)))).trans (ite_eq_left hz)

theorem splice_mid (m : M) {a b u : ℝ} (hab : a < b)
    (hg : ∀ᶠ z in 𝓝 ((u,0) : TubePoint k), g z ∈ (extChartAt M.model m).source)
    (hh : ∀ᶠ z in 𝓝 ((u,0) : TubePoint k), h z ∈ (extChartAt M.model m).source) :
    splice m g h a b =ᶠ[𝓝 (u,0)] mix m g h (switchWeight a b) := by
  let e := extChartAt M.model m
  filter_upwards [hg,hh] with z gz hz
  unfold splice
  split_ifs with ha hb
  · have w : switchWeight a b z = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ha.le) (sub_nonneg.mpr hab.le))
    simp only [mix,blend,w,zero_smul,add_zero,Function.comp_apply]
    exact (e.left_inv gz).symm
  · have w : switchWeight a b z = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr
        (by linarith))
    simp only [mix,blend,w,one_smul,show ∀ x y : E M.dim, x + (y-x) = y from fun x y => by abel,Function.comp_apply]
    exact (e.left_inv hz).symm
  · rfl

theorem splice_near (ag : Along f g t) (ah : Along f h t)
    (i : f t ∈ M.model.interior M) (j : jet g t = jet h t) :
    ∀ᶠ u in 𝓝 t, ∀ a b : ℝ, a < b → Along f (splice (f t) g h a b) u := by
  have ct : Continuous (fun u : ℝ => ((u,0) : TubePoint k)) := by fun_prop
  filter_upwards [mix_near ag ah i j,ct.continuousAt.eventually
    (eventually_eventually_nhds.mpr (chart_along ag)),ct.continuousAt.eventually
    (eventually_eventually_nhds.mpr (chart_along ah))] with u hu hg hh
  intro a b hab
  exact (hu _ (switchWeight_smooth a b) ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩).congr
    (splice_mid _ hab (hg.mono fun _ h => h.1) (hh.mono fun _ h => h.1))

end Splice

theorem append_piece {f : ℝ → M} {u v : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hd : Module.finrank ℝ (TubePoint k) = Module.finrank ℝ (E M.dim))
    (hi : f u ∈ M.model.interior M)
    (g h : TubePoint k → M) (ag : ∀ t ∈ Icc 0 u, Along f g t)
    (ah : ∀ t ∈ Icc u v, Along f h t) :
    ∃ G : TubePoint k → M, G =ᶠ[𝓝 (0,0)] g ∧ ∀ t ∈ Icc 0 v, Along f G t := by
  have gu := ag u ⟨hu,le_rfl⟩
  have hh := ah u ⟨le_rfl,hv.le⟩
  obtain ⟨A,_,eq,al⟩ := gu.align hh hd
  have near := splice_near gu (al u hh) hi eq.symm
  obtain ⟨b,hb,sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds near)
  obtain ⟨a,ha,hab⟩ := exists_between hb
  refine ⟨splice (f u) g (h ∘ A) a b,splice_left _ (hu.trans_lt ha),?_⟩
  intro t ht
  rcases lt_or_ge t u with l|l
  · exact (ag t ⟨ht.1,l.le⟩).congr (splice_left _ (l.trans ha))
  rcases le_or_gt t b with r|r
  · exact sub ⟨l,r⟩ a b hab
  exact (al t (ah t ⟨l,ht.2⟩)).congr (splice_right _ hab.le r)

/-- Propagate a choice at zero by finitely many seams. Each seam can be
placed just to the right of the subdivision point, including at zero. -/
theorem along_induction {f : ℝ → M} {g₀ : TubePoint k → M} (start : Along f g₀ 0)
    (cover : ∀ t ∈ Icc (0:ℝ) 1, ∃ g : TubePoint k → M, Along f g t)
    (seam : ∀ (u v : ℝ), 0 ≤ u → u < v → v ≤ 1 →
      ∀ g h : TubePoint k → M, (∀ t ∈ Icc 0 u, Along f g t) →
        (∀ t ∈ Icc u v, Along f h t) →
        ∃ G : TubePoint k → M, G =ᶠ[𝓝 (0,0)] g ∧ ∀ t ∈ Icc 0 v, Along f G t) :
    ∃ G : TubePoint k → M, G =ᶠ[𝓝 (0,0)] g₀ ∧ ∀ t ∈ Icc 0 1, Along f G t := by
  let c := fun g : TubePoint k → M => {t : Icc (0:ℝ) 1 | Along f g t.val}
  have op (g) : IsOpen (c g) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact continuous_subtype_val.continuousAt.eventually (Along.eventually ht)
  have full : univ ⊆ ⋃ g, c g := by
    intro t _
    exact mem_iUnion.mpr (cover t t.property)
  obtain ⟨t,first,mono,⟨m,last⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    zero_le_one op full
  have go (i : ℕ) : ∃ G : TubePoint k → M, G =ᶠ[𝓝 (0,0)] g₀ ∧
      ∀ s ∈ Icc 0 (t i).val, Along f G s := by
    induction i with
    | zero =>
      rw [first]
      exact ⟨g₀,Filter.EventuallyEq.rfl,by simpa using start⟩
    | succ i ih =>
      obtain ⟨g,hg,ag⟩ := ih
      rcases (show (t i).val ≤ (t (i+1)).val from mono (Nat.le_succ i)).eq_or_lt with he|lt
      · rw [← he]; exact ⟨g,hg,ag⟩
      obtain ⟨h,ah⟩ := sub i
      obtain ⟨G,e,a⟩ := seam _ _ (t i).property.1 lt (t (i+1)).property.2 g h ag (by
        intro s hs
        let z : Icc (0:ℝ) 1 := ⟨s,(t i).property.1.trans hs.1,hs.2.trans (t (i+1)).property.2⟩
        exact @ah z hs)
      exact ⟨G,e.trans hg,a⟩
  simpa only [last m le_rfl] using go m

theorem finish_piece {f : ℝ → M} {g h : TubePoint k → M}
    (hi : f 1 ∈ M.model.interior M)
    (ag : ∀ t ∈ Icc 0 1, Along f g t) (ah : Along f h 1)
    (eq : jet g 1 = jet h 1) :
    ∃ G : TubePoint k → M, G =ᶠ[𝓝 (0,0)] g ∧ G =ᶠ[𝓝 (1,0)] h ∧
      ∀ t ∈ Icc 0 1, Along f G t := by
  have near := splice_near (ag 1 ⟨zero_le_one,le_rfl⟩) ah hi eq
  obtain ⟨c,hc,sub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds near)
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt zero_lt_one hc)
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  refine ⟨splice (f 1) g h a b,splice_left _ (lt_of_le_of_lt (le_max_left _ _) ha),
    splice_right _ hab.le hb,?_⟩
  intro t ht
  rcases lt_or_ge t a with l|l
  · exact (ag t ht).congr (splice_left _ l)
  exact sub ⟨(le_max_right _ _).trans (ha.le.trans l),ht.2⟩ a b hab

/-- The residual automorphism fixes the axis, and only occurs at the right end. -/
theorem extend_up_to_frame {f : ℝ → M} {g h : TubePoint k → M}
    (hd : Module.finrank ℝ (TubePoint k) = Module.finrank ℝ (E M.dim))
    (hi : range f ⊆ M.model.interior M)
    (reg : ∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ f t ∧
      mfderiv 𝓘(ℝ,ℝ) M.model f t (1 : ℝ) ≠ 0)
    (ag : Along f g 0) (ah : Along f h 1) :
    ∃ (A : TubePoint k ≃L[ℝ] TubePoint k) (G : TubePoint k → M),
      (∀ s : ℝ, A (s,0) = (s,0)) ∧ G =ᶠ[𝓝 (0,0)] g ∧ G =ᶠ[𝓝 (1,0)] h ∘ A ∧
      ∀ t ∈ Icc 0 1, Along f G t := by
  have cover (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ H : TubePoint k → M, Along f H t := by
    have r := eventually_nhdsSet_iff_forall.mp reg t ht
    exact local_extension (k:=k) (by simpa only [TubePoint,Module.finrank_prod,
      Module.finrank_self] using hd) (hi (mem_range_self t))
      (r.mono fun _ h => h.1) r.self_of_nhds.2
  obtain ⟨H,le,along⟩ := along_induction ag cover fun u _ hu hv _ =>
    append_piece hu hv hd (hi (mem_range_self u))
  obtain ⟨A,fix,eq,al⟩ := (along 1 ⟨zero_le_one,le_rfl⟩).align ah hd
  obtain ⟨G,el,er,al'⟩ := finish_piece (hi (mem_range_self 1)) along (al 1 ah) eq.symm
  exact ⟨A,G,fix,el.trans le,er,al'⟩

section Twist
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def twist (B : ℝ → (ℝ × V) →L[ℝ] (ℝ × V)) (z : ℝ × V) := (z.1,(0:V)) + B z.1 (0,z.2)

theorem twist_smooth {B : ℝ → (ℝ × V) →L[ℝ] (ℝ × V)} (sm : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (twist B) := by unfold twist; fun_prop

theorem twist_axis (B : ℝ → (ℝ × V) →L[ℝ] (ℝ × V)) (s : ℝ) : twist B (s,0) = (s,0) := by
  change (s,(0:V)) + B s 0 = _
  simp

theorem twist_deriv {B : ℝ → (ℝ × V) →L[ℝ] (ℝ × V)} (sm : ContDiff ℝ ∞ B)
    (fix : ∀ s t : ℝ, B s (t,0) = (t,0)) (s : ℝ) :
    fderiv ℝ (twist B) (s,0) = B s := by
  let P : (ℝ × V) →L[ℝ] (ℝ × V) := (ContinuousLinearMap.fst ℝ ℝ V).prod 0
  let Q : (ℝ × V) →L[ℝ] (ℝ × V) := (0 : (ℝ × V) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have d := (P.hasFDerivAt (x:=(s,0))).add
    (((sm.differentiable (by simp) s).hasFDerivAt.comp (s,(0:V)) hasFDerivAt_fst).clm_apply
      Q.hasFDerivAt)
  rw [show fderiv ℝ (twist B) (s,0) = _ from d.fderiv,show Q (s,0) = 0 from rfl,map_zero,add_zero]
  apply ContinuousLinearMap.ext
  intro z
  change (z.1,(0:V)) + B s (0,z.2) = B s z
  rw [← fix s z.1,← map_add]
  simp

end Twist

def Correctable (A : TubePoint k ≃L[ℝ] TubePoint k) : Prop :=
  ∃ B : ℝ → TubePoint k →L[ℝ] TubePoint k, ContDiff ℝ ∞ B ∧
    (∀ s t : ℝ, B s (t,0) = (t,0)) ∧ (∀ s, Function.Injective (B s)) ∧
    (∀ᶠ s in 𝓝 (0:ℝ), B s = ContinuousLinearMap.id ℝ _) ∧
    (∀ᶠ s in 𝓝 (1:ℝ), B s = A.symm.toContinuousLinearMap)

theorem correct_frame {f : ℝ → M} {g h G : TubePoint k → M}
    {A : TubePoint k ≃L[ℝ] TubePoint k} (can : Correctable A)
    (l : G =ᶠ[𝓝 (0,0)] g) (r : G =ᶠ[𝓝 (1,0)] h ∘ A)
    (ag : ∀ t ∈ Icc 0 1, Along f G t) :
    ∃ F : TubePoint k → M, F =ᶠ[𝓝 (0,0)] g ∧ F =ᶠ[𝓝 (1,0)] h ∧
      ∀ t ∈ Icc 0 1, Along f F t := by
  obtain ⟨B,sm,fix,inj,lo,hi⟩ := can
  have st := twist_smooth sm
  have ct (s : ℝ) : Tendsto (twist B) (𝓝 (s,0)) (𝓝 (s,0)) := by
    simpa only [twist_axis] using st.continuous.tendsto (s,0)
  have e (z : TubePoint k) : twist B z = B z.1 z := by
    unfold twist
    rw [← fix z.1 z.1,← map_add]
    simp
  refine ⟨G ∘ twist B,?_,?_,?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually lo,l] with z hz he
    rw [Function.comp_apply,e,hz]; exact he
  · filter_upwards [continuous_fst.continuousAt.eventually hi,(ct 1).eventually r] with z hz he
    change G (twist B z) = _
    rw [he,Function.comp_apply,e,hz]
    exact congrArg h (A.apply_symm_apply z)
  intro s hs
  have a := ag s hs
  refine ⟨?_,?_,?_⟩
  · filter_upwards [a.1] with u hu
    rw [Function.comp_apply,twist_axis]; exact hu
  · filter_upwards [(ct s).eventually a.2.1] with z hz using hz.comp z (st.contMDiff z)
  · have md : ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ G (twist B (s,0)) := by
      rw [twist_axis]; exact a.2.1.self_of_nhds
    have d := mfderiv_comp (s,0) (md.mdifferentiableAt (by simp))
      ((st.contMDiff _).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,twist_deriv sm fix] at d
    rw [d]
    have ig : Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model G (twist B (s,0))) := by
      rw [twist_axis]; exact a.2.2
    exact ig.comp (inj s)

/-- The part of the construction that takes place entirely downstairs. -/
def ExtendArc (L : EndChart l x 0 1 J) {y : P} (T : EndChart r y 1 (-1) J) : Prop :=
  ∀ f : ℝ → R.M, range f ⊆ R.M.model.interior R.M →
    (∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ f t ∧
      mfderiv 𝓘(ℝ,ℝ) R.M.model f t (1 : ℝ) ≠ 0) →
    f =ᶠ[𝓝 0] (fun t => L.g (t,0)) → f =ᶠ[𝓝 1] (fun t => T.g (t,0)) →
    ∃ g : TubePoint P.dim → R.M,
      (∀ᶠ z in 𝓝ˢ (line P.dim), ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Function.Injective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (t,0))) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), g (t,0) = f t) ∧
      g =ᶠ[𝓝 (0,0)] L.g ∧ g =ᶠ[𝓝 (1,0)] T.g

/-- The outstanding change of frame involves only a regular map of a
neighborhood of the interval and the original two chart germs. -/
def FrameCondition (L : EndChart l x 0 1 J) {y : P} (T : EndChart r y 1 (-1) J) : Prop :=
  ∀ (f : ℝ → R.M) (G : TubePoint P.dim → R.M) (A : TubePoint P.dim ≃L[ℝ] TubePoint P.dim),
    (∀ s : ℝ, A (s,0) = (s,0)) → G =ᶠ[𝓝 (0,0)] L.g → G =ᶠ[𝓝 (1,0)] T.g ∘ A →
    (∀ t ∈ Icc 0 1, Along f G t) → Correctable A

theorem extend_of_frame {y : P} {L : EndChart l x 0 1 J} {T : EndChart r y 1 (-1) J}
    (hc : FrameCondition L T) : ExtendArc L T := by
  intro f hi reg el er
  have hd : Module.finrank ℝ (TubePoint P.dim) = Module.finrank ℝ (E R.M.dim) := by
    have ji := J.finrank_eq
    simp [Module.finrank_prod,E,TubePoint] at ji ⊢
    omega
  obtain ⟨A,G,fix,left,right,ag⟩ := extend_up_to_frame hd hi reg
    (show Along f L.g 0 from ⟨el.symm,L.sm,L.reg.1⟩)
    (show Along f T.g 1 from ⟨er.symm,T.sm,T.reg.1⟩)
  obtain ⟨F,le,ri,af⟩ := correct_frame (hc f G A fix left right ag) left right ag
  refine ⟨F,?_,fun t ht => (af t ht).2.2,?_,le,ri⟩
  · rw [eventually_nhdsSet_iff_forall]
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change w = 0 at hw
    subst w
    exact (af t ht).2.1
  · rw [eventually_nhdsSet_iff_forall]
    exact fun t ht => (af t ht).1

theorem tube_of_extension [ConnectedSpace R.M] [Finite ι]
    (hc : Clear l r o c) (hi : c < 1)
    (extend : ∀ {x y : P}, S.radial x 0 = 1 → S.radial y 0 = -1 →
      ∀ {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)}
        (L : EndChart l x 0 1 J) (T : EndChart r y 1 (-1) J), ExtendArc L T) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (Tube l r o ε) := by
  obtain ⟨x,hx,_⟩ := pole S 1 (by norm_num)
  obtain ⟨y,hy,_⟩ := pole S (-1) (by norm_num)
  let J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1) := LinearEquiv.ofFinrankEq _ _ (by
    have := S.pos
    simp [Module.finrank_prod,E]; omega)
  obtain ⟨L⟩ := endpoint l 0 (by norm_num : (1:ℝ)^2 = 1) hx J
  obtain ⟨T⟩ := endpoint r 1 (by norm_num : (-1:ℝ)^2 = 1) hy J
  obtain ⟨γ,ct,ins,start,finish,inj,reg,avoid,left,right⟩ :=
    pole_arc hc hi hx hy _ _ L.germ T.germ
  obtain ⟨g,sm,rg,eq,gl,gr⟩ := extend hx hy L T (down ∘ γ)
    (by rintro _ ⟨t,rfl⟩; exact ins (mem_range_self t)) reg left right
  obtain ⟨ε,pos,B,_⟩ := tube_from_base hc hi hx hy L T ct ins start finish inj avoid sm rg eq gl gr
  exact ⟨ε,pos,⟨B⟩⟩

section Orientation
def tangentIn (k : ℕ) : E k →L[ℝ] TubePoint k :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)

def normalIn (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) : E k →L[ℝ] TubePoint k :=
  let f := J.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.fst ℝ _ _).comp f).prod
    ((0 : E k →L[ℝ] E k).prod ((ContinuousLinearMap.snd ℝ _ _).comp f))

def reflectIn (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) (n : ℝ) : E k →L[ℝ] E k :=
  (J.symm.toLinearMap.comp ((LinearMap.prodMap (LinearMap.mulLeft ℝ n)
    LinearMap.id).comp J.toLinearMap)).toContinuousLinearMap

theorem reflectIn_det (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) (n : ℝ) :
    (LinearMap.toMatrix' (reflectIn J n).toLinearMap).det = n := by
  rw [LinearMap.det_toMatrix']
  let D := LinearMap.prodMap (LinearMap.mulLeft ℝ n) (LinearMap.id (R:=ℝ) (M:=E (k-1)))
  exact (LinearMap.det_conj D J.symm).trans (by simp [D,LinearMap.det_prodMap])

theorem reflectIn_apply (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) (n : ℝ) (v : E k) :
    normalIn J (reflectIn J n v) = firstColumn n (J v) := by
  change ((J (J.symm (n*(J v).1,(J v).2))).1,(0:E k),(J (J.symm (n*(J v).1,(J v).2))).2) = _
  rw [J.apply_symm_apply]; rfl

def tailD (S : FramedSumSpec.Sphere P) (x : P) : E P.dim →L[ℝ] E P.dim :=
  (tail P.dim).comp (mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial x)

theorem pole_sign (hx : S.radial x 0 = n) (hn : n^2 = 1) :
    chartSign S.u x = sign (n * (LinearMap.toMatrix' (tailD S x).toLinearMap).det) := by
  have tz := tail_zero (S:=S) (x:=x) (hx ▸ hn : S.radial x 0 ^ 2 = 1)
  let B := Pi.basisFun ℝ (Fin P.dim)
  let D : Matrix (Fin (P.dim+1)) (Fin (P.dim+1)) ℝ :=
    Matrix.of fun i j => (Fin.cons (α := fun _ : Fin (P.dim+1) => E (P.dim+1))
      (S.radial x) (fun l => NormalSpec.derivative P S.radial x (B l)) j) i
  have e : D.det = n * (LinearMap.toMatrix' (tailD S x).toLinearMap).det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    have z (i : Fin P.dim) : D i.succ 0 = 0 := by
      simpa only [D,Matrix.of_apply,Fin.cons_zero,tail_apply,Pi.zero_apply] using congrFun tz i
    have m : D.submatrix (Fin.succAbove 0) Fin.succ = LinearMap.toMatrix' (tailD S x).toLinearMap := by
      ext i j
      simp only [Matrix.submatrix_apply,Fin.succAbove_zero,D,Matrix.of_apply,Fin.cons_succ,
        LinearMap.toMatrix'_apply,B,Pi.basisFun_apply]
      rfl
    rw [m]
    simp only [z,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
    rw [show D 0 0 = n from hx]
  unfold chartSign
  rw [S.positive]
  change (if 0 < NormalSpec.polarity D.det then (1:ℤ) else -1) = _
  rw [e]
  unfold NormalSpec.polarity sign
  split <;> norm_num

theorem chart_tangent (L : EndChart a x s n J) :
    derivative a.lift x = ((jet L.g s).comp (tangentIn P.dim)).comp (tailD S x) := by
  let q := fun y => atEnd s (S.radial y)
  have sq : ContMDiff P.model 𝓘(ℝ,TubePoint P.dim) ∞ q :=
    (show ContDiff ℝ ∞ (atEnd (k:=P.dim) s) by unfold atEnd; fun_prop).contMDiff.comp S.smooth
  have eq : baseMap a.lift =ᶠ[𝓝 x] L.g ∘ q := L.disk.mono fun _ h => h.1.symm
  have ep : q x = (s,0) := L.pole
  have de := mfderiv_comp x (f:=q) (g:=L.g) (by rw [ep]; exact L.sm.self_of_nhds.mdifferentiableAt (by simp))
    ((sq x).mdifferentiableAt (by simp))
  let U := (tangentIn P.dim).comp (tail P.dim)
  have da : HasFDerivAt (atEnd (k:=P.dim) s) U (S.radial x) := by
    have ev : atEnd (k:=P.dim) s = fun z => U z + ((s,0) : TubePoint P.dim) := by
      funext z
      change (s,tail P.dim z,0) = ((0,tail P.dim z,0) : TubePoint P.dim) + (s,0)
      simp
    rw [ev]; exact U.hasFDerivAt.add_const _
  have dq := mfderiv_comp x (f:=S.radial) (g:=atEnd (k:=P.dim) s)
    (da.differentiableAt.mdifferentiableAt) ((S.smooth x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,da.fderiv] at dq
  have et : derivative a.lift x = (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model L.g (q x) :
      TubePoint P.dim →L[ℝ] E R.M.dim).comp
      (mfderiv P.model 𝓘(ℝ,TubePoint P.dim) q x : E P.dim →L[ℝ] TubePoint P.dim) :=
    eq.mfderiv_eq.trans de
  rw [et,ep]
  exact congrArg (fun d : E P.dim →L[ℝ] TubePoint P.dim => (jet L.g s).comp d) dq

open IntersectionFundamental (mat mat_comp coord coord_unit triv chartSign_eq frameSign
  frameSign_stable sign_mul sign_stable)

theorem block_nonzero (d : k+k=M.dim) (A B : E k →L[ℝ] E M.dim)
    (sur : ∀ y, ∃ u v, A u + B v = y) : (block d A B).det ≠ 0 := by
  let D := block d A B
  have hD : Function.Surjective D.mulVecLin := by
    intro y
    obtain ⟨u,v,rfl⟩ := sur y
    change A u + B v ∈ LinearMap.range D.mulVecLin
    have exp (w : E k) : ∑ i, w i • (Pi.single i 1 : E k) = w := by
      simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin k)).sum_repr w
    apply Submodule.add_mem
    · rw [← exp u,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr d (Fin.castAdd k i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp [Matrix.col,D,block,finCongr]
    · rw [← exp v,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr d (Fin.natAdd k i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp only [Matrix.col,Matrix.transpose_apply,D,block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
  exact ((Matrix.isUnit_iff_isUnit_det D).mp (Matrix.mulVec_surjective_iff_isUnit.mp hD)).ne_zero

def orderedDet (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (D : TubePoint k →L[ℝ] E M.dim) :=
  (block d (D.comp (tangentIn k)) (D.comp (normalIn J))).det

theorem ordered_ne (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (D : TubePoint k →L[ℝ] E M.dim) (inj : Function.Injective D) :
    orderedDet d J D ≠ 0 := by
  have dim : Module.finrank ℝ (TubePoint k) = Module.finrank ℝ (E M.dim) := by
    have ji := J.finrank_eq
    simp [Module.finrank_prod,E,TubePoint] at ji ⊢
    omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=D.toLinearMap) dim).mp inj
  apply block_nonzero
  intro y
  obtain ⟨⟨s,u,v⟩,e⟩ := sur y
  refine ⟨u,J.symm (s,v),?_⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add]
  have hn : normalIn J (J.symm (s,v)) = (s,0,v) := by
    change ((J (J.symm (s,v))).1,(0:E k),(J (J.symm (s,v))).2) = _
    rw [J.apply_symm_apply]
  rw [hn,show tangentIn k u = (0,u,0) from rfl]
  simpa using e

def normalMap (a : Sheet S R b h) (x : P) : E P.dim →L[ℝ] E R.M.dim :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    ∑ j, (a.N j x i) • LinearMap.proj j)

theorem normalMap_apply (a : Sheet S R b h) (x : P) (v : E P.dim) :
    normalMap a x v = ∑ i, v i • a.N i x := by
  ext i
  simp [normalMap,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem chart_normal (L : EndChart a x s n J) :
    normalMap a x = ((jet L.g s).comp (normalIn J)).comp (reflectIn J n) := by
  apply ContinuousLinearMap.ext
  intro v
  have eq (i : Fin P.dim) :
      ((jet L.g s).comp (normalIn J)).comp (reflectIn J n) (Pi.single i 1) = a.N i x := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,reflectIn_apply]
    unfold jet
    rw [← L.pole]
    exact L.disk.self_of_nhds.2 i
  have e : ∑ i, v i • (Pi.single i 1 : E P.dim) = v := by
    simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin P.dim)).sum_repr v
  rw [normalMap_apply]
  conv => rhs; rw [← e,map_sum]
  simp only [map_smul,eq]

theorem mat_id (k : ℕ) : (mat (ContinuousLinearMap.id ℝ (E k))).det = 1 := by
  change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E k))).det = 1
  rw [LinearMap.toMatrix'_id,Matrix.det_one]

theorem sign_sq (r : ℝ) : sign r * sign r = 1 := by unfold sign; split <;> norm_num
theorem chart_sq (o : GEO12.Orientation M) (z : M) :
    chartSign o z * chartSign o z = 1 := by unfold chartSign; split <;> norm_num

theorem moving_jet {G : TubePoint k → M} {t : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ G (t,0)) :
    ContinuousAt (fun u => (coord (G (t,0)) (G (u,0))).comp (jet G u)) t := by
  let F := inTangentCoordinates 𝓘(ℝ,TubePoint k) M.model id G
    (mfderiv 𝓘(ℝ,TubePoint k) M.model G) (t,0)
  have c : ContinuousAt F (t,0) := (hg.mfderiv_const (m:=0) (by simp)).continuousAt
  have cf : ContinuousAt (fun u => F (u,0)) t := c.comp (f:=fun u => (u,0)) (by fun_prop)
  have eq (u : ℝ) : F (u,0) = (coord (G (t,0)) (G (u,0))).comp (jet G u) := by
    unfold F inTangentCoordinates ContinuousLinearMap.inCoordinates
    rw [TangentBundle.symmL_model_space]
    rfl
  simp_rw [eq] at cf
  exact cf

def parity (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) (o : GEO12.Orientation M)
    (G : TubePoint k → M) (t : ℝ) :=
  chartSign o (G (t,0)) * sign (orderedDet d J (jet G t))

/-- The radial sign in the sphere orientation cancels the sign of the axial normal. -/
theorem end_parity (L : EndChart a x s n J) (hx : S.radial x 0 = n) (hn : n^2 = 1) :
    parity h J R.o L.g s = 1 := by
  have dn := ordered_ne h J (jet L.g s) L.reg.1
  have bn : (block h (derivative a.lift x) (normalMap a x)).det ≠ 0 := by
    apply block_nonzero
    intro y
    obtain ⟨⟨u,v⟩,e⟩ := (a.framed.2 x).2 y
    exact ⟨u,v,by rw [normalMap_apply]; exact e⟩
  have e := Intersections.block_change h (derivative a.lift x)
    ((jet L.g s).comp (tangentIn P.dim)) (normalMap a x) ((jet L.g s).comp (normalIn J))
    (tailD S x) (reflectIn J n) (ContinuousLinearMap.id ℝ _)
    (chart_tangent L) (chart_normal L)
  rw [mat_id,one_mul,show (mat (reflectIn J n)).det = n from reflectIn_det J n,mul_comm _ n] at e
  change (block h (derivative a.lift x) (normalMap a x)).det =
    orderedDet h J (jet L.g s) * (n * (mat (tailD S x)).det) at e
  have nz := bn
  rw [e] at nz
  have ori : chartSign S.u x * chartSign R.o (baseMap a.lift x) *
    sign (block h (derivative a.lift x) (normalMap a x)).det = 1 := a.oriented x
  rw [e,sign_mul dn (right_ne_zero_of_mul nz),← pole_sign hx hn] at ori
  have axis : L.g (s,0) = baseMap a.lift x := by rw [← L.pole]; exact L.disk.self_of_nhds.1
  unfold parity
  rw [axis]
  calc
    _ = chartSign S.u x * chartSign S.u x *
        (chartSign R.o (baseMap a.lift x) * sign (orderedDet h J (jet L.g s))) := by
      rw [chart_sq,one_mul]
    _ = 1 := by convert ori using 1; ring

theorem ordered_comp (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (D : TubePoint k →L[ℝ] E M.dim) (T : E M.dim →L[ℝ] E M.dim) :
    orderedDet d J (T.comp D) = (mat T).det * orderedDet d J D := by
  have e := Intersections.block_change d (D.comp (tangentIn k))
    ((T.comp D).comp (tangentIn k)) (D.comp (normalIn J)) ((T.comp D).comp (normalIn J))
    (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) T rfl rfl
  rw [mat_id,one_mul,mul_one] at e
  exact e.symm

theorem parity_constant {G : TubePoint k → M} {f : ℝ → M}
    (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) (o : GEO12.Orientation M)
    (ag : ∀ t ∈ Icc 0 1, Along f G t) : parity d J o G 0 = parity d J o G 1 := by
  let p := fun t : unitInterval => parity d J o G t.val
  have lc : IsLocallyConstant p := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have sm := (ag t t.property).2.1.self_of_nhds
    let m := G (t.val,0)
    let D := fun u : ℝ => (coord m (G (u,0))).comp (jet G u)
    have cd : ContinuousAt D t.val := moving_jet sm
    have co : ContinuousAt (fun u => orderedDet d J (D u)) t.val :=
      (Intersections.block_cont d).continuousAt.comp
        (f:=fun u => ((D u).comp (tangentIn k),(D u).comp (normalIn J))) (by fun_prop)
    have eq (u : unitInterval) (hu : G (u.val,0) ∈ (triv m).baseSet) :
        orderedDet d J (D u) ≠ 0 ∧ p u =
        frameSign o m (G (u.val,0)) * sign (orderedDet d J (D u)) := by
      have nd := ordered_ne d J (jet G u) (ag u u.property).2.2
      have nc := coord_unit hu
      unfold D p parity
      rw [ordered_comp,sign_mul nc nd,chartSign_eq o hu]
      exact ⟨mul_ne_zero nc nd,by ring⟩
    have e0 := eq t (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have cg : ContinuousAt (fun u : ℝ => G (u,0)) t.val :=
      sm.continuousAt.comp (f:=fun u => (u,0)) (by fun_prop)
    have ev := (sign_stable co e0.1).and (cg.eventually (frameSign_stable o m))
    filter_upwards [continuous_subtype_val.continuousAt.eventually ev] with u hu
    exact (eq u hu.2.1).2.trans ((congrArg₂ (· * ·) hu.2.2 hu.1.2).trans e0.2.symm)
  exact lc.apply_eq_of_preconnectedSpace 0 1

theorem ordered_precomp (d : k+k=M.dim) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (D : TubePoint k →L[ℝ] E M.dim) (inj : Function.Injective D)
    (A : TubePoint k →L[ℝ] TubePoint k) :
    orderedDet d J (D.comp A) = A.toLinearMap.det * orderedDet d J D := by
  have dim : Module.finrank ℝ (TubePoint k) = Module.finrank ℝ (E M.dim) := by
    have ji := J.finrank_eq
    simp [Module.finrank_prod,E,TubePoint] at ji ⊢
    omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=D.toLinearMap) dim).mp inj
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩
  let C := (e.toLinearMap.comp (A.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap
  have ec : D.comp A = C.comp D := by
    apply ContinuousLinearMap.ext
    intro z
    change e (A z) = e (A (e.symm (e z)))
    rw [e.symm_apply_apply]
  have dc : (mat C).det = A.toLinearMap.det :=
    (LinearMap.det_toMatrix' C.toLinearMap).trans (LinearMap.det_conj A.toLinearMap e)
  rw [ec,ordered_comp,dc]

/-- Compare the two signed endpoint charts using the constant orientation of the tube along its axis. -/
theorem relative_det {y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    (L : EndChart l x 0 1 J) (T : EndChart r y 1 (-1) J)
    (f : ℝ → R.M) (G : TubePoint P.dim → R.M) (A : TubePoint P.dim ≃L[ℝ] TubePoint P.dim)
    (fix : ∀ s : ℝ, A (s,0) = (s,0)) (left : G =ᶠ[𝓝 (0,0)] L.g)
    (right : G =ᶠ[𝓝 (1,0)] T.g ∘ A)
    (ag : ∀ t ∈ Icc 0 1, Along f G t) :
    0 < A.symm.toContinuousLinearMap.toLinearMap.det := by
  have e0 : jet G 0 = jet L.g 0 := left.mfderiv_eq
  have p : parity h J R.o G 1 = 1 := by
    rw [← parity_constant h J R.o ag]
    unfold parity
    rw [e0,left.self_of_nhds]
    exact end_parity L hx (by norm_num)
  have md : ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ T.g (A (1,0)) := by
    rw [fix]; exact T.sm.self_of_nhds
  have de := mfderiv_comp (1,0) (md.mdifferentiableAt (by simp))
    ((A.toContinuousLinearMap.contDiff.contMDiff (n:=∞) _).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,show fderiv ℝ A (1,0) = A.toContinuousLinearMap from
    A.toContinuousLinearMap.hasFDerivAt.fderiv] at de
  have e1 : jet G 1 = (jet T.g 1).comp A.toContinuousLinearMap := by
    refine right.mfderiv_eq.trans (de.trans ?_)
    change (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model T.g (A (1,0)) :
      TubePoint P.dim →L[ℝ] E R.M.dim).comp A.toContinuousLinearMap = _
    rw [fix]; rfl
  have eT : jet T.g 1 = (jet G 1).comp A.symm.toContinuousLinearMap := by
    rw [e1]
    apply ContinuousLinearMap.ext
    intro z
    exact congrArg (jet T.g 1) (A.apply_symm_apply z).symm
  have val : T.g (1,0) = G (1,0) := by rw [right.self_of_nhds,Function.comp_apply,fix]
  have ig : Function.Injective (jet G 1) := (ag 1 ⟨zero_le_one,le_rfl⟩).2.2
  have detEq := (congrArg (orderedDet h J) eT).trans (ordered_precomp h J _ ig _)
  have ne := ordered_ne h J _ T.reg.1
  change orderedDet h J (jet T.g 1) ≠ 0 at ne
  rw [detEq] at ne
  have pr := end_parity T hy (by norm_num)
  unfold parity at p pr
  rw [val,detEq,sign_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
    mul_left_comm,p,mul_one] at pr
  unfold sign at pr
  split at pr
  · assumption
  · norm_num at pr

end Orientation

theorem frame_condition {y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    (L : EndChart l x 0 1 J) (T : EndChart r y 1 (-1) J) : FrameCondition L T := by
  intro f G A fix left right ag
  have d := relative_det hx hy L T f G A fix left right ag
  have dim : 1 < Module.finrank ℝ (E P.dim × E (P.dim-1)) := by
    have := S.pos
    simp [Module.finrank_prod,E]
    omega
  exact FramePath.fixed_path dim A.symm.toContinuousLinearMap
    (fun t => A.symm_apply_eq.mpr (fix t).symm) d

/-- A regular lifted tube with the specified normal columns and no intersections away from the attaching disks. -/
theorem existsTube :
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim)
    (l r : Sheet S R b h) {ι : Type} [Finite ι] (o : ι → Sheet S R b h),
    let p := family l r o
    (∀ i k j x y z, baseMap (p i).lift x = baseMap (p k).lift y →
      baseMap (p i).lift x = baseMap (p j).lift z →
      (i,x) = (k,y) ∨ (i,x) = (j,z) ∨ (k,y) = (j,z)) →
    (Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) →
    ∀ c : ℝ, 0 < c → c < 1 →
    Clear l r o c → ∃ ε : ℝ, 0 < ε ∧ Nonempty (Tube l r o ε) := by
  intro X A m R inst b P S h l r ι fin o
  dsimp only
  intro _ _ c _ hi hc
  apply tube_of_extension hc hi
  intro x y hx hy J L T
  exact extend_of_frame (frame_condition hx hy L T)

end Meridian
end IndexGeometry.TOP08.FramedBinary

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Analysis.Complex.OpenMapping
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CountableRatios
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RankPieces
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_PARAM
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Prod

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RankPieces
/-!
AN-05, polyhedral reduction. We use simultaneous interpolation instead of
successive perturbations. On a d-dimensional piece, take k+1 sample points
with distinct first coordinates and a common level w. These determine all k
perturbations of degree at most k by interpolation. The map recording their
parameters and the k+1 first coordinates has source dimension (k+1)d + k
and target dimension (k+1)k + k+1. For d ≤ k its image is null. Slicing
this one null set excludes interior in every level image simultaneously.
Applying rank pieces again to each analytic level and using the open mapping
theorem converts empty interior to countability.

The dimension comparison for an embedded disk uses a minimal prime of the
ambient germ lying below the kernel of restriction to the disk. Its finite
projection bounds the disk dimension from above. Regular points of this
component off all others witness that bound in NearbyRegularDimensions.
-/

noncomputable section
open Set MeasureTheory Module Filter Topology
namespace FourVolumes.AN05.Ratios
variable {k m : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

abbrev Params (k : ℕ) := Fin k → Cn (k+1)
def nodes (k : ℕ) : Cn (k+1) := fun i => i.val
lemma nodes_inj : Function.Injective (nodes k) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℂ) h)

def perturb (c : Params k) (i : Fin k) :=
  Lagrange.interpolate Finset.univ (nodes k) (c i)

lemma eval_interp (v r : Cn m) (z : ℂ) :
    (Lagrange.interpolate Finset.univ v r).eval z =
      ∑ i, r i * ∏ j ∈ Finset.univ.erase i, (v i - v j)⁻¹ * (z - v j) := by
  simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]

lemma small {K : Set ℂ} (hc : IsCompact K) {η : ℝ} (he : 0 < η) :
    ∃ U : Set (Params k), IsOpen U ∧ U.Nonempty ∧
      ∀ c ∈ U, ∀ i, ∀ t ∈ K, ‖(perturb c i).eval t‖ < η := by
  let N := {p : Params k × ℂ | ∀ i, ‖(perturb p.1 i).eval p.2‖ < η}
  have ho : IsOpen N := by
    unfold N
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    simp only [perturb, eval_interp]
    apply isOpen_lt _ continuous_const
    fun_prop
  have hs : ({0} : Set (Params k)) ×ˢ K ⊆ N := by
    rintro ⟨c,t⟩ ⟨h,_⟩
    change c = 0 at h
    subst c
    intro i
    simpa [perturb] using he
  obtain ⟨U,V,o,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  exact ⟨U,o,⟨0,hu rfl⟩,fun c u i t v => h (show (c,t) ∈ U ×ˢ V from ⟨u,hv v⟩) i⟩

abbrev DataPoint (k : ℕ) := ℂ × Cn k
/-- Recover the fixed-node values of each polynomial from moving samples. -/
def recover (p : Fin (k+1) → DataPoint k) (w : Cn k) : Params k :=
  fun i j => (Lagrange.interpolate Finset.univ (fun l => (p l).1)
    (fun l => w i - (p l).2 i)).eval (nodes k j)

lemma recover_eq (p : Fin (k+1) → DataPoint k) (w : Cn k) (c : Params k)
    (hi : Function.Injective (fun l => (p l).1))
    (h : ∀ l i, (p l).2 i + (perturb c i).eval (p l).1 = w i) :
    recover p w = c := by
  funext i j
  have eq : perturb c i = Lagrange.interpolate Finset.univ (fun l => (p l).1)
      (fun l => w i - (p l).2 i) :=
    Lagrange.eq_interpolate_of_eval_eq _ hi.injOn
      (Lagrange.degree_interpolate_lt _ nodes_inj.injOn)
      (fun l _ => eq_sub_of_add_eq' (h l i))
  unfold recover
  rw [← eq]
  exact Lagrange.eval_interpolate_at_node _ nodes_inj.injOn (Finset.mem_univ j)

abbrev Input (d k : ℕ) := (Fin (k+1) → Cn d) × Cn k
abbrev Output (k : ℕ) := Params k × Cn (k+1)

variable {d : ℕ}

def incidence (F : Cn d → DataPoint k) (x : Input d k) : Output k :=
  (recover (F ∘ x.1) x.2, fun l => (F (x.1 l)).1)

def good (V : Set (Cn d)) (F : Cn d → DataPoint k) : Set (Input d k) :=
  {x | (∀ l, x.1 l ∈ V) ∧ Function.Injective (fun l => (F (x.1 l)).1)}

lemma dprod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset (Fin m)} {f : Fin m → E → ℂ} {x : E}
    (h : ∀ j ∈ s, DifferentiableAt ℂ (f j) x) :
    DifferentiableAt ℂ (fun y => ∏ j ∈ s, f j y) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

lemma incidence_diff {V : Set (Cn d)} {F : Cn d → DataPoint k}
    (hf : ∀ z ∈ V, DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ (incidence F) (good V F) := by
  intro x hx
  have D (i : Fin (k+1)) : DifferentiableAt ℂ (fun y : Input d k => F (y.1 i)) x :=
    (hf _ (hx.1 i)).comp x (by fun_prop : DifferentiableAt ℂ (fun y : Input d k => y.1 i) x)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.prodMk
  · apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    simp only [recover, Function.comp_apply, eval_interp]
    apply DifferentiableAt.fun_sum
    intro l _
    apply DifferentiableAt.mul
    · exact (by fun_prop : DifferentiableAt ℂ (fun y : Input d k => y.2 i) x).sub
        (differentiableAt_pi.mp (D l).snd i)
    apply dprod
    intro r hr
    exact (((D l).fst.sub (D r).fst).inv (sub_ne_zero.mpr
      (hx.2.ne (Finset.mem_erase.mp hr).1.symm))).mul
        ((differentiableAt_const _).sub (D r).fst)
  · exact differentiableAt_pi.mpr fun i => (D i).fst

lemma incidence_null {V : Set (Cn d)} {F : Cn d → DataPoint k}
    (hd : d ≤ k) (hf : ∀ z ∈ V, DifferentiableAt ℂ F z) :
    (volume.prod volume) (incidence F '' good V F) = 0 := by
  have lt : (finrank ℝ (Input d k) : ℝ) < finrank ℝ (Output k) := by
    exact_mod_cast (show finrank ℝ (Input d k) < finrank ℝ (Output k) by
      simp only [Input,Output,Params,Cn,finrank_prod,finrank_pi_fintype,
        Complex.finrank_real_complex,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      nlinarith)
  apply Measure.absolutelyContinuous_isAddHaarMeasure ((volume : Measure (Params k)).prod (volume : Measure (Cn (k+1))))
    (Measure.hausdorffMeasure (finrank ℝ (Output k)))
  apply (incidence_diff hf).hausdorffMeasure_image_eq_zero (by positivity)
  rw [Real.hausdorffMeasure_of_finrank_lt lt]; rfl

def level (F : Cn d → DataPoint k) (c : Params k) (w : Cn k) (z : Cn d) : Prop :=
  ∀ i, (F z).2 i + (perturb c i).eval (F z).1 = w i

lemma empty_interior_ae {V : Set (Cn d)} {F : Cn d → DataPoint k}
    (hd : d ≤ k) (hf : ∀ z ∈ V, DifferentiableAt ℂ F z) :
    ∀ᵐ c : Params k, ∀ w : Cn k,
      interior ((fun z => (F z).1) '' {z | z ∈ V ∧ level F c w z}) = ∅ := by
  filter_upwards [Measure.measure_ae_null_of_prod_null (incidence_null hd hf)] with c hc
  intro w
  let S := (fun z => (F z).1) '' {z | z ∈ V ∧ level F c w z}
  by_contra hn
  have inf : (interior S).Infinite := fun h =>
    (isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.mpr hn)).ne' (h.measure_zero _)
  let T := {t : Cn (k+1) | (∀ i, t i ∈ interior S) ∧ Function.Injective t}
  have op : IsOpen T := by
    have e : T = {t : Cn (k+1) | ∀ i, t i ∈ interior S} ∩
        {t | ∀ i j : Fin (k+1), i ≠ j → t i ≠ t j} := by
      ext t
      exact and_congr_right fun _ => ⟨fun h i j => h.ne,fun h i j e => by_contra fun n => h i j n e⟩
    rw [e, Set.ofPred_forall, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => isOpen_interior.preimage (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun i => ?_)
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i = j
    · simp [h]
    · simp only [Ne, h, not_false_eq_true, true_implies]
      exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have ne : T.Nonempty := by
    let e := inf.natEmbedding _
    exact ⟨fun i => e i.val,fun i => (e i.val).property,fun _ _ h => Fin.ext (e.injective (Subtype.ext h))⟩
  apply (op.measure_pos volume ne).not_ge
  change volume (Prod.mk c ⁻¹' (incidence F '' good V F)) = 0 at hc
  rw [← hc]
  apply measure_mono
  intro t ht
  have H (i) : ∃ z, (z ∈ V ∧ level F c w z) ∧ (F z).1 = t i := (show t i ∈ S from interior_subset (ht.1 i))
  choose z hz he using H
  have hi : Function.Injective (fun l => (F (z l)).1) := (funext he).symm ▸ ht.2
  refine ⟨(z,w),⟨fun i => (hz i).1,hi⟩,Prod.ext ?_ (funext he)⟩
  exact recover_eq (F ∘ z) w c hi (fun i => (hz i).2)

open Metric
lemma locally_constant {U : Set (Cn d)} (o : IsOpen U) {f : Cn d → ℂ}
    (df : DifferentiableOn ℂ f U) (h : interior (f '' U) = ∅) (x : Cn d) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp o x hx
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  let L := fun z : ℂ => x + z • (y-x)
  let B := ball (0 : ℂ) 2
  have maps : MapsTo L B U := by
    intro z hz
    apply sub
    rw [mem_ball,dist_eq_norm] at hy ⊢
    rw [mem_ball,dist_zero_right] at hz
    simp only [L,add_sub_cancel_left,norm_smul]
    nlinarith [norm_nonneg (y-x)]
  have a := (df.comp (show DifferentiableOn ℂ L B by unfold L; fun_prop) maps).analyticOnNhd isOpen_ball
  have bz : (0 : ℂ) ∈ B := mem_ball_self (by norm_num)
  rcases a.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w,e⟩|e
  · have bo : (1 : ℂ) ∈ B := by simp [B]
    simpa [L] using (e 1 bo).trans (e 0 bz).symm
  · have s : (f ∘ L) '' B ⊆ f '' U := by
      rw [image_comp]
      exact image_mono maps.image_subset
    have z := interior_maximal s (e _ Subset.rfl isOpen_ball) (mem_image_of_mem _ bz)
    rw [h] at z
    exact z.elim

lemma countable_image {U : Set (Cn d)} (o : IsOpen U) {f : Cn d → ℂ}
    (df : DifferentiableOn ℂ f U) (h : interior (f '' U) = ∅) :
    (f '' U).Countable := by
  obtain ⟨T,_,ht,sub⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := fun x => {y | f y = f x})
    (fun x hx => mem_nhdsWithin_of_mem_nhds (locally_constant o df h x hx))
  apply (ht.image f).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (sub hx)
  exact ⟨i,hi,Eq.symm e⟩

def trivialTests (d : ℕ) : RankTests d :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩

lemma smooth_cover (r : Expected.rankPieces) {U Z : Set (Cn d)}
    (h : IsAnalyticSubset U Z) :
    ∃ C : Set (Set (Cn d)), C.Countable ∧ ⋃₀ C = Z ∧ ∀ P ∈ C, RankPiece (trivialTests d) P :=
  r _ h ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

lemma diff_map {U : Set (Cn d)} {f : Cn d → Cn m}
    (hf : HolomorphicMapOn f U) : DifferentiableOn ℂ f U :=
  differentiableOn_pi.mpr fun i => powerDifferentiable (hf.2 i)

lemma countable_analytic (r : Expected.rankPieces) {U Z : Set (Cn d)}
    (h : IsAnalyticSubset U Z) {f : Cn d → ℂ} (df : DifferentiableOn ℂ f U)
    (he : interior (f '' Z) = ∅) : (f '' Z).Countable := by
  obtain ⟨C,hc,ez,hp⟩ := smooth_cover r h
  rw [← ez, sUnion_eq_biUnion, image_iUnion₂]
  apply hc.biUnion
  intro P hP
  obtain ⟨_,m,V,g,_,_,hg,eg,_⟩ := hp P hP
  have sub : P ⊆ Z := ez ▸ subset_sUnion_of_mem hP
  have maps : MapsTo g V U := mapsTo_iff_image_subset.mpr (eg ▸ sub.trans h.2.1)
  rw [← eg,← image_comp]
  apply countable_image hg.1 (df.comp (diff_map hg) maps)
  rw [image_comp,eg]
  exact eq_empty_of_subset_empty (he ▸ interior_mono (image_mono sub))

lemma smooth_ae (r : Expected.rankPieces) {V : Set (Cn d)} {F : Cn d → DataPoint k}
    (hd : d ≤ k) (o : IsOpen V) (hf : ∀ z ∈ V, DifferentiableAt ℂ F z) :
    ∀ᵐ c : Params k, ∀ w : Cn k,
      ((fun z => (F z).1) '' {z | z ∈ V ∧ level F c w z}).Countable := by
  filter_upwards [empty_interior_ae hd hf] with c hc
  intro w
  refine countable_analytic r (U := V) ?_ (fun z hz => (hf z hz).fst.differentiableWithinAt) (hc w)
  refine ⟨o,fun _ h => h.1,fun z hz => ⟨V,o,hz,Subset.rfl,k,
    fun i y => (F y).2 i + (perturb c i).eval (F y).1 - w i,?_,?_⟩⟩
  · intro i
    apply (holomorphicIff o).mpr
    intro y hy
    exact (((differentiableAt_pi.mp (hf y hy).snd i).add
      ((perturb c i).differentiableAt.comp y (hf y hy).fst)).sub_const _).differentiableWithinAt
  · intro y hy
    simp [hy,level,sub_eq_zero]

lemma hyperplane (L : Cn (d+1) →L[ℂ] ℂ) (hn : L ≠ 0) :
    ∃ e : Cn d →L[ℂ] Cn (d+1), Function.Injective e ∧ ∀ z, L (e z) = 0 := by
  have sur : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_iff_ne_zero.mpr (fun h => hn (ContinuousLinearMap.ext fun x =>
      DFunLike.congr_fun h x))
  have dim := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [LinearMap.range_eq_top.mpr sur, finrank_top,finrank_self] at dim
  simp [Cn] at dim
  let E := (LinearEquiv.ofFinrankEq (R := ℂ) (Cn d) (LinearMap.ker L.toLinearMap)
    (by simp [Cn]; omega)).toContinuousLinearEquiv
  exact ⟨(LinearMap.ker L.toLinearMap).subtypeL.comp E.toContinuousLinearMap,
    Subtype.val_injective.comp E.injective,fun z => (E z).property⟩

lemma slice {U : Set (Cn (d+1))} (o : IsOpen U) (ne : U.Nonempty)
    {f : Cn (d+1) → ℂ} (h : ∀ x ∈ U, ContDiffAt ℂ 1 f x) :
    ∃ (V : Set (Cn d)) (g : Cn d → Cn (d+1)) (w : ℂ),
      IsOpen V ∧ V.Nonempty ∧ MapsTo g V U ∧ InjOn g V ∧
      (∀ z ∈ V, ContDiffAt ℂ 1 g z) ∧ ∀ z ∈ V, f (g z) = w := by
  by_cases ex : ∃ x ∈ U, fderiv ℂ f x ≠ 0
  · obtain ⟨x,hx,hn⟩ := ex
    let L := fderiv ℂ f x
    obtain ⟨e,ei,ez⟩ := hyperplane L hn
    obtain ⟨v,hv⟩ := LinearMap.surjective_iff_ne_zero.mpr
      (show L.toLinearMap ≠ 0 from fun he => hn (ContinuousLinearMap.ext fun z =>
        DFunLike.congr_fun he z)) 1
    change L v = 1 at hv
    let F := fun y => y + (f y - L y) • v
    have key (y) : L (F y) = f y := by simp [F,hv]
    have cf : ContDiffAt ℂ 1 F x :=
      contDiffAt_id.add (((h x hx).sub L.contDiff.contDiffAt).smul contDiffAt_const)
    have df : HasFDerivAt F (ContinuousLinearEquiv.refl ℂ (Cn (d+1)) : _ →L[ℂ] _) x := by
      have a : HasFDerivAt f L x := ((h x hx).differentiableAt one_ne_zero).hasFDerivAt
      simpa [F] using (hasFDerivAt_id x (𝕜 := ℂ)).add ((a.sub L.hasFDerivAt).smul_const v)
    let G := cf.localInverse df one_ne_zero
    have cg : ContDiffAt ℂ 1 G (F x) := cf.to_localInverse df one_ne_zero
    have inv : ∀ᶠ y in 𝓝 (F x), F (G y) = y :=
      (cf.hasStrictFDerivAt' df one_ne_zero).eventually_right_inverse
    have gx : G (F x) = x := (cf.hasStrictFDerivAt' df one_ne_zero).eventually_left_inverse.self_of_nhds
    let A := fun z => F x + e z
    have ta : Tendsto A (𝓝 0) (𝓝 (F x)) := by
      simpa [A] using (show Continuous A by unfold A; fun_prop).continuousAt (x := 0) |>.tendsto
    have ev : ∀ᶠ z in 𝓝 (0 : Cn d), F (G (A z)) = A z ∧ ContDiffAt ℂ 1 G (A z) ∧ G (A z) ∈ U :=
      ta.eventually (inv.and ((cg.eventually (by decide)).and
        (cg.continuousAt.eventually (o.eventually_mem (by rw [gx]; exact hx)))))
    obtain ⟨V,s,ov,zv⟩ := _root_.mem_nhds_iff.mp ev
    refine ⟨V,G ∘ A,f x,ov,⟨0,zv⟩,fun z hz => (s hz).2.2,?_,
      fun z hz => (s hz).2.1.comp z (by unfold A; fun_prop),?_⟩
    · intro y hy z hz he
      apply ei
      apply add_left_cancel (a := F x)
      exact (s hy).1.symm.trans ((congrArg F he).trans (s hz).1)
    · intro z hz
      rw [Function.comp_apply, ← key, (s hz).1]
      simp [A,ez,key]
  · push Not at ex
    obtain ⟨x,hx⟩ := ne
    obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp o x hx
    obtain ⟨e,ei,_⟩ := hyperplane (d := d) (ContinuousLinearMap.proj 0)
      (by intro he; have := DFunLike.congr_fun he (fun _ => (1 : ℂ)); simp at this)
    let A := fun z => x + e z
    refine ⟨A ⁻¹' ball x r,A,f x,isOpen_ball.preimage (by unfold A; fun_prop),
      ⟨0,by simp [A,hr]⟩,fun _ hz => s hz,fun _ _ _ _ he => ei (add_left_cancel he),
      fun _ _ => by unfold A; fun_prop,?_⟩
    intro z hz
    apply (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun y hy => ((h y (s hy)).differentiableAt one_ne_zero).differentiableWithinAt) _ hz
      (mem_ball_self hr)
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy,ex y (s hy)]

lemma finite_dim {U : Set (Cn d)} {f : Cn d → Cn m}
    (o : IsOpen U) (ne : U.Nonempty) (h : ∀ x ∈ U, ContDiffAt ℂ 1 f x)
    (fin : ∀ w, {x | x ∈ U ∧ f x = w}.Finite) : d ≤ m := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => exact le_rfl
    | succ d =>
      have u : U.Finite := (fin 0).subset fun _ hx => ⟨hx,Subsingleton.elim _ _⟩
      exact False.elim ((o.measure_pos volume ne).ne' (u.measure_zero _))
  | succ m ih =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ d =>
      obtain ⟨V,g,w,ov,nv,s,i,c,e⟩ := slice o ne (f := fun x => f x 0)
        (fun x hx => contDiffAt_pi.mp (h x hx) 0)
      apply Nat.succ_le_succ
      apply ih (f := fun z j => f (g z) j.succ) ov nv
      · exact fun z hz => contDiffAt_pi.mpr fun j =>
          (contDiffAt_pi.mp (h _ (s hz)) j.succ).comp z (c z hz)
      intro y
      apply (fin (Fin.cons w y)).of_injOn (f := g) _ (i.mono (fun _ hz => hz.1))
      intro z hz
      refine ⟨s hz.1,?_⟩
      funext j
      cases j using Fin.cases with
      | zero => exact e z hz.1
      | succ j => simpa using congrFun hz.2 j

lemma smooth_scalar {U : Set (Cn d)} {f : Cn d → ℂ}
    (h : HolomorphicOn f U) {a} (ha : a ∈ U) : ContDiffAt ℂ 1 f a := by
  obtain ⟨r,_,c,hc⟩ := h a ha
  have H := Power.base hc
  have N : polydisc a r ∈ 𝓝 a := by
    unfold polydisc
    rw [Set.ofPred_forall]
    exact Filter.iInter_mem.mpr fun i =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r.property i)
  apply contDiffAt_one_iff.mpr
  refine ⟨fun x => fderiv ℂ f x,_,N,?_,fun x hx => (H.df hx).1.differentiableAt.hasFDerivAt⟩
  have eq : EqOn (fun x => fderiv ℂ f x)
      (fun x => ∑ j, coordinateDeriv j f x • (ContinuousLinearMap.proj j : Cn d →L[ℂ] ℂ))
      (polydisc a r) := by
    intro x hx
    dsimp only
    rw [(H.df hx).1.fderiv]
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℂ (Fin d)).ext
    simp [Pi.single_apply, Power.coord (H.df hx).1]
  apply ContinuousOn.congr _ eq
  exact continuousOn_finsetSum _ fun j _ =>
    (powerDifferentiable (H.step j).holo).continuousOn.smul continuousOn_const

lemma smooth_map {U : Set (Cn d)} {f : Cn d → Cn m}
    (h : HolomorphicMapOn f U) {a} (ha : a ∈ U) : ContDiffAt ℂ 1 f a :=
  contDiffAt_pi.mpr fun i => smooth_scalar (h.2 i) ha

open Sheets
variable {n : ℕ}

lemma separatePrime {R : Type} [CommRing R] {I P : Ideal R} (hp : P ∈ I.minimalPrimes)
    {x : R} (hx : x ∈ P) : ∃ y ∉ P, ∃ n : ℕ, x ^ n * y ∈ I := by
  let := hp.1.1
  let A := Localization.AtPrime P
  have h : P.map (algebraMap R A) ≤ (I.map (algebraMap R A)).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro J ⟨hj,pr⟩
    obtain ⟨p,l⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime A P) ⟨J,pr⟩).2
    rw [Ideal.map_le_iff_le_comap] at hj ⊢
    exact hp.2 ⟨p,hj⟩ l
  obtain ⟨n,hn⟩ := h (Ideal.mem_map_of_mem _ hx)
  obtain ⟨⟨u,v⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).mp hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at he
  obtain ⟨t,ht⟩ := he
  refine ⟨(v*t).val,(v*t).property,n,?_⟩
  have e : x ^ n * (v*t).val = t.val * u.val := by
    rw [← ht]
    simp only [Submonoid.coe_mul]
    ring
  rw [e]
  exact I.mul_mem_left _ u.property

lemma pull_disk {U : Set (Cn d)} {g : Cn d → Cn n}
    (hg : HolomorphicMapOn g U) (hz : 0 ∈ U) (e : g 0 = 0) :
    ∃ φ : Rn n →+* Rn d, ∀ u : Rn n, ∀ f : Cn n → ℂ,
      (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val →
      (φ u).val = ((f ∘ g) : Germ (𝓝 (0 : Cn d)) ℂ) := by
  have t : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [e] using ((diff_map hg).continuousOn.continuousAt (hg.1.mem_nhds hz)).tendsto
  let φ : Rn n →+* Rn d :=
    { toFun := fun u => ⟨u.val.compTendsto g t, by
        obtain ⟨f,⟨W,o,k,F⟩,hu⟩ := u.property
        rw [← hu]
        obtain ⟨A,s,b,c⟩ := _root_.mem_nhds_iff.mp
          (inter_mem (hg.1.mem_nhds hz) (t (o.mem_nhds k)))
        exact ⟨f ∘ g,⟨A,b,c,(holomorphicIff b).2
          ((powerDifferentiable F).comp ((diff_map hg).mono fun _ hy => (s hy).1)
            fun _ hy => (s hy).2)⟩,rfl⟩⟩
      map_zero' := Subtype.ext rfl
      map_one' := Subtype.ext rfl
      map_add' := by
        rintro ⟨_,f,_,rfl⟩ ⟨_,p,_,rfl⟩
        exact Subtype.ext rfl
      map_mul' := by
        rintro ⟨_,f,_,rfl⟩ ⟨_,p,_,rfl⟩
        exact Subtype.ext rfl }
  refine ⟨φ,fun u f hf => ?_⟩
  change u.val.compTendsto g t = _
  rw [← hf]
  rfl

lemma shift_regular {Y Z : Set (Cn n)} {x a : Cn n}
    (h : ReducedRegularAt Y x d)
    (eq : ∀ᶠ z in 𝓝 x, z ∈ Y ↔ z + a ∈ Z) : ReducedRegularAt Z (x+a) d := by
  obtain ⟨hx,U,V,f,g,hu,hf,hg,mf,mg,l,r⟩ := h
  obtain ⟨W,s,o,w⟩ := _root_.mem_nhds_iff.mp (inter_mem (hf.1.mem_nhds hu) eq)
  let B := V ∩ g ⁻¹' W
  have ob : IsOpen B := (diff_map hg).continuousOn.isOpen_inter_preimage hg.1 o
  let D := (fun z => z - a) ⁻¹' W
  have od : IsOpen D := o.preimage (by fun_prop)
  have sub (z) (hz : z ∈ D ∩ Z) : z-a ∈ U ∩ Y :=
    ⟨(s hz.1).1,(s hz.1).2.mpr (by simpa using hz.2)⟩
  refine ⟨eq.self_of_nhds.mp hx,D,B,fun z => f (z-a),fun z => g z+a,
    by simpa [D] using w,(holomorphicMapIff od).mpr ?_,(holomorphicMapIff ob).mpr ?_,?_,?_,?_,?_⟩
  · exact (diff_map hf).comp (by fun_prop : DifferentiableOn ℂ (fun z => z-a) D)
      (fun _ hz => (s hz).1)
  · exact ((diff_map hg).mono inter_subset_left).add_const _
  · intro z hz
    exact ⟨mf (sub z hz),show g (f (z-a)) ∈ W by rw [l (sub z hz)]; exact hz.1⟩
  · intro z hz
    exact ⟨by simpa [D] using (show g z ∈ W from hz.2),(s hz.2).2.mp (mg hz.1).2⟩
  · intro z hz
    simp [l (sub z hz)]
  · intro z hz
    simp [r hz.1]

lemma regular_le {Z : Set (Cn n)} {x} (h : ReducedRegularAt Z x d) : d ≤ n := by
  obtain ⟨hx,U,V,f,g,hu,hf,hg,mf,mg,l,r⟩ := h
  exact finite_dim hg.1 ⟨_,mf (show x ∈ U ∩ Z from ⟨hu,hx⟩)⟩ (fun _ hy => smooth_map hg hy)
    (fun w => (finite_singleton (f w)).subset fun z hz => by
      change z = f w
      rw [← hz.2,r hz.1])

lemma vanishes_iff {T : AnalyticSetGerm (0 : Cn n)} {Z : Set (Cn n)}
    (h : RepresentsGerm T Z) {u : Rn n} {f : Cn n → ℂ}
    (hf : (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val) :
    u ∈ germVanishingIdeal T ↔ ∀ᶠ x in 𝓝 0, x ∈ Z → f x = 0 := by
  change Germ.LiftRel (fun p c => p → c = 0) T.val u.val ↔ _
  rw [← h,← hf]
  rfl

/-- On a dense regular locus one can avoid the additional components by
requiring finitely many denominators outside the chosen prime to be nonzero. -/
lemma isolate {S T : AnalyticSetGerm (0 : Cn n)} {Z Y : Set (Cn n)}
    (hs : RepresentsGerm S Z) (ht : RepresentsGerm T Y)
    {P : Ideal (Rn n)} (hp : P ∈ (germVanishingIdeal S).minimalPrimes)
    (ep : germVanishingIdeal T = P) {G : Fin k → Rn n} {g : Fin k → Cn n → ℂ}
    (gen : Ideal.span (range G) = P)
    (eg : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ))
    (eq : ∀ᶠ x in 𝓝 0, x ∈ Y ↔ ∀ i, g i x = 0)
    (sub : ∀ᶠ x in 𝓝 0, x ∈ Y → x ∈ Z)
    (dense : Y ⊆ closure {x | ReducedRegularAt Y x d}) :
    ∃ᶠ x in 𝓝 0, ReducedRegularAt Y x d ∧ ∀ᶠ z in 𝓝 x, z ∈ Y ↔ z ∈ Z := by
  let := hp.1.1
  have aux (i) := separatePrime hp (show G i ∈ P by rw [← gen]; exact Ideal.subset_span (mem_range_self _))
  choose y hy a ha using aux
  let f := fun i => rep (y i)
  have kill (i) : ∀ᶠ x in 𝓝 0, x ∈ Z → f i x ≠ 0 → g i x = 0 := by
    have e : ((g i ^ a i * f i : Cn n → ℂ) : Germ (𝓝 (0 : Cn n)) ℂ) = (G i ^ a i * y i).val := by
      rw [Germ.coe_mul,Germ.coe_pow,← eg,show (f i : Germ (𝓝 (0 : Cn n)) ℂ) = (y i).val from rep_eq _]
      simp
    filter_upwards [(vanishes_iff hs e).mp (ha i)] with x hx
    intro hz hn
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (show g i x ^ a i * f i x = 0 from hx hz)).resolve_right hn)
  have freq : ∃ᶠ x in 𝓝 0, x ∈ Y ∧ ∀ i, f i x ≠ 0 := by
    have hprod : ∏ i, y i ∉ P := fun hm => by
      obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
      exact hy i hi
    have e : ((∏ i, f i : Cn n → ℂ) : Germ (𝓝 (0 : Cn n)) ℂ) = (∏ i, y i).val := by
      rw [Germ.coe_prod]
      change _ = (germRing (0 : Cn n)).subtype (∏ i, y i)
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => rep_eq _
    intro hn
    apply hprod
    rw [← ep,vanishes_iff ht e]
    filter_upwards [hn] with x hx
    intro hY
    have h' : ¬ ∀ i, f i x ≠ 0 := fun h => hx ⟨hY,h⟩
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have locally : ∃ᶠ x in 𝓝 0, x ∈ Y ∧ ∀ᶠ z in 𝓝 x, z ∈ Y ↔ z ∈ Z := by
    refine (freq.and_eventually (((sub.and (eq.and (eventually_all.mpr kill))).eventually_nhds).and
      (eventually_all.mpr fun i => rep_diff (y i)))).mono ?_
    rintro x ⟨⟨hx,nz⟩,ev,diff⟩
    have nonzero : ∀ᶠ z in 𝓝 x, ∀ i, f i z ≠ 0 :=
      eventually_all.mpr fun i => ((diff i).continuousAt.ne_iff_eventually_ne
        continuousAt_const).mp (nz i)
    refine ⟨hx,?_⟩
    filter_upwards [ev,nonzero] with z hz nn
    exact ⟨hz.1, fun h => hz.2.1.mpr fun i => hz.2.2 i h (nn i)⟩
  rw [frequently_iff]
  intro N hn
  obtain ⟨x,⟨hx,e⟩,nx⟩ := (locally.and_eventually (eventually_mem_set.mpr hn).eventually_nhds).exists
  obtain ⟨z,hz,hN,he⟩ := ((mem_closure_iff_frequently.mp (dense hx)).and_eventually
    (nx.and e.eventually_nhds)).exists
  exact ⟨z,hN,hz,he⟩

/-- A smooth disk in a possibly singular germ forces at least its dimension
among the regular points arbitrarily near the center. -/
lemma disk_dim {Z U : Set (Cn n)} (o : IsOpen U) (hu : 0 ∈ U)
    {F : Fin k → Cn n → ℂ} (hF : ∀ i, HolomorphicOn (F i) U)
    (eq : ∀ x ∈ U, x ∈ Z ↔ ∀ i, F i x = 0)
    {B : Set (Cn d)} {p : Cn d → Cn n} (h : HolomorphicMapOn p B)
    (hz : 0 ∈ B) (p0 : p 0 = 0) (ip : InjOn p B) (im : MapsTo p B Z) :
    ∃ m, d ≤ m ∧ ∃ᶠ x in 𝓝 0, ReducedRegularAt Z x m := by
  have an : IsAnalyticSubset U (U ∩ Z) :=
    ⟨o,inter_subset_left,fun _ hx => ⟨U,o,hx,Subset.rfl,k,F,hF,
      fun z hZ => by simp only [mem_inter_iff,hZ,true_and,eq z hZ]⟩⟩
  let S : AnalyticSetGerm (0 : Cn n) :=
    ⟨((fun x => x ∈ Z) : Germ (𝓝 (0 : Cn n)) Prop),U,U ∩ Z,hu,an,
      Germ.coe_eq.mpr ((o.eventually_mem hu).mono fun z hZ => propext (by simp [hZ]))⟩
  have hs : RepresentsGerm S Z := rfl
  obtain ⟨φ,pull⟩ := pull_disk h hz p0
  have tp : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa only [p0] using ((diff_map h).continuousOn.continuousAt (h.1.mem_nhds hz)).tendsto
  have le : germVanishingIdeal S ≤ RingHom.ker φ := by
    intro u hu'
    apply Subtype.ext
    change (φ u).val = (0 : Germ (𝓝 (0 : Cn d)) ℂ)
    rw [pull u _ (rep_eq u)]
    apply Germ.coe_eq.mpr
    filter_upwards [h.1.eventually_mem hz,tp.eventually ((vanishes_iff hs (rep_eq u)).mp hu')]
      with z hb ev
    exact ev (im hb)
  let : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P,hp,sub⟩ := Ideal.exists_minimalPrimes_le le
  let := hp.1.1
  obtain ⟨m,b,⟨a⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨T,_,ep,c,t,_,_,l,G,g,gen,eg,ht,ε,he,H⟩ := finiteLocalParametrization a
  let r : Trans n m → ℝ := fun _ => ε/2
  obtain ⟨η,hn,K⟩ := H r fun _ => ⟨half_pos he,half_lt_self he⟩
  let s : Polyradius m := ⟨fun _ => η/2,fun _ => half_pos hn⟩
  obtain ⟨A,_,_,dense,fin⟩ := K s fun _ => half_lt_self hn
  let D := polydisc 0 s
  let W := base b ⁻¹' D ∩ tube b r
  let Y := W ∩ locus g
  have db : ContDiff ℂ 1 (base b) := by
    apply contDiff_pi.mpr
    intro j
    have c : ContDiff ℂ 1 b.coords := b.coords.toContinuousLinearEquiv.contDiff
    exact contDiff_pi.mp c (Fin.castLE b.le j)
  have w : W ∈ 𝓝 0 := by
    have b0 : base b 0 ∈ D := by
      rw [show base b 0 = 0 by ext; simp [base]]
      exact GermSeries.discZero s
    apply inter_mem (db.continuous.continuousAt.preimage_mem_nhds
      ((GermSeries.discOpen s).mem_nhds b0))
    unfold tube
    rw [Set.ofPred_forall]
    have cb := b.coords.toContinuousLinearEquiv.continuous
    exact Filter.iInter_mem.mpr fun i =>
      (isOpen_lt ((continuous_apply i.val).comp cb).norm continuous_const).mem_nhds
        (by simpa [r] using half_pos he)
  have ey : ∀ᶠ x in 𝓝 0, x ∈ Y ↔ ∀ i, g i x = 0 :=
    (eventually_mem_set.mpr w).mono fun x hx => ⟨fun hy => hy.2,fun e => ⟨hx,e⟩⟩
  have ty : RepresentsGerm T Y :=
    (Germ.coe_eq.mpr (ey.mono fun _ e => propext e)).trans ht
  have sy : ∀ᶠ x in 𝓝 0, x ∈ Y → x ∈ Z := by
    have ev (i) : ∀ᶠ x in 𝓝 0, x ∈ Y → F i x = 0 := by
      let u := ambientGerm (F i) o (hF i) 0 hu
      have eu : (F i : Germ (𝓝 (0 : Cn n)) ℂ) = u.val := rfl
      rw [← vanishes_iff ty eu,ep]
      apply hp.1.2
      exact (vanishes_iff hs eu).mpr ((o.eventually_mem hu).mono fun x hx e => (eq x hx).mp e i)
    filter_upwards [o.eventually_mem hu,eventually_all.mpr ev] with x hx e
    exact fun hy => (eq x hx).mpr fun i => e i hy
  have reg : Y ⊆ closure {x | ReducedRegularAt Y x m} := by
    apply dense.trans
    apply closure_mono
    intro x hx
    exact A.regular ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩ hx.1.1.2
  refine ⟨m,?_,(isolate hs ty hp ep gen eg ey sy reg).mono ?_⟩
  · have vanish (i) : ∀ᶠ z in 𝓝 0, g i (p z) = 0 := by
      have e : φ (G i) = 0 := sub (show G i ∈ P by rw [← gen]; exact Ideal.subset_span (mem_range_self _))
      have E := (pull (G i) _ (eg i).symm).symm
      rw [e] at E
      exact Germ.coe_eq.mp E
    have ev := (h.1.eventually_mem hz).and ((tp.eventually ey).and (eventually_all.mpr vanish))
    obtain ⟨V,q,ov,v⟩ := _root_.mem_nhds_iff.mp ev
    have pY (z) (hV : z ∈ V) : p z ∈ Y := (q hV).2.1.mpr (q hV).2.2
    apply finite_dim (f := base b ∘ p) ov ⟨0,v⟩
      (fun z hV => db.contDiffAt.comp z (smooth_map h (q hV).1))
    intro u
    by_cases du : u ∈ D
    · have hf : (Y ∩ base b ⁻¹' {u}).Finite := (encard_le_coe_iff.mp (fin u du)).1
      refine hf.of_injOn (f := p) ?_ (ip.mono fun _ hz' => (q hz'.1).1)
      intro z hz'
      exact ⟨pY z hz'.1,hz'.2⟩
    · apply finite_empty.subset
      exact fun z hz' => (du (hz'.2 ▸ (show base b (p z) ∈ D from (pY z hz'.1).1.1))).elim
  · intro x hx
    simpa using shift_regular (Z := Z) (a := 0) hx.1 (by simpa using hx.2)

universe u
variable {X : TopCat.{u}} {A : ComplexSpace X}

lemma chart_dim (e : AnalyticChart A.toLocalComplexSheaf m) (dim : DimensionLE A n)
    {U : Set (Cn d)} {g : Cn d → Cn m} (hg : HolomorphicMapOn g U)
    (ne : U.Nonempty) (ig : InjOn g U) (im : MapsTo g U (range e.coord)) : d ≤ n := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨x,hx⟩ := im hz
  let a := g z
  let Z := {y | y + a ∈ range e.coord}
  let W := {y | y + a ∈ e.ambient}
  have o : IsOpen W := e.ambient.isOpen.preimage (by fun_prop : Continuous (fun y => y + a))
  have w : 0 ∈ W := by simpa [W,a,← hx] using e.inside x
  let F := fun i (y : Cn m) => e.eqn i (y+a)
  have hf (i) : HolomorphicOn (F i) W := (holomorphicIff o).mpr
    ((powerDifferentiable (e.holo i)).comp
      (by fun_prop : DifferentiableOn ℂ (fun y => y+a) W) fun _ h => h)
  have eq (y) (hy : y ∈ W) : y ∈ Z ↔ ∀ i, F i y = 0 := by
    change y+a ∈ range e.coord ↔ _
    rw [e.image]
    exact ⟨fun h => h.2, fun h => ⟨hy,h⟩⟩
  let B := (fun y => y+z) ⁻¹' U
  have ob : IsOpen B := hg.1.preimage (by fun_prop)
  let p := fun y => g (y+z) - a
  have ph : HolomorphicMapOn p B := (holomorphicMapIff ob).mpr
    (((diff_map hg).comp (by fun_prop : DifferentiableOn ℂ (fun y => y+z) B)
      (fun _ h => h)).sub_const a)
  obtain ⟨l,dl,fr⟩ := disk_dim o w hf eq ph (by simpa [B] using hz)
    (by simp [p,a]) (fun y hy v hv h => add_right_cancel (ig hy hv (sub_left_inj.mp h)))
    (fun y hy => by change g (y+z) - a + a ∈ range e.coord; simpa using im hy)
  have mem : l ∈ NearbyRegularDimensions (ChartSetGerm e x) := by
    refine ⟨range e.coord,rfl,?_⟩
    rw [hx]
    rw [frequently_iff]
    intro N hN
    have t : Tendsto (fun y => y+a) (𝓝 0) (𝓝 (g z)) := by
      simpa [a] using (show Continuous (fun y => y+a) by fun_prop).tendsto (0 : Cn m)
    obtain ⟨y,hy,hr⟩ := frequently_iff.mp fr (t hN)
    exact ⟨_,hy,shift_regular hr (Eventually.of_forall fun _ => Iff.rfl)⟩
  have fin : (NearbyRegularDimensions (ChartSetGerm e x)).Finite := by
    apply (finite_Iic m).subset
    rintro i ⟨Y,_,h⟩
    obtain ⟨y,hy⟩ := h.exists
    exact regular_le hy
  obtain ⟨i,hi,maxi⟩ := fin.exists_maximal ⟨l,mem⟩
  have gr : GermDimension (ChartSetGerm e x) i :=
    ⟨hi,fun _ h => le_of_not_gt fun lt => lt.not_ge (maxi h lt.le)⟩
  exact dl.trans ((gr.2 mem).trans (dim x.val i ⟨m,e,x.property,gr⟩))

def admissible (S : Set (DataPoint k)) : Prop :=
  ∀ᵐ c : Params k, ∀ w : Cn k, Set.Countable
    {t : ℂ | ∃ b, (t,b) ∈ S ∧ ∀ i, b i + (perturb c i).eval t = w i}

lemma admissible.mono {S T : Set (DataPoint k)} (h : admissible T) (s : S ⊆ T) :
    admissible S := by
  filter_upwards [h] with c hc
  intro w
  apply (hc w).mono
  rintro t ⟨b,hb,e⟩
  exact ⟨b,s hb,e⟩

lemma admissible.union {ι : Type*} {I : Set ι} (hi : I.Countable)
    {S : ι → Set (DataPoint k)} (h : ∀ i ∈ I, admissible (S i)) :
    admissible (⋃ i ∈ I, S i) := by
  let := hi.to_subtype
  filter_upwards [ae_all_iff.mpr (fun i : I => h i i.property)] with c hc
  intro w
  apply (countable_iUnion fun i : I => hc i w).mono
  rintro t ⟨b,hb,e⟩
  obtain ⟨i,hi',h'⟩ := mem_iUnion₂.mp hb
  exact mem_iUnion.mpr ⟨⟨i,hi'⟩,b,h',e⟩

lemma chart_ae (r : Expected.rankPieces) (e : AnalyticChart A.toLocalComplexSheaf m)
    (dim : DimensionLE A n) (hn : n ≤ k) {U : Set (Cn m)} (o : IsOpen U)
    (hu : U ⊆ e.ambient) {F : Cn m → DataPoint k} (hf : DifferentiableOn ℂ F U) :
    admissible (F '' (U ∩ range e.coord)) := by
  have an : IsAnalyticSubset U (U ∩ range e.coord) := by
    refine ⟨o,inter_subset_left,fun x hx => ⟨U,o,hx,Subset.rfl,e.count,e.eqn,
      fun i => (holomorphicIff o).mpr ((powerDifferentiable (e.holo i)).mono hu),?_⟩⟩
    intro z hz
    rw [e.image]
    exact ⟨fun h => h.2.2,fun h => ⟨hz,hu hz,h⟩⟩
  obtain ⟨C,hc,ec,hp⟩ := smooth_cover r an
  rw [← ec,sUnion_eq_biUnion,image_iUnion₂]
  apply admissible.union hc
  intro P hP
  obtain ⟨_,d,V,g,W,p,hg,eg,_,_,l,_⟩ := hp P hP
  have sub : P ⊆ U ∩ range e.coord := ec ▸ subset_sUnion_of_mem hP
  have im : MapsTo g V (U ∩ range e.coord) := mapsTo_iff_image_subset.mpr (eg ▸ sub)
  rw [← eg,← image_comp]
  rcases V.eq_empty_or_nonempty with ev|ne
  · simp [ev,admissible]
  have dk := (chart_dim e dim hg ne l.injOn (fun _ h => (im h).2)).trans hn
  have hd : DifferentiableOn ℂ (F ∘ g) V := hf.comp (diff_map hg) (fun _ h => (im h).1)
  filter_upwards [smooth_ae r dk hg.1 (F := F ∘ g)
    (fun _ h => hd.differentiableAt (hg.1.mem_nhds h))] with c hc'
  intro w
  apply (hc' w).mono
  rintro t ⟨b,⟨z,hz,eq⟩,e⟩
  exact ⟨z,⟨hz,by unfold level; rw [eq]; exact e⟩,congrArg Prod.fst eq⟩

open CategoryTheory TopCat.Presheaf TopologicalSpace
lemma eval_chart (e : AnalyticChart A.toLocalComplexSheaf m) (x : e.domain) :
    ∃ v : analyticStalk A.ring x.val →+* ℂ,
    (∀ g, v (e.proj x g) = germValue _ g) ∧
    ∀ (s : Scalars A.ring ⊤) (c : ℂ),
    VanishesAt A (U := ⊤) (s - A.scalar ⊤ c) ⟨x.val,by simp⟩ ↔
      v (germ A.ring.obj ⊤ x.val (by simp) s) = c := by
  obtain ⟨v,_,p,h,unit,_⟩ := (SpaceCharts.chartAlgebra e x).2
  refine ⟨v,p,fun s c => ?_⟩
  have hc : v (germ A.ring.obj ⊤ x.val (by simp) (A.scalar ⊤ c)) = c := by
    let i : e.domain ⟶ ⊤ := homOfLE le_top
    rw [← germ_res_apply A.ring.obj i x.val x.property, A.natural]
    exact h c
  change ¬ IsUnit (germ A.ring.obj ⊤ x.val _ (s - A.scalar ⊤ c)) ↔ _
  rw [← unit,map_sub,map_sub,hc,sub_eq_zero]

lemma values (A : ComplexSpace X) (f : Fin (k+1) → Scalars A.ring ⊤) :
    ∃ v : X → Cn (k+1), ∀ x, HasTupleValue A f x (v x) := by
  apply Classical.axiomOfChoice
  intro x
  obtain ⟨m,e,h⟩ := A.cover x
  obtain ⟨v,_,hv⟩ := eval_chart (A := A) e ⟨x,h⟩
  exact ⟨fun i => v (germ A.ring.obj ⊤ x (by simp) (f i)),fun i => (hv _ _).mpr rfl⟩

variable {f : Fin (k+1) → Scalars A.ring ⊤} {v : X → Cn (k+1)}

lemma unique_value {x : X} {u w : Cn (k+1)}
    (h : HasTupleValue A f x u) (h' : HasTupleValue A f x w) : u = w := by
  obtain ⟨m,e,hx⟩ := A.cover x
  obtain ⟨_,_,hv⟩ := eval_chart (A := A) e ⟨x,hx⟩
  funext i
  exact ((hv _ _).mp (h i)).symm.trans ((hv _ _).mp (h' i))

lemma bounded {P : Set X} (fr : IsFrame A P f) (hv : ∀ x, HasTupleValue A f x (v x))
    (x : X) (hx : x ∈ closure P) : v x 0 ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right]
  apply (norm_le_pi_norm (v x) 0).trans
  by_cases h : x ∈ P
  · obtain ⟨u,hu,lt⟩ := fr.2.2.1 x h
    rw [unique_value (hv x) hu]
    exact lt.le
  · obtain ⟨u,hu,eq⟩ := fr.2.2.2 x ⟨hx,fun i => h (interior_subset i)⟩
    rw [unique_value (hv x) hu,eq]

lemma scalar_rep (hv : ∀ x, HasTupleValue A f x (v x))
    (e : AnalyticChart A.toLocalComplexSheaf m) (x : e.domain) (i : Fin (k+1)) :
    ∃ (U : Opens (Cn m)) (g : Cn m → ℂ), HolomorphicOn g U ∧ e.coord x ∈ U ∧
      ∀ᶠ y in 𝓝 x, v y.val i = g (e.coord y) := by
  obtain ⟨U,g,hg,W,h,_,hx,hw⟩ := SpaceCharts.sectionExtension e x ⊤ (by simp) (f i)
  refine ⟨U,g,hg,(hw ⟨x.val,hx⟩).choose,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (W.isOpen.eventually_mem hx)] with y hy
  obtain ⟨hu,eq⟩ := hw ⟨y.val,hy⟩
  obtain ⟨b,p,hb⟩ := eval_chart (A := A) e y
  have val := (hb _ _).mp (hv y.val i)
  exact val.symm.trans ((congrArg b eq).trans (p _))

def ratios (v : X → Cn (k+1)) (x : X) : DataPoint k :=
  (v x 0, fun i => v x i.succ / v x 0)

lemma local_ae (r : Expected.rankPieces) (dim : DimensionLE A n) (hn : n ≤ k)
    (hv : ∀ x, HasTupleValue A f x (v x)) (x : X) (hx : v x 0 ≠ 0) :
    ∃ N ∈ 𝓝 x, admissible (ratios v '' N) := by
  obtain ⟨m,e,hx'⟩ := A.cover x
  let a : e.domain := ⟨x,hx'⟩
  choose U g hg hu he using scalar_rep hv e a
  have ev := eventually_all.mpr he
  let D : Set (Cn m) := e.ambient ∩ ⋂ i, (U i : Set (Cn m))
  have od : IsOpen D := e.ambient.isOpen.inter (isOpen_iInter_of_finite fun i => (U i).isOpen)
  have da : e.coord a ∈ D := ⟨e.inside a,mem_iInter.mpr hu⟩
  have diff (i) : DifferentiableOn ℂ (g i) D :=
    (powerDifferentiable (hg i)).mono fun _ h => mem_iInter.mp h.2 i
  let B := D ∩ (g 0) ⁻¹' ({0} : Set ℂ)ᶜ
  have ob : IsOpen B := (diff 0).continuousOn.isOpen_inter_preimage od isClosed_singleton.isOpen_compl
  have ba : e.coord a ∈ B := ⟨da,show g 0 (e.coord a) ≠ 0 by rw [← ev.self_of_nhds 0]; exact hx⟩
  let F : Cn m → DataPoint k := fun z => (g 0 z, fun i => g i.succ z / g 0 z)
  have df : DifferentiableOn ℂ F B := ((diff 0).mono inter_subset_left).prodMk
    (differentiableOn_pi.mpr fun i z hz => by
      simp only [div_eq_mul_inv]
      exact ((diff i.succ z hz.1).mono inter_subset_left).mul
        (((diff 0 z hz.1).mono inter_subset_left).inv hz.2))
  have adm := chart_ae r e dim hn ob (fun _ h => h.1.1) df
  let L := {y : e.domain | (∀ i, v y.val i = g i (e.coord y)) ∧ e.coord y ∈ B}
  have hl : L ∈ 𝓝 a := ev.and (e.embedding.continuous.continuousAt.eventually (ob.eventually_mem ba))
  refine ⟨Subtype.val '' L, (e.domain.isOpen.isOpenMap_subtype_val).image_mem_nhds hl,adm.mono ?_⟩
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨e.coord y,⟨hy.2,mem_range_self _⟩,by simp [F,ratios,hy.1]⟩

lemma global_ae (r : Expected.rankPieces) (dim : DimensionLE A n) (hn : n ≤ k)
    (hv : ∀ x, HasTupleValue A f x (v x)) (V : Set X) [SecondCountableTopology V] :
    admissible (ratios v '' {x | x ∈ V ∧ v x 0 ≠ 0}) := by
  let Y := {x : V | v x.val 0 ≠ 0}
  let j : Y → X := fun x => x.val.val
  have cj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  choose N hN h using fun y : Y => local_ae r dim hn hv (j y) y.property
  obtain ⟨I,hi,cover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun y => j ⁻¹' N y) (fun y => cj.continuousAt.preimage_mem_nhds (hN y))
  apply (admissible.union hi (S := fun y => ratios v '' N y) fun y _ => h y).mono
  rintro _ ⟨x,⟨hx,ne⟩,rfl⟩
  let y : Y := ⟨⟨x,hx⟩,ne⟩
  obtain ⟨i,hi',hyi⟩ := mem_iUnion₂.mp (show y ∈ ⋃ i ∈ I, j ⁻¹' N i by rw [cover]; trivial)
  exact mem_iUnion₂.mpr ⟨i,hi',x,hyi,rfl⟩

end Ratios
open Ratios

set_option synthInstance.maxSize 4096 in
theorem countableRatios_conditional (r : Expected.rankPieces) : Expected.countableRatios.{u} := by
  intro X A n k _ hn dim P V f fr _ _ sc η hη
  obtain ⟨v,hv⟩ := values A f
  obtain ⟨U,o,ne,s⟩ := small (k := k) (isCompact_closedBall (0 : ℂ) 1) hη
  have ae := global_ae r dim hn hv V
  unfold admissible at ae
  obtain ⟨c,hc,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (o.measure_pos volume ne).ne' (ae_restrict_of_ae ae)
  refine ⟨v,perturb c,hv,fun i x hx => s c hc i _ (bounded fr hv x hx),?_⟩
  intro w
  apply (good w).mono
  rintro _ ⟨x,⟨hx,nz,eq⟩,rfl⟩
  exact ⟨(ratios v x).2,⟨x,⟨hx,nz⟩,rfl⟩,eq⟩

end FourVolumes.AN05

universe v8_closure_9bfbdbbd3384bb5e_u0
theorem _root_.«FourVolumes».«AN05».«countableRatios» : _root_.«FourVolumes».«AN05».«Expected».«countableRatios».{v8_closure_9bfbdbbd3384bb5e_u0} :=
  @_root_.«FourVolumes».«AN05».«countableRatios_conditional».{v8_closure_9bfbdbbd3384bb5e_u0} (@_root_.«FourVolumes».«AN05».«rankPieces»)

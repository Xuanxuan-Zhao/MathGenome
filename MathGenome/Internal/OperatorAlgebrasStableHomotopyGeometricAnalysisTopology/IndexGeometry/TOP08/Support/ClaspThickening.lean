import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ClaspThickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.TOP08.ClaspThickening
open Matrix Real
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 800000

/-- Smooth paths of transverse frame changes, stationary on both ends. -/
def Join (A B : Matrix ι ι ℝ) : Prop :=
  ∃ P : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) ∧
    (∀ t, (P t).det ≠ 0) ∧ (∀ t ≤ 0, P t = A) ∧ ∀ t ≥ 1, P t = B

theorem Join.mul {A B C D : Matrix ι ι ℝ} (h : Join A B) (k : Join C D) :
    Join (A*C) (B*D) := by
  obtain ⟨P,hp,ip,p0,p1⟩ := h
  obtain ⟨Q,hq,iq,q0,q1⟩ := k
  refine ⟨fun t => P t * Q t,?_,fun t => by rw [det_mul]; exact mul_ne_zero (ip t) (iq t),
    fun t ht => by dsimp only; rw [p0 t ht,q0 t ht],fun t ht => by dsimp only; rw [p1 t ht,q1 t ht]⟩
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun x _ => (hp i x).mul (hq x j)

theorem transvection_path (i j : ι) (h : i ≠ j) (c : ℝ) :
    Join (transvection i j c) 1 := by
  refine ⟨fun t => transvection i j ((1-smoothTransition t)*c),?_,?_,?_,?_⟩
  · intro x y
    simp only [transvection,Matrix.add_apply,Matrix.single_apply]
    split <;> fun_prop
  · intro t
    dsimp only; rw [det_transvection_of_ne _ _ h]
    exact one_ne_zero
  · intro t ht
    simp [smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [smoothTransition.one_of_one_le ht]

/-- Work in a basis adapted to the two transverse blocks. The final
diagonal scaling preserves each block, with no determinant assumption. -/
theorem diagonalize (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    ∃ d : ι → ℝ, Join A (diagonal d) := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ d, Join M (diagonal d)) A hA ?_ ?_ ?_
  · intro d hd
    exact ⟨d,fun _ => diagonal d,fun _ _ => contDiff_const,fun _ => hd,
      fun _ _ => rfl,fun _ _ => rfl⟩
  · intro t
    exact ⟨fun _ => 1,by simpa [TransvectionStruct.toMatrix] using transvection_path t.i t.j t.hij t.c⟩
  · rintro B C _ _ ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨_,by simpa only [diagonal_mul_diagonal] using hd.mul he⟩

def flipAt (i : ι) (j : ι) : ℝ := if j = i then -1 else 1

theorem flip_pair (i j : ι) (h : i ≠ j) :
    Join (diagonal (fun k => flipAt i k * flipAt j k)) 1 := by
  let T := transvection i j (1:ℝ) * (transvection j i (-1:ℝ) * transvection i j 1)
  have p : Join T 1 := by
    simpa only [one_mul] using (transvection_path i j h 1).mul
      ((transvection_path j i h.symm (-1)).mul (transvection_path i j h 1))
  have q : T*T = diagonal (fun k => flipAt i k * flipAt j k) := by
    suffices ∀ M : Matrix ι ι ℝ, ∀ a b, (T*T*M) a b = flipAt i a * flipAt j a * M a b by
      ext a b
      simpa [one_apply,diagonal_apply] using this 1 a b
    intro M a b
    unfold T
    by_cases ha : a = i
    · subst a
      simp only [Matrix.mul_assoc,transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h.symm]
      simp [flipAt,h]
    · by_cases hb : a = j
      · subst a
        simp only [Matrix.mul_assoc,transvection_mul_apply_same,
          transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h.symm]
        simp [flipAt,h.symm]
      · simp [Matrix.mul_assoc,ha,hb,flipAt]
  simpa only [q,one_mul] using p.mul p

theorem nonsingular (A : Matrix ι ι ℝ) : Function.Bijective (toLin' A) ↔ A.det ≠ 0 := by
  rw [← Module.End.isUnit_iff,LinearMap.isUnit_iff_isUnit_det,LinearMap.det_toLin',isUnit_iff_ne_zero]

theorem two_paths (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hA : A.det ≠ 0) (i : ι) :
    ∃ d e : ι ⊕ ι → ℝ, Join A (diagonal d) ∧ Join A (diagonal e) ∧
      (∏ k, d (.inr k)) * (∏ k, e (.inr k)) < 0 := by
  obtain ⟨d,p⟩ := diagonalize A hA
  let f := fun k : ι ⊕ ι => flipAt (.inl i) k * flipAt (.inr i) k
  have hf : Join 1 (diagonal f) := by
    obtain ⟨P,h,b,s,t⟩ := flip_pair (Sum.inl i) (Sum.inr i) (by simp)
    refine ⟨fun x => P (1-x),fun a b => (h a b).comp (contDiff_const.sub contDiff_id),
      fun x => b _, fun x hx => t _ (by linarith),fun x hx => s _ (by linarith)⟩
  refine ⟨d,fun k => d k * f k,p,by simpa only [mul_one,diagonal_mul_diagonal] using p.mul hf,?_⟩
  obtain ⟨P,_,h,_,t⟩ := p
  have nd := h 1
  rw [t 1 le_rfl,det_diagonal,Finset.prod_ne_zero_iff] at nd
  have n : (∏ k, d (.inr k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nd _ (Finset.mem_univ _)
  have eq : (∏ k, f (.inr k)) = -1 := by simp [f,flipAt]
  rw [Finset.prod_mul_distrib,eq,mul_neg_one,mul_neg]
  exact neg_lt_zero.mpr (mul_self_pos.mpr n)

open ClaspThickeningSpec ClaspSpec Filter Set
open scoped Manifold Topology
variable {L : Level}

abbrev Idx (L : Level) := Fin L.S.dim ⊕ Fin L.S.dim
abbrev Trans (L : Level) := Idx L → ℝ
def pack (L : Level) : (Trans L × ℝ) ≃ₗ[ℝ] Box L :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin L.S.dim) (Fin L.S.dim) ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    (LinearEquiv.prodAssoc ℝ (Block L) (Block L) ℝ)

def triangular (A : Matrix ι ι ℝ) (s : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
  ((toLin' A).comp (LinearMap.fst _ _ _)).prod
    (s.comp (LinearMap.fst _ _ _) + LinearMap.snd _ _ _)

theorem tri_bij (A : Matrix ι ι ℝ) (s : (ι → ℝ) →ₗ[ℝ] ℝ) :
    Function.Bijective (triangular A s) ↔ A.det ≠ 0 := by
  rw [← nonsingular]
  constructor
  · intro h
    have sur : Function.Surjective (toLin' A) := by
      intro y
      obtain ⟨x,hx⟩ := h.2 (y,0)
      exact ⟨x.1,congrArg Prod.fst hx⟩
    exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  · intro h
    have inj : Function.Injective (triangular A s) := by
      rintro ⟨x,u⟩ ⟨y,v⟩ eq
      have e : x = y := h.1 (congrArg Prod.fst eq)
      subst y
      have k : s x + u = s x + v := congrArg Prod.snd eq
      rw [add_left_cancel k]
    exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem tri_form (T : ((ι → ℝ) × ℝ) ≃ₗ[ℝ] ((ι → ℝ) × ℝ))
    (fix : ∀ z, T (0,z) = (0,z)) :
    ∃ A : Matrix ι ι ℝ, ∃ s, T.toLinearMap = triangular A s ∧ A.det ≠ 0 := by
  let U := T.toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)
  let A := LinearMap.toMatrix' ((LinearMap.fst _ _ _).comp U)
  let s := (LinearMap.snd _ _ _).comp U
  have eq : T.toLinearMap = triangular A s := by
    apply LinearMap.ext
    rintro ⟨x,z⟩
    change T (x,z) = (toLin' A x, s x + z)
    simp only [A,toLin'_toMatrix']
    change T (x,z) = ((T (x,0)).1,(T (x,0)).2 + z)
    simpa [Prod.mk_add_mk,Prod.ext_iff,fix] using (T.map_add (x,0) (0,z))
  exact ⟨A,s,eq,(tri_bij _ _).mp (eq ▸ T.bijective : Function.Bijective (triangular A s))⟩

theorem tri_smooth (P : ℝ → Matrix ι ι ℝ)
    (hp : ∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) (s : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × (ι → ℝ) × ℝ =>
      triangular (P x.1) ((1 - smoothTransition x.1) • s) x.2) := by
  change ContDiff ℝ ∞ (fun x : ℝ × (ι → ℝ) × ℝ =>
    (P x.1 *ᵥ x.2.1, (1 - smoothTransition x.1) * s.toContinuousLinearMap x.2.1 + x.2.2))
  refine ContDiff.prodMk ?_ (by fun_prop)
  apply contDiff_pi.mpr
  intro i
  simp only [mulVec,dotProduct]
  exact ContDiff.sum fun j _ => ((hp i j).comp contDiff_fst).mul (by fun_prop)

theorem variable_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℝ → X →L[ℝ] X) (h : ContDiff ℝ ∞ (fun p : ℝ × X => B p.1 p.2))
    (r : X → ℝ) (hr : ContDiff ℝ ∞ r) (x : X) (hx : ∀ t, B t x = x) :
    HasFDerivAt (fun y => B (r y) y) (B (r x)) x := by
  let F := fun p : ℝ × X => B p.1 p.2
  let A := fderiv ℝ F (r x,x)
  have d : HasFDerivAt F A (r x,x) := (h.differentiable (by simp) _).hasFDerivAt
  have u := (hr.differentiable (by simp) x).hasFDerivAt
  have v := hasFDerivAt_id (𝕜 := ℝ) x
  have a := d.comp (f := fun y => (r y,x)) x (u.prodMk (hasFDerivAt_const x x))
  have b := d.comp (f := fun y => (r x,y)) x ((hasFDerivAt_const (r x) x).prodMk v)
  have e : A.comp ((fderiv ℝ r x).prod 0) = 0 := by
    rw [← a.fderiv]
    simp [Function.comp_def,F,hx]
  have f : A.comp ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) = B (r x) :=
    b.unique (B (r x)).hasFDerivAt
  have g := d.comp (f := fun y => (r y,y)) x (u.prodMk v)
  convert g using 1 <;> try rfl
  ext y
  have w := DFunLike.congr_fun e y
  have k := DFunLike.congr_fun f y
  change A (fderiv ℝ r x y,0) = 0 at w
  change A (0,y) = B (r x) y at k
  change B (r x) y = A (fderiv ℝ r x y,y)
  simpa [w,k] using (A.map_add (fderiv ℝ r x y,0) (0,y)).symm

theorem deform (A : Matrix ι ι ℝ) (s : (ι → ℝ) →ₗ[ℝ] ℝ)
    {d : ι → ℝ} (p : Join A (diagonal d)) :
    ∃ f : ((ι → ℝ) × ℝ) → ((ι → ℝ) × ℝ), ContDiff ℝ ∞ f ∧
      (∀ z, f (0,z) = (0,z) ∧ Function.Bijective (fderiv ℝ f (0,z))) ∧
      f =ᶠ[𝓝 (0,1)] triangular A s ∧
      f =ᶠ[𝓝 (0,0)] triangular (diagonal d) 0 := by
  obtain ⟨P,hp,b,a,c⟩ := p
  let B := fun t => (triangular (P t) ((1 - smoothTransition t) • s)).toContinuousLinearMap
  let r := fun x : (ι → ℝ) × ℝ => 2 - 3*x.2
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have fix : ∀ z t, B t (0,z) = (0,z) := by
    intro z t
    simp [B,triangular]
  refine ⟨fun x => B (r x) x,(tri_smooth P hp s).comp (hr.prodMk contDiff_id),
    fun z => ⟨fix z _,?_⟩,?_,?_⟩
  · rw [(variable_deriv B (tri_smooth P hp s) r hr (0,z) (fix z)).fderiv]
    exact (tri_bij _ _).mpr (b _)
  · filter_upwards [hr.continuous.continuousAt.eventually
      (gt_mem_nhds (show r (0,1) < 0 by norm_num [r]))] with x hx
    change r x < 0 at hx
    simp [B,a _ hx.le,smoothTransition.zero_of_nonpos hx.le]
  · filter_upwards [hr.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1 < r (0,0) by norm_num [r]))] with x hx
    change 1 < r x at hx
    simp [B,c _ hx.le,smoothTransition.one_of_one_le hx.le]

theorem block_diag {d : Trans L} {A : Matrix (Idx L) (Idx L) ℝ}
    (p : Join A (diagonal d)) :
    ∃ D E : Change L, LinearMap.det E.toLinearMap = ∏ i, d (.inr i) ∧
      ∀ x : Box L, pack L (triangular (diagonal d) 0 ((pack L).symm x)) =
        (D x.1,E x.2.1,x.2.2) := by
  obtain ⟨P,_,h,_,t⟩ := p
  have nd := h 1
  rw [t 1 le_rfl,det_diagonal,Finset.prod_ne_zero_iff] at nd
  have ok : ∀ j : Fin L.S.dim → Idx L, Function.Bijective (toLin' (diagonal (d ∘ j))) :=
    fun j => (nonsingular _).mpr (by
      rw [det_diagonal,Finset.prod_ne_zero_iff]
      exact fun i _ => nd _ (Finset.mem_univ _))
  refine ⟨LinearEquiv.ofBijective _ (ok Sum.inl),LinearEquiv.ofBijective _ (ok Sum.inr),?_,?_⟩
  · change LinearMap.det (toLin' (diagonal (d ∘ Sum.inr))) = _
    rw [LinearMap.det_toLin',det_diagonal]; rfl
  · rintro ⟨x,y,z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact (mulVec_diagonal d ((pack L).symm (x,y,z)).1 (.inl i)).trans
        (mulVec_diagonal (d ∘ Sum.inl) x i).symm
    · funext i
      exact (mulVec_diagonal d ((pack L).symm (x,y,z)).1 (.inr i)).trans
        (mulVec_diagonal (d ∘ Sum.inr) y i).symm
    · exact zero_add z

open Metric

theorem squeeze {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K U : Set X} (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : 0 ∈ K) (hu : ∀ x ∈ K, U ∈ 𝓝 x) :
    ∃ r : X → X, ContDiff ℝ ∞ r ∧ (∀ x, r x ∈ U) ∧ ∀ x ∈ K, r =ᶠ[𝓝 x] id := by
  obtain ⟨δ,hd,hs⟩ := hc.exists_thickening_subset_open isOpen_interior
    (show K ⊆ interior U from fun x hx => mem_interior_iff_mem_nhds.mpr (hu x hx))
  obtain ⟨g,hg,sm,b⟩ : ∃ g : X → ℝ, Function.support g = thickening δ K ∧
      ContDiff ℝ ∞ g ∧ range g ⊆ Icc 0 1 := isOpen_thickening.exists_contDiff_support_eq
  obtain ⟨a,ha,m⟩ := hc.exists_isMinOn ⟨0,h0⟩ sm.continuous.continuousOn
  have sub : K ⊆ thickening δ K := self_subset_thickening hd _
  have pos : 0 < g a := lt_of_le_of_ne (b (mem_range_self a)).1
    (Ne.symm (show a ∈ Function.support g by rw [hg]; exact sub ha))
  let p := fun x => 2 * g x / g a
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  refine ⟨fun x => smoothTransition (p x) • x, by fun_prop,fun x => interior_subset (hs ?_),?_⟩
  · by_cases h : x ∈ thickening δ K
    · simpa using hv.thickening δ h (sub h0) (smoothTransition.nonneg (p x))
        (sub_nonneg.mpr (smoothTransition.le_one (p x)))
        (show smoothTransition (p x) + (1 - smoothTransition (p x)) = 1 by ring)
    · rw [← hg,Function.mem_support,not_ne_iff] at h
      simpa [p,h] using sub h0
  · intro x hx
    have lt : 1 < p x := (lt_div_iff₀ pos).mpr (by linarith [show g a ≤ g x from m hx])
    filter_upwards [hp.continuous.continuousAt.eventually (lt_mem_nhds lt)] with y hy
    simp [smoothTransition.one_of_one_le (show 1 < p y from hy).le]

abbrev Slab := Icc (-1 : ℝ) 1

def line (L : Level) : ℝ →ₗ[ℝ] Box L :=
  (LinearMap.inr ℝ (Block L) (Block L × ℝ)).comp (LinearMap.inr ℝ (Block L) ℝ)

def Along (L : Level) (γ : ℝ → L.M) (e : Box L → L.M) (z : ℝ) : Prop :=
  e (axis L z) = γ z ∧ ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ e (axis L z) ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model e (axis L z))

theorem globalize {γ : ℝ → L.M} {e : Box L → L.M}
    (h : ∀ z ∈ Slab, ∀ᶠ t in 𝓝 z, Along L γ e t)
    (sm : ∀ z ∈ Slab, ∀ᶠ x in 𝓝 (axis L z), ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ e x) :
    ∃ g : Box L → L.M, ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ g ∧
      ∀ z ∈ Slab, Along L γ g z ∧ g =ᶠ[𝓝 (axis L z)] e := by
  obtain ⟨r,hr,b,c⟩ := squeeze (U := {x | ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ e x})
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image (line L).continuous_of_finiteDimensional)
    ((convex_Icc _ _).linear_image (line L))
    ⟨0,by constructor <;> norm_num,map_zero _⟩ (by rintro _ ⟨z,hz,rfl⟩; exact sm z hz)
  refine ⟨e ∘ r,fun x => (show ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ e (r x) from b x).comp x
    (hr.contMDiff x),?_⟩
  intro z hz
  have eq : e ∘ r =ᶠ[𝓝 (axis L z)] e := (c _ ⟨z,hz,rfl⟩).fun_comp e
  obtain ⟨a,he,d⟩ := (h z hz).self_of_nhds
  exact ⟨⟨eq.eq_of_nhds.trans a,he.congr_of_eventuallyEq eq,by rw [eq.mfderiv_eq]; exact d⟩,eq⟩

abbrev Auto (L : Level) := Box L ≃ₗ[ℝ] Box L

theorem axis_pack (L : Level) (z : ℝ) : (pack L).symm (axis L z) = (0,z) :=
  (pack L).symm_apply_eq.mpr rfl

theorem adjust (T : Auto L) (fix : ∀ z, T (axis L z) = axis L z)
    {A : Matrix (Idx L) (Idx L) ℝ} {s : Trans L →ₗ[ℝ] ℝ}
    (ht : (((pack L).trans T).trans (pack L).symm).toLinearMap = triangular A s)
    {d : Trans L} (p : Join A (diagonal d)) :
    ∃ (r : Box L → Box L) (D E : Change L), LinearMap.det E.toLinearMap = ∏ i, d (.inr i) ∧
      ContDiff ℝ ∞ r ∧ (∀ z, r (axis L z) = axis L z ∧
        Function.Bijective (fderiv ℝ r (axis L z))) ∧
      r =ᶠ[𝓝 (axis L 1)] id ∧
      (T ∘ r) =ᶠ[𝓝 (axis L 0)] fun x => (D x.1,E x.2.1,x.2.2) := by
  obtain ⟨D,E,det,k⟩ := block_diag p
  obtain ⟨f,hf,ax,h1,h0⟩ := deform A s p
  let U := (pack L).symm.toContinuousLinearEquiv
  let W := ((pack L).trans T.symm).toContinuousLinearEquiv
  have u : ∀ z, U (axis L z) = (0,z) := axis_pack L
  have w : ∀ z, W (0,z) = axis L z := fun z => T.symm_apply_eq.mpr (fix z).symm
  refine ⟨W ∘ f ∘ U,D,E,det,W.contDiff.comp (hf.comp U.contDiff),?_,?_,?_⟩
  · intro z
    constructor
    · simp only [Function.comp_apply,u,(ax z).1,w]
    · rw [fderiv_comp _ (W.differentiableAt) ((hf.comp U.contDiff).differentiable (by simp) _),
        fderiv_comp _ (hf.differentiable (by simp) _) U.differentiableAt,
        W.hasFDerivAt.fderiv,U.hasFDerivAt.fderiv,u]
      exact W.bijective.comp ((ax z).2.comp U.bijective)
  · have m : Tendsto U (𝓝 (axis L 1)) (𝓝 (0,1)) := u 1 ▸ U.continuous.continuousAt
    filter_upwards [m.eventually h1] with x hx
    change W (f (U x)) = x
    rw [hx,← ht]
    simp [U,W]
  · have m : Tendsto U (𝓝 (axis L 0)) (𝓝 (0,0)) := u 0 ▸ U.continuous.continuousAt
    filter_upwards [m.eventually h0] with x hx
    change T (T.symm (pack L (f (U x)))) = _
    rw [T.apply_symm_apply,hx]
    exact k x

theorem finish {γ : ℝ → L.M} {b₀ b₁ f : Box L → L.M}
    (T : Auto L) (fix : ∀ z, T (axis L z) = axis L z)
    (sm : ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ f)
    (ax : ∀ z ∈ Slab, Along L γ f z)
    (a : f =ᶠ[𝓝 (axis L 1)] b₁) (b : f =ᶠ[𝓝 (axis L 0)] b₀ ∘ T) :
    ∃ (e e' : Box L → L.M) (D E D' E' : Change L),
      Extension (L := L) γ b₀ b₁ e D E ∧ Extension (L := L) γ b₀ b₁ e' D' E' ∧
      LinearMap.det E.toLinearMap * LinearMap.det E'.toLinearMap < 0 := by
  obtain ⟨A,s,ht,nd⟩ := tri_form (((pack L).trans T).trans (pack L).symm) (by
    intro z
    change (pack L).symm (T (axis L z)) = _
    rw [fix,axis_pack])
  have aux : ∀ d : Trans L, Join A (diagonal d) →
      ∃ (e : Box L → L.M) (D E : Change L), Extension (L := L) γ b₀ b₁ e D E ∧
        LinearMap.det E.toLinearMap = ∏ i, d (.inr i) := by
    intro d p
    obtain ⟨r,D,E,det,hr,w,h1,h0⟩ := adjust T fix ht p
    refine ⟨f ∘ r,D,E,⟨sm.comp hr.contMDiff,?_,(h1.fun_comp f).trans a,?_⟩,det⟩
    · intro z hz
      obtain ⟨hz',_,hd⟩ := ax z hz
      refine ⟨by rw [Function.comp_apply,(w z).1,hz'],?_⟩
      rw [mfderiv_comp _ (sm.mdifferentiable (by simp) _) (hr.contMDiff.mdifferentiable (by simp) _),
        mfderiv_eq_fderiv]
      have q : Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model f (r (axis L z))) := by
        rw [(w z).1]; exact hd
      exact q.comp (w z).2
    · have m : Tendsto r (𝓝 (axis L 0)) (𝓝 (axis L 0)) := by
        simpa only [(w 0).1] using (hr.continuous.tendsto (axis L 0))
      exact (b.comp_tendsto m).trans (h0.fun_comp b₀)
  obtain ⟨d,d',p,q,sign⟩ := two_paths A nd ⟨0,lt_of_lt_of_le (by decide : 0 < 2) L.large⟩
  obtain ⟨e,D,E,h,k⟩ := aux d p
  obtain ⟨e',D',E',h',k'⟩ := aux d' q
  exact ⟨e,e',D,E,D',E',h,h',by rw [k,k']; exact sign⟩

abbrev chart (L : Level) (y : L.M) := extChartAt L.M.model y
abbrev Reg (L : Level) (f : Box L → L.M) (x : Box L) :=
  ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ f x ∧
  Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model f x)

theorem invertible_near {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : X →L[ℝ] Y} (h : Function.Bijective D) :
    ∀ᶠ B : X →L[ℝ] Y in 𝓝 D, Function.Bijective B := by
  have a : D.IsInvertible := ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv,rfl⟩
  exact a.eventually_nhds.mono fun _ b => b.bijective

theorem chart_nhds {y : L.M} (iy : y ∈ L.M.model.interior L.M) :
    range L.M.model ∈ 𝓝 (chart L y y) ∧ (chart L y).target ∈ 𝓝 (chart L y y) := by
  have r : range L.M.model ∈ 𝓝 (chart L y y) := mem_interior_iff_mem_nhds.mp iy
  refine ⟨r,?_⟩
  have u := extChartAt_target_mem_nhdsWithin (I := L.M.model) y
  rwa [nhdsWithin_eq_nhds.mpr r] at u

theorem decode {y : L.M}
    {F : Box L → V L} {x : Box L} (r : range L.M.model ∈ 𝓝 (F x)) (t : (chart L y).target ∈ 𝓝 (F x))
    (sm : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ F w)
    (d : Function.Bijective (fderiv ℝ F x)) :
    ∀ᶠ w in 𝓝 x, Reg L ((chart L y).symm ∘ F) w := by
  have m := sm.self_of_nhds.continuousAt
  filter_upwards [sm, m.eventually (eventually_mem_set.mpr t), m.eventually (eventually_eventually_nhds.mpr r),
    (sm.self_of_nhds.continuousAt_fderiv (by simp)).eventually (invertible_near d)] with w hw ht hr hd
  have g : ContMDiffAt 𝓘(ℝ,V L) L.M.model ∞ (chart L y).symm (F w) :=
    (contMDiffWithinAt_extChartAt_symm_range y ht).contMDiffAt hr
  refine ⟨g.comp w hw.contMDiffAt,?_⟩
  rw [mfderiv_comp _ (g.mdifferentiableAt (by simp)) (hw.contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  have k := isInvertible_mfderivWithin_extChartAt_symm ht
  rw [mfderivWithin_of_mem_nhds (s := range L.M.model) hr] at k
  exact k.bijective.comp hd

theorem encode {γ : ℝ → L.M} {b : Box L → L.M} {z : ℝ} (h : Germ (L := L) γ b z) :
    (∀ᶠ x in 𝓝 (axis L z), ContDiffAt ℝ ∞ (chart L (γ z) ∘ b) x ∧
      b x ∈ (chart L (γ z)).source) ∧
    Function.Bijective (fderiv ℝ (chart L (γ z) ∘ b) (axis L z)) := by
  have k := h.1.self_of_nhds
  have a : b (axis L z) ∈ (chart L (γ z)).source := by
    rw [show b (axis L z) = γ z from h.2.eq_of_nhds]
    exact mem_extChartAt_source _
  have g := contMDiffOn_extChartAt (I := L.M.model) (n := ∞) (x := γ z)
  rw [← extChartAt_source (I := L.M.model)] at g
  constructor
  · filter_upwards [h.1,k.1.continuousAt.eventually
      (extChartAt_source_mem_nhds' a)] with x hx ha
    exact ⟨contMDiffAt_iff_contDiffAt.mp
      (((g _ ha).contMDiffAt (extChartAt_source_mem_nhds' ha)).comp x hx.1), ha⟩
  · suffices Function.Bijective (mfderiv 𝓘(ℝ,Box L) 𝓘(ℝ,V L) (chart L (γ z) ∘ b) (axis L z)) by
      rw [mfderiv_eq_fderiv] at this; exact this
    rw [mfderiv_comp _
      (((g _ a).contMDiffAt (extChartAt_source_mem_nhds' a)).mdifferentiableAt (by simp))
      (k.1.mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt a).bijective.comp k.2

theorem extend_line (v : ℝ →L[ℝ] V L) (hv : Function.Injective v) :
    ∃ T : Box L ≃ₗ[ℝ] V L, ∀ z, T (axis L z) = v z := by
  let Q := LinearEquiv.ofFinrankEq (Box L) (V L) (R := ℝ) (by
    simp [Box,Block,V,Module.finrank_prod,L.dim]; omega)
  let U := LinearEquiv.ofInjective (Q.toLinearMap.comp (line L))
    (Q.injective.comp (show Function.Injective (line L) from fun x y h =>
      congrArg (fun w : Box L => w.2.2) h))
  let W := LinearEquiv.ofInjective v.toLinearMap hv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (U.symm.trans W)
  refine ⟨Q.trans g,fun z => ?_⟩
  have e := hg (U z)
  rw [LinearEquiv.trans_apply,U.symm_apply_apply] at e
  exact e.symm

theorem local_box {γ : ℝ → L.M} (sm : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ γ)
    (z : ℝ) (iy : γ z ∈ L.M.model.interior L.M)
    (inj : Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model γ z)) :
    ∃ b : Box L → L.M, Germ (L := L) γ b z := by
  let C := chart L (γ z)
  let g := C ∘ γ
  have nh := sm.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (I := L.M.model) (γ z))
  have cm := contMDiffOn_extChartAt (I := L.M.model) (x := γ z) (n := ∞)
  rw [← extChartAt_source (I := L.M.model)] at cm
  have hg : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ g t := by
    filter_upwards [nh] with t ht
    exact contMDiffAt_iff_contDiffAt.mp
      (((cm _ ht).contMDiffAt
        (extChartAt_source_mem_nhds' ht)).comp _ (sm _))
  have d : Function.Injective (fderiv ℝ g z) := by
    unfold g C chart
    suffices Function.Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V L) (extChartAt L.M.model (γ z) ∘ γ) z) by
      rw [mfderiv_eq_fderiv] at this; exact this
    rw [mfderiv_comp _ (mdifferentiableAt_extChartAt (mem_chart_source _ _))
      (sm.mdifferentiable (by simp) _)]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (γ z))).bijective.1.comp inj
  obtain ⟨T,ht⟩ := extend_line (L := L) _ d
  let Z := (line L).toContinuousLinearMap
  let H := T.toContinuousLinearEquiv
  let J := (ContinuousLinearMap.snd ℝ (Block L) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Block L) (Block L × ℝ))
  let F := fun w => g (J w) + H w - H (Z (J w))
  have eq : ∀ t, F (axis L t) = g t := fun t => add_sub_cancel_right _ _
  have df : fderiv ℝ F (axis L z) = (H : Box L →L[ℝ] V L) := by
    have k := (((hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (f := J) (axis L z) J.hasFDerivAt).add H.hasFDerivAt).sub
        ((H : Box L →L[ℝ] V L).comp (Z.comp J)).hasFDerivAt
    rw [show fderiv ℝ F (axis L z) = _ from k.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ g z (J w) + T w - T (axis L (J w)) = T w
    rw [ht,add_comm,add_sub_cancel_right]
  refine ⟨C.symm ∘ F,decode (F := F) (y := γ z) (by rw [eq]; exact (chart_nhds iy).1) (by rw [eq]; exact (chart_nhds iy).2) ?_ (by rw [df]; exact H.bijective),?_⟩
  · filter_upwards [(J.continuous.tendsto (axis L z)).eventually hg] with w hw
    exact ((hw.comp w J.contDiff.contDiffAt).add H.contDiff.contDiffAt).sub
      (H.contDiff.comp (Z.contDiff.comp J.contDiff)).contDiffAt
  · filter_upwards [nh] with t ht'
    simp only [Function.comp_apply,eq]
    exact C.left_inv ht'

theorem axis_ct (L : Level) : Continuous (axis L) := (line L).continuous_of_finiteDimensional

theorem germ_near {γ : ℝ → L.M} {b : Box L → L.M} {z : ℝ} (h : Germ (L := L) γ b z) :
    ∀ᶠ t in 𝓝 z, Germ (L := L) γ b t := by
  filter_upwards [(axis_ct L).continuousAt.eventually (eventually_eventually_nhds.mpr h.1),
    h.2.eventuallyEq_nhds] with t ht eq using ⟨ht,eq⟩

theorem germ_congr {γ : ℝ → L.M} {b c : Box L → L.M} {z : ℝ} (h : Germ (L := L) γ b z)
    (e : c =ᶠ[𝓝 (axis L z)] b) : Germ (L := L) γ c z := by
  refine ⟨?_,(e.comp_tendsto ((axis_ct L).tendsto z)).trans h.2⟩
  filter_upwards [h.1,e.eventuallyEq_nhds] with x hx ex
  exact ⟨hx.1.congr_of_eventuallyEq ex,by rw [ex.mfderiv_eq]; exact hx.2⟩

theorem reparam {γ : ℝ → L.M} {b : Box L → L.M} {z : ℝ} (h : Germ (L := L) γ b z)
    (T : Auto L) (fix : ∀ t, T (axis L t) = axis L t) : Germ (L := L) γ (b ∘ T) z := by
  have m : Tendsto T (𝓝 (axis L z)) (𝓝 (axis L z)) := by
    have u : Tendsto T (𝓝 (axis L z)) (𝓝 (T (axis L z))) := T.toContinuousLinearEquiv.continuous.tendsto _
    rwa [fix] at u
  refine ⟨?_,by simpa only [Function.comp_def,fix] using h.2⟩
  filter_upwards [m.eventually h.1] with x hx
  have sm : ContMDiffAt 𝓘(ℝ,Box L) 𝓘(ℝ,Box L) ∞ T x :=
    T.toContinuousLinearEquiv.contDiff.contMDiff _
  refine ⟨hx.1.comp x sm,?_⟩
  rw [mfderiv_comp _ (hx.1.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  change Function.Bijective ((mfderiv 𝓘(ℝ,Box L) L.M.model b (T x)) ∘
    (fderiv ℝ T.toContinuousLinearEquiv x))
  rw [T.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  exact hx.2.comp T.bijective

theorem align {γ : ℝ → L.M} {b c : Box L → L.M} {z : ℝ}
    (h : Germ (L := L) γ b z) (k : Germ (L := L) γ c z) :
    ∃ T : Auto L, (∀ t, T (axis L t) = axis L t) ∧
      fderiv ℝ (chart L (γ z) ∘ (b ∘ T)) (axis L z) =
        fderiv ℝ (chart L (γ z) ∘ c) (axis L z) := by
  let f := chart L (γ z) ∘ b
  let g := chart L (γ z) ∘ c
  let x := axis L z
  let F := LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (encode h).2
  let G := LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap (encode k).2
  let T := G.trans F.symm
  have df : DifferentiableAt ℝ f x := (encode h).1.self_of_nhds.1.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g x := (encode k).1.self_of_nhds.1.differentiableAt (by simp)
  let Z := (line L).toContinuousLinearMap
  have eq : f ∘ Z =ᶠ[𝓝 z] g ∘ Z := (h.2.trans k.2.symm).fun_comp (chart L (γ z))
  have a := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := Z) z df Z.differentiableAt,fderiv_comp (f := Z) z dg Z.differentiableAt] at a
  have fix : ∀ t, T (axis L t) = axis L t := by
    intro t
    apply F.symm_apply_eq.mpr
    rw [Z.hasFDerivAt.fderiv] at a
    exact (DFunLike.congr_fun a t).symm
  refine ⟨T,fix,?_⟩
  change fderiv ℝ (f ∘ T) x = fderiv ℝ g x
  have tx : T x = x := fix z
  rw [fderiv_comp (f := T) x (by rwa [tx] : DifferentiableAt ℝ f (T x))
    T.toContinuousLinearEquiv.differentiableAt,tx,
    show fderiv ℝ T x = _ from T.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext fun y => F.apply_symm_apply (G y)

theorem uniform_mix {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f g : X → Y} {x : X} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x)
    (eq : fderiv ℝ f x = fderiv ℝ g x) (d : Function.Bijective (fderiv ℝ g x)) :
    ∀ᶠ w in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, Function.Bijective
      (⇑(fderiv ℝ g w + t • (fderiv ℝ f w - fderiv ℝ g w))) := by
  let H := fun p : X × ℝ => fderiv ℝ g p.1 + p.2 • (fderiv ℝ f p.1 - fderiv ℝ g p.1)
  let U := {p | Function.Bijective ⇑(H p)}
  have k : {x} ×ˢ Icc (0:ℝ) 1 ⊆ interior U := by
    rintro ⟨w,t⟩ ⟨(rfl : w = x),ht⟩
    have c : ContinuousAt H (w,t) := by
      have u := a.continuousAt_fderiv (by simp)
      have v := b.continuousAt_fderiv (by simp)
      exact (v.comp continuousAt_fst).add (continuousAt_snd.smul
        ((u.comp continuousAt_fst).sub (v.comp continuousAt_fst)))
    exact mem_interior_iff_mem_nhds.mpr (c.eventually (invertible_near
      (show Function.Bijective ⇑(H (w,t)) by simpa [H,eq])))
  obtain ⟨u,v,hu,_,su,sv,s⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior k
  filter_upwards [hu.mem_nhds (su (mem_singleton x))] with y hy t ht
  exact (interior_subset (s (show (y,t) ∈ u ×ˢ v from ⟨hy,sv ht⟩)) : (y,t) ∈ U)

def stitch (L : Level) (y : L.M) (b c : Box L → L.M) (p : ℝ → ℝ) (x : Box L) : L.M :=
  if p x.2.2 = 1 then b x else if p x.2.2 = 0 then c x else
    let C := chart L y
    C.symm (C (c x) + p x.2.2 • (C (b x) - C (c x)))

theorem stitch_near {γ : ℝ → L.M} {b c : Box L → L.M} {z : ℝ}
    (iy : γ z ∈ L.M.model.interior L.M)
    (h : Germ (L := L) γ b z) (k : Germ (L := L) γ c z)
    (eq : fderiv ℝ (chart L (γ z) ∘ b) (axis L z) =
        fderiv ℝ (chart L (γ z) ∘ c) (axis L z)) :
    ∀ᶠ t in 𝓝 z, ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → (∀ u, p u ∈ Icc (0:ℝ) 1) →
      Germ (L := L) γ (stitch L (γ z) b c p) t := by
  let C := chart L (γ z)
  let f := C ∘ b
  let g := C ∘ c
  obtain ⟨a,_⟩ := encode h
  obtain ⟨u,d⟩ := encode k
  have mix := uniform_mix a.self_of_nhds.1 u.self_of_nhds.1 eq d
  have m : Tendsto g (𝓝 (axis L z)) (𝓝 (C (γ z))) := by
    have l : g (axis L z) = C (γ z) := congrArg C (show c (axis L z) = γ z from k.2.eq_of_nhds)
    rw [← l]; exact u.self_of_nhds.1.continuousAt
  obtain ⟨r,s⟩ := chart_nhds iy
  have src := (axis_ct L).tendsto z
  filter_upwards [src.eventually mix,src.eventually (eventually_eventually_nhds.mpr (a.and u)),
    (m.comp src).eventually (eventually_eventually_nhds.mpr r),
    (m.comp src).eventually (eventually_eventually_nhds.mpr s),
    germ_near h,germ_near k] with t ht smooth hr hs hb hc p hp bp
  let q := fun x : Box L => p x.2.2
  have hq : ContDiff ℝ ∞ q := hp.comp (contDiff_snd.comp contDiff_snd)
  let F := fun x => g x + q x • (f x - g x)
  have same : f ∘ axis L =ᶠ[𝓝 t] g ∘ axis L := (hb.2.trans hc.2.symm).fun_comp C
  have same' : F ∘ axis L =ᶠ[𝓝 t] g ∘ axis L := by
    filter_upwards [same] with w hw
    change f (axis L w) = g (axis L w) at hw
    simp [F,hw]
  have near : stitch L (γ z) b c p =ᶠ[𝓝 (axis L t)] C.symm ∘ F := by
    filter_upwards [smooth] with x hx
    unfold stitch
    change _ = C.symm (C (c x) + p x.2.2 • (C (b x) - C (c x)))
    split
    · next he => simp [he,C.left_inv hx.1.2]
    split
    · next he => simp [he,C.left_inv hx.2.2]
    · rfl
  apply germ_congr _ near
  constructor
  · have l : F (axis L t) = g (axis L t) := same'.eq_of_nhds
    refine decode (y := γ z) (F := F) (by rw [l]; exact hr) (by rw [l]; exact hs) ?_ ?_
    · filter_upwards [smooth] with x hx
      exact hx.2.1.add (hq.contDiffAt.smul (hx.1.1.sub hx.2.1))
    · have df : DifferentiableAt ℝ f (axis L t) := smooth.self_of_nhds.1.1.differentiableAt (by simp)
      have dg : DifferentiableAt ℝ g (axis L t) := smooth.self_of_nhds.2.1.differentiableAt (by simp)
      have v := dg.hasFDerivAt.add ((hq.differentiable (by simp) (axis L t)).hasFDerivAt.smul
        (df.hasFDerivAt.sub dg.hasFDerivAt))
      rw [show fderiv ℝ F (axis L t) = _ from v.fderiv]
      simp only [Pi.sub_apply,show f (axis L t) = g (axis L t) from same.eq_of_nhds,sub_self,
        ContinuousLinearMap.smulRight_zero,add_zero]
      exact ht _ (bp t)
  · filter_upwards [same',hc.2,(axis_ct L).continuousAt.eventually smooth] with w hw e he
    exact (congrArg C.symm hw).trans ((C.left_inv he.2.2).trans e)

theorem stitch_one {y : L.M} {b c : Box L → L.M} {p : ℝ → ℝ} {t : ℝ}
    (h : ∀ᶠ w in 𝓝 t, p w = 1) :
    stitch L y b c p =ᶠ[𝓝 (axis L t)] b := by
  have m : Tendsto (fun x : Box L => x.2.2) (𝓝 (axis L t)) (𝓝 t) :=
    (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [m.eventually h] with x hx using ite_eq_left hx

theorem stitch_zero {y : L.M} {b c : Box L → L.M} {p : ℝ → ℝ} {t : ℝ}
    (h : ∀ᶠ w in 𝓝 t, p w = 0) :
    stitch L y b c p =ᶠ[𝓝 (axis L t)] c := by
  have m : Tendsto (fun x : Box L => x.2.2) (𝓝 (axis L t)) (𝓝 t) :=
    (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [m.eventually h] with x hx
  simp [stitch,hx]

theorem extend_left {γ : ℝ → L.M} {b c : Box L → L.M} {a z : ℝ}
    (iy : γ z ∈ L.M.model.interior L.M) (az : a ≤ z) (hz : z < 1)
    (h : ∀ t ∈ Icc a z, Germ (L := L) γ b t)
    (k : ∀ t ∈ Icc z 1, Germ (L := L) γ c t) :
    ∃ f : Box L → L.M, (∀ t ∈ Icc a 1, Germ (L := L) γ f t) ∧
      f =ᶠ[𝓝 (axis L 1)] c := by
  have hb := h z ⟨az,le_rfl⟩
  have hc := k z ⟨le_rfl,hz.le⟩
  obtain ⟨T,fix,eq⟩ := align hb hc
  have u := stitch_near iy (reparam hb T fix) hc eq
  obtain ⟨l,r,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds u
  obtain ⟨hl,hr⟩ := Icc_mem_nhds_iff.mp mem
  let p := fun w => smoothTransition ((z-w)/(z-l))
  have pos : 0 < z-l := sub_pos.mpr hl
  have zero : ∀ t, z < t → ∀ᶠ w in 𝓝 t, p w = 0 := by
    intro t ht
    filter_upwards [lt_mem_nhds ht] with w hw
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hw)) pos.le)
  refine ⟨stitch L (γ z) (b ∘ T) c p,?_,stitch_zero (zero _ hz)⟩
  intro t ht
  by_cases e : z < t
  · exact germ_congr (k t ⟨e.le,ht.2⟩) (stitch_zero (zero _ e))
  by_cases f : t < l
  · apply germ_congr (reparam (h t ⟨ht.1,le_of_not_gt e⟩) T fix)
    apply stitch_one
    filter_upwards [gt_mem_nhds f] with w hw
    exact smoothTransition.one_of_one_le ((le_div_iff₀ pos).mpr (by linarith [show w < l from hw]))
  exact sub (show t ∈ Icc l r from ⟨le_of_not_gt f,(le_of_not_gt e).trans hr.le⟩)
    p (by unfold p; fun_prop) (fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)

theorem along_interval {γ : ℝ → L.M} {b₁ : Box L → L.M}
    (sm : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ γ)
    (iy : ∀ t, γ t ∈ L.M.model.interior L.M)
    (inj : ∀ z ∈ Slab, Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model γ z))
    (h1 : Germ (L := L) γ b₁ 1) :
    ∃ f : Box L → L.M, (∀ t ∈ Slab, Germ (L := L) γ f t) ∧
      f =ᶠ[𝓝 (axis L 1)] b₁ := by
  let U := fun b : Box L → L.M => {t : ℝ | Germ (L := L) γ b t ∧ (t = 1 → b = b₁)}
  have op : ∀ b, IsOpen (U b) := by
    intro b
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨h,k⟩
    by_cases e : z = 1
    · filter_upwards [germ_near h] with t ht using ⟨ht,fun _ => k e⟩
    · filter_upwards [germ_near h,eventually_ne_nhds e] with t ht ne using ⟨ht,fun he => (ne he).elim⟩
  let W := fun b => (Subtype.val : Slab → ℝ) ⁻¹' U b
  have cover : univ ⊆ ⋃ b, W b := by
    intro t _
    by_cases e : t.val = 1
    · exact mem_iUnion.mpr ⟨b₁,show Germ (L := L) γ b₁ t.val ∧ _ from
        ⟨e.symm ▸ h1,fun _ => rfl⟩⟩
    obtain ⟨b,hb⟩ := local_box sm t (iy _) (inj _ t.property)
    exact mem_iUnion.mpr ⟨b,hb,fun he => (e he).elim⟩
  obtain ⟨t,t0,mono,⟨m,hm⟩,pieces⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (by norm_num : (-1:ℝ) ≤ 1) (c := W) (fun b => (op b).preimage continuous_subtype_val) cover
  let P := fun n => ∃ f : Box L → L.M, (∀ z ∈ Icc (t n).val 1, Germ (L := L) γ f z) ∧
      f =ᶠ[𝓝 (axis L 1)] b₁
  have base : P m := by
    refine ⟨b₁,?_,EventuallyEq.rfl⟩
    rw [hm m le_rfl,Icc_self]
    simpa using h1
  have step : ∀ n, P (n+1) → P n := by
    rintro n ⟨c,hc,ec⟩
    obtain ⟨b,hb⟩ := pieces n
    have le : (t n).val ≤ (t (n+1)).val := mono (Nat.le_succ n)
    have ok : ∀ z ∈ Icc (t n).val (t (n+1)).val, z ∈ U b := by
      intro z hz
      exact hb (show (⟨z,(t n).property.1.trans hz.1,hz.2.trans (t (n+1)).property.2⟩ : Slab)
        ∈ Icc (t n) (t (n+1)) from hz)
    rcases (t (n+1)).property.2.eq_or_lt with e|e
    · rw [e] at ok le
      have eq := (ok 1 ⟨le,le_rfl⟩).2 rfl
      subst b
      exact ⟨b₁,fun z hz => (ok z hz).1,EventuallyEq.rfl⟩
    obtain ⟨f,hf,ef⟩ := extend_left (iy _) le e (fun z hz => (ok z hz).1) hc
    exact ⟨f,hf,ef.trans ec⟩
  have start : P 0 := Nat.decreasingInduction (motive := fun n _ => P n)
    (fun n _ => step n) base (Nat.zero_le m)
  unfold P at start
  rw [t0] at start
  exact start

open Metric

/-- Implant the stationary germ on both sides of zero, leaving height one unchanged. -/
theorem thicken : ClaspThickeningSpec.thicken := by
  intro L γ b₀ b₁ sm iy inj h₀ h₁
  obtain ⟨c,hc,ec⟩ := along_interval sm iy inj h₁
  have z0 : (0:ℝ) ∈ Slab := by constructor <;> norm_num
  have z1 : (1:ℝ) ∈ Slab := by constructor <;> norm_num
  obtain ⟨T,fix,eq⟩ := align h₀ (hc 0 z0)
  have u := stitch_near (iy 0) (reparam h₀ T fix) (hc 0 z0) eq
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨r,hr,small⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 1))
  let p : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have zero : ∀ t : ℝ, r < dist t 0 → ∀ᶠ w in 𝓝 t, p w = 0 := by
    intro t ht
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds ht)] with w hw using p.zero_of_le_dist (le_of_lt hw)
  let f := stitch L (γ 0) (b₀ ∘ T) c p
  have a : f =ᶠ[𝓝 (axis L 0)] b₀ ∘ T := stitch_one p.eventuallyEq_one
  have b : f =ᶠ[𝓝 (axis L 1)] b₁ := (stitch_zero
    (zero 1 (by simpa using (lt_min_iff.mp small).2))).trans ec
  have h : ∀ t ∈ Slab, Germ (L := L) γ f t := by
    intro t ht
    by_cases e : t ∈ ball (0:ℝ) δ
    · exact sub e p p.contDiff (fun _ => ⟨p.nonneg,p.le_one⟩)
    · exact germ_congr (hc t ht) (stitch_zero (zero t
        ((lt_min_iff.mp small).1.trans_le (le_of_not_gt e))))
  have along : ∀ z ∈ Slab, ∀ᶠ t in 𝓝 z, Along L γ f t := by
    intro z hz
    filter_upwards [germ_near (h z hz)] with t ht using ⟨ht.2.eq_of_nhds,ht.1.self_of_nhds⟩
  obtain ⟨g,hg,v⟩ := globalize along (fun z hz => (h z hz).1.mono fun _ hx => hx.1)
  exact finish T fix hg (fun t ht => (v t ht).1) ((v 1 z1).2.trans b) ((v 0 z0).2.trans a)

end IndexGeometry.TOP08.ClaspThickening

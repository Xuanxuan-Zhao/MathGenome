import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DolbeaultSquare
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Support.DolbeaultSquare
open Geometry Forms Filter Set Topology
set_option maxHeartbeats 1000000
variable {M : Manifold} {A : ComplexAtlas M} {E : SmoothBundle M ℂ} {p q : ℕ}

private theorem chartInv (a y : M) (hy : y ∈ (A.chart a).source) :
    (mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart a) y).IsInvertible := by
  let e : PartialDiffeomorph M.model 𝓘(ℝ, Space A.n) M (Space A.n) ∞ :=
    ⟨(A.chart a).toPartialEquiv, (A.chart a).open_source, (A.chart a).open_target,
      A.smooth a, A.inverseSmooth a⟩
  have h : IsLocalDiffeomorphAt M.model 𝓘(ℝ, Space A.n) ∞ (A.chart a) y := ⟨e,hy,fun _ _ => rfl⟩
  exact h.isInvertible_mfderiv (by simp)

private theorem chartField (a : M) (v : Space A.n) :
    VectorFieldOn M (A.chart a).source (fun y => chartVector A a y v) := by
  intro y hy
  let V : ∀ z : Space A.n, TangentSpace 𝓘(ℝ, Space A.n) z := fun _ => v
  have hv : ContMDiffAt 𝓘(ℝ, Space A.n)
      (𝓘(ℝ, Space A.n).prod 𝓘(ℝ, Space A.n)) ∞
      (fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, Space A.n) (Space A.n))) (A.chart a y) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hv.mpullback_vectorField_preimage
    ((A.smooth a).contMDiffAt ((A.chart a).open_source.mem_nhds hy))
    (chartInv a y hy) (by simp)).contMDiffWithinAt

private theorem coeffDiff (H : HolomorphicBundle A E) (α : BiForm E p q)
    (hα : SmoothBiForm A α) (a b₀ x : M) (ha : x ∈ (A.chart a).source) (hb : x ∈ H.patch b₀) (r : Fin E.rank) (v : Fin q → Space A.n)
    (u : Fin p → Space A.n) :
    ContDiffAt ℝ ∞ (coefficient H α a b₀ r v u) (A.chart a x) := by
  let c := A.chart a
  let s : Sec E := fun y => α y (chartVector A a y ∘ v) (chartVector A a y ∘ u)
  have hs : E.SectionOn c.source s := hα.1 _ c.open_source _ _
    (fun i => chartField a (v i)) (fun i => chartField a (u i))
  let b := Pi.basisFun ℂ (Fin E.rank)
  have hh : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => H.coord b₀ y (s y) r) x := by
    have hi (i : Fin E.rank) := (hs x i).contMDiffAt
      ((c.open_source.inter (E.opened x)).mem_nhds ⟨ha, E.covers x⟩)
    have hj (i : Fin E.rank) := (H.smooth b₀ x (b i) r).contMDiffAt
      (((H.opened b₀).inter (E.opened x)).mem_nhds ⟨hb, E.covers x⟩)
    have hsum : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => ∑ i, E.coord x y (s y) i * H.coord b₀ y ((E.coord x y).symm (b i)) r) x :=
      ContMDiffAt.sum fun i _ => ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x (hi i)).clm_apply (hj i)
    apply hsum.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    have eq := congrArg (fun w => H.coord b₀ y ((E.coord x y).symm w) r)
      (b.sum_repr (E.coord x y (s y)))
    simpa [map_sum, map_smul, Finset.sum_apply, b] using eq.symm
  have hc := (A.inverseSmooth a).contMDiffAt (c.open_target.mem_nhds (c.map_source (ha)))
  have ht : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => H.coord b₀ y (s y) r) (c.symm (c x)) := by
    rw [c.left_inv (ha)]
    exact hh
  exact contMDiffAt_iff_contDiffAt.mp (ht.comp _ hc)


theorem unique {H : HolomorphicBundle A E} {α : BiForm E p q} {β γ : BiForm E p (q+1)}
    (hb : Dolbeault H α β) (hg : Dolbeault H α γ) : β = γ := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply AlternatingMap.ext
  intro u
  let c := A.chart x
  let L : Tangent M x →L[ℝ] Space A.n := mfderiv M.model 𝓘(ℝ, Space A.n) c x
  have eval {k : ℕ} (a : BiForm E p k) (w : Fin k → Tangent M x) (r : Fin E.rank) :
      coefficient H a x x r (L ∘ w) (L ∘ u) (c x) = H.coord x x (a x w u) r := by
    have inv (z : Tangent M x) : chartVector A x x (L z) = z :=
      (chartInv x x (A.cover x)).inverse_apply_eq.mpr rfl
    have e := congrArg (fun y => H.coord x y (a y (chartVector A x y ∘ (L ∘ w)) (chartVector A x y ∘ (L ∘ u))) r) (c.left_inv (A.cover x))
    refine e.trans ?_
    rw [show chartVector A x x ∘ (L ∘ w) = w from funext fun i => inv _,
      show chartVector A x x ∘ (L ∘ u) = u from funext fun i => inv _]
  apply (H.coord x x).injective
  funext r
  rw [← eval β v r, ← eval γ v r, hb.2.2 x x x ⟨A.cover x,H.cover x⟩,
    hg.2.2 x x x ⟨A.cover x,H.cover x⟩]

section Calculus
variable {n : ℕ} {z : Space n} {f : Space n → ℂ}

private theorem antiSmooth (h : ContDiffAt ℝ ∞ f z) (v : Space n) :
    ContDiffAt ℝ ∞ (fun y => antiDerivative f y v) z := by
  have d := h.fderiv_right (m := ∞) (by simp)
  exact ((d.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _

private theorem antiSecond (h : ContDiffAt ℝ ∞ f z) (v w : Space n) :
    fderiv ℝ (fun y => antiDerivative f y v) z w =
    (fderiv ℝ (fderiv ℝ f) z w v +
      Complex.I * fderiv ℝ (fderiv ℝ f) z w (Complex.I • v)) / 2 := by
  have d := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dv (u : Space n) := d.clm_apply (differentiableAt_const u)
  unfold antiDerivative
  simp only [div_eq_inv_mul]
  erw [fderiv_const_mul ((dv v).add ((dv (Complex.I • v)).const_mul Complex.I)) (2:ℂ)⁻¹,
    fderiv_add (dv v) ((dv (Complex.I • v)).const_mul Complex.I),
    fderiv_const_mul (dv _), fderiv_clm_apply d (differentiableAt_const _),
    fderiv_clm_apply d (differentiableAt_const _)]
  simp [mul_add]

theorem antiCommute (h : ContDiffAt ℝ ∞ f z) (v w : Space n) :
    antiDerivative (fun y => antiDerivative f y v) z w =
    antiDerivative (fun y => antiDerivative f y w) z v := by
  have s := h.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [antiDerivative]
  conv_rhs => rw [antiDerivative]
  simp only [antiSecond h]
  rw [s w v, s w (Complex.I • v), s (Complex.I • w) v, s (Complex.I • w) (Complex.I • v)]
  ring

private theorem antiSum {k : ℕ} (g : Fin k → Space n → ℂ)
    (h : ∀ i, DifferentiableAt ℝ (g i) z) (w : Space n) :
    antiDerivative (fun y => ∑ i, (-1:ℂ)^i.val * g i y) z w =
    ∑ i, (-1:ℂ)^i.val * antiDerivative (g i) z w := by
  unfold antiDerivative
  rw [fderiv_fun_sum (A := fun i y => (-1:ℂ)^i.val * g i y)
    (fun i _ => (h i).const_mul _)]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (h i)]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem cancel (g : (Fin q → Space n) → Space n → ℂ)
    (h : ∀ v, ContDiffAt ℝ ∞ (g v) z) (v : Fin (q+2) → Space n) :
    (∑ i : Fin (q+2), (-1:ℂ)^i.val *
      antiDerivative (fun y => ∑ j : Fin (q+1), (-1:ℂ)^j.val *
        antiDerivative (g (j.removeNth (i.removeNth v))) y (i.removeNth v j)) z (v i)) = 0 := by
  have e (i : Fin (q+2)) := antiSum (z := z)
    (fun j : Fin (q+1) => fun y => antiDerivative (g (j.removeNth (i.removeNth v))) y
      (i.removeNth v j)) (fun j => (antiSmooth (h _) _).differentiableAt (by simp)) (v i)
  simp only [e, Finset.mul_sum]
  rw [Fin.sum_sum_eq_sum_triangle_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have e₁ : i.castSucc.succAbove j = j.succ := by simp [Fin.succAbove_of_le_castSucc, hj]
  have e₂ : j.predAbove i.castSucc = i := by simp [Fin.predAbove_of_le_castSucc, hj]
  have e₃ : j.succ.succAbove i = i.castSucc := by simp [Fin.succAbove_of_castSucc_lt, hj]
  rw [Fin.removeNth_removeNth_eq_swap v j i.castSucc, e₁, e₂]
  simp only [Fin.removeNth_apply, e₁, e₃, Fin.val_castSucc, Fin.val_succ]
  rw [antiCommute (h _) (v j.succ) (v i.castSucc)]
  ring
end Calculus

theorem zeroSmooth : SmoothBiForm A (0 : BiForm E p q) := by
  constructor
  · intro U _ X Y _ _ a i
    simp only [Pi.zero_apply, zero_apply, map_zero]
    exact contMDiffOn_const
  · intro x v u
    simp

theorem zeroSquare {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hb : Dolbeault H α β) : Dolbeault H β 0 := by
  refine ⟨hb.2.1, zeroSmooth, ?_⟩
  intro a b x hx r v u
  let c := A.chart a
  let g := fun w => coefficient H α a b r w u
  have e (w : Fin (q+1) → Space A.n) : coefficient H β a b r w u =ᶠ[𝓝 (c x)]
      fun y => ∑ j : Fin (q+1), (-1:ℂ)^j.val *
        antiDerivative (g (j.removeNth w)) y (w j) := by
    have h := c.continuousAt_symm (c.map_source hx.1)
    have h' : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ c.source ∩ H.patch b :=
      h.eventually ((c.open_source.inter (H.opened b)).eventually_mem
        (by rw [c.left_inv hx.1]; exact hx))
    filter_upwards [h', c.open_target.mem_nhds (c.map_source hx.1)] with y hy ht
    have he := hb.2.2 a b (c.symm y) hy r w u
    rw [show A.chart a (c.symm y) = y from c.right_inv ht] at he
    exact he
  have hz := cancel g (fun w => coeffDiff H α hb.1 a b x hx.1 hx.2 r w u) v
  conv_lhs => simp [coefficient]
  refine hz.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  unfold antiDerivative
  erw [← (e (i.removeNth v)).fderiv_eq (𝕜 := ℝ)]
  try rfl

section Algebra
variable {V W B C ι : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]

abbrev Two (V B : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup B] [Module ℝ B]
    (p q : ℕ) := AlternatingMap ℝ V (AlternatingMap ℝ V B (Fin p)) (Fin q)

def change (T : W →ₗ[ℝ] V) (L : B →ₗ[ℝ] C) (α : Two V B p q) : Two W C p q :=
  let F : AlternatingMap ℝ V B (Fin p) →ₗ[ℝ] AlternatingMap ℝ W C (Fin p) :=
    { toFun := fun f => L.compAlternatingMap (f.compLinearMap T)
      map_add' := by intro f g; ext u; exact map_add L _ _
      map_smul' := by intro c f; ext u; exact map_smul L _ _ }
  F.compAlternatingMap (α.compLinearMap T)

def collect (α : ι → Two V B p q) : Two V (ι → B) p q :=
  let F : (ι → AlternatingMap ℝ V B (Fin p)) →ₗ[ℝ] AlternatingMap ℝ V (ι → B) (Fin p) :=
    { toFun := fun f => AlternatingMap.pi f
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  F.compAlternatingMap (AlternatingMap.pi α)

def derive (D : V →ₗ[ℝ] B →ₗ[ℝ] C) (α : Two V B p q) : Two V C p (q+1) :=
  AlternatingMap.alternatizeUncurryFin
    (show V →ₗ[ℝ] Two V C p q from
      { toFun := fun w => change LinearMap.id (D w) α
        map_add' := by
          intro x y
          apply AlternatingMap.ext
          intro v
          apply AlternatingMap.ext
          intro u
          exact LinearMap.congr_fun (map_add D x y) _
        map_smul' := by
          intro c x
          apply AlternatingMap.ext
          intro v
          apply AlternatingMap.ext
          intro u
          exact LinearMap.congr_fun (map_smul D c x) _ })

theorem derive_eval (D : V →ₗ[ℝ] B →ₗ[ℝ] C) (α : Two V B p q)
    (v : Fin (q+1) → V) (u : Fin p → V) :
    derive D α v u = ∑ i : Fin (q+1), (-1:ℝ)^i.val • D (v i) (α (i.removeNth v) u) := by
  unfold derive
  rw [AlternatingMap.alternatizeUncurryFin_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl
end Algebra

/-- Extend the linear operator on differentiable functions for use with
`collect`. In `localExistence` every evaluation is on a smooth coefficient. -/
private theorem linearExtension {n : ℕ} (z : Space n) :
    ∃ D : (Space n → ℂ) →ₗ[ℝ] (Space n →L[ℝ] ℂ),
      ∀ f, DifferentiableAt ℝ f z → D f = fderiv ℝ f z := by
  let S : Submodule ℝ (Space n → ℂ) :=
    { carrier := {f | DifferentiableAt ℝ f z}
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c
      zero_mem' := differentiableAt_const _ }
  let L : S →ₗ[ℝ] (Space n →L[ℝ] ℂ) :=
    { toFun := fun f => fderiv ℝ f.val z
      map_add' := fun f g => fderiv_add (show DifferentiableAt ℝ f.val z from f.property)
        (show DifferentiableAt ℝ g.val z from g.property)
      map_smul' := fun c f => fderiv_const_smul (show DifferentiableAt ℝ f.val z from f.property) c }
  obtain ⟨D,h⟩ := L.exists_extend
  exact ⟨D, fun f hf => LinearMap.congr_fun h (⟨f,hf⟩ : S)⟩

def antiLinear {n : ℕ} (D : (Space n → ℂ) →ₗ[ℝ] (Space n →L[ℝ] ℂ)) :
    Space n →ₗ[ℝ] (Space n → ℂ) →ₗ[ℝ] ℂ where
  toFun w :=
    { toFun := fun f => (D f w + Complex.I * D f (Complex.I • w)) / 2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [Complex.real_smul]; ring }
  map_add' := by intro v w; ext f; simp [smul_add]; ring
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro f
    simp [smul_comm Complex.I c, Complex.real_smul]
    ring

def localForm (H : HolomorphicBundle A E) (α : BiForm E p q) (a b : M)
    (z : Space A.n) : Two (Space A.n) (Space E.rank) p q :=
  let y := (A.chart a).symm z
  letI := Module.restrictScalars ℝ ℂ (E.fiber y)
  change (mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart a) y).inverse.toLinearMap
    ((H.coord b y).toLinearMap.restrictScalars ℝ) (α y)

def rhs (H : HolomorphicBundle A E) (α : BiForm E p q) (a b x : M)
    (v : Fin (q+1) → Space A.n) (u : Fin p → Space A.n) (r : Fin E.rank) :=
  ∑ i : Fin (q+1), (-1:ℂ)^i.val *
    antiDerivative (coefficient H α a b r (i.removeNth v) u) (A.chart a x) (v i)

theorem localExistence (H : HolomorphicBundle A E) (α : BiForm E p q) (hα : SmoothBiForm A α)
    (a b x : M) (ha : x ∈ (A.chart a).source) (hb : x ∈ H.patch b) :
    ∃ t : Two (Space A.n) (Space E.rank) p (q+1), ∀ v u r, t v u r = rhs H α a b x v u r := by
  obtain ⟨D,hD⟩ := linearExtension (A.chart a x)
  let d : Space A.n →ₗ[ℝ] (Space A.n → Space E.rank) →ₗ[ℝ] Space E.rank :=
    { toFun := fun w => LinearMap.pi fun r =>
        (antiLinear D w).comp (LinearMap.pi fun z =>
          { toFun := fun f => f z r, map_add' := by intros; rfl, map_smul' := by intros; rfl })
      map_add' := by
        intro w w'
        apply LinearMap.ext
        intro f
        funext r
        exact LinearMap.congr_fun (map_add (antiLinear D) w w') (fun z => f z r)
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro f
        funext r
        exact LinearMap.congr_fun (map_smul (antiLinear D) c w) (fun z => f z r) }
  refine ⟨derive d (collect (localForm H α a b)), ?_⟩
  intro v u r
  rw [derive_eval, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := coefficient H α a b r (i.removeNth v) u
  change (-1:ℝ)^i.val • ((D f (v i) + Complex.I * D f (Complex.I • v i)) / 2) = _
  rw [hD f ((coeffDiff H α hα a b x ha hb r _ _).differentiableAt (by simp))]
  simp [Complex.real_smul, antiDerivative, f]

abbrev push (A : ComplexAtlas M) (a x : M) : Tangent M x →L[ℝ] Space A.n :=
  mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart a) x

theorem pointwiseExistence (H : HolomorphicBundle A E) (α : BiForm E p q) (hα : SmoothBiForm A α) :
    ∃ β : BiForm E p (q+1), ∀ x v u r,
      H.coord x x (β x v u) r = rhs H α x x x (push A x x ∘ v) (push A x x ∘ u) r := by
  choose t ht using fun x => localExistence H α hα x x x (A.cover x) (H.cover x)
  let : ∀ x, Module ℝ (E.fiber x) := fun x => Module.restrictScalars ℝ ℂ (E.fiber x)
  refine ⟨fun x => change (push A x x).toLinearMap
    ((H.coord x x).symm.toLinearMap.restrictScalars ℝ) (t x), ?_⟩
  intro x v u r
  change H.coord x x ((H.coord x x).symm (t x (push A x x ∘ v) (push A x x ∘ u))) r = _
  rw [LinearEquiv.apply_symm_apply, ht]

theorem antiProductSum {n k : ℕ} {z : Space n} (v : Space n)
    (f g : Fin k → Space n → ℂ)
    (hf : ∀ i, DifferentiableAt ℂ (f i) z)
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) :
    antiDerivative (fun y => ∑ i, f i y * g i y) z v =
      ∑ i, f i z * antiDerivative (g i) z v := by
  unfold antiDerivative
  rw [fderiv_fun_sum (A := fun i y => f i y * g i y)
    (fun i _ => ((hf i).restrictScalars ℝ).mul (hg i))]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [fderiv_mul ((hf i).restrictScalars ℝ) (hg i), (hf i).fderiv_restrictScalars ℝ]
  simp only [add_apply, smul_apply, smul_eq_mul, show ∀ v, (fderiv ℂ (f i) z).restrictScalars ℝ v = fderiv ℂ (f i) z v from fun _ => rfl, map_smul]
  linear_combination (g i z * fderiv ℂ (f i) z v / 2) * Complex.I_mul_I

def GraphAt (H : HolomorphicBundle A E) (α : BiForm E p q) (β : BiForm E p (q+1))
    (a b x : M) : Prop :=
  ∀ r v u, coefficient H β a b r v u (A.chart a x) = rhs H α a b x v u r

theorem changeFrame {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) {a b b' x : M} (ha : x ∈ (A.chart a).source)
    (hb : x ∈ H.patch b) (hb' : x ∈ H.patch b') (h : GraphAt H α β a b x) :
    GraphAt H α β a b' x := by
  intro r v u
  let c := A.chart a
  let e := Pi.basisFun ℂ (Fin E.rank)
  let f := fun i z => H.coord b' (c.symm z) ((H.coord b (c.symm z)).symm (e i)) r
  have hf (i) : DifferentiableAt ℂ (f i) (c x) := by
    apply (H.holomorphic b' b a (e i) r).differentiableAt
    apply inter_mem (c.open_target.mem_nhds (c.map_source ha))
    apply (c.continuousAt_symm (c.map_source ha)).preimage_mem_nhds
    apply ((H.opened b').inter (H.opened b)).mem_nhds
    rw [c.left_inv ha]
    exact ⟨hb',hb⟩
  have eq {k} (γ : BiForm E p k) (w : Fin k → Space A.n) :
      coefficient H γ a b' r w u = fun z => ∑ i, f i z * coefficient H γ a b i w u z := by
    funext z
    let y := c.symm z
    let s := γ y (chartVector A a y ∘ w) (chartVector A a y ∘ u)
    have he := congrArg (fun t => H.coord b' y ((H.coord b y).symm t) r)
      (e.sum_repr (H.coord b y s))
    simpa [map_sum, map_smul, Finset.sum_apply, e, coefficient, f, s, y, c, mul_comm] using he.symm
  rw [eq β v]
  unfold GraphAt at h
  simp only [h, rhs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq α (i.removeNth v), antiProductSum (v i) f (fun j => coefficient H α a b j (i.removeNth v) u)
    hf (fun j => (coeffDiff H α hα a b x ha hb j _ _).differentiableAt (by simp)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem transition (A : ComplexAtlas M) {a d x : M} (ha : x ∈ (A.chart a).source)
    (hd : x ∈ (A.chart d).source) :
    DifferentiableAt ℂ ((A.chart d) ∘ (A.chart a).symm) (A.chart a x) := by
  apply (A.holomorphic a d).differentiableAt
  apply inter_mem ((A.chart a).open_target.mem_nhds ((A.chart a).map_source ha))
  apply ((A.chart a).continuousAt_symm ((A.chart a).map_source ha)).preimage_mem_nhds
  apply (A.chart d).open_source.mem_nhds
  rwa [(A.chart a).left_inv ha]

theorem transitionPush (A : ComplexAtlas M) {a d x : M} (ha : x ∈ (A.chart a).source)
    (hd : x ∈ (A.chart d).source) (v : Tangent M x) :
    fderiv ℝ ((A.chart d) ∘ (A.chart a).symm) (A.chart a x) (push A a x v) =
      push A d x v := by
  have h := mdifferentiableAt_iff_differentiableAt.mpr ((transition A ha hd).restrictScalars ℝ)
  have hc := ((A.smooth a).contMDiffAt ((A.chart a).open_source.mem_nhds ha)).mdifferentiableAt
    (by simp)
  have he : ((A.chart d) ∘ (A.chart a).symm) ∘ A.chart a =ᶠ[𝓝 x] A.chart d := by
    filter_upwards [(A.chart a).open_source.mem_nhds ha] with y hy
    exact congrArg (A.chart d) ((A.chart a).left_inv hy)
  have eq := he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Space A.n))
  rw [mfderiv_comp _ h hc, mfderiv_eq_fderiv] at eq
  exact congrArg (fun T => @id (Space A.n) (T v)) eq

theorem pushJ (A : ComplexAtlas M) {a x : M} (ha : x ∈ (A.chart a).source) (v : Tangent M x) :
    push A a x (complexStructure A x v) = Complex.I • push A a x v := by
  have e : push A x x (complexStructure A x v) = Complex.I • push A x x v :=
    ((chartInv x x (A.cover x)).inverse_apply_eq.mp rfl).symm
  rw [← transitionPush A (A.cover x) ha, ← transitionPush A (A.cover x) ha v, e,
    (transition A (A.cover x) ha).fderiv_restrictScalars ℝ]
  simp

theorem vectorJ (A : ComplexAtlas M) {a x : M} (ha : x ∈ (A.chart a).source) (v : Space A.n) :
    chartVector A a x (Complex.I • v) = complexStructure A x (chartVector A a x v) := by
  apply (chartInv a x ha).inverse_apply_eq.mpr
  change Complex.I • v = push A a x _
  rw [pushJ A ha]
  exact congrArg (Complex.I • ·) ((chartInv a x ha).inverse_apply_eq.mp rfl)

theorem antiScale {n : ℕ} {z : Space n} {f g : Space n → ℂ}
    (h : DifferentiableAt ℝ f z) (c : ℂ) (e : g =ᶠ[𝓝 z] fun y => c * f y) (v : Space n) :
    antiDerivative g z v = c * antiDerivative f z v := by
  unfold antiDerivative
  rw [e.fderiv_eq, fderiv_const_mul h]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem antiI {n : ℕ} (f : Space n → ℂ) (z v : Space n) :
    antiDerivative f z (Complex.I • v) = -Complex.I * antiDerivative f z v := by
  unfold antiDerivative
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  linear_combination (fderiv ℝ f z (Complex.I • v) / 2) * Complex.I_mul_I

open Function in
theorem coeffType (H : HolomorphicBundle A E) (α : BiForm E p q) (hα : SmoothBiForm A α)
    (a b : M) (r : Fin E.rank) (v : Fin q → Space A.n) (u : Fin p → Space A.n)
    (z : Space A.n) (hz : z ∈ (A.chart a).target) :
    (∀ i, coefficient H α a b r (update v i (Complex.I • v i)) u z =
      -Complex.I * coefficient H α a b r v u z) ∧
    (∀ j, coefficient H α a b r v (update u j (Complex.I • u j)) z =
      Complex.I * coefficient H α a b r v u z) := by
  let x := (A.chart a).symm z
  have h := hα.2 x (chartVector A a x ∘ v) (chartVector A a x ∘ u)
  have he := vectorJ A ((A.chart a).map_target hz)
  constructor
  · intro i
    unfold coefficient
    dsimp only
    erw [comp_update, he, h.1 i, map_smul, Pi.smul_apply, smul_eq_mul]
  · intro i
    unfold coefficient
    dsimp only
    erw [comp_update, he, h.2 i, map_smul, Pi.smul_apply, smul_eq_mul]

open Function in
theorem rhsType (H : HolomorphicBundle A E) (α : BiForm E p q) (hα : SmoothBiForm A α)
    {a b x : M} (ha : x ∈ (A.chart a).source) (hb : x ∈ H.patch b)
    (v : Fin (q+1) → Space A.n) (u : Fin p → Space A.n) (r : Fin E.rank) :
    (∀ i, rhs H α a b x (update v i (Complex.I • v i)) u r =
      -Complex.I * rhs H α a b x v u r) ∧
    (∀ j, rhs H α a b x v (update u j (Complex.I • u j)) r =
      Complex.I * rhs H α a b x v u r) := by
  have hd (w) := (coeffDiff H α hα a b x ha hb r w u).differentiableAt (by simp)
  have ht := (A.chart a).open_target.mem_nhds ((A.chart a).map_source ha)
  constructor
  · intro i
    unfold rhs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst i
      rw [Fin.removeNth_update, update_self, antiI]
      ring
    rw [update_of_ne (Ne.symm e)]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    rw [Fin.removeNth_update_succAbove]
    have he := antiScale (hd (j.removeNth v)) (-Complex.I)
      (g := coefficient H α a b r (update (j.removeNth v) k (Complex.I • v (j.succAbove k))) u)
      (by filter_upwards [ht] with z hz; exact (coeffType H α hα a b r _ u z hz).1 k) (v j)
    rw [he]
    ring
  · intro i
    unfold rhs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := antiScale (hd (j.removeNth v)) Complex.I
      (g := coefficient H α a b r (j.removeNth v) (update u i (Complex.I • u i)))
      (by filter_upwards [ht] with z hz; exact (coeffType H α hα a b r _ u z hz).2 i) (v j)
    rw [he]
    ring

def Preferred (H : HolomorphicBundle A E) (α : BiForm E p q) (β : BiForm E p (q+1)) :=
  ∀ x v u r, H.coord x x (β x v u) r = rhs H α x x x (push A x x ∘ v) (push A x x ∘ u) r

open Function in
theorem preferredType {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) (h : Preferred H α β)
    (x : M) (v : Fin (q+1) → Tangent M x) (u : Fin p → Tangent M x) :
    (∀ i, β x (update v i (complexStructure A x (v i))) u = (-Complex.I) • β x v u) ∧
    (∀ j, β x v (update u j (complexStructure A x (u j))) = Complex.I • β x v u) := by
  have ht := rhsType H α hα (A.cover x) (H.cover x) (push A x x ∘ v) (push A x x ∘ u)
  constructor <;> intro i <;> apply (H.coord x x).injective <;> funext r <;>
    rw [map_smul, Pi.smul_apply, smul_eq_mul, h, h, comp_update, pushJ A (A.cover x)]
  · exact (ht r).1 i
  · exact (ht r).2 i
section Variation
variable {n k : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z}
abbrev SAlt (n k : ℕ) := AlternatingMap ℝ (Space n) ℂ (Fin k)
theorem evalSmooth (F : Z → SAlt n k) (V : Fin k → Z → Space n)
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => F y v) z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (V i) z) :
    ContDiffAt ℝ ∞ (fun y => F y (fun i => V i y)) z := by
  let e := Module.finBasis ℝ (Space n)
  let l := e.equivFun.toLinearMap.toContinuousLinearMap
  have he (y : Z) : F y (fun i => V i y) =
      ∑ r : Fin k → Fin (Module.finrank ℝ (Space n)),
        (∏ i, l (V i y) (r i)) • F y (fun i => e (r i)) := by
    have eq := (F y).toMultilinearMap.map_sum (fun i j => l (V i y) j • e j)
    have hx (i) : (∑ j, l (V i y) j • e j) = V i y := e.sum_equivFun _
    simp only [hx, MultilinearMap.map_smul_univ] at eq
    exact eq
  simp_rw [he]
  apply ContDiffAt.sum
  intro r _

  have hp : ContDiffAt ℝ ∞ (fun x => ∏ i, l (V i x) (r i)) z := by
    apply contDiffAt_prod
    intro i _
    exact contDiffAt_pi.mp (l.contDiff.contDiffAt.comp z (hv i)) (r i)
  exact hp.smul (h (fun i => e (r i)))

theorem splitDiff {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Z × Y → ℂ) (g : Z → Y)
    (hf : DifferentiableAt ℝ f (z,g z)) (hg : DifferentiableAt ℝ g z) (w : Z) :
    fderiv ℝ (fun y => f (y,g y)) z w =
      fderiv ℝ (fun y => f (y,g z)) z w + fderiv ℝ (fun y => f (z,g y)) z w := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk hg.hasFDerivAt
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (g z) z)
  have h₃ := (hasFDerivAt_const (𝕜 := ℝ) z z).prodMk hg.hasFDerivAt
  erw [(hf.hasFDerivAt.comp z h₁).fderiv, (hf.hasFDerivAt.comp z h₂).fderiv,
    (hf.hasFDerivAt.comp z h₃).fderiv]
  simp [← map_add]

theorem evalDiff (F : Z → SAlt n k) (V : Fin k → Z → Space n)
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => F y v) z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (V i) z) (w : Z) :
    fderiv ℝ (fun y => F y (fun i => V i y)) z w =
      fderiv ℝ (fun y => F y (fun i => V i z)) z w +
        ∑ i, F z (Function.update (fun j => V j z) i (fderiv ℝ (V i) z w)) := by
  have hf : ContDiffAt ℝ ∞ (fun y : Z × (Fin k → Space n) => F y.1 y.2)
      (z,fun i => V i z) := evalSmooth (Z := Z × (Fin k → Space n)) (fun y => F y.1) (fun i y => y.2 i)
        (fun v => (h v).comp (z,fun i => V i z) contDiffAt_fst) (fun i => contDiffAt_pi.mp contDiffAt_snd i)
  rw [splitDiff (fun y : Z × (Fin k → Space n) => F y.1 y.2) (fun y i => V i y)
    (hf.differentiableAt (by simp)) ((contDiffAt_pi' hv).differentiableAt (by simp))]
  congr 1
  let C : ContinuousAlternatingMap ℝ (Space n) ℂ (Fin k) :=
    { F z with cont := continuous_iff_continuousAt.mpr fun v =>
      (evalSmooth (Z := Fin k → Space n) (fun _ => F z) (fun i y => y i) (z := v) (fun _ => contDiffAt_const)
        (fun i => contDiffAt_pi.mp contDiffAt_id i)).continuousAt }
  have e := fderiv_continuousAlternatingMap_apply_apply (differentiableAt_const C)
    (fun i => (hv i).differentiableAt (by simp)) w
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, ContinuousAlternatingMap.coe_zero, zero_add] at e
  exact e
end Variation

section Slots
variable {n m : ℕ}
def leftAlt (t : Two (Space n) (Space m) p q) (r : Fin m) (u : Fin p → Space n) : SAlt n q :=
  (show AlternatingMap ℝ (Space n) (Space m) (Fin p) →ₗ[ℝ] ℂ from
    { toFun := fun f => f u r
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }).compAlternatingMap t

def rightAlt (t : Two (Space n) (Space m) p q) (r : Fin m) (v : Fin q → Space n) : SAlt n p :=
  (show Space m →ₗ[ℝ] ℂ from LinearMap.proj r).compAlternatingMap (t v)

theorem twoSmooth (F : Space n → Two (Space n) (Space m) p q) (r : Fin m)
    (V : Fin q → Space n → Space n) (U : Fin p → Space n → Space n)
    {z : Space n} (h : ∀ v u, ContDiffAt ℝ ∞ (fun y => F y v u r) z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (V i) z) (hu : ∀ i, ContDiffAt ℝ ∞ (U i) z) :
    ContDiffAt ℝ ∞ (fun y => F y (V · y) (U · y) r) z :=
  evalSmooth (fun y => leftAlt (F y) r (U · y)) V
    (fun v => evalSmooth (fun y => rightAlt (F y) r v) U (h v) hu) hv

theorem twoDiff (F : Space n → Two (Space n) (Space m) p q) (r : Fin m)
    (V : Fin q → Space n → Space n) (U : Fin p → Space n → Space n)
    {z : Space n} (h : ∀ v u, ContDiffAt ℝ ∞ (fun y => F y v u r) z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (V i) z) (hu : ∀ i, ContDiffAt ℝ ∞ (U i) z) (w : Space n) :
    fderiv ℝ (fun y => F y (V · y) (U · y) r) z w =
      fderiv ℝ (fun y => F y (V · z) (U · z) r) z w +
        (∑ j, F z (V · z) (Function.update (U · z) j (fderiv ℝ (U j) z w)) r) +
        ∑ i, F z (Function.update (V · z) i (fderiv ℝ (V i) z w)) (U · z) r := by
  have e := evalDiff (fun y => leftAlt (F y) r (U · y)) V
    (fun v => evalSmooth (fun y => rightAlt (F y) r v) U (h v) hu) hv w
  refine e.trans (congrArg (· + _) ?_)
  exact evalDiff (fun y => rightAlt (F y) r (V · z)) U (h _) hu w
end Slots

section Changes
open Function
variable {n : ℕ} {z : Space n} {T : Space n → Space n}

def velocity (T : Space n → Space n) (v y : Space n) := fderiv ℝ T y v

theorem smoothVelocity (h : ContDiffAt ℝ ∞ T z) (v : Space n) :
    ContDiffAt ℝ ∞ (velocity T v) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem accel (h : ContDiffAt ℝ ∞ T z) (v w : Space n) :
    fderiv ℝ (velocity T v) z w = fderiv ℝ (fderiv ℝ T) z w v := by
  unfold velocity
  rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)]
  simp

theorem accelI (h : ContDiffAt ℝ ∞ T z) (hc : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ T y)
    (v w : Space n) :
    fderiv ℝ (velocity T v) z (Complex.I • w) = Complex.I • fderiv ℝ (velocity T v) z w := by
  have hs := h.isSymmSndFDerivAt (by simp)
  have e : velocity T (Complex.I • w) =ᶠ[𝓝 z] Complex.I • velocity T w := by
    filter_upwards [hc] with y hy
    simp [velocity, hy.fderiv_restrictScalars ℝ]
  rw [accel h, accel h, hs (Complex.I • w) v, hs w v,
    ← accel h (Complex.I • w), ← accel h w, e.fderiv_eq,
    fderiv_const_smul ((smoothVelocity h w).differentiableAt (by simp)), smul_apply]

theorem antiCompose (hc : DifferentiableAt ℂ T z) {f : Space n → ℂ}
    (h : DifferentiableAt ℝ f (T z)) (w : Space n) :
    antiDerivative (f ∘ T) z w = antiDerivative f (T z) (velocity T w z) := by
  have e : fderiv ℝ T z (Complex.I • w) = Complex.I • fderiv ℝ T z w := by
    simp [hc.fderiv_restrictScalars ℝ]
  unfold antiDerivative velocity
  rw [fderiv_comp z h (hc.restrictScalars ℝ)]
  simp [e]

/-- Moving the holomorphic slots contributes zero to the antiholomorphic
derivative. Each moving antiholomorphic slot contributes one Hessian term. -/
theorem vary {m : ℕ} (F : Space n → Two (Space n) (Space m) p q) (r : Fin m)
    (h : ∀ v u, ContDiffAt ℝ ∞ (fun y => F y v u r) (T z))
    (ht : ContDiffAt ℝ ∞ T z) (hc : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ T y)
    (hJ : ∀ v u, (∀ i, F (T z) (update v i (Complex.I • v i)) u r =
      -Complex.I * F (T z) v u r) ∧ (∀ j, F (T z) v (update u j (Complex.I • u j)) r =
      Complex.I * F (T z) v u r))
    (v : Fin q → Space n) (u : Fin p → Space n) (w : Space n) :
    let V := velocity T ∘ v
    let U := velocity T ∘ u
    antiDerivative (fun y => F (T y) (V · y) (U · y) r) z w =
      antiDerivative (fun y => F y (V · z) (U · z) r) (T z) (velocity T w z) +
      ∑ i, F (T z) (update (V · z) i (fderiv ℝ (fderiv ℝ T) z w (v i))) (U · z) r := by
  intro V U
  have d := twoDiff (F ∘ T) r V U (fun v u => (h v u).comp z ht)
    (fun i => smoothVelocity ht (v i)) (fun i => smoothVelocity ht (u i))
  have hu (i) : F (T z) (V · z) (update (U · z) i (fderiv ℝ (U i) z (Complex.I • w))) r =
      Complex.I * F (T z) (V · z) (update (U · z) i (fderiv ℝ (U i) z w)) r := by
    have e := (hJ (V · z) (update (U · z) i (fderiv ℝ (U i) z w))).2 i
    simp only [update_self, update_idem] at e
    rw [show U i = velocity T (u i) from rfl, accelI ht hc]
    exact e
  have hv (i) : F (T z) (update (V · z) i (fderiv ℝ (V i) z (Complex.I • w))) (U · z) r =
      -Complex.I * F (T z) (update (V · z) i (fderiv ℝ (V i) z w)) (U · z) r := by
    have e := (hJ (update (V · z) i (fderiv ℝ (V i) z w)) (U · z)).1 i
    simp only [update_self, update_idem] at e
    rw [show V i = velocity T (v i) from rfl, accelI ht hc]
    exact e
  rw [← antiCompose hc.self_of_nhds ((h _ _).differentiableAt (by simp))]
  unfold antiDerivative
  simp only [comp_apply, comp_def] at d ⊢
  rw [d, d]
  simp only [hu, hv, ← Finset.mul_sum, show ∀ i, fderiv ℝ (V i) z w =
    fderiv ℝ (fderiv ℝ T) z w (v i) from fun i => accel ht _ _]
  simp only [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I]
  ring
end Changes

/-- The symmetric Hessian terms cancel in pairs under alternation. -/
theorem cancelSlots {n : ℕ} (f : SAlt n q) (L : Space n → Space n)
    (B : Space n → Space n → Space n) (hs : ∀ a b, B a b = B b a)
    (v : Fin (q+1) → Space n) :
    (∑ i : Fin (q+1), (-1:ℂ)^i.val *
      ∑ j, f (Function.update (L ∘ i.removeNth v) j (B (v i) (i.removeNth v j)))) = 0 := by
  cases q with
  | zero => simp
  | succ q =>
    have aux (w : Fin (q+1) → Space n) (j : Fin (q+1)) (x : Space n) :
        f (Function.update (L ∘ w) j x) = (-1:ℂ)^j.val *
          f (Matrix.vecCons x (L ∘ j.removeNth w)) := by
      rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth, ← Int.cast_smul_eq_zsmul ℂ]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
      rfl
    simp only [aux, Finset.mul_sum]
    rw [Fin.sum_sum_eq_sum_triangle_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ici] at hj
    have e₁ : i.castSucc.succAbove j = j.succ := by simp [Fin.succAbove_of_le_castSucc, hj]
    have e₂ : j.predAbove i.castSucc = i := by simp [Fin.predAbove_of_le_castSucc, hj]
    have e₃ : j.succ.succAbove i = i.castSucc := by simp [Fin.succAbove_of_castSucc_lt, hj]
    rw [Fin.removeNth_removeNth_eq_swap v j i.castSucc, e₁, e₂]
    simp only [Fin.removeNth_apply, e₁, e₃, Fin.val_castSucc, Fin.val_succ]
    rw [hs (v j.succ) (v i.castSucc)]
    ring

theorem pushInverse (A : ComplexAtlas M) {a x : M} (ha : x ∈ (A.chart a).source) (w : Space A.n) :
    push A a x (chartVector A a x w) = w :=
  ((chartInv a x ha).inverse_apply_eq.mp rfl).symm

theorem coeffChange (H : HolomorphicBundle A E) (α : BiForm E p q) {a d x : M} (b : M)
    (ha : x ∈ (A.chart a).source) (hd : x ∈ (A.chart d).source)
    (r : Fin E.rank) (v : Fin q → Space A.n) (u : Fin p → Space A.n) :
    let T := (A.chart d) ∘ (A.chart a).symm
    coefficient H α a b r v u (A.chart a x) =
      coefficient H α d b r (fun i => velocity T (v i) (A.chart a x))
        (fun i => velocity T (u i) (A.chart a x)) (A.chart d x) := by
  intro T
  have e (w) : chartVector A d x (velocity T w (A.chart a x)) = chartVector A a x w := by
    apply (chartInv d x hd).inverse_apply_eq.mpr
    have h := transitionPush A ha hd (chartVector A a x w)
    rw [pushInverse A ha] at h
    exact h
  unfold coefficient
  dsimp only
  rw [(A.chart a).left_inv ha, (A.chart d).left_inv hd]
  simp only [Function.comp_def, e]

theorem changeChart {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) {a b d x : M} (ha : x ∈ (A.chart a).source)
    (hd : x ∈ (A.chart d).source) (hb : x ∈ H.patch b) (h : GraphAt H α β d b x) :
    GraphAt H α β a b x := by
  intro r v u
  let c := A.chart a
  let T := (A.chart d) ∘ c.symm
  let z := c x
  have ez : T z = A.chart d x := congrArg (A.chart d) (c.left_inv ha)
  have ht : ContDiffAt ℝ ∞ T z := by
    apply contMDiffAt_iff_contDiffAt.mp
    have hdx : c.symm z ∈ (A.chart d).source := by unfold z; rwa [c.left_inv ha]
    exact ((A.smooth d).contMDiffAt ((A.chart d).open_source.mem_nhds hdx)).comp z
      ((A.inverseSmooth a).contMDiffAt (c.open_target.mem_nhds (c.map_source ha)))
  have he : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ c.symm y ∈ (A.chart d).source := by
    refine (c.open_target.eventually_mem (c.map_source ha)).and ?_
    apply (c.continuousAt_symm (c.map_source ha)).eventually
    apply (A.chart d).open_source.eventually_mem
    rwa [c.left_inv ha]
  have hc : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ T y := by
    filter_upwards [he] with y hy
    have h' := transition A (c.map_target hy.1) hy.2
    rw [show A.chart a (c.symm y) = y from c.right_inv hy.1] at h'
    exact h'
  let L := fun w => velocity T w z
  let F := localForm H α d b
  let B := fun w t => fderiv ℝ (fderiv ℝ T) z w t
  have hf (w t) : ContDiffAt ℝ ∞ (fun y => F y w t r) (T z) := by
    rw [ez]
    exact coeffDiff H α hα d b x hd hb r w t
  have eq (w : Fin q → Space A.n) :
      coefficient H α a b r w u =ᶠ[𝓝 z] fun y => F (T y)
        (fun i => velocity T (w i) y) (fun j => velocity T (u j) y) r := by
    filter_upwards [he] with y hy
    have e := coeffChange H α b (c.map_target hy.1) hy.2 r w u
    rw [show A.chart a (c.symm y) = y from c.right_inv hy.1] at e
    exact e
  have hv (w : Fin q → Space A.n) (t : Space A.n) :
      antiDerivative (coefficient H α a b r w u) z t =
        antiDerivative (coefficient H α d b r (L ∘ w) (L ∘ u)) (A.chart d x) (L t) +
          ∑ i, leftAlt (F (T z)) r (L ∘ u) (Function.update (L ∘ w) i (B t (w i))) := by
    have hz : T z ∈ (A.chart d).target := ez.symm ▸ (A.chart d).map_source hd
    have hv' := vary F r hf ht hc (fun v u => coeffType H α hα d b r v u _ hz) w u t
    rw [← ez]
    unfold antiDerivative
    rw [(eq w).fderiv_eq]
    exact hv'
  rw [coeffChange H β b ha hd, h]
  change rhs H α d b x (L ∘ v) (L ∘ u) r = _
  unfold rhs
  change _ = ∑ i : Fin (q+1), (-1:ℂ)^i.val *
    antiDerivative (coefficient H α a b r (i.removeNth v) u) z (v i)
  simp only [hv, mul_add, Finset.sum_add_distrib]
  rw [cancelSlots (leftAlt (F (T z)) r (L ∘ u)) L B
    (ht.isSymmSndFDerivAt (by simp)) v, add_zero]
  rfl

theorem graphAll {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) (h : Preferred H α β) (a b x : M)
    (hx : x ∈ (A.chart a).source ∩ H.patch b) : GraphAt H α β a b x := by
  apply changeFrame hα hx.1 (H.cover x) hx.2
  apply changeChart hα hx.1 (A.cover x) (H.cover x)
  intro r v u
  unfold coefficient
  dsimp only
  rw [(A.chart x).left_inv (A.cover x), h]
  simp only [Function.comp_def, pushInverse A (A.cover x)]

theorem outputCoeff {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) (h : Preferred H α β) (x : M) (r : Fin E.rank)
    (v : Fin (q+1) → Space A.n) (u : Fin p → Space A.n) :
    ContDiffAt ℝ ∞ (coefficient H β x x r v u) (A.chart x x) := by
  let c := A.chart x
  let g := fun z => ∑ i : Fin (q+1), (-1:ℂ)^i.val *
    antiDerivative (coefficient H α x x r (i.removeNth v) u) z (v i)
  have hg : ContDiffAt ℝ ∞ g (c x) :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul
      (antiSmooth (coeffDiff H α hα x x x (A.cover x) (H.cover x) r (i.removeNth v) u) (v i))
  apply hg.congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ H.patch x := by
    apply (c.continuousAt_symm (c.map_source (A.cover x))).eventually
    apply (H.opened x).eventually_mem
    rw [c.left_inv (A.cover x)]
    exact H.cover x
  filter_upwards [he,c.open_target.mem_nhds (c.map_source (A.cover x))] with y hy ht
  have e := graphAll hα h x x (c.symm y) ⟨c.map_target ht,hy⟩ r v u
  unfold rhs at e
  rw [show A.chart x (c.symm y) = y from c.right_inv ht] at e
  exact e

def localField (A : ComplexAtlas M) (x : M) (X : TangentField M) (z : Space A.n) :=
  let y := (A.chart x).symm z
  push A x y (X y)

theorem fieldSmooth (A : ComplexAtlas M) {U : Set M} (ho : IsOpen U) {x : M}
    (hx : x ∈ U) {X : TangentField M} (hX : VectorFieldOn M U X) :
    ContDiffAt ℝ ∞ (localField A x X) (A.chart x x) := by
  let c := A.chart x
  have hs := (A.smooth x).contMDiffAt (c.open_source.mem_nhds (A.cover x))
  have ht := hs.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  have h₁ := ht.comp x (hX.contMDiffAt (ho.mem_nhds hx))
  have h₂ := (contMDiff_snd_tangentBundle_modelSpace (Space A.n) 𝓘(ℝ, Space A.n)
    (n := ∞)).contMDiffAt.comp x h₁
  have he : ContMDiffAt M.model 𝓘(ℝ, Space A.n) ∞ (fun y => push A x y (X y)) x := h₂
  have he' : ContMDiffAt M.model 𝓘(ℝ, Space A.n) ∞ (fun y => push A x y (X y))
      (c.symm (c x)) := by rw [c.left_inv (A.cover x)]; exact he
  exact contMDiffAt_iff_contDiffAt.mp (he'.comp _ ((A.inverseSmooth x).contMDiffAt
    (c.open_target.mem_nhds (c.map_source (A.cover x)))))

theorem outputSmooth {H : HolomorphicBundle A E} {α : BiForm E p q} {β : BiForm E p (q+1)}
    (hα : SmoothBiForm A α) (h : Preferred H α β) : SmoothBiForm A β := by
  refine ⟨?_, preferredType hα h⟩
  intro U ho X Y hX hY a r x hx
  let c := A.chart x
  let V := fun i => localField A x (X i)
  let W := fun i => localField A x (Y i)
  let s : Sec E := fun y => β y (X · y) (Y · y)
  have hs (i : Fin E.rank) : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
      (fun y => H.coord x y (s y) i) x := by
    have ht := twoSmooth (localForm H β x x) i V W (z := c x)
      (fun v u => outputCoeff hα h x i v u)
      (fun j => fieldSmooth A ho hx.1 (hX j)) (fun j => fieldSmooth A ho hx.1 (hY j))
    have he := (contMDiffAt_iff_contDiffAt.mpr ht).comp x
      ((A.smooth x).contMDiffAt (c.open_source.mem_nhds (A.cover x)))
    apply he.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds (A.cover x)] with y hy
    change H.coord x y (s y) i =
      coefficient H β x x i (V · (c y)) (W · (c y)) (c y)
    have inv (w : Tangent M y) : chartVector A x y (push A x y w) = w :=
      (chartInv x y hy).inverse_apply_eq.mpr rfl
    simp only [coefficient, V, W, localField, c, Function.comp_def, s]
    erw [(A.chart x).left_inv hy]
    simp only [inv]
  let e := Pi.basisFun ℂ (Fin E.rank)
  have hi (i) := (H.inverseSmooth x a (e i) r).contMDiffAt
    (((H.opened x).inter (E.opened a)).mem_nhds ⟨H.cover x,hx.2⟩)
  have hsum : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => ∑ i, H.coord x y (s y) i *
      E.coord a y ((H.coord x y).symm (e i)) r) x :=
    ContMDiffAt.sum fun i _ => ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x
      (hs i)).clm_apply (hi i)
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  have eq := congrArg (fun w => E.coord a y ((H.coord x y).symm w) r)
    (e.sum_repr (H.coord x y (s y)))
  simpa [map_sum, map_smul, Finset.sum_apply, e, s] using eq.symm

theorem square : Specs.IndexGeometry.GEO12.dolbeaultSquareType := by
  intro M _ A E H p q α hα
  obtain ⟨β,h⟩ := pointwiseExistence H α hα
  have hb : Dolbeault H α β :=
    ⟨hα, outputSmooth (H := H) hα h, graphAll (H := H) hα h⟩
  exact ⟨β, ⟨hb, zeroSquare hb⟩, fun γ hg => unique hg.1 hb⟩

end IndexGeometry.GEO12.Support.DolbeaultSquare

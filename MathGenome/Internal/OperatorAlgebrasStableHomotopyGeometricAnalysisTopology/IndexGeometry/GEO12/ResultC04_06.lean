import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Isothermal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HolomorphicFrame
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

noncomputable section
open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open Filter Set
namespace IndexGeometry.GEO12.Hopf
open Geometry MapEnergy Isothermal Transport.Native
variable {M N : Manifold} {g : RiemannianMetric M} {h : RiemannianMetric N}
  {u : M → N} {e : Chart M} {x : M} {n : M.dim = 2} {o : Orientation M} {p : M}

def param (he : Coordinates M n g (some o) p e) : PartialDiffeomorph M.model 𝓘(ℝ, Plane) M Plane ∞ :=
  ⟨e.toPartialEquiv, e.open_source, e.open_target, he.2.2.1, he.2.2.2.1⟩

def jac (e : Chart M) (x : M) : Tangent M x →L[ℝ] Plane :=
  mfderiv M.model 𝓘(ℝ, Plane) e x

lemma jac_inv (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) :
    (jac e x).IsInvertible :=
  ((param he).isLocalDiffeomorphAt M.model 𝓘(ℝ, Plane) ∞ hx).isInvertible_mfderiv (by simp)

lemma jac_axis (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) (i : Fin 2) :
    jac e x (axis e i x) = Pi.single i 1 :=
  ((jac_inv he hx).inverse_apply_eq.mp rfl).symm

lemma expand (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) (v : Tangent M x) :
    jac e x v 0 • axis e 0 x + jac e x v 1 • axis e 1 x = v := by
  have hi : Function.Injective (jac e x) := by
    obtain ⟨L,hL⟩ := jac_inv he hx
    rw [← hL]
    exact L.injective
  apply hi
  rw [map_add, map_smul, map_smul, jac_axis he hx, jac_axis he hx]
  ext i
  fin_cases i <;> simp

def scaled (g : RiemannianMetric M) (h : RiemannianMetric N) (u : M → N) (x : M) :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ v w : Tangent M x,
    h.g (u x) (differential u x v) (differential u x w) = r * g.g x v w

lemma metric_axes (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ g.g x (axis e 0 x) (axis e 0 x) = r ∧
      g.g x (axis e 1 x) (axis e 1 x) = r ∧ g.g x (axis e 0 x) (axis e 1 x) = 0 := by
  obtain ⟨r,_,hr⟩ := he.2.2.2.2
  obtain ⟨hp,hd,_⟩ := hr x hx
  refine ⟨r x,hp,?_⟩
  change ∀ v w, g.g x v w = r x * ∑ i, jac e x v i * jac e x w i at hd
  simp [hd, jac_axis he hx, Pi.single_apply]

lemma zero_iff (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) :
    coefficient h u e x = 0 ↔ scaled g h u x := by
  obtain ⟨r,hr,h₀,h₁,h₂⟩ := metric_axes he hx
  rw [Complex.ext_iff]
  simp only [coefficient, partialU, Complex.zero_re, Complex.zero_im, div_eq_zero_iff,
    sub_eq_zero, neg_eq_zero, show (4 : ℝ) ≠ 0 by norm_num, show (2 : ℝ) ≠ 0 by norm_num,
    or_false]
  constructor
  · rintro ⟨ha,hb⟩
    let X := differential u x (axis e 0 x)
    have hn : 0 ≤ h.g (u x) X X := by
      by_cases H : X = 0
      · simp [H]
      exact (h.positive _ _ H).le
    refine ⟨_,div_nonneg hn hr.le,fun v w => ?_⟩
    have hc := h.symm (u x) (differential u x (axis e 1 x)) (differential u x (axis e 0 x))
    have hd := g.symm x (axis e 1 x) (axis e 0 x)
    dsimp [X]
    rw [← expand he hx v, ← expand he hx w]
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hc, hd, ha, hb, h₀, h₁, h₂]
    field_simp
    ring
  · rintro ⟨s,_,hs⟩
    simp [hs,h₀,h₁,h₂]

lemma vanishing (n : M.dim = 2) (hi : ∀ x : M, x ∈ M.model.interior M)
    (o : Orientation M) (g : RiemannianMetric M) (h : RiemannianMetric N) (u : M → N) :
    (∀ e, (∃ p, Coordinates M n g (some o) p e) → ∀ x ∈ e.source,
      coefficient h u e x = 0) ↔ weaklyConformal g h u := by
  constructor
  · intro H x
    obtain ⟨e,he⟩ := Support.Isothermal.exists_coordinates M n g (some o) x (hi x)
    exact (zero_iff he he.1).mp (H e ⟨x,he⟩ x he.1)
  · rintro H e ⟨p,he⟩ x hx
    exact (zero_iff he hx).mpr (H x)


lemma positive_scale (H : scaled g h u x) (hd : differential u x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v w : Tangent M x,
      h.g (u x) (differential u x v) (differential u x w) = r * g.g x v w := by
  obtain ⟨r,hr,hs⟩ := H
  refine ⟨r,hr.lt_of_ne ?_,hs⟩
  rintro rfl
  apply hd
  ext1 v
  change differential u x v = 0
  by_contra hn
  have hp := h.positive _ _ hn
  rw [hs, zero_mul] at hp
  exact lt_irrefl _ hp

def proj (h : RiemannianMetric N) (u : M → N) (x : M) :
    Tangent N (u x) →ₗ[ℝ] Tangent N (u x) where
  toFun := normalPart h u x
  map_add' := by
    intro a b
    simp only [normalPart, map_add, LinearMap.add_apply, mul_add, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r a
    simp only [normalPart, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_sub, Finset.smul_sum, mul_left_comm _ r, mul_smul]

lemma minimal_of_harmonic (H : scaled g h u x) (hd : differential u x ≠ 0)
    (ht : tension g h u x = 0) : regularMinimal h u x := by
  obtain ⟨r,hr,hs⟩ := positive_scale H hd
  constructor
  · intro v w he
    by_contra hn
    have hp := mul_pos hr (g.positive x _ (sub_ne_zero.mpr hn))
    rw [← hs, map_sub, he, sub_self, map_zero] at hp
    exact lt_irrefl _ hp
  have hg : inducedGram h u x = r • gram g x (basis x) := by
    ext i j
    exact hs _ _
  have hi : (inducedGram h u x)⁻¹ = r⁻¹ • (gram g x (basis x))⁻¹ := by
    let := invertibleOfNonzero hr.ne'
    rw [hg, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (gramPositive g x (basis x)).det_pos.ne'),
      invOf_eq_inv]
  have hz (v : Tangent M x) : proj h u x (differential u x v) = 0 := by
    have hv : sharp g x (fun w => g.g x v w) = v := by
      apply metric_ext g x
      intro i
      rw [sharp_basis, g.symm x v]
    have he := congrArg (differential u x) hv
    simp only [sharp, map_sum, map_smul] at he
    change normalPart h u x _ = 0
    unfold normalPart
    simp only [hi, Matrix.smul_apply, smul_eq_mul, hs, mul_mul_mul_comm r⁻¹ _ r,
      inv_mul_cancel₀ hr.ne', one_mul, he, sub_self]
  have he := congrArg (proj h u x) ht
  simp only [tension, mapHessian, map_sum, map_smul, map_sub, hz, sub_zero, map_zero] at he
  unfold meanCurvatureVector
  simp only [hi, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  exact (congrArg (r⁻¹ • ·) he).trans (smul_zero _)


@[simp] lemma xy_complex (q : Plane) : xy (complexCoord q) = q := by
  ext i
  fin_cases i <;> rfl

lemma uz_zero (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    {a : N} (ha : u x ∈ (extChartAt N.model a).source) :
    uz u e a x = 0 ↔ differential u x = 0 := by
  constructor
  · intro H
    have hh (i : Fin N.dim) := Complex.ext_iff.mp (congrFun H i)
    simp only [uz, Pi.zero_apply, Complex.zero_re, Complex.zero_im, div_eq_zero_iff,
      neg_eq_zero, show (2 : ℝ) ≠ 0 by norm_num, or_false] at hh
    have inj (v : Tangent N (u x)) (hv : components a (u x) v = 0) : v = 0 := by
      have hL := isInvertible_mfderiv_extChartAt (I := N.model) (x := a) ha
      obtain ⟨L,hL⟩ := hL
      apply L.injective
      rw [map_zero]
      change L.toContinuousLinearMap v = 0
      rw [hL]
      exact hv
    have h0 := inj (partialU u e 0 x) (funext fun i => (hh i).1)
    have h1 := inj (partialU u e 1 x) (funext fun i => (hh i).2)
    unfold partialU at h0 h1
    ext1 v
    change differential u x v = 0
    rw [← expand he hx v, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero]
  · intro H
    funext i
    have h0 : components a (u x) 0 = 0 := map_zero (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) (u x))
    apply Complex.ext <;> simp [uz, partialU, H, h0]

def dichotomy (u : M → N) (x : M) : Prop :=
  (∀ᶠ y in 𝓝 x, differential u y = 0) ∨ (∀ᶠ y in 𝓝[≠] x, differential u y ≠ 0)

lemma zeros (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hf : framed u e x) : dichotomy u x := by
  obtain ⟨s,G,v,hs,hz,_,hv,hG⟩ := hf
  let t := fun y => complexCoord (e y)
  have hc : Continuous complexCoord := by
    have heq : complexCoord = fun q : Plane => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
      funext q
      apply Complex.ext <;> simp [complexCoord]
    rw [heq]
    fun_prop
  have ht : Tendsto t (𝓝 x) (𝓝 (t x)) := hc.continuousAt.comp (e.continuousAt hx)
  have hz' : ∀ᶠ y in 𝓝 x, differential u y = 0 ↔ v (t y) = 0 := by
    filter_upwards [ht.eventually (hs.eventually_mem hz), e.open_source.eventually_mem hx] with y hy hey
    obtain ⟨_,ha,hunit,hu⟩ := hG (t y) hy
    have eq : e.symm (xy (t y)) = y := by simp [t,e.left_inv hey]
    rw [eq] at ha hu
    rw [← uz_zero he hey ha, hu, ← Matrix.mulVec_zero (G (t y)),
      (Matrix.mulVec_injective_of_isUnit hunit).eq_iff, Matrix.mulVec_zero]
  rcases (hv.analyticOnNhd hs _ hz).eventually_eq_zero_or_eventually_ne_zero with H|H
  · exact Or.inl ((hz'.and (ht.eventually H)).mono fun _ h => h.1.mpr h.2)
  · right
    rw [eventually_nhdsWithin_iff] at H ⊢
    filter_upwards [hz', ht.eventually H, e.open_source.eventually_mem hx] with y hy hn hey hne
    apply mt hy.mp
    apply hn
    intro eq
    apply hne
    apply e.injOn hey hx
    simpa only [t, xy_complex] using congrArg xy eq


lemma constant_near (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hu : Smooth M N u) (hz : ∀ᶠ y in 𝓝 x, differential u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  let c := extChartAt N.model (u x)
  let F : Plane → Model N := c ∘ u ∘ e.symm
  have ht := e.map_source hx
  have hct : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt ht).tendsto
  have ha : ∀ᶠ z in 𝓝 (e x), u (e.symm z) ∈ c.source :=
    (hu.continuous.continuousAt.tendsto.comp hct).eventually
      ((isOpen_extChartAt_source _).eventually_mem (mem_extChartAt_source _))
  have hb : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℝ F z ∧ fderiv ℝ F z = 0 := by
    filter_upwards [ha, hct.eventually hz, e.open_target.eventually_mem ht] with z hc hd hez
    have h1 := (he.2.2.2.1.contMDiffAt (e.open_target.mem_nhds hez)).mdifferentiableAt (by simp)
    have h2 := hu.mdifferentiable (by simp) (e.symm z)
    have h3 : MDifferentiableAt N.model 𝓘(ℝ, Model N) c (u (e.symm z)) :=
      mdifferentiableAt_extChartAt (by simpa [c] using hc)
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp (h3.comp z (h2.comp z h1)), ?_⟩
    ext1 v
    have H := mfderiv_comp_apply z h3 (h2.comp z h1) v
    unfold differential at hd
    rw [mfderiv_comp_apply z h2 h1 v, hd, zero_apply, map_zero, mfderiv_eq_fderiv] at H
    exact H
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hb
  have hF : ∀ {a b}, a ∈ Metric.ball (e x) r → b ∈ Metric.ball (e x) r → F a = F b := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected
    (show DifferentiableOn ℝ F (Metric.ball (e x) r) from
      fun _ hy => (hs hy).1.differentiableWithinAt)
    (fun _ hy => (hs hy).2)
  filter_upwards [(e.continuousAt hx).tendsto.eventually
      (Eventually.and (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)) ha),
      e.open_source.eventually_mem hx] with y hy hey
  have hcy := hy.2
  rw [e.left_inv hey] at hcy
  apply c.injOn hcy (mem_extChartAt_source _)
  simpa only [F, Function.comp_apply, e.left_inv hey, e.left_inv hx] using
    hF hy.1 (Metric.mem_ball_self hr)

lemma propagate (hu : Smooth M N u) (hd : ∀ y, dichotomy u y)
    (hl : ∀ z, (∀ᶠ y in 𝓝 z, differential u y = 0) → ∀ᶠ y in 𝓝 z, u y = u z)
    (hn : ∃ y ∈ connectedComponent x, u y ≠ u x) :
    ∀ᶠ y in 𝓝[≠] x, differential u y ≠ 0 := by
  let S := {z | (∀ᶠ y in 𝓝 z, differential u y = 0) ∧ u z = u x}
  have hc : IsClopen S := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨hz,he⟩
      filter_upwards [eventually_eventually_nhds.mpr hz, hl z hz] with y hy h
      exact ⟨hy,h.trans he⟩
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      by_cases he : u z = u x
      · have h := (hd z).resolve_left (fun h => hz ⟨h,he⟩)
        rw [eventually_nhdsWithin_iff] at h
        filter_upwards [h] with y hy
        by_cases h' : y = z
        · exact h'.symm ▸ hz
        exact fun hS => hy h' hS.1.self_of_nhds
      · filter_upwards [hu.continuous.continuousAt.eventually_ne he] with y hy
        exact fun hS => hy hS.2
  apply (hd x).resolve_left
  intro hz
  obtain ⟨y,hy,hn⟩ := hn
  exact hn (hc.connectedComponent_subset (show x ∈ S from ⟨hz,rfl⟩) hy).2


open TensorCalculus

lemma frozen_covector (h : RiemannianMetric N) (a : N) (v w : Tangent N a) (i : Fin N.dim) :
    covectorD h (extend a v) (coframe a i) a w =
      -coframe a i a (leviCivita h (extend a w) a v) := by
  have ho := isOpen_extChartAt_source (I := N.model) a
  have ha := mem_extChartAt_source (I := N.model) a
  have H := covectorD_eval h ho ha (coframe_smooth i) (extend_smooth a v) (extend_smooth a w)
  have he : (fun y => coframe a i y (extend a w y)) =ᶠ[𝓝 a]
      (fun _ => components a a w i) := by
    filter_upwards [ho.mem_nhds ha] with y hy
    have hi := isInvertible_mfderiv_extChartAt (I := N.model) hy
    have heq : components a y (extend a w y) = components a a w :=
      (hi.inverse_apply_eq.mp rfl).symm
    exact congrFun heq i
  unfold dualD nabla at H
  simp only [extend_self] at H
  rw [d_congr he] at H
  have h0 : d (fun _ : N => components a a w i) a v = 0 := by
    simp only [d, mfderiv_const]
    rfl
  rwa [h0,zero_sub] at H

lemma pullback_eq {U : Set M} (hu : Smooth M N u) (ho : IsOpen U) (hx : x ∈ U)
    {S : MapEnergy.Along u} (hs : AlongOn u U S) (X : TangentField M) :
    pullbackDerivative h u S x (X x) = alongD u h X S x := by
  let a := u x
  let c : M → Model N := fun y => components a (u y) (S y)
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x :=
    mdifferentiableAt_pi_space.mpr fun i => coeff_diff hu ho hx hs i
  let b := mfderiv M.model 𝓘(ℝ, Model N) c x (X x)
  let L := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a
  have hi : L.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source a)
  have he : L (L.inverse b) = b := (hi.inverse_apply_eq.mp rfl).symm
  apply coframe_ext
  intro i
  have hd : d (coeff u S a i) x (X x) = b i := by
    let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (c x) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ c) x (X x) = _
    rw [mfderiv_comp_apply x hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have he' : coframe a i a (L.inverse b) = b i := congrFun he i
  rw [coframe_alongD, frozen_covector, sub_neg_eq_add, hd]
  unfold pullbackDerivative
  rw [map_add, he']
  rfl


lemma tension_induced (hi : Isometric h g u) (x : M) :
    tension g h u x = meanCurvatureVector h u x := by
  have hg : inducedGram h u x = gram g x (basis x) := by
    ext i j
    exact hi.2 _ _ _
  have hn (z : Tangent N (u x)) :
      MapEnergy.normalPart h u x z = TensorCalculus.normalPart h g u x z := by
    unfold MapEnergy.normalPart TensorCalculus.normalPart Transport.norPart Transport.tanPart
    simp only [hg, sharp, map_sum, map_smul]
    rfl
  unfold tension meanCurvatureVector
  rw [hg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  let X := coordField x i
  let Y := coordField x j
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hX : VectorFieldOn M _ X := extend_smooth x (basis x i)
  have hY : VectorFieldOn M _ Y := extend_smooth x (basis x j)
  have hs := along_push hi.1.1 ho hY
  have hp := pullback_eq (h := h) hi.1.1 ho hx hs X
  have he : X x = basis x i := extend_self _ _
  rw [he] at hp
  have H := normalPart_split h g hi (nabla g X Y x) (second_normal h g hi ho hx hX hY)
  have eq : mfderiv M.model N.model u x (nabla g X Y x) + secondForm h g u X Y x =
      alongD u h X (push u Y) x := by
    change _ + (_ - mfderiv M.model N.model u x (nabla g X Y x)) = _
    abel
  rw [eq] at H
  change pullbackDerivative h u (push u Y) x (basis x i) -
    differential u x (leviCivita g Y x (basis x i)) =
    MapEnergy.normalPart h u x (pullbackDerivative h u (push u Y) x (basis x i))
  rw [hp, hn, H]
  change _ = _ - differential u x (leviCivita g Y x (X x))
  rw [he]

lemma converse (n : M.dim = 2) (hw : weaklyConformal g h u) (hm : minimalImmersion h u) :
    harmonic g h u := by
  obtain ⟨G,hi⟩ := induced M N u h hm.1
  choose r _ hr using hw
  have he (x : M) (v w : Tangent M x) : G.g x v w = r x * g.g x v w :=
    (hi.2 x v w).symm.trans (hr x v w)
  let i : Fin M.dim := Fin.cast n.symm 0
  have hp (x : M) := g.positive x _ ((basis x).ne_zero i)
  have hq (x : M) : 0 < r x := by
    have H := G.positive x _ ((basis x).ne_zero i)
    rw [he] at H
    exact pos_of_mul_pos_left H (hp x).le
  have hc : ConformalOn g G univ r := by
    refine ⟨isOpen_univ,?_,fun x _ => ⟨hq x,he x⟩⟩
    intro x _
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx := mem_extChartAt_source (I := M.model) x
    have hv := extend_smooth x (basis x i)
    have H (A : RiemannianMetric M) :=
      (A.smooth _ ho _ _ hv hv).contMDiffAt (ho.mem_nhds hx)
    have hd := (H G).div₀ (H g) (by simpa only [extend_self] using (hp x).ne')
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    have hn := (H g).continuousAt.eventually_ne
      (show g.g x (extend x (basis x i) x) (extend x (basis x i) x) ≠ 0 by
        simpa only [extend_self] using (hp x).ne')
    filter_upwards [hn] with y hy
    rw [Pi.div_apply, he, mul_div_cancel_right₀ _ hy]
  refine ⟨hm.1.1, fun x => ?_⟩
  have H := Support.Isothermal.tension_eq n g G univ r hc h u x (mem_univ x)
  rw [tension_induced hi, hm.2 x] at H
  exact (smul_eq_zero.mp H.symm).resolve_left (inv_ne_zero (hq x).ne')


lemma branched (n : M.dim = 2) (hi : ∀ x : M, x ∈ M.model.interior M)
    (o : Orientation M) (hu : harmonic g h u)
    (hf : ∀ e, (∃ p, Coordinates M n g (some o) p e) → ∀ x ∈ e.source, framed u e x)
    (hw : weaklyConformal g h u) (x : M) (hn : ∃ y ∈ connectedComponent x, u y ≠ u x) :
    (differential u x ≠ 0 → regularMinimal h u x) ∧
    ∀ᶠ y in 𝓝[≠] x, regularMinimal h u y := by
  have hd (z : M) : dichotomy u z := by
    obtain ⟨e,he⟩ := Support.Isothermal.exists_coordinates M n g (some o) z (hi z)
    exact zeros he he.1 (hf e ⟨z,he⟩ z he.1)
  have hl (z : M) (hz : ∀ᶠ y in 𝓝 z, differential u y = 0) : ∀ᶠ y in 𝓝 z, u y = u z := by
    obtain ⟨e,he⟩ := Support.Isothermal.exists_coordinates M n g (some o) z (hi z)
    exact constant_near he he.1 hu.1 hz
  exact ⟨fun H => minimal_of_harmonic (hw x) H (hu.2 x),
    (propagate hu.1 hd hl hn).mono fun y hy => minimal_of_harmonic (hw y) hy (hu.2 y)⟩


variable {f : Chart M} {q : M}

lemma oriented (he : Coordinates M n g (some o) p e) (hf : Coordinates M n g (some o) q f)
    (hx : x ∈ e.source) (hy : x ∈ f.source) :
    0 < (Matrix.of fun i j : Fin 2 => jac f x (axis e j x) i).det := by
  let A (c : Chart M) := Matrix.of fun i j : Fin 2 => jac c x (basis x (Fin.cast n.symm j)) i
  let T := Matrix.of fun i j : Fin 2 => jac f x (axis e j x) i
  have hA (c : Chart M) {z : M} (hc : Coordinates M n g (some o) z c) (hz : x ∈ c.source) :
      0 < o.sign x (basis x) * (A c).det := by
    obtain ⟨_,_,H⟩ := hc.2.2.2.2
    exact (H x hz).2.2 o rfl
  have eq : A f = T * A e := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have H := congrArg (fun v => jac f x v i) (expand he hx (basis x (Fin.cast n.symm j)))
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at H
    simpa only [A,T,Matrix.of_apply,mul_comm] using H.symm
  have H := hA f hf hy
  rw [eq,Matrix.det_mul,mul_left_comm] at H
  exact pos_of_mul_pos_left H (hA e he hx).le

lemma rotation {a b c d : ℝ} (hd : 0 < a*d - c*b) (hl : a*a+b*b = c*c+d*d)
    (ho : a*c+b*d = 0) : c = -b ∧ d = a := by
  have H : (a*d-c*b)^2 = (a*a+b*b)^2 := by
    linear_combination -(a*a+b*b)*hl - (a*c+b*d)*ho
  have h := (sq_eq_sq₀ hd.le (by nlinarith)).mp H
  constructor <;> nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]

lemma cr_axes (he : Coordinates M n g (some o) p e) (hf : Coordinates M n g (some o) q f)
    (hx : x ∈ e.source) (hy : x ∈ f.source) :
    jac f x (axis e 1 x) 0 = -jac f x (axis e 0 x) 1 ∧
    jac f x (axis e 1 x) 1 = jac f x (axis e 0 x) 0 := by
  have hd := oriented he hf hx hy
  rw [Matrix.det_fin_two] at hd
  obtain ⟨_,_,h0,h1,h2⟩ := metric_axes he hx
  obtain ⟨r,_,hr⟩ := hf.2.2.2.2
  obtain ⟨hp,hg,_⟩ := hr x hy
  change ∀ v w, g.g x v w = r x * ∑ i, jac f x v i * jac f x w i at hg
  have H := h0.trans h1.symm
  simp only [hg, Fin.sum_univ_two] at H h2
  exact rotation hd (mul_left_cancel₀ hp.ne' H) ((mul_eq_zero.mp h2).resolve_left hp.ne')

set_option maxHeartbeats 800000 in
lemma change_coeff (he : Coordinates M n g (some o) p e) (hf : Coordinates M n g (some o) q f)
    (hx : x ∈ e.source) (hy : x ∈ f.source) :
    coefficient h u e x = coefficient h u f x * complexCoord (jac f x (axis e 0 x)) ^ 2 := by
  obtain ⟨ha,hb⟩ := cr_axes he hf hx hy
  have H := h.symm (u x) (partialU u f 1 x) (partialU u f 0 x)
  unfold partialU at H
  unfold coefficient partialU
  dsimp only
  conv_lhs =>
    rw [← expand hf hy (axis e 0 x), ← expand hf hy (axis e 1 x), ha, hb]
  apply Complex.ext <;>
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, H,
      complexCoord, sq, Complex.mul_re, Complex.mul_im] <;> ring

def toC : Plane →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := complexCoord
    map_add' := by intros; rfl
    map_smul' := by intros; apply Complex.ext <;> simp [complexCoord] }

def fromC : ℂ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := xy
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> simp [xy] }

lemma chart_deriv (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    {b : M → ℂ} (hb : MDifferentiableAt M.model 𝓘(ℝ, ℂ) b x) :
    let F := fun z => b (e.symm (xy z))
    DifferentiableAt ℝ F (complexCoord (e x)) ∧
      ∀ v : Tangent M x, fderiv ℝ F (complexCoord (e x)) (complexCoord (jac e x v)) =
        mfderiv M.model 𝓘(ℝ, ℂ) b x v := by
  let F := fun z => b (e.symm (xy z))
  have ha := (he.2.2.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) (b ∘ e.symm) (e x) := by
    apply MDifferentiableAt.comp _ _ ((he.2.2.2.1.contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp))
    rwa [e.left_inv hx]
  have hF : DifferentiableAt ℝ F (complexCoord (e x)) := by
    have H : DifferentiableAt ℝ (b ∘ e.symm) (fromC (complexCoord (e x))) := by
      change DifferentiableAt ℝ _ (xy _)
      rw [xy_complex]
      exact mdifferentiableAt_iff_differentiableAt.mp hB
    exact H.comp _ fromC.differentiable.differentiableAt
  refine ⟨hF,fun v => ?_⟩
  have heq : F ∘ toC ∘ e =ᶠ[𝓝 x] b := by
    filter_upwards [e.open_source.eventually_mem hx] with y hy
    change b (e.symm (xy (complexCoord (e y)))) = b y
    rw [xy_complex, e.left_inv hy]
  have hc : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) toC (e x) :=
    toC.differentiable.differentiableAt.mdifferentiableAt
  have hF' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F ((toC ∘ e) x) := hF.mdifferentiableAt
  have H := mfderiv_comp_apply x hF' (hc.comp x ha) v
  rw [heq.mfderiv_eq, mfderiv_comp_apply x hc ha v, mfderiv_eq_fderiv, mfderiv_eq_fderiv, toC.fderiv] at H
  exact H.symm

lemma axes_deriv (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    {b : M → ℂ} (hb : MDifferentiableAt M.model 𝓘(ℝ, ℂ) b x) :
    let F := fun z => b (e.symm (xy z))
    let z := complexCoord (e x)
    DifferentiableAt ℝ F z ∧
      fderiv ℝ F z 1 = mfderiv M.model 𝓘(ℝ, ℂ) b x (axis e 0 x) ∧
      fderiv ℝ F z Complex.I = mfderiv M.model 𝓘(ℝ, ℂ) b x (axis e 1 x) := by
  obtain ⟨hd,hv⟩ := chart_deriv he hx hb
  refine ⟨hd,?_,?_⟩
  · rw [← hv, jac_axis he hx, show complexCoord (Pi.single 0 1) = 1 by
      apply Complex.ext <;> simp [complexCoord]]
  · rw [← hv, jac_axis he hx, show complexCoord (Pi.single 1 1) = Complex.I by
      apply Complex.ext <;> simp [complexCoord]]

lemma transition (he : Coordinates M n g (some o) p e) (hf : Coordinates M n g (some o) q f)
    (hx : x ∈ e.source) (hy : x ∈ f.source) :
    let t := fun z => complexCoord (f (e.symm (xy z)))
    DifferentiableAt ℂ t (complexCoord (e x)) ∧
      coefficient h u e x = coefficient h u f x * deriv t (complexCoord (e x)) ^ 2 := by
  have hc : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) toC (f x) :=
    toC.differentiable.differentiableAt.mdifferentiableAt
  have ha := (hf.2.2.1.contMDiffAt (f.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨hd,h0,h1⟩ := axes_deriv he hx (hc.comp x ha)
  have H (v : Tangent M x) : mfderiv M.model 𝓘(ℝ, ℂ) (toC ∘ f) x v =
      complexCoord (jac f x v) := by
    rw [mfderiv_comp_apply x hc ha, mfderiv_eq_fderiv, toC.fderiv]
    rfl
  rw [H] at h0 h1
  obtain ⟨h2,h3⟩ := cr_axes he hf hx hy
  have cr : fderiv ℝ (fun z => (toC ∘ f) (e.symm (xy z))) (complexCoord (e x)) Complex.I =
      Complex.I • fderiv ℝ (fun z => (toC ∘ f) (e.symm (xy z))) (complexCoord (e x)) 1 := by
    rw [h0,h1]
    apply Complex.ext <;> simp [complexCoord, h2, h3]
  refine ⟨differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd,cr⟩,?_⟩
  exact (change_coeff he hf hx hy).trans (congrArg
    (fun c : ℂ => coefficient h u f x * c ^ 2) ((complexOfReal_deriv hd cr).trans h0).symm)


lemma smooth_axis (he : Coordinates M n g (some o) p e) (i : Fin 2) :
    VectorFieldOn M e.source (axis e i) := by
  intro y hy
  let V : ∀ z : Plane, TangentSpace 𝓘(ℝ, Plane) z := fun _ => Pi.single i 1
  have hv : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane).prod 𝓘(ℝ, Plane)) ∞
      (fun z => (⟨z,V z⟩ : TangentBundle 𝓘(ℝ, Plane) Plane)) (e y) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hv.mpullback_vectorField_preimage
    (he.2.2.1.contMDiffAt (e.open_source.mem_nhds hy))
    (jac_inv he hy) (by simp)).contMDiffWithinAt

lemma commute (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) :
    bracket (axis e 0) (axis e 1) x = 0 := by
  have ha := he.2.2.1
  have H (i : Fin 2) (y : M) (hy : y ∈ e.source) (v : Tangent M y) :
      d (fun z => e z i) y v = jac e y v i := by
    let π : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) π (e y) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ e) y v = _
    rw [mfderiv_comp_apply y hp ((ha.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)), mfderiv_eq_fderiv, π.fderiv]
    rfl
  have hz (i j k : Fin 2) : act (axis e j) (act (axis e k) (fun z => e z i)) x = 0 := by
    have hc : act (axis e k) (fun z => e z i) =ᶠ[𝓝 x]
        (fun _ => (Pi.single k (1 : ℝ) : Plane) i) := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact (H i y hy _).trans (congrFun (jac_axis he hy k) i)
    unfold act
    unfold act at hc
    rw [d_congr hc]
    simp only [d, mfderiv_const]
    rfl
  have hb (i : Fin 2) : jac e x (bracket (axis e 0) (axis e 1) x) i = 0 := by
    have hs : ScalarOn M e.source (fun z => e z i) :=
      (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contMDiff.comp_contMDiffOn ha
    rw [← H i x hx]
    exact (act_commute e.open_source hx hs (smooth_axis he 0) (smooth_axis he 1)).symm.trans
      (by rw [hz,hz,sub_zero])
  rw [← expand he hx (bracket _ _ x), hb,hb,zero_smul,zero_smul,add_zero]

lemma axis_connection (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source) :
    nabla g (axis e 0) (axis e 0) x + nabla g (axis e 1) (axis e 1) x = 0 := by
  let X := axis e 0
  let Y := axis e 1
  have hX := smooth_axis he 0
  have hY := smooth_axis he 1
  have ht : nabla g X Y x = nabla g Y X x :=
    sub_eq_zero.mp ((torsionFree M g _ e.open_source X Y hX hY x hx).trans (commute he hx))
  have hEq : (fun y => g.g y (X y) (X y)) =ᶠ[𝓝 x] (fun y => g.g y (Y y) (Y y)) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    obtain ⟨_,_,h0,h1,_⟩ := metric_axes he hy
    exact h0.trans h1.symm
  have hO : (fun y => g.g y (X y) (Y y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    obtain ⟨_,_,_,_,h2⟩ := metric_axes he hy
    exact h2
  have H (Z : TangentField M) (hZ : VectorFieldOn M e.source Z) :
      g.g x (X x) (nabla g Z X x) = g.g x (Y x) (nabla g Z Y x) ∧
      g.g x (Y x) (nabla g Z X x) + g.g x (X x) (nabla g Z Y x) = 0 := by
    have hh := d_congr hEq (Z x)
    have hh' := d_congr hO (Z x)
    have h0 : d (fun _ : M => 0) x (Z x) = 0 := by simp only [d,mfderiv_const]; rfl
    rw [compatible M g _ e.open_source Z X X hZ hX hX x hx,
      compatible M g _ e.open_source Z Y Y hZ hY hY x hx,
      g.symm x (nabla g Z X x), g.symm x (nabla g Z Y x)] at hh
    rw [compatible M g _ e.open_source Z X Y hZ hX hY x hx,h0,g.symm x (nabla g Z X x)] at hh'
    exact ⟨by linarith,hh'⟩
  obtain ⟨a,b⟩ := H X hX
  obtain ⟨c,d⟩ := H Y hY
  rw [ht] at a b
  let W := nabla g X X x + nabla g Y Y x
  have h1 : g.g x (X x) W = 0 := by unfold W; rw [map_add,a]; exact d
  have h2 : g.g x (Y x) W = 0 := by unfold W; rw [map_add,← c]; exact b
  change W = 0
  by_contra hn
  have hp := g.positive x W hn
  have h0 : g.g x W W = 0 := by
    have E := congrArg (fun v => g.g x v W) (expand he hx W)
    change g.g x (_ • X x + _ • Y x) W = _ at E
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h1,h2,smul_zero,add_zero]
      using E.symm
  exact hp.ne' h0


lemma second_linear (g : RiemannianMetric M) (h : RiemannianMetric N)
    (hu : Smooth M N u) {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    {Y : TangentField M} (hY : VectorFieldOn M U Y) :
    ∃ L : Tangent M x →ₗ[ℝ] Tangent N (u x), ∀ X : TangentField M,
      secondForm h g u X Y x = L (X x) := by
  let a := u x
  let V := push u Y
  let c : M → Model N := fun y => components a (u y) (V y)
  let A := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse
  let B := mfderiv M.model 𝓘(ℝ, Model N) c x
  let D := (differential u x).toLinearMap
  let P := leviLinear h (diff_extend (V x))
  let Q := leviLinear g (diff_of_smooth ho hx hY)
  refine ⟨A.toLinearMap.comp B.toLinearMap + P.comp D - D.comp Q, fun X => ?_⟩
  have H := pullback_eq (h := h) hu ho hx (along_push hu ho hY) X
  simp only [secondForm, Pi.sub_apply, ← H]
  rfl

lemma sharp_axis (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    {r : ℝ} (hp : 0 < r)
    (hg : ∀ v w, g.g x v w = r * ∑ i, jac e x v i * jac e x w i) (k : Fin 2) :
    sharp g x (fun v => jac e x v k) = r⁻¹ • axis e k x := by
  apply metric_ext g x
  intro i
  rw [sharp_basis, map_smul, hg, jac_axis he hx]
  simp [Pi.single_apply, hp.ne']

set_option maxHeartbeats 800000 in
lemma trace_axes (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hu : harmonic g h u) :
    secondForm h g u (axis e 0) (axis e 0) x +
      secondForm h g u (axis e 1) (axis e 1) x = 0 := by
  let U := e.source ∩ (extChartAt M.model x).source
  have ho : IsOpen U := e.open_source.inter (isOpen_extChartAt_source _)
  have hy : x ∈ U := ⟨hx,mem_extChartAt_source x⟩
  let B := basis x
  let A := (gram g x B)⁻¹
  let C := coordField x
  have hc (i) : VectorFieldOn M U (C i) := (extend_smooth x (B i)).mono inter_subset_right
  have hc' (i) : C i x = B i := extend_self x _
  have ha (k) : VectorFieldOn M U (axis e k) := (smooth_axis he k).mono inter_subset_left
  obtain ⟨r,_,hr⟩ := he.2.2.2.2
  obtain ⟨hp,hg,_⟩ := hr x hx
  have H (i j) : mapHessian g h u x (B i) (B j) =
      ∑ k, jac e x (B j) k • secondForm h g u (C i) (axis e k) x := by
    obtain ⟨L,hL⟩ := second_linear g h hu.1 ho hy (hc i)
    have HH : mapHessian g h u x (B i) (B j) = secondForm h g u (C i) (C j) x := by
      have H := pullback_eq (h := h) hu.1 ho hy (along_push hu.1 ho (hc j)) (C i)
      simp only [secondForm,Pi.sub_apply,← H,hc']
      unfold push Transport.pushed nabla
      rw [hc']
      rfl
    rw [HH,second_symm h g hu.1 ho hy (hc i) (hc j), hL,hc']
    have hh (k) : secondForm h g u (C i) (axis e k) x = L (axis e k x) :=
      (second_symm h g hu.1 ho hy (hc i) (ha k)).trans (hL _)
    simp only [hh, Fin.sum_univ_two, ← map_smul, ← map_add, expand he hx]
  have Hk (k : Fin 2) : (∑ i, ∑ j, A i j • jac e x (B j) k •
      secondForm h g u (C i) (axis e k) x) =
      (r x)⁻¹ • secondForm h g u (axis e k) (axis e k) x := by
    obtain ⟨L,hL⟩ := second_linear g h hu.1 ho hy (ha k)
    simp only [hL, hc', ← map_smul, ← map_sum]
    apply congrArg L
    simp only [smul_smul]
    exact sharp_axis he hx hp hg k
  have ht := hu.2 x
  change (∑ i, ∑ j, A i j • mapHessian g h u x (B i) (B j)) = 0 at ht
  simp only [H, Fin.sum_univ_two, smul_add, Finset.sum_add_distrib, Hk] at ht
  rw [← smul_add] at ht
  exact (smul_eq_zero.mp ht).resolve_left (inv_ne_zero hp.ne')

lemma harmonic_axes (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hu : harmonic g h u) :
    let D := fun i j => alongD u h (axis e i) (push u (axis e j)) x
    D 0 0 + D 1 1 = 0 ∧ D 0 1 = D 1 0 := by
  constructor
  · have H := trace_axes he hx hu
    simp only [secondForm,Pi.sub_apply,push,Transport.pushed,sub_add_sub_comm,← map_add,
      axis_connection he hx,map_zero,sub_zero] at H
    exact H
  · apply sub_eq_zero.mp
    rw [along_torsion h hu.1 e.open_source hx (smooth_axis he 0) (smooth_axis he 1)]
    unfold push Transport.pushed
    rw [commute he hx,map_zero]


lemma complex_pair {b c : M → ℝ} (hb : DiffScalar x b) (hc : DiffScalar x c) :
    let F := fun y => (⟨b y,c y⟩ : ℂ)
    MDifferentiableAt M.model 𝓘(ℝ, ℂ) F x ∧ ∀ v : Tangent M x,
      mfderiv M.model 𝓘(ℝ, ℂ) F x v = (⟨d b x v,d c x v⟩ : ℂ) := by
  let P : M → Plane := fun y => ![b y,c y]
  have hP : MDifferentiableAt M.model 𝓘(ℝ, Plane) P x := by
    apply mdifferentiableAt_pi_space.mpr
    intro i
    fin_cases i
    · exact hb
    · exact hc
  have hp : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) toC (P x) :=
    toC.differentiable.differentiableAt.mdifferentiableAt
  refine ⟨hp.comp x hP,fun v => ?_⟩
  have H (i : Fin 2) : d (fun y => P y i) x v =
      mfderiv M.model 𝓘(ℝ, Plane) P x v i := by
    let π : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hr : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) π (P x) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ P) x v = _
    rw [mfderiv_comp_apply x hr hP, mfderiv_eq_fderiv, π.fderiv]
    rfl
  change mfderiv M.model 𝓘(ℝ, ℂ) (toC ∘ P) x v = _
  rw [mfderiv_comp_apply x hp hP, mfderiv_eq_fderiv, toC.fderiv]
  exact Complex.ext (H 0).symm (H 1).symm

lemma divide (b : M → ℝ) (r : ℝ) (hb : DiffScalar x b) :
    DiffScalar x (fun y => b y / r) ∧
    ∀ v, d (fun y => b y / r) x v = d b x v / r := by
  simp only [div_eq_mul_inv]
  have hc : DiffScalar x (fun _ => r⁻¹) := mdifferentiableAt_const
  refine ⟨hb.mul hc,fun v => ?_⟩
  rw [d_mul hb hc]
  have hz : d (fun _ : M => r⁻¹) x v = 0 := by simp only [d,mfderiv_const]; rfl
  rw [hz,mul_zero,zero_add,mul_comm]

set_option maxHeartbeats 1000000 in
lemma holomorphic_at (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hu : harmonic g h u) :
    DifferentiableAt ℂ (fun z => coefficient h u e (e.symm (xy z))) (complexCoord (e x)) := by
  let S := fun i => push u (axis e i)
  let B := fun i j => alongPair h (S i) (S j)
  have hs (i) : AlongOn u e.source (S i) := along_push hu.1 e.open_source (smooth_axis he i)
  have H (i j k) := along_metric h hu.1 e.open_source hx (hs j) (hs k) (axis e i)
  have hd (j k) : DiffScalar x (B j k) := (H 0 j k).1.mdifferentiableAt (by simp)
  let R := fun y => B 0 0 y - B 1 1 y
  have hR : DiffScalar x R := (hd 0 0).sub (hd 1 1)
  obtain ⟨ha,ha'⟩ := divide R 4 hR
  obtain ⟨hb,hb'⟩ := divide (B 0 1) (-2) (hd 0 1)
  have hb'' : (fun y => B 0 1 y / (-2)) = (fun y => -(B 0 1 y) / 2) := by
    funext y
    ring
  rw [hb''] at hb hb'
  obtain ⟨hc,hc'⟩ := complex_pair ha hb
  obtain ⟨hF,h0,h1⟩ := axes_deriv he hx hc
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hF,?_⟩
  have hD (i j k) : d (B j k) x (axis e i x) =
      h.g (u x) (alongD u h (axis e i) (S j) x) (S k x) +
      h.g (u x) (S j x) (alongD u h (axis e i) (S k) x) := (H i j k).2
  have hR' (i) : d R x (axis e i x) =
      d (B 0 0) x (axis e i x) - d (B 1 1) x (axis e i x) := d_sub (hd 0 0) (hd 1 1) _
  obtain ⟨htrace,hmix⟩ := harmonic_axes he hx hu
  have ht : alongD u h (axis e 1) (S 1) x = -alongD u h (axis e 0) (S 0) x :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans htrace)
  have hm : alongD u h (axis e 1) (S 0) x = alongD u h (axis e 0) (S 1) x := hmix.symm
  have hsym (j : Fin 2) (v : Tangent N (u x)) := h.symm (u x) (S j x) v
  have cr : fderiv ℝ (fun z => (⟨R (e.symm (xy z)) / 4, -(B 0 1 (e.symm (xy z))) / 2⟩ : ℂ))
      (complexCoord (e x)) Complex.I = Complex.I •
      fderiv ℝ (fun z => (⟨R (e.symm (xy z)) / 4, -(B 0 1 (e.symm (xy z))) / 2⟩ : ℂ))
      (complexCoord (e x)) 1 := by
    rw [h0,h1,hc',hc']
    apply Complex.ext <;>
      simp only [ha',hb',hR',hD,ht,hm,hsym,map_neg,LinearMap.neg_apply,smul_eq_mul,
        Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] <;> ring
  exact cr


open Complex Matrix
section Gauge
variable {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev Vec (m : ℕ) := Fin m → ℂ

def mv : Mat m →L[ℝ] Vec m →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => LinearMap.toContinuousLinearMap {
      toFun := A.mulVec
      map_add' := fun _ _ => mulVec_add _ _ _
      map_smul' := fun _ _ => mulVec_smul _ _ _ }
    map_add' := by intro A B; ext1 v; exact add_mulVec A B v
    map_smul' := by intro r A; ext1 v; exact smul_mulVec r A v }

def db {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : ℂ → E) (z : ℂ) :=
  (2 : ℂ)⁻¹ • (fderiv ℝ F z 1 + I • fderiv ℝ F z I)

lemma db_mul {G : ℂ → Mat m} {v : ℂ → Vec m} {z : ℂ}
    (hG : DifferentiableAt ℝ G z) (hv : DifferentiableAt ℝ v z) :
    db (fun y => (G y).mulVec (v y)) z = (G z).mulVec (db v z) + (db G z).mulVec (v z) := by
  have H := (((mv (m := m)).hasFDerivAt.comp z hG.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv
  have h (w : ℂ) : fderiv ℝ (fun y => (G y).mulVec (v y)) z w =
      (G z).mulVec (fderiv ℝ v z w) + (fderiv ℝ G z w).mulVec (v z) :=
    DFunLike.congr_fun H w
  simp only [db, h, smul_add, mulVec_add, add_mulVec, mulVec_smul, smul_mulVec]
  exact add_add_add_comm _ _ _ _

lemma gauge {s : Set ℂ} (hs : IsOpen s) {A G : ℂ → Mat m} {w : ℂ → Vec m}
    (hg : ContDiffOn ℝ ∞ G s) (hw : DifferentiableOn ℝ w s)
    (H : ∀ z ∈ s, IsUnit (G z) ∧ db G z = -(A z * G z) ∧ db w z = -(A z).mulVec (w z)) :
    ∃ v : ℂ → Vec m, DifferentiableOn ℂ v s ∧ ∀ z ∈ s, w z = (G z).mulVec (v z) := by
  let v := fun z => ((G z)⁻¹).mulVec (w z)
  have he (z) (hz : z ∈ s) : w z = (G z).mulVec (v z) := by
    unfold v
    rw [mulVec_mulVec, mul_nonsing_inv _ ((G z).isUnit_iff_isUnit_det.mp (H z hz).1),one_mulVec]
  refine ⟨v,?_,he⟩
  intro z hz
  obtain ⟨hu,hG,hw'⟩ := H z hz
  have hd := (hg.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ (fun y => (G y)⁻¹) z := by
    simp_rw [nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse hu).comp z hd
  have hv : DifferentiableAt ℝ v z :=
    (mv.differentiable.differentiableAt.comp z hi).clm_apply (hw.differentiableAt (hs.mem_nhds hz))
  have eq : w =ᶠ[𝓝 z] fun y => (G y).mulVec (v y) :=
    eventuallyEq_of_mem (hs.mem_nhds hz) he
  have hdb : db w z = db (fun y => (G y).mulVec (v y)) z := by
    unfold db
    rw [eq.fderiv_eq]
  rw [hw', he z hz, mulVec_mulVec, db_mul hd hv, hG, neg_mulVec] at hdb
  have hn : db v z = 0 := by
    apply mulVec_injective_of_isUnit hu
    rw [mulVec_zero]
    exact add_right_cancel (hdb.symm.trans (zero_add _).symm)
  have hn' := (smul_eq_zero.mp hn).resolve_left (by norm_num : (2 : ℂ)⁻¹ ≠ 0)
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hv,?_⟩
  rw [eq_neg_of_add_eq_zero_left hn', smul_neg, smul_smul,I_mul_I,neg_one_smul,neg_neg]
end Gauge


def gamma (h : RiemannianMetric N) (u : M → N) (e : Chart M) (a : N)
    (k : Fin 2) (i j : Fin N.dim) :=
  coeff u (alongD u h (axis e k) (pull u (coordField a j))) a i

def connectionMatrix (h : RiemannianMetric N) (u : M → N) (e : Chart M) (a : N)
    (x : M) : Mat N.dim :=
  Matrix.of fun i j => ⟨gamma h u e a 0 i j x / 2, gamma h u e a 1 i j x / 2⟩

lemma coeff_deriv (he : Coordinates M n g (some o) p e) (hu : Smooth M N u)
    (hx : x ∈ e.source) {a : N} (ha : x ∈ patch u a) (k l : Fin 2) (i : Fin N.dim) :
    coeff u (alongD u h (axis e k) (push u (axis e l))) a i x =
      d (coeff u (push u (axis e l)) a i) x (axis e k x) +
      ∑ j, coeff u (push u (axis e l)) a j x * gamma h u e a k i j x := by
  have H := alongD_expand h hu e.open_source hx (along_push hu e.open_source (smooth_axis he l))
    ha (axis e k)
  have hb (j) : coframe a i (u x) (pull u (coordField a j) x) = if j = i then 1 else 0 :=
    coframe_basis ha i j
  unfold gamma coeff
  rw [H]
  simp only [map_sum,map_add,map_smul,smul_eq_mul,hb,Finset.sum_add_distrib]
  simp [act, coeff]
  rfl

lemma gamma_smooth (he : Coordinates M n g (some o) p e) (hu : Smooth M N u)
    (a : N) (k : Fin 2) (i j : Fin N.dim) :
    ScalarOn M (e.source ∩ patch u a) (gamma h u e a k i j) := by
  have H := alongD_pull_smooth h hu (e.open_source.inter (patch_open hu a))
    (isOpen_extChartAt_source a) (fun _ hy => hy.2) (extend_smooth a (basis a j))
    ((smooth_axis he k).mono inter_subset_left)
  exact (H a i).mono (fun _ hy => ⟨hy,hy.2⟩)

def domain (u : M → N) (e : Chart M) (a : N) :=
  {z : ℂ | xy z ∈ e.target ∧ e.symm (xy z) ∈ patch u a}

lemma domain_open (hu : Smooth M N u) (e : Chart M) (a : N) : IsOpen (domain u e a) :=
  (e.symm.continuousOn.isOpen_inter_preimage e.open_target (patch_open hu a)).preimage
    fromC.continuous

lemma scalar_chart (he : Coordinates M n g (some o) p e) {a : N} {b : M → ℝ}
    (hb : ScalarOn M (e.source ∩ patch u a) b) :
    ContDiffOn ℝ ∞ (fun z => b (e.symm (xy z))) (domain u e a) := by
  have ht : MapsTo fromC (domain u e a) e.target := fun _ hz => hz.1
  have H := he.2.2.2.1.comp fromC.contMDiff.contMDiffOn ht
  exact contMDiffOn_iff_contDiffOn.mp (hb.comp H (fun _ hz => ⟨e.map_target hz.1,hz.2⟩))

lemma matrix_smooth (he : Coordinates M n g (some o) p e) (hu : Smooth M N u) (a : N) :
    ContDiffOn ℝ ∞ (fun z => connectionMatrix h u e a (e.symm (xy z))) (domain u e a) := by
  let L : (Fin N.dim → Fin N.dim → ℂ) →L[ℝ] Mat N.dim :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b := fun z i j => connectionMatrix h u e a (e.symm (xy z)) i j
  have H : ContDiffOn ℝ ∞ b (domain u e a) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have hd (k) := scalar_chart he (gamma_smooth (h := h) he hu a k i j)
    let r := fun z k => gamma h u e a k i j (e.symm (xy z)) / 2
    have hr : ContDiffOn ℝ ∞ r (domain u e a) :=
      contDiffOn_pi.mpr fun k => (hd k).div_const 2
    exact toC.contDiff.comp_contDiffOn hr
  exact L.contDiff.comp_contDiffOn H


lemma connection_algebra {m : ℕ} (a b X Y : Fin m → ℝ) (r s t v : ℝ)
    (hr : (r + ∑ j, X j * a j) + (v + ∑ j, Y j * b j) = 0)
    (hs : s + ∑ j, Y j * a j = t + ∑ j, X j * b j) :
    (2 : ℂ)⁻¹ * ((⟨r/2,-s/2⟩ : ℂ) + I * (⟨t/2,-v/2⟩ : ℂ)) =
      -(∑ j, (⟨a j/2,b j/2⟩ : ℂ) * (⟨X j/2,-Y j/2⟩ : ℂ)) := by
  have reSum (F : Fin m → ℂ) : (∑ j, F j).re = ∑ j, (F j).re := map_sum reCLM _ _
  have imSum (F : Fin m → ℂ) : (∑ j, F j).im = ∑ j, (F j).im := map_sum imCLM _ _
  have H (j) : (⟨a j/2,b j/2⟩ : ℂ) * (⟨X j/2,-Y j/2⟩ : ℂ) =
      ⟨(X j*a j + Y j*b j)/4,(X j*b j-Y j*a j)/4⟩ := by
    apply Complex.ext <;> simp <;> ring
  simp_rw [H]
  apply Complex.ext <;>
    simp only [Complex.neg_re,Complex.neg_im,reSum,imSum,← Finset.sum_div,
      Finset.sum_add_distrib,Finset.sum_sub_distrib] <;> norm_num <;> linarith

def W (u : M → N) (e : Chart M) (a : N) (z : ℂ) := uz u e a (e.symm (xy z))

lemma W_deriv (he : Coordinates M n g (some o) p e) (hu : Smooth M N u)
    (hx : x ∈ e.source) {a : N} (ha : x ∈ patch u a) (i : Fin N.dim) :
    let F := fun z => W u e a z i
    let z := complexCoord (e x)
    let D := fun k l => d (coeff u (push u (axis e l)) a i) x (axis e k x)
    DifferentiableAt ℝ F z ∧ fderiv ℝ F z 1 = (⟨D 0 0 / 2, -D 0 1 / 2⟩ : ℂ) ∧
      fderiv ℝ F z I = (⟨D 1 0 / 2, -D 1 1 / 2⟩ : ℂ) := by
  let C := fun l => coeff u (push u (axis e l)) a i
  have hd (l) : DiffScalar x (C l) :=
    diff_scalar_on (e.open_source.inter (patch_open hu a)) ⟨hx,ha⟩
      (along_push hu e.open_source (smooth_axis he l) a i)
  obtain ⟨hr,hr'⟩ := divide (C 0) 2 (hd 0)
  obtain ⟨hs,hs'⟩ := divide (C 1) (-2) (hd 1)
  have H : (fun y => C 1 y / (-2)) = (fun y => -(C 1 y) / 2) := by funext y; ring
  rw [H] at hs hs'
  obtain ⟨hc,hc'⟩ := complex_pair hr hs
  obtain ⟨hF,h0,h1⟩ := axes_deriv he hx hc
  rw [hc', hr',hs',div_neg_eq_neg_div,← neg_div] at h0 h1
  exact ⟨hF,h0,h1⟩

set_option maxHeartbeats 800000 in
lemma W_equation (he : Coordinates M n g (some o) p e) (hu : harmonic g h u)
    (hx : x ∈ e.source) {a : N} (ha : x ∈ patch u a) :
    let z := complexCoord (e x)
    DifferentiableAt ℝ (W u e a) z ∧
    db (W u e a) z = -(connectionMatrix h u e a x).mulVec (W u e a z) := by
  have H := W_deriv he hu.1 hx ha
  have hd : DifferentiableAt ℝ (W u e a) (complexCoord (e x)) :=
    differentiableAt_pi.mpr fun i => (H i).1
  refine ⟨hd,?_⟩
  funext i
  obtain ⟨_,h0,h1⟩ := H i
  rw [fderiv_apply hd i] at h0 h1
  obtain ⟨ht,hm⟩ := harmonic_axes he hx hu
  let D := fun k l => coeff u (alongD u h (axis e k) (push u (axis e l))) a i x
  have ht' : D 0 0 + D 1 1 = 0 := by
    unfold D coeff
    rw [← map_add,ht,map_zero]
  have hm' : D 0 1 = D 1 0 := congrArg (coframe a i (u x)) hm
  unfold D at ht' hm'
  simp only [coeff_deriv he hu.1 hx ha] at ht' hm'
  let z := complexCoord (e x)
  have hw : W u e a z = uz u e a x := by simp [W,z,e.left_inv hx]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (W u e a) z 1 i + I * fderiv ℝ (W u e a) z I i) =
    -((connectionMatrix h u e a x).mulVec (W u e a z) i)
  rw [hw]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] at h0 h1
  unfold z
  rw [h0,h1]
  exact connection_algebra (gamma h u e a 0 i · x) (gamma h u e a 1 i · x)
    (fun j => coeff u (push u (axis e 0)) a j x) (fun j => coeff u (push u (axis e 1)) a j x)
    _ _ _ _ ht' hm'


lemma coord_right {z : ℂ} (hz : xy z ∈ e.target) :
    complexCoord (e (e.symm (xy z))) = z := by
  rw [e.right_inv hz]
  rfl

lemma local_holomorphic_frame (he : Coordinates M n g (some o) p e) (hx : x ∈ e.source)
    (hu : harmonic g h u) : framed u e x := by
  let a := u x
  let b := complexCoord (e x)
  let A := fun z => connectionMatrix h u e a (e.symm (xy z))
  have hb : b ∈ domain u e a := by
    change xy (complexCoord (e x)) ∈ e.target ∧ e.symm (xy (complexCoord (e x))) ∈ patch u a
    rw [xy_complex,e.left_inv hx]
    exact ⟨e.map_source hx,patch_self u x⟩
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (domain_open hu.1 e a) b hb
  obtain ⟨r,G,hr,hrR,hg,hG⟩ := Support.HolomorphicFrame.localFrame N.dim b R hR A
    ((matrix_smooth he hu.1 a).mono hsub)
  have hs := (Metric.ball_subset_ball hrR.le).trans hsub
  have H (z) (hz : z ∈ Metric.ball b r) :
      DifferentiableAt ℝ (W u e a) z ∧ db (W u e a) z = -(A z).mulVec (W u e a z) := by
    obtain ⟨ht,ha⟩ := hs hz
    have HE := W_equation he hu (e.map_target ht) ha
    dsimp only at HE
    rw [coord_right ht] at HE
    exact HE
  obtain ⟨v,hv,heq⟩ := gauge (A := A) (w := W u e a) Metric.isOpen_ball hg
    (fun z hz => (H z hz).1.differentiableWithinAt)
    (fun z hz => ⟨(hG z hz).1,(hG z hz).2,(H z hz).2⟩)
  exact ⟨Metric.ball b r,G,v,Metric.isOpen_ball,Metric.mem_ball_self hr,hg,hv,
    fun z hz => ⟨(hs hz).1,(hs hz).2,(hG z hz).1,heq z hz⟩⟩

/-- C04.06. The Hopf differential and branched minimal parametrizations. -/
theorem hopfDifferential : result := by
  intro M N n hi o g h u C
  refine ⟨fun hu => ?_,fun hw hm => converse n hw hm⟩
  have hf : ∀ e, C e → ∀ x ∈ e.source, framed u e x := by
    rintro e ⟨p,he⟩ x hx
    exact local_holomorphic_frame he hx hu
  refine ⟨?_,?_,vanishing n hi o g h u,hf,branched n hi o hu hf⟩
  · rintro e ⟨p,he⟩ z hz
    have ht : xy z ∈ e.target := hz
    have H := holomorphic_at he (e.map_target ht) hu
    rw [coord_right ht] at H
    exact H.differentiableWithinAt
  · rintro e f ⟨p,he⟩ ⟨q,hf'⟩ x ⟨hx,hy⟩
    exact transition he hf' hx hy

end IndexGeometry.GEO12.Hopf


import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MorsePotential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Morse
open Geometry WeakEmbedding Dirichlet
variable {M : Manifold}

def flatEquiv (g : RiemannianMetric M) (x : M) :
    Tangent M x ≃ₗ[ℝ] Cotangent M x :=
  LinearEquiv.ofInjectiveOfFinrankEq (g.g x) (by
    intro u v h
    by_contra hn
    have hp := g.positive x _ (sub_ne_zero.mpr hn)
    rw [map_sub (g.g x), h, sub_self, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp) (by
      change Module.finrank ℝ (Tangent M x) = Module.finrank ℝ (Module.Dual ℝ (Tangent M x))
      exact (Subspace.dual_finrank_eq ..).symm)

theorem trace_in_frame (g : RiemannianMetric M) (x : M) (b : Frame M x) (B : Form x) :
    (∑ i, ∑ j, (gram g x b)⁻¹ i j * B (b i) (b j)) =
      LinearMap.trace ℝ _ ((flatEquiv g x).symm.toLinearMap.comp B) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  let v := (flatEquiv g x).symm (B (b i))
  have hv : g.g x v = B (b i) := (flatEquiv g x).apply_symm_apply _
  let A := gram g x b
  have eq : A.mulVec (b.equivFun v) = fun j => B (b i) (b j) := by
    ext j
    rw [← hv, g.symm]
    conv_rhs => rhs; rw [← b.sum_repr v]
    simp only [Matrix.mulVec, dotProduct, A, gram, Matrix.of_apply, map_sum, map_smul,
      smul_eq_mul, Module.Basis.equivFun_apply, mul_comm]
  have h := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr
    (gram_positive g x b).det_pos.ne')
  change (A⁻¹.mulVec (fun j => B (b i) (b j))) i = _
  rw [← eq, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rfl

theorem trace_frame (g : RiemannianMetric M) (x : M) (b : Frame M x) (B : Form x) :
    traceMetric g x (fun u v => B u v) =
      ∑ i, ∑ j, (gram g x b)⁻¹ i j * B (b i) (b j) :=
  (trace_in_frame g x (basis x) B).trans (trace_in_frame g x b B).symm

theorem inverse_smooth (g : RiemannianMetric M) (a : M) (i j : Fin M.dim) :
    ScalarOn M (Sobolev.chart a).source
      (fun x => (gram g x (coordinateFrame a x))⁻¹ i j) :=
  smooth_inverse _ (fun k l => g.smooth _ (isOpen_extChartAt_source a) _ _
    (coordinateFrame_smooth a k) (coordinateFrame_smooth a l))
    (fun x _ => (gram_positive g x _).det_pos.ne') i j

theorem smooth_mul {U : Set M} {f h : M → ℝ} (hf : ScalarOn M U f)
    (hh : ScalarOn M U h) : ScalarOn M U (fun x => f x * h x) :=
  (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) from
    contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn (hf.prodMk_space hh)

variable {S N : Manifold}

theorem smooth_trace_along (g : RiemannianMetric N) (F : S → N) (hf : Smooth S N F)
    (B : ∀ x : S, Form (F x)) (a : N) {U : Set S}
    (hu : MapsTo F U (Sobolev.chart a).source)
    (hb : ∀ i j, ScalarOn S U (fun x =>
      B x (coordinateFrame a (F x) i) (coordinateFrame a (F x) j))) :
    ScalarOn S U (fun x => traceMetric g (F x) (fun u v => B x u v)) := by
  simp_rw [fun x => trace_frame g (F x) (coordinateFrame a (F x)) (B x)]
  apply contMDiffOn_finsetSum
  intro i _
  apply contMDiffOn_finsetSum
  intro j _
  exact smooth_mul (ContMDiffOn.comp (inverse_smooth g a i j)
    (ContMDiff.contMDiffOn hf) hu) (hb i j)

def productForm {x : M} (p q : Cotangent M x) : Form x :=
  p.smulRight q

def contractForm (g : RiemannianMetric M) (x : M) (B : Form x) : Form x :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    productForm (B.flip (basis x i)) (B.flip (basis x j))

theorem contractForm_apply (g : RiemannianMetric M) (x : M) (B : Form x)
    (u v : Tangent M x) :
    contractForm g x B u v = traceMetric g x
      (fun w z => productForm (B u) (B v) w z) := by
  simp only [contractForm, LinearMap.sum_apply, LinearMap.smul_apply, productForm,
    LinearMap.smulRight_apply, LinearMap.flip_apply, traceMetric, smul_eq_mul]

theorem smooth_double_trace (g : RiemannianMetric M) (B : ∀ x : M, Form x)
    (a : M) {U : Set M} (hu : U ⊆ (Sobolev.chart a).source)
    (hb : ∀ i j, ScalarOn M U (fun x =>
      B x (coordinateFrame a x i) (coordinateFrame a x j))) :
    ScalarOn M U (fun x => traceMetric g x fun u v =>
      traceMetric g x fun w z => B x u w * B x v z) := by
  have h := smooth_trace_along g id (contMDiff_id) (fun x => contractForm g x (B x)) a
    (U := U) (fun _ hx => hu hx)
  simp only [id_eq, contractForm_apply] at h
  apply h
  intro i j
  apply smooth_trace_along g id contMDiff_id (fun x =>
    productForm (B x (coordinateFrame a x i)) (B x (coordinateFrame a x j))) a
    (fun _ hx => hu hx)
  intro k l
  exact smooth_mul (hb i k) (hb j l)

variable {g : RiemannianMetric N} (A : Hypersurface S N g)

def patch (a : S) := (Sobolev.chart a).source ∩ A.F ⁻¹' (Sobolev.chart (A.F a)).source

theorem potential_of_forms
    (B : ∀ x : S, Form x) (R : ∀ x : S, Form (A.F x))
    (eqB : ∀ x u v, A.secondFundamental x u v = B x u v)
    (eqR : ∀ x u v, rm g (A.F x) u (A.nu x) (A.nu x) v = R x u v)
    (hb : ∀ a i j, ScalarOn S (patch A a) (fun x =>
      B x (coordinateFrame a x i) (coordinateFrame a x j)))
    (hr : ∀ a i j, ScalarOn S (patch A a) (fun x =>
      R x (coordinateFrame (A.F a) (A.F x) i) (coordinateFrame (A.F a) (A.F x) j))) :
    ScalarOn S univ (fun x => -A.potential x) := by
  apply contMDiffOn_univ.mpr
  apply contMDiff_of_locally_contMDiffOn
  intro a
  refine ⟨patch A a, (isOpen_extChartAt_source a).inter
    ((isOpen_extChartAt_source (A.F a)).preimage (ContMDiff.continuous A.immersion.1)),
    ⟨mem_extChartAt_source a, mem_extChartAt_source (A.F a)⟩, ?_⟩
  simp only [Hypersurface.potential, Hypersurface.squaredNorm, ricci, eqB, eqR]
  exact ContMDiffOn.neg (ContMDiffOn.add (smooth_double_trace A.induced B a
    (fun _ hx => hx.1) (hb a)) (smooth_trace_along g A.F A.immersion.1 R (A.F a)
    (fun _ hx => hx.2) (hr a)))

section Connection
open Bundle VectorField
variable (x : M)

theorem extend_smooth (v : Tangent M x) :
    VectorFieldOn M (Sobolev.chart x).source (Geometry.extend x v) := by
  let e := trivializationAt (Model M) (TangentSpace M.model) x
  rw [Sobolev.chart, extChartAt_source]
  apply (e.contMDiffOn_section_baseSet_iff (IB := M.model) (n := ∞)
    (s := Geometry.extend x v)).mpr
  apply (contMDiffOn_const (c := components x x v)).congr
  intro y hy
  have h : y ∈ (chartAt _ x).source := hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy,
    TangentBundle.continuousLinearMapAt_trivializationAt h]
  have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := x) (y := y)
    (by rw [extChartAt_source]; exact h)
  exact (hi.inverse_apply_eq.mp rfl).symm

theorem extend_diff (v : Tangent M x) :
    MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y, Geometry.extend x v y⟩ : TangentBundle M.model M)) x :=
  ((extend_smooth x v).contMDiffAt (extChartAt_source_mem_nhds x)).mdifferentiableAt
    (by simp)

theorem extend_add (v w : Tangent M x) :
    Geometry.extend x (v + w) = Geometry.extend x v + Geometry.extend x w := by
  funext y
  simp only [Geometry.extend, components, map_add, Pi.add_apply]
  exact map_add _ _ _

theorem extend_smul (r : ℝ) (v : Tangent M x) :
    Geometry.extend x (r • v) = r • Geometry.extend x v := by
  funext y
  simp only [Geometry.extend, components, map_smul, Pi.smul_apply]
  exact map_smul _ _ _

variable (G : RiemannianMetric M)

theorem metric_ext_diff (v w : Tangent M x) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ)
      (fun y => G.g y (Geometry.extend x v y) (Geometry.extend x w y)) x :=
  ((G.smooth _ (isOpen_extChartAt_source x) _ _ (extend_smooth x v)
    (extend_smooth x w)).contMDiffAt (extChartAt_source_mem_nhds x)).mdifferentiableAt
    (by simp)

theorem d_add {p q : M → ℝ} (hp : MDifferentiableAt M.model 𝓘(ℝ, ℝ) p x)
    (hq : MDifferentiableAt M.model 𝓘(ℝ, ℝ) q x) (u : Tangent M x) :
    d (fun y => p y + q y) x u = d p x u + d q x u :=
  congrArg (fun L : Tangent M x →L[ℝ] ℝ => L u) (mfderiv_add hp hq)

theorem d_mul_const (r : ℝ) {p : M → ℝ} (hp : MDifferentiableAt M.model 𝓘(ℝ, ℝ) p x)
    (u : Tangent M x) : d (fun y => r * p y) x u = r * d p x u := by
  have hh := mvfderiv_mul (mdifferentiableAt_const (c := r)) hp
  rw [mvfderiv_const, smul_zero, add_zero] at hh
  exact congrArg (fun L : Tangent M x →L[ℝ] ℝ => L u) hh

theorem d_vec_add (p : M → ℝ) (u v : Tangent M x) :
    d p x (u + v) = d p x u + d p x v :=
  map_add (mfderiv M.model 𝓘(ℝ, ℝ) p x) u v

theorem d_vec_smul (p : M → ℝ) (r : ℝ) (u : Tangent M x) :
    d p x (r • u) = r * d p x u :=
  map_smul (mfderiv M.model 𝓘(ℝ, ℝ) p x) r u

theorem koszul_add (n u v w : Tangent M x) :
    koszul G (Geometry.extend x n) x (u + v) w =
      koszul G (Geometry.extend x n) x u w + koszul G (Geometry.extend x n) x v w := by
  unfold koszul bracket
  simp only [extend_add, mlieBracket_add_left (extend_diff x u) (extend_diff x v),
    mlieBracket_add_right (extend_diff x u) (extend_diff x v), Pi.add_apply, map_add,
    LinearMap.add_apply, d_add x (metric_ext_diff x G w u) (metric_ext_diff x G w v),
    d_add x (metric_ext_diff x G u n) (metric_ext_diff x G v n)]
  rw [d_vec_add]
  ring

theorem koszul_smul (n u w : Tangent M x) (r : ℝ) :
    koszul G (Geometry.extend x n) x (r • u) w =
      r * koszul G (Geometry.extend x n) x u w := by
  unfold koszul bracket
  simp only [extend_smul, mlieBracket_const_smul_left (extend_diff x u),
    mlieBracket_const_smul_right (extend_diff x u), Pi.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, d_mul_const x r (metric_ext_diff x G w u),
    d_mul_const x r (metric_ext_diff x G u n)]
  rw [d_vec_smul]
  ring
end Connection

def frozenConnection (G : RiemannianMetric M) (x : M) (n : Tangent M x) :
    Tangent M x →ₗ[ℝ] Tangent M x where
  toFun u := leviCivita G (Geometry.extend x n) x u
  map_add' u v := by
    simp only [leviCivita, sharp, koszul_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [leviCivita, sharp, koszul_smul, RingHom.id_apply, Finset.smul_sum, smul_smul,
      mul_left_comm r]

def normalMap (x : S) : Tangent S x →ₗ[ℝ] Tangent N (A.F x) :=
  let p := A.F x
  let e := extChartAt N.model p
  let c := fun y => components p (A.F y) (A.nu y)
  (mfderiv N.model 𝓘(ℝ, Model N) e p).inverse.toLinearMap.comp
    (mfderiv S.model 𝓘(ℝ, Model N) c x).toLinearMap +
    (frozenConnection g p (A.nu x)).comp (mfderiv S.model N.model A.F x).toLinearMap

theorem normalMap_apply (x : S) (u : Tangent S x) :
    normalMap A x u = A.normalDerivative x u := rfl

def secondForm (x : S) : Form x :=
  ((g.g (A.F x)).comp (normalMap A x)).compl₂ (mfderiv S.model N.model A.F x).toLinearMap

theorem secondForm_apply (x : S) (u v : Tangent S x) :
    secondForm A x u v = A.secondFundamental x u v := rfl

theorem patch_open (a : S) : IsOpen (patch A a) :=
  (isOpen_extChartAt_source a).inter
    ((isOpen_extChartAt_source (A.F a)).preimage (ContMDiff.continuous A.immersion.1))

def SmoothAlong (F : S → N) (U : Set S) (V : ∀ x, Tangent N (F x)) :=
  ContMDiffOn S.model (N.model.prod 𝓘(ℝ, Model N)) ∞
    (fun x => (⟨F x, V x⟩ : TangentBundle N.model N)) U

theorem smooth_components {F : S → N} {U : Set S} (ho : IsOpen U)
    {V : ∀ x, Tangent N (F x)} (hv : SmoothAlong F U V)
    (p : N) (hp : MapsTo F U (Sobolev.chart p).source) :
    ContMDiffOn S.model 𝓘(ℝ, Model N) ∞ (fun x => components p (F x) (V x)) U := by
  intro x hx
  have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model p) (F x) :=
    contMDiffAt_extChartAt' (by
      rw [← extChartAt_source N.model]
      exact hp hx)
  have ht := he.contMDiffAt_tangentMap (m := ∞)
    (X := (⟨F x, V x⟩ : TangentBundle N.model N)) (by simp)
  have h := ht.comp x (ContMDiffOn.contMDiffAt hv (ho.mem_nhds hx))
  exact ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) (Model N)
    (modelWithCornersSelf ℝ (Model N)) _).comp x h).contMDiffWithinAt

def imageField (a : S) (i : Fin S.dim) (x : S) : Tangent N (A.F x) :=
  mfderiv S.model N.model A.F x (coordinateFrame a x i)

theorem image_smooth (a : S) (i : Fin S.dim) :
    SmoothAlong A.F (patch A a) (imageField A a i) :=
  ((ContMDiff.contMDiff_tangentMap A.immersion.1 (m := ∞) (by simp)).comp_contMDiffOn
    (coordinateFrame_smooth a i)).mono inter_subset_left

def normalCoords (a x : S) := components (A.F a) (A.F x) (A.nu x)

theorem normalCoords_smooth (a : S) :
    ContMDiffOn S.model 𝓘(ℝ, Model N) ∞ (normalCoords A a) (patch A a) :=
  smooth_components (patch_open A a) (V := A.nu) A.smoothNormal.contMDiffOn
    (A.F a) (fun _ hx => hx.2)

theorem normalCoords_derivative (a : S) (i : Fin S.dim) :
    ContMDiffOn S.model 𝓘(ℝ, Model N) ∞ (fun x =>
      mfderiv S.model 𝓘(ℝ, Model N) (normalCoords A a) x (coordinateFrame a x i))
      (patch A a) := by
  intro x hx
  have he := (normalCoords_smooth A a).contMDiffAt ((patch_open A a).mem_nhds hx)
  have ht := he.contMDiffAt_tangentMap (m := ∞)
    (X := (⟨x, coordinateFrame a x i⟩ : TangentBundle S.model S)) (by simp)
  have h := ht.comp x ((coordinateFrame_smooth a i).contMDiffAt
    ((isOpen_extChartAt_source a).mem_nhds hx.1))
  exact ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) (Model N)
    (modelWithCornersSelf ℝ (Model N)) _).comp x h).contMDiffWithinAt

theorem coord_smooth {U : Set S} {f : S → Model N}
    (hf : ContMDiffOn S.model 𝓘(ℝ, Model N) ∞ f U) (i : Fin N.dim) :
    ScalarOn S U (fun x => f x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N.dim => ℝ) i).contDiff.contMDiff.comp_contMDiffOn hf

theorem frame_expansion (p y : N) (hy : y ∈ (Sobolev.chart p).source)
    (v : Tangent N y) :
    ∑ i, components p y v i • coordinateFrame p y i = v := by
  have hi := isInvertible_mfderiv_extChartAt (I := N.model) (x := p) (y := y) hy
  let L := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) y
  have he (u : Tangent N y) : L.inverse (L u) = u := hi.inverse_apply_eq.mpr rfl
  apply Function.LeftInverse.injective (show Function.LeftInverse L.inverse L from he)
  have hh (i) : L (coordinateFrame p y i) = Pi.basisFun ℝ (Fin N.dim) i :=
    frame_image p y hy i
  simp only [map_sum, map_smul, hh]
  exact (Pi.basisFun ℝ (Fin N.dim)).sum_repr (L v)

theorem form_along {F : S → N} (hf : Smooth S N F)
    {U : Set S} (p : N) (hp : MapsTo F U (Sobolev.chart p).source)
    {V W : ∀ x, Tangent N (F x)}
    (hv : ∀ i, ScalarOn S U (fun x => components p (F x) (V x) i))
    (hw : ∀ i, ScalarOn S U (fun x => components p (F x) (W x) i))
    (B : ∀ y : N, Form y)
    (hb : ∀ i j, ScalarOn N (Sobolev.chart p).source (fun y =>
      B y (coordinateFrame p y i) (coordinateFrame p y j))) :
    ScalarOn S U (fun x => B (F x) (V x) (W x)) := by
  have h : ScalarOn S U (fun x => ∑ i, components p (F x) (V x) i *
      ∑ j, components p (F x) (W x) j *
        B (F x) (coordinateFrame p (F x) i) (coordinateFrame p (F x) j)) := by
    apply contMDiffOn_finsetSum
    intro i _
    apply smooth_mul (hv i)
    apply contMDiffOn_finsetSum
    intro j _
    exact smooth_mul (hw j) (ContMDiffOn.comp
      (hb i j) (ContMDiff.contMDiffOn hf) hp)
  apply h.congr
  intro x hx
  conv_lhs =>
    rw [← frame_expansion p _ (hp hx) (V x), ← frame_expansion p _ (hp hx) (W x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem second_smooth_of_components (a : S)
    (hn : ∀ i k, ScalarOn S (patch A a) (fun x =>
      components (A.F a) (A.F x) (A.normalDerivative x (coordinateFrame a x i)) k))
    (i j : Fin S.dim) :
    ScalarOn S (patch A a) (fun x => secondForm A x (coordinateFrame a x i)
      (coordinateFrame a x j)) :=
  form_along A.immersion.1 (A.F a) (fun _ hx => hx.2)
    (V := fun x => A.normalDerivative x (coordinateFrame a x i)) (W := imageField A a j)
    (hn i) (coord_smooth (smooth_components (patch_open A a) (image_smooth A a j)
      (A.F a) (fun _ hx => hx.2))) g.g
    (fun k l => g.smooth _ (isOpen_extChartAt_source (A.F a)) _ _
      (coordinateFrame_smooth _ k) (coordinateFrame_smooth _ l))

theorem normal_components_of_symbol (a : S)
    (Γ : Fin N.dim → ∀ y : N, Form y)
    (hΓ : ∀ k i j, ScalarOn N (Sobolev.chart (A.F a)).source (fun y =>
      Γ k y (coordinateFrame (A.F a) y i) (coordinateFrame (A.F a) y j)))
    (he : ∀ x ∈ patch A a, ∀ i k,
      components (A.F a) (A.F x) (A.normalDerivative x (coordinateFrame a x i)) k =
        mfderiv S.model 𝓘(ℝ, Model N) (normalCoords A a) x (coordinateFrame a x i) k +
        Γ k (A.F x) (imageField A a i x) (A.nu x))
    (i : Fin S.dim) (k : Fin N.dim) :
    ScalarOn S (patch A a) (fun x =>
      components (A.F a) (A.F x) (A.normalDerivative x (coordinateFrame a x i)) k) := by
  have h := form_along A.immersion.1 (A.F a) (U := patch A a) (fun _ hx => hx.2)
    (V := imageField A a i) (W := A.nu)
    (coord_smooth (smooth_components (patch_open A a) (image_smooth A a i)
      (A.F a) (fun _ hx => hx.2))) (coord_smooth (normalCoords_smooth A a)) (Γ k) (hΓ k)
  exact (ContMDiffOn.add (coord_smooth (normalCoords_derivative A a i) k) h).congr
    (fun x hx => he x hx i k)

theorem curvature_along (hc : CurvatureComponents g) :
    ∃ R : ∀ x : S, Form (A.F x),
      (∀ x u v, rm g (A.F x) u (A.nu x) (A.nu x) v = R x u v) ∧
      ∀ a i j, ScalarOn S (patch A a) (fun x =>
        R x (coordinateFrame (A.F a) (A.F x) i) (coordinateFrame (A.F a) (A.F x) j)) := by
  obtain ⟨T, he, ht⟩ := hc
  refine ⟨fun x => T (A.F x) (A.nu x) (A.nu x), fun x u v => he _ _ _ _ _, ?_⟩
  intro a i j
  let b := coordinateFrame (A.F a)
  let B (y : N) : Form y := LinearMap.mk₂ ℝ
    (fun v w => T y v w (b y i) (b y j))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  exact form_along A.immersion.1 (A.F a) (U := patch A a) (fun _ hx => hx.2)
    (V := A.nu) (W := A.nu) (coord_smooth (normalCoords_smooth A a))
    (coord_smooth (normalCoords_smooth A a)) B (fun k l => ht _ _ (coordinateFrame_smooth (A.F a)) k l i j)

def NormalChange : Prop :=
  ∀ a x, x ∈ patch A a → ∀ i k,
    components (A.F a) (A.F x) (A.normalDerivative x (coordinateFrame a x i)) k =
      mfderiv S.model 𝓘(ℝ, Model N) (normalCoords A a) x (coordinateFrame a x i) k +
      symbol g (A.F a) (A.F x) k (imageField A a i x) (A.nu x)

theorem smooth_potential_of_components (hc : CurvatureComponents g)
    (hg : ConnectionComponents g) (hn : NormalChange A) :
    ScalarOn S univ (fun x => -A.potential x) := by
  obtain ⟨R, eqR, hr⟩ := curvature_along A hc
  refine potential_of_forms A (secondForm A) R (fun _ _ _ => rfl) eqR ?_ hr
  intro a
  obtain ⟨Γ, he, hs⟩ := hg (A.F a)
  apply second_smooth_of_components
  apply normal_components_of_symbol A a Γ (hs _ (coordinateFrame_smooth (A.F a)))
  intro x hx i k
  rw [hn a x hx i k, he _ hx.2]

section Transition
open Bundle

theorem transition_smooth (p q y : N) (hp : y ∈ (Sobolev.chart p).source)
    (hq : y ∈ (Sobolev.chart q).source) :
    ContMDiffAt N.model 𝓘(ℝ, Model N →L[ℝ] Model N) ∞ (transition p q) y := by
  unfold transition
  apply contMDiffAt_coordChangeL
  · rwa [Sobolev.chart, extChartAt_source] at hp
  · rwa [Sobolev.chart, extChartAt_source] at hq

theorem transition_apply (p q y : N) (hp : y ∈ (Sobolev.chart p).source)
    (hq : y ∈ (Sobolev.chart q).source) (v : Tangent N y) :
    transition p q y (components p y v) = components q y v := by
  let e := trivializationAt (Model N) (TangentSpace N.model) p
  let f := trivializationAt (Model N) (TangentSpace N.model) q
  have he : y ∈ e.baseSet := by rwa [Sobolev.chart, extChartAt_source] at hp
  have hf : y ∈ f.baseSet := by rwa [Sobolev.chart, extChartAt_source] at hq
  change (e.coordChangeL ℝ f y) _ = _
  rw [← e.comp_continuousLinearEquivAt_eq_coord_change f ⟨he, hf⟩]
  have H (a : N) (ha : y ∈ (chartAt _ a).source) :
      (trivializationAt (Model N) (TangentSpace N.model) a).continuousLinearEquivAt ℝ y ha v =
        components a y v := by
    rw [show components a y v = _ from
      (congrArg (fun L : Tangent N y →L[ℝ] Model N => L v)
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := N.model)
          (x₀ := a) (x := y) ha)).symm]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ha]; rfl
  rw [← H p he, ← H q hf, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem derivative_eval {T : S → Model N →L[ℝ] Model N} {u : S → Model N} {x : S}
    (ht : ContMDiffAt S.model 𝓘(ℝ, Model N →L[ℝ] Model N) ∞ T x)
    (hu : ContMDiffAt S.model 𝓘(ℝ, Model N) ∞ u x) (v : Tangent S x) :
    mvfderiv S.model (fun y => T y (u y)) x v =
      T x (mvfderiv S.model u x v) +
      mvfderiv S.model T x v (u x) := by
  have t := ht.mdifferentiableAt (by simp)
  have w := hu.mdifferentiableAt (by simp)
  rw [((ht.clm_apply hu).mdifferentiableAt (by simp)).mvfderiv, t.mvfderiv, w.mvfderiv]
  have h := fderivWithin_clm_apply
    (S.model.uniqueDiffOn _ (mem_range_self _))
    t.differentiableWithinAt_writtenInExtChartAt w.differentiableWithinAt_writtenInExtChartAt
  have ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : S → E) :
      writtenInExtChartAt S.model 𝓘(ℝ, E) x f (extChartAt S.model x x) = f x := by
    change f ((extChartAt S.model x).symm (extChartAt S.model x x)) = _
    rw [extChartAt_to_inv]
  erw [ev T, ev u] at h
  exact congrArg (fun L : Model S →L[ℝ] Model N => L v) h

theorem component_freeze (p y z : N) (hz : z ∈ (Sobolev.chart p).source)
    (w : Tangent N y) : components p z (freeze p y w z) = components p y w := by
  have hi := isInvertible_mfderiv_extChartAt (I := N.model) (x := p) (y := z) hz
  exact (hi.inverse_apply_eq.mp rfl).symm

theorem normal_transition (a x : S) (hx : x ∈ patch A a) (u : Tangent S x) :
    mvfderiv S.model (normalCoords A x) x u =
      transition (A.F a) (A.F x) (A.F x) (mvfderiv S.model (normalCoords A a) x u) +
      mvfderiv N.model (transition (A.F a) (A.F x)) (A.F x)
        (mfderiv S.model N.model A.F x u) (normalCoords A a x) := by
  let T := transition (A.F a) (A.F x)
  have ht := transition_smooth (A.F a) (A.F x) (A.F x) hx.2 (mem_extChartAt_source _)
  have hf := (show ContMDiff S.model N.model ∞ A.F from A.immersion.1) x
  have hu := (normalCoords_smooth A a).contMDiffAt ((patch_open A a).mem_nhds hx)
  have he : normalCoords A x =ᶠ[𝓝 x] fun y => (T ∘ A.F) y (normalCoords A a y) := by
    filter_upwards [(patch_open A a).mem_nhds hx,
      hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := N.model) (A.F x))] with y hy hz
    exact (transition_apply (A.F a) (A.F x) _ hy.2 hz (A.nu y)).symm
  have hh := derivative_eval (ht.comp x hf) hu u
  rw [mvfderiv_comp_apply x (ht.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) u] at hh
  exact (congrArg (fun L : Tangent S x →L[ℝ] Model N => L u)
    (he.mfderiv_eq (I := S.model) (I' := 𝓘(ℝ, Model N)))).trans hh

theorem components_injective (p y : N) (hy : y ∈ (Sobolev.chart p).source) :
    Function.Injective (components p y) := by
  intro v w h
  rw [← frame_expansion p y hy v, ← frame_expansion p y hy w, h]

theorem components_add (p y : N) (v w : Tangent N y) :
    components p y (v + w) = components p y v + components p y w :=
  map_add (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) y) v w

theorem normal_change_of_frozen (hc : FrozenChange g) : NormalChange A := by
  intro a x hx i k
  let p := A.F a
  let y := A.F x
  let u := coordinateFrame a x i
  let v := imageField A a i x
  let c := mvfderiv S.model (normalCoords A a) x u
  let b := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) y).inverse c
  have hb : components p y b = c := by
    have hi := isInvertible_mfderiv_extChartAt (I := N.model) (x := p) (y := y) hx.2
    exact (hi.inverse_apply_eq.mp rfl).symm
  have hd : components y y (A.normalDerivative x u) =
      mvfderiv S.model (normalCoords A x) x u +
      components y y (leviCivita g (Geometry.extend y (A.nu x)) y v) := by
    unfold Hypersurface.normalDerivative
    rw [components_add]
    congr 1
    have hi := isInvertible_mfderiv_extChartAt (I := N.model) (x := y) (y := y)
      (mem_extChartAt_source y)
    exact (hi.inverse_apply_eq.mp rfl).symm
  have he : A.normalDerivative x u = b + leviCivita g (freeze p y (A.nu x)) y v := by
    apply components_injective y y (mem_extChartAt_source y)
    rw [hd, normal_transition A a x hx, components_add, hc p y hx.2,
      ← transition_apply p y y hx.2 (mem_extChartAt_source y) b, hb, add_assoc]
    rfl
  change components p y (A.normalDerivative x u) k = c k + components p y
    (leviCivita g (freeze p y (A.nu x)) y v) k
  rw [he, components_add, hb]
  rfl
end Transition

theorem potential_of_ambient
    (hR : ∀ (N : Manifold) (G : RiemannianMetric N), CurvatureComponents G)
    (hΓ : ∀ (N : Manifold) (G : RiemannianMetric N), ConnectionComponents G ∧ FrozenChange G) :
    PotentialInput := by
  intro S N _ G A _
  exact smooth_potential_of_components A (hR N G) (hΓ N G).1
    (normal_change_of_frozen A (hΓ N G).2)

theorem assemble_potential
    (lc : ∀ (N : Manifold) (G : RiemannianMetric N), LeviCalculus G)
    (curv : ∀ (N : Manifold) (G : RiemannianMetric N), LeviCalculus G → CurvatureComponents G)
    (coeff : ∀ (N : Manifold) (G : RiemannianMetric N), LeviCalculus G →
      ConnectionComponents G ∧ FrozenChange G) :
    PotentialInput :=
  potential_of_ambient (fun N G => curv N G (lc N G)) (fun N G => coeff N G (lc N G))

section LocalConnection

variable {G : RiemannianMetric M} {U : Set M}

theorem field_sum {ι : Type} (s : Finset ι) (Y : ι → TangentField M)
    (h : ∀ i, VectorFieldOn M U (Y i)) : VectorFieldOn M U (∑ i ∈ s, Y i) := by
  unfold VectorFieldOn
  simp only [Finset.sum_apply]
  exact ContMDiffOn.sum_section (t := Y) (fun i _ => h i)

theorem field_scalar {f : M → ℝ} {Y : TangentField M}
    (hf : ScalarOn M U f) (hy : VectorFieldOn M U Y) : VectorFieldOn M U (f • Y) :=
  ContMDiffOn.smul_section hf hy

theorem field_coeff {Y : TangentField M} (ho : IsOpen U)
    (hy : VectorFieldOn M U Y) (p : M) (hs : U ⊆ (Sobolev.chart p).source)
    (i : Fin M.dim) : ScalarOn M U (fun z => components p z (Y z) i) :=
  coord_smooth (N := M) (smooth_components (F := id) (V := Y) ho hy p hs) i

theorem levi_sum (lc : LeviCalculus G) (ho : IsOpen U) {y : M} (hy : y ∈ U)
    (v : Tangent M y) {ι : Type} (s : Finset ι) (Y : ι → TangentField M)
    (h : ∀ i, VectorFieldOn M U (Y i)) :
    leviCivita G (∑ i ∈ s, Y i) y v = ∑ i ∈ s, leviCivita G (Y i) y v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : VectorFieldOn M U (0 : TangentField M) := by
      simpa only [Finset.sum_empty] using field_sum (∅ : Finset ι) Y h
    have e := lc.add U ho 0 0 hz hz y hy v
    rw [zero_add] at e
    simpa only [Finset.sum_empty] using (add_left_cancel
      (show leviCivita G 0 y v + leviCivita G 0 y v = leviCivita G 0 y v + 0 by
        rw [← e, add_zero]))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      lc.add U ho _ _ (h i) (field_sum s Y h) y hy, ih]

def connectionEntry (G : RiemannianMetric M) (p y : M) (v : Tangent M y)
    (i k : Fin M.dim) :=
  components p y (leviCivita G (fun z => coordinateFrame p z i) y v) k

theorem levi_in_chart (lc : LeviCalculus G) (ho : IsOpen U)
    (p : M) (hs : U ⊆ (Sobolev.chart p).source)
    (Y : TangentField M) (hY : VectorFieldOn M U Y)
    (y : M) (hy : y ∈ U) (v : Tangent M y) (k : Fin M.dim) :
    components p y (leviCivita G Y y v) k =
      d (fun z => components p z (Y z) k) y v +
      ∑ i, components p y (Y y) i * connectionEntry G p y v i k := by
  let E := fun i z => coordinateFrame p z i
  let c := fun i z => components p z (Y z) i
  have hE (i) : VectorFieldOn M U (E i) := (coordinateFrame_smooth p i).mono hs
  have hc (i) : ScalarOn M U (c i) := field_coeff ho hY p hs i
  let Z : Fin M.dim → TangentField M := fun i => c i • E i
  have hz (i) : VectorFieldOn M U (Z i) := field_scalar (hc i) (hE i)
  have he : ∀ᶠ z in 𝓝 y, Y z = (∑ i, Z i) z := by
    filter_upwards [ho.mem_nhds hy] with z hz'
    rw [Finset.sum_apply]
    exact (frame_expansion p z (hs hz') (Y z)).symm
  let L : Tangent M y →ₗ[ℝ] ℝ :=
    (LinearMap.proj k).comp (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model p) y).toLinearMap
  have hL (i) : L (E i y) = if i = k then 1 else 0 := by
    change components p y (coordinateFrame p y i) k = _
    rw [frame_image p y (hs hy)]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  change L (leviCivita G Y y v) = _
  rw [lc.local_eq y Y _ he v, levi_sum lc ho hy v _ Z hz, map_sum]
  have hterm (i) : L (leviCivita G (Z i) y v) =
      c i y * connectionEntry G p y v i k + d (c i) y v * (if i = k then 1 else 0) := by
    unfold Z
    rw [lc.leibniz U ho _ _ (hc i) (hE i) y hy, map_add, map_smul, map_smul, hL]
    rfl
  simp only [hterm, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [add_comm]

theorem freeze_smooth (p y : M) (w : Tangent M y) :
    VectorFieldOn M (Sobolev.chart p).source (freeze p y w) := by
  let b := freeze p y w p
  have h : components p p b = components p y w := component_freeze p y p
    (mem_extChartAt_source p) w
  have he : freeze p y w = Geometry.extend p b := by
    funext z
    unfold freeze Geometry.extend
    rw [h]
  rw [he]
  exact extend_smooth p b

theorem symbol_sum (lc : LeviCalculus G) (p y : M) (hy : y ∈ (Sobolev.chart p).source)
    (k : Fin M.dim) (v w : Tangent M y) :
    symbol G p y k v w =
      ∑ i, components p y w i * connectionEntry G p y v i k := by
  have h : (fun z => components p z (freeze p y w z) k) =ᶠ[𝓝 y]
      fun _ => components p y w k := by
    filter_upwards [(isOpen_extChartAt_source p (I := M.model)).mem_nhds hy] with z hz
    rw [component_freeze p y z hz]
  have hd : d (fun z => components p z (freeze p y w z) k) y v = 0 := by
    unfold d
    rw [h.mfderiv_eq, mfderiv_const]
    rfl
  unfold symbol
  rw [levi_in_chart lc (isOpen_extChartAt_source p) p (Subset.rfl)
    _ (freeze_smooth p y w) y hy, hd, zero_add, component_freeze p y y hy]

theorem transition_deriv (p y : M) (hy : y ∈ (Sobolev.chart p).source)
    (v w : Tangent M y) (k : Fin M.dim) :
    d (fun z => components y z (freeze p y w z) k) y v =
      mvfderiv M.model (transition p y) y v (components p y w) k := by
  let E : (Model M →L[ℝ] Model M) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) k).comp
      (ContinuousLinearMap.apply ℝ (Model M) (components p y w))
  have h : (fun z => components y z (freeze p y w z) k) =ᶠ[𝓝 y] E ∘ transition p y := by
    filter_upwards [(isOpen_extChartAt_source p (I := M.model)).mem_nhds hy,
      extChartAt_source_mem_nhds (I := M.model) y] with z hp hz
    rw [← transition_apply p y z hp hz, component_freeze p y z hp]
    rfl
  have ht := transition_smooth p y y hy (mem_extChartAt_source _)
  unfold d
  rw [h.mfderiv_eq]
  have he := mvfderiv_comp_apply y (E.contDiff.contMDiff.mdifferentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) (transition p y y))
    (ht.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv, E.fderiv] at he
  exact he

theorem frozen_change (lc : LeviCalculus G) : FrozenChange G := by
  intro p y hy v w
  let V := (Sobolev.chart p).source ∩ (Sobolev.chart y).source
  have ho : IsOpen V := (isOpen_extChartAt_source p).inter (isOpen_extChartAt_source y)
  have hm : y ∈ V := ⟨hy, mem_extChartAt_source y⟩
  have hw : freeze p y w y = w :=
    components_injective p y hy (component_freeze p y y hy w)
  funext k
  change components y y (leviCivita G (freeze p y w) y v) k =
    mvfderiv M.model (transition p y) y v (components p y w) k + symbol G y y k v w
  rw [levi_in_chart lc ho y inter_subset_right _ ((freeze_smooth p y w).mono
    inter_subset_left) y hm, transition_deriv p y hy, hw,
    symbol_sum lc y y hm.2]

def componentMap (p y : M) (k : Fin M.dim) : Cotangent M y :=
  (LinearMap.proj k).comp (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model p) y).toLinearMap

theorem connection_components (lc : LeviCalculus G) : ConnectionComponents G := by
  classical
  intro p
  let V := (Sobolev.chart p).source
  let E := fun i z => coordinateFrame p z i
  have ho : IsOpen V := isOpen_extChartAt_source p
  have hE (i) : VectorFieldOn M V (E i) := coordinateFrame_smooth p i
  have hL (y : M) (i : Fin M.dim) :
      ∃ L : Tangent M y →ₗ[ℝ] Tangent M y, y ∈ V →
        ∀ v, leviCivita G (E i) y v = L v := by
    by_cases h : y ∈ V
    · obtain ⟨L, he⟩ := lc.linear V ho _ (hE i) y h
      exact ⟨L, fun _ => he⟩
    exact ⟨0, fun hy => (h hy).elim⟩
  choose L hL' using hL
  let Γ (k : Fin M.dim) (y : M) : Form y :=
    ∑ i, (productForm (componentMap p y i) ((componentMap p y k).comp (L y i))).flip
  have he (y : M) (hy : y ∈ V) (k : Fin M.dim) (v w : Tangent M y) :
      Γ k y v w = ∑ i, components p y w i * connectionEntry G p y v i k := by
    simp only [Γ, LinearMap.sum_apply, LinearMap.flip_apply, productForm,
      LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hL' y i hy]
    rfl
  refine ⟨Γ, fun y hy k v w => (symbol_sum lc p y hy k v w).trans
    (he y hy k v w).symm, ?_⟩
  intro b hb k i j
  have hs : ScalarOn M V (fun y => ∑ l, components p y (b y j) l *
      connectionEntry G p y (b y i) l k) := by
    apply contMDiffOn_finsetSum
    intro l _
    exact smooth_mul (field_coeff ho (hb j) p Subset.rfl l)
      (field_coeff ho (lc.smooth V ho _ _ (hb i) (hE l)) p Subset.rfl k)
  exact ContMDiffOn.congr hs (fun y hy => he y hy k _ _)

theorem connectionComponents (M : Manifold) (G : RiemannianMetric M)
    (lc : LeviCalculus G) : ConnectionComponents G ∧ FrozenChange G :=
  ⟨connection_components lc, frozen_change lc⟩

end LocalConnection

section Koszul
open VectorField
variable (G : RiemannianMetric M) {U : Set M} {x : M}
  {X Y Z W : TangentField M} {f : M → ℝ}

def K (X Y Z : TangentField M) (x : M) :=
  (d (fun y => G.g y (Y y) (Z y)) x (X x) +
   d (fun y => G.g y (Z y) (X y)) x (Y x) -
   d (fun y => G.g y (X y) (Y y)) x (Z x) -
   G.g x (X x) (bracket Y Z x) + G.g x (Y x) (bracket Z X x) +
   G.g x (Z x) (bracket X Y x)) / 2

theorem vf_diff (ho : IsOpen U) (hx : x ∈ U) (h : VectorFieldOn M U X) :
    MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y, X y⟩ : TangentBundle M.model M)) x :=
  (h.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

theorem sc_diff (ho : IsOpen U) (hx : x ∈ U) (h : ScalarOn M U f) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x :=
  (h.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

theorem d_mul {p q : M → ℝ} (hp : MDifferentiableAt M.model 𝓘(ℝ, ℝ) p x)
    (hq : MDifferentiableAt M.model 𝓘(ℝ, ℝ) q x) (u : Tangent M x) :
    d (fun y => p y * q y) x u = p x * d q x u + q x * d p x u :=
  congrArg (fun L : Tangent M x →L[ℝ] ℝ => L u) (mvfderiv_mul hp hq)

theorem br_mul_left (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f)
    (h : VectorFieldOn M U X) (Y : TangentField M) :
    bracket (f • X) Y x = -(d f x (Y x)) • X x + f x • bracket X Y x :=
  mlieBracket_smul_left (sc_diff ho hx hf) (vf_diff ho hx h)

theorem br_mul_right (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f)
    (h : VectorFieldOn M U X) (Y : TangentField M) :
    bracket Y (f • X) x = d f x (Y x) • X x + f x • bracket Y X x :=
  mlieBracket_smul_right (sc_diff ho hx hf) (vf_diff ho hx h)

theorem metric_diff (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => G.g y (X y) (Y y)) x :=
  sc_diff ho hx (G.smooth _ ho _ _ hX hY)

local instance smooth2 (N : Manifold) : IsManifold N.model (minSmoothness ℝ 2) N := by
  simp only [minSmoothness_of_isRCLikeNormedField]
  infer_instance

theorem bracket_smooth (ho : IsOpen U) (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) : VectorFieldOn M U (bracket X Y) := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  have : IsManifold M.model ((⊤ : ℕ∞) + 1) M := by simp; infer_instance
  exact ContMDiffAt.mlieBracket_vectorField (n := ⊤) (m := ⊤)
    (hX.contMDiffAt (ho.mem_nhds hy)) (hY.contMDiffAt (ho.mem_nhds hy)) (by simp)

theorem scalar_d_smooth (ho : IsOpen U) (hf : ScalarOn M U f)
    (hX : VectorFieldOn M U X) : ScalarOn M U (fun x => d f x (X x)) := by
  intro y hy
  have ht := (hf.contMDiffAt (ho.mem_nhds hy)).contMDiffAt_tangentMap (m := ∞)
    (X := (⟨y, X y⟩ : TangentBundle M.model M)) (by simp)
  have h := ht.comp y (hX.contMDiffAt (ho.mem_nhds hy))
  exact ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ
    (modelWithCornersSelf ℝ ℝ) _).comp y h).contMDiffWithinAt

theorem K_add1 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    K G (X + W) Y Z x =
      K G X Y Z x + K G W Y Z x := by
  unfold K
  unfold bracket
  simp only [mlieBracket_add_left (vf_diff ho hx hX) (vf_diff ho hx hW),
    mlieBracket_add_right (vf_diff ho hx hX) (vf_diff ho hx hW),
    Pi.add_apply, map_add, LinearMap.add_apply, d_vec_add,
    d_add x (metric_diff G ho hx hZ hX) (metric_diff G ho hx hZ hW),
    d_add x (metric_diff G ho hx hX hY) (metric_diff G ho hx hW hY)]
  ring

theorem K_smul1 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    K G (f • X) Y Z x =
      f x * K G X Y Z x := by
  unfold K
  simp only [br_mul_left ho hx hf hX, br_mul_right ho hx hf hX,
    Pi.smul_apply', map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, d_vec_smul,
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hZ hX),
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hX hY)]
  rw [G.symm x (X x) (Y x)]
  ring

theorem K_add2 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    K G X (Y + W) Z x =
      K G X Y Z x + K G X W Z x := by
  unfold K
  unfold bracket
  simp only [mlieBracket_add_left (vf_diff ho hx hY) (vf_diff ho hx hW),
    mlieBracket_add_right (vf_diff ho hx hY) (vf_diff ho hx hW),
    Pi.add_apply, map_add, LinearMap.add_apply, d_vec_add,
    d_add x (metric_diff G ho hx hY hZ) (metric_diff G ho hx hW hZ),
    d_add x (metric_diff G ho hx hX hY) (metric_diff G ho hx hX hW)]
  ring

theorem K_smul2 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    K G X (f • Y) Z x =
      f x * K G X Y Z x + d f x (X x) * G.g x (Y x) (Z x) := by
  unfold K
  simp only [br_mul_left ho hx hf hY, br_mul_right ho hx hf hY,
    Pi.smul_apply', map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, d_vec_smul,
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hY hZ),
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hX hY)]
  rw [G.symm x (Y x) (Z x)]
  ring

theorem K_add3 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    K G X Y (Z + W) x =
      K G X Y Z x + K G X Y W x := by
  unfold K
  unfold bracket
  simp only [mlieBracket_add_left (vf_diff ho hx hZ) (vf_diff ho hx hW),
    mlieBracket_add_right (vf_diff ho hx hZ) (vf_diff ho hx hW),
    Pi.add_apply, map_add, LinearMap.add_apply, d_vec_add,
    d_add x (metric_diff G ho hx hY hZ) (metric_diff G ho hx hY hW),
    d_add x (metric_diff G ho hx hZ hX) (metric_diff G ho hx hW hX)]
  ring

theorem K_smul3 (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    K G X Y (f • Z) x =
      f x * K G X Y Z x := by
  unfold K
  simp only [br_mul_left ho hx hf hZ, br_mul_right ho hx hf hZ,
    Pi.smul_apply', map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, d_vec_smul,
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hY hZ),
    d_mul (sc_diff ho hx hf) (metric_diff G ho hx hZ hX)]
  rw [G.symm x (Z x) (X x)]
  ring

theorem K_congr {X' Y' Z' : TangentField M} (hx : X =ᶠ[𝓝 x] X')
    (hy : Y =ᶠ[𝓝 x] Y') (hz : Z =ᶠ[𝓝 x] Z') :
    K G X Y Z x = K G X' Y' Z' x := by
  have h {P Q R S : TangentField M} (hp : P =ᶠ[𝓝 x] Q) (hr : R =ᶠ[𝓝 x] S) :
      (fun y => G.g y (P y) (R y)) =ᶠ[𝓝 x] fun y => G.g y (Q y) (S y) := by
    filter_upwards [hp, hr] with y he he'
    rw [he, he']
  unfold K d bracket
  rw [(h hy hz).mfderiv_eq, (h hz hx).mfderiv_eq, (h hx hy).mfderiv_eq,
    hy.mlieBracket_vectorField_eq hz, hz.mlieBracket_vectorField_eq hx,
    hx.mlieBracket_vectorField_eq hy, hx.eq_of_nhds, hy.eq_of_nhds, hz.eq_of_nhds]
  rfl

theorem slot_congr {V : Type} [AddCommGroup V] [Module ℝ V]
    (ho : IsOpen U) (hx : x ∈ U) (hs : U ⊆ (Sobolev.chart x).source)
    (P : TangentField M → V)
    (hlocal : ∀ {A B : TangentField M}, (∀ᶠ y in 𝓝 x, A y = B y) → P A = P B)
    (hadd : ∀ {A B}, VectorFieldOn M U A → VectorFieldOn M U B → P (A + B) = P A + P B)
    (hmul : ∀ {r : M → ℝ} {A}, ScalarOn M U r → VectorFieldOn M U A → P (r • A) = r x • P A)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (he : X x = Y x) :
    P X = P Y := by
  let E := fun i z => coordinateFrame x z i
  have hE (i) : VectorFieldOn M U (E i) := (coordinateFrame_smooth x i).mono hs
  have expand (A : TangentField M) (ha : VectorFieldOn M U A) :
      P A = ∑ i, components x x (A x) i • P (E i) := by
    let c := fun i z => components x z (A z) i
    have hc (i) : ScalarOn M U (c i) := field_coeff ho ha x hs i
    let B : Fin M.dim → TangentField M := fun i => c i • E i
    have hb (i) : VectorFieldOn M U (B i) := field_scalar (hc i) (hE i)
    have heq : ∀ᶠ y in 𝓝 x, A y = (∑ i, B i) y := by
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [Finset.sum_apply]
      exact (frame_expansion x y (hs hy) (A y)).symm
    rw [hlocal heq]
    suffices h : ∀ s : Finset (Fin M.dim), P (∑ i ∈ s, B i) = ∑ i ∈ s, c i x • P (E i) from h _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : VectorFieldOn M U (0 : TangentField M) := by
        simpa only [Finset.sum_empty] using field_sum (∅ : Finset (Fin M.dim)) B hb
      have h := hadd hz hz
      rw [zero_add] at h
      simpa only [Finset.sum_empty] using (add_left_cancel
        (show P 0 + P 0 = P 0 + 0 by rw [← h, add_zero]))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hadd (hb i) (field_sum s B hb), ih, show P (B i) = _ from hmul (hc i) (hE i)]
  rw [expand X hX, expand Y hY, he]

theorem extend_self (x : M) (v : Tangent M x) : Geometry.extend x v x = v :=
  components_injective x x (mem_extChartAt_source x)
    (component_freeze x x x (mem_extChartAt_source x) v)

theorem K_pointwise (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    koszul G Y x (X x) (Z x) = K G X Y Z x := by
  let V := U ∩ (Sobolev.chart x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hy : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have a : VectorFieldOn M V X := hX.mono inter_subset_left
  have b : VectorFieldOn M V Y := hY.mono inter_subset_left
  have c : VectorFieldOn M V Z := hZ.mono inter_subset_left
  have e (v) : VectorFieldOn M V (Geometry.extend x v) := (extend_smooth x v).mono inter_subset_right
  have h₁ : K G (Geometry.extend x (X x)) Y (Geometry.extend x (Z x)) x =
      K G X Y (Geometry.extend x (Z x)) x := by
    apply slot_congr hv hy inter_subset_right
      (fun A => K G A Y (Geometry.extend x (Z x)) x) _ _ _ (e _) a (extend_self _ _)
    · exact fun h => K_congr G h .rfl .rfl
    · exact fun h h' => K_add1 G hv hy h b (e _) h'
    · exact fun h h' => K_smul1 G hv hy h' b (e _) h
  have h₂ : K G X Y (Geometry.extend x (Z x)) x = K G X Y Z x := by
    apply slot_congr hv hy inter_subset_right
      (fun A => K G X Y A x) _ _ _ (e _) c (extend_self _ _)
    · exact fun h => K_congr G .rfl .rfl h
    · exact fun h h' => K_add3 G hv hy a b h h'
    · exact fun h h' => K_smul3 G hv hy a b h' h
  rw [← h₂, ← h₁]
  simp only [koszul, K, extend_self]

theorem K_frozen (Y : TangentField M) (x : M) (v w : Tangent M x) :
    koszul G Y x v w = K G (Geometry.extend x v) Y (Geometry.extend x w) x := by
  simp only [koszul, K, extend_self]

theorem K_smooth (ho : IsOpen U) (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    ScalarOn M U (K G X Y Z) := by
  unfold K
  simp only [div_eq_mul_inv]
  apply smooth_mul _ contMDiffOn_const
  exact (((((scalar_d_smooth ho (G.smooth U ho _ _ hY hZ) hX).add
    (scalar_d_smooth ho (G.smooth U ho _ _ hZ hX) hY)).sub
    (scalar_d_smooth ho (G.smooth U ho _ _ hX hY) hZ)).sub
    (G.smooth U ho _ _ hX (bracket_smooth ho hY hZ))).add
    (G.smooth U ho _ _ hY (bracket_smooth ho hZ hX))).add
    (G.smooth U ho _ _ hZ (bracket_smooth ho hX hY))

theorem recover_in_frame (b : Frame M x) (v : Tangent M x) :
    ∑ i, ∑ j, ((gram G x b)⁻¹ i j * G.g x v (b j)) • b i = v := by
  let A := gram G x b
  have eq : A.mulVec (b.equivFun v) = fun j => G.g x v (b j) := by
    ext j
    rw [G.symm]
    conv_rhs => rhs; rw [← b.sum_repr v]
    simp only [Matrix.mulVec, dotProduct, A, gram, Matrix.of_apply, map_sum, map_smul,
      smul_eq_mul, Module.Basis.equivFun_apply, mul_comm]
  have h := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr
    (gram_positive G x b).det_pos.ne')
  simp_rw [← Finset.sum_smul]
  change ∑ i, (A⁻¹.mulVec (fun j => G.g x v (b j))) i • b i = _
  rw [← eq, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact b.sum_repr v

theorem sharp_apply (l : Cotangent M x) :
    sharp G x l = (flatEquiv G x).symm l := by
  let v := (flatEquiv G x).symm l
  have he : G.g x v = l := (flatEquiv G x).apply_symm_apply _
  exact (congrArg (fun r : Cotangent M x => sharp G x r) he.symm).trans
    (recover_in_frame G (basis x) v)

theorem levi_pair (ho : IsOpen U) (hx : x ∈ U) (hy : VectorFieldOn M U Y)
    (v w : Tangent M x) :
    G.g x (leviCivita G Y x v) w = koszul G Y x v w := by
  let V := U ∩ (Sobolev.chart x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have e (u) : VectorFieldOn M V (Geometry.extend x u) := (extend_smooth x u).mono inter_subset_right
  have h : VectorFieldOn M V Y := hy.mono inter_subset_left
  let l : Cotangent M x := {
    toFun := koszul G Y x v
    map_add' a b := by
      simp only [K_frozen, extend_add]
      exact K_add3 G hv hm (e v) h (e a) (e b)
    map_smul' r a := by
      simp only [K_frozen, extend_smul, RingHom.id_apply]
      have he : r • Geometry.extend x a = (fun _ : M => r) • Geometry.extend x a := rfl
      rw [he]
      exact K_smul3 G hv hm (e v) h (e a) (f := fun _ => r) contMDiffOn_const }
  change G.g x (sharp G x l) w = l w
  rw [sharp_apply]
  exact DFunLike.congr_fun ((flatEquiv G x).apply_symm_apply l) w

theorem levi_smooth (ho : IsOpen U) (ha : VectorFieldOn M U X) (hb : VectorFieldOn M U Y) :
    VectorFieldOn M U (nabla G X Y) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro a ha'
  refine ⟨(Sobolev.chart a).source, isOpen_extChartAt_source a, mem_extChartAt_source a, ?_⟩
  let V := U ∩ (Sobolev.chart a).source
  let E := fun i z => coordinateFrame a z i
  have hV : IsOpen V := ho.inter (isOpen_extChartAt_source a)
  have hE (i) : VectorFieldOn M V (E i) := (coordinateFrame_smooth a i).mono inter_subset_right
  have hX : VectorFieldOn M V X := ha.mono inter_subset_left
  have hY : VectorFieldOn M V Y := hb.mono inter_subset_left
  let c := fun i j z => (gram G z (coordinateFrame a z))⁻¹ i j * K G X Y (E j) z
  have hc (i j) : ScalarOn M V (c i j) :=
    smooth_mul ((inverse_smooth G a i j).mono inter_subset_right)
      (K_smooth G hV hX hY (hE j))
  have hs : VectorFieldOn M V (∑ i, ∑ j, (c i j) • E i) :=
    field_sum _ _ fun i => field_sum _ _ fun j => field_scalar (hc i j) (hE i)
  apply ContMDiffOn.congr hs
  intro z hz
  have he (j) : K G X Y (E j) z = G.g z (nabla G X Y z) (E j z) :=
    ((levi_pair G hV hz hY (X z) (E j z)).trans (K_pointwise G hV hz hX hY (hE j))).symm
  have eq : (∑ i, ∑ j, c i j • E i) z = nabla G X Y z := by
    simp only [Finset.sum_apply, Pi.smul_apply', c, he]
    exact recover_in_frame G (coordinateFrame a z) _
  rw [eq]

theorem pair_ext {v w : Tangent M x} (h : ∀ u, G.g x v u = G.g x w u) : v = w :=
  (flatEquiv G x).injective (LinearMap.ext h)

theorem leviCalculus (N : Manifold) (g : RiemannianMetric N) : LeviCalculus g := by
  refine ⟨fun U ho X Y => levi_smooth g ho, ?_, ?_, ?_, ?_⟩
  · intro U ho Y hY x hx
    let V := U ∩ (Sobolev.chart x).source
    have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
    have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have e (u) : VectorFieldOn N V (Geometry.extend x u) := (extend_smooth x u).mono inter_subset_right
    have h : VectorFieldOn N V Y := hY.mono inter_subset_left
    refine ⟨{ toFun := leviCivita g Y x, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro u v
      apply pair_ext g
      intro w
      simp only [map_add, LinearMap.add_apply, levi_pair g ho hx hY, K_frozen, extend_add]
      exact K_add1 g hv hm (e u) h (e w) (e v)
    · intro r u
      apply pair_ext g
      intro w
      simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, levi_pair g ho hx hY,
        K_frozen, extend_smul]
      exact K_smul1 g hv hm (e u) h (e w) (f := fun _ => r) contMDiffOn_const
  · intro U ho Y Z hY hZ x hx v
    apply pair_ext g
    intro w
    let V := U ∩ (Sobolev.chart x).source
    have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
    have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have e (u) : VectorFieldOn N V (Geometry.extend x u) := (extend_smooth x u).mono inter_subset_right
    have h : VectorFieldOn N U (Y + Z) := ContMDiffOn.add_section hY hZ
    simp only [map_add, LinearMap.add_apply, levi_pair g ho hx hY, levi_pair g ho hx hZ,
      levi_pair g ho hx h, K_frozen]
    exact K_add2 g hv hm (e v) (hY.mono inter_subset_left) (e w) (hZ.mono inter_subset_left)
  · intro U ho f Y hf hY x hx v
    apply pair_ext g
    intro w
    let V := U ∩ (Sobolev.chart x).source
    have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
    have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have e (u) : VectorFieldOn N V (Geometry.extend x u) := (extend_smooth x u).mono inter_subset_right
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      levi_pair g ho hx hY, levi_pair g ho hx (field_scalar hf hY), K_frozen]
    simpa only [extend_self] using
      K_smul2 g hv hm (e v) (hY.mono inter_subset_left) (e w) (hf.mono inter_subset_left)
  · intro y Y Z he v
    have h : koszul g Y y v = koszul g Z y v := by
      funext w
      rw [K_frozen, K_frozen]
      exact K_congr g .rfl he .rfl
    exact congrArg (sharp g y) h
end Koszul

section Curvature
open VectorField
variable {G : RiemannianMetric M} {U : Set M} {x : M}
  {X Y Z W : TangentField M} {f : M → ℝ}

local instance smooth3 (N : Manifold) : IsManifold N.model (minSmoothness ℝ 3) N := by
  simp only [minSmoothness_of_isRCLikeNormedField]
  infer_instance

def act (X : TangentField M) (f : M → ℝ) := fun y => d f y (X y)

/-- A derivation in its second argument. Both the Lie bracket and the connection
have the same product rule, including the terms involving second derivatives. -/
structure RightRules (D : TangentField M → TangentField M → TangentField M) : Prop where
  smooth : ∀ {U}, IsOpen U → ∀ {X Y}, VectorFieldOn M U X → VectorFieldOn M U Y →
    VectorFieldOn M U (D X Y)
  local_eq : ∀ (X : TangentField M) {x : M} {Y Z : TangentField M},
    (∀ᶠ y in 𝓝 x, Y y = Z y) → D X Y x = D X Z x
  add : ∀ {U}, IsOpen U → ∀ {y}, y ∈ U → ∀ (X : TangentField M) {Y Z},
    VectorFieldOn M U Y → VectorFieldOn M U Z → D X (Y + Z) y = D X Y y + D X Z y
  mul : ∀ {U}, IsOpen U → ∀ {y}, y ∈ U → ∀ (X : TangentField M) {f : M → ℝ} {Y},
    ScalarOn M U f → VectorFieldOn M U Y →
    D X (f • Y) y = f y • D X Y y + act X f y • Y y

theorem bracket_rules (M : Manifold) : RightRules (bracket (M := M)) where
  smooth := fun {_} ho {_ _} hX hY => bracket_smooth ho hX hY
  local_eq := by
    intro X x Y Z h
    exact Filter.EventuallyEq.mlieBracket_vectorField_eq .rfl h
  add := fun {_} ho {_} hy _ {_ _} hY hZ => mlieBracket_add_right (vf_diff ho hy hY) (vf_diff ho hy hZ)
  mul := by
    intro U ho y hy X f Y hf hY
    rw [br_mul_right ho hy hf hY, add_comm]
    rfl

theorem nabla_rules (lc : LeviCalculus G) : RightRules (nabla G) where
  smooth := fun {_} ho {_ _} hX hY => lc.smooth _ ho _ _ hX hY
  local_eq := fun X _ _ _ h => lc.local_eq _ _ _ h (X _)
  add := fun {_} ho {_} hy X {_ _} hY hZ => lc.add _ ho _ _ hY hZ _ hy (X _)
  mul := fun {_} ho {_} hy X {_ _} hf hY => lc.leibniz _ ho _ _ hf hY _ hy (X _)

theorem nested_mul {D : TangentField M → TangentField M → TangentField M}
    (r : RightRules D) (ho : IsOpen U) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) (X : TangentField M) :
    D X (D Y (f • Z)) x =
      (f x • D X (D Y Z) x + act X f x • D Y Z x) +
      (act Y f x • D X Z x + act X (act Y f) x • Z x) := by
  have hd : ScalarOn M U (act Y f) := scalar_d_smooth ho hf hY
  have he : ∀ᶠ y in 𝓝 x, D Y (f • Z) y = (f • D Y Z + act Y f • Z) y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact r.mul ho hy Y hf hZ
  rw [r.local_eq X he, r.add ho hx X (field_scalar hf (r.smooth ho hY hZ))
    (field_scalar hd hZ), r.mul ho hx X hf (r.smooth ho hY hZ), r.mul ho hx X hd hZ]

theorem jacobi (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    bracket X (bracket Y Z) x = bracket (bracket X Y) Z x + bracket Y (bracket X Z) x :=
  leibniz_identity_mlieBracket_apply
    ((hX.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))

theorem act_commutator (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    act X (act Y f) x • Z x = act (bracket X Y) f x • Z x + act Y (act X f) x • Z x := by
  have h := jacobi ho hx hX hY (field_scalar hf hZ)
  rw [nested_mul (bracket_rules M) ho hx hY hZ hf, nested_mul (bracket_rules M) ho hx hX hZ hf,
    (bracket_rules M).mul ho hx _ hf hZ, jacobi ho hx hX hY hZ, smul_add] at h
  apply add_left_cancel (a := f x • bracket (bracket X Y) Z x +
    f x • bracket Y (bracket X Z) x + act X f x • bracket Y Z x + act Y f x • bracket X Z x)
  convert h using 1 <;> abel

theorem curv_mul3 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    curvature G X Y (f • Z) x = f x • curvature G X Y Z x := by
  unfold curvature
  rw [nested_mul (nabla_rules lc) ho hx hY hZ hf, nested_mul (nabla_rules lc) ho hx hX hZ hf,
    (nabla_rules lc).mul ho hx _ hf hZ, act_commutator ho hx hX hY hZ hf,
    smul_sub, smul_sub]
  abel

theorem curv_add3 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    curvature G X Y (Z + W) x = curvature G X Y Z x + curvature G X Y W x := by
  have nested {A : TangentField M} (hA : VectorFieldOn M U A) (B : TangentField M) :
      nabla G B (nabla G A (Z + W)) x =
        nabla G B (nabla G A Z) x + nabla G B (nabla G A W) x := by
    have he : ∀ᶠ y in 𝓝 x, nabla G A (Z + W) y = (nabla G A Z + nabla G A W) y := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (nabla_rules lc).add ho hy A hZ hW
    rw [(nabla_rules lc).local_eq B he, (nabla_rules lc).add ho hx B
      (lc.smooth _ ho _ _ hA hZ) (lc.smooth _ ho _ _ hA hW)]
  unfold curvature
  rw [nested hY X, nested hX Y, (nabla_rules lc).add ho hx _ hZ hW]
  abel

theorem nabla_add1 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hZ : VectorFieldOn M U Z) (X W : TangentField M) :
    nabla G (X + W) Z x = nabla G X Z x + nabla G W Z x := by
  obtain ⟨L, he⟩ := lc.linear U ho Z hZ x hx
  simp only [nabla, he, Pi.add_apply, map_add]

theorem nabla_mul1 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hZ : VectorFieldOn M U Z) (f : M → ℝ) (X : TangentField M) :
    nabla G (f • X) Z x = f x • nabla G X Z x := by
  obtain ⟨L, he⟩ := lc.linear U ho Z hZ x hx
  simp only [nabla, he, Pi.smul_apply', map_smul]

theorem curv_add1 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    curvature G (X + W) Y Z x = curvature G X Y Z x + curvature G W Y Z x := by
  have he : ∀ᶠ y in 𝓝 x, nabla G (X + W) Z y = (nabla G X Z + nabla G W Z) y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact nabla_add1 lc ho hy hZ X W
  have hb : nabla G (bracket (X + W) Y) Z x =
      nabla G (bracket X Y) Z x + nabla G (bracket W Y) Z x := by
    obtain ⟨L, hL⟩ := lc.linear U ho Z hZ x hx
    unfold nabla bracket
    rw [mlieBracket_add_left (vf_diff ho hx hX) (vf_diff ho hx hW), hL, map_add, hL, hL]
  unfold curvature
  rw [nabla_add1 lc ho hx (lc.smooth _ ho _ _ hY hZ), (nabla_rules lc).local_eq Y he,
    (nabla_rules lc).add ho hx Y (lc.smooth _ ho _ _ hX hZ) (lc.smooth _ ho _ _ hW hZ), hb]
  abel

theorem curv_mul1 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    curvature G (f • X) Y Z x = f x • curvature G X Y Z x := by
  have he : ∀ᶠ y in 𝓝 x, nabla G (f • X) Z y = (f • nabla G X Z) y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact nabla_mul1 lc ho hy hZ f X
  have hb : nabla G (bracket (f • X) Y) Z x =
      -(act Y f x) • nabla G X Z x + f x • nabla G (bracket X Y) Z x := by
    obtain ⟨L, hL⟩ := lc.linear U ho Z hZ x hx
    unfold nabla act
    rw [br_mul_left ho hx hf hX, hL, map_add, map_smul, map_smul, hL, hL]
  unfold curvature
  rw [nabla_mul1 lc ho hx (lc.smooth _ ho _ _ hY hZ), (nabla_rules lc).local_eq Y he,
    (nabla_rules lc).mul ho hx Y hf (lc.smooth _ ho _ _ hX hZ), hb, neg_smul, smul_sub, smul_sub]
  abel

theorem curv_swap (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hZ : VectorFieldOn M U Z) (X Y : TangentField M) :
    curvature G X Y Z x = -curvature G Y X Z x := by
  obtain ⟨L, hL⟩ := lc.linear U ho Z hZ x hx
  have he : nabla G (bracket X Y) Z x = -nabla G (bracket Y X) Z x := by
    unfold nabla bracket
    rw [mlieBracket_swap_apply, hL, map_neg, hL]
  unfold curvature
  rw [he]
  abel

theorem curv_add2 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    curvature G X (Y + W) Z x = curvature G X Y Z x + curvature G X W Z x := by
  rw [curv_swap lc ho hx hZ X (Y + W), curv_add1 lc ho hx hY hX hZ hW,
    curv_swap lc ho hx hZ X Y, curv_swap lc ho hx hZ X W]
  abel

theorem curv_mul2 (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hf : ScalarOn M U f) :
    curvature G X (f • Y) Z x = f x • curvature G X Y Z x := by
  rw [curv_swap lc ho hx hZ X (f • Y), curv_mul1 lc ho hx hY hX hZ hf,
    curv_swap lc ho hx hZ X Y, smul_neg]

theorem nabla_congr (lc : LeviCalculus G) {X' Y' : TangentField M}
    (hX : X =ᶠ[𝓝 x] X') (hY : Y =ᶠ[𝓝 x] Y') :
    nabla G X Y =ᶠ[𝓝 x] nabla G X' Y' := by
  filter_upwards [hX, hY.eventuallyEq_nhds] with y hx hy
  unfold nabla
  rw [lc.local_eq y Y Y' hy, hx]

theorem curv_congr (lc : LeviCalculus G) {X' Y' Z' : TangentField M}
    (hX : X =ᶠ[𝓝 x] X') (hY : Y =ᶠ[𝓝 x] Y') (hZ : Z =ᶠ[𝓝 x] Z') :
    curvature G X Y Z x = curvature G X' Y' Z' x := by
  have hb : bracket X Y =ᶠ[𝓝 x] bracket X' Y' :=
    hX.mlieBracket_vectorField hY
  unfold curvature
  rw [(nabla_congr lc hX (nabla_congr lc hY hZ)).eq_of_nhds,
    (nabla_congr lc hY (nabla_congr lc hX hZ)).eq_of_nhds,
    (nabla_congr lc hb hZ).eq_of_nhds]

theorem curvature_pointwise (lc : LeviCalculus G) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    curvature G (Geometry.extend x (X x)) (Geometry.extend x (Y x))
      (Geometry.extend x (Z x)) x = curvature G X Y Z x := by
  let V := U ∩ (Sobolev.chart x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hy : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have a : VectorFieldOn M V X := hX.mono inter_subset_left
  have b : VectorFieldOn M V Y := hY.mono inter_subset_left
  have c : VectorFieldOn M V Z := hZ.mono inter_subset_left
  have e (v) : VectorFieldOn M V (Geometry.extend x v) := (extend_smooth x v).mono inter_subset_right
  calc
    _ = curvature G X (Geometry.extend x (Y x)) (Geometry.extend x (Z x)) x := by
      apply slot_congr hv hy inter_subset_right
        (fun A => curvature G A (Geometry.extend x (Y x)) (Geometry.extend x (Z x)) x)
        _ _ _ (e _) a (extend_self _ _)
      · exact fun h => curv_congr lc h .rfl .rfl
      · exact fun h h' => curv_add1 lc hv hy h (e _) (e _) h'
      · exact fun h h' => curv_mul1 lc hv hy h' (e _) (e _) h
    _ = curvature G X Y (Geometry.extend x (Z x)) x := by
      apply slot_congr hv hy inter_subset_right
        (fun A => curvature G X A (Geometry.extend x (Z x)) x)
        _ _ _ (e _) b (extend_self _ _)
      · exact fun h => curv_congr lc .rfl h .rfl
      · exact fun h h' => curv_add2 lc hv hy a h (e _) h'
      · exact fun h h' => curv_mul2 lc hv hy a h' (e _) h
    _ = _ := by
      apply slot_congr hv hy inter_subset_right
        (fun A => curvature G X Y A x) _ _ _ (e _) c (extend_self _ _)
      · exact fun h => curv_congr lc .rfl .rfl h
      · exact fun h h' => curv_add3 lc hv hy a b h h'
      · exact fun h h' => curv_mul3 lc hv hy a b h' h

theorem curvature_smooth (lc : LeviCalculus G) (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    VectorFieldOn M U (curvature G X Y Z) :=
  ContMDiffOn.sub_section (ContMDiffOn.sub_section
    (lc.smooth U ho _ _ hX (lc.smooth U ho _ _ hY hZ))
    (lc.smooth U ho _ _ hY (lc.smooth U ho _ _ hX hZ)))
    (lc.smooth U ho _ _ (bracket_smooth ho hX hY) hZ)

def curvaturePair (lc : LeviCalculus G) (x : M) (v w : Tangent M x) : Form x where
  toFun u := G.g x (curvature G (Geometry.extend x u) (Geometry.extend x v)
    (Geometry.extend x w) x)
  map_add' u t := by
    rw [extend_add, curv_add1 lc (isOpen_extChartAt_source x) (mem_extChartAt_source x)
      (extend_smooth x u) (extend_smooth x v) (extend_smooth x w) (extend_smooth x t),
      map_add]
  map_smul' r u := by
    rw [extend_smul]
    change G.g x (curvature G ((fun _ : M => r) • Geometry.extend x u)
      (Geometry.extend x v) (Geometry.extend x w) x) = _
    rw [curv_mul1 lc (isOpen_extChartAt_source x) (mem_extChartAt_source x)
      (extend_smooth x u) (extend_smooth x v) (extend_smooth x w)
      (f := fun _ => r) contMDiffOn_const, map_smul]
    rfl

def curvatureTensor (lc : LeviCalculus G) (x : M) : FourForm x := by
  have ho : IsOpen (Sobolev.chart x).source := isOpen_extChartAt_source x
  have hx : x ∈ (Sobolev.chart x).source := mem_extChartAt_source x
  refine LinearMap.mk₂ ℝ (curvaturePair lc x) ?_ ?_ ?_ ?_
  · intro v t w
    apply LinearMap.ext
    intro u
    change G.g x (curvature G (Geometry.extend x u) (Geometry.extend x (v+t))
      (Geometry.extend x w) x) = _
    rw [extend_add, curv_add2 lc ho hx (extend_smooth x u) (extend_smooth x v)
      (extend_smooth x w) (extend_smooth x t), map_add]
    rfl
  · intro r v w
    apply LinearMap.ext
    intro u
    change G.g x (curvature G (Geometry.extend x u) (Geometry.extend x (r • v))
      (Geometry.extend x w) x) = _
    rw [extend_smul]
    change G.g x (curvature G (Geometry.extend x u) ((fun _ : M => r) • Geometry.extend x v)
      (Geometry.extend x w) x) = _
    rw [curv_mul2 lc ho hx (extend_smooth x u) (extend_smooth x v)
      (extend_smooth x w) (f := fun _ => r) contMDiffOn_const, map_smul]
    rfl
  · intro v w t
    apply LinearMap.ext
    intro u
    change G.g x (curvature G (Geometry.extend x u) (Geometry.extend x v)
      (Geometry.extend x (w+t)) x) = _
    rw [extend_add, curv_add3 lc ho hx (extend_smooth x u) (extend_smooth x v)
      (extend_smooth x w) (extend_smooth x t), map_add]
    rfl
  · intro r v w
    apply LinearMap.ext
    intro u
    change G.g x (curvature G (Geometry.extend x u) (Geometry.extend x v)
      (Geometry.extend x (r • w)) x) = _
    rw [extend_smul]
    change G.g x (curvature G (Geometry.extend x u) (Geometry.extend x v)
      ((fun _ : M => r) • Geometry.extend x w) x) = _
    rw [curv_mul3 lc ho hx (extend_smooth x u) (extend_smooth x v)
      (extend_smooth x w) (f := fun _ => r) contMDiffOn_const, map_smul]
    rfl

theorem curvatureTensor_apply (lc : LeviCalculus G) (x : M) (v w u z : Tangent M x) :
    curvatureTensor lc x v w u z = rm G x u v w z := by
  unfold curvatureTensor
  rw [LinearMap.mk₂_apply]
  rfl

theorem rm_smooth (lc : LeviCalculus G) (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    ScalarOn M U (fun y => rm G y (X y) (Y y) (Z y) (W y)) := by
  have h := G.smooth U ho _ _ (curvature_smooth lc ho hX hY hZ) hW
  apply ContMDiffOn.congr h
  intro y hy
  unfold rm
  rw [curvature_pointwise lc ho hy hX hY hZ]

theorem pack_curvature (lc : LeviCalculus G) (T : ∀ y : M, FourForm y)
    (he : ∀ y u v w z, rm G y u v w z = T y v w u z) : CurvatureComponents G := by
  refine ⟨T, he, ?_⟩
  intro p b hb i j k l
  have ho : IsOpen (Sobolev.chart p).source := isOpen_extChartAt_source p
  exact ContMDiffOn.congr (rm_smooth lc ho (hb k) (hb i) (hb j) (hb l))
    (fun y _ => (he y (b y k) (b y i) (b y j) (b y l)).symm)

theorem curvatureComponents (N : Manifold) (g : RiemannianMetric N)
    (lc : LeviCalculus g) : CurvatureComponents g :=
  pack_curvature lc (curvatureTensor lc)
    (fun x u v w z => (curvatureTensor_apply lc x v w u z).symm)

end Curvature

/-- Smoothness of the negative Jacobi potential on the whole parameter manifold. -/
theorem potentialInput : PotentialInput :=
  assemble_potential leviCalculus curvatureComponents connectionComponents

end IndexGeometry.GEO12.Morse

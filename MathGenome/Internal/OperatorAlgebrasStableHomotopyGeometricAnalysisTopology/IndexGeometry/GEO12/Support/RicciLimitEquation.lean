import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Instances.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciLimitEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology

noncomputable section
open scoped Manifold Topology ContDiff
open Filter Set
namespace IndexGeometry.GEO12.Support.RicciLimitEquation
open Geometry Pointed

variable {M : Manifold} {I L : Set ℝ} {a t : ℝ}

/-- A slab with enough points to identify even a one-sided rate at t. -/
theorem slab (hi : Convex ℝ I) (hn : I.Nontrivial) (ha : a ∈ I) (ht : t ∈ I) :
    ∃ L : Set ℝ, IsCompact L ∧ Convex ℝ L ∧ a ∈ L ∧ L ⊆ I ∧ t ∈ L ∧
      UniqueDiffWithinAt ℝ L t := by
  obtain ⟨u,hu,hne⟩ := hn.exists_ne t
  let S : Set ℝ := {a,t,u}
  have hs : S ⊆ I := by
    intro x hx
    simp only [S,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hf : S.Finite := by simp [S]
  have hc := convex_convexHull ℝ S
  have h := subset_convexHull ℝ S
  have ht' := h (show t ∈ S by simp [S])
  have hn' : (convexHull ℝ S).Nontrivial :=
    ⟨u,h (by simp [S]),t,ht',hne⟩
  exact ⟨_,hf.isCompact_convexHull ℝ,hc,h (by simp [S]),convexHull_min hs hi,ht',
    uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hn') _ ht'⟩

/-- Evaluate the first spacetime jet on the pure time direction. The approximating rates need only be known on the smaller slab L. -/
theorem passRate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {z : V} {f : ℕ → V × ℝ → ℝ} {g : V × ℝ → ℝ}
    {r : ℕ → ℝ} {b : ℝ}
    (hs : UniqueDiffOn ℝ S) (hz : z ∈ S) (hi : Convex ℝ I) (hn : I.Nontrivial)
    (hl : L ⊆ I) (ht : t ∈ L) (hu : UniqueDiffWithinAt ℝ L t)
    (hc : smoothLimitOn (S ×ˢ I) f g)
    (hd : ∀ᶠ i in atTop, HasDerivWithinAt (fun s => f i (z,s)) (r i) L t)
    (hr : Tendsto r atTop (𝓝 b)) :
    HasDerivWithinAt (fun s => g (z,s)) b I t := by
  let D := S ×ˢ I
  let p := (z,t)
  have hp : p ∈ D := ⟨hz,hl ht⟩
  have hud : UniqueDiffWithinAt ℝ D p := (hs.prod (uniqueDiffOn_convex hi
    (hi.nontrivial_iff_nonempty_interior.mp hn))) p hp
  let rate := fun F : V × ℝ → ℝ => fderivWithin ℝ F D p (0,1)
  have rate_spec (F : V × ℝ → ℝ) (h : ContDiffWithinAt ℝ ∞ F D p) :
      HasDerivWithinAt (fun s => F (z,s)) (rate F) I t :=
    (h.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (((hasDerivAt_const t z).prodMk (hasDerivAt_id' t)).hasDerivWithinAt)
      (fun _ h' => ⟨hz,h'⟩)
  obtain ⟨hf,hj⟩ := hc.2 {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  let m : Fin 1 → V × ℝ := fun _ => (0,1)
  have he : Tendsto (fun i => iteratedFDerivWithin ℝ 1 (f i) D p m) atTop
      (𝓝 (iteratedFDerivWithin ℝ 1 g D p m)) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V × ℝ) ℝ m).continuous.tendsto _).comp
      ((hj 1).tendsto_at (mem_singleton p))
  simp only [iteratedFDerivWithin_one_apply hud] at he
  have hlim : Tendsto r atTop (𝓝 (rate g)) := by
    apply he.congr'
    filter_upwards [hf,hd] with i h₁ h₂
    exact (((rate_spec _ (h₁ p (mem_singleton p))).mono hl).derivWithin hu).symm.trans
      (h₂.derivWithin hu)
  rw [tendsto_nhds_unique hr hlim]
  exact rate_spec g (hc.1 p hp)

open ReferenceSlice RicciFlow
variable {A : ℕ → Manifold} {p : M} {q : ∀ i, A i}
  {E : Comparison p q} {B : ∀ i, RiemannianMetric (A i)}
  {J : ℕ → Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)}
  {H : ℝ → RiemannianMetric M}

theorem singletonFlow (hn : ¬ I.Nontrivial) : IsFlow H I := by
  constructor
  · intro U ho X Y hx hy
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (H s).g p.2 (X p.2) (Y p.2)) (I ×ˢ U) :=
      ((H s).smooth U ho X Y hx hy).comp contMDiffOn_snd (fun _ h => h.2)
    apply (hc (s,z) ⟨hs,hz⟩).congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg (fun r => (H r).g w.2 (X w.2) (Y w.2)) ((not_nontrivial_iff.mp hn) hw.1 hs)
  · intro s hs x v w
    rw [hasDerivWithinAt_iff_tendsto_slope, (not_nontrivial_iff.mp hn).eq_singleton_of_mem hs]
    simp

def pushed (E : Comparison p q) (i : ℕ) (x : M) (j : Fin M.dim) :=
  mfderiv M.model (A i).model (E.map i) x (basis x j)

def RicciConvergence (E : Comparison p q) (G : ∀ i, RiemannianMetric (A i))
    (g : RiemannianMetric M) : Prop :=
  ∀ (x : M) (j k : Fin M.dim), Tendsto (fun i =>
    ricci (G i) (E.map i x) (pushed E i x j) (pushed E i x k)) atTop
      (𝓝 (ricci g x (basis x j) (basis x k)))

theorem coefficientRate (h : FlowData B a I J F) (hc : flowAlong E J F I H)
    (hn : I.Nontrivial) (ht : t ∈ I)
    (hr : RicciConvergence E (fun i => F i t) (H t))
    (x : M) (j k : Fin M.dim) :
    HasDerivWithinAt (fun s => (H s).g x (basis x j) (basis x k))
      (-2 * ricci (H t) x (basis x j) (basis x k)) I t := by
  obtain ⟨L,hcpt,hcv,ha,hl,ht',hu⟩ := slab h.1 hn h.2.1 ht
  obtain ⟨_,hf⟩ := h.2.2.2 L hcpt hcv ha hl
  have frame (l) : chartFrame x x l = basis x l :=
    (isInvertible_mfderiv_extChartAt (I := M.model)
      (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl
  have hp := passRate (uniqueDiffOn_extChartAt_target (I := M.model) x)
    (mem_extChartAt_target x) h.1 hn hl ht' hu (hc.2.2 hn x j k)
    (r := fun i => -2 * ricci (F i t) (E.map i x) (pushed E i x j) (pushed E i x k))
    (by
      filter_upwards [hf] with i hi
      simp only [pulledCoefficient]
      rw [extChartAt_to_inv (I := M.model) x]
      simpa only [frame, pushed] using hi.2.1.2 t ht' (E.map i x) (pushed E i x j) (pushed E i x k))
    ((hr x j k).const_mul (-2))
  simp only [coefficient] at hp
  rw [extChartAt_to_inv (I := M.model) x] at hp
  simp only [frame] at hp
  exact hp

theorem jointFrame (hc : flowAlong E J F I H) (hn : I.Nontrivial)
    (x : M) (i j : Fin M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => (H w.1).g w.2 (coordField x i w.2) (coordField x j w.2))
      (I ×ˢ (extChartAt M.model x).source) := by
  let e := extChartAt M.model x
  let f := fun w : ℝ × M => (e w.2,w.1)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M × ℝ) ∞ f (I ×ˢ e.source) := by
    intro w hw
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e w.2 :=
      contMDiffAt_extChartAt' (by simpa [e] using hw.2)
    exact ((he.comp w contMDiffAt_snd).prodMk_space contMDiffAt_fst).contMDiffWithinAt
  have heq : MapsTo f (I ×ˢ e.source) (e.target ×ˢ I) :=
    fun _ hw => ⟨e.map_source hw.2,hw.1⟩
  apply (((hc.2.2 hn x i j).1.contMDiffOn).comp hf heq).congr
  intro w hw
  change _ = (H w.1).g (e.symm (e w.2)) (chartFrame x _ i) (chartFrame x _ j)
  rw [e.left_inv hw.2]
  rfl

theorem rateFromBasis (x : M) (R : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ)
    (hd : ∀ i j, HasDerivWithinAt (fun s => (H s).g x (basis x i) (basis x j))
      (R (basis x i) (basis x j)) I t) (v w : Tangent M x) :
    HasDerivWithinAt (fun s => (H s).g x v w) (R v w) I t := by
  rw [← (basis x).sum_repr v, ← (basis x).sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.const_mul _
    (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul _ (hd i j))

open TensorCalculus

/-- In the local chart, expand both time-independent fields in the coordinate frame. The smooth coframe components supply the scalar multipliers. -/
theorem jointLimit (hc : flowAlong E J F I H) (hn : I.Nontrivial) :
    SmoothMetrics H I := by
  intro U ho X Y hx hy
  apply contMDiffOn_of_locally_contMDiffOn
  intro q _
  let x := q.2
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  refine ⟨univ ×ˢ (extChartAt M.model x).source, isOpen_univ.prod (isOpen_extChartAt_source x),
    ⟨mem_univ _,mem_extChartAt_source x⟩,?_⟩
  have comp (Z : TangentField M) (hz : VectorFieldOn M U Z) (i : Fin M.dim) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × M => coframe x i w.2 (Z w.2)) (I ×ˢ V) :=
    (coframe_smooth i V hv inter_subset_right Z (hz.mono inter_subset_left)).comp
      contMDiffOn_snd (fun _ h => h.2)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => ∑ j, coframe x j w.2 (Y w.2) *
        ∑ i, coframe x i w.2 (X w.2) *
          (H w.1).g w.2 (coordField x i w.2) (coordField x j w.2)) (I ×ˢ V) := by
    intro w hw
    refine ContMDiffWithinAt.sum fun j _ => (comp Y hy j w hw).mul ?_
    refine ContMDiffWithinAt.sum fun i _ => (comp X hx i w hw).mul ?_
    exact ((jointFrame hc hn x i j).mono (prod_mono Subset.rfl inter_subset_right)) w hw
  apply (hs.mono (fun w h => ⟨h.1.1,h.1.2,h.2.2⟩)).congr
  intro w hw
  conv_lhs => rw [← coframe_span hw.2.2 (X w.2), ← coframe_span hw.2.2 (Y w.2)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem flowOfRicciConvergence (h : FlowData B a I J F) (hc : flowAlong E J F I H)
    (hr : ∀ t ∈ I, RicciConvergence E (fun i => F i t) (H t)) : IsFlow H I := by
  by_cases hn : I.Nontrivial
  · refine ⟨jointLimit hc hn, ?_⟩
    intro t ht x v w
    exact rateFromBasis (H := H) x ((-2 : ℝ) • ricciForm (H t) x)
      (coefficientRate h hc hn ht (hr t ht) x) v w
  · exact singletonFlow hn

section Spatial
variable (x : M)
abbrev Coefficients (M : Manifold) := Fin M.dim → Fin M.dim → Model M → ℝ
variable (c : Coefficients M)

def valueMatrix : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => c i j (extChartAt M.model x x)

def partialJet (r : ℕ) (v : Fin r → Fin M.dim) (i j : Fin M.dim) :=
  iteratedFDerivWithin ℝ r (c i j) (extChartAt M.model x).target (extChartAt M.model x x)
    (fun k => Pi.basisFun ℝ (Fin M.dim) (v k))

def lowerGamma (i j k : Fin M.dim) :=
  (partialJet x c 1 ![i] j k + partialJet x c 1 ![j] i k -
    partialJet x c 1 ![k] i j) / 2

def lowerGammaD (a i j k : Fin M.dim) :=
  (partialJet x c 2 ![a,i] j k + partialJet x c 2 ![a,j] i k -
    partialJet x c 2 ![a,k] i j) / 2

def gammaPair (i j k l : Fin M.dim) :=
  ∑ u, ∑ v, (valueMatrix x c)⁻¹ u v * lowerGamma x c i j u * lowerGamma x c k l v

/-- Differentiate the lowered Christoffel symbols. Differentiating the last slot of the pairing contributes the two connection products with opposite signs. -/
def coordinateRm (i j k l : Fin M.dim) :=
  lowerGammaD x c i j k l - lowerGammaD x c j i k l -
    gammaPair x c j k i l + gammaPair x c i k j l

def coordinateRicci (j k : Fin M.dim) :=
  ∑ i, ∑ l, (valueMatrix x c)⁻¹ i l * coordinateRm x c i j k l

/-- At a positive limit metric, the inverse matrix is continuous. The other operations in the Ricci contraction are finite sums and products of jet entries. -/
theorem jetContinuity (C : ℕ → Coefficients M)
    (hc : ∀ i j, smoothLimitOn (extChartAt M.model x).target (fun n => C n i j) (c i j))
    (hu : (valueMatrix x c).det ≠ 0) (j k : Fin M.dim) :
    Tendsto (fun n => coordinateRicci x (C n) j k) atTop (𝓝 (coordinateRicci x c j k)) := by
  let z := extChartAt M.model x x
  have hz : z ∈ (extChartAt M.model x).target := mem_extChartAt_target x
  have hd (i j : Fin M.dim) (r : ℕ) := (((hc i j).2 {z} isCompact_singleton
    (singleton_subset_iff.mpr hz)).2 r).tendsto_at (mem_singleton z)
  have hval : Tendsto (fun n => valueMatrix x (C n)) atTop (𝓝 (valueMatrix x c)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
    exact ((continuousMultilinearCurryFin0 ℝ (Model M) ℝ).continuous.tendsto _).comp (hd i l 0)
  have hinv : ContinuousAt Ring.inverse (valueMatrix x c).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext (fun r => Ring.inverse_eq_inv r)]
    exact continuousAt_inv₀ hu
  have hi := (continuousAt_matrix_inv _ hinv).tendsto.comp hval
  have inv (i l : Fin M.dim) : Tendsto (fun n => (valueMatrix x (C n))⁻¹ i l)
      atTop (𝓝 ((valueMatrix x c)⁻¹ i l)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) l
  have jet (r : ℕ) (v : Fin r → Fin M.dim) (i l : Fin M.dim) :
      Tendsto (fun n => partialJet x (C n) r v i l) atTop (𝓝 (partialJet x c r v i l)) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model M) ℝ
      (fun u => Pi.basisFun ℝ (Fin M.dim) (v u))).continuous.tendsto _).comp (hd i l r)
  have gamma (a b d : Fin M.dim) :
      Tendsto (fun n => lowerGamma x (C n) a b d) atTop (𝓝 (lowerGamma x c a b d)) :=
    (((jet 1 ![a] b d).add (jet 1 ![b] a d)).sub (jet 1 ![d] a b)).div_const 2
  have dg (a b d e : Fin M.dim) :
      Tendsto (fun n => lowerGammaD x (C n) a b d e) atTop (𝓝 (lowerGammaD x c a b d e)) :=
    (((jet 2 ![a,b] d e).add (jet 2 ![a,d] b e)).sub (jet 2 ![a,e] b d)).div_const 2
  have pair (a b d e : Fin M.dim) :
      Tendsto (fun n => gammaPair x (C n) a b d e) atTop (𝓝 (gammaPair x c a b d e)) :=
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      ((inv u v).mul (gamma a b u)).mul (gamma d e v)
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
    (inv i l).mul ((((dg i j k l).sub (dg j i k l)).sub (pair j k i l)).add (pair i k j l))
end Spatial

/-- Local coordinate identity required for a regular parametrization at x. -/
def ChartIdentity : Prop :=
  ∀ {P N : Manifold} (φ : P → N) (g : RiemannianMetric N) (x : P),
    P.kind = .euclidean → N.kind = .euclidean → P.dim = N.dim →
    (∃ U ∈ 𝓝 x, ContMDiffOn P.model N.model ∞ φ U) →
    Function.Injective (mfderiv P.model N.model φ x) →
    ∀ j k : Fin P.dim, ricci g (φ x)
      (mfderiv P.model N.model φ x (basis x j))
      (mfderiv P.model N.model φ x (basis x k)) =
        coordinateRicci x (pulledCoefficient φ g x) j k

theorem sliceRicci (hid : ChartIdentity) (hm : M.kind = .euclidean)
    (ha : ∀ i, (A i).kind = .euclidean) {g : RiemannianMetric M}
    (hc : sliceAlong E B g) : RicciConvergence E B g := by
  intro x j k
  have hv : valueMatrix x (coefficient g x) = gram g x (basis x) := by
    have frame (l) : chartFrame x x l = basis x l :=
      (isInvertible_mfderiv_extChartAt (I := M.model)
        (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl
    ext i l
    simp only [valueMatrix,Matrix.of_apply,coefficient]
    rw [extChartAt_to_inv (I := M.model) x,frame,frame]
    rfl
  have hu : (valueMatrix x (coefficient g x)).det ≠ 0 := by
    rw [hv]
    exact (Transport.Native.gramPositive g x (basis x)).det_pos.ne'
  have he : ricci g x (basis x j) (basis x k) = coordinateRicci x (coefficient g x) j k := by
    have hh := hid (P := M) (N := M) id g x hm hm rfl ⟨_,univ_mem,contMDiffOn_id⟩
      (by simp; exact Function.injective_id) j k
    have hcoeff : pulledCoefficient (M := M) (N := M) id g x = coefficient g x := by
      funext a b z
      simp only [pulledCoefficient, coefficient, mfderiv_id]
      rfl
    rw [hcoeff, mfderiv_id] at hh
    exact hh
  rw [he]
  apply (jetContinuity x (coefficient g x) (fun i => pulledCoefficient (E.map i) (B i) x)
    (hc x) hu j k).congr'
  filter_upwards [E.pointedEmbedding,E.exhausts {x} isCompact_singleton] with i hi hmem
  have hx := hmem (mem_singleton x)
  exact (hid (E.map i) (B i) x hm (ha i) hi.1
    ⟨_,(E.opened i).mem_nhds hx,hi.2.2.2.1⟩ (hi.2.2.2.2.1 x hx) j k).symm

open SmoothManifolds.ModelData SmoothManifolds.AtlasData P202.ConnectionData P202.GeodesicData in
theorem radiusKind {n : ℕ} {X : Type} [TopologicalSpace X] {kind : SmoothManifolds.ModelKind}
    {S : SmoothManifolds.SmoothManifold n kind X}
    {m : P202.MetricData.RiemannianMetric S}
    {C : P202.ConnectionData.Connection (tangentBundle S)}
    {ρ : ℝ} (h : HasRadius S m C ρ) : kind = .euclidean := by
  cases kind <;> first | rfl | contradiction

theorem ofChartIdentity (hid : ChartIdentity) : Specs.IndexGeometry.GEO12.ricciLimitEquation := by
  intro A M p q n ρ K B b E a I J F H _ data ref h hc
  apply flowOfRicciConvergence h hc
  intro t ht
  apply sliceRicci hid ref.2.1 _ (hc.2.1 t ht)
  intro i
  obtain ⟨m,C,_,_,hr⟩ := (data i).2.2.2.1
  exact radiusKind hr

open scoped Matrix
open Transport.Native
section LocalMap
variable {M N : Manifold} {x : M} {f : M → N} {U : Set M}
theorem targetNhds (hm : M.kind = .euclidean) (x : M) :
    (extChartAt M.model x).target ∈ 𝓝 (extChartAt M.model x x) := by
  have h := extChartAt_target_mem_nhdsWithin (I := M.model) x
  have e : range M.model = univ := by rw [AtlasComparison.modelRange, hm]; rfl
  rwa [e, nhdsWithin_univ] at h

/-- Contract the source chart toward its center by a smooth cutoff. This preserves the map near x and lets us use the global pullback connection identities. -/
theorem globalExtension (hm : M.kind = .euclidean) (hu : U ∈ 𝓝 x)
    (hf : ContMDiffOn M.model N.model ∞ f U) :
    ∃ F : M → N, Smooth M N F ∧ F =ᶠ[𝓝 x] f := by
  let e := extChartAt M.model x
  let z := e x
  have ht : e.target ∈ 𝓝 z := targetNhds hm x
  have hpre : e.symm ⁻¹' U ∈ 𝓝 z := by
    have he : Tendsto e.symm (𝓝 z) (𝓝 x) := by
      have h := map_extChartAt_symm_nhdsWithin_range (I := M.model) x
      have er : range M.model = univ := by rw [AtlasComparison.modelRange, hm]; rfl
      rw [er,nhdsWithin_univ] at h
      exact h.le
    exact he hu
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hpre)
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    ((continuousAt_extChartAt (I := M.model) x).preimage_mem_nhds (Metric.ball_mem_nhds z hr))
  let G := fun y => b y • (e y - z) + z
  have hg : ContMDiff M.model 𝓘(ℝ, Model M) ∞ G :=
    (b.contMDiff_smul (g := fun y => e y - z)
      (contMDiffOn_extChartAt.sub contMDiffOn_const)).add contMDiff_const
  have hm' (y) : G y ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hr'
    by_cases hy : b y = 0
    · simpa [G,hy] using Metric.mem_ball_self (x := z) hr
    have hy' : e y ∈ Metric.ball z r := hb (subset_closure (show y ∈ Function.support b from hy))
    rw [Metric.mem_ball, dist_eq_norm] at hy' ⊢
    simp only [G,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) hy'
  refine ⟨f ∘ e.symm ∘ G,hf.comp_contMDiff
    ((contMDiffOn_extChartAt_symm x).comp_contMDiff hg (fun y => (hm' y).1))
    (fun y => (hm' y).2),?_⟩
  filter_upwards [b.eventuallyEq_one, (isOpen_extChartAt_source (I := M.model) x).mem_nhds
    (mem_extChartAt_source x)] with y hy he
  change b y = 1 at hy
  simp only [Function.comp_apply,G,hy,one_smul,sub_add_cancel,e.left_inv he]

section Linear
variable (g : RiemannianMetric M) (y : M) (b : Frame M y)
theorem recover (v : Tangent M y) (i : Fin M.dim) :
    ∑ j, (gram g y b)⁻¹ i j * g.g y v (b j) = b.repr v i := by
  let u := b.equivFun v
  have h : (gram g y b)⁻¹ *ᵥ (gram g y b *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (Transport.Native.gramPositive g y b).det_pos.ne'), Matrix.one_mulVec]
  have e : gram g y b *ᵥ u = fun j => g.g y v (b j) := by
    funext j
    rw [g.symm]
    conv_rhs => rw [← b.sum_repr v]
    simp only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,map_sum,map_smul,smul_eq_mul,
      u,Module.Basis.equivFun_apply,mul_comm]
  rw [e] at h
  exact congrFun h i

theorem pairing (v w : Tangent M y) :
    g.g y v w = ∑ i, ∑ j, (gram g y b)⁻¹ i j * g.g y v (b j) * g.g y w (b i) := by
  simp_rw [← Finset.sum_mul, recover]
  rw [g.symm y v]
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
end Linear

theorem traceChange {V : Type} [AddCommGroup V] [Module ℝ V] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : V →ₗ[ℝ] V) (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V) :
    ∑ i, b.repr (A (b i)) i = ∑ j, c.repr (A (c j)) j := by
  classical
  have h (i) : b.repr (A (b i)) i = ∑ j, c.repr (b i) j * b.repr (A (c j)) i := by
    conv_lhs => rw [← c.sum_repr (b i)]
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← b.sum_repr (A (c j))]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,mul_comm]

section Algebra
variable (g : RiemannianMetric N) (y : N) {n : ℕ} (hn : n = N.dim)
  (b : Module.Basis (Fin n) ℝ (Tangent N y))

def metricMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g.g y (b i) (b j)

include hn

theorem pairInFrame (v w : Tangent N y) :
    g.g y v w = ∑ i, ∑ j, (metricMatrix g y b)⁻¹ i j * g.g y v (b i) * g.g y w (b j) := by
  subst n
  rw [g.symm y v, pairing g y b w v]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold metricMatrix gram
  ring

theorem contractFrame (R : BilinearField N) :
    contraction g R y = ∑ i, ∑ j, (metricMatrix g y b)⁻¹ i j * R y (b i) (b j) := by
  subst n
  have ht (a : Frame N y) :
      (∑ i, ∑ j, (gram g y a)⁻¹ i j * R y (a i) (a j)) =
        ∑ i, a.repr (raiseEnd g R y (a i)) i := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [raise_pair] using recover g y a (raiseEnd g R y (a i)) i
  exact (ht (basis y)).trans ((traceChange (raiseEnd g R y) (basis y) b).trans (ht b).symm)

theorem ricciFrame (v w : Tangent N y) :
    ricci g y v w = ∑ i, ∑ j, (metricMatrix g y b)⁻¹ i j * Geometry.rm g y (b i) v w (b j) := by
  have h := contractFrame g y hn b (curvatureSlice g (extend y v) (extend y w))
  change traceMetric g y (fun u z => Geometry.rm g y u (extend y v y) (extend y w y) z) =
    ∑ i, ∑ j, (metricMatrix g y b)⁻¹ i j *
      Geometry.rm g y (b i) (extend y v y) (extend y w y) (b j) at h
  rw [extend_self, extend_self] at h
  exact h
end Algebra

theorem pushedBasis (x : M) (hd : M.dim = N.dim)
    (hi : Function.Injective (mfderiv M.model N.model f x)) :
    ∃ b : Module.Basis (Fin M.dim) ℝ (Tangent N (f x)), ∀ i,
      b i = push f (coordField x i) x := by
  let A := (mfderiv M.model N.model f x).toLinearMap
  have hdim : Module.finrank ℝ (Tangent M x) = Module.finrank ℝ (Tangent N (f x)) := by
    rw [Module.finrank_eq_card_basis (basis x), Module.finrank_eq_card_basis (basis (f x)),
      Fintype.card_fin,Fintype.card_fin,hd]
  let L := LinearEquiv.ofBijective A ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) hdim).mp hi⟩
  refine ⟨(basis x).map L,fun i => ?_⟩
  unfold push Transport.pushed coordField
  rw [extend_self]
  rfl

section Differential
variable (x : M)
local notation "e" => extChartAt M.model x
local notation "E" => coordField x
local notation "b" => Pi.basisFun ℝ (Fin M.dim)

theorem chartAct {u : M → ℝ} {v : Model M → ℝ} {y : M} (hy : y ∈ (e).source)
    (he : ∀ z ∈ (e).source, u z = v (e z))
    (hv : ContDiffOn ℝ ∞ v (e).target) (i : Fin M.dim) :
    act (E i) u y = fderivWithin ℝ v (e).target (e y) (b i) := by
  have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  have h := ((hv _ ((e).map_source hy)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.hasMFDerivWithinAt.comp y
      ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := (e).source))
      (fun _ hz => (e).map_source hz)
  have heq : u =ᶠ[𝓝 y] v ∘ e :=
    eventuallyEq_of_mem ((isOpen_extChartAt_source x).mem_nhds hy) he
  have hi : components x y (E i y) = b i :=
    ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm.trans (coord_basis i)
  unfold act d
  rw [((h.hasMFDerivAt ((isOpen_extChartAt_source x).mem_nhds hy)).congr_of_eventuallyEq heq).mfderiv]
  exact congrArg (fderivWithin ℝ v (e).target (e y)) hi

theorem chartActTwice {u : M → ℝ} {v : Model M → ℝ}
    (he : ∀ z ∈ (e).source, u z = v (e z))
    (hv : ContDiffOn ℝ ∞ v (e).target) (i j : Fin M.dim) :
    act (E i) (act (E j) u) x =
      iteratedFDerivWithin ℝ 2 v (e).target (e x) (fun k => b (![i,j] k)) := by
  have hu := uniqueDiffOn_extChartAt_target (I := M.model) x
  have hd := hv.fderivWithin (m := ∞) hu (by simp)
  let G := fderivWithin ℝ v (e).target
  have hg : ContDiffOn ℝ ∞ (fun z => G z (b j)) (e).target := hd.clm_apply contDiffOn_const
  have h := ((hd _ (mem_extChartAt_target x)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (b j) (e x) (e).target)
  rw [chartAct x (mem_extChartAt_source x) (fun _ hz => chartAct x hz he hv j) hg,
    iteratedFDerivWithin_two_apply v hu (mem_extChartAt_target x)]
  have h' : HasFDerivWithinAt (fun z => G z (b j))
      ((fderivWithin ℝ G (e).target (e x)).flip (b j)) (e).target (e x) := by simpa [G] using h
  rw [h'.fderivWithin (hu _ (mem_extChartAt_target x))]
  rfl
end Differential

section Pull
variable (x : M) (g : RiemannianMetric N) (hf : Smooth M N f)
local notation "S" => PartialEquiv.source (extChartAt M.model x)
local notation "E" => coordField x
local notation "P" => push f
local notation "D" => alongD f g
local notation "B" => alongPair (f := f) g
local notation "C" => pulledCoefficient f g x
local notation "T" => PartialEquiv.target (extChartAt M.model x)

def connectionEntry (f : M → N) (g : RiemannianMetric N) (x : M) (i j k : Fin M.dim) :=
  alongPair g (alongD f g (coordField x i) (push f (coordField x j))) (push f (coordField x k))

local notation "L" => connectionEntry f g x

include hf

theorem pushOn (j : Fin M.dim) : AlongOn f S (P (E j)) :=
  along_push hf (isOpen_extChartAt_source x) (extend_smooth x _)

theorem connOn (i j : Fin M.dim) : AlongOn f S (D (E i) (P (E j))) :=
  alongD_smooth g hf (isOpen_extChartAt_source x) (extend_smooth x _) (pushOn x hf j)

theorem coeffSmooth (i j : Fin M.dim) : ContDiffOn ℝ ∞ (C i j) T := by
  have h : ScalarOn M S (B (P (E i)) (P (E j))) := fun y hy =>
    (along_metric g hf (isOpen_extChartAt_source x) hy (pushOn x hf i)
      (pushOn x hf j) (E i)).1.contMDiffWithinAt
  exact (ContMDiffOn.comp h (contMDiffOn_extChartAt_symm x)
    (fun _ hz => (extChartAt M.model x).map_target hz)).contDiffOn

omit hf in
theorem coeffEq (i j : Fin M.dim) (y : M) (hy : y ∈ S) :
    B (P (E i)) (P (E j)) y = C i j (extChartAt M.model x y) := by
  unfold pulledCoefficient
  rw [(extChartAt M.model x).left_inv hy]
  rfl

theorem connSymm (i j : Fin M.dim) (y : M) (hy : y ∈ S) :
    D (E i) (P (E j)) y = D (E j) (P (E i)) y := by
  apply sub_eq_zero.mp
  erw [along_torsion g hf (isOpen_extChartAt_source x) hy
    (extend_smooth x (basis x i)) (extend_smooth x (basis x j))]
  unfold push Transport.pushed
  rw [bracket_extend x _ _ y hy,map_zero]

theorem firstRule (i j k : Fin M.dim) (y : M) (hy : y ∈ S) :
    act (E i) (B (P (E j)) (P (E k))) y = L i j k y + L k i j y := by
  rw [(along_metric g hf (isOpen_extChartAt_source x) hy (pushOn x hf j)
    (pushOn x hf k) (E i)).2]
  unfold connectionEntry alongPair
  rw [connSymm x g hf i k y hy,g.symm (f y) (P (E j) y)]

theorem connValue (i j k : Fin M.dim) : lowerGamma x C i j k = L i j k x := by
  have hx := mem_extChartAt_source (I := M.model) x
  have h (a b c : Fin M.dim) :
      partialJet x C 1 ![a] b c = L a b c x + L c a b x := by
    unfold partialJet
    rw [iteratedFDerivWithin_one_apply (uniqueDiffWithinAt_extChartAt_target x)]
    exact (chartAct x hx (coeffEq x g b c) (coeffSmooth x g hf b c) a).symm.trans
      (firstRule x g hf a b c x hx)
  have hs (a b c : Fin M.dim) : L a b c x = L b a c x := by
    unfold connectionEntry alongPair
    rw [connSymm x g hf a b x hx]
  unfold lowerGamma
  rw [h,h,h,hs j i k,hs k i j,hs k j i]
  ring

theorem connDiff (i j k : Fin M.dim) : DiffScalar x (L i j k) :=
  (along_metric g hf (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (connOn x g hf i j) (pushOn x hf k) (E i)).1.mdifferentiableAt (by simp)

/-- Differentiate the three metric compatibility relations in the same direction. Torsion freeness makes the first two slots of each connection entry interchangeable. -/
theorem connRate (a i j k : Fin M.dim) :
    lowerGammaD x C a i j k = act (E a) (L i j k) x := by
  have hx := mem_extChartAt_source (I := M.model) x
  have h (u v w : Fin M.dim) :
      partialJet x C 2 ![a,u] v w = act (E a) (L u v w) x + act (E a) (L w u v) x := by
    rw [show partialJet x C 2 ![a,u] v w = _ from
      (chartActTwice x (coeffEq x g v w) (coeffSmooth x g hf v w) a u).symm]
    have he := eventuallyEq_of_mem ((isOpen_extChartAt_source x).mem_nhds hx)
      (firstRule x g hf u v w)
    exact (d_congr he _).trans (d_add (connDiff x g hf u v w) (connDiff x g hf w u v) _)
  have hs (u v w : Fin M.dim) : act (E a) (L u v w) x = act (E a) (L v u w) x := by
    apply d_congr
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx] with y hy
    unfold connectionEntry alongPair
    rw [connSymm x g hf u v y hy]
  unfold lowerGammaD
  rw [h,h,h,hs j i k,hs k i j,hs k j i]
  ring

variable (hd : M.dim = N.dim) (b' : Module.Basis (Fin M.dim) ℝ (Tangent N (f x)))
    (hb : ∀ i, b' i = push f (coordField x i) x)

include hb in
omit hf in
theorem matrixEq : valueMatrix x C = metricMatrix g (f x) b' := by
  ext i j
  change C i j (extChartAt M.model x x) = g.g (f x) (b' i) (b' j)
  rw [hb,hb]
  exact (coeffEq x g i j x (mem_extChartAt_source x)).symm

include hd hb in
theorem pairGamma (i j k l : Fin M.dim) :
    gammaPair x C i j k l =
      g.g (f x) (D (E i) (P (E j)) x) (D (E k) (P (E l)) x) := by
  rw [pairInFrame g (f x) hd b']
  unfold gammaPair
  rw [matrixEq x g b' hb]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [connValue x g hf, connValue x g hf,hb,hb]
  rfl

omit hf in
theorem alongBracket (i j k : Fin M.dim) :
    D (bracket (E i) (E j)) (P (E k)) x = 0 := by
  have h := alongD_sub_dir g (P (E k)) (E i) (E i) x
  rw [sub_self,sub_self] at h
  refine Eq.trans ?_ h
  have hbr : bracket (E i) (E j) x = 0 :=
    bracket_extend x _ _ x (mem_extChartAt_source x)
  unfold alongD push Transport.pushed
  rw [hbr]
  rfl

include hd hb in
/-- The curvature of the pullback connection equals ambient curvature on the pushed frame. Use metric compatibility to move the outer derivative onto the scalar pairing. -/
theorem curvatureEntry (i j k l : Fin M.dim) :
    coordinateRm x C i j k l = Geometry.rm g (f x) (b' i) (b' j) (b' k) (b' l) := by
  have hx := mem_extChartAt_source (I := M.model) x
  have ho := isOpen_extChartAt_source (I := M.model) x
  have h (u v : Fin M.dim) :
      lowerGammaD x C u v k l =
        g.g (f x) (D (E u) (D (E v) (P (E k))) x) (b' l) + gammaPair x C v k u l := by
    rw [connRate x g hf,pairGamma x g hf hd b' hb,hb]
    exact (along_metric g hf ho hx (connOn x g hf v k) (pushOn x hf l) (E u)).2
  have hr := alongR g hf ho hx (X := E i) (Y := E j)
    (extend_smooth x _) (extend_smooth x _) (pushOn x hf k) (b' l)
  simp only [alongCurvature,Pi.sub_apply,alongBracket,sub_zero,map_sub,LinearMap.sub_apply] at hr
  unfold coordinateRm
  rw [h,h,hb i,hb j,hb k,← hr]
  ring

theorem globalFormula (hd : M.dim = N.dim) (hi : Function.Injective (mfderiv M.model N.model f x))
    (j k : Fin M.dim) :
    ricci g (f x) (mfderiv M.model N.model f x (basis x j))
      (mfderiv M.model N.model f x (basis x k)) = coordinateRicci x C j k := by
  obtain ⟨b',hb⟩ := pushedBasis x hd hi
  have he (i) : mfderiv M.model N.model f x (basis x i) = b' i := by
    rw [hb]
    unfold push Transport.pushed coordField
    rw [extend_self]
  rw [he j,he k,ricciFrame g (f x) hd b']
  unfold coordinateRicci
  rw [matrixEq x g b' hb]
  simp_rw [curvatureEntry x g hf hd b' hb]
end Pull

theorem evalCongr {φ : M → N} (he : φ =ᶠ[𝓝 x] f)
    (Q : ∀ y : N, (Tangent M x →L[ℝ] Tangent N y) → ℝ) :
    Q (φ x) (mfderiv M.model N.model φ x) = Q (f x) (mfderiv M.model N.model f x) := by
  rw [he.mfderiv_eq]
  have h (y : N) (hy : y = f x) :
      Q y ((tangentSpaceCast N.model (f x) y : Tangent N (f x) →L[ℝ] Tangent N y) ∘L
        mfderiv M.model N.model f x) = Q (f x) (mfderiv M.model N.model f x) := by
    subst y
    rfl
  exact h _ he.eq_of_nhds

theorem coeffGerm {φ : M → N} (he : φ =ᶠ[𝓝 x] f) (g : RiemannianMetric N)
    (i j : Fin M.dim) :
    pulledCoefficient φ g x i j =ᶠ[𝓝[(extChartAt M.model x).target] extChartAt M.model x x]
      pulledCoefficient f g x i j := by
  have ht := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).continuousOn
    _ (mem_extChartAt_target x)
  rw [ContinuousWithinAt,extChartAt_to_inv] at ht
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he)] with z hz
  exact evalCongr hz (fun y A => g.g y (A (chartFrame x _ i)) (A (chartFrame x _ j)))

/-- The coordinate formula depends only on the germ of the comparison map. -/
theorem ricciGerm {φ : M → N} (he : φ =ᶠ[𝓝 x] f) (g : RiemannianMetric N)
    (j k : Fin M.dim) :
    coordinateRicci x (pulledCoefficient φ g x) j k =
      coordinateRicci x (pulledCoefficient f g x) j k := by
  have h (a b) := coeffGerm he g a b
  have hv (a b) := (h a b).self_of_nhdsWithin (mem_extChartAt_target x)
  have hm : valueMatrix x (pulledCoefficient φ g x) = valueMatrix x (pulledCoefficient f g x) :=
    Matrix.ext hv
  have hj (r v a b) : partialJet x (pulledCoefficient φ g x) r v a b =
      partialJet x (pulledCoefficient f g x) r v a b := by
    unfold partialJet
    rw [(h a b).iteratedFDerivWithin_eq (hv a b) r]
  simp only [coordinateRicci,coordinateRm,gammaPair,lowerGammaD,lowerGamma,hm,hj]

theorem localFormula : ChartIdentity := by
  intro M N f g x hm _ hd h hi j k
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨φ,hφ,he⟩ := globalExtension hm hu hf
  have hφi : Function.Injective (mfderiv M.model N.model φ x) := by
    rw [he.mfderiv_eq]
    exact (tangentSpaceCast N.model (f x) (φ x)).injective.comp hi
  exact (evalCongr he (fun y A => ricci g y (A (basis x j)) (A (basis x k)))).symm.trans
    ((globalFormula x g hφ hd hφi j k).trans (ricciGerm he g j k))

end LocalMap

theorem result : Specs.IndexGeometry.GEO12.ricciLimitEquation :=
  ofChartIdentity localFormula

end IndexGeometry.GEO12.Support.RicciLimitEquation

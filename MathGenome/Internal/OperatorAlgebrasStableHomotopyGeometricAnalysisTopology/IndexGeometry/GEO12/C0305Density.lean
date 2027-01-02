import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Gaussian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0305Density

noncomputable section
open scoped Manifold ContDiff Topology Matrix Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.C03_05
open Geometry Sobolev Radial Radial.C0303 Radial.C0303.Gaussian TensorCalculus Transport.Native
set_option maxHeartbeats 1000000
namespace Density
variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E} {r : ℝ}
  (P : Normal A.g r) (y : M)


lemma reg (u : X M) : VectorFieldOn M (P.e y).target ((parallelCoord P y) u) := pushed_smooth P y contDiff_const

lemma center : y ∈ (P.e y).target := by
  simpa only [center_eq] using (P.e y).map_source (zero_mem P y)

lemma atCenter (v : X M) : (parallelCoord P y) v y = v := by
  have h : (show X M from (parallelCoord P y) v (P.e y 0)) = v := by
    unfold parallelCoord
    rw [pushed_exp P y _ (zero_mem P y)]
    exact derivative_zero P y v
  rwa [center_eq] at h

open VectorField in
lemma commute (u v : X M) {x : M} (hx : x ∈ (P.e y).target) : bracket ((parallelCoord P y) u) ((parallelCoord P y) v) x = 0 := by
  have hi := (P.inverse y).contMDiffAt ((P.e y).open_target.mem_nhds hx)
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  refine (mpullback_mlieBracket
    ((flat_smooth (contDiff_const (c := u)) _).mdifferentiableAt (by simp))
    ((flat_smooth (contDiff_const (c := v)) _).mdifferentiableAt (by simp)) hi
    (by simp)).symm.trans ?_
  have ee : mlieBracket 𝓘(ℝ,X M) (fun _ : X M => u) (fun _ => v) = (fun _ => 0) := by
    refine (mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := X M)
      (V := fun _ => u) (W := fun _ => v) (s := univ)).trans ?_
    change lieBracketWithin ℝ (fun _ : X M => u) (fun _ => v) univ = fun _ => 0
    funext p
    simp [lieBracketWithin]
  rw [ee]
  exact map_zero _

def C (u v w : X M) (x : M) := A.g.g x (nabla A.g ((parallelCoord P y) u) ((parallelCoord P y) v) x) ((parallelCoord P y) w x)
lemma smoothC (u v w : X M) : ScalarOn M (P.e y).target (C P y u v w) :=
  A.g.smooth _ (P.e y).open_target _ _ (nabla_smooth A.g (P.e y).open_target (reg P y u) (reg P y v)) (reg P y w)

lemma swap (u v w : X M) {x : M} (hx : x ∈ (P.e y).target) :
    C P y u v w x = C P y v u w x := by
  have h := torsionFree M A.g _ (P.e y).open_target _ _ (reg P y u) (reg P y v) x hx
  rw [commute P y u v hx] at h
  unfold C
  rw [sub_eq_zero.mp h]

lemma addC (u v a b : X M) {x : M} (hx : x ∈ (P.e y).target) :
    C P y (u+v) a b x = C P y u a b x + C P y v a b x := by
  let L := leviLinear A.g (diff_of_smooth (P.e y).open_target hx (reg P y a))
  have e : (parallelCoord P y) (u+v) x = (parallelCoord P y) u x + (parallelCoord P y) v x := map_add
    (mfderiv M.model 𝓘(ℝ,X M) (P.e y).symm x).inverse u v
  change A.g.g x (L ((parallelCoord P y) (u+v) x)) _ = _
  rw [e,map_add,map_add,LinearMap.add_apply]
  rfl

lemma scaleC (s : ℝ) (u a b : X M) {x : M} (hx : x ∈ (P.e y).target) :
    C P y (s • u) a b x = s * C P y u a b x := by
  let L := leviLinear A.g (diff_of_smooth (P.e y).open_target hx (reg P y a))
  have e : (parallelCoord P y) (s • u) x = s • (parallelCoord P y) u x := map_smul
    (mfderiv M.model 𝓘(ℝ,X M) (P.e y).symm x).inverse s u
  change A.g.g x (L ((parallelCoord P y) (s • u) x)) _ = _
  rw [e,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

lemma along {f : M → ℝ} (hf : ScalarOn M (P.e y).target f) (v : X M) {t : ℝ}
    (ht : t • v ∈ (P.e y).source) :
    HasDerivAt (fun s : ℝ => f (P.e y (s • v)))
      (d f (P.e y (t • v)) ((parallelCoord P y) v (P.e y (t • v)))) t := by
  have ha := diff_scalar_on (P.e y).open_target ((P.e y).map_source ht) hf
  have hb := (normal_differentiable P y).mdifferentiableAt ht
  have hm := mfderiv_comp _ ha hb
  rw [mfderiv_eq_fderiv] at hm
  have hg : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using! (hasDerivAt_id' t).smul_const v
  have h := (mdifferentiableAt_iff_differentiableAt.mp (ha.comp _ hb)).hasFDerivAt.comp_hasDerivAt t hg
  unfold parallelCoord
  rw [pushed_exp P y _ ht]
  exact (show fderiv ℝ (f ∘ P.e y) (t • v) v =
    d f (P.e y (t • v)) (normalDifferential P ht v) from
      congrArg (fun L : X M →L[ℝ] ℝ => L v) hm) ▸ h


lemma radial {v : X M} (hv : v ∈ (P.e y).source) (w : X M) :
    C P y v v w (P.e y v) = 0 := by
  let z := P.e y v
  let V := parallelCoord P y v
  let B := parallelCoord P y w
  have hz := (P.e y).map_source hv
  have he {u : X M} (hu : u ∈ (P.e y).source) :
      euler P y (P.e y u) = parallelCoord P y u (P.e y u) := by
    unfold euler parallelCoord
    rw [pushed_exp P y _ hu,pushed_exp P y _ hu]; rfl
  have h := euler_pair P y w hv
  dsimp only at h
  rw [he hv,map_add,← gauss_exp P y hv w,he hv,add_eq_right] at h
  let f := fun x => A.g.g x (V x) (B x)
  have hd := ray_derivative P y hv (A.g.smooth _ (P.e y).open_target _ _ (reg P y v) (reg P y w))
  rw [he hv,compatible M A.g _ (P.e y).open_target _ _ _ (reg P y v) (reg P y v)
    (reg P y w) _ hz] at hd
  change HasDerivAt (fun s : ℝ => f (P.e y (s • v)))
    (C P y v v w z + A.g.g z (V z) (leviCivita A.g B z (V z))) 1 at hd
  rw [show A.g.g z (V z) (leviCivita A.g B z (V z)) = 0 from h,add_zero] at hd
  have eq : (fun _ : ℝ => metricForm A.g y v w) =ᶠ[𝓝 1]
      fun s : ℝ => f (P.e y (s • v)) := by
    have hm : (1:ℝ) • v ∈ (P.e y).source := by rwa [one_smul]
    filter_upwards [(continuous_id.smul (continuous_const (y := v))).continuousAt
      ((P.e y).open_source.mem_nhds hm), eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with s hs hn
    change s • v ∈ (P.e y).source at hs
    have e : euler P y (P.e y (s • v)) = s • V (P.e y (s • v)) := by
      unfold euler V parallelCoord
      rw [pushed_exp P y _ hs,pushed_exp P y _ hs]
      exact map_smul (normalDifferential P hs) _ _
    have a := gauss_exp P y hs w
    rw [e,map_smul,LinearMap.smul_apply,smul_eq_mul,map_smul,smul_apply,smul_eq_mul] at a
    exact (mul_left_cancel₀ hn a).symm
  exact (hd.congr_of_eventuallyEq eq).unique (hasDerivAt_const _ _)

def D (p u v w : X M) := d (C P y u v w) y p

lemma near (v : X M) : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ (P.e y).source :=
  (continuous_id.smul (continuous_const (y := v))).continuousAt
    ((P.e y).open_source.mem_nhds (by simpa using zero_mem P y))

lemma centerDeriv (p u v w : X M) :
    HasDerivAt (fun t : ℝ => C P y u v w (P.e y (t • p))) (D P y p u v w) 0 := by
  have h := along P y (smoothC P y u v w) p (t := 0) (by simpa using zero_mem P y)
  rw [zero_smul,center_eq,atCenter] at h
  exact h

lemma diag (v w : X M) : C P y v v w y = 0 ∧ D P y v v v w = 0 := by
  let f := fun t : ℝ => C P y v v w (P.e y (t • v))
  have hd := centerDeriv P y v v v w
  have he : f =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, (near P y v).filter_mono nhdsWithin_le_nhds] with t ht hm
    have h := radial P y hm w
    have hx := (P.e y).map_source hm
    rw [scaleC P y _ _ _ _ hx,swap P y _ _ _ hx,scaleC P y _ _ _ _ hx] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)).resolve_left ht
  have h0 : f 0 = 0 := tendsto_nhds_unique
    (hd.continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto)
    (tendsto_const_nhds.congr' he.symm)
  have e : f =ᶠ[𝓝 0] fun _ => 0 := by
    exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE he h0
  exact ⟨by simpa [f,center_eq] using h0,
    (hd.congr_of_eventuallyEq e.symm).unique (hasDerivAt_const _ _)⟩


lemma zeroC (u v w : X M) : C P y u v w y = 0 := by
  have h := (diag P y (u+v) w).1
  have hx := center P y
  rw [addC P y u v (u+v) w hx,swap P y u (u+v) w hx,swap P y v (u+v) w hx,
    addC P y u v u w hx,addC P y u v v w hx,swap P y v u w hx,
    (diag P y u w).1,(diag P y v w).1] at h
  linarith only [h]

lemma zeroN (u v : X M) : nabla A.g (parallelCoord P y u) (parallelCoord P y v) y = 0 := by
  have aux (w : X M) : A.g.g y (nabla A.g (parallelCoord P y u) (parallelCoord P y v) y) w = 0 := by
    have e := zeroC P y u v w
    unfold C at e
    rw [atCenter] at e
    exact e
  apply metric_ext A.g
  intro i
  rw [map_zero,A.g.symm]
  exact aux (basis y i)

lemma Dswap (p u v w : X M) : D P y p u v w = D P y p v u w :=
  d_congr (((P.e y).open_target.eventually_mem (center P y)).mono
    fun _ hx => swap P y u v w hx) p

lemma Dadd (p u v a b : X M) :
    D P y p (u+v) a b = D P y p u a b + D P y p v a b := by
  have hx := center P y
  have ho := (P.e y).open_target
  exact (d_congr (h := fun x => C P y u a b x + C P y v a b x)
    ((ho.eventually_mem hx).mono fun _ h => addC P y u v a b h) p).trans
    (d_add (diff_scalar_on ho hx (smoothC P y u a b))
      (diff_scalar_on ho hx (smoothC P y v a b)) p)

lemma polar (v w z : X M) : D P y w v v z + 2 * D P y v v w z = 0 := by
  have a (p q u b : X M) : D P y (p+q) u b z = D P y p u b z + D P y q u b z :=
    d_add_dir _ _ _
  have b (p u q s : X M) : D P y p u (q+s) z = D P y p u q z + D P y p u s z := by
    rw [Dswap,Dadd,Dswap P y p q,Dswap P y p s]
  have h := (diag P y (v+w) z).2
  have k := (diag P y (v+v+w) z).2
  simp only [a,b,Dadd,Dswap P y v w v,Dswap P y w w v,(diag P y v z).2,
    (diag P y w z).2] at h k
  linarith

lemma lower (p u v w : X M) : D P y p u v w =
    A.g.g y (nabla A.g (parallelCoord P y p)
      (nabla A.g (parallelCoord P y u) (parallelCoord P y v)) y) w := by
  have ho := (P.e y).open_target
  have h := compatible M A.g _ ho _ _ _ (reg P y p)
    (nabla_smooth A.g ho (reg P y u) (reg P y v)) (reg P y w) y (center P y)
  rw [atCenter,atCenter,zeroN P y u v,map_zero,LinearMap.zero_apply,add_zero] at h
  exact h

lemma curvatureD (v w z : X M) : D P y v v w z = -rm A.g y w v v z / 3 := by
  have hx := center P y
  have ho := (P.e y).open_target
  have h := representsCurvature M A.g _ ho _ _ _ (reg P y w) (reg P y v) (reg P y v) y hx z
  have he : nabla A.g (bracket (parallelCoord P y w) (parallelCoord P y v))
      (parallelCoord P y v) y = 0 := by
    unfold nabla
    rw [commute P y _ _ hx]
    exact map_zero (leviLinear A.g (diff_of_smooth ho hx (reg P y v)))
  erw [atCenter,atCenter,curvature,he,sub_zero,map_sub,LinearMap.sub_apply,
    ← lower,← lower,Dswap P y v w v] at h
  linarith [polar P y v w z]


lemma ricciSum (g : RiemannianMetric M) (v : Tangent M y) (b : Frame M y)
    (hb : orthonormal g y b) :
    ricci g y v v = ∑ i, rm g y (b i) v v (b i) := by
  let B := curvatureSlice g (Geometry.extend y v) (Geometry.extend y v)
  let L := raiseEnd g B y
  have pair (u z : Tangent M y) : g.g y (L u) z = rm g y u v v z := by
    rw [show L = raiseEnd g B y from rfl,raise_pair]
    change rm g y u (Geometry.extend y v y) (Geometry.extend y v y) z = _
    rw [extend_self]
  have ortho (i : Fin M.dim) (u : Tangent M y) :
      g.g y u (b i) = b.coord i u := by
    have e : g.g y (b i) = b.coord i := by
      apply b.ext
      intro j
      have h : g.g y (b i) (b j) = (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) i j :=
        congrArg (fun G : Matrix (Fin M.dim) (Fin M.dim) ℝ => G i j) hb
      rw [h]
      simp [Matrix.one_apply,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
    rw [g.symm,e]
  unfold ricci traceMetric
  simp_rw [← pair,← coord_inverse,ortho]
  have h (i) : b.coord i (L (b i)) =
      ∑ j, (basis y).coord j (b i) * b.coord i (L (basis y j)) := by
    conv_lhs => rw [← (basis y).sum_repr (b i)]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  simp_rw [h]
  rw [Finset.sum_comm (f := fun i j => (basis y).coord j (b i) * b.coord i (L (basis y j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← b.sum_repr (L (basis y j))]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,mul_comm]

open P202.Geometry.VolumeFirstVariation in
lemma detJet {ι : Type} [Fintype ι] [DecidableEq ι]
    (G K : ℝ → Matrix ι ι ℝ) (H : Matrix ι ι ℝ)
    (g : G 0 = 1) (k : K 0 = 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, HasDerivAt (fun s => G s i j) (K t i j) t)
    (hk : ∀ i j, HasDerivAt (fun s => K s i j) (H i j) 0) :
    HasDerivAt (fun t => (G t).det) 0 0 ∧
      HasDerivAt (deriv (fun t => (G t).det)) H.trace 0 := by
  have h0 := hg.self_of_nhds
  constructor
  · have h := hasDerivAt_det_jacobi G (K 0) 0 h0 (by simp [g])
    simpa [k] using h
  let F := fun (i : ι) (s : ℝ) => (G s).updateCol i (fun j => K s j i)
  have col (i : ι) : HasDerivAt (fun s => (F i s).det) (H i i) 0 := by
    let R := (0 : Matrix ι ι ℝ).updateCol i (fun j => H j i)
    have hR (a b) : HasDerivAt (fun s => F i s a b) (R a b) 0 := by
      by_cases e : b = i
      · subst b
        simpa [F,R] using hk a i
      · simpa [F,R,Matrix.updateCol_apply,e,k] using h0 a b
    have hd := hasDerivAt_det (F i) R 0 hR
    rw [Finset.sum_eq_single i] at hd
    · have e : (F i 0).updateCol i (fun j => R j i) =
          (1 : Matrix ι ι ℝ).updateCol i (fun j => ∑ l, H l i • (1 : Matrix ι ι ℝ) j l) := by
        ext a b
        by_cases h : b = i <;> simp [F,R,g,h,Matrix.one_apply]
      rw [e, Matrix.det_updateCol_sum,Matrix.det_one,smul_eq_mul,mul_one] at hd
      exact hd
    · intro j _ hj
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro a
      simp [R,hj]
    · simp
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => col i)).congr_of_eventuallyEq
  filter_upwards [hg] with t ht
  exact (hasDerivAt_det G (K t) t ht).deriv


def Jet (f : ℝ → ℝ) (a : ℝ) : Prop :=
  f 0 = 1 ∧ HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) a 0 ∧
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t

lemma Jet.sqrt {f : ℝ → ℝ} {a : ℝ} (h : Jet f a) :
    Jet (fun t => Real.sqrt (f t)) (a/2) := by
  obtain ⟨h0,h1,h2,hd⟩ := h
  have hn : f 0 ≠ 0 := by simp [h0]
  have he := h1.continuousAt.eventually_ne hn
  have hs : HasDerivAt (fun t => Real.sqrt (f t)) 0 0 := by simpa using h1.sqrt hn
  refine ⟨by simp [h0],hs,?_,?_⟩
  · have q := h2.fun_div (hs.const_mul 2) (by simp [h0])
    have e : deriv (fun t => Real.sqrt (f t)) =ᶠ[𝓝 0]
        fun t => deriv f t / (2 * Real.sqrt (f t)) := by
      filter_upwards [hd,he] with t ht ht'
      exact (ht.hasDerivAt.sqrt ht').deriv
    apply HasDerivAt.congr_of_eventuallyEq _ e
    convert q using 1
    rw [h0,Real.sqrt_one]
    ring
  · filter_upwards [hd,he] with t ht ht'
    exact (ht.hasDerivAt.sqrt ht').differentiableAt

lemma Jet.inv {f : ℝ → ℝ} {a : ℝ} (h : Jet f a) :
    HasDerivAt (fun t => (f t)⁻¹) 0 0 ∧ HasDerivAt (deriv (fun t => (f t)⁻¹)) (-a) 0 := by
  obtain ⟨h0,h1,h2,hd⟩ := h
  have hn : f 0 ≠ 0 := by simp [h0]
  refine ⟨by simpa using! h1.inv hn,?_⟩
  have e : deriv (fun t => (f t)⁻¹) =ᶠ[𝓝 0] fun t => -deriv f t / f t ^ 2 := by
    filter_upwards [hd,h1.continuousAt.eventually_ne hn] with t ht ht'
    exact (ht.hasDerivAt.inv ht').deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  simpa [h0] using h2.neg.fun_div (h1.pow 2) (by simp [h0])

def jacEntry (v u w : X M) (s : ℝ) :=
  let L := mfderiv 𝓘(ℝ,X M) M.model (P.e y) (s • v)
  A.g.g (P.e y (s • v)) (L u) (L w)

lemma entryDeriv (v u w : X M) {t : ℝ} (ht : t • v ∈ (P.e y).source) :
    HasDerivAt (fun s => jacEntry P y v u w s)
      (C P y v u w (P.e y (t • v)) + C P y v w u (P.e y (t • v))) t := by
  have ho := (P.e y).open_target
  have h := along P y (A.g.smooth _ ho _ _ (reg P y u) (reg P y w)) v ht
  rw [compatible M A.g _ ho _ _ _ (reg P y v) (reg P y u) (reg P y w) _
    ((P.e y).map_source ht), A.g.symm _ (parallelCoord P y u _)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_id.smul (continuous_const (y := v))).continuousAt
      ((P.e y).open_source.mem_nhds ht)] with s hs
  change s • v ∈ (P.e y).source at hs
  unfold parallelCoord
  rw [pushed_exp P y _ hs,pushed_exp P y _ hs]
  rfl

lemma gramJet (v : X M) (b : Frame M y) (hb : orthonormal A.g y b) :
    Jet (fun t => (jacMatrix P y v b t).det) (-2 * ricci A.g y v v / 3) := by
  let G := jacMatrix P y v b
  let K := fun t : ℝ => Matrix.of fun i j =>
    C P y v (b i) (b j) (P.e y (t • v)) + C P y v (b j) (b i) (P.e y (t • v))
  let H := Matrix.of fun i j => D P y v v (b i) (b j) + D P y v v (b j) (b i)
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, HasDerivAt (fun s => G s i j) (K t i j) t := by
    filter_upwards [near P y v] with t ht i j
    exact entryDeriv P y v (b i) (b j) ht
  have hk (i j) : HasDerivAt (fun s => K s i j) (H i j) 0 :=
    (centerDeriv P y v v (b i) (b j)).add (centerDeriv P y v v (b j) (b i))
  have g : G 0 = 1 := by
    refine Eq.trans ?_ hb
    ext i j
    have e (u w : X M) :
        A.g.g (P.e y 0) (parallelCoord P y u (P.e y 0)) (parallelCoord P y w (P.e y 0)) =
          A.g.g y u w := by rw [center_eq,atCenter,atCenter]
    have a (u w : X M) : jacEntry P y v u w 0 = A.g.g y u w := by
      have h := e u w
      unfold parallelCoord at h
      rw [pushed_exp P y _ (zero_mem P y),pushed_exp P y _ (zero_mem P y)] at h
      unfold jacEntry
      rw [zero_smul ℝ v]
      exact h
    exact a (b i) (b j)
  have k : K 0 = 0 := by
    have a (u w : X M) : C P y v u w (P.e y ((0:ℝ) • v)) +
        C P y v w u (P.e y ((0:ℝ) • v)) = 0 := by
      rw [zero_smul ℝ v,center_eq,zeroC,zeroC,add_zero]
    ext i j
    exact a (b i) (b j)
  have tr : H.trace = -2 * ricci A.g y v v / 3 := by
    have a (u : X M) : D P y v v u u + D P y v v u u = -2 * rm A.g y u v v u / 3 := by
      rw [curvatureD]
      ring
    rw [ricciSum y A.g v b hb,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => a (b i)
  obtain ⟨h1,h2⟩ := detJet G K H g k hg hk
  rw [tr] at h2
  refine ⟨show (G 0).det = 1 by rw [g,Matrix.det_one],h1,h2,?_⟩
  filter_upwards [hg] with t ht
  exact (P202.Geometry.VolumeFirstVariation.hasDerivAt_det G (K t) t ht).differentiableAt

end Density

theorem densityJet : densityJetType := by
  intro M E A μ r P y v b hb
  have h := (Density.gramJet P y v b hb).sqrt.sqrt.inv
  rw [show -(-2 * ricci A.g y v v / 3 / 2 / 2) = ricci A.g y v v / 6 by ring] at h
  exact h

end IndexGeometry.GEO12.Heat.C03_05


import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeHeatSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeHeatBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderBundle
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C601 C606
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}

lemma spatial_mul {f g : M → Mat r} (hf : S x f) (hg : S x g) (v : Tangent M x) :
    diff (f*g) x v = diff f x v * g x + f x * diff g x v := by
  simpa only [dir, ext_self] using dir_mul (X := extend x v) hf hg

lemma spatial_congr {f g : M → Mat r} (h : f =ᶠ[𝓝 x] g) (v : Tangent M x) :
    diff f x v = diff g x v := by
  simpa only [dir, ext_self] using dir_congr (X := extend x v) h

lemma conjugate_derivative {g f h : M → Mat r} (o : IsOpen U) (hx : x ∈ U)
    (hg : FrameChange U g) (hf : S x f) (hh : S x h)
    (he : ∀ y ∈ U, h y = (g y)ᴴ * f y * g y)
    (A : Form M r 1) (v : Tangent M x) :
    let B := transform A g x v
    diff h x v + B * h x - h x * B =
      (g x)ᴴ * (diff f x v + part A x v * f x - f x * part A x v) * g x := by
  intro B
  have sg : S x g := fun i j => (hg.1 i j).contMDiffAt (o.mem_nhds hx)
  have eq : g * h =ᶠ[𝓝 x] f * g := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp only [Pi.mul_apply, he y hy, ← mul_assoc, (hg.2 y hy).2, one_mul]
  have e : g x * h x = f x * g x := eq.eq_of_nhds
  have ed := spatial_congr eq v
  rw [spatial_mul sg hh, spatial_mul hf sg] at ed
  have eb : g x * B = part A x v * g x + diff g x v := by
    simp only [B, transform, mul_add, ← mul_assoc, (hg.2 x hx).2, one_mul]
  have step : g x * (diff h x v + B * h x - h x * B) =
      (diff f x v + part A x v * f x - f x * part A x v) * g x := by
    rw [mul_sub, mul_add, ← mul_assoc, eb, ← mul_assoc (g x) (h x), e,
      mul_assoc (f x) (g x), eb, add_mul, mul_assoc (part A x v) (g x), e,
      show g x * diff h x v = _ from eq_sub_of_add_eq' ed]
    noncomm_ring
  rw [mul_assoc (g x)ᴴ, ← step, ← mul_assoc, (hg.2 x hx).1, one_mul]

lemma eval_two {F : Form M r 2} (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (u v : Tangent M x) : S x (fun y => F y ![extend x u y, extend x v y]) := by
  obtain ⟨V,hV,op,m⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds hx) (inter_mem (extVF u) (extVF v)))
  have hv : ∀ i : Fin 2, VectorFieldOn M V (![extend x u, extend x v] i) := by
    intro i y hy
    fin_cases i
    · exact (hV hy).2.1.contMDiffWithinAt
    · exact (hV hy).2.2.contMDiffWithinAt
  have s := hf V op (fun _ h => (hV h).1) _ hv
  have eq (y : M) : (fun i => ![extend x u, extend x v] i y) =
      ![extend x u y, extend x v y] := by funext i; fin_cases i <;> rfl
  simp_rw [eq] at s
  exact fun i j => (s i j).contMDiffAt (op.mem_nhds m)

lemma adjoint_covariance {g : M → Mat r} {A B : Form M r 1} {F H : Form M r 2}
    (o : IsOpen U) (hx : x ∈ U) (hg : FrameChange U g)
    (hb : ∀ v, part B x v = transform A g x v)
    (hf : SmoothOnForm U F) (hh : SmoothOnForm U H)
    (he : ∀ y ∈ U, ∀ u v, H y ![u,v] = (g y)ᴴ * F y ![u,v] * g y)
    (m : RiemannianMetric M) (w : Tangent M x) :
    adjointTwo m B H x w = (g x)ᴴ * adjointTwo m A F x w * g x := by
  unfold adjointTwo
  dsimp only
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have d := conjugate_derivative o hx hg (eval_two o hx hf (basis x j) w)
    (eval_two o hx hh (basis x j) w) (fun y hy => he y hy _ _) A (basis x i)
  simp only [ext_self] at d
  rw [hb, d, he x hx, he x hx]
  noncomm_ring

lemma canonical_curvature {A : Form M r 1} (o : IsOpen U) (h : SmoothOnForm U A) :
    Curvature U A (C601.F o h) := by
  refine ⟨Fs o h, ?_⟩
  intro x hx v
  rw [Fe o h hx, curv]

open _root_.Manifold in
lemma diff_skew {f : M → Mat r} (hf : S x f) (hs : ∀ᶠ y in 𝓝 x, (f y)ᴴ = -f y)
    (v : Tangent M x) : (diff f x v)ᴴ = -diff f x v := by
  have e : diff (fun y => (f y)ᴴ) x v = diff (-f) x v := spatial_congr hs v
  rw [← show diff (-f) x v = -diff f x v from by
    ext i j
    exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (x := x)
      (g := fun y => f y i j)) v, ← e]
  ext i j
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have d := mvfderiv_comp_apply x ((c.differentiable _).mdifferentiableAt)
    (hf.md j i) v
  rw [mvfderiv_eq_fderiv, c.hasFDerivAt.fderiv] at d
  exact d.symm

lemma chi_skew {A₀ A : Form M r 1} (o : IsOpen U) (hx : x ∈ U)
    (h₀ : Potential U A₀) (h : Potential U A) (m : RiemannianMetric M) :
    (chi m A₀ A x)ᴴ = -chi m A₀ A x := by
  have sk (y) (hy : y ∈ U) (v : Tangent M y) :
      (part (A - A₀) y v)ᴴ = -part (A - A₀) y v := by
    change (A y _ - A₀ y _)ᴴ = -(A y _ - A₀ y _)
    rw [Matrix.conjTranspose_sub, h.2 y hy, h₀.2 y hy]
    abel
  have ds (u v : Tangent M x) :
      (diff (fun y => part (A - A₀) y (extend x u y)) x v)ᴴ =
        -diff (fun y => part (A - A₀) y (extend x u y)) x v := by
    apply diff_skew
    · exact (evS o h.1 hx (extVF u)).minus (evS o h₀.1 hx (extVF u))
    · filter_upwards [o.mem_nhds hx] with y hy using sk y hy _
  have sk₀ (v : Tangent M x) : (part A₀ x v)ᴴ = -part A₀ x v := h₀.2 x hx _
  unfold chi
  dsimp only
  rw [Matrix.conjTranspose_neg]
  congr 1
  simp only [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul, star_trivial, ← smul_neg]
  congr 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    ds, sk x hx, sk₀]
  noncomm_ring

lemma chi_transition {P : Frames M r} {A₀ A : LocalForms M r}
    (h₀ : Connection P A₀) (h : Connection P A) (m : RiemannianMetric M)
    (a b : M) (hx : x ∈ P.patch a ∩ P.patch b) :
    chi m (A₀ b) (A b) x = (P.τ a b x)ᴴ * chi m (A₀ a) (A a) x * P.τ a b x := by
  have he (y) (hy : y ∈ P.patch a ∩ P.patch b) (w : Tangent M y) :
      part (A b - A₀ b) y w =
        (P.τ a b y)ᴴ * part (A a - A₀ a) y w * P.τ a b y := by
    have sub (p : M) : part (A p - A₀ p) y w = part (A p) y w - part (A₀ p) y w := rfl
    rw [sub, sub, h.2 a b y hy, h₀.2 a b y hy]
    unfold transform
    noncomm_ring
  have hs (p : M) (hp : x ∈ P.patch p) (w : Tangent M x) :
      S x (fun y => part (A p - A₀ p) y (extend x w y)) :=
    (evS (P.opened p) (h.1 p).1 hp (extVF w)).minus
      (evS (P.opened p) (h₀.1 p).1 hp (extVF w))
  unfold chi
  dsimp only
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have d := conjugate_derivative ((P.opened a).inter (P.opened b)) hx (P.unitary a b)
    (hs a hx.1 (basis x j)) (hs b hx.2 (basis x j)) (fun y hy => he y hy _)
    (A₀ a) (basis x i)
  simp only [ext_self] at d
  rw [h₀.2 a b x hx, d, he x hx]
  noncomm_ring

open Transport.Native
lemma real_dir {f : M → Mat r} (h : S x f) (X : TangentField M)
    (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    c (dir X f x i j) = act X (fun y => c (f y i j)) x := by
  have d := mvfderiv_comp_apply x ((c.differentiable _).mdifferentiableAt)
    (h.md i j) (X x)
  rw [mvfderiv_eq_fderiv, c.hasFDerivAt.fderiv] at d
  exact d.symm

section Divergence
open TensorCalculus

def entry (c : ℂ →L[ℝ] ℝ) (i j : Fin r) : Mat r →ₗ[ℝ] ℝ where
  toFun b := c (b i j)
  map_add' _ _ := map_add c _ _
  map_smul' _ _ := map_smul c _ _

def projected (p : Mat r →ₗ[ℝ] ℝ) (b : Form M r 1) : OneForm M :=
  fun y => p.comp (L b y)

variable {A A₀ : Form M r 1}

lemma diff_ev_smooth (h₀ : Potential U A₀) (ha : Potential U A)
    {V : Set M} (op : IsOpen V) (sub : V ⊆ U) {X : TangentField M}
    (hv : VectorFieldOn M V X) (hy : x ∈ V) : S x (ev (A - A₀) X) :=
  fun i j => ((ha.1 V op sub (fun _ => X) (fun _ => hv) i j).contMDiffAt
    (op.mem_nhds hy)).sub ((h₀.1 V op sub (fun _ => X) (fun _ => hv) i j).contMDiffAt
    (op.mem_nhds hy))

lemma projected_smooth (h₀ : Potential U A₀) (ha : Potential U A)
    (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    CovectorFieldOn M U (projected (entry c i j) (A - A₀)) := by
  intro V op sub X hv y hy
  exact (c.contDiff.contDiffAt.comp_contMDiffAt
    (diff_ev_smooth h₀ ha op sub hv hy i j)).contMDiffWithinAt

def bracketB (p : Mat r →ₗ[ℝ] ℝ) (B b : Form M r 1) : BilinearField M :=
  fun y => {
    toFun := fun u => {
      toFun := fun v => p (L B y u * L b y v - L b y v * L B y u)
      map_add' := by
        intro v w
        rw [map_add, mul_add, add_mul, add_sub_add_comm, map_add]
      map_smul' := by
        intro t v
        rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul]
        rfl }
    map_add' := by
      intro u v
      ext w
      change p (L B y (u+v) * L b y w - L b y w * L B y (u+v)) = _ + _
      rw [map_add, add_mul, mul_add, add_sub_add_comm, map_add]
      rfl
    map_smul' := by
      intro t u
      ext w
      change p (L B y (t • u) * L b y w - L b y w * L B y (t • u)) = t • _
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]
      rfl }

open Classical in
def covB (m : RiemannianMetric M) (α : OneForm M) : BilinearField M :=
  fun y => if h : DiffField y (raised m α) then
    (m.g y).comp (leviLinear m h)
  else 0

lemma covB_eval (m : RiemannianMetric M) {α : OneForm M} (o : IsOpen U)
    (h : CovectorFieldOn M U α) (hx : x ∈ U) (X : TangentField M) :
    covB m α x (X x) = covectorD m X α x := by
  unfold covB
  rw [dite_eq_left (diff_of_smooth o hx (raised_smooth m o h))]
  rfl

lemma covB_smooth (m : RiemannianMetric M) {α : OneForm M} (o : IsOpen U)
    (h : CovectorFieldOn M U α) : bilinearOn U (covB m α) := by
  intro V op sub X Y hv hw
  have hs : CovectorFieldOn M V α := fun W ow sw => h W ow (sw.trans sub)
  apply (covectorD_smooth m op hs hv V op Subset.rfl Y hw).congr
  intro y hy
  rw [covB_eval m o h (sub hy)]


def derivativeB (m : RiemannianMetric M) (p : Mat r →ₗ[ℝ] ℝ)
    (B b : Form M r 1) : BilinearField M :=
  covB m (projected p b) + bracketB p B b

lemma derivativeB_smooth (m : RiemannianMetric M) (o : IsOpen U)
    (h₀ : Potential U A₀) (ha : Potential U A) (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    bilinearOn U (derivativeB m (entry c i j) A₀ (A - A₀)) := by
  intro V op sub X Y hv hw
  have h := covB_smooth m o (projected_smooth h₀ ha c i j) V op sub X Y hv hw
  have q : ScalarOn M V (fun y => bracketB (entry c i j) A₀ (A - A₀) y (X y) (Y y)) := by
    intro y hy
    have s : S y (ev A₀ X) := fun k l =>
      (h₀.1 V op sub (fun _ => X) (fun _ => hv) k l).contMDiffAt (op.mem_nhds hy)
    have t := diff_ev_smooth h₀ ha op sub hw hy
    exact (c.contDiff.contDiffAt.comp_contMDiffAt
      (((s.times t).minus (t.times s)) i j)).contMDiffWithinAt
  exact h.add q

lemma derivativeB_apply (m : RiemannianMetric M) (o : IsOpen U)
    (h₀ : Potential U A₀) (ha : Potential U A) (c : ℂ →L[ℝ] ℝ) (i j : Fin r)
    {V : Set M} (op : IsOpen V) (sub : V ⊆ U) (hx : x ∈ V)
    {X Y : TangentField M} (hv : VectorFieldOn M V X) (hw : VectorFieldOn M V Y) :
    let b := A - A₀
    let p := entry c i j
    derivativeB m p A₀ b x (X x) (Y x) = p (dir X (ev b Y) x +
      part A₀ x (X x) * part b x (Y x) - part b x (Y x) * part A₀ x (X x) -
      part b x (nabla m X Y x)) := by
  intro b p
  have hs : CovectorFieldOn M V (projected p b) :=
    fun W ow sw => projected_smooth h₀ ha c i j W ow (sw.trans sub)
  have e : p (dir X (ev b Y) x) = d (fun y => projected p b y (Y y)) x (X x) :=
    real_dir (diff_ev_smooth h₀ ha op sub hw hx) X c i j
  change covB m (projected p b) x (X x) (Y x) +
    p (part A₀ x (X x) * part b x (Y x) - part b x (Y x) * part A₀ x (X x)) = _
  rw [covB_eval m op hs hx, covectorD_eval m op hx hs hv hw]
  unfold dualD
  simp only [map_sub, map_add, e]
  change _ - p (part b x (nabla m X Y x)) + _ = _
  abel

lemma chi_entry (m : RiemannianMetric M) (o : IsOpen U) (hx : x ∈ U)
    (h₀ : Potential U A₀) (ha : Potential U A) (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    entry c i j (chi m A₀ A x) =
      -contraction m (derivativeB m (entry c i j) A₀ (A - A₀)) x := by
  let V := U ∩ (extChartAt M.model x).source
  have op : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hv : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have s (u : Tangent M x) : VectorFieldOn M V (extend x u) :=
    (extend_smooth x u).mono inter_subset_right
  unfold chi contraction traceMetric
  simp only [map_neg, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have h := derivativeB_apply m o h₀ ha c i j op inter_subset_left hv
    (s (basis x k)) (s (basis x l))
  simp only [ext_self, dir, nabla] at h
  rw [h]
  rfl

lemma chi_smooth (m : RiemannianMetric M) (o : IsOpen U)
    (h₀ : Potential U A₀) (ha : Potential U A) :
    SmoothMatrix U (chi m A₀ A) := by
  intro i j
  have hs (c : ℂ →L[ℝ] ℝ) : ScalarOn M U (fun y => c (chi m A₀ A y i j)) := by
    apply (contraction_smooth m _ o (derivativeB_smooth m o h₀ ha c i j)).neg.congr
    exact fun y hy => chi_entry m o hy h₀ ha c i j
  let l : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have a := Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (hs Complex.reCLM)
  have b := l.contDiff.contMDiff.comp_contMDiffOn (hs Complex.imCLM)
  apply (a.add b).congr
  intro y _
  simp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    l, ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [mul_comm, Complex.re_add_im]

end Divergence

lemma connection_of_section {P : Frames M r} {m : RiemannianMetric M} {V : M → Set M}
    (D : ModelData P m V) {A₀ : LocalForms M r} (h₀ : Connection P A₀)
    {u : Sobolev.Field D.E} (hu : D.E.SectionOn univ u) :
    Connection P (connectionOf D A₀ u) := by
  constructor
  · intro a
    constructor
    · intro W o hw X hs i j
      exact ((h₀.1 a).1 W o hw X hs i j).add
        (D.smooth univ isOpen_univ u hu a W o (fun y hy => ⟨mem_univ _,hw hy⟩) X hs i j)
    · intro x hx v
      have h := (D.range_iff a x hx _).mp ⟨u x,rfl⟩ v
      change (A₀ a x v + D.decode a x (u x) v)ᴴ = -(A₀ a x v + D.decode a x (u x) v)
      rw [Matrix.conjTranspose_add, (h₀.1 a).2 x hx, h]
      abel
  · intro a b x hx v
    have e (p : M) : part (connectionOf D A₀ u p) x v =
        part (A₀ p) x v + D.decode p x (u x) (fun _ => v) := rfl
    unfold transform
    rw [e, e, h₀.2 a b x hx, D.overlap a b x hx]
    unfold transform
    noncomm_ring

lemma curvature_skew {A : Form M r 1} {F : Form M r 2} (o : IsOpen U) (hx : x ∈ U)
    (ha : Potential U A) (hf : Curvature U A F) (u v : Tangent M x) :
    (F x ![u,v])ᴴ = -F x ![u,v] := by
  have d (w z : Tangent M x) :
      (dir (extend x w) (ev A (extend x z)) x)ᴴ =
        -dir (extend x w) (ev A (extend x z)) x := by
    apply diff_skew (evS o ha.1 hx (extVF z))
    filter_upwards [o.mem_nhds hx] with y hy using ha.2 y hy _
  have s (w) : (ev A (extend x w) x)ᴴ = -ev A (extend x w) x := ha.2 x hx _
  rw [hf.2 x hx, curv, Rext]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, d, s]
  noncomm_ring

lemma adjoint_skew {A : Form M r 1} {F : Form M r 2} (o : IsOpen U) (hx : x ∈ U)
    (ha : Potential U A) (hf : Curvature U A F) (m : RiemannianMetric M) (w : Tangent M x) :
    (adjointTwo m A F x w)ᴴ = -adjointTwo m A F x w := by
  have d (u v : Tangent M x) :
      (diff (fun y => F y ![extend x u y, extend x w y]) x v)ᴴ =
        -diff (fun y => F y ![extend x u y, extend x w y]) x v := by
    apply diff_skew (eval_two o hx hf.1 u w)
    filter_upwards [o.mem_nhds hx] with y hy using curvature_skew o hy ha hf _ _
  have s (v) : (part A x v)ᴴ = -part A x v := ha.2 x hx _
  unfold adjointTwo
  dsimp only
  rw [Matrix.conjTranspose_neg]
  congr 1
  simp only [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul, star_trivial, ← smul_neg]
  congr 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    d, s, curvature_skew o hx ha hf]
  noncomm_ring

lemma rhs_skew {A₀ A : Form M r 1} {F : Form M r 2} (o : IsOpen U) (hx : x ∈ U)
    (h₀ : Potential U A₀) (ha : Potential U A) (hf : Curvature U A F)
    (m : RiemannianMetric M) (w : Tangent M x) :
    (rhs m A₀ A F x w)ᴴ = -rhs m A₀ A F x w := by
  have hs : S x (chi m A₀ A) := fun i j =>
    (chi_smooth m o h₀ ha i j).contMDiffAt (o.mem_nhds hx)
  have d := diff_skew hs (by
    filter_upwards [o.mem_nhds hx] with y hy using chi_skew o hy h₀ ha m) w
  have s : (part A x w)ᴴ = -part A x w := ha.2 x hx _
  simp only [rhs, correction, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, d, s, chi_skew o hx h₀ ha m,
    adjoint_skew o hx ha hf]
  noncomm_ring

lemma curvature_congr {A B : Form M r 1}
    (e : ∀ᶠ y in 𝓝 x, ∀ v, part A y v = part B y v) (u v : Tangent M x) :
    curvatureAt A x u v = curvatureAt B x u v := by
  have h (w : Tangent M x) : ev A (extend x w) =ᶠ[𝓝 x] ev B (extend x w) :=
    e.mono fun y hy => hy _
  rw [curv, curv, Rext, Rext, dir_congr (h v), dir_congr (h u),
    (h v).eq_of_nhds, (h u).eq_of_nhds]

lemma restriction {k : ℕ} {F : Form M r k} {V : Set M} (h : SmoothOnForm U F)
    (s : V ⊆ U) : SmoothOnForm V F :=
  fun W o hw => h W o (hw.trans s)

lemma rhs_transition {P : Frames M r} {A₀ A : LocalForms M r}
    (h₀ : Connection P A₀) (h : Connection P A) (m : RiemannianMetric M)
    (a b : M) (hx : x ∈ P.patch a ∩ P.patch b)
    {F H : Form M r 2} (hf : Curvature (P.patch a) (A a) F)
    (hh : Curvature (P.patch b) (A b) H) (w : Tangent M x) :
    rhs m (A₀ b) (A b) H x w =
      (P.τ a b x)ᴴ * rhs m (A₀ a) (A a) F x w * P.τ a b x := by
  have o := (P.opened a).inter (P.opened b)
  have ha := restriction (h.1 a).1 (inter_subset_left (t := P.patch b))
  have e (y) (hy : y ∈ P.patch a ∩ P.patch b) (u v : Tangent M y) :
      H y ![u,v] = (P.τ a b y)ᴴ * F y ![u,v] * P.τ a b y := by
    have eq : ∀ᶠ z in 𝓝 y, ∀ w, part (A b) z w =
        part (transformed (A a) (P.τ a b)) z w :=
      (o.eventually_mem hy).mono fun z hz => h.2 a b z hz
    rw [hh.2 y hy.2, curvature_congr eq, hf.2 y hy.1]
    have d := cov o ha hy (P.unitary a b) u v
    rw [(canonical_curvature o ha).2 y hy] at d
    exact d
  have adj := adjoint_covariance o hx (P.unitary a b) (h.2 a b x hx)
    (restriction hf.1 inter_subset_left) (restriction hh.1 inter_subset_right) e m w
  have hs (p) (hp : x ∈ P.patch p) : S x (chi m (A₀ p) (A p)) := fun i j =>
    (chi_smooth m (P.opened p) (h₀.1 p) (h.1 p) i j).contMDiffAt ((P.opened p).mem_nhds hp)
  have d := conjugate_derivative o hx (P.unitary a b) (hs a hx.1) (hs b hx.2)
    (fun _ hy => chi_transition h₀ h m a b hy) (A a) w
  unfold rhs correction
  dsimp only
  rw [adj, h.2 a b x hx, d]
  noncomm_ring
open TensorCalculus
variable {F : Form M r 2}

def leftSlot (F : Form M r 2) (x : M) (v : Tangent M x) : Tangent M x →ₗ[ℝ] Mat r :=
  (F x).toMultilinearMap.toLinearMap ![v,v] 0

@[simp] lemma leftSlot_apply (F : Form M r 2) (x : M) (v u : Tangent M x) :
    leftSlot F x v u = F x ![u,v] := by
  change F x (Function.update ![v,v] 0 u) = _
  congr 1
  funext k
  fin_cases k <;> simp

def twoLin (F : Form M r 2) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] Mat r where
  toFun v := leftSlot F x v
  map_add' := by
    intro v w
    ext u : 1
    rw [LinearMap.add_apply, leftSlot_apply, leftSlot_apply, leftSlot_apply,
      flip2 F (v+w) u, flip2 F v u, flip2 F w u, ← leftSlot_apply, map_add]
    simp [add_comm]
  map_smul' := by
    intro t v
    ext u : 1
    change leftSlot F x (t • v) u = t • leftSlot F x v u
    rw [leftSlot_apply, leftSlot_apply, flip2 F (t • v) u, flip2 F v u,
      ← leftSlot_apply, map_smul, smul_neg, leftSlot_apply]


lemma diff_linear (f : M → Mat r) : IsLinearMap ℝ (diff f x) := by
  constructor
  · intro u v
    ext i j
    exact map_add (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => f y i j) x) u v
  · intro c u
    ext i j
    exact map_smul (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => f y i j) x) c u

lemma pair_linear (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (u v : Tangent M x) :
    IsLinearMap ℝ (fun w => diff (fun y => F y ![extend x v y, extend x w y]) x u) := by
  let f (w : Tangent M x) := fun y => F y ![extend x v y, extend x w y]
  have hs (w) : D x (f w) := (eval_two o hx hf v w).md
  have h (y : M) (w) : f w y = twoLin F y (extend x w y) (extend x v y) :=
    (leftSlot_apply _ _ _ _).symm
  constructor
  · intro w z
    have e : f (w+z) = f w + f z := by
      funext y
      simp only [Pi.add_apply,h,extend,components,map_add,LinearMap.add_apply]
    have d := dir_add (X := extend x u) (hs w) (hs z)
    rw [← e] at d
    simpa only [dir,ext_self] using d
  · intro c w
    have e : f (c • w) = (fun _ : M => c) • f w := by
      funext y
      simp only [Pi.smul_apply',h,extend,components,map_smul,LinearMap.smul_apply]
    have d := dir_smul (X := extend x u) (b := fun _ => c) mdifferentiableAt_const (hs w)
    rw [← e] at d
    simpa [dir,ext_self, mvfderiv] using d

lemma rhs_linear (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (m : RiemannianMetric M) (A₀ A : Form M r 1) :
    IsLinearMap ℝ (rhs m A₀ A F x) := by
  have h (u v : Tangent M x) : F x ![v,u] = twoLin F x u v :=
    (leftSlot_apply _ _ _ _).symm
  have l (u v : Tangent M x) : leviCivita m (extend x v) x u =
      leviLinear m (diff_extend u) v := coordinate_symmetry m x u v
  have p (w) : part A x w = L A x w := rfl
  constructor
  · intro u v
    simp only [rhs,correction,adjointTwo, (diff_linear _).map_add,
      (pair_linear o hx hf _ _).map_add, p, h, l, map_add, LinearMap.add_apply,
      mul_add, add_mul, add_add_add_comm, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
    abel
  · intro c u
    simp only [rhs,correction,adjointTwo, (diff_linear _).map_smul,
      (pair_linear o hx hf _ _).map_smul, p, h, l, map_smul, LinearMap.smul_apply,
      mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_neg, Finset.smul_sum,
      smul_comm c]

section Germ
open Sobolev Parabolic.Systems
variable {E : SmoothBundle M ℝ}

lemma global_germ (hM : Closed M) {u : Field E} (o : IsOpen U) (hx : x ∈ U)
    (hu : E.SectionOn U u) : ∃ v : Field E, E.SectionOn univ v ∧ ∀ᶠ y in 𝓝 x, u y = v y := by
  letI : CompactSpace M := hM.1
  obtain ⟨b,hb,hz,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) o.isClosed_compl (isClosed_singleton (x := x))
    (Set.disjoint_singleton_right.mpr (not_not.mpr hx))
  refine ⟨fun y => b y • u y, ?_, ?_⟩
  · intro a i y hy
    apply ContMDiffAt.contMDiffWithinAt
    simp only [map_smul,Pi.smul_apply]
    by_cases h : y ∈ U
    · exact (b.contMDiff y).smul ((hu a i).contMDiffAt
        ((o.inter (E.opened a)).mem_nhds ⟨h,hy.2⟩))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hb.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from h))] with z hz'
      simp [hz']
  · rw [nhdsSet_singleton] at hz
    filter_upwards [hz] with y hy
    simp [hy]

lemma first_congr (D : E.Connection) {u v : Field E} (h : ∀ᶠ y in 𝓝 x, u y = v y)
    (w : Tangent M x) : first D u x w = first D v x w := by
  have e : (fun y => E.coord x y (u y)) =ᶠ[𝓝 x] fun y => E.coord x y (v y) :=
    h.mono fun y hy => congrArg (E.coord x y) hy
  unfold first
  rw [e.mfderiv_eq,h.self_of_nhds]
  rfl

lemma quasi_congr (G : Background E) (Q : QuasilinearData E) (a : M) (t : ℝ)
    {u v : Field E} (h : ∀ᶠ y in 𝓝 x, u y = v y) :
    quasiAt G Q a t u x = quasiAt G Q a t v x := by
  have e (j) : ∀ᶠ y in 𝓝 x, first G.conn u y (axis a y j) = first G.conn v y (axis a y j) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hy => first_congr G.conn hy _
  simp only [quasiAt,jet,Parabolic.Systems.principal,second,first_congr G.conn h, h.self_of_nhds,
    first_congr G.conn (e _)]

end Germ

section Assembly
open Sobolev Parabolic.Systems
variable {P : Frames M r} {m : RiemannianMetric M} {V : M → Set M}
    (D : ModelData P m V) {A₀ : LocalForms M r}

def Matches (A₀ : LocalForms M r) (Q : QuasilinearData D.E) :=
  ∀ u : Field D.E, D.E.SectionOn univ u → ∀ t a x, x ∈ patch D.E a →
    ∀ F, Curvature (P.patch a) (connectionOf D A₀ u a) F → ∀ i,
      D.decode a x (quasiAt D.G Q a t u x) (fun _ => chartFrame a x i) =
       rhs m (A₀ a) (connectionOf D A₀ u a) F x (chartFrame a x i)

lemma match_all {Q : QuasilinearData D.E} (hq : Matches D A₀ Q)
    {u : Field D.E} (hu : D.E.SectionOn univ u) (t : ℝ) (a : M) (hx : x ∈ patch D.E a)
    {F : Form M r 2} (hf : Curvature (P.patch a) (connectionOf D A₀ u a) F)
    (w : Tangent M x) :
    D.decode a x (quasiAt D.G Q a t u x) (fun _ => w) =
      rhs m (A₀ a) (connectionOf D A₀ u a) F x w := by
  let g := L (fun y => D.decode a y (quasiAt D.G Q a t u y)) x
  let f := (rhs_linear (P.opened a) (D.subset a hx.2).1 hf.1 m (A₀ a)
    (connectionOf D A₀ u a)).mk' _
  change g w = f w
  rw [← coframe_span hx.1 w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact congrArg (_ • ·) (hq u hu t a x hx F hf i)

lemma match_original (h₀ : Connection P A₀) {Q : QuasilinearData D.E} (hq : Matches D A₀ Q)
    {u : Field D.E} (hu : D.E.SectionOn univ u) (t : ℝ) (a : M) (hx : x ∈ P.patch a)
    {F : Form M r 2} (hf : Curvature (P.patch a) (connectionOf D A₀ u a) F)
    (w : Tangent M x) :
    D.decode a x (quasiAt D.G Q x t u x) (fun _ => w) =
      rhs m (A₀ a) (connectionOf D A₀ u a) F x w := by
  have ha := connection_of_section D h₀ hu
  have hc := canonical_curvature (P.opened x) (ha.1 x).1
  have h : x ∈ P.patch x ∩ P.patch a := ⟨P.covers x,hx⟩
  rw [D.overlap x a x h, match_all D hq hu t x ⟨mem_extChartAt_source x,D.E.covers x⟩ hc,
    rhs_transition h₀ ha m x a h hc hf]

lemma match_descent (h₀ : Connection P A₀) {Q : QuasilinearData D.E} (hq : Matches D A₀ Q)
    (a : M) (hx : x ∈ patch D.E a) (t : ℝ) {u : Field D.E} (o : IsOpen U)
    (h : x ∈ U) (hu : D.E.SectionOn U u) :
    quasiAt D.G Q a t u x = quasiAt D.G Q x t u x := by
  obtain ⟨v,hv,e⟩ := global_germ D.G.closed o h hu
  rw [quasi_congr D.G Q a t e, quasi_congr D.G Q x t e]
  have hp := (D.subset a hx.2).1
  have hf := canonical_curvature (P.opened a) ((connection_of_section D h₀ hv).1 a).1
  apply D.injective a x hp
  apply AlternatingMap.ext
  intro z
  have he : z = fun _ => z 0 := funext fun i => congrArg z (Subsingleton.elim i 0)
  rw [he,match_all D hq hv t a hx hf,match_original D h₀ hq hv t a hp hf]

end Assembly

open Sobolev Parabolic.Systems Localization.Bundle Localization.Charts
variable {P : Frames M r} {m : RiemannianMetric M} {V : M → Set M}
    (D : ModelData P m V)

def embed : Vec D.E →ₗ[ℝ] Components M r where
  toFun v i := (D.tuple v i).val
  map_add' v w := by simp; rfl
  map_smul' c v := by simp; rfl

lemma embed_inj : LinearMap.ker (embed D) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro v w h
  apply D.tuple.injective
  funext i
  exact Subtype.ext (congrFun h i)

abbrev Lower (M : Manifold) (r : ℕ) :=
  Model M × Components M r × (Fin M.dim → Components M r) → Components M r

def ordinary (W : Correction D.E) (z : Jet D.E) (i : Ix M) : Vec D.E :=
  fun u => z.2.2.2 i u - ∑ w, W.firstOrder i u w z.1 * z.2.2.1 w

def excess (W : Correction D.E) (z : Jet D.E) (i j : Ix M) : Vec D.E :=
  fun u => (∑ k, ∑ w, W.gradient i j k u w z.1 * ordinary D W z k w) +
    ∑ w, W.value i j u w z.1 * z.2.2.1 w

def inputJet (W : Correction D.E) (z : Jet D.E) :=
  (z.1, embed D z.2.2.1, fun i => embed D (ordinary D W z i))

def chartGram (m : RiemannianMetric M) (a x : M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => m.g x (chartFrame a x i) (chartFrame a x j)

lemma chartGram_positive (m : RiemannianMetric M) {a : M}
    (hx : x ∈ (extChartAt M.model a).source) : (chartGram m a x).PosDef := by
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hx
  let b := (Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv
  have hb (i) : chartFrame a x i = b i := by
    unfold chartFrame extend
    rw [TensorCalculus.coord_basis, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  simp only [chartGram,hb]
  exact gramPositive m x b

lemma inverse_metric_smooth (m : RiemannianMetric M) (a : M) (i j : Fin M.dim) :
    ScalarOn M (extChartAt M.model a).source (fun x => (chartGram m a x)⁻¹ i j) := by
  intro y hy
  have op := isOpen_extChartAt_source (I := M.model) a
  have ha (k l) : TensorCalculus.SmoothScalar y (fun z => chartGram m a z k l) :=
    (m.smooth _ op _ _ (extend_smooth a (basis a k))
      (extend_smooth a (basis a l))).contMDiffAt (op.mem_nhds hy)
  have eq : ∀ᶠ z in 𝓝 y, (chartGram m a z).mulVec (fun k => (chartGram m a z)⁻¹ k j)
      = fun k => (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) k j := by
    filter_upwards [op.mem_nhds hy] with z hz
    exact congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => fun k => B k j)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (chartGram_positive m hz).det_pos.ne'))
  exact (TensorCalculus.smooth_solution (chartGram m a)
    (fun _ k => (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) k j)
    (fun z k => (chartGram m a z)⁻¹ k j) ha (fun _ => contMDiffAt_const)
    (chartGram_positive m hy).det_pos.ne' eq i).contMDiffWithinAt


def metricCoeff (a : M) (z : Jet D.E) : Parabolic.Systems.Mat M :=
  fun i j => (chartGram m a ((chart a).symm z.1))⁻¹ i j

def region (a : M) : Set (Jet D.E) := domain D.E a univ ×ˢ univ

def system (W : ∀ _ : M, Correction D.E) (B : M → Lower M r) : QuasilinearData D.E where
  allowed := region D
  A := metricCoeff D
  B a z := (embed D).leftInverse (B a (inputJet D (W a) z)) -
    ∑ i, ∑ j, metricCoeff D a z i j • excess D (W a) z i j

lemma coeff_smooth (a : M) :
    ContDiffOn ℝ ∞ (metricCoeff D a) (region D a) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h := ((inverse_metric_smooth m a i j).comp
    ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
      (fun y (hy : y ∈ domain D.E a univ) => (domain_target hy).1))
    (fun _ hy => (domain_target hy).2.1)).contDiffOn
  exact h.comp contDiffOn_fst (fun _ hz => hz.1)

lemma coeff_pos (a : M) (z : Jet D.E) (hz : z ∈ region D a) :
    Positive (metricCoeff D a z) := by
  have h := (chartGram_positive m (domain_target hz.1).2.1).inv
  constructor
  · intro i j
    simpa only [Matrix.conjTranspose_apply,star_trivial,metricCoeff] using
      congrArg (fun A => A j i) h.isHermitian.eq
  · intro ξ hξ
    have p := h.dotProduct_mulVec_pos hξ
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm,
      mul_left_comm, mul_assoc, quad, metricCoeff] using p

lemma lower_smooth (a : M) (W : M → Correction D.E) (B : M → Lower M r)
    (hw : (W a).smooth (domain D.E a univ))
    (hb : ContDiffOn ℝ ∞ (B a) (domain D.E a univ ×ˢ univ)) :
    ContDiffOn ℝ ∞ ((system D W B).B a) (region D a) := by
  have hv : ContDiffOn ℝ ∞ (fun z : Jet D.E => z.2.2.1) (region D a) := by fun_prop
  have hp (i u) : ContDiffOn ℝ ∞ (fun z : Jet D.E => z.2.2.2 i u) (region D a) := by fun_prop
  have hx : MapsTo Prod.fst (region D a) (domain D.E a univ) := fun _ hz => hz.1
  have ho (i) : ContDiffOn ℝ ∞ (fun z => ordinary D (W a) z i) (region D a) := by
    refine contDiffOn_pi.mpr fun u => (hp i u).sub ?_
    exact ContDiffOn.sum fun w _ => ((hw.1 i u w).comp contDiffOn_fst hx).mul
      (contDiffOn_pi.mp hv w)
  have he (i j) : ContDiffOn ℝ ∞ (fun z => excess D (W a) z i j) (region D a) := by
    refine contDiffOn_pi.mpr fun u => ContDiffOn.add ?_ ?_
    · exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun w _ =>
        ((hw.2.1 i j k u w).comp contDiffOn_fst hx).mul (contDiffOn_pi.mp (ho k) w)
    · exact ContDiffOn.sum fun w _ => ((hw.2.2 i j u w).comp contDiffOn_fst hx).mul
        (contDiffOn_pi.mp hv w)
  have e := (embed D).toContinuousLinearMap.contDiff (n := ∞)
  have hj : ContDiffOn ℝ ∞ (inputJet D (W a)) (region D a) :=
    contDiffOn_fst.prodMk ((e.comp_contDiffOn hv).prodMk
      (contDiffOn_pi.mpr fun i => e.comp_contDiffOn (ho i)))
  refine ContDiffOn.sub ((embed D).leftInverse.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hb.comp hj (fun z hz => ⟨hz.1,mem_univ _⟩))) ?_
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (contDiffOn_pi.mp (contDiffOn_pi.mp (coeff_smooth D a) i) j).smul (he i j)

def matrixEntry (k : Ix M) (i j : Fin r) : Vec D.E →ₗ[ℝ] ℂ where
  toFun v := embed D v k i j
  map_add' u v := by rw [map_add]; rfl
  map_smul' t v := by rw [map_smul]; rfl

lemma partial_embed {a : M} (hx : x ∈ patch D.E a) (k : Ix M)
    (f : M → Gauge.Mat r) (p : Fin D.E.rank → X M → ℝ)
    (hp : ∀ l, DifferentiableAt ℝ (p l) (chart a x))
    (he : ∀ y ∈ patch D.E a, f y = embed D (fun l => p l (chart a y)) k)
    (d : Ix M) :
    partialAt a d f x = embed D
      (fun l => fderiv ℝ (p l) (chart a x) (Pi.single d 1)) k := by
  have h := D.G.closed
  have hn := (domain_open (E := D.E) h a).mem_nhds
    (show chart a x ∈ domain D.E a univ from ⟨x,⟨hx,mem_univ _⟩,rfl⟩)
  ext i j
  let L := (matrixEntry D k i j).toContinuousLinearMap
  let g := fun y l => p l y
  have eq : (fun y => f y i j) ∘ (chart a).symm =ᶠ[𝓝 (chart a x)] L ∘ g := by
    filter_upwards [hn] with y hy
    simp only [Function.comp_apply,he _ (domain_target hy).2,(chart a).right_inv (domain_target hy).1]
    rfl
  have hg : DifferentiableAt ℝ g (chart a x) := differentiableAt_pi.mpr hp
  have hd := (L.hasFDerivAt.comp (chart a x) hg.hasFDerivAt)
  have hf := hd.differentiableAt.congr_of_eventuallyEq eq
  have e := chart_differential hx.1 (fun y => f y i j) hf d
  rw [eq.fderiv_eq, hd.fderiv, show g = fun y l => p l y from rfl, fderiv_pi hp] at e
  exact e

lemma local_smooth_at {a : M} (hx : x ∈ patch D.E a)
    {u : Field D.E} (hu : D.E.SectionOn univ u) (i : Fin D.E.rank) :
    ContDiffAt ℝ ∞ (localField a u i) (chart a x) :=
  (section_smooth_in_chart (a := a) (s := u)
    (fun b j => (hu b j).mono fun _ hy => ⟨mem_univ _,hy.2⟩) i).contDiffAt
    ((domain_open D.G.closed a).mem_nhds ⟨x,⟨hx,mem_univ _⟩,rfl⟩)

lemma diff_coeff {a : M} (hx : x ∈ patch D.E a)
    (A₀ : LocalForms M r) {u : Field D.E} (hu : D.E.SectionOn univ u) (i k : Ix M) :
    partialAt a i (coeff a (connectionOf D A₀ u a - A₀ a) k) x =
      embed D (spatialPartial a u (chart a x) i) k := by
  apply partial_embed D hx k _ (localField a u)
    (fun l => (local_smooth_at D hx hu l).differentiableAt (by simp))
  intro y hy
  have h : connectionOf D A₀ u a - A₀ a = fun z => D.decode a z (u z) := by
    funext z
    change A₀ a z + D.decode a z (u z) - A₀ a z = _
    abel
  rw [h]
  unfold localField
  rw [(chart a).left_inv hy.1]
  exact D.eval a y hy.2 _ k

lemma dd_coeff {a : M} (hx : x ∈ patch D.E a)
    (A₀ : LocalForms M r) {u : Field D.E} (hu : D.E.SectionOn univ u) (i j k : Ix M) :
    partialAt a i (partialAt a j (coeff a (connectionOf D A₀ u a - A₀ a) k)) x =
      embed D (fun l => Flat.d2 (M := M) (localField a u l) (chart a x) i j) k := by
  apply partial_embed D hx k _ (fun l y => spatialPartial a u y j l) _ (fun y hy =>
    diff_coeff D hy A₀ hu j k)
  intro l
  exact ((local_smooth_at D hx hu l).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp) |>.clm_apply (differentiableAt_const _)

def rawSecond (a : M) (u : Field D.E) (x : M) (i j : Ix M) : Vec D.E :=
  fun l => Flat.d2 (M := M) (localField a u l) (chart a x) i j

lemma expand_jet {a : M} {W : Correction D.E} (hw : ChartFormula D.G a W)
    (hx : x ∈ patch D.E a) {u : Field D.E} (hu : D.E.SectionOn univ u) (t : ℝ) :
    let z := jet D.G.conn a t u x
    (∀ i, ordinary D W z i = spatialPartial a u (chart a x) i) ∧
    ∀ i j, D.E.coord a x (second D.G.metric D.G.conn a u x i j) =
      rawSecond D a u x i j + excess D W z i j := by
  intro z
  have h := hw.2 (chart a x) ⟨x,⟨hx,mem_univ _⟩,rfl⟩ u
    (fun l => (local_smooth_at D hx hu l).of_le (by simp))
  have e (w) : localField a u w (chart a x) = D.E.coord a x (u x) w := by
    unfold localField
    rw [(chart a).left_inv hx.1]
  unfold Expansion at h
  dsimp only at h
  rw [(chart a).left_inv hx.1] at h
  simp only [e] at h
  have p (i) : ordinary D W z i = spatialPartial a u (chart a x) i := by
    funext l
    simp only [ordinary,z,jet,h.1,add_sub_cancel_right]
  refine ⟨p,fun i j => ?_⟩
  funext l
  rw [h.2]
  simp only [Pi.add_apply,rawSecond,excess,p,add_assoc]
  rfl

lemma coord_system {a : M} {W : M → Correction D.E} (hw : ChartFormula D.G a (W a))
    (B : M → Lower M r) (hx : x ∈ patch D.E a) {u : Field D.E}
    (hu : D.E.SectionOn univ u) (t : ℝ) :
    let z := jet D.G.conn a t u x
    D.E.coord a x (quasiAt D.G (system D W B) a t u x) =
      (∑ i, ∑ j, (chartGram m a x)⁻¹ i j • rawSecond D a u x i j) +
      (embed D).leftInverse (B a (inputJet D (W a) z)) := by
  intro z
  have h := (expand_jet D hw hx hu t).2
  have g (i j) : metricCoeff D a z i j = (chartGram m a x)⁻¹ i j := by
    simp only [metricCoeff,z,jet,(chart a).left_inv hx.1]
  simp only [quasiAt,system,Parabolic.Systems.principal,map_add,map_sum,map_smul,
    LinearEquiv.apply_symm_apply,RCLike.ofReal_real_eq_id,id_eq,h,smul_add,
    Finset.sum_add_distrib,show jet D.G.conn a t u x = z from rfl,g]
  abel

def LocalLaw (A₀ : LocalForms M r) (B : M → Lower M r) : Prop :=
  ∀ a x, x ∈ V a → ∀ A : Form M r 1, Potential (V a) A →
    ∀ F, Curvature (V a) A F →
      let f := coeff a (A - A₀ a)
      ∀ k, rhs m (A₀ a) A F x (chartFrame a x k) =
        (∑ i, ∑ j, (chartGram m a x)⁻¹ i j • partialAt a i (partialAt a j (f k)) x) +
        B a (chart a x, fun l => f l x, fun i l => partialAt a i (f l) x) k

lemma matches_system {A₀ : LocalForms M r} (h₀ : Connection P A₀)
    (W : M → Correction D.E) (hw : ∀ a, ChartFormula D.G a (W a))
    (B : M → Lower M r) (hb : LocalLaw (V := V) (m := m) A₀ B) :
    Matches D A₀ (system D W B) := by
  intro u hu t a x hx F hf k
  let z := jet D.G.conn a t u x
  let A := connectionOf D A₀ u a
  let f := coeff a (A - A₀ a)
  let R : Components M r := fun i => rhs m (A₀ a) A F x (chartFrame a x i)
  have hp := (D.subset a hx.2).1
  have ha : Potential (P.patch a) A := (connection_of_section D h₀ hu).1 a
  have s : V a ⊆ P.patch a := by
    rw [← D.patch a]
    exact (D.subset a).trans inter_subset_left
  have hv : x ∈ V a := D.patch a ▸ hx.2
  have law := hb a x hv A ⟨restriction ha.1 s,fun y hy => ha.2 y (s hy)⟩ F
    ⟨restriction hf.1 s,fun y hy => hf.2 y (s hy)⟩
  have e : (chart a x, fun l => f l x, fun i l => partialAt a i (f l) x) =
      inputJet D (W a) z := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext l
      change coeff a (connectionOf D A₀ u a - A₀ a) l x = embed D (D.E.coord a x (u x)) l
      have sub : connectionOf D A₀ u a - A₀ a = fun y => D.decode a y (u y) := by
        funext y
        change A₀ a y + D.decode a y (u y) - A₀ a y = _
        abel
      rw [sub]
      exact D.eval a x hx.2 _ l
    · funext i l
      change partialAt a i (f l) x = embed D (ordinary D (W a) z i) l
      rw [(expand_jet D (hw a) hx hu t).1 i]
      exact diff_coeff D hx A₀ hu i l
  let H := ∑ i, ∑ j, (chartGram m a x)⁻¹ i j • rawSecond D a u x i j
  have hr : R = embed D H + B a (inputJet D (W a) z) := by
    funext l
    change rhs m (A₀ a) A F x (chartFrame a x l) =
      embed D H l + B a (inputJet D (W a) z) l
    rw [law l,← e]
    congr 1
    simp only [H,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((chartGram m a x)⁻¹ i j • ·) (dd_coeff D hx A₀ hu i j l)
  have rangeR : R ∈ Set.range (embed D) := by
    let b : Tuple M r := fun i => ⟨R i, rhs_skew (P.opened a) hp (h₀.1 a) ha hf m _⟩
    refine ⟨D.tuple.symm b,?_⟩
    funext i
    exact congrArg (fun p : Tuple M r => (p i).val) (D.tuple.apply_symm_apply b)
  have out : D.E.coord a x (quasiAt D.G (system D W B) a t u x) =
      (embed D).leftInverse R := by
    rw [coord_system D (hw a) B hx hu t,hr,map_add,LinearMap.leftInverse_apply_of_inj (embed_inj D)]
  rw [D.eval a x hx.2,out]
  change embed D ((embed D).leftInverse R) k = R k
  obtain ⟨v,hv⟩ := rangeR
  rw [← hv,LinearMap.leftInverse_apply_of_inj (embed_inj D)]

lemma jet_allowed (W : M → Correction D.E) (B : M → Lower M r)
    {a : M} (hx : x ∈ patch D.E a) (t : ℝ) (u : Field D.E) :
    jet D.G.conn a t u x ∈ (system D W B).allowed a :=
  ⟨⟨x,⟨hx,mem_univ _⟩,rfl⟩,mem_univ _⟩

lemma assemble {A₀ : LocalForms M r} (h₀ : Connection P A₀)
    (B : M → Lower M r)
    (hs : ∀ a, ContDiffOn ℝ ∞ (B a) ((chart a '' V a) ×ˢ univ))
    (hb : LocalLaw (V := V) (m := m) A₀ B) :
    ∃ Q : QuasilinearData D.E, QuasilinearSystem D.G Q ∧ admissible D.G Q 0 0 ∧
      Matches D A₀ Q := by
  have hw (a : M) : ∃ W, ChartFormula D.G a W := by
    obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law D.G a
    exact ⟨_,formula_of_laws (frame_law D.G a) hΓ⟩
  choose W hW using hw
  have matchQ := matches_system D h₀ W hW B hb
  have self (x : M) : x ∈ patch D.E x := ⟨mem_extChartAt_source x,D.E.covers x⟩
  refine ⟨system D W B,⟨?_,?_⟩,fun x => jet_allowed D W B (self x) _ _,matchQ⟩
  · intro a
    refine ⟨(domain_open D.G.closed a).prod isOpen_univ,
      fun z hz => ⟨hz.1,coeff_pos D a z hz⟩,coeff_smooth D a,
      lower_smooth D a W B (hW a).1 ((hs a).mono ?_)⟩
    apply Set.prod_mono _ (Subset.refl _)
    apply Set.image_mono
    rw [← D.patch a]
    exact fun _ h => h.1.2
  · intro a x hx t u U o h hu
    exact ⟨iff_of_true (jet_allowed D W B hx t u) (jet_allowed D W B (self x) t u),
      fun _ => match_descent D h₀ matchQ a hx t o h hu⟩

theorem system_exists : systemExists := by
  intro hp M hM r P m A₀ h₀
  have localData (a : M) := hp hM m (P.patch a) (P.opened a) (A₀ a) (h₀.1 a) a (P.covers a)
  choose V ho hc hs hL using localData
  choose B hB he using hL
  obtain ⟨D⟩ := model_exists hM P m A₀ h₀ V ho hc hs
  have law : LocalLaw (V := V) (m := m) A₀ B := fun a x hx => (he a x hx).2
  obtain ⟨Q,hQ,had,hm⟩ := assemble D h₀ B hB law
  refine ⟨V,D,Q,hQ,had,?_⟩
  intro u hu t _ a
  have hf := canonical_curvature (P.opened a) ((connection_of_section D h₀ hu).1 a).1
  exact ⟨_,hf,fun _ hx => match_original D h₀ hm hu t a hx hf⟩

end IndexGeometry.GEO12.GaugeHeat

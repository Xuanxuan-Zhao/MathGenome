import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompatibleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Realization
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
namespace IndexGeometry.GEO12.C05_02
open Spin Geometry Support.CompatibleDirac TensorCalculus SymbolRules
open Set Filter MeasureTheory ExpandedFA.Fredholm Realization
open scoped _root_.Manifold ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  (C : CliffordModule g E) {a x : M} {U : Set M}

lemma diffPart (h : Closed M) (ha : x ∈ chartDomain a) {f : M → ℂ}
    (hf : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f x) (v : Tangent M x) :
    Spin.diff f x v = ∑ k, (coframe a k x v : ℂ) * SymbolRules.part a k f x := by
  let e := extChartAt M.model a
  have he : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds' ha] with y hy
    exact congrArg f (e.left_inv hy).symm
  have hd := (inChart h ha hf).differentiableAt (by simp)
  unfold Spin.diff
  rw [he.mfderiv_eq]
  change mfderiv M.model 𝓘(ℝ, ℂ) ((f ∘ (extChartAt M.model a).symm) ∘ (extChartAt M.model a)) x v = _
  erw [mfderiv_comp_apply x hd.mdifferentiableAt
    ((chartSmooth ha).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  have eq := (Pi.basisFun ℝ (Fin M.dim)).sum_repr (components a x v)
  simp only [Pi.basisFun_repr, Pi.basisFun_apply] at eq
  change fderiv ℝ (f ∘ e.symm) (e x) (components a x v) = _
  conv_lhs => rw [← eq, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,Complex.real_smul]; rfl

lemma addD (ho : IsOpen U) (hx : x ∈ U) {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    dirac C (s+t) x = dirac C s x + dirac C t x := by
  have he (v) : covD C.D (s+t) x v = covD C.D s x v + covD C.D t x v :=
    LinearMap.congr_fun (C.D.add U ho s t hs ht x hx) v
  simp only [dirac, Spin.contraction, he, map_add, smul_add, Finset.sum_add_distrib]

lemma prodD (ho : IsOpen U) (hx : x ∈ U) {s : Sec E} (hs : E.SectionOn U s)
    {f : M → ℂ} (hf : ScalarOn M U f) :
    dirac C (fun y => f y • s y) x = f x • dirac C s x +
      ∑ i, ∑ j, ((Geometry.gram g x (basis x))⁻¹ i j : ℂ) •
        Spin.diff f x (basis x j) • C.c x (basis x i) (s x) := by
  have he (v) : covD C.D (fun y => f y • s y) x v = Spin.diff f x v • s x + f x • covD C.D s x v :=
    C.D.leibniz U ho f s hf hs x hx v
  simp only [dirac, Spin.contraction, he, map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

def action : Psi.Action E E where
  toFun s := ⟨dirac C s.val, diracSmooth C isOpen_univ s.property⟩
  map_add' s t := Subtype.ext (funext fun x => addD C isOpen_univ (mem_univ x) s.property t.property)
  map_smul' c s := by
    apply Subtype.ext
    funext x
    have hz (v) : Spin.diff (fun _ : M => c) x v = 0 := by simp [Spin.diff]; rfl
    simpa only [hz, zero_smul, smul_zero, Finset.sum_const_zero, add_zero] using! prodD C isOpen_univ (mem_univ x) s.property
      (f := fun _ => c) contMDiffOn_const

def unitSec (E : SmoothBundle M ℂ) (a : M) (j : Fin E.rank) : Sec E :=
  fun y => (E.coord a y).symm (Pi.single j 1)

lemma unitSm (E : SmoothBundle M ℂ) (a : M) (j : Fin E.rank) :
    E.SectionOn (E.patch a) (unitSec E a j) := by
  intro b i
  exact (E.transition b a _ i).mono fun _ h => h.symm

lemma decomp (E : SmoothBundle M ℂ) (a x : M) (v : E.fiber x) :
    ∑ j, E.coord a x v j • unitSec E a j x = v := by
  apply (E.coord a x).injective
  simp only [map_sum, map_smul, unitSec, LinearEquiv.apply_symm_apply]
  simpa using (Pi.basisFun ℂ (Fin E.rank)).sum_repr (E.coord a x v)

/-- The first-order terms in the product rule, expressed in the preferred chart. -/
lemma prodChart (ho : IsOpen U) (hx : x ∈ U) (ha : x ∈ chartDomain a)
    {s : Sec E} (hs : E.SectionOn U s) {f : M → ℂ} (hf : ScalarOn M U f) :
    dirac C (fun y => f y • s y) x = f x • dirac C s x +
      ∑ k, SymbolRules.part a k f x • C.c x (raised g (coframe a k) x) (s x) := by
  rw [prodD C ho hx hs hf]
  congr 1
  simp only [diffPart C.closed ha (hf.contMDiffAt (ho.mem_nhds hx)), raised, sharp,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_smul, Finset.smul_sum, ← Complex.coe_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm (f := fun k i => ∑ j, SymbolRules.part a k f x •
      ((↑((Geometry.gram g x (basis x))⁻¹ i j) * ↑(coframe a k x (basis x j)) : ℂ) •
        C.c x (basis x i) (s x)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    simp only [smul_smul]; congr 1; ring

lemma sumD (ho : IsOpen U) (hx : x ∈ U) {ι : Type} (F : ι → Sec E)
    (hF : ∀ i, E.SectionOn U (F i)) (t : Finset ι) :
    E.SectionOn U (∑ i ∈ t, F i) ∧
    dirac C (∑ i ∈ t, F i) x = ∑ i ∈ t, dirac C (F i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨restrictSec (E.sections.zero_mem : E.SectionOn univ 0) (subset_univ _), ?_⟩
    exact congrArg (fun s : E.sections => s.val x) (map_zero (action C))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, addD C ho hx (hF i) ih.1, ih.2]
    refine ⟨?_,rfl⟩
    intro b l
    simp only [Pi.add_apply,map_add]
    exact (hF i b l).add (ih.1 b l)

/-- The constant term differentiates the frame. The linear term acts by the raised coframe. -/
def coeff (a x : M) : (k : ℕ) → (Fin k → Fin M.dim) → Matrix (Fin E.rank) (Fin E.rank) ℂ
  | 0, _ => fun i j => E.coord a x (dirac C (unitSec E a j) x) i
  | _+1, w => fun i j => E.coord a x
      (C.c x (raised g (coframe a (w 0)) x) (unitSec E a j x)) i

include C in
lemma jetOne (ha : x ∈ chartDomain a ∩ E.patch a) (s : E.sections)
    (w : Fin 1 → Fin M.dim) (j : Fin E.rank) :
    jetEntry E a x s w j = SymbolRules.part a (w 0) (fun y => E.coord a y (s.val y) j) x := by
  rw [jetSucc C.closed ha]
  unfold SymbolRules.part
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(symmTendsto C.closed ha.1).eventually (extChartAt_source_mem_nhds' ha.1)]
    with y hy using jetZero hy s _ j

def op : DifferentialOperator E E 1 where
  act := action C
  coeff := coeff C
  smooth a k _ w i j := by
    cases k with
    | zero =>
      exact (diracSmooth C (E.opened a) (unitSm E a j) a i).mono fun _ h => ⟨h.1.2,h.2⟩
    | succ k =>
      let V := chartDomain a ∩ E.patch a
      have ho : IsOpen V := (isOpen_extChartAt_source a).inter (E.opened a)
      exact C.smooth V ho _ _
        ((raised_smooth g (isOpen_extChartAt_source a) (coframe_smooth (w 0))).mono inter_subset_left)
        (restrictSec (unitSm E a j) inter_subset_right) a i
  formula a x hx s i := by
    let f (j : Fin E.rank) (y : M) := E.coord a y (s.val y) j
    let F (j : Fin E.rank) : Sec E := fun y => f j y • unitSec E a j y
    have hf (j) : ScalarOn M (E.patch a) (f j) :=
      (s.property a j).mono fun _ h => ⟨mem_univ _,h⟩
    have hs (j) : E.SectionOn (E.patch a) (F j) := by
      intro b k
      simp only [F,map_smul,Pi.smul_apply,smul_eq_mul]
      let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
        (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
      exact ((hf j).mono inter_subset_left).mul (unitSm E a j b k)
    have he : ∑ j, F j = s.val := by
      funext y
      rw [Finset.sum_apply]
      exact decomp E a y _
    have h := (sumD C (E.opened a) hx.2 F hs Finset.univ).2
    rw [he] at h
    have hd (j) := prodChart C (E.opened a) hx.2 hx.1.1 (unitSm E a j) (hf j)
    change E.coord a x (dirac C s.val x) i = _
    rw [h, Finset.sum_range_succ, Finset.sum_range_one]
    conv_rhs => lhs; rw [Fintype.sum_unique]
    rw [← (Equiv.funUnique (Fin 1) (Fin M.dim)).symm.sum_comp]
    unfold F
    simp only [hd, map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, coeff, jetZero hx.1.1, jetOne C hx.1]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma sharpChart (h : Closed M) (x : M) (ξ : Cotangent M x) :
    sharp g x ξ = ∑ k, ξ (chartBasis x x k) • raised g (coframe x k) x := by
  have ha : x ∈ chartDomain x := mem_extChartAt_source _
  have hb (i) : chartBasis x x i = coordField x i x := by
    rw [basisDerivative h ha, coordField, Transport.Native.extend_self]
    let e := extChartAt M.model x
    have he : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [chartTarget h ha] with y hy using e.right_inv hy
    rw [he.fderiv_eq, fderiv_id]
    simp [basis]
    rfl
  apply Transport.Native.metric_ext g x
  intro l
  simp only [map_sum, map_smul, smul_eq_mul, raised, metricDual M g x, hb]
  conv_lhs => rw [← coframe_span ha (basis x l), map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

lemma symbol (x : M) (ξ : Cotangent M x) :
    (op C).symbol x ξ = Complex.I • C.c x (sharp g x ξ) := by
  ext v
  apply (E.coord x x).injective
  funext i
  simp only [DifferentialOperator.symbol, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    DifferentialOperator.symbolMatrix, op, coeff, Fintype.prod_unique,
    RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_add_im, Finset.sum_mul]
  rw [Finset.sum_comm, ← (Equiv.funUnique (Fin 1) (Fin M.dim)).symm.sum_comp,
    sharpChart C.closed x ξ]

  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← Complex.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he := congrArg (fun u => E.coord x x (C.c x (raised g (coframe x k) x) u) i)
    (decomp E x x v)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [← he, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Equiv.funUnique, Equiv.piUnique]
  ring

lemma squareSym (x : M) (ξ : Cotangent M x) (v : E.fiber x) :
    (op C).symbol x ξ ((op C).symbol x ξ v) = (ξ (sharp g x ξ) : ℂ) • v := by
  let w := sharp g x ξ
  have hc : C.c x w (C.c x w v) + C.c x w (C.c x w v) =
      ((-2 : ℂ) * (ξ w : ℂ)) • v := by
    rw [← metricDual M g x ξ w]
    exact LinearMap.congr_fun (C.clifford x w w) v
  rw [symbol]
  simp only [LinearMap.smul_apply,map_smul,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  change -C.c x w (C.c x w v) = (ξ w : ℂ) • v
  rw [← two_smul ℂ, neg_mul, neg_smul, mul_smul] at hc
  apply neg_eq_iff_eq_neg.mpr
  apply smul_right_injective (E.fiber x) (by norm_num : (2:ℂ) ≠ 0)
  simp only [smul_neg]; exact hc

lemma invSym (x : M) (ξ : Cotangent M x) (hξ : ξ ≠ 0) (v : E.fiber x) :
    (ξ (sharp g x ξ) : ℂ)⁻¹ • (op C).symbol x ξ ((op C).symbol x ξ v) = v := by
  have hn : sharp g x ξ ≠ 0 := by
    intro h
    apply hξ
    ext u
    rw [← metricDual M g x ξ u,h,map_zero,LinearMap.zero_apply]
  have hp := g.positive x _ hn
  rw [metricDual] at hp
  rw [squareSym, inv_smul_smul₀ (by exact_mod_cast hp.ne')]

lemma elliptic : (op C).Elliptic := by
  intro x ξ hξ
  let S := (op C).symbol x ξ
  let B := fun v => (ξ (sharp g x ξ) : ℂ)⁻¹ • S v
  have hi : Function.LeftInverse B S := invSym C x ξ hξ
  have hr : Function.RightInverse B S := fun v => by
    unfold B
    rw [map_smul]
    exact invSym C x ξ hξ v
  have h := (E.coord x x).bijective.comp
    ((show Function.Bijective S from ⟨hi.injective,hr.surjective⟩).comp (E.coord x x).symm.bijective)
  simpa [Function.comp_def,S,DifferentialOperator.symbol] using! h

lemma chiralSymbol (G : Grading C) (x : M) (ξ : Cotangent M x) (z : ℂ)
    (v : E.fiber x) (hv : G.gamma x v = z • v) :
    G.gamma x ((op C).symbol x ξ v) = (-z) • (op C).symbol x ξ v := by
  have he (w) : G.gamma x (C.c x w v) = -C.c x w (G.gamma x v) :=
    LinearMap.congr_fun (G.odd x w) v
  rw [symbol]
  simp only [LinearMap.smul_apply,map_smul,he,hv,neg_smul,smul_neg]
  rw [smul_comm]

variable {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma pairInt (hv : Volume g ν) (s t : E.sections) :
    Integrable (fun x => C.h.h x (s.val x) (t.val x)) ν.μ := by
  let : CompactSpace M := C.closed.1
  let : IsFiniteMeasure ν.μ := hv.1
  have hc := (C.h.smooth univ isOpen_univ _ _ s.property t.property).continuousOn
  exact (continuousOn_univ.mp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma symmetric (hv : Volume g ν) (s t : E.sections) :
    Sobolev.l2Pair ν C.h univ ((op C).act s).val t.val =
      Sobolev.l2Pair ν C.h univ s.val ((op C).act t).val := by
  unfold Sobolev.l2Pair
  rw [Measure.restrict_univ, ← sub_eq_zero, ← integral_sub (pairInt C ν hv _ _) (pairInt C ν hv _ _)]
  have hz (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, C.h.h x (((op C).act s).val x) (t.val x) -
        C.h.h x (s.val x) (((op C).act t).val x) ∂ν.μ) = 0 := by
    obtain ⟨G,hG,F,hF,h0⟩ := (symmetry C s t L).2
    have hint : Integrable (fun x => C.h.h x (((op C).act s).val x) (t.val x) -
        C.h.h x (s.val x) (((op C).act t).val x)) ν.μ :=
      (pairInt C ν hv ((op C).act s) t).sub (pairInt C ν hv s ((op C).act t))
    rw [← L.integral_comp_comm hint]
    rw [← hv.2 G hG F] at h0
    exact (integral_congr_ae (Eventually.of_forall fun x => (hF x).symm)).trans h0
  exact Complex.ext (hz Complex.reCLM) (hz Complex.imCLM)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {C} (G : Grading C)

def gamma : Module.End ℂ E.sections where
  toFun s := ⟨fun y => G.gamma y (s.val y), G.smooth _ isOpen_univ _ s.property⟩
  map_add' _ _ := Subtype.ext (funext fun y => map_add (G.gamma y) _ _)
  map_smul' c _ := Subtype.ext (funext fun y => map_smul (G.gamma y) c _)

lemma gamma_sq (s : E.sections) : gamma G (gamma G s) = s :=
  Subtype.ext (funext fun y => LinearMap.congr_fun (G.square y) _)

lemma anti (s : E.sections) : (op C).act (gamma G s) = -gamma G ((op C).act s) :=
  Subtype.ext (funext fun x => odd C G s x)

lemma extendGamma (j : E.sections →ₗ[ℂ] H) (dj : DenseRange j)
    (hj : ∀ f v, inner ℂ (j v) (j f) = Sobolev.l2Pair ν C.h univ f.val v.val) :
    ∃ R : H →L[ℂ] H, (∀ f, R (j f) = j (gamma G f)) ∧
      ∀ u v, inner ℂ (R u) v = inner ℂ u (R v) := by
  have hs (f v) : inner ℂ (j (gamma G f)) (j v) = inner ℂ (j f) (j (gamma G v)) := by
    rw [hj,hj]
    exact integral_congr_ae (Eventually.of_forall fun x => (G.symmetric x _ _).symm)
  let A := j.comp (gamma G)
  have hn (f) : ‖A f‖ = ‖j f‖ := by
    have h := hs f (gamma G f)
    rw [gamma_sq] at h
    exact norm_eq_sqrt_re_inner (𝕜 := ℂ) (A f) |>.trans
      (by rw [show inner ℂ (A f) (A f) = _ from h, ← norm_eq_sqrt_re_inner])
  let R := A.extendOfNorm j
  have he (f) : R (j f) = j (gamma G f) :=
    LinearMap.extendOfNorm_eq (f := A) dj ⟨1,fun x => by rw [hn,one_mul]⟩ f
  refine ⟨R,he,fun u v => ?_⟩
  refine dj.induction_on₂ (p := fun u v => inner ℂ (R u) v = inner ℂ u (R v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u v
  intro f t
  rw [he,he,hs]

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (I L : X →L[ℂ] H) (R : H →L[ℂ] H)

omit [CompleteSpace H] in
lemma memPart (z : ℂ) (u : H) : u ∈ part R z ↔ R u = z • u := by
  simp [part,sub_eq_zero]

omit [CompleteSpace H] [CompleteSpace X] in
lemma memDomain (z : ℂ) (u : X) : u ∈ domain I R z ↔ R (I u) = z • I u :=
  memPart R z (I u)

/-- Restrict the full graph to the two eigenspaces. Projecting the graph gives closed
range for the positive block, and testing against that projection identifies its
range orthogonal with the negative kernel via the domain inclusion. -/
lemma blockIndex (hin : Function.Injective I) (hf : IsFredholm L)
    (hs : ∀ u v, inner ℂ (R u) v = inner ℂ u (R v))
    (hsq : ∀ u, R (R u) = u)
    (stable : ∀ x, ∃ y, I y = R (I x) ∧ L y = -R (L x))
    (null : ∀ u, (∀ x, inner ℂ u (L x) = 0) ↔ ∃ x, I x = u ∧ L x = 0) :
    ∃ (P : domain I R 1 →L[ℂ] part R (-1)) (N : domain I R (-1) →L[ℂ] part R 1),
      (∀ x, (P x).val = L x.val) ∧ (∀ x, (N x).val = L x.val) ∧
      FiniteDimensional ℂ N.ker ∧ ∃ h : IsFredholm P,
        fredholmIndex P h = (Module.finrank ℂ P.ker : ℤ) - Module.finrank ℂ N.ker := by
  have flip (z : ℂ) (x : domain I R z) : R (L x.val) = (-z) • L x.val := by
    obtain ⟨y,hi,hl⟩ := stable x.val
    have e : y = z • x.val := hin (by rw [hi,(memDomain I R z _).mp x.property,map_smul])
    rw [e,map_smul] at hl
    rw [neg_smul,hl,neg_neg]
  let P := (L.comp (domain I R 1).subtypeL).codRestrict (part R (-1))
    (fun x => (memPart R _ _).mpr (flip 1 x))
  let N := (L.comp (domain I R (-1)).subtypeL).codRestrict (part R 1)
    (fun x => (memPart R _ _).mpr (by simpa only [neg_neg] using! flip (-1) x))
  have proj (x : X) : ∃ y, (P y).val = (2:ℂ)⁻¹ • (L x - R (L x)) := by
    obtain ⟨t,hi,hl⟩ := stable x
    let y := (2:ℂ)⁻¹ • (x+t)
    have hy : y ∈ domain I R 1 := (memDomain I R _ _).mpr (by
      simp only [y,map_smul,map_add,hi,hsq,one_smul,add_comm])
    refine ⟨⟨y,hy⟩,?_⟩
    change L y = _
    simp only [y,map_smul,map_add,hl,sub_eq_add_neg]
  have closed : IsClosed (P.range : Set (part R (-1))) := by
    have he : (P.range : Set (part R (-1))) = Subtype.val ⁻¹' (L.range : Set H) := by
      ext u
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,rfl⟩
      · rintro ⟨x,hx⟩
        obtain ⟨y,hy⟩ := proj x
        refine ⟨y,Subtype.ext ?_⟩
        change L x = u.val at hx
        change (P y).val = u.val
        rw [hy,hx,(memPart R _ _).mp u.property,neg_smul,one_smul,sub_neg_eq_add,
          ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    rw [he]
    exact hf.1.preimage continuous_subtype_val
  have fin {A B : Submodule ℂ H} (Q : A.comap I.toLinearMap →L[ℂ] B)
      (hq : ∀ x, (Q x).val = L x.val) : FiniteDimensional ℂ Q.ker := by
    let a := (A.comap I.toLinearMap).subtype.comp Q.ker.subtype
    let b := a.codRestrict L.ker fun x => by
      change L x.val.val = 0
      rw [← hq, show Q x.val = 0 from x.property]
      rfl
    let : FiniteDimensional ℂ L.ker := hf.2.1
    exact FiniteDimensional.of_injective b fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : L.ker => z.val) h))
  refine ⟨P,N,fun _ => rfl,fun _ => rfl,fin N (fun _ => rfl),?_⟩
  let : IsClosed (part R (-1) : Set H) := ContinuousLinearMap.isClosed_ker _
  let : CompleteSpace (part R (-1)) := IsClosed.completeSpace_coe
  let : IsClosed (P.range : Set (part R (-1))) := closed
  let : CompleteSpace P.range := IsClosed.completeSpace_coe
  have ortho (u : part R (-1)) :
      u ∈ P.rangeᗮ ↔ ∀ x, inner ℂ u.val (L x) = 0 := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h x
      obtain ⟨y,hy⟩ := proj x
      have he : inner ℂ u.val (P y).val = 0 := h _ ⟨y,rfl⟩
      rw [hy,inner_smul_right,inner_sub_right, ← hs,(memPart R _ _).mp u.property,
        neg_smul,one_smul,inner_neg_left,sub_neg_eq_add,← two_mul,
        inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] at he
      exact he
    · rintro h _ ⟨y,rfl⟩
      exact h y.val
  let a := I.toLinearMap.comp ((domain I R (-1)).subtype.comp N.ker.subtype)
  let b := a.codRestrict (part R (-1)) fun x => x.val.property
  let c := b.codRestrict P.rangeᗮ fun x => (ortho _).mpr ((null _).mpr
    ⟨x.val.val,rfl,congrArg Subtype.val (show N x.val = 0 from x.property)⟩)
  have bij : Function.Bijective c := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (hin (congrArg (fun z : P.rangeᗮ => z.val.val) h)))
    · intro u
      obtain ⟨x,hx,hL⟩ := (null _).mp ((ortho _).mp u.property)
      have hx' : x ∈ domain I R (-1) := by
        change I x ∈ part R (-1)
        rw [hx]
        exact u.val.property
      exact ⟨⟨⟨x,hx'⟩,show N ⟨x,hx'⟩ = 0 from Subtype.ext hL⟩,Subtype.ext (Subtype.ext hx)⟩
  let e := P.range.quotientEquivOrthogonal.toLinearEquiv.trans (LinearEquiv.ofBijective c bij).symm
  let : FiniteDimensional ℂ N.ker := fin N (fun _ => rfl)
  exact ⟨⟨closed,fin P (fun _ => rfl),FiniteDimensional.of_injective e.toLinearMap e.injective⟩,
    congrArg (fun n : ℕ => (Module.finrank ℂ P.ker : ℤ) - n) e.finrank_eq⟩
end

lemma fullMap {A : Sobolev.Partition E univ} {t : ℝ} (ht : t = 0+1)
    (X : Sobolev.Scale.Model d A t) (Y : Sobolev.Scale.Model d A 0)
    (hp : Psi.Elliptic 1 (op C).act) :
    ∃ L, Psi.ExtendsAction ν X Y (op C).act L ∧ IsFredholm L ∧
      ∀ x : X.V, L x = 0 → ∃ f : E.sections, Sobolev.Scale.Regular ν f.val (X.e.symm x).val := by
  subst t
  exact C01_04.fredholmMap C.closed hp ν X Y

lemma psiEll (C : CliffordModule g E) : Psi.Elliptic 1 (op C).act := by
  refine ⟨(op C).symbol,by simpa using LocalCalculus.differential C.closed (op C),?_⟩
  intro x ξ hξ
  exact (E.coord x x).symm.bijective.comp ((elliptic C x ξ hξ).comp (E.coord x x).bijective)

theorem diracIndex : result := by
  intro M g E C
  refine ⟨op C,fun _ => rfl,symbol C,elliptic C,
    fun G x ξ hξ z v hv => ⟨chiralSymbol C G x ξ z v hv,invSym C x ξ hξ v⟩,?_⟩
  intro d ν hv A X Y H _ _ _ e j hj
  obtain ⟨I,L,T,hin,_,hi,hl,ht,hg,hw,hcl,hsa,_,_⟩ :=
    realization C.closed zero_lt_one (psiEll C) ν C.h (symmetric C ν hv) X Y e j hj
  refine ⟨I,L,T,hin,hi,hl,ht,hg,hw,hcl,hsa,?_⟩
  intro G
  have dj : DenseRange j := by
    have he := e.surjective.denseRange.comp hj.1.2.1 e.continuous
    change DenseRange (fun x => e (e.symm (j x))) at he
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using he
  have inj : Function.Injective j := fun _ _ h => hj.1.1 (congrArg e.symm h)
  obtain ⟨R,hr,hs⟩ := extendGamma ν G j dj hj.2
  have sq (u) : R (R u) = u := by
    refine dj.induction_on (p := fun u => R (R u) = u) u
      (isClosed_eq (by fun_prop) continuous_id) ?_
    intro f
    rw [hr,hr,gamma_sq]
  obtain ⟨K,hK,hf,hsm⟩ := fullMap ν (zero_add 1).symm X Y (psiEll C)
  have he := EllipticRegularity.uniqueExtension C.closed hK hl
  subst K
  have fl : IsFredholm L := by
    obtain ⟨h,_⟩ := IndexGeometry.AN10.Fredholm.transportIndex _ hf
      (ContinuousLinearEquiv.refl ℂ X.V) e
    convert h using 1
    ext x
    exact (e.apply_symm_apply _).symm
  have smooth (x) (h : L x = 0) : ∃ f, j f = I x := by
    obtain ⟨f,hf'⟩ := hsm x (by simp [h])
    exact ⟨f,e.symm.injective ((hj.1.2.2 _ _).mp (by rw [hi]; exact hf'))⟩

  have weak (x f) : inner ℂ (L x) (j f) = inner ℂ (I x) (j ((op C).act f)) :=
    (hw _ _).mp ((hg _ _).mpr ⟨x,rfl,rfl⟩) f
  have stable (x) : ∃ y, I y = R (I x) ∧ L y = -R (L x) := by
    apply (hg _ _).mp
    apply (hw _ _).mpr
    intro f
    rw [inner_neg_left,hs,hs,hr,hr,weak,anti,map_neg,inner_neg_right,neg_neg]
  have null (u) : (∀ x, inner ℂ u (L x) = 0) ↔ ∃ x, I x = u ∧ L x = 0 := by
    rw [← hg,hw]
    obtain ⟨i,di,hi'⟩ := Quantize.smoothMap C.closed ν X
    have el (f) : L (i f) = j ((op C).act f) :=
      e.symm.injective ((hj.1.2.2 _ _).mp (hl f _ ((hi' f _).mpr rfl))).symm
    constructor
    · intro h f
      rw [inner_zero_left,← el,h]
    · intro h x
      refine di.induction_on (p := fun x => inner ℂ u (L x) = 0) x
        (isClosed_eq (by fun_prop) continuous_const) ?_
      intro f
      rw [el,← h,inner_zero_left]
  obtain ⟨P,N,hP,hN,fn,idx⟩ := blockIndex I L R hin fl hs sq stable null
  refine ⟨R,hr,P,N,hP,hN,?_,?_,fn,idx⟩
  · intro x
    have h : L x.val.val = 0 := by
      rw [← hP,show P x.val = 0 from x.property]
      rfl
    obtain ⟨f,hf'⟩ := smooth _ h
    have eq : gamma G f = f := inj (by
      rw [← hr,hf',(memDomain I R _ _).mp x.val.property,one_smul])
    exact ⟨f,⟨f.property,fun y => congrFun (congrArg Subtype.val eq) y⟩,hf'⟩
  · intro x
    have h : L x.val.val = 0 := by
      rw [← hN,show N x.val = 0 from x.property]
      rfl
    obtain ⟨f,hf'⟩ := smooth _ h
    have eq : gamma G f = -f := inj (by
      rw [← hr,map_neg,hf',(memDomain I R _ _).mp x.val.property,neg_smul,one_smul])
    exact ⟨f,⟨f.property,fun y => congrFun (congrArg Subtype.val eq) y⟩,hf'⟩

end IndexGeometry.GEO12.C05_02


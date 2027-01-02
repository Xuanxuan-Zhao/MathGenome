import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyHorizontal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
namespace IndexGeometry.GEO12.EnergyHorizontal
open CompactProduct LiftBundleGeometry LiftAveraging Set Sobolev MeasureTheory EnergyMetric.Spec
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

section
variable {M : Manifold} {E : SmoothBundle M ℂ} (h : E.Metric)
lemma zeroL (x : M) (v : E.fiber x) : h.h x 0 v = 0 := by
  simpa using h.linear x 0 v v
lemma zeroR (x : M) (v : E.fiber x) : h.h x v 0 = 0 := by
  rw [h.hermitian,zeroL,star_zero]
lemma realMove (x : M) (r : ℝ) (v w : E.fiber x) :
    h.h x ((r : ℂ) • v) w = h.h x v ((r : ℂ) • w) := by
  rw [h.linear,h.hermitian x ((r : ℂ) • w) v,h.linear,star_mul,← h.hermitian,
    Complex.star_def,Complex.conj_ofReal,mul_comm]
lemma sumL {ι : Type} [Fintype ι] (x : M) (v : ι → E.fiber x) (w : E.fiber x) :
    h.h x (∑ i, v i) w = ∑ i, h.h x (v i) w :=
  map_sum (AddMonoidHom.mk' (fun a => h.h x a w) (fun a b => h.add x a b w)) v _
lemma sumR {ι : Type} [Fintype ι] (x : M) (v : E.fiber x) (w : ι → E.fiber x) :
    h.h x v (∑ i, w i) = ∑ i, h.h x v (w i) := by
  rw [h.hermitian,sumL,star_sum]
  exact Finset.sum_congr rfl fun i _ => (h.hermitian x _ _).symm

def point (s t : E.sections) (x : M) := h.h x (s.val x) (t.val x)
lemma pointCont (s t : E.sections) : Continuous (point h s t) :=
  continuousOn_univ.mp (h.smooth univ isOpen_univ _ _ s.property t.property).continuousOn
lemma pointInt (hm : Closed M) {δ : PositiveDensity M} (μ : DensityMeasure δ)
    (s t : E.sections) : Integrable (point h s t) μ.μ := by
  let := hm.1
  let := finite_density hm μ
  exact (pointCont h s t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end

lemma columnPair {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
    {r : BaseAction K F} {Z : Associated P r M}
    {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
    {C : Coeff Z E L} {g : E.Metric} {l : V.Metric} {h : C.total.Metric}
    (ht : TensorMetric C g l h) (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (s t : C.total.sections) :
    point h s t (Z.enter i (x,y)) =
      ∑ j, ∑ k, g.h x (C.col i x hx y y (s.val _) j) (C.col i x hx y y (t.val _) k) *
        l.h y (basisVector V y j) (basisVector V y k) := by
  let B := columns C i x hx y y
  let q := fun (w : C.total.fiber (Z.enter i (x,y))) (j : Fin V.rank) =>
    B.symm (fun a => (Pi.single j 1 : Fin V.rank → ℂ) a • B w j)
  have pureQ (w j) : Pure C i x hx y (q w j) (C.col i x hx y y w j) (basisVector V y j) := by
    rw [← columns_apply]
    apply pure_of_columns C i x hx y _ _ _ y
    intro a
    change B (q w j) a = _ • B w j
    simp [q,basisVector]
  unfold point
  conv_lhs => rw [expand_fiber B (s.val _),expand_fiber B (t.val _)]
  rw [sumL]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sumR]
  exact Finset.sum_congr rfl fun k _ =>
    ht i x hx y _ _ _ _ _ _ (pureQ (s.val _) j) (pureQ (t.val _) k)

variable (d : BundleData) {δ : PositiveDensity d.M} (μ : DensityMeasure δ)
  {α : PositiveDensity d.X} (ν : DensityMeasure α)
  {β : PositiveDensity d.F} (ρ : DensityMeasure β)

lemma slice {E : SmoothBundle d.M ℂ} (h : E.Metric) (s t : E.sections) (i : Fin d.P.n)
    (prod : μ.μ.restrict (d.Z.region i) =
      Measure.map (d.Z.enter i) ((ν.μ.restrict (d.P.U i)).prod ρ.μ))
    (hs : ∀ m ∉ d.Z.region i, point h s t m = 0) :
    l2Pair μ h univ s.val t.val =
      ∫ y, ∫ x in d.P.U i, point h s t (d.Z.enter i (x,y)) ∂ν.μ ∂ρ.μ := by
  let := finite_density d.hX ν
  let := finite_density d.hF ρ
  have he : AEMeasurable (d.Z.enter i) ((ν.μ.restrict (d.P.U i)).prod ρ.μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (Results.enter_smooth d.Z i).continuousOn.aemeasurable
      ((d.P.opened i).measurableSet.prod MeasurableSet.univ)
  have hi := (pointInt h (Results.closed d.Z d.hX d.hF) μ s t).restrict (s := d.Z.region i)
  rw [prod] at hi
  unfold l2Pair
  rw [Measure.restrict_univ]
  change (∫ m, point h s t m ∂μ.μ) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,prod,
    integral_map he hi.aestronglyMeasurable]
  exact integral_prod_symm _ ((integrable_map_measure hi.aestronglyMeasurable he).mp hi)

lemma sumIntegral {E : SmoothBundle d.X ℂ} (g : E.Metric)
    (i : Fin d.P.n) (f : d.X → ℂ) (s t : Fin d.V.rank → E.sections)
    (w : Fin d.V.rank → Fin d.V.rank → ℂ)
    (he : ∀ x ∈ d.P.U i, f x = ∑ j, ∑ k, point g (s j) (t k) x * w j k)
    (hz : ∀ j k x, x ∉ d.P.U i → point g (s j) (t k) x = 0) :
    (∫ x in d.P.U i, f x ∂ν.μ) =
      ∑ j, ∑ k, l2Pair ν g univ (s j).val (t k).val * w j k := by
  have hi (j k) : Integrable (fun x => point g (s j) (t k) x * w j k) ν.μ :=
    (pointInt g d.hX ν _ _).mul_const _
  rw [setIntegral_congr_fun (d.P.opened i).measurableSet he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro x hx
    simp only [fun j k => hz j k x hx,zero_mul,Finset.sum_const_zero])]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const,l2Pair,Measure.restrict_univ]
  rfl

lemma adjoint (a : AdjointData d.A d.α) (l : d.V.Metric)
    {u : d.D.total.Metric} {h : d.H.total.Metric}
    (hu : TensorMetric d.D a.h l u) (hh : TensorMetric d.H a.k l h)
    (i : Fin d.P.n)
    (prod : μ.μ.restrict (d.Z.region i) =
      Measure.map (d.Z.enter i) ((a.μ.μ.restrict (d.P.U i)).prod ρ.μ))
    (x : d.D.total.sections) (y s : d.H.total.sections) (t : d.D.total.sections)
    (hs : HorizontalFormula d d.A x s i)
    (ht : (∀ m ∉ d.Z.region i, t.val m = 0) ∧
      ∀ z b k, ∃ v : d.E'.sections,
      (∀ q ∉ d.P.U i, v.val q = 0) ∧
      ∀ q (hq : q ∈ d.P.U i),
        v.val q = (d.P.φ i q : ℂ) • d.H.col i q hq z b (y.val _) k ∧
        d.D.col i q hq z b (t.val _) k = (d.P.φ i q : ℂ) • (a.op v).val q) :
    l2Pair μ h univ s.val y.val = l2Pair μ u univ x.val t.val := by
  rw [slice d μ a.μ ρ h s y i prod (by
        intro m hm
        rw [point,hs.1 m hm,zeroL]),
      slice d μ a.μ ρ u x t i prod (by
        intro m hm
        rw [point,ht.1 m hm,zeroR])]
  apply integral_congr_ae
  filter_upwards with z
  choose r hr er using hs.2 z z
  choose v hv ev using ht.2 z z
  let w := fun j k => l.h z (basisVector d.V z j) (basisVector d.V z k)
  refine (sumIntegral d a.μ a.k i (fun q => point h s y (d.Z.enter i (q,z)))
    (fun j => d.A (r j)) v w ?_ ?_).trans ?_
  · intro q hq
    rw [columnPair hh i q hq z]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(er j q hq).2,realMove,point,(ev k q hq).1]
  · intro j k q hq
    rw [point,hv k q hq,zeroR]
  refine Eq.trans ?_ (sumIntegral d a.μ a.h i (fun q => point u x t (d.Z.enter i (q,z)))
    r (fun k => a.op (v k)) w ?_ ?_).symm
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (· * w j k) (a.adj (r j) (v k))
  · intro q hq
    rw [columnPair hu i q hq z]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(ev k q hq).2,← realMove,point,(er j q hq).1]
  · intro j k q hq
    rw [point,hr j q hq,zeroL]

theorem localized : Spec.localized := by
  intro d c _ _ δ μ prod u v h k hu hv hh hk
  constructor
  · intro i x y s t hs ht
    exact adjoint d μ c.b.μ c.a c.b.h hu hh i (prod i) x y s t hs ht
  · intro i x y s t hs ht
    have e := adjoint c.pm μ c.b.μ c.a c.b.k hk hv i (prod i) y x t s ht hs
    have f := congrArg (conj : ℂ → ℂ) e.symm
    erw [OrderChange.conjugatePair μ k y s,OrderChange.conjugatePair μ v t x] at f
    exact f

end IndexGeometry.GEO12.EnergyHorizontal

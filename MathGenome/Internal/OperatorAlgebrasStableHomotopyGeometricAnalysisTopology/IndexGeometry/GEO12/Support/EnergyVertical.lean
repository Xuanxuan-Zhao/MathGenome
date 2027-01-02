import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyVertical
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.EnergyVertical
open CompactProduct LiftBundleGeometry EnergyMetric.Spec
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

section
variable {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
  {r : BaseAction K F} {Z : Associated P r M}
  {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}

lemma col_coord (C : Coeff Z E L) (i : Fin P.n) (x : X) (hx : x ∈ P.U i)
    (y b : F) (w : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) (j : Fin E.rank) :
    E.coord x x (C.col i x hx y b w l) j =
      V.coord b y (C.rows x (P.sec i x) y w j) l := by
  rw [C.rectangle]
  generalize he : C.cols b (P.sec i x) y w l = u
  unfold Coeff.col
  rw [he]
  exact (show ∀ z (e : z = x) (v : E.fiber z),
    E.coord x x (e ▸ v) j = E.coord x z v j from by
      rintro _ rfl v; rfl) _ (P.proj i x hx) u

lemma sumPair {D : SmoothBundle M ℂ} (h : D.Metric) (m : M)
    {ι : Type} [Fintype ι] (u v : ι → D.fiber m) :
    h.h m (∑ j, u j) (∑ k, v k) = ∑ j, ∑ k, h.h m (u j) (v k) := by
  have add (w : D.fiber m) (z : ι → D.fiber m) :
      h.h m (∑ j, z j) w = ∑ j, h.h m (z j) w :=
    map_sum (AddMonoidHom.mk' (fun t => h.h m t w) (fun _ _ => h.add m _ _ w)) _ _
  rw [add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.hermitian,add,star_sum]
  exact Finset.sum_congr rfl fun k _ => (h.hermitian m _ _).symm

def vec (E : SmoothBundle X ℂ) (x : X) (j : Fin E.rank) :=
  (E.coord x x).symm (Pi.single j 1)

lemma rowsPair (C : Coeff Z E L) (g : E.Metric) (l : V.Metric)
    (h : C.total.Metric) (ht : TensorMetric C g l h)
    (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (w t : C.total.fiber (Z.enter i (x,y))) :
    h.h _ w t = ∑ j, ∑ k, g.h x (vec E x j) (vec E x k) *
      l.h y (C.rows x (P.sec i x) y w j) (C.rows x (P.sec i x) y t k) := by
  let R := C.rows x (P.sec i x) y
  let part (a : C.total.fiber (Z.enter i (x,y))) (j : Fin E.rank) :=
    R.symm (Pi.single j (R a j))
  have dec (a) : ∑ j, part a j = a := by
    apply R.injective
    ext k
    simp [part,map_sum,Finset.sum_apply,Pi.single_apply]
  have purePart (a j) : Pure C i x hx y (part a j) (vec E x j) (R a j) := by
    intro b s
    apply (E.coord x x).injective
    ext k
    rw [col_coord]
    change V.coord b y (R (part a j) k) s = _
    by_cases e : k = j <;> simp [part,vec,e]
  exact (congrArg₂ (h.h _) (dec w).symm (dec t).symm).trans <|
    (sumPair h _ (part w) (part t)).trans <|
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        ht i x hx y _ _ _ _ _ _ (purePart w j) (purePart t k)
end

lemma contPair {M : Manifold} {D : SmoothBundle M ℂ} (h : D.Metric)
    (s t : D.sections) : Continuous (fun m => h.h m (s.val m) (t.val m)) :=
  continuousOn_univ.mp (h.smooth _ isOpen_univ _ _ s.property t.property).continuousOn

lemma fiberIntegral {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
    {r : BaseAction K F} {Z : Associated P r M}
    {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
    (C : Coeff Z E L) (g : E.Metric) (l : V.Metric)
    (h : C.total.Metric) (ht : TensorMetric C g l h)
    (hf : Closed F) {δ : PositiveDensity F} (ν : Sobolev.DensityMeasure δ)
    (i : Fin P.n) (x : X) (hx : x ∈ P.U i)
    (s t : C.total.sections) (u v : Fin E.rank → V.sections)
    (hu : ∀ j y, (u j).val y = C.rows x (P.sec i x) y (s.val _) j)
    (hv : ∀ j y, (v j).val y = C.rows x (P.sec i x) y (t.val _) j) :
    (∫ y, h.h (Z.enter i (x,y)) (s.val _) (t.val _) ∂ν.μ) =
      ∑ j, ∑ k, g.h x (vec E x j) (vec E x k) *
        Sobolev.l2Pair ν l univ (u j).val (v k).val := by
  let _ := hf.1
  let _ := LiftAveraging.finite_density hf ν
  let f (j k : Fin E.rank) (y : F) := g.h x (vec E x j) (vec E x k) *
    l.h y ((u j).val y) ((v k).val y)
  have hi (j k) : Integrable (f j k) ν.μ :=
    (continuous_const.mul (contPair l (u j) (v k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ y, ∑ j, ∑ k, f j k y ∂ν.μ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, hu, hv]
      exact rowsPair C g l h ht i x hx y _ _
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => hi j k)]
      simp only [f, integral_const_mul, Sobolev.l2Pair, Measure.restrict_univ]

variable {d : BundleData} {δ : PositiveDensity d.M}

lemma patch (c : Corners d) (μ : Sobolev.DensityMeasure δ)
    (hm : EnergyDensity.ProductMeasure c μ) (f : d.M → ℂ) (hf : Continuous f) :
    (∫ m, f m ∂μ.μ) = ∑ i, ∫ x in d.P.U i, ((d.P.φ i x : ℂ)^2) *
      (∫ y, f (d.Z.enter i (x,y)) ∂c.b.μ.μ) ∂c.a.μ.μ := by
  let hM := Results.closed d.Z d.hX d.hF
  let _ := hM.1
  let _ := LiftAveraging.finite_density hM μ
  let _ := LiftAveraging.finite_density d.hX c.a.μ
  let _ := LiftAveraging.finite_density d.hF c.b.μ
  let w (i : Fin d.P.n) (m : d.M) := (d.P.φ i (d.Z.base m) : ℂ)^2 * f m
  have hi (i) : Integrable (w i) μ.μ := by
    have hφ := continuousOn_univ.mp (d.P.scalar i).continuousOn
    exact (((Complex.continuous_ofReal.comp (hφ.comp d.Z.baseSmooth.continuous)).pow 2).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ m, ∑ i, w i m ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards with m
      simp only [w, ← Finset.sum_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        d.P.squares, Complex.ofReal_one, one_mul]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs (m) (hn : m ∉ d.Z.region i) : w i m = 0 := by
        have he : d.P.φ i (d.Z.base m) = 0 := by
          by_contra h
          exact hn (d.P.supp i (subset_tsupport _ h))
        simp [w,he]
      have ha : AEMeasurable (d.Z.enter i) ((c.a.μ.μ.restrict (d.P.U i)).prod c.b.μ.μ) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        exact (Results.enter_smooth d.Z i).continuousOn.aemeasurable
          ((d.P.opened i).measurableSet.prod MeasurableSet.univ)
      have hw : Integrable (w i) (μ.μ.restrict (d.Z.region i)) := (hi i).restrict
      rw [hm i] at hw
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, hm i,
        integral_map ha hw.aestronglyMeasurable]
      have hp := (integrable_map_measure hw.aestronglyMeasurable ha).mp hw
      refine (integral_prod _ hp).trans ?_
      apply setIntegral_congr_fun (d.P.opened i).measurableSet
      intro x hx
      simp only [Function.comp_apply,w,Results.enter_base d.Z i x hx,integral_const_mul]

lemma liftAdj (c : Corners d) (μ : Sobolev.DensityMeasure δ)
    (hm : EnergyDensity.ProductMeasure c μ)
    {E : SmoothBundle d.X ℂ} (C : Coeff d.Z E d.L) (T : Coeff d.Z E d.R)
    (g : E.Metric) (h : C.total.Metric) (k : T.total.Metric)
    (hc : TensorMetric C g c.b.h h) (ht : TensorMetric T g c.b.k k)
    (s : C.total.sections) (t : T.total.sections)
    (a : T.total.sections) (b : C.total.sections)
    (ha : ∀ q x j, ∃ v : d.V.sections,
      (∀ y, v.val y = C.rows x q y (s.val _) j) ∧
      ∀ y, (d.B v).val y = T.rows x q y (a.val _) j)
    (hb : ∀ q x j, ∃ v : d.V'.sections,
      (∀ y, v.val y = T.rows x q y (t.val _) j) ∧
      ∀ y, (c.b.op v).val y = C.rows x q y (b.val _) j) :
    Sobolev.l2Pair μ k univ a.val t.val = Sobolev.l2Pair μ h univ s.val b.val := by
  unfold Sobolev.l2Pair
  rw [Measure.restrict_univ, patch c μ hm _ (contPair k a t), patch c μ hm _ (contPair h s b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply setIntegral_congr_fun (d.P.opened i).measurableSet
  intro x hx
  choose u hu hu' using ha (d.P.sec i x) x
  choose v hv hv' using hb (d.P.sec i x) x
  apply congrArg (_ * ·)
  rw [fiberIntegral T g c.b.k k ht d.hF c.b.μ i x hx a t (fun j => d.B (u j)) v hu' hv,
      fiberIntegral C g c.b.h h hc d.hF c.b.μ i x hx s b u (fun j => c.b.op (v j)) hu hv']
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg (_ * ·) (c.b.adj (u j) (v l))

theorem adjunction : Spec.adjunction := by
  intro d c _ p δ μ hm u v h k hu hv hh hk
  constructor
  · intro x y
    exact liftAdj c μ hm d.D d.W c.a.h u k hu hk x y _ _
      (p.pp.actions.2 x) (p.pm.actions.2 y)
  · intro x y
    have e := liftAdj c μ hm d.H c.fourth c.a.k h v hh hv y x
      (p.mp.ver y) (p.mm.ver x) (p.mp.actions.2 y) (p.mm.actions.2 x)
    rw [← OrderChange.conjugatePair μ h y (p.mm.ver x),
        ← OrderChange.conjugatePair μ v (p.mp.ver y) x, e]

end IndexGeometry.GEO12.EnergyVertical

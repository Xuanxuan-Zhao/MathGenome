import Mathlib.LinearAlgebra.Quotient.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04

noncomputable section
namespace IndexGeometry.GEO12.C01_05
open Operators SymbolRules Sobolev.Scale C01_04 ExpandedFA.Fredholm
open Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate
set_option maxHeartbeats 1600000

variable {M : Manifold} {n : ℕ} {E F : SmoothBundle M ℂ} {d : PositiveDensity M}
  {C : FirstOrderComplex M ℂ n} {A : C.Adjoints}

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

-- Transport the density measure to the preferred chart on the support of v.
private lemma chartPair (hM : Closed M) (ν : Sobolev.DensityMeasure d) (h : E.Metric)
    (a : M) (u v : E.sections) (hv : sectionSupport v ⊆ chartDomain a) :
    Sobolev.l2Pair ν h univ u.val v.val =
      chartIntegral d a (fun x => h.h x (u.val x) (v.val x)) := by
  let c := openChart hM a
  let f := fun x => h.h x (u.val x) (v.val x)
  let g := f ∘ c.symm
  let r := fun y => ENNReal.ofReal (Sobolev.rho d a (c.symm y))
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (((rho_smooth d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict c.target, r y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have eq : Measure.map c (ν.μ.restrict c.source) = (volume.restrict c.target).withDensity r :=
    ν.formula a
  have hg : AEStronglyMeasurable g (Measure.map c (ν.μ.restrict c.source)) := by
    rw [eq]
    exact (((h.smooth univ isOpen_univ u.val v.val u.property v.property).continuousOn.comp
      c.continuousOn_symm (mapsTo_univ _ _)).aestronglyMeasurable c.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have ef : g ∘ c =ᵐ[ν.μ.restrict c.source] f := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    exact congrArg f (c.left_inv hx)
  have hz : ∀ x ∉ c.source, f x = 0 := by
    intro x hx
    dsimp only [f]
    rw [outsideSection (s := v) (fun e => hx (hv e)),metricZero]
  change (∫ x in univ, f x ∂ν.μ) = _
  rw [setIntegral_univ,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_congr_ae ef]
  change (∫ x in c.source, g (c x) ∂ν.μ) = _
  rw [← integral_map hc hg,eq,integral_withDensity_eq_integral_toReal_smul₀ hr ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
  have hx := c.map_target hy
  dsimp only [r]
  rw [ENNReal.toReal_ofReal (rho_pos d a hx).le,rho_adapted d a hx]
  have e : adaptedBasis a (c.symm y) = chartBasis a (c.symm y) := by
    have h' : c.symm y ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
    unfold adaptedBasis chartBasis
    rw [dite_eq_left h']
    erw [dite_eq_left h']
    rfl
  rw [e]
  rfl

-- The local transpose determines any formal adjoint, including outside the support.
private lemma canonical (hM : Closed M) {h : E.Metric} {g : F.Metric}
    {P : DifferentialOperator E F 1} {Q : DifferentialOperator F E 1}
    (hq : FormalAdjoint d h g P Q) (t : F.sections) :
    Q.act t = adjMap hM d h g P t := by
  obtain ⟨r,p,he,hp⟩ := decompose hM E t
  rw [he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ sectionSupport (p i)
  · have ha := (hp i hx).1
    change _ = (adjSection hM d h g P (p i)).val x
    rw [adjSection_eq hM d h g P ha]
    apply metric_ext d h i.val
    intro j
    apply mul_left_cancel₀ (show (densityAt d i.val x : ℂ) ≠ 0 from
      Complex.ofReal_ne_zero.mpr (d.positive _ _).ne')
    erw [localAdj_pair, adjointLocal hM hq i.val (p i) (fun _ e => (hp i e).1) x ha]
    rfl
  · rw [outsideSection (s := adjMap hM d h g P (p i))
        (fun e => hx (adjSupport hM d h g P (p i) e))]
    have he' : ∀ᶠ y in 𝓝 x, (p i).val y = (0 : F.sections).val y := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (sectionSupport (p i))ᶜ from hx)] with y hy
      exact outsideSection hy
    apply (E.coord x x).injective
    funext j
    have hh := patch_self F E x
    have hz : E.coord x x ((Q.act (0 : F.sections)).val x) j = E.coord x x 0 j := by
      rw [map_zero]; rfl
    rw [← hz,Q.formula x x hh,Q.formula x x hh]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
    have ee : chartColumn F x (p i) l =ᶠ[𝓝 (Sobolev.chart x x)] chartColumn F x 0 l := by
      filter_upwards [(symmTendsto hM hh.1.1).eventually he'] with y hy
      simp only [chartColumn,hy]
    rw [jetValue hM hh.1.1,jetValue hM hh.1.1,(ee.iteratedFDeriv ℝ k).eq_of_nhds]

private lemma globalAdj (hM : Closed M) (ν : Sobolev.DensityMeasure d)
    {h : E.Metric} {g : F.Metric} {P : DifferentialOperator E F 1}
    {Q : DifferentialOperator F E 1} (hq : FormalAdjoint d h g P Q)
    (s : E.sections) (t : F.sections) :
    Sobolev.l2Pair ν g univ (P.act s).val t.val =
      Sobolev.l2Pair ν h univ s.val (Q.act t).val := by
  obtain ⟨R⟩ := partition_exists hM E
  obtain ⟨S⟩ := partition_exists hM F
  obtain ⟨X⟩ := model_exists (d := d) hM R 0
  obtain ⟨Y⟩ := model_exists (d := d) hM S 0
  obtain ⟨X'⟩ := model_exists (d := d) hM R (-0)
  obtain ⟨Y'⟩ := model_exists (d := d) hM S (-0)
  obtain ⟨u⟩ := dualData hM ν h X X'
  obtain ⟨v⟩ := dualData hM ν g Y Y'
  obtain ⟨r,p,he,hp⟩ := decompose hM E t
  rw [canonical hM hq,← v.pair,← u.pair,he,map_sum,map_sum,map_sum,map_sum,map_sum,
    sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  have ht : sectionSupport (p i) ⊆ chartDomain i.val := fun _ e => (hp i e).1.1.1
  rw [v.pair,u.pair,chartPair hM ν g i.val _ _ ht,
    chartPair hM ν h i.val _ _ ((adjSupport hM d h g P (p i)).trans ht)]
  exact formalAdjMap hM d h g P i.val s (p i) ht

variable (hM : Closed M) (ν : Sobolev.DensityMeasure A.density) (P : Parts C)
private def ip (ν : Sobolev.DensityMeasure d) (h : E.Metric) (f g : E.sections) :=
  Sobolev.l2Pair ν h univ f.val g.val

private lemma symmIP (ν : Sobolev.DensityMeasure d) (h : E.Metric) (f g : E.sections) :
    ip ν h f g = conj (ip ν h g f) := by
  unfold ip Sobolev.l2Pair
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => h.hermitian x _ _)

@[simp] private lemma zeroIP (ν : Sobolev.DensityMeasure d) (h : E.Metric) (f : E.sections) :
    ip ν h 0 f = 0 := by
  unfold ip Sobolev.l2Pair
  simp [metricFirstZero]

@[simp] private lemma ipZero (ν : Sobolev.DensityMeasure d) (h : E.Metric) (f : E.sections) :
    ip ν h f 0 = 0 := by rw [symmIP,zeroIP,map_zero]

include hM in
private lemma sumIP {ι : Type} [Fintype ι] (ν : Sobolev.DensityMeasure d) (h : E.Metric)
    (f : ι → E.sections) (g : E.sections) :
    ip ν h (∑ i, f i) g = ∑ i, ip ν h (f i) g := by
  obtain ⟨R⟩ := partition_exists hM E
  obtain ⟨X⟩ := model_exists (d := d) hM R 0
  obtain ⟨Z⟩ := model_exists (d := d) hM R (-0)
  obtain ⟨u⟩ := dualData hM ν h X Z
  simp only [ip,← u.pair,map_sum,inner_sum]

include hM in
private lemma addIP (ν : Sobolev.DensityMeasure d) (h : E.Metric) (f g k : E.sections) :
    ip ν h (f+g) k = ip ν h f k + ip ν h g k := by
  obtain ⟨R⟩ := partition_exists hM E
  obtain ⟨X⟩ := model_exists (d := d) hM R 0
  obtain ⟨Z⟩ := model_exists (d := d) hM R (-0)
  obtain ⟨u⟩ := dualData hM ν h X Z
  simp only [ip,← u.pair,map_add,inner_add_right]

include hM in
private lemma adjBlock (i j : Fin n) (u : (C.B i).sections) (v : (C.B j).sections) :
    ip ν (A.metric j) (block C.d i j u) v =
      ip ν (A.metric i) u (C.adjointBlock A i j v) := by
  unfold block FirstOrderComplex.adjointBlock
  split
  · exact globalAdj hM ν (A.adjoint _ _ _) u v
  · simp

private def entry (C : FirstOrderComplex M ℂ n) (A : C.Adjoints) (i j : Fin n) :=
  block C.d i j + C.adjointBlock A j i

include hM in
private lemma adjEntry (i j : Fin n) (u : (C.B i).sections) (v : (C.B j).sections) :
    ip ν (A.metric j) (entry C A i j u) v =
      ip ν (A.metric i) u (entry C A j i v) := by
  unfold entry
  rw [LinearMap.add_apply,LinearMap.add_apply,addIP hM,adjBlock hM,
    symmIP ν _ u (_ + _),addIP hM,map_add,adjBlock hM ν j i,← symmIP ν _ u (C.adjointBlock A i j v),
    symmIP ν _ (C.adjointBlock A j i u),add_comm]

private lemma row (p q : Fin 2) (f : Forms C p) (j : Degree n q) :
    D C A p q f j = ∑ i : Degree n p, entry C A i.val j.val (f i) := by
  simp only [entry,LinearMap.add_apply,Finset.sum_add_distrib]
  change block C.d (prev j.val) j.val (extend C p f (prev j.val)) +
    C.adjointBlock A j.val (nextDeg j.val) (extend C p f (nextDeg j.val)) = _
  congr 1
  · have hz (i : Degree n p) (hi : i.val ≠ prev j.val) : block C.d i.val j.val (f i) = 0 := by
      rw [block,dite_eq_right (fun e => hi (Fin.ext (by simp [prev]; omega)))]
      rfl
    by_cases h : (prev j.val).val % 2 = p.val
    · rw [Finset.sum_eq_single (⟨prev j.val,h⟩ : Degree n p)
        (fun i _ hi => hz i (fun e => hi (Subtype.ext e))) (by simp)]
      simp [extend,h]
    · rw [Finset.sum_eq_zero (fun i _ => hz i (fun e => h (e ▸ i.property)))]
      simp [extend,h]
  · have hz (i : Degree n p) (hi : i.val ≠ nextDeg j.val) :
        C.adjointBlock A j.val i.val (f i) = 0 := by
      rw [FirstOrderComplex.adjointBlock,dite_eq_right (fun e => hi (Fin.ext (by
        rw [nextDeg,dite_eq_left (show j.val.val + 1 < n by omega)]
        exact e.symm)))]
      rfl
    by_cases h : (nextDeg j.val).val % 2 = p.val
    · rw [Finset.sum_eq_single (⟨nextDeg j.val,h⟩ : Degree n p)
        (fun i _ hi => hz i (fun e => hi (Subtype.ext e))) (by simp)]
      simp [extend,h]
    · rw [Finset.sum_eq_zero (fun i _ => hz i (fun e => h (e ▸ i.property)))]
      simp [extend,h]

include hM in
private lemma adjD (p q : Fin 2) (f : Forms C p) (g : Forms C q) :
    pair C A ν q (D C A p q f) g = pair C A ν p f (D C A q p g) := by
  change ∑ j, ip ν (A.metric _) (D C A p q f j) (g j) =
    ∑ i, ip ν (A.metric _) (f i) (D C A q p g i)
  simp_rw [row,sumIP hM]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [symmIP ν _ (f i),sumIP hM,map_sum]
  exact Finset.sum_congr rfl fun j _ => (adjEntry hM ν _ _ _ _).trans (symmIP _ _ _ _)

include hM P in
private lemma definite (p : Fin 2) (f : Forms C p) (hf : pair C A ν p f f = 0) : f = 0 := by
  have h (j : Degree n p) := positivePair hM ν (A.metric j.val) (P j.val) (f j)
  have hr := congrArg Complex.re hf
  rw [pair,Complex.re_sum,Complex.zero_re] at hr
  funext j
  apply (h j).2
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (h k).1)).mp hr j (Finset.mem_univ j)
  have he := symmIP ν (A.metric j.val) (f j) (f j)
  apply Complex.ext e
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  change (ip ν (A.metric j.val) (f j) (f j)).im = 0
  linarith

include hM ν P in
private lemma squareStar (i j k : Fin n) (v : (C.B k).sections) :
    C.adjointBlock A i j (C.adjointBlock A j k v) = 0 := by
  by_cases hij : i.val + 1 = j.val
  · by_cases hjk : j.val + 1 = k.val
    · have ei : i = prev j := Fin.ext (by simp [prev]; omega)
      have ek : k = nextDeg j := Fin.ext (by
        rw [nextDeg,dite_eq_left (show j.val + 1 < n by omega)]
        exact hjk.symm)
      subst i k
      let w := C.adjointBlock A (prev j) j (C.adjointBlock A j (nextDeg j) v)
      apply (positivePair hM ν (A.metric (prev j)) (P (prev j)) w).2
      change ip ν _ w (C.adjointBlock A _ _ (C.adjointBlock A _ _ v)) = 0
      rw [← adjBlock hM,← adjBlock hM,← LinearMap.comp_apply,C.square]
      simp
    · simp [FirstOrderComplex.adjointBlock,hjk]
  · simp [FirstOrderComplex.adjointBlock,hij]

include hM ν P in
private lemma squareTotal (f : C.Total) (j : Fin n) :
    C.parityOperator A (C.parityOperator A f) j = C.laplacian A j (f j) := by
  have e1 : block C.d (prev j) j (block C.d (prev (prev j)) (prev j) (f (prev (prev j)))) = 0 := by
    by_cases h : (prev j).val + 1 = j.val
    · have he : nextDeg (prev j) = j := by
        rw [nextDeg,dite_eq_left (show (prev j).val + 1 < n by omega)]
        exact Fin.ext h
      have e := C.square (prev j)
      rw [he] at e
      rw [← LinearMap.comp_apply,e]; rfl
    · simp [block,h]
  have e2 : block C.d (prev j) j (C.adjointBlock A (prev j) (nextDeg (prev j)) (f _)) =
      block C.d (prev j) j (C.adjointBlock A (prev j) j (f j)) := by
    by_cases h : (prev j).val + 1 = j.val
    · have he : nextDeg (prev j) = j := by
        rw [nextDeg,dite_eq_left (show (prev j).val + 1 < n by omega)]
        exact Fin.ext h
      rw [he]
    · simp [block,h]
  have e3 : C.adjointBlock A j (nextDeg j) (block C.d (prev (nextDeg j)) (nextDeg j) (f _)) =
      C.adjointBlock A j (nextDeg j) (block C.d j (nextDeg j) (f j)) := by
    by_cases h : j.val + 1 = (nextDeg j).val
    · have he : prev (nextDeg j) = j := Fin.ext (by simp [prev]; omega)
      rw [he]
    · simp [FirstOrderComplex.adjointBlock,h]
  simp only [FirstOrderComplex.parityOperator,FirstOrderComplex.laplacian,LinearMap.pi_apply,
    LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_add,e1,e2,e3,
    squareStar hM ν P,zero_add,add_zero]

variable (hell : C.Elliptic)
include hM ν P hell in
private lemma squareD {p q : Fin 2} (hq : q = 1-p) (f : Forms C p) (j : Degree n p) :
    D C A q p (D C A p q f) j = C.laplacian A j.val (f j) := by
  have hm : extend C p f ∈ C.paritySpace p := by
    simp only [FirstOrderComplex.paritySpace,Submodule.mem_iInf,LinearMap.mem_ker,
      LinearMap.proj_apply]
    intro i hi
    simp [extend,hi]
  have ht := (C.parityOfExact A hM hell).1 p _ hm
  rw [← hq] at ht
  simp only [FirstOrderComplex.paritySpace,Submodule.mem_iInf,LinearMap.mem_ker,
    LinearMap.proj_apply] at ht
  have he : extend C q (D C A p q f) = C.parityOperator A (extend C p f) := by
    funext i
    unfold extend
    split
    · rfl
    · exact (ht i ‹_›).symm
  change C.parityOperator A (extend C q (D C A p q f)) j.val = _
  rw [he,squareTotal hM ν P]
  simp [extend,j.property]

include hM ν P hell in
private lemma vanishing {p q : Fin 2} (hq : q = 1-p) (f : Forms C p)
    (hf : ∀ i, C.laplacian A i.val (f i) = 0) : D C A p q f = 0 := by
  apply definite hM ν P
  rw [adjD hM ν]
  have he : D C A q p (D C A p q f) = 0 :=
    funext fun j => (squareD hM ν P hell hq f j).trans (hf j)
  rw [he]
  change ∑ i, ip ν (A.metric _) (f i) 0 = 0
  simp

include hM in
private lemma lapSym (i : Fin n) (u v : (C.B i).sections) :
    ip ν (A.metric i) (C.laplacian A i u) v =
    ip ν (A.metric i) u (C.laplacian A i v) := by
  have e (a b : (C.B i).sections) :
      ip ν (A.metric i) (C.laplacian A i a) b =
        ip ν (A.metric (prev i)) (C.adjointBlock A (prev i) i a) (C.adjointBlock A (prev i) i b) +
        ip ν (A.metric (nextDeg i)) (block C.d i (nextDeg i) a) (block C.d i (nextDeg i) b) := by
    simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,addIP hM]
    rw [adjBlock hM,symmIP ν _ (C.adjointBlock A i _ _),← adjBlock hM ν i (nextDeg i),← symmIP]
  rw [symmIP ν _ u,e,e,map_add,← symmIP,← symmIP]

include hM hell in
private lemma lapEll (A : C.Adjoints) (i : Fin n) : Psi.Elliptic 2 (C.laplacian A i) := by
  obtain ⟨Δ,he,hΔ,_⟩ := (resultC01_02 hM C).2 A
  rw [← he]
  refine ⟨(Δ i).symbol,?_,?_⟩
  · simpa using LocalCalculus.differential hM (Δ i)
  · intro x ξ hξ
    exact ((C.B i).coord x x).symm.bijective.comp
      (((hΔ.mp hell) i x ξ hξ).comp ((C.B i).coord x x).bijective)

include hM in
private lemma extendOp {s t : ℝ} (ht : t = s-1) (ν : Sobolev.DensityMeasure d)
    {R : Sobolev.Partition E univ} {S : Sobolev.Partition F univ}
    {X : Sobolev.Scale.Model d R s} {Y : Sobolev.Scale.Model d S t}
    {a : E.sections →ₗ[ℂ] X.V} {b : F.sections →ₗ[ℂ] Y.V}
    (ha : SmoothCoordinates ν X a) (hb : SmoothCoordinates ν Y b)
    (T : DifferentialOperator E F 1) :
    ∃ L : X.V →L[ℂ] Y.V, ∀ f, L (a f) = b (T.act f) := by
  subst t
  obtain ⟨Z,K,σ,hk,hc,_⟩ := LocalCalculus.differential hM T
  have h : Psi.IsClassical 1 T.act := ⟨Z,K,hk,by simpa using hc⟩
  obtain ⟨L,hl⟩ := Quantize.mapping hM h ν X Y
  exact ⟨L,fun f => ((hb.2.2 _ _).mp (hl f _ ((ha.2.2 f _).mpr rfl))).symm⟩

variable {P : Parts C} {s t : ℝ} {X : Scale C A P s} {Y : Scale C A P t}

private abbrev Emb {s : ℝ} {P : Parts C} (X : Scale C A P s) :=
  ∀ i, (C.B i).sections →ₗ[ℂ] (X i).V

private def Good (X : Scale C A P s) (a : Emb X) :=
  ∀ i, SmoothCoordinates ν (X i) (a i)

private def send {s : ℝ} {P : Parts C} {X : Scale C A P s} (a : Emb X)
    (p : Fin 2) (f : Forms C p) : Space C A X p := fun i => a i.val (f i)

include hM in
private lemma coords (X : Scale C A P s) : ∃ a, Good ν X a := by
  have aux (i : Fin n) : ∃ a, SmoothCoordinates ν (X i) a := by
    obtain ⟨Z⟩ := model_exists (d := A.density) hM (P i) (-s)
    obtain ⟨u⟩ := dualData hM ν (A.metric i) (X i) Z
    exact ⟨u.j,u.hj⟩
  exact Classical.axiomOfChoice aux

variable {a : Emb X} {b : Emb Y}
private lemma denseSend (ha : Good ν X a) (p : Fin 2) : DenseRange (send a p) :=
  DenseRange.piMap (f := fun i : Degree n p => ⇑(a i.val)) fun i => (ha i.val).2.1

include hM in
private lemma bounded (ha : Good ν X a) (hb : Good ν Y b) (ht : t = s-1) (p q : Fin 2) :
    ∃ L : Space C A X p →L[ℂ] Space C A Y q, ∀ f, L (send a p f) = send b q (D C A p q f) := by
  have edge (i j : Fin n) :
      ∃ L : (X i).V →L[ℂ] (Y j).V, ∀ f, L (a i f) = b j (entry C A i j f) := by
    have e : ∃ L : (X i).V →L[ℂ] (Y j).V, ∀ f, L (a i f) = b j (block C.d i j f) := by
      unfold block
      split
      · exact extendOp hM ht ν (ha i) (hb j) _
      · exact ⟨0,by simp⟩
    have e' : ∃ L : (X i).V →L[ℂ] (Y j).V, ∀ f, L (a i f) = b j (C.adjointBlock A j i f) := by
      unfold FirstOrderComplex.adjointBlock
      split
      · exact extendOp hM ht ν (ha i) (hb j) _
      · exact ⟨0,by simp⟩
    obtain ⟨L,hL⟩ := e
    obtain ⟨T,hT⟩ := e'
    exact ⟨L+T,by intro f; simp [entry,hL,hT]⟩
  choose T hT using edge
  refine ⟨ContinuousLinearMap.pi fun j => ∑ i : Degree n p,
    (T i.val j.val).comp (ContinuousLinearMap.proj i),?_⟩
  intro f
  funext j
  simp only [ContinuousLinearMap.pi_apply,sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,send,hT,row,map_sum]

include hM hell in
-- Use the C01.04 cokernel projection to solve the Laplacian on smooth data
-- orthogonal to all harmonic sections.
private lemma lapMap (ha : Good ν X a) (hb : Good ν Y b) (hs : s = t+2) (i : Fin n) :
    ∃ L : (X i).V →L[ℂ] (Y i).V,
      (∀ f, L (a i f) = b i (C.laplacian A i f)) ∧
      IsFredholm L ∧ FiniteDimensional ℂ (C.harmonic A i) ∧
      (∀ x, L x = 0 → ∃ f : C.harmonic A i, a i f.val = x) ∧
      Nonempty (((Y i).V ⧸ L.range) ≃ₗ[ℂ] C.harmonic A i) ∧
      ∀ f, (∀ v : C.harmonic A i, ip ν (A.metric i) f v.val = 0) → b i f ∈ L.range := by
  subst s
  obtain ⟨Z⟩ := model_exists (d := A.density) hM (P i) (-t)
  obtain ⟨K,hK,_,hfin,⟨m,w,hw⟩,H⟩ :=
    (C01_04.elliptic hM (lapEll hM hell A i) ν (A.metric i) (A.metric i) (P i) (P i)).2.2
  have ek : K = C.harmonic A i := by
    ext v
    rw [hK]
    exact null_iff_adjoint hM (P i) (A.metric i) (A.metric i) (C.laplacian A i)
      (lapSym hM ν i) v
  subst K
  obtain ⟨u,v,k,U,L,hu,hv,_,hp,hL,hf,⟨e,he⟩,_,⟨r,hr⟩,_⟩ := H t (X i) (Y i) Z
  have ea (f) : a i f = u f := ((ha i).2.2 _ _).mp ((hu.2.2 f _).mpr rfl)
  have eb (f) : b i f = v f := ((hb i).2.2 _ _).mp ((hv.2.2 f _).mpr rfl)
  refine ⟨L,fun f => ((hb i).2.2 _ _ |>.mp (hL f _ (((ha i).2.2 f _).mpr rfl))).symm,
    hf,hfin,?_,⟨r⟩,?_⟩
  · intro x hx
    obtain ⟨f,ef⟩ := e.surjective ⟨x,hx⟩
    exact ⟨f,(ea f.val).trans ((he f).symm.trans (congrArg Subtype.val ef))⟩
  · intro f h
    apply (Submodule.Quotient.mk_eq_zero L.range).mp
    apply r.injective
    change r (L.range.mkQ (b i f)) = _
    rw [hr m w hw,eb,map_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [hp,show Sobolev.l2Pair ν (A.metric i) univ f.val (w j).val.val = 0 from h (w j),zero_smul]

include hM ν hell in
private lemma orthogonalOdd (P : Parts C) (f : Forms C 0) (j : Degree n 1)
    (v : C.harmonic A j.val) :
    ip ν (A.metric j.val) (D C A 0 1 f j) v.val = 0 := by
  let g : Forms C 1 := Pi.single j v.val
  have hg : ∀ i : Degree n 1, C.laplacian A i.val (g i) = 0 := by
    intro i
    by_cases h : i = j
    · subst i
      simpa only [g,Pi.single_eq_same] using (show C.laplacian A j.val v.val = 0 from v.property)
    · simp [g,Pi.single_eq_of_ne h]
  have he := adjD hM ν 0 1 f g
  rw [vanishing hM ν P hell (show (0 : Fin 2) = 1-1 by decide) g hg] at he
  change ∑ i, ip ν (A.metric _) (D C A 0 1 f i) (g i) =
    ∑ i, ip ν (A.metric _) (f i) 0 at he
  rw [Finset.sum_eq_single j] at he
  · simpa [g] using he
  · intro i _ hi
    simp [g,Pi.single_eq_of_ne hi]
  · simp

include hM hell in
private lemma factor {r : ℝ} {Z : Scale C A P r} {c : Emb Z}
    (ha : Good ν X a) (_hb : Good ν Y b) (_hc : Good ν Z c)
    {p q : Fin 2} (hq : q = 1-p)
    {L : Space C A X p →L[ℂ] Space C A Y q}
    {T : Space C A Y q →L[ℂ] Space C A Z p}
    (hL : ∀ f, L (send a p f) = send b q (D C A p q f))
    (hT : ∀ f, T (send b q f) = send c p (D C A q p f))
    (i : Degree n p) (B : (X i.val).V →L[ℂ] (Z i.val).V)
    (hB : ∀ f, B (a i.val f) = c i.val (C.laplacian A i.val f)) (x : Space C A X p) :
    T (L x) i = B (x i) := by
  refine (denseSend ν ha p).induction_on (p := fun y => T (L y) i = B (y i)) x
    (isClosed_eq ((continuous_apply i).comp (T.continuous.comp L.continuous))
      (B.continuous.comp (continuous_apply i))) ?_
  intro f
  rw [hL,hT]
  exact (congrArg (c i.val) (squareD hM ν P hell hq f i)).trans (hB _).symm

private abbrev Harm (C : FirstOrderComplex M ℂ n) (A : C.Adjoints) (p : Fin 2) :=
  ∀ i : Degree n p, ↥(C.harmonic A i.val)

variable {X₁ : Scale C A P 1} {Y₀ : Scale C A P 0}
  {a₁ : Emb X₁} {b₀ : Emb Y₀} {L : Space C A X₁ 0 →L[ℂ] Space C A Y₀ 1}

include hM hell in
-- The square on H¹ takes values in H⁻¹. Its kernel consists of smooth sections.
private lemma kernelData (ha : Good ν X₁ a₁) (hb : Good ν Y₀ b₀)
    (hL : ∀ f, L (send a₁ 0 f) = send b₀ 1 (D C A 0 1 f)) :
    (∀ i, FiniteDimensional ℂ (C.harmonic A i)) ∧
    Nonempty (Harm C A 0 ≃ₗ[ℂ] L.ker) := by
  obtain ⟨Z⟩ : Nonempty (Scale C A P (-1)) :=
    ⟨fun i => Classical.choice (model_exists hM (P i) (-1))⟩
  obtain ⟨c,hc⟩ := coords hM ν Z
  obtain ⟨T,hT⟩ := bounded hM ν hb hc (by norm_num) 1 0
  choose B hB using lapMap hM ν hell ha hc (by norm_num)
  refine ⟨fun i => (hB i).2.2.1,?_⟩
  let e : Harm C A 0 →ₗ[ℂ] Space C A X₁ 0 := LinearMap.pi fun i =>
    (a₁ i.val).comp ((C.harmonic A i.val).subtype.comp (LinearMap.proj i))
  have mem (u : Harm C A 0) : e u ∈ L.ker := by
    change L (send a₁ 0 (fun i => (u i).val)) = 0
    rw [hL,vanishing hM ν P hell (show (1 : Fin 2) = 1-0 by decide) _ (fun i => (u i).property)]
    funext j
    exact map_zero (b₀ j.val)
  refine ⟨LinearEquiv.ofBijective (e.codRestrict _ mem) ⟨?_,?_⟩⟩
  · intro u v huv
    funext i
    exact Subtype.ext ((ha i.val).1 (congrFun (congrArg Subtype.val huv) i))
  · intro x
    have ex (i : Degree n 0) : ∃ f : C.harmonic A i.val, a₁ i.val f.val = x.val i := by
      apply (hB i.val).2.2.2.1
      rw [← factor hM ν hell ha hb hc (show (1 : Fin 2) = 1-0 by decide) hL hT i
        (B i.val) (hB i.val).1,show L x.val = 0 from x.property,map_zero]
      rfl
    choose f hf using ex
    exact ⟨f,Subtype.ext (funext hf)⟩

include hM hell in
-- The square on H² takes values in L². Its odd range equals the range of D⁺
-- by orthogonality on smooth sections and closedness of the Laplacian ranges.
private lemma rangeData (ha : Good ν X₁ a₁) (hb : Good ν Y₀ b₀)
    (hL : ∀ f, L (send a₁ 0 f) = send b₀ 1 (D C A 0 1 f)) :
    IsClosed (L.range : Set (Space C A Y₀ 1)) ∧
    Nonempty ((Space C A Y₀ 1 ⧸ L.range) ≃ₗ[ℂ] Harm C A 1) := by
  obtain ⟨Z⟩ : Nonempty (Scale C A P 2) :=
    ⟨fun i => Classical.choice (model_exists hM (P i) 2)⟩
  obtain ⟨c,hc⟩ := coords hM ν Z
  obtain ⟨T,hT⟩ := bounded hM ν hc ha (by norm_num) 1 0
  choose B hB using lapMap hM ν hell hc hb (by norm_num)
  let R := fun i : Degree n 1 => (B i.val).range
  have he : L.range = Submodule.pi univ R := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ i _
      refine (denseSend ν ha 0).induction_on (p := fun u => L u i ∈ R i) x
        ((hB i.val).2.1.1.preimage ((continuous_apply i).comp L.continuous)) ?_
      intro f
      rw [hL]
      exact (hB i.val).2.2.2.2.2 _ (orthogonalOdd hM ν hell P f i)
    · intro hy
      have ex (i : Degree n 1) : ∃ x, B i.val x = y i := hy i (mem_univ i)
      choose x hx using ex
      refine ⟨T x,?_⟩
      funext i
      exact (factor hM ν hell hc ha hb (show (0 : Fin 2) = 1-1 by decide) hT hL i
        (B i.val) (hB i.val).1 x).trans (hx i)
  constructor
  · rw [he]
    exact isClosed_set_pi (A := fun i : Degree n 1 => (Y₀ i.val).V) (i := univ) (s := fun i => (R i : Set _)) (fun i _ => (hB i.val).2.1.1)
  · exact ⟨(Submodule.quotEquivOfEq _ _ he).trans ((Submodule.quotientPi R).trans
      (LinearEquiv.piCongrRight fun i => Classical.choice (hB i.val).2.2.2.2.1))⟩

private lemma alternating (r : Fin n → ℕ) :
    ((∑ i : Degree n 0, r i.val : ℕ) : ℤ) - ((∑ i : Degree n 1, r i.val : ℕ) : ℤ) =
      ∑ i : Fin n, (-1 : ℤ) ^ i.val * (r i : ℤ) := by
  let S := Finset.univ.filter fun i : Fin n => i.val % 2 = 0
  let T := Finset.univ.filter fun i : Fin n => ¬ i.val % 2 = 0
  have e : ∀ i : Fin n, i ∈ S ↔ i.val % 2 = (0 : Fin 2).val := by simp [S]
  have o : ∀ i : Fin n, i ∈ T ↔ i.val % 2 = (1 : Fin 2).val := by
    intro i
    simp [T]
  rw [← Finset.sum_subtype S e r,← Finset.sum_subtype T o r,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val % 2 = 0)]
  rw [Nat.cast_sum,Nat.cast_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(Nat.even_iff.mpr (Finset.mem_filter.mp hi).2).neg_one_pow,one_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    have ho : Odd i.val := Nat.odd_iff.mpr ((o i).mp hi)
    rw [ho.neg_one_pow,neg_one_mul]

theorem parityIndex : result := by
  intro M hM n C hell A ν P
  refine ⟨adjD hM ν 0 1,?_,?_⟩
  · intro g
    constructor
    · intro h
      apply definite hM ν P
      rw [← adjD hM ν]
      exact h _
    · intro h f
      rw [adjD hM ν,h]
      change ∑ i, ip ν (A.metric _) (f i) 0 = 0
      simp
  intro X Y
  obtain ⟨a,ha⟩ := coords hM ν X
  obtain ⟨b,hb⟩ := coords hM ν Y
  obtain ⟨L,hL⟩ := bounded hM ν ha hb (by norm_num) 0 1
  obtain ⟨hd,⟨k⟩⟩ := kernelData hM ν hell ha hb hL
  obtain ⟨hr,⟨e⟩⟩ := rangeData hM ν hell ha hb hL
  have : ∀ i, FiniteDimensional ℂ (C.harmonic A i) := hd
  have hk := Module.Finite.equiv k
  have he := Module.Finite.equiv e.symm
  have hf : IsFredholm L := ⟨hr,hk,he⟩
  refine ⟨a,b,L,ha,hb,hL,hf,?_⟩
  change (Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ (Space C A Y 1 ⧸ L.range) = _
  rw [← k.finrank_eq,e.finrank_eq]
  have hfam (p : Fin 2) : ∀ i : Degree n p, Module.Free ℂ ↥(C.harmonic A i.val) := fun i => Module.Free.of_divisionRing ℂ ↥(C.harmonic A i.val)
  have heven := hfam 0
  have hodd := hfam 1
  unfold Harm
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  exact alternating (fun i => Module.finrank ℂ (C.harmonic A i))

end IndexGeometry.GEO12.C01_05

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Chirality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_02
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Geometry Forms Spin Kahler C0504 Total Operators Set MeasureTheory
open private globalAdj ip symmIP addIP from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Presentation
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  {C : FirstOrderComplex M ℂ (A.n+1)} {H : HolomorphicBundle A W}
  (P : Presentation H g h C) (T : CanonicalExterior A g h D)

def put (j : Fin (A.n+1)) (x : M) : (C.B j).fiber x →ₗ[ℂ] SumFiber A W x :=
  (LinearMap.single ℂ (fun i : Fin (A.n+1) => ↥(Fiber A W i.val x)) j).comp
    (P.e j x).toLinearMap

lemma put_pair (j : Fin (A.n+1)) (x : M) (b : Frame M x) (u v : (C.B j).fiber x) :
    pair h x b (P.put j x u) (P.put j x v) = induced h P.e j x b u v := by
  unfold pair
  rw [Finset.sum_eq_single j]
  · simp [put, induced]
  · intro i _ hi
    simp [put, Pi.single_eq_of_ne hi, ParallelFrames.metric_zero]
  · simp

def degreeMetric (j : Fin (A.n+1)) : (C.B j).Metric where
  h x u v := pair h x (onb g x) (P.put j x u) (P.put j x v)
  add x u v w := by rw [map_add, pair_add]
  linear x c u v := by rw [map_smul, pair_smul]
  hermitian x u v := pair_star h _ _ _
  positive x u hu := by
    apply pair_pos
    intro e
    have he := congrFun e j
    simp [put] at he
    exact hu he
  smooth U ho s t hs ht := by
    simp only [put_pair]
    exact P.pairing (onb g) (onb_spec g) j U ho s t hs ht

lemma metric_eq (j : Fin (A.n+1)) (x : M) (b : Frame M x) (hb : orthonormal g x b)
    (u v : (C.B j).fiber x) :
    (P.degreeMetric j).h x u v = induced h P.e j x b u v :=
  (pair_invariant h (onb_spec g x) hb _ _).trans (P.put_pair j x b u v)

def adj (hM : Closed M) (μ : Heat.Volume g) : C.Adjoints where
  density := μ.d
  metric := P.degreeMetric
  starD i j a := (SymbolRules.adjoints hM μ.d (P.degreeMetric i) (P.degreeMetric j)
    (C.d i j a)).1.choose
  adjoint i j a := (SymbolRules.adjoints hM μ.d (P.degreeMetric i) (P.degreeMetric j)
    (C.d i j a)).1.choose_spec

def splitMap : T.E.sections →ₗ[ℂ] C.Total where
  toFun s j := ⟨fun x => (P.e j x).symm (T.identify x (s.val x) j), by
    apply (P.smooth j (fun x => (P.e j x).symm (T.identify x (s.val x) j))).mpr
    have er : readForm P.e j (fun x => (P.e j x).symm (T.identify x (s.val x) j)) =
        fun x => (T.identify x (s.val x) j).val :=
      funext fun x => congrArg Subtype.val (LinearEquiv.apply_symm_apply (P.e j x) _)
    rw [er]
    exact fun U ho X hx => (T.section_iff univ isOpen_univ _).mp s.property j U ho
      (subset_univ U) X hx⟩
  map_add' s t := by
    funext j
    apply Subtype.ext
    funext x
    simp
  map_smul' c s := by
    funext j
    apply Subtype.ext
    funext x
    simp

lemma split_eval (s : T.E.sections) (j : Fin (A.n+1)) (x : M) :
    P.e j x ((P.splitMap T s j).val x) = T.identify x (s.val x) j :=
  LinearEquiv.apply_symm_apply _ _

lemma split_read (s : T.E.sections) (j : Fin (A.n+1)) :
    readForm P.e j (P.splitMap T s j).val = T.part j.val s.val := by
  funext x
  rw [T.part_fin j]
  exact congrArg Subtype.val (P.split_eval T s j x)

lemma split_bij : Function.Bijective (P.splitMap T) := by
  constructor
  · intro s t e
    apply Subtype.ext
    funext x
    apply (T.identify x).injective
    funext j
    rw [← P.split_eval T s, ← P.split_eval T t,e]
  · intro u
    let s : Sec T.E := fun x => (T.identify x).symm (fun j => P.e j x ((u j).val x))
    have hs : T.E.SectionOn univ s := by
      apply (T.section_iff univ isOpen_univ _).mpr
      intro j
      simp only [s,LinearEquiv.apply_symm_apply]
      exact fun V ho _ X hx => (P.smooth j _).mp (u j).property V ho X hx
    refine ⟨⟨s,hs⟩,?_⟩
    funext j
    apply Subtype.ext
    funext x
    apply (P.e j x).injective
    rw [P.split_eval]
    exact congrFun (LinearEquiv.apply_symm_apply (T.identify x)
      (fun i => P.e i x ((u i).val x))) j

variable (J : Module.End ℂ T.E.sections)
  (hJ : ∀ s x, (J s).val x = T.G.gamma x (s.val x)) (p : Fin 2)

include hJ in
lemma eig_iff (s : T.E.sections) :
    s ∈ Module.End.eigenspace J ((-1 : ℂ)^p.val) ↔
    ∀ j : Fin (A.n+1), j.val % 2 ≠ p.val → P.splitMap T s j = 0 := by
  have eq (j : Fin (A.n+1)) :
      P.splitMap T (J s) j = (-1 : ℂ)^(j.val % 2) • P.splitMap T s j := by
    apply Subtype.ext
    funext x
    apply (P.e j x).injective
    rw [P.split_eval,hJ,T.parity,neg_one_pow_eq_pow_mod_two]
    change _ = P.e j x ((-1 : ℂ)^(j.val%2) • (P.splitMap T s j).val x)
    rw [map_smul,P.split_eval]
  rw [Module.End.mem_eigenspace_iff, ← (P.split_bij T).1.eq_iff,map_smul,funext_iff]
  simp only [eq,Pi.smul_apply]
  constructor
  · intro he j hj
    have ne : (-1 : ℂ)^(j.val%2) - (-1 : ℂ)^p.val ≠ 0 := by
      have hcases : (j.val%2 = 0 ∧ p.val = 1) ∨ (j.val%2 = 1 ∧ p.val = 0) := by omega
      rcases hcases with h|h <;> norm_num [h.1,h.2]
    by_contra hn
    exact ne (sub_eq_zero.mpr (smul_left_injective ℂ hn (he j)))
  · intro he j
    by_cases hj : j.val%2 = p.val
    · rw [hj]
    · rw [he j hj,smul_zero,smul_zero]

def restrict : Module.End.eigenspace J ((-1 : ℂ)^p.val) →ₗ[ℂ] C01_05.Forms C p where
  toFun s i := P.splitMap T s.val i.val
  map_add' s t := by funext i; exact congrFun (map_add (P.splitMap T) s.val t.val) i.val
  map_smul' c s := by funext i; exact congrFun (map_smul (P.splitMap T) c s.val) i.val

include hJ in
lemma extend_restrict (s : Module.End.eigenspace J ((-1 : ℂ)^p.val)) :
    C01_05.extend C p (P.restrict T J p s) = P.splitMap T s.val := by
  funext j
  unfold C01_05.extend
  split
  · rfl
  · exact ((P.eig_iff T J hJ p _).mp s.property j ‹_›).symm

include hJ in
lemma restrict_bij : Function.Bijective (P.restrict T J p) := by
  constructor
  · intro s t e
    apply Subtype.ext
    apply (P.split_bij T).1
    rw [← P.extend_restrict T J hJ p s, ← P.extend_restrict T J hJ p t,e]
  · intro f
    obtain ⟨s,hs⟩ := (P.split_bij T).2 (C01_05.extend C p f)
    have he : s ∈ Module.End.eigenspace J ((-1 : ℂ)^p.val) := by
      apply (P.eig_iff T J hJ p _).mpr
      intro j hj
      rw [hs,C01_05.extend,dite_eq_right hj]
    refine ⟨⟨s,he⟩,?_⟩
    funext i
    change P.splitMap T s i.val = f i
    rw [hs,C01_05.extend,dite_eq_left i.property]

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma test_ext {E : SmoothBundle M ℂ} {d : PositiveDensity M} (hM : Closed M)
    (ν : Sobolev.DensityMeasure d) (m : E.Metric) (u v : E.sections)
    (he : ∀ s, ip ν m s u = ip ν m s v) : u = v := by
  obtain ⟨R⟩ := Sobolev.Scale.partition_exists hM E
  apply sub_eq_zero.mp
  apply (C01_04.positivePair hM ν m R (u-v)).2
  have e : ip ν m u (u-v) = ip ν m v (u-v) := by
    rw [symmIP ν m u,symmIP ν m v,he]
  have hh := addIP hM ν m (u-v) v (u-v)
  rw [sub_add_cancel,e] at hh
  exact add_right_cancel (hh.symm.trans (zero_add _).symm)

variable (hM : Closed M) (hk : IsKahler A g)
  (hd : Represents H D (fun a => form A (gramH H h a)))
  (μ : Heat.Volume g) (hv : C05_02.Volume g μ.ν)

include hv hM in
lemma pair_int (i : Fin (A.n+1)) (s t : (C.B i).sections) :
    Integrable (fun x => (P.degreeMetric i).h x (s.val x) (t.val x)) μ.ν.μ := by
  let : CompactSpace M := hM.1
  let : IsFiniteMeasure μ.ν.μ := hv.1
  have hc := ((P.degreeMetric i).smooth univ isOpen_univ _ _ s.property t.property).continuousOn
  exact (continuousOn_univ.mp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma realize (i : Fin (A.n+1)) (u : BundleForm W i.val)
    (hu : SmoothForm u) (ha : Direct.anti A u) :
    ∃ s : (C.B i).sections, readForm P.e i s.val = u := by
  let f : Sec (C.B i) := fun x => (P.e i x).symm ⟨u x,ha x⟩
  have e : readForm P.e i f = u := by funext x; simp [readForm,f]
  exact ⟨⟨f,(P.smooth i f).mpr (e.symm ▸ hu)⟩,e⟩

lemma bi_inj {q : ℕ} {u v : BundleForm W q} (e : Direct.bi u = Direct.bi v) : u = v := by
  funext x
  apply AlternatingMap.ext
  intro z
  exact congrArg (fun f : BiForm W 0 q => f x z Fin.elim0) e

include hk hd hM in
lemma edge (i : Fin (A.n+1)) (a : i.val + 1 < A.n+1) (s : (C.B i).sections)
    (w : (C.B ⟨i.val+1,a⟩).sections) :
    let j : Fin (A.n+1) := ⟨i.val+1,a⟩
    let u := readForm P.e i s.val
    let v := readForm P.e j ((C.d i j rfl).act s).val
    let z := readForm P.e j w.val
    (∀ x b, orthonormal g x b → ∀ y, root • Direct.up A g D u x b y =
      root • (@id (W.fiber x) (v x y))) ∧
    ∃ t : (C.B i).sections,
      (∀ x b, orthonormal g x b → ∀ y, root • Direct.down g D z x b y =
        root • (@id (W.fiber x) (readForm P.e i t.val x y))) ∧
      ∀ L : ℂ →L[ℝ] ℝ, ∃ G, Transport.Matches g G ∧ P202.GreenData.IntegralZero G
        (fun x => L ((P.degreeMetric j).h x (((C.d i j rfl).act s).val x) (w.val x) -
          (P.degreeMetric i).h x (s.val x) (t.val x))) := by
  intro j u v z
  obtain ⟨v',hv',hu,hw⟩ := Direct.onForms hM A g hk H h D hd i.val u
    ((P.smooth i _).mp s.property) (fun x => (P.e i x (s.val x)).property)
  have ev : v' = v := bi_inj (Support.DolbeaultSquare.unique hv' (P.differential i j rfl s))
  subst v'
  refine ⟨hu,?_⟩
  obtain ⟨t,ht,ha,he,hint⟩ := hw z ((P.smooth j _).mp w.property)
    (fun x => (P.e j x (w.val x)).property)
  obtain ⟨r,hr⟩ := P.realize i t ht ha
  subst t
  refine ⟨r,he,?_⟩
  simp only [degreeMetric,put_pair]
  exact hint (onb g) (onb_spec g)

lemma read_ext {i : Fin (A.n+1)} {s t : (C.B i).sections}
    (he : ∀ x y, root • (@id (W.fiber x) (readForm P.e i s.val x y)) =
      root • (@id (W.fiber x) (readForm P.e i t.val x y))) : s = t := by
  apply Subtype.ext
  funext x
  apply (P.e i x).injective
  apply Subtype.ext
  apply AlternatingMap.ext
  intro y
  exact smul_right_injective (W.fiber x) root_ne (he x y)

include hk hd hM hv in
lemma lower (i : Fin (A.n+1)) (a : i.val + 1 < A.n+1)
    (w : (C.B ⟨i.val+1,a⟩).sections) :
    let j : Fin (A.n+1) := ⟨i.val+1,a⟩
    let t := ((P.adj hM μ).starD i j rfl).act w
    ∀ x b, orthonormal g x b → ∀ y, root • Direct.down g D (readForm P.e j w.val) x b y =
      root • (@id (W.fiber x) (readForm P.e i t.val x y)) := by
  intro j t
  obtain ⟨r,hr,_⟩ := (P.edge hM hk hd i a 0 w).2
  suffices e : t = r by rw [e]; exact hr
  apply test_ext hM μ.ν (P.degreeMetric i)
  intro s
  obtain ⟨r',hr',hi⟩ := (P.edge hM hk hd i a s w).2
  have er : r' = r := P.read_ext fun x y =>
    (hr' x _ (onb_spec g x) y).symm.trans (hr x _ (onb_spec g x) y)
  subst r'
  let u := (C.d i j rfl).act s
  refine (globalAdj hM μ.ν ((P.adj hM μ).adjoint i j rfl) s w).symm.trans ?_
  change Sobolev.l2Pair μ.ν (P.degreeMetric j) univ u.val w.val =
    Sobolev.l2Pair μ.ν (P.degreeMetric i) univ s.val r.val
  unfold Sobolev.l2Pair
  rw [Measure.restrict_univ, ← sub_eq_zero,
    ← integral_sub (P.pair_int hM μ hv j u w) (P.pair_int hM μ hv i s r)]
  have hz (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, (P.degreeMetric j).h x (u.val x) (w.val x) -
        (P.degreeMetric i).h x (s.val x) (r.val x) ∂μ.ν.μ) = 0 := by
    obtain ⟨G,hG,F,hF,h0⟩ := hi L
    have hint : Integrable (fun x => (P.degreeMetric j).h x (u.val x) (w.val x) -
        (P.degreeMetric i).h x (s.val x) (r.val x)) μ.ν.μ :=
      (P.pair_int hM μ hv j u w).sub (P.pair_int hM μ hv i s r)
    rw [← L.integral_comp_comm hint]
    rw [← hv.2 G hG F] at h0
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => (hF x).symm)).trans h0
  exact Complex.ext (hz Complex.reCLM) (hz Complex.imCLM)

def evaluate (x : M) (j : Fin (A.n+1)) (v : Fin j.val → Tangent M x) :
    T.E.fiber x →ₗ[ℂ] W.fiber x where
  toFun u := (T.identify x u j).val v
  map_add' u w := by simp
  map_smul' c u := by simp

def raising (s : T.E.sections) (j : Fin (A.n+1)) (x : M) (b : Frame M x)
    (v : Fin j.val → Tangent M x) : W.fiber x :=
  ∑ k, create g x (b k) (T.identify x (covD T.K.D s.val x (b k))) j.val v

lemma dirac_eval (s : T.E.sections) (j : Fin (A.n+1)) (x : M) (b : Frame M x)
    (hb : orthonormal g x b) (v : Fin j.val → Tangent M x) :
    T.part j.val (dirac T.K s.val) x v =
    root • raising T s j x b v +
      root • Direct.down g D (T.part (j.val+1) s.val) x b v := by
  rw [T.part_fin j]
  change evaluate T x j v (dirac T.K s.val x) = _
  rw [Support.CompatibleDirac.diracOrtho T.K s.val b hb, map_sum]
  unfold raising Direct.down
  rw [← smul_add,← sub_eq_add_neg,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he := T.action x (b k) (covD T.K.D s.val x (b k)) j.val v
  rw [T.connection univ isOpen_univ _ s.property x (mem_univ x)] at he
  unfold component at he
  rw [dite_eq_left j.isLt] at he
  exact he

include hk hd hM in
lemma incoming (s : T.E.sections) (j : Fin (A.n+1)) (x : M) (b : Frame M x)
    (hb : orthonormal g x b) (v : Fin j.val → Tangent M x) :
    root • raising T s j x b v =
    root • (@id (W.fiber x) (readForm P.e j
      (block C.d (prev j) j (P.splitMap T s (prev j))).val x v)) := by
  rcases j with ⟨_|k,hk'⟩
  · let z : Fin (A.n+1) := ⟨0,hk'⟩
    have hz : block C.d (prev z) z (P.splitMap T s (prev z)) = 0 := by
      rw [block,dite_eq_right (show ¬ (prev z).val + 1 = z.val by simp [z])]
      rfl
    rw [hz]
    have e : readForm P.e z (0 : (C.B z).sections).val x = 0 :=
      congrArg Subtype.val (map_zero (P.e z x))
    rw [e]
    simp [raising,create]
  · let i : Fin (A.n+1) := ⟨k,by omega⟩
    let j : Fin (A.n+1) := ⟨k+1,hk'⟩
    have he := (P.edge hM hk hd i hk' (P.splitMap T s i) 0).1 x b hb v
    rw [P.split_read] at he
    have er : raising T s j x b v = Direct.up A g D (T.part i.val s.val) x b v := by
      unfold raising Direct.up
      apply Finset.sum_congr rfl
      intro l _
      simp only [j,create]
      apply Finset.sum_congr rfl
      intro r _
      rw [T.connection univ isOpen_univ _ s.property x (mem_univ x)]
      rfl
    change root • raising T s j x b v = root • (@id (W.fiber x)
      (readForm P.e j (block C.d i j (P.splitMap T s i)).val x v))
    rw [er,block,dite_eq_left (show i.val+1 = j.val from rfl)]
    exact he

include hk hd hM hv in
lemma outgoing (s : T.E.sections) (j : Fin (A.n+1)) (x : M) (b : Frame M x)
    (hb : orthonormal g x b) (v : Fin j.val → Tangent M x) :
    root • Direct.down g D (T.part (j.val+1) s.val) x b v =
    root • (@id (W.fiber x) (readForm P.e j
      (C.adjointBlock (P.adj hM μ) j (nextDeg j) (P.splitMap T s (nextDeg j))).val x v)) := by
  by_cases a : j.val + 1 < A.n+1
  · let k : Fin (A.n+1) := ⟨j.val+1,a⟩
    have he := P.lower hM hk hd μ hv j a (P.splitMap T s k) x b hb v
    rw [P.split_read T s k] at he
    rw [nextDeg,dite_eq_left a,FirstOrderComplex.adjointBlock,dite_eq_left (show j.val+1 = k.val from rfl)]
    exact he
  · have hz (l : Fin M.dim) :
        Direct.deriv g D (T.part (j.val+1) s.val) x (b l) (Matrix.vecCons (b l) v) = 0 := by
      exact (T.connection univ isOpen_univ _ s.property x (mem_univ x) (b l)
        (j.val+1) (Matrix.vecCons (b l) v)).symm.trans (by simp [component,a])
    simp [Direct.down,hz,nextDeg,a,FirstOrderComplex.adjointBlock,readForm,LinearMap.zero_apply]

include hk hd hM hv in
lemma component_eq (s : T.E.sections) (j : Fin (A.n+1)) (x : M)
    (v : Fin j.val → Tangent M x) :
    T.part j.val (dirac T.K s.val) x v =
    root • (@id (W.fiber x) (readForm P.e j
      (C.parityOperator (P.adj hM μ) (P.splitMap T s) j).val x v)) := by
  rw [dirac_eval T s j x _ (onb_spec g x),P.incoming T hM hk hd s j x _ (onb_spec g x),
    P.outgoing T hM hk hd μ hv s j x _ (onb_spec g x),← smul_add]
  simp [FirstOrderComplex.parityOperator, readForm]

include hk hd hM hv in
lemma total_zero (s : T.E.sections) :
    dirac T.K s.val = 0 ↔ C.parityOperator (P.adj hM μ) (P.splitMap T s) = 0 := by
  constructor
  · intro hz
    funext j
    apply P.read_ext
    intro x v
    rw [← P.component_eq T hM hk hd μ hv s j x v,hz,T.part_fin j]
    simp [readForm]
  · intro hz
    funext x
    apply (T.identify x).injective
    rw [Pi.zero_apply,map_zero]
    funext j
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    change (T.identify x (dirac T.K s.val x) j).val v = _
    rw [← T.part_fin j,P.component_eq T hM hk hd μ hv s j x v,hz]
    simp [readForm]

lemma parity_zero (B : C.Adjoints) (f : C01_05.Forms C p) :
    C.parityOperator B (C01_05.extend C p f) = 0 ↔ C01_05.D C B p (1-p) f = 0 := by
  constructor
  · intro hz
    funext j
    exact congrFun hz j.val
  · intro hz
    funext j
    by_cases hj : j.val % 2 = (1-p).val
    · exact congrFun hz ⟨j,hj⟩
    have hp : j.val % 2 = p.val := by
      fin_cases p <;> norm_num at hj ⊢ <;> omega
    let u := C01_05.extend C p f
    change block C.d (prev j) j (u (prev j)) +
      C.adjointBlock B j (nextDeg j) (u (nextDeg j)) = 0
    have e₁ : block C.d (prev j) j (u (prev j)) = 0 := by
      unfold block
      split
      · rw [show u (prev j) = 0 from dite_eq_right (by omega),map_zero]
      · rfl
    rw [e₁,zero_add]
    unfold FirstOrderComplex.adjointBlock
    split
    · rw [show u (nextDeg j) = 0 from dite_eq_right (by omega),map_zero]
    · rfl

end Presentation

theorem chiralComparison : chiralResult := by
  intro M hM A g hk W H h D _ hd T μ hv C _ P
  refine ⟨P.adj hM μ,rfl,P.metric_eq,?_⟩
  intro J hJ p
  refine ⟨LinearEquiv.ofBijective (P.restrict T J p) (P.restrict_bij T J hJ p),?_⟩
  intro s
  rw [P.total_zero T hM hk hd μ hv s.val,← P.extend_restrict T J hJ p s]
  exact Presentation.parity_zero p (P.adj hM μ) (P.restrict T J p s)

end IndexGeometry.GEO12.D01_10

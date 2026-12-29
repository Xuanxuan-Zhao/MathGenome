import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CubicalRigidity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerFlatMetric
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_TOP_DEGREE
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Combination

noncomputable section
open TopologicalSpace Set A056.PolyhedralOperations
namespace A056.CubicalRigidity
variable {N k : ℕ} {δ : ℝ}

theorem vertices : Spec.vertices := by
  intro N δ _ A hs
  refine ⟨?_, currentBoundary_degreeZero _⟩
  have ht := ((support_any A).2.2 _).mpr hs
  refine (AddSubgroup.closure_le (cubicalGroup N δ 0)).mpr ?_ ht
  rintro T ⟨x, ⟨k,hk,z,a,hx⟩, he⟩
  obtain rfl : k = 0 := by omega
  have ex : x = gridVertex δ z := by
    ext i
    simpa using hx i
  have hm : pointCurrent x ∈ cubicalGroup N δ 0 := by
    apply AddSubgroup.subset_closure
    exact ⟨z,a,congrArg pointCurrent ex⟩
  rcases he with rfl | rfl
  · exact hm
  · exact neg_mem hm

def cube (k : ℕ) (δ : ℝ) : Set (E k) := {x | ∀ i, x i ∈ Icc 0 δ}

theorem full (h : 0 < δ) : FullPolytope (cube k δ) := by
  constructor
  · let L := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap
    let S := univ.pi (fun _ : Fin k => ({0,δ} : Set ℝ))
    have hs : S.Finite := Set.Finite.pi fun _ => by simp
    refine ⟨L '' S, hs.image _, ?_⟩
    rw [← L.image_convexHull]
    unfold S
    simp only [convexHull_pi,convexHull_pair,segment_eq_Icc h.le]
    ext x
    constructor
    · exact fun hx => ⟨x.ofLp, fun i _ => hx i, rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact hy i trivial
  · let c : E k := WithLp.toLp 2 fun _ => δ/2
    refine ⟨c,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ/2,by positivity,?_⟩)⟩
    intro x hx i
    have ht := (PiLp.dist_apply_le x c i).trans_lt (Metric.mem_ball.mp hx)
    change dist (x i) (δ/2) < δ/2 at ht
    rw [Real.dist_eq,abs_lt] at ht
    constructor <;> linarith

def chart (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : E k →ᵃⁱ[ℝ] E N :=
  (AffineIsometryEquiv.constVAdd ℝ (E N) (gridVertex δ z)).toAffineIsometry.comp
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ a).toAffineIsometry

theorem chartImage (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    chart δ z a '' cube k δ = gridFace δ z a := by
  have onAxis (x : E k) (j : Fin k) :
      chart δ z a x (a j) = gridVertex δ z (a j) + x j := by
    change gridVertex δ z (a j) + Function.extend a x.ofLp 0 (a j) = _
    rw [a.injective.extend_apply]
  have offAxis (x : E k) (i : Fin N) (hi : i ∉ range a) :
      chart δ z a x i = gridVertex δ z i := by
    change gridVertex δ z i + LinearIsometry.piLpExtendByZero 2 ℝ ℝ a x i = _
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi,add_zero]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    split
    · next hi =>
        obtain ⟨j,rfl⟩ := hi
        rw [onAxis]
        exact ⟨le_add_of_nonneg_right (hx j).1,add_le_add_right (hx j).2 _⟩
    · exact offAxis _ _ ‹_›
  · intro hy
    let x : E k := WithLp.toLp 2 fun j => y (a j) - gridVertex δ z (a j)
    refine ⟨x,fun j => ?_,?_⟩
    · have hh := hy (a j)
      rw [ite_eq_left (mem_range_self j)] at hh
      exact ⟨sub_nonneg.mpr hh.1,sub_le_iff_le_add'.mpr hh.2⟩
    ext i
    have hh := hy i
    split at hh
    · next hi =>
        obtain ⟨j,rfl⟩ := hi
        rw [onAxis]
        exact add_sub_cancel _ _
    · exact (offAxis _ _ ‹_›).trans hh.symm

theorem facePiece (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    ∃ p : Piece N k, p.cell = gridFace δ z a ∧ p.act = gridFaceCurrent δ z k a := by
  let p : Piece N k := ⟨chart δ z a,cube k δ,full h⟩
  refine ⟨p, chartImage z a, ?_⟩
  cases k with
  | zero =>
    apply point_eq
    rw [show p.cell = gridFace δ z a from chartImage z a]
    ext x
    simp [gridFace,Set.mem_singleton_iff,← PiLp.ext_iff]
  | succ k =>
    have hf : p.frame = fun i => EuclideanSpace.basisFun (Fin N) ℝ (a i) := by
      funext i
      simp only [Piece.frame, EuclideanSpace.basisFun_apply]
      exact LinearIsometry.piLpExtendByZero_apply_single (p := 2) (𝕜 := ℝ) a i (1 : ℝ)
    change constantCurrent ((H _).restrict p.cell) (frameVector p.frame) = _
    rw [hf,show p.cell = gridFace δ z a from chartImage z a]
    rfl

theorem center_mem (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    center δ z a ∈ gridFace δ z a := by
  intro i
  simp only [center,WithLp.ofLp_toLp]
  split <;> simp_all only [mem_Icc,add_zero]; constructor <;> linarith

theorem gap (h : 0 < δ) {i j : ℤ} (lt : i < j) :
    (i : ℝ) * δ + δ ≤ j * δ := by
  have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  simpa [add_mul] using mul_le_mul_of_nonneg_right he h.le

/-- The open box of radius δ/2 in each coordinate meets the skeleton exactly along the open face. -/
def tube (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : Opens (E N) :=
  ⟨{x | ∀ i, dist (x i) (center δ z a i) < δ/2},by
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((PiLp.continuous_apply 2 _ i).dist continuous_const) continuous_const⟩

theorem tube_meet (h : 0 < δ) {z w : Fin N → ℤ} {a b : Fin k ↪ Fin N}
    {x : E N} (hx : x ∈ tube δ z a) (hy : x ∈ gridFace δ w b) :
    gridFace δ w b = gridFace δ z a := by
  have near : ∀ i, dist (x i) (center δ z a i) < δ/2 := hx
  simp only [center,WithLp.ofLp_toLp,Real.dist_eq,abs_lt,gridVertex] at near
  have inc : range a ⊆ range b := by
    intro i hi
    have hn := near i
    rw [ite_eq_left hi] at hn
    by_contra hb
    have he := hy i
    rw [ite_eq_right hb] at he
    change x i = (w i : ℝ) * δ at he
    rcases le_or_gt (w i) (z i) with hl|hl
    · have hl' : (w i : ℝ) ≤ z i := by exact_mod_cast hl
      linarith [mul_le_mul_of_nonneg_right hl' h.le]
    · linarith [gap h hl]
  have er := Set.eq_of_subset_of_ncard_le inc (by
    rw [ncard_range_of_injective a.injective,ncard_range_of_injective b.injective])
  have ew : w = z := by
    funext i
    have hn := near i
    have he := hy i
    simp only [← er,gridVertex,WithLp.ofLp_toLp,mem_Icc] at he
    by_cases hi : i ∈ range a
    · rw [ite_eq_left hi] at hn he
      rcases lt_trichotomy (w i) (z i) with hl|hl|hl
      · linarith [gap h hl]
      · exact hl
      · linarith [gap h hl]
    · rw [ite_eq_right hi] at hn he
      rcases lt_trichotomy (w i) (z i) with hl|hl|hl
      · linarith [gap h hl]
      · exact hl
      · linarith [gap h hl]
  simp only [gridFace,ew,er]

theorem separated (h : 0 < δ) {z w : Fin N → ℤ} {a b : Fin k ↪ Fin N}
    {x : E N} (hx : x ∈ Metric.ball (center δ z a) (δ/2)) (hy : x ∈ gridFace δ w b) :
    gridFace δ w b = gridFace δ z a := by
  have near (i : Fin N) := (PiLp.dist_apply_le x (center δ z a) i).trans_lt (Metric.mem_ball.mp hx)
  exact tube_meet h near hy

theorem tests : Spec.tests := by
  intro N k δ h z a r hr
  obtain ⟨p,hp,ep⟩ := facePiece h z a
  let V : Opens (E N) := ⟨Metric.ball (center δ z a) (min r (δ/2)), Metric.isOpen_ball⟩
  have hm : center δ z a ∈ p.cell := hp.symm ▸ center_mem h z a
  obtain ⟨α,ha,hn⟩ := recover (fun _ : Unit => p) () V
    ⟨_,Metric.mem_ball_self (lt_min hr (by positivity)),hm⟩ (by simp)
  refine ⟨α,ha.trans (Metric.ball_subset_ball (min_le_left _ _)),?_,?_⟩
  · rw [← ep]
    simpa using hn (fun _ => 1)
  intro w b ne
  obtain ⟨q,hq,eq⟩ := facePiece h w b
  have hd : Disjoint (V : Set (E N)) (gridFace δ w b) := by
    exact Set.disjoint_left.mpr fun _ hx hy => ne (separated h
      (Metric.ball_subset_ball (min_le_right r _) hx) hy)
  rw [← eq]
  exact ⟨hd.mono_left ha,q.off (V := V) (hq.symm ▸ hd) α ha⟩

abbrev Index (N k : ℕ) := (Fin N → ℤ) × (Fin k ↪ Fin N)
def face (δ : ℝ) (u : Index N k) := gridFace δ u.1 u.2
def gen (δ : ℝ) (u : Index N k) := gridFaceCurrent δ u.1 k u.2

theorem same (h : 0 < δ) {u v : Index N k} (e : face δ u = face δ v) :
    gen δ u = gen δ v ∨ gen δ u = - gen δ v := by
  obtain ⟨p,hp,ep⟩ := facePiece h u.1 u.2
  obtain ⟨q,hq,eq⟩ := facePiece h v.1 v.2
  unfold gen
  rw [← ep,← eq]
  exact orientation p q (hp.trans (e.trans hq.symm))

def Detect (δ : ℝ) (u : Index N k) (α : Test N k) : Prop :=
  gen δ u α = 1 ∧ ∀ v, face δ v ≠ face δ u → gen δ v α = 0

theorem integral_eval (h : 0 < δ) {u : Index N k} {α : Test N k} (ha : Detect δ u α)
    {T : Chain N k} (ht : T ∈ cubicalGroup N δ k) : ∃ n : ℤ, T α = n := by
  induction ht using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨z,a,rfl⟩ := ht
    let v : Index N k := (z,a)
    change ∃ n : ℤ, gen δ v α = n
    by_cases he : face δ v = face δ u
    · rcases same h he with e|e
      · exact ⟨1,by rw [e,ha.1,Int.cast_one]⟩
      · exact ⟨-1,by simp [e,ha.1]⟩
    exact ⟨0,by rw [ha.2 v he,Int.cast_zero]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨n+m,by simp [hn,hm]⟩
  | neg x _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨-n,by simp [hn]⟩

theorem finite_span {T : Chain N k} (ht : T ∈ cubicalGroup N δ k) :
    ∃ s : Finset (Index N k), ∀ β : Test N k, (∀ v ∈ s, gen δ v β = 0) → T β = 0 := by
  classical
  induction ht using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨z,a,rfl⟩ := ht
    exact ⟨{(z,a)},fun β hb => hb _ (Finset.mem_singleton_self _)⟩
  | zero => exact ⟨∅,fun _ _ => rfl⟩
  | add x y _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    refine ⟨s ∪ t,fun β hb => ?_⟩
    simp [hs β (fun v hv => hb v (Finset.mem_union_left _ hv)),
      ht β (fun v hv => hb v (Finset.mem_union_right _ hv))]
  | neg x _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,fun β hb => by simp [hs β hb]⟩

/-- Remove generators from a finite spanning family by subtracting a multiple of the corresponding test. This also kills every reordering of that face. -/
theorem detects_zero (h : 0 < δ) {T : Chain N k} (ht : T ∈ cubicalGroup N δ k)
    (hz : ∀ u : Index N k, ∃ α, Detect δ u α ∧ T α = 0) : T = 0 := by
  classical
  obtain ⟨s,hs⟩ := finite_span ht
  induction s using Finset.induction_on with
  | empty => exact ContinuousLinearMap.ext fun β => hs β (by simp)
  | @insert u s _ ih =>
    apply ih
    intro β hb
    obtain ⟨α,ha,he⟩ := hz u
    have eq : ∀ v ∈ insert u s, gen δ v (β - gen δ u β • α) = 0 := by
      intro v hv
      rw [map_sub,map_smul,smul_eq_mul]
      by_cases ev : face δ v = face δ u
      · rcases same h ev with e|e <;> simp [e,ha.1]
      have nv : v ≠ u := fun e => ev (e ▸ rfl)
      rw [hb v ((Finset.mem_insert.mp hv).resolve_left nv),ha.2 v ev,mul_zero,sub_zero]
    simpa [he] using hs _ eq

theorem finite_near (h : 0 < δ) {K : Set (E N)} (hk : IsChainBox K) :
    {u : Index N k | (Metric.ball (center δ u.1 u.2) δ ∩ K).Nonempty}.Finite := by
  classical
  obtain ⟨a,b,_,rfl⟩ := hk
  let S := fun i => Icc ⌊(a i - 2*δ)/δ⌋ ⌈(b i + δ)/δ⌉
  refine ((Set.Finite.pi (t := S) (fun i => finite_Icc _ _)).prod
    (finite_univ (α := Fin k ↪ Fin N))).subset ?_
  rintro ⟨z,u⟩ ⟨x,hx,hk⟩
  refine ⟨fun i _ => ?_,trivial⟩
  have hn := (PiLp.dist_apply_le x (center δ z u) i).trans_lt (Metric.mem_ball.mp hx)
  simp only [center,gridVertex,WithLp.ofLp_toLp,Real.dist_eq,abs_lt] at hn
  have hi : x i ∈ Icc (a i) (b i) := hk i
  have hl : (a i - 2*δ)/δ ≤ (z i : ℝ) := by
    rw [div_le_iff₀ h]
    split at hn <;> linarith [hi.1]
  have hu : (z i : ℝ) ≤ (b i + δ)/δ := by
    rw [le_div_iff₀ h]
    split at hn <;> linarith [hi.2]
  exact ⟨Int.cast_le.mp ((Int.floor_le _).trans hl),Int.cast_le.mp (hu.trans (Int.le_ceil _))⟩

theorem off_box {K : Set (E N)} (A : PolyhedralChain N k) (hs : currentSupport A.val ⊆ K)
    {V : Opens (E N)} (hd : Disjoint (V : Set (E N)) K) : currentVanishesOn A.val V := by
  obtain ⟨ι,_,p,n,hp,_,he⟩ := decompose (((support_any A).2.2 K).mpr hs)
  intro α ha
  rw [he,sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_apply,(p i).off (V := V) (hd.mono_right (hp i)) α ha,smul_zero]

open Filter IntegerFlatMetric in
theorem stabilization : Spec.stabilization := by
  intro N k δ h _ K hk A hc hs hC
  classical
  have ht (u : Index N k) : ∃ α, Detect δ u α ∧
      tsupport α ⊆ Metric.ball (center δ u.1 u.2) δ := by
    obtain ⟨α,ha,h1,h0⟩ := tests h u.1 u.2 δ h
    exact ⟨α,⟨h1,fun v hv => (h0 v.1 v.2 hv).2⟩,ha⟩
  choose α ha hb using ht
  let S := {u : Index N k | (Metric.ball (center δ u.1 u.2) δ ∩ K).Nonempty}
  have ev : ∀ᶠ l : ℕ in atTop, ∀ u ∈ S, ∀ i ≥ l, (A i - A l).val (α u) = 0 := by
    apply (eventually_all_finite (finite_near h hk)).mpr
    intro u _
    have hp := testBound_nonneg (α u)
    obtain ⟨m,hm⟩ := hC (1 / (testBound (α u) + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop m] with l hl i hi
    obtain ⟨n,hn⟩ := integral_eval h (ha u)
      (sub_mem (hc i) (hc l) : (A i - A l).val ∈ cubicalGroup N δ k)
    change (A i - A l).val (α u) = (n : ℝ) at hn
    have he := estimate (A i - A l) (α u)
    have hh := (lt_div_iff₀ (by positivity : 0 < testBound (α u) + 1)).mp
      (hm i (hl.trans hi) l hl)
    have hr : |(n : ℝ)| < 1 := by
      rw [hn] at he
      linarith [ENNReal.toReal_nonneg (a := polyhedralFlat (A i - A l))]
    have hn' : |n| < 1 := by exact_mod_cast hr
    rw [abs_lt] at hn'
    rw [hn,show n = 0 by omega,Int.cast_zero]
  obtain ⟨l,hl⟩ := ev.exists
  refine ⟨l,fun i hi => sub_eq_zero.mp (Subtype.ext ?_)⟩
  apply detects_zero h (sub_mem (hc i) (hc l))
  intro u
  refine ⟨α u,ha u,?_⟩
  by_cases hu : u ∈ S
  · exact hl u hu i hi
  let V : Opens (E N) := ⟨Metric.ball (center δ u.1 u.2) δ, Metric.isOpen_ball⟩
  have hd : Disjoint (V : Set (E N)) K := Set.disjoint_left.mpr fun x hx hy => hu ⟨x,hx,hy⟩
  have hz (j) := off_box (A j) (hs j) (V := V) hd (α u) (hb u)
  change (A i).val (α u) - (A l).val (α u) = 0
  rw [hz,hz,sub_zero]

open MeasureTheory in
theorem lower_null (h : 0 < δ) :
    (H k) (gridSkeleton N δ ((k : ℤ)-1)) = 0 := by
  let S := ⋃ j : Fin k, ⋃ z : Fin N → ℤ, ⋃ a : Fin j.val ↪ Fin N, gridFace δ z a
  have hs : gridSkeleton N δ ((k : ℤ)-1) ⊆ S := by
    rintro x ⟨j,hj,z,a,hx⟩
    exact mem_iUnion.mpr ⟨⟨j,by omega⟩,mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨a,hx⟩⟩⟩
  apply measure_mono_null hs
  refine measure_iUnion_null fun j => measure_iUnion_null fun z => measure_iUnion_null fun a => ?_
  obtain ⟨p,hp,_⟩ := facePiece h z a
  rw [← hp]
  apply Refinement.null
  · exact (Refinement.support p.chart p.full).1.1.convex
  · rw [p.dim]
    exact j.isLt

theorem lower_zero (h : 0 < δ) (A : PolyhedralChain N k)
    (hs : currentSupport A.val ⊆ gridSkeleton N δ ((k : ℤ)-1)) : A = 0 := by
  obtain ⟨ι,_,p,n,hp,hd,he⟩ := decompose (((support_any A).2.2 _).mpr hs)
  apply (IntegerFlatMetric.flat_zero_iff A).mp
  apply le_bot_iff.mp
  apply (IntegerFlatMetric.flat_le_mass A).trans
  unfold polyhedralMass
  rw [he,mass p n hd]
  exact le_of_eq (Finset.sum_eq_zero fun i _ => by
    rw [MeasureTheory.measure_mono_null (hp i) (lower_null h),mul_zero])

theorem finite_cells (h : 0 < δ) (A : PolyhedralChain N k) :
    {u : Index N k | (face δ u ∩ currentSupport A.val).Nonempty}.Finite := by
  classical
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (support_any A).1.isBounded
  let I := Icc ⌊(-R-δ)/δ⌋ ⌈R/δ⌉
  refine ((Set.Finite.pi (t := fun _ : Fin N => I) (fun i => finite_Icc _ _)).prod
    (finite_univ (α := Fin k ↪ Fin N))).subset ?_
  rintro ⟨z,u⟩ ⟨x,hx,hk⟩
  refine ⟨fun i _ => ?_,trivial⟩
  have hn := (PiLp.norm_apply_le x i).trans (hR x hk)
  rw [Real.norm_eq_abs,abs_le] at hn
  have hi := hx i
  simp only [gridVertex,WithLp.ofLp_toLp,mem_Icc] at hi
  have hl : (-R-δ)/δ ≤ (z i : ℝ) := by
    rw [div_le_iff₀ h]
    split at hi <;> linarith
  have hu : (z i : ℝ) ≤ R/δ := by
    rw [le_div_iff₀ h]
    split at hi <;> linarith
  exact ⟨Int.cast_le.mp ((Int.floor_le _).trans hl),Int.cast_le.mp (hu.trans (Int.le_ceil _))⟩

def LocalCoefficients (δ : ℝ) (A : PolyhedralChain N k) : Prop :=
  ∀ u : Index N k, ∃ n : ℤ, ∀ x ∈ face δ u, x ∉ gridSkeleton N δ ((k : ℤ)-1) →
    ∃ V : Opens (E N), x ∈ V ∧
      (∀ v : Index N k, face δ v ≠ face δ u → Disjoint (V : Set (E N)) (face δ v)) ∧
      currentVanishesOn (A.val - n • gen δ u) V

/-- Choose one orientation per geometric face meeting the compact support. Subtracting the prescribed finite sum leaves a chain on the lower skeleton. -/
theorem assemble (h : 0 < δ) (A : PolyhedralChain N k)
    (hs : currentSupport A.val ⊆ gridSkeleton N δ k) (hl : LocalCoefficients δ A) :
    IsCubical δ A := by
  classical
  let S := {u : Index N k | (face δ u ∩ currentSupport A.val).Nonempty}
  let D := face δ '' S
  have hf : D.Finite := (finite_cells h A).image _
  let _ := hf.fintype
  have rep (i : D) : ∃ u : Index N k, face δ u = i.val := by
    obtain ⟨u,_,hu⟩ := i.property
    exact ⟨u,hu⟩
  choose u hu using rep
  choose n hn using hl
  have pieces (i : D) : ∃ p : Piece N k, p.cell = i.val ∧ p.act = gen δ (u i) := by
    obtain ⟨p,hp,ep⟩ := facePiece h (u i).1 (u i).2
    exact ⟨p,hp.trans (hu i),ep⟩
  choose p hp ep using pieces
  let T : Chain N k := ∑ i : D, n (u i) • (p i).act
  have ht : T ∈ polyhedralIn univ k := AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ ((p i).mem (subset_univ _)) _
  have hc : T ∈ cubicalGroup N δ k := by
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    rw [ep]
    exact AddSubgroup.subset_closure ⟨(u i).1,(u i).2,rfl⟩
  let B : PolyhedralChain N k := ⟨T,ht⟩
  suffices A - B = 0 by
    rw [sub_eq_zero.mp this]
    exact hc
  apply lower_zero h
  intro x hx
  by_contra hx'
  have mem : ∃ i : D, x ∈ i.val := by
    by_contra! hout
    have hnot : x ∉ currentSupport A.val := by
      intro hxa
      obtain ⟨j,hj,z,a,hm⟩ := hs hxa
      have he : j = k := by
        by_contra hne
        exact hx' ⟨j,by omega,z,a,hm⟩
      subst j
      exact hout ⟨_,mem_image_of_mem (face δ) (show (z,a) ∈ S from ⟨x,hm,hxa⟩)⟩ hm
    have hcl : IsClosed (⋃ i : D, (p i).cell) := isClosed_iUnion_of_finite fun i =>
      (p i).compact.isClosed
    let V : Opens (E N) := ⟨(currentSupport A.val ∪ ⋃ i : D, (p i).cell)ᶜ,
      ((support_any A).1.isClosed.union hcl).isOpen_compl⟩
    have hv : x ∈ V := by
      change x ∉ currentSupport A.val ∪ ⋃ i : D, (p i).cell
      simp [hnot,hp]
      exact fun i hi => hout ⟨i,hi⟩
    apply hx.2 V hv
    intro α ha
    change A.val α - T α = 0
    have hd : Disjoint (V : Set (E N)) (currentSupport A.val) :=
      Set.disjoint_left.mpr fun _ hv' hm => hv' (Or.inl hm)
    rw [off_box A (Subset.rfl) (V := V) hd α ha]
    unfold T
    rw [sum_apply,Finset.sum_eq_zero,sub_zero]
    intro i _
    have hd' : Disjoint (V : Set (E N)) (p i).cell :=
      Set.disjoint_left.mpr fun _ hv' hm => hv' (Or.inr (mem_iUnion.mpr ⟨i,hm⟩))
    rw [smul_apply,(p i).off (V := V) hd' α ha,smul_zero]
  obtain ⟨i,hi⟩ := mem
  obtain ⟨V,hv,hd,he⟩ := hn (u i) x (by rw [hu]; exact hi) hx'
  apply hx.2 V hv
  intro α ha
  change A.val α - T α = 0
  unfold T
  rw [sum_apply,Finset.sum_eq_single i]
  · rw [ep]
    exact he α ha
  · intro j _ hji
    have hd' := hd (u j) (by rw [hu,hu]; exact fun e => hji (Subtype.ext e))
    rw [hu,← hp] at hd'
    rw [smul_apply,(p j).off (V := V) hd' α ha,smul_zero]
  · simp

theorem endpoint_lower {z : Fin N → ℤ} {a : Fin (k+1) ↪ Fin N} {x : E N}
    (hx : x ∈ gridFace δ z a) (j : Fin (k+1)) (t : ℤ) (he : x (a j) = t * δ) :
    x ∈ gridSkeleton N δ (((k+1 : ℕ) : ℤ)-1) := by
  let b : Fin k ↪ Fin N := ⟨a ∘ j.succAbove,a.injective.comp Fin.succAbove_right_injective⟩
  refine ⟨k,by omega,Function.update z (a j) t,b,?_⟩
  intro i
  by_cases hi : i = a j
  · subst i
    have hn : a j ∉ range b := by
      rintro ⟨l,hl⟩
      exact Fin.succAbove_ne j l (a.injective hl)
    simp [hn,gridVertex,he]
  have iff : i ∈ range b ↔ i ∈ range a := by
    change i ∈ range (a ∘ j.succAbove) ↔ _
    rw [Set.range_comp,Fin.range_succAbove]
    exact ⟨fun ⟨l,_,hl⟩ => ⟨l,hl⟩,fun ⟨l,hl⟩ => ⟨l,fun e => hi (hl.symm.trans
      (congrArg a (show l = j from e))),hl⟩⟩
  simpa only [iff,gridVertex,WithLp.ofLp_toLp,Function.update_of_ne hi] using hx i

theorem tube_mem (h : 0 < δ) {z : Fin N → ℤ} {a : Fin k ↪ Fin N} {x : E N}
    (hx : x ∈ gridFace δ z a) (hl : x ∉ gridSkeleton N δ ((k : ℤ)-1)) :
    x ∈ tube δ z a := by
  intro i
  have hi := hx i
  simp only [center,WithLp.ofLp_toLp,Real.dist_eq,abs_lt]
  split at hi
  · next hr =>
      rw [ite_eq_left hr]
      obtain ⟨j,rfl⟩ := hr
      cases k with
      | zero => exact Fin.elim0 j
      | succ k =>
        have lo := hi.1.lt_of_ne (fun e => hl (endpoint_lower hx j (z (a j)) e.symm))
        have up := hi.2.lt_of_ne (fun e => hl (endpoint_lower hx j (z (a j)+1)
          (by simpa [gridVertex,add_mul] using e)))
        constructor <;> linarith
  · next hr =>
      rw [ite_eq_right hr,hi]
      constructor <;> linarith

theorem tube_lower (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    Disjoint (tube δ z a : Set (E N)) (gridSkeleton N δ ((k : ℤ)-1)) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨l,hl,w,b,hy⟩
  have inc : range a ⊆ range b := by
    intro i hi
    have hn : dist (x i) (center δ z a i) < δ/2 := hx i
    simp only [center,gridVertex,WithLp.ofLp_toLp,ite_eq_left hi,Real.dist_eq,abs_lt] at hn
    by_contra hb
    have he := hy i
    rw [ite_eq_right hb] at he
    change x i = (w i : ℝ) * δ at he
    rcases le_or_gt (w i) (z i) with hw|hw
    · have hw' : (w i : ℝ) ≤ z i := by exact_mod_cast hw
      linarith [mul_le_mul_of_nonneg_right hw' h.le]
    · linarith [gap h hw]
  have hh := Set.ncard_le_ncard inc
  rw [ncard_range_of_injective a.injective,ncard_range_of_injective b.injective,
    Nat.card_fin,Nat.card_fin] at hh
  omega

theorem assemble_tubes (h : 0 < δ) (A : PolyhedralChain N k)
    (hs : currentSupport A.val ⊆ gridSkeleton N δ k)
    (hl : ∀ (z : Fin N → ℤ) (a : Fin k ↪ Fin N), ∃ n : ℤ,
      currentVanishesOn (A.val - n • gridFaceCurrent δ z k a) (tube δ z a)) :
    IsCubical δ A := by
  apply assemble h A hs
  rintro ⟨z,a⟩
  obtain ⟨n,hn⟩ := hl z a
  refine ⟨n,fun x hx he => ⟨tube δ z a,tube_mem h hx he,?_,hn⟩⟩
  exact fun v hv => Set.disjoint_left.mpr fun _ hm hy => hv (tube_meet h hm hy)

theorem tube_support (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    (tube δ z a : Set (E N)) ∩ gridSkeleton N δ k ⊆ gridFace δ z a := by
  rintro x ⟨hx,j,hj,w,b,hy⟩
  have he : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (tube_lower h z a) hx ⟨j,by omega,w,b,hy⟩
  subst j
  rw [← tube_meet h hx hy]
  exact hy

theorem tube_boundary (h : 0 < δ) (A : PolyhedralChain N k)
    (hs : currentSupport (currentBoundary A.val) ⊆ gridSkeleton N δ ((k : ℤ)-1))
    (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    currentVanishesOn (currentBoundary A.val) (tube δ z a) := by
  cases k with
  | zero =>
    rw [currentBoundary_degreeZero]
    exact fun _ _ => rfl
  | succ k =>
    let B : PolyhedralChain N (((k+1 : ℕ) : ℤ)-1) :=
      ⟨currentBoundary A.val,PolyhedralOperations.boundary A.property⟩
    have aux (m : ℤ) (T : PolyhedralChain N m)
        (ht : currentSupport T.val ⊆ gridSkeleton N δ ((↑(k+1 : ℕ) : ℤ)-1)) :
        currentVanishesOn T.val (tube δ z a) := by
      cases m with
      | negSucc l =>
        have : Subsingleton (Current (⊤ : Opens (E N)) (Int.negSucc l)) :=
          current_outside (Or.inl (by omega))
        rw [Subsingleton.elim T.val 0]
        exact fun _ _ => rfl
      | ofNat l => exact off_box (k := l) T ht (tube_lower h z a)
    exact aux _ B hs

/-- A segment from a point in the patch to any point of the convex cell starts in the chart plane, so its entire line lies in that plane. -/
theorem plane_of_local {V : Opens (E N)} {S : Set (E N)} (f : E k →ᵃⁱ[ℝ] E N)
    (hc : Convex ℝ S) (hm : ((V : Set (E N)) ∩ S).Nonempty)
    (hs : (V : Set (E N)) ∩ S ⊆ range f) : S ⊆ range f := by
  obtain ⟨x,hv,hx⟩ := hm
  intro y hy
  have hcl : x ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨w,hw,hseg⟩ := mem_closure_iff.mp hcl V V.isOpen hv
  obtain ⟨u,hu⟩ := hs ⟨hv,hx⟩
  obtain ⟨v,hv'⟩ := hs ⟨hw,hc.openSegment_subset hx hy hseg⟩
  rw [openSegment_eq_image_lineMap] at hseg
  obtain ⟨t,ht,rfl⟩ := hseg
  refine ⟨AffineMap.lineMap u v t⁻¹,?_⟩
  change f.toAffineMap _ = _
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap (f u) (f v) t⁻¹ = y
  rw [hu,hv',AffineMap.lineMap_lineMap_right,inv_mul_cancel₀ ht.1.ne',AffineMap.lineMap_apply_one]

open Geometry in
theorem transfer_piece (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N)
    (p : Piece N k) (n : ℤ) (hp : IsSimplex p.cell) (hs : p.cell ⊆ gridSkeleton N δ k) :
    ∃ (P : Set (E k)) (m : ℤ), FullPolytope P ∧
      ∀ α : Test N k, tsupport α ⊆ (tube δ z a : Set (E N)) →
        (n • p.act : Chain N k) α = (m • polytopeCurrent (chart δ z a) P : Chain N k) α := by
  by_cases hm : ((tube δ z a : Set (E N)) ∩ p.cell).Nonempty
  · have sub : p.cell ⊆ range (chart δ z a) := by
      apply plane_of_local (V := tube δ z a) _ (Refinement.support p.chart p.full).1.1.convex hm
      refine ((inter_subset_inter_right _ hs).trans (tube_support h z a)).trans ?_
      rw [← chartImage]
      exact image_subset_range _ _
    obtain ⟨hf,he⟩ := Refinement.pullback (chart δ z a) hp sub p.dim
    let q : Piece N k := ⟨chart δ z a,_,hf⟩
    rcases orientation p q he.symm with e|e
    · exact ⟨_,n,hf,fun _ _ => by rw [e]; rfl⟩
    · exact ⟨_,-n,hf,fun _ _ => by rw [e,smul_neg,neg_smul]; rfl⟩
  · refine ⟨cube k δ,0,full h,fun α ha => ?_⟩
    have hd : Disjoint (tube δ z a : Set (E N)) p.cell :=
      Set.disjoint_left.mpr fun x hx hy => hm ⟨x,hx,hy⟩
    rw [zero_smul,smul_apply,p.off (V := tube δ z a) hd α ha,smul_zero]
    rfl

theorem local_expansion (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N)
    (A : PolyhedralChain N k) (hs : currentSupport A.val ⊆ gridSkeleton N δ k) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set (E k)) (n : ι → ℤ),
      (∀ i, FullPolytope (P i)) ∧ ∀ α : Test N k,
        tsupport α ⊆ (tube δ z a : Set (E N)) →
        A.val α = ∑ i, (n i • polytopeCurrent (chart δ z a) (P i) : Chain N k) α := by
  obtain ⟨D,s,p,n,_,_,hp,he⟩ := refinement (((support_any A).2.2 _).mpr hs)
  have step (i : s) := transfer_piece h z a (p i) (n i)
    (by rw [(hp i).2.2.2]; exact (hp i).2.1)
    (by rw [(hp i).2.2.2]; exact (hp i).2.2.1)
  choose P m hf ha using step
  refine ⟨s,inferInstance,P,m,hf,fun α ht => ?_⟩
  rw [he,sum_apply]
  exact Finset.sum_congr rfl fun i _ => ha i α ht

open MeasureTheory Filter
open scoped ContDiff Distributions Topology
open private direction negDiff from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_TOP_DEGREE

def patch (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : Opens (E k) :=
  ⟨chart δ z a ⁻¹' (tube δ z a : Set (E N)),
    (tube δ z a).isOpen.preimage (chart δ z a).continuous⟩

theorem mem_patch (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) (x : E k) :
    x ∈ patch δ z a ↔ ∀ i, x i ∈ Ioo 0 δ := by
  have ax (j : Fin k) : chart δ z a x (a j) = gridVertex δ z (a j) + x j := by
    change gridVertex δ z (a j) + Function.extend a x.ofLp 0 (a j) = _
    rw [a.injective.extend_apply]
  constructor
  · intro hx j
    have he : dist (chart δ z a x (a j)) (center δ z a (a j)) < δ/2 := hx (a j)
    simp only [ax,center,WithLp.ofLp_toLp,ite_eq_left (mem_range_self j),Real.dist_eq,abs_lt] at he
    constructor <;> linarith
  · intro hx i
    simp only [center,WithLp.ofLp_toLp,Real.dist_eq,abs_lt]
    split
    · next hi =>
        obtain ⟨j,rfl⟩ := hi
        rw [ax]
        constructor <;> linarith [(hx j).1,(hx j).2]
    · next hi =>
        have he : chart δ z a x i = gridVertex δ z i := by
          change gridVertex δ z i + LinearIsometry.piLpExtendByZero 2 ℝ ℝ a x i = _
          rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi,add_zero]
        rw [he]
        constructor <;> linarith

theorem patch_connected (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) :
    IsPreconnected (patch δ z a : Set (E k)) := by
  apply Convex.isPreconnected
  intro x hx y hy r s hr hs he
  apply (mem_patch h z a _).mpr
  intro i
  exact convex_Ioo (𝕜 := ℝ) 0 δ ((mem_patch h z a x).mp hx i) ((mem_patch h z a y).mp hy i) hr hs he

theorem smooth_chart (f : E k →ᵃⁱ[ℝ] E N) : ContDiff ℝ ∞ f := by
  have e : ⇑f = fun x => f.linearIsometry.toContinuousLinearMap x + f 0 := by
    funext x
    simpa using f.map_vadd 0 x
  rw [e]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

theorem smooth_left (f : E k →ᵃⁱ[ℝ] E N) :
    ∃ g : E N → E k, ContDiff ℝ ∞ g ∧ g ∘ f = id := by
  obtain ⟨L,hL⟩ := f.linearIsometry.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.linearIsometry.injective)
  refine ⟨fun x => L.toContinuousLinearMap (x - f 0),
    L.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const),?_⟩
  funext x
  change L (f x - f 0) = x
  have e : f x = f.linearIsometry x + f 0 := by simpa using f.map_vadd 0 x
  rw [e,add_sub_cancel_right]
  exact DFunLike.congr_fun hL x

/-- Pull back by a smooth left inverse and cut off inside the isolating box. Pulling the result back to the chart recovers the original test globally. -/
theorem extend_form {l : ℕ} {U : Opens (E k)} {V : Opens (E N)}
    (f : E k →ᵃⁱ[ℝ] E N) (hs : MapsTo f U V) (α : TestForm U l) :
    ∃ β : Test N l, tsupport β ⊆ (V : Set (E N)) ∧ formPullback l f β = α := by
  obtain ⟨g,hg,he⟩ := smooth_left f
  obtain ⟨χ,_,_,_,hone,β,hβ⟩ := pullback_cutoff (f := g) (α := α) (U := V) l
    (α.hasCompactSupport.isCompact.image f.continuous)
    (image_subset_iff.mpr (fun _ hx => hs (α.tsupport_subset hx)))
    hg.contDiffOn (fun _ _ => α.contDiff.contDiffAt)
  let γ : Test N l := ⟨β,β.contDiff,β.hasCompactSupport,subset_univ _⟩
  refine ⟨γ,β.tsupport_subset,?_⟩
  funext x
  have hc := pullback_comp l (f := f) (g := g) α
    ((smooth_chart f).differentiable (by simp) x) (hg.differentiable (by simp) _)
  rw [he] at hc
  have ei : formPullback l id α x = α x := by
    simp only [formPullback,fderiv_id,id_eq]
    rfl
  rw [ei] at hc
  change exteriorPullback _ _ (β (f x)) = _
  rw [hβ,map_smul]
  change χ (f x) • formPullback l f (formPullback l g α) x = _
  rw [← hc]
  by_cases hx : x ∈ tsupport α
  · rw [(hone _ (mem_image_of_mem f hx)).eq_of_nhds,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]

theorem extend_boundary_aux {l : ℕ} {U : Opens (E k)} {V : Opens (E N)}
    (f : E k →ᵃⁱ[ℝ] E N) (hs : MapsTo f U V)
    (r m : ℤ) (hr : r = l) (e : r+1 = m) (α : TestForm U r) :
    ∃ β : TestForm (⊤ : Opens (E N)) r, tsupport β ⊆ (V : Set (E N)) ∧
      tsupport ((Eq.mp (congrArg (fun t => TestForm (⊤ : Opens (E N)) r →L[ℝ]
        TestForm (⊤ : Opens (E N)) t) e) (formD ⊤ r)) β) ⊆ (V : Set (E N)) ∧
      formPullback m f ((Eq.mp (congrArg (fun t => TestForm (⊤ : Opens (E N)) r →L[ℝ]
        TestForm (⊤ : Opens (E N)) t) e) (formD ⊤ r)) β) =
      ((Eq.mp (congrArg (fun t => TestForm U r →L[ℝ] TestForm U t) e) (formD U r)) α) := by
  subst m
  subst r
  obtain ⟨β,hb,he⟩ := extend_form f hs α
  refine ⟨β,hb,(formD_support β).trans hb,?_⟩
  change formPullback ((l : ℤ)+1) f (formD ⊤ l β) = ⇑(formD U l α)
  funext x
  have ep := pullback_d (k := l) (f := f) (α := β) (x := x)
    (β.contDiff.differentiable (by simp) _) ((smooth_chart f).of_le (by simp) |>.contDiffAt)
  rw [he] at ep
  rw [formD_apply,ep]
  have eq : ⇑(formD ⊤ l β) = extDeriv (n := l) β := funext (formD_apply β)
  rw [eq]
  rfl

theorem extend_boundary {U : Opens (E (k+1))} {V : Opens (E N)}
    (f : E (k+1) →ᵃⁱ[ℝ] E N) (hs : MapsTo f U V)
    (α : TestForm U (↑(k+1 : ℕ)-1)) :
    ∃ β : TestForm (⊤ : Opens (E N)) (↑(k+1 : ℕ)-1), tsupport β ⊆ (V : Set (E N)) ∧
      tsupport (boundaryD ⊤ (k+1 : ℕ) β) ⊆ (V : Set (E N)) ∧
      formPullback (k+1 : ℕ) f (boundaryD ⊤ (k+1 : ℕ) β) = ⇑(boundaryD U (k+1 : ℕ) α) :=
  extend_boundary_aux (l := k) f hs _ _ (by omega) (sub_add_cancel _ _) α

def coeff (f : E k →ᵃⁱ[ℝ] E N) (α : Test N k) (x : E k) :=
  standardOrientation k (formPullback k f α x)

theorem coeff_eq (f : E k →ᵃⁱ[ℝ] E N) (α : Test N k) (x : E k) :
    coeff f α x = frameVector (fun i => f.linearIsometry (EuclideanSpace.basisFun (Fin k) ℝ i))
      (α (f x)) := by
  have hd : fderiv ℝ f x = f.toContinuousAffineMap.contLinear :=
    f.toContinuousAffineMap.fderiv
  unfold coeff formPullback
  rw [hd]
  rfl

theorem coeff_cont (f : E k →ᵃⁱ[ℝ] E N) (α : Test N k) : Continuous (coeff f α) := by
  simp_rw [funext (coeff_eq f α)]
  exact ContinuousLinearMap.continuous _ |>.comp (α.continuous.comp f.continuous)

theorem coeff_zero (f : E k →ᵃⁱ[ℝ] E N) (α : Test N k) {x : E k} (hx : f x ∉ tsupport α) :
    coeff f α x = 0 := by rw [coeff_eq,image_eq_zero_of_notMem_tsupport hx,map_zero]

theorem coeff_integral (f : E k →ᵃⁱ[ℝ] E N) (α : Test N k) {P : Set (E k)}
    (hp : FullPolytope P) :
    polytopeCurrent f P α = ∫ x in P, coeff f α x := by
  rw [polytopeCurrent_apply _ _ hp,SimplexStokes.plane,funext (coeff_eq f α)]
  rfl

theorem local_density (h : 0 < δ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N)
    (A : PolyhedralChain N k) (hs : currentSupport A.val ⊆ gridSkeleton N δ k) :
    ∃ u : E k → ℝ, Integrable u ∧ (∀ x, ∃ n : ℤ, u x = n) ∧
      ∀ α : Test N k, tsupport α ⊆ (tube δ z a : Set (E N)) →
        A.val α = ∫ x in (patch δ z a : Set (E k)), coeff (chart δ z a) α x * u x := by
  classical
  obtain ⟨ι,_,P,n,hp,ha⟩ := local_expansion h z a A hs
  let g (i : ι) := (P i).indicator (fun _ => (n i : ℝ))
  have hc (i) : IsCompact (P i) := by
    obtain ⟨s,hs,he⟩ := (hp i).1
    rw [he]
    exact hs.isCompact_convexHull ℝ
  have hg (i) : Integrable (g i) := by
    apply (integrable_indicator_iff (hc i).measurableSet).mpr
    exact continuous_const.continuousOn.integrableOn_compact (hc i)
  refine ⟨fun x => ∑ i, g i x,integrable_finsetSum _ (fun i _ => hg i),?_,?_⟩
  · intro x
    refine ⟨∑ i, (P i).indicator (fun _ => n i) x,?_⟩
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : x ∈ P i <;> simp [g,hm]
  intro α ht
  let F := coeff (chart δ z a) α
  have hf (i) : (fun x => F x * g i x) = (P i).indicator (fun x => (n i : ℝ) * F x) := by
    funext x
    by_cases hm : x ∈ P i <;> simp [g,hm,mul_comm]
  have hi (i) : Integrable (fun x => F x * g i x) := by
    rw [hf,integrable_indicator_iff (hc i).measurableSet]
    exact (continuous_const.mul (coeff_cont _ _)).continuousOn.integrableOn_compact (hc i)
  rw [ha α ht,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [coeff_zero _ _ (fun hy => hx (ht hy)),zero_mul])]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,coeff_integral _ _ (hp i),zsmul_eq_mul,
    hf,integral_indicator (hc i).measurableSet,integral_const_mul]

/-- Lift the top-degree derivative tests to the ambient space. The boundary condition annihilates all weak derivatives of the chart density. Its constant value is integral since the patch has positive volume. -/
theorem local_constant (h : 0 < δ) (z : Fin N → ℤ) (a : Fin (k+1) ↪ Fin N)
    (A : PolyhedralChain N (k+1 : ℕ)) (hs : currentSupport A.val ⊆ gridSkeleton N δ (k+1 : ℕ))
    (hb : currentSupport (currentBoundary A.val) ⊆ gridSkeleton N δ ((↑(k+1 : ℕ) : ℤ)-1)) :
    ∃ n : ℤ, currentVanishesOn (A.val - n • gridFaceCurrent δ z (k+1) a) (tube δ z a) := by
  let U := patch δ z a
  let f := chart δ z a
  obtain ⟨u,hu,hi,ha⟩ := local_density h z a A hs
  have weak : ∀ v, Smoothing.weak U [v] (Smoothing.byFunction U u) 0 := by
    intro v φ hd hk ht
    let ψ : 𝓓(U,ℝ) := ⟨φ,hd,hk,ht⟩
    obtain ⟨b,hb'⟩ := direction U v
    obtain ⟨β,hβ,hdβ,he⟩ := extend_boundary (U := U) (V := tube δ z a) f
      (fun _ hx => hx) (TopDegree.test b ψ)
    have hz := tube_boundary h A hb z a β hβ
    change A.val (boundaryD ⊤ (k+1 : ℕ) β) = 0 at hz
    rw [ha _ hdβ] at hz
    change 0 = Smoothing.byFunction U u (negDiff v ψ)
    rw [← hz]
    apply setIntegral_congr_fun U.isOpen.measurableSet
    intro x _
    symm
    change negDiff v ψ x * u x = standardOrientation (k+1)
      (formPullback (k+1 : ℕ) f (boundaryD ⊤ (k+1 : ℕ) β) x) * u x
    rw [he,hb',TopDegree.test_apply,map_smul,TopDegree.dx_eval,smul_eq_mul,mul_one]
  obtain ⟨c,hc⟩ := Smoothing.constantFunction U u U.isOpen (patch_connected h z a)
    (hu.locallyIntegrable.locallyIntegrableOn U) weak
  have hn : (U : Set (E (k+1))).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ => δ/2), (mem_patch h z a _).mpr ?_⟩
    intro i
    exact ⟨half_pos h,half_lt_self h⟩
  have : (ae (volume.restrict (U : Set (E (k+1))))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (U.isOpen.measure_pos volume hn).ne')
  obtain ⟨x,hx⟩ := hc.exists
  obtain ⟨n,en⟩ := hi x
  have ec : c = n := hx.symm.trans en
  refine ⟨n,fun α ht => ?_⟩
  have eg : gridFaceCurrent δ z (k+1) a = polytopeCurrent f (cube (k+1) δ) := by
    have ef : (fun i => f.linearIsometry (EuclideanSpace.basisFun (Fin (k+1)) ℝ i)) =
        fun i => EuclideanSpace.basisFun (Fin N) ℝ (a i) := by
      funext i
      simp only [EuclideanSpace.basisFun_apply]
      exact LinearIsometry.piLpExtendByZero_apply_single (p := 2) (𝕜 := ℝ) a i (1 : ℝ)
    unfold polytopeCurrent
    rw [ef,show f '' cube (k+1) δ = gridFace δ z a from chartImage z a]
    rfl
  rw [sub_apply,smul_apply,sub_eq_zero,ha α ht,eg,
    coeff_integral _ _ (full h),zsmul_eq_mul]
  have eq : (∫ y in cube (k+1) δ, coeff f α y) = ∫ y in (U : Set (E (k+1))), coeff f α y := by
    have sub : (U : Set (E (k+1))) ⊆ cube (k+1) δ :=
      fun y hy i => Ioo_subset_Icc_self ((mem_patch h z a y).mp hy i)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      coeff_zero f α (fun hm => hy (sub (ht hm)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set (E (k+1)))) (f := coeff f α) (fun y hy =>
      coeff_zero f α (fun hm => hy (ht hm)))]
  rw [eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hc] with y hy
  rw [hy,ec,mul_comm]

theorem rigidity : Spec.rigidity := by
  intro N k δ h _ A hs hb
  cases k with
  | zero => exact (vertices h A hs).1
  | succ k => exact assemble_tubes h A hs fun z a => local_constant h z a A hs hb

end A056.CubicalRigidity

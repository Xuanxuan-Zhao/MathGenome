import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NormalBounds
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedSubsequence
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedLimits
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open SmoothManifolds.ModelData P202.CompleteExponentialData
open P202.Geometry.CompleteExponentialMinimizers
open Filter Set Metric
open scoped NNReal Topology
namespace IndexGeometry.GEO12.MetricLimit
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ}

@[reducible] def sliceMetric (s : Slice n ρ K) : MetricSpace s.X :=
  MetricSpace.ofDistTopology (lengthDistance s.g) (lengthDistance_self s.g)
    (lengthDistance_comm s.g) (lengthDistance_triangle s.g) (lengthDistance_isOpen_iff s.g)
    (fun p q => (lengthDistance_eq_zero_iff s.g p q).mp)

attribute [local instance] sliceMetric

theorem sliceProper (s : Slice n ρ K) : ProperSpace s.X :=
  by
    let : CompactSpace s.X := s.compact
    exact ⟨fun _ _ => isClosed_closedBall.isCompact⟩

theorem cross (s : Slice n ρ K) (x y : s.X) {r ε : ℝ}
    (hr : 0 ≤ r) (hd : r ≤ dist x y) (he : 0 < ε) :
    ∃ z, dist x z = r ∧ r + dist z y ≤ dist x y + ε :=
  approximate_sphere_crossing s.g x y hr hd he

theorem sliceLength (s : Slice n ρ K) : Geo05.LengthSpace s.X := by
  let := sliceProper s
  apply Geo05.lengthSpace_iff_hasApproximateMidpoints.mpr
  intro x y ε he
  obtain ⟨z,hz,h⟩ := cross s x y (div_nonneg (dist_nonneg (x := x) (y := y)) (by norm_num : (0:ℝ) ≤ 2))
    (half_le_self dist_nonneg) he
  exact ⟨z,he.le,by linarith,by linarith⟩

theorem radialCompact (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsCompact {v : Euclidean n | radial v ≤ a} := by
  apply (isCompact_closedBall (0 : Euclidean n) a).of_isClosed_subset
  · exact isClosed_le (by unfold radial; fun_prop) continuous_const
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ha.le).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
    (Finset.mem_univ i))).trans hv

variable {a L : ℝ} {s : ℕ → Slice n ρ K}

def Charts (s : ℕ → Slice n ρ K) (a L : ℝ) : Prop :=
  ∀ i (x : (s i).X), ∃ f : Euclidean n → (s i).X, ChartMap (s i) x f ∧ Inner a L x f

theorem localCover (ha : 0 < a) (hL : 0 < L) (hc : Charts s a L)
    {e : ℝ} (he : 0 < e) :
    ∃ (I : Type) (_ : Fintype I), ∀ i (x : (s i).X), ∃ u : I → (s i).X,
      ∀ y, dist y x < a → ∃ j, dist y (u j) ≤ e := by
  obtain ⟨t,ht,hf,hu⟩ := (radialCompact n ha).finite_cover_balls (div_pos he hL)
  refine ⟨t,hf.fintype,fun i x => ?_⟩
  obtain ⟨f,_,_,_,hl,him⟩ := hc i x
  refine ⟨fun j => f j.val, fun y hy => ?_⟩
  obtain ⟨v,hv,rfl⟩ := him.symm ▸ (mem_ball.mpr hy : y ∈ ball x a)
  have hv' : radial v ≤ a := le_of_lt hv
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp (hu hv')
  refine ⟨⟨w,hw⟩,(hl v w hv' (ht hw)).2.trans ?_⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ hL).mp (mem_ball.mp hd)).le

theorem iterateCover (ha : 0 < a) (hL : 0 < L) (hc : Charts s a L)
    {e : ℝ} (he : 0 < e) (he' : e ≤ a/4) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I), ∀ i, ∃ u : I → (s i).X,
      ∀ y, dist y (s i).o ≤ k * (a/4) → ∃ j, dist y (u j) ≤ e := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun i => ⟨fun _ => (s i).o,fun y hy => ⟨(),?_⟩⟩⟩
    simp only [Nat.cast_zero,zero_mul] at hy
    exact hy.trans he.le
  | succ k ih =>
    obtain ⟨I,hI,hu⟩ := ih
    obtain ⟨J,hJ,hv⟩ := localCover ha hL hc he
    refine ⟨I × J,inferInstance,fun i => ?_⟩
    obtain ⟨u,hu⟩ := hu i
    choose v hv using hv i
    refine ⟨fun j => v (u j.1) j.2, fun y hy => ?_⟩
    rw [Nat.cast_succ] at hy
    suffices ∃ j, dist y (u j) < a by
      obtain ⟨j,hj⟩ := this
      obtain ⟨l,hl⟩ := hv (u j) y hj
      exact ⟨(j,l),hl⟩
    by_cases h : dist y (s i).o ≤ k * (a/4)
    · obtain ⟨j,hj⟩ := hu y h
      exact ⟨j,by linarith⟩
    rw [dist_comm] at h hy
    obtain ⟨z,hz,hzy⟩ := cross (s i) (s i).o y (by positivity : 0 ≤ (k:ℝ)*(a/4))
      (le_of_not_ge h) he
    obtain ⟨j,hj⟩ := hu z ((dist_comm _ _).trans_le hz.le)
    exact ⟨j,by linarith [dist_triangle y z (u j),dist_comm y z]⟩

theorem separated (ha : 0 < a) (hL : 0 < L) (hc : Charts s a L) :
    SeparatedNets (fun i => (s i).X) (fun i => (s i).o) := by
  intro R _ ε hε
  let δ := ε / 2
  have hd : 0 < (δ : ℝ) := NNReal.coe_pos.mpr (by unfold δ; positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (R / (a/4))
  obtain ⟨I,hI,hu⟩ := iterateCover ha hL hc (lt_min hd (by positivity : 0 < a/4))
    (min_le_right _ _) k
  refine ⟨Fintype.card I,fun i => ?_⟩
  obtain ⟨u,hu⟩ := hu i
  let A := closedBall (s i).o R
  have hcov : IsCover δ A (range u) := by
    intro y hy
    obtain ⟨j,hj⟩ := hu y ((mem_closedBall.mp hy).trans
      ((div_lt_iff₀ (by positivity : 0 < a/4)).mp hk).le)
    exact ⟨u j,mem_range_self _,edist_le_coe.mpr
      (NNReal.coe_le_coe.mp (hj.trans (min_le_left _ _)))⟩
  have hpack : packingNumber ε A ≤ Fintype.card I := by
    calc
      _ = packingNumber (2 * δ) A := by rw [show 2 * δ = ε by unfold δ; ring]
      _ ≤ _ := packingNumber_two_mul_le_externalCoveringNumber δ A
      _ ≤ _ := hcov.externalCoveringNumber_le_encard
      _ ≤ _ := by simpa [encard_univ, ENat.card_eq_coe_fintype_card] using encard_image_le u univ
  have hfin := ne_of_lt (hpack.trans_lt (ENat.natCast_lt_top _))
  refine ⟨maximalSeparatedSet ε A,⟨maximalSeparatedSet_subset,isCover_maximalSeparatedSet hfin⟩,
    (encard_maximalSeparatedSet hfin).trans_le hpack,fun x hx y hy hxy => ?_⟩
  exact NNReal.coe_lt_coe.mpr (lt_of_not_ge fun h =>
    (isSeparated_maximalSeparatedSet hx hy hxy).not_ge (edist_le_coe.mpr h))

theorem pointed (hn : SeparatedNets (fun i => (s i).X) (fun i => (s i).o)) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
      StrictMono φ ∧ Geo05.LengthSpace Y ∧
      Geo05.PointedApproxConverges (fun i => (s (φ i)).X) Y (fun i => (s (φ i)).o) p := by
  let : ∀ i, ProperSpace (s i).X := fun i => sliceProper _
  have hcov : Geo05.UniformLocalCovering (fun i => (s i).X) (fun i => (s i).o) := by
    intro R hR ε he
    obtain ⟨k,hk⟩ := hn R hR ε he
    refine ⟨k,fun i => ?_⟩
    obtain ⟨N,hN,hk,_⟩ := hk i
    exact ⟨N,hN,hk⟩
  obtain ⟨φ,Y,m,hY,p,hφ,h⟩ := Geo05.exists_proper_pointedApproxConverges_subsequence
    (fun i => (s i).X) (fun i => (s i).o) hcov
  exact ⟨φ,Y,m,hY,p,hφ,Geo05.lengthSpaceOfPointedApproxConverges
    (fun i => sliceLength (s (φ i))) h,h⟩
section Approx
variable {X : ℕ → Type} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {Y : Type} [MetricSpace Y] {p : Y}

structure Expansion (o : ∀ i, X i) (p : Y) where
  u : ∀ i, X i → Y
  R : ℕ → ℝ
  δ : ℕ → ℝ≥0
  grow : Tendsto R atTop atTop
  small : Tendsto (fun i => (δ i : ℝ)) atTop (𝓝 0)
  approx : ∀ i, Geo05.IsPointedApproximation (o i) p (R i) (δ i) (fun x => u i x.val)

theorem expand (h : Geo05.PointedApproxConverges X Y o p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Expansion (X := fun i => X (φ i))
      (fun i => o (φ i)) p) := by
  classical
  obtain ⟨R,δ,hR,_,hd,hf⟩ := Geo05.pointedApproxConverges_iff_exists_expanding_approximations.mp h
  obtain ⟨k,hk⟩ := eventually_atTop.mp hf
  choose f hf using fun i => hk (i+k) (Nat.le_add_left k i)
  refine ⟨fun i => i+k,fun _ _ h => Nat.add_lt_add_right h k,⟨⟨
    fun i x => if hx : x ∈ closedBall (o (i+k)) (R (i+k)) then f i ⟨x,hx⟩ else p,
    fun i => R (i+k), fun i => δ (i+k),hR.comp (tendsto_add_atTop_nat _),
    hd.comp (tendsto_add_atTop_nat _),fun i => ?_⟩⟩⟩
  simpa only [dite_eq_left (Subtype.property _),Subtype.coe_eta] using hf i

variable (D : Expansion o p)

theorem Expansion.error (i) (x y : X i) (hx : dist x (o i) ≤ D.R i)
    (hy : dist y (o i) ≤ D.R i) :
    |dist (D.u i x) (D.u i y) - dist x y| ≤ D.δ i :=
  Geo05.distortion_le_iff.mp (D.approx i).distortion_le
    ⟨x,mem_closedBall.mpr hx⟩ ⟨y,mem_closedBall.mpr hy⟩

theorem Expansion.base (i) : D.u i (o i) = p := (D.approx i).map_basepoint

def Tracks (D : Expansion o p) (x : ∀ i, X i) (q : Y) :=
  Tendsto (fun i => D.u i (x i)) atTop (𝓝 q) ∧
  Tendsto (fun i => dist (x i) (o i)) atTop (𝓝 (dist q p))

theorem Expansion.liftPoint (q : Y) : ∃ x, Tracks D x q := by
  classical
  let good (i : ℕ) := dist q p ≤ D.R i - D.δ i
  have hg : ∀ᶠ i in atTop, good i := by
    filter_upwards [D.grow.eventually (eventually_ge_atTop (dist q p + 1)),
      D.small.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
    unfold good
    change dist q p + 1 ≤ D.R i at hi
    linarith
  have aux (i) : ∃ x : X i, good i → dist x (o i) ≤ D.R i ∧ dist (D.u i x) q ≤ D.δ i := by
    by_cases h : good i
    · obtain ⟨x,hx⟩ := Geo05.isDenseWithin_range_iff.mp (D.approx i).denseWithin q
        (mem_closedBall.mpr h)
      exact ⟨x,fun _ => ⟨mem_closedBall.mp x.property,hx⟩⟩
    exact ⟨o i,fun h' => absurd h' h⟩
  choose x hx using aux
  refine ⟨x,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun i => dist_nonneg) (hg.mono fun i hi => (hx i hi).2) D.small),?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) _
    (show Tendsto (fun i => (D.δ i : ℝ) + D.δ i) atTop (𝓝 0) by
      simpa using D.small.add D.small)
  filter_upwards [hg] with i hi
  have hh := D.error i _ (o i) (hx i hi).1 (by rw [dist_self]; exact (D.approx i).radius_pos.le)
  rw [D.base] at hh
  rw [Real.dist_eq,abs_le]
  have := (hx i hi).2
  constructor <;> linarith [abs_le.mp hh,dist_triangle (D.u i (x i)) q p,
    dist_triangle q (D.u i (x i)) p,dist_comm q (D.u i (x i))]

theorem Tracks.inside {D : Expansion o p} {x : ∀ i, X i} {q : Y}
    (h : Tracks D x q) (r : ℝ) :
    ∀ᶠ i in atTop, dist (x i) (o i) + r ≤ D.R i := by
  filter_upwards [h.2.eventually (gt_mem_nhds (lt_add_one (dist q p))),
    D.grow.eventually (eventually_ge_atTop (dist q p + 1 + r))] with i hi hj
  exact (add_le_add_left hi.le r).trans hj

abbrev omegaF := Ultrafilter.of (atTop : Filter ℕ)
abbrev W : Filter ℕ := omegaF.toFilter

theorem ultraPoint {Z : Type} [MetricSpace Z] {A : Set Z} (h : IsCompact A) (f : ℕ → Z)
    (hf : ∀ᶠ i in W, f i ∈ A) : ∃ z ∈ A, Tendsto f W (𝓝 z) :=
  h.ultrafilter_le_nhds (omegaF.map f) (le_principal_iff.mpr hf)

theorem Tracks.distLimit {D : Expansion o p} {x y : ∀ i, X i} {q r : Y}
    (hx : Tracks D x q) (hy : Tracks D y r) :
    Tendsto (fun i => dist (x i) (y i)) atTop (𝓝 (dist q r)) := by
  have ht := hx.1.dist hy.1
  have he : ∀ᶠ i in atTop,
      |dist (D.u i (x i)) (D.u i (y i)) - dist (x i) (y i)| ≤ D.δ i := by
    filter_upwards [hx.inside 0,hy.inside 0] with i hi hj
    exact D.error i _ _ (by simpa using hi) (by simpa using hj)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ht.sub D.small : Tendsto (fun i => dist (D.u i (x i)) (D.u i (y i)) -
      (D.δ i : ℝ)) atTop (𝓝 (dist q r)))
    (by simpa using ht.add D.small : Tendsto (fun i => dist (D.u i (x i)) (D.u i (y i)) +
      (D.δ i : ℝ)) atTop (𝓝 (dist q r)))
    (he.mono fun i hi => by linarith [abs_le.mp hi])
    (he.mono fun i hi => by linarith [abs_le.mp hi])

variable {D} {b : ∀ i, X i} {q : Y} {f : ∀ i, Euclidean n → X i}

theorem chartInside (hb : Tracks D b q) (hf : ∀ i, Inner a L (b i) (f i)) :
    ∀ᶠ i in atTop, ∀ v, radial v ≤ a → dist (f i v) (o i) ≤ D.R i := by
  filter_upwards [hb.inside a] with i hi v hv
  exact (dist_triangle _ (b i) _).trans (by rw [(hf i).2.1 v hv,add_comm]; linarith)

theorem chartUltra [ProperSpace Y] (ha : 0 < a) (hL : 0 < L)
    (hb : Tracks D b q) (hf : ∀ i, Inner a L (b i) (f i)) :
    ∃ h : Euclidean n → Y, Inner a L q h ∧
      TendstoUniformlyOn (fun i v => D.u i (f i v)) h W {v | radial v ≤ a} := by
  classical
  let F := fun i v => D.u i (f i v)
  have hw : W ≤ atTop := Ultrafilter.of_le _
  have hsmall := D.small.mono_left hw
  have err : ∀ᶠ i in W, ∀ v w, radial v ≤ a → radial w ≤ a →
      |dist (F i v) (F i w) - dist (f i v) (f i w)| ≤ D.δ i := by
    filter_upwards [(chartInside hb hf).filter_mono hw] with i hi v w hv hw'
    exact D.error i _ _ (hi v hv) (hi w hw')
  have h0 : radial (0 : Euclidean n) ≤ a := by simpa [radial] using ha.le
  have ht0 : Tendsto (fun i => F i 0) W (𝓝 q) := by
    simpa [F,fun i => (hf i).1] using hb.1.mono_left hw
  have aux (v : Euclidean n) : ∃ y, radial v ≤ a → Tendsto (fun i => F i v) W (𝓝 y) := by
    by_cases hv : radial v ≤ a
    · obtain ⟨y,_,hy⟩ := ultraPoint (isCompact_closedBall q (a+2)) (fun i => F i v) (by
        filter_upwards [err,hsmall.eventually (gt_mem_nhds zero_lt_one),
          tendsto_nhds.mp ht0 1 zero_lt_one] with i hi hi' hi''
        have H := (abs_le.mp (hi v 0 hv h0)).2
        rw [(hf i).1,(hf i).2.1 v hv] at H
        exact mem_closedBall.mpr ((dist_triangle _ (F i 0) _).trans (by linarith)))
      exact ⟨y,fun _ => hy⟩
    exact ⟨q,fun h => absurd h hv⟩
  choose h ht using aux
  have limits (v w) (hv : radial v ≤ a) (hw' : radial w ≤ a) :
      Tendsto (fun i => dist (f i v) (f i w)) W (𝓝 (dist (h v) (h w))) := by
    have hh := (ht v hv).dist (ht w hw')
    have hd : Tendsto (fun i => dist (F i v) (F i w) - dist (f i v) (f i w)) W (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) (err.mono fun i hi =>
        by rw [dist_zero_right,Real.norm_eq_abs]; exact hi v w hv hw') hsmall
    simpa using hh.sub hd
  have hz := tendsto_nhds_unique (ht 0 h0) ht0
  have hr (v) (hv : radial v ≤ a) : dist (h v) q = radial v := by
    have hl := limits v 0 hv h0
    simp only [fun i => (hf i).1,fun i => (hf i).2.1 v hv,hz] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  have hl (v w) (hv : radial v ≤ a) (hw' : radial w ≤ a) :
      dist v w ≤ L * dist (h v) (h w) ∧ dist (h v) (h w) ≤ L * dist v w :=
    ⟨ge_of_tendsto ((limits v w hv hw').const_mul L)
       (Eventually.of_forall fun i => ((hf i).2.2.1 v w hv hw').1),
     le_of_tendsto (limits v w hv hw')
       (Eventually.of_forall fun i => ((hf i).2.2.1 v w hv hw').2)⟩
  have unif : TendstoUniformlyOn F h W {v | radial v ≤ a} := by
    apply tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨t,hsub,hfin,hcov⟩ := (radialCompact n ha).finite_cover_balls
      (div_pos (by positivity : 0 < ε/4) hL)
    have hall : ∀ᶠ i in W, ∀ v ∈ t, dist (F i v) (h v) < ε/4 :=
      (eventually_all_finite hfin).mpr fun v hv => tendsto_nhds.mp (ht _ (hsub hv)) _ (by positivity)
    filter_upwards [hall,err,hsmall.eventually (gt_mem_nhds (by positivity : 0 < ε/4))]
      with i hi hi' hi'' v hv
    obtain ⟨w,hw',hd⟩ := mem_iUnion₂.mp (hcov hv)
    have hd' := (lt_div_iff₀ hL).mp (mem_ball.mp hd)
    rw [dist_comm]
    exact (dist_triangle4 _ (F i w) (h w) _).trans_lt (by
      rw [dist_comm (h w)]
      linarith [(hl v w hv (hsub hw')).2, ((hf i).2.2.1 v w hv (hsub hw')).2,
        (abs_le.mp (hi' v w hv (hsub hw'))).2,hi w hw'])
  refine ⟨h,⟨hz,hr,hl,Set.Subset.antisymm ?_ ?_⟩,unif⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact mem_ball.mpr ((hr v (le_of_lt hv)).trans_lt hv)
  intro y hy
  obtain ⟨x,hx⟩ := D.liftPoint y
  have near := (hx.distLimit hb).eventually (gt_mem_nhds (mem_ball.mp hy))
  let v (i : ℕ) := if h : x i ∈ f i '' {v | radial v < a} then h.choose else 0
  have hv : ∀ᶠ i in W, radial (v i) ≤ a ∧ f i (v i) = x i := by
    filter_upwards [near.filter_mono hw] with i hi
    have hm : x i ∈ f i '' {v | radial v < a} := (hf i).2.2.2.symm ▸ mem_ball.mpr hi
    simp only [v,dite_eq_left hm]
    exact ⟨le_of_lt hm.choose_spec.1,hm.choose_spec.2⟩
  obtain ⟨w,hw',htw⟩ := ultraPoint (radialCompact n ha) v (hv.mono fun _ hi => hi.1)
  have hwy : h w = y := by
    apply dist_le_zero.mp
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := dist (h w) y) (f := W))
      (show Tendsto (fun i => L * dist (v i) w + dist (h (v i)) (F i (v i)) +
        dist (D.u i (x i)) y) W (𝓝 0) from by
        have hh : Tendsto (fun i => dist (h (v i)) (F i (v i))) W (𝓝 0) := by
          apply Metric.tendsto_nhds.mpr
          intro ε he
          filter_upwards [hv,tendstoUniformlyOn_iff.mp unif ε he] with i hi hu
          simpa [Real.dist_eq,abs_of_nonneg] using hu (v i) hi.1
        simpa using (((tendsto_iff_dist_tendsto_zero.mp htw).const_mul L).add hh).add
          (tendsto_iff_dist_tendsto_zero.mp (hx.1.mono_left hw)))
    filter_upwards [hv] with i hi
    have he : F i (v i) = D.u i (x i) := congrArg (D.u i) hi.2
    have ht' := dist_triangle4 (h w) (h (v i)) (F i (v i)) y
    rw [dist_comm (h w) (h (v i)),he] at ht'
    rw [he]
    linarith [(hl (v i) w hi.1 hw').2]
  exact ⟨w,(hr w hw').symm.trans_lt (by rw [hwy]; exact mem_ball.mp hy),hwy⟩

theorem extractCharts {F : ℕ → ℕ → Euclidean n → Y} {h : ℕ → Euclidean n → Y}
    (hu : ∀ j, TendstoUniformlyOn (fun i => F i j) (h j) W {v | radial v ≤ a}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j,
      TendstoUniformlyOn (fun i => F (ψ i) j) (h j) atTop {v | radial v ≤ a} := by
  obtain ⟨ε,hpos,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have aux (k m : ℕ) : ∃ i > m, ∀ j ≤ k, ∀ v, radial v ≤ a → dist (h j v) (F i j v) < ε k := by
    have hall : ∀ᶠ i in W, ∀ j ∈ Iic k, ∀ v, radial v ≤ a → dist (h j v) (F i j v) < ε k :=
      (eventually_all_finite (finite_Iic k)).mpr fun j _ =>
        tendstoUniformlyOn_iff.mp (hu j) _ (hε.1 k)
    exact (((eventually_gt_atTop m).filter_mono (show W ≤ atTop from Ultrafilter.of_le _)).and hall).exists
  choose next hnext using aux
  let ψ : ℕ → ℕ := Nat.rec (next 0 0) (fun k i => next (k+1) i)
  refine ⟨ψ,strictMono_nat_of_lt_succ fun k => (hnext (k+1) (ψ k)).1,fun j =>
    tendstoUniformlyOn_iff.mpr fun e he => ?_⟩
  filter_upwards [eventually_ge_atTop j,hε.2.eventually (gt_mem_nhds he)] with k hk hke v hv
  apply lt_trans _ hke
  cases k with
  | zero => exact (hnext 0 0).2 j hk v hv
  | succ k => exact (hnext (k+1) (ψ k)).2 j hk v hv

end Approx

theorem conclusionOfCharts (ha : 0 < a) (har : 4*a < ρ) (hL : 0 < L)
    (hc : Charts s a L) : Conclusion s := by
  have hn := separated ha hL hc
  obtain ⟨φ,Y,m,hY,p,hφ,hLen,hconv⟩ := pointed hn
  obtain ⟨τ,hτ,⟨D⟩⟩ := expand hconv
  let σ := φ ∘ τ
  let X := fun i => (s (σ i)).X
  let o : ∀ i, X i := fun i => (s (σ i)).o
  let : Nonempty Y := ⟨p⟩
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq Y
  let q : ℕ → Y := fun j => Nat.casesOn j p z
  have hq : DenseRange q := fun y => closure_mono (show range z ⊆ range q from
    by rintro _ ⟨i,rfl⟩; exact ⟨i+1,rfl⟩) (hz y)
  have hbase : Tracks D o p := by
    constructor
    · simpa only [o,σ,Function.comp_apply,D.base] using
        (tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ))) -- base
    · simp [o,σ]
  choose c htr using fun j => D.liftPoint (z j)
  let b : ∀ i, ℕ → X i := fun i j => Nat.casesOn j (o i) (fun k => c k i)
  have hb : ∀ j, Tracks D (fun i => b i j) (q j) := by
    rintro (_|j)
    · exact hbase
    · exact htr j
  choose f hf using fun i j => hc (σ i) (b i j)
  choose h hh using fun j => chartUltra ha hL (hb j) (fun i => (hf i j).2)
  obtain ⟨ψ,hψ,hu⟩ := extractCharts (F := fun i j v => D.u i (f i j v)) (fun j => (hh j).2)
  refine ⟨fun i => ⟨sliceProper _,sliceLength _⟩,hn,σ ∘ ψ,Y,m,hY,p,
    (hφ.comp hτ).comp hψ,hLen,?_,a,L,q,fun i => b (ψ i),fun i => D.u (ψ i),
    fun i => f (ψ i),h,ha,har,hL,rfl,hq,fun i => rfl,?_,fun i => hf (ψ i),
    fun j => ⟨(hh j).1,(hb j).2.comp hψ.tendsto_atTop,hu j⟩⟩
  · intro R hR ε he her
    exact (hτ.comp hψ).tendsto_atTop.eventually (hconv R hR ε he her)
  · exact ⟨D.R ∘ ψ,D.δ ∘ ψ,D.grow.comp hψ.tendsto_atTop,
      NNReal.tendsto_coe.mp (D.small.comp hψ.tendsto_atTop),fun i => D.approx (ψ i)⟩

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.LeviCivitaData P202.ExponentialData P202.CurveData
open P202.Geometry P202.Geometry.SmoothMetrics
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_coordinates_exist orthonormal_norm_formula)
open NormalBounds
set_option maxHeartbeats 1200000
open P202.ConnectionData (tangentBundle)
set_option backward.isDefEq.respectTransparency false

def factor (n : ℕ) (B : ℝ) := (n:ℝ) * (B*B) + 1

theorem comparison (t : Slice n ρ K) (d : TangentIndex t.S) (x : t.X)
    (hx : x ∈ d.val.source) (B : ℝ) (hb : 1 ≤ B)
    (hg : ∀ i j, |metricMatrix t.g d x i j| ≤ B)
    (hi : ∀ i j, |(metricMatrix t.g d x)⁻¹ i j| ≤ B)
    (v : SmoothManifolds.TangentData.TangentSpace t.S x) :
    let w := (tangentStructure t.S).fiberCoordinates.equiv d.val d.property x hx v
    ‖w‖ ≤ factor n B * tangentNorm t.g x v ∧
      tangentNorm t.g x v ≤ factor n B * ‖w‖ := by
  have hx' : x ∈ (tangentBundle t.S).baseSet d := by rw [(tangentRealization t.S).baseSet]; exact hx
  let w := (tangentBundle t.S).fiberCoordinates d x hx' v
  dsimp only
  rw [← (tangentRealization t.S).coordinates d x hx v]
  let N := tangentNorm t.g x v
  have hn : 0 ≤ N := tangentNorm_nonneg _ _ _
  have hb0 : 0 < B := by linarith
  have hl : 0 < factor n B := by unfold factor; positivity
  have hp (i : Fin n) : |P202.MetricData.pairing t.g x v (coordinateVector d i x)| ≤ N * B := by
    refine (NormalMinimality.abs_pairing_le _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    have h : tangentNorm t.g x (coordinateVector d i x) ^ 2 ≤ B := by
      rw [tangentNorm_sq]
      exact (le_abs_self _).trans (hg i i)
    nlinarith
  constructor
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hl.le hn)).mpr fun i => ?_
    change ‖(tangentBundle t.S).fiberCoordinates d x hx' v i‖ ≤ _
    rw [Real.norm_eq_abs,LeviCivita.coordinates_from_metric t.g]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, B * (N * B) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hi i j) (hp j) (abs_nonneg _) hb0.le
      _ ≤ factor n B * N := by simp [factor]; linarith
  · change N ≤ factor n B * ‖w‖
    rcases hn.eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_right _ h
    calc
      N * N = P202.MetricData.pairing t.g x v v := (sq _).symm.trans (tangentNorm_sq _ _ _)
      _ = ∑ i, w i * P202.MetricData.pairing t.g x v (coordinateVector d i x) := by
        simp only [P202.MetricData.pairing,← smul_eq_mul,← map_smul,← map_sum]
        rw [show ∑ i, w i • coordinateVector d i x = v from LeviCivita.coordinate_expansion d x hx' v]
      _ ≤ ∑ _ : Fin n, ‖w‖ * (N * B) := by
        apply Finset.sum_le_sum
        intro i _
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm w i) (hp i) (abs_nonneg _) (norm_nonneg _)
      _ ≤ factor n B * ‖w‖ * N := by
        have hle : (n:ℝ) * B ≤ factor n B := by
          unfold factor
          nlinarith [mul_le_mul_of_nonneg_left (show B ≤ B*B by nlinarith) (Nat.cast_nonneg n)]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ ‖w‖ * N by positivity)]

theorem lineRadial {x y : Euclidean n} (ha : 0 < a) (hx : radial x ≤ a) (hy : radial y ≤ a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : radial (AffineMap.lineMap x y t) ≤ a := by
  unfold radial at *
  rw [Real.sqrt_le_iff] at hx hy ⊢
  refine ⟨ha.le,?_⟩
  calc
    _ ≤ ∑ i, ((1-t)*x i ^ 2 + t*y i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [AffineMap.lineMap_apply_module,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x i - y i))]
    _ ≤ a ^ 2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hy.2 ht.1]

def pt (v : Euclidean n) : ModelSpace n .euclidean := ⟨v,by simp [modelSet]⟩

def BoundsAt (t : Slice n ρ K) (d : TangentIndex t.S) (L : ℝ) (x : t.X) : Prop :=
  ∀ (hx : x ∈ d.val.source) (v : SmoothManifolds.TangentData.TangentSpace t.S x),
    let w := (tangentStructure t.S).fiberCoordinates.equiv d.val d.property x hx v
    ‖w‖ ≤ L * tangentNorm t.g x v ∧ tangentNorm t.g x v ≤ L * ‖w‖

theorem straight (t : Slice n ρ K) (d : TangentIndex t.S)
    (ha : 0 < a) (ht : ∀ z, radial z ≤ a → pt z ∈ d.val.target)
    (hb : ∀ z, radial z ≤ a → BoundsAt t d L (d.val.symm (pt z)))
    (x y : Euclidean n) (hx : radial x ≤ a) (hy : radial y ≤ a) :
    dist (d.val.symm (pt x)) (d.val.symm (pt y)) ≤ L * dist x y := by
  let z : ℝ → Euclidean n := AffineMap.lineMap x y
  let c : ℝ → t.X := fun u => d.val.symm (pt (z u))
  have hm (u) (hu : u ∈ Icc (0:ℝ) 1) := ht (z u) (lineRadial ha hx hy hu)
  have hsrc (u) (hu : u ∈ Icc (0:ℝ) 1) : c u ∈ d.val.source := d.val.map_target (hm u hu)
  have hcoord (u) (hu : u ∈ Icc (0:ℝ) 1) : (d.val (c u)).val = z u :=
    congrArg Subtype.val (d.val.right_inv (hm u hu))
  have hc : ContinuousOn c (Icc (0:ℝ) 1) := by
    have hz : Continuous (fun u => pt (z u)) :=
      ((AffineMap.contDiff_lineMap (n := 1) x y).continuous).subtype_mk _
    exact d.val.symm.continuousOn.comp hz.continuousOn hm
  have hreg : CoordinateC1On t.S c (Icc 0 1) := by
    intro u hu
    refine ⟨d.val,d.property,hsrc u hu,z,(AffineMap.contDiff_lineMap x y).contDiffAt,
      (hcoord u hu).symm,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using hcoord v hv
  let γ : PiecewiseC1Curve t.S 0 1 := {
    ordered := zero_le_one
    toFun := c
    continuousOn := hc
    pieces := 1
    node := ![0,1]
    monotone_node := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *
    first_node := rfl
    last_node := rfl
    regular := by intro i; fin_cases i; exact hreg }
  have hs (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : speed t.g γ u ≤ L * dist x y := by
    have hu' := Ioo_subset_Icc_self hu
    have hJ := Icc_mem_nhds hu.1 hu.2
    have heq : (fun v => (d.val (c v)).val) =ᶠ[𝓝[Icc (0:ℝ) 1] u] z :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcoord
    have hvel := PiecewiseCurves.velocity_eq_coordinateExtension
      (hc.continuousAt hJ) hJ d.val d.property (hsrc u hu')
      (AffineMap.contDiff_lineMap x y).contDiffAt heq
    have H := (hb (z u) (lineRadial ha hx hy hu') (hsrc u hu') (velocity t.S c u)).2
    rw [hvel,LinearEquiv.apply_symm_apply,AffineMap.hasDerivAt_lineMap.deriv,← dist_eq_norm,
      dist_comm y x] at H
    change tangentNorm t.g (c u) (velocity t.S c u) ≤ _
    rw [hvel,AffineMap.hasDerivAt_lineMap.deriv]
    exact H
  have hl : length t.g γ ≤ L * dist x y := by
    have H := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (PiecewiseCurves.speed_integrable t.g γ)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => L * dist x y)
        MeasureTheory.volume 0 1) hs
    simpa only [length,intervalIntegral.integral_const,sub_zero,one_smul] using H
  have H := (lengthDistance_le_length t.g γ).trans hl
  change lengthDistance t.g (c 0) (c 1) ≤ _ at H
  simp only [c,z,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at H
  exact H

theorem minimizers (t : Slice n ρ K) (p : t.X) :
    MinimizingGeodesicsFrom t.g t.C t.F p := by
  have H := Support.Geodesics.complete t.S t.g t.C t.lc
  exact (H.2 (H.1 t.compact)).2 t.F t.flow p

theorem lower (t : Slice n ρ K) (d : TangentIndex t.S) (p : t.X)
    (ha : 0 < a) (hL : 0 < L)
    (hb : ∀ x, dist x p < 4*a → x ∈ d.val.source ∧ BoundsAt t d L x)
    (x y : t.X) (hx : dist x p ≤ a) (hy : dist y p ≤ a) :
    dist (d.val x).val (d.val y).val ≤ L * dist x y := by
  obtain ⟨_,γ,h0,h1,_,_,_,_,_,hlen,_⟩ := minimizers t x y
  have hnear (u) (hu : u ∈ Icc (0:ℝ) 1) : dist (γ u) p < 4*a := by
    have H := (lengthDistance_le_length t.g _).trans
      (NormalMinimality.length_restrict_le t.g γ le_rfl hu.1 hu.2)
    change dist (γ 0) (γ u) ≤ length t.g γ at H
    change length t.g γ = dist x y at hlen
    rw [h0,hlen] at H
    linarith [dist_triangle (γ u) x p,dist_comm (γ u) x,dist_triangle x p y,dist_comm p y]
  have H := LocalCurveTrapping.coordinate_displacement_le_length t.g d hL.le γ zero_le_one
    le_rfl (fun u hu => (hb _ (hnear u hu)).1)
    (fun u hu v => ((hb _ (hnear u hu)).2 _ v).1)
  rw [h0,h1,hlen,← dist_eq_norm,dist_comm] at H
  exact H

theorem normalInner (t : Slice n ρ K) (p : t.X)
    (E : SmoothManifolds.TangentData.TangentSpace t.S p ≃ₗ[ℝ] Euclidean n)
    (he : IsOrthonormalCoordinates t.g p E) (c : ModelChart n .euclidean t.X)
    (hc : IsNormalChart t.g t.F p E ρ c) (ha : 0 < a) (har : 4*a < ρ) (hL : 0 < L)
    (hb : ∀ z, radial z < 4*a → BoundsAt t ⟨c,hc.2.1⟩ L (c.symm (pt z))) :
    Inner a L p (fun z => c.symm (pt z)) := by
  let d : TangentIndex t.S := ⟨c,hc.2.1⟩
  let f := fun z => c.symm (pt z)
  have norm (z) : tangentNorm t.g p (E.symm z) = radial z := orthonormal_norm_formula _ _ _ he z
  have ht (z) (hz : radial z ≤ a) : pt z ∈ c.target := by
    rw [hc.2.2.2.2.1]
    change tangentNorm t.g p (E.symm z) < ρ
    rw [norm]; linarith
  have hr (z) (hz : radial z ≤ a) : dist (f z) p = radial z := by
    have hm : tangentNorm t.g p (E.symm z) < ρ := by rw [norm]; linarith
    have H := ModelPolarDomains.normal_chart_distance t.g t.C t.lc t.F t.flow p E ρ c hc _ hm
    have eq : fiberExponential t.F p (E.symm z) = f z := (hc.2.2.2.2.2 (pt z) hm).2
    rw [eq,norm] at H
    rw [dist_comm]
    exact H
  have inv (x) (hx : dist x p < 4*a) : ∃ z, radial z = dist x p ∧ f z = x := by
    obtain ⟨v,γ,_,_,hv,_,_,_,hn,hd,_⟩ := minimizers t p x
    have H : tangentNorm t.g p v = dist x p := by
      rw [dist_comm]; exact hn.symm.trans hd
    have heq : radial (E v) = dist x p := by rw [← norm,E.symm_apply_apply,H]
    refine ⟨E v,heq,?_⟩
    have h' : tangentNorm t.g p (E.symm (E v)) < ρ := by rw [norm,heq]; linarith
    have hh := (hc.2.2.2.2.2 (pt (E v)) h').2
    change fiberExponential t.F p (E.symm (E v)) = f (E v) at hh
    rw [E.symm_apply_apply,hv] at hh
    exact hh.symm
  refine ⟨?_,hr,?_,Set.Subset.antisymm ?_ ?_⟩
  · have h0 : radial (0 : Euclidean n) = 0 := by simp [radial]
    exact dist_eq_zero.mp ((hr 0 (h0.trans_le ha.le)).trans h0)
  · intro x y hx hy
    refine ⟨?_,straight t d ha ht (fun z hz => hb z (by linarith)) x y hx hy⟩
    have near (u) (hu : dist u p < 4*a) : u ∈ c.source ∧ BoundsAt t d L u := by
      obtain ⟨z,hz,rfl⟩ := inv u hu
      refine ⟨c.map_target ?_,hb z (by linarith)⟩
      rw [hc.2.2.2.2.1]
      change tangentNorm t.g p (E.symm z) < ρ
      rw [norm]; linarith
    have H := lower t d p ha hL near (f x) (f y) ((hr x hx).trans_le hx) ((hr y hy).trans_le hy)
    change dist (c (c.symm (pt x))).val (c (c.symm (pt y))).val ≤ _ at H
    rw [c.right_inv (ht x hx),c.right_inv (ht y hy)] at H
    exact H
  · rintro _ ⟨v,hv,rfl⟩
    exact mem_ball.mpr ((hr v (le_of_lt hv)).trans_lt hv)
  · intro x hx
    have h := mem_ball.mp hx
    obtain ⟨z,hz,hx⟩ := inv x (by linarith)
    exact ⟨z,hz.trans_lt h,hx⟩

theorem uniformCharts (hρ : 0 < ρ) (s : ℕ → Slice n ρ K) :
    ∃ a L, 0 < a ∧ 4*a < ρ ∧ 0 < L ∧ Charts s a L := by
  obtain ⟨r,B,hr,hrρ,h⟩ := Support.NormalBounds.estimate n ρ hρ K
  let b := |B 0| + 1
  have hb : 1 ≤ b := by unfold b; linarith [abs_nonneg (B 0)]
  have hb' : B 0 ≤ b := by unfold b; linarith [le_abs_self (B 0)]
  have hl : 0 < factor n b := by unfold factor b; positivity
  have ha : 0 < r/4 := by positivity
  have har : 4*(r/4) < ρ := by linarith
  refine ⟨r/4,factor n b,ha,har,hl,?_⟩
  intro i p
  let t := s i
  obtain ⟨E,he⟩ := orthonormal_coordinates_exist t.g p
  obtain ⟨c,hc⟩ := t.normal p E he
  refine ⟨fun z => c.symm (pt z),⟨E,he,c,hc,fun _ => rfl⟩,
    normalInner t p E he c hc ha har hl ?_⟩
  intro z hz hx v
  have H := h t.S t.g t.C t.T t.F t.lc t.curv t.flow t.normal t.bound p E he c hc
  have hm : tangentNorm t.g p (E.symm z) < r := by
    rw [orthonormal_norm_formula _ _ _ he]
    change radial z < r
    linarith
  refine comparison t ⟨c,hc.2.1⟩ _ hx b hb ?_ ?_ v
  · intro j k
    have h' := (H.1 j k).2 0 z hm
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h'
    exact h'.trans hb'
  · intro j k
    have h' := (H.2 j k).2 0 z hm
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h'
    exact h'.trans hb'

end IndexGeometry.GEO12.MetricLimit

namespace IndexGeometry.GEO12.Support.MetricLimit
open IndexGeometry.GEO12.MetricLimit

theorem compactness : Specs.IndexGeometry.GEO12.MetricLimit.compactness := by
  intro n ρ hρ K s
  obtain ⟨a,L,ha,har,hL,hc⟩ := uniformCharts hρ s
  exact ⟨fun i => sliceMetric (s i),fun _ _ _ => rfl,conclusionOfCharts ha har hL hc⟩

end IndexGeometry.GEO12.Support.MetricLimit

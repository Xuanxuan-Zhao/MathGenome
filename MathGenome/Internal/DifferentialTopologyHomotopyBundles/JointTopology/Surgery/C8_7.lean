import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_7
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace JointTopology.Surgery.C8_7
open Whitney SmoothManifolds MapClasses RegularLevels
  Filter Topology Set
noncomputable section

set_option maxHeartbeats 160000
variable {n m : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

structure Frame (n : ℕ) (M : Type) [TopologicalSpace M] where
  c : ModelChart n .euclidean M
  all : c.source = univ

def Frame.space [T2Space M] [SecondCountableTopology M] (a : Frame n M) :=
  singleChartManifold a.c a.all

lemma Frame.mem [T2Space M] [SecondCountableTopology M] (a : Frame n M) :
    a.c ∈ a.space.smoothStructure.val := singleChartManifold_chart_mem _ _

lemma Frame.atPt (a : Frame n M) (x : M) : x ∈ a.c.source := by simp [a.all]

section
variable [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
  (a : Frame n M) (b : Frame m N) (f : M → N)

lemma smooth (hf : Continuous f) (F : Euclidean n → Euclidean m)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (he : ∀ x, F (a.c x).val = (b.c (f x)).val) :
    IsSmooth a.space b.space f := by
  intro x
  exact (manifoldContDiffAt_iff_oneChart _ _ _ a.space.smoothStructure.property.1
    b.space.smoothStructure.property.1 f x).2
    ⟨hf.continuousAt, a.c, a.mem, b.c, b.mem, a.atPt x, b.atPt _, univ, isOpen_univ,
      mem_univ _, F, hF.contDiffOn, Eventually.of_forall he⟩

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
lemma deriv (x : M) (F : Euclidean n → Euclidean m) (L : Euclidean n →L[ℝ] Euclidean m)
    (hF : HasFDerivAt F L (a.c x).val) (he : ∀ y, F (a.c y).val = (b.c (f y)).val) :
    FiniteRegularityData.chartDerivative a.c b.c f x = L :=
  FiniteRegularity.coordinateDerivative_eq a.c _ x (a.atPt x) L ⟨F,hF,Eventually.of_forall he⟩

lemma subm (hf : IsSmooth a.space b.space f)
    (h : ∀ x, Function.Surjective (FiniteRegularityData.chartDerivative a.c b.c f x)) :
    MapClassData.IsSubmersion a.space b.space f := by
  intro x
  exact (chart_invariants _ _ f (manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf) x
    a.c b.c a.mem b.mem (a.atPt _) (b.atPt _)).2.2.mpr (h x)
end

def std (n : ℕ) : Frame n (Euclidean n) :=
  ⟨(Homeomorph.Set.univ (Euclidean n)).symm.toOpenPartialHomeomorph, rfl⟩

lemma openUpper (n : ℕ) : IsOpen (upper n) := isOpen_lt continuous_const (continuous_apply _)
lemma closedFace (n : ℕ) : IsClosed (face n) := isClosed_eq (continuous_apply _) continuous_const
lemma upNE (n : ℕ) : (upper n).Nonempty := ⟨fun _ => 1, (zero_lt_one : (0 : ℝ) < 1)⟩

def up (n : ℕ) : Frame (n+1) (upper n) := by
  letI : Nonempty (upper n) := (upNE n).to_subtype
  exact ⟨((Homeomorph.Set.univ (Euclidean (n+1))).symm.isOpenEmbedding.comp
    (openUpper n).isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _ , rfl⟩

def ins (n : ℕ) : Euclidean n →L[ℝ] Euclidean (n+1) :=
  ContinuousLinearMap.pi (Fin.cons (α := fun _ : Fin (n+1) => Euclidean n →L[ℝ] ℝ)
    0 (fun i => ContinuousLinearMap.proj i))

@[simp] lemma ins_zero (x : Euclidean n) : ins n x 0 = 0 := by simp [ins]
@[simp] lemma ins_succ (x : Euclidean n) (i : Fin n) : ins n x i.succ = x i := by simp [ins]

lemma recover (x : face n) : ins n (fun i => x.val i.succ) = x.val := by
  funext i
  cases i using Fin.cases with
  | zero => exact (ins_zero _).trans x.property.symm
  | succ j => exact ins_succ _ _

def downHome (n : ℕ) : face n ≃ₜ Euclidean n where
  toFun x i := x.val i.succ
  invFun x := ⟨ins n x, ins_zero x⟩
  left_inv x := Subtype.ext (recover x)
  right_inv x := funext (ins_succ x)
  continuous_toFun := continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := (ins n).continuous.subtype_mk _

def down (n : ℕ) : Frame n (face n) :=
  ⟨((downHome n).trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph, rfl⟩

def piece {s : Set (Euclidean m)} (a : Frame n s) (hne : s.Nonempty)
    (hc : IsLocallyClosed s) (L : Euclidean n →L[ℝ] Euclidean m)
    (hi : Function.Injective L) (he : ∀ x : s, L (a.c x).val = x.val) :
    Stratum (std m).space := by
  have hs := smooth a (std m) Subtype.val continuous_subtype_val L L.contDiff he
  refine ⟨s,hne,hc,n,.euclidean,a.space,intrinsicBoundary_euclidean _,
    hs,Subtype.val_injective,?_,IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
  intro x
  apply (chart_invariants a.space (std m).space Subtype.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hs) x a.c (std m).c a.mem (std m).mem
    (a.atPt _) ((std m).atPt _)).2.1.mpr
  rw [deriv a (std m) Subtype.val x L L L.hasFDerivAt he]
  exact hi

def lo (n : ℕ) := piece (down n) ⟨0,rfl⟩ (closedFace n).isLocallyClosed (ins n)
  (by intro x y h; funext i; simpa using congrFun h i.succ) recover

def hi (n : ℕ) := piece (up n) (upNE n) (openUpper n).isLocallyClosed
  (ContinuousLinearMap.id ℝ _) Function.injective_id (fun _ => rfl)

def t (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
lemma tpos (i : ℕ) : 0 < t i := by unfold t; positivity
lemma tlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma frontier (n : ℕ) : face n ⊆ relativeClosure (half n) (upper n) \ upper n := by
  intro x hx
  change x 0 = 0 at hx
  refine ⟨⟨hx.ge, ?_⟩, not_lt_of_ge hx.le⟩
  apply mem_closure_of_tendsto (b := atTop) (f := fun i j => x j + t i)
  · exact tendsto_pi_nhds.mpr fun j => by simpa using ((tendsto_const_nhds (x := x j)).add tlim)
  · exact Eventually.of_forall fun i => show 0 < x 0 + t i by simpa [hx] using tpos i

def parts (n : ℕ) : Bool → Stratum (std (n+1)).space
  | false => lo n
  | true => hi n

lemma incidentOnly (i j : Bool) (h : Incident (half n) (parts n i) (parts n j)) :
    i = false ∧ j = true := by
  cases i <;> cases j
  · exact (h.1 rfl).elim
  · exact ⟨rfl,rfl⟩
  · obtain ⟨x,hx,_,hc⟩ := h.2
    change x ∈ closure (face n) at hc
    rw [(closedFace n).closure_eq] at hc
    exact ((ne_of_gt (show 0 < x 0 from hx)) hc).elim
  · exact (h.1 rfl).elim

def strat (n : ℕ) : Stratification (std (n+1)).space (half n) Bool where
  noBoundary := intrinsicBoundary_euclidean _
  locallyClosed := (isClosed_le continuous_const (continuous_apply 0) :
    IsClosed {x : Euclidean (n+1) | 0 ≤ x 0}).isLocallyClosed
  piece := parts n
  cover := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      cases i
      · exact (show x 0 = 0 from h).ge
      · exact (show 0 < x 0 from h).le
    · intro h
      rcases (show 0 ≤ x 0 from h).eq_or_lt with e|e
      · exact ⟨false,e.symm⟩
      · exact ⟨true,e⟩
  disjoint := by
    intro i j hij
    have hd : Disjoint (face n) (upper n) :=
      disjoint_left.mpr fun x hx hy => (ne_of_gt (show 0 < x 0 from hy)) hx
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  locallyFinite := locallyFinite_of_finite _
  frontier := by
    intro i j h
    obtain ⟨rfl,rfl⟩ := incidentOnly i j h
    exact ⟨frontier n, Nat.lt_succ_self n⟩

lemma full {k : ModelKind} {S : Manifold n k M} (B : Stratum S)
    (h : B.dim = n) (c : ModelChart n k M) (hc : c ∈ S.smoothStructure.val)
    (x : B.carrier) (hx : x.val ∈ c.source) : tangentPlane c B x = ⊤ := by
  let e := Classical.choose (B.smooth.smoothStructure.property.1.1 x)
  have he := Classical.choose_spec (B.smooth.smoothStructure.property.1.1 x)
  have inj := (chart_invariants B.smooth S Subtype.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top B.embedded.1) x e c he.1 hc he.2 hx).2.1.mp
      (B.embedded.2.2.1 x)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (FiniteRegularityData.chartDerivative e c Subtype.val x).toLinearMap)
    (by rw [h])).mp inj
  apply top_unique
  intro v _
  obtain ⟨u,hu⟩ := surj (WithLp.ofLp v)
  exact ⟨_,⟨u,hu⟩,rfl⟩

lemma pieces (n : ℕ) : Pieces (strat n) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i j h
  obtain ⟨rfl,rfl⟩ := incidentOnly i j h
  intro a c hc ha
  have topLim : ∀ (b : ℕ → ((strat n).piece true).carrier) τ,
      TangentLimit c ((strat n).piece true) a.val b τ → τ = ⊤ := by
    intro b τ H
    apply Submodule.starProjection_inj.mp
    apply tendsto_nhds_unique H.2
    apply tendsto_const_nhds.congr'
    filter_upwards [H.1.eventually (c.open_source.eventually_mem ha)] with l hl
    exact congrArg (fun P : Plane (n+1) => P.starProjection)
      (full ((strat n).piece true) rfl c hc (b l) hl).symm
  constructor
  · intro b τ H
    rw [topLim b τ H]
    exact le_top
  · intro b τ H p hp l hl
    rw [topLim b τ H]
    exact le_top

local notation "J" => FiniteRegularityData.chartDerivative

lemma fiber_mem {k l : ModelKind} {S : Manifold n k M} {T : Manifold m l N}
    (A : Stratum S) (P : Stratum T) (r : A.carrier → P.carrier)
    (hr : IsSmooth A.smooth P.smooth r) (x : A.carrier)
    (c : ModelChart n k M) (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    (e : ModelChart A.dim A.kind A.carrier) (he : e ∈ A.smooth.smoothStructure.val)
    (hex : x ∈ e.source)
    (d : ModelChart P.dim P.kind P.carrier) (hd : d ∈ P.smooth.smoothStructure.val)
    (hdx : r x ∈ d.source) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ fiberPlane c A P r x ↔
      ∃ w, J e d r x w = 0 ∧ J e c Subtype.val x w = v.ofLp := by
  let a := Classical.choose (A.smooth.smoothStructure.property.1.1 x)
  let b := Classical.choose (P.smooth.smoothStructure.property.1.1 (r x))
  have ha := Classical.choose_spec (A.smooth.smoothStructure.property.1.1 x)
  have hb := Classical.choose_spec (P.smooth.smoothStructure.property.1.1 (r x))
  let U := FiniteRegularity.transitionLinearEquiv ⊤ le_top _
    A.smooth.smoothStructure.property.1 x a e ha.1 he ha.2 hex
  let V := FiniteRegularity.transitionLinearEquiv ⊤ le_top _
    P.smooth.smoothStructure.property.1 (r x) d b hd hb.1 hdx hb.2
  have eqr (w) : J a b r x w = V (J e d r x (U w)) := by
    rw [FiniteRegularity.chartDerivative_changeCharts ⊤ le_top _ _
      A.smooth.smoothStructure.property.1 P.smooth.smoothStructure.property.1
      r hr x a e b d ha.1 he hb.1 hd ha.2 hex hb.2 hdx]
    rfl
  have eqi (w) : J a c Subtype.val x w = J e c Subtype.val x (U w) := by
    rw [FiniteRegularity.chartDerivative_changeCharts ⊤ le_top _ _
      A.smooth.smoothStructure.property.1 S.smoothStructure.property.1
      Subtype.val A.embedded.1 x a e c c ha.1 he hc hc ha.2 hex hx hx,
      FiniteRegularity.chartDerivative_id c _ hx]
    rfl
  change (∃ y : Euclidean n, (∃ w, J a b r x w = 0 ∧ J a c Subtype.val x w = y) ∧
    WithLp.toLp 2 y = v) ↔ _
  constructor
  · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨U w,V.injective ((eqr w).symm.trans (hw.trans (map_zero V).symm)),(eqi w).symm⟩
  · rintro ⟨u,hu,heq⟩
    obtain ⟨w,rfl⟩ := U.surjective u
    exact ⟨v.ofLp,⟨w,by rw [eqr,hu,map_zero],(eqi w).trans heq⟩,rfl⟩

lemma cubicCD : ContDiff ℝ (⊤ : ℕ∞) cubic := by
  unfold cubic
  exact contDiff_pi.mpr fun _ => (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).mul
    (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2).add ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2))

lemma cubicD (x : Euclidean 2) : HasFDerivAt cubic (fderiv ℝ cubic x) x :=
  (cubicCD.differentiable (by simp) x).hasFDerivAt

lemma evalD (x v : Euclidean 2) (i : Fin 1) :
    fderiv ℝ cubic x v i = (3*x 0^2 + x 1^2)*v 0 + 2*x 0*x 1*v 1 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (cubic x)).comp x (cubicD x)
  have a := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have b := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have h' := a.mul ((a.mul a).add (b.mul b))
  have eq := h.unique (by
    simp only [Function.comp_def,cubic,pow_two]
    exact h' : HasFDerivAt _ (_ : Euclidean 2 →L[ℝ] ℝ) x)
  have hv := DFunLike.congr_fun eq v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply] at hv
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi,hv]
  ring

def lowerMap (_x : face 1) : face 0 := ⟨0,rfl⟩
lemma lowerEq (x : face 1) : (lowerMap x).val = cubic x.val := by
  have hx : x.val 0 = 0 := x.property
  funext i
  change 0 = x.val 0 * _
  rw [hx,zero_mul]

def upperMap (x : upper 1) : upper 0 :=
  ⟨cubic x.val, show 0 < x.val 0 * (x.val 0 ^ 2 + x.val 1 ^ 2) by
    have hx : 0 < x.val 0 := x.property
    positivity⟩

lemma smoothLo : IsSmooth (down 1).space (down 0).space lowerMap :=
  smooth (down 1) (down 0) lowerMap continuous_const (fun _ => 0)
    contDiff_const (fun _ => Subsingleton.elim _ _)

lemma smoothHi : IsSmooth (up 1).space (up 0).space upperMap :=
  smooth (up 1) (up 0) upperMap
    ((cubicCD.continuous.comp continuous_subtype_val).subtype_mk _) cubic cubicCD (fun _ => rfl)

lemma upperD (x : upper 1) :
    J (up 1).c (up 0).c upperMap x = fderiv ℝ cubic x.val :=
  deriv (up 1) (up 0) upperMap x cubic _ (cubicD x.val) (fun _ => rfl)

lemma stratified : IsStratifiedMap (strat 1) (strat 0) cubic := by
  refine ⟨smooth (std 2) (std 1) cubic cubicCD.continuous cubic cubicCD (fun _ => rfl),?_⟩
  intro i
  cases i
  · exact ⟨false,lowerMap,lowerEq,smoothLo,subm (down 1) (down 0) lowerMap smoothLo
      (fun _ _ => ⟨0,Subsingleton.elim _ _⟩)⟩
  · refine ⟨true,upperMap,fun _ => rfl,smoothHi,subm (up 1) (up 0) upperMap smoothHi ?_⟩
    intro x
    rw [upperD]
    intro y
    have hx : 0 < x.val 0 := x.property
    have h : 0 < 3*x.val 0^2 + x.val 1^2 := by positivity
    refine ⟨![y 0 / (3*x.val 0^2 + x.val 1^2),0],?_⟩
    funext i
    rw [evalD,show i = 0 by fin_cases i; rfl]
    simp [mul_div_cancel₀ _ h.ne']

lemma slope_iff (v : EuclideanSpace ℝ (Fin 2)) : v ∈ slope ↔ v 1 = -2*v 0 := by
  rw [slope,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    simp [mul_comm]
  · intro h
    refine ⟨v 0,?_⟩
    ext i
    fin_cases i <;> simp [h,mul_comm]

lemma vertical (x : face 1) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ fiberPlane (std 2).c (lo 1) (lo 0) lowerMap x ↔ v 0 = 0 := by
  have H := fiber_mem (lo 1) (lo 0) lowerMap smoothLo x (std 2).c (std 2).mem
    ((std 2).atPt _) (down 1).c (down 1).mem ((down 1).atPt _)
    (down 0).c (down 0).mem ((down 0).atPt _) v
  rw [H]
  change (∃ w : Euclidean 1, J (down 1).c (down 0).c lowerMap x w = 0 ∧
    J (down 1).c (std 2).c Subtype.val x w = v.ofLp) ↔ _
  rw [deriv (down 1) (std 2) Subtype.val x (ins 1) (ins 1) (ins 1).hasFDerivAt recover]
  constructor
  · rintro ⟨w,_,hw⟩
    exact (congrFun hw 0).symm.trans (ins_zero w)
  · intro hv
    exact ⟨_,Subsingleton.elim _ _,recover (n := 1) ⟨v.ofLp,hv⟩⟩

lemma diagonal (x : upper 1) (hx : x.val 0 = x.val 1) :
    fiberPlane (std 2).c (hi 1) (hi 0) upperMap x = slope := by
  ext v
  have H := fiber_mem (hi 1) (hi 0) upperMap smoothHi x (std 2).c (std 2).mem
    ((std 2).atPt _) (up 1).c (up 1).mem ((up 1).atPt _)
    (up 0).c (up 0).mem ((up 0).atPt _) v
  rw [H,slope_iff]
  change (∃ w : Euclidean 2, J (up 1).c (up 0).c upperMap x w = 0 ∧
    J (up 1).c (std 2).c Subtype.val x w = v.ofLp) ↔ _
  rw [upperD,deriv (up 1) (std 2) Subtype.val x id (ContinuousLinearMap.id ℝ _)
    (hasFDerivAt_id _) (fun _ => rfl)]
  change (∃ w, fderiv ℝ cubic x.val w = 0 ∧ w = v.ofLp) ↔ _
  simp only [exists_eq_right]
  have hp : 0 < x.val 0 := x.property
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [evalD,← hx] at h0
    change (3*x.val 0^2 + x.val 0^2)*v 0 + 2*x.val 0*x.val 0*v 1 = 0 at h0
    apply mul_left_cancel₀ (show 2*x.val 0^2 ≠ 0 by positivity)
    linarith
  · intro hv
    funext i
    rw [evalD,← hx]
    change (3*x.val 0^2 + x.val 0^2)*v 0 + 2*x.val 0*x.val 0*v 1 = 0
    rw [hv]
    ring

def origin : face 1 := ⟨0,rfl⟩
def seqPt (i : ℕ) : upper 1 := ⟨fun _ => t i,tpos i⟩

lemma approaches : Tendsto (fun i => (seqPt i).val) atTop (𝓝 origin.val) :=
  tendsto_pi_nhds.mpr fun _ => tlim

lemma limitPlane : PlaneLimit
    (fun i => fiberPlane (std 2).c (hi 1) (hi 0) upperMap (seqPt i)) slope := by
  have h : (fun i => fiberPlane (std 2).c (hi 1) (hi 0) upperMap (seqPt i)) =
      fun _ : ℕ => slope := funext fun i => diagonal (seqPt i) rfl
  rw [h]
  exact tendsto_const_nhds

lemma misses : ¬ fiberPlane (std 2).c (lo 1) (lo 0) lowerMap origin ≤ slope := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0,1] : Euclidean 2)
  have hv := (slope_iff v).mp (h ((vertical origin v).mpr rfl))
  change (1 : ℝ) = -2*0 at hv
  norm_num at hv

lemma fails : ¬ IsThomMap (strat 1) (strat 0) cubic := by
  intro h
  have inc : Incident (half 1) (lo 1) (hi 1) := by
    have hf := frontier 1 origin.property
    refine ⟨?_,origin.val,origin.property,hf.1⟩
    intro he
    exact hf.2 (he ▸ (show origin.val ∈ (lo 1).carrier from origin.property) :
      origin.val ∈ (hi 1).carrier)
  exact misses (h.2 false true inc false true lowerMap upperMap lowerEq (fun _ => rfl)
    origin (std 2).c (std 2).mem ((std 2).atPt _) seqPt slope approaches limitPlane)

theorem thomFailure : exampleType :=
  ⟨(std 2).space,(std 1).space,(std 2).c,(std 1).c,strat 1,strat 0,
    ⟨(std 2).mem,rfl,fun _ => rfl⟩,⟨(std 1).mem,rfl,fun _ => rfl⟩,
    pieces 1,pieces 0,stratified,fails,lowerMap,upperMap,origin,seqPt,
    lowerEq,fun _ => rfl,rfl,fun i => ⟨tpos i,rfl⟩,approaches,
    vertical origin,diagonal,limitPlane,misses⟩

end
end JointTopology.Surgery.C8_7

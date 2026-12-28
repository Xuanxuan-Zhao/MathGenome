import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_3
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace JointTopology.FrontierExamples
open SmoothManifolds Whitney RegularLevels Set Filter Topology
noncomputable section
open SmoothManifolds.FiniteRegularityData
set_option maxHeartbeats 800000
variable {n d : ℕ} {S : Ambient n}

def img (L : E d →L[ℝ] E n) : Plane n :=
  (LinearMap.range L.toLinearMap).map (WithLp.linearEquiv 2 ℝ (E n)).symm.toLinearMap

lemma mem_img (L : E d →L[ℝ] E n) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ img L ↔ ∃ w, WithLp.toLp 2 (L w) = v := by
  constructor
  · rintro ⟨_, ⟨w,rfl⟩,rfl⟩
    exact ⟨w,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,rfl⟩

lemma param (hS : chart n ∈ S.smoothStructure.val)
    (s : Set (E n)) (hs : s.Nonempty) (hl : IsLocallyClosed s)
    (U : Set (E d)) (ho : IsOpen U) (F : E d → E n) (P : E n → E d)
    (hp : ContDiff ℝ (⊤ : ℕ∞) P) (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hpf : Function.LeftInverse P F)
    (hin : MapsTo F U s) (hout : MapsTo P s U) (hfp : ∀ x ∈ s, F (P x) = x) :
    ∃ A : Stratum S, A.carrier = s ∧ A.dim = d ∧
      ∀ x : A.carrier, tangentPlane (chart n) A x = img (fderiv ℝ F (P x.val)) := by
  let : Nonempty s := hs.to_subtype
  let H : s ≃ₜ U :=
    { toFun := fun x => ⟨P x.val,hout x.property⟩
      invFun := fun y => ⟨F y.val,hin y.property⟩
      left_inv := fun x => Subtype.ext (hfp _ x.property)
      right_inv := fun y => Subtype.ext (hpf _)
      continuous_toFun := (hp.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hf.continuousOn.domRestrict.subtype_mk _ }
  let J := (Homeomorph.Set.univ (E d)).symm
  let c : ModelChart d .euclidean s :=
    (J.isOpenEmbedding.comp (ho.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding)).toOpenPartialHomeomorph _
  have hc : c.source = univ := rfl
  let R := singleChartManifold c hc
  have hm : c ∈ R.smoothStructure.val := singleChartManifold_chart_mem c hc
  have hx (x : s) : x ∈ c.source := mem_univ _
  have smooth : IsSmooth R S Subtype.val := by
    intro x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ R.smoothStructure.property.1
      S.smoothStructure.property.1 Subtype.val x).mpr
    exact ⟨continuous_subtype_val.continuousAt,c,hm,chart n,hS,hx x,mem_univ _,
      U,ho,hout x.property,F,hf,Eventually.of_forall fun y => hfp _ y.property⟩
  have df (x : s) := (hf.contDiffAt (ho.mem_nhds (hout x.property))).differentiableAt (by simp)
  have eq (x : s) : chartDerivative c (chart n) Subtype.val x = fderiv ℝ F (P x.val) :=
    FiniteRegularity.coordinateDerivative_eq c _ x (hx x) _
      ⟨F,(df x).hasFDerivAt,Eventually.of_forall fun y => hfp _ y.property⟩
  have emb : IsSmoothEmbedding R S Subtype.val := by
    refine ⟨smooth,Subtype.val_injective,?_,IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
    intro x
    apply (MapClasses.chart_invariants R S Subtype.val
      (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) smooth) x c (chart n) hm hS (hx x) (mem_univ _)).2.1.mpr
    rw [eq]
    have h := ((hp.differentiable (by simp) (F (P x.val))).hasFDerivAt.comp
      (P x.val) (df x).hasFDerivAt).fderiv
    rw [show P ∘ F = id from funext hpf, fderiv_id] at h
    exact Function.LeftInverse.injective (g := fderiv ℝ P (F (P x.val)))
      (fun v => congrArg (fun L => L v) h.symm)
  refine ⟨⟨s,hs,hl,d,.euclidean,R,intrinsicBoundary_euclidean R,emb⟩,rfl,rfl,?_⟩
  intro x
  let e := Classical.choose (R.smoothStructure.property.1.1 x)
  have he := Classical.choose_spec (R.smoothStructure.property.1.1 x)
  change img (chartDerivative e (chart n) Subtype.val x) = _
  unfold img
  rw [EuclideanTubular.chartDerivative_range_eq R Subtype.val S hS smooth x e c he.1 hm he.2 (hx x), eq]


lemma pair (A B : Stratum S) (ha : IsClosed A.carrier)
    (hd : A.dim < B.dim) (dis : Disjoint A.carrier B.carrier)
    (cl : closure B.carrier = A.carrier ∪ B.carrier) : PairStrata A B := by
  let p : Bool → Stratum S := Bool.rec A B
  refine ⟨cl,⟨intrinsicBoundary_euclidean S,cl ▸ isClosed_closure.isLocallyClosed,p,?_,?_,
    locallyFinite_of_finite _,?_⟩,rfl,rfl⟩
  · ext x; simp [mem_iUnion, Bool.exists_bool, p]
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  · intro i j h
    cases i <;> cases j
    · exact (h.1 rfl).elim
    · refine ⟨?_,hd⟩
      intro x hx
      exact ⟨⟨Or.inl hx,cl.symm ▸ (show x ∈ A.carrier ∪ B.carrier from Or.inl hx)⟩,
        disjoint_left.mp dis hx⟩
    · obtain ⟨x,hb,_,hx⟩ := h.2
      exact (disjoint_left.mp dis (ha.closure_eq ▸ (show x ∈ closure A.carrier from hx)) hb).elim
    · exact (h.1 rfl).elim

lemma osc {X : Type} [TopologicalSpace X] (g h : X → ℝ)
    (hg : Continuous g) (hh : ∀ x, g x ≠ 0 → ContinuousAt h x) :
    Continuous (fun x => g x * Real.sin (h x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : g x = 0
  · apply continuousAt_of_tendsto_nhds (y := 0)
    have ht : Tendsto (fun y => |g y|) (𝓝 x) (𝓝 0) := by
      simpa [hx] using (hg.abs.tendsto x)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg :
      Tendsto (fun y => -|g y|) (𝓝 x) (𝓝 0)) ht
    all_goals
      intro y
      have l : |g y * Real.sin (h y)| ≤ |g y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      first | exact (abs_le.mp l).1 | exact (abs_le.mp l).2
  exact hg.continuousAt.mul (Real.continuous_sin.continuousAt.comp (hh x hx))

lemma graphFacts (a b : Set (E n)) (i j : Fin n) (g : E n → ℝ)
    (hg : Continuous g) (ha : a = {z | z i = 0 ∧ z j = g z})
    (hb : b = {z | 0 < z i ∧ z j = g z})
    (approx : a ⊆ closure b) :
    IsClosed a ∧ IsLocallyClosed b ∧ Disjoint a b ∧ closure b = a ∪ b := by
  have he := isClosed_eq (continuous_apply j) hg
  have hc : IsClosed (a ∪ b) := by
    have eq : a ∪ b = {z | 0 ≤ z i} ∩ {z | z j = g z} := by
      ext z
      simp only [ha,hb,mem_union,mem_ofPred_eq,mem_inter_iff,le_iff_eq_or_lt,← or_and_right,eq_comm]
    rw [eq]
    exact (isClosed_le continuous_const (continuous_apply i)).inter he
  refine ⟨?_,?_,?_,subset_antisymm (closure_minimal subset_union_right hc)
    (union_subset approx subset_closure)⟩
  · rw [ha]
    exact (isClosed_eq (continuous_apply i) continuous_const).inter he
  · rw [hb]
    exact (isOpen_lt continuous_const (continuous_apply i)).isLocallyClosed.inter he.isLocallyClosed
  · rw [ha,hb]
    exact disjoint_left.mpr fun _ h k => k.1.ne h.1.symm

def t (i : ℕ) : ℝ := 1 / (((i : ℝ) + 1) * (2 * Real.pi))
lemma pos (i : ℕ) : 0 < t i := by unfold t; positivity
lemma lim : Tendsto t atTop (𝓝 0) := by
  unfold t; simpa only [div_mul_eq_div_div,zero_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 * Real.pi)
lemma trig (i : ℕ) : Real.sin (1 / t i) = 0 ∧ Real.cos (1 / t i) = 1 := by
  have e : 1 / t i = ((i+1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [t]
  rw [e]
  refine ⟨?_,Real.cos_nat_mul_two_pi _⟩
  convert Real.sin_nat_mul_pi ((i+1)*2) using 2
  push_cast
  ring

def path (y : ℝ) (r : ℝ) : E 3 := ![r,y,r * Real.sin (y/r)]
lemma pathCont (y : ℝ) : Continuous (path y) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const
  · exact osc id (fun r => y/r) continuous_id fun _ h => continuousAt_const.div continuousAt_id h

lemma curveFacts : IsClosed ({0} : Set (E 2)) ∧ IsLocallyClosed curve ∧
    Disjoint {0} curve ∧ closure curve = {0} ∪ curve := by
  apply graphFacts _ _ 0 1 (fun z => z 0 ^ 2 * Real.sin (1 / z 0)) _ _ rfl
  · rintro _ rfl
    apply mem_closure_of_tendsto (f := fun i => (![t i,0] : E 2)) (b := atTop)
    · apply tendsto_pi_nhds.mpr
      intro j
      fin_cases j
      · exact lim
      · exact tendsto_const_nhds
    · exact Eventually.of_forall fun i => ⟨pos i,by change 0 = t i ^ 2 * Real.sin (1 / t i); rw [(trig i).1,mul_zero]⟩
  · apply osc _ _ ((continuous_apply _).pow 2)
    intro x hx
    exact continuousAt_const.div (continuous_apply _).continuousAt (by exact fun h => hx (by simp [h]))
  · ext z
    simp only [mem_singleton_iff,mem_ofPred_eq]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,k⟩
      funext j
      fin_cases j
      · exact h
      · simpa [h] using k

lemma surfaceFacts : IsClosed axis ∧ IsLocallyClosed surface ∧
    Disjoint axis surface ∧ closure surface = axis ∪ surface := by
  apply graphFacts _ _ 0 2 (fun z => z 0 * Real.sin (z 1 / z 0)) _ _ rfl
  · rintro z ⟨h,k⟩
    have e : path (z 1) 0 = z := by
      funext i
      fin_cases i <;> simp [path,h,k]
    have ht := ((pathCont (z 1)).tendsto 0).comp lim
    rw [e] at ht
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun i => ⟨pos i,rfl⟩)
  · exact osc _ _ (continuous_apply _) fun _ h =>
      (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt h
  · ext z
    simp [axis,and_congr_right_iff]
    intro h
    simp [h]

def F (x : E 1) : E 2 := ![x 0, x 0 ^ 2 * Real.sin (1 / x 0)]
def G (x : E 2) : E 3 := ![x 0, x 1, x 0 * Real.sin (x 1 / x 0)]
def Y (x : E 1) : E 3 := ![0,x 0,0]
def pr (i : Fin n) : E n →L[ℝ] ℝ := ContinuousLinearMap.proj i
def slope : E 1 →L[ℝ] E 2 := ContinuousLinearMap.pi ![pr 0,-pr 0]
def plane : E 2 →L[ℝ] E 3 := ContinuousLinearMap.pi ![pr 0,pr 1,pr 1]
def vertical : E 1 →L[ℝ] E 3 := ContinuousLinearMap.pi ![0,pr 0,0]

lemma dF (x : E 1) (i : ℕ) (hx : x 0 = t i) : fderiv ℝ F x = slope := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi.mpr
  intro j
  have h : HasFDerivAt (fun z : E 1 => z 0) (pr 0) x := hasFDerivAt_apply _ _
  fin_cases j
  · exact h
  · have hn : x 0 ≠ 0 := hx ▸ (pos i).ne'
    have h' := (h.pow 2).mul ((hasDerivAt_inv hn).comp_hasFDerivAt x h).sin
    change HasFDerivAt (fun z : E 1 => z 0 ^ 2 * Real.sin (1 / z 0)) (-pr 0) x
    simp only [one_div]
    refine h'.congr_fderiv ?_
    ext v
    obtain ⟨hs,hc⟩ := trig i
    rw [one_div] at hs hc
    simp [Function.comp,hx,hs,hc]
    have := (pos i).ne'
    field_simp

lemma dG (x : E 2) (hx : 0 < x 0) (hy : x 1 = 0) : fderiv ℝ G x = plane := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi.mpr
  intro j
  have h (k : Fin 2) : HasFDerivAt (fun z : E 2 => z k) (pr k) x := hasFDerivAt_apply _ _
  fin_cases j
  · exact h 0
  · exact h 1
  · have h' := (h 0).mul ((h 1).mul ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x (h 0))).sin
    change HasFDerivAt (fun z : E 2 => z 0 * Real.sin (z 1 / z 0)) (pr 1) x
    simp only [div_eq_mul_inv]
    refine h'.congr_fderiv ?_
    ext v
    simp [Function.comp,hy]
    field_simp

lemma dY (x : E 1) : fderiv ℝ Y x = vertical := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasFDerivAt_const _ _
  · exact hasFDerivAt_apply _ _
  · exact hasFDerivAt_const _ _

lemma cd (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E n => x i) :=
  contDiff_apply _ _ _
lemma smoothF : ContDiffOn ℝ (⊤ : ℕ∞) F {x | 0 < x 0} := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (cd 0).contDiffOn
  · exact ((cd 0).contDiffOn.pow 2).mul
      ((contDiffOn_const.div (cd 0).contDiffOn (fun _ h => ne_of_gt h)).sin)
lemma smoothG : ContDiffOn ℝ (⊤ : ℕ∞) G {x | 0 < x 0} := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (cd 0).contDiffOn
  · exact (cd 1).contDiffOn
  · exact (cd 0).contDiffOn.mul
      (((cd 1).contDiffOn.div (cd 0).contDiffOn (fun _ h => ne_of_gt h)).sin)

lemma pointStratum {T : Ambient 2} (ht : chart 2 ∈ T.smoothStructure.val) :
    ∃ A : Stratum T, A.carrier = {0} ∧ A.dim = 0 ∧
      ∀ x : A.carrier, tangentPlane (chart 2) A x = ⊥ := by
  obtain ⟨A,ha,hd,h⟩ := param ht {0} (singleton_nonempty _)
    isClosed_singleton.isLocallyClosed (univ : Set (E 0)) isOpen_univ (fun _ => 0)
    (fun _ => 0) contDiff_const contDiffOn_const (fun _ => Subsingleton.elim _ _)
    (fun _ _ => rfl) (fun _ _ => trivial) (fun _ hx => Eq.symm hx)
  refine ⟨A,ha,hd,fun x => ?_⟩
  rw [h]
  exact eq_bot_iff.mpr fun v hv => by
    obtain ⟨w,rfl⟩ := (mem_img _ _).mp hv
    rw [Subsingleton.elim w 0,map_zero]
    exact Submodule.zero_mem _

lemma curveStratum {T : Ambient 2} (ht : chart 2 ∈ T.smoothStructure.val) :
    ∃ B : Stratum T, B.carrier = curve ∧ B.dim = 1 ∧
      ∀ x : B.carrier, ∀ i, x.val 0 = t i → tangentPlane (chart 2) B x = img slope := by
  have ne : curve.Nonempty := ⟨F ![1],one_pos,rfl⟩
  obtain ⟨B,hb,hd,h⟩ := param ht curve ne curveFacts.2.1 _
    (isOpen_lt continuous_const (continuous_apply 0)) F (fun z => ![z 0])
    (by apply contDiff_pi.mpr; intro i; fin_cases i; exact cd 0) smoothF
    (by intro x; funext i; fin_cases i; rfl)
    (fun _ hx => ⟨hx,rfl⟩) (fun _ hx => hx.1)
    (by intro z hz; funext i; fin_cases i; rfl; exact hz.2.symm)
  refine ⟨B,hb,hd,fun x i hi => ?_⟩
  rw [h,dF _ i hi]

lemma axisStratum {T : Ambient 3} (ht : chart 3 ∈ T.smoothStructure.val) :
    ∃ A : Stratum T, A.carrier = axis ∧ A.dim = 1 ∧
      ∀ x : A.carrier, tangentPlane (chart 3) A x = img vertical := by
  have ne : axis.Nonempty := ⟨0,rfl,rfl⟩
  obtain ⟨A,ha,hd,h⟩ := param ht axis ne surfaceFacts.1.isLocallyClosed univ isOpen_univ
    Y (fun z => ![z 1])
    (by apply contDiff_pi.mpr; intro i; fin_cases i; exact cd 1)
    (by apply contDiffOn_pi.mpr; intro i; fin_cases i
        · exact contDiffOn_const
        · exact (cd 0).contDiffOn
        · exact contDiffOn_const)
    (by intro x; funext i; fin_cases i; rfl)
    (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => trivial)
    (by intro z hz; funext i; fin_cases i; exact hz.1.symm; rfl; exact hz.2.symm)
  refine ⟨A,ha,hd,fun x => ?_⟩
  rw [h,dY]

lemma surfaceStratum {T : Ambient 3} (ht : chart 3 ∈ T.smoothStructure.val) :
    ∃ B : Stratum T, B.carrier = surface ∧ B.dim = 2 ∧
      ∀ x : B.carrier, x.val 1 = 0 → tangentPlane (chart 3) B x = img plane := by
  have ne : surface.Nonempty := ⟨G ![1,0],one_pos,rfl⟩
  obtain ⟨B,hb,hd,h⟩ := param ht surface ne surfaceFacts.2.1 _
    (isOpen_lt continuous_const (continuous_apply 0)) G (fun z => ![z 0,z 1])
    (by apply contDiff_pi.mpr; intro i; fin_cases i; exact cd 0; exact cd 1) smoothG
    (by intro x; funext i; fin_cases i <;> rfl)
    (fun _ hx => ⟨hx,rfl⟩) (fun _ hx => hx.1)
    (by intro z hz; funext i; fin_cases i; rfl; rfl; exact hz.2.symm)
  refine ⟨B,hb,hd,fun x hi => ?_⟩
  have hx : x.val ∈ surface := hb ▸ x.property
  rw [h,dG _ hx.1 hi]

lemma fixedLimit {P : ℕ → Plane n} {Q : Plane n} (h : ∀ i, P i = Q) :
    PlaneLimit P Q := by
  unfold PlaneLimit
  simp only [h]
  exact tendsto_const_nhds

def horiz : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ),0]

lemma missSlope : horiz ∉ img slope := by
  intro h
  obtain ⟨w,hw⟩ := (mem_img _ _).mp h
  have e := WithLp.toLp_injective 2 hw
  have a : w 0 = 1 := congrFun e 0
  have b : -(w 0) = 0 := congrFun e 1
  linarith

lemma missPlane : ¬ img vertical ≤ img plane := by
  intro h
  have m : WithLp.toLp 2 (vertical ![1]) ∈ img vertical :=
    (mem_img _ _).mpr ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := (mem_img _ _).mp (h m)
  have e := WithLp.toLp_injective 2 hw
  have a : w 1 = 1 := congrFun e 1
  have b : w 1 = 0 := congrFun e 2
  linarith

lemma horizontalSecant (i : ℕ) :
    secant (chart 2) 0 ![t i,0] = Submodule.span ℝ {horiz} := by
  change Submodule.span ℝ {WithLp.toLp 2 (![t i,0] : E 2) - (0 : EuclideanSpace ℝ (Fin 2))} = _
  rw [sub_zero]
  have e : WithLp.toLp 2 (![t i,0] : E 2) = t i • horiz := by
    apply (WithLp.linearEquiv 2 ℝ (E 2)).injective
    funext j
    fin_cases j
    · exact (mul_one (t i)).symm
    · exact (mul_zero (t i)).symm
  rw [e, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (pos i).ne')]

theorem failures : failuresType := by
  constructor
  · let T := singleChartManifold (chart 2) rfl
    have ht : chart 2 ∈ T.smoothStructure.val := singleChartManifold_chart_mem _ rfl
    obtain ⟨A,ha,da,ta⟩ := pointStratum ht
    obtain ⟨B,hb,db,tb⟩ := curveStratum ht
    let a : A.carrier := ⟨0,by rw [ha]; rfl⟩
    refine ⟨T,ht,A,B,ha,hb,da,db,?_,a,rfl,?_,?_⟩
    · apply pair
      · rw [ha]; exact curveFacts.1
      · rw [da,db]; decide
      · rw [ha,hb]; exact curveFacts.2.2.1
      · rw [ha,hb]; exact curveFacts.2.2.2
    · intro b τ _
      rw [ta]
      exact bot_le
    · intro h
      let b : ℕ → B.carrier := fun i => ⟨![t i,0],by
        rw [hb]
        refine ⟨pos i,?_⟩
        change 0 = t i ^ 2 * Real.sin (1 / t i)
        rw [(trig i).1,mul_zero]⟩
      have tl : TangentLimit (chart 2) B a.val b (img slope) := by
        refine ⟨tendsto_pi_nhds.mpr ?_,fixedLimit fun i => tb (b i) i rfl⟩
        intro j
        fin_cases j
        · exact lim
        · exact tendsto_const_nhds
      have inc := h b _ tl (fun _ => a) tendsto_const_nhds
        (Submodule.span ℝ {horiz}) (fixedLimit fun i => horizontalSecant i)
      exact missSlope (inc (Submodule.subset_span (mem_singleton horiz)))
  · let T := singleChartManifold (chart 3) rfl
    have ht : chart 3 ∈ T.smoothStructure.val := singleChartManifold_chart_mem _ rfl
    obtain ⟨A,ha,da,ta⟩ := axisStratum ht
    obtain ⟨B,hb,db,tb⟩ := surfaceStratum ht
    let a : A.carrier := ⟨0,by rw [ha]; exact ⟨rfl,rfl⟩⟩
    refine ⟨T,ht,A,B,ha,hb,da,db,?_,a,rfl,?_⟩
    · apply pair
      · rw [ha]; exact surfaceFacts.1
      · rw [da,db]; decide
      · rw [ha,hb]; exact surfaceFacts.2.2.1
      · rw [ha,hb]; exact surfaceFacts.2.2.2
    · intro h
      let b : ℕ → B.carrier := fun i => ⟨path 0 (t i),by rw [hb]; exact ⟨pos i,rfl⟩⟩
      have tl : TangentLimit (chart 3) B a.val b (img plane) := by
        refine ⟨?_,fixedLimit fun i => tb (b i) rfl⟩
        have e : path 0 0 = 0 := by
          funext i
          fin_cases i <;> simp [path]
        have l := ((pathCont 0).tendsto 0).comp lim
        rw [e] at l
        exact l
      exact missPlane (ta a ▸ h b _ tl)
end
end JointTopology.FrontierExamples

import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.BoundedSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LoebMeasurability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory MeasurableSpace Filter Set
namespace JointAnalysis.Loeb
universe u
variable {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]

private theorem betweenFinite {x y z : StarReal U}
    (hx : IsFiniteReal x) (hz : IsFiniteReal z) (h : x ≤ y) (k : y ≤ z) :
    IsFiniteReal y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  refine ⟨max a b, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (Germ.const_le (le_max_left a b))).trans ((abs_le.mp ha).1.trans h)
  · exact (k.trans (abs_le.mp hb).2).trans (Germ.const_le (le_max_right a b))

private theorem sumInterval (A : InternalSet U X) (w F : InternalFun U X ℝ)
    (hw : ∀ x ∈ realize A, 0 ≤ evalFun w x) (ht : IsFiniteReal (hfSum A w))
    (a b : ℝ) (hab : ∀ x ∈ realize A, standard U a ≤ evalFun F x ∧
      evalFun F x ≤ standard U b) :
    IsFiniteReal (hfSum A (w * F)) ∧
    a * st (hfSum A w) ≤ st (hfSum A (w * F)) ∧
    st (hfSum A (w * F)) ≤ b * st (hfSum A w) := by
  let scale (c : ℝ) := Germ.map₂ (fun r (f : X → ℝ) x => r * f x) (standard U c) w
  have ev (c : ℝ) (x : Star U X) : evalFun (scale c) x = standard U c * evalFun w x := by
    unfold scale
    obtain ⟨g,rfl⟩ := representative U _ w
    obtain ⟨y,rfl⟩ := representative U _ x
    rfl
  have prod (x : Star U X) : evalFun (w * F) x = evalFun w x * evalFun F x := by
    obtain ⟨g,rfl⟩ := representative U _ w
    obtain ⟨f,rfl⟩ := representative U _ F
    obtain ⟨y,rfl⟩ := representative U _ x
    rfl
  have lo : standard U a * hfSum A w ≤ hfSum A (w * F) := by
    rw [← (Hyperfinite.sumLinear A w w (standard U a)).2]
    apply Hyperfinite.sumMono
    intro x hx
    rw [ev, prod, mul_comm]
    exact mul_le_mul_of_nonneg_left (hab x hx).1 (hw x hx)
  have hi : hfSum A (w * F) ≤ standard U b * hfSum A w := by
    rw [← (Hyperfinite.sumLinear A w w (standard U b)).2]
    apply Hyperfinite.sumMono
    intro x hx
    rw [ev, prod, mul_comm (standard U b)]
    exact mul_le_mul_of_nonneg_left (hab x hx).2 (hw x hx)
  obtain ⟨ha,ea⟩ := stMul (finite_standard (U := U) a).1 ht
  obtain ⟨hb,eb⟩ := stMul (finite_standard (U := U) b).1 ht
  have hf := betweenFinite ha hb lo hi
  rw [(finite_standard a).2] at ea
  rw [(finite_standard b).2] at eb
  exact ⟨hf, ea ▸ stMono ha hf lo, eb ▸ stMono hf hb hi⟩


omit [Nonempty X] in
private theorem bisect (A : InternalSet U X) (F : InternalFun U X ℝ) (c : ℝ) :
    ∃ B D : InternalSet U X,
      (∀ x, x ∈ realize B ↔ x ∈ realize A ∧ evalFun F x ≤ standard U c) ∧
      (∀ x, x ∈ realize D ↔ x ∈ realize A ∧ standard U c < evalFun F x) := by
  obtain ⟨s,rfl⟩ := representative U _ A
  obtain ⟨f,rfl⟩ := representative U _ F
  refine ⟨starMk U (fun i => {x | x ∈ s i ∧ f i x ≤ c}),
    starMk U (fun i => {x | x ∈ s i ∧ c < f i x}), ?_, ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := representative U _ x
    exact eventually_and
  · intro x
    obtain ⟨y,rfl⟩ := representative U _ x
    exact eventually_and.trans (and_congr_right fun _ => Germ.coe_lt.symm)

private theorem partBounds {y : StarReal U} (hy : IsFiniteReal y) {a b : ℝ}
    (h : standard U a ≤ y ∧ y ≤ standard U b) : a ≤ st y ∧ st y ≤ b := by
  have l := stMono (finite_standard a).1 hy h.1
  have r := stMono hy (finite_standard b).1 h.2
  rw [(finite_standard a).2] at l
  rw [(finite_standard b).2] at r
  exact ⟨l,r⟩

open InternalMass

/-- At depth n both integrals on each cell lie between the endpoint
sums. Adding the cell errors costs at most one mesh times the mass. -/
private theorem meshBound {H : InternalSet U X} (w F : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    [MeasurableSpace (realize H)] (μ : Measure (realize H)) [IsFiniteMeasure μ]
    (data : ∀ A : InternalSet U X, realize A ⊆ realize H →
      MeasurableSet (trace H A) ∧ IsFiniteReal (hfSum A w) ∧
      μ.real (trace H A) = st (hfSum A w))
    (hi : Integrable (standardPartOn H F) μ)
    (n : ℕ) (A : InternalSet U X) (ha : realize A ⊆ realize H)
    (a b : ℝ) (hab : ∀ x ∈ realize A, standard U a ≤ evalFun F x ∧
      evalFun F x ≤ standard U b) :
    IsFiniteReal (hfSum A (w * F)) ∧
    |(∫ x in trace H A, standardPartOn H F x ∂μ) - st (hfSum A (w * F))| ≤
      (b - a) * (1/2 : ℝ)^n * st (hfSum A w) := by
  induction n generalizing A a b with
  | zero =>
    obtain ⟨hm, ht, he⟩ := data A ha
    obtain ⟨hf,hl,hr⟩ := sumInterval A w F (fun x hx => hw x (ha hx)) ht a b hab
    have bounds (x : realize H) (hx : x ∈ trace H A) :
        a ≤ standardPartOn H F x ∧ standardPartOn H F x ≤ b := by
      have h := hab x.val hx
      have fin := betweenFinite (finite_standard a).1 (finite_standard b).1 h.1 h.2
      simpa only [standardPartOn, ite_eq_left fin] using partBounds fin h
    have l := setIntegral_mono_on (integrable_const a).integrableOn hi.integrableOn hm
      (fun x hx => (bounds x hx).1)
    have r := setIntegral_mono_on hi.integrableOn (integrable_const b).integrableOn hm
      (fun x hx => (bounds x hx).2)
    rw [setIntegral_const, he, smul_eq_mul] at l r
    refine ⟨hf, abs_sub_le_iff.mpr ?_⟩
    rw [pow_zero, mul_one]
    constructor <;> linarith
  | succ n ih =>
    let c := (a + b) / 2
    obtain ⟨B,D,hB,hD⟩ := bisect A F c
    have sb : realize B ⊆ realize A := fun x hx => ((hB x).mp hx).1
    have sd : realize D ⊆ realize A := fun x hx => ((hD x).mp hx).1
    have dis : Disjoint (realize B) (realize D) := Set.disjoint_left.mpr
      fun x hx hy => not_lt_of_ge ((hB x).mp hx).2 ((hD x).mp hy).2
    have eq : realize A = realize B ∪ realize D := by
      ext x
      rw [mem_union, hB, hD, ← and_or_left, or_iff_not_imp_left]
      simp [not_le]
    obtain ⟨fb,eb⟩ := ih B (sb.trans ha) a c fun x hx =>
      ⟨(hab x (sb hx)).1, ((hB x).mp hx).2⟩
    obtain ⟨fd,ed⟩ := ih D (sd.trans ha) c b fun x hx =>
      ⟨((hD x).mp hx).2.le, (hab x (sd hx)).2⟩
    have add (f : InternalFun U X ℝ) :=
      Hyperfinite.sumUnion B D A f (hh.of_subset ha) dis eq
    have tsum : trace H A = trace H B ∪ trace H D := by
      unfold trace
      rw [eq, preimage_union]
    have td : Disjoint (trace H B) (trace H D) := dis.preimage _
    have mass := (stAdd (data B (sb.trans ha)).2.1 (data D (sd.trans ha)).2.1).2
    rw [add (w * F), add w, mass, tsum, setIntegral_union td (data D (sd.trans ha)).1
      hi.integrableOn hi.integrableOn, (stAdd fb fd).2, add_sub_add_comm]
    refine ⟨(stAdd fb fd).1, (abs_add_le _ _).trans ((add_le_add eb ed).trans ?_)⟩
    apply le_of_eq
    unfold c
    rw [pow_succ]
    ring

theorem boundedSum :
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    ∀ C : ℝ, (∀ x ∈ realize H, |evalFun F x| ≤ standard U C) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    IsFiniteReal (hfSum H (w * F)) ∧
    Integrable (standardPartOn H F) ν.completion ∧
    (∫ x, standardPartOn H F x ∂ν.completion) = st (hfSum H (w * F)) := by
  intro U X _ H w F hh hw _ht C hC M hfamily hmap ν agree
  let : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  let μ : Measure (realize H) := ν.completion
  have extn := @JointAnalysis.AN03.C01_05.complete_extension _ (generateFrom M.algebra) ν
  have data (A : InternalSet U X) (ha : realize A ⊆ realize H) :
      MeasurableSet (trace H A) ∧ IsFiniteReal (hfSum A w) ∧
      μ.real (trace H A) = st (hfSum A w) := by
    have mem : A ∈ realize M.family := by rwa [hfamily, Hyperfinite.subsets]
    have he : trace H A ∈ M.algebra := ⟨A,mem,rfl⟩
    have hm := @measurableSet_generateFrom _ M.algebra _ he
    refine ⟨extn.2.1 _ hm, hmap A mem ▸ M.mass_finite mem, ?_⟩
    have e := (extn.2.2 _ hm).trans (agree _ he)
    exact (congrArg ENNReal.toReal e).trans ((M.cost_toReal mem).trans (congrArg st (hmap _ mem)))
  have whole : trace H H = univ := Set.eq_univ_of_forall fun x => x.property
  have all : (univ : Set (realize H)) ∈ M.algebra := ⟨H,M.whole,whole⟩
  have : IsFiniteMeasure μ := by
    constructor
    exact lt_of_eq_of_lt ((extn.2.2 _ (measurableSet_generateFrom all)).trans (agree _ all))
      (M.cost_finite all)
  have fin (x : realize H) : IsFiniteReal (evalFun F x.val) := ⟨C,hC _ x.property⟩
  have empty : infiniteSet H F = ∅ := Set.eq_empty_of_forall_notMem fun x h => h (fin x)
  have meas := measurable_standardPartOn H F (fun A ha => (data A ha).1)
    (by rw [empty]; exact MeasurableSet.empty)
  have bounds (x : Star U X) (hx : x ∈ realize H) :
      standard U (-C) ≤ evalFun F x ∧ evalFun F x ≤ standard U C :=
    abs_le.mp (hC x hx)
  have hi : Integrable (standardPartOn H F) μ := by
    apply (integrable_const C).mono' meas.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, standardPartOn, ite_eq_left (fin x), abs_le]
    exact partBounds (fin x) (bounds _ x.property)
  have mesh (n : ℕ) := meshBound w F hh hw μ data hi n H Subset.rfl (-C) C bounds
  refine ⟨(mesh 0).1,hi,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))⟩
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul
      (C - -C)).mul_const (st (hfSum H w))
  rw [mul_zero, zero_mul] at lim
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro n
  have h := (mesh n).2
  rw [whole, setIntegral_univ] at h
  exact h

end JointAnalysis.Loeb

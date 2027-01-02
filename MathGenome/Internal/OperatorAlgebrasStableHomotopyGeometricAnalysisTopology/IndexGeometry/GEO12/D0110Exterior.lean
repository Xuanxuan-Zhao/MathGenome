import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import Mathlib.Tactic.Module
import Mathlib.Geometry.Manifold.Algebra.Structures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.D01_10.Total
open Geometry Forms Support.DolbeaultSquare Function
open scoped _root_.Manifold ContDiff Topology
open private chartInv chartField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
set_option maxHeartbeats 1000000

variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {q n r : ℕ} {a b x : M}

abbrev Standard (n r q : ℕ) :=
  antiSpace (B := Space r) (fun v : Space n => Complex.I • v) q

/-- Express a single degree in a holomorphic chart and a coefficient frame. -/
def read (W : SmoothBundle M ℂ) (q : ℕ) (h : x ∈ (A.chart a).source) :
    Fiber A W q x ≃ₗ[ℂ] Standard A.n W.rank q := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  let L := (W.coord a x).toLinearMap.restrictScalars ℝ
  let K := (W.coord a x).symm.toLinearMap.restrictScalars ℝ
  let P := (push A a x).toLinearMap
  let Q := (push A a x).inverse.toLinearMap
  have f (v : Space A.n) : Q (Complex.I • v) = complexStructure A x (Q v) := vectorJ A h v
  have g (v : Tangent M x) : P (complexStructure A x v) = Complex.I • P v := pushJ A h v
  refine {
    toFun := fun u => ⟨L.compAlternatingMap (u.val.compLinearMap Q), ?_⟩
    invFun := fun u => ⟨K.compAlternatingMap (u.val.compLinearMap P), ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro v i
    change W.coord a x (u.val (Q ∘ update v i (Complex.I • v i))) =
      (-Complex.I) • W.coord a x (u.val (Q ∘ v))
    rw [comp_update, f, ← map_smul]
    exact congrArg (W.coord a x) (u.property (Q ∘ v) i)
  · intro u w
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact map_add (W.coord a x) (u.val (Q ∘ v)) (w.val (Q ∘ v))
  · intro c u
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact map_smul (W.coord a x) c (u.val (Q ∘ v))

  · intro v i
    change (W.coord a x).symm (u.val (P ∘ update v i (complexStructure A x (v i)))) =
      (-Complex.I) • (W.coord a x).symm (u.val (P ∘ v))
    rw [comp_update, g, ← map_smul (W.coord a x).symm]
    exact congrArg (W.coord a x).symm (u.property (P ∘ v) i)
  · intro u
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    change (W.coord a x).symm (W.coord a x (u.val (Q ∘ (P ∘ v)))) = _
    have e : Q ∘ (P ∘ v) = v := funext fun i => (chartInv a x h).inverse_apply_eq.mpr rfl
    rw [e, LinearEquiv.symm_apply_apply]
  · intro u
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    change W.coord a x ((W.coord a x).symm (u.val (P ∘ (Q ∘ v)))) = _
    have e : P ∘ (Q ∘ v) = v := funext fun i => pushInverse A h _
    rw [e, LinearEquiv.apply_symm_apply]

abbrev Slot (n q : ℕ) := Fin q → Fin (Module.finrank ℝ (Space n))

def samples (n r q : ℕ) : Standard n r q →ₗ[ℂ] (Slot n q → Space r) where
  toFun u t := u.val (fun i => Module.finBasis ℝ (Space n) (t i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expansion (u : Standard n r q) (v : Fin q → Space n) :
    u.val v = ∑ t : Slot n q,
      (∏ i, (Module.finBasis ℝ (Space n)).equivFun (v i) (t i)) • samples n r q u t := by
  let e := Module.finBasis ℝ (Space n)
  have eq := u.val.toMultilinearMap.map_sum (fun i j => e.equivFun (v i) j • e j)
  have hx (i) : (∑ j, e.equivFun (v i) j • e j) = v i := e.sum_equivFun _
  simp only [hx, MultilinearMap.map_smul_univ] at eq
  exact eq

lemma samples_injective : Injective (samples n r q) := by
  intro u v h
  apply Subtype.ext
  apply AlternatingMap.ext
  intro w
  rw [expansion u w, expansion v w, h]

instance standardFinite : FiniteDimensional ℂ ↥(Standard n r q) :=
  Module.Finite.of_injective (samples n r q) samples_injective

abbrev dim (n r q : ℕ) := Module.finrank ℂ ↥(Standard n r q)
def encode (n r q : ℕ) : Standard n r q ≃ₗ[ℂ] Space (dim n r q) :=
  letI := Module.Free.of_divisionRing ℂ ↥(Standard n r q)
  (Module.finBasis ℂ ↥(Standard n r q)).equivFun

def patch (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (a : M) :=
  (A.chart a).source ∩ W.patch a

lemma opened (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (a : M) : IsOpen (patch A W a) :=
  (A.chart a).open_source.inter (W.opened a)

def chart (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) (a x : M) :
    Fiber A W q x ≃ₗ[ℂ] Standard A.n W.rank q := by
  classical
  exact if h : x ∈ (A.chart a).source then read W q h else read W q (A.cover x)

lemma chart_apply (h : x ∈ (A.chart a).source) (u : Fiber A W q x) (v : Fin q → Space A.n) :
    (chart A W q a x u).val v = W.coord a x (u.val (chartVector A a x ∘ v)) := by
  rw [chart, dite_eq_left h]
  rfl

lemma chart_symm (h : x ∈ (A.chart a).source) (u : Standard A.n W.rank q)
    (v : Fin q → Tangent M x) :
    ((chart A W q a x).symm u).val v = (W.coord a x).symm (u.val (push A a x ∘ v)) := by
  rw [chart, dite_eq_left h]
  rfl


private lemma split_injection {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (F : V →ₗ[ℂ] U) (h : Injective F) :
    ∃ L : U →ₗ[ℂ] V, L.comp F = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective F (LinearMap.ker_eq_bot.mpr h)

lemma encode_smooth {u : M → Standard n r q}
    (h : ∀ v : Fin q → Space n, ContMDiffAt M.model 𝓘(ℝ, Space r) ∞ (fun y => (u y).val v) x) :
    ContMDiffAt M.model 𝓘(ℝ, Space (dim n r q)) ∞ (fun y => encode n r q (u y)) x := by
  obtain ⟨L,hL⟩ := split_injection (V := ↥(Standard n r q)) (U := Slot n q → Space r)
    (samples n r q) samples_injective
  let F := ((encode n r q).toLinearMap.comp L).restrictScalars ℝ
  have hs : ContMDiffAt M.model 𝓘(ℝ, Slot n q → Space r) ∞ (fun y => samples n r q (u y)) x :=
    contMDiffAt_pi_module_iff.mpr fun t => h (fun i => Module.finBasis ℝ (Space n) (t i))
  apply (F.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hs).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  exact congrArg (encode n r q) (LinearMap.congr_fun hL (u y)).symm

lemma eval_smooth {u : M → Standard n r q}
    (h : ContMDiffAt M.model 𝓘(ℝ, Space (dim n r q)) ∞ (fun y => encode n r q (u y)) x)
    {v : Fin q → M → Space n} (hv : ∀ i, ContMDiffAt M.model 𝓘(ℝ, Space n) ∞ (v i) x) :
    ContMDiffAt M.model 𝓘(ℝ, Space r) ∞ (fun y => (u y).val (fun i => v i y)) x := by
  let F := ((samples n r q).comp (encode n r q).symm.toLinearMap).restrictScalars ℝ
  have hs : ContMDiffAt M.model 𝓘(ℝ, Slot n q → Space r) ∞ (fun y => samples n r q (u y)) x := by
    apply (F.toContinuousLinearMap.contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    exact congrArg (samples n r q) ((encode n r q).symm_apply_apply (u y)).symm
  simp_rw [expansion]
  apply ContMDiffAt.sum
  intro t _
  have hp : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞
      (fun y => ∏ i, (Module.finBasis ℝ (Space n)).equivFun (v i y) (t i)) x := by
    apply ContMDiffAt.prod
    intro i _
    let l := (Module.finBasis ℝ (Space n)).equivFun.toLinearMap.toContinuousLinearMap
    exact contMDiffAt_pi_module_iff.mp (l.contMDiff.contMDiffAt.comp x (hv i)) (t i)
  exact ((ContinuousLinearMap.lsmul ℝ ℝ (E := Space r)).contMDiff.contMDiffAt.comp x hp).clm_apply
    (contMDiffAt_pi_module_iff.mp hs t)

lemma push_smooth {U : Set M} (ho : IsOpen U) (hx : x ∈ U) (ha : x ∈ (A.chart a).source)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    ContMDiffAt M.model 𝓘(ℝ, Space A.n) ∞ (fun y => push A a y (X y)) x := by
  have hs := (A.smooth a).contMDiffAt ((A.chart a).open_source.mem_nhds ha)
  have ht := hs.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace (Space A.n) 𝓘(ℝ, Space A.n)
    (n := ∞)).contMDiffAt.comp x (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))

lemma change_smooth (ha : x ∈ W.patch a) (hb : x ∈ W.patch b)
    {f : M → Space W.rank} (hf : ContMDiffAt M.model 𝓘(ℝ, Space W.rank) ∞ f x) :
    ContMDiffAt M.model 𝓘(ℝ, Space W.rank) ∞
      (fun y => W.coord a y ((W.coord b y).symm (f y))) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  let e := Pi.basisFun ℂ (Fin W.rank)
  have hs : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
      (fun y => ∑ j, f y j * W.coord a y ((W.coord b y).symm (e j)) i) x :=
    ContMDiffAt.sum fun j _ => ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_module_iff.mp hf j)).clm_apply
        ((W.transition a b (e j) i).contMDiffAt
          (((W.opened a).inter (W.opened b)).mem_nhds ⟨ha,hb⟩))
  apply hs.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  have eq := congrArg (fun z => W.coord a y ((W.coord b y).symm z) i) (e.sum_repr (f y))
  simpa [map_sum, map_smul, Finset.sum_apply, e] using eq.symm


abbrev Field (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) :=
  ∀ x : M, ↥(Fiber A W q x)

def coords (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) (a x : M) :
    Fiber A W q x ≃ₗ[ℂ] Space (dim A.n W.rank q) :=
  (chart A W q a x).trans (encode A.n W.rank q)

lemma smooth_value {u : Field A W q} (hb : x ∈ patch A W b)
    (hu : ContMDiffAt M.model 𝓘(ℝ, Space (dim A.n W.rank q)) ∞
       (fun y => coords A W q b y (u y)) x)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) (ha : x ∈ W.patch a)
    {X : Fin q → TangentField M} (hX : ∀ i, VectorFieldOn M U (X i)) :
    ContMDiffAt M.model 𝓘(ℝ, Space W.rank) ∞
      (fun y => W.coord a y ((u y).val (fun i => X i y))) x := by
  have he := eval_smooth (u := fun y => chart A W q b y (u y))
    (v := fun i y => push A b y (X i y)) hu (fun i => push_smooth ho hx hb.1 (hX i))
  apply (change_smooth ha hb.2 he).congr_of_eventuallyEq
  filter_upwards [(A.chart b).open_source.mem_nhds hb.1] with y hy
  have eq := chart_symm hy (chart A W q b y (u y)) (fun i => X i y)
  rw [LinearEquiv.symm_apply_apply] at eq
  exact congrArg (W.coord a y) eq

lemma smooth_coords {u : Field A W q} (ha : x ∈ patch A W a)
    (hu : ∀ v : Fin q → Space A.n, ContMDiffAt M.model 𝓘(ℝ, Space W.rank) ∞
      (fun y => W.coord a y ((u y).val (chartVector A a y ∘ v))) x) :
    ContMDiffAt M.model 𝓘(ℝ, Space (dim A.n W.rank q)) ∞
      (fun y => coords A W q a y (u y)) x := by
  apply encode_smooth (u := fun y => chart A W q a y (u y))
  intro v
  apply (hu v).congr_of_eventuallyEq
  filter_upwards [(A.chart a).open_source.mem_nhds ha.1] with y hy
  exact chart_apply hy _ v

/-- Combine the chart coordinates of all degrees before choosing one finite basis. -/
abbrev Blocks (n r : ℕ) := ∀ j : Fin (n+1), Space (dim n r j.val)
abbrev rank (n r : ℕ) := Module.finrank ℂ (Blocks n r)
def flatten (n r : ℕ) : Blocks n r ≃ₗ[ℂ] Space (rank n r) :=
  (Module.finBasis ℂ (Blocks n r)).equivFun

def totalCoords (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (a x : M) :
    SumFiber A W x ≃ₗ[ℂ] Space (rank A.n W.rank) :=
  (LinearEquiv.piCongrRight (fun j : Fin (A.n+1) => coords A W j.val a x)).trans
    (flatten A.n W.rank)

abbrev Sections (A : ComplexAtlas M) (W : SmoothBundle M ℂ) :=
  ∀ x : M, SumFiber A W x

lemma blocks_iff (u : Sections A W) (a x : M) :
    ContMDiffAt M.model 𝓘(ℝ, Space (rank A.n W.rank)) ∞
      (fun y => totalCoords A W a y (u y)) x ↔
    ∀ j : Fin (A.n+1), ContMDiffAt M.model 𝓘(ℝ, Space (dim A.n W.rank j.val)) ∞
      (fun y => coords A W j.val a y (u y j)) x := by
  let F := flatten A.n W.rank
  let f : M → Blocks A.n W.rank := fun y j => coords A W j.val a y (u y j)
  change ContMDiffAt _ _ _ (fun y => F (f y)) x ↔ _
  constructor
  · intro hs
    have he := (F.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap.contMDiff.contMDiffAt.comp x hs
    change ContMDiffAt M.model 𝓘(ℝ, Blocks A.n W.rank) ∞ (fun y => F.symm (F (f y))) x at he
    simp only [LinearEquiv.symm_apply_apply] at he
    exact contMDiffAt_pi_module_iff.mp he
  · intro hs
    have he : ContMDiffAt M.model 𝓘(ℝ, Blocks A.n W.rank) ∞ f x :=
      contMDiffAt_pi_module_iff.mpr hs
    exact (F.toLinearMap.restrictScalars ℝ).toContinuousLinearMap.contMDiff.contMDiffAt.comp x he

def bundle (A : ComplexAtlas M) (W : SmoothBundle M ℂ) : SmoothBundle M ℂ where
  rank := rank A.n W.rank
  fiber x := SumFiber A W x
  patch := patch A W
  opened := opened A W
  covers a := ⟨A.cover a, W.covers a⟩
  coord := totalCoords A W
  transition := by
    intro a b v i x hx
    let u : Sections A W := fun y => (totalCoords A W b y).symm v
    have hs : ContMDiffAt M.model 𝓘(ℝ, Space (rank A.n W.rank)) ∞
        (fun y => totalCoords A W b y (u y)) x := by
      simp only [u, LinearEquiv.apply_symm_apply]
      exact contMDiffAt_const
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mp ((blocks_iff u a x).mpr ?_) i
    intro j
    apply smooth_coords (u := fun y => u y j) hx.1
    intro w
    exact smooth_value (X := fun k y => chartVector A a y (w k)) (u := fun y => u y j)
      hx.2 ((blocks_iff u b x).mp hs j)
      (A.chart a).open_source hx.1.1 hx.1.2 (fun k => chartField a (w k))

open Set
lemma section_iff {U : Set M} (ho : IsOpen U) (s : Sections A W) :
    (bundle A W).SectionOn U s ↔ ∀ j : Fin (A.n+1),
      smoothOn U (q := j.val) (W := W) (fun x => (s x j).val) := by
  constructor
  · intro hs j V hv hvu X hX a i x hx
    have he : ContMDiffAt M.model 𝓘(ℝ, Space (rank A.n W.rank)) ∞
        (fun y => totalCoords A W x y (s y)) x :=
      contMDiffAt_pi_module_iff.mpr fun k =>
        (hs x k).contMDiffAt ((ho.inter (opened A W x)).mem_nhds
          ⟨hvu hx.1, A.cover x, W.covers x⟩)
    exact (contMDiffAt_pi_module_iff.mp
      (smooth_value (u := fun y => s y j) (b := x) ⟨A.cover x, W.covers x⟩
        ((blocks_iff s x x).mp he j) hv hx.1 hx.2 hX) i).contMDiffWithinAt
  · intro hs a i x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mp ((blocks_iff s a x).mpr ?_) i
    intro j
    apply smooth_coords (u := fun y => s y j) (a := a) hx.2
    intro v
    apply contMDiffAt_pi_module_iff.mpr
    intro k
    exact (hs j _ (ho.inter (A.chart a).open_source) inter_subset_left
      (fun i y => chartVector A a y (v i))
      (fun i => (chartField a (v i)).mono inter_subset_right) a k).contMDiffAt
      (((ho.inter (A.chart a).open_source).inter (W.opened a)).mem_nhds
        ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)

variable {g : RiemannianMetric M} (h : W.Metric)

lemma pair_add (b : Frame M x) (u v w : SumFiber A W x) :
    pair h x b (u+v) w = pair h x b u w + pair h x b v w := by
  simp only [pair, Pi.add_apply, Submodule.coe_add, AlternatingMap.add_apply,
    h.add, Finset.sum_add_distrib, mul_add]

lemma pair_smul (b : Frame M x) (c : ℂ) (u w : SumFiber A W x) :
    pair h x b (c • u) w = c * pair h x b u w := by
  simp only [pair, Pi.smul_apply, Submodule.coe_smul_of_tower, AlternatingMap.smul_apply,
    h.linear, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pair_star (b : Frame M x) (u w : SumFiber A W x) :
    pair h x b w u = star (pair h x b u w) := by
  simp only [pair, star_sum, star_mul, star_inv₀, star_natCast, ← h.hermitian, mul_comm]

lemma sample_ne (b : Frame M x) (u : SumFiber A W x) (hu : u ≠ 0) :
    ∃ j : Fin (A.n+1), ∃ t : Fin j.val → Fin M.dim, (u j).val (b ∘ t) ≠ 0 := by
  by_contra! he
  apply hu
  funext j
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  have eq := (u j).val.toMultilinearMap.map_sum (fun i k => b.equivFun (v i) k • b k)
  have hx (i) : (∑ k, b.equivFun (v i) k • b k) = v i := b.sum_equivFun _
  simp only [hx, MultilinearMap.map_smul_univ] at eq
  refine eq.trans (Finset.sum_eq_zero ?_)
  intro t _
  exact (congrArg (_ • ·) (he j t)).trans (smul_zero _)

lemma pair_pos (b : Frame M x) (u : SumFiber A W x) (hu : u ≠ 0) :
    0 < (pair h x b u u).re := by
  have nn (v : W.fiber x) : 0 ≤ (h.h x v v).re := by
    by_cases hv : v = 0
    · subst v
      have e := h.linear x 0 0 0
      simp only [zero_smul, zero_mul] at e
      simp [e]
    exact le_of_lt (h.positive x v hv)
  obtain ⟨j,t,ht⟩ := sample_ne b u hu
  have mul (k : ℕ) (z : ℂ) : ((k : ℂ)⁻¹ * z).re = (k : ℝ)⁻¹ * z.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp [Complex.mul_re]
  simp only [pair, Complex.re_sum, mul]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => nn _)) ⟨j, Finset.mem_univ _, ?_⟩
  exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => nn _)
    ⟨t, Finset.mem_univ _, h.positive x _ ht⟩)

def signOp (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (x : M) :
    Module.End ℂ (SumFiber A W x) where
  toFun u j := (-1 : ℂ)^j.val • u j
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c u := funext fun j => smul_comm ((-1 : ℂ)^j.val) c (u j)

lemma sign_apply (u : SumFiber A W x) (j : Fin (A.n+1)) :
    signOp A W x u j = (-1 : ℂ)^j.val • u j := rfl

lemma sign_square : signOp A W x * signOp A W x = 1 := by
  apply LinearMap.ext
  intro u
  funext j
  change (-1 : ℂ)^j.val • ((-1 : ℂ)^j.val • u j) = u j
  rw [smul_smul, ← mul_pow]
  simp

lemma sign_smooth {U : Set M} (ho : IsOpen U) (s : Sections A W)
    (hs : (bundle A W).SectionOn U s) :
    (bundle A W).SectionOn U (fun y => signOp A W y (s y)) := by
  apply (section_iff ho (A := A) (W := W) _).mpr
  intro j V hv sub X hX a i
  have he := (section_iff ho s).mp hs j V hv sub X hX a i
  let c := (-1 : ℂ)^j.val
  simp only [sign_apply]
  simp only [Submodule.coe_smul_of_tower, AlternatingMap.smul_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c)) he

lemma sign_symmetric (b : Frame M x) (u v : SumFiber A W x) :
    pair h x b (signOp A W x u) v = pair h x b u (signOp A W x v) := by
  unfold pair
  refine Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => (j.val.factorial : ℂ)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  let c := (-1 : ℂ)^j.val
  simp only [sign_apply]
  simp only [Submodule.coe_smul_of_tower, AlternatingMap.smul_apply, h.linear]
  rw [h.hermitian x (c • _) _, h.linear, star_mul, ← h.hermitian]
  simp [c, mul_comm]

lemma standard_slot (u : Standard n r q) (v : Fin q → Space n) (i : Fin q)
    (z : ℂ) (w : Space n) :
    u.val (update v i (z • w)) = (star z) • u.val (update v i w) := by
  have conv {m : ℕ} (a : ℝ) (v : Space m) : a • v = (a : ℂ) • v := by
    funext i
    exact Complex.real_smul
  have hu := u.property (update v i w) i
  rw [update_self, update_idem] at hu
  have e : z • w = z.re • w + z.im • (Complex.I • w) := by
    rw [conv, conv, smul_smul, ← add_smul, Complex.re_add_im]
  rw [e, u.val.map_update_add, u.val.map_update_smul, u.val.map_update_smul, hu,
    conv, conv, smul_smul, ← add_smul]
  congr 1
  conv_rhs => rw [← Complex.re_add_im z]
  simp [star_add,star_mul,mul_comm]

/-- In any basis expansion above the complex dimension two indices coincide. -/
lemma standard_zero (hq : n < q) (u : Standard n r q) : u = 0 := by
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  let b := Pi.basisFun ℂ (Fin n)
  have eq := u.val.toMultilinearMap.map_sum (fun i k => b.repr (v i) k • b k)
  simp only [Module.Basis.sum_repr] at eq
  refine eq.trans (Finset.sum_eq_zero ?_)
  intro t _
  have hn : ¬ Injective t := fun h => by
    have hh := Fintype.card_le_of_injective t h
    simp only [Fintype.card_fin] at hh
    omega
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,e,ne⟩ := hn
  let w : Fin q → Space n := fun k => b.repr (v k) (t k) • b (t k)
  change u.val w = 0
  have h1 := standard_slot u w i (b.repr (v i) (t i)) (b (t i))
  change u.val (update w i (w i)) = _ at h1
  rw [update_eq_self] at h1
  have h2 := standard_slot u (update w i (b (t i))) j (b.repr (v j) (t j)) (b (t j))
  have ee : w j = update w i (b (t i)) j := (update_of_ne ne.symm _ _).symm
  change u.val (update _ j (w j)) = _ at h2
  rw [ee,update_eq_self] at h2
  rw [h1,h2,u.val.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [ne,e]) ne,
    smul_zero,smul_zero]

lemma fiber_zero (hq : A.n < q) (u : Fiber A W q x) : u = 0 := by
  apply (chart A W q x x).injective
  rw [map_zero]
  exact standard_zero hq _

def insert (w : Tangent M x) (u : Fiber A W (q+1) x) : Fiber A W q x := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  refine ⟨u.val.curryLeft w, ?_⟩
  intro v i
  change u.val (Fin.cons w (update v i (complexStructure A x (v i)))) =
    (-Complex.I) • u.val (Fin.cons w v)
  rw [Fin.cons_update]
  exact u.property (Fin.cons w v) i.succ

def dual (A : ComplexAtlas M) (g : RiemannianMetric M) (p : Tangent M x) :=
  antiPart A (g.g x p)

lemma dual_eval (g : RiemannianMetric M) (p v : Tangent M x) :
    dual A g p v = ((g.g x p v : ℂ) + Complex.I * g.g x p (complexStructure A x v)) / 2 := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

lemma dual_J (g : RiemannianMetric M) (p v : Tangent M x) :
    dual A g p (complexStructure A x v) = -Complex.I * dual A g p v := by
  have hh : complexStructure A x (complexStructure A x v) = -v := by
    apply (chartInv x x (A.cover x)).inverse_apply_eq.mpr
    change Complex.I • push A x x (complexStructure A x v) = push A x x (-v)
    rw [pushJ A (A.cover x), smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg]
  rw [dual_eval, dual_eval, hh, map_neg, Complex.ofReal_neg]
  linear_combination ((g.g x p (complexStructure A x v) : ℂ) / 2) * Complex.I_sq

def wedgeAux (g : RiemannianMetric M) (p : Tangent M x) (u : Fiber A W q x) :
    Tangent M x →ₗ[ℝ] Alt ℂ (W.fiber x) x q := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  exact (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u.val).restrictScalars ℝ).comp (dual A g p)

def wedgeVal (g : RiemannianMetric M) (p : Tangent M x) (u : Fiber A W q x) :
    Alt ℂ (W.fiber x) x (q+1) := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  exact AlternatingMap.alternatizeUncurryFin (wedgeAux g p u)

lemma wedge_eval (g : RiemannianMetric M) (p : Tangent M x) (u : Fiber A W q x)
    (v : Fin (q+1) → Tangent M x) :
    wedgeVal g p u v = ∑ i : Fin (q+1), ((-1 : ℂ)^i.val * dual A g p (v i)) •
      (@id (W.fiber x) (u.val (i.removeNth v))) := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  rw [wedgeVal, AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_smul]
  rfl

def wedge (g : RiemannianMetric M) (p : Tangent M x) (u : Fiber A W q x) :
    Fiber A W (q+1) x := by
  refine ⟨wedgeVal g p u, ?_⟩
  intro v i
  rw [wedge_eval, wedge_eval, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst i
    rw [Fin.removeNth_update, update_self, dual_J, mul_left_comm, mul_smul]
  rw [update_of_ne (Ne.symm e)]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
  rw [Fin.removeNth_update_succAbove]
  change _ • u.val (update (j.removeNth v) k (complexStructure A x ((j.removeNth v) k))) = _
  rw [u.property (j.removeNth v) k]
  exact smul_comm _ _ _

open C0504
variable {g : RiemannianMetric M}

def get (k : ℕ) : SumFiber A W x →ₗ[ℂ] ↥(Fiber A W k x) :=
  if hk : k < A.n+1 then LinearMap.proj (⟨k,hk⟩ : Fin (A.n+1)) else 0

lemma get_component (u : SumFiber A W x) (k : ℕ) : (get k u).val = component k x u := by
  by_cases hk : k < A.n+1
  · rw [get, component, dite_eq_left hk, dite_eq_left hk]; rfl
  · rw [get, component, dite_eq_right hk, dite_eq_right hk]; rfl

lemma get_all (f : ∀ k : ℕ, ↥(Fiber A W k x)) (k : ℕ) :
    get (A := A) (W := W) (x := x) k (fun j => f j.val) = f k := by
  by_cases hk : k < A.n+1
  · rw [get, dite_eq_left hk]; rfl
  · rw [get, dite_eq_right hk, LinearMap.zero_apply]
    exact (fiber_zero (by omega) (f k)).symm

lemma total_ext {u v : SumFiber A W x}
    (he : ∀ k r, (get k u).val r = (get k v).val r) : u = v := by
  funext j
  have e := he j.val
  rw [get, dite_eq_left j.isLt] at e
  exact Subtype.ext (AlternatingMap.ext e)

def up (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x) :
    SumFiber A W x := fun j =>
  (show ∀ k : ℕ, ↥(Fiber A W k x) from fun
    | 0 => 0
    | k+1 => wedge g p (get k u)) j.val

def down (p : Tangent M x) (u : SumFiber A W x) : SumFiber A W x :=
  fun j => insert p (get (j.val+1) u)

lemma up_zero (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x) :
    get 0 (up g p u) = 0 := by
  unfold up
  rw [get_all]

lemma up_succ (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x) (k : ℕ) :
    get (k+1) (up g p u) = wedge g p (get k u) := by
  unfold up
  rw [get_all]

lemma down_eval (p : Tangent M x) (u : SumFiber A W x) (k : ℕ) (r : Fin k → Tangent M x) :
    (get k (down p u)).val r = (get (k+1) u).val (Matrix.vecCons p r) := by
  have e := get_all (A := A) (W := W) (x := x) (fun l => insert p (get (l+1) u)) k
  rw [show get k (down p u) = _ from e]
  rfl

lemma up_eval (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x)
    (k : ℕ) (v : Fin (k+1) → Tangent M x) :
    (get (k+1) (up g p u)).val v = ∑ i : Fin (k+1), ((-1 : ℂ)^i.val * dual A g p (v i)) •
      (@id (W.fiber x) ((get k u).val (i.removeNth v))) := by
  rw [up_succ]
  exact wedge_eval g p (get k u) v

lemma up_create (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x)
    (k : ℕ) (r : Fin k → Tangent M x) :
    (get k (up g p u)).val r = create g x p u k r := by
  cases k with
  | zero => rw [up_zero]; rfl
  | succ k => rw [up_eval]; simp only [create, dual_eval, get_component]

lemma mixed (g : RiemannianMetric M) (p w : Tangent M x) (u : SumFiber A W x) :
    down p (up g w u) = dual A g w p • u - up g w (down p u) := by
  apply total_ext
  intro k v
  rw [down_eval, up_eval, Fin.sum_univ_succ, map_sub, map_smul]
  cases k with
  | zero =>
    rw [up_zero,sub_zero]
    simp [Matrix.vecCons]
  | succ k =>
    rw [Submodule.coe_sub, AlternatingMap.sub_apply, up_eval]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.vecCons, Fin.cons_zero,
      Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg, down_eval]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t => ((-1 : ℂ)^i.val * dual A g w (v i)) •
      (@id (W.fiber x) ((get (k+1) u).val t))) (Fin.cons_comp_succ_succAbove p v i)

def raiseOp (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (g : RiemannianMetric M)
    (p : Tangent M x) : Module.End ℂ (SumFiber A W x) where
  toFun := up g p
  map_add' u v := by
    apply total_ext
    intro k r
    rw [map_add, Submodule.coe_add, AlternatingMap.add_apply]
    cases k with
    | zero => simp [up_zero]
    | succ k => simp only [up_eval, map_add, Submodule.coe_add, AlternatingMap.add_apply,
        id, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply total_ext
    intro k r
    rw [map_smul, Submodule.coe_smul_of_tower, AlternatingMap.smul_apply]
    cases k with
    | zero => simp [up_zero]
    | succ k =>
      rw [up_eval, up_eval, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ c _

def lowerOp (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (p : Tangent M x) :
    Module.End ℂ (SumFiber A W x) where
  toFun := down p
  map_add' u v := by
    apply total_ext
    intro k r
    rw [map_add, Submodule.coe_add, AlternatingMap.add_apply, down_eval, down_eval, down_eval,
      map_add]
    rfl
  map_smul' c u := by
    apply total_ext
    intro k r
    rw [map_smul, Submodule.coe_smul_of_tower, AlternatingMap.smul_apply, down_eval, down_eval,
      map_smul]
    rfl

lemma down_sq (p : Tangent M x) (u : SumFiber A W x) : down p (down p u) = 0 := by
  apply total_ext
  intro k r
  rw [down_eval, down_eval, map_zero]
  exact (get (k+2) u).val.map_eq_zero_of_eq _ (i := 0) (j := (0 : Fin (k+1)).succ)
    rfl (Fin.succ_ne_zero _).symm

/-- Test on a first argument and commute its insertion through both wedges. -/
lemma up_sq (g : RiemannianMetric M) (p : Tangent M x) (u : SumFiber A W x) :
    up g p (up g p u) = 0 := by
  apply total_ext
  intro k
  rw [map_zero]
  induction k generalizing u with
  | zero => intro v; rw [up_zero]
  | succ k ih =>
    intro v
    have he (w : Tangent M x) :
        down w (up g p (up g p u)) = up g p (up g p (down w u)) := by
      rw [mixed, mixed]
      change _ - raiseOp A W g p (_ - _) = _
      rw [map_sub,map_smul]
      exact sub_sub_cancel _ _
    rw [← Fin.cons_self_tail v]
    change (get (k+1) (up g p (up g p u))).val (Matrix.vecCons (v 0) (Fin.tail v)) = _
    rw [← down_eval, he]
    exact ih _ _

lemma dual_add (g : RiemannianMetric M) (p w v : Tangent M x) :
    dual A g (p+w) v = dual A g p v + dual A g w v := by
  simp only [dual_eval,map_add,LinearMap.add_apply,Complex.ofReal_add]
  ring

set_option maxHeartbeats 900000 in
def action (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (g : RiemannianMetric M) :
    ∀ x, Tangent M x →ₗ[ℝ] Module.End ℂ (SumFiber A W x) := fun x => {
  toFun := fun p => root • (raiseOp A W g p - lowerOp A W p)
  map_add' := by
    intro p w
    have eu : raiseOp A W g (p+w) = raiseOp A W g p + raiseOp A W g w := by
      apply LinearMap.ext
      intro u
      change up _ _ _ = up _ _ _ + up _ _ _
      apply total_ext
      intro k r
      rw [map_add, Submodule.coe_add, AlternatingMap.add_apply]
      cases k with
      | zero => simp [up_zero]
      | succ k =>
        simp only [up_eval,dual_add,
          mul_add,add_smul,Finset.sum_add_distrib]
    have ed : lowerOp A W (p+w) = lowerOp A W p + lowerOp A W w := by
      apply LinearMap.ext
      intro u
      change down _ _ = down _ _ + down _ _
      apply total_ext
      intro k r
      rw [map_add, Submodule.coe_add, AlternatingMap.add_apply,down_eval,down_eval,down_eval]
      exact map_add (get (k+1) u).val.curryLeft p w |>
        fun e => congrArg (fun f => f r) e
    rw [eu,ed]
    apply LinearMap.ext
    intro u
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [add_sub_add_comm, smul_add]
  map_smul' := by
    intro c p
    have eu : raiseOp A W g (c • p) = c • raiseOp A W g p := by
      apply LinearMap.ext
      intro u
      change up g (c • p) u = c • up g p u
      apply total_ext
      intro k r
      rw [LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower, AlternatingMap.smul_apply]
      cases k with
      | zero => simp [up_zero]
      | succ k =>
        rw [up_eval,up_eval,Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have ee : dual A g (c • p) (r i) = (c : ℂ) * dual A g p (r i) := by
          simp only [dual_eval,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
          ring
        rw [ee,mul_left_comm,mul_smul]
        rfl
    have ed : lowerOp A W (c • p) = c • lowerOp A W p := by
      apply LinearMap.ext
      intro u
      change down (c • p) u = c • down p u
      apply total_ext
      intro k r
      rw [LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower, AlternatingMap.smul_apply,
        down_eval,down_eval]
      exact congrArg (fun f => f r) (map_smul (get (k+1) u).val.curryLeft c p)
    rw [eu,ed]
    apply LinearMap.ext
    intro u
    simp only [LinearMap.smul_apply, LinearMap.sub_apply]
    rw [← smul_sub,smul_comm]
    rfl }

lemma action_apply (p : Tangent M x) (u : SumFiber A W x) :
    action A W g x p u = root • (up g p u - down p u) := rfl

lemma action_eval (p : Tangent M x) (u : SumFiber A W x) (k : ℕ)
    (r : Fin k → Tangent M x) :
    component k x (action A W g x p u) r = root • (create g x p u k r -
      (@id (W.fiber x) (component (k+1) x u (Matrix.vecCons p r)))) := by
  rw [← get_component, action_apply, map_smul, map_sub,Submodule.coe_smul_of_tower,
    AlternatingMap.smul_apply, Submodule.coe_sub, AlternatingMap.sub_apply,
    up_create, down_eval, get_component]
  rfl

lemma dual_self (hk : Kahler.IsKahler A g) (p : Tangent M x) :
    dual A g p p = (g.g x p p : ℂ) / 2 := by
  have hh : complexStructure A x (complexStructure A x p) = -p := by
    apply (chartInv x x (A.cover x)).inverse_apply_eq.mpr
    change Complex.I • push A x x (complexStructure A x p) = push A x x (-p)
    rw [pushJ A (A.cover x),smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  have e := hk.1 x p (complexStructure A x p)
  rw [hh,map_neg,g.symm x _ p] at e
  have ez : g.g x p (complexStructure A x p) = 0 := by linarith
  simp [dual_eval,ez]


open Support.HodgeAdjoint
lemma pair_invariant {b c : Frame M x} (hb : orthonormal g x b)
    (hc : orthonormal g x c) (u v : SumFiber A W x) :
    pair h x b u v = pair h x c u v := by
  let field (w : SumFiber A W x) : Sections A W := fun y =>
    (totalCoords A W x y).symm (totalCoords A W x x w)
  have eval (w : SumFiber A W x) : field w x = w :=
    LinearEquiv.symm_apply_apply _ _
  conv_lhs => rw [← eval u, ← eval v]
  conv_rhs => rw [← eval u, ← eval v]
  unfold pair
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : ℂ => (j.val.factorial : ℂ)⁻¹ * z)
    (frameInvariant h (q := j.val) (fun y => (field u y j).val)
      (fun y => (field v y j).val) hb hc)

lemma onb_exists (g : RiemannianMetric M) (x : M) : ∃ b : Frame M x, orthonormal g x b := by
  obtain ⟨V,_,hx,b,_,hb⟩ := localFrameON g x
  exact ⟨b x, hb x hx⟩

def onb (g : RiemannianMetric M) (x : M) := (onb_exists g x).choose

lemma onb_spec (g : RiemannianMetric M) (x : M) : orthonormal g x (onb g x) :=
  (onb_exists g x).choose_spec

lemma pair_smooth {U : Set M} (ho : IsOpen U) {s t : Sections A W}
    (hs : (bundle A W).SectionOn U s) (ht : (bundle A W).SectionOn U t)
    (g : RiemannianMetric M) :
    ScalarOn M U (fun y => pair h y (onb g y) (s y) (t y)) := by
  intro x hx
  obtain ⟨V,hv,hxv,b,hb,hc⟩ := localFrameON g x
  have hvu := ho.inter hv
  have hn := hvu.mem_nhds (show x ∈ U ∩ V from ⟨hx,hxv⟩)
  have H : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
      (fun y => pair h y (b y) (s y) (t y)) x := by
    unfold pair
    apply ContMDiffAt.sum
    intro j _
    apply ContMDiffAt.clm_apply
      (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ (j.val.factorial : ℂ)⁻¹))
    apply ContMDiffAt.sum
    intro r _
    let X : Fin j.val → TangentField M := fun i y => b y (r i)
    have hX : ∀ i, VectorFieldOn M (U ∩ V) (X i) :=
      fun i => (hb (r i)).mono inter_subset_right
    exact (h.smooth _ hvu _ _ ((section_iff ho s).mp hs j _ hvu inter_subset_left X hX)
      ((section_iff ho t).mp ht j _ hvu inter_subset_left X hX)).contMDiffAt hn
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact pair_invariant h (onb_spec g y) (hc y hy.2) (s y) (t y)

def metric (A : ComplexAtlas M) (g : RiemannianMetric M) (h : W.Metric) :
    (bundle A W).Metric where
  h x := pair h x (onb g x)
  add _ := pair_add h _
  linear _ := pair_smul h _
  hermitian _ := pair_star h _
  positive _ := pair_pos h _
  smooth _ ho s t hs ht := pair_smooth h ho (s := s) (t := t) hs ht g

lemma metric_spec {b : Frame M x} (hb : orthonormal g x b) (u v : SumFiber A W x) :
    (metric A g h).h x u v = pair h x b u v :=
  pair_invariant h (onb_spec g x) hb u v

private lemma square_aux {V : Type} [AddCommGroup V] [Module ℂ V] (z : ℂ) (u v : V) :
    root • (root • -((z / 2) • u - v) - root • v) = -z • u := by
  have hr : root ^ 2 = 2 := by
    unfold root
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← smul_sub, smul_smul,← pow_two,hr]
  module

lemma action_sq (hk : Kahler.IsKahler A g) (p : Tangent M x) (u : SumFiber A W x) :
    action A W g x p (action A W g x p u) = -(g.g x p p : ℂ) • u := by
  rw [action_apply p u, map_smul, map_sub, action_apply, action_apply, up_sq,down_sq,
    mixed, dual_self hk,zero_sub,sub_zero]
  exact square_aux _ _ _

private lemma polar_aux {V : Type} [AddCommGroup V] [Module ℂ V] (a b c : ℂ) (u : V) :
    -(a + b + (b + c)) • u - -a • u - -c • u = (-2*b) • u := by module
lemma clifford (hk : Kahler.IsKahler A g) (W : SmoothBundle M ℂ) (p w : Tangent M x) :
    action A W g x p * action A W g x w + action A W g x w * action A W g x p =
      ((-2 : ℂ) * (g.g x p w : ℂ)) • (1 : Module.End ℂ (SumFiber A W x)) := by
  apply LinearMap.ext
  intro u
  have e := action_sq hk (p+w) u
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,action_sq hk,
    action_sq hk] at e
  simp only [map_add,LinearMap.add_apply,g.symm x w p] at e
  simp only [Complex.ofReal_add] at e
  change action A W g x p (action A W g x w u) + action A W g x w (action A W g x p u) =
    ((-2 : ℂ) * (g.g x p w : ℂ)) • u
  have hh (a b c d z : SumFiber A W x) (h : a+b+(c+d) = z) :
      b+c = z-a-d := by rw [← h]; abel
  exact (hh _ _ _ _ _ e).trans (polar_aux _ _ _ _)

lemma get_sign (u : SumFiber A W x) (k : ℕ) :
    get k (signOp A W x u) = (-1 : ℂ)^k • get k u := by
  by_cases hk : k < A.n+1
  · rw [get, dite_eq_left hk]; rfl
  · rw [get, dite_eq_right hk]; simp

lemma sign_down (p : Tangent M x) (u : SumFiber A W x) :
    signOp A W x (down p u) = -down p (signOp A W x u) := by
  apply total_ext
  intro k v
  rw [get_sign,map_neg, Submodule.coe_neg, AlternatingMap.neg_apply,
    Submodule.coe_smul_of_tower, AlternatingMap.smul_apply,down_eval,down_eval,get_sign,
    Submodule.coe_smul_of_tower, AlternatingMap.smul_apply,pow_succ,mul_neg_one,neg_smul,neg_neg]

lemma sign_up (p : Tangent M x) (u : SumFiber A W x) :
    signOp A W x (up g p u) = -up g p (signOp A W x u) := by
  apply total_ext
  intro k v
  rw [get_sign,map_neg]
  cases k with
  | zero => simp [up_zero]
  | succ k =>
    rw [Submodule.coe_neg, AlternatingMap.neg_apply,
      Submodule.coe_smul_of_tower, AlternatingMap.smul_apply, up_eval, up_eval, get_sign,
      pow_succ,mul_neg_one,neg_smul,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact smul_comm ((-1 : ℂ)^k) _ _

lemma odd (p : Tangent M x) : signOp A W x * action A W g x p =
    -(action A W g x p * signOp A W x) := by
  apply LinearMap.ext
  intro u
  change signOp A W x (action A W g x p u) = -action A W g x p (signOp A W x u)
  rw [action_apply,action_apply,map_smul,map_sub,sign_up,sign_down,neg_sub_neg, ← neg_sub, smul_neg]

def formOf (s : Sections A W) (k : ℕ) : BundleForm W k := fun y => (get k (s y)).val

lemma formOf_anti (s : Sections A W) (k : ℕ) : Direct.anti A (formOf s k) :=
  fun y => (get k (s y)).property

lemma formOf_smooth {U : Set M} (ho : IsOpen U) {s : Sections A W}
    (hs : (bundle A W).SectionOn U s) (k : ℕ) : smoothOn U (formOf s k) := by
  by_cases hk : k < A.n+1
  · unfold formOf
    simp only [get,dite_eq_left hk]
    exact (section_iff ho s).mp hs ⟨k,hk⟩
  · intro V hv sub X hX a i
    simp only [formOf,get,dite_eq_right hk,LinearMap.zero_apply,Submodule.coe_zero,
      AlternatingMap.zero_apply,map_zero,Pi.zero_apply]
    exact contMDiffOn_const

lemma formOf_global {s : Sections A W} (hs : (bundle A W).SectionOn univ s)
    (k : ℕ) : SmoothForm (formOf s k) :=
  fun V hv => formOf_smooth isOpen_univ hs k V hv (subset_univ _)

lemma of_smooth {U : Set M} (ho : IsOpen U) {s : Sections A W}
    (hs : ∀ k, smoothOn U (formOf s k)) : (bundle A W).SectionOn U s := by
  apply (section_iff ho s).mpr
  intro j
  have he := hs j.val
  unfold formOf at he
  simp only [get,dite_eq_left j.isLt] at he
  exact he

lemma scalar_mul {U : Set M} {f l : M → ℂ} (hf : ScalarOn M U f) (hl : ScalarOn M U l) :
    ScalarOn M U (fun y => f y * l y) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hf).clm_apply hl

lemma section_smul {U : Set M} {f : M → ℂ} {s : Sec W}
    (hf : ScalarOn M U f) (hs : W.SectionOn U s) :
    W.SectionOn U (fun y => f y • s y) := by
  intro a i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact scalar_mul (hf.mono inter_subset_left) (hs a i)

lemma dual_smooth (A : ComplexAtlas M) (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    {X Y : TangentField M} (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    ScalarOn M U (fun y => dual A g (X y) (Y y)) := by
  simp only [dual_eval,div_eq_mul_inv]
  exact scalar_mul ((Complex.ofRealCLM.contMDiff.comp_contMDiffOn (g.smooth U ho X Y hX hY)).add
    (scalar_mul contMDiffOn_const
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn
        (g.smooth U ho X _ hX (Kahler.smoothJ A ho hY))))) contMDiffOn_const

lemma action_smooth {U : Set M} (ho : IsOpen U) {s : Sections A W} {X : TangentField M}
    (hX : VectorFieldOn M U X) (hs : (bundle A W).SectionOn U s) :
    (bundle A W).SectionOn U (fun y => action A W g y (X y) (s y)) := by
  apply of_smooth ho
  intro k V hv sub Y hY
  have hx := hX.mono sub
  let r := fun y => fun i => Y i y
  have hd : W.SectionOn V (fun y => (get k (down (X y) (s y))).val (r y)) := by
    simp only [down_eval]
    exact formOf_smooth ho hs (k+1) V hv sub _ (Direct.consSm hx hY)
  have hu : W.SectionOn V (fun y => (get k (up g (X y) (s y))).val (r y)) := by
    cases k with
    | zero =>
      intro a i
      simp only [up_zero,Submodule.coe_zero,AlternatingMap.zero_apply,map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    | succ k =>
      intro a i
      simp only [up_eval,map_sum,Finset.sum_apply]
      apply Direct.scalarSum (hv.inter (W.opened a))
      intro j
      exact section_smul (scalar_mul contMDiffOn_const (dual_smooth A g hv hx (hY j)))
        (formOf_smooth ho hs k V hv sub (fun l => Y (j.succAbove l))
          (fun l => hY _)) a i
  simp only [formOf,action_apply,map_smul,map_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_sub,AlternatingMap.smul_apply,AlternatingMap.sub_apply]
  apply section_smul contMDiffOn_const
  intro a i
  simp only [map_sub,Pi.sub_apply]
  exact (hu a i).sub (hd a i)

variable {h : W.Metric} {D : W.Connection}

def frozen (u : SumFiber A W x) : Sections A W :=
  fun y => (totalCoords A W x y).symm (totalCoords A W x x u)

lemma frozen_eq (u : SumFiber A W x) : frozen u x = u := LinearEquiv.symm_apply_apply _ _

def term (h : W.Metric) (b : Frame M x) (u v : SumFiber A W x) (k : ℕ) :=
  (k.factorial : ℂ)⁻¹ * ∑ t : Fin k → Fin M.dim,
    h.h x ((get k u).val (b ∘ t)) ((get k v).val (b ∘ t))

lemma pair_terms (h : W.Metric) (b : Frame M x) (u v : SumFiber A W x) :
    pair h x b u v = ∑ j : Fin (A.n+1), term h b u v j.val := by
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term
  rw [get,dite_eq_left j.isLt]
  rfl

lemma term_adjoint (h : W.Metric) (hk : Kahler.IsKahler A g) {b : Frame M x}
    (hb : orthonormal g x b) (u v : SumFiber A W x) (p : Tangent M x) (k : ℕ) :
    term h b (up g p u) v (k+1) = term h b u (down p v) k := by
  let w := formOf (frozen v) (k+1)
  let z := formOf (frozen (up g p u)) (k+1)
  let T := fun (a : Tangent M x) (r : Fin k → Tangent M x) =>
    dual A g p a • (@id (W.fiber x) ((get k u).val r))
  have he : term h b (up g p u) v (k+1) = Direct.metric h z w x b := by
    simp only [Direct.metric,z,w,formOf,frozen_eq,term]
  rw [he, Direct.altPair h b T z (by
    intro r
    simp only [z,formOf,frozen_eq,up_eval,T,mul_smul]),Finset.sum_comm]
  unfold term
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have eq := Direct.sumProj h b (formOf_anti (frozen v) (k+1)) (C0504.expand b hb)
    (fun a d => (Direct.Local.swapJ hk a d).trans (congrArg Neg.neg (g.symm x _ d)))
    p (b ∘ t) ((get k u).val (b ∘ t))
  simpa only [T,w,dual_eval,formOf,frozen_eq,down_eval,id] using eq

lemma pair_adjoint (h : W.Metric) (hk : Kahler.IsKahler A g) {b : Frame M x}
    (hb : orthonormal g x b) (u v : SumFiber A W x) (p : Tangent M x) :
    pair h x b (up g p u) v = pair h x b u (down p v) := by
  rw [pair_terms, pair_terms, Fin.sum_univ_succ, Fin.sum_univ_castSucc
    (fun j : Fin (A.n+1) => term h b u (down p v) j.val)]
  have e₀ : term h b (up g p u) v 0 = 0 := by
    simp [term,up_zero,ParallelFrames.metric_zero]
  have et : term h b u (down p v) A.n = 0 := by
    have e : get (A.n+1) v = 0 := fiber_zero (by omega) _
    have ez (a : W.fiber x) : h.h x a 0 = 0 := by
      rw [h.hermitian,ParallelFrames.metric_zero,star_zero]
    simp only [term,down_eval,e,Submodule.coe_zero,AlternatingMap.zero_apply,ez,
      Finset.sum_const_zero,mul_zero]
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,e₀,et,zero_add,add_zero]
  exact Finset.sum_congr rfl fun j _ => term_adjoint h hk hb u v p _

lemma action_skew (h : W.Metric) (hk : Kahler.IsKahler A g)
    (p : Tangent M x) (u v : SumFiber A W x) :
    (metric A g h).h x (action A W g x p u) v =
      -(metric A g h).h x u (action A W g x p v) := by
  let b := onb g x
  have hb : orthonormal g x b := onb_spec g x
  have e (a c d : SumFiber A W x) : pair h x b (a-c) d = pair h x b a d - pair h x b c d := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ c, pair_add, pair_smul,neg_one_mul, sub_eq_add_neg]
  have er : star root = root := by simp [root]
  change pair h x b _ v = -pair h x b u _
  rw [pair_star h b _ u,action_apply,action_apply,pair_smul,pair_smul,e,e,
      star_mul, er, star_sub, ← pair_star, ← pair_star,
      pair_adjoint h hk hb u v p,pair_star h b (up g p v) u, pair_adjoint h hk hb v u p]
  rw [← pair_star h b v (down p u)]
  ring

variable {h : W.Metric} {D : W.Connection}
variable (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h)

def globalD (s : (bundle A W).Section) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ ((bundle A W).fiber x) where
  toFun p j := ⟨Direct.dAlt h g hc hm (formOf_global s.property j.val) p,
    Direct.derivAnti h g hc hm (formOf_global s.property j.val) hk (formOf_anti s.val j.val) p⟩
  map_add' p w := by
    funext j
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    change Direct.deriv g D (formOf s.val j.val) x (p+w) v =
      Direct.deriv g D (formOf s.val j.val) x p v + Direct.deriv g D (formOf s.val j.val) x w v
    simp only [← Direct.dLinear_apply,map_add]
  map_smul' c p := by
    funext j
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    letI := Module.restrictScalars ℝ ℂ (W.fiber x)
    change Direct.deriv g D (formOf s.val j.val) x (c • p) v =
      c • Direct.deriv g D (formOf s.val j.val) x p v
    simp only [← Direct.dLinear_apply,map_smul]

lemma globalD_eval (s : (bundle A W).Section) (p : Tangent M x) (k : ℕ)
    (r : Fin k → Tangent M x) :
    (get (A := A) (W := W) (x := x) k (globalD hm hk hc s x p)).val r =
      Direct.deriv g D (formOf s.val k) x p r := by
  let f : ∀ l : ℕ, ↥(Fiber A W l x) := fun l =>
    ⟨Direct.dAlt h g hc hm (formOf_global s.property l) p,
    Direct.derivAnti h g hc hm (formOf_global s.property l) hk (formOf_anti s.val l) p⟩
  exact congrArg (fun z : ↥(Fiber A W k x) => z.val r) (get_all f k)

/-- Differentiate a global representative of the smooth germ. The tensor rule below
shows independence of the representative at each smooth point. -/
def localD (s : Sections A W) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ ((bundle A W).fiber x) := by
  classical
  exact if he : ∃ t : (bundle A W).Section, ∀ᶠ y in 𝓝 x, t.val y = s y then
    globalD hm hk hc he.choose x else 0

variable {U : Set M} {s t : Sections A W}

lemma localD_eval (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (p : Tangent M x) (k : ℕ) (Y : Fin k → TangentField M)
    (hy : ∀ i, VectorFieldOn M U (Y i)) :
    (get (A := A) (W := W) (x := x) k (localD hm hk hc s x p)).val (fun i => Y i x) =
      covD D (fun y => formOf s k y (fun i => Y i y)) x p -
        ∑ i, formOf s k x (update (fun j => Y j x) i (leviCivita g (Y i) x p)) := by
  classical
  have he := ParallelFrames.globalGerm ho hx hs
  rw [localD,dite_eq_left he,globalD_eval,Direct.tensor h g hc
    (formOf_global he.choose.property k) ho hx Y hy p]
  have ht := he.choose_spec
  obtain ⟨V,hV,hvo,hxv⟩ := mem_nhds_iff.mp (ht.and (ho.eventually_mem hx))
  have hv : V ⊆ U := fun _ e => (hV e).2
  have hy' := fun i => (hy i).mono hv
  have e := D.locality V hvo _ _
    (formOf_global he.choose.property k V hvo Y hy')
    (formOf_smooth ho hs k V hvo hv Y hy')
    (fun y h => by simp only [formOf,(hV h).1]) x hxv
  unfold covD
  rw [e]
  simp only [formOf,ht.self_of_nhds]

open Transport.Native TensorCalculus
lemma restrictSec {V : Set M} (hs : (bundle A W).SectionOn U s) (sub : V ⊆ U) :
    (bundle A W).SectionOn V s := fun a i => (hs a i).mono (inter_subset_inter_left_or_right sub)
  where
    inter_subset_inter_left_or_right {B : Set M} (e : V ⊆ U) : V ∩ B ⊆ U ∩ B :=
      fun _ h => ⟨e h.1,h.2⟩

lemma localD_spec (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (p : Tangent M x) (k : ℕ) (r : Fin k → Tangent M x) :
    (get (A := A) (W := W) (x := x) k (localD hm hk hc s x p)).val r =
      Direct.deriv g D (formOf s k) x p r := by
  have e := localD_eval hm hk hc (ho.inter (isOpen_extChartAt_source (I := M.model) x))
    ⟨hx,mem_extChartAt_source x⟩ (restrictSec hs inter_subset_left) p k
    (fun i => extend x (r i)) (fun i => (extend_smooth x _).mono inter_subset_right)
  simpa only [extend_self, Direct.deriv] using e

lemma localD_smooth (ho : IsOpen U) (hs : (bundle A W).SectionOn U s)
    {P : TangentField M} (hp : VectorFieldOn M U P) :
    (bundle A W).SectionOn U (fun y => localD hm hk hc s y (P y)) := by
  apply of_smooth ho
  intro k V hv sub X hX a i x hx
  obtain ⟨t,ht⟩ := ParallelFrames.globalGerm ho (sub hx.1) hs
  obtain ⟨B,hB,hbo,hxb⟩ := mem_nhds_iff.mp (ht.and (hv.eventually_mem hx.1))
  have hb : B ⊆ U := fun _ e => sub (hB e).2
  have eq := (Direct.smoothD h hc (formOf_global t.property k) g hv (hp.mono sub)
    X hX a i).contMDiffAt ((hv.inter (W.opened a)).mem_nhds hx)
  apply ContMDiffAt.contMDiffWithinAt
  apply eq.congr_of_eventuallyEq
  filter_upwards [hbo.mem_nhds hxb] with y hy
  have e := localD_eval hm hk hc hbo hy (restrictSec hs hb) (P y) k X
    (fun j => (hX j).mono (show B ⊆ V from fun _ e => (hB e).2))
  have hy' : B ⊆ V := fun _ e => (hB e).2
  have he := D.locality B hbo _ _
    (formOf_global t.property k B hbo X (fun j => (hX j).mono hy'))
    (formOf_smooth ho hs k B hbo hb X (fun j => (hX j).mono hy'))
    (fun z hz => by simp only [formOf,(hB hz).1]) y hy
  rw [Direct.tensor h g hc (formOf_global t.property k) hv (hB hy).2 X hX]
  unfold covD at *
  rw [he]
  simp only [formOf,(hB hy).1] at e ⊢
  rw [e]

lemma sec_add (hs : (bundle A W).SectionOn U s) (ht : (bundle A W).SectionOn U t) :
    (bundle A W).SectionOn U (fun y => s y + t y) := by
  intro a i
  change ScalarOn M _ (fun y => totalCoords A W a y (s y + t y) i)
  simp only [map_add]
  exact (hs a i).add (ht a i)

lemma localD_normal (ho : IsOpen U) (hx : x ∈ U) (p : Tangent M x)
    (k : ℕ) (r : Fin k → Tangent M x) :
    ∃ (V : Set M) (_ : IsOpen V) (_ : x ∈ V) (_ : V ⊆ U) (Y : Fin k → TangentField M),
      (∀ i, VectorFieldOn M V (Y i)) ∧ (∀ i, Y i x = r i) ∧
      ∀ s : Sections A W, (bundle A W).SectionOn U s →
      (get (A := A) (W := W) (x := x) k (localD hm hk hc s x p)).val r =
        covD D (fun y => formOf s k y (fun i => Y i y)) x p := by
  choose Y hy ey zy using fun i => Direct.normal g hm p (r i)
  have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have hy' := fun i => (hy i).mono (show U ∩ _ ⊆ _ from inter_subset_right)
  refine ⟨_,hv,⟨hx,mem_extChartAt_source x⟩,inter_subset_left,Y,hy',ey,?_⟩
  intro t ht
  have e := localD_eval hm hk hc hv ⟨hx,mem_extChartAt_source x⟩
    (restrictSec ht inter_subset_left) p k Y hy'
  simp only [ey,zy] at e
  have hz (i : Fin k) : formOf t k x (update r i 0) = 0 :=
    (formOf t k x).toMultilinearMap.map_coord_zero i (update_self _ _ _)
  simpa only [hz,Finset.sum_const_zero,sub_zero] using e
def value (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h) (s : Sections A W) (x : M) (p : Tangent M x) : SumFiber A W x := localD hm hk hc s x p



lemma value_add (ho : IsOpen U) (hs : (bundle A W).SectionOn U s)
    (ht : (bundle A W).SectionOn U t) (hx : x ∈ U) (p : Tangent M x) :
    value hm hk hc (fun y => s y + t y) x p = value hm hk hc s x p + value hm hk hc t x p := by
    apply total_ext
    intro k r
    obtain ⟨V,hv,hxv,hvu,Y,hy,_,e⟩ := localD_normal hm hk hc ho hx p k r
    rw [map_add,Submodule.coe_add,AlternatingMap.add_apply]
    unfold value
    rw [e _ (sec_add hs ht),e s hs,e t ht]
    have hh := LinearMap.congr_fun (D.add V hv _ _
      (formOf_smooth ho hs k V hv hvu Y hy) (formOf_smooth ho ht k V hv hvu Y hy) x hxv) p
    simp only [formOf,map_add,Submodule.coe_add,AlternatingMap.add_apply,covD]
    exact hh

lemma value_smul (ho : IsOpen U) {f : M → ℂ} (hf : ScalarOn M U f)
    (hs : (bundle A W).SectionOn U s) (hx : x ∈ U) (p : Tangent M x) :
    value hm hk hc (fun y => f y • s y) x p =
      (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x p)) • s x + f x • value hm hk hc s x p := by
    apply total_ext (A := A) (W := W) (x := x)
    intro k r
    obtain ⟨V,hv,hxv,hvu,Y,hy,ey,e⟩ := localD_normal hm hk hc ho hx p k r
    have hh := D.leibniz V hv f _ (hf.mono hvu) (formOf_smooth ho hs k V hv hvu Y hy) x hxv p
    simp only [ey] at hh
    have ht := section_smul (W := bundle A W) hf hs
    rw [map_add,map_smul,map_smul,Submodule.coe_add,AlternatingMap.add_apply,
      Submodule.coe_smul_of_tower,AlternatingMap.smul_apply,
      Submodule.coe_smul_of_tower,AlternatingMap.smul_apply]
    unfold value
    rw [e (fun y => f y • s y) ht,e s hs]
    simp only [formOf,map_smul,Submodule.coe_smul_of_tower,AlternatingMap.smul_apply,covD]
    exact hh

def connection (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h) : (bundle A W).Connection where
  D := localD hm hk hc
  smooth _ ho s P hs hp := localD_smooth hm hk hc ho (s := s) hs hp
  locality := by
    intro U ho s t hs ht eq x hx
    apply LinearMap.ext
    intro p
    apply total_ext (A := A) (W := W) (x := x)
    intro k r
    obtain ⟨V,hv,hxv,hvu,Y,hy,_,e⟩ := localD_normal hm hk hc ho hx p k r
    rw [e s hs,e t ht]
    exact LinearMap.congr_fun (D.locality V hv _ _
      (formOf_smooth ho hs k V hv hvu Y hy) (formOf_smooth ho ht k V hv hvu Y hy)
      (fun y hy => by simp only [formOf,eq y (hvu hy)]) x hxv) p
  add _ ho _ _ hs ht _ hx := LinearMap.ext (value_add hm hk hc ho hs ht hx)
  leibniz _ ho _ _ hf hs _ hx p := value_smul hm hk hc ho hf hs hx p

lemma value_eval (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (p : Tangent M x) (k : ℕ) (Y : Fin k → TangentField M)
    (hy : ∀ i, VectorFieldOn M U (Y i)) :
    covD D (fun y => formOf s k y (fun i => Y i y)) x p =
      (get k (value hm hk hc s x p)).val (fun i => Y i x) +
        ∑ i, formOf s k x (update (fun j => Y j x) i (leviCivita g (Y i) x p)) :=
  sub_eq_iff_eq_add.mp (localD_eval hm hk hc ho hx hs p k Y hy).symm

lemma grouped (h : W.Metric) (b : Frame M x) (s t : Sections A W)
    (L : ℂ →L[ℝ] ℝ) :
    L (pair h x b (s x) (t x)) = ∑ j : Fin (A.n+1),
      ∑ r : Fin j.val → Fin M.dim,
        Direct.realH h (L.comp (ContinuousLinearMap.mul ℝ ℂ (j.val.factorial : ℂ)⁻¹)) x
          (formOf s j.val x (b ∘ r)) (formOf t j.val x (b ∘ r)) := by
  unfold pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,map_sum]
  simp only [formOf,get,dite_eq_left j.isLt]
  rfl

lemma moving_term (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (ht : (bundle A W).SectionOn U t) (p : Tangent M x) (k : ℕ)
    {b : ∀ y : M, Frame M y} (hb : FrameOn M U b) (L : ℂ →L[ℝ] ℝ)
    (r : Fin k → Fin M.dim) :
    let P := fun i => leviCivita g (fun y => b y i) x p
    let R := Direct.realH h L x
    let a := formOf s k x (b x ∘ r)
    let c := formOf t k x (b x ∘ r)
    d (fun y => Direct.realH h L y (formOf s k y (b y ∘ r)) (formOf t k y (b y ∘ r))) x p =
      R ((get k (value hm hk hc s x p)).val (b x ∘ r)) c +
      R a ((get k (value hm hk hc t x p)).val (b x ∘ r)) +
      R (Direct.vary (formOf s k) (b x) P r) c + R a (Direct.vary (formOf t k) (b x) P r) := by
  let Y : Fin k → TangentField M := fun j y => b y (r j)
  have hy : ∀ i, VectorFieldOn M U (Y i) := fun i => hb (r i)
  have e := ParallelFrames.localCompatible hc ho hx
    (formOf_smooth ho hs k U ho Subset.rfl Y hy)
    (formOf_smooth ho ht k U ho Subset.rfl Y hy) L p
  dsimp only
  refine e.trans ?_
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  change Direct.realH h L x _ _ + Direct.realH h L x _ _ = _
  rw [value_eval hm hk hc ho hx hs p k Y hy,value_eval hm hk hc ho hx ht p k Y hy]
  rw [map_add, LinearMap.add_apply, map_add,add_add_add_comm,← add_assoc]
  rfl

/-- Test against a real functional so the two moving-frame corrections cancel
by skew symmetry of the Levi-Civita matrix. -/
lemma unitary_test (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (ht : (bundle A W).SectionOn U t) (p : Tangent M x) (L : ℂ →L[ℝ] ℝ) :
    d (fun y => L ((metric A g h).h y (s y) (t y))) x p =
      L ((metric A g h).h x (value hm hk hc s x p) (t x)) +
      L ((metric A g h).h x (s x) (value hm hk hc t x p)) := by
  obtain ⟨E,he⟩ := Direct.Local.adaptedExists hk x
  let V := U ∩ E.U
  have hv : IsOpen V := ho.inter E.opened
  have hxv : x ∈ V := ⟨hx,he⟩
  have hb : FrameOn M V E.b := fun i => (E.smooth i).mono inter_subset_right
  let l := fun j : Fin (A.n+1) => L.comp (ContinuousLinearMap.mul ℝ ℂ (j.val.factorial : ℂ)⁻¹)
  let F := fun (j : Fin (A.n+1)) (r : Fin j.val → Fin M.dim) (y : M) =>
    Direct.realH h (l j) y (formOf s j.val y (E.b y ∘ r)) (formOf t j.val y (E.b y ∘ r))
  have hf (j r) : DiffScalar x (F j r) := by
    apply diff_scalar_on hv hxv
    exact (l j).contMDiff.comp_contMDiffOn (h.smooth V hv _ _
      (formOf_smooth ho hs j.val V hv inter_subset_left _ (fun i => hb (r i)))
      (formOf_smooth ho ht j.val V hv inter_subset_left _ (fun i => hb (r i))))
  have eg : (fun y => L ((metric A g h).h y (s y) (t y))) =ᶠ[𝓝 x]
      (fun y => ∑ j, ∑ r, F j r y) := by
    filter_upwards [E.opened.mem_nhds he] with y hy
    rw [metric_spec h (E.onb y hy),grouped h _ s t]
  have ep : p = extend x p x := (extend_self x p).symm
  have ea (s : Sections A W) : value hm hk hc s x p = value hm hk hc s x (extend x p x) := congrArg _ ep
  rw [d_congr eg,d_sum Finset.univ _ (fun j => ?_) p,metric_spec h (E.onb x he),
    metric_spec h (E.onb x he),ea s,ea t,grouped h _ (fun y => value hm hk hc s y (extend x p y)) t,
    grouped h _ s (fun y => value hm hk hc t y (extend x p y))]
  · simp only [formOf,extend_self]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d_sum Finset.univ _ (hf j)]
    let P := fun i => leviCivita g (fun y => E.b y i) x p
    have sk := Direct.varySkew (u := formOf s j.val) h (l j) (formOf t j.val) (E.b x)
      (E.onb x he) P (fun i k => Direct.Local.realSkew he p k i)
    unfold F
    simp only [moving_term hm hk hc hv hxv (restrictSec hs inter_subset_left)
      (restrictSec ht inter_subset_left) p j.val hb (l j),Finset.sum_add_distrib]
    rw [sk,neg_add_cancel_right]
    rfl
  · have hh : DiffScalar x (∑ r, F j r) := MDifferentiableAt.sum fun r _ => hf j r
    simpa only [show (∑ r, F j r) = (fun y => ∑ r, F j r y) from funext fun y => Finset.sum_apply _ _ _] using hh

lemma unitary : Spin.Unitary (metric A g h) (connection hm hk hc) := by
  intro U ho s t hs ht x hx p
  have he (L : ℂ →L[ℝ] ℝ) :
      L (Spin.diff (fun y => (metric A g h).h y (s y) (t y)) x p) =
      L ((metric A g h).h x (value hm hk hc s x p) (t x) +
        (metric A g h).h x (s x) (value hm hk hc t x p)) := by
    rw [map_add]
    exact (DeRhamSquare.dir_post L (((metric A g h).smooth U ho _ _ hs ht).contMDiffAt
      (ho.mem_nhds hx)) p).trans (unitary_test hm hk hc ho hx hs ht p L)
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

lemma sign_parallel (ho : IsOpen U) (hs : (bundle A W).SectionOn U s)
    (hx : x ∈ U) (p : Tangent M x) :
    value hm hk hc (fun y => signOp A W y (s y)) x p = signOp A W x (value hm hk hc s x p) := by
  apply total_ext
  intro k r
  obtain ⟨V,hv,hxv,hvu,Y,hy,_,e⟩ := localD_normal hm hk hc ho hx p k r
  rw [get_sign,Submodule.coe_smul_of_tower,AlternatingMap.smul_apply]
  unfold value
  rw [e _ (sign_smooth ho s hs),e s hs]
  simp only [formOf,get_sign,Submodule.coe_smul_of_tower,AlternatingMap.smul_apply]
  exact Direct.dConst hv hxv (formOf_smooth ho hs k V hv hvu Y hy) p _

def Jet (D : W.Connection) (U : Set M) (x : M) (p : Tangent M x) (u : Sec W) (a : W.fiber x) :=
  W.SectionOn U u ∧ covD D u x p = a

variable {p : Tangent M x}

lemma jet_add (ho : IsOpen U) (hx : x ∈ U) {u v : Sec W} {a b : W.fiber x}
    (hu : Jet D U x p u a) (hv : Jet D U x p v b) :
    Jet D U x p (fun y => u y + v y) (a+b) := by
  constructor
  · intro z i
    simp only [map_add,Pi.add_apply]
    exact (hu.1 z i).add (hv.1 z i)
  · rw [← hu.2,← hv.2]
    exact LinearMap.congr_fun (D.add _ ho _ _ hu.1 hv.1 x hx) p

lemma jet_scale (ho : IsOpen U) (hx : x ∈ U) {u : Sec W} {a : W.fiber x}
    (c : ℂ) (hu : Jet D U x p u a) : Jet D U x p (fun y => c • u y) (c • a) :=
  ⟨section_smul contMDiffOn_const hu.1,
    (Direct.dConst ho hx hu.1 p c).trans (congrArg (c • ·) hu.2)⟩

lemma jet_sub (ho : IsOpen U) (hx : x ∈ U) {u v : Sec W} {a b : W.fiber x}
    (hu : Jet D U x p u a) (hv : Jet D U x p v b) :
    Jet D U x p (fun y => u y - v y) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using jet_add ho hx hu (jet_scale ho hx (-1) hv)

lemma jet_sum {ι : Type} (ho : IsOpen U) (hx : x ∈ U) (I : Finset ι)
    {u : ι → Sec W} {a : ι → W.fiber x} (hu : ∀ i, Jet D U x p (u i) (a i)) :
    Jet D U x p (fun y => ∑ i ∈ I, u i y) (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have he : W.SectionOn U (fun _ => 0) := by
      intro z i
      simp only [map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    exact ⟨he,by simpa using Direct.dConst (D := D) ho hx he p 0⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact jet_add ho hx (hu i) ih

lemma metric_direction (ho : IsOpen U) (hx : x ∈ U) {X Y : TangentField M}
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hz : leviCivita g Y x p = 0) :
    d (fun y => g.g y (X y) (Y y)) x p = g.g x (leviCivita g X x p) (Y x) := by
  have e := TensorCalculus.compatible M g _ (ho.inter (isOpen_extChartAt_source (I := M.model) x))
    _ _ _ ((extend_smooth x p).mono inter_subset_right) (hX.mono inter_subset_left)
      (hY.mono inter_subset_left) x ⟨hx,mem_extChartAt_source x⟩
  simpa only [nabla,extend_self,hz,map_zero,add_zero] using e

lemma dual_direction (ho : IsOpen U) (hx : x ∈ U) {X Y : TangentField M}
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hz : leviCivita g Y x p = 0)
    (hk : Kahler.IsKahler A g) :
    Spin.diff (fun y => dual A g (X y) (Y y)) x p = dual A g (leviCivita g X x p) (Y x) := by
  let Z := Kahler.J A Y
  have hZ : VectorFieldOn M U Z := Kahler.smoothJ A ho hY
  have h0 : leviCivita g Z x p = 0 := by
    rw [show Z = Kahler.J A Y from rfl,Kahler.parallelJ A g hk ho hY hx,hz,map_zero]
  let L := ((2:ℂ)⁻¹) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let f := fun y => g.g y (X y) (Y y)
  let l := fun y => g.g y (X y) (Z y)
  have hf := ((g.smooth U ho X Y hX hY).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hl := ((g.smooth U ho X Z hX hZ).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  let P := fun y => (f y,l y)
  have ep : HasMFDerivAt M.model 𝓘(ℝ,ℝ × ℝ) P x
      ((mfderiv M.model 𝓘(ℝ,ℝ) f x).prod (mfderiv M.model 𝓘(ℝ,ℝ) l x)) :=
    ⟨(hf.prodMk_space hl).continuousAt,hf.hasMFDerivAt.2.prodMk hl.hasMFDerivAt.2⟩
  change @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (L ∘ P) x p) = _
  rw [mfderiv_comp x L.mdifferentiableAt ep.mdifferentiableAt,L.mfderiv_eq,ep.mfderiv]
  change L (d f x p,d l x p) = _
  rw [metric_direction ho hx hX hY hz,metric_direction ho hx hX hZ h0]
  rfl

variable {p : Tangent M x}
lemma normal_eval (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    (Y : Fin q → TangentField M) (hy : ∀ i, VectorFieldOn M U (Y i))
    (hz : ∀ i, leviCivita g (Y i) x p = 0) :
    Jet D U x p (fun y => formOf s q y (fun i => Y i y))
      ((get q (value hm hk hc s x p)).val (fun i => Y i x)) := by
  refine ⟨formOf_smooth ho hs q U ho Subset.rfl Y hy,?_⟩
  rw [value_eval hm hk hc ho hx hs p q Y hy]
  have he (i : Fin q) : formOf s q x (update (fun j => Y j x) i 0) = 0 :=
    (formOf s q x).toMultilinearMap.map_coord_zero i (update_self _ _ _)
  simp only [hz,he,Finset.sum_const_zero,add_zero]

lemma normal_down (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X)
    (Y : Fin q → TangentField M) (hy : ∀ i, VectorFieldOn M U (Y i))
    (hz : ∀ i, leviCivita g (Y i) x p = 0) :
    Jet D U x p (fun y => (get q (down (X y) (s y))).val (fun i => Y i y))
      ((get q (down (leviCivita g X x p) (s x))).val (fun i => Y i x) +
       (get q (down (X x) (value hm hk hc s x p))).val (fun i => Y i x)) := by
  simp only [down_eval]
  refine ⟨formOf_smooth ho hs (q+1) U ho Subset.rfl _ (Direct.consSm hX hy),?_⟩
  have e := value_eval hm hk hc ho hx hs p (q+1) _ (Direct.consSm hX hy)
  rw [Fin.sum_univ_succ] at e
  have he (i : Fin q) : formOf s (q+1) x
      (update (Matrix.vecCons (X x) (fun j => Y j x)) i.succ 0) = 0 :=
    (formOf s (q+1) x).toMultilinearMap.map_coord_zero i.succ (update_self _ _ _)
  simp only [Matrix.vecCons,Fin.cons_zero,Fin.cons_succ,hz,Fin.update_cons_zero] at e he
  simp only [he,Finset.sum_const_zero,add_zero] at e
  rw [add_comm (_ : W.fiber x)]
  exact e

lemma normal_up (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X)
    (Y : Fin q → TangentField M) (hy : ∀ i, VectorFieldOn M U (Y i))
    (hz : ∀ i, leviCivita g (Y i) x p = 0) :
    Jet D U x p (fun y => (get q (up g (X y) (s y))).val (fun i => Y i y))
      ((get q (up g (leviCivita g X x p) (s x))).val (fun i => Y i x) +
       (get q (up g (X x) (value hm hk hc s x p))).val (fun i => Y i x)) := by
  cases q with
  | zero =>
    simp only [up_zero,Submodule.coe_zero,AlternatingMap.zero_apply,add_zero]
    have he : W.SectionOn U (fun _ => 0) := by
      intro z i
      simp only [map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    exact ⟨he,by simpa using Direct.dConst (D := D) ho hx he p 0⟩
  | succ k =>
    simp only [up_eval,mul_smul,← Finset.sum_add_distrib,← smul_add]
    apply jet_sum ho hx
    intro i
    apply jet_scale ho hx
    let Z := fun j => Y (i.succAbove j)
    have ht := normal_eval hm hk hc ho hx hs Z (fun _ => hy _) (fun _ => hz _)
    have hf := dual_smooth A g ho hX (hy i)
    refine ⟨section_smul hf ht.1,?_⟩
    have e := D.leibniz U ho _ _ hf ht.1 x hx p
    change _ = Spin.diff (fun y => dual A g (X y) (Y i y)) x p •
      formOf s k x (fun j => Z j x) +
      dual A g (X x) (Y i x) • covD D (fun y => formOf s k y (fun j => Z j y)) x p at e
    rw [dual_direction ho hx hX (hy i) (hz i) hk,ht.2] at e
    exact e

/-- Normal argument fields remove all slot corrections except the derivative
of the inserted field. The projected metric dual differentiates by parallelism of J. -/
lemma action_compatible (ho : IsOpen U) (hx : x ∈ U) (hs : (bundle A W).SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X) (p : Tangent M x) :
    value hm hk hc (fun y => action A W g y (X y) (s y)) x p =
      action A W g x (leviCivita g X x p) (s x) +
      action A W g x (X x) (value hm hk hc s x p) := by
  apply total_ext
  intro k r
  choose Y hy ey zy using fun i => Direct.normal g hm p (r i)
  have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have hy' := fun i => (hy i).mono (show U ∩ _ ⊆ _ from inter_subset_right)
  have hxv : x ∈ U ∩ (extChartAt M.model x).source := ⟨hx,mem_extChartAt_source x⟩
  have hs' := restrictSec hs (show U ∩ (extChartAt M.model x).source ⊆ U from inter_subset_left)
  have hX' := hX.mono (show U ∩ (extChartAt M.model x).source ⊆ U from inter_subset_left)
  have e := (normal_eval hm hk hc hv hxv (action_smooth (g := g) hv hX' hs') Y hy' zy).2
  have e' := (jet_scale hv hxv root (jet_sub hv hxv
    (normal_up hm hk hc hv hxv hs' hX' Y hy' zy)
    (normal_down hm hk hc hv hxv hs' hX' Y hy' zy))).2
  simp only [ey] at e e'
  rw [← e]
  simp only [formOf,action_apply,map_add,map_smul,map_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_add,Submodule.coe_sub,AlternatingMap.smul_apply,AlternatingMap.add_apply,
    AlternatingMap.sub_apply]
  rw [e',add_sub_add_comm,smul_add]

def moduleData (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h) :
    Spin.CliffordModule g (bundle A W) where
  closed := hm
  h := metric A g h
  D := connection hm hk hc
  unitary := unitary hm hk hc
  c := action A W g
  smooth _ ho _ _ hx hs := action_smooth (g := g) ho hx hs
  clifford _ := clifford hk W
  skew _ := action_skew h hk
  compatible _ ho _ _ hx hs _ hy p := action_compatible hm hk hc ho hy hs hx p

def grading (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h) :
    Spin.Grading (moduleData hm hk hc) where
  gamma := signOp A W
  smooth _ ho s hs := sign_smooth ho s hs
  square _ := sign_square
  symmetric x := sign_symmetric h (onb g x)
  parallel _ ho _ hs _ hx p := sign_parallel hm hk hc ho hs hx p
  odd _ _ := odd _

def exterior (hm : Closed M) (hk : Kahler.IsKahler A g) (hc : Integration.Compatible D h) :
    CanonicalExterior A g h D where
  E := bundle A W
  K := moduleData hm hk hc
  G := grading hm hk hc
  identify x := LinearEquiv.refl ℂ (SumFiber A W x)
  section_iff _ ho s := section_iff ho s
  parity _ _ _ := rfl
  metric _ _ hb := metric_spec h hb
  connection := by
    intro U ho s hs x hx p k r
    change component k x (value hm hk hc s x p) r =
      Direct.deriv g D (fun y => component k y (s y)) x p r
    have e : (fun y => component k y (s y)) = formOf (A := A) (W := W) s k :=
      funext fun y => (get_component (A := A) (W := W) (x := y) (s y) k).symm
    rw [e,← get_component]
    exact localD_spec hm hk hc ho hx hs p k r
  action x p u k r := action_eval (g := g) p u k r

end IndexGeometry.GEO12.D01_10.Total

namespace IndexGeometry.GEO12.D0110Exterior

theorem canonicalExterior_exists : D01_10.exteriorResult := by
  intro M hm A g hk W H h D hc _
  exact ⟨D01_10.Total.exterior hm hk hc⟩

end IndexGeometry.GEO12.D0110Exterior

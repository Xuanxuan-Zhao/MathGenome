import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftLocalAnalysis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftPersistentAnalysis

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers Persistent
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace LocalExtension
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

/-- Arbitrary extensions at this vertex alone. -/
def deep (i : ℕ) (q : Entry M a i) : Prop :=
  ∀ k (e : i ≤ k), ∃ v, pull M a e v = q

def reaches (i : ℕ) (q : Entry M a i) (n : ℕ) : Prop :=
  ∃ j, n ≤ j ∧ ∃ h : i ≤ j, ∃ v, deep M a j v ∧ pull M a h v = q

def branches (i : ℕ) (s : tailObj M a i ⟶ M.T a.val.base) : Prop :=
  ∀ n, ∃ q : Entry M a i, Layers.step M a i ≫ q = s ∧ reaches M a i q n

theorem dead_end (s : M.T a.val.base ⟶ M.T a.val.base)
    (hs : branches M a 0 s) (hne : s ≠ 0) :
    ∃ i, ∃ t : tailObj M a i ⟶ M.T a.val.base, branches M a i t ∧
      ¬ ∃ q : Entry M a i, Layers.step M a i ≫ q = t ∧ ∀ n, reaches M a i q n := by
  by_contra bad
  let R (i : ℕ) := {t : tailObj M a i ⟶ M.T a.val.base // branches M a i t}
  have lift (i) (t : R i) : ∃ v : R (i+1), Layers.step M a i ≫ v.val = t.val := by
    obtain ⟨q,hq,e⟩ : ∃ q : Entry M a i, Layers.step M a i ≫ q = t.val ∧
        ∀ n, reaches M a i q n := by_contra fun h => bad ⟨i,t.val,t.property,h⟩
    refine ⟨⟨q,?_⟩,hq⟩
    intro n
    obtain ⟨j,hj,h,v,d,rfl⟩ := e (max n (i+1))
    have l : i+1 ≤ j := by omega
    exact ⟨pull M a l v,twice M a (Nat.le_succ i) l v, j,by omega,l,v,d,rfl⟩
  choose f hf using lift
  let z : ∀ i, R i := Nat.rec ⟨s,hs⟩ f
  have hz := compatible_zero M a (fun i => (z (i+1)).val) (fun i => hf (i+1) (z (i+1)))
  apply hne
  have eq : Layers.step M a 0 ≫ (z 1).val = s := hf 0 (z 0)
  exact eq.symm.trans ((congrArg (fun q : Entry M a 0 => Layers.step M a 0 ≫ q) (hz 0)).trans (comp_zero))

variable (F : BottSystem B) (w : M.Invariance) (p : ∀ i, Entry M a i)
  (hp : ∀ i, Realized M F w (connectedFamily B) a i (p i))

include hp in
theorem starts : branches M a 0 (defect M F w a.val.base) := by
  intro n
  refine ⟨pull M a (Nat.zero_le n) (p n),?_,n,le_rfl,Nat.zero_le n,p n,?_,rfl⟩
  · obtain ⟨z,_,hz,ez⟩ := hp n n le_rfl
    have ze : z a = p n := by simpa [restrict] using ez
    change inc (layerCone M a.val.base) ⟨0⟩ ≫ (seq M a.val).map _ ≫ p n = _
    rw [← Category.assoc,seq_inc,← ze]
    exact hz a
  · intro k e
    obtain ⟨z,_,_,ez⟩ := hp n k e
    exact ⟨z a,ez⟩

variable {i j : ℕ}

theorem deep_pull (h : i ≤ j) {v : Entry M a j} (hv : deep M a j v) :
    deep M a i (pull M a h v) := by
  intro k e
  obtain ⟨t,rfl⟩ := hv (max j k) (le_max_left _ _)
  exact ⟨pull M a (le_max_right _ _) t,
    (twice M a e _ t).trans (twice M a h _ t).symm⟩

theorem at_depth {q : Entry M a i} (e : i ≤ j) (h : reaches M a i q j) :
    ∃ v, deep M a j v ∧ pull M a e v = q := by
  obtain ⟨k,hk,_,v,hv,rfl⟩ := h
  exact ⟨_,deep_pull M a hk hv,twice M a e hk v⟩

theorem combine_depth {q r : Entry M a i} (e : i ≤ j)
    (h : reaches M a i q j) (g : reaches M a i r j) (b : Bool) :
    reaches M a i (if b then q + r else q - r) j := by
  obtain ⟨u,hu,rfl⟩ := at_depth M a e h
  obtain ⟨v,hv,rfl⟩ := at_depth M a e g
  refine ⟨j,le_rfl,e,if b then u+v else u-v,?_,by cases b <;> simp⟩
  intro k f
  obtain ⟨x,hx⟩ := hu k f
  obtain ⟨y,hy⟩ := hv k f
  exact ⟨if b then x+y else x-y,by cases b <;> simp [hx,hy]⟩

/-- A test solely on the ordinary suspended skeleta. -/
def extendsTwice (i j : ℕ) (t : sl M a i ⟶ M.T a.val.base) : Prop :=
  ∃ e : i ≤ j, ∃ u : sl M a j ⟶ M.T a.val.base,
    suspendedStep M a e ≫ u = t ∧
    ∀ k (f : j ≤ k), ∃ v : sl M a k ⟶ M.T a.val.base, suspendedStep M a f ≫ v = u

theorem boundary_zero (i : ℕ) (t : sl M a i ⟶ M.T a.val.base) :
    inc (layerCone M a.val.base) ⟨i⟩ ≫ bd (layerCone M a.val.base) ⟨i⟩ ≫ t = 0 :=
  (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).2.1 _).1 _).mpr ⟨t,rfl⟩

theorem lift_one {q : Entry M a j} (e : i ≤ j)
    (t : sl M a i ⟶ M.T a.val.base)
    (ht : bd (layerCone M a.val.base) ⟨i⟩ ≫ t = pull M a e q) :
    ∃ u : sl M a j ⟶ M.T a.val.base, suspendedStep M a e ≫ u = t ∧
      bd (layerCone M a.val.base) ⟨j⟩ ≫ u = q := by
  have hn := boundary_zero M a i t
  rw [ht] at hn
  change inc _ _ ≫ (seq M a.val).map (homOfLE e) ≫ q = 0 at hn
  rw [← Category.assoc,seq_inc] at hn
  obtain ⟨u,hu,he⟩ := lift_boundary M a e q hn (𝟙 _) t (by rw [Category.comp_id,ht])
  exact ⟨u,hu,by rw [he,Category.comp_id]⟩

theorem test (e : i ≤ j) (t : sl M a i ⟶ M.T a.val.base) :
    extendsTwice M a i j t ↔
    reaches M a i (bd (layerCone M a.val.base) ⟨i⟩ ≫ t) j := by
  constructor
  · rintro ⟨_,u,rfl,h⟩
    refine ⟨j,le_rfl,e,bd (layerCone M a.val.base) ⟨j⟩ ≫ u,?_,?_⟩
    · intro k f
      obtain ⟨v,rfl⟩ := h k f
      refine ⟨bd (layerCone M a.val.base) ⟨k⟩ ≫ v,?_⟩
      change (seq M a.val).map (homOfLE f) ≫ _ ≫ v = _
      rw [← Category.assoc,slide,Category.assoc]
    · change (seq M a.val).map (homOfLE e) ≫ _ ≫ u = _
      rw [← Category.assoc,slide,Category.assoc]
  · intro h
    obtain ⟨q,d,eq⟩ := at_depth M a e h
    obtain ⟨u,hu,hq⟩ := lift_one M a e t eq.symm
    refine ⟨e,u,hu,fun k f => ?_⟩
    obtain ⟨r,rfl⟩ := d k f
    obtain ⟨v,hv,_⟩ := lift_one M a f u hq
    exact ⟨v,hv⟩

theorem step_zero (i : ℕ) (v : sourceCell M a i ⟶ M.T a.val.base) :
    Layers.step M a i ≫ fromTail M a i ≫ v = 0 := by
  cases i with
  | zero => exact boundary_zero M a 0 v
  | succ i =>
    let A := JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor.map
      (attaching M a i)
    have h : L.map A ≫ L.map (convenientCofiberInclusion A) ≫ v = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H) A).1 _).1 _).mpr ⟨v,rfl⟩
    change (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫
      (bd (layerCone M a.val.base) ⟨i+1⟩ ≫ L.map (convenientCofiberInclusion A)) ≫ v = _
    rw [Category.assoc,← Category.assoc,slide,Category.assoc]
    exact (congrArg (fun t => bd (layerCone M a.val.base) ⟨i⟩ ≫ t) h).trans comp_zero

def near (i j : ℕ) (v : sourceCell M a i ⟶ M.T a.val.base) :=
  extendsTwice M a i (max i j) (cellProjection M a i ≫ v)

theorem near_iff (i j : ℕ) (v : sourceCell M a i ⟶ M.T a.val.base) :
    near M a i j v ↔ reaches M a i (fromTail M a i ≫ v) (max i j) := by
  have e : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
    cases i with
    | zero => exact Category.comp_id _
    | succ i => rfl
  rw [near,test M a (le_max_left i j),← Category.assoc,e]

include hp in
theorem local_obstruction (bad : defect M F w a.val.base ≠ 0) :
    ∃ i, ∃ t : ℕ → (sourceCell M a i ⟶ M.T a.val.base),
      (∀ j l, j ≤ l → near M a i j (t l - t j)) ∧
      ¬ ∃ v, ∀ j, near M a i j (v - t j) := by
  obtain ⟨i,s,hs,blocked⟩ := dead_end M a _ (starts M a F w p hp) bad
  choose q hq dq using fun n => hs (max i n)
  choose t ht using fun n => source_factor M a i (q n - q 0)
    (by rw [Preadditive.comp_sub,hq,hq,sub_self])
  refine ⟨i,t,?_,?_⟩
  · intro j l e
    rw [near_iff,Preadditive.comp_sub,ht,ht,sub_sub_sub_cancel_right]
    obtain ⟨k,hk,r⟩ := dq l
    have h : reaches M a i (q l) (max i j) :=
      ⟨k,(max_le_max_left i e).trans hk,r⟩
    exact combine_depth M a (le_max_left i j) h (dq j) false
  · rintro ⟨v,hv⟩
    apply blocked
    refine ⟨fromTail M a i ≫ v + q 0,by rw [Preadditive.comp_add,step_zero,zero_add,hq],?_⟩
    intro n
    have d := (near_iff M a i n _).mp (hv n)
    rw [Preadditive.comp_sub,ht] at d
    have h := combine_depth M a (le_max_left i n) d (dq n) true
    simp only [↓reduceIte] at h
    rw [show fromTail M a i ≫ v - (q n - q 0) + q n = fromTail M a i ≫ v + q 0 by abel] at h
    obtain ⟨k,hk,r⟩ := h
    exact ⟨k,(le_max_right _ _).trans hk,r⟩

theorem weaken {l : ℕ} (e : j ≤ l) {t : sourceCell M a i ⟶ M.T a.val.base}
    (ht : near M a i l t) : near M a i j t := by
  obtain ⟨k,hk,h⟩ := (near_iff M a i l t).mp ht
  exact (near_iff M a i j t).mpr ⟨k,(max_le_max_left i e).trans hk,h⟩

include hp in
/-- A nonzero defect forces arbitrarily late losses of extension, even
when the first extension can itself be extended to every finite depth. -/
theorem strict_losses (bad : defect M F w a.val.base ≠ 0) :
    ∃ i, ∀ j, i ≤ j → ∃ k > j, ∃ t : sourceCell M a i ⟶ M.T a.val.base,
      extendsTwice M a i j (cellProjection M a i ≫ t) ∧
      ¬ extendsTwice M a i k (cellProjection M a i ≫ t) := by
  obtain ⟨i,t,h,c⟩ := local_obstruction M a F w p hp bad
  refine ⟨i,fun j hij => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, ¬ near M a i k (t j - t k) := by
    by_contra! d
    exact c ⟨t j,d⟩
  have e : j < k := lt_of_not_ge (fun f => hk (h k j f))
  have hn := h j k e.le
  have hn' : near M a i j (t j - t k) := by
    rw [near_iff] at hn ⊢
    obtain ⟨l,hl,f,u,hu,eq⟩ := hn
    refine ⟨l,hl,f,-u,?_,?_⟩
    · intro n g
      obtain ⟨v,hv⟩ := hu n g
      exact ⟨-v,by rw [map_neg,hv]⟩
    · rw [map_neg,eq,← Preadditive.comp_neg,neg_sub]
  unfold near at hn' hk
  rw [max_eq_right hij] at hn'
  rw [max_eq_right (hij.trans e.le)] at hk
  exact ⟨k,e,_,hn',hk⟩


open Filter

variable (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)

def settles (i k : ℕ) : Prop :=
  ∃ t : (seq M a.val).obj i ⟶ tailObj M a k,
    ∀ᶠ n in U, center M a p i n ≫ quotient M a k = t

theorem center_eq {n : ℕ} (h : i ≤ n) :
    center M a p i n = pull M a h (p n) := by
  exact (show ∀ k (e : i ≤ k), k = n → pull M a e (p k) = pull M a h (p n)
    from fun k e he => by subst k; rfl) _ _ (max_eq_right h)

include hp in
theorem center_lift (i n : ℕ) :
    inc (layerCone M a.val.base) ⟨i⟩ ≫ center M a p i n = defect M F w a.val.base := by
  obtain ⟨z,_,hz,ez⟩ := hp (max i n) (max i n) le_rfl
  have ze : z a = p (max i n) := by simpa [restrict] using ez
  change inc _ _ ≫ (seq M a.val).map (homOfLE (le_max_left i n)) ≫ p (max i n) = _
  rw [← Category.assoc,seq_inc,← ze]
  exact hz a

include hp in
theorem center_difference (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    center M a p i m - center M a p i n ∈ future M a i n := by
  apply approx_mono M a p F w hp h
  unfold approx
  rw [sub_self]
  exact Submodule.zero_mem _

include hu in
theorem center_step (i : ℕ) :
    ∀ᶠ n in U, Layers.step M a (i+1) ≫ center M a p (i+1) n = center M a p i n := by
  filter_upwards [(eventually_ge_atTop (i+1)).filter_mono hu] with n h
  rw [center_eq M a p h,center_eq M a p (Nat.le_of_succ_le h)]
  exact twice M a (Nat.le_succ i) h _

theorem settles_zero (i : ℕ) :
    settles M a p U i 0 ↔ ∃ t, ∀ᶠ n in U, center M a p i n = t := by
  simp [settles,quotient,tailObj]

include hp hu in
theorem first_source (bad : defect M F w a.val.base ≠ 0) :
    ∃ i, ¬ settles M a p U i 0 ∧
      ∃ s : tailObj M a i ⟶ M.T a.val.base,
        ∀ᶠ n in U, Layers.step M a i ≫ center M a p i n = s := by
  classical
  have ex : ∃ i, ¬ settles M a p U i 0 := by
    by_contra! h
    choose z hz using fun i => (settles_zero M a p U i).mp (h i)
    have zero := compatible_zero M a z (by
      intro i
      obtain ⟨n,h₁,h₂,h₃⟩ := ((center_step M a p U hu i).and ((hz i).and (hz (i+1)))).exists
      rw [← h₃,← h₂]
      exact h₁)
    obtain ⟨n,hn⟩ := (hz 0).exists
    apply bad
    rw [← center_lift M a F w p hp 0 n,hn,zero,comp_zero]
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have prior : ∀ {m : ℕ}, m < Nat.find ex → ¬ ¬ settles M a p U m 0 := fun e => Nat.find_min ex e
  generalize Nat.find ex = i at prior ⊢
  cases i with
  | zero => exact ⟨_,Eventually.of_forall (center_lift M a F w p hp 0)⟩
  | succ i =>
    obtain ⟨s,hs⟩ := (settles_zero M a p U i).mp (not_not.mp (prior (Nat.lt_succ_self i)))
    refine ⟨s,?_⟩
    filter_upwards [center_step M a p U hu i,hs] with n he hn
    exact he.trans hn

include hp in
theorem last_target (i : ℕ) (h : ¬ settles M a p U i 0) :
    ∃ k ≤ i, ¬ settles M a p U i k ∧ settles M a p U i (k+1) := by
  have top : settles M a p U i (i+1) := by
    refine ⟨center M a p i 0 ≫ quotient M a (i+1),Eventually.of_forall fun n => ?_⟩
    have he := (mem M a).mp (within M a i 0
      (center_difference M a F w p hp i (Nat.zero_le n)))
    have hz := boundaryRange_zero M w _ (proj_boundary M _ (he i le_rfl))
    rw [Preadditive.sub_comp] at hz
    exact sub_eq_zero.mp hz
  by_contra hn
  apply h
  suffices ∀ k ≤ i+1, settles M a p U i k from this 0 (Nat.zero_le _)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact top
  | of_succ k hk ih =>
    by_contra hh
    exact hn ⟨k,by omega,hh,ih⟩

/-- The actual lifts, restricted to the same source level and projected
to the same target tail. -/
def track (i k n : ℕ) := center M a p i n ≫ quotient M a k

include hp hu in
theorem escape (bad : defect M F w a.val.base ≠ 0) :
    ∃ i k, k ≤ i ∧ ∃ S ∈ U,
      (∀ n ∈ S, ∀ m ∈ S, n ≤ m →
        track M a p i k m - track M a p i k n ∈ piece M a i k n) ∧
      ∀ T : Set ((seq M a.val).obj i ⟶ tailObj M a k), T.Finite →
        ∀ᶠ n in U, track M a p i k n ∉ T := by
  obtain ⟨i,hi,s,hs⟩ := first_source M a F w p hp U hu bad
  obtain ⟨k,hk,ne,t,ht⟩ := last_target M a F w p hp U i hi
  refine ⟨i,k,hk,{n | Layers.step M a i ≫ center M a p i n = s ∧ center M a p i n ≫ quotient M a (k+1) = t},hs.and ht,?_,?_⟩
  · intro n hn m hm le
    unfold track
    rw [← Preadditive.sub_comp]
    refine ⟨⟨_,⟨center_difference M a F w p hp i le,LinearMap.mem_ker.mpr ?_⟩,rfl⟩,
      LinearMap.mem_ker.mpr ?_⟩
    · change Layers.step M a i ≫ (_ - _) = 0
      rw [Preadditive.comp_sub,hm.1,hn.1,sub_self]
    · change ((_ - _) ≫ quotient M a k) ≫ Layers.step M a k = 0
      rw [Category.assoc,Layers.next,Preadditive.sub_comp,hm.2,hn.2,sub_self]
  · intro T hT
    apply Ultrafilter.eventually_not.mpr
    intro h
    have ex : ∀ᶠ n in U, ∃ v ∈ T, track M a p i k n = v := by
      filter_upwards [h] with n hn
      exact ⟨_,hn,rfl⟩
    obtain ⟨v,_,hv⟩ := (Ultrafilter.eventually_exists_mem_iff hT).mp ex
    exact ne ⟨v,hv⟩

include hp in
/-- After any prescribed thinning, a single source and target cell layer
works for all pairs. The excluded differences may depend on the earlier
index of the pair. -/
theorem sparse_blocks (bad : defect M F w a.val.base ≠ 0)
    (A : Set ℕ) (hA : A.Infinite) :
    ∃ i k, k ≤ i ∧
      ∀ E : ℕ → Set ((seq M a.val).obj i ⟶ tailObj M a k), (∀ n, (E n).Finite) →
      ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ r, f r ∈ A ∧ i ≤ f r) ∧
        ∀ r s, r < s →
          let q := track M a p i k (f s) - track M a p i k (f r)
          q ∈ piece M a i k (f r) ∧ q ≠ 0 ∧ q ∉ E (f r) := by
  have freq : ∃ᶠ n in atTop, n ∈ A := by
    rw [← Nat.cofinite_eq_atTop]
    exact Set.infinite_iff_frequently_cofinite.mp hA
  let G := (atTop : Filter ℕ) ⊓ Filter.principal A
  have : NeBot G := frequently_mem_iff_neBot.mp freq
  let V := Ultrafilter.of G
  have top : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le G).trans inf_le_left
  have va : ∀ᶠ n in V, n ∈ A :=
    (show ∀ᶠ n in Filter.principal A, n ∈ A from by simp).filter_mono
      ((Ultrafilter.of_le G).trans inf_le_right)
  obtain ⟨i,k,hk,S,hS,hpair,hout⟩ := escape M a F w p hp V top bad
  refine ⟨i,k,hk,fun E hE => ?_⟩
  let z := track M a p i k
  let P := fun n => n ∈ S ∧ n ∈ A ∧ i ≤ n
  let R := fun n m => n < m ∧ z m - z n ≠ 0 ∧ z m - z n ∉ E n
  have cond (n : ℕ) : ∀ᶠ m in V, R n m := by
    let g := fun t : (seq M a.val).obj i ⟶ tailObj M a k => t + z n
    filter_upwards [(eventually_gt_atTop n).filter_mono top,
      hout _ (((hE n).insert 0).image g)] with m h hm
    have e : z m - z n ∉ insert 0 (E n) :=
      fun he => hm ⟨_,he,sub_add_cancel _ _⟩
    exact ⟨h,fun eq => e (Or.inl eq),fun he => e (Or.inr he)⟩
  have base : ∀ᶠ n in V, P n :=
    Eventually.and (show ∀ᶠ n in V, n ∈ S from hS)
      (va.and ((eventually_ge_atTop i).filter_mono top))
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P R (by
    intro s _
    exact (base.and ((eventually_all_finset s).mpr fun n _ => cond n)).exists)
  refine ⟨f,fun _ _ h => (hr _ _ h).1,fun n => (hf n).2,fun r s h => ?_⟩
  exact ⟨hpair _ (hf r).1 _ (hf s).1 (hr r s h).1.le,(hr r s h).2⟩

abbrev CellMap (i k : ℕ) := sourceCell M a i ⟶ tailObj M a k

def global (i k : ℕ) (t : CellMap M a i k) :=
  ∃ u, suspendedInclusion M a i ≫ u = cellProjection M a i ≫ t

theorem global_iff (i k : ℕ) (t : CellMap M a i k) :
    global M a i k t ↔ fromTail M a i ≫ t = 0 := by
  have he : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
    cases i with
    | zero => exact Category.comp_id _
    | succ i => rfl
  rw [← he,Category.assoc]
  exact ((((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).2.2 (tailObj M a k)).1 _)).symm

include hp in
/-- Every selected block is an actual difference of the given p's. Any
finite proposed list of cell representatives at its left endpoint fails,
even up to maps extending over the entire suspended Thom spectrum. -/
theorem sparse_cells (bad : defect M F w a.val.base ≠ 0)
    (A : Set ℕ) (hA : A.Infinite) :
    ∃ i k, k ≤ i ∧ ∀ E : ℕ → Set (CellMap M a i k), (∀ n, (E n).Finite) →
      ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ r, f r ∈ A ∧ i ≤ f r) ∧
        ∀ r s, r < s → ∃ t : CellMap M a i k,
          fromTail M a i ≫ t = track M a p i k (f s) - track M a p i k (f r) ∧
          t ∈ cellFiltration M a i k (f r) ∧ ¬ global M a i k t ∧
          ∀ v ∈ E (f r), ¬ global M a i k (t - v) := by
  obtain ⟨i,k,hk,h⟩ := sparse_blocks M a F w p hp bad A hA
  refine ⟨i,k,hk,fun E hE => ?_⟩
  obtain ⟨f,m,hf,blocks⟩ := h
    (fun n => (fun v => fromTail M a i ≫ v) '' E n) (fun n => (hE n).image _)
  refine ⟨f,m,hf,fun r s e => ?_⟩
  obtain ⟨hb,ne,avoid⟩ := blocks r s e
  obtain ⟨t,ht,_,ng⟩ := Persistent.obstruction M a hb ne
  refine ⟨t,ht,?_,ng,?_⟩
  · change fromTail M a i ≫ t ∈ piece M a i k (f r)
    rwa [ht]
  · intro v hv g
    have eq := (global_iff M a i k _).mp g
    rw [Preadditive.comp_sub,ht,sub_eq_zero] at eq
    exact avoid ⟨v,hv,eq.symm⟩


def extendsGlobally {Z : H} (i : ℕ) (v : sl M a i ⟶ Z) :=
  ∃ g, suspendedInclusion M a i ≫ g = v

theorem global_test {Z : H} (i : ℕ) (v : sl M a i ⟶ Z) :
    extendsGlobally M a i v ↔ bd (layerCone M a.val.base) ⟨i⟩ ≫ v = 0 :=
  (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).2.2 Z).1 v).symm

abbrev FamilyAt (n : ℕ) := ∀ b : Vertex B, sl M b n ⟶ M.T b.val.base

/-- A commutator may be the restriction of a map on the entire suspension. -/
def compatible (n : ℕ) (t : FamilyAt M n) :=
  ∀ (b c : Vertex B) (u : Arrow b.val c.val), ∃ g,
    suspendedInclusion M b n ≫ g =
      t b ≫ M.arrow u.mor - suspLayerMap M u.mor u.cell ⟨n⟩ ≫ t c

def boundaries (n : ℕ) (t : FamilyAt M n) : Values M (connectedFamily B) n :=
  fun b => bd (layerCone M b.val.base) ⟨n⟩ ≫ t b

theorem compatible_iff (n : ℕ) (t : FamilyAt M n) :
    compatible M n t ↔ Coherent M (connectedFamily B) (boundaries M n t) := by
  have one (b c : Vertex B) (u : Arrow b.val c.val) :
      (∃ g, suspendedInclusion M b n ≫ g =
        t b ≫ M.arrow u.mor - suspLayerMap M u.mor u.cell ⟨n⟩ ≫ t c) ↔
      boundaries M n t b ≫ M.arrow u.mor = coneMap M u n ≫ boundaries M n t c := by
    change extendsGlobally M b n (t b ≫ M.arrow u.mor - suspLayerMap M u.mor u.cell ⟨n⟩ ≫ t c) ↔ _
    rw [global_test]
    rw [Preadditive.comp_sub,sub_eq_zero,← Category.assoc,← Category.assoc,
      ← cone_bd M (a := b) (b := c) u n,Category.assoc (coneMap M u n)]
    rfl
  exact ⟨fun h b c u => (one b c u).mp (h b c u),
    fun h b c u => (one b c u).mpr (h b c u)⟩

def extendible (n : ℕ) (v : sl M a n ⟶ M.T a.val.base) :=
  ∀ j (h : n ≤ j), ∃ t : FamilyAt M j, compatible M j t ∧ suspendedStep M a h ≫ t a = v

theorem extendible_iff (n : ℕ) (v : sl M a n ⟶ M.T a.val.base) :
    extendible M a n v ↔ bd (layerCone M a.val.base) ⟨n⟩ ≫ v ∈ group M a n := by
  classical
  rw [mem]
  constructor
  · intro hv j h
    obtain ⟨t,ht,rfl⟩ := hv j h
    refine ⟨_,(compatible_iff M j t).mp ht,fun b => boundary_zero M b j (t b),?_⟩
    change (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ ≫ t a = _
    rw [← Category.assoc,slide,Category.assoc]
  · intro hv j h
    obtain ⟨z,cz,nz,ez⟩ := hv j h
    obtain ⟨u,hu,eu⟩ := lift_one M a (q := z a) h v ez.symm
    have pick (b : Vertex B) : ∃ t : sl M b j ⟶ M.T b.val.base,
        bd (layerCone M b.val.base) ⟨j⟩ ≫ t = z b ∧
        ∀ e : b = a, HEq t u := by
      by_cases e : b = a
      · subst b
        exact ⟨u,eu,fun _ => HEq.rfl⟩
      obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
        ((layerCone M b.val.base).ι.app ⟨j⟩)).2.1 (M.T b.val.base)).1 _).mp (nz b)
      exact ⟨t,ht,fun f => (e f).elim⟩
    choose t ht he using pick
    have eq : boundaries M j t = z := funext ht
    refine ⟨t,(compatible_iff M j t).mpr (eq.symm ▸ cz),?_⟩
    rw [eq_of_heq (he a rfl),hu]

def lower (i : ℕ) (r : sl M a i ⟶ M.T a.val.base) :=
  ∀ n (e : n < i), extendsGlobally M a n (suspendedStep M a e.le ≫ r)

theorem lower_test (i : ℕ) (r : sl M a i ⟶ M.T a.val.base) :
    lower M a i r ↔ Layers.step M a i ≫ bd (layerCone M a.val.base) ⟨i⟩ ≫ r = 0 := by
  constructor
  · intro h
    cases i with
    | zero => exact boundary_zero M a 0 r
    | succ i =>
      have z := (global_test M a i _).mp (h i (Nat.lt_succ_self i))
      rw [← Category.assoc,← slide,Category.assoc] at z
      exact z
  · intro h n e
    rw [global_test,← Category.assoc,← slide,Category.assoc]
    cases i with
    | zero => omega
    | succ i =>
      have f : n ≤ i := by omega
      change pull M a e.le (bd (layerCone M a.val.base) ⟨i+1⟩ ≫ r) = 0
      rw [← twice M a f (Nat.le_succ i)]
      change pull M a f (Layers.step M a (i+1) ≫ _ ≫ r) = 0
      rw [h,map_zero]

/-- The test uses only extension of maps on suspended skeleta. The
naturality conditions at different depths may use different families. -/
theorem cell_test {k : ℕ} (e : i ≤ j) (t : CellMap M a i k) :
    t ∈ cellFiltration M a i k j ↔
    extendsGlobally M a i (cellProjection M a i ≫ t ≫ Layers.step M a k) ∧
    ∃ r : sl M a j ⟶ M.T a.val.base, extendible M a j r ∧
      lower M a i (suspendedStep M a e ≫ r) ∧
      extendsGlobally M a i (suspendedStep M a e ≫ r ≫ quotient M a k -
        cellProjection M a i ≫ t) := by
  have ec : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
    cases i with
    | zero => exact Category.comp_id _
    | succ i => rfl
  change fromTail M a i ≫ t ∈ piece M a i k j ↔ _
  rw [piece,column,row,future_eq M a e,global_test,← Category.assoc,ec,← Category.assoc]
  have equiv (r : sl M a j ⟶ M.T a.val.base) :
      extendsGlobally M a i (suspendedStep M a e ≫ r ≫ quotient M a k -
        cellProjection M a i ≫ t) ↔
      pull M a e (bd (layerCone M a.val.base) ⟨j⟩ ≫ r) ≫ quotient M a k = fromTail M a i ≫ t := by
    rw [global_test,Preadditive.comp_sub,sub_eq_zero,← Category.assoc,← slide,
      ← Category.assoc (bd _ _) (cellProjection _ _ _),ec]
    simp only [pull,pre,LinearMap.coe_mk,AddHom.coe_mk,Category.assoc]
  constructor
  · rintro ⟨⟨_,⟨⟨q,hq,rfl⟩,hr⟩,he⟩,hk⟩
    obtain ⟨z,_,nz,ez⟩ := (mem M a).mp hq j le_rfl
    have hn : inc (layerCone M a.val.base) ⟨j⟩ ≫ q = 0 := by
      rw [← ez]
      exact restrict_null M (connectedFamily B) le_rfl nz a
    obtain ⟨r,hb⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨j⟩)).2.1 (M.T a.val.base)).1 _).mp hn
    change bd (layerCone M a.val.base) ⟨j⟩ ≫ r = q at hb
    refine ⟨LinearMap.mem_ker.mp hk,r,?_,?_,?_⟩
    · rwa [extendible_iff,hb]
    · rw [lower_test,← Category.assoc (bd _ _),← slide,Category.assoc _ (bd _ _),hb]
      exact LinearMap.mem_ker.mp hr
    · rw [equiv,hb]
      exact he
  · rintro ⟨hk,r,d,hr,he⟩
    rw [lower_test,← Category.assoc (bd _ _),← slide,Category.assoc _ (bd _ _)] at hr
    exact ⟨⟨_,⟨⟨_,(extendible_iff M a j r).mp d,rfl⟩,LinearMap.mem_ker.mpr hr⟩,
      (equiv r).mp he⟩,LinearMap.mem_ker.mpr hk⟩

abbrev Coefficients := ∀ n, sl M a n ⟶ M.T a.val.base

def representsBlocks (y : Coefficients M a) :=
  ∀ n, bd (layerCone M a.val.base) ⟨n⟩ ≫ y n =
    p n - pull M a (Nat.le_succ n) (p (n+1))

include hp in
theorem coefficients :
    ∃ y : Coefficients M a, representsBlocks M a p y ∧ ∀ n, extendible M a n (y n) := by
  have d (n) := (mem M a).mpr
    (realized_diff F M w (Nat.le_succ n) (hp n) (hp (n+1)))
  have pick (n) : ∃ v : sl M a n ⟶ M.T a.val.base,
      bd (layerCone M a.val.base) ⟨n⟩ ≫ v =
        p n - pull M a (Nat.le_succ n) (p (n+1)) := by
    apply (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨n⟩)).2.1 (M.T a.val.base)).1 _).mp
    obtain ⟨z,_,nz,ez⟩ := (mem M a).mp (d n) n le_rfl
    change restrict M (connectedFamily B) _ z a =
      p n - pull M a (Nat.le_succ n) (p (n+1)) at ez
    rw [← ez]
    exact restrict_null M (connectedFamily B) le_rfl nz a
  choose y hy using pick
  refine ⟨y,hy,fun n => ?_⟩
  rw [extendible_iff,hy]
  exact d n

def remainder (y z : Coefficients M a) (n : ℕ) :=
  y n - (z n - suspendedStep M a (Nat.le_succ n) ≫ z (n+1))

def adjust (z : Coefficients M a) (n : ℕ) : Entry M a n :=
  p n - (show Entry M a n from bd (layerCone M a.val.base) ⟨n⟩ ≫ z n)

theorem remainder_test (y z : Coefficients M a) (hy : representsBlocks M a p y)
    {n : ℕ} (h : i ≤ n) :
    extendsGlobally M a i (suspendedStep M a h ≫ remainder M a y z n) ↔
      center M a (adjust M a p z) i n = center M a (adjust M a p z) i (n+1) := by
  rw [global_test,← Category.assoc,← slide,Category.assoc,
    center_eq M a _ h,center_eq M a _ (h.trans (Nat.le_succ n)),
    ← twice M a h (Nat.le_succ n)]
  conv_rhs => rw [← sub_eq_zero,← map_sub]
  change pull M a h (bd (layerCone M a.val.base) ⟨n⟩ ≫ remainder M a y z n) = 0 ↔ _
  unfold remainder adjust
  rw [Preadditive.comp_sub,Preadditive.comp_sub,hy,← Category.assoc (bd _ _) (suspendedStep _ _ _),
    ← slide,Category.assoc _ (bd _ _),map_sub (pull M a (Nat.le_succ n))]
  change pull M a h ((p n - pull M a (Nat.le_succ n) (p (n+1))) - ((show Entry M a n from bd (layerCone M a.val.base) ⟨n⟩ ≫ z n) - pull M a (Nat.le_succ n) (bd (layerCone M a.val.base) ⟨n+1⟩ ≫ z (n+1)))) = 0 ↔ _
  have eq (b c d e : Entry M a n) : b - c - (d - e) = b - d - (c - e) := by abel
  rw [eq]

theorem fixed_limits (q : ∀ n, Entry M a n)
    (eq : ∀ i, ∃ N, ∀ n ≥ N, center M a q i n = center M a q i (n+1)) :
    ∀ i, ∃ N, ∀ n ≥ N, center M a q i n = 0 := by
  choose N h using eq
  let z := fun i => center M a q i (N i)
  have ev (i n) (hn : N i ≤ n) : center M a q i n = z i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (h i n hn).symm.trans ih
  have zero := compatible_zero M a z (by
    intro i
    let n := max (i+1) (max (N i) (N (i+1)))
    have hi : i+1 ≤ n := le_max_left _ _
    rw [← ev (i+1) n (by omega),← ev i n (by omega),center_eq M a q hi,
      center_eq M a q (Nat.le_of_succ_le hi)]
    exact twice M a (Nat.le_succ i) hi _)
  exact fun i => ⟨N i,fun n hn => (ev i n hn).trans (zero i)⟩

include hp in
/-- The correction only has to work eventually on each fixed skeleton,
and arbitrary global errors on that skeleton are harmless. -/
theorem approximation_iff (y : Coefficients M a) (hy : representsBlocks M a p y) :
    defect M F w a.val.base = 0 ↔
    ∃ z : Coefficients M a, ∀ i, ∃ N, ∀ n ≥ N, ∀ h : i ≤ n,
      extendsGlobally M a i (suspendedStep M a h ≫ remainder M a y z n) := by
  constructor
  · intro hz
    have pick (n) : ∃ v : sl M a n ⟶ M.T a.val.base,
        bd (layerCone M a.val.base) ⟨n⟩ ≫ v = p n := by
      apply (((Triangles.exactness (inferInstance : Preadditive H)
        ((layerCone M a.val.base).ι.app ⟨n⟩)).2.1 (M.T a.val.base)).1 _).mp
      obtain ⟨z,_,lz,ez⟩ := hp n n le_rfl
      rw [← ez]
      exact (restrict_lifts M F w (connectedFamily B) le_rfl lz a).trans hz
    choose z h using pick
    refine ⟨z,fun i => ⟨i,fun n _ e => ?_⟩⟩
    rw [remainder_test M a p y z hy e,center,center,adjust,adjust,h,h,sub_self,sub_self,map_zero,map_zero]
  · rintro ⟨z,hz⟩
    have h := fixed_limits M a (adjust M a p z) (by
      intro i
      obtain ⟨N,hN⟩ := hz i
      refine ⟨max i N,fun n hn => ?_⟩
      have e : i ≤ n := by omega
      exact (remainder_test M a p y z hy e).mp (hN n (by omega) e)) 0
    obtain ⟨n,hn⟩ := h
    have e := hn n le_rfl
    rw [center_eq M a _ (Nat.zero_le n),adjust,map_sub,sub_eq_zero] at e
    rw [← center_lift M a F w p hp 0 n,center_eq M a _ (Nat.zero_le n),e]
    change inc _ _ ≫ (seq M a.val).map (homOfLE (Nat.zero_le n)) ≫ _ = 0
    rw [← Category.assoc,seq_inc]
    exact boundary_zero M a n (z n)


section Delay
variable (f : ℕ → ℕ) (q : ∀ j, Entry M a (f j))

/-- Pull back a delayed term only up to its assigned stage. -/
def pending (j n : ℕ) : Entry M a n :=
  if h : n ≤ f j then pull M a h (q j) else 0

def delayed (n : ℕ) : Entry M a n :=
  ∑ j ∈ Finset.range (n+1), if f j = n then pending M a f q j n else 0

def corrected (n : ℕ) : Entry M a n :=
  p n + ∑ j ∈ Finset.range n, pending M a f q j n

theorem pending_step (j n : ℕ) :
    pending M a f q j n - pull M a (Nat.le_succ n) (pending M a f q j (n+1)) =
      if f j = n then pending M a f q j n else 0 := by
  rcases lt_trichotomy (f j) n with h|h|h
  · simp [pending,show ¬ n ≤ f j by omega,show ¬ n+1 ≤ f j by omega]
  · simp [pending,h]
  · simp only [pending,dite_eq_left h.le,dite_eq_left (show n+1 ≤ f j from h),twice,
      ite_eq_right h.ne',sub_self]

variable (hf : ∀ j, j ≤ f j)
  (hq : ∀ j, pull M a (hf j) (q j) = p j - pull M a (Nat.le_succ j) (p (j+1)))

include hq in
theorem corrected_step (n : ℕ) :
    corrected M a p f q n - pull M a (Nat.le_succ n) (corrected M a p f q (n+1)) =
      delayed M a f q n := by
  unfold delayed corrected
  simp_rw [← pending_step]
  rw [Finset.sum_sub_distrib,map_add,map_sum,Finset.sum_range_succ (f := fun j => pending M a f q j n)]
  have he : pending M a f q n n = p n - pull M a (Nat.le_succ n) (p (n+1)) := by
    rw [pending,dite_eq_left (hf n),hq]
  rw [he]
  abel

include hp in
theorem delay_exists (h : ∀ j, j ≤ f j) :
    ∃ v : ∀ j, Values M (connectedFamily B) (f j),
      (∀ j, Coherent M (connectedFamily B) (v j) ∧ Null M (connectedFamily B) (v j)) ∧
      ∀ j, pull M a (h j) (v j a) = p j - pull M a (Nat.le_succ j) (p (j+1)) := by
  choose v c z e using fun j =>
    realized_diff F M w (Nat.le_succ j) (hp j) (hp (j+1)) (f j) (h j)
  exact ⟨v,fun j => ⟨c j,z j⟩,e⟩

include hp hq in
theorem delay_value (b : ∀ n, Entry M a n)
    (hb : ∀ n, b n - pull M a (Nat.le_succ n) (b (n+1)) = delayed M a f q n) :
    inc (layerCone M a.val.base) ⟨0⟩ ≫ b 0 = defect M F w a.val.base := by
  have eq := sum_unique M a b (corrected M a p f q)
    (fun n => (hb n).trans (corrected_step M a p f q hf hq n).symm)
  rw [eq,corrected,Finset.range_zero,Finset.sum_empty,add_zero]
  obtain ⟨z,_,hz,ez⟩ := hp 0 0 le_rfl
  have ze : z a = p 0 := by simpa [restrict] using ez
  rw [← ze]
  exact hz a

end Delay

section Array

variable (e : ℕ → ∀ n, Entry M a n)
  (he : ∀ j n (h : j ≤ n), pull M a h (e j n) =
    p j - pull M a (Nat.le_succ j) (p (j+1)))

def partialCorrection (n : ℕ) : Entry M a n :=
  p n + ∑ j ∈ Finset.range n, e j n

def prefixAt (i n : ℕ) (h : i ≤ n) : Entry M a i :=
  ∑ j ∈ Finset.range i, pull M a h (e j n)

include he in
theorem partial_pull {n : ℕ} (h : i ≤ n) :
    pull M a h (partialCorrection M a p e n) = p i + prefixAt M a e i n h := by
  induction h using Nat.decreasingInduction with
  | self =>
    have idp (v : Entry M a n) : pull M a (le_refl n) v = v := by
      change (seq M a.val).map (𝟙 n) ≫ v = v
      rw [(seq M a.val).map_id,Category.id_comp]
    simp only [idp,partialCorrection,prefixAt]
  | of_succ i h ih =>
    rw [← twice M a (Nat.le_succ i) h,ih,map_add,prefixAt,prefixAt,map_sum]
    simp_rw [twice]
    rw [Finset.sum_range_succ,he]
    abel

include hp he in
theorem prefix_obstruction (bad : defect M F w a.val.base ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ ∀ N, ∃ n ≥ N, ∃ h : i ≤ n,
      prefixAt M a e i n h ≠ prefixAt M a e i (n+1) (h.trans (Nat.le_succ n)) := by
  by_contra! no
  have h := fixed_limits M a (partialCorrection M a p e) (by
    intro i
    by_cases hi : 0 < i
    · obtain ⟨N,hN⟩ := no i hi
      refine ⟨max i N,fun n hn => ?_⟩
      have hin : i ≤ n := by omega
      rw [center_eq M a _ hin,center_eq M a _ (hin.trans (Nat.le_succ n)),
        partial_pull M a p e he,partial_pull M a p e he,hN n (by omega) hin]
    · have : i = 0 := by omega
      subst i
      refine ⟨0,fun n _ => ?_⟩
      rw [center_eq M a _ (Nat.zero_le n),center_eq M a _ (Nat.zero_le (n+1)),
        partial_pull M a p e he,partial_pull M a p e he]
      simp [prefixAt]) 0
  obtain ⟨n,hn⟩ := h
  have hz := hn n le_rfl
  rw [center_eq M a _ (Nat.zero_le n),partial_pull M a p e he] at hz
  simp only [prefixAt,Finset.range_zero,Finset.sum_empty,add_zero] at hz
  apply bad
  rw [← center_lift M a F w p hp 0 0,center_eq M a p (le_refl 0),hz,map_zero,comp_zero]


include hp in
/-- A uniform finite obstruction, even if all the extensions can be picked
afresh after the finite sets and the depth are specified. -/
theorem finite_prefix_obstruction (bad : defect M F w a.val.base ≠ 0)
    (E : ∀ i, Set (Entry M a i)) (hE : ∀ i, (E i).Finite) :
    ∃ N, ∀ n (hn : N ≤ n) (v : ℕ → ∀ k, Entry M a k),
      (∀ j k (h : j ≤ k), pull M a h (v j k) =
        p j - pull M a (Nat.le_succ j) (p (j+1))) →
      ∃ i, ∃ hi : i ≤ N, prefixAt M a v i n (hi.trans hn) ∉ E i := by
  by_contra! no
  choose n hn v hv ev using no
  let b : ∀ N, Entry M a N := fun N =>
    pull M a (hn N) (partialCorrection M a p (v N) (n N))
  have obs (i N : ℕ) (h : i ≤ N) :
      center M a b i N = p i + prefixAt M a (v N) i (n N) (h.trans (hn N)) := by
    rw [center_eq M a b h]
    unfold b
    rw [twice,partial_pull M a p (v N) (hv N)]
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have top : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have finite (i : ℕ) : ∃ t, ∀ᶠ N in V, center M a b i N = t := by
    have ex : ∀ᶠ N in V, ∃ u ∈ E i, center M a b i N = p i + u := by
      filter_upwards [(eventually_ge_atTop i).filter_mono top] with N h
      exact ⟨_,ev N i h,obs i N h⟩
    obtain ⟨u,_,hu⟩ := (Ultrafilter.eventually_exists_mem_iff (hE i)).mp ex
    exact ⟨_,hu⟩
  choose z hz using finite
  have zero := compatible_zero M a z (by
    intro i
    obtain ⟨N,h₁,h₂,h₃⟩ := ((center_step M a b V top i).and ((hz i).and (hz (i+1)))).exists
    rw [← h₃,← h₂]
    exact h₁)
  obtain ⟨N,hN⟩ := (hz 0).exists
  rw [obs 0 N (Nat.zero_le N),zero] at hN
  simp only [prefixAt,Finset.range_zero,Finset.sum_empty,add_zero] at hN
  apply bad
  rw [← center_lift M a F w p hp 0 0,center_eq M a p (le_refl 0),hN,map_zero,comp_zero]

include hp in
theorem array_exists :
    ∃ v : ℕ → Tuples M, (∀ j, Homogeneous M (v j)) ∧
      ∀ j n (h : j ≤ n), pull M a h (v j n a) =
        p j - pull M a (Nat.le_succ j) (p (j+1)) := by
  have pick (j n : ℕ) : ∃ u : Values M (connectedFamily B) n,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ h : j ≤ n, pull M a h (u a) = p j - pull M a (Nat.le_succ j) (p (j+1)) := by
    by_cases h : j ≤ n
    · obtain ⟨u,c,z,r⟩ := realized_diff F M w (Nat.le_succ j) (hp j) (hp (j+1)) n h
      exact ⟨u,c,z,fun _ => r⟩
    · exact ⟨0,fun _ _ _ => by simp,fun _ => by simp,fun l => (h l).elim⟩
  choose v c z r using pick
  exact ⟨v,fun j => ⟨c j,z j⟩,r⟩

end Array

section TelescopeLift

abbrev stage (n : ℕ) := M.T ((layers a.val.base).stage ⟨n⟩)
abbrev inclStage (n : ℕ) : stage M a n ⟶ M.T a.val.base :=
  M.arrow ((layers a.val.base).incl ⟨n⟩)
abbrev intoRelative (n : ℕ) : M.T a.val.base ⟶ (seq M a.val).obj n :=
  inc (layerCone M a.val.base) ⟨n⟩

include hp in
theorem stage_coefficients :
    ∃ u : ∀ n, (seq M a.val).obj n ⟶ stage M a n, ∀ n,
      u n ≫ inclStage M a n = p n - pull M a (Nat.le_succ n) (p (n+1)) := by
  choose u h using fun n => projected_layer M w (le_refl n)
    (realized_diff F M w (Nat.le_succ n) (hp n) (hp (n+1)) n (le_refl n))
  exact ⟨u,h⟩

variable {Y : H} (b : ∀ n, stage M a n ⟶ Y)
  (u : ∀ n, (seq M a.val).obj n ⟶ stage M a n)
  (hcoeff : ∀ n, u n ≫ inclStage M a n = p n - pull M a (Nat.le_succ n) (p (n+1)))

def series (i : ℕ) : (seq M a.val).obj i ⟶ Y :=
  (sum_exists M a (fun j => u j ≫ b j)).choose i

theorem series_step (i : ℕ) :
    series M a b u i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫
      series M a b u (i+1) = u i ≫ b i :=
  (sum_exists M a (fun j => u j ≫ b j)).choose_spec i

include hcoeff in
theorem series_lift (π : Y ⟶ M.T a.val.base) (hπ : ∀ i, b i ≫ π = inclStage M a i) :
    ∀ i, series M a b u i ≫ π = p i := by
  apply sum_unique M a
  intro i
  have e := congrArg (· ≫ π) (series_step M a b u i)
  rw [Preadditive.sub_comp,Category.assoc,Category.assoc,hπ,hcoeff] at e
  exact e

def tailLift (i : ℕ) := intoRelative M a i ≫ series M a b u i

include hp hcoeff in
theorem tail_lift (π : Y ⟶ M.T a.val.base) (hπ : ∀ i, b i ≫ π = inclStage M a i)
    (i : ℕ) : tailLift M a b u i ≫ π = defect M F w a.val.base := by
  rw [tailLift,Category.assoc,series_lift M a p b u hcoeff π hπ]
  obtain ⟨z,_,hz,ez⟩ := hp i i le_rfl
  have ze : z a = p i := by simpa [restrict] using ez
  rw [← ze]
  exact hz a

theorem tail_difference (i : ℕ) :
    tailLift M a b u i - tailLift M a b u (i+1) = intoRelative M a i ≫ u i ≫ b i := by
  rw [← series_step,Preadditive.comp_sub,← Category.assoc (intoRelative M a i)]
  have eq : intoRelative M a i ≫ (seq M a.val).map (homOfLE (Nat.le_succ i)) =
      intoRelative M a (i+1) := seq_inc M a.val _
  rw [eq]
  rfl

theorem head_sum (n : ℕ) :
    tailLift M a b u 0 - tailLift M a b u n =
      ∑ i ∈ Finset.range n, intoRelative M a i ≫ u i ≫ b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,← tail_difference]
    abel

theorem tail_support (n : ℕ) {Z : H} (g : Y ⟶ Z)
    (hg : ∀ j ≥ n, u j ≫ b j ≫ g = 0) :
    tailLift M a b u n ≫ g = 0 := by
  let v : ∀ i, (seq M a.val).obj i ⟶ Z := fun i =>
    (seq M a.val).map (homOfLE (le_max_left i n)) ≫ series M a b u (max i n) ≫ g
  have ve (i) (hi : n ≤ i) : v i = series M a b u i ≫ g := by
    have aux (k) (hk : i ≤ k) (e : k = i) :
        (seq M a.val).map (homOfLE hk) ≫ series M a b u k ≫ g = series M a b u i ≫ g := by
      subst k
      simp
    exact aux _ _ (max_eq_left hi)
  have vc (i : ℕ) : (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ v (i+1) = v i := by
    by_cases e : n ≤ i
    · have eq := congrArg (· ≫ g) (series_step M a b u i)
      rw [Preadditive.sub_comp,Category.assoc,Category.assoc,hg i e,sub_eq_zero] at eq
      rw [ve _ (by omega),ve _ e]
      exact eq.symm
    · unfold v
      rw [← Category.assoc,← CategoryTheory.Functor.map_comp]
      have aux (k) (hk : i ≤ k) (e : k = max i n) :
          (seq M a.val).map (homOfLE hk) ≫ series M a b u k ≫ g =
          (seq M a.val).map (homOfLE (le_max_left i n)) ≫ series M a b u (max i n) ≫ g := by
        subst k
        rfl
      exact aux (max (i+1) n) (by omega) (by omega)
  have hn := (ve n le_rfl).symm.trans (compatible_zero M a v vc n)
  rw [tailLift,Category.assoc,hn,comp_zero]

theorem tail_source (n : ℕ) :
    inclStage M a n ≫ tailLift M a b u n = 0 :=
  (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨n⟩)).1 Y).1 _).mpr ⟨_,rfl⟩

variable {X : H} (d : X ⟶ Y) (π : Y ⟶ M.T a.val.base)
  (hπ : ∀ i, b i ≫ π = inclStage M a i)
  (hex : ∀ v : M.T a.val.base ⟶ Y, v ≫ π = 0 ↔ ∃ l, l ≫ d = v)

include hp hcoeff hπ hex in
theorem lift_iff (n : ℕ) :
    defect M F w a.val.base = 0 ↔
      ∃ l, l ≫ d = tailLift M a b u n := by
  rw [← hex,tail_lift M a F w p hp b u hcoeff π hπ]

include hp hcoeff hπ hex in
theorem approximate_lift (n : ℕ) :
    ∃ l : M.T a.val.base ⟶ X,
      l ≫ d = ∑ i ∈ Finset.range n, intoRelative M a i ≫ u i ≫ b i ∧
      inclStage M a n ≫ l ≫ d = inclStage M a n ≫ tailLift M a b u 0 ∧
      ∀ (Z : H) (g : Y ⟶ Z), (∀ j ≥ n, u j ≫ b j ≫ g = 0) →
        (l ≫ d) ≫ g = tailLift M a b u 0 ≫ g := by
  obtain ⟨l,hl⟩ := (hex (tailLift M a b u 0 - tailLift M a b u n)).mp (by
    rw [Preadditive.sub_comp,tail_lift M a F w p hp b u hcoeff π hπ,
      tail_lift M a F w p hp b u hcoeff π hπ,sub_self])
  refine ⟨l,hl.trans (head_sum M a b u n),?_,fun Z g hg => ?_⟩
  · rw [hl,Preadditive.comp_sub,tail_source,sub_zero]
  · rw [hl,Preadditive.sub_comp,tail_support M a b u n g hg,sub_zero]

end TelescopeLift

include hp in
/-- The telescope differential hits each finite sum, with the same
approximant working on the source skeleton and on all indicated target
tests. Hitting the full sum is equivalent to the unit comparison. -/
theorem telescope_obstruction :
    ∃ (X Y : H) (d : X ⟶ Y)
      (c : ∀ i : Filtration.Index, stage M a i.down ⟶ X)
      (b : ∀ i : Filtration.Index, stage M a i.down ⟶ Y)
      (π : Y ⟶ M.T a.val.base)
      (u : ∀ n, (seq M a.val).obj n ⟶ stage M a n),
      Nonempty (IsColimit (Cofan.mk _ c)) ∧
      Nonempty (IsColimit (Cofan.mk _ b)) ∧
      (∀ i, c i ≫ d = b i -
        (show stage M a i.down ⟶ Y from ((layers a.val.base).diagram M ⋙ L).map (TelescopeSpec.step i) ≫
          b (TelescopeSpec.next i))) ∧
      (∀ i, b i ≫ π = inclStage M a i.down) ∧
      (∀ n, u n ≫ inclStage M a n = p n - pull M a (Nat.le_succ n) (p (n+1))) ∧
      let β := fun n : ℕ => b ⟨n⟩
      let z := tailLift M a β u 0
      (∀ n, series M a β u n ≫ π = p n) ∧
      (defect M F w a.val.base = 0 ↔ ∃ l, l ≫ d = z) ∧
      ∀ n, ∃ l : M.T a.val.base ⟶ X,
        l ≫ d = ∑ i ∈ Finset.range n, intoRelative M a i ≫ u i ≫ β i ∧
        inclStage M a n ≫ l ≫ d = inclStage M a n ≫ z ∧
        ∀ (Z : H) (g : Y ⟶ Z), (∀ j ≥ n, u j ≫ β j ≫ g = 0) →
          (l ≫ d) ≫ g = z ≫ g := by
  obtain ⟨A,D,f,c,b,t,hc,hb,hd,ht⟩ := (layers a.val.base).telescope M
  obtain ⟨u,hcoeff⟩ := stage_coefficients M a F w p hp
  let π := L.map (convenientCofiberInclusion f) ≫ t.hom
  have hex (v : M.T a.val.base ⟶ L.obj D) :
      v ≫ π = 0 ↔ ∃ l, l ≫ L.map f = v := by
    unfold π
    rw [← Category.assoc]
    refine Iff.trans ?_ (((Triangles.exactness (inferInstance : Preadditive H) f).1 (M.T a.val.base)).2 v)
    exact ⟨fun h => (cancel_mono t.hom).mp (h.trans zero_comp.symm),
      fun h => (congrArg (· ≫ t.hom) h).trans zero_comp⟩
  let β := fun n : ℕ => b ⟨n⟩
  have hπ (i) : β i ≫ π = inclStage M a i := ht ⟨i⟩
  exact ⟨L.obj A,L.obj D,L.map f,c,b,π,u,hc,hb,hd,ht,hcoeff,
    series_lift M a p β u hcoeff π hπ,
    lift_iff M a F w p hp β u hcoeff (L.map f) π hπ hex 0,
    approximate_lift M a F w p hp β u hcoeff (L.map f) π hπ hex⟩


section Normalization

variable {X Y Z : H} (d : X ⟶ Y) (π : Y ⟶ M.T a.val.base)
    (δ : M.T a.val.base ⟶ Z)
    (hd : ∀ (A : H) (v : A ⟶ Y), v ≫ π = 0 ↔ ∃ l, l ≫ d = v)
    (hδ : ∀ (A : H) (v : A ⟶ M.T a.val.base), v ≫ δ = 0 ↔ ∃ l, l ≫ π = v)

/- Normalizing a coefficient without changing its image amounts to
lifting its suspended representative modulo global restrictions. -/
include hd hδ in
theorem normalize_iff (n : ℕ) (v : (seq M a.val).obj n ⟶ Y)
    (y : sl M a n ⟶ M.T a.val.base)
    (hy : bd (layerCone M a.val.base) ⟨n⟩ ≫ y = v ≫ π) :
    (∃ l : (seq M a.val).obj n ⟶ X, intoRelative M a n ≫ (v - l ≫ d) = 0) ↔
      ∃ g, suspendedInclusion M a n ≫ g ≫ δ = y ≫ δ := by
  let c := layerCone M a.val.base
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (c.ι.app ⟨n⟩)).2.1 Y).1 _).mp hl
    change bd c ⟨n⟩ ≫ t = v - l ≫ d at ht
    have e : extendsGlobally M a n (y - (show sl M a n ⟶ M.T a.val.base from t ≫ π)) := by
      rw [global_test,Preadditive.comp_sub,hy,← Category.assoc,ht,
        Preadditive.sub_comp,(hd _ _).mpr ⟨l,rfl⟩,sub_zero,sub_self]
    obtain ⟨g,hg⟩ := e
    exact ⟨g,by rw [← Category.assoc,hg,Preadditive.sub_comp,
      (hδ _ _).mpr ⟨t,rfl⟩,sub_zero]⟩
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht⟩ := (hδ _ (y - suspendedInclusion M a n ≫ g)).mp (by
      rw [Preadditive.sub_comp,Category.assoc,hg,sub_self])
    have e : bd c ⟨n⟩ ≫ suspendedInclusion M a n ≫ g = 0 :=
      (global_test M a n _).mp ⟨g,rfl⟩
    obtain ⟨l,hl⟩ := (hd _ (v - (show (seq M a.val).obj n ⟶ Y from bd c ⟨n⟩ ≫ t))).mp (by
      rw [Preadditive.sub_comp,Category.assoc,ht,Preadditive.comp_sub,e,sub_zero,hy,sub_self])
    refine ⟨l,?_⟩
    rw [hl,sub_sub_cancel]
    exact (((Triangles.exactness (inferInstance : Preadditive H)
      (c.ι.app ⟨n⟩)).2.1 Y).1 _).mpr ⟨t,rfl⟩

/- There is always an extension of the composite, even with the
prescribed factorization on any one larger skeleton. -/
include w in
theorem extend_composite (kill : ∀ n, inclStage M a n ≫ δ = 0)
    (y : sl M a i ⟶ M.T a.val.base) (hy : extendible M a i y)
    (h : i ≤ j) :
    ∃ (g : _ ⟶ Z) (t : FamilyAt M j), compatible M j t ∧
      suspendedStep M a h ≫ t a = y ∧
      suspendedInclusion M a j ≫ g = t a ≫ δ ∧
      suspendedInclusion M a i ≫ g = y ≫ δ := by
  obtain ⟨t,ht,r⟩ := hy j h
  have ph : boundaries M j t a ∈ projected M (connectedFamily B) a (le_refl j) := by
    refine ⟨_,(compatible_iff M j t).mp ht,fun b => boundary_zero M b j (t b),?_⟩
    simp [restrict]
  obtain ⟨v,hv⟩ := projected_layer M w _ ph
  have z : extendsGlobally M a j (t a ≫ δ) := by
    rw [global_test,← Category.assoc]
    change boundaries M j t a ≫ δ = 0
    rw [← hv,Category.assoc,kill,comp_zero]
  obtain ⟨g,hg⟩ := z
  have eq : suspendedStep M a h ≫ suspendedInclusion M a j = suspendedInclusion M a i :=
    ((JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor ⋙ L).mapCocone
      (layerCone M a.val.base)).w _
  exact ⟨g,t,ht,r,hg,by rw [← eq,Category.assoc,hg,← Category.assoc,r]⟩

include hp in
theorem normalized_primitive
    (v : ∀ i, (seq M a.val).obj i ⟶ Y)
    (hv : ∀ i, v i ≫ π = p i - pull M a (Nat.le_succ i) (p (i+1)))
    (hz : ∀ i, intoRelative M a i ≫ v i = 0) :
    ∃ (z : M.T a.val.base ⟶ Y) (s : ∀ i, (seq M a.val).obj i ⟶ Y),
      z ≫ π = defect M F w a.val.base ∧ (∀ i, s i ≫ π = p i) ∧
      (∀ i, intoRelative M a i ≫ s i = z) ∧
      (∀ i, inclStage M a i ≫ z = 0) ∧
      (∀ i, s i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ s (i+1) = v i) := by
  obtain ⟨s,hs⟩ := sum_exists M a v
  have eq : ∀ i, s i ≫ π = p i := by
    apply sum_unique M a
    intro i
    have e := congrArg (· ≫ π) (hs i)
    rw [Preadditive.sub_comp,Category.assoc,hv] at e
    exact e
  have same (i : ℕ) : intoRelative M a i ≫ s i = intoRelative M a 0 ≫ s 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := hz i
      rw [← hs,Preadditive.comp_sub,← Category.assoc,sub_eq_zero] at e
      have step : intoRelative M a i ≫ (seq M a.val).map (homOfLE (Nat.le_succ i)) =
          intoRelative M a (i+1) := seq_inc M a.val _
      rw [step] at e
      exact e.symm.trans ih
  refine ⟨_,s,?_,eq,same,fun i => ?_,hs⟩
  · rw [Category.assoc,eq]
    obtain ⟨z,_,hz',ez⟩ := hp 0 0 le_rfl
    have ze : z a = p 0 := by simpa [restrict] using ez
    rw [← ze]
    exact hz' a
  · rw [← same i]
    exact (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 Y).1 _).mpr ⟨s i,rfl⟩

include hp hd hδ in
theorem normalize_all (b : ∀ i, stage M a i ⟶ Y)
    (hb : ∀ i, b i ≫ π = inclStage M a i)
    (y : Coefficients M a) (hy : representsBlocks M a p y)
    (hg : ∀ i, ∃ g, suspendedInclusion M a i ≫ g ≫ δ = y i ≫ δ) :
    ∃ z : M.T a.val.base ⟶ Y, z ≫ π = defect M F w a.val.base ∧
      ∀ i, inclStage M a i ≫ z = 0 := by
  obtain ⟨u,hu⟩ := stage_coefficients M a F w p hp
  choose l hl using fun i => (normalize_iff M a d π δ hd hδ i (u i ≫ b i) (y i)
    (by rw [Category.assoc,hb,hu,hy])).mpr (hg i)
  obtain ⟨z,_,hz,_,_,he,_⟩ := normalized_primitive M a F w p hp π
    (fun i => u i ≫ b i - l i ≫ d) (fun i => by
      rw [Preadditive.sub_comp,(hd _ _).mpr ⟨l i,rfl⟩,sub_zero,Category.assoc,hb,hu]) hl
  exact ⟨z,hz,he⟩

end Normalization

/- A nonzero comparison either comes from a map between the two
telescope terms, or a fixed suspended skeleton supports a nonzero
phantom with factorizations extending to every finite depth separately. -/
include hp in
theorem normalization_obstruction (bad : defect M F w a.val.base ≠ 0) :
    ∃ (Y Z : H) (b : ∀ i : Filtration.Index, stage M a i.down ⟶ Y)
      (π : Y ⟶ M.T a.val.base) (δ : M.T a.val.base ⟶ Z),
      Nonempty (IsColimit (Cofan.mk _ b)) ∧
      (∀ i, b i ≫ π = inclStage M a i.down) ∧
      (∀ A : H, ∀ v : A ⟶ M.T a.val.base, v ≫ δ = 0 ↔ ∃ l, l ≫ π = v) ∧
      (∀ A : H, CompactSpec.Compact A → ∀ v : A ⟶ M.T a.val.base, v ≫ δ = 0) ∧
      ((∃ r : Z ⟶ Y, δ ≫ r ≫ π = defect M F w a.val.base) ∨
        ∃ (i : ℕ) (y : sl M a i ⟶ M.T a.val.base),
          bd (layerCone M a.val.base) ⟨i⟩ ≫ y =
            p i - pull M a (Nat.le_succ i) (p (i+1)) ∧
          y ≫ δ ≠ 0 ∧
          (¬ ∃ g, suspendedInclusion M a i ≫ g ≫ δ = y ≫ δ) ∧
          ∀ j (h : i ≤ j), ∃ (g : _ ⟶ Z) (t : FamilyAt M j), compatible M j t ∧
            suspendedStep M a h ≫ t a = y ∧
            suspendedInclusion M a j ≫ g = t a ≫ δ ∧
            suspendedInclusion M a i ≫ g = y ≫ δ) := by
  obtain ⟨A,D,f,_,b,t,_,⟨hb⟩,_,ht⟩ := (layers a.val.base).telescope M
  let k := L.map (convenientCofiberInclusion f)
  let e := L.map (convenientBoundary f)
  let π := k ≫ t.hom
  let δ := t.inv ≫ e
  have ht' (i : Filtration.Index) : b i ≫ π = inclStage M a i.down := ht i
  have hd (S : H) (v : S ⟶ L.obj D) : v ≫ π = 0 ↔ ∃ l, l ≫ L.map f = v := by
    unfold π
    rw [← Category.assoc]
    refine Iff.trans ?_ (((Triangles.exactness (inferInstance : Preadditive H) f).1 S).2 v)
    exact ⟨fun h => (cancel_mono t.hom).mp (h.trans zero_comp.symm),
      fun h => (congrArg (· ≫ t.hom) h).trans zero_comp⟩
  have he (S : H) (v : S ⟶ M.T a.val.base) : v ≫ δ = 0 ↔ ∃ l, l ≫ π = v := by
    have h : (v ≫ t.inv) ≫ e = 0 ↔ ∃ l, l ≫ k = v ≫ t.inv :=
      ((Triangles.exactness (inferInstance : Preadditive H) f).2.1 S).2 _
    unfold δ; rw [← Category.assoc,h]
    constructor
    · rintro ⟨l,hl⟩
      exact ⟨l,by unfold π; rw [← Category.assoc,hl,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
    · rintro ⟨l,rfl⟩
      exact ⟨l,by unfold π; rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]⟩
  have kill (i : ℕ) : inclStage M a i ≫ δ = 0 := (he _ _).mpr ⟨b ⟨i⟩,ht' ⟨i⟩⟩
  refine ⟨_,_,b,π,δ,⟨hb⟩,ht',he,?_,?_⟩
  · intro S hS v
    obtain ⟨i,l,hl⟩ := (Telescope.compactMaps _ _ ((layers a.val.base).telescope M) S hS).1 v
    apply (he _ _).mpr
    exact ⟨l ≫ b i,by rw [Category.assoc,ht']; exact hl⟩
  obtain ⟨y,hy,ext⟩ := coefficients M a F w p hp
  by_cases hg : ∀ i, ∃ g, suspendedInclusion M a i ≫ g ≫ δ = y i ≫ δ
  · left
    obtain ⟨z,hz,hzero⟩ := normalize_all M a F w p hp (L.map f) π δ hd he
      (fun i => b ⟨i⟩) (fun i => ht' ⟨i⟩) y hy hg
    have h : k ≫ t.hom ≫ z = 0 := by
      apply Cofan.IsColimit.hom_ext hb
      intro i
      rw [← Category.assoc k]
      change b i ≫ π ≫ z = b i ≫ 0
      rw [← Category.assoc,ht',hzero,comp_zero]
    obtain ⟨r,hr⟩ := (((Triangles.exactness (inferInstance : Preadditive H) f).2.1
      (L.obj D)).1 _).mp h
    change e ≫ r = t.hom ≫ z at hr
    exact ⟨r,by unfold δ; rw [Category.assoc,← Category.assoc e,hr,← Category.assoc,
      Iso.inv_hom_id_assoc,hz]⟩
  · right
    obtain ⟨i,hi⟩ := not_forall.mp hg
    refine ⟨i,y i,hy i,?_,hi,fun j h => extend_composite M a w δ kill (y i) (ext i) h⟩
    intro eq
    exact hi ⟨0,by rw [zero_comp,comp_zero,eq]⟩


section CompactSources
open UnitDescent

/-- Only the image of a deformed classifying map is bounded here. -/
def compactPresentation (P : Base B) : Prop :=
  ∃ (K : Set B.Space) (g : C(P.X,B.Space)), IsCompact K ∧ (∀ x, g x ∈ K) ∧
    g.Homotopic P.f

theorem compactPresentation.pullback {P Q : Base B} (h : compactPresentation Q)
    (u : Over P Q) : compactPresentation P := by
  obtain ⟨K,g,hK,hg,e⟩ := h
  refine ⟨K,g.comp u.g,hK,fun x => hg _,?_⟩
  have eq : Q.f.comp u.g = P.f := ContinuousMap.ext u.over
  rw [← eq]
  exact e.comp (ContinuousMap.Homotopic.refl _)

theorem compact_defect {P : Base B} (hc : compactPresentation P) :
    defect M F w P = 0 := by
  have h : Holds M F w P := by
    obtain ⟨K,g,hK,hg,e⟩ := hc
    apply componentwise_compact M F w P
    intro i
    let f : C(Components.fiber P i,P.X) := ⟨Subtype.val,continuous_subtype_val⟩
    exact ⟨K,g.comp f,hK,fun x => hg _,e.comp (ContinuousMap.Homotopic.refl f)⟩
  rw [defect,((holds_iff M F w P).mp h).1,sub_self,zero_comp]

include w in
theorem double_retraction (i : ℕ) :
    ∃ d : M.T (Double.vertex i a).val.base ⟶ (seq M a.val).obj i,
      (M.arrow (Double.into i a false).mor - M.arrow (Double.into i a true).mor) ≫ d =
        intoRelative M a i := by
  have iso : IsIso (M.arrow (Double.down i a)) :=
    w _ (Double.weak_collapse a.val.base.X i)
  obtain ⟨d,dl,dr⟩ := Double.cone_map i a M
  have l : M.arrow (Double.into i a false).mor =
      M.arrow (Double.left i a) ≫ M.arrow (Double.down i a) := by
    rw [← arrowThen]
    rfl
  have r : M.arrow (Double.into i a true).mor =
      M.arrow (Double.right i a) ≫ M.arrow (Double.down i a) := by
    rw [← arrowThen]
    rfl
  refine ⟨inv (M.arrow (Double.down i a)) ≫ d,?_⟩
  rw [l,r,Preadditive.sub_comp,Category.assoc,Category.assoc,
    IsIso.hom_inv_id_assoc,dl,dr,sub_zero]

theorem compact_lift_layer (hc : compactPresentation a.val.base)
    (v : Values M (connectedFamily B) i) (cv : Coherent M (connectedFamily B) v)
    (lv : Lifts M F w (connectedFamily B) v) :
    ∃ t : (seq M a.val).obj i ⟶ stage M a i, t ≫ inclStage M a i = v a := by
  let b := Double.vertex i a
  let u := Double.into i a false
  let r := Double.into i a true
  obtain ⟨g,hg⟩ := difference_lift M (a := a) (b := b) u r (Double.agree i a)
  have hz : intoRelative M b i ≫ v b = 0 :=
    (lv b).trans (compact_defect M F w (hc.pullback (Double.fold i a).mor))
  have h : v a ≫ (M.arrow u.mor - M.arrow r.mor) = 0 := by
    rw [Preadditive.comp_sub,cv a b u,cv a b r,← Preadditive.sub_comp,← hg,Category.assoc]
    exact (congrArg (g ≫ ·) hz).trans comp_zero
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).1 ((seq M a.val).obj i)).2 _).mp
  obtain ⟨d,hd⟩ := double_retraction M a w i
  change v a ≫ intoRelative M a i = 0
  rw [← hd,← Category.assoc,h,zero_comp]


abbrev CompactVertex (B : BU) := {b : Vertex B // compactPresentation b.val.base}

def boundedFamily (B : BU) (b : CompactVertex B) := b.val.val

include hp in
/-- A single null family on all compact presentations works for every
arrow into the chosen vertex, at any prescribed depth. -/
theorem incoming_family (h : i ≤ j) :
    ∃ z : Values M (boundedFamily B) j,
      Coherent M (boundedFamily B) z ∧ Null M (boundedFamily B) z ∧
      (∀ k (e : k ≤ j) (b : CompactVertex B),
        ∃ t : (seq M b.val.val).obj k ⟶ stage M b.val k,
          t ≫ inclStage M b.val k = restrict M (boundedFamily B) e z b) ∧
      ∀ (b : CompactVertex B) (u : Arrow b.val.val a.val),
        coneMap M u i ≫ p i = restrict M (boundedFamily B) h z b ≫ M.arrow u.mor := by
  obtain ⟨v,cv,lv,ev⟩ := hp i j h
  refine ⟨fun b => v b.val,fun b c u => cv b.val c.val u,
    fun b => (lv b.val).trans (compact_defect M F w b.property),
    fun k e b => ?_,fun b u => ?_⟩
  · exact compact_lift_layer M b.val F w b.property _
      (restrict_coherent M (connectedFamily B) e cv)
      (restrict_lifts M F w (connectedFamily B) e lv)
  · rw [← ev]
    exact (restrict_coherent M (connectedFamily B) h cv b.val a u).symm

include hp in
theorem incoming_stage (i : ℕ) :
    ∃ t : ∀ b : CompactVertex B, (seq M b.val.val).obj i ⟶ stage M b.val i,
      ∀ (b : CompactVertex B) (u : Arrow b.val.val a.val),
        coneMap M u i ≫ p i = t b ≫ M.arrow (onLayer u.mor u.cell ⟨i⟩) ≫ inclStage M a i := by
  obtain ⟨_,_,_,layer,eq⟩ := incoming_family M a F w p hp (le_refl i)
  choose t ht using layer i (le_refl i)
  refine ⟨t,fun b u => ?_⟩
  have sq : inclStage M b.val i ≫ M.arrow u.mor =
      M.arrow (onLayer u.mor u.cell ⟨i⟩) ≫ inclStage M a i :=
    arrowSquare M _ _ _ _ (fun _ => rfl)
  rw [eq,← ht,Category.assoc,sq]

include hp in
theorem incoming_quotient_zero (i : ℕ) (b : CompactVertex B)
    (u : Arrow b.val.val a.val) :
    coneMap M u i ≫ p i ≫ intoRelative M a i = 0 := by
  obtain ⟨t,ht⟩ := incoming_stage M a F w p hp i
  rw [← Category.assoc,ht,Category.assoc,Category.assoc]
  have hz : inclStage M a i ≫ intoRelative M a i = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 ((seq M a.val).obj i)).1 _).mpr
        ⟨𝟙 _,Category.comp_id _⟩
  rw [hz,comp_zero,comp_zero]

include hp in
theorem incoming_agree (i : ℕ) (b : CompactVertex B)
    (u v : Arrow b.val.val a.val)
    (eq : Set.EqOn u.mor.g v.mor.g (P202.Cellular.skeleton b.val.val.base.X i)) :
    coneMap M u i ≫ p i = coneMap M v i ≫ p i := by
  obtain ⟨t,ht⟩ := incoming_stage M a F w p hp i
  have e : onLayer u.mor u.cell ⟨i⟩ = onLayer v.mor v.cell ⟨i⟩ :=
    overExt fun z => Subtype.ext (eq z.property)
  rw [ht b u,ht b v,e]

include hp in
theorem incoming_relations {S : H} {m : ℕ} (i : ℕ)
    (b : Fin m → CompactVertex B)
    (u : ∀ r, Arrow (b r).val.val a.val)
    (f : ∀ r, S ⟶ (seq M (b r).val.val).obj i)
    (g : S ⟶ M.T a.val.base)
    (hg : g ≫ intoRelative M a i = ∑ r, f r ≫ coneMap M (u r) i)
    (cancel : ∀ t : ∀ c : CompactVertex B, (seq M c.val.val).obj i ⟶ stage M c.val i,
      ∑ r, f r ≫ t (b r) ≫ M.arrow (onLayer (u r).mor (u r).cell ⟨i⟩) = 0) :
    g ≫ defect M F w a.val.base = 0 := by
  obtain ⟨t,ht⟩ := incoming_stage M a F w p hp i
  have e : intoRelative M a i ≫ p i = defect M F w a.val.base := by
    obtain ⟨z,_,hz,ez⟩ := hp i i le_rfl
    have ze : z a = p i := by simpa [restrict] using ez
    rw [← ze]
    exact hz a
  rw [← e,← Category.assoc,hg,Preadditive.sum_comp]
  have h := congrArg (· ≫ inclStage M a i) (cancel t)
  simp only [Preadditive.sum_comp,Category.assoc,zero_comp] at h
  simp only [Category.assoc,ht]
  exact h

end CompactSources
end LocalExtension

/-- The skeletal alternative at one vertex, retaining only the boundary equation
and nonvanishing from the second case of the normalization obstruction. -/
theorem LocalExtension.skeletal_alternative :
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : {U : Object B // PathConnectedSpace U.base.X})
        (p : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w a.val.base ≠ 0 →
        ∃ (Y Z : H)
          (b : ∀ i : Filtration.Index, M.T ((layers a.val.base).stage i) ⟶ Y)
          (π : Y ⟶ M.T a.val.base) (δ : M.T a.val.base ⟶ Z),
          Nonempty (IsColimit (Cofan.mk Y b)) ∧
          (∀ i, b i ≫ π = M.arrow ((layers a.val.base).incl i)) ∧
          (∀ S : H, ∀ v : S ⟶ M.T a.val.base, v ≫ δ = 0 ↔ ∃ l, l ≫ π = v) ∧
          (∀ S : H, CompactSpec.Compact S → ∀ v : S ⟶ M.T a.val.base, v ≫ δ = 0) ∧
          ((∃ r : Z ⟶ Y, δ ≫ r ≫ π = defect M F w a.val.base) ∨
            ∃ (i : ℕ) (y : (suspLayers M a.val.base).obj ⟨i⟩ ⟶ M.T a.val.base),
              bd (layerCone M a.val.base) ⟨i⟩ ≫ y =
                p i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ p (i+1) ∧
              y ≫ δ ≠ 0) := by
  intro B F M w inst G x hx a p hp bad
  obtain ⟨Y, Z, b, π, δ, hb, hπ, he, hc, alt⟩ :=
    LocalExtension.normalization_obstruction M a F w p hp bad
  refine ⟨Y, Z, b, π, δ, hb, hπ, he, hc, ?_⟩
  rcases alt with h | ⟨i, y, hy, hn, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, y, hy, hn⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

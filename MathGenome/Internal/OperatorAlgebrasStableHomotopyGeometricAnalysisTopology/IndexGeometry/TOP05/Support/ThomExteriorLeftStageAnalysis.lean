import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftStageAnalysis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Artinian.Module

noncomputable section
open CategoryTheory CategoryTheory.Limits Filter
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

section
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]

def Correction (x : ∀ i : ℕ, Values M (connectedFamily B) i) : Prop :=
  ∃ y : ∀ i : ℕ, Values M (connectedFamily B) i,
    (∀ i, Coherent M (connectedFamily B) (y i) ∧ Null M (connectedFamily B) (y i)) ∧
    ∀ i, y i - restrict M (connectedFamily B) (Nat.le_succ i) (y (i+1)) =
      x i - restrict M (connectedFamily B) (Nat.le_succ i) (x (i+1))

theorem compatible_zero (a : {U : Object B // PathConnectedSpace U.base.X}) {Z : H}
    (z : ∀ i : ℕ, (seq M (connectedFamily B a)).obj i ⟶ Z)
    (hz : ∀ i, (seq M (connectedFamily B a)).map (homOfLE (Nat.le_succ i)) ≫ z (i+1) = z i) :
    ∀ i, z i = 0 := by
  have h := relative_vanish (layerCone M (connectedFamily B a).base) ((layers (connectedFamily B a).base).telescope M)
    (suspended M (layers (connectedFamily B a).base)) (advance _) (advance_spec _)
    (fun i => z i.down) (fun i => by
      have hh := hz i.down
      rw [seq_step] at hh
      exact hh)
  exact fun i => h ⟨i⟩

theorem primitive_unique (x y : ∀ i : ℕ, Values M (connectedFamily B) i)
    (h : ∀ i, y i - restrict M (connectedFamily B) (Nat.le_succ i) (y (i+1)) =
      x i - restrict M (connectedFamily B) (Nat.le_succ i) (x (i+1))) : y = x := by
  funext i a
  apply sub_eq_zero.mp
  refine compatible_zero M a (fun j => y j a - x j a) ?_ i
  intro j
  rw [Preadditive.comp_sub]
  have e := congrFun (h j) a
  simp only [Pi.sub_apply,restrict] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

variable (x : ∀ i : ℕ, Values M (connectedFamily B) i)
  (hx : ∀ i, Coherent M (connectedFamily B) (x i) ∧ Lifts M F w (connectedFamily B) (x i))

include hx in
theorem correction_iff : Correction M x ↔ ∀ a : {U : Object B // PathConnectedSpace U.base.X}, defect M F w (connectedFamily B a).base = 0 := by
  constructor
  · rintro ⟨y,hy,h⟩ a
    rw [primitive_unique M x y h] at hy
    exact ((hx 0).2 a).symm.trans ((hy 0).2 a)
  · intro h
    exact ⟨x,fun i => ⟨(hx i).1,fun a => ((hx i).2 a).trans (h a)⟩,fun _ => rfl⟩

def blockDiff {i j : ℕ} (h : i ≤ j) : Values M (connectedFamily B) i :=
  x i - restrict M (connectedFamily B) h (x j)

include hx in
theorem blockDiff_spec {i j : ℕ} (h : i ≤ j) :
    Coherent M (connectedFamily B) (blockDiff M x h) ∧ Null M (connectedFamily B) (blockDiff M x h) := by
  constructor
  · intro a b u
    simp only [blockDiff,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
      (hx i).1 a b u, restrict_coherent M (connectedFamily B) h (hx j).1 a b u]
  · intro a
    rw [blockDiff,Pi.sub_apply,Preadditive.comp_sub,(hx i).2 a,
      restrict_lifts M F w (connectedFamily B) h (hx j).2 a,sub_self]

variable (U : Ultrafilter ℕ)

/-- The partial sums may be tested after postcomposition, with a different
finite set of possible values at each starting index. -/
def Confined (a : {U : Object B // PathConnectedSpace U.base.X}) {Z : H} (v : M.T (connectedFamily B a).base ⟶ Z) : Prop :=
  ∀ i : ℕ, ∃ s : Set ((seq M (connectedFamily B a)).obj i ⟶ Z), s.Finite ∧
    ∀ᶠ j in U, ∃ h : i ≤ j, blockDiff M x h a ≫ v ∈ s

include hx in
theorem confined_kills (a : {U : Object B // PathConnectedSpace U.base.X}) {Z : H} (v : M.T (connectedFamily B a).base ⟶ Z)
    (hc : Confined M x U a v) : defect M F w (connectedFamily B a).base ≫ v = 0 := by
  have pick (i : ℕ) : ∃ z : (seq M (connectedFamily B a)).obj i ⟶ Z,
      ∀ᶠ j in U, ∃ h : i ≤ j, restrict M (connectedFamily B) h (x j) a ≫ v = z := by
    obtain ⟨s,fs,hs⟩ := hc i
    have hh : ∀ᶠ j in U, ∃ b ∈ s, ∃ h : i ≤ j, blockDiff M x h a ≫ v = b := by
      filter_upwards [hs] with j hj
      obtain ⟨h,e⟩ := hj
      exact ⟨_,e,h,rfl⟩
    obtain ⟨b,_,hb⟩ := (Ultrafilter.eventually_exists_mem_iff fs).mp hh
    refine ⟨x i a ≫ v - b, ?_⟩
    filter_upwards [hb] with j hj
    obtain ⟨h,rfl⟩ := hj
    exact ⟨h, by rw [blockDiff,Pi.sub_apply,Preadditive.sub_comp,sub_sub_cancel]⟩
  choose z hz using pick
  have zero := compatible_zero M a z (by
    intro i
    obtain ⟨j,⟨h,e⟩,⟨k,d⟩⟩ := ((hz i).and (hz (i+1))).exists
    rw [← e,← d,← Category.assoc]
    change restrict M (connectedFamily B) (Nat.le_succ i) (restrict M (connectedFamily B) k (x j)) a ≫ v = _
    rw [restrict_twice])
  obtain ⟨j,h,e⟩ := (hz 0).exists
  rw [← restrict_lifts M F w (connectedFamily B) h (hx j).2 a,Category.assoc,e,zero,comp_zero]

include hx in
theorem correction_of_confined
    (tests : ∀ a : {U : Object B // PathConnectedSpace U.base.X}, ∃ b : {U : Object B // PathConnectedSpace U.base.X}, ∃ u : Arrow (connectedFamily B a) (connectedFamily B b),
      Mono (M.arrow u.mor) ∧ ∀ i : ℕ,
        ∃ s : Set ((seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B b).base), s.Finite ∧
          ∀ᶠ j in U, ∃ h : i ≤ j, coneMap M u i ≫ blockDiff M x h b ∈ s) :
    Correction M x := by
  apply (correction_iff F M w x hx).mpr
  intro a
  obtain ⟨b,u,hm,t⟩ := tests a
  rw [← cancel_mono (M.arrow u.mor), zero_comp]
  apply confined_kills F M w x hx U a
  intro i
  obtain ⟨s,hs,hh⟩ := t i
  refine ⟨s,hs,?_⟩
  filter_upwards [hh] with j hj
  obtain ⟨h,e⟩ := hj
  exact ⟨h, by rw [(blockDiff_spec F M w x hx h).1 a b u]; exact e⟩

/-- Lists are chosen separately for each object. For each finite prefix
a single homogeneous tuple at its last stage must meet all the lists.
No compatibility of these choices between prefixes is required. -/
def FiniteLists (a : {U : Object B // PathConnectedSpace U.base.X}) : Prop :=
  ∃ s : ∀ i : ℕ, Set ((seq M (connectedFamily B a)).obj i ⟶ M.T a.val.base),
    (∀ i, (s i).Finite) ∧ ∀ j : ℕ,
      ∃ z : Values M (connectedFamily B) j,
        Coherent M (connectedFamily B) z ∧ Null M (connectedFamily B) z ∧
        ∀ i (h : i ≤ j), blockDiff M x h a + restrict M (connectedFamily B) h z a ∈ s i

include hx in
theorem correction_iff_lists :
    Correction M x ↔ ∀ a, FiniteLists M x a := by
  constructor
  · rintro ⟨y,hy,d⟩ a
    rw [primitive_unique M x y d] at hy
    refine ⟨fun i => {x i a},fun _ => Set.finite_singleton _,fun j =>
      ⟨x j,(hy j).1,(hy j).2,?_⟩⟩
    intro i h
    exact Set.mem_singleton_iff.mpr (sub_add_cancel _ _)
  intro lists
  apply (correction_iff F M w x hx).mpr
  intro a
  obtain ⟨s,fs,hs⟩ := lists a
  choose z cz nz ez using hs
  let t : ∀ j : ℕ, Values M (connectedFamily B) j := fun j => x j - z j
  have ht (j : ℕ) : Coherent M (connectedFamily B) (t j) ∧
      Lifts M F w (connectedFamily B) (t j) := by
    constructor
    · intro b c u
      simp only [t,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        (hx j).1 b c u,cz j b c u]
    · intro b
      simp only [t,Pi.sub_apply,Preadditive.comp_sub,(hx j).2 b,nz j b,sub_zero]
  let V := Ultrafilter.of (atTop : Filter ℕ)
  suffices Confined M t V a (𝟙 _) by
    simpa only [Category.comp_id] using confined_kills F M w t ht V a (𝟙 _) this
  intro i
  refine ⟨(fun b => b - z i a) '' s i, (fs i).image _, ?_⟩
  have hi : ∀ᶠ j in V, i ≤ j := (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  filter_upwards [hi] with j h
  refine ⟨h,_,ez j i h,?_⟩
  simp only [Category.comp_id,blockDiff,Pi.sub_apply,t,restrict,Preadditive.comp_sub]
  abel

include hx in

/-- At a bad vertex a single stage detects escape at every later starting
index, even after mapping to any auxiliary object by a split inclusion
(or more generally a map inducing a monomorphism). -/
theorem escape_after_restriction (hu : (U : Filter ℕ) ≤ atTop)
    (bad : ¬ Correction M x) :
    ∃ a : {U : Object B // PathConnectedSpace U.base.X}, ∃ i : ℕ,
      ∀ j (h : i ≤ j) (b : {U : Object B // PathConnectedSpace U.base.X})
        (u : Arrow (connectedFamily B a) (connectedFamily B b)), Mono (M.arrow u.mor) →
        ∀ s : Set ((seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B b).base),
          s.Finite → ∀ᶠ k in U, ∃ e : j ≤ k,
            coneMap M u i ≫ restrict M (connectedFamily B) h (blockDiff M x e) b ∉ s := by
  rw [correction_iff F M w x hx] at bad
  obtain ⟨a,ha⟩ := not_forall.mp bad
  have fail : ¬ Confined M x U a (𝟙 _) := by
    intro hc
    exact ha (by simpa only [Category.comp_id] using confined_kills F M w x hx U a (𝟙 _) hc)
  unfold Confined at fail
  obtain ⟨i,hi⟩ := not_forall.mp fail
  refine ⟨a,i,?_⟩
  intro j h b u mono s fs
  let f := fun q : (seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B a).base =>
    (q - blockDiff M x h a) ≫ M.arrow u.mor
  have inj : Function.Injective f := by
    intro p q e
    exact sub_left_inj.mp ((cancel_mono (M.arrow u.mor)).mp e)
  have out : ∀ᶠ k in U, ¬ ∃ l : i ≤ k, blockDiff M x l a ≫ 𝟙 _ ∈ f ⁻¹' s :=
    Ultrafilter.eventually_not.mpr (fun h' => hi ⟨_,fs.preimage inj.injOn,h'⟩)
  filter_upwards [out,(eventually_ge_atTop j).filter_mono hu] with k hk e
  refine ⟨e,fun t => hk ⟨h.trans e,?_⟩⟩
  change f _ ∈ s
  have r : blockDiff M x (h.trans e) a - blockDiff M x h a =
      restrict M (connectedFamily B) h (blockDiff M x e) a := by
    unfold blockDiff
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left]
    have sub (p q : Values M (connectedFamily B) j) :
        restrict M (connectedFamily B) h (p - q) a =
          restrict M (connectedFamily B) h p a - restrict M (connectedFamily B) h q a := by
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]
    rw [sub,restrict_twice]
  rw [Category.comp_id]
  unfold f
  rw [r,restrict_coherent M (connectedFamily B) h (blockDiff_spec F M w x hx e).1 a b u]
  exact t

open P202.Cellular
abbrev Vertex (B : BU) := {U : Object B // PathConnectedSpace U.base.X}
abbrev Entry (a : Vertex B) (i : ℕ) := (seq M a.val).obj i ⟶ M.T a.val.base
variable {i j : ℕ} {a b : Vertex B}

theorem proj_boundary (h : i ≤ j) {q : Entry M a i}
    (hq : q ∈ projected M (connectedFamily B) a h) (b : Vertex B) :
    ∃ t : (suspLayers M b.val.base).obj ⟨j⟩ ⟶ M.T b.val.base, ∀ u : Arrow a.val b.val,
      q ≫ M.arrow u.mor =
        (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ ≫
          suspLayerMap M u.mor u.cell ⟨j⟩ ≫ t := by
  obtain ⟨z,cz,nz,rfl⟩ := hq
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M b.val.base).ι.app ⟨j⟩)).2.1 (M.T b.val.base)).1 _).mp (nz b)
  change bd (layerCone M b.val.base) ⟨j⟩ ≫ t = z b at ht
  have eq (u : Arrow a.val b.val) :
      bd (layerCone M a.val.base) ⟨j⟩ ≫ suspLayerMap M u.mor u.cell ⟨j⟩ =
        coneMap M u j ≫ bd (layerCone M b.val.base) ⟨j⟩ :=
    induced_bd (layerCone M a.val.base) (layerCone M b.val.base)
      (fun n => M.map (onLayer u.mor u.cell n)) (M.map u.mor) (layer_square M u.mor u.cell) ⟨j⟩
  refine ⟨t,fun u => ?_⟩
  unfold restrict
  rw [Category.assoc,cz a b u,← Category.assoc (bd _ _),eq,Category.assoc,ht]
  rfl

theorem proj_agree {q : Entry M a i} (h : i ≤ j)
    (hq : q ∈ projected M (connectedFamily B) a h)
    (u v : Arrow a.val b.val)
    (e : Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i)) :
    q ≫ M.arrow u.mor = q ≫ M.arrow v.mor := by
  have hp : q ∈ projected M (connectedFamily B) a (le_refl i) :=
    projected_mono M (connectedFamily B) a (le_refl i) h hq
  obtain ⟨t,ht⟩ := proj_boundary M (le_refl i) hp b
  have layerEq : onLayer u.mor u.cell ⟨i⟩ = onLayer v.mor v.cell ⟨i⟩ :=
    overExt fun z => Subtype.ext (e z.property)
  rw [ht u,ht v]
  unfold suspLayerMap
  rw [layerEq]

/-- A simultaneous test for all arrows into each target separately.
The values t need satisfy no naturality conditions of their own. -/
def boundaryRange (a : Vertex B) {i j : ℕ} (h : i ≤ j) :
    Submodule ℤ (Entry M a i) where
  carrier := {q | ∀ b : Vertex B,
    ∃ t : (suspLayers M b.val.base).obj ⟨j⟩ ⟶ M.T b.val.base, ∀ u : Arrow a.val b.val,
      q ≫ M.arrow u.mor =
        (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ ≫
          suspLayerMap M u.mor u.cell ⟨j⟩ ≫ t}
  zero_mem' := fun b => ⟨0,fun _ => by simp⟩
  add_mem' := by
    intro q r hq hr b
    obtain ⟨t,ht⟩ := hq b
    obtain ⟨s,hs⟩ := hr b
    exact ⟨t+s,fun u => by simp only [Preadditive.add_comp,ht,hs,Preadditive.comp_add]⟩
  smul_mem' := by
    intro n q hq b
    obtain ⟨t,ht⟩ := hq b
    exact ⟨n • t,fun u => by simp only [Preadditive.zsmul_comp,ht,Preadditive.comp_zsmul]⟩

def imageInside (a : Vertex B) (h : i ≤ j) {k : ℕ} (e : j ≤ k) :
    Submodule ℤ (boundaryRange M a h) where
  carrier := {q | q.val ∈ projected M (connectedFamily B) a (h.trans e)}
  zero_mem' := by
    refine ⟨0,?_,?_,?_⟩
    · intro b c u
      simp
    · intro b
      simp
    · simp [restrict]
  add_mem' := by
    rintro q r ⟨v,cv,nv,hv⟩ ⟨z,cz,nz,hz⟩
    refine ⟨v+z,?_,?_,?_⟩
    · intro b c u
      simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cv b c u,cz b c u]
    · intro b
      simp only [Pi.add_apply,Preadditive.comp_add,nv b,nz b,add_zero]
    · change _ = q.val + r.val
      rw [← hv,← hz]
      simp only [restrict,Pi.add_apply,Preadditive.comp_add]
  smul_mem' := by
    rintro n q ⟨v,cv,nv,hv⟩
    refine ⟨n • v,?_,?_,?_⟩
    · intro b c u
      simp only [Pi.smul_apply,Preadditive.zsmul_comp,Preadditive.comp_zsmul,cv b c u]
    · intro b
      simp only [Pi.smul_apply,Preadditive.comp_zsmul,nv b,smul_zero]
    · change _ = n • q.val
      rw [← hv]
      simp only [restrict,Pi.smul_apply,Preadditive.comp_zsmul]

theorem stable_of_artinian (a : Vertex B)
    (bound : ∀ i : ℕ, ∃ j, ∃ h : i ≤ j, IsArtinian ℤ (boundaryRange M a h)) :
    StabilizesAt M (connectedFamily B) a := by
  intro i
  obtain ⟨j,h,A⟩ := bound i
  let S := {W : Submodule ℤ (boundaryRange M a h) | ∃ k, ∃ e : j ≤ k, W = imageInside M a h e}
  obtain ⟨W,⟨k,e,rfl⟩,hw⟩ := IsArtinian.set_has_minimal S
    ⟨_,j,le_refl j,rfl⟩
  refine ⟨k,h.trans e,?_⟩
  intro l f v cv nv
  have le : imageInside M a h (e.trans f) ≤ imageInside M a h e :=
    fun _ hq => projected_mono M (connectedFamily B) a (h.trans e) f hq
  have rev : imageInside M a h e ≤ imageInside M a h (e.trans f) := by
    by_contra hn
    exact hw _ ⟨l,e.trans f,rfl⟩ (lt_of_le_not_ge le hn)
  let q := restrict M (connectedFamily B) (h.trans e) v a
  have mem : q ∈ projected M (connectedFamily B) a (h.trans e) := ⟨v,cv,nv,rfl⟩
  have qb : q ∈ boundaryRange M a h := proj_boundary M h
    (projected_mono M (connectedFamily B) a h e mem)
  exact rev (show (⟨q,qb⟩ : boundaryRange M a h) ∈ imageInside M a h e from mem)

include hx in
theorem correction_of_artinian
    (bound : ∀ (a : Vertex B) (i : ℕ), ∃ j, ∃ h : i ≤ j,
      IsArtinian ℤ (boundaryRange M a h)) : Correction M x := by
  apply (correction_iff F M w x hx).mpr
  intro a
  have eq := left_of_stabilizes M F w (connectedFamily B) a
    (stable_of_artinian M a (bound a)) (fun i => ⟨x i,hx i⟩)
  have l := (UnitDescent.left_iff F M w (connectedFamily B a).base).mpr eq
  rw [defect,l,sub_self,zero_comp]

/-- Difference of two cellular maps agreeing on a skeleton. The last
equation is the splitting needed from a geometric double. -/
theorem through_layer (h : i ≤ j) {q : Entry M a i}
    (hq : q ∈ projected M (connectedFamily B) a h)
    (u v : Arrow a.val b.val)
    (e : Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i))
    (d : M.T b.val.base ⟶ (seq M a.val).obj i)
    (split : (M.arrow u.mor - M.arrow v.mor) ≫ d = inc (layerCone M a.val.base) ⟨i⟩) :
    ∃ t : (seq M a.val).obj i ⟶ M.T ((layers a.val.base).stage ⟨i⟩),
      t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = q := by
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).1 ((seq M a.val).obj i)).2 q).mp
  change q ≫ inc (layerCone M a.val.base) ⟨i⟩ = 0
  rw [← split,← Category.assoc,Preadditive.comp_sub,proj_agree M h hq u v e,sub_self,zero_comp]

section
variable {E : H} {n : ℕ} (h : i ≤ j) (p : Fin n → (E ⟶ (seq M a.val).obj i))
  (u : Fin n → Arrow a.val b.val)

def evaluateArrows : Entry M a i →ₗ[ℤ] (E ⟶ M.T b.val.base) where
  toFun q := ∑ l, p l ≫ q ≫ M.arrow (u l).mor
  map_add' q r := by simp only [Preadditive.add_comp,Preadditive.comp_add,Finset.sum_add_distrib]
  map_smul' m q := by
    simp only [RingHom.id_apply,Preadditive.zsmul_comp,Preadditive.comp_zsmul,Finset.smul_sum]

def evaluateLayers : E ⟶ (suspLayers M b.val.base).obj ⟨j⟩ :=
  ∑ l, p l ≫ (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ ≫
    suspLayerMap M (u l).mor (u l).cell ⟨j⟩

def leftImage {S : H} (f : E ⟶ S) (T : H) : Submodule ℤ (E ⟶ T) :=
  LinearMap.range (show (S ⟶ T) →ₗ[ℤ] (E ⟶ T) from
    { toFun := fun g => f ≫ g
      map_add' := fun _ _ => by rw [Preadditive.comp_add]
      map_smul' := fun _ _ => by simp only [RingHom.id_apply,Preadditive.comp_zsmul] })

theorem evaluate_mem {q : Entry M a i} (hq : q ∈ boundaryRange M a h) :
    evaluateArrows M p u q ∈ leftImage (evaluateLayers M h p u) (M.T b.val.base) := by
  obtain ⟨t,ht⟩ := hq b
  refine ⟨t,?_⟩
  change evaluateLayers M h p u ≫ t = ∑ l, p l ≫ q ≫ M.arrow (u l).mor
  simp only [evaluateLayers,Preadditive.sum_comp,Category.assoc,ht]

theorem artinian_of_arrows
    (detect : Set.InjOn (evaluateArrows M p u) (boundaryRange M a h))
    (small : IsArtinian ℤ (leftImage (evaluateLayers M h p u) (M.T b.val.base))) :
    IsArtinian ℤ (boundaryRange M a h) := by
  let g := ((evaluateArrows M p u).comp (boundaryRange M a h).subtype).codRestrict
    (leftImage (evaluateLayers M h p u) (M.T b.val.base))
    (fun q => evaluate_mem M h p u q.property)
  apply isArtinian_of_injective g
  intro q r he
  exact Subtype.ext (detect q.property r.property (congrArg Subtype.val he))
end

include hx in
/-- A universal consequence of nonvanishing, with a single object and
index independent of how the later evaluation is chosen. -/
theorem large_images (bad : ¬ Correction M x) :
    ∃ a : Vertex B, ∃ i : ℕ, ∀ j (h : i ≤ j) (b : Vertex B) (E : H) (n : ℕ)
      (p : Fin n → (E ⟶ (seq M a.val).obj i)) (u : Fin n → Arrow a.val b.val),
      Set.InjOn (evaluateArrows M p u) (boundaryRange M a h) →
      ¬ IsArtinian ℤ (leftImage (evaluateLayers M h p u) (M.T b.val.base)) := by
  have failure := mt (correction_of_artinian F M w x hx) bad
  push Not at failure
  obtain ⟨a,i,hi⟩ := failure
  exact ⟨a,i,fun j h b E n p u detect small =>
    hi j h (artinian_of_arrows M h p u detect small)⟩

def LayerSplit (a : Vertex B) (i : ℕ) : Prop :=
  ∃ (b : Vertex B) (u v : Arrow a.val b.val),
    Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i) ∧
    ∃ d : M.T b.val.base ⟶ (seq M a.val).obj i,
      (M.arrow u.mor - M.arrow v.mor) ≫ d = inc (layerCone M a.val.base) ⟨i⟩

include hx in
theorem postcompose_zero (a : Vertex B) (sp : ∀ i, LayerSplit M a i)
    {Z : H} (g : M.T a.val.base ⟶ Z)
    (hg : ∀ i : ℕ, M.arrow ((layers a.val.base).incl ⟨i⟩) ≫ g = 0) :
    ∀ i, x i a ≫ g = 0 := by
  apply compatible_zero M a (fun i => x i a ≫ g)
  intro i
  obtain ⟨b,u,v,e,d,split⟩ := sp i
  let l := Nat.le_succ i
  have ph : blockDiff M x l a ∈ projected M (connectedFamily B) a (le_refl i) := by
    obtain ⟨c,n⟩ := blockDiff_spec F M w x hx l
    refine ⟨_,c,n,?_⟩
    simp [restrict]
  obtain ⟨t,ht⟩ := through_layer M (le_refl i) ph u v e d split
  have hz : blockDiff M x l a ≫ g = 0 := by rw [← ht,Category.assoc,hg,comp_zero]
  rw [blockDiff,Pi.sub_apply,Preadditive.sub_comp,sub_eq_zero,restrict,Category.assoc] at hz
  exact hz.symm

include hx in
theorem square_zero_of_splits (a : Vertex B) (sp : ∀ i, LayerSplit M a i) :
    defect M F w a.val.base ≫ defect M F w a.val.base = 0 := by
  let g := defect M F w a.val.base
  have h (i : ℕ) : M.arrow ((layers a.val.base).incl ⟨i⟩) ≫ g = 0 := by
    apply (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 _).1 g).mpr
    exact ⟨x i a,(hx i).2 a⟩
  have e : inc (layerCone M a.val.base) ⟨0⟩ ≫ x 0 a = g := (hx 0).2 a
  calc
    g ≫ g = (inc (layerCone M a.val.base) ⟨0⟩ ≫ x 0 a) ≫ g :=
      congrArg (fun y => y ≫ g) e.symm
    _ = 0 := by rw [Category.assoc,postcompose_zero F M w x hx a sp g h,comp_zero]

open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs

/-- Map of cofibers from the pair (a, skeleton) to the pair (b, v(a)).
The two inclusions need agree only on the indicated skeleton. -/
def compareCopies (i : ℕ) (u v : Arrow a.val b.val)
    (e : Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i)) :
    (seq M a.val).obj i ⟶ M.relative v.mor :=
  let f := (layers a.val.base).incl ⟨i⟩
  L.map (onCone (M.map f) (M.map u.mor)
    (show M.map f ≫ M.map u.mor = M.map f ≫ M.map v.mor by
      rw [← M.compose,← M.compose]
      exact congrArg M.map (overExt (fun z => e z.property))))

theorem split_of_excision (i : ℕ) (u v : Arrow a.val b.val)
    (e : Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i))
    (ex : IsIso (compareCopies M (a := a) (b := b) i u v e)) :
    LayerSplit M a i := by
  let c := compareCopies M (a := a) (b := b) i u v e
  let k := L.map (convenientCofiberInclusion (M.map v.mor))
  have cu : inc (layerCone M a.val.base) ⟨i⟩ ≫ c = M.arrow u.mor ≫ k := by
    unfold c compareCopies inc Realization.arrow k
    dsimp only
    rw [← L.map_comp,onCone_inc,L.map_comp]
  have cv : M.arrow v.mor ≫ k = 0 := by
    exact (((Triangles.exactness (inferInstance : Preadditive H) (M.map v.mor)).1
      (M.relative v.mor)).1 k).mpr ⟨𝟙 _,Category.comp_id _⟩
  let : IsIso c := ex
  refine ⟨b,u,v,e,k ≫ inv c,?_⟩
  rw [← Category.assoc,Preadditive.sub_comp,cv,sub_zero,← cu,Category.assoc,
    IsIso.hom_inv_id,Category.comp_id]

end

/-! The double identifies the copies of a cellular object on the selected
skeleton. The closed skeleton inclusion has the homotopy extension property,
so the double mapping cylinder collapses to the double by a weak equivalence.
We use the cylinder to build the required stable map to the cofiber. -/
open P202.Cellular
namespace Double
open Set Topology P202.Topology
open scoped Classical
variable (X : Type) [TopologicalSpace X] [CWStructure X] (i : ℕ)

@[ext] structure Point where
  base : X
  side : Bool
  glue : base ∈ skeleton X i → side = false

def copy (b : Bool) (x : X) : Point X i :=
  ⟨x,if x ∈ skeleton X i then false else b,fun h => ite_eq_left h⟩

theorem recover (z : Point X i) : copy X i z.side z.base = z := by
  refine Point.ext rfl ?_
  exact ite_eq_right_iff.mpr fun h => (z.glue h).symm

instance top : TopologicalSpace (Point X i) where
  IsOpen U := ∀ b, IsOpen (copy X i b ⁻¹' U)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h k b := (h b).inter (k b)
  isOpen_sUnion S h b := by
    rw [preimage_sUnion]
    exact isOpen_iUnion fun U => isOpen_iUnion fun hU => h U hU b

theorem cont (b : Bool) : Continuous (copy X i b) :=
  continuous_def.mpr fun _ h => h b

theorem fold_cont : Continuous (Point.base (X := X) (i := i)) :=
  continuous_def.mpr fun _ h _ => h

theorem emb (b : Bool) : IsEmbedding (copy X i b) :=
  Function.LeftInverse.isEmbedding (f := Point.base) (fun _ => rfl) (fold_cont X i) (cont X i b)

def sideSet (b : Bool) : Set (Point X i) :=
  {z | z.base ∉ skeleton X i ∧ z.side = b}

theorem sideOpen (cl : IsClosed (skeleton X i)) (b : Bool) : IsOpen (sideSet X i b) := by
  intro c
  have h : copy X i c ⁻¹' sideSet X i b = if c = b then (skeleton X i)ᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ skeleton X i <;> by_cases hc : c = b <;>
      simp [copy, sideSet, hx, hc]
  rw [h]
  split
  · exact cl.isOpen_compl
  · exact isOpen_empty


theorem haus (cl : IsClosed (skeleton X i)) : T2Space (Point X i) := by
  constructor
  intro z w ne
  by_cases e : z.base = w.base
  · have d : z.side ≠ w.side := fun h => ne (Point.ext e h)
    have out : z.base ∉ skeleton X i := fun h => d ((z.glue h).trans (w.glue (e ▸ h)).symm)
    refine ⟨_,_,sideOpen X i cl z.side,sideOpen X i cl w.side,⟨out,rfl⟩,
      ⟨by rw [← e]; exact out,rfl⟩,disjoint_left.mpr ?_⟩
    exact fun _ h k => d (h.2.symm.trans k.2)
  obtain ⟨U,V,o,p,h,k,d⟩ := t2_separation e
  exact ⟨_,_,o.preimage (fold_cont X i),p.preimage (fold_cont X i),h,k,d.preimage _⟩

theorem touch (b c : Bool) {x : X} (hx : x ∈ skeleton X i) :
    copy X i b x = copy X i c x := by
  refine Point.ext rfl ?_
  simp [copy,hx]

theorem vertex_of_cell (n : ℕ) (c : Cell X n) : (skeleton X i).Nonempty := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      let z : OpenDisk 0 := ⟨0,by simp⟩
      exact ⟨interiorMap X 0 c z,mem_iUnion₂.mpr ⟨0,by simp,mem_iUnion.mpr ⟨c,z,rfl⟩⟩⟩
    | succ n =>
      obtain ⟨z,hz⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp
        (CWStructure.boundary_lands (n+1) c (mem_univ ⟨z,hz⟩))
      obtain ⟨d,_⟩ := mem_iUnion.mp h
      exact ih m hm d

theorem connected [PathConnectedSpace X] : PathConnectedSpace (Point X i) := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  obtain ⟨n,c,_⟩ := mem_iUnion₂.mp
    (show x ∈ ⋃ n, ⋃ c, openCell X n c by rw [CWStructure.cover]; trivial)
  obtain ⟨y,hy⟩ := vertex_of_cell X i n c
  have path (z : Point X i) : Joined z (copy X i false y) := by
    have h := (PathConnectedSpace.joined z.base y).map (cont X i z.side)
    rw [recover,touch X i z.side false hy] at h
    exact h
  exact ⟨⟨copy X i false y⟩,fun a b => (path a).trans (path b).symm⟩

abbrev Label (n : ℕ) := Cell X n × {b : Bool // n ≤ i → b = false}

def tag (b : Bool) {n : ℕ} (c : Cell X n) : Label X i n :=
  (c,⟨if n ≤ i then false else b,fun h => ite_eq_left h⟩)

instance cells : CellStructure (Point X i) where
  Cell := Label X i
  characteristic n c := ⟨_, (cont X i c.2.val).comp (characteristic X n c.1).continuous⟩

theorem tag_disk (b : Bool) {n : ℕ} (c : Cell X n) (z : Disk n) :
    characteristic (Point X i) n (tag X i b c) z = copy X i b (characteristic X n c z) := by
  change copy X i (if n ≤ i then false else b) _ = _
  split
  · next h =>
    apply touch
    obtain ⟨m,e,k⟩ := mem_iUnion₂.mp
      (diskToSkeleton X CWStructure.boundary_lands n c z).property
    exact mem_iUnion₂.mpr ⟨m,Int.ofNat_le.mpr (le_trans (Nat.le_of_lt_succ e) h),k⟩
  · rfl

theorem tag_open (b : Bool) {n : ℕ} (c : Cell X n) {x : X} (h : x ∈ openCell X n c) :
    copy X i b x ∈ openCell (Point X i) n (tag X i b c) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,tag_disk X i b c _⟩

theorem disjointCells : (univ : Set (Σ n, Cell (Point X i) n)).PairwiseDisjoint
    (fun w => openCell (Point X i) w.1 w.2) := by
  rintro ⟨n,⟨c,b⟩⟩ _ ⟨m,⟨d,a⟩⟩ _ ne
  apply disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,e⟩
  change copy X i a.val (interiorMap X m d w) = copy X i b.val (interiorMap X n c z) at e
  have eq : interiorMap X m d w = interiorMap X n c z := congrArg Point.base e
  have same : (⟨m,d⟩ : Σ k, Cell X k) = ⟨n,c⟩ := by
    by_contra diff
    exact disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ _) (mem_univ _) diff)
      ⟨w,eq⟩ ⟨z,rfl⟩
  cases same
  have ab : a = b := by
    apply Subtype.ext
    by_cases h : n ≤ i
    · exact (a.property h).trans (b.property h).symm
    have out : interiorMap X n c w ∉ skeleton X i := by
      intro inside
      obtain ⟨k,hk,t⟩ := mem_iUnion₂.mp inside
      exact disjoint_left.mp (openCellDisjointSkeletonLT n c) ⟨w,rfl⟩
        (mem_iUnion₂.mpr ⟨k,lt_of_le_of_lt (Int.ofNat_le.mp hk) (lt_of_not_ge h),t⟩)
    rw [← eq] at e
    simpa [copy,out] using congrArg Point.side e
  subst b
  exact ne rfl

theorem cover : ⋃ (n : ℕ) (c : Cell (Point X i) n), openCell (Point X i) n c = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n,c,h⟩ := mem_iUnion₂.mp
    (show z.base ∈ ⋃ n, ⋃ c, openCell X n c by rw [CWStructure.cover]; trivial)
  exact mem_iUnion₂.mpr ⟨n,tag X i z.side c, by simpa only [recover] using tag_open X i z.side c h⟩

theorem lands (n : ℕ) (c : Label X i n) :
    MapsTo (boundaryMap (Point X i) n c) univ (skeletonLT (Point X i) n) := by
  intro z _
  obtain ⟨m,h,t⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n c.1 (mem_univ z))
  obtain ⟨d,k⟩ := mem_iUnion.mp t
  exact mem_iUnion₂.mpr ⟨m,h,mem_iUnion.mpr ⟨_,tag_open X i c.2.val d k⟩⟩

theorem finite (n : ℕ) (c : Label X i n) :
    ∃ F : Finset (Σ m, Cell (Point X i) m),
      closedCell (Point X i) n c ⊆ ⋃ d ∈ F, openCell (Point X i) d.1 d.2 := by
  obtain ⟨F,h⟩ := CWStructure.closure_finite n c.1
  let f : (Σ m, Cell X m) → Σ m, Cell (Point X i) m :=
    fun d => ⟨d.1,tag X i c.2.val d.2⟩
  refine ⟨F.image f,?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨d,e,t⟩ := mem_iUnion₂.mp (h ⟨z,rfl⟩)
  exact mem_iUnion₂.mpr ⟨f d,Finset.mem_image_of_mem _ e,tag_open X i c.2.val d.2 t⟩

theorem weak (A : Set (Point X i)) :
    IsClosed A ↔ ∀ n (c : Cell (Point X i) n), IsClosed (characteristic (Point X i) n c ⁻¹' A) := by
  refine ⟨fun h _ _ => h.preimage (ContinuousMap.continuous _),fun h => ?_⟩
  apply isOpen_compl_iff.mp
  intro b
  rw [preimage_compl,isOpen_compl_iff,CWStructure.weak_topology]
  intro n c
  rw [← preimage_comp,show copy X i b ∘ characteristic X n c =
    ⇑(characteristic (Point X i) n (tag X i b c)) from (funext (tag_disk X i b c)).symm]
  exact h _ _

@[instance_reducible] def cw (cl : IsClosed (skeleton X i)) : CWStructure (Point X i) :=
  let := haus X i cl
  cwStructureOfWeak (fun n (c : Label X i n) =>
    (emb X i c.2.val).comp (CWStructure.interior_embedding n c.1))
    (disjointCells X i) (cover X i) (lands X i) (finite X i) (weak X i)

theorem copy_skeleton (b : Bool) (k : ℕ) :
    MapsTo (copy X i b) (skeleton X k) (skeleton (Point X i) k) := by
  intro x h
  obtain ⟨n,l,t⟩ := mem_iUnion₂.mp h
  obtain ⟨c,e⟩ := mem_iUnion.mp t
  exact mem_iUnion₂.mpr ⟨n,l,mem_iUnion.mpr ⟨_,tag_open X i b c e⟩⟩

theorem fold_skeleton (k : ℕ) :
    MapsTo Point.base (skeleton (Point X i) k) (skeleton X k) := by
  intro z h
  obtain ⟨n,l,t⟩ := mem_iUnion₂.mp h
  obtain ⟨c,w,rfl⟩ := mem_iUnion.mp t
  exact mem_iUnion₂.mpr ⟨n,l,mem_iUnion.mpr ⟨c.1,w,rfl⟩⟩

variable {B : BU} (a : Vertex B)

def base : Base B :=
  let := haus a.val.base.X i (skeletonClosed a.val.base i)
  ⟨Point a.val.base.X i, a.val.base.f.comp ⟨Point.base,fold_cont _ _⟩⟩

def vertex : Vertex B :=
  let Z : Object B := {
    base := base i a
    cw := cw a.val.base.X i (skeletonClosed a.val.base i)
    cell := fun n _ h => a.val.cell n (fold_skeleton a.val.base.X i n h) }
  let := a.property
  ⟨Z,connected a.val.base.X i⟩

def into (b : Bool) : Arrow a.val (vertex i a).val where
  mor := ⟨⟨copy a.val.base.X i b,cont _ _ _⟩,fun _ => rfl⟩
  cell := copy_skeleton _ _ b

def fold : Arrow (vertex i a).val a.val where
  mor := ⟨⟨Point.base,fold_cont _ _⟩,fun _ => rfl⟩
  cell := fold_skeleton _ _

theorem agree : Set.EqOn (into i a false).mor.g (into i a true).mor.g
    (skeleton a.val.base.X i) := fun _ h => touch _ _ _ _ h

open Interchange.Glue ThomGluing P202.Topology.CellularApproximation
open scoped unitInterval

def fork : Fork where
  A := TopCat.of ↥(skeleton X i)
  X := TopCat.of X
  Y := TopCat.of X
  i := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  j := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def leg (b : Bool) : TopCat.of X ⟶ TopCat.of (Point X i) :=
  TopCat.ofHom ⟨copy X i b,cont _ _ _⟩

theorem push : IsPushout (fork X i).i (fork X i).j (leg X i false) (leg X i true) := by
  apply pushOfDesc
  · exact TopCat.ext fun z => touch X i false true z.property
  · intro Z l r he
    let m : Point X i → Z := fun z => if z.side then r z.base else l z.base
    have hl (x : X) : m (copy X i false x) = l x := by simp [m,copy]
    have hr (x : X) : m (copy X i true x) = r x := by
      by_cases h : x ∈ skeleton X i
      · rw [touch X i true false h,hl]
        exact ConcreteCategory.congr_hom he ⟨x,h⟩
      simp [m,copy,h]
    have cm : Continuous m := by
      apply continuous_def.mpr
      intro U h b
      rw [← preimage_comp]
      cases b
      · rw [show m ∘ copy X i false = l.hom from funext hl]
        exact h.preimage l.hom.continuous
      · rw [show m ∘ copy X i true = r.hom from funext hr]
        exact h.preimage r.hom.continuous
    exact ⟨TopCat.ofHom ⟨m,cm⟩,TopCat.ext hl,TopCat.ext hr⟩
  · intro z
    have e := recover X i z
    cases h : z.side <;> rw [h] at e
    · exact .inl ⟨z.base,e⟩
    · exact .inr ⟨z.base,e⟩

theorem hep : HEP (fork X i).i := by
  have h (A : Subcomplex X) : HEP (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥A.carrier,X))) := by
    intro Z g f e
    exact HomotopyExtension.extendOverAllSkeleta A g f closureOpenCell attachmentPushout continuityTest e
  have t := h (withSkeletonLT (emptySubcomplex X) (i+1))
  have e : skeletonLT X (i+1) = skeleton X i := by
    simp only [skeletonLT,skeleton,Nat.lt_succ_iff,Int.ofNat_le]
  rw [withSkeletonLT_carrier,emptySubcomplex_carrier,empty_union,e] at t
  simpa [fork] using t

def collapse := (fork X i).collapse (push X i)

theorem weak_collapse : JointTopology.Homotopy.HPi.Spec.weakEquivalence (collapse X i).hom :=
  (JointFoundations.FND08.weak_iff _).mp ((fork X i).collapseWeak (push X i) (hep X i))

def coord : (fork X i).Cyl → X := fun z => (collapse X i z).base

theorem coord_edge (z : ↥(skeleton X i)) (t : I) :
    coord X i ((fork X i).edge z t) = z.val :=
  congrArg Point.base ((fork X i).project_edge (push X i) z t)

theorem coord_cont : Continuous (coord X i) :=
  (fold_cont X i).comp (collapse X i).hom.continuous

theorem pair_inj : Function.Injective (fun z : (fork X i).Cyl => (coord X i z,(fork X i).ht z)) := by
  intro z w eq
  obtain ⟨e,d⟩ := Prod.mk.inj eq
  cases z <;> cases w
  · exact congrArg _ e
  · exact (zero_ne_one d).elim
  · exact (by rename_i _ _ h _; exact (h d.symm).elim)
  · exact (zero_ne_one d.symm).elim
  · exact congrArg _ e
  · exact (by rename_i _ _ _ h; exact (h d.symm).elim)
  · rename_i _ _ h _ _
    exact (h d).elim
  · rename_i _ _ _ h _
    exact (h d).elim
  · rename_i x t _ _ y s _ _
    have : x = y := Subtype.ext e
    subst y
    change t = s at d
    subst s
    rfl

theorem cylHaus : T2Space (fork X i).Cyl :=
  T2Space.of_injective_continuous (pair_inj X i) ((coord_cont X i).prodMk (fork X i).ch)

def cyl : Base B :=
  let := cylHaus a.val.base.X i
  ⟨(fork a.val.base.X i).Cyl,a.val.base.f.comp ⟨_,coord_cont _ _⟩⟩

def down : ThomFunctorSpec.Over (cyl i a) (base i a) :=
  ⟨(collapse a.val.base.X i).hom,fun _ => rfl⟩

def left : ThomFunctorSpec.Over a.val.base (cyl i a) :=
  ⟨⟨Fork.Cyl.l (S := fork a.val.base.X i),(fork a.val.base.X i).cl⟩,fun _ => rfl⟩
def right : ThomFunctorSpec.Over a.val.base (cyl i a) :=
  ⟨⟨Fork.Cyl.r (S := fork a.val.base.X i),(fork a.val.base.X i).cr⟩,fun _ => rfl⟩

abbrev low := (layers a.val.base).stage ⟨i⟩
abbrev incl : ThomFunctorSpec.Over (low i a) a.val.base := (layers a.val.base).incl ⟨i⟩

def middle : ThomFunctorSpec.Over (parameter (low i a) I) (cyl i a) :=
  ⟨⟨fun p => (fork a.val.base.X i).edge p.2 p.1,
    (fork a.val.base.X i).ce.comp continuous_swap⟩,
    fun p => congrArg a.val.base.f (coord_edge _ _ p.2 p.1)⟩

def atTime (t : I) := (slice (low i a) I t).thenMap (middle i a)

theorem left_closed : IsClosedEmbedding (left i a).g := by
  refine ⟨Function.LeftInverse.isEmbedding (f := coord a.val.base.X i)
    (fun _ => rfl) (coord_cont _ _) (left i a).g.continuous,?_⟩
  have e : range (left i a).g = (fork a.val.base.X i).ht ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      exact ⟨coord _ _ z,pair_inj _ _ (Prod.ext rfl (Eq.symm h))⟩
  rw [e]
  exact isClosed_singleton.preimage (fork _ _).ch

theorem right_closed : IsClosedEmbedding (right i a).g := by
  refine ⟨Function.LeftInverse.isEmbedding (f := coord a.val.base.X i)
    (fun _ => rfl) (coord_cont _ _) (right i a).g.continuous,?_⟩
  have e : range (right i a).g = (fork a.val.base.X i).ht ⁻¹' {1} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      exact ⟨coord _ _ z,pair_inj _ _ (Prod.ext rfl (Eq.symm h))⟩
  rw [e]
  exact isClosed_singleton.preimage (fork _ _).ch

theorem middle_closed : IsClosedEmbedding (middle i a).g := by
  let S := fork a.val.base.X i
  let f : S.Cyl → I × a.val.base.X := fun z => (S.ht z,coord _ _ z)
  have cf : Continuous f := S.ch.prodMk (coord_cont _ _)
  have e : f ∘ (middle i a).g = Prod.map id (Subtype.val : ↥(skeleton a.val.base.X i) → _) := by
    funext z
    exact Prod.ext (S.height _ _) (coord_edge _ _ _ _)
  have h : IsClosedEmbedding (f ∘ (middle i a).g) := by
    rw [e]
    exact IsClosedEmbedding.id.prodMap (skeletonClosed a.val.base i).isClosedEmbedding_subtypeVal
  have inj : Function.Injective f := fun x y hxy =>
    pair_inj _ _ (Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy))
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (middle i a).g.continuous
    (fun _ _ k => h.injective (congrArg f k)) ?_
  intro s hs
  have t := (h.isClosedMap s hs).preimage cf
  rwa [Set.image_comp,Set.preimage_image_eq _ inj] at t

open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs ThomLevels
section
variable {A U W : BasedSpace.{0}}
/-- Extension of based maps on the ends along a pointed homotopy on the overlap. -/
structure Paste (f : BasedMap A U) (l r : BasedMap U W) (m : I → BasedMap A W) : Prop where
  cover : ∀ z : W, (∃ x, l x = z) ∨ (∃ x, r x = z) ∨ ∃ t x, m t x = z
  extend : ∀ (Y : BasedSpace.{0}) (g h : BasedMap U Y) (k : C(I × A,Y)),
    (∀ t, k (t,A.point) = Y.point) → (∀ x, k (0,x) = g (f x)) →
    (∀ x, k (1,x) = h (f x)) → ∃ v : BasedMap W Y,
      (∀ x, v (l x) = g x) ∧ (∀ x, v (r x) = h x) ∧ ∀ t x, v (m t x) = k (t,x)

abbrev paths (Y : BasedSpace.{0}) := based C(I,Y) (.const I Y.point)
def adj {Y : BasedSpace.{0}} (g : BasedMap (suspension U) Y) : BasedMap U (paths Y) where
  hom := (g.hom.comp ⟨_,(continuous_suspMk U).comp continuous_swap⟩).curry
  point_eq := by
    apply ContinuousMap.ext
    intro t
    change g (suspMk U t U.point) = Y.point
    rw [suspMk_eq_point (.inr (.inr rfl)),g.point_eq]

theorem Paste.susp {f : BasedMap A U} {l r : BasedMap U W} {m : I → BasedMap A W}
    (hp : Paste f l r m) :
    Paste (suspMap f) (suspMap l) (suspMap r) (fun t => suspMap (m t)) := by
  constructor
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨s,w⟩
    rcases hp.cover w with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · exact .inl ⟨suspMk U s x,rfl⟩
    · exact .inr (.inl ⟨suspMk U s x,rfl⟩)
    · exact .inr (.inr ⟨t,suspMk A s x,rfl⟩)
  intro Y g h k hk h0 h1
  let j : C((I × A) × I,Y) := ⟨fun z => k (z.1.1,suspMk A z.2 z.1.2),
    k.continuous.comp (continuous_fst.fst.prodMk
      ((continuous_suspMk A).comp (continuous_snd.prodMk continuous_fst.snd)))⟩
  obtain ⟨v,vl,vr,vm⟩ := hp.extend (paths Y) (adj g) (adj h) j.curry
    (fun t => ContinuousMap.ext fun s => by
      change k (t,suspMk A s A.point) = Y.point
      rw [suspMk_eq_point (.inr (.inr rfl)),hk])
    (fun x => ContinuousMap.ext fun s => h0 (suspMk A s x))
    (fun x => ContinuousMap.ext fun s => h1 (suspMk A s x))
  let d : C(I × W,Y) := (ContinuousMap.uncurry (show C(W,C(I,Y)) from v.hom)).comp
    ⟨Prod.swap,continuous_swap⟩
  have dl (s x) : d (s,l x) = g (suspMk U s x) := congrArg (fun f : C(I,Y) => f s) (vl x)
  have dr (s x) : d (s,r x) = h (suspMk U s x) := congrArg (fun f : C(I,Y) => f s) (vr x)
  have dm (s t x) : d (s,m t x) = k (t,suspMk A s x) := congrArg (fun f : C(I,Y) => f s) (vm t x)
  have endpt (p : I × W) (e : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = W.point) : d p = Y.point := by
    obtain ⟨s,w⟩ := p
    change s = 0 ∨ s = 1 ∨ w = W.point at e
    by_cases hw : w = W.point
    · subst w
      exact congrArg (fun f : C(I,Y) => f s) v.point_eq
    have eq (T : BasedSpace.{0}) (x : T) : suspMk T s x = (suspension T).point :=
      suspMk_eq_point (by tauto)
    rcases hp.cover w with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · rw [dl,eq,g.point_eq]
    · rw [dr,eq,h.point_eq]
    · rw [dm,eq,hk]
  exact ⟨suspDesc d endpt,fun z => Quot.inductionOn z (fun p => dl p.1 p.2),
    fun z => Quot.inductionOn z (fun p => dr p.1 p.2),
    fun t z => Quot.inductionOn z (fun p => dm p.1 t p.2)⟩
end
section
variable (A : Utower) (n : ℕ)

abbrev endLevel := level a.val.base A n
abbrev lowLevel := level (low i a) A n
abbrev cylLevel := level (cyl i a) A n

theorem hit {P Q : Base B} (u : ThomFunctorSpec.Over P Q)
    {f : BasedMap (level P A n) (level Q A n)} (hf : Acts u f)
    (x : P.X) (y : A.level n) (h : Supports Q A n (u.g x) y) :
    ∃ z, f z = ThomFunctorSpec.mk Q A n (u.g x) y h :=
  ⟨_, (hf x y ((supports_iff u x y).mp h)).choose_spec⟩

theorem covers {l r : BasedMap (endLevel a A n) (cylLevel i a A n)}
    {m : I → BasedMap (lowLevel i a A n) (cylLevel i a A n)}
    (hl : Acts (left i a) l) (hr : Acts (right i a) r)
    (hm : ∀ t, Acts (atTime i a t) (m t)) (z : cylLevel i a A n) :
    (∃ x, l x = z) ∨ (∃ x, r x = z) ∨ ∃ t x, m t x = z := by
  rcases levelCases z with rfl|⟨x,y,h,rfl⟩
  · exact .inl ⟨_,l.point_eq⟩
  change (fork a.val.base.X i).Cyl at x
  cases x with
  | l x => exact .inl (hit A n _ hl x y h)
  | r x => exact .inr (.inl (hit A n _ hr x y h))
  | m x t h0 h1 =>
    have e : (atTime i a t).g x = Fork.Cyl.m x t h0 h1 := by
      change (fork a.val.base.X i).edge x t = _
      simp [Fork.edge,h0,h1]
    right; right
    refine ⟨t,?_⟩
    revert h
    rw [← e]
    intro h
    exact hit A n _ (hm t) x y h

theorem cont_on_pieces {l r : BasedMap (endLevel a A n) (cylLevel i a A n)}
    {m : I → BasedMap (lowLevel i a A n) (cylLevel i a A n)}
    (hl : Acts (left i a) l) (hr : Acts (right i a) r)
    (hm : ∀ t, Acts (atTime i a t) (m t))
    {Y : BasedSpace.{0}} (v : cylLevel i a A n → Y)
    (cl : Continuous (v ∘ l)) (cr : Continuous (v ∘ r))
    (cm : Continuous (fun p : I × lowLevel i a A n => v (m p.1 p.2))) :
    Continuous v := by
  obtain ⟨w,hw⟩ := ThomFunctor.push (middle i a) A n
  obtain ⟨p,qp,pt,ep,_⟩ := parameterQuotient (low i a) A n I 0
  have eq (t : I) (z : lowLevel i a A n) : w (p (t,z)) = m t z := by
    rcases levelCases z with rfl|⟨x,y,h,rfl⟩
    · rw [pt,w.point_eq,(m t).point_eq]
    rw [ep,(hw (t,x) y h).choose_spec,(hm t x y h).choose_spec]
    rfl
  have cw : Continuous (v ∘ w) := by
    apply qp.continuous_iff.mpr
    exact cm.congr (fun z => congrArg v (eq z.1 z.2).symm)
  apply continuous_iff_isClosed.mpr
  intro S hs
  have e : v ⁻¹' S = l '' ((v ∘ l) ⁻¹' S) ∪ r '' ((v ∘ r) ⁻¹' S) ∪ w '' ((v ∘ w) ⁻¹' S) := by
    ext z
    constructor
    · intro h
      rcases covers i a A n hl hr hm z with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
      · exact .inl (.inl ⟨x,h,rfl⟩)
      · exact .inl (.inr ⟨x,h,rfl⟩)
      · exact .inr ⟨p (t,x),by change v (w _) ∈ S; rw [eq]; exact h,eq t x⟩
    · rintro ((⟨x,h,rfl⟩|⟨x,h,rfl⟩)|⟨x,h,rfl⟩) <;> exact h
  rw [e]
  exact (( (closedLevel (left_closed i a) hl (closedQuotient _ _ _)).isClosedMap _
    (hs.preimage cl)).union ((closedLevel (right_closed i a) hr (closedQuotient _ _ _)).isClosedMap _
    (hs.preimage cr))).union ((closedLevel (middle_closed i a) hw (closedQuotient _ _ _)).isClosedMap _
      (hs.preimage cw))

theorem level_paste {f : BasedMap (lowLevel i a A n) (endLevel a A n)}
    {l r : BasedMap (endLevel a A n) (cylLevel i a A n)}
    {m : I → BasedMap (lowLevel i a A n) (cylLevel i a A n)}
    (hf : Acts (incl i a) f) (hl : Acts (left i a) l) (hr : Acts (right i a) r)
    (hm : ∀ t, Acts (atTime i a t) (m t)) : Paste f l r m := by
  refine ⟨covers i a A n hl hr hm,?_⟩
  intro Y g h k kp k0 k1
  let aux (z : (fork a.val.base.X i).Cyl) (y : A.level n)
      (p : Supports (cyl i a) A n z y) : Y := by
    cases z with
    | l x => exact g (ThomFunctorSpec.mk a.val.base A n x y p)
    | r x => exact h (ThomFunctorSpec.mk a.val.base A n x y p)
    | m x t _ _ => exact k (t,ThomFunctorSpec.mk (low i a) A n x y p)
  let raw : Raw (cyl i a) A n → Y :=
    Sum.elim (fun z => aux z.val.1 z.val.2 z.property) (fun _ => Y.point)
  have inf (z) (hz : infinity (cyl i a) A n z) : raw z = Y.point := by
    rcases z with ⟨⟨x,y⟩,p⟩|z
    · change y = A.pt n at hz
      subst y
      change (fork a.val.base.X i).Cyl at x
      cases x with
      | l x =>
        exact (congrArg (fun s => g s) (q_pt (P := a.val.base) (A := A) (r := n)
          (z := .inl ⟨(x,A.pt n),p⟩) rfl)).trans g.point_eq
      | r x =>
        exact (congrArg (fun s => h s) (q_pt (P := a.val.base) (A := A) (r := n)
          (z := .inl ⟨(x,A.pt n),p⟩) rfl)).trans h.point_eq
      | m x t _ _ =>
        exact (congrArg (fun s => k (t,s)) (q_pt (P := low i a) (A := A) (r := n)
          (z := .inl ⟨(x,A.pt n),p⟩) rfl)).trans (kp t)
    · rfl
  let v : cylLevel i a A n → Y := Quot.lift raw
    (fun z w e => (inf z e.1).trans (inf w e.2).symm)
  have vl (x) : v (l x) = g x := by
    rcases levelCases x with rfl|⟨z,y,p,rfl⟩
    · rw [l.point_eq,g.point_eq]; rfl
    rw [(hl z y p).choose_spec]
    rfl
  have vr (x) : v (r x) = h x := by
    rcases levelCases x with rfl|⟨z,y,p,rfl⟩
    · rw [r.point_eq,h.point_eq]; rfl
    rw [(hr z y p).choose_spec]
    rfl
  have vm (t x) : v (m t x) = k (t,x) := by
    rcases levelCases x with rfl|⟨z,y,p,rfl⟩
    · rw [(m t).point_eq,kp]; rfl
    rw [(hm t z y p).choose_spec]
    generalize_proofs h'
    revert h'
    change ∀ p', v (ThomFunctorSpec.mk _ _ _ ((fork a.val.base.X i).edge z t) y p') = _
    unfold Fork.edge
    split
    · next ht => subst t; intro _; rw [k0,(hf z y p).choose_spec]; rfl
    split
    · next ht => subst t; intro _; rw [k1,(hf z y p).choose_spec]; rfl
    intro _
    rfl
  exact ⟨⟨⟨v,cont_on_pieces i a A n hl hr hm v (g.hom.continuous.congr fun x => (vl x).symm)
    (h.hom.continuous.congr fun x => (vr x).symm)
    (k.continuous.congr fun p => (vm p.1 p.2).symm)⟩,rfl⟩,vl,vr,vm⟩
end
section
variable {A U W A' U' W' : BasedSpace.{0}}

theorem Paste.transfer {f : BasedMap A U} {l r : BasedMap U W} {m : I → BasedMap A W}
    {f' : BasedMap A' U'} {l' r' : BasedMap U' W'} {m' : I → BasedMap A' W'}
    (ea : A' = A) (eu : U' = U) (ew : W' = W)
    (ef : HEq f' f) (el : HEq l' l) (er : HEq r' r) (em : ∀ t, HEq (m' t) (m t))
    (p : Paste f l r m) : Paste f' l' r' m' := by
  subst A' U' W'
  have := funext (fun t => eq_of_heq (em t))
  subst m'
  cases ef
  cases el
  cases er
  exact p
end

variable (M : Realization B)

theorem stage_paste (n : ℕ) : Paste ((M.map (incl i a)).hom.level n)
    ((M.map (left i a)).hom.level n) ((M.map (right i a)).hom.level n)
    (fun t => (M.map (atTime i a t)).hom.level n) := by
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  obtain ⟨f,fe,fo,hf⟩ := M.formula (incl i a) r
  obtain ⟨l,le,lo,hl⟩ := M.formula (left i a) r
  obtain ⟨v,ve,vo,hv⟩ := M.formula (right i a) r
  choose m me mo hm using fun t => M.formula (atTime i a t) r
  have p := level_paste i a M.A r (f := f) (l := l) (r := v) (m := m) hf hl hv hm
  rcases hr with rfl|rfl
  · exact Paste.transfer ((M.obj _).stages r).1 ((M.obj _).stages r).1
      ((M.obj _).stages r).1 fe le ve me p
  · exact Paste.transfer ((M.obj _).stages r).2.1 ((M.obj _).stages r).2.1
      ((M.obj _).stages r).2.1 fo lo vo mo p.susp

theorem cone_desc {A U W : Spectrum.{0}} (f : A ⟶ U) (l r : U ⟶ W) (m : I → (A ⟶ W))
    (hp : ∀ n, Paste (f.level n) (l.level n) (r.level n) (fun t => (m t).level n)) :
    ∃ d : W ⟶ mappingCofiber f, l ≫ d = cofiberInclusion f ∧
      ∀ n x, d.level n (r.level n x) = (mappingCofiber f |>.stage n).point := by
  choose v vl vr vm using fun n => (hp n).extend (mappingCone (f.level n))
    (coneInclusion (f.level n)) (BasedMap.const _ _) (coneCylinder (f.level n))
    (coneCylinder_point _) (coneCylinder_zero _) (coneCylinder_one _)
  have comm (n : ℕ) (t : I) (x : W.stage n) :
      v (n+1) (W.structureMap n (suspMk _ t x)) =
      (mappingCofiber f).structureMap n (suspMk _ t (v n x)) := by
    rcases (hp n).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨s,y,rfl⟩
    · rw [← l.commute,vl,vl]
      rfl
    · rw [← r.commute,vr,vr]
      change (mappingCofiber f |>.stage (n+1)).point =
        (mappingCofiber f).structureMap n (suspMk _ t (mappingCofiber f |>.stage n).point)
      rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
    · rw [← (m s).commute,vm,vm]
      rfl
  exact ⟨⟨v,comm⟩,SpectrumMap.ext vl,vr⟩

open StableConesSpec
theorem cone_map [Preadditive H] :
    ∃ d : M.T (cyl i a) ⟶ (seq M a.val).obj i,
      M.arrow (left i a) ≫ d = inc (layerCone M a.val.base) ⟨i⟩ ∧
      M.arrow (right i a) ≫ d = 0 := by
  let f := M.map (incl i a)
  let l := M.map (left i a)
  let r := M.map (right i a)
  obtain ⟨d,dl,dr⟩ := cone_desc f.hom l.hom r.hom
    (fun t => (M.map (atTime i a t)).hom) (stage_paste i a M)
  let k : (M.obj (cyl i a)).E ⟶ convenientMappingCofiber f := ⟨d ≫ reflection f⟩
  let z : (M.obj a.val.base).E ⟶ (M.obj (low i a)).E :=
    ⟨⟨fun n => BasedMap.const _ _,fun n t x => by
      change _ = (M.obj (low i a)).E.obj.structureMap n (suspMk _ t ((M.obj (low i a)).E.obj.stage n).point)
      rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
      rfl⟩⟩
  have hl : l ≫ k = convenientCofiberInclusion f := by
    apply ObjectProperty.hom_ext _
    change l.hom ≫ d ≫ reflection f = cofiberInclusion f.hom ≫ reflection f
    rw [← Category.assoc,dl]
  have hr : r ≫ k = z ≫ f ≫ convenientCofiberInclusion f := by
    apply ObjectProperty.hom_ext _
    change r.hom ≫ d ≫ reflection f =
      z.hom ≫ f.hom ≫ cofiberInclusion f.hom ≫ reflection f
    simp only [← Category.assoc]
    apply congrArg (fun g => g ≫ reflection f)
    apply SpectrumMap.ext
    intro n x
    change d.level n (r.hom.level n x) = coneInclusion _ (f.hom.level n ((M.obj (low i a)).E.obj.stage n).point)
    rw [dr,BasedMap.point_eq]
    rfl
  refine ⟨L.map k,?_,?_⟩
  · change L.map l ≫ L.map k = L.map (convenientCofiberInclusion f)
    rw [← L.map_comp,hl]
  · change L.map r ≫ L.map k = 0
    rw [← L.map_comp,hr,L.map_comp,L.map_comp]
    have h : L.map f ≫ L.map (convenientCofiberInclusion f) = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H) f).1 _).1 _).mpr
        ⟨𝟙 _,Category.comp_id _⟩
    rw [h,comp_zero]

/-- The stable map to the relative Thom spectrum is the inclusion on
the first copy and zero on the second. -/
theorem layer_split [Preadditive H] (w : M.Invariance) : LayerSplit M a i := by
  have iso : IsIso (M.arrow (down i a)) := w _ (weak_collapse a.val.base.X i)
  obtain ⟨d,dl,dr⟩ := cone_map i a M
  have l : M.arrow (into i a false).mor = M.arrow (left i a) ≫ M.arrow (down i a) := by
    rw [← arrowThen]
    rfl
  have r : M.arrow (into i a true).mor = M.arrow (right i a) ≫ M.arrow (down i a) := by
    rw [← arrowThen]
    rfl
  refine ⟨vertex i a,into i a false,into i a true,agree i a,inv (M.arrow (down i a)) ≫ d,?_⟩
  rw [l,r,Preadditive.sub_comp,Category.assoc,Category.assoc,IsIso.hom_inv_id_assoc,dl,dr,sub_zero]

end Double
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs

variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
variable (x : ∀ i : ℕ, Values M (connectedFamily B) i)
  (hx : ∀ i, Coherent M (connectedFamily B) (x i) ∧ Lifts M F w (connectedFamily B) (x i))
variable {i j : ℕ} {a b : Vertex B}

include hx in
theorem square_zero (a : Vertex B) :
    defect M F w a.val.base ≫ defect M F w a.val.base = 0 :=
  square_zero_of_splits F M w x hx a (fun i => Double.layer_split i a M w)

theorem projected_layer (w : M.Invariance) {q : Entry M a i} (h : i ≤ j)
    (hq : q ∈ projected M (connectedFamily B) a h) :
    ∃ t : (seq M a.val).obj i ⟶ M.T ((layers a.val.base).stage ⟨i⟩),
      t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = q := by
  obtain ⟨b,u,v,e,d,sp⟩ := Double.layer_split i a M w
  exact through_layer M h hq u v e d sp

include hx in
/-- All the lifts at a given vertex factor through the same coproduct
of its skeleta. The factor maps themselves can be chosen independently. -/
theorem factor_lifts (a : Vertex B) :
    ∃ (Y : H) (b : ∀ i : Filtration.Index, M.T ((layers a.val.base).stage i) ⟶ Y)
      (π : Y ⟶ M.T a.val.base),
      Nonempty (IsColimit (Cofan.mk _ b)) ∧
      (∀ i, b i ≫ π = M.arrow ((layers a.val.base).incl i)) ∧
      ∀ j : ℕ, ∃ u : (seq M a.val).obj j ⟶ Y, u ≫ π = x j a := by
  obtain ⟨U,V,f,_,b,t,_,hb,_,hf⟩ := (layers a.val.base).telescope M
  let k := L.map (convenientCofiberInclusion f)
  let d := L.map (convenientBoundary f)
  have kd : k ≫ d = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H) f).2.1 _).1 d).mpr
      ⟨𝟙 _,Category.comp_id _⟩
  have he (i : Filtration.Index) : b i ≫ k ≫ t.hom = M.arrow ((layers a.val.base).incl i) := hf i
  have zero := postcompose_zero F M w x hx a (fun i => Double.layer_split i a M w)
    (t.inv ≫ d) (fun i => by rw [← he,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,kd,comp_zero])
  refine ⟨L.obj V,b,k ≫ t.hom,hb,he,?_⟩
  intro j
  obtain ⟨u,hu⟩ := (((Triangles.exactness (inferInstance : Preadditive H) f).2.1
    ((seq M a.val).obj j)).2 (x j a ≫ t.inv)).mp (by change (x j a ≫ t.inv) ≫ d = 0; rw [Category.assoc]; exact zero j)
  change u ≫ k = x j a ≫ t.inv at hu
  exact ⟨u,by rw [← Category.assoc,hu,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

def quotientDefect (a : Vertex B) (i : ℕ) :
    (seq M a.val).obj i ⟶ (seq M a.val).obj i :=
  x i a ≫ inc (layerCone M a.val.base) ⟨i⟩

include hx in
theorem quotient_natural (u : Arrow a.val b.val) (i : ℕ) :
    quotientDefect M x a i ≫ coneMap M u i =
    coneMap M u i ≫ quotientDefect M x b i := by
  unfold quotientDefect
  rw [Category.assoc,cone_inc,← Category.assoc,(hx i).1 a b u,Category.assoc]

include hx in
theorem quotient_advance (a : Vertex B) (h : i ≤ j) :
    quotientDefect M x a i ≫ (seq M a.val).map (homOfLE h) =
    (seq M a.val).map (homOfLE h) ≫ quotientDefect M x a j := by
  obtain ⟨c,n⟩ := blockDiff_spec F M w x hx h
  have ph : blockDiff M x h a ∈ projected M (connectedFamily B) a (le_refl i) := by
    refine ⟨_,c,n,?_⟩
    simp [restrict]
  obtain ⟨t,ht⟩ := projected_layer M w _ ph
  have z : blockDiff M x h a ≫ inc (layerCone M a.val.base) ⟨i⟩ = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 _).2 _).mpr ⟨t,ht⟩
  have zz : blockDiff M x h a ≫ inc (layerCone M a.val.base) ⟨j⟩ = 0 := by
    rw [← seq_inc M a.val h,← Category.assoc,z,zero_comp]
  rw [blockDiff,Pi.sub_apply,Preadditive.sub_comp,sub_eq_zero,restrict,Category.assoc] at zz
  unfold quotientDefect
  rw [Category.assoc,seq_inc]
  exact zz

theorem difference_lift (u v : Arrow a.val b.val)
    (e : Set.EqOn u.mor.g v.mor.g (skeleton a.val.base.X i)) :
    ∃ g : (seq M a.val).obj i ⟶ M.T b.val.base,
      g ≫ inc (layerCone M b.val.base) ⟨i⟩ = coneMap M u i - coneMap M v i := by
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M b.val.base).ι.app ⟨i⟩)).2.1 ((seq M a.val).obj i)).2 _).mp
  have he (r : Arrow a.val b.val) :
      coneMap M r i ≫ bd (layerCone M b.val.base) ⟨i⟩ =
        bd (layerCone M a.val.base) ⟨i⟩ ≫ suspLayerMap M r.mor r.cell ⟨i⟩ :=
    (induced_bd (layerCone M a.val.base) (layerCone M b.val.base)
      (fun n => M.map (onLayer r.mor r.cell n)) (M.map r.mor)
      (layer_square M r.mor r.cell) ⟨i⟩).symm
  have layerEq : onLayer u.mor u.cell ⟨i⟩ = onLayer v.mor v.cell ⟨i⟩ :=
    overExt fun z => Subtype.ext (e z.property)
  change (coneMap M u i - coneMap M v i) ≫ bd (layerCone M b.val.base) ⟨i⟩ = 0
  rw [Preadditive.sub_comp,he,he]
  unfold suspLayerMap
  rw [layerEq,sub_self]

include hx in
theorem difference_formula (u v : Arrow a.val b.val)
    (g : (seq M a.val).obj i ⟶ M.T b.val.base)
    (h : g ≫ inc (layerCone M b.val.base) ⟨i⟩ = coneMap M u i - coneMap M v i) :
    x i a ≫ (M.arrow u.mor - M.arrow v.mor) = g ≫ defect M F w b.val.base := by
  have e : inc (layerCone M b.val.base) ⟨i⟩ ≫ x i b = defect M F w b.val.base := (hx i).2 b
  rw [← e,← Category.assoc,h,Preadditive.sub_comp,Preadditive.comp_sub,
    (hx i).1 a b u,(hx i).1 a b v]

include w in
theorem quotient_formula (a : Vertex B) (i : ℕ) :
    ∃ (b : Vertex B) (g : (seq M a.val).obj i ⟶ M.T b.val.base)
      (d : M.T b.val.base ⟶ (seq M a.val).obj i),
      ∀ (F' : BottSystem B) (w' : M.Invariance)
        (z : ∀ j : ℕ, Values M (connectedFamily B) j),
        (∀ j, Coherent M (connectedFamily B) (z j) ∧ Lifts M F' w' (connectedFamily B) (z j)) →
        quotientDefect M z a i = g ≫ defect M F' w' b.val.base ≫ d := by
  obtain ⟨b,u,v,e,d,sp⟩ := Double.layer_split i a M w
  obtain ⟨g,hg⟩ := difference_lift M (a := a) (b := b) u v e
  refine ⟨b,g,d,?_⟩
  intro F' w' z hz
  rw [quotientDefect,← sp,← Category.assoc,difference_formula F' M w' z hz u v g hg,Category.assoc]

include hx in
theorem quotient_independent (a : Vertex B) (i : ℕ)
    (z : ∀ j : ℕ, Values M (connectedFamily B) j)
    (hz : ∀ j, Coherent M (connectedFamily B) (z j) ∧ Lifts M F w (connectedFamily B) (z j)) :
    quotientDefect M x a i = quotientDefect M z a i := by
  obtain ⟨_,_,_,eq⟩ := quotient_formula M w a i
  exact (eq F w x hx).trans (eq F w z hz).symm

include hx in
theorem quotient_square_zero (a : Vertex B) (i : ℕ) :
    quotientDefect M x a i ≫ quotientDefect M x a i = 0 := by
  have e : inc (layerCone M a.val.base) ⟨i⟩ ≫ x i a = defect M F w a.val.base := (hx i).2 a
  have h (j : ℕ) :
      M.arrow ((layers a.val.base).incl ⟨j⟩) ≫ defect M F w a.val.base = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨j⟩)).1 _).1 _).mpr ⟨x j a,(hx j).2 a⟩
  have hz := postcompose_zero F M w x hx a (fun j => Double.layer_split j a M w)
    (defect M F w a.val.base) h i
  unfold quotientDefect
  rw [Category.assoc,← Category.assoc (inc _ _),e,← Category.assoc,hz,zero_comp]


theorem cone_bd (u : Arrow a.val b.val) (i : ℕ) :
    coneMap M u i ≫ bd (layerCone M b.val.base) ⟨i⟩ =
      bd (layerCone M a.val.base) ⟨i⟩ ≫ suspLayerMap M u.mor u.cell ⟨i⟩ :=
  (induced_bd (layerCone M a.val.base) (layerCone M b.val.base)
    (fun n => M.map (onLayer u.mor u.cell n)) (M.map u.mor)
    (layer_square M u.mor u.cell) ⟨i⟩).symm

theorem boundaryRange_mono (a : Vertex B) (h : i ≤ j) {k} (e : j ≤ k) :
    boundaryRange M a (h.trans e) ≤ boundaryRange M a h := by
  induction k,e using Nat.le_induction with
  | base => exact le_rfl
  | succ k ek ih =>
    apply le_trans _ ih
    intro q hq b
    obtain ⟨t,ht⟩ := hq b
    refine ⟨(suspLayers M b.val.base).map (TelescopeSpec.step ⟨k⟩) ≫ t,fun u => ?_⟩
    rw [ht u,show homOfLE (h.trans (Nat.le.step ek)) =
      homOfLE (h.trans ek) ≫ homOfLE (Nat.le_succ k) from Subsingleton.elim _ _,
      Functor.map_comp,Category.assoc]
    apply congrArg (fun y => (seq M a.val).map (homOfLE (h.trans ek)) ≫ y)
    have adv : advance (layerCone M b.val.base) ⟨k⟩ ≫ bd (layerCone M b.val.base) ⟨k+1⟩ =
        bd (layerCone M b.val.base) ⟨k⟩ ≫ (suspLayers M b.val.base).map (TelescopeSpec.step ⟨k⟩) :=
      (advance_spec _ _).2
    rw [← Category.assoc (bd _ _),← cone_bd M (a := a) (b := b),← Category.assoc,
      ← Category.assoc,← seq_comm,Category.assoc,Category.assoc,seq_step,← Category.assoc (advance _ _),
      adv,Category.assoc,← Category.assoc (bd (layerCone M a.val.base) _),
      ← cone_bd M (a := a) (b := b),Category.assoc]

theorem boundaryRange_zero (w : M.Invariance) (h : i ≤ j) {q : Entry M a i}
    (hq : q ∈ boundaryRange M a h) :
    q ≫ inc (layerCone M a.val.base) ⟨i⟩ = 0 := by
  obtain ⟨b,u,v,e,d,sp⟩ := Double.layer_split i a M w
  obtain ⟨t,ht⟩ := boundaryRange_mono M a (le_refl i) h hq b
  have layerEq : onLayer u.mor u.cell ⟨i⟩ = onLayer v.mor v.cell ⟨i⟩ :=
    overExt fun z => Subtype.ext (e z.property)
  rw [← sp,← Category.assoc,Preadditive.comp_sub,ht u,ht v]
  unfold suspLayerMap
  rw [layerEq,sub_self,zero_comp]

section
variable {E : H} {n : ℕ} (h : i ≤ j) (p : Fin n → (E ⟶ (seq M a.val).obj i))
  (u : Fin n → Arrow a.val b.val)

def rightKernel {S T : H} (E : H) (g : S ⟶ T) : Submodule ℤ (E ⟶ S) where
  carrier := {r | r ≫ g = 0}
  zero_mem' := zero_comp
  add_mem' := by
    intro q r hq hr
    change (q + r) ≫ g = 0
    rw [Preadditive.add_comp,show q ≫ g = 0 from hq,show r ≫ g = 0 from hr,add_zero]
  smul_mem' := by
    intro m q hq
    exact (Preadditive.zsmul_comp _ _ _).trans (by rw [show q ≫ g = 0 from hq,smul_zero])

def intersectionImage :=
  leftImage (evaluateLayers M h p u) (M.T b.val.base) ⊓
    rightKernel E (inc (layerCone M b.val.base) ⟨i⟩)

include w in
theorem evaluate_intersection {q : Entry M a i} (hq : q ∈ boundaryRange M a h) :
    evaluateArrows M p u q ∈ intersectionImage M h p u := by
  refine ⟨evaluate_mem M h p u hq,?_⟩
  change (∑ l, p l ≫ q ≫ M.arrow (u l).mor) ≫ inc (layerCone M b.val.base) ⟨i⟩ = 0
  rw [Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro l _
  rw [Category.assoc,Category.assoc,← cone_inc M (u l),← Category.assoc q,
    boundaryRange_zero M w h hq,zero_comp,comp_zero]

include w in
theorem artinian_of_intersection
    (detect : Set.InjOn (evaluateArrows M p u) (boundaryRange M a h))
    (small : IsArtinian ℤ (intersectionImage M h p u)) :
    IsArtinian ℤ (boundaryRange M a h) := by
  let g := ((evaluateArrows M p u).comp (boundaryRange M a h).subtype).codRestrict
    (intersectionImage M h p u) (fun q => evaluate_intersection M w h p u q.property)
  apply isArtinian_of_injective g
  intro q r he
  exact Subtype.ext (detect q.property r.property (congrArg Subtype.val he))
end

include hx in
theorem large_intersections (bad : ¬ Correction M x) :
    ∃ a : Vertex B, ∃ i : ℕ, ∀ j (h : i ≤ j) (b : Vertex B) (E : H) (n : ℕ)
      (p : Fin n → (E ⟶ (seq M a.val).obj i)) (u : Fin n → Arrow a.val b.val),
      Set.InjOn (evaluateArrows M p u) (boundaryRange M a h) →
      ¬ IsArtinian ℤ (intersectionImage M h p u) := by
  have failure := mt (correction_of_artinian F M w x hx) bad
  push Not at failure
  obtain ⟨a,i,hi⟩ := failure
  exact ⟨a,i,fun j h b E n p u detect small =>
    hi j h (artinian_of_intersection M w h p u detect small)⟩

/-- A value obtainable from every future stage, with no compatibility
required between the witnesses at different stages. -/
def persistent (a : Vertex B) (i : ℕ) : Set (Entry M a i) :=
  {q | ∀ j (h : i ≤ j), q ∈ projected M (connectedFamily B) a h}

theorem realized_diff {p : Entry M a i} {q : Entry M a j} (h : i ≤ j)
    (hp : Realized M F w (connectedFamily B) a i p)
    (hq : Realized M F w (connectedFamily B) a j q) :
    p - (seq M a.val).map (homOfLE h) ≫ q ∈ persistent M a i := by
  intro k hk
  let l := max j k
  have e : j ≤ l := le_max_left _ _
  obtain ⟨v,cv,lv,rfl⟩ := hp l (h.trans e)
  obtain ⟨z,cz,lz,rfl⟩ := hq l e
  apply projected_mono M (connectedFamily B) a hk (show k ≤ l from le_max_right _ _)
  refine ⟨v-z,?_,?_,?_⟩
  · intro b c u
    simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cv b c u,cz b c u]
  · intro b
    rw [Pi.sub_apply,Preadditive.comp_sub,lv b,lz b,sub_self]
  · change _ = _ - restrict M (connectedFamily B) h (restrict M (connectedFamily B) e z) a
    rw [restrict_twice]
    simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]

theorem persistent_restrict {q : Entry M a j} (h : i ≤ j)
    (hq : q ∈ persistent M a j) :
    (seq M a.val).map (homOfLE h) ≫ q ∈ persistent M a i := by
  intro k hk
  obtain ⟨v,cv,nv,rfl⟩ := hq (max j k) (le_max_left _ _)
  apply projected_mono M (connectedFamily B) a hk (le_max_right j k)
  exact ⟨v,cv,nv,(congrFun (restrict_twice M (connectedFamily B) h (le_max_left j k) v) a).symm⟩

open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
theorem compact_dies (a : Vertex B) (i : ℕ)
    (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M a.val).obj i) :
    ∃ j, ∃ h : i ≤ j, f ≫ (seq M a.val).map (homOfLE h) = 0 := by
  let c := layerCone M a.val.base
  have hz : (f ≫ bd c ⟨i⟩) ≫ ((suspensionFunctor ⋙ L).mapCocone c).ι.app ⟨i⟩ = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H) (c.ι.app ⟨i⟩)).2.2 A).2 _).mpr ⟨f,rfl⟩
  obtain ⟨k,h,hk⟩ := (Telescope.compactMaps _ _ (suspended M (layers a.val.base)) A ha).2 ⟨i⟩ _ hz
  let down : Filtration.Index ⥤ ℕ :=
    (show Monotone (ULift.down : Filtration.Index → ℕ) from fun _ _ le => le).functor
  have hd : (seq M a.val).map (homOfLE (show i ≤ k.down from h)) ≫ bd c k =
      bd c ⟨i⟩ ≫ (suspLayers M a.val.base).map (homOfLE h) :=
    Telescope.natural (F := down ⋙ seq M a.val) (G := suspLayers M a.val.base) (bd c)
      (fun n => by
        change (seq M a.val).map (homOfLE (Nat.le_succ n.down)) ≫ _ = _
        rw [seq_step]
        exact (advance_spec c n).2) (homOfLE h)
  let r := (seq M a.val).map (homOfLE (show i ≤ k.down from h))
  have hf : (f ≫ r) ≫ bd c k = 0 := by
    unfold r
    rw [Category.assoc,hd,← Category.assoc]
    exact hk
  obtain ⟨g,hg⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app k)).2.1 A).2 _).mp hf
  obtain ⟨j,v,hv⟩ := (Telescope.compactMaps _ _ ((layers a.val.base).telescope M) A ha).1 g
  let l := max k j
  let e : k.down ≤ l.down := le_max_left k j
  let d : j ⟶ l := homOfLE (le_max_right _ _)
  refine ⟨l.down,(show i ≤ k.down from h).trans e,?_⟩
  rw [Subsingleton.elim (homOfLE _) (homOfLE (show i ≤ k.down from h) ≫ homOfLE e),
    Functor.map_comp,← Category.assoc]
  change g ≫ inc c ⟨k.down⟩ = f ≫ r at hg
  change (f ≫ r) ≫ _ = _
  rw [← hg,Category.assoc,seq_inc,← hv]
  change (v ≫ (L.mapCocone c).ι.app j) ≫ inc c l = 0
  rw [← (L.mapCocone c).w d,← Category.assoc]
  exact (((Triangles.exactness (inferInstance : Preadditive H) (c.ι.app l)).1 A).2 _).mpr
    ⟨v ≫ ((layers a.val.base).diagram M ⋙ L).map d,rfl⟩

theorem persistent_phantom {q : Entry M a i} (hq : q ∈ persistent M a i)
    (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M a.val).obj i) :
    f ≫ q = 0 := by
  obtain ⟨j,h,hf⟩ := compact_dies M a i A ha f
  obtain ⟨v,_,_,rfl⟩ := hq j h
  change f ≫ (seq M a.val).map (homOfLE h) ≫ v a = 0
  rw [← Category.assoc,hf,zero_comp]

def futureImage (a : Vertex B) (h : i ≤ j) : Set (Entry M a i) :=
  (fun q => (seq M a.val).map (homOfLE h) ≫ q) '' persistent M a j

theorem futureImage_sub (a : Vertex B) (h : i ≤ j) :
    futureImage M a h ⊆ persistent M a i := by
  rintro _ ⟨q,hq,rfl⟩
  exact persistent_restrict M h hq

theorem persistent_escape (a : Vertex B) (bad : defect M F w (connectedFamily B a).base ≠ 0)
    (real : ∀ i, ∃ p, Realized M F w (connectedFamily B) a i p) :
    ∃ i, ∀ j (h : i ≤ j), (futureImage M a h).Infinite := by
  choose p hp using real
  choose z cz lz ez using fun i => hp i i (le_refl i)
  have ze (i) : z i a = p i := by simpa [restrict] using ez i
  let U := Ultrafilter.of (atTop : Filter ℕ)
  by_contra! fin
  apply bad
  suffices Confined M z U a (𝟙 _) by
    simpa only [Category.comp_id] using
      confined_kills F M w z (fun i => ⟨cz i,lz i⟩) U a (𝟙 _) this
  intro i
  obtain ⟨j,h,hf⟩ := fin i
  let s := fun q : ((seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B a).base) => blockDiff M z h a + q
  refine ⟨s '' futureImage M a h,hf.image s,?_⟩
  filter_upwards [(eventually_ge_atTop j).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))]
    with k e
  have hd : blockDiff M z e a ∈ persistent M a j := by
    simp only [blockDiff,Pi.sub_apply,restrict,ze]
    exact realized_diff F M w e (hp j) (hp k)
  refine ⟨h.trans e,_,⟨_,hd,rfl⟩,?_⟩
  simp only [connectedFamily,s,blockDiff,Pi.sub_apply,restrict,Category.comp_id,Preadditive.comp_sub,
    ← Category.assoc,← Functor.map_comp]
  rw [Subsingleton.elim (homOfLE h ≫ homOfLE e) (homOfLE (h.trans e))]
  exact sub_add_sub_cancel _ _ _

/-- These cosets are nested and the displayed differences give their centers. -/
def residues (a : Vertex B) (h : i ≤ j) : Set ((seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B a).base) :=
  {q | blockDiff M x h a - q ∈ projected M (connectedFamily B) a h}

include hx in
theorem residues_iff (a : Vertex B) (h : i ≤ j)
    (q : (seq M (connectedFamily B a)).obj i ⟶ M.T (connectedFamily B a).base) :
    q ∈ residues M x a h ↔
    ∃ z : Values M (connectedFamily B) j, Coherent M (connectedFamily B) z ∧
      Lifts M F w (connectedFamily B) z ∧ restrict M (connectedFamily B) h z a = x i a - q := by
  constructor
  · rintro ⟨v,cv,nv,hv⟩
    refine ⟨v + x j,?_,?_,?_⟩
    · intro b c u
      simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cv b c u,(hx j).1 b c u]
    · intro b
      rw [Pi.add_apply,Preadditive.comp_add,nv b,(hx j).2 b,zero_add]
    · rw [blockDiff,Pi.sub_apply] at hv
      simp only [restrict,Pi.add_apply,Preadditive.comp_add] at hv ⊢
      rw [hv]
      abel
  · rintro ⟨z,cz,lz,hz⟩
    refine ⟨z - x j,?_,?_,?_⟩
    · intro b c u
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cz b c u,(hx j).1 b c u]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,lz b,(hx j).2 b,sub_self]
    · rw [blockDiff,Pi.sub_apply]
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub] at hz ⊢
      rw [hz]
      abel

include hx in
theorem residues_nested (a : Vertex B) (h : i ≤ j) {k} (e : j ≤ k) :
    residues M x a (h.trans e) ⊆ residues M x a h := by
  intro q hq
  obtain ⟨z,cz,lz,hz⟩ := (residues_iff F M w x hx a _ q).mp hq
  exact (residues_iff F M w x hx a h q).mpr ⟨_,restrict_coherent M _ e cz,
    restrict_lifts M F w _ e lz,(congrFun (restrict_twice M _ h e z) a).trans hz⟩

include hx in
theorem residues_center (a : Vertex B) (h : i ≤ j) :
    blockDiff M x h a ∈ residues M x a h := by
  apply (residues_iff F M w x hx a h _).mpr
  exact ⟨x j,(hx j).1,(hx j).2,by rw [blockDiff,Pi.sub_apply,sub_sub_cancel]⟩

include hx in
theorem obstruction_alternative (bad : ¬ Correction M x) :
    ∃ a : Vertex B, defect M F w (connectedFamily B a).base ≠ 0 ∧
      ((∃ i, ¬ ∃ q, ∀ j (h : i ≤ j), q ∈ residues M x a h) ∨
        (∃ i, ∀ j (h : i ≤ j), (futureImage M a h).Infinite)) := by
  obtain ⟨a,ha⟩ := not_forall.mp (mt (correction_iff F M w x hx).mpr bad)
  refine ⟨a,ha,?_⟩
  by_cases r : ∀ i, ∃ q, ∀ j (h : i ≤ j), q ∈ residues M x a h
  · right
    apply persistent_escape F M w a ha
    intro i
    obtain ⟨q,hq⟩ := r i
    exact ⟨x i a - q,fun j h => (residues_iff F M w x hx a h q).mp (hq j h)⟩
  · exact Or.inl (not_forall.mp r)

include hx in
theorem residues_compact (a : Vertex B) (i : ℕ)
    (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M (connectedFamily B a)).obj i) :
    ∃ j, ∃ h : i ≤ j, ∀ q ∈ residues M x a h, f ≫ q = f ≫ x i a := by
  obtain ⟨j,h,hf⟩ := compact_dies M a i A ha f
  refine ⟨j,h,fun q hq => ?_⟩
  obtain ⟨z,_,_,hz⟩ := (residues_iff F M w x hx a h q).mp hq
  apply Eq.symm
  rw [← sub_eq_zero,← Preadditive.comp_sub,← hz,restrict,← Category.assoc]
  change f ≫ (seq M (connectedFamily B a)).map (homOfLE h) = 0 at hf
  rw [hf,zero_comp]

include hx in
/-- The tests may use unrelated vertices and different stages. A single
coherent null tuple at j works for the entire finite set of tests. -/
theorem finite_probe_approximation (j : ℕ) {ι : Type*} [Finite ι]
    (a : ι → Vertex B) (n : ι → ℕ) (h : ∀ t, n t ≤ j)
    (A : ι → H) (ha : ∀ t, CompactSpec.Compact (A t))
    (f : ∀ t, A t ⟶ (seq M (connectedFamily B (a t))).obj (n t)) :
    ∃ z : Values M (connectedFamily B) j, Coherent M (connectedFamily B) z ∧
      Null M (connectedFamily B) z ∧ ∀ t,
        f t ≫ restrict M (connectedFamily B) (h t) z (a t) =
        f t ≫ restrict M (connectedFamily B) (h t) (x j) (a t) := by
  have ev (t : ι) : ∀ᶠ k in atTop, ∀ e : j ≤ k,
      f t ≫ restrict M (connectedFamily B) (h t) (blockDiff M x e) (a t) =
      f t ≫ restrict M (connectedFamily B) (h t) (x j) (a t) := by
    obtain ⟨l,d,hd⟩ := residues_compact F M w x hx (a t) j (A t) (ha t)
      (f t ≫ (seq M (connectedFamily B (a t))).map (homOfLE (h t)))
    filter_upwards [eventually_ge_atTop l] with k ek e
    unfold restrict
    rw [← Category.assoc,← Category.assoc]
    exact hd _ (residues_nested F M w x hx (a t) d ek (residues_center F M w x hx (a t) e))
  obtain ⟨k,e,ok⟩ := ((eventually_ge_atTop j).and (eventually_all.mpr ev)).exists
  exact ⟨_,(blockDiff_spec F M w x hx e).1,(blockDiff_spec F M w x hx e).2,fun t => ok t e⟩

include hx in
theorem quotient_phantom (a : Vertex B) (i : ℕ) (A : H) (ha : CompactSpec.Compact A)
    (f : A ⟶ (seq M a.val).obj i) : f ≫ quotientDefect M x a i = 0 := by
  obtain ⟨j,h,hf⟩ := residues_compact F M w x hx a i A ha f
  have eq := hf _ (residues_center F M w x hx a h)
  obtain ⟨c,n⟩ := blockDiff_spec F M w x hx h
  have ph : blockDiff M x h a ∈ boundaryRange M a (le_refl i) := by
    apply proj_boundary M (le_refl i)
    refine ⟨_,c,n,?_⟩
    simp [restrict]
  unfold quotientDefect
  rw [← Category.assoc,← eq,Category.assoc,boundaryRange_zero M w _ ph,comp_zero]

namespace Layers

variable {V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]

def Stationary (A : ℕ → Submodule ℤ V) : Prop :=
  ∃ n, ∀ m, n ≤ m → A n ≤ A m

omit [Preadditive H] in
theorem stationary_map_kernel (A : ℕ → Submodule ℤ V) (anti : Antitone A) (f : V →ₗ[ℤ] W)
    (im : Stationary fun n => (A n).map f)
    (ker : Stationary fun n => A n ⊓ LinearMap.ker f) : Stationary A := by
  obtain ⟨i,hi⟩ := im
  obtain ⟨j,hj⟩ := ker
  refine ⟨max i j,fun m hm v hv => ?_⟩
  obtain ⟨u,hu,he⟩ := hi m (le_trans (le_max_left _ _) hm)
    (show f v ∈ (A i).map f from ⟨v,anti (le_max_left _ _) hv,rfl⟩)
  have h : v-u ∈ A j ⊓ LinearMap.ker f :=
    ⟨(A j).sub_mem (anti (le_max_right _ _) hv) (anti (by omega : j ≤ m) hu),
      LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  simpa only [sub_add_cancel] using (A m).add_mem (hj m (by omega) h).1 hu

def images (a : Vertex B) (i j : ℕ) : Submodule ℤ (Entry M a i) :=
  (imageInside M a (le_refl i) (le_max_left i j)).map (boundaryRange M a (le_refl i)).subtype

theorem images_mem {q : Entry M a i} :
    q ∈ images M a i j ↔ q ∈ projected M (connectedFamily B) a (le_max_left i j) := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht
  · intro h
    exact ⟨⟨q,proj_boundary M _ (projected_mono M (connectedFamily B) a (le_refl i)
      (le_max_left i j) h)⟩,h,rfl⟩

theorem images_anti (a : Vertex B) (i : ℕ) : Antitone (images M a i) := by
  intro j k e q h
  exact (images_mem M).mpr (projected_mono M (connectedFamily B) a (le_max_left i j)
    (max_le_max_left i e) ((images_mem M).mp h))

def pre {R S T : H} (u : R ⟶ S) : (S ⟶ T) →ₗ[ℤ] (R ⟶ T) where
  toFun v := u ≫ v
  map_add' := by intros; rw [Preadditive.comp_add]
  map_smul' := by intros; simp only [RingHom.id_apply,Preadditive.comp_zsmul]

def post {R S T : H} (u : S ⟶ T) : (R ⟶ S) →ₗ[ℤ] (R ⟶ T) where
  toFun v := v ≫ u
  map_add' := by intros; rw [Preadditive.add_comp]
  map_smul' := by intros; simp only [RingHom.id_apply,Preadditive.zsmul_comp]

def tailObj (a : Vertex B) : ℕ → H
  | 0 => M.T a.val.base
  | n+1 => (seq M a.val).obj n

def quotient (a : Vertex B) : ∀ n, M.T a.val.base ⟶ tailObj M a n
  | 0 => 𝟙 _
  | n+1 => inc (layerCone M a.val.base) ⟨n⟩

def step (a : Vertex B) : ∀ n, tailObj M a n ⟶ tailObj M a (n+1)
  | 0 => inc (layerCone M a.val.base) ⟨0⟩
  | n+1 => (seq M a.val).map (homOfLE (Nat.le_succ n))

theorem next (a : Vertex B) (n : ℕ) :
    quotient M a n ≫ step M a n = quotient M a (n+1) := by
  cases n with
  | zero => exact Category.id_comp _
  | succ n => exact seq_inc M a.val (Nat.le_succ n)

def rows (a : Vertex B) (i j : ℕ) : Submodule ℤ (Entry M a i) :=
  images M a i j ⊓ LinearMap.ker (pre (step M a i))

def columns (a : Vertex B) (i k j : ℕ) :
    Submodule ℤ ((seq M a.val).obj i ⟶ tailObj M a k) :=
  (rows M a i j).map (post (quotient M a k))

def pieces (a : Vertex B) (i k j : ℕ) :=
  columns M a i k j ⊓ LinearMap.ker (post (step M a k))

theorem columns_anti (a : Vertex B) (i k : ℕ) : Antitone (columns M a i k) :=
  fun _ _ h => Submodule.map_mono (inf_le_inf_right _ (images_anti M a i h))

theorem columns_step (a : Vertex B) (i k j : ℕ) :
    (columns M a i k j).map (post (step M a k)) = columns M a i (k+1) j := by
  have eq (q : Entry M a i) :
      post (step M a k) (post (quotient M a k) q) =
        post (quotient M a (k+1)) q := by
    change (q ≫ quotient M a k) ≫ step M a k = q ≫ quotient M a (k+1)
    rw [Category.assoc,next]
  ext v
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,(eq q).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,eq q⟩

theorem rows_stationary (w : M.Invariance) (a : Vertex B) (i : ℕ)
    (st : ∀ k ≤ i, Stationary (pieces M a i k)) : Stationary (rows M a i) := by
  have aux (k : ℕ) (le : k ≤ i+1) : Stationary (columns M a i k) := by
    induction le using Nat.decreasingInduction with
    | self =>
      refine ⟨0,fun j _ q h => ?_⟩
      obtain ⟨v,hv,rfl⟩ := h
      have e := boundaryRange_zero M w _ (proj_boundary M _ ((images_mem M).mp hv.1))
      change v ≫ inc (layerCone M a.val.base) ⟨i⟩ ∈ _
      rw [e]
      exact Submodule.zero_mem _
    | of_succ k h ih =>
      apply stationary_map_kernel _ (columns_anti M a i k) (post (step M a k)) _ (st k (by omega))
      simp only [columns_step]
      exact ih
  have eq : columns M a i 0 = rows M a i := by
    funext j
    ext q
    constructor
    · rintro ⟨v,hv,rfl⟩
      change v ≫ 𝟙 _ ∈ _
      rw [Category.comp_id]
      exact hv
    · intro h
      exact ⟨q,h,Category.comp_id q⟩
  rw [← eq]
  exact aux 0 (Nat.zero_le _)

theorem images_mem_of_le (h : i ≤ j) {q : Entry M a i} :
    q ∈ images M a i j ↔ q ∈ projected M (connectedFamily B) a h := by
  rw [images_mem]
  exact (show ∀ k (e : i ≤ k), k = j →
    (q ∈ projected M (connectedFamily B) a e ↔ q ∈ projected M (connectedFamily B) a h)
    from fun k e he => by subst k; rfl) _ _ (max_eq_right h)

theorem prev_image (a : Vertex B) (i j : ℕ) :
    (images M a (i+1) j).map (pre (R := (seq M a.val).obj i) (S := (seq M a.val).obj (i+1)) (step M a (i+1))) = images M a i (max (i+1) j) := by
  have h : i ≤ max (i+1) j := by omega
  ext q
  rw [images_mem_of_le M h]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,cu,nu,rfl⟩ := (images_mem M).mp hv
    exact ⟨u,cu,nu,(congrFun (restrict_twice M (connectedFamily B) (Nat.le_succ i)
      (le_max_left (i+1) j) u) a).symm⟩
  · rintro ⟨u,cu,nu,rfl⟩
    exact ⟨_,(images_mem M).mpr ⟨u,cu,nu,rfl⟩,
      congrFun (restrict_twice M (connectedFamily B) (Nat.le_succ i) (le_max_left (i+1) j) u) a⟩

theorem images_stationary (w : M.Invariance) (a : Vertex B)
    (st : ∀ i k, k ≤ i → Stationary (pieces M a i k)) (i : ℕ) :
    Stationary (images M a i) := by
  induction i with
  | zero =>
    have eq : rows M a 0 = images M a 0 := by
      funext j
      apply inf_eq_left.mpr
      intro q hq
      obtain ⟨z,cz,nz,rfl⟩ := (images_mem M).mp hq
      exact LinearMap.mem_ker.mpr
        (restrict_null M (connectedFamily B) (le_max_left 0 j) nz a)
    rw [← eq]
    exact rows_stationary M w a 0 (st 0)
  | succ i ih =>
    apply stationary_map_kernel _ (images_anti M a _) (pre (R := (seq M a.val).obj i) (S := (seq M a.val).obj (i+1)) (step M a (i+1))) _
      (rows_stationary M w a _ (st _))
    simp only [prev_image]
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,fun m h => le_trans (images_anti M a i (le_max_right _ _))
      (hn _ (by omega))⟩

theorem stable_of_pieces (w : M.Invariance) (a : Vertex B)
    (st : ∀ i k, k ≤ i → Stationary (pieces M a i k)) :
    StabilizesAt M (connectedFamily B) a := by
  intro i
  obtain ⟨n,hn⟩ := images_stationary M w a st i
  refine ⟨max i n,le_max_left _ _,?_⟩
  intro k e v cv nv
  have mem := (images_mem M (a := a) (i := i) (j := n)).mpr
    (show restrict M (connectedFamily B) (le_max_left i n) v a ∈
      projected M (connectedFamily B) a (le_max_left i n) from ⟨v,cv,nv,rfl⟩)
  exact (images_mem_of_le M ((le_max_left i n).trans e)).mp (hn k (by omega) mem)

include hx in
theorem correction_of_pieces
    (st : ∀ (a : Vertex B) i k, k ≤ i → Stationary (pieces M a i k)) :
    Correction M x := by
  apply (correction_iff F M w x hx).mpr
  intro a
  have eq := left_of_stabilizes M F w (connectedFamily B) a
    (stable_of_pieces M w a (st a)) (fun i => ⟨x i,hx i⟩)
  have l := (UnitDescent.left_iff F M w (connectedFamily B a).base).mpr eq
  rw [defect,l,sub_self,zero_comp]

theorem pieces_anti (a : Vertex B) (i k : ℕ) : Antitone (pieces M a i k) :=
  fun _ _ h => inf_le_inf_right _ (columns_anti M a i k h)

def corner (a : Vertex B) (i k : ℕ) : Submodule ℤ ((seq M a.val).obj i ⟶ tailObj M a k) :=
  LinearMap.ker (pre (step M a i)) ⊓ LinearMap.ker (post (step M a k))

theorem pieces_le (a : Vertex B) (i k j : ℕ) : pieces M a i k j ≤ corner M a i k := by
  rintro _ ⟨⟨q,hq,rfl⟩,hz⟩
  refine ⟨LinearMap.mem_ker.mpr ?_,hz⟩
  have h : step M a i ≫ q = 0 := LinearMap.mem_ker.mp hq.2
  change step M a i ≫ q ≫ quotient M a k = 0
  rw [← Category.assoc,h,zero_comp]

include hx in
theorem bad_piece (bad : ¬ Correction M x) :
    ∃ a : Vertex B, ∃ i k, k ≤ i ∧
      ∀ j, ∃ l, j ≤ l ∧ pieces M a i k l < pieces M a i k j := by
  have h := mt (correction_of_pieces F M w x hx) bad
  unfold Stationary at h
  push Not at h
  obtain ⟨a,i,k,le,fail⟩ := h
  refine ⟨a,i,k,le,fun j => ?_⟩
  obtain ⟨l,e,n⟩ := fail j
  exact ⟨l,e,lt_of_le_not_ge (pieces_anti M a i k e) n⟩

abbrev sl (a : Vertex B) (i : ℕ) := (suspLayers M a.val.base).obj ⟨i⟩

def attaching (a : Vertex B) (i : ℕ) :=
  ((layers a.val.base).diagram M).map (TelescopeSpec.step ⟨i⟩)

def sourceCell (a : Vertex B) : ℕ → H
  | 0 => sl M a 0
  | i+1 => L.obj (convenientMappingCofiber (suspensionFunctor.map (attaching M a i)))

def targetCell (a : Vertex B) : ℕ → H
  | 0 => M.T ((layers a.val.base).stage ⟨0⟩)
  | k+1 => L.obj (convenientMappingCofiber (attaching M a k))

def fromTail (a : Vertex B) : ∀ i, (seq M a.val).obj i ⟶ sourceCell M a i
  | 0 => bd (layerCone M a.val.base) ⟨0⟩
  | i+1 => bd (layerCone M a.val.base) ⟨i+1⟩ ≫
      L.map (convenientCofiberInclusion (suspensionFunctor.map (attaching M a i)))

def intoTail (a : Vertex B) : ∀ k, targetCell M a k ⟶ tailObj M a k
  | 0 => M.arrow ((layers a.val.base).incl ⟨0⟩)
  | k+1 => L.map (onCone (𝟙 _) ((layerCone M a.val.base).ι.app ⟨k+1⟩)
      (show attaching M a k ≫ (layerCone M a.val.base).ι.app ⟨k+1⟩ =
        𝟙 _ ≫ (layerCone M a.val.base).ι.app ⟨k⟩ by
        rw [Category.id_comp]
        exact (layerCone M a.val.base).w (TelescopeSpec.step ⟨k⟩)))

theorem source_factor (a : Vertex B) (i : ℕ) {Z : H} (q : (seq M a.val).obj i ⟶ Z)
    (e : step M a i ≫ q = 0) :
    ∃ t : sourceCell M a i ⟶ Z, fromTail M a i ≫ t = q := by
  let c := layerCone M a.val.base
  have he : inc c ⟨i⟩ ≫ q = 0 := by
    change quotient M a (i+1) ≫ q = 0
    rw [← next,Category.assoc,e,comp_zero]
  obtain ⟨s₀,hs⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app ⟨i⟩)).2.1 Z).1 q).mp he
  let s : ((layers a.val.base).diagram M ⋙ suspensionFunctor ⋙ L).obj ⟨i⟩ ⟶ Z := s₀
  change bd c ⟨i⟩ ≫ s = q at hs
  cases i with
  | zero => exact ⟨s,hs⟩
  | succ i =>
    let A := suspensionFunctor.map (attaching M a i)
    let C := (suspensionFunctor ⋙ L).mapCocone c
    have hs' : bd c ⟨i⟩ ≫ L.map A ≫ s = 0 := by
      have adv : step M a (i+1) ≫ bd c ⟨i+1⟩ = bd c ⟨i⟩ ≫ L.map A := by
        change (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ bd c ⟨i+1⟩ = _
        rw [seq_step]
        exact (advance_spec c ⟨i⟩).2
      rw [← Category.assoc,← adv,Category.assoc,hs,e]
    obtain ⟨u,hu⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (c.ι.app ⟨i⟩)).2.2 Z).1 _).mp hs'
    change C.ι.app ⟨i⟩ ≫ u = L.map A ≫ s at hu
    have eq : L.map A ≫ C.ι.app ⟨i+1⟩ = C.ι.app ⟨i⟩ := C.w (TelescopeSpec.step ⟨i⟩)
    have hz : L.map A ≫ (s - C.ι.app ⟨i+1⟩ ≫ u) = 0 := by
      rw [Preadditive.comp_sub,← Category.assoc,eq,hu,sub_self]
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H) A).1 Z).1 _).mp hz
    change L.map (convenientCofiberInclusion A) ≫ t = s - C.ι.app ⟨i+1⟩ ≫ u at ht
    have zero : bd c ⟨i+1⟩ ≫ C.ι.app ⟨i+1⟩ ≫ u = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H) (c.ι.app ⟨i+1⟩)).2.2 Z).1 _).mpr ⟨u,rfl⟩
    refine ⟨t,?_⟩
    change (bd c ⟨i+1⟩ ≫ L.map (convenientCofiberInclusion A)) ≫ t = q
    rw [Category.assoc,ht,Preadditive.comp_sub,hs,zero,sub_zero]

theorem target_factor (a : Vertex B) (k : ℕ) {Z : H} (q : Z ⟶ M.T a.val.base)
    (e : (q ≫ quotient M a k) ≫ step M a k = 0) :
    ∃ t : Z ⟶ targetCell M a k, t ≫ intoTail M a k = q ≫ quotient M a k := by
  rw [Category.assoc,next] at e
  let c := layerCone M a.val.base
  obtain ⟨s,hs⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app ⟨k⟩)).1 Z).2 q).mp e
  change s ≫ L.map (c.ι.app ⟨k⟩) = q at hs
  cases k with
  | zero =>
    refine ⟨s,?_⟩
    change s ≫ L.map (c.ι.app ⟨0⟩) = q ≫ 𝟙 _
    rw [hs,Category.comp_id]
  | succ k =>
    refine ⟨s ≫ L.map (convenientCofiberInclusion (attaching M a k)),?_⟩
    rw [Category.assoc,intoTail,← L.map_comp,onCone_inc,L.map_comp,← Category.assoc]
    change (s ≫ L.map (c.ι.app ⟨k+1⟩)) ≫ _ = _
    rw [hs]
    rfl

theorem both (a : Vertex B) (i k j : ℕ) {q} (hq : q ∈ pieces M a i k j) :
    (∃ t : sourceCell M a i ⟶ tailObj M a k, fromTail M a i ≫ t = q) ∧
    (∃ t : (seq M a.val).obj i ⟶ targetCell M a k, t ≫ intoTail M a k = q) := by
  refine ⟨source_factor M a i q (LinearMap.mem_ker.mp (pieces_le M a i k j hq).1),?_⟩
  obtain ⟨⟨v,hv,rfl⟩,e⟩ := hq
  exact target_factor M a k v (LinearMap.mem_ker.mp e)

end Layers
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

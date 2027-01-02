import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftStageAnalysis

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Persistent
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

def group (i : ℕ) : Submodule ℤ (Entry M a i) := ⨅ j, images M a i j

theorem mem {i : ℕ} {q : Entry M a i} :
    q ∈ group M a i ↔ q ∈ persistent M a i := by
  rw [group,Submodule.mem_iInf]
  exact ⟨fun h j e => (images_mem_of_le M e).mp (h j),
    fun h j => (images_mem M).mpr (h _ _)⟩

def pull {i j : ℕ} (h : i ≤ j) : Entry M a j →ₗ[ℤ] Entry M a i :=
  pre ((seq M a.val).map (homOfLE h))

theorem twice {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) (q : Entry M a k) :
    pull M a h (pull M a e q) = pull M a (h.trans e) q := by
  change _ ≫ _ ≫ q = _ ≫ q
  rw [← Category.assoc,← Functor.map_comp]
  rfl

def future (i j : ℕ) : Submodule ℤ (Entry M a i) :=
  (group M a (max i j)).map (pull M a (le_max_left _ _))

theorem future_eq {i j : ℕ} (h : i ≤ j) :
    future M a i j = (group M a j).map (pull M a h) := by
  exact (show ∀ k (e : i ≤ k), k = j → (group M a k).map (pull M a e) =
    (group M a j).map (pull M a h) from fun k e he => by subst k; rfl) _ _ (max_eq_right h)

theorem anti (i : ℕ) : Antitone (future M a i) := by
  rintro j k h q ⟨v,hv,rfl⟩
  have e := max_le_max_left i h
  exact ⟨pull M a e v,(mem M a).mpr (persistent_restrict M e ((mem M a).mp hv)),
    twice M a _ e v⟩

theorem within (i j : ℕ) : future M a i j ≤ group M a i := by
  rintro _ ⟨v,hv,rfl⟩
  exact (mem M a).mpr (persistent_restrict M _ ((mem M a).mp hv))

theorem image_step (i j : ℕ) (h : i+1 ≤ j) :
    (future M a (i+1) j).map (pull M a (Nat.le_succ i)) = future M a i j := by
  rw [future_eq M a h,future_eq M a (Nat.le_of_succ_le h)]
  ext q
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(twice M a _ h v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,twice M a _ h v⟩

def stable (i : ℕ) := ⨅ j, future M a i j

theorem stable_eq (st : ∀ i, Stationary (future M a i)) (i : ℕ) :
    ∃ n, ∀ j ≥ n, stable M a i = future M a i j := by
  obtain ⟨n,hn⟩ := st i
  refine ⟨n,fun j hj => le_antisymm (iInf_le _ j) (le_iInf fun k => ?_)⟩
  exact (anti M a i hj).trans ((hn (max n k) (le_max_left _ _)).trans
    (anti M a i (le_max_right _ _)))

theorem stable_step (st : ∀ i, Stationary (future M a i)) (i : ℕ) :
    (stable M a (i+1)).map (pull M a (Nat.le_succ i)) = stable M a i := by
  obtain ⟨n,hn⟩ := stable_eq M a st i
  obtain ⟨m,hm⟩ := stable_eq M a st (i+1)
  let j := max (max n m) (i+1)
  rw [hn j (by omega),hm j (by omega),image_step M a i j (by omega)]

variable (p : ∀ i, Entry M a i)

def Solvable : Prop :=
  ∃ y : ∀ i, Entry M a i, (∀ i, y i ∈ persistent M a i) ∧
    ∀ i, y i - pull M a (Nat.le_succ i) (y (i+1)) =
      p i - pull M a (Nat.le_succ i) (p (i+1))

theorem solvable_iff : Solvable M a p ↔ ∀ i, p i ∈ group M a i := by
  constructor
  · rintro ⟨y,hy,e⟩
    have hz := compatible_zero M a (fun i => y i - p i) (by
      intro i
      rw [Preadditive.comp_sub]
      change pull M a _ _ - pull M a _ _ = _
      rw [sub_eq_iff_eq_add.mp (e i)]
      abel)
    intro i
    rw [← sub_eq_zero.mp (hz i)]
    exact (mem M a).mpr (hy i)
  · exact fun h => ⟨p,fun i => (mem M a).mp (h i),fun i => rfl⟩

variable (F : BottSystem B) (w : M.Invariance)
  (hp : ∀ i, Realized M F w (connectedFamily B) a i (p i))

include hp in
theorem of_stationary (st : ∀ i, Stationary (future M a i)) : Solvable M a p := by
  have dif {i j : ℕ} (h : i ≤ j) :
      p i - pull M a h (p j) ∈ group M a i :=
    (mem M a).mpr (realized_diff F M w h (hp i) (hp j))
  choose n hn using stable_eq M a st
  let m := fun i => max i (n i)
  let t := fun i => pull M a (show i ≤ m i from le_max_left _ _) (p (m i))
  have ht (i j : ℕ) (h : m i ≤ j) :
      t i - pull M a ((le_max_left i (n i)).trans h) (p j) ∈ stable M a i := by
    rw [hn i (m i) (le_max_right _ _),future_eq M a (show i ≤ m i from le_max_left _ _)]
    refine ⟨_,dif h,?_⟩
    rw [map_sub,twice]
  have dt (i : ℕ) :
      t i - pull M a (Nat.le_succ i) (t (i+1)) ∈ stable M a i := by
    let j := max (m i) (m (i+1))
    have h := ht i j (le_max_left _ _)
    have e : pull M a (Nat.le_succ i) (t (i+1) - pull M a
        (show i+1 ≤ j from (le_max_left _ _).trans (le_max_right _ _)) (p j)) ∈ stable M a i := by
      rw [← stable_step M a st i]
      exact ⟨_,ht (i+1) j (le_max_right _ _),rfl⟩
    rw [map_sub,twice M a (Nat.le_succ i) (show i+1 ≤ j from (le_max_left _ _).trans (le_max_right _ _)) (p j)] at e
    simpa only [sub_sub_sub_cancel_right] using (stable M a i).sub_mem h e
  let R := fun i => {q : Entry M a i // t i - q ∈ stable M a i}
  have lift (i) (q : R i) : ∃ r : R (i+1), pull M a (Nat.le_succ i) r.val = q.val := by
    have h := (stable M a i).sub_mem q.property (dt i)
    rw [sub_sub_sub_cancel_left] at h
    obtain ⟨v,hv,ev⟩ := (show stable M a i ≤ _ from (stable_step M a st i).symm.le) h
    refine ⟨⟨t (i+1) - v,by rw [sub_sub_cancel]; exact hv⟩,?_⟩
    change pull M a _ (t (i+1) - v) = _
    rw [map_sub,ev,sub_sub_cancel]
  choose f hf using lift
  let z : ∀ i, R i := Nat.rec ⟨t 0,by rw [sub_self]; exact Submodule.zero_mem _⟩ f
  have hz := compatible_zero M a (fun i => (z i).val) (fun i => hf i (z i))
  apply (solvable_iff M a p).mpr
  intro i
  have h := (z i).property
  rw [hz i,sub_zero] at h
  have ht' : t i ∈ group M a i :=
    within M a i 0 ((show stable M a i ≤ future M a i 0 from iInf_le _ 0) h)
  exact sub_add_cancel (p i) (t i) ▸
    (group M a i).add_mem (show p i - t i ∈ group M a i from dif _) ht'

def row (i j : ℕ) := future M a i j ⊓ LinearMap.ker (pre (Layers.step M a i))
def column (i k j : ℕ) := (row M a i j).map (post (quotient M a k))
def piece (i k j : ℕ) := column M a i k j ⊓ LinearMap.ker (post (Layers.step M a k))

theorem col_anti (i k : ℕ) : Antitone (column M a i k) :=
  fun _ _ e => Submodule.map_mono (inf_le_inf_right _ (anti M a i e))

theorem piece_le (i k j n : ℕ) : piece M a i k j ≤ pieces M a i k n :=
  inf_le_inf_right _ (Submodule.map_mono (inf_le_inf_right _
    ((within M a i j).trans (iInf_le _ n))))

open JointGeometry.StableModels.Specs
theorem witness {i k j : ℕ} {q} (h : q ∈ piece M a i k j) :
    (∃ t : sourceCell M a i ⟶ tailObj M a k, fromTail M a i ≫ t = q) ∧
    (∃ t : (seq M a.val).obj i ⟶ targetCell M a k, t ≫ intoTail M a k = q) ∧
    ∀ (A : H), CompactSpec.Compact A → ∀ f : A ⟶ (seq M a.val).obj i, f ≫ q = 0 := by
  obtain ⟨s,t⟩ := both M a i k j (piece_le M a i k j j h)
  refine ⟨s,t,?_⟩
  obtain ⟨v,hv,rfl⟩ := h.1
  intro A ha f
  change f ≫ v ≫ quotient M a k = 0
  rw [← Category.assoc,persistent_phantom M ((mem M a).mp (within M a i j hv.1)) A ha f,zero_comp]

include w in
theorem row_stable (i : ℕ) (h : ∀ k ≤ i, Stationary (piece M a i k)) :
    Stationary (row M a i) := by
  have aux (k : ℕ) (hk : k ≤ i+1) : Stationary (column M a i k) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨0,fun j _ q hq => ?_⟩
      obtain ⟨v,hv,rfl⟩ := hq
      have hp := (mem M a).mp (within M a i 0 hv.1)
      have he := boundaryRange_zero M w _ (proj_boundary M _ (hp i le_rfl))
      change v ≫ inc (layerCone M a.val.base) ⟨i⟩ ∈ _
      rw [he]
      exact Submodule.zero_mem _
    | of_succ k hk ih =>
      apply stationary_map_kernel _ (col_anti M a i k) (post (Layers.step M a k)) _ (h k (by omega))
      have eq (j) : (column M a i k j).map (post (Layers.step M a k)) = column M a i (k+1) j := by
        have e (v : Entry M a i) : post (Layers.step M a k) (post (quotient M a k) v) =
            post (quotient M a (k+1)) v := by
          change (v ≫ quotient M a k) ≫ Layers.step M a k = v ≫ quotient M a (k+1)
          rw [Category.assoc,Layers.next]
        ext q
        constructor
        · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
          exact ⟨v,hv,(e v).symm⟩
        · rintro ⟨v,hv,rfl⟩
          exact ⟨_,⟨v,hv,rfl⟩,e v⟩
      simp only [eq]
      exact ih
  have eq : column M a i 0 = row M a i := by
    funext j
    ext v
    constructor
    · rintro ⟨q,hq,rfl⟩
      change q ≫ 𝟙 _ ∈ _
      rw [Category.comp_id]
      exact hq
    · exact fun hv => ⟨v,hv,Category.comp_id v⟩
  rw [← eq]
  exact aux 0 (Nat.zero_le _)

include hp in
theorem of_pieces (st : ∀ i k, k ≤ i → Stationary (piece M a i k)) :
    Solvable M a p := by
  apply of_stationary M a p F w hp
  intro i
  induction i with
  | zero =>
    have eq : row M a 0 = future M a 0 := by
      funext j
      apply inf_eq_left.mpr
      intro q hq
      obtain ⟨z,_,nz,rfl⟩ := ((mem M a).mp (within M a 0 j hq)) 0 le_rfl
      exact LinearMap.mem_ker.mpr (restrict_null M (connectedFamily B) le_rfl nz a)
    rw [← eq]
    exact row_stable M a w 0 (st 0)
  | succ i ih =>
    apply stationary_map_kernel _ (anti M a (i+1)) (pull M a (Nat.le_succ i)) _
      (row_stable M a w (i+1) (st _))
    obtain ⟨n,hn⟩ := ih
    refine ⟨max n (i+1),fun m e => ?_⟩
    dsimp only
    rw [image_step M a i _ (le_max_right _ _),image_step M a i m (by omega)]
    exact (anti M a i (le_max_left _ _)).trans (hn m (by omega))

open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs

abbrev suspendedInclusion (i : ℕ) :=
  ((suspensionFunctor ⋙ L).mapCocone (layerCone M a.val.base)).ι.app ⟨i⟩

abbrev suspendedStep {i j : ℕ} (h : i ≤ j) :=
  (suspLayers M a.val.base).map
    (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h))

theorem slide {i j : ℕ} (h : i ≤ j) :
    (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ =
      bd (layerCone M a.val.base) ⟨i⟩ ≫ suspendedStep M a h := by
  let down : Filtration.Index ⥤ ℕ :=
    (show Monotone (ULift.down : Filtration.Index → ℕ) from fun _ _ le => le).functor
  exact Telescope.natural (F := down ⋙ seq M a.val) (G := suspLayers M a.val.base)
    (bd (layerCone M a.val.base)) (fun n => by
      change (seq M a.val).map (homOfLE (Nat.le_succ n.down)) ≫ _ = _
      rw [seq_step]
      exact (advance_spec _ _).2)
    (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h))

theorem lift_boundary {i j : ℕ} (h : i ≤ j) (q : Entry M a j)
    (hn : inc (layerCone M a.val.base) ⟨j⟩ ≫ q = 0)
    {Z : H} (g : M.T a.val.base ⟶ Z) (t : sl M a i ⟶ Z)
    (ht : bd (layerCone M a.val.base) ⟨i⟩ ≫ t = pull M a h q ≫ g) :
    ∃ u : sl M a j ⟶ Z, suspendedStep M a h ≫ u = t ∧
      bd (layerCone M a.val.base) ⟨j⟩ ≫ u = q ≫ g := by
  let c := layerCone M a.val.base
  obtain ⟨v,hv⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app ⟨j⟩)).2.1 (M.T a.val.base)).1 _).mp hn
  change bd c ⟨j⟩ ≫ v = q at hv
  change bd c ⟨i⟩ ≫ t = ((seq M a.val).map (homOfLE h) ≫ q) ≫ g at ht
  have e : bd c ⟨i⟩ ≫ (t - suspendedStep M a h ≫ v ≫ g) = 0 := by
    rw [Preadditive.comp_sub,ht,← Category.assoc (bd _ _),← slide,
      Category.assoc,Category.assoc,← Category.assoc (bd _ _),hv,sub_self]
  obtain ⟨d,hd⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app ⟨i⟩)).2.2 Z).1 _).mp e
  change suspendedInclusion M a i ≫ d = t - suspendedStep M a h ≫ v ≫ g at hd
  have eq : suspendedStep M a h ≫ suspendedInclusion M a j = suspendedInclusion M a i :=
    ((suspensionFunctor ⋙ L).mapCocone c).w _
  refine ⟨suspendedInclusion M a j ≫ d + (show sl M a j ⟶ Z from v ≫ g),?_,?_⟩
  · rw [Preadditive.comp_add,← Category.assoc,eq,hd,sub_add_cancel]
  · have zero : bd c ⟨j⟩ ≫ suspendedInclusion M a j ≫ d = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H)
        (c.ι.app ⟨j⟩)).2.2 Z).1 _).mpr ⟨d,rfl⟩
    rw [Preadditive.comp_add,zero,zero_add,← Category.assoc,hv]

/-- Every representative on the suspended skeleton extends separately to
each larger suspended skeleton. No compatibility of these extensions is used. -/
theorem extend_rep {i : ℕ} {q : Entry M a i} (hq : q ∈ group M a i)
    {Z : H} (g : M.T a.val.base ⟶ Z) (t : sl M a i ⟶ Z)
    (ht : bd (layerCone M a.val.base) ⟨i⟩ ≫ t = q ≫ g)
    {j : ℕ} (h : i ≤ j) : ∃ u : sl M a j ⟶ Z, suspendedStep M a h ≫ u = t := by
  obtain ⟨z,_,nz,rfl⟩ := (mem M a).mp hq j h
  obtain ⟨u,hu,_⟩ := lift_boundary M a h (z a) (nz a) g t ht
  exact ⟨u,hu⟩

def cellProjection : ∀ i, sl M a i ⟶ sourceCell M a i
  | 0 => 𝟙 _
  | i+1 => L.map (convenientCofiberInclusion (suspensionFunctor.map (attaching M a i)))

theorem obstruction {i k j : ℕ} {q} (h : q ∈ piece M a i k j) (hne : q ≠ 0) :
    ∃ t : sourceCell M a i ⟶ tailObj M a k, fromTail M a i ≫ t = q ∧
      (∀ l (e : i ≤ l), ∃ u : sl M a l ⟶ tailObj M a k,
        suspendedStep M a e ≫ u = cellProjection M a i ≫ t) ∧
      ¬ ∃ u, suspendedInclusion M a i ≫ u = cellProjection M a i ≫ t := by
  obtain ⟨⟨t,ht⟩,_⟩ := witness M a h
  have eq : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
    cases i with
    | zero => exact Category.comp_id _
    | succ i => rfl
  have e : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i ≫ t = q := by
    rw [← Category.assoc,eq,ht]
  refine ⟨t,ht,?_,?_⟩
  · obtain ⟨v,hv,rfl⟩ := h.1
    exact fun _ f => extend_rep M a (within M a i j hv.1) (quotient M a k) _ e f
  · intro ex
    apply hne
    rw [← e]
    exact (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).2.2 (tailObj M a k)).1 _).mpr ex

include hp in
theorem failure (bad : ¬ Solvable M a p) :
    ∃ i k, k ≤ i ∧ ∀ j, ∃ l ≥ j, ∃ q, q ∈ piece M a i k j ∧ q ∉ piece M a i k l := by
  by_contra! h
  apply bad
  apply of_pieces M a p F w hp
  intro i k e
  obtain ⟨j,hj⟩ := h i k e
  exact ⟨j,fun l el q hq => hj l el q hq⟩


/-- The ambient sequence of Hom groups has a unique summation operation.
This says nothing yet about summability inside the persistent subgroups. -/
theorem sum_exists {Z : H} (d : ∀ i : ℕ, (seq M a.val).obj i ⟶ Z) :
    ∃ z : ∀ i : ℕ, (seq M a.val).obj i ⟶ Z,
      ∀ i, z i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ z (i+1) = d i := by
  let down : Filtration.Index ⥤ ℕ :=
    (show Monotone (ULift.down : Filtration.Index → ℕ) from fun _ _ le => le).functor
  let D := down ⋙ seq M a.val
  obtain ⟨c,hc⟩ := Telescope.existence D
  have hz (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ c.pt) : f = 0 := by
    obtain ⟨i,g,rfl⟩ := (Telescope.compactMaps D c hc A ha).1 f
    obtain ⟨j,e,he⟩ := compact_dies M a i.down A ha g
    have h : g ≫ D.map (homOfLE (show i ≤ (⟨j⟩ : Filtration.Index) from e)) = 0 := he
    rw [← c.w (homOfLE (show i ≤ (⟨j⟩ : Filtration.Index) from e)),← Category.assoc,h,zero_comp]
  have : IsIso (0 : c.pt ⟶ c.pt) := by
    apply Telescope.detect
    intro j
    let A := L.obj (convenientShift j Triangles.sphereSeq.{0})
    have ha : CompactSpec.Compact A := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
    obtain ⟨b,rep⟩ := Triangles.repAll.{0} j
    have one (v : (Triangles.P j).obj c.pt) : (Triangles.P j).map (0 : c.pt ⟶ c.pt) v = v := by
      obtain ⟨f,hf⟩ := (rep c.pt).2 ((Triangles.P j).map (0 : c.pt ⟶ c.pt) v)
      obtain ⟨g,hg⟩ := (rep c.pt).2 v
      exact hf.symm.trans (by rw [hz A ha f,← hz A ha g]; exact hg)
    rw [show (Triangles.P j).map (0 : c.pt ⟶ c.pt) = 𝟙 _ from ConcreteCategory.hom_ext _ _ one]
    infer_instance
  obtain ⟨S,α,_⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨l,hl,_⟩ := Telescope.milnor S α D c hc Z
  let v : ∀ i, D.obj i ⟶ Z := fun i => d i.down
  have e : QuotientAddGroup.mk' (TelescopeSpec.delta D Z).range v = 0 := by
    apply hl
    rw [← cancel_epi (0 : c.pt ⟶ c.pt),zero_comp,zero_comp]
  obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  exact ⟨fun i => z ⟨i⟩,fun i => congrFun hz ⟨i⟩⟩

abbrev Tuples := ∀ i : ℕ, Values M (connectedFamily B) i

def diff (v : Tuples M) : Tuples M := fun i =>
  v i - restrict M (connectedFamily B) (Nat.le_succ i) (v (i+1))

def total (d : Tuples M) : Tuples M :=
  fun i b => (sum_exists M b (fun j => d j b)).choose i

theorem diff_total (d : Tuples M) : diff M (total M d) = d := by
  funext i b
  exact (sum_exists M b (fun j => d j b)).choose_spec i

theorem total_diff (v : Tuples M) : total M (diff M v) = v :=
  primitive_unique M v _ (congrFun (diff_total M (diff M v)))

theorem total_sub (d e : Tuples M) :
    total M (d-e) = total M d - total M e := by
  apply primitive_unique M
  intro i
  change diff M (total M (d-e)) i = _
  rw [diff_total,Pi.sub_apply,← congrFun (diff_total M d) i,← congrFun (diff_total M e) i]
  funext b
  simp only [diff,restrict,Pi.sub_apply,Preadditive.comp_sub]
  abel

def Natural (d : Tuples M) := ∀ i, Coherent M (connectedFamily B) (d i)
def Homogeneous (d : Tuples M) :=
  Natural M d ∧ ∀ i, Null M (connectedFamily B) (d i)

theorem natural_diff (v : Tuples M) (h : Natural M v) : Natural M (diff M v) := by
  intro i b c u
  simp only [diff,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,h i b c u,
    restrict_coherent M (connectedFamily B) (Nat.le_succ i) (h (i+1)) b c u]

theorem natural_total (d : Tuples M) (h : Natural M d) : Natural M (total M d) := by
  intro i b c u
  let v := total M d
  apply sub_eq_zero.mp
  refine compatible_zero M b (fun j => v j b ≫ M.arrow u.mor - coneMap M u j ≫ v j c) ?_ i
  intro j
  have ev (t : Vertex B) :
      v j t = d j t + (seq M (connectedFamily B t)).map (homOfLE (Nat.le_succ j)) ≫ v (j+1) t :=
    sub_eq_iff_eq_add.mp (congrFun (congrFun (diff_total M d) j) t)
  rw [ev b,ev c,Preadditive.comp_sub,Preadditive.add_comp,Preadditive.comp_add,
    (h j b c u),Category.assoc,← Category.assoc (coneMap _ _ _),seq_comm,Category.assoc]
  abel

abbrev Operations := ∀ b : Vertex B, M.T b.val.base ⟶ M.T b.val.base

def value (d : Tuples M) : Operations M := fun b =>
  inc (layerCone M b.val.base) ⟨0⟩ ≫ total M d 0 b

theorem value_at (d : Tuples M) (h : Homogeneous M d) (i : ℕ) :
    inc (layerCone M a.val.base) ⟨i⟩ ≫ total M d i a = value M d a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hn := h.2 i a
    change inc (layerCone M (connectedFamily B a).base) ⟨i⟩ ≫ d i a = 0 at hn
    rw [← diff_total M d] at hn
    rw [diff,Pi.sub_apply,Preadditive.comp_sub,restrict,← Category.assoc,seq_inc M (connectedFamily B a),sub_eq_zero] at hn
    exact hn.symm.trans ih

theorem value_natural (d : Tuples M) (h : Homogeneous M d) {b : Vertex B}
    (u : Arrow a.val b.val) :
    M.arrow u.mor ≫ value M d b = value M d a ≫ M.arrow u.mor := by
  rw [value,value,Category.assoc, natural_total M d h.1 0 a b u,
    ← Category.assoc,← cone_inc,Category.assoc]

theorem value_zero_iff (d : Tuples M) (h : Homogeneous M d) :
    value M d = 0 ↔ Homogeneous M (total M d) := by
  constructor
  · intro e
    exact ⟨natural_total M d h.1,fun i b => (value_at M b d h i).trans (congrFun e b)⟩
  · intro e
    exact funext (fun b => e.2 0 b)

theorem value_layer (d : Tuples M) (h : Homogeneous M d) (i : ℕ) :
    M.arrow ((layers a.val.base).incl ⟨i⟩) ≫ value M d a = 0 := by
  rw [← value_at M a d h i]
  exact (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).1 _).1 _).mpr ⟨_,rfl⟩

include w in
theorem annihilate (d e : Tuples M) (hd : Homogeneous M d) (he : Homogeneous M e) :
    ∀ i, total M d i a ≫ value M e a = 0 := by
  refine compatible_zero M a (fun i => total M d i a ≫ value M e a) ?_
  intro i
  have h : d i a ∈ projected M (connectedFamily B) a (le_refl i) := by
    refine ⟨_,hd.1 i,hd.2 i,?_⟩
    simp [restrict]
  obtain ⟨v,hv⟩ := projected_layer M w _ h
  have hz : d i a ≫ value M e a = 0 := by
    rw [← hv,Category.assoc,value_layer M a e he i,comp_zero]
  rw [← diff_total M d] at hz
  rw [diff,Pi.sub_apply,Preadditive.sub_comp,sub_eq_zero,restrict,Category.assoc] at hz
  exact hz.symm

def invisible (u : Operations M) : Prop :=
  ∃ d : Tuples M, Homogeneous M d ∧ (∀ i, d i a = 0) ∧ value M d = u

theorem total_zero_at (d : Tuples M) (h : ∀ i, d i a = 0) :
    ∀ i, total M d i a = 0 := by
  refine compatible_zero M a (fun i => total M d i a) ?_
  intro i
  exact (sub_eq_zero.mp ((congrFun (congrFun (diff_total M d) i) a).trans (h i))).symm

theorem invisible_iff :
    invisible M a (fun b => defect M F w b.val.base) ↔
      ∀ i, ∃ v : Values M (connectedFamily B) i, Coherent M (connectedFamily B) v ∧
        Lifts M F w (connectedFamily B) v ∧ v a = 0 := by
  constructor
  · rintro ⟨d,hd,ha,e⟩ i
    exact ⟨_,natural_total M d hd.1 i,fun b => (value_at M b d hd i).trans (congrFun e b),
      total_zero_at M a d ha i⟩
  · intro h
    choose v c l z using h
    have hv (i) := And.intro (c i) (l i)
    refine ⟨diff M v,⟨natural_diff M v c,fun i =>
      (blockDiff_spec F M w v hv (Nat.le_succ i)).2⟩,?_,?_⟩
    · intro i
      rw [diff,Pi.sub_apply,restrict,z,z,comp_zero,sub_zero]
    · unfold value
      rw [total_diff]
      exact funext (l 0)

include hp in
theorem solvable_iff_invisible :
    Solvable M a p ↔ invisible M a (fun b => defect M F w b.val.base) := by
  rw [solvable_iff,invisible_iff]
  constructor
  · intro h i
    obtain ⟨u,cu,lu,eu⟩ := hp i i le_rfl
    obtain ⟨v,cv,nv,ev⟩ := (mem M a).mp (h i) i le_rfl
    refine ⟨u-v,?_,?_,?_⟩
    · intro b c f
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cu b c f,cv b c f]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,lu b,nv b,sub_zero]
    · simpa [restrict] using sub_eq_zero.mpr (eu.trans ev.symm)
  · intro h i
    apply (mem M a).mpr
    intro j e
    obtain ⟨u,cu,lu,eu⟩ := hp i j e
    obtain ⟨v,cv,lv,ev⟩ := h j
    refine ⟨u-v,?_,?_,?_⟩
    · intro b c f
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cu b c f,cv b c f]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,lu b,lv b,sub_self]
    · rw [restrict,Pi.sub_apply,ev,sub_zero]
      exact eu

theorem homogeneous_sub {d e : Tuples M} (hd : Homogeneous M d) (he : Homogeneous M e) :
    Homogeneous M (d-e) := by
  constructor
  · intro i b c u
    simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,hd.1 i b c u,he.1 i b c u]
  · intro i b
    simp only [Pi.sub_apply,Preadditive.comp_sub,hd.2 i b,he.2 i b,sub_self]

theorem value_sub (d e : Tuples M) : value M (d-e) = value M d - value M e := by
  funext b
  simp only [value,total_sub,Pi.sub_apply,Preadditive.comp_sub]

theorem diff_homogeneous {v : Tuples M} (h : Homogeneous M v) :
    Homogeneous M (diff M v) := by
  refine ⟨natural_diff M v h.1,fun i b => ?_⟩
  rw [diff,Pi.sub_apply,Preadditive.comp_sub,h.2 i b,
    restrict_null M (connectedFamily B) (Nat.le_succ i) (h.2 (i+1)) b,sub_self]

theorem partial_sum (d : Tuples M) (hd : ∀ i, d i a ∈ group M a i)
    {i j : ℕ} (h : i ≤ j) :
    (show Entry M a i from total M d i a) - pull M a h (total M d j a) ∈ group M a i := by
  induction j,h using Nat.le_induction with
  | base =>
    have e (q : Entry M a i) : pull M a (le_refl i) q = q := by
      change (seq M a.val).map _ ≫ q = _
      simp
    rw [e,sub_self]
    exact Submodule.zero_mem _
  | succ j hj ih =>
    have he : (show Entry M a j from total M d j a) - pull M a (Nat.le_succ j) (total M d (j+1) a) = d j a :=
      congrFun (congrFun (diff_total M d) j) a
    have hm := (group M a i).add_mem ih
      ((mem M a).mpr (persistent_restrict M hj ((mem M a).mp (hd j))))
    change _ - _ + pull M a hj (d j a) ∈ _ at hm
    rw [← he,map_sub,twice,sub_add_sub_cancel] at hm
    exact hm

/-- A sum of null tuples with persistent entries at a defines an operation.
Modulo sums of tuples vanishing at a, this operation detects precisely
whether the entries admit a persistent primitive. -/
theorem exact_at (d : Tuples M) (hd : Homogeneous M d) (ha : ∀ i, d i a ∈ group M a i) :
    invisible M a (value M d) ↔ ∀ i, total M d i a ∈ group M a i := by
  constructor
  · rintro ⟨e,he,ez,eq⟩ i
    have h := (value_zero_iff M (d-e) (homogeneous_sub M hd he)).mp
      (by rw [value_sub,eq,sub_self])
    apply (mem M a).mpr
    intro j hij
    have hmem : pull M a hij (total M d j a) ∈ projected M (connectedFamily B) a hij := by
      refine ⟨_,h.1 j,h.2 j,?_⟩
      rw [restrict,total_sub,Pi.sub_apply,Pi.sub_apply,total_zero_at M a e ez j,sub_zero]
      rfl
    have hh := (images M a i j).add_mem
      ((images_mem_of_le M hij).mpr (((mem M a).mp (partial_sum M a d ha hij)) j hij))
      ((images_mem_of_le M hij).mpr hmem)
    rw [sub_add_cancel] at hh
    exact (images_mem_of_le M hij).mp hh
  · intro h
    choose v cv nv ev using fun i => (mem M a).mp (h i) i (le_refl i)
    have hv : Homogeneous M v := ⟨cv,nv⟩
    have eq (i) : v i a = total M d i a := by simpa [restrict] using ev i
    refine ⟨d - diff M v,homogeneous_sub M hd (diff_homogeneous M hv),?_,?_⟩
    · intro i
      rw [Pi.sub_apply,Pi.sub_apply,diff,Pi.sub_apply,restrict,eq,eq]
      exact sub_eq_zero.mpr (congrFun (congrFun (diff_total M d) i) a).symm
    · rw [value_sub,(value_zero_iff M _ (diff_homogeneous M hv)).mpr
        (by rw [total_diff]; exact hv),sub_zero]

/-- Changing finitely many terms of a homogeneous sequence does not change
its operation. For the proof, extend the difference of the compatible tails
to the left before invoking uniqueness. -/
theorem tail_eq (d e : Tuples M) (n : ℕ) (h : ∀ i ≥ n, d i = e i) :
    total M d n = total M e n := by
  funext b
  let z : ∀ i, Entry M b i := fun i => total M d i b - total M e i b
  have hz (i) (hi : n ≤ i) : pull M b (Nat.le_succ i) (z (i+1)) = z i := by
    have eq := congrFun (((congrFun (diff_total M d) i).trans (h i hi)).trans
      (congrFun (diff_total M e) i).symm) b
    change (show Entry M b i from total M d i b) - pull M b (Nat.le_succ i) (total M d (i+1) b) =
      (show Entry M b i from total M e i b) - pull M b (Nat.le_succ i) (total M e (i+1) b) at eq
    unfold z
    rw [map_sub]
    exact (show ∀ x y u v : Entry M b i, x - y = u - v → y - v = x - u from
      fun x y u v he => by rw [sub_eq_iff_eq_add.mp he]; abel) _ _ _ _ eq
  let t := fun i => pull M b (le_max_left i n) (z (max i n))
  have te (i) (hi : n ≤ i) : t i = z i := by
    have aux (k) (hk : i ≤ k) (e : k = i) : pull M b hk (z k) = z i := by
      subst k
      change (seq M b.val).map _ ≫ z i = _
      simp
    exact aux _ _ (max_eq_left hi)
  have tc (i) : pull M b (Nat.le_succ i) (t (i+1)) = t i := by
    by_cases hi : n ≤ i
    · rw [te _ (by omega),te _ hi,hz _ hi]
    · have eq : max (i+1) n = max i n := by omega
      unfold t
      rw [twice]
      exact (show ∀ k (hk : i ≤ k), k = max i n →
        pull M b hk (z k) = pull M b (le_max_left i n) (z (max i n))
        from fun k hk e => by subst k; rfl) _ _ eq
  exact sub_eq_zero.mp ((te n le_rfl).symm.trans (compatible_zero M b t tc n))

theorem value_tail (d e : Tuples M) (hd : Homogeneous M d) (he : Homogeneous M e)
    (n : ℕ) (h : ∀ i ≥ n, d i = e i) : value M d = value M e := by
  funext b
  rw [← value_at M b d hd n,← value_at M b e he n,tail_eq M d e n h]

def allowed (i : ℕ) : Submodule ℤ (Values M (connectedFamily B) i) where
  carrier := {v | Coherent M (connectedFamily B) v ∧ Null M (connectedFamily B) v ∧
    v a ∈ group M a i}
  zero_mem' := ⟨fun _ _ _ => by simp,fun _ => by simp,(group M a i).zero_mem⟩
  add_mem' := by
    rintro v u ⟨cv,nv,hv⟩ ⟨cu,nu,hu⟩
    refine ⟨fun b c f => ?_,fun b => ?_,(group M a i).add_mem hv hu⟩
    · rw [Pi.add_apply,Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cv b c f,cu b c f]
    · rw [Pi.add_apply,Preadditive.comp_add,nv b,nu b,zero_add]
  smul_mem' := by
    rintro m v ⟨c,n,h⟩
    refine ⟨fun b e f => ?_,fun b => ?_,(group M a i).smul_mem m h⟩
    · rw [Pi.smul_apply,Pi.smul_apply,Preadditive.zsmul_comp,Preadditive.comp_zsmul,c b e f]
    · rw [Pi.smul_apply,Preadditive.comp_zsmul,n b,smul_zero]

theorem good {d : Tuples M} (h : ∀ i, d i ∈ allowed M a i) : Homogeneous M d :=
  ⟨fun i => (h i).1, fun i => (h i).2.1⟩

def operations : Submodule ℤ (Operations M) :=
  (Submodule.pi Set.univ (allowed M a)).map
    ((AddMonoidHom.ofMapSub (value M) (value_sub M)).toIntLinearMap)

theorem operations_mem {u : Operations M} :
    u ∈ operations M a ↔ ∃ d : Tuples M, (∀ i, d i ∈ allowed M a i) ∧ value M d = u := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d,fun i => hd i (Set.mem_univ _),rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d,fun i _ => hd i,rfl⟩

include hp in
theorem fixed_rep :
    ∃ d : Tuples M, (∀ i, d i ∈ allowed M a i) ∧
      value M d = (fun b : Vertex B => defect M F w b.val.base) ∧ ∀ i, total M d i a = p i := by
  choose v c l e using fun i => hp i i le_rfl
  have he (i) : v i a = p i := by simpa [restrict] using e i
  refine ⟨diff M v,fun i => ?_,?_,?_⟩
  · obtain ⟨hc,hn⟩ := blockDiff_spec F M w v (fun i => ⟨c i,l i⟩) (Nat.le_succ i)
    refine ⟨hc,hn,(mem M a).mpr ?_⟩
    rw [diff,Pi.sub_apply,restrict,he,he]
    exact realized_diff F M w (Nat.le_succ i) (hp i) (hp (i+1))
  · unfold value
    rw [total_diff]
    exact funext (l 0)
  · rw [total_diff]
    exact he

include hp in
theorem fixed_mem : (fun b : Vertex B => defect M F w b.val.base) ∈ operations M a := by
  obtain ⟨d,h,e,_⟩ := fixed_rep M a p F w hp
  exact (operations_mem M a).mpr ⟨d,h,e⟩

omit [Preadditive H] in
private theorem finite_recursion {V : Type*} [AddCommGroup V] (n : ℕ) (m : ℕ → ℤ) (u : ℕ → V) :
    ∃ v : ℕ → V, ∀ k ≤ n, v k - m k • v (k+1) = u k := by
  induction n generalizing m u with
  | zero =>
    refine ⟨fun i => Nat.casesOn i (u 0) (fun _ => 0),?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun j => m (j+1)) (fun j => u (j+1))
    refine ⟨fun i => Nat.casesOn i (u 0 + m 0 • v 0) v,?_⟩
    rintro (_|k) hk
    · exact add_sub_cancel_right _ _
    · exact hv k (Nat.le_of_succ_le_succ hk)

/-- Any countable system of these recurrences can be solved inside
the same subgroup of natural operations, by finite recursion per column. -/
theorem recursion (m : ℕ → ℤ) (u : ℕ → Operations M) (hu : ∀ n, u n ∈ operations M a) :
    ∃ v : ℕ → Operations M, (∀ n, v n ∈ operations M a) ∧
      ∀ n, v n - m n • v (n+1) = u n := by
  choose d hd ed using fun n => (operations_mem M a).mp (hu n)
  choose t ht using fun i => finite_recursion i m
    (fun n => (⟨d n i,hd n i⟩ : allowed M a i))
  let z : ℕ → Tuples M := fun n i => (t i n).val
  have hz (n i) : z n i ∈ allowed M a i := (t i n).property
  refine ⟨fun n => value M (z n),fun n => (operations_mem M a).mpr ⟨z n,hz n,rfl⟩,?_⟩
  intro n
  let L' := (AddMonoidHom.ofMapSub (value M) (value_sub M)).toIntLinearMap
  change L' (z n) - m n • L' (z (n+1)) = u n
  rw [← map_smul,← map_sub,← ed n]
  apply value_tail M _ _ _ (good M a (hd n)) n
  · intro i hi
    exact congrArg Subtype.val (ht i n hi)
  · apply good M a
    intro i
    exact (allowed M a i).sub_mem (hz n i) ((allowed M a i).smul_mem _ (hz (n+1) i))


def representative (u : operations M a) : Tuples M :=
  ((operations_mem M a).mp u.property).choose

theorem represents (u : operations M a) :
    (∀ i, representative M a u i ∈ allowed M a i) ∧ value M (representative M a u) = u.val :=
  ((operations_mem M a).mp u.property).choose_spec

def residue (i : ℕ) (d : Tuples M) : Entry M a i ⧸ group M a i :=
  (group M a i).mkQ (total M d i a)

theorem residue_sub (i : ℕ) (d e : Tuples M) :
    residue M a i (d-e) = residue M a i d - residue M a i e := by
  rw [residue,residue,residue,total_sub,Pi.sub_apply,Pi.sub_apply,map_sub]

theorem residue_eq (i : ℕ) (d e : Tuples M) (hd : ∀ i, d i ∈ allowed M a i)
    (he : ∀ i, e i ∈ allowed M a i) (eq : value M d = value M e) :
    residue M a i d = residue M a i e := by
  have h (j) : (d-e) j ∈ allowed M a j := (allowed M a j).sub_mem (hd j) (he j)
  have hz : value M (d-e) = 0 := by rw [value_sub,eq,sub_self]
  have inv : invisible M a (value M (d-e)) := by
    rw [hz]
    refine ⟨(d-e)-(d-e),homogeneous_sub M (good M a h) (good M a h),?_,?_⟩
    · intro j
      simp
    · rw [value_sub,sub_self]
  apply sub_eq_zero.mp
  rw [← residue_sub,residue]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (((exact_at M a _ (good M a h) (fun j => (h j).2.2)).mp inv) i)

def classAt (i : ℕ) : operations M a →+ (Entry M a i ⧸ group M a i) :=
  AddMonoidHom.ofMapSub (fun u => residue M a i (representative M a u)) (by
    intro u v
    rw [← residue_sub]
    apply residue_eq M a i _ (representative M a u - representative M a v) (represents M a _).1
      (fun j => (allowed M a j).sub_mem ((represents M a u).1 j) ((represents M a v).1 j))
    rw [value_sub,(represents M a _).2,(represents M a _).2,(represents M a _).2]
    rfl)

theorem invisible_kernel (u : operations M a) :
    invisible M a u.val ↔ ∀ i, classAt M a i u = 0 := by
  obtain ⟨h,e⟩ := represents M a u
  have eq := exact_at M a _ (good M a h) (fun i => (h i).2.2)
  rw [e] at eq
  rw [eq]
  exact forall_congr' (fun i => (Submodule.Quotient.mk_eq_zero (group M a i)).symm)

include hp in
theorem class_fixed (i : ℕ) :
    classAt M a i ⟨_,fixed_mem M a p F w hp⟩ = (group M a i).mkQ (p i) := by
  obtain ⟨d,h,eq,he⟩ := fixed_rep M a p F w hp
  let u : operations M a := ⟨_,fixed_mem M a p F w hp⟩
  change residue M a i (representative M a u) = _
  rw [residue_eq M a i _ d (represents M a u).1 h ((represents M a u).2.trans eq.symm),
    residue,he]

omit [Preadditive H] in
private theorem integer_recursion (c : ℤ) (y : ℕ → ℤ)
    (hy : ∀ n, y n - ((c.natAbs + 2 : ℕ) : ℤ) * y (n+1) = c) : c = 0 := by
  obtain ⟨n,hn⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ => True)
    (fun i => (y i).natAbs) ⟨0,trivial⟩
  have le : (y n).natAbs ≤ (y (n+1)).natAbs := by
    rcases le_total (y n).natAbs (y (n+1)).natAbs with e | e
    · exact e
    · exact hn.2 trivial e
  have eq : ((c.natAbs + 2 : ℕ) : ℤ) * y (n+1) = y n - c := by
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp (hy n)).symm))
  have h := Int.natAbs_sub_le (y n) c
  rw [← eq,Int.natAbs_mul,Int.natAbs_natCast,Nat.add_mul,two_mul] at h
  by_cases e : (y (n+1)).natAbs = 0
  · have h0 : y (n+1) = 0 := by omega
    rw [h0,mul_zero] at eq
    omega
  · have he := Nat.mul_le_mul_left c.natAbs (show 1 ≤ (y (n+1)).natAbs by omega)
    omega

theorem no_integer_character (f : operations M a →+ ℤ) (u : operations M a) :
    f u = 0 := by
  let m := ((f u).natAbs + 2 : ℕ)
  obtain ⟨v,hv,e⟩ := recursion M a (fun _ => (m : ℤ)) (fun _ => u.val) (fun _ => u.property)
  let z : ℕ → operations M a := fun i => ⟨v i,hv i⟩
  apply integer_recursion (f u) (fun i => f (z i))
  intro i
  have h : z i - (m : ℤ) • z (i+1) = u := Subtype.ext (e i)
  have t := congrArg f h
  rw [map_sub,map_zsmul,zsmul_eq_mul] at t
  exact t

include hp in
theorem fixed_test (i : ℕ) (f : (Entry M a i ⧸ group M a i) →+ ℤ) :
    f ((group M a i).mkQ (p i)) = 0 := by
  rw [← class_fixed M a p F w hp i]
  exact no_integer_character M a (f.comp (classAt M a i)) _

include hp in
theorem of_integer_detection
    (detect : ∀ (i : ℕ) (q : Entry M a i ⧸ group M a i),
      (∀ f : (Entry M a i ⧸ group M a i) →+ ℤ, f q = 0) → q = 0) :
    Solvable M a p := by
  apply (solvable_iff M a p).mpr
  intro i
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (detect i _ (fixed_test M a p F w hp i))

abbrev EntryQuotient (i : ℕ) := Entry M a i ⧸ group M a i

def restriction {i j : ℕ} (h : i ≤ j) : EntryQuotient M a j →ₗ[ℤ] EntryQuotient M a i :=
  (group M a j).mapQ (group M a i) (pull M a h)
    (fun _ e => (mem M a).mpr (persistent_restrict M h ((mem M a).mp e)))

theorem compatible_class (u : operations M a) {i j : ℕ} (h : i ≤ j) :
    restriction M a h (classAt M a j u) = classAt M a i u := by
  let d := representative M a u
  have hd := (represents M a u).1
  symm
  apply (Submodule.Quotient.eq (group M a i)).mpr
  exact partial_sum M a d (fun k => (hd k).2.2) h

/-- The inverse limit of the quotient tower is exactly the image of the
natural operations constructed above. Arbitrary representatives can be
realized simultaneously as the selected entries of one total. -/
theorem realize_classes (q : ∀ i, Entry M a i)
    (hq : ∀ i, q i - pull M a (Nat.le_succ i) (q (i+1)) ∈ group M a i) :
    ∃ d : Tuples M, (∀ i, d i ∈ allowed M a i) ∧ ∀ i, total M d i a = q i := by
  choose d c n e using fun i => ((mem M a).mp (hq i)) i le_rfl
  have eq (i) : d i a = q i - pull M a (Nat.le_succ i) (q (i+1)) := by
    simpa [restrict] using e i
  refine ⟨d,fun i => ⟨c i,n i,(eq i).symm ▸ hq i⟩,?_⟩
  have hh := compatible_zero M a (fun i => (show Entry M a i from total M d i a) - q i) (by
    intro i
    have h : (show Entry M a i from total M d i a) -
        pull M a (Nat.le_succ i) (total M d (i+1) a) =
        q i - pull M a (Nat.le_succ i) (q (i+1)) :=
      (congrFun (congrFun (diff_total M d) i) a).trans (eq i)
    change pull M a (Nat.le_succ i) _ = _
    rw [map_sub]
    exact (show ∀ x y u v : Entry M a i, x - y = u - v → y - v = x - u from
      fun x y u v he => by rw [sub_eq_iff_eq_add.mp he]; abel) _ _ _ _ h)
  exact fun i => sub_eq_zero.mp (hh i)

theorem class_range (r : ∀ i, EntryQuotient M a i) :
    (∃ u : operations M a, ∀ i, classAt M a i u = r i) ↔
      ∀ i, restriction M a (Nat.le_succ i) (r (i+1)) = r i := by
  constructor
  · rintro ⟨u,e⟩ i
    rw [← e,← e,compatible_class]
  · intro h
    choose q eq using fun i => (group M a i).mkQ_surjective (r i)
    have hq (i) : q i - pull M a (Nat.le_succ i) (q (i+1)) ∈ group M a i := by
      apply (Submodule.Quotient.eq (group M a i)).mp
      exact (eq i).trans ((h i).symm.trans
        (congrArg (restriction M a (Nat.le_succ i)) (eq (i+1)).symm))
    obtain ⟨d,hd,he⟩ := realize_classes M a q hq
    let u : operations M a := ⟨value M d,(operations_mem M a).mpr ⟨d,hd,rfl⟩⟩
    refine ⟨u,fun i => ?_⟩
    change residue M a i (representative M a u) = _
    rw [residue_eq M a i _ d (represents M a u).1 hd (represents M a u).2,residue,he]
    exact eq i

open Filter Topology TopologicalSpace

omit [Preadditive H] in
theorem tail_character_zero {A : Type*} [AddCommGroup A] [Countable A]
    (f : (ℕ → ℤ) →+ A)
    (tail : ∀ x y n, (∀ i ≥ n, x i = y i) → f x = f y)
    (hb : BaireMeasurableSet {x | f x = 0}) (x : ℕ → ℤ) : f x = 0 := by
  have hn : ¬ IsMeagre {x | f x = 0} := by
    intro hm
    have fibers (y : A) : IsMeagre {z | f z = y} := by
      by_cases he : ∃ t, f t = y
      · obtain ⟨t,rfl⟩ := he
        let g := Homeomorph.addRight (-t)
        have eq : {z | f z = f t} = g ⁻¹' {z | f z = 0} := by
          ext z
          change f z = f t ↔ f (z + -t) = 0
          rw [← sub_eq_add_neg,map_sub,sub_eq_zero]
        rw [eq]
        exact hm.preimage_of_isOpenMap g.continuous g.isOpenMap
      · have eq : {z | f z = y} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => he ⟨z,hz⟩
        rw [eq]
        exact hm.mono (Set.empty_subset _)
    apply not_isMeagre_of_isOpen isOpen_univ (Set.univ_nonempty (α := ℕ → ℤ))
    exact (isMeagre_iUnion fibers).mono (fun z _ => Set.mem_iUnion.mpr ⟨f z,rfl⟩)
  obtain ⟨u,hu,e⟩ := hb.residualEq_isOpen
  have ne : u.Nonempty := by
    by_contra h
    apply hn
    exact e.mono fun z hz hz' => h ⟨z,Eq.mp hz hz'⟩
  obtain ⟨b,hb'⟩ := ne
  let t : ℕ → ℕ → ℤ := fun n i => if i < n then 0 else x i
  have ht : Tendsto t atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [t,hn]
  obtain ⟨n,hn'⟩ := ((tendsto_const_nhds (x := b) |>.add ht).eventually
    (hu.mem_nhds (show b + (0 : ℕ → ℤ) ∈ u by simpa using hb'))).exists
  let g := Homeomorph.addRight (t n)
  have eg := (tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually e
  obtain ⟨z,⟨h1,h2⟩,h3,h4⟩ := (dense_of_mem_residual (e.and eg)).inter_open_nonempty
    (u ∩ g ⁻¹' u) (hu.inter (hu.preimage g.continuous)) ⟨b,hb',hn'⟩
  have hz : f z = 0 := Eq.mpr h3 h1
  have hzt : f (z + t n) = 0 := Eq.mpr h4 h2
  rw [map_add,hz,zero_add] at hzt
  exact (tail x (t n) n (fun i hi => by simp [t,not_lt.mpr hi])).trans hzt

def weight (d : Tuples M) (c : ℕ → ℤ) : Tuples M := fun i => c i • d i

theorem weight_mem {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i) (c : ℕ → ℤ) (i : ℕ) :
    weight M d c i ∈ allowed M a i := (allowed M a i).smul_mem (c i) (hd i)

def weightedTotal (d : Tuples M) (i : ℕ) : (ℕ → ℤ) →+ Entry M a i :=
  AddMonoidHom.ofMapSub (fun c => total M (weight M d c) i a) (by
    intro c b
    have e : weight M d (c-b) = weight M d c - weight M d b := by
      funext k
      simp only [weight,Pi.sub_apply,sub_smul]
    rw [e,total_sub]
    rfl)

theorem weighted_tail {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i) (i : ℕ)
    (c b : ℕ → ℤ) (n : ℕ) (he : ∀ k ≥ n, c k = b k) :
    weightedTotal M a d i c - weightedTotal M a d i b ∈ group M a i := by
  apply (Submodule.Quotient.eq (group M a i)).mp
  apply residue_eq M a i _ _ (weight_mem M a hd c) (weight_mem M a hd b)
  apply value_tail M _ _ (good M a (weight_mem M a hd c)) (good M a (weight_mem M a hd b)) n
  intro k hk
  simp only [weight,he k hk]

abbrev Test (i j : ℕ) := CharacterModule (Entry M a i ⧸ images M a i j)

def evaluate (d : Tuples M) {i j : ℕ} (χ : Test M a i j) : (ℕ → ℤ) →+ AddCircle (1 : ℚ) :=
  (show (Entry M a i ⧸ images M a i j) →+ AddCircle (1 : ℚ) from χ).comp
    ((images M a i j).mkQ.toAddMonoidHom.comp (weightedTotal M a d i))

theorem evaluate_zero {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i)
    {i j : ℕ} (χ : Test M a i j)
    (hb : BaireMeasurableSet {c | evaluate M a d χ c = 0}) (c : ℕ → ℤ) :
    evaluate M a d χ c = 0 := by
  haveI : Countable (AddCircle (1 : ℚ)) :=
    Function.Surjective.countable (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))
  refine tail_character_zero (evaluate M a d χ) ?_ hb c
  intro x y n he
  apply congrArg (fun z => χ z)
  exact (Submodule.Quotient.eq (images M a i j)).mpr
    ((show group M a i ≤ images M a i j from iInf_le _ j) (weighted_tail M a hd i x y n he))

include hp in
theorem evaluate_one {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i)
    (he : value M d = fun b : Vertex B => defect M F w b.val.base)
    {i j : ℕ} (χ : Test M a i j) :
    evaluate M a d χ (fun _ => 1) = χ ((images M a i j).mkQ (p i)) := by
  obtain ⟨e,he',ev,et⟩ := fixed_rep M a p F w hp
  have h := (Submodule.Quotient.eq (group M a i)).mp
    (residue_eq M a i d e hd he' (he.trans ev.symm))
  change total M d i a - total M e i a ∈ group M a i at h
  rw [et] at h
  change χ ((images M a i j).mkQ (total M (weight M d (fun _ => 1)) i a)) = _
  rw [show weight M d (fun _ => 1) = d by funext k; simp [weight]]
  exact congrArg (fun z => χ z) ((Submodule.Quotient.eq (images M a i j)).mpr
    ((show group M a i ≤ images M a i j from iInf_le _ j) h))

include hp in
theorem nonmeasurable_test (bad : ¬ Solvable M a p) :
    ∃ i j : ℕ, i ≤ j ∧ ∃ χ : Test M a i j, χ ((images M a i j).mkQ (p i)) ≠ 0 ∧
      ∀ d : Tuples M, (∀ k, d k ∈ allowed M a k) →
        value M d = (fun b : Vertex B => defect M F w b.val.base) →
        ¬ BaireMeasurableSet {c | evaluate M a d χ c = 0} := by
  rw [solvable_iff] at bad
  obtain ⟨i,hi⟩ := not_forall.mp bad
  rw [mem,persistent] at hi
  obtain ⟨j,hj⟩ := not_forall.mp hi
  obtain ⟨h,hq⟩ := not_forall.mp hj
  have hn : (images M a i j).mkQ (p i) ≠ 0 := fun e =>
    hq ((images_mem_of_le M h).mp ((Submodule.Quotient.mk_eq_zero _).mp e))
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hn
  refine ⟨i,j,h,χ,hχ,?_⟩
  intro d hd he hb
  exact hχ ((evaluate_one M a p F w hp hd he χ).symm.trans (evaluate_zero M a hd χ hb _))

/- It suffices to find separate representatives for the individual tests. -/
include hp in
theorem solvable_iff_baire :
    Solvable M a p ↔
    ∀ i j : ℕ, i ≤ j → ∀ χ : Test M a i j,
      ∃ d : Tuples M, (∀ k, d k ∈ allowed M a k) ∧
        value M d = (fun b : Vertex B => defect M F w b.val.base) ∧
        BaireMeasurableSet {c | evaluate M a d χ c = 0} := by
  constructor
  · intro h i j _ χ
    obtain ⟨d,hd,hz,he⟩ := (solvable_iff_invisible M a p F w hp).mp h
    refine ⟨d,fun k => ⟨hd.1 k,hd.2 k,?_⟩,he,?_⟩
    · rw [hz]
      exact (group M a k).zero_mem
    have eq : {c | evaluate M a d χ c = 0} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      have ht := total_zero_at M a (weight M d c) (fun k => by
        rw [weight,Pi.smul_apply,hz,smul_zero]) i
      change χ ((images M a i j).mkQ (total M (weight M d c) i a)) = 0
      rw [ht,map_zero,map_zero]
    rw [eq]
    exact isOpen_univ.baireMeasurableSet
  · intro h
    by_contra bad
    obtain ⟨i,j,hij,χ,_,hn⟩ := nonmeasurable_test M a p F w hp bad
    obtain ⟨d,hd,he,hb⟩ := h i j hij χ
    exact hn d hd he hb

/- Restrict the affine spaces p_j + P_j. At each step fix the previous
source restriction, and then successively fix the target quotients. -/
def center (i j : ℕ) : Entry M a i :=
  pull M a (le_max_left i j) (p (max i j))

def approx (i j : ℕ) (q : Entry M a i) : Prop :=
  q - center M a p i j ∈ future M a i j

theorem approx_iff {i j : ℕ} (h : i ≤ j) (q : Entry M a i) :
    approx M a p i j q ↔ ∃ v : Entry M a j, v - p j ∈ group M a j ∧ pull M a h v = q := by
  have hc : center M a p i j = pull M a h (p j) := by
    exact (show ∀ k (e : i ≤ k), k = j → pull M a e (p k) = pull M a h (p j) from
      fun k e he => by subst k; rfl) _ _ (max_eq_right h)
  rw [approx,hc,future_eq M a h]
  constructor
  · rintro ⟨v,hv,ev⟩
    exact ⟨v + p j,by simpa using hv,by rw [map_add,ev,sub_add_cancel]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v - p j,hv,map_sub _ _ _⟩

include hp in
theorem approx_mono {i j l : ℕ} (h : j ≤ l) {q : Entry M a i}
    (hq : approx M a p i l q) : approx M a p i j q := by
  have e := max_le_max_left i h
  have d : center M a p i l - center M a p i j ∈ future M a i j := by
    refine ⟨pull M a e (p (max i l)) - p (max i j),?_,?_⟩
    · rw [← neg_sub]
      exact (group M a _).neg_mem ((mem M a).mpr
        (realized_diff F M w e (hp _) (hp _)))
    · rw [map_sub,twice]
      rfl
  have m := (future M a i j).add_mem (anti M a i h hq) d
  rw [sub_add_sub_cancel] at m
  exact m

def fiber (i : ℕ) (s : tailObj M a i ⟶ M.T a.val.base) (j : ℕ) (q : Entry M a i) : Prop :=
  approx M a p i j q ∧ Layers.step M a i ≫ q = s

include hp in
theorem blocked (bad : ¬ Solvable M a p) :
    ∃ i, ∃ s : tailObj M a i ⟶ M.T a.val.base,
      (∀ j, ∃ q, fiber M a p i s j q) ∧ ¬ ∃ q, ∀ j, fiber M a p i s j q := by
  by_contra h
  have complete (i) (s : tailObj M a i ⟶ M.T a.val.base)
      (e : ∀ j, ∃ q, fiber M a p i s j q) : ∃ q, ∀ j, fiber M a p i s j q :=
    by_contra fun hn => h ⟨i,s,e,hn⟩
  let R (i : ℕ) := {q : Entry M a i // ∀ j, approx M a p i j q}
  have start : Nonempty (R 0) := by
    obtain ⟨q,hq⟩ := complete 0 (defect M F w a.val.base) (by
      intro j
      refine ⟨pull M a (Nat.zero_le j) (p j),
        (approx_iff M a p (Nat.zero_le j) _).mpr ⟨p j,by simp,rfl⟩,?_⟩
      obtain ⟨z,_,hz,ez⟩ := hp j j le_rfl
      have ze : z a = p j := by simpa [restrict] using ez
      change inc (layerCone M a.val.base) ⟨0⟩ ≫ (seq M a.val).map _ ≫ p j = _
      rw [← Category.assoc,seq_inc,← ze]
      exact hz a)
    exact ⟨q,fun j => (hq j).1⟩
  have advanceR (i : ℕ) (q : R i) : ∃ v : R (i+1), pull M a (Nat.le_succ i) v.val = q.val := by
    obtain ⟨v,hv⟩ := complete (i+1) q.val (by
      intro j
      let l := max (i+1) j
      have e : i+1 ≤ l := le_max_left _ _
      obtain ⟨u,hu,eu⟩ := (approx_iff M a p (Nat.le_of_succ_le e) _).mp (q.property l)
      refine ⟨pull M a e u,approx_mono M a p F w hp (le_max_right _ _)
        ((approx_iff M a p e _).mpr ⟨u,hu,rfl⟩),?_⟩
      exact (twice M a (Nat.le_succ i) e u).trans eu)
    exact ⟨⟨v,fun j => (hv j).1⟩,(hv 0).2⟩
  choose f hf using advanceR
  let z : ∀ i, R i := Nat.rec (Classical.choice start) f
  have hz := compatible_zero M a (fun i => (z i).val) (fun i => hf i (z i))
  apply bad
  apply (solvable_iff M a p).mpr
  intro i
  obtain ⟨v,hv,ev⟩ := (approx_iff M a p (le_refl i) _).mp ((z i).property i)
  have he : v = 0 := by
    simpa [pull,pre] using (ev.trans (hz i))
  simpa [he] using hv

theorem fiber_sub {i : ℕ} {s : tailObj M a i ⟶ M.T a.val.base} {j : ℕ}
    {q r} (hq : fiber M a p i s j q) (hr : fiber M a p i s j r) :
    q-r ∈ row M a i j := by
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · simpa using (future M a i j).sub_mem hq.1 hr.1
  · change Layers.step M a i ≫ (q-r) = 0
    rw [Preadditive.comp_sub,hq.2,hr.2,sub_self]

theorem fiber_add {i : ℕ} {s : tailObj M a i ⟶ M.T a.val.base} {j : ℕ}
    {q r} (hq : fiber M a p i s j q) (hr : r ∈ row M a i j) :
    fiber M a p i s j (q+r) := by
  refine ⟨?_,?_⟩
  · rw [approx,add_sub_right_comm]
    exact (future M a i j).add_mem hq.1 hr.1
  · have e : Layers.step M a i ≫ r = 0 := LinearMap.mem_ker.mp hr.2
    rw [Preadditive.comp_add,hq.2,e,add_zero]

def common (i : ℕ) (s : tailObj M a i ⟶ M.T a.val.base) (k : ℕ) : Prop :=
  ∃ z : (seq M a.val).obj i ⟶ tailObj M a k,
    ∀ j, ∃ q, fiber M a p i s j q ∧ q ≫ quotient M a k = z

include hp in
theorem last_gap (bad : ¬ Solvable M a p) :
    ∃ i k, k ≤ i ∧ ∃ s : tailObj M a i ⟶ M.T a.val.base,
      ¬ common M a p i s k ∧ common M a p i s (k+1) := by
  obtain ⟨i,s,ex,hn⟩ := blocked M a p F w hp bad
  have top : common M a p i s (i+1) := by
    obtain ⟨v,hv⟩ := ex 0
    refine ⟨v ≫ quotient M a (i+1),?_⟩
    intro j
    obtain ⟨q,hq⟩ := ex j
    refine ⟨q,hq,?_⟩
    have h := (fiber_sub M a p
      (show fiber M a p i s 0 q from ⟨approx_mono M a p F w hp (Nat.zero_le j) hq.1,hq.2⟩) hv).1
    have e := (mem M a).mp (within M a i 0 h)
    have hz := boundaryRange_zero M w _ (proj_boundary M _ (e i le_rfl))
    rw [Preadditive.sub_comp] at hz
    exact sub_eq_zero.mp hz
  by_contra gap
  have go (k : ℕ) (hk : k ≤ i+1) : common M a p i s k := by
    induction hk using Nat.decreasingInduction with
    | self => exact top
    | of_succ k hk ih =>
      by_contra h
      exact gap ⟨i,k,by omega,s,h,ih⟩
  obtain ⟨z,hz⟩ := go 0 (Nat.zero_le _)
  apply hn
  refine ⟨z,fun j => ?_⟩
  obtain ⟨q,hq,rfl⟩ := hz j
  simpa [quotient] using hq

include hp in
/-- The approximations can have a fixed previous source restriction and
a fixed next target quotient. Every difference comes from the same two
cell layers, but no single map realizes all the required cosets. -/
theorem missing_limit (bad : ¬ Solvable M a p) :
    ∃ i k, k ≤ i ∧ ∃ (s : tailObj M a i ⟶ M.T a.val.base) (q : ℕ → Entry M a i),
      (∀ j, fiber M a p i s j (q j)) ∧
      (∀ j l, j ≤ l → (q l - q j) ≫ quotient M a k ∈ piece M a i k j) ∧
      ¬ ∃ t : (seq M a.val).obj i ⟶ tailObj M a k,
        ∀ j, t - q j ≫ quotient M a k ∈ piece M a i k j := by
  obtain ⟨i,k,hk,s,hn,z,hz⟩ := last_gap M a p F w hp bad
  choose q hq eq using hz
  refine ⟨i,k,hk,s,q,hq,?_,?_⟩
  · intro j l e
    refine ⟨⟨q l - q j,?_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    · exact fiber_sub M a p ⟨approx_mono M a p F w hp e (hq l).1,(hq l).2⟩ (hq j)
    · change ((q l - q j) ≫ quotient M a k) ≫ Layers.step M a k = 0
      rw [Category.assoc,Layers.next,Preadditive.sub_comp,eq,eq,sub_self]
  · rintro ⟨t,ht⟩
    apply hn
    refine ⟨t,fun j => ?_⟩
    obtain ⟨v,hv,ev⟩ := (ht j).1
    change v ≫ quotient M a k = _ at ev
    refine ⟨q j + v,fiber_add M a p (hq j) hv,?_⟩
    rw [Preadditive.add_comp,ev]
    abel

/-- The filtration on one cell mapping group induced by future persistent
images, with the next target step required to vanish. -/
def cellFiltration (i k j : ℕ) : Submodule ℤ (sourceCell M a i ⟶ tailObj M a k) :=
  (piece M a i k j).comap (pre (fromTail M a i))

include hp in
theorem incomplete_cells (bad : ¬ Solvable M a p) :
    ∃ i k, k ≤ i ∧ ∃ t : ℕ → (sourceCell M a i ⟶ tailObj M a k),
      (∀ j l, j ≤ l → t l - t j ∈ cellFiltration M a i k j) ∧
      (∀ j, ∀ l (e : i ≤ l), ∃ u : sl M a l ⟶ tailObj M a k,
        suspendedStep M a e ≫ u = cellProjection M a i ≫ t j) ∧
      ¬ ∃ v, ∀ j, v - t j ∈ cellFiltration M a i k j := by
  obtain ⟨i,k,hk,s,q,_,hd,hn⟩ := missing_limit M a p F w hp bad
  choose t ht using fun j => (witness M a (hd 0 j (Nat.zero_le _))).1
  refine ⟨i,k,hk,t,?_,?_,?_⟩
  · intro j l e
    change fromTail M a i ≫ (t l - t j) ∈ piece M a i k j
    rw [Preadditive.comp_sub,ht,ht,← Preadditive.sub_comp,sub_sub_sub_cancel_right]
    exact hd j l e
  · intro j l e
    obtain ⟨v,hv,ev⟩ := (hd 0 j (Nat.zero_le _)).1
    apply extend_rep M a (within M a i 0 hv.1) (quotient M a k) _ _ e
    have ec : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
      cases i with
      | zero => exact Category.comp_id _
      | succ i => rfl
    rw [← Category.assoc,ec,ht]
    exact ev.symm
  · rintro ⟨v,hv⟩
    apply hn
    refine ⟨fromTail M a i ≫ v + q 0 ≫ quotient M a k,fun j => ?_⟩
    have h : fromTail M a i ≫ (v-t j) ∈ piece M a i k j := hv j
    rw [Preadditive.comp_sub,ht,Preadditive.sub_comp] at h
    convert h using 1
    abel


theorem cell_extension {i k j : ℕ} (h : i ≤ j)
    (t : sourceCell M a i ⟶ tailObj M a k) :
    t ∈ cellFiltration M a i k j ↔
      (fromTail M a i ≫ t) ≫ Layers.step M a k = 0 ∧
      ∃ (q : Entry M a j) (u : sl M a j ⟶ tailObj M a k),
        q ∈ group M a j ∧ Layers.step M a i ≫ pull M a h q = 0 ∧
        suspendedStep M a h ≫ u = cellProjection M a i ≫ t ∧
        bd (layerCone M a.val.base) ⟨j⟩ ≫ u = q ≫ quotient M a k ∧
        ∀ l (e : j ≤ l), ∃ v : sl M a l ⟶ tailObj M a k, suspendedStep M a e ≫ v = u := by
  have ec : bd (layerCone M a.val.base) ⟨i⟩ ≫ cellProjection M a i = fromTail M a i := by
    cases i with
    | zero => exact Category.comp_id _
    | succ i => rfl
  change fromTail M a i ≫ t ∈ piece M a i k j ↔ _
  rw [piece,column,row,future_eq M a h]
  constructor
  · rintro ⟨⟨_,⟨⟨q,hq,rfl⟩,hr⟩,he⟩,hk⟩
    have hn : inc (layerCone M a.val.base) ⟨j⟩ ≫ q = 0 := by
      obtain ⟨z,_,nz,ez⟩ := (mem M a).mp hq j le_rfl
      rw [← ez]
      exact restrict_null M (connectedFamily B) le_rfl nz a
    obtain ⟨u,hu,hb⟩ := lift_boundary M a h q hn (quotient M a k) (cellProjection M a i ≫ t)
      (by rw [← Category.assoc,ec]; exact he.symm)
    exact ⟨LinearMap.mem_ker.mp hk,q,u,hq,LinearMap.mem_ker.mp hr,hu,hb,
      fun _ e => extend_rep M a hq _ u hb e⟩
  · rintro ⟨hk,q,u,hq,hr,hu,hb,_⟩
    refine ⟨⟨_,⟨⟨q,hq,rfl⟩,LinearMap.mem_ker.mpr hr⟩,?_⟩,LinearMap.mem_ker.mpr hk⟩
    change ((seq M a.val).map (homOfLE h) ≫ q) ≫ quotient M a k = _
    rw [Category.assoc,← hb,← Category.assoc,slide,Category.assoc,hu,← Category.assoc,ec]

/-- Countably many copies of the target Thom spectrum. -/
structure Copies where
  obj : H
  ι : ℕ → (M.T a.val.base ⟶ obj)
  colim : IsColimit (Cofan.mk obj ι)

def copies : Copies M a := by
  classical
  have e : Nonempty (Copies M a) := by
    obtain ⟨C,_,_,_,b,_,⟨hb⟩⟩ := Compactness.derivedWedge
      (fun _ : ℕ => (M.obj a.val.base).E)
    exact ⟨⟨_,b,hb⟩⟩
  exact Classical.choice e

abbrev W : H := (copies M a).obj
abbrev inj (i : ℕ) : M.T a.val.base ⟶ W M a := (copies M a).ι i

def combine {Z : H} (v : ℕ → (M.T a.val.base ⟶ Z)) : W M a ⟶ Z :=
  Cofan.IsColimit.desc (copies M a).colim v

theorem inj_combine {Z : H} (v : ℕ → (M.T a.val.base ⟶ Z)) (i : ℕ) :
    inj M a i ≫ combine M a v = v i :=
  Cofan.IsColimit.fac (copies M a).colim v i

def pack (d : Tuples M) (i : ℕ) : (seq M a.val).obj i ⟶ W M a :=
  (sum_exists M a (fun j => d j a ≫ inj M a j)).choose i

theorem pack_step (d : Tuples M) (i : ℕ) :
    pack M a d i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ pack M a d (i+1) =
      d i a ≫ inj M a i :=
  (sum_exists M a (fun j => d j a ≫ inj M a j)).choose_spec i

theorem sum_unique {Z : H} (x y : ∀ i, (seq M a.val).obj i ⟶ Z)
    (h : ∀ i, x i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ x (i+1) =
      y i - (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ y (i+1)) :
    ∀ i, x i = y i := by
  have hz := compatible_zero M a (fun i => x i - y i) (by
    intro i
    change (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ (x (i+1) - y (i+1)) = x i - y i
    rw [Preadditive.comp_sub,sub_eq_iff_eq_add.mp (h i)]
    abel)
  exact fun i => sub_eq_zero.mp (hz i)

theorem pack_natural {b : Vertex B} (u : Arrow a.val b.val)
    (d : Tuples M) (hd : Natural M d) :
    ∀ i, pack M a d i ≫ combine M a (fun j => M.arrow u.mor ≫ inj M b j) =
      coneMap M u i ≫ pack M b d i := by
  apply sum_unique M a
  intro i
  let v := combine M a (fun j => M.arrow u.mor ≫ inj M b j)
  have hl := congrArg (· ≫ v) (pack_step M a d i)
  have hr := congrArg (coneMap M u i ≫ ·) (pack_step M b d i)
  simp only [v,Preadditive.sub_comp,Category.assoc,inj_combine,← Category.assoc (d i a),
    hd i a b u] at hl
  rw [Preadditive.comp_sub,← Category.assoc,seq_comm,Category.assoc] at hr
  exact hl.trans hr.symm

def linearFold (c : ℕ → ℤ) : W M a ⟶ M.T a.val.base :=
  combine M a (fun i => c i • 𝟙 _)

theorem pack_fold (d : Tuples M) (c : ℕ → ℤ) :
    ∀ i, pack M a d i ≫ linearFold M a c = total M (weight M d c) i a := by
  apply sum_unique M a
  intro i
  have hl := congrArg (· ≫ linearFold M a c) (pack_step M a d i)
  simp only [linearFold,Preadditive.sub_comp,Category.assoc,inj_combine,
    Preadditive.comp_zsmul] at hl
  have h₁ : d i a ≫ 𝟙 (M.T a.val.base) = d i a := Category.comp_id _
  rw [h₁] at hl
  exact hl.trans (congrFun (congrFun (diff_total M (weight M d c)) i) a).symm

theorem pack_phantom {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i)
    (i : ℕ) (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M a.val).obj i) :
    f ≫ pack M a d i = 0 := by
  have step (j : ℕ) (h : i ≤ j) :
      f ≫ (seq M a.val).map (homOfLE h) ≫ pack M a d j = f ≫ pack M a d i := by
    induction j,h using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      rw [← ih,Subsingleton.elim (homOfLE _) (homOfLE h ≫ homOfLE (Nat.le_succ j)),
        Functor.map_comp,Category.assoc,← sub_eq_zero,← Preadditive.comp_sub,
        ← Preadditive.comp_sub,← neg_sub,pack_step,Preadditive.comp_neg,Preadditive.comp_neg,
        ← Category.assoc _ (d j a),← Category.assoc f,← Category.assoc f]
      have hh : (f ≫ (seq M a.val).map (homOfLE h)) ≫ d j a = 0 :=
        persistent_phantom M ((mem M a).mp (hd j).2.2) A ha _
      rw [hh,zero_comp,neg_zero]
  obtain ⟨j,h,e⟩ := compact_dies M a i A ha f
  rw [← step j h,← Category.assoc,e,zero_comp]

def aggregate (d : Tuples M) : M.T a.val.base ⟶ W M a :=
  inc (layerCone M a.val.base) ⟨0⟩ ≫ pack M a d 0

theorem aggregate_fold (d : Tuples M) (c : ℕ → ℤ) :
    aggregate M a d ≫ linearFold M a c = value M (weight M d c) a := by
  rw [aggregate,Category.assoc,pack_fold]
  rfl

theorem aggregate_natural {b : Vertex B} (u : Arrow a.val b.val)
    (d : Tuples M) (hd : Natural M d) :
    aggregate M a d ≫ combine M a (fun j => M.arrow u.mor ≫ inj M b j) =
      M.arrow u.mor ≫ aggregate M b d := by
  rw [aggregate,Category.assoc,pack_natural M a u d hd,← Category.assoc,
    cone_inc,Category.assoc,aggregate]

theorem aggregate_finite {d : Tuples M} (hd : ∀ i, d i ∈ allowed M a i)
    (b : Vertex B) (c : ℕ → ℤ) (n : ℕ) (hc : ∀ i ≥ n, c i = 0) :
    aggregate M b d ≫ linearFold M b c = 0 := by
  rw [aggregate_fold]
  have hz : Homogeneous M (0 : Tuples M) := good M a (fun i => (allowed M a i).zero_mem)
  rw [value_tail M _ 0 (good M a (weight_mem M a hd c)) hz n
    (fun i hi => by simp [weight,hc i hi])]
  have e : value M 0 = 0 := by simpa using value_sub M d d
  rw [e]
  rfl

end Persistent

/-- Persistent primitives correspond to coherent lifts vanishing at the selected vertex. -/
theorem persistent_reduction :
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : {U : Object B // PathConnectedSpace U.base.X})
        (p : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base),
        (∀ i, Realized M F w G a i (p i)) →
        ((∃ y : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base,
          (∀ i j (h : i ≤ j), y i ∈ projected M G a h) ∧
          ∀ i, y i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ y (i+1) =
            p i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ p (i+1)) ↔
        ∀ i, ∃ v : Values M G i, Coherent M G v ∧ Lifts M F w G v ∧ v a = 0) := by
  intro B F M w inst G x hx a p hp
  exact (Persistent.solvable_iff_invisible M a p F w hp).trans
    (Persistent.invisible_iff M a F w)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

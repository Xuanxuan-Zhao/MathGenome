import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftDeepReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftWindows

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers Windows
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace DeepCoefficients
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

/-- Only subtowers of the deep part of a single cell piece are tested. -/
def Test (i k : ℕ) : Prop :=
  ∀ A : ℕ → Submodule ℤ ((seq M a.val).obj i ⟶ tailObj M a k), Antitone A →
    (∀ j, A j ≤ pieces M a i k j ⊓ deep M a i (tailObj M a k)) → CosetComplete A

theorem columns_complete (w : M.Invariance) (i : ℕ) (ht : ∀ k ≤ i, Test M a i k)
    (k : ℕ) (hk : k ≤ i+1)
    (A : ℕ → Submodule ℤ ((seq M a.val).obj i ⟶ tailObj M a k)) (ha : Antitone A)
    (hs : ∀ j, A j ≤ columns M a i k j ⊓ deep M a i (tailObj M a k)) :
    CosetComplete A := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro z hz
    refine ⟨z 0,fun n => ?_⟩
    have e : z n - z 0 = 0 := by
      obtain ⟨v,hv,eq⟩ := (hs 0 (hz 0 n (Nat.zero_le n))).1
      rw [← eq]
      exact boundaryRange_zero M w _ (proj_boundary M _ ((images_mem M).mp hv.1))
    rw [sub_eq_zero.mp e,sub_self]
    exact Submodule.zero_mem _
  | of_succ k h ih =>
    apply complete_extension A ha (post (Layers.step M a k))
    · apply ih _ (fun _ _ e => Submodule.map_mono (ha e))
      intro j
      apply le_inf
      · rw [← columns_step]
        exact Submodule.map_mono (le_trans (hs j) inf_le_left)
      · rintro _ ⟨v,hv,rfl⟩ l e
        obtain ⟨t,et⟩ := (hs j hv).2 l e
        refine ⟨t ≫ Layers.step M a k,?_⟩
        change v ≫ Layers.step M a k = _
        rw [et,Category.assoc]
    · apply ht k (by omega) _ (fun _ _ e => inf_le_inf_right _ (ha e))
      exact fun j _ hq => ⟨⟨(hs j hq.1).1,hq.2⟩,(hs j hq.1).2⟩

theorem rows_complete (w : M.Invariance) (i : ℕ) (ht : ∀ k ≤ i, Test M a i k)
    (A : ℕ → Submodule ℤ (Entry M a i)) (ha : Antitone A)
    (hs : ∀ j, A j ≤ rows M a i j ⊓ deep M a i (M.T a.val.base)) :
    CosetComplete A := by
  apply columns_complete M a w i ht 0 (Nat.zero_le _) A ha
  intro j q hq
  exact ⟨⟨q,(hs j hq).1,Category.comp_id q⟩,(hs j hq).2⟩

theorem images_complete (w : M.Invariance) (i : ℕ)
    (ht : ∀ n ≤ i, ∀ k ≤ n, Test M a n k)
    (A : ℕ → Submodule ℤ (Entry M a i)) (ha : Antitone A)
    (hs : ∀ j, A j ≤ images M a i j ⊓ deep M a i (M.T a.val.base)) :
    CosetComplete A := by
  induction i with
  | zero =>
    apply rows_complete M a w 0 (ht 0 le_rfl) A ha
    intro j q hq
    refine ⟨⟨(hs j hq).1,LinearMap.mem_ker.mpr ?_⟩,(hs j hq).2⟩
    obtain ⟨z,_,nz,rfl⟩ := (images_mem M).mp (hs j hq).1
    exact restrict_null M (connectedFamily B) (le_max_left 0 j) nz a
  | succ i ih =>
    apply complete_extension A ha
      (pre (R := (seq M a.val).obj i) (S := (seq M a.val).obj (i+1)) (Layers.step M a (i+1)))
    · apply ih (fun n e => ht n (by omega)) _ (fun _ _ e => Submodule.map_mono (ha e))
      intro j
      apply le_inf
      · apply le_trans _ (images_anti M a i (le_max_right (i+1) j))
        rw [← prev_image]
        exact Submodule.map_mono (le_trans (hs j) inf_le_left)
      · rintro _ ⟨v,hv,rfl⟩ l e
        have d : i+1 ≤ l+1 := Nat.succ_le_succ e
        obtain ⟨t,et⟩ := (hs j hv).2 (l+1) d
        refine ⟨(seq M a.val).map (homOfLE (Nat.le_succ l)) ≫ t,?_⟩
        change (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ v = _
        rw [et,← Category.assoc,← Category.assoc,← Functor.map_comp,← Functor.map_comp]
        rfl
    · apply rows_complete M a w _ (ht _ le_rfl) _ (fun _ _ e => inf_le_inf_right _ (ha e))
      exact fun j _ hq => ⟨⟨(hs j hq.1).1,hq.2⟩,(hs j hq.1).2⟩

end DeepCoefficients
open DeepCoefficients
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ n : ℕ, Values M (connectedFamily B) n)
    (hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
    (a : Vertex B) (i : ℕ) (z : ℕ → Entry M a i)
    (hz : ∀ n, z n ∈ reached F M w a (show i ≤ i+1+n by omega) ∧
      z n ∈ deep M a i (M.T a.val.base))
    (c : ℕ → coeff M a i) (hc : ∀ n, boundary M a (c n) = z n - z 0)
    (he : ∀ n l (e : i < l), ∃ v : coeff M a l, pull M a e.le v = c n)

include hz hc in
theorem center_of_complete
    (complete : CosetComplete fun n => images M a i (i+1+n) ⊓ deep M a i (M.T a.val.base)) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  obtain ⟨p,hp⟩ := complete z (by
    intro n m e
    have h : i ≤ i+1+n := by omega
    exact ⟨reached_sub F M w a h
      (reached_mono F M w a h (Nat.add_le_add_left e (i+1)) (hz m).1) (hz n).1,
      Submodule.sub_mem _ (hz m).2 (hz n).2⟩)
  have h : i ≤ i+1+0 := by omega
  obtain ⟨u,_,nu,eu⟩ := (images_mem_of_le M h).mp (hp 0).1
  have null : inc (layerCone M a.val.base) ⟨i⟩ ≫ (p - z 0) = 0 := by
    rw [← eu]
    exact restrict_null M (connectedFamily B) h nu a
  obtain ⟨t,ht,_⟩ := (deep_null_iff M a _ null).mp (hp 0).2
  change coeff M a i at t
  change boundary M a t = p - z 0 at ht
  refine ⟨t,fun n => (projected_iff M a (show i < i+1+n by omega) _).mp ?_⟩
  have eq : boundary M a (c n - t) = z n - p := by
    unfold Windows.boundary at hc ht ⊢
    rw [Preadditive.comp_sub,hc,ht,sub_sub_sub_cancel_right]
  rw [eq,← neg_sub]
  exact Submodule.neg_mem _ (hp n).1

include hz hc in
theorem center_of_cell_tests (ht : ∀ n ≤ i, ∀ k ≤ n, Test M a n k) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  apply center_of_complete F M w a i z hz c hc
  apply images_complete M a w i ht
  · exact fun _ _ e => inf_le_inf_right _ (images_anti M a i (Nat.add_le_add_left e (i+1)))
  · exact fun j => inf_le_inf_right _ (images_anti M a i (by omega : j ≤ i+1+j))


namespace DeepCoefficients
/-- The Artinian bound, if available, need only hold at one late stage
of each deep piece. -/
theorem test_of_artinian (k j : ℕ)
    (h : IsArtinian ℤ ↥(pieces M a i k j ⊓ deep M a i (tailObj M a k))) :
    Test M a i k := by
  intro A ha hs z hz
  let U := pieces M a i k j ⊓ deep M a i (tailObj M a k)
  let S := {W : Submodule ℤ U | ∃ l ≥ j, W = (A l).comap U.subtype}
  obtain ⟨_,⟨l,hl,rfl⟩,minim⟩ := IsArtinian.set_has_minimal S ⟨_,j,le_rfl,rfl⟩
  refine ⟨z l,fun n => ?_⟩
  rcases le_total n l with e|e
  · exact hz n l e
  have back : (A l).comap U.subtype ≤ (A n).comap U.subtype := by
    by_contra ne
    exact minim _ ⟨n,hl.trans e,rfl⟩ (lt_of_le_not_ge (Submodule.comap_mono (ha e)) ne)
  have hm := hz l n e
  have hu : z n - z l ∈ U := hs j (ha hl hm)
  rw [← neg_sub]
  exact (A n).neg_mem (back (show (⟨_,hu⟩ : U) ∈ (A l).comap U.subtype from hm))

include hz hc in
/-- Failure forces a single pair of cell dimensions with a non-Artinian
subgroup of phantom maps at *every* stage. -/
theorem obstruction
    (bad : ¬ ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) :
    ∃ n ≤ i, ∃ k ≤ n, ∀ j,
      ¬ IsArtinian ℤ ↥(pieces M a n k j ⊓ deep M a n (tailObj M a k)) := by
  by_contra! small
  apply bad
  apply center_of_cell_tests F M w a i z hz c hc
  intro n hn k hk
  obtain ⟨j,hj⟩ := small n hn k hk
  exact test_of_artinian M a n k j hj
end DeepCoefficients

namespace DeepCoefficients
open Summation

/-- The tower of projected null values retaining infinite depth at a fixed vertex. -/
def tower (j : ℕ) := images M a i j ⊓ deep M a i (M.T a.val.base)

theorem tower_anti : Antitone (tower M a i) :=
  fun _ _ e => inf_le_inf_right _ (images_anti M a i e)

abbrev Series := ∀ n : ℕ, ↥(tower M a i n)

def delta : Series M a i →+ Series M a i :=
  AddMonoidHom.mk' (fun s n => ⟨(s n).val - (s (n+1)).val,
    (tower M a i n).sub_mem (s n).property
      (tower_anti M a i (Nat.le_succ n) (s (n+1)).property)⟩)
    (by
      intro s t
      funext n
      apply Subtype.ext
      change ((s n).val + (t n).val) - ((s (n+1)).val + (t (n+1)).val) =
        (s n).val - (s (n+1)).val + ((t n).val - (t (n+1)).val)
      abel)

def Represents (d : increments M) (s : Series M a i) : Prop :=
  ∀ n (h : i ≤ n), restrict M (connectedFamily B) h (d.val n) a = (s n).val

theorem lift_series (s : Series M a i) : ∃ d, Represents M a i d s := by
  have ex (n : ℕ) : ∃ y : Values M (connectedFamily B) n,
      Coherent M (connectedFamily B) y ∧ Null M (connectedFamily B) y ∧
      ∀ h : i ≤ n, restrict M (connectedFamily B) h y a = (s n).val := by
    by_cases h : i ≤ n
    · obtain ⟨y,cy,ny,ey⟩ := (images_mem_of_le M h).mp (s n).property.1
      exact ⟨y,cy,ny,fun _ => ey⟩
    · exact ⟨0,by intro b u f; simp,by intro b; simp,fun e => (h e).elim⟩
  choose y cy ny ey using ex
  exact ⟨⟨y,fun n => ⟨cy n,ny n⟩⟩,ey⟩

abbrev ObstructionGroup := Absolute M ⧸ realizable M a i

def classOf : increments M →+ ObstructionGroup M a i :=
  (QuotientAddGroup.mk' (realizable M a i)).comp (total M)

theorem class_eq {s : Series M a i} {d e : increments M}
    (hd : Represents M a i d s) (he : Represents M a i e s) :
    classOf M a i d = classOf M a i e := by
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨d-e,?_,rfl⟩
  intro n h
  change restrict M _ h (d.val n - e.val n) a = 0
  rw [restrict,Pi.sub_apply,Preadditive.comp_sub,sub_eq_zero]
  exact (hd n h).trans (he n h).symm

/-- Sum any lifts using the unique coherent primitive. Its absolute value
modulo the realizable subgroup is independent of all choices. -/
def obstructionMap : Series M a i →+ ObstructionGroup M a i :=
  AddMonoidHom.mk' (fun s => classOf M a i (lift_series M a i s).choose) (by
    intro s t
    rw [← map_add]
    apply class_eq M a i (lift_series M a i (s+t)).choose_spec
    intro n h
    change restrict M _ h ((lift_series M a i s).choose.val n +
      (lift_series M a i t).choose.val n) a = (s n).val + (t n).val
    rw [restrict,Pi.add_apply,Preadditive.comp_add]
    exact congrArg₂ (· + ·) ((lift_series M a i s).choose_spec n h)
      ((lift_series M a i t).choose_spec n h))

theorem obstruction_eq {s : Series M a i} {d : increments M}
    (hd : Represents M a i d s) :
    obstructionMap M a i s = classOf M a i d :=
  class_eq M a i (lift_series M a i s).choose_spec hd

theorem diff_at (y : Families M) (n : ℕ) (h : i ≤ n) :
    restrict M (connectedFamily B) h (diff M y n) a =
      restrict M (connectedFamily B) h (y n) a -
      restrict M (connectedFamily B) (Nat.le.step h) (y (n+1)) a := by
  rw [← restrict_twice M _ h (Nat.le_succ n)]
  simp only [diff,blockDiff,restrict,Pi.sub_apply,Preadditive.comp_sub]

theorem obstruction_delta (s : Series M a i) :
    obstructionMap M a i (delta M a i s) = 0 := by
  obtain ⟨y,hy⟩ := lift_series M a i s
  have hd (n : ℕ) : Coherent M (connectedFamily B) (diff M y.val n) ∧
      Null M (connectedFamily B) (diff M y.val n) := by
    obtain ⟨cy,ny⟩ := y.property n
    have cr := restrict_coherent M _ (Nat.le_succ n) (y.property (n+1)).1
    have nr := restrict_null M _ (Nat.le_succ n) (y.property (n+1)).2
    constructor
    · intro b u f
      simp only [diff,blockDiff,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        cy b u f,cr b u f]
    · intro b
      simp only [diff,blockDiff,Pi.sub_apply,Preadditive.comp_sub,ny b,nr b,sub_self]
  let d : increments M := ⟨diff M y.val,hd⟩
  have rep : Represents M a i d (delta M a i s) := by
    intro n h
    change restrict M _ h (diff M y.val n) a = (s n).val - (s (n+1)).val
    rw [diff_at,hy n h,hy (n+1)]
  rw [obstruction_eq M a i rep]
  have ez : total M d = 0 := by
    have ep : primitive M d = y.val := diff_inj M (diff_primitive M d)
    rw [total_eq M d 0,ep]
    exact funext (y.property 0).2
  exact (congrArg (QuotientAddGroup.mk' (realizable M a i)) ez).trans (map_zero _)


theorem range_of_tail (s : Series M a i) (J : ℕ) (q : ℕ → Entry M a i)
    (hq : ∀ n ≥ J, q n ∈ tower M a i n)
    (eq : ∀ n ≥ J, q n - q (n+1) = (s n).val) :
    s ∈ (delta M a i).range := by
  induction J generalizing q with
  | zero =>
    refine ⟨fun n => ⟨q n,hq n (Nat.zero_le _)⟩,?_⟩
    exact funext fun n => Subtype.ext (eq n (Nat.zero_le _))
  | succ J ih =>
    let r (n : ℕ) := if n = J then (s J).val + q (J+1) else q n
    apply ih r
    · intro n hn
      rcases hn.eq_or_lt with rfl|e
      · simp only [r,ite_true]
        exact Submodule.add_mem _ (s J).property
          (tower_anti M a i (Nat.le_succ J) (hq _ le_rfl))
      · simpa only [r,if_neg e.ne'] using hq n e
    · intro n hn
      rcases hn.eq_or_lt with rfl|e
      · simp [r]
      · simp only [r,if_neg e.ne',if_neg (show n+1 ≠ J by omega)]
        exact eq n e

/-- Every restriction of a primitive is deep if the corresponding
increments have deep restriction. No assertion of nullity is needed. -/
theorem primitive_deep {s : Series M a i} {d : increments M}
    (hd : Represents M a i d s) (n : ℕ) (h : i ≤ n) :
    restrict M (connectedFamily B) h (primitive M d n) a ∈ deep M a i (M.T a.val.base) := by
  let q (n : ℕ) (h : i ≤ n) := restrict M (connectedFamily B) h (primitive M d n) a
  have step (j : ℕ) (e : i ≤ j) : q j e - q (j+1) (Nat.le.step e) = (s j).val := by
    unfold q
    rw [← diff_at,diff_primitive,hd j e]
  have dif (j : ℕ) (e : n ≤ j) : q n h - q j (h.trans e) ∈ deep M a i (M.T a.val.base) := by
    induction j,e using Nat.le_induction with
    | base => rw [sub_self]; exact Submodule.zero_mem _
    | succ j e ih =>
      have t := (s j).property.2
      rw [← step j (h.trans e)] at t
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ ih t
  intro l el
  let j := max n l
  have e : n ≤ j := le_max_left _ _
  have f : l ≤ j := le_max_right _ _
  obtain ⟨v,hv⟩ := dif j e l el
  refine ⟨v + (seq M a.val).map (homOfLE f) ≫ (show Entry M a j from primitive M d j a),?_⟩
  rw [Preadditive.comp_add,← hv,← Category.assoc,← Functor.map_comp]
  exact (sub_add_cancel _ _).symm

theorem obstruction_exact (s : Series M a i) :
    obstructionMap M a i s = 0 ↔ s ∈ (delta M a i).range := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := lift_series M a i s
    rw [obstruction_eq M a i hd] at h
    obtain ⟨e,he,eq⟩ := (QuotientAddGroup.eq_zero_iff _).mp
      (show (QuotientAddGroup.mk' (realizable M a i)) (total M d) = 0 from h)
    let u := d-e
    have hu : Represents M a i u s := by
      intro n hn
      change restrict M _ hn (d.val n - e.val n) a = _
      have z := he n hn
      rw [restrict] at z
      rw [restrict,Pi.sub_apply,Preadditive.comp_sub,z,sub_zero]
      exact hd n hn
    have zero : total M u = 0 := by rw [show u = d-e from rfl,map_sub,eq,sub_self]
    let q (n : ℕ) := if h : i ≤ n then restrict M (connectedFamily B) h (primitive M u n) a
      else (0 : Entry M a i)
    apply range_of_tail M a i s i q
    · intro n hn
      simp only [q,dif_pos hn]
      refine ⟨(images_mem_of_le M hn).mpr ⟨_,primitive_coherent M u n,?_,rfl⟩,
        primitive_deep M a i hu n hn⟩
      rw [total_eq M u n] at zero
      exact congrFun zero
    · intro n hn
      have hnext : i ≤ n+1 := Nat.le.step hn
      unfold q
      rw [dif_pos hn,dif_pos hnext]
      rw [← diff_at,diff_primitive,hu n hn]
  · rintro ⟨v,rfl⟩
    exact obstruction_delta M a i v


def values (z : ℕ → Entry M a i) (n : ℕ) := z (n - (i+1))

include hz in
theorem values_reached (n : ℕ) (h : i ≤ n) :
    values M a i z n ∈ reached F M w a h :=
  reached_mono F M w a h (show n ≤ i+1+(n-(i+1)) by omega) (hz _).1

include hz in
theorem increments_mem (n : ℕ) :
    values M a i z n - values M a i z (n+1) ∈ tower M a i n := by
  refine ⟨?_,Submodule.sub_mem _ (hz _).2 (hz _).2⟩
  by_cases h : i ≤ n
  · exact reached_sub F M w a h (values_reached F M w a i z hz n h)
      (reached_mono F M w a h (Nat.le_succ n)
        (values_reached F M w a i z hz (n+1) (Nat.le.step h)))
  · rw [values,values,show n+1-(i+1) = n-(i+1) by omega,sub_self]
    exact Submodule.zero_mem _

include hz in
def defectSeries : Series M a i :=
  fun n => ⟨_,increments_mem F M w a i z hz n⟩

include hz hx in
theorem defect_class :
    obstructionMap M a i (defectSeries F M w a i z hz) =
      (QuotientAddGroup.mk' (realizable M a i)) (prescribed F M w) := by
  have ex (n : ℕ) : ∃ y : Values M (connectedFamily B) n,
      (Coherent M (connectedFamily B) y ∧ Lifts M F w (connectedFamily B) y) ∧
      ∀ h : i ≤ n, restrict M (connectedFamily B) h y a = values M a i z n := by
    by_cases h : i ≤ n
    · obtain ⟨y,cy,ly,ey⟩ := values_reached F M w a i z hz n h
      exact ⟨y,⟨cy,ly⟩,fun _ => ey⟩
    · exact ⟨x n,hx n,fun e => (h e).elim⟩
  choose y hy ey using ex
  have rep : Represents M a i (given F M w y hy) (defectSeries F M w a i z hz) := by
    intro n h
    change restrict M _ h (diff M y n) a = values M a i z n - values M a i z (n+1)
    rw [diff_at,ey,ey]
  rw [obstruction_eq M a i rep, classOf,AddMonoidHom.comp_apply,total_given]

include hz hc in
theorem center_iff_delta :
    (∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) ↔
    defectSeries F M w a i z hz ∈ (delta M a i).range := by
  have link (n : ℕ) : values M a i z (i+1+n) = z n := by simp [values]
  constructor
  · rintro ⟨t,ht⟩
    let p := z 0 + Windows.boundary M a t
    have mem (n : ℕ) : z n - p ∈ images M a i (i+1+n) := by
      have h := (projected_iff M a (show i < i+1+n by omega) (c n - t)).mpr (ht n)
      unfold Windows.boundary at h hc
      rw [Preadditive.comp_sub,hc] at h
      exact (show z n - z 0 - Windows.boundary M a t = z n - p by unfold p; abel) ▸ h
    have dp : p ∈ deep M a i (M.T a.val.base) := by
      intro l e
      obtain ⟨u,_,_,hu⟩ := (images_mem_of_le M (show i ≤ i+1+l by omega)).mp (mem l)
      obtain ⟨v,hv⟩ := (hz l).2 l e
      let r := restrict M (connectedFamily B) (show l ≤ i+1+l by omega) u
      have eq : restrict M (connectedFamily B) e r a = z l - p := by
        unfold r
        rw [restrict_twice,hu]
      refine ⟨v - (show Entry M a l from r a),?_⟩
      rw [Preadditive.comp_sub,← hv]
      change p = z l - (show Entry M a i from restrict M (connectedFamily B) e r a)
      rw [eq,sub_sub_cancel]
    apply range_of_tail M a i _ (i+1) (fun n => values M a i z n - p)
    · intro n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [link]
      exact ⟨mem k,Submodule.sub_mem _ (hz k).2 dp⟩
    · intro n _
      rw [sub_sub_sub_cancel_right]
      rfl
  · rintro ⟨s,hs⟩
    have step (n : ℕ) : (s n).val - (s (n+1)).val =
        values M a i z n - values M a i z (n+1) :=
      congrArg Subtype.val (congrFun hs n)
    have eq (n : ℕ) : (s (i+1+n)).val - (s (i+1)).val = z n - z 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := step (i+1+n)
        rw [link,show i+1+n+1 = i+1+(n+1) from rfl,link] at h
        rw [show (s (i+1+(n+1))).val - (s (i+1)).val =
          ((s (i+1+n)).val - (s (i+1)).val) - ((s (i+1+n)).val - (s (i+1+(n+1))).val) by abel,ih,h]
        abel
    have h : i ≤ i+1 := Nat.le_succ i
    obtain ⟨u,_,nu,eu⟩ := (images_mem_of_le M h).mp (s (i+1)).property.1
    have null : inc (layerCone M a.val.base) ⟨i⟩ ≫ (s (i+1)).val = 0 := by
      rw [← eu]
      exact restrict_null M _ h nu a
    obtain ⟨t,ht,_⟩ := (deep_null_iff M a _ null).mp (s (i+1)).property.2
    refine ⟨-t,fun n => (projected_iff M a (show i < i+1+n by omega) _).mp ?_⟩
    unfold Windows.boundary at hc ⊢
    rw [sub_neg_eq_add,Preadditive.comp_add,hc,ht,← eq,sub_add_cancel]
    exact (s _).property.1


theorem obstruction_tail {s t : Series M a i} (J : ℕ) (h : ∀ n ≥ J, s n = t n) :
    obstructionMap M a i s = obstructionMap M a i t := by
  rw [← sub_eq_zero,← map_sub,obstruction_exact]
  apply range_of_tail M a i _ J (fun _ => 0)
  · exact fun _ _ => Submodule.zero_mem _
  · intro n hn
    simp [h n hn]

/-- On each coordinate, solve only a finite segment of the system. -/
def segment (b : ℕ → Series M a i) (k : ℕ → ℕ) : ℕ → ℕ → Series M a i
  | 0, _ => 0
  | l+1, n => b n + k n • segment b k l (n+1)

/-- Every additive image of the obstruction map satisfies the
cotorsion equations. The errors in a finite segment have bounded support. -/
theorem triangular {G : Type*} [AddCommGroup G]
    (f : ObstructionGroup M a i →+ G) (b : ℕ → G)
    (hb : ∀ n, b n ∈ (f.comp (obstructionMap M a i)).range) (k : ℕ → ℕ) :
    ∃ y : ℕ → G, (∀ n, y n ∈ (f.comp (obstructionMap M a i)).range) ∧
      ∀ n, y n = b n + k n • y (n+1) := by
  choose u hu using show ∀ n, ∃ v, f (obstructionMap M a i v) = b n from hb
  let s (n : ℕ) : Series M a i := fun j => segment M a i u k (j-n) n j
  refine ⟨fun n => f (obstructionMap M a i (s n)),fun n => ⟨s n,rfl⟩,fun n => ?_⟩
  have e : obstructionMap M a i (s n) =
      obstructionMap M a i (u n + k n • s (n+1)) := by
    apply obstruction_tail M a i (n+1)
    intro j hj
    change segment M a i u k (j-n) n j =
      u n j + k n • segment M a i u k (j-(n+1)) (n+1) j
    rw [show j-n = j-(n+1)+1 by omega,segment]
    rfl
  dsimp only
  rw [e,map_add,map_nsmul,map_add,map_nsmul,hu]

include hz hx hc in
theorem center_iff_class :
    (∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) ↔
    (QuotientAddGroup.mk' (realizable M a i)) (prescribed F M w) = 0 := by
  rw [center_iff_delta F M w a i z hz c hc,← obstruction_exact,
    defect_class F M w x hx a i z hz]


/-- In a countable image one positive multiplier works simultaneously
for all the classes and all the desired divisors. -/
theorem uniform_multiple {G : Type*} [AddCommGroup G]
    (f : ObstructionGroup M a i →+ G)
    (hc : (Set.range (f.comp (obstructionMap M a i))).Countable) :
    let R := (f.comp (obstructionMap M a i)).range
    ∃ p : ℕ, 0 < p ∧ ∀ g ∈ R, ∀ k : ℕ, 0 < k → ∃ y ∈ R, p • g = k • y := by
  let R := (f.comp (obstructionMap M a i)).range
  change (R : Set G).Countable at hc
  obtain ⟨r,hr⟩ := hc.exists_eq_range ⟨0,R.zero_mem⟩
  change ∃ p : ℕ, 0 < p ∧ ∀ g ∈ R, ∀ k : ℕ, 0 < k → ∃ y ∈ R, p • g = k • y
  by_contra! bad
  have avoid (n : ℕ) (v : G × ℕ+) :
      ∃ b ∈ R, ∃ k : ℕ+, ∀ y ∈ R, r n ≠ v.1 + v.2.val • b + k.val • y := by
    obtain ⟨g,hg,k,hk,miss⟩ := bad v.2.val v.2.property
    by_cases h : ∃ y ∈ R, r n = v.1 + k • y
    · obtain ⟨y,hy,ey⟩ := h
      refine ⟨g,hg,⟨k,hk⟩,fun z hz ez => miss (y-z) (R.sub_mem hy hz) ?_⟩
      change r n = v.1 + v.2.val • g + k • z at ez
      rw [nsmul_sub]
      have e : k • y = v.2.val • g + k • z := by
        rw [add_assoc] at ez
        exact add_left_cancel (ey.symm.trans ez)
      rw [e,add_sub_cancel_right]
    · refine ⟨0,R.zero_mem,⟨k,hk⟩,fun y hy ey => h ⟨y,hy,?_⟩⟩
      simpa using ey
  choose b hb k miss using avoid
  let state : ℕ → G × ℕ+ := Nat.rec (motive := fun _ => G × ℕ+) (0,1)
    (fun n v => (v.1 + v.2.val • b n v,v.2 * k n v))
  obtain ⟨y,hy,ey⟩ := triangular M a i f (fun n => b n (state n))
    (fun n => hb n _) (fun n => (k n (state n)).val)
  have e (n : ℕ) : y 0 = (state n).1 + (state n).2.val • y n := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      refine ih.trans ?_
      conv_lhs => rhs; rhs; rw [ey n]
      change _ = (state n).1 + (state n).2.val • b n (state n) +
        ((state n).2.val * (k n (state n)).val) • y (n+1)
      rw [smul_add,mul_smul,add_assoc]
  obtain ⟨n,hn⟩ := show y 0 ∈ Set.range r by rw [← hr]; exact hy 0
  apply miss n (state n) ((state n).2.val • y (n+1)) (R.nsmul_mem (hy _) _)
  rw [hn]
  refine (e n).trans ?_
  conv_lhs => rhs; rhs; rw [ey n]
  rw [smul_add,add_assoc,smul_comm (state n).2.val (k n (state n)).val]


theorem no_integer_image (f : ObstructionGroup M a i →+ ℤ) (s : Series M a i) :
    f (obstructionMap M a i s) = 0 := by
  obtain ⟨p,hp,h⟩ := uniform_multiple M a i f (Set.to_countable _)
  let g := f (obstructionMap M a i s)
  have zero : (p : ℤ) * g = 0 := by
    by_contra ne
    let k := ((p : ℤ) * g).natAbs + 1
    obtain ⟨y,_,hy⟩ := h g ⟨s,rfl⟩ k (Nat.succ_pos _)
    have dv : (k : ℤ) ∣ (p : ℤ) * g := ⟨y,by simpa only [nsmul_eq_mul] using hy⟩
    have small := Int.natAbs_le_of_dvd_ne_zero dv ne
    rw [Int.natAbs_natCast] at small
    exact Nat.not_succ_le_self _ small
  exact (mul_eq_zero.mp zero).resolve_left (by omega)

include hz hx in
theorem defect_integer (f : ObstructionGroup M a i →+ ℤ) :
    f ((QuotientAddGroup.mk' (realizable M a i)) (prescribed F M w)) = 0 := by
  rw [← defect_class F M w x hx a i z hz]
  exact no_integer_image M a i f _

include hz hx hc in
/-- It suffices that some countable image detect this one class, with
no nonzero multiple of its image divisible by every positive integer. -/
theorem center_of_detection {G : Type*} [AddCommGroup G]
    (f : ObstructionGroup M a i →+ G)
    (small : (Set.range (f.comp (obstructionMap M a i))).Countable)
    (detect : ∀ p : ℕ, 0 < p →
      (∀ k : ℕ, 0 < k → ∃ y ∈ (f.comp (obstructionMap M a i)).range,
        p • f ((QuotientAddGroup.mk' (realizable M a i)) (prescribed F M w)) = k • y) →
      (QuotientAddGroup.mk' (realizable M a i)) (prescribed F M w) = 0) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  apply (center_iff_class F M w x hx a i z hz c hc).mpr
  obtain ⟨p,hp,h⟩ := uniform_multiple M a i f small
  apply detect p hp
  apply h
  exact ⟨defectSeries F M w a i z hz,congrArg f (defect_class F M w x hx a i z hz)⟩

end DeepCoefficients

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec SquareFilling
open JointTopology.Homotopy P202.Topology P202.Topology.CellularApproximation Set
open P202.Cellular hiding Disk
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Trace
variable {X Y : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]

/-- Uncurrying with a locally compact parameter and CW evaluation variable.
Only evaluation on a characteristic disk needs local compactness. -/
lemma evaluateCW {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    (f : C(K,C(X,Y))) : Continuous (fun z : K × X => f z.1 z.2) := by
  let u (x : X) : C(K,Y) := ⟨fun t => f t x, (continuous_eval_const x).comp f.continuous⟩
  have h : Continuous u := by
    apply (continuityTest _).mpr
    intro n c
    let t := characteristic X n c
    let g : C(K,C(P202.Cellular.Disk n,Y)) :=
      ⟨fun k => (f k).comp t,(ContinuousMap.continuous_precomp t).comp f.continuous⟩
    let v : C(P202.Cellular.Disk n × K,Y) :=
      ⟨fun p => g p.2 p.1,(g.continuous.comp continuous_snd).eval continuous_fst⟩
    exact v.curry.continuous
  exact (h.comp continuous_snd).eval continuous_fst

/-- Extend the parameter filling without imposing a dimension bound on X. -/
lemma fillsCW (y : Y) (hy : Fills Y) (even : ∀ n, Cell X n → ∃ l, n = 2*l) :
    Fills C(X,Y) := by
  classical
  intro k f
  let d := 2*k+2
  let S (n : ℕ) := {v : C(skeletonLT X n,C(Disk d,Y)) //
    ∀ x, ∀ t : Edge d, v x t.val = f t x.val}
  have step (n : ℕ) (v : S n) :
      ∃ w : S (n+1), ∀ x : skeletonLT X n,
        w.val ⟨x.val,skeletonLT_mono (Nat.le_succ n) x.property⟩ = v.val x := by
    have ex (c : Cell X n) : ∃ g : C(P202.Cellular.Disk n,C(Disk d,Y)),
        (∀ z, g (boundaryInclusion n z) = v.val (attachingMap n c z)) ∧
        ∀ x, ∀ t : Edge d, g x t.val = f t (characteristic X n c x) := by
      obtain ⟨e,he⟩ := HCubeSphere.disk n
      let r : C(Edge n,Sphere n) := ⟨fun z => ⟨(e z.val).val,(he _).mpr z.property⟩,
        (e.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩
      let p : C(Disk n,X) := (characteristic X n c).comp ⟨e,e.continuous⟩
      let b : C(Edge d,C(Disk n,Y)) :=
        ⟨fun t => (f t).comp p,(ContinuousMap.continuous_precomp p).comp f.continuous⟩
      obtain ⟨l,hl⟩ := even n c
      obtain ⟨g,hg,hb⟩ := boxFill y hy n d (l+k) (by unfold d; omega)
        (v.val.comp ((attachingMap n c).comp r)) b (fun z t => v.property _ t)
      refine ⟨g.comp ⟨e.symm,e.symm.continuous⟩,fun z => ?_,fun x t => ?_⟩
      · let x := boundaryInclusion n z
        have hx : rim (e.symm x) := (he _).mp (by rw [e.apply_symm_apply]; exact z.property)
        have hr : r ⟨_,hx⟩ = z :=
          Subtype.ext (congrArg (fun q : P202.Cellular.Disk n => q.val) (e.apply_symm_apply x))
        exact (hg ⟨_,hx⟩).trans (congrArg (v.val.comp (attachingMap n c)) hr)
      · exact (hb t (e.symm x)).trans (congrArg (fun z => f t (characteristic X n c z))
          (e.apply_symm_apply x))
    choose g hg bg using ex
    obtain ⟨w,⟨old,new⟩,_⟩ := attachmentPushout n v.val g hg
    refine ⟨⟨w,?_⟩,old⟩
    intro x t
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases p with x | ⟨c,z⟩
    · exact (DFunLike.congr_fun (old x) t.val).trans (v.property x t)
    · exact (DFunLike.congr_fun (new c z) t.val).trans (bg c z t)
  let start : S 0 := ⟨.const _ (.const _ y),by
    intro x
    obtain ⟨m,h,_⟩ := mem_iUnion₂.mp x.property
    exact (Nat.not_lt_zero m h).elim⟩
  let v : ∀ n, S n := Nat.rec start (fun n a => (step n a).choose)
  have agree {n m : ℕ} (h : n ≤ m) (x : X) (hx : x ∈ skeletonLT X n) :
      (v m).val ⟨x,skeletonLT_mono h hx⟩ = (v n).val ⟨x,hx⟩ := by
    induction m,h using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      exact ((step m (v m)).choose_spec ⟨x,skeletonLT_mono h hx⟩).trans ih
  let u (x : X) := (v (Nat.find (exists_skeletonLT x))).val ⟨x,Nat.find_spec (exists_skeletonLT x)⟩
  have cu : Continuous u := by
    apply (continuityTest _).mpr
    intro n c
    have land (x) := closedCell_subset_skeletonLT n c ⟨x,rfl⟩
    apply ((v (n+1)).val.continuous.comp
      ((characteristic X n c).continuous.subtype_mk land)).congr
    intro x
    exact agree (Nat.find_min' (exists_skeletonLT _) (land x)) _ (Nat.find_spec (exists_skeletonLT (characteristic X n c x)))
  let g : C(Disk d × X,Y) := ⟨fun z => u z.2 z.1,(cu.comp continuous_snd).eval continuous_fst⟩
  exact ⟨g.curry,fun t => ContinuousMap.ext fun x => (v _).property _ t⟩

open JointTopology.Bundles.Grass.Schubert

lemma evenBU (B : BU) : letI := B.tower.cw
    ∀ n, Cell B.Space n → ∃ l, n = 2*l := by
  let := B.tower.cw
  intro n c
  let z : OpenDisk n := ⟨0,by simp⟩
  obtain ⟨r,v,hv⟩ := B.tower.cover (interiorMap B.Space n c z)
  obtain ⟨M,hM⟩ := B.stages.2.1
  let := (M r).cw
  obtain ⟨i,b,hb⟩ := mem_iUnion₂.mp (show v ∈ ⋃ i, ⋃ b, openCell _ i b by
    rw [CWStructure.cover]; trivial)
  obtain ⟨a,ha⟩ := hM r i b
  have e : B.tower.inc r v ∈ openCell B.Space i a := ha ▸ mem_image_of_mem _ hb
  rw [hv] at e
  have eq : (⟨i,a⟩ : Σ k, Cell B.Space k) = ⟨n,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ e ⟨z,rfl⟩
  rw [← show i = n from congrArg Sigma.fst eq]
  exact ⟨_,by simpa only [dim,Complex.finrank_real_complex] using ((M r).dimension i b).symm⟩


variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
def dup : ThomFunctorSpec.Over (point B) (box F (point B) (point B)) :=
  ⟨.const _ ((),()),fun _ => (F.units.1 B.pt).1.symm.trans (F.units.2 0).1⟩

lemma square :
    ∃ h : C((I × I) × B.Space,B.Space),
      (∀ t z, h ((t,0),z) = F.associator (t,B.pt,B.pt,z)) ∧
      (∀ t z, h ((t,1),z) = F.sum (B.pt,z)) ∧
      (∀ t z, h ((0,t),z) = F.sum (B.pt,z)) ∧
      (∀ t z, h ((1,t),z) = F.left (t,F.sum (B.pt,z))) := by
  let := B.tower.cw
  let d : C(I × B.Space,B.Space) := ⟨fun z => F.associator (z.1,B.pt,B.pt,z.2),by fun_prop⟩
  let s : C(B.Space,B.Space) := ⟨fun z => F.sum (B.pt,z),by fun_prop⟩
  let r : C(I × B.Space,B.Space) := ⟨fun z => F.left (z.1,s z.2),by fun_prop⟩
  have e : F.sum (B.pt,B.pt) = B.pt := (dup F).over ()
  obtain ⟨g,b,t,l,j⟩ := fourSides (fillsCW B.pt (oddExtension B F) (evenBU B))
    d.curry (.const _ s) r.curry s
    (ContinuousMap.ext fun z => ((F.assoc.1 B.pt B.pt z).1.trans
      (congrArg (fun x => F.sum (x,z)) e)))
    (ContinuousMap.ext fun z => (F.assoc.1 B.pt B.pt z).2.trans (F.units.1 _).1.symm)
    rfl (ContinuousMap.ext fun z => (F.units.1 _).2.2.1)
  exact ⟨⟨_,evaluateCW g⟩,fun u => DFunLike.congr_fun (b u),fun u => DFunLike.congr_fun (t u),
    fun u => DFunLike.congr_fun (l u),fun u => DFunLike.congr_fun (j u)⟩

variable (P : Base B)
abbrev once := box F (point B) P
abbrev twice := box F (point B) (once F P)
abbrev cylinder := pathBase (assocPath F (point B) (point B) P)
def includeLeft : ThomFunctorSpec.Over (once F P) (cylinder F P) :=
  (boxMap F (dup F) (.id P)).thenMap (assocLeft F (point B) (point B) P)

/-- The prescribed associator at two zero blocks gives precisely the
inverse of the left trace at the outer block, for arbitrary bases. -/
theorem transport_triangle :
    (leftTransport M F w (once F P)).hom ≫ M.arrow (includeLeft F P) =
      M.arrow (assocRight F (point B) (point B) P) := by
  obtain ⟨h,hb,ht,hl,hr⟩ := square F
  let sq : C(I × I × Unit × Unit × P.X,B.Space) :=
    ⟨fun z => h ((z.2.1,z.1),P.f z.2.2.2.2),by fun_prop⟩
  let b : ThomFunctorSpec.Over (cylinder F P) (pathBase sq) :=
    ⟨sliceAt _ 0,fun z => hb z.1 _⟩
  let j : ThomFunctorSpec.Over (pathBase (leftPath F (once F P))) (pathBase sq) :=
    ⟨⟨fun z => (z.1,1,z.2),by fun_prop⟩,fun z => hr z.1 _⟩
  let u : ThomFunctorSpec.Over (once F P) (pathBase sq) :=
    ⟨⟨fun z => (1,0,(),z),by fun_prop⟩,fun z => ht 0 _⟩
  let v : ThomFunctorSpec.Over (once F P) (pathBase sq) :=
    ⟨⟨fun z => (1,1,(),z),by fun_prop⟩,fun z => ht 1 _⟩
  have hv : M.arrow (includeLeft F P) ≫ M.arrow b = M.arrow v := by
    rw [← arrowThen]
    refine Eq.trans (b := M.arrow u) ?_ ?_
    · exact overHomotopy M ⟨⟨fun z => (z.1,0,(),z.2),by fun_prop⟩,fun _ => rfl,fun _ => rfl⟩
        (fun t x => hl t _)
    · exact overHomotopy M ⟨⟨fun z => (1,z.1,(),z.2),by fun_prop⟩,fun _ => rfl,fun _ => rfl⟩
        (fun t x => ht t _)
  have : IsIso (M.arrow b) := w b (sectionWeak _ 0)
  apply (cancel_mono (M.arrow b)).mp
  rw [Category.assoc,hv,arrowSquare M (assocRight F (point B) (point B) P) b
    (leftStart F (once F P)) j (fun _ => rfl)]
  obtain ⟨a,ha⟩ := extendFace M w (leftPath F (once F P)) 1 (M.arrow (leftEnd F _))
  rw [leftTransport_eq M F w _ a ha,Category.assoc]
  congr 1
  have : IsIso (M.arrow (face (leftPath F (once F P)) 1)) := w _ (sectionWeak _ 1)
  apply (cancel_epi (M.arrow (face (leftPath F (once F P)) 1))).mp
  rw [← Category.assoc,ha]
  exact arrowSquare M _ _ _ _ (fun _ => rfl)


open MonoidalCategory UnitDescent CategoryTheory.Limits

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {U : C}
def enter (u : 𝟙_ C ≅ U) (X : C) : X ⟶ U ⊗ X := (λ_ X).inv ≫ (u.hom ▷ X)
instance (u : 𝟙_ C ≅ U) (X : C) : IsIso (enter u X) := by unfold enter; infer_instance

lemma enter_natural (u : 𝟙_ C ≅ U) {X Y : C} (f : X ⟶ Y) :
    enter u X ≫ (U ◁ f) = f ≫ enter u Y := by
  rw [enter,enter,Category.assoc,leftUnitor_inv_naturality_assoc,whisker_exchange]

lemma enter_assoc (u : 𝟙_ C ≅ U) (X : C) :
    enter u (U ⊗ X) ≫ (α_ U U X).inv = enter u U ▷ X := by
  rw [enter,Category.assoc,associator_inv_naturality_left,leftUnitor_tensor_inv',
    Category.assoc,Iso.hom_inv_id_assoc,tensorHom_id,enter,comp_whiskerRight]
end

local notation "A" => UnitDescent.model F M w

theorem expected :
    leftMap F M w P false ≫ (leftTransport M F w P).hom = 𝟙 _ := by
  let := (A).day.derivedTensor
  apply (A).day.e.functor.map_injective
  rw [Functor.map_comp,leftMap,Functor.map_preimage]
  simp [leftExterior]

theorem at_point : leftMap F M w (point B) true = M.arrow (dup F) := by
  have h := (left_iff F M w (point B)).mpr
    ((construction F M w).presentedLeft w (Construction.pointPresentation B))
  rw [h]
  apply (cancel_mono (leftTransport M F w (point B)).hom).mp
  rw [expected]
  let r : ThomFunctorSpec.Over (pathBase (leftPath F (point B))) (point B) :=
    ⟨.const _ (),fun z => (F.units.2 z.1).1.symm⟩
  rw [leftTransport_eq M F w _ (M.arrow r) (by
    rw [← arrowThen]; exact congrArg M.arrow (overExt (fun _ => rfl))),
    ← arrowThen,← arrowThen]
  change 𝟙 _ = M.arrow (.id (point B))
  unfold Realization.arrow
  rw [M.identity,L.map_id]
  rfl

def Triple : Prop :=
  letI := (A).day.derivedTensor
  (((A).ext (point B) (point B)).hom ▷ Tobj M (A).day P) ≫ ((A).ext _ _).hom ≫
      (A).day.e.functor.map (M.arrow (assocLeft F (point B) (point B) P)) =
    (α_ _ _ _).hom ≫ (Tobj M (A).day (point B) ◁ ((A).ext (point B) P).hom) ≫
      ((A).ext _ _).hom ≫ (A).day.e.functor.map (M.arrow (assocRight F (point B) (point B) P))

def lhs : M.T P ⟶ M.T (cylinder F P) := leftMap F M w P true ≫ M.arrow (includeLeft F P)

def rhs : M.T P ⟶ M.T (cylinder F P) :=
  leftMap F M w P true ≫ leftMap F M w (once F P) true ≫
    M.arrow (assocRight F (point B) (point B) P)

theorem actual (Q : Base B) :
    letI := (A).day.derivedTensor
    enter (A).u (Tobj M (A).day Q) ≫ ((A).ext (point B) Q).hom =
      (A).day.e.functor.map (leftMap F M w Q true) := by
  let := (A).day.derivedTensor
  rw [leftMap,Functor.map_preimage,enter,Category.assoc]
  rfl

theorem triple_iff : Triple F M w P ↔ lhs F M w P = rhs F M w P := by
  let := (A).day.derivedTensor
  let U := Tobj M (A).day (point B)
  let X := Tobj M (A).day P
  let j := enter (A).u X ≫ enter (A).u (U ⊗ X) ≫ (α_ U U X).inv
  have : IsIso j := by unfold j; infer_instance
  have nat := (A).natural (dup F) (.id P)
  have e : M.arrow (.id P) = 𝟙 _ := by
    unfold Realization.arrow
    rw [M.identity,L.map_id]
    rfl
  rw [e,(A).day.e.functor.map_id,tensorHom_id] at nat
  have ep := actual F M w (point B)
  rw [at_point] at ep
  unfold Triple
  dsimp only
  rw [← cancel_epi j]
  unfold j
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    Iso.inv_hom_id_assoc,← Category.assoc (enter _ (U ⊗ X)),enter_assoc,
    ← Category.assoc (_ ▷ X),← comp_whiskerRight,ep,← Category.assoc ((A).day.e.functor.map (M.arrow (dup F)) ▷ X),nat]
  rw [← Category.assoc (enter _ (U ⊗ X)),enter_natural]
  simp only [Category.assoc]
  rw [← Category.assoc (enter _ X),actual,← Category.assoc (enter _ X),actual,
    ← Category.assoc (enter _ _),actual]
  have eq := (A).day.e.functor.map_injective.eq_iff (a := lhs F M w P) (b := rhs F M w P)
  simp only [lhs,rhs,includeLeft,arrowThen,Functor.map_comp] at eq ⊢
  exact eq

variable [Preadditive H]

theorem action :
    leftMap F M w P true ≫ (leftTransport M F w P).hom = 𝟙 _ + defect M F w P := by
  rw [defect,Preadditive.sub_comp,expected,add_sub_cancel]

theorem commute :
    defect M F w (once F P) ≫ (leftTransport M F w P).hom =
      (leftTransport M F w P).hom ≫ defect M F w P := by
  have : IsIso (M.arrow (face (leftPath F P) 1)) := w _ (sectionWeak _ 1)
  let g := inv (M.arrow (face (leftPath F P) 1)) ≫ M.arrow (leftEnd F P)
  have eg : M.arrow (face (leftPath F P) 1) ≫ g = M.arrow (leftEnd F P) :=
    IsIso.hom_inv_id_assoc _ _
  have e : defect M F w (pathBase (leftPath F P)) ≫ g = g ≫ defect M F w P := by
    apply (cancel_epi (M.arrow (face (leftPath F P) 1))).mp
    rw [← Category.assoc,defect_natural,Category.assoc,eg,← Category.assoc,eg,defect_natural]
  rw [leftTransport_eq M F w _ g eg,← Category.assoc,← defect_natural,
    Category.assoc,e]
  simp only [g,Category.assoc]

include w in
omit [Preadditive H] in
theorem include_iso : IsIso (M.arrow (includeLeft F P)) := by
  have t : IsIso (M.arrow (assocRight F (point B) (point B) P)) := w _ (sectionWeak _ 1)
  rw [← transport_triangle F M w P] at t
  exact IsIso.of_isIso_comp_left (leftTransport M F w (once F P)).hom _

def comparison : M.T P ⟶ M.T (cylinder F P) :=
  (leftTransport M F w P).inv ≫ M.arrow (includeLeft F P)

omit [Preadditive H] in
theorem comparison_iso : IsIso (comparison F M w P) := by
  have := include_iso F M w P
  unfold comparison
  infer_instance

theorem gap :
    rhs F M w P - lhs F M w P =
      (𝟙 _ + defect M F w P) ≫ defect M F w P ≫ comparison F M w P := by
  have e : leftMap F M w (once F P) true ≫ M.arrow (assocRight F (point B) (point B) P) =
      (𝟙 _ + defect M F w (once F P)) ≫ M.arrow (includeLeft F P) := by
    rw [← transport_triangle F M w P,← Category.assoc,action]
  rw [rhs,lhs,e,Preadditive.add_comp,Category.id_comp,Preadditive.comp_add,
    add_sub_cancel_left,← action,comparison,Category.assoc,← Category.assoc (leftTransport M F w P).hom,
    ← commute,Category.assoc,Iso.hom_inv_id_assoc]


open Summation Windows
variable (x : ∀ n : ℕ, Values M (connectedFamily B) n)
  (hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
  (a : Vertex B)

include hx in
theorem linear_gap :
    rhs F M w a.val.base - lhs F M w a.val.base =
      defect M F w a.val.base ≫ comparison F M w a.val.base := by
  rw [gap,← Category.assoc,Preadditive.add_comp,Category.id_comp,
    square_zero F M w x hx a,add_zero]

def tripleDifference : Absolute M := fun b =>
  letI := comparison_iso F M w b.val.base
  (rhs F M w b.val.base - lhs F M w b.val.base) ≫ inv (comparison F M w b.val.base)

include hx in
theorem tripleDifference_eq : tripleDifference F M w = prescribed F M w := by
  funext b
  have := comparison_iso F M w b.val.base
  change (rhs F M w b.val.base - lhs F M w b.val.base) ≫ inv (comparison F M w b.val.base) = _
  rw [linear_gap F M w x hx b,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rfl

omit [Preadditive H] in
theorem left_iso : IsIso (leftMap F M w P true) := by
  let := (A).day.derivedTensor
  have : IsIso ((A).day.e.functor.map (leftMap F M w P true)) := by
    rw [← actual]
    infer_instance
  exact isIso_of_reflects_iso _ (A).day.e.functor

/-- For any base, not just a finite presentation, the two-point
associativity equation is equivalent to the left unit equation. -/
theorem triple_iff_defect : Triple F M w P ↔ defect M F w P = 0 := by
  have := comparison_iso F M w P
  have : IsIso (𝟙 _ + defect M F w P) := by
    have := left_iso F M w P
    rw [← action]
    infer_instance
  rw [triple_iff,eq_comm,← sub_eq_zero,gap]
  constructor
  · intro e
    apply (cancel_mono (comparison F M w P)).mp
    rw [zero_comp]
    apply (cancel_epi (𝟙 _ + defect M F w P)).mp
    rw [e,comp_zero]
  · intro e
    rw [e,zero_comp,comp_zero]

theorem triple_iff_filtered :
    Triple F M w P ↔
      Filtration.Reedy.realize.map (FilteredTrace.left.test (construction F M w) w P) =
      OrthogonalComparison.orthQ.map (Filtration.Reedy.total.map
        (FilteredTrace.left.includePoint (construction F M w) P)) := by
  let := (A).day.derivedTensor
  rw [triple_iff_defect,FilteredTrace.left.test_iff]
  refine Iff.trans ?_ (left_iff F M w P)
  unfold defect
  constructor
  · intro e
    apply sub_eq_zero.mp
    apply (cancel_mono (leftTransport M F w P).hom).mp
    rw [e,zero_comp]
  · intro e
    rw [e,sub_self,zero_comp]

variable (i : ℕ) (z : ℕ → Entry M a i)
    (hz : ∀ n, z n ∈ reached F M w a (show i ≤ i+1+n by omega) ∧
      z n ∈ deep M a i (M.T a.val.base))
    (c : ℕ → coeff M a i) (hc : ∀ n, Windows.boundary M a (c n) = z n - z 0)

include hz hx hc in
theorem center_iff_triple :
    (∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) ↔
    tripleDifference F M w ∈ realizable M a i := by
  rw [center_iff_class F M w x hx a i z hz c hc,tripleDifference_eq F M w x hx]
  exact QuotientAddGroup.eq_zero_iff _

include hz hx hc in
theorem center_of_triple (h : ∀ b : Vertex B, Triple F M w b.val.base) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  apply (center_iff_triple F M w x hx a i z hz c hc).mpr
  have e : tripleDifference F M w = 0 := by
    funext b
    simp only [tripleDifference,(triple_iff F M w _).mp (h b),sub_self,zero_comp,Pi.zero_apply]
  rw [e]
  exact AddSubgroup.zero_mem _

end Trace
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers Windows
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Extensions

variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)
    {i j k : ℕ}

theorem twice (h : i ≤ j) (e : j ≤ k) (v : coeff M a k) :
    pull M a h (pull M a e v) = pull M a (h.trans e) v := by
  unfold pull link
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  rfl

theorem same (v : coeff M a i) : pull M a le_rfl v = v := by
  unfold pull link
  simp

def Stable (v : coeff M a i) : Prop :=
  ∀ k (e : i ≤ k), ∃ u : coeff M a k, pull M a e u = v

theorem stable_iff (v : coeff M a i) :
    Stable M a v ↔ Windows.boundary M a v ∈ deep M a i (M.T a.val.base) := by
  rw [Windows.boundary,deep_boundary]
  constructor
  · exact fun h j e => h j e.le
  · intro h j e
    rcases e.eq_or_lt with rfl|l
    · exact ⟨v,same M a v⟩
    exact h j l

theorem zero_of_chain (s : ∀ j : ℕ, coeff M a j)
    (hs : ∀ j, pull M a (Nat.le_succ j) (s (j+1)) = s j) (i : ℕ) :
    Windows.boundary M a (s i) = 0 := by
  apply compatible_zero M a (fun n => Windows.boundary M a (s n)) _ i
  intro n
  exact (natural_boundary M a (Nat.lt_succ_self n) (s (n+1))).symm.trans
    (congrArg (Windows.boundary M a) (hs n))

/-- A stable coefficient of nonzero boundary eventually loses stability
on taking a single step, even if restricted to extensions of that coefficient. -/
theorem obstruction_step (v : coeff M a i) (hv : Stable M a v)
    (ne : Windows.boundary M a v ≠ 0) :
    ∃ j, ∃ h : i ≤ j, ∃ u : coeff M a j, pull M a h u = v ∧ Stable M a u ∧
      ∀ t : coeff M a (j+1), pull M a (Nat.le_succ j) t = u → ¬ Stable M a t := by
  by_contra! next
  let E (j : ℕ) := {u : coeff M a j // Stable M a u ∧
    (∀ h : i ≤ j, pull M a h u = v) ∧ (∀ h : j ≤ i, pull M a h v = u)}
  have ext (j : ℕ) (u : E j) :
      ∃ t : E (j+1), pull M a (Nat.le_succ j) t.val = u.val := by
    by_cases h : i ≤ j
    · obtain ⟨t,ht,st⟩ := next j h u.val (u.property.2.1 h) u.property.1
      refine ⟨⟨t,st,?_,fun e => by omega⟩,ht⟩
      intro e
      rw [← twice M a h (Nat.le_succ j),ht,u.property.2.1]
    · have e : j+1 ≤ i := by omega
      refine ⟨⟨pull M a e v,?_,?_,fun _ => rfl⟩,?_⟩
      · intro l el
        obtain ⟨t,ht⟩ := hv (max l i) (le_max_right _ _)
        refine ⟨pull M a (le_max_left _ _) t,?_⟩
        rw [twice,← ht,twice]
      · intro d
        rw [twice,same]
      · rw [twice,u.property.2.2]
  choose step eq using ext
  have init : E 0 := by
    refine ⟨pull M a (Nat.zero_le i) v,?_,?_,fun _ => rfl⟩
    · intro l el
      obtain ⟨t,ht⟩ := hv (max l i) (le_max_right _ _)
      refine ⟨pull M a (le_max_left _ _) t,?_⟩
      rw [twice,← ht,twice]
    · intro d
      rw [twice,same]
  let s : ∀ j, E j := Nat.rec init step
  have ev : (s i).val = v := (s i).property.2.2 le_rfl |>.symm.trans (same M a v)
  exact ne (ev ▸ zero_of_chain M a (fun j => (s j).val) (fun j => eq j (s j)) i)

/-- Restrictions at one step which vanish at the preceding stage,
and extend over the indicated larger stage. No family occurs here. -/
def fiber (j n : ℕ) : Submodule ℤ (coeff M a (j+1)) where
  carrier := {t | pull M a (Nat.le_succ j) t = 0 ∧
    ∃ u : coeff M a (j+1+n), pull M a (Nat.le_add_right (j+1) n) u = t}
  zero_mem' := ⟨by simp [pull],0,by simp [pull]⟩
  add_mem' := by
    rintro x y ⟨ex,u,rfl⟩ ⟨ey,v,rfl⟩
    exact ⟨by unfold pull at *; rw [Preadditive.comp_add,ex,ey,zero_add],
      u+v,by unfold pull; rw [Preadditive.comp_add]⟩
  smul_mem' := by
    rintro n x ⟨ex,u,rfl⟩
    exact ⟨by unfold pull at *; rw [Preadditive.comp_zsmul,ex,smul_zero],
      n • u,Preadditive.comp_zsmul _ _ _⟩

theorem fiber_anti (j : ℕ) : Antitone (fiber M a j) := by
  intro n m h t ht
  obtain ⟨e,v,rfl⟩ := ht
  exact ⟨e,pull M a (Nat.add_le_add_left h (j+1)) v,twice M a _ _ _⟩

theorem stable_of_restrictions {u : coeff M a j}
    (h : ∀ n, ∃ v : coeff M a (j+n), pull M a (Nat.le_add_right j n) v = u) :
    Stable M a u := by
  intro k e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
  exact h n


theorem stable_lift (j : ℕ) :
  CosetComplete (fiber M a j) → ∀ u : coeff M a j, Stable M a u →
    ∃ t : coeff M a (j+1), pull M a (Nat.le_succ j) t = u ∧ Stable M a t := by
  intro complete u hu
  choose v hv using fun n => hu (j+1+n) (by omega)
  let z (n : ℕ) := pull M a (Nat.le_add_right (j+1) n) (v n)
  have eq (n) : pull M a (Nat.le_succ j) (z n) = u := by
    unfold z; rw [twice,hv]
  obtain ⟨q,hq⟩ := complete z (by
    intro n m e
    refine ⟨?_,pull M a (Nat.add_le_add_left e (j+1)) (v m) - v n,?_⟩
    · unfold pull at eq ⊢
      rw [Preadditive.comp_sub,eq,eq,sub_self]
    · rw [pull,Preadditive.comp_sub]
      exact congrArg (· - z n) (twice M a _ (Nat.add_le_add_left e (j+1)) (v m)))
  have e := (hq 0).1
  unfold pull at e eq
  rw [Preadditive.comp_sub,eq,sub_eq_zero] at e
  refine ⟨q,e,stable_of_restrictions M a ?_⟩
  intro n
  obtain ⟨t,ht⟩ := (hq n).2
  refine ⟨t + v n,?_⟩
  unfold pull at ht ⊢
  rw [Preadditive.comp_add,ht]
  exact sub_add_cancel q (z n)

variable (F : BottSystem B) (w : M.Invariance) (i : ℕ)
    (z : ℕ → Entry M a i)
    (hz : ∀ n, z n ∈ reached F M w a (show i ≤ i+1+n by omega) ∧
      z n ∈ deep M a i (M.T a.val.base))
    (c : ℕ → coeff M a i) (hc : ∀ n, Windows.boundary M a (c n) = z n - z 0)

include hz hc in
theorem failure
    (bad : ¬ ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) (N : ℕ) :
    ∃ l > N, ∃ j, ∃ h : i ≤ j, ∃ u : coeff M a j,
      pull M a h u = c l - c N ∧
      Windows.boundary M a (pull M a h u) ∈ tower M a i (i+1+N) ∧
      Windows.boundary M a (pull M a h u) ∉ tower M a i (i+1+l) ∧
      Stable M a u ∧
      (∀ t : coeff M a (j+1), pull M a (Nat.le_succ j) t = u → ¬ Stable M a t) ∧
      ¬ CosetComplete (fiber M a j) := by
  have no : ¬ ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - c N := fun hl => bad ⟨c N,hl⟩
  push Not at no
  obtain ⟨l,hl⟩ := no
  have eq : Windows.boundary M a (c l - c N) = z l - z N := by
    unfold Windows.boundary at hc ⊢
    rw [Preadditive.comp_sub,hc,hc,sub_sub_sub_cancel_right]
  have miss : z l - z N ∉ images M a i (i+1+l) := by
    rw [← eq,projected_iff M a (show i < i+1+l by omega)]
    rintro ⟨v,hv,ev⟩
    exact hl v hv ev
  have lt : N < l := by
    by_contra! e
    exact miss (reached_sub F M w a _ (hz l).1
      (reached_mono F M w a _ (Nat.add_le_add_left e (i+1)) (hz N).1))
  have deepDiff := Submodule.sub_mem _ (hz l).2 (hz N).2
  have sv : Stable M a (c l - c N) := (stable_iff M a _).mpr (eq.symm ▸ deepDiff)
  obtain ⟨j,h,u,eu,su,stuck⟩ := obstruction_step M a _ sv
    (by rw [eq]; intro e; exact miss (e.symm ▸ Submodule.zero_mem _))
  refine ⟨l,lt,j,h,u,eu,?_,?_,su,stuck,?_⟩
  · rw [eu,eq]
    exact ⟨reached_sub F M w a _
      (reached_mono F M w a _ (Nat.add_le_add_left lt.le (i+1)) (hz l).1) (hz N).1,deepDiff⟩
  · rw [eu,eq]
    exact fun e => miss e.1
  · intro complete
    obtain ⟨t,ht,st⟩ := stable_lift M a j complete u su
    exact stuck t ht st


include hz hc in
theorem center_of_fibers (complete : ∀ j ≥ i, CosetComplete (fiber M a j)) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  by_contra bad
  obtain ⟨_,_,j,h,_,_,_,_,_,_,miss⟩ := failure M a F w i z hz c hc bad 0
  exact miss (complete j h)


abbrev CellMaps (j : ℕ) := sourceCell M a (j+1) ⟶ M.T a.val.base

def adjust (j : ℕ) (s : coeff M a (j+1)) (t : CellMaps M a j) : coeff M a (j+1) :=
  s + (show coeff M a (j+1) from L.map (convenientCofiberInclusion (suspensionFunctor.map (attaching M a j))) ≫ t)

theorem adjust_iff (j : ℕ) (s v : coeff M a (j+1)) :
    (∃ t : CellMaps M a j, adjust M a j s t = v) ↔
      pull M a (Nat.le_succ j) v = pull M a (Nat.le_succ j) s := by
  have ex := ((Triangles.exactness (inferInstance : Preadditive H)
    (suspensionFunctor.map (attaching M a j))).1 (M.T a.val.base)).1 (v - s)
  change pull M a (Nat.le_succ j) (v-s) = 0 ↔
    ∃ t : CellMaps M a j,
      L.map (convenientCofiberInclusion (suspensionFunctor.map (attaching M a j))) ≫ t = v-s at ex
  unfold pull at ex ⊢
  rw [Preadditive.comp_sub,sub_eq_zero] at ex
  rw [ex]
  apply exists_congr
  intro t
  rw [adjust,add_comm s,← eq_sub_iff_add_eq]

/-- Tests on a fixed cell quotient use only finite intervals of skeleta. -/
def solutions (j : ℕ) (s : coeff M a (j+1)) (k : ℕ) (h : j+1 < k) :
    Set (CellMaps M a j) := {t | test M a h.le ≫
      Windows.boundary M a (adjust M a j s t) = 0}

theorem solutions_iff (j : ℕ) (s : coeff M a (j+1)) (k : ℕ) (h : j+1 < k)
    (t : CellMaps M a j) :
    t ∈ solutions M a j s k h ↔
      (test M a h.le ≫ fromTail M a (j+1)) ≫ t =
        -(test M a h.le ≫ Windows.boundary M a s) := by
  change test M a h.le ≫ Windows.boundary M a (adjust M a j s t) = 0 ↔ _
  simp only [adjust,Windows.boundary,fromTail,Preadditive.comp_add,Category.assoc]
  rw [eq_neg_iff_add_eq_zero,add_comm (test M a h.le ≫ _)]

theorem solve_finite (j : ℕ) (s : coeff M a (j+1))
    (hs : Stable M a (pull M a (Nat.le_succ j) s)) (l : ℕ) :
    ∃ t, ∀ k (h : j+1 < k), k ≤ l → t ∈ solutions M a j s k h := by
  let m := max (j+1) l
  have e : j+1 ≤ m := le_max_left _ _
  obtain ⟨u,hu⟩ := hs m ((Nat.le_succ j).trans e)
  obtain ⟨t,ht⟩ := (adjust_iff M a j s (pull M a e u)).mpr ((twice M a _ e u).trans hu)
  refine ⟨t,fun k h hk => ?_⟩
  apply (extend_iff M a h.le (adjust M a j s t)).mpr
  exact ⟨pull M a (hk.trans (le_max_right _ _)) u,
    (twice M a h.le _ u).trans ht.symm⟩

theorem solve_all (j : ℕ) (s : coeff M a (j+1)) (t : CellMaps M a j) :
    (∀ k (h : j+1 < k), t ∈ solutions M a j s k h) ↔
      Stable M a (adjust M a j s t) := by
  rw [stable_iff,deep_iff]
  rfl

include hz hc in
theorem cell_failure
    (bad : ¬ ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) (N : ℕ) :
    ∃ l > N, ∃ j, ∃ h : i ≤ j, ∃ s : coeff M a (j+1),
      pull M a (Nat.le.step h) s = c l - c N ∧
      (∀ r : ℕ, ∃ t, ∀ k (e : j+1 < k), k ≤ r → t ∈ solutions M a j s k e) ∧
      (∀ t, ∃ k, ∃ e : j+1 < k, t ∉ solutions M a j s k e) := by
  obtain ⟨l,hl,j,h,u,hu,_,_,su,stuck,_⟩ := failure M a F w i z hz c hc bad N
  obtain ⟨s,hs⟩ := su _ (Nat.le_succ j)
  refine ⟨l,hl,j,h,s,?_,solve_finite M a j s (hs.symm ▸ su),?_⟩
  · rw [← twice M a h (Nat.le_succ j),hs,hu]
  intro t
  by_contra! ht
  exact stuck _ (((adjust_iff M a j s _).mp ⟨t,rfl⟩).trans hs)
    ((solve_all M a j s t).mp ht)


/-- Compactness is only needed for the parameters describing restrictions
of cell maps to the finite intervals, not for all coefficients. -/
theorem compact_solution (j : ℕ) (s : coeff M a (j+1))
    (fin : ∀ r : ℕ, ∃ t, ∀ k (e : j+1 < k), k ≤ r → t ∈ solutions M a j s k e)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : X → CellMaps M a j)
    (cover : ∀ t : CellMaps M a j, ∃ x, ∀ k (e : j+1 < k),
      (test M a e.le ≫ fromTail M a (j+1)) ≫ f x =
        (test M a e.le ≫ fromTail M a (j+1)) ≫ t)
    (closed : ∀ k (e : j+1 < k), IsClosed (f ⁻¹' solutions M a j s k e)) :
    ∃ t, ∀ k (e : j+1 < k), t ∈ solutions M a j s k e := by
  let U (k : {k : ℕ // j+1 < k}) := f ⁻¹' solutions M a j s k.val k.property
  have finite (b : Finset {k : ℕ // j+1 < k}) : (⋂ k ∈ b, U k).Nonempty := by
    obtain ⟨t,ht⟩ := fin (b.sup Subtype.val)
    obtain ⟨x,hx⟩ := cover t
    refine ⟨x,Set.mem_iInter₂.mpr ?_⟩
    intro k hk
    apply (solutions_iff M a j s k.val k.property (f x)).mpr
    rw [hx k.val k.property]
    exact (solutions_iff M a j s k.val k.property t).mp (ht _ k.property (Finset.le_sup hk))
  have closedU (k : {k : ℕ // j+1 < k}) : IsClosed (U k) := closed k.val k.property
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closedU finite
  exact ⟨f x,fun k e => Set.mem_iInter.mp hx ⟨k,e⟩⟩

include hz hc in
theorem center_of_finite_cells
    (small : ∀ j ≥ i, Finite (CellMaps M a j)) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  by_contra bad
  obtain ⟨_,_,j,h,s,_,fin,fail⟩ := cell_failure M a F w i z hz c hc bad 0
  letI := small j h
  letI : TopologicalSpace (CellMaps M a j) := ⊥
  letI : DiscreteTopology (CellMaps M a j) := ⟨rfl⟩
  obtain ⟨t,ht⟩ := compact_solution M a j s fin id
    (fun t => ⟨t,fun _ _ => rfl⟩) (fun _ _ => isClosed_discrete _)
  obtain ⟨k,e,ne⟩ := fail t
  exact ne (ht k e)


end Extensions
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers Windows Summation
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Copowers
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

structure Copies where
  pt : H
  put : ℕ → (M.T a.val.base ⟶ pt)
  colim : IsColimit (Cofan.mk _ put)

omit [Preadditive H] in
theorem exists_copies : Nonempty (Copies M a) := by
  obtain ⟨_,_,_,_,b,_,⟨hb⟩⟩ := Compactness.derivedWedge
    (fun _ : ℕ => (M.obj a.val.base).E)
  exact ⟨⟨_,b,hb⟩⟩

def copies := (exists_copies M a).some
abbrev W := (copies M a).pt
abbrev put := (copies M a).put
def weight {Z : H} (f : ℕ → (M.T a.val.base ⟶ Z)) : W M a ⟶ Z :=
  Cofan.IsColimit.desc (copies M a).colim f

theorem put_weight {Z : H} (f : ℕ → (M.T a.val.base ⟶ Z)) (n : ℕ) :
    put M a n ≫ weight M a f = f n :=
  Cofan.IsColimit.fac (copies M a).colim f n

def proj (n : ℕ) := weight M a (fun k => if k = n then 𝟙 (M.T a.val.base) else 0)
def fold := weight M a (fun _ => 𝟙 (M.T a.val.base))
def along {b : Vertex B} (u : Arrow a.val b.val) :=
  weight M a (fun k => M.arrow u.mor ≫ put M b k)

abbrev Maps := ∀ (n : ℕ) (b : Vertex B), (seq M b.val).obj n ⟶ W M b

def vector (d : increments M) : Maps M := fun n b =>
  (relative_sum M b (Z := W M b) (fun j => d.val j b ≫ put M b j)).choose n

theorem step (d : increments M) (n : ℕ) :
    vector M d n a - (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ vector M d (n+1) a =
      d.val n a ≫ put M a n :=
  (relative_sum M a (Z := W M a) (fun j => d.val j a ≫ put M a j)).choose_spec n

theorem unique {Z : H} (s t : ∀ n, (seq M a.val).obj n ⟶ Z)
    (e : ∀ n, s n - (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ s (n+1) =
      t n - (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ t (n+1)) :
    ∀ n, s n = t n := by
  intro n
  apply sub_eq_zero.mp
  apply compatible_zero M a (fun k => s k - t k) _ n
  intro k
  rw [Preadditive.comp_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp (e k)).symm

theorem weighted_step (d : increments M) {Z : H} (f : ℕ → (M.T a.val.base ⟶ Z)) (n : ℕ) :
    vector M d n a ≫ weight M a f -
      (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ vector M d (n+1) a ≫ weight M a f =
      d.val n a ≫ f n := by
  rw [← Category.assoc,← Preadditive.sub_comp,step,Category.assoc,put_weight]

theorem natural (d : increments M) {b : Vertex B} (u : Arrow a.val b.val) :
    ∀ n, vector M d n a ≫ along M a (b := b) u = coneMap M u n ≫ vector M d n b := by
  apply unique M a (fun n => vector M d n a ≫ along M a (b := b) u)
    (fun n => coneMap M u n ≫ vector M d n b)
  intro n
  unfold along
  rw [weighted_step,← Category.assoc ((seq M a.val).map _),← seq_comm,Category.assoc,
    ← Preadditive.comp_sub,step,← Category.assoc,(d.property n).1 a b u,Category.assoc]

theorem fold_vector (d : increments M) :
    ∀ n, vector M d n a ≫ fold M a = primitive M d n a := by
  apply unique M a (fun n => vector M d n a ≫ fold M a) (fun n => primitive M d n a)
  intro n
  rw [fold,weighted_step]
  exact (Category.comp_id _).trans (congrFun (congrFun (diff_primitive M d) n) a).symm

def component (d : increments M) (k n : ℕ) : Entry M a n :=
  if e : n ≤ k then restrict M (connectedFamily B) e (d.val k) a else 0

theorem project_vector (d : increments M) (k : ℕ) :
    ∀ n, vector M d n a ≫ proj M a k = component M a d k n := by
  apply unique M a (fun n => vector M d n a ≫ proj M a k) (component M a d k)
  intro n
  rw [proj,weighted_step]
  rcases lt_trichotomy n k with e|rfl|e
  · rw [if_neg e.ne,comp_zero,component,component,dif_pos e.le,dif_pos (show n+1 ≤ k from e),restrict,restrict,
      ← Category.assoc]
    unfold connectedFamily
    rw [← CategoryTheory.Functor.map_comp]
    simp
  · simp [component,restrict]
    exact Category.comp_id _
  · simp [component,e.ne',e.not_ge,show ¬ n+1 ≤ k by omega]

def absolute (d : increments M) : M.T a.val.base ⟶ W M a :=
  inc (layerCone M a.val.base) ⟨0⟩ ≫ vector M d 0 a

theorem absolute_at (d : increments M) (n : ℕ) :
    absolute M a d = inc (layerCone M a.val.base) ⟨n⟩ ≫ vector M d n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih,← seq_inc M a.val (Nat.le_succ n),Category.assoc,← sub_eq_zero,
      ← Preadditive.comp_sub,step,← Category.assoc]
    exact (congrArg (· ≫ put M a n) ((d.property n).2 a)).trans zero_comp

theorem natural_absolute (d : increments M) {b : Vertex B} (u : Arrow a.val b.val) :
    absolute M a d ≫ along M a (b := b) u = M.arrow u.mor ≫ absolute M b d := by
  rw [absolute,absolute,Category.assoc,natural,← Category.assoc,cone_inc,Category.assoc]

theorem project_absolute (d : increments M) (n : ℕ) :
    absolute M a d ≫ proj M a n = 0 := by
  rw [absolute_at M a d (n+1),Category.assoc,project_vector,component,dif_neg (by omega),comp_zero]

theorem fold_absolute (d : increments M) :
    absolute M a d ≫ fold M a = total M d a := by
  rw [absolute,Category.assoc,fold_vector]
  rfl

theorem invisible_iff (d : increments M) (i : ℕ) :
    d ∈ invisible M a i ↔ ∀ n, vector M d i a ≫ proj M a n = 0 := by
  constructor
  · intro h n
    rw [project_vector,component]
    split
    · exact h n ‹_›
    · rfl
  · intro h n e
    have eq := h n
    rw [project_vector,component,dif_pos e] at eq
    exact eq

/-- At the selected vertex, depth of all projected increments is
equivalent to depth of their single map to the coproduct. -/
theorem vector_deep (d : increments M) (i : ℕ) :
    vector M d i a ∈ deep M a i (W M a) ↔
      ∀ n (e : i ≤ n), restrict M (connectedFamily B) e (d.val n) a ∈
        deep M a i (M.T a.val.base) := by
  constructor
  · intro h n e l hl
    obtain ⟨u,hu⟩ := h l hl
    refine ⟨u ≫ proj M a n,?_⟩
    rw [← Category.assoc,← hu,project_vector,component,dif_pos e]
  intro h
  let r (n : ℕ) (e : i ≤ n) := (seq M a.val).map (homOfLE e) ≫ vector M d n a
  have diff (n : ℕ) (e : i ≤ n) : r n e - r (n+1) (Nat.le.step e) ∈ deep M a i (W M a) := by
    have eq : r n e - r (n+1) (Nat.le.step e) =
        restrict M (connectedFamily B) e (d.val n) a ≫ put M a n := by
      unfold r
      rw [show homOfLE (Nat.le.step e) = homOfLE e ≫ homOfLE (Nat.le_succ n)
        from Subsingleton.elim _ _,Functor.map_comp,Category.assoc,← Preadditive.comp_sub,
        step,← Category.assoc]
      rfl
    rw [eq]
    intro l hl
    obtain ⟨t,ht⟩ := h n e l hl
    refine ⟨t ≫ put M a n,?_⟩
    rw [ht,Category.assoc]
  have partialSum (l : ℕ) (e : i ≤ l) : vector M d i a - r l e ∈ deep M a i (W M a) := by
    induction l,e using Nat.le_induction with
    | base => simp [r]
    | succ l e ih =>
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ ih (diff l e)
  intro l e
  obtain ⟨t,ht⟩ := partialSum l e l e
  refine ⟨t + vector M d l a,?_⟩
  rw [Preadditive.comp_add,← ht]
  exact (sub_add_cancel _ _).symm

theorem hom_ext {Z : H} {p q : W M a ⟶ Z}
    (h : ∀ n, put M a n ≫ p = put M a n ≫ q) : p = q :=
  Cofan.IsColimit.hom_ext (copies M a).colim p q h

/-- The backward shift on the countable coproduct fixes the zeroth summand. -/
def back := weight M a (fun n => put M a (n-1))
def accumulate := weight M a (fun n => ∑ k ∈ Finset.range n, put M a (k+1))

theorem back_fold : back M a ≫ fold M a = fold M a := by
  apply hom_ext M a
  intro n
  rw [← Category.assoc,back,put_weight,fold,put_weight,put_weight]

theorem accumulate_back :
    accumulate M a - accumulate M a ≫ back M a = 𝟙 _ - fold M a ≫ put M a 0 := by
  apply hom_ext M a
  intro n
  rw [Preadditive.comp_sub,Preadditive.comp_sub,← Category.assoc,← Category.assoc,
    accumulate,put_weight,Category.comp_id,fold,put_weight,Category.id_comp,
    Preadditive.sum_comp]
  simp only [back,put_weight,Nat.add_sub_cancel]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_sub_add_comm,ih]
    abel

theorem accumulate_proj (n : ℕ) :
    accumulate M a ≫ proj M a (n+1) = fold M a - ∑ k ∈ Finset.range (n+1), proj M a k := by
  apply hom_ext M a
  intro j
  rw [← Category.assoc,accumulate,put_weight,Preadditive.sum_comp,Preadditive.comp_sub,
    Preadditive.comp_sum,fold,put_weight]
  simp only [proj,put_weight,Nat.succ_inj]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem accumulate_natural {b : Vertex B} (u : Arrow a.val b.val) :
    accumulate M a ≫ along M a (b := b) u =
      along M a (b := b) u ≫ accumulate M b := by
  apply hom_ext M a
  intro n
  simp only [← Category.assoc,accumulate,along,put_weight,Preadditive.sum_comp]
  rw [Category.assoc,put_weight,Preadditive.comp_sum]

abbrev AbsoluteMaps := ∀ b : Vertex B, M.T b.val.base ⟶ W M b

def Ghost (f : AbsoluteMaps M) : Prop :=
  (∀ (b c : Vertex B) (u : Arrow b.val c.val),
    f b ≫ along M b (b := c) u = M.arrow u.mor ≫ f c) ∧
  ∀ b n, f b ≫ proj M b n = 0

theorem absolute_ghost (d : increments M) : Ghost M (fun b => absolute M b d) :=
  ⟨fun b c u => natural_absolute M b d (b := c) u,fun b => project_absolute M b d⟩

theorem shift_iff (d : increments M) :
    total M d = 0 ↔ ∃ f : AbsoluteMaps M, Ghost M f ∧
      ∀ b, absolute M b d = f b - f b ≫ back M b := by
  constructor
  · intro h
    refine ⟨fun b => absolute M b d ≫ accumulate M b,⟨?_,?_⟩,?_⟩
    · intro b c u
      rw [Category.assoc,accumulate_natural,← Category.assoc,natural_absolute,Category.assoc]
    · intro b n
      cases n with
      | zero =>
        have z : accumulate M b ≫ proj M b 0 = 0 := by
          apply hom_ext M b
          intro j
          rw [← Category.assoc,accumulate,put_weight,Preadditive.sum_comp]
          simp [proj,put_weight]
        rw [Category.assoc,z,comp_zero]
      | succ n =>
        rw [Category.assoc,accumulate_proj,Preadditive.comp_sub,fold_absolute,h,
          Preadditive.comp_sum]
        simp [project_absolute]
    · intro b
      rw [Category.assoc,← Preadditive.comp_sub,accumulate_back,Preadditive.comp_sub,
        Category.comp_id,← Category.assoc,fold_absolute,h,Pi.zero_apply,zero_comp,sub_zero]
  · rintro ⟨f,_,eq⟩
    funext b
    rw [← fold_absolute,eq,Preadditive.sub_comp,Category.assoc,back_fold,sub_self,Pi.zero_apply]

theorem shift_lift (i : ℕ) (s : Series M a i) :
    s ∈ (delta M a i).range ↔ ∃ d : increments M,
      (∀ n ≥ i, vector M d i a ≫ proj M a n = (s n).val) ∧
      ∃ f : AbsoluteMaps M, Ghost M f ∧ ∀ b, absolute M b d = f b - f b ≫ back M b := by
  have eq (d : increments M) :
      (∀ n ≥ i, vector M d i a ≫ proj M a n = (s n).val) ↔ Represents M a i d s := by
    unfold Represents
    exact forall_congr' fun n => forall_congr' fun e => by
      rw [project_vector,component,dif_pos e]
  simp only [eq,← shift_iff,← obstruction_exact]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := lift_series M a i s
    rw [obstruction_eq M a i hd] at h
    obtain ⟨v,hv,ev⟩ := (QuotientAddGroup.eq_zero_iff _).mp
      (show (QuotientAddGroup.mk' (realizable M a i)) (total M d) = 0 from h)
    refine ⟨d-v,?_,by rw [map_sub,ev,sub_self]⟩
    intro n hn
    change restrict M _ hn (d.val n - v.val n) a = _
    have z := hv n hn
    unfold restrict at z ⊢
    rw [Pi.sub_apply,Preadditive.comp_sub,z,sub_zero]
    exact hd n hn
  · rintro ⟨d,hd,ed⟩
    rw [obstruction_eq M a i hd,classOf,AddMonoidHom.comp_apply,ed,map_zero]

variable (F : BottSystem B) (w : M.Invariance)
    (x : ∀ n : ℕ, Values M (connectedFamily B) n)
    (hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
    (i : ℕ) (z : ℕ → Entry M a i)
    (hz : ∀ n, z n ∈ reached F M w a (show i ≤ i+1+n by omega) ∧
      z n ∈ deep M a i (M.T a.val.base))
    (c : ℕ → coeff M a i) (hc : ∀ n, Windows.boundary M a (c n) = z n - z 0)

include hz hc in
theorem center_iff_shift :
    (∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) ↔
    ∃ d : increments M, (∀ n ≥ i, vector M d i a ≫ proj M a n =
        values M a i z n - values M a i z (n+1)) ∧
      ∃ f : AbsoluteMaps M, Ghost M f ∧ ∀ b, absolute M b d = f b - f b ≫ back M b := by
  rw [center_iff_delta F M w a i z hz c hc,shift_lift]
  rfl


include hz hx in
theorem presented_vector :
    ∃ d : increments M, (∀ b, absolute M b d ≫ fold M b = defect M F w b.val.base) ∧
      vector M d i a ∈ deep M a i (W M a) ∧
      vector M d i a ≫ fold M a = z 0 ∧
      ∀ n ≥ i, vector M d i a ≫ proj M a n =
        values M a i z n - values M a i z (n+1) := by
  have ex (n : ℕ) : ∃ y : Values M (connectedFamily B) n,
      (Coherent M (connectedFamily B) y ∧ Lifts M F w (connectedFamily B) y) ∧
      ∀ h : i ≤ n, restrict M (connectedFamily B) h y a = values M a i z n := by
    by_cases h : i ≤ n
    · obtain ⟨y,cy,ly,ey⟩ := values_reached F M w a i z hz n h
      exact ⟨y,⟨cy,ly⟩,fun _ => ey⟩
    · exact ⟨x n,hx n,fun e => (h e).elim⟩
  choose y hy ey using ex
  let d := given F M w y hy
  have e (n : ℕ) (h : i ≤ n) : restrict M (connectedFamily B) h (d.val n) a =
      values M a i z n - values M a i z (n+1) := by
    change restrict M _ h (diff M y n) a = _
    rw [diff_at,ey,ey]
  refine ⟨d,?_,(vector_deep M a d i).mpr ?_,?_,?_⟩
  · intro b
    rw [fold_absolute]
    exact congrFun (total_given F M w y hy) b
  · intro n h
    rw [e n h]
    exact Submodule.sub_mem _ (hz _).2 (hz _).2
  · have ep : primitive M d = y := diff_inj M (diff_primitive M d)
    rw [fold_vector,ep]
    simpa [values,restrict] using ey i le_rfl
  · intro n h
    rw [project_vector,component,dif_pos h,e n h]

include hz hc in
theorem unbounded_support
    (bad : ¬ ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t)
    (d : increments M)
    (hd : ∀ n ≥ i, vector M d i a ≫ proj M a n = values M a i z n - values M a i z (n+1))
    (j : ℕ) : ∃ n ≥ j, vector M d i a ≫ proj M a n ≠ 0 := by
  by_contra! zero
  apply bad
  apply (center_iff_delta F M w a i z hz c hc).mpr
  apply range_of_tail M a i _ (max i j) (fun _ => 0)
  · exact fun _ _ => Submodule.zero_mem _
  intro n h
  rw [sub_self]
  exact (zero n (le_trans (le_max_right _ _) h)).symm.trans (hd n (le_trans (le_max_left _ _) h))

open scoped Classical

def encode (S : Set ℕ) : W M a ⟶ W M a :=
  weight M a (fun n => if n ∈ S then put M a (2*n+1) else put M a (2*n))

theorem encode_fold (S : Set ℕ) : encode M a S ≫ fold M a = fold M a := by
  apply hom_ext M a
  intro n
  rw [← Category.assoc,encode,put_weight]
  split <;> rw [fold,put_weight,put_weight]

theorem encode_proj (S : Set ℕ) (n : ℕ) :
    encode M a S ≫ proj M a (2*n+1) = (if n ∈ S then proj M a n else 0) ∧
    encode M a S ≫ proj M a (2*n) = (if n ∈ S then 0 else proj M a n) := by
  constructor <;> apply hom_ext M a <;> intro k <;>
    rw [← Category.assoc,encode,put_weight] <;>
    split_ifs <;> simp only [proj,put_weight,comp_zero] <;>
    split_ifs <;> first | rfl | omega | (exfalso; grind)

theorem encode_natural (S : Set ℕ) {b : Vertex B} (u : Arrow a.val b.val) :
    encode M a S ≫ along M a (b := b) u =
      along M a (b := b) u ≫ encode M b S := by
  apply hom_ext M a
  intro n
  rw [← Category.assoc,← Category.assoc,encode,along,put_weight,put_weight,Category.assoc,
    encode,put_weight]
  split <;> rw [put_weight]

theorem encode_ghost {f : AbsoluteMaps M} (hf : Ghost M f) (S : Set ℕ) :
    Ghost M (fun b => f b ≫ encode M b S) := by
  constructor
  · intro b c u
    rw [Category.assoc,encode_natural,← Category.assoc,hf.1 b c u,Category.assoc]
  intro b n
  rw [Category.assoc]
  rcases (show n = 2*(n/2)+1 ∨ n = 2*(n/2) by omega) with h|h
  · rw [h,(encode_proj M b S _).1]
    split <;> first | exact hf.2 b _ | exact comp_zero
  · rw [h,(encode_proj M b S _).2]
    split <;> first | exact hf.2 b _ | exact comp_zero

theorem finite_difference (compact : CompactSpec.Compact (sl M a i))
    {v u : (seq M a.val).obj i ⟶ W M a}
    (eq : inc (layerCone M a.val.base) ⟨i⟩ ≫ v = inc (layerCone M a.val.base) ⟨i⟩ ≫ u) :
    ∃ N, ∀ n > N, v ≫ proj M a n = u ≫ proj M a n := by
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (leg M a i)).2.1 (W M a)).1 (v-u)).mp
      (by change inc _ _ ≫ (v-u) = 0; rw [Preadditive.comp_sub,eq,sub_self])
  change bd (layerCone M a.val.base) ⟨i⟩ ≫ t = v-u at ht
  obtain ⟨b,hb⟩ := compact _ (copies M a).colim t
  refine ⟨b.sup id,fun n hn => ?_⟩
  have e := hb (proj M a n) 0 (by
    intro k hk
    have ne : k ≠ n := ne_of_lt (lt_of_le_of_lt (Finset.le_sup (f := id) hk) hn)
    change put M a k ≫ proj M a n = put M a k ≫ 0
    rw [proj,put_weight,if_neg ne,comp_zero])
  rw [← sub_eq_zero,← Preadditive.sub_comp,← ht,Category.assoc,e,comp_zero,comp_zero]

theorem separate (v : (seq M a.val).obj i ⟶ W M a)
    (hv : ∀ j, ∃ n ≥ j, v ≫ proj M a n ≠ 0) :
    ∃ U : Set ℕ → Set ℕ, ∀ S T, S ≠ T → ∀ j, ∃ n > j,
      (v ≫ encode M a (U S)) ≫ proj M a n ≠ (v ≫ encode M a (U T)) ≫ proj M a n := by
  choose f hf nz using hv
  let r : ℕ → ℕ := Nat.rec (f 0) (fun _ x => f (x+1))
  have mono : StrictMono r := strictMono_nat_of_lt_succ fun n => hf (r n + 1)
  have ne (n) : v ≫ proj M a (r n) ≠ 0 := by
    cases n with
    | zero => exact nz 0
    | succ n => exact nz (r n + 1)
  let U (S : Set ℕ) := r '' {n : ℕ | n.unpair.1 ∈ S}
  have mem (S : Set ℕ) (k j : ℕ) : r (Nat.pair k j) ∈ U S ↔ k ∈ S := by
    unfold U
    rw [Set.mem_image]
    simp [mono.injective.eq_iff]
  refine ⟨U,fun S T h j => ?_⟩
  have neq : ¬ ∀ k : ℕ, k ∈ S ↔ k ∈ T := fun he => h (Set.ext he)
  obtain ⟨k,hk⟩ := not_forall.mp neq
  let m := Nat.pair k j
  have le : j ≤ r m := (Nat.right_le_pair k j).trans (mono.id_le m)
  refine ⟨2*r m+1,by omega,?_⟩
  rw [Category.assoc,Category.assoc,(encode_proj M a (U S) _).1,(encode_proj M a (U T) _).1]
  have hs : r m ∈ U S ↔ k ∈ S := mem S k j
  have ht : r m ∈ U T ↔ k ∈ T := mem T k j
  by_cases e : k ∈ S
  · have g : k ∉ T := fun u => hk (iff_of_true e u)
    rw [if_pos (hs.mpr e),if_neg (mt ht.mp g),comp_zero]
    exact ne m
  · have g : k ∈ T := Classical.byContradiction fun u => hk (iff_of_false e u)
    rw [if_neg (mt hs.mp e),if_pos (ht.mpr g),comp_zero]
    exact (ne m).symm


include hx hz hc in
theorem many_vectors
    (bad : ¬ ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t) :
    ∃ (r : Set ℕ → Maps M) (g : Set ℕ → AbsoluteMaps M),
      (∀ S, Ghost M (g S) ∧
        (∀ b, g S b ≫ fold M b = defect M F w b.val.base) ∧
        (∀ (n : ℕ) (b : Vertex B), inc (layerCone M b.val.base) ⟨n⟩ ≫ r S n b = g S b) ∧
        (∀ n (b c : Vertex B) (u : Arrow b.val c.val),
          r S n b ≫ along M b (b := c) u = coneMap M u n ≫ r S n c) ∧
        r S i a ∈ deep M a i (W M a) ∧ r S i a ≫ fold M a = z 0) ∧
      (∀ S T, S ≠ T → ∀ j, ∃ n > j,
        r S i a ≫ proj M a n ≠ r T i a ≫ proj M a n) ∧
      (CompactSpec.Compact (sl M a i) → Function.Injective (fun S => g S a)) := by
  obtain ⟨d,fd,dep,ev,hd⟩ := presented_vector M a F w x hx i z hz
  obtain ⟨U,hu⟩ := separate M a i (vector M d i a)
    (unbounded_support M a F w i z hz c hc bad d hd)
  let r : Set ℕ → Maps M := fun S n b => vector M d n b ≫ encode M b (U S)
  let g : Set ℕ → AbsoluteMaps M := fun S b => absolute M b d ≫ encode M b (U S)
  have abs (S : Set ℕ) (n : ℕ) (b : Vertex B) : inc (layerCone M b.val.base) ⟨n⟩ ≫ r S n b = g S b := by
    unfold g r
    rw [absolute_at M b d n,Category.assoc]
  refine ⟨r,g,?_,hu,?_⟩
  · intro S
    refine ⟨encode_ghost M (absolute_ghost M d) (U S),?_,abs S,?_,?_,?_⟩
    · intro b
      unfold g
      rw [Category.assoc,encode_fold,fd]
    · intro n b c u
      unfold r
      rw [Category.assoc,encode_natural,← Category.assoc,natural,Category.assoc]
    · intro l e
      obtain ⟨t,ht⟩ := dep l e
      exact ⟨t ≫ encode M a (U S),by unfold r; rw [ht,Category.assoc]⟩
    · unfold r
      rw [Category.assoc,encode_fold,ev]
  · intro compact S T eq
    by_contra h
    obtain ⟨j,hj⟩ := finite_difference M a i compact (v := r S i a) (u := r T i a)
      ((abs S i a).trans (eq.trans (abs T i a).symm))
    obtain ⟨n,e,ne⟩ := hu S T h j
    exact ne (hj n e)


/-- Every such absolute map kills compact inputs, since each compact
input into the relative tower is killed at some later stage. -/
theorem absolute_phantom (d : increments M) (A : H) (ha : CompactSpec.Compact A)
    (p : A ⟶ M.T a.val.base) : p ≫ absolute M a d = 0 := by
  obtain ⟨n,h,hn⟩ := compact_dies M a 0 A ha (p ≫ inc (layerCone M a.val.base) ⟨0⟩)
  rw [Category.assoc,seq_inc] at hn
  rw [absolute_at M a d n,← Category.assoc,hn,zero_comp]

include hz hx hc in
theorem center_of_detection
    (detect : ∀ q : M.T a.val.base ⟶ W M a,
      (∀ n, q ≫ proj M a n = 0) →
      (∀ (A : H), CompactSpec.Compact A → ∀ p : A ⟶ M.T a.val.base, p ≫ q = 0) → q = 0)
    (K : H) (ck : CompactSpec.Compact K)
    (l : (seq M a.val).obj i ⟶ K) (r : K ⟶ sl M a i)
    (factor : bd (layerCone M a.val.base) ⟨i⟩ = l ≫ r) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  by_contra bad
  obtain ⟨d,_,_,_,hd⟩ := presented_vector M a F w x hx i z hz
  have zero := detect _ (project_absolute M a d) (absolute_phantom M a d)
  rw [absolute_at M a d i] at zero
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (leg M a i)).2.1 (W M a)).1 (vector M d i a)).mp zero
  change bd (layerCone M a.val.base) ⟨i⟩ ≫ t = vector M d i a at ht
  rw [factor,Category.assoc] at ht
  obtain ⟨s,hs⟩ := ck _ (copies M a).colim (r ≫ t)
  obtain ⟨n,hn,ne⟩ := unbounded_support M a F w i z hz c hc bad d hd (s.sup id + 1)
  have e := hs (proj M a n) 0 (by
    intro k hk
    have nkn : k ≠ n := ne_of_lt (lt_of_le_of_lt (Finset.le_sup (f := id) hk) hn)
    change put M a k ≫ proj M a n = put M a k ≫ 0
    rw [proj,put_weight,if_neg nkn,comp_zero])
  apply ne
  rw [← ht,Category.assoc l,e,comp_zero,comp_zero]

include hz hx hc in
theorem center_of_compact_sources
    (compact : CompactSpec.Compact (sl M a i))
    {J : Type} {D : J → H} (hj : ∀ j, CompactSpec.Compact (D j))
    (b : Cofan D) (hb : IsColimit b)
    (s : M.T a.val.base ⟶ b.pt) (p : b.pt ⟶ M.T a.val.base) (sp : s ≫ p = 𝟙 _) :
    ∃ t : coeff M a i, ∀ n, ∃ v : coeff M a (i+1+n), Admitted M a v ∧
      pull M a (show i ≤ i+1+n by omega) v = c n - t := by
  refine center_of_detection M a F w x hx i z hz c hc ?_ _ compact
    (bd (layerCone M a.val.base) ⟨i⟩) (𝟙 _) (Category.comp_id _).symm
  intro q _ h
  have zero : p ≫ q = 0 := by
    apply Cofan.IsColimit.hom_ext hb
    intro j
    rw [comp_zero,← Category.assoc]
    exact h _ (hj j) _
  rw [← Category.id_comp q,← sp,Category.assoc,zero,comp_zero]

end Copowers
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DeepCoefficients

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open P202.Cellular P202.Topology

/-- The common correction exists exactly when the full defect family is
the total of increments invisible at the selected vertex and stage. -/
theorem deep_center_iff_invisible :
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ n : ℕ, Values M (connectedFamily B) n)
    (_hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
    (a : Vertex B) (i : ℕ) (z : ℕ → Entry M a i),
    (∀ n, (∃ y : Values M (connectedFamily B) (i+1+n), Coherent M (connectedFamily B) y ∧
      Lifts M F w (connectedFamily B) y ∧
      restrict M (connectedFamily B) (show i ≤ i+1+n by omega) y a = z n) ∧
      ∀ l (e : i ≤ l), ∃ t : (seq M a.val).obj l ⟶ M.T a.val.base,
        z n = (seq M a.val).map (homOfLE e) ≫ t) →
    ∀ c : ℕ → (sl M a i ⟶ M.T a.val.base),
    (∀ n, bd (layerCone M a.val.base) ⟨i⟩ ≫ c n = z n - z 0) →
    (∀ n l (e : i < l), ∃ v : sl M a l ⟶ M.T a.val.base,
      (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
        (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨l⟩ from e.le))) ≫ v = c n) →
    ((∃ t : sl M a i ⟶ M.T a.val.base, ∀ n, ∃ v : sl M a (i+1+n) ⟶ M.T a.val.base,
      (∃ y : Values M (connectedFamily B) (i+1+n), Coherent M (connectedFamily B) y ∧
        Null M (connectedFamily B) y ∧ y a = bd (layerCone M a.val.base) ⟨i+1+n⟩ ≫ v) ∧
      (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
        (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨i+1+n⟩ from
          (show i ≤ i+1+n by omega)))) ≫ v = c n - t) ↔
    ∃ d : Summation.increments M, d ∈ Summation.invisible M a i ∧
      Summation.total M d = Summation.prescribed F M w) := by
  intro B F M w inst x hx a i z hz c hc _he
  refine (DeepCoefficients.center_iff_class F M w x hx a i z hz c hc).trans ?_
  change _ ↔ Summation.prescribed F M w ∈ Summation.realizable M a i
  exact QuotientAddGroup.eq_zero_iff _

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftWindows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftStageAnalysis
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Layers
variable {V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]

/-- Nonempty intersection for every nested sequence of translates, with
no requirement that the intersection be a singleton. -/
def CosetComplete (A : ℕ → Submodule ℤ V) : Prop :=
  ∀ z : ℕ → V, (∀ n m, n ≤ m → z m - z n ∈ A n) →
    ∃ q, ∀ n, q - z n ∈ A n

theorem complete_extension (A : ℕ → Submodule ℤ V) (ha : Antitone A) (f : V →ₗ[ℤ] W)
    (im : CosetComplete fun n => (A n).map f)
    (ker : CosetComplete fun n => A n ⊓ LinearMap.ker f) : CosetComplete A := by
  intro z hz
  obtain ⟨b,hb⟩ := im (fun n => f (z n)) (fun n m h =>
    ⟨_,hz n m h,map_sub f _ _⟩)
  choose u hu eu using show ∀ n, ∃ v ∈ A n, f v = b - f (z n) from hb
  have eq (n) : f (u n + z n) = b := by rw [map_add,eu,sub_add_cancel]
  obtain ⟨q,hq⟩ := ker (fun n => u n + z n) (by
    intro n m h
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · rw [add_sub_add_comm]
      exact (A n).add_mem ((A n).sub_mem (ha h (hu m)) (hu n)) (hz n m h)
    · rw [map_sub,eq,eq,sub_self])
  refine ⟨q,fun n => ?_⟩
  have t := (A n).add_mem (hq n).1 (hu n)
  rwa [sub_add_eq_sub_sub,sub_right_comm,sub_add_cancel] at t

theorem complete_shift (A : ℕ → Submodule ℤ V) (ha : Antitone A)
    (c : CosetComplete A) (i : ℕ) : CosetComplete (fun n => A (max i n)) := by
  intro z hz
  obtain ⟨q,hq⟩ := c z (fun n m h => ha (le_max_right _ _) (hz n m h))
  refine ⟨q,fun n => ?_⟩
  simpa only [sub_add_sub_cancel] using
    (A (max i n)).add_mem (hq (max i n)) (hz n _ (le_max_right i n))

variable {B : BU} (M : Realization B) [Preadditive H]

theorem complete_rows (w : M.Invariance) (a : Vertex B) (i : ℕ)
    (c : ∀ k ≤ i, CosetComplete (pieces M a i k)) : CosetComplete (rows M a i) := by
  have aux (k : ℕ) (le : k ≤ i+1) : CosetComplete (columns M a i k) := by
    induction le using Nat.decreasingInduction with
    | self =>
      intro z hz
      refine ⟨z 0,fun n => ?_⟩
      have he : z n - z 0 = 0 := by
        obtain ⟨v,hv,eq⟩ := hz 0 n (Nat.zero_le n)
        rw [← eq]
        exact boundaryRange_zero M w _ (proj_boundary M _ ((images_mem M).mp hv.1))
      rw [sub_eq_zero.mp he,sub_self]
      exact Submodule.zero_mem _
    | of_succ k h ih =>
      apply complete_extension _ (columns_anti M a i k) (post (step M a k)) _ (c k (by omega))
      simp only [columns_step]
      exact ih
  have eq : columns M a i 0 = rows M a i := by
    funext j
    ext q
    constructor
    · rintro ⟨v,hv,rfl⟩
      change v ≫ 𝟙 _ ∈ _
      rwa [Category.comp_id]
    · exact fun h => ⟨q,h,Category.comp_id q⟩
  rw [← eq]
  exact aux 0 (Nat.zero_le _)

theorem complete_images (w : M.Invariance) (a : Vertex B) (i : ℕ)
    (c : ∀ n ≤ i, ∀ k ≤ n, CosetComplete (pieces M a n k)) :
    CosetComplete (images M a i) := by
  induction i with
  | zero =>
    have eq : rows M a 0 = images M a 0 := by
      funext j
      apply inf_eq_left.mpr
      intro q hq
      obtain ⟨z,_,nz,rfl⟩ := (images_mem M).mp hq
      exact LinearMap.mem_ker.mpr
        (restrict_null M (connectedFamily B) (le_max_left 0 j) nz a)
    rw [← eq]
    exact complete_rows M w a 0 (c 0 le_rfl)
  | succ i ih =>
    apply complete_extension _ (images_anti M a _)
      (pre (R := (seq M a.val).obj i) (S := (seq M a.val).obj (i+1)) (step M a (i+1))) _
      (complete_rows M w a _ (c _ le_rfl))
    simp only [prev_image]
    exact complete_shift _ (images_anti M a i) (ih fun n h => c n (by omega)) _

end Layers

open Layers
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
  (x : ∀ i : ℕ, Values M (connectedFamily B) i)
  (hx : ∀ i, Coherent M (connectedFamily B) (x i) ∧ Lifts M F w (connectedFamily B) (x i))

include hx in
theorem realized_of_complete (a : Vertex B) (i : ℕ)
    (c : ∀ n ≤ i, ∀ k ≤ n, CosetComplete (pieces M a n k)) :
    ∃ p, Realized M F w (connectedFamily B) a i p := by
  let z (n : ℕ) : Entry M a i := blockDiff M x (le_max_left i n) a
  obtain ⟨q,hq⟩ := complete_images M w a i c z (by
    intro n m h
    apply (images_mem M).mpr
    have e := residues_nested F M w x hx a (le_max_left i n) (max_le_max_left i h)
      (residues_center F M w x hx a (le_max_left i m))
    apply (images_mem M).mp
    rw [← neg_sub]
    exact (images M a i n).neg_mem ((images_mem M).mpr e))
  refine ⟨(show Entry M a i from x i a) - q,fun j h => (residues_iff F M w x hx a h q).mp ?_⟩
  apply residues_nested F M w x hx a h (le_max_right i j)
  change z j - q ∈ projected M (connectedFamily B) a (le_max_left i j)
  rw [← neg_sub]
  exact (images_mem M).mp ((images M a i j).neg_mem (hq j))

include hx in
theorem incomplete_piece (a : Vertex B) (i : ℕ)
    (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p) :
    ∃ n ≤ i, ∃ k ≤ n, ∃ z : ℕ → ((seq M a.val).obj n ⟶ tailObj M a k),
      (∀ j l, j ≤ l → z l - z j ∈ pieces M a n k j) ∧
      (∀ q, ∃ j, q - z j ∉ pieces M a n k j) := by
  have h := mt (realized_of_complete F M w x hx a i) bad
  unfold CosetComplete at h
  push Not at h
  exact h


open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open TelescopeSpec (next)

/-- With an unrestricted fixed target, the difference equation on the
relative objects is always solvable. This makes no assertion of nullity. -/
theorem relative_sum (a : Vertex B) {Z : H}
    (d : ∀ n : ℕ, (seq M a.val).obj n ⟶ Z) :
    ∃ s : ∀ n : ℕ, (seq M a.val).obj n ⟶ Z, ∀ n,
      s n - (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ s (n+1) = d n := by
  let down : Filtration.Index ⥤ ℕ :=
    (show Monotone (ULift.down : Filtration.Index → ℕ) from fun _ _ h => h).functor
  let D := down ⋙ seq M a.val
  obtain ⟨c,hc⟩ := Telescope.existence D
  have hz : ∀ n : ℕ, c.ι.app ⟨n⟩ = 0 :=
    compatible_zero M a (fun n => c.ι.app ⟨n⟩) (fun n => c.w (TelescopeSpec.step ⟨n⟩))
  have kills (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ c.pt) : f = 0 := by
    obtain ⟨⟨n⟩,g,rfl⟩ := (Telescope.compactMaps D c hc A ha).1 f
    rw [hz,comp_zero]
  have iso : IsIso (0 : c.pt ⟶ c.pt) := by
    apply Telescope.detect
    intro j
    obtain ⟨_,rep⟩ := Triangles.repAll.{0} j
    have eq : (Triangles.P j).map (0 : c.pt ⟶ c.pt) = 𝟙 _ := by
      apply ConcreteCategory.hom_ext
      intro v
      obtain ⟨f,hf⟩ := (rep c.pt).2 ((Triangles.P j).map (0 : c.pt ⟶ c.pt) v)
      obtain ⟨g,hg⟩ := (rep c.pt).2 v
      have ha : CompactSpec.Compact (L.obj (convenientShift j Triangles.sphereSeq.{0})) :=
        Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
      rw [kills _ ha f] at hf
      rw [kills _ ha g] at hg
      exact hf.symm.trans hg
    rw [eq]
    infer_instance
  obtain ⟨S,hS,_⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨l,inj,_⟩ := Telescope.milnor S hS D c hc Z
  let y : ∀ i, D.obj i ⟶ Z := fun i => d i.down
  have eq : QuotientAddGroup.mk' (TelescopeSpec.delta D Z).range y = 0 := by
    apply inj
    rw [← cancel_epi (0 : c.pt ⟶ c.pt),zero_comp,zero_comp]
  obtain ⟨s,hs⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
  exact ⟨fun n => s ⟨n⟩,fun n => congrFun hs ⟨n⟩⟩


/-- Solving objectwise automatically preserves coherence by uniqueness
for the mixed source and target. -/
theorem coherent_sum (d : ∀ n, Values M (connectedFamily B) n)
    (hd : ∀ n, Coherent M (connectedFamily B) (d n)) :
    ∃ s : ∀ n, Values M (connectedFamily B) n,
      (∀ n, Coherent M (connectedFamily B) (s n)) ∧
      ∀ n, s n - restrict M (connectedFamily B) (Nat.le_succ n) (s (n+1)) = d n := by
  choose y hy using fun a : Vertex B => relative_sum M a (Z := M.T a.val.base) (fun n => d n a)
  refine ⟨fun n a => y a n,?_,fun n => funext fun a => hy a n⟩
  intro n a b u
  change Arrow a.val b.val at u
  apply sub_eq_zero.mp
  refine compatible_zero M a (Z := M.T b.val.base)
    (fun i => y a i ≫ M.arrow u.mor - coneMap M u i ≫ y b i) ?_ n
  intro i
  have e := hd i a b u
  rw [← hy a i,← hy b i,Preadditive.sub_comp,Preadditive.comp_sub,
    Category.assoc,← Category.assoc (coneMap M u i),seq_comm,Category.assoc] at e
  rw [Preadditive.comp_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp e).symm

/-- A limit of piecewise Cauchy data with a coherent tail at every stage.
Consecutive tails differ by coherent null tuples, so that the induced
endomorphism on the absolute object is independent of the stage. -/
theorem coherent_limit (a : Vertex B) (n k : ℕ)
    (z : ℕ → ((seq M a.val).obj n ⟶ tailObj M a k))
    (hz : ∀ j l, j ≤ l → z l - z j ∈ pieces M a n k j) :
    ∃ q, ∃ s : ∀ j, Values M (connectedFamily B) j,
      (∀ j, Coherent M (connectedFamily B) (s j)) ∧
      (∀ j, Null M (connectedFamily B)
        (s j - restrict M (connectedFamily B) (Nat.le_succ j) (s (j+1)))) ∧
      ∀ j (h : n ≤ j), q - z j = (seq M a.val).map (homOfLE h) ≫ s j a ≫ quotient M a k := by
  have ex (j : ℕ) : ∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ h : n ≤ j, (seq M a.val).map (homOfLE h) ≫ u a ≫ quotient M a k = z (j+1) - z j := by
    by_cases e : n ≤ j
    · obtain ⟨⟨v,hv,eq⟩,_⟩ := hz j (j+1) (Nat.le_succ j)
      obtain ⟨u,cu,nu,eu⟩ := (images_mem_of_le M e).mp hv.1
      refine ⟨u,cu,nu,fun h => ?_⟩
      rw [← Category.assoc]
      change restrict M (connectedFamily B) e u a ≫ quotient M a k = _
      rw [eu]
      exact eq
    · exact ⟨0,by intro b c f; simp,by intro b; simp,fun h => (e h).elim⟩
  choose d cd nd hd using ex
  obtain ⟨s,cs,hs⟩ := coherent_sum M d cd
  refine ⟨(show (seq M a.val).obj n ⟶ tailObj M a k from s n a ≫ quotient M a k) + z n,s,cs,fun j => by rw [hs]; exact nd j,?_⟩
  intro j h
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have e := hd j h
    rw [← hs j,Pi.sub_apply,restrict,Preadditive.sub_comp,Category.assoc,
      Preadditive.comp_sub,← ih,← Category.assoc] at e
    erw [← (seq M a.val).map_comp (homOfLE h) (homOfLE (Nat.le_succ j))] at e
    rw [show homOfLE (Nat.le.step h) = homOfLE h ≫ homOfLE (Nat.le_succ j)
      from Subsingleton.elim _ _]
    rw [sub_right_comm,sub_left_inj] at e
    rw [← e,sub_sub_cancel]

/-- Every Cauchy sequence for the filtration by the cell pieces has
a stable limit for the larger filtration by all relative maps. -/
theorem ambient_limit (a : Vertex B) (n k : ℕ)
    (z : ℕ → ((seq M a.val).obj n ⟶ tailObj M a k))
    (hz : ∀ j l, j ≤ l → z l - z j ∈ pieces M a n k j) :
    ∃ q, ∀ j (h : n ≤ j), ∃ t : (seq M a.val).obj j ⟶ tailObj M a k,
      q - z j = (seq M a.val).map (homOfLE h) ≫ t := by
  obtain ⟨q,s,_,_,e⟩ := coherent_limit M a n k z hz
  exact ⟨q,fun j h => ⟨_,e j h⟩⟩

/- Failure at stage i forces a single piece at a finite index j
to miss an ambient limit of its own elements. -/
include hx in
theorem missing_limit (a : Vertex B) (i : ℕ)
    (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p) :
    ∃ n ≤ i, ∃ k ≤ n, ∃ j, ∃ (hj : n ≤ j), ∃ q : (seq M a.val).obj n ⟶ tailObj M a k,
      q ∉ pieces M a n k j ∧
      ∀ l (h : j ≤ l), ∃ v ∈ pieces M a n k j,
        ∃ t : (seq M a.val).obj l ⟶ tailObj M a k,
          q - v = (seq M a.val).map (homOfLE (hj.trans h)) ≫ t := by
  obtain ⟨n,hn,k,hk,z,hz,bz⟩ := incomplete_piece F M w x hx a i bad
  obtain ⟨q,hq⟩ := ambient_limit M a n k z hz
  obtain ⟨j,hj⟩ := bz q
  let m := max n j
  have jm : j ≤ m := le_max_right _ _
  have nm : n ≤ m := le_max_left _ _
  refine ⟨n,hn,k,hk,m,nm,q - z m,?_,?_⟩
  · intro h
    apply hj
    simpa only [sub_add_sub_cancel] using
      (pieces M a n k j).add_mem (pieces_anti M a n k jm h) (hz j m jm)
  · intro l h
    refine ⟨z l - z m,hz m l h,?_⟩
    rw [sub_sub_sub_cancel_right]
    exact hq l (nm.trans h)


/-- The indeterminacy in the ambient limit, before imposing any
cell constraints. -/
def deep (a : Vertex B) (n : ℕ) (Z : H) : Submodule ℤ ((seq M a.val).obj n ⟶ Z) where
  carrier := {q | ∀ l (h : n ≤ l), ∃ t : (seq M a.val).obj l ⟶ Z,
    q = (seq M a.val).map (homOfLE h) ≫ t}
  zero_mem' := fun _ _ => ⟨0,(comp_zero).symm⟩
  add_mem' := by
    intro p q hp hq l h
    obtain ⟨u,hu⟩ := hp l h
    obtain ⟨v,hv⟩ := hq l h
    exact ⟨u+v,by rw [hu,hv,Preadditive.comp_add]⟩
  smul_mem' := by
    intro c p hp l h
    obtain ⟨u,hu⟩ := hp l h
    exact ⟨c • u,by rw [hu,Preadditive.comp_zsmul]⟩

theorem deep_phantom (a : Vertex B) (n : ℕ) (Z : H) {q} (hq : q ∈ deep M a n Z)
    (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M a.val).obj n) :
    f ≫ q = 0 := by
  obtain ⟨l,h,e⟩ := compact_dies M a n A ha f
  obtain ⟨t,ht⟩ := hq l h
  rw [ht,← Category.assoc,e,zero_comp]
omit [Preadditive H] in

/-- When the pieces admit limits modulo the indeterminacy, the residual
completeness problem only involves phantom maps. -/
theorem complete_modulo {V : Type*} [AddCommGroup V] [Module ℤ V]
    (A : ℕ → Submodule ℤ V) (ha : Antitone A) (D : Submodule ℤ V)
    (hd : CosetComplete fun j => A j ⊓ D)
    (hm : ∀ z : ℕ → V, (∀ j l, j ≤ l → z l - z j ∈ A j) →
      ∃ q, ∀ j, ∃ d ∈ D, q - z j - d ∈ A j) :
    CosetComplete A := by
  intro z hz
  obtain ⟨q,hq⟩ := hm z hz
  choose d hd' ed using hq
  obtain ⟨t,ht⟩ := hd d (by
    intro j l h
    refine ⟨?_,D.sub_mem (hd' l) (hd' j)⟩
    have eq : d l - d j = (q - z j - d j) - (q - z l - d l) - (z l - z j) := by abel
    rw [eq]
    exact (A j).sub_mem ((A j).sub_mem (ed j) (ha h (ed l))) (hz j l h))
  refine ⟨q-t,fun j => ?_⟩
  rw [show q - t - z j = q - z j - d j - (t - d j) by abel]
  exact (A j).sub_mem (ed j) (ht j).1

def ClosedModuloDeep (a : Vertex B) (n k j : ℕ) : Prop :=
  ∀ q : (seq M a.val).obj n ⟶ tailObj M a k,
    (∀ l (h : n ≤ l), j ≤ l → ∃ v ∈ pieces M a n k j,
      ∃ t : Values M (connectedFamily B) l, Coherent M (connectedFamily B) t ∧
        q - v = (seq M a.val).map (homOfLE h) ≫ t a ≫ quotient M a k) →
    ∃ d ∈ deep M a n (tailObj M a k), q - d ∈ pieces M a n k j

include hx in
theorem realized_of_closure (a : Vertex B) (i : ℕ)
    (cl : ∀ n ≤ i, ∀ k ≤ n, ∀ j, ClosedModuloDeep M a n k j)
    (ph : ∀ n ≤ i, ∀ k ≤ n, CosetComplete fun j =>
      pieces M a n k j ⊓ deep M a n (tailObj M a k)) :
    ∃ p, Realized M F w (connectedFamily B) a i p := by
  apply realized_of_complete F M w x hx
  intro n hn k hk
  apply complete_modulo _ (pieces_anti M a n k) _ (ph n hn k hk)
  intro z hz
  obtain ⟨q,s,cs,_,hq⟩ := coherent_limit M a n k z hz
  refine ⟨q,fun j => cl n hn k hk j (q - z j) ?_⟩
  intro l h e
  refine ⟨z l - z j,hz j l e,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact ⟨s l,cs l,hq l h⟩


namespace Windows

section
variable {U V W : ConvenientSpectrum.{0}} (f : U ⟶ V) (g : V ⟶ W) (r : U ⟶ W)
  (e : f ≫ g = r)

def insert (e : f ≫ g = r) :=
  L.map (onCone (𝟙 U) g (show f ≫ g = 𝟙 U ≫ r by rw [Category.id_comp,e]))

def collapse (e : f ≫ g = r) :=
  L.map (onCone f (𝟙 W) (show r ≫ 𝟙 W = f ≫ g by rw [Category.comp_id,e]))

theorem id_cone_zero (V : ConvenientSpectrum.{0}) :
    𝟙 (L.obj (convenientMappingCofiber (𝟙 V))) = 0 := by
  obtain ⟨a,b,c⟩ := Triangles.exactness (inferInstance : Preadditive H) (𝟙 V)
  have i : L.map (convenientCofiberInclusion (𝟙 V)) = 0 := by
    have h := ((a _).1 (L.map (convenientCofiberInclusion (𝟙 V)))).mpr
      ⟨𝟙 _,Category.comp_id _⟩
    simpa using h
  have d : L.map (convenientBoundary (𝟙 V)) = 0 := by
    have h := ((c _).2 (L.map (convenientBoundary (𝟙 V)))).mpr ⟨𝟙 _,Category.id_comp _⟩
    change L.map (convenientBoundary (𝟙 V)) ≫ (suspensionFunctor ⋙ L).map (𝟙 V) = 0 at h
    rw [CategoryTheory.Functor.map_id] at h
    exact (Category.comp_id _).symm.trans h
  obtain ⟨v,hv⟩ := ((b _).1 (𝟙 _)).mp (by dsimp only; rw [i,zero_comp])
  dsimp only at hv
  rw [← hv,d,zero_comp]

include e in
theorem insert_collapse : insert f g r e ≫ collapse f g r e = 0 := by
  let l := onCone f (𝟙 V) (show f ≫ 𝟙 V = f ≫ 𝟙 V from rfl)
  let m := onCone (𝟙 V) g (show 𝟙 V ≫ g = 𝟙 V ≫ g from rfl)
  have eq : insert f g r e ≫ collapse f g r e = L.map l ≫ L.map m := by
    unfold insert collapse l m
    rw [← L.map_comp,← L.map_comp,onCone_comp,onCone_comp]
    simp
  rw [eq,← Category.id_comp (L.map m),id_cone_zero,zero_comp,comp_zero]

include e in
/-- Exactness for two successive inclusions. This uses the specified maps
of cofibers so that the second arrow is the actual tower transition. -/
theorem factor_iff {Z : H} (q : L.obj (convenientMappingCofiber r) ⟶ Z) :
    insert f g r e ≫ q = 0 ↔ ∃ t, collapse f g r e ≫ t = q := by
  constructor
  · intro h
    have hi : L.map (convenientCofiberInclusion f) ≫ insert f g r e =
        L.map g ≫ L.map (convenientCofiberInclusion r) := by
      rw [insert,← L.map_comp,onCone_inc,L.map_comp]
    have hc : L.map (convenientCofiberInclusion r) ≫ collapse f g r e =
        L.map (convenientCofiberInclusion g) := by
      rw [collapse,← L.map_comp,onCone_inc,Category.id_comp]
    have hd : insert f g r e ≫ L.map (convenientBoundary r) =
        L.map (convenientBoundary f) := by
      rw [insert,← L.map_comp,onCone_bd,L.map_comp]
      change _ ≫ (suspensionFunctor ⋙ L).map (𝟙 U) = _
      rw [CategoryTheory.Functor.map_id,Category.comp_id]
    have hb : collapse f g r e ≫ L.map (convenientBoundary g) =
        L.map (convenientBoundary r) ≫ L.map (convenientSuspendedMap f) := by
      rw [collapse,← L.map_comp,onCone_bd,L.map_comp]
    obtain ⟨v,hv⟩ := (((Triangles.exactness (inferInstance : Preadditive H) g).1 Z).1
      (L.map (convenientCofiberInclusion r) ≫ q)).mp (by
        dsimp only
        rw [← Category.assoc,← hi,Category.assoc,h,comp_zero])
    dsimp only at hv
    obtain ⟨s,hs⟩ := (((Triangles.exactness (inferInstance : Preadditive H) r).2.1 Z).1
      (q - collapse f g r e ≫ v)).mp (by
        dsimp only
        rw [Preadditive.comp_sub,← Category.assoc _ (collapse _ _ _ _),hc,hv,sub_self])
    dsimp only at hs
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H) f).2.2 Z).1 s).mp
      (by dsimp only; rw [← hd,Category.assoc,hs,Preadditive.comp_sub,h,← Category.assoc,
        insert_collapse,zero_comp,sub_zero])
    dsimp only at ht
    refine ⟨L.map (convenientBoundary g) ≫ t + v,?_⟩
    rw [Preadditive.comp_add,← Category.assoc,hb,Category.assoc,ht,hs,sub_add_cancel]
  · rintro ⟨t,rfl⟩
    rw [← Category.assoc,insert_collapse,zero_comp]

end

omit [Preadditive H] in
private theorem congrCone {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}
    {r r' : U ⟶ U'} {s s' : V ⟶ V'}
    {k : f ≫ s = r ≫ g} {k' : f ≫ s' = r' ≫ g}
    (e : r = r') (l : s = s') : onCone r s k = onCone r' s' k' := by
  subst r' s'
  rfl

variable (a : Vertex B) {i j : ℕ}

abbrev link (h : i ≤ j) :=
  ((layers a.val.base).diagram M).map (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h))

abbrev leg (i : ℕ) := (layerCone M a.val.base).ι.app ⟨i⟩

omit [Preadditive H] in
theorem comm (h : i ≤ j) : link M a h ≫ leg M a j = leg M a i :=
  (layerCone M a.val.base).w _

def test (h : i ≤ j) : L.obj (convenientMappingCofiber (link M a h)) ⟶ (seq M a.val).obj i :=
  insert _ _ _ (comm M a h)

theorem advance_eq (h : i < j) :
    (seq M a.val).map (homOfLE h.le) = collapse _ _ _ (comm M a h.le) := by
  change i+1 ≤ j at h
  induction j,h using Nat.le_induction with
  | base => exact seq_step M a.val i
  | succ j e ih =>
    rw [show homOfLE (Nat.le_of_lt (Nat.le.step e : i < j+1)) =
        homOfLE (Nat.le_of_lt e) ≫ homOfLE (Nat.le_succ j) from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_comp,ih,seq_step]
    unfold collapse advance
    rw [← L.map_comp,onCone_comp]
    apply congrArg L.map
    apply congrCone
    · unfold link
      rw [← CategoryTheory.Functor.map_comp]
      rfl
    · exact Category.id_comp _

theorem test_iff (h : i < j) {Z : H} (q : (seq M a.val).obj i ⟶ Z) :
    test M a h.le ≫ q = 0 ↔ ∃ t, (seq M a.val).map (homOfLE h.le) ≫ t = q := by
  rw [advance_eq M a h]
  exact factor_iff _ _ _ (comm M a h.le) q

theorem deep_iff {Z : H} (q : (seq M a.val).obj i ⟶ Z) :
    q ∈ deep M a i Z ↔ ∀ j (h : i < j), test M a h.le ≫ q = 0 := by
  constructor
  · intro hq j h
    obtain ⟨t,e⟩ := hq j h.le
    exact (test_iff M a h q).mpr ⟨t,e.symm⟩
  · intro ht j h
    rcases h.eq_or_lt with rfl|e
    · exact ⟨q,by simp⟩
    obtain ⟨t,r⟩ := (test_iff M a e q).mp (ht j e)
    exact ⟨t,r.symm⟩

/-- For maps out of the suspended skeleton, the vanishing condition
is exactly extension over the indicated larger skeleton. -/
theorem extend_iff (h : i ≤ j) {Z : H} (t : sl M a i ⟶ Z) :
    test M a h ≫ bd (layerCone M a.val.base) ⟨i⟩ ≫ t = 0 ↔
      ∃ v, (suspensionFunctor ⋙ L).map (link M a h) ≫ v = t := by
  have hd : test M a h ≫ bd (layerCone M a.val.base) ⟨i⟩ =
      L.map (convenientBoundary (link M a h)) := by
    unfold test insert bd
    rw [← L.map_comp,onCone_bd,L.map_comp]
    change _ ≫ (suspensionFunctor ⋙ L).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
  rw [← Category.assoc,hd]
  exact ((Triangles.exactness (inferInstance : Preadditive H) (link M a h)).2.2 Z).1 t

theorem deep_boundary {Z : H} (t : sl M a i ⟶ Z) :
    bd (layerCone M a.val.base) ⟨i⟩ ≫ t ∈ deep M a i Z ↔
      ∀ j (h : i < j), ∃ v, (suspensionFunctor ⋙ L).map (link M a h.le) ≫ v = t := by
  rw [deep_iff]
  exact forall_congr' fun _ => forall_congr' fun h => extend_iff M a h.le t

/-- Individual extensions of a suspended map to every skeleton suffice
for a deep boundary. A compatible family would make this boundary zero. -/
theorem deep_null_iff {Z : H} (q : (seq M a.val).obj i ⟶ Z)
    (nq : inc (layerCone M a.val.base) ⟨i⟩ ≫ q = 0) :
    q ∈ deep M a i Z ↔ ∃ t : sl M a i ⟶ Z,
      bd (layerCone M a.val.base) ⟨i⟩ ≫ t = q ∧
      ∀ j (h : i < j), ∃ v, (suspensionFunctor ⋙ L).map (link M a h.le) ≫ v = t := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (leg M a i)).2.1 Z).1 q).mp nq
    change bd (layerCone M a.val.base) ⟨i⟩ ≫ t = q at ht
    exact ⟨t,ht,(deep_boundary M a t).mp (ht.symm ▸ h)⟩
  · rintro ⟨t,rfl,ht⟩
    exact (deep_boundary M a t).mpr ht

theorem projected_vanish (h : i < j) {q : Entry M a i}
    (hq : q ∈ images M a i j) : test M a h.le ≫ q = 0 := by
  obtain ⟨y,_,_,e⟩ := (images_mem_of_le M h.le).mp hq
  exact (test_iff M a h q).mpr ⟨y a,e⟩

theorem realized_deep {p : Entry M a i} (hp : Realized M F w (connectedFamily B) a i p) :
    p ∈ deep M a i (M.T a.val.base) := by
  intro j h
  obtain ⟨y,_,_,e⟩ := hp j h
  exact ⟨y a,e.symm⟩

include hx in
theorem residue_test (h : i < j) {q : Entry M a i} (hq : q ∈ residues M x a h.le) :
    test M a h.le ≫ q = test M a h.le ≫ x i a := by
  obtain ⟨y,_,_,e⟩ := (residues_iff F M w x hx a h.le q).mp hq
  have hz := (test_iff M a h ((show Entry M a i from x i a) - q)).mpr ⟨y a,e⟩
  rw [Preadditive.comp_sub,sub_eq_zero] at hz
  exact hz.symm


abbrev coeff (i : ℕ) := sl M a i ⟶ M.T a.val.base

abbrev pull (h : i ≤ j) (v : coeff M a j) : coeff M a i :=
  (suspensionFunctor ⋙ L).map (link M a h) ≫ v

abbrev boundary (t : coeff M a i) : Entry M a i :=
  bd (layerCone M a.val.base) ⟨i⟩ ≫ t

/-- These coefficients are admitted by the full network, as opposed
to having merely an objectwise null boundary. -/
def Admitted (t : coeff M a i) : Prop :=
  ∃ z : Values M (connectedFamily B) i, Coherent M (connectedFamily B) z ∧
    Null M (connectedFamily B) z ∧ z a = boundary M a t

theorem natural_boundary (h : i < j) (v : coeff M a j) :
    boundary M a (pull M a h.le v) =
      (seq M a.val).map (homOfLE h.le) ≫ boundary M a v := by
  rw [advance_eq M a h]
  unfold boundary pull collapse bd
  rw [← Category.assoc (L.map (onCone _ _ _)),← L.map_comp,onCone_bd,L.map_comp,
    Category.assoc]
  rfl

theorem projected_iff (h : i < j) (t : coeff M a i) :
    boundary M a t ∈ images M a i j ↔
      ∃ v : coeff M a j, Admitted M a v ∧ pull M a h.le v = t := by
  rw [images_mem_of_le M h.le]
  constructor
  · rintro ⟨z,cz,nz,hz⟩
    obtain ⟨u,hu⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (leg M a j)).2.1 (M.T a.val.base)).1 (z a)).mp (nz a)
    change coeff M a j at u
    change boundary M a u = z a at hu
    have eq : boundary M a (pull M a h.le u) = boundary M a t := by
      rw [natural_boundary M a h,hu]
      exact hz
    have hzero : boundary M a (t - pull M a h.le u) = 0 := by
      unfold boundary at *
      rw [Preadditive.comp_sub,eq,sub_self]
    obtain ⟨b,hb⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (leg M a i)).2.2 (M.T a.val.base)).1 _).mp hzero
    let s : coeff M a j := (suspensionFunctor ⋙ L).map (leg M a j) ≫ b
    have n : boundary M a s = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H)
        (leg M a j)).2.2 (M.T a.val.base)).1 _).mpr ⟨b,rfl⟩
    have p : pull M a h.le s = t - pull M a h.le u := by
      unfold pull s
      rw [← Category.assoc,← CategoryTheory.Functor.map_comp,comm]
      exact hb
    refine ⟨s + u,⟨z,cz,nz,?_⟩,?_⟩
    · unfold boundary at n hu ⊢
      rw [Preadditive.comp_add,n,zero_add,hu]
    · unfold pull at p ⊢
      rw [Preadditive.comp_add,p,sub_add_cancel]
  · rintro ⟨v,⟨z,cz,nz,hz⟩,rfl⟩
    refine ⟨z,cz,nz,?_⟩
    rw [natural_boundary M a h,← hz]
    rfl


/-- A coefficient for the discrepancy from each strictly later lift. -/
def Centers (i : ℕ) (c : ∀ j, i < j → coeff M a i) : Prop :=
  ∀ j (h : i < j), boundary M a (c j h) = blockDiff M x h.le a

include hx in
theorem centers_exist (i : ℕ) : ∃ c, Centers M x a i c := by
  have ex (j : ℕ) (h : i < j) : ∃ t : coeff M a i,
      boundary M a t = blockDiff M x h.le a :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      (leg M a i)).2.1 (M.T a.val.base)).1 _).mp ((blockDiff_spec F M w x hx h.le).2 a)
  choose c hc using ex
  exact ⟨c,hc⟩

variable {c : ∀ j, i < j → coeff M a i}

theorem center_mem (hc : Centers M x a i c) (t : coeff M a i) (h : i < j) :
    boundary M a t ∈ residues M x a h.le ↔
    ∃ v : coeff M a j, Admitted M a v ∧ pull M a h.le v = c j h - t := by
  rw [← projected_iff M a h,images_mem_of_le M h.le]
  change (show Entry M a i from blockDiff M x h.le a) - boundary M a t ∈ projected M (connectedFamily B) a h.le ↔ _
  rw [← hc j h]
  unfold boundary
  rw [Preadditive.comp_sub]

include hx in
theorem center_nested (hc : Centers M x a i c) (h : i < j) {l : ℕ} (e : j ≤ l) :
    ∃ v : coeff M a j, Admitted M a v ∧
      pull M a h.le v = c j h - c l (lt_of_lt_of_le h e) := by
  apply (center_mem M x a hc _ h).mp
  rw [hc]
  exact residues_nested F M w x hx a h.le e (residues_center F M w x hx a _)

include hx in
theorem realized_iff (hc : Centers M x a i c) :
    (∃ p, Realized M F w (connectedFamily B) a i p) ↔
    ∃ t : coeff M a i, ∀ j (h : i < j),
      ∃ v : coeff M a j, Admitted M a v ∧ pull M a h.le v = c j h - t := by
  constructor
  · rintro ⟨p,hp⟩
    have res (j : ℕ) (h : i ≤ j) :
        x i a - p ∈ residues M x a h := by
      apply (residues_iff F M w x hx a h _).mpr
      rw [sub_sub_cancel]
      exact hp j h
    have null : inc (layerCone M (connectedFamily B a).base) ⟨i⟩ ≫ (x i a - p) = 0 := by
      obtain ⟨y,_,ly,ey⟩ := hp i le_rfl
      rw [Preadditive.comp_sub,(hx i).2 a,← ey,restrict_lifts M F w (connectedFamily B) le_rfl ly a,sub_self]
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
      (leg M a i)).2.1 (M.T a.val.base)).1 _).mp null
    change boundary M a (i := i) t = x i a - p at ht
    refine ⟨t,fun j h => (center_mem M x a hc t h).mp ?_⟩
    rw [ht]
    exact res j h.le
  · rintro ⟨t,ht⟩
    refine ⟨(show Entry M a i from x i a) - boundary M a t,fun j h =>
      (residues_iff F M w x hx a h _).mp ?_⟩
    have e := Nat.lt_succ_of_le h
    exact residues_nested F M w x hx a h (Nat.le_succ j)
      ((center_mem M x a hc t e).mpr (ht _ e))


include hx in
theorem realized_of_zero_projection (h : i ≤ j)
    (zero : ∀ q ∈ images M a i j, q = 0) :
    Realized M F w (connectedFamily B) a i (restrict M (connectedFamily B) h (x j) a) := by
  intro k hk
  let l := max j k
  have jl : j ≤ l := le_max_left _ _
  have kl : k ≤ l := le_max_right _ _
  refine ⟨_,restrict_coherent M _ kl (hx l).1,restrict_lifts M F w _ kl (hx l).2,?_⟩
  obtain ⟨cz,nz⟩ := blockDiff_spec F M w x hx jl
  have eq := zero _ ((images_mem_of_le M h).mpr
    (show restrict M (connectedFamily B) h (blockDiff M x jl) a ∈
        projected M (connectedFamily B) a h from ⟨_,cz,nz,rfl⟩))
  have sub : restrict M (connectedFamily B) h (blockDiff M x jl) a =
      restrict M (connectedFamily B) h (x j) a -
        restrict M (connectedFamily B) h (restrict M (connectedFamily B) jl (x l)) a := by
    simp only [blockDiff,restrict,Pi.sub_apply,Preadditive.comp_sub]
  rw [sub,sub_eq_zero,restrict_twice] at eq
  rw [restrict_twice]
  exact eq.symm

include hx in
/-- A splitting is only needed up to a later skeleton and after suspension. -/
theorem realized_of_extension (h : i < j)
    (v : (suspensionFunctor ⋙ L).obj (layerCone M a.val.base).pt ⟶ sl M a j)
    (hv : (suspensionFunctor ⋙ L).map (leg M a i) ≫ v =
      (suspensionFunctor ⋙ L).map (link M a h.le)) :
    Realized M F w (connectedFamily B) a i
      (restrict M (connectedFamily B) h.le (x j) a) := by
  apply realized_of_zero_projection F M w x hx
  intro q hq
  obtain ⟨z,_,nz,ez⟩ := (images_mem_of_le M h.le).mp hq
  obtain ⟨u,hu⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (leg M a j)).2.1 (M.T a.val.base)).1 (z a)).mp (nz a)
  change coeff M a j at u
  change boundary M a u = z a at hu
  have eq : boundary M a (pull M a h.le u) = q := by
    rw [natural_boundary M a h,hu]
    exact ez
  rw [← eq]
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    (leg M a i)).2.2 (M.T a.val.base)).1 _).mpr
  refine ⟨v ≫ u,?_⟩
  change (suspensionFunctor ⋙ L).map (leg M a i) ≫ v ≫ u = _
  rw [← Category.assoc,hv]

include hx in
theorem realized_of_dimension (i N : ℕ)
    (dim : ∀ y, y ∈ P202.Cellular.skeleton a.val.base.X N) :
    ∃ p, Realized M F w (connectedFamily B) a i p := by
  let j := max (i+1) N
  have h : i < j := le_max_left (i+1) N
  have d (y : a.val.base.X) : y ∈ P202.Cellular.skeleton a.val.base.X j :=
    P202.Topology.CellularApproximation.skeleton_mono (Nat.cast_le.mpr (le_max_right (i+1) N)) (dim y)
  let r : ThomFunctorSpec.Over a.val.base ((layers a.val.base).stage ⟨j⟩) :=
    ⟨⟨fun y => ⟨y,d y⟩,continuous_id.subtype_mk _⟩,fun _ => rfl⟩
  refine ⟨_,realized_of_extension F M w x hx a h ((suspensionFunctor ⋙ L).map (M.map r)) ?_⟩
  rw [← CategoryTheory.Functor.map_comp]
  apply congrArg (fun f => (suspensionFunctor ⋙ L).map f)
  change M.map ((layers a.val.base).incl ⟨i⟩) ≫ M.map r = _
  rw [← M.compose]
  rfl


/-- A value reached from one level, using the original defect. -/
def reached (h : i ≤ j) : Set (Entry M a i) :=
  {p | ∃ y : Values M (connectedFamily B) j, Coherent M (connectedFamily B) y ∧
    Lifts M F w (connectedFamily B) y ∧ restrict M (connectedFamily B) h y a = p}

theorem reached_mono (h : i ≤ j) {l} (e : j ≤ l) :
    reached F M w a (h.trans e) ⊆ reached F M w a h := by
  rintro _ ⟨y,cy,ly,rfl⟩
  exact ⟨_,restrict_coherent M _ e cy,restrict_lifts M F w _ e ly,
    congrFun (restrict_twice M _ h e y) a⟩

theorem reached_sub (h : i ≤ j) {p q : Entry M a i}
    (hp : p ∈ reached F M w a h) (hq : q ∈ reached F M w a h) :
    p - q ∈ images M a i j := by
  obtain ⟨u,cu,lu,rfl⟩ := hp
  obtain ⟨v,cv,lv,rfl⟩ := hq
  apply (images_mem_of_le M h).mpr
  refine ⟨u-v,?_,?_,?_⟩
  · intro b d f
    simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cu b d f,cv b d f]
  · intro b
    rw [Pi.sub_apply,Preadditive.comp_sub,lu b,lv b,sub_self]
  · simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]

theorem reached_translate (h : i ≤ j) {p q : Entry M a i}
    (hp : p ∈ reached F M w a h) (e : q - p ∈ images M a i j) :
    q ∈ reached F M w a h := by
  obtain ⟨u,cu,lu,eu⟩ := hp
  obtain ⟨v,cv,nv,ev⟩ := (images_mem_of_le M h).mp e
  refine ⟨v+u,?_,?_,?_⟩
  · intro b d f
    simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cv b d f,cu b d f]
  · intro b
    rw [Pi.add_apply,Preadditive.comp_add,nv b,lu b,zero_add]
  · have eq : restrict M (connectedFamily B) h (v+u) a =
        restrict M (connectedFamily B) h v a + restrict M (connectedFamily B) h u a := by
      simp only [restrict,Pi.add_apply,Preadditive.comp_add]
    rw [eq,ev,eu,sub_add_cancel]

/-- Beating every finite window separately may leave either of two
obstructions. In the second alternative every center is already deep. -/
theorem alternatives (i : ℕ) (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p) :
    (∃ j, ∃ h : i ≤ j, ∀ p ∈ reached F M w a h, ∃ l, ∃ e : i < l,
        j < l ∧ test M a e.le ≫ p ≠ 0) ∨
    (∃ z : ℕ → Entry M a i,
      (∀ j, z j ∈ reached F M w a (le_max_left i j) ∧
        z j ∈ deep M a i (M.T a.val.base)) ∧
      (∀ j l, j ≤ l → z l - z j ∈ images M a i j ⊓ deep M a i (M.T a.val.base)) ∧
      ∀ q, ∃ j, q - z j ∉ images M a i j) := by
  by_cases ok : ∀ j, ∃ p ∈ reached F M w a (le_max_left i j),
      p ∈ deep M a i (M.T a.val.base)
  · right
    choose z hz dz using ok
    refine ⟨z,fun j => ⟨hz j,dz j⟩,?_,?_⟩
    · intro j l e
      have sub := reached_sub F M w a (le_max_left i j)
        (reached_mono F M w a (le_max_left i j) (max_le_max_left i e) (hz l)) (hz j)
      exact ⟨images_anti M a i (le_max_right _ _) sub,
        (deep M a i _).sub_mem (dz l) (dz j)⟩
    · intro q
      by_contra! e
      apply bad
      refine ⟨q,fun j h => reached_mono F M w a h (le_max_right i j) ?_⟩
      apply reached_translate F M w a (le_max_left i j) (hz j)
      rw [max_eq_right h]
      exact e j
  · left
    push Not at ok
    obtain ⟨j,hj⟩ := ok
    refine ⟨_,le_max_left i j,fun p hp => ?_⟩
    have hn := hj p hp
    rw [deep_iff] at hn
    push Not at hn
    obtain ⟨l,e,ne⟩ := hn
    refine ⟨l,e,?_,ne⟩
    by_contra! le
    obtain ⟨y,_,_,ey⟩ := reached_mono F M w a e.le le hp
    exact ne ((test_iff M a e p).mpr ⟨y a,ey⟩)


/-- A coefficient with individual extensions to every larger suspended
skeleton, but whose extensions cease to be admitted at a later stage. -/
def Lost (i j l : ℕ) (h : i < j) (e : i < l) (t : coeff M a i) : Prop :=
  (∀ m (hm : i < m), ∃ v : coeff M a m, pull M a hm.le v = t) ∧
  (∃ v : coeff M a j, Admitted M a v ∧ pull M a h.le v = t) ∧
  (¬ ∃ v : coeff M a l, Admitted M a v ∧ pull M a e.le v = t) ∧
  (¬ ∃ b, (suspensionFunctor ⋙ L).map (leg M a i) ≫ b = t)

theorem late_loss (i : ℕ) (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p)
    (silent : ∀ j (h : i ≤ j), ∃ p ∈ reached F M w a h,
      ∀ l (e : i < l), j < l → test M a e.le ≫ p = 0)
    (j : ℕ) (h : i < j) :
    ∃ l, ∃ e : j < l, ∃ t, Lost M a i j l h (h.trans e) t := by
  rcases alternatives F M w a i bad with ⟨n,en,hn⟩ | ⟨z,_,hz,bz⟩
  · obtain ⟨p,hp,ht⟩ := silent n en
    obtain ⟨l,e,d,ne⟩ := hn p hp
    exact (ne (ht l e d)).elim
  obtain ⟨l,hl⟩ := bz (z j)
  have e : j < l := lt_of_not_ge fun le => hl (hz l j le).1
  have nh : z l - z j ∉ images M a i l := by
    intro hq
    apply hl
    rw [← neg_sub]
    exact (images M a i l).neg_mem hq
  obtain ⟨hq,hd⟩ := hz j l e.le
  have hn : inc (layerCone M a.val.base) ⟨i⟩ ≫ (z l - z j) = 0 := by
    obtain ⟨u,_,nu,eu⟩ := (images_mem_of_le M h.le).mp hq
    rw [← eu]
    exact restrict_null M (connectedFamily B) h.le nu a
  obtain ⟨t,ht,ext⟩ := (deep_null_iff M a _ hn).mp hd
  change coeff M a i at t
  change boundary M a t = z l - z j at ht
  refine ⟨l,e,t,ext,(projected_iff M a h t).mp ?_,?_,?_⟩
  · rwa [ht]
  · rw [← projected_iff M a (h.trans e),ht]
    exact nh
  · intro extAll
    have zero : boundary M a t = 0 :=
      (((Triangles.exactness (inferInstance : Preadditive H)
        (leg M a i)).2.2 (M.T a.val.base)).1 t).mpr extAll
    exact nh (by rw [← ht,zero]; exact Submodule.zero_mem _)


namespace Truncation
open P202.Cellular P202.Topology Set
open scoped unitInterval

section
omit [Preadditive H]
variable {X : Type} [TopologicalSpace X] [CWStructure X]

theorem sk (n : ℕ) : skeleton X n = skeletonLT X (n+1) := by
  simp only [skeleton,skeletonLT,Nat.lt_succ_iff,Int.ofNat_le]

/-- Above dimension one, a locally constant function extends over
each attaching disk because its boundary is connected. -/
theorem extend_bool {n : ℕ} (hn : 2 ≤ n) (f : C(skeletonLT X n,Bool))
    (m : ℕ) (e : n ≤ m) :
    ∃ g : C(skeletonLT X m,Bool), ∀ x : skeletonLT X n,
      g ⟨x.val,skeletonLT_mono e x.property⟩ = f x := by
  induction m,e using Nat.le_induction with
  | base => exact ⟨f,fun _ => rfl⟩
  | succ m h ih =>
    obtain ⟨g,hg⟩ := ih
    have : PathConnectedSpace (Sphere m) := by
      apply isPathConnected_iff_pathConnectedSpace.mp
      apply isPathConnected_sphere _ (0 : EuclideanSpace ℝ (Fin m)) (by norm_num)
      rw [← Module.finrank_eq_rank,finrank_euclideanSpace,Fintype.card_fin]
      exact_mod_cast (show 1 < m from hn.trans h)
    let z : Sphere m := Classical.choice inferInstance
    let d (c : Cell X m) := ContinuousMap.const (Disk m) (g (attachingMap m c z))
    have hd (c : Cell X m) (p : Sphere m) :
        d c (boundaryInclusion m p) = g (attachingMap m c p) :=
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Sphere m))
        (g.continuous.comp (attachingMap m c).continuous)
    obtain ⟨u,⟨hu,_⟩,_⟩ := attachmentPushout (X := X) m g d hd
    exact ⟨u,fun x => (hu ⟨x.val,skeletonLT_mono h x.property⟩).trans (hg x)⟩

theorem under (k n : ℕ) :
    letI := skeletalCWStructure (X := X) k
    ∀ x : skeletonLT X k, x ∈ skeleton (skeletonLT X k) n ↔ x.val ∈ skeleton X n := by
  let := skeletalCWStructure (X := X) k
  intro x
  rw [sk,sk,skeletal_skeletonLT]
  change x.val ∈ skeletonLT X (min (n+1) k) ↔ _
  constructor
  · exact fun e => skeletonLT_mono (min_le_left _ _) e
  · intro e
    rcases le_total (n+1) k with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact x.property
end

omit [Preadditive H] in
theorem connected (k : ℕ) (hk : 2 ≤ k) :
    PathConnectedSpace (skeletonLT a.val.base.X k) := by
  let : PathConnectedSpace a.val.base.X := a.property
  let := skeletalCWStructure (X := a.val.base.X) k
  have ne : Nonempty (skeletonLT a.val.base.X k) := by
    obtain ⟨y⟩ := PathConnectedSpace.nonempty (X := a.val.base.X)
    obtain ⟨n,c,_⟩ := mem_iUnion₂.mp
      (show y ∈ ⋃ n, ⋃ c, openCell a.val.base.X n c by rw [CWStructure.cover]; trivial)
    obtain ⟨z,hz⟩ := Double.vertex_of_cell a.val.base.X 0 n c
    rw [sk] at hz
    exact ⟨⟨z,skeletonLT_mono (by omega : 0+1 ≤ k) hz⟩⟩
  have pc : PreconnectedSpace (skeletonLT a.val.base.X k) := by
    apply preconnectedSpace_of_forall_constant
    intro f hf u v
    obtain ⟨γ⟩ := PathConnectedSpace.joined u.val v.val
    obtain ⟨N,hN⟩ := (layers a.val.base).cofinal _ (isCompact_range γ.continuous)
    let m := max k (N.down+1)
    have land (t : I) : γ t ∈ skeletonLT a.val.base.X m := by
      obtain ⟨z,hz⟩ := hN (mem_range_self t)
      have hz' : γ t ∈ skeleton a.val.base.X N.down := hz ▸ z.property
      rw [sk] at hz'
      exact skeletonLT_mono (le_max_right _ _) hz'
    obtain ⟨g,hg⟩ := extend_bool hk ⟨f,hf⟩ m (le_max_left _ _)
    let p : C(I,skeletonLT a.val.base.X m) :=
      ⟨fun t => ⟨γ t,land t⟩,γ.continuous.subtype_mk _⟩
    have eq : g (p 0) = g (p 1) :=
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
        (g.continuous.comp p.continuous)
    rw [show p 0 = ⟨u.val,skeletonLT_mono (le_max_left _ _) u.property⟩ from
      Subtype.ext γ.source,show p 1 = ⟨v.val,skeletonLT_mono (le_max_left _ _) v.property⟩ from
      Subtype.ext γ.target,hg,hg] at eq
    exact eq
  let : ConnectedSpace (skeletonLT a.val.base.X k) := { toNonempty := ne }
  exact cw_pathConnectedSpace


def vertex (j : ℕ) (hj : 0 < j) : Vertex B :=
  let b : Base B := ⟨skeletonLT a.val.base.X (j+1),
    ⟨fun y => a.val.base.f y.val,a.val.base.f.continuous.comp continuous_subtype_val⟩⟩
  let Y : Object B := {
    base := b
    cw := skeletalCWStructure (j+1)
    cell := fun n y hy => a.val.cell n ((under (j+1) n y).mp hy) }
  ⟨Y,connected a (j+1) (by omega)⟩

def inclusion (j : ℕ) (hj : 0 < j) : Arrow (vertex a j hj).val a.val where
  mor := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
  cell := fun n y hy => (under (j+1) n y).mp hy

omit [Preadditive H] in
theorem dimension (j : ℕ) (hj : 0 < j) :
    ∀ y, y ∈ skeleton (vertex a j hj).val.base.X j := by
  intro y
  apply (under (j+1) j y).mpr
  rw [sk]
  exact y.property

def toVertex (hj : 0 < j) :
    ThomFunctorSpec.Over ((layers a.val.base).stage ⟨j⟩) (vertex a j hj).val.base :=
  ⟨⟨fun y => ⟨y.val,(sk (X := a.val.base.X) j) ▸ y.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def toLower (h : i < j) :
    ThomFunctorSpec.Over ((layers a.val.base).stage ⟨i⟩)
      ((layers (vertex a j (Nat.zero_lt_of_lt h)).val.base).stage ⟨i⟩) := by
  let v := ((layers a.val.base).step (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h.le)).thenMap
    (toVertex a (Nat.zero_lt_of_lt h))
  exact ⟨⟨fun y => ⟨v.g y,(under (j+1) i (v.g y)).mpr y.property⟩,
    v.g.continuous.subtype_mk _⟩,fun _ => rfl⟩

theorem through_vertex (h : i < j) :
    ∃ t, test M a h.le = t ≫ coneMap M (inclusion a j (Nat.zero_lt_of_lt h)) i := by
  let hj := Nat.zero_lt_of_lt h
  have sq : link M a h.le ≫ M.map (toVertex a hj) =
      M.map (toLower a h) ≫ leg M (vertex a j hj) i := by
    change M.map ((layers a.val.base).step (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h.le)) ≫
      M.map (toVertex a hj) = M.map (toLower a h) ≫
      M.map ((layers (vertex a j hj).val.base).incl ⟨i⟩)
    rw [← M.compose,← M.compose]
    rfl
  refine ⟨L.map (onCone _ _ sq),?_⟩
  unfold test insert coneMap induced
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  apply congrCone
  · rw [← M.compose]
    exact (M.identity ((layers a.val.base).stage ⟨i⟩)).symm
  · rw [← M.compose]
    rfl

theorem through_test (h : i < j) {b : Vertex B} (u : Arrow b.val a.val)
    (e : ∀ y, u.mor.g y ∈ skeleton a.val.base.X j) :
    ∃ t, coneMap M u i = t ≫ test M a h.le := by
  let v : ThomFunctorSpec.Over b.val.base ((layers a.val.base).stage ⟨j⟩) :=
    ⟨⟨fun y => ⟨u.mor.g y,e y⟩,u.mor.g.continuous.subtype_mk _⟩,u.mor.over⟩
  let f := onLayer u.mor u.cell ⟨i⟩
  have sq : leg M b i ≫ M.map v = M.map f ≫ link M a h.le := by
    change M.map ((layers b.val.base).incl ⟨i⟩) ≫ M.map v =
      M.map f ≫ M.map ((layers a.val.base).step
        (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h.le))
    rw [← M.compose,← M.compose]
    rfl
  refine ⟨L.map (onCone _ _ sq),?_⟩
  unfold coneMap induced test insert
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  apply congrCone
  · exact (Category.comp_id _).symm
  · change M.map u.mor = M.map v ≫ M.map ((layers a.val.base).incl ⟨j⟩)
    rw [← M.compose]
    rfl

/-- A single range of cells can be tested by one genuine connected
vertex. This also controls all arrows with image in that skeleton. -/
theorem bounded_iff (h : i < j) {Z : H} (q : (seq M a.val).obj i ⟶ Z) :
    test M a h.le ≫ q = 0 ↔
      ∀ (b : Vertex B) (u : Arrow b.val a.val), (∀ y, y ∈ skeleton b.val.base.X j) →
        coneMap M u i ≫ q = 0 := by
  constructor
  · intro ht b u e
    obtain ⟨t,eq⟩ := through_test M a h (b := b) u (fun y => u.cell j (e y))
    rw [eq,Category.assoc,ht,comp_zero]
  · intro hv
    obtain ⟨t,eq⟩ := through_vertex M a h
    rw [eq,Category.assoc,hv _ _ (dimension a _ _),comp_zero]

theorem deep_incoming {Z : H} (q : (seq M a.val).obj i ⟶ Z) :
    q ∈ deep M a i Z ↔
      ∀ (b : Vertex B) (u : Arrow b.val a.val) (n : ℕ),
        (∀ y, y ∈ skeleton b.val.base.X n) → coneMap M u i ≫ q = 0 := by
  rw [deep_iff]
  constructor
  · intro ht b u n e
    let j := max (i+1) n
    have h : i < j := le_max_left (i+1) n
    exact (bounded_iff M a h q).mp (ht j h) b u
      (fun y => CellularApproximation.skeleton_mono (Nat.cast_le.mpr (le_max_right _ _)) (e y))
  · intro hv j h
    exact (bounded_iff M a h q).mpr (fun b u => hv b u j)


theorem deep_restrict (h : i ≤ j) {u : Values M (connectedFamily B) j}
    (cu : Coherent M (connectedFamily B) u) :
    restrict M (connectedFamily B) h u a ∈ deep M a i (M.T a.val.base) ↔
      ∀ (b : Vertex B) (v : Arrow b.val a.val) (n : ℕ),
        (∀ y, y ∈ skeleton b.val.base.X n) →
          restrict M (connectedFamily B) h u b ≫ M.arrow v.mor = 0 := by
  rw [deep_incoming]
  exact forall_congr' fun b => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun _ => by
      exact iff_of_eq (congrArg (· = 0) (restrict_coherent M _ h cu b a v).symm)

def Matches (h : i ≤ j) (u : Values M (connectedFamily B) j) (N : ℕ) : Prop :=
  ∀ (b : Vertex B) (v : Arrow b.val a.val), (∀ y, y ∈ skeleton b.val.base.X N) →
    restrict M (connectedFamily B) h u b ≫ M.arrow v.mor =
    restrict M (connectedFamily B) h (x j) b ≫ M.arrow v.mor

include hx in
theorem matches_iff (h : i ≤ j) {u : Values M (connectedFamily B) j}
    (cu : Coherent M (connectedFamily B) u) (n : ℕ) (e : i < n) :
    Matches M x a h u n ↔ test M a e.le ≫
      (restrict M (connectedFamily B) h u a - restrict M (connectedFamily B) h (x j) a) = 0 := by
  rw [bounded_iff M a e]
  unfold Matches
  exact forall_congr' fun b => forall_congr' fun v => forall_congr' fun _ => by
    rw [Preadditive.comp_sub,sub_eq_zero]
    exact iff_of_eq (congrArg₂ (· = ·) (restrict_coherent M _ h cu b a v)
      (restrict_coherent M _ h (hx j).1 b a v))

include hx in
/-- A single global null family works on all incoming arrows from all
vertices of dimension at most N, even with arbitrarily many cells. -/
theorem bounded_match (h : i ≤ j) (N : ℕ) :
    ∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      Matches M x a h u N := by
  let l := max (j+1) N
  have il : i < l := by unfold l; omega
  have jl : j ≤ l := by unfold l; omega
  obtain ⟨c,n⟩ := blockDiff_spec F M w x hx jl
  refine ⟨_,c,n,?_⟩
  have ml : Matches M x a h (blockDiff M x jl) l := by
    apply (matches_iff F M w x hx a h c l il).mpr
    apply (test_iff M a il _).mpr
    refine ⟨-x l a,?_⟩
    have sub : restrict M (connectedFamily B) h (blockDiff M x jl) a =
        restrict M (connectedFamily B) h (x j) a -
        restrict M (connectedFamily B) h (restrict M (connectedFamily B) jl (x l)) a := by
      simp only [blockDiff,restrict,Pi.sub_apply,Preadditive.comp_sub]
    rw [sub,restrict_twice,Preadditive.comp_neg,sub_right_comm,sub_self,zero_sub]
    rfl
  intro b v dim
  exact ml b v (fun y =>
    CellularApproximation.skeleton_mono (Nat.cast_le.mpr (le_max_right _ _)) (dim y))


include hx in
theorem unbounded_match_iff (h : i ≤ j) :
    (∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ n, Matches M x a h u n) ↔
    ∃ p ∈ reached F M w a h, p ∈ deep M a i (M.T a.val.base) := by
  constructor
  · rintro ⟨u,cu,nu,hm⟩
    let y := x j - u
    have cy : Coherent M (connectedFamily B) y := by
      intro b d f
      simp only [y,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        (hx j).1 b d f,cu b d f]
    have ly : Lifts M F w (connectedFamily B) y := by
      intro b
      rw [show y = x j - u from rfl,Pi.sub_apply,Preadditive.comp_sub,nu b,sub_zero]
      exact (hx j).2 b
    refine ⟨_,⟨y,cy,ly,rfl⟩,(deep_restrict M a h cy).mpr ?_⟩
    intro b v n dim
    have eq := hm n b v dim
    simp only [restrict] at eq
    simp only [y,restrict,Pi.sub_apply,Preadditive.comp_sub,Preadditive.sub_comp,eq,sub_self]
  · rintro ⟨p,⟨y,cy,ly,rfl⟩,hp⟩
    refine ⟨x j - y,?_,?_,?_⟩
    · intro b d f
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        (hx j).1 b d f,cy b d f]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,(hx j).2 b,ly b,sub_self]
    · intro n b v dim
      have eq := (deep_restrict M a h cy).mp hp b v n dim
      simp only [restrict] at eq
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub,Preadditive.sub_comp,eq,sub_zero]

theorem lift_null_on_bounded (b : Vertex B) (n : ℕ)
    (dim : ∀ y, y ∈ skeleton b.val.base.X n)
    {y : Values M (connectedFamily B) j} (ly : Lifts M F w (connectedFamily B) y) :
    inc (layerCone M b.val.base) ⟨j⟩ ≫ y b = 0 := by
  have he := ((UnitDescent.holds_iff M F w _).mp
    (of_dimension F M w b.val.base n dim)).1
  exact (ly b).trans (by
    change defect M F w b.val.base = 0
    rw [defect,he,sub_self,zero_comp])

include hx in
theorem arbitrary_dimension_obstruction (i : ℕ)
    (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p) :
    (∃ j, ∃ h : i ≤ j, ∀ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u → Null M (connectedFamily B) u →
      ∃ n, ¬ Matches M x a h u n) ∨
    (∀ j, ∀ h : i < j, ∃ l, ∃ e : j < l, ∃ t, Lost M a i j l h (h.trans e) t) := by
  by_cases hs : ∀ j (h : i ≤ j), ∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ n, Matches M x a h u n
  · right
    apply late_loss F M w a i bad
    intro j h
    obtain ⟨p,hp,hd⟩ := (unbounded_match_iff F M w x hx a h).mp (hs j h)
    exact ⟨p,hp,fun l e _ => (deep_iff M a p).mp hd l e⟩
  · push Not at hs
    exact Or.inl hs

end Truncation

/-- Two outgoing arrows can be compared when the difference of their
suspended restrictions extends over the whole source with values in
the suspended j-skeleton of the target. -/
def ComparableAt (h : i ≤ j) (b : Vertex B) (u v : Arrow a.val b.val) : Prop :=
  ∃ r : (suspensionFunctor ⋙ L).obj (layerCone M a.val.base).pt ⟶ sl M b j,
    (suspensionFunctor ⋙ L).map (leg M a i) ≫ r =
      (suspensionFunctor ⋙ L).map (link M a h) ≫
        (suspLayerMap M u.mor u.cell ⟨j⟩ - suspLayerMap M v.mor v.cell ⟨j⟩)

theorem projected_compare (h : i < j) {q : Entry M a i} (hq : q ∈ images M a i j)
    (b : Vertex B) (u v : Arrow a.val b.val) (e : ComparableAt M a h.le b u v) :
    q ≫ M.arrow u.mor = q ≫ M.arrow v.mor := by
  obtain ⟨r,hr⟩ := e
  obtain ⟨t,ht⟩ := proj_boundary M h.le ((images_mem_of_le M h.le).mp hq) b
  apply sub_eq_zero.mp
  rw [ht u,ht v,← Preadditive.comp_sub,← Preadditive.comp_sub,← Preadditive.sub_comp]
  rw [advance_eq M a h]
  unfold collapse bd
  rw [← Category.assoc (L.map (onCone _ _ _)),← L.map_comp,onCone_bd,L.map_comp,
    Category.assoc]
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    (leg M a i)).2.2 (M.T b.val.base)).1 _).mpr
  refine ⟨r ≫ t,?_⟩
  change (suspensionFunctor ⋙ L).map (leg M a i) ≫ r ≫ t = _
  rw [← Category.assoc,hr,Category.assoc]
  rfl

/- Every failure yields a nonzero ambiguity even after testing in both
directions, at arbitrarily high stages. -/
include hx in
theorem two_sided_obstruction (i : ℕ) (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p)
    (j : ℕ) (h : i < j) :
    ∃ q : Entry M a i, q ≠ 0 ∧
      (∃ t, t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = q) ∧
      (∀ (b : Vertex B) (u : Arrow b.val a.val),
        (∀ y, y ∈ P202.Cellular.skeleton b.val.base.X j) → coneMap M u i ≫ q = 0) ∧
      (∀ (b : Vertex B) (u v : Arrow a.val b.val), ComparableAt M a h.le b u v →
        q ≫ M.arrow u.mor = q ≫ M.arrow v.mor) ∧
      ∃ l > j, q ∈ images M a i j ∧ q ∉ images M a i l := by
  let p := restrict M (connectedFamily B) h.le (x j) a
  have hp : p ∈ reached F M w a h.le := ⟨_,(hx j).1,(hx j).2,rfl⟩
  have no : ¬ ∀ l (e : i ≤ l), p ∈ reached F M w a e := fun e => bad ⟨p,e⟩
  push Not at no
  obtain ⟨l,e,ne⟩ := no
  have lt : j < l := lt_of_not_ge fun le => ne (reached_mono F M w a e le hp)
  let z := restrict M (connectedFamily B) e (x l) a
  have hz : z ∈ reached F M w a e := ⟨_,(hx l).1,(hx l).2,rfl⟩
  have nq : p - z ∉ images M a i l := fun eq => ne (reached_translate F M w a e hz eq)
  have hq := reached_sub F M w a h.le hp (reached_mono F M w a h.le lt.le hz)
  refine ⟨p-z,fun eq => nq (eq.symm ▸ Submodule.zero_mem _),
    projected_layer M w h.le ((images_mem_of_le M h.le).mp hq),
    (Truncation.bounded_iff M a h _).mp (projected_vanish M a h hq),
    projected_compare M a h hq,l,lt,hq,nq⟩

include hx in
/-- It suffices that outgoing differences admitting extensions to one
common stage jointly detect morphisms factoring through the i-skeleton. -/
theorem realized_of_comparisons (h : i < j)
    (detect : ∀ t : (seq M a.val).obj i ⟶ M.T ((layers a.val.base).stage ⟨i⟩),
      let q := t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩)
      (∀ (b : Vertex B) (u v : Arrow a.val b.val), ComparableAt M a h.le b u v →
        q ≫ M.arrow u.mor = q ≫ M.arrow v.mor) → q = 0) :
    Realized M F w (connectedFamily B) a i
      (restrict M (connectedFamily B) h.le (x j) a) := by
  apply realized_of_zero_projection F M w x hx
  intro q hq
  obtain ⟨t,rfl⟩ := projected_layer M w h.le ((images_mem_of_le M h.le).mp hq)
  exact detect t (projected_compare M a h hq)

end Windows

namespace Common
variable (a : Vertex B) {i j k : ℕ}

/-- The absolute composites of a coherent family admit coherent lifts
at every stage. Here the absolute composites may vary with the family. -/
def Available (y : Values M (connectedFamily B) j) : Prop :=
  Coherent M (connectedFamily B) y ∧
    ∀ k, ∃ z : Values M (connectedFamily B) k, Coherent M (connectedFamily B) z ∧
      ∀ b : Vertex B, inc (layerCone M (connectedFamily B b).base) ⟨k⟩ ≫ z b =
        inc (layerCone M (connectedFamily B b).base) ⟨j⟩ ≫ y b

theorem available_restrict {y : Values M (connectedFamily B) j}
    (hy : Available M y) (h : i ≤ j) :
    Available M (restrict M (connectedFamily B) h y) := by
  refine ⟨restrict_coherent M _ h hy.1,fun k => ?_⟩
  obtain ⟨z,c,e⟩ := hy.2 k
  refine ⟨z,c,fun b => ?_⟩
  rw [e,restrict,← Category.assoc,seq_inc]

theorem available_null {y : Values M (connectedFamily B) j}
    (cy : Coherent M (connectedFamily B) y) (ny : Null M (connectedFamily B) y) :
    Available M y := by
  exact ⟨cy,fun _ => ⟨0,by intro b d f; simp,fun b => by rw [ny]; simp⟩⟩

include hx in
theorem available_x (j : ℕ) : Available M (x j) :=
  ⟨(hx j).1,fun k => ⟨x k,(hx k).1,fun b => ((hx k).2 b).trans ((hx j).2 b).symm⟩⟩

def pool (h : i ≤ j) : AddSubgroup (Entry M a i) where
  carrier := {q | ∃ y : Values M (connectedFamily B) j, Available M y ∧
    restrict M (connectedFamily B) h y a = q}
  zero_mem' := ⟨0,available_null M (j := j) (y := 0) (by intro b d f; simp) (by intro b; simp),by simp [restrict]⟩
  add_mem' := by
    rintro _ _ ⟨y,cy,rfl⟩ ⟨z,cz,rfl⟩
    refine ⟨y+z,⟨?_,?_⟩,by simp only [restrict,Pi.add_apply,Preadditive.comp_add]⟩
    · intro b d f
      simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cy.1 b d f,cz.1 b d f]
    · intro k
      obtain ⟨u,cu,eu⟩ := cy.2 k
      obtain ⟨v,cv,ev⟩ := cz.2 k
      refine ⟨u+v,?_,fun b => ?_⟩
      · intro b d f
        simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cu b d f,cv b d f]
      · simp only [Pi.add_apply,Preadditive.comp_add,eu,ev]
  neg_mem' := by
    rintro _ ⟨y,cy,rfl⟩
    refine ⟨-y,⟨?_,?_⟩,by simp only [restrict,Pi.neg_apply,Preadditive.comp_neg]⟩
    · intro b d f
      simp only [Pi.neg_apply,Preadditive.neg_comp,Preadditive.comp_neg,cy.1 b d f]
    · intro k
      obtain ⟨u,cu,eu⟩ := cy.2 k
      refine ⟨-u,?_,fun b => ?_⟩
      · intro b d f
        simp only [Pi.neg_apply,Preadditive.neg_comp,Preadditive.comp_neg,cu b d f]
      · simp only [Pi.neg_apply,Preadditive.comp_neg,eu]

theorem pool_anti (h : i ≤ j) (e : j ≤ k) :
    pool M a (h.trans e) ≤ pool M a h := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,available_restrict M hy e,congrFun (restrict_twice M _ h e y) a⟩

theorem pool_drop (h : i ≤ j) (e : j ≤ k) {q : Entry M a i}
    (hq : q ∈ pool M a h) :
    ∃ d ∈ images M a i j, q - d ∈ pool M a (h.trans e) := by
  obtain ⟨y,hy,rfl⟩ := hq
  obtain ⟨z,cz,ez⟩ := hy.2 k
  have az : Available M z := by
    refine ⟨cz,fun l => ?_⟩
    obtain ⟨v,cv,ev⟩ := hy.2 l
    exact ⟨v,cv,fun b => (ev b).trans (ez b).symm⟩
  refine ⟨restrict M _ h y a - restrict M _ (h.trans e) z a,?_,?_⟩
  · apply (images_mem_of_le M h).mpr
    refine ⟨y - restrict M _ e z,?_,?_,?_⟩
    · intro b d f
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,hy.1 b d f,
        restrict_coherent M _ e cz b d f]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,restrict,← Category.assoc,seq_inc,ez,sub_self]
    · rw [← restrict_twice M _ h e z]
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]
  · rw [sub_sub_cancel]
    exact ⟨z,az,rfl⟩


def Core (i : ℕ) (q : Entry M a i) : Prop :=
  ∀ j (h : i ≤ j), q ∈ pool M a h

def Stops (i : ℕ) : Prop :=
  ∃ j, ∃ h : i ≤ j, ∀ q ∈ pool M a h, Core M a i q

theorem stops_down (h : i ≤ j) (s : Stops M a j) : Stops M a i := by
  obtain ⟨k,e,ek⟩ := s
  refine ⟨k,h.trans e,?_⟩
  rintro _ ⟨y,hy,rfl⟩ l d
  let r := max j l
  have jr : j ≤ r := le_max_left _ _
  have lr : l ≤ r := le_max_right _ _
  obtain ⟨z,hz,ez⟩ := ek _ ⟨y,hy,rfl⟩ r jr
  apply pool_anti M a d lr
  refine ⟨z,hz,?_⟩
  have eq := congrArg (fun q : Entry M a j => (seq M a.val).map (homOfLE h) ≫ q) ez
  change restrict M _ h (restrict M _ jr z) a = restrict M _ h (restrict M _ e y) a at eq
  rwa [restrict_twice,restrict_twice] at eq

theorem core_next (s : Stops M a (i+1)) (q : Entry M a i) (hq : Core M a i q) :
    ∃ r : Entry M a (i+1), Core M a (i+1) r ∧
      (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫ r = q := by
  obtain ⟨k,e,ek⟩ := s
  obtain ⟨z,hz,rfl⟩ := hq k ((Nat.le_succ i).trans e)
  exact ⟨_,ek _ ⟨z,hz,rfl⟩,congrFun (restrict_twice M _ (Nat.le_succ i) e z) a⟩

theorem core_zero (s : ∀ n, Stops M a n) (q : Entry M a i) (hq : Core M a i q) :
    q = 0 := by
  let R := fun n => {r : Entry M a n // (i ≤ n → Core M a n r) ∧
    ∀ h : n ≤ i, (seq M a.val).map (homOfLE h) ≫ q = r}
  have below (n : ℕ) (h : n ≤ i) :
      ∃ r : R n, r.val = (seq M a.val).map (homOfLE h) ≫ q := by
    refine ⟨⟨_,?_,fun _ => rfl⟩,rfl⟩
    intro e
    obtain rfl := le_antisymm h e
    simpa using hq
  obtain ⟨r,_⟩ := below 0 (Nat.zero_le _)
  have lift (n : ℕ) (v : R n) : ∃ u : R (n+1),
      (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ u.val = v.val := by
    by_cases e : i ≤ n
    · obtain ⟨z,hz,ez⟩ := core_next M a (s _) v.val (v.property.1 e)
      exact ⟨⟨z,fun _ => hz,fun h => by omega⟩,ez⟩
    · have h : n+1 ≤ i := by omega
      obtain ⟨z,ez⟩ := below _ h
      refine ⟨z,?_⟩
      rw [ez,← Category.assoc,← Functor.map_comp,Subsingleton.elim
        (homOfLE _ ≫ homOfLE _) (homOfLE (Nat.le_of_succ_le h))]
      exact v.property.2 _
  choose f hf using lift
  let z : ∀ n, R n := Nat.rec r f
  have eq := compatible_zero M a (fun n => (z n).val) (fun n => hf n (z n)) i
  simpa using ((z i).property.2 (le_refl i)).trans eq

include hx in
theorem zero_of_stops (s : ∀ n, Stops M a n) (i : ℕ) :
    Realized M F w (connectedFamily B) a i 0 := by
  obtain ⟨j,h,hj⟩ := s i
  intro k e
  let l := max j k
  have jl : j ≤ l := le_max_left _ _
  have kl : k ≤ l := le_max_right _ _
  refine ⟨_,restrict_coherent M _ kl (hx l).1,restrict_lifts M F w _ kl (hx l).2,?_⟩
  rw [restrict_twice]
  exact core_zero M a s _ (hj _ (pool_anti M a h jl ⟨_,available_x F M w x hx l,rfl⟩))

theorem subset_pool (h : i ≤ j) {q : Entry M a i} (hq : q ∈ images M a i j) :
    q ∈ pool M a h := by
  obtain ⟨y,cy,ny,rfl⟩ := (images_mem_of_le M h).mp hq
  exact ⟨y,available_null M cy ny,rfl⟩

theorem escape (bad : ¬ Stops M a i) (h : i ≤ j) :
    ∃ k, ∃ e : j ≤ k, ∃ q ∈ images M a i j, q ∉ pool M a (h.trans e) := by
  have no : ¬ ∀ q ∈ pool M a h, Core M a i q := fun hs => bad ⟨j,h,hs⟩
  unfold Core at no
  push Not at no
  obtain ⟨q,hq,k,hk,ne⟩ := no
  have e : j ≤ k := le_of_not_ge fun le => ne (pool_anti M a hk le hq)
  obtain ⟨d,hd,eq⟩ := pool_drop M a h e hq
  refine ⟨k,e,d,hd,fun hm => ne ?_⟩
  simpa only [sub_add_cancel] using (pool M a (h.trans e)).add_mem eq hm

theorem sum_available {s : ∀ n, Values M (connectedFamily B) n}
    (cs : ∀ n, Coherent M (connectedFamily B) (s n))
    (ds : ∀ n, Null M (connectedFamily B) (blockDiff M s (Nat.le_succ n))) (j : ℕ) :
    Available M (s j) := by
  refine ⟨cs j,fun k => ⟨s k,cs k,fun b => ?_⟩⟩
  have eq (n : ℕ) : inc (layerCone M (connectedFamily B b).base) ⟨n⟩ ≫ s n b =
      inc (layerCone M (connectedFamily B b).base) ⟨0⟩ ≫ s 0 b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := ds n b
      rw [blockDiff,Pi.sub_apply,Preadditive.comp_sub,restrict,← Category.assoc,seq_inc,
        sub_eq_zero] at e
      exact e.symm.trans ih
  exact (eq k).trans (eq j).symm

/-- Increments from the projected null subgroups can be summed with errors
in the larger groups of common absolute composites. -/
theorem sum_errors (z : ℕ → Entry M a i)
    (hz : ∀ j, z (j+1) - z j ∈ images M a i j) :
    ∃ q, ∀ j (h : i ≤ j), q - z j ∈ pool M a h := by
  have ex (j : ℕ) : ∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ h : i ≤ j, restrict M (connectedFamily B) h u a = z (j+1) - z j := by
    by_cases e : i ≤ j
    · obtain ⟨u,cu,nu,eu⟩ := (images_mem_of_le M e).mp (hz j)
      exact ⟨u,cu,nu,fun _ => eu⟩
    · exact ⟨0,by intro b c f; simp,by intro b; simp,fun h => (e h).elim⟩
  choose d cd nd hd using ex
  obtain ⟨s,cs,hs⟩ := coherent_sum M d cd
  have av := sum_available M cs (by intro n; rw [blockDiff,hs]; exact nd n)
  let q := (show Entry M a i from s i a) + z i
  refine ⟨q,fun j h => ⟨s j,av j,?_⟩⟩
  induction j,h using Nat.le_induction with
  | base => simp [q,restrict]
  | succ j h ih =>
    have e := hd j h
    have sub : restrict M (connectedFamily B) h (d j) a =
        restrict M (connectedFamily B) h (s j) a -
        restrict M (connectedFamily B) h (restrict M _ (Nat.le_succ j) (s (j+1))) a := by
      rw [← hs]
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]
    rw [sub,ih,restrict_twice] at e
    rw [← sub_sub_cancel (q-z j)
      (restrict M (connectedFamily B) (Nat.le.step h) (s (j+1)) a),e]
    abel

theorem avoid_step (bad : ¬ Stops M a i) (h : i ≤ j) (p r : Entry M a i) :
    ∃ k, ∃ e : j < k, ∃ q, q - p ∈ images M a i j ∧ r - q ∉ pool M a (h.trans e.le) := by
  obtain ⟨k,e,d,hd,nd⟩ := escape M a bad h
  have lt : j < k := lt_of_le_of_ne e (by
    rintro rfl
    exact nd (subset_pool M a h hd))
  by_cases hr : r - p ∈ pool M a (h.trans e)
  · refine ⟨k,lt,p+d,by simpa only [add_sub_cancel_left] using hd,fun he => nd ?_⟩
    have eq : d = r - p - (r - (p+d)) := by abel
    rw [eq]
    exact (pool M a (h.trans e)).sub_mem hr he
  · exact ⟨k,lt,p,by rw [sub_self]; exact Submodule.zero_mem _,hr⟩

theorem avoid_chain (bad : ¬ Stops M a i) (h : i ≤ j) (f : ℕ → Entry M a i) :
    ∃ m : ℕ → ℕ, ∃ z : ℕ → Entry M a i, m 0 = j ∧ z 0 = 0 ∧
      StrictMono m ∧ (∀ n, z (n+1) - z n ∈ images M a i (m n)) ∧
      ∀ n (e : i ≤ m (n+1)), f n - z (n+1) ∉ pool M a e := by
  let S := {k : ℕ // i ≤ k} × Entry M a i
  have step (n : ℕ) (s : S) : ∃ t : S, s.1.val < t.1.val ∧
      t.2 - s.2 ∈ images M a i s.1.val ∧ f n - t.2 ∉ pool M a t.1.property := by
    obtain ⟨l,e,q,hq,ne⟩ := avoid_step M a bad s.1.property s.2 (f n)
    exact ⟨(⟨l,s.1.property.trans e.le⟩,q),e,hq,ne⟩
  choose g hg using step
  let v : ℕ → S := Nat.rec (motive := fun _ => S) (⟨j,h⟩,0) g
  exact ⟨fun n => (v n).1.val,fun n => (v n).2,rfl,rfl,
    strictMono_nat_of_lt_succ (fun n => (hg n (v n)).1),
    fun n => (hg n (v n)).2.1, fun n _ => (hg n (v n)).2.2⟩

/-- Every countable list misses an available value even up to a
difference coming from arbitrarily late common composites. -/
theorem diagonal (bad : ¬ Stops M a i) (h : i ≤ j) (f : ℕ → Entry M a i) :
    ∃ q ∈ pool M a h, ∀ n, ¬ Core M a i (f n - q) := by
  obtain ⟨m,z,m0,z0,hm,hz,avoid⟩ := avoid_chain M a bad h f
  have dist (n l : ℕ) (e : n ≤ l) : z l - z n ∈ images M a i (m n) := by
    induction l,e using Nat.le_induction with
    | base => rw [sub_self]; exact Submodule.zero_mem _
    | succ l el ih =>
      simpa only [sub_add_sub_cancel] using (images M a i (m n)).add_mem
        (images_anti M a i (hm.monotone el) (hz l)) ih
  obtain ⟨q,hq⟩ := sum_errors M a z (fun l =>
    images_anti M a i (hm.id_le l) (hz l))
  have tail (n : ℕ) (e : i ≤ m n) : q - z n ∈ pool M a e := by
    simpa only [sub_add_sub_cancel] using (pool M a e).add_mem (hq _ e)
      (subset_pool M a e (dist n _ (hm.id_le n)))
  refine ⟨q,?_,fun n hn => ?_⟩
  · have he := tail 0 (by omega)
    rw [z0,sub_zero] at he
    subst j
    exact he
  · have e : i ≤ m (n+1) := h.trans (m0.ge.trans (hm.monotone (Nat.zero_le (n+1))))
    apply avoid n e
    simpa only [sub_add_sub_cancel] using (pool M a e).add_mem (hn _ e) (tail _ e)

include hx in
theorem obstruction (i : ℕ) (bad : ¬ Realized M F w (connectedFamily B) a i 0)
    (N : ℕ) :
    ∃ n ≥ N, ∀ j (h : n ≤ j) (f : ℕ → Entry M a n),
      ∃ q ∈ pool M a h, ∀ l, ¬ Core M a n (f l - q) := by
  have no : ¬ ∀ n ≥ N, Stops M a n := by
    intro s
    exact bad (zero_of_stops F M w x hx a
      (fun n => stops_down M a (le_max_left n N) (s _ (le_max_right _ _))) i)
  push Not at no
  obtain ⟨n,e,hn⟩ := no
  exact ⟨n,e,fun _ h => diagonal M a hn h⟩

include hx in
theorem zero_of_countable (i : ℕ)
    (small : ∀ N, ∃ n ≥ N, ∃ j, ∃ h : n ≤ j,
      Set.Countable (pool M a h : Set (Entry M a n))) :
    Realized M F w (connectedFamily B) a i 0 := by
  have s (k : ℕ) : Stops M a k := by
    obtain ⟨n,e,j,h,hc⟩ := small k
    apply stops_down M a e
    by_contra bad
    obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨0,(pool M a h).zero_mem⟩
    obtain ⟨q,hq,nq⟩ := diagonal M a bad h f
    obtain ⟨l,rfl⟩ := (show q ∈ Set.range f by rw [← hf]; exact hq)
    apply nq l
    rw [sub_self]
    exact fun _ e => (pool M a e).zero_mem
  exact zero_of_stops F M w x hx a s i

abbrev out (i : ℕ) : M.T a.val.base ⟶ (seq M a.val).obj i :=
  inc (layerCone M a.val.base) ⟨i⟩

include w in
theorem pool_deep (h : i ≤ j) {q : Entry M a i} (hq : q ∈ pool M a h) :
    q ≫ out M a i ∈ deep M a i ((seq M a.val).obj i) := by
  intro k e
  obtain ⟨d,hd,hqd⟩ := pool_drop M a (le_refl i) e (pool_anti M a (le_refl i) h hq)
  have zero : d ≫ out M a i = 0 :=
    boundaryRange_zero M w _ (proj_boundary M (le_refl i) ((images_mem_of_le M (le_refl i)).mp hd))
  obtain ⟨y,_,eq⟩ := hqd
  refine ⟨y a ≫ out M a i,?_⟩
  rw [← Category.assoc]
  change _ = restrict M (connectedFamily B) e y a ≫ out M a i
  rw [eq,Preadditive.sub_comp,zero,sub_zero]

include w in
theorem pool_kill (h : i ≤ j) {q : Entry M a i} (hq : q ∈ pool M a h)
    {Z : H} (g : M.T a.val.base ⟶ Z)
    (hg : ∀ n : ℕ, M.arrow ((layers a.val.base).incl ⟨n⟩) ≫ g = 0) :
    q ≫ g = 0 := by
  obtain ⟨y,hy,rfl⟩ := hq
  choose z cz ez using hy.2
  have kill (n : ℕ) {u : Values M (connectedFamily B) n}
      (cu : Coherent M (connectedFamily B) u) (nu : Null M (connectedFamily B) u) :
      u a ≫ g = 0 := by
    have ph : u a ∈ projected M (connectedFamily B) a (le_refl n) :=
      ⟨u,cu,nu,by simp [restrict]⟩
    obtain ⟨t,et⟩ := projected_layer M w (le_refl n) ph
    rw [← et,Category.assoc,hg,comp_zero]
  have zero := compatible_zero M a (fun n => z n a ≫ g) (by
    intro n
    have e := kill n (u := blockDiff M z (Nat.le_succ n)) (by
      intro b c f
      simp only [blockDiff,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        cz n b c f,restrict_coherent M _ _ (cz (n+1)) b c f]) (by
      intro b
      rw [blockDiff,Pi.sub_apply,Preadditive.comp_sub,restrict,← Category.assoc,seq_inc,
        ez,ez,sub_self])
    rw [blockDiff,Pi.sub_apply,Preadditive.sub_comp,sub_eq_zero,restrict,Category.assoc] at e
    exact e.symm)
  have e := kill j (u := z j - y) (by
    intro b c f
    simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cz j b c f,hy.1 b c f])
    (by intro b; rw [Pi.sub_apply,Preadditive.comp_sub,ez,sub_self])
  rw [Pi.sub_apply,Preadditive.sub_comp,sub_eq_zero,zero] at e
  rw [restrict,Category.assoc,← e,comp_zero]

/-- A deep endomorphism that kills every deep map on its right. -/
def annihilator (i : ℕ) : Set ((seq M a.val).obj i ⟶ (seq M a.val).obj i) :=
  {r | r ∈ deep M a i ((seq M a.val).obj i) ∧
    ∀ (Z : H) (p : (seq M a.val).obj i ⟶ Z), p ∈ deep M a i Z → r ≫ p = 0}

include w in
theorem pool_annihilator (h : i ≤ j) {q : Entry M a i} (hq : q ∈ pool M a h) :
    q ≫ out M a i ∈ annihilator M a i := by
  refine ⟨pool_deep M w a h hq,fun Z p hp => ?_⟩
  rw [Category.assoc]
  apply pool_kill M w a h hq
  intro n
  let k := max i n
  have e : i ≤ k := le_max_left _ _
  have d : n ≤ k := le_max_right _ _
  obtain ⟨t,ht⟩ := hp k e
  rw [ht,← Category.assoc (out M a i),out,seq_inc,← Category.assoc]
  have eq : M.arrow ((layers a.val.base).incl ⟨n⟩) ≫ out M a k = 0 := by
    apply (((Triangles.exactness (inferInstance : Preadditive H)
      (Windows.leg M a k)).1 _).2 _).mpr
    refine ⟨L.map (Windows.link M a d),?_⟩
    change L.map (Windows.link M a d) ≫ L.map (Windows.leg M a k) = _
    rw [← L.map_comp,Windows.comm]
    rfl
  rw [eq,zero_comp]

/-- The part of the pool which factors through the lower skeleton. -/
def lower (h : i ≤ j) : Set (Entry M a i) :=
  {q | q ∈ pool M a h ∧ ∃ t : (seq M a.val).obj i ⟶ M.T ((layers a.val.base).stage ⟨i⟩),
    t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = q}

include w in
theorem countable_pool (h : i ≤ j) (lo : (lower M a h).Countable)
    (hi : (annihilator M a i).Countable) :
    Set.Countable (pool M a h : Set (Entry M a i)) := by
  let fiber := fun r : (seq M a.val).obj i ⟶ (seq M a.val).obj i =>
    {q : Entry M a i | q ∈ pool M a h ∧ q ≫ out M a i = r}
  have small (r) : (fiber r).Countable := by
    rcases (fiber r).eq_empty_or_nonempty with e|⟨p,hp,ep⟩
    · rw [e]; exact Set.countable_empty
    refine (lo.image (fun y => y + p)).mono ?_
    rintro q ⟨hq,eq⟩
    refine ⟨q-p,⟨(pool M a h).sub_mem hq hp,?_⟩,sub_add_cancel _ _⟩
    have z : (q-p) ≫ out M a i = 0 := by rw [Preadditive.sub_comp,eq,ep,sub_self]
    exact (((Triangles.exactness (inferInstance : Preadditive H)
      (Windows.leg M a i)).1 _).2 _).mp z
  have union : (⋃ r ∈ annihilator M a i, fiber r).Countable :=
    hi.biUnion (fun r _ => small r)
  apply union.mono
  intro q hq
  simp only [Set.mem_iUnion]
  exact ⟨q ≫ out M a i,pool_annihilator M w a h hq,hq,rfl⟩

include hx in
theorem large_groups (i : ℕ) (bad : ¬ ∃ p, Realized M F w (connectedFamily B) a i p)
    (N : ℕ) :
    ∃ n ≥ N, ¬ (annihilator M a n).Countable ∨
      ∀ j (h : n ≤ j), ¬ (lower M a h).Countable := by
  by_contra! small
  apply bad
  refine ⟨0,zero_of_countable F M w x hx a i ?_⟩
  intro k
  let n := max k N
  obtain ⟨hi,j,h,lo⟩ := small n (le_max_right _ _)
  exact ⟨n,le_max_left _ _,j,h,countable_pool M w a h lo hi⟩
end Common

namespace Summation

abbrev Families := ∀ n : ℕ, Values M (connectedFamily B) n
abbrev Absolute := ∀ a : Vertex B, M.T (connectedFamily B a).base ⟶ M.T (connectedFamily B a).base

def increments : AddSubgroup (Families M) where
  carrier := {d | ∀ n, Coherent M (connectedFamily B) (d n) ∧ Null M (connectedFamily B) (d n)}
  zero_mem' := by intro n; exact ⟨by intro b c u; simp,by intro b; simp⟩
  add_mem' := by
    intro d e hd he n
    obtain ⟨cd,nd⟩ := hd n
    obtain ⟨ce,ne⟩ := he n
    constructor
    · intro b c u
      simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cd b c u,ce b c u]
    · intro b
      simp only [Pi.add_apply,Preadditive.comp_add,nd b,ne b,add_zero]
  neg_mem' := by
    intro d hd n
    obtain ⟨cd,nd⟩ := hd n
    constructor
    · intro b c u
      simp only [Pi.neg_apply,Preadditive.neg_comp,Preadditive.comp_neg,cd b c u]
    · intro b
      simp only [Pi.neg_apply,Preadditive.comp_neg,nd b,neg_zero]

def diff (s : Families M) : Families M := fun n => blockDiff M s (Nat.le_succ n)

theorem diff_inj : Function.Injective (diff M) :=
  fun _ _ e => primitive_unique M _ _ (fun n => congrFun e n)

def primitive (d : increments M) : Families M :=
  (coherent_sum M d.val (fun n => (d.property n).1)).choose

theorem primitive_coherent (d : increments M) (n : ℕ) :
    Coherent M (connectedFamily B) (primitive M d n) :=
  (coherent_sum M d.val (fun n => (d.property n).1)).choose_spec.1 n

theorem diff_primitive (d : increments M) : diff M (primitive M d) = d.val :=
  funext (coherent_sum M d.val (fun n => (d.property n).1)).choose_spec.2

theorem primitive_add (d e : increments M) :
    primitive M (d+e) = primitive M d + primitive M e := by
  apply diff_inj M
  rw [diff_primitive]
  change d.val + e.val = _
  conv_lhs => rw [← diff_primitive M d,← diff_primitive M e]
  funext n b
  simp only [diff,blockDiff,restrict,Pi.add_apply,Pi.sub_apply,Preadditive.comp_add]
  abel

def read (n : ℕ) (s : Families M) : Absolute M :=
  fun a => inc (layerCone M (connectedFamily B a).base) ⟨n⟩ ≫ s n a

/-- The common absolute composite of the unique primitive of the differences. -/
def total : increments M →+ Absolute M :=
  AddMonoidHom.mk' (fun d => read M 0 (primitive M d)) (by
    intro d e
    rw [primitive_add]
    funext b
    simp only [read,Pi.add_apply,Preadditive.comp_add])

theorem total_eq (d : increments M) (n : ℕ) :
    total M d = read M n (primitive M d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih]
    funext b
    have nd : Null M (connectedFamily B) (diff M (primitive M d) n) := by
      rw [diff_primitive]
      exact (d.property n).2
    have e := nd b
    rw [diff,blockDiff,Pi.sub_apply,Preadditive.comp_sub,restrict,← Category.assoc,
      seq_inc,sub_eq_zero] at e
    exact e

def prescribed : Absolute M := fun a => defect M F w (connectedFamily B a).base

include hx in
def given : increments M :=
  ⟨diff M x,fun n => blockDiff_spec F M w x hx (Nat.le_succ n)⟩

include hx in
theorem total_given : total M (given F M w x hx) = prescribed F M w := by
  have eq : primitive M (given F M w x hx) = x :=
    diff_inj M (diff_primitive M _)
  rw [total_eq M _ 0,eq]
  exact funext (hx 0).2

variable (a : Vertex B) (i : ℕ)

def invisible : AddSubgroup (increments M) where
  carrier := {d | ∀ n (h : i ≤ n), restrict M (connectedFamily B) h (d.val n) a = 0}
  zero_mem' := by intro n h; change restrict M _ h 0 a = 0; simp [restrict]
  add_mem' := by
    intro d e hd he n h
    change restrict M _ h (d.val n + e.val n) a = 0
    rw [← zero_add (0 : Entry M a i)]
    rw [restrict,Pi.add_apply,Preadditive.comp_add]
    exact congrArg₂ (· + ·) (hd n h) (he n h)
  neg_mem' := by
    intro d hd n h
    change restrict M _ h (-d.val n) a = 0
    exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg (hd n h)).trans neg_zero)

theorem flat_iff (d : increments M) (s : Families M) (ed : diff M s = d.val) :
    d ∈ invisible M a i ↔ ∀ n (h : i ≤ n),
      restrict M (connectedFamily B) h (s n) a = s i a := by
  have step (n) (h : i ≤ n) :
      restrict M (connectedFamily B) h (d.val n) a =
        restrict M (connectedFamily B) h (s n) a -
        restrict M (connectedFamily B) (Nat.le.step h) (s (n+1)) a := by
    rw [← ed,← restrict_twice M _ h (Nat.le_succ n) (s (n+1))]
    simp only [diff,blockDiff,restrict,Pi.sub_apply,Preadditive.comp_sub]
  constructor
  · intro hd n h
    induction n,h using Nat.le_induction with
    | base => simp [restrict]
    | succ n e ih =>
      have eq := hd n e
      rw [step,sub_eq_zero] at eq
      exact eq.symm.trans ih
  · intro hf n h
    rw [step,hf,hf,sub_self]

/-- Exact test on the prescribed defect for a single vertex. This also
identifies the common value by evaluation of the primitive at i. -/
theorem realized_total_iff (p : Entry M a i) :
    Realized M F w (connectedFamily B) a i p ↔
    ∃ d ∈ invisible M a i, total M d = prescribed F M w ∧ primitive M d i a = p := by
  constructor
  · intro hp
    have ex (n : ℕ) : ∃ y : Values M (connectedFamily B) n, Coherent M (connectedFamily B) y ∧
        Lifts M F w (connectedFamily B) y ∧
        ∀ h : i ≤ n, restrict M (connectedFamily B) h y a = p := by
      by_cases e : i ≤ n
      · obtain ⟨y,cy,ly,ey⟩ := hp n e
        exact ⟨y,cy,ly,fun _ => ey⟩
      obtain ⟨y,cy,ly,_⟩ := hp i le_rfl
      have h : n ≤ i := le_of_not_ge e
      exact ⟨_,restrict_coherent M _ h cy,restrict_lifts M F w _ h ly,fun he => (e he).elim⟩
    choose s cs ls es using ex
    let d : increments M := ⟨diff M s,fun n => blockDiff_spec F M w s
      (fun j => ⟨cs j,ls j⟩) (Nat.le_succ n)⟩
    have eq : primitive M d = s := diff_inj M (diff_primitive M d)
    have ep : s i a = p := by simpa [restrict] using es i le_rfl
    refine ⟨d,(flat_iff M a i d s rfl).mpr (fun n h => (es n h).trans ep.symm),?_,by rw [eq,ep]⟩
    rw [total_eq M _ 0,eq]
    exact funext (ls 0)
  · rintro ⟨d,hd,ed,ep⟩ n h
    refine ⟨_,primitive_coherent M d n,?_,?_⟩
    · rw [total_eq M _ n] at ed
      exact congrFun ed
    · exact ((flat_iff M a i d _ (diff_primitive M d)).mp hd n h).trans ep

def realizable : AddSubgroup (Absolute M) := (invisible M a i).map (total M)

theorem realized_iff :
    (∃ p, Realized M F w (connectedFamily B) a i p) ↔ prescribed F M w ∈ realizable M a i := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨d,hd,ed,_⟩ := (realized_total_iff F M w a i p).mp hp
    exact ⟨d,hd,ed⟩
  · rintro ⟨d,hd,ed⟩
    exact ⟨_,(realized_total_iff F M w a i _).mpr ⟨d,hd,ed,rfl⟩⟩
end Summation
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

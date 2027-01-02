import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftSkeletalLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftLocalAnalysis

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers LocalExtension
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace SkeletalLift
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

/-- A map lost at a single transition detects the corresponding target cell. -/
theorem step_injective {S : H} (n : ℕ)
    (kill : ∀ t : S ⟶ targetCell M a (n+1), t = 0)
    (q : S ⟶ (seq M a.val).obj n)
    (e : q ≫ (seq M a.val).map (homOfLE (Nat.le_succ n)) = 0) : q = 0 := by
  let c := layerCone M a.val.base
  let f := attaching M a n
  have h : (q ≫ bd c ⟨n⟩) ≫ L.map (suspensionFunctor.map f) = 0 := by
    have he : (seq M a.val).map (homOfLE (Nat.le_succ n)) ≫ bd c ⟨n+1⟩ =
        bd c ⟨n⟩ ≫ L.map (suspensionFunctor.map f) := by
      rw [seq_step]
      exact (advance_spec c ⟨n⟩).2
    rw [Category.assoc,← he,← Category.assoc,e,zero_comp]
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H) f).2.2 S).2
    (q ≫ bd c ⟨n⟩)).mp h
  have hz : q ≫ bd c ⟨n⟩ = 0 := ht.symm.trans (by rw [kill t]; exact zero_comp)
  obtain ⟨g,hg⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (c.ι.app ⟨n⟩)).2.1 S).2 q).mp hz
  change g ≫ quotient M a (n+1) = q at hg
  obtain ⟨r,hr⟩ := target_factor M a (n+1) g (by rw [hg]; exact e)
  exact hg.symm.trans (hr.symm.trans (by rw [kill r,zero_comp]))

theorem compact_zero {S : H} (hs : CompactSpec.Compact S) (n : ℕ)
    (kill : ∀ k > n, ∀ t : S ⟶ targetCell M a k, t = 0)
    (q : S ⟶ (seq M a.val).obj n) : q = 0 := by
  obtain ⟨j,h,hj⟩ := compact_dies M a n S hs q
  induction j, h using Nat.le_induction with
  | base => simpa using hj
  | succ k le ih =>
    apply ih
    apply step_injective M a k (kill _ (by omega))
    rw [Category.assoc,← Functor.map_comp]
    exact hj

variable (F : BottSystem B) (w : M.Invariance)
  (p : ∀ i, Entry M a i) (hp : ∀ i, Realized M F w (connectedFamily B) a i (p i))
  (Y : H) (b : ∀ i : Filtration.Index, stage M a i.down ⟶ Y)
  (π : Y ⟶ M.T a.val.base)
  (hπ : ∀ i, b i ≫ π = inclStage M a i.down)

def Lift : Prop :=
  ∃ z : M.T a.val.base ⟶ Y, z ≫ π = defect M F w a.val.base ∧
    ∀ i : Filtration.Index, inclStage M a i.down ≫ z = 0

include hp hπ in
theorem lift_of_factorization
    (h : ∀ i, ∀ y : sl M a i ⟶ M.T a.val.base,
      ∃ n, ∃ t : sl M a i ⟶ stage M a n, t ≫ inclStage M a n = y) :
    Lift M a F w Y π := by
  by_cases e : defect M F w a.val.base = 0
  · exact ⟨0,zero_comp.trans e.symm,fun _ => comp_zero⟩
  obtain ⟨D,Z,c,ρ,δ,⟨hc⟩,hρ,he,_,alt⟩ :=
    normalization_obstruction M a F w p hp e
  rcases alt with ⟨r,hr⟩ | ⟨i,y,_,hne,_⟩
  · let l := Cofan.IsColimit.desc hc b
    have hl : l ≫ π = ρ := by
      apply Cofan.IsColimit.hom_ext hc
      intro i
      rw [← Category.assoc]
      have eq : c i ≫ l = b i := Cofan.IsColimit.fac hc b i
      change (c i ≫ l) ≫ π = c i ≫ ρ
      rw [eq,hπ,hρ]
    refine ⟨δ ≫ r ≫ l,by rw [Category.assoc,Category.assoc,hl,hr],fun i => ?_⟩
    have hz := (he _ _).mpr ⟨c i,hρ i⟩
    rw [← Category.assoc,hz,zero_comp]
  · obtain ⟨n,t,ht⟩ := h i y
    exact (hne ((he _ y).mpr ⟨t ≫ c ⟨n⟩,by rw [Category.assoc,hρ]; exact ht⟩)).elim

/-- A compact test with zero maps into each summand has zero maps into
the coproduct. Only the finite support of this particular test is used. -/
theorem compact_into_wedge {S W : H} (hs : CompactSpec.Compact S)
    {J : Type} {D : J → H} (u : ∀ j, D j ⟶ W)
    (hu : IsColimit (Cofan.mk W u)) (kill : ∀ j, ∀ t : S ⟶ D j, t = 0)
    (f : S ⟶ W) : f = 0 := by
  classical
  let r (j : J) : W ⟶ D j := Cofan.IsColimit.desc hu
    (fun k => if e : k = j then eqToHom (congrArg D e) else 0)
  have fac (k j : J) : u k ≫ r j = if e : k = j then eqToHom (congrArg D e) else 0 :=
    Cofan.IsColimit.fac hu _ k
  obtain ⟨s,h⟩ := hs _ hu f
  have e : f ≫ 𝟙 W = f ≫ ∑ j ∈ s, r j ≫ u j := by
    apply h
    intro k hk
    change u k ≫ 𝟙 W = u k ≫ _
    rw [Category.comp_id,Preadditive.comp_sum,Finset.sum_eq_single_of_mem k hk]
    · rw [← Category.assoc,fac]
      simp
    · intro j _ hj
      rw [← Category.assoc,fac,dite_eq_right (Ne.symm hj),zero_comp]
  rw [Category.comp_id,Preadditive.comp_sum] at e
  refine e.trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [← Category.assoc,kill j (f ≫ r j),zero_comp]

open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

abbrev sphereAt (S : ConvenientSpectrum.{0}) (j : ℤ) := L.obj (convenientShift j S)

omit [Preadditive H] in
theorem orthogonal (S : ConvenientSpectrum.{0}) (hs : S.obj = sphereSpectrum)
    (k : ℕ) (j : ℤ) (lt : j < k) :
    Subsingleton (sphereAt S j ⟶ sphereAt S k) := by
  induction k generalizing j with
  | zero =>
    obtain ⟨T,hT,_,e⟩ := Triangles.spheres.{0}
    have st : S = T := by
      cases S; cases T; congr; exact hs.trans hT.symm
    subst T
    obtain ⟨v,_⟩ := e j
    have neg : Subsingleton (stablePi S.obj j) := by
      rw [hs]
      exact JointGeometry.StableExact.sphereNegative j (by simpa using lt)
    exact (v S).injective.subsingleton
  | succ k ih =>
    obtain ⟨E,_,⟨b⟩⟩ := Triangles.suspensionEquivalence.{0}
    let shift (n : ℤ) : E.functor.obj (sphereAt S n) ≅ sphereAt S (n+1) :=
      (b.app (convenientShift n S)).symm ≪≫
        L.mapIso (eqToIso (forwardShift_convenientShift S n))
    have := ih (j-1) (by omega)
    let src : E.functor.obj (sphereAt S (j-1)) ≅ sphereAt S j :=
      shift (j-1) ≪≫ eqToIso (by rw [sub_add_cancel])
    let tgt : E.functor.obj (sphereAt S k) ≅ sphereAt S (k+1 : ℕ) := shift k
    exact (E.fullyFaithfulFunctor.homEquiv.trans (src.homCongr tgt)).symm.injective.subsingleton

/-- The cellular assertion required here concerns the unsuspended cofibers
of the particular Thom maps, including the entire bottom stage. -/
def Cellular : Prop :=
  ∀ k : ℕ, ∃ (S : ConvenientSpectrum.{0}) (_ : S.obj = sphereSpectrum)
    (J : Type) (b : J → (sphereAt S k ⟶ targetCell M a k)),
    Nonempty (IsColimit (Cofan.mk _ b))

theorem suspended_cell_zero (h : Cellular M a)
    (E : H ≌ H) (β : (forwardShiftFunctor ⋙ L) ≅ (L ⋙ E.functor))
    (i n : ℕ) (le : i+1 ≤ n)
    (q : E.functor.obj (targetCell M a i) ⟶ (seq M a.val).obj n) : q = 0 := by
  obtain ⟨S,hs,J,c,⟨hc⟩⟩ := h i
  let l : E.functor.obj (sphereAt S i) ≅ sphereAt S ((i : ℤ)+1) :=
    (β.app (convenientShift i S)).symm ≪≫
      L.mapIso (eqToIso (forwardShift_convenientShift S i))
  have compact : CompactSpec.Compact (E.functor.obj (sphereAt S i)) :=
    Compactness.sphereCompact ⟨S,_,hs,⟨l⟩⟩
  have hc' := isColimitCofanMkObjOfIsColimit E.functor (fun _ : J => sphereAt S i) c hc
  apply Cofan.IsColimit.hom_ext hc'
  intro j
  have z : E.functor.map (c j) ≫ q = 0 := by
    apply compact_zero M a compact n
    intro k hk t
    obtain ⟨T,hT,I,v,⟨hv⟩⟩ := h k
    have st : S = T := by
      cases S; cases T; congr; exact hs.trans hT.symm
    subst T
    apply compact_into_wedge compact v hv _ t
    intro r f
    have := orthogonal S hs k ((i : ℤ)+1) (by omega)
    exact (cancel_epi l.inv).mp (Subsingleton.elim _ _)
  rw [comp_zero]
  exact z

theorem from_stage {V : H} (i : ℕ)
    (kill : ∀ j ≤ i, ∀ q : targetCell M a j ⟶ V, q = 0)
    (q : stage M a i ⟶ V) : q = 0 := by
  induction i with
  | zero => exact kill 0 le_rfl q
  | succ i ih =>
    let f := attaching M a i
    have e : L.map f ≫ q = 0 := ih (fun j hj => kill j (by omega)) _
    obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H) f).1 V).1 q).mp e
    exact ht.symm.trans (by rw [kill (i+1) le_rfl t]; exact comp_zero)

theorem cellular_approximation (h : Cellular M a) (i : ℕ)
    (y : sl M a i ⟶ M.T a.val.base) :
    ∃ t : sl M a i ⟶ stage M a (i+1), t ≫ inclStage M a (i+1) = y := by
  obtain ⟨E,⟨α⟩,⟨β⟩⟩ := Triangles.suspensionEquivalence.{0}
  let R := (seq M a.val).obj (i+1)
  have kill (j : ℕ) (hj : j ≤ i) (q : targetCell M a j ⟶ E.inverse.obj R) : q = 0 := by
    let e := E.fullyFaithfulFunctor.homEquiv.trans
      ((Iso.refl (E.functor.obj (targetCell M a j))).homCongr (E.counitIso.app R))
    apply e.injective
    exact (suspended_cell_zero M a h E β j (i+1) (by omega) (e q)).trans
      (suspended_cell_zero M a h E β j (i+1) (by omega) (e 0)).symm
  let s : sl M a i ≅ E.functor.obj (stage M a i) :=
    α.app (((layers a.val.base).diagram M).obj ⟨i⟩)
  let e := E.fullyFaithfulFunctor.homEquiv.trans (s.symm.homCongr (E.counitIso.app R))
  apply (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i+1⟩)).1 _).2 y).mp
  apply e.symm.injective
  exact (from_stage M a i kill _).trans (from_stage M a i kill _).symm

include hp hπ in
theorem lift_of_cells (h : Cellular M a) : Lift M a F w Y π :=
  lift_of_factorization M a F w p hp Y b π hπ
    (fun i y => ⟨i+1,cellular_approximation M a h i y⟩)

omit [Preadditive H] in
theorem point_shift (k : ℕ) :
    ∃ S : ConvenientSpectrum.{0}, S.obj = sphereSpectrum ∧
      Nonempty (L.obj (suspensionFunctor.obj^[k] (M.obj (point B)).E) ≅ sphereAt S k) := by
  obtain ⟨S,hs,⟨e⟩⟩ := ThomFunctor.sphere M
  refine ⟨S,hs,?_⟩
  induction k with
  | zero => exact ⟨e⟩
  | succ k ih =>
    obtain ⟨l⟩ := ih
    obtain ⟨E,⟨α⟩,⟨β⟩⟩ := Triangles.suspensionEquivalence.{0}
    rw [Function.iterate_succ_apply']
    exact ⟨α.app _ ≪≫ E.functor.mapIso l ≪≫ (β.app (convenientShift k S)).symm ≪≫
      L.mapIso (eqToIso (forwardShift_convenientShift S k))⟩

def PointCells : Prop :=
  ∀ k : ℕ, ∃ (J : Type) (u : J →
    (L.obj (suspensionFunctor.obj^[k] (M.obj (point B)).E) ⟶ targetCell M a k)),
    Nonempty (IsColimit (Cofan.mk _ u))

omit [Preadditive H] in
theorem point_cells (h : PointCells M a) : Cellular M a := by
  intro k
  obtain ⟨S,hs,⟨e⟩⟩ := point_shift M k
  obtain ⟨J,u,⟨hu⟩⟩ := h k
  refine ⟨S,hs,J,fun j => e.inv ≫ u j,⟨?_⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hu
    (fun j => e.hom ≫ s.inj j)) ?_ ?_
  · intro s j
    change (e.inv ≫ u j) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg (e.inv ≫ ·) (Cofan.IsColimit.fac hu
      (fun k => e.hom ≫ s.inj k) j)).trans (e.inv_hom_id_assoc _)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext hu
    intro i
    rw [Cofan.IsColimit.fac,← hm i]
    change u i ≫ m = e.hom ≫ (e.inv ≫ u i) ≫ m
    simp

include hp hπ in
theorem lift_of_point_cells (h : PointCells M a) : Lift M a F w Y π :=
  lift_of_cells M a F w p hp Y b π hπ (point_cells M a h)

open ThomTowerSpec
open scoped unitInterval

omit [Preadditive H] in
theorem disk_null (k : ℕ) (f : C(Disk k × Unit,B.Space)) :
    f.Homotopic ((point B).f.comp .snd) := by
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 B.tower B.stages
  let u := PathConnectedSpace.somePath (f (0,())) B.pt
  have h : f.Homotopic (.const _ (f (0,()))) := by
    let g : I × (Disk k × Unit) → Disk k := fun p j => unitInterval.symm p.1 * p.2.1 j
    have cg : Continuous g := continuous_pi fun j => by unfold g; fun_prop
    refine ⟨⟨⟨fun p => f (g p,()),f.continuous.comp (cg.prodMk continuous_const)⟩,?_,?_⟩⟩
    · intro x
      change f (g (0,x),()) = f x
      congr 1
      exact Prod.ext (funext fun j => by simp [g]) (Subsingleton.elim _ _)
    · intro x
      change f (g (1,x),()) = f (0,())
      congr 1
      exact Prod.ext (funext fun j => by simp [g]) rfl
  exact h.trans ⟨⟨⟨fun p => u p.1,u.continuous.comp continuous_fst⟩,
    fun _ => u.source,fun _ => u.target⟩⟩

/-- Separate relative Thom objects for the individual disks in a layer. -/
def DiskCells : Prop :=
  ∀ k : ℕ, ∃ (J : Type) (f : J → C(Disk k × Unit,B.Space))
    (u : ∀ j, M.relative (edge k (point B) (f j)) ⟶ targetCell M a k),
    Nonempty (IsColimit (Cofan.mk _ u))

def PositiveDisk (k : ℕ) : Prop :=
  Nonempty (M.relative (edge (k+1) (point B) ((point B).f.comp .snd)) ≅
    L.obj (suspensionFunctor.obj^[k+1] (M.obj (point B)).E))

omit [Preadditive H] in
theorem positive_of_formula (d : M.DiskFormula) (k : ℕ) : PositiveDisk M k :=
  d (k+1) (point B) _ (.refl _)

include w in
omit [Preadditive H] in
theorem disk_comparison (d : ∀ k, PositiveDisk M k) (k : ℕ)
    (f : C(Disk k × Unit,B.Space)) :
    Nonempty (M.relative (edge k (point B) f) ≅
      L.obj (suspensionFunctor.obj^[k] (M.obj (point B)).E)) := by
  let j : C({z : Disk k × Unit // rim z.1}, Disk k × Unit) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨e⟩ := relativeHomotopy M w j f _ (disk_null k f)
  suffices t : Nonempty (M.relative (edge k (point B) ((point B).f.comp .snd)) ≅
      L.obj (suspensionFunctor.obj^[k] (M.obj (point B)).E)) from ⟨e ≪≫ t.some⟩
  cases k with
  | zero => exact zeroDisk M (point B)
  | succ k => exact d k

include w in
omit [Preadditive H] in
theorem point_cells_of_disks (h : DiskCells M a) (d : ∀ k, PositiveDisk M k) :
    PointCells M a := by
  intro k
  obtain ⟨J,f,u,⟨hu⟩⟩ := h k
  let e := fun j => (disk_comparison M w d k (f j)).some
  refine ⟨J,fun j => (e j).inv ≫ u j,⟨?_⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hu
    (fun j => (e j).hom ≫ s.inj j)) ?_ ?_
  · intro s j
    change ((e j).inv ≫ u j) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg ((e j).inv ≫ ·) (Cofan.IsColimit.fac hu
      (fun k => (e k).hom ≫ s.inj k) j)).trans ((e j).inv_hom_id_assoc _)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext hu
    intro i
    rw [Cofan.IsColimit.fac,← hm i]
    change u i ≫ m = (e i).hom ≫ ((e i).inv ≫ u i) ≫ m
    simp

include hp hπ in
theorem geometric_obstruction (bad : ¬ Lift M a F w Y π) :
    (¬ DiskCells M a) ∨ ∃ k, ¬ PositiveDisk M k := by
  by_contra! h
  exact bad (lift_of_point_cells M a F w p hp Y b π hπ
    (point_cells_of_disks M a w h.1 h.2))

omit [Preadditive H] in
theorem assembly
    (disks : ∀ {B : BU} (M : Realization B), M.Invariance → ∀ k, PositiveDisk M k)
    (cells : ∀ {B : BU} (M : Realization B), M.Invariance → ∀ a, DiskCells M a) :
    persistent_skeletal_lift_spec := by
  intro B F M w inst G x hx a p hp Y b π hb hπ
  exact lift_of_point_cells M a F w p hp Y b π hπ
    (point_cells_of_disks M a w (cells M w a) (disks M w))


namespace Radial
omit [Preadditive H]
set_option linter.unusedSectionVars false
open Topology
variable {d : ℕ}

abbrev Wall (d : ℕ) := {x : Disk d // rim x}

instance compactWall (d : ℕ) : CompactSpace (Wall d) := by
  apply isCompact_iff_compactSpace.mp
  have h : {x : Disk d | rim x} =
      ⋃ j, {x : Disk d | x j = 0} ∪ {x : Disk d | x j = 1} := by
    ext x; simp [rim]
  change IsCompact {x : Disk d | rim x}
  rw [h]
  exact (isClosed_iUnion_of_finite fun j =>
    (isClosed_eq (continuous_apply j) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)).isCompact

def ray (t : I) (z : Wall d) : Disk d := fun j =>
  ⟨((t : ℝ) * (2 * (z.val j : ℝ) - 1) + 1) / 2, by
    have h := t.property
    have b := (z.val j).property
    constructor <;> nlinarith [h.2,mul_nonneg h.1 b.1,
      mul_nonneg h.1 (sub_nonneg.mpr b.2)]⟩

theorem ray_cont : Continuous (fun p : I × Wall d => ray p.1 p.2) := by
  unfold ray
  apply continuous_pi; intro j
  apply Continuous.subtype_mk
  have hc : Continuous (fun p : I × Wall d => ((p.2.val j : I) : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  fun_prop

theorem ray_one (z : Wall d) : ray 1 z = z.val := by
  ext j
  change ((1 : ℝ) * (2 * (z.val j : ℝ) - 1) + 1) / 2 = _
  ring

theorem width (t : I) (z : Wall d) (j : Fin d) :
    |2 * (ray t z j : ℝ) - 1| = (t : ℝ) * |2 * (z.val j : ℝ) - 1| := by
  change |2 * (((t : ℝ) * (2 * (z.val j : ℝ) - 1) + 1) / 2) - 1| = _
  rw [show 2 * (((t : ℝ) * (2 * (z.val j : ℝ) - 1) + 1) / 2) - 1 =
    (t : ℝ) * (2 * (z.val j : ℝ) - 1) by ring,abs_mul,abs_of_nonneg t.property.1]

theorem bound (x : I) : |2 * (x : ℝ) - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [x.property.1],by linarith [x.property.2]⟩

theorem peak (z : Wall d) : ∃ j, |2 * (z.val j : ℝ) - 1| = 1 := by
  obtain ⟨j,h⟩ := z.property
  exact ⟨j,by rcases h with h|h <;> rw [h] <;> norm_num⟩

theorem radius_le {s t : I} {z w : Wall d} (e : ray s z = ray t w) : s ≤ t := by
  obtain ⟨j,h⟩ := peak z
  have a := width s z j
  rw [e,width,h,mul_one] at a
  exact show (s : ℝ) ≤ t from a ▸ (mul_le_of_le_one_right t.property.1 (bound (w.val j)))

theorem equal {s t : I} {z w : Wall d} :
    ray s z = ray t w ↔ s = t ∧ (s = 0 ∨ z = w) := by
  constructor
  · intro e
    have h := le_antisymm (radius_le e) (radius_le e.symm)
    subst t
    refine ⟨rfl,or_iff_not_imp_left.mpr fun hn => ?_⟩
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have hj := congrArg (fun v : Disk d => (v j : ℝ)) e
    change ((s : ℝ) * (2 * (z.val j : ℝ) - 1) + 1) / 2 =
      ((s : ℝ) * (2 * (w.val j : ℝ) - 1) + 1) / 2 at hj
    apply mul_left_cancel₀ (show (s : ℝ) ≠ 0 from fun h => hn (Subtype.ext h))
    linarith
  · rintro ⟨rfl,rfl|rfl⟩
    · ext j; simp [ray]
    · rfl

theorem boundary_iff (t : I) (z : Wall d) : rim (ray t z) ↔ t = 1 := by
  constructor
  · intro h
    exact equal.mp (ray_one (⟨ray t z,h⟩ : Wall d)).symm |>.1
  · rintro rfl; rw [ray_one]; exact z.property

theorem onto (d : ℕ) : Function.Surjective
    (fun p : I × Wall (d+1) => ray p.1 p.2) := by
  intro x
  let f (j : Fin (d+1)) := |2 * (x j : ℝ) - 1|
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let t : I := ⟨f i,abs_nonneg _,bound _⟩
  by_cases ht : f i = 0
  · refine ⟨(0,⟨0,0,Or.inl rfl⟩),?_⟩
    ext j
    have hj : 2 * (x j : ℝ) - 1 = 0 :=
      abs_eq_zero.mp (le_antisymm ((hi j (Finset.mem_univ _)).trans_eq ht) (abs_nonneg _))
    change ((0 : ℝ) * _ + 1) / 2 = _
    linarith
  have pos : 0 < f i := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht)
  let z : Disk (d+1) := fun j =>
    ⟨((2 * (x j : ℝ) - 1) / f i + 1) / 2,by
      have h := abs_le.mp (show |2 * (x j : ℝ) - 1| ≤ f i from hi j (Finset.mem_univ _))
      have l := (le_div_iff₀ pos).2 (show (-1 : ℝ) * f i ≤ 2 * (x j : ℝ) - 1 by linarith)
      have r := (div_le_iff₀ pos).2 (show 2 * (x j : ℝ) - 1 ≤ 1 * f i by linarith)
      constructor <;> linarith⟩
  have hz : rim z := by
    refine ⟨i,?_⟩
    rcases le_total (2 * (x i : ℝ) - 1) 0 with h|h
    · left; apply Subtype.ext
      change ((2 * (x i : ℝ) - 1) / f i + 1) / 2 = 0
      rw [show (2 * (x i : ℝ) - 1) / f i = -1 from
        (div_eq_iff ht).mpr (by unfold f; rw [abs_of_nonpos h]; ring)]
      norm_num
    · right; apply Subtype.ext
      change ((2 * (x i : ℝ) - 1) / f i + 1) / 2 = 1
      rw [show (2 * (x i : ℝ) - 1) / f i = 1 from
        (div_eq_iff ht).mpr (by unfold f; rw [abs_of_nonneg h]; ring)]
      norm_num
  refine ⟨(t,⟨z,hz⟩),?_⟩
  ext j
  change (f i * (2 * (((2 * (x j : ℝ) - 1) / f i + 1) / 2) - 1) + 1) / 2 = _
  field_simp
  ring

open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def Display {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] (f : A → Z) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
  ∀ {T : Type} [TopologicalSpace T] (g : Z → T), Continuous (g ∘ f) → Continuous g

theorem display_of_quotient {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    {f : A → Z} (h : IsQuotientMap f) : Display f :=
  ⟨h.continuous,h.surjective,fun _ => h.continuous_iff.mpr⟩

theorem Display.quotient {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    {f : A → Z} (h : Display f) : IsQuotientMap f := by
  refine ⟨⟨le_antisymm ?_ (continuous_iff_coinduced_le.mp h.1)⟩,h.2.1⟩
  have e := @h.2.2 Z (TopologicalSpace.coinduced f inferInstance) id
    (show Continuous[_,TopologicalSpace.coinduced f inferInstance] f from continuous_coinduced_rng)
  simpa only [coinduced_id] using continuous_iff_coinduced_le.mp e

def raised (E : ConvenientSpectrum.{0}) : ℕ → ConvenientSpectrum.{0}
  | 0 => E
  | k+1 => suspensionFunctor.obj (raised E k)

theorem raised_eq (E : ConvenientSpectrum.{0}) (k : ℕ) :
    raised E k = suspensionFunctor.obj^[k] E := by
  induction k with
  | zero => rfl
  | succ k ih => rw [raised,ih,Function.iterate_succ_apply']

variable (E : ConvenientSpectrum.{0}) (n : ℕ)
def put : ∀ k : ℕ, Disk k → E.obj.stage n → (raised E k).obj.stage n
  | 0, _, x => x
  | k+1, z, x => suspMk _ (z 0) (put k (Fin.tail z) x)

theorem put_display (k : ℕ) :
    Display (fun p : Disk k × E.obj.stage n => put E n k p.1 p.2) := by
  induction k with
  | zero =>
    refine ⟨continuous_snd,fun x => ⟨(0,x),rfl⟩,?_⟩
    intro T _ g hg
    exact hg.comp (continuous_const (y := (0 : Disk 0)) |>.prodMk continuous_id)
  | succ k ih =>
    refine ⟨?_,?_,?_⟩
    · have ht : Continuous (fun p : Disk (k+1) × E.obj.stage n =>
          (show Disk k from Fin.tail p.1)) :=
        continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst
      exact (continuous_suspMk _).comp (((continuous_apply 0).comp continuous_fst).prodMk
        (ih.1.comp (ht.prodMk continuous_snd)))
    · intro y
      induction y using Cofiber.susInd ((raised E k).obj.stage n) with
      | h t v =>
        obtain ⟨⟨z,x⟩,rfl⟩ := ih.2.1 v
        exact ⟨(Fin.cons t z,x),by simp [put]⟩
    · intro T _ g hg
      let X := (raised E k).obj.stage n
      have hs : IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) := isQuotientMap_quot_mk
      apply hs.continuous_iff.mpr
      apply ih.quotient.continuous_lift_prod_right
      let a : I × Disk k × E.obj.stage n → Disk (k+1) := fun p => Fin.cons p.1 p.2.1
      have ha : Continuous a := by
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => simpa [a] using (continuous_fst (X := I) (Y := Disk k × E.obj.stage n))
        | succ i => simpa [a] using (show Continuous (fun p : I × Disk k × E.obj.stage n =>
            p.2.1 i) from (continuous_apply i).comp continuous_snd.fst)
      apply (hg.comp (ha.prodMk continuous_snd.snd)).congr
      intro p
      dsimp only [Function.comp_apply,a,put]
      simp [X]

theorem put_comm (k : ℕ) (z : Disk k) (x : E.obj.stage n) (t : I) :
    (raised E k).obj.structureMap n (suspMk _ t (put E n k z x)) =
      put E (n+1) k z (E.obj.structureMap n (suspMk _ t x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (suspMk _ (z 0)) (ih (Fin.tail z))

theorem rim_succ (z : Disk (d+1)) :
    rim z ↔ z 0 = 0 ∨ z 0 = 1 ∨ rim (d := d) (Fin.tail z) := by
  simp only [rim,Fin.exists_fin_succ,Fin.tail]
  exact or_assoc

theorem put_point (k : ℕ) (a : Disk k) : put E n k a (E.obj.stage n).point = ((raised E k).obj.stage n).point := by
  induction k with
  | zero => rfl
  | succ j ij => exact suspMk_eq_point (.inr (.inr (ij (Fin.tail a))))

theorem put_kernel (k : ℕ) (z w : Disk k) (x y : E.obj.stage n) :
    put E n k z x = put E n k w y ↔
      (z = w ∧ x = y) ∨ (rim z ∨ x = (E.obj.stage n).point) ∧
        (rim w ∨ y = (E.obj.stage n).point) := by
  induction k generalizing x y with
  | zero =>
    simp [put,rim,Subsingleton.elim z w]
    grind
  | succ k ih =>
    let X := (raised E k).obj.stage n
    have pt (a : Disk k) (u : E.obj.stage n) :
        put E n k a u = X.point ↔ rim a ∨ u = (E.obj.stage n).point := by
      have hz : put E n k a (E.obj.stage n).point = X.point := put_point E n k a
      rw [← hz,ih]
      tauto
    have e : z = w ↔ z 0 = w 0 ∧ (show Disk k from Fin.tail z) = Fin.tail w := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨a,b⟩
        funext j
        exact Fin.cases a (fun i => congrFun b i) j
    change Quot.mk (collapseRel (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point))
      (z 0,put E n k (Fin.tail z) x) = Quot.mk _ (w 0,put E n k (Fin.tail w) y) ↔ _
    rw [eq_collapse,Prod.mk.injEq,pt,pt,ih,e,rim_succ,rim_succ]
    grind


variable {Z : Type} [TopologicalSpace Z] {X Y : BasedSpace.{0}}

structure Slices (u : Z → BasedMap X Y) : Prop where
  display : Display (fun p : Z × X => u p.1 p.2)
  kernel : ∀ z w x y, u z x = u w y ↔ (z = w ∧ x = y) ∨ (x = X.point ∧ y = X.point)

theorem Slices.pt {u : Z → BasedMap X Y} (h : Slices u) (z : Z) (x : X) :
    u z x = Y.point ↔ x = X.point := by
  rw [← (u z).point_eq,h.kernel]
  simp

theorem susp_eq {U : BasedSpace.{0}} (t s : I) (x y : U) :
    suspMk U t x = suspMk U s y ↔
      (t = s ∧ x = y) ∨ (t = 0 ∨ t = 1 ∨ x = U.point) ∧
        (s = 0 ∨ s = 1 ∨ y = U.point) :=
  (eq_collapse (fun p : I × U => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = U.point) (t,x) (s,y)).trans
    (or_congr (by rw [Prod.mk.injEq]) Iff.rfl)

theorem Slices.suspend [LocallyCompactSpace Z] {u : Z → BasedMap X Y} (h : Slices u) :
    Slices (fun z => suspMap (u z)) := by
  have q (U : BasedSpace.{0}) : IsQuotientMap (fun p : I × U => suspMk U p.1 p.2) :=
    isQuotientMap_quot_mk
  constructor
  · refine ⟨?_,?_,?_⟩
    · apply (q X).continuous_lift_prod_right
      exact (continuous_suspMk Y).comp (continuous_snd.fst.prodMk
        (h.display.1.comp (continuous_fst.prodMk continuous_snd.snd)))
    · intro y
      induction y using Cofiber.susInd Y with
      | h t y =>
        obtain ⟨⟨z,x⟩,rfl⟩ := h.display.2.1 y
        exact ⟨(z,suspMk X t x),rfl⟩
    · intro T _ g hg
      apply (q Y).continuous_iff.mpr
      apply h.display.quotient.continuous_lift_prod_right
      exact hg.comp (continuous_snd.fst.prodMk ((continuous_suspMk X).comp
        (continuous_fst.prodMk continuous_snd.snd)))
  · intro z w a b
    induction a using Cofiber.susInd X with | h t x =>
      induction b using Cofiber.susInd X with | h s y =>
        change suspMk Y t (u z x) = suspMk Y s (u w y) ↔
          (z = w ∧ suspMk X t x = suspMk X s y) ∨
          (suspMk X t x = suspMk X 0 X.point ∧ suspMk X s y = suspMk X 0 X.point)
        simp only [susp_eq,h.kernel,h.pt]
        grind

theorem slices_transfer {X' Y' : BasedSpace.{0}} {u : Z → BasedMap X Y}
    {v : Z → BasedMap X' Y'} (hx : X = X') (hy : Y = Y')
    (e : ∀ z, HEq (u z) (v z)) (h : Slices v) : Slices u := by
  subst X' Y'
  have eq : u = v := funext fun z => eq_of_heq (e z)
  exact eq.symm ▸ h

variable [T2Space Z] [CompactSpace Z]

theorem stage_slices (P : Base B) (z₀ : Z) (m : ℕ) :
    Slices (fun z : Z => (M.map (slice P Z z)).hom.level m) := by
  have both (r : ℕ) :
      Slices (fun z : Z => (M.map (slice P Z z)).hom.level (2*r)) ∧
      Slices (fun z : Z => (M.map (slice P Z z)).hom.level (2*r+1)) := by
    choose v he ho hv using fun z => M.formula (slice P Z z) r
    have h : Slices v := by
      obtain ⟨f,hf,pt,eq,hk⟩ := parameterQuotient P M.A r Z z₀
      have ev (z : Z) (x : level P M.A r) : v z x = f (z,x) := by
        rcases levelCases x with rfl|⟨a,b,c,rfl⟩
        · exact (v z).point_eq.trans (pt z).symm
        obtain ⟨_,e⟩ := hv z a b c
        exact e.trans (eq z a b c).symm
      refine ⟨?_,fun z w x y => by rw [ev,ev,hk]⟩
      rw [show (fun p : Z × level P M.A r => v p.1 p.2) = f from funext fun p => ev _ _]
      exact display_of_quotient hf
    exact ⟨slices_transfer ((M.obj P).stages r).1 ((M.obj (parameter P Z)).stages r).1 he h,
      slices_transfer ((M.obj P).stages r).2.1 ((M.obj (parameter P Z)).stages r).2.1 ho h.suspend⟩
  rcases (show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega) with e|e
  · rw [e]; exact (both _).1
  · rw [e]; exact (both _).2

open private coneBottom coneLabel coneApex cone_quot_eq from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

def cyl (u : Z → BasedMap X Y) (f : BasedMap Y X) (p : I × Z × X) :=
  coneCylinder f (p.1,u p.2.1 p.2.2)

theorem cyl_display {u : Z → BasedMap X Y} (h : Slices u) (f : BasedMap Y X)
    (hf : ∀ z x, f (u z x) = x) (z₀ : Z) : Display (cyl u f) := by
  refine ⟨(coneCylinder f).continuous.comp (continuous_fst.prodMk
    (h.display.1.comp continuous_snd)),?_,?_⟩
  · intro y
    induction y using Cofiber.coneInd f with
    | l x => exact ⟨(0,z₀,x),by simp [cyl,hf]⟩
    | r t y =>
      obtain ⟨⟨z,x⟩,rfl⟩ := h.display.2.1 y
      exact ⟨(t,z,x),rfl⟩
  · intro T _ g hg
    apply (isQuotientMap_quot_mk (r := coneRel f)).continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · have c : Continuous (fun x : X => g (cyl u f (0,z₀,x))) :=
        hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      simp only [cyl,coneCylinder_zero,hf] at c
      exact c
    · apply h.display.quotient.continuous_lift_prod_right
      exact hg

theorem cyl_kernel {u : Wall d → BasedMap X Y} (h : Slices u) (f : BasedMap Y X)
    (hf : ∀ z x, f (u z x) = x) (s t : I) (z w : Wall d) (x y : X) :
    cyl u f (s,z,x) = cyl u f (t,w,y) ↔
      (ray s z = ray t w ∧ x = y) ∨
      (rim (ray s z) ∨ x = X.point) ∧ (rim (ray t w) ∨ y = X.point) := by
  refine (cone_quot_eq f (.inr (s,u z x)) (.inr (t,u w y))).trans ?_
  change ((Sum.inr (s,u z x) : X ⊕ (I × Y)) = .inr (t,u w y) ∨
    (s = 0 ∧ t = 0 ∧ f (u z x) = f (u w y)) ∨
    (s = 1 ∨ u z x = Y.point ∨ (s = 0 ∧ f (u z x) = X.point)) ∧
    (t = 1 ∨ u w y = Y.point ∨ (t = 0 ∧ f (u w y) = X.point))) ↔ _
  simp only [Sum.inr.injEq,Prod.mk.injEq,h.kernel,h.pt,hf,equal,boundary_iff]
  grind

def output (k : ℕ) (p : I × Wall k × E.obj.stage n) :=
  put E n k (ray p.1 p.2.1) p.2.2

theorem output_display (k : ℕ) : Display (output E n (k+1)) := by
  let r := fun p : I × Wall (k+1) => ray p.1 p.2
  let X := E.obj.stage n
  have hp : IsProperMap (Prod.map r (id : X → X)) :=
    ray_cont.isProperMap.prodMap isProperMap_id
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (by
    intro p
    obtain ⟨a,ha⟩ := onto k p.1
    exact ⟨(a,p.2),Prod.ext ha rfl⟩)
  exact display_of_quotient (((put_display E n (k+1)).quotient.comp hq).comp
    (Homeomorph.prodAssoc I (Wall (k+1)) X).symm.isQuotientMap)

theorem compare {A U V : Type} [TopologicalSpace A] [TopologicalSpace U] [TopologicalSpace V]
    {f : A → U} {g : A → V} (hf : Display f) (hg : Display g)
    (e : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ v : U ≃ₜ V, ∀ x, v (f x) = g x := by
  choose r hr using hf.2.1
  choose l hl using hg.2.1
  have a (x) : g (r (f x)) = g x := (e _ _).mp (hr _)
  have b (x) : f (l (g x)) = f x := (e _ _).mpr (hl _)
  let v : U ≃ₜ V := {
    toFun := g ∘ r
    invFun := f ∘ l
    left_inv x := (b (r x)).trans (hr x)
    right_inv y := (a (l y)).trans (hl y)
    continuous_toFun := hf.2.2 _ (hg.1.congr fun x => (a x).symm)
    continuous_invFun := hg.2.2 _ (hf.1.congr fun x => (b x).symm) }
  exact ⟨v,a⟩


def projection (P : Base B) (k : ℕ) : ThomFunctorSpec.Over (parameter P (Wall (k+1))) P :=
  ⟨.snd,fun _ => rfl⟩

theorem retract_slice (P : Base B) (k : ℕ) (z : Wall (k+1)) (x : (M.obj P).E.obj.stage n) :
    (M.map (projection P k)).hom.level n ((M.map (slice P _ z)).hom.level n x) = x := by
  have eq : M.map (slice P _ z) ≫ M.map (projection P k) = 𝟙 _ := by
    rw [← M.compose,show (slice P _ z).thenMap (projection P k) = ThomFunctorSpec.Over.id P from
      overExt (fun _ => rfl),M.identity]
  exact congrArg (fun v : (M.obj P).E ⟶ (M.obj P).E => v.hom.level n x) eq

theorem radial_level (P : Base B) (k : ℕ) :
    let E := (M.obj P).E
    let f := (M.map (projection P k)).hom.level n
    let u := fun z : Wall (k+1) => (M.map (slice P _ z)).hom.level n
    ∃ v : BasedMap (mappingCone f) ((raised E (k+1)).obj.stage n),
      viaHomeo v ∧ ∀ p, v (cyl u f p) = output E n (k+1) p := by
  intro E f u
  let z₀ : Wall (k+1) := ⟨0,0,Or.inl rfl⟩
  have h : Slices u := stage_slices M P z₀ n
  have hf : ∀ z x, f (u z x) = x := retract_slice M n P k
  obtain ⟨v,hv⟩ := compare (cyl_display h f hf z₀) (output_display E n k)
    (fun ⟨s,z,x⟩ ⟨t,w,y⟩ => (cyl_kernel h f hf s t z w x y).trans
      (put_kernel E n _ _ _ _ _).symm)
  have pt : v (mappingCone f).point = ((raised E (k+1)).obj.stage n).point := by
    have e := hv (1,z₀,(E.obj.stage n).point)
    rw [cyl,coneCylinder_one,output,put_point] at e
    exact e
  exact ⟨⟨⟨v,v.continuous⟩,pt⟩,⟨v,fun _ => rfl⟩,hv⟩

theorem radial_iso (P : Base B) (k : ℕ) :
    Nonempty (M.relative (projection P k) ≅
      L.obj (suspensionFunctor.obj^[k+1] (M.obj P).E)) := by
  let E := (M.obj P).E
  let f := M.map (projection P k)
  let u (z : Wall (k+1)) := M.map (slice P _ z)
  choose v hv ev using fun n => radial_level M n P k
  let D := raised E (k+1)
  have comm (n : ℕ) (t : I) (x : (Triangles.raw f).obj.stage n) :
      v (n+1) ((Triangles.raw f).obj.structureMap n (suspMk _ t x)) =
        D.obj.structureMap n (suspMk _ t (v n x)) := by
    let z₀ : Wall (k+1) := ⟨0,0,Or.inl rfl⟩
    obtain ⟨⟨s,z,y⟩,rfl⟩ := (cyl_display (stage_slices M P z₀ n)
      (f.hom.level n) (retract_slice M n P k) z₀).2.1 x
    rw [ev]
    change v (n+1) (coneCylinder (f.hom.level (n+1))
      (s, (M.obj (parameter P (Wall (k+1)))).E.obj.structureMap n
        (suspMk _ t ((u z).hom.level n y)))) = _
    rw [← (u z).hom.commute]
    exact (ev (n+1) (s,z,E.obj.structureMap n (suspMk _ t y))).trans
      (put_comm E n (k+1) (ray s z) y t).symm
  let g : Triangles.raw f ⟶ D := ⟨⟨v,comm⟩⟩
  have : IsIso g := isoOfLevels g hv
  rw [← raised_eq]
  exact ⟨L.mapIso ((Triangles.reflCone f).symm ≪≫ asIso g)⟩

open P202.Topology P202Specs.Topology JointTopology.Homotopy

include w in
omit [Preadditive H] in
theorem constant_disk (P : Base B) (k : ℕ) :
    Nonempty (M.relative (edge (k+1) P (P.f.comp .snd)) ≅
      L.obj (suspensionFunctor.obj^[k+1] (M.obj P).E)) := by
  let f := P.f.comp (ContinuousMap.snd : C(Disk (k+1) × P.X,P.X))
  let A := boundary (k+1) P f
  let D := diskBase (k+1) P f
  let e : A.X ≃ₜ (Wall (k+1) × P.X) := {
    toFun := fun z => (⟨z.val.1,z.property⟩,z.val.2)
    invFun := fun z => ⟨(z.1.val,z.2),z.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
  let a : ThomFunctorSpec.Over A (parameter P (Wall (k+1))) := ⟨⟨e,e.continuous⟩,fun _ => rfl⟩
  let b : ThomFunctorSpec.Over D P := ⟨.snd,fun _ => rfl⟩
  have hb : HPi.Spec.weakEquivalence b.g := by
    let s : C(P.X,D.X) := ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
    apply weakHomotopyEquivalence_of_deformation _ s (fun _ => rfl)
    let g : I × (Disk (k+1) × P.X) → Disk (k+1) :=
      fun p j => unitInterval.symm p.1 * p.2.1 j
    have hg : Continuous g := continuous_pi fun j => by unfold g; fun_prop
    refine ⟨⟨fun p => (g p,p.2.2),hg.prodMk continuous_snd.snd⟩,?_,?_⟩
    · intro z; exact Prod.ext (funext fun j => by simp [g]) rfl
    · intro z; exact Prod.ext (funext fun j => by simp [g]; rfl) rfl
  obtain ⟨i⟩ := relativeSquare M w (edge (k+1) P f) (projection P k) a b
    (homeomorph_weakHomotopyEquivalence e) hb (fun _ => rfl)
  exact ⟨i ≪≫ (radial_iso M P k).some⟩

include w in
theorem positive_disk (k : ℕ) : PositiveDisk M k := constant_disk M w (point B) k

end Radial

omit [Preadditive H] in
theorem assembly_of_disk_cells
    (cells : ∀ {B : BU} (M : Realization B), M.Invariance → ∀ a, DiskCells M a) :
    persistent_skeletal_lift_spec :=
  assembly (fun M w => Radial.positive_disk M w) cells

include hp hπ in
theorem failure_of_decomposition (bad : ¬ Lift M a F w Y π) : ¬ DiskCells M a :=
  (geometric_obstruction M a F w p hp Y b π hπ bad).resolve_right
    (fun ⟨k,h⟩ => h (Radial.positive_disk M w k))


namespace Wedges
omit [Preadditive H]
open JointGeometry.StableWedges JointGeometry.StableWedges.Specs
open private rawWedgePiComparison rawWedgePiComparison_surjective wedgeReflectionIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
open private isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {J : Type} (D : J → ConvenientSpectrum.{0})
open scoped Classical

/-- Weak Hausdorffness and compact generation suffice for the finite support
argument on the raw wedge. -/
theorem stable_groups (j : ℤ) : Function.Bijective (wedgePiComparison D j) := by
  refine ⟨wedgePiComparison_injective D j,?_⟩
  let R := fun i => (D i).obj
  let r := (wedgeReflectionIso D).hom.hom
  have h (i n) : T1Space ((R i).stage n) := by
    let := ((D i).property n).1
    exact ⟨fun x => isClosed_point ((D i).property n).2 x⟩
  have hr : IsIso r := ((convenientStages.ι).mapIso (wedgeReflectionIso D)).isIso_hom
  have hs := (ConcreteCategory.isIso_iff_bijective (stablePiMap r j)).mp
    ((stablePiFunctor j).map_isIso r)
  have eq : wedgePiComparison D j = (stablePiMap r j).hom.comp (rawWedgePiComparison R j) := by
    apply DirectSum.addHom_ext
    intro i x
    simp only [wedgePiComparison,AddMonoidHom.comp_apply,rawWedgePiComparison,
      DirectSum.toAddMonoid_of]
    erw [DirectSum.toAddMonoid_of]
    exact ConcreteCategory.congr_hom ((stablePiFunctor j).map_comp (wedgeSummand R i) r) x
  rw [eq]
  exact hs.2.comp (rawWedgePiComparison_surjective R h j)

/-- Compare the derived coproduct built by CW replacements with the strict wedge. -/
theorem localized :
    Nonempty (IsColimit (Cofan.mk _ (fun i => L.map (convenientWedgeSummand D i)))) := by
  obtain ⟨C,q,hq,hc,b,hb,⟨hw⟩⟩ := Compactness.derivedWedge D
  let v := fun i => q i ≫ convenientWedgeSummand D i
  let f := Cofan.IsColimit.desc (strictWedgeCoproduct C) v
  have ef (i) : convenientWedgeSummand C i ≫ f = v i :=
    Cofan.IsColimit.fac (strictWedgeCoproduct C) v i
  have hf : convenientStableEquivalence f := by
    intro j
    let d := fun i => (stablePiMap (q i).hom j).hom
    have bij (i) : Function.Bijective (d i) :=
      (ConcreteCategory.isIso_iff_bijective _).mp ((hq i).2 j)
    have bd : Function.Bijective (DirectSum.map d) :=
      ⟨(DirectSum.map_injective _).mpr fun i => (bij i).1,
        (DirectSum.map_surjective _).mpr fun i => (bij i).2⟩
    have e : (stablePiMap f.hom j).hom.comp (wedgePiComparison C j) =
        (wedgePiComparison D j).comp (DirectSum.map d) := by
      apply DirectSum.addHom_ext
      intro i x
      have eq : stablePiMap (convenientWedgeSummand C i).hom j ≫ stablePiMap f.hom j =
          stablePiMap (q i).hom j ≫ stablePiMap (convenientWedgeSummand D i).hom j := by
        change (Sequential.stableGroupFunctor j).map (convenientWedgeSummand C i) ≫ (Sequential.stableGroupFunctor j).map f =
          (Sequential.stableGroupFunctor j).map (q i) ≫
            (Sequential.stableGroupFunctor j).map (convenientWedgeSummand D i)
        rw [← Functor.map_comp,ef,← Functor.map_comp]
      simp only [wedgePiComparison,AddMonoidHom.comp_apply,DirectSum.map_of,
        DirectSum.toAddMonoid_of]
      erw [DirectSum.toAddMonoid_of]
      exact ConcreteCategory.congr_hom eq x
    have total : Function.Bijective ((stablePiMap f.hom j).hom.comp (wedgePiComparison C j)) := by
      rw [e]
      exact (stable_groups D j).comp bd
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y ex
      obtain ⟨a,rfl⟩ := (hc j).2 x
      obtain ⟨b,rfl⟩ := (hc j).2 y
      exact congrArg _ (total.1 ex)
    · intro y
      obtain ⟨x,hx⟩ := total.2 y
      exact ⟨_,hx⟩
  have : IsIso (L.map f) := convenientStableEquivalence.Q_inverts _ hf
  refine ⟨IsColimit.ofIsoColimit hw (Cofan.ext (asIso (L.map f)) ?_)⟩
  intro i
  have : IsIso (L.map (q i)) := convenientStableEquivalence.Q_inverts _ (hq i).2
  apply (cancel_epi (L.map (q i))).mp
  change L.map (q i) ≫ b i ≫ L.map f = L.map (q i) ≫ L.map (convenientWedgeSummand D i)
  rw [← Category.assoc,hb,← Functor.map_comp,ef,Functor.map_comp]

theorem localize {W : ConvenientSpectrum.{0}} (b : ∀ i, D i ⟶ W)
    (hb : IsColimit (Cofan.mk _ b)) :
    Nonempty (IsColimit (Cofan.mk _ (fun i => L.map (b i)))) := by
  let e := (strictWedgeCoproduct D).coconePointUniqueUpToIso hb
  obtain ⟨h⟩ := localized D
  refine ⟨IsColimit.ofIsoColimit h (Cofan.ext (L.mapIso e) ?_)⟩
  intro i
  change L.map (convenientWedgeSummand D i) ≫ L.map e.hom = L.map (b i)
  rw [← Functor.map_comp]
  exact congrArg L.map ((strictWedgeCoproduct D).comp_coconePointUniqueUpToIso_hom hb ⟨i⟩)


variable {U : J → BasedSpace.{0}} {V : BasedSpace.{0}}

structure Bouquet (b : ∀ j, BasedMap (U j) V) : Prop where
  cover : ∀ y : V, y = V.point ∨ ∃ j x, b j x = y
  desc : ∀ (W : BasedSpace.{0}) (f : ∀ j, BasedMap (U j) W),
    ∃ g : BasedMap V W, ∀ j x, g (b j x) = f j x

theorem Bouquet.suspend {b : ∀ j, BasedMap (U j) V} (h : Bouquet b) :
    Bouquet (fun j => suspMap (b j)) := by
  constructor
  · intro y
    induction y using Cofiber.susInd V with
    | h t v =>
      rcases h.cover v with rfl|⟨j,x,rfl⟩
      · exact Or.inl (Cofiber.susPt _ _)
      · exact Or.inr ⟨j,suspMk _ t x,rfl⟩
  intro W f
  obtain ⟨g,hg⟩ := h.desc (Cofiber.loops W) (fun j => Cofiber.adj (f j))
  refine ⟨Cofiber.unadj g,fun j x => ?_⟩
  induction x using Cofiber.susInd (U j) with
  | h t x => exact congrArg (fun v : Path W.point W.point => v t) (hg j x)

theorem transfer {U' : J → BasedSpace.{0}} {V' : BasedSpace.{0}}
    {b : ∀ j, BasedMap (U j) V} {c : ∀ j, BasedMap (U' j) V'}
    (hu : ∀ j, U j = U' j) (hv : V = V') (e : ∀ j, HEq (b j) (c j))
    (h : Bouquet c) : Bouquet b := by
  have ht := funext hu
  subst U' V'
  have eq : b = c := funext fun j => eq_of_heq (e j)
  exact eq.symm ▸ h

theorem level_wedge {W : ConvenientSpectrum.{0}} (b : ∀ j, D j ⟶ W)
    (h : ∀ n, Bouquet (fun j => (b j).hom.level n)) :
    Nonempty (IsColimit (Cofan.mk _ (fun j => L.map (b j)))) := by
  apply localize D b
  refine Cofan.IsColimit.mk _ (fun s => ?_) ?_ ?_
  · choose g hg using fun n => (h n).desc (s.pt.obj.stage n) (fun j => (s.inj j).hom.level n)
    refine ⟨⟨g,?_⟩⟩
    intro n t x
    change g (n+1) (W.obj.structureMap n (suspMk _ t x)) = _
    rcases (h n).cover x with rfl|⟨j,y,rfl⟩
    · erw [Cofiber.susPt,BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq,
        Cofiber.susPt,BasedMap.point_eq]
    erw [← (b j).hom.commute,hg,hg,(s.inj j).hom.commute]
  · intro s j
    apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    exact ((h n).desc (s.pt.obj.stage n) (fun i => (s.inj i).hom.level n)).choose_spec j x
  · intro s m hm
    apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    rcases (h n).cover x with rfl|⟨j,y,rfl⟩
    · exact (m.hom.level n).point_eq.trans (BasedMap.point_eq _).symm
    exact (congrArg (fun v : D j ⟶ s.pt => v.hom.level n y) (hm j)).trans
      (((h n).desc (s.pt.obj.stage n) (fun i => (s.inj i).hom.level n)).choose_spec j y).symm


open ThomLevels

section
variable (B : BU) (J : Type) [TopologicalSpace J] [DiscreteTopology J]

def discreteBase : Base B := ⟨J,.const J B.pt⟩
def atIndex (j : J) : ThomFunctorSpec.Over (point B) (discreteBase B J) :=
  ⟨.const _ j,fun _ => rfl⟩
def forgetIndex : ThomFunctorSpec.Over (discreteBase B J) (point B) :=
  ⟨.const _ (),fun _ => rfl⟩

theorem indexed_level (A : Utower) (r : ℕ)
    (b : J → BasedMap (level (point B) A r) (level (discreteBase B J) A r))
    (hb : ∀ j, Acts (atIndex B J j) (b j)) :
    Bouquet b := by
  let P := discreteBase B J
  obtain ⟨v,hv⟩ := push (forgetIndex B J) A r
  have act (j : J) (y : A.level r) (h : Supports (point B) A r () y) :
      b j (mk (point B) A r () y h) = mk P A r j y h := (hb j () y h).choose_spec
  have back (j : J) (y : A.level r) (h : Supports P A r j y) :
      v (mk P A r j y h) = mk (point B) A r () y h := (hv j y h).choose_spec
  constructor
  · intro y
    rcases levelCases y with e|⟨j,z,h,rfl⟩
    · exact Or.inl e
    exact Or.inr ⟨j,_,act j z h⟩
  intro W f
  let F (a : Raw P A r) : W :=
    Sum.elim (fun z : Supported P A r => f z.val.1 (v (q P A r (inK (.inl z)))))
      (fun _ => W.point) a
  have Fpt (z : Raw P A r) (hz : infinity P A r z) : F z = W.point := by
    cases z with
    | inr => rfl
    | inl z =>
      change f z.val.1 (v (q P A r (inK (.inl z)))) = W.point
      rw [show q P A r (inK (.inl z)) = (level P A r).point from q_pt hz,
        v.point_eq,BasedMap.point_eq]
  let g : level P A r → W :=
    Quot.lift F (fun a b h => (Fpt a h.1).trans (Fpt b h.2).symm)
  have cg : Continuous g := by
    apply (show Topology.IsQuotientMap (q P A r) from isQuotientMap_quot_mk).continuous_iff.mpr
    by_cases hj : Nonempty J
    · let j₀ := hj.some
      let index : Raw P A r → J := Sum.elim (fun z => z.val.1) (fun _ => j₀)
      have ci : Continuous index :=
        continuous_sum_dom.mpr ⟨continuous_subtype_val.fst,continuous_const⟩
      let ev : J × level (point B) A r → W := fun p => f p.1 p.2
      have ce : Continuous ev := by
        rw [continuous_prod_of_discrete_left]
        exact fun j => (f j).hom.continuous
      have cq : Continuous (q P A r) := continuous_quot_mk
      apply (ce.comp ((ci.comp forget).prodMk (v.hom.continuous.comp cq))).congr
      intro z
      change Raw P A r at z
      cases z with
      | inl => rfl
      | inr z =>
        change f j₀ (v (level P A r).point) = W.point
        rw [v.point_eq,BasedMap.point_eq]
    · apply (continuous_const (y := W.point)).congr
      intro z
      change Raw P A r at z
      cases z with
      | inl z => exact (hj ⟨z.val.1⟩).elim
      | inr => rfl
  refine ⟨⟨⟨g,cg⟩,rfl⟩,fun j x => ?_⟩
  change g (b j x) = _
  rcases levelCases x with rfl|⟨⟨⟩,y,h,rfl⟩
  · rw [BasedMap.point_eq,BasedMap.point_eq]; rfl
  rw [act]
  exact congrArg (f j) (back j y h)

end
variable (J : Type) [TopologicalSpace J] [DiscreteTopology J]
theorem discrete_sum :
    Nonempty (IsColimit (Cofan.mk (M.T (discreteBase B J)) (fun j : J =>
      (show M.T (point B) ⟶ M.T (discreteBase B J) from M.arrow (atIndex B J j))))) := by
  apply level_wedge (fun _ : J => (M.obj (point B)).E)
    (fun j => M.map (atIndex B J j))
  intro n
  let r := n / 2
  choose v he ho hv using fun j => M.formula (atIndex B J j) r
  have h := indexed_level B J M.A r v hv
  rcases (show n = 2*r ∨ n = 2*r+1 by unfold r; omega) with e|e
  · rw [e]
    exact transfer (fun _ => ((M.obj (point B)).stages r).1)
      ((M.obj (discreteBase B J)).stages r).1 he h
  · rw [e]
    exact transfer (fun _ => ((M.obj (point B)).stages r).2.1)
      ((M.obj (discreteBase B J)).stages r).2.1 ho h.suspend


def Copies (X Y : H) : Prop :=
  ∃ (J : Type) (b : J → (X ⟶ Y)), Nonempty (IsColimit (Cofan.mk _ b))

theorem Copies.move {X Y U V : H} (h : Copies X Y) (e : X ≅ U) (d : Y ≅ V) :
    Copies U V := by
  obtain ⟨K,u,⟨hu⟩⟩ := h
  let b := fun j => e.inv ≫ u j ≫ d.hom
  refine ⟨K,b,⟨?_⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => d.inv ≫ Cofan.IsColimit.desc hu
    (fun j => e.hom ≫ s.inj j)) ?_ ?_
  · intro s j
    change (e.inv ≫ u j ≫ d.hom) ≫ _ = _
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [show u j ≫ Cofan.IsColimit.desc hu (fun l => e.hom ≫ s.inj l) = _ from
      Cofan.IsColimit.fac hu _ j,Iso.inv_hom_id_assoc]
  · intro s m hm
    apply (cancel_epi d.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply Cofan.IsColimit.hom_ext hu
    intro i
    rw [Cofan.IsColimit.fac,← hm i]
    change u i ≫ d.hom ≫ m = e.hom ≫ (e.inv ≫ u i ≫ d.hom) ≫ m
    simp

theorem Copies.suspend {X Y : ConvenientSpectrum.{0}} (h : Copies (L.obj X) (L.obj Y))
    (k : ℕ) : Copies (L.obj (suspensionFunctor.obj^[k] X)) (L.obj (suspensionFunctor.obj^[k] Y)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨E,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
    obtain ⟨K,u,⟨hu⟩⟩ := ih
    have hs := isColimitCofanMkObjOfIsColimit E.functor _ u hu
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Copies.move ⟨K,_,⟨hs⟩⟩ (α.app _).symm (α.app _).symm

include w in
theorem disk_family (k : ℕ) (f : C(Disk (k+1) × J,B.Space)) :
    Copies (L.obj (suspensionFunctor.obj^[k+1] (M.obj (point B)).E))
      (M.relative (edge (k+1) (discreteBase B J) f)) := by
  let Q := discreteBase B J
  let g := Q.f.comp (ContinuousMap.snd : C(Disk (k+1) × J,J))
  let H' := fun j : J => (disk_null (B := B) (k+1)
    (f.comp ⟨fun z => (z.1,j),continuous_fst.prodMk continuous_const⟩)).some
  have eq : f.Homotopic g := by
    let u (z : I × Disk (k+1) × J) := H' z.2.2 (z.1,z.2.1,())
    have cu : Continuous u := by
      let v (z : (I × Disk (k+1)) × J) := H' z.2 (z.1.1,z.1.2,())
      have cv : Continuous v := continuous_prod_of_discrete_right.mpr (fun j =>
        (H' j).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      exact cv.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    exact ⟨⟨⟨u,cu⟩,fun z => (H' z.2).map_zero_left (z.1,()),
      fun z => (H' z.2).map_one_left (z.1,())⟩⟩
  let j : C({z : Disk (k+1) × J // rim z.1},Disk (k+1) × J) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨e⟩ := relativeHomotopy M w j f g eq
  obtain ⟨d⟩ := Radial.constant_disk M w Q k
  have h : Copies (L.obj (M.obj (point B)).E) (L.obj (M.obj Q).E) :=
    ⟨J,_,discrete_sum M J⟩
  exact (h.suspend (k+1)).move (Iso.refl _) (d.symm ≪≫ e.symm)


open P202.Topology P202Specs.Topology JointTopology.Homotopy

include w in
theorem discrete_copies (P : Base B) [DiscreteTopology P.X] :
    Copies (M.T (point B)) (M.T P) := by
  let Q := discreteBase B P.X
  let : DiscreteTopology Q.X := inferInstanceAs (DiscreteTopology P.X)
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 B.tower B.stages
  let p (x : P.X) := PathConnectedSpace.somePath B.pt (P.f x)
  have h : Q.f.Homotopic (P.f.comp (.id P.X)) :=
    ⟨⟨⟨fun z => p z.2 z.1,continuous_prod_of_discrete_right.mpr fun x => (p x).continuous⟩,
      fun x => (p x).source,fun x => (p x).target⟩⟩
  obtain ⟨e⟩ := transport M w (P := Q) (Q := P) (.id P.X)
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)) h
  exact Copies.move ⟨P.X,_,discrete_sum M P.X⟩ (Iso.refl _) e

open P202.Cellular in
theorem vertices (X : Type) [TopologicalSpace X] [CWStructure X] :
    DiscreteTopology ↥(skeleton X 0) := by
  rw [show skeleton X 0 = skeletonLT X 1 by
    simp only [skeleton,skeletonLT,Nat.lt_one_iff,Int.natCast_nonpos_iff]]
  have : IsEmpty ↥(skeletonLT X 0) := by
    simp [skeletonLT]
  have : DiscreteTopology (P202.Cellular.Disk 0) := inferInstance
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  exact (CWStructure.attachment_quotient (X := X) 0).isCoinducing.isOpen_preimage.mp
    (isOpen_discrete _)

include w in
theorem bottom : Copies (M.T (point B)) (targetCell M a 0) := by
  let P := (layers a.val.base).stage ⟨0⟩
  let : DiscreteTopology P.X := vertices a.val.base.X
  exact discrete_copies M w P


def CellIndex (a : Vertex B) (k : ℕ) := P202.Cellular.Cell a.val.base.X (k+1)
instance (a : Vertex B) (k : ℕ) : TopologicalSpace (CellIndex a k) := ⊥
instance (a : Vertex B) (k : ℕ) : DiscreteTopology (CellIndex a k) := ⟨rfl⟩

def LayerExcision (k : ℕ) : Prop :=
  ∃ f : C(Disk (k+1) × CellIndex a k,B.Space),
    Nonempty (targetCell M a (k+1) ≅
      M.relative (edge (k+1) (discreteBase B (CellIndex a k)) f))

include w in
theorem all_cells (h : ∀ k, LayerExcision M a k) : PointCells M a := by
  intro k
  cases k with
  | zero => exact bottom M a w
  | succ k =>
    obtain ⟨f,⟨e⟩⟩ := h k
    exact (disk_family M w (CellIndex a k) k f).move (Iso.refl _) e.symm

end Wedges

include hp hπ in
theorem lift_of_excision (h : ∀ k, Wedges.LayerExcision M a k) :
    Lift M a F w Y π :=
  lift_of_point_cells M a F w p hp Y b π hπ (Wedges.all_cells M a w h)


namespace Attachment
omit [Preadditive H]
open JointGeometry.SpaceCofibers.Specs (HasBasedInverse)
open private piMap_eq_of_basedHomotopy from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

variable {U V X Y : BasedSpace.{0}}

structure Gluing (i : BasedMap U X) (j : BasedMap V Y)
    (a : BasedMap U V) (b : BasedMap X Y) : Prop where
  cover : ∀ y, (∃ x, b x = y) ∨ ∃ v, j v = y
  glue : ∀ (Z : BasedSpace.{0}) (l : BasedMap X Z) (r : BasedMap V Z),
    (∀ u, l (i u) = r (a u)) → ∃ g : BasedMap Y Z,
      (∀ x, g (b x) = l x) ∧ ∀ v, g (j v) = r v

def Collar (i : BasedMap U X) : Prop :=
  ∃ h : C(I × X,mappingCone i), (∀ x, h (0,x) = coneInclusion i x) ∧
    ∀ t x, h (t,i x) = coneCylinder i (t,x)

theorem deform {i : BasedMap U X} (h : C(I × X,mappingCone i))
    (h0 : ∀ x, h (0,x) = coneInclusion i x)
    (hi : ∀ t x, h (t,i x) = coneCylinder i (t,x))
    (g : BasedMap (mappingCone i) (mappingCone i))
    (hg : ∀ x, g (coneInclusion i x) = h (1,x))
    (ht : ∀ t x, g (coneCylinder i (t,x)) = (mappingCone i).point) :
    g.hom.HomotopicRel (BasedMap.id _).hom {(mappingCone i).point} := by
  have hp (t) : h (t,X.point) = (mappingCone i).point := by
    rw [← i.point_eq,hi,coneCylinder_point]
  let c : C(I × I × U,mappingCone i) :=
    ⟨fun p => coneCylinder i (max p.1 p.2.1,p.2.2),
      (coneCylinder i).continuous.comp
        ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
  let l := Cofiber.family i h c
    (fun s x => by change coneCylinder i (max s 0,x) = _
                   rw [max_eq_left (show (0 : I) ≤ s from s.property.1),hi])
    (fun s x => by change coneCylinder i (max s 1,x) = _
                   rw [max_eq_right (show s ≤ (1 : I) from s.property.2),coneCylinder_one,hp])
    (fun s t => (coneCylinder_point i _).trans (hp s).symm)
  apply ContinuousMap.HomotopicRel.symm
  refine ⟨⟨⟨l,?_,?_⟩,?_⟩⟩
  · intro z
    induction z using Cofiber.coneInd i with
    | l x => exact h0 x
    | r t u => exact congrArg (fun s => coneCylinder i (s,u)) (max_eq_right t.property.1)
  · intro z
    induction z using Cofiber.coneInd i with
    | l x => exact (hg x).symm
    | r t u =>
      change coneCylinder i (max 1 t,u) = _
      rw [max_eq_left (show t ≤ (1 : I) from t.property.2),coneCylinder_one,ht]
  · rintro s _ rfl
    exact hp s

theorem Gluing.inverse {i : BasedMap U X} {j : BasedMap V Y}
    {a : BasedMap U V} {b : BasedMap X Y} (sq : Gluing i j a b) (c : Collar i)
    (m : BasedMap (mappingCone i) (mappingCone j))
    (mb : ∀ x, m (coneInclusion i x) = coneInclusion j (b x))
    (ma : ∀ t x, m (coneCylinder i (t,x)) = coneCylinder j (t,a x)) :
    HasBasedInverse m := by
  obtain ⟨h,h0,hi⟩ := c
  have hp (t) : h (t,X.point) = (mappingCone i).point := by
    rw [← i.point_eq,hi,coneCylinder_point]
  let l : BasedMap X (mappingCone i) :=
    ⟨⟨fun x => h (1,x),h.continuous.comp (continuous_const.prodMk continuous_id)⟩,hp 1⟩
  obtain ⟨g,gl,gr⟩ := sq.glue _ l (BasedMap.const _ _)
    (fun u => (hi 1 u).trans (coneCylinder_one i _))
  let v := Cofiber.glue j g (.const _ (mappingCone i).point)
    (fun x => (gr x).symm) (fun _ => rfl) (fun _ => rfl)
  refine ⟨v,deform h h0 hi _ ?_ ?_,?_⟩
  · intro x
    change v (m (coneInclusion i x)) = _
    rw [mb]; exact gl x
  · intro t x
    change v (m (coneCylinder i (t,x))) = _
    rw [ma]; rfl
  let Z := Double.paths (mappingCone j)
  let s : BasedMap X Z := ⟨((m.hom.comp h).comp ⟨Prod.swap,continuous_swap⟩).curry,
    ContinuousMap.ext fun t => (congrArg m (hp t)).trans m.point_eq⟩
  let r : BasedMap V Z := ⟨((coneCylinder j).comp ⟨Prod.swap,continuous_swap⟩).curry,
    ContinuousMap.ext fun t => coneCylinder_point j t⟩
  obtain ⟨u,ul,ur⟩ := sq.glue _ s r (fun x =>
    ContinuousMap.ext fun t => (congrArg m (hi t x)).trans (ma t x))
  let d : C(I × Y,mappingCone j) :=
    (ContinuousMap.uncurry (show C(Y,C(I,mappingCone j)) from u.hom)).comp ⟨Prod.swap,continuous_swap⟩
  have dl (t x) : d (t,b x) = m (h (t,x)) :=
    congrArg (fun p : C(I,mappingCone j) => p t) (ul x)
  have dr (t x) : d (t,j x) = coneCylinder j (t,x) :=
    congrArg (fun p : C(I,mappingCone j) => p t) (ur x)
  apply deform d _ dr
  · intro y
    change m (g y) = _
    rcases sq.cover y with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [gl,dl]; rfl
    · rw [gr,dr,coneCylinder_one]; exact m.point_eq
  · exact fun _ _ => m.point_eq
  · intro y
    rcases sq.cover y with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [dl,h0,mb]
    · rw [dr,coneCylinder_zero]

theorem bijective {m : BasedMap X Y} (h : HasBasedInverse m) (n : ℕ) :
    Function.Bijective (piMap m n) := by
  obtain ⟨g,⟨l⟩,⟨r⟩⟩ := h
  have left : Function.LeftInverse (piMap g n) (piMap m n) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact DFunLike.congr_fun (piMap_eq_of_basedHomotopy l n) (Quotient.mk' x)
  have right : Function.RightInverse (piMap g n) (piMap m n) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact DFunLike.congr_fun (piMap_eq_of_basedHomotopy r n) (Quotient.mk' x)
  exact ⟨left.injective,right.surjective⟩


open ThomLevels Topology Set
open ThomFunctorSpec (Over)
open JointGeometry.StableExcision.Specs (cofiberMap)
variable {A D P Q : Base B}

theorem transfer {U' V' X' Y' : BasedSpace.{0}}
    {i : BasedMap U X} {j : BasedMap V Y} {a : BasedMap U V} {b : BasedMap X Y}
    {i' : BasedMap U' X'} {j' : BasedMap V' Y'} {a' : BasedMap U' V'} {b' : BasedMap X' Y'}
    (eu : U = U') (ev : V = V') (ex : X = X') (ey : Y = Y')
    (ei : HEq i i') (ej : HEq j j') (ea : HEq a a') (eb : HEq b b')
    (h : Gluing i' j' a' b' ∧ Collar i') : Gluing i j a b ∧ Collar i := by
  subst U' V' X' Y'
  cases ei; cases ej; cases ea; cases eb
  exact h

theorem excise (i : Over A D) (j : Over P Q) (a : Over A P) (b : Over D Q)
    (sq : ∀ x, b.g (i.g x) = j.g (a.g x))
    (h : ∀ (r : ℕ)
      (u : BasedMap (level A M.A r) (level D M.A r))
      (v : BasedMap (level P M.A r) (level Q M.A r))
      (l : BasedMap (level A M.A r) (level P M.A r))
      (m : BasedMap (level D M.A r) (level Q M.A r)),
      Acts i u → Acts j v → Acts a l → Acts b m → Gluing u v l m ∧ Collar u) :
    Nonempty (M.relative j ≅ M.relative i) := by
  have e : M.map i ≫ M.map b = M.map a ≫ M.map j := by
    rw [← M.compose,← M.compose,show i.thenMap b = a.thenMap j from overExt sq]
  let f : Triangles.raw (M.map i) ⟶ Triangles.raw (M.map j) :=
    ⟨cofiberMap (M.map a).hom (M.map b).hom
      (show (M.map i).hom ≫ (M.map b).hom = (M.map a).hom ≫ (M.map j).hom from
        congrArg (fun q => q.hom) e)⟩
  have stable : convenientStableEquivalence f := by
    apply Ambient.evenStable
    intro r n
    obtain ⟨u,eu,_,hu⟩ := M.formula i r
    obtain ⟨v,ev,_,hv⟩ := M.formula j r
    obtain ⟨l,el,_,hl⟩ := M.formula a r
    obtain ⟨m,em,_,hm⟩ := M.formula b r
    obtain ⟨p,c⟩ := transfer ((M.obj A).stages r).1 ((M.obj P).stages r).1
      ((M.obj D).stages r).1 ((M.obj Q).stages r).1 eu ev el em (h r u v l m hu hv hl hm)
    exact bijective (p.inverse c (f.hom.level (2*r)) (fun _ => rfl) (fun _ _ => rfl)) n
  have : IsIso (L.map f) := convenientStableEquivalence.Q_inverts _ stable
  exact ⟨(L.mapIso (Triangles.reflCone (M.map j))).symm ≪≫
    (asIso (L.map f)).symm ≪≫ L.mapIso (Triangles.reflCone (M.map i))⟩

/-- Lift closed-set tests along a compact family of base parameters,
without requiring an inverse to an attaching map on its boundary. -/
theorem closed_test {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {T : Utower} {r : ℕ} (g : C(K,Supported Q T r))
    (u : Over P Q) (S : Set P.X) (hs : IsCompact S)
    (m : BasedMap (level P T r) (level Q T r)) (hm : Acts u m)
    (Z : Set (level Q T r)) (hz : IsClosed (m.hom ⁻¹' Z)) :
    IsClosed {x : K | (g x).val.1 ∈ u.g '' S ∧
      q Q T r (inK (.inl (g x))) ∈ Z} := by
  let := isCompact_iff_compactSpace.mp hs
  let R := {p : K × S | (g p.1).val.1 = u.g p.2.val}
  have cr : IsClosed R := isClosed_eq
    ((continuous_subtype_val.fst.comp g.continuous).comp continuous_fst)
    (u.g.continuous.comp (continuous_subtype_val.comp continuous_snd))
  let := isCompact_iff_compactSpace.mp cr.isCompact
  have ok (p : R) : Supports P T r p.val.2.val (g p.val.1).val.2 := by
    apply (supports_iff u _ _).mp
    rw [← show (g p.val.1).val.1 = u.g p.val.2.val from p.property]
    exact (g p.val.1).property
  let f : R → Raw P T r := fun p => .inl ⟨(p.val.2.val,(g p.val.1).val.2),ok p⟩
  have cf : Continuous f := continuous_inl.comp
    (((continuous_subtype_val.comp continuous_subtype_val.snd).prodMk
      (continuous_subtype_val.snd.comp (g.continuous.comp continuous_subtype_val.fst))).subtype_mk _)
  have ck : Continuous (inK ∘ f) := intoK cf
  let l : R → K := fun p => p.val.1
  have eq (p : R) : m (q P T r (inK (f p))) = q Q T r (inK (.inl (g (l p)))) := by
    rw [acts_raw hm]
    apply congrArg (q Q T r)
    apply congrArg (inK (X := Raw Q T r))
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (Eq.symm p.property) rfl))
  have e : {x : K | (g x).val.1 ∈ u.g '' S ∧ q Q T r (inK (.inl (g x))) ∈ Z} =
      l '' ((q P T r ∘ inK ∘ f) ⁻¹' (m.hom ⁻¹' Z)) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      let p : R := ⟨(x,⟨y,hy⟩),he.symm⟩
      refine ⟨p,?_,rfl⟩
      change m (q P T r (inK (f p))) ∈ Z
      rw [eq]; exact hx
    · rintro ⟨p,hp,rfl⟩
      refine ⟨⟨p.val.2.val,p.val.2.property,Eq.symm p.property⟩,?_⟩
      rw [← eq]; exact hp
  rw [e]
  exact (IsClosed.isCompact (hz.preimage
    ((show Continuous (q P T r) from continuous_quot_mk).comp ck))).image
      (show Continuous l from continuous_subtype_val.fst) |>.isClosed

def CompactCover (j : Over P Q) (b : Over D Q) : Prop :=
  ∀ K : Set Q.X, IsCompact K → ∃ S : Set P.X, IsCompact S ∧
    ∃ T : Set D.X, IsCompact T ∧ K ⊆ j.g '' S ∪ b.g '' T

variable {T : Utower} {r : ℕ}

theorem level_closed {j : Over P Q} {b : Over D Q} (c : CompactCover j b)
    {v : BasedMap (level P T r) (level Q T r)} {m : BasedMap (level D T r) (level Q T r)}
    (hv : Acts j v) (hm : Acts b m)
    (Z : Set (level Q T r)) (hl : IsClosed (v.hom ⁻¹' Z)) (hr : IsClosed (m.hom ⁻¹' Z)) :
    IsClosed Z := by
  apply (show IsQuotientMap (q Q T r) from isQuotientMap_quot_mk).isCoinducing.isClosed_preimage.mp
  refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
  let f : K → Raw Q T r := outK ∘ g
  have cf : Continuous f := forget.comp g.continuous
  let S := f ⁻¹' range Sum.inl
  have cs : IsClosed S := isClosed_range_inl.preimage cf
  let := isCompact_iff_compactSpace.mp cs.isCompact
  choose p hp using fun x : S => (show ∃ y, Sum.inl y = f x.val from x.property)
  let l : C(S,Supported Q T r) := ⟨p, IsEmbedding.inl.continuous_iff.mpr
    ((cf.comp continuous_subtype_val).congr fun x => (hp x).symm)⟩
  obtain ⟨U,cu,V,cv,cov⟩ := c _ (isCompact_range (continuous_subtype_val.fst.comp l.continuous))
  let W := g ⁻¹' (q Q T r ⁻¹' Z)
  have left : IsClosed (S ∩ W) := by
    have eq : S ∩ W = Subtype.val '' ({x : S | (l x).val.1 ∈ j.g '' U ∧
      q Q T r (inK (.inl (l x))) ∈ Z} ∪ {x : S | (l x).val.1 ∈ b.g '' V ∧
      q Q T r (inK (.inl (l x))) ∈ Z}) := by
      ext x
      constructor
      · rintro ⟨hx,hw⟩
        let y : S := ⟨x,hx⟩
        have he : q Q T r (inK (.inl (l y))) ∈ Z := by
          rw [show Sum.inl (l y) = f x from hp y]; exact hw
        exact ⟨y,(cov (mem_range_self y)).imp (fun h => ⟨h,he⟩) (fun h => ⟨h,he⟩),rfl⟩
      · rintro ⟨y,h,rfl⟩
        have he : q Q T r (inK (.inl (l y))) ∈ Z := h.elim And.right And.right
        rw [show Sum.inl (l y) = f y.val from hp y] at he
        exact ⟨y.property,he⟩
    rw [eq]
    exact cs.isClosedEmbedding_subtypeVal.isClosedMap _
      ((closed_test l j U cu v hv Z hl).union (closed_test l b V cv m hm Z hr))
  let R := f ⁻¹' range Sum.inr
  have right : IsClosed (R ∩ W) := by
    have ch (x) (hx : x ∈ R) : x ∈ W ↔ (level Q T r).point ∈ Z := by
      obtain ⟨⟨⟩,e⟩ := hx
      change q Q T r (inK (f x)) ∈ Z ↔ _
      rw [← e]; rfl
    by_cases h : (level Q T r).point ∈ Z
    · rw [inter_eq_left.mpr (show R ⊆ W from fun x hx => (ch x hx).mpr h)]
      exact isClosed_range_inr.preimage cf
    · rw [show R ∩ W = ∅ from eq_empty_of_forall_notMem fun x hx => h ((ch x hx.1).mp hx.2)]
      exact isClosed_empty
  have eq : S ∪ R = univ := eq_univ_of_forall fun x => by
    cases e : f x with
    | inl y => exact Or.inl ⟨y,e.symm⟩
    | inr y => exact Or.inr ⟨y,e.symm⟩
  simpa only [← union_inter_distrib_right,eq,univ_inter] using left.union right

structure Pushout (i : Over A D) (j : Over P Q) (a : Over A P) (b : Over D Q) : Prop where
  cover : CompactCover j b
  inj : Function.Injective j.g
  interior : ∀ x y, b.g x = b.g y → b.g x ∉ range j.g → x = y
  overlap : ∀ x y, b.g x = j.g y → ∃ z, i.g z = x ∧ a.g z = y

theorem CompactCover.total {j : Over P Q} {b : Over D Q} (c : CompactCover j b) (x : Q.X) :
    (∃ y, j.g y = x) ∨ ∃ y, b.g y = x := by
  obtain ⟨_,_,_,_,h⟩ := c {x} isCompact_singleton
  rcases h (mem_singleton x) with ⟨y,_,e⟩|⟨y,_,e⟩
  · exact .inl ⟨y,e⟩
  · exact .inr ⟨y,e⟩

theorem level_gluing {i : Over A D} {j : Over P Q} {a : Over A P} {b : Over D Q}
    (c : Pushout i j a b)
    {u : BasedMap (level A T r) (level D T r)} {v : BasedMap (level P T r) (level Q T r)}
    {l : BasedMap (level A T r) (level P T r)} {m : BasedMap (level D T r) (level Q T r)}
    (hu : Acts i u) (hv : Acts j v) (hl : Acts a l) (hm : Acts b m) :
    Gluing u v l m := by
  constructor
  · intro y
    rcases levelCases y with e|⟨x,z,h,rfl⟩
    · exact Or.inl ⟨_,m.point_eq.trans e.symm⟩
    rcases c.cover.total x with ⟨p,rfl⟩|⟨d,rfl⟩
    · exact Or.inr ⟨_,(hv p z ((supports_iff j _ _).mp h)).choose_spec⟩
    · exact Or.inl ⟨_,(hm d z ((supports_iff b _ _).mp h)).choose_spec⟩
  intro Z f g agree
  have pick (x : Q.X) (y : T.level r) (h : Supports Q T r x y) :
      ∃ z : Z, (y = T.pt r → z = Z.point) ∧
        (∀ d, b.g d = x → ∀ hd, z = f (mk D T r d y hd)) ∧
        (∀ p, j.g p = x → ∀ hp, z = g (mk P T r p y hp)) := by
    by_cases hx : x ∈ range j.g
    · obtain ⟨p,rfl⟩ := hx
      let hp := (supports_iff j _ _).mp h
      refine ⟨g (mk P T r p y hp),?_,?_,?_⟩
      · intro e
        rw [show mk P T r p y hp = (level P T r).point from
          q_pt (z := .inl ⟨(p,y),hp⟩) e,g.point_eq]
      · intro d e hd
        obtain ⟨z,rfl,rfl⟩ := c.overlap d p e
        have hz := (supports_iff i _ _).mp hd
        rw [← (hu z y hz).choose_spec,agree,(hl z y hz).choose_spec]
      · intro p' e h'
        cases c.inj e
        rfl
    · obtain ⟨d,rfl⟩ := (c.cover.total x).resolve_left hx
      let hd := (supports_iff b _ _).mp h
      refine ⟨f (mk D T r d y hd),?_,?_,fun p e => (hx ⟨p,e⟩).elim⟩
      · intro e
        rw [show mk D T r d y hd = (level D T r).point from
          q_pt (z := .inl ⟨(d,y),hd⟩) e,f.point_eq]
      · intro d' e h'
        cases c.interior d d' e.symm hx
        rfl
  choose k hk using pick
  let F : Raw Q T r → Z := Sum.elim (fun z => k z.val.1 z.val.2 z.property) (fun _ => Z.point)
  have hf (z : Raw Q T r) (hz : infinity Q T r z) : F z = Z.point := by
    cases z with
    | inl z => exact (hk _ _ z.property).1 hz
    | inr => rfl
  let t : level Q T r → Z := Quot.lift F (fun x y h => (hf x h.1).trans (hf y h.2).symm)
  have ef (x) : t (m x) = f x := by
    rcases levelCases x with rfl|⟨d,y,h,rfl⟩
    · rw [m.point_eq,f.point_eq]; rfl
    obtain ⟨h',e⟩ := hm d y h
    rw [e]
    exact (hk _ _ h').2.1 d rfl h
  have eg (x) : t (v x) = g x := by
    rcases levelCases x with rfl|⟨p,y,h,rfl⟩
    · rw [v.point_eq,g.point_eq]; rfl
    obtain ⟨h',e⟩ := hv p y h
    rw [e]
    exact (hk _ _ h').2.2 p rfl h
  have ct : Continuous t := by
    apply continuous_iff_isClosed.mpr
    intro S hs
    apply level_closed c.cover hv hm
    · rw [← preimage_comp,show t ∘ v.hom = g.hom from funext eg]
      exact hs.preimage g.hom.continuous
    · rw [← preimage_comp,show t ∘ m.hom = f.hom from funext ef]
      exact hs.preimage f.hom.continuous
  exact ⟨⟨⟨t,ct⟩,rfl⟩,ef,eg⟩


private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one
private lemma clipVal (s : I) : clip s = s := Set.projIcc_val _ s
private lemma clipZero : clip 0 = 0 := clipVal 0
private lemma clipOne : clip 1 = 1 := clipVal 1

open SkeletalLift.Radial

theorem collar_cylinder {s : I → BasedMap U V} (hs : Slices s)
    (j : BasedMap V Y) (i : BasedMap U Y) (he : ∀ x, j (s 1 x) = i x) :
    ∃ h : BasedMap V (Double.paths (mappingCone i)),
      (∀ x, (show C(I,mappingCone i) from h x) 0 = coneInclusion i (j x)) ∧
      (∀ t x, (show C(I,mappingCone i) from h (s 0 x)) t = coneInclusion i (j (s 0 x))) ∧
      ∀ t x, (show C(I,mappingCone i) from h (s 1 x)) t = coneCylinder i (t,x) := by
  let f (t u : I) (x : U) :=
    if ↑u * (1 + (t : ℝ)) ≤ 1 then
      coneInclusion i (j (s (clip (↑u * (1 + (t : ℝ)))) x))
    else coneCylinder i (clip (↑u * (1 + (t : ℝ)) - 1),x)
  have cf : Continuous (fun p : (I × U) × I => f p.2 p.1.1 p.1.2) := by
    unfold f
    apply Continuous.if_le
    · exact (coneInclusion i).hom.continuous.comp (j.hom.continuous.comp
        (hs.display.1.comp (((show Continuous clip from continuous_projIcc).comp (by fun_prop)).prodMk continuous_fst.snd)))
    · exact (coneCylinder i).continuous.comp
        (((show Continuous clip from continuous_projIcc).comp (by fun_prop)).prodMk continuous_fst.snd)
    · fun_prop
    · fun_prop
    · intro p e
      rw [e,clipOne,sub_self,clipZero,coneCylinder_zero,he]
  let F := (⟨_,cf⟩ : C((I × U) × I,mappingCone i)).curry
  have pt (u : I) : F (u,U.point) = (Double.paths (mappingCone i)).point := by
    apply ContinuousMap.ext; intro t
    change f t u U.point = (mappingCone i).point
    unfold f
    split
    · rw [BasedMap.point_eq,j.point_eq,BasedMap.point_eq]
    · rw [coneCylinder_point]
  choose a ha using hs.display.2.1
  let g := F ∘ a
  have eg (u : I) (x : U) : g (s u x) = F (u,x) := by
    obtain ⟨v,y,e⟩ : ∃ v y, a (s u x) = (v,y) := ⟨_,_,rfl⟩
    have eq := ha (s u x)
    rw [e] at eq
    change s v y = s u x at eq
    unfold g; rw [Function.comp_apply,e]
    rcases (hs.kernel _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [pt,pt]
  have cg : Continuous g := hs.display.2.2 g (F.continuous.congr fun p => (eg p.1 p.2).symm)
  have gp : g V.point = (Double.paths (mappingCone i)).point := by
    rw [← (s 0).point_eq,eg,pt]
  refine ⟨⟨⟨g,cg⟩,gp⟩,?_,?_,?_⟩
  · intro z
    obtain ⟨⟨u,x⟩,rfl⟩ := hs.display.2.1 z
    change g (s u x) 0 = _
    rw [eg]
    change f 0 u x = _
    simp only [f,show ((0 : I) : ℝ) = 0 from rfl,add_zero,mul_one,ite_eq_left u.property.2,clipVal]
  · intro t x
    change g (s 0 x) t = _
    rw [eg]
    change f t 0 x = _
    simp only [f,show ((0 : I) : ℝ) = 0 from rfl,zero_mul,ite_eq_left zero_le_one,clipZero]
  · intro t x
    change g (s 1 x) t = _
    rw [eg]
    change f t 1 x = _
    simp only [f,show ((1 : I) : ℝ) = 1 from rfl,one_mul,add_sub_cancel_left,clipVal]
    split
    · rename_i h
      have et : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.property.1])
      rw [et,show ((0 : I) : ℝ) = 0 from rfl,add_zero,clipOne,he,coneCylinder_zero]
    · rfl

theorem collar_of_gluing {s : I → BasedMap U V} (hs : Slices s)
    {j : BasedMap V Y} {a : BasedMap U X} {b : BasedMap X Y}
    (sq : Gluing a j (s 0) b) (e : ∀ x, b (a x) = j (s 0 x))
    (i : BasedMap U Y) (he : ∀ x, j (s 1 x) = i x) : Collar i := by
  obtain ⟨h,h0,hl,hr⟩ := collar_cylinder hs j i he
  let l : BasedMap X (Double.paths (mappingCone i)) :=
    ⟨(⟨fun p : X × I => coneInclusion i (b p.1),
      (coneInclusion i).hom.continuous.comp (b.hom.continuous.comp continuous_fst)⟩ :
      C(X × I,mappingCone i)).curry,
      ContinuousMap.ext fun t => (congrArg (coneInclusion i) b.point_eq).trans (coneInclusion i).point_eq⟩
  obtain ⟨u,ul,ur⟩ := sq.glue _ l h (fun x =>
    ContinuousMap.ext fun t => (congrArg (coneInclusion i) (e x)).trans (hl t x).symm)
  let d := (ContinuousMap.uncurry (show C(Y,C(I,mappingCone i)) from u.hom)).comp
    ⟨Prod.swap,continuous_swap⟩
  have dr (t x) : d (t,j x) = (show C(I,mappingCone i) from h x) t :=
    congrArg (fun p : C(I,mappingCone i) => p t) (ur x)
  refine ⟨d,?_,fun t x => by rw [← he,dr,hr]⟩
  intro y
  rcases sq.cover y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact congrArg (fun p : C(I,mappingCone i) => p 0) (ul x)
  · rw [dr,h0]


def Thickening (i : Over A Q) : Prop :=
  ∃ (D : Base B) (k : Over A D) (b : Over D Q) (j : Over (parameter A I) Q),
    Pushout k j (slice A I 0) b ∧ (∀ x, b.g (k.g x) = j.g (0,x)) ∧
      ∀ x, j.g (1,x) = i.g x

theorem level_collar {i : Over A Q} (h : Thickening i)
    {u : BasedMap (level A T r) (level Q T r)} (hu : Acts i u) : Collar u := by
  obtain ⟨D,k,b,j,c,e,e'⟩ := h
  obtain ⟨v,hv⟩ := push k T r
  obtain ⟨m,hm⟩ := push b T r
  obtain ⟨l,hl⟩ := push j T r
  obtain ⟨f,hf,pt,eq,hk⟩ := parameterQuotient A T r I 0
  let s : I → BasedMap (level A T r) (level (parameter A I) T r) := fun t =>
    ⟨⟨fun x => f (t,x),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,pt t⟩
  have hs : Slices s := ⟨display_of_quotient hf,hk⟩
  have act (t) : Acts (slice A I t) (s t) := fun x y h => ⟨h,eq t x y h⟩
  apply collar_of_gluing hs (level_gluing c hv hl (act 0) hm) _ u
  · intro x
    rcases levelCases x with rfl|⟨x,y,h,rfl⟩
    · rw [BasedMap.point_eq,l.point_eq,u.point_eq]
    obtain ⟨h₁,e₁⟩ := act 1 x y h
    obtain ⟨h₂,e₂⟩ := hl _ _ h₁
    rw [e₁,e₂,(hu x y h).choose_spec]
    exact congrArg (q Q T r) (congrArg Sum.inl (Subtype.ext (Prod.ext (e' x) rfl)))
  · intro x
    rcases levelCases x with rfl|⟨x,y,h,rfl⟩
    · rw [v.point_eq,m.point_eq,BasedMap.point_eq,l.point_eq]
    obtain ⟨h₁,e₁⟩ := act 0 x y h
    obtain ⟨h₂,e₂⟩ := hv x y h
    rw [e₁,e₂,(hm _ _ h₂).choose_spec,(hl _ _ h₁).choose_spec]
    exact congrArg (q Q T r) (congrArg Sum.inl (Subtype.ext (Prod.ext (e x) rfl)))

theorem relative_iso {i : Over A D} {j : Over P Q} {a : Over A P} {b : Over D Q}
    (sq : ∀ x, b.g (i.g x) = j.g (a.g x)) (c : Pushout i j a b) (h : Thickening i) :
    Nonempty (M.relative j ≅ M.relative i) :=
  excise M i j a b sq fun _ _ _ _ _ hu hv hl hm =>
    ⟨level_gluing c hu hv hl hm,level_collar h hu⟩

variable (n : ℕ)
theorem reparam (g : C(I,I)) (g0 : g 0 = 0) :
    ∃ f : C(Disk (n+1),Disk (n+1)), ∀ t z, f (ray t z) = ray (g t) z := by
  choose a ha using onto n
  let f := fun x => ray (g (a x).1) (a x).2
  have e (t) (z : Wall (n+1)) : f (ray t z) = ray (g t) z := by
    obtain ⟨h,h'⟩ := equal.mp (show ray (a (ray t z)).1 (a (ray t z)).2 = ray t z from ha _)
    apply equal.mpr
    exact ⟨congrArg g h,h'.imp (fun k => (congrArg g k).trans g0) id⟩
  have c := (ray_cont (d := n+1))
  refine ⟨⟨f,(c.isClosedMap.isQuotientMap c (onto n)).continuous_iff.mpr ?_⟩,e⟩
  exact (c.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)).congr
    fun p => (e p.1 p.2).symm

def half (t : I) : I := ⟨(t : ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def outer (t : I) : I := ⟨((t : ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def inner := (reparam n ⟨half,by unfold half; fun_prop⟩ (Subtype.ext (show (0:ℝ)/2 = 0 by norm_num))).choose
theorem inner_eq (t) (z : Wall (n+1)) : inner n (ray t z) = ray (half t) z :=
  (reparam n ⟨half,by unfold half; fun_prop⟩ (Subtype.ext (show (0:ℝ)/2 = 0 by norm_num))).choose_spec _ _
theorem half_outer : half 1 = outer 0 := Subtype.ext (show (1:ℝ)/2 = (0+1)/2 by norm_num)
theorem outer_one : outer 1 = 1 := Subtype.ext (show ((1:ℝ)+1)/2 = 1 by norm_num)
theorem inner_rim (z : Wall (n+1)) : inner n z.val = ray (outer 0) z := by
  calc
    _ = inner n (ray 1 z) := congrArg (inner n) (ray_one z).symm
    _ = _ := by rw [inner_eq,half_outer]
theorem inner_inj : Function.Injective (inner n) := by
  intro x y
  obtain ⟨⟨t,z⟩,rfl⟩ := onto n x
  obtain ⟨⟨u,w⟩,rfl⟩ := onto n y
  change inner n (ray t z) = inner n (ray u w) → ray t z = ray u w
  rw [inner_eq,inner_eq,equal,equal]
  rintro ⟨e,h⟩
  have eq : (t : ℝ)/2 = (u : ℝ)/2 := congrArg Subtype.val e
  refine ⟨Subtype.ext (by linarith),h.imp (fun he => ?_) id⟩
  have ez : (t : ℝ)/2 = 0 := congrArg Subtype.val he
  exact Subtype.ext (show (t : ℝ) = 0 by linarith)

theorem meet {t : I} {x : Disk (n+1)} {z : Wall (n+1)}
    (h : inner n x = ray (outer t) z) : x = z.val ∧ t = 0 := by
  obtain ⟨⟨s,w⟩,rfl⟩ := onto n x
  change inner n (ray s w) = _ at h
  rw [inner_eq,equal] at h
  have e : (s : ℝ)/2 = ((t : ℝ)+1)/2 := congrArg Subtype.val h.1
  have es : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [s.property.2,t.property.1])
  have et : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [s.property.2,t.property.1])
  have ew : w = z := h.2.resolve_left fun he => by
    have ez : (s : ℝ)/2 = 0 := congrArg Subtype.val he
    linarith [t.property.1]
  subst s w
  exact ⟨ray_one z,et⟩

theorem split_disk (x : Disk (n+1)) :
    (∃ y, inner n y = x) ∨ ∃ t z, ray (outer t) z = x := by
  obtain ⟨⟨t,z⟩,rfl⟩ := onto n x
  by_cases h : 2*(t : ℝ) ≤ 1
  · let s : I := ⟨2*(t : ℝ),by constructor <;> linarith [t.property.1]⟩
    exact .inl ⟨ray s z,(inner_eq n s z).trans (congrArg (fun a => ray a z)
      (Subtype.ext (show 2*(t : ℝ)/2 = t by ring)))⟩
  · let s : I := ⟨2*(t : ℝ)-1,by constructor <;> linarith [t.property.2]⟩
    exact .inr ⟨s,z,congrArg (fun a => ray a z)
      (Subtype.ext (show (2*(t : ℝ)-1+1)/2 = t by ring))⟩

def double : C(I,I) := ⟨fun t => clip (2*(t : ℝ)),
  (show Continuous clip from continuous_projIcc).comp (by fun_prop)⟩
theorem double_zero : double 0 = 0 := by
  change clip (2*0) = 0
  rw [mul_zero,clipZero]
def pinch := (reparam n double double_zero).choose

theorem pinch_outer (t) (z : Wall (n+1)) : pinch n (ray (outer t) z) = z.val := by
  have e : double (outer t) = 1 := by
    have h : 1 ≤ 2*(((t : ℝ)+1)/2) := by linarith [t.property.1]
    exact le_antisymm (show double (outer t) ≤ (1 : I) from (double (outer t)).property.2)
      (clipOne.symm.le.trans (Set.monotone_projIcc zero_le_one h))
  exact ((reparam n double double_zero).choose_spec _ _).trans (by rw [e,ray_one])

theorem pinch_rim {x : Disk (n+1)} (h : rim x) : pinch n x = x := by
  have e := pinch_outer n 1 ⟨x,h⟩
  rw [outer_one,ray_one] at e
  exact e

theorem disk_thick (P : Base B) (f : C(Disk (n+1) × P.X,B.Space))
    (h : ∀ t (z : Wall (n+1)) p, f (ray (outer t) z,p) = f (z.val,p)) :
    Thickening (edge (n+1) P f) := by
  let A := boundary (n+1) P f
  let Q := diskBase (n+1) P f
  let g : C(Disk (n+1) × P.X,Disk (n+1) × P.X) :=
    ⟨fun x => (inner n x.1,x.2),((inner n).continuous.comp continuous_fst).prodMk continuous_snd⟩
  let D := diskBase (n+1) P (f.comp g)
  let k : Over A D := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun x => by
    change f (inner n x.val.1,x.val.2) = f (x.val.1,x.val.2)
    rw [inner_rim n (⟨x.val.1,x.property⟩ : Wall (n+1))]
    exact h _ _ _⟩
  let b : Over D Q := ⟨g,fun _ => rfl⟩
  let z : A.X → Wall (n+1) := fun x => ⟨x.val.1,x.property⟩
  have cz : Continuous z := continuous_subtype_val.fst.subtype_mk _
  let j : Over (parameter A I) Q :=
    ⟨⟨fun x => (ray (outer x.1) (z x.2),x.2.val.2),
      (ray_cont.comp (((show Continuous outer by unfold outer; fun_prop).comp continuous_fst).prodMk
        (cz.comp continuous_snd))).prodMk (continuous_subtype_val.snd.comp continuous_snd)⟩,
      fun x => h _ _ _⟩
  refine ⟨D,k,b,j,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro K hc
    let S := Prod.snd '' K
    have cs : IsCompact S := hc.image continuous_snd
    let U := (univ : Set (Disk (n+1))) ×ˢ S
    have cu : IsCompact U := isCompact_univ.prod cs
    have ca : IsClosed {x : Disk (n+1) × P.X | rim x.1} :=
      (isCompact_iff_compactSpace.mpr (compactWall (n+1))).isClosed.preimage continuous_fst
    refine ⟨univ ×ˢ (Subtype.val ⁻¹' U),
      isCompact_univ.prod (ca.isClosedEmbedding_subtypeVal.isCompact_preimage cu),U,cu,?_⟩
    rintro ⟨x,p⟩ hx
    have hp : p ∈ S := ⟨(x,p),hx,rfl⟩
    rcases split_disk n x with ⟨y,rfl⟩|⟨t,w,rfl⟩
    · exact Or.inr ⟨(y,p),⟨mem_univ _,hp⟩,rfl⟩
    · exact Or.inl ⟨(t,⟨(w.val,p),w.property⟩),⟨mem_univ _,mem_univ _,hp⟩,rfl⟩
  · rintro ⟨t,x⟩ ⟨s,y⟩ e
    change (ray (outer t) (z x),x.val.2) = (ray (outer s) (z y),y.val.2) at e
    obtain ⟨et,ez⟩ := equal.mp (congrArg Prod.fst e)
    have et' : ((t : ℝ)+1)/2 = ((s : ℝ)+1)/2 := congrArg Subtype.val et
    have eq : z x = z y := ez.resolve_left fun a => by
      have ea : ((t : ℝ)+1)/2 = 0 := congrArg Subtype.val a
      linarith [t.property.1]
    have ep := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (show (t : ℝ) = s by linarith))
      (Subtype.ext (Prod.ext (congrArg Subtype.val eq) ep))
  · intro x y e _
    have ep := congrArg Prod.snd e
    exact Prod.ext (inner_inj n (congrArg Prod.fst e)) ep
  · rintro ⟨x,p⟩ ⟨t,y⟩ e
    change (inner n x,p) = (ray (outer t) (z y),y.val.2) at e
    obtain ⟨ex,et⟩ := meet n (x := x) (t := t) (z := z y) (congrArg Prod.fst e)
    exact ⟨y,Prod.ext ex.symm (congrArg Prod.snd e).symm,Prod.ext et.symm rfl⟩
  · exact fun x => Prod.ext (inner_rim n (z x)) rfl
  · intro x
    exact Prod.ext (show ray (outer 1) (z x) = x.val.1 by rw [outer_one,ray_one]) rfl

variable {E R J : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace R] [T2Space R]
  [TopologicalSpace J] [DiscreteTopology J]

structure Cells (j : C(E,R)) (b : C(Disk (n+1) × J,R)) : Prop where
  emb : IsEmbedding j
  cover : ∀ K : Set R, IsCompact K → ∃ S : Set E, IsCompact S ∧
    ∃ T : Set (Disk (n+1) × J), IsCompact T ∧ K ⊆ j '' S ∪ b '' T
  rim_iff : ∀ x, b x ∈ range j ↔ rim x.1
  inj : ∀ x y, b x = b y → ¬rim x.1 → x = y
  extend : ∀ {Z : Type} [TopologicalSpace Z] (l : C(E,Z)) (m : C(Disk (n+1) × J,Z)),
    (∀ x y, b x = j y → m x = l y) →
    ∃ u : C(R,Z), (∀ y, u (j y) = l y) ∧ ∀ x, u (b x) = m x

def morph (j : C(E,R)) (f : C(R,B.Space)) :
    Over (⟨E,f.comp j⟩ : Base B) (⟨R,f⟩ : Base B) := ⟨j,fun _ => rfl⟩

def interpolate (x : Disk (n+1)) (t : I) : Disk (n+1) :=
  fun i => clip ((1-(t : ℝ)) * (x i : ℝ) + t * (pinch n x i : ℝ))

theorem interpolate_zero (x) : interpolate n x 0 = x := by
  funext i
  simp only [interpolate,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,one_mul,zero_mul,add_zero,clipVal]

theorem interpolate_one (x) : interpolate n x 1 = pinch n x := by
  funext i
  simp only [interpolate,show ((1 : I) : ℝ) = 1 from rfl,sub_self,zero_mul,one_mul,zero_add,clipVal]

theorem interpolate_rim (x : Disk (n+1)) (h : rim x) (t) : interpolate n x t = x := by
  funext i
  unfold interpolate
  rw [pinch_rim n h,show (1-(t : ℝ)) * (x i : ℝ) + t * (x i : ℝ) = x i by ring,clipVal]

variable {n}
open Wedges
include w in
theorem comparison {j : C(E,R)} {b : C(Disk (n+1) × J,R)} (c : Cells n j b)
    (f : C(R,B.Space)) :
    ∃ g : C(Disk (n+1) × J,B.Space), Nonempty (M.relative (morph j f) ≅
      M.relative (edge (n+1) (discreteBase B J) g)) := by
  let m : C((Disk (n+1) × J) × I,B.Space) :=
    ⟨fun p => f (b (interpolate n p.1.1 p.2,p.1.2)),by
      apply f.continuous.comp
      apply b.continuous.comp
      refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_fst.snd
      unfold interpolate
      apply (show Continuous clip from continuous_projIcc).comp
      fun_prop⟩
  let l := (⟨fun p : E × I => f (j p.1),
    f.continuous.comp (j.continuous.comp continuous_fst)⟩ : C(E × I,B.Space)).curry
  obtain ⟨u,ul,ur⟩ := c.extend l m.curry (by
    intro x y e
    apply ContinuousMap.ext; intro t
    change f (b (interpolate n x.1 t,x.2)) = f (j y)
    rw [interpolate_rim n x.1 ((c.rim_iff x).mp ⟨y,e.symm⟩) t,Prod.mk.eta,e])
  let F := u.uncurry.comp (⟨Prod.swap,continuous_swap⟩ : C(I × R,R × I))
  let f' : C(R,B.Space) := ⟨fun x => u x 1,u.uncurry.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  have hom : f.Homotopic f' := by
    refine ⟨⟨F,?_,fun _ => rfl⟩⟩
    intro x
    obtain ⟨_,_,_,_,h⟩ := c.cover {x} isCompact_singleton
    change u x 0 = f x
    rcases h (mem_singleton x) with ⟨y,_,rfl⟩|⟨y,_,rfl⟩
    · rw [ul]; rfl
    · rw [ur]
      change f (b (interpolate n y.1 0,y.2)) = _
      rw [interpolate_zero]
  obtain ⟨d⟩ := relativeHomotopy M w j f f' hom
  let P := discreteBase B J
  let g := f'.comp b
  have ge (x : Disk (n+1)) (p : J) : g (x,p) = f (b (pinch n x,p)) := by
    change u (b (x,p)) 1 = _
    rw [ur]
    change f (b (interpolate n x 1,p)) = _
    rw [interpolate_one]
  have thick := disk_thick n P g (by
    intro t z p
    refine (ge _ p).trans (Eq.trans ?_ (ge _ p).symm)
    rw [pinch_outer,pinch_rim n z.property])
  let A := boundary (n+1) P g
  choose a ha using fun x : A.X => (c.rim_iff x.val).mpr x.property
  have ca : Continuous a := c.emb.continuous_iff.mpr
    ((b.continuous.comp continuous_subtype_val).congr fun x => (ha x).symm)
  let v : Over A (⟨E,f'.comp j⟩ : Base B) :=
    ⟨⟨a,ca⟩,fun x => congrArg f' (ha x)⟩
  let k := edge (n+1) P g
  let z : Over (diskBase (n+1) P g) (⟨R,f'⟩ : Base B) := ⟨b,fun _ => rfl⟩
  have sq : Pushout k (morph j f') v z := by
    refine ⟨c.cover,c.emb.injective,fun x y e h => c.inj x y e (mt (c.rim_iff x).mpr h),?_⟩
    intro x y e
    let p : A.X := ⟨x,(c.rim_iff x).mp ⟨y,e.symm⟩⟩
    exact ⟨p,rfl,c.emb.injective ((ha p).trans e)⟩
  obtain ⟨d'⟩ := relative_iso M (fun x => (ha x).symm) sq thick
  exact ⟨g,⟨d ≪≫ d'⟩⟩


open P202.Topology Metric
open P202.Cellular (CWStructure Cell skeleton skeletonLT openCell characteristic
  interiorInclusion boundaryInclusion diskToSkeleton attachingMap oldSkeletonInclusion)
section
variable {W : Type} [TopologicalSpace W] [T2Space W] [CWStructure W]

omit [T2Space W] in
theorem unique_cell {k l : ℕ} {u : Cell W k} {v : Cell W l} {x : W}
    (hu : x ∈ openCell W k u) (hv : x ∈ openCell W l v) :
    (⟨k,u⟩ : Σ m, Cell W m) = ⟨l,v⟩ :=
  (CWStructure.disjoint_interiors (X := W)).elim (mem_univ _) (mem_univ _)
    (fun h => Set.disjoint_left.mp h hu hv)

theorem open_not_old {x : W} {k : ℕ} {u : Cell W k} (h : x ∈ openCell W k u) :
    x ∉ skeletonLT W k := by
  intro hx
  obtain ⟨l,hl,hv⟩ := mem_iUnion₂.mp hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hv
  exact (Nat.ne_of_lt hl) (congrArg Sigma.fst (unique_cell hv h))

theorem cw_cells (n : ℕ) [TopologicalSpace (Cell W (n+1))] [DiscreteTopology (Cell W (n+1))]
    {S U : Set W} (hS : S = skeletonLT W (n+1)) (hU : U = skeletonLT W (n+1+1))
    (closed : IsClosed S) (j : C(S,U)) (hj : ∀ x, (j x).val = x.val) :
    ∃ b : C(Disk (n+1) × Cell W (n+1),U), Cells n j b := by
  subst S U
  let k := n+1
  obtain ⟨e₀,he⟩ := DiskCube.exists_pair_homeomorph k
  let changeDisk : P202Specs.Topology.ClosedDisk k ≃ₜ P202.Cellular.Disk k := {
    toFun x := ⟨x.val,mem_closedBall_zero_iff.mpr x.property⟩
    invFun x := ⟨x.val,mem_closedBall_zero_iff.mp x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e := e₀.trans changeDisk
  have he' (x : Disk k) : rim x ↔ ‖(e x).val‖ = 1 := he x
  let d := diskToSkeleton W CWStructure.boundary_lands k
  let b : C(Disk k × Cell W k,skeletonLT W (k+1)) :=
    ⟨fun x => d x.2 (e x.1),continuous_prod_of_discrete_right.mpr fun c =>
      ((characteristic W k c).continuous.comp e.continuous).subtype_mk _⟩
  have emb : IsEmbedding j := by
    apply IsEmbedding.of_comp j.continuous continuous_subtype_val
    rw [show Subtype.val ∘ j = Subtype.val from funext hj]
    exact IsEmbedding.subtypeVal
  have old (x : skeletonLT W (k+1)) : x ∈ range j ↔ x.val ∈ skeletonLT W k := by
    constructor
    · rintro ⟨y,rfl⟩
      rw [hj]; exact y.property
    · exact fun h => ⟨⟨x.val,h⟩,Subtype.ext (hj _)⟩
  have int (x : Disk k) (hx : ¬rim x) :
      ∃ y : P202.Cellular.OpenDisk k, interiorInclusion k y = e x := by
    have h := mem_closedBall_zero_iff.mp (e x).property
    exact ⟨⟨(e x).val,mem_ball_zero_iff.mpr (lt_of_le_of_ne h (mt (he' x).mpr hx))⟩,rfl⟩
  have op (x : Disk k × Cell W k) (hx : ¬rim x.1) : (b x).val ∈ openCell W k x.2 := by
    obtain ⟨y,hy⟩ := int x.1 hx
    exact ⟨y,congrArg (characteristic W k x.2) hy⟩
  have rimEq (x : Disk k × Cell W k) : b x ∈ range j ↔ rim x.1 := by
    rw [old]
    constructor
    · exact fun h => by_contra fun hn => open_not_old (op x hn) h
    · intro h
      let y : P202.Cellular.Sphere k := ⟨(e x.1).val,mem_sphere_zero_iff_norm.mpr ((he' _).mp h)⟩
      exact CWStructure.boundary_lands k x.2 (mem_univ y)
  refine ⟨b,emb,?_,rimEq,?_,?_⟩
  · intro K hc
    let := isCompact_iff_compactSpace.mp hc
    let p : C(K,W) := ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    obtain ⟨A,ha,hp⟩ := compactImageFiniteSupport p
    have fin : (A.cells k).Finite := by
      have inj : Function.Injective (Sigma.mk k : Cell W k → Σ l, Cell W l) :=
        fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
      have hfin := Set.Finite.preimage (f := Sigma.mk k) inj.injOn ha
      exact hfin
    let S : Set (skeletonLT W k) := Subtype.val ⁻¹' (Subtype.val '' K)
    have cs : IsCompact S :=
      closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.image continuous_subtype_val)
    refine ⟨S,cs,univ ×ˢ A.cells k,isCompact_univ.prod fin.isCompact,?_⟩
    intro x hx
    by_cases h : x ∈ range j
    · obtain ⟨y,rfl⟩ := h
      exact Or.inl ⟨y,⟨j y,hx,hj y⟩,rfl⟩
    obtain ⟨l,c,hc'⟩ := mem_iUnion₂.mp (hp (mem_range_self (⟨x,hx⟩ : K)))
    change x.val ∈ openCell W l c.val at hc'
    obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp x.property
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx'
    have el : l = m := congrArg Sigma.fst (unique_cell hc' hv)
    have hl : l = k := by
      by_contra hn
      apply h
      exact (old x).mpr (mem_iUnion₂.mpr ⟨l,by omega,mem_iUnion.mpr ⟨c.val,hc'⟩⟩)
    subst hl
    obtain ⟨y,hy⟩ := hc'
    refine Or.inr ⟨(e.symm (interiorInclusion k y),c.val),⟨mem_univ _,c.property⟩,?_⟩
    change d c.val (e (e.symm _)) = x
    rw [e.apply_symm_apply]
    exact Subtype.ext hy
  · rintro ⟨x,c⟩ ⟨y,v⟩ h hx
    have hy : ¬rim y := fun a => hx ((rimEq _).mp (h.symm ▸ (rimEq (y,v)).mpr a))
    have eq := op (x,c) hx
    rw [h] at eq
    have ec : c = v := eq_of_heq (Sigma.mk.inj (unique_cell eq (op (y,v) hy))).2
    subst v
    obtain ⟨w,hw⟩ := int x hx
    obtain ⟨u,hu⟩ := int y hy
    have ew : w = u := (CWStructure.interior_embedding k c).injective
      ((congrArg (characteristic W k c) hw).trans
        ((congrArg Subtype.val h).trans (congrArg (characteristic W k c) hu).symm))
    subst u
    exact Prod.ext (e.injective (hw.symm.trans hu)) rfl
  · intro Z _ l m agree
    let g := fun c : Cell W k =>
      (⟨fun x => m (e.symm x,c),m.continuous.comp (e.symm.continuous.prodMk continuous_const)⟩ :
        C(P202.Cellular.Disk k,Z))
    obtain ⟨u,⟨ul,ur⟩,_⟩ := attachmentPushout k l g (by
      intro c z
      apply agree (e.symm (boundaryInclusion k z),c) (attachingMap k c z)
      change d c (e (e.symm _)) = _
      rw [e.apply_symm_apply]
      exact Subtype.ext (hj (attachingMap k c z)).symm)
    refine ⟨u,fun y => (congrArg u (show j y = oldSkeletonInclusion W k y from
      Subtype.ext (hj y))).trans (ul y),?_⟩
    rintro ⟨x,c⟩
    change u (diskToSkeleton W CWStructure.boundary_lands k c (e x)) = _
    rw [ur]
    change m (e.symm (e x),c) = _
    rw [e.symm_apply_apply]
end

include w in
theorem layer_excision (n : ℕ) : LayerExcision M a n := by
  let W := a.val.base.X
  let : TopologicalSpace (Cell W (n+1)) := inferInstanceAs (TopologicalSpace (CellIndex a n))
  let : DiscreteTopology (Cell W (n+1)) := inferInstanceAs (DiscreteTopology (CellIndex a n))
  let j : C(skeleton W n,skeleton W ↑(n+1 : ℕ)) :=
    ((layers a.val.base).step (i := ⟨n⟩) (j := ⟨n+1⟩) (Nat.le_succ n)).g
  obtain ⟨b,c⟩ := cw_cells n (skeletonIndexing (X := W) n) (skeletonIndexing (X := W) (n+1))
    (skeletonClosed a.val.base n) j (fun _ => rfl)
  exact comparison M w c (layer a.val.base ⟨n+1⟩).f

end Attachment
end SkeletalLift

theorem persistent_skeletal_lift : persistent_skeletal_lift_spec := by
  intro B F M w inst G x hx a p hp Y b π hb hπ
  exact SkeletalLift.lift_of_excision M a F w p hp Y b π hπ
    (SkeletalLift.Attachment.layer_excision M a w)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

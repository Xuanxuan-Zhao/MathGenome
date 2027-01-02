import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomCubeSuspension
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open Topology TopologicalSpace Set
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Cube
open ThomTowerSpec

variable {d : ℕ}
abbrev Wall (d : ℕ) := {z : Disk d // rim z}

instance compactWall : CompactSpace (Wall d) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {z : Disk d | ∃ a, z a = 0 ∨ z a = 1}
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

def coord (x : I) : ℝ := 2*x.val - 1

theorem bound (x : I) : |coord x| ≤ 1 := by
  unfold coord
  exact abs_le.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩

theorem extreme (x : I) : |coord x| = 1 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    rcases le_total 0 (coord x) with l|l
    · rw [abs_of_nonneg l] at h
      right
      apply Subtype.ext
      change x.val = 1
      unfold coord at h
      linarith
    · rw [abs_of_nonpos l] at h
      left
      apply Subtype.ext
      change x.val = 0
      unfold coord at h
      linarith
  rintro (rfl|rfl) <;> norm_num [coord]

def radial (a : ℝ) (x : Disk d) (h : ∀ i, |a * coord (x i)| ≤ 1) : Disk d :=
  fun i => ⟨(1+a * coord (x i))/2,by
    obtain ⟨hl,hu⟩ := abs_le.mp (h i)
    constructor <;> linarith⟩

theorem radial_spec (a : ℝ) (x : Disk d) (h) (i) :
    coord (radial a x h i) = a * coord (x i) := by
  simp only [radial,coord]
  ring

theorem coord_inj {x y : I} (h : coord x = coord y) : x = y := by
  apply Subtype.ext
  unfold coord at h
  linarith

def shrink (t : I) (x : Disk d) : Disk d :=
  radial ((1+t.val)/2) x fun i => by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (1+t.val)/2 by linarith [t.property.1])]
    exact (mul_le_of_le_one_right (by linarith [t.property.1]) (bound _)).trans (by linarith [t.property.2])

theorem continuous_shrink : Continuous (fun z : I × Disk d => shrink z.1 z.2) := by
  unfold shrink radial coord
  fun_prop

theorem shrink_inj (t : I) {x y : Disk d} (h : shrink t x = shrink t y) : x = y := by
  funext i
  have e := congrArg coord (congrFun h i)
  unfold shrink at e
  rw [radial_spec,radial_spec] at e
  exact coord_inj (mul_left_cancel₀ (by linarith [t.property.1] : (1+t.val)/2 ≠ 0) e)

theorem shrink_bound (t : I) (x : Disk d) (i) :
    |coord (shrink t x i)| ≤ (1+t.val)/2 := by
  unfold shrink
  rw [radial_spec,abs_mul,abs_of_nonneg (show 0 ≤ (1+t.val)/2 by linarith [t.property.1])]
  exact mul_le_of_le_one_right (by linarith [t.property.1]) (bound _)

theorem shrink_le (t u : I) (x : Disk d) (y : Wall d)
    (h : shrink t x = shrink u y.val) : u ≤ t := by
  obtain ⟨i,hi⟩ := y.property
  have e := shrink_bound t x i
  rw [h,shrink,radial_spec,abs_mul,(extreme _).mpr hi,
    abs_of_nonneg (show 0 ≤ (1+u.val)/2 by linarith [u.property.1])] at e
  change u.val ≤ t.val
  linarith

theorem shrink_rim (t : I) (x : Disk d) (h : rim (shrink t x)) : t = 1 := by
  obtain ⟨i,hi⟩ := h
  have e := shrink_bound t x i
  rw [(extreme _).mpr hi] at e
  apply Subtype.ext
  change t.val = 1
  linarith [t.property.2]

theorem shrink_one (x : Disk d) : shrink 1 x = x := by
  funext i
  apply coord_inj
  rw [shrink,radial_spec]
  norm_num

abbrev Pieces (d : ℕ) := Disk d ⊕ (I × Wall d)
def join : Pieces d → Disk d := Sum.elim (shrink 0) (fun p => shrink p.1 p.2.val)

theorem join_cont : Continuous (join (d := d)) := continuous_sum_dom.mpr
  ⟨continuous_shrink.comp (continuous_const.prodMk continuous_id),
    continuous_shrink.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

theorem join_onto : Function.Surjective (join (d := d)) := by
  intro x
  by_cases h : ∀ i, |coord (x i)| ≤ 1/2
  · have k (i) : |2 * coord (x i)| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [h i]
    refine ⟨.inl (radial 2 x k),?_⟩
    change shrink 0 (radial 2 x k) = x
    funext i
    apply coord_inj
    rw [shrink,radial_spec,radial_spec]
    norm_num
    ring
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => |coord (x k)|) ⟨i,Finset.mem_univ _⟩
  let m := |coord (x j)|
  have hl : 1/2 < m := hi.trans_le (hj i (Finset.mem_univ _))
  have hm : 0 < m := by linarith
  let t : I := ⟨2*m-1,by constructor <;> linarith [show m ≤ 1 from bound _]⟩
  have k (l) : |m⁻¹ * coord (x l)| ≤ 1 := by
    rw [abs_mul,abs_inv,abs_of_pos hm,inv_mul_le_iff₀ hm,mul_one]
    exact hj l (Finset.mem_univ _)
  have b : rim (radial m⁻¹ x k) := by
    refine ⟨j,(extreme _).mp ?_⟩
    rw [radial_spec,abs_mul,abs_inv,abs_of_pos hm]
    exact inv_mul_cancel₀ hm.ne'
  refine ⟨.inr (t,⟨_,b⟩),?_⟩
  change shrink t (radial m⁻¹ x k) = x
  funext l
  apply coord_inj
  rw [shrink,radial_spec,radial_spec,show (1+t.val)/2 = m by dsimp [t]; ring,
    mul_inv_cancel_left₀ hm.ne']

variable {Z U V : Type} [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]

theorem prodQ [LocallyCompactSpace Z] {f : U → V} (q : IsQuotientMap f) :
    IsQuotientMap (Prod.map (id : Z → Z) f) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen (fun s => ?_),?_⟩
  · constructor
    · intro h
      exact isOpen_iff_continuous_mem.mpr
        (q.continuous_lift_prod_right (isOpen_iff_continuous_mem.mp h))
    · exact fun h => h.preimage (continuous_fst.prodMk (q.continuous.comp continuous_snd))
  · rintro ⟨z,y⟩
    obtain ⟨x,rfl⟩ := q.surjective y
    exact ⟨(z,x),rfl⟩

open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {X Y W : BasedSpace.{0}}

/-- A quotient presentation with the parameter boundary and the basepoint section collapsed. -/
structure Chart (bad : Z → Prop) (m : Z → X → Y) : Prop where
  quotient : IsQuotientMap (fun p : Z × X => m p.1 p.2)
  base : ∀ z x, m z x = Y.point ↔ bad z ∨ x = X.point
  inj : ∀ z w x y, m z x = m w y → m z x ≠ Y.point → z = w ∧ x = y

variable {bad : Z → Prop} {m : Z → X → Y}

theorem Chart.surj (h : Chart bad m) (y : Y) : ∃ z x, m z x = y := by
  obtain ⟨⟨z,x⟩,e⟩ := h.quotient.surjective y
  exact ⟨z,x,e⟩

theorem Chart.lift {T : Type} [TopologicalSpace T] (h : Chart bad m)
    (f : Z → X → T) (c : Continuous (fun p : Z × X => f p.1 p.2)) (b : T)
    (e : ∀ z x, bad z ∨ x = X.point → f z x = b) :
    ∃ g : C(Y,T), (∀ z x, g (m z x) = f z x) ∧ g Y.point = b := by
  let a : C(Z × X,Y) := ⟨_,h.quotient.continuous⟩
  let k : C(Z × X,T) := ⟨_,c⟩
  have q : IsQuotientMap a := h.quotient
  have eq : Function.FactorsThrough k a := by
    rintro ⟨z,x⟩ ⟨w,y⟩ he
    change m z x = m w y at he
    by_cases hp : m z x = Y.point
    · exact (e z x ((h.base _ _).mp hp)).trans
        (e w y ((h.base _ _).mp (he.symm.trans hp))).symm
    obtain ⟨rfl,rfl⟩ := h.inj _ _ _ _ he hp
    rfl
  let g := q.lift k eq
  have l (z x) : g (m z x) = f z x := DFunLike.congr_fun (q.lift_comp k eq) (z,x)
  obtain ⟨z,x,hx⟩ := h.surj Y.point
  exact ⟨g,l,(congrArg g hx.symm).trans ((l z x).trans (e z x ((h.base _ _).mp hx)))⟩

theorem susp_base (t : I) (x : X) :
    suspMk X t x = (suspension X).point ↔ (t = 0 ∨ t = 1) ∨ x = X.point := by
  constructor
  · intro e
    rcases (eq_collapse (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)
      (t,x) (0,X.point)).mp e with h|h
    · exact .inl (.inl (Prod.mk.inj h).1)
    exact or_assoc.mpr h.1
  exact fun h => suspMk_eq_point (or_assoc.mp h)

theorem susp_inj {t u : I} {x y : X} (e : suspMk X t x = suspMk X u y)
    (p : suspMk X t x ≠ (suspension X).point) : t = u ∧ x = y := by
  rcases (eq_collapse (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)
    (t,x) (u,y)).mp e with h|h
  · exact Prod.mk.inj h
  exact (p (suspMk_eq_point h.1)).elim

theorem suspQ (X : BasedSpace.{0}) : IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) :=
  isQuotientMap_quot_mk

theorem Chart.suspend [LocallyCompactSpace Z] (h : Chart bad m)
    (f : Z → BasedMap X Y) (hf : ∀ z x, f z x = m z x) :
    Chart bad (X := suspension X) (Y := suspension Y) (fun z x => suspMap (f z) x) := by
  have e z t x : suspMap (f z) (suspMk _ t x) = suspMk _ t (m z x) :=
    congrArg (suspMk _ t) (hf z x)
  constructor
  · let w : Z × I × X ≃ₜ I × Z × X := Homeomorph.prodAssoc _ _ _ |>.symm |>.trans
      ((Homeomorph.prodComm _ _).prodCongr (.refl _) |>.trans (Homeomorph.prodAssoc _ _ _))
    apply (prodQ (Z := Z) (suspQ X)).of_comp_iff.mp
    have eq : (fun p : Z × suspension X => suspMap (f p.1) p.2) ∘ Prod.map id
        (fun p : I × X => suspMk X p.1 p.2) =
        (fun p : I × Y => suspMk Y p.1 p.2) ∘ Prod.map id
          (fun p : Z × X => m p.1 p.2) ∘ w := by
      funext p
      exact e _ _ _
    rw [eq]
    exact (suspQ Y).comp ((prodQ h.quotient).comp w.isQuotientMap)
  · intro z x
    refine Quot.inductionOn x fun ⟨t,y⟩ => ?_
    change suspMap (f z) (suspMk X t y) = _ ↔ bad z ∨ suspMk X t y = _
    rw [e,susp_base,susp_base,h.base]
    tauto
  intro z w x y
  refine Quot.inductionOn x fun ⟨t,u⟩ => Quot.inductionOn y fun ⟨s,v⟩ => ?_
  change suspMap (f z) (suspMk X t u) = suspMap (f w) (suspMk X s v) →
    suspMap (f z) (suspMk X t u) ≠ _ → _
  rw [e,e]
  intro eq hp
  obtain ⟨rfl,l⟩ := susp_inj eq hp
  obtain ⟨rfl,rfl⟩ := h.inj _ _ _ _ l (fun a => hp (suspMk_eq_point (.inr (.inr a))))
  exact ⟨rfl,rfl⟩

def splitDisk (d : ℕ) : Disk (d+1) ≃ₜ I × Disk d :=
  { (Fin.consEquiv (fun _ : Fin (d+1) => I)).symm with
    continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
    continuous_invFun := Continuous.finCons (A := fun _ : Fin (d+1) => I)
      continuous_fst continuous_snd }

theorem rim_split (z : Disk (d+1)) : rim z ↔
    ((splitDisk d z).1 = 0 ∨ (splitDisk d z).1 = 1) ∨ rim (splitDisk d z).2 := by
  change rim z ↔ (z 0 = 0 ∨ z 0 = 1) ∨ rim (fun i : Fin d => z i.succ)
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => exact .inl h
    | succ j => exact .inr ⟨j,h⟩
  rintro (h|⟨i,h⟩)
  · exact ⟨0,h⟩
  · exact ⟨i.succ,h⟩

theorem Chart.next {m : Disk d → X → Y} (h : Chart rim m) :
    Chart (@rim (d+1)) (X := X) (Y := suspension Y)
      (fun z x => suspMk Y (splitDisk d z).1 (m (splitDisk d z).2 x)) := by
  constructor
  · let w := ((splitDisk d).prodCongr (Homeomorph.refl X)).trans (Homeomorph.prodAssoc _ _ _)
    exact (suspQ Y).comp ((prodQ h.quotient).comp w.isQuotientMap)
  · intro z x
    rw [susp_base,h.base,rim_split]
    tauto
  intro z w x y eq hp
  obtain ⟨a,b⟩ := susp_inj eq hp
  obtain ⟨c,e⟩ := h.inj _ _ _ _ b (fun k => hp (suspMk_eq_point (.inr (.inr k))))
  exact ⟨(splitDisk d).injective (Prod.ext a c),e⟩

abbrev iter (E : ConvenientSpectrum.{0}) (d : ℕ) := suspensionFunctor.obj^[d] E

structure Display (E F : ConvenientSpectrum.{0}) (d : ℕ) where
  m : ∀ n, Disk d → E.obj.stage n → F.obj.stage n
  chart : ∀ n, Chart rim (m n)
  step : ∀ n t z x, F.obj.structureMap n (suspMk _ t (m n z x)) =
    m (n+1) z (E.obj.structureMap n (suspMk _ t x))

theorem display (E : ConvenientSpectrum.{0}) (d : ℕ) : Nonempty (Display E (iter E d) d) := by
  induction d with
  | zero =>
    change Nonempty (Display E E 0)
    refine ⟨⟨fun _ _ x => x,fun n => ?_,fun _ _ _ _ => rfl⟩⟩
    refine ⟨isOpenMap_snd.isQuotientMap continuous_snd (fun x => ⟨(0,x),rfl⟩),?_,?_⟩
    · exact fun _ _ => ⟨Or.inr,fun h => h.elim (fun k => Fin.elim0 k.choose) id⟩
    · exact fun _ _ _ _ e _ => ⟨Subsingleton.elim _ _,e⟩
  | succ d ih =>
    obtain ⟨a⟩ := ih
    rw [iter,Function.iterate_succ_apply']
    refine ⟨⟨fun n z x => suspMk _ (splitDisk d z).1 (a.m n (splitDisk d z).2 x),
      fun n => (a.chart n).next,?_⟩⟩
    intro n t z x
    exact (suspendedSpectrum_structure_mk (iter E d).obj n t (splitDisk d z).1
      (a.m n (splitDisk d z).2 x)).trans
      (congrArg (suspMk _ (splitDisk d z).1) (a.step n t _ _))
end IndexGeometry.TOP05.ThomFunctor.Cube

namespace IndexGeometry.TOP05.ThomFunctor.Cube
open ThomTowerSpec BottSpaceSpec ThomFunctorSpec
variable {d : ℕ} {X Y W T : BasedSpace.{0}}
variable {Z : Type} [TopologicalSpace Z]

theorem changeChart {X' Y' : BasedSpace.{0}} {m : Z → BasedMap X Y}
    {m' : Z → BasedMap X' Y'} (a : X = X') (b : Y = Y') (e : ∀ z, HEq (m z) (m' z))
    (h : Chart (fun _ => False) (fun z x => m' z x)) :
    Chart (fun _ => False) (fun z x => m z x) := by
  subst X' Y'
  cases show m = m' from funext fun z => eq_of_heq (e z)
  exact h

variable {B : BU} (M : Realization B) (Q : Base B)

/-- The strict slice maps give the quotient coordinates in every degree. -/
theorem parameterChart [T2Space Z] [CompactSpace Z] (z₀ : Z) (n : ℕ) :
    Chart (fun _ => False) (fun z x => (M.map (slice Q Z z)).hom.level n x) := by
  let D := parameter Q Z
  obtain ⟨r,parity⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  choose m hm using fun z => M.formula (slice Q Z z) r
  obtain ⟨a,q,pt,eq,inj⟩ := parameterQuotient Q M.A r Z z₀
  have e (z x) : m z x = a (z,x) := by
    rcases levelCases x with rfl|⟨u,y,h,rfl⟩
    · exact (m z).point_eq.trans (pt z).symm
    obtain ⟨k,l⟩ := (hm z).2.2 u y h
    exact l.trans (eq z u y h).symm
  have c : Chart (fun _ => False) (fun z x => m z x) := by
    simp_rw [e]
    refine ⟨q,?_,?_⟩
    · intro z x
      rw [← pt z,inj]
      simp
    intro z w x y h hp
    exact (inj _ _ _ _).mp h |>.resolve_right fun k => hp (k.1 ▸ pt z)
  rcases parity with h|h
  · rw [h]
    exact changeChart ((M.obj Q).stages r).1 ((M.obj D).stages r).1
      (fun z => (hm z).1) c
  · rw [h]
    exact changeChart ((M.obj Q).stages r).2.1 ((M.obj D).stages r).2.1
      (fun z => (hm z).2.1) (c.suspend m fun _ _ => rfl)

variable {a : Disk d → BasedMap X Y} {b : Wall d → BasedMap X W}
  {f : BasedMap W Y} {m : Disk d → X → T}

/-- Send the disk into the inner half and the cone cylinder into the collar. -/
theorem forward (ha : Chart (fun _ => False) (fun z x => a z x))
    (hb : Chart (fun _ => False) (fun z x => b z x))
    (e : ∀ z x, f (b z x) = a z.val x) (h : Chart rim m) :
    ∃ g : BasedMap (mappingCone f) T,
      (∀ z x, g (coneInclusion f (a z x)) = m (shrink 0 z) x) ∧
      ∀ t z x, g (coneCylinder f (t,b z x)) = m (shrink t z.val) x := by
  obtain ⟨u,hu,pu⟩ := ha.lift (fun z x => m (shrink 0 z) x)
    (h.quotient.continuous.comp ((continuous_shrink.comp
      (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)) T.point
    (fun z x hx => (h.base _ _).mpr (.inr (hx.resolve_left id)))
  let q : C(I × Wall d × X,I × W) :=
    ⟨_,(prodQ (Z := I) hb.quotient).continuous⟩
  have qq : IsQuotientMap q := prodQ hb.quotient
  let v : C(I × Wall d × X,T) := ⟨fun p => m (shrink p.1 p.2.1.val) p.2.2,
    h.quotient.continuous.comp ((continuous_shrink.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd.fst))).prodMk continuous_snd.snd)⟩
  have fac : Function.FactorsThrough v q := by
    rintro ⟨t,z,x⟩ ⟨s,w,y⟩ he
    obtain ⟨rfl,l⟩ := Prod.mk.inj (show (t,b z x) = (s,b w y) from he)
    by_cases p : b z x = W.point
    · exact ((h.base _ _).mpr (.inr (((hb.base _ _).mp p).resolve_left id))).trans
        ((h.base _ _).mpr (.inr (((hb.base _ _).mp (l.symm.trans p)).resolve_left id))).symm
    obtain ⟨rfl,rfl⟩ := hb.inj _ _ _ _ l p
    rfl
  let w := qq.lift v fac
  have hw (t z x) : w (t,b z x) = m (shrink t z.val) x :=
    DFunLike.congr_fun (qq.lift_comp v fac) (t,z,x)
  let c := Sum.elim (⇑u) (⇑w)
  have rel : ∀ i j, coneRel f i j → c i = c j := by
    intro i j r
    cases r with
    | bottom y =>
      obtain ⟨z,x,rfl⟩ := hb.surj y
      change w (0,b z x) = u (f (b z x))
      rw [hw,e,hu]
    | top y =>
      obtain ⟨z,x,rfl⟩ := hb.surj y
      change w (1,b z x) = u Y.point
      rw [hw,shrink_one,pu]
      exact (h.base _ _).mpr (.inl z.property)
    | base t =>
      obtain ⟨z,x,hx⟩ := hb.surj W.point
      change w (t,W.point) = u Y.point
      rw [← hx,hw,pu]
      exact (h.base _ _).mpr (.inr (((hb.base _ _).mp hx).resolve_left id))
  exact ⟨⟨⟨Quot.lift c rel, continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨u.continuous,w.continuous⟩)⟩,pu⟩,hu,hw⟩

/-- The proper map from the compact pieces stays quotient after taking the
product with X. Descend the two inclusions first along this map, then along
the suspension chart, which collapses the rim and the point section. -/
theorem reverseMap (ha : Chart (fun _ => False) (fun z x => a z x))
    (hb : Chart (fun _ => False) (fun z x => b z x))
    (e : ∀ z x, f (b z x) = a z.val x) (h : Chart rim m) :
    ∃ g : C(T,mappingCone f),
      (∀ z x, g (m (shrink 0 z) x) = coneInclusion f (a z x)) ∧
      ∀ t z x, g (m (shrink t z.val) x) = coneCylinder f (t,b z x) := by
  let j : Pieces d × X → Disk d × X := Prod.map join id
  have q : IsQuotientMap j := by
    have hp : IsProperMap j := join_cont.isProperMap.prodMap isProperMap_id
    apply hp.isClosedMap.isQuotientMap hp.continuous
    rintro ⟨z,x⟩
    obtain ⟨w,rfl⟩ := join_onto z
    exact ⟨(w,x),rfl⟩
  let c : C(Pieces d × X,mappingCone f) := ⟨fun p => Sum.elim
    (fun z => coneInclusion f (a z p.2))
    (fun y : I × Wall d => coneCylinder f (y.1,b y.2 p.2)) p.1,by
      apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
      apply continuous_sum_dom.mpr
      exact ⟨(coneInclusion f).hom.continuous.comp ha.quotient.continuous,
        (coneCylinder f).continuous.comp (continuous_fst.fst.prodMk
          (hb.quotient.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩⟩
  have overlap (z : Disk d) (t : I) (w : Wall d) (x : X)
      (l : shrink 0 z = shrink t w.val) :
      coneInclusion f (a z x) = coneCylinder f (t,b w x) := by
    have ht : t = 0 := le_antisymm (shrink_le _ _ _ w l) t.property.1
    subst t
    rw [shrink_inj _ l,coneCylinder_zero,e]
  have fac : Function.FactorsThrough c j := by
    rintro ⟨z,x⟩ ⟨w,y⟩ l
    obtain ⟨k,rfl⟩ := Prod.mk.inj (show (join z,x) = (join w,y) from l)
    rcases z with z|⟨t,z⟩ <;> rcases w with w|⟨s,w⟩
    · cases shrink_inj 0 (x := z) (y := w) k
      rfl
    · exact overlap z s w x k
    · exact (overlap w t z x k.symm).symm
    have ht : t = s := le_antisymm (shrink_le s t w.val z k.symm) (shrink_le t s z.val w k)
    subst s
    cases show z = w from Subtype.ext (shrink_inj t k)
    rfl
  have q' : IsQuotientMap (⟨j,q.continuous⟩ : C(Pieces d × X,Disk d × X)) := q
  let u := q'.lift c fac
  have l (z x) : u (shrink 0 z,x) = coneInclusion f (a z x) :=
    DFunLike.congr_fun (q'.lift_comp c fac) ((Sum.inl z : Pieces d),x)
  have r (t z x) : u (shrink t z.val,x) = coneCylinder f (t,b z x) :=
    DFunLike.congr_fun (q'.lift_comp c fac) ((Sum.inr (t,z) : Pieces d),x)
  have base (z x) (hz : rim z ∨ x = X.point) : u (z,x) = (mappingCone f).point := by
    rcases hz with hz|rfl
    · exact (congrArg (fun y => u (y,x)) (shrink_one z).symm).trans
        ((r 1 ⟨z,hz⟩ x).trans (coneCylinder_one _ _))
    obtain ⟨w,rfl⟩ := join_onto z
    rcases w with z|⟨t,z⟩
    · exact (l z _).trans ((congrArg (coneInclusion f) (a z).point_eq).trans
        (coneInclusion f).point_eq)
    exact (r t z _).trans ((congrArg (fun y => coneCylinder f (t,y)) (b z).point_eq).trans
      (coneCylinder_point _ _))
  obtain ⟨g,hg,_⟩ := h.lift (fun z x => u (z,x)) u.continuous _ base
  exact ⟨g,fun z x => (hg _ _).trans (l z x),fun t z x => (hg _ _).trans (r t z x)⟩

theorem compareLevel (ha : Chart (fun _ => False) (fun z x => a z x))
    (hb : Chart (fun _ => False) (fun z x => b z x))
    (e : ∀ z x, f (b z x) = a z.val x) (h : Chart rim m) :
    ∃ g : BasedMap (mappingCone f) T,
      (∀ z x, g (coneInclusion f (a z x)) = m (shrink 0 z) x) ∧
      (∀ t (z : Wall d) x, g (coneCylinder f (t,b z x)) = m (shrink t z.val) x) ∧
      ∃ l : mappingCone f ≃ₜ T, ∀ x, l x = g x := by
  obtain ⟨g,gl,gr⟩ := forward ha hb e h
  obtain ⟨k,kl,kr⟩ := reverseMap ha hb e h
  refine ⟨g,gl,gr,⟨⟨g,k,?_,?_⟩,g.hom.continuous,k.continuous⟩,fun _ => rfl⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro (y|⟨t,y⟩)
    · obtain ⟨z,u,rfl⟩ := ha.surj y
      exact (congrArg k (gl z u)).trans (kl z u)
    obtain ⟨z,u,rfl⟩ := hb.surj y
    exact (congrArg k (gr t z u)).trans (kr t z u)
  · intro y
    obtain ⟨z,x,rfl⟩ := h.surj y
    obtain ⟨w,rfl⟩ := join_onto z
    rcases w with z|⟨t,z⟩
    · exact (congrArg g (kl z x)).trans (gl z x)
    exact (congrArg g (kr t z x)).trans (gr t z x)

/-- The cone structure maps preserve the collar parameter. The display step
moves the structure coordinate past all the cubical coordinates. -/
theorem compareSpectrum {E A C F : ConvenientSpectrum.{0}}
    (a : Disk d → (E ⟶ A)) (b : Wall d → (E ⟶ C)) (f : C ⟶ A)
    (ha : ∀ n, Chart (fun _ => False) (fun z x => (a z).hom.level n x))
    (hb : ∀ n, Chart (fun _ => False) (fun z x => (b z).hom.level n x))
    (e : ∀ z, b z ≫ f = a z.val) (h : Display E F d) :
    ∃ g : mappingCofiber f.hom ⟶ F.obj, ∀ n,
      ∃ l : mappingCone (f.hom.level n) ≃ₜ F.obj.stage n, ∀ x, l x = g.level n x := by
  have eq (n z x) : f.hom.level n ((b z).hom.level n x) = (a z.val).hom.level n x :=
    congrArg (fun k : E ⟶ A => k.hom.level n x) (e z)
  choose g gl gr gh using fun n => compareLevel (a := fun z => (a z).hom.level n)
    (b := fun z => (b z).hom.level n) (f := f.hom.level n) (ha n) (hb n) (eq n) (h.chart n)
  refine ⟨⟨g,?_⟩,gh⟩
  intro n t x
  refine Quot.inductionOn x ?_
  rintro (y|⟨s,y⟩)
  · obtain ⟨z,u,rfl⟩ := (ha n).surj y
    change g (n+1) (coneInclusion _ (A.obj.structureMap n
      (suspMk _ t ((a z).hom.level n u)))) =
      F.obj.structureMap n (suspMk _ t (g n (coneInclusion _ ((a z).hom.level n u))))
    rw [← (a z).hom.commute,gl,gl,h.step]
  obtain ⟨z,u,rfl⟩ := (hb n).surj y
  change g (n+1) (coneCylinder _ (s,C.obj.structureMap n
    (suspMk _ t ((b z).hom.level n u)))) =
    F.obj.structureMap n (suspMk _ t (g n (coneCylinder _ (s,(b z).hom.level n u))))
  rw [← (b z).hom.commute,gr,gr,h.step]

theorem chartPost {a : Z → BasedMap X Y}
    (ha : Chart (fun _ => False) (fun z x => a z x))
    (u : BasedMap Y W) (v : BasedMap W Y)
    (l : ∀ y, v (u y) = y) (r : ∀ w, u (v w) = w) :
    Chart (fun _ => False) (fun z x => u (a z x)) := by
  let e : Y ≃ₜ W := ⟨⟨u,v,l,r⟩,u.hom.continuous,v.hom.continuous⟩
  refine ⟨e.isQuotientMap.comp ha.quotient,?_,?_⟩
  · intro z x
    rw [← u.point_eq, (show Function.Injective u from e.injective).eq_iff,ha.base]
  intro z w x y h p
  exact ha.inj _ _ _ _ (e.injective h) (fun k => p ((congrArg u k).trans u.point_eq))

abbrev bd (Q : Base B) (d : ℕ) := boundary d Q (Q.f.comp .snd)

def wallIn (d : ℕ) : Over (parameter Q (Wall d)) (bd Q d) :=
  ⟨⟨fun p => ⟨(p.1.val,p.2),p.1.property⟩,
    (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _⟩,fun _ => rfl⟩

def wallOut (d : ℕ) : Over (bd Q d) (parameter Q (Wall d)) :=
  ⟨⟨fun p => (⟨p.val.1,p.property⟩,p.val.2),
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd⟩,fun _ => rfl⟩

theorem wallChart (w : Wall d) (n : ℕ) :
    Chart (fun _ => False) (fun z x =>
      (M.map ((slice Q (Wall d) z).thenMap (wallIn Q d))).hom.level n x) := by
  have l : M.map (wallIn Q d) ≫ M.map (wallOut Q d) = 𝟙 _ := by
    rw [← M.compose,show (wallIn Q d).thenMap (wallOut Q d) = Over.id _ from
      overExt (fun _ => rfl), M.identity]
  have r : M.map (wallOut Q d) ≫ M.map (wallIn Q d) = 𝟙 _ := by
    rw [← M.compose,show (wallOut Q d).thenMap (wallIn Q d) = Over.id _ from
      overExt (fun _ => rfl), M.identity]
  simp_rw [M.compose]
  exact chartPost (a := fun z => (M.map (slice Q (Wall d) z)).hom.level n)
    (parameterChart M Q w n) ((M.map (wallIn Q d)).hom.level n)
    ((M.map (wallOut Q d)).hom.level n)
    (fun y => congrArg (fun k : (M.obj (parameter Q (Wall d))).E ⟶
      (M.obj (parameter Q (Wall d))).E => k.hom.level n y) l)
    (fun y => congrArg (fun k : (M.obj (bd Q d)).E ⟶ (M.obj (bd Q d)).E =>
      k.hom.level n y) r)

theorem positive (w : Wall d) :
    Nonempty (M.relative (edge d Q (Q.f.comp .snd)) ≅ L.obj (iter (M.obj Q).E d)) := by
  let f := M.map (edge d Q (Q.f.comp .snd))
  let a := fun z => M.map (slice Q (Disk d) z)
  let b := fun z => M.map ((slice Q (Wall d) z).thenMap (wallIn Q d))
  have e (z : Wall d) : b z ≫ f = a z.val := by
    unfold b f a
    rw [← M.compose]
    exact congrArg (fun k : Over Q (parameter Q (Disk d)) => M.map k) (overExt fun _ => rfl)
  obtain ⟨h⟩ := display (M.obj Q).E d
  obtain ⟨g,hg⟩ := compareSpectrum a b f (parameterChart M Q (0 : Disk d)) (wallChart M Q w) e h
  let k : Triangles.raw f ⟶ iter (M.obj Q).E d := ⟨g⟩
  have : IsIso k := isoOfLevels k hg
  exact ⟨(L.mapIso (Triangles.reflCone f)).symm ≪≫ L.mapIso (asIso k)⟩

end IndexGeometry.TOP05.ThomFunctor.Cube

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec

theorem diskFormula {B : BU} (M : Realization B) (w : M.Invariance) : M.DiskFormula := by
  apply diskOfSuccessor M w
  intro d Q
  exact Cube.positive M Q (d := d+1) ⟨0,0,Or.inl rfl⟩

end IndexGeometry.TOP05.ThomFunctor

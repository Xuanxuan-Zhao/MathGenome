import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnStages
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Order.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerColumns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Milnor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.Cube
open JamesSplittingSpec Topology
open scoped unitInterval
abbrev Config (n : ℕ) := {z : Fin n → ℝ × ℝ // Function.Injective z}
abbrev Box (n : ℕ) := Fin n → I
abbrev Circle := Spaces.sphere 1
abbrev Aug (n : ℕ) := (Config n × Box n) ⊕ Unit

variable {n : ℕ}
def perm (z : Config n) (permute : Equiv.Perm (Fin n)) : Config n :=
  ⟨z.val ∘ permute,z.property.comp permute.injective⟩

inductive Rel (n : ℕ) : Aug n → Aug n → Prop
  | swap (z t) (permute : Equiv.Perm (Fin n)) :
      Rel n (.inl (z,t)) (.inl (perm z permute,t ∘ permute))
  | edge (z t) (i : Fin n) (h : t i = 0 ∨ t i = 1) :
      Rel n (.inl (z,t)) (.inr ())

abbrev space (n : ℕ) := based (Quot (Rel n)) (Quot.mk _ (.inr ()))

structure Param where
  q : C(I,Circle)
  onto : Function.Surjective q
  edge : ∀ t, q t = Circle.point ↔ t = 0 ∨ t = 1
  fiber : ∀ s t, q s = q t → s = t ∨ q s = Circle.point

lemma parameter : Nonempty Param := by
  obtain ⟨q,hq,hb,hf,_⟩ := IndexGeometry.TOP05.sphereComparison.{0} 0
  let e := (Homeomorph.funUnique (Fin 1) I).symm
  refine ⟨⟨⟨q ∘ e,q.continuous.comp e.continuous⟩,hq.surjective.comp e.surjective,?_,?_⟩⟩
  · intro t
    change q (e t) = Circle.point ↔ _
    rw [hb]
    change (∃ _ : Fin 1, t = 0 ∨ t = 1) ↔ _
    simp
  · intro s t h
    exact (hf (e s) (e t) h).imp (fun h => e.injective h) id

variable (c : Param)
def labels (t : Box n) : Fin n → Circle := c.q ∘ t
def cover (n : ℕ) : Config n × Box n → Config n × (Fin n → Circle) :=
  Prod.map id (labels c)

lemma quotient (n : ℕ) : IsQuotientMap (cover c n) := by
  let : T2Space Circle := inferInstanceAs (T2Space (P202.Cellular.Sphere 2))
  have h : Continuous (labels c (n := n)) :=
    continuous_pi fun i => c.q.continuous.comp (continuous_apply i)
  have pr : IsProperMap (cover c n) := isProperMap_id.prodMap h.isProperMap
  apply pr.isClosedMap.isQuotientMap pr.continuous
  rintro ⟨z,x⟩
  choose t ht using fun i => c.onto (x i)
  exact ⟨(z,t),Prod.ext rfl (funext ht)⟩

def pick (x : Circle) : I := Function.surjInv c.onto x
lemma chosen (x : Circle) : c.q (pick c x) = x := Function.surjInv_eq c.onto x

def raw (n : ℕ) : Aug n → power n 1 :=
  fun a => Quot.mk (Identify n Circle) (Sum.map (cover c n) id a)

def liftRaw (n : ℕ) : Raw n Circle → space n :=
  Sum.elim (fun z => Quot.mk (Rel n) (.inl (z.1,pick c ∘ z.2))) (fun _ => (space n).point)

lemma retract (z : Config n) (t : Box n) :
    liftRaw c n (.inl (z,labels c t)) = Quot.mk (Rel n) (.inl (z,t)) := by
  change Quot.mk (Rel n) (.inl (z,pick c ∘ labels c t)) = _
  by_cases h : ∃ i, c.q (t i) = Circle.point
  · obtain ⟨i,hi⟩ := h
    exact (Quot.sound (Rel.edge z _ i ((c.edge _).mp ((chosen c _).trans hi)))).trans
      (Quot.sound (Rel.edge z _ i ((c.edge _).mp hi))).symm
  · have e : pick c ∘ labels c t = t := by
      funext i
      exact (c.fiber _ _ (chosen c (c.q (t i)))).resolve_right fun hi =>
        h ⟨i,(chosen c _).symm.trans hi⟩
    rw [e]

lemma lift_continuous (n : ℕ) : Continuous (liftRaw c n) := by
  apply continuous_sum_dom.mpr
  refine ⟨(quotient c n).continuous_iff.mpr ?_,continuous_const⟩
  have h : Continuous (fun z : Config n × Box n => Quot.mk (Rel n) (.inl z)) :=
    continuous_quot_mk.comp continuous_inl
  exact h.congr (fun z => (retract c z.1 z.2).symm)

def forward (n : ℕ) : BasedMap (space n) (power n 1) := by
  have ok : ∀ a b, Rel n a b → raw c n a = raw c n b := by
    intro a b e
    cases e with
    | swap z t permute => exact Quot.sound (Identify.perm z (labels c t) permute)
    | edge z t i e => exact Quot.sound (Identify.collapse z (labels c t) i ((c.edge _).mpr e))
  have cont : Continuous (raw c n) :=
    continuous_quot_mk.comp ((quotient c n).continuous.sumMap continuous_id)
  exact ⟨⟨Quot.lift _ ok,continuous_quot_lift _ cont⟩,rfl⟩

def backward (n : ℕ) : BasedMap (power n 1) (space n) := by
  have ok : ∀ a b, Identify n Circle a b → liftRaw c n a = liftRaw c n b := by
    intro a b e
    cases e with
    | perm z x permute => exact Quot.sound (Rel.swap z (pick c ∘ x) permute)
    | collapse z x i e =>
      exact Quot.sound (Rel.edge z (pick c ∘ x) i ((c.edge _).mp ((chosen c _).trans e)))
  exact ⟨⟨Quot.lift _ ok,continuous_quot_lift _ (lift_continuous c n)⟩,rfl⟩

def homeo (n : ℕ) : space n ≃ₜ power n 1 where
  toFun := forward c n
  invFun := backward c n
  continuous_toFun := (forward c n).hom.continuous
  continuous_invFun := (backward c n).hom.continuous
  left_inv := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with ⟨z,t⟩|⟨⟩
      · exact retract c z t
      · rfl
  right_inv := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with ⟨z,x⟩|⟨⟩
      · change Quot.mk (Identify n Circle) (.inl (z,labels c (pick c ∘ x))) = Quot.mk _ (.inl (z,x))
        have e : labels c (pick c ∘ x) = x := funext fun i => chosen c (x i)
        rw [e]
      · rfl

lemma homeo_base (n : ℕ) : homeo c n (space n).point = (power n 1).point := rfl

def Orbit (n : ℕ) (x y : Config n × Box n) :=
  ∃ s : Equiv.Perm (Fin n), y = (perm x.1 s,x.2 ∘ s)

abbrev Disk (n : ℕ) := Quot (Orbit n)
abbrev proj (n : ℕ) := Quot.mk (Orbit n)

def Face (x : Disk n) : Prop :=
  Quot.lift (fun z : Config n × Box n => ∃ i, z.2 i = 0 ∨ z.2 i = 1)
    (by
      rintro ⟨z,t⟩ _ ⟨s,rfl⟩
      apply propext
      exact ⟨fun ⟨i,hi⟩ => ⟨s.symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨s i,hi⟩⟩) x

lemma face_closed (n : ℕ) : IsClosed {x : Disk n | Face x} := by
  have q : IsQuotientMap (proj n) := isQuotientMap_quot_mk
  rw [← q.isClosed_preimage]
  change IsClosed {z : Config n × Box n | ∃ i, z.2 i = 0 ∨ z.2 i = 1}
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).union
      (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)

def atFace (n : ℕ) : Disk n ⊕ Unit → Prop := Sum.elim Face (fun _ => True)
abbrev Thom (n : ℕ) :=
  based (Quot (collapseRel (atFace n))) (Quot.mk _ (.inr ()))

def diskMap (n : ℕ) : Disk n → space n :=
  Quot.lift (fun z => Quot.mk (Rel n) (.inl z)) (by
    rintro ⟨z,t⟩ _ ⟨s,rfl⟩
    exact Quot.sound (Rel.swap z t s))

lemma diskMap_continuous (n : ℕ) : Continuous (diskMap n) :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_inl)

def extend (n : ℕ) : Disk n ⊕ Unit → space n :=
  Sum.elim (diskMap n) (fun _ => (space n).point)

lemma extend_face (x : Disk n ⊕ Unit) (h : atFace n x) : extend n x = (space n).point := by
  cases x with
  | inr x => rfl
  | inl x =>
    induction x using Quot.ind with
    | _ z =>
      obtain ⟨i,e⟩ := h
      exact Quot.sound (Rel.edge z.1 z.2 i e)

def flatten (n : ℕ) : BasedMap (Thom n) (space n) := by
  have ok : ∀ x y, collapseRel (atFace n) x y → extend n x = extend n y :=
    fun x y h => (extend_face x h.1).trans (extend_face y h.2).symm
  exact ⟨⟨Quot.lift _ ok, continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨diskMap_continuous n,continuous_const⟩)⟩,rfl⟩

def pack (n : ℕ) : BasedMap (space n) (Thom n) := by
  let f : Aug n → Thom n := fun z => Quot.mk (collapseRel (atFace n)) (Sum.map (proj n) id z)
  have ok : ∀ x y, Rel n x y → f x = f y := by
    intro x y h
    cases h with
    | swap z t s =>
      have e : proj n (z,t) = proj n (perm z s,t ∘ s) := Quot.sound ⟨s,rfl⟩
      exact congrArg (fun u => Quot.mk (collapseRel (atFace n)) (.inl u)) e
    | edge z t i e =>
      exact Quot.sound (r := collapseRel (atFace n))
        (a := .inl (proj n (z,t))) (b := .inr ()) ⟨⟨i,e⟩,trivial⟩
  have h : Continuous f :=
    continuous_quot_mk.comp (continuous_quot_mk.sumMap continuous_id)
  exact ⟨⟨Quot.lift _ ok,continuous_quot_lift _ h⟩,rfl⟩

def quotientHomeo (n : ℕ) : Thom n ≃ₜ space n where
  toFun := flatten n
  invFun := pack n
  continuous_toFun := (flatten n).hom.continuous
  continuous_invFun := (pack n).hom.continuous
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ z =>
      cases z with
      | inr u => rfl
      | inl t => induction t using Quot.ind; rfl
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ z => cases z <;> rfl

def configurationThom (n : ℕ) : Thom n ≃ₜ power n 1 :=
  (quotientHomeo n).trans (homeo parameter.some n)

lemma configurationThom_base (n : ℕ) :
    configurationThom n (Thom n).point = (power n 1).point := rfl

/-- Radial retraction from the point over the center at height 2.
The extra index supplies the bottom and handles the empty cube. -/
def gauge (i : Option (Fin n)) (x : Box n × I) : ℝ :=
  match i with
  | none => 1 - x.2.val / 2
  | some j => |2 * (x.1 j).val - 1|

def radius (x : Box n × I) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => gauge i x)

lemma radius_cont : Continuous (radius (n := n)) := by
  apply Continuous.finset_sup'_apply (f := @gauge n)
  intro i _
  cases i <;> unfold gauge <;> dsimp <;> fun_prop

lemma gauge_le (x : Box n × I) (i : Option (Fin n)) : gauge i x ≤ radius x :=
  Finset.le_sup' (fun j => gauge j x) (Finset.mem_univ i)

lemma radius_le (x : Box n × I) : radius x ≤ 1 := by
  apply Finset.sup'_le
  rintro (_|i) _
  · simp only [gauge]; linarith [x.2.property.1]
  · rw [gauge,abs_le]
    constructor <;> linarith [(x.1 i).property.1,(x.1 i).property.2]

lemma height_le (x : Box n × I) : 1 - x.2.val / 2 ≤ radius x := gauge_le x none
lemma radius_pos (x : Box n × I) : 0 < radius x := by
  linarith [x.2.property.2,height_le x]

lemma perm_le (x : Box n × I) (s : Equiv.Perm (Fin n)) :
    radius (x.1 ∘ s,x.2) ≤ radius x := by
  apply Finset.sup'_le
  rintro (_|i) _
  · exact gauge_le x none
  · exact gauge_le x (some (s i))

lemma perm_radius (x : Box n × I) (s : Equiv.Perm (Fin n)) :
    radius (x.1 ∘ s,x.2) = radius x := by
  apply le_antisymm (perm_le x s)
  simpa [Function.comp_def] using perm_le (x.1 ∘ s,x.2) s.symm

def radial (x : Box n × I) : Box n := fun i =>
  ⟨((2 * (x.1 i).val - 1) / radius x + 1) / 2, by
    have bound := gauge_le x (some i)
    rw [gauge,abs_le] at bound
    have hp := radius_pos x
    have lo : -1 ≤ (2 * (x.1 i).val - 1) / radius x :=
      (le_div_iff₀ hp).mpr (by linarith [bound.1])
    have hi : (2 * (x.1 i).val - 1) / radius x ≤ 1 :=
      (div_le_iff₀ hp).mpr (by linarith [bound.2])
    constructor <;> linarith⟩

def height (x : Box n × I) : I :=
  ⟨2 - (2 - x.2.val) / radius x,by
    have lo : 1 ≤ (2-x.2.val) / radius x :=
      (le_div_iff₀ (radius_pos x)).mpr (by linarith [radius_le x,x.2.property.2])
    have hi : (2-x.2.val) / radius x ≤ 2 :=
      (div_le_iff₀ (radius_pos x)).mpr (by linarith [height_le x])
    constructor <;> linarith⟩

lemma radial_cont : Continuous (radial (n := n)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have h := radius_cont (n := n)
  have h' : ∀ x : Box n × I, radius x ≠ 0 := fun x => (radius_pos x).ne'
  fun_prop

lemma height_cont : Continuous (height (n := n)) := by
  apply Continuous.subtype_mk
  have h := radius_cont (n := n)
  have h' : ∀ x : Box n × I, radius x ≠ 0 := fun x => (radius_pos x).ne'
  fun_prop

lemma radial_hits (x : Box n × I) :
    height x = 0 ∨ ∃ i, radial x i = 0 ∨ radial x i = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => gauge i x)
  change radius x = gauge i x at hi
  cases i with
  | none =>
    rw [gauge] at hi
    left
    apply Subtype.ext
    change 2 - (2-x.2.val)/radius x = 0
    exact sub_eq_zero.mpr ((eq_div_iff (radius_pos x).ne').mpr (by linarith))
  | some i =>
    right
    refine ⟨i,?_⟩
    rw [gauge] at hi
    rcases le_total (2*(x.1 i).val-1) 0 with h|h
    · rw [abs_of_nonpos h] at hi
      have e : (2*(x.1 i).val-1)/radius x = -1 :=
        (div_eq_iff (radius_pos x).ne').mpr (by linarith)
      left
      apply Subtype.ext
      simp [radial,e]
    · rw [abs_of_nonneg h] at hi
      have e : (2*(x.1 i).val-1)/radius x = 1 :=
        (div_eq_iff (radius_pos x).ne').mpr (by linarith)
      right
      apply Subtype.ext
      norm_num [radial,e]

lemma radial_fix (x : Box n × I)
    (h : x.2 = 0 ∨ ∃ i, x.1 i = 0 ∨ x.1 i = 1) :
    radial x = x.1 ∧ height x = x.2 := by
  have e : radius x = 1 := by
    apply le_antisymm (radius_le x)
    rcases h with z|⟨i,hi⟩
    · simpa [z] using height_le x
    · have bound := gauge_le x (some i)
      rcases hi with hi|hi <;> norm_num [gauge,hi] at bound <;> exact bound
  constructor
  · funext i
    apply Subtype.ext
    simp only [radial,e,div_one]
    ring
  · apply Subtype.ext
    simp [height,e]

def cylinder (x : Disk n × I) : Disk n × I :=
  Quot.lift (fun z : Config n × Box n =>
    (proj n (z.1,radial (z.2,x.2)),height (z.2,x.2)))
    (by
      rintro ⟨z,t⟩ _ ⟨s,rfl⟩
      have e := perm_radius (t,x.2) s
      have a : radial (t ∘ s,x.2) = radial (t,x.2) ∘ s := by
        funext i
        apply Subtype.ext
        simp only [radial,Function.comp_apply,e]
      have b : height (t ∘ s,x.2) = height (t,x.2) := by
        apply Subtype.ext
        simp only [height,e]
      apply Prod.ext
      · change proj n _ = proj n (perm z s,radial (t ∘ s,x.2))
        rw [a]
        exact Quot.sound (r := Orbit n) ⟨s,rfl⟩
      · exact b.symm) x.1

lemma cylinder_continuous (n : ℕ) : Continuous (cylinder (n := n)) := by
  have q : IsQuotientMap (proj n) := isQuotientMap_quot_mk
  apply q.continuous_lift_prod_left
  have h : Continuous (fun z : (Config n × Box n) × I => (z.1.2,z.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  exact (q.continuous.comp (continuous_fst.fst.prodMk (radial_cont.comp h))).prodMk
    (height_cont.comp h)

lemma cylinder_hits (x : Disk n × I) : (cylinder x).2 = 0 ∨ Face (cylinder x).1 := by
  obtain ⟨z,t⟩ := x
  induction z using Quot.ind with
  | _ a => exact radial_hits (a.2,t)

lemma cylinder_fixed (x : Disk n × I) (h : x.2 = 0 ∨ Face x.1) : cylinder x = x := by
  obtain ⟨z,t⟩ := x
  induction z using Quot.ind with
  | _ a =>
    obtain ⟨er,et⟩ := radial_fix (a.2,t) h
    change (proj n (a.1,radial (a.2,t)),height (a.2,t)) = _
    rw [er,et]

/-- Ordinary homotopy extension for the orbit disk relative to the
fiberwise boundary. The configuration coordinates are unchanged. -/
theorem extension {Y : Type*} [TopologicalSpace Y] (f : C(Disk n,Y))
    (h : C({x : Disk n // Face x} × I,Y)) (e : ∀ a, h (a,0) = f a.val) :
    ∃ H : C(Disk n × I,Y), (∀ x, H (x,0) = f x) ∧ ∀ a t, H (a.val,t) = h (a,t) := by
  classical
  let g : Disk n × I → Y := fun z =>
    if hz : Face z.1 then h (⟨z.1,hz⟩,z.2) else f z.1
  let A : Set (Disk n × I) := {z | z.2 = 0}
  let B : Set (Disk n × I) := {z | Face z.1}
  have g0 (x : Disk n) : g (x,0) = f x := by
    simp only [g]
    split
    · exact e _
    · rfl
  have ca : ContinuousOn g A := by
    apply (f.continuous.comp continuous_fst).continuousOn.congr
    rintro ⟨x,t⟩ (ht : t = 0)
    subst t
    exact g0 x
  have cb : ContinuousOn g B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let l : B → {x : Disk n // Face x} × I := fun z => (⟨z.val.1,z.property⟩,z.val.2)
    have hl : Continuous l :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    apply (h.continuous.comp hl).congr
    intro z
    change h (l z) = g z.val
    unfold g
    rw [dite_eq_left (show Face z.val.1 from z.property)]
  have cg := ca.union_of_isClosed cb (isClosed_eq continuous_snd continuous_const)
    ((face_closed n).preimage continuous_fst)
  refine ⟨⟨g ∘ cylinder,cg.comp_continuous (cylinder_continuous n) cylinder_hits⟩,?_,?_⟩
  · intro x
    change g (cylinder (x,0)) = _
    rw [cylinder_fixed _ (.inl rfl),g0]
  · intro a t
    change g (cylinder (a.val,t)) = _
    rw [cylinder_fixed _ (.inr a.property)]
    exact dite_eq_left a.property


abbrev Wall (n : ℕ) := {x : Disk n // Face x}
abbrev plus (X : Type) [TopologicalSpace X] := based (X ⊕ Unit) (.inr ())

def inclusion (n : ℕ) : BasedMap (plus (Wall n)) (plus (Disk n)) :=
  ⟨⟨Sum.map Subtype.val id,continuous_subtype_val.sumMap continuous_id⟩,rfl⟩

abbrev Cone (n : ℕ) := mappingCone (inclusion n)
abbrev attach (n : ℕ) := coneInclusion (inclusion n)
abbrev line (n : ℕ) := coneCylinder (inclusion n)

def project (n : ℕ) : BasedMap (plus (Disk n)) (Thom n) :=
  ⟨⟨Quot.mk (collapseRel (atFace n)),continuous_quot_mk⟩,rfl⟩

lemma wall_zero (a : Wall n) : project n (.inl a.val) = (Thom n).point :=
  Quot.sound (r := collapseRel (atFace n)) (a := .inl a.val) (b := .inr ()) ⟨a.property,trivial⟩

def collapse (n : ℕ) : BasedMap (Cone n) (Thom n) := by
  let g : (Disk n ⊕ Unit) ⊕ I × (Wall n ⊕ Unit) → Thom n :=
    Sum.elim (project n) (fun _ => (Thom n).point)
  have h : ∀ a b, coneRel (inclusion n) a b → g a = g b := by
    intro a b hab
    cases hab with
    | bottom x =>
      rcases x with a|⟨⟩
      · exact (wall_zero a).symm
      · rfl
    | top | base => rfl
  exact ⟨⟨Quot.lift g h,continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨(project n).hom.continuous,continuous_const⟩)⟩,rfl⟩

def deformation (n : ℕ) : C(Disk n × I,Cone n) :=
  (extension (n := n)
    ⟨fun z => attach n (.inl z),(attach n).hom.continuous.comp continuous_inl⟩
    ⟨fun z => line n (z.2,.inl z.1),(line n).continuous.comp
      (continuous_snd.prodMk (continuous_inl.comp continuous_fst))⟩
    (fun a => coneCylinder_zero (inclusion n) (.inl a))).choose

lemma deform_eq (n : ℕ) :
    (∀ z, deformation n (z,0) = attach n (.inl z)) ∧
    ∀ (a : Wall n) t, deformation n (a.val,t) = line n (t,.inl a) :=
  (extension (n := n)
    ⟨fun z => attach n (.inl z),(attach n).hom.continuous.comp continuous_inl⟩
    ⟨fun z => line n (z.2,.inl z.1),(line n).continuous.comp
      (continuous_snd.prodMk (continuous_inl.comp continuous_fst))⟩
    (fun a => coneCylinder_zero (inclusion n) (.inl a))).choose_spec

def moved (n : ℕ) (t : I) : (Disk n ⊕ Unit) → Cone n :=
  Sum.elim (fun x => deformation n (x,t)) (fun _ => (Cone n).point)

lemma moved_cont (n : ℕ) : Continuous (fun z : I × (Disk n ⊕ Unit) => moved n z.1 z.2) := by
  apply (Homeomorph.prodSumDistrib (X := I) (Y := Disk n) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨(deformation n).continuous.comp continuous_swap,continuous_const⟩

lemma moved_wall (x : Disk n ⊕ Unit) (h : atFace n x) (t : I) :
    ∃ a : Wall n ⊕ Unit, moved n t x = line n (t,a) := by
  cases x with
  | inl z => exact ⟨.inl ⟨z,h⟩,(deform_eq n).2 ⟨z,h⟩ t⟩
  | inr u => exact ⟨.inr (), (coneCylinder_point (inclusion n) t).symm⟩

def sectionMap (n : ℕ) : BasedMap (Thom n) (Cone n) := by
  have h (x : Disk n ⊕ Unit) (hx : atFace n x) : moved n 1 x = (Cone n).point := by
    obtain ⟨a,ha⟩ := moved_wall x hx 1
    exact ha.trans (coneCylinder_one (inclusion n) a)
  have eq : ∀ x y, collapseRel (atFace n) x y → moved n 1 x = moved n 1 y :=
    fun x y hxy => (h x hxy.1).trans (h y hxy.2).symm
  exact ⟨⟨Quot.lift _ eq, continuous_quot_lift _
    ((moved_cont n).comp (continuous_const.prodMk continuous_id))⟩,rfl⟩

lemma moved_zero (z : Disk n ⊕ Unit) : moved n 0 z = attach n z := by
  cases z with
  | inl x => exact (deform_eq n).1 x
  | inr u => rfl

def slide (n : ℕ) (t : I) : (Disk n ⊕ Unit) ⊕ I × (Wall n ⊕ Unit) → Cone n :=
  Sum.elim (moved n t) (fun z => line n (max t z.1,z.2))

lemma slide_rel (n : ℕ) (t : I) :
    ∀ a b, coneRel (inclusion n) a b → slide n t a = slide n t b := by
  intro a b e
  cases e with
  | bottom x =>
    change line n (max t 0,x) = moved n t (inclusion n x)
    rw [max_eq_left (show (0 : I) ≤ t from bot_le)]
    rcases x with a|⟨⟩
    · exact ((deform_eq n).2 a t).symm
    · exact coneCylinder_point (inclusion n) t
  | top x =>
    change line n (max t 1,x) = (Cone n).point
    rw [max_eq_right (show t ≤ (1 : I) from le_top)]
    exact coneCylinder_one _ _
  | base u => exact coneCylinder_point (inclusion n) (max t u)

lemma cone_homotopy (n : ℕ) :
    (BasedMap.id (Cone n)).hom.HomotopicRel ((sectionMap n).comp (collapse n)).hom
      {(Cone n).point} := by
  let H : I × Cone n → Cone n := fun z => Quot.lift _ (slide_rel n z.1) z.2
  have hc : Continuous H := by
    apply (isQuotientMap_quot_mk (r := coneRel (inclusion n))).continuous_lift_prod_right
    apply (Homeomorph.prodSumDistrib (X := I) (Y := Disk n ⊕ Unit)
      (Z := I × (Wall n ⊕ Unit))).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨moved_cont n,(line n).continuous.comp
      ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
  refine ⟨{ toFun := H
            continuous_toFun := hc
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with z|⟨u,a⟩
      · exact moved_zero z
      · change line n (max 0 u,a) = line n (u,a)
        rw [max_eq_right (show (0 : I) ≤ u from bot_le)]
  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with z|⟨u,a⟩
      · rfl
      · change line n (max 1 u,a) = (Cone n).point
        rw [max_eq_left (show u ≤ (1 : I) from le_top)]
        exact coneCylinder_one _ _
  · rintro t x (rfl : x = (Cone n).point)
    rfl

lemma thom_homotopy (n : ℕ) :
    (BasedMap.id (Thom n)).hom.HomotopicRel ((collapse n).comp (sectionMap n)).hom
      {(Thom n).point} := by
  have eq (t : I) (x : Disk n ⊕ Unit) (hx : atFace n x) :
      collapse n (moved n t x) = (Thom n).point := by
    obtain ⟨a,ha⟩ := moved_wall x hx t
    rw [ha]
    rfl
  have ok (t : I) : ∀ x y, collapseRel (atFace n) x y →
      collapse n (moved n t x) = collapse n (moved n t y) :=
    fun x y h => (eq t x h.1).trans (eq t y h.2).symm
  let H : I × Thom n → Thom n := fun z => Quot.lift _ (ok z.1) z.2
  have hc : Continuous H := by
    apply (isQuotientMap_quot_mk (r := collapseRel (atFace n))).continuous_lift_prod_right
    exact (collapse n).hom.continuous.comp (moved_cont n)
  refine ⟨{ toFun := H
            continuous_toFun := hc
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    induction x using Quot.ind with
    | _ z => exact congrArg (collapse n) (moved_zero z)
  · intro x
    induction x using Quot.ind; rfl
  · rintro t x (rfl : x = (Thom n).point)
    rfl


def relabel (s : Equiv.Perm (Fin n)) (x : Config n × Box n) : Config n × Box n :=
  (perm x.1 s,x.2 ∘ s)

lemma relabel_cont (s : Equiv.Perm (Fin n)) : Continuous (relabel s) :=
  by
    unfold relabel perm
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply (s i)).comp (continuous_subtype_val.comp continuous_fst)
    · apply continuous_pi
      intro i
      exact (continuous_apply (s i)).comp continuous_snd

lemma proj_eq (x y : Config n × Box n) :
    proj n x = proj n y ↔ ∃ s, y = relabel s x := by
  constructor
  · intro h
    let orbit : Disk n → Prop := Quot.lift (Orbit n x) (by
      rintro z _ ⟨s,rfl⟩
      apply propext
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨s.trans t,rfl⟩
      · rintro ⟨t,e⟩
        refine ⟨s.symm.trans t,?_⟩
        have E := congrArg (relabel s.symm) e
        have inv : relabel s.symm (relabel s z) = z := by
          apply Prod.ext
          · apply Subtype.ext
            funext i
            simp [relabel,perm]
          · funext i; simp [relabel]
        exact inv.symm.trans E)
    have hx : orbit (proj n x) := ⟨Equiv.refl _,rfl⟩
    rw [h] at hx
    exact hx
  · exact fun e => Quot.sound e

lemma open_proj (n : ℕ) : IsOpenQuotientMap (proj n) := by
  have q : IsQuotientMap (proj n) := isQuotientMap_quot_mk
  refine ⟨q.surjective,q.continuous,?_⟩
  intro U hU
  rw [← q.isOpen_preimage]
  have eq : proj n ⁻¹' (proj n '' U) = ⋃ s, relabel s ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨s,rfl⟩ := (proj_eq x y).mp e.symm
      exact ⟨s,hy⟩
    · rintro ⟨s,hs⟩
      exact ⟨_,hs,((proj_eq _ _).mpr ⟨s,rfl⟩).symm⟩
  rw [eq]
  exact isOpen_iUnion (fun s => hU.preimage (relabel_cont s))

lemma diskHausdorff (n : ℕ) : T2Space (Disk n) := by
  rw [t2_iff_isClosed_diagonal,← ((open_proj n).prodMap (open_proj n)).isQuotientMap.isClosed_preimage]
  have eq : Prod.map (proj n) (proj n) ⁻¹' Set.diagonal (Disk n) =
      ⋃ s, {z : (Config n × Box n) × (Config n × Box n) | z.2 = relabel s z.1} := by
    ext z
    rw [Set.mem_iUnion]
    exact proj_eq z.1 z.2
  rw [eq]
  exact isClosed_iUnion_of_finite fun s =>
    isClosed_eq continuous_snd ((relabel_cont s).comp continuous_fst)

lemma diskLC (n : ℕ) : LocallyCompactSpace (Disk n) := by
  have ho : IsOpen {z : Fin n → ℝ × ℝ | Function.Injective z} := by
    have eq : {z : Fin n → ℝ × ℝ | Function.Injective z} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {z | z i ≠ z j} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h _ _ hij => h.ne hij, fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  let : LocallyCompactSpace (Config n) := ho.locallyCompactSpace
  exact (open_proj n).locallyCompactSpace

lemma plusCG (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    IsCGWH (plus X) := by
  refine ⟨?_,?_⟩
  · change UCompactlyGeneratedSpace.{0} (X ⊕ Unit)
    infer_instance
  · let : T2Space (plus X) := inferInstanceAs (T2Space (X ⊕ Unit))
    exact fun K a b => isClosed_eq a.continuous b.continuous

lemma coneCG (n : ℕ) : IsCGWH (Cone n) := by
  let := diskHausdorff n
  let := diskLC n
  let : LocallyCompactSpace (Wall n) := (face_closed n).locallyCompactSpace
  exact StableCones.coneCGWH (inclusion n) (plusCG _) (plusCG _)

open JointGeometry.SpaceCofibers.Specs
open private inverse_post from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison

def comparison (n : ℕ) : BasedMap (Cone n) (power n 1) :=
  (⟨⟨configurationThom n,(configurationThom n).continuous⟩,configurationThom_base n⟩ :
    BasedMap (Thom n) (power n 1)).comp (collapse n)

lemma comparison_inverse (n : ℕ) : HasBasedInverse (comparison n) :=
  inverse_post (f := collapse n)
    ⟨sectionMap n,(cone_homotopy n).symm,(thom_homotopy n).symm⟩
    (configurationThom n) (configurationThom_base n)

open Exactness TriangleSpec

def stableComparison (n : ℕ) (h : IsCGWH (power n 1)) :
    L.obj (Sequential.suspensionSpectrumOf ⟨Cone n,coneCG n⟩) ≅
      L.obj (Sequential.suspensionSpectrumOf ⟨power n 1,h⟩) := by
  let X : Spaces.Objects := ⟨Cone n,coneCG n⟩
  let Y : Spaces.Objects := ⟨power n 1,h⟩
  let g := (comparison_inverse n).choose
  obtain ⟨left,right⟩ := (comparison_inverse n).choose_spec
  exact ⟨fmap (X := X) (Y := Y) (comparison n),fmap (X := Y) (Y := X) g,
    (fmapComp (A := X) (X := Y) (Y := X) (comparison n) g).symm.trans
      ((fmapHt (X := X) (Y := X) left).trans (fmapId X)),
    (fmapComp (A := Y) (X := X) (Y := Y) g (comparison n)).symm.trans
      ((fmapHt (X := Y) (Y := Y) right).trans (fmapId Y))⟩

end IndexGeometry.TOP05.JamesPowerOperations.Cube

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open Bar TriangleSpec JamesSplittingSpec JamesPowerOperationsSpec TheoriesSpec MonoidalCategory

lemma degree {p i k : ℕ} [hp : Fact p.Prime] (hk : k ≤ i) :
    i*(p*2-2)+k+(2*i-k) = 2*(p*i) := by
  rw [Nat.mul_sub,show i*(p*2) = 2*(p*i) by ring,mul_comm i 2]
  have := Nat.mul_le_mul_right i hp.out.one_lt.le
  rw [one_mul] at this
  omega

section
variable {p N d : ℕ} [Fact p.Prime]
variable {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

/-- In total degree 2N-d, A is the homology of the open stage with ≥ d
columns. The relative group for this stage is coordinatized by pure words.
B is the homology one degree lower of the preceding open stage (≥ d+1).
Only injectivity of the latter's relative coordinate map is needed. -/
structure CellularData (p N d : ℕ) [Fact p.Prime] (A B G : Type*)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] where
  cell : A →+ ({w // Pure N d w} → ZMod p)
  cell_inj : Function.Injective cell
  connecting : ({w // Pure N d w} → ZMod p) →+ B
  exact_cell : ∀ z, connecting z = 0 → ∃ x, cell x = z
  lower : B →+ ({w // Pure N (d+1) w} → ZMod p)
  lower_inj : Function.Injective lower
  incidence : ∀ (f : Word → ZMod p) w,
    lower (connecting (fun v => f v.val)) w = δ f w.val
  nextConnecting : (Word → ZMod p) →+ A
  next_incidence : ∀ g w, cell (nextConnecting g) w = δ g w.val
  includeStage : A →+ G
  onto : Function.Surjective includeStage
  killed : ∀ g, includeStage (nextConnecting g) = 0

variable (D : CellularData p N d A B G)

lemma lift_exists (f : cycles p N d) : ∃ x, D.cell x = fun w => f.val w.val := by
  apply D.exact_cell
  apply D.lower_inj
  rw [map_zero]
  funext w
  exact (D.incidence f.val w).trans (f.property w.val w.property)

def lift (f : cycles p N d) := (lift_exists D f).choose

lemma coords (f : cycles p N d) (w : {w // Pure N d w}) :
    D.cell (lift D f) w = f.val w.val :=
  congrFun (lift_exists D f).choose_spec w

def realize : cycles p N d →+ G :=
  D.includeStage.comp
    { toFun := lift D
      map_zero' := by
        apply D.cell_inj
        rw [map_zero]
        funext w
        exact coords D 0 w
      map_add' := by
        intro x y
        apply D.cell_inj
        rw [map_add]
        funext w
        rw [Pi.add_apply,coords,coords,coords]
        rfl }

lemma boundary (f : cycles p N d) (g : Word → ZMod p)
    (h : ∀ w, Pure N d w → f.val w = δ g w) : realize D f = 0 := by
  have he : lift D f = D.nextConnecting g := by
    apply D.cell_inj
    funext w
    rw [coords,D.next_incidence,h _ w.property]
  change D.includeStage (lift D f) = 0
  rw [he,D.killed]

lemma onto (hex : ∀ x, D.connecting (D.cell x) = 0) :
    Function.Surjective (realize D) := by
  classical
  intro y
  obtain ⟨x,rfl⟩ := D.onto y
  let f : Word → ZMod p := fun w => if h : Pure N d w then D.cell x ⟨w,h⟩ else 0
  have e : (fun w : {w // Pure N d w} => f w.val) = D.cell x := by
    funext w
    simp [f,w.property]
  have hc : Closed p N d f := by
    intro w hw
    rw [← D.incidence f ⟨w,hw⟩,e,hex,map_zero]
    rfl
  let z : cycles p N d := ⟨f,hc⟩
  have hl : lift D z = x := D.cell_inj ((lift_exists D z).choose_spec.trans e)
  exact ⟨z,congrArg D.includeStage hl⟩

theorem comparison (hex : ∀ x, D.connecting (D.cell x) = 0) :
    Comparison p N d G := ⟨realize D,onto D hex,boundary D⟩

lemma transfer (e : A ≃+ G) (h : Comparison p N d A) : Comparison p N d G := by
  obtain ⟨q,hq,hb⟩ := h
  refine ⟨e.toAddMonoidHom.comp q,e.surjective.comp hq,?_⟩
  intro f g hg
  change e (q f) = 0
  rw [hb f g hg,map_zero]
end

def powerIso (P : Presentation.{0}) (n s : ℕ) (h : IsCGWH (power n 1)) :=
  P.comparison.functor.mapIso ((U s).inverse.mapIso (Cube.stableComparison n h))

def homologyIso (P : Presentation.{0}) [Preadditive Ho.{0}]
    (E Y : Ho.{0}) (n s : ℕ) (h : IsCGWH (power n 1)) :
    letI := P.derived
    (Y ⟶ E ⊗ P.comparison.functor.obj ((U s).inverse.obj (L.obj (Sequential.suspensionSpectrumOf ⟨Cube.Cone n,Cube.coneCG n⟩)))) ≃+ (Y ⟶ E ⊗ P.comparison.functor.obj ((U s).inverse.obj (L.obj (Sequential.suspensionSpectrumOf ⟨power n 1,h⟩)))) := by
  letI := P.derived
  let e := (tensorLeft E).mapIso (powerIso P n s h)
  exact { (Iso.refl Y).homCongr e with
          map_add' := by intro x y; simp [Preadditive.add_comp] }

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology
open scoped unitInterval
variable {n d e : ℕ}

/-- The open filtration runs in decreasing order of column count.
It uses ordinary relative homology of the disk and wall at each stage. -/
def separated (d : ℕ) (z : Config n) :=
  ∃ a : Fin d → Fin n, Function.Injective (fun i => (z.val (a i)).1)

lemma perm_separated (d : ℕ) (z : Config n) (s : Equiv.Perm (Fin n)) :
    separated d z ↔ separated d (perm z s) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨s.symm ∘ a,?_⟩
    simpa [perm] using ha
  · rintro ⟨a,ha⟩
    exact ⟨s ∘ a,ha⟩

def stage (n d : ℕ) : Set (Disk n) :=
  {x | Quot.lift (fun y : Config n × Box n => separated d y.1)
    (by rintro y _ ⟨s,rfl⟩; exact propext (perm_separated d y.1 s)) x}

lemma stage_open (n d : ℕ) : IsOpen (stage n d) := by
  rw [← (open_proj n).isQuotientMap.isOpen_preimage]
  change IsOpen {z : Config n × Box n | ∃ a : Fin d → Fin n,
    Function.Injective (fun i => (z.1.val (a i)).1)}
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro a
  have hc (i : Fin d) : Continuous (fun z : Config n × Box n => (z.1.val (a i)).1) :=
    continuous_fst.comp ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))
  have eq : {z : Config n × Box n | Function.Injective (fun i => (z.1.val (a i)).1)} =
      ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i ≠ j),
        {z : Config n × Box n | (z.1.val (a i)).1 ≠ (z.1.val (a j)).1} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h _ _ hij => h.ne hij,fun h i j he => by_contra fun hij => h i j hij he⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (hc i) (hc j)

lemma stage_anti (n : ℕ) (h : d ≤ e) : stage n e ⊆ stage n d := by
  intro x
  induction x using Quot.ind with
  | _ z =>
    rintro ⟨a,ha⟩
    exact ⟨a ∘ Fin.castLE h,ha.comp (Fin.castLE_injective h)⟩

lemma stage_end (n : ℕ) : stage n 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  induction x using Quot.ind
  exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩

lemma stage_start (h : n < d) : stage n d = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x
  induction x using Quot.ind with
  | _ z =>
    rintro ⟨a,ha⟩
    have hinj : Function.Injective a := fun i j eq => ha (congrArg (fun t => (z.1.val t).1) eq)
    exact h.not_ge (by simpa using Fintype.card_le_of_injective a hinj)

abbrev StageWall (n d : ℕ) := {x : stage n d // Face x.val}

def stageInclusion (n d : ℕ) : BasedMap (Cube.plus (StageWall n d)) (Cube.plus (stage n d)) :=
  ⟨⟨Sum.map Subtype.val id,continuous_subtype_val.sumMap continuous_id⟩,rfl⟩

abbrev StageCone (n d : ℕ) := mappingCone (stageInclusion n d)

lemma stageCG (n d : ℕ) : IsCGWH (StageCone n d) := by
  let := diskHausdorff n
  let := diskLC n
  let : LocallyCompactSpace (stage n d) := (stage_open n d).locallyCompactSpace
  let : LocallyCompactSpace (StageWall n d) :=
    ((face_closed n).preimage (continuous_subtype_val (p := fun x => x ∈ stage n d))).locallyCompactSpace
  exact StableCones.coneCGWH (stageInclusion n d) (plusCG _) (plusCG _)


def coneSquare {A B C D : BasedSpace.{0}} (f : BasedMap A B) (g : BasedMap C D)
    (u : BasedMap A C) (v : BasedMap B D) (sq : ∀ a, g (u a) = v (f a)) :
    BasedMap (mappingCone f) (mappingCone g) := by
  let F : B ⊕ (I × A) → mappingCone g :=
    Sum.elim (fun b => coneInclusion g (v b)) (fun z => coneCylinder g (z.1,u z.2))
  have h : ∀ x y, coneRel f x y → F x = F y := by
    intro x y hxy
    cases hxy with
    | bottom a => exact (coneCylinder_zero g (u a)).trans (congrArg (coneInclusion g) (sq a))
    | top a =>
      change coneCylinder g (1,u a) = coneInclusion g (v B.point)
      rw [coneCylinder_one,v.point_eq]
      rfl
    | base t =>
      change coneCylinder g (t,u A.point) = coneInclusion g (v B.point)
      rw [u.point_eq,coneCylinder_point,v.point_eq]
      rfl
  refine ⟨⟨Quot.lift F h,continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨(coneInclusion g).hom.continuous.comp v.hom.continuous,
     (coneCylinder g).continuous.comp (continuous_fst.prodMk (u.hom.continuous.comp continuous_snd))⟩)⟩,?_⟩
  exact congrArg (coneInclusion g) v.point_eq

def stageMap (n : ℕ) (h : d ≤ e) : BasedMap (StageCone n e) (StageCone n d) :=
  let j : stage n e → stage n d := fun x => ⟨x.val,stage_anti n h x.property⟩
  let hj : Continuous j := continuous_subtype_val.subtype_mk _
  let w : StageWall n e → StageWall n d := fun x => ⟨j x.val,x.property⟩
  let hw : Continuous w := (hj.comp continuous_subtype_val).subtype_mk _
  coneSquare _ _ ⟨⟨Sum.map w id,hw.sumMap continuous_id⟩,rfl⟩
    ⟨⟨Sum.map j id,hj.sumMap continuous_id⟩,rfl⟩ (by rintro (a|a) <;> rfl)

def toCone (n d : ℕ) : BasedMap (StageCone n d) (Cone n) :=
  let w : StageWall n d → Wall n := fun x => ⟨x.val.val,x.property⟩
  let hw : Continuous w := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  coneSquare _ _ ⟨⟨Sum.map w id,hw.sumMap continuous_id⟩,rfl⟩
    ⟨⟨Sum.map Subtype.val id,continuous_subtype_val.sumMap continuous_id⟩,rfl⟩
    (by rintro (a|a) <;> rfl)

lemma toCone_stageMap (n : ℕ) (h : d ≤ e) (x : StageCone n e) :
    toCone n d (stageMap n h x) = toCone n e x := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with (x|⟨t,x⟩) <;> cases x <;> rfl

open Bar
/-- Positions occupied by the left column in ascending vertical order
determine a shuffle. Inversions count right positions below left ones. -/
def inversions {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  ∑ i ∈ s, ((Finset.Iio i).filter fun j => j ∉ s).card

def shuffleSign (p : ℕ) {m : ℕ} (s : Finset (Fin m)) : ZMod p :=
  (-1 : ZMod p) ^ inversions s

lemma twice_sign (p : ℕ) {m : ℕ} (s : Finset (Fin m)) :
    shuffleSign p s * shuffleSign p s = 1 := by
  unfold shuffleSign
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

/-- One orientation sign from the configuration and one from the
permutation of label coordinates. -/
lemma twisted_face (p a b : ℕ) (x : ZMod p) :
    (∑ s ∈ (Finset.univ : Finset (Fin (a+b))).powersetCard a,
      shuffleSign p s * (shuffleSign p s * x)) = coef p a b * x := by
  simp only [← mul_assoc,twice_sign,one_mul,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coef]

variable {p : ℕ} [Fact p.Prime]

def shuffleCoboundary (f : Word → ZMod p) : Word → ZMod p
  | [] | [_] => 0
  | a::b::t =>
    (∑ s ∈ (Finset.univ : Finset (Fin (a+b))).powersetCard a,
      shuffleSign p s * (shuffleSign p s * f ((a+b)::t))) -
    shuffleCoboundary (fun w => f (a::w)) (b::t)

lemma shuffle_formula (f : Word → ZMod p) (w : Word) :
    shuffleCoboundary f w = δ f w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b t => rw [shuffleCoboundary,twisted_face,ih,face]


/-- H d r denotes homology of the stage with at least d columns,
in degree 2N-r. The off-diagonal surjections are the consequence of
relative homology vanishing in degrees other than 2N-d. -/
structure Filtration (p N : ℕ) [Fact p.Prime] (H : ℕ → ℕ → Type*)
    [∀ d r, AddCommGroup (H d r)] where
  step : ∀ d r, H (d+1) r →+ H d r
  empty : ∀ d r, N < d → ∀ x : H d r, x = 0
  off : ∀ d r, d ≠ r → Function.Surjective (step d r)
  coord : ∀ d, H d d →+ ({w // Pure N d w} → ZMod p)
  ker : ∀ d x, coord d x = 0 → ∃ y, step d d y = x
  connect : ∀ d, ({w // Pure N d w} → ZMod p) →+ H (d+1) (d+1)
  cycle : ∀ d x, connect d (coord d x) = 0
  exact_coord : ∀ d z, connect d z = 0 → ∃ x, coord d x = z
  composite : ∀ d z, step d (d+1) (connect d z) = 0
  shuffle : ∀ d (f : Word → ZMod p) w,
    coord (d+1) (connect d (fun v => f v.val)) w = shuffleCoboundary f w.val

namespace Filtration
variable {N : ℕ} {H : ℕ → ℕ → Type*} [∀ d r, AddCommGroup (H d r)]
variable (F : Filtration p N H)

include F in
lemma vanishing {d r : ℕ} (hr : r < d) (x : H d r) : x = 0 := by
  by_cases hd : N < d
  · exact F.empty d r hd x
  obtain ⟨y,rfl⟩ := F.off d r hr.ne' x
  rw [vanishing (Nat.lt_succ_of_lt hr) y,map_zero]
termination_by N+1-d
decreasing_by omega

lemma coord_inj (d : ℕ) : Function.Injective (F.coord d) := by
  intro x y e
  obtain ⟨z,hz⟩ := F.ker d (x-y) (by rw [map_sub,e,sub_self])
  rw [vanishing F (Nat.lt_succ_self d) z,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

def total (r : ℕ) : ∀ d, H d r →+ H 0 r
  | 0 => AddMonoidHom.id _
  | d+1 => (total r d).comp (F.step d r)

lemma total_onto {d r : ℕ} (hd : d ≤ r) : Function.Surjective (F.total r d) := by
  induction d with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ d ih => exact (ih (by omega)).comp (F.off d r (by omega))

def data (d : ℕ) : CellularData p N (d+1) (H (d+1) (d+1)) (H (d+2) (d+2)) (H 0 (d+1)) where
  cell := F.coord (d+1)
  cell_inj := F.coord_inj _
  connecting := F.connect (d+1)
  exact_cell := F.exact_coord _
  lower := F.coord (d+2)
  lower_inj := F.coord_inj _
  incidence f w := (F.shuffle _ f w).trans (shuffle_formula f _)
  nextConnecting := (F.connect d).comp
    { toFun := fun g w => g w.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  next_incidence g w := (F.shuffle d g w).trans (shuffle_formula g _)
  includeStage := F.total (d+1) (d+1)
  onto := F.total_onto le_rfl
  killed := by
    intro g
    change F.total (d+1) d (F.step d (d+1) (F.connect d (fun w => g w.val))) = 0
    rw [F.composite,map_zero]

include F in
theorem compare {d : ℕ} (hd : 0 < d) : Comparison p N d (H 0 d) := by
  cases d with
  | zero => omega
  | succ d => exact comparison (F.data d) (F.cycle _)

end Filtration

open TriangleSpec JamesPowerOperationsSpec TheoriesSpec MonoidalCategory

def filteredSpace (n : ℕ) : ℕ → Spaces.Objects
  | 0 => ⟨Cube.Cone n,Cube.coneCG n⟩
  | d+1 => ⟨StageCone n (d+1),stageCG n (d+1)⟩

def filteredSpectrum (P : Presentation.{0}) (n s d : ℕ) :=
  P.comparison.functor.obj ((U s).inverse.obj
    (L.obj (Sequential.suspensionSpectrumOf (filteredSpace n d))))

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}] (E : Ho.{0}) (S : ℤ → Ho.{0})

/-- The shift is on the spectrum throughout. Negative homotopy degrees
are retained even for indices outside the required range. -/
abbrev stageHomology (n s d r : ℕ) :=
  letI := P.derived
  (S ((2:ℤ)*n-r-s) ⟶ E ⊗ filteredSpectrum P n s d)

theorem of_filtration {i : ℕ} (hi : 0 < i)
    (F : Filtration p (p*i) (stageHomology P E S (p*i) (i*(p*2-2))))
    (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) (k : ℕ) (hk : k ≤ i) :
    letI := P.derived
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    Comparison p (p*i) (2*i-k) (S k ⟶ E ⊗ X) := by
  let := P.derived
  apply transfer (homologyIso P E (S k) (p*i) (i*(p*2-2)) h)
  have e := F.compare (show 0 < 2*i-k by omega)
  unfold stageHomology at e
  have dim := degree (p := p) hk
  have eq : (2:ℤ)*(↑(p*i) : ℤ) - ↑(2*i-k) - ↑(i*(p*2-2)) = ↑k := by omega
  rw [eq] at e
  exact e
end
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology

variable {n d : ℕ}

/-- Ordered blocks of consecutive point indices. -/
structure Blocks (n d : ℕ) where
  col : Fin n → Fin d
  mono : Monotone col
  onto : Function.Surjective col

/-- Every horizontal block diameter is less than every separating gap.
Within a block the point indices are ordered by height. -/
def tube (b : Blocks n d) : Set (Config n × Box n) :=
  {z | (∀ i j, b.col i = b.col j → i < j → (z.1.val i).2 < (z.1.val j).2) ∧
       (∀ i j k l, b.col i = b.col j → b.col k < b.col l →
        (z.1.val i).1 - (z.1.val j).1 < (z.1.val l).1 - (z.1.val k).1)}

variable {b c : Blocks n d} {z : Config n × Box n}

lemma tube_open (b : Blocks n d) : IsOpen (tube b) := by
  have ht (i : Fin n) : Continuous (fun z : Config n × Box n => z.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  unfold tube
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · repeat' apply isOpen_iInter_of_finite; intro
    exact isOpen_lt (continuous_snd.comp (ht _)) (continuous_snd.comp (ht _))
  · repeat' apply isOpen_iInter_of_finite; intro
    exact isOpen_lt ((continuous_fst.comp (ht _)).sub (continuous_fst.comp (ht _)))
      ((continuous_fst.comp (ht _)).sub (continuous_fst.comp (ht _)))

lemma tube_order (hz : z ∈ tube b) {i j} (h : b.col i < b.col j) :
    (z.1.val i).1 < (z.1.val j).1 := by
  simpa only [sub_self,sub_pos] using hz.2 i i i j rfl h

lemma tube_stage (hz : z ∈ tube b) : proj n z ∈ stage n d := by
  choose a ha using b.onto
  refine ⟨a,?_⟩
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((tube_order hz (show b.col (a i) < b.col (a j) by rwa [ha,ha])).ne eq)
  · exact h
  · exact False.elim ((tube_order hz (show b.col (a j) < b.col (a i) by rwa [ha,ha])).ne eq.symm)

/-- Equal block counts turn a refinement into equality, since both
partitions are ordered by the horizontal coordinate. -/
lemma refinement {u v : Fin n → Fin d} {x : Fin n → ℝ}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (xu : ∀ i j, u i < u j → x i < x j) (xv : ∀ i j, v i < v j → x i < x j)
    (h : ∀ i j, u i = u j → v i = v j) : u = v := by
  choose a ha using hu
  have eq (i : Fin n) : v (a (u i)) = v i := h _ _ (ha _)
  have onto : Function.Surjective (v ∘ a) := by
    intro j
    obtain ⟨i,rfl⟩ := hv j
    exact ⟨_,eq i⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  have sm : StrictMono (v ∘ a) := by
    intro i j ij
    refine lt_of_le_of_ne (le_of_not_gt ?_) (inj.ne ij.ne)
    intro bad
    exact (xu (a i) (a j) (by rwa [ha,ha])).not_gt (xv _ _ bad)
  funext i
  exact (congrFun sm.eq_id (u i)).symm.trans (eq i)

lemma same_columns (hz : z ∈ tube b) (s : Equiv.Perm (Fin n))
    (hs : relabel s z ∈ tube c) : b.col ∘ s = c.col := by
  let x := fun i => (z.1.val (s i)).1
  have h₁ : ∀ i j, (b.col ∘ s) i < (b.col ∘ s) j → x i < x j :=
    fun i j h => tube_order hz (i := s i) (j := s j) h
  have h₂ : ∀ i j, c.col i < c.col j → x i < x j :=
    fun i j h => tube_order hs h
  by_cases h : ∀ i j, b.col (s i) = b.col (s j) → c.col i = c.col j
  · exact refinement (b.onto.comp s.surjective) c.onto h₁ h₂ h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  apply Eq.symm
  apply refinement c.onto (b.onto.comp s.surjective) h₂ h₁
  intro k l kl
  by_contra bad
  change b.col (s k) ≠ b.col (s l) at bad
  rcases ne.lt_or_gt with a|a <;> rcases bad.lt_or_gt with t|t
  · exact (hz.2 _ _ _ _ eq.symm t).not_gt (hs.2 l k i j kl.symm a)
  · exact (hz.2 _ _ _ _ eq.symm t).not_gt (hs.2 k l i j kl a)
  · exact (hz.2 _ _ _ _ eq t).not_gt (hs.2 l k j i kl.symm a)
  · exact (hz.2 _ _ _ _ eq t).not_gt (hs.2 k l j i kl a)

lemma tube_unique (hz : z ∈ tube b) (s : Equiv.Perm (Fin n))
    (hs : relabel s z ∈ tube c) : s = Equiv.refl _ ∧ b = c := by
  have e := same_columns hz s hs
  have sm : StrictMono s := by
    intro i j ij
    have le : b.col (s i) ≤ b.col (s j) := by
      change (b.col ∘ s) i ≤ (b.col ∘ s) j
      rw [e]
      exact c.mono ij.le
    refine lt_of_not_ge fun ji => ?_
    have eq := le.antisymm (b.mono ji)
    have eq' : c.col i = c.col j := by rw [← e]; exact eq
    exact (hz.1 _ _ eq.symm (lt_of_le_of_ne ji (s.injective.ne ij.ne'))).not_gt
      (hs.1 i j eq' ij)
  have es : s = Equiv.refl _ := Equiv.ext (congrFun sm.eq_id)
  subst s
  refine ⟨rfl,?_⟩
  change b.col = c.col at e
  cases b; cases c
  congr

def chart (b : Blocks n d) (w : tube b) : Disk n := proj n w.val

lemma chart_embedding (b : Blocks n d) : IsOpenEmbedding (chart b) := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨(open_proj n).continuous.comp continuous_subtype_val,?_,
    (open_proj n).isOpenMap.comp (tube_open b).isOpenMap_subtype_val⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain ⟨s,rfl⟩ := (proj_eq x y).mp h
  obtain ⟨rfl,_⟩ := tube_unique hx s hy
  rfl


lemma disjoint_charts (h : b ≠ c) : Disjoint (Set.range (chart b)) (Set.range (chart c)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x,hx⟩,rfl⟩ ⟨⟨y,hy⟩,e⟩
  obtain ⟨s,rfl⟩ := (proj_eq x y).mp e.symm
  exact h (tube_unique hx s hy).2

lemma rank_exists (x : Fin n → ℝ) :
    ∃ (m : ℕ) (u : Fin n → Fin m), Function.Surjective u ∧
      (∀ i j, u i < u j ↔ x i < x j) ∧ (∀ i j, u i = u j ↔ x i = x j) := by
  classical
  let e := Fintype.orderIsoFinOfCardEq (Set.range x) rfl
  refine ⟨_,fun i => e.symm (Set.rangeFactorization x i),
    e.symm.surjective.comp Set.rangeFactorization_surjective,?_,?_⟩
  · intro i j
    exact e.symm.lt_iff_lt
  · intro i j
    exact e.symm.injective.eq_iff.trans Subtype.ext_iff

lemma count_columns {q : Config n} {m : ℕ} (u : Fin n → Fin m)
    (onto : Function.Surjective u)
    (eq : ∀ i j, u i = u j ↔ (q.val i).1 = (q.val j).1) :
    separated d q ↔ d ≤ m := by
  constructor
  · rintro ⟨a,ha⟩
    have inj : Function.Injective (u ∘ a) :=
      fun i j e => ha ((eq (a i) (a j)).mp e)
    simpa using Fintype.card_le_of_injective _ inj
  · intro h
    choose a ha using onto
    refine ⟨a ∘ Fin.castLE h,?_⟩
    intro i j e
    have v := (eq (a (Fin.castLE h i)) (a (Fin.castLE h j))).mpr e
    rw [ha,ha] at v
    exact Fin.castLE_injective h v

def core (b : Blocks n d) (z : Config n × Box n) :=
  ∀ i j, b.col i = b.col j → (z.1.val i).1 = (z.1.val j).1

lemma core_iff (hz : z ∈ tube b) :
    core b z ↔ proj n z ∉ stage n (d+1) := by
  constructor
  · intro he
    change ¬ separated (d+1) z.1
    rw [count_columns b.col b.onto (fun i j => ⟨he i j,fun e => by
      rcases lt_trichotomy (b.col i) (b.col j) with h|h|h
      · exact False.elim ((tube_order hz h).ne e)
      · exact h
      · exact False.elim ((tube_order hz h).ne e.symm)⟩)]
    omega
  · intro hn
    obtain ⟨m,u,hu,lt,eq⟩ := rank_exists (fun i => (z.1.val i).1)
    have hd := (count_columns (q := z.1) (d := d) u hu eq).mp (tube_stage hz)
    have hm : m = d := by
      change ¬ separated (d+1) z.1 at hn
      rw [count_columns u hu eq] at hn
      omega
    subst m
    have h : u = b.col := by
      apply refinement (x := fun i => (z.1.val i).1) hu b.onto
        (fun i j => (lt i j).mp) (fun _ _ => tube_order hz)
      intro i j e
      rcases lt_trichotomy (b.col i) (b.col j) with h|h|h
      · exact False.elim ((tube_order hz h).ne ((eq i j).mp e))
      · exact h
      · exact False.elim ((tube_order hz h).ne ((eq i j).mp e).symm)
    subst u
    exact fun i j => (eq i j).mp

lemma sorted_chart (z : Config n × Box n) (hd : separated d z.1)
    (hn : ¬ separated (d+1) z.1) :
    ∃ (b : Blocks n d) (s : Equiv.Perm (Fin n)), relabel s z ∈ tube b := by
  let f := fun i => toLex (z.1.val i)
  let s := Tuple.sort f
  let y := relabel s z
  have sm : StrictMono (f ∘ s) :=
    (Tuple.monotone_sort f).strictMono_of_injective
      ((toLex.injective.comp z.1.property).comp s.injective)
  have lex (i j : Fin n) (h : i < j) :
      (y.1.val i).1 < (y.1.val j).1 ∨
        (y.1.val i).1 = (y.1.val j).1 ∧ (y.1.val i).2 < (y.1.val j).2 :=
    Prod.Lex.toLex_lt_toLex.mp (sm h)
  obtain ⟨m,u,hu,lt,eq⟩ := rank_exists (fun i => (y.1.val i).1)
  have hm : m = d := by
    have e : ∀ k, separated k z.1 ↔ k ≤ m := fun k =>
      (perm_separated k z.1 s).trans (count_columns (q := y.1) u hu eq)
    rw [e] at hd hn
    omega
  subst m
  have mono : Monotone u := by
    intro i j h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    rcases lex i j h with a|a
    · exact ((lt _ _).mpr a).le
    · exact ((eq _ _).mpr a.1).le
  refine ⟨⟨u,mono,hu⟩,s,?_,?_⟩
  · intro i j e h
    exact ((lex i j h).resolve_left (not_lt_of_ge ((eq i j).mp e).ge)).2
  · intro i j k l e h
    change (y.1.val i).1 - (y.1.val j).1 < (y.1.val l).1 - (y.1.val k).1
    rw [(eq i j).mp e, sub_self, sub_pos]
    exact (lt k l).mp h

lemma cover_stratum :
    stage n d \ stage n (d+1) ⊆ ⋃ b : Blocks n d, Set.range (chart b) := by
  intro x
  induction x using Quot.ind with
  | _ z =>
    rintro ⟨hd,hn⟩
    obtain ⟨b,s,h⟩ := sorted_chart (d := d) z hd hn
    exact Set.mem_iUnion.mpr ⟨b,⟨relabel s z,h⟩,((proj_eq z _).mpr ⟨s,rfl⟩).symm⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology
open scoped unitInterval
variable {n d : ℕ}

namespace Blocks
variable (b : Blocks n d)

def anchor : Fin d ↪ Fin n :=
  ⟨Function.surjInv b.onto, Function.injective_surjInv b.onto⟩

@[simp] lemma col_anchor (j : Fin d) : b.col (b.anchor j) = j :=
  Function.surjInv_eq b.onto j

abbrev Free := {i : Fin n // i ∉ Set.range b.anchor}

lemma free_card : Nat.card b.Free = n - d := by
  classical
  change Nat.card (↥(Set.range b.anchor)ᶜ) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_range,
    Fintype.card_fin,Fintype.card_fin]

abbrev Normal := b.Free → ℝ

def offset (v : b.Normal) (i : Fin n) : ℝ := by
  classical
  exact if h : i ∉ Set.range b.anchor then v ⟨i,h⟩ else 0

@[simp] lemma offset_anchor (v : b.Normal) (j : Fin d) : b.offset v (b.anchor j) = 0 := by
  simp [offset]

@[simp] lemma offset_free (v : b.Normal) (i : b.Free) : b.offset v i.val = v i := by
  simp [offset,i.property]

lemma offset_cont (i : Fin n) : Continuous (fun v => b.offset v i) := by
  unfold offset
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

def normal (w : tube b) : b.Normal :=
  fun i => (w.val.1.val i.val).1 - (w.val.1.val (b.anchor (b.col i.val))).1

lemma point_cont (i : Fin n) : Continuous (fun w : tube b => w.val.1.val i) :=
  (continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

lemma normal_cont : Continuous b.normal :=
  continuous_pi fun _ => (continuous_fst.comp (b.point_cont _)).sub
    (continuous_fst.comp (b.point_cont _))

lemma recover (w : tube b) (i : Fin n) :
    b.offset (b.normal w) i = (w.val.1.val i).1 - (w.val.1.val (b.anchor (b.col i))).1 := by
  by_cases hi : i ∈ Set.range b.anchor
  · obtain ⟨j,rfl⟩ := hi
    simp
  · exact b.offset_free (b.normal w) ⟨i,hi⟩

lemma normal_zero (w : tube b) :
    b.normal w = 0 ↔ proj n w.val ∉ stage n (d+1) := by
  rw [← core_iff w.property]
  constructor
  · intro h i j e
    have hi := b.recover w i
    have hj := b.recover w j
    rw [h,e] at hi
    rw [h] at hj
    simp [offset] at hi hj
    linarith
  · intro hc
    funext i
    exact sub_eq_zero.mpr (hc _ _ (by simp))

def width (v : b.Normal) : ℝ := 1 + 4 * ∑ i : Fin n, |b.offset v i|

lemma width_cont : Continuous b.width := by
  unfold width
  exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (b.offset_cont i).abs))

def point (v : b.Normal) (i : Fin n) : ℝ × ℝ :=
  (b.width v * (b.col i).val + b.offset v i, i.val)

lemma point_gap (v : b.Normal) (i j k l : Fin n)
    (e : b.col i = b.col j) (h : b.col k < b.col l) :
    (b.point v i).1 - (b.point v j).1 < (b.point v l).1 - (b.point v k).1 := by
  let R := ∑ i : Fin n, |b.offset v i|
  have bound (a : Fin n) : -R ≤ b.offset v a ∧ b.offset v a ≤ R :=
    abs_le.mp (Finset.single_le_sum (f := fun i => |b.offset v i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ a))
  have pos : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have le : ((b.col k).val : ℝ) + 1 ≤ (b.col l).val := by
    exact_mod_cast (show (b.col k).val + 1 ≤ (b.col l).val from h)
  have hw : b.width v = 1 + 4 * R := rfl
  have big := mul_le_mul_of_nonneg_left le (show 0 ≤ b.width v by linarith)
  simp only [point,e]
  linarith [(bound i).2,(bound j).1,(bound l).1,(bound k).2]

lemma point_vertical (v : b.Normal) (i j : Fin n) (h : i < j) :
    (b.point v i).2 < (b.point v j).2 := by
  change (i.val : ℝ) < j.val
  exact_mod_cast (show i.val < j.val from h)

lemma point_inj (v : b.Normal) : Function.Injective (b.point v) := by
  intro i j e
  apply Fin.ext
  have h : (i.val : ℝ) = j.val := congrArg Prod.snd e
  exact_mod_cast h

def slice (v : b.Normal) (t : Box n) : tube b :=
  ⟨(⟨b.point v,b.point_inj v⟩,t),fun i j _ => b.point_vertical v i j,b.point_gap v⟩

lemma slice_cont : Continuous (fun q : b.Normal × Box n => b.slice q.1 q.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ continuous_snd
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (((b.width_cont.comp continuous_fst).mul continuous_const).add
    ((b.offset_cont i).comp continuous_fst)).prodMk continuous_const

@[simp] lemma normal_slice (v : b.Normal) (t : Box n) :
    b.normal (b.slice v t) = v := by
  funext i
  change (b.point v i.val).1 - (b.point v (b.anchor (b.col i.val))).1 = _
  simp [point]

end Blocks
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Blocks
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology
open scoped unitInterval
variable {n d : ℕ} (b : Blocks n d)

def mix (t : I) (x y : ℝ) := (1-t.val)*x+t.val*y

lemma mix_lt (t : I) {x y z w : ℝ} (h : x < y) (k : z < w) :
    mix t x z < mix t y w := by
  unfold mix
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [← ht]
    simpa
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left k ht)

lemma mix_sub (t : I) (x y z w : ℝ) :
    mix t x y - mix t z w = mix t (x-z) (y-w) := by unfold mix; ring

def motion (t : I) (w : tube b) (i : Fin n) : ℝ × ℝ :=
  (mix t (w.val.1.val i).1 (b.point (b.normal w) i).1,
   mix t (w.val.1.val i).2 (b.point (b.normal w) i).2)

lemma motion_vertical (t : I) (w : tube b) (i j : Fin n)
    (e : b.col i = b.col j) (h : i < j) :
    (b.motion t w i).2 < (b.motion t w j).2 :=
  mix_lt t (w.property.1 i j e h) (b.point_vertical _ i j h)

lemma motion_gap (t : I) (w : tube b) (i j k l : Fin n)
    (e : b.col i = b.col j) (h : b.col k < b.col l) :
    (b.motion t w i).1 - (b.motion t w j).1 <
      (b.motion t w l).1 - (b.motion t w k).1 := by
  simp only [motion,mix_sub]
  exact mix_lt t (w.property.2 i j k l e h) (b.point_gap _ i j k l e h)

lemma motion_inj (t : I) (w : tube b) : Function.Injective (b.motion t w) := by
  have ne (i j : Fin n) (lt : i < j) : b.motion t w i ≠ b.motion t w j := by
    intro h
    rcases (b.mono lt.le).eq_or_lt with e|e
    · exact (b.motion_vertical t w i j e lt).ne (congrArg Prod.snd h)
    · have gap := b.motion_gap t w i i i j rfl e
      rw [h,sub_self] at gap
      exact lt_irrefl _ gap
  intro i j h
  exact le_antisymm (le_of_not_gt fun lt => ne j i lt h.symm)
    (le_of_not_gt fun lt => ne i j lt h)

def deform (t : I) (w : tube b) : tube b :=
  ⟨(⟨b.motion t w,b.motion_inj t w⟩,w.val.2),b.motion_vertical t w,b.motion_gap t w⟩

lemma deform_cont : Continuous (fun p : I × tube b => b.deform p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h : Continuous (fun p : I × tube b => b.point (b.normal p.2) i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp
        (b.slice_cont.comp ((b.normal_cont.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))))
  have ht : Continuous (fun p : I × tube b => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hw := (b.point_cont i).comp (continuous_snd (X := I))
  exact (((continuous_const.sub ht).mul (continuous_fst.comp hw)).add
    (ht.mul (continuous_fst.comp h))).prodMk
    (((continuous_const.sub ht).mul (continuous_snd.comp hw)).add
    (ht.mul (continuous_snd.comp h)))

@[simp] lemma deform_zero (w : tube b) : b.deform 0 w = w := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  change b.motion 0 w i = w.val.1.val i
  simp [motion,mix]

@[simp] lemma deform_one (w : tube b) :
    b.deform 1 w = b.slice (b.normal w) w.val.2 := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  change b.motion 1 w i = b.point (b.normal w) i
  simp [motion,mix]

@[simp] lemma deform_slice (v : b.Normal) (a : Box n) (t : I) :
    b.deform t (b.slice v a) = b.slice v a := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  change b.motion t (b.slice v a) i = b.point v i
  simp only [motion,normal_slice]
  change (mix t (b.point v i).1 (b.point v i).1,mix t (b.point v i).2 (b.point v i).2) = _
  ext <;> simp only [mix] <;> ring

@[simp] lemma normal_deform (t : I) (w : tube b) :
    b.normal (b.deform t w) = b.normal w := by
  funext i
  let j := b.anchor (b.col i.val)
  have h : (b.point (b.normal w) i.val).1 - (b.point (b.normal w) j).1 = b.normal w i :=
    congrFun (b.normal_slice (b.normal w) w.val.2) i
  change (b.motion t w i.val).1 - (b.motion t w j).1 = _
  simp only [motion,mix_sub,h]
  change mix t (b.normal w i) (b.normal w i) = _
  unfold mix
  ring

lemma deform_stage (t : I) (w : tube b) :
    proj n (b.deform t w).val ∈ stage n (d+1) ↔ proj n w.val ∈ stage n (d+1) := by
  apply not_iff_not.mp
  rw [← b.normal_zero,← b.normal_zero,b.normal_deform]

lemma deform_face (t : I) (w : tube b) :
    Face (proj n (b.deform t w).val) ↔ Face (proj n w.val) := Iff.rfl

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Blocks

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Blocks
open Bar
variable {n d : ℕ}

def size (b : Blocks n d) (j : Fin d) :=
  (Finset.univ.filter fun i => b.col i = j).card

lemma size_pos (b : Blocks n d) (j : Fin d) : 0 < b.size j :=
  Finset.card_pos.mpr ⟨b.anchor j,by simp⟩

lemma size_sum (b : Blocks n d) : ∑ j, b.size j = n := by
  simpa [size] using Finset.sum_card_fiberwise_eq_card_filter
    Finset.univ Finset.univ b.col

def word (b : Blocks n d) : {w // Pure n d w} :=
  ⟨List.ofFn b.size,by
    refine ⟨?_,by rw [Fin.sum_ofFn,b.size_sum],List.length_ofFn⟩
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact b.size_pos j⟩

lemma col_le_of_size_eq {b c : Blocks n d} (e : b.size = c.size) (i : Fin n) :
    b.col i ≤ c.col i := by
  by_contra! h
  let t := Finset.Iic (c.col i)
  have eq : (Finset.univ.filter (fun j => b.col j ∈ t)).card =
      (Finset.univ.filter (fun j => c.col j ∈ t)).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter,← Finset.sum_card_fiberwise_eq_card_filter]
    change ∑ j ∈ t, b.size j = ∑ j ∈ t, c.size j
    rw [e]
  apply eq.not_lt
  apply Finset.card_lt_card
  constructor
  · intro j hj
    have le := Finset.mem_Iic.mp (Finset.mem_filter.mp hj).2
    have ji : j ≤ i := le_of_not_gt fun lt => h.not_ge ((b.mono lt.le).trans le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Iic.mpr (c.mono ji)⟩
  · intro hs
    exact h.not_ge (Finset.mem_Iic.mp (Finset.mem_filter.mp
      (hs (show i ∈ Finset.univ.filter (fun j => c.col j ∈ t) by simp [t]))).2)

lemma word_injective : Function.Injective (word (n := n) (d := d)) := by
  intro b c h
  have e : b.size = c.size := List.ofFn_injective (congrArg Subtype.val h)
  have eq : b.col = c.col := funext fun i =>
    (col_le_of_size_eq e i).antisymm (col_le_of_size_eq e.symm i)
  cases b; cases c
  congr

lemma realize_sizes (f : Fin d → ℕ) (hp : ∀ i, 0 < f i) (hs : ∑ i, f i = n) :
    ∃ b : Blocks n d, b.size = f := by
  let T := Σₗ j : Fin d, Fin (f j)
  have hc : Fintype.card T = n := by
    simp [T,Fintype.card_lex,Fintype.card_sigma,hs]
  let e := Fintype.orderIsoFinOfCardEq T hc
  let col : Fin n → Fin d := fun i => (e i).1
  have mono : Monotone col := by
    intro i j h
    rcases Sigma.Lex.le_def.mp (e.monotone h) with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  have onto : Function.Surjective col := by
    intro j
    refine ⟨e.symm ⟨j,⟨0,hp j⟩⟩,?_⟩
    exact congrArg (fun a : T => a.1) (e.apply_symm_apply ⟨j,⟨0,hp j⟩⟩)
  refine ⟨⟨col,mono,onto⟩,?_⟩
  funext j
  change (Finset.univ.filter fun i => col i = j).card = f j
  rw [← Fintype.card_subtype]
  let g : Fin (f j) → {i // col i = j} := fun k => ⟨e.symm ⟨j,k⟩,congrArg (fun a : T => a.1) (e.apply_symm_apply ⟨j,k⟩)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      have eq : (⟨j,x⟩ : T) = ⟨j,y⟩ := e.symm.injective (congrArg Subtype.val h)
      exact Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq
    · rintro ⟨i,hi⟩
      obtain ⟨⟨l,k⟩,rfl⟩ := e.symm.surjective i
      have hl : l = j := (congrArg (fun a : T => a.1) (e.apply_symm_apply ⟨l,k⟩)).symm.trans hi
      subst l
      exact ⟨k,rfl⟩
  exact (Fintype.card_of_bijective bij).symm.trans (Fintype.card_fin _)

lemma word_surjective : Function.Surjective (word (n := n) (d := d)) := by
  rintro ⟨w,hp,hs,hl⟩
  subst d
  have s : ∑ i, w.get i = n := by rw [← Fin.sum_ofFn,List.ofFn_get,hs]
  obtain ⟨b,hb⟩ := realize_sizes w.get (fun i => hp _ (List.get_mem _ _)) s
  refine ⟨b,Subtype.ext ?_⟩
  change List.ofFn b.size = w
  rw [hb,List.ofFn_get]

def wordEquiv (n d : ℕ) : Blocks n d ≃ {w // Pure n d w} :=
  Equiv.ofBijective word ⟨word_injective,word_surjective⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Blocks

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology TopologicalSpace
open scoped unitInterval

def tubes (n d : ℕ) : Set (stage n d) :=
  Subtype.val ⁻¹' ⋃ b : Blocks n d, Set.range (chart b)

def punctured (n d : ℕ) : Set (stage n d) :=
  Subtype.val ⁻¹' stage n (d+1)

lemma tubes_open (n d : ℕ) : IsOpen (tubes n d) :=
  (isOpen_iUnion fun b => (chart_embedding b).isOpen_range).preimage continuous_subtype_val

lemma punctured_open (n d : ℕ) : IsOpen (punctured n d) :=
  (stage_open _ _).preimage continuous_subtype_val

lemma cover (n d : ℕ) : tubes n d ∪ punctured n d = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x ∈ punctured n d
  · exact Or.inr h
  · exact Or.inl (cover_stratum (show x.val ∈ stage n d \ stage n (d+1) from
      ⟨x.property,h⟩))

lemma separator (n d : ℕ) :
    ∃ f : C(stage n d,I), (∀ x, x ∉ punctured n d → f x = 0) ∧
      (∀ x, x ∉ tubes n d → f x = 1) := by
  let := diskHausdorff n
  let := diskLC n
  let : SecondCountableTopology (Disk n) := (open_proj n).secondCountableTopology
  have hd : Disjoint (punctured n d)ᶜ (tubes n d)ᶜ := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ tubes n d ∪ punctured n d := by rw [cover]; trivial
    exact h.elim hy hx
  obtain ⟨f,h₀,h₁,hi⟩ := exists_continuous_zero_one_of_isClosed
    (punctured_open n d).isClosed_compl (tubes_open n d).isClosed_compl hd
  exact ⟨⟨fun x => ⟨f x,hi x⟩,f.continuous.subtype_mk _⟩,
    fun _ h => Subtype.ext (h₀ h),fun _ h => Subtype.ext (h₁ h)⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube Topology Bar
open scoped unitInterval
variable {n d : ℕ}

instance : Finite (Blocks n d) := by
  apply Finite.of_injective (Blocks.col (n := n) (d := d))
  intro a b h
  cases a; cases b
  congr

lemma finite_words (n d : ℕ) : Finite {w // Pure n d w} :=
  Finite.of_equiv _ (Blocks.wordEquiv n d)

def chartUnion (w : Σ b : Blocks n d, tube b) : tubes n d :=
  ⟨⟨chart w.1 w.2,tube_stage w.2.property⟩,Set.mem_iUnion.mpr ⟨w.1,w.2,rfl⟩⟩

lemma chartUnion_bijective : Function.Bijective (chartUnion (n := n) (d := d)) := by
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ eq
    have e : chart b x = chart c y := congrArg (fun z : tubes n d => z.val.val) eq
    have h : b = c := by
      by_contra ne
      exact Set.disjoint_left.mp (disjoint_charts ne) ⟨x,e⟩ ⟨y,rfl⟩
    subst c
    rw [(chart_embedding b).injective e]
  · rintro ⟨⟨x,hx⟩,h⟩
    obtain ⟨b,y,rfl⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ b : Blocks n d, Set.range (chart b) from h)
    exact ⟨⟨b,y⟩,rfl⟩

def chartHomeo (n d : ℕ) : (Σ b : Blocks n d, tube b) ≃ₜ tubes n d :=
  (Equiv.ofBijective chartUnion chartUnion_bijective).toHomeomorphOfContinuousOpen
    (continuous_sigma fun b => ((chart_embedding b).continuous.subtype_mk _).subtype_mk _)
    (isOpenMap_sigma.mpr fun b => ((chart_embedding b).isOpenMap.subtype_mk _).subtype_mk _)

lemma chart_punctured (b : Blocks n d) (w : tube b) :
    (chartHomeo n d ⟨b,w⟩).val ∈ punctured n d ↔ b.normal w ≠ 0 := by
  rw [Ne, b.normal_zero,not_not]
  rfl

lemma chart_wall (b : Blocks n d) (w : tube b) :
    Face (chartHomeo n d ⟨b,w⟩).val.val ↔
      ∃ i, w.val.2 i = 0 ∨ w.val.2 i = 1 := Iff.rfl

/-- Dimension of the normal coordinates together with the label cube. -/
lemma local_dimension (b : Blocks n d) :
    Nat.card (b.Free ⊕ Fin n) = 2*n-d := by
  have le : d ≤ n := by simpa using Fintype.card_le_of_surjective _ b.onto
  rw [Nat.card_sum,b.free_card,Nat.card_fin]
  omega

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Topology JointGeometry.SpaceCofibers.Specs
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] (U : Set X)

def incl : BasedMap (Cube.plus U) (Cube.plus X) :=
  ⟨⟨Sum.map Subtype.val id,continuous_subtype_val.sumMap continuous_id⟩,rfl⟩

abbrev Rel := mappingCone (incl U)
def pt (x : X) : Rel U := coneInclusion (incl U) (.inl x)
def ray (t : I) (u : U) : Rel U := coneCylinder (incl U) (t,.inl u)

lemma pt_cont : Continuous (pt U) :=
  (coneInclusion (incl U)).hom.continuous.comp continuous_inl

lemma ray_cont : Continuous (fun z : I × U => ray U z.1 z.2) :=
  (coneCylinder (incl U)).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))

@[simp] lemma ray_zero (u : U) : ray U 0 u = pt U u.val := coneCylinder_zero _ _
@[simp] lemma ray_one (u : U) : ray U 1 u = (Rel U).point := coneCylinder_one _ _

variable {Y : BasedSpace.{0}}

def raw (f : X → Y) (g : I → U → Y) : (X ⊕ Unit) ⊕ I × (U ⊕ Unit) → Y :=
  Sum.elim (Sum.elim f (fun _ => Y.point))
    (fun z => Sum.elim (g z.1) (fun _ => Y.point) z.2)

lemma respects {f : X → Y} {g : I → U → Y}
    (h₀ : ∀ x, g 0 x = f x.val) (h₁ : ∀ x, g 1 x = Y.point) :
    ∀ a b, coneRel (incl U) a b → raw U f g a = raw U f g b := by
  intro a b r
  cases r with
  | bottom x => cases x with
    | inl x => exact h₀ x
    | inr => rfl
  | top x => cases x with
    | inl x => exact h₁ x
    | inr => rfl
  | base => rfl

lemma raw_cont {K : Type} [TopologicalSpace K] {f : K → X → Y} {g : K → I → U → Y}
    (hf : Continuous (fun z : K × X => f z.1 z.2))
    (hg : Continuous (fun z : K × I × U => g z.1 z.2.1 z.2.2)) :
    Continuous (fun z : K × ((X ⊕ Unit) ⊕ I × (U ⊕ Unit)) => raw U (f z.1) (g z.1) z.2) := by
  apply (Homeomorph.prodSumDistrib (X := K) (Y := X ⊕ Unit)
    (Z := I × (U ⊕ Unit))).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · apply (Homeomorph.prodSumDistrib (X := K) (Y := X) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨hf,continuous_const⟩
  · apply (Homeomorph.prodAssoc K I (U ⊕ Unit)).isQuotientMap.continuous_iff.mpr
    apply (Homeomorph.prodSumDistrib (X := K × I) (Y := U) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨hg.comp (Homeomorph.prodAssoc K I U).continuous,continuous_const⟩

def desc (f : X → Y) (g : I → U → Y)
    (hf : Continuous f) (hg : Continuous (fun z : I × U => g z.1 z.2))
    (h₀ : ∀ x, g 0 x = f x.val) (h₁ : ∀ x, g 1 x = Y.point) :
    BasedMap (Rel U) Y := by
  have hc := raw_cont U (K := Unit) (f := fun _ => f) (g := fun _ => g)
    (hf.comp continuous_snd) (hg.comp continuous_snd)
  exact ⟨⟨Quot.lift _ (respects U h₀ h₁),continuous_quot_lift _
    (hc.comp ((continuous_const (y := ())).prodMk continuous_id))⟩,rfl⟩

variable {U}
def Flow (f : I → X → Rel U) (g : I → I → U → Rel U)
    (F : BasedMap (Rel U) (Rel U)) : Prop :=
  ∃ H : C(I × Rel U,Rel U), (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = F x) ∧
    (∀ t, H (t,(Rel U).point) = (Rel U).point) ∧
    (∀ t x, H (t,pt U x) = f t x) ∧ (∀ t s x, H (t,ray U s x) = g t s x)

lemma Flow.homotopy {f : I → X → Rel U} {g : I → I → U → Rel U}
    {F : BasedMap (Rel U) (Rel U)} (h : Flow f g F) :
    F.hom.HomotopicRel (BasedMap.id (Rel U)).hom {(Rel U).point} := by
  obtain ⟨H,h₀,h₁,hp,_⟩ := h
  apply ContinuousMap.HomotopicRel.symm
  exact ⟨{ toFun := H
           continuous_toFun := H.continuous
           map_zero_left := h₀
           map_one_left := h₁
           prop' := by rintro t x (rfl : x = (Rel U).point); exact hp t }⟩

lemma check_homotopy (f : I → X → Rel U) (g : I → I → U → Rel U)
    (hf : Continuous (fun z : I × X => f z.1 z.2))
    (hg : Continuous (fun z : I × I × U => g z.1 z.2.1 z.2.2))
    (h₀ : ∀ t x, g t 0 x = f t x.val) (h₁ : ∀ t x, g t 1 x = (Rel U).point)
    (start : ∀ x, f 0 x = pt U x) (start' : ∀ t u, g 0 t u = ray U t u)
    (F : BasedMap (Rel U) (Rel U))
    (finish : ∀ x, f 1 x = F (pt U x)) (finish' : ∀ t u, g 1 t u = F (ray U t u)) :
    Flow f g F := by
  let H : I × Rel U → Rel U := fun z => Quot.lift _ (respects U (h₀ z.1) (h₁ z.1)) z.2
  have hc : Continuous H := by
    apply (isQuotientMap_quot_mk (r := coneRel (incl U))).continuous_lift_prod_right
    exact raw_cont U (f := f) (g := g) hf hg
  refine ⟨⟨H,hc⟩,?_,?_,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩





  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with (x|⟨⟩)|⟨t,x|⟨⟩⟩
      · exact start x
      · rfl
      · exact start' t x
      · exact (coneCylinder_point (incl U) t).symm
  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with (x|⟨⟩)|⟨t,x|⟨⟩⟩
      · exact finish x
      · exact F.point_eq.symm
      · exact finish' t x
      · exact (congrArg F (coneCylinder_point (incl U) t) |>.trans F.point_eq).symm



end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Topology JointGeometry.SpaceCofibers.Specs Filter
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {U T : Set X}

/-- At points outside U we need a collar on which no sliding occurs.
Outside T we need one on which the slide reaches the cone point. -/
structure Cut (U T : Set X) where
  c : C(X,I)
  op : IsOpen U
  ot : IsOpen T
  low : ∀ x, x ∉ U → ∀ᶠ y in 𝓝 x, c y = 0
  high : ∀ x, x ∉ T → ∀ᶠ y in 𝓝 x, c y = 1

lemma makeCut (op : IsOpen U) (ot : IsOpen T) (f : C(X,I))
    (h₀ : ∀ x, x ∉ U → f x = 0) (h₁ : ∀ x, x ∉ T → f x = 1) :
    Nonempty (Cut U T) := by
  let g := fun x => min 1 (max 0 (3 * (f x).val - 1))
  have hg : Continuous g := by unfold g; fun_prop
  have hi (x) : g x ∈ I :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  refine ⟨⟨⟨fun x => ⟨g x,hi x⟩,hg.subtype_mk _⟩,op,ot,?_,?_⟩⟩
  · intro x hx
    have h : ∀ᶠ y in 𝓝 x, (f y).val < 1/3 :=
      (f.continuous.subtype_val.continuousAt (x := x)).eventually
        (gt_mem_nhds (by dsimp only; rw [h₀ x hx]; norm_num))
    filter_upwards [h] with y hy
    apply Subtype.ext
    change min (1 : ℝ) (max 0 (3 * (f y).val - 1)) = 0
    rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  · intro x hx
    have h : ∀ᶠ y in 𝓝 x, 2/3 < (f y).val :=
      (f.continuous.subtype_val.continuousAt (x := x)).eventually
        (lt_mem_nhds (by dsimp only; rw [h₁ x hx]; norm_num))
    filter_upwards [h] with y hy
    apply Subtype.ext
    change min (1 : ℝ) (max 0 (3 * (f y).val - 1)) = 1
    rw [min_eq_left (le_max_of_le_right (by linarith))]

variable (a : Cut U T)

def Cut.pull {Z : Type} [TopologicalSpace Z] (j : C(Z,X)) :
    Cut (j ⁻¹' U) (j ⁻¹' T) :=
  ⟨a.c.comp j,a.op.preimage j.continuous,a.ot.preimage j.continuous,
    fun _ hx => j.continuous.continuousAt.eventually (a.low _ hx),
    fun _ hx => j.continuous.continuousAt.eventually (a.high _ hx)⟩

lemma patch {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {S : Set Z}
    (ho : IsOpen S) (f : Z → W) (g : Z → W) (hg : Continuous g)
    (hi : Continuous (fun z : S => f z.val))
    (he : ∀ x, x ∉ S → ∀ᶠ y in 𝓝 x, g y = f y) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ S
  · exact (continuousOn_iff_continuous_domRestrict.mpr hi).continuousAt (ho.mem_nhds hx)
  · exact hg.continuousAt.congr_of_eventuallyEq ((he x hx).mono fun _ e => e.symm)

def move (t : I) (x : X) : Rel U := by
  classical
  exact if h : x ∈ U then ray U (min t (a.c x)) ⟨x,h⟩ else pt U x

lemma move_in (t : I) (x : U) : move a t x.val = ray U (min t (a.c x.val)) x := by
  simp [move,x.property]

lemma move_cont : Continuous (fun z : I × X => move a z.1 z.2) := by
  apply patch (a.op.preimage (continuous_snd (X := I))) _
    (fun z => pt U z.2) ((pt_cont U).comp continuous_snd)
  · let S := (Prod.snd : I × X → X) ⁻¹' U
    let u : S → U := fun z => ⟨z.val.2,z.property⟩
    have hu : Continuous u := continuous_subtype_val.snd.subtype_mk _
    apply ((ray_cont U).comp ((continuous_subtype_val.fst.min
      (a.c.continuous.comp continuous_subtype_val.snd)).prodMk hu)).congr
    intro z
    exact (move_in a z.val.1 (u z)).symm
  · intro x hx
    filter_upwards [continuous_snd.continuousAt.eventually (a.low x.2 hx)] with y hy
    unfold move
    split
    · rw [hy,min_eq_right (show (0 : I) ≤ y.1 from bot_le),ray_zero]
    · rfl

lemma move_zero (x : X) : move a 0 x = pt U x := by
  unfold move
  split
  · rw [min_eq_left (show (0 : I) ≤ a.c x from bot_le),ray_zero]
  · rfl

def up (t s : I) (x : U) := ray U (max s (min t (a.c x.val))) x

lemma move_homotopy (F : BasedMap (Rel U) (Rel U))
    (h : ∀ x, move a 1 x = F (pt U x))
    (k : ∀ s x, up a 1 s x = F (ray U s x)) :
    Flow (move a) (up a) F := by
  apply check_homotopy (move a) (up a) (move_cont a) _ _ _ (move_zero a) _ F h k
  · exact (ray_cont U).comp ((continuous_snd.fst.max (continuous_fst.min
      (a.c.continuous.comp (continuous_subtype_val.comp continuous_snd.snd)))).prodMk
      continuous_snd.snd)
  · intro t x
    rw [move_in,up,max_eq_right (show (0 : I) ≤ _ from bot_le)]
  · intro t x
    rw [up,max_eq_left (show _ ≤ (1 : I) from le_top),ray_one]
  · intro s x
    rw [up,min_eq_left (show (0 : I) ≤ _ from bot_le),max_eq_left (show (0 : I) ≤ s from bot_le)]

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Topology JointGeometry.SpaceCofibers.Specs Filter
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {U T : Set X}

abbrev overlap (U T : Set X) : Set T := Subtype.val ⁻¹' U
def forget (U T : Set X) (x : overlap U T) : U := ⟨x.val.val,x.property⟩

def extend (U T : Set X) : BasedMap (Rel (overlap U T)) (Rel U) :=
  desc _ (fun x => pt U x.val) (fun t x => ray U t (forget U T x))
    ((pt_cont U).comp continuous_subtype_val)
    ((ray_cont U).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
    (fun _ => ray_zero _ _) (fun _ => ray_one _ _)

lemma extend_pt (x : T) : extend U T (pt _ x) = pt U x.val := rfl
lemma extend_ray (t : I) (u : overlap U T) :
    extend U T (ray _ t u) = ray U t (forget U T u) := rfl

variable (a : Cut U T)

def small : Cut (overlap U T) (Subtype.val ⁻¹' T) :=
  a.pull (⟨Subtype.val,continuous_subtype_val⟩ : C(T,X))

lemma in_U {x : X} (h : a.c x = 1) : x ∈ U := by
  by_contra hx
  exact zero_ne_one ((a.low x hx).self_of_nhds.symm.trans h)

lemma full_move {x : X} (h : a.c x = 1) : move a 1 x = (Rel U).point := by
  unfold move
  rw [dite_eq_left (in_U a h),h,min_self,ray_one]

lemma full_up {x : U} (h : a.c x.val = 1) (t : I) :
    up a 1 t x = (Rel U).point := by
  rw [up,h,min_self,max_eq_right (show t ≤ (1 : I) from le_top),ray_one]

def localPt (x : X) : Rel (overlap U T) := by
  classical
  exact if hx : x ∈ T then move (small a) 1 ⟨x,hx⟩ else (Rel (overlap U T)).point

def localRay (t : I) (x : U) : Rel (overlap U T) := by
  classical
  exact if hx : x.val ∈ T then up (small a) 1 t ⟨⟨x.val,hx⟩,x.property⟩
    else (Rel (overlap U T)).point

lemma localPt_in (x : T) : localPt a x.val = move (small a) 1 x := by
  simp [localPt,x.property]

lemma localRay_in (t : I) (x : overlap U T) :
    localRay a t (forget U T x) = up (small a) 1 t x := by
  simp [localRay,forget,x.val.property]

lemma localPt_cont : Continuous (localPt a) := by
  apply patch a.ot _ (fun _ => (Rel (overlap U T)).point) continuous_const
  · simp_rw [localPt_in]
    exact (move_cont (small a)).comp (continuous_const.prodMk continuous_id)
  · intro x hx
    filter_upwards [a.high x hx] with y hy
    unfold localPt
    split
    · exact (full_move (small a) (x := ⟨y,by assumption⟩) hy).symm
    · rfl

lemma localRay_cont : Continuous (fun z : I × U => localRay a z.1 z.2) := by
  let S := {z : I × U | z.2.val ∈ T}
  have op : IsOpen S := a.ot.preimage (continuous_subtype_val.comp continuous_snd)
  apply patch op _ (fun _ => (Rel (overlap U T)).point) continuous_const
  · let u : S → overlap U T := fun z => ⟨⟨z.val.2.val,z.property⟩,z.val.2.property⟩
    have hu : Continuous u :=
      ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _).subtype_mk _
    have hc := (small a).c.continuous.comp (continuous_subtype_val.comp hu)
    apply ((ray_cont (overlap U T)).comp ((continuous_subtype_val.fst.max
      ((continuous_const (y := (1 : I))).min hc)).prodMk hu)).congr
    intro z
    exact (localRay_in a z.val.1 (u z)).symm
  · intro x hx
    have h : ∀ᶠ y : I × U in 𝓝 x, a.c y.2.val = 1 :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (a.high x.2.val hx)
    filter_upwards [h] with y hy
    unfold localRay
    split
    · exact (full_up (small a) (x := ⟨⟨y.2.val,by assumption⟩,y.2.property⟩) hy y.1).symm
    · rfl

def retract : BasedMap (Rel U) (Rel (overlap U T)) :=
  desc _ (localPt a) (localRay a) (localPt_cont a) (localRay_cont a)
    (by
      intro x
      by_cases h : x.val ∈ T
      · let y : overlap U T := ⟨⟨x.val,h⟩,x.property⟩
        change localRay a 0 (forget U T y) = localPt a y.val.val
        rw [localRay_in,localPt_in,move_in,up,max_eq_right (show (0 : I) ≤ _ from bot_le)]
      · simp [localPt,localRay,h])
    (by
      intro x
      unfold localRay
      split
      · rw [up,max_eq_left (show _ ≤ (1 : I) from le_top),ray_one]
      · rfl)

lemma retract_pt (x : X) : retract a (pt U x) = localPt a x := rfl
lemma retract_ray (t : I) (x : U) : retract a (ray U t x) = localRay a t x := rfl

lemma flows :
    Flow (move (small a)) (up (small a)) ((retract a).comp (extend U T)) ∧
    Flow (move a) (up a) ((extend U T).comp (retract a)) := by

  refine ⟨move_homotopy (small a) _ ?_ ?_,move_homotopy a _ ?_ ?_⟩
  · intro x
    exact (localPt_in a x).symm
  · intro t x
    exact (localRay_in a t x).symm
  · intro x
    change move a 1 x = extend U T (localPt a x)
    by_cases h : x ∈ T
    · rw [localPt_in a (⟨x,h⟩ : T)]
      by_cases k : x ∈ U
      · let y : overlap U T := ⟨⟨x,h⟩,k⟩
        rw [move_in (small a) 1 y,extend_ray]
        exact move_in a 1 (forget U T y)
      · unfold move
        rw [dite_eq_right k,dite_eq_right (show (⟨x,h⟩ : T) ∉ overlap U T from k),extend_pt]
    · rw [full_move a (a.high x h).self_of_nhds,localPt,dite_eq_right h]
      exact (extend U T).point_eq.symm
  · intro t x
    change up a 1 t x = extend U T (localRay a t x)
    by_cases h : x.val ∈ T
    · let y : overlap U T := ⟨⟨x.val,h⟩,x.property⟩
      change up a 1 t x = extend U T (localRay a t (forget U T y))
      rw [localRay_in,up,up,extend_ray]
      rfl
    · rw [full_up a (a.high x.val h).self_of_nhds,localRay,dite_eq_right h]
      exact (extend U T).point_eq.symm

include a in
theorem excision : HasBasedInverse (extend U T) :=
  ⟨retract a,(flows a).1.homotopy,(flows a).2.homotopy⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Topology JointGeometry.SpaceCofibers.Specs
open scoped unitInterval
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- Functoriality in a map with the pulled back subspace. -/
def induced (U : Set X) (j : C(Z,X)) : BasedMap (Rel (j ⁻¹' U)) (Rel U) :=
  desc _ (fun z => pt U (j z)) (fun t z => ray U t ⟨j z.val,z.property⟩)
    ((pt_cont U).comp j.continuous)
    ((ray_cont U).comp (continuous_fst.prodMk
      ((j.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
    (fun _ => ray_zero _ _) (fun _ => ray_one _ _)

def restrict (T : Set X) (j : C(Z,X)) : C(↥(j ⁻¹' T),T) :=
  ⟨fun z => ⟨j z.val,z.property⟩,(j.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma extend_natural (U T : Set X) (j : C(Z,X))
    (z : Rel (overlap (j ⁻¹' U) (j ⁻¹' T))) :
    induced U j (extend _ _ z) =
      extend U T (induced (overlap U T) (restrict T j) z) := by
  induction z using Quot.ind with
  | _ v => rcases v with (x|⟨⟩)|⟨t,x|⟨⟩⟩ <;> rfl

def excisePair (U T : Set X) (j : C(Z,X)) :
    BasedMap (mappingCone (induced (overlap U T) (restrict T j)))
      (mappingCone (induced U j)) :=
  coneSquare _ _ (extend (j ⁻¹' U) (j ⁻¹' T)) (extend U T) (extend_natural U T j)

def stageCut (n d : ℕ) : Cut (punctured n d) (tubes n d) :=
  (makeCut (punctured_open n d) (tubes_open n d) (separator n d).choose
    (separator n d).choose_spec.1 (separator n d).choose_spec.2).some

def wall (n d : ℕ) : C(StageWall n d,stage n d) := ⟨Subtype.val,continuous_subtype_val⟩

theorem disk_excision (n d : ℕ) : HasBasedInverse (extend (punctured n d) (tubes n d)) :=
  excision (stageCut n d)

theorem wall_excision (n d : ℕ) :
    HasBasedInverse (extend (wall n d ⁻¹' punctured n d) (wall n d ⁻¹' tubes n d)) :=
  excision ((stageCut n d).pull (wall n d))

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Topology JointGeometry.SpaceCofibers.Specs
open scoped unitInterval
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {U T : Set X}

lemma move_natural (a : Cut U T) (j : C(Z,X)) (t : I) (x : Z) :
    induced U j (move (a.pull j) t x) = move a t (j x) := by
  by_cases h : j x ∈ U
  · unfold move
    rw [dite_eq_left h,dite_eq_left (show x ∈ j ⁻¹' U from h)]
    rfl
  · unfold move
    rw [dite_eq_right h,dite_eq_right (show x ∉ j ⁻¹' U from h)]
    rfl

lemma retract_natural (a : Cut U T) (j : C(Z,X)) (x : Rel (j ⁻¹' U)) :
    induced (overlap U T) (restrict T j) (retract (a.pull j) x) =
      retract a (induced U j x) := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with (x|⟨⟩)|⟨t,x|⟨⟩⟩
    · change induced (overlap U T) (restrict T j) (localPt (a.pull j) x) = localPt a (j x)
      by_cases h : j x ∈ T
      · unfold localPt
        rw [dite_eq_left h,dite_eq_left (show x ∈ j ⁻¹' T from h)]
        exact move_natural (small a) (restrict T j) 1 ⟨x,h⟩
      · unfold localPt
        rw [dite_eq_right h,dite_eq_right (show x ∉ j ⁻¹' T from h)]
        rfl
    · rfl
    · change induced (overlap U T) (restrict T j) (localRay (a.pull j) t x) = localRay a t ⟨j x.val,x.property⟩
      by_cases h : j x.val ∈ T
      · unfold localRay
        rw [dite_eq_left h,dite_eq_left (show x.val ∈ j ⁻¹' T from h)]
        rfl
      · unfold localRay
        rw [dite_eq_right h,dite_eq_right (show x.val ∉ j ⁻¹' T from h)]
        rfl
    · rfl

lemma pair_homotopy (a : Cut U T) (j : C(Z,X))
    {F : BasedMap (Rel U) (Rel U)} {G : BasedMap (Rel (j ⁻¹' U)) (Rel (j ⁻¹' U))}
    (hf : Flow (move a) (up a) F) (hg : Flow (move (a.pull j)) (up (a.pull j)) G)
    (L : BasedMap (mappingCone (induced U j)) (mappingCone (induced U j)))
    (hL : ∀ x, L (coneInclusion (induced U j) x) = coneInclusion (induced U j) (F x))
    (hR : ∀ t x, L (coneCylinder (induced U j) (t,x)) = coneCylinder (induced U j) (t,G x)) :
    L.hom.HomotopicRel (BasedMap.id _).hom {(mappingCone (induced U j)).point} := by
  obtain ⟨H,h₀,h₁,hp,ha,hb⟩ := hf
  obtain ⟨K,k₀,k₁,kp,ka,kb⟩ := hg
  let i := induced U j
  have eq (t : I) (x : Rel (j ⁻¹' U)) : i (K (t,x)) = H (t,i x) := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with (x|⟨⟩)|⟨s,x|⟨⟩⟩
      · change i (K (t,pt _ x)) = H (t,pt _ (j x))
        rw [ka,ha]
        exact move_natural a j t x
      · change i (K (t,(Rel (j ⁻¹' U)).point)) = H (t,(Rel U).point)
        rw [kp,hp,i.point_eq]
      · change i (K (t,ray _ s x)) = H (t,ray U s ⟨j x.val,x.property⟩)
        rw [kb,hb]
        rfl
      · change i (K (t,coneCylinder (incl (j ⁻¹' U)) (s,(Cube.plus (j ⁻¹' U)).point) )) = H (t,(Rel U).point)
        rw [coneCylinder_point,kp,hp,i.point_eq]
  let m (t : I) : Rel U ⊕ I × Rel (j ⁻¹' U) → mappingCone i :=
    Sum.elim (fun y => coneInclusion i (H (t,y))) (fun z => coneCylinder i (z.1,K (t,z.2)))
  have rel (t : I) : ∀ x y, coneRel i x y → m t x = m t y := by
    intro x y h
    cases h with
    | bottom x => exact (coneCylinder_zero i (K (t,x))).trans (congrArg (coneInclusion i) (eq t x))
    | top x =>
      change coneCylinder i (1,K (t,x)) = coneInclusion i (H (t,(Rel U).point))
      rw [coneCylinder_one,hp]
      rfl
    | base s =>
      change coneCylinder i (s,K (t,(Rel (j ⁻¹' U)).point)) = coneInclusion i (H (t,(Rel U).point))
      rw [kp,hp,coneCylinder_point]
      rfl
  let A : I × mappingCone i → mappingCone i := fun z => Quot.lift _ (rel z.1) z.2
  have hc : Continuous A := by
    apply (isQuotientMap_quot_mk (r := coneRel i)).continuous_lift_prod_right
    apply (Homeomorph.prodSumDistrib (X := I) (Y := Rel U) (Z := I × Rel (j ⁻¹' U))).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨(coneInclusion i).hom.continuous.comp H.continuous,
      (coneCylinder i).continuous.comp (continuous_snd.fst.prodMk
        (K.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  apply ContinuousMap.HomotopicRel.symm
  refine ⟨{ toFun := A
            continuous_toFun := hc
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with y|⟨s,x⟩
      · exact congrArg (coneInclusion i) (h₀ y)
      · exact congrArg (fun u => coneCylinder i (s,u)) (k₀ x)
  · intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with y|⟨s,x⟩
      · exact (congrArg (coneInclusion i) (h₁ y)).trans (hL y).symm
      · exact (congrArg (fun u => coneCylinder i (s,u)) (k₁ x)).trans (hR s x).symm
  · rintro t x (rfl : x = (mappingCone i).point)
    exact congrArg (coneInclusion i) (hp t)

include U T in
theorem pair_excision (a : Cut U T) (j : C(Z,X)) : HasBasedInverse (excisePair U T j) := by
  let r := coneSquare _ _ (retract (a.pull j)) (retract a) (retract_natural a j)
  exact ⟨r,
    pair_homotopy (small a) (restrict T j) (flows a).1 (flows (a.pull j)).1 _
      (fun _ => rfl) (fun _ _ => rfl),
    pair_homotopy a j (flows a).2 (flows (a.pull j)).2 _
      (fun _ => rfl) (fun _ _ => rfl)⟩

theorem stage_excision (n d : ℕ) :
    HasBasedInverse (excisePair (punctured n d) (tubes n d) (wall n d)) :=
  pair_excision (stageCut n d) (wall n d)

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Interchange
open scoped unitInterval
variable {A B C D : BasedSpace.{0}} {f : BasedMap A B} {g : BasedMap C D}
    {u : BasedMap A C} {v : BasedMap B D}

structure Square (f : BasedMap A B) (g : BasedMap C D) (u : BasedMap A C) (v : BasedMap B D)
    (m : BasedMap (mappingCone f) (mappingCone g)) : Prop where
  inc : ∀ b, m (coneInclusion f b) = coneInclusion g (v b)
  cyl : ∀ t a, m (coneCylinder f (t,a)) = coneCylinder g (t,u a)

variable {m : BasedMap (mappingCone f) (mappingCone g)}
    {r : BasedMap (mappingCone u) (mappingCone v)}
    (h : Square f g u v m) (k : Square u v f g r)

def edge (r : BasedMap (mappingCone u) (mappingCone v)) (t : I) :
    B ⊕ (I × A) → mappingCone r :=
  Sum.elim (fun b => coneInclusion r (coneCylinder v (t,b)))
    (fun z => coneCylinder r (z.1,coneCylinder u (t,z.2)))

include k in
lemma edge_rel (t : I) : ∀ x y, coneRel f x y → edge r t x = edge r t y := by
  intro x y e
  cases e with
  | bottom a =>
    exact (coneCylinder_zero r _).trans (congrArg (coneInclusion r) (k.cyl t a))
  | top a =>
    change coneCylinder r (1,_) = coneInclusion r (coneCylinder v (t,B.point))
    rw [coneCylinder_one,coneCylinder_point]
    rfl
  | base s =>
    change coneCylinder r (s,coneCylinder u (t,A.point)) =
      coneInclusion r (coneCylinder v (t,B.point))
    rw [coneCylinder_point,coneCylinder_point,coneCylinder_point]
    rfl

def across (k : Square u v f g r) (t : I) (x : mappingCone f) : mappingCone r :=
  Quot.lift _ (edge_rel k t) x

include k in
lemma across_cont : Continuous (fun z : I × mappingCone f => across k z.1 z.2) := by
  apply (isQuotientMap_quot_mk (r := coneRel f)).continuous_lift_prod_right
  apply (Homeomorph.prodSumDistrib (X := I) (Y := B) (Z := I × A)).symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨(coneInclusion r).hom.continuous.comp (coneCylinder v).continuous,
    (coneCylinder r).continuous.comp (continuous_snd.fst.prodMk
      ((coneCylinder u).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩

def base (r : BasedMap (mappingCone u) (mappingCone v)) :
    D ⊕ (I × C) → mappingCone r :=
  Sum.elim (fun y => coneInclusion r (coneInclusion v y))
    (fun z => coneCylinder r (z.1,coneInclusion u z.2))

include k in
lemma base_rel : ∀ x y, coneRel g x y → base r x = base r y := by
  intro x y e
  cases e with
  | bottom c =>
    exact (coneCylinder_zero r _).trans (congrArg (coneInclusion r) (k.inc c))
  | top c => exact coneCylinder_one r _
  | base t => exact coneCylinder_point r t

def atBase (k : Square u v f g r) : C(mappingCone g,mappingCone r) :=
  ⟨Quot.lift _ (base_rel k),continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨(coneInclusion r).hom.continuous.comp (coneInclusion v).hom.continuous,
      (coneCylinder r).continuous.comp
        (continuous_fst.prodMk ((coneInclusion u).hom.continuous.comp continuous_snd))⟩)⟩

def swap (h : Square f g u v m) (k : Square u v f g r) :
    BasedMap (mappingCone m) (mappingCone r) := by
  let F : mappingCone g ⊕ (I × mappingCone f) → mappingCone r :=
    Sum.elim (atBase k) (fun z => across k z.1 z.2)
  have rel : ∀ x y, coneRel m x y → F x = F y := by
    intro x y e
    cases e with
    | bottom a =>
      induction a using Quot.ind with
      | _ z =>
        rcases z with b|⟨s,a⟩
        · change coneInclusion r (coneCylinder v (0,b)) = atBase k (m (coneInclusion f b))
          rw [h.inc,coneCylinder_zero]
          rfl
        · change coneCylinder r (s,coneCylinder u (0,a)) = atBase k (m (coneCylinder f (s,a)))
          rw [h.cyl,coneCylinder_zero]
          rfl
    | top a =>
      induction a using Quot.ind with
      | _ z =>
        rcases z with b|⟨s,a⟩
        · exact congrArg (coneInclusion r) (coneCylinder_one v b)
        · change coneCylinder r (s,coneCylinder u (1,a)) = (mappingCone r).point
          rw [coneCylinder_one,coneCylinder_point]
    | base t => exact congrArg (coneInclusion r) (coneCylinder_point v t)
  exact ⟨⟨Quot.lift _ rel,continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨(atBase k).continuous,across_cont k⟩)⟩,rfl⟩

lemma swap_twice (x : mappingCone m) : swap k h (swap h k x) = x := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with y|⟨t,x⟩
    · induction y using Quot.ind with
      | _ y => cases y <;> rfl
    · induction x using Quot.ind with
      | _ x => cases x <;> rfl

def homeo (h : Square f g u v m) (k : Square u v f g r) :
    mappingCone m ≃ₜ mappingCone r where
  toFun := swap h k
  invFun := swap k h
  left_inv := swap_twice h k
  right_inv := swap_twice k h
  continuous_toFun := (swap h k).hom.continuous
  continuous_invFun := (swap k h).hom.continuous

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Interchange

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision
open Interchange
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def added (j : C(Z,X)) : BasedMap (Cube.plus Z) (Cube.plus X) :=
  ⟨⟨Sum.map j id,j.continuous.sumMap continuous_id⟩,rfl⟩

def fromOpen (U : Set X) (j : C(Z,X)) :
    BasedMap (mappingCone (added (restrict U j))) (mappingCone (added j)) :=
  coneSquare _ _ (incl (j ⁻¹' U)) (incl U) (by rintro (x|x) <;> rfl)

lemma horizontal (U : Set X) (j : C(Z,X)) :
    Square (added (restrict U j)) (added j) (incl (j ⁻¹' U)) (incl U) (fromOpen U j) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma vertical (U : Set X) (j : C(Z,X)) :
    Square (incl (j ⁻¹' U)) (incl U) (added (restrict U j)) (added j) (induced U j) := by
  constructor
  · rintro (x|⟨⟩) <;> rfl
  · rintro t (x|⟨⟩)
    · rfl
    · exact (coneCylinder_point (incl U) t).symm

def exchange (U : Set X) (j : C(Z,X)) :
    mappingCone (fromOpen U j) ≃ₜ mappingCone (induced U j) :=
  homeo (horizontal U j) (vertical U j)

lemma exchange_point (U : Set X) (j : C(Z,X)) :
    exchange U j (mappingCone (fromOpen U j)).point = (mappingCone (induced U j)).point := rfl

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Excision

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open Excision JointGeometry.SpaceCofibers.Specs
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open scoped unitInterval

variable (n d : ℕ)

abbrev stepMap := stageMap n (Nat.le_succ d)
abbrev relativeStage := mappingCone (stepMap n d)
abbrev nestedWall := (wall n d) ⁻¹' punctured n d
abbrev nestedMap := added (Excision.restrict (punctured n d) (wall n d))

def liftStage : C(↥(stage n (d+1)),↥(punctured n d)) :=
  ⟨fun x => ⟨⟨x.val,stage_anti n (Nat.le_succ d) x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def liftWall : C(StageWall n (d+1),↥(nestedWall n d)) :=
  ⟨fun x => ⟨⟨(liftStage n d x.val).val,x.property⟩,x.val.property⟩,
    ((continuous_subtype_val.comp ((liftStage n d).continuous.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

def dropStage : C(↥(punctured n d),↥(stage n (d+1))) :=
  ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def dropWall : C(↥(nestedWall n d),StageWall n (d+1)) :=
  ⟨fun x => ⟨⟨x.val.val.val,x.property⟩,x.val.property⟩,
    ((continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

def nest : BasedMap (StageCone n (d+1)) (mappingCone (nestedMap n d)) :=
  coneSquare _ _ (added (liftWall n d)) (added (liftStage n d)) (by rintro (x|x) <;> rfl)

def unnest : BasedMap (mappingCone (nestedMap n d)) (StageCone n (d+1)) :=
  coneSquare _ _ (added (dropWall n d)) (added (dropStage n d)) (by rintro (x|x) <;> rfl)

abbrev nestedStep := fromOpen (punctured n d) (wall n d)

lemma nest_step (x : StageCone n (d+1)) :
    nestedStep n d (nest n d x) = stepMap n d x := by
  induction x using Quot.ind with
  | _ z => rcases z with (x|x)|⟨t,x|x⟩ <;> rfl

lemma unnest_step (x : mappingCone (nestedMap n d)) :
    stepMap n d (unnest n d x) = nestedStep n d x := by
  induction x using Quot.ind with
  | _ z => rcases z with (x|x)|⟨t,x|x⟩ <;> rfl

def nestRel : BasedMap (relativeStage n d) (mappingCone (nestedStep n d)) :=
  coneSquare _ _ (nest n d) (BasedMap.id _) (nest_step n d)

def unnestRel : BasedMap (mappingCone (nestedStep n d)) (relativeStage n d) :=
  coneSquare _ _ (unnest n d) (BasedMap.id _) (unnest_step n d)

def nestedHomeo : relativeStage n d ≃ₜ mappingCone (nestedStep n d) where
  toFun := nestRel n d
  invFun := unnestRel n d
  left_inv x := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,x⟩
      · rfl
      induction x using Quot.ind with
      | _ z => rcases z with (x|x)|⟨s,x|x⟩ <;> rfl
  right_inv x := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,x⟩
      · rfl
      induction x using Quot.ind with
      | _ z => rcases z with (x|x)|⟨s,x|x⟩ <;> rfl
  continuous_toFun := (nestRel n d).hom.continuous
  continuous_invFun := (unnestRel n d).hom.continuous

def relativeExchange : relativeStage n d ≃ₜ mappingCone (Excision.induced (punctured n d) (wall n d)) :=
  (nestedHomeo n d).trans (exchange (punctured n d) (wall n d))

abbrev tubeCone := mappingCone (Excision.induced (overlap (punctured n d) (tubes n d))
  (Excision.restrict (tubes n d) (wall n d)))

def excisedMap : BasedMap (tubeCone n d) (relativeStage n d) :=
  (⟨⟨(relativeExchange n d).symm,(relativeExchange n d).symm.continuous⟩,rfl⟩ :
    BasedMap _ (relativeStage n d)).comp (excisePair (punctured n d) (tubes n d) (wall n d))

open private inverse_post from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison

theorem excised_inverse : HasBasedInverse (excisedMap n d) :=
  inverse_post (f := excisePair (punctured n d) (tubes n d) (wall n d))
    (stage_excision n d) (relativeExchange n d).symm rfl

def zeroLift : C(Disk n,stage n 0) :=
  ⟨fun x => ⟨x,Set.eq_univ_iff_forall.mp (stage_end n) x⟩,continuous_id.subtype_mk _⟩

def zeroWall : C(Wall n,StageWall n 0) :=
  ⟨fun x => ⟨zeroLift n x.val,x.property⟩,
    ((zeroLift n).continuous.comp continuous_subtype_val).subtype_mk _⟩

def stageZeroInv : BasedMap (Cone n) (StageCone n 0) :=
  coneSquare _ _ (added (zeroWall n)) (added (zeroLift n)) (by rintro (x|x) <;> rfl)

def stageZero : StageCone n 0 ≃ₜ Cone n where
  toFun := toCone n 0
  invFun := stageZeroInv n
  left_inv x := by
    induction x using Quot.ind with
    | _ z => rcases z with (x|x)|⟨t,x|x⟩ <;> rfl
  right_inv x := by
    induction x using Quot.ind with
    | _ z => rcases z with (x|x)|⟨t,x|x⟩ <;> rfl
  continuous_toFun := (toCone n 0).hom.continuous
  continuous_invFun := (stageZeroInv n).hom.continuous

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
open JointGeometry.SpaceCofibers.Specs JointGeometry.StableExcision.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TriangleSpec Exactness
set_option maxHeartbeats 900000

/-- A condition on a specified map, independent of the CGWH witnesses. -/
def Stable {X Y : BasedSpace.{0}} (f : BasedMap X Y) : Prop :=
  stableEquivalence (suspensionSpectrumExtension (E := suspensionSpectrum Y) f)

lemma stable_iff {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :
    Stable f ↔ IsIso (fmap (X := X) (Y := Y) f) := by
  let a := freeMap (X := X) (Y := Y) f
  constructor
  · intro h
    exact convenientStableEquivalence.Q_inverts a h
  · intro h j
    exact (NatIso.isIso_map_iff (Triangles.πfac j) a).mp
      ((Triangles.P j).map_isIso (L.map a))

lemma stable_of_inverse {X Y : BasedSpace.{0}} {f : BasedMap X Y}
    (hx : IsCGWH X) (hy : IsCGWH Y) (hf : HasBasedInverse f) : Stable f := by
  let A : Spaces.Objects := ⟨X,hx⟩
  let B : Spaces.Objects := ⟨Y,hy⟩
  obtain ⟨g,l,r⟩ := hf
  apply (stable_iff (X := A) (Y := B) f).mpr
  exact ⟨fmap (X := B) (Y := A) g,
    (fmapComp (A := A) (X := B) (Y := A) f g).symm.trans
      ((fmapHt (X := A) (Y := A) l).trans (fmapId A)),
    (fmapComp (A := B) (X := A) (Y := B) g f).symm.trans
      ((fmapHt (X := B) (Y := B) r).trans (fmapId B))⟩

lemma stable_cone {A B C D : BasedSpace.{0}}
    (ha : IsCGWH A) (hb : IsCGWH B) (hc : IsCGWH C) (hd : IsCGWH D)
    {f : BasedMap A B} {g : BasedMap C D} {u : BasedMap A C} {v : BasedMap B D}
    (sq : ∀ a, g (u a) = v (f a))
    {m : BasedMap (mappingCone f) (mappingCone g)}
    (hm : Interchange.Square f g u v m) (hu : Stable u) (hv : Stable v) : Stable m := by
  let a : Spaces.Objects := ⟨A,ha⟩
  let b : Spaces.Objects := ⟨B,hb⟩
  let c : Spaces.Objects := ⟨C,hc⟩
  let d : Spaces.Objects := ⟨D,hd⟩
  let F := freeMap (X := a) (Y := b) f
  let G := freeMap (X := c) (Y := d) g
  let U := freeMap (X := a) (Y := c) u
  let V := freeMap (X := b) (Y := d) v
  have w : F.hom ≫ V.hom = U.hom ≫ G.hom := Triangles.free_ext (fun x => (sq x).symm)
  let r := suspensionSpectrumExtension (E := mappingCofiber F.hom) (BasedMap.id (mappingCone f))
  let s := suspensionSpectrumExtension (E := mappingCofiber G.hom) (BasedMap.id (mappingCone g))
  have hr : IsIso r := Triangles.free_iso _ (Triangles.invId _) (Triangles.cone_iso (X := a) (Y := b) f)
  have hs : IsIso s := Triangles.free_iso _ (Triangles.invId _) (Triangles.cone_iso (X := c) (Y := d) g)
  let l := suspensionSpectrumExtension (E := suspensionSpectrum (mappingCone g)) m
  let q := cofiberMap U.hom V.hom w
  have comm : l ≫ s = r ≫ q := by
    apply Triangles.free_ext
    intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,x⟩
      · exact hm.inc y
      · exact hm.cyl t x
  intro j
  obtain ⟨p,_⟩ := JointGeometry.StableExact.Additivity.stablePreadditive.{0}
  let := p
  have hq : IsIso ((stablePiFunctor j).map q) := Triangles.coneEquivalence U V w hu hv j
  change IsIso ((stablePiFunctor j).map l)
  have eq : l = (r ≫ q) ≫ inv s := by rw [← comm,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [eq,Functor.map_comp,Functor.map_comp]
  infer_instance

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells
open JointGeometry.SpaceCofibers.Specs Topology Excision
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Retracts (f : C(X,Y)) : Prop :=
  ∃ g : C(Y,X), Function.LeftInverse g f ∧
    (ContinuousMap.id Y).Homotopic (f.comp g)

lemma Retracts.comp {f : C(X,Y)} {g : C(Y,Z)} (hf : Retracts f) (hg : Retracts g) :
    Retracts (g.comp f) := by
  obtain ⟨u,hu,ku⟩ := hf
  obtain ⟨v,hv,kv⟩ := hg
  refine ⟨u.comp v,fun x => (congrArg u (hv (f x))).trans (hu x),?_⟩
  exact kv.trans ((ContinuousMap.Homotopic.refl g).comp
    (ku.comp (ContinuousMap.Homotopic.refl v)))

lemma Retracts.homeo (e : X ≃ₜ Y) : Retracts (⟨e,e.continuous⟩ : C(X,Y)) := by
  refine ⟨(⟨e.symm,e.symm.continuous⟩ : C(Y,X)),e.symm_apply_apply,?_⟩
  have h : (⟨e,e.continuous⟩ : C(X,Y)).comp (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) = ContinuousMap.id Y :=
    ContinuousMap.ext e.apply_symm_apply
  rw [h]

lemma Retracts.plus {f : C(X,Y)} (h : Retracts f) : HasBasedInverse (added f) := by
  obtain ⟨g,l,⟨H⟩⟩ := h
  refine ⟨added g,?_,?_⟩
  · have eq : (added g).comp (added f) = BasedMap.id _ := by
      apply BasedMap.ext
      rintro (x|x)
      · exact congrArg (Sum.inl (β := Unit)) (l x)
      · rfl
    rw [eq]
    exact .refl _
  · apply ContinuousMap.HomotopicRel.symm
    let k := fun z : I × (Y ⊕ Unit) => Sum.map (fun y => H (z.1,y)) id z.2
    have hk : Continuous k := by
      apply (Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
      exact continuous_sum_dom.mpr ⟨continuous_inl.comp H.continuous,
        continuous_inr.comp continuous_snd⟩
    refine ⟨{ toFun := k
              continuous_toFun := hk
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · rintro (y|y)
      · exact congrArg (Sum.inl (β := Unit)) (H.map_zero_left y)
      · rfl
    · rintro (y|y)
      · exact congrArg (Sum.inl (β := Unit)) (H.map_one_left y)
      · rfl
    · rintro t x (rfl : x = (Cube.plus Y).point)
      rfl

section
variable {J : Type} {P Q : J → Type}
  [∀ i, TopologicalSpace (P i)] [∀ i, TopologicalSpace (Q i)]

def sumMap (f : ∀ i, C(P i,Q i)) : C((Σ i, P i),(Σ i, Q i)) :=
  ⟨fun x => ⟨x.1,f x.1 x.2⟩,continuous_sigma fun i =>
    continuous_sigmaMk.comp (f i).continuous⟩

lemma sumRetracts (f : ∀ i, C(P i,Q i)) (hf : ∀ i, Retracts (f i)) :
    Retracts (sumMap f) := by
  choose g l r using hf
  let H := fun i => (r i).some
  let F := fun z : I × (Σ i, Q i) => (⟨z.2.1,H z.2.1 (z.1,z.2.2)⟩ : Σ i, Q i)
  have hc : Continuous F := by
    apply (Homeomorph.prodComm I (Σ i, Q i)).symm.isQuotientMap.continuous_iff.mpr
    apply (Homeomorph.sigmaProdDistrib (X := Q) (Y := I)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sigma fun i => continuous_sigmaMk.comp
      ((H i).continuous.comp continuous_swap)
  refine ⟨sumMap g,?_,⟨⟨⟨F,hc⟩,?_,?_⟩⟩⟩
  · rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) (l i x)
  · rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) ((H i).map_zero_left x)
  · rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) ((H i).map_one_left x)
end


lemma Retracts.prod {f : C(X,Y)} (h : Retracts f) (T : Type) [TopologicalSpace T] :
    Retracts (⟨Prod.map f id,f.continuous.prodMap continuous_id⟩ : C(X × T,Y × T)) := by
  obtain ⟨g,l,⟨H⟩⟩ := h
  refine ⟨⟨Prod.map g id,g.continuous.prodMap continuous_id⟩,
    fun x => Prod.ext (l x.1) rfl,?_⟩
  exact ⟨{ toFun := fun z => (H (z.1,z.2.1),z.2.2)
           continuous_toFun := (H.continuous.comp
             (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
           map_zero_left := fun y => Prod.ext (H.map_zero_left y.1) rfl
           map_one_left := fun y => Prod.ext (H.map_one_left y.1) rfl }⟩

section
variable (E : Type) [NormedAddCommGroup E] (p : Bool)

def compactPart : Set E := {v | ‖v‖ ≤ 1 ∧ (p = true → ‖v‖ = 1)}
def openPart : Set E := {v | p = true → v ≠ 0}

lemma compact_open (v : compactPart E p) : v.val ∈ openPart E p :=
  fun h e => by simpa [e] using v.property.2 h

def includePart : C(↥(compactPart E p),↥(openPart E p)) :=
  ⟨fun v => ⟨v.val,compact_open E p v⟩,continuous_subtype_val.subtype_mk _⟩

def scale (v : openPart E p) := if p then ‖v.val‖ else max 1 ‖v.val‖

lemma scale_cont : Continuous (scale E p) := by
  unfold scale
  split_ifs <;> fun_prop

lemma scale_pos (v : openPart E p) : 0 < scale E p v := by
  unfold scale
  split
  · exact norm_pos_iff.mpr (v.property ‹_›)
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
variable [NormedSpace ℝ E]

def shrink : C(↥(openPart E p),↥(compactPart E p)) := by
  let f := fun v : openPart E p => (scale E p v)⁻¹ • v.val
  have hc : Continuous f :=
    ((scale_cont E p).inv₀ fun x => (scale_pos E p x).ne').smul continuous_subtype_val
  have h (v : openPart E p) : f v ∈ compactPart E p := by
    have hp := scale_pos E p v
    have eq : ‖f v‖ = (scale E p v)⁻¹ * ‖v.val‖ := by
      rw [show f v = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    refine ⟨?_,?_⟩
    · rw [eq,inv_mul_le_iff₀ hp,mul_one]
      unfold scale
      split
      · exact le_rfl
      · exact le_max_right _ _
    · intro he
      have e : scale E p v = ‖v.val‖ := by simp [scale,he]
      rw [eq,← e,inv_mul_cancel₀ hp.ne']
  exact ⟨fun v => ⟨f v,h v⟩,hc.subtype_mk _⟩

lemma radial : Retracts (includePart E p) := by
  refine ⟨shrink E p,?_,?_⟩
  · intro v
    apply Subtype.ext
    have e : scale E p (includePart E p v) = 1 := by
      unfold scale
      split
      · exact v.property.2 ‹_›
      · exact max_eq_left v.property.1
    change (scale E p (includePart E p v))⁻¹ • v.val = _
    rw [e,inv_one,one_smul]
  · let c := fun z : I × openPart E p => 1 - z.1.val + z.1.val * (scale E p z.2)⁻¹
    have hc : Continuous c :=
      (continuous_const.sub continuous_fst.subtype_val).add
        (continuous_fst.subtype_val.mul (((scale_cont E p).inv₀
          fun x => (scale_pos E p x).ne').comp continuous_snd))
    have pos (z) : 0 < c z := by
      unfold c
      rcases z.1.property.1.eq_or_lt with h|h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2)
          (mul_pos h (inv_pos.mpr (scale_pos E p z.2)))
    let F := fun z : I × openPart E p =>
      (⟨c z • z.2.val,fun h => smul_ne_zero (pos z).ne' (z.2.property h)⟩ : openPart E p)
    refine ⟨{ toFun := F
              continuous_toFun := (hc.smul continuous_snd.subtype_val).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      change c (0,x) • x.val = x.val
      simp [c]
    · intro x
      apply Subtype.ext
      change c (1,x) • x.val = (scale E p x)⁻¹ • x.val
      simp [c]
end


set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
variable {n d : ℕ}
local instance freeFintype (b : Blocks n d) : Fintype b.Free := Fintype.ofFinite _

def labelPart (n : ℕ) (w : Bool) : Set (Box n) :=
  {t | w = true → ∃ i, t i = 0 ∨ t i = 1}

def piece (b : Blocks n d) (p w : Bool) : Set (tube b) :=
  {x | b.normal x ∈ openPart b.Normal p ∧ x.val.2 ∈ labelPart n w}

abbrev Cell (b : Blocks n d) (p w : Bool) :=
  ↥(compactPart b.Normal p) × ↥(labelPart n w)

abbrev Region (b : Blocks n d) (p w : Bool) :=
  ↥(openPart b.Normal p) × ↥(labelPart n w)

def forgetPart (b : Blocks n d) (p w : Bool) : C(Region b p w,b.Normal × Box n) :=
  ⟨fun z => (z.1.val,z.2.val),continuous_fst.subtype_val.prodMk continuous_snd.subtype_val⟩

lemma slice_mem (b : Blocks n d) (p w : Bool) (z : Region b p w) :
    b.slice z.1.val z.2.val ∈ piece b p w := by
  refine ⟨?_,z.2.property⟩
  rw [b.normal_slice]
  exact z.1.property

def strip (b : Blocks n d) (p w : Bool) : C(Region b p w,↥(piece b p w)) :=
  ⟨fun z => ⟨b.slice z.1.val z.2.val,slice_mem b p w z⟩,
    (b.slice_cont.comp (forgetPart b p w).continuous).subtype_mk (slice_mem b p w)⟩

lemma strip_retracts (b : Blocks n d) (p w : Bool) : Retracts (strip b p w) := by
  let r : C(↥(piece b p w),↥(openPart b.Normal p) × ↥(labelPart n w)) :=
    ⟨fun z => (⟨b.normal z.val,z.property.1⟩,⟨z.val.val.2,z.property.2⟩),
      ((b.normal_cont.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)⟩
  refine ⟨r,?_,?_⟩
  · intro z
    exact Prod.ext (Subtype.ext (b.normal_slice _ _)) rfl
  · have h (t : I) (z : piece b p w) : b.deform t z.val ∈ piece b p w := by
      exact ⟨(b.normal_deform t z.val).symm ▸ z.property.1,z.property.2⟩
    exact ⟨{ toFun := fun z => ⟨b.deform z.1 z.2.val,h z.1 z.2⟩
             continuous_toFun := (b.deform_cont.comp
               (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _
             map_zero_left := fun z => Subtype.ext (b.deform_zero _)
             map_one_left := fun z => Subtype.ext (b.deform_one _) }⟩

def place (b : Blocks n d) (p w : Bool) : C(Cell b p w,↥(piece b p w)) :=
  (strip b p w).comp ⟨Prod.map (includePart b.Normal p) id,
    (includePart b.Normal p).continuous.prodMap continuous_id⟩

lemma place_retracts (b : Blocks n d) (p w : Bool) : Retracts (place b p w) :=
  ((radial b.Normal p).prod _).comp (strip_retracts b p w)

abbrev CellSum (n d : ℕ) (p w : Bool) := Σ b : Blocks n d, Cell b p w

def pack (n d : ℕ) (p w : Bool) :
    C(CellSum n d p w,Σ b : Blocks n d, ↥(piece b p w)) :=
  sumMap (fun b => place b p w)

theorem pack_retracts (n d : ℕ) (p w : Bool) : Retracts (pack n d p w) :=
  sumRetracts _ (fun b => place_retracts b p w)


abbrev Parts (n d : ℕ) (p w : Bool) := Σ b : Blocks n d, ↥(piece b p w)

def inside (n d : ℕ) (p w : Bool) : Parts n d p w → tubes n d :=
  (chartHomeo n d) ∘ Sigma.map id (fun _ => Subtype.val)

lemma inside_emb (n d : ℕ) (p w : Bool) : IsEmbedding (inside n d p w) :=
  (chartHomeo n d).isEmbedding.comp
    ((isEmbedding_sigmaMap Function.injective_id).mpr (fun _ => IsEmbedding.subtypeVal))

lemma inside_range (p w : Bool) (x : tubes n d) :
    x ∈ Set.range (inside n d p w) ↔
      (p = true → x.val ∈ punctured n d) ∧ (w = true → Face x.val.val) := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (chartHomeo n d).surjective x
  rw [chart_punctured,chart_wall]
  change _ ↔ y ∈ piece b p w
  constructor
  · rintro ⟨⟨c,z⟩,e⟩
    have eq : (⟨c,z.val⟩ : Σ a : Blocks n d, tube a) = ⟨b,y⟩ :=
      (chartHomeo n d).injective e
    cases eq
    exact z.property
  · intro h
    exact ⟨⟨b,⟨y,h⟩⟩,rfl⟩

structure Corner (n d : ℕ) (p w : Bool) (X : Type) [TopologicalSpace X] where
  val : X → tubes n d
  emb : IsEmbedding val
  mem : ∀ x, x ∈ Set.range val ↔
    (p = true → x.val ∈ punctured n d) ∧ (w = true → Face x.val.val)

namespace Corner
variable {p w : Bool} (A : Corner n d p w X)

lemma image (y : Parts n d p w) : ∃ x, A.val x = inside n d p w y :=
  (A.mem _).mpr ((inside_range p w _).mp ⟨y,rfl⟩)

def identify : Parts n d p w → X := fun y => (A.image y).choose

lemma eq (y) : A.val (A.identify y) = inside n d p w y := (A.image y).choose_spec

lemma bij : IsHomeomorph A.identify := by
  rw [isHomeomorph_iff_isEmbedding_surjective,← A.emb.of_comp_iff,
    show A.val ∘ A.identify = inside n d p w from funext A.eq]
  refine ⟨inside_emb _ _ _ _,?_⟩
  intro x
  obtain ⟨y,e⟩ := (inside_range p w _).mpr ((A.mem _).mp ⟨x,rfl⟩)
  exact ⟨y,A.emb.injective ((A.eq y).trans e)⟩

def placeAll : C(CellSum n d p w,X) :=
  (⟨A.identify,A.bij.continuous⟩ : C(Parts n d p w,X)).comp (pack n d p w)

lemma placeAll_val (b : Blocks n d) (z : Cell b p w) :
    A.val (A.placeAll ⟨b,z⟩) = chartHomeo n d ⟨b,b.slice z.1.val z.2.val⟩ :=
  A.eq (pack n d p w ⟨b,z⟩)

lemma placeAll_retracts : Retracts A.placeAll :=
  (pack_retracts n d p w).comp (Retracts.homeo (A.bij.homeomorph _))

end Corner


abbrev outer (n d : ℕ) := overlap (punctured n d) (tubes n d)
abbrev sides (n d : ℕ) := wall n d ⁻¹' tubes n d
abbrev wallMap (n d : ℕ) := Excision.restrict (tubes n d) (wall n d)
abbrev edges (n d : ℕ) := wallMap n d ⁻¹' outer n d

def diskCorner (n d : ℕ) : Corner n d false false (tubes n d) :=
  ⟨id,.id,by simp⟩

def outerCorner (n d : ℕ) : Corner n d true false (outer n d) :=
  ⟨Subtype.val,.subtypeVal,by
    intro x
    rw [Subtype.range_val]
    simp [outer,overlap]⟩

lemma wallMap_emb (n d : ℕ) : IsEmbedding (wallMap n d) := by
  apply (IsEmbedding.subtypeVal (p := fun x => x ∈ tubes n d)).of_comp_iff.mp
  change IsEmbedding ((Subtype.val : StageWall n d → stage n d) ∘ (Subtype.val : ↥(sides n d) → StageWall n d))
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

lemma wallMap_range {x : tubes n d} : x ∈ Set.range (wallMap n d) ↔ Face x.val.val := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.val.property
  · intro h
    exact ⟨⟨⟨x.val,h⟩,x.property⟩,rfl⟩

def wallCorner (n d : ℕ) : Corner n d false true (sides n d) :=
  ⟨wallMap n d,wallMap_emb n d,by intro x; rw [wallMap_range]; simp⟩

def edgeCorner (n d : ℕ) : Corner n d true true (edges n d) :=
  ⟨wallMap n d ∘ Subtype.val,(wallMap_emb n d).comp IsEmbedding.subtypeVal,by
    intro x
    simp only [true_implies]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property,y.val.val.property⟩
    · rintro ⟨h,k⟩
      obtain ⟨y,rfl⟩ := wallMap_range.mpr k
      exact ⟨⟨y,h⟩,rfl⟩⟩

def normalIn (n d : ℕ) (w : Bool) : C(CellSum n d true w,CellSum n d false w) :=
  sumMap (P := fun b : Blocks n d => Cell b true w)
    (Q := fun b => Cell b false w) fun _ =>
    ⟨fun z => (⟨z.1.val,z.1.property.1,by simp⟩,z.2),
      (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd⟩

def labelIn (n d : ℕ) (p : Bool) : C(CellSum n d p true,CellSum n d p false) :=
  sumMap (P := fun b : Blocks n d => Cell b p true)
    (Q := fun b => Cell b p false) fun _ =>
    ⟨fun z => (z.1,⟨z.2.val,by simp [labelPart]⟩),
      continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)⟩

abbrev row (n d : ℕ) (w : Bool) := mappingCone (added (normalIn n d w))

def boundaryIn (n d : ℕ) : BasedMap (row n d true) (row n d false) :=
  coneSquare _ _ (added (labelIn n d true)) (added (labelIn n d false))
    (by rintro (⟨b,z⟩|x) <;> rfl)

abbrev model (n d : ℕ) := mappingCone (boundaryIn n d)

variable (n d : ℕ)

lemma disk_square (x : Cube.plus (CellSum n d true false)) :
    incl (outer n d) (added (outerCorner n d).placeAll x) =
    added (diskCorner n d).placeAll (added (normalIn n d false) x) := by
  rcases x with ⟨b,z⟩|x
  · apply congrArg (Sum.inl (β := Unit))
    exact ((outerCorner n d).placeAll_val b z).trans
      ((diskCorner n d).placeAll_val b ((normalIn n d false ⟨b,z⟩).2)).symm
  · rfl

lemma wall_square (x : Cube.plus (CellSum n d true true)) :
    incl (edges n d) (added (edgeCorner n d).placeAll x) =
    added (wallCorner n d).placeAll (added (normalIn n d true) x) := by
  rcases x with ⟨b,z⟩|x
  · apply congrArg (Sum.inl (β := Unit))
    apply (wallMap_emb n d).injective
    exact ((edgeCorner n d).placeAll_val b z).trans
      ((wallCorner n d).placeAll_val b ((normalIn n d true ⟨b,z⟩).2)).symm
  · rfl

def diskRow : BasedMap (row n d false) (Rel (outer n d)) :=
  coneSquare _ _ (added (outerCorner n d).placeAll) (added (diskCorner n d).placeAll)
    (disk_square n d)

def wallRow : BasedMap (row n d true) (Rel (edges n d)) :=
  coneSquare _ _ (added (edgeCorner n d).placeAll) (added (wallCorner n d).placeAll)
    (wall_square n d)

lemma both_square (x : row n d true) :
    Excision.induced (outer n d) (wallMap n d) (wallRow n d x) =
    diskRow n d (boundaryIn n d x) := by
  induction x using Quot.ind with
  | _ a =>
    rcases a with (⟨b,z⟩|x)|⟨t,⟨b,z⟩|x⟩
    · apply congrArg (Excision.pt (outer n d))
      exact ((wallCorner n d).placeAll_val b z).trans
        ((diskCorner n d).placeAll_val b ((labelIn n d false ⟨b,z⟩).2)).symm
    · rfl
    · apply congrArg (ray (outer n d) t)
      apply Subtype.ext
      exact ((edgeCorner n d).placeAll_val b z).trans
        ((outerCorner n d).placeAll_val b ((labelIn n d true ⟨b,z⟩).2)).symm
    · exact (coneCylinder_point (incl (outer n d)) t).symm

def modelMap : BasedMap (model n d) (tubeCone n d) :=
  coneSquare _ _ (wallRow n d) (diskRow n d) (both_square n d)


lemma compact_normal (b : Blocks n d) (p : Bool) : CompactSpace (compactPart b.Normal p) := by
  rw [← isCompact_iff_compactSpace]
  have h : IsCompact {v : b.Normal | ‖v‖ ≤ 1} := by
    simpa [Metric.closedBall,dist_zero_right] using
      isCompact_closedBall (0 : b.Normal) 1
  unfold compactPart
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact h.inter_right (isClosed_iInter fun _ => isClosed_eq continuous_norm continuous_const)

lemma compact_label (w : Bool) : CompactSpace (labelPart n w) := by
  rw [← isCompact_iff_compactSpace]
  apply IsClosed.isCompact
  unfold labelPart
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

lemma compact_cells (p w : Bool) : CompactSpace (CellSum n d p w) := by
  let : ∀ b : Blocks n d, CompactSpace (compactPart b.Normal p) :=
    fun b => compact_normal n d b p
  let := compact_label n w
  unfold CellSum Cell
  infer_instance

lemma cellCG (p w : Bool) : IsCGWH (Cube.plus (CellSum n d p w)) := by
  let := compact_cells n d p w
  exact plusCG _

lemma rowCG (w : Bool) : IsCGWH (row n d w) :=
  StableCones.coneCGWH _ (cellCG n d true w) (cellCG n d false w)

lemma modelCG : IsCGWH (model n d) :=
  StableCones.coneCGWH _ (rowCG n d true) (rowCG n d false)

lemma cornersCG :
    IsCGWH (Cube.plus (tubes n d)) ∧ IsCGWH (Cube.plus (outer n d)) ∧
    IsCGWH (Cube.plus (sides n d)) ∧ IsCGWH (Cube.plus (edges n d)) := by
  let := diskHausdorff n
  let := diskLC n
  let : LocallyCompactSpace (stage n d) := (stage_open _ _).locallyCompactSpace
  let : LocallyCompactSpace (StageWall n d) :=
    ((face_closed n).preimage (continuous_subtype_val (p := fun x => x ∈ stage n d))).locallyCompactSpace
  let : LocallyCompactSpace (tubes n d) := (tubes_open _ _).locallyCompactSpace
  have ho : IsOpen (outer n d) := (punctured_open _ _).preimage continuous_subtype_val
  let : LocallyCompactSpace (outer n d) := ho.locallyCompactSpace
  let : LocallyCompactSpace (sides n d) :=
    ((tubes_open _ _).preimage (wall n d).continuous).locallyCompactSpace
  let : LocallyCompactSpace (edges n d) :=
    (ho.preimage (wallMap n d).continuous).locallyCompactSpace
  exact ⟨plusCG _,plusCG _,plusCG _,plusCG _⟩

lemma disk_stable : Stable (diskRow n d) := by
  obtain ⟨u,v,_⟩ := cornersCG n d
  exact stable_cone (cellCG n d true false) (cellCG n d false false) v u
    (disk_square n d) ⟨fun _ => rfl,fun _ _ => rfl⟩
    (stable_of_inverse (cellCG n d true false) v (outerCorner n d).placeAll_retracts.plus)
    (stable_of_inverse (cellCG n d false false) u (diskCorner n d).placeAll_retracts.plus)

lemma wall_stable : Stable (wallRow n d) := by
  obtain ⟨_,_,u,v⟩ := cornersCG n d
  exact stable_cone (cellCG n d true true) (cellCG n d false true) v u
    (wall_square n d) ⟨fun _ => rfl,fun _ _ => rfl⟩
    (stable_of_inverse (cellCG n d true true) v (edgeCorner n d).placeAll_retracts.plus)
    (stable_of_inverse (cellCG n d false true) u (wallCorner n d).placeAll_retracts.plus)

lemma relCG : IsCGWH (Rel (edges n d)) ∧ IsCGWH (Rel (outer n d)) := by
  obtain ⟨a,b,c,e⟩ := cornersCG n d
  exact ⟨StableCones.coneCGWH _ e c,StableCones.coneCGWH _ b a⟩

lemma tubeCG : IsCGWH (tubeCone n d) :=
  StableCones.coneCGWH _ (relCG n d).1 (relCG n d).2

theorem model_stable : Stable (modelMap n d) :=
  stable_cone (rowCG n d true) (rowCG n d false) (relCG n d).1 (relCG n d).2
    (both_square n d) ⟨fun _ => rfl,fun _ _ => rfl⟩ (wall_stable n d) (disk_stable n d)

lemma relativeCG : IsCGWH (relativeStage n d) :=
  StableCones.coneCGWH _ (stageCG n (d+1)) (stageCG n d)

open TriangleSpec Exactness _root_.IndexGeometry.TOP05.Sequential

abbrev W (A : BasedSpace.{0}) (h : IsCGWH A) :=
  L.obj (suspensionSpectrumOf ⟨A,h⟩)

def comparisonMap : BasedMap (model n d) (relativeStage n d) :=
  (excisedMap n d).comp (modelMap n d)

theorem comparison_stable : Stable (comparisonMap n d) := by
  let A : Spaces.Objects := ⟨model n d,modelCG n d⟩
  let B : Spaces.Objects := ⟨tubeCone n d,tubeCG n d⟩
  let C : Spaces.Objects := ⟨relativeStage n d,relativeCG n d⟩
  have h₁ := (stable_iff (X := A) (Y := B) _).mp (model_stable n d)
  have h₂ := (stable_iff (X := B) (Y := C) _).mp
    (stable_of_inverse (tubeCG n d) (relativeCG n d) (excised_inverse n d))
  apply (stable_iff (X := A) (Y := C) _).mpr
  rw [comparisonMap,fmapComp (A := A) (X := B) (Y := C)]
  infer_instance

def relativeIso :
    W (model n d) (modelCG n d) ≅ W (relativeStage n d) (relativeCG n d) := by
  let A : Spaces.Objects := ⟨model n d,modelCG n d⟩
  let B : Spaces.Objects := ⟨relativeStage n d,relativeCG n d⟩
  have := (stable_iff (X := A) (Y := B) _).mp (comparison_stable n d)
  exact asIso (fmap (X := A) (Y := B) (comparisonMap n d))

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells
open Topology
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open scoped unitInterval OnePoint
attribute [local instance] freeFintype
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X)

open scoped Classical in
def collapseOutside (x : X) : OnePoint S := if h : x ∈ S then ↑(⟨x,h⟩ : S) else ∞

lemma outside_cont (hs : IsOpen S) : Continuous (collapseOutside S) := by
  rw [continuous_def]
  intro V hV
  let W := ((↑) : S → OnePoint S) ⁻¹' V
  by_cases h : ∞ ∈ V
  · have hc : IsCompact Wᶜ := ((OnePoint.isOpen_iff_of_mem h).mp hV).2
    have he : (collapseOutside S ⁻¹' V)ᶜ = Subtype.val '' Wᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [collapseOutside,hx,W]
      · simp [collapseOutside,hx,W,h]
    exact isClosed_compl_iff.mp (he.symm ▸ (hc.image continuous_subtype_val).isClosed)
  · have ho : IsOpen W := (OnePoint.isOpen_iff_of_notMem h).mp hV
    have he : collapseOutside S ⁻¹' V = Subtype.val '' W := by
      ext x
      by_cases hx : x ∈ S
      · simp [collapseOutside,hx,W]
      · simp [collapseOutside,hx,W,h]
    rw [he]
    exact hs.isOpenMap_subtype_val _ ho

omit [TopologicalSpace X] [T2Space X] in
lemma outside_eq (x : X) (h : x ∉ S) : collapseOutside S x = ∞ := by
  simp [collapseOutside,h]

omit [TopologicalSpace X] [T2Space X] in
lemma inside_eq (x : X) (h : x ∈ S) : collapseOutside S x = ↑(⟨x,h⟩ : S) := by
  simp [collapseOutside,h]
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dilate (s : I) (x : E) := ((1+s.val)/2) • x

lemma dilate_norm (s : I) (x : E) : ‖dilate s x‖ = (1+s.val)/2 * ‖x‖ := by
  rw [dilate,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [s.property.1])]

def Admissible (s : I) (x : E) := ‖x‖ ≤ 1 ∧ (s ≠ 0 → ‖x‖ = 1)

lemma dilate_inj {s t : I} {x y : E} (hx : Admissible s x) (hy : Admissible t y)
    (e : dilate s x = dilate t y) : s = t ∧ x = y := by
  have hn := congrArg norm e
  rw [dilate_norm,dilate_norm] at hn
  have h : s = t := by
    by_cases hs : s = 0
    · by_cases ht : t = 0
      · exact hs.trans ht.symm
      · rw [hs,hy.2 ht] at hn
        have ht' : (0 : ℝ) < t.val := t.property.1.lt_of_ne fun e => ht (Subtype.ext e.symm)
        norm_num at hn
        linarith [hx.1]
    · by_cases ht : t = 0
      · rw [ht,hx.2 hs] at hn
        have hs' : (0 : ℝ) < s.val := s.property.1.lt_of_ne fun e => hs (Subtype.ext e.symm)
        norm_num at hn
        linarith [hy.1]
      · rw [hx.2 hs,hy.2 ht] at hn
        exact Subtype.ext (by linarith)
  subst t
  exact ⟨rfl,smul_right_injective E (show (1+s.val)/2 ≠ 0 by linarith [s.property.1]) e⟩

lemma dilate_surj (v : E) (h : ‖v‖ < 1) :
    ∃ s x, Admissible s x ∧ dilate s x = v := by
  by_cases hv : 2*‖v‖ ≤ 1
  · refine ⟨0,(2:ℝ) • v,⟨?_,by simp⟩,?_⟩
    · simpa [norm_smul] using hv
    · norm_num [dilate,smul_smul]
  · have pos : 0 < ‖v‖ := by linarith
    let t : I := ⟨2*‖v‖-1,by constructor <;> linarith⟩
    have he : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    refine ⟨t,‖v‖⁻¹ • v,⟨he.le,fun _ => he⟩,?_⟩
    rw [dilate,show (1+t.val)/2 = ‖v‖ by dsimp [t]; ring,smul_inv_smul₀ pos.ne']
end

variable {n d : ℕ}

def centered (t : Box n) : Fin n → ℝ := fun i => 2*(t i).val-1

lemma centered_bound (t : Box n) : ‖centered t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  unfold centered
  constructor <;> linarith [(t i).property.1,(t i).property.2]

lemma centered_edge (t : Box n) : ‖centered t‖ = 1 ↔ ∃ i, t i = 0 ∨ t i = 1 := by
  rw [← (centered_bound t).not_lt_iff_eq]
  rw [pi_norm_lt_iff zero_lt_one,not_forall]
  apply exists_congr
  intro i
  rw [Real.norm_eq_abs,abs_lt]
  simp only [centered]
  constructor
  · intro h
    by_cases e : (t i).val = 0
    · exact Or.inl (Subtype.ext e)
    · right
      apply Subtype.ext
      change (t i).val = 1
      push Not at h
      linarith [h (by linarith [lt_of_le_of_ne (t i).property.1 (Ne.symm e)]),(t i).property.2]
  · rintro (h|h) <;> rw [h] <;> norm_num

lemma centered_inj : Function.Injective (centered (n := n)) := by
  intro t u e
  funext i
  apply Subtype.ext
  have h := congrFun e i
  unfold centered at h
  linarith

lemma centered_surj (x : Fin n → ℝ) (h : ‖x‖ ≤ 1) : ∃ t, centered t = x := by
  have h' (i) := abs_le.mp (show |x i| ≤ 1 from (pi_norm_le_iff_of_nonneg zero_le_one).mp h i)
  refine ⟨fun i => ⟨(x i + 1)/2,by constructor <;> linarith [h' i]⟩,?_⟩
  funext i
  simp only [centered]
  ring


abbrev Ambient (n d : ℕ) := Σ b : Blocks n d, b.Normal × (Fin n → ℝ)
def interiorSet (n d : ℕ) : Set (Ambient n d) :=
  {z | ‖z.2.1‖ < 1 ∧ ‖z.2.2‖ < 1}

lemma interior_open (n d : ℕ) : IsOpen (interiorSet n d) := by
  apply isOpen_sigma_iff.mpr
  intro b
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

abbrev Target (n d : ℕ) := OnePoint (interiorSet n d)

def encode (b : Blocks n d) (x : b.Normal) (y : Box n) (s t : I) : Target n d :=
  collapseOutside (interiorSet n d) ⟨b,dilate s x,dilate t (centered y)⟩

lemma top_left (b : Blocks n d) (x : b.Normal) (y : Box n) (t : I) (hx : ‖x‖ = 1) :
    encode b x y 1 t = ∞ := by
  apply outside_eq
  intro h
  have lt : ‖dilate 1 x‖ < 1 := h.1
  norm_num [dilate_norm,hx] at lt

lemma top_right (b : Blocks n d) (x : b.Normal) (y : Box n) (s : I)
    (hy : ∃ i, y i = 0 ∨ y i = 1) : encode b x y s 1 = ∞ := by
  apply outside_eq
  intro h
  have lt : ‖dilate 1 (centered y)‖ < 1 := h.2
  norm_num [dilate_norm,(centered_edge y).mpr hy] at lt

def paint {p w : Bool} (s t : I) (x : CellSum n d p w) : Target n d :=
  encode x.1 x.2.1.val x.2.2.val s t

lemma paint_cont {K : Type} [TopologicalSpace K] (s t : K → I)
    (hs : Continuous s) (ht : Continuous t) (p w : Bool) :
    Continuous (fun z : K × CellSum n d p w => paint (s z.1) (t z.1) z.2) := by
  apply (Homeomorph.prodComm K (CellSum n d p w)).symm.isQuotientMap.continuous_iff.mpr
  apply (Homeomorph.sigmaProdDistrib (X := fun b : Blocks n d => Cell b p w)
    (Y := K)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro b
  change Continuous (fun z : Cell b p w × K =>
    encode b z.1.1.val z.1.2.val (s z.2) (t z.2))
  apply (outside_cont _ (interior_open n d)).comp
  apply continuous_sigmaMk.comp
  unfold dilate centered
  apply Continuous.prodMk
  · fun_prop
  · apply continuous_pi
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    have hu : Continuous (fun a : Cell b p w × K => (a.1.2.val i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst.snd))
    exact ((continuous_const.add (continuous_subtype_val.comp (ht.comp continuous_snd))).div_const _).mul
      ((continuous_const.mul hu).sub continuous_const)

def rowRaw (n d : ℕ) (w : Bool) (t : I) :
    (CellSum n d false w ⊕ Unit) ⊕ I × (CellSum n d true w ⊕ Unit) → Target n d :=
  Sum.elim (Sum.elim (paint 0 t) (fun _ => ∞))
    (fun z => Sum.elim (paint z.1 t) (fun _ => ∞) z.2)

def readRow (n d : ℕ) (w : Bool) (t : I) : row n d w → Target n d :=
  Quot.lift (rowRaw n d w t) (by
    intro x y e
    cases e with
    | bottom a => cases a <;> rfl
    | base s => rfl
    | top a =>
      rcases a with ⟨b,z⟩|x
      · exact top_left b z.1.val z.2.val t (z.1.property.2 rfl)
      · rfl)

lemma readRow_cont (n d : ℕ) (w : Bool) :
    Continuous (fun z : I × row n d w => readRow n d w z.1 z.2) := by
  apply (isQuotientMap_quot_mk (r := coneRel (Excision.added (normalIn n d w)))).continuous_lift_prod_right
  apply (Homeomorph.prodSumDistrib (X := I) (Y := CellSum n d false w ⊕ Unit)
    (Z := I × (CellSum n d true w ⊕ Unit))).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · apply (Homeomorph.prodSumDistrib (X := I) (Y := CellSum n d false w)
      (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr
      ⟨paint_cont (fun _ => 0) id continuous_const continuous_id false w,continuous_const⟩
  · apply (Homeomorph.prodAssoc I I (CellSum n d true w ⊕ Unit)).isQuotientMap.continuous_iff.mpr
    apply (Homeomorph.prodSumDistrib (X := I × I) (Y := CellSum n d true w)
      (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr
      ⟨paint_cont Prod.snd Prod.fst continuous_snd continuous_fst true w,continuous_const⟩

def readRaw (n d : ℕ) : row n d false ⊕ I × row n d true → Target n d :=
  Sum.elim (readRow n d false 0) (fun z => readRow n d true z.1 z.2)

lemma read_rel (n d : ℕ) : ∀ a b, coneRel (boundaryIn n d) a b →
    readRaw n d a = readRaw n d b := by
    intro a b e
    cases e with
    | base => rfl
    | bottom x =>
      induction x using Quot.ind with
      | _ z => rcases z with (x|x)|⟨s,x|x⟩ <;> rfl
    | top x =>
      induction x using Quot.ind with
      | _ z =>
        rcases z with (⟨b,z⟩|x)|⟨s,⟨b,z⟩|x⟩
        · exact top_right b z.1.val z.2.val 0 (z.2.property rfl)
        · rfl
        · exact top_right b z.1.val z.2.val s (z.2.property rfl)
        · rfl

lemma readRaw_cont (n d : ℕ) : Continuous (readRaw n d) := by
  apply continuous_sum_dom.mpr
  refine ⟨?_,readRow_cont n d true⟩
  exact (readRow_cont n d false).comp (f := fun z => ((0:I),z))
    (continuous_const.prodMk continuous_id)

def read (n d : ℕ) : C(model n d,Target n d) :=
  ⟨Quot.lift _ (read_rel n d),continuous_quot_lift _ (readRaw_cont n d)⟩
@[simp] lemma read_point (n d : ℕ) : read n d (model n d).point = ∞ := rfl


def drawRow {w : Bool} (b : Blocks n d) (x : b.Normal) (s : I) (hx : Admissible s x)
    (y : labelPart n w) : row n d w :=
  if hs : s = 0 then
    coneInclusion (Excision.added (normalIn n d w)) (.inl ⟨b,⟨x,hx.1,by simp⟩,y⟩)
  else coneCylinder (Excision.added (normalIn n d w))
    (s,.inl ⟨b,⟨x,hx.1,fun _ => hx.2 hs⟩,y⟩)

lemma drawRow_cyl {w : Bool} (b : Blocks n d) (x : compactPart b.Normal true)
    (s : I) (y : labelPart n w) :
    drawRow b x.val s ⟨x.property.1,fun _ => x.property.2 rfl⟩ y =
      coneCylinder (Excision.added (normalIn n d w)) (s,.inl ⟨b,x,y⟩) := by
  unfold drawRow
  split
  · subst s
    rw [coneCylinder_zero]
    rfl
  · rfl

lemma row_cases {w : Bool} (z : row n d w) :
    z = (row n d w).point ∨ ∃ (b : Blocks n d) (x : b.Normal) (s : I)
      (hx : Admissible s x) (y : labelPart n w), z = drawRow b x s hx y := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with (⟨b,x,y⟩|_)|⟨s,⟨b,x,y⟩|_⟩
    · refine Or.inr ⟨b,x.val,0,⟨x.property.1,by simp⟩,y,?_⟩
      rw [drawRow,dite_eq_left rfl]
      rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨b,x.val,s,_,y,(drawRow_cyl b x s y).symm⟩
    · exact Or.inl (coneCylinder_point _ s)

def draw (b : Blocks n d) (x : b.Normal) (y : Box n) (s t : I)
    (hx : Admissible s x) (hy : Admissible t (centered y)) : model n d :=
  if ht : t = 0 then
    coneInclusion (boundaryIn n d) (drawRow b x s hx ⟨y,by simp [labelPart]⟩)
  else coneCylinder (boundaryIn n d)
    (t,drawRow b x s hx ⟨y,fun _ => (centered_edge y).mp (hy.2 ht)⟩)

lemma draw_cyl (b : Blocks n d) (x : b.Normal) (s : I) (hx : Admissible s x)
    (y : labelPart n true) (t : I) :
    draw b x y.val s t hx ⟨centered_bound _,fun _ => (centered_edge _).mpr (y.property rfl)⟩ =
    coneCylinder (boundaryIn n d) (t,drawRow b x s hx y) := by
  unfold draw
  split
  · subst t
    rw [coneCylinder_zero]
    unfold drawRow
    split <;> rfl
  · rfl

lemma model_cases (z : model n d) :
    z = (model n d).point ∨ ∃ (b : Blocks n d) (x : b.Normal) (y : Box n)
      (s t : I) (hx : Admissible s x) (hy : Admissible t (centered y)),
      z = draw b x y s t hx hy := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with z|⟨t,z⟩
    · rcases row_cases z with rfl|⟨b,x,s,hx,y,rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨b,x,y.val,s,0,hx,⟨centered_bound _,by simp⟩,?_⟩
        rw [draw,dite_eq_left rfl]
        rfl
    · rcases row_cases z with rfl|⟨b,x,s,hx,y,rfl⟩
      · exact Or.inl (coneCylinder_point _ t)
      · exact Or.inr ⟨b,x,y.val,s,t,hx,_,(draw_cyl b x s hx y t).symm⟩

lemma read_draw (b : Blocks n d) (x : b.Normal) (y : Box n) (s t : I)
    (hx : Admissible s x) (hy : Admissible t (centered y)) :
    read n d (draw b x y s t hx hy) = encode b x y s t := by
  unfold draw drawRow
  split_ifs <;> subst_vars <;> rfl


lemma draw_left (b : Blocks n d) (x : b.Normal) (y : Box n) (t : I)
    (hx : Admissible 1 x) (hy : Admissible t (centered y)) :
    draw b x y 1 t hx hy = (model n d).point := by
  unfold draw drawRow
  simp only [dite_eq_right one_ne_zero,coneCylinder_one]
  split
  · rfl
  · exact coneCylinder_point _ _

lemma draw_right (b : Blocks n d) (x : b.Normal) (y : Box n) (s : I)
    (hx : Admissible s x) (hy : Admissible 1 (centered y)) :
    draw b x y s 1 hx hy = (model n d).point := by
  rw [draw,dite_eq_right one_ne_zero,coneCylinder_one]

lemma dilate_lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : I} {x : E} (hx : Admissible s x) (hs : s ≠ 1) : ‖dilate s x‖ < 1 := by
  have h : s.val < 1 := s.property.2.lt_of_ne (fun e => hs (Subtype.ext e))
  rw [dilate_norm]
  nlinarith [s.property.1,hx.1]

lemma chart_or_point (z : model n d) :
    z = (model n d).point ∨ ∃ (b : Blocks n d) (x : b.Normal) (y : Box n)
      (s t : I) (hx : Admissible s x) (hy : Admissible t (centered y))
      (h : (⟨b,dilate s x,dilate t (centered y)⟩ : Ambient n d) ∈ interiorSet n d),
      z = draw b x y s t hx hy ∧ read n d z =
        ↑(⟨⟨b,dilate s x,dilate t (centered y)⟩,h⟩ : interiorSet n d) := by
  rcases model_cases z with e|⟨b,x,y,s,t,hx,hy,rfl⟩
  · exact Or.inl e
  by_cases hs : s = 1
  · subst s
    exact Or.inl (draw_left _ _ _ _ _ _)
  by_cases ht : t = 1
  · subst t
    exact Or.inl (draw_right _ _ _ _ _ _)
  refine Or.inr ⟨b,x,y,s,t,hx,hy,⟨dilate_lt hx hs,dilate_lt hy ht⟩,rfl,?_⟩
  rw [read_draw]
  exact inside_eq _ _ _

lemma read_bijective (n d : ℕ) : Function.Bijective (read n d) := by
  constructor
  · intro a a' e
    rcases chart_or_point a with rfl|⟨b,x,y,s,t,hx,hy,h,rfl,ea⟩ <;>
      rcases chart_or_point a' with rfl|⟨c,u,v,r,q,hu,hv,k,rfl,eb⟩
    · rfl
    · simp [eb] at e
    · simp [ea] at e
    rw [ea,eb] at e
    have eq := congrArg Subtype.val (OnePoint.coe_injective e)
    have ec : b = c := congrArg Sigma.fst eq
    subst c
    have ep := eq_of_heq (Sigma.mk.inj eq).2
    obtain ⟨rfl,rfl⟩ := dilate_inj hx hu (congrArg Prod.fst ep)
    obtain ⟨rfl,ey⟩ := dilate_inj hy hv (congrArg Prod.snd ep)
    obtain rfl := centered_inj ey
    rfl
  · intro a
    induction a using OnePoint.rec with
    | infty => exact ⟨(model n d).point,rfl⟩
    | coe z =>
      rcases z with ⟨⟨b,v,u⟩,hv,hu⟩
      obtain ⟨s,x,hx,rfl⟩ := dilate_surj v hv
      obtain ⟨t,l,hl,rfl⟩ := dilate_surj u hu
      obtain ⟨y,rfl⟩ := centered_surj l hl.1
      refine ⟨draw b x y s t hx hl,?_⟩
      rw [read_draw]
      exact inside_eq _ _ _

lemma compact_cone {X Y : BasedSpace} [CompactSpace X] [CompactSpace Y]
    (f : BasedMap X Y) : CompactSpace (mappingCone f) := by
  change CompactSpace (Quot (coneRel f))
  infer_instance

lemma compact_row (n d : ℕ) (w : Bool) : CompactSpace (row n d w) := by
  have h (p : Bool) : CompactSpace (Cube.plus (CellSum n d p w)) := by
    let := compact_cells n d p w
    change CompactSpace (CellSum n d p w ⊕ Unit)
    infer_instance
  let := h false
  let := h true
  exact compact_cone (Excision.added (normalIn n d w))

lemma compact_model (n d : ℕ) : CompactSpace (model n d) := by
  let := compact_row n d false
  let := compact_row n d true
  exact compact_cone (boundaryIn n d)

lemma ambient_lc (n d : ℕ) : WeaklyLocallyCompactSpace (Ambient n d) where
  exists_compact_mem_nhds := by
    rintro ⟨b,v⟩
    obtain ⟨K,hK,hv⟩ := exists_compact_mem_nhds v
    exact ⟨Sigma.mk b '' K,hK.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hv⟩

def cellHomeo (n d : ℕ) : model n d ≃ₜ Target n d := by
  let := compact_model n d
  let := ambient_lc n d
  let : LocallyCompactSpace (interiorSet n d) := (interior_open n d).locallyCompactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (read_bijective n d))
    (read n d).continuous


@[simp] lemma cellHomeo_point (n d : ℕ) : cellHomeo n d (model n d).point = ∞ := rfl

def ballMap (n d : ℕ) : Ambient n d → Ambient n d :=
  Sigma.map id (fun _ x => (Homeomorph.unitBall x).val)

lemma ballEmbedding (n d : ℕ) : IsOpenEmbedding (ballMap n d) := by
  apply (isOpenEmbedding_sigmaMap Function.injective_id).mpr
  intro b
  exact (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).comp Homeomorph.unitBall.isOpenEmbedding

lemma ballRange (n d : ℕ) : Set.range (ballMap n d) = interiorSet n d := by
  ext ⟨b,x⟩
  have h (c : Blocks n d) (u : c.Normal × (Fin n → ℝ)) :
      u ∈ Metric.ball 0 1 ↔ (⟨c,u⟩ : Ambient n d) ∈ interiorSet n d := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    rfl
  constructor
  · rintro ⟨⟨c,u⟩,e⟩
    rw [← e]
    exact (h c _).mp (Homeomorph.unitBall u).property
  · intro hx
    obtain ⟨v,hv⟩ := Homeomorph.unitBall.surjective (⟨x,(h b x).mpr hx⟩ : Metric.ball (0 : b.Normal × (Fin n → ℝ)) 1)
    refine ⟨⟨b,v⟩,?_⟩
    change (⟨b,(Homeomorph.unitBall v).val⟩ : Ambient n d) = ⟨b,x⟩
    rw [hv]

def ambientHomeo (n d : ℕ) : Ambient n d ≃ₜ interiorSet n d :=
  (ballEmbedding n d).isEmbedding.toHomeomorph.trans (.setCongr (ballRange n d))

def relativeCells (n d : ℕ) : model n d ≃ₜ OnePoint (Ambient n d) :=
  (cellHomeo n d).trans (ambientHomeo n d).symm.onePointCongr

@[simp] lemma relativeCells_point (n d : ℕ) :
    relativeCells n d (model n d).point = ∞ := rfl


abbrev WordCells (n d : ℕ) := Σ _ : {w // Bar.Pure n d w}, Fin (2*n-d) → ℝ

def coordinates (b : Blocks n d) : b.Normal × (Fin n → ℝ) ≃ₜ (Fin (2*n-d) → ℝ) := by
  let e : (b.Free ⊕ Fin n) ≃ Fin (2*n-d) :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,local_dimension])
  exact Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) e)

def wordCellsHomeo (n d : ℕ) : Ambient n d ≃ₜ WordCells n d := by
  let f : Ambient n d → WordCells n d := Sigma.map (Blocks.wordEquiv n d) (fun b => coordinates b)
  have h : IsHomeomorph f := IsHomeomorph.sigmaMap (Blocks.wordEquiv n d).bijective
    (X := fun b : Blocks n d => b.Normal × (Fin n → ℝ))
    (Y := fun _ : {w // Bar.Pure n d w} => Fin (2*n-d) → ℝ)
    (g := fun b => (coordinates b : _ → _)) (fun b => (coordinates b).isHomeomorph)
  exact h.homeomorph f

def bouquet (n d : ℕ) : model n d ≃ₜ OnePoint (WordCells n d) :=
  (relativeCells n d).trans (wordCellsHomeo n d).onePointCongr

@[simp] lemma bouquet_point (n d : ℕ) : bouquet n d (model n d).point = ∞ := rfl

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells



namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells
open Topology TriangleSpec JamesPowerOperationsSpec
open scoped OnePoint unitInterval
set_option maxHeartbeats 600000

def intervalHomeo : Set.Ioo (0 : I) 1 ≃ₜ ℝ := by
  let f : Set.Ioo (0 : I) 1 ≃ₜ Set.Ioo (-1 : ℝ) 1 := {
    toFun := fun t => ⟨2*t.val.val-1,by
      have h : 0 < t.val.val ∧ t.val.val < 1 := t.property
      constructor <;> linarith [h.1,h.2]⟩
    invFun := fun y =>
      let h : 0 < (y.val+1)/2 ∧ (y.val+1)/2 < 1 := by
        constructor <;> linarith [y.property.1,y.property.2]
      ⟨⟨_,h.1.le,h.2.le⟩,h⟩
    left_inv := by intro t; apply Subtype.ext; apply Subtype.ext; dsimp; ring
    right_inv := by intro t; apply Subtype.ext; dsimp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by dsimp; fun_prop }
  exact f.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

section
variable (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

abbrev compactified := based (OnePoint X) ∞

def coreSet : Set (I × OnePoint X) :=
  Set.Ioo (0 : I) 1 ×ˢ Set.range ((↑) : X → OnePoint X)

omit [T2Space X] [LocallyCompactSpace X] in
lemma core_open : IsOpen (coreSet X) :=
  isOpen_Ioo.prod OnePoint.isOpenEmbedding_coe.isOpen_range

def coreHomeo : coreSet X ≃ₜ ℝ × X :=
  (Homeomorph.Set.prod _ _).trans
    (intervalHomeo.prodCongr OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm)
omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in

lemma core_compl (z : I × OnePoint X) :
    z ∉ coreSet X ↔ z.1 = 0 ∨ z.1 = 1 ∨ z.2 = ∞ := by
  rcases z with ⟨t,x⟩
  have ht : 0 < t ↔ t ≠ 0 := lt_iff_le_and_ne.trans
    (and_iff_right (unitInterval.nonneg t) |>.trans ne_comm)
  have hu : t < 1 ↔ t ≠ 1 := lt_iff_le_and_ne.trans (and_iff_right (unitInterval.le_one t))
  cases x using OnePoint.rec <;> simp [coreSet,ht,hu]
  tauto

def readSusp : BasedMap (suspension (compactified X)) (compactified (coreSet X)) :=
  suspDesc ⟨collapseOutside (coreSet X), outside_cont (coreSet X) (core_open X)⟩
    (fun z hz => outside_eq _ _ ((core_compl X z).mpr hz))

lemma susp_cases (z : suspension (compactified X)) :
    z = (suspension (compactified X)).point ∨
    ∃ u : coreSet X, z = suspMk (compactified X) u.val.1 u.val.2 ∧ readSusp X z = OnePoint.some u := by
  induction z using Quot.ind with
  | _ p =>
    by_cases hp : p ∈ coreSet X
    · exact Or.inr ⟨⟨p,hp⟩,rfl,inside_eq _ _ hp⟩
    · exact Or.inl (suspMk_eq_point ((core_compl X p).mp hp))

lemma readSusp_bijective : Function.Bijective (readSusp X) := by
  have h : readSusp X (suspension (compactified X)).point = ∞ := (readSusp X).point_eq
  constructor
  · intro a b e
    rcases susp_cases X a with rfl|⟨u,rfl,hu⟩ <;>
      rcases susp_cases X b with rfl|⟨v,rfl,hv⟩
    · rfl
    · rw [h,hv] at e
      exact (OnePoint.coe_ne_infty _ e.symm).elim
    · rw [h,hu] at e
      exact (OnePoint.coe_ne_infty _ e).elim
    · rw [hu,hv] at e
      rw [OnePoint.coe_injective e]
  · intro y
    cases y using OnePoint.rec with
    | infty => exact ⟨_,h⟩
    | coe u => exact ⟨suspMk (compactified X) u.val.1 u.val.2,inside_eq _ _ u.property⟩


def suspHomeo : suspension (compactified X) ≃ₜ OnePoint (ℝ × X) := by
  let : LocallyCompactSpace (coreSet X) := (core_open X).locallyCompactSpace
  let : CompactSpace (suspension (compactified X)) := by
    change CompactSpace (Quot (collapseRel (fun z : I × OnePoint X =>
      z.1 = 0 ∨ z.1 = 1 ∨ z.2 = ∞)))
    infer_instance
  let : T2Space (compactified (coreSet X)) := inferInstanceAs (T2Space (OnePoint (coreSet X)))
  exact (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (readSusp_bijective X))
    (readSusp X).hom.continuous).trans (coreHomeo X).onePointCongr

lemma suspHomeo_point : suspHomeo X (suspension (compactified X)).point = ∞ :=
  congrArg (coreHomeo X).onePointCongr (readSusp X).point_eq

lemma compactifiedCG : IsCGWH (compactified X) := by
  refine ⟨?_,?_⟩
  · change UCompactlyGeneratedSpace.{0} (OnePoint X)
    infer_instance
  · let : T2Space (compactified X) := inferInstanceAs (T2Space (OnePoint X))
    exact fun K a b => isClosed_eq a.continuous b.continuous

end

open JointGeometry.StableModels.SuspensionGeometry.Specs
open _root_.IndexGeometry.TOP05.Sequential
def transportW {A B : BasedSpace.{0}} (ha : IsCGWH A) (hb : IsCGWH B)
    (e : A ≃ₜ B) (he : e A.point = B.point) : W A ha ≅ W B hb := by
  let f : BasedMap A B := ⟨⟨e,e.continuous⟩,he⟩
  have h : Triangles.invertible f :=
    ⟨⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩,
      e.left_inv,e.right_inv⟩
  exact L.mapIso (Triangles.liftIso (A := suspensionSpectrumOf ⟨A,ha⟩)
    (B := suspensionSpectrumOf ⟨B,hb⟩) _ (Triangles.free_iso (E := suspensionSpectrum B) f h (fun n => Triangles.invId _)))

def suspW {A : BasedSpace.{0}} (ha : IsCGWH A) (hs : IsCGWH (suspension A)) :
    W (suspension A) hs ≅ T.functor.obj (W A ha) := by
  let F := suspensionSpectrumOf ⟨A,ha⟩
  let f := suspensionSpectrumExtension (E := forwardShift F.obj) (BasedMap.id (suspension A))
  have h : IsIso f := Triangles.free_iso (E := forwardShift F.obj) (BasedMap.id (suspension A)) (Triangles.invId _) (fun n => Triangles.invId _)
  exact L.mapIso (Triangles.liftIso (A := suspensionSpectrumOf ⟨suspension A,hs⟩)
    (B := forwardShiftFunctor.obj F) f h) ≪≫
    JointGeometry.StableModels.stableShiftEquivalence_forward.some.app F


section
variable (J : Type)

abbrev planes (m : ℕ) := Σ _ : J, Fin m → ℝ

local instance planes_lc (m : ℕ) : WeaklyLocallyCompactSpace (planes J m) where
  exists_compact_mem_nhds := by
    rintro ⟨b,v⟩
    obtain ⟨K,hK,hv⟩ := exists_compact_mem_nhds v
    exact ⟨Sigma.mk b '' K,hK.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hv⟩

def nextPlane (m : ℕ) : ℝ × planes J m ≃ₜ planes J (m+1) := by
  let e : (Fin m → ℝ) × ℝ ≃ₜ (Fin (m+1) → ℝ) :=
    ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm).trans
      (Fin.appendHomeomorph m 1)
  let f : (Σ _ : J, (Fin m → ℝ) × ℝ) → planes J (m+1) := Sigma.map id (fun _ => e)
  have hf : IsHomeomorph f := IsHomeomorph.sigmaMap Function.bijective_id
    (X := fun _ : J => (Fin m → ℝ) × ℝ) (Y := fun _ : J => Fin (m+1) → ℝ)
    (g := fun _ => ⇑e) (fun _ => e.isHomeomorph)
  exact (Homeomorph.prodComm _ _).trans
    (Homeomorph.sigmaProdDistrib.trans (hf.homeomorph f))

lemma planesLC (m : ℕ) : LocallyCompactSpace (planes J m) := inferInstance
lemma planesCG (m : ℕ) : IsCGWH (compactified (planes J m)) := compactifiedCG _
abbrev planeW (m : ℕ) := W (compactified (planes J m)) (compactifiedCG _)

def advance (m : ℕ) : planeW J (m+1) ≅ T.functor.obj (planeW J m) := by
  let A := compactified (planes J m)
  let e := (suspHomeo (planes J m)).trans (nextPlane J m).onePointCongr
  have h : e (suspension A).point = ∞ :=
    congrArg (nextPlane J m).onePointCongr (suspHomeo_point (planes J m))
  let hs := suspension_isCGWH _ (compactifiedCG (planes J m))
  exact (transportW hs (planesCG J (m+1)) e h).symm ≪≫ suspW (planesCG J m) hs

def shifted (m : ℕ) : planeW J m ≅ (U m).functor.obj (planeW J 0) :=
  match m with
  | 0 => Iso.refl _
  | k+1 => advance J k ≪≫ T.functor.mapIso (shifted k)

end

abbrev WordsAt (n d : ℕ) := {w // Bar.Pure n d w}

def relativeShift (n d : ℕ) :
    W (relativeStage n d) (relativeCG n d) ≅
    (U (2*n-d)).functor.obj (planeW (WordsAt n d) 0) :=
  (relativeIso n d).symm ≪≫
    transportW (modelCG n d) (planesCG (WordsAt n d) (2*n-d))
      (bouquet n d) (bouquet_point n d) ≪≫ shifted _ _


section
variable (J : Type) [Finite J]
abbrev dots (J : Type) := compactified (planes J 0)

def dot (j : J) : dots J := OnePoint.some (⟨j,0⟩ : planes J 0)

omit [Finite J] in
lemma dots_cases (z : dots J) : z = (dots J).point ∨ ∃ j, z = dot J j := by
  cases z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe p =>
    rcases p with ⟨j,v⟩
    rw [Subsingleton.elim v 0]
    exact Or.inr ⟨j,rfl⟩

local instance dotsT2 : T2Space (dots J) := by
  let : LocallyCompactSpace (planes J 0) := planesLC J 0
  exact inferInstanceAs (T2Space (OnePoint (planes J 0)))

local instance dotsDiscrete : DiscreteTopology (dots J) := by
  let f : Option J → dots J := fun x => Option.elim x (dots J).point (dot J)
  have hs : Function.Surjective f := by
    intro z
    rcases dots_cases J z with rfl|⟨j,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩
  let := Finite.of_surjective f hs
  infer_instance

def dotsCW : BasedCW.{0} :=
  ⟨dots J,dotsT2 J,CWComplex.ofDiscreteTopology,⟨(dots J).point,Set.mem_univ _⟩,
    0,Metric.mem_ball_self zero_lt_one,rfl⟩

def includeDot (j : J) : BasedMap Triangles.S0.{0} (dots J) :=
  ⟨⟨fun x : ULift.{0} Bool => if x.down then dot J j else (dots J).point,
     @continuous_of_discreteTopology (ULift.{0} Bool) _ _ _ _ _⟩,rfl⟩

variable {J}
def assemble {Y : BasedSpace.{0}} (g : J → BasedMap Triangles.S0.{0} Y) :
    BasedMap (dots J) Y :=
  ⟨⟨fun z => OnePoint.rec Y.point (fun p : planes J 0 => g p.1 (ULift.up true)) z,
    continuous_of_discreteTopology⟩,rfl⟩

lemma assemble_dot {Y : BasedSpace.{0}} (g : J → BasedMap Triangles.S0.{0} Y) (j : J) :
    (assemble g).comp (includeDot J j) = g j := by
  apply BasedMap.ext
  rintro ⟨_|_⟩
  · exact (g j).point_eq.symm
  · rfl


lemma dot_homotopy {Y : BasedSpace.{0}} {a b : BasedMap (dots J) Y}
    (h : ∀ j, (a.comp (includeDot J j)).hom.HomotopicRel
      (b.comp (includeDot J j)).hom {Triangles.S0.point}) :
    a.hom.HomotopicRel b.hom {(dots J).point} := by
  let H (j : J) := (h j).some
  let F : C(I × dots J,Y) := ⟨fun z =>
    OnePoint.rec Y.point (fun p : planes J 0 => H p.1 (z.1,ULift.up true)) z.2,
    continuous_prod_of_discrete_right.mpr (by
      intro x
      cases x using OnePoint.rec with
      | infty => exact continuous_const
      | coe p => exact (H p.1).continuous.comp (continuous_id.prodMk continuous_const))⟩
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    rcases dots_cases J x with rfl|⟨j,rfl⟩
    · exact a.point_eq.symm
    · exact (H j).apply_zero (ULift.up true)
  · intro x
    rcases dots_cases J x with rfl|⟨j,rfl⟩
    · exact b.point_eq.symm
    · exact (H j).apply_one (ULift.up true)
  · rintro _ _ (rfl : _ = (dots J).point)
    exact a.point_eq.symm

variable (J)
open private sphereZeroCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
abbrev dotMap (j : J) : L.obj Triangles.sphereSeq.{0} ⟶ planeW J 0 :=
  L.map (freeMap (X := ⟨_,basedCW_isCGWH sphereZeroCW⟩)
    (Y := ⟨dots J,planesCG J 0⟩) (includeDot J j))

lemma dot_maps (D : stableCategory.{0}) :
    Function.Bijective (fun a : planeW J 0 ⟶ D => fun j => dotMap J j ≫ a) := by
  obtain ⟨E,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective D
  obtain ⟨Q,η,h⟩ := spectrification.{0}
  have hi : IsIso (L.map (η.app E)) := convenientStableEquivalence.Q_inverts _ (h E).2
  have adj := JointGeometry.StableModels.suspensionSpectrumAdjunction Q η
    (fun A => (h A).1) (fun A => (h A).2)
  obtain ⟨e,he⟩ := adj (dotsCW J) E
  obtain ⟨s,hs⟩ := adj sphereZeroCW E
  let Y := (Q.obj E).obj.stage 0
  have eq (a : BasedMap (dots J) Y) (j : J) :
      dotMap J j ≫ e (Quotient.mk _ a) = s (Quotient.mk _ (a.comp (includeDot J j))) := by
    apply (cancel_mono (L.map (η.app E))).mp
    erw [Category.assoc,he,hs]
    unfold dotMap
    erw [← Functor.map_comp]
    apply congrArg L.map
    apply ObjectProperty.hom_ext
    exact Triangles.free_ext (fun _ => rfl)
  apply (e.bijective.of_comp_iff _).mp
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    intro hab
    apply Quotient.sound
    apply dot_homotopy
    intro j
    have hh := congrFun hab j
    change dotMap J j ≫ e _ = dotMap J j ≫ e _ at hh
    erw [eq,eq] at hh
    exact Quotient.exact (s.injective hh)
  · intro g
    let a := fun j => (s.symm (g j)).out
    refine ⟨Quotient.mk _ (assemble a),?_⟩
    funext j
    exact (eq (assemble a) j).trans (by erw [assemble_dot]; exact
      (congrArg s (Quotient.out_eq _)).trans (s.apply_symm_apply _))

def dotsColimit : IsColimit (Cofan.mk _ (dotMap J)) :=
  Cofan.IsColimit.mk _ (fun s => ((dot_maps J s.pt).2 s.inj).choose)
    (fun s i => congrFun ((dot_maps J s.pt).2 s.inj).choose_spec i)
    (fun s _ h => (dot_maps J s.pt).1 ((funext h).trans
      ((dot_maps J s.pt).2 s.inj).choose_spec.symm))
end


open TheoriesSpec MonoidalCategory ModOperationsSpec
open private shiftedTargetIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

def shiftSphere (j : ℤ) (m : ℕ) :
    (U m).functor.obj (Connectivity.D.{0} j) ≅ Connectivity.D (j+m) := by
  induction m with
  | zero => rw [Nat.cast_zero,add_zero]; exact Iso.refl _
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact T.functor.mapIso ih ≪≫ shiftedTargetIso Triangles.sphereSeq (j+m)

def differenceSphere (s m : ℕ) :
    (U s).inverse.obj ((U m).functor.obj (L.obj Triangles.sphereSeq.{0})) ≅
      Connectivity.D ((m:ℤ)-s) := by
  let e : (U m).functor.obj (L.obj Triangles.sphereSeq.{0}) ≅ Connectivity.D (m:ℤ) :=
    shiftSphere 0 m ≪≫ eqToIso (by rw [zero_add])
  let a := shiftSphere ((m:ℤ)-s) s ≪≫ eqToIso (by rw [sub_add_cancel] :
    Connectivity.D.{0} ((m:ℤ)-s+s) = Connectivity.D m)
  exact (U s).inverse.mapIso (e ≪≫ a.symm) ≪≫ ((U s).unitIso.app _).symm

def homPost {C : Type*} [Category* C] [Preadditive C] (X : C) {A B : C} (i : A ≅ B) :
    (X ⟶ A) ≃+ (X ⟶ B) :=
  { (Iso.refl X).homCongr i with
    map_add' := by intro x y; simp [Preadditive.add_comp] }

def dotHom [Preadditive Ho.{0}] (F : stableCategory.{0} ⥤ Ho.{0}) [F.IsLeftAdjoint]
    (J : Type) [Finite J] (X : Ho.{0}) :
    (X ⟶ F.obj (planeW J 0)) ≃+ (J → (X ⟶ F.obj (L.obj Triangles.sphereSeq.{0}))) := by
  classical
  let := Fintype.ofFinite J
  let h := isColimitCofanMkObjOfIsColimit F (fun _ : J => L.obj Triangles.sphereSeq.{0})
    (dotMap J) (dotsColimit J)
  let b := Bicone.ofColimitCocone h
  let hb := (biconeIsBilimitOfColimitCoconeOfIsColimit h).isLimit
  exact {
    toFun := fun f j => f ≫ b.π j
    invFun := fun g => hb.lift (Fan.mk X g)
    left_inv := fun f => hb.hom_ext (by rintro ⟨j⟩; exact hb.fac _ ⟨j⟩)
    right_inv := fun g => funext fun j => hb.fac _ ⟨j⟩
    map_add' := fun x y => funext fun j => Preadditive.add_comp _ _ _ _ _ _ }

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}] (E : Ho.{0})
  (S : ℤ → Ho.{0}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

abbrev relativeHomology (n s d r : ℕ) :=
  letI := P.derived
  (S ((2:ℤ)*n-r-s) ⟶ E ⊗ P.comparison.functor.obj
    ((U s).inverse.obj (W (relativeStage n d) (relativeCG n d))))

abbrev cellFunctor (s m : ℕ) :=
  letI := P.derived
  (U m).functor ⋙ (U s).inverse ⋙ P.comparison.functor ⋙ tensorLeft E

omit [Preadditive Ho.{0}] in
lemma leftAdj (s m : ℕ) : (cellFunctor P E s m).IsLeftAdjoint := by
  let := P.derived
  let := Exactness.tensorAdjoint P E
  unfold cellFunctor
  infer_instance

def singleCell (s m : ℕ) :
    letI := P.derived
    (cellFunctor P E s m).obj (L.obj Triangles.sphereSeq.{0}) ≅ S ((m:ℤ)-s) ⊗ E := by
  let := P.derived
  let := P.braiding
  let i := (ModOperations.Coefficients.identifySphere P S π nat ((m:ℤ)-s)).some
  exact (tensorLeft E).mapIso (P.comparison.functor.mapIso (differenceSphere s m) ≪≫ i) ≪≫
    β_ E _


omit [Preadditive Ho.{0}] in
lemma word_bound {n d : ℕ} (w : WordsAt n d) : d ≤ n := by
  let b := (Blocks.wordEquiv n d).symm w
  simpa using Fintype.card_le_of_surjective _ b.onto

def relativeSplit (n s d r : ℕ) :
    letI := P.derived
    relativeHomology P E S n s d r ≃+
      (WordsAt n d → (S ((2:ℤ)*n-r-s) ⟶ S ((2:ℤ)*n-d-s) ⊗ E)) := by
  let := P.derived
  let : Finite (WordsAt n d) := finite_words n d
  let G := (U s).inverse ⋙ P.comparison.functor ⋙ tensorLeft E
  let F := cellFunctor P E s (2*n-d)
  let : F.IsLeftAdjoint := leftAdj P E s _
  let X := S ((2:ℤ)*n-r-s)
  let e := homPost X (G.mapIso (relativeShift n d))
  let a := singleCell P E S π nat s (2*n-d)
  refine e.trans ((dotHom F (WordsAt n d) X).trans (AddEquiv.piCongrRight fun w => ?_))
  have h := word_bound w
  exact homPost X (a ≪≫ eqToIso (by
    have he : ((↑(2*n-d) : ℤ)-s) = (2:ℤ)*n-d-s := by omega
    rw [he]))

variable {p : ℕ} [Fact p.Prime]
def relativeCoord (n s d : ℕ) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj E], Duality E S (field.{0} p) →
      relativeHomology P E S n s d d ≃+ (WordsAt n d → ZMod p) := by
  let := P.derived
  let := P.braiding
  intro _ dual
  exact (relativeSplit P E S π nat n s d d).trans (AddEquiv.piCongrRight
    (fun _ => (dual.2 _).choose.trans AddEquiv.ulift))

include nat in
lemma relativeOff (n s d r : ℕ) (h : d ≠ r) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj E], Duality E S (field.{0} p) →
      Subsingleton (relativeHomology P E S n s d r) := by
  let := P.derived
  let := P.braiding
  intro _ dual
  let e := relativeSplit P E S π nat n s d r
  let := (dual.2 ((2:ℤ)*n-d-s)).choose_spec.1 ((2:ℤ)*n-r-s) (by omega)
  exact e.injective.subsingleton
end

namespace Sequence
open Exactness CategoryTheory.Functor
open JointGeometry.StableModels.SuspensionGeometry.Specs

def commute (s : ℕ) : (U s).inverse ⋙ T.functor ≅ T.functor ⋙ (U s).inverse := by
  induction s with
  | zero => exact Iso.refl _
  | succ s h =>
    let e : T.inverse ⋙ T.functor ≅ T.functor ⋙ T.inverse :=
      T.counitIso ≪≫ T.unitIso
    exact isoWhiskerLeft T.inverse h ≪≫ isoWhiskerRight e (U s).inverse

variable (P : Presentation.{0}) (R : ConvenientSpectrum.{0}) (s : ℕ)

abbrev theory := (U s).inverse ⋙ smashF P R

instance adjoint : (theory P R s).IsLeftAdjoint := by
  let := smashAdj P R
  unfold theory
  infer_instance

def sigma : SuspensionLaw (theory P R s) := by
  let a : theory P R s ⋙ shiftF ≅ shiftF ⋙ theory P R s :=
    isoWhiskerLeft (U s).inverse (smashShift P R) ≪≫
      isoWhiskerRight (commute s) (smashF P R)
  intro j
  exact isoWhiskerLeft (L ⋙ theory P R s) (piShift j) ≪≫
    isoWhiskerLeft L (isoWhiskerRight a (Triangles.P (j+1))) ≪≫
    isoWhiskerRight shiftIso.symm (G (theory P R s) (j+1))

variable (n : ℕ)
abbrev degreeAt (n s r : ℕ) := (2:ℤ)*n-r-s
abbrev stageObj (n d : ℕ) : Spaces.Objects := ⟨StageCone n d,stageCG n d⟩
abbrev A (n d : ℕ) := suspensionSpectrumOf (stageObj n d)
abbrev arrow (n d : ℕ) : A n (d+1) ⟶ A n d :=
  freeMap (X := stageObj n (d+1)) (Y := stageObj n d) (stepMap n d)
abbrev B (n d : ℕ) := convenientMappingCofiber (arrow n d)
abbrev value (r : ℕ) := G (theory P R s) (degreeAt n s r)
abbrev H (d r : ℕ) := (value P R s n r).obj (L.obj (A n d))
abbrev K (d r : ℕ) := (value P R s n r).obj (L.obj (B n d))
def step (d r : ℕ) : H P R s n (d+1) r →+ H P R s n d r :=
  ((value P R s n r).map (L.map (arrow n d))).hom
def quotient (d r : ℕ) : H P R s n d r →+ K P R s n d r :=
  ((value P R s n r).map (L.map (convenientCofiberInclusion (arrow n d)))).hom

def shiftAt (r : ℕ) :
    L ⋙ value P R s n (r+1) ≅ suspensionFunctor ⋙ L ⋙ value P R s n r :=
  sigma P R s (degreeAt n s (r+1)) ≪≫ eqToIso (by
    rw [show degreeAt n s (r+1) + 1 = degreeAt n s r by unfold degreeAt; omega])

def boundary (d r : ℕ) : K P R s n d r →+ H P R s n (d+1) (r+1) :=
  (((value P R s n r).map (L.map (convenientBoundary (arrow n d)))) ≫
    (shiftAt P R s n r).inv.app (A n (d+1))).hom

lemma exact (d r : ℕ) :
    Function.Exact (step P R s n d r) (quotient P R s n d r) ∧
    Function.Exact (quotient P R s n d r) (boundary P R s n d r) ∧
    Function.Exact (boundary P R s n d r) (step P R s n d (r+1)) := by
  let := Triangles.additive.{0}.choose
  let f := arrow n d
  let V := value P R s n r
  let a := (shiftAt P R s n r).app (A n (d+1))
  let b := (shiftAt P R s n r).app (A n d)
  have hb (x : K P R s n d r) :
      a.hom (boundary P R s n d r x) = V.map (L.map (convenientBoundary f)) x := by
    change a.hom ((V.map (L.map (convenientBoundary f)) ≫ a.inv) x) = _
    erw [← ConcreteCategory.comp_apply,Category.assoc,a.inv_hom_id,Category.comp_id]
    rfl
  obtain ⟨h₁,h₂,h₃⟩ := Triangles.exactness inferInstance f
  refine ⟨exactG _ (fun X => (h₁ X).1) _,?_,?_⟩
  · exact Exactness.transfer (AddEquiv.refl _) (AddEquiv.refl _) a.addCommGroupIsoToAddEquiv
      (f := quotient P R s n d r) (g := boundary P R s n d r)
      (exactG (theory P R s) (fun X => (h₂ X).1) (degreeAt n s r)) (fun _ => rfl) hb
  · exact Exactness.transfer (AddEquiv.refl _) a.addCommGroupIsoToAddEquiv b.addCommGroupIsoToAddEquiv
      (f := boundary P R s n d r) (g := step P R s n d (r+1))
      (exactG (theory P R s) (fun X => (h₃ X).1) (degreeAt n s r)) hb
      (fun x => ConcreteCategory.congr_hom ((shiftAt P R s n r).hom.naturality f) x)


def cofiberIso (n d : ℕ) : L.obj (B n d) ≅ W (relativeStage n d) (relativeCG n d) := by
  apply Classical.choice
  obtain ⟨_,_,_,_,i,_⟩ := Triangles.freeCofiber
    (X := stageObj n (d+1)) (Y := stageObj n d) (stepMap n d)
  exact ⟨L.mapIso i.symm⟩

lemma stage_trivial {n d : ℕ} (h : n < d) (z : StageCone n d) :
    z = (StageCone n d).point := by
  have no (x : stage n d) : False := by
    exact Set.eq_empty_iff_forall_notMem.mp (stage_start h) _ x.property
  induction z using Quot.ind with
  | _ p =>
    rcases p with (x|_)|⟨t,x|_⟩
    · exact (no x).elim
    · rfl
    · exact (no x.val).elim
    · exact coneCylinder_point _ t

def emptyIso {n d : ℕ} (h : n < d) : L.obj (A n d) ≅ planeW Empty 0 := by
  let e : StageCone n d ≃ₜ dots Empty := {
    toFun := fun _ => (dots Empty).point
    invFun := fun _ => (StageCone n d).point
    left_inv := fun z => (stage_trivial h z).symm
    right_inv := by
      intro z
      rcases dots_cases Empty z with rfl|⟨j,_⟩
      · rfl
      · exact j.elim
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }
  exact transportW (stageCG n d) (planesCG Empty 0) e rfl

variable [Preadditive Ho.{0}] (S : ℤ → Ho.{0})
  (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)

def evaluated (r : ℕ) (D : stableCategory.{0}) :
    letI := P.derived
    (value P R s n r).obj D ≃+
      (S (degreeAt n s r) ⟶ underlying P R ⊗ P.comparison.functor.obj ((U s).inverse.obj D)) := by
  let := P.derived
  let Y := underlying P R ⊗ P.comparison.functor.obj ((U s).inverse.obj D)
  exact ((comparePi P (degreeAt n s r)).app Y).addCommGroupIsoToAddEquiv.trans (π _ Y).symm

def relativeValue (d r : ℕ) : K P R s n d r ≃+ relativeHomology P (underlying P R) S n s d r :=
  ((value P R s n r).mapIso (cofiberIso n d)).addCommGroupIsoToAddEquiv.trans
    (evaluated P R s n S π r _)

include π in
lemma empty (d r : ℕ) (h : n < d) : Subsingleton (H P R s n d r) := by
  let := P.derived
  let F := cellFunctor P (underlying P R) s 0
  let : F.IsLeftAdjoint := leftAdj P (underlying P R) s 0
  let e := ((value P R s n r).mapIso (emptyIso h)).addCommGroupIsoToAddEquiv.trans
    (evaluated P R s n S π r _)
  exact (e.trans (dotHom F Empty (S (degreeAt n s r)))).injective.subsingleton


variable (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
variable {p : ℕ} [Fact p.Prime]

def basis :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
      ∀ d, K P R s n d d ≃+ (WordsAt n d → ZMod p) := by
  let := P.derived
  let := P.braiding
  intro _ dual d
  exact (relativeValue P R s n S π d d).trans
    (relativeCoord P (underlying P R) S π nat n s d dual)

include nat in
lemma off :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
      ∀ d r, d ≠ r → Function.Surjective (step P R s n d r) := by
  let := P.derived
  let := P.braiding
  intro _ dual d r h x
  let := relativeOff P (underlying P R) S π nat n s d r h dual
  apply ((exact P R s n d r).1 x).mp
  exact (relativeValue P R s n S π d r).injective (Subsingleton.elim _ _)

def differential (d : ℕ) : K P R s n d d →+ K P R s n (d+1) (d+1) :=
  (quotient P R s n (d+1) (d+1)).comp (boundary P R s n d d)

open Bar

def Incidence (e : ∀ d, K P R s n d d ≃+ (WordsAt n d → ZMod p)) : Prop :=
  ∀ d (f : Word → ZMod p) (w : WordsAt n (d+1)),
    e (d+1) (differential P R s n d ((e d).symm fun v => f v.val)) w =
      shuffleCoboundary f w.val

def filtration :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
      ∀ e, Incidence (p := p) P R s n e → Filtration p n (fun d r => H P R s n d r) := by
  let := P.derived
  let := P.braiding
  intro _ dual e he
  refine {
    step := step P R s n
    empty := fun d r h x => (empty P R s n S π d r h).elim _ _
    off := off P R s n S π nat dual
    coord := fun d => (e d).toAddMonoidHom.comp (quotient P R s n d d)
    connect := fun d => (boundary P R s n d d).comp (e d).symm.toAddMonoidHom
    ker := ?_
    cycle := ?_
    exact_coord := ?_
    composite := ?_
    shuffle := he }
  · intro d x hx
    apply ((exact P R s n d d).1 x).mp
    exact (e d).injective (hx.trans (map_zero _).symm)
  · intro d x
    change boundary P R s n d d ((e d).symm (e d _)) = 0
    rw [AddEquiv.symm_apply_apply]
    exact ((exact P R s n d d).2.1 _).mpr ⟨x,rfl⟩
  · intro d z h
    obtain ⟨x,hx⟩ := ((exact P R s n d d).2.1 ((e d).symm z)).mp h
    exact ⟨x,(e d).eq_symm_apply.mp hx⟩
  · intro d z
    exact ((exact P R s n d d).2.2 _).mpr ⟨(e d).symm z,rfl⟩


omit [Preadditive Ho.{0}] in
lemma differential_squared (d : ℕ) (x : K P R s n d d) :
    differential P R s n (d+1) (differential P R s n d x) = 0 := by
  have z := ((exact P R s n (d+1) (d+1)).2.1 _).mpr
    ⟨boundary P R s n d d x,rfl⟩
  simp only [differential,AddMonoidHom.comp_apply,z,map_zero]

def terminal (h : IsCGWH (JamesSplittingSpec.power n 1)) (r : ℕ) :
    letI := P.derived
    H P R s n 0 r ≃+
      (S (degreeAt n s r) ⟶ underlying P R ⊗ P.comparison.functor.obj
        ((U s).inverse.obj (L.obj (suspensionSpectrumOf ⟨JamesSplittingSpec.power n 1,h⟩)))) := by
  let := P.derived
  let i := transportW (stageCG n 0) (Cube.coneCG n) (stageZero n) rfl ≪≫
    Cube.stableComparison n h
  exact ((value P R s n r).mapIso i).addCommGroupIsoToAddEquiv.trans
    (evaluated P R s n S π r _)

include nat in
theorem comparison_of_incidence {i : ℕ} (hi : 0 < i)
    (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    (∃ e, Incidence (p := p) P R (i*(p*2-2)) (p*i) e) →
    ∀ k : ℕ, k ≤ i →
      Comparison p (p*i) (2*i-k) (S k ⟶ underlying P R ⊗ P.comparison.functor.obj
        ((U (i*(p*2-2))).inverse.obj (L.obj (suspensionSpectrumOf
          ⟨JamesSplittingSpec.power (p*i) 1,h⟩)))) := by
  let := P.derived
  let := P.braiding
  rintro _ dual ⟨e,he⟩ k hk
  let F := filtration P R (i*(p*2-2)) (p*i) S π nat dual e he
  have dim := degree (p := p) hk
  have hd : degreeAt (p*i) (i*(p*2-2)) (2*i-k) = (k:ℤ) := by unfold degreeAt; omega
  have t := terminal P R (i*(p*2-2)) (p*i) S π h (2*i-k)
  rw [hd] at t
  exact JamesPowerColumns.transfer t (F.compare (by omega))


section Entries
omit [Preadditive Ho.{0}]

lemma faces_congr (u : Word) (hu : Positive u) (f g : Word → ZMod p)
    (h : ∀ v : Word, Positive v → v.sum = u.sum → v.length+1 = u.length → f v = g v) :
    δ f u = δ g u := by
  induction u generalizing f g with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b t =>
      have ha := hu a (by simp)
      have ht : Positive (b::t) := fun x hx => hu x (List.mem_cons_of_mem _ hx)
      have hm : Positive ((a+b)::t) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · omega
        · exact ht _ (List.mem_cons_of_mem _ h')
      rw [face,face g,h _ hm (by simp [add_assoc]) (by simp)]
      congr 1
      apply ih ht
      intro v hv hs hl
      apply h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · exact ha
        · exact hv _ h'
      · simp only [List.sum_cons,hs]
      · simp only [List.length_cons] at *
        omega

def deltaAt (w : Word) : (Word → ZMod p) →+ ZMod p :=
  AddMonoidHom.ofMapSub (fun f => δ f w) (fun f g => sub_face f g w)

def spike (p : ℕ) (v : Word) : Word → ZMod p := fun u => if u = v then 1 else 0

def restrictWords (n d p : ℕ) : (Word → ZMod p) →+ (WordsAt n d → ZMod p) where
  toFun f v := f v.val
  map_zero' := rfl
  map_add' _ _ := rfl

def entry (e : ∀ d, K P R s n d d ≃+ (WordsAt n d → ZMod p))
    (d : ℕ) (w : WordsAt n (d+1)) : (Word → ZMod p) →+ ZMod p :=
  let eval : (WordsAt n (d+1) → ZMod p) →+ ZMod p := ⟨⟨fun g => g w,rfl⟩,fun _ _ => rfl⟩
  eval.comp ((e (d+1)).toAddMonoidHom.comp ((differential P R s n d).comp
    ((e d).symm.toAddMonoidHom.comp (restrictWords n d p))))

lemma incidence_of_entries (e : ∀ d, K P R s n d d ≃+ (WordsAt n d → ZMod p))
    (h : ∀ d (v : WordsAt n d) (w : WordsAt n (d+1)),
      entry P R s n e d w (spike p v.val) = shuffleCoboundary (spike p v.val) w.val) :
    Incidence P R s n e := by
  classical
  intro d f w
  let : Finite (WordsAt n d) := finite_words n d
  let := Fintype.ofFinite (WordsAt n d)
  let g := ∑ v : WordsAt n d, (f v.val).val • spike p v.val
  have hg (u : WordsAt n d) : g u.val = f u.val := by
    unfold g
    rw [Finset.sum_apply,Finset.sum_eq_single u]
    · simp [spike,nsmul_eq_mul]
    · intro v _ hv
      have hn : u.val ≠ v.val := fun eq => hv (Subtype.ext eq.symm)
      simp [spike,hn]
    · simp
  have hf : entry P R s n e d w f = entry P R s n e d w g := by
    have eq : (fun v : WordsAt n d => f v.val) = (fun v => g v.val) :=
      funext fun v => (hg v).symm
    exact congrArg (fun y => e (d+1) (differential P R s n d ((e d).symm y)) w) eq
  change entry P R s n e d w f = _
  rw [hf,shuffle_formula,← faces_congr w.val w.property.1 g f (by
    intro v hv hs hl
    exact hg ⟨v,hv,hs.trans w.property.2.1,Nat.succ.inj (hl.trans w.property.2.2)⟩)]
  change _ = deltaAt w.val g
  unfold g
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [_root_.map_nsmul,_root_.map_nsmul,h,shuffle_formula]
  rfl

end Entries

end Sequence
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells
open TriangleSpec JamesPowerOperationsSpec
set_option maxHeartbeats 600000

/-- Transport a coproduct along an isomorphism at each summand and at the vertex. -/
def transportColimit {C : Type*} [Category* C] {J : Type} {X Y : J → C} {A B : C}
    (i : ∀ j, X j ⟶ A) (h : IsColimit (Cofan.mk _ i))
    (e : ∀ j, Y j ≅ X j) (a : A ≅ B) :
    IsColimit (Cofan.mk B fun j => (e j).hom ≫ i j ≫ a.hom) := by
  let u : Discrete.functor Y ≅ Discrete.functor X := Discrete.natIso fun j => e j.as
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv u _).symm h)
    (Cocone.ext a (fun ⟨j⟩ => ?_))
  exact Category.assoc (e j).hom (i j) a.hom

def sphereShift (m : ℕ) :
    Connectivity.D.{0} m ≅ (U m).functor.obj (L.obj Triangles.sphereSeq.{0}) :=
  (shiftSphere 0 m ≪≫ eqToIso (by rw [zero_add])).symm

def shiftedDots (J : Type) [Finite J] (m : ℕ) :=
  isColimitCofanMkObjOfIsColimit (U m).functor (fun _ : J => L.obj Triangles.sphereSeq.{0})
    (dotMap J) (dotsColimit J)

theorem planeCoproduct : JamesColumnStagesSpec.result := by
  intro J _ m
  refine ⟨planesCG J m, fun j => (sphereShift m).hom ≫
    (U m).functor.map (dotMap J j) ≫ (shifted J m).inv, ⟨?_⟩⟩
  exact transportColimit (fun j => (U m).functor.map (dotMap J j))
    (shiftedDots J m) (fun _ => sphereShift m) (shifted J m).symm

namespace Sequence
open JointGeometry.StableModels.SuspensionGeometry.Specs
open Bar

abbrev V (n d : ℕ) := L.obj (B n d)
abbrev cellSphere (n d : ℕ) := Connectivity.D.{0} ((2:ℤ)*n-d)

def cellVertex (n d : ℕ) :
    (U (2*n-d)).functor.obj (planeW (WordsAt n d) 0) ≅ V n d :=
  (relativeShift n d).symm ≪≫ (cofiberIso n d).symm

/-- Only an inhabited summand needs the conversion from signed to natural dimension. -/
def cellSource (n d : ℕ) (v : WordsAt n d) :
    cellSphere n d ≅ (U (2*n-d)).functor.obj (L.obj Triangles.sphereSeq.{0}) := by
  have h := word_bound v
  have eq : (2:ℤ)*n-d = ↑(2*n-d : ℕ) := by omega
  exact eqToIso (congrArg Connectivity.D eq) ≪≫ sphereShift (2*n-d)

def cellInclusion (n d : ℕ) (v : WordsAt n d) : cellSphere n d ⟶ V n d :=
  letI : Finite (WordsAt n d) := finite_words n d
  (cellSource n d v).hom ≫ (U (2*n-d)).functor.map (dotMap (WordsAt n d) v) ≫
    (cellVertex n d).hom

def cellColimit (n d : ℕ) : IsColimit (Cofan.mk _ (cellInclusion n d)) := by
  letI : Finite (WordsAt n d) := finite_words n d
  exact transportColimit (fun v => (U (2*n-d)).functor.map (dotMap (WordsAt n d) v))
    (shiftedDots (WordsAt n d) (2*n-d)) (cellSource n d) (cellVertex n d)

def attaching (n d : ℕ) : V n d ⟶ T.functor.obj (V n (d+1)) :=
  L.map (convenientBoundary (arrow n d)) ≫
    (Exactness.shiftIso.app (A n (d+1))).hom ≫
    T.functor.map (L.map (convenientCofiberInclusion (arrow n (d+1))))

def aux (f : Word → ℤ) : Word → ℤ
  | [] | [_] => 0
  | a::b::t => (Nat.choose (a+b) a : ℤ) * f ((a+b)::t) - aux (fun z => f (a::z)) (b::t)

def mult (v w : Word) : ℤ := aux (fun u => if u = v then 1 else 0) w

def StableIncidence (n : ℕ) : Prop :=
  letI := Triangles.additive.{0}.choose
  letI (d : ℕ) : Finite (WordsAt n d) := finite_words n d
  letI (d : ℕ) : Fintype (WordsAt n d) := Fintype.ofFinite _
  ∃ I : ∀ d, WordsAt n d → (cellSphere n d ⟶ V n d),
    (∀ d, Nonempty (IsColimit (Cofan.mk _ (I d)))) ∧
    ∃ t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)),
      ∀ d, d < n → ∀ v : WordsAt n d,
        I d v ≫ attaching n d =
          ∑ w : WordsAt n (d+1), mult v.val w.val •
            ((t d).hom ≫ T.functor.map (I (d+1) w))

end Sequence
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells

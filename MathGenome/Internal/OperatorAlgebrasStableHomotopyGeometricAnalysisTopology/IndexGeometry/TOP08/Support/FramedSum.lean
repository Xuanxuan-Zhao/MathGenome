import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.LinearCombination
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedMotion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuadraticAlgebra
import Mathlib.Tactic.Abel

noncomputable section
namespace IndexGeometry.TOP08.FramedSum
open Quadratic FramedSumSpec
variable {G : Type} [Group G] {n : ℕ}

theorem column_append (v w : List (Letter G n)) (i : Fin n) :
    column (v ++ w) i = column v i + column w i := by simp [column]

theorem scalarWord (i : Fin n) (a : Lambda G) :
    ∃ w : List (Letter G n), (∀ x ∈ w, x.1 = i) ∧ column w i = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨[], by simp, by simp [column]⟩
  | add a b ha hb =>
    obtain ⟨v,hv,rfl⟩ := ha
    obtain ⟨w,hw,rfl⟩ := hb
    exact ⟨v ++ w, by simpa only [List.forall_mem_append] using And.intro hv hw,
      column_append v w i⟩
  | single g z =>
    induction z using Int.induction_on with
    | zero => exact ⟨[], by simp, by simp [column]⟩
    | succ k ih =>
      obtain ⟨w,hw,e⟩ := ih
      refine ⟨w ++ [(i,g,false)], by rw [List.forall_mem_append]; exact ⟨hw,by intro y hy; obtain rfl := List.mem_singleton.mp hy; rfl⟩, ?_⟩
      rw [column_append,e,MonoidAlgebra.single_add]
      simp [column,coeff]
    | pred k ih =>
      obtain ⟨w,hw,e⟩ := ih
      refine ⟨w ++ [(i,g,true)], by rw [List.forall_mem_append]; exact ⟨hw,by intro y hy; obtain rfl := List.mem_singleton.mp hy; rfl⟩, ?_⟩
      rw [column_append,e,sub_eq_add_neg,MonoidAlgebra.single_add]
      simp [column,coeff]

theorem column_surjective (a : Fin n → Lambda G) :
    ∃ w : List (Letter G n), column w = a := by
  classical
  have aux (s : Finset (Fin n)) :
      ∃ w : List (Letter G n), ∀ i, column w i = if i ∈ s then a i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [column]⟩
    | @insert i s hi ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨v,hv,e⟩ := scalarWord i (a i)
      refine ⟨v ++ w, fun j => ?_⟩
      rw [column_append,hw]
      by_cases h : j = i
      · subst j; simp [hi,e]
      have z : column v j = 0 := by
        unfold column
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        simp [hv x hx,Ne.symm h]
      simp [z,h]
  obtain ⟨w,hw⟩ := aux Finset.univ
  exact ⟨w,funext fun i => by simpa using hw i⟩

variable (L : Fin n → Fin n → Lambda G) (d : Fin n → Lambda G)

theorem doubles_append (v w : List (Letter G n)) :
    doubles L d (v ++ w) = doubles L d v + doubles L d w + crossTerms L v w := by
  induction v with
  | nil => simp [doubles,crossTerms]
  | cons x v ih =>
    rw [List.cons_append,doubles,doubles,ih]
    simp only [crossTerms,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil]
    abel

theorem single_cross (x : Letter G n) (w : List (Letter G n)) (i : Fin n)
    (hw : ∀ y ∈ w, y.1 = i) :
    crossTerms L [x] w = bar (coeff x) * L x.1 i * column w i := by
  induction w with
  | nil => simp [crossTerms,column]
  | cons y w ih =>
    obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp hw
    specialize ih ht
    simp only [crossTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ih ⊢
    rw [ih,show column (y :: w) i = coeff y + column w i by simp [column,hy],hy,mul_add]

theorem polarization (k : ℕ) (a b r : Lambda G) :
    project k (bar a * r * a + bar b * r * b +
      bar a * (r + epsilon G k * bar r) * b) =
    project k (bar (a+b) * r * (a+b)) := by
  have e := proj_eps (k := k) (bar b * r * a)
  rw [bar_mul,bar_mul,bar_bar,← mul_assoc (epsilon G k) (bar a),← eps_comm] at e
  simp only [map_add,add_mul,mul_add,mul_assoc] at e ⊢
  rw [e]
  abel

theorem scalar_doubles (k : ℕ) (diag : ∀ i, L i i = d i + epsilon G k * bar (d i))
    (i : Fin n) (w : List (Letter G n)) (hw : ∀ x ∈ w, x.1 = i) :
    project k (doubles L d w) = project k (bar (column w i) * d i * column w i) := by
  induction w with
  | nil => simp [column,doubles]
  | cons x w ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hw
    rw [doubles,single_cross L x w i ht,hx,diag,
      show column (x :: w) i = coeff x + column w i by simp [column,hx]]
    rw [map_add,map_add,ih ht,← map_add,← map_add]
    exact polarization _ _ _ _

/-- Group the signed letters by their original sheets. The first
column acts by its conjugate transpose, as required for right modules. -/
theorem crossTerms_columns (v w : List (Letter G n)) :
    crossTerms L v w = ∑ i, ∑ j, bar (column v i) * L i j * column w j := by
  have row (x : Letter G n) :
      (w.map fun y => bar (coeff x) * L x.1 y.1 * coeff y).sum =
      ∑ j, bar (coeff x) * L x.1 j * column w j := by
    induction w with
    | nil => simp [column]
    | cons y w ih =>
      rw [show y :: w = [y] ++ w from rfl]
      simp only [List.map_append,List.sum_append,column_append,mul_add,Finset.sum_add_distrib,ih]
      simp [column,mul_ite]
  induction v with
  | nil => simp [crossTerms,column]
  | cons x v ih =>
    have step : crossTerms L (x :: v) w =
        (w.map fun y => bar (coeff x) * L x.1 y.1 * coeff y).sum + crossTerms L v w := by
      simp only [crossTerms,List.map_cons,List.sum_cons]
    rw [step,row,ih]
    have col (i) : column (x :: v) i = column [x] i + column v i := column_append [x] v i
    simp only [col,map_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.1 (s := Finset.univ) (f := fun i =>
      ∑ j, bar (column [x] i) * L i j * column w j)]
    · simp [column]
    · intro i _ hi
      simp [column,Ne.symm hi]
    · simp

/-- With the two original orientations and whiskers the unique mixed
term in the ordered double count is the given mutual pairing. -/
theorem two_doubles (i j : Fin n) :
    doubles L d [(i,1,false),(j,1,false)] = d i + d j + L i j := by
  have one (r : Fin n) : coeff ((r,1,false) : Letter G n) = 1 := rfl
  simp [doubles,crossTerms,one]

theorem expansion : FramedSumSpec.expansion := by
  intro G _ n k
  exact ⟨column_surjective,fun L d diag => ⟨doubles_append L d,scalar_doubles L d k diag⟩⟩

open IndexGeometry.TOP08.Geometry IntersectionSpec JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open SheetCharts (innerChart)
open FramedCollar (rim_injective)
open FramedMotion (columns columns_apply frame_det post_det)
open FramedBands (NoTriple Slot)
open FramedNull (change_det)
open FramedBinary (smooth_of_radial)
open private mat_unit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedBands
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {S : FramedSumSpec.Sphere P} {R : NormalMapSpec.Representative m A}
  {b : R.M} {h : P.dim + P.dim = R.M.dim}

theorem hasDoubleCount (a : Sheet S R b h) :
    ∃ d, DoubleCount a d := by
  obtain ⟨s,hs,ord,g,hg⟩ := Intersections.doublePointOrders h a.lift S.closed
    a.immersed a.transverse
  refine ⟨_,s,g,?_,?_,rfl⟩
  · rintro ⟨x,y⟩
    constructor
    · rintro (hxy|hyx)
      · exact hs _ hxy
      · exact ⟨(hs _ hyx).1.symm,(hs _ hyx).2.symm⟩
    · rintro ⟨ne,eq⟩
      by_cases hxy : (x,y) ∈ s
      · exact Or.inl hxy
      · exact Or.inr ((ord y x (Ne.symm ne) (Eq.symm eq)).mpr hxy)
  · rintro ⟨x,y⟩ hi
    exact ⟨(ord x y (hs _ hi).1 (hs _ hi).2).mp hi,hg _ hi⟩

variable {c : Cn P P.dim} {D : Pi1 R.M b → C(Total b, Total b)}
  {B : Cn (Total b) P.dim → Cn (Total b) P.dim → Lambda (Pi1 R.M b)}

theorem diagonal [ConnectedSpace R.M] (hc : cycle c)
    (wc : ∀ x, Weight c x (innerChart x) (chartSign S.u x))
    (laws : Laws D B) (count : Counts h R.o B)
    (a : Sheet S R b h) {v} (hv : DoubleCount a v) :
    B (imageChain a.lift c) (imageChain a.lift c) =
      v + epsilon _ P.dim * bar v := by
  obtain ⟨s,g,hs,hg,rfl⟩ := hv
  refine Intersections.selfIntersection h R.o S.u a.lift a.N ⟨0,by have := S.pos; omega⟩
    S.closed a.inside a.immersed a.framed a.transverse a.simple hc wc laws count s
    (fun i hi => (hs i).mp (.inl hi)) ?_ g (fun i hi => (hg i hi).2)
  intro x y ne eq
  exact ⟨fun hi => (hg _ hi).1,fun hn => ((hs (x,y)).mpr ⟨ne,eq⟩).resolve_right hn⟩

theorem crossing (hc : cycle c)
    (wc : ∀ x, Weight c x (innerChart x) (chartSign S.u x))
    (count : Counts h R.o B) (a e : Sheet S R b h) {v} (hv : Cross a e v) :
    B (imageChain a.lift c) (imageChain e.lift c) = v := by
  let : CompactSpace P := S.closed.1
  obtain ⟨s,g,hs,hg,rfl⟩ := hv
  obtain ⟨t,ht,he⟩ := count P P a.lift e.lift c c hc hc a.inside e.inside g
    (fun i => orientedSign h R.o S.u a.lift e.lift i.1 i.2)
    (fun i hi => ⟨(hg i ((hs i).mpr hi)).1,Intersections.orientedHit S.closed h R.o S.u
      wc a.immersed.1 e.immersed.1 _ _ (hg i ((hs i).mpr hi)).2⟩)
  rw [show t = s from Finset.ext fun i => (ht i).trans (hs i).symm] at he
  exact he

theorem related_pairing (hc : cycle c) (laws : Laws D B)
    (a e f : Core S R b) (hef : Related e f) :
    B (imageChain a.lift c) (imageChain e.lift c) =
    B (imageChain a.lift c) (imageChain f.lift c) := by
  obtain ⟨H,_⟩ := hef
  exact (laws _ _ (Intersections.cycle_image a.lift hc)
    (Intersections.cycle_image e.lift hc)).1 _ _
    (Intersections.cycle_image a.lift hc) (Intersections.cycle_image f.lift hc)
    ⟨0,by rw [map_zero,sub_self]⟩ (Intersections.image_homologous H hc)

def whisker (a : Sheet S R b h) (g : Pi1 R.M b) : Sheet S R b h where
  lift := (Intersections.deck g⁻¹).comp a.lift
  fill := a.fill
  edge := a.edge
  inside := by
    rintro _ ⟨x,rfl⟩
    have ha := a.inside (show a.lift x ∈ Set.range a.lift from ⟨x,rfl⟩)
    exact ha
  immersed := a.immersed
  N := a.N
  framed := a.framed
  oriented := a.oriented
  extension := a.extension
  transverse := a.transverse
  simple := a.simple

theorem whisker_copy (a : Sheet S R b h) (g : Pi1 R.M b) :
    Copy a.toCore (whisker a g).toCore g false := by
  refine ⟨(whisker a g).toCore,ContinuousMap.id _,ContinuousMap.id _,
    ⟨.refl _,.refl _,fun t x => a.edge x⟩,?_,fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
  intro y i
  simp

open JointTopology.Homotopy in
theorem whisker_count (a : Sheet S R b h) (g : Pi1 R.M b)
    {v} (hv : DoubleCount a v) :
    let u : Lambda (Pi1 R.M b) := MonoidAlgebra.single g 1
    DoubleCount (whisker a g) (bar u * v * u) := by
  obtain ⟨s,r,hs,hr,rfl⟩ := hv
  refine ⟨s,fun p => g⁻¹ * r p * g,hs,?_,?_⟩
  · intro p hp
    refine ⟨(hr p hp).1,?_⟩
    change prepend (g⁻¹ * r p * g) (prepend g⁻¹ (a.lift p.2)) = prepend g⁻¹ (a.lift p.1)
    obtain ⟨_,mul,_⟩ := HCover.action (b := b)
    rw [← mul,mul_assoc (g⁻¹ * r p),mul_inv_cancel,mul_one,mul,(hr p hp).2]
  · dsimp only
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [bar_single,MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,
      one_mul,mul_one]
    rfl

/-- Choose the matrix before moving the sheets. This comparison uses
homology invariance only for the bilinear pairing. -/
theorem pairing_matrix [ConnectedSpace R.M] (a : Fin n → Sheet S R b h)
    (v : Fin n → Lambda (Pi1 R.M b)) (hv : ∀ i, DoubleCount (a i) (v i)) :
    ∃ L : Fin n → Fin n → Lambda (Pi1 R.M b),
      (∀ i, L i i = v i + epsilon _ P.dim * bar (v i)) ∧
      (∀ i j r, Cross (a i) (a j) r → L i j = r) ∧
      ∀ i j (e : Sheet S R b h), Related e.toCore (a j).toCore →
        ∀ r, Cross (a i) e r → L i j = r := by
  obtain ⟨c,hc,wc⟩ := Intersections.fundamentalCycle S.closed S.u
  obtain ⟨D,B,_,laws,count,_⟩ := Intersections.comparison R.M b R.o _ _ h
  refine ⟨fun i j => B (imageChain (a i).lift c) (imageChain (a j).lift c),
    fun i => diagonal hc wc laws count (a i) (hv i),
    fun i j _ hr => crossing hc wc count (a i) (a j) hr, ?_⟩
  intro i j e he r hr
  exact (related_pairing hc laws (a i).toCore e.toCore (a j).toCore he).symm.trans
    (crossing hc wc count (a i) e hr)

theorem parallel_whisker (a : Sheet S R b h) (g : Pi1 R.M b) :
    Parallel a (whisker a g) g false := by
  refine ⟨whisker_copy a g,ContinuousMap.id _,
    ⟨fun p => (whisker a g).lift p.2,(whisker a g).lift.continuous.comp continuous_snd⟩,
    fun i p => a.N i p.2,?_,fun _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,?_,
    fun _ => ⟨a.immersed,a.framed⟩⟩
  · intro x i; simp
  · intro i
    exact (a.framed.1 i).continuous.comp continuous_snd

open JointTopology.Homotopy in
theorem whisker_cross (a e : Sheet S R b h) (g t : Pi1 R.M b)
    {v} (hv : Cross a e v) :
    Cross (whisker a g) (whisker e t)
      (bar (MonoidAlgebra.single g 1) * v * MonoidAlgebra.single t 1) := by
  obtain ⟨s,r,hs,hr,rfl⟩ := hv
  refine ⟨s,fun p => g⁻¹ * r p * t,hs,?_,?_⟩
  · intro p hp
    refine ⟨?_,(hr p hp).2⟩
    change prepend (g⁻¹ * r p * t) (prepend t⁻¹ (e.lift p.2)) = prepend g⁻¹ (a.lift p.1)
    obtain ⟨_,mul,_⟩ := HCover.action (b := b)
    rw [← mul,mul_assoc (g⁻¹ * r p),mul_inv_cancel,mul_one,mul,(hr p hp).1]
  · rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [bar_single,MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,
      one_mul,mul_one]
    rfl

open JointTopology.Homotopy in
theorem cross_of_transverse [ConnectedSpace R.M] (a e : Sheet S R b h)
    (ht : ∀ x y, baseMap a.lift x = baseMap e.lift y →
      (block h (derivative a.lift x) (derivative e.lift y)).det ≠ 0) :
    ∃ v, Cross a e v := by
  let : CompactSpace P := S.closed.1
  obtain ⟨c,_,wc⟩ := Intersections.fundamentalCycle S.closed S.u
  have hs := Intersections.finiteHits (f := a.lift) (g := e.lift)
    (z := fun i => orientedSign h R.o S.u a.lift e.lift i.1 i.2)
    (fun i hi => Intersections.orientedHit S.closed h R.o S.u wc
      a.immersed.1 e.immersed.1 _ _ (ht _ _ hi))
  let g := fun p : P × P => if he : down (e.lift p.2) = down (a.lift p.1)
    then (HCover.simplyTransitive _ _ he).exists.choose else 1
  refine ⟨_,hs.toFinset,g,fun p => Set.Finite.mem_toFinset hs,?_,rfl⟩
  intro p hp
  have he : down (a.lift p.1) = down (e.lift p.2) := (Set.Finite.mem_toFinset hs).mp hp
  refine ⟨?_,ht _ _ he⟩
  dsimp only [g]
  rw [dite_eq_left he.symm]
  exact (HCover.simplyTransitive _ _ he.symm).exists.choose_spec

section Reflection
open scoped Manifold ContDiff Topology

def reflectCoord {k : ℕ} (v : E (k+1)) : E (k+1) :=
  fun i => if i = 0 then -v i else v i

theorem reflect_norm {k : ℕ} (v : E (k+1)) : ‖reflectCoord v‖ = ‖v‖ := by
  have le (z : E (k+1)) : ‖reflectCoord z‖ ≤ ‖z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [reflectCoord,apply_ite norm] using norm_le_pi_norm z i
  refine le_antisymm (le v) ?_
  have id : reflectCoord (reflectCoord v) = v := by
    ext i
    by_cases hi : i = 0 <;> simp [reflectCoord,hi]
  have h := le (reflectCoord v)
  rw [id] at h
  exact h

def reflectDisk (k : ℕ) : C(Disk k,Disk k) where
  toFun y := ⟨reflectCoord y.val,by
    rw [Metric.mem_closedBall,dist_zero_right,reflect_norm]
    simpa only [Metric.mem_closedBall,dist_zero_right] using y.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hc : Continuous (fun y : Disk k => y.val i) := (continuous_apply i).comp continuous_subtype_val
    by_cases hi : i = 0
    · simp only [reflectCoord,ite_eq_left hi]; exact hc.neg
    · simp only [reflectCoord,ite_eq_right hi]; exact hc

def flipFirst (j : ℕ) : E j ≃ₗ[ℝ] E j where
  toFun v i := if i.val = 0 then -v i else v i
  invFun v i := if i.val = 0 then -v i else v i
  left_inv v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]
  right_inv v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]
  map_add' v w := by ext i; by_cases hi : i.val = 0 <;> simp [hi,add_comm]
  map_smul' a v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]

theorem flip_apply {k : ℕ} (v : E (k+1)) : flipFirst _ v = reflectCoord v := by
  funext i
  change (if i.val = 0 then -v i else v i) = if i = 0 then -v i else v i
  by_cases hi : i = 0
  · subst i; simp
  · have hz : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [hi,hz]

theorem reflection_map (S : FramedSumSpec.Sphere P) :
    ∃ r : C(P,P), (∀ x, S.radial (r x) = flipFirst _ (S.radial x)) ∧
      (∀ x, S.rim (r x) = reflectDisk _ (S.rim x)) ∧ Function.Involutive r := by
  have ex (x : P) : ∃ y, S.radial y = flipFirst _ (S.radial x) := by
    have hx := Set.mem_range_self (f := S.radial) x
    rw [S.onto] at hx
    change flipFirst _ (S.radial x) ∈ Set.range S.radial
    rw [S.onto]
    change ∑ i, (flipFirst _ (S.radial x) i)^2 = 1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (show ∑ i, (S.radial x i)^2 = 1 from hx)
    rw [flip_apply]
    unfold reflectCoord
    split <;> simp
  choose r hr using ex
  have cr : Continuous r := by
    apply S.emb.continuous_iff.mpr
    rw [show S.radial ∘ r = flipFirst _ ∘ S.radial from funext hr]
    exact (flipFirst _).toLinearMap.continuous_of_finiteDimensional.comp S.emb.continuous
  refine ⟨⟨r,cr⟩,hr,?_,?_⟩
  · intro x
    apply Subtype.ext
    change (S.rim (r x)).val = reflectCoord (S.rim x).val
    rw [S.coord,S.coord,hr,← flip_apply,map_smul,flip_apply,reflect_norm]
  · intro x
    apply S.emb.injective
    change S.radial (r (r x)) = _
    rw [hr,hr]
    exact (flipFirst _).symm_apply_apply _

def reflectedCore (a : Core S R b) (r : C(P,P))
    (hr : ∀ x, S.rim (r x) = reflectDisk _ (S.rim x)) : Core S R b where
  lift := a.lift.comp r
  fill := a.fill.comp (reflectDisk _)
  edge x := (congrArg a.fill (hr x).symm).trans (a.edge _)

def reflectedFrame (a : Sheet S R b h) (r : C(P,P)) (i : Fin P.dim) (x : P) :=
  if i.val = 0 then -a.N i (r x) else a.N i (r x)

theorem reflected_extension (a : Sheet S R b h) (r : C(P,P))
    (hr : ∀ x, S.rim (r x) = reflectDisk _ (S.rim x))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x))
    (dr : ∀ (x : P) (w : GEO12.Tangent P x), ∃ v : GEO12.Tangent P (r x),
      NormalSpec.derivative P S.radial (r x) v =
        flipFirst _ (NormalSpec.derivative P S.radial x w) ∧
      derivative a.lift (r x) v = derivative (a.lift.comp r) x w) :
    Extends (reflectedCore a.toCore r hr) (reflectedFrame a r) := by
  obtain ⟨j,T,ct,et⟩ := a.extension
  refine ⟨j,fun y => ((flipFirst _).prodCongr
    ((flipFirst _).prodCongr (LinearEquiv.refl ℝ _))).trans
      (T (reflectDisk _ y)),?_,?_⟩
  · intro Y _ p v hv l d z
    exact ct Y ((reflectDisk _).comp p) v hv
      ⟨_,(flipFirst _).toLinearMap.continuous_of_finiteDimensional.comp l.continuous⟩
      ⟨_,(flipFirst _).toLinearMap.continuous_of_finiteDimensional.comp d.continuous⟩ z
  · intro x w t d v z u hu
    obtain ⟨q,hq,dq⟩ := dr x w
    have sum : ∑ i, flipFirst _ d i • a.N i (r x) =
        ∑ i, d i • reflectedFrame a r i x := by
      apply Finset.sum_congr rfl
      intro i _
      change (if i.val = 0 then -d i else d i) • _ = _
      unfold reflectedFrame
      split <;> simp
    change T (reflectDisk _ (S.rim x))
      (flipFirst _ (NormalSpec.derivative P S.radial x w + t • S.radial x),flipFirst _ d,u,z) =
      (NormalSpec.derivative R.M R.b.emb (baseMap a.lift (r x))
        (derivative (a.lift.comp r) x w + ∑ i, d i • reflectedFrame a r i x) + v.val,t,z)
    rw [map_add,map_smul,← hq,← he,← dq,← sum]
    have old := et (r x) q t (flipFirst _ d) v z
    let agrees := fun y : Disk P.dim =>
      ∀ u : (NormalSpec.stabilized A R.b.extra).Fiber (a.fill y),
        HEq u (R.b.iso (baseMap a.lift (r x)) v) →
        T y (NormalSpec.derivative P S.radial (r x) q + t • S.radial (r x),flipFirst _ d,u,z) =
          (NormalSpec.derivative R.M R.b.emb (baseMap a.lift (r x))
            (derivative a.lift (r x) q + ∑ i, flipFirst _ d i • a.N i (r x)) + v.val,t,z)
    have now : agrees (reflectDisk _ (S.rim x)) := Eq.mp (congrArg agrees (hr x)) old
    exact now u hu

theorem radial_reflection_smooth (S : FramedSumSpec.Sphere P) (r : C(P,P))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x)) :
    GEO12.Smooth P P r := by
  let B := (flipFirst (P.dim+1)).toLinearMap.toContinuousLinearMap
  apply smooth_of_radial S
  rw [show S.radial ∘ r = B ∘ S.radial from funext he]
  exact B.contDiff.contMDiff.comp S.smooth

theorem flip_extension (a : Sheet S R b h) (r : C(P,P))
    (hr : ∀ x, S.rim (r x) = reflectDisk _ (S.rim x))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x)) :
    Extends (reflectedCore a.toCore r hr) (reflectedFrame a r) := by
  apply reflected_extension a r hr he
  intro x w
  have dr := ((radial_reflection_smooth S r he) x).mdifferentiableAt (by simp)
  refine ⟨mfderiv P.model P.model r x w,?_,?_⟩
  · let B := (flipFirst (P.dim+1)).toLinearMap.toContinuousLinearMap
    have e := mfderiv_comp x ((S.smooth (r x)).mdifferentiableAt (by simp)) dr
    have e' := mfderiv_comp x (g:=B) (f:=S.radial)
      (mdifferentiableAt_iff_differentiableAt.mpr B.differentiableAt)
      ((S.smooth x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at e'
    rw [show S.radial ∘ r = B ∘ S.radial from funext he,e'] at e
    exact DFunLike.congr_fun e.symm w
  · have e := mfderiv_comp x ((a.immersed.1 (r x)).mdifferentiableAt (by simp)) dr
    exact DFunLike.congr_fun e.symm w

theorem reflection_derivative (r : C(P,P)) (sm : GEO12.Smooth P P r)
    (inv : Function.Involutive r) (x : P) :
    Function.Bijective (mfderiv P.model P.model r x) := by
  have d := mfderiv_comp x ((sm (r x)).mdifferentiableAt (by simp))
    ((sm x).mdifferentiableAt (by simp))
  have e : r ∘ r = id := funext inv
  have inj : Function.Injective (mfderiv P.model P.model r x) := by
    intro u v huv
    have eq := congrArg (mfderiv P.model P.model r (r x)) huv
    change ((mfderiv P.model P.model r (r x)).comp (mfderiv P.model P.model r x)) u =
      ((mfderiv P.model P.model r (r x)).comp (mfderiv P.model P.model r x)) v at eq
    have de : (mfderiv P.model P.model r (r x)).comp (mfderiv P.model P.model r x) =
        (ContinuousLinearMap.id ℝ (E P.dim)) := by
      have h : (mfderiv P.model P.model (r ∘ r) x : E P.dim →L[ℝ] E P.dim) =
          ContinuousLinearMap.id ℝ (E P.dim) := by
        rw [e,mfderiv_id]
        rfl
      exact d.symm.trans h
    rw [de] at eq
    exact eq
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv P.model P.model r x).toLinearMap) rfl).mp inj⟩

theorem reflected_derivative (a : Sheet S R b h) (r : C(P,P)) (sm : GEO12.Smooth P P r)
    (x : P) : derivative (a.lift.comp r) x =
      (derivative a.lift (r x)).comp (mfderiv P.model P.model r x) :=
  mfderiv_comp x ((a.immersed.1 (r x)).mdifferentiableAt (by simp))
    ((sm x).mdifferentiableAt (by simp))

theorem reflected_immersion (a : Sheet S R b h) (r : C(P,P)) (sm : GEO12.Smooth P P r)
    (inv : Function.Involutive r) : GEO12.Immersion P R.M (baseMap (a.lift.comp r)) := by
  refine ⟨a.immersed.1.comp sm,fun x => ?_⟩
  change Function.Injective (derivative (a.lift.comp r) x)
  rw [reflected_derivative a r sm]
  exact (a.immersed.2 (r x)).comp (reflection_derivative r sm inv x).1

theorem reflected_framing (a : Sheet S R b h) (r : C(P,P)) (sm : GEO12.Smooth P P r)
    (inv : Function.Involutive r) :
    Framing (a.lift.comp r) (reflectedFrame a r) := by
  constructor
  · intro i
    by_cases hi : i.val = 0
    · have pos := (a.framed.1 i).comp sm
      simp only [reflectedFrame,ite_eq_left hi]
      intro x
      have hp := Bundle.contMDiffAt_totalSpace.mp (pos x)
      apply Bundle.contMDiffAt_totalSpace.mpr
      refine ⟨hp.1,hp.2.neg.congr_of_eventuallyEq ?_⟩
      let e := IntersectionFundamental.triv (M := R.M)
        (baseMap a.lift (r x))
      have hmem : ∀ᶠ y in 𝓝 x, baseMap a.lift (r y) ∈ e.baseSet :=
        (a.immersed.1.comp sm).continuous.continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      filter_upwards [hmem] with y hy
      exact (e.linear ℝ hy).map_neg (a.N i (r y))
    · simp only [reflectedFrame,ite_eq_right hi]
      exact (a.framed.1 i).comp sm
  · intro x
    let B := fun z : E P.dim × E P.dim =>
      (show E P.dim from mfderiv P.model P.model r x z.1,flipFirst P.dim z.2)
    have hb : Function.Bijective B :=
      Function.Bijective.prodMap (reflection_derivative r sm inv x) (flipFirst _).bijective
    have he := (a.framed.2 (r x)).comp hb
    convert he using 1
    funext z
    rw [reflected_derivative a r sm]
    apply congrArg ((derivative a.lift (r x)) (mfderiv P.model P.model r x z.1) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    change z.2 i • reflectedFrame a r i x =
      (if i.val = 0 then -z.2 i else z.2 i) • a.N i (r x)
    unfold reflectedFrame
    split <;> simp

/-- Before any displacement or band surgery, a negative summand has the
reflected lifted core, actual frame, and extended stable comparison. -/
theorem negative_copy (a : Sheet S R b h) (g : Pi1 R.M b) :
    ∃ (e : Core S R b) (r : C(P,P)),
      Copy a.toCore e g true ∧ Function.Involutive r ∧ GEO12.Smooth P P r ∧
      (∀ x, S.radial (r x) = flipFirst _ (S.radial x)) ∧
      (∀ x, e.lift x = prepend g⁻¹ (a.lift (r x))) ∧
      Set.range e.lift ⊆ interiorLift b ∧
      GEO12.Immersion P R.M (baseMap e.lift) ∧
      Framing e.lift (reflectedFrame a r) ∧ Extends e (reflectedFrame a r) ∧
      (∀ x y z, baseMap e.lift x = baseMap e.lift y → baseMap e.lift x = baseMap e.lift z →
        x = y ∨ x = z ∨ y = z) := by
  obtain ⟨r,he,hr,inv⟩ := reflection_map S
  have sm := radial_reflection_smooth S r he
  let e := reflectedCore (whisker a g).toCore r hr
  refine ⟨e,r,?_,inv,sm,he,fun x => rfl,?_,reflected_immersion (whisker a g) r sm inv,
    reflected_framing (whisker a g) r sm inv,flip_extension (whisker a g) r hr he,?_⟩
  · refine ⟨e,reflectDisk P.dim,r,⟨.refl _,.refl _,fun _ x => e.edge x⟩,
      ?_,fun _ => rfl,fun x => ⟨hr x,rfl⟩⟩
    intro y i
    change reflectCoord y.val i = _
    simp [reflectCoord]
  · rintro _ ⟨x,rfl⟩
    exact (whisker a g).inside ⟨r x,rfl⟩
  · intro x y z xy xz
    rcases a.simple (r x) (r y) (r z) xy xz with h1|h2|h3
    · exact Or.inl (inv.injective h1)
    · exact Or.inr (Or.inl (inv.injective h2))
    · exact Or.inr (Or.inr (inv.injective h3))

open IntersectionFundamental (mat sign_mul)

theorem flip_det {k : ℕ} (hk : 0 < k) :
    (mat (flipFirst k).toLinearMap.toContinuousLinearMap).det = -1 := by
  let d := fun i : Fin k => if i.val = 0 then (-1:ℝ) else 1
  have eq : mat (flipFirst k).toLinearMap.toContinuousLinearMap = Matrix.diagonal d := by
    ext i j
    rw [mat,LinearMap.toMatrix'_apply]
    change (if i.val = 0 then -((Pi.single j 1 : E k) i) else (Pi.single j 1 : E k) i) = _
    by_cases h : i = j
    · subst j; simp [d]
    simp [h]
  rw [eq,Matrix.det_diagonal,Finset.prod_eq_single_of_mem (⟨0,hk⟩ : Fin k)
    (Finset.mem_univ _) (by
      intro i _ hi
      exact ite_eq_right (fun h => hi (Fin.ext h)))]
  simp [d]

theorem reflection_transverse (a : Sheet S R b h) (r : C(P,P)) (sm : GEO12.Smooth P P r)
    (inv : Function.Involutive r) (x y : P) (ne : x ≠ y)
    (hit : baseMap (a.lift.comp r) x = baseMap (a.lift.comp r) y) :
    (block h (derivative (a.lift.comp r) x) (derivative (a.lift.comp r) y)).det ≠ 0 := by
  rw [reflected_derivative a r sm,reflected_derivative a r sm,change_det]
  exact mul_ne_zero (a.transverse _ _ (inv.injective.ne ne) hit)
    (mul_ne_zero (mat_unit _ (reflection_derivative r sm inv x))
      (mat_unit _ (reflection_derivative r sm inv y)))

theorem map_frame_det {k : ℕ} (D : E k ≃ₗ[ℝ] E k) (b : Module.Basis (Fin k) ℝ (E k)) :
    ((Pi.basisFun ℝ (Fin k)).toMatrix (b.map D)).det =
      (mat D.toLinearMap.toContinuousLinearMap).det *
        ((Pi.basisFun ℝ (Fin k)).toMatrix b).det := by
  let e := Pi.basisFun ℝ (Fin k)
  have eq : e.toMatrix (b.map D) = LinearMap.toMatrix b e D.toLinearMap := by
    ext i j
    simp [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  change (e.toMatrix _).det = _ * (e.toMatrix b).det
  rw [eq,← linearMap_toMatrix_mul_basis_toMatrix b e,Matrix.det_mul]
  rfl

theorem positive_frame (S : FramedSumSpec.Sphere P) (x : P) :
    ∃ b : GEO12.Frame P x, S.u.sign x b = 1 := by
  let e := Pi.basisFun ℝ (Fin P.dim)
  rcases eq_or_eq_neg_of_abs_eq (S.u.unit x e) with hp|hn
  · exact ⟨e,hp⟩
  refine ⟨e.map (flipFirst _),?_⟩
  erw [S.u.change x e,hn,map_frame_det,flip_det (by have := S.pos; omega)]
  norm_num [e]

def radialMatrix (S : FramedSumSpec.Sphere P) (x : P) (a : GEO12.Frame P x) :=
  Matrix.of fun i j : Fin (P.dim+1) =>
    (Fin.cons (α := fun _ : Fin (P.dim+1) => E (P.dim+1)) (S.radial x)
      (fun l => NormalSpec.derivative P S.radial x (a l)) j) i

theorem reflected_radial_det (S : FramedSumSpec.Sphere P) (r : C(P,P))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x))
    (x : P) (D : E P.dim ≃ₗ[ℝ] E P.dim)
    (hd : ∀ v, NormalSpec.derivative P S.radial (r x) (D v) =
      flipFirst _ (NormalSpec.derivative P S.radial x v))
    (a : GEO12.Frame P x) :
    (radialMatrix S (r x) (a.map D)).det = -(radialMatrix S x a).det := by
  let d := fun i : Fin (P.dim+1) => if i = 0 then (-1:ℝ) else 1
  have aux (v : E (P.dim+1)) (i : Fin (P.dim+1)) :
      flipFirst _ v i = d i * v i := by
    rw [flip_apply]
    by_cases hi : i = 0 <;> simp [d,reflectCoord,hi]
  have matEq : radialMatrix S (r x) (a.map D) =
      Matrix.of (fun i j => d i * radialMatrix S x a i j) := by
    ext i j
    cases j using Fin.cases with
    | zero => simp only [radialMatrix,Matrix.of_apply,Fin.cons_zero,he,aux]
    | succ j =>
      simp only [radialMatrix,Matrix.of_apply,Fin.cons_succ,Module.Basis.map_apply]
      exact (congrFun (hd (a j)) i).trans (aux _ i)
  rw [matEq,Matrix.det_mul_column,Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)
    (by intro i _ hi; simp [d,hi])]
  simp [d]

theorem chart_frame (S : FramedSumSpec.Sphere P) (x : P) (a : GEO12.Frame P x) :
    sign (S.u.sign x a) =
      sign (((Pi.basisFun ℝ (Fin P.dim)).toMatrix a).det) * chartSign S.u x := by
  let e := Pi.basisFun ℝ (Fin P.dim)
  have nz : S.u.sign x e ≠ 0 := by
    intro he
    have h := S.u.unit x e
    simp [he] at h
  change sign (S.u.sign x a) = sign (e.toMatrix a).det * sign (S.u.sign x e)
  rw [S.u.change x e a,sign_mul _ nz]
  · unfold sign
    split <;> norm_num
  · split <;> norm_num

theorem reflection_sign (S : FramedSumSpec.Sphere P) (r : C(P,P))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x)) (inv : Function.Involutive r)
    (x : P) :
    sign (mat (mfderiv P.model P.model r x)).det * chartSign S.u (r x) =
      -chartSign S.u x := by
  let D := LinearEquiv.ofBijective (mfderiv P.model P.model r x).toLinearMap
    (reflection_derivative r (radial_reflection_smooth S r he) inv x)
  have hd (w) : NormalSpec.derivative P S.radial (r x) (D w) =
      flipFirst _ (NormalSpec.derivative P S.radial x w) := by
    let B := (flipFirst (P.dim+1)).toLinearMap.toContinuousLinearMap
    have dr := ((radial_reflection_smooth S r he) x).mdifferentiableAt (by simp)
    have e := mfderiv_comp x ((S.smooth (r x)).mdifferentiableAt (by simp)) dr
    have e' := mfderiv_comp x (g:=B) (f:=S.radial)
      (mdifferentiableAt_iff_differentiableAt.mpr B.differentiableAt)
      ((S.smooth x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at e'
    rw [show S.radial ∘ r = B ∘ S.radial from funext he,e'] at e
    exact DFunLike.congr_fun e.symm w
  obtain ⟨a,ha⟩ := positive_frame S x
  have hp : NormalSpec.polarity (radialMatrix S x a).det = 1 :=
    (S.positive x a).symm.trans ha
  have hn : S.u.sign (r x) (a.map D) = -1 := by
    refine (S.positive _ _).trans ?_
    change NormalSpec.polarity (radialMatrix S (r x) (a.map D)).det = -1
    rw [reflected_radial_det S r he x D hd]
    unfold NormalSpec.polarity at hp ⊢
    split_ifs at hp ⊢ <;> linarith
  have p := chart_frame S x a
  have n := chart_frame S (r x) (a.map D)
  rw [ha] at p
  rw [hn] at n
  have unit : ((Pi.basisFun ℝ (Fin P.dim)).toMatrix a).det ≠ 0 :=
    ((Pi.basisFun ℝ (Fin P.dim)).isUnit_det a).ne_zero
  have nz := mat_unit (mfderiv P.model P.model r x)
    (reflection_derivative r (radial_reflection_smooth S r he) inv x)
  erw [map_frame_det D a,sign_mul nz unit] at n
  have hp' : sign ((Pi.basisFun ℝ (Fin P.dim)).toMatrix a).det = chartSign S.u x := by
    unfold sign chartSign at p ⊢
    split_ifs at p ⊢ <;> norm_num at *
  rw [hp'] at n
  have sq : chartSign S.u x * chartSign S.u x = 1 := by unfold chartSign; split <;> norm_num
  have e := congrArg (fun z : ℤ => z * chartSign S.u x) n
  change sign (-1) * _ = _ at e
  rw [show sign (-1) = -1 by norm_num [sign]] at e
  calc
    _ = sign (mat (mfderiv P.model P.model r x)).det * chartSign S.u (r x) *
        (chartSign S.u x * chartSign S.u x) := by rw [sq,mul_one]
    _ = _ := by rw [← neg_one_mul, e]; ring

theorem reflected_orientation (a : Sheet S R b h) (r : C(P,P))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x)) (inv : Function.Involutive r)
    (x : P) :
    chartSign S.u x * chartSign R.o (baseMap (a.lift.comp r) x) *
      sign (block h (derivative (a.lift.comp r) x)
        (columns (fun i => reflectedFrame a r i x))).det = 1 := by
  let D : E P.dim →L[ℝ] E P.dim := mfderiv P.model P.model r x
  let T := (flipFirst P.dim).toLinearMap.toContinuousLinearMap
  have sm := radial_reflection_smooth S r he
  have hz : (mat D).det ≠ 0 := mat_unit D (reflection_derivative r sm inv x)
  have ht : (mat T).det = -1 := flip_det (by have := S.pos; omega)
  have cols : columns (fun i => reflectedFrame a r i x) =
      (columns (fun i => a.N i (r x))).comp T := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,columns_apply,columns_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change v i • reflectedFrame a r i x = (if i.val = 0 then -v i else v i) • a.N i (r x)
    unfold reflectedFrame
    split <;> simp
  rw [cols,reflected_derivative a r sm,change_det,ht,
    sign_mul (frame_det a (r x)) (mul_ne_zero hz (by norm_num)),
    sign_mul hz (by norm_num),show sign (-1) = -1 by norm_num [sign]]
  have eq : sign (mat D).det * chartSign S.u (r x) = -chartSign S.u x :=
    reflection_sign S r he inv x
  have sq : sign (mat D).det * sign (mat D).det = 1 := by unfold sign; split <;> norm_num
  have e : chartSign S.u x * (sign (mat D).det * -1) = chartSign S.u (r x) := by
    rw [← neg_neg (chartSign S.u x),← eq]
    calc
      _ = sign (mat D).det * sign (mat D).det * chartSign S.u (r x) := by ring
      _ = _ := by rw [sq,one_mul]
  refine Eq.trans ?_ (a.oriented (r x))
  change chartSign S.u x * chartSign R.o (baseMap a.lift (r x)) *
    (sign (block h (derivative a.lift (r x)) (columns (fun i => a.N i (r x)))).det *
      (sign (mat D).det * -1)) = _
  conv_rhs => rw [← e]
  unfold columns
  ring

def negativeSheet (a : Sheet S R b h) (r : C(P,P))
    (hr : ∀ x, S.rim (r x) = reflectDisk _ (S.rim x))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x))
    (inv : Function.Involutive r) : Sheet S R b h where
  toCore := reflectedCore a.toCore r hr
  inside := by
    rintro _ ⟨x,rfl⟩
    exact a.inside ⟨r x,rfl⟩
  immersed := reflected_immersion a r (radial_reflection_smooth S r he) inv
  N := reflectedFrame a r
  framed := reflected_framing a r (radial_reflection_smooth S r he) inv
  oriented := reflected_orientation a r he inv
  extension := flip_extension a r hr he
  transverse := reflection_transverse a r (radial_reflection_smooth S r he) inv
  simple := by
    intro x y z xy xz
    rcases a.simple (r x) (r y) (r z) xy xz with h1|h2|h3
    · exact Or.inl (inv.injective h1)
    · exact Or.inr (Or.inl (inv.injective h2))
    · exact Or.inr (Or.inr (inv.injective h3))

theorem negative_sign (a : Sheet S R b h) (r : C(P,P))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x))
    (inv : Function.Involutive r) (x y : P) (hne : x ≠ y)
    (hit : baseMap a.lift (r x) = baseMap a.lift (r y)) :
    orientedSign h R.o S.u (a.lift.comp r) (a.lift.comp r) x y =
      orientedSign h R.o S.u a.lift a.lift (r x) (r y) := by
  have sm := radial_reflection_smooth S r he
  have nz (t : P) := mat_unit (mfderiv P.model P.model r t) (reflection_derivative r sm inv t)
  have keep (t : P) : chartSign S.u t * sign (mat (mfderiv P.model P.model r t)).det =
      -chartSign S.u (r t) := by
    let d := sign (mat (mfderiv P.model P.model r t)).det
    have sq : d*d = 1 := by unfold d sign; split <;> norm_num
    have e : d * chartSign S.u (r t) = -chartSign S.u t := reflection_sign S r he inv t
    rw [← neg_neg (chartSign S.u t),← e]
    change -(d * _) * d = _
    linear_combination -chartSign S.u (r t) * sq
  unfold orientedSign
  rw [reflected_derivative a r sm,reflected_derivative a r sm,change_det,
    sign_mul (a.transverse _ _ (inv.injective.ne hne) hit) (mul_ne_zero (nz x) (nz y)),
    sign_mul (nz x) (nz y)]
  have eq : baseMap (a.lift.comp r) x = baseMap a.lift (r x) := rfl
  rw [eq]
  linear_combination
    chartSign S.u y * sign (mat (mfderiv P.model P.model r y)).det *
      chartSign R.o (baseMap a.lift (r x)) *
      sign (block h (derivative a.lift (r x)) (derivative a.lift (r y))).det * keep x -
    chartSign S.u (r x) * chartSign R.o (baseMap a.lift (r x)) *
      sign (block h (derivative a.lift (r x)) (derivative a.lift (r y))).det * keep y

theorem negative_count (a : Sheet S R b h) (r : C(P,P))
    (hr : ∀ x, S.rim (r x) = reflectDisk _ (S.rim x))
    (he : ∀ x, S.radial (r x) = flipFirst _ (S.radial x))
    (inv : Function.Involutive r) {v} (hv : DoubleCount a v) :
    DoubleCount (negativeSheet a r hr he inv) v := by
  obtain ⟨s,g,hs,hg,rfl⟩ := hv
  let f := fun z : P × P => (r z.1,r z.2)
  have fi : Function.Involutive f := fun z => Prod.ext (inv z.1) (inv z.2)
  have mem (z) : z ∈ s.image f ↔ f z ∈ s := by
    rw [Finset.mem_image]
    exact ⟨by rintro ⟨u,hu,rfl⟩; rwa [fi u],fun h => ⟨f z,h,fi z⟩⟩
  refine ⟨s.image f,g ∘ f,?_,?_,?_⟩
  · intro z
    rw [mem,mem]
    change f z ∈ s ∨ (f z).swap ∈ s ↔ z.1 ≠ z.2 ∧
      baseMap a.lift (r z.1) = baseMap a.lift (r z.2)
    rw [hs]
    exact and_congr (not_congr inv.injective.eq_iff) Iff.rfl
  · intro z hz
    rw [mem] at hz
    rw [mem]
    exact hg (f z) hz
  · rw [Finset.sum_image fi.injective.injOn]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := (hs z).mp (Or.inl hz)
    have eq := negative_sign a r he inv (r z.1) (r z.2) (inv.injective.ne hz'.1)
      (by rw [inv z.1,inv z.2]; exact hz'.2)
    rw [inv z.1,inv z.2] at eq
    rw [Function.comp_apply,fi z]
    exact congrArg (MonoidAlgebra.single (g z)) eq.symm

/-- A signed letter before moving copies into mutual general position. -/
theorem realize_letter (a : Fin n → Sheet S R b h) (v : Fin n → Lambda (Pi1 R.M b))
    (hv : ∀ i, DoubleCount (a i) (v i)) (x : Letter (Pi1 R.M b) n) :
    ∃ e : Sheet S R b h, Parallel (a x.1) e x.2.1 x.2.2 ∧
      DoubleCount e (bar (coeff x) * v x.1 * coeff x) := by
  obtain ⟨i,g,neg⟩ := x
  cases neg with
  | false => exact ⟨_,parallel_whisker (a i) g,whisker_count (a i) g (hv i)⟩
  | true =>
    obtain ⟨r,he,hr,inv⟩ := reflection_map S
    let e := negativeSheet (whisker (a i) g) r hr he inv
    refine ⟨e,?_,?_⟩
    · refine ⟨⟨e.toCore,reflectDisk P.dim,r,⟨.refl _,.refl _,fun _ x => e.edge x⟩,
        ?_,fun _ => rfl,fun x => ⟨hr x,rfl⟩⟩,r,
        ⟨fun p => e.lift p.2,e.lift.continuous.comp continuous_snd⟩,
        fun j p => e.N j p.2,?_,fun _ => ⟨rfl,rfl⟩,fun j y => ⟨?_,rfl⟩,?_,
        fun _ => ⟨e.immersed,e.framed⟩⟩
      · intro y j
        change reflectCoord y.val j = _
        simp [reflectCoord]
      · intro y j
        rw [he,flip_apply]
        simp [reflectCoord]
      · change reflectedFrame (whisker (a i) g) r j y = _
        simp [reflectedFrame,whisker]
      · intro j
        exact (e.framed.1 j).continuous.comp continuous_snd
    · have eq : coeff ((i,g,true) : Letter (Pi1 R.M b) n) =
          -(MonoidAlgebra.single g 1 : Lambda (Pi1 R.M b)) := by simp [coeff]
      rw [eq,map_neg,neg_mul,neg_mul_neg]
      exact negative_count _ r hr he inv (whisker_count (a i) g (hv i))

end Reflection

section Regions
open JointTopology.Homotopy
open IntersectionFundamental (mat sign_mul)
open scoped Manifold ContDiff Topology

/-- The unique label on the coincidence locus. The default value off
that locus never enters a sum. -/
def labelOf (u v : Total b) : Pi1 R.M b :=
  if h : down v = down u then (HCover.simplyTransitive v u h).exists.choose else 1

theorem labelOf_spec (u v : Total b) (hit : down u = down v) :
    prepend (labelOf u v) v = u := by
  rw [labelOf,dite_eq_left hit.symm]
  exact (HCover.simplyTransitive v u hit.symm).exists.choose_spec

theorem labelOf_eq (u v : Total b) {g} (hg : prepend g v = u) : labelOf u v = g := by
  have e : down v = down u := by rw [← hg]; rfl
  exact (HCover.simplyTransitive v u e).unique (labelOf_spec u v e.symm) hg

def contribution (a c : Sheet S R b h) (p : P × P) : Lambda (Pi1 R.M b) :=
  MonoidAlgebra.single (labelOf (a.lift p.1) (c.lift p.2))
    (orientedSign h R.o S.u a.lift c.lift p.1 p.2)

def meets (a c : Sheet S R b h) (p : P × P) :=
  baseMap a.lift p.1 = baseMap c.lift p.2

def regularHit (a c : Sheet S R b h) (p : P × P) :=
  (block h (derivative a.lift p.1) (derivative c.lift p.2)).det ≠ 0

def CrossOn (a c : Sheet S R b h) (U V : Set P) (v : Lambda (Pi1 R.M b)) : Prop :=
  ∃ s : Finset (P × P),
    (∀ p, p ∈ s ↔ p.1 ∈ U ∧ p.2 ∈ V ∧ meets a c p) ∧
    (∀ p ∈ s, regularHit a c p) ∧ v = ∑ p ∈ s, contribution a c p

def DoubleOn (a : Sheet S R b h) (U : Set P) (v : Lambda (Pi1 R.M b)) : Prop :=
  ∃ s : Finset (P × P),
    (∀ p, p ∈ s ∨ p.swap ∈ s ↔ p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2 ∧ meets a a p) ∧
    (∀ p ∈ s, p.swap ∉ s) ∧ v = ∑ p ∈ s, contribution a a p

variable {a c e f : Sheet S R b h} {U V W : Set P}
  {u v w : Lambda (Pi1 R.M b)}

theorem cross_whole (hv : CrossOn a c U V v)
    (cover : ∀ p, meets a c p → p.1 ∈ U ∧ p.2 ∈ V) : Cross a c v := by
  obtain ⟨s,hs,ht,eq⟩ := hv
  refine ⟨s,fun p => labelOf (a.lift p.1) (c.lift p.2),?_,?_,eq⟩
  · intro p
    exact (hs p).trans ⟨fun t => t.2.2,fun t => ⟨(cover p t).1,(cover p t).2,t⟩⟩
  · exact fun p hp => ⟨labelOf_spec _ _ ((hs p).mp hp).2.2,ht p hp⟩

theorem double_whole (hv : DoubleOn a U v)
    (cover : ∀ p, p.1 ≠ p.2 → meets a a p → p.1 ∈ U ∧ p.2 ∈ U) : DoubleCount a v := by
  obtain ⟨s,hs,ht,eq⟩ := hv
  refine ⟨s,fun p => labelOf (a.lift p.1) (a.lift p.2),?_,?_,eq⟩
  · intro p
    exact (hs p).trans ⟨fun t => t.2.2,fun t =>
      ⟨(cover p t.1 t.2).1,(cover p t.1 t.2).2,t⟩⟩
  · exact fun p hp => ⟨ht p hp,labelOf_spec _ _ ((hs p).mp (.inl hp)).2.2.2⟩

theorem cross_left_union (d : Disjoint U V) (l : CrossOn a c U W u)
    (r : CrossOn a c V W v) : CrossOn a c (U ∪ V) W (u+v) := by
  obtain ⟨s,hs,ts,rfl⟩ := l
  obtain ⟨t,ht,tt,rfl⟩ := r
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun p hp hq =>
    Set.disjoint_left.mp d ((hs p).mp hp).1 ((ht p).mp hq).1
  refine ⟨s ∪ t,?_,?_,(Finset.sum_union dis).symm⟩
  · intro p
    rw [Finset.mem_union,hs,ht,Set.mem_union]
    tauto
  · exact fun p hp => (Finset.mem_union.mp hp).elim (ts p) (tt p)

theorem cross_right_union (d : Disjoint U V) (l : CrossOn a c W U u)
    (r : CrossOn a c W V v) : CrossOn a c W (U ∪ V) (u+v) := by
  obtain ⟨s,hs,ts,rfl⟩ := l
  obtain ⟨t,ht,tt,rfl⟩ := r
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun p hp hq =>
    Set.disjoint_left.mp d ((hs p).mp hp).2.1 ((ht p).mp hq).2.1
  refine ⟨s ∪ t,?_,?_,(Finset.sum_union dis).symm⟩
  · intro p
    rw [Finset.mem_union,hs,ht,Set.mem_union]
    tauto
  · exact fun p hp => (Finset.mem_union.mp hp).elim (ts p) (tt p)

/-- Order each new double from the first region to the second. -/
theorem double_union (d : Disjoint U V) (l : DoubleOn a U u)
    (r : DoubleOn a V v) (m : CrossOn a a U V w) : DoubleOn a (U ∪ V) (u+v+w) := by
  obtain ⟨s,hs,ts,rfl⟩ := l
  obtain ⟨t,ht,tt,rfl⟩ := r
  obtain ⟨q,hq,_,rfl⟩ := m
  have dd := Set.disjoint_left.mp d
  have ls (p) (hp : p ∈ s) := (hs p).mp (.inl hp)
  have rt (p) (hp : p ∈ t) := (ht p).mp (.inl hp)
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun p hp hp' =>
    dd (ls p hp).1 (rt p hp').1
  have dis' : Disjoint (s ∪ t) q := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨hu,hv,_⟩ := (hq p).mp h
    exact (Finset.mem_union.mp hp).elim (fun z => dd (ls p z).2.1 hv) (fun z => dd hu (rt p z).1)
  refine ⟨s ∪ t ∪ q,?_,?_,by rw [Finset.sum_union dis',Finset.sum_union dis]⟩
  · intro p
    have rev : meets a a p.swap ↔ meets a a p := eq_comm
    have neq (x y : P) (hx : x ∈ U) (hy : y ∈ V) : x ≠ y := by
      rintro rfl; exact dd hx hy
    simp only [Finset.mem_union,hq,Prod.fst_swap,Prod.snd_swap,rev,Set.mem_union]
    have z := hs p
    have z' := ht p
    grind
  · intro p hp ht'
    simp only [Finset.mem_union] at hp ht'
    have h1 := ls p
    have h2 := ls p.swap
    have h3 := rt p
    have h4 := rt p.swap
    have h5 := (hq p).mp
    have h6 := (hq p.swap).mp
    have h7 := ts p
    have h8 := tt p
    grind

/-- A retained part of an original sheet. Agreement on a neighborhood
of each retained point allows the derivative comparison even at a cut. -/
structure Piece (a c : Sheet S R b h) where
  src : Set P
  into : P → P
  inj : Set.InjOn into src
  smooth : ∀ x ∈ src, ContMDiffAt P.model P.model ∞ into x
  agree : ∀ x ∈ src, ∀ᶠ y in 𝓝 x, c.lift (into y) = a.lift y
  normal : ∀ x ∈ src, ∀ i, c.N i (into x) = a.N i x

namespace Piece
variable (J : Piece a c)

def region := J.into '' J.src

theorem lift {x} (hx : x ∈ J.src) : c.lift (J.into x) = a.lift x :=
  (J.agree _ hx).self_of_nhds

theorem base {x} (hx : x ∈ J.src) : baseMap c.lift (J.into x) = baseMap a.lift x :=
  congrArg down (J.lift hx)

abbrev tangent (x : P) : E P.dim →L[ℝ] E P.dim := mfderiv P.model P.model J.into x

theorem deriv {x} (hx : x ∈ J.src) :
    derivative a.lift x = (derivative c.lift (J.into x)).comp (J.tangent x) := by
  have he : baseMap a.lift =ᶠ[𝓝 x] baseMap c.lift ∘ J.into :=
    (J.agree x hx).mono fun _ hy => congrArg down hy.symm
  have ec := he.mfderiv_eq (I := P.model) (I' := R.M.model)
  have d := mfderiv_comp x ((c.immersed.1 (J.into x)).mdifferentiableAt (by simp))
    ((J.smooth x hx).mdifferentiableAt (by simp))
  apply ContinuousLinearMap.ext
  intro u
  exact (DFunLike.congr_fun ec u).trans (DFunLike.congr_fun d u)

def frameDet (a : Sheet S R b h) (x : P) :=
  (block h (derivative a.lift x) (columns fun i => a.N i x)).det

theorem frame_change {x} (hx : x ∈ J.src) :
    frameDet a x = frameDet c (J.into x) * (mat (J.tangent x)).det := by
  have hn : (fun i => a.N i x) = (fun i => c.N i (J.into x)) :=
    (funext (J.normal x hx)).symm
  have one : (mat (ContinuousLinearMap.id ℝ (E P.dim))).det = 1 := by
    change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E P.dim))).det = 1
    rw [LinearMap.toMatrix'_id,Matrix.det_one]
  have eq := change_det h (derivative c.lift (J.into x))
    (columns fun i => c.N i (J.into x)) (J.tangent x) (ContinuousLinearMap.id ℝ _)
  rw [one,mul_one] at eq
  unfold frameDet
  rw [J.deriv hx,hn]
  exact eq

theorem D_ne {x} (hx : x ∈ J.src) : (mat (J.tangent x)).det ≠ 0 := by
  intro eq
  apply frame_det a x
  change frameDet a x = 0
  rw [J.frame_change hx,eq,mul_zero]

theorem orientation {x} (hx : x ∈ J.src) :
    chartSign S.u x * sign (mat (J.tangent x)).det = chartSign S.u (J.into x) := by
  have ha : chartSign S.u x * chartSign R.o (baseMap a.lift x) * sign (frameDet a x) = 1 :=
    a.oriented x
  rw [J.frame_change hx,sign_mul (show frameDet c (J.into x) ≠ 0 from frame_det c _) (J.D_ne hx),← J.base hx] at ha
  let t := chartSign R.o (baseMap c.lift (J.into x)) * sign (frameDet c (J.into x))
  have hc : chartSign S.u (J.into x) * t = 1 := by
    unfold t; rw [← mul_assoc]; exact c.oriented _
  apply mul_right_cancel₀ (right_ne_zero_of_mul (hc.trans_ne one_ne_zero))
  rw [hc,← ha]
  unfold t
  ring

variable (K : Piece e f)

def pair (z : P × P) := (J.into z.1,K.into z.2)

theorem agrees {z : P × P} (hx : z.1 ∈ J.src) (hy : z.2 ∈ K.src) :
    meets c f (J.pair K z) ↔ meets a e z := by
  unfold meets pair
  simp only [J.base hx,K.base hy]

theorem hit_change {z : P × P} (hx : z.1 ∈ J.src) (hy : z.2 ∈ K.src)
    (reg : regularHit a e z) :
    regularHit c f (J.pair K z) ∧ contribution c f (J.pair K z) = contribution a e z := by
  have eq := change_det h (derivative c.lift (J.into z.1))
    (derivative f.lift (K.into z.2)) (J.tangent z.1) (K.tangent z.2)
  rw [← J.deriv hx,← K.deriv hy] at eq
  have nz := left_ne_zero_of_mul (eq.symm.trans_ne reg)
  refine ⟨nz,?_⟩
  simp only [contribution,pair,J.lift hx,K.lift hy]
  congr 1
  unfold orientedSign
  rw [eq,sign_mul nz (mul_ne_zero (J.D_ne hx) (K.D_ne hy)),sign_mul (J.D_ne hx) (K.D_ne hy),
    ← J.orientation hx,← K.orientation hy,J.base hx]
  ring

theorem pair_inj (s : Finset (P × P)) (inside : ∀ z ∈ s, z.1 ∈ J.src ∧ z.2 ∈ K.src) :
    Set.InjOn (J.pair K) ↑s := by
  intro x hx y hy eq
  exact Prod.ext (J.inj (inside _ hx).1 (inside _ hy).1 (congrArg Prod.fst eq))
    (K.inj (inside _ hx).2 (inside _ hy).2 (congrArg Prod.snd eq))

theorem sum_transport (s : Finset (P × P)) (g : P × P → Pi1 R.M b)
    (inside : ∀ z ∈ s, z.1 ∈ J.src ∧ z.2 ∈ K.src)
    (valid : ∀ z ∈ s, prepend (g z) (e.lift z.2) = a.lift z.1 ∧ regularHit a e z) :
    (∑ z ∈ s, MonoidAlgebra.single (g z) (orientedSign h R.o S.u a.lift e.lift z.1 z.2)) =
      ∑ p ∈ s.image (J.pair K), contribution c f p := by
  rw [Finset.sum_image (J.pair_inj K s inside)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(J.hit_change K (inside z hz).1 (inside z hz).2 (valid z hz).2).2,
    contribution,labelOf_eq _ _ (valid z hz).1]

theorem cross_transport (hc : Cross a e v)
    (inside : ∀ p, meets a e p → p.1 ∈ J.src ∧ p.2 ∈ K.src) :
    CrossOn c f J.region K.region v := by
  obtain ⟨s,g,hs,hg,rfl⟩ := hc
  have mem (p) (hp : p ∈ s) := inside p ((hs p).mp hp)
  refine ⟨s.image (J.pair K),?_,?_,J.sum_transport K s g mem hg⟩
  · rintro ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hp
      rw [← eq]
      obtain ⟨hu,hv⟩ := mem z hz
      exact ⟨⟨_,hu,rfl⟩,⟨_,hv,rfl⟩,(J.agrees K hu hv).mpr ((hs z).mp hz)⟩
    · rintro ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,hit⟩
      exact Finset.mem_image.mpr ⟨(u,v),(hs _).mpr
        ((J.agrees K (z := (u,v)) hu hv).mp hit),rfl⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (J.hit_change K (mem z hz).1 (mem z hz).2 (hg z hz).2).1

theorem double_transport (hc : DoubleCount a v)
    (inside : ∀ p : P × P, p.1 ≠ p.2 → meets a a p → p.1 ∈ J.src ∧ p.2 ∈ J.src) :
    DoubleOn c J.region v := by
  obtain ⟨s,g,hs,hg,rfl⟩ := hc
  have hit (z) (hz : z ∈ s) := (hs z).mp (Or.inl hz)
  have mem (z) (hz : z ∈ s) := inside z (hit z hz).1 (hit z hz).2
  let t := s.image (J.pair J)
  have forward (z) (hz : z ∈ t) :
      z.1 ∈ J.region ∧ z.2 ∈ J.region ∧ z.1 ≠ z.2 ∧ meets c c z := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem p hp
    exact ⟨⟨_,hu,rfl⟩,⟨_,hv,rfl⟩,fun eq => (hit p hp).1 (J.inj hu hv eq),
      (J.agrees J hu hv).mpr (hit p hp).2⟩
  refine ⟨t,?_,?_,J.sum_transport J s g mem fun z hz =>
    ⟨(hg z hz).2,a.transverse _ _ (hit z hz).1 (hit z hz).2⟩⟩
  · rintro ⟨x,y⟩
    constructor
    · rintro (hp|hp)
      · exact forward _ hp
      · obtain ⟨hy,hx,ne,hxy⟩ := forward _ hp
        exact ⟨hx,hy,Ne.symm ne,Eq.symm hxy⟩
    · rintro ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,ne,hxy⟩
      have eq := (J.agrees J (z := (u,v)) hu hv).mp hxy
      rcases (hs (u,v)).mpr ⟨fun e => ne (congrArg J.into e),eq⟩ with h1|h2
      · exact Or.inl (Finset.mem_image.mpr ⟨_,h1,rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨_,h2,rfl⟩)
  · intro z hz hz'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hz'
    have e : q = p.swap := Prod.ext
      (J.inj (mem q hq).1 (mem p hp).2 (congrArg Prod.fst eq))
      (J.inj (mem q hq).2 (mem p hp).1 (congrArg Prod.snd eq))
    exact (hg p hp).1 (e ▸ hq)
end Piece

abbrev Word (b : R.M) (n : ℕ) := List (Letter (Pi1 R.M b) n)

theorem head_disjoint {k : ℕ} (T : Fin (k+1) → Set P)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) :
    Disjoint (T 0) (⋃ i : Fin k, T i.succ) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero i).symm) hx hi

theorem tail_disjoint {k : ℕ} (T : Fin (k+1) → Set P)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) :
    Pairwise (fun i j : Fin k => Disjoint (T i.succ) (T j.succ)) :=
  fun _ _ hij => hd (Fin.succ_injective _ |>.ne hij)

variable (M : Fin n → Fin n → Lambda (Pi1 R.M b)) (v₀ : Fin n → Lambda (Pi1 R.M b))

theorem cross_row (x : Letter (Pi1 R.M b) n) (ys : Word b n)
    (T : Fin ys.length → Set P)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (rows : ∀ j, CrossOn a c U (T j) (bar (coeff x) * M x.1 (ys.get j).1 * coeff (ys.get j))) :
    CrossOn a c U (⋃ j, T j) (crossTerms M [x] ys) := by
  induction ys with
  | nil =>
    refine ⟨∅,?_,by simp,by simp [crossTerms]⟩
    simp
  | cons y ys ih =>
    have l := rows 0
    have r := ih (fun j => T j.succ) (tail_disjoint T hd) (fun j => rows j.succ)
    rw [show (⋃ j, T j) = T 0 ∪ ⋃ j : Fin ys.length, T j.succ from
      Set.iUnion_fin_add_one_eq_iUnion_succ T]
    simpa [crossTerms] using cross_right_union (head_disjoint T hd) l r

theorem cross_pieces (xs ys : Word b n) (Q : Fin xs.length → Set P)
    (T : Fin ys.length → Set P)
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (ht : Pairwise (fun i j => Disjoint (T i) (T j)))
    (cells : ∀ i j, CrossOn a c (Q i) (T j)
      (bar (coeff (xs.get i)) * M (xs.get i).1 (ys.get j).1 * coeff (ys.get j))) :
    CrossOn a c (⋃ i, Q i) (⋃ j, T j) (crossTerms M xs ys) := by
  induction xs with
  | nil =>
    refine ⟨∅,?_,by simp,by simp [crossTerms]⟩
    simp
  | cons x xs ih =>
    have l := cross_row M x ys T ht (cells 0)
    have r := ih (fun i => Q i.succ) (tail_disjoint Q hq) (fun i => cells i.succ)
    rw [show (⋃ i, Q i) = Q 0 ∪ ⋃ i : Fin xs.length, Q i.succ from
      Set.iUnion_fin_add_one_eq_iUnion_succ Q]
    simpa [crossTerms] using cross_left_union (head_disjoint Q hq) l r

theorem double_pieces (xs : Word b n) (Q : Fin xs.length → Set P)
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (own : ∀ i, ∃ d, DoubleOn a (Q i) d ∧ project P.dim d =
      project P.dim (bar (coeff (xs.get i)) * v₀ (xs.get i).1 * coeff (xs.get i)))
    (cells : ∀ i j, i < j → CrossOn a a (Q i) (Q j)
      (bar (coeff (xs.get i)) * M (xs.get i).1 (xs.get j).1 * coeff (xs.get j))) :
    ∃ d, DoubleOn a (⋃ i, Q i) d ∧ project P.dim d = project P.dim (doubles M v₀ xs) := by
  induction xs with
  | nil =>
    refine ⟨0,⟨∅,?_,by simp,by simp⟩,by simp [doubles]⟩
    simp
  | cons x xs ih =>
    obtain ⟨l,hl,el⟩ := own 0
    obtain ⟨r,hr,er⟩ := ih (fun i => Q i.succ) (tail_disjoint Q hq)
      (fun i => own i.succ) (fun i j hij => cells i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    have hm := cross_row M x xs (fun j => Q j.succ) (tail_disjoint Q hq)
      (fun j => cells 0 j.succ (Fin.succ_pos j))
    rw [show (⋃ i, Q i) = Q 0 ∪ ⋃ i : Fin xs.length, Q i.succ from
      Set.iUnion_fin_add_one_eq_iUnion_succ Q]
    refine ⟨_,double_union (head_disjoint Q hq) hl hr hm,?_⟩
    rw [doubles,map_add,map_add,el,er,map_add,map_add]
    rfl

variable {q : ℕ} {ws : Fin q → Word b n}

def letter (s : Slot ws) := (ws s.1).get s.2

/-- Retained pieces and the exclusion of all intersections on
the removed caps and the added annuli. -/
structure Placement (p : Slot ws → Sheet S R b h) (out : Fin q → Sheet S R b h) where
  piece : ∀ s, Piece (p s) (out s.1)
  separated : ∀ i, Pairwise (fun j k : Fin (ws i).length =>
    Disjoint (piece ⟨i,j⟩).region (piece ⟨i,k⟩).region)
  before : ∀ i j x y, (i,x) ≠ (j,y) → baseMap (p i).lift x = baseMap (p j).lift y →
    x ∈ (piece i).src
  after : ∀ i j x y, (i,x) ≠ (j,y) → baseMap (out i).lift x = baseMap (out j).lift y →
    ∃ t, x ∈ (piece ⟨i,t⟩).region

namespace Placement
variable {p : Slot ws → Sheet S R b h} {out : Fin q → Sheet S R b h}
  (F : Placement p out)

include F in
theorem noTriple (ht : NoTriple p) : NoTriple out := by
  intro i j k x y z hxy hxz
  by_cases e1 : (i,x) = (j,y)
  · exact Or.inl e1
  by_cases e2 : (i,x) = (k,z)
  · exact Or.inr (Or.inl e2)
  obtain ⟨l,u,hu,rfl⟩ := F.after i j x y e1 hxy
  obtain ⟨m,v,hv,rfl⟩ := F.after j i y _ (Ne.symm e1) hxy.symm
  obtain ⟨t,w,hw,rfl⟩ := F.after k i z _ (Ne.symm e2) hxz.symm
  have e := (F.piece ⟨i,l⟩).base hu
  have e' := (F.piece ⟨j,m⟩).base hv
  have e'' := (F.piece ⟨k,t⟩).base hw
  let G := fun r : Slot ws × P => (r.1.1,(F.piece r.1).into r.2)
  rcases ht ⟨i,l⟩ ⟨j,m⟩ ⟨k,t⟩ u v w (e.symm.trans (hxy.trans e'))
    (e.symm.trans (hxz.trans e'')) with h1|h2|h3
  · exact Or.inl (congrArg G h1)
  · exact Or.inr (Or.inl (congrArg G h2))
  · exact Or.inr (Or.inr (congrArg G h3))

theorem cell (i j : Slot ws) (ne : i ≠ j) (hc : Cross (p i) (p j) v) :
    CrossOn (out i.1) (out j.1) (F.piece i).region (F.piece j).region v := by
  apply (F.piece i).cross_transport (F.piece j) hc
  intro z hz
  exact ⟨F.before i j _ _ (fun e => ne (congrArg Prod.fst e)) hz,
    F.before j i _ _ (fun e => ne (congrArg Prod.fst e.symm)) (Eq.symm hz)⟩

theorem own (i : Slot ws) (hc : DoubleCount (p i) v) :
    DoubleOn (out i.1) (F.piece i).region v := by
  apply (F.piece i).double_transport hc
  intro z ne hz
  exact ⟨F.before i i _ _ (fun e => ne (congrArg Prod.snd e)) hz,
    F.before i i _ _ (fun e => ne (congrArg Prod.snd e.symm)) (Eq.symm hz)⟩

include F in
theorem counts
    (hd : ∀ s, ∃ v, DoubleCount (p s) v ∧ project P.dim v =
      project P.dim (bar (coeff (letter s)) * v₀ (letter s).1 * coeff (letter s)))
    (hc : ∀ s t, s ≠ t → Cross (p s) (p t)
      (bar (coeff (letter s)) * M (letter s).1 (letter t).1 * coeff (letter t))) :
    (∀ i, ∃ v, DoubleCount (out i) v ∧ project P.dim v = project P.dim (doubles M v₀ (ws i))) ∧
    ∀ i j, i ≠ j → Cross (out i) (out j) (crossTerms M (ws i) (ws j)) := by
  let Q := fun i (j : Fin (ws i).length) => (F.piece ⟨i,j⟩).region
  constructor
  · intro i
    have diag (j : Fin (ws i).length) :
        ∃ v, DoubleOn (out i) (Q i j) v ∧ project P.dim v =
          project P.dim (bar (coeff ((ws i).get j)) * v₀ ((ws i).get j).1 * coeff ((ws i).get j)) := by
      obtain ⟨v,hv,eq⟩ := hd ⟨i,j⟩
      exact ⟨v,F.own _ hv,eq⟩
    obtain ⟨v,hv,eq⟩ := double_pieces M v₀ (ws i) (Q i) (F.separated i) diag
      (fun j k hjk => F.cell ⟨i,j⟩ ⟨i,k⟩ (by simp [hjk.ne]) (hc _ _ (by simp [hjk.ne])))
    refine ⟨v,double_whole hv ?_,eq⟩
    intro z ne meet
    exact ⟨Set.mem_iUnion.mpr (F.after i i _ _ (fun e => ne (congrArg Prod.snd e)) meet),
      Set.mem_iUnion.mpr (F.after i i _ _ (fun e => ne (congrArg Prod.snd e.symm)) (Eq.symm meet))⟩
  · intro i j ne
    apply cross_whole (cross_pieces M (ws i) (ws j) (Q i) (Q j) (F.separated i)
      (F.separated j) (a := out i) (c := out j) (fun k l =>
        F.cell ⟨i,k⟩ ⟨j,l⟩ (fun e => ne (congrArg Sigma.fst e))
          (hc _ _ (fun e => ne (congrArg Sigma.fst e)))))
    intro z meet
    exact ⟨Set.mem_iUnion.mpr (F.after i j _ _ (fun e => ne (congrArg Prod.fst e)) meet),
      Set.mem_iUnion.mpr (F.after j i _ _ (fun e => ne (congrArg Prod.fst e.symm)) (Eq.symm meet))⟩

end Placement

def parity (z : Bool) : ℤ := if z then -1 else 1

structure Reindex (S : FramedSumSpec.Sphere P) (z : Bool) where
  r : C(P,P)
  radial : ∀ x i, S.radial (r x) i =
    if z = true ∧ i = 0 then -S.radial x i else S.radial x i
  sm : GEO12.Smooth P P r
  inv : Function.Involutive r
  orient : ∀ x, chartSign S.u x * sign (mat (mfderiv P.model P.model r x)).det =
    parity z * chartSign S.u (r x)

theorem reindexed_sheet (a : Sheet S R b h) (g : Pi1 R.M b) (z : Bool) :
    ∃ (J : Reindex S z) (c : Sheet S R b h), c.lift = (whisker a g).lift.comp J.r := by
  cases z with
  | false =>
    refine ⟨⟨ContinuousMap.id _,by intros; simp,contMDiff_id,fun _ => rfl,?_⟩,
      whisker a g,rfl⟩
    intro x
    have eid : (mat (mfderiv P.model P.model (ContinuousMap.id P) x)).det = 1 := by
      change (mat (mfderiv P.model P.model (@id P) x)).det = _
      rw [mfderiv_id]
      change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E P.dim))).det = 1
      rw [LinearMap.toMatrix'_id,Matrix.det_one]
    rw [eid]; simp [sign,parity]
  | true =>
    obtain ⟨r,he,hr,inv⟩ := reflection_map S
    refine ⟨⟨r,?_,radial_reflection_smooth S r he,inv,?_⟩,
      negativeSheet (whisker a g) r hr he inv,rfl⟩
    · intro x i
      rw [he,flip_apply]
      simp [reflectCoord]
    · intro x
      let d := sign (mat (mfderiv P.model P.model r x)).det
      have sq : d*d = 1 := by unfold d sign; split <;> norm_num
      have e : d * chartSign S.u (r x) = -chartSign S.u x := reflection_sign S r he inv x
      rw [← neg_neg (chartSign S.u x),← e]
      change -(d * _) * d = -1 * _
      linear_combination -chartSign S.u (r x) * sq

variable {z z' : Bool} {g t : Pi1 R.M b}

theorem parallel_path (J : Reindex S z) (ha : Parallel a c g z) :
    ContinuousMap.Homotopic ((whisker a g).lift.comp J.r) c.lift := by
  obtain ⟨_,r,H,N,rad,hH,_⟩ := ha
  have eq : r = J.r := by
    ext x
    apply S.emb.injective
    funext i
    rw [rad,J.radial]
  subst r
  exact ⟨⟨H,fun x => (hH x).1,fun x => (hH x).2⟩⟩

theorem signed_hit (J : Reindex S z) (K : Reindex S z')
    (a e : Sheet S R b h) (x y : P)
    (reg : regularHit a e (J.r x,K.r y)) :
    (block h (derivative (a.lift.comp J.r) x) (derivative (e.lift.comp K.r) y)).det ≠ 0 ∧
    orientedSign h R.o S.u (a.lift.comp J.r) (e.lift.comp K.r) x y =
      parity z * orientedSign h R.o S.u a.lift e.lift (J.r x) (K.r y) * parity z' := by
  have l := mat_unit (mfderiv P.model P.model J.r x) (reflection_derivative J.r J.sm J.inv x)
  have r := mat_unit (mfderiv P.model P.model K.r y) (reflection_derivative K.r K.sm K.inv y)
  have nz : (block h (derivative a.lift (J.r x)) (derivative e.lift (K.r y))).det ≠ 0 := reg
  unfold orientedSign
  rw [reflected_derivative a _ J.sm,reflected_derivative e _ K.sm,change_det]
  refine ⟨mul_ne_zero nz (mul_ne_zero l r),?_⟩
  rw [sign_mul nz (mul_ne_zero l r),sign_mul l r,
    show baseMap (a.lift.comp J.r) x = baseMap a.lift (J.r x) from rfl]
  let d := sign (block h (derivative a.lift (J.r x)) (derivative e.lift (K.r y))).det
  let o := chartSign R.o (baseMap a.lift (J.r x))
  calc
    _ = (chartSign S.u x * sign (mat (mfderiv P.model P.model J.r x)).det) *
        (chartSign S.u y * sign (mat (mfderiv P.model P.model K.r y)).det) * o * d := by
          unfold o d; ring
    _ = _ := by rw [J.orient,K.orient]; unfold o d; ring

theorem signed_cross (J : Reindex S z) (K : Reindex S z')
    (hc : c.lift = (whisker a g).lift.comp J.r)
    (hf : f.lift = (whisker e t).lift.comp K.r)
    (hv : Cross a e v) :
    Cross c f (bar (MonoidAlgebra.single g (parity z)) * v * MonoidAlgebra.single t (parity z')) := by
  obtain ⟨s,l,hs,hl,rfl⟩ := hv
  let F := fun p : P × P => (J.r p.1,K.r p.2)
  have fi : Function.Involutive F := fun p => Prod.ext (J.inv _) (K.inv _)
  let d := fun p => g⁻¹ * l (F p) * t
  have mem (p) : p ∈ s.image F ↔ F p ∈ s := by
    rw [Finset.mem_image]
    exact ⟨by rintro ⟨u,hu,rfl⟩; rwa [fi u],fun h => ⟨F p,h,fi p⟩⟩
  refine ⟨s.image F,d,?_,?_,?_⟩
  · intro p; rw [mem,hs,hc,hf]; rfl
  · intro p hp
    have valid := hl (F p) ((mem p).mp hp)
    rw [hc,hf]
    refine ⟨?_,(signed_hit J K a e p.1 p.2 valid.2).1⟩
    change prepend (g⁻¹ * l (F p) * t) (prepend t⁻¹ (e.lift (F p).2)) =
      prepend g⁻¹ (a.lift (F p).1)
    obtain ⟨_,mul,_⟩ := HCover.action (b := b)
    rw [← mul,mul_assoc (g⁻¹ * l (F p)),mul_inv_cancel,mul_one,mul,valid.1]
  · rw [Finset.sum_image fi.injective.injOn,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have reg : regularHit a e (J.r (J.r p.1),K.r (K.r p.2)) := by
      rw [J.inv _,K.inv _]; exact (hl _ hp).2
    have eq := (signed_hit J K a e (J.r p.1) (K.r p.2) reg).2
    rw [J.inv _,K.inv _] at eq
    rw [bar_single,MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,hc,hf,
      show d (F p) = g⁻¹ * l p * t by unfold d; rw [fi p]]
    exact congrArg (MonoidAlgebra.single _) eq.symm

def TransversePair (a e : Sheet S R b h) : Prop :=
  ∀ x y, baseMap a.lift x = baseMap e.lift y →
    (block h (derivative a.lift x) (derivative e.lift y)).det ≠ 0

theorem cross_homotopic [ConnectedSpace R.M]
    (ha : ContinuousMap.Homotopic a.lift c.lift)
    (hb : ContinuousMap.Homotopic e.lift f.lift)
    (hv : Cross a e v) (tr : TransversePair c f) : Cross c f v := by
  obtain ⟨u,hu⟩ := cross_of_transverse c f tr
  obtain ⟨chain,hc,wc⟩ := Intersections.fundamentalCycle S.closed S.u
  obtain ⟨D,B,_,laws,count,_⟩ := Intersections.comparison R.M b R.o _ _ h
  obtain ⟨H⟩ := ha
  obtain ⟨K⟩ := hb
  have eq := (laws _ _ (Intersections.cycle_image a.lift hc)
    (Intersections.cycle_image e.lift hc)).1 _ _ (Intersections.cycle_image c.lift hc)
    (Intersections.cycle_image f.lift hc) (Intersections.image_homologous H hc)
    (Intersections.image_homologous K hc)
  rw [crossing hc wc count a e hv,crossing hc wc count c f hu] at eq
  rw [eq]
  exact hu

theorem parallel_cross [ConnectedSpace R.M] {p r : Sheet S R b h}
    (ha : Parallel a p g z) (he : Parallel e r t z')
    (hf : Related f.toCore e.toCore) (hv : Cross a f v) (tr : TransversePair p r) :
    Cross p r (bar (MonoidAlgebra.single g (parity z)) * v * MonoidAlgebra.single t (parity z')) := by
  obtain ⟨J,a',h1⟩ := reindexed_sheet a g z
  obtain ⟨K,f',h2⟩ := reindexed_sheet f t z'
  apply cross_homotopic _ _ (signed_cross J K h1 h2 hv) tr
  · rw [h1]
    exact parallel_path J ha
  · rw [h2]
    obtain ⟨F,_⟩ := hf
    have hfe : ContinuousMap.Homotopic f.lift e.lift := ⟨F⟩
    have hh := ((ContinuousMap.Homotopic.refl (Intersections.deck t⁻¹)).comp hfe).comp
      (ContinuousMap.Homotopic.refl K.r)
    exact hh.trans (parallel_path K he)

theorem neutral_related (hp : Parallel a c 1 false) : Related c.toCore a.toCore := by
  obtain ⟨⟨d,F,r,rel,coord,fill,lift⟩,_⟩ := hp
  have idF (y) : F y = y := by
    apply Subtype.ext
    funext i
    simp [coord]
  have eq : d = a.toCore := by
    have hl : d.lift = a.lift := by
      apply ContinuousMap.ext
      intro x
      have ex := rim_injective S ((lift x).1.trans (idF _))
      rw [(lift x).2,ex,inv_one]
      exact (HCover.action (b:=b)).1 _
    have hf : d.fill = a.fill := by
      apply ContinuousMap.ext
      intro y
      rw [fill,idF]
    cases d
    cases a
    simp_all only [Core.mk.injEq]
  rwa [eq] at rel

def SameDoubles (a c : Sheet S R b h) : Prop :=
  (∀ x y, baseMap a.lift x = baseMap a.lift y ↔ baseMap c.lift x = baseMap c.lift y) ∧
  ∀ x y, x ≠ y → baseMap a.lift x = baseMap a.lift y →
    (∀ g, prepend g (a.lift y) = a.lift x → prepend g (c.lift y) = c.lift x) ∧
    orientedSign h R.o S.u a.lift a.lift x y = orientedSign h R.o S.u c.lift c.lift x y

theorem SameDoubles.count (he : SameDoubles a c) (hv : DoubleCount a v) : DoubleCount c v := by
  obtain ⟨s,l,hs,hl,rfl⟩ := hv
  refine ⟨s,l,fun p => (hs p).trans (and_congr_right' (he.1 _ _)),?_,?_⟩
  · intro p hp
    obtain ⟨ne,e⟩ := (hs p).mp (.inl hp)
    exact ⟨(hl p hp).1,(he.2 _ _ ne e).1 _ (hl p hp).2⟩
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨ne,e⟩ := (hs p).mp (.inl hp)
    rw [(he.2 _ _ ne e).2]

def General {I : Type} (p : I → Sheet S R b h) : Prop :=
  NoTriple p ∧ Pairwise fun i j => TransversePair (p i) (p j)

theorem General.pull {I J : Type} {p : I → Sheet S R b h}
    (hp : General p) (r : J → I) (hr : Function.Injective r) : General (p ∘ r) := by
  refine ⟨?_,fun i j ne => hp.2 (hr.ne ne)⟩
  intro i j k x y z hxy hxz
  have he := hp.1 (r i) (r j) (r k) x y z hxy hxz
  simpa only [Prod.mk.injEq,hr.eq_iff] using he

/-- Move one copy while keeping an arbitrary finite family fixed
and preserving all ordered double data on the moving copy. -/
def Adjoin (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    (b : R.M) (h : P.dim + P.dim = R.M.dim) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Sheet S R b h), General p →
  ∀ (a e : Sheet S R b h) (g : Pi1 R.M b) (z : Bool), Parallel a e g z →
    ∃ c, Parallel a c g z ∧ SameDoubles e c ∧ General (fun i : Option I => i.elim c p)

theorem replacement (ha : Adjoin S R b h) (a e : Sheet S R b h) :
    ∃ c : Sheet S R b h, Related c.toCore e.toCore ∧ TransversePair a c := by
  have hg : General (fun _ : Unit => a) := by
    refine ⟨?_,fun i j ne => False.elim (ne (Subsingleton.elim i j))⟩
    rintro ⟨⟩ ⟨⟩ ⟨⟩ x y z hxy hxz
    simpa using a.simple x y z hxy hxz
  obtain ⟨c,hc,_,ht⟩ := ha _ hg _ _ _ _ (parallel_whisker e 1)
  exact ⟨c,neutral_related hc,ht.2 (i := some ()) (j := none) (by simp)⟩

theorem displace (ha : Adjoin S R b h) {I : Type} [Finite I]
    (a e : I → Sheet S R b h) (g : I → Pi1 R.M b) (z : I → Bool)
    (hp : ∀ i, Parallel (a i) (e i) (g i) (z i)) :
    ∃ p : I → Sheet S R b h, General p ∧
      ∀ i, Parallel (a i) (p i) (g i) (z i) ∧ SameDoubles (e i) (p i) := by
  induction I using Finite.induction_empty_option with
  | h_empty => exact ⟨e,⟨(fun i => nomatch i), (fun i => nomatch i)⟩,fun i => nomatch i⟩
  | @of_equiv I J r ih =>
    obtain ⟨p,hg,he⟩ := ih (a ∘ r) (e ∘ r) (g ∘ r) (z ∘ r) (fun i => hp _)
    refine ⟨_,hg.pull r.symm r.symm.injective,fun i => ?_⟩
    simpa only [Function.comp_apply,r.apply_symm_apply] using he (r.symm i)
  | @h_option I inst ih =>
    obtain ⟨p,hg,he⟩ := ih (a ∘ some) (e ∘ some) (g ∘ some) (z ∘ some) (fun i => hp _)
    obtain ⟨c,hc,hd,ht⟩ := ha p hg _ _ _ _ (hp none)
    refine ⟨_,ht,?_⟩
    rintro (_ | i)
    · exact ⟨hc,hd⟩
    · exact he i

/-- Smooth joining of sheets already in general position. The retained
pieces may use different parametrizations from the latitude presentation
in Bands, so the choice of poles can still be adjusted. -/
def JoinFamily (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    (b : R.M) (h : P.dim + P.dim = R.M.dim) : Prop :=
  ∀ {n q : ℕ} (a : Fin n → Sheet S R b h) (ws : Fin q → Word b n)
    (p : Slot ws → Sheet S R b h), General p →
    (∀ i, Parallel (a (letter i).1) (p i) (letter i).2.1 (letter i).2.2) →
    ∃ out : Fin q → Sheet S R b h, Bands a ws out ∧
      (∀ i, SumCore (fun j => (a j).toCore) (ws i) (out i).toCore) ∧
      Nonempty (Placement p out)

theorem realization_of_geometry
    (geom : ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
      (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
      (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim),
      Adjoin S R b h ∧ JoinFamily S R b h) : FramedSumSpec.realization := by
  intro X A m R inst b P S h n a d hd
  obtain ⟨move,join⟩ := geom R b P S h
  obtain ⟨L,hdiag,hcross,identify⟩ := pairing_matrix a d hd
  have replace (i j : Fin n) :
      ∃ c : Sheet S R b h, Related c.toCore (a j).toCore ∧ Cross (a i) c (L i j) := by
    obtain ⟨c,rel,tr⟩ := replacement move (a i) (a j)
    obtain ⟨v,hv⟩ := cross_of_transverse _ _ tr
    exact ⟨c,rel,(identify i j c rel v hv).symm ▸ hv⟩
  refine ⟨L,hdiag,hcross,replace,?_⟩
  intro q ws
  choose e he hv using fun s : Slot ws => realize_letter a d hd (letter s)
  obtain ⟨p,gp,hp⟩ := displace move (fun s : Slot ws => a (letter s).1) e
    (fun s => (letter s).2.1) (fun s => (letter s).2.2) he
  obtain ⟨out,ho,hs,⟨F⟩⟩ := join a ws p gp (fun s => (hp s).1)
  have hits (s t : Slot ws) (ne : s ≠ t) : Cross (p s) (p t)
      (bar (coeff (letter s)) * L (letter s).1 (letter t).1 * coeff (letter t)) := by
    obtain ⟨f,hf,hc⟩ := replace (letter s).1 (letter t).1
    exact parallel_cross (hp s).1 (hp t).1 hf hc (gp.2 ne)
  obtain ⟨own,other⟩ := Placement.counts L d F
    (fun s => ⟨_,(hp s).2.count (hv s),rfl⟩) hits
  exact ⟨out,ho,hs,own,other,F.noTriple gp.1⟩

theorem ambient_sign (x y : P) (ne : x ≠ y)
    (hit : baseMap a.lift x = baseMap a.lift y)
    (T : E R.M.dim →L[ℝ] E R.M.dim)
    (hx : derivative c.lift x = T.comp (derivative a.lift x))
    (hy : derivative c.lift y = T.comp (derivative a.lift y))
    (hn : ∀ i, c.N i x = T (a.N i x)) :
    orientedSign h R.o S.u a.lift a.lift x y = orientedSign h R.o S.u c.lift c.lift x y := by
  have hc : columns (fun i => c.N i x) = T.comp (columns (fun i => a.N i x)) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,columns_apply,columns_apply,map_sum]
    simp only [hn,map_smul]
  have nz := frame_det c x
  rw [hx,hc,post_det] at nz
  have nt := (mul_ne_zero_iff.mp nz).1
  have oc := c.oriented x
  change _ * sign (block h (derivative c.lift x) (columns (fun i => c.N i x))).det = 1 at oc
  rw [hx,hc,post_det,sign_mul nt (frame_det a x)] at oc
  have oa := a.oriented x
  change _ * sign (block h (derivative a.lift x) (columns (fun i => a.N i x))).det = 1 at oa
  have eq : chartSign R.o (baseMap a.lift x) =
      chartSign R.o (baseMap c.lift x) * sign (mat T).det := by
    linear_combination (chartSign R.o (baseMap c.lift x) * sign (mat T).det) * oa -
      chartSign R.o (baseMap a.lift x) * oc
  unfold orientedSign
  rw [hx,hy,post_det,sign_mul nt (a.transverse x y ne hit),eq]
  ring

/-- A deck-equivariant injection with a common linear action on the two
tangent planes and the normal frame preserves the ordered double data. -/
theorem ambient_doubles (F : Total b → Total b) (inj : Function.Injective F)
    (deck : ∀ g p, F (prepend g p) = prepend g (F p))
    (lift : ∀ x, c.lift x = F (a.lift x))
    (T : R.M → E R.M.dim →L[ℝ] E R.M.dim)
    (der : ∀ x, derivative c.lift x = (T (baseMap a.lift x)).comp (derivative a.lift x))
    (frame : ∀ i x, c.N i x = T (baseMap a.lift x) (a.N i x)) : SameDoubles a c := by
  have forward (x y : P) (g : Pi1 R.M b) (hg : prepend g (a.lift y) = a.lift x) :
      prepend g (c.lift y) = c.lift x := by rw [lift,lift,← deck,hg]
  constructor
  · intro x y
    constructor
    · intro e
      have ht := forward x y _ (labelOf_spec _ _ e)
      exact (congrArg down ht).symm
    · intro e
      have ht := labelOf_spec (c.lift x) (c.lift y) e
      rw [lift,lift,← deck] at ht
      exact (congrArg down (inj ht)).symm
  · intro x y ne hit
    exact ⟨forward x y,ambient_sign x y ne hit _ (der x)
      (by rw [der,hit]) (fun i => frame i x)⟩

end Regions

section LocalTranslation
open MeasureTheory Metric

/-- In a common ambient chart, one arbitrarily small translation suffices
for countably many pairs of parametrized patches. Constant patches can
also be included, to avoid prescribed points in positive dimension. -/
theorem regular_translation {k d : ℕ} (U : E d ≃L[ℝ] E k × E k)
    {I : Type} [Countable I] (f g : I → E k → E d)
    (A B : I → E k → E k →L[ℝ] E d) (s t : I → Set (E k))
    (hf : ∀ i x, x ∈ s i → HasFDerivAt (f i) (A i x) x)
    (hg : ∀ i y, y ∈ t i → HasFDerivAt (g i) (B i y) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E d, ‖v‖ < ε ∧ ∀ i x y, x ∈ s i → y ∈ t i → f i x = g i y + v →
      Function.Bijective (fun w : E k × E k => A i x w.1 - B i y w.2) := by
  let H := fun i (z : E d) => f i (U z).1 - g i (U z).2
  let L := (ContinuousLinearMap.fst ℝ (E k) (E k)).comp U.toContinuousLinearMap
  let R := (ContinuousLinearMap.snd ℝ (E k) (E k)).comp U.toContinuousLinearMap
  let D := fun i (z : E d) => (A i (U z).1).comp L - (B i (U z).2).comp R
  let C := fun i => {z : E d | (U z).1 ∈ s i ∧ (U z).2 ∈ t i ∧ (D i z).det = 0}
  have null (i) : volume (H i '' C i) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := D i)
    · intro z hz
      exact (((hf i _ hz.1).comp z L.hasFDerivAt).sub
        ((hg i _ hz.2.1).comp z R.hasFDerivAt)).hasFDerivWithinAt
    · exact fun z hz => hz.2.2
  have avoid : ∀ᵐ v ∂(volume : Measure (E d)), v ∉ ⋃ i, H i '' C i :=
    ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact measure_iUnion_null null)
  obtain ⟨v,hv,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos (volume : Measure (E d)) (0 : E d) hε).ne' (ae_restrict_of_ae avoid)
  refine ⟨v,by simpa using hv,?_⟩
  intro i x y hx hy he
  let z := U.symm (x,y)
  have uz : U z = (x,y) := U.apply_symm_apply _
  have det : (D i z).det ≠ 0 := by
    intro h
    apply good
    refine Set.mem_iUnion.mpr ⟨i,z,⟨by rwa [uz],by rwa [uz],h⟩,?_⟩
    simp [H,uz,he]
  have bij : Function.Bijective (D i z) :=
    ((D i z).toContinuousLinearEquivOfDetNeZero det).bijective
  have eq : (fun w : E k × E k => A i x w.1 - B i y w.2) = (D i z) ∘ U.symm := by
    funext w
    change _ = A i (U z).1 (U (U.symm w)).1 - B i (U z).2 (U (U.symm w)).2
    rw [uz,U.apply_symm_apply]
  rw [eq]
  exact bij.comp U.symm.bijective

end LocalTranslation

section Displacement
open scoped Manifold ContDiff Topology
open Filter MeasureTheory MultiJet JointTopology.DJetTest
open private coincidence_local from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet

variable {M : Space}

/-- The tangent planes of the two maps span the ambient tangent space at
each coincidence. A constant map can be used to test point avoidance. -/
def Spanning (P M : Space) (f g : P → M) : Prop :=
  ∀ x y, f x = g y → ∀ w : E M.dim, ∃ u v : E P.dim,
    @id (E M.dim) (mfderiv P.model M.model f x u) -
    @id (E M.dim) (mfderiv P.model M.model g y v) = w

def Bad (P M : Space) (D : Motion M) (f g : P → M) : Set (D.V × (P × P)) :=
  {z | (z.1,f z.2.1) ∈ interior {w | D.Regular w} ∧
    D.move (z.1,f z.2.1) = g z.2.2 ∧ ¬ ∀ w : E M.dim, ∃ u v : E P.dim,
      @id (E M.dim) (mfderiv P.model M.model (fun x => D.move (z.1,f x)) z.2.1 u) -
      @id (E M.dim) (mfderiv P.model M.model g z.2.2 v) = w}

theorem bad_null (hp : ClosedSpace P) (D : Motion M) (f g : P → M)
    (hf : GEO12.Smooth P M f) (hg : GEO12.Smooth P M g) :
    volume ((coord D.V ∘ Prod.fst) '' Bad P M D f g) = 0 := by
  apply exceptional_null
  rintro ⟨p,x,y⟩ hz
  let I := P.model.prod P.model
  let J := 𝓘(ℝ,D.V).prod I
  let F := fun z : D.V × (P × P) => (z.1,f z.2.1)
  have dF : ContMDiff J (𝓘(ℝ,D.V).prod M.model) ∞ F :=
    contMDiff_fst.prodMk (hf.comp (contMDiff_fst.comp contMDiff_snd))
  have hi (x : P) : x ∈ P.model.interior P := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ P.model.boundary P
    simp [hp.2]
  have hx : (x,y) ∈ I.interior (P × P) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨hi x,hi y⟩
  have near : ∀ᶠ z in 𝓝 (p,x,y), D.Regular (F z) :=
    (dF.continuous.tendsto (p,x,y)).eventually (mem_interior_iff_mem_nhds.mp hz.1)
  apply coincidence_local I (D.move ∘ F) (g ∘ Prod.snd) _ p (x,y) hx hz.2.1
    (near.mono fun z h => h.1.comp z (dF z)) (hg.comp contMDiff_snd)
    (Motion.vertical near.self_of_nhds)
  filter_upwards [near] with z h
  intro hb
  refine ⟨hb.2.1,fun sur => hb.2.2 ?_⟩
  intro w
  obtain ⟨v,hv⟩ := sur w
  let m := fun x => D.move (z.1,f x)
  have dm : MDifferentiableAt P.model M.model m z.2.1 :=
    (h.1.mdifferentiableAt (by simp)).comp z.2.1
      (mdifferentiableAt_const.prodMk ((hf _).mdifferentiableAt (by simp)))
  have dx : ContMDiff I P.model ∞ (@Prod.fst P P) := contMDiff_fst
  have dy : ContMDiff I P.model ∞ (@Prod.snd P P) := contMDiff_snd
  have e1 := mfderiv_comp z.2 dm ((dx _).mdifferentiableAt (by simp))
  have e2 := mfderiv_comp z.2 ((hg _).mdifferentiableAt (by simp))
    ((dy _).mdifferentiableAt (by simp))
  change @id (E M.dim) (mfderiv I M.model (m ∘ Prod.fst) z.2 v) -
    @id (E M.dim) (mfderiv I M.model (g ∘ Prod.snd) z.2 v) = w at hv
  rw [e1,e2] at hv
  exact ⟨mfderiv I P.model Prod.fst z.2 v,mfderiv I P.model Prod.snd z.2 v,hv⟩

theorem active_near (D : Motion M) {K : Set M} (hk : IsCompact K)
    (hi : K ⊆ M.model.interior M) (ha : ∀ y ∈ K, D.Active y) :
    ∀ᶠ p in 𝓝 (0 : D.V), ∀ y ∈ K, (p,y) ∈ interior {w | D.Regular w} := by
  have hr : interior {w | D.Regular w} ∈ 𝓝 (0 : D.V) ×ˢ 𝓝ˢ K := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
      (D.regular_near (hi hy) (ha y hy)))
  obtain ⟨U,hu,W,hw,sub⟩ := mem_prod_iff.mp hr
  exact mem_of_superset hu fun p hp y hy =>
    sub (show (p,y) ∈ U ×ˢ W from ⟨hp,subset_of_mem_nhdsSet hw hy⟩)

/-- Simultaneous general position by a small common ambient motion on
the first side. The second side stays fixed, even at old crossings. -/
theorem generic_motion (hp : ClosedSpace P) (D : Motion M) {K : Set M} (hk : IsCompact K)
    (hi : K ⊆ M.model.interior M) (ha : ∀ y ∈ K, D.Active y)
    {I : Type} [Countable I] (f g : I → P → M)
    (hf : ∀ i, GEO12.Smooth P M (f i)) (hg : ∀ i, GEO12.Smooth P M (g i))
    (ran : ∀ i, Set.range (f i) ⊆ K) :
    ∃ᶠ p in 𝓝 (0 : D.V), ∀ i, Spanning P M (fun x => D.move (p,f i x)) (g i) := by
  let N := ⋃ i, (coord D.V ∘ Prod.fst) '' Bad P M D (f i) (g i)
  have null : volume N = 0 :=
    measure_iUnion_null (fun i => bad_null hp D _ _ (hf i) (hg i))
  obtain ⟨v,hv⟩ := regular_ray (D := D.V) N null
  have tv : Tendsto (fun a : ℝ => a • v) (𝓝[>] 0) (𝓝 (0 : D.V)) := by
    have tc : Continuous (fun a : ℝ => a • v) := by fun_prop
    simpa only [zero_smul] using (tc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tv.frequently ?_
  refine (hv.and_eventually (tv.eventually (active_near D hk hi ha))).mono ?_
  rintro a ⟨hbad,hr⟩ i x y hit
  by_contra fail
  apply hbad
  exact Set.mem_iUnion.mpr ⟨i,(a • v,x,y),⟨hr _ (ran i ⟨x,rfl⟩),hit,fail⟩,rfl⟩

theorem spanning_det {k : ℕ} (h : k+k=M.dim)
    (A B : E k →L[ℝ] E M.dim)
    (sur : ∀ w : E M.dim, ∃ u v : E k, A u - B v = w) :
    (block h A B).det ≠ 0 := by
  let L := block h A B
  have onto : Function.Surjective L.mulVecLin := by
    intro w
    obtain ⟨u,v,rfl⟩ := sur w
    change A u - B v ∈ LinearMap.range L.mulVecLin
    have rep (x : E k) : ∑ i, x i • (Pi.single i 1 : E k) = x := by
      simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin k)).sum_repr x
    apply Submodule.sub_mem
    · rw [← rep u,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.castAdd k i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp [Matrix.col,L,block,finCongr]
    · rw [← rep v,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.natAdd k i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp only [Matrix.col,Matrix.transpose_apply,L,block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
  exact ((Matrix.isUnit_iff_isUnit_det L).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero

theorem Spanning.symm {f g : P → M} (hs : Spanning P M f g) : Spanning P M g f := by
  intro x y h w
  obtain ⟨u,v,e⟩ := hs y x h.symm (-w)
  exact ⟨v,u,by rw [← neg_sub,e,neg_neg]⟩

theorem Spanning.avoids {f : P → M} {y : M} (hs : Spanning P M f (fun _ => y))
    (dim : P.dim < M.dim) (x : P) : f x ≠ y := by
  intro he
  let L : E P.dim →L[ℝ] E M.dim := mfderiv P.model M.model f x
  have sur : Function.Surjective L.toLinearMap := by
    intro w
    obtain ⟨u,v,hv⟩ := hs x x he w
    rw [mfderiv_const] at hv
    change L u - 0 = w at hv
    exact ⟨u,by rwa [sub_zero] at hv⟩
  have le := LinearMap.finrank_le_finrank_of_surjective sur
  exact dim.not_ge (by simpa [E] using le)

theorem Spanning.transverse {a c : Sheet S R b h}
    (hs : Spanning P R.M (baseMap a.lift) (baseMap c.lift)) : TransversePair a c :=
  fun x y hit => spanning_det h _ _ (hs x y hit)

/-- A mixed triple must have two old branches or two new branches.
The two avoidance conditions rule out these possibilities separately. -/
theorem General.adjoin {I : Type} {p : I → Sheet S R b h} (hp : General p)
    (c : Sheet S R b h)
    (span : ∀ i, Spanning P R.M (baseMap c.lift) (baseMap (p i).lift))
    (old : ∀ i j x y z, baseMap c.lift x = baseMap (p i).lift y →
      baseMap c.lift x = baseMap (p j).lift z → (i,y) = (j,z))
    (new : ∀ i x y z, baseMap c.lift x = baseMap c.lift y →
      baseMap c.lift x = baseMap (p i).lift z → x = y) :
    General (fun i : Option I => i.elim c p) := by
  constructor
  · let u : P → Option I × P := fun x => (none,x)
    let v : I × P → Option I × P := fun z => (some z.1,z.2)
    rintro (_|i) (_|j) (_|k) x y z a b
    · exact (c.simple x y z a b).imp (congrArg u) (Or.imp (congrArg u) (congrArg u))
    · exact .inl (congrArg u (new k x y z a b))
    · exact .inr (.inl (congrArg u (new j x z y b a)))
    · exact .inr (.inr (congrArg v (old j k x y z a b)))
    · exact .inr (.inr (congrArg u (new i y z x (a.symm.trans b) a.symm)))
    · exact .inr (.inl (congrArg v (old i k y x z a.symm (a.symm.trans b))))
    · exact .inl (congrArg v (old i j z x y b.symm (b.symm.trans a)))
    · exact (hp.1 i j k x y z a b).imp (congrArg v) (Or.imp (congrArg v) (congrArg v))
  · rintro (_|i) (_|j) ne
    · exact False.elim (ne rfl)
    · exact (span j).transverse
    · exact (span i).symm.transverse
    · exact hp.2 (fun e => ne (congrArg some e))

/-- Use the same small ambient motion for the sheet and for every one
of its double values. On either side, `none` tests the whole sheet
and `some` tests a single branch of a multiple fibre. -/
theorem adjoin [ConnectedSpace R.M] : Adjoin S R b h := by
  intro I inst p hp a e g neg par
  let : CompactSpace P := S.closed.1
  let K := Set.range (baseMap e.lift)
  have hk : IsCompact K := isCompact_range e.immersed.1.continuous
  have hi : K ⊆ R.M.model.interior R.M := by
    rintro _ ⟨x,rfl⟩
    exact e.inside (Set.mem_range_self x)
  obtain ⟨D,active⟩ := Motion.of_compact hk hi
  let U := {r : P × P | r.1 ≠ r.2 ∧ baseMap e.lift r.1 = baseMap e.lift r.2}
  let W := {x : P | ∃ i j y, (i,x) ≠ (j,y) ∧ baseMap (p i).lift x = baseMap (p j).lift y}
  let : Fintype U := (Intersections.finiteDoubles e.lift S.closed e.immersed h e.transverse).fintype
  let : Fintype W := (FramedBands.finite_branches p hp.2).fintype
  let f : Option U × I × Option W → P → R.M :=
    fun r => r.1.elim (baseMap e.lift) (fun x _ => baseMap e.lift x.val.1)
  let l : Option U × I × Option W → P → R.M :=
    fun r => r.2.2.elim (baseMap (p r.2.1).lift) (fun y _ => baseMap (p r.2.1).lift y.val)
  have hf : ∀ r, GEO12.Smooth P R.M (f r) := by
    rintro ⟨(_|x),i,y⟩
    · exact e.immersed.1
    · exact contMDiff_const
  have hl : ∀ r, GEO12.Smooth P R.M (l r) := by
    rintro ⟨x,i,(_|y)⟩
    · exact (p i).immersed.1
    · exact contMDiff_const
  have ran : ∀ r, Set.range (f r) ⊆ K := by
    rintro ⟨(_|x),i,y⟩ _ ⟨z,rfl⟩
    · exact ⟨z,rfl⟩
    · exact ⟨x.val.1,rfl⟩
  have freq := generic_motion S.closed D hk hi active f l hf hl ran
  obtain ⟨v,tests,c,pc,move,coinc,label,T,der,frame⟩ :=
    (freq.and_eventually (FramedMotion.small par D.move D.zero D.smooth)).exists
  have dim : P.dim < R.M.dim := by have := S.pos; omega
  refine ⟨c,pc,⟨coinc,?_⟩,hp.adjoin c ?_ ?_ ?_⟩
  · intro x y ne hit
    exact ⟨fun t => label t x y,ambient_sign x y ne hit _ (der x)
      (by rw [der,hit]) (fun i => frame i x)⟩
  · intro i
    rw [show baseMap c.lift = fun x => D.move (v,baseMap e.lift x) from funext move]
    exact tests (none,i,none)
  · intro i j x y z xy xz
    by_contra ne
    have hy : y ∈ W := ⟨i,j,z,ne,xy.symm.trans xz⟩
    have hs : Spanning P R.M (fun w => D.move (v,baseMap e.lift w))
        (fun _ => baseMap (p i).lift y) := tests (none,i,some ⟨y,hy⟩)
    exact hs.avoids dim x ((move x).symm.trans xy)
  · intro i x y z xy xz
    by_contra ne
    have hu : (x,y) ∈ U := ⟨ne,(coinc x y).mpr xy⟩
    have hs : Spanning P R.M (fun _ => D.move (v,baseMap e.lift x))
        (baseMap (p i).lift) := tests (some ⟨(x,y),hu⟩,i,none)
    exact hs.symm.avoids dim z (xz.symm.trans (move x))

end Displacement

/-- Retained pieces carry both the lifted maps and their normal columns,
so their local parametrizations can be used in the sign comparison. -/
theorem joinFamily [ConnectedSpace R.M] : JoinFamily S R b h := by
  intro n q a ws p hp copies
  obtain ⟨out,bands,cores,U,j,kept,sep,before,after⟩ :=
    FramedBands.join R b P S h a ws p hp.1 hp.2 copies
  let piece : ∀ s, Piece (p s) (out s.1) := fun s =>
    ⟨U s,j s,(kept s).1,fun x hx => ((kept s).2 x hx).1,
      fun x hx => ((kept s).2 x hx).2.1,fun x hx => ((kept s).2 x hx).2.2⟩
  exact ⟨out,bands,cores,⟨⟨piece,sep,before,after⟩⟩⟩

/-- Realize all rows simultaneously, with the matrix determined before
choosing the rows. Only mutual crossings use homology invariance. -/
theorem realization : FramedSumSpec.realization := by
  apply realization_of_geometry
  intro X A m R inst b P S h
  exact ⟨adjoin,joinFamily⟩

/-- Realize any scalar, including zero, on a single given representative.
The computed class only uses the chosen ordering of its original doubles. -/
theorem scalar_realization [ConnectedSpace R.M] (a : Sheet S R b h)
    {d : Lambda (Pi1 R.M b)} (hd : DoubleCount a d) (r : Lambda (Pi1 R.M b)) :
    ∃ (w : Word b 1) (out : Fin 1 → Sheet S R b h),
      column w 0 = r ∧ Bands (fun _ => a) (fun _ => w) out ∧
      SumCore (fun _ => a.toCore) w (out 0).toCore ∧
      ∃ v, DoubleCount (out 0) v ∧ project P.dim v = project P.dim (bar r * d * r) := by
  obtain ⟨w,hw,eq⟩ := scalarWord (0 : Fin 1) r
  obtain ⟨L,diag,_,_,sums⟩ := realization R b P S h 1 (fun _ => a) (fun _ => d) (fun _ => hd)
  obtain ⟨out,bands,cores,counts,_⟩ := sums 1 (fun _ => w)
  obtain ⟨v,hv,ev⟩ := counts 0
  have value := scalar_doubles L (fun _ => d) P.dim diag 0 w hw
  rw [eq] at value
  exact ⟨w,out,eq,bands,cores 0,v,hv,ev.trans value⟩

end IndexGeometry.TOP08.FramedSum

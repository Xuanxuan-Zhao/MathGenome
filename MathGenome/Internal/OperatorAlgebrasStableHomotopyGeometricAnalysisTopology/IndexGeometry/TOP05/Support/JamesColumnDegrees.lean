import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnDegrees
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnStages

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000

namespace Degrees
abbrev rel (n d : ℕ) : Spaces.Objects := ⟨relativeStage n d,relativeCG n d⟩
abbrev sus (X : Spaces.Objects.{0}) : Spaces.Objects :=
  ⟨suspension X.val,suspension_isCGWH _ X.property⟩

/-- Comparison using level zero identity before the cofiber reflection. -/
def coneIso (n d : ℕ) : suspensionSpectrumOf (rel n d) ≅ B n d := by
  let a := suspensionSpectrumExtension (E := mappingCofiber (arrow n d).hom)
    (BasedMap.id (relativeStage n d))
  have ha : IsIso a := Triangles.free_iso _ (Triangles.invId _)
    (Triangles.cone_iso (X := stageObj n (d+1)) (Y := stageObj n d) (stepMap n d))
  exact Triangles.liftIso (a ≫ StableConesSpec.reflection (arrow n d))
    (IsIso.comp_isIso' ha (StableCones.reflectionIso (arrow n d)))

def sigmaIso (X : Spaces.Objects.{0}) :
    suspensionSpectrumOf (sus X) ≅ convenientSuspension (suspensionSpectrumOf X) :=
  Triangles.liftIso (suspensionSpectrumExtension
    (E := suspendedSpectrum (suspensionSpectrum X.val)) (BasedMap.id (suspension X.val)))
    (Triangles.free_iso _ (Triangles.invId _) (Triangles.swap_iso X.val))

def sigmaW (X : Spaces.Objects.{0}) :
    L.obj (suspensionSpectrumOf (sus X)) ≅ T.functor.obj (L.obj (suspensionSpectrumOf X)) :=
  L.mapIso (sigmaIso X) ≪≫ shiftIso.app (suspensionSpectrumOf X)

lemma sigmaW_naturality {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :
    fmap (X := sus X) (Y := sus Y) (suspMap f) ≫ (sigmaW Y).hom =
      (sigmaW X).hom ≫ T.functor.map (fmap (X := X) (Y := Y) f) := by
  have sq : freeMap (X := sus X) (Y := sus Y) (suspMap f) ≫ (sigmaIso Y).hom =
      (sigmaIso X).hom ≫ convenientSuspendedMap (freeMap (X := X) (Y := Y) f) := by
    apply ObjectProperty.hom_ext
    exact Triangles.free_ext (fun _ => rfl)
  change L.map _ ≫ L.map _ ≫ shiftIso.hom.app _ =
    (L.map _ ≫ shiftIso.hom.app _) ≫ _
  erw [← Category.assoc,← Functor.map_comp,sq,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun g => L.map (sigmaIso X).hom ≫ g)
    (shiftIso.hom.naturality (freeMap (X := X) (Y := Y) f))

def delta (n d : ℕ) : BasedMap (relativeStage n d) (suspension (relativeStage n (d+1))) :=
  (suspMap (coneInclusion (stepMap n (d+1)))).comp (Cofiber.boundary (stepMap n d))

def changeCell (n d : ℕ) : W (relativeStage n d) (relativeCG n d) ≅ V n d :=
  L.mapIso (coneIso n d)

lemma boundary_square (n d : ℕ) :
    (changeCell n d).hom ≫ attaching n d =
    fmap (X := rel n d) (Y := sus (rel n (d+1))) (delta n d) ≫
      (sigmaW (rel n (d+1))).hom ≫ T.functor.map (changeCell n (d+1)).hom := by
  let j := coneInclusion (stepMap n (d+1))
  let p := Cofiber.boundary (stepMap n d)
  have inc : freeMap (X := stageObj n (d+1)) (Y := rel n (d+1)) j ≫
      (coneIso n (d+1)).hom = convenientCofiberInclusion (arrow n (d+1)) := by
    apply ObjectProperty.hom_ext
    exact Triangles.free_ext (fun _ => rfl)
  have bd : (coneIso n d).hom ≫ convenientBoundary (arrow n d) =
      freeMap (X := rel n d) (Y := sus (stageObj n (d+1))) p ≫
        (sigmaIso (stageObj n (d+1))).hom := by
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext
    intro z
    induction z using Quot.ind with
    | _ w => rcases w with y|⟨t,x⟩ <;> rfl
  erw [show delta n d = (suspMap j).comp p from rfl,
    fmapComp (A := rel n d) (X := sus (stageObj n (d+1))) (Y := sus (rel n (d+1))),
    Category.assoc,← Category.assoc (fmap (X := sus (stageObj n (d+1))) (Y := sus (rel n (d+1))) (suspMap j)),sigmaW_naturality (X := stageObj n (d+1))
      (Y := rel n (d+1)) j, Category.assoc,← Functor.map_comp]
  simp only [attaching,changeCell,Functor.mapIso_hom,fmap,← Functor.map_comp,inc]
  erw [← Category.assoc,← Functor.map_comp,bd,Functor.map_comp]
  erw [Category.assoc,← Category.assoc (L.map (sigmaIso _).hom)]
  rfl

open scoped unitInterval
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
attribute [local instance] freeFintype
variable {n d : ℕ}

/-- Relative boundary evaluated on the compact normal and label model. -/
def onModel (n d : ℕ) := (delta n d).comp (comparisonMap n d)

lemma inner_collapses (b : Blocks n d) (x : b.Normal) (y : Box n)
    (t : I) (hx : Admissible 0 x) (hy : Admissible t (centered y)) :
    onModel n d (draw b x y 0 t hx hy) = (suspension (relativeStage n (d+1))).point := by
  unfold draw drawRow
  split <;> simp only [dite_true] <;> exact (suspMap (coneInclusion (stepMap n (d+1)))).point_eq

def onSphere (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) :
    stage n (d+1) :=
  ⟨(chartHomeo n d ⟨b,b.slice x y⟩).val.val, by
    apply (chart_punctured b (b.slice x y)).mpr
    rw [b.normal_slice]
    exact norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)⟩

lemma outer_disk (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) (s : I) :
    onModel n d (draw b x y s 0 ⟨hx.le,fun _ => hx⟩ ⟨centered_bound _,by simp⟩) =
      suspMk _ s (coneInclusion (stepMap n (d+1))
        (coneInclusion (stageInclusion n (d+1)) (.inl (onSphere b x hx y)))) := by
  let z : Cell b true false := (⟨x,hx.le,fun _ => hx⟩,⟨y,by simp [labelPart]⟩)
  unfold draw
  rw [dite_eq_left rfl,drawRow_cyl b z.1 s z.2]
  apply congrArg (fun v : stage n (d+1) => suspMk _ s (coneInclusion (stepMap n (d+1))
    (coneInclusion (stageInclusion n (d+1)) (.inl v)))) (a₁ :=
      dropStage n d (Excision.forget _ _ ((outerCorner n d).placeAll ⟨b,z⟩)))
  apply Subtype.ext
  exact congrArg (fun v : tubes n d => v.val.val) ((outerCorner n d).placeAll_val b z)

def onWall (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : labelPart n true) :
    StageWall n (d+1) :=
  ⟨onSphere b x hx y.val,(chart_wall b (b.slice x y.val)).mpr (y.property rfl)⟩

lemma outer_wall (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1)
    (y : labelPart n true) (s t : I) :
    onModel n d (draw b x y.val s t ⟨hx.le,fun _ => hx⟩
      ⟨centered_bound _,fun _ => (centered_edge _).mpr (y.property rfl)⟩) =
      suspMk _ s (coneInclusion (stepMap n (d+1))
        (coneCylinder (stageInclusion n (d+1)) (t,.inl (onWall b x hx y)))) := by
  let z : Cell b true true := (⟨x,hx.le,fun _ => hx⟩,y)
  erw [draw_cyl b x s ⟨hx.le,fun _ => hx⟩ y t,drawRow_cyl b z.1 s z.2]
  apply congrArg (fun v : StageWall n (d+1) => suspMk _ s (coneInclusion (stepMap n (d+1))
    (coneCylinder (stageInclusion n (d+1)) (t,.inl v)))) (a₁ :=
      dropWall n d (Excision.forget _ _ ((edgeCorner n d).placeAll ⟨b,z⟩)))
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : tubes n d => v.val.val) ((edgeCorner n d).placeAll_val b z)

section
variable (b : Blocks n d) (x : b.Normal)

lemma abscissa (i j : Fin n) :
    (b.point x i).1 = (b.point x j).1 ↔
      b.col i = b.col j ∧ b.offset x i = b.offset x j := by
  have lt {i j : Fin n} (e : b.col i < b.col j) :
      (b.point x i).1 < (b.point x j).1 := by
    simpa only [sub_self,sub_pos] using b.point_gap x i i i j rfl e
  rcases lt_trichotomy (b.col i) (b.col j) with e|e|e
  · simp [(lt e).ne,e.ne]
  · simp [Blocks.point,e]
  · simp [(lt e).ne',e.ne']

/-- All nonanchor abscissae away from their block centers coincide
precisely when no second extra column can be exhibited. -/
def singleSplit : Prop :=
  ∀ i j, b.offset x i ≠ 0 → b.offset x j ≠ 0 →
    b.col i = b.col j ∧ b.offset x i = b.offset x j

lemma next_stratum (hx : ‖x‖ = 1) (y : Box n) :
    (onSphere b x hx y).val ∉ stage n (d+2) ↔ singleSplit b x := by
  classical
  let f := fun i => (b.point x i).1
  change (¬ ∃ a : Fin (d+2) → Fin n, Function.Injective (f ∘ a)) ↔ _
  constructor
  · intro h i j hi hj
    apply (abscissa b x i j).mp
    by_contra ne
    apply h
    let a : Fin (d+2) → Fin n := Fin.cons i (Fin.cons j b.anchor)
    refine ⟨a,?_⟩
    have ea : f ∘ a = Fin.cons (f i) (Fin.cons (f j) (f ∘ b.anchor)) := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> simp [a]
    rw [ea,Fin.cons_injective_iff,Fin.cons_injective_iff]
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,hk⟩
      cases k using Fin.cases with
      | zero => exact ne hk.symm
      | succ k =>
        apply hi
        exact ((abscissa b x i (b.anchor k)).mp (by simpa using hk.symm)).2.trans
          (b.offset_anchor x k)
    · rintro ⟨k,hk⟩
      exact hj (((abscissa b x j (b.anchor k)).mp hk.symm).2.trans (b.offset_anchor x k))
    · intro k l eq
      simpa using ((abscissa b x (b.anchor k) (b.anchor l)).mp eq).1
  · rintro h ⟨a,ha⟩
    let g (i : Fin n) : Option (Fin d) := if b.offset x i = 0 then some (b.col i) else none
    have inj : Function.Injective (g ∘ a) := by
      intro i j eq
      apply ha
      apply (abscissa b x _ _).mpr
      simp only [Function.comp_apply,g] at eq
      split_ifs at eq with hi hj hj
      · exact ⟨Option.some.inj eq,hi.trans hj.symm⟩
      · exact h _ _ hi hj
    have := Fintype.card_le_of_injective _ inj
    simp at this

end

def column (b : Blocks n d) (j : Fin d) := Finset.univ.filter fun i => b.col i = j

@[simp] lemma mem_column {b : Blocks n d} {j : Fin d} {i : Fin n} :
    i ∈ column b j ↔ b.col i = j := by simp [column]

structure Branch (b : Blocks n d) where
  j : Fin d
  left : Finset (Fin n)
  sub : left ⊆ column b j
  both : ∃ i k, i ∈ left ∧ k ∈ column b j ∧ k ∉ left

namespace Branch
variable {b : Blocks n d} (r : Branch b)

def ind (i : Fin n) : ℝ := if i ∈ r.left then 1 else 0
def vector : b.Normal := fun i => r.ind (b.anchor (b.col i)) - r.ind i

lemma offset (i : Fin n) :
    b.offset r.vector i = r.ind (b.anchor (b.col i)) - r.ind i := by
  by_cases h : i ∈ Set.range b.anchor
  · obtain ⟨j,rfl⟩ := h
    simp
  · exact b.offset_free r.vector ⟨i,h⟩

lemma outside {i : Fin n} (h : b.col i ≠ r.j) : b.offset r.vector i = 0 := by
  have a : i ∉ r.left := fun hi => h (mem_column.mp (r.sub hi))
  have c : b.anchor (b.col i) ∉ r.left :=
    fun hi => h (by simpa using mem_column.mp (r.sub hi))
  simp [r.offset,ind,a,c]

lemma gap {i k : Fin n} (hi : i ∈ r.left) (hk : k ∈ column b r.j) (hn : k ∉ r.left) :
    (b.point r.vector k).1 - (b.point r.vector i).1 = 1 := by
  simp only [Blocks.point,r.offset,mem_column.mp (r.sub hi),mem_column.mp hk]
  simp only [ind,ite_eq_left hi,ite_eq_right hn]
  ring

lemma unit : ‖r.vector‖ = 1 := by
  have le : ‖r.vector‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [vector,ind,Real.norm_eq_abs]
    split_ifs <;> norm_num
  rw [← le.not_lt_iff_eq]
  intro lt
  have van (i : Fin n) : b.offset r.vector i = 0 := by
    by_cases h : i ∈ Set.range b.anchor
    · obtain ⟨j,rfl⟩ := h
      simp
    let k : b.Free := ⟨i,h⟩
    have e := (pi_norm_lt_iff zero_lt_one).mp lt k
    change b.offset r.vector k.val = _
    rw [b.offset_free]
    simp only [vector,ind,Real.norm_eq_abs] at e ⊢
    split_ifs at * <;> norm_num at *
  obtain ⟨i,k,hi,hk,hn⟩ := r.both
  have := r.gap hi hk hn
  simp [Blocks.point,van,mem_column.mp (r.sub hi),mem_column.mp hk] at this

lemma split : singleSplit b r.vector := by
  intro i k hi hk
  have a : b.col i = r.j := Classical.byContradiction fun hn => hi (r.outside hn)
  have c : b.col k = r.j := Classical.byContradiction fun hn => hk (r.outside hn)
  refine ⟨a.trans c.symm,?_⟩
  simp only [offset,a,c,ind] at hi hk ⊢
  split_ifs at * <;> norm_num at *

lemma reaches (y : Box n) :
    (onSphere b r.vector r.unit y).val ∉ stage n (d+2) :=
  (next_stratum _ _ _ _).mpr r.split

end Branch

variable {b : Blocks n d}

lemma extremal {x : b.Normal} (hx : ‖x‖ = 1) : ∃ i, x i = 1 ∨ x i = -1 := by
  have h : ¬ ‖x‖ < 1 := hx.not_lt
  rw [pi_norm_lt_iff zero_lt_one,not_forall] at h
  obtain ⟨i,hi⟩ := h
  have he := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mp hx.le i) (le_of_not_gt hi)
  rw [Real.norm_eq_abs] at he
  exact ⟨i,(abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he⟩

lemma branch_of_split (x : b.Normal) (hx : ‖x‖ = 1) (hs : singleSplit b x) :
    ∃ r : Branch b, r.vector = x := by
  classical
  obtain ⟨i,hi⟩ := extremal hx
  have hn : b.offset x i ≠ 0 := by rw [b.offset_free]; rcases hi with h|h <;> linarith
  let j := b.col i
  have dich (k : b.Free) : x k = 0 ∨ b.col k = j ∧ x k = x i := by
    by_cases h : x k = 0
    · exact Or.inl h
    right
    simpa [j] using hs k i (by simpa using h) hn
  rcases hi with hi|hi
  · let s := (column b j).filter (fun k => b.offset x k = 0)
    let r : Branch b := ⟨j,s,Finset.filter_subset _ _,b.anchor j,i,by simp [s],
      mem_column.mpr rfl,by simp [s,hi]⟩
    refine ⟨r,?_⟩
    funext k
    rcases dich k with h|⟨a,h⟩
    · simp [Branch.vector,Branch.ind,r,s,h]
    · simp [Branch.vector,Branch.ind,r,s,a,h,hi]
  · let s := (column b j).filter (fun k => b.offset x k ≠ 0)
    let r : Branch b := ⟨j,s,Finset.filter_subset _ _,i,b.anchor j,
      by simp [s,j,hi],by simp,by simp [s]⟩
    refine ⟨r,?_⟩
    funext k
    rcases dich k with h|⟨a,h⟩
    · simp [Branch.vector,Branch.ind,r,s,h]
    · simp [Branch.vector,Branch.ind,r,s,a,h,hi]

lemma Branch.recognize (r : Branch b) (i : Fin n) :
    i ∈ r.left ↔ ∃ k, b.col k = b.col i ∧
      (b.point r.vector i).1 < (b.point r.vector k).1 := by
  constructor
  · intro hi
    obtain ⟨_,k,_,hk,hn⟩ := r.both
    exact ⟨k,(mem_column.mp hk).trans (mem_column.mp (r.sub hi)).symm,
      sub_pos.mp ((r.gap hi hk hn).symm ▸ zero_lt_one : (0:ℝ) < _)⟩
  · rintro ⟨k,e,h⟩
    by_contra hn
    simp only [Blocks.point,r.offset,e,Branch.ind,ite_eq_right hn] at h
    split_ifs at h <;> linarith

lemma Branch.injective : Function.Injective (@Branch.vector n d b) := by
  intro r s e
  have h : r.left = s.left := by
    ext i
    rw [r.recognize,s.recognize,e]
  obtain ⟨i,_,hi,_⟩ := r.both
  have hj : r.j = s.j := (mem_column.mp (r.sub hi)).symm.trans
    (mem_column.mp (s.sub (h ▸ hi)))
  cases r
  cases s
  congr

theorem sphere_branches (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) :
    (onSphere b x hx y).val ∉ stage n (d+2) ↔ ∃! r : Branch b, r.vector = x := by
  rw [next_stratum]
  constructor
  · intro hs
    obtain ⟨r,e⟩ := branch_of_split x hx hs
    exact ⟨r,e,fun s f => Branch.injective (f.trans e.symm)⟩
  · rintro ⟨r,rfl,_⟩
    exact r.split

/-- The count is on the normal sphere of the actual stage, with the anchor
allowed on either side of the split. -/
def branchesOfSize (b : Blocks n d) (j : Fin d) (a : ℕ) :=
  {r : Branch b // r.j = j ∧ r.left.card = a}

lemma branch_count (j : Fin d) (a : ℕ) (ha : 0 < a) (hlt : a < b.size j) :
    Nat.card (branchesOfSize b j a) = Nat.choose (b.size j) a := by
  let f : branchesOfSize b j a → ↥((column b j).powersetCard a) := fun r =>
    ⟨r.val.left,Finset.mem_powersetCard.mpr ⟨fun _ hi => mem_column.mpr ((mem_column.mp (r.val.sub hi)).trans r.property.1),r.property.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨j₁,l₁,u₁,v₁⟩,e₁,h₁⟩ ⟨⟨j₂,l₂,u₂,v₂⟩,e₂,h₂⟩ e
      have eq : l₁ = l₂ := congrArg Subtype.val e
      change j₁ = j at e₁
      change j₂ = j at e₂
      subst j₁ j₂ l₂
      rfl
    · rintro ⟨l,hl⟩
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hl
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (card.symm ▸ ha : 0 < l.card)
      have ns : ¬ column b j ⊆ l := by
        intro h
        have le := Finset.card_le_card h
        change b.size j ≤ l.card at le
        omega
      obtain ⟨k,hk,hn⟩ := Finset.not_subset.mp ns
      exact ⟨⟨⟨j,l,sub,i,k,hi,hk,hn⟩,rfl,card⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
    Fintype.card_coe,Finset.card_powersetCard]
  rfl

abbrev compactW (n d : ℕ) := W (model n d) (modelCG n d)
def vertex (n d : ℕ) : compactW n d ≅ V n d :=
  relativeIso n d ≪≫ changeCell n d

def modelBoundary (n d : ℕ) : compactW n d ⟶ T.functor.obj (compactW n (d+1)) :=
  fmap (X := ⟨model n d,modelCG n d⟩) (Y := sus (rel n (d+1))) (onModel n d) ≫
  (sigmaW (rel n (d+1))).hom ≫ T.functor.map (relativeIso n (d+1)).inv

lemma model_square (n d : ℕ) :
    (vertex n d).hom ≫ attaching n d =
      modelBoundary n d ≫ T.functor.map (vertex n (d+1)).hom := by
  change ((relativeIso n d).hom ≫ (changeCell n d).hom) ≫ _ =
    _ ≫ T.functor.map ((relativeIso n (d+1)).hom ≫ (changeCell n (d+1)).hom)
  rw [Category.assoc,boundary_square,modelBoundary,onModel,
    fmapComp (A := ⟨model n d,modelCG n d⟩) (X := rel n d) (Y := sus (rel n (d+1)))]
  simp only [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_assoc]
  rw [L.map_comp,Category.assoc]
  rfl

section
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
local instance (n d : ℕ) : Fintype (WordsAt n d) := Fintype.ofFinite _

/-- Reconstruct a map from components in a finite coproduct. -/
lemma reconstruct {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}
    {J : Type} [Fintype J] (i : J → (Y ⟶ Z)) (h : IsColimit (Cofan.mk Z i))
    (g : X ⟶ Z) (t : X ⟶ Y) (m : J → ℤ)
    (e : ∀ j, g ≫ (Bicone.ofColimitCocone h).π j = m j • t) :
    g = ∑ j, m j • (t ≫ i j) := by
  classical
  have tot := Limits.IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit h)
  change ∑ j, (Bicone.ofColimitCocone h).π j ≫ i j = 𝟙 Z at tot
  calc
    g = g ≫ 𝟙 Z := (Category.comp_id _).symm
    _ = _ := by
      rw [← tot,Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Category.assoc,e,Preadditive.zsmul_comp]

variable (inc : ∀ d, WordsAt n d → (cellSphere n d ⟶ compactW n d))
    (colim : ∀ d, IsColimit (Cofan.mk _ (inc d)))

def projected (d : ℕ) (w : WordsAt n d) : T.functor.obj (compactW n d) ⟶
    T.functor.obj (cellSphere n d) :=
  (Bicone.ofColimitCocone (isColimitCofanMkObjOfIsColimit T.functor
    (fun _ : WordsAt n d => cellSphere n d) (inc d) (colim d))).π w

lemma of_components (t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (h : ∀ d, d < n → ∀ (v : WordsAt n d) (w : WordsAt n (d+1)),
      (inc d v ≫ modelBoundary n d) ≫ projected inc colim (d+1) w =
        mult v.val w.val • (t d).hom) : StableIncidence n := by
  refine ⟨fun d v => inc d v ≫ (vertex n d).hom,?_,t,?_⟩
  · intro d
    have e := transportColimit (inc d) (colim d)
      (fun _ => Iso.refl (cellSphere n d)) (vertex n d)
    simp only [Iso.refl_hom,Category.id_comp] at e
    exact ⟨e⟩
  · intro d hd v
    have k := reconstruct (fun w => T.functor.map (inc (d+1) w))
      (isColimitCofanMkObjOfIsColimit T.functor (fun _ : WordsAt n (d+1) => cellSphere n (d+1))
        (inc (d+1)) (colim (d+1))) (inc d v ≫ modelBoundary n d)
      (t d).hom (fun w => mult v.val w.val) (h d hd v)
    erw [Category.assoc,model_square,← Category.assoc,k,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    rw [Preadditive.zsmul_comp,Category.assoc,Functor.map_comp]

end

/-- The refined chart around a branch uses a single permutation for
horizontal coordinates, heights and labels. -/
structure Refinement (r : Branch b) where
  c : Blocks n (d+1)
  perm : Equiv.Perm (Fin n)
  atCenter : ∀ y, relabel perm (b.slice r.vector y).val ∈ tube c

namespace Refinement
variable {r : Branch b}

theorem exists_chart (r : Branch b) : Nonempty (Refinement r) := by
  let y : Box n := fun _ => 0
  obtain ⟨c,s,h⟩ := sorted_chart (d := d+1) (b.slice r.vector y).val
    (onSphere b r.vector r.unit y).property (r.reaches y)
  exact ⟨⟨c,s,fun _ => h⟩⟩

variable (R : Refinement r)

theorem nearby (y : Box n) :
    ∀ᶠ p : b.Normal × Box n in nhds (r.vector,y),
      relabel R.perm (b.slice p.1 p.2).val ∈ tube R.c :=
  ((relabel_cont R.perm).comp (continuous_subtype_val.comp b.slice_cont)).continuousAt
    ((tube_open R.c).mem_nhds (R.atCenter y))

lemma refined_eq (i k : Fin n) :
    R.c.col i = R.c.col k ↔ b.col (R.perm i) = b.col (R.perm k) ∧
      b.offset r.vector (R.perm i) = b.offset r.vector (R.perm k) := by
  let y : Box n := fun _ => 0
  rw [← abscissa]
  constructor
  · apply (core_iff (R.atCenter y)).mpr
    have e := (proj_eq (b.slice r.vector y).val _).mpr ⟨R.perm,rfl⟩
    rw [← e]
    exact r.reaches y
  · intro h
    rcases lt_trichotomy (R.c.col i) (R.c.col k) with e|e|e
    · exact False.elim ((tube_order (R.atCenter y) e).ne h)
    · exact e
    · exact False.elim ((tube_order (R.atCenter y) e).ne h.symm)

def coord (b : Blocks n d) (i : Fin n) : b.Normal →ₗ[ℝ] ℝ where
  toFun x := b.offset x i
  map_add' x y := by unfold Blocks.offset; split <;> simp
  map_smul' a x := by unfold Blocks.offset; split <;> simp

def transverse : b.Normal →ₗ[ℝ] R.c.Normal :=
  LinearMap.pi fun i => coord b (R.perm i) -
    coord b (R.perm (R.c.anchor (R.c.col i)))

lemma actual_normal (x : b.Normal) (y : Box n)
    (h : relabel R.perm (b.slice x y).val ∈ tube R.c) :
    R.c.normal ⟨_,h⟩ = R.transverse x := by
  funext i
  have e := ((R.refined_eq i (R.c.anchor (R.c.col i))).mp (by simp)).1
  change (b.point x (R.perm i)).1 - (b.point x (R.perm (R.c.anchor (R.c.col i)))).1 =
    b.offset x (R.perm i) - b.offset x (R.perm (R.c.anchor (R.c.col i)))
  simp [Blocks.point,e]

lemma actual_labels (x : b.Normal) (y : Box n) :
    centered (relabel R.perm (b.slice x y).val).2 = centered y ∘ R.perm := rfl

lemma center_zero : R.transverse r.vector = 0 := by
  funext i
  exact sub_eq_zero.mpr (((R.refined_eq i (R.c.anchor (R.c.col i))).mp (by simp)).2)

lemma constant_on_fiber {x : b.Normal} (hx : R.transverse x = 0)
    (i k : Fin n) (h : b.col i = b.col k) (e : b.offset r.vector i = b.offset r.vector k) :
    b.offset x i = b.offset x k := by
  have lift (l : Fin n) : b.offset x (R.perm l) =
      b.offset x (R.perm (R.c.anchor (R.c.col l))) := by
    by_cases hl : l ∈ Set.range R.c.anchor
    · obtain ⟨j,rfl⟩ := hl
      simp
    · exact sub_eq_zero.mp (congrFun hx ⟨l,hl⟩)
  obtain ⟨a,rfl⟩ := R.perm.surjective i
  obtain ⟨u,rfl⟩ := R.perm.surjective k
  rw [lift a,lift u,(R.refined_eq a u).mpr ⟨h,e⟩]

def radialMap (i : b.Free) : b.Normal →ₗ[ℝ] ℝ × R.c.Normal :=
  (r.vector i • coord b i).prod R.transverse

lemma radial_injective (i : b.Free) (hi : r.vector i ≠ 0) :
    Function.Injective (R.radialMap i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have ht : R.transverse x = 0 := congrArg Prod.snd hx
  have a : r.vector i * b.offset x i = 0 := congrArg Prod.fst hx
  have hxi := (mul_eq_zero.mp a).resolve_left hi
  funext k
  rw [← b.offset_free x k]
  by_cases hk : b.offset r.vector k = 0
  · exact (R.constant_on_fiber ht k (b.anchor (b.col k)) (by simp)
      (by simp [hk])).trans (b.offset_anchor x _)
  · have e := r.split k i hk (by simpa using hi)
    exact (R.constant_on_fiber ht k i e.1 e.2).trans hxi

def radialEquiv (i : b.Free) (hi : r.vector i ≠ 0) :
    b.Normal ≃ₗ[ℝ] ℝ × R.c.Normal := by
  apply LinearMap.linearEquivOfInjective (R.radialMap i) (R.radial_injective i hi)
  have le := Fintype.card_le_of_surjective _ R.c.onto
  rw [Fintype.card_fin,Fintype.card_fin] at le
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_pi,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,b.free_card,R.c.free_card]
  omega
end Refinement

namespace Branch
variable (r : Branch b)

/-- The new left column has index j and the new right column has index j+1. -/
def rank (i : Fin n) : Fin (d+1) :=
  if b.col i < r.j ∨ i ∈ r.left then (b.col i).castSucc else (b.col i).succ

lemma rank_onto : Function.Surjective r.rank := by
  intro k
  obtain ⟨i,l,hi,hl,hn⟩ := r.both
  rcases lt_trichotomy k.val r.j.val with h|h|h
  · let a : Fin d := ⟨k.val,by omega⟩
    refine ⟨b.anchor a,?_⟩
    simp [rank,show a < r.j from h]
    rfl
  · refine ⟨i,?_⟩
    simp [rank,hi,mem_column.mp (r.sub hi)]
    exact Fin.ext h.symm
  · by_cases he : k.val = r.j.val + 1
    · refine ⟨l,?_⟩
      simp [rank,hn,mem_column.mp hl]
      exact Fin.ext he.symm
    let a : Fin d := ⟨k.val-1,by omega⟩
    have ha : r.j < a := by change r.j.val < k.val-1; omega
    have hm : b.anchor a ∉ r.left := fun e => ha.ne' (by simpa using mem_column.mp (r.sub e))
    refine ⟨b.anchor a,?_⟩
    simp [rank,hm,ha.not_gt]
    apply Fin.ext
    simp [a]
    omega

lemma rank_strict {i k : Fin n} (e : b.col i < b.col k) : r.rank i < r.rank k := by
  have hk : k ∈ r.left → b.col k = r.j := fun h => mem_column.mp (r.sub h)
  unfold rank
  by_cases hm : k ∈ r.left
  · specialize hk hm
    rw [ite_eq_left (Or.inl (e.trans_eq hk)),ite_eq_left (Or.inr hm)]
    exact Fin.castSucc_lt_castSucc_iff.mpr e
  simp only [hm,or_false]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega

lemma rank_lt {i k : Fin n} (h : r.rank i < r.rank k) :
    (b.point r.vector i).1 < (b.point r.vector k).1 := by
  rcases lt_trichotomy (b.col i) (b.col k) with e|e|e
  · exact tube_order (b.slice r.vector (fun _ => 0)).property e
  · have p : i ∈ r.left ∧ k ∉ r.left := by
      unfold rank at h
      by_cases hi : i ∈ r.left <;> by_cases hk : k ∈ r.left <;> simp [hi,hk,e] at h ⊢
      all_goals split_ifs at h <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h <;> omega
    have hk := mem_column.mpr (e.symm.trans (mem_column.mp (r.sub p.1)))
    exact sub_pos.mp (by rw [r.gap p.1 hk p.2]; norm_num)
  · exact False.elim (h.not_gt (r.rank_strict e))

lemma rank_eq {i k : Fin n} (h : r.rank i = r.rank k) :
    (b.point r.vector i).1 = (b.point r.vector k).1 := by
  have e : b.col i = b.col k := by
    rcases lt_trichotomy (b.col i) (b.col k) with a|a|a
    · exact False.elim ((r.rank_strict a).ne h)
    · exact a
    · exact False.elim ((r.rank_strict a).ne h.symm)
  apply (abscissa b _ i k).mpr
  refine ⟨e,?_⟩
  by_cases hj : b.col i = r.j
  · simp only [rank,← e,hj,lt_self_iff_false,false_or] at h
    simp only [offset,e,ind]
    split_ifs at * <;> first | rfl | (simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at h; omega)
  · rw [r.outside hj,r.outside (e ▸ hj : b.col k ≠ r.j)]

end Branch

namespace Refinement
variable {r : Branch b} (R : Refinement r)

lemma columns : r.rank ∘ R.perm = R.c.col := by
  apply refinement (x := fun i => (b.point r.vector (R.perm i)).1)
    (r.rank_onto.comp R.perm.surjective) R.c.onto (fun _ _ h => r.rank_lt h)
    (fun _ _ h => tube_order (R.atCenter (fun _ => 0)) h)
  intro i k h
  exact (R.refined_eq i k).mpr ((abscissa _ _ _ _).mp (r.rank_eq h))

lemma size (k : Fin (d+1)) :
    R.c.size k = (Finset.univ.filter (fun i => r.rank i = k)).card := by
  unfold Blocks.size
  apply Finset.card_bij' (fun i _ => R.perm i) (fun i _ => R.perm.symm i)
  · intro i hi
    simpa [show r.rank (R.perm i) = R.c.col i from congrFun R.columns i] using hi
  · intro i hi
    simpa [← R.columns] using hi
  · intros; simp
  · intros; simp
end Refinement

namespace Refinement
variable {r : Branch b} (R : Refinement r)

lemma before (k : Fin d) (h : k < r.j) : R.c.size k.castSucc = b.size k := by
  rw [R.size]
  apply congrArg Finset.card
  ext i
  erw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  try simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Branch.rank
  split <;> simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]; omega

lemma after (k : Fin d) (h : r.j < k) : R.c.size k.succ = b.size k := by
  rw [R.size]
  apply congrArg Finset.card
  ext i
  have hi : i ∈ r.left → b.col i = r.j := fun e => mem_column.mp (r.sub e)
  erw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  try simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Branch.rank
  by_cases hm : i ∈ r.left
  · simp [hm,hi hm,Fin.ext_iff]; omega
  simp only [hm,or_false]
  split <;> simp [Fin.ext_iff]; omega

lemma left_size : R.c.size r.j.castSucc = r.left.card := by
  rw [R.size]
  apply congrArg Finset.card
  ext i
  have hi : i ∈ r.left → b.col i = r.j := fun e => mem_column.mp (r.sub e)
  erw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  unfold Branch.rank
  by_cases hm : i ∈ r.left
  · simp [hm,hi hm]
  simp only [hm,or_false]
  split <;> simp [Fin.ext_iff] <;> omega

lemma right_size : R.c.size r.j.succ = b.size r.j - r.left.card := by
  rw [R.size,← show (column b r.j).card = b.size r.j from rfl,
    ← Finset.card_sdiff_of_subset r.sub]
  apply congrArg Finset.card
  ext i
  have hi : i ∈ r.left → b.col i = r.j := fun e => mem_column.mp (r.sub e)
  erw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  simp only [Finset.mem_sdiff,mem_column]
  unfold Branch.rank
  by_cases hm : i ∈ r.left
  · simp [hm,hi hm,Fin.ext_iff]
  simp only [hm,or_false]
  split <;> simp [Fin.ext_iff]; omega
end Refinement

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] ℝ × F)

def hemi : Set E := {x | ‖x‖ = 1 ∧ 0 < (e x).1}

lemma nonzero_lift (y : F) : e.symm (1,y) ≠ 0 := by
  intro h
  have eq := congrArg e h
  simp at eq

/-- Central projection works on the sup norm sphere even when several
coordinates attain the maximum at once. -/
def hemiChart : hemi e ≃ₜ F where
  toFun x := (e x.val).1⁻¹ • (e x.val).2
  invFun y := ⟨‖e.symm (1,y)‖⁻¹ • e.symm (1,y),by
    have h := norm_pos_iff.mpr (nonzero_lift e y)
    constructor
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
    · simp [map_smul,inv_pos.mpr h]⟩
  left_inv x := by
    apply Subtype.ext
    have h := x.property.2
    have a : e.symm (1,(e x.val).1⁻¹ • (e x.val).2) = (e x.val).1⁻¹ • x.val := by
      apply e.injective
      rw [e.apply_symm_apply,map_smul]
      exact Prod.ext (inv_mul_cancel₀ h.ne').symm rfl
    change ‖e.symm _‖⁻¹ • e.symm _ = _
    rw [a,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),x.property.1,
      mul_one,inv_inv,smul_inv_smul₀ h.ne']
  right_inv y := by
    have h := norm_ne_zero_iff.mpr (nonzero_lift e y)
    simp [map_smul,smul_inv_smul₀ h]
  continuous_toFun := by
    have h := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ hemi e))
    exact (h.fst.inv₀ fun x => x.property.2.ne').smul h.snd
  continuous_invFun := by
    have h : Continuous (fun y : F => e.symm (1,y)) :=
      e.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((h.norm.inv₀ fun y => norm_ne_zero_iff.mpr (nonzero_lift e y)).smul h).subtype_mk _

end

namespace Refinement
variable {r : Branch b} (R : Refinement r)

lemma local_chart :
    ∃ e : b.Normal ≃L[ℝ] ℝ × R.c.Normal,
      e r.vector = (1,0) ∧ (∀ x, (e x).2 = R.transverse x) ∧
      ∀ (x : hemi e) (y : Box n)
        (h : relabel R.perm (b.slice x.val y).val ∈ tube R.c),
        R.c.normal ⟨_,h⟩ = (e x.val).1 • hemiChart e x := by
  obtain ⟨i,hi⟩ := extremal r.unit
  have hn : r.vector i ≠ 0 := by rcases hi with a|a <;> linarith
  let e := (R.radialEquiv i hn).toContinuousLinearEquiv
  refine ⟨e,Prod.ext ?_ R.center_zero,fun _ => rfl,?_⟩
  · change r.vector i * b.offset r.vector i = 1
    rw [b.offset_free]
    rcases hi with a|a <;> rw [a] <;> norm_num
  · intro x y h
    rw [R.actual_normal _ _ h]
    exact (smul_inv_smul₀ x.property.2.ne' (e x.val).2).symm
end Refinement

def sphereStep (n d : ℕ) : cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)) :=
  eqToIso (congrArg Connectivity.D
    (show (2:ℤ)*n-d = (2:ℤ)*n-(↑(d+1 : ℕ))+↑(1:ℕ) by omega)) ≪≫
    (shiftSphere ((2:ℤ)*n-(↑(d+1 : ℕ))) 1).symm

theorem incidence_one : StableIncidence 1 := by
  refine ⟨cellInclusion 1,fun d => ⟨cellColimit 1 d⟩,sphereStep 1,?_⟩
  intro d hd v
  have hv := v.property.2.2
  have e := List.length_eq_zero_iff.mp (hv.trans (by omega : d = 0))
  have f := v.property.2.1
  simp [e] at f

namespace Additivity
open private sphereZeroCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
abbrev zeroSphere : Spaces.Objects.{0} := ⟨_,basedCW_isCGWH sphereZeroCW⟩

def sphere : ℕ → Spaces.Objects.{0}
  | 0 => zeroSphere
  | m+1 => sus (sphere m)

abbrev Obj (X : Spaces.Objects.{0}) := L.obj (suspensionSpectrumOf X)
abbrev lift {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) : Obj X ⟶ Obj Y :=
  fmap (X := X) (Y := Y) f

structure Bouquet (J : Type) (X : Spaces.Objects.{0}) where
  space : Spaces.Objects.{0}
  inc : J → BasedMap X.val space.val
  colim : IsColimit (Cofan.mk _ fun j => lift (X := X) (Y := space) (inc j))
  fold : BasedMap space.val X.val
  proj : J → BasedMap space.val X.val
  fold_inc : ∀ j x, fold (inc j x) = x
  diag : ∀ j x, proj j (inc j x) = x
  off : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = X.val.point

variable {J : Type} {X Y : Spaces.Objects.{0}}

def base (J : Type) [Finite J] : Bouquet J zeroSphere := by
  classical
  let p (i j : J) : BasedMap zeroSphere.val zeroSphere.val :=
    if i = j then .id _ else .const _ _
  refine ⟨⟨dots J,planesCG J 0⟩,includeDot J,dotsColimit J,
    assemble (fun _ => BasedMap.id _),fun i => assemble (p i),?_,?_,?_⟩
  · intro j x
    exact congrArg (fun f : BasedMap _ zeroSphere.val => f x)
      (assemble_dot (fun _ => BasedMap.id _) j)
  · intro j x
    change ((assemble (p j)).comp (includeDot J j)) x = _
    rw [assemble_dot,show p j j = .id _ from ite_eq_left rfl]
    rfl
  · intro i j h x
    change ((assemble (p i)).comp (includeDot J j)) x = _
    rw [assemble_dot,show p i j = .const _ _ from ite_eq_right h]
    rfl

def Bouquet.suspend (B : Bouquet J X) : Bouquet J (sus X) := by
  refine ⟨sus B.space,fun j => suspMap (B.inc j),?_,suspMap B.fold,
    fun j => suspMap (B.proj j),?_,?_,?_⟩
  · let i (j : J) := lift (X := X) (Y := B.space) (B.inc j)
    have c := isColimitCofanMkObjOfIsColimit T.functor (fun _ => Obj X) i B.colim
    have a := transportColimit (fun j => T.functor.map (i j)) c
      (fun _ => sigmaW X) (sigmaW B.space).symm
    have e (j : J) : (sigmaW X).hom ≫ T.functor.map (i j) ≫ (sigmaW B.space).inv =
        lift (X := sus X) (Y := sus B.space) (suspMap (B.inc j)) := by
      rw [← Category.assoc]
      exact (Iso.comp_inv_eq _).mpr (sigmaW_naturality (X := X) (Y := B.space) _).symm
    simp only [Iso.symm_hom,e] at a
    exact a
  · intro j x
    induction x using Cofiber.susInd X.val with
    | h t z => exact congrArg (suspMk X.val t) (B.fold_inc j z)
  · intro j x
    induction x using Cofiber.susInd X.val with
    | h t z => exact congrArg (suspMk X.val t) (B.diag j z)
  · intro i j h x
    induction x using Cofiber.susInd X.val with
    | h t z => exact (congrArg (suspMk X.val t) (B.off i j h z)).trans (Cofiber.susPt _ _)

def wedge (J : Type) [Finite J] : ∀ m, Bouquet J (sphere m)
  | 0 => base J
  | m+1 => (wedge J m).suspend

local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

lemma zero_map : lift (X := X) (Y := Y) (.const _ _) = 0 := by
  let Z : Spaces.Objects := ⟨dots Empty,planesCG Empty 0⟩
  have e : lift (X := Z) (Y := Y) (.const _ _) = 0 :=
    (dotsColimit Empty).hom_ext (fun j => j.as.elim)
  have a := fmapComp (A := X) (X := Z) (Y := Y) (.const _ _) (.const _ _)
  unfold lift at e
  exact a.trans (by rw [e,comp_zero])

lemma Bouquet.fold_sum [Fintype J] (B : Bouquet J X) :
    lift (X := B.space) (Y := X) B.fold =
      ∑ j, lift (X := B.space) (Y := X) (B.proj j) := by
  classical
  apply B.colim.hom_ext
  rintro ⟨i⟩
  change lift (X := X) (Y := B.space) (B.inc i) ≫ _ =
    lift (X := X) (Y := B.space) (B.inc i) ≫ _
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [← fmapComp (A := X) (X := B.space) (Y := X),
      ← fmapComp (A := X) (X := B.space) (Y := X)]
    apply congrArg (lift (X := X) (Y := X))
    exact BasedMap.ext (fun x => (B.fold_inc i x).trans (B.diag i x).symm)
  · intro j _ h
    rw [← fmapComp (A := X) (X := B.space) (Y := X)]
    exact (congrArg (lift (X := X) (Y := X)) (BasedMap.ext (B.off j i h))).trans zero_map
  · simp

/-- Split a map into a finite family of pieces supported on disjoint
sets. No separation assumption on the closures of these sets is needed. -/
theorem disjoint_sum [Fintype J] (B : Bouquet J Y)
    (f : BasedMap X.val Y.val) (g : J → BasedMap X.val Y.val)
    (hg : ∀ x, (f x = Y.val.point ∧ ∀ j, g j x = Y.val.point) ∨
      ∃ i, f x = g i x ∧ ∀ j, j ≠ i → g j x = Y.val.point) :
    lift (X := X) (Y := Y) f = ∑ j, lift (X := X) (Y := Y) (g j) := by
  classical
  have ex (x : X.val) : ∃ w : B.space.val,
      B.fold w = f x ∧ (∀ j, B.proj j w = g j x) ∧
      (w = B.space.val.point ∧ (∀ j, B.inc j (g j x) = B.space.val.point) ∨
        ∃ i, w = B.inc i (g i x) ∧ ∀ j, j ≠ i → B.inc j (g j x) = B.space.val.point) := by
    rcases hg x with ⟨h,h'⟩|⟨i,h,h'⟩
    · exact ⟨_,B.fold.point_eq.trans h.symm,fun j => (B.proj j).point_eq.trans (h' j).symm,
        Or.inl ⟨rfl,fun j => by rw [h' j,(B.inc j).point_eq]⟩⟩
    · refine ⟨_,(B.fold_inc i _).trans h.symm,?_,Or.inr ⟨i,rfl,?_⟩⟩
      · intro j
        by_cases e : j = i
        · subst j; exact B.diag _ _
        · exact (B.off j i e _).trans (h' j e).symm
      · intro j e
        rw [h' j e,(B.inc j).point_eq]
  choose w fw pw hw using ex
  have wp : w X.val.point = B.space.val.point := by
    rcases hw X.val.point with h|⟨i,e,_⟩
    · exact h.1
    · rw [e,(g i).point_eq,(B.inc i).point_eq]
  have wc : Continuous w := by
    rw [continuous_iff_isClosed]
    intro S hs
    let P (j : J) := (fun x => B.inc j (g j x)) ⁻¹' S
    have hp (j : J) : IsClosed (P j) :=
      hs.preimage ((B.inc j).hom.continuous.comp (g j).hom.continuous)
    by_cases e : B.space.val.point ∈ S
    · have eq : w ⁻¹' S = ⋂ j, P j := by
        ext x
        rw [Set.mem_iInter]
        change w x ∈ S ↔ ∀ j, B.inc j (g j x) ∈ S
        rcases hw x with ⟨h,h'⟩|⟨i,h,h'⟩
        · simp [h,h',e]
        rw [h]
        refine ⟨fun a j => ?_,fun a => a i⟩
        by_cases k : j = i
        · subst j; exact a
        · rw [h' j k]; exact e
      exact eq.symm ▸ isClosed_iInter hp
    · have eq : w ⁻¹' S = ⋃ j, P j := by
        ext x
        rw [Set.mem_iUnion]
        change w x ∈ S ↔ ∃ j, B.inc j (g j x) ∈ S
        rcases hw x with ⟨h,h'⟩|⟨i,h,h'⟩
        · simp [h,h',e]
        rw [h]
        refine ⟨fun a => ⟨i,a⟩,?_⟩
        rintro ⟨j,a⟩
        by_cases k : j = i
        · subst j; exact a
        · rw [h' j k] at a; contradiction
      exact eq.symm ▸ isClosed_iUnion_of_finite hp
  let u : BasedMap X.val B.space.val := ⟨⟨w,wc⟩,wp⟩
  have fu : f = B.fold.comp u := (BasedMap.ext fw).symm
  have gu (j : J) : g j = (B.proj j).comp u := (BasedMap.ext (fun x => pw x j)).symm
  unfold lift
  rw [fu,fmapComp (A := X) (X := B.space) (Y := Y)]
  have h := B.fold_sum
  unfold lift at h
  rw [h,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [gu,fmapComp (A := X) (X := B.space) (Y := Y)]

theorem sphere_sum [Fintype J] (m : ℕ)
    (f : BasedMap X.val (sphere m).val) (g : J → BasedMap X.val (sphere m).val)
    (hg : ∀ x, (f x = (sphere m).val.point ∧ ∀ j, g j x = (sphere m).val.point) ∨
      ∃ i, f x = g i x ∧ ∀ j, j ≠ i → g j x = (sphere m).val.point) :
    lift (X := X) (Y := sphere m) f = ∑ j, lift (X := X) (Y := sphere m) (g j) :=
  disjoint_sum (X := X) (wedge J m) f g hg

end Additivity
end Degrees
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

namespace Counting

def merge (u : Fin (d+1) → ℕ) (j : Fin d) : Fin d → ℕ :=
  fun i => if i < j then u i.castSucc else if i = j then u i.castSucc + u i.succ else u i.succ

lemma merge_zero (u : Fin (d+2) → ℕ) :
    List.ofFn (merge u 0) =
      (u 0 + u 1) :: List.ofFn (fun i : Fin d => u i.succ.succ) := by
  rw [List.ofFn_succ]
  simp [merge]

lemma merge_succ (u : Fin (d+2) → ℕ) (j : Fin d) :
    List.ofFn (merge u j.succ) =
      u 0 :: List.ofFn (merge (fun i : Fin (d+1) => u i.succ) j) := by
  rw [List.ofFn_succ]
  simp [merge]
  rfl

lemma expansion (u : Fin (d+1) → ℕ) (f : Bar.Word → ℤ) :
    aux f (List.ofFn u) = ∑ j : Fin d,
      (-1 : ℤ)^j.val * ((Nat.choose (u j.castSucc + u j.succ) (u j.castSucc) : ℤ) *
        f (List.ofFn (merge u j))) := by
  induction d generalizing f with
  | zero => simp [List.ofFn_succ,aux]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,aux,Fin.sum_univ_succ,merge_zero]
    have step := ih (fun i => u i.succ) (fun z => f (u 0 :: z))
    rw [List.ofFn_succ] at step
    rw [step, sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp [-List.ofFn_succ,merge_succ,pow_succ]

variable {b : Blocks n d} {c : Blocks n (d+1)}

def refined (r : Branch b) : Blocks n (d+1) :=
  (Classical.choice (Refinement.exists_chart r)).c

lemma refined_eq (r : Branch b) :
    refined r = c ↔ merge c.size r.j = b.size ∧ r.left.card = c.size r.j.castSucc := by
  let R := Classical.choice (Refinement.exists_chart r)
  have e : merge R.c.size r.j = b.size := by
    funext k
    unfold merge
    split
    · exact R.before _ ‹_›
    split
    · subst k
      rw [R.left_size,R.right_size]
      exact Nat.add_sub_of_le (Finset.card_le_card r.sub)
    · exact R.after _ (by omega)
  change R.c = c ↔ _
  constructor
  · rintro rfl
    exact ⟨e,R.left_size.symm⟩
  · rintro ⟨h,hl⟩
    apply Blocks.word_injective
    apply Subtype.ext
    apply congrArg List.ofFn
    funext i
    have m := congrFun (e.trans h.symm)
    rcases lt_trichotomy i r.j.castSucc with l|l|l
    · let k : Fin d := ⟨i.val,by simp only [Fin.lt_def,Fin.val_castSucc] at l; omega⟩
      have hk : k < r.j := l
      have hk' : k.castSucc = i := rfl
      rw [← hk']
      simpa [merge,hk] using m k
    · rw [l,R.left_size,hl]
    · obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) l))
      have hk : r.j ≤ k := by simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at l; omega
      rcases hk.eq_or_lt with eq|lt
      · subst k
        have a := m r.j
        simp only [merge,lt_self_iff_false,ite_false,ite_true,R.left_size,hl] at a
        omega
      · simpa [merge,lt.not_gt,lt.ne'] using m k


abbrev Hits (b : Blocks n d) (c : Blocks n (d+1)) := {r : Branch b // refined r = c}

instance (b : Blocks n d) : Finite (Branch b) := by
  apply Finite.of_injective (fun r : Branch b => (r.j,r.left))
  rintro ⟨j,l,_,_⟩ ⟨k,m,_,_⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

abbrev AtIndex (b : Blocks n d) (c : Blocks n (d+1)) (j : Fin d) :=
  {r : Hits b c // r.val.j = j}

lemma fiber_count (j : Fin d) :
    Nat.card (AtIndex b c j) =
      if merge c.size j = b.size then
        Nat.choose (c.size j.castSucc + c.size j.succ) (c.size j.castSucc) else 0 := by
  split
  next h =>
    have e := congrFun h j
    simp [merge] at e
    let eq : AtIndex b c j ≃ branchesOfSize b j (c.size j.castSucc) := {
      toFun := fun r => ⟨r.val.val,r.property,
        ((refined_eq _).mp r.val.property).2.trans (congrArg (fun k : Fin d => c.size k.castSucc) r.property)⟩
      invFun := fun r => ⟨⟨r.val,(refined_eq _).mpr (by rw [r.property.1]; exact ⟨h,r.property.2⟩)⟩,
        r.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr eq,e]
    exact branch_count j _ (c.size_pos _) (by rw [← e]; exact Nat.lt_add_of_pos_right (c.size_pos _))
  next h =>
    have : IsEmpty (AtIndex b c j) := ⟨fun r => h (by
      have a := ((refined_eq _).mp r.val.property).1
      rw [r.property] at a
      exact a)⟩
    simp

theorem signed_count (b : Blocks n d) (c : Blocks n (d+1)) [Fintype (Hits b c)] :
    ∑ r : Hits b c, (-1 : ℤ)^r.val.j.val = mult b.word.val c.word.val := by
  classical
  unfold mult
  change _ = aux (fun u => if u = List.ofFn b.size then 1 else 0) (List.ofFn c.size)
  rw [expansion,← Fintype.sum_fiberwise (fun r : Hits b c => r.val.j)]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ r : AtIndex b c j, (-1 : ℤ)^r.val.val.j.val) = _
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)^j.val)
    (fun r _ => congrArg (fun k : Fin d => (-1 : ℤ)^k.val) r.property),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,fiber_count]
  by_cases h : merge c.size j = b.size <;> simp [List.ofFn_inj,h,mul_comm]

end Counting


open scoped OnePoint unitInterval
namespace Charts
open Additivity

abbrev Plane (m : ℕ) := Fin m → ℝ
abbrev P (m : ℕ) := compactified (Plane m)
abbrev Q (J : Type) (m : ℕ) := compactified (planes J m)

lemma susp_coord {E : Type} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    (s : Set.Ioo (0 : I) 1) (x : E) :
    suspHomeo E (suspMk (compactified E) s.val (OnePoint.some x)) =
      OnePoint.some (intervalHomeo s,x) := by
  let a : coreSet E := ⟨(s.val,OnePoint.some x),s.property,⟨x,rfl⟩⟩
  change (coreHomeo E).onePointCongr (collapseOutside (coreSet E) a.val) = _
  rw [inside_eq _ _ a.property]
  change OnePoint.some (coreHomeo E a) = _
  apply congrArg OnePoint.some
  refine Prod.ext rfl ?_
  let e := (OnePoint.isOpenEmbedding_coe (X := E)).isEmbedding.toHomeomorph
  exact e.symm_apply_apply x

def append (m : ℕ) : ℝ × Plane m ≃ₜ Plane (m+1) :=
  (Homeomorph.prodComm _ _).trans
    (((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm).trans
      (Fin.appendHomeomorph m 1))

structure Realization (J : Type) [Finite J] (m : ℕ) where
  single : (Additivity.sphere m).val ≃ₜ P m
  many : (wedge J m).space.val ≃ₜ Q J m
  single_pt : single (Additivity.sphere m).val.point = ∞
  many_pt : many (wedge J m).space.val.point = ∞
  include_eq : ∀ j x, many ((wedge J m).inc j (single.symm (OnePoint.some x))) =
    OnePoint.some (⟨j,x⟩ : planes J m)

def zeroHomeo : zeroSphere.val ≃ₜ P 0 := by
  let f : zeroSphere.val → P 0 := fun x : ULift.{0} Bool =>
    if x.down then OnePoint.some (0 : Plane 0) else ∞
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨_|_⟩ ⟨_|_⟩ eq
      · rfl
      · exact (OnePoint.infty_ne_coe (0 : Plane 0) eq).elim
      · exact (OnePoint.coe_ne_infty (0 : Plane 0) eq).elim
      · rfl
    · intro x
      cases x using OnePoint.rec with
      | infty => exact ⟨ULift.up false,rfl⟩
      | coe v => rw [Subsingleton.elim v 0]; exact ⟨ULift.up true,rfl⟩
  letI : CompactSpace zeroSphere.val := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  letI : T2Space (P 0) := inferInstanceAs (T2Space (OnePoint (Plane 0)))
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ h)
    (@continuous_of_discreteTopology (ULift.{0} Bool) _ _ _ _ _)

def zeroReal (J : Type) [Finite J] : Realization J 0 where
  single := zeroHomeo
  many := Homeomorph.refl _
  single_pt := rfl
  many_pt := rfl
  include_eq := by
    intro j x
    erw [Subsingleton.elim x 0,
      show zeroHomeo.symm (OnePoint.some (0 : Plane 0)) = ULift.up true from
        zeroHomeo.symm_apply_eq.mpr rfl]
    rfl

section
variable {A : BasedSpace.{0}} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space E] [LocallyCompactSpace E] (e : A ≃ₜ compactified E)
    (h : e A.point = ∞) (g : ℝ × E ≃ₜ F)

def raise : suspension A ≃ₜ compactified F :=
  (EMCellComparison.suspHomeo (X := A) (Y := compactified E) e h).trans
    ((suspHomeo E).trans g.onePointCongr)

lemma raise_pt : raise e h g (suspension A).point = ∞ := by
  let f : BasedMap A (compactified E) := ⟨⟨e,e.continuous⟩,h⟩
  change g.onePointCongr (suspHomeo E (suspMap f (suspension A).point)) = _
  rw [(suspMap f).point_eq,suspHomeo_point]
  rfl

lemma raise_coord (s : Set.Ioo (0 : I) 1) (a : A) (x : E) (hx : e a = OnePoint.some x) :
    raise e h g (suspMk A s.val a) = OnePoint.some (g (intervalHomeo s,x)) := by
  change g.onePointCongr (suspHomeo E (suspMk (compactified E) s.val (e a))) = _
  rw [hx,susp_coord]
  rfl
end

def nextReal {J : Type} [Finite J] {m : ℕ} (R : Realization J m) : Realization J (m+1) := by
  letI := planesLC J m
  refine ⟨raise R.single R.single_pt (append m),raise R.many R.many_pt (nextPlane J m),
    raise_pt _ _ _,raise_pt _ _ _,?_⟩
  intro j x
  obtain ⟨⟨t,v⟩,rfl⟩ := (append m).surjective x
  obtain ⟨s,rfl⟩ := intervalHomeo.surjective t
  erw [← raise_coord R.single R.single_pt (append m) s _ v (R.single.apply_symm_apply _),
    Homeomorph.symm_apply_apply]
  exact raise_coord R.many R.many_pt (nextPlane J m) s _ _ (R.include_eq j v)

def realize (J : Type) [Finite J] : ∀ m, Realization J m
  | 0 => zeroReal J
  | m+1 => nextReal (realize J m)

local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d

abbrev vectors (b : Blocks n d) := b.Normal × (Fin n → ℝ)
abbrev Frame (n d : ℕ) := ∀ b : Blocks n d, vectors b ≃ₜ Plane (2*n-d)

def pack (e : Frame n d) : Ambient n d ≃ₜ WordCells n d := by
  let f : Ambient n d → WordCells n d := Sigma.map (Blocks.wordEquiv n d) (fun b => e b)
  have h : IsHomeomorph f := IsHomeomorph.sigmaMap (Blocks.wordEquiv n d).bijective
    (X := fun b : Blocks n d => vectors b) (Y := fun _ : WordsAt n d => Plane (2*n-d))
    (g := fun b => (e b : _ → _)) (fun b => (e b).isHomeomorph)
  exact h.homeomorph f

abbrev family (n d : ℕ) := wedge (WordsAt n d) (2*n-d)
abbrev displayCells (n d : ℕ) := realize (WordsAt n d) (2*n-d)

def chart (e : Frame n d) : (family n d).space.val ≃ₜ model n d :=
  (displayCells n d).many.trans ((pack e).symm.onePointCongr.trans (relativeCells n d).symm)

lemma chart_pt (e : Frame n d) : chart e (family n d).space.val.point = (model n d).point := by
  change (relativeCells n d).symm ((pack e).symm.onePointCongr
    ((displayCells n d).many (family n d).space.val.point)) = _
  rw [(displayCells n d).many_pt]
  exact (relativeCells n d).symm_apply_eq.mpr rfl

def includeCell (e : Frame n d) (v : WordsAt n d) :
    BasedMap (Additivity.sphere (2*n-d)).val (model n d) :=
  (⟨⟨chart e,(chart e).continuous⟩,chart_pt e⟩ :
    BasedMap (family n d).space.val (model n d)).comp ((family n d).inc v)

theorem include_coord (e : Frame n d) (b : Blocks n d) (x : vectors b) :
    relativeCells n d (includeCell e b.word
      ((displayCells n d).single.symm (OnePoint.some (e b x)))) =
      OnePoint.some (⟨b,x⟩ : Ambient n d) := by
  change relativeCells n d ((relativeCells n d).symm ((pack e).symm.onePointCongr
    ((displayCells n d).many ((family n d).inc b.word _)))) = _
  rw [Homeomorph.apply_symm_apply,(displayCells n d).include_eq]
  exact congrArg OnePoint.some ((pack e).symm_apply_apply ⟨b,x⟩)

def sphereIso : ∀ m, Obj (Additivity.sphere m) ≅ (U m).functor.obj (L.obj Triangles.sphereSeq.{0})
  | 0 => Iso.refl _
  | m+1 => sigmaW (Additivity.sphere m) ≪≫ T.functor.mapIso (sphereIso m)

def source (v : WordsAt n d) :
    cellSphere n d ≅ Obj (Additivity.sphere (2*n-d)) :=
  cellSource n d v ≪≫ (sphereIso (2*n-d)).symm

abbrev modelObj (n d : ℕ) : Spaces.Objects := ⟨model n d,modelCG n d⟩
def inc (e : Frame n d) (v : WordsAt n d) : cellSphere n d ⟶ compactW n d :=
  (source v).hom ≫ Additivity.lift (X := Additivity.sphere (2*n-d)) (Y := modelObj n d) (includeCell e v)

def colim (e : Frame n d) : IsColimit (Cofan.mk _ (inc e)) := by
  let a := transportW (family n d).space.property (modelCG n d) (chart e) (chart_pt e)
  let i (v : WordsAt n d) := Additivity.lift (X := Additivity.sphere (2*n-d)) (Y := (family n d).space)
    ((family n d).inc v)
  have eq : inc e = fun v => (source v).hom ≫ i v ≫ a.hom := by
    funext v
    apply congrArg ((source v).hom ≫ ·)
    exact fmapComp (A := Additivity.sphere (2*n-d)) (X := (family n d).space) (Y := modelObj n d)
      ((family n d).inc v) ⟨⟨chart e,(chart e).continuous⟩,chart_pt e⟩
  rw [eq]
  exact transportColimit i (family n d).colim source a

local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

abbrev S (n d : ℕ) := Additivity.sphere (2*n-d)

structure Projection (e : Frame n d) (w : WordsAt n d) where
  map : BasedMap (relativeStage n d) (S n d).val
  diag : Additivity.lift (X := S n d) (Y := S n d)
    (map.comp ((comparisonMap n d).comp (includeCell e w))) = 𝟙 _
  off : ∀ v, v ≠ w → Additivity.lift (X := S n d) (Y := S n d)
    (map.comp ((comparisonMap n d).comp (includeCell e v))) = 0

variable {e : Frame n d} {w : WordsAt n d}

def Projection.arrow (p : Projection e w) : compactW n d ⟶ cellSphere n d :=
  (relativeIso n d).hom ≫ Additivity.lift (X := rel n d) (Y := S n d) p.map ≫ (source w).inv

lemma Projection.test (p : Projection e w) (v : WordsAt n d) :
    inc e v ≫ p.arrow =
      (source v).hom ≫ Additivity.lift (X := S n d) (Y := S n d)
        (p.map.comp ((comparisonMap n d).comp (includeCell e v))) ≫ (source w).inv := by
  unfold Additivity.lift
  erw [fmapComp (A := S n d) (X := rel n d) (Y := S n d),
    fmapComp (A := S n d) (X := modelObj n d) (Y := rel n d)]
  simp only [inc,arrow,Category.assoc]
  rfl

lemma Projection.project (p : Projection e w) (f : ∀ k, Frame n k) (he : f d = e) :
    projected (fun k => inc (f k)) (fun k => colim (f k)) d w = T.functor.map p.arrow := by
  subst e
  let h := isColimitCofanMkObjOfIsColimit T.functor (fun _ : WordsAt n d => cellSphere n d)
    (inc (f d)) (colim (f d))
  let b := Bicone.ofColimitCocone h
  apply h.hom_ext
  rintro ⟨v⟩
  change b.ι v ≫ b.π w = T.functor.map (inc (f d) v) ≫ T.functor.map p.arrow
  rw [← Functor.map_comp,p.test]
  by_cases hv : v = w
  · subst v
    rw [bicone_ι_π_self,p.diag,Category.id_comp,Iso.hom_inv_id,T.functor.map_id]
  · rw [bicone_ι_π_ne _ hv,p.off v hv,zero_comp,comp_zero,T.functor.map_zero]

abbrev Entry (n d : ℕ) :=
  BasedMap (S n d).val (suspension (S n (d+1)).val)

def entry (e : Frame n d) (v : WordsAt n d) {f : Frame n (d+1)}
    {u : WordsAt n (d+1)} (p : Projection f u) : Entry n d :=
  (suspMap p.map).comp ((onModel n d).comp (includeCell e v))

def evaluate (v : WordsAt n d) (u : WordsAt n (d+1)) (g : Entry n d) :
    cellSphere n d ⟶ T.functor.obj (cellSphere n (d+1)) :=
  (source v).hom ≫ Additivity.lift (X := S n d) (Y := sus (S n (d+1))) g ≫
    (sigmaW (S n (d+1))).hom ≫ T.functor.map (source u).inv

lemma entry_eq (f : ∀ k, Frame n k) (v : WordsAt n d) (u : WordsAt n (d+1))
    (p : Projection (f (d+1)) u) :
    (inc (f d) v ≫ modelBoundary n d) ≫
      projected (fun k => inc (f k)) (fun k => colim (f k)) (d+1) u =
      evaluate v u (entry (f d) v p) := by
  rw [p.project f rfl]
  unfold evaluate entry Additivity.lift
  rw [fmapComp (A := S n d) (X := sus (rel n (d+1))) (Y := sus (S n (d+1))),
    fmapComp (A := S n d) (X := modelObj n d) (Y := sus (rel n (d+1)))]
  simp only [inc,modelBoundary,Projection.arrow,Category.assoc,
    ← T.functor.map_comp,Iso.inv_hom_id_assoc]
  erw [← Category.assoc (fmap (X := sus (rel n (d+1))) (Y := sus (S n (d+1))) (suspMap p.map)),
    sigmaW_naturality (X := rel n (d+1)) (Y := S n (d+1)),
    Category.assoc (sigmaW (rel n (d+1))).hom,
    ← T.functor.map_comp]

open Counting

lemma sum_evaluate {J : Type} [Fintype J] (v : WordsAt n d) (u : WordsAt n (d+1))
    (g : Entry n d) (pieces : J → Entry n d)
    (h : ∀ x, (g x = (suspension (S n (d+1)).val).point ∧
      ∀ j, pieces j x = (suspension (S n (d+1)).val).point) ∨
      ∃ i, g x = pieces i x ∧ ∀ j, j ≠ i → pieces j x = (suspension (S n (d+1)).val).point) :
    evaluate v u g = ∑ j, evaluate v u (pieces j) := by
  have eq : Additivity.lift (X := S n d) (Y := sus (S n (d+1))) g =
      ∑ j, Additivity.lift (X := S n d) (Y := sus (S n (d+1))) (pieces j) :=
    sphere_sum (X := S n d) (2*n-(d+1)+1) g pieces h
  unfold evaluate
  rw [eq,Preadditive.sum_comp,Preadditive.comp_sum]

theorem of_local_degrees (f : ∀ k, Frame n k)
    (p : ∀ k, ∀ w : WordsAt n k, Projection (f k) w)
    (t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (loc : ∀ d, d < n → ∀ (b : Blocks n d) (c : Blocks n (d+1)),
      ∃ pieces : Hits b c → Entry n d,
        (∀ x, (entry (f d) b.word (p _ c.word) x = (suspension (S n (d+1)).val).point ∧
          ∀ j, pieces j x = (suspension (S n (d+1)).val).point) ∨
          ∃ i, entry (f d) b.word (p _ c.word) x = pieces i x ∧
            ∀ j, j ≠ i → pieces j x = (suspension (S n (d+1)).val).point) ∧
        ∀ i, evaluate b.word c.word (pieces i) = ((-1 : ℤ)^i.val.j.val) • (t d).hom) :
    StableIncidence n := by
  apply of_components (fun k => inc (f k)) (fun k => colim (f k)) t
  intro d hd v u
  obtain ⟨b,rfl⟩ := Blocks.word_surjective v
  obtain ⟨c,rfl⟩ := Blocks.word_surjective u
  let := Fintype.ofFinite (Hits b c)
  obtain ⟨pieces,h,hdeg⟩ := loc d hd b c
  rw [entry_eq f b.word c.word (p _ c.word),sum_evaluate _ _ _ pieces h,
    ← signed_count b c,Finset.sum_smul]
  exact Finset.sum_congr rfl (fun i _ => hdeg i)
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology
namespace Charts
namespace Collapse
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ball (x : E) : OnePoint E :=
  Homeomorph.unitBall.symm.onePointCongr (collapseOutside (Metric.ball (0 : E) 1) x)

lemma ball_cont : Continuous (ball (E := E)) :=
  Homeomorph.unitBall.symm.onePointCongr.continuous.comp (outside_cont _ Metric.isOpen_ball)

lemma ball_out {x : E} (hx : 1 ≤ ‖x‖) : ball x = ∞ := by
  unfold ball
  rw [outside_eq _ _ (by simpa [Metric.mem_ball] using hx)]
  rfl

lemma ball_in (x : E) : ball (Homeomorph.unitBall x).val = OnePoint.some x := by
  unfold ball
  rw [inside_eq _ _ (Homeomorph.unitBall x).property]
  exact congrArg OnePoint.some (Homeomorph.unitBall.symm_apply_apply x)

def press (r : ℝ) (x : E) := ball ((max r ‖x‖)⁻¹ • x)

lemma press_out {r : ℝ} {x : E} (h : r ≤ ‖x‖) (hx : x ≠ 0) : press r x = ∞ := by
  apply ball_out
  have a := norm_pos_iff.mpr hx
  rw [max_eq_right h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_cancel₀ a.ne']

lemma press_pos {r : ℝ} (h : 0 < r) (x : E) : press r x = ball (r⁻¹ • x) := by
  rcases le_total ‖x‖ r with l|l
  · rw [press,max_eq_left l]
  · rw [press_out l (norm_pos_iff.mp (h.trans_le l)),ball_out]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    exact (one_le_inv_mul₀ h).mpr l

lemma press_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {f : X → E}
    (hr : Continuous r) (hf : Continuous f) (h : ∀ x, 0 < r x ∨ f x ≠ 0) :
    Continuous (fun x => press (r x) (f x)) :=
  ball_cont.comp (((hr.max hf.norm).inv₀ fun x =>
    (lt_max_iff.mpr ((h x).imp_right norm_pos_iff.mpr)).ne').smul hf)

def shrink (a : ℝ) : OnePoint E → OnePoint E :=
  OnePoint.rec ∞ (fun x => ball (a • (Homeomorph.unitBall x).val))

lemma shrink_ball {a : ℝ} (ha : 1 ≤ a) (x : E) :
    shrink a (ball x) = ball (a • x) := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [ball_out hx,ball_out]
    · rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact one_le_mul_of_one_le_of_one_le ha hx
  · have h : x ∈ Metric.ball (0 : E) 1 := by simpa [Metric.mem_ball] using hx
    obtain ⟨y,hy⟩ := Homeomorph.unitBall.surjective (⟨x,h⟩ : Metric.ball (0 : E) 1)
    have eq : (Homeomorph.unitBall y).val = x := congrArg Subtype.val hy
    rw [← eq,ball_in]
    rfl

lemma shrink_one (x : OnePoint E) : shrink 1 x = x := by
  cases x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change ball ((1:ℝ) • _) = _
    rw [one_smul,ball_in]

def closedQuot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Metric.closedBall (0 : E) 1 ⊕ Unit) → OnePoint E :=
  Sum.elim (fun x => ball x.val) (fun _ => ∞)

lemma closedQuot_map [ProperSpace E] : IsQuotientMap (closedQuot E) := by
  have h : Continuous (closedQuot E) :=
    (ball_cont.comp continuous_subtype_val).sumElim continuous_const
  apply h.isClosedMap.isQuotientMap h
  intro x
  cases x using OnePoint.rec with
  | infty => exact ⟨.inr (),rfl⟩
  | coe x => exact ⟨.inl ⟨_,Metric.ball_subset_closedBall (Homeomorph.unitBall x).property⟩,
      ball_in x⟩

lemma shrink_cont [ProperSpace E] {a : I → ℝ} (ha : Continuous a) (h : ∀ t, 1 ≤ a t) :
    Continuous (fun z : I × OnePoint E => shrink (a z.1) z.2) := by
  apply (closedQuot_map (E := E)).continuous_lift_prod_right
  apply (Homeomorph.prodSumDistrib (X := I) (Y := Metric.closedBall (0 : E) 1)
    (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · exact (ball_cont.comp ((ha.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))).congr (fun z =>
        (shrink_ball (h z.1) z.2.val).symm)
  · exact continuous_const
end

open Excision
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open JointGeometry.SpaceCofibers.Specs
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
variable (e : Frame n d) (w : WordsAt n d)

def coords (b : Blocks n d) : OnePoint (vectors b) ≃ₜ (S n d).val :=
  (e b).onePointCongr.trans (displayCells n d).single.symm

lemma coords_pt (b : Blocks n d) : coords e b ∞ = (S n d).val.point :=
  (displayCells n d).single.symm_apply_eq.mpr (displayCells n d).single_pt.symm

open scoped Classical in
def output (b : Blocks n d) (x : OnePoint (vectors b)) : (S n d).val :=
  if b.word = w then coords e b x else (S n d).val.point

lemma output_cont (b : Blocks n d) : Continuous (output e w b) := by
  unfold output
  by_cases h : b.word = w
  · simpa only [h,ite_true] using (coords e b).continuous
  · simp only [h,ite_false]; exact continuous_const

lemma output_pt (b : Blocks n d) : output e w b ∞ = (S n d).val.point := by
  simp [output,coords_pt]

def vec (b : Blocks n d) (z : tube b) : vectors b :=
  (b.normal z,centered z.val.2)

lemma vec_cont (b : Blocks n d) : Continuous (vec b) := by
  apply b.normal_cont.prodMk
  apply continuous_pi
  intro i
  exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val.snd).subtype_val).sub
    continuous_const

def tubeValue (r : ℝ) (x : tubes n d) : (S n d).val :=
  let z := (chartHomeo n d).symm x
  output e w z.1 (press r (vec z.1 z.2))

lemma tube_chart (r : ℝ) (b : Blocks n d) (z : tube b) :
    tubeValue e w r (chartHomeo n d ⟨b,z⟩) = output e w b (press r (vec b z)) := by
  exact congrArg (fun p : Σ c : Blocks n d, tube c => output e w p.1 (press r (vec p.1 p.2)))
    ((chartHomeo n d).symm_apply_apply ⟨b,z⟩)

lemma value_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {f : X → tubes n d}
    (hr : Continuous r) (hf : Continuous f)
    (h : ∀ x, 0 < r x ∨ f x ∈ outer n d) :
    Continuous (fun x => tubeValue e w (r x) (f x)) := by
  let g : ℝ × tubes n d → (S n d).val := fun p => tubeValue e w p.1 p.2
  rw [continuous_iff_continuousAt]
  intro x
  apply ContinuousAt.comp (g := g) (f := fun x => (r x,f x)) _ (hr.prodMk hf).continuousAt
  obtain ⟨⟨b,z⟩,hz⟩ := (chartHomeo n d).surjective (f x)
  have hp : 0 < max (r x) ‖vec b z‖ := by
    rcases h x with a|a
    · exact lt_max_of_lt_left a
    · rw [← hz] at a
      have hn := (chart_punctured b z).mp a
      exact lt_max_of_lt_right (norm_pos_iff.mpr (fun eq => hn (congrArg Prod.fst eq)))
  let k (p : ℝ × tube b) := (p.1,chartHomeo n d ⟨b,p.2⟩)
  have ko : IsOpenMap k := IsOpenMap.id.prodMap
    ((chartHomeo n d).isOpenMap.comp isOpenMap_sigmaMk)
  have kc : Continuous k := continuous_fst.prodMk
    ((chartHomeo n d).continuous.comp (continuous_sigmaMk.comp continuous_snd))
  change ContinuousAt g (r x,f x)
  rw [← hz]
  change ContinuousAt g (k (r x,z))
  rw [ContinuousAt,← ko.map_nhds_eq kc.continuousAt,Filter.tendsto_map'_iff]
  change ContinuousAt (g ∘ k) (r x,z)
  have eq : g ∘ k = fun p => output e w b (press p.1 (vec b p.2)) :=
    funext fun p => tube_chart e w _ _ _
  rw [eq]
  have a := (vec_cont b).comp (continuous_snd (X := ℝ))
  exact ((output_cont e w b).comp ball_cont).continuousAt.comp
    ((((continuous_fst.max a.norm).continuousAt).inv₀ hp.ne').smul a.continuousAt)

structure Radius where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

variable (a : Radius)

def rowMap : BasedMap (Rel (outer n d)) (S n d).val :=
  desc _ (tubeValue e w a.val) (fun t x => tubeValue e w (a.val * (1-t.val)) x.val)
    (value_cont e w (f := id) continuous_const continuous_id (fun _ => Or.inl a.pos))
    (value_cont e w (f := fun z : I × ↥(outer n d) => z.2.val)
      (continuous_const.mul (continuous_const.sub continuous_fst.subtype_val))
      continuous_snd.subtype_val (fun z => Or.inr z.2.property))
    (by intro x; simp)
    (by
      intro x
      obtain ⟨⟨b,z⟩,hz⟩ := (chartHomeo n d).surjective x.val
      have h := x.property
      rw [← hz] at h
      have hn := (chart_punctured b z).mp h
      rw [← hz,tube_chart,press_out (by simp)
        (fun eq => hn (congrArg Prod.fst eq)),output_pt])

lemma tube_wall (r : ℝ) (hr : r ≤ 1) (x : tubes n d) (hx : Face x.val.val) :
    tubeValue e w r x = (S n d).val.point := by
  obtain ⟨⟨b,z⟩,rfl⟩ := (chartHomeo n d).surjective x
  have hy := (centered_edge _).mpr ((chart_wall b z).mp hx)
  have h : 1 ≤ ‖vec b z‖ := by rw [vec,Prod.norm_def,hy]; exact le_max_right _ _
  rw [tube_chart,press_out (hr.trans h) (norm_pos_iff.mp (zero_lt_one.trans_le h)),output_pt]

lemma row_wall (z : Rel (edges n d)) :
    rowMap e w a (Excision.induced (outer n d) (wallMap n d) z) = (S n d).val.point := by
  induction z using Quot.ind with
  | _ u =>
    rcases u with (x|_)|⟨t,x|_⟩
    · exact tube_wall e w _ a.le (wallMap n d x) x.val.property
    · rfl
    · exact tube_wall e w (a.val*(1-t.val))
        ((mul_le_of_le_one_right a.pos.le (sub_le_self _ t.property.1)).trans a.le)
        (wallMap n d x.val) x.val.val.property
    · rfl

def tubeMap : BasedMap (tubeCone n d) (S n d).val :=
  Cofiber.glue _ (rowMap e w a) (ContinuousMap.const _ (S n d).val.point)
    (fun x => (row_wall e w a x).symm) (fun _ => rfl) (fun _ => rfl)

lemma factor : 2 ≤ 2 / a.val := (le_div_iff₀ a.pos).mpr (by linarith [a.le])

lemma out_half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (h : 1 / 2 ≤ ‖x‖) : ball ((2 / a.val) • x) = ∞ := by
  apply ball_out
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [factor a])]
  nlinarith [factor a]

lemma formula (b : Blocks n d) (x : b.Normal) (y : Box n) (s t : I)
    (hx : Admissible s x) (hy : Admissible t (centered y)) :
    tubeMap e w a (modelMap n d (draw b x y s t hx hy)) =
      output e w b (ball ((2 / a.val) • (dilate s x,dilate t (centered y)))) := by
  by_cases ht : t = 0
  · subst t
    unfold draw
    rw [dite_eq_left rfl]
    by_cases hs : s = 0
    · subst s
      let z : Cell b false false := (⟨x,hx.1,by simp⟩,⟨y,by simp [labelPart]⟩)
      rw [drawRow,dite_eq_left rfl]
      change tubeValue e w a.val ((diskCorner n d).val
        ((diskCorner n d).placeAll ⟨b,z⟩)) = _
      rw [(diskCorner n d).placeAll_val,tube_chart,press_pos a.pos]
      apply congrArg (output e w b)
      apply congrArg ball
      change a.val⁻¹ • (b.normal (b.slice x y),centered y) = _
      rw [b.normal_slice]
      ext <;> simp [dilate,smul_smul] <;> left <;> ring
    · have h := hx.2 hs
      let z : Cell b true false := (⟨x,hx.1,fun _ => h⟩,⟨y,by simp [labelPart]⟩)
      rw [out_half a (by
        rw [Prod.norm_def,dilate_norm,h]
        exact le_max_of_le_left (by linarith [s.property.1])),output_pt]
      rw [drawRow,dite_eq_right hs]
      change tubeValue e w (a.val * (1-s.val)) ((outerCorner n d).val
        ((outerCorner n d).placeAll ⟨b,z⟩)) = _
      rw [(outerCorner n d).placeAll_val,tube_chart]
      have hn : 1 ≤ ‖vec b (b.slice x y)‖ := by
        rw [vec,Prod.norm_def,b.normal_slice,h]
        exact le_max_left _ _
      change output e w b (press _ (vec b (b.slice x y))) = _
      rw [press_out (((mul_le_of_le_one_right a.pos.le
        (sub_le_self _ s.property.1)).trans a.le).trans hn)
          (norm_pos_iff.mp (zero_lt_one.trans_le hn)),output_pt]
  · rw [out_half a (by
      rw [Prod.norm_def,dilate_norm t,hy.2 ht]
      exact le_max_of_le_right (by linarith [t.property.1])),output_pt]
    rw [draw,dite_eq_right ht]
    rfl


lemma model_coord (b : Blocks n d) (x : vectors b) :
    tubeMap e w a (modelMap n d (includeCell e b.word (coords e b (OnePoint.some x)))) =
      output e w b (shrink (2 / a.val) (OnePoint.some x)) := by
  let v := (Homeomorph.unitBall x).val
  have mv : ‖v.1‖ < 1 ∧ ‖v.2‖ < 1 := by
    have h := (Homeomorph.unitBall x).property
    rwa [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
  obtain ⟨s,u,hu,eu⟩ := dilate_surj _ mv.1
  obtain ⟨t,z,hz,ez⟩ := dilate_surj _ mv.2
  obtain ⟨y,rfl⟩ := centered_surj z hz.1
  have eq : includeCell e b.word (coords e b (OnePoint.some x)) = draw b u y s t hu hz := by
    apply (relativeCells n d).injective
    rw [show relativeCells n d (includeCell e b.word (coords e b (OnePoint.some x))) =
      OnePoint.some (⟨b,x⟩ : Ambient n d) from include_coord e b x]
    change _ = (ambientHomeo n d).symm.onePointCongr (read n d _)
    rw [read_draw,encode,eu,ez,inside_eq (interiorSet n d) ⟨b,(v.1,v.2)⟩ mv]
    exact congrArg OnePoint.some ((ambientHomeo n d).symm_apply_apply ⟨b,x⟩).symm
  rw [eq,formula,eu,ez]
  rfl

lemma model_all (b : Blocks n d) (x : OnePoint (vectors b)) :
    tubeMap e w a (modelMap n d (includeCell e b.word (coords e b x))) =
      output e w b (shrink (2 / a.val) x) := by
  cases x using OnePoint.rec with
  | coe x => exact model_coord e w a b x
  | infty =>
    rw [coords_pt,(includeCell e b.word).point_eq,(modelMap n d).point_eq,(tubeMap e w a).point_eq]
    exact (output_pt e w b).symm

local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

def fromModel (v : WordsAt n d) :=
  (tubeMap e w a).comp ((modelMap n d).comp (includeCell e v))

lemma off (v : WordsAt n d) (hv : v ≠ w) :
    fromModel e w a v = .const _ _ := by
  obtain ⟨b,rfl⟩ := Blocks.word_surjective v
  apply BasedMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (coords e b).surjective x
  change tubeMap e w a (modelMap n d (includeCell e b.word _)) = _
  rw [model_all,output,ite_eq_right hv]
  rfl

lemma shrink_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {X : Spaces.Objects.{0}} (g : OnePoint E ≃ₜ X.val) (gp : g ∞ = X.val.point)
    (f : BasedMap X.val X.val)
    (he : ∀ z, f (g z) = g (shrink (2 / a.val) z)) :
    Additivity.lift (X := X) (Y := X) f = 𝟙 _ := by
  let l (t : I) : ℝ := 1 + t.val * (2 / a.val - 1)
  have hl : Continuous l := by unfold l; fun_prop
  have ge (t : I) : 1 ≤ l t := le_add_of_nonneg_right
    (mul_nonneg t.property.1 (by linarith [factor a]))
  let H : C(I × X.val,X.val) :=
    ⟨fun z => g (shrink (l z.1) (g.symm z.2)),g.continuous.comp
      ((shrink_cont hl ge).comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))⟩
  refine Eq.trans (fmapHt (X := X) (Y := X)
    (f := f) (g := .id _) ?_) (fmapId _)
  apply ContinuousMap.HomotopicRel.symm
  apply Cofiber.hom
  apply Cofiber.rel H
  · intro x
    change g (shrink (l 0) (g.symm x)) = x
    rw [show l 0 = 1 by simp [l],shrink_one,g.apply_symm_apply]
  · intro x
    obtain ⟨z,rfl⟩ := g.surjective x
    change g (shrink (l 1) (g.symm (g z))) =
      f (g z)
    rw [he,g.symm_apply_apply,show l 1 = 2/a.val by simp [l]]
  · intro t
    change g (shrink (l t) (g.symm X.val.point)) = _
    rw [show g.symm X.val.point = ∞ from g.symm_apply_eq.mpr (gp).symm]
    exact gp

lemma diag :
    Additivity.lift (X := S n d) (Y := S n d) (fromModel e w a w) = 𝟙 _ := by
  obtain ⟨b,rfl⟩ := Blocks.word_surjective w
  apply shrink_diag a (X := S n d) (coords e b) (coords_pt e b)
  intro z
  exact (model_all e b.word a b z).trans (by rw [output,ite_eq_left rfl])

def back (n d : ℕ) : BasedMap (relativeStage n d) (tubeCone n d) :=
  let cut := stageCut n d
  let r := coneSquare _ _ (retract (cut.pull (wall n d))) (retract cut)
    (retract_natural cut (wall n d))
  r.comp ⟨⟨relativeExchange n d,(relativeExchange n d).continuous⟩,rfl⟩

lemma back_left (n d : ℕ) :
    ((back n d).comp (excisedMap n d)).hom.HomotopicRel
      (BasedMap.id _).hom {(tubeCone n d).point} := by
  let cut := stageCut n d
  let j := wall n d
  let r := coneSquare _ _ (retract (cut.pull j)) (retract cut) (retract_natural cut j)
  have eq : (back n d).comp (excisedMap n d) =
      r.comp (excisePair (punctured n d) (tubes n d) j) := by
    apply BasedMap.ext
    intro x
    exact congrArg r.hom ((relativeExchange n d).apply_symm_apply _)
  rw [eq]
  exact pair_homotopy (small cut) (Excision.restrict (tubes n d) j)
    (flows cut).1 (flows (cut.pull j)).1 _ (fun _ => rfl) (fun _ _ => rfl)

def globalMap := (tubeMap e w a).comp (back n d)

lemma global_test (v : WordsAt n d) :
    Additivity.lift (X := S n d) (Y := S n d)
      ((globalMap e w a).comp ((comparisonMap n d).comp (includeCell e v))) =
    Additivity.lift (X := S n d) (Y := S n d) (fromModel e w a v) := by
  let A : Spaces.Objects := ⟨tubeCone n d,tubeCG n d⟩
  let k := (modelMap n d).comp (includeCell e v)
  let p := (back n d).comp (excisedMap n d)
  change fmap (X := S n d) (Y := S n d) ((tubeMap e w a).comp (p.comp k)) =
    fmap (X := S n d) (Y := S n d) ((tubeMap e w a).comp k)
  rw [fmapComp (A := S n d) (X := A) (Y := S n d),
    fmapComp (A := S n d) (X := A) (Y := A),
    fmapHt (X := A) (Y := A) (f := p) (g := .id _) (back_left n d),
    fmapId,Category.comp_id,fmapComp (A := S n d) (X := A) (Y := S n d)]

def projection : Projection e w where
  map := globalMap e w a
  diag := (global_test e w a w).trans (diag e w a)
  off v hv := (global_test e w a v).trans (by rw [off e w a v hv]; exact Additivity.zero_map)

def atStage (x : stage n d) : (S n d).val :=
  globalMap e w a (coneInclusion (stepMap n d)
    (coneInclusion (stageInclusion n d) (.inl x)))

lemma at_stage_point (x : stage n d) :
    atStage e w a x = rowMap e w a (localPt (stageCut n d) x) := rfl

lemma at_stage_out {x : stage n d} (hx : x ∉ tubes n d) :
    atStage e w a x = (S n d).val.point := by
  rw [at_stage_point,localPt,dite_eq_right hx,(rowMap e w a).point_eq]

def radius (x : stage n d) := a.val * (1 - ((stageCut n d).c x).val)

lemma at_stage_in (x : tubes n d) :
    atStage e w a x.val = tubeValue e w (radius a x.val) x := by
  rw [at_stage_point,localPt_in]
  by_cases hx : x ∈ outer n d
  · let u : outer n d := ⟨x,hx⟩
    rw [show move (small (stageCut n d)) 1 x = _ from move_in _ 1 u,
      min_eq_right (show _ ≤ (1 : I) from le_top)]
    rfl
  · have a0 := ((stageCut n d).low x.val hx).self_of_nhds
    rw [move,dite_eq_right hx,radius,a0]
    simp only [show (0 : I).val = 0 from rfl,sub_zero,mul_one]
    rfl

lemma at_stage_core (b : Blocks n d) (z : tube b) (h : b.normal z = 0) :
    atStage e w a (chartHomeo n d ⟨b,z⟩).val =
      output e w b (ball (a.val⁻¹ • vec b z)) := by
  have hn : (chartHomeo n d ⟨b,z⟩).val ∉ punctured n d :=
    fun k => (chart_punctured b z).mp k h
  rw [at_stage_in,tube_chart,radius,((stageCut n d).low _ hn).self_of_nhds]
  simp only [show (0 : I).val = 0 from rfl,sub_zero,mul_one,press_pos a.pos]

lemma ball_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ball (0 : E) = OnePoint.some (0 : E) := by
  simpa using ball_in (0 : E)

lemma ball_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ball x = OnePoint.some 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_cases h : x ∈ Metric.ball (0 : E) 1
    · obtain ⟨y,hy⟩ := Homeomorph.unitBall.surjective (⟨x,h⟩ : Metric.ball (0 : E) 1)
      have eq : (Homeomorph.unitBall y).val = x := congrArg Subtype.val hy
      rw [← eq,ball_in] at hx
      have e := OnePoint.coe_injective hx
      simpa [e] using eq.symm
    · rw [ball,outside_eq _ _ h] at hx
      exact False.elim (OnePoint.infty_ne_coe (0 : E) hx)
  · rintro rfl
    exact ball_zero

lemma avoids (c : Blocks n d) (x : stage n d) (hx : x ∈ punctured n d) :
    atStage e c.word a x ≠ coords e c (OnePoint.some 0) := by
  have np : (S n d).val.point ≠ coords e c (OnePoint.some 0) :=
    fun eq => OnePoint.infty_ne_coe _ ((coords e c).injective ((coords_pt e c).trans eq))
  by_cases ht : x ∈ tubes n d
  · let y : tubes n d := ⟨x,ht⟩
    obtain ⟨⟨b,z⟩,hz⟩ := (chartHomeo n d).surjective y
    have hn : b.normal z ≠ 0 := (chart_punctured b z).mp (by rw [hz]; exact hx)
    change atStage e c.word a y.val ≠ _
    rw [at_stage_in,← hz,tube_chart,output]
    split
    next eq =>
      have bc := Blocks.word_injective eq
      subst b
      intro bad
      have h := (ball_eq_zero _).mp ((coords e c).injective bad)
      have hv : vec c z ≠ 0 := fun k => hn (congrArg Prod.fst k)
      have hp : 0 < max (radius a (chartHomeo n d ⟨c,z⟩).val) ‖vec c z‖ :=
        lt_max_of_lt_right (norm_pos_iff.mpr hv)
      exact (smul_ne_zero (inv_ne_zero hp.ne') hv) h
    next => exact np
  · rw [at_stage_out _ _ _ ht]
    exact np

open Counting

def readDirection (f : Frame n (d+1)) (c : Blocks n (d+1)) (b : Blocks n d)
    (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) : (S n (d+1)).val :=
  atStage f c.word a (onSphere b x hx y)

lemma refined_chart {b : Blocks n d} {r : Branch b} (R : Refinement r)
    (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n)
    (h : relabel R.perm (b.slice x y).val ∈ tube R.c) :
    onSphere b x hx y =
      (chartHomeo n (d+1) ⟨R.c,⟨relabel R.perm (b.slice x y).val,h⟩⟩).val := by
  apply Subtype.ext
  exact (proj_eq _ _).mpr ⟨R.perm,rfl⟩

lemma refined_value (f : Frame n (d+1)) (c : Blocks n (d+1))
    {b : Blocks n d} {r : Branch b} (R : Refinement r)
    (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n)
    (h : relabel R.perm (b.slice x y).val ∈ tube R.c) :
    readDirection a f c b x hx y =
      output f c.word R.c (press (radius a (onSphere b x hx y))
        (R.transverse x,centered y ∘ R.perm)) := by
  unfold readDirection
  rw [refined_chart R x hx y h,at_stage_in,tube_chart,vec,R.actual_normal x y h,
    R.actual_labels x y]

lemma split_value (f : Frame n (d+1)) (c : Blocks n (d+1))
    {b : Blocks n d} {r : Branch b} (R : Refinement r) (y : Box n) :
    readDirection a f c b r.vector r.unit y =
      output f c.word R.c (ball (a.val⁻¹ • ((0 : R.c.Normal),centered y ∘ R.perm))) := by
  have h := ((stageCut n (d+1)).low (onSphere b r.vector r.unit y) (r.reaches y)).self_of_nhds
  rw [refined_value a f c R _ _ _ (R.atCenter y),radius,h,R.center_zero]
  simp only [show (0 : I).val = 0 from rfl,sub_zero,mul_one,press_pos a.pos]

theorem center_iff (f : Frame n (d+1)) (c : Blocks n (d+1))
    (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) :
    readDirection a f c b x hx y = coords f c (OnePoint.some 0) ↔
      centered y = 0 ∧ ∃ r : Hits b c, r.val.vector = x := by
  constructor
  · intro h
    have hn : (onSphere b x hx y).val ∉ stage n (d+2) :=
      fun hh => avoids f a c _ hh h
    obtain ⟨r,rfl,_⟩ := (sphere_branches x hx y).mp hn
    let R := Classical.choice (Refinement.exists_chart r)
    rw [split_value a f c R,output] at h
    split at h
    next e =>
      have hc := Blocks.word_injective e
      subst c
      refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
      have eq := (ball_eq_zero _).mp ((coords f R.c).injective h)
      have h0 := (smul_eq_zero.mp eq).resolve_left (inv_ne_zero a.pos.ne')
      have hz : centered y ∘ R.perm = 0 := congrArg Prod.snd h0
      funext i
      obtain ⟨k,rfl⟩ := R.perm.surjective i
      exact congrFun hz k
    next => exact False.elim (OnePoint.infty_ne_coe _
      ((coords f c).injective ((coords_pt f c).trans h)))
  · rintro ⟨hy,⟨⟨r,hr⟩,rfl⟩⟩
    let R := Classical.choice (Refinement.exists_chart r)
    change R.c = c at hr
    subst c
    rw [split_value a f R.c R,output,ite_eq_left rfl,hy,
      show ((0 : R.c.Normal),(0 : Fin n → ℝ) ∘ R.perm) = (0 : vectors R.c) from rfl,
      smul_zero,ball_zero]

lemma boundary_disk (f : Frame n (d+1)) (c : Blocks n (d+1))
    (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : Box n) (s : I) :
    suspMap (projection f c.word a).map
        (onModel n d (draw b x y s 0 ⟨hx.le,fun _ => hx⟩ ⟨centered_bound _,by simp⟩)) =
      suspMk _ s (readDirection a f c b x hx y) := by
  rw [outer_disk]
  rfl

lemma boundary_wall (f : Frame n (d+1)) (c : Blocks n (d+1))
    (b : Blocks n d) (x : b.Normal) (hx : ‖x‖ = 1) (y : labelPart n true) (s t : I) :
    suspMap (projection f c.word a).map (onModel n d
      (draw b x y.val s t ⟨hx.le,fun _ => hx⟩
        ⟨centered_bound _,fun _ => (centered_edge _).mpr (y.property rfl)⟩)) =
      (suspension (S n (d+1)).val).point := by
  rw [outer_wall b x hx y s t]
  exact Cofiber.susPt _ s

end Collapse
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology
namespace Charts
namespace Collapse
open Counting
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open JointGeometry.SpaceCofibers.Specs
variable (a : Radius) (e : Frame n d) (f : Frame n (d+1)) (b : Blocks n d) (c : Blocks n (d+1))

def target : suspension (S n (d+1)).val ≃ₜ compactified (ℝ × vectors c) :=
  raise (A := (S n (d+1)).val) (E := vectors c) (coords f c).symm
    ((coords f c).symm_apply_eq.mpr (coords_pt f c).symm) (Homeomorph.refl _)

lemma target_point : target f c (suspension (S n (d+1)).val).point = ∞ :=
  raise_pt (A := (S n (d+1)).val) (E := vectors c) (coords f c).symm
    ((coords f c).symm_apply_eq.mpr (coords_pt f c).symm) (Homeomorph.refl _)

def mid : Set.Ioo (0 : I) 1 := intervalHomeo.symm 0

lemma target_open (s : Set.Ioo (0 : I) 1) (x : vectors c) :
    target f c (suspMk _ s.val (coords f c (OnePoint.some x))) =
      OnePoint.some (intervalHomeo s,x) :=
  raise_coord (A := (S n (d+1)).val) (E := vectors c) (coords f c).symm
    ((coords f c).symm_apply_eq.mpr (coords_pt f c).symm) (Homeomorph.refl _) s _ _
    ((coords f c).symm_apply_apply _)

lemma target_iff (s : I) (y : (S n (d+1)).val) :
    target f c (suspMk _ s y) = OnePoint.some 0 ↔
      s = mid.val ∧ y = coords f c (OnePoint.some 0) := by
  constructor
  · intro h
    have ns : s ∈ Set.Ioo (0 : I) 1 := by
      constructor
      · apply lt_of_le_of_ne (show (0 : I) ≤ s from bot_le)
        rintro rfl
        rw [Cofiber.susZero,target_point] at h
        exact OnePoint.infty_ne_coe _ h
      · apply lt_of_le_of_ne (show s ≤ (1 : I) from le_top)
        rintro rfl
        rw [Cofiber.susOne,target_point] at h
        exact OnePoint.infty_ne_coe _ h
    obtain ⟨v,rfl⟩ := (coords f c).surjective y
    cases v using OnePoint.rec with
    | infty =>
      rw [coords_pt,Cofiber.susPt,target_point] at h
      exact False.elim (OnePoint.infty_ne_coe _ h)
    | coe x =>
      rw [target_open f c ⟨s,ns⟩ x] at h
      have h' := OnePoint.coe_injective h
      have eq : (⟨s,ns⟩ : Set.Ioo (0 : I) 1) = mid :=
        intervalHomeo.eq_symm_apply.mpr (congrArg Prod.fst h')
      have ex : x = 0 := congrArg Prod.snd h'
      exact ⟨congrArg Subtype.val eq,by rw [ex]⟩
  · rintro ⟨rfl,rfl⟩
    rw [target_open,mid,Homeomorph.apply_symm_apply]
    rfl

lemma include_draw (x : b.Normal) (y : Box n) (s t : I)
    (hx : Admissible s x) (hy : Admissible t (centered y)) :
    includeCell e b.word (coords e b (ball (dilate s x,dilate t (centered y)))) =
      draw b x y s t hx hy := by
  let z : vectors b := (dilate s x,dilate t (centered y))
  by_cases h : z ∈ Metric.ball (0 : vectors b) 1
  · obtain ⟨u,hu⟩ := Homeomorph.unitBall.surjective (⟨z,h⟩ : Metric.ball (0 : vectors b) 1)
    have eu : (Homeomorph.unitBall u).val = z := congrArg Subtype.val hu
    have mv : (⟨b,z⟩ : Ambient n d) ∈ interiorSet n d := by
      rwa [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
    apply (relativeCells n d).injective
    change relativeCells n d (includeCell e b.word (coords e b (ball z))) =
      (ambientHomeo n d).symm.onePointCongr (read n d _)
    rw [← eu,ball_in,show relativeCells n d (includeCell e b.word (coords e b (OnePoint.some u))) =
      OnePoint.some (⟨b,u⟩ : Ambient n d) from include_coord e b u,read_draw,encode,
      inside_eq (interiorSet n d) ⟨b,z⟩ mv]
    apply congrArg OnePoint.some
    exact (ambientHomeo n d).eq_symm_apply.mpr
      (Subtype.ext (congrArg (Sigma.mk b (β := fun j : Blocks n d => vectors j)) eu))
  · have mv : (⟨b,z⟩ : Ambient n d) ∉ interiorSet n d := by
      rwa [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
    have hz : ball z = ∞ := by unfold ball; rw [outside_eq _ _ h]; rfl
    change includeCell e b.word (coords e b (ball z)) = _
    rw [hz,coords_pt,(includeCell e b.word).point_eq]
    apply (read_bijective n d).1
    rw [read_point,read_draw,encode,outside_eq (interiorSet n d) ⟨b,z⟩ mv]

lemma draw_cover (q : (S n d).val) :
    q = (S n d).val.point ∨ ∃ (x : b.Normal) (y : Box n) (s t : I),
      Admissible s x ∧ Admissible t (centered y) ∧
      q = coords e b (ball (dilate s x,dilate t (centered y))) := by
  obtain ⟨z,rfl⟩ := (coords e b).surjective q
  cases z using OnePoint.rec with
  | infty => exact Or.inl (coords_pt e b)
  | coe v =>
    right
    let u := (Homeomorph.unitBall v).val
    have mv : ‖u.1‖ < 1 ∧ ‖u.2‖ < 1 := by
      have h := (Homeomorph.unitBall v).property
      rwa [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
    obtain ⟨s,x,hx,ex⟩ := dilate_surj _ mv.1
    obtain ⟨t,z,hz,ez⟩ := dilate_surj _ mv.2
    obtain ⟨y,rfl⟩ := centered_surj z hz.1
    refine ⟨x,y,s,t,hx,hz,?_⟩
    rw [ex,ez]
    exact congrArg (coords e b) (ball_in v).symm

def site (r : Hits b c) : (S n d).val :=
  coords e b (ball (dilate mid.val r.val.vector, (0 : Fin n → ℝ)))

lemma site_mem (r : Hits b c) :
    (dilate mid.val r.val.vector,(0 : Fin n → ℝ)) ∈ Metric.ball (0 : vectors b) 1 := by
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero]
  exact ⟨dilate_lt ⟨r.val.unit.le,fun _ => r.val.unit⟩ mid.property.2.ne,zero_lt_one⟩

lemma site_inj : Function.Injective (site e b c) := by
  intro r s h
  have eq := (coords e b).injective h
  unfold ball at eq
  rw [inside_eq _ _ (site_mem b c r),inside_eq _ _ (site_mem b c s)] at eq
  have eq' := OnePoint.coe_injective (Homeomorph.unitBall.symm.onePointCongr.injective eq)
  have ht : dilate mid.val r.val.vector = dilate mid.val s.val.vector :=
    congrArg (fun z : Metric.ball (0 : vectors b) 1 => z.val.1) eq'
  apply Subtype.ext
  apply Branch.injective
  exact (dilate_inj ⟨r.val.unit.le,fun _ => r.val.unit⟩
    ⟨s.val.unit.le,fun _ => s.val.unit⟩ ht).2

def measured : (S n d).val → OnePoint (ℝ × vectors c) :=
  fun q => target f c (entry e b.word (projection f c.word a) q)

lemma measured_cont : Continuous (measured a e f b c) :=
  (target f c).continuous.comp (entry e b.word (projection f c.word a)).hom.continuous

lemma measured_pt : measured a e f b c (S n d).val.point = ∞ := by
  unfold measured
  rw [(entry _ _ _).point_eq,target_point]

theorem preimage_zero (q : (S n d).val) :
    measured a e f b c q = OnePoint.some 0 ↔ q ∈ Set.range (site e b c) := by
  constructor
  · intro h
    rcases draw_cover e b q with rfl|⟨x,y,s,t,hx,hy,rfl⟩
    · rw [measured_pt] at h
      exact False.elim (OnePoint.infty_ne_coe _ h)
    change target f c (suspMap (projection f c.word a).map (onModel n d
      (includeCell e b.word (coords e b (ball (dilate s x,dilate t (centered y))))))) = _ at h
    rw [include_draw e b x y s t hx hy] at h
    by_cases hs : s = 0
    · subst s
      rw [inner_collapses,(suspMap _).point_eq,target_point] at h
      exact False.elim (OnePoint.infty_ne_coe _ h)
    have hu := hx.2 hs
    by_cases ht : t = 0
    · subst t
      erw [boundary_disk a f c b x hu y s,target_iff,center_iff] at h
      obtain ⟨rfl,hy0,r,er⟩ := h
      exact ⟨r,by rw [site,er,hy0,show dilate 0 (0 : Fin n → ℝ) = 0 by simp [dilate]]⟩
    · let u : labelPart n true := ⟨y,fun _ => (centered_edge _).mp (hy.2 ht)⟩
      erw [boundary_wall a f c b x hu u s t,target_point] at h
      exact False.elim (OnePoint.infty_ne_coe _ h)
  · rintro ⟨r,rfl⟩
    obtain ⟨y,hy⟩ := centered_surj (0 : Fin n → ℝ) (by simp)
    have h : site e b c r =
        coords e b (ball (dilate mid.val r.val.vector,dilate 0 (centered y))) := by
      rw [site,hy,show dilate 0 (0 : Fin n → ℝ) = 0 by simp [dilate]]
    rw [h]
    change target f c (suspMap (projection f c.word a).map (onModel n d
      (includeCell e b.word _))) = _
    rw [include_draw e b r.val.vector y mid.val 0 ⟨r.val.unit.le,fun _ => r.val.unit⟩
      ⟨centered_bound _,by simp⟩,boundary_disk a f c b _ r.val.unit,target_iff,center_iff]
    exact ⟨rfl,hy,r,rfl⟩
end Collapse
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology
namespace Charts
namespace Collapse
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def rad : OnePoint E → ℝ := OnePoint.rec 1 (fun x => ‖(Homeomorph.unitBall x).val‖)

omit [ProperSpace E] in
lemma rad_ball (x : E) : rad (ball x) = min 1 ‖x‖ := by
  by_cases h : 1 ≤ ‖x‖
  · rw [ball_out h,min_eq_left h]
    rfl
  · have hx : x ∈ Metric.ball (0:E) 1 := by simpa [Metric.mem_ball] using h
    obtain ⟨z,hz⟩ := Homeomorph.unitBall.surjective (⟨x,hx⟩ : Metric.ball (0:E) 1)
    have e : (Homeomorph.unitBall z).val = x := congrArg Subtype.val hz
    rw [min_eq_right (le_of_not_ge h),← e,ball_in]
    rfl

lemma rad_cont : Continuous (rad (E := E)) := by
  apply (closedQuot_map (E := E)).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · exact (continuous_const.min continuous_subtype_val.norm).congr
      (fun x => (rad_ball x.val).symm)
  · exact continuous_const

omit [ProperSpace E] in
lemma rad_pos (x : OnePoint E) (hx : x ≠ OnePoint.some 0) : 0 < rad x := by
  cases x using OnePoint.rec with
  | infty => exact zero_lt_one
  | coe u =>
    apply norm_pos_iff.mpr
    intro e
    have h := ball_in u
    rw [e,ball_zero] at h
    exact hx h.symm

open scoped Classical in
def squeeze (r : ℝ) (x : OnePoint E) : OnePoint E :=
  if 0 < r then shrink (max 1 r⁻¹) x else ∞

omit [ProperSpace E] in
lemma squeeze_pt (r : ℝ) : squeeze r (∞ : OnePoint E) = ∞ := by
  unfold squeeze
  split <;> rfl

omit [ProperSpace E] in
lemma squeeze_zero (x : OnePoint E) : squeeze 0 x = ∞ := by simp [squeeze]
omit [ProperSpace E] in
lemma squeeze_one (x : OnePoint E) : squeeze 1 x = x := by simp [squeeze,shrink_one]

omit [ProperSpace E] in
lemma squeeze_out {r : ℝ} (x : OnePoint E) (h : r ≤ rad x) : squeeze r x = ∞ := by
  unfold squeeze
  split
  next hr =>
    cases x using OnePoint.rec with
    | infty => rfl
    | coe u =>
      apply ball_out
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      exact ((one_le_inv_mul₀ hr).mpr h).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  next => rfl

lemma shrink_max : Continuous (fun z : ℝ × OnePoint E => shrink (max 1 z.1) z.2) := by
  apply (closedQuot_map (E := E)).continuous_lift_prod_right
  apply (Homeomorph.prodSumDistrib (X := ℝ) (Y := Metric.closedBall (0 : E) 1)
    (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · exact (ball_cont.comp ((continuous_const.max continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))).congr (fun z =>
        (shrink_ball (le_max_left _ z.1) z.2.val).symm)
  · exact continuous_const

lemma squeeze_contAt {Z : Type} [TopologicalSpace Z] {k : Z → ℝ} {f : Z → OnePoint E} {z : Z}
    (hk : ContinuousAt k z) (hf : ContinuousAt f z) (h : 0 < k z ∨ f z ≠ OnePoint.some 0) :
    ContinuousAt (fun y => squeeze (k y) (f y)) z := by
  by_cases hp : 0 < k z
  · apply (shrink_max.continuousAt.comp ((hk.inv₀ hp.ne').prodMk_nhds hf)).congr_of_eventuallyEq
    filter_upwards [hk.eventually (lt_mem_nhds hp)] with y hy
    exact ite_eq_left hy
  · have lt := lt_of_le_of_lt (not_lt.mp hp) (rad_pos _ (h.resolve_left hp))
    apply (continuousAt_const (y := (∞ : OnePoint E))).congr_of_eventuallyEq
    filter_upwards [hk.eventually_lt (rad_cont.continuousAt.comp hf) lt] with y hy
    exact squeeze_out _ hy.le
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {X Y : Spaces.Objects.{0}} (q : Y.val ≃ₜ OnePoint E) (qp : q Y.val.point = ∞)
  (g : BasedMap X.val Y.val)

def trim (k : X.val → ℝ) (x : X.val) := q.symm (squeeze (k x) (q (g x)))

include qp in
omit [ProperSpace E] in
lemma trim_pt (k : X.val → ℝ) : trim (X := X) (Y := Y) q g k X.val.point = Y.val.point := by
  rw [trim,g.point_eq,qp,squeeze_pt]
  exact q.symm_apply_eq.mpr qp.symm

include qp in
omit [ProperSpace E] in
lemma trim_out {k : X.val → ℝ} {x : X.val} (h : k x = 0) :
    trim (X := X) (Y := Y) q g k x = Y.val.point := by
  rw [trim,h,squeeze_zero]
  exact q.symm_apply_eq.mpr qp.symm

structure Mask (q : Y.val ≃ₜ OnePoint E) (g : BasedMap X.val Y.val) where
  k : C(X.val,ℝ)
  pos : ∀ x, q (g x) = OnePoint.some 0 → 0 < k x

def masked (m : Mask (X := X) (Y := Y) q g) (hp : q Y.val.point = ∞) : BasedMap X.val Y.val :=
  ⟨⟨trim (X := X) (Y := Y) q g m.k,continuous_iff_continuousAt.mpr fun x =>
    q.symm.continuous.continuousAt.comp (squeeze_contAt m.k.continuous.continuousAt
      (q.continuous.comp g.hom.continuous).continuousAt (or_iff_not_imp_right.mpr
        (fun h => m.pos x (not_not.mp h))))⟩,trim_pt q hp g _⟩

include qp in
lemma masked_eq (m : Mask (X := X) (Y := Y) q g) :
    Additivity.lift (X := X) (Y := Y) (masked q g m qp) =
      Additivity.lift (X := X) (Y := Y) g := by
  let k (z : I × X.val) : ℝ := (1-z.1.val) + z.1.val * m.k z.2
  have hk : Continuous k := by unfold k; fun_prop
  have h (z : I × X.val) : 0 < k z ∨ q (g z.2) ≠ OnePoint.some 0 := by
    by_cases e : q (g z.2) = OnePoint.some 0
    · left
      unfold k
      rcases z.1.property.1.eq_or_lt with l|l
      · rw [← l]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2) (mul_pos l (m.pos _ e))
    · exact Or.inr e
  let H : C(I × X.val,Y.val) := ⟨fun z => q.symm (squeeze (k z) (q (g z.2))),
    continuous_iff_continuousAt.mpr fun z => q.symm.continuous.continuousAt.comp
      (squeeze_contAt hk.continuousAt
        ((q.continuous.comp g.hom.continuous).comp continuous_snd).continuousAt (h z))⟩
  apply fmapHt (X := X) (Y := Y)
  apply ContinuousMap.HomotopicRel.symm
  apply Cofiber.hom
  apply Cofiber.rel H
  · intro x
    change q.symm (squeeze (k (0,x)) (q (g x))) = g x
    rw [show k (0,x) = 1 by simp [k],squeeze_one,q.symm_apply_apply]
  · intro x
    change q.symm (squeeze (k (1,x)) (q (g x))) = _
    rw [show k (1,x) = m.k x by simp [k]]
    rfl
  · intro t
    exact trim_pt (X := X) (Y := Y) q qp g (fun x => k (t,x))
end

structure Germ {X Y : BasedSpace.{0}} {E : Type} [NormedAddCommGroup E]
    (q : Y ≃ₜ OnePoint E) (g u : BasedMap X Y) (p : X) where
  unique : ∀ x, q (u x) = OnePoint.some 0 → x = p
  region : Set X
  op : IsOpen region
  mem : p ∈ region
  deformation : I × X → OnePoint E
  cont : ∀ t x, x ∈ region → ContinuousAt deformation (t,x)
  fst : ∀ x, x ∈ region → deformation (0,x) = q (g x)
  snd : ∀ x, x ∈ region → deformation (1,x) = q (u x)
  zero : ∀ t x, x ∈ region → deformation (t,x) = OnePoint.some 0 → x = p

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {X Y : Spaces.Objects.{0}} (q : Y.val ≃ₜ OnePoint E) (qp : q Y.val.point = ∞)
  (g : BasedMap X.val Y.val)

include qp in
lemma local_piece (u : BasedMap X.val Y.val) (p : X.val) (h : Germ q g u p)
    (k : C(X.val,ℝ)) (kp : 0 < k p) (kb : k X.val.point = 0)
    (ho : ∀ x, x ∉ h.region → ∀ᶠ y in 𝓝 x, k y = 0) :
    ∃ v : BasedMap X.val Y.val,
      (∀ x, v x = trim (X := X) (Y := Y) q g k x) ∧
      Additivity.lift (X := X) (Y := Y) v = Additivity.lift (X := X) (Y := Y) u := by
  let m : Mask (X := X) (Y := Y) q u := ⟨k,fun x hx => by rw [h.unique x hx]; exact kp⟩
  let F (z : I × X.val) := q.symm (squeeze (k z.2) (h.deformation z))
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    by_cases hx : x ∈ h.region
    · apply q.symm.continuous.continuousAt.comp
      apply squeeze_contAt (k.continuous.comp continuous_snd).continuousAt (h.cont t x hx)
      by_cases he : h.deformation (t,x) = OnePoint.some 0
      · left
        change 0 < k x
        rw [h.zero t x hx he]; exact kp
      · exact Or.inr he
    · apply (continuousAt_const (y := q.symm ∞)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (ho x hx)] with z hz
      exact congrArg q.symm (by rw [show k z.2 = 0 from hz,squeeze_zero])
  have hp (t : I) : F (t,X.val.point) = Y.val.point := by
    change q.symm (squeeze (k X.val.point) _) = _
    rw [kb,squeeze_zero]
    exact q.symm_apply_eq.mpr qp.symm
  let v : BasedMap X.val Y.val :=
    ⟨⟨fun x => F (0,x),hc.comp (continuous_const.prodMk continuous_id)⟩,hp _⟩
  refine ⟨v,?_,Eq.trans ?_ (masked_eq q qp u m)⟩
  · intro x
    change q.symm (squeeze (k x) (h.deformation (0,x))) = _
    by_cases hx : x ∈ h.region
    · rw [h.fst _ hx]; rfl
    · rw [trim,(ho x hx).self_of_nhds,squeeze_zero,squeeze_zero]
  · apply fmapHt (X := X) (Y := Y)
    apply Cofiber.hom
    apply Cofiber.rel ⟨F,hc⟩ (fun _ => rfl) _ hp
    intro x
    change q.symm (squeeze (k x) (h.deformation (1,x))) = q.symm (squeeze (k x) (q (u x)))
    by_cases hx : x ∈ h.region
    · rw [h.snd _ hx]
    · rw [(ho x hx).self_of_nhds,squeeze_zero,squeeze_zero]

end

lemma cut {X : Type} [TopologicalSpace X] [NormalSpace X] [T1Space X]
    {U : Set X} (h : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ k : C(X,ℝ), 0 < k p ∧ ∀ x, x ∉ U → ∀ᶠ y in 𝓝 x, k y = 0 := by
  have hd : Disjoint Uᶜ {p} := Set.disjoint_left.mpr (by
    rintro x hx (rfl : x = p)
    exact hx hp)
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed h.isClosed_compl isClosed_singleton hd
  refine ⟨⟨fun x => max 0 (2*f x-1),by fun_prop⟩,?_,?_⟩
  · change 0 < max 0 (2*f p-1)
    rw [h₁ (Set.mem_singleton _)]
    norm_num
  · intro x hx
    have hlt : f x < 1/2 := by rw [h₀ hx]; norm_num
    filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    exact max_eq_left (by change f y < 1/2 at hy; linarith)

local instance : Preadditive stableCategory.{0} := Triangles.additive.choose
open Counting

/-- A finite collection of local models computes a stable map. The comparison
homotopies need only be defined continuously near the points over zero. -/
theorem germ_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {X Y : Spaces.Objects.{0}} [T2Space X.val] [NormalSpace X.val]
    {J : Type} [Fintype J] (B : Additivity.Bouquet J Y)
    (q : Y.val ≃ₜ OnePoint E) (qp : q Y.val.point = ∞)
    (g : BasedMap X.val Y.val) (p : J → X.val) (hi : Function.Injective p)
    (hf : ∀ x, q (g x) = OnePoint.some 0 ↔ x ∈ Set.range p)
    (u : J → BasedMap X.val Y.val) (h : ∀ j, Germ q g (u j) (p j)) :
    Additivity.lift (X := X) (Y := Y) g =
      ∑ j, Additivity.lift (X := X) (Y := Y) (u j) := by
  classical
  obtain ⟨V,hV,dis⟩ := (Set.finite_range p).t2_separation
  let U (j : J) := V (p j) ∩ (h j).region ∩ {X.val.point}ᶜ
  have op (j : J) : IsOpen (U j) :=
    ((hV _).2.inter (h j).op).inter isClosed_singleton.isOpen_compl
  have hp (j : J) : p j ∈ U j := by
    refine ⟨⟨(hV _).1,(h j).mem⟩,?_⟩
    intro hx
    have a := (hf _).mpr (Set.mem_range_self j)
    rw [show p j = X.val.point from hx,g.point_eq,qp] at a
    exact OnePoint.infty_ne_coe _ a
  choose k hk ho using fun j => cut (op j) (hp j)
  have out (j : J) (x : X.val) (hx : x ∉ U j) : k j x = 0 :=
    (ho j x hx).self_of_nhds
  have uniq (i : J) (x : X.val) (hx : x ∈ U i) (j : J) (ne : j ≠ i) : k j x = 0 :=
    out j x (fun a => Set.disjoint_left.mp
      (dis (Set.mem_range_self j) (Set.mem_range_self i) (hi.ne ne)) a.1.1 hx.1.1)
  have reg (j : J) (x : X.val) (hx : x ∉ (h j).region) : ∀ᶠ y in 𝓝 x, k j y = 0 :=
    ho j x (fun a => hx a.1.2)
  choose v hv ev using fun j => local_piece (X := X) (Y := Y) q qp g (u j) (p j)
    (h j) (k j) (hk j) (out j _ (fun a => a.2 rfl)) (reg j)
  let s : C(X.val,ℝ) := ⟨fun x => ∑ j, k j x,continuous_finsetSum _ (fun j _ => (k j).continuous)⟩
  have eq (i : J) (x : X.val) (hx : x ∈ U i) : s x = k i x :=
    Finset.sum_eq_single i (fun j _ hj => uniq i x hx j hj) (fun h => (h (Finset.mem_univ _)).elim)
  let m : Mask (X := X) (Y := Y) q g := ⟨s,by
    intro x e
    obtain ⟨j,rfl⟩ := (hf x).mp e
    rw [eq j _ (hp j)]
    exact hk j⟩
  refine (masked_eq (X := X) (Y := Y) q qp g m).symm.trans
    ((Additivity.disjoint_sum (X := X) B _ v ?_).trans
      (Finset.sum_congr rfl (fun j _ => ev j)))
  intro x
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i,hx⟩ := hx
    refine Or.inr ⟨i,?_,?_⟩
    · rw [hv]
      change q.symm (squeeze (s x) _) = _
      rw [eq i x hx]
      rfl
    · intro j hj
      exact (hv _ _).trans (trim_out q qp g (uniq i x hx j hj))
  · have h0 (j : J) := out j x (fun h => hx ⟨j,h⟩)
    exact Or.inl ⟨trim_out (X := X) (Y := Y) q qp g (k := s) (x := x)
      (Finset.sum_eq_zero fun j _ => h0 j),fun j => (hv j x).trans (trim_out q qp g (h0 j))⟩

variable (a : Radius) (e : Frame n d) (f : Frame n (d+1)) (b : Blocks n d) (c : Blocks n (d+1))

def component := entry e b.word (projection f c.word a)

theorem add_local [Fintype (Hits b c)] (u : Hits b c → Entry n d)
    (h : ∀ j, Germ (target f c) (component a e f b c) (u j) (site e b c j)) :
    evaluate b.word c.word (component a e f b c) =
      ∑ j, evaluate b.word c.word (u j) := by
  let : T2Space (S n d).val := (coords e b).t2Space
  let : CompactSpace (S n d).val := (coords e b).compactSpace
  have eq := germ_sum (X := S n d) (Y := sus (S n (d+1)))
    (Additivity.wedge (Hits b c) (2*n-(d+1)+1))
    (target f c) (target_point f c) (component a e f b c)
    (site e b c) (site_inj e b c) (preimage_zero a e f b c) u h
  unfold evaluate
  rw [eq,Preadditive.sum_comp,Preadditive.comp_sum]

theorem of_germs (f : ∀ k, Frame n k)
    (t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (loc : ∀ d, d < n → ∀ (b : Blocks n d) (c : Blocks n (d+1)) (i : Hits b c),
      ∃ u : Entry n d,
        Nonempty (Germ (target (f (d+1)) c) (component a (f d) (f (d+1)) b c)
          u (site (f d) b c i)) ∧
        evaluate b.word c.word u = ((-1 : ℤ)^i.val.j.val) • (t d).hom) :
    StableIncidence n := by
  apply of_components (fun k => inc (f k)) (fun k => colim (f k)) t
  intro d hd v w
  obtain ⟨b,rfl⟩ := Blocks.word_surjective v
  obtain ⟨c,rfl⟩ := Blocks.word_surjective w
  let := Fintype.ofFinite (Hits b c)
  choose u h hu using loc d hd b c
  rw [entry_eq f b.word c.word (projection _ _ a)]
  refine (add_local a (f d) (f (d+1)) b c u (fun i => (h i).some)).trans ?_
  rw [← signed_count b c,Finset.sum_smul]
  exact Finset.sum_congr rfl (fun j _ => hu j)

end Collapse
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology
namespace Charts
namespace Collapse

section
variable {X Y : BasedSpace.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def un (x : OnePoint E) : E := OnePoint.rec (0 : E) id x

omit [NormedSpace ℝ E] in
lemma un_cont (v : E) : ContinuousAt un (OnePoint.some v) := by
  apply OnePoint.continuousAt_coe.mpr
  exact continuousAt_id

def blend (t : I) (x y : E) := (1-t.val) • x + t.val • y

def straight (q : Y ≃ₜ OnePoint E) (g u : BasedMap X Y) (p : X)
    (h : ∀ x, q (u x) = OnePoint.some 0 → x = p)
    (near : ∀ᶠ x in 𝓝 p, ∃ v w : E, q (g x) = OnePoint.some v ∧ q (u x) = OnePoint.some w ∧
      ∀ t, blend t v w = 0 → x = p) : Germ q g u p := by
  let P := fun x : X => ∃ v w : E, q (g x) = OnePoint.some v ∧ q (u x) = OnePoint.some w ∧
      ∀ t, blend t v w = 0 → x = p
  have aux (x) (a : x ∈ interior {z | P z}) : P x := interior_subset (s := {z | P z}) a
  refine ⟨h,interior {z | P z},isOpen_interior,mem_interior_iff_mem_nhds.mpr near,
    fun z => OnePoint.some (blend z.1 (un (q (g z.2))) (un (q (u z.2)))),?_,?_,?_,?_⟩
  · intro t x hx
    obtain ⟨v,w,hv,hw,_⟩ := aux x hx
    have cg : ContinuousAt un (q (g x)) := hv.symm ▸ un_cont v
    have cu : ContinuousAt un (q (u x)) := hw.symm ▸ un_cont w
    apply OnePoint.continuous_coe.continuousAt.comp
    have a : ContinuousAt (fun z : I × X => z.1.val) (t,x) :=
      continuous_fst.subtype_val.continuousAt
    exact ((continuousAt_const.sub a).smul
      (cg.comp (f := fun z : I × X => q (g z.2)) (x := (t,x)) ((q.continuous.comp g.hom.continuous).comp continuous_snd).continuousAt)).add
      (a.smul (cu.comp (f := fun z : I × X => q (u z.2)) (x := (t,x)) ((q.continuous.comp u.hom.continuous).comp continuous_snd).continuousAt))
  · intro x hx
    obtain ⟨v,w,hv,hw,_⟩ := aux x hx
    simp [blend,hv]; rfl
  · intro x hx
    obtain ⟨v,w,hv,hw,_⟩ := aux x hx
    simp [blend,hw]; rfl
  · intro t x hx hz
    obtain ⟨v,w,hv,hw,hz'⟩ := aux x hx
    rw [hv,hw] at hz
    exact hz' t (OnePoint.coe_injective hz)

lemma blend_pos (t : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < blend t a b := by
  change 0 < (1-t.val)*a+t.val*b
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le) (mul_pos e hb)

lemma blend_vanish (t : I) {x : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : blend t (a • x) (b • x) = 0) : x = 0 := by
  rw [blend,smul_smul,smul_smul,← add_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (blend_pos t ha hb).ne'

lemma ball_some {x y : E} (h : ball x = OnePoint.some y) :
    ∃ k : ℝ, 0 < k ∧ y = k • x := by
  have hl : ‖x‖ < 1 := by
    by_contra! he
    rw [ball_out he] at h
    exact (OnePoint.infty_ne_coe _ h).elim
  have hm : x ∈ Metric.ball (0:E) 1 := by simpa [Metric.mem_ball] using hl
  rw [ball,inside_eq _ _ hm] at h
  refine ⟨(Real.sqrt (1 - ‖x‖^2))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr
    (by nlinarith [norm_nonneg x])),?_⟩
  exact (OnePoint.coe_injective h).symm

lemma ball_inj {x y : E} (h : ball x = ball y) (hy : ‖y‖ < 1) : x = y := by
  have hm : y ∈ Metric.ball (0:E) 1 := by simpa [Metric.mem_ball] using hy
  unfold ball at h
  rw [inside_eq _ _ hm] at h
  have he := Homeomorph.unitBall.symm.onePointCongr.injective h
  by_cases hx : x ∈ Metric.ball (0:E) 1
  · rw [inside_eq _ _ hx] at he
    exact congrArg Subtype.val (OnePoint.coe_injective he)
  rw [outside_eq _ _ hx] at he
  exact False.elim (OnePoint.infty_ne_coe _ he)

end

lemma time_mono : StrictMono intervalHomeo := by
  intro s t h
  apply (orderIsoIooNegOneOne ℝ).symm.strictMono
  change (2:ℝ) * s.val.val - 1 < 2 * t.val.val - 1
  change s.val.val < t.val.val at h
  linarith

def lengthAt (s : Set.Ioo (0 : I) 1) := (1+s.val.val)/2

lemma length_bounds (s : Set.Ioo (0 : I) 1) : 0 < lengthAt s ∧ lengthAt s < 1 := by
  have h : (0 : ℝ) < s.val.val ∧ s.val.val < 1 := s.property
  unfold lengthAt
  constructor <;> linarith [h.1,h.2]

def lengthReal (s : Set.Ioo (0 : I) 1) :=
  lengthAt s / Real.sqrt (1 - lengthAt s ^ 2)

lemma length_mono : StrictMono lengthReal := by
  intro s t h
  have a := length_bounds s
  have b := length_bounds t
  have l : lengthAt s < lengthAt t := by
    change s.val.val < t.val.val at h
    unfold lengthAt
    linarith
  have m : Real.sqrt (1 - lengthAt t ^ 2) ≤ Real.sqrt (1 - lengthAt s ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [a.1])
  exact (div_lt_div_of_pos_right l (Real.sqrt_pos.mpr (by nlinarith [a.1,a.2]))).trans_le
    (div_le_div_of_nonneg_left b.1.le (Real.sqrt_pos.mpr (by nlinarith [b.1,b.2])) m)

lemma time_eq (s : Set.Ioo (0 : I) 1) (t : I)
    (h : blend t (intervalHomeo s) (lengthReal s - lengthReal mid) = 0) : s = mid := by
  have e : intervalHomeo mid = 0 := intervalHomeo.apply_symm_apply _
  rcases lt_trichotomy s mid with l|l|l
  · have hn := blend_pos t (a := -intervalHomeo s) (b := -(lengthReal s - lengthReal mid))
      (by linarith [time_mono l]) (by linarith [length_mono l])
    simp only [blend,smul_eq_mul] at hn h
    linarith
  · exact l
  · exact False.elim ((blend_pos t (show 0 < intervalHomeo s by linarith [time_mono l])
      (sub_pos.mpr (length_mono l))).ne' h)

open Counting
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube

variable {b : Blocks n d} {r : Branch b} (R : Refinement r)

structure Axes where
  iso : b.Normal ≃L[ℝ] ℝ × R.c.Normal
  direction : iso r.vector = (1,0)
  second : ∀ x, (iso x).2 = R.transverse x

def chooseAxes : Axes R := by
  let h := R.local_chart
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩

def permute (p : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun y := y ∘ p
  invFun y := y ∘ p.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linear (A : Axes R) : vectors b ≃ₗ[ℝ] ℝ × vectors R.c :=
  (A.iso.toLinearEquiv.prodCongr (permute R.perm)).trans (LinearEquiv.prodAssoc _ _ _ _)

lemma linear_apply (A : Axes R) (z : vectors b) :
    linear R A z = ((A.iso z.1).1,R.transverse z.1,z.2 ∘ R.perm) := by
  rw [← A.second]; rfl

def origin (r : Branch b) : vectors b := (lengthReal mid • r.vector,0)

lemma linear_origin (A : Axes R) : linear R A (origin r) = (lengthReal mid,0) := by
  rw [linear_apply]
  simp only [origin,map_smul,A.direction,R.center_zero,Prod.smul_fst,smul_zero,
    smul_eq_mul,mul_one]
  rfl

lemma ball_normal (x : b.Normal) (hx : ‖x‖ = 1) (s : Set.Ioo (0 : I) 1) :
    ball (dilate s.val x,(0 : Fin n → ℝ)) =
      OnePoint.some (lengthReal s • x,(0 : Fin n → ℝ)) := by
  let z := (dilate s.val x,(0 : Fin n → ℝ))
  have e : ‖z‖ = lengthAt s := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),dilate_norm,hx,mul_one]
    rfl
  have h : z ∈ Metric.ball (0 : vectors b) 1 := by
    rw [Metric.mem_ball,dist_zero_right,e]; exact (length_bounds s).2
  rw [ball,inside_eq _ _ h]
  apply congrArg OnePoint.some
  change (Real.sqrt (1 - ‖z‖^2))⁻¹ • z = _
  rw [e]
  apply Prod.ext
  · change _ • (lengthAt s • x) = _
    rw [smul_smul,lengthReal,div_eq_inv_mul]
  · exact smul_zero _

variable (e : Frame n d) (f : Frame n (d+1))

def affine (A : Axes R) : Entry n d := by
  let g := (Homeomorph.subRight (origin r)).trans
    (linear R A).toContinuousLinearEquiv.toHomeomorph
  let u := (coords e b).symm.trans (g.onePointCongr.trans (target f R.c).symm)
  refine ⟨⟨u,u.continuous⟩,?_⟩
  change (target f R.c).symm (g.onePointCongr ((coords e b).symm (S n d).val.point)) = _
  rw [(coords e b).symm_apply_eq.mpr (coords_pt e b).symm]
  exact (target f R.c).symm_apply_eq.mpr (target_point f R.c).symm

lemma affine_coord (A : Axes R) (x : vectors b) :
    target f R.c (affine R e f A (coords e b (OnePoint.some x))) =
      OnePoint.some (linear R A (x - origin r)) := by
  let g := (Homeomorph.subRight (origin r)).trans
    (linear R A).toContinuousLinearEquiv.toHomeomorph
  change target f R.c ((target f R.c).symm (g.onePointCongr
    ((coords e b).symm (coords e b (OnePoint.some x))))) = _
  erw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]
  rfl

lemma affine_zero (A : Axes R) (j : Hits b R.c) (hj : j.val = r)
    (q : (S n d).val) (h : target f R.c (affine R e f A q) = OnePoint.some 0) :
    q = site e b R.c j := by
  obtain ⟨x,rfl⟩ := (coords e b).surjective q
  cases x using OnePoint.rec with
  | infty =>
    rw [coords_pt,(affine _ _ _ _).point_eq,target_point] at h
    exact False.elim (OnePoint.infty_ne_coe _ h)
  | coe x =>
    rw [affine_coord] at h
    have eq := sub_eq_zero.mp ((map_eq_zero_iff _ (linear R A).injective).mp
      (OnePoint.coe_injective h))
    rw [eq,site,hj,ball_normal _ r.unit]
    rfl

def zone (A : Axes R) (z : vectors b) : Prop :=
  1/2 < ‖z.1‖ ∧ ‖z.2‖ < 1/2 ∧ 0 < (A.iso z.1).1 ∧
  relabel R.perm (b.slice (‖z.1‖⁻¹ • z.1) (fun _ => 0)).val ∈ tube R.c

lemma norm_dir (x : b.Normal) (hx : ‖x‖ = 1) (s : I) :
    ‖dilate s x‖⁻¹ • dilate s x = x := by
  rw [dilate_norm,hx,mul_one]
  exact inv_smul_smul₀ (by linarith [s.property.1] : (1+s.val)/2 ≠ 0) _

lemma zone_nhds (A : Axes R) :
    ∀ᶠ z in 𝓝 ((dilate mid.val r.vector,(0 : Fin n → ℝ)) : vectors b), zone R A z := by
  let p : vectors b := (dilate mid.val r.vector,0)
  have hs : 0 < mid.val.val := mid.property.1
  have hn : 1/2 < ‖p.1‖ := by
    change 1/2 < ‖dilate _ _‖
    rw [dilate_norm,r.unit]
    linarith
  have ha : 0 < (A.iso p.1).1 := by
    change 0 < (A.iso (((1+mid.val.val)/2) • r.vector)).1
    rw [map_smul,A.direction,Prod.smul_fst,smul_eq_mul]
    linarith
  have hv : ContinuousAt (fun z : vectors b =>
      ((‖z.1‖⁻¹ • z.1,(fun _ => 0)) : b.Normal × Box n)) p :=
    ((continuous_fst.norm.continuousAt.inv₀ (by linarith : ‖p.1‖ ≠ 0)).smul
      continuous_fst.continuousAt).prodMk_nhds continuousAt_const
  have hc : ∀ᶠ z in 𝓝 p, relabel R.perm
      (b.slice (‖z.1‖⁻¹ • z.1) (fun _ => 0)).val ∈ tube R.c := by
    apply hv.eventually (p := fun w => relabel R.perm (b.slice w.1 w.2).val ∈ tube R.c)
    change ∀ᶠ v in 𝓝 ((‖dilate mid.val r.vector‖⁻¹ • dilate mid.val r.vector,_) :
        b.Normal × Box n), _
    rw [norm_dir _ r.unit]
    exact R.nearby _
  exact (continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hn)).and
    ((continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖(0 : Fin n → ℝ)‖ < (1:ℝ)/2; norm_num))).and
      (((A.iso.continuous.comp continuous_fst).fst.continuousAt.eventually (lt_mem_nhds ha)).and hc))

lemma zone_draw (A : Axes R) (x : b.Normal) (y : Box n) (s t : I)
    (hx : Admissible s x) (hy : Admissible t (centered y))
    (hz : zone R A (dilate s x,dilate t (centered y))) :
    ‖x‖ = 1 ∧ 0 < s ∧ t = 0 ∧ 0 < (A.iso x).1 ∧
      relabel R.perm (b.slice x y).val ∈ tube R.c := by
  rcases hz with ⟨h₁,h₂,h₃,h₄⟩
  change 1/2 < ‖dilate s x‖ at h₁
  change ‖dilate t (centered y)‖ < 1/2 at h₂
  change 0 < (A.iso (dilate s x)).1 at h₃
  rw [dilate_norm] at h₁ h₂
  have hs : 0 < s := by
    apply lt_of_le_of_ne (show (0 : I) ≤ s from bot_le)
    rintro rfl
    simp only [show (0 : I).val = 0 from rfl] at h₁
    linarith [hx.1]
  have hu := hx.2 hs.ne'
  refine ⟨hu,hs,?_,?_,?_⟩
  · by_contra h
    rw [hy.2 h] at h₂
    linarith [t.property.1]
  · rw [dilate,map_smul,Prod.smul_fst,smul_eq_mul] at h₃
    exact pos_of_mul_pos_right h₃ (by linarith [s.property.1])
  · change relabel R.perm (b.slice (‖dilate s x‖⁻¹ • dilate s x) (fun _ => 0)).val ∈ _ at h₄
    rw [norm_dir _ hu] at h₄
    exact h₄

lemma press_some {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    {a : ℝ} (h : press a x = OnePoint.some y) : ∃ k : ℝ, 0 < k ∧ y = k • x := by
  obtain ⟨k,hk,rfl⟩ := ball_some h
  by_cases he : x = 0
  · exact ⟨1,one_pos,by simp [he]⟩
  have hp : 0 < max a ‖x‖ := lt_max_of_lt_right (norm_pos_iff.mpr he)
  exact ⟨_,mul_pos hk (inv_pos.mpr hp),smul_smul _ _ _⟩

def encoded (e : Frame n d) (b : Blocks n d) (x : b.Normal) (y : Box n) (s : I) :=
  coords e b (ball (dilate s x,dilate 0 (centered y)))

variable (a : Radius)

lemma finite_output (x : b.Normal) (y : Box n) (s : Set.Ioo (0 : I) 1)
    (hx : ‖x‖ = 1) (h : relabel R.perm (b.slice x y).val ∈ tube R.c)
    (z : ℝ × vectors R.c)
    (hz : measured a e f b R.c (encoded e b x y s.val) = OnePoint.some z) :
    ∃ k : ℝ, 0 < k ∧ z = (intervalHomeo s,k • (R.transverse x,centered y ∘ R.perm)) := by
  change target f R.c (suspMap (projection f R.c.word a).map (onModel n d
    (includeCell e b.word (coords e b (ball (dilate s.val x,dilate 0 (centered y))))))) = _ at hz
  rw [include_draw e b x y s.val 0 ⟨hx.le,fun _ => hx⟩ ⟨centered_bound _,by simp⟩,
    boundary_disk a f R.c b x hx,refined_value a f R.c R x hx y h,output,ite_eq_left rfl] at hz
  generalize hv : press (radius a (onSphere b x hx y)) (R.transverse x,centered y ∘ R.perm) = v at hz
  cases v using OnePoint.rec with
  | infty =>
    rw [coords_pt,Cofiber.susPt,target_point] at hz
    exact False.elim (OnePoint.infty_ne_coe _ hz)
  | coe w =>
    obtain ⟨k,hk,rfl⟩ := press_some hv
    rw [target_open] at hz
    exact ⟨k,hk,(OnePoint.coe_injective hz).symm⟩

lemma kernel_pos (A : Axes R) (x : b.Normal) (hx : ‖x‖ = 1) (hp : 0 < (A.iso x).1)
    (h : R.transverse x = 0) : x = r.vector := by
  have eq : x = (A.iso x).1 • r.vector := by
    apply A.iso.injective
    rw [map_smul,A.direction]
    exact Prod.ext (mul_one _).symm ((A.second x).trans (h.trans (smul_zero _).symm))
  have hn := congrArg norm eq
  rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hp,r.unit,mul_one] at hn
  exact eq.trans (by rw [← hn,one_smul])

lemma local_vanish (A : Axes R) (j : Hits b R.c) (hj : j.val = r)
    (x : b.Normal) (y : Box n) (s : Set.Ioo (0 : I) 1)
    (hx : ‖x‖ = 1) (hp : 0 < (A.iso x).1)
    (h : relabel R.perm (b.slice x y).val ∈ tube R.c)
    (z : ℝ × vectors R.c)
    (hz : measured a e f b R.c (encoded e b x y s.val) = OnePoint.some z)
    (v : vectors b) (hv : ball (dilate s.val x,dilate 0 (centered y)) = OnePoint.some v)
    (t : I) (zero : blend t z (linear R A (v - origin r)) = 0) :
    encoded e b x y s.val = site e b R.c j := by
  obtain ⟨k,hk,rfl⟩ := finite_output R e f a x y s hx h z hz
  rw [map_sub,linear_origin,linear_apply] at zero
  have h₁ : blend t (k • R.transverse x) (R.transverse v.1) = 0 := by
    have eq := congrArg (fun w : ℝ × vectors R.c => w.2.1) zero
    change blend t (k • R.transverse x) (R.transverse v.1 - 0) = 0 at eq
    simpa only [sub_zero] using eq
  have h₂ : blend t (k • (centered y ∘ R.perm)) (v.2 ∘ R.perm) = 0 := by
    have eq := congrArg (fun w : ℝ × vectors R.c => w.2.2) zero
    change blend t (k • (centered y ∘ R.perm)) ((v.2 ∘ R.perm) - 0) = 0 at eq
    simpa only [sub_zero] using eq
  obtain ⟨l,hl,ev⟩ := ball_some hv
  have vf : v.1 = (l * lengthAt s) • x := by
    rw [ev,Prod.smul_fst,mul_smul]; rfl
  have vs : v.2 ∘ R.perm = (l * (1/2)) • (centered y ∘ R.perm) := by
    rw [ev,Prod.smul_snd]
    change (l • dilate 0 (centered y)) ∘ R.perm = _
    rw [dilate,smul_smul]
    simp only [show (0:I).val = 0 from rfl,add_zero]
    rfl
  rw [vf,map_smul] at h₁
  rw [vs] at h₂
  have ex := kernel_pos R A x hx hp (blend_vanish t hk (mul_pos hl (length_bounds s).1) h₁)
  have ey : centered y = 0 := by
    have eq := blend_vanish t hk (mul_pos hl (by norm_num : (0:ℝ) < 1/2)) h₂
    funext i
    obtain ⟨k,rfl⟩ := R.perm.surjective i
    exact congrFun eq k
  subst x
  rw [ey,show dilate 0 (0 : Fin n → ℝ) = 0 by simp [dilate],ball_normal _ r.unit] at hv
  have v₀ := (OnePoint.coe_injective hv).symm
  have eq := congrArg Prod.fst zero
  change blend t (intervalHomeo s) ((A.iso v.1).1 - lengthReal mid) = 0 at eq
  rw [v₀,map_smul,A.direction,Prod.smul_fst,smul_eq_mul,mul_one] at eq
  rw [time_eq _ _ eq,encoded,site,hj,ey,show dilate 0 (0 : Fin n → ℝ) = 0 by simp [dilate]]

lemma origin_ball : (Homeomorph.unitBall (origin r)).val =
    (dilate mid.val r.vector,(0 : Fin n → ℝ)) := by
  apply ball_inj
  · rw [ball_in,ball_normal _ r.unit]
    rfl
  · rw [Prod.norm_def,max_lt_iff,dilate_norm,r.unit,mul_one,norm_zero]
    exact ⟨(length_bounds mid).2,zero_lt_one⟩

def affine_germ (A : Axes R) (j : Hits b R.c) (hj : j.val = r) :
    Germ (target f R.c) (component a e f b R.c) (affine R e f A) (site e b R.c j) := by
  apply straight _ _ _ _ (affine_zero R e f A j hj)
  have hp := (preimage_zero a e f b R.c _).mpr (Set.mem_range_self j)
  have hm : ∀ᶠ z in 𝓝 (site e b R.c j),
      measured a e f b R.c z ∈ Set.range (OnePoint.some : ℝ × vectors R.c → _) :=
    (measured_cont a e f b R.c).continuousAt.eventually
      (OnePoint.isOpen_range_coe.mem_nhds ⟨0,hp.symm⟩)
  have hs : site e b R.c j = coords e b (OnePoint.some (origin r)) := by
    rw [site,hj,ball_normal _ r.unit]; rfl
  have near : ∀ᶠ z in 𝓝 (site e b R.c j), ∃ v : vectors b,
      z = coords e b (OnePoint.some v) ∧ zone R A (Homeomorph.unitBall v).val := by
    rw [hs,← (coords e b).map_nhds_eq,OnePoint.nhds_coe_eq]
    apply Filter.eventually_map.mpr
    apply Filter.eventually_map.mpr
    have hz : ∀ᶠ v in 𝓝 (origin r), zone R A (Homeomorph.unitBall v).val :=
      (Homeomorph.unitBall.continuous.subtype_val.continuousAt).eventually (by
        change ∀ᶠ z in 𝓝 (Homeomorph.unitBall (origin r)).val, zone R A z
        rw [origin_ball]
        exact zone_nhds R A)
    exact hz.mono (fun v hv => ⟨v,rfl,hv⟩)
  filter_upwards [hm,near] with q hq nq
  obtain ⟨z,hz⟩ := hq
  obtain ⟨v,hv,hzone⟩ := nq
  refine ⟨z,linear R A (v-origin r),hz.symm,by rw [hv]; exact affine_coord R e f A v,?_⟩
  intro t ht
  rcases draw_cover e b q with rfl|⟨x,y,s,u,hx,hy,hq⟩
  · rw [measured_pt] at hz
    exact False.elim (OnePoint.coe_ne_infty _ hz)
  have hball := (coords e b).injective (hq.symm.trans hv)
  have small : ‖(Homeomorph.unitBall v).val‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using (Homeomorph.unitBall v).property
  have ve := ball_inj (hball.trans (ball_in v).symm)
    small
  rw [← ve] at hzone
  obtain ⟨hu,hs,rfl,hp',h⟩ := zone_draw R A x y s u hx hy hzone
  have sl : s < 1 := by
    apply lt_of_le_of_ne (show s ≤ (1:I) from le_top)
    rintro rfl
    have hlt := small
    rw [← ve,Prod.norm_def,max_lt_iff,dilate_norm,hu] at hlt
    norm_num at hlt
  rw [hq] at hz ⊢
  exact local_vanish R e f a A j hj x y ⟨s,hs,sl⟩ hu hp' h z hz.symm v hball t ht

end Collapse
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology
namespace Charts
namespace Collapse

theorem joint {E F : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace F]
    (g : I → E ≃ₜ F) (hg : Continuous fun z : I × E => g z.1 z.2)
    (hi : Continuous fun z : I × F => (g z.1).symm z.2) :
    Continuous fun z : I × OnePoint E => (g z.1).onePointCongr z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  cases x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt,nhds_prod_eq,OnePoint.nhds_coe_eq,Filter.prod_map_right,
      ← nhds_prod_eq,Filter.tendsto_map'_iff]
    exact (OnePoint.continuous_coe.comp hg).continuousAt (x := (t,x))
  | infty =>
    apply OnePoint.le_nhds_infty.mpr
    intro K _ hK
    let L := (fun z : I × F => (g z.1).symm z.2) '' (Set.univ ×ˢ K)
    have hl : IsCompact L := (isCompact_univ.prod hK).image hi
    have h := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := L) ⟨hl.isClosed,hl⟩
    apply Filter.mem_map.mpr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h] with z hz
    change z.2 ∈ OnePoint.some '' Lᶜ ∪ {∞} at hz
    rcases hz with ⟨y,hy,ey⟩ | hz
    · change (g z.1).onePointCongr z.2 ∈ OnePoint.some '' Kᶜ ∪ {∞}
      rw [← ey]
      refine Or.inl ⟨g z.1 y,?_,rfl⟩
      intro hgy
      exact hy ⟨(z.1,g z.1 y),⟨Set.mem_univ _,hgy⟩,(g z.1).symm_apply_apply y⟩
    · change z.2 = ∞ at hz
      change (g z.1).onePointCongr z.2 ∈ OnePoint.some '' Kᶜ ∪ {∞}
      rw [hz]
      exact Or.inr rfl

open Counting
variable {b : Blocks n d} {r : Branch b} (R : Refinement r)
    (e : Frame n d) (f : Frame n (d+1))

def pureLinear (A : Axes R) : Entry n d := by
  let g := (linear R A).toContinuousLinearEquiv.toHomeomorph
  let u := (coords e b).symm.trans (g.onePointCongr.trans (target f R.c).symm)
  refine ⟨⟨u,u.continuous⟩,?_⟩
  change (target f R.c).symm (g.onePointCongr ((coords e b).symm (S n d).val.point)) = _
  rw [(coords e b).symm_apply_eq.mpr (coords_pt e b).symm]
  exact (target f R.c).symm_apply_eq.mpr (target_point f R.c).symm

lemma joint_eval {X Y : Spaces.Objects.{0}} {E F : Type}
    [TopologicalSpace E] [T2Space E] [TopologicalSpace F]
    (p : X.val ≃ₜ OnePoint E) (q : OnePoint F ≃ₜ Y.val)
    (hp : p X.val.point = ∞) (hq : q ∞ = Y.val.point)
    (g : I → E ≃ₜ F) (hg : Continuous fun z : I × E => g z.1 z.2)
    (hi : Continuous fun z : I × F => (g z.1).symm z.2)
    (u v : BasedMap X.val Y.val)
    (h₀ : ∀ x, q ((g 0).onePointCongr (p x)) = v x)
    (h₁ : ∀ x, q ((g 1).onePointCongr (p x)) = u x) :
    Additivity.lift (X := X) (Y := Y) u = Additivity.lift (X := X) (Y := Y) v := by
  let H : C(I × X.val,Y.val) :=
    ⟨fun z => q ((g z.1).onePointCongr (p z.2)),q.continuous.comp ((joint g hg hi).comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd)))⟩
  apply fmapHt (X := X) (Y := Y)
  apply ContinuousMap.HomotopicRel.symm
  apply Cofiber.hom
  apply Cofiber.rel H h₀ h₁
  intro t
  change q ((g t).onePointCongr (p X.val.point)) = _
  rw [hp]
  exact hq

lemma translate (A : Axes R) :
    evaluate b.word R.c.word (affine R e f A) =
      evaluate b.word R.c.word (pureLinear R e f A) := by
  let L := (linear R A).toContinuousLinearEquiv.toHomeomorph
  let g := fun t : I => (Homeomorph.subRight (t.val • origin r)).trans L
  refine congrArg (fun u : Additivity.Obj (S n d) ⟶ Additivity.Obj (sus (S n (d+1))) =>
    (source b.word).hom ≫ u ≫ (sigmaW (S n (d+1))).hom ≫ T.functor.map (source R.c.word).inv)
    (show Additivity.lift (X := S n d) (Y := sus (S n (d+1))) (affine R e f A) =
      Additivity.lift (X := S n d) (Y := sus (S n (d+1))) (pureLinear R e f A) from ?_)
  refine joint_eval (X := S n d) (Y := sus (S n (d+1)))
    (coords e b).symm (target f R.c).symm
    ((coords e b).symm_apply_eq.mpr (coords_pt e b).symm)
    ((target f R.c).symm_apply_eq.mpr (target_point f R.c).symm)
    g ?_ ?_ _ _ ?_ ?_
  · change Continuous (fun z : I × vectors b => L (z.2 - z.1.val • origin r))
    fun_prop
  · change Continuous (fun z : I × (ℝ × vectors R.c) => L.symm z.2 + z.1.val • origin r)
    fun_prop
  · intro x
    change (target f R.c).symm ((g 0).onePointCongr ((coords e b).symm x)) = _
    have eg : g 0 = L := by
      ext1 y
      change L (y - (0:ℝ) • origin r) = _
      rw [zero_smul,sub_zero]
    rw [eg]; rfl
  · intro x
    change (target f R.c).symm ((g 1).onePointCongr ((coords e b).symm x)) = _
    rw [show g 1 = (Homeomorph.subRight (origin r)).trans L by
      dsimp [g]; rw [one_smul]]
    rfl
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

theorem of_linear (frame : ∀ k, Frame n k)
    (t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (loc : ∀ d, d < n → ∀ (b : Blocks n d) (r : Branch b) (R : Refinement r),
      ∃ A : Axes R, evaluate b.word R.c.word (pureLinear R (frame d) (frame (d+1)) A) =
        ((-1 : ℤ)^r.j.val) • (t d).hom) : StableIncidence n := by
  let a : Radius := ⟨1,zero_lt_one,le_rfl⟩
  apply of_germs a frame t
  rintro d hd b c ⟨r,hr⟩
  let R := Classical.choice (Refinement.exists_chart r)
  change R.c = c at hr
  subst c
  obtain ⟨A,hA⟩ := loc d hd b r R
  exact ⟨affine R _ _ A,⟨affine_germ R _ _ a A ⟨r,rfl⟩ rfl⟩,(translate R _ _ A).trans hA⟩

end Collapse
end Charts
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}

open scoped OnePoint unitInterval
open Topology

namespace Reflection
open Additivity
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

structure Clock where
  run : I → I
  cont : Continuous run
  start : run 0 = 0 ∨ run 0 = 1
  finish : run 1 = 0 ∨ run 1 = 1

variable (X : Spaces.Objects.{0})

def act (a : Clock) : BasedMap (sus X).val (sus X).val :=
  suspDesc (X := X.val) (Y := suspension X.val)
    ⟨fun z => suspMk X.val (a.run z.1) z.2,
      (continuous_suspMk _).comp ((a.cont.comp continuous_fst).prodMk continuous_snd)⟩
    (by
      intro z h
      apply suspMk_eq_point
      rcases h with h|h|h
      · rw [h]; exact a.start.imp id Or.inl
      · rw [h]; exact a.finish.imp id Or.inl
      · exact Or.inr (Or.inr h))

def interpolate (a b : Clock) (h : a.run 0 = b.run 0) (k : a.run 1 = b.run 1)
    (t : I) : Clock where
  run x := ⟨(1-t.val)*(a.run x).val + t.val*(b.run x).val, by
    have ht := sub_nonneg.mpr t.property.2
    constructor
    · exact add_nonneg (mul_nonneg ht (a.run x).property.1)
        (mul_nonneg t.property.1 (b.run x).property.1)
    · nlinarith [mul_le_mul_of_nonneg_left (a.run x).property.2 ht,
        mul_le_mul_of_nonneg_left (b.run x).property.2 t.property.1]⟩
  cont := by have := a.cont; have := b.cont; fun_prop
  start := by
    rcases b.start with e|e
    · left; ext1; dsimp; rw [h,e]; simp
    · right; ext1; dsimp; rw [h,e]; simp
  finish := by
    rcases b.finish with e|e
    · left; ext1; dsimp; rw [k,e]; simp
    · right; ext1; dsimp; rw [k,e]; simp

abbrev actionMap (a : Clock) := Additivity.lift (X := sus X) (Y := sus X) (act X a)

lemma same (a b : Clock) (h : a.run 0 = b.run 0) (k : a.run 1 = b.run 1) :
    actionMap X a = actionMap X b := by
  let H : I × (sus X).val → (sus X).val :=
    fun z => act X (interpolate a b h k z.1) z.2
  have hc : Continuous H := by
    have q : IsQuotientMap (fun z : I × X.val => suspMk X.val z.1 z.2) :=
      isQuotientMap_quot_mk
    apply q.continuous_lift_prod_right
    apply (continuous_suspMk X.val).comp
      (Continuous.prodMk (f := fun z : I × I × X.val => (interpolate a b h k z.1).run z.2.1)
        ?_ continuous_snd.snd)
    have ha := a.cont
    have hb := b.cont
    unfold interpolate
    dsimp
    fun_prop
  apply fmapHt (X := sus X) (Y := sus X)
  apply Cofiber.hom
  apply Cofiber.rel ⟨H,hc⟩
  · intro y
    refine Quot.inductionOn y fun p => ?_
    change suspMk X.val ((interpolate a b h k 0).run p.1) p.2 = suspMk _ (a.run p.1) p.2
    congr 1
    ext1; simp [interpolate]
  · intro y
    refine Quot.inductionOn y fun p => ?_
    change suspMk X.val ((interpolate a b h k 1).run p.1) p.2 = suspMk _ (b.run p.1) p.2
    congr 1
    ext1; simp [interpolate]
  · exact fun t => (act X (interpolate a b h k t)).point_eq

def forward : Clock := ⟨id,continuous_id,.inl rfl,.inr rfl⟩
def backward : Clock := ⟨σ,unitInterval.continuous_symm,.inr unitInterval.symm_zero,
  .inl unitInterval.symm_one⟩
def pause : Clock := ⟨fun _ => 0,continuous_const,.inl rfl,.inl rfl⟩

def double (t : I) : I := ⟨min (2*t.val) 1,
  le_min (by linarith [t.property.1]) zero_le_one,min_le_right _ _⟩

lemma db0 : double 0 = 0 := by ext1; simp [double]
lemma db1 : double 1 = 1 := by ext1; norm_num [double]
lemma dbcont : Continuous double := by unfold double; fun_prop

def early : Clock := ⟨double,dbcont,.inl db0,.inr db1⟩
def late : Clock := ⟨fun t => double (σ t),dbcont.comp unitInterval.continuous_symm,
  .inr (by rw [unitInterval.symm_zero,db1]),.inl (by rw [unitInterval.symm_one,db0])⟩
def tent : Clock := ⟨fun t => min (double t) (double (σ t)),
  dbcont.min (dbcont.comp unitInterval.continuous_symm),
  .inl (by rw [unitInterval.symm_zero,db1,db0,min_eq_left zero_le_one]),
  .inl (by rw [unitInterval.symm_one,db1,db0,min_eq_right zero_le_one])⟩

lemma forward_id : actionMap X forward = 𝟙 _ := by
  refine Eq.trans ?_ (fmapId (sus X))
  apply congrArg (Additivity.lift (X := sus X) (Y := sus X))
  apply BasedMap.ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

lemma pause_zero : actionMap X pause = 0 := by
  refine Eq.trans ?_ (Additivity.zero_map (X := sus X) (Y := sus X))
  apply congrArg (Additivity.lift (X := sus X) (Y := sus X))
  apply BasedMap.ext
  intro x
  exact Quot.inductionOn x fun p => Cofiber.susZero _ p.2

lemma act_mk (a : Clock) (t : I) (x : X.val) :
    act X a (suspMk X.val t x) = suspMk X.val (a.run t) x := rfl

theorem backward_neg (B : Bouquet Bool (sus X)) :
    actionMap X backward = -𝟙 _ := by
  let g : Bool → BasedMap (sus X).val (sus X).val := fun i =>
    if i then act X early else act X late
  have eq : actionMap X tent = actionMap X early + actionMap X late := by
    refine (disjoint_sum (X := sus X) B (act X tent) g ?_).trans ?_
    rotate_left
    · rw [Fintype.sum_bool]; rfl
    intro y
    refine Quot.inductionOn y fun p => ?_
    rcases p with ⟨t,x⟩
    change _ ∨ ∃ i, act X tent (suspMk X.val t x) = g i (suspMk X.val t x) ∧
      ∀ j, j ≠ i → g j (suspMk X.val t x) = (sus X).val.point
    rcases le_total t.val (1/2) with ht|ht
    · have e : double (σ t) = 1 := by
        ext1
        change min (2*(1-t.val)) 1 = 1
        exact min_eq_right (by linarith)
      refine Or.inr ⟨true,?_,?_⟩
      · change suspMk X.val (min (double t) (double (σ t))) x = suspMk X.val (double t) x
        rw [e,min_eq_left (show double t ≤ 1 from le_top)]
      · rintro (_|_) hj
        · change suspMk X.val (double (σ t)) x = _
          rw [e]; exact Cofiber.susOne _ _
        · exact False.elim (hj rfl)
    · have e : double t = 1 := by
        ext1
        change min (2*t.val) 1 = 1
        exact min_eq_right (by linarith)
      refine Or.inr ⟨false,?_,?_⟩
      · change suspMk X.val (min (double t) (double (σ t))) x = suspMk X.val (double (σ t)) x
        rw [e,min_eq_right (show double (σ t) ≤ 1 from le_top)]
      · rintro (_|_) hj
        · exact False.elim (hj rfl)
        · change suspMk X.val (double t) x = _
          rw [e]; exact Cofiber.susOne _ _
  have et := same X tent pause (tent.start.resolve_right (by
    change min (double 0) (double (σ 0)) ≠ 1
    rw [db0,min_eq_left (show 0 ≤ double (σ 0) from bot_le)]
    exact zero_ne_one)) (by
      change min (double 1) (double (σ 1)) = 0
      rw [unitInterval.symm_one,db0,min_eq_right (show 0 ≤ double 1 from bot_le)])
  have el := same X late backward (by
    change double (σ 0) = σ 0
    rw [unitInterval.symm_zero,db1]) (by
    change double (σ 1) = σ 1
    rw [unitInterval.symm_one,db0])
  rw [et,pause_zero,same X early forward db0 db1,forward_id,el] at eq
  exact neg_eq_of_add_eq_zero_right eq.symm |>.symm


def mirror (s : Set.Ioo (0 : I) 1) : Set.Ioo (0 : I) 1 :=
  ⟨σ s.val,by
    change 0 < (1:ℝ) - s.val.val ∧ 1 - s.val.val < 1
    have h : 0 < s.val.val ∧ s.val.val < 1 := s.property
    constructor <;> linarith [h.1,h.2]⟩

lemma mirror_interval (s : Set.Ioo (0 : I) 1) :
    intervalHomeo (mirror s) = - intervalHomeo s := by
  let e := orderIsoIooNegOneOne ℝ
  have he (t : Set.Ioo (0 : I) 1) : (e (intervalHomeo t)).val = 2*t.val.val-1 := by
    unfold intervalHomeo
    erw [Homeomorph.trans_apply]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hn (x : ℝ) : (e (-x)).val = -(e x).val := by
    unfold e orderIsoIooNegOneOne
    change (-x)/(1+|-x|) = -(x/(1+|x|))
    rw [abs_neg,neg_div]
  apply e.injective
  apply Subtype.ext
  rw [he,hn,he]
  change 2*(1-s.val.val)-1 = -(2*s.val.val-1)
  ring

open Charts Charts.Collapse

lemma mirror_coord (f : Frame n (d+1)) (c : Blocks n (d+1)) (t : ℝ) (x : vectors c) :
    target f c (act (S n (d+1)) backward ((target f c).symm (OnePoint.some (t,x)))) =
      OnePoint.some (-t,x) := by
  obtain ⟨s,rfl⟩ := intervalHomeo.surjective t
  have he := (target f c).symm_apply_eq.mpr (target_open f c s x).symm
  erw [he,act_mk]
  exact (target_open f c (mirror s) x).trans (by rw [mirror_interval])

def reflect (g : Entry n d) : Entry n d := (act (S n (d+1)) backward).comp g

theorem evaluate_reflect (v : WordsAt n d) (w : WordsAt n (d+1)) (g : Entry n d) :
    evaluate v w (reflect g) = -evaluate v w g := by
  have h := backward_neg (S n (d+1)) (wedge Bool (2*n-(d+1)+1))
  unfold evaluate reflect Additivity.lift
  unfold actionMap Additivity.lift at h
  rw [fmapComp (A := S n d) (X := sus (S n (d+1))) (Y := sus (S n (d+1))),
    h,Preadditive.comp_neg,Category.comp_id,Preadditive.neg_comp,Preadditive.comp_neg]

end Reflection
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}
open scoped OnePoint unitInterval
open Topology
namespace Orientation
open Matrix Matrix.SpecialLinearGroup
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma factor {i j : ι} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    diag2n h a ha = SpecialLinearGroup.transvection h a *
      (SpecialLinearGroup.transvection h.symm (-a⁻¹) *
      (SpecialLinearGroup.transvection h a *
      (SpecialLinearGroup.transvection h (-1) *
      (SpecialLinearGroup.transvection h.symm 1 *
       SpecialLinearGroup.transvection h (-1))))) := by
  ext k l
  rw [diag2n_coe]
  change _ = (Matrix.transvection i j a * (Matrix.transvection j i (-a⁻¹) *
    (Matrix.transvection i j a * (Matrix.transvection i j (-1) *
    (Matrix.transvection j i 1 * Matrix.transvection i j (-1))))) : Matrix ι ι ℝ) k l
  by_cases hi : k = i
  · subst k
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm]
    simp [diagonal_apply,Matrix.transvection,single_apply,Matrix.one_apply,h]
    split_ifs <;> field_simp <;> ring
  · by_cases hj : k = j
    · subst k
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
        transvection_mul_apply_of_ne _ _ _ _ h.symm]
      simp [diagonal_apply,Matrix.transvection,single_apply,Matrix.one_apply,h,h.symm]
      split_ifs <;> field_simp <;> ring
    · simp only [transvection_mul_apply_of_ne _ _ _ _ hi,transvection_mul_apply_of_ne _ _ _ _ hj]
      simp [diagonal_apply, Matrix.transvection, Matrix.one_apply, hi,hj,Ne.symm hi]

lemma joined_shear (i j : ι) (h : i ≠ j) (a : ℝ) :
    Joined 1 (SpecialLinearGroup.transvection h a) := by
  have hc : Continuous (fun x : ℝ => SpecialLinearGroup.transvection h x) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro k l
    simp only [Matrix.transvection, Matrix.add_apply, single_apply]
    split <;> fun_prop
  simpa using (Joined.map (PathConnectedSpace.joined (0:ℝ) a) hc)

lemma joined_sl [Nontrivial ι] (M : SpecialLinearGroup ι ℝ) : Joined 1 M := by
  have mul {A B : SpecialLinearGroup ι ℝ} (x : Joined 1 A) (y : Joined 1 B) :
      Joined 1 (A*B) := by simpa using x.mul y
  apply diagonal_transvection_induction' (fun N => Joined 1 N) M _ joined_shear
    (fun _ _ => mul)
  intro i j h a ha
  rw [factor h a ha]
  repeat' first | apply mul | exact joined_shear _ _ _ _

open Charts Charts.Collapse
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
abbrev Space (n d : ℕ) := Plane (2*n-d)
abbrev Step (n d : ℕ) := Space n d ≃ₗ[ℝ] ℝ × Space n (d+1)
abbrev Bases (n d : ℕ) := ∀ b : Blocks n d, vectors b ≃ₗ[ℝ] Space n d

def frame (e : Bases n d) : Frame n d := fun b => (e b).toContinuousLinearEquiv.toHomeomorph

def out (n d : ℕ) : (sus (S n (d+1))).val ≃ₜ OnePoint (ℝ × Space n (d+1)) :=
  raise (A := (S n (d+1)).val) (E := Space n (d+1))
    (displayCells n (d+1)).single (displayCells n (d+1)).single_pt (Homeomorph.refl _)

lemma out_pt : out n d (sus (S n (d+1))).val.point = ∞ :=
  raise_pt (A := (S n (d+1)).val) (E := Space n (d+1))
    (displayCells n (d+1)).single (displayCells n (d+1)).single_pt (Homeomorph.refl _)

def modelHomeo (e : Step n d) : (S n d).val ≃ₜ (sus (S n (d+1))).val :=
  (displayCells n d).single.trans
    (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr.trans (out n d).symm)

lemma model_pt (e : Step n d) : modelHomeo e (S n d).val.point = (sus (S n (d+1))).val.point := by
  change (out n d).symm (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr
    ((displayCells n d).single (S n d).val.point)) = _
  rw [(displayCells n d).single_pt]
  exact (out n d).symm_apply_eq.mpr out_pt.symm

def modelMap (e : Step n d) : Entry n d :=
  ⟨⟨modelHomeo e,(modelHomeo e).continuous⟩,model_pt e⟩

lemma eq_deg (hd : d < n) (e f : Step n d)
    (he : LinearMap.det (e.trans f.symm).toLinearMap = 1) :
    Additivity.lift (X := S n d) (Y := sus (S n (d+1))) (modelMap e) =
    Additivity.lift (X := S n d) (Y := sus (S n (d+1))) (modelMap f) := by
  let : Nontrivial (Fin (2*n-d)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let m : SpecialLinearGroup (Fin (2*n-d)) ℝ :=
    ⟨LinearMap.toMatrix' (e.trans f.symm).toLinearMap,(LinearMap.det_toMatrix' _).trans he⟩
  obtain ⟨p⟩ := joined_sl m
  let L := f.toContinuousLinearEquiv.toHomeomorph
  let A := fun t : I => (SpecialLinearGroup.toLin' (p t)).toContinuousLinearEquiv.toHomeomorph
  let g := fun t => (A t).trans L
  refine joint_eval (X := S n d) (Y := sus (S n (d+1)))
    (displayCells n d).single (out n d).symm (displayCells n d).single_pt
    ((out n d).symm_apply_eq.mpr out_pt.symm) g ?_ ?_ _ _ ?_ ?_
  · have h : Continuous (fun z : I × Space n d => (p z.1).val) :=
      (p.continuous.comp continuous_fst).subtype_val
    exact L.continuous.comp (h.matrix_mulVec continuous_snd)
  · have h : Continuous (fun z : I × (ℝ × Space n (d+1)) => ((p z.1)⁻¹).val) :=
      (p.continuous.comp continuous_fst).inv.subtype_val
    have q (t : I) (x : Space n d) : (A t).symm x = ((p t)⁻¹).val *ᵥ x := by
      change (SpecialLinearGroup.toLin' (p t))⁻¹ x = SpecialLinearGroup.toLin' ((p t)⁻¹) x
      rw [map_inv]
    change Continuous (fun z : I × (ℝ × Space n (d+1)) => (A z.1).symm (L.symm z.2))
    simp_rw [q]
    exact h.matrix_mulVec (L.symm.continuous.comp continuous_snd)
  · intro x
    have hg : g 0 = L := by
      ext1 v
      change L (SpecialLinearGroup.toLin' (p 0) v) = L v
      rw [p.source,map_one]; rfl
    rw [hg]; rfl
  · intro x
    have hg : g 1 = e.toContinuousLinearEquiv.toHomeomorph := by
      ext1 v
      change f (SpecialLinearGroup.toLin' (p 1) v) = e v
      rw [p.target,SpecialLinearGroup.toLin'_apply]
      change f (Matrix.toLin' (LinearMap.toMatrix' (e.trans f.symm).toLinearMap) v) = _
      rw [Matrix.toLin'_toMatrix']
      exact f.apply_symm_apply _
    rw [hg]; rfl
end Orientation
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}
open scoped OnePoint unitInterval
open Topology
namespace Orientation
open Charts Charts.Collapse
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

section
variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]

def delta (a : E ≃ₗ[ℝ] E) : ℝ := a.toLinearMap.det

lemma dmul (a b : E ≃ₗ[ℝ] E) : delta (a.trans b) = delta b * delta a :=
  LinearMap.det_comp _ _

lemma drefl : delta (LinearEquiv.refl ℝ E) = 1 := LinearMap.det_id

lemma dswap (a : E ≃ₗ[ℝ] F) (b : F ≃ₗ[ℝ] E) :
    delta (a.trans b) = delta (b.trans a) := by
  have h := LinearEquiv.det_conj (a.trans b) a
  have he : (a.symm.trans (a.trans b)).trans a = b.trans a := by
    ext; simp
  rw [he] at h
  exact (LinearEquiv.coe_det _).symm.trans ((congrArg Units.val h.symm).trans
    (LinearEquiv.coe_det _))

lemma dprod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : E ≃ₗ[ℝ] E) (b : F ≃ₗ[ℝ] F) :
    delta (a.prodCongr b) = delta a * delta b := LinearMap.det_prodMap _ _

def flipFirst (E : Type) [AddCommGroup E] [Module ℝ E] : (ℝ × E) ≃ₗ[ℝ] ℝ × E :=
  (LinearEquiv.neg ℝ (M := ℝ)).prodCongr (LinearEquiv.refl ℝ E)

lemma dflip [FiniteDimensional ℝ E] : delta (flipFirst E) = -1 := by
  rw [flipFirst,dprod,drefl,mul_one]
  have he : (LinearEquiv.neg ℝ (M := ℝ)).toLinearMap = LinearMap.mulLeft ℝ (-1 : ℝ) := by
    ext; simp
  rw [delta,he,LinearMap.det_mulLeft]

end

def chart (n d : ℕ) := (displayCells n d).single

lemma out_mk (s : Set.Ioo (0 : I) 1) (x : Space n (d+1)) :
    out n d (suspMk _ s.val ((chart n (d+1)).symm (OnePoint.some x))) =
      OnePoint.some (intervalHomeo s,x) :=
  raise_coord (A := (S n (d+1)).val) (E := Space n (d+1))
    (displayCells n (d+1)).single (displayCells n (d+1)).single_pt
    (Homeomorph.refl _) s _ _ ((chart n (d+1)).apply_symm_apply _)

lemma model_coord (a : Step n d) (x : Space n d) :
    out n d (modelMap a ((chart n d).symm (OnePoint.some x))) = OnePoint.some (a x) := by
  change out n d ((out n d).symm (a.toContinuousLinearEquiv.toHomeomorph.onePointCongr
    (chart n d ((chart n d).symm (OnePoint.some x))))) = _
  erw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  rfl

lemma model_ext (a : Step n d) (g : Entry n d)
    (h : ∀ x : Space n d, out n d (g ((chart n d).symm (OnePoint.some x))) =
      OnePoint.some (a x)) : g = modelMap a := by
  apply BasedMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (chart n d).symm.surjective y
  cases x using OnePoint.rec with
  | infty =>
    have hp : (chart n d).symm ∞ = (S n d).val.point :=
      (chart n d).symm_apply_eq.mpr (displayCells n d).single_pt.symm
    rw [hp,g.point_eq,(modelMap a).point_eq]
  | coe x => exact (out n d).injective ((h x).trans (model_coord a x).symm)

lemma model_flip (a : Step n d) :
    Reflection.reflect (modelMap a) = modelMap (a.trans (flipFirst _)) := by
  apply model_ext
  intro x
  obtain ⟨t,z,eq⟩ : ∃ t z, a x = (t,z) := ⟨_,_,rfl⟩
  obtain ⟨s,rfl⟩ := intervalHomeo.surjective t
  have h := model_coord a x
  rw [eq] at h
  have hx := (out n d).injective (h.trans (out_mk s z).symm)
  change out n d (Reflection.act (S n (d+1)) Reflection.backward
    (modelMap a ((chart n d).symm (OnePoint.some x)))) = OnePoint.some (flipFirst _ (a x))
  erw [hx,Reflection.act_mk,eq]
  exact (out_mk (Reflection.mirror s) z).trans (by rw [Reflection.mirror_interval]; rfl)

lemma signed_eval (hd : d < n) (v : WordsAt n d) (w : WordsAt n (d+1))
    (a f : Step n d) (k : ℕ) (h : delta (a.trans f.symm) = (-1:ℝ)^k) :
    evaluate v w (modelMap a) = ((-1:ℤ)^k) • evaluate v w (modelMap f) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,one_smul]
    unfold evaluate
    rw [eq_deg hd a f (h.trans (pow_zero _))]
  | succ k ih =>
    have he : delta ((a.trans (flipFirst _)).trans f.symm) = (-1:ℝ)^k := by
      rw [dswap]
      change delta ((f.symm.trans a).trans (flipFirst _)) = _
      rw [dmul,dflip,← dswap,h,pow_succ]; ring
    have hh := ih _ he
    rw [← model_flip,Reflection.evaluate_reflect] at hh
    rw [pow_succ,mul_neg_one,neg_smul,← hh,neg_neg]

variable {b : Blocks n d} {r : Branch b} (R : Refinement r)
    (e : Bases n d) (f : Bases n (d+1)) (A : Axes R)

def matrixStep : Step n d :=
  ((e b).symm.trans (linear R A)).trans ((LinearEquiv.refl ℝ ℝ).prodCongr (f R.c))

lemma chart_coord (x : vectors b) :
    (chart n d).symm (OnePoint.some (e b x)) = Collapse.coords (frame e) b (OnePoint.some x) := rfl

lemma pure_eq :
    pureLinear R (frame e) (frame f) A = modelMap (matrixStep R e f A) := by
  apply model_ext
  intro x
  obtain ⟨y,rfl⟩ := (e b).surjective x
  obtain ⟨t,z,he⟩ : ∃ t z, linear R A y = (t,z) := ⟨_,_,rfl⟩
  obtain ⟨s,rfl⟩ := intervalHomeo.surjective t
  have h : matrixStep R e f A (e b y) = (intervalHomeo s,f R.c z) := by
    change ((linear R A ((e b).symm (e b y))).1, f R.c (linear R A ((e b).symm (e b y))).2) = _
    rw [LinearEquiv.symm_apply_apply,he]
  have h' : pureLinear R (frame e) (frame f) A (Collapse.coords (frame e) b (OnePoint.some y)) =
      suspMk _ s.val (Collapse.coords (frame f) R.c (OnePoint.some z)) := by
    apply (target (frame f) R.c).injective
    erw [target_open]
    let g := (linear R A).toContinuousLinearEquiv.toHomeomorph
    change target (frame f) R.c ((target (frame f) R.c).symm (g.onePointCongr
      ((Collapse.coords (frame e) b).symm (Collapse.coords (frame e) b (OnePoint.some y))))) = _
    erw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
    exact congrArg OnePoint.some he
  erw [chart_coord,h',h]
  exact out_mk s (f R.c z)

def common (v : WordsAt n d) (w : WordsAt n (d+1)) (a : Step n d) :
    cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)) :=
  source v ≪≫ transportW (S n d).property (sus (S n (d+1))).property
    (modelHomeo a) (model_pt a) ≪≫ sigmaW (S n (d+1)) ≪≫ T.functor.mapIso (source w).symm

lemma common_hom (v v' : WordsAt n d) (w w' : WordsAt n (d+1)) (a : Step n d) :
    (common v w a).hom = evaluate v' w' (modelMap a) := by rfl

theorem of_determinants (bases : ∀ d, Bases n d)
    (steps : ∀ d, d < n → Step n d)
    (h : ∀ d (hd : d < n) (b : Blocks n d) (r : Branch b) (R : Refinement r),
      delta ((matrixStep R (bases d) (bases (d+1)) (chooseAxes R)).trans
        (steps d hd).symm) = (-1:ℝ)^r.j.val) : StableIncidence n := by
  classical
  let t := fun d => if H : d < n ∧ Nonempty (WordsAt n d × WordsAt n (d+1)) then
      common H.2.some.1 H.2.some.2 (steps d H.1) else sphereStep n d
  apply of_linear (fun k => frame (bases k)) t
  intro d hd b r R
  refine ⟨chooseAxes R,?_⟩
  have H : d < n ∧ Nonempty (WordsAt n d × WordsAt n (d+1)) := ⟨hd,⟨b.word,R.c.word⟩⟩
  rw [pure_eq,show t d = _ from dite_eq_left H,common_hom _ b.word _ R.c.word]
  exact signed_eval hd _ _ _ _ _ (h d hd b r R)
end Orientation
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}
open scoped OnePoint unitInterval
open Topology
namespace Orientation
open Charts Charts.Collapse
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

lemma dnonzero (e : E ≃ₗ[ℝ] E) : delta e ≠ 0 := by
  rw [delta,← LinearEquiv.coe_det]
  exact Units.ne_zero _

lemma dconj (a : E ≃ₗ[ℝ] F) (b : F ≃ₗ[ℝ] F) :
    delta ((a.trans b).trans a.symm) = delta b := by
  rw [dswap]
  congr 1
  ext x; simp

lemma dinv (a : E ≃ₗ[ℝ] E) (ha : delta a = 1) : delta a.symm = 1 := by
  have h := dmul a a.symm
  rw [LinearEquiv.self_trans_symm,drefl,ha,mul_one] at h
  exact h.symm

lemma triangular [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : (E × F) ≃ₗ[ℝ] E × F) (a : E ≃ₗ[ℝ] E) (b : F ≃ₗ[ℝ] F)
    (hl : ∀ x, (u (x,0)).1 = a x) (hr : ∀ z, (u z).2 = b z.2) :
    delta u = delta a * delta b := by
  classical
  let c := Module.Free.chooseBasis ℝ E
  let d := Module.Free.chooseBasis ℝ F
  let M := LinearMap.toMatrix (c.prod d) (c.prod d) u.toLinearMap
  have h : M = Matrix.fromBlocks (LinearMap.toMatrix c c a.toLinearMap)
      (M.submatrix Sum.inl Sum.inr) 0 (LinearMap.toMatrix d d b.toLinearMap) := by
    ext (i|i) (j|j)
    · have hj : c.prod d (Sum.inl j) = (c j,0) := by ext <;> simp
      simp [M,LinearMap.toMatrix_apply,hj,hl]
    · rfl
    · simp [M,LinearMap.toMatrix_apply,hr]
    · simp [M,LinearMap.toMatrix_apply,hr]
  unfold delta
  unfold M at h
  erw [← LinearMap.det_toMatrix (c.prod d),h,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

lemma lower [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    delta ((LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ F) f) = 1 := by
  let c := LinearEquiv.prodComm ℝ F E
  rw [← dconj c,triangular _ (LinearEquiv.refl ℝ F) (LinearEquiv.refl ℝ E) _ _,
    drefl,drefl,one_mul]
  · intro x
    change x + f 0 = x
    simp
  · intro x; rfl
end

lemma dperm (p : Equiv.Perm (Fin n)) :
    delta (permute p) = (Equiv.Perm.sign p : ℤ) := by
  rw [delta,← LinearMap.det_toMatrix']
  have h : LinearMap.toMatrix' (permute p).toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix p id := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (Pi.single j 1 : Fin n → ℝ) (p i) = _
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [h,Matrix.det_permute,Matrix.det_one,mul_one]

lemma dpair (p : Equiv.Perm (Fin n)) :
    delta ((permute p).prodCongr (permute p)) = 1 := by
  rw [dprod,dperm,← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
  simp

abbrev cons (d : ℕ) : (ℝ × Plane d) ≃ₗ[ℝ] Plane (d+1) :=
  Fin.consLinearEquiv ℝ (fun _ => ℝ)

def insert (d : ℕ) : (Plane d × ℝ) ≃ₗ[ℝ] Plane (d+1) :=
  ((LinearEquiv.prodComm ℝ _ _).trans (flipFirst _)).trans (cons d)

variable {b : Blocks n d}
def adjust (r : Branch b) : ℝ →ₗ[ℝ] Plane d where
  toFun t i := -t * r.ind (b.anchor i)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

def changeOrigin (r : Branch b) : (ℝ × Plane d) ≃ₗ[ℝ] ℝ × Plane d :=
  ((LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ (Plane d)) (adjust r)).trans
    { toFun := fun z => (z.1 + z.2 r.j,z.2)
      invFun := fun z => (z.1 - z.2 r.j,z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp [mul_add] }

lemma dchange (r : Branch b) : delta (changeOrigin r) = 1 := by
  rw [changeOrigin,dmul,lower,mul_one,triangular _ (LinearEquiv.refl ℝ ℝ)
    (LinearEquiv.refl ℝ (Plane d)) _ _,drefl,drefl,one_mul]
  · intro x; simp
  · intro z; rfl

def rearrange (r : Branch b) : Plane (d+1) ≃ₗ[ℝ] Plane (d+1) :=
  (((cons d).symm.trans (changeOrigin r)).trans (cons d)).trans
    (permute r.j.castSucc.cycleRange)

lemma drearrange (r : Branch b) : delta (rearrange r) = (-1:ℝ)^r.j.val := by
  rw [rearrange,dmul,dperm,Fin.sign_cycleRange,Fin.val_castSucc,
    show delta (((cons d).symm.trans (changeOrigin r)).trans (cons d)) = 1 from
      (dconj (cons d).symm _).trans (dchange r)]
  simp

lemma arrange_eval (r : Branch b) (x : Plane d) (t : ℝ) (i : Fin n) :
    rearrange r (insert d (x,t)) (r.rank i) =
      x (b.col i) + t * (r.ind (b.anchor (b.col i)) - r.ind i) := by
  let y := fun k : Fin d => x k + -(-t) * r.ind (b.anchor k)
  have ha : rearrange r (insert d (x,t)) (r.rank i) =
      (Fin.cons (-t + y r.j) y : Plane (d+1)) (r.j.castSucc.cycleRange (r.rank i)) := by
    unfold rearrange insert
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  rw [ha]
  by_cases hi : i ∈ r.left
  · have hc := mem_column.mp (r.sub hi)
    simp [Branch.rank,hi,hc,Branch.ind,y]
    split <;> ring
  · by_cases h : b.col i < r.j
    · have he : r.j.castSucc.cycleRange (b.col i).castSucc = (b.col i).succ :=
        Fin.ext (Fin.coe_cycleRange_of_lt (Fin.castSucc_lt_castSucc_iff.mpr h))
      rw [Branch.rank,ite_eq_left (.inl h),he]
      simp [y,Branch.ind,hi]
    · have he : r.j.castSucc < (b.col i).succ := by change r.j.val < (b.col i).val + 1; omega
      rw [Branch.rank,ite_eq_right (not_or.mpr ⟨h,hi⟩),Fin.cycleRange_of_gt he]
      simp [y,Branch.ind,hi]

abbrev Whole (n : ℕ) := Plane n × Plane n
abbrev Total (n d : ℕ) := Plane d × Space n d

def ambient (b : Blocks n d) : (Plane d × vectors b) ≃ₗ[ℝ] Whole n where
  toFun x := (fun i => x.1 (b.col i) + b.offset x.2.1 i,x.2.2)
  invFun z := (z.1 ∘ b.anchor,fun i => z.1 i - z.1 (b.anchor (b.col i)),z.2)
  left_inv x := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j; simp
    · funext i; simp
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ Set.range b.anchor
    · obtain ⟨j,rfl⟩ := hi
      simp
    · simp [Blocks.offset,hi]
  map_add' x y := by
    refine Prod.ext ?_ rfl
    funext i
    change x.1 (b.col i) + y.1 (b.col i) + Refinement.coord b i (x.2.1 + y.2.1) =
      x.1 (b.col i) + Refinement.coord b i x.2.1 + (y.1 (b.col i) + Refinement.coord b i y.2.1)
    rw [map_add]; ring
  map_smul' t x := by
    refine Prod.ext ?_ rfl
    funext i
    change t * x.1 (b.col i) + Refinement.coord b i (t • x.2.1) =
      t * (x.1 (b.col i) + Refinement.coord b i x.2.1)
    rw [map_smul,smul_eq_mul,mul_add]

def reference (n d : ℕ) (hd : d ≤ n) : Total n d ≃ₗ[ℝ] Whole n :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp only [Total,Whole,Space,Plane,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega)

def bundle (b : Blocks n d) (e : vectors b ≃ₗ[ℝ] Space n d) : Total n d ≃ₗ[ℝ] Whole n :=
  ((LinearEquiv.refl ℝ _).prodCongr e.symm).trans (ambient b)

def gather (n d : ℕ) : (Plane d × ℝ × Space n (d+1)) ≃ₗ[ℝ] Total n (d+1) :=
  (LinearEquiv.prodAssoc ℝ _ _ _).symm.trans ((insert d).prodCongr (LinearEquiv.refl ℝ _))

def advance (a : Step n d) : Total n d ≃ₗ[ℝ] Total n (d+1) :=
  ((LinearEquiv.refl ℝ _).prodCongr a).trans (gather n d)

lemma normalize {u : Total n d ≃ₗ[ℝ] Total n d} (hp : 0 < 2*n-d) :
    ∃ s : Space n d ≃ₗ[ℝ] Space n d,
      delta (((LinearEquiv.refl ℝ (Plane d)).prodCongr s).trans u) = 1 := by
  let k := 2*n-d-1
  let q : Space n d ≃ₗ[ℝ] ℝ × Plane k := LinearEquiv.ofFinrankEq _ _ (by
    simp [Space,Plane,k,Module.finrank_prod]; omega)
  let w := (delta u)⁻¹
  have hw : w ≠ 0 := inv_ne_zero (dnonzero u)
  let m := LinearEquiv.smulOfNeZero ℝ ℝ w hw
  have dm : delta m = w := by
    change LinearMap.det (LinearMap.mulLeft ℝ w) = _
    exact LinearMap.det_mulLeft _
  refine ⟨(q.trans (m.prodCongr (LinearEquiv.refl ℝ _))).trans q.symm,?_⟩
  rw [dmul,dprod,drefl,one_mul,dconj,dprod,dm,drefl,mul_one]
  exact mul_inv_cancel₀ (dnonzero u)

lemma bases_exist (hn : 0 < n) (b : Blocks n d) :
    ∃ e : vectors b ≃ₗ[ℝ] Space n d,
      delta ((bundle b e).trans (reference n d (word_bound b.word)).symm) = 1 := by
  have hd := word_bound b.word
  let v : vectors b ≃ₗ[ℝ] Space n d := LinearEquiv.ofFinrankEq _ _ (by
    simp only [vectors,Space,Plane,Blocks.Normal,Module.finrank_prod,Module.finrank_pi,
      Nat.card_fin,← Nat.card_eq_fintype_card,b.free_card]
    omega)
  obtain ⟨s,hs⟩ := normalize (u := (bundle b v).trans (reference n d hd).symm) (by omega)
  exact ⟨v.trans s.symm,hs⟩

lemma step_exists (hd : d < n) :
    ∃ a : Step n d, delta (((advance a).trans (reference n (d+1) hd)).trans
      (reference n d hd.le).symm) = 1 := by
  let v : Step n d := LinearEquiv.ofFinrankEq _ _ (by
    simp [Space,Plane,Module.finrank_prod]; omega)
  obtain ⟨s,hs⟩ := normalize (u := ((advance v).trans (reference n (d+1) hd)).trans
    (reference n d hd.le).symm) (by omega)
  exact ⟨s.trans v,hs⟩
end Orientation
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees
open TriangleSpec JamesPowerOperationsSpec Exactness
open _root_.IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
attribute [local instance] freeFintype
variable {n d : ℕ}
open scoped OnePoint unitInterval
open Topology
namespace Orientation
open Charts Charts.Collapse
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d
local instance : Preadditive stableCategory.{0} := Triangles.additive.choose

section
variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]

def ratio (a b : E ≃ₗ[ℝ] F) := delta (a.trans b.symm)

lemma ratio_self (a : E ≃ₗ[ℝ] F) : ratio a a = 1 := by
  rw [ratio,LinearEquiv.self_trans_symm,drefl]

lemma ratio_chain (a b c : E ≃ₗ[ℝ] F) :
    ratio a c = ratio b c * ratio a b := by
  unfold ratio
  rw [← dmul]
  congr 1
  ext x; simp

lemma ratio_comp (a b : E ≃ₗ[ℝ] F) (u v : F ≃ₗ[ℝ] G) :
    ratio (a.trans u) (b.trans v) = ratio a b * ratio u v := by
  rw [ratio_chain _ (a.trans v)]
  have h : ratio (a.trans v) (b.trans v) = ratio a b := by
    unfold ratio
    congr 1
    ext x; simp
  rw [h]
  have k : ratio (a.trans u) (a.trans v) = ratio u v :=
    dconj a (u.trans v.symm)
  rw [k]

end

variable {b : Blocks n d} {r : Branch b} (R : Refinement r)
    (e : Bases n d) (f : Bases n (d+1)) (A : Axes R)

def pairMap (R : Refinement r) := (permute R.perm).prodCongr (permute R.perm)

def transition : Total n d ≃ₗ[ℝ] Total n (d+1) :=
  ((bundle b (e b)).trans (pairMap R)).trans (bundle R.c (f R.c)).symm

lemma transition_snd (x : Plane d) (v : vectors b) :
    (transition R e f (x,e b v)).2 = f R.c (linear R A v).2 := by
  unfold transition bundle
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_apply,LinearEquiv.symm_apply_apply]
  rw [linear_apply]
  apply congrArg (f R.c)
  refine Prod.ext ?_ rfl
  funext i
  let j := R.c.anchor (R.c.col i)
  have h : b.col (R.perm i) = b.col (R.perm j) :=
    ((R.refined_eq i j).mp (by simp [j])).1
  change (x (b.col (R.perm i)) + b.offset v.1 (R.perm i)) -
    (x (b.col (R.perm j)) + b.offset v.1 (R.perm j)) =
    b.offset v.1 (R.perm i) - b.offset v.1 (R.perm j)
  rw [h]; ring

lemma transition_fst (x : Plane d) (t : ℝ) :
    (transition R e f (x,e b (t • r.vector,0))).1 =
      rearrange r (insert d (x,t)) := by
  unfold transition bundle
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_apply,LinearEquiv.symm_apply_apply]
  funext k
  let i := R.perm (R.c.anchor k)
  have he : r.rank i = k := (congrFun R.columns (R.c.anchor k)).trans (R.c.col_anchor k)
  change x (b.col i) + Refinement.coord b i (t • r.vector) = _
  rw [map_smul,smul_eq_mul,← he,arrange_eval]
  exact congrArg (fun u => x (b.col i) + t*u) (r.offset i)

lemma advance_apply (x : Plane d) (v : vectors b) :
    advance (matrixStep R e f A) (x,e b v) =
      (insert d (x,(linear R A v).1), f R.c (linear R A v).2) := by
  change (insert d (x,(linear R A ((e b).symm (e b v))).1),
    f R.c (linear R A ((e b).symm (e b v))).2) = _
  rw [LinearEquiv.symm_apply_apply]

lemma ratio_split :
    ratio (transition R e f) (advance (matrixStep R e f A)) = (-1:ℝ)^r.j.val := by
  let g := advance (matrixStep R e f A)
  have h : ratio (transition R e f) g = delta (g.symm.trans (transition R e f)) :=
    dswap _ _
  refine h.trans ?_
  rw [triangular _ (rearrange r) (LinearEquiv.refl ℝ _) _ _,drearrange,drefl,mul_one]
  · intro z
    obtain ⟨⟨x,t⟩,rfl⟩ := (insert d).surjective z
    have he : linear R A (t • r.vector,0) = (t,0) := by
      have hr : linear R A (r.vector,0) = (1,0) := by
        rw [linear_apply,← A.second,A.direction]; rfl
      have hx := map_smul (linear R A) t (r.vector,0)
      rw [hr] at hx
      simpa using hx
    have hz : g (x,e b (t • r.vector,0)) = (insert d (x,t),0) := by
      unfold g
      rw [advance_apply,he]; simp
    change (transition R e f (g.symm (insert d (x,t),0))).1 = _
    rw [g.symm_apply_eq.mpr hz.symm,transition_fst]
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := g.surjective z
    obtain ⟨v,rfl⟩ := (e b).surjective y
    change (transition R e f (g.symm (g (x,e b v)))).2 = (g (x,e b v)).2
    rw [g.symm_apply_apply,transition_snd R e f A]
    unfold g
    rw [advance_apply]

lemma ratio_advance (a k : Step n d) :
    ratio (advance a) (advance k) = ratio a k := by
  rw [advance,advance,ratio_comp,ratio_self,mul_one]
  change delta ((LinearEquiv.refl ℝ (Plane d)).prodCongr (a.trans k.symm)) = _
  rw [dprod,drefl,one_mul]; rfl

lemma normalized_transition (hd : d < n) (k : Step n d)
    (he : ratio (bundle b (e b)) (reference n d hd.le) = 1)
    (hf : ratio (bundle R.c (f R.c)) (reference n (d+1) hd) = 1)
    (hk : ratio ((advance k).trans (reference n (d+1) hd)) (reference n d hd.le) = 1) :
    ratio (transition R e f) (advance k) = 1 := by
  have h : (transition R e f).trans (bundle R.c (f R.c)) =
      (bundle b (e b)).trans (pairMap R) := by
    ext x <;> simp [transition]
  have hp : ratio (pairMap R) (LinearEquiv.refl ℝ (Whole n)) = 1 := dpair R.perm
  have hq : ratio ((transition R e f).trans (bundle R.c (f R.c)))
      (reference n d hd.le) = 1 := by
    rw [h]
    exact (ratio_comp (bundle b (e b)) (reference n d hd.le) (pairMap R)
      (LinearEquiv.refl ℝ (Whole n))).trans (by rw [he,hp,one_mul])
  rw [ratio_chain _ ((advance k).trans (reference n (d+1) hd)),hk,one_mul,
    ratio_comp,hf,mul_one] at hq
  exact hq

lemma matrix_sign (hd : d < n) (k : Step n d)
    (he : ratio (bundle b (e b)) (reference n d hd.le) = 1)
    (hf : ratio (bundle R.c (f R.c)) (reference n (d+1) hd) = 1)
    (hk : ratio ((advance k).trans (reference n (d+1) hd)) (reference n d hd.le) = 1) :
    ratio (matrixStep R e f A) k = (-1:ℝ)^r.j.val := by
  have eq := normalized_transition R e f hd k he hf hk
  rw [ratio_chain _ (advance (matrixStep R e f A)),ratio_split,ratio_advance] at eq
  apply mul_right_cancel₀ (pow_ne_zero r.j.val (show (-1:ℝ) ≠ 0 by norm_num))
  rw [eq,← mul_pow,neg_one_mul,neg_neg,one_pow]

end Orientation
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence.Degrees

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence
open Degrees Degrees.Orientation

theorem stableIncidence (n : ℕ) (hn : 0 < n) : StableIncidence n := by
  let bases : ∀ d, Orientation.Bases n d := fun _ b => (bases_exist hn b).choose
  let steps := fun d (hd : d < n) => (step_exists hd).choose
  apply of_determinants bases steps
  intro d hd b r R
  exact matrix_sign R (bases d) (bases (d+1)) (Charts.Collapse.chooseAxes R) hd (steps d hd)
    (bases_exist hn b).choose_spec (bases_exist hn R.c).choose_spec (step_exists hd).choose_spec

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence

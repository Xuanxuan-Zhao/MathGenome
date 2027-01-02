import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesWeights

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesWeights
open TriangleSpec JamesSplittingSpec JamesWeightsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Insertion
abbrev Sites (n : ℕ) := {z : Fin n → ℝ × ℝ // Function.Injective z}
end Insertion
namespace Columns
def wt : List ℕ → ℕ
  | [] => 0
  | a::l => (a+1) + wt l

lemma length_le (l : List ℕ) : l.length ≤ wt l := by
  induction l with
  | nil => simp [wt]
  | cons a l ih => simp only [List.length_cons,wt]; omega

lemma mem_lt {a : ℕ} {l : List ℕ} (h : a ∈ l) : a < wt l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [wt]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem finite_words (n : ℕ) : Finite {l // wt l = n} := by
  let code (w : {l // wt l = n}) : Fin (n+1) × (Fin n → Fin (n+1)) :=
    (⟨w.val.length,by have := length_le w.val; have := w.property; omega⟩,
      fun i => if h : i.val < w.val.length then
        ⟨w.val[i.val],by
          have := mem_lt (List.getElem_mem (l := w.val) h)
          rw [w.property] at this
          omega⟩ else 0)
  refine Finite.of_injective code ?_
  intro w v he
  have e : w.val.length = v.val.length := congrArg (fun z => z.1.val) he
  refine Subtype.ext (List.ext_getElem e ?_)
  intro i hi hj
  let k : Fin n := ⟨i,by have := length_le w.val; have := w.property; omega⟩
  have eq := congrArg (fun z => (z.2 k).val) he
  simpa [code,k,hi,hj] using eq

def Index (n : ℕ) (relat : Bool) (i : ℕ) :=
  {w : List ℕ // wt w = n ∧ w.length + i = n ∧ (relat = true → ∀ l, w ≠ 0 :: l)}

variable {n i p : ℕ} {relat : Bool} {R : Type} [CommRing R]

instance : Finite (Index n relat i) := by
  have := finite_words n
  exact Finite.of_injective (fun w : Index n relat i =>
    (⟨w.val,w.property.1⟩ : {w // wt w = n})) (fun _ _ e => Subtype.ext (congrArg (fun w : {l // wt l = n} => w.val) e))
open Topology Filter
open Insertion JamesSplittingSpec JamesWeightsSpec JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
set_option maxHeartbeats 800000
variable {n r i : ℕ} {b : Bool}
def coords (z : Sites n) := Finset.univ.image (fun i => (z.val i).1)

/-- There is a unique site strictly to the left of all the others. -/
def Leader (z : Sites n) := ∃ j, ∀ k, k ≠ j → (z.val j).1 < (z.val k).1
def allowed (b : Bool) (i : ℕ) (z : Sites n) :=
  n < (coords z).card + i ∨ b = true ∧ Leader z

def allowedRaw (b : Bool) (i : ℕ) : Raw n (Spaces.sphere r) → Prop
  | .inl (z,_) => allowed b i z
  | .inr _ => True

abbrev Pieces (n r : ℕ) (b : Bool) (i : ℕ) :=
  {u : Raw n (Spaces.sphere r) // allowedRaw b i u}

def image (u : Pieces n r b i) : power n r := Quot.mk _ u.val

def Stage (n r : ℕ) (b : Bool) (i : ℕ) : BasedSpace.{0} :=
  based (Quot (fun x y : Pieces n r b i => image x = image y))
    (Quot.mk _ ⟨.inr (),trivial⟩)

def q (u : Pieces n r b i) : Stage n r b i := Quot.mk _ u

lemma quotient_q (n r : ℕ) (b : Bool) (i : ℕ) :
    IsQuotientMap (q (n := n) (r := r) (b := b) (i := i)) := isQuotientMap_quot_mk

lemma monotone_raw {u : Raw n (Spaces.sphere r)} (h : allowedRaw b i u) :
    allowedRaw b (i+1) u := by
  rcases u with ⟨z,x⟩|_
  · exact Or.imp_left (fun e => by omega) h
  · trivial

def nextPiece (u : Pieces n r b i) : Pieces n r b (i+1) := ⟨u.val,monotone_raw u.property⟩

def step (n r : ℕ) (b : Bool) (i : ℕ) : BasedMap (Stage n r b i) (Stage n r b (i+1)) :=
  ⟨⟨Quot.lift (q ∘ nextPiece) (fun _ _ h => Quot.sound h),
    continuous_quot_lift _ ((quotient_q _ _ _ _).continuous.comp
      (continuous_subtype_val.subtype_mk _))⟩,rfl⟩

open Sequential (suspensionSpectrumOf)
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval

abbrev objAt (c : ∀ j, IsCGWH (Stage n r b j)) (j : ℕ) : Spaces.Objects.{0} :=
  ⟨_,c j⟩

def u (c : ∀ j, IsCGWH (Stage n r b j)) (j : ℕ) :=
  freeMap (X := objAt c j) (Y := objAt c (j+1)) (step n r b j)

def B (c : ∀ j, IsCGWH (Stage n r b j)) (j : ℕ) : CatSp :=
  L.obj (convenientMappingCofiber (u c j))

def iter (T : CatSp ≌ CatSp) (S : CatSp) : ℕ → CatSp
  | 0 => S
  | j+1 => T.functor.obj (iter T S j)

def diskSphere (X : Spaces.Objects.{0}) : ℕ → Spaces.Objects.{0}
  | 0 => X
  | j+1 => ⟨suspension (diskSphere X j).val, suspension_isCGWH _ (diskSphere X j).property⟩

def evaluate (X : Spaces.Objects.{0}) : ∀ j, (Fin j → I) → X.val → (diskSphere X j).val
  | 0,_,x => x
  | j+1,t,x => suspMk _ (t 0) (evaluate X j (fun k => t k.succ) x)

/-- Slots in the word, in column order. Each group starts with a fixed
point. The other abscissae vary independently in increasing slot order. -/
structure Layout (w : Index n b i) where
  col : Fin n → Fin w.val.length
  sorted : Monotone col
  sizes : ∀ k, (Finset.univ.filter fun j => col j = k).card = w.val.get k + 1
  moving : Fin i → Fin n
  ordered : StrictMono moving
  moves : ∀ j, j ∈ Set.range moving ↔ ∃ k, k < j ∧ col k = col j

def NormalDisk {w : Index n b i} (a : Layout w) (t : Fin i → I) (z : Sites n) : Prop :=
  (∀ j, (z.val j).2 = (j.val : ℝ)) ∧
  (∀ j, j ∉ Set.range a.moving → (z.val j).1 = 4 * (a.col j).val) ∧
  ∀ k, (z.val (a.moving k)).1 = 4 * (a.col (a.moving k)).val + (t k : ℝ) - 1/2

def radius (t : Fin i → I) : ℝ := ‖fun j => 2 * (t j : ℝ) - 1‖

/-- The outer half of the normal cube runs up the mapping cylinder. -/
def DiskMap {X : Spaces.Objects.{0}} (labels : (Fin n → Spaces.sphere r) → X.val)
    (w : Index n b i) (d : BasedMap (diskSphere X i).val (mappingCone (step n r b i))) : Prop :=
  ∃ a : Layout w, ∀ t : Fin i → I, ∃ z : Sites n, NormalDisk a t z ∧
    ∀ x : Fin n → Spaces.sphere r,
      let y := d (evaluate X i t (labels x))
      (radius t ≤ 1/2 → ∃ h : allowed b (i+1) z,
        y = coneInclusion (step n r b i) (q ⟨.inl (z,x),h⟩)) ∧
      (1/2 ≤ radius t → ∃ (h : allowed b i z) (s : I), (s : ℝ) = 2 * radius t - 1 ∧
        y = coneCylinder (step n r b i) (s,q ⟨.inl (z,x),h⟩))

abbrev F (X : Spaces.Objects.{0}) (j : ℕ) := suspensionSpectrumOf (diskSphere X j)

def NormalFrames (c : ∀ j, IsCGWH (Stage n r b j)) (T : CatSp ≌ CatSp)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor) (S : CatSp)
    (g : ∀ j, Index n b j → (iter T S j ⟶ B c j)) : Prop :=
  ∃ (hs : IsCGWH (Spaces.sphere (n*r)))
    (labels : (Fin n → Spaces.sphere r) → Spaces.sphere (n*r)),
    IsQuotientMap labels ∧
    (∀ x, labels x = (Spaces.sphere (n*r)).point ↔ ∃ k, x k = (Spaces.sphere r).point) ∧
    (∀ x y, labels x = labels y → x = y ∨ labels x = (Spaces.sphere (n*r)).point) ∧
    let X : Spaces.Objects := ⟨_,hs⟩
    ∃ e : ∀ j, L.obj (F X j) ≅ iter T S j,
      (∀ j, ∃ s : F X (j+1) ≅ convenientSuspension (F X j),
        (∀ x, s.hom.hom.level 0 x = x) ∧
        (e (j+1)).hom = L.map s.hom ≫ α.hom.app _ ≫ T.functor.map (e j).hom) ∧
      ∀ j, let f := step n r b j
        ∃ (hc : IsCGWH (mappingCone f)) (p : BasedMap (mappingCone f) (suspension (Stage n r b j))),
          CofiberSpec.Boundary f p ∧
          let A := diskSphere (objAt c j) 1
          let C : Spaces.Objects := ⟨_,hc⟩
          ∃ (s : suspensionSpectrumOf A ≅ convenientSuspension (suspensionSpectrumOf (objAt c j)))
            (v : suspensionSpectrumOf C ≅ convenientMappingCofiber (u c j)),
            (∀ x, s.hom.hom.level 0 x = x) ∧
            freeMap (X := objAt c (j+1)) (Y := C) (coneInclusion f) ≫ v.hom =
              convenientCofiberInclusion (u c j) ∧
            freeMap (X := C) (Y := A) p ≫ s.hom = v.hom ≫ convenientBoundary (u c j) ∧
            ∀ w, ∃ d : BasedMap (diskSphere X j).val (mappingCone f), DiskMap (X := X) labels w d ∧
              (e j).hom ≫ g j w = L.map (freeMap (X := diskSphere X j) (Y := C) d ≫ v.hom)

def framesStatement : Prop :=
  ∀ (m : ℕ), 1 ≤ m → let r := 2*m-1
    ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n →
      IsCGWH (power n r) → ∀ (c : ∀ j, IsCGWH (Stage n r b j))
        (T : CatSp ≌ CatSp) (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor),
      ∃ (S : CatSp) (g : ∀ j, Index n b j → (iter T S j ⟶ B c j)),
        NormalFrames c T α S g ∧ ∀ j, Nonempty (IsColimit (Cofan.mk (B c j) (g j)))

end Columns
end IndexGeometry.TOP05.JamesWeights

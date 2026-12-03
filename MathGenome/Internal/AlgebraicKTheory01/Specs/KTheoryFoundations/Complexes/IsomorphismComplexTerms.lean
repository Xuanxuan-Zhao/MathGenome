import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u u' v'

namespace KTheoryFoundations.BoundedComplexes

/-- The number of integer degrees in a closed interval. -/
def termCount (a b : ℤ) : ℕ := (b - a + 1).toNat

/-- Index the terms in increasing degree. -/
def termDegree {a b : ℤ} (k : Fin (termCount a b)) : ℤ := a + k.val

theorem termDegree_mem {a b : ℤ} (k : Fin (termCount a b)) :
    a ≤ termDegree k ∧ termDegree k ≤ b := by
  have hk := k.isLt
  unfold termCount at hk
  unfold termDegree
  omega

/-- The index of a degree known to belong to the interval. -/
def termIndex {a b j : ℤ} (h : a ≤ j ∧ j ≤ b) : Fin (termCount a b) :=
  ⟨(j - a).toNat, by unfold termCount; omega⟩

@[simp] theorem termDegree_termIndex {a b j : ℤ} (h : a ≤ j ∧ j ≤ b) :
    termDegree (termIndex h) = j := by
  unfold termDegree termIndex
  simp only
  omega

@[simp] theorem termIndex_termDegree {a b : ℤ} (k : Fin (termCount a b)) :
    termIndex (termDegree_mem k) = k := by
  apply Fin.ext
  simp [termIndex, termDegree]

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : Type u'} [Category.{v'} A] [Abelian A]
variable (i : E ⥤ A) [i.Additive]

/-- Evaluate a complex in all the degrees of its interval. -/
def termEvaluations (a b : ℤ) : Interval i a b ⥤ (Fin (termCount a b) → E) :=
  Functor.pi' fun k => evaluation i (some (a, b)) false (termDegree k)

/-- Evaluate a family in a given degree, with zero outside its interval. -/
def placedDegree {a b : ℤ} (j : ℤ) : (Fin (termCount a b) → E) ⥤ E :=
  if h : a ≤ j ∧ j ≤ b then CategoryTheory.Pi.eval (fun _ => E) (termIndex h)
  else (Functor.const (Fin (termCount a b) → E)).obj 0

/-- Place the given objects in their degrees and give the complex zero differentials. -/
def placeTerms (a b : ℤ) : (Fin (termCount a b) → E) ⥤ Interval i a b where
  obj X := ⟨{
    X := fun j => (placedDegree j).obj X
    d := fun _ _ => 0
  }, by
    refine ⟨?_, by simp⟩
    intro j hj
    change IsZero ((placedDegree j).obj X)
    unfold placedDegree
    rw [dite_eq_right (by omega : ¬ (a ≤ j ∧ j ≤ b))]
    exact isZero_zero E⟩
  map f := ObjectProperty.homMk {
    f := fun j => (placedDegree j).map f
    comm' := by intros; simp
  }
  map_id X := by
    apply (objects i (some (a, b)) false).ι.map_injective
    ext j
    exact (placedDegree j).map_id X
  map_comp f g := by
    apply (objects i (some (a, b)) false).ι.map_injective
    ext j
    exact (placedDegree j).map_comp f g

/-- Regard a complex in a smaller interval as one in the larger interval. -/
def extendInterval {a b c d : ℤ} (hl : c ≤ a) (hr : b ≤ d) :
    Interval i a b ⥤ Interval i c d :=
  (objects i (some (c, d)) false).lift (objects i (some (a, b)) false).ι fun X =>
    ⟨fun j hj => X.property.1 j (by omega), by simp⟩

/-- Pad a family of terms with zero in the added degrees. -/
def padTerms {a b c d : ℤ} : (Fin (termCount a b) → E) ⥤ (Fin (termCount c d) → E) where
  obj X k := (placedDegree (termDegree k)).obj X
  map f k := (placedDegree (termDegree k)).map f
  map_id X := funext fun k => (placedDegree (termDegree k)).map_id X
  map_comp f g := funext fun k => (placedDegree (termDegree k)).map_comp f g

/-- Identify one object with the family for a one-degree interval. -/
def oneTermFamily (j : ℤ) : E ⥤ (Fin (termCount j j) → E) :=
  Functor.pi' fun _ => 𝟭 E

end KTheoryFoundations.BoundedComplexes

namespace KTheoryFoundations.Specs.C10Terms

open BoundedComplexes
open Waldhausen.ConnectiveSpectrumSpec
open Waldhausen.FlagAdditivitySpec (familyProjection)
open TopologyModelSpec (IsWeakEquivalence)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

/-- Use the admissible monomorphisms and isomorphisms on the exact category. -/
def ExactIsoModel {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    (D : ExactStructureData E) (W : Waldhausen.WaldhausenStructure E) : Prop :=
  W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg D.IsConflation f) ∧
    W.weakEquivalences = MorphismProperty.isomorphisms E

/-- The projection from the pointwise family preserves its chosen zero. -/
def strictFamilyProjection [RelativeSModels.{u}] (C : WaldhausenCat.{u}) {n : ℕ}
    (k : Fin n) (hP : Exact (family C n).waldhausen C.waldhausen (familyProjection C.carrier k)) :
    family C n ⟶ C :=
  ⟨familyProjection C.carrier k, hP, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The product comparison is given at every level by the actual projection maps.
The levelwise products use the product topology and coordinatewise adjoints. -/
def SpectrumFamilyProduct [M : RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u})
    (C : WaldhausenCat.{u}) (n : ℕ) : Prop :=
  ∃ hP : ∀ k : Fin n, Exact (family C n).waldhausen C.waldhausen
      (familyProjection C.carrier k),
    ∀ r : ℕ,
      let p (k : Fin n) := (waldhausenSpectrumMap S (strictFamilyProjection C k (hP k))).level r
      IsWeakEquivalence
        (⟨fun (x : spectrumSpace (family C n) r) (k : Fin n) => (p k).map x,
          continuous_pi fun k => (p k).map.continuous⟩ :
            C(spectrumSpace (family C n) r, Fin n → spectrumSpace C r))

/-- Evaluation and zero-differential placement induce inverse stable spectrum maps,
with the stated compatibility for nested intervals and one-degree intervals. -/
def TermSpectrumEquivalence : Prop :=
  ∃ M : RelativeSModels.{u}, ∃ S : WaldhausenSpectrumStructure.{u},
    StableSpectrumLaws S ∧
    ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
      {A : Type u'} [Category.{v'} A] [Abelian A]
      {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
      letI := h.additive
      ∃ (W : Waldhausen.WaldhausenStructure E)
        (V : ∀ a b : ℤ, Waldhausen.WaldhausenStructure (Interval i a b)),
        ExactIsoModel D W ∧
        (∀ a b, (V a b).cofibrations = cofibrations D ∧ (V a b).weakEquivalences = v) ∧
        (let C := WaldhausenCat.of W
         let I := fun a b => WaldhausenCat.of (V a b)
         let P := fun a b => @family M C (termCount a b)
         (∀ a b : ℤ, a ≤ b →
           SpectrumFamilyProduct (M := M) S C (termCount a b)) ∧
         ∃ (hQ : ∀ a b, Exact (V a b) (P a b).waldhausen (termEvaluations i a b))
           (hZ : ∀ a b, Exact (P a b).waldhausen (V a b) (placeTerms i a b)),
           let q := fun a b => stableMap S (C := I a b) (D := P a b)
             (termEvaluations i a b) (hQ a b)
           let z := fun a b => stableMap S (C := P a b) (D := I a b)
             (placeTerms i a b) (hZ a b)
           (∀ a b : ℤ, a ≤ b → q a b ≫ z a b = 𝟙 _ ∧ z a b ≫ q a b = 𝟙 _) ∧
           (∀ {a b c d : ℤ} (_ : a ≤ b) (hl : c ≤ a) (hr : b ≤ d),
             ∃ (hExt : Exact (V a b) (V c d) (extendInterval i hl hr))
               (hPad : Exact (P a b).waldhausen (P c d).waldhausen padTerms),
               let e := stableMap S (C := I a b) (D := I c d) (extendInterval i hl hr) hExt
               let p := stableMap S (C := P a b) (D := P c d) padTerms hPad
               e ≫ q c d = q a b ≫ p ∧ z a b ≫ e = p ≫ z c d) ∧
           ∀ j : ℤ,
             ∃ (hOne : Exact W (P j j).waldhausen (oneTermFamily j))
               (hSingle : Exact W (V j j) (single i (some (j, j)) j ⟨le_rfl, le_rfl⟩)),
               stableMap S (C := C) (D := P j j) (oneTermFamily j) hOne ≫ z j j =
                 stableMap S (C := C) (D := I j j)
                   (single i (some (j, j)) j ⟨le_rfl, le_rfl⟩) hSingle)

end KTheoryFoundations.Specs.C10Terms

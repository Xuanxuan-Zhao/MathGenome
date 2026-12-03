import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.AdmissibleResolutions

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.Resolution

variable {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]

/-- An admissible resolution of the given length by objects in the full subcategory
on `P`. A length-zero resolution consists of membership in `P`. -/
abbrev AdmissibleResolution (A : ExactStructure H) (P : ObjectProperty H) (n : ℕ) (M : H) :=
  AdmissibleResolutionData A P n M

/-- The objects admitting an admissible resolution of length at most `r`. -/
def HasAdmissibleResolutionOfLengthLE (A : ExactStructure H) (P : ObjectProperty H) (r : ℕ) :
    ObjectProperty H :=
  fun M => ∃ n ≤ r, Nonempty (AdmissibleResolution A P n M)

/-- The objects admitting a finite admissible resolution. -/
def HasFiniteAdmissibleResolution (A : ExactStructure H) (P : ObjectProperty H) :
    ObjectProperty H :=
  fun M => ∃ n, Nonempty (AdmissibleResolution A P n M)

/-- The full subcategory of objects with admissible resolution length at most `r`. -/
abbrev LengthSubcategory (A : ExactStructure H) (P : ObjectProperty H) (r : ℕ) :=
  (HasAdmissibleResolutionOfLengthLE A P r).FullSubcategory

/-- The inclusion of the length-bounded full subcategory into the ambient category. -/
abbrev lengthSubcategoryInclusion (A : ExactStructure H) (P : ObjectProperty H) (r : ℕ) :
    LengthSubcategory A P r ⥤ H :=
  (HasAdmissibleResolutionOfLengthLE A P r).ι

/-- The inherited conflation predicate on the length-bounded full subcategory. -/
def IsLengthSubcategoryConflation (A : ExactStructure H) (P : ObjectProperty H) (r : ℕ)
    (S : ShortComplex (LengthSubcategory A P r)) : Prop :=
  A.IsConflation (S.map (lengthSubcategoryInclusion A P r))

@[simp]
theorem hasAdmissibleResolutionOfLengthLE_zero_iff (A : ExactStructure H)
    (P : ObjectProperty H) (M : H) :
    HasAdmissibleResolutionOfLengthLE A P 0 M ↔ P M := by
  constructor
  · rintro ⟨n, hn, ⟨R⟩⟩
    obtain rfl := Nat.eq_zero_of_le_zero hn
    cases R with
    | nil hM => exact hM
  · intro hM
    exact ⟨0, Nat.le_refl _, ⟨.nil hM⟩⟩

private theorem zeroToIdentityConflation (A : ExactStructure H) {Z X : H} (hZ : IsZero Z) :
    A.IsConflation (ShortComplex.mk (0 : Z ⟶ X) (𝟙 X) (zero_comp ..)) := by
  refine A.conflation_of_isKernel (A.admissibleEpi_id X) ?_
  refine Fork.IsLimit.mk _ (fun _ => 0) (fun s => ?_) (fun _ m _ => hZ.eq_of_tgt m 0)
  simpa using (KernelFork.condition s).symm

namespace AdmissibleResolution

variable {A : ExactStructure H} {P : ObjectProperty H} {Z : H}

/-- Extend a resolution by one split step at its terminal object. -/
def padSucc {n : ℕ} {M : H} (R : AdmissibleResolution A P n M)
    (hZ : IsZero Z) (hPZ : P Z) :
    AdmissibleResolution A P (n + 1) M :=
  match R with
  | .nil hM =>
      .cons 0 (𝟙 _) (zero_comp ..) (zeroToIdentityConflation A hZ) hM (.nil hPZ)
  | .cons i p w h hX tail =>
      .cons i p w h hX (padSucc tail hZ hPZ)
termination_by structural R

/-- Pad a resolution to any greater length using a zero object in the resolving subcategory. -/
def pad {n r : ℕ} {M : H} (R : AdmissibleResolution A P n M)
    (hnr : n ≤ r) (hZ : IsZero Z) (hPZ : P Z) :
    AdmissibleResolution A P r M := by
  have append (k : ℕ) : AdmissibleResolution A P (n + k) M := by
    induction k with
    | zero => exact R
    | succ _ ih => exact padSucc ih hZ hPZ
  simpa only [Nat.add_sub_of_le hnr] using append (r - n)

end AdmissibleResolution

/-- A bound on resolution length can be realized by a tower with that many conflations.
The zero object of the full subcategory maps to a zero object in the ambient category. -/
theorem hasAdmissibleResolutionOfLengthLE_iff_nonempty (A : ExactStructure H)
    (P : ObjectProperty H) [HasZeroObject P.FullSubcategory] (r : ℕ) (M : H) :
    HasAdmissibleResolutionOfLengthLE A P r M ↔ Nonempty (AdmissibleResolution A P r M) := by
  constructor
  · rintro ⟨n, hn, ⟨R⟩⟩
    exact ⟨R.pad hn (P.ι.map_isZero (isZero_zero P.FullSubcategory)) (0 : P.FullSubcategory).property⟩
  · intro h
    exact ⟨r, Nat.le_refl _, h⟩

end KTheoryFoundations.Resolution

import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SmallChainHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.Pairs
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Parity
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 650000

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open scoped Simplicial

namespace Geo0702.CoverComplex.Spec

section

universe u v w z
variable {ι : Type v} {κ : Type z} [LinearOrder ι] [LinearOrder κ]
variable {P Q : Pair.{w}}

abbrev Tuple (ι : Type v) [LinearOrder ι] (p : ℕ) := Fin (p + 1) ↪o ι

def delete {p : ℕ} (t : Tuple ι (p+1)) (j : Fin (p+2)) : Tuple ι p :=
  j.succAboveOrderEmb.trans t

def intersection (U : OpenCover P.space ι) {p : ℕ} (t : Tuple ι p) : Set P.space :=
  ⋂ j, U.sets (t j)

def supported {X : TopCat.{w}} {q : ℕ} (S : Set X) (s : Simplex X q) : Prop :=
  Set.range (simplexEquiv X q s) ⊆ S

lemma face_supported {X : TopCat.{w}} {q : ℕ} {S : Set X} {s : Simplex X (q+1)}
    (h : supported S s) (j : Fin (q+2)) : supported S (face j s) := by
  rintro _ ⟨x, rfl⟩
  exact h ⟨faceInclusion j x, rfl⟩

abbrev LocalSimplex (P : Pair.{w}) (S : Set P.space) (q : ℕ) :=
  {s : Simplex P.space q // supported S s}

abbrev SmallSimplex (P : Pair.{w}) (U : OpenCover P.space ι) (q : ℕ) :=
  {s : Simplex P.space q // ∃ i, supported (U.sets i) s}

/-- Evaluation coordinates for the full relative dual. Coordinates on
simplices whose image is contained in the designated subspace are zero. -/
def vanishing (R : Type u) [CommRing R] (B : Type*) (inA : B → Prop) :
    Submodule R (B → R) where
  carrier := {a | ∀ s, inA s → a s = 0}
  zero_mem' := by intro s hs; rfl
  add_mem' {a b} ha hb := by
    intro s hs
    change a s + b s = 0
    rw [ha s hs, hb s hs, add_zero]
  smul_mem' r a ha := by intro s hs; change r • a s = 0; rw [ha s hs, smul_zero]

variable (R : Type u) [CommRing R]

abbrev Local (P : Pair.{w}) (S : Set P.space) (q : ℕ) :=
  vanishing R (LocalSimplex P S q) (fun s => supported P.subspace s.1)

abbrev Small (P : Pair.{w}) (U : OpenCover P.space ι) (q : ℕ) :=
  vanishing R (SmallSimplex P U q) (fun s => supported P.subspace s.1)

/-- Products of all intersection cochains, with no condition on support
in the index set of the cover. -/
abbrev C (P : Pair.{w}) (U : OpenCover P.space ι) (p q : ℕ) :=
  (t : Tuple ι p) → Local R P (intersection U t) q

abbrev Nerve (P : Pair.{w}) (U : OpenCover P.space ι) (p : ℕ) :=
  vanishing R (Tuple ι p) (fun t => ¬ (intersection U t).Nonempty)

private def precompose {B D : Type*} {b : B → Prop} {d : D → Prop}
    (f : D → B) (hf : ∀ x, d x → b (f x)) :
    vanishing R B b →ₗ[R] vanishing R D d where
  toFun a := ⟨fun x => a.1 (f x), fun x hx => a.property _ (hf x hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictFace (U : OpenCover P.space ι) {p q : ℕ} (t : Tuple ι (p+1)) (j : Fin (p+2)) :
    Local R P (intersection U (delete t j)) q →ₗ[R] Local R P (intersection U t) q :=
  precompose R (fun s => ⟨s.1, fun _ hx => Set.mem_iInter.mpr
    (fun k => Set.mem_iInter.mp (s.2 hx) (j.succAbove k))⟩) (fun _ h => h)

def horizontal (U : OpenCover P.space ι) (p q : ℕ) :
    C R P U p q →ₗ[R] C R P U (p+1) q :=
  LinearMap.pi fun t => ∑ j : Fin (p+2), (-1 : R)^j.val •
    ((restrictFace R U t j).comp (LinearMap.proj (delete t j)))

def localFace (P : Pair.{w}) (S : Set P.space) {q : ℕ} (j : Fin (q+2)) :
    Local R P S q →ₗ[R] Local R P S (q+1) :=
  precompose R (fun s => ⟨face j s.1, face_supported s.2 j⟩)
    (fun _ h => face_supported h j)

def vertical (U : OpenCover P.space ι) (p q : ℕ) :
    C R P U p q →ₗ[R] C R P U p (q+1) :=
  LinearMap.pi fun t => ∑ j : Fin (q+2), (-1 : R)^j.val •
    ((localFace R P (intersection U t) j).comp (LinearMap.proj t))

def smallFace (U : OpenCover P.space ι) {q : ℕ} (j : Fin (q+2)) :
    Small R P U q →ₗ[R] Small R P U (q+1) :=
  precompose R
    (fun (s : SmallSimplex P U (q+1)) => (⟨face j s.1, by
      obtain ⟨i, h⟩ := s.2
      exact ⟨i, face_supported h j⟩⟩ : SmallSimplex P U q))
    (fun _ h => face_supported h j)

def smallD (U : OpenCover P.space ι) (q : ℕ) :
    Small R P U q →ₗ[R] Small R P U (q+1) :=
  ∑ j : Fin (q+2), (-1 : R)^j.val • smallFace R U j

def nerveFace (U : OpenCover P.space ι) {p : ℕ} (j : Fin (p+2)) :
    Nerve R P U p →ₗ[R] Nerve R P U (p+1) := by
  classical
  let val (a : Nerve R P U p) (t : Tuple ι (p+1)) :=
    if (intersection U t).Nonempty then a.1 (delete t j) else 0
  refine { toFun := fun a => ⟨val a, by intro t h; simp [val, h]⟩
           map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    funext t
    by_cases h : (intersection U t).Nonempty <;> simp [val, h]
  · intro r a
    apply Subtype.ext
    funext t
    by_cases h : (intersection U t).Nonempty <;> simp [val, h]

def nerveD (U : OpenCover P.space ι) (p : ℕ) : Nerve R P U p →ₗ[R] Nerve R P U (p+1) :=
  ∑ j : Fin (p+2), (-1 : R)^j.val • nerveFace R U j

/-- Restrict a small cochain to each individual cover member. -/
def smallAugmentation (U : OpenCover P.space ι) (q : ℕ) : Small R P U q →ₗ[R] C R P U 0 q :=
  LinearMap.pi fun t => precompose R
    (fun s => ⟨s.1, t 0, fun _ hx => Set.mem_iInter.mp (s.2 hx) 0⟩) (fun _ h => h)

abbrev AbsolutePair (X : TopCat.{w}) : Pair.{w} := ⟨X, ∅⟩

/-- The other augmentation sends an intersection constant to the cochain
taking that value on every singular vertex in the intersection. -/
def nerveAugmentation {X : TopCat.{w}} (U : OpenCover X ι) (p : ℕ) :
    Nerve R (AbsolutePair X) U p →ₗ[R] C R (AbsolutePair X) U p 0 :=
  LinearMap.pi fun t => precompose R (fun _ => t) (by
    intro s h
    let x : Convexity.StdSimplex ℝ (Fin 1) := default
    exact False.elim (h ⟨x, rfl⟩))

structure Subordinate (U : OpenCover P.space ι) (V : OpenCover Q.space κ) where
  map : P ⟶ Q
  index : ι → κ
  mapsTo : ∀ i, Set.MapsTo map.map (U.sets i) (V.sets (index i))

def sorted {p : ℕ} (a : Fin (p+1) → κ) (h : Function.Injective a) : Tuple κ p :=
  (Finset.univ.image a).orderEmbOfFin (by rw [Finset.card_image_of_injective _ h]; simp)

lemma range_sorted {p : ℕ} (a : Fin (p+1) → κ) (h : Function.Injective a) :
    Set.range (sorted a h) = Set.range a := by
  classical
  rw [sorted, Finset.range_orderEmbOfFin]
  ext x
  simp

def sortingPerm {p : ℕ} (a : Fin (p+1) → κ) (h : Function.Injective a) :
    Equiv.Perm (Fin (p+1)) :=
  (Equiv.ofInjective a h).trans
    ((Set.equivOfEq (range_sorted a h).symm).trans
      (Equiv.ofInjective (sorted a h) (sorted a h).injective).symm)

def mapSimplex {X Y : TopCat.{w}} (f : X ⟶ Y) {q : ℕ} (s : Simplex X q) : Simplex Y q :=
  (TopCat.toSSet.map f).app (Opposite.op ⦋q⦌) s

lemma map_supported {X Y : TopCat.{w}} (f : X ⟶ Y) {q : ℕ} {s : Simplex X q}
    {S : Set X} {T : Set Y} (hf : Set.MapsTo f S T) (hs : supported S s) :
    supported T (mapSimplex f s) := by
  rintro _ ⟨x, rfl⟩
  exact hf (hs ⟨x, rfl⟩)

def smallPullback {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (q : ℕ) : Small R Q V q →ₗ[R] Small R P U q :=
  precompose R (fun s => ⟨mapSimplex f.map.map s.1, by
    obtain ⟨i, hi⟩ := s.2
    exact ⟨f.index i, map_supported _ (f.mapsTo i) hi⟩⟩)
    (fun _ hs => map_supported _ f.map.mapsTo hs)

def pullback {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (p q : ℕ) : C R Q V p q →ₗ[R] C R P U p q := by
  classical
  refine LinearMap.pi fun t => ?_
  let a := f.index ∘ t
  exact if h : Function.Injective a then
    (((sortingPerm a h).sign : ℤˣ) : ℤ) •
    (precompose R (fun (s : LocalSimplex P (intersection U t) q) =>
      (⟨mapSimplex f.map.map s.1, by
      intro y hy
      refine Set.mem_iInter.mpr fun k => ?_
      obtain ⟨j, hj⟩ := (range_sorted a h ▸ Set.mem_range_self k :
        sorted a h k ∈ Set.range a)
      rw [← hj]
      exact map_supported _ (f.mapsTo (t j)) (fun _ hx => Set.mem_iInter.mp (s.2 hx) j) hy⟩ :
        LocalSimplex Q (intersection V (sorted a h)) q))
      (fun _ hs => map_supported _ f.map.mapsTo hs)).comp (LinearMap.proj (sorted a h))
    else 0

def nervePullback {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (p : ℕ) : Nerve R Q V p →ₗ[R] Nerve R P U p := by
  classical
  let val (a : Nerve R Q V p) (t : Tuple ι p) :=
    if (intersection U t).Nonempty then
      if h : Function.Injective (f.index ∘ t) then
        (((sortingPerm (f.index ∘ t) h).sign : ℤˣ) : ℤ) • a.1 (sorted (f.index ∘ t) h)
      else 0
    else 0
  refine { toFun := fun a => ⟨val a, ?_⟩, map_add' := ?_, map_smul' := ?_ }
  · intro t ht
    simp [val, ht]
  · intro a b
    apply Subtype.ext
    funext t
    dsimp [val]
    by_cases ht : (intersection U t).Nonempty <;>
      by_cases hi : Function.Injective (f.index ∘ t) <;> simp [ht, hi, smul_add]
  · intro r a
    apply Subtype.ext
    funext t
    dsimp [val]
    by_cases ht : (intersection U t).Nonempty <;>
      by_cases hi : Function.Injective (f.index ∘ t) <;>
        simp [ht, hi, mul_left_comm]

section Laws

def horizontalSquare_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (p q : ℕ),
    (horizontal R U (p+1) q).comp (horizontal R U p q) = 0

def verticalSquare_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (p q : ℕ),
    (vertical R U p (q+1)).comp (vertical R U p q) = 0

def commute_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (p q : ℕ),
    (vertical R U (p+1) q).comp (horizontal R U p q) =
      (horizontal R U p (q+1)).comp (vertical R U p q)

def smallSquare_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (q : ℕ),
    (smallD R U (q+1)).comp (smallD R U q) = 0

def nerveSquare_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (p : ℕ),
    (nerveD R U (p+1)).comp (nerveD R U p) = 0

def smallAugmentationLaws_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (q : ℕ),
    (horizontal R U 0 q).comp (smallAugmentation R U q) = 0 ∧
    (vertical R U 0 q).comp (smallAugmentation R U q) =
      (smallAugmentation R U (q+1)).comp (smallD R U q)

def nerveAugmentationLaws_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover X ι) (p : ℕ),
    (vertical R (P := AbsolutePair X) U p 0).comp (nerveAugmentation R U p) = 0 ∧
    (horizontal R (P := AbsolutePair X) U p 0).comp (nerveAugmentation R U p) =
      (nerveAugmentation R U (p+1)).comp (nerveD R (P := AbsolutePair X) U p)

def verticalPullback_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι : Type v} {κ : Type z}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (p q : ℕ),
    (vertical R U p q).comp (pullback R f p q) =
      (pullback R f p (q+1)).comp (vertical R V p q)

def smallPullbackLaws_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι : Type v} {κ : Type z}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (q : ℕ),
    (smallD R U q).comp (smallPullback R f q) =
      (smallPullback R f (q+1)).comp (smallD R V q) ∧
    (smallAugmentation R U q).comp (smallPullback R f q) =
      (pullback R f 0 q).comp (smallAugmentation R V q)

def horizontalPullback_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι : Type v} {κ : Type z}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (p q : ℕ),
    (horizontal R U p q).comp (pullback R f p q) =
      (pullback R f (p+1) q).comp (horizontal R V p q)

def nervePullbackLaws_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι : Type v} {κ : Type z}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (f : Subordinate U V) (p : ℕ),
    (nerveD R U p).comp (nervePullback R f p) =
      (nervePullback R f (p+1)).comp (nerveD R V p)

end Laws

/-- The coproduct in total degree n is indexed by p+q=n. The two signs
are respectively +1 and (-1)^p. -/
instance totalShape : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
    (ComplexShape.up ℕ) where
  π := fun (p,q) => p+q
  ε₁ := fun _ => 1
  ε₂ := fun (p,_) => (-1)^p
  rel₁ := by intros; simp only [ComplexShape.up_Rel] at *; omega
  rel₂ := by intros; simp only [ComplexShape.up_Rel] at *; omega
  ε₂_ε₁ := by
    intro p p' q q' hp _
    change p + 1 = p' at hp
    subst p'
    simp [pow_succ]

abbrev Grid (M : Type*) [Category M] [Limits.HasZeroMorphisms M] :=
  HomologicalComplex₂ M (ComplexShape.up ℕ) (ComplexShape.up ℕ)

def total {R : Type u} [CommRing R] (K : Grid (ModuleCat.{w} R)) :
    CochainComplex (ModuleCat.{w} R) ℕ :=
  K.total (ComplexShape.up ℕ)

def bicomplex_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι),
    ∃ K : Grid (ModuleCat.{max u v w} R),
      ∃ e : ∀ p q, (K.X p).X q ≅ ModuleCat.of R (C R P U p q),
        (∀ p q, (e p q).hom ≫ ModuleCat.ofHom (horizontal R U p q) =
          (K.d p (p+1)).f q ≫ (e (p+1) q).hom) ∧
        (∀ p q, (e p q).hom ≫ ModuleCat.ofHom (vertical R U p q) =
          (K.X p).d q (q+1) ≫ (e p (q+1)).hom)

/-- The pair on a cover intersection, with the subspace topology. -/
def pairOn (P : Pair.{w}) (S : Set P.space) : Pair.{w} :=
  ⟨TopCat.of S, Subtype.val ⁻¹' P.subspace⟩

def simplexInclusion (P : Pair.{w}) (S : Set P.space) (q : ℕ)
    (s : Simplex (pairOn P S).space q) : LocalSimplex P S q :=
  ⟨mapSimplex (TopCat.ofHom (ContinuousMap.subtypeVal S)) s, by
    rintro _ ⟨x, rfl⟩
    exact (simplexEquiv (pairOn P S).space q s x).2⟩

open P202Specs.CohomologyPairs in
def localComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w}) (S : Set P.space),
    ∃ e : ∀ q : ℕ, (relativeCochains R R (pairOn P S)).X (q : ℤ) ≃ₗ[R] Local R P S q,
      (∀ (q : ℕ) (a : (relativeCochains R R (pairOn P S)).X (q : ℤ))
        (s : Simplex (pairOn P S).space q),
          (e q a).1 (simplexInclusion P S q s) =
            (show chainQuotient R R (pairOn P S) q →ₗ[R] R from
              quotientCochainsEquiv R R (pairOn P S) q a) (Submodule.Quotient.mk (Finsupp.single s 1))) ∧
      ∀ (q : ℕ) (a : (relativeCochains R R (pairOn P S)).X (q : ℤ)) (s : LocalSimplex P S (q+1)),
        (e (q+1) ((relativeCochains R R (pairOn P S)).d (q : ℤ) ((q+1 : ℕ) : ℤ) a)).1 s =
          ∑ j : Fin (q+2), (-1 : R)^j.val * (e q a).1 ⟨face j s.1, face_supported s.2 j⟩

def nerveAugmentationPullback_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}} {ι : Type v} {κ : Type z}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ}
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V) (p : ℕ),
    (nerveAugmentation R U p).comp (nervePullback R f p) =
      (pullback R f p 0).comp (nerveAugmentation R V p)

end

set_option linter.checkUnivs false

abbrev declarationType {α : Sort*} (_ : α) := α

abbrev Tuple_type.{v} := declarationType @Tuple.{v}
abbrev delete_type.{v} := declarationType @delete.{v}
abbrev intersection_type.{v, w} := declarationType @intersection.{v, w}
abbrev supported_type.{w} := declarationType @supported.{w}
abbrev LocalSimplex_type.{w} := declarationType @LocalSimplex.{w}
abbrev SmallSimplex_type.{v, w} := declarationType @SmallSimplex.{v, w}
abbrev Local_type.{u, w} := declarationType @Local.{u, w}
abbrev Small_type.{u, v, w} := declarationType @Small.{u, v, w}
abbrev C_type.{u, v, w} := declarationType @C.{u, v, w}
abbrev Nerve_type.{u, v, w} := declarationType @Nerve.{u, v, w}
abbrev horizontal_type.{u, v, w} := declarationType @horizontal.{u, v, w}
abbrev vertical_type.{u, v, w} := declarationType @vertical.{u, v, w}
abbrev smallD_type.{u, v, w} := declarationType @smallD.{u, v, w}
abbrev nerveD_type.{u, v, w} := declarationType @nerveD.{u, v, w}
abbrev smallAugmentation_type.{u, v, w} := declarationType @smallAugmentation.{u, v, w}
abbrev nerveAugmentation_type.{u, v, w} := declarationType @nerveAugmentation.{u, v, w}
abbrev Subordinate_type.{v, w, z} := declarationType @Subordinate.{v, w, z}
abbrev pullback_type.{u, v, w, z} := declarationType @pullback.{u, v, w, z}
abbrev smallPullback_type.{u, v, w, z} := declarationType @smallPullback.{u, v, w, z}
abbrev nervePullback_type.{u, v, w, z} := declarationType @nervePullback.{u, v, w, z}
abbrev total_type.{u, w} := declarationType @total.{u, w}

def Tuple_value.{v} : Tuple_type.{v} := @Tuple.{v}
def delete_value.{v} : delete_type.{v} := @delete.{v}
def intersection_value.{v, w} : intersection_type.{v, w} := @intersection.{v, w}
def supported_value.{w} : supported_type.{w} := @supported.{w}
def LocalSimplex_value.{w} : LocalSimplex_type.{w} := @LocalSimplex.{w}
def SmallSimplex_value.{v, w} : SmallSimplex_type.{v, w} := @SmallSimplex.{v, w}
def Local_value.{u, w} : Local_type.{u, w} := @Local.{u, w}
def Small_value.{u, v, w} : Small_type.{u, v, w} := @Small.{u, v, w}
def C_value.{u, v, w} : C_type.{u, v, w} := @C.{u, v, w}
def Nerve_value.{u, v, w} : Nerve_type.{u, v, w} := @Nerve.{u, v, w}
def horizontal_value.{u, v, w} : horizontal_type.{u, v, w} := @horizontal.{u, v, w}
def vertical_value.{u, v, w} : vertical_type.{u, v, w} := @vertical.{u, v, w}
def smallD_value.{u, v, w} : smallD_type.{u, v, w} := @smallD.{u, v, w}
def nerveD_value.{u, v, w} : nerveD_type.{u, v, w} := @nerveD.{u, v, w}
def smallAugmentation_value.{u, v, w} : smallAugmentation_type.{u, v, w} := @smallAugmentation.{u, v, w}
def nerveAugmentation_value.{u, v, w} : nerveAugmentation_type.{u, v, w} := @nerveAugmentation.{u, v, w}
def Subordinate_value.{v, w, z} : Subordinate_type.{v, w, z} := @Subordinate.{v, w, z}
def pullback_value.{u, v, w, z} : pullback_type.{u, v, w, z} := @pullback.{u, v, w, z}
def smallPullback_value.{u, v, w, z} : smallPullback_type.{u, v, w, z} := @smallPullback.{u, v, w, z}
def nervePullback_value.{u, v, w, z} : nervePullback_type.{u, v, w, z} := @nervePullback.{u, v, w, z}
def total_value.{u, w} : total_type.{u, w} := @total.{u, w}

end Geo0702.CoverComplex.Spec

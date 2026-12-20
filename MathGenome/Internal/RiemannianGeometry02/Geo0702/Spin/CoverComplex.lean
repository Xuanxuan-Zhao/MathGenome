import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 750000

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open scoped Simplicial

namespace Geo0702.CoverComplex

abbrev Tuple.{v} : Spec.Tuple_type.{v} := @Spec.Tuple.{v}
abbrev delete.{v} : Spec.delete_type.{v} := @Spec.delete.{v}
abbrev intersection.{v, w} : Spec.intersection_type.{v, w} := @Spec.intersection.{v, w}
abbrev supported.{w} : Spec.supported_type.{w} := @Spec.supported.{w}
abbrev LocalSimplex.{w} : Spec.LocalSimplex_type.{w} := @Spec.LocalSimplex.{w}
abbrev SmallSimplex.{v, w} : Spec.SmallSimplex_type.{v, w} := @Spec.SmallSimplex.{v, w}
abbrev Local.{u, w} : Spec.Local_type.{u, w} := @Spec.Local.{u, w}
abbrev Small.{u, v, w} : Spec.Small_type.{u, v, w} := @Spec.Small.{u, v, w}
abbrev C.{u, v, w} : Spec.C_type.{u, v, w} := @Spec.C.{u, v, w}
abbrev Nerve.{u, v, w} : Spec.Nerve_type.{u, v, w} := @Spec.Nerve.{u, v, w}
abbrev horizontal.{u, v, w} : Spec.horizontal_type.{u, v, w} := @Spec.horizontal.{u, v, w}
abbrev vertical.{u, v, w} : Spec.vertical_type.{u, v, w} := @Spec.vertical.{u, v, w}
abbrev smallD.{u, v, w} : Spec.smallD_type.{u, v, w} := @Spec.smallD.{u, v, w}
abbrev nerveD.{u, v, w} : Spec.nerveD_type.{u, v, w} := @Spec.nerveD.{u, v, w}
abbrev smallAugmentation.{u, v, w} : Spec.smallAugmentation_type.{u, v, w} := @Spec.smallAugmentation.{u, v, w}
abbrev nerveAugmentation.{u, v, w} : Spec.nerveAugmentation_type.{u, v, w} := @Spec.nerveAugmentation.{u, v, w}
abbrev Subordinate.{v, w, z} : Spec.Subordinate_type.{v, w, z} := @Spec.Subordinate.{v, w, z}
abbrev pullback.{u, v, w, z} : Spec.pullback_type.{u, v, w, z} := @Spec.pullback.{u, v, w, z}
abbrev smallPullback.{u, v, w, z} : Spec.smallPullback_type.{u, v, w, z} := @Spec.smallPullback.{u, v, w, z}
abbrev nervePullback.{u, v, w, z} : Spec.nervePullback_type.{u, v, w, z} := @Spec.nervePullback.{u, v, w, z}
abbrev total.{u, w} : Spec.total_type.{u, w} := @Spec.total.{u, w}

universe u v w z
variable {ι : Type v} [LinearOrder ι] {P : Pair.{w}}
variable {R : Type u} [CommRing R] {U : OpenCover P.space ι}

private lemma horizontal_apply {p q : ℕ} (a : C R P U p q)
    (t : Tuple ι (p+1)) (s : LocalSimplex P (intersection U t) q) :
    (horizontal R U p q a t).1 s =
      ∑ j : Fin (p+2), (-1 : R)^j.val * (a (delete t j)).1
        ⟨s.1, fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp (s.2 hx) (j.succAbove k))⟩ := by
  simp only [Spec.horizontal, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma vertical_apply {p q : ℕ} (a : C R P U p q)
    (t : Tuple ι p) (s : LocalSimplex P (intersection U t) (q+1)) :
    (vertical R U p q a t).1 s =
      ∑ j : Fin (q+2), (-1 : R)^j.val * (a t).1 ⟨face j s.1, Spec.face_supported s.2 j⟩ := by
  simp only [Spec.vertical, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

omit [LinearOrder ι] in
private lemma smallD_apply {q : ℕ} (a : Small R P U q) (s : SmallSimplex P U (q+1)) :
    (smallD R U q a).1 s =
      ∑ j : Fin (q+2), (-1 : R)^j.val * a.1 ⟨face j s.1, by
        obtain ⟨i, hi⟩ := s.2
        exact ⟨i, Spec.face_supported hi j⟩⟩ := by
  simp only [Spec.smallD, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma nerveD_apply {p : ℕ} (a : Nerve R P U p) (t : Tuple ι (p+1))
    (h : (intersection U t).Nonempty) :
    (nerveD R U p a).1 t = ∑ j : Fin (p+2), (-1 : R)^j.val * a.1 (delete t j) := by
  simp [Spec.nerveD, Spec.nerveFace, h, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma intersection_delete_mono {p : ℕ} (t : Tuple ι (p+1)) (j : Fin (p+2)) :
    intersection U t ⊆ intersection U (delete t j) :=
  fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hx (j.succAbove k))

private theorem cancel_double_faces {n : ℕ} (a : Fin (n+3) → Fin (n+2) → R)
    (h : ∀ i j, a i j = a (i.succAbove j) (j.predAbove i)) :
    ∑ i, (-1 : R)^i.val * (∑ j, (-1 : R)^j.val * a i j) = 0 := by
  classical
  simp only [Finset.mul_sum, ← mul_assoc, ← pow_add, ← Finset.sum_product']
  apply Finset.sum_ninvolution (fun ij => (ij.1.succAbove ij.2, ij.2.predAbove ij.1))
  · intro ⟨i,j⟩
    dsimp
    rw [Fin.neg_one_pow_succAbove_add_predAbove, ← h i j, neg_mul, add_neg_cancel]
  · rintro ⟨i,j⟩ _ e
    exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  · simp
  · intro ⟨i,j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

private lemma delete_delete {p : ℕ} (t : Tuple ι (p+2)) (i : Fin (p+3)) (j : Fin (p+2)) :
    delete (delete t i) j = delete (delete t (i.succAbove j)) (j.predAbove i) := by
  ext k
  exact congrArg t (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm

private lemma face_face {X : TopCat.{w}} {q : ℕ} (s : Simplex X (q+2))
    (i : Fin (q+3)) (j : Fin (q+2)) :
    face j (face i s) = face (j.predAbove i) (face (i.succAbove j) s) := by
  have h : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ (j.predAbove i) ≫ SimplexCategory.δ (i.succAbove j) := by
    ext k
    change (i.succAbove (j.succAbove k)).val =
      ((i.succAbove j).succAbove ((j.predAbove i).succAbove k)).val
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  have hm := congrArg (fun f : SimplexCategory.mk q ⟶ SimplexCategory.mk (q+2) =>
    (TopCat.toSSet.obj X).map f.op) h
  simp only [op_comp, Functor.map_comp] at hm
  exact congrArg (fun f : Simplex X (q+2) ⟶ Simplex X q => f s) hm

private lemma localValue_congr_tuple {p q : ℕ} (a : C R P U p q)
    {t t' : Tuple ι p} (e : t = t') (s : Simplex P.space q)
    (h : supported (intersection U t) s) (h' : supported (intersection U t') s) :
    (a t).1 ⟨s, h⟩ = (a t').1 ⟨s, h'⟩ := by
  subst t'
  rfl

theorem horizontalSquare : Spec.horizontalSquare_type := by
  intro R _ P ι _ U p q
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, horizontal_apply]
  change _ = (0 : R)
  exact cancel_double_faces (n := p) _ (fun i j =>
    localValue_congr_tuple a (delete_delete t i j) s.1 _ _)

theorem verticalSquare : Spec.verticalSquare_type := by
  intro R _ P ι _ U p q
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, vertical_apply]
  change _ = (0 : R)
  exact cancel_double_faces (n := q) _ (fun i j =>
    congrArg _ (Subtype.ext (face_face s.1 i j)))

theorem commute : Spec.commute_type := by
  intro R _ P ι _ U p q
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, vertical_apply, horizontal_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [← mul_assoc, ← mul_assoc, mul_comm ((-1 : R)^i.val)]

theorem smallSquare : Spec.smallSquare_type := by
  intro R _ P ι _ U q
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, smallD_apply]
  change _ = (0 : R)
  exact cancel_double_faces (n := q) _ (fun i j =>
    congrArg _ (Subtype.ext (face_face s.1 i j)))

theorem nerveSquare : Spec.nerveSquare_type := by
  intro R _ P ι _ U p
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext t
  by_cases h : (intersection U t).Nonempty
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, nerveD_apply _ _ h]
    simp only [nerveD_apply _ _ (h.mono (intersection_delete_mono _ _))]
    change _ = (0 : R)
    exact cancel_double_faces _ (fun i j => congrArg a.1 (delete_delete t i j))
  · exact (nerveD R U (p+1) (nerveD R U p a)).property t h

private lemma smallAug_apply {q : ℕ} (a : Small R P U q)
    (t : Tuple ι 0) (s : LocalSimplex P (intersection U t) q) :
    (smallAugmentation R U q a t).1 s = a.1
      ⟨s.1, t 0, fun _ hx => Set.mem_iInter.mp (s.2 hx) 0⟩ := rfl

private lemma nerveAug_apply {X : TopCat.{w}} {V : OpenCover X ι} {p : ℕ}
    (a : Nerve R (Spec.AbsolutePair X) V p) (t : Tuple ι p)
    (s : LocalSimplex (Spec.AbsolutePair X) (intersection V t) 0) :
    (nerveAugmentation R V p a t).1 s = a.1 t := rfl

theorem smallAugmentationLaws : Spec.smallAugmentationLaws_type := by
  intro R _ P ι _ U q
  constructor <;> apply LinearMap.ext <;> intro a <;> funext t <;>
    apply Subtype.ext <;> funext s
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, horizontal_apply, smallAug_apply]
    rw [Fin.sum_univ_two]
    simp
  · simp only [LinearMap.comp_apply, vertical_apply, smallAug_apply, smallD_apply]

theorem nerveAugmentationLaws : Spec.nerveAugmentationLaws_type := by
  intro R _ X ι _ U p
  constructor <;> apply LinearMap.ext <;> intro a <;> funext t <;>
    apply Subtype.ext <;> funext s
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, vertical_apply, nerveAug_apply]
    rw [Fin.sum_univ_two]
    simp
  · have h : (Spec.intersection (P := Spec.AbsolutePair X) U t).Nonempty := ⟨_, s.2 ⟨default, rfl⟩⟩
    simp only [LinearMap.comp_apply, horizontal_apply, nerveAug_apply, nerveD_apply _ _ h]


open Spec (Grid)

def column (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι)
    (p : ℕ) : CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (C R P U p q))
    (fun q => ModuleCat.ofHom (vertical R U p q)) (by
      intro q
      apply ModuleCat.hom_ext
      exact verticalSquare R U p q)

def columnMap (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι)
    (p : ℕ) : column R (P := P) U p ⟶ column R U (p+1) :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (horizontal R U p q)) (by
    intro q
    simp only [column, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact commute R U p q)

def coverBicomplex (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι) :
    Grid (ModuleCat.{max u v w} R) :=
  CochainComplex.of (column R (P := P) U) (columnMap R U) (by
    intro p
    ext q : 1
    apply ModuleCat.hom_ext
    exact horizontalSquare R U p q)

theorem bicomplex : Spec.bicomplex_type := by
  intro R _ P ι _ U
  refine ⟨coverBicomplex R U, fun _ _ => Iso.refl _, ?_, ?_⟩
  · intro p q
    simp [coverBicomplex]
    rfl
  · intro p q
    change 𝟙 _ ≫ _ = (column R U p).d q (q+1) ≫ 𝟙 _
    simp [column]

def coverTotal (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι) :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  total (coverBicomplex R (P := P) U)

private def liftLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    ULift.{z} M →ₗ[R] ULift.{z} N :=
  ULift.moduleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ULift.moduleEquiv.toLinearMap

def smallComplex (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι) :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (ULift.{v} (Small R P U q)))
    (fun q => ModuleCat.ofHom (liftLinear (smallD R U q))) (by
      intro q
      apply ModuleCat.hom_ext
      ext x : 1
      exact congrArg ULift.up (congrFun (congrArg DFunLike.coe (smallSquare R U q)) x.down))

def nerveComplex (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι) :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of R (ULift.{w} (Nerve R P U p)))
    (fun p => ModuleCat.ofHom (liftLinear (nerveD R U p))) (by
      intro p
      apply ModuleCat.hom_ext
      ext x : 1
      exact congrArg ULift.up (congrFun (congrArg DFunLike.coe (nerveSquare R U p)) x.down))

variable {κ : Type z} [LinearOrder κ] {Q : Pair.{w}} {V : OpenCover Q.space κ}

private lemma mapSimplex_face (f : P.space ⟶ Q.space) {q : ℕ}
    (s : Simplex P.space (q+1)) (j : Fin (q+2)) :
    Spec.mapSimplex f (face j s) = face j (Spec.mapSimplex f s) := by
  exact congrArg (fun g : Simplex P.space (q+1) ⟶ Simplex Q.space q => g s)
    (SimplicialObject.δ_naturality (TopCat.toSSet.map f) j).symm

private lemma map_intersection (f : Subordinate U V) {p : ℕ} (t : Tuple ι p)
    (h : Function.Injective (f.index ∘ t)) :
    Set.MapsTo f.map.map (intersection U t)
      (intersection V (Spec.sorted (f.index ∘ t) h)) := by
  intro x hx
  refine Set.mem_iInter.mpr fun k => ?_
  obtain ⟨j,hj⟩ := Spec.range_sorted _ h ▸ Set.mem_range_self k
  rw [← hj]
  exact f.mapsTo (t j) (Set.mem_iInter.mp hx j)

private lemma pullback_apply_of_injective (f : Subordinate U V) {p q : ℕ}
    (a : C R Q V p q) (t : Tuple ι p) (h : Function.Injective (f.index ∘ t))
    (s : LocalSimplex P (intersection U t) q) :
    (pullback R f p q a t).1 s =
      (Equiv.Perm.sign (Spec.sortingPerm (f.index ∘ t) h) : ℤ) •
      (a (Spec.sorted (f.index ∘ t) h)).1
        ⟨Spec.mapSimplex f.map.map s.1, Spec.map_supported _ (map_intersection f t h) s.2⟩ := by
  simp only [Spec.pullback, LinearMap.pi_apply, dite_eq_left h, LinearMap.smul_apply]
  rfl

private lemma pullback_apply_of_repeated (f : Subordinate U V) {p q : ℕ}
    (a : C R Q V p q) (t : Tuple ι p) (h : ¬Function.Injective (f.index ∘ t)) :
    pullback R f p q a t = 0 := by
  simp [Spec.pullback, LinearMap.pi_apply, h]

theorem verticalPullback : Spec.verticalPullback_type := by
  intro R _ P Q ι κ _ _ U V f p q
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, vertical_apply]
  by_cases h : Function.Injective (f.index ∘ t)
  · simp only [pullback_apply_of_injective f _ t h, vertical_apply, Finset.smul_sum,
      mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ => by
      congr 2
  · simp [pullback_apply_of_repeated f _ t h]

omit [LinearOrder ι] [LinearOrder κ] in
private lemma smallPullback_apply (f : Subordinate U V) {q : ℕ}
    (a : Small R Q V q) (s : SmallSimplex P U q) :
    (smallPullback R f q a).1 s =
      a.1 ⟨Spec.mapSimplex f.map.map s.1, by
        obtain ⟨i, hi⟩ := s.2
        exact ⟨f.index i, Spec.map_supported _ (f.mapsTo i) hi⟩⟩ := rfl

theorem smallPullbackLaws : Spec.smallPullbackLaws_type := by
  intro R _ P Q ι κ _ _ U V f q
  constructor
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext s
    simp only [LinearMap.comp_apply, smallD_apply, smallPullback_apply]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg ((-1 : R)^j.val * ·) (congrArg a.1 (Subtype.ext (mapSimplex_face f.map.map s.1 j)))
  · apply LinearMap.ext
    intro a
    funext t
    apply Subtype.ext
    funext s
    let : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
    have h : Function.Injective (f.index ∘ t) := fun _ _ _ => Subsingleton.elim _ _
    have he : Spec.sortingPerm (f.index ∘ t) h = 1 := Subsingleton.elim _ _
    simp only [LinearMap.comp_apply, smallAug_apply, smallPullback_apply,
      pullback_apply_of_injective f _ t h, he, map_one, Units.val_one, one_smul]


open ComplexShape

/-- On a finite diagonal summand the total coboundary is the horizontal
map plus the vertical map with the sign determined by the column. -/
theorem total_d_on_summand {K : Grid (ModuleCat.{w} R)} (p q n : ℕ)
    (h : p+q = n) (h₁ : p+1+q = n+1 := by omega) (h₂ : p+(q+1) = n+1 := by omega) :
    K.ιTotal (up ℕ) p q n h ≫ (K.total (up ℕ)).d n (n+1) =
      (K.d p (p+1)).f q ≫ K.ιTotal (up ℕ) (p+1) q (n+1) h₁ +
      ((-1 : ℤˣ)^p) • ((K.X p).d q (q+1) ≫ K.ιTotal (up ℕ) p (q+1) (n+1) h₂) := by
  change _ ≫ (K.D₁ (up ℕ) n (n+1) + K.D₂ (up ℕ) n (n+1)) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq (up ℕ) (show (up ℕ).Rel p (p+1) from rfl) _ _ h₁,
    K.d₂_eq (up ℕ) _ (show (up ℕ).Rel q (q+1) from rfl) _ h₂]
  change (1 : ℤˣ) • _ + _ = _
  rw [one_smul]
  rfl

theorem finiteDiagonal (n : ℕ) : Finite {pq : ℕ × ℕ // pq.1 + pq.2 = n} := by
  apply Finite.of_injective (f := fun pq => (⟨pq.1.1, by have := pq.2; omega⟩ : Fin (n+1)))
  intro a b h
  apply Subtype.ext
  have h' := congrArg Fin.val h
  exact Prod.ext h' (by have := a.2; have := b.2; dsimp at h'; omega)

def smallToTotal (R : Type u) [CommRing R] {P : Pair.{w}} (U : OpenCover P.space ι) :
    smallComplex R (P := P) U ⟶ coverTotal R U := by
  let K := coverBicomplex R (P := P) U
  let f : ∀ q, (smallComplex R U).X q ⟶ (K.X 0).X q :=
    fun q => ModuleCat.ofHom ((smallAugmentation R U q).comp ULift.moduleEquiv.toLinearMap)
  refine CochainComplex.ofHom (fun q => f q ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) ?_
  intro q
  have h := total_d_on_summand (K := K) 0 q q (Nat.zero_add q)
  simp only [pow_zero, one_smul] at h
  change (f q ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) ≫ (K.total (up ℕ)).d q (q+1) =
    (smallComplex R U).d q (q+1) ≫ f (q+1) ≫ K.ιTotal (up ℕ) 0 (q+1) (q+1) (Nat.zero_add _)
  rw [Category.assoc, h, Preadditive.comp_add, ← Category.assoc (f q), ← Category.assoc (f q)]
  have hzero : f q ≫ (K.d 0 (0+1)).f q = 0 := by
    dsimp only [K, coverBicomplex]
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x : 1
    exact congrFun (congrArg DFunLike.coe (smallAugmentationLaws R U q).1) x.down
  rw [hzero, Limits.zero_comp, zero_add, ← Category.assoc]
  congr 1
  dsimp only [K, coverBicomplex, column, smallComplex]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  ext x : 1
  exact congrFun (congrArg DFunLike.coe (smallAugmentationLaws R U q).2) x.down

def nerveToTotal (R : Type u) [CommRing R] {X : TopCat.{w}} (U : OpenCover X ι) :
    nerveComplex R (P := Spec.AbsolutePair X) U ⟶ coverTotal R (P := Spec.AbsolutePair X) U := by
  let K := coverBicomplex R (P := Spec.AbsolutePair X) U
  let f : ∀ p, (nerveComplex R (P := Spec.AbsolutePair X) U).X p ⟶ (K.X p).X 0 :=
    fun p => ModuleCat.ofHom ((nerveAugmentation R U p).comp ULift.moduleEquiv.toLinearMap)
  refine CochainComplex.ofHom (fun p => f p ≫ K.ιTotal (up ℕ) p 0 p rfl) ?_
  intro p
  have h := total_d_on_summand (K := K) p 0 p rfl
  change (f p ≫ K.ιTotal (up ℕ) p 0 p rfl) ≫ (K.total (up ℕ)).d p (p+1) =
    (nerveComplex R (P := Spec.AbsolutePair X) U).d p (p+1) ≫ f (p+1) ≫
      K.ιTotal (up ℕ) (p+1) 0 (p+1) rfl
  rw [Category.assoc, h, Preadditive.comp_add, Units.smul_def, Preadditive.comp_zsmul,
    ← Category.assoc (f p), ← Category.assoc (f p)]
  have hzero : f p ≫ (K.X p).d 0 (0+1) = 0 := by
    change f p ≫ (column R (P := Spec.AbsolutePair X) U p).d 0 (0+1) = 0
    dsimp only [column]
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x : 1
    exact congrFun (congrArg DFunLike.coe (nerveAugmentationLaws R U p).1) x.down
  rw [hzero, Limits.zero_comp, smul_zero, add_zero, ← Category.assoc]
  congr 1
  dsimp only [K, coverBicomplex, nerveComplex]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  ext x : 1
  exact congrFun (congrArg DFunLike.coe (nerveAugmentationLaws R U p).2) x.down


section Alternating

private lemma sortingPerm_point {p : ℕ} (a : Fin (p+1) → κ) (h : Function.Injective a)
    (i : Fin (p+1)) : Spec.sorted a h (Spec.sortingPerm a h i) = a i := by
  change ((Equiv.ofInjective (Spec.sorted a h) (Spec.sorted a h).injective)
      ((Equiv.ofInjective (Spec.sorted a h) (Spec.sorted a h).injective).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

private lemma sorted_emb {p : ℕ} (t : Tuple κ p) : Spec.sorted t t.injective = t := by
  ext i
  have eq := (Spec.sorted t t.injective).strictMono.range_inj_of_wellFoundedLT t.strictMono
  exact congrFun (eq.mp (Spec.range_sorted t t.injective)) i

private def alternating {p : ℕ} (c : Tuple κ p → R) (a : Fin (p+1) → κ) : R := by
  classical
  exact if h : Function.Injective a then
    (Equiv.Perm.sign (Spec.sortingPerm a h) : ℤ) • c (Spec.sorted a h)
  else 0

private theorem alternating_increasing {p : ℕ} (c : Tuple κ p → R) (t : Tuple κ p) :
    alternating c t = c t := by
  have h : Spec.sortingPerm t t.injective = 1 := by
    ext i : 1
    apply t.injective
    simpa only [sorted_emb, Equiv.Perm.one_apply] using sortingPerm_point t t.injective i
  simp [alternating, t.injective, sorted_emb, h]

private lemma alternating_perm {p : ℕ} (c : Tuple κ p → R) (a : Fin (p+1) → κ)
    (e : Equiv.Perm (Fin (p+1))) :
    alternating c (a ∘ e) = (Equiv.Perm.sign e : ℤ) • alternating c a := by
  by_cases ha : Function.Injective a
  · have hb := ha.comp e.injective
    have hEq : Spec.sorted (a ∘ e) hb = Spec.sorted a ha := by
      have hh := (Spec.sorted (a ∘ e) hb).strictMono.range_inj_of_wellFoundedLT
        (Spec.sorted a ha).strictMono
      ext i
      refine congrFun (hh.mp ?_) i
      rw [Spec.range_sorted, Spec.range_sorted, Set.range_comp, e.surjective.range_eq, Set.image_univ]
    have hp : Spec.sortingPerm (a ∘ e) hb = Spec.sortingPerm a ha * e := by
      ext i : 1
      apply (Spec.sorted a ha).injective
      rw [← hEq, sortingPerm_point]
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      rw [hEq, sortingPerm_point]
    simp only [alternating, dite_eq_left ha, dite_eq_left hb, hp, hEq, map_mul, Units.val_mul]
    rw [mul_comm, mul_smul]
  · have hb : ¬ Function.Injective (a ∘ e) := by
      intro h
      apply ha
      intro i j hij
      have h' : (a ∘ e) (e.symm i) = (a ∘ e) (e.symm j) := by simpa using hij
      simpa using congrArg e (h h')
    simp [alternating, ha, hb]

private def deletePerm {p : ℕ} (e : Equiv.Perm (Fin (p+2))) (i : Fin (p+2)) :
    Equiv.Perm (Fin (p+1)) :=
  (Equiv.Perm.decomposeFin' (e * i.cycleRange.symm)).2

private lemma deletePerm_decompose {p : ℕ} (e : Equiv.Perm (Fin (p+2))) (i : Fin (p+2)) :
    Equiv.Perm.decomposeFin'Symm (e i) (deletePerm e i) = e * i.cycleRange.symm := by
  have h := Equiv.Perm.decomposeFin'.symm_apply_apply (e * i.cycleRange.symm)
  change Equiv.Perm.decomposeFin'Symm _ _ = _ at h
  have h0 : (Equiv.Perm.decomposeFin' (e * i.cycleRange.symm)).1 = e i := by
    simpa only [Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.mul_apply, Fin.cycleRange_symm_zero]
      using congrArg (fun σ : Equiv.Perm (Fin (p+2)) => σ 0) h
  simpa only [deletePerm, h0] using h

private lemma deletePerm_point {p : ℕ} (e : Equiv.Perm (Fin (p+2))) (i : Fin (p+2))
    (j : Fin (p+1)) : (e i).succAbove (deletePerm e i j) = e (i.succAbove j) := by
  simpa using congrArg (fun σ : Equiv.Perm (Fin (p+2)) => σ j.succ) (deletePerm_decompose e i)

private lemma deletePerm_sign {p : ℕ} (e : Equiv.Perm (Fin (p+2))) (i : Fin (p+2)) :
    (-1 : ℤ)^i.val * (Equiv.Perm.sign (deletePerm e i) : ℤ) =
      (Equiv.Perm.sign e : ℤ) * (-1 : ℤ)^(e i).val := by
  have h := congrArg (fun σ : Equiv.Perm (Fin (p+2)) => (Equiv.Perm.sign σ : ℤ))
    (deletePerm_decompose e i)
  simp only [Equiv.Perm.sign_decomposeFin'Symm, map_mul, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
  have square (m : ℕ) : ((-1 : ℤ)^m)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  linear_combination (-1 : ℤ)^i.val * (-1 : ℤ)^(e i).val * h -
    (-1 : ℤ)^i.val * (Equiv.Perm.sign (deletePerm e i) : ℤ) * square (e i).val +
    (Equiv.Perm.sign e : ℤ) * (-1 : ℤ)^(e i).val * square i.val

private lemma signed_delete_perm {p : ℕ} (c : Tuple κ p → R) (a : Fin (p+2) → κ)
    (e : Equiv.Perm (Fin (p+2))) (i : Fin (p+2)) :
    (-1 : ℤ)^i.val • alternating c ((a ∘ e) ∘ i.succAbove) =
      (Equiv.Perm.sign e : ℤ) • ((-1 : ℤ)^(e i).val • alternating c (a ∘ (e i).succAbove)) := by
  have h : (a ∘ e) ∘ i.succAbove = (a ∘ (e i).succAbove) ∘ deletePerm e i :=
    funext fun j => congrArg a (deletePerm_point e i j).symm
  rw [h, alternating_perm, ← mul_smul, deletePerm_sign, mul_smul]

private lemma alternating_face_sum {p : ℕ} (c : Tuple κ p → R) (a : Fin (p+2) → κ) :
    (∑ i : Fin (p+2), (-1 : ℤ)^i.val • alternating c (a ∘ i.succAbove)) =
      alternating (fun t => ∑ i : Fin (p+2), (-1 : ℤ)^i.val • c (delete t i)) a := by
  classical
  by_cases ha : Function.Injective a
  · let t := Spec.sorted a ha
    let e := Spec.sortingPerm a ha
    have h : a = t ∘ e := funext fun i => (sortingPerm_point a ha i).symm
    conv_lhs => rw [h]
    simp_rw [signed_delete_perm c t e]
    rw [← Finset.smul_sum,
      Equiv.sum_comp e (fun i => (-1 : ℤ)^i.val • alternating c (t ∘ i.succAbove))]
    simp only [alternating, dite_eq_left ha]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((-1 : ℤ)^i.val • ·) (alternating_increasing c (delete t i))
  · rw [alternating, dite_eq_right ha]
    obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp ha
    have hs : a ∘ Equiv.swap i j = a := by
      funext k
      by_cases hi : k = i
      · subst k; simpa using he.symm
      by_cases hj : k = j
      · subst k; simpa using he
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    have hj := signed_delete_perm c a (Equiv.swap i j) i
    rw [hs] at hj
    simp only [Equiv.swap_apply_left, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one,
      neg_one_zsmul] at hj
    rw [Fintype.sum_eq_add i j hne, hj, neg_add_cancel]
    intro k hk
    have hinj : ¬Function.Injective (a ∘ k.succAbove) := by
      obtain ⟨i',hi⟩ := Fin.exists_succAbove_eq hk.1.symm
      obtain ⟨j',hj⟩ := Fin.exists_succAbove_eq hk.2.symm
      intro h
      exact hne (hi.symm.trans ((congrArg k.succAbove (h (by simpa [hi,hj] using he))).trans hj))
    simp [alternating, hinj]

end Alternating


private def valueAt {p q : ℕ} (a : C R P U p q) (s : Simplex P.space q) (t : Tuple ι p) : R := by
  classical
  exact if h : supported (intersection U t) s then (a t).1 ⟨s, h⟩ else 0

private lemma valueAt_supported {p q : ℕ} (a : C R P U p q) (s : Simplex P.space q)
    (t : Tuple ι p) (h : supported (intersection U t) s) :
    valueAt a s t = (a t).1 ⟨s, h⟩ := by
  simp [valueAt, h]

private lemma pullback_alternating (f : Subordinate U V) {p q : ℕ}
    (a : C R Q V p q) (t : Tuple ι p) (s : LocalSimplex P (intersection U t) q) :
    (pullback R f p q a t).1 s =
      alternating (valueAt a (Spec.mapSimplex f.map.map s.1)) (f.index ∘ t) := by
  by_cases h : Function.Injective (f.index ∘ t)
  · rw [pullback_apply_of_injective f _ _ h, alternating, dite_eq_left h,
      valueAt_supported _ _ _ (Spec.map_supported _ (map_intersection f t h) s.2)]
  · simp [pullback_apply_of_repeated f _ t h, alternating, h]

private lemma zsign_mul (i : ℕ) (x : R) : (-1 : R)^i * x = (-1 : ℤ)^i • x := by
  simp

omit [LinearOrder κ] in
private lemma index_delete (f : Subordinate U V) {p : ℕ} (t : Tuple ι (p+1))
    (i : Fin (p+2)) : (f.index ∘ delete t i) = (f.index ∘ t) ∘ i.succAbove := rfl

theorem horizontalPullback : Spec.horizontalPullback_type := by
  intro R _ P Q ι κ _ _ U V f p q
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  simp only [LinearMap.comp_apply, horizontal_apply, pullback_alternating, zsign_mul]
  simp_rw [index_delete f t]
  rw [alternating_face_sum (valueAt a (Spec.mapSimplex f.map.map s.1)) (f.index ∘ t)]
  by_cases h : Function.Injective (f.index ∘ t)
  · rw [alternating, alternating, dite_eq_left h, dite_eq_left h]
    have hs := Spec.map_supported _ (map_intersection f t h) s.2
    rw [valueAt_supported _ _ _ hs, horizontal_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [zsign_mul, valueAt_supported _ _ _ (hs.trans (intersection_delete_mono _ i))]
  · simp [alternating, h]

private lemma nervePullback_apply (f : Subordinate U V) {p : ℕ} (a : Nerve R Q V p)
    (t : Tuple ι p) (h : (intersection U t).Nonempty) :
    (nervePullback R f p a).1 t = alternating a.1 (f.index ∘ t) := by
  simp [Spec.nervePullback, h, alternating]

theorem nervePullbackLaws : Spec.nervePullbackLaws_type := by
  intro R _ P Q ι κ _ _ U V f p
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext t
  by_cases ht : (intersection U t).Nonempty
  · simp only [LinearMap.comp_apply, nerveD_apply _ _ ht, nervePullback_apply _ _ _ ht]
    simp only [nervePullback_apply _ _ _ (ht.mono (intersection_delete_mono _ _)), zsign_mul]
    simp_rw [index_delete f t]
    rw [alternating_face_sum a.1 (f.index ∘ t)]
    by_cases h : Function.Injective (f.index ∘ t)
    · rw [alternating, alternating, dite_eq_left h, dite_eq_left h]
      have hn : (intersection V (Spec.sorted (f.index ∘ t) h)).Nonempty :=
        ⟨_, map_intersection f t h ht.choose_spec⟩
      rw [nerveD_apply _ _ hn]
      simp only [zsign_mul]
    · simp [alternating, h]
  · exact ((nerveD R U p (nervePullback R f p a)).property t ht).trans
      ((nervePullback R f (p+1) (nerveD R V p a)).property t ht).symm


theorem nerveAugmentationPullback : Spec.nerveAugmentationPullback_type := by
  intro R _ X Y ι κ _ _ U V f p
  apply LinearMap.ext
  intro a
  funext t
  apply Subtype.ext
  funext s
  have h : (Spec.intersection (P := Spec.AbsolutePair X) U t).Nonempty :=
    ⟨_, s.2 ⟨default, rfl⟩⟩
  simp only [LinearMap.comp_apply, nerveAug_apply, nervePullback_apply _ _ _ h, pullback_alternating]
  by_cases hi : Function.Injective (f.index ∘ t)
  · simp only [alternating, dite_eq_left hi, valueAt_supported _ _ _
      (Spec.map_supported _ (map_intersection f t hi) s.2), nerveAug_apply]
  · simp [alternating, hi]

section LocalComparison
open P202Specs.CohomologyPairs

def localSimplexEquiv (P : Pair.{w}) (S : Set P.space) (q : ℕ) :
    Simplex (Spec.pairOn P S).space q ≃ LocalSimplex P S q where
  toFun := Spec.simplexInclusion P S q
  invFun s := (simplexEquiv (Spec.pairOn P S).space q).symm
    ⟨fun x => ⟨simplexEquiv P.space q s.1 x, s.2 ⟨x, rfl⟩⟩,
      (simplexEquiv P.space q s.1).continuous.subtype_mk _⟩
  left_inv s := by
    apply (simplexEquiv (Spec.pairOn P S).space q).injective
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv s := by
    apply Subtype.ext
    apply (simplexEquiv P.space q).injective
    ext x
    let ss : C(Convexity.StdSimplex ℝ (Fin (q+1)), S) :=
      ⟨fun x => ⟨simplexEquiv P.space q s.1 x, s.2 ⟨x, rfl⟩⟩,
        (simplexEquiv P.space q s.1).continuous.subtype_mk _⟩
    exact congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (q+1)), S) => (f x).val)
      ((simplexEquiv (Spec.pairOn P S).space q).apply_symm_apply ss)

private lemma localSimplexEquiv_supported (P : Pair.{w}) (S : Set P.space) (q : ℕ)
    (s : Simplex (Spec.pairOn P S).space q) :
    supported P.subspace ((localSimplexEquiv P S q) s).1 ↔ InSubspace (Spec.pairOn P S) q s := by
  constructor
  · intro h x
    exact h ⟨x, rfl⟩
  · rintro h _ ⟨x,rfl⟩
    exact h x

private lemma inclusion_face (P : Pair.{w}) (S : Set P.space) {q : ℕ}
    (s : Simplex (Spec.pairOn P S).space (q+1)) (j : Fin (q+2)) :
    Spec.simplexInclusion P S q (face j s) =
      ⟨face j (Spec.simplexInclusion P S (q+1) s).1,
        Spec.face_supported (Spec.simplexInclusion P S (q+1) s).2 j⟩ := by
  apply Subtype.ext
  exact mapSimplex_face (P := Spec.pairOn P S) (Q := P) _ s j

def vanishingCoordinates (R : Type u) [CommRing R] (P : Pair.{w}) (S : Set P.space) (q : ℕ) :
    vanishingCochains R R (Spec.pairOn P S) q ≃ₗ[R] Local R P S q := by
  let e := localSimplexEquiv P S q
  let l := Finsupp.llift R R R (Simplex (Spec.pairOn P S).space q)
  let forward (a : vanishingCochains R R (Spec.pairOn P S) q) : Local R P S q :=
    ⟨fun s => l.symm a.1 (e.symm s), by
      intro s hs
      change a.1 (Finsupp.single (e.symm s) 1) = 0
      apply (P202.CohomologyPairs.vanishing_on_simplices R R (Spec.pairOn P S) q a.1).mp a.2
      apply (localSimplexEquiv_supported P S q (e.symm s)).mp
      change supported P.subspace (e (e.symm s)).1
      simpa only [e.apply_symm_apply] using hs⟩
  let backward (a : Local R P S q) : vanishingCochains R R (Spec.pairOn P S) q :=
    ⟨l (fun s => a.1 (e s)), by
      apply (P202.CohomologyPairs.vanishing_on_simplices R R (Spec.pairOn P S) q _).mpr
      intro s hs
      have h := congrFun (l.symm_apply_apply (fun s => a.1 (e s))) s
      exact h.trans (a.2 (e s) ((localSimplexEquiv_supported P S q s).mpr hs))⟩
  refine { toFun := forward, invFun := backward, left_inv := ?left, right_inv := ?right,
           map_add' := ?add, map_smul' := ?smul }
  case left =>
    intro a
    apply Subtype.ext
    change l (fun s => l.symm a.1 (e.symm (e s))) = a.1
    simp
  case right =>
    intro a
    apply Subtype.ext
    funext s
    change l.symm (l (fun s => a.1 (e s))) (e.symm s) = a.1 s
    simp
  case add =>
    intro a b
    apply Subtype.ext
    funext s
    change l.symm (a.1 + b.1) (e.symm s) = _
    rw [map_add]
    rfl
  case smul =>
    intro r a
    apply Subtype.ext
    funext s
    change l.symm (r • a.1) (e.symm s) = _
    rw [map_smul]
    rfl

theorem localComparison : Spec.localComparison_type := by
  intro R _ P S
  let L := Spec.pairOn P S
  have h (q : ℕ) :
      ∃ e : (chainQuotient R R L q →ₗ[R] R) ≃ₗ[R] vanishingCochains R R L q,
        ∀ (a : chainQuotient R R L q →ₗ[R] R) (c : Chains R L.space q),
          (e a).1 c = a (Submodule.Quotient.mk c) :=
    P202.CohomologyPairs.quotient_vanishing R R L q
  choose e he using h
  let E (q : ℕ) :=
    (show (relativeCochains R R L).X (q : ℤ) ≃ₗ[R] (chainQuotient R R L q →ₗ[R] R) from
      quotientCochainsEquiv R R L q).trans ((e q).trans (vanishingCoordinates R P S q))
  refine ⟨E, ?_, ?_⟩
  · intro q a s
    change (e q (quotientCochainsEquiv R R L q a)).1
      (Finsupp.single ((localSimplexEquiv P S q).symm ((localSimplexEquiv P S q) s)) 1) = _
    rw [Equiv.symm_apply_apply]
    exact he q (show chainQuotient R R L q →ₗ[R] R from quotientCochainsEquiv R R L q a) _
  · intro q a s
    obtain ⟨t,rfl⟩ := (localSimplexEquiv P S (q+1)).surjective s
    have formula (k : ℕ) (b : (relativeCochains R R L).X (k : ℤ)) (r : Simplex L.space k) :
        (E k b).1 (Spec.simplexInclusion P S k r) =
          ordinaryCochainsEquiv R R L.space k ((relativeToAbsolute R R L).f (k : ℤ) b)
            (Finsupp.single r 1) := by
      change (e k (quotientCochainsEquiv R R L k b)).1
        (Finsupp.single ((localSimplexEquiv P S k).symm ((localSimplexEquiv P S k) r)) 1) = _
      rw [Equiv.symm_apply_apply]
      exact (he k (show chainQuotient R R L k →ₗ[R] R from quotientCochainsEquiv R R L k b) _).trans
        (P202.CohomologyPairs.quotient_identification R R L k b _)
    change (E (q+1) ((relativeCochains R R L).d (q : ℤ) ((q+1 : ℕ) : ℤ) a)).1
      (Spec.simplexInclusion P S (q+1) t) = _
    rw [formula]
    have hc := congrArg (fun f => f a)
      ((relativeToAbsolute R R L).comm (q : ℤ) ((q+1 : ℕ) : ℤ))
    simp only [ModuleCat.comp_apply] at hc
    rw [← hc]
    let b := (relativeToAbsolute R R L).f (q : ℤ) a
    have hb := P202.CohomologyPairs.natural_coboundary R R L.space q
      (ordinaryCochainsEquiv R R L.space q b) (Finsupp.single t 1)
    rw [LinearEquiv.symm_apply_apply] at hb
    rw [hb, P202.SingularChains.boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = (-1 : R)^j.val * (E q a).1
      ⟨face j (Spec.simplexInclusion P S (q+1) t).1, _⟩
    rw [← inclusion_face, formula, map_zsmul, ← zsign_mul]

end LocalComparison


section BundledPullbacks
variable {η : Type v} [LinearOrder η] {W : OpenCover Q.space η}

def bicomplexPullback (f : Subordinate U W) :
    coverBicomplex R W ⟶ coverBicomplex R U :=
  HomologicalComplex₂.homMk
    (fun pq => ModuleCat.ofHom (pullback R f pq.1 pq.2))
    (by
      intro p p' q h
      change p+1 = p' at h
      subst p'
      dsimp only [coverBicomplex]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact horizontalPullback R f p q)
    (by
      intro p q q' h
      change q+1 = q' at h
      subst q'
      dsimp only [coverBicomplex, column]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact verticalPullback R f p q)

def totalPullback (f : Subordinate U W) : coverTotal R W ⟶ coverTotal R U :=
  HomologicalComplex₂.total.map (bicomplexPullback f) (up ℕ)

def smallComplexPullback (f : Subordinate U W) : smallComplex R W ⟶ smallComplex R U :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (liftLinear (smallPullback R f q))) (by
    intro q
    simp only [smallComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x : 1
    exact congrArg ULift.up
      (congrFun (congrArg DFunLike.coe (smallPullbackLaws R f q).1) x.down))

def nerveComplexPullback (f : Subordinate U W) : nerveComplex R W ⟶ nerveComplex R U :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (liftLinear (nervePullback R f p))) (by
    intro p
    simp only [nerveComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x : 1
    exact congrArg ULift.up (congrFun (congrArg DFunLike.coe (nervePullbackLaws R f p)) x.down))

end BundledPullbacks


section AugmentationNaturality
variable {η : Type v} [LinearOrder η] {W : OpenCover Q.space η}

theorem smallToTotal_natural (f : Subordinate U W) :
    smallComplexPullback (R := R) f ≫ smallToTotal R U =
      smallToTotal R W ≫ totalPullback f := by
  apply HomologicalComplex.Hom.ext
  funext q
  simp only [HomologicalComplex.comp_f]
  let K := coverBicomplex R (P := P) U
  let L := coverBicomplex R (P := Q) W
  let aU : (smallComplex R U).X q ⟶ (K.X 0).X q :=
    ModuleCat.ofHom ((smallAugmentation R U q).comp ULift.moduleEquiv.toLinearMap)
  let aW : (smallComplex R W).X q ⟶ (L.X 0).X q :=
    ModuleCat.ofHom ((smallAugmentation R W q).comp ULift.moduleEquiv.toLinearMap)
  let m : L ⟶ K := bicomplexPullback f
  change (smallComplexPullback f).f q ≫ (aU ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) =
    (aW ≫ L.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) ≫
      (HomologicalComplex₂.total.map m (up ℕ)).f q
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  ext x : 1
  exact congrFun (congrArg DFunLike.coe (smallPullbackLaws R f q).2) x.down

theorem nerveToTotal_natural {X Y : TopCat.{w}} {U : OpenCover X ι} {W : OpenCover Y η}
    (f : Subordinate (P := Spec.AbsolutePair X) (Q := Spec.AbsolutePair Y) U W) :
    nerveComplexPullback (R := R) f ≫ nerveToTotal R U =
      nerveToTotal R W ≫ totalPullback f := by
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [HomologicalComplex.comp_f]
  let K := coverBicomplex R (P := Spec.AbsolutePair X) U
  let L := coverBicomplex R (P := Spec.AbsolutePair Y) W
  let aU : (nerveComplex R (P := Spec.AbsolutePair X) U).X p ⟶ (K.X p).X 0 :=
    ModuleCat.ofHom ((nerveAugmentation R U p).comp ULift.moduleEquiv.toLinearMap)
  let aW : (nerveComplex R (P := Spec.AbsolutePair Y) W).X p ⟶ (L.X p).X 0 :=
    ModuleCat.ofHom ((nerveAugmentation R W p).comp ULift.moduleEquiv.toLinearMap)
  let m : L ⟶ K := bicomplexPullback f
  change (nerveComplexPullback f).f p ≫ (aU ≫ K.ιTotal (up ℕ) p 0 p rfl) =
    (aW ≫ L.ιTotal (up ℕ) p 0 p rfl) ≫ (HomologicalComplex₂.total.map m (up ℕ)).f p
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  ext x : 1
  exact congrFun (congrArg DFunLike.coe (nerveAugmentationPullback R f p)) x.down

end AugmentationNaturality

end Geo0702.CoverComplex

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalReconstruction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalStrictEquivalence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams

/-!
# Reconstruction from the zero row

For each horizontal degree d we form a bisimplicial set. Its nth row is
the maximal groupoid of maps from Δ[d] into the nth row of the given model.
Its two axes are the original space at d (via recovery) and Γ of the zero
row at d. We compare them by including both into the diagonal.

* Transposition and the spine argument of Joyal–Tierney, Lemma 3.5,
  give inner fibrations on restriction in the vertical parameter.
  Completeness supplies lifts of equivalences.
* PrismLift proves that the induced maps on mapping cores are fibrations.
  Matrix identifies the resulting spaces with compatible families.
* Diag proves the comparison for any grid with the two indicated lifting
  properties. Its proof extends families over stars of simplices.
* Matrix.link assembles these comparisons naturally in d. Strict
  realization then gives the required isomorphism.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalReconstruction
open Mot Mot.SegalModel MotCategoriesComparison MotCategoriesComparison.Strict

abbrev Model := {S : SSet.{u}ᵒᵖ ⥤ SSet.{u} // CompleteModel S}
abbrev diagram (Y : Model.{u}) := stdSimplex.op ⋙ Y.val
abbrev line (Y : Model.{u}) (n : SimplexCategoryᵒᵖ) :=
  diagram Y ⋙ (evaluation _ _).obj n
abbrev sections (Y : Model.{u}) := Y.val
lemma sectionsKan (A : SSet.{u}) (Y : Model.{u}) : (Y.val.obj (op A)).KanComplex :=
  Y.property.1 A

def density (A : SSet.{u}) (Y : Model.{u}) (n : SimplexCategoryᵒᵖ) :
    (Y.val.obj (op A)).obj n ≃ (A ⟶ line Y n) :=
  Equiv.ofBijective (comparison Y.val A n) (Y.property.2.1 A n)

variable {A B : SSet.{u}} {Y : Model.{u}}
section Dual
variable {U V : SSet.{u}}

def dual (Y : Model.{u}) (U : SSet.{u}) : SSet.{u} where
  obj d := U ⟶ (diagram Y).obj d
  map f := ↾fun x => x ≫ (diagram Y).map f
  map_id := by intro d; ext x : 3; change x ≫ (diagram Y).map (𝟙 _) = x; simp
  map_comp := by
    intro d e l f g
    ext x : 3
    change x ≫ (diagram Y).map (f ≫ g) = (x ≫ (diagram Y).map f) ≫ (diagram Y).map g
    simp

def dualMap (Y : Model.{u}) (i : U ⟶ V) : dual Y V ⟶ dual Y U where
  app _ := ↾fun p => i ≫ p
  naturality := by
    intro d e a
    ext p : 3
    exact (Category.assoc i p ((diagram Y).map a)).symm

def transpose (p : U ⟶ (sections Y).obj (op A)) : A ⟶ dual Y U where
  app _ := ↾fun x => p ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op
  naturality := by
    intro d e f
    ext x : 3
    change p ≫ (sections Y).map (SSet.yonedaEquiv.symm (A.map f.unop.op x)).op =
      (p ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op) ≫
        (sections Y).map (stdSimplex.map f.unop).op
    rw [← SSet.yonedaEquiv_symm_naturality_left,Category.assoc,← Functor.map_comp]
    rfl

def sample (p : A ⟶ dual Y U) {n : SimplexCategoryᵒᵖ} (x : U.obj n) : A ⟶ line Y n where
  app d := ↾fun t => (p.app d t).app n x
  naturality := by
    intro d e f
    ext t : 3
    change (p.app e (A.map f t)).app n x = _
    rw [NatTrans.naturality_apply]
    rfl

lemma sample_transpose (p : U ⟶ (sections Y).obj (op A)) {n : SimplexCategoryᵒᵖ} (x : U.obj n) :
    sample (transpose p) x = density A Y n (p.app _ x) := rfl

def untranspose (p : A ⟶ dual Y U) : U ⟶ (sections Y).obj (op A) where
  app n := ↾fun x => (density A Y n).symm (sample p x)
  naturality := by
    intro n m f
    ext x : 3
    apply (density A Y m).injective
    change density A Y m ((density A Y m).symm (sample p (U.map f x))) =
      density A Y m (((sections Y).obj (op A)).map f ((density A Y n).symm (sample p x)))
    rw [Equiv.apply_symm_apply]
    ext d t : 4
    let i := (sections Y).map (SSet.yonedaEquiv.symm t).op
    change (p.app d t).app m (U.map f x) =
      i.app m (((sections Y).obj (op A)).map f ((density A Y n).symm (sample p x)))
    erw [NatTrans.naturality_apply (show U ⟶ (diagram Y).obj d from p.app d t),NatTrans.naturality_apply i]
    exact congrArg (((diagram Y).obj d).map f)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((density A Y n).apply_symm_apply (sample p x)).symm d) t)

lemma sample_ext {p q : A ⟶ dual Y U}
    (h : ∀ n (x : U.obj n), sample p x = sample q x) : p = q := by
  ext d t : 4
  change (show U ⟶ (diagram Y).obj d from p.app d t) = q.app d t
  ext n x : 4
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h n x) d) t

def transposition (Y : Model.{u}) (A U : SSet.{u}) :
    (U ⟶ (sections Y).obj (op A)) ≃ (A ⟶ dual Y U) where
  toFun := transpose
  invFun := untranspose
  left_inv p := by
    ext n x : 4
    exact (density A Y n).symm_apply_apply (p.app _ x)
  right_inv p := by
    apply sample_ext
    intro n x
    rw [sample_transpose]
    exact (density A Y n).apply_symm_apply (sample p x)

lemma trans_pre (p : V ⟶ (sections Y).obj (op A)) (j : U ⟶ V) :
    transposition Y A U (j ≫ p) = transposition Y A V p ≫ dualMap Y j := by
  ext d x : 4
  exact Category.assoc j p ((sections Y).map (SSet.yonedaEquiv.symm x).op)

lemma trans_post (p : U ⟶ (sections Y).obj (op B)) (i : A ⟶ B) :
    transposition Y A U (p ≫ (sections Y).map i.op) = i ≫ transposition Y B U p := by
  ext d x : 4
  change (p ≫ (sections Y).map i.op) ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op =
    p ≫ (sections Y).map (SSet.yonedaEquiv.symm (i.app d x)).op
  erw [Category.assoc,← Functor.map_comp,← SSet.yonedaEquiv_symm_comp]
  rfl

lemma lifting (Y : Model.{u}) (i : A ⟶ B) (j : U ⟶ V) :
    HasLiftingProperty j ((sections Y).map i.op) ↔ HasLiftingProperty i (dualMap Y j) := by
  constructor
  · intro h
    constructor
    intro a b sq
    obtain ⟨p,rfl⟩ := (transposition Y A V).surjective a
    obtain ⟨q,rfl⟩ := (transposition Y B U).surjective b
    have w : CommSq q j ((sections Y).map i.op) p := by
      constructor
      apply (transposition Y A U).injective
      rw [trans_post,trans_pre,sq.w]
    exact ⟨⟨transposition Y B V w.lift,by rw [← trans_post,w.fac_right],
      by rw [← trans_pre,w.fac_left]⟩⟩
  · intro h
    constructor
    intro a b sq
    have w : CommSq (transposition Y A V b) i (dualMap Y j) (transposition Y B U a) := by
      constructor
      rw [← trans_pre,← trans_post,sq.w]
    obtain ⟨p,hp⟩ := (transposition Y B V).surjective w.lift
    exact ⟨⟨p,by apply (transposition Y B U).injective; rw [trans_pre,hp,w.fac_right],
      by apply (transposition Y A V).injective; rw [trans_post,hp,w.fac_left]⟩⟩

theorem trivial_iff (Y : Model.{u}) (i : A ⟶ B) :
    Mot.Kan.Trivial ((sections Y).map i.op) ↔
      ∀ n : ℕ, HasLiftingProperty i (dualMap Y ∂Δ[n].ι) := by
  rw [← MotKan.boundary]
  exact forall_congr' (fun n => lifting Y i _)

end Dual
open HomotopicalAlgebra MotKan
open scoped SSet.modelCategoryQuillen

variable {C : SSet.{u}}

def good (Y : Model.{u}) (i : A ⟶ B) : Prop :=
  Mot.Kan.Trivial ((sections Y).map i.op)

lemma cancelTrivial [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (p : A ⟶ B) (q : B ⟶ C) [Fibration p]
    (hq : Mot.Kan.Trivial q) (hpq : Mot.Kan.Trivial (p ≫ q)) :
    Mot.Kan.Trivial p := by
  refine (MotKan.equivalence p).mpr ⟨inferInstance,(weakIso p).mpr ?_⟩
  have h := trivialIso q hq
  have k := trivialIso _ hpq
  constructor
  · have w := k.1
    rwa [compZero,Function.Bijective.of_comp_iff' h.1] at w
  · intro n x
    have w := k.2 n x
    rwa [groupComp,Function.Bijective.of_comp_iff' (h.2 _ _)] at w

lemma good_cancel (i : A ⟶ B) (j : B ⟶ C) (hj : Fibration ((sections Y).map j.op))
    (hi : good Y i) (hij : good Y (i ≫ j)) : good Y j := by
  have := sectionsKan A Y
  have := sectionsKan B Y
  have := sectionsKan C Y
  apply cancelTrivial _ _ hi
  unfold good at hij
  rw [op_comp,Functor.map_comp] at hij
  exact hij

/-! The face attachments in Joyal–Tierney, Lemma 3.5. The only fibration
input used for cancellation is restriction from a simplex to a subcomplex. -/
open SSet.Subcomplex
lemma attach (D E : B.Subcomplex) (f : A ⟶ B) [Mono f]
    (he : D ⊔ Subcomplex.range f = E)
    (h : good Y (D.preimage f).ι) :
    good Y (Subcomplex.homOfLE (show D ≤ E from he ▸ le_sup_left)) := by
  have hi : D ⊓ Subcomplex.range f = (D.preimage f).image f := by
    ext n x
    change (_ ∧ ∃ y, f.app n y = x) ↔ ∃ y, f.app n y ∈ D.obj n ∧ f.app n y = x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨_,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,_,rfl⟩
  let s := Lattice.BicartSq.mk he hi
  have : Mono ((D.preimage f).toImage f) :=
    mono_of_mono_fac ((D.preimage f).toImage_ι f)
  have : IsIso ((D.preimage f).toImage f) := isIso_of_mono_of_epi _
  let e : Arrow.mk (D.preimage f).ι ≅ Arrow.mk (Subcomplex.homOfLE s.le₁₃) :=
    Arrow.isoMk (asIso ((D.preimage f).toImage f)) (asIso (toRange f)) rfl
  apply (trivial_iff Y _).mpr
  intro n
  have := (trivial_iff Y _).mp h n
  have := HasLiftingProperty.of_arrow_iso_left e (dualMap Y ∂Δ[n].ι)
  exact (Subcomplex.BicartSq.isPushout s).hasLiftingProperty _

namespace Faces
variable {n : ℕ}

def region (S : Finset (Fin (n+1))) : (Δ[n] : SSet.{u}).Subcomplex where
  obj m := {x | x ∈ (Spine.chain n).obj m ∨ ∃ i ∈ S, i ∉ Set.range (stdSimplex.objEquiv x).toOrderHom}
  map f _ h := by
    rcases h with h|⟨i,hi,h⟩
    · exact Or.inl ((Spine.chain n).map f h)
    exact Or.inr ⟨i,hi,fun ⟨j,hj⟩ => h ⟨f.unop.toOrderHom j,hj⟩⟩

lemma empty : region.{u} (∅ : Finset (Fin (n+1))) = Spine.chain n := by
  ext m x
  change (_ ∨ ∃ i ∈ (∅ : Finset (Fin (n+1))), i ∉ Set.range (stdSimplex.objEquiv x).toOrderHom) ↔ _
  simp

lemma add (S : Finset (Fin (n+2))) (b : Fin (n+2)) :
    region.{u} S ⊔ Subcomplex.range (stdSimplex.δ b) = region (insert b S) := by
  rw [stdSimplex.range_δ]
  ext ⟨⟨m⟩⟩ x
  change (_ ∨ x ∈ (stdSimplex.face {b}ᶜ).obj _) ↔
    x ∈ (Spine.chain _).obj _ ∨ ∃ i ∈ insert b S, i ∉ Set.range x
  rw [stdSimplex.mem_face_iff]
  change ((_ ∨ ∃ i ∈ S, i ∉ Set.range x) ∨ _) ↔ _
  simp only [Finset.mem_compl,Finset.mem_singleton,Finset.exists_mem_insert,Set.mem_range,not_exists]
  rw [or_assoc]; exact or_congr Iff.rfl or_comm

def lower (S : Finset (Fin (n+2))) (b : Fin (n+2)) :=
  Finset.univ.filter (fun j => b.succAbove j ∈ S)

@[simp] lemma mem_lower {S : Finset (Fin (n+2))} {b : Fin (n+2)} {j} :
    j ∈ lower S b ↔ b.succAbove j ∈ S := by simp [lower]

lemma ends {m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) (hn : 1 < n)
    (h : ∀ i j, (x i).val ≤ (x j).val + 1) :
    0 ∉ Set.range x ∨ Fin.last n ∉ Set.range x := by
  by_contra! w
  obtain ⟨⟨i,hi⟩,j,hj⟩ := w
  specialize h j i
  rw [hi,hj] at h
  simp at h
  omega

lemma pull (S : Finset (Fin (n+2))) (b : Fin (n+2)) (hb : b ∉ S)
    (ok : b = 0 ∨ b = Fin.last _ ∨ (1 < n ∧ 0 ∈ lower S b ∧ Fin.last n ∈ lower S b)) :
    (region.{u} S).preimage (stdSimplex.δ b) = region (lower S b) := by
  ext ⟨⟨m⟩⟩ x
  change ((∀ i j, (b.succAbove (x i)).val ≤ (b.succAbove (x j)).val + 1) ∨
    ∃ i ∈ S, i ∉ Set.range (fun j => b.succAbove (x j))) ↔
    ((∀ i j, (x i).val ≤ (x j).val + 1) ∨ ∃ i ∈ lower S b, i ∉ Set.range x)
  constructor
  · rintro (h|⟨i,hi,w⟩)
    · left
      intro i j
      specialize h i j
      simp only [Fin.succAbove] at h
      split_ifs at h <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ b by rintro rfl; contradiction)
    exact Or.inr ⟨j,mem_lower.mpr hi,fun ⟨l,hl⟩ => w ⟨l,congrArg b.succAbove hl⟩⟩
  · rintro (h|⟨i,hi,w⟩)
    · rcases ok with rfl|rfl|⟨hn,h₀,h₁⟩
      · left; simpa using h
      · left; simpa using h
      rcases ends x hn h with e|e
      · exact Or.inr ⟨_,mem_lower.mp h₀,fun ⟨j,hj⟩ => e ⟨j,Fin.succAbove_right_injective hj⟩⟩
      · exact Or.inr ⟨_,mem_lower.mp h₁,fun ⟨j,hj⟩ => e ⟨j,Fin.succAbove_right_injective hj⟩⟩
    exact Or.inr ⟨_,mem_lower.mp hi,fun ⟨j,hj⟩ => w ⟨j,Fin.succAbove_right_injective hj⟩⟩

def Matching (Y : Model.{u}) : Prop :=
  ∀ (d : ℕ) (D : (Δ[d] : SSet.{u}).Subcomplex), Fibration ((sections Y).map D.ι.op)

variable (hf : Matching Y) (hs : ∀ d, good Y (Spine.chain d).ι)
include hf

lemma step (S : Finset (Fin (n+2))) (b : Fin (n+2))
    (hS : good Y (region S).ι)
    (h : good Y ((region S).preimage (stdSimplex.δ b)).ι) :
    good Y (region (insert b S)).ι := by
  have w := attach _ _ _ (add S b) h
  exact good_cancel _ _ (hf _ _) w hS

include hs

lemma lastOnly (n : ℕ) : good Y (region {Fin.last n}).ι := by
  cases n with
  | zero =>
    have e : region.{u} {Fin.last 0} = Spine.chain 0 := by
      ext ⟨⟨m⟩⟩ x
      exact ⟨fun _ i j => by simp,Or.inl⟩
    rw [e]; exact hs _
  | succ n =>
    apply step hf ∅ (Fin.last _)
    · rw [empty]; exact hs _
    rw [pull _ _ (by simp) (Or.inr (Or.inl rfl))]
    rw [show lower ∅ (Fin.last (n+1)) = ∅ by ext; simp,empty]; exact hs _

lemma pair (n : ℕ) : good Y (region {0,Fin.last (n+1)}).ι := by
  apply step hf _ _ (lastOnly hf hs _)
  rw [pull _ _ (by simp) (Or.inl rfl)]
  have e : lower {Fin.last (n+1)} 0 = {Fin.last n} := by
    ext i
    simp only [mem_lower,Finset.mem_singleton,Fin.zero_succAbove,Fin.ext_iff,
      Fin.val_succ,Fin.val_last]
    omega
  rw [e]
  exact lastOnly hf hs _

lemma many (n : ℕ) (S : Finset (Fin (n+1))) (a : 0 ∈ S) (z : Fin.last n ∈ S)
    (miss : ∃ k, k ∉ S) : good Y (region S).ι := by
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := miss
    exact (h ((Subsingleton.elim (0 : Fin 1) k) ▸ a)).elim
  | succ n ih =>
    induction S using Finset.strongInductionOn with
    | _ S recS =>
      by_cases e : S = {0, Fin.last (n+1)}
      · rw [e]; exact pair hf hs _
      obtain ⟨b,hb,h₀,h₁⟩ : ∃ b ∈ S, b ≠ 0 ∧ b ≠ Fin.last _ := by
        by_contra! h
        apply e
        ext b
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind
      obtain ⟨k,hk⟩ := miss
      let T := S.erase b
      have t₀ : 0 ∈ T := Finset.mem_erase.mpr ⟨Ne.symm h₀,a⟩
      have t₁ : Fin.last _ ∈ T := Finset.mem_erase.mpr ⟨Ne.symm h₁,z⟩
      have kt : k ∉ T := fun h => hk (Finset.mem_of_mem_erase h)
      have lt₀ : 0 ∈ lower T b := by
        rw [mem_lower,Fin.succAbove_of_castSucc_lt _ _ (by simpa using lt_of_le_of_ne (Fin.zero_le b) (Ne.symm h₀))]
        exact t₀
      have lt₁ : Fin.last _ ∈ lower T b := by
        rw [mem_lower,Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; simp [Fin.ext_iff] at h₁; omega)]
        exact t₁
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show k ≠ b by rintro rfl; contradiction)
      have lj : j ∉ lower T b := by rw [mem_lower,hj]; exact kt
      have hn : 1 < n := by
        have j0 : j ≠ 0 := by rintro rfl; contradiction
        have j1 : j ≠ Fin.last _ := by rintro rfl; contradiction
        simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_last] at j0 j1
        omega
      have ht := recS T (Finset.erase_ssubset hb) t₀ t₁ ⟨_,kt⟩
      rw [← Finset.insert_erase hb]
      apply step hf T b ht
      rw [pull T b (Finset.notMem_erase _ _) (Or.inr (Or.inr ⟨hn,lt₀,lt₁⟩))]
      exact ih _ lt₀ lt₁ ⟨_,lj⟩

theorem hornGood (n : ℕ) (i : Fin (n+3)) (l : 0 < i) (r : i < Fin.last _) :
    good Y Λ[n+2,i].ι := by
  let S := Finset.univ.erase i
  have e : region.{u} S = Λ[n+2,i] := by
    ext ⟨⟨m⟩⟩ x
    rw [mem_horn_iff_notMem_range]
    change (x ∈ (Spine.chain _).obj _ ∨ ∃ j ∈ S, j ∉ Set.range x) ↔ _
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true,exists_prop]
    refine ⟨?_,Or.inr⟩
    rintro (h|h)
    · rcases ends x (by omega) h with k|k
      · exact ⟨_,ne_of_lt l,k⟩
      exact ⟨_,ne_of_gt r,k⟩
    exact h
  rw [← e]
  exact many hf hs _ _ (by simp [S,ne_of_lt l]) (by simp [S,ne_of_gt r]) ⟨i,by simp [S]⟩


end Faces

theorem dualComplete (Y : Model.{u}) (i : A ⟶ B) [Mono i] :
    HasLiftingProperty endpointInclusion (dualMap Y i) :=
  (lifting _ _ _).mp (Y.property.2.2.2.2.1 i
    (MorphismProperty.monomorphisms.infer_property i))

theorem dualTrivial (Y : Model.{u}) (i : A ⟶ B) (hi : anodyneExtensions i) :
    Mot.Kan.Trivial (dualMap Y i) := by
  intro U V j hj
  have : Mono j := hj
  exact (lifting Y j i).mp (hi _ ((HomotopicalAlgebra.fibration_iff _).mp
    (Y.property.2.2.1 j)))

theorem dualInner (M : Model.{u}) (i : A ⟶ B) [Mono i] : InnerFibration (dualMap M i) := by
  constructor
  intro U V j hj
  obtain ⟨k,l,r⟩ := hj
  apply (lifting _ _ _).mp
  exact Faces.hornGood (Y := M) (fun _ D => M.property.2.2.1 D.ι)
    M.property.2.2.2.1 _ _ l r i (MorphismProperty.monomorphisms.infer_property _)

open CategoryTheory.Limits MotCategoriesQuasi MotMappingCore.Pointwise

theorem dualQuasi (Y : Model.{u}) (U : SSet.{u}) : (dual Y U).Quasicategory where
  hornFilling' {n i} f l r := by
    let j := Λ[n+2,i].ι
    let p := Y.val.map j.op
    have hp : Mot.Kan.Trivial p := Faces.hornGood (Y := Y)
      (fun _ D => Y.property.2.2.1 D.ι) Y.property.2.2.2.1 _ _ l r
    have : HasLiftingProperty (initial.to U) p :=
      hp _ (MorphismProperty.monomorphisms.infer_property _)
    let q : CommSq (initial.to _) (initial.to U) p ((transposition Y _ _).symm f) :=
      ⟨by simp⟩
    exact ⟨transposition Y _ _ q.lift,by
      rw [← trans_post,show q.lift ≫ (sections Y).map j.op = _ from q.fac_right,
        Equiv.apply_symm_apply]⟩

def walkEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso where
  app n := ↾fun x => Codiscrete.equivFun.symm fun k =>
    ULift.up (decide ((stdSimplex.objEquiv x).toOrderHom k = 1))
  naturality := by intro n m f; ext x; rfl

instance : Mono walkEdge.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y e
  apply stdSimplex.ext
  intro k
  have h := congrArg (fun t => (Codiscrete.equivFun t k).down) e
  change decide ((stdSimplex.objEquiv x).toOrderHom k = 1) =
    decide ((stdSimplex.objEquiv y).toOrderHom k = 1) at h
  simp only [decide_eq_decide] at h
  change (stdSimplex.objEquiv x).toOrderHom k = (stdSimplex.objEquiv y).toOrderHom k
  exact (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ h

lemma extendEdge [C.KanComplex] (f : Δ[1] ⟶ C) :
    ∃ b : coherentIso ⟶ C, walkEdge ≫ b = f := by
  let j := walkEdge.{u}
  let e := asIso (Subcomplex.toRange j)
  let a := SSet.const (X := coherentIso) (f.app _ (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨K,_,k,_⟩ := prism (Subcomplex.range j) (terminal.from C) 0 a
    ((e.inv ▷ _) ≫ shrink 1 ≫ f) (terminal.from _) (by simp) (by simp) (by
      change ι₀ ≫ _ = _
      rw [ι₀_comp_assoc,← Category.assoc ι₀,shrink_zero,const_comp,comp_const]
      simp [a])
  refine ⟨ι₁ ≫ K,?_⟩
  change (e.hom ≫ (Subcomplex.range j).ι) ≫ _ = _
  rw [Category.assoc,← ι₁_comp_assoc,k,← ι₁_comp_assoc,← Category.assoc (e.hom ▷ _),
    ← comp_whiskerRight,e.hom_inv_id,id_whiskerRight,Category.id_comp,
    ← Category.assoc,shrink_one,Category.id_comp]

lemma walkSource : coherentIso.δ 1 (SSet.yonedaEquiv walkEdge.{u}) = coherentIso.x₀ :=
  ComposableArrows.ext₀ rfl

lemma coreForward (p : A ⟶ B) [B.Quasicategory]
    [HasLiftingProperty endpointInclusion p] : Reedy.Forward (mapCore p) := by
  intro e x h
  have := coreKan (C := B)
  obtain ⟨b,hb⟩ := extendEdge (SSet.yonedaEquiv.symm e)
  let t := SSet.yonedaEquiv walkEdge.{u}
  have te : b.app _ t = e := by
    unfold t
    rw [← SSet.yonedaEquiv_comp,hb,Equiv.apply_symm_apply]
  have q : CommSq (SSet.const x.val) endpointInclusion p (b ≫ (core B).ι) := by
    constructor
    unfold endpointInclusion
    rw [const_comp,const_comp]
    congr 1
    change p.app _ x.val = (b.app _ coherentIso.x₀).val
    rw [← walkSource,δ_naturality_apply,te]
    exact congrArg Subtype.val h
  let d := toCore q.lift (fun a => good_map _ (walkGood a))
  refine ⟨d.app _ t,?_,?_⟩
  · rw [← δ_naturality_apply,show coherentIso.δ 1 t = _ from walkSource]
    apply Subtype.ext
    have l := q.fac_left
    unfold endpointInclusion at l
    rw [const_comp] at l
    have l₀ := congrArg (fun f : 𝟙_ SSet ⟶ A => SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit Δ[0] ≫ f)) l
    simp only [comp_const,yonedaEquiv_const] at l₀
    exact l₀
  · apply Subtype.ext
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right _) t).trans
      (congrArg Subtype.val te)

theorem dualCoreFibration (M : Model.{u}) (i : A ⟶ B) [Mono i] :
    Fibration (mapCore (dualMap M i)) := by
  have := dualQuasi M A
  have := dualQuasi M B
  have := coreQuasi (C := dual M A)
  have := coreQuasi (C := dual M B)
  have := dualInner M i
  have := dualComplete M i
  have := Reedy.coreInner (dualMap M i)
  exact Reedy.kanOfForward _ coreAllGood coreAllGood (coreForward _)

open SSet.HomotopyCategory

def linked (X Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∃ (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (p : X ⟶ W) (q : Z ⟶ W),
    (∀ d, (W.obj d).KanComplex) ∧
    (∀ d, Mot.WeakEquivalence (p.app d)) ∧ (∀ d, Mot.WeakEquivalence (q.app d))

theorem ofLinked (M : Model.{u})
    (h : linked (diagram M) (gamma.obj (zeroRow.obj (diagram M))))
    (w : Vertex simplicialSpaces.{u}) (hw : Realizes M.val w) :
    ∃ z : Vertex simplicialSpaces.{u}, IsGamma (zeroRow.obj (diagram M)) z ∧
      Nonempty (mk w ≅ mk z) := by
  obtain ⟨hX,rfl⟩ := hw
  let Q := zeroRow.obj (diagram M)
  have : Q.Quasicategory := (M.property.2.2.2.2.2 (op ⦋0⦌)).1
  obtain ⟨W,p,q,hW,hp,hq⟩ := h
  refine ⟨gammaPoint Q,gammaPoint_spec Q,?_⟩
  obtain ⟨i⟩ := MotSegalStrictEquivalence.realizeIso (diagram M) W hX hW p hp
  obtain ⟨j⟩ := MotSegalStrictEquivalence.realizeIso (gamma.obj Q) W
    (fun d => coreKan (C := Mapping (stdSimplex.obj d.unop) Q)) hW q hq
  exact ⟨i ≪≫ j.symm⟩

/-- The rows of a complete model, acted on by changes of vertical degree. -/
def rows (M : Model.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} := (diagram M).flip

def matrix (M : Model.{u}) : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (rows M ⋙ gamma).flip

lemma rowQuasi (M : Model.{u}) (n : SimplexCategoryᵒᵖ) :
    ((rows M).obj n).Quasicategory := (M.property.2.2.2.2.2 n).1

theorem matrixKan (M : Model.{u}) (d n : SimplexCategoryᵒᵖ) :
    (((matrix M).obj d).obj n).KanComplex := by
  have := rowQuasi M n
  exact coreKan (C := Mapping (stdSimplex.obj d.unop) ((rows M).obj n))

def rowIso (M : Model.{u}) (n : SimplexCategory) :
    dual M (stdSimplex.obj n) ≅ (rows M).obj (op n) :=
  NatIso.ofComponents (fun d => (SSet.yonedaEquiv (n := n) (X := (diagram M).obj d)).toIso)
    (by intro d e f; ext x : 3; exact SSet.yonedaEquiv_comp x ((diagram M).map f))

lemma rowTrivial (M : Model.{u}) {m n : SimplexCategory} (a : m ⟶ n)
    (h : anodyneExtensions (stdSimplex.{u}.map a)) :
    Mot.Kan.Trivial ((rows M).map a.op) := by
  let e : Arrow.mk (dualMap M (stdSimplex.map a)) ≅ Arrow.mk ((rows M).map a.op) :=
    Arrow.isoMk (rowIso M n) (rowIso M m) (by
      ext d x : 4
      exact (SSet.yonedaEquiv_naturality a x))
  intro U V j hj
  rw [← HasLiftingProperty.iff_of_arrow_iso_right _ e]
  exact dualTrivial M _ h j hj

lemma mappingTrivial (J : SSet.{u}) (p : A ⟶ B) (h : Mot.Kan.Trivial p) :
    Mot.Kan.Trivial ((ihom J).map p) := by
  intro U V i hi
  have : Mono i := hi
  have : Mono (J ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    exact Function.Injective.prodMap Function.injective_id
      ((mono_iff_injective (i.app n)).mp inferInstance)
  have : HasLiftingProperty (J ◁ i) p := h _ (show Mono _ from inferInstance)
  refine ⟨fun {a b} w => ?_⟩
  have sq : CommSq (uncurry a) (J ◁ i) p (uncurry b) :=
    ⟨by rw [← uncurry_natural_right,← uncurry_natural_left,w.w]⟩
  exact ⟨⟨curry sq.lift,by rw [← curry_natural_left,sq.fac_left,curry_uncurry],
    by rw [← curry_natural_right,sq.fac_right,curry_uncurry]⟩⟩

lemma matrixTrivial (M : Model.{u}) (d : SimplexCategoryᵒᵖ) {m n : SimplexCategory}
    (a : m ⟶ n) (h : anodyneExtensions (stdSimplex.{u}.map a)) :
    Mot.Kan.Trivial (((matrix M).obj d).map a.op) := by
  have := rowQuasi M (op m)
  exact coreTrivial _ (mappingTrivial (stdSimplex.obj d.unop) _ (rowTrivial M a h))

namespace PrismLift
open MotMappingCore Mot.MappingCore MotMappingLimits.Interval Pointwise.Prism
open CartesianMonoidalCategory
variable {D : SSet.{u}}

/-- Transport an arrow across chosen lifts of its two endpoint equivalences. -/
lemma square [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (a : I ⟶ C) (g : I ⊗ I ⟶ D) (v : Fin 2 → (I ⟶ C))
    (h : a ≫ p = atEnd 0 I ≫ g)
    (hv : ∀ j, v j ≫ p = endpoint I j ≫ g)
    (s : ∀ j, C.δ 1 (SSet.yonedaEquiv (v j)) = C.δ j.rev (SSet.yonedaEquiv a))
    (u : Good (SSet.yonedaEquiv (v 0))) :
    ∃ q : I ⊗ I ⟶ C, atEnd 0 I ≫ q = a ∧ q ≫ p = g ∧
      ∀ j, endpoint I j ≫ q = v j := by
  have l := left g
  have r := top g
  have b := bottom g
  rw [← h,SSet.yonedaEquiv_comp] at l
  rw [← hv,SSet.yonedaEquiv_comp] at r b
  obtain ⟨y,yr,yl,yp⟩ := lift21 p (tri g 1) _ _ (s 1) r.symm l.symm
  obtain ⟨x,xb,xd,xp⟩ := relativeTwo p _ (C.δ 1 y) u
    (by rw [← show C.δ 1 (C.δ 2 y) = C.δ 1 (C.δ 1 y) from
          δ_comp_δ_apply (i := 1) (j := 1) (by decide) y,yl]; exact (s 0).symm)
    (tri g 0) b (by rw [δ_naturality_apply,yp,MotMappingLimits.Interval.diag])
  obtain ⟨q,qx,qy⟩ := MotMappingLimits.Interval.join x y xd
  have e : tri q 0 = x := by rw [tri,qx,Equiv.apply_symm_apply]
  have f : tri q 1 = y := by rw [tri,qy,Equiv.apply_symm_apply]
  refine ⟨q,SSet.yonedaEquiv.injective ?_,?_,?_⟩
  · rw [← left,f,yl]
  · apply square_ext <;> apply SSet.yonedaEquiv.injective <;>
      rw [← Category.assoc,SSet.yonedaEquiv_comp]
    · exact (congrArg (p.app _) e).trans xp
    · exact (congrArg (p.app _) f).trans yp
  · intro j
    apply SSet.yonedaEquiv.injective
    fin_cases j
    · erw [← bottom,e,xb]; rfl
    · erw [← top,f,yr]; rfl

open SimplexCategory
variable {n : ℕ}

lemma coverChain {m : SimplexCategory} (x : m ⟶ ⦋n+1⦌)
    (hx : ∀ i j, (x.toOrderHom i).val ≤ (x.toOrderHom j).val + 1) :
    ∃ (i : Fin (n+1)) (a : m ⟶ ⦋1⦌), a ≫ mkOfSucc i = x := by
  let i : Fin (n+1) := ⟨min (x.toOrderHom 0).val n, by omega⟩
  have h (k : Fin (m.len+1)) : i.val ≤ (x.toOrderHom k).val ∧
      (x.toOrderHom k).val ≤ i.val + 1 := by
    have f : (x.toOrderHom k).val < n+2 := (x.toOrderHom k).isLt
    have g := x.toOrderHom.monotone (Fin.zero_le k)
    have := hx k 0
    simp only [i,Fin.le_def] at *
    omega
  let a : m ⟶ ⦋1⦌ := Hom.mk ⟨fun j => ⟨(x.toOrderHom j).val - i.val,by
    change _ < 2; have := h j; omega⟩, fun j k l =>
      Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (x.toOrderHom.monotone l) _)⟩
  refine ⟨i,a,?_⟩
  ext k
  change ((mkOfSucc i).toOrderHom (a.toOrderHom k)).val = _
  have w : (a.toOrderHom k).val = (x.toOrderHom k).val - i.val := rfl
  have := h k
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (a.toOrderHom k) with r|r
  · rw [r,mkOfSucc_homToOrderHom_zero]; rw [r] at w; simp at w; simp; omega
  · rw [r,mkOfSucc_homToOrderHom_one]; rw [r] at w; simp at w; simp; omega

def vertexAt (i : Fin (n+1)) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i

lemma chartValue (v : Fin (n+2) → Vertex C) (e : Fin (n+1) → C _⦋1⦌)
    (h : ∀ i (k : Fin 2), C.map (vertexAt k).op (e i) = v ((mkOfSucc i).toOrderHom k))
    {m : SimplexCategory} (i j : Fin (n+1)) (a b : m ⟶ ⦋1⦌)
    (eq : a ≫ mkOfSucc i = b ≫ mkOfSucc j) :
    C.map a.op (e i) = C.map b.op (e j) := by
  have f (t : Fin (n+1)) (r : Fin 2) :
      ((mkOfSucc t).toOrderHom r).val = t.val + r.val := by fin_cases r <;> rfl
  have w (k : Fin (m.len+1)) : i.val + (a.toOrderHom k).val = j.val + (b.toOrderHom k).val := by
    rw [← f,← f]
    exact congrArg Fin.val (congr_toOrderHom_apply eq k)
  by_cases t : i = j
  · subst j
    have : a = b := by ext k; have := w k; omega
    rw [this]
  let z := SimplexCategory.const m ⦋0⦌ 0
  have u (k : Fin (m.len+1)) :
      a.toOrderHom k = a.toOrderHom 0 ∧ b.toOrderHom k = b.toOrderHom 0 := by
    have w₁ := w k
    have w₂ := w 0
    have bnd (r : Fin 2) : r.val ≤ 1 := by omega
    have := bnd (a.toOrderHom k)
    have := bnd (a.toOrderHom 0)
    have := bnd (b.toOrderHom k)
    have := bnd (b.toOrderHom 0)
    omega
  have ha : a = z ≫ vertexAt (a.toOrderHom 0) := by ext k : 3; exact (u k).1
  have hb : b = z ≫ vertexAt (b.toOrderHom 0) := by ext k : 3; exact (u k).2
  rw [ha,hb,op_comp,op_comp,C.map_comp,C.map_comp,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply,h,h]
  exact congrArg (fun k => C.map z.op (v k)) (congr_toOrderHom_apply eq 0)

lemma liftSimplex (p : C ⟶ D) [InnerFibration p] (b : Δ[n+1] ⟶ D)
    (v : Fin (n+2) → Vertex C)
    (e : Fin (n+1) → C _⦋1⦌)
    (h : ∀ i (k : Fin 2), C.map (vertexAt k).op (e i) = v ((mkOfSucc i).toOrderHom k))
    (he : ∀ i, p.app _ (e i) = b.app _ (stdSimplex.objEquiv.symm (mkOfSucc i))) :
    ∃ t : Δ[n+1] ⟶ C, t ≫ p = b ∧
      ∀ k, t.app _ (stdSimplex.objEquiv.symm (vertexAt k)) = v k := by
  let S := Spine.chain.{u} (n+1)
  have rep (m : SimplexCategoryᵒᵖ) (x : S.toSSet.obj m) :=
    coverChain (n := n) (stdSimplex.objEquiv x.val) x.property
  choose i a ha using rep
  let z : S.toSSet ⟶ C :=
    { app m := ↾fun x => C.map (a m x).op (e (i m x))
      naturality := by
        intro m l f
        ext x : 3
        change C.map _ _ = C.map f (C.map (a m x).op (e (i m x)))
        rw [← ConcreteCategory.comp_apply,← C.map_comp]
        exact chartValue v e h _ _ _ (f.unop ≫ a m x) (by rw [ha,Category.assoc,ha]; rfl) }
  have sq : CommSq z S.ι p b := by
    constructor
    ext m x : 4
    change p.app _ (C.map (a m x).op (e (i m x))) = b.app _ x.val
    rw [NatTrans.naturality_apply,he,← NatTrans.naturality_apply]
    exact congrArg (b.app m) (stdSimplex.objEquiv.injective (ha m x))
  have : HasLiftingProperty S.ι p := Spine.inclusion _ _ (mem_innerFibrations _)
  refine ⟨sq.lift,sq.fac_right,fun k => ?_⟩
  let x : Vertex S.toSSet := ⟨stdSimplex.objEquiv.symm (vertexAt k),fun _ _ => Nat.le_succ _⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) x).trans ?_
  change C.map (a _ x).op (e (i _ x)) = _
  have w : a _ x = vertexAt ((a _ x).toOrderHom 0) := by
    ext t : 3
    rw [show t = 0 from Subsingleton.elim (α := Fin 1) t 0]; rfl
  rw [w,h]
  exact congrArg v (congr_toOrderHom_apply (ha _ x) 0)

open MotMappingPointwise.Border Pointwise.Comparison

def pos (k : Fin (n+1)) : Vertex (Δ[n] : SSet.{u}) :=
  stdSimplex.objEquiv.symm (vertexAt k)

def slice (X : SSet.{u}) (x : Vertex X) : I ⟶ I ⊗ X :=
  CartesianMonoidalCategory.lift (𝟙 I) (SSet.const x)

lemma slice_curry {X : SSet.{u}} (q : I ⊗ X ⟶ C) (x : Vertex X) :
    (curry q).app _ x = Named (slice X x ≫ q) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse Named
    (Reedy.unname (A := I) (C := C)) from Reedy.named_unname)
  rw [Reedy.unname_named,Reedy.unname,← SSet.const_comp,uncurry_natural_left,
    uncurry_curry,← Category.assoc]
  rfl

lemma eval_pre_zero {X : SSet.{u}} (q : X ⟶ Arr C) :
    q ≫ (pre (atVertex 1 0)).app C =
      (q ≫ src C) ≫ diagonal (𝟙_ SSet) C := by
  apply uncurry_injective
  rw [uncurry_pre_app,diagonal,uncurry_natural_left,uncurry_curry,← end_uncurry]
  rfl

lemma liftPrism [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (a : Δ[n+1] ⟶ C) (g : I ⊗ Δ[n+1] ⟶ D) (v : Fin (n+2) → (I ⟶ C))
    (h : a ≫ p = atEnd 0 _ ≫ g)
    (hv : ∀ j, v j ≫ p = slice _ (pos j) ≫ g)
    (s : ∀ j, C.δ 1 (SSet.yonedaEquiv (v j)) = a.app _ (pos j))
    (u : ∀ j, Pointwise.Good (SSet.yonedaEquiv (v j))) :
    ∃ t : Δ[n+1] ⟶ Arr C, t ≫ src C = a ∧ t ≫ (ihom I).map p = curry g ∧
      ∀ j, t.app _ (pos j) = Named (v j) := by
  let j := atVertex.{u} 1 0
  have : Mono j := ⟨fun _ _ _ => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Arr C ⟶ q.pt := q.π
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have pf : π ≫ q.fst = (pre j).app C := q.π_fst
  have ps : π ≫ q.snd = (ihom I).map p := q.π_snd
  let L := a ≫ diagonal (𝟙_ SSet) C
  have w : L ≫ (ihom (𝟙_ SSet)).map p = curry g ≫ (pre j).app D := by
    rw [eval_pre_zero,← end_uncurry,uncurry_curry,← h]
    unfold L diagonal
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    rfl
  let b := q.isPullback.lift L (curry g) w
  have bf : b ≫ q.fst = L := q.isPullback.lift_fst _ _ _
  have bs : b ≫ q.snd = curry g := q.isPullback.lift_snd _ _ _
  have edges (i : Fin (n+1)) :
      ∃ e : Arr C _⦋1⦌, (∀ k : Fin 2, (Arr C).map (vertexAt k).op e =
        Named (v ((mkOfSucc i).toOrderHom k))) ∧
        π.app _ e = b.app _ (stdSimplex.objEquiv.symm (mkOfSucc i)) := by
    let r := stdSimplex.{u}.map (mkOfSucc i)
    obtain ⟨z,l,m,t⟩ := square p (r ≫ a) ((I ◁ r) ≫ g)
      (fun k => v ((mkOfSucc i).toOrderHom k))
      (by rw [Category.assoc,h,← Category.assoc,← Category.assoc]; rfl)
      (by intro k; rw [hv,← Category.assoc]; rfl)
      (by
        intro k
        rw [s,SSet.yonedaEquiv_comp,← δ_naturality_apply]
        apply congrArg (a.app _)
        apply stdSimplex.ext
        intro t
        rw [show t = 0 from Subsingleton.elim (α := Fin 1) t 0]
        fin_cases k <;> rfl)
      (u _)
    refine ⟨SSet.yonedaEquiv (curry z),?_,?_⟩
    · intro k
      rw [SSet.yonedaEquiv_naturality,SSet.yonedaEquiv_comp,slice_curry]
      exact congrArg Named (t k)
    · have eq : curry z ≫ π = r ≫ b := by
        apply q.hom_ext
        · rw [Category.assoc,pf,Category.assoc,bf]
          change curry z ≫ (pre j).app C = r ≫ L
          rw [eval_pre_zero,← end_uncurry,uncurry_curry,l,Category.assoc]
        · rw [Category.assoc,ps,Category.assoc,bs]
          change curry z ≫ (ihom I).map p = r ≫ curry g
          rw [← curry_natural_right,m,curry_natural_left]
      rw [← SSet.yonedaEquiv_comp,eq,SSet.yonedaEquiv_comp]
      rfl
  choose e h₁ h₂ using edges
  obtain ⟨t,ht,hv'⟩ := liftSimplex π b (fun i => Named (v i)) e h₁ h₂
  refine ⟨t,?_,by erw [← ps,← Category.assoc,ht,bs],hv'⟩
  have k := congrArg (· ≫ q.fst) ht
  erw [Category.assoc,pf,bf,eval_pre_zero] at k
  have z := congrArg uncurry k
  unfold L diagonal at z
  rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry] at z
  have e := congrArg ((λ_ (Δ[n+1] : SSet.{u})).inv ≫ ·) z
  exact e

lemma slice_read {X : SSet.{u}} (t : X ⟶ Arr C) (x : Vertex X) :
    slice X x ≫ uncurry t = Reedy.unname (t.app _ x) := by
  rw [Reedy.unname,← SSet.const_comp,uncurry_natural_left,← Category.assoc]
  rfl

lemma read_source {X : SSet.{u}} (t : X ⟶ Arr C) (x : Vertex X) :
    C.δ 1 (SSet.yonedaEquiv (Reedy.unname (t.app _ x))) = (t ≫ src C).app _ x := by
  exact MotMappingPointwise.readEnd (SSet.const (t.app _ x)) _ 0
    (SSet.const_comp _ _)

lemma edgeCore (e : D _⦋1⦌) (he : Pointwise.Good e) :
    e ∈ (core D).obj (op ⦋1⦌) := by
    intro a
    by_cases r : a.toOrderHom 0 = a.toOrderHom 1
    · have k : a = SimplexCategory.σ 0 ≫ ⦋0⦌.const ⦋1⦌ (a.toOrderHom 0) := by
        ext i : 3; fin_cases i; rfl; exact r.symm
      rw [k,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
      exact goodConstant _ _
    · have k : a = 𝟙 _ := by
        have aux : ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0 ∧ j = 1 := by decide
        have H := aux _ _ (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) r
        ext i : 3; fin_cases i
        · exact H.1
        · exact H.2
      rw [k,op_id,CategoryTheory.Functor.map_id]
      exact he

lemma extendOne [D.Quasicategory] (p : C ⟶ D)
    [HasLiftingProperty endpointInclusion p] (x : Vertex C) (e : D _⦋1⦌)
    (s : p.app _ x = D.δ 1 e) (he : Pointwise.Good e) :
    ∃ v : I ⟶ C, v ≫ p = SSet.yonedaEquiv.symm e ∧
      C.δ 1 (SSet.yonedaEquiv v) = x ∧ Pointwise.Good (SSet.yonedaEquiv v) := by
  have h := edgeCore e he
  obtain ⟨z,hz,w⟩ := coreForward p ⟨e,h⟩ ((vertexCore C).symm x) (Subtype.ext s)
  refine ⟨SSet.yonedaEquiv.symm z.val,?_,?_,?_⟩
  · rw [SSet.yonedaEquiv_symm_comp,show p.app _ z.val = e from congrArg Subtype.val w]
  · rw [Equiv.apply_symm_apply]; exact congrArg Subtype.val hz
  · rw [Equiv.apply_symm_apply]; exact coreEdge z

set_option maxHeartbeats 350000 in
lemma liftGood [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    [HasLiftingProperty endpointInclusion p] (a : Δ[n+1] ⟶ C)
    (b : Δ[n+1] ⟶ Arr D) (h : a ≫ p = b ≫ src D) (hb : Reedy.ArrowGood b) :
    ∃ t : Δ[n+1] ⟶ Arr C, t ≫ src C = a ∧ t ≫ (ihom I).map p = b ∧ Reedy.ArrowGood t := by
  have aux (j : Fin (n+2)) := extendOne p (a.app _ (pos j))
    (SSet.yonedaEquiv (Reedy.unname (b.app _ (pos j))))
    (by rw [read_source,← h]; rfl) (hb (pos j))
  choose v hv hs hu using aux
  obtain ⟨t,l,r,w⟩ := liftPrism p a (uncurry b) v (by rw [end_uncurry]; exact h)
    (by intro j; rw [hv,Equiv.symm_apply_apply,slice_read]) hs hu
  rw [curry_uncurry] at r
  refine ⟨t,l,r,?_⟩
  intro x
  obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change Pointwise.Good (SSet.yonedaEquiv (Reedy.unname (t.app _ (pos j))))
  rw [w,Reedy.unname_named]
  exact hu _

lemma forwardSucc [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    [HasLiftingProperty endpointInclusion p] (n : ℕ) :
    Reedy.Forward (mapCore ((ihom Δ[n+1]).map p)) := by
  intro e x h
  let b := Pointwise.flip Δ[n+1] D 1 e.val
  have hb : Reedy.ArrowGood b := by
    intro j
    have g := good_map (evaluate D j) (coreEdge e)
    rw [← Equiv.symm_apply_apply (Pointwise.flip _ _ 1) e.val,eval_flip] at g
    exact g
  have k : Reedy.unname x.val ≫ p = b ≫ src D := by
    have a : ((ihom Δ[n+1]).map p).app _ x.val = (Mapping _ D).δ 1 e.val :=
      congrArg Subtype.val h
    have w := Reedy.firstVertex b
    unfold b at w
    rw [Equiv.symm_apply_apply,← a,← Reedy.named_unname x.val,LocalModel.postEq] at w
    exact (Reedy.unname_named _).symm.trans (congrArg Reedy.unname w |>.trans
      (Reedy.unname_named _))
  obtain ⟨t,l,r,w⟩ := liftGood p _ _ k hb
  let y := (Pointwise.flip Δ[n+1] C 1).symm t
  have hy : Pointwise.Good y := by
    apply detect
    intro j
    unfold y
    rw [eval_flip]
    exact w j
  refine ⟨⟨y,edgeCore y hy⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change (Mapping Δ[n+1] C).δ 1 y = x.val
    rw [Reedy.firstVertex,l,Reedy.named_unname]
  · change ((ihom Δ[n+1]).map p).app _ y = e.val
    rw [← flip_map,r,Equiv.symm_apply_apply]

lemma forwardRetract {U V : SSet.{u}} (p : A ⟶ B) (q : U ⟶ V)
    (i : A ⟶ U) (j : B ⟶ V) (r : U ⟶ A) (s : V ⟶ B)
    (h : i ≫ q = p ≫ j) (k : r ≫ p = q ≫ s) (a : i ≫ r = 𝟙 _) (b : j ≫ s = 𝟙 _)
    (w : Reedy.Forward q) : Reedy.Forward p := by
  intro e x he
  obtain ⟨y,t,u⟩ := w (j.app _ e) (i.app _ x) (by
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,h,NatTrans.comp_app,
      ConcreteCategory.comp_apply,he,δ_naturality_apply])
  refine ⟨r.app _ y,?_,?_⟩
  · rw [← δ_naturality_apply,t,← ConcreteCategory.comp_apply,← NatTrans.comp_app,a]; rfl
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,k,NatTrans.comp_app,
      ConcreteCategory.comp_apply,u,← ConcreteCategory.comp_apply,← NatTrans.comp_app,b]; rfl

lemma forward [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    [HasLiftingProperty endpointInclusion p] (n : ℕ) :
    Reedy.Forward (mapCore ((ihom Δ[n]).map p)) := by
  let i := stdSimplex.{u}.δ (0 : Fin (n+2))
  let r := stdSimplex.{u}.σ (0 : Fin (n+1))
  have eq : i ≫ r = 𝟙 _ := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin (n+2))) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin (n+1))) = _
    rw [← Functor.map_comp,δ_comp_σ_self' (by rfl),CategoryTheory.Functor.map_id]
  let R (X : SSet.{u}) := Weighted.restrictAlong X r
  let L (X : SSet.{u}) := Weighted.restrictAlong X i
  have sectionEq (X : SSet.{u}) : R X ≫ L X = 𝟙 _ := by
    unfold R L
    rw [← Weighted.restrict_comp,eq]
    ext k x
    apply Subtype.ext
    change ((pre (𝟙 _)).app X).app _ x.val = x.val
    rw [pre_id]; rfl
  let P (d : ℕ) := mapCore ((ihom Δ[d]).map p)
  have natural (a b : ℕ) (f : (Δ[a] : SSet.{u}) ⟶ Δ[b]) :
      Weighted.restrictAlong C f ≫ P a = P b ≫ Weighted.restrictAlong D f := by
    ext m y
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((pre f).naturality p) _) y.val
  exact forwardRetract (P n) (P (n+1)) (R C) (R D) (L C) (L D)
    (natural _ _ r) (natural _ _ i) (sectionEq C) (sectionEq D) (forwardSucc p n)

theorem coreMappingFibration [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] [HasLiftingProperty endpointInclusion p] (n : ℕ) :
    Fibration (mapCore ((ihom Δ[n]).map p)) := by
  have := coreQuasi (C := Mapping Δ[n] C)
  have := coreQuasi (C := Mapping Δ[n] D)
  have := Reedy.coreInner ((ihom Δ[n]).map p)
  exact Reedy.kanOfForward _ coreAllGood coreAllGood (forward p n)

end PrismLift

theorem dualMappingFibration (M : Model.{u}) (i : A ⟶ B) [Mono i] (n : ℕ) :
    Fibration (mapCore ((ihom Δ[n]).map (dualMap M i))) := by
  have := dualQuasi M A
  have := dualQuasi M B
  have := dualInner M i
  have := dualComplete M i
  exact PrismLift.coreMappingFibration _ n

open MotMappingCore.Pointwise MotMappingEnriched
lemma edgeAnodyne : anodyneExtensions walkEdge.{u} := by
  apply cancel_anodyne _ _ (vertex_anodyne 0)
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
  have w : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ walkEdge =
      e.hom ≫ endpointInclusion := by
    rw [const_comp,show endpointInclusion = SSet.const coherentIso.x₀ from rfl,comp_const]
    congr 1
  rw [w]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) walkAnodyne

lemma dualReflect (M : Model.{u}) (T : SSet.{u}) (e : (dual M T) _⦋1⦌)
    (h : ∀ (n : ℕ) (x : Δ[n] ⟶ T), MotMappingCore.Pointwise.Good
      ((dualMap M x).app _ e)) : MotMappingCore.Pointwise.Good e := by
  let p := M.val.map walkEdge.op
  let a := (transposition M _ _).symm (SSet.yonedaEquiv.symm e)
  have ae : transposition M _ _ a = SSet.yonedaEquiv.symm e := Equiv.apply_symm_apply _ _
  have sol : ∃ z : T ⟶ M.val.obj (op coherentIso), z ≫ p = a := by
    apply skeletalLift
    intro n x l hl
    let i := ∂Δ[n].ι
    let f := SSet.yonedaEquiv.symm x.val
    let r := dualMap M i
    have t : CommSq (SSet.yonedaEquiv.symm ((dualMap M f).app _ e)) walkEdge r
        (transposition M _ _ l) := by
      constructor
      rw [← SSet.yonedaEquiv_symm_comp,← ae,← trans_pre,← trans_pre,← trans_post]
      exact congrArg (transposition M _ _) hl.symm
    have := dualQuasi M Δ[n]
    have := dualQuasi M (∂Δ[n] : SSet)
    let g := toCore (transposition M _ _ l) (fun u => good_map _ (walkGood u))
    let b := SSet.yonedaEquiv.symm
      (show (core (dual M Δ[n])).toSSet _⦋1⦌ from ⟨_,PrismLift.edgeCore _ (h n f)⟩)
    have b' : b ≫ (core (dual M Δ[n])).ι = SSet.yonedaEquiv.symm ((dualMap M f).app _ e) := by
      unfold b; rw [SSet.yonedaEquiv_symm_comp]; rfl
    have s : CommSq b walkEdge (mapCore r) g := by
      constructor
      apply (cancel_mono (core (dual M (∂Δ[n] : SSet))).ι).mp
      rw [Category.assoc,Category.assoc]
      change b ≫ (core (dual M Δ[n])).ι ≫ r = walkEdge ≫ transposition M _ _ l
      rw [← Category.assoc,b',t.w]
    have : HasLiftingProperty walkEdge (mapCore r) := edgeAnodyne _
      ((HomotopicalAlgebra.fibration_iff _).mp (dualCoreFibration M i))
    let z := s.lift ≫ (core (dual M Δ[n])).ι
    refine ⟨(transposition M _ _).symm z,?_,?_⟩
    · apply (transposition M _ _).injective
      rw [trans_pre,Equiv.apply_symm_apply]
      exact congrArg (· ≫ (core (dual M (∂Δ[n] : SSet))).ι) s.fac_right
    · apply (transposition M _ _).injective
      unfold p
      rw [trans_post,Equiv.apply_symm_apply,trans_pre,ae,SSet.yonedaEquiv_symm_comp]
      unfold z
      rw [← Category.assoc,s.fac_left,b']
  obtain ⟨z,hz⟩ := sol
  have w : walkEdge ≫ transposition M _ _ z = SSet.yonedaEquiv.symm e := by
    rw [← trans_post,hz,ae]
  have q := good_map (transposition M _ _ z) (walkGood (SSet.yonedaEquiv walkEdge))
  rw [← SSet.yonedaEquiv_comp,w,Equiv.apply_symm_apply] at q
  exact q

/- Compatibility of the mapping core with a limit of the vertical diagram.
The last step uses detection on all simplices, since core does not preserve
arbitrary strict limits. -/
namespace Matrix
open MotCategoriesComparison.Weighted
variable {T : SSet.{u}} {d : SimplexCategoryᵒᵖ}
def bundle (M : Model.{u}) (d : SimplexCategoryᵒᵖ) : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj U := maps (stdSimplex.obj d.unop) (dual M U.unop)
  map i := mapCore ((ihom (stdSimplex.obj d.unop)).map (dualMap M i.unop))
  map_id := by
    intro U
    have e : dualMap M (𝟙 U.unop) = 𝟙 _ := by
      ext j x : 4
      exact Category.id_comp _
    change mapCore ((ihom _).map (dualMap M (𝟙 U.unop))) = _
    rw [e,CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    intro U V W i j
    have e : dualMap M (j.unop ≫ i.unop) = dualMap M i.unop ≫ dualMap M j.unop := by
      ext k x : 4
      exact Category.assoc _ _ _
    change mapCore ((ihom _).map (dualMap M (j.unop ≫ i.unop))) = _
    rw [e,CategoryTheory.Functor.map_comp]
    rfl

lemma kan (M : Model.{u}) (d : SimplexCategoryᵒᵖ) (T : SSet.{u}) :
    ((bundle M d).obj (op T)).KanComplex := by
  have := dualQuasi M T
  exact coreKan (C := Mapping (stdSimplex.obj d.unop) (dual M T))

lemma fib (M : Model.{u}) (d : SimplexCategoryᵒᵖ) (i : A ⟶ B) [Mono i] :
    Fibration ((bundle M d).map i.op) :=
  dualMappingFibration M i d.unop.len

lemma triv (M : Model.{u}) (d : SimplexCategoryᵒᵖ) (i : A ⟶ B) (hi : anodyneExtensions i) :
    Mot.Kan.Trivial ((bundle M d).map i.op) := by
  have := dualQuasi M A
  exact coreTrivial _ (mappingTrivial (stdSimplex.obj d.unop) _ (dualTrivial M i hi))

def eval (M : Model.{u}) (d : SimplexCategoryᵒᵖ) {n : SimplexCategory} (x : stdSimplex.obj n ⟶ T) :
    (bundle M d).obj (op T) ⟶ ((matrix M).obj d).obj (op n) :=
  mapCore ((ihom (stdSimplex.obj d.unop)).map (dualMap M x ≫ (rowIso M n).hom))

def plain (M : Model.{u}) (d : SimplexCategoryᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (x : ((bundle M d).obj (op T)).obj m) :
    T ⟶ ((matrix M).obj d) ⋙ (CategoryTheory.evaluation _ _).obj m where
  app n := ↾fun y => (eval M d (n := n.unop) (SSet.yonedaEquiv.symm y)).app _ x
  naturality := by
    intro n l a
    ext y : 3
    apply Subtype.ext
    let f := SSet.yonedaEquiv.symm y
    have h : dualMap M (stdSimplex.map a.unop ≫ f) ≫ (rowIso M l.unop).hom =
        (dualMap M f ≫ (rowIso M n.unop).hom) ≫ (rows M).map a := by
      ext k t : 4
      change T ⟶ (diagram M).obj k at t
      change SSet.yonedaEquiv ((stdSimplex.map a.unop ≫ f) ≫ t) =
        ((diagram M).obj k).map a (SSet.yonedaEquiv (f ≫ t))
      erw [Category.assoc,← SSet.yonedaEquiv_naturality]; rfl
    let G := ihom (stdSimplex.obj d.unop)
    change (G.map (dualMap M (SSet.yonedaEquiv.symm (T.map a y)) ≫
        (rowIso M l.unop).hom)).app _ x.val =
      (G.map ((rows M).map a)).app _ ((G.map (dualMap M f ≫
        (rowIso M n.unop).hom)).app _ x.val)
    erw [← SSet.yonedaEquiv_symm_naturality_left,h,G.map_comp]
    rfl

abbrev view (M : Model.{u}) (d m : SimplexCategoryᵒᵖ) :=
  (matrix M).obj d ⋙ (CategoryTheory.evaluation _ _).obj m

variable {M : Model.{u}} {m : SimplexCategoryᵒᵖ}

def readAt (q : T ⟶ view M d m) {l : SimplexCategoryᵒᵖ} (x : T.obj l) :
    stdSimplex.obj d.unop ⊗ stdSimplex.obj m.unop ⟶ line M l :=
  uncurry (SSet.yonedaEquiv.symm (q.app _ x).val)

lemma readAt_nat (q : T ⟶ view M d m) {l r : SimplexCategoryᵒᵖ}
    (x : T.obj l) (f : l ⟶ r) :
    readAt q (T.map f x) = readAt q x ≫ (rows M).map f := by
  unfold readAt
  erw [NatTrans.naturality_apply,← uncurry_natural_right,← SSet.yonedaEquiv_symm_comp]
  rfl

def combine (g : ∀ l, T.obj l → (A ⟶ line M l))
    (ng : ∀ {l r} (x : T.obj l) (f : l ⟶ r), g r (T.map f x) = g l x ≫ (rows M).map f) :
    A ⟶ dual M T where
  app k := ↾fun z =>
    { app l := ↾fun x => (g l x).app k z
      naturality := by
        intro l r f
        ext x : 3
        change (g _ (T.map f x)).app k z = _
        rw [ng]; rfl }
  naturality := by
    intro k r f
    ext z : 3
    apply NatTrans.ext
    funext l
    ext x : 3
    exact NatTrans.naturality_apply (g l x) f z

def paste (q : T ⟶ view M d m) :
    stdSimplex.obj d.unop ⊗ stdSimplex.obj m.unop ⟶ dual M T :=
  combine (fun _ x => readAt q x) (readAt_nat q)

def raw (q : T ⟶ view M d m) :
    (Mapping (stdSimplex.obj d.unop) (dual M T)).obj m :=
  SSet.yonedaEquiv (curry (paste q))

abbrev project (M : Model.{u}) {l : SimplexCategoryᵒᵖ} (x : T.obj l) :
    dual M T ⟶ (rows M).obj l := dualMap M (SSet.yonedaEquiv.symm x) ≫ (rowIso M l.unop).hom

lemma project_app {l : SimplexCategoryᵒᵖ} (x : T.obj l) {k : SimplexCategoryᵒᵖ}
    (y : T ⟶ (diagram M).obj k) :
    (project M x).app k y = y.app _ x := by
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ y) = _
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

lemma project_raw (q : T ⟶ view M d m) {l : SimplexCategoryᵒᵖ} (x : T.obj l) :
    ((ihom (stdSimplex.obj d.unop)).map (project M x)).app _ (raw q) = (q.app _ x).val := by
  have e : paste q ≫ project M x = readAt q x := by
    ext k z : 4
    exact project_app x ((paste q).app _ z)
  erw [raw,← SSet.yonedaEquiv_comp,← curry_natural_right,e,readAt,curry_uncurry,
    Equiv.apply_symm_apply]

lemma paste_plain (z : ((bundle M d).obj (op T)).obj m) :
    paste (plain M d m z) = uncurry (SSet.yonedaEquiv.symm z.val) := by
  ext k y : 4
  apply NatTrans.ext; funext l; ext x : 3
  have e : readAt (plain M d m z) x =
      uncurry (SSet.yonedaEquiv.symm z.val) ≫ project M x := by
    erw [readAt,← uncurry_natural_right,SSet.yonedaEquiv_symm_comp]; rfl
  change (readAt (plain M d m z) x).app _ y = _
  rw [e]
  exact project_app x _

lemma project_good (e : (dual M T) _⦋1⦌)
    (h : ∀ l (x : T.obj l), MotMappingCore.Pointwise.Good ((project M x).app _ e)) :
    MotMappingCore.Pointwise.Good e := by
  apply dualReflect M T
  intro n f
  obtain ⟨x,rfl⟩ := (SSet.yonedaEquiv (X := T) (n := ⦋n⦌)).symm.surjective f
  have w := good_map (rowIso M ⦋n⦌).inv (h _ x)
  unfold project at w
  erw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,Category.assoc,Iso.hom_inv_id,
    Category.comp_id] at w
  exact w

open Mot.MappingCore

lemma eval_post {J : SSet.{u}} (x : Vertex J) (p : A ⟶ B) :
    (ihom J).map p ≫ evaluate B x = evaluate A x ≫ p := by
  rw [← MotMappingPointwise.Family.atK,← Category.id_comp ((ihom J).map p),
    uncurry_natural_right,← Category.assoc,MotMappingPointwise.Family.atK,Category.id_comp]

lemma raw_core (q : T ⟶ view M d m) :
    raw q ∈ (core (Mapping (stdSimplex.obj d.unop) (dual M T))).obj m := by
  have := dualQuasi M T
  intro a
  apply MotMappingCore.Pointwise.detect
  intro j
  apply project_good
  intro l x
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← eval_post,
    NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.naturality_apply,project_raw]
  exact good_map _ ((q.app _ x).property a)

lemma plain_bijective (M : Model.{u}) (T : SSet.{u}) (d m : SimplexCategoryᵒᵖ) :
    Function.Bijective (plain (T := T) M d m) := by
  constructor
  · intro x y h
    have l := congrArg paste h
    rw [paste_plain,paste_plain] at l
    exact Subtype.ext (SSet.yonedaEquiv.symm.injective (uncurry_injective l))
  · intro q
    refine ⟨⟨raw q,raw_core q⟩,?_⟩
    ext l x : 4
    exact Subtype.ext (project_raw q x)

end Matrix

namespace Diag
open CategoryTheory.Limits
open CartesianMonoidalCategory

abbrev Grid := SimplexCategoryᵒᵖ ⥤ SSet.{u}
variable (X : Grid.{u})

def sec (A : SSet.{u}) : SSet.{u} where
  obj k := A ⟶ X.obj k
  map f := ↾fun t => t ≫ X.map f
  map_id k := by ext t : 3; exact (congrArg (t ≫ ·) (X.map_id k)).trans (Category.comp_id _)
  map_comp {k l m} f g := by
    ext t : 3
    exact (congrArg (t ≫ ·) (X.map_comp f g)).trans (Category.assoc _ _ _).symm

def res (i : A ⟶ B) : sec X B ⟶ sec X A where
  app _ := ↾fun t => i ≫ t
  naturality := by intro k l f; ext t : 3; exact (Category.assoc i t (X.map f)).symm

def paired (a : A ⟶ sec X B) : B ⟶ sec X.flip A where
  app l := ↾fun y =>
    { app k := ↾fun x => (a.app k x).app l y
      naturality := by
        intro k m f
        ext x : 3
        change (a.app m (A.map f x)).app _ y = _
        rw [NatTrans.naturality_apply]; rfl }
  naturality := by
    intro l m f
    ext y : 3
    apply NatTrans.ext
    funext k
    ext x : 3
    exact NatTrans.naturality_apply (show B ⟶ X.obj k from a.app k x) f y

def Regular : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B), anodyneExtensions i → Mot.Kan.Trivial (res X i)

def Both : Prop := Regular X ∧ Regular X.flip

lemma regularFlip (h : ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], Fibration (res X i)) :
    Regular X.flip := by
  intro U V i hi A B j hj
  have : Mono j := hj
  have : HasLiftingProperty i (res X j) :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp (h j))
  refine ⟨fun {a b} s => ?_⟩
  have t : CommSq (paired X.flip b) i (res X j) (paired X.flip a) := by
    constructor
    ext k x : 4
    apply NatTrans.ext
    funext l
    ext y : 3
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show (j ≫ b).app l y = (a ≫ res X.flip i).app l y from
        ConcreteCategory.congr_hom (NatTrans.congr_app s.w.symm l) y) k) x
  refine ⟨⟨paired X t.lift,?_,?_⟩⟩
  · exact congrArg (paired X) t.fac_right
  · exact congrArg (paired X) t.fac_left

def diag : SSet.{u} where
  obj m := (X.obj m).obj m
  map {m l} f := (X.map f).app m ≫ (X.obj l).map f
  map_id := by intro m; rw [X.map_id,(X.obj m).map_id]; rfl
  map_comp := by
    intro k l m f g
    rw [X.map_comp,NatTrans.comp_app,(X.obj m).map_comp,Category.assoc,Category.assoc,
      (X.map g).naturality_assoc]

def embed : X.flip.obj (op ⦋0⦌) ⟶ diag X where
  app m := (X.obj m).map (m.unop.const ⦋0⦌ 0).op
  naturality := by
    intro m l f
    ext x : 3
    exact (congrArg (fun a : op ⦋0⦌ ⟶ l => (X.obj l).map a ((X.map f).app _ x))
      (Subsingleton.elim (l.unop.const ⦋0⦌ 0).op ((m.unop.const ⦋0⦌ 0).op ≫ f))).trans (by
        rw [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,← NatTrans.naturality_apply]; rfl)

def trace {T : SSet.{u}} (f : A ⟶ T) (a : A ⟶ sec X T) : A ⟶ diag X where
  app m := ↾fun x => (a.app m x).app m (f.app m x)
  naturality := by
    intro m l g
    ext x : 3
    change (a.app l (A.map g x)).app l (f.app l (A.map g x)) = _
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply]
    exact NatTrans.naturality_apply (show T ⟶ X.obj l from (a.app m x) ≫ X.map g) g _

lemma trace_pre {T : SSet.{u}} (f : A ⟶ T) (a : A ⟶ sec X T) (i : B ⟶ A) :
    i ≫ trace X f a = trace X (i ≫ f) (i ≫ a) := rfl

def constant (T : SSet.{u}) : X.flip.obj (op ⦋0⦌) ⟶ sec X T where
  app m := ↾fun x => SSet.const x
  naturality := by
    intro m l f
    ext x : 3
    exact (SSet.const_comp x (X.map f)).symm

lemma trace_const {T : SSet.{u}} (f : A ⟶ T) (a : A ⟶ X.flip.obj (op ⦋0⦌)) :
    trace X f (a ≫ constant X T) = a ≫ embed X := rfl

def atPoint {T : SSet.{u}} (v : Vertex T) : sec X T ⟶ X.flip.obj (op ⦋0⦌) where
  app _ := ↾fun a => a.app _ v
  naturality := by intros; rfl

lemma split {T : SSet.{u}} (v : Vertex T) : constant X T ≫ atPoint X v = 𝟙 _ := by
  ext m x : 4
  change (SSet.const (X := T) (show Vertex (X.obj m) from x)).app _ v = _
  rw [Mot.MappingUniversal.constVertex]; rfl

variable {n : ℕ} {k l m : SimplexCategoryᵒᵖ}

abbrev dx (n : ℕ) := (Δ[n] : SSet.{u})
abbrev vals (x : (dx.{u} n).obj k) := Set.range (stdSimplex.asOrderHom x)

/-- The simplices y for which x and y lie in a common face of K.
Repetition of vertices lets us represent that face by an n-simplex. -/
def star (K : (dx.{u} n).Subcomplex) (x : (dx.{u} n).obj k) : (dx.{u} n).Subcomplex where
  obj m := {y | ∃ z : (dx.{u} n) _⦋n⦌, z ∈ K.obj _ ∧ vals x ⊆ vals z ∧ vals y ⊆ vals z}
  map f y := by
    rintro ⟨z,hz,u,v⟩
    exact ⟨z,hz,u,fun _ ⟨t,h⟩ => v ⟨f.unop.toOrderHom t,h⟩⟩

open SimplexCategory

lemma projectSet (S : Set (Fin (n+1))) (h : S.Nonempty) :
    ∃ a : ⦋n⦌ ⟶ ⦋n⦌, (∀ i, a.toOrderHom i ∈ S) ∧ ∀ i ∈ S, a.toOrderHom i = i := by
  classical
  let s := S.toFinset
  have hs : s.Nonempty := by simpa [s] using h
  let t (i : Fin (n+1)) := insert (s.min' hs) (s.filter (· ≤ i))
  have ht (i) : (t i).Nonempty := Finset.insert_nonempty _ _
  have sub (i) : t i ⊆ s := Finset.insert_subset (s.min'_mem hs) (Finset.filter_subset _ _)
  let a := fun i => (t i).max' (ht i)
  have am : Monotone a := by
    intro i j e
    apply Finset.le_max'
    have w := (t i).max'_mem (ht i)
    simp only [t,Finset.mem_insert,Finset.mem_filter] at w ⊢
    exact w.imp_right (fun u => ⟨u.1,u.2.trans e⟩)
  refine ⟨mkHom ⟨a,am⟩,fun i => ?_,fun i hi => ?_⟩
  · exact Set.mem_toFinset.mp (sub _ ((t i).max'_mem (ht i)))
  · change a i = i
    have hh : i ∈ s := Set.mem_toFinset.mpr hi
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|w
      · exact Finset.min'_le _ _ hh
      exact (Finset.mem_filter.mp w).2
    · apply Finset.le_max'; simp [t,hh]

lemma retractRange (x : (dx.{u} n).obj k) :
    ∃ r : ⦋n⦌ ⟶ k.unop, ∀ i ∈ vals x, (r ≫ stdSimplex.objEquiv x).toOrderHom i = i := by
  let f := (stdSimplex.objEquiv x).toOrderHom
  let t (i : Fin (n+1)) := insert (0 : Fin (k.unop.len+1)) (Finset.univ.filter (fun j => f j ≤ i))
  have ht (i) : (t i).Nonempty := Finset.insert_nonempty _ _
  let a := fun i => (t i).max' (ht i)
  have am : Monotone a := by
    intro i j e
    apply Finset.le_max'
    have w := (t i).max'_mem (ht i)
    simp only [t,Finset.mem_insert,Finset.mem_filter] at w ⊢
    exact w.imp_right (fun u => ⟨u.1,u.2.trans e⟩)
  let g : ⦋n⦌ ⟶ k.unop := Hom.mk ⟨a,am⟩
  refine ⟨g,?_⟩
  rintro _ ⟨i,rfl⟩
  change f (a (f i)) = f i
  have v := (t (f i)).max'_mem (ht (f i))
  apply le_antisymm
  · rcases Finset.mem_insert.mp v with e|w
    · change a (f i) = 0 at e
      rw [e]; exact f.monotone (Fin.zero_le _)
    exact (Finset.mem_filter.mp w).2
  · apply f.monotone; apply Finset.le_max'; simp [t]

lemma contains (K : (dx.{u} n).Subcomplex) (x : (dx.{u} n).obj k) (hx : x ∈ K.obj k) :
    ∃ z : (dx.{u} n) _⦋n⦌, z ∈ K.obj _ ∧ vals x ⊆ vals z := by
  obtain ⟨r,h⟩ := retractRange x
  exact ⟨_,K.map r.op hx,fun i hi => ⟨i,h i hi⟩⟩

lemma fixBoth (K : (dx.{u} n).Subcomplex) (x : (dx.{u} n).obj k) (y : (dx.{u} n).obj l)
    (h : y ∈ (star K x).obj l) :
    ∃ z : (dx.{u} n) _⦋n⦌, z ∈ K.obj _ ∧ ∀ i ∈ vals x ∪ vals y, stdSimplex.asOrderHom z i = i := by
  obtain ⟨z,hz,u,v⟩ := h
  obtain ⟨r,hr⟩ := retractRange z
  exact ⟨_,K.map r.op hz,fun i hi => hr _ (Set.union_subset u v hi)⟩

def cut (v : Fin (n+1)) (b : Bool) : dx.{u} n ⊗ Δ[1] ⟶ dx.{u} n where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun j => let x := stdSimplex.asOrderHom z.1 j
              if stdSimplex.asOrderHom z.2 j = 0 then min v x else if b then x else v, by
      intro j k h
      have hx := (stdSimplex.asOrderHom z.1).monotone h
      have ht := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      simp only [min_def]; split_ifs <;> simp only [Fin.le_def,Fin.ext_iff,Fin.val_zero] at * <;> omega⟩
  naturality := by intros; rfl

lemma based (K : (dx.{u} n).Subcomplex) (v : Fin (n+1))
    (h : ∀ {m} (y : (dx.{u} n).obj m), y ∈ K.obj _ →
      ∀ {l} (z : (dx.{u} n).obj l), vals z ⊆ insert v (vals y) → z ∈ K.obj _)
    (hv : stdSimplex.obj₀Equiv.symm v ∈ K.obj _) :
    anodyneExtensions (SSet.const (X := Δ[0]) (show Vertex K.toSSet from ⟨_,hv⟩)) := by
  let w : Δ[0] ⟶ K.toSSet := SSet.const ⟨_,hv⟩
  let H (b : Bool) := Subcomplex.lift ((K.ι ▷ Δ[1]) ≫ cut v b)
    (show Subcomplex.range _ ≤ K from by
      rintro m _ ⟨⟨y,t⟩,rfl⟩
      apply h y.val y.property
      rintro _ ⟨i,rfl⟩
      change (if stdSimplex.asOrderHom t i = 0 then min v (stdSimplex.asOrderHom y.val i)
        else if b then stdSimplex.asOrderHom y.val i else v) ∈ insert v (vals y.val)
      rw [min_def]
      split_ifs <;> first | exact Set.mem_insert _ _ | exact Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have f (b : Bool) : (w ▷ _) ≫ H b = fst _ _ ≫ w := by
    ext m z
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom z.2 i = 0 then min v v else if b then v else v) = v
    simp
  apply Contraction.finish w
  have ww : Contraction.Movable w _ := Contraction.start w
  have e : endpoint _ 1 ≫ H false = stdSimplex.isTerminalObj₀.from _ ≫ w := by
    ext m z; apply Subtype.ext; apply stdSimplex.ext; intro i; rfl
  rw [← e] at ww
  have p : Contraction.Movable w _ := Contraction.step w _ (f false) 1 0 ww
  have r : endpoint _ 0 ≫ H false = endpoint _ 0 ≫ H true := by
    ext m z; apply Subtype.ext; apply stdSimplex.ext; intro i; rfl
  rw [r] at p
  have t : Contraction.Movable w _ := Contraction.step w _ (f true) 0 1 p
  have q : endpoint _ 1 ≫ H true = 𝟙 _ := by
    ext m z; apply Subtype.ext; apply stdSimplex.ext; intro i; rfl
  rwa [q] at t

lemma starAnodyne (K : (dx.{u} n).Subcomplex) (x : K.toSSet.obj k) :
    anodyneExtensions (star K x.val).ι := by
  let v := stdSimplex.asOrderHom x.val 0
  have hv : v ∈ vals x.val := ⟨0,rfl⟩
  have m : stdSimplex.obj₀Equiv.symm v ∈ (star K x.val).obj _ := by
    obtain ⟨z,hz,h⟩ := contains K x.val x.property
    exact ⟨z,hz,h,by rintro _ ⟨i,rfl⟩; exact h hv⟩
  apply cancel_anodyne _ _ (based (star K x.val) v ?_ m)
  · rw [SSet.const_comp]
    have h := based (⊤ : (dx.{u} n).Subcomplex) v (by intros; trivial)
      (by trivial)
    exact anodyneExtensions.comp_mem _ (⊤ : (dx.{u} n).Subcomplex).ι h
      (anodyneExtensions.of_isIso _)
  · intro l y hy m z hz
    obtain ⟨t,ht,a,b⟩ := hy
    exact ⟨t,ht,a,hz.trans (Set.insert_subset (a hv) b)⟩

variable {X} {K : (dx.{u} n).Subcomplex}

def readPair (b : K.toSSet ⟶ diag X) (x : (dx.{u} n).obj k) (y : (dx.{u} n).obj l)
    (h : y ∈ (star K x).obj l) : (X.obj k).obj l :=
  let z := fixBoth K x y h
  (X.obj k).map (stdSimplex.objEquiv y).op
    ((X.map (stdSimplex.objEquiv x).op).app _ (b.app _ ⟨z.choose,z.choose_spec.1⟩))

lemma read_aux (b : K.toSSet ⟶ diag X) (x : (dx.{u} n).obj k) (y : (dx.{u} n).obj l)
    (z : K.toSSet _⦋n⦌) (a : ⦋n⦌ ⟶ ⦋n⦌)
    (u : ∀ i ∈ vals x ∪ vals y, a.toOrderHom i = i) :
    (X.obj k).map (stdSimplex.objEquiv y).op
      ((X.map (stdSimplex.objEquiv x).op).app _ (b.app _ (K.toSSet.map a.op z))) =
    (X.obj k).map (stdSimplex.objEquiv y).op
      ((X.map (stdSimplex.objEquiv x).op).app _ (b.app _ z)) := by
  have p : stdSimplex.objEquiv x ≫ a = stdSimplex.objEquiv x := by
    ext i : 3; exact u _ (.inl ⟨i,rfl⟩)
  have q : stdSimplex.objEquiv y ≫ a = stdSimplex.objEquiv y := by
    ext i : 3; exact u _ (.inr ⟨i,rfl⟩)
  rw [NatTrans.naturality_apply]
  simp only [diag]
  erw [ConcreteCategory.comp_apply]
  erw [NatTrans.naturality_apply,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
    ← op_comp,q,← ConcreteCategory.comp_apply ((X.map a.op).app _),← NatTrans.comp_app,← X.map_comp,← op_comp,p]

lemma read_eq (b : K.toSSet ⟶ diag X) (x : (dx.{u} n).obj k) (y : (dx.{u} n).obj l)
    (h : y ∈ (star K x).obj l) (z : K.toSSet _⦋n⦌)
    (hz : ∀ i ∈ vals x ∪ vals y, stdSimplex.asOrderHom z.val i = i) :
    readPair b x y h = (X.obj k).map (stdSimplex.objEquiv y).op
      ((X.map (stdSimplex.objEquiv x).op).app _ (b.app _ z)) := by
  let w := fixBoth K x y h
  let t : K.toSSet _⦋n⦌ := ⟨w.choose,w.choose_spec.1⟩
  obtain ⟨a,ha,ea⟩ := projectSet (vals x ∪ vals y) ⟨_,.inl ⟨0,rfl⟩⟩
  have e : K.toSSet.map a.op t = K.toSSet.map a.op z := by
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    exact (w.choose_spec.2 _ (ha i)).trans (hz _ (ha i)).symm
  exact (read_aux b x y t a ea).symm.trans (by rw [e,read_aux _ _ _ _ _ ea])

lemma smallStar (K : (dx.{u} n).Subcomplex) (x : (dx.{u} n).obj k) (a : k ⟶ m) :
    star K x ≤ star K ((dx.{u} n).map a x) := by
  rintro _ _ ⟨z,hz,u,v⟩
  exact ⟨z,hz,fun _ ⟨i,h⟩ => u ⟨a.unop.toOrderHom i,h⟩,v⟩

lemma readNat (b : K.toSSet ⟶ diag X) (x : (dx.{u} n).obj k) (y : (dx.{u} n).obj l)
    (h : y ∈ (star K x).obj l) (a : k ⟶ m) :
    readPair b ((dx.{u} n).map a x) y (smallStar K x a _ h) =
      (X.map a).app _ (readPair b x y h) := by
  obtain ⟨z,hz,t⟩ := fixBoth K x y h
  rw [read_eq _ _ _ h ⟨z,hz⟩ t,read_eq _ _ _ _ ⟨z,hz⟩
    (fun i hi => t i (hi.imp_left (by rintro ⟨j,rfl⟩; exact ⟨a.unop.toOrderHom j,rfl⟩)))]
  erw [NatTrans.naturality_apply,← ConcreteCategory.comp_apply ((X.map (stdSimplex.objEquiv x).op).app _),← NatTrans.comp_app,← X.map_comp]
  rfl

def dataAt (b : K.toSSet ⟶ diag X) (x : (dx.{u} n).obj k) :
    (star K x).toSSet ⟶ X.obj k where
  app _ := ↾fun y => readPair b x y.val y.property
  naturality := by
    intro l m a
    ext y : 3
    change readPair b x ((dx.{u} n).map a y.val) ((star K x).map a y.property) = (X.obj k).map a (readPair b x y.val y.property)
    obtain ⟨z,hz,t⟩ := fixBoth K x y.val y.property
    rw [read_eq _ _ _ y.property ⟨z,hz⟩ t,read_eq _ _ _ _ ⟨z,hz⟩
      (fun i hi => t i (hi.imp_right (by rintro ⟨j,rfl⟩; exact ⟨a.unop.toOrderHom j,rfl⟩)))]
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    rfl

lemma selfMem (x : K.toSSet.obj k) : x.val ∈ (star K x.val).obj k := by
  obtain ⟨z,hz,t⟩ := contains K x.val x.property
  exact ⟨z,hz,t,t⟩

lemma read_self (b : K.toSSet ⟶ diag X) (x : K.toSSet.obj k) :
    readPair b x.val x.val (selfMem x) = b.app _ x := by
  obtain ⟨z,hz,h⟩ := fixBoth K _ _ (selfMem x)
  rw [read_eq _ _ _ _ ⟨z,hz⟩ h]
  change (diag X).map (stdSimplex.objEquiv x.val).op (b.app _ ⟨z,hz⟩) = _
  rw [← NatTrans.naturality_apply]
  congr 1
  apply Subtype.ext
  apply stdSimplex.ext
  intro j
  exact h _ (.inl ⟨j,rfl⟩)

def fits (b : K.toSSet ⟶ diag X) (x : K.toSSet.obj k) (z : dx.{u} n ⟶ X.obj k) : Prop :=
  ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (a : k ⟶ m) ⦃l : SimplexCategoryᵒᵖ⦄ (y : (dx.{u} n).obj l)
    (h : y ∈ (star K ((dx.{u} n).map a x.val)).obj l),
    (X.map a).app l (z.app l y) = readPair b ((dx.{u} n).map a x.val) y h

lemma fits_id {b : K.toSSet ⟶ diag X} {x : K.toSSet.obj k} {z : dx.{u} n ⟶ X.obj k}
    (h : fits b x z) (y : (dx.{u} n).obj l) (hy : y ∈ (star K x.val).obj l) :
    z.app l y = readPair b x.val y hy := by
  have aux (w : (dx.{u} n).obj k) (e : w = x.val) : y ∈ (star K w).obj l := e.symm ▸ hy
  have eq : (dx.{u} n).map (𝟙 k) x.val = x.val := by simp
  have v := h (𝟙 k) y (aux _ eq)
  simpa using v

lemma fits_map {b : K.toSSet ⟶ diag X} {x : K.toSSet.obj k} {z : dx.{u} n ⟶ X.obj k}
    (h : fits b x z) (a : k ⟶ m) : fits b (K.toSSet.map a x) (z ≫ X.map a) := by
  intro r f l y hy
  have e : (dx.{u} n).map (a ≫ f) x.val = (dx.{u} n).map f (K.toSSet.map a x).val := by
    rw [CategoryTheory.Functor.map_comp]; rfl
  have v := h (a ≫ f) y (by rw [e]; exact hy)
  rw [X.map_comp] at v
  suffices ∀ (w : (dx.{u} n).obj r) (hw : y ∈ (star K w).obj l), w = (dx.{u} n).map f (K.toSSet.map a x).val → readPair b w y hw = readPair b _ y hy from v.trans (this _ _ e)
  rintro _ _ rfl
  rfl

/-- Over x, allow precisely the extensions to the full second simplex
which agree with the given diagonal data on every face of x and its star. -/
def allowed (b : K.toSSet ⟶ diag X) : (K.toSSet ⊗ sec X (dx n)).Subcomplex where
  obj _ := {z | fits b z.1 z.2}
  map a _ h := fits_map h a

abbrev proj (b : K.toSSet ⟶ diag X) := (allowed b).ι ≫ fst _ _
abbrev leg (b : K.toSSet ⟶ diag X) := (allowed b).ι ≫ snd _ _

lemma fits_congr (b : K.toSSet ⟶ diag X) (x y : (dx.{u} n).obj k) (he : x = y)
    (z : (dx.{u} n).obj l) (hx : z ∈ (star K x).obj l) (hy : z ∈ (star K y).obj l) :
    readPair b x z hx = readPair b y z hy := by subst y; rfl

lemma assemble (b : K.toSSet ⟶ diag X) {r : ℕ} (f : Δ[r] ⟶ K.toSSet)
    (t : Δ[r] ⟶ sec X (dx n))
    (hh : ∀ m (u : (∂Δ[r] : SSet.{u}).obj m), fits b (f.app _ u.val) (t.app _ u.val))
    (ht : t ≫ res X (star K (SSet.yonedaEquiv f).val).ι =
      SSet.yonedaEquiv.symm
        (dataAt b (SSet.yonedaEquiv f).val)) :
    ∀ m (u : (dx.{u} r).obj m), fits b (f.app _ u) (t.app _ u) := by
  intro m u k a l y h
  let v := (dx r).map a u
  have eq : (f.app _ v).val = (dx n).map a (f.app _ u).val :=
    congrArg Subtype.val (NatTrans.naturality_apply f a u)
  have h' : y ∈ (star K (f.app _ v).val).obj l := by rw [eq]; exact h
  refine Eq.trans ?_ (fits_congr b _ _ eq y h' h)
  have e : (X.map a).app l ((t.app m u).app l y) = (t.app k v).app l y :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.naturality_apply t a u) _) y).symm
  rw [e]
  by_cases hv : Function.Surjective (stdSimplex.asOrderHom v)
  · let x := SSet.yonedaEquiv f
    let p := (stdSimplex.objEquiv v).op
    have fv : f.app _ v = K.toSSet.map p x := by
      exact NatTrans.naturality_apply f p (SSet.yonedaEquiv (𝟙 _))
    have sub : star K (f.app _ v).val ≤ star K x.val := by
      rw [fv]
      rintro j w ⟨z,hz,hx,hw⟩
      refine ⟨z,hz,?_,hw⟩
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hv i
      exact hx ⟨j,congrArg (stdSimplex.asOrderHom x.val) hj⟩
    have k₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ht k) v
    have k₂ := ConcreteCategory.congr_hom (NatTrans.congr_app k₁ l) (⟨y,sub _ h'⟩ :
      (star K x.val).toSSet.obj l)
    exact k₂.trans ((readNat b x.val y (sub _ h') p).symm.trans
      (fits_congr b _ _ (congrArg Subtype.val fv.symm) _ _ _))
  · exact fits_id (hh k ⟨v,hv⟩) y h'

/-- In a boundary lifting problem the proper faces are already prescribed.
The remaining datum lies on the star of the base simplex. Restriction to
this star is a trivial fibration by regularity and starAnodyne. -/
lemma projTrivial (h : Regular X) (b : K.toSSet ⟶ diag X) :
    Mot.Kan.Trivial (proj b) := by
  apply (MotKan.boundary _).mp
  intro r
  refine ⟨fun {a f} s => ?_⟩
  let x := SSet.yonedaEquiv f
  let L := star K x.val
  let d : Δ[r] ⟶ sec X L.toSSet := SSet.yonedaEquiv.symm (dataAt b x.val)
  have : HasLiftingProperty ∂Δ[r].ι (res X L.ι) :=
    h _ (starAnodyne K x) _ (show Mono _ from inferInstance)
  have fa (m) (u : (∂Δ[r] : SSet.{u}).obj m) : fits b (f.app _ u.val) ((a ≫ leg b).app m u) := by
    have e : (a.app m u).val.1 = f.app m u.val := by
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app s.w m) u
      exact w
    rw [← e]
    exact (a.app m u).property
  have w : CommSq (a ≫ leg b) ∂Δ[r].ι (res X L.ι) d := by
    constructor
    ext m u : 4
    apply NatTrans.ext
    funext l
    ext y : 3
    let p := (stdSimplex.objEquiv u.val).op
    have e : f.app m u.val = K.toSSet.map p x := by
      change f.app m u.val = K.toSSet.map p (SSet.yonedaEquiv f)
      rw [SSet.yonedaEquiv_naturality,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_map,Equiv.symm_apply_apply]
    have g := fa m u
    rw [e] at g
    exact (fits_id g y.val (smallStar K x.val p _ y.property)).trans
      (readNat b x.val y.val y.property p)
  have t := assemble b f w.lift (by rw [← show ∂Δ[r].ι ≫ w.lift = _ from w.fac_left] at fa; exact fa) w.fac_right
  let g := CartesianMonoidalCategory.lift f w.lift
  have hg : Subcomplex.range g ≤ allowed b := by
    rintro m _ ⟨u,rfl⟩
    exact t m u
  refine ⟨⟨Subcomplex.lift g hg,?_,?_⟩⟩
  · apply (cancel_mono (allowed b).ι).mp
    rw [Category.assoc,Subcomplex.lift_ι]
    exact CartesianMonoidalCategory.hom_ext _ _ s.w.symm w.fac_left
  · rw [proj,← Category.assoc,Subcomplex.lift_ι]
    exact lift_fst _ _

lemma trace_leg (b : K.toSSet ⟶ diag X) :
    trace X (proj b ≫ K.ι) (leg b) = proj b ≫ b := by
  ext m x : 4
  exact (fits_id x.property x.val.1.val (selfMem x.val.1)).trans (read_self b x.val.1)

lemma chooseLeg (h : Regular X) (b : K.toSSet ⟶ diag X) :
    ∃ t : K.toSSet ⟶ sec X (dx n), trace X K.ι t = b := by
  have : HasLiftingProperty (initial.to K.toSSet) (proj b) :=
    projTrivial h b _ (show Mono _ from inferInstance)
  have q : CommSq (initial.to _) (initial.to K.toSSet) (proj b) (𝟙 _) := ⟨by simp⟩
  refine ⟨q.lift ≫ leg b,?_⟩
  have l := congrArg (q.lift ≫ ·) (trace_leg b)
  rwa [trace_pre,← Category.assoc,q.fac_right,Category.id_comp,← Category.assoc q.lift (proj b),
    q.fac_right,Category.id_comp] at l

lemma secKan (h : Regular X.flip) (T : SSet.{u}) : (sec X T).KanComplex := by
  apply MotMappingCore.kanOfExtensions
  intro U V i hi t
  have a : Mot.Kan.Trivial (res X.flip i) := h i hi
  have : HasLiftingProperty (initial.to T) (res X.flip i) := a _ (show Mono _ from inferInstance)
  have q : CommSq (initial.to _) (initial.to T) (res X.flip i) (paired X t) := ⟨by simp⟩
  exact ⟨paired X.flip q.lift,congrArg (paired X.flip) q.fac_right⟩

lemma diagKan (h : Both X) : (diag X).KanComplex := by
  apply (isFibrant_iff _).mpr
  rw [modelCategoryQuillen.fibration_iff]
  intro U V i hi
  rw [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
  obtain ⟨r,⟨j⟩⟩ := hi
  refine ⟨fun {a b} s => ?_⟩
  obtain ⟨t,ht⟩ := chooseLeg h.1 a
  have := secKan h.2 (dx (r+1))
  obtain ⟨g,e⟩ := MotMappingCore.extendKan _ (anodyneExtensions.horn_ι j) t
  refine ⟨⟨trace _ (𝟙 _) g,?_,terminal.hom_ext _ _⟩⟩
  rw [trace_pre,Category.comp_id,e,ht]


def unroll (f : Δ[n] ⟶ diag X) : Δ[n] ⟶ sec X (dx n) :=
  SSet.yonedaEquiv.symm (show (sec X (dx n)) _⦋n⦌ from
    (SSet.yonedaEquiv (X := X.obj (op ⦋n⦌))).symm ((SSet.yonedaEquiv (X := diag X)) f))

lemma unroll_apply (f : Δ[n] ⟶ diag X) (x : (dx n).obj k) (y : (dx n).obj l) :
    ((unroll f).app k x).app l y =
    (X.obj k).map (stdSimplex.objEquiv y).op
      ((X.map (stdSimplex.objEquiv x).op).app _ ((SSet.yonedaEquiv (X := diag X)) f)) :=
  NatTrans.naturality_apply (X.map (stdSimplex.objEquiv x).op) (stdSimplex.objEquiv y).op _

lemma trace_unroll (f : Δ[n] ⟶ diag X) : trace X (𝟙 _) (unroll f) = f := by
  ext k x : 4
  refine (unroll_apply f x x).trans ?_
  change (diag X).map (stdSimplex.objEquiv x).op (SSet.yonedaEquiv f) = _
  rw [SSet.yonedaEquiv_naturality,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_map,Equiv.symm_apply_apply]; rfl

lemma read_trace (t : K.toSSet ⟶ sec X (dx n)) (x : K.toSSet.obj k)
    (y : (dx n).obj l) (h : y ∈ (star K x.val).obj l) :
    readPair (trace X K.ι t) x.val y h = (t.app k x).app l y := by
  obtain ⟨z,hz,u⟩ := fixBoth K x.val y h
  rw [read_eq _ _ _ _ ⟨z,hz⟩ u]
  let p := (stdSimplex.objEquiv x.val).op
  let q := (stdSimplex.objEquiv y).op
  have e : K.toSSet.map p ⟨z,hz⟩ = x := by
    apply Subtype.ext; apply stdSimplex.ext; intro i
    exact u _ (.inl ⟨i,rfl⟩)
  have d : (dx n).map q z = y := by
    apply stdSimplex.ext; intro i; exact u _ (.inr ⟨i,rfl⟩)
  have w := NatTrans.naturality_apply t p ⟨z,hz⟩
  rw [e] at w
  rw [w]
  exact (NatTrans.naturality_apply (show dx n ⟶ X.obj k from
    (t.app _ ⟨z,hz⟩) ≫ X.map p) q z).symm.trans
    (congrArg (fun v => ((t.app _ ⟨z,hz⟩) ≫ X.map p).app _ v) d)

lemma toAllowed (t : K.toSSet ⟶ sec X (dx n)) (b : K.toSSet ⟶ diag X)
    (e : trace X K.ι t = b) :
    ∃ u : K.toSSet ⟶ (allowed b).toSSet, u ≫ proj b = 𝟙 _ ∧ u ≫ leg b = t := by
  subst b
  let f := CartesianMonoidalCategory.lift (𝟙 K.toSSet) t
  have h : Subcomplex.range f ≤ allowed (trace X K.ι t) := by
    rintro k _ ⟨x,rfl⟩
    intro m a l y hy
    have d := read_trace t (K.toSSet.map a x) y hy
    rw [NatTrans.naturality_apply] at d
    exact d.symm
  exact ⟨Subcomplex.lift f h,rfl,rfl⟩

lemma changeTrace (h : Regular X) (a t : K.toSSet ⟶ sec X (dx n))
    (w : trace X K.ι a = trace X K.ι t) :
    ∃ H : K.toSSet ⊗ Δ[1] ⟶ sec X (dx n),
      ι₀ ≫ H = a ∧ ι₁ ≫ H = t ∧
      trace X (fst _ _ ≫ K.ι) H = fst _ _ ≫ trace X K.ι t := by
  let b := trace X K.ι t
  obtain ⟨u,hu,eu⟩ := toAllowed a b w
  obtain ⟨v,hv,ev⟩ := toAllowed t b rfl
  have : Mono (K.toSSet ◁ ∂Δ[1].ι) := MotMappingCopowers.rimMono _
  have : HasLiftingProperty (K.toSSet ◁ ∂Δ[1].ι) (proj b) :=
    projTrivial h b _ (show Mono _ from inferInstance)
  have s : CommSq (both u v) (K.toSSet ◁ ∂Δ[1].ι) (proj b) (fst _ _) := by
    constructor
    apply both_ext
    · exact hu
    · exact hv
  refine ⟨s.lift ≫ leg b,?_,?_,?_⟩
  · have e : ι₀ ≫ s.lift = u := congrArg (ins _ 0 ≫ ·) s.fac_left
    rw [← Category.assoc,e,eu]
  · have e : ι₁ ≫ s.lift = v := congrArg (ins _ 1 ≫ ·) s.fac_left
    rw [← Category.assoc,e,ev]
  have e := congrArg (s.lift ≫ ·) (trace_leg b)
  rwa [trace_pre,← Category.assoc,s.fac_right,← Category.assoc s.lift (proj b),s.fac_right] at e

lemma atTrivial (h : Regular X) (n : ℕ) :
    Mot.Kan.Trivial (atPoint X (stdSimplex.obj₀Equiv.symm (0 : Fin (n+1)))) := by
  let v := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n+1))
  let p := res X (SSet.const (X := Δ[0]) v)
  have hp : Mot.Kan.Trivial p := h _ (Contraction.simplex n)
  let e : sec X Δ[0] ≅ X.flip.obj (op ⦋0⦌) :=
    NatIso.ofComponents (fun m => (SSet.yonedaEquiv (n := ⦋0⦌) (X := X.obj m)).toIso)
      (by intro m l f; ext x : 3; exact SSet.yonedaEquiv_comp x (X.map f))
  have w : p ≫ e.hom = atPoint X v := by
    ext m x : 4
    change SSet.yonedaEquiv (SSet.const v ≫ x) = x.app _ v
    erw [SSet.const_comp,yonedaEquiv_const]
  intro U V i hi
  rw [← w]
  have := hp i hi
  infer_instance

lemma liftSides {Y Z : SSet.{u}} [Z.KanComplex] (p : Y ⟶ Z) (hp : Mot.Kan.Trivial p)
    (i : A ⟶ B) [Mono i] (s : Z ⟶ Y) (hs : s ≫ p = 𝟙 _)
    (t : (curriedTensor SSet).PushoutObjObj i ∂Δ[1].ι) [Mono t.ι]
    (a : A ⟶ Z) (b : B ⟶ Y) (H : A ⊗ Δ[1] ⟶ Y)
    (l : ι₀ ≫ H = a ≫ s) (r : ι₁ ≫ H = i ≫ b) :
    ∃ (d : B ⟶ Z) (G : B ⊗ Δ[1] ⟶ Y), i ≫ d = a ∧
      ι₀ ≫ G = d ≫ s ∧ ι₁ ≫ G = b ∧ (i ▷ _) ≫ G = H := by
  obtain ⟨L,u,v⟩ := extendHomotopy i (b ≫ p) (H ≫ p)
    (by rw [← Category.assoc,r,Category.assoc])
  let d := ι₀ ≫ L
  have e : i ≫ d = a := by
    unfold d
    rw [← ι₀_comp_assoc,v,← Category.assoc,l,Category.assoc,hs,Category.comp_id]
  have : HasLiftingProperty t.ι p := hp _ (show Mono _ from inferInstance)
  have w : (i ▷ (∂Δ[1] : SSet)) ≫ both (d ≫ s) b = (A ◁ ∂Δ[1].ι) ≫ H := by
    apply both_ext
    · change i ≫ d ≫ s = ι₀ ≫ H
      rw [← Category.assoc,e,l]
    · exact r.symm
  let z := t.isPushout.desc _ _ w
  have sq : CommSq z t.ι p L := by
    constructor
    apply t.isPushout.hom_ext
    · unfold z
      rw [← Category.assoc,IsPushout.inl_desc,← Category.assoc t.inl,t.inl_ι]
      apply both_ext
      · change (d ≫ s) ≫ p = d
        rw [Category.assoc,hs,Category.comp_id]
      · exact u.symm
    · unfold z
      rw [← Category.assoc,IsPushout.inr_desc,← Category.assoc t.inr,t.inr_ι]
      exact v.symm
  have f : B ◁ ∂Δ[1].ι ≫ sq.lift = both (d ≫ s) b := by
    change (curriedTensor SSet |>.obj B).map _ ≫ _ = _
    rw [← t.inl_ι, Category.assoc,sq.fac_left]
    exact t.isPushout.inl_desc _ _ w
  refine ⟨d,sq.lift,e,congrArg (ins B 0 ≫ ·) f,congrArg (ins B 1 ≫ ·) f,?_⟩
  change ((curriedTensor SSet).map i).app _ ≫ _ = _
  rw [← t.inr_ι, Category.assoc,sq.fac_left]
  exact t.isPushout.inr_desc _ _ w

/-- Unroll the target simplex into a square. On its boundary the given
constant family and this square have equal trace, so changeTrace joins
them over the prescribed trace. Lift this homotopy using evaluation at a
vertex and then take the diagonal. -/
theorem embedWeak (h : Both X) [SSet.KanComplex (X.flip.obj (op ⦋0⦌))] :
    Mot.WeakEquivalence (embed X) := by
  have := diagKan h
  apply weak_of_boundary
  intro n a b e
  let i := ∂Δ[n].ι
  let s := constant X (dx n)
  have w : trace X i (a ≫ s) = trace X i (i ≫ unroll b) := by
    rw [trace_const,e,← trace_unroll b,trace_pre,Category.comp_id,trace_unroll]
  obtain ⟨H,l,r,u⟩ := changeTrace h.1 _ _ w
  have : Mono (Subcomplex.unionProd.pushoutObjObj ∂Δ[n] ∂Δ[1]).ι :=
    inferInstanceAs (Mono ((∂Δ[n] : (dx.{u} n).Subcomplex).unionProd ∂Δ[1]).ι)
  obtain ⟨d,G,t,f,g,k⟩ := liftSides _ (atTrivial h.1 n) i s (split _ _) (Subcomplex.unionProd.pushoutObjObj ∂Δ[n] ∂Δ[1]) a (unroll b) H l r
  refine ⟨d,trace X (fst _ _) G,t,?_,?_,?_⟩
  · rw [trace_pre,f,trace_const]
  · rw [trace_pre,g,ι₁_fst,trace_unroll]
  · rw [trace_pre,k,whiskerRight_fst,u,← w,trace_const]

end Diag

namespace Diag
variable {X Y : Grid.{u}}

def onDiag (f : X ⟶ Y) : diag X ⟶ diag Y where
  app m := (f.app m).app m
  naturality := by
    intro m l a
    change ((X.map a).app m ≫ (X.obj l).map a) ≫ (f.app l).app l =
      (f.app m).app m ≫ (Y.map a).app m ≫ (Y.obj l).map a
    rw [Category.assoc,(f.app l).naturality,← Category.assoc,← NatTrans.comp_app,
      f.naturality,NatTrans.comp_app,Category.assoc]

def swap (X : Grid.{u}) : diag X.flip ≅ diag X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro m l a
    ext x : 3
    exact NatTrans.naturality_apply (X.map a) a x)

end Diag

namespace Matrix
open Diag

variable (M : Model.{u}) (d : SimplexCategoryᵒᵖ)

def bundleIso (T : SSet.{u}) :
    (bundle M d).obj (op T) ≅ sec ((matrix M).obj d).flip T :=
  NatIso.ofComponents (fun m => (Equiv.ofBijective _ (plain_bijective M T d m)).toIso)
    (by
      intro m l a
      ext x : 3
      apply NatTrans.ext
      funext k
      ext y : 3
      exact NatTrans.naturality_apply (eval M d (n := k.unop) (SSet.yonedaEquiv.symm y)) a x)

lemma project_pre (i : A ⟶ B) {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    dualMap M i ≫ project M x = project M (i.app _ x) := by
  ext l y : 4
  exact (project_app x (i ≫ y)).trans (project_app (i.app _ x) y).symm

def resIso (i : A ⟶ B) :
    Arrow.mk ((bundle M d).map i.op) ≅ Arrow.mk (res ((matrix M).obj d).flip i) :=
  Arrow.isoMk (bundleIso M d B) (bundleIso M d A) (by
    ext l x : 4
    apply NatTrans.ext
    funext k
    ext y : 3
    apply Subtype.ext
    let G := ihom (stdSimplex.obj d.unop)
    change (G.map (project M (i.app k y))).app l x.val =
      (G.map (project M y)).app l ((G.map (dualMap M i)).app l x.val)
    rw [← project_pre M i,G.map_comp]
    rfl)

theorem both : Both ((matrix M).obj d) := by
  constructor
  · apply regularFlip (X := ((matrix M).obj d).flip)
    intro A B i hi
    rw [modelCategoryQuillen.fibration_iff]
    intro U V j hj
    rw [← HasLiftingProperty.iff_of_arrow_iso_right _ (resIso M d i)]
    exact (modelCategoryQuillen.fibration_iff _).mp (fib M d i) _ hj
  · intro A B i hi U V j hj
    rw [← HasLiftingProperty.iff_of_arrow_iso_right _ (resIso M d i)]
    exact triv M d i hi j hj

def middle : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj d := diag ((matrix M).obj d)
  map a := onDiag ((matrix M).map a)
  map_id := by intro k; rw [CategoryTheory.Functor.map_id]; rfl
  map_comp := by intros; rw [CategoryTheory.Functor.map_comp]; rfl

def other (X : Grid.{u}) : X.obj (op ⦋0⦌) ⟶ diag X :=
  embed X.flip ≫ (swap X).hom

lemma otherNat {X Y : Grid.{u}} (f : X ⟶ Y) :
    f.app (op ⦋0⦌) ≫ other Y = other X ≫ onDiag f := by
  ext n x : 4
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (n.unop.const ⦋0⦌ 0).op).symm n) x

def fromGamma : gamma.obj (zeroRow.obj (diagram M)) ⟶ middle M where
  app d := other ((matrix M).obj d)
  naturality := by intro d e a; exact otherNat ((matrix M).map a)

def axisIso : ((matrix M).obj d).flip.obj (op ⦋0⦌) ≅ (diagram M).obj d :=
  NatIso.ofComponents (fun n => (recover ((rows M).obj n)).app d)
    (by
      intro n l a
      exact NatTrans.congr_app (recoverIso.hom.naturality ((rows M).map a)) d)

def fromDiagram : diagram M ⟶ middle M where
  app d := (axisIso M d).inv ≫ embed ((matrix M).obj d)
  naturality := by
    intro d e a
    ext n x : 4
    have w := ConcreteCategory.congr_hom ((recover ((rows M).obj n)).inv.naturality a) x
    exact (congrArg ((((matrix M).obj e).obj n).map (n.unop.const ⦋0⦌ 0).op) w).trans
      (NatTrans.naturality_apply (((matrix M).map a).app n) _ _).symm

lemma otherWeak (X : Grid.{u}) (h : Both X) [(X.obj (op ⦋0⦌)).KanComplex] :
    Mot.WeakEquivalence (other X) := by
  have hf : Both X.flip := ⟨h.2,h.1⟩
  have := diagKan h
  have := diagKan hf
  have : SSet.KanComplex (X.flip.flip.obj (op ⦋0⦌)) := inferInstanceAs
    (X.obj (op ⦋0⦌)).KanComplex
  exact (weakIso _).mpr (((weakIso _).mp (embedWeak hf)).comp
    (anodyneIso _ (anodyneExtensions.of_isIso (swap X).hom)))

lemma firstWeak {A : SSet.{u}} [A.KanComplex] (X : Grid.{u}) (h : Both X)
    (e : X.flip.obj (op ⦋0⦌) ≅ A) :
    Mot.WeakEquivalence (e.inv ≫ embed X) := by
  have : SSet.KanComplex (X.flip.obj (op ⦋0⦌)) := by
    apply MotMappingCore.kanOfExtensions
    intro U V i hi a
    obtain ⟨g,w⟩ := MotMappingCore.extendKan i hi (a ≫ e.hom)
    exact ⟨g ≫ e.inv,by rw [← Category.assoc,w,Category.assoc,e.hom_inv_id,Category.comp_id]⟩
  have := diagKan h
  exact (weakIso _).mpr ((anodyneIso e.inv (anodyneExtensions.of_isIso _)).comp
    ((weakIso _).mp (embedWeak h)))

theorem link : linked (diagram M) (gamma.obj (zeroRow.obj (diagram M))) := by
  refine ⟨middle M,fromDiagram M,fromGamma M,fun d => diagKan (both M d),?_,?_⟩
  · intro k
    have : ((diagram M).obj k).KanComplex := M.property.1 _
    exact firstWeak _ (both M k) (axisIso M k)
  · intro k
    have := matrixKan M k (op ⦋0⦌)
    exact otherWeak _ (both M k)

end Matrix

theorem reconstruction : Mot.SegalModel.Expected.reconstruction.{u} := by
  intro S w h hw
  exact ofLinked ⟨S,h⟩ (Matrix.link ⟨S,h⟩) w hw

end GeoVolumeTwo.MotSegalReconstruction

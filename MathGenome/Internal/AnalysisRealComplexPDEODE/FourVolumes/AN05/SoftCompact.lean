import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SoftCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechDescent
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05
open Godement Cech CompactSections
abbrev Realization.soft := @FourVolumes.AN05.soft.{u}
variable {X : TopCat.{u}} {A B D : AbSheaf X}
open private liftSection lift_apply agreement from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections

namespace SoftProof

lemma ofFlabby (hf : flabby A) : soft A := by
  intro K _ U h s
  obtain ⟨t,e⟩ := hf (le_top : U ≤ ⊤) s
  refine ⟨t, fun x hx => ?_⟩
  rw [← e, germ_res_apply]

lemma compactInduction [LocallyCompactSpace X] [T2Space X] {K : Set X} (c : IsCompact K)
    (P : Set X → Prop) (empty : P ∅)
    (union : ∀ L M, IsCompact L → IsCompact M → L ⊆ K → M ⊆ K → P L → P M → P (L ∪ M))
    (localP : ∀ x ∈ K, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ L ⊆ K, L ⊆ V → P L) : P K := by
  let Q := fun S : Set X => ∃ L, S ⊆ L ∧ L ⊆ K ∧ IsCompact L ∧ P L
  suffices Q K by
    obtain ⟨L,a,b,_,p⟩ := this
    rwa [Set.Subset.antisymm a b]
  refine c.induction_on (p := Q) ⟨∅,le_rfl,Set.empty_subset _,isCompact_empty,empty⟩ ?_ ?_ ?_
  · rintro S T h ⟨L,a,b,d,p⟩
    exact ⟨L,h.trans a,b,d,p⟩
  · rintro S T ⟨L,a,b,d,p⟩ ⟨M,e,f,g,q⟩
    exact ⟨L ∪ M,Set.union_subset_union a e,Set.union_subset b f,d.union g,union L M d g b f p q⟩
  · intro x hx
    obtain ⟨V,o,v,p⟩ := localP x hx
    obtain ⟨L,d,m,l⟩ := exists_compact_subset o v
    exact ⟨K ∩ L, inter_mem_nhdsWithin _ (mem_interior_iff_mem_nhds.mp m),
      K ∩ L,le_rfl,Set.inter_subset_left,c.inter_right d.isClosed,
      p _ Set.inter_subset_left (Set.inter_subset_right.trans l)⟩

lemma combine [T2Space X] (hf : flabby A) (L M : Set X) (c : IsCompact L) (d : IsCompact M)
    (a b : Sec A ⊤) (e : ∀ x ∈ L ∩ M, A.presheaf.germ ⊤ x trivial a =
      A.presheaf.germ ⊤ x trivial b) :
    ∃ t : Sec A ⊤, (∀ x ∈ L, A.presheaf.germ ⊤ x trivial t = A.presheaf.germ ⊤ x trivial a) ∧
      ∀ x ∈ M, A.presheaf.germ ⊤ x trivial t = A.presheaf.germ ⊤ x trivial b := by
  let F : Bool → Set X := fun i => if i then M else L
  let s : Bool → Sec A ⊤ := fun i => if i then b else a
  obtain ⟨W,r,k,g⟩ := gluing (X := X) A F (by rintro (_|_); exact c; exact d)
    (fun _ => ⊤) (fun _ _ _ => trivial) s (by
      rintro (_|_) (_|_) x h j
      · rfl
      · exact e x ⟨h,j⟩
      · exact (e x ⟨j,h⟩).symm
      · rfl)
  obtain ⟨t,h⟩ := hf (le_top : W ≤ ⊤) r
  subst r
  simp only [germ_res_apply] at g
  exact ⟨t,g false,g true⟩

end SoftProof
open SoftProof

theorem softRestriction : softRestrictionType.{u} := by
  intro X _ _ A hf K c
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp c
  let Y := TopCat.of K
  let B : AbSheaf Y := inverseImage K A
  intro D closed U h s
  let P (L : Set Y) := ∃ a : Sec A ⊤, ∀ y ∈ L, ∀ m : y ∈ U,
    (inverseImageStalk K A y).hom (A.presheaf.germ ⊤ y.val trivial a) =
      B.presheaf.germ U y m s
  suffices P D by
    obtain ⟨a,e⟩ := this
    obtain ⟨t,g,_⟩ := (comparison (X := X) A K c).2.1 ⊤ (fun _ _ => trivial) a
    exact ⟨t,fun y hy => (g y).symm.trans (e y hy (h hy))⟩
  apply compactInduction (X := Y) closed.isCompact P ⟨0,by simp⟩
  · rintro L M l m u v ⟨a,e⟩ ⟨b,f⟩
    obtain ⟨t,p,q⟩ := combine hf _ _ (l.image continuous_subtype_val)
      (m.image continuous_subtype_val) a b (by
        rintro _ ⟨⟨y,hy,rfl⟩,z,hz,eq⟩
        obtain rfl : z = y := Subtype.ext eq
        exact (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A z).hom).1
          ((e z hy (h (u hy))).trans (f z hz (h (u hy))).symm))
    refine ⟨t,?_⟩
    rintro y (hy|hy) w
    · rw [p _ ⟨y,hy,rfl⟩]; exact e y hy w
    · rw [q _ ⟨y,hy,rfl⟩]; exact f y hy w
  · intro y hy
    obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A y).hom).2
      (B.presheaf.germ U y (h hy) s)
    obtain ⟨V,m,r,hr⟩ := A.presheaf.exists_germ_eq (x := y.val) z
    obtain ⟨a,ha⟩ := hf (le_top : V ≤ ⊤) r
    subst r
    rw [← hr,germ_res_apply,lift_apply] at hz
    let T := (Opens.map (inclusion K)).obj ⊤
    let t := liftSection K A ⊤ a
    exact ⟨_,agreement B T U t s,⟨trivial,h hy,hz⟩,fun L _ l =>
      ⟨a,fun x hx _ => (lift_apply K A ⊤ x trivial a).trans (l hx).choose_spec.choose_spec⟩⟩

namespace SoftProof
abbrev Q (A : AbSheaf X) := (quotient (germs X)).obj A
abbrev proj (A : AbSheaf X) : (C X).obj A ⟶ Q A := cokernel.π ((germs X).app A)
abbrev atSec (f : A ⟶ B) {U : Opens X} (s : Sec A U) : Sec B U := f.hom.app (op U) s

lemma congrGerm (f : A ⟶ B) {U : Opens X} {a b : Sec A U} {x : X} {hx : x ∈ U}
    (h : A.presheaf.germ U x hx a = A.presheaf.germ U x hx b) :
    B.presheaf.germ U x hx (atSec f a) = B.presheaf.germ U x hx (atSec f b) := by
  have e := congrArg (fun z => (stalkFunctor AddCommGrpCat x).map f.hom z) h
  simp only [stalkFunctor_map_germ_apply] at e
  exact e

lemma correctOverlap (ha : soft A) (L : Set X) (cl : IsClosed L)
    (a b : Sec ((C X).obj A) ⊤)
    (e : ∀ x ∈ L, (Q A).presheaf.germ ⊤ x trivial (atSec (proj A) a) =
      (Q A).presheaf.germ ⊤ x trivial (atSec (proj A) b)) :
    ∃ t : Sec ((C X).obj A) ⊤, atSec (proj A) t = atSec (proj A) b ∧
      ∀ x ∈ L, ((C X).obj A).presheaf.germ ⊤ x trivial a =
        ((C X).obj A).presheaf.germ ⊤ x trivial t := by
  let B := (C X).obj A
  let f := (germs X).app A
  let g := proj A
  let W : Opens X := ⟨_,agreement (Q A) ⊤ ⊤ (atSec g a) (atSec g b)⟩
  have l : L ⊆ W := fun x hx => ⟨trivial,trivial,e x hx⟩
  let i : W ≤ (⊤ : Opens X) := le_top
  have eq : res (Q A) i (atSec g a) = res (Q A) i (atSec g b) := by
    apply section_ext (Q A)
    intro x hx
    unfold res
    erw [germ_res_apply, germ_res_apply]
    exact hx.choose_spec.choose_spec
  have : PreservesFiniteLimits (onOpen W) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation _ _).obj (op W)))
  have hex := (ShortComplex.exact_cokernel f).map_of_mono_of_preservesKernel
    (onOpen W) (germsMono A) (by infer_instance)
  obtain ⟨s,hs⟩ := (ShortComplex.ab_exact_iff _).mp hex (res B i (a-b)) (by
    change g.hom.app (op W) (res B i (a-b)) = 0
    rw [← res_push, map_sub, map_sub]
    exact sub_eq_zero.mpr eq)
  change f.hom.app (op W) s = res B i (a-b) at hs
  obtain ⟨r,hr⟩ := ha L cl W l s
  refine ⟨atSec f r + b,?_,?_⟩
  · have w := ConcreteCategory.congr_hom
      (congrArg (fun m : A ⟶ Q A => m.hom.app (op ⊤)) (cokernel.condition f)) r
    change g.hom.app (op ⊤) (atSec f r) = 0 at w
    unfold atSec
    rw [map_add, w, zero_add]
  · intro x hx
    have w := congrArg (fun z => (stalkFunctor AddCommGrpCat x).map f.hom z) (hr x hx)
    erw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply, hs] at w
    change B.presheaf.germ ⊤ x trivial (atSec f r) =
      B.presheaf.germ W x (l hx) (B.obj.map (homOfLE i).op (a-b)) at w
    rw [germ_res_apply, map_sub] at w
    change B.presheaf.germ ⊤ x trivial a = B.presheaf.germ ⊤ x trivial (atSec f r + b)
    rw [map_add, w, sub_add_cancel]

variable [CompactSpace X] [T2Space X]

lemma liftClosed (ha : soft A) (K : Set X) (c : IsClosed K) (U : Opens X)
    (h : K ⊆ U) (s : Sec (Q A) U) :
    ∃ t : Sec ((C X).obj A) ⊤, ∀ x (hx : x ∈ K),
      (Q A).presheaf.germ ⊤ x trivial (atSec (proj A) t) =
        (Q A).presheaf.germ U x (h hx) s := by
  let B := (C X).obj A
  let g := proj A
  let P (L : Set X) := ∃ a : Sec B ⊤, ∀ x ∈ L, ∀ m : x ∈ U,
      (Q A).presheaf.germ ⊤ x trivial (atSec g a) = (Q A).presheaf.germ U x m s
  suffices P K by
    obtain ⟨a,e⟩ := this
    exact ⟨a,fun x hx => e x hx (h hx)⟩
  apply compactInduction c.isCompact P ⟨0,by simp⟩
  · rintro L M l m u v ⟨a,e⟩ ⟨b,f⟩
    obtain ⟨t,w,p⟩ := correctOverlap ha (L ∩ M) (l.isClosed.inter m.isClosed) a b
      (fun x hx => (e x hx.1 (h (u hx.1))).trans (f x hx.2 (h (u hx.1))).symm)
    obtain ⟨r,y,z⟩ := combine (flabby_C A) L M l m a t p
    refine ⟨r,?_⟩
    rintro x (hx|hx) i
    · exact (congrGerm g (y x hx)).trans (e x hx i)
    · refine (congrGerm g (z x hx)).trans ?_
      rw [w]
      exact f x hx i
  · intro x hx
    have hm : Mono ((germs X).app A) := germsMono A
    have he : (ShortComplex.mk _ _ (cokernel.condition ((germs X).app A))).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) (germsMono A)
        (by dsimp; infer_instance)
    have sur : Function.Surjective ((stalkFunctor AddCommGrpCat x).map g.hom) :=
      (AddCommGrpCat.epi_iff_surjective _).mp (he.map (atPoint x)).epi_g
    obtain ⟨z,hz⟩ := sur ((Q A).presheaf.germ U x (h hx) s)
    obtain ⟨V,i,r,hr⟩ := B.presheaf.exists_germ_eq (x := x) z
    obtain ⟨a,ha'⟩ := flabby_C A (le_top : V ≤ ⊤) r
    subst r
    erw [← hr,germ_res_apply,stalkFunctor_map_germ_apply] at hz
    exact ⟨_,agreement (Q A) ⊤ U (atSec g a) s,⟨trivial,h hx,hz⟩,
      fun L _ l => ⟨a,fun y hy _ => (l hy).choose_spec.choose_spec⟩⟩

lemma softStage (ha : soft A) (n : ℕ) : soft ((stage (germs X) n).obj A) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro K c U h s
    obtain ⟨t,e⟩ := liftClosed ih K c U h s
    exact ⟨_,e⟩

lemma onto (ha : soft A) (s : Sec (Q A) ⊤) :
    ∃ t : Sec ((C X).obj A) ⊤, atSec (proj A) t = s := by
  obtain ⟨t,e⟩ := liftClosed ha Set.univ isClosed_univ ⊤ (fun _ _ => trivial) s
  exact ⟨t,section_ext (Q A) ⊤ _ _ (fun x _ => e x trivial)⟩

end SoftProof

theorem softAcyclic : softAcyclicType.{u} := by
  intro X _ _ A ha q hq
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ n =>
    let K := (cochains X).obj A
    apply (K.exactAt_iff_isZero_homology (n+1)).mp
    apply (K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).mpr
    apply (ShortComplex.ab_exact_iff _).mpr
    intro c hc
    let D := (stage (germs X) n).obj A
    let B := Q D
    obtain ⟨hm,⟨w,he⟩,_⟩ := augmented B
    have hex := he.map_of_mono_of_preservesKernel (globalSections X) hm (by infer_instance)
    change (((complex X).obj A).d (n+1) (n+2)).hom.app (op ⊤) c = 0 at hc
    rw [complex_d] at hc
    obtain ⟨s,hs⟩ := (ShortComplex.ab_exact_iff _).mp hex c (by
      change (((complex X).obj B).d 0 1).hom.app (op ⊤) c = 0
      rw [complex_d]
      exact hc)
    obtain ⟨t,ht⟩ := onto (softStage ha n) s
    refine ⟨t,?_⟩
    change (((complex X).obj A).d n (n+1)).hom.app (op ⊤) t = c
    rw [complex_d]
    change atSec ((germs X).app B) (atSec (proj D) t) = c
    rw [ht]
    exact hs

end FourVolumes.AN05

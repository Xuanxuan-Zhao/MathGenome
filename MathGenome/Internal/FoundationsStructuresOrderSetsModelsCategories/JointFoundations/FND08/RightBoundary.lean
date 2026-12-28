import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RightBoundary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Prism
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanContract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_03

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Prism
namespace JointFoundations.FND08
universe u
namespace RightBoundary
set_option backward.isDefEq.respectTransparency false
variable {X Y A B : SSet.{u}} {m : ℕ}

lemma simplexQC (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ a lo hi := by
    let e := stdSimplex.isoNerve.{u} n
    obtain ⟨z,h⟩ := Quasicategory.hornFilling lo hi (a ≫ e.hom)
    exact ⟨z ≫ e.inv, by rw [← Category.assoc, ← h]; simp⟩

def T (b : Bool) : (Δ[1] : SSet.{u}).Subcomplex where
  obj n := {x | ∀ i, stdSimplex.asOrderHom x i = time b}
  map f := by
    intro x h i
    exact h (f.unop.toOrderHom i)

lemma stage_eq (n : ℕ) (b : Bool) :
    stage.{u} n b 0 = (∂Δ[n]).unionProd (T b) := by
  ext k x
  rw [Subcomplex.mem_unionProd_iff]
  change (_ ∨ ∀ i, stdSimplex.asOrderHom x.2 i ≠ time b → _ < 0) ↔
    (∀ i, stdSimplex.asOrderHom x.2 i = time b) ∨ _
  simp [or_comm]

open MonoidalClosed in
lemma product (p : X ⟶ Y) (hp : IsRightFibration p) (i : A ⟶ B) [Mono i]
    (s : (curriedTensor SSet).PushoutObjObj i (T true).ι) :
    HasLiftingProperty s.ι p := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom (T true).ι p
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk s.ι ≅ Arrow.mk s.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _)),
    internalHomAdjunction₂.hasLiftingProperty_iff _ q]
  apply liftsAllMonos
  intro n
  let t := Subcomplex.unionProd.pushoutObjObj ∂Δ[n] (T.{u} true)
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff t.flipTensor,
    ← HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk t.ι ≅ Arrow.mk t.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _))]
  have h := prismExtensions.2 p hp n
  rw [stage_eq] at h
  exact h

lemma side (p : X ⟶ Y) (hp : IsRightFibration p) (a : A ⟶ X)
    (g : A ⊗ Δ[1] ⟶ Y) (h : a ≫ p = ι₁ ≫ g) :
    ∃ H, ι₁ ≫ H = a ∧ H ≫ p = g := by
  let U := (⊥ : A.Subcomplex).unionProd (T true)
  have : HasLiftingProperty U.ι p :=
    product p hp _ (Subcomplex.unionProd.pushoutObjObj _ _)
  have e : U.ι ≫ fst _ _ ≫ ι₁ = U.ι := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    ext n x
    have hx := (Subcomplex.mem_unionProd_iff _ _ _).mp x.property
    rcases hx with hx|hx
    · apply stdSimplex.ext
      intro i
      exact (hx i).symm
    · exact False.elim hx
  have sq : CommSq (U.ι ≫ fst _ _ ≫ a) U.ι p g :=
    ⟨by simp only [Category.assoc,h]; rw [← Category.assoc, ← Category.assoc, Category.assoc U.ι, e]⟩
  let j : A ⟶ U := Subcomplex.lift ι₁ (by
    rintro n _ ⟨x,rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inl fun _ => rfl))
  exact ⟨sq.lift, congrArg (fun t => j ≫ t) sq.fac_left, sq.fac_right⟩

def cone (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app k := ↾fun x => stdSimplex.objMk ⟨fun j =>
    if stdSimplex.asOrderHom x.2 j = 0 then 0 else stdSimplex.asOrderHom x.1 j, by
      intro a b h
      have ht := (stdSimplex.asOrderHom x.2).monotone h
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Fin.zero_le _
      · rename_i ha hb
        exact (ha (le_antisymm (ht.trans_eq hb) (Fin.zero_le _))).elim
      · exact (stdSimplex.asOrderHom x.1).monotone h⟩
  naturality _ _ _ := rfl

abbrev origin (n : ℕ) := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n+1))
lemma start (n : ℕ) : ι₀ ≫ cone.{u} n = SSet.const (origin n) := by
  ext k x
  apply stdSimplex.ext
  intro i
  rfl

lemma finish (n : ℕ) : ι₁ ≫ cone.{u} n = 𝟙 _ := by
  ext k x
  apply stdSimplex.ext
  intro i
  rfl

lemma base (A : SSet.{u}) : A ◁ (T false).ι = fst _ _ ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  ext n x
  apply stdSimplex.ext
  intro i
  exact x.2.property i

lemma fixed (n : ℕ) : vertical (0 : Fin (n+1)) ≫ cone.{u} n =
    SSet.yonedaEquiv.symm (Edge.id (origin n)).edge := by
  ext k x
  apply stdSimplex.ext
  intro i
  change (if stdSimplex.asOrderHom x i = 0 then (0 : Fin (n+1)) else 0) = 0
  simp

lemma prism (hm : 0 < m) (p : X ⟶ Δ[m]) (hp : IsRightFibration p)
    (H : (∂Δ[m] : SSet) ⊗ Δ[1] ⟶ X)
    (hH : H ≫ p = ∂Δ[m].ι ▷ Δ[1] ≫ cone m)
    (z : Δ[m] ⟶ X) (hz : ∂Δ[m].ι ≫ z = ι₀ ≫ H)
    (hzp : z ≫ p = SSet.const (origin m)) :
    ∃ G, ∂Δ[m].ι ▷ Δ[1] ≫ G = H ∧ G ≫ p = cone m := by
  have := simplexQC.{u} m
  have := Outer.qcRight p hp
  have hi : InnerFibration p := ⟨fun _ _ _ ⟨i,lo,_⟩ => hp _ i lo⟩
  let U := (∂Δ[m]).unionProd (T.{u} false)
  have po := Subcomplex.unionProd.isPushout ∂Δ[m] (T.{u} false)
  have c : ∂Δ[m].ι ▷ (T false : SSet) ≫ fst _ _ ≫ z =
      (∂Δ[m] : SSet) ◁ (T false).ι ≫ H := by
    rw [base, Category.assoc, ← hz]
    rfl
  let a := po.desc _ _ c
  have ha : a ≫ p = U.ι ≫ cone m := by
    apply po.hom_ext
    · unfold a U
      rw [← Category.assoc, po.inl_desc, Category.assoc,hzp,
        Subcomplex.unionProd.ι₁_ι_assoc,base,Category.assoc,start]
    · unfold a U
      rw [← Category.assoc, po.inr_desc,hH,Subcomplex.unionProd.ι₂_ι_assoc]
  let e : Δ[1] ⟶ U := Subcomplex.lift (vertical (0 : Fin (m+1))) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x,rfl⟩
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    right
    rw [mem_boundary_iff_notMem_range]
    refine ⟨Fin.last m, ?_⟩
    rintro ⟨j,hj⟩
    change (0 : Fin (m+1)) = Fin.last m at hj
    exact (ne_of_lt hm) (congrArg Fin.val hj))
  have he : e ≫ U.ι = vertical (0 : Fin (m+1)) := rfl
  have inv : InvertibleSegment (e ≫ a) := by
    apply Outer.reflectRight p hp
    rw [Category.assoc,ha,← Category.assoc,he,fixed]
    exact ⟨_,_,.id (origin m),rfl,by rw [edgeTheory.unit]; infer_instance⟩
  have extn := prismExtensions.1 p hi m hm false
  rw [stage_eq] at extn
  obtain ⟨G,hG,hGp⟩ := extn a (cone m) ha ⟨e,he,inv⟩
  refine ⟨G,?_,hGp⟩
  rw [← Subcomplex.unionProd.ι₂_ι ∂Δ[m] (T false), Category.assoc,hG]
  exact po.inr_desc _ _ _

end RightBoundary
open RightBoundary

theorem rightBoundary : Specs.JointFoundations.FND08.rightBoundaryType.{u} := by
  intro m X p hp F hc a ha
  obtain ⟨v,hv⟩ := hc
  by_cases hm : m = 0
  · subst m
    have h : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    exact ⟨SSet.const v ≫ pullback.fst _ _,h.hom_ext _ _,stdSimplex.ext₀⟩
  obtain ⟨H,h₁,hpH⟩ := side p hp a (∂Δ[m].ι ▷ Δ[1] ≫ cone m)
    (by rw [ι₁_comp_assoc,finish,Category.comp_id,ha])
  let y : Δ[0] ⟶ Δ[m] := SSet.const (origin.{u} m)
  have : KanComplex F := oneSidedLifts.2.2.2 p hp y
  have fill := ((kanContract F).2 ⟨v,hv⟩).1
  have h₀ : (ι₀ ≫ H) ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ y := by
    unfold y
    rw [Category.assoc,hpH,ι₀_comp_assoc,start,SSet.comp_const,SSet.comp_const]
  let b : (∂Δ[m] : SSet) ⟶ F := pullback.lift _ _ h₀
  obtain ⟨w,hw⟩ := KanContract.extend ∂Δ[m].ι b (fill m)
  let z := w ≫ pullback.fst p y
  have hz : ∂Δ[m].ι ≫ z = ι₀ ≫ H := by
    unfold z
    rw [← Category.assoc,hw]
    exact pullback.lift_fst _ _ _
  have hzp : z ≫ p = SSet.const (origin m) := by
    unfold z
    rw [Category.assoc,pullback.condition]
    unfold y
    simp
  obtain ⟨G,hG,hGp⟩ := RightBoundary.prism (Nat.pos_of_ne_zero hm) p hp H hpH z hz hzp
  exact ⟨ι₁ ≫ G, by rw [← ι₁_comp_assoc,hG,h₁], by rw [Category.assoc,hGp,finish]⟩

end JointFoundations.FND08

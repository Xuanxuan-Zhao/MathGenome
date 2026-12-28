import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RelativeMaps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanFibers
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RightBoundary

open CategoryTheory Limits SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Blocks Gluing RelativeMapping
noncomputable section
universe u
namespace JointFoundations.FND08
namespace BoundaryProof
set_option backward.isDefEq.respectTransparency false
open SliceJoinProof
open SSet.stdSimplex (objEquiv)
variable {X Y : SSet.{u}}
variable (m : ℕ)
abbrev J := JoinSimplexIso.{u} ⦋m⦌ ⦋0⦌
abbrev frontMap := JoinLeft _ _ ≫ (J.{u} m).hom
abbrev sideMap := JoinMap ∂Δ[m].ι (𝟙 _) ≫ (J.{u} m).hom

def front : Δ[m] ⟶ (∂Δ[m+1] : SSet.{u}) :=
  Subcomplex.lift (frontMap m) (by
    rintro t _ ⟨x,rfl⟩
    apply (mem_boundary_iff_notMem_range _).mpr
    refine ⟨(right ⦋m⦌ ⦋0⦌).toOrderHom 0,?_⟩
    rintro ⟨i,e⟩
    exact disjointLR ((objEquiv x).toOrderHom i) 0 e)

def side : Join (∂Δ[m] : SSet) Δ[0] ⟶ (∂Δ[m+1] : SSet.{u}) :=
  Subcomplex.lift (sideMap m) (by
    rintro t _ ⟨x,rfl⟩
    refine Quot.inductionOn x ?_
    intro w
    apply (mem_boundary_iff_notMem_range _).mpr
    cases w with
    | front x =>
      refine ⟨(right ⦋m⦌ ⦋0⦌).toOrderHom 0,?_⟩
      rintro ⟨i,e⟩
      exact disjointLR ((objEquiv x.val).toOrderHom i) 0 e
    | back y =>
      refine ⟨(left ⦋m⦌ ⦋0⦌).toOrderHom 0,?_⟩
      rintro ⟨i,e⟩
      exact disjointLR 0 ((objEquiv y).toOrderHom i) e.symm
    | pair x y a =>
      obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range _).mp x.property
      refine ⟨(left ⦋m⦌ ⦋0⦌).toOrderHom j,?_⟩
      rintro ⟨i,e⟩
      exact hj ((rangeL (objEquiv x.val) (objEquiv y) j).mp ⟨a.toOrderHom i,e⟩))

/-- A boundary simplex either stays in the front face or omits a front vertex. -/
lemma cover (t : SimplexCategory) (a : t ⟶ cat ⦋m⦌ ⦋0⦌)
    (h : objEquiv.{u}.symm a ∈ ∂Δ[m+1].obj (op t)) :
    (∃ x, (frontMap m).app (op t) x = objEquiv.{u}.symm a) ∨
    (∃ x, (sideMap m).app (op t) x = objEquiv.{u}.symm a) := by
  induction t,a using splitMap with
  | l t a => exact .inl ⟨objEquiv.symm a,rfl⟩
  | b t a => exact .inr ⟨G (objEquiv.symm a),rfl⟩
  | m r s a c =>
    obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range _).mp h
    rcases decomp (p := ⦋m⦌) (q := ⦋0⦌) i with ⟨j,rfl⟩|⟨j,rfl⟩
    · have ha : objEquiv.{u}.symm a ∈ ∂Δ[m].obj (op r) :=
        (mem_boundary_iff_notMem_range _).mpr ⟨j, mt (rangeL a c j).mpr hi⟩
      refine .inr ⟨M ⟨_,ha⟩ (objEquiv.symm c),?_⟩
      change objEquiv.symm (𝟙 _ ≫ block a c) = _
      rw [Category.id_comp]
    · exact (hi ((rangeR a c j).mpr ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩)).elim

lemma extBoundary {f g : (∂Δ[m+1] : SSet.{u}) ⟶ X}
    (h : front m ≫ f = front m ≫ g) (k : side m ≫ f = side m ≫ g) : f = g := by
  apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
  rcases cover m t.unop (objEquiv a.val) a.property with ⟨x,hx⟩|⟨x,hx⟩
  · have e : (front m).app t x = a := Subtype.ext hx
    rw [← e]; exact ConcreteCategory.congr_hom (NatTrans.congr_app h t) x
  · have e : (side m).app t x = a := Subtype.ext hx
    rw [← e]; exact ConcreteCategory.congr_hom (NatTrans.congr_app k t) x

/-- Curry the side into the slice at the last vertex and retain the front face. -/
lemma positive (p : X ⟶ Y)
    (lift : ∀ f : Δ[0] ⟶ X, HasLiftingProperty ∂Δ[m].ι (SliceVertexComparison p f)) :
    HasLiftingProperty ∂Δ[m+1].ι p := by
  constructor
  intro a b sq
  let l := side m ≫ a
  let f := JoinRight _ _ ≫ l
  let d := front m ≫ a
  let z := (J m).hom ≫ b
  have hl : l ≫ p = JoinMap ∂Δ[m].ι (𝟙 Δ[0]) ≫ z := by
    unfold l z
    rw [Category.assoc,sq.w,← Category.assoc,← Category.assoc]
    rfl
  have hd : d ≫ p = JoinLeft _ _ ≫ z := by
    unfold d z
    rw [Category.assoc,sq.w,← Category.assoc,← Category.assoc]
    rfl
  have hf : JoinRight _ _ ≫ z = f ≫ p := by
    unfold f
    rw [Category.assoc,hl,right_map_assoc,Category.id_comp]
  let u := R.cur f l rfl
  let w := R.cur (f ≫ p) z hf
  have hw : d ≫ p = w ≫ SliceProjection (f ≫ p) := by
    unfold w
    rw [← R.proj,R.unc_cur,hd]
  have h : CommSq u ∂Δ[m].ι (SliceVertexComparison p f) (pullback.lift d w hw) := by
    constructor
    apply pullback.hom_ext
    · unfold SliceVertexComparison
      simp only [Category.assoc,pullback.lift_fst]
      rw [← R.proj]
      unfold u
      rw [R.unc_cur]
      rfl
    · unfold SliceVertexComparison
      simp only [Category.assoc,pullback.lift_snd]
      apply R.unc_inj
      unfold u w
      rw [R.post,R.pre,R.unc_cur,R.unc_cur,hl]
  have := lift f
  have e := h.fac_right
  unfold SliceVertexComparison at e
  have h₁ : h.lift ≫ SliceProjection f = d := by
    simpa only [Category.assoc,pullback.lift_fst] using congrArg (fun k => k ≫ pullback.fst p (SliceProjection (f ≫ p))) e
  have h₂ : h.lift ≫ SlicePost f p = w := by
    simpa only [Category.assoc,pullback.lift_snd] using congrArg (fun k => k ≫ pullback.snd p (SliceProjection (f ≫ p))) e
  refine CommSq.HasLift.mk' ⟨(J m).inv ≫ R.unc h.lift,?_,?_⟩
  · apply extBoundary m
    · rw [← Category.assoc]
      change (JoinLeft _ _ ≫ (J m).hom) ≫ (J m).inv ≫ _ = d
      rw [Category.assoc,Iso.hom_inv_id_assoc,R.proj,h₁]
    · rw [← Category.assoc]
      change (JoinMap ∂Δ[m].ι (𝟙 _) ≫ (J m).hom) ≫ (J m).inv ≫ _ = l
      rw [Category.assoc,Iso.hom_inv_id_assoc,← R.pre,h.fac_left]
      exact R.unc_cur _ _
  · rw [Category.assoc,← R.post,h₂]
    unfold w z
    rw [R.unc_cur,Iso.inv_hom_id_assoc]

open MonoidalCategory KanSequence
def Contracts (X : SSet.{u}) : Prop :=
  ∃ (x : X _⦋0⦌) (H : X ⊗ Δ[1] ⟶ X), ι₀ ≫ H = 𝟙 X ∧ ι₁ ≫ H = SSet.const x

lemma transport (e : X ≅ Y) (h : Contracts X) : Contracts Y := by
  obtain ⟨x,H,h₀,h₁⟩ := h
  refine ⟨e.hom.app _ x,e.inv ▷ Δ[1] ≫ H ≫ e.hom,?_,?_⟩
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.id_comp,Iso.inv_hom_id]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,const_comp,comp_const]

lemma liftRight (p : X ⟶ Y) (hp : IsRightFibration p)
    (hc : ∀ a : Δ[0] ⟶ Y, Contracts (pullback p a)) :
    HasLiftingProperty ∂Δ[m].ι p := by
  constructor
  intro a b sq
  let q := pullback.snd p b
  have hq : IsRightFibration q := by
    intro n i hi
    have := hp n i hi
    exact (IsPullback.of_hasPullback p b).hasLiftingProperty _
  let o : Δ[0] ⟶ Δ[m] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m+1)))
  obtain ⟨v,H,h₀,h₁⟩ := transport (pullbackLeftPullbackSndIso p b o).symm (hc (o ≫ b))
  have con : ∃ v : (pullback q o) _⦋0⦌, SimpliciallyHomotopic (𝟙 _) (SSet.const v) := by
    refine ⟨v,.rel _ _ ⟨⟨H,h₀,h₁,?_⟩⟩⟩
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    exact False.elim x.1.property
  obtain ⟨z,hz,he⟩ := rightBoundary m q hq con (pullback.lift a _ sq.w)
    (pullback.lift_snd _ _ _)
  refine CommSq.HasLift.mk' ⟨z ≫ pullback.fst p b,?_,?_⟩
  · rw [← Category.assoc,hz,pullback.lift_fst]
  · rw [Category.assoc,pullback.condition,← Category.assoc,he,Category.id_comp]

lemma point (a : Δ[0] ⟶ X) : a = pt (yonedaEquiv a) :=
  yonedaEquiv.injective (yonedaEquiv_const _).symm

/-- Compare the strict subcomplex in the Kan exact sequence with the categorical fiber. -/
lemma strict (q : X ⟶ Y) (v : X _⦋0⦌) :
    Nonempty ((fiber q v).toSSet ≅ pullback q (pt (base q v))) := by
  let t := stdSimplex.isTerminalObj₀.from (fiber q v).toSSet
  let e := pt (base q v)
  let f := pullback.lift (f := q) (g := e) (fiber q v).ι t
    (by rw [KSeq.incq]; exact (comp_const _ _).symm)
  let g := KSeq.into q v (pullback.fst q e)
    (by rw [pullback.condition]; exact comp_const _ _)
  have hg : g ≫ (fiber q v).ι = pullback.fst q e := rfl
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (cancel_mono (fiber q v).ι).mp
    rw [Category.assoc,hg,Category.id_comp]
    exact pullback.lift_fst _ _ _
  · apply pullback.hom_ext
    · unfold f
      rw [Category.assoc,pullback.lift_fst,Category.id_comp,hg]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

lemma kanPoint (q : X ⟶ Y) (hx : KanComplex X) (hy : KanComplex Y)
    (hq : IsKanFibration q) (hw : WeakHomotopyEquivalence q) (a : Δ[0] ⟶ Y) :
    Contracts (pullback q a) := by
  obtain ⟨sur,c⟩ := kanFibers q hx hy hq hw
  obtain ⟨v,hv⟩ := sur (yonedaEquiv a)
  rw [point a,← hv]
  exact transport (strict q v).some (c v).2.2

lemma factorPoint (x y : Y _⦋0⦌) {g : Δ[0] ⟶ Y} (e : g = pt y)
    (a : Δ[0] ⟶ Slice g) (h : a ≫ SliceProjection g = SSet.const x) :
    ∃ l : Δ[0] ⟶ MapR x y, l ≫ incl x y e = a := by
  subst g
  exact factor x y a h

/-- A vertex of the relative slice target specifies an edge with both endpoints fixed. -/
lemma slicePoint [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (hp : IsInnerFibration p) (hw : ∀ x y : X _⦋0⦌, WeakHomotopyEquivalence (MapRPost x y p))
    (y : X _⦋0⦌) (a : Δ[0] ⟶ pullback p (SliceProjection (pt y ≫ p))) :
    Contracts (pullback (SliceVertexComparison p (pt y)) a) := by
  let x := yonedaEquiv (a ≫ pullback.fst _ _)
  have hx : a ≫ pullback.fst _ _ = pt x := point _
  obtain ⟨l,hl⟩ := factorPoint (p.app _ x) (p.app _ y) (const_comp y p)
    (a ≫ pullback.snd _ _) (by
      rw [Category.assoc,← pullback.condition,← Category.assoc,hx]
      exact const_comp _ _)
  have ha : a = l ≫ bottom x y p := by
    apply pullback.hom_ext
    · unfold bottom
      rw [Category.assoc,pullback.lift_fst,comp_const]
      exact hx
    · unfold bottom
      rw [Category.assoc,pullback.lift_snd,hl]
  rw [ha]
  apply transport ((IsPullback.of_hasPullback (MapRPost x y p) l).paste_horiz
    (RelativeMapping.square x y p)).isoPullback
  exact kanPoint _ (mapR_kan x y) (mapR_kan _ _) (relativeMaps p hp x y).1 (hw x y) l

end BoundaryProof
open BoundaryProof
theorem boundaryLifting : boundaryLiftingType.{u} := by
  intro X Y hx hy p hp hw
  have pos (m : ℕ) : HasLiftingProperty ∂Δ[m+1].ι p := by
    apply positive m p
    intro f
    rw [point f]
    exact liftRight m _ (sliceVertexComparison p hp _) (slicePoint p hp hw _)
  refine ⟨pos,?_⟩
  intro sur n
  cases n with
  | succ m => exact pos m
  | zero =>
    constructor
    intro a b sq
    obtain ⟨v,hv⟩ := sur (yonedaEquiv b)
    refine CommSq.HasLift.mk' ⟨SSet.const v,boundary.hom_ext₀,?_⟩
    rw [const_comp,hv]
    exact (point b).symm
end JointFoundations.FND08
